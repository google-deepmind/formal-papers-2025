module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2507_09007.MarginalAndBeyond

import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Variance Components Example (Appendix E.3)

Formalization of **Appendix E.3 — Variance components** (`imreview.tex:1243-1270`, Figure 9,
`arXiv:2507.09007v2`):
- Random-effects normal model $Z_{ij} = \lambda + T_i + E_{ij}$ (`vcMeasure`), group and overall
  means (`vcGroupMean`, `vcOverallMean`), ANOVA within/between sums of squares (`vcSSWithin`,
  `vcSSBetween`, `vc_anova_sum_sq`), joint likelihood `vcLikelihood`, and closed-form profile
  likelihood `vcProfileLikelihood` eliminating $\lambda$
  (`sSup_vcLikelihood_eq_vcProfileLikelihood`, `vcProfileLikelihood_attains_max`).
- Literal typo counterexample `not_shiftInvariant_vcLiteralS1Prod` (`imreview.tex:1253` missing
  `-` in $S_1$), exact $\lambda$-shift invariance of $R^{\mathrm{pr}}(Z, \phi_1, \phi_2)$
  justifying evaluating $\pi_z^{\mathrm{pr}}(\phi_1, \phi_2)$ at $\lambda = 0$
  (`map_relativeProfileLikelihood_vc_eq_zero`, `vc_profileMarginalContour_eq_at_zero`), contour
  normality (`isPossibilityContour_vcProfileMarginalContour`), and strong validity
  (`stronglyValid_vcProfileMarginalContour`).

## Formalization Notes

See `README.md` (`## Formalization Notes`) for the literal `S₁` typo at `imreview.tex:1253`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal ProbabilityTheory Topology

/-! ### 1. Appendix E.3 — Variance Components (`imreview.tex:1243-1270`, Figure 9) -/

section VarianceComponents

/-- Pair of variance components `(φ₁, φ₂)` with error variance `φ₁ > 0` and treatment variance
`φ₂ ≥ 0`. -/
abbrev VarCompPhi := {φ : ℝ × ℝ // 0 < φ.1 ∧ 0 ≤ φ.2}

private instance : Nonempty VarCompPhi := ⟨⟨(1, 0), zero_lt_one, le_rfl⟩⟩

/-- Group-specific sample mean `Z̄_{i·} = n⁻¹ ∑_{j=1}^n Z_{ij}`. -/
def vcGroupMean {m n : ℕ} (z : Fin m → Fin n → ℝ) (i : Fin m) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, z i j
lemma vcGroupMean_def {m n : ℕ} (z : Fin m → Fin n → ℝ) (i : Fin m) :
    vcGroupMean z i = (n : ℝ)⁻¹ * ∑ j : Fin n, z i j := by rfl

/-- Overall sample mean `Z̄ = (mn)⁻¹ ∑_{i=1}^m ∑_{j=1}^n Z_{ij}`. -/
def vcOverallMean {m n : ℕ} (z : Fin m → Fin n → ℝ) : ℝ :=
  ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ j : Fin n, z i j
lemma vcOverallMean_def {m n : ℕ} (z : Fin m → Fin n → ℝ) :
    vcOverallMean z = ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin m, ∑ j : Fin n, z i j := by rfl

/-- Within-group sum of squares `S₁ = ∑_{i=1}^m ∑_{j=1}^n (Z_{ij} - Z̄_{i·})²`
(repaired with subtraction `-`; see `vcLiteralS1Prod` for the literal typo at
`imreview.tex:1253`). -/
def vcSSWithin {m n : ℕ} (z : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (z i j - vcGroupMean z i) ^ 2
lemma vcSSWithin_def {m n : ℕ} (z : Fin m → Fin n → ℝ) :
    vcSSWithin z = ∑ i : Fin m, ∑ j : Fin n, (z i j - vcGroupMean z i) ^ 2 := by rfl

/-- Literal `S₁ = ∑_{i=1}^m ∑_{j=1}^n (Z_{ij} Z̄_{i·})²` printed at `imreview.tex:1253`
(missing `-` compared to commented `imreview.tex:1262`). -/
def vcLiteralS1Prod {m n : ℕ} (z : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (z i j * vcGroupMean z i) ^ 2
lemma vcLiteralS1Prod_def {m n : ℕ} (z : Fin m → Fin n → ℝ) :
    vcLiteralS1Prod z = ∑ i : Fin m, ∑ j : Fin n, (z i j * vcGroupMean z i) ^ 2 := by rfl

/-- Between-group sum of squares `S₂ = n ∑_{i=1}^m (Z̄_{i·} - Z̄)²`. -/
def vcSSBetween {m n : ℕ} (z : Fin m → Fin n → ℝ) : ℝ :=
  (n : ℝ) * ∑ i : Fin m, (vcGroupMean z i - vcOverallMean z) ^ 2
lemma vcSSBetween_def {m n : ℕ} (z : Fin m → Fin n → ℝ) :
    vcSSBetween z = (n : ℝ) * ∑ i : Fin m, (vcGroupMean z i - vcOverallMean z) ^ 2 := by rfl

lemma vcSSWithin_nonneg {m n : ℕ} (z : Fin m → Fin n → ℝ) : 0 ≤ vcSSWithin z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma vcSSBetween_nonneg {m n : ℕ} (z : Fin m → Fin n → ℝ) : 0 ≤ vcSSBetween z :=
  mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Random-effects sampling law `Z_{ij} = λ + T_i + E_{ij}` with mutually independent
`T_i ~ N(0, φ₂)` and `E_{ij} ~ N(0, φ₁)` (`imreview.tex:1247-1248`). -/
def vcMeasure (m n : ℕ) (θ : ℝ × VarCompPhi) : Measure (Fin m → Fin n → ℝ) :=
  ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 (.mk θ.2.1.2 θ.2.2.2)).prod
    (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦
      gaussianReal 0 (.mk θ.2.1.1 θ.2.2.1.le))).map
    (fun te i j ↦ θ.1 + te.1 i + te.2 i j)

lemma vcMeasure_def (m n : ℕ) (θ : ℝ × VarCompPhi) :
    vcMeasure m n θ =
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 (.mk θ.2.1.2 θ.2.2.2)).prod
        (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦
          gaussianReal 0 (.mk θ.2.1.1 θ.2.2.1.le))).map
        (fun te i j ↦ θ.1 + te.1 i + te.2 i j) := by rfl

private lemma measurable_vcMap (c : ℝ) (m n : ℕ) :
    Measurable (fun te : (Fin m → ℝ) × (Fin m → Fin n → ℝ) ↦
      fun i j ↦ c + te.1 i + te.2 i j) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    ((measurable_const.add ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)))

theorem isProbabilityMeasure_vcMeasure (m n : ℕ) (θ : ℝ × VarCompPhi) :
    IsProbabilityMeasure (vcMeasure m n θ) := by
  rw [vcMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_vcMap θ.1 m n).aemeasurable).mpr
    inferInstance

local instance instIsProbabilityMeasureVC (m n : ℕ) (θ : ℝ × VarCompPhi) :
    IsProbabilityMeasure (vcMeasure m n θ) :=
  isProbabilityMeasure_vcMeasure m n θ

/-- Exact `λ`-shift law equivalence
`vcMeasure m n (lam, φ) = (vcMeasure m n (0, φ)).map (lam + ·)`. -/
theorem vcMeasure_eq_map_add (m n : ℕ) (lam : ℝ) (φ : VarCompPhi) :
    vcMeasure m n (lam, φ) =
      (vcMeasure m n (0, φ)).map (fun (z : Fin m → Fin n → ℝ) i j ↦ lam + z i j) := by
  rw [vcMeasure_def, vcMeasure_def]
  have hmeas_shift : Measurable (fun (z : Fin m → Fin n → ℝ) i j ↦ lam + z i j) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.add ((measurable_pi_apply j).comp (measurable_pi_apply i))
  rw [Measure.map_map hmeas_shift (measurable_vcMap 0 m n)]
  congr 1; ext te i j; simp [add_assoc]

/-- Joint likelihood `L(λ, φ₁, φ₂)` for the balanced one-way random effects model
(`imreview.tex:1251`). -/
def vcLikelihood {m n : ℕ} (θ : ℝ × VarCompPhi) (z : Fin m → Fin n → ℝ) : ℝ :=
  (θ.2.1.1) ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2) *
    (θ.2.1.1 + (n : ℝ) * θ.2.1.2) ^ (-(m : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * (vcSSWithin z / θ.2.1.1 +
      (vcSSBetween z + (m : ℝ) * (n : ℝ) * (vcOverallMean z - θ.1) ^ 2) /
        (θ.2.1.1 + (n : ℝ) * θ.2.1.2)))
lemma vcLikelihood_def {m n : ℕ} (θ : ℝ × VarCompPhi) (z : Fin m → Fin n → ℝ) :
    vcLikelihood θ z =
      (θ.2.1.1) ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2) *
        (θ.2.1.1 + (n : ℝ) * θ.2.1.2) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (vcSSWithin z / θ.2.1.1 +
          (vcSSBetween z + (m : ℝ) * (n : ℝ) * (vcOverallMean z - θ.1) ^ 2) /
            (θ.2.1.1 + (n : ℝ) * θ.2.1.2))) := by rfl

/-- Closed-form profile likelihood `L^{pr}(φ₁, φ₂)` eliminating `λ` (`imreview.tex:1255`). -/
def vcProfileLikelihood {m n : ℕ} (φ : VarCompPhi) (z : Fin m → Fin n → ℝ) : ℝ :=
  (φ.1.1) ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2) *
    (φ.1.1 + (n : ℝ) * φ.1.2) ^ (-(m : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * (vcSSWithin z / φ.1.1 +
      vcSSBetween z / (φ.1.1 + (n : ℝ) * φ.1.2)))
lemma vcProfileLikelihood_def {m n : ℕ} (φ : VarCompPhi) (z : Fin m → Fin n → ℝ) :
    vcProfileLikelihood φ z =
      (φ.1.1) ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2) *
        (φ.1.1 + (n : ℝ) * φ.1.2) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (vcSSWithin z / φ.1.1 +
          vcSSBetween z / (φ.1.1 + (n : ℝ) * φ.1.2))) := by rfl

private lemma vcDenom_pos {n : ℕ} (φ : VarCompPhi) : 0 < φ.1.1 + (n : ℝ) * φ.1.2 :=
  add_pos_of_pos_of_nonneg φ.2.1 (mul_nonneg (Nat.cast_nonneg n) φ.2.2)

theorem vcLikelihood_pos {m n : ℕ} (θ : ℝ × VarCompPhi) (z : Fin m → Fin n → ℝ) :
    0 < vcLikelihood θ z := by
  rw [vcLikelihood_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos θ.2.2.1 _)
    (Real.rpow_pos_of_pos (vcDenom_pos θ.2) _)) (Real.exp_pos _)

theorem vcProfileLikelihood_pos {m n : ℕ} (φ : VarCompPhi) (z : Fin m → Fin n → ℝ) :
    0 < vcProfileLikelihood φ z := by
  rw [vcProfileLikelihood_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos φ.2.1 _)
    (Real.rpow_pos_of_pos (vcDenom_pos φ) _)) (Real.exp_pos _)

/-- **ANOVA Sum-of-Squares Decomposition (`imreview.tex:1251-1254`)**:
for `0 < m` and `0 < n`, `∑_i ∑_j (z_{ij} - λ)² = S₁ + S₂ + mn (z̄ - λ)²`. -/
theorem vc_anova_sum_sq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (z : Fin m → Fin n → ℝ)
    (lam : ℝ) :
    ∑ i : Fin m, ∑ j : Fin n, (z i j - lam) ^ 2 =
      vcSSWithin z + vcSSBetween z + (m : ℝ) * (n : ℝ) * (vcOverallMean z - lam) ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hgroup_sum : ∀ i : Fin m, ∑ j : Fin n, z i j = (n : ℝ) * vcGroupMean z i := fun i ↦ by
    rw [vcGroupMean_def]; field_simp [hn_ne]
  have hgroup_sq : ∀ i : Fin m, ∑ j : Fin n, (z i j - lam) ^ 2 =
      ∑ j : Fin n, (z i j - vcGroupMean z i) ^ 2 + (n : ℝ) * (vcGroupMean z i - lam) ^ 2 := by
    intro i
    have hzero : ∑ j : Fin n, (z i j - vcGroupMean z i) = 0 := by
      rw [Finset.sum_sub_distrib, hgroup_sum i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    calc ∑ j : Fin n, (z i j - lam) ^ 2
        = ∑ j : Fin n, ((z i j - vcGroupMean z i) + (vcGroupMean z i - lam)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = ∑ j : Fin n, ((z i j - vcGroupMean z i) ^ 2 +
            2 * (vcGroupMean z i - lam) * (z i j - vcGroupMean z i) +
            (vcGroupMean z i - lam) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = ∑ j : Fin n, (z i j - vcGroupMean z i) ^ 2 +
            2 * (vcGroupMean z i - lam) * ∑ j : Fin n, (z i j - vcGroupMean z i) +
            (n : ℝ) * (vcGroupMean z i - lam) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
      _ = ∑ j : Fin n, (z i j - vcGroupMean z i) ^ 2 +
            (n : ℝ) * (vcGroupMean z i - lam) ^ 2 := by rw [hzero]; ring
  have hoverall_sum : ∑ i : Fin m, vcGroupMean z i = (m : ℝ) * vcOverallMean z := by
    rw [vcOverallMean_def]
    simp_rw [vcGroupMean_def, ← Finset.mul_sum]
    field_simp [hm_ne, hn_ne]
  have hbetween_sq : (n : ℝ) * ∑ i : Fin m, (vcGroupMean z i - lam) ^ 2 =
      vcSSBetween z + (m : ℝ) * (n : ℝ) * (vcOverallMean z - lam) ^ 2 := by
    have hzero : ∑ i : Fin m, (vcGroupMean z i - vcOverallMean z) = 0 := by
      rw [Finset.sum_sub_distrib, hoverall_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    have hsum : ∑ i : Fin m, (vcGroupMean z i - lam) ^ 2 =
        ∑ i : Fin m, (vcGroupMean z i - vcOverallMean z) ^ 2 +
          (m : ℝ) * (vcOverallMean z - lam) ^ 2 := by
      calc ∑ i : Fin m, (vcGroupMean z i - lam) ^ 2
          = ∑ i : Fin m, ((vcGroupMean z i - vcOverallMean z) + (vcOverallMean z - lam)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = ∑ i : Fin m, ((vcGroupMean z i - vcOverallMean z) ^ 2 +
              2 * (vcOverallMean z - lam) * (vcGroupMean z i - vcOverallMean z) +
              (vcOverallMean z - lam) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = ∑ i : Fin m, (vcGroupMean z i - vcOverallMean z) ^ 2 +
              2 * (vcOverallMean z - lam) * ∑ i : Fin m, (vcGroupMean z i - vcOverallMean z) +
              (m : ℝ) * (vcOverallMean z - lam) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
        _ = ∑ i : Fin m, (vcGroupMean z i - vcOverallMean z) ^ 2 +
              (m : ℝ) * (vcOverallMean z - lam) ^ 2 := by rw [hzero]; ring
    rw [hsum, mul_add, ← vcSSBetween_def]; ring
  simp_rw [hgroup_sq]
  rw [Finset.sum_add_distrib, ← vcSSWithin_def, ← Finset.mul_sum, hbetween_sq, add_assoc]

/-- For fixed `(φ₁, φ₂)`, `vcLikelihood (·, φ) z` is maximized at `λ = vcOverallMean z` and
equals `vcProfileLikelihood φ z` (`imreview.tex:1255`). -/
theorem vcLikelihood_overallMean_eq {m n : ℕ} (φ : VarCompPhi) (z : Fin m → Fin n → ℝ) :
    vcLikelihood (vcOverallMean z, φ) z = vcProfileLikelihood φ z := by
  simp [vcLikelihood_def, vcProfileLikelihood_def]

theorem vcLikelihood_le_vcProfileLikelihood {m n : ℕ} (lam : ℝ) (φ : VarCompPhi)
    (z : Fin m → Fin n → ℝ) :
    vcLikelihood (lam, φ) z ≤ vcProfileLikelihood φ z := by
  rw [vcLikelihood_def, vcProfileLikelihood_def]
  have hpre_nn : 0 ≤ (φ.1.1) ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2) *
      (φ.1.1 + (n : ℝ) * φ.1.2) ^ (-(m : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg φ.2.1.le _) (Real.rpow_nonneg (vcDenom_pos (n := n) φ).le _)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpre_nn
  have hden := vcDenom_pos (n := n) φ
  have hdiv : vcSSBetween z / (φ.1.1 + (n : ℝ) * φ.1.2) ≤
      (vcSSBetween z + (m : ℝ) * (n : ℝ) * (vcOverallMean z - lam) ^ 2) /
        (φ.1.1 + (n : ℝ) * φ.1.2) := by
    have hextra : 0 ≤ (m : ℝ) * (n : ℝ) * (vcOverallMean z - lam) ^ 2 /
        (φ.1.1 + (n : ℝ) * φ.1.2) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)) (sq_nonneg _))
        hden.le
    rw [add_div]; linarith
  have hsum : vcSSWithin z / φ.1.1 + vcSSBetween z / (φ.1.1 + (n : ℝ) * φ.1.2) ≤
      vcSSWithin z / φ.1.1 +
        (vcSSBetween z + (m : ℝ) * (n : ℝ) * (vcOverallMean z - lam) ^ 2) /
          (φ.1.1 + (n : ℝ) * φ.1.2) :=
    add_le_add_right hdiv _
  exact mul_le_mul_of_nonpos_left hsum (by norm_num)

theorem sSup_vcLikelihood_eq_vcProfileLikelihood {m n : ℕ} (φ : VarCompPhi)
    (z : Fin m → Fin n → ℝ) :
    sSup (Set.range fun lam : ℝ ↦ vcLikelihood (lam, φ) z) = vcProfileLikelihood φ z :=
  le_antisymm
    (csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨lam, rfl⟩; exact vcLikelihood_le_vcProfileLikelihood lam φ z))
    ((vcLikelihood_overallMean_eq φ z) ▸
      le_csSup ⟨vcProfileLikelihood φ z,
        by rintro _ ⟨lam, rfl⟩; exact vcLikelihood_le_vcProfileLikelihood lam φ z⟩
        (mem_range_self (vcOverallMean z)))

private lemma rpow_neg_mul_exp_neg_div_le {a S x : ℝ} (ha : 0 < a) (hS : 0 < S) (hx : 0 < x) :
    x ^ (-a) * Real.exp (-S / (2 * x)) ≤ (2 * a / S) ^ a * Real.exp (-a) := by
  have hu_pos : 0 < S / (2 * a * x) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hu_pos
  have hlog_eq : Real.log (S / (2 * a * x)) = Real.log (S / (2 * a)) - Real.log x := by
    rw [show S / (2 * a * x) = (S / (2 * a)) / x by ring, Real.log_div (by positivity) hx.ne']
  rw [hlog_eq] at hlog
  have hmul : a * (Real.log (S / (2 * a)) - Real.log x) ≤ a * (S / (2 * a * x) - 1) :=
    mul_le_mul_of_nonneg_left hlog ha.le
  have hmul_eq : a * (S / (2 * a * x) - 1) = S / (2 * x) - a := by
    field_simp [ha.ne', hx.ne']
  rw [hmul_eq, mul_sub] at hmul
  have hexp_in : -a * Real.log x - S / (2 * x) ≤ a * Real.log (2 * a / S) - a := by
    have hinv : Real.log (2 * a / S) = -Real.log (S / (2 * a)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]; linarith
  have hexp := Real.exp_le_exp.mpr hexp_in
  have hlhs : Real.exp (-a * Real.log x - S / (2 * x)) =
      x ^ (-a) * Real.exp (-S / (2 * x)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hx, neg_mul, mul_comm (Real.log x) (-a),
      neg_mul, neg_div]
  have hrhs : Real.exp (a * Real.log (2 * a / S) - a) = (2 * a / S) ^ a * Real.exp (-a) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos (by positivity), mul_comm a]
  rwa [← hlhs, ← hrhs]

/-- Upper bound for `vcProfileLikelihood` when `0 < m, 0 < n, 0 < vcSSWithin z`. -/
theorem vcProfileLikelihood_le_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {z : Fin m → Fin n → ℝ} (hS₁ : 0 < vcSSWithin z) (φ : VarCompPhi) :
    vcProfileLikelihood φ z ≤
      ((m : ℝ) * (n : ℝ) / vcSSWithin z) ^ ((m : ℝ) * (n : ℝ) / 2) *
        Real.exp (-((m : ℝ) * (n : ℝ) / 2)) := by
  rw [vcProfileLikelihood_def]
  have hφ₁ : 0 < φ.1.1 := φ.2.1
  have hden_ge : φ.1.1 ≤ φ.1.1 + (n : ℝ) * φ.1.2 :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) φ.2.2)
  have hpow_le :
      (φ.1.1 + (n : ℝ) * φ.1.2) ^ (-(m : ℝ) / 2) ≤ φ.1.1 ^ (-(m : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (vcDenom_pos (n := n) φ).le, Real.rpow_neg hφ₁.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hφ₁ _)
      (Real.rpow_le_rpow hφ₁.le hden_ge (by positivity))
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * (vcSSWithin z / φ.1.1 +
      vcSSBetween z / (φ.1.1 + (n : ℝ) * φ.1.2))) ≤
      Real.exp (-vcSSWithin z / (2 * φ.1.1)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsb : 0 ≤ vcSSBetween z / (φ.1.1 + (n : ℝ) * φ.1.2) :=
      div_nonneg (vcSSBetween_nonneg z) (vcDenom_pos (n := n) φ).le
    have h1 : -(1 / 2 : ℝ) * (vcSSWithin z / φ.1.1 +
        vcSSBetween z / (φ.1.1 + (n : ℝ) * φ.1.2)) ≤
        -(1 / 2 : ℝ) * (vcSSWithin z / φ.1.1) :=
      mul_le_mul_of_nonpos_left (le_add_of_nonneg_right hsb) (by norm_num)
    refine h1.trans_eq ?_
    field_simp [hφ₁.ne']
  have hmul1 : (φ.1.1) ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2) *
        (φ.1.1 + (n : ℝ) * φ.1.2) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (vcSSWithin z / φ.1.1 +
          vcSSBetween z / (φ.1.1 + (n : ℝ) * φ.1.2))) ≤
      (φ.1.1) ^ (-((m : ℝ) * (n : ℝ) / 2)) * Real.exp (-vcSSWithin z / (2 * φ.1.1)) := by
    have hprod_pow : (φ.1.1) ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2) *
        (φ.1.1 + (n : ℝ) * φ.1.2) ^ (-(m : ℝ) / 2) ≤
        (φ.1.1) ^ (-((m : ℝ) * (n : ℝ) / 2)) := by
      calc (φ.1.1) ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2) *
            (φ.1.1 + (n : ℝ) * φ.1.2) ^ (-(m : ℝ) / 2)
          ≤ (φ.1.1) ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2) * (φ.1.1) ^ (-(m : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hφ₁.le _)
        _ = (φ.1.1) ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2 + -(m : ℝ) / 2) := by
            rw [← Real.rpow_add hφ₁]
        _ = (φ.1.1) ^ (-((m : ℝ) * (n : ℝ) / 2)) := by congr 1; ring
    exact mul_le_mul hprod_pow hexp_le (Real.exp_pos _).le (Real.rpow_nonneg hφ₁.le _)
  have ha_pos : 0 < (m : ℝ) * (n : ℝ) / 2 := by positivity
  refine hmul1.trans ?_
  simpa [show 2 * ((m : ℝ) * (n : ℝ) / 2) = (m : ℝ) * (n : ℝ) by ring] using
    rpow_neg_mul_exp_neg_div_le ha_pos hS₁ hφ₁

theorem vcProfileLikelihood_bddAbove {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {z : Fin m → Fin n → ℝ} (hS₁ : 0 < vcSSWithin z) :
    BddAbove (Set.range fun φ : VarCompPhi ↦ vcProfileLikelihood φ z) :=
  ⟨_, by rintro _ ⟨φ, rfl⟩; exact vcProfileLikelihood_le_bound hm hn hS₁ φ⟩

theorem vcLikelihood_bddAbove {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {z : Fin m → Fin n → ℝ} (hS₁ : 0 < vcSSWithin z) :
    BddAbove (Set.range fun θ : ℝ × VarCompPhi ↦ vcLikelihood θ z) :=
  ⟨_, by
    rintro _ ⟨⟨lam, φ⟩, rfl⟩
    exact (vcLikelihood_le_vcProfileLikelihood lam φ z).trans
      (vcProfileLikelihood_le_bound hm hn hS₁ φ)⟩

/-- Exact closed form of the relative profile likelihood
`R^{pr}(z, φ₁, φ₂) = L^{pr}(φ₁, φ₂) / sup_{φ'} L^{pr}(φ')`
when `0 < m, 0 < n, 0 < S₁(z)`. -/
theorem relativeProfileLikelihood_vcLikelihood_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {z : Fin m → Fin n → ℝ} (hS₁ : 0 < vcSSWithin z) (φ : VarCompPhi) :
    relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ =
      vcProfileLikelihood φ z /
        sSup (Set.range fun φ' : VarCompPhi ↦ vcProfileLikelihood φ' z) := by
  have hsup_eq : sSup (Set.range fun θ : ℝ × VarCompPhi ↦ vcLikelihood θ z) =
      sSup (Set.range fun φ' : VarCompPhi ↦ vcProfileLikelihood φ' z) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨⟨lam, φ'⟩, rfl⟩
      exact (vcLikelihood_le_vcProfileLikelihood lam φ' z).trans
        (le_csSup (vcProfileLikelihood_bddAbove hm hn hS₁) (mem_range_self φ'))
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨φ', rfl⟩
      change vcProfileLikelihood φ' z ≤ _
      rw [← vcLikelihood_overallMean_eq φ' z]
      exact le_csSup (vcLikelihood_bddAbove hm hn hS₁) (mem_range_self (vcOverallMean z, φ'))
  have hsup_pos : 0 < sSup (Set.range fun φ' : VarCompPhi ↦ vcProfileLikelihood φ' z) :=
    lt_of_lt_of_le (vcProfileLikelihood_pos φ z)
      (le_csSup (vcProfileLikelihood_bddAbove hm hn hS₁) (mem_range_self φ))
  rw [relativeProfileLikelihood_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨(0, φ), rfl, rfl⟩⟩ ?_
    rintro _ ⟨⟨lam, φ'⟩, hmem, rfl⟩
    have hφ' : φ' = φ := mem_singleton_iff.mp hmem
    rw [relativeLikelihood_def, hsup_eq, hφ']
    exact div_le_div_of_nonneg_right (vcLikelihood_le_vcProfileLikelihood lam φ z) hsup_pos.le
  · refine (le_of_eq ?_).trans (le_csSup ⟨1, by
        rintro _ ⟨⟨lam, φ'⟩, _, rfl⟩
        rw [relativeLikelihood_def, hsup_eq]
        exact (div_le_one hsup_pos).mpr ((vcLikelihood_le_vcProfileLikelihood lam φ' z).trans
          (le_csSup (vcProfileLikelihood_bddAbove hm hn hS₁) (mem_range_self φ')))⟩
      ⟨(vcOverallMean z, φ), rfl, rfl⟩)
    rw [relativeLikelihood_def, hsup_eq, vcLikelihood_overallMean_eq]

/-- Location-shift invariance of `vcGroupMean`, `vcOverallMean`, `vcSSWithin`, `vcSSBetween`,
`vcProfileLikelihood`, and `relativeProfileLikelihood vcLikelihood Prod.snd`
(`imreview.tex:1256-1258`). -/
lemma vcGroupMean_add_const {m n : ℕ} (hn : 0 < n) (c : ℝ) (z : Fin m → Fin n → ℝ)
    (i : Fin m) :
    vcGroupMean (fun a b ↦ c + z a b) i = c + vcGroupMean z i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [vcGroupMean_def, vcGroupMean_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_add]
  congr 1; field_simp [hn_ne]

lemma vcOverallMean_add_const {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c : ℝ)
    (z : Fin m → Fin n → ℝ) :
    vcOverallMean (fun a b ↦ c + z a b) = c + vcOverallMean z := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [vcOverallMean_def, vcOverallMean_def]
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [mul_add]
  congr 1; field_simp [hm_ne, hn_ne]

lemma vcSSWithin_add_const {m n : ℕ} (hn : 0 < n) (c : ℝ) (z : Fin m → Fin n → ℝ) :
    vcSSWithin (fun a b ↦ c + z a b) = vcSSWithin z := by
  rw [vcSSWithin_def, vcSSWithin_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vcGroupMean_add_const hn c z i]; ring_nf

lemma vcSSBetween_add_const {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c : ℝ)
    (z : Fin m → Fin n → ℝ) :
    vcSSBetween (fun a b ↦ c + z a b) = vcSSBetween z := by
  rw [vcSSBetween_def, vcSSBetween_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vcGroupMean_add_const hn c z i, vcOverallMean_add_const hm hn c z]; ring_nf

lemma vcProfileLikelihood_add_const {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c : ℝ)
    (φ : VarCompPhi) (z : Fin m → Fin n → ℝ) :
    vcProfileLikelihood φ (fun a b ↦ c + z a b) = vcProfileLikelihood φ z := by
  rw [vcProfileLikelihood_def, vcProfileLikelihood_def, vcSSWithin_add_const hn c z,
    vcSSBetween_add_const hm hn c z]

lemma vcLikelihood_add_const {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c : ℝ)
    (θ : ℝ × VarCompPhi) (z : Fin m → Fin n → ℝ) :
    vcLikelihood (θ.1 + c, θ.2) (fun a b ↦ c + z a b) = vcLikelihood θ z := by
  rw [vcLikelihood_def, vcLikelihood_def, vcSSWithin_add_const hn c z,
    vcSSBetween_add_const hm hn c z, vcOverallMean_add_const hm hn c z]
  congr 2; ring_nf

/-- Unconditional location-shift invariance of the variance-components relative profile
likelihood (`imreview.tex:1256-1258`). -/
theorem relativeProfileLikelihood_vcLikelihood_add_const {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (c : ℝ) (z : Fin m → Fin n → ℝ) (φ : VarCompPhi) :
    relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd
        (fun a b ↦ c + z a b) φ =
      relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ := by
  have hrange_all :
      (Set.range fun ϑ : ℝ × VarCompPhi ↦ vcLikelihood ϑ (fun a b ↦ c + z a b)) =
        Set.range fun ϑ : ℝ × VarCompPhi ↦ vcLikelihood ϑ z := by
    ext y; simp only [mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨lam, φ'⟩, rfl⟩
      refine ⟨(lam - c, φ'), ?_⟩
      simpa [sub_add_cancel] using (vcLikelihood_add_const hm hn c (lam - c, φ') z).symm
    · rintro ⟨⟨lam, φ'⟩, rfl⟩
      exact ⟨(lam + c, φ'), vcLikelihood_add_const hm hn c (lam, φ') z⟩
  have hrange_fib : (relativeLikelihood (vcLikelihood (m := m) (n := n))
        (fun a b ↦ c + z a b) '' (Prod.snd ⁻¹' {φ})) =
      (relativeLikelihood (vcLikelihood (m := m) (n := n)) z '' (Prod.snd ⁻¹' {φ})) := by
    ext y
    simp only [mem_image, mem_preimage, mem_singleton_iff, relativeLikelihood_def, hrange_all]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨lam, φ'⟩, hφ', rfl⟩
      refine ⟨(lam - c, φ'), hφ', ?_⟩
      congr 1
      simpa [sub_add_cancel] using (vcLikelihood_add_const hm hn c (lam - c, φ') z).symm
    · rintro ⟨⟨lam, φ'⟩, hφ', rfl⟩
      refine ⟨(lam + c, φ'), hφ', ?_⟩
      congr 1
      exact vcLikelihood_add_const hm hn c (lam, φ') z
  rw [relativeProfileLikelihood_def, relativeProfileLikelihood_def, hrange_fib]

/-- **Literal `S₁` Typo Refutation (`imreview.tex:1253`)**:
using the literal formula `vcLiteralS1Prod z = ∑ ∑ (Z_{ij} Z̄_{i·})²` (missing `-`),
`S₁` is not location-shift invariant (`vcLiteralS1Prod 0 = 0` whereas `vcLiteralS1Prod 1 = 2`
for `m=1, n=2`), and plugging `vcLiteralS1Prod` into the profile likelihood ratio breaks
`λ`-invariance. -/
theorem not_shiftInvariant_vcLiteralS1Prod :
    let z0 : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 0
    let z1 : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let φ1 : VarCompPhi := ⟨(1, 0), zero_lt_one, le_rfl⟩
    let φ2 : VarCompPhi := ⟨(2, 0), by norm_num, le_rfl⟩
    let Llit : VarCompPhi → (Fin 1 → Fin 2 → ℝ) → ℝ := fun φ z ↦
      (φ.1.1) ^ (-((1 : ℝ) * ((2 : ℝ) - 1)) / 2) *
        (φ.1.1 + (2 : ℝ) * φ.1.2) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (vcLiteralS1Prod z / φ.1.1 +
          vcSSBetween z / (φ.1.1 + (2 : ℝ) * φ.1.2)))
    vcLiteralS1Prod z0 = 0 ∧ vcLiteralS1Prod z1 = 2 ∧
      Llit φ1 z0 / Llit φ2 z0 ≠ Llit φ1 z1 / Llit φ2 z1 := by
  intro z0 z1 φ1 φ2 Llit
  have hz0 : vcLiteralS1Prod z0 = 0 := by simp [vcLiteralS1Prod, z0, vcGroupMean]
  have hz1 : vcLiteralS1Prod z1 = 2 := by
    simp only [vcLiteralS1Prod, z1, vcGroupMean]
    norm_num
  have hsb0 : vcSSBetween z0 = 0 := by simp [vcSSBetween, z0, vcGroupMean, vcOverallMean]
  have hsb1 : vcSSBetween z1 = 0 := by
    simp only [vcSSBetween, z1, vcGroupMean, vcOverallMean]
    norm_num
  refine ⟨hz0, hz1, ?_⟩
  dsimp only [Llit, φ1, φ2]
  rw [hz0, hz1, hsb0, hsb1]
  simp only [mul_zero, add_zero, zero_div, mul_one, Real.exp_zero]
  intro h
  have hexp : Real.exp (-(1 / 2 : ℝ)) ≠ 1 := by
    rw [ne_eq, Real.exp_eq_one_iff]; norm_num
  have hsimp : (1 : ℝ) ^ (-((1 : ℝ) * (2 - 1)) / 2) * (1 : ℝ) ^ (-(1 : ℝ) / 2) /
      ((2 : ℝ) ^ (-((1 : ℝ) * (2 - 1)) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2)) =
      (2 : ℝ) := by
    rw [Real.one_rpow, Real.one_rpow, mul_one, ← Real.rpow_add two_pos]
    norm_num [Real.rpow_neg_one]
  have hsimp2 : (1 : ℝ) ^ (-((1 : ℝ) * (2 - 1)) / 2) * (1 : ℝ) ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / 2 : ℝ) * (2 / 1)) /
      ((2 : ℝ) ^ (-((1 : ℝ) * (2 - 1)) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (2 / 2))) =
      2 * Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.one_rpow, Real.one_rpow, mul_one, ← Real.rpow_add two_pos,
      show -((1 : ℝ) * (2 - 1)) / 2 + -(1 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]
    have hexp_eq : Real.exp (-(1 / 2 : ℝ) * (2 / 1)) / Real.exp (-(1 / 2 : ℝ) * (2 / 2)) =
        Real.exp (-(1 / 2 : ℝ)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [mul_div_mul_comm, hexp_eq, div_inv_eq_mul, one_mul]
  rw [hsimp, hsimp2] at h
  have h1 : Real.exp (-(1 / 2 : ℝ)) = 1 := by linarith
  exact hexp h1

/-- **Distribution Invariance of `R^{pr}(Z, φ₁, φ₂)` Under `λ` (`imreview.tex:1256-1258`)**:
for `0 < m` and `0 < n`, the sampling law of `R^{pr}(Z, φ₁, φ₂)` under
`vcMeasure m n (lam, φ)` equals its law at `λ = 0`, and hence `profileMarginalContour`
evaluates exactly at `λ = 0`. -/
theorem map_relativeProfileLikelihood_vc_eq_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (lam : ℝ) (φ φ' : VarCompPhi)
    (hmeas : AEMeasurable (fun z : Fin m → Fin n → ℝ ↦
      relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ')
      (vcMeasure m n (0, φ))) :
    (vcMeasure m n (lam, φ)).map (fun z ↦
        relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ') =
      (vcMeasure m n (0, φ)).map (fun z ↦
        relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ') := by
  have hshift_meas : Measurable (fun (z : Fin m → Fin n → ℝ) i j ↦ lam + z i j) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.add ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hneg_meas : Measurable (fun (z : Fin m → Fin n → ℝ) i j ↦ -lam + z i j) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.add ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hlaw_zero :
      (vcMeasure m n (lam, φ)).map (fun (z : Fin m → Fin n → ℝ) i j ↦ -lam + z i j) =
        vcMeasure m n (0, φ) := by
    rw [vcMeasure_eq_map_add m n lam φ, Measure.map_map hneg_meas hshift_meas,
      show ((fun (z : Fin m → Fin n → ℝ) i j ↦ -lam + z i j) ∘
          fun (z : Fin m → Fin n → ℝ) i j ↦ lam + z i j) = id by
        ext z i j; simp,
      Measure.map_id]
  have hmeas_map : AEMeasurable
      (fun z ↦ relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ')
      ((vcMeasure m n (lam, φ)).map (fun (z : Fin m → Fin n → ℝ) i j ↦ -lam + z i j)) := by
    rw [hlaw_zero]; exact hmeas
  rw [← hlaw_zero, AEMeasurable.map_map_of_aemeasurable hmeas_map hneg_meas.aemeasurable]
  congr 1; ext z
  exact (relativeProfileLikelihood_vcLikelihood_add_const hm hn (-lam) z φ').symm

private lemma vc_profileMarginalContour_eq_at_zero_aux {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmeas : ∀ lam : ℝ, ∀ φ : VarCompPhi,
      AEMeasurable (fun z : Fin m → Fin n → ℝ ↦
        relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ)
        (vcMeasure m n (lam, φ)))
    (z : Fin m → Fin n → ℝ) (φ : VarCompPhi) :
    profileMarginalContour (vcMeasure m n) (vcLikelihood (m := m) (n := n)) Prod.snd z φ =
      (vcMeasure m n (0, φ)).real {w : Fin m → Fin n → ℝ |
        relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd w φ ≤
          relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ} := by
  rw [profileMarginalContour_def]
  have hfib : ∀ lam : ℝ,
      (vcMeasure m n (lam, φ)).real {w : Fin m → Fin n → ℝ |
        relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd w φ ≤
          relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ} =
      (vcMeasure m n (0, φ)).real {w : Fin m → Fin n → ℝ |
        relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd w φ ≤
          relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ} := by
    intro lam
    have hmap := map_relativeProfileLikelihood_vc_eq_zero hm hn lam φ φ (hmeas 0 φ)
    let R := fun w : Fin m → Fin n → ℝ ↦
      relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd w φ
    have hm1 : AEMeasurable R (vcMeasure m n (lam, φ)) := hmeas lam φ
    have hm0 : AEMeasurable R (vcMeasure m n (0, φ)) := hmeas 0 φ
    have h1 : (vcMeasure m n (lam, φ)).real {w | R w ≤ R z} =
        ((vcMeasure m n (lam, φ)).map R).real (Iic (R z)) := by
      rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hm1 measurableSet_Iic]
      rfl
    have h0 : (vcMeasure m n (0, φ)).real {w | R w ≤ R z} =
        ((vcMeasure m n (0, φ)).map R).real (Iic (R z)) := by
      rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hm0 measurableSet_Iic]
      rfl
    rw [h1, hmap, ← h0]
  refine le_antisymm (csSup_le ⟨_, ⟨(0, φ), rfl, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨⟨lam, φ'⟩, hmem, rfl⟩
    have hφ' : φ' = φ := mem_singleton_iff.mp hmem; subst hφ'
    exact (hfib lam).le
  · exact le_csSup ⟨1, by rintro _ ⟨_, _, rfl⟩; exact measureReal_le_one⟩
      ⟨(0, φ), rfl, rfl⟩

private lemma measurable_vcEntry (m n : ℕ) (i : Fin m) (j : Fin n) :
    Measurable (fun z : Fin m → Fin n → ℝ ↦ z i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_vcGroupMean (m n : ℕ) (i : Fin m) :
    Measurable (fun z : Fin m → Fin n → ℝ ↦ vcGroupMean z i) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_vcEntry m n i j)

private lemma measurable_vcOverallMean (m n : ℕ) :
    Measurable (vcOverallMean (m := m) (n := n)) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_vcEntry m n i j)

private lemma measurable_vcSSWithin (m n : ℕ) :
    Measurable (vcSSWithin (m := m) (n := n)) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_vcEntry m n i j).sub (measurable_vcGroupMean m n i)).pow_const 2

private lemma measurable_vcSSBetween (m n : ℕ) :
    Measurable (vcSSBetween (m := m) (n := n)) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_vcGroupMean m n i).sub (measurable_vcOverallMean m n)).pow_const 2)

private lemma measurable_vcProfileLikelihood (m n : ℕ) (φ : VarCompPhi) :
    Measurable (vcProfileLikelihood (m := m) (n := n) φ) := by
  have heq : vcProfileLikelihood (m := m) (n := n) φ = fun z ↦
      (φ.1.1) ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2) *
        (φ.1.1 + (n : ℝ) * φ.1.2) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (vcSSWithin z / φ.1.1 +
          vcSSBetween z / (φ.1.1 + (n : ℝ) * φ.1.2))) := rfl
  rw [heq]
  exact measurable_const.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul (((measurable_vcSSWithin m n).div_const _).add
      ((measurable_vcSSBetween m n).div_const _))))

/-- Almost-sure positivity of `vcSSWithin z` for `0 < m, 1 < n` under `vcMeasure m n θ`. -/
private lemma ae_pos_vcSSWithin {m n : ℕ} (hm : 0 < m) (hn : 1 < n) (θ : ℝ × VarCompPhi) :
    ∀ᵐ z ∂(vcMeasure m n θ), 0 < vcSSWithin z := by
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, zero_lt_one.trans hn⟩
  let j₁ : Fin n := ⟨1, hn⟩
  have hij : j₀ ≠ j₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  let μE : Measure (Fin m → Fin n → ℝ) :=
    Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦
      gaussianReal 0 (.mk θ.2.1.1 θ.2.2.1.le)
  let μT : Measure (Fin m → ℝ) :=
    Measure.pi fun _ : Fin m ↦ gaussianReal 0 (.mk θ.2.1.2 θ.2.2.2)
  have hPT : IsProbabilityMeasure μT := by dsimp only [μT]; infer_instance
  have hPE : IsProbabilityMeasure μE := by dsimp only [μE]; infer_instance
  have hpair_E : μE.map (fun E ↦ (E i₀ j₀, E i₀ j₁)) =
      (gaussianReal 0 (.mk θ.2.1.1 θ.2.2.1.le)).prod
        (gaussianReal 0 (.mk θ.2.1.1 θ.2.2.1.le)) := by
    have hmap_row : μE.map (fun E ↦ E i₀) =
        Measure.pi fun _ : Fin n ↦ gaussianReal 0 (.mk θ.2.1.1 θ.2.2.1.le) :=
      (measurePreserving_eval _ i₀).map_eq
    have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 (.mk θ.2.1.1 θ.2.2.1.le))
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id).indepFun hij
    have hmap_pair := hind.map_prod_eq_prod_map_map (measurable_pi_apply j₀).aemeasurable
      (measurable_pi_apply j₁).aemeasurable
    rw [(measurePreserving_eval _ j₀).map_eq, (measurePreserving_eval _ j₁).map_eq] at hmap_pair
    rw [← hmap_row, Measure.map_map ((measurable_pi_apply j₀).prodMk (measurable_pi_apply j₁))
      (measurable_pi_apply i₀)] at hmap_pair
    exact hmap_pair
  have : NullSingletonClass (gaussianReal 0 (.mk θ.2.1.1 θ.2.2.1.le)) :=
    nullSingletonClass_gaussianReal (mt (congrArg NNReal.toReal) θ.2.2.1.ne')
  have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hmeas_pair : Measurable (fun E : Fin m → Fin n → ℝ ↦ (E i₀ j₀, E i₀ j₁)) :=
    ((measurable_pi_apply j₀).comp (measurable_pi_apply i₀)).prodMk
      ((measurable_pi_apply j₁).comp (measurable_pi_apply i₀))
  have hdiag_E : μE {E | E i₀ j₀ = E i₀ j₁} = 0 := by
    rw [show {E : Fin m → Fin n → ℝ | E i₀ j₀ = E i₀ j₁} =
        (fun E ↦ (E i₀ j₀, E i₀ j₁)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} from rfl,
      ← Measure.map_apply hmeas_pair hdiag_meas, hpair_E, Measure.prod_apply hdiag_meas]
    simp [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} from
      fun x ↦ by ext y; simp [eq_comm], measure_singleton]
  have hae_prod : ∀ᵐ te ∂(μT.prod μE), te.2 i₀ j₀ ≠ te.2 i₀ j₁ := by
    have hm_E : MeasurableSet {E : Fin m → Fin n → ℝ | E i₀ j₀ = E i₀ j₁} :=
      hdiag_meas.preimage hmeas_pair
    rw [ae_iff, show {te : (Fin m → ℝ) × (Fin m → Fin n → ℝ) | ¬ te.2 i₀ j₀ ≠ te.2 i₀ j₁} =
        Prod.snd ⁻¹' {E | E i₀ j₀ = E i₀ j₁} by ext te; simp,
      ← Measure.map_apply measurable_snd hm_E, Measure.map_snd_prod, measure_univ, one_smul]
    exact hdiag_E
  have hmS : MeasurableSet {z : Fin m → Fin n → ℝ | 0 < vcSSWithin z} :=
    measurableSet_lt measurable_const (measurable_vcSSWithin m n)
  rw [ae_iff, vcMeasure_def]
  change (Measure.map _ _) {z : Fin m → Fin n → ℝ | 0 < vcSSWithin z}ᶜ = 0
  rw [Measure.map_apply (measurable_vcMap θ.1 m n) hmS.compl]
  refine measure_mono_null (fun te hte ↦ ?_) (by simpa [ae_iff] using hae_prod)
  simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, not_lt] at hte ⊢
  set z : Fin m → Fin n → ℝ := fun i j ↦ θ.1 + te.1 i + te.2 i j
  have hzero : vcSSWithin z = 0 := le_antisymm hte (vcSSWithin_nonneg z)
  have hsum_i₀ : ∑ j : Fin n, (z i₀ j - vcGroupMean z i₀) ^ 2 = 0 :=
    le_antisymm ((Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i₀)).trans hzero.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h0 : z i₀ j₀ = vcGroupMean z i₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (z i₀ j - vcGroupMean z i₀))
      (Finset.mem_univ j₀)).trans hsum_i₀.le)
    (sq_nonneg _)))
  have h1 : z i₀ j₁ = vcGroupMean z i₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (z i₀ j - vcGroupMean z i₀))
      (Finset.mem_univ j₁)).trans hsum_i₀.le)
    (sq_nonneg _)))
  have hzeq : θ.1 + te.1 i₀ + te.2 i₀ j₀ = θ.1 + te.1 i₀ + te.2 i₀ j₁ :=
    h0.trans h1.symm
  linarith

private abbrev VCRat := {q : ℚ // 0 < q} × {q : ℚ // 0 ≤ q}

private instance : Nonempty VCRat := ⟨(⟨1, by norm_num⟩, ⟨0, le_rfl⟩)⟩

private def toVC (q : VCRat) : VarCompPhi :=
  ⟨((q.1 : ℝ), (q.2 : ℝ)), Rat.cast_pos.mpr q.1.2, Rat.cast_nonneg.mpr q.2.2⟩

private lemma vcProfileFun_continuousAt (m n : ℕ) (S₁ S₂ : ℝ) (φ : VarCompPhi) :
    ContinuousAt (fun p : ℝ × ℝ ↦
      p.1 ^ (-((m : ℝ) * ((n : ℝ) - 1)) / 2) *
        (p.1 + (n : ℝ) * p.2) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (S₁ / p.1 + S₂ / (p.1 + (n : ℝ) * p.2)))) φ.1 := by
  have h1 : φ.1.1 ≠ 0 := φ.2.1.ne'
  have h2 : φ.1.1 + (n : ℝ) * φ.1.2 ≠ 0 := (vcDenom_pos (n := n) φ).ne'
  refine (((continuousAt_fst.rpow continuousAt_const (Or.inl h1)).mul
    ((continuousAt_fst.add (continuousAt_const.mul continuousAt_snd)).rpow
      continuousAt_const (Or.inl h2))).mul
    (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
      ((continuousAt_const.div continuousAt_fst h1).add
        (continuousAt_const.div
          (continuousAt_fst.add (continuousAt_const.mul continuousAt_snd)) h2)))))

private lemma sSup_vcProfileLikelihood_eq_iSup_rat {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {z : Fin m → Fin n → ℝ} (hS₁ : 0 < vcSSWithin z) :
    sSup (Set.range fun φ' : VarCompPhi ↦ vcProfileLikelihood φ' z) =
      ⨆ q : VCRat, vcProfileLikelihood (toVC q) z := by
  have hbdd : BddAbove (Set.range fun φ' : VarCompPhi ↦ vcProfileLikelihood φ' z) :=
    vcProfileLikelihood_bddAbove hm hn hS₁
  have hbdd_q : BddAbove (Set.range fun q : VCRat ↦ vcProfileLikelihood (toVC q) z) :=
    ⟨_, by rintro _ ⟨q, rfl⟩; exact vcProfileLikelihood_le_bound hm hn hS₁ (toVC q)⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨φ, rfl⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have hcont := Metric.continuousAt_iff.mp
      (vcProfileFun_continuousAt m n (vcSSWithin z) (vcSSBetween z) φ) δ hδ
    obtain ⟨r, hr_pos, hr⟩ := hcont
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ :=
      exists_rat_btwn (lt_add_of_pos_right φ.1.1 (by linarith : 0 < r / 2))
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ :=
      exists_rat_btwn (lt_add_of_pos_right φ.1.2 (by linarith : 0 < r / 2))
    have hq₁_pos : 0 < q₁ := by exact_mod_cast (lt_trans φ.2.1 hq₁_lo)
    have hq₂_nn : 0 ≤ q₂ := by exact_mod_cast (le_trans φ.2.2 hq₂_lo.le)
    let q : VCRat := (⟨q₁, hq₁_pos⟩, ⟨q₂, hq₂_nn⟩)
    have hdist : dist ((toVC q).1) φ.1 < r := by
      have h1 : |(q₁ : ℝ) - φ.1.1| < r / 2 := by
        rw [abs_of_pos (sub_pos.mpr hq₁_lo)]; linarith
      have h2 : |(q₂ : ℝ) - φ.1.2| < r / 2 := by
        rw [abs_of_pos (sub_pos.mpr hq₂_lo)]; linarith
      dsimp only [toVC, q]
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using h1.trans (half_lt_self hr_pos),
        by simpa [Real.dist_eq] using h2.trans (half_lt_self hr_pos)⟩
    have hval := hr hdist
    rw [Real.dist_eq, abs_lt] at hval
    have hlt : vcProfileLikelihood φ z < vcProfileLikelihood (toVC q) z + δ := by
      rw [vcProfileLikelihood_def, vcProfileLikelihood_def]
      linarith [hval.1]
    exact hlt.trans_le (add_le_add (le_ciSup hbdd_q q) le_rfl)
  · refine ciSup_le fun q ↦ le_csSup hbdd (mem_range_self (toVC q))

private def vcDenomSup (m n : ℕ) (z : Fin m → Fin n → ℝ) : ℝ :=
  if 0 < vcSSWithin z then ⨆ q : VCRat, vcProfileLikelihood (toVC q) z else 1

private lemma measurable_vcDenomSup {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Measurable (vcDenomSup m n) := by
  refine measurable_of_Iic fun c ↦ ?_
  have hset : (vcDenomSup m n) ⁻¹' Iic c =
      ({z : Fin m → Fin n → ℝ | 0 < vcSSWithin z} ∩
        ⋂ q : VCRat, {z : Fin m → Fin n → ℝ | vcProfileLikelihood (toVC q) z ≤ c}) ∪
      ({z : Fin m → Fin n → ℝ | ¬ 0 < vcSSWithin z} ∩ {z | (1 : ℝ) ≤ c}) := by
    ext z; simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      vcDenomSup]
    by_cases hz : 0 < vcSSWithin z
    · simp only [hz, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and]
      have hbdd : BddAbove (Set.range fun q : VCRat ↦ vcProfileLikelihood (toVC q) z) :=
        ⟨_, by rintro _ ⟨q, rfl⟩; exact vcProfileLikelihood_le_bound hm hn hz (toVC q)⟩
      exact ciSup_le_iff hbdd
    · simp [hz]
  rw [hset]
  have hmS : MeasurableSet {z : Fin m → Fin n → ℝ | 0 < vcSSWithin z} :=
    measurableSet_lt measurable_const (measurable_vcSSWithin m n)
  exact (hmS.inter (MeasurableSet.iInter fun q ↦
    (measurable_vcProfileLikelihood m n (toVC q)) measurableSet_Iic)).union
    (hmS.compl.inter (MeasurableSet.const _))

/-- `AEMeasurable` regularity of `relativeProfileLikelihood vcLikelihood Prod.snd · φ` under
`vcMeasure m n θ` for `0 < m, 1 < n`. -/
theorem aemeasurable_relativeProfileLikelihood_vc {m n : ℕ} (hm : 0 < m) (hn : 1 < n)
    (θ : ℝ × VarCompPhi) (φ : VarCompPhi) :
    AEMeasurable (fun z : Fin m → Fin n → ℝ ↦
      relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ)
      (vcMeasure m n θ) := by
  have hm_fun : Measurable (fun z : Fin m → Fin n → ℝ ↦
      vcProfileLikelihood φ z / vcDenomSup m n z) :=
    (measurable_vcProfileLikelihood m n φ).div (measurable_vcDenomSup hm (zero_lt_one.trans hn))
  refine hm_fun.aemeasurable.congr ?_
  filter_upwards [ae_pos_vcSSWithin hm hn θ] with z hz
  rw [relativeProfileLikelihood_vcLikelihood_eq hm (zero_lt_one.trans hn) hz φ,
    sSup_vcProfileLikelihood_eq_iSup_rat hm (zero_lt_one.trans hn) hz, vcDenomSup]
  simp [hz]

/-- Elimination of `λ` in `profileMarginalContour` (`imreview.tex:1256-1258`): for
`0 < m, 1 < n`, `profileMarginalContour vcMeasure vcLikelihood Prod.snd z φ` evaluates
directly at `λ = 0`. -/
theorem vc_profileMarginalContour_eq_at_zero {m n : ℕ} (hm : 0 < m) (hn : 1 < n)
    (z : Fin m → Fin n → ℝ) (φ : VarCompPhi) :
    profileMarginalContour (vcMeasure m n) (vcLikelihood (m := m) (n := n)) Prod.snd z φ =
      (vcMeasure m n (0, φ)).real {w : Fin m → Fin n → ℝ |
        relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd w φ ≤
          relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φ} :=
  vc_profileMarginalContour_eq_at_zero_aux hm (zero_lt_one.trans hn)
    (fun lam φ' ↦ aemeasurable_relativeProfileLikelihood_vc hm hn (lam, φ') φ') z φ

/-- Exact attainment of the profile likelihood MLE on `VarCompPhi`
when `0 < m, 1 < n, 0 < S₁(z)`. -/
theorem vcProfileLikelihood_attains_max {m n : ℕ} (hm : 0 < m) (hn : 1 < n)
    {z : Fin m → Fin n → ℝ} (hS₁ : 0 < vcSSWithin z) :
    ∃ φHat : VarCompPhi, ∀ φ : VarCompPhi,
      vcProfileLikelihood φ z ≤ vcProfileLikelihood φHat z := by
  let a : ℝ := (m : ℝ) * ((n : ℝ) - 1) / 2
  let b : ℝ := (m : ℝ) / 2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (zero_lt_one.trans hn)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  set S₁ : ℝ := vcSSWithin z
  set S₂ : ℝ := vcSSBetween z
  have hS₂ : 0 ≤ S₂ := vcSSBetween_nonneg z
  have hvc_eq : ∀ φ : VarCompPhi, vcProfileLikelihood φ z =
      (φ.1.1 ^ (-a) * Real.exp (-S₁ / (2 * φ.1.1))) *
        ((φ.1.1 + (n : ℝ) * φ.1.2) ^ (-b) *
          Real.exp (-S₂ / (2 * (φ.1.1 + (n : ℝ) * φ.1.2)))) := by
    intro φ
    rw [vcProfileLikelihood_def]
    have h1 : -(1 / 2 : ℝ) * (S₁ / φ.1.1 + S₂ / (φ.1.1 + (n : ℝ) * φ.1.2)) =
        -S₁ / (2 * φ.1.1) + -S₂ / (2 * (φ.1.1 + (n : ℝ) * φ.1.2)) := by
      field_simp [φ.2.1.ne', (vcDenom_pos (n := n) φ).ne']; ring
    rw [h1, Real.exp_add]
    dsimp only [a, b]
    have hpow1 : -((m : ℝ) * ((n : ℝ) - 1)) / 2 = -((m : ℝ) * ((n : ℝ) - 1) / 2) := by ring
    have hpow2 : -(m : ℝ) / 2 = -((m : ℝ) / 2) := by ring
    rw [hpow1, hpow2]; ring
  by_cases hcase : S₁ / (2 * a) ≤ S₂ / (2 * b)
  · have hS₂_pos : 0 < S₂ := by
      have h1 : 0 < S₁ / (2 * a) := by positivity
      have h2 : 0 < S₂ / (2 * b) := lt_of_lt_of_le h1 hcase
      by_contra hle; push Not at hle
      have : S₂ / (2 * b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (by positivity)
      linarith
    let u₀ : ℝ := S₁ / (2 * a)
    let v₀ : ℝ := S₂ / (2 * b)
    let φHat : VarCompPhi := ⟨(u₀, (v₀ - u₀) / (n : ℝ)),
      by dsimp only [u₀]; positivity,
      div_nonneg (sub_nonneg.mpr hcase) hn_pos.le⟩
    refine ⟨φHat, fun φ ↦ ?_⟩
    rw [hvc_eq φ, hvc_eq φHat]
    have hden_hat : φHat.1.1 + (n : ℝ) * φHat.1.2 = v₀ := by
      dsimp only [φHat]; field_simp [hn_pos.ne']; ring
    have hA_le : φ.1.1 ^ (-a) * Real.exp (-S₁ / (2 * φ.1.1)) ≤
        φHat.1.1 ^ (-a) * Real.exp (-S₁ / (2 * φHat.1.1)) := by
      have hub := rpow_neg_mul_exp_neg_div_le ha hS₁ φ.2.1
      have heq_hat : φHat.1.1 ^ (-a) * Real.exp (-S₁ / (2 * φHat.1.1)) =
          (2 * a / S₁) ^ a * Real.exp (-a) := by
        have hexp_eq : -S₁ / (2 * φHat.1.1) = -a := by
          dsimp only [φHat, u₀]; field_simp [ha.ne', hS₁.ne']
        have hpow_eq : φHat.1.1 ^ (-a) = (2 * a / S₁) ^ a := by
          dsimp only [φHat, u₀]
          rw [← inv_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
        rw [hpow_eq, hexp_eq]
      exact hub.trans_eq heq_hat.symm
    have hB_le : (φ.1.1 + (n : ℝ) * φ.1.2) ^ (-b) *
          Real.exp (-S₂ / (2 * (φ.1.1 + (n : ℝ) * φ.1.2))) ≤
        (φHat.1.1 + (n : ℝ) * φHat.1.2) ^ (-b) *
          Real.exp (-S₂ / (2 * (φHat.1.1 + (n : ℝ) * φHat.1.2))) := by
      have hub := rpow_neg_mul_exp_neg_div_le hb hS₂_pos (vcDenom_pos (n := n) φ)
      have heq_hat : v₀ ^ (-b) * Real.exp (-S₂ / (2 * v₀)) =
          (2 * b / S₂) ^ b * Real.exp (-b) := by
        have hexp_eq : -S₂ / (2 * v₀) = -b := by
          dsimp only [v₀]; field_simp [hb.ne', hS₂_pos.ne']
        have hpow_eq : v₀ ^ (-b) = (2 * b / S₂) ^ b := by
          dsimp only [v₀]
          rw [← inv_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
        rw [hpow_eq, hexp_eq]
      rw [hden_hat]
      exact hub.trans_eq heq_hat.symm
    exact mul_le_mul hA_le hB_le
      (mul_nonneg (Real.rpow_nonneg (vcDenom_pos (n := n) φ).le _) (Real.exp_pos _).le)
      (mul_nonneg (Real.rpow_nonneg φHat.2.1.le _) (Real.exp_pos _).le)
  · push Not at hcase
    let u_star : ℝ := (S₁ + S₂) / (2 * (a + b))
    have hu_star : 0 < u_star := by dsimp only [u_star]; positivity
    let φHat : VarCompPhi := ⟨(u_star, 0), hu_star, le_rfl⟩
    refine ⟨φHat, fun φ ↦ ?_⟩
    set u : ℝ := φ.1.1
    set v : ℝ := φ.1.1 + (n : ℝ) * φ.1.2
    have hu : 0 < u := φ.2.1
    have hv : 0 < v := vcDenom_pos (n := n) φ
    have huv : u ≤ v := le_add_of_nonneg_right (mul_nonneg hn_pos.le φ.2.2)
    let c : ℝ := S₁ / 2 - a * u_star
    have hab_ne : a + b ≠ 0 := (add_pos ha hb).ne'
    have hc : 0 ≤ c := by
      dsimp only [c, u_star]
      have h2 : a * S₂ < b * S₁ := by
        have := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hcase
        linarith
      rw [sub_nonneg, show a * ((S₁ + S₂) / (2 * (a + b))) =
          (a * S₁ + a * S₂) / (2 * (a + b)) by ring,
        show S₁ / 2 = ((a + b) * S₁) / (2 * (a + b)) by field_simp [hab_ne]]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hlog_u : a * Real.log (u_star / u) ≤ a * (u_star / u - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu_star hu)) ha.le
    have hlog_v : b * Real.log (u_star / v) ≤ b * (u_star / v - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu_star hv)) hb.le
    have hinv_le : 0 ≤ c * (u⁻¹ - v⁻¹) :=
      mul_nonneg hc (sub_nonneg.mpr (inv_anti₀ hu huv))
    have hSu : a * u_star + c = S₁ / 2 := by dsimp only [c]; ring
    have hSv : b * u_star - c = S₂ / 2 := by
      dsimp only [c, u_star]; field_simp [hab_ne]; ring
    have hsum_ab : (S₁ + S₂) / (2 * u_star) = a + b := by
      dsimp only [u_star]
      field_simp [hab_ne, (add_pos_of_pos_of_nonneg hS₁ hS₂).ne']
    have halg : a * (u_star / u - 1) + b * (u_star / v - 1) + c * (u⁻¹ - v⁻¹) =
        (S₁ / 2) / u + (S₂ / 2) / v - (S₁ + S₂) / (2 * u_star) := by
      rw [hsum_ab, ← hSu, ← hSv]
      simp only [div_eq_mul_inv]; ring
    have hexp_in : a * Real.log (u_star / u) + b * Real.log (u_star / v) ≤
        (S₁ / 2) / u + (S₂ / 2) / v - (S₁ + S₂) / (2 * u_star) := by linarith
    have hexp := Real.exp_le_exp.mpr hexp_in
    have hlhs_exp : Real.exp (a * Real.log (u_star / u) + b * Real.log (u_star / v)) =
        (u_star / u) ^ a * (u_star / v) ^ b := by
      rw [Real.exp_add, Real.rpow_def_of_pos (div_pos hu_star hu),
        Real.rpow_def_of_pos (div_pos hu_star hv), mul_comm a, mul_comm b]
    have hrhs_exp : Real.exp ((S₁ / 2) / u + (S₂ / 2) / v - (S₁ + S₂) / (2 * u_star)) =
        Real.exp (-((S₁ + S₂) / (2 * u_star))) / Real.exp (-((S₁ / 2) / u + (S₂ / 2) / v)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hlhs_exp, hrhs_exp] at hexp
    have hprod_pos : 0 < Real.exp (-((S₁ / 2) / u + (S₂ / 2) / v)) := Real.exp_pos _
    have hmul_bound := (le_div_iff₀ hprod_pos).mp hexp
    rw [hvc_eq φ, hvc_eq φHat]
    have hhat_simpl : (φHat.1.1 ^ (-a) * Real.exp (-S₁ / (2 * φHat.1.1))) *
        ((φHat.1.1 + (n : ℝ) * φHat.1.2) ^ (-b) *
          Real.exp (-S₂ / (2 * (φHat.1.1 + (n : ℝ) * φHat.1.2)))) =
        u_star ^ (-(a + b)) * Real.exp (-((S₁ + S₂) / (2 * u_star))) := by
      dsimp only [φHat]
      simp only [mul_zero, add_zero]
      rw [show u_star ^ (-a) * Real.exp (-S₁ / (2 * u_star)) *
            (u_star ^ (-b) * Real.exp (-S₂ / (2 * u_star))) =
          (u_star ^ (-a) * u_star ^ (-b)) *
            (Real.exp (-S₁ / (2 * u_star)) * Real.exp (-S₂ / (2 * u_star))) by ring,
        ← Real.rpow_add hu_star, ← Real.exp_add]
      congr 2
      · ring
      · field_simp [hu_star.ne']; ring
    rw [hhat_simpl]
    have hphi_simpl : (u ^ (-a) * Real.exp (-S₁ / (2 * u))) *
        (v ^ (-b) * Real.exp (-S₂ / (2 * v))) =
        u ^ (-a) * v ^ (-b) * Real.exp (-((S₁ / 2) / u + (S₂ / 2) / v)) := by
      rw [show -((S₁ / 2) / u + (S₂ / 2) / v) = -S₁ / (2 * u) + -S₂ / (2 * v) by
          field_simp [hu.ne', hv.ne']; ring,
        Real.exp_add]
      ring
    rw [show φ.1.1 = u from rfl, show φ.1.1 + (n : ℝ) * φ.1.2 = v from rfl, hphi_simpl]
    have hpow_fac : (u_star / u) ^ a * (u_star / v) ^ b =
        u_star ^ (a + b) * (u ^ (-a) * v ^ (-b)) := by
      rw [Real.div_rpow hu_star.le hu.le, Real.div_rpow hu_star.le hv.le,
        Real.rpow_neg hu.le, Real.rpow_neg hv.le, Real.rpow_add hu_star]
      ring
    rw [hpow_fac, mul_assoc] at hmul_bound
    have hmul2 := mul_le_mul_of_nonneg_left hmul_bound (Real.rpow_nonneg hu_star.le (-(a + b)))
    rwa [← mul_assoc, ← mul_assoc, ← Real.rpow_add hu_star, neg_add_cancel, Real.rpow_zero,
      one_mul] at hmul2

private lemma relativeProfileLikelihood_le_one_of_nonneg {Z TT Phi : Type*}
    {p : TT → Z → ℝ} (z : Z) (hnn : ∀ θ, 0 ≤ p θ z) (g : TT → Phi) (φ : Phi) :
    relativeProfileLikelihood p g z φ ≤ 1 := by
  have hR_le : ∀ θ : TT, relativeLikelihood p z θ ≤ 1 := fun θ ↦ by
    rw [relativeLikelihood_def]
    by_cases hbdd : BddAbove (Set.range fun ϑ ↦ p ϑ z)
    · have hs_nn : 0 ≤ sSup (Set.range fun ϑ ↦ p ϑ z) :=
        Real.sSup_nonneg (by rintro _ ⟨ϑ, rfl⟩; exact hnn ϑ)
      rcases hs_nn.eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact (div_le_one hpos).mpr (le_csSup hbdd (mem_range_self θ))
    · simp [Real.sSup_of_not_bddAbove hbdd]
  rw [relativeProfileLikelihood_def]
  exact Real.sSup_le (by rintro _ ⟨θ, _, rfl⟩; exact hR_le θ) zero_le_one

private lemma relativeProfileLikelihood_nonneg_of_nonneg {Z TT Phi : Type*}
    {p : TT → Z → ℝ} (z : Z) (hnn : ∀ θ, 0 ≤ p θ z) (g : TT → Phi) (φ : Phi) :
    0 ≤ relativeProfileLikelihood p g z φ := by
  rw [relativeProfileLikelihood_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨θ, _, rfl⟩
  rw [relativeLikelihood_def]
  exact div_nonneg (hnn θ) (Real.sSup_nonneg (by rintro _ ⟨ϑ, rfl⟩; exact hnn ϑ))

/-- **Contour Normality (`imreview.tex:1257`)**: for `0 < m, 1 < n` and `0 < vcSSWithin z`,
the variance-components profile marginal contour
`profileMarginalContour vcMeasure vcLikelihood Prod.snd z` is a normalized possibility contour
(attaining `1` at the global MLE `(φ̂₁, φ̂₂)`). -/
theorem isPossibilityContour_vcProfileMarginalContour {m n : ℕ} (hm : 0 < m) (hn : 1 < n)
    {z : Fin m → Fin n → ℝ} (hS₁ : 0 < vcSSWithin z) :
    IsPossibilityContour
      (profileMarginalContour (vcMeasure m n) (vcLikelihood (m := m) (n := n)) Prod.snd z) := by
  have h01 : ∀ φ, 0 ≤ profileMarginalContour (vcMeasure m n) (vcLikelihood (m := m) (n := n))
        Prod.snd z φ ∧
      profileMarginalContour (vcMeasure m n) (vcLikelihood (m := m) (n := n))
        Prod.snd z φ ≤ 1 := fun φ ↦ by
    rw [profileMarginalContour_def]
    exact ⟨Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg),
      Real.sSup_le (by rintro _ ⟨_, _, rfl⟩; exact measureReal_le_one) zero_le_one⟩
  obtain ⟨φHat, hmax⟩ := vcProfileLikelihood_attains_max hm hn hS₁
  refine isPossibilityContour_of_exists_eq_one h01 ⟨φHat, le_antisymm (h01 φHat).2 ?_⟩
  have hsup_eq : sSup (Set.range fun φ' : VarCompPhi ↦ vcProfileLikelihood φ' z) =
      vcProfileLikelihood φHat z :=
    le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨φ', rfl⟩; exact hmax φ'))
      (le_csSup (vcProfileLikelihood_bddAbove hm (zero_lt_one.trans hn) hS₁)
        (mem_range_self φHat))
  have hR_one :
      relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φHat = 1 := by
    rw [relativeProfileLikelihood_vcLikelihood_eq hm (zero_lt_one.trans hn) hS₁ φHat,
      hsup_eq, div_self (vcProfileLikelihood_pos φHat z).ne']
  have huniv : {w : Fin m → Fin n → ℝ |
      relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd w φHat ≤
        relativeProfileLikelihood (vcLikelihood (m := m) (n := n)) Prod.snd z φHat} = univ := by
    ext w
    simp only [mem_ofPred_eq, mem_univ, iff_true, hR_one]
    exact relativeProfileLikelihood_le_one_of_nonneg w (fun θ ↦ (vcLikelihood_pos θ w).le)
      Prod.snd φHat
  rw [profileMarginalContour_def]
  refine le_csSup ⟨1, by rintro _ ⟨_, _, rfl⟩; exact measureReal_le_one⟩
    ⟨(0, φHat), rfl, ?_⟩
  dsimp only; rw [huniv, probReal_univ]

/-- **Strong Validity of the Variance-Components Profile Marginal IM (`imreview.tex:1257`)**:
for `0 < m, 1 < n`, `sup_{λ, φ₁, φ₂} P_{λ, φ₁, φ₂}{ π_Z^{pr}(φ₁, φ₂) ≤ α } ≤ α`
for all `α ∈ [0, 1]`. -/
theorem stronglyValid_vcProfileMarginalContour {m n : ℕ} (hm : 0 < m) (hn : 1 < n) :
    ∀ α ∈ Icc (0 : ℝ) 1, sSup (Set.range fun θ : ℝ × VarCompPhi ↦
      (vcMeasure m n θ).real {z : Fin m → Fin n → ℝ |
        profileMarginalContour (vcMeasure m n) (vcLikelihood (m := m) (n := n))
          Prod.snd z θ.2 ≤ α}) ≤ α :=
  stronglyValid_profileMarginalContour
    (fun θ ↦ aemeasurable_relativeProfileLikelihood_vc hm hn θ θ.2)

end VarianceComponents

end Papers.arxiv_2507_09007
