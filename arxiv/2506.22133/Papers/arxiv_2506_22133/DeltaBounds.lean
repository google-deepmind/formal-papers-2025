module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen, Haoyu Song, Young-San Lin, "A
   few good choices", arXiv:2506.22133 (v2), https://arxiv.org/abs/2506.22133. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2506_22133.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Order.Basic

/-!
# Analytic Bounds for $\omega$, $s_1$, $s_2$, and $\delta$

This module proves the analytic properties of the Chernoff decay factor $\omega(\gamma, t)$, the
size-bound functions $s_1(\alpha, t)$ and $s_2(\alpha, t)$, and the threshold factor $\delta(t)$
used in Theorem `thm:generalized-cond` of Song, Nguyen, and Lin, *A few good choices*
(`arXiv:2506.22133v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.22133».omega_antitone_gamma`, `omega_le_pow_gamma`, `tendsto_omega_zero`,
  `omega_antitone_nat`, `omega_le_at_two`: monotonicity and asymptotic decay of
  $\omega(\gamma, t)$.
- `Papers.«arxiv-2506.22133».f1Bound`, `IsS1Feasible`, `s1`, `IsS2Feasible`, `s2`, `delta`:
  analytic objective of the iterative rounding bound, feasible parameter domains, and optimal
  committee-size ratio $\delta(t)$.
- `Papers.«arxiv-2506.22133».exists_s1_feasible_lt_floor_add_one`, `exists_s2_feasible_eq`,
  `min_s1_s2_le_delta_mul`: attainment / near-infimum witnesses for $s_1$, $s_2$, and $\delta$.
- `Papers.«arxiv-2506.22133».one_lt_delta`, `delta_le_475`, `tendsto_delta_one`:
  strict lower bound $1 < \delta(t)$, uniform upper bound $\delta(t) \le 4.75$ for $t \ge 2$, and
  asymptotic limit $\delta(t) \to 1$ as $t \to \infty$.

## Source correspondence

- `intro.tex:81-83` (`thm:generalized-cond`)
- `generalized.tex:413-420` (`eq:delta`, definitions of $s_1$, $s_2$, and $\delta$)
- `appendix.tex:383-411` (`app:pf-thm:generalized-cond`, proof of $\delta(t) \le 4.75$ and
  $\delta(t) \to 1$)
-/

@[expose] public section

namespace Papers.arxiv_2506_22133

/-! ### Analytic properties of `omega` -/

section OmegaProperties

private lemma mul_exp_one_sub_antitone {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * Real.exp (1 - b) ≤ a * Real.exp (1 - a) := by
  have ha_pos : 0 < a := by linarith
  have hba : (b - a) / a ≤ b - a := div_le_self (sub_nonneg.mpr hab) ha
  have hexp1 : (b - a) / a + 1 ≤ Real.exp ((b - a) / a) := Real.add_one_le_exp _
  have hexp2 : Real.exp ((b - a) / a) ≤ Real.exp (b - a) := Real.exp_le_exp.mpr hba
  have hdiv : b / a ≤ Real.exp (b - a) := by
    have hrewrite : (b - a) / a + 1 = b / a := by
      field_simp [ha_pos.ne']
      ring
    linarith
  have hmul : b ≤ a * Real.exp (b - a) := by
    rwa [← div_le_iff₀' ha_pos]
  calc
    b * Real.exp (1 - b) ≤ (a * Real.exp (b - a)) * Real.exp (1 - b) :=
      mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
    _ = a * Real.exp (1 - a) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- For fixed $t \ge 2$, $\omega(\gamma, t)$ is antitone in $\gamma$ on $[1, \infty)$. -/
theorem omega_antitone_gamma {t : ℕ} (ht : 2 ≤ t) {γ₁ γ₂ : ℝ} (h1 : 1 ≤ γ₁)
    (h12 : γ₁ ≤ γ₂) :
    omega γ₂ t ≤ omega γ₁ t := by
  have h2 : 1 ≤ γ₂ := h1.trans h12
  rw [omega_eq_pow h2 ht, omega_eq_pow h1 ht]
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have ht1_pos : 0 < (t : ℝ) - 1 := by linarith
  have hu1 : 1 ≤ γ₁ * (t : ℝ) / ((t : ℝ) - 1) := by
    rw [le_div_iff₀ ht1_pos]
    nlinarith
  have hu12 : γ₁ * (t : ℝ) / ((t : ℝ) - 1) ≤ γ₂ * (t : ℝ) / ((t : ℝ) - 1) := by
    gcongr
  have hbase :
      (γ₂ * (t : ℝ) / ((t : ℝ) - 1)) * Real.exp (1 - γ₂ * (t : ℝ) / ((t : ℝ) - 1)) ≤
        (γ₁ * (t : ℝ) / ((t : ℝ) - 1)) * Real.exp (1 - γ₁ * (t : ℝ) / ((t : ℝ) - 1)) :=
    mul_exp_one_sub_antitone hu1 hu12
  exact pow_le_pow_left₀ (by positivity) hbase (t - 1)

/-- For $\gamma \ge 1$ and $t \ge 2$, $\omega(\gamma, t) \le (\gamma e^{1 - \gamma})^{t - 1}$. -/
theorem omega_le_pow_gamma {γ : ℝ} {t : ℕ} (hγ : 1 ≤ γ) (ht : 2 ≤ t) :
    omega γ t ≤ (γ * Real.exp (1 - γ)) ^ (t - 1) := by
  rw [omega_eq_pow hγ ht]
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have ht1_pos : 0 < (t : ℝ) - 1 := by linarith
  have hgu : γ ≤ γ * (t : ℝ) / ((t : ℝ) - 1) := by
    rw [le_div_iff₀ ht1_pos]
    nlinarith
  have hbase :
      (γ * (t : ℝ) / ((t : ℝ) - 1)) * Real.exp (1 - γ * (t : ℝ) / ((t : ℝ) - 1)) ≤
        γ * Real.exp (1 - γ) :=
    mul_exp_one_sub_antitone hγ hgu
  exact pow_le_pow_left₀ (by positivity) hbase (t - 1)

/-- For any fixed $\gamma > 1$, $\omega(\gamma, t) \to 0$ as $t \to \infty$. -/
theorem tendsto_omega_zero {γ : ℝ} (hγ : 1 < γ) :
    Filter.Tendsto (fun t : ℕ ↦ omega γ t) Filter.atTop (nhds 0) := by
  set r : ℝ := γ * Real.exp (1 - γ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    have hexp : γ < Real.exp (γ - 1) := by
      have h := Real.add_one_lt_exp (show γ - 1 ≠ 0 by linarith)
      linarith
    have hmul : γ * Real.exp (1 - γ) < Real.exp (γ - 1) * Real.exp (1 - γ) :=
      mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
    rwa [← Real.exp_add, show (γ - 1) + (1 - γ) = 0 by ring, Real.exp_zero] at hmul
  have hpow : Filter.Tendsto (fun n : ℕ ↦ r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
  have hsub : Filter.Tendsto (fun t : ℕ ↦ t - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
  have hupper : Filter.Tendsto (fun t : ℕ ↦ r ^ (t - 1)) Filter.atTop (nhds 0) :=
    hpow.comp hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩
    exact (omega_pos hγ.le ht).le
  · refine Filter.eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩
    exact omega_le_pow_gamma hγ.le ht

private lemma omega_succ_le {γ : ℝ} {t : ℕ} (hγ : 2 ≤ γ) (ht : 2 ≤ t) :
    omega γ (t + 1) ≤ omega γ t := by
  have hγ1 : 1 ≤ γ := by linarith
  have ht1 : 2 ≤ t + 1 := by omega
  rw [omega_eq hγ1 ht1, omega_eq hγ1 ht]
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have ht_pos : 0 < (t : ℝ) := by linarith
  have ht1_pos : 0 < (t : ℝ) - 1 := by linarith
  have hexp_eq :
      Real.exp (-(γ * ((t + 1 : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ) + 1)) =
        Real.exp (-(γ * (t : ℝ) - (t : ℝ) + 1)) * Real.exp (1 - γ) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hbase_le : γ * ((t : ℝ) + 1) / (t : ℝ) ≤ γ * (t : ℝ) / ((t : ℝ) - 1) := by
    rw [div_le_div_iff₀ ht_pos ht1_pos]
    nlinarith
  have hpow_le :
      (γ * ((t + 1 : ℕ) : ℝ) / (((t + 1 : ℕ) : ℝ) - 1)) ^ ((t + 1) - 1) ≤
        (γ * ((t : ℝ) + 1) / (t : ℝ)) *
          (γ * (t : ℝ) / ((t : ℝ) - 1)) ^ (t - 1) := by
    have hsimp1 : ((t + 1 : ℕ) : ℝ) - 1 = (t : ℝ) := by
      push_cast
      ring
    have hsimp2 : (t + 1) - 1 = (t - 1) + 1 := by omega
    rw [hsimp1, hsimp2, Nat.cast_add, Nat.cast_one, pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (by positivity) hbase_le (t - 1)
  have hγe_le : γ * Real.exp (1 - γ) ≤ 2 * Real.exp (-1) := by
    simpa [show (1 - 2 : ℝ) = -1 by ring] using
      mul_exp_one_sub_antitone (by norm_num : (1 : ℝ) ≤ 2) hγ
  have he_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_neg1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rcases eq_or_lt_of_le ht with rfl | ht3
  · have h3 :
        Real.exp (-(γ * ((2 + 1 : ℕ) : ℝ) - ((2 + 1 : ℕ) : ℝ) + 1)) *
            (γ * ((2 + 1 : ℕ) : ℝ) / (((2 + 1 : ℕ) : ℝ) - 1)) ^ ((2 + 1) - 1) =
          (Real.exp (-(γ * (2 : ℝ) - (2 : ℝ) + 1)) *
            (γ * (2 : ℝ) / ((2 : ℝ) - 1)) ^ (2 - 1)) *
              ((9 / 8 : ℝ) * (γ * Real.exp (1 - γ))) := by
      rw [hexp_eq]
      push_cast
      ring
    rw [h3]
    have hfactor : (9 / 8 : ℝ) * (γ * Real.exp (1 - γ)) ≤ 1 := by
      calc
        (9 / 8 : ℝ) * (γ * Real.exp (1 - γ)) ≤ (9 / 8 : ℝ) * (2 * Real.exp (-1)) := by
          gcongr
        _ = (9 / 4 : ℝ) / Real.exp 1 := by rw [hexp_neg1]; ring
        _ ≤ (9 / 4 : ℝ) / 2.718 := by
          gcongr
        _ ≤ 1 := by norm_num
    exact mul_le_of_le_one_right (by positivity) hfactor
  · have ht3R : (3 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht3
    have h43 : ((t : ℝ) + 1) / (t : ℝ) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ ht_pos (by norm_num)]
      linarith
    have hgamma_43 : γ * ((t : ℝ) + 1) / (t : ℝ) ≤ γ * (4 / 3) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h43 (by linarith)
    have hfactor : (4 / 3 : ℝ) * (γ * Real.exp (1 - γ)) ≤ 1 := by
      calc
        (4 / 3 : ℝ) * (γ * Real.exp (1 - γ)) ≤ (4 / 3 : ℝ) * (2 * Real.exp (-1)) := by
          gcongr
        _ = (8 / 3 : ℝ) / Real.exp 1 := by rw [hexp_neg1]; ring
        _ ≤ (8 / 3 : ℝ) / 2.718 := by
          gcongr
        _ ≤ 1 := by norm_num
    calc
      Real.exp (-(γ * ((t + 1 : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ) + 1)) *
          (γ * ((t + 1 : ℕ) : ℝ) / (((t + 1 : ℕ) : ℝ) - 1)) ^ ((t + 1) - 1)
        ≤ Real.exp (-(γ * (t : ℝ) - (t : ℝ) + 1)) * Real.exp (1 - γ) *
            ((γ * ((t : ℝ) + 1) / (t : ℝ)) * (γ * (t : ℝ) / ((t : ℝ) - 1)) ^ (t - 1)) := by
          rw [hexp_eq]
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ Real.exp (-(γ * (t : ℝ) - (t : ℝ) + 1)) * Real.exp (1 - γ) *
            ((γ * (4 / 3)) * (γ * (t : ℝ) / ((t : ℝ) - 1)) ^ (t - 1)) := by
          gcongr
      _ = (Real.exp (-(γ * (t : ℝ) - (t : ℝ) + 1)) *
            (γ * (t : ℝ) / ((t : ℝ) - 1)) ^ (t - 1)) *
              ((4 / 3 : ℝ) * (γ * Real.exp (1 - γ))) := by
          ring
      _ ≤ Real.exp (-(γ * (t : ℝ) - (t : ℝ) + 1)) *
            (γ * (t : ℝ) / ((t : ℝ) - 1)) ^ (t - 1) :=
          mul_le_of_le_one_right (by positivity) hfactor

/-- For $\gamma \ge 2$, $\omega(\gamma, t)$ is antitone in $t$ on $\{2, 3, \dots\}$. -/
theorem omega_antitone_nat {γ : ℝ} (hγ : 2 ≤ γ) {t₁ t₂ : ℕ} (ht₁ : 2 ≤ t₁) (h12 : t₁ ≤ t₂) :
    omega γ t₂ ≤ omega γ t₁ := by
  induction h12 with
  | refl => exact le_rfl
  | @step m hm ih => exact (omega_succ_le hγ (ht₁.trans hm)).trans ih

/-- For $\gamma \ge 2$ and $t \ge 2$, $\omega(\gamma, t) \le \omega(\gamma, 2)$. -/
theorem omega_le_at_two {γ : ℝ} {t : ℕ} (hγ : 2 ≤ γ) (ht : 2 ≤ t) :
    omega γ t ≤ omega γ 2 :=
  omega_antitone_nat hγ le_rfl ht

end OmegaProperties

/-! ### Definitions of `f1Bound`, `s1`, `s2`, and `delta` -/

section BoundsDefinitions

/-- The iterative rounding committee-size upper bound
$$\frac{\gamma \tau}{\tau - 1}\cdot\frac{1}{1 - \omega(\gamma, t)\tau}\cdot\frac{t}{\alpha}
+ \log_{\tau}\!\left(\frac{1}{(1 - \omega(\gamma, t)\tau)\alpha}\right).$$ -/
noncomputable def f1Bound (α : ℝ) (t : ℕ) (γ τ : ℝ) : ℝ :=
  (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α) +
    Real.logb τ (1 / ((1 - omega γ t * τ) * α))

lemma f1Bound_def (α : ℝ) (t : ℕ) (γ τ : ℝ) :
    f1Bound α t γ τ =
      (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α) +
        Real.logb τ (1 / ((1 - omega γ t * τ) * α)) :=
  rfl

/-- Feasibility domain for parameters $(\gamma, \tau)$ in the iterative rounding bound $s_1$:
$\gamma \ge 1$, $1 < \tau \le 1 + \gamma t$, and $\tau\,\omega(\gamma, t) < 1$. -/
def IsS1Feasible (t : ℕ) (γ τ : ℝ) : Prop :=
  1 ≤ γ ∧ 1 < τ ∧ τ ≤ 1 + γ * (t : ℝ) ∧ τ * omega γ t < 1

lemma isS1Feasible_def (t : ℕ) (γ τ : ℝ) :
    IsS1Feasible t γ τ = (1 ≤ γ ∧ 1 < τ ∧ τ ≤ 1 + γ * (t : ℝ) ∧ τ * omega γ t < 1) :=
  rfl

@[simp, grind =]
lemma isS1Feasible_iff {t : ℕ} {γ τ : ℝ} :
    IsS1Feasible t γ τ ↔ 1 ≤ γ ∧ 1 < τ ∧ τ ≤ 1 + γ * (t : ℝ) ∧ τ * omega γ t < 1 :=
  Iff.rfl

/-- The optimal iterative-rounding committee size bound $s_1(\alpha, t)$. -/
noncomputable def s1 (α : ℝ) (t : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ γ τ, IsS1Feasible t γ τ ∧ v = f1Bound α t γ τ}

lemma s1_def (α : ℝ) (t : ℕ) :
    s1 α t = sInf {v : ℝ | ∃ γ τ, IsS1Feasible t γ τ ∧ v = f1Bound α t γ τ} :=
  rfl

/-- Feasibility domain for parameters $(\gamma, B)$ in the repeated-sampling bound $s_2$:
$\gamma \ge 1$, $B \ge \gamma t$, and $\gamma t / B + \omega(\gamma, t) \le \alpha$. -/
def IsS2Feasible (α : ℝ) (t : ℕ) (γ : ℝ) (B : ℕ) : Prop :=
  1 ≤ γ ∧ γ * (t : ℝ) ≤ (B : ℝ) ∧ γ * (t : ℝ) / (B : ℝ) + omega γ t ≤ α

lemma isS2Feasible_def (α : ℝ) (t : ℕ) (γ : ℝ) (B : ℕ) :
    IsS2Feasible α t γ B =
      (1 ≤ γ ∧ γ * (t : ℝ) ≤ (B : ℝ) ∧ γ * (t : ℝ) / (B : ℝ) + omega γ t ≤ α) :=
  rfl

@[simp, grind =]
lemma isS2Feasible_iff {α : ℝ} {t : ℕ} {γ : ℝ} {B : ℕ} :
    IsS2Feasible α t γ B ↔
      1 ≤ γ ∧ γ * (t : ℝ) ≤ (B : ℝ) ∧ γ * (t : ℝ) / (B : ℝ) + omega γ t ≤ α :=
  Iff.rfl

/-- The optimal repeated-sampling committee size bound $s_2(\alpha, t)$. -/
noncomputable def s2 (α : ℝ) (t : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ γ B, IsS2Feasible α t γ B ∧ v = (B : ℝ)}

lemma s2_def (α : ℝ) (t : ℕ) :
    s2 α t = sInf {v : ℝ | ∃ γ B, IsS2Feasible α t γ B ∧ v = (B : ℝ)} :=
  rfl

/-- The normalized size-bound factor
$\delta(t) = \sup_{\alpha \in (0, 1]} \min\{s_1(\alpha, t)/(t/\alpha),
s_2(\alpha, t)/(t/\alpha)\}$. -/
noncomputable def delta (t : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ α ∈ Set.Ioc (0 : ℝ) 1,
    r = min (s1 α t / ((t : ℝ) / α)) (s2 α t / ((t : ℝ) / α))}

lemma delta_def (t : ℕ) :
    delta t =
      sSup {r : ℝ | ∃ α ∈ Set.Ioc (0 : ℝ) 1,
        r = min (s1 α t / ((t : ℝ) / α)) (s2 α t / ((t : ℝ) / α))} :=
  rfl

end BoundsDefinitions

/-! ### Elementary numerical bounds and feasibility helpers -/

section FeasibilityAndHelpers

private lemma mul_log_inv_le_inv_exp {u : ℝ} (hu : 0 < u) :
    u * Real.log (1 / u) ≤ 1 / Real.exp 1 := by
  have hpos : 0 < 1 / (u * Real.exp 1) := by positivity
  have hlog : Real.log (1 / (u * Real.exp 1)) ≤ 1 / (u * Real.exp 1) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  have hrew : Real.log (1 / (u * Real.exp 1)) = Real.log (1 / u) - 1 := by
    rw [show 1 / (u * Real.exp 1) = (1 / u) / Real.exp 1 by ring,
      Real.log_div (one_div_ne_zero hu.ne') (Real.exp_ne_zero 1), Real.log_exp]
  have hle : Real.log (1 / u) ≤ 1 / (u * Real.exp 1) := by linarith
  calc
    u * Real.log (1 / u) ≤ u * (1 / (u * Real.exp 1)) :=
      mul_le_mul_of_nonneg_left hle hu.le
    _ = 1 / Real.exp 1 := by field_simp [hu.ne']

private lemma omega_seven_halves_two_lt : omega (7 / 2) 2 < 7 / 403 := by
  rw [omega_eq (by norm_num : (1 : ℝ) ≤ 7 / 2) le_rfl]
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he6 : (403 : ℝ) < Real.exp 6 := by
    have hpow : (2.718 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := by gcongr
    have h403 : (403 : ℝ) < (2.718 : ℝ) ^ 6 := by norm_num
    have hexp6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
      simp [← Real.exp_nat_mul]
    linarith
  have hcalc :
      Real.exp (-((7 / 2 : ℝ) * ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1)) *
          ((7 / 2 : ℝ) * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) ^ (2 - 1) =
        7 / Real.exp 6 := by
    rw [show -((7 / 2 : ℝ) * ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) = -6 by norm_num,
      show ((7 / 2 : ℝ) * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) ^ (2 - 1) = (7 : ℝ) by norm_num,
      Real.exp_neg]
    ring
  rw [hcalc]
  exact div_lt_div_of_pos_left (by norm_num) (by norm_num) he6

private lemma omega_five_halves_two_lt : omega (5 / 2) 2 < 5 / 54 := by
  rw [omega_eq (by norm_num : (1 : ℝ) ≤ 5 / 2) le_rfl]
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he4 : (54 : ℝ) < Real.exp 4 := by
    have hpow : (2.718 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
    have h54 : (54 : ℝ) < (2.718 : ℝ) ^ 4 := by norm_num
    have hexp4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      simp [← Real.exp_nat_mul]
    linarith
  have hcalc :
      Real.exp (-((5 / 2 : ℝ) * ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1)) *
          ((5 / 2 : ℝ) * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) ^ (2 - 1) =
        5 / Real.exp 4 := by
    rw [show -((5 / 2 : ℝ) * ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) = -4 by norm_num,
      show ((5 / 2 : ℝ) * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) ^ (2 - 1) = (5 : ℝ) by norm_num,
      Real.exp_neg]
    ring
  rw [hcalc]
  exact div_lt_div_of_pos_left (by norm_num) (by norm_num) he4

private lemma feasible_seven_halves_seven {t : ℕ} (ht : 2 ≤ t) :
    IsS1Feasible t (7 / 2) 7 := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hom : omega (7 / 2) t < 7 / 403 :=
    lt_of_le_of_lt (omega_le_at_two (by norm_num) ht) omega_seven_halves_two_lt
  refine ⟨by norm_num, by norm_num, by linarith, ?_⟩
  linarith

private lemma log_seven_gt : (9 / 5 : ℝ) < Real.log 7 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp9 : Real.exp 9 < (7 : ℝ) ^ 5 := by
    have hpow : (Real.exp 1) ^ 9 < (2.72 : ℝ) ^ 9 := by gcongr
    have hcmp : (2.72 : ℝ) ^ 9 < (7 : ℝ) ^ 5 := by norm_num
    have he9 : Real.exp 9 = (Real.exp 1) ^ 9 := by
      simp [← Real.exp_nat_mul]
    linarith
  have hlog : (9 : ℝ) < 5 * Real.log 7 := by
    have hlt := Real.log_lt_log (Real.exp_pos 9) hexp9
    rwa [Real.log_exp, Real.log_pow] at hlt
  linarith

private lemma log_ten_lt : Real.log 10 < 5 / 2 := by
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp5 : (10 : ℝ) ^ 2 < Real.exp 5 := by
    have hpow : (2.718 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
    have hcmp : (10 : ℝ) ^ 2 < (2.718 : ℝ) ^ 5 := by norm_num
    have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
      simp [← Real.exp_nat_mul]
    linarith
  have hlog : 2 * Real.log 10 < 5 := by
    have hlt := Real.log_lt_log (by positivity) hexp5
    rwa [Real.log_pow, Real.log_exp] at hlt
  linarith

lemma s1_set_nonempty {t : ℕ} (ht : 2 ≤ t) :
    ∃ γ τ, IsS1Feasible t γ τ :=
  ⟨7 / 2, 7, feasible_seven_halves_seven ht⟩

private lemma f1Bound_logb_nonneg {α : ℝ} {t : ℕ} {γ τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : 2 ≤ t) (hfeas : IsS1Feasible t γ τ) :
    0 ≤ Real.logb τ (1 / ((1 - omega γ t * τ) * α)) := by
  rcases hfeas with ⟨hγ, hτ1, -, hτω⟩
  have hom_pos : 0 < omega γ t := omega_pos hγ ht
  have hden_pos : 0 < 1 - omega γ t * τ := by linarith
  have hden_lt : 1 - omega γ t * τ < 1 := by
    have : 0 < omega γ t * τ := by positivity
    linarith
  have hprod_pos : 0 < (1 - omega γ t * τ) * α := by positivity
  have hprod_le : (1 - omega γ t * τ) * α ≤ 1 := by nlinarith
  have harg_ge : 1 ≤ 1 / ((1 - omega γ t * τ) * α) := (one_le_div hprod_pos).mpr hprod_le
  exact Real.logb_nonneg hτ1 harg_ge

lemma f1Bound_gt_div {α : ℝ} {t : ℕ} {γ τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : 2 ≤ t) (hfeas : IsS1Feasible t γ τ) :
    (t : ℝ) / α < f1Bound α t γ τ := by
  rcases hfeas with ⟨hγ, hτ1, hτ_ub, hτω⟩
  have hom_pos : 0 < omega γ t := omega_pos hγ ht
  have hden_pos : 0 < 1 - omega γ t * τ := by linarith
  have hden_lt : 1 - omega γ t * τ < 1 := by
    have : 0 < omega γ t * τ := by positivity
    linarith
  have hcoef1 : 1 < γ * τ / (τ - 1) := by
    rw [one_lt_div (by linarith)]
    nlinarith
  have hcoef2 : 1 < 1 / (1 - omega γ t * τ) := (one_lt_div hden_pos).mpr hden_lt
  have hmain : (t : ℝ) / α < (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α) := by
    have ht_pos : 0 < (t : ℝ) := by
      have : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
      linarith
    have hdiv_pos : 0 < (t : ℝ) / α := div_pos ht_pos hα0
    have hprod : 1 < (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) := by nlinarith
    simpa [one_mul] using mul_lt_mul_of_pos_right hprod hdiv_pos
  have hlog : 0 ≤ Real.logb τ (1 / ((1 - omega γ t * τ) * α)) :=
    f1Bound_logb_nonneg hα0 hα1 ht ⟨hγ, hτ1, hτ_ub, hτω⟩
  rw [f1Bound_def]
  linarith

lemma s1_bddBelow {α : ℝ} {t : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) :
    BddBelow {v : ℝ | ∃ γ τ, IsS1Feasible t γ τ ∧ v = f1Bound α t γ τ} := by
  refine ⟨(t : ℝ) / α, ?_⟩
  rintro v ⟨γ, τ, hfeas, rfl⟩
  exact (f1Bound_gt_div hα0 hα1 ht hfeas).le

lemma s1_le_of_feasible {α : ℝ} {t : ℕ} {γ τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t)
    (hfeas : IsS1Feasible t γ τ) :
    s1 α t ≤ f1Bound α t γ τ := by
  rw [s1_def]
  exact csInf_le (s1_bddBelow hα0 hα1 ht) ⟨γ, τ, hfeas, rfl⟩

lemma s1_nonneg {α : ℝ} {t : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) :
    0 ≤ s1 α t := by
  rcases s1_set_nonempty ht with ⟨γ, τ, hfeas⟩
  have hne : {v : ℝ | ∃ γ τ, IsS1Feasible t γ τ ∧ v = f1Bound α t γ τ}.Nonempty :=
    ⟨f1Bound α t γ τ, γ, τ, hfeas, rfl⟩
  rw [s1_def]
  refine le_csInf hne ?_
  rintro v ⟨γ', τ', hfeas', rfl⟩
  have hdiv_nn : 0 ≤ (t : ℝ) / α := by positivity
  exact hdiv_nn.trans (f1Bound_gt_div hα0 hα1 ht hfeas').le

lemma s2_set_nonempty {α : ℝ} {t : ℕ} (hα0 : 0 < α) (ht : 2 ≤ t) :
    ∃ γ B, IsS2Feasible α t γ B := by
  set x : ℝ := max 2 (12 / α)
  set γ : ℝ := 1 + x
  have hx2 : 2 ≤ x := le_max_left _ _
  have hx12 : 12 / α ≤ x := le_max_right _ _
  have hx_pos : 0 < x := by linarith
  have hγ1 : 1 ≤ γ := by linarith
  have hexp_half : 1 + x / 2 ≤ Real.exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2)
    linarith
  have hexp_sq : x ^ 2 / 4 ≤ Real.exp x := by
    have hsq : (1 + x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hexp_half 2
    have heq : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hlow : x ^ 2 / 4 ≤ (1 + x / 2) ^ 2 := by nlinarith
    linarith
  have hbase_le : γ * Real.exp (1 - γ) ≤ α / 2 := by
    have h1x : γ ≤ (3 / 2) * x := by
      change 1 + x ≤ (3 / 2) * x
      linarith
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hrew : γ * Real.exp (1 - γ) = γ / Real.exp x := by
      rw [show 1 - γ = -x by change 1 - (1 + x) = -x; ring, Real.exp_neg, div_eq_mul_inv]
    rw [hrew]
    calc
      γ / Real.exp x ≤ ((3 / 2) * x) / (x ^ 2 / 4) := by
        exact div_le_div₀ (by positivity) h1x (by positivity) hexp_sq
      _ = 6 / x := by
        field_simp [hx_pos.ne']
        ring
      _ ≤ 6 / (12 / α) := by
        gcongr
      _ = α / 2 := by
        field_simp [hα0.ne']
        ring
  have hbase_le_one : γ * Real.exp (1 - γ) ≤ 1 := by
    have hexp_ge : γ < Real.exp x := by
      have h1 := Real.add_one_lt_exp (show x ≠ 0 by linarith)
      linarith
    have hrew : γ * Real.exp (1 - γ) = γ / Real.exp x := by
      rw [show 1 - γ = -x by change 1 - (1 + x) = -x; ring, Real.exp_neg, div_eq_mul_inv]
    rw [hrew]
    exact (div_le_one (Real.exp_pos x)).mpr hexp_ge.le
  have hom_le : omega γ t ≤ α / 2 := by
    calc
      omega γ t ≤ (γ * Real.exp (1 - γ)) ^ (t - 1) := omega_le_pow_gamma hγ1 ht
      _ ≤ (γ * Real.exp (1 - γ)) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) hbase_le_one (by omega)
      _ = γ * Real.exp (1 - γ) := pow_one _
      _ ≤ α / 2 := hbase_le
  set M : ℝ := max (γ * (t : ℝ)) (2 * γ * (t : ℝ) / α)
  set B : ℕ := Nat.ceil M
  have hMB : M ≤ (B : ℝ) := Nat.le_ceil M
  have ht_pos : 0 < (t : ℝ) := by
    have : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hB_pos : 0 < (B : ℝ) := hM_pos.trans_le hMB
  have hγt_le : γ * (t : ℝ) ≤ (B : ℝ) := (le_max_left _ _).trans hMB
  have h2_le : 2 * γ * (t : ℝ) / α ≤ (B : ℝ) := (le_max_right _ _).trans hMB
  have hdiv_le : γ * (t : ℝ) / (B : ℝ) ≤ α / 2 := by
    rw [div_le_iff₀ hB_pos]
    have hmul := mul_le_mul_of_nonneg_left h2_le (by positivity : 0 ≤ α / 2)
    have heq : (α / 2) * (2 * γ * (t : ℝ) / α) = γ * (t : ℝ) := by
      field_simp [hα0.ne']
    linarith
  refine ⟨γ, B, hγ1, hγt_le, ?_⟩
  linarith

lemma s2_bddBelow (α : ℝ) (t : ℕ) :
    BddBelow {v : ℝ | ∃ γ B, IsS2Feasible α t γ B ∧ v = (B : ℝ)} := by
  refine ⟨0, ?_⟩
  rintro v ⟨γ, B, -, rfl⟩
  exact Nat.cast_nonneg B

lemma s2_le_of_feasible {α : ℝ} {t : ℕ} {γ : ℝ} {B : ℕ} (hfeas : IsS2Feasible α t γ B) :
    s2 α t ≤ (B : ℝ) := by
  rw [s2_def]
  exact csInf_le (s2_bddBelow α t) ⟨γ, B, hfeas, rfl⟩

lemma s2_nonneg (α : ℝ) (t : ℕ) : 0 ≤ s2 α t := by
  rw [s2_def]
  by_cases hne : {v : ℝ | ∃ γ B, IsS2Feasible α t γ B ∧ v = (B : ℝ)}.Nonempty
  · refine le_csInf hne ?_
    rintro v ⟨γ, B, -, rfl⟩
    exact Nat.cast_nonneg B
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

end FeasibilityAndHelpers

/-! ### Attainment and `4.75` uniform bound -/

section AttainmentAndUpperBound

private lemma min_ratio_le_475_region1 {α : ℝ} {t : ℕ} (hα0 : 0 < α) (hα10 : α ≤ 1 / 10)
    (ht : 2 ≤ t) :
    s1 α t / ((t : ℝ) / α) ≤ 4.75 := by
  have hα1 : α ≤ 1 := by linarith
  have hfeas : IsS1Feasible t (7 / 2) 7 := feasible_seven_halves_seven ht
  have hs1_le : s1 α t ≤ f1Bound α t (7 / 2) 7 := s1_le_of_feasible hα0 hα1 ht hfeas
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have ht_pos : 0 < (t : ℝ) := by linarith
  have hdiv_pos : 0 < (t : ℝ) / α := div_pos ht_pos hα0
  have hom_pos : 0 < omega (7 / 2) t := omega_pos (by norm_num) ht
  have hom_lt : omega (7 / 2) t < 7 / 403 :=
    lt_of_le_of_lt (omega_le_at_two (by norm_num) ht) omega_seven_halves_two_lt
  have h7om_lt : omega (7 / 2) t * 7 < 49 / 403 := by linarith
  have hden_gt : 354 / 403 < 1 - omega (7 / 2) t * 7 := by linarith
  have hden_lt : 1 - omega (7 / 2) t * 7 < 1 := by linarith
  have hden_pos : 0 < 1 - omega (7 / 2) t * 7 := by linarith
  have hmain_term :
      ((7 / 2 : ℝ) * 7 / (7 - 1)) * (1 / (1 - omega (7 / 2) t * 7)) ≤ 19747 / 4248 := by
    have h1 : (7 / 2 : ℝ) * 7 / (7 - 1) = 49 / 12 := by norm_num
    have h2 : 1 / (1 - omega (7 / 2) t * 7) ≤ 403 / 354 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    rw [h1]
    nlinarith
  have hlog_den_num :
      Real.log (1 / ((1 - omega (7 / 2) t * 7) * α)) =
        Real.log (1 / (1 - omega (7 / 2) t * 7)) + Real.log (1 / α) := by
    rw [show 1 / ((1 - omega (7 / 2) t * 7) * α) =
        (1 / (1 - omega (7 / 2) t * 7)) * (1 / α) by field_simp]
    exact Real.log_mul (one_div_ne_zero hden_pos.ne') (one_div_ne_zero hα0.ne')
  have hlog_part1 : α * Real.log (1 / (1 - omega (7 / 2) t * 7)) ≤ 49 / 3540 := by
    have harg_le : 1 / (1 - omega (7 / 2) t * 7) ≤ 403 / 354 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have hle1 : Real.log (1 / (1 - omega (7 / 2) t * 7)) ≤ Real.log (403 / 354) :=
      Real.log_le_log (by positivity) harg_le
    have hle2 : Real.log (403 / 354) ≤ 403 / 354 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hle3 : Real.log (1 / (1 - omega (7 / 2) t * 7)) ≤ 49 / 354 := by linarith
    nlinarith
  have hlog_part2 : α * Real.log (1 / α) ≤ 50 / 1359 + 1 / 4 := by
    have hrew : Real.log (1 / α) = Real.log (1 / (10 * α)) + Real.log 10 := by
      rw [show 1 / α = (1 / (10 * α)) * 10 by field_simp [hα0.ne']]
      exact Real.log_mul (by positivity) (by norm_num)
    have hm : (10 * α) * Real.log (1 / (10 * α)) ≤ 1 / Real.exp 1 :=
      mul_log_inv_le_inv_exp (by positivity)
    have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he_inv : 1 / Real.exp 1 ≤ 500 / 1359 := by
      rw [div_le_iff₀ (Real.exp_pos 1)]
      nlinarith
    have hterm1 : α * Real.log (1 / (10 * α)) ≤ 50 / 1359 := by
      have hmul :
          α * Real.log (1 / (10 * α)) = (1 / 10) * ((10 * α) * Real.log (1 / (10 * α))) := by
        ring
      linarith
    have hterm2 : α * Real.log 10 ≤ 1 / 4 := by
      have h10 : Real.log 10 < 5 / 2 := log_ten_lt
      nlinarith
    rw [hrew, mul_add]
    linarith
  have hlog_num_le :
      α * Real.log (1 / ((1 - omega (7 / 2) t * 7) * α)) ≤ 49 / 3540 + 50 / 1359 + 1 / 4 := by
    rw [hlog_den_num, mul_add]
    linarith
  have hlog_den_gt : (18 / 5 : ℝ) ≤ (t : ℝ) * Real.log 7 := by
    have h7 := log_seven_gt
    nlinarith
  have hlog_term_le :
      (α / (t : ℝ)) * Real.logb 7 (1 / ((1 - omega (7 / 2) t * 7) * α)) ≤
        (49 / 3540 + 50 / 1359 + 1 / 4) / (18 / 5) := by
    have hrew :
        (α / (t : ℝ)) * Real.logb 7 (1 / ((1 - omega (7 / 2) t * 7) * α)) =
          (α * Real.log (1 / ((1 - omega (7 / 2) t * 7) * α))) / ((t : ℝ) * Real.log 7) := by
      rw [Real.logb]
      ring
    rw [hrew]
    exact div_le_div₀ (by norm_num) hlog_num_le (by norm_num) hlog_den_gt
  have hf1_div :
      f1Bound α t (7 / 2) 7 / ((t : ℝ) / α) =
        ((7 / 2 : ℝ) * 7 / (7 - 1)) * (1 / (1 - omega (7 / 2) t * 7)) +
          (α / (t : ℝ)) * Real.logb 7 (1 / ((1 - omega (7 / 2) t * 7) * α)) := by
    rw [f1Bound_def]
    field_simp [ht_pos.ne', hα0.ne']
  calc
    s1 α t / ((t : ℝ) / α) ≤ f1Bound α t (7 / 2) 7 / ((t : ℝ) / α) :=
      div_le_div_of_nonneg_right hs1_le hdiv_pos.le
    _ ≤ 19747 / 4248 + (49 / 3540 + 50 / 1359 + 1 / 4) / (18 / 5) := by
      rw [hf1_div]
      exact add_le_add hmain_term hlog_term_le
    _ ≤ 4.75 := by norm_num

private lemma min_ratio_le_475_region2 {α : ℝ} {t : ℕ} (hα10 : 1 / 10 ≤ α) (hα2 : α ≤ 1 / 2)
    (ht : 2 ≤ t) :
    s2 α t / ((t : ℝ) / α) ≤ 4.75 := by
  have hα0 : 0 < α := by linarith
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have ht_pos : 0 < (t : ℝ) := by linarith
  have hom_lt : omega (7 / 2) t < 7 / 403 :=
    lt_of_le_of_lt (omega_le_at_two (by norm_num) ht) omega_seven_halves_two_lt
  have hden_pos : 0 < α - omega (7 / 2) t := by linarith
  set x : ℝ := (7 / 2) * (t : ℝ) / (α - omega (7 / 2) t)
  set B : ℕ := Nat.ceil x
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ (B : ℝ) := Nat.le_ceil x
  have hB_lt : (B : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have hB_pos : 0 < (B : ℝ) := hx_pos.trans_le hx_le
  have hden_lt_one : α - omega (7 / 2) t ≤ 1 := by
    have := omega_pos (by norm_num : (1 : ℝ) ≤ 7 / 2) ht
    linarith
  have hγt_le : (7 / 2) * (t : ℝ) ≤ (B : ℝ) := by
    have : (7 / 2) * (t : ℝ) ≤ x := by
      rw [le_div_iff₀ hden_pos]
      nlinarith
    exact this.trans hx_le
  have hfeas : IsS2Feasible α t (7 / 2) B := by
    refine ⟨by norm_num, hγt_le, ?_⟩
    have hdiv : (7 / 2) * (t : ℝ) / (B : ℝ) ≤ α - omega (7 / 2) t := by
      rw [div_le_iff₀ hB_pos]
      have h1 : (7 / 2) * (t : ℝ) = (α - omega (7 / 2) t) * x := by
        dsimp [x]
        field_simp [hden_pos.ne']
      nlinarith
    linarith
  have hs2_le : s2 α t ≤ (B : ℝ) := s2_le_of_feasible hfeas
  have hdiv_pos : 0 < (t : ℝ) / α := div_pos ht_pos hα0
  have hα_ratio : α / (α - omega (7 / 2) t) ≤ 403 / 333 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  calc
    s2 α t / ((t : ℝ) / α) ≤ (B : ℝ) / ((t : ℝ) / α) :=
      div_le_div_of_nonneg_right hs2_le hdiv_pos.le
    _ ≤ (x + 1) / ((t : ℝ) / α) :=
      div_le_div_of_nonneg_right hB_lt.le hdiv_pos.le
    _ = (7 / 2) * (α / (α - omega (7 / 2) t)) + α / (t : ℝ) := by
      dsimp [x]
      field_simp [ht_pos.ne', hα0.ne', hden_pos.ne']
    _ ≤ (7 / 2) * (403 / 333) + (1 / 2) / 2 := by
      have hαt : α / (t : ℝ) ≤ (1 / 2) / 2 := div_le_div₀ (by norm_num) hα2 (by norm_num) htR
      linarith
    _ ≤ 4.75 := by norm_num

private lemma min_ratio_le_475_region3 {α : ℝ} {t : ℕ} (hα2 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (ht : 2 ≤ t) :
    s2 α t / ((t : ℝ) / α) ≤ 4.75 := by
  have hα0 : 0 < α := by linarith
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have ht_pos : 0 < (t : ℝ) := by linarith
  have hom_lt : omega (5 / 2) t < 5 / 54 :=
    lt_of_le_of_lt (omega_le_at_two (by norm_num) ht) omega_five_halves_two_lt
  have hden_pos : 0 < α - omega (5 / 2) t := by linarith
  set x : ℝ := (5 / 2) * (t : ℝ) / (α - omega (5 / 2) t)
  set B : ℕ := Nat.ceil x
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ (B : ℝ) := Nat.le_ceil x
  have hB_lt : (B : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have hB_pos : 0 < (B : ℝ) := hx_pos.trans_le hx_le
  have hden_lt_one : α - omega (5 / 2) t ≤ 1 := by
    have := omega_pos (by norm_num : (1 : ℝ) ≤ 5 / 2) ht
    linarith
  have hγt_le : (5 / 2) * (t : ℝ) ≤ (B : ℝ) := by
    have : (5 / 2) * (t : ℝ) ≤ x := by
      rw [le_div_iff₀ hden_pos]
      nlinarith
    exact this.trans hx_le
  have hfeas : IsS2Feasible α t (5 / 2) B := by
    refine ⟨by norm_num, hγt_le, ?_⟩
    have hdiv : (5 / 2) * (t : ℝ) / (B : ℝ) ≤ α - omega (5 / 2) t := by
      rw [div_le_iff₀ hB_pos]
      have h1 : (5 / 2) * (t : ℝ) = (α - omega (5 / 2) t) * x := by
        dsimp [x]
        field_simp [hden_pos.ne']
      nlinarith
    linarith
  have hs2_le : s2 α t ≤ (B : ℝ) := s2_le_of_feasible hfeas
  have hdiv_pos : 0 < (t : ℝ) / α := div_pos ht_pos hα0
  have hα_ratio : α / (α - omega (5 / 2) t) ≤ 27 / 22 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  calc
    s2 α t / ((t : ℝ) / α) ≤ (B : ℝ) / ((t : ℝ) / α) :=
      div_le_div_of_nonneg_right hs2_le hdiv_pos.le
    _ ≤ (x + 1) / ((t : ℝ) / α) :=
      div_le_div_of_nonneg_right hB_lt.le hdiv_pos.le
    _ = (5 / 2) * (α / (α - omega (5 / 2) t)) + α / (t : ℝ) := by
      dsimp [x]
      field_simp [ht_pos.ne', hα0.ne', hden_pos.ne']
    _ ≤ (5 / 2) * (27 / 22) + 1 / 2 := by
      have hαt : α / (t : ℝ) ≤ 1 / 2 := div_le_div₀ (by norm_num) hα1 (by norm_num) htR
      linarith
    _ ≤ 4.75 := by norm_num

private lemma min_ratio_le_475 {α : ℝ} {t : ℕ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (ht : 2 ≤ t) :
    min (s1 α t / ((t : ℝ) / α)) (s2 α t / ((t : ℝ) / α)) ≤ 4.75 := by
  rcases hα with ⟨hα0, hα1⟩
  by_cases h10 : α ≤ 1 / 10
  · exact (min_le_left _ _).trans (min_ratio_le_475_region1 hα0 h10 ht)
  · by_cases h2 : α ≤ 1 / 2
    · exact (min_le_right _ _).trans (min_ratio_le_475_region2 (le_of_not_ge h10) h2 ht)
    · exact (min_le_right _ _).trans (min_ratio_le_475_region3 (le_of_not_ge h2) hα1 ht)

lemma delta_bddAbove {t : ℕ} (ht : 2 ≤ t) :
    BddAbove {r : ℝ | ∃ α ∈ Set.Ioc (0 : ℝ) 1,
      r = min (s1 α t / ((t : ℝ) / α)) (s2 α t / ((t : ℝ) / α))} := by
  refine ⟨4.75, ?_⟩
  rintro r ⟨α, hα, rfl⟩
  exact min_ratio_le_475 hα ht

lemma delta_set_nonempty (t : ℕ) :
    {r : ℝ | ∃ α ∈ Set.Ioc (0 : ℝ) 1,
      r = min (s1 α t / ((t : ℝ) / α)) (s2 α t / ((t : ℝ) / α))}.Nonempty :=
  ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩

lemma min_ratio_le_delta {α : ℝ} {t : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) :
    min (s1 α t / ((t : ℝ) / α)) (s2 α t / ((t : ℝ) / α)) ≤ delta t := by
  rw [delta_def]
  exact le_csSup (delta_bddAbove ht) ⟨α, ⟨hα0, hα1⟩, rfl⟩

/-- For $\alpha \in (0, 1]$ and $t \ge 2$, $\min\{s_1(\alpha, t), s_2(\alpha, t)\} \le
\delta(t)\cdot\frac{t}{\alpha}$. -/
theorem min_s1_s2_le_delta_mul {α : ℝ} {t : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) :
    min (s1 α t) (s2 α t) ≤ delta t * ((t : ℝ) / α) := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hdiv_pos : 0 < (t : ℝ) / α := div_pos (by linarith) hα0
  have hle := min_ratio_le_delta hα0 hα1 ht
  rw [min_le_iff] at hle ⊢
  rcases hle with h1 | h2
  · exact Or.inl ((div_le_iff₀ hdiv_pos).mp h1)
  · exact Or.inr ((div_le_iff₀ hdiv_pos).mp h2)

/-- For $\alpha \in (0, 1]$ and $t \ge 2$, there exists a feasible $(\gamma, \tau)$ realizing
$f_1(\alpha, t, \gamma, \tau) < \lfloor s_1(\alpha, t)\rfloor + 1$. -/
theorem exists_s1_feasible_lt_floor_add_one {α : ℝ} {t : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : 2 ≤ t) :
    ∃ γ τ, IsS1Feasible t γ τ ∧ f1Bound α t γ τ < (Nat.floor (s1 α t) : ℝ) + 1 := by
  rcases s1_set_nonempty ht with ⟨γ₀, τ₀, hfeas₀⟩
  have hne : {v : ℝ | ∃ γ τ, IsS1Feasible t γ τ ∧ v = f1Bound α t γ τ}.Nonempty :=
    ⟨f1Bound α t γ₀ τ₀, γ₀, τ₀, hfeas₀, rfl⟩
  have hlt : s1 α t < (Nat.floor (s1 α t) : ℝ) + 1 := Nat.lt_floor_add_one (s1 α t)
  rw [s1_def, csInf_lt_iff (s1_bddBelow hα0 hα1 ht) hne] at hlt
  rcases hlt with ⟨v, ⟨γ, τ, hfeas, rfl⟩, hv⟩
  exact ⟨γ, τ, hfeas, hv⟩

/-- For $\alpha > 0$ and $t \ge 2$, the infimum $s_2(\alpha, t)$ is attained by a feasible pair
$(\gamma, B)$ with $B \in \mathbb{N}$. -/
theorem exists_s2_feasible_eq {α : ℝ} {t : ℕ} (hα0 : 0 < α) (ht : 2 ≤ t) :
    ∃ γ B, IsS2Feasible α t γ B ∧ (B : ℝ) = s2 α t := by
  classical
  have hex : ∃ B : ℕ, ∃ γ : ℝ, IsS2Feasible α t γ B := by
    rcases s2_set_nonempty hα0 ht with ⟨γ, B, hfeas⟩
    exact ⟨B, γ, hfeas⟩
  let B₀ : ℕ := Nat.find hex
  obtain ⟨γ₀, hfeas₀⟩ := Nat.find_spec hex
  have hmin : ∀ {γ : ℝ} {B : ℕ}, IsS2Feasible α t γ B → (B₀ : ℝ) ≤ (B : ℝ) := by
    intro γ B hfeas
    exact Nat.cast_le.mpr (Nat.find_min' hex ⟨γ, hfeas⟩)
  have hle : (B₀ : ℝ) ≤ s2 α t := by
    rw [s2_def]
    refine le_csInf ⟨(B₀ : ℝ), γ₀, B₀, hfeas₀, rfl⟩ ?_
    rintro v ⟨γ, B, hfeas, rfl⟩
    exact hmin hfeas
  have hge : s2 α t ≤ (B₀ : ℝ) := s2_le_of_feasible hfeas₀
  exact ⟨γ₀, B₀, hfeas₀, le_antisymm hle hge⟩

end AttainmentAndUpperBound

/-! ### Main analytic bounds for `delta` -/

section MainDeltaBounds

/-- For every integer $t \ge 2$, $1 < \delta(t)$. -/
theorem one_lt_delta {t : ℕ} (ht : 2 ≤ t) : 1 < delta t := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have ht_pos : 0 < (t : ℝ) := by linarith
  have hs2_gt : 1 < s2 1 t / ((t : ℝ) / 1) := by
    obtain ⟨γ, B, hfeas, hB⟩ := exists_s2_feasible_eq zero_lt_one ht
    rcases hfeas with ⟨hγ, hγt, hsum⟩
    have hom_pos : 0 < omega γ t := omega_pos hγ ht
    have hB_pos : 0 < (B : ℝ) := by nlinarith
    have hlt_one : γ * (t : ℝ) / (B : ℝ) < 1 := by linarith
    have ht_lt_B : (t : ℝ) < (B : ℝ) := by
      have h1 : γ * (t : ℝ) < (B : ℝ) := (div_lt_one hB_pos).mp hlt_one
      nlinarith
    rw [div_one, ← hB]
    exact (one_lt_div ht_pos).mpr ht_lt_B
  have hs1_gt : 1 < s1 1 t / ((t : ℝ) / 1) := by
    set γ₁ : ℝ := 11 / 10
    have hγ₁ : 1 ≤ γ₁ := by norm_num
    have hom₁_pos : 0 < omega γ₁ t := omega_pos hγ₁ ht
    have hom₁_lt : omega γ₁ t < 1 := omega_lt_one hγ₁ ht
    have hden₁_pos : 0 < 1 - omega γ₁ t := by linarith
    set c : ℝ := min γ₁ (1 / (1 - omega γ₁ t))
    have hc1 : 1 < c := by
      refine lt_min (by norm_num) ?_
      exact (one_lt_div hden₁_pos).mpr (by linarith)
    rcases s1_set_nonempty ht with ⟨γ₀, τ₀, hfeas₀⟩
    have hne : {v : ℝ | ∃ γ τ, IsS1Feasible t γ τ ∧ v = f1Bound 1 t γ τ}.Nonempty :=
      ⟨f1Bound 1 t γ₀ τ₀, γ₀, τ₀, hfeas₀, rfl⟩
    have hlower : c * (t : ℝ) ≤ s1 1 t := by
      rw [s1_def]
      refine le_csInf hne ?_
      rintro v ⟨γ, τ, hfeas, rfl⟩
      rcases hfeas with ⟨hγ, hτ1, hτ_ub, hτω⟩
      have hom_pos : 0 < omega γ t := omega_pos hγ ht
      have hden_pos : 0 < 1 - omega γ t * τ := by linarith
      have hden_lt : 1 - omega γ t * τ < 1 := by
        have : 0 < omega γ t * τ := by positivity
        linarith
      have hτ_ratio : 1 ≤ τ / (τ - 1) := by
        rw [one_le_div (by linarith)]
        linarith
      have hden_inv_gt : 1 ≤ 1 / (1 - omega γ t * τ) := (one_le_div hden_pos).mpr hden_lt.le
      have hlog_nn : 0 ≤ Real.logb τ (1 / ((1 - omega γ t * τ) * 1)) :=
        f1Bound_logb_nonneg zero_lt_one le_rfl ht ⟨hγ, hτ1, hτ_ub, hτω⟩
      have hf1_ge : (γ * (t : ℝ)) * (1 / (1 - omega γ t * τ)) ≤ f1Bound 1 t γ τ := by
        rw [f1Bound_def, div_one]
        have hmul1 : γ ≤ γ * τ / (τ - 1) := by
          rw [show γ * τ / (τ - 1) = γ * (τ / (τ - 1)) by ring]
          exact le_mul_of_one_le_right (by linarith) hτ_ratio
        have hmul2 :
            (γ * (t : ℝ)) * (1 / (1 - omega γ t * τ)) ≤
              (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) * (t : ℝ) := by
          have :
              γ * (1 / (1 - omega γ t * τ)) * (t : ℝ) ≤
                (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) * (t : ℝ) := by
            gcongr
          linarith
        linarith
      by_cases hγ_cmp : γ₁ ≤ γ
      · have hc_le : c ≤ γ₁ := min_le_left _ _
        calc
          c * (t : ℝ) ≤ γ₁ * (t : ℝ) := by gcongr
          _ ≤ γ * (t : ℝ) := by gcongr
          _ ≤ (γ * (t : ℝ)) * (1 / (1 - omega γ t * τ)) :=
            le_mul_of_one_le_right (by positivity) hden_inv_gt
          _ ≤ f1Bound 1 t γ τ := hf1_ge
      · have hγ_le : γ ≤ γ₁ := le_of_not_ge hγ_cmp
        have hom_le : omega γ₁ t ≤ omega γ t := omega_antitone_gamma ht hγ hγ_le
        have hτω_gt : omega γ₁ t ≤ omega γ t * τ := by
          have : omega γ t ≤ omega γ t * τ := le_mul_of_one_le_right hom_pos.le hτ1.le
          exact hom_le.trans this
        have hden_cmp : 1 / (1 - omega γ₁ t) ≤ 1 / (1 - omega γ t * τ) :=
          one_div_le_one_div_of_le hden_pos (by linarith)
        have hc_le : c ≤ 1 / (1 - omega γ₁ t) := min_le_right _ _
        calc
          c * (t : ℝ) ≤ (1 / (1 - omega γ₁ t)) * (t : ℝ) := by gcongr
          _ ≤ (1 / (1 - omega γ t * τ)) * (t : ℝ) := by gcongr
          _ ≤ γ * ((1 / (1 - omega γ t * τ)) * (t : ℝ)) :=
            le_mul_of_one_le_left (by positivity) hγ
          _ = (γ * (t : ℝ)) * (1 / (1 - omega γ t * τ)) := by ring
          _ ≤ f1Bound 1 t γ τ := hf1_ge
    rw [div_one]
    exact lt_of_lt_of_le hc1 ((le_div_iff₀ ht_pos).mpr hlower)
  have hmin_gt : 1 < min (s1 1 t / ((t : ℝ) / 1)) (s2 1 t / ((t : ℝ) / 1)) :=
    lt_min hs1_gt hs2_gt
  exact lt_of_lt_of_le hmin_gt (min_ratio_le_delta zero_lt_one le_rfl ht)

/-- For every integer $t \ge 2$, $\delta(t) \le 4.75$. -/
theorem delta_le_475 {t : ℕ} (ht : 2 ≤ t) : delta t ≤ 4.75 := by
  rw [delta_def]
  refine csSup_le (delta_set_nonempty t) ?_
  rintro r ⟨α, hα, rfl⟩
  exact min_ratio_le_475 hα ht

/-- As $t \to \infty$, $\delta(t) \to 1$. -/
theorem tendsto_delta_one : Filter.Tendsto delta Filter.atTop (nhds 1) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · refine Filter.eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩
    exact ha.trans (one_lt_delta ht)
  · set ε : ℝ := (b - 1) / 2
    have hε_eq : ε = (b - 1) / 2 := rfl
    have hε : 0 < ε := by linarith
    set γ₀ : ℝ := 1 + ε / 4
    have hγ₀_eq : γ₀ = 1 + ε / 4 := rfl
    have hγ₀_gt : 1 < γ₀ := by linarith
    set τ₀ : ℝ := max 2 (1 + 4 * γ₀ / ε)
    have hτ₀_ge2 : 2 ≤ τ₀ := le_max_left _ _
    have hτ₀_gt1 : 1 < τ₀ := by linarith
    have hτ₀_pos : 0 < τ₀ := by linarith
    have hγτ_le : γ₀ * τ₀ / (τ₀ - 1) ≤ 1 + ε / 2 := by
      have hτ1 : 4 * γ₀ / ε ≤ τ₀ - 1 := by
        have := le_max_right (2 : ℝ) (1 + 4 * γ₀ / ε)
        linarith
      have hinv : 1 / (τ₀ - 1) ≤ ε / (4 * γ₀) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have := mul_le_mul_of_nonneg_left hτ1 (by positivity : 0 ≤ ε)
        have heq : ε * (4 * γ₀ / ε) = 4 * γ₀ := by field_simp [hε.ne']
        linarith
      have hrew : γ₀ * τ₀ / (τ₀ - 1) = γ₀ + γ₀ * (1 / (τ₀ - 1)) := by
        field_simp [show τ₀ - 1 ≠ 0 by linarith]
        ring
      rw [hrew]
      have hmul : γ₀ * (1 / (τ₀ - 1)) ≤ ε / 4 := by
        calc
          γ₀ * (1 / (τ₀ - 1)) ≤ γ₀ * (ε / (4 * γ₀)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = ε / 4 := by field_simp [show γ₀ ≠ 0 by linarith]
      linarith
    set δ₀ : ℝ := min (1 / 2) ((ε / 4) / (1 + 3 * ε / 4))
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
    have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_left _ _
    have hδ₀_eps : δ₀ ≤ (ε / 4) / (1 + 3 * ε / 4) := min_le_right _ _
    have hlim := tendsto_omega_zero hγ₀_gt
    have hev : ∀ᶠ t : ℕ in Filter.atTop, omega γ₀ t < δ₀ / τ₀ :=
      (tendsto_order.1 hlim).2 (δ₀ / τ₀) (by positivity)
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1 hev
    have hlogτ_pos : 0 < Real.log τ₀ := Real.log_pos hτ₀_gt1
    set Clog : ℝ := Real.log 2 + 1 / Real.exp 1
    set T₂ : ℕ := Nat.ceil (Clog / (Real.log τ₀ * (ε / 4)))
    set T₃ : ℕ := Nat.ceil τ₀
    set T : ℕ := max 2 (max T₁ (max T₂ T₃))
    refine Filter.eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩
    have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
    have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
    have ht₂ : T₂ ≤ t :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht))
    have ht₃ : T₃ ≤ t :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht))
    have ht_pos : 0 < (t : ℝ) := by
      have : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht2
      linarith
    have hom_pos : 0 < omega γ₀ t := omega_pos hγ₀_gt.le ht2
    have hom_lt : omega γ₀ t < δ₀ / τ₀ := hT₁ t ht1
    have hτω_lt : τ₀ * omega γ₀ t < δ₀ := (lt_div_iff₀' hτ₀_pos).mp hom_lt
    have hτω_half : omega γ₀ t * τ₀ < 1 / 2 := by linarith
    have hden_pos : 0 < 1 - omega γ₀ t * τ₀ := by linarith
    have hden_gt : 1 / 2 < 1 - omega γ₀ t * τ₀ := by linarith
    have hτ_ub : τ₀ ≤ 1 + γ₀ * (t : ℝ) := by
      have h1 : τ₀ ≤ (T₃ : ℝ) := Nat.le_ceil τ₀
      have h2 : (T₃ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht₃
      nlinarith
    have hfeas : IsS1Feasible t γ₀ τ₀ := ⟨hγ₀_gt.le, hτ₀_gt1, hτ_ub, by linarith⟩
    have hmain_bound : (γ₀ * τ₀ / (τ₀ - 1)) * (1 / (1 - omega γ₀ t * τ₀)) ≤ 1 + 3 * ε / 4 := by
      have hden_ge : 1 - δ₀ ≤ 1 - omega γ₀ t * τ₀ := by linarith
      have h1 : (1 + ε / 2) ≤ (1 + 3 * ε / 4) * (1 - δ₀) := by
        have hmul : (1 + 3 * ε / 4) * δ₀ ≤ ε / 4 := by
          have := mul_le_mul_of_nonneg_left hδ₀_eps (by positivity : 0 ≤ 1 + 3 * ε / 4)
          have heq : (1 + 3 * ε / 4) * ((ε / 4) / (1 + 3 * ε / 4)) = ε / 4 := by
            field_simp [show 1 + 3 * ε / 4 ≠ 0 by positivity]
          linarith
        linarith
      have h2 : 1 + ε / 2 ≤ (1 + 3 * ε / 4) * (1 - omega γ₀ t * τ₀) := by
        have := mul_le_mul_of_nonneg_left hden_ge (by positivity : 0 ≤ 1 + 3 * ε / 4)
        linarith
      have h3 : (1 + ε / 2) / (1 - omega γ₀ t * τ₀) ≤ 1 + 3 * ε / 4 :=
        (div_le_iff₀ hden_pos).mpr h2
      have h4 :
          (γ₀ * τ₀ / (τ₀ - 1)) * (1 / (1 - omega γ₀ t * τ₀)) ≤
            (1 + ε / 2) / (1 - omega γ₀ t * τ₀) := by
        rw [← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_right hγτ_le hden_pos.le
      linarith
    have hlog_bound :
        ∀ {α : ℝ}, 0 < α → α ≤ 1 →
          (α / (t : ℝ)) * Real.logb τ₀ (1 / ((1 - omega γ₀ t * τ₀) * α)) ≤ ε / 4 := by
      intro α hα0 hα1
      have hlog_split :
          Real.log (1 / ((1 - omega γ₀ t * τ₀) * α)) =
            Real.log (1 / (1 - omega γ₀ t * τ₀)) + Real.log (1 / α) := by
        rw [show 1 / ((1 - omega γ₀ t * τ₀) * α) =
            (1 / (1 - omega γ₀ t * τ₀)) * (1 / α) by field_simp]
        exact Real.log_mul (one_div_ne_zero hden_pos.ne') (one_div_ne_zero hα0.ne')
      have hp1 : α * Real.log (1 / (1 - omega γ₀ t * τ₀)) ≤ Real.log 2 := by
        have harg_le : 1 / (1 - omega γ₀ t * τ₀) ≤ 2 := by
          rw [div_le_iff₀ hden_pos]
          linarith
        have hle : Real.log (1 / (1 - omega γ₀ t * τ₀)) ≤ Real.log 2 :=
          Real.log_le_log (by positivity) harg_le
        have hnn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      have hp2 : α * Real.log (1 / α) ≤ 1 / Real.exp 1 := mul_log_inv_le_inv_exp hα0
      have hnum_le : α * Real.log (1 / ((1 - omega γ₀ t * τ₀) * α)) ≤ Clog := by
        rw [hlog_split, mul_add]
        exact add_le_add hp1 hp2
      have hT2_le : Clog / (Real.log τ₀ * (ε / 4)) ≤ (t : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ht₂)
      have hC_le : Clog ≤ (t : ℝ) * Real.log τ₀ * (ε / 4) := by
        have hmul := mul_le_mul_of_nonneg_right hT2_le (by positivity : 0 ≤ Real.log τ₀ * (ε / 4))
        have heq :
            (Clog / (Real.log τ₀ * (ε / 4))) * (Real.log τ₀ * (ε / 4)) = Clog := by
          field_simp [hlogτ_pos.ne', hε.ne']
        linarith
      have hrew :
          (α / (t : ℝ)) * Real.logb τ₀ (1 / ((1 - omega γ₀ t * τ₀) * α)) =
            (α * Real.log (1 / ((1 - omega γ₀ t * τ₀) * α))) / ((t : ℝ) * Real.log τ₀) := by
        rw [Real.logb]
        ring
      rw [hrew, div_le_iff₀ (mul_pos ht_pos hlogτ_pos)]
      calc
        α * Real.log (1 / ((1 - omega γ₀ t * τ₀) * α)) ≤ Clog := hnum_le
        _ ≤ (t : ℝ) * Real.log τ₀ * (ε / 4) := hC_le
        _ = (ε / 4) * ((t : ℝ) * Real.log τ₀) := by ring
    have hdelta_le : delta t ≤ 1 + ε := by
      rw [delta_def]
      refine csSup_le (delta_set_nonempty t) ?_
      rintro r ⟨α, ⟨hα0, hα1⟩, rfl⟩
      have hf1_div :
          f1Bound α t γ₀ τ₀ / ((t : ℝ) / α) =
            (γ₀ * τ₀ / (τ₀ - 1)) * (1 / (1 - omega γ₀ t * τ₀)) +
              (α / (t : ℝ)) * Real.logb τ₀ (1 / ((1 - omega γ₀ t * τ₀) * α)) := by
        rw [f1Bound_def]
        field_simp [ht_pos.ne', hα0.ne']
      have hs1_le : s1 α t ≤ f1Bound α t γ₀ τ₀ := s1_le_of_feasible hα0 hα1 ht2 hfeas
      have hdiv_pos : 0 < (t : ℝ) / α := div_pos ht_pos hα0
      have hratio_le : s1 α t / ((t : ℝ) / α) ≤ 1 + ε := by
        calc
          s1 α t / ((t : ℝ) / α) ≤ f1Bound α t γ₀ τ₀ / ((t : ℝ) / α) :=
            div_le_div_of_nonneg_right hs1_le hdiv_pos.le
          _ ≤ (1 + 3 * ε / 4) + ε / 4 := by
            rw [hf1_div]
            exact add_le_add hmain_bound (hlog_bound hα0 hα1)
          _ = 1 + ε := by ring
      exact (min_le_left _ _).trans hratio_le
    linarith

end MainDeltaBounds

end Papers.arxiv_2506_22133
