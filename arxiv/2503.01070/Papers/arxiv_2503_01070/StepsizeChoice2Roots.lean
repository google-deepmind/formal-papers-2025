module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara,
   Jean-Christophe Pesquet, "An adaptive forward-backward-forward splitting algorithm for
   solving pseudo-monotone inclusions", arXiv:2503.01070 (v1), https://arxiv.org/abs/2503.01070v1,
   DOI: https://doi.org/10.1287/moor.2025.0931. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01070.StepsizeChoice1Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Adaptive Stepsize Choice 2 Root Calculus and Sub-Quadratic Scaling

Scalar nonlinear root existence and uniqueness, upper and lower stepsize bounds, and explicit
$\mathcal{O}(\epsilon^{(2 - \mu)/\mu})$ accuracy scaling for the second adaptive
forward-backward-forward (AFBF) stepsize rule ($\mu \in (0, 2)$) of Chorobura, Necoara, and Pesquet
(`arXiv:2503.01070v1`), proved under standard Lean axioms.

## Main declarations

- **Stepsize Choice 2 ($\mu \in (0, 2)$) auxiliary functions and roots**:
  `stepsize2BarEta`, `stepsize2AuxFun1`, `stepsize2AuxFun2`, `stepsize2Root1`, `stepsize2Root2`,
  `stepsize2Root`, `stepsize2AuxFun_nonpos_iff_le_stepsize2Root`,
  `stepsize2Root1_le_stepsizeEta`, `stepsize2Root2_le_stepsize2BarEta`.
- **Lower bounds and $\epsilon^{(2 - \mu)/\mu}$ scaling**:
  `stepsize2MinBound1`, `stepsize2MinBound2`, `stepsize2MinBound`,
  `stepsize2MinBound_le_stepsize2Root_min_sigma`, `stepsize2ScalingConst`,
  `stepsize2ScalingConst_mul_rpow_le_stepsize2MinBound`.

## Source correspondence

Anchored to `MOR_feb25_vers1.tex` (`arXiv:2503.01070v1`):
- Subsection 4.3, Eq. (69)–(74), Theorem 4 (lines 1597–1742):
  `stepsize2BarEta`, `stepsize2AuxFun1`, `stepsize2AuxFun2`, `stepsize2Root1`, `stepsize2Root2`,
  `stepsize2Root`, `stepsize2AuxFun_nonpos_iff_le_stepsize2Root`,
  `stepsize2Root1_le_stepsizeEta`, `stepsize2Root2_le_stepsize2BarEta`, `stepsize2MinBound1`,
  `stepsize2MinBound2`, `stepsize2MinBound`, `stepsize2MinBound_le_stepsize2Root_min_sigma`,
  `stepsize2ScalingConst`, `stepsize2ScalingConst_mul_rpow_le_stepsize2MinBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_01070

open Set

section PrivateRootHelpers2

private lemma existsUnique_pos_eq_zero_of_strictMonoOn₂ {f : ℝ → ℝ} {w : ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hmono : StrictMonoOn f (Ici 0))
    (hf0 : f 0 < 0) (hw : 0 < w) (hfw : 0 < f w) :
    ∃! γ : ℝ, 0 < γ ∧ f γ = 0 := by
  have hcont_Icc : ContinuousOn f (Icc 0 w) := hcont.mono Icc_subset_Ici_self
  have hmem : (0 : ℝ) ∈ Icc (f 0) (f w) := ⟨hf0.le, hfw.le⟩
  obtain ⟨γ, ⟨hγ0, _⟩, hfγ⟩ := intermediate_value_Icc hw.le hcont_Icc hmem
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 fun h ↦ by subst h; linarith
  refine ⟨γ, ⟨hγ_pos, hfγ⟩, ?_⟩
  rintro γ' ⟨hγ'_pos, hfγ'⟩
  exact hmono.injOn (mem_Ici.mpr hγ'_pos.le) (mem_Ici.mpr hγ_pos.le) (hfγ'.trans hfγ.symm)

private lemma pos_root_spec₂ {f : ℝ → ℝ} {r : ℝ}
    (hr_eq : r = by classical exact if h : ∃ γ : ℝ, 0 < γ ∧ f γ = 0 then Classical.choose h else 0)
    (hex : ∃ γ : ℝ, 0 < γ ∧ f γ = 0) :
    0 < r ∧ f r = 0 := by
  classical
  have hr_choose : r = Classical.choose hex := by
    rw [hr_eq]; simp only [hex, ↓reduceDIte]
  rw [hr_choose]; exact Classical.choose_spec hex

private lemma nonpos_iff_le_root_of_strictMonoOn₂ {f : ℝ → ℝ} {r γ : ℝ}
    (hmono : StrictMonoOn f (Ici 0)) (hr_pos : 0 < r) (hfr : f r = 0) (hγ : 0 ≤ γ) :
    f γ ≤ 0 ↔ γ ≤ r := by
  rw [← hfr]
  exact ⟨fun hle ↦ le_of_not_gt fun hlt ↦ not_lt_of_ge hle
    (hmono (mem_Ici.mpr hr_pos.le) (mem_Ici.mpr hγ) hlt),
    fun hle ↦ hmono.monotoneOn (mem_Ici.mpr hγ) (mem_Ici.mpr hr_pos.le) hle⟩

private lemma two_mul_lb_sq_sq_eq₂ {LB α : ℝ} (hLB : 0 < LB) (hα : 0 ≤ α) :
    LB ^ 2 * (Real.sqrt α / LB) ^ 2 = α := by
  have hne : LB ^ 2 ≠ 0 := by positivity
  rw [div_pow, mul_div_cancel₀ _ hne, Real.sq_sqrt hα]

private lemma rpow_split_mul₂ {γ μ p : ℝ} (hγ : 0 < γ) : γ ^ p = γ ^ μ * γ ^ (p - μ) := by
  rw [← Real.rpow_add hγ]; ring_nf

private lemma rpow_inv_cancel₂ {γ μ : ℝ} (hγ : 0 ≤ γ) (hμ : μ ≠ 0) :
    (γ ^ μ) ^ (1 / μ) = γ := by rw [← Real.rpow_mul hγ, mul_one_div_cancel hμ, Real.rpow_one]

end PrivateRootHelpers2

/-! ### Stepsize Choice 2 ($\mu \in (0, 2)$): Auxiliary Roots, Bounds, and $\epsilon$ Scaling -/

section StepsizeChoice2

/-- Upper bound constant
$\bar{\eta} = \sqrt{\epsilon^{2 - \mu} \alpha_{\max} / (2^{3 - \mu} L_B^2 \tau^{2 - \mu})}$
for the second stepsize root $\bar{\gamma}^{(2)}$ in Stepsize Choice 2. -/
noncomputable def stepsize2BarEta (LB τ μ ε αMax : ℝ) : ℝ :=
  Real.sqrt (ε ^ (2 - μ) * αMax / ((2 : ℝ) ^ (3 - μ) * LB ^ 2 * τ ^ (2 - μ)))

/-- Definitional unfolding of `stepsize2BarEta`. -/
theorem stepsize2BarEta_def (LB τ μ ε αMax : ℝ) :
    stepsize2BarEta LB τ μ ε αMax =
      Real.sqrt (ε ^ (2 - μ) * αMax / ((2 : ℝ) ^ (3 - μ) * LB ^ 2 * τ ^ (2 - μ))) := by rfl

/-- Strict positivity of `stepsize2BarEta` when $L_B > 0$, $\tau > 0$, $\epsilon > 0$, and
$\alpha_{\max} > 0$. -/
theorem stepsize2BarEta_pos {LB τ : ℝ} (μ : ℝ) {ε αMax : ℝ}
    (hLB : 0 < LB) (hτ : 0 < τ) (hε : 0 < ε) (hαMax : 0 < αMax) :
    0 < stepsize2BarEta LB τ μ ε αMax := by rw [stepsize2BarEta_def]; positivity

/-- `stepsize2BarEta` is always nonnegative. -/
theorem stepsize2BarEta_nonneg (LB τ μ ε αMax : ℝ) : 0 ≤ stepsize2BarEta LB τ μ ε αMax := by
  rw [stepsize2BarEta_def]; exact Real.sqrt_nonneg _

/-- First scalar auxiliary function for Stepsize Choice 2 ($\mu \in (0, 2)$):
$h(\gamma) = L_B^2 \gamma^2 + b d^{\theta - 2} \gamma^\theta + c d^{\beta - 2} \gamma^\beta
  + 2^{2 - \mu} a \gamma^\mu \epsilon^{\mu - 2} - \alpha / 2$. -/
noncomputable def stepsize2AuxFun1 (LB a b c d μ θ β ε α : ℝ) (γ : ℝ) : ℝ :=
  LB ^ 2 * γ ^ 2 + b * d ^ (θ - 2) * γ ^ θ + c * d ^ (β - 2) * γ ^ β +
    (2 : ℝ) ^ (2 - μ) * a * γ ^ μ * ε ^ (μ - 2) - α / 2

/-- Definitional unfolding of `stepsize2AuxFun1`. -/
theorem stepsize2AuxFun1_def (LB a b c d μ θ β ε α : ℝ) :
    stepsize2AuxFun1 LB a b c d μ θ β ε α = fun γ ↦
      LB ^ 2 * γ ^ 2 + b * d ^ (θ - 2) * γ ^ θ + c * d ^ (β - 2) * γ ^ β +
        (2 : ℝ) ^ (2 - μ) * a * γ ^ μ * ε ^ (μ - 2) - α / 2 := by rfl

@[simp, grind =] theorem stepsize2AuxFun1_apply (LB a b c d μ θ β ε α γ : ℝ) :
    stepsize2AuxFun1 LB a b c d μ θ β ε α γ =
      LB ^ 2 * γ ^ 2 + b * d ^ (θ - 2) * γ ^ θ + c * d ^ (β - 2) * γ ^ β +
        (2 : ℝ) ^ (2 - μ) * a * γ ^ μ * ε ^ (μ - 2) - α / 2 := by rfl

/-- Evaluation of `stepsize2AuxFun1` at $\gamma = 0$ for $\mu > 0$, $\theta \ge 2$, $\beta \ge 2$.
-/
theorem stepsize2AuxFun1_zero {LB a b c d μ θ β ε α : ℝ}
    (hμ : 0 < μ) (hθ : 2 ≤ θ) (hβ : 2 ≤ β) :
    stepsize2AuxFun1 LB a b c d μ θ β ε α 0 = -α / 2 := by
  rw [stepsize2AuxFun1_apply, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
    Real.zero_rpow hμ.ne']; ring

/-- Second scalar auxiliary function for Stepsize Choice 2 ($\mu \in (0, 2)$):
$r(\gamma) = L_B^2 d^{2 - \mu} \gamma^2 + b d^{\theta - \mu} \gamma^\theta
  + c d^{\beta - \mu} \gamma^\beta + a \gamma^\mu - (\epsilon^{2 - \mu} / 2^{3 - \mu}) \alpha$. -/
noncomputable def stepsize2AuxFun2 (LB a b c d μ θ β ε α : ℝ) (γ : ℝ) : ℝ :=
  LB ^ 2 * d ^ (2 - μ) * γ ^ 2 + b * d ^ (θ - μ) * γ ^ θ + c * d ^ (β - μ) * γ ^ β +
    a * γ ^ μ - ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α

/-- Definitional unfolding of `stepsize2AuxFun2`. -/
theorem stepsize2AuxFun2_def (LB a b c d μ θ β ε α : ℝ) :
    stepsize2AuxFun2 LB a b c d μ θ β ε α = fun γ ↦
      LB ^ 2 * d ^ (2 - μ) * γ ^ 2 + b * d ^ (θ - μ) * γ ^ θ + c * d ^ (β - μ) * γ ^ β +
        a * γ ^ μ - ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α := by rfl

@[simp, grind =] theorem stepsize2AuxFun2_apply (LB a b c d μ θ β ε α γ : ℝ) :
    stepsize2AuxFun2 LB a b c d μ θ β ε α γ =
      LB ^ 2 * d ^ (2 - μ) * γ ^ 2 + b * d ^ (θ - μ) * γ ^ θ + c * d ^ (β - μ) * γ ^ β +
        a * γ ^ μ - ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α := by rfl

/-- Evaluation of `stepsize2AuxFun2` at $\gamma = 0$ for $\mu > 0$, $\theta \ge 2$, $\beta \ge 2$.
-/
theorem stepsize2AuxFun2_zero {LB a b c d μ θ β ε α : ℝ}
    (hμ : 0 < μ) (hθ : 2 ≤ θ) (hβ : 2 ≤ β) :
    stepsize2AuxFun2 LB a b c d μ θ β ε α 0 = -(ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α) := by
  rw [stepsize2AuxFun2_apply, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
    Real.zero_rpow hμ.ne']; ring

/-- Continuity of `stepsize2AuxFun1` on $[0, \infty)$. -/
theorem continuousOn_stepsize2AuxFun1 {LB a b c d μ θ β ε α : ℝ}
    (hμ : 0 < μ) (hθ : 2 ≤ θ) (hβ : 2 ≤ β) :
    ContinuousOn (stepsize2AuxFun1 LB a b c d μ θ β ε α) (Ici 0) := by
  rw [stepsize2AuxFun1_def]
  have hcμ : Continuous fun γ : ℝ ↦ γ ^ μ := continuous_id.rpow_const fun _ ↦ Or.inr hμ.le
  have hcθ : Continuous fun γ : ℝ ↦ γ ^ θ := continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  have hcβ : Continuous fun γ : ℝ ↦ γ ^ β := continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  exact ((((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul hcθ)).add
    (continuous_const.mul hcβ)).add
    ((continuous_const.mul hcμ).mul continuous_const)).sub continuous_const |>.continuousOn

/-- Strict monotonicity of `stepsize2AuxFun1` on $[0, \infty)$. -/
theorem strictMonoOn_stepsize2AuxFun1 {LB a b c d μ θ β ε α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hμ : 0 < μ) (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hε : 0 ≤ ε) :
    StrictMonoOn (stepsize2AuxFun1 LB a b c d μ θ β ε α) (Ici 0) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy; simp only [stepsize2AuxFun1_apply]
  have h1 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by norm_num : 2 ≠ 0))
    (by positivity : 0 < LB ^ 2)
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le (by linarith : (0 : ℝ) ≤ θ))
    (by positivity : 0 ≤ b * d ^ (θ - 2))
  have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le (by linarith : (0 : ℝ) ≤ β))
    (by positivity : 0 ≤ c * d ^ (β - 2))
  have h4 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le hμ.le)
    (by positivity : 0 ≤ (2 : ℝ) ^ (2 - μ) * a * ε ^ (μ - 2))
  have h4' : (2 : ℝ) ^ (2 - μ) * a * x ^ μ * ε ^ (μ - 2) ≤
      (2 : ℝ) ^ (2 - μ) * a * y ^ μ * ε ^ (μ - 2) := by linarith
  linarith

/-- Continuity of `stepsize2AuxFun2` on $[0, \infty)$. -/
theorem continuousOn_stepsize2AuxFun2 {LB a b c d μ θ β ε α : ℝ}
    (hμ : 0 < μ) (hθ : 2 ≤ θ) (hβ : 2 ≤ β) :
    ContinuousOn (stepsize2AuxFun2 LB a b c d μ θ β ε α) (Ici 0) := by
  rw [stepsize2AuxFun2_def]
  have hcμ : Continuous fun γ : ℝ ↦ γ ^ μ := continuous_id.rpow_const fun _ ↦ Or.inr hμ.le
  have hcθ : Continuous fun γ : ℝ ↦ γ ^ θ := continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  have hcβ : Continuous fun γ : ℝ ↦ γ ^ β := continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  exact ((((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul hcθ)).add
    (continuous_const.mul hcβ)).add (continuous_const.mul hcμ)).sub continuous_const |>.continuousOn

/-- Strict monotonicity of `stepsize2AuxFun2` on $[0, \infty)$ when $d > 0$. -/
theorem strictMonoOn_stepsize2AuxFun2 {LB a b c d μ θ β ε α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hμ : 0 < μ) (hθ : 2 ≤ θ) (hβ : 2 ≤ β) :
    StrictMonoOn (stepsize2AuxFun2 LB a b c d μ θ β ε α) (Ici 0) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy; simp only [stepsize2AuxFun2_apply]
  have h1 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by norm_num : 2 ≠ 0))
    (by positivity : 0 < LB ^ 2 * d ^ (2 - μ))
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le (by linarith : (0 : ℝ) ≤ θ))
    (by positivity : 0 ≤ b * d ^ (θ - μ))
  have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le (by linarith : (0 : ℝ) ≤ β))
    (by positivity : 0 ≤ c * d ^ (β - μ))
  have h4 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le hμ.le) ha
  linarith

/-- Lower bound `α / 2 ≤ stepsize2AuxFun1 ... (Real.sqrt α / LB)` at the test point
$w = \sqrt{\alpha} / L_B$. -/
theorem half_le_stepsize2AuxFun1_sqrt_div {LB a b c d μ θ β ε α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hε : 0 ≤ ε) (hα : 0 < α) :
    α / 2 ≤ stepsize2AuxFun1 LB a b c d μ θ β ε α (Real.sqrt α / LB) := by
  set w := Real.sqrt α / LB; have hw : 0 < w := by positivity
  have hw2 := two_mul_lb_sq_sq_eq₂ hLB hα.le
  rw [stepsize2AuxFun1_apply]
  have ht1 : 0 ≤ b * d ^ (θ - 2) * w ^ θ := by positivity
  have ht2 : 0 ≤ c * d ^ (β - 2) * w ^ β := by positivity
  have ht3 : 0 ≤ (2 : ℝ) ^ (2 - μ) * a * w ^ μ * ε ^ (μ - 2) := by positivity
  linarith

/-- Strict positivity of `stepsize2AuxFun2` at
$\bar{w} = \sqrt{\alpha} / (L_B d^{(2 - \mu)/2})$ for $\mu < 2$ and $\epsilon \in (0, 1)$. -/
theorem pos_le_stepsize2AuxFun2_barW {LB a b c d μ θ β ε α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hμ₂ : μ < 2) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hα : 0 < α) :
    0 < stepsize2AuxFun2 LB a b c d μ θ β ε α (Real.sqrt α / (LB * d ^ ((2 - μ) / 2))) := by
  set w := Real.sqrt α / (LB * d ^ ((2 - μ) / 2)); have hw : 0 < w := by positivity
  have hd_sq : (d ^ ((2 - μ) / 2)) ^ 2 = d ^ (2 - μ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hd.le]; ring_nf
  have hw2 : LB ^ 2 * d ^ (2 - μ) * w ^ 2 = α := by
    have hne1 : LB ^ 2 ≠ 0 := by positivity
    have hne2 : d ^ (2 - μ) ≠ 0 := by positivity
    calc LB ^ 2 * d ^ (2 - μ) * (Real.sqrt α / (LB * d ^ ((2 - μ) / 2))) ^ 2
        = LB ^ 2 * d ^ (2 - μ) * (Real.sqrt α ^ 2 / (LB ^ 2 * (d ^ ((2 - μ) / 2)) ^ 2)) := by
            rw [div_pow, mul_pow]
      _ = LB ^ 2 * d ^ (2 - μ) * (Real.sqrt α ^ 2 / (LB ^ 2 * d ^ (2 - μ))) := by rw [hd_sq]
      _ = Real.sqrt α ^ 2 := by field_simp
      _ = α := Real.sq_sqrt hα.le
  have hε_lt : ε ^ (2 - μ) < 1 := Real.rpow_lt_one hε₀.le hε₁ (by linarith)
  have h2_gt : (1 : ℝ) < (2 : ℝ) ^ (3 - μ) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hfrac_lt : ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  rw [stepsize2AuxFun2_apply]
  have ht1 : 0 ≤ b * d ^ (θ - μ) * w ^ θ := by positivity
  have ht2 : 0 ≤ c * d ^ (β - μ) * w ^ β := by positivity
  have ht3 : 0 ≤ a * w ^ μ := by positivity
  have hdiff : 0 < α - ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α := by nlinarith
  linarith

/-- Existence and uniqueness of a strictly positive root of `stepsize2AuxFun1`. -/
theorem existsUnique_pos_stepsize2AuxFun1_eq_zero {LB a b c d μ θ β ε α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hμ : 0 < μ) (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hε : 0 ≤ ε) (hα : 0 < α) :
    ∃! γ : ℝ, 0 < γ ∧ stepsize2AuxFun1 LB a b c d μ θ β ε α γ = 0 := by
  have hfw : 0 < stepsize2AuxFun1 LB a b c d μ θ β ε α (Real.sqrt α / LB) :=
    lt_of_lt_of_le (by linarith) (half_le_stepsize2AuxFun1_sqrt_div hLB ha hb hc hd hε hα)
  have hf0 : stepsize2AuxFun1 LB a b c d μ θ β ε α 0 < 0 := by
    rw [stepsize2AuxFun1_zero hμ hθ hβ]; linarith
  exact existsUnique_pos_eq_zero_of_strictMonoOn₂
    (continuousOn_stepsize2AuxFun1 hμ hθ hβ)
    (strictMonoOn_stepsize2AuxFun1 hLB ha hb hc hd hμ hθ hβ hε) hf0 (by positivity) hfw

/-- Existence and uniqueness of a strictly positive root of `stepsize2AuxFun2`. -/
theorem existsUnique_pos_stepsize2AuxFun2_eq_zero {LB a b c d μ θ β ε α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hμ₀ : 0 < μ) (hμ₂ : μ < 2) (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hα : 0 < α) :
    ∃! γ : ℝ, 0 < γ ∧ stepsize2AuxFun2 LB a b c d μ θ β ε α γ = 0 := by
  have hfw : 0 < stepsize2AuxFun2 LB a b c d μ θ β ε α
      (Real.sqrt α / (LB * d ^ ((2 - μ) / 2))) :=
    pos_le_stepsize2AuxFun2_barW hLB ha hb hc hd hμ₂ hε₀ hε₁ hα
  have hf0 : stepsize2AuxFun2 LB a b c d μ θ β ε α 0 < 0 := by
    rw [stepsize2AuxFun2_zero hμ₀ hθ hβ]
    have : 0 < ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α := by positivity
    linarith
  exact existsUnique_pos_eq_zero_of_strictMonoOn₂
    (continuousOn_stepsize2AuxFun2 hμ₀ hθ hβ)
    (strictMonoOn_stepsize2AuxFun2 hLB ha hb hc hd hμ₀ hθ hβ) hf0 (by positivity) hfw

/-- Totalized positive root $\bar{\gamma}^{(1)}$ of `stepsize2AuxFun1`. -/
noncomputable def stepsize2Root1 (LB a b c d μ θ β ε α : ℝ) : ℝ := by
  classical
  exact if h : ∃ γ : ℝ, 0 < γ ∧ stepsize2AuxFun1 LB a b c d μ θ β ε α γ = 0 then
    Classical.choose h else 0

/-- Definitional unfolding of `stepsize2Root1`. -/
theorem stepsize2Root1_def (LB a b c d μ θ β ε α : ℝ) :
    stepsize2Root1 LB a b c d μ θ β ε α = by
      classical
      exact if h : ∃ γ : ℝ, 0 < γ ∧ stepsize2AuxFun1 LB a b c d μ θ β ε α γ = 0 then
        Classical.choose h else 0 := by rfl

/-- Totalized-value guard: when no positive root of `stepsize2AuxFun1` exists, `stepsize2Root1`
returns `0`. -/
theorem stepsize2Root1_eq_zero_of_not_exists {LB a b c d μ θ β ε α : ℝ}
    (h : ¬ ∃ γ : ℝ, 0 < γ ∧ stepsize2AuxFun1 LB a b c d μ θ β ε α γ = 0) :
    stepsize2Root1 LB a b c d μ θ β ε α = 0 := by
  classical
  rw [stepsize2Root1_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Totalized positive root $\bar{\gamma}^{(2)}$ of `stepsize2AuxFun2`. -/
noncomputable def stepsize2Root2 (LB a b c d μ θ β ε α : ℝ) : ℝ := by
  classical
  exact if h : ∃ γ : ℝ, 0 < γ ∧ stepsize2AuxFun2 LB a b c d μ θ β ε α γ = 0 then
    Classical.choose h else 0

/-- Definitional unfolding of `stepsize2Root2`. -/
theorem stepsize2Root2_def (LB a b c d μ θ β ε α : ℝ) :
    stepsize2Root2 LB a b c d μ θ β ε α = by
      classical
      exact if h : ∃ γ : ℝ, 0 < γ ∧ stepsize2AuxFun2 LB a b c d μ θ β ε α γ = 0 then
        Classical.choose h else 0 := by rfl

/-- Totalized-value guard: when no positive root of `stepsize2AuxFun2` exists, `stepsize2Root2`
returns `0`. -/
theorem stepsize2Root2_eq_zero_of_not_exists {LB a b c d μ θ β ε α : ℝ}
    (h : ¬ ∃ γ : ℝ, 0 < γ ∧ stepsize2AuxFun2 LB a b c d μ θ β ε α γ = 0) :
    stepsize2Root2 LB a b c d μ θ β ε α = 0 := by
  classical
  rw [stepsize2Root2_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Combined Stepsize Choice 2 upper threshold
$\bar{\gamma} = \min\{\bar{\gamma}^{(1)}, \bar{\gamma}^{(2)}\}$. -/
noncomputable def stepsize2Root (LB a b c d μ θ β ε α : ℝ) : ℝ :=
  min (stepsize2Root1 LB a b c d μ θ β ε α) (stepsize2Root2 LB a b c d μ θ β ε α)

/-- Definitional unfolding of `stepsize2Root`. -/
theorem stepsize2Root_def (LB a b c d μ θ β ε α : ℝ) :
    stepsize2Root LB a b c d μ θ β ε α =
      min (stepsize2Root1 LB a b c d μ θ β ε α) (stepsize2Root2 LB a b c d μ θ β ε α) := by rfl

/-- Strict positivity of `stepsize2Root1`. -/
theorem stepsize2Root1_pos {LB a b c d μ θ β ε α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hμ : 0 < μ) (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hε : 0 ≤ ε) (hα : 0 < α) :
    0 < stepsize2Root1 LB a b c d μ θ β ε α :=
  (pos_root_spec₂ (stepsize2Root1_def LB a b c d μ θ β ε α)
    (existsUnique_pos_stepsize2AuxFun1_eq_zero hLB ha hb hc hd hμ hθ hβ hε hα).exists).1

/-- `stepsize2Root1` solves `stepsize2AuxFun1 LB a b c d μ θ β ε α γ = 0`. -/
theorem stepsize2AuxFun1_stepsize2Root1 {LB a b c d μ θ β ε α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hμ : 0 < μ) (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hε : 0 ≤ ε) (hα : 0 < α) :
    stepsize2AuxFun1 LB a b c d μ θ β ε α (stepsize2Root1 LB a b c d μ θ β ε α) = 0 :=
  (pos_root_spec₂ (stepsize2Root1_def LB a b c d μ θ β ε α)
    (existsUnique_pos_stepsize2AuxFun1_eq_zero hLB ha hb hc hd hμ hθ hβ hε hα).exists).2

/-- Strict positivity of `stepsize2Root2`. -/
theorem stepsize2Root2_pos {LB a b c d μ θ β ε α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hμ₀ : 0 < μ) (hμ₂ : μ < 2) (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hα : 0 < α) :
    0 < stepsize2Root2 LB a b c d μ θ β ε α :=
  (pos_root_spec₂ (stepsize2Root2_def LB a b c d μ θ β ε α)
    (existsUnique_pos_stepsize2AuxFun2_eq_zero
      hLB ha hb hc hd hμ₀ hμ₂ hθ hβ hε₀ hε₁ hα).exists).1

/-- `stepsize2Root2` solves `stepsize2AuxFun2 LB a b c d μ θ β ε α γ = 0`. -/
theorem stepsize2AuxFun2_stepsize2Root2 {LB a b c d μ θ β ε α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hμ₀ : 0 < μ) (hμ₂ : μ < 2) (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hα : 0 < α) :
    stepsize2AuxFun2 LB a b c d μ θ β ε α (stepsize2Root2 LB a b c d μ θ β ε α) = 0 :=
  (pos_root_spec₂ (stepsize2Root2_def LB a b c d μ θ β ε α)
    (existsUnique_pos_stepsize2AuxFun2_eq_zero
      hLB ha hb hc hd hμ₀ hμ₂ hθ hβ hε₀ hε₁ hα).exists).2

/-- Strict positivity of `stepsize2Root`. -/
theorem stepsize2Root_pos {LB a b c d μ θ β ε α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hμ₀ : 0 < μ) (hμ₂ : μ < 2) (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hα : 0 < α) :
    0 < stepsize2Root LB a b c d μ θ β ε α := by
  rw [stepsize2Root_def]
  exact lt_min
    (stepsize2Root1_pos hLB ha hb hc hd.le hμ₀ hθ hβ hε₀.le hα)
    (stepsize2Root2_pos hLB ha hb hc hd hμ₀ hμ₂ hθ hβ hε₀ hε₁ hα)

/-- Simultaneous sublevel characterization for Stepsize Choice 2: for $\gamma \ge 0$, both
$h(\gamma) \le 0$ and $r(\gamma) \le 0$ hold if and only if
$\gamma \le \bar{\gamma} = \min\{\bar{\gamma}^{(1)}, \bar{\gamma}^{(2)}\}$. -/
theorem stepsize2AuxFun_nonpos_iff_le_stepsize2Root {LB a b c d μ θ β ε α γ : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hμ₀ : 0 < μ) (hμ₂ : μ < 2) (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hα : 0 < α) (hγ : 0 ≤ γ) :
    (stepsize2AuxFun1 LB a b c d μ θ β ε α γ ≤ 0 ∧
      stepsize2AuxFun2 LB a b c d μ θ β ε α γ ≤ 0) ↔
      γ ≤ stepsize2Root LB a b c d μ θ β ε α := by
  have h1 := nonpos_iff_le_root_of_strictMonoOn₂
    (strictMonoOn_stepsize2AuxFun1 hLB ha hb hc hd.le hμ₀ hθ hβ hε₀.le)
    (stepsize2Root1_pos hLB ha hb hc hd.le hμ₀ hθ hβ hε₀.le hα)
    (stepsize2AuxFun1_stepsize2Root1 hLB ha hb hc hd.le hμ₀ hθ hβ hε₀.le hα) hγ
  have h2 := nonpos_iff_le_root_of_strictMonoOn₂
    (strictMonoOn_stepsize2AuxFun2 hLB ha hb hc hd hμ₀ hθ hβ)
    (stepsize2Root2_pos hLB ha hb hc hd hμ₀ hμ₂ hθ hβ hε₀ hε₁ hα)
    (stepsize2AuxFun2_stepsize2Root2 hLB ha hb hc hd hμ₀ hμ₂ hθ hβ hε₀ hε₁ hα) hγ
  rw [h1, h2, stepsize2Root_def, le_min_iff]

/-- Upper bound $\bar{\gamma}^{(1)} \le \eta = \sqrt{\alpha_{\max} / (2 L_B^2)}$ whenever
$\alpha \le \alpha_{\max}$. -/
theorem stepsize2Root1_le_stepsizeEta {LB a b c d μ θ β ε α αMax : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hμ : 0 < μ) (hθ : 2 ≤ θ) (hβ : 2 ≤ β) (hε : 0 ≤ ε) (hα : 0 < α) (hαMax : α ≤ αMax) :
    stepsize2Root1 LB a b c d μ θ β ε α ≤ stepsizeEta LB αMax := by
  set γ₁ := stepsize2Root1 LB a b c d μ θ β ε α
  have hγ₁ := stepsize2Root1_pos hLB ha hb hc hd hμ hθ hβ hε hα
  have hroot := stepsize2AuxFun1_stepsize2Root1 hLB ha hb hc hd hμ hθ hβ hε hα
  rw [stepsize2AuxFun1_apply] at hroot
  have ht1 : 0 ≤ b * d ^ (θ - 2) * γ₁ ^ θ := by positivity
  have ht2 : 0 ≤ c * d ^ (β - 2) * γ₁ ^ β := by positivity
  have ht3 : 0 ≤ (2 : ℝ) ^ (2 - μ) * a * γ₁ ^ μ * ε ^ (μ - 2) := by positivity
  have hsq : 2 * LB ^ 2 * γ₁ ^ 2 ≤ 2 * LB ^ 2 * stepsizeEta LB αMax ^ 2 := by
    rw [two_mul_sq_mul_stepsizeEta_sq hLB (hα.le.trans hαMax)]; linarith
  have hsq' : γ₁ ^ 2 ≤ stepsizeEta LB αMax ^ 2 := le_of_mul_le_mul_left hsq (by positivity)
  nlinarith [stepsizeEta_nonneg LB αMax]

/-- Upper bound $\bar{\gamma}^{(2)} \le \bar{\eta}$ whenever $0 < \tau \le d$, $0 < \mu < 2$,
$0 < \epsilon < 1$, and $\alpha \le \alpha_{\max}$. -/
theorem stepsize2Root2_le_stepsize2BarEta {LB τ a b c d μ θ β ε α αMax : ℝ}
    (hLB : 0 < LB) (hτ : 0 < τ) (hdτ : τ ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hμ₀ : 0 < μ) (hμ₂ : μ < 2) (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hα : 0 < α) (hαMax : α ≤ αMax) :
    stepsize2Root2 LB a b c d μ θ β ε α ≤ stepsize2BarEta LB τ μ ε αMax := by
  have hd : 0 < d := lt_of_lt_of_le hτ hdτ
  set γ₂ := stepsize2Root2 LB a b c d μ θ β ε α
  have hγ₂ := stepsize2Root2_pos hLB ha hb hc hd hμ₀ hμ₂ hθ hβ hε₀ hε₁ hα
  have hroot := stepsize2AuxFun2_stepsize2Root2 hLB ha hb hc hd hμ₀ hμ₂ hθ hβ hε₀ hε₁ hα
  rw [stepsize2AuxFun2_apply] at hroot
  have ht1 : 0 ≤ b * d ^ (θ - μ) * γ₂ ^ θ := by positivity
  have ht2 : 0 ≤ c * d ^ (β - μ) * γ₂ ^ β := by positivity
  have ht3 : 0 ≤ a * γ₂ ^ μ := by positivity
  have hτ_le_d : τ ^ (2 - μ) ≤ d ^ (2 - μ) := Real.rpow_le_rpow hτ.le hdτ (by linarith)
  have hlb_le : LB ^ 2 * τ ^ (2 - μ) * γ₂ ^ 2 ≤ LB ^ 2 * d ^ (2 - μ) * γ₂ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le_d (by positivity)) (sq_nonneg γ₂)
  have hnum_le : LB ^ 2 * τ ^ (2 - μ) * γ₂ ^ 2 ≤ ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * αMax := by
    have hε_le :=
      mul_le_mul_of_nonneg_left hαMax (by positivity : 0 ≤ ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ))
    linarith
  have hden_pos : 0 < (2 : ℝ) ^ (3 - μ) * LB ^ 2 * τ ^ (2 - μ) := by positivity
  have hsq : γ₂ ^ 2 ≤ ε ^ (2 - μ) * αMax / ((2 : ℝ) ^ (3 - μ) * LB ^ 2 * τ ^ (2 - μ)) := by
    rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hnum_le (by positivity : 0 ≤ (2 : ℝ) ^ (3 - μ))
    have h2ne : (2 : ℝ) ^ (3 - μ) ≠ 0 := by positivity
    calc γ₂ ^ 2 * ((2 : ℝ) ^ (3 - μ) * LB ^ 2 * τ ^ (2 - μ))
        = (2 : ℝ) ^ (3 - μ) * (LB ^ 2 * τ ^ (2 - μ) * γ₂ ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ (3 - μ) * (ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * αMax) := hmul
      _ = ε ^ (2 - μ) * αMax := by field_simp
  rw [stepsize2BarEta_def]
  have hle := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq hγ₂.le] at hle

/-- First lower-bound component $\gamma_{\min}^{(1)}(\epsilon)$ in Stepsize Choice 2. -/
noncomputable def stepsize2MinBound1 (LB αMin R₁ R₂ R₃ μ θ β ε αMax : ℝ) : ℝ :=
  (αMin / (2 * (LB ^ 2 * stepsizeEta LB αMax ^ (2 - μ) + (2 : ℝ) ^ (2 - μ) * R₁ * ε ^ (μ - 2) +
    R₂ * stepsizeEta LB αMax ^ (θ - μ) + R₃ * stepsizeEta LB αMax ^ (β - μ)))) ^ (1 / μ)

/-- Definitional unfolding of `stepsize2MinBound1`. -/
theorem stepsize2MinBound1_def (LB αMin R₁ R₂ R₃ μ θ β ε αMax : ℝ) :
    stepsize2MinBound1 LB αMin R₁ R₂ R₃ μ θ β ε αMax =
      (αMin / (2 * (LB ^ 2 * stepsizeEta LB αMax ^ (2 - μ) +
        (2 : ℝ) ^ (2 - μ) * R₁ * ε ^ (μ - 2) +
        R₂ * stepsizeEta LB αMax ^ (θ - μ) +
        R₃ * stepsizeEta LB αMax ^ (β - μ)))) ^ (1 / μ) := by rfl

/-- Second lower-bound component $\gamma_{\min}^{(2)}(\epsilon)$ in Stepsize Choice 2. -/
noncomputable def stepsize2MinBound2 (LB τ αMin R₁ R₄ R₅ R₆ μ θ β ε αMax : ℝ) : ℝ :=
  (ε ^ (2 - μ) * αMin / ((2 : ℝ) ^ (3 - μ) *
    (R₁ + LB ^ 2 * stepsize2BarEta LB τ μ ε αMax ^ (2 - μ) * R₄ +
      R₅ * stepsize2BarEta LB τ μ ε αMax ^ (θ - μ) +
      R₆ * stepsize2BarEta LB τ μ ε αMax ^ (β - μ)))) ^ (1 / μ)

/-- Definitional unfolding of `stepsize2MinBound2`. -/
theorem stepsize2MinBound2_def (LB τ αMin R₁ R₄ R₅ R₆ μ θ β ε αMax : ℝ) :
    stepsize2MinBound2 LB τ αMin R₁ R₄ R₅ R₆ μ θ β ε αMax =
      (ε ^ (2 - μ) * αMin / ((2 : ℝ) ^ (3 - μ) *
        (R₁ + LB ^ 2 * stepsize2BarEta LB τ μ ε αMax ^ (2 - μ) * R₄ +
          R₅ * stepsize2BarEta LB τ μ ε αMax ^ (θ - μ) +
          R₆ * stepsize2BarEta LB τ μ ε αMax ^ (β - μ)))) ^ (1 / μ) := by rfl

/-- Combined Stepsize Choice 2 lower bound
$\gamma_{\min}(\epsilon) = \min\{\gamma_{\min}^{(1)}(\epsilon), \gamma_{\min}^{(2)}(\epsilon),
  \sigma\}$. -/
noncomputable def stepsize2MinBound (LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax : ℝ) : ℝ :=
  min (min (stepsize2MinBound1 LB αMin R₁ R₂ R₃ μ θ β ε αMax)
    (stepsize2MinBound2 LB τ αMin R₁ R₄ R₅ R₆ μ θ β ε αMax)) σ

/-- Definitional unfolding of `stepsize2MinBound`. -/
theorem stepsize2MinBound_def (LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax : ℝ) :
    stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax =
      min (min (stepsize2MinBound1 LB αMin R₁ R₂ R₃ μ θ β ε αMax)
        (stepsize2MinBound2 LB τ αMin R₁ R₄ R₅ R₆ μ θ β ε αMax)) σ := by rfl

/-- Strict positivity of `stepsize2MinBound1`. -/
theorem stepsize2MinBound1_pos {LB αMin R₁ R₂ R₃ μ θ β ε αMax : ℝ}
    (hLB : 0 < LB) (hαMin : 0 < αMin) (hαMax : 0 < αMax)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) (hε : 0 < ε) :
    0 < stepsize2MinBound1 LB αMin R₁ R₂ R₃ μ θ β ε αMax := by
  rw [stepsize2MinBound1_def]; have hη := stepsizeEta_pos hLB hαMax
  exact Real.rpow_pos_of_pos (div_pos hαMin (by positivity)) _

/-- Strict positivity of `stepsize2MinBound2`. -/
theorem stepsize2MinBound2_pos {LB τ αMin R₁ R₄ R₅ R₆ μ θ β ε αMax : ℝ}
    (hLB : 0 < LB) (hτ : 0 < τ) (hαMin : 0 < αMin) (hαMax : 0 < αMax)
    (hR₁ : 0 ≤ R₁) (hR₄ : 0 < R₄) (hR₅ : 0 ≤ R₅) (hR₆ : 0 ≤ R₆) (hε : 0 < ε) :
    0 < stepsize2MinBound2 LB τ αMin R₁ R₄ R₅ R₆ μ θ β ε αMax := by
  rw [stepsize2MinBound2_def]; have hη := stepsize2BarEta_pos μ hLB hτ hε hαMax
  exact Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _

/-- Strict positivity of `stepsize2MinBound`. -/
theorem stepsize2MinBound_pos {LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax : ℝ}
    (hLB : 0 < LB) (hτ : 0 < τ) (hαMin : 0 < αMin) (hαMax : 0 < αMax) (hσ : 0 < σ)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (hR₄ : 0 < R₄) (hR₅ : 0 ≤ R₅) (hR₆ : 0 ≤ R₆) (hε : 0 < ε) :
    0 < stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax := by
  rw [stepsize2MinBound_def]
  exact lt_min (lt_min (stepsize2MinBound1_pos hLB hαMin hαMax hR₁ hR₂ hR₃ hε)
    (stepsize2MinBound2_pos hLB hτ hαMin hαMax hR₁ hR₄ hR₅ hR₆ hε)) hσ

private lemma stepsize2MinBound1_le_root1
    {LB αMin R₁ R₂ R₃ μ θ β ε αMax a b c d α : ℝ}
    (hLB : 0 < LB) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hμ₀ : 0 < μ) (hμ₂ : μ < 2) (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hε : 0 < ε) (hαMin : 0 < αMin) (hα₁ : αMin ≤ α) (hα₂ : α ≤ αMax)
    (hR₁ : a ≤ R₁) (hR₂ : b * d ^ (θ - 2) ≤ R₂) (hR₃ : c * d ^ (β - 2) ≤ R₃) :
    stepsize2MinBound1 LB αMin R₁ R₂ R₃ μ θ β ε αMax ≤
      stepsize2Root1 LB a b c d μ θ β ε α := by
  have hα : 0 < α := lt_of_lt_of_le hαMin hα₁; have hαMax : 0 < αMax := lt_of_lt_of_le hα hα₂
  set γ₁ := stepsize2Root1 LB a b c d μ θ β ε α; set η := stepsizeEta LB αMax
  have hγ₁ := stepsize2Root1_pos hLB ha hb hc hd hμ₀ hθ hβ hε.le hα
  have hγη := stepsize2Root1_le_stepsizeEta hLB ha hb hc hd hμ₀ hθ hβ hε.le hα hα₂
  have hroot := stepsize2AuxFun1_stepsize2Root1 hLB ha hb hc hd hμ₀ hθ hβ hε.le hα
  rw [stepsize2AuxFun1_apply] at hroot
  have hγ2 : γ₁ ^ 2 = γ₁ ^ μ * γ₁ ^ (2 - μ) := by rw [← Real.rpow_two]; exact rpow_split_mul₂ hγ₁
  have hγθ : γ₁ ^ θ = γ₁ ^ μ * γ₁ ^ (θ - μ) := rpow_split_mul₂ hγ₁
  have hγβ : γ₁ ^ β = γ₁ ^ μ * γ₁ ^ (β - μ) := rpow_split_mul₂ hγ₁
  have hη_pos := stepsizeEta_pos hLB hαMax; have hR₁0 : 0 ≤ R₁ := ha.trans hR₁
  have hR₂0 : 0 ≤ R₂ := (by positivity : 0 ≤ b * d ^ (θ - 2)).trans hR₂
  have hR₃0 : 0 ≤ R₃ := (by positivity : 0 ≤ c * d ^ (β - 2)).trans hR₃
  have ht1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hγ₁.le hγη (by linarith : 0 ≤ 2 - μ))
    (by positivity : 0 ≤ LB ^ 2)
  have ht2 : (2 : ℝ) ^ (2 - μ) * a * ε ^ (μ - 2) ≤ (2 : ℝ) ^ (2 - μ) * R₁ * ε ^ (μ - 2) := by
    have hcoeff : 0 ≤ (2 : ℝ) ^ (2 - μ) * ε ^ (μ - 2) := by positivity
    nlinarith
  have ht3 := mul_le_mul hR₂ (Real.rpow_le_rpow hγ₁.le hγη (by linarith : 0 ≤ θ - μ))
    (by positivity) hR₂0
  have ht4 := mul_le_mul hR₃ (Real.rpow_le_rpow hγ₁.le hγη (by linarith : 0 ≤ β - μ))
    (by positivity) hR₃0
  set S := LB ^ 2 * η ^ (2 - μ) + (2 : ℝ) ^ (2 - μ) * R₁ * ε ^ (μ - 2) +
    R₂ * η ^ (θ - μ) + R₃ * η ^ (β - μ)
  have hα_le : αMin ≤ 2 * S * γ₁ ^ μ := by
    have hsum : LB ^ 2 * γ₁ ^ (2 - μ) + b * d ^ (θ - 2) * γ₁ ^ (θ - μ) +
        c * d ^ (β - 2) * γ₁ ^ (β - μ) + (2 : ℝ) ^ (2 - μ) * a * ε ^ (μ - 2) ≤ S := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * γ₁ ^ μ)
    rw [hγ2, hγθ, hγβ] at hroot; linarith
  have hdiv : αMin / (2 * S) ≤ γ₁ ^ μ := (div_le_iff₀ (by positivity : 0 < 2 * S)).mpr (by linarith)
  rw [stepsize2MinBound1_def]
  have hpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / μ)
  rwa [rpow_inv_cancel₂ hγ₁.le hμ₀.ne'] at hpow

private lemma stepsize2MinBound2_le_root2
    {LB τ αMin R₁ R₄ R₅ R₆ μ θ β ε αMax a b c d α : ℝ}
    (hLB : 0 < LB) (hτ : 0 < τ) (hdτ : τ ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hμ₀ : 0 < μ) (hμ₂ : μ < 2) (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hαMin : 0 < αMin) (hα₁ : αMin ≤ α) (hα₂ : α ≤ αMax)
    (hR₁ : a ≤ R₁) (hR₄ : d ^ (2 - μ) ≤ R₄)
    (hR₅ : b * d ^ (θ - μ) ≤ R₅) (hR₆ : c * d ^ (β - μ) ≤ R₆) :
    stepsize2MinBound2 LB τ αMin R₁ R₄ R₅ R₆ μ θ β ε αMax ≤
      stepsize2Root2 LB a b c d μ θ β ε α := by
  have hd : 0 < d := lt_of_lt_of_le hτ hdτ
  have hα : 0 < α := lt_of_lt_of_le hαMin hα₁; have hαMax : 0 < αMax := lt_of_lt_of_le hα hα₂
  set γ₂ := stepsize2Root2 LB a b c d μ θ β ε α; set barη := stepsize2BarEta LB τ μ ε αMax
  have hγ₂ := stepsize2Root2_pos hLB ha hb hc hd hμ₀ hμ₂ hθ hβ hε₀ hε₁ hα
  have hγη := stepsize2Root2_le_stepsize2BarEta hLB hτ hdτ ha hb hc hμ₀ hμ₂ hθ hβ hε₀ hε₁ hα hα₂
  have hroot := stepsize2AuxFun2_stepsize2Root2 hLB ha hb hc hd hμ₀ hμ₂ hθ hβ hε₀ hε₁ hα
  rw [stepsize2AuxFun2_apply] at hroot
  have hγ2 : γ₂ ^ 2 = γ₂ ^ μ * γ₂ ^ (2 - μ) := by rw [← Real.rpow_two]; exact rpow_split_mul₂ hγ₂
  have hγθ : γ₂ ^ θ = γ₂ ^ μ * γ₂ ^ (θ - μ) := rpow_split_mul₂ hγ₂
  have hγβ : γ₂ ^ β = γ₂ ^ μ * γ₂ ^ (β - μ) := rpow_split_mul₂ hγ₂
  have hbarη_pos := stepsize2BarEta_pos μ hLB hτ hε₀ hαMax
  have hR₁0 : 0 ≤ R₁ := ha.trans hR₁; have hR₄0 : 0 < R₄ := lt_of_lt_of_le (by positivity) hR₄
  have hR₅0 : 0 ≤ R₅ := (by positivity : 0 ≤ b * d ^ (θ - μ)).trans hR₅
  have hR₆0 : 0 ≤ R₆ := (by positivity : 0 ≤ c * d ^ (β - μ)).trans hR₆
  have ht1 := mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hγ₂.le hγη (by linarith : 0 ≤ 2 - μ)) (by positivity : 0 ≤ LB ^ 2))
    hR₄ (by positivity) (by positivity)
  have ht2 := mul_le_mul hR₅ (Real.rpow_le_rpow hγ₂.le hγη (by linarith : 0 ≤ θ - μ))
    (by positivity) hR₅0
  have ht3 := mul_le_mul hR₆ (Real.rpow_le_rpow hγ₂.le hγη (by linarith : 0 ≤ β - μ))
    (by positivity) hR₆0
  set S := R₁ + LB ^ 2 * barη ^ (2 - μ) * R₄ + R₅ * barη ^ (θ - μ) + R₆ * barη ^ (β - μ)
  have h2_pos : 0 < (2 : ℝ) ^ (3 - μ) := by positivity
  have hnum_le : ε ^ (2 - μ) * αMin ≤ (2 : ℝ) ^ (3 - μ) * S * γ₂ ^ μ := by
    have hsum : a + LB ^ 2 * d ^ (2 - μ) * γ₂ ^ (2 - μ) + b * d ^ (θ - μ) * γ₂ ^ (θ - μ) +
        c * d ^ (β - μ) * γ₂ ^ (β - μ) ≤ S := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (2 : ℝ) ^ (3 - μ) * γ₂ ^ μ)
    have hroot' : ε ^ (2 - μ) * α = (2 : ℝ) ^ (3 - μ) * γ₂ ^ μ *
        (a + LB ^ 2 * d ^ (2 - μ) * γ₂ ^ (2 - μ) + b * d ^ (θ - μ) * γ₂ ^ (θ - μ) +
          c * d ^ (β - μ) * γ₂ ^ (β - μ)) := by
      rw [hγ2, hγθ, hγβ] at hroot
      have hne : (2 : ℝ) ^ (3 - μ) ≠ 0 := h2_pos.ne'
      have hroot'' : ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α = γ₂ ^ μ *
          (a + LB ^ 2 * d ^ (2 - μ) * γ₂ ^ (2 - μ) + b * d ^ (θ - μ) * γ₂ ^ (θ - μ) +
            c * d ^ (β - μ) * γ₂ ^ (β - μ)) := by linarith
      calc ε ^ (2 - μ) * α = (2 : ℝ) ^ (3 - μ) * (ε ^ (2 - μ) / (2 : ℝ) ^ (3 - μ) * α) := by
            field_simp
        _ = _ := by rw [hroot'']; ring
    have hε_α := mul_le_mul_of_nonneg_left hα₁ (by positivity : 0 ≤ ε ^ (2 - μ))
    linarith
  have hdiv : ε ^ (2 - μ) * αMin / ((2 : ℝ) ^ (3 - μ) * S) ≤ γ₂ ^ μ :=
    (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (3 - μ) * S)).mpr (by linarith)
  rw [stepsize2MinBound2_def]
  have hpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / μ)
  rwa [rpow_inv_cancel₂ hγ₂.le hμ₀.ne'] at hpow

/-- Lower bound `stepsize2MinBound ... ≤ min σ (stepsize2Root ...)`. -/
theorem stepsize2MinBound_le_stepsize2Root_min_sigma
    {LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax a b c d α : ℝ}
    (hLB : 0 < LB) (hτ : 0 < τ) (hdτ : τ ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hμ₀ : 0 < μ) (hμ₂ : μ < 2) (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hαMin : 0 < αMin) (hα₁ : αMin ≤ α) (hα₂ : α ≤ αMax)
    (hR₁ : a ≤ R₁) (hR₂ : b * d ^ (θ - 2) ≤ R₂) (hR₃ : c * d ^ (β - 2) ≤ R₃)
    (hR₄ : d ^ (2 - μ) ≤ R₄) (hR₅ : b * d ^ (θ - μ) ≤ R₅) (hR₆ : c * d ^ (β - μ) ≤ R₆) :
    stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax ≤
      min σ (stepsize2Root LB a b c d μ θ β ε α) := by
  have hd : 0 ≤ d := (hτ.trans_le hdτ).le
  have h1 := stepsize2MinBound1_le_root1 hLB ha hb hc hd hμ₀ hμ₂ hθ hβ hε₀ hαMin hα₁ hα₂
    hR₁ hR₂ hR₃
  have h2 := stepsize2MinBound2_le_root2 hLB hτ hdτ ha hb hc hμ₀ hμ₂ hθ hβ hε₀ hε₁ hαMin hα₁
    hα₂ hR₁ hR₄ hR₅ hR₆
  rw [stepsize2MinBound_def, stepsize2Root_def, min_comm σ]
  exact min_le_min (min_le_min h1 h2) le_rfl

/-- $\epsilon$-independent positive constant $C_{\mathrm{const}}$ witnessing the
$\epsilon^{(2 - \mu)/\mu}$ lower-bound scaling of `stepsize2MinBound`. -/
noncomputable def stepsize2ScalingConst (LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax : ℝ) : ℝ :=
  min (min
    ((αMin / (2 * (LB ^ 2 * stepsizeEta LB αMax ^ (2 - μ) + (2 : ℝ) ^ (2 - μ) * R₁ +
      R₂ * stepsizeEta LB αMax ^ (θ - μ) + R₃ * stepsizeEta LB αMax ^ (β - μ)))) ^ (1 / μ))
    ((αMin / ((2 : ℝ) ^ (3 - μ) *
      (R₁ + LB ^ 2 * stepsize2BarEta LB τ μ 1 αMax ^ (2 - μ) * R₄ +
        R₅ * stepsize2BarEta LB τ μ 1 αMax ^ (θ - μ) +
        R₆ * stepsize2BarEta LB τ μ 1 αMax ^ (β - μ)))) ^ (1 / μ))) σ

/-- Definitional unfolding of `stepsize2ScalingConst`. -/
theorem stepsize2ScalingConst_def (LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax : ℝ) :
    stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax =
      min (min
        ((αMin / (2 * (LB ^ 2 * stepsizeEta LB αMax ^ (2 - μ) + (2 : ℝ) ^ (2 - μ) * R₁ +
          R₂ * stepsizeEta LB αMax ^ (θ - μ) + R₃ * stepsizeEta LB αMax ^ (β - μ)))) ^ (1 / μ))
        ((αMin / ((2 : ℝ) ^ (3 - μ) *
          (R₁ + LB ^ 2 * stepsize2BarEta LB τ μ 1 αMax ^ (2 - μ) * R₄ +
            R₅ * stepsize2BarEta LB τ μ 1 αMax ^ (θ - μ) +
            R₆ * stepsize2BarEta LB τ μ 1 αMax ^ (β - μ)))) ^ (1 / μ))) σ := by rfl

/-- Strict positivity of `stepsize2ScalingConst`. -/
theorem stepsize2ScalingConst_pos {LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ αMax : ℝ} (μ θ β : ℝ)
    (hLB : 0 < LB) (hτ : 0 < τ) (hαMin : 0 < αMin) (hαMax : 0 < αMax) (hσ : 0 < σ)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (hR₄ : 0 < R₄) (hR₅ : 0 ≤ R₅) (hR₆ : 0 ≤ R₆) :
    0 < stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax := by
  rw [stepsize2ScalingConst_def]
  have hη := stepsizeEta_pos hLB hαMax
  have hbar := stepsize2BarEta_pos μ hLB hτ (by norm_num : (0 : ℝ) < 1) hαMax
  exact lt_min (lt_min (Real.rpow_pos_of_pos (div_pos hαMin (by positivity)) _)
    (Real.rpow_pos_of_pos (div_pos hαMin (by positivity)) _)) hσ

private lemma scaling_rpow_factor {αMin num D₁ D₂ μ ε : ℝ}
    (hαMin : 0 ≤ αMin) (hD₁ : 0 < D₁) (hμ : 0 < μ) (hε : 0 ≤ ε)
    (hle : ε ^ (2 - μ) * (αMin / D₁) ≤ num / D₂) :
    (αMin / D₁) ^ (1 / μ) * ε ^ ((2 - μ) / μ) ≤ (num / D₂) ^ (1 / μ) := by
  have hdiv : (αMin / D₁) * ε ^ (2 - μ) ≤ num / D₂ := by linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / μ)
  rwa [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hε, show (2 - μ) * (1 / μ) = (2 - μ) / μ by ring] at hrpow

/-- Explicit $\epsilon^{(2 - \mu)/\mu}$ scaling theorem for Stepsize Choice 2: for every
$\epsilon \in (0, 1)$, $C_{\mathrm{const}} \epsilon^{(2 - \mu)/\mu} \le \gamma_{\min}(\epsilon)$
with an explicit positive $\epsilon$-independent constant $C_{\mathrm{const}}$. -/
theorem stepsize2ScalingConst_mul_rpow_le_stepsize2MinBound
    {LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax : ℝ}
    (hLB : 0 < LB) (hτ : 0 < τ) (hαMin : 0 < αMin) (hαMax : 0 < αMax) (hσ : 0 < σ)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃)
    (hR₄ : 0 < R₄) (hR₅ : 0 ≤ R₅) (hR₆ : 0 ≤ R₆)
    (hμ₀ : 0 < μ) (hμ₂ : μ < 2) (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax * ε ^ ((2 - μ) / μ) ≤
      stepsize2MinBound LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β ε αMax := by
  have hη := stepsizeEta_pos hLB hαMax
  have hbar1 := stepsize2BarEta_pos μ hLB hτ (by norm_num : (0 : ℝ) < 1) hαMax
  have hε_pow_le1 : ε ^ (2 - μ) ≤ 1 := Real.rpow_le_one hε₀.le hε₁.le (by linarith)
  have hε_scale_le1 : ε ^ ((2 - μ) / μ) ≤ 1 := Real.rpow_le_one hε₀.le hε₁.le (by positivity)
  have hε_neg_inv : ε ^ (2 - μ) * ε ^ (μ - 2) = 1 := by
    rw [← Real.rpow_add hε₀]; ring_nf; exact Real.rpow_zero ε
  have hbar_le : stepsize2BarEta LB τ μ ε αMax ≤ stepsize2BarEta LB τ μ 1 αMax := by
    rw [stepsize2BarEta_def, stepsize2BarEta_def]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [Real.one_rpow, one_mul]; exact mul_le_of_le_one_left hαMax.le hε_pow_le1
  set c₁ := (αMin / (2 * (LB ^ 2 * stepsizeEta LB αMax ^ (2 - μ) + (2 : ℝ) ^ (2 - μ) * R₁ +
    R₂ * stepsizeEta LB αMax ^ (θ - μ) + R₃ * stepsizeEta LB αMax ^ (β - μ)))) ^ (1 / μ)
  set c₂ := (αMin / ((2 : ℝ) ^ (3 - μ) *
    (R₁ + LB ^ 2 * stepsize2BarEta LB τ μ 1 αMax ^ (2 - μ) * R₄ +
      R₅ * stepsize2BarEta LB τ μ 1 αMax ^ (θ - μ) +
      R₆ * stepsize2BarEta LB τ μ 1 αMax ^ (β - μ)))) ^ (1 / μ)
  have hpart1 : c₁ * ε ^ ((2 - μ) / μ) ≤ stepsize2MinBound1 LB αMin R₁ R₂ R₃ μ θ β ε αMax := by
    set D₁ := 2 * (LB ^ 2 * stepsizeEta LB αMax ^ (2 - μ) + (2 : ℝ) ^ (2 - μ) * R₁ +
      R₂ * stepsizeEta LB αMax ^ (θ - μ) + R₃ * stepsizeEta LB αMax ^ (β - μ))
    set D₁ε := 2 * (LB ^ 2 * stepsizeEta LB αMax ^ (2 - μ) +
      (2 : ℝ) ^ (2 - μ) * R₁ * ε ^ (μ - 2) +
      R₂ * stepsizeEta LB αMax ^ (θ - μ) + R₃ * stepsizeEta LB αMax ^ (β - μ))
    have hD_le : ε ^ (2 - μ) * D₁ε ≤ D₁ := by
      have h1 := mul_le_of_le_one_left
        (by positivity : 0 ≤ LB ^ 2 * stepsizeEta LB αMax ^ (2 - μ)) hε_pow_le1
      have h2 : ε ^ (2 - μ) * ((2 : ℝ) ^ (2 - μ) * R₁ * ε ^ (μ - 2)) = (2 : ℝ) ^ (2 - μ) * R₁ := by
        calc ε ^ (2 - μ) * ((2 : ℝ) ^ (2 - μ) * R₁ * ε ^ (μ - 2))
            = (2 : ℝ) ^ (2 - μ) * R₁ * (ε ^ (2 - μ) * ε ^ (μ - 2)) := by ring
          _ = (2 : ℝ) ^ (2 - μ) * R₁ := by rw [hε_neg_inv, mul_one]
      have h3 := mul_le_of_le_one_left
        (by positivity : 0 ≤ R₂ * stepsizeEta LB αMax ^ (θ - μ)) hε_pow_le1
      have h4 := mul_le_of_le_one_left
        (by positivity : 0 ≤ R₃ * stepsizeEta LB αMax ^ (β - μ)) hε_pow_le1
      dsimp only [D₁, D₁ε]; nlinarith
    refine scaling_rpow_factor hαMin.le (by positivity) hμ₀ hε₀.le ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hD_le hαMin.le]
  have hpart2 : c₂ * ε ^ ((2 - μ) / μ) ≤
      stepsize2MinBound2 LB τ αMin R₁ R₄ R₅ R₆ μ θ β ε αMax := by
    set D₂ := (2 : ℝ) ^ (3 - μ) *
      (R₁ + LB ^ 2 * stepsize2BarEta LB τ μ 1 αMax ^ (2 - μ) * R₄ +
        R₅ * stepsize2BarEta LB τ μ 1 αMax ^ (θ - μ) +
        R₆ * stepsize2BarEta LB τ μ 1 αMax ^ (β - μ))
    set D₂ε := (2 : ℝ) ^ (3 - μ) *
      (R₁ + LB ^ 2 * stepsize2BarEta LB τ μ ε αMax ^ (2 - μ) * R₄ +
        R₅ * stepsize2BarEta LB τ μ ε αMax ^ (θ - μ) +
        R₆ * stepsize2BarEta LB τ μ ε αMax ^ (β - μ))
    have hD₂ε_pos : 0 < D₂ε := by
      have hbarε := stepsize2BarEta_pos μ hLB hτ hε₀ hαMax; positivity
    have hD_le : D₂ε ≤ D₂ := by
      have hbarε0 := stepsize2BarEta_nonneg LB τ μ ε αMax
      have hpow1 := Real.rpow_le_rpow hbarε0 hbar_le (show 0 ≤ 2 - μ by linarith)
      have hpow2 := Real.rpow_le_rpow hbarε0 hbar_le (show 0 ≤ θ - μ by linarith)
      have hpow3 := Real.rpow_le_rpow hbarε0 hbar_le (show 0 ≤ β - μ by linarith)
      have h2_pos : 0 < (2 : ℝ) ^ (3 - μ) := by positivity
      dsimp only [D₂, D₂ε]; gcongr
    refine scaling_rpow_factor hαMin.le (by positivity) hμ₀ hε₀.le ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hD₂ε_pos]
    have hmul := mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ αMin * ε ^ (2 - μ))
    linarith
  have hC_pos := stepsize2ScalingConst_pos μ θ β hLB hτ hαMin hαMax hσ hR₁ hR₂ hR₃ hR₄ hR₅ hR₆
  rw [stepsize2MinBound_def]
  refine le_min (le_min ?_ ?_) ?_
  · have h1 : stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax ≤ c₁ := by
      rw [stepsize2ScalingConst_def]; exact (min_le_left _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hε₀.le _)).trans hpart1
  · have h2 : stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax ≤ c₂ := by
      rw [stepsize2ScalingConst_def]; exact (min_le_left _ _).trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hε₀.le _)).trans hpart2
  · have hσ_le : stepsize2ScalingConst LB τ αMin σ R₁ R₂ R₃ R₄ R₅ R₆ μ θ β αMax ≤ σ := by
      rw [stepsize2ScalingConst_def]; exact min_le_right _ _
    exact (mul_le_of_le_one_right hC_pos.le hε_scale_le1).trans hσ_le

end StepsizeChoice2

end Papers.arxiv_2503_01070
