module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19501.GaussHypergeom
public import Papers.arxiv_2507_19501.RealGaussSum
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Euler Integral Representation and Unit-Argument Gauss Summation for `{}_2F_1`

Formalization of Section 7 (`Special cases`, Euler integral representation and dual Gauss
summation at `\widehat{x} = 1`, TeX L671–677) of Dwivedi and Cortés, *On the dual valued
generalized hypergeometric function and its special cases* (`arXiv:2507.19501v1`), together with
the first-order jet calculus (`dualJet`, `jetParam`, `dualGauss_eq_dualJet`) used to lift real
hypergeometric identities to `DualNumber ℝ`.

## Main declarations

* `Papers.«arxiv-2507.19501».dualJet`, `Papers.«arxiv-2507.19501».jetParam`,
  `Papers.«arxiv-2507.19501».dualGauss_eq_dualJet`,
  `Papers.«arxiv-2507.19501».differentiableAt_jetParam_ordinaryHypergeometric`: first-order jet
  calculus (`dualJet_param`, `dualJet_mul`, `dualJet_inv`, `dualJet_div`, `dualJet_pow`,
  `dualJet_dualPowDual`, `dualJet_dualGamma`, `dualJet_dualGamma_prod`) and representation of
  `dualGauss` via `ordinaryHypergeometric`.
* `Papers.«arxiv-2507.19501».dualGauss_eq_integral_Ioo`: Euler integral representation on `(0, 1)`
  (TeX L671).
* `Papers.«arxiv-2507.19501».dualGauss_one`, `Papers.«arxiv-2507.19501».dualGauss_one_eq_integral`:
  unit-argument dual Gauss summation theorem and Beta-integral evaluation at `\widehat{x} = 1`
  (TeX L675–677).

## Source correspondence

* Section 7 (`Special cases`, `arXiv:2507.19501v1`, TeX L671–677): Euler integral and Gauss
  summation at `\widehat{x} = 1`.
-/

public section

namespace Papers.arxiv_2507_19501

open Real TrivSqZeroExt Filter MeasureTheory Polynomial
open scoped DualNumber Nat Topology BigOperators

/-! ### 5. Euler Integral Representation and Dual Gauss Summation (TeX L671–677) -/

private lemma dualBeta_def (a b : DualNumber ℝ) :
    dualBeta a b = dualDiv (dualGamma a * dualGamma b) (dualGamma (a + b)) := rfl

/-- First-order real jet `f 0 + ε (deriv f 0)` in `DualNumber ℝ` of a real function. -/
@[expose] noncomputable def dualJet (f : ℝ → ℝ) : DualNumber ℝ := inl (f 0) + inr (deriv f 0)
theorem dualJet_def (f : ℝ → ℝ) : dualJet f = inl (f 0) + inr (deriv f 0) := rfl
@[simp] theorem dualJet_fst (f : ℝ → ℝ) : (dualJet f).fst = f 0 := by simp [dualJet]
@[simp] theorem dualJet_snd (f : ℝ → ℝ) : (dualJet f).snd = deriv f 0 := by simp [dualJet]

/-- Linear real-parameter perturbation `t ↦ c.fst + t * c.snd` representing `c : DualNumber ℝ`. -/
@[expose] def jetParam (c : DualNumber ℝ) (t : ℝ) : ℝ := c.fst + t * c.snd
theorem jetParam_def (c : DualNumber ℝ) (t : ℝ) : jetParam c t = c.fst + t * c.snd := rfl
/-- Derivative `c.snd` of `jetParam c` at any `t : ℝ`. -/
lemma hasDerivAt_jetParam (c : DualNumber ℝ) (t : ℝ) : HasDerivAt (jetParam c) c.snd t :=
  (((hasDerivAt_id t).mul_const c.snd).const_add c.fst).congr_deriv (one_mul c.snd)
/-- Differentiability of `jetParam c` at any `t : ℝ`. -/
lemma differentiableAt_jetParam (c : DualNumber ℝ) (t : ℝ) : DifferentiableAt ℝ (jetParam c) t :=
  (hasDerivAt_jetParam c t).differentiableAt
/-- Recovering `c : DualNumber ℝ` as `dualJet (jetParam c)`. -/
lemma dualJet_param (c : DualNumber ℝ) : dualJet (jetParam c) = c := by
  apply TrivSqZeroExt.ext <;> simp [dualJet, jetParam, (hasDerivAt_jetParam c 0).deriv]
/-- Local congruence of `dualJet` under eventual equality near `0`. -/
lemma dualJet_congr_eventuallyEq {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) : dualJet f = dualJet g := by
  apply TrivSqZeroExt.ext <;> simp [dualJet, h.self_of_nhds, h.deriv_eq]
/-- Multiplicativity of `dualJet` at `0` for differentiable functions. -/
lemma dualJet_mul {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
    dualJet f * dualJet g = dualJet (fun t ↦ f t * g t) := by
  apply TrivSqZeroExt.ext
  · simp [dualJet]
  · simp only [dualJet, dual_snd_mul, fst_add, fst_inl, fst_inr, add_zero,
      snd_add, snd_inl, snd_inr, zero_add, deriv_fun_mul hf hg]; ring
/-- Inversion formula for `dualJet` at `0` when `g 0 ≠ 0`. -/
lemma dualJet_inv {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 ≠ 0) :
    (dualJet g)⁻¹ = dualJet (fun t ↦ (g t)⁻¹) := by
  apply TrivSqZeroExt.ext
  · simp [dualJet]
  · simp [dualJet, deriv_fun_inv'' hg hg0, div_eq_mul_inv]; ring
/-- Quotient formula `dualDiv` for `dualJet` at `0` when `g 0 ≠ 0`. -/
lemma dualJet_div {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 ≠ 0) :
    dualDiv (dualJet f) (dualJet g) = dualJet (fun t ↦ f t / g t) := by
  rw [dualDiv_def, dualJet_inv hg hg0, dualJet_mul (g := fun t ↦ (g t)⁻¹) hf (hg.inv hg0)]
  simp only [div_eq_mul_inv]
/-- Natural-power formula for `dualJet` at `0`. -/
lemma dualJet_pow (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0) (k : ℕ) :
    (dualJet f) ^ k = dualJet (fun t ↦ (f t) ^ k) := by
  induction k with
  | zero => apply TrivSqZeroExt.ext <;> simp [dualJet]
  | succ k ih =>
    rw [pow_succ, ih, dualJet_mul (f := fun t ↦ (f t) ^ k) (hf.pow k) hf]; simp only [pow_succ]

private lemma differentiable_eval_poly (P : ℝ[X]) : Differentiable ℝ (fun s : ℝ ↦ P.eval s) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n r => simp [Polynomial.eval_monomial]

private lemma dualJet_ascPochhammer (c : DualNumber ℝ) (k : ℕ) :
    (ascPochhammer (DualNumber ℝ) k).eval c =
      dualJet (fun t ↦ (ascPochhammer ℝ k).eval (jetParam c t)) := by
  have hd := ((differentiable_eval_poly (ascPochhammer ℝ k)) (jetParam c 0)).hasDerivAt.comp 0
    (hasDerivAt_jetParam c 0)
  have hcomp : (fun t ↦ (ascPochhammer ℝ k).eval (jetParam c t)) =
      (fun s ↦ (ascPochhammer ℝ k).eval s) ∘ jetParam c := rfl
  apply TrivSqZeroExt.ext
  · simp [dualJet, jetParam]
  · simp only [dualJet, snd_add, snd_inl, snd_inr, zero_add, dualAscPochhammer_snd]
    rw [hcomp, hd.deriv]; simp only [jetParam, zero_mul, add_zero]; ring

/-- Representation of `dualPowDual a b` (`0 < a.fst`) as `dualJet` along `jetParam`. -/
lemma dualJet_dualPowDual {a b : DualNumber ℝ} (ha : 0 < a.fst) :
    dualPowDual a b = dualJet (fun t ↦ (jetParam a t) ^ (jetParam b t)) := by
  have hd := (hasDerivAt_jetParam a 0).rpow (hasDerivAt_jetParam b 0) (by simpa [jetParam] using ha)
  apply TrivSqZeroExt.ext
  · simp [dualJet, jetParam]
  · simp only [dualJet, snd_add, snd_inl, snd_inr, zero_add]
    rw [hd.deriv]
    simp only [dualPowDual_snd, jetParam, zero_mul, add_zero, Real.rpow_sub_one ha.ne']
    field_simp [ha.ne']

private lemma hasDerivAt_gamma_jetParam {a : DualNumber ℝ} (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) :
    HasDerivAt (fun t ↦ Real.Gamma (jetParam a t)) (deriv Real.Gamma (jetParam a 0) * a.snd) 0 := by
  have h0 : jetParam a 0 = a.fst := by simp [jetParam]
  exact (by rw [h0]; exact (Real.differentiableAt_Gamma ha).hasDerivAt :
    HasDerivAt Real.Gamma (deriv Real.Gamma (jetParam a 0)) (jetParam a 0)).comp
      (0 : ℝ) (hasDerivAt_jetParam a 0)

/-- Representation of `dualGamma a` as `dualJet` along `jetParam`. -/
lemma dualJet_dualGamma {a : DualNumber ℝ} (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) :
    dualGamma a = dualJet (fun t ↦ Real.Gamma (jetParam a t)) := by
  apply TrivSqZeroExt.ext
  · simp [dualJet, jetParam]
  · simp only [dualJet, snd_add, snd_inl, snd_inr, zero_add, dualGamma_snd]
    rw [(hasDerivAt_gamma_jetParam ha).deriv]; simp only [jetParam, zero_mul, add_zero]; ring

/-- Product jet representation and differentiability at `0` for `dualGamma a * dualGamma b`. -/
lemma dualJet_dualGamma_prod {a b : DualNumber ℝ}
    (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) (hb : ∀ j : ℕ, b.fst ≠ -(j : ℝ)) :
    dualGamma a * dualGamma b =
      dualJet (fun t ↦ Real.Gamma (jetParam a t) * Real.Gamma (jetParam b t)) ∧
    DifferentiableAt ℝ (fun t ↦ Real.Gamma (jetParam a t) * Real.Gamma (jetParam b t)) 0 := by
  have hda := (hasDerivAt_gamma_jetParam ha).differentiableAt
  have hdb := (hasDerivAt_gamma_jetParam hb).differentiableAt
  rw [dualJet_dualGamma ha, dualJet_dualGamma hb,
    dualJet_mul (f := fun t ↦ Real.Gamma (jetParam a t)) hda hdb]
  exact ⟨rfl, hda.mul hdb⟩

/-- Uniform bound `|jetParam c t| ≤ |c.fst| + |c.snd|` for `|t| ≤ 1`. -/
lemma jetParam_abs_le (c : DualNumber ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    |jetParam c t| ≤ |c.fst| + |c.snd| := by
  have h : |jetParam c t| ≤ |c.fst| + |t| * |c.snd| := by rw [← abs_mul]; exact abs_add_le _ _
  nlinarith [abs_nonneg c.snd]

private lemma abs_mul_snd_le_of_lt {s r t : ℝ} (ht : |t| ≤ r / (|s| + 1)) : |t| * |s| ≤ r := by
  have hpos : 0 < |s| + 1 := by positivity
  have hr : 0 ≤ r :=
    (div_nonneg_iff.mp ((abs_nonneg t).trans ht)).resolve_right (fun h ↦ by linarith) |>.1
  exact (mul_le_mul_of_nonneg_right ht (abs_nonneg s)).trans
    ((mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hr hpos.le)).trans_eq
      (div_mul_cancel₀ r hpos.ne'))

private lemma exists_ball_jetParam_ge_half {c : DualNumber ℝ} (hc : 0 < c.fst) :
    ∃ δ > 0, ∀ t ∈ Metric.ball (0 : ℝ) δ, c.fst / 2 ≤ jetParam c t := by
  refine ⟨c.fst / (2 * (|c.snd| + 1)), by positivity, fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, div_mul_eq_div_div] at ht
  have htc := abs_mul_snd_le_of_lt ht.le
  have := neg_abs_le (t * c.snd); rw [abs_mul] at this; dsimp only [jetParam]; linarith

private lemma exists_ball_jetParam_abs_le {c : DualNumber ℝ} {r : ℝ} (hc : |c.fst| < r) :
    ∃ δ > 0, ∀ t ∈ Metric.ball (0 : ℝ) δ, |jetParam c t| ≤ (|c.fst| + r) / 2 := by
  refine ⟨(r - |c.fst|) / (2 * (|c.snd| + 1)), div_pos (by linarith) (by positivity), fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, div_mul_eq_div_div] at ht
  have htc := abs_mul_snd_le_of_lt ht.le
  have h1 : |jetParam c t| ≤ |c.fst| + |t| * |c.snd| := by rw [← abs_mul]; exact abs_add_le _ _
  linarith

private lemma jetParam_add_nat_ge {c : DualNumber ℝ} {t : ℝ} (ht : |t| * |c.snd| ≤ 1) (j : ℕ) :
    (j : ℝ) - |c.fst| - 1 ≤ |jetParam c t + (j : ℝ)| := by
  have hrev : (j : ℝ) - |c.fst + t * c.snd| ≤ |jetParam c t + (j : ℝ)| := by
    have h := abs_sub_abs_le_abs_sub (j : ℝ) (-(c.fst + t * c.snd))
    rw [abs_neg, sub_neg_eq_add, add_comm (j : ℝ), Nat.abs_cast] at h; simpa [jetParam] using h
  have hc_abs : |c.fst + t * c.snd| ≤ |c.fst| + 1 := by
    have : |c.fst + t * c.snd| ≤ |c.fst| + |t| * |c.snd| := by rw [← abs_mul]; exact abs_add_le _ _
    linarith
  linarith

/-- Eventual strict contraction `|jetParam x t| < 1` near `0` when `dualAbs x < 1`. -/
lemma eventually_jetParam_abs_lt_one {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |jetParam x t| < 1 :=
  (ContinuousAt.abs (continuousAt_const.add
    (continuousAt_id.mul continuousAt_const))).eventually_lt continuousAt_const
    (by simpa [dualAbs_def, jetParam] using hx)

/-- Eventual non-vanishing of `jetParam b t + m` for all `m : ℕ` near `0`. -/
lemma eventually_jetParam_add_nat_ne_zero {b : DualNumber ℝ}
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ m : ℕ, jetParam b t + (m : ℝ) ≠ 0 := by
  let M : ℕ := Nat.ceil (|b.fst| + 2) + 1
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 / (|b.snd| + 1) :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by rw [abs_zero]; positivity)
  have hfin : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j ∈ Finset.range M, jetParam b t + (j : ℝ) ≠ 0 :=
    (Filter.eventually_all_finset (Finset.range M)).mpr fun j _ ↦
      ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
        continuousAt_const).eventually_ne
        (by intro h0; dsimp [id] at h0; exact hb j (by linarith))
  filter_upwards [hsmall, hfin] with t ht hfj m hm
  by_cases hmM : m < M
  · exact hfj m (Finset.mem_range.mpr hmM) hm
  · push Not at hmM
    have hM_le : |b.fst| + 2 ≤ (M : ℝ) := by
      have : |b.fst| + 2 ≤ (Nat.ceil (|b.fst| + 2) : ℝ) := Nat.le_ceil _
      dsimp only [M]; push_cast; linarith
    have hge := jetParam_add_nat_ge (abs_mul_snd_le_of_lt ht.le) m
    have hm_cast : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmM
    rw [hm, abs_zero] at hge; linarith

private lemma dualGaussTerm_eq_dualJet (a₁ a₂ b₁ x : DualNumber ℝ) (k : ℕ)
    (hb : ∀ m < k, b₁.fst ≠ -(m : ℝ)) :
    dualHypergeomCoeff ![a₁, a₂] ![b₁] k * x ^ k =
      dualJet (fun t ↦
        realHypergeomCoeff ![jetParam a₁ t, jetParam a₂ t] ![jetParam b₁ t] k *
          (jetParam x t) ^ k) := by
  let f1 : ℝ → ℝ := fun t ↦ (ascPochhammer ℝ k).eval (jetParam a₁ t)
  let f2 : ℝ → ℝ := fun t ↦ (ascPochhammer ℝ k).eval (jetParam a₂ t)
  let f3 : ℝ → ℝ := fun t ↦ (ascPochhammer ℝ k).eval (jetParam b₁ t) * (k ! : ℝ)
  let f4 : ℝ → ℝ := fun t ↦ (jetParam x t) ^ k
  have hd (c : DualNumber ℝ) :
      DifferentiableAt ℝ (fun t ↦ (ascPochhammer ℝ k).eval (jetParam c t)) 0 :=
    (differentiable_eval_poly _ _).comp 0 (differentiableAt_jetParam c 0)
  have hden_d : DifferentiableAt ℝ f3 0 := (hd b₁).mul (differentiableAt_const _)
  have hden0 : f3 0 ≠ 0 := by
    refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, hmk, hm⟩
    simp only [jetParam, zero_mul, add_zero] at hm; exact hb m hmk (by linarith)
  have hx_pow : x ^ k = dualJet f4 := by
    conv_lhs => rw [← dualJet_param x]
    exact dualJet_pow (jetParam x) (differentiableAt_jetParam x 0) k
  have hfac : (inl (k ! : ℝ) : DualNumber ℝ) = dualJet (fun _ ↦ (k ! : ℝ)) := by
    apply TrivSqZeroExt.ext <;> simp [dualJet]
  simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [dualJet_ascPochhammer a₁ k, dualJet_ascPochhammer a₂ k, dualJet_ascPochhammer b₁ k,
    hfac, hx_pow, dualJet_mul (f := f1) (g := f2) (hd a₁) (hd a₂),
    dualJet_mul (g := fun _ ↦ (k ! : ℝ)) (hd b₁) (differentiableAt_const _),
    dualJet_inv hden_d hden0,
    dualJet_mul (f := fun t ↦ f1 t * f2 t) (g := fun t ↦ (f3 t)⁻¹)
      ((hd a₁).mul (hd a₂)) (hden_d.inv hden0),
    dualJet_mul (f := fun t ↦ f1 t * f2 t * (f3 t)⁻¹) (g := f4)
      (((hd a₁).mul (hd a₂)).mul (hden_d.inv hden0)) ((differentiableAt_jetParam x 0).pow k)]
  refine congrArg dualJet (funext fun t ↦ ?_)
  simp [f1, f2, f3, f4, realHypergeomCoeff_def, Fin.prod_univ_two, div_eq_mul_inv]

/-- Uniform factorial lower bound on `|(ascPochhammer ℝ k).eval (jetParam c t)|` near `0`. -/
lemma exists_ascPochhammer_lower_bound (c : DualNumber ℝ)
    (hc : ∀ m : ℕ, c.fst ≠ -(m : ℝ)) :
    ∃ (M : ℕ) (μ C_b δ : ℝ), 0 < μ ∧ μ ≤ 1 ∧ 0 < C_b ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ t ∈ Metric.ball (0 : ℝ) δ,
        (∀ j : ℕ, μ ≤ |jetParam c t + (j : ℝ)|) ∧
        ∀ k : ℕ, C_b * (((k - M)! : ℕ) : ℝ) ≤ |(ascPochhammer ℝ k).eval (jetParam c t)| := by
  let M : ℕ := Nat.ceil (|c.fst| + 2) + 1
  let η : ℝ := Finset.inf' (Finset.range M) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    fun j ↦ |c.fst + (j : ℝ)|
  have hη_pos : 0 < η := (Finset.lt_inf'_iff _).mpr fun j _ ↦ by
    rw [abs_pos]; exact fun h0 ↦ hc j (by linarith)
  let δ : ℝ := min (min (1 / (|c.snd| + 1)) (η / (2 * (|c.snd| + 1)))) 1
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by positivity) (div_pos hη_pos (by positivity))) zero_lt_one
  let μ : ℝ := min (η / 2) 1
  have hμ_pos : 0 < μ := lt_min (by positivity) zero_lt_one; have hμ_le1 : μ ≤ 1 := min_le_right _ _
  refine ⟨M, μ, μ ^ M, δ, hμ_pos, hμ_le1, pow_pos hμ_pos M, hδ_pos, min_le_right _ _, fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have htc1 : |t| * |c.snd| ≤ 1 :=
    abs_mul_snd_le_of_lt (ht.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htc2 : |t| * |c.snd| ≤ η / 2 := by
    refine abs_mul_snd_le_of_lt ?_; rw [div_div]
    exact ht.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hlt_M : ∀ j < M, η / 2 ≤ |jetParam c t + (j : ℝ)| := fun j hj ↦ by
    have hηj : η ≤ |c.fst + (j : ℝ)| := Finset.inf'_le _ (Finset.mem_range.mpr hj)
    have hrev : |c.fst + (j : ℝ)| - |t * c.snd| ≤ |jetParam c t + (j : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (c.fst + (j : ℝ)) (-(t * c.snd))
      simpa [sub_neg_eq_add, jetParam, add_assoc, add_comm, add_left_comm] using this
    rw [abs_mul] at hrev; linarith
  have hge_M : ∀ j : ℕ, M ≤ j → ((j - M + 1 : ℕ) : ℝ) ≤ |jetParam c t + (j : ℝ)| := fun j hj ↦ by
    have hM_le : |c.fst| + 2 ≤ (M : ℝ) := by
      have : |c.fst| + 2 ≤ (Nat.ceil (|c.fst| + 2) : ℝ) := Nat.le_ceil _
      dsimp only [M]; push_cast; linarith
    have hge := jetParam_add_nat_ge htc1 j
    rw [Nat.cast_add, Nat.cast_sub hj, Nat.cast_one]; linarith
  have hlow_le : ∀ k ≤ M, μ ^ k ≤ |(ascPochhammer ℝ k).eval (jetParam c t)| := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, abs_mul, pow_succ]
      exact mul_le_mul (ih (Nat.le_of_succ_le hk))
        ((min_le_left _ _).trans (hlt_M k hk)) hμ_pos.le (abs_nonneg _)
  have hlow_add : ∀ d : ℕ, μ ^ M * (d ! : ℝ) ≤ |(ascPochhammer ℝ (M + d)).eval (jetParam c t)| := by
    intro d; induction d with
    | zero => simpa using hlow_le M le_rfl
    | succ d ih =>
      rw [show M + (d + 1) = (M + d) + 1 by omega, ascPochhammer_succ_eval, abs_mul,
        Nat.factorial_succ, Nat.cast_mul]
      have hfac_ge : ((d + 1 : ℕ) : ℝ) ≤ |jetParam c t + ((M + d : ℕ) : ℝ)| := by
        have h := hge_M (M + d) (Nat.le_add_right M d); rwa [Nat.add_sub_cancel_left] at h
      exact (show μ ^ M * (((d + 1 : ℕ) : ℝ) * (d ! : ℝ)) =
        (μ ^ M * (d ! : ℝ)) * ((d + 1 : ℕ) : ℝ) by ring).trans_le
        (mul_le_mul ih hfac_ge (Nat.cast_nonneg _) (abs_nonneg _))
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · by_cases hjM : j < M
    · exact (min_le_left _ _).trans (hlt_M j hjM)
    · push Not at hjM; exact hμ_le1.trans ((Nat.one_le_cast.mpr (by omega)).trans (hge_M j hjM))
  · by_cases hkM : k ≤ M
    · rw [show k - M = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one]
      exact (pow_le_pow_of_le_one hμ_pos.le hμ_le1 hkM).trans (hlow_le k hkM)
    · push Not at hkM; simpa [Nat.add_sub_of_le hkM.le] using hlow_add (k - M)

/-- Polynomial-in-`k` upper bound on real `{}_2F_1` series coefficients. -/
lemma realHypergeomCoeff_gauss_bound {N₁ N₂ M k : ℕ} {C_b w₁ w₂ w₃ : ℝ}
    (hN1 : 1 ≤ N₁) (hN2 : 1 ≤ N₂) (hCb : 0 < C_b) (hk : 1 ≤ k)
    (hw1 : |w₁| + 1 ≤ (N₁ : ℝ)) (hw2 : |w₂| + 1 ≤ (N₂ : ℝ))
    (hw3 : C_b * (((k - M)! : ℕ) : ℝ) ≤ |(ascPochhammer ℝ k).eval w₃|) :
    |realHypergeomCoeff ![w₁, w₂] ![w₃] k| ≤
      C_b⁻¹ * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ M) := by
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hkm_pos : (0 : ℝ) < ((k - M)! : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_km := factorial_le_sub_factorial_mul_pow M hk
  simp only [realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_div, abs_mul, Nat.abs_cast]
  refine (div_le_div₀ (by positivity)
    (mul_le_mul (ascPochhammer_and_deriv_abs_le k N₁ hN1 hw1).1
      (ascPochhammer_and_deriv_abs_le k N₂ hN2 hw2).1 (abs_nonneg _) (by positivity))
    (by positivity) (mul_le_mul_of_nonneg_right hw3 (Nat.cast_nonneg _))).trans ?_
  rw [show ((k ! : ℝ) * (N₁ + k : ℝ) ^ N₁) * ((k ! : ℝ) * (N₂ + k : ℝ) ^ N₂) /
      (C_b * (((k - M)! : ℕ) : ℝ) * (k ! : ℝ)) =
      (k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂) / (C_b * (((k - M)! : ℕ) : ℝ)) by
    field_simp [hk_ne, hCb.ne', hkm_pos.ne']]
  exact (by gcongr : (k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂) /
    (C_b * (((k - M)! : ℕ) : ℝ)) ≤ ((((k - M)! : ℕ) : ℝ) * ((k : ℝ) ^ M)) *
      ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂) / (C_b * (((k - M)! : ℕ) : ℝ))).trans_eq
    (by field_simp [hCb.ne', hkm_pos.ne'])

/-- Jet identity and differentiability at `0` for `dualGauss a₁ a₂ b₁ x` on `dualAbs x < 1`. -/
lemma dualGauss_eq_dualJet_and_diff (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    dualGauss a₁ a₂ b₁ x = dualJet (fun t ↦ ordinaryHypergeometric
      (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) (jetParam x t)) ∧
    DifferentiableAt ℝ (fun t ↦ ordinaryHypergeometric
      (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) (jetParam x t)) 0 := by
  let F : ℝ → ℝ := fun t ↦
    ordinaryHypergeometric (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) (jetParam x t)
  let g : ℕ → ℝ → ℝ := fun k t ↦
    realHypergeomCoeff ![jetParam a₁ t, jetParam a₂ t] ![jetParam b₁ t] k * (jetParam x t) ^ k
  have hterm_jet : ∀ k : ℕ, dualHypergeomCoeff ![a₁, a₂] ![b₁] k * x ^ k = dualJet (g k) :=
    fun k ↦ dualGaussTerm_eq_dualJet a₁ a₂ b₁ x k fun m _ ↦ hb m
  have hx1 : |x.fst| < 1 := by simpa [dualAbs_def] using hx
  let r₀ : ℝ := (|x.fst| + 1) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [abs_nonneg x.fst]
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  obtain ⟨δ_x, hδx_pos, hx_ball⟩ := exists_ball_jetParam_abs_le hx1
  obtain ⟨M, μ, C_b, δ_b, hμ_pos, _, hCb_pos, hδb_pos, hδb_le1, hb_low⟩ :=
    exists_ascPochhammer_lower_bound b₁ hb
  let δ : ℝ := min δ_x δ_b
  have hδ_pos : 0 < δ := lt_min hδx_pos hδb_pos
  let N₁ : ℕ := Nat.ceil (|a₁.fst| + |a₁.snd| + 1)
  let N₂ : ℕ := Nat.ceil (|a₂.fst| + |a₂.snd| + 1)
  have hN1_pos : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hN2_pos : 1 ≤ N₂ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hb_ne_all : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ k : ℕ,
      (ascPochhammer ℝ k).eval (jetParam b₁ t) ≠ 0 := fun t ht k h0 ↦ by
    have hpos : 0 < C_b * (((k - M)! : ℕ) : ℝ) :=
      mul_pos hCb_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hle := (hb_low t (Metric.ball_subset_ball (min_le_right _ _) ht)).2 k
    rw [h0, abs_zero] at hle; linarith
  let C_tot : ℝ := (|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹ + |x.snd|) * C_b⁻¹
  let u : ℕ → ℝ := fun k ↦ C_tot *
    (((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ (M + 2)) * r₀ ^ (k - 1))
  have hu_sum : Summable u := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_rpow_mul_pow_of_lt_one (N₁ + N₂ + M + 2 : ℕ) hr₀_pos.le hr₀_lt1).mul_left
        (C_tot * ((N₁ + 1 : ℝ) ^ N₁ * (N₂ + 1 : ℝ) ^ N₂) * r₀⁻¹)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h1_le_k : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hp : ∀ N : ℕ, ((N : ℝ) + (k : ℝ)) ^ N ≤ ((N : ℝ) + 1) ^ N * (k : ℝ) ^ N := fun N ↦ by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) N
    have hp1 := hp N₁; have hp2 := hp N₂
    have hrk : r₀ ^ (k - 1) = r₀⁻¹ * r₀ ^ k := by
      rw [← mul_inv_cancel_left₀ hr₀_pos.ne' (r₀ ^ (k - 1)), mul_left_comm, ← pow_succ',
        Nat.sub_add_cancel hk]
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [u]; positivity)]; dsimp only [u]
    calc C_tot * (((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ (M + 2)) * r₀ ^ (k - 1))
        ≤ C_tot * ((((N₁ + 1 : ℝ) ^ N₁ * (k : ℝ) ^ N₁) *
            ((N₂ + 1 : ℝ) ^ N₂ * (k : ℝ) ^ N₂) * (k : ℝ) ^ (M + 2)) * (r₀⁻¹ * r₀ ^ k)) := by
              rw [hrk]; gcongr
      _ = C_tot * ((N₁ + 1 : ℝ) ^ N₁ * (N₂ + 1 : ℝ) ^ N₂) * r₀⁻¹ *
            ((k : ℝ) ^ ((N₁ + N₂ + M + 2 : ℕ) : ℝ) * r₀ ^ k) := by
              rw [Real.rpow_natCast, show N₁ + N₂ + M + 2 = N₁ + N₂ + (M + 2) by omega,
                pow_add, pow_add]; ring
  have hg_deriv : ∀ k t, t ∈ Metric.ball (0 : ℝ) δ → HasDerivAt (g k) (deriv (g k) t) t :=
    fun k t ht ↦ by
      have ha (c : DualNumber ℝ) :=
        (differentiable_eval_poly (ascPochhammer ℝ k) _).comp t (differentiableAt_jetParam c t)
      rw [show g k = fun s ↦ ((ascPochhammer ℝ k).eval (jetParam a₁ s) *
          (ascPochhammer ℝ k).eval (jetParam a₂ s)) /
          ((ascPochhammer ℝ k).eval (jetParam b₁ s) * (k ! : ℝ)) * (jetParam x s) ^ k by
        funext s; simp [g, realHypergeomCoeff_def, Fin.prod_univ_two]]
      have hden_ne : (ascPochhammer ℝ k).eval (jetParam b₁ t) * (k ! : ℝ) ≠ 0 :=
        mul_ne_zero (hb_ne_all t ht k) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
      exact ((((ha a₁).mul (ha a₂)).div ((ha b₁).mul (differentiableAt_const _)) hden_ne).mul
        ((differentiableAt_jetParam x t).pow k)).hasDerivAt
  have hg_bound : ∀ k t, t ∈ Metric.ball (0 : ℝ) δ → ‖deriv (g k) t‖ ≤ u k := by
    intro k t ht
    have hx_le : |jetParam x t| ≤ r₀ := hx_ball t (Metric.ball_subset_ball (min_le_left _ _) ht)
    obtain ⟨hb_fac, hb_poch⟩ := hb_low t (Metric.ball_subset_ball (min_le_right _ _) ht)
    have ht1 : |t| ≤ 1 := by
      have h := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) ht)
      rw [Real.dist_eq, sub_zero] at h; exact h.le.trans hδb_le1
    cases k with
    | zero =>
      rw [show g 0 = fun _ ↦ (1 : ℝ) by funext s; simp [g, realHypergeomCoeff_def],
        deriv_const, norm_zero]; dsimp only [u]; positivity
    | succ m =>
      let k := m + 1
      have h_eq : deriv (g k) t =
          (dualHypergeomCoeff
            ![inl (jetParam a₁ t) + inr a₁.snd, inl (jetParam a₂ t) + inr a₂.snd]
            ![inl (jetParam b₁ t) + inr b₁.snd] k *
            (inl (jetParam x t) + inr x.snd) ^ k).snd := by
        have h1 := congrArg snd (dualGaussTerm_eq_dualJet
          (inl (jetParam a₁ t) + inr a₁.snd) (inl (jetParam a₂ t) + inr a₂.snd)
          (inl (jetParam b₁ t) + inr b₁.snd) (inl (jetParam x t) + inr x.snd) k fun r _ ↦ by
            simp only [fst_add, fst_inl, fst_inr, add_zero]
            intro h0; exact (hb_fac r).not_gt (by simp [h0, hμ_pos]))
        rw [show (fun s : ℝ ↦ realHypergeomCoeff
              ![jetParam (inl (jetParam a₁ t) + inr a₁.snd) s,
                jetParam (inl (jetParam a₂ t) + inr a₂.snd) s]
              ![jetParam (inl (jetParam b₁ t) + inr b₁.snd) s] k *
              (jetParam (inl (jetParam x t) + inr x.snd) s) ^ k) =
            fun s : ℝ ↦ g k (s + t) by funext s; simp [g, jetParam]; ring_nf] at h1
        simpa [dualJet, deriv_comp_add_const] using h1.symm
      rw [Real.norm_eq_abs, h_eq]
      have hw1 : |jetParam a₁ t| + 1 ≤ (N₁ : ℝ) :=
        (by linarith [jetParam_abs_le a₁ ht1] : |jetParam a₁ t| + 1 ≤ |a₁.fst| + |a₁.snd| + 1).trans
          (Nat.le_ceil _)
      have hw2 : |jetParam a₂ t| + 1 ≤ (N₂ : ℝ) :=
        (by linarith [jetParam_abs_le a₂ ht1] : |jetParam a₂ t| + 1 ≤ |a₂.fst| + |a₂.snd| + 1).trans
          (Nat.le_ceil _)
      obtain ⟨hP1_le, hD1_le⟩ := ascPochhammer_and_deriv_abs_le k N₁ hN1_pos hw1
      obtain ⟨hP2_le, hD2_le⟩ := ascPochhammer_and_deriv_abs_le k N₂ hN2_pos hw2
      let P (c : DualNumber ℝ) := (ascPochhammer ℝ k).eval (jetParam c t)
      let D (c : DualNumber ℝ) := deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam c t)
      have hPb_ne : P b₁ ≠ 0 := hb_ne_all t ht k
      have hk_fac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hpoch_deriv_b : |D b₁| ≤ (k : ℝ) * μ⁻¹ * |P b₁| := by
        dsimp only [D, P]; rw [(hasDerivAt_ascPochhammer_eval k (jetParam b₁ t)).deriv]
        have hterm_le : ∀ r ∈ Finset.range k,
            |∏ s ∈ (Finset.range k).erase r, (jetParam b₁ t + (s : ℝ))| ≤
              μ⁻¹ * |(ascPochhammer ℝ k).eval (jetParam b₁ t)| := fun r hr ↦ by
          have hmul := Finset.mul_prod_erase (Finset.range k)
            (fun s : ℕ ↦ jetParam b₁ t + (s : ℝ)) hr
          rw [← ascPochhammer_eval_eq_prod] at hmul
          have hwr_pos : 0 < |jetParam b₁ t + (r : ℝ)| := lt_of_lt_of_le hμ_pos (hb_fac r)
          rw [show |∏ s ∈ (Finset.range k).erase r, (jetParam b₁ t + (s : ℝ))| =
              |jetParam b₁ t + (r : ℝ)|⁻¹ * |(ascPochhammer ℝ k).eval (jetParam b₁ t)| by
            rw [← hmul, abs_mul, ← mul_assoc, inv_mul_cancel₀ hwr_pos.ne', one_mul]]
          gcongr; exact hb_fac r
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum hterm_le).trans_eq (by simp [mul_assoc]))
      have hsnd_expand :
          (dualHypergeomCoeff
            ![inl (jetParam a₁ t) + inr a₁.snd, inl (jetParam a₂ t) + inr a₂.snd]
            ![inl (jetParam b₁ t) + inr b₁.snd] k *
            (inl (jetParam x t) + inr x.snd) ^ k).snd =
          (a₁.snd * (D a₁ * P a₂) + a₂.snd * (P a₁ * D a₂) -
            b₁.snd * (P a₁ * P a₂ * (D b₁ / P b₁))) / (P b₁ * (k ! : ℝ)) * (jetParam x t) ^ k +
          (P a₁ * P a₂) / (P b₁ * (k ! : ℝ)) * ((k : ℝ) * (jetParam x t) ^ (k - 1) * x.snd) := by
        simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, dual_snd_mul,
          dual_fst_mul, dualAscPochhammer_fst, dualAscPochhammer_snd, fst_add, fst_inl, fst_inr,
          add_zero, snd_add, snd_inl, snd_inr, zero_add, dual_fst_inv, dual_snd_inv,
          dual_fst_pow, dual_snd_pow]
        dsimp only [P, D] at hPb_ne ⊢; field_simp [hPb_ne, hk_fac_ne]; ring
      rw [hsnd_expand]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos m)
      have hxk_le : |jetParam x t| ^ k ≤ (k : ℝ) * r₀ ^ (k - 1) := by
        have h2 : r₀ ^ k = r₀ * r₀ ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_pos m)]
        exact ((pow_le_pow_left₀ (abs_nonneg _) hx_le k).trans h2.le).trans
          (by gcongr; linarith [hr₀_lt1, hk_ge1])
      have hxk1_le : |jetParam x t| ^ (k - 1) ≤ r₀ ^ (k - 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hx_le (k - 1)
      let M1 := (k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁); let M2 := (k ! : ℝ) * ((N₂ + k : ℝ) ^ N₂)
      let K_fac := (N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ M
      let B_base := ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ (M + 2)) * r₀ ^ (k - 1)
      have hpow_m2 : (k : ℝ) ^ M * (k : ℝ) * (k : ℝ) = (k : ℝ) ^ (M + 2) := by simp [pow_add]; ring
      have hdb_div : |D b₁ / P b₁| ≤ (k : ℝ) * μ⁻¹ := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hPb_ne)]; exact hpoch_deriv_b
      let N_num := a₁.snd * (D a₁ * P a₂) + a₂.snd * (P a₁ * D a₂) -
        b₁.snd * (P a₁ * P a₂ * (D b₁ / P b₁))
      have htri : |N_num| ≤ (|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * ((k : ℝ) * (M1 * M2)) := by
        dsimp only [N_num]
        have h1 := abs_sub (a₁.snd * (D a₁ * P a₂) + a₂.snd * (P a₁ * D a₂))
          (b₁.snd * (P a₁ * P a₂ * (D b₁ / P b₁)))
        have h2 := abs_add_le (a₁.snd * (D a₁ * P a₂)) (a₂.snd * (P a₁ * D a₂))
        simp only [abs_mul] at h1 h2
        dsimp only [M1, M2, P, D] at hP1_le hP2_le hD1_le hD2_le ⊢
        rw [mul_assoc] at hD1_le hD2_le
        calc |a₁.snd * (D a₁ * P a₂) + a₂.snd * (P a₁ * D a₂) -
              b₁.snd * (P a₁ * P a₂ * (D b₁ / P b₁))|
            ≤ |a₁.snd| * (|D a₁| * |P a₂|) + |a₂.snd| * (|P a₁| * |D a₂|) +
              |b₁.snd| * (|P a₁| * |P a₂| * |D b₁ / P b₁|) := by linarith only [h1, h2]
          _ ≤ |a₁.snd| * (((k : ℝ) * ((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁))) *
                ((k ! : ℝ) * ((N₂ + k : ℝ) ^ N₂))) +
              |a₂.snd| * (((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁)) *
                ((k : ℝ) * ((k ! : ℝ) * ((N₂ + k : ℝ) ^ N₂)))) +
              |b₁.snd| * (((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁)) *
                ((k ! : ℝ) * ((N₂ + k : ℝ) ^ N₂)) * ((k : ℝ) * μ⁻¹)) := by gcongr
          _ = (|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) *
                ((k : ℝ) * ((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁) *
                  ((k ! : ℝ) * ((N₂ + k : ℝ) ^ N₂)))) := by ring
      have hratio_up : (M1 * M2) / (|P b₁| * (k ! : ℝ)) ≤ C_b⁻¹ * K_fac := by
        have hfk := factorial_le_sub_factorial_mul_pow M (Nat.succ_pos m)
        have hkM_ne : (((k - M)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        calc (M1 * M2) / (|P b₁| * (k ! : ℝ))
            = ((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂)) / |P b₁| := by
                dsimp only [M1, M2]; field_simp [hk_fac_ne]
          _ ≤ ((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂)) /
                (C_b * (((k - M)! : ℕ) : ℝ)) := by gcongr; exact hb_poch k
          _ ≤ ((((k - M)! : ℕ) : ℝ) * ((k : ℝ) ^ M) *
                ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂)) / (C_b * (((k - M)! : ℕ) : ℝ)) := by
                gcongr
          _ = C_b⁻¹ * K_fac := by dsimp only [K_fac]; field_simp [hCb_pos.ne', hkM_ne]
      have hcoeff_b : |P a₁| * |P a₂| / (|P b₁| * (k ! : ℝ)) ≤ C_b⁻¹ * K_fac :=
        (div_le_div_of_nonneg_right (mul_le_mul hP1_le hP2_le (abs_nonneg _) (by positivity))
          (by positivity)).trans hratio_up
      have hterm1 : |N_num / (P b₁ * (k ! : ℝ)) * (jetParam x t) ^ k| ≤
          ((|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * C_b⁻¹) * B_base := by
        simp only [abs_mul, abs_div, abs_pow, Nat.abs_cast]
        calc |N_num| / (|P b₁| * (k ! : ℝ)) * |jetParam x t| ^ k
            ≤ ((|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * ((k : ℝ) * (M1 * M2)) /
                (|P b₁| * (k ! : ℝ))) * ((k : ℝ) * r₀ ^ (k - 1)) := by gcongr
          _ = ((|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * (k : ℝ) *
                ((M1 * M2) / (|P b₁| * (k ! : ℝ)))) * ((k : ℝ) * r₀ ^ (k - 1)) := by ring
          _ ≤ ((|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * (k : ℝ) * (C_b⁻¹ * K_fac)) *
                ((k : ℝ) * r₀ ^ (k - 1)) := by gcongr
          _ = ((|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * C_b⁻¹) * B_base := by
                dsimp only [B_base, K_fac]; rw [← hpow_m2]; ring
      have hterm2 : |(P a₁ * P a₂) / (P b₁ * (k ! : ℝ)) *
            ((k : ℝ) * (jetParam x t) ^ (k - 1) * x.snd)| ≤ (|x.snd| * C_b⁻¹) * B_base := by
        simp only [abs_mul, abs_div, abs_pow, Nat.abs_cast]
        have hkm1_le : (k : ℝ) ^ M * (k : ℝ) ≤ (k : ℝ) ^ (M + 2) := by
          rw [← hpow_m2]; exact le_mul_of_one_le_right (by positivity) hk_ge1
        calc |P a₁| * |P a₂| / (|P b₁| * (k ! : ℝ)) *
              ((k : ℝ) * |jetParam x t| ^ (k - 1) * |x.snd|)
            ≤ (C_b⁻¹ * K_fac) * ((k : ℝ) * r₀ ^ (k - 1) * |x.snd|) := by gcongr
          _ = (C_b⁻¹ * (N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * |x.snd| * r₀ ^ (k - 1)) *
              ((k : ℝ) ^ M * (k : ℝ)) := by dsimp only [K_fac]; ring
          _ ≤ (C_b⁻¹ * (N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * |x.snd| * r₀ ^ (k - 1)) *
              (k : ℝ) ^ (M + 2) := mul_le_mul_of_nonneg_left hkm1_le (by positivity)
          _ = (|x.snd| * C_b⁻¹) * B_base := by dsimp only [B_base]; ring
      refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
      dsimp only [u, C_tot, B_base]; ring
  have hg_sum_ball : ∀ t ∈ Metric.ball (0 : ℝ) δ, HasSum (fun k ↦ g k t) (F t) := fun t ht ↦ by
    have hxt : ‖jetParam x t‖ < 1 := by
      rw [Real.norm_eq_abs]
      exact (hx_ball t (Metric.ball_subset_ball (min_le_left _ _) ht)).trans_lt hr₀_lt1
    refine (hasSum_ordinaryHypergeometric
      (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) hxt).congr_fun fun k ↦ ?_
    simp only [g, realHypergeomCoeff_def, ordinaryHypergeometricCoefficient, Fin.prod_univ_two,
      Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      div_eq_mul_inv, mul_inv]; ring
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) δ) (y₀ := 0) hu_sum
    Metric.isOpen_ball (convex_ball (0 : ℝ) δ).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hδ_pos) (hg_sum_ball 0 (Metric.mem_ball_self hδ_pos)).summable
    (Metric.mem_ball_self hδ_pos)
  have hfun_nhds : (fun t ↦ ∑' k, g k t) =ᶠ[𝓝 (0 : ℝ)] F :=
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)))
      fun t ht ↦ (hg_sum_ball t ht).tsum_eq
  refine ⟨?_, hd_tsum.differentiableAt.congr_of_eventuallyEq hfun_nhds.symm⟩
  apply TrivSqZeroExt.ext
  · rw [dualGauss_fst]; dsimp only [dualJet, F]
    simp only [fst_add, fst_inl, fst_inr, add_zero]
    dsimp only [F] at hg_sum_ball
    rw [← (hg_sum_ball 0 (Metric.mem_ball_self hδ_pos)).tsum_eq]
    exact tsum_congr fun k ↦ by
      have hk1 := congrArg fst (hterm_jet k)
      simpa only [dualJet, fst_add, fst_inl, fst_inr, add_zero] using hk1
  · rw [dualGauss_snd]
    simp only [dualJet, snd_add, snd_inl, snd_inr, zero_add]
    dsimp only [F] at hfun_nhds
    rw [← hfun_nhds.deriv_eq, hd_tsum.deriv]
    exact tsum_congr fun k ↦ by
      have hk2 := congrArg snd (hterm_jet k)
      simpa only [dualJet, snd_add, snd_inl, snd_inr, zero_add] using hk2

/-- Representation of `dualGauss a₁ a₂ b₁ x` as `dualJet` of `ordinaryHypergeometric`. -/
lemma dualGauss_eq_dualJet (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    dualGauss a₁ a₂ b₁ x = dualJet (fun t ↦ ordinaryHypergeometric
      (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) (jetParam x t)) :=
  (dualGauss_eq_dualJet_and_diff a₁ a₂ b₁ hb hx).1

/-- Differentiability at `t = 0` of `ordinaryHypergeometric` along `jetParam`. -/
lemma differentiableAt_jetParam_ordinaryHypergeometric (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    DifferentiableAt ℝ (fun t ↦ ordinaryHypergeometric
      (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) (jetParam x t)) 0 :=
  (dualGauss_eq_dualJet_and_diff a₁ a₂ b₁ hb hx).2

private lemma abs_log_le_rpow_div {u p : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hp : 0 < p) :
    |Real.log u| ≤ p⁻¹ * u ^ (-p) := by
  rw [abs_of_neg (Real.log_neg hu0 hu1)]
  have h1 := Real.neg_rpow_div_le_log hu0.le hp
  linarith [show -(u ^ (-p) / p) = -u ^ (-p) / p by ring,
    show u ^ (-p) / p = p⁻¹ * u ^ (-p) from div_eq_inv_mul _ _]

private lemma one_sub_mul_bounds {u y r : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hr1 : r ≤ 1)
    (hy : |y| ≤ r) : 1 - r ≤ 1 - u * y ∧ 1 - u * y ≤ 2 := by
  have hub : |u * y| ≤ r := by
    rw [abs_mul, abs_of_pos hu0]; exact (mul_le_of_le_one_left (abs_nonneg _) hu1).trans hy
  exact ⟨by linarith [(abs_le.mp hub).2], by linarith [(abs_le.mp hub).1, hr1]⟩

private lemma rpow_one_sub_mul_le {u y e B : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : |y| ≤ r) (he : |e| ≤ B) :
    (1 - u * y) ^ e ≤ 2 ^ B * (1 - r) ^ (-B) := by
  have hB : 0 ≤ B := (abs_nonneg e).trans he
  obtain ⟨h1uy_ge, h1uy_le⟩ := one_sub_mul_bounds hu0 hu1 hr1.le hy
  have h1uy_pos : 0 < 1 - u * y := by linarith
  rcases le_total 1 (1 - u * y) with hge1 | hle1
  · have h1 := (Real.rpow_le_rpow_of_exponent_le hge1 ((le_abs_self e).trans he)).trans
      (Real.rpow_le_rpow h1uy_pos.le h1uy_le hB)
    have h3 : (1 : ℝ) ≤ (1 - r) ^ (-B) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith [hB])
    nlinarith [Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) B]
  · have h1 := (Real.rpow_le_rpow_of_exponent_ge h1uy_pos hle1 (abs_le.mp he).1).trans
      (Real.rpow_le_rpow_of_nonpos (x := 1 - r) (y := 1 - u * y) (z := -B)
        (by linarith [hr1]) h1uy_ge (by linarith [hB]))
    have h3 : (1 : ℝ) ≤ 2 ^ B := Real.one_le_rpow (by norm_num) hB
    nlinarith [Real.rpow_nonneg (show 0 ≤ 1 - r by linarith) (-B)]

private lemma hasDerivAt_eulerIntegral (a₁ a₂ b₁ : DualNumber ℝ)
    (ha₁ : 0 < a₁.fst) (hba₁ : 0 < (b₁ - a₁).fst) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    ∃ δ > 0, (∀ t ∈ Metric.ball (0 : ℝ) δ,
        a₁.fst / 2 ≤ jetParam a₁ t ∧ (b₁ - a₁).fst / 2 ≤ jetParam (b₁ - a₁) t ∧
        |jetParam x t| ≤ (|x.fst| + 1) / 2) ∧
      HasDerivAt (fun t : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
          u ^ (jetParam a₁ t - 1) * (1 - u) ^ (jetParam (b₁ - a₁) t - 1) *
            (1 - u * jetParam x t) ^ (-jetParam a₂ t))
        (∫ u in Set.Ioo (0 : ℝ) 1, (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - 1) *
            dualPowDual (1 - inl u * x) (-a₂)).snd) 0 := by
  have hx1 : |x.fst| < 1 := by simpa [dualAbs_def] using hx
  let r₀ : ℝ := (|x.fst| + 1) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [abs_nonneg x.fst]
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  obtain ⟨δ₁, hδ₁, hball₁⟩ := exists_ball_jetParam_ge_half ha₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ := exists_ball_jetParam_ge_half hba₁
  obtain ⟨δ₃, hδ₃, hball₃⟩ := exists_ball_jetParam_abs_le hx1
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ 1)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ zero_lt_one)
  have hball : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      a₁.fst / 2 ≤ jetParam a₁ t ∧ (b₁ - a₁).fst / 2 ≤ jetParam (b₁ - a₁) t ∧
      |jetParam x t| ≤ r₀ ∧ |jetParam a₂ t| ≤ |a₂.fst| + |a₂.snd| := fun t ht ↦ by
    have ht1 : |t| ≤ 1 := by
      have h := Metric.mem_ball.mp
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ht)
      rw [Real.dist_eq, sub_zero] at h; exact h.le
    exact ⟨hball₁ t (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) ht),
      hball₂ t (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) ht),
      hball₃ t (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht),
      jetParam_abs_le a₂ ht1⟩
  let Φ : ℝ → ℝ → ℝ := fun t u ↦ u ^ (jetParam a₁ t - 1) *
    (1 - u) ^ (jetParam (b₁ - a₁) t - 1) * (1 - u * jetParam x t) ^ (-jetParam a₂ t)
  let DΦ : ℝ → ℝ → ℝ := fun t u ↦ (u ^ (jetParam a₁ t - 1) * (Real.log u * a₁.snd)) *
      (1 - u) ^ (jetParam (b₁ - a₁) t - 1) * (1 - u * jetParam x t) ^ (-jetParam a₂ t) +
    u ^ (jetParam a₁ t - 1) *
      ((1 - u) ^ (jetParam (b₁ - a₁) t - 1) * (Real.log (1 - u) * (b₁ - a₁).snd)) *
      (1 - u * jetParam x t) ^ (-jetParam a₂ t) +
    u ^ (jetParam a₁ t - 1) * (1 - u) ^ (jetParam (b₁ - a₁) t - 1) *
      (((1 - u * jetParam x t) ^ (-jetParam a₂ t - 1) * (-jetParam a₂ t * (-u * x.snd))) +
        ((1 - u * jetParam x t) ^ (-jetParam a₂ t) * (Real.log (1 - u * jetParam x t) * (-a₂.snd))))
  have hΦ_deriv_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun s ↦ Φ s u) (DΦ t u) t := fun u hu t ht ↦ by
    obtain ⟨_, _, hx_t, _⟩ := hball t ht
    have h1ux : 0 < 1 - u * jetParam x t := by
      have := (one_sub_mul_bounds hu.1 hu.2.le hr₀_lt1.le hx_t).1; linarith
    have hd1 := ((hasDerivAt_jetParam a₁ t).sub_const 1).const_rpow hu.1
    have hd2 := ((hasDerivAt_jetParam (b₁ - a₁) t).sub_const 1).const_rpow (sub_pos.mpr hu.2)
    have hbase : HasDerivAt (fun s ↦ 1 - u * jetParam x s) (-u * x.snd) t :=
      (((hasDerivAt_jetParam x t).const_mul u).const_sub 1).congr_deriv (by ring)
    exact ((hd1.mul hd2).mul (hbase.rpow (hasDerivAt_jetParam a₂ t).neg h1ux)).congr_deriv
      (by dsimp only [DΦ, Pi.mul_apply, Pi.neg_apply]; ring)
  let A₂ : ℝ := |a₂.fst| + |a₂.snd|; let C_ux : ℝ := 2 ^ (A₂ + 1) * (1 - r₀) ^ (-A₂ - 1)
  let C_dom : ℝ := C_ux * ((4 / a₁.fst) * |a₁.snd| + (4 / (b₁ - a₁).fst) * |(b₁ - a₁).snd| +
    A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd| + 1)
  have hC_dom_pos : 0 < C_dom := by dsimp only [C_dom, C_ux, A₂]; positivity
  let bound : ℝ → ℝ := fun u ↦ C_dom * (u ^ (a₁.fst / 4 - 1) * (1 - u) ^ ((b₁ - a₁).fst / 4 - 1))
  have hΦ_dom : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ t ∈ Metric.ball (0 : ℝ) δ,
      ‖DΦ t u‖ ≤ bound u := by
    rw [ae_restrict_iff' measurableSet_Ioo]; refine Filter.Eventually.of_forall fun u hu t ht ↦ ?_
    obtain ⟨ha_t, hba_t, hx_t, ha2_t⟩ := hball t ht
    have hu0 : 0 < u := hu.1; have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    obtain ⟨h1ux_ge, h1ux_le⟩ := one_sub_mul_bounds hu0 hu.2.le hr₀_lt1.le hx_t
    have h1ux_pos : 0 < 1 - u * jetParam x t := by linarith
    have hlog_u : |Real.log u| ≤ (4 / a₁.fst) * u ^ (-(a₁.fst / 4)) := by
      convert abs_log_le_rpow_div hu0 hu.2 (show 0 < a₁.fst / 4 by positivity) using 2
      field_simp [ha₁.ne']
    have hlog_1u : |Real.log (1 - u)| ≤
        (4 / (b₁ - a₁).fst) * (1 - u) ^ (-((b₁ - a₁).fst / 4)) := by
      convert abs_log_le_rpow_div h1u (by linarith)
        (show 0 < (b₁ - a₁).fst / 4 by positivity) using 2
      field_simp [hba₁.ne']
    have hlog_1ux : |Real.log (1 - u * jetParam x t)| ≤ |Real.log (1 - r₀)| + 1 := by
      rcases le_total (1 - u * jetParam x t) 1 with hle1 | hge1
      · rw [abs_of_nonpos (Real.log_nonpos h1ux_pos.le hle1),
          abs_of_neg (Real.log_neg (by linarith) (by linarith [hr₀_pos]))]
        linarith [Real.log_le_log (by linarith : 0 < 1 - r₀) h1ux_ge]
      · rw [abs_of_nonneg (Real.log_nonneg hge1)]
        have h1 : Real.log (1 - u * jetParam x t) ≤ 1 := by
          simpa using Real.log_le_log h1ux_pos
            (by linarith [h1ux_le, Real.add_one_le_exp (1 : ℝ)] : 1 - u * jetParam x t ≤ Real.exp 1)
        linarith [abs_nonneg (Real.log (1 - r₀))]
    have hCux_eq : 2 ^ (A₂ + 1) * (1 - r₀) ^ (-(A₂ + 1)) = C_ux := by
      dsimp only [C_ux]; rw [show -(A₂ + 1) = -A₂ - 1 by ring]
    have hux0 : (1 - u * jetParam x t) ^ (-jetParam a₂ t) ≤ C_ux :=
      (rpow_one_sub_mul_le (r := r₀) (B := A₂ + 1) hu0 hu.2.le hr₀_pos.le hr₀_lt1 hx_t (by
        rw [abs_neg]; dsimp only [A₂]; linarith [abs_nonneg a₂.fst, abs_nonneg a₂.snd])).trans_eq
        hCux_eq
    have hux1 : (1 - u * jetParam x t) ^ (-jetParam a₂ t - 1) ≤ C_ux :=
      (rpow_one_sub_mul_le (r := r₀) (B := A₂ + 1) hu0 hu.2.le hr₀_pos.le hr₀_lt1 hx_t (by
        have := abs_sub (-jetParam a₂ t) 1; rw [abs_neg, abs_one] at this
        dsimp only [A₂]; linarith [abs_nonneg a₂.fst, abs_nonneg a₂.snd])).trans_eq hCux_eq
    let B0 := u ^ (a₁.fst / 4 - 1) * (1 - u) ^ ((b₁ - a₁).fst / 4 - 1)
    have hB0_le : ∀ {α β : ℝ}, a₁.fst / 4 - 1 ≤ α → (b₁ - a₁).fst / 4 - 1 ≤ β →
        u ^ α * (1 - u) ^ β ≤ B0 := fun hα hβ ↦
      mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hu0 hu.2.le hα)
        (Real.rpow_le_rpow_of_exponent_ge h1u (by linarith) hβ) (by positivity) (by positivity)
    have hu_prod1 : u ^ (a₁.fst / 2 - 1) * u ^ (-(a₁.fst / 4)) *
        (1 - u) ^ ((b₁ - a₁).fst / 2 - 1) ≤ B0 := by
      rw [← Real.rpow_add hu0]; exact hB0_le (by linarith) (by linarith)
    have hu_prod2 : u ^ (a₁.fst / 2 - 1) *
        ((1 - u) ^ ((b₁ - a₁).fst / 2 - 1) * (1 - u) ^ (-((b₁ - a₁).fst / 4))) ≤ B0 := by
      rw [← Real.rpow_add h1u]; exact hB0_le (by linarith) (by linarith)
    have hu_prod3 : u ^ (a₁.fst / 2 - 1) * (1 - u) ^ ((b₁ - a₁).fst / 2 - 1) ≤ B0 :=
      hB0_le (by linarith) (by linarith)
    let U1 := u ^ (jetParam a₁ t - 1); let U2 := (1 - u) ^ (jetParam (b₁ - a₁) t - 1)
    let UX := (1 - u * jetParam x t) ^ (-jetParam a₂ t)
    let UX1 := (1 - u * jetParam x t) ^ (-jetParam a₂ t - 1)
    let L_x := |Real.log (1 - u * jetParam x t)|
    have hCux_nn : 0 ≤ C_ux := by dsimp only [C_ux]; positivity
    have htri : |DΦ t u| ≤ (U1 * |Real.log u| * U2 * UX) * |a₁.snd| +
        (U1 * (U2 * |Real.log (1 - u)|) * UX) * |(b₁ - a₁).snd| +
        U1 * U2 * (UX1 * (|jetParam a₂ t| * (u * |x.snd|)) + UX * (L_x * |a₂.snd|)) := by
      dsimp only [DΦ, U1, U2, UX, UX1, L_x]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _),
          abs_of_nonneg (Real.rpow_nonneg h1u.le _), abs_of_nonneg (Real.rpow_nonneg h1ux_pos.le _)]
        exact le_of_eq (by ring)
      · simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _),
          abs_of_nonneg (Real.rpow_nonneg h1u.le _), abs_of_nonneg (Real.rpow_nonneg h1ux_pos.le _)]
        exact le_of_eq (by ring)
      · have h_u1 : |U1| = U1 := abs_of_nonneg (Real.rpow_nonneg hu0.le _)
        have h_u2 : |U2| = U2 := abs_of_nonneg (Real.rpow_nonneg h1u.le _)
        rw [abs_mul, abs_mul, h_u1, h_u2]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
        · simp [abs_mul, abs_of_pos hu0, abs_of_nonneg (Real.rpow_nonneg h1ux_pos.le _)]
        · simp [abs_mul, abs_of_nonneg (Real.rpow_nonneg h1ux_pos.le _)]
    have hu_pow : u ^ (jetParam a₁ t - 1) ≤ u ^ (a₁.fst / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu.2.le (by linarith)
    have h1u_pow : (1 - u) ^ (jetParam (b₁ - a₁) t - 1) ≤ (1 - u) ^ ((b₁ - a₁).fst / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge h1u (by linarith) (by linarith)
    have hb1 : U1 * |Real.log u| * U2 * UX ≤ C_ux * ((4 / a₁.fst) * B0) := by
      calc U1 * |Real.log u| * U2 * UX
          ≤ u ^ (a₁.fst / 2 - 1) * ((4 / a₁.fst) * u ^ (-(a₁.fst / 4))) *
            (1 - u) ^ ((b₁ - a₁).fst / 2 - 1) * C_ux := by dsimp only [U1, U2, UX]; gcongr
        _ = C_ux * ((4 / a₁.fst) *
            (u ^ (a₁.fst / 2 - 1) * u ^ (-(a₁.fst / 4)) * (1 - u) ^ ((b₁ - a₁).fst / 2 - 1))) := by
              ring
        _ ≤ C_ux * ((4 / a₁.fst) * B0) := by gcongr
    have hb2 : U1 * (U2 * |Real.log (1 - u)|) * UX ≤ C_ux * ((4 / (b₁ - a₁).fst) * B0) := by
      calc U1 * (U2 * |Real.log (1 - u)|) * UX
          ≤ u ^ (a₁.fst / 2 - 1) * ((1 - u) ^ ((b₁ - a₁).fst / 2 - 1) *
            ((4 / (b₁ - a₁).fst) * (1 - u) ^ (-((b₁ - a₁).fst / 4)))) * C_ux := by
              dsimp only [U1, U2, UX]; gcongr
        _ = C_ux * ((4 / (b₁ - a₁).fst) *
            (u ^ (a₁.fst / 2 - 1) * ((1 - u) ^ ((b₁ - a₁).fst / 2 - 1) *
              (1 - u) ^ (-((b₁ - a₁).fst / 4))))) := by ring
        _ ≤ C_ux * ((4 / (b₁ - a₁).fst) * B0) := by gcongr
    have hb3 : U1 * U2 * (UX1 * (|jetParam a₂ t| * (u * |x.snd|)) + UX * (L_x * |a₂.snd|)) ≤
        C_ux * ((A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd|) * B0) := by
      calc U1 * U2 * (UX1 * (|jetParam a₂ t| * (u * |x.snd|)) + UX * (L_x * |a₂.snd|))
          ≤ (u ^ (a₁.fst / 2 - 1) * (1 - u) ^ ((b₁ - a₁).fst / 2 - 1)) *
            (C_ux * (A₂ * (1 * |x.snd|)) + C_ux * ((|Real.log (1 - r₀)| + 1) * |a₂.snd|)) := by
              dsimp only [U1, U2, UX1, UX, L_x]; gcongr; exact hu.2.le
        _ = C_ux * ((A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd|) *
            (u ^ (a₁.fst / 2 - 1) * (1 - u) ^ ((b₁ - a₁).fst / 2 - 1))) := by ring
        _ ≤ C_ux * ((A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd|) * B0) := by gcongr
    rw [Real.norm_eq_abs]
    calc |DΦ t u|
        ≤ U1 * |Real.log u| * U2 * UX * |a₁.snd| +
          U1 * (U2 * |Real.log (1 - u)|) * UX * |b₁.snd - a₁.snd| +
          U1 * U2 * (UX1 * (|jetParam a₂ t| * (u * |x.snd|)) + UX * (L_x * |a₂.snd|)) := htri
      _ ≤ C_ux * ((4 / a₁.fst) * B0) * |a₁.snd| +
          C_ux * ((4 / (b₁ - a₁).fst) * B0) * |b₁.snd - a₁.snd| +
          C_ux * ((A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd|) * B0) := by gcongr
      _ = C_ux * (4 / a₁.fst * |a₁.snd| + 4 / (b₁ - a₁).fst * |b₁.snd - a₁.snd| +
          A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd| + 0) * B0 := by ring
      _ ≤ bound u := by dsimp only [bound, C_dom]; simp only [dual_snd_sub]; gcongr; norm_num
  have h1ux0 : ∀ {u}, u ∈ Set.Ioo (0 : ℝ) 1 → 0 < 1 - u * x.fst := fun hu ↦ by
    have := (one_sub_mul_bounds hu.1 hu.2.le hx1.le (le_refl |x.fst|)).1; linarith
  have hΦ_int0 : Integrable (Φ 0) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha₁, hba₁⟩).const_mul
      (2 ^ |a₂.fst| * (1 - |x.fst|) ^ (-|a₂.fst|))).mono'
      (by fun_prop : Measurable (Φ 0)).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]; refine Filter.Eventually.of_forall fun u hu ↦ ?_
    have hux_b := rpow_one_sub_mul_le (r := |x.fst|) hu.1 hu.2.le (abs_nonneg x.fst) hx1
      le_rfl (by rw [abs_neg] : |-a₂.fst| ≤ |a₂.fst|)
    dsimp only [Φ, jetParam]; simp only [zero_mul, add_zero]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _),
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _),
      abs_of_nonneg (Real.rpow_nonneg (h1ux0 hu).le _)]
    exact (mul_le_mul_of_nonneg_left hux_b (mul_nonneg (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_nonneg (sub_pos.mpr hu.2).le _))).trans_eq (by ring)
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball (0 : ℝ) δ)
    (F := Φ) (F' := DΦ) (bound := bound) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Measurable (Φ t)).aestronglyMeasurable)
    hΦ_int0 (by fun_prop : Measurable (DΦ 0)).aestronglyMeasurable hΦ_dom
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, by positivity⟩).const_mul
      C_dom)
    (by rw [ae_restrict_iff' measurableSet_Ioo]; exact Filter.Eventually.of_forall hΦ_deriv_u)
  refine ⟨δ, hδ_pos, fun t ht ↦ ⟨(hball t ht).1, (hball t ht).2.1, (hball t ht).2.2.1⟩,
    hd_int.2.congr_deriv (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_)⟩
  have h1ux := h1ux0 hu
  have hpow1 : (1 - u * x.fst) ^ (-a₂.fst - 1) * (1 - u * x.fst) = (1 - u * x.fst) ^ (-a₂.fst) := by
    rw [← Real.rpow_add_one h1ux.ne']; congr 1; ring
  dsimp only [DΦ, jetParam]
  simp only [zero_mul, add_zero, dual_snd_mul, dual_fst_mul, rpowDual_fst, rpowDual_snd,
    dualPowDual_fst, dualPowDual_snd, dual_fst_sub, dual_snd_sub, fst_one, snd_one, sub_zero,
    fst_inl, snd_inl, fst_neg, snd_neg]
  field_simp [h1ux.ne']
  linear_combination u ^ (a₁.fst - 1) * (1 - u) ^ (b₁.fst - a₁.fst - 1) *
    (u * a₂.fst * x.snd) * hpow1

/-- Euler integral representation of the dual Gauss hypergeometric function (TeX L671):
for `\Re(\widehat{a}_1) > 0`, `\Re(\widehat{b}_1 - \widehat{a}_1) > 0`, and `|\widehat{x}| < 1`,
`{}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x}) =
 \frac{\Gamma_d(\widehat{b}_1)}{\Gamma_d(\widehat{a}_1)\Gamma_d(\widehat{b}_1 - \widehat{a}_1)}
 \int_0^1 u^{\widehat{a}_1 - 1} (1 - u)^{\widehat{b}_1 - \widehat{a}_1 - 1}
   (1 - u\widehat{x})^{-\widehat{a}_2} du`. -/
theorem dualGauss_eq_integral_Ioo (a₁ a₂ b₁ : DualNumber ℝ)
    (ha₁ : 0 < a₁.fst) (hba₁ : 0 < (b₁ - a₁).fst) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    dualGauss a₁ a₂ b₁ x =
      dualDiv (dualGamma b₁) (dualGamma a₁ * dualGamma (b₁ - a₁)) *
        (inl (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - 1) *
            dualPowDual (1 - inl u * x) (-a₂)).fst) +
         inr (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - 1) *
            dualPowDual (1 - inl u * x) (-a₂)).snd)) := by
  have hb1_pos : 0 < b₁.fst := by simp at hba₁; linarith
  have hpos_ne : ∀ {r : ℝ}, 0 < r → ∀ j : ℕ, r ≠ -(j : ℝ) := fun hr j _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have ha₁_ne := hpos_ne ha₁; have hb₁_ne := hpos_ne hb1_pos; have hba₁_ne := hpos_ne hba₁
  have hx1 : |x.fst| < 1 := by simpa [dualAbs_def] using hx
  let r₀ : ℝ := (|x.fst| + 1) / 2; have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  obtain ⟨δ, hδ_pos, hball, hd_int⟩ := hasDerivAt_eulerIntegral a₁ a₂ b₁ ha₁ hba₁ hx
  obtain ⟨hGprod_eq, hGprod_d⟩ := dualJet_dualGamma_prod ha₁_ne hba₁_ne
  have hGb := hasDerivAt_gamma_jetParam hb₁_ne
  have hden0 : Real.Gamma (jetParam a₁ 0) * Real.Gamma (jetParam (b₁ - a₁) 0) ≠ 0 :=
    mul_ne_zero (Real.Gamma_ne_zero (by simpa [jetParam] using ha₁_ne))
      (Real.Gamma_ne_zero (by simpa [jetParam] using hba₁_ne))
  let gGamma : ℝ → ℝ := fun t ↦
    Real.Gamma (jetParam b₁ t) / (Real.Gamma (jetParam a₁ t) * Real.Gamma (jetParam (b₁ - a₁) t))
  let gInt : ℝ → ℝ := fun t ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
    u ^ (jetParam a₁ t - 1) * (1 - u) ^ (jetParam (b₁ - a₁) t - 1) *
      (1 - u * jetParam x t) ^ (-jetParam a₂ t)
  have hInt_jet :
      inl (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - 1) *
            dualPowDual (1 - inl u * x) (-a₂)).fst) +
        inr (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - 1) *
            dualPowDual (1 - inl u * x) (-a₂)).snd) = dualJet gInt := by
    apply TrivSqZeroExt.ext
    · simp only [dualJet, gInt, fst_add, fst_inl, fst_inr, add_zero]
      exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
        simp [jetParam, rpowDual_fst, dualPowDual_fst]
    · simp only [dualJet, gInt, snd_add, snd_inl, snd_inr, zero_add]; exact hd_int.deriv.symm
  rw [dualGauss_eq_dualJet a₁ a₂ b₁ hb₁_ne hx, dualJet_dualGamma hb₁_ne, hGprod_eq,
    dualJet_div hGb.differentiableAt hGprod_d hden0, hInt_jet]
  dsimp only [gInt]
  rw [dualJet_mul (f := fun t ↦ Real.Gamma (jetParam b₁ t) /
        (Real.Gamma (jetParam a₁ t) * Real.Gamma (jetParam (b₁ - a₁) t)))
      (hGb.differentiableAt.div hGprod_d hden0) hd_int.differentiableAt]
  refine dualJet_congr_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with t ht
  obtain ⟨ha_t, hba_t, hx_t⟩ := hball t ht
  have hab_lt : jetParam a₁ t < jetParam b₁ t := by
    dsimp only [jetParam] at ha_t hba_t ⊢; simp only [dual_fst_sub, dual_snd_sub] at hba₁ hba_t
    linarith [show t * (b₁.snd - a₁.snd) = t * b₁.snd - t * a₁.snd by ring]
  have hsub_jp : jetParam b₁ t - jetParam a₁ t = jetParam (b₁ - a₁) t := by simp [jetParam]; ring
  rw [Real.ordinaryHypergeometric_eq_euler_integral (jetParam a₂ t) (by linarith) hab_lt
    (hx_t.trans_lt hr₀_lt1), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, hsub_jp]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [mul_comm (jetParam x t) u]

private lemma dualGauss_one_small_k_bound (a₁ a₂ b₁ : DualNumber ℝ)
    (K_pos N : ℕ) (hN : 1 ≤ N) {μ_b : ℝ} (hμb_pos : 0 < μ_b) (hμb_le1 : μ_b ≤ 1)
    (t : ℝ) (ht1 : |t| ≤ 1)
    (hN1 : |a₁.fst| + |a₁.snd| + 1 ≤ (N : ℝ))
    (hN2 : |a₂.fst| + |a₂.snd| + 1 ≤ (N : ℝ))
    (hN3 : |b₁.fst| + |b₁.snd| + 1 ≤ (N : ℝ))
    (hlow : ∀ j : ℕ, μ_b ≤ |jetParam b₁ t + (j : ℝ)|)
    (k : ℕ) (hk : k ≤ K_pos) :
    let f : ℕ → ℝ → ℝ := fun m s ↦
      realHypergeomCoeff ![jetParam a₁ s, jetParam a₂ s] ![jetParam b₁ s] m
    let B_P : ℝ := (K_pos ! : ℝ) * (N + K_pos : ℝ) ^ N
    let B_D : ℝ := (K_pos : ℝ) * B_P
    let C_K0 : ℝ := B_P ^ 2 / μ_b ^ K_pos
    let C_small : ℝ := ((|a₁.snd| + |a₂.snd|) * B_D * B_P) / μ_b ^ K_pos +
      (B_P ^ 2 * |b₁.snd| * B_D) / (μ_b ^ K_pos) ^ 2
    HasDerivAt (f k) (deriv (f k) t) t ∧ |f k t| ≤ C_K0 ∧ ‖deriv (f k) t‖ ≤ C_small := by
  intro f B_P B_D C_K0 C_small
  have hP3_lower : ∀ m : ℕ, μ_b ^ m ≤ |(ascPochhammer ℝ m).eval (jetParam b₁ t)| := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, abs_mul, pow_succ]
      exact mul_le_mul ih (hlow m) hμb_pos.le (abs_nonneg _)
  have hP3_low : μ_b ^ K_pos ≤ |(ascPochhammer ℝ k).eval (jetParam b₁ t)| :=
    (pow_le_pow_of_le_one hμb_pos.le hμb_le1 hk).trans (hP3_lower k)
  have hP3_pos : 0 < |(ascPochhammer ℝ k).eval (jetParam b₁ t)| :=
    (pow_pos hμb_pos K_pos).trans_le hP3_low
  have hP3_ne : (ascPochhammer ℝ k).eval (jetParam b₁ t) ≠ 0 := abs_pos.mp hP3_pos
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfac_ge1 : (1 : ℝ) ≤ (k ! : ℝ) := Nat.one_le_cast.mpr k.factorial_pos
  have hw1N : |jetParam a₁ t| + 1 ≤ (N : ℝ) :=
    (by linarith [jetParam_abs_le a₁ ht1] : |jetParam a₁ t| + 1 ≤ |a₁.fst| + |a₁.snd| + 1).trans
      hN1
  have hw2N : |jetParam a₂ t| + 1 ≤ (N : ℝ) :=
    (by linarith [jetParam_abs_le a₂ ht1] : |jetParam a₂ t| + 1 ≤ |a₂.fst| + |a₂.snd| + 1).trans
      hN2
  have hw3N : |jetParam b₁ t| + 1 ≤ (N : ℝ) :=
    (by linarith [jetParam_abs_le b₁ ht1] : |jetParam b₁ t| + 1 ≤ |b₁.fst| + |b₁.snd| + 1).trans
      hN3
  obtain ⟨hP1, hD1⟩ := ascPochhammer_and_deriv_abs_le k N hN hw1N
  obtain ⟨hP2, hD2⟩ := ascPochhammer_and_deriv_abs_le k N hN hw2N
  obtain ⟨_, hD3⟩ := ascPochhammer_and_deriv_abs_le k N hN hw3N
  have hk_le : (k : ℝ) ≤ (K_pos : ℝ) := Nat.cast_le.mpr hk
  have hfac_le : (k ! : ℝ) ≤ (K_pos ! : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hk)
  have hNk_le : (N + k : ℝ) ^ N ≤ (N + K_pos : ℝ) ^ N :=
    pow_le_pow_left₀ (by positivity) (by linarith) N
  have hP1' : |(ascPochhammer ℝ k).eval (jetParam a₁ t)| ≤ B_P :=
    hP1.trans (mul_le_mul hfac_le hNk_le (by positivity) (by positivity))
  have hP2' : |(ascPochhammer ℝ k).eval (jetParam a₂ t)| ≤ B_P :=
    hP2.trans (mul_le_mul hfac_le hNk_le (by positivity) (by positivity))
  have hD1' : |deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam a₁ t)| ≤ B_D :=
    hD1.trans (by dsimp only [B_D, B_P]; rw [← mul_assoc]; gcongr)
  have hD2' : |deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam a₂ t)| ≤ B_D :=
    hD2.trans (by dsimp only [B_D, B_P]; rw [← mul_assoc]; gcongr)
  have hD3' : |deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam b₁ t)| ≤ B_D :=
    hD3.trans (by dsimp only [B_D, B_P]; rw [← mul_assoc]; gcongr)
  have hd_c (c : DualNumber ℝ) : HasDerivAt (fun s ↦ (ascPochhammer ℝ k).eval (jetParam c s))
      (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam c t) * c.snd) t :=
    ((differentiable_eval_poly (ascPochhammer ℝ k) (jetParam c t)).hasDerivAt).comp t
      (hasDerivAt_jetParam c t)
  have hd_fk : HasDerivAt (f k)
      (((deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam a₁ t) * a₁.snd *
          (ascPochhammer ℝ k).eval (jetParam a₂ t) +
        (ascPochhammer ℝ k).eval (jetParam a₁ t) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam a₂ t) * a₂.snd)) *
        ((ascPochhammer ℝ k).eval (jetParam b₁ t) * (k ! : ℝ)) -
        ((ascPochhammer ℝ k).eval (jetParam a₁ t) * (ascPochhammer ℝ k).eval (jetParam a₂ t)) *
        (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam b₁ t) * b₁.snd * (k ! : ℝ))) /
        (((ascPochhammer ℝ k).eval (jetParam b₁ t) * (k ! : ℝ)) ^ 2)) t := by
    rw [show f k = fun s ↦ ((ascPochhammer ℝ k).eval (jetParam a₁ s) *
        (ascPochhammer ℝ k).eval (jetParam a₂ s)) /
        ((ascPochhammer ℝ k).eval (jetParam b₁ s) * (k ! : ℝ)) by
      ext s; simp [f, realHypergeomCoeff_def, Fin.prod_univ_two]]
    exact ((hd_c a₁).mul (hd_c a₂)).div ((hd_c b₁).mul_const (k ! : ℝ))
      (mul_ne_zero hP3_ne hfac_ne)
  have hden1 : μ_b ^ K_pos ≤ |(ascPochhammer ℝ k).eval (jetParam b₁ t)| * (k ! : ℝ) :=
    (mul_one (μ_b ^ K_pos)).symm.trans_le
      (mul_le_mul hP3_low hfac_ge1 zero_le_one (abs_nonneg _))
  have hden2 : (μ_b ^ K_pos) ^ 2 ≤
      |(ascPochhammer ℝ k).eval (jetParam b₁ t)| ^ 2 * (k ! : ℝ) := by
    have hsq : (μ_b ^ K_pos) ^ 2 ≤ |(ascPochhammer ℝ k).eval (jetParam b₁ t)| ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hμb_pos.le K_pos) hP3_low 2
    exact (mul_one ((μ_b ^ K_pos) ^ 2)).symm.trans_le
      (mul_le_mul hsq hfac_ge1 zero_le_one (sq_nonneg _))
  refine ⟨hd_fk.differentiableAt.hasDerivAt, ?_, ?_⟩
  · simp only [f, realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_div, abs_mul,
      Nat.abs_cast]
    refine div_le_div₀ (by positivity) ?_ (pow_pos hμb_pos K_pos) hden1
    rw [sq]; exact mul_le_mul hP1' hP2' (abs_nonneg _) (by dsimp only [B_P]; positivity)
  · have hf'_eq : deriv (f k) t =
        (a₁.snd * deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam a₁ t) *
            (ascPochhammer ℝ k).eval (jetParam a₂ t) +
          a₂.snd * (ascPochhammer ℝ k).eval (jetParam a₁ t) *
            deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam a₂ t)) /
          ((ascPochhammer ℝ k).eval (jetParam b₁ t) * (k ! : ℝ)) -
        ((ascPochhammer ℝ k).eval (jetParam a₁ t) * (ascPochhammer ℝ k).eval (jetParam a₂ t) *
          b₁.snd * deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam b₁ t)) /
          ((ascPochhammer ℝ k).eval (jetParam b₁ t) ^ 2 * (k ! : ℝ)) := by
      rw [hd_fk.deriv]; field_simp [hP3_ne, hfac_ne]
    rw [Real.norm_eq_abs, hf'_eq]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simp only [abs_div, abs_mul, Nat.abs_cast]
      refine div_le_div₀ (by positivity) ?_ (pow_pos hμb_pos K_pos) hden1
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      calc |a₁.snd| * |deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam a₁ t)| *
              |(ascPochhammer ℝ k).eval (jetParam a₂ t)| +
            |a₂.snd| * |(ascPochhammer ℝ k).eval (jetParam a₁ t)| *
              |deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam a₂ t)|
          ≤ |a₁.snd| * B_D * B_P + |a₂.snd| * B_P * B_D := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul (mul_le_mul_of_nonneg_left hD1' (abs_nonneg _)) hP2'
                  (abs_nonneg _) (by dsimp only [B_D]; positivity)
              · exact mul_le_mul (mul_le_mul_of_nonneg_left hP1' (abs_nonneg _)) hD2'
                  (abs_nonneg _) (by dsimp only [B_P]; positivity)
        _ = (|a₁.snd| + |a₂.snd|) * B_D * B_P := by ring
    · simp only [abs_div, abs_mul, abs_pow, Nat.abs_cast]
      refine div_le_div₀ (by positivity) ?_ (pow_pos (pow_pos hμb_pos K_pos) 2) hden2
      have hbd : |(ascPochhammer ℝ k).eval (jetParam a₁ t)| *
            |(ascPochhammer ℝ k).eval (jetParam a₂ t)| * |b₁.snd| *
            |deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam b₁ t)| ≤
          B_P ^ 2 * |b₁.snd| * B_D := by
        rw [sq]; gcongr
      exact hbd

/-- Dual Gauss summation theorem at unit argument `\widehat{x} = 1` (TeX L677):
for `\Re(\widehat{b}_1), \Re(\widehat{b}_1 - \widehat{a}_1), \Re(\widehat{b}_1 - \widehat{a}_2)
\notin -\mathbb{N}` and `\Re(\widehat{a}_1) + \Re(\widehat{a}_2) < \Re(\widehat{b}_1)`,
`{}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; 1) =
 \frac{\Gamma_d(\widehat{b}_1)\Gamma_d(\widehat{b}_1 - \widehat{a}_1 - \widehat{a}_2)}
      {\Gamma_d(\widehat{b}_1 - \widehat{a}_1)\Gamma_d(\widehat{b}_1 - \widehat{a}_2)}`. -/
theorem dualGauss_one (a₁ a₂ b₁ : DualNumber ℝ)
    (hb₁ : ∀ j : ℕ, b₁.fst ≠ -(j : ℝ))
    (hba₁ : ∀ j : ℕ, (b₁ - a₁).fst ≠ -(j : ℝ))
    (hba₂ : ∀ j : ℕ, (b₁ - a₂).fst ≠ -(j : ℝ))
    (hab : a₁.fst + a₂.fst < b₁.fst) :
    dualGauss a₁ a₂ b₁ 1 = dualDiv (dualGamma b₁ * dualGamma (b₁ - a₁ - a₂))
        (dualGamma (b₁ - a₁) * dualGamma (b₁ - a₂)) := by
  let ε₀ : ℝ := (b₁.fst - a₁.fst - a₂.fst) / 2
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; linarith
  let p : ℝ := 1 + ε₀ / 2
  let gap : ℝ := ε₀ / 2; have hgap : 0 < gap := by dsimp only [gap]; linarith
  obtain ⟨_, μ_b, _, δ_b, hμb_pos, hμb_le1, _, hδb_pos, _, hb_low⟩ :=
    exists_ascPochhammer_lower_bound b₁ hb₁
  obtain ⟨δ₁, hδ₁, hba₁_ev⟩ := Metric.mem_nhds_iff.mp (eventually_jetParam_add_nat_ne_zero hba₁)
  obtain ⟨δ₂, hδ₂, hba₂_ev⟩ := Metric.mem_nhds_iff.mp (eventually_jetParam_add_nat_ne_zero hba₂)
  let S_snd : ℝ := |a₁.snd| + |a₂.snd| + |b₁.snd| + 1
  have hS_pos : 0 < S_snd := by dsimp only [S_snd]; positivity
  let δ : ℝ := min (min δ_b (min δ₁ δ₂)) (min (ε₀ / S_snd) 1)
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδb_pos (lt_min hδ₁ hδ₂)) (lt_min (by positivity) zero_lt_one)
  let W₁ := |a₁.fst| + |a₁.snd|; let W₂ := |a₂.fst| + |a₂.snd|; let W₃ := |b₁.fst| + |b₁.snd|
  let K_pos : ℕ := Nat.ceil (max (W₁ + W₂ + W₃ + 2)
    ((W₁ * W₂ + W₃ + p * (W₃ + 1) + p * W₃) / gap + 2)) + 1
  have hKpos_ge1 : 1 ≤ K_pos := by dsimp only [K_pos]; omega
  let N : ℕ := Nat.ceil (max (W₁ + 1) (max (W₂ + 1) (W₃ + 1))) + 1
  have hN : 1 ≤ N := by dsimp only [N]; omega
  have hN1 : W₁ + 1 ≤ (N : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith))
  have hN2 : W₂ + 1 ≤ (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans
      ((Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith))
  have hN3 : W₃ + 1 ≤ (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans
      ((Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith))
  have hball : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      |t| ≤ 1 ∧ (∀ j : ℕ, μ_b ≤ |jetParam b₁ t + (j : ℝ)|) ∧
      (∀ j : ℕ, jetParam (b₁ - a₁) t ≠ -(j : ℝ)) ∧
      (∀ j : ℕ, jetParam (b₁ - a₂) t ≠ -(j : ℝ)) ∧
      jetParam a₁ t + jetParam a₂ t + ε₀ ≤ jetParam b₁ t ∧
      |jetParam a₁ t| ≤ W₁ ∧ |jetParam a₂ t| ≤ W₂ ∧ |jetParam b₁ t| ≤ W₃ := fun t ht ↦ by
    have ht_abs : |t| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have ht1 : |t| ≤ 1 := ht_abs.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have ht_eps : |t| * S_snd ≤ ε₀ :=
      (mul_le_mul_of_nonneg_right (ht_abs.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        hS_pos.le).trans_eq (div_mul_cancel₀ _ hS_pos.ne')
    have hdiff : jetParam a₁ t + jetParam a₂ t + ε₀ ≤ jetParam b₁ t := by
      have ha12 : |a₁.snd + a₂.snd - b₁.snd| ≤ |a₁.snd| + |a₂.snd| + |b₁.snd| := by
        have h := abs_add_le (a₁.snd + a₂.snd) (-b₁.snd); rw [abs_neg, ← sub_eq_add_neg] at h
        linarith only [h, abs_add_le a₁.snd a₂.snd]
      have h1 : t * (a₁.snd + a₂.snd - b₁.snd) ≤ |t| * (|a₁.snd| + |a₂.snd| + |b₁.snd|) :=
        (le_abs_self _).trans
          ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ha12 (abs_nonneg _)))
      dsimp only [jetParam, ε₀, S_snd] at ht_eps ⊢
      linarith only [ht_eps, h1, abs_nonneg t,
        show t * (a₁.snd + a₂.snd - b₁.snd) = t * a₁.snd + t * a₂.snd - t * b₁.snd by ring]
    have hsub := fun {r : ℝ} (h : δ ≤ r) ↦ Metric.ball_subset_ball h ht
    have hlow_b := (hb_low t (hsub ((min_le_left _ _).trans (min_le_left _ _)))).1
    have hba1_t := hba₁_ev
      (hsub ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hba2_t := hba₂_ev
      (hsub ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    exact ⟨ht1, hlow_b, fun j h0 ↦ hba1_t j (by linarith), fun j h0 ↦ hba2_t j (by linarith),
      hdiff, jetParam_abs_le a₁ ht1, jetParam_abs_le a₂ ht1, jetParam_abs_le b₁ ht1⟩
  have hKpos_pos : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ j ≥ K_pos,
      1 ≤ jetParam a₁ t + (j : ℝ) ∧ 1 ≤ jetParam a₂ t + (j : ℝ) ∧
      1 ≤ jetParam b₁ t + (j : ℝ) ∧
      (j + 1 : ℝ) ≤ ((K_pos : ℝ) + 1) * (jetParam a₁ t + (j : ℝ)) ∧
      (j + 1 : ℝ) ≤ ((K_pos : ℝ) + 1) * (jetParam a₂ t + (j : ℝ)) ∧
      (j + 1 : ℝ) ≤ ((K_pos : ℝ) + 1) * (jetParam b₁ t + (j : ℝ)) := by
    intro t ht j hj
    obtain ⟨_, _, _, _, _, hw1, hw2, hw3⟩ := hball t ht
    have hM1 : W₁ + W₂ + W₃ + 2 ≤ (K_pos : ℝ) :=
      ((le_max_left _ _).trans (Nat.le_ceil _)).trans (by dsimp only [K_pos]; push_cast; linarith)
    have hj_ge : (K_pos : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    have hW1 : 0 ≤ W₁ := by dsimp only [W₁]; positivity
    have hW2 : 0 ≤ W₂ := by dsimp only [W₂]; positivity
    have hW3 : 0 ≤ W₃ := by dsimp only [W₃]; positivity
    have ha1_ge : 1 + ((j : ℝ) - (K_pos : ℝ)) ≤ jetParam a₁ t + (j : ℝ) := by
      linarith [neg_abs_le (jetParam a₁ t), hw1]
    have ha2_ge : 1 + ((j : ℝ) - (K_pos : ℝ)) ≤ jetParam a₂ t + (j : ℝ) := by
      linarith [neg_abs_le (jetParam a₂ t), hw2]
    have hb1_ge : 1 + ((j : ℝ) - (K_pos : ℝ)) ≤ jetParam b₁ t + (j : ℝ) := by
      linarith [neg_abs_le (jetParam b₁ t), hw3]
    have hmul_ge : (j : ℝ) + 1 ≤ ((K_pos : ℝ) + 1) * (1 + ((j : ℝ) - (K_pos : ℝ))) := by
      have hprod_nn : 0 ≤ (K_pos : ℝ) * ((j : ℝ) - (K_pos : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith [show ((K_pos : ℝ) + 1) * (1 + ((j : ℝ) - (K_pos : ℝ))) =
        ((j : ℝ) + 1) + (K_pos : ℝ) * ((j : ℝ) - (K_pos : ℝ)) by ring]
    refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
    · exact hmul_ge.trans (mul_le_mul_of_nonneg_left ha1_ge (by positivity))
    · exact hmul_ge.trans (mul_le_mul_of_nonneg_left ha2_ge (by positivity))
    · exact hmul_ge.trans (mul_le_mul_of_nonneg_left hb1_ge (by positivity))
  let f : ℕ → ℝ → ℝ :=
    fun k t ↦ realHypergeomCoeff ![jetParam a₁ t, jetParam a₂ t] ![jetParam b₁ t] k
  let B_P : ℝ := (K_pos ! : ℝ) * (N + K_pos : ℝ) ^ N
  let B_D : ℝ := (K_pos : ℝ) * B_P
  let C_K0 : ℝ := B_P ^ 2 / μ_b ^ K_pos
  let C_small : ℝ := ((|a₁.snd| + |a₂.snd|) * B_D * B_P) / μ_b ^ K_pos +
    (B_P ^ 2 * |b₁.snd| * B_D) / (μ_b ^ K_pos) ^ 2
  have hf_le_Kpos : ∀ k ≤ K_pos, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (f k) (deriv (f k) t) t ∧ |f k t| ≤ C_K0 ∧ ‖deriv (f k) t‖ ≤ C_small :=
    fun k hk t ht ↦ dualGauss_one_small_k_bound a₁ a₂ b₁ K_pos N hN hμb_pos hμb_le1 t
      (hball t ht).1 hN1 hN2 hN3 (hball t ht).2.1 k hk
  let g : ℕ → ℝ → ℝ := fun k t ↦ ∏ j ∈ Finset.Ico K_pos k,
    ((jetParam a₁ t + (j : ℝ)) * (jetParam a₂ t + (j : ℝ))) /
      ((jetParam b₁ t + (j : ℝ)) * ((j : ℝ) + 1))
  have hg_pos : ∀ k ≥ K_pos, ∀ t ∈ Metric.ball (0 : ℝ) δ, 0 < g k t := fun k hk t ht ↦ by
    dsimp only [g]
    refine Finset.prod_pos fun j hj ↦ ?_
    obtain ⟨ha1, ha2, hb1, _⟩ := hKpos_pos t ht j (Finset.mem_Ico.mp hj).1
    positivity
  have hf_eq_g : ∀ k ≥ K_pos, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      f k t = f K_pos t * g k t := fun k hk t ht ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp [g]
    | succ k hk ih =>
      have hP3_ne : (ascPochhammer ℝ k).eval (jetParam b₁ t) ≠ 0 := fun h0 ↦ by
        have hlow := (hball t ht).2.1
        have hprod : ∏ j ∈ Finset.range k, (jetParam b₁ t + (j : ℝ)) = 0 := by
          simpa [ascPochhammer_eval_eq_prod] using h0
        obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod
        have hμ := hlow j; rw [hj0, abs_zero] at hμ; linarith
      have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      obtain ⟨_, _, hb1_k, _⟩ := hKpos_pos t ht k hk
      have hf_succ : f (k + 1) t = f k t *
          (((jetParam a₁ t + (k : ℝ)) * (jetParam a₂ t + (k : ℝ))) /
            ((jetParam b₁ t + (k : ℝ)) * ((k : ℝ) + 1))) := by
        simp only [f, realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          ascPochhammer_succ_eval, Nat.factorial_succ]
        push_cast
        field_simp [hP3_ne, hfac_ne, (show (0 : ℝ) < jetParam b₁ t + (k : ℝ) by linarith).ne']
      rw [hf_succ, ih, show g (k + 1) t = g k t *
        (((jetParam a₁ t + (k : ℝ)) * (jetParam a₂ t + (k : ℝ))) /
          ((jetParam b₁ t + (k : ℝ)) * ((k : ℝ) + 1))) from Finset.prod_Ico_succ_top hk _]
      ring
  have hg_le : ∀ k ≥ K_pos, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      g k t ≤ (K_pos : ℝ) ^ p * (k : ℝ) ^ (-p) := fun k hk t ht ↦ by
    obtain ⟨_, _, _, _, hdiff, hw1, hw2, hw3⟩ := hball t ht
    have hK_ge : W₁ * W₂ + W₃ + p * (W₃ + 1) + p * W₃ ≤ gap * (K_pos : ℝ) := by
      have h1 : (W₁ * W₂ + W₃ + p * (W₃ + 1) + p * W₃) / gap + 2 ≤ (K_pos : ℝ) :=
        ((le_max_right _ _).trans (Nat.le_ceil _)).trans
          (by dsimp only [K_pos]; push_cast; linarith)
      rw [mul_comm gap]; exact (div_le_iff₀ hgap).mp (by linarith)
    have hmono : ∀ m ≥ K_pos, g m t * (m : ℝ) ^ p ≤ g K_pos t * (K_pos : ℝ) ^ p := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        refine le_trans ?_ ih
        have hm1 : 1 ≤ m := hKpos_ge1.trans hm
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        obtain ⟨ha1_p, ha2_p, hb1_p, _⟩ := hKpos_pos t ht m hm
        have hrpow := gauss_ratio_rpow_le (gap := gap) (by linarith : 0 < p) hm1 hw1 hw2 hw3
          (by linarith) (by linarith) (by linarith) (by dsimp only [p, gap]; linarith)
          (hK_ge.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hgap.le))
        have hg_succ : g (m + 1) t = g m t *
            (((jetParam a₁ t + m) * (jetParam a₂ t + m)) / ((jetParam b₁ t + m) * (m + 1))) :=
          Finset.prod_Ico_succ_top hm _
        calc g (m + 1) t * ((m + 1 : ℕ) : ℝ) ^ p
            = (g m t *
                ((((jetParam a₁ t + m) * (jetParam a₂ t + m)) / ((jetParam b₁ t + m) * (m + 1))) *
                  (((m + 1 : ℕ) : ℝ) ^ p / (m : ℝ) ^ p))) * (m : ℝ) ^ p := by
              rw [hg_succ]; field_simp [(Real.rpow_pos_of_pos hm_pos p).ne']
          _ ≤ g m t * (m : ℝ) ^ p := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              refine mul_le_of_le_one_right (hg_pos m hm t ht).le ?_
              exact (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq
                (by field_simp [(by linarith : 0 < jetParam a₁ t + m).ne',
                  (by linarith : 0 < jetParam a₂ t + m).ne',
                  (by linarith : 0 < jetParam b₁ t + m).ne'])
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hKpos_ge1.trans hk)
    have hg_K : g K_pos t = 1 := by simp [g]
    have hm1 := (hmono k hk).trans_eq (by rw [hg_K, one_mul])
    rw [Real.rpow_neg hk_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hk_pos p)]
    exact hm1
  have hg_hasDeriv : ∀ k ≥ K_pos, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (g k) (g k t * ∑ j ∈ Finset.Ico K_pos k,
        (a₁.snd / (jetParam a₁ t + (j : ℝ)) + a₂.snd / (jetParam a₂ t + (j : ℝ)) -
          b₁.snd / (jetParam b₁ t + (j : ℝ)))) t := fun k hk t ht ↦ by
    induction k, hk using Nat.le_induction with
    | base => simpa [g] using hasDerivAt_const t (1 : ℝ)
    | succ k hk ih =>
      obtain ⟨ha1_k, ha2_k, hb1_k, _⟩ := hKpos_pos t ht k hk
      have ha1_ne : jetParam a₁ t + (k : ℝ) ≠ 0 := by linarith
      have ha2_ne : jetParam a₂ t + (k : ℝ) ≠ 0 := by linarith
      have hb1_ne : jetParam b₁ t + (k : ℝ) ≠ 0 := by linarith
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      let qk : ℝ → ℝ := fun s ↦ ((jetParam a₁ s + (k : ℝ)) * (jetParam a₂ s + (k : ℝ))) /
        ((jetParam b₁ s + (k : ℝ)) * ((k : ℝ) + 1))
      have hqk : HasDerivAt qk (qk t * (a₁.snd / (jetParam a₁ t + (k : ℝ)) +
          a₂.snd / (jetParam a₂ t + (k : ℝ)) - b₁.snd / (jetParam b₁ t + (k : ℝ)))) t := by
        have hd1 := (hasDerivAt_jetParam a₁ t).add_const (k : ℝ)
        have hd2 := (hasDerivAt_jetParam a₂ t).add_const (k : ℝ)
        have hd3 := ((hasDerivAt_jetParam b₁ t).add_const (k : ℝ)).mul_const ((k : ℝ) + 1)
        refine ((hd1.mul hd2).div hd3 (mul_ne_zero hb1_ne hk1_ne)).congr_deriv ?_
        dsimp only [qk]; simp only [Pi.mul_apply]; field_simp [ha1_ne, ha2_ne, hb1_ne, hk1_ne]
      have hg_eq : g (k + 1) = fun s ↦ g k s * qk s := by
        ext s; exact Finset.prod_Ico_succ_top hk _
      rw [hg_eq]
      refine (ih.mul hqk).congr_deriv ?_
      dsimp only
      rw [Finset.sum_Ico_succ_top hk]
      ring
  have hf_hasDeriv : ∀ k t, t ∈ Metric.ball (0 : ℝ) δ → HasDerivAt (f k) (deriv (f k) t) t := by
    intro k t ht
    by_cases hk : k ≤ K_pos
    · exact (hf_le_Kpos k hk t ht).1
    · have hk_ge : K_pos ≤ k := (Nat.not_le.mp hk).le
      have h_ev : f k =ᶠ[𝓝 t] fun s ↦ f K_pos s * g k s :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs ↦ hf_eq_g k hk_ge s hs
      have hd_prod : DifferentiableAt ℝ (fun s ↦ f K_pos s * g k s) t :=
        ((hf_le_Kpos K_pos le_rfl t ht).1.differentiableAt).mul
          (hg_hasDeriv k hk_ge t ht).differentiableAt
      exact (hd_prod.congr_of_eventuallyEq h_ev).hasDerivAt
  let C_der : ℝ := (|a₁.snd| + |a₂.snd| + |b₁.snd|) * ((K_pos : ℝ) + 1) * (1 + 4 / ε₀)
  let C_tail : ℝ := C_small * (K_pos : ℝ) ^ p + C_K0 * ((K_pos : ℝ) ^ p * C_der)
  let u : ℕ → ℝ := fun k ↦ if k < K_pos then C_small else C_tail * (k : ℝ) ^ (-(1 + ε₀ / 4))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff K_pos,
      show (fun n ↦ u (n + K_pos)) = fun n ↦ C_tail * ((n + K_pos : ℕ) : ℝ) ^ (-(1 + ε₀ / 4)) by
        ext n; simp [u]]
    exact (((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + ε₀ / 4)).comp_injective
      (add_left_injective K_pos)).mul_left C_tail).congr fun n ↦ by
      rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div]
  have hf_bound_all : ∀ k t, t ∈ Metric.ball (0 : ℝ) δ → ‖deriv (f k) t‖ ≤ u k := by
    intro k t ht
    by_cases hk : k < K_pos
    · simp only [u, hk, ↓reduceIte]
      exact (hf_le_Kpos k hk.le t ht).2.2
    · have hk_ge : K_pos ≤ k := Nat.not_lt.mp hk
      simp only [u, hk, ↓reduceIte]
      have h_ev : f k =ᶠ[𝓝 t] fun s ↦ f K_pos s * g k s :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs ↦ hf_eq_g k hk_ge s hs
      have hd_prod : HasDerivAt (fun s ↦ f K_pos s * g k s)
          (deriv (f K_pos) t * g k t + f K_pos t * deriv (g k) t) t :=
        (hf_le_Kpos K_pos le_rfl t ht).1.mul (hg_hasDeriv k hk_ge t ht).differentiableAt.hasDerivAt
      have hf'_eq : deriv (f k) t = deriv (f K_pos) t * g k t + f K_pos t * deriv (g k) t := by
        rw [h_ev.deriv_eq, hd_prod.deriv]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hKpos_ge1.trans hk_ge)
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (hKpos_ge1.trans hk_ge)
      have hsum_le : |∑ j ∈ Finset.Ico K_pos k,
          (a₁.snd / (jetParam a₁ t + (j : ℝ)) + a₂.snd / (jetParam a₂ t + (j : ℝ)) -
            b₁.snd / (jetParam b₁ t + (j : ℝ)))| ≤
          C_der * (k : ℝ) ^ (ε₀ / 4) := by
        have hterm : ∀ j ∈ Finset.Ico K_pos k,
            |a₁.snd / (jetParam a₁ t + (j : ℝ)) + a₂.snd / (jetParam a₂ t + (j : ℝ)) -
              b₁.snd / (jetParam b₁ t + (j : ℝ))| ≤
            (|a₁.snd| + |a₂.snd| + |b₁.snd|) * ((K_pos : ℝ) + 1) * ((j : ℝ) + 1)⁻¹ := fun j hj ↦ by
          obtain ⟨ha1_p, ha2_p, hb1_p, ha1_m, ha2_m, hb1_m⟩ :=
            hKpos_pos t ht j (Finset.mem_Ico.mp hj).1
          have hinv_of {w : ℝ} (hw : 0 < w) (hmul : (j : ℝ) + 1 ≤ ((K_pos : ℝ) + 1) * w) :
              w⁻¹ ≤ ((K_pos : ℝ) + 1) * ((j : ℝ) + 1)⁻¹ :=
            (inv_anti₀ (div_pos (by positivity) (by positivity))
              ((div_le_iff₀' (by positivity : (0 : ℝ) < (K_pos : ℝ) + 1)).mpr hmul)).trans_eq
              (by rw [inv_div, div_eq_mul_inv, mul_comm])
          have hinv1 := hinv_of (by linarith) ha1_m
          have hinv2 := hinv_of (by linarith) ha2_m
          have hinv3 := hinv_of (by linarith) hb1_m
          have htri : |a₁.snd / (jetParam a₁ t + (j : ℝ)) + a₂.snd / (jetParam a₂ t + (j : ℝ)) -
              b₁.snd / (jetParam b₁ t + (j : ℝ))| ≤
              |a₁.snd| * (jetParam a₁ t + (j : ℝ))⁻¹ + |a₂.snd| * (jetParam a₂ t + (j : ℝ))⁻¹ +
              |b₁.snd| * (jetParam b₁ t + (j : ℝ))⁻¹ := by
            refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
            simp only [div_eq_mul_inv, abs_mul, abs_inv,
              abs_of_pos (by linarith : 0 < jetParam a₁ t + (j : ℝ)),
              abs_of_pos (by linarith : 0 < jetParam a₂ t + (j : ℝ)),
              abs_of_pos (by linarith : 0 < jetParam b₁ t + (j : ℝ))]
          linarith only [htri, mul_le_mul_of_nonneg_left hinv1 (abs_nonneg a₁.snd),
            mul_le_mul_of_nonneg_left hinv2 (abs_nonneg a₂.snd),
            mul_le_mul_of_nonneg_left hinv3 (abs_nonneg b₁.snd)]
        have hsub_sum : ∑ j ∈ Finset.Ico K_pos k, ((j : ℝ) + 1)⁻¹ ≤
            ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ by positivity
        have hlog_k : 1 + Real.log (k : ℝ) ≤ (1 + 4 / ε₀) * (k : ℝ) ^ (ε₀ / 4) := by
          have h1 : 1 ≤ (k : ℝ) ^ (ε₀ / 4) := Real.one_le_rpow hk1 (by positivity)
          have h2 := Real.log_le_rpow_div hk_pos.le (show 0 < ε₀ / 4 by positivity)
          have h3 : (k : ℝ) ^ (ε₀ / 4) / (ε₀ / 4) = (4 / ε₀) * (k : ℝ) ^ (ε₀ / 4) := by field_simp
          linarith only [h1, h2, h3]
        have hsum_k : ∑ j ∈ Finset.Ico K_pos k, ((j : ℝ) + 1)⁻¹ ≤
            (1 + 4 / ε₀) * (k : ℝ) ^ (ε₀ / 4) :=
          hsub_sum.trans ((sum_inv_nat_le_one_add_log k (hKpos_ge1.trans hk_ge)).trans hlog_k)
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans ?_)
        dsimp only [C_der]
        exact (mul_le_mul_of_nonneg_left hsum_k (by positivity)).trans_eq (by ring)
      have hgk_le := hg_le k hk_ge t ht
      have hgk_pos := hg_pos k hk_ge t ht
      have hdgk_le : |deriv (g k) t| ≤ ((K_pos : ℝ) ^ p * C_der) * (k : ℝ) ^ (-(1 + ε₀ / 4)) := by
        rw [(hg_hasDeriv k hk_ge t ht).deriv, abs_mul, abs_of_pos hgk_pos]
        refine (mul_le_mul hgk_le hsum_le (by positivity) (by positivity)).trans_eq ?_
        rw [show (K_pos : ℝ) ^ p * (k : ℝ) ^ (-p) * (C_der * (k : ℝ) ^ (ε₀ / 4)) =
          ((K_pos : ℝ) ^ p * C_der) * ((k : ℝ) ^ (-p) * (k : ℝ) ^ (ε₀ / 4)) by ring,
          ← Real.rpow_add hk_pos]
        congr 2; dsimp only [p]; ring
      have hrpow_cmp : (k : ℝ) ^ (-p) ≤ (k : ℝ) ^ (-(1 + ε₀ / 4)) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by dsimp only [p]; linarith)
      obtain ⟨_, hfK0, hfK1⟩ := hf_le_Kpos K_pos le_rfl t ht
      rw [Real.norm_eq_abs] at hfK1 ⊢
      rw [hf'_eq]
      have hg_norm : |g k t| ≤ (K_pos : ℝ) ^ p * (k : ℝ) ^ (-(1 + ε₀ / 4)) :=
        (abs_of_pos hgk_pos).symm ▸
          hgk_le.trans (mul_le_mul_of_nonneg_left hrpow_cmp (by positivity))
      calc |deriv (f K_pos) t * g k t + f K_pos t * deriv (g k) t|
          ≤ |deriv (f K_pos) t| * |g k t| + |f K_pos t| * |deriv (g k) t| := by
            refine (abs_add_le _ _).trans_eq ?_; simp only [abs_mul]
        _ ≤ C_small * ((K_pos : ℝ) ^ p * (k : ℝ) ^ (-(1 + ε₀ / 4))) +
              C_K0 * (((K_pos : ℝ) ^ p * C_der) * (k : ℝ) ^ (-(1 + ε₀ / 4))) :=
            add_le_add
              (mul_le_mul hfK1 hg_norm (abs_nonneg _) (by dsimp only [C_small]; positivity))
              (mul_le_mul hfK0 hdgk_le (abs_nonneg _) (by dsimp only [C_K0]; positivity))
        _ = C_tail * (k : ℝ) ^ (-(1 + ε₀ / 4)) := by dsimp only [C_tail]; ring
  have hterm_jet : ∀ k : ℕ,
      dualHypergeomCoeff ![a₁, a₂] ![b₁] k * (1 : DualNumber ℝ) ^ k = dualJet (f k) := fun k ↦ by
    simpa [f, jetParam] using
      dualGaussTerm_eq_dualJet a₁ a₂ b₁ 1 k (fun m _ ↦ hb₁ m)
  have hf_sum_ball : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasSum (fun k ↦ f k t) (Real.Gamma (jetParam b₁ t) * Real.Gamma (jetParam (b₁ - a₁ - a₂) t) /
        (Real.Gamma (jetParam (b₁ - a₁) t) * Real.Gamma (jetParam (b₁ - a₂) t))) := by
    intro t ht
    obtain ⟨_, hbt_low, _, _, hdiff, _, _, _⟩ := hball t ht
    have hbt : ∀ m : ℕ, jetParam b₁ t ≠ -(m : ℝ) := fun m h0 ↦ by
      have h := hbt_low m; rw [show jetParam b₁ t + (m : ℝ) = 0 by linarith, abs_zero] at h
      linarith
    have hsum := real_hasSum_gaussHypergeom_one (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t)
      hbt (by linarith)
    have harg : ∀ u v : DualNumber ℝ, jetParam u t - jetParam v t = jetParam (u - v) t :=
      fun u v ↦ by simp [jetParam]; ring
    rw [harg, harg, harg] at hsum
    exact hsum
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) δ) (y₀ := 0) hu_sum
    Metric.isOpen_ball (convex_ball (0 : ℝ) δ).isPreconnected
    hf_hasDeriv hf_bound_all (Metric.mem_ball_self hδ_pos)
    (hf_sum_ball 0 (Metric.mem_ball_self hδ_pos)).summable (Metric.mem_ball_self hδ_pos)
  let G_rhs : ℝ → ℝ := fun t ↦ Real.Gamma (jetParam b₁ t) * Real.Gamma (jetParam (b₁ - a₁ - a₂) t) /
    (Real.Gamma (jetParam (b₁ - a₁) t) * Real.Gamma (jetParam (b₁ - a₂) t))
  have hfun_nhds : (fun t ↦ ∑' k, f k t) =ᶠ[𝓝 0] G_rhs :=
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)))
      fun t ht ↦ (hf_sum_ball t ht).tsum_eq
  have hjet_lhs : dualGauss a₁ a₂ b₁ 1 = dualJet G_rhs := by
    rw [← dualJet_congr_eventuallyEq hfun_nhds]; apply TrivSqZeroExt.ext
    · rw [dualGauss_fst]; dsimp only [dualJet]; simp only [fst_add, fst_inl, fst_inr, add_zero]
      exact tsum_congr fun k ↦ by
        simpa only [dualJet, fst_add, fst_inl, fst_inr, add_zero] using congrArg fst (hterm_jet k)
    · rw [dualGauss_snd]; dsimp only [dualJet]
      simp only [snd_add, snd_inl, snd_inr, zero_add, hd_tsum.deriv]
      exact tsum_congr fun k ↦ by
        simpa only [dualJet, snd_add, snd_inl, snd_inr, zero_add] using congrArg snd (hterm_jet k)
  have hbab : ∀ j : ℕ, (b₁ - a₁ - a₂).fst ≠ -(j : ℝ) := fun j h ↦ by
    rw [fst_sub, fst_sub] at h; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hnum := dualJet_dualGamma_prod (a := b₁) (b := b₁ - a₁ - a₂) hb₁ hbab
  have hden := dualJet_dualGamma_prod (a := b₁ - a₁) (b := b₁ - a₂) hba₁ hba₂
  rw [hjet_lhs, hnum.1, hden.1]
  exact (dualJet_div hnum.2 hden.2 (by
    simp only [jetParam, zero_mul, add_zero, ← dualGamma_fst]
    exact mul_ne_zero (dualGamma_fst_ne_zero hba₁) (dualGamma_fst_ne_zero hba₂))).symm

/-- Beta-integral evaluation of `{}_2F_1` at unit argument `\widehat{x} = 1` (TeX L675):
for `\Re(\widehat{a}_1) > 0`, `\Re(\widehat{b}_1), \Re(\widehat{b}_1 - \widehat{a}_1)
\notin -\mathbb{N}`, and `\Re(\widehat{a}_1) + \Re(\widehat{a}_2) < \Re(\widehat{b}_1)`,
`{}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; 1) =
 \frac{\Gamma_d(\widehat{b}_1)}{\Gamma_d(\widehat{a}_1)\Gamma_d(\widehat{b}_1 - \widehat{a}_1)}
 \int_0^1 u^{\widehat{a}_1 - 1} (1 - u)^{\widehat{b}_1 - \widehat{a}_1 - \widehat{a}_2 - 1} du`. -/
theorem dualGauss_one_eq_integral (a₁ a₂ b₁ : DualNumber ℝ)
    (ha₁ : 0 < a₁.fst)
    (hb₁ : ∀ j : ℕ, b₁.fst ≠ -(j : ℝ))
    (hba₁ : ∀ j : ℕ, (b₁ - a₁).fst ≠ -(j : ℝ))
    (hab : a₁.fst + a₂.fst < b₁.fst) :
    dualGauss a₁ a₂ b₁ 1 = dualDiv (dualGamma b₁) (dualGamma a₁ * dualGamma (b₁ - a₁)) *
        (inl (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - a₂ - 1)).fst) +
         inr (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - a₂ - 1)).snd)) := by
  have hbab : 0 < (b₁ - a₁ - a₂).fst := by simp; linarith
  have hba₂ : ∀ j : ℕ, (b₁ - a₂).fst ≠ -(j : ℝ) := fun j h ↦ by
    rw [fst_sub] at h; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hGa1 : (dualGamma a₁).fst ≠ 0 :=
    dualGamma_fst_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [← dualBeta_eq_integral ha₁ hbab, dualGauss_one a₁ a₂ b₁ hb₁ hba₁ hba₂ hab, dualBeta_def,
    dualDiv_def, dualDiv_def, dualDiv_def, show a₁ + (b₁ - a₁ - a₂) = b₁ - a₂ by ring]
  calc dualGamma b₁ * dualGamma (b₁ - a₁ - a₂) * (dualGamma (b₁ - a₁) * dualGamma (b₁ - a₂))⁻¹
      = dualGamma b₁ * ((dualGamma a₁)⁻¹ * dualGamma a₁) * dualGamma (b₁ - a₁ - a₂) *
          ((dualGamma (b₁ - a₁))⁻¹ * (dualGamma (b₁ - a₂))⁻¹) := by
          rw [inv_mul_of_fst_ne_zero hGa1, mul_one, dual_mul_inv]
    _ = dualGamma b₁ * (dualGamma a₁ * dualGamma (b₁ - a₁))⁻¹ *
          (dualGamma a₁ * dualGamma (b₁ - a₁ - a₂) * (dualGamma (b₁ - a₂))⁻¹) := by
          rw [dual_mul_inv]; ring

end Papers.arxiv_2507_19501
