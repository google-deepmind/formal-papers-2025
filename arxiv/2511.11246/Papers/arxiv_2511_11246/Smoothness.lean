module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin Nwe Aye and Linus Carlsson,
   "Analyzing Smoothness and Dynamics in an SEIR^{T}R^{P}D Endemic Model with Distributed Delays",
   arXiv:2511.11246, https://arxiv.org/abs/2511.11246v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11246.Model
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.PiecewiseGluing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2511_11246.IntegralRegularity
import Papers.arxiv_2511_11246.Positivity

/-!
# Smoothness Over Time for the $\mathrm{SEIR}^{\mathrm{T}}\mathrm{R}^{\mathrm{P}}\mathrm{D}$ Model

Formalization of Section 3.3 of Tin Nwe Aye and Linus Carlsson
(`arXiv:2511.11246v2`): the definition of $r$-increasing smoothness
(`Papers.arxiv_2511_11246.IsIncreasinglySmooth`), base $C^1$ and $C^2$ regularity on $(0, \infty)$
for System 1 solutions, inductive higher smoothness at step rate $r = \max(L, M)$ (and $r = L$ when
$M \le L$), Theorem `\ref{the:smoothness}`, and an explicit counterexample showing that the proof's
claim $r = L$ fails in general when $M > L$.

## Main declarations

* `Papers.arxiv_2511_11246.IsIncreasinglySmooth`,
  `Papers.arxiv_2511_11246.isIncreasinglySmooth_def`,
  `Papers.arxiv_2511_11246.isIncreasinglySmooth_iff`,
  `Papers.arxiv_2511_11246.IsIncreasinglySmooth.pos`,
  `Papers.arxiv_2511_11246.IsIncreasinglySmooth.contDiffOn`,
  `Papers.arxiv_2511_11246.IsIncreasinglySmooth.mono_rate`: definition and basic properties of
  $r$-increasingly smooth real functions.
* `Papers.arxiv_2511_11246.contDiffOn_one_S_I_Ioi_zero`: $C^1((0, \infty))$ regularity for all six
  compartments of any solution to System 1 with smooth $\beta$ and compactly supported delay
  densities.
* `Papers.arxiv_2511_11246.contDiffOn_two_compartments_Ioi_zero`:
  $C^2((0, \infty))$ regularity for $E, R^{\mathrm{T}}, R^{\mathrm{P}}, D$ under constant past
  history for $S$ and $I$.
* `Papers.arxiv_2511_11246.isIncreasinglySmooth_max_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.isIncreasinglySmooth_L_of_le`:
  inductive progressive smoothness with rate $\max(L, M)$, and with rate $L$ when $M \le L$.
* `Papers.arxiv_2511_11246.exists_increasinglySmooth_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.exists_increasinglySmooth_of_constHistory`: generalized Theorem
  `\ref{the:smoothness}` for arbitrary continuous histories and full constant-history existence
  with initial conditions.
* `Papers.arxiv_2511_11246.not_always_L_increasinglySmooth`,
  `Papers.arxiv_2511_11246.not_forall_L_increasinglySmooth`: counterexample with strictly positive
  interior parameters ($p = 1 / 2$, $\gamma = \mu = 1$, $c_S = 3$, $c_I = 1$) and $L = 2 < 7 = M$
  satisfying all hypotheses of Theorem `\ref{the:smoothness}` whose susceptible component $S$ is
  not $2$-increasingly smooth, together with the negated universal statement.

## Source correspondence

* Section 3.3 definition: `Papers.arxiv_2511_11246.IsIncreasinglySmooth`.
* Steps (i)--(viii): `Papers.arxiv_2511_11246.contDiffOn_one_S_I_Ioi_zero`,
  `Papers.arxiv_2511_11246.contDiffOn_two_compartments_Ioi_zero`.
* Step (ix) and `\label{the:smoothness}`:
  `Papers.arxiv_2511_11246.isIncreasinglySmooth_max_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.isIncreasinglySmooth_L_of_le`,
  `Papers.arxiv_2511_11246.exists_increasinglySmooth_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.exists_increasinglySmooth_of_constHistory`.

## Formalization Notes

* In the proof of Theorem `\ref{the:smoothness}` in `arXiv:2511.11246v2` (Section 3.3), the
  rate is claimed unconditionally to be $r = L$ (the upper endpoint of $\mathrm{supp}(\Psi)$).
  While $I$ has its delayed integral governed by $\Psi$, the susceptible equation $S'$ contains
  $p \gamma \int_{\mathbb{R}_+} I(t - \rho) \Phi(\rho)\,\mathrm{d}\rho$ with support upper
  bound $M$. When $M > L$, the corner of $I$ at $t = 0$ propagates into $S^{(4)}$ across
  $t = M \in (3L, \infty)$ for a continuous triangle kernel $\Phi$ on $[3, 7]$ and $L = 2$
  (even for strictly positive interior parameters $p = 1/2$, $\gamma = \mu = 1$, $c_S = 3$,
  $c_I = 1$, where $S$ itself fails to be $2$-increasingly smooth).
  Thus the inductive step holds at $r = \max(L, M)$ in general (and at $r = L$ under $M \le L$).
  Verified by `Papers.arxiv_2511_11246.not_always_L_increasinglySmooth` and
  `Papers.arxiv_2511_11246.not_forall_L_increasinglySmooth`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal Topology intervalIntegral

namespace Papers.arxiv_2511_11246

/-! ### $r$-Increasingly Smooth Functions -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is $r$-increasingly smooth if $r > 0$ and
$f \in C^{n + 1}((n r, \infty))$ for every $n \in \mathbb{N}$. -/
def IsIncreasinglySmooth (r : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < r ∧ ∀ n : ℕ, ContDiffOn ℝ (n + 1 : ℕ) f (Ioi ((n : ℝ) * r))

theorem isIncreasinglySmooth_def (r : ℝ) (f : ℝ → ℝ) :
    IsIncreasinglySmooth r f =
      (0 < r ∧ ∀ n : ℕ, ContDiffOn ℝ (n + 1 : ℕ) f (Ioi ((n : ℝ) * r))) := rfl

@[simp, grind =]
theorem isIncreasinglySmooth_iff (r : ℝ) (f : ℝ → ℝ) :
    IsIncreasinglySmooth r f ↔
      0 < r ∧ ∀ n : ℕ, ContDiffOn ℝ (n + 1 : ℕ) f (Ioi ((n : ℝ) * r)) := Iff.rfl

/-- An $r$-increasingly smooth function has strictly positive rate $r$. -/
theorem IsIncreasinglySmooth.pos {r : ℝ} {f : ℝ → ℝ} (hf : IsIncreasinglySmooth r f) :
    0 < r := hf.1

/-- An $r$-increasingly smooth function belongs to $C^{n + 1}((n r, \infty))$ for each $n$. -/
theorem IsIncreasinglySmooth.contDiffOn {r : ℝ} {f : ℝ → ℝ} (hf : IsIncreasinglySmooth r f)
    (n : ℕ) : ContDiffOn ℝ (n + 1 : ℕ) f (Ioi ((n : ℝ) * r)) := hf.2 n

/-- Increasing the rate preserves increasing smoothness: if $r \le r'$, then any
$r$-increasingly smooth function is also $r'$-increasingly smooth. -/
theorem IsIncreasinglySmooth.mono_rate {r r' : ℝ} {f : ℝ → ℝ}
    (hf : IsIncreasinglySmooth r f) (hrr' : r ≤ r') : IsIncreasinglySmooth r' f := by
  refine ⟨hf.pos.trans_le hrr', fun n ↦ ?_⟩
  exact (hf.contDiffOn n).mono (Ioi_subset_Ioi (mul_le_mul_of_nonneg_left hrr' n.cast_nonneg))

/-! ### Base Regularity on $(0, \infty)$ -/

private lemma contDiffOn_succ_of_hasDerivAt_isOpen {U : Set ℝ} {f g : ℝ → ℝ} {n : ℕ}
    (hU : IsOpen U) (hd : ∀ t ∈ U, HasDerivAt f (g t) t) (hg : ContDiffOn ℝ n g U) :
    ContDiffOn ℝ (n + 1 : ℕ) f U := by
  have hdiff : DifferentiableOn ℝ f U :=
    fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : EqOn (deriv f) g U := fun t ht ↦ (hd t ht).deriv
  have hcontDiff_deriv : ContDiffOn ℝ (n : ℕ∞ω) (deriv f) U := hg.congr hderiv_eq
  rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from by push_cast; rfl,
    contDiffOn_succ_iff_deriv_of_isOpen hU]
  exact ⟨hdiff, fun h ↦ absurd h (by simp), hcontDiff_deriv⟩

private lemma contDiffOn_one_of_hasDerivAt_isOpen {U : Set ℝ} {f g : ℝ → ℝ}
    (hU : IsOpen U) (hd : ∀ t ∈ U, HasDerivAt f (g t) t) (hg : ContinuousOn g U) :
    ContDiffOn ℝ 1 f U :=
  contDiffOn_succ_of_hasDerivAt_isOpen (n := 0) hU hd (contDiffOn_zero.mpr hg)

private lemma contDiffOn_infty_of_le_nat {U : Set ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) : ContDiffOn ℝ (n : ℕ∞ω) f U :=
  hf.contDiffOn.of_le (by simp)

/-- All six compartments of any solution to System 1 with smooth contact rate $\beta$ and
compactly supported delay densities on $[\theta, L]$ and $[\varepsilon, M]$
($\theta, \varepsilon > 0$) are $C^1$ on $(0, \infty)$. -/
theorem contDiffOn_one_S_I_Ioi_zero
    {β Φ Ψ : ℝ → ℝ} {p γ μ θ L ε M : ℝ} {S E I RT RP D : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) :
    ContDiffOn ℝ 1 S (Ioi 0) ∧ ContDiffOn ℝ 1 I (Ioi 0) ∧
      ContDiffOn ℝ 1 E (Ioi 0) ∧ ContDiffOn ℝ 1 RT (Ioi 0) ∧
      ContDiffOn ℝ 1 RP (Ioi 0) ∧ ContDiffOn ℝ 1 D (Ioi 0) := by
  have hβ_cont : Continuous β := hβ.continuous
  have hIntΨ : Continuous fun t ↦
      ∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ :=
    continuous_integral_Ioi_mul_of_Icc ((hβ_cont.mul hEqs.continuous_I).mul hEqs.continuous_S)
      hθ.le (fun _ hτ ↦ hΨ.eq_zero_of_notMem hτ) hΨ.integrable
  have hIntΦ : Continuous fun t ↦ ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ :=
    continuous_integral_Ioi_mul_of_Icc hEqs.continuous_I hε.le
      (fun _ hρ ↦ hΦ.eq_zero_of_notMem hρ) hΦ.integrable
  have hS_rhs : Continuous fun t ↦
      -β t * I t * S t + p * γ * ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ :=
    ((hβ_cont.neg.mul hEqs.continuous_I).mul hEqs.continuous_S).add (continuous_const.mul hIntΦ)
  have hI_rhs : Continuous fun t ↦
      (∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ) - γ * I t - μ * I t :=
    (hIntΨ.sub (continuous_const.mul hEqs.continuous_I)).sub
      (continuous_const.mul hEqs.continuous_I)
  have hE_rhs : Continuous fun t ↦
      β t * I t * S t - ∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ :=
    ((hβ_cont.mul hEqs.continuous_I).mul hEqs.continuous_S).sub hIntΨ
  have hRT_rhs : Continuous fun t ↦
      p * γ * I t - p * γ * ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ :=
    (continuous_const.mul hEqs.continuous_I).sub (continuous_const.mul hIntΦ)
  have hRP_rhs : Continuous fun t ↦ (1 - p) * γ * I t :=
    continuous_const.mul hEqs.continuous_I
  have hD_rhs : Continuous fun t ↦ μ * I t :=
    continuous_const.mul hEqs.continuous_I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_one_of_hasDerivAt_isOpen isOpen_Ioi
      (fun _ ht ↦ hEqs.hasDerivAt_S ht) hS_rhs.continuousOn
  · exact contDiffOn_one_of_hasDerivAt_isOpen isOpen_Ioi
      (fun _ ht ↦ hEqs.hasDerivAt_I ht) hI_rhs.continuousOn
  · exact contDiffOn_one_of_hasDerivAt_isOpen isOpen_Ioi
      (fun _ ht ↦ hEqs.hasDerivAt_E ht) hE_rhs.continuousOn
  · exact contDiffOn_one_of_hasDerivAt_isOpen isOpen_Ioi
      (fun _ ht ↦ hEqs.hasDerivAt_RT ht) hRT_rhs.continuousOn
  · exact contDiffOn_one_of_hasDerivAt_isOpen isOpen_Ioi
      (fun _ ht ↦ hEqs.hasDerivAt_RP ht) hRP_rhs.continuousOn
  · exact contDiffOn_one_of_hasDerivAt_isOpen isOpen_Ioi
      (fun _ ht ↦ hEqs.hasDerivAt_D ht) hD_rhs.continuousOn

private lemma contDiff_one_integral_Ioi_mul_of_piecewise
    {a b : ℝ} {H gNeg gPos K : ℝ → ℝ}
    (ha : 0 ≤ a) (hK : IsDelayDensityOn a b K)
    (hH : Continuous H) (hgNeg : Continuous gNeg) (hgPos : Continuous gPos)
    (hdNeg : ∀ s < 0, HasDerivAt H (gNeg s) s) (hdPos : ∀ s > 0, HasDerivAt H (gPos s) s) :
    ContDiff ℝ 1 fun t ↦ ∫ ρ in Ioi (0 : ℝ), H (t - ρ) * K ρ := by
  have heq : (fun t ↦ ∫ ρ in Ioi (0 : ℝ), H (t - ρ) * K ρ) =
      fun t ↦ ∫ ρ in a..b, H (t - ρ) * K ρ :=
    funext fun t ↦ hK.integral_Ioi_mul_eq_intervalIntegral ha H t
  rw [heq]
  let dH : ℝ → ℝ := fun s ↦ if s < 0 then gNeg s else gPos s
  have hdH_meas : Measurable dH :=
    Measurable.ite measurableSet_Iio hgNeg.measurable hgPos.measurable
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (fun ρ ↦ H (x - ρ) * K ρ)
      (volume.restrict (Ι a b)) := fun x ↦ by
    have hc : Continuous fun ρ ↦ H (x - ρ) :=
      hH.comp (continuous_const.sub continuous_id)
    exact (hc.aestronglyMeasurable.mul hK.integrable.aestronglyMeasurable).restrict
  have hF'_meas : ∀ x : ℝ, AEStronglyMeasurable (fun ρ ↦ dH (x - ρ) * K ρ)
      (volume.restrict (Ι a b)) := fun x ↦ by
    have hm : Measurable fun ρ ↦ dH (x - ρ) :=
      hdH_meas.comp (measurable_const.sub measurable_id)
    exact (hm.aestronglyMeasurable.mul hK.integrable.aestronglyMeasurable).restrict
  have hderiv : ∀ t₀ : ℝ,
      HasDerivAt (fun x ↦ ∫ ρ in a..b, H (x - ρ) * K ρ) (∫ ρ in a..b, dH (t₀ - ρ) * K ρ) t₀ ∧
      ContinuousAt (fun t ↦ ∫ ρ in a..b, dH (t - ρ) * K ρ) t₀ := by
    intro t₀
    set A : ℝ := t₀ - 1 - b
    set B : ℝ := t₀ + 1 - a
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hgNeg.continuousOn (s := Icc A B))
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hgPos.continuousOn (s := Icc A B))
    set M_real : ℝ := max (max C₁ C₂) 0
    have hM_nn : 0 ≤ M_real := le_max_right _ _
    set M : ℝ≥0 := ⟨M_real, hM_nn⟩
    have hd_bnd : ∀ u ∈ Icc A B, |dH u| ≤ M_real := fun u hu ↦ by
      dsimp only [dH]
      split_ifs
      · exact (hC₁ u hu).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (hC₂ u hu).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hLipH : LipschitzOnWith M H (Icc A B) := by
      refine ODE.lipschitzOnWith_Icc_of_piecewise_hasDerivAt_bound ({0} : Finset ℝ)
        hH.continuousOn fun x hx hx0 ↦ ?_
      rcases lt_or_gt_of_ne (by simpa using hx0) with hlt | hgt
      · exact ⟨gNeg x, hdNeg x hlt,
          (hC₁ x (Ioo_subset_Icc_self hx)).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
      · exact ⟨gPos x, hdPos x hgt,
          (hC₂ x (Ioo_subset_Icc_self hx)).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    set bound : ℝ → ℝ := fun ρ ↦ M_real * K ρ
    have hbound_int : IntervalIntegrable bound volume a b :=
      (hK.integrable.intervalIntegrable).const_mul M_real
    have hF_int : IntervalIntegrable (fun ρ ↦ H (t₀ - ρ) * K ρ) volume a b :=
      hK.intervalIntegrable_mul_comp_sub hH.continuousOn
    have hs_mem : Icc (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ :=
      Icc_mem_nhds (by linarith) (by linarith)
    have h_lipsch : ∀ᵐ ρ ∂volume, ρ ∈ Ι a b →
        LipschitzOnWith (Real.nnabs (bound ρ)) (fun x ↦ H (x - ρ) * K ρ)
          (Icc (t₀ - 1) (t₀ + 1)) := by
      refine ae_of_all _ fun ρ hρ ↦ ?_
      rw [uIoc_of_le hK.le] at hρ
      have hρ_mem : ρ ∈ Icc a b := Ioc_subset_Icc_self hρ
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      have hxAB : x - ρ ∈ Icc A B := ⟨by dsimp [A]; linarith [hx.1, hρ_mem.2],
        by dsimp [B]; linarith [hx.2, hρ_mem.1]⟩
      have hyAB : y - ρ ∈ Icc A B := ⟨by dsimp [A]; linarith [hy.1, hρ_mem.2],
        by dsimp [B]; linarith [hy.2, hρ_mem.1]⟩
      have hdistH : dist (H (x - ρ)) (H (y - ρ)) ≤ M_real * dist (x - ρ) (y - ρ) :=
        hLipH.dist_le_mul (x - ρ) hxAB (y - ρ) hyAB
      have hdist_xy : dist (x - ρ) (y - ρ) = dist x y := by
        simp only [Real.dist_eq, sub_sub_sub_cancel_right]
      have hK_nn : 0 ≤ K ρ := hK.nonneg ρ
      have hbound_nn : 0 ≤ bound ρ := mul_nonneg hM_nn hK_nn
      calc dist (H (x - ρ) * K ρ) (H (y - ρ) * K ρ)
          = |H (x - ρ) - H (y - ρ)| * K ρ := by
            rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hK_nn]
        _ ≤ (M_real * dist x y) * K ρ := by
            refine mul_le_mul_of_nonneg_right ?_ hK_nn
            simpa only [Real.dist_eq, hdist_xy] using hdistH
        _ = (Real.nnabs (bound ρ) : ℝ) * dist x y := by
            rw [Real.coe_nnabs, abs_of_nonneg hbound_nn]
            dsimp only [bound]
            ring
    have h_diff : ∀ᵐ ρ ∂volume, ρ ∈ Ι a b →
        HasDerivAt (fun x ↦ H (x - ρ) * K ρ) (dH (t₀ - ρ) * K ρ) t₀ := by
      filter_upwards [volume.ae_ne t₀] with ρ hne _
      have hsub_ne : t₀ - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hd_at : HasDerivAt H (dH (t₀ - ρ)) (t₀ - ρ) := by
        rcases lt_or_gt_of_ne hsub_ne with hlt | hgt
        · simpa only [dH, ite_eq_left hlt] using hdNeg (t₀ - ρ) hlt
        · have hnot : ¬ t₀ - ρ < 0 := not_lt.mpr hgt.le
          simpa only [dH, ite_eq_right hnot] using hdPos (t₀ - ρ) hgt
      exact (hd_at.comp_sub_const t₀ ρ).mul_const (K ρ)
    refine ⟨(intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip hs_mem
      (Eventually.of_forall hF_meas) hF_int (hF'_meas t₀) h_lipsch hbound_int h_diff).2, ?_⟩
    refine intervalIntegral.continuousAt_of_dominated_interval
      (Eventually.of_forall hF'_meas) ?_ hbound_int ?_
    · filter_upwards [hs_mem] with x hx
      refine ae_of_all _ fun ρ hρ ↦ ?_
      rw [uIoc_of_le hK.le] at hρ
      have hρ_mem : ρ ∈ Icc a b := Ioc_subset_Icc_self hρ
      have hxAB : x - ρ ∈ Icc A B := ⟨by dsimp [A]; linarith [hx.1, hρ_mem.2],
        by dsimp [B]; linarith [hx.2, hρ_mem.1]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg ρ)]
      exact mul_le_mul_of_nonneg_right (hd_bnd _ hxAB) (hK.nonneg ρ)
    · filter_upwards [volume.ae_ne t₀] with ρ hne _
      have hsub_ne : t₀ - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hsub_cont : ContinuousAt (fun x ↦ x - ρ) t₀ :=
        (continuous_id.sub continuous_const).continuousAt
      have hdH_cont : ContinuousAt dH (t₀ - ρ) := by
        rcases lt_or_gt_of_ne hsub_ne with hlt | hgt
        · refine hgNeg.continuousAt.congr ?_
          filter_upwards [Iio_mem_nhds hlt] with u (hu : u < 0)
          exact (ite_eq_left hu).symm
        · refine hgPos.continuousAt.congr ?_
          filter_upwards [Ioi_mem_nhds hgt] with u (hu : 0 < u)
          exact (ite_eq_right (not_lt.mpr hu.le)).symm
      exact (ContinuousAt.comp (g := dH) (f := fun x ↦ x - ρ) hdH_cont hsub_cont).mul
        continuousAt_const
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hderiv t).1.differentiableAt, ?_⟩
  rw [show deriv (fun x ↦ ∫ ρ in a..b, H (x - ρ) * K ρ) =
      fun t ↦ ∫ ρ in a..b, dH (t - ρ) * K ρ from funext fun t ↦ (hderiv t).1.deriv]
  exact continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).2

/-- Under constant past history for $S$ and $I$, the compartments $E$, $R^{\mathrm{T}}$,
$R^{\mathrm{P}}$, and $D$ belong to $C^2((0, \infty))$. -/
theorem contDiffOn_two_compartments_Ioi_zero
    {β Φ Ψ : ℝ → ℝ} {p γ μ θ L ε M cS cI : ℝ} {S E I RT RP D : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I) :
    ContDiffOn ℝ 2 E (Ioi 0) ∧ ContDiffOn ℝ 2 RT (Ioi 0) ∧
      ContDiffOn ℝ 2 RP (Ioi 0) ∧ ContDiffOn ℝ 2 D (Ioi 0) := by
  obtain ⟨hS1, hI1, _, _, _, _⟩ := contDiffOn_one_S_I_Ioi_zero hβ hθ hε hΨ hΦ hEqs
  have hβ_cont : Continuous β := hβ.continuous
  have hβ_deriv : Continuous (deriv β) := hβ.continuous_deriv (by simp)
  have hIntΨ : Continuous fun t ↦
      ∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ :=
    continuous_integral_Ioi_mul_of_Icc ((hβ_cont.mul hEqs.continuous_I).mul hEqs.continuous_S)
      hθ.le (fun _ hτ ↦ hΨ.eq_zero_of_notMem hτ) hΨ.integrable
  have hIntΦ : Continuous fun t ↦ ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ :=
    continuous_integral_Ioi_mul_of_Icc hEqs.continuous_I hε.le
      (fun _ hρ ↦ hΦ.eq_zero_of_notMem hρ) hΦ.integrable
  let gI : ℝ → ℝ := fun t ↦
    (∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ) - γ * I t - μ * I t
  let gS : ℝ → ℝ := fun t ↦
    -β t * I t * S t + p * γ * ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ
  have hgI_cont : Continuous gI :=
    (hIntΨ.sub (continuous_const.mul hEqs.continuous_I)).sub
      (continuous_const.mul hEqs.continuous_I)
  have hgS_cont : Continuous gS :=
    ((hβ_cont.neg.mul hEqs.continuous_I).mul hEqs.continuous_S).add (continuous_const.mul hIntΦ)
  have hI_neg : ∀ s < 0, HasDerivAt I 0 s := fun s hs ↦
    (hasDerivAt_const s cI).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hs) fun u hu ↦ hHist.I_eq hu.le)
  have hS_neg : ∀ s < 0, HasDerivAt S 0 s := fun s hs ↦
    (hasDerivAt_const s cS).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hs) fun u hu ↦ hHist.S_eq hu.le)
  have hIntΦ_c1 : ContDiff ℝ 1 fun t ↦ ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ :=
    contDiff_one_integral_Ioi_mul_of_piecewise hε.le hΦ hEqs.continuous_I
      continuous_const hgI_cont hI_neg (fun _ hs ↦ hEqs.hasDerivAt_I hs)
  have hIntΨ_c1 : ContDiff ℝ 1
      fun t ↦ ∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ := by
    let H : ℝ → ℝ := fun s ↦ β s * I s * S s
    let gNeg : ℝ → ℝ := fun s ↦ deriv β s * I s * S s
    let gPos : ℝ → ℝ := fun s ↦ deriv β s * I s * S s + β s * gI s * S s + β s * I s * gS s
    have hH_cont : Continuous H := (hβ_cont.mul hEqs.continuous_I).mul hEqs.continuous_S
    have hgNeg_cont : Continuous gNeg :=
      (hβ_deriv.mul hEqs.continuous_I).mul hEqs.continuous_S
    have hgPos_cont : Continuous gPos :=
      (((hβ_deriv.mul hEqs.continuous_I).mul hEqs.continuous_S).add
        ((hβ_cont.mul hgI_cont).mul hEqs.continuous_S)).add
        ((hβ_cont.mul hEqs.continuous_I).mul hgS_cont)
    have hβ_derivAt : ∀ s : ℝ, HasDerivAt β (deriv β s) s :=
      fun s ↦ (hβ.differentiable (by simp) s).hasDerivAt
    refine contDiff_one_integral_Ioi_mul_of_piecewise hθ.le hΨ hH_cont hgNeg_cont hgPos_cont
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · refine (((hβ_derivAt s).fun_mul (hI_neg s hs)).fun_mul (hS_neg s hs)).congr_deriv ?_
      dsimp only [gNeg]
      ring
    · refine (((hβ_derivAt s).fun_mul (hEqs.hasDerivAt_I hs)).fun_mul
        (hEqs.hasDerivAt_S hs)).congr_deriv ?_
      dsimp only [gPos, gI, gS]
      ring
  have hβ1 : ContDiffOn ℝ 1 β (Ioi 0) := contDiffOn_infty_of_le_nat hβ 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hE_rhs : ContDiffOn ℝ 1
        (fun t ↦ β t * I t * S t - ∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ)
        (Ioi 0) :=
      ((hβ1.mul hI1).mul hS1).sub hIntΨ_c1.contDiffOn
    exact contDiffOn_succ_of_hasDerivAt_isOpen (n := 1) isOpen_Ioi
      (fun _ ht ↦ hEqs.hasDerivAt_E ht) hE_rhs
  · have hRT_rhs : ContDiffOn ℝ 1
        (fun t ↦ p * γ * I t - p * γ * ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ) (Ioi 0) :=
      (contDiffOn_const.mul hI1).sub (contDiffOn_const.mul hIntΦ_c1.contDiffOn)
    exact contDiffOn_succ_of_hasDerivAt_isOpen (n := 1) isOpen_Ioi
      (fun _ ht ↦ hEqs.hasDerivAt_RT ht) hRT_rhs
  · have hRP_rhs : ContDiffOn ℝ 1 (fun t ↦ (1 - p) * γ * I t) (Ioi 0) :=
      contDiffOn_const.mul hI1
    exact contDiffOn_succ_of_hasDerivAt_isOpen (n := 1) isOpen_Ioi
      (fun _ ht ↦ hEqs.hasDerivAt_RP ht) hRP_rhs
  · have hD_rhs : ContDiffOn ℝ 1 (fun t ↦ μ * I t) (Ioi 0) :=
      contDiffOn_const.mul hI1
    exact contDiffOn_succ_of_hasDerivAt_isOpen (n := 1) isOpen_Ioi
      (fun _ ht ↦ hEqs.hasDerivAt_D ht) hD_rhs

/-! ### Inductive Progressive Smoothness and Theorem `\ref{the:smoothness}` -/

private lemma contDiffOn_integral_Ioi_mul_shift {a b r : ℝ} {K H : ℝ → ℝ} {m : ℕ}
    (ha : 0 ≤ a) (hbr : b ≤ r) (hK : IsDelayDensityOn a b K)
    (hH : ContDiffOn ℝ (m + 1 : ℕ) H (Ioi ((m : ℝ) * r))) :
    ContDiffOn ℝ (m + 1 : ℕ) (fun t ↦ ∫ τ in Ioi (0 : ℝ), H (t - τ) * K τ)
      (Ioi (((m + 1 : ℕ) : ℝ) * r)) := by
  refine contDiffOn_integral_Ioi_mul_of_contDiffOn isOpen_Ioi hH ha
    (fun _ hτ ↦ hK.eq_zero_of_notMem hτ) hK.integrable fun t ht τ hτ ↦ ?_
  change (m : ℝ) * r < t - τ
  have ht' : ((m + 1 : ℕ) : ℝ) * r < t := ht
  push_cast at ht'
  linarith [hτ.2.trans hbr]

private lemma contDiffOn_S_I_step
    {β Φ Ψ : ℝ → ℝ} {p γ μ θ L ε M : ℝ} {S E I RT RP D : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) :
    ∀ n : ℕ, ContDiffOn ℝ (n + 1 : ℕ) S (Ioi ((n : ℝ) * max L M)) ∧
      ContDiffOn ℝ (n + 1 : ℕ) I (Ioi ((n : ℝ) * max L M)) := by
  set r : ℝ := max L M
  have hr_nonneg : 0 ≤ r := hθ.le.trans (hΨ.le.trans (le_max_left L M))
  have hbase := contDiffOn_one_S_I_Ioi_zero hβ hθ hε hΨ hΦ hEqs
  intro n
  induction n with
  | zero => simpa using And.intro hbase.1 hbase.2.1
  | succ n ih =>
    set U : Set ℝ := Ioi ((n : ℝ) * r)
    set V : Set ℝ := Ioi (((n + 1 : ℕ) : ℝ) * r)
    have hVU : V ⊆ U := Ioi_subset_Ioi <| by push_cast; linarith [hr_nonneg]
    have hV_pos : V ⊆ Ioi 0 := Ioi_subset_Ioi (mul_nonneg (Nat.cast_nonneg _) hr_nonneg)
    have hβU : ContDiffOn ℝ (n + 1 : ℕ) β U := contDiffOn_infty_of_le_nat hβ (n + 1)
    have hβV : ContDiffOn ℝ (n + 1 : ℕ) β V := contDiffOn_infty_of_le_nat hβ (n + 1)
    have hIntΨ := contDiffOn_integral_Ioi_mul_shift hθ.le (le_max_left L M) hΨ
      ((hβU.mul ih.2).mul ih.1)
    have hI_rhs : ContDiffOn ℝ (n + 1 : ℕ)
        (fun t ↦ (∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ) - γ * I t - μ * I t)
        V :=
      (hIntΨ.sub (contDiffOn_const.mul (ih.2.mono hVU))).sub
        (contDiffOn_const.mul (ih.2.mono hVU))
    have hI_succ : ContDiffOn ℝ ((n + 1) + 1 : ℕ) I V :=
      contDiffOn_succ_of_hasDerivAt_isOpen isOpen_Ioi (fun t ht ↦ hEqs.hasDerivAt_I (hV_pos ht))
        hI_rhs
    have hIntΦ := contDiffOn_integral_Ioi_mul_shift hε.le (le_max_right L M) hΦ ih.2
    have hS_rhs : ContDiffOn ℝ (n + 1 : ℕ)
        (fun t ↦ -β t * I t * S t + p * γ * ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ) V :=
      ((hβV.neg.mul (ih.2.mono hVU)).mul (ih.1.mono hVU)).add (contDiffOn_const.mul hIntΦ)
    have hS_succ : ContDiffOn ℝ ((n + 1) + 1 : ℕ) S V :=
      contDiffOn_succ_of_hasDerivAt_isOpen isOpen_Ioi (fun t ht ↦ hEqs.hasDerivAt_S (hV_pos ht))
        hS_rhs
    exact ⟨hS_succ, hI_succ⟩

/-- Inductive progressive smoothness for all six compartments at rate $\max(L, M)$: every
solution of System 1 with smooth $\beta$ and compactly supported delay densities on
$[\theta, L]$ and $[\varepsilon, M]$ ($\theta, \varepsilon > 0$) is $\max(L, M)$-increasingly
smooth. -/
theorem isIncreasinglySmooth_max_of_isSEIRTRPDEqs
    {β Φ Ψ : ℝ → ℝ} {p γ μ θ L ε M : ℝ} {S E I RT RP D : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) :
    IsIncreasinglySmooth (max L M) S ∧ IsIncreasinglySmooth (max L M) E ∧
      IsIncreasinglySmooth (max L M) I ∧ IsIncreasinglySmooth (max L M) RT ∧
      IsIncreasinglySmooth (max L M) RP ∧ IsIncreasinglySmooth (max L M) D := by
  set r : ℝ := max L M
  have hr_pos : 0 < r := (hθ.trans_le hΨ.le).trans_le (le_max_left L M)
  have hbase := contDiffOn_one_S_I_Ioi_zero hβ hθ hε hΨ hΦ hEqs
  have hSI := contDiffOn_S_I_step hβ hθ hε hΨ hΦ hEqs
  have hstep : ∀ m : ℕ,
      Ioi (((m + 1 : ℕ) : ℝ) * r) ⊆ Ioi ((m : ℝ) * r) ∧
        Ioi (((m + 1 : ℕ) : ℝ) * r) ⊆ Ioi 0 := fun m ↦
    ⟨Ioi_subset_Ioi (by push_cast; linarith [hr_pos.le]),
      Ioi_subset_Ioi (mul_nonneg (Nat.cast_nonneg _) hr_pos.le)⟩
  refine ⟨⟨hr_pos, fun n ↦ (hSI n).1⟩, ⟨hr_pos, fun n ↦ ?_⟩, ⟨hr_pos, fun n ↦ (hSI n).2⟩,
    ⟨hr_pos, fun n ↦ ?_⟩, ⟨hr_pos, fun n ↦ ?_⟩, ⟨hr_pos, fun n ↦ ?_⟩⟩
  · cases n with
    | zero => simpa using hbase.2.2.1
    | succ m =>
      have hβU := contDiffOn_infty_of_le_nat hβ (m + 1) (U := Ioi ((m : ℝ) * r))
      have hβV := contDiffOn_infty_of_le_nat hβ (m + 1) (U := Ioi (((m + 1 : ℕ) : ℝ) * r))
      have hIntΨ := contDiffOn_integral_Ioi_mul_shift hθ.le (le_max_left L M) hΨ
        ((hβU.mul (hSI m).2).mul (hSI m).1)
      have hE_rhs : ContDiffOn ℝ (m + 1 : ℕ)
          (fun t ↦ β t * I t * S t - ∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ)
          (Ioi (((m + 1 : ℕ) : ℝ) * r)) :=
        ((hβV.mul ((hSI m).2.mono (hstep m).1)).mul ((hSI m).1.mono (hstep m).1)).sub hIntΨ
      exact contDiffOn_succ_of_hasDerivAt_isOpen isOpen_Ioi
        (fun t ht ↦ hEqs.hasDerivAt_E ((hstep m).2 ht)) hE_rhs
  · cases n with
    | zero => simpa using hbase.2.2.2.1
    | succ m =>
      have hIntΦ := contDiffOn_integral_Ioi_mul_shift hε.le (le_max_right L M) hΦ (hSI m).2
      have hRT_rhs : ContDiffOn ℝ (m + 1 : ℕ)
          (fun t ↦ p * γ * I t - p * γ * ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ)
          (Ioi (((m + 1 : ℕ) : ℝ) * r)) :=
        (contDiffOn_const.mul ((hSI m).2.mono (hstep m).1)).sub (contDiffOn_const.mul hIntΦ)
      exact contDiffOn_succ_of_hasDerivAt_isOpen isOpen_Ioi
        (fun t ht ↦ hEqs.hasDerivAt_RT ((hstep m).2 ht)) hRT_rhs
  · cases n with
    | zero => simpa using hbase.2.2.2.2.1
    | succ m =>
      exact contDiffOn_succ_of_hasDerivAt_isOpen isOpen_Ioi
        (fun t ht ↦ hEqs.hasDerivAt_RP ((hstep m).2 ht))
        (contDiffOn_const.mul ((hSI m).2.mono (hstep m).1))
  · cases n with
    | zero => simpa using hbase.2.2.2.2.2
    | succ m =>
      exact contDiffOn_succ_of_hasDerivAt_isOpen isOpen_Ioi
        (fun t ht ↦ hEqs.hasDerivAt_D ((hstep m).2 ht))
        (contDiffOn_const.mul ((hSI m).2.mono (hstep m).1))

/-- When the temporary-immunity upper delay bound satisfies $M \le L$, all six compartments of a
solution to System 1 are $L$-increasingly smooth. -/
theorem isIncreasinglySmooth_L_of_le
    {β Φ Ψ : ℝ → ℝ} {p γ μ θ L ε M : ℝ} {S E I RT RP D : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hθ : 0 < θ) (hε : 0 < ε) (hML : M ≤ L)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) :
    IsIncreasinglySmooth L S ∧ IsIncreasinglySmooth L E ∧
      IsIncreasinglySmooth L I ∧ IsIncreasinglySmooth L RT ∧
      IsIncreasinglySmooth L RP ∧ IsIncreasinglySmooth L D := by
  simpa only [max_eq_left hML] using
    isIncreasinglySmooth_max_of_isSEIRTRPDEqs hβ hθ hε hΨ hΦ hEqs

/-- Generalized smoothness theorem (`\ref{the:smoothness}`): for any solution of System 1 with
smooth $\beta$ and compactly supported delay densities on $[\theta, L]$ and $[\varepsilon, M]$
($\theta, \varepsilon > 0$), there exists $r > 0$ such that all six compartments are
$r$-increasingly smooth. -/
theorem exists_increasinglySmooth_of_isSEIRTRPDEqs
    {β Φ Ψ : ℝ → ℝ} {p γ μ θ L ε M : ℝ} {S E I RT RP D : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) :
    ∃ r > 0, IsIncreasinglySmooth r S ∧ IsIncreasinglySmooth r E ∧
      IsIncreasinglySmooth r I ∧ IsIncreasinglySmooth r RT ∧
      IsIncreasinglySmooth r RP ∧ IsIncreasinglySmooth r D := by
  have hr_pos : 0 < max L M := (hθ.trans_le hΨ.le).trans_le (le_max_left L M)
  exact ⟨max L M, hr_pos, isIncreasinglySmooth_max_of_isSEIRTRPDEqs hβ hθ hε hΨ hΦ hEqs⟩

/-- Existence of a solution to System 1 with constant past history, prescribed initial conditions
`HasSEIRTRPDInit`, $D(0) = 0$, $C^2((0, \infty))$ regularity for $E, R^{\mathrm{T}}, R^{\mathrm{P}},
D$, and $r$-increasing smoothness for all six compartments for some $r > 0$. -/
theorem exists_increasinglySmooth_of_constHistory
    {β Φ Ψ : ℝ → ℝ} {θ L ε M : ℝ} (β₀ p γ μ cS cI : ℝ)
    (hβ : ContDiff ℝ ∞ β) (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ) :
    ∃ S E I RT RP D : ℝ → ℝ,
      IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D ∧
        HasSEIRTRPDHistory cS cI S I ∧
        HasSEIRTRPDInit β₀ θ L ε M p γ cS cI Φ Ψ E RT RP ∧
        D 0 = 0 ∧
        (∃ r > 0, IsIncreasinglySmooth r S ∧ IsIncreasinglySmooth r E ∧
          IsIncreasinglySmooth r I ∧ IsIncreasinglySmooth r RT ∧
          IsIncreasinglySmooth r RP ∧ IsIncreasinglySmooth r D) ∧
        ContDiffOn ℝ 2 E (Ioi 0) ∧ ContDiffOn ℝ 2 RT (Ioi 0) ∧
        ContDiffOn ℝ 2 RP (Ioi 0) ∧ ContDiffOn ℝ 2 D (Ioi 0) := by
  obtain ⟨S, E, I, RT, RP, D, hEqs, hHist, hInit, hD0⟩ :=
    exists_seirtrpdSol_constHistory β₀ p γ μ cS cI hβ.continuous hθ hε hΨ hΦ
  have hSm := exists_increasinglySmooth_of_isSEIRTRPDEqs hβ hθ hε hΨ hΦ hEqs
  have hC2 := contDiffOn_two_compartments_Ioi_zero hβ hθ hε hΨ hΦ hEqs hHist
  exact ⟨S, E, I, RT, RP, D, hEqs, hHist, hInit, hD0, hSm, hC2⟩

/-! ### Counterexample to Unconditional $L$-Increasing Smoothness -/

private noncomputable def counterPsi : ℝ → ℝ := triKernel 1 (3 / 2) 2

private lemma continuous_counterPsi : Continuous counterPsi :=
  continuous_triKernel 1 (3 / 2) 2

private lemma counterPsi_eq_zero_of_notMem {τ : ℝ} (hτ : τ ∉ Icc 1 2) : counterPsi τ = 0 :=
  triKernel_of_notMem (by norm_num) (by norm_num) hτ

private lemma isDelayDensityOn_counterPsi : IsDelayDensityOn 1 2 counterPsi :=
  isDelayDensityOn_triKernel zero_le_one (by norm_num) (by norm_num)

private noncomputable def counterPhi : ℝ → ℝ := triKernel 3 5 7

private lemma continuous_counterPhi : Continuous counterPhi :=
  continuous_triKernel 3 5 7

private lemma counterPhi_eq_left {ρ : ℝ} (h1 : 3 ≤ ρ) (h2 : ρ ≤ 5) :
    counterPhi ρ = (ρ - 3) / 4 := by
  dsimp only [counterPhi]
  rw [triKernel_def]
  have hle : (ρ - 3) / (5 - 3 : ℝ) ≤ (7 - ρ) / (7 - 5 : ℝ) := by linarith
  have hnn : 0 ≤ (ρ - 3) / (5 - 3 : ℝ) := by linarith
  rw [min_eq_left hle, max_eq_right hnn]
  ring

private lemma counterPhi_eq_right {ρ : ℝ} (h1 : 5 ≤ ρ) (h2 : ρ ≤ 7) :
    counterPhi ρ = (7 - ρ) / 4 := by
  dsimp only [counterPhi]
  rw [triKernel_def]
  have hle : (7 - ρ) / (7 - 5 : ℝ) ≤ (ρ - 3) / (5 - 3 : ℝ) := by linarith
  have hnn : 0 ≤ (7 - ρ) / (7 - 5 : ℝ) := by linarith
  rw [min_eq_right hle, max_eq_right hnn]
  ring

private lemma isDelayDensityOn_counterPhi : IsDelayDensityOn 3 7 counterPhi :=
  isDelayDensityOn_triKernel (by norm_num) (by norm_num) (by norm_num)

private lemma counterexample_not_differentiableAt_I_zero
    {S E I RT RP D : ℝ → ℝ}
    (hEqs : IsSEIRTRPDEqs (fun _ ↦ 1) counterPhi counterPsi (1 / 2) 1 1 S E I RT RP D)
    (hHist : HasSEIRTRPDHistory 3 1 S I) :
    ¬ DifferentiableAt ℝ I 0 := by
  have hI_deriv_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt I (3 - 2 * I t) t := by
    intro t ht
    have hint : ∫ τ in Ioi (0 : ℝ), 1 * I (t - τ) * S (t - τ) * counterPsi τ = 3 := by
      have heq : (fun τ ↦ 1 * I (t - τ) * S (t - τ) * counterPsi τ) =
          fun τ ↦ 3 * counterPsi τ := by
        ext τ
        by_cases hτ : τ ∈ Icc (1 : ℝ) 2
        · have hsub : t - τ ≤ 0 := by linarith [ht.2, hτ.1]
          rw [hHist.I_eq hsub, hHist.S_eq hsub]
          ring
        · rw [counterPsi_eq_zero_of_notMem hτ, mul_zero, mul_zero]
      rw [heq]
      simp_rw [← smul_eq_mul]
      rw [integral_smul, smul_eq_mul, show ∫ τ in Ioi (0 : ℝ), counterPsi τ = 1 from
        isDelayDensityOn_counterPsi.integral_Ioi_eq_one]
      norm_num
    refine (hEqs.hasDerivAt_I ht.1).congr_deriv ?_
    rw [hint]
    ring
  let w : ℝ → ℝ := fun t ↦ (I t - (3 - Real.exp (-2 * t)) / 2) * Real.exp (2 * t)
  have hw_cont : Continuous w :=
    (hEqs.continuous_I.sub
      ((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).div_const 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hw_zero : w 0 = 0 := by
    dsimp only [w]
    rw [hHist.I_zero, mul_zero, Real.exp_zero]
    ring
  have hw_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w 0 t := by
    intro t ht
    have hu : HasDerivAt (fun t ↦ I t - (3 - Real.exp (-2 * t)) / 2)
        (3 - 2 * I t - Real.exp (-2 * t)) t := by
      have hexp : HasDerivAt (fun t ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
      refine ((hI_deriv_Ioo t ht).fun_sub
        (((hasDerivAt_const t 3).fun_sub hexp).div_const 2)).congr_deriv ?_
      ring
    have hexp2 : HasDerivAt (fun t ↦ Real.exp (2 * t)) (2 * Real.exp (2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
    refine (hu.fun_mul hexp2).congr_deriv ?_
    ring
  have hw_eq : ∀ t ∈ Icc (0 : ℝ) 1, w t = 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact hw_zero
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) hpos
        (hw_cont.continuousOn.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hw_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      have hdiv : (w t - w 0) / (t - 0) = 0 := hc.symm
      rw [div_eq_zero_iff] at hdiv
      rcases hdiv with h | h
      · linarith [sub_eq_zero.mp h, hw_zero]
      · linarith
  have hI_Icc : ∀ t ∈ Icc (0 : ℝ) 1, I t = (3 - Real.exp (-2 * t)) / 2 := by
    intro t ht
    have hwt := hw_eq t ht
    dsimp only [w] at hwt
    rcases mul_eq_zero.mp hwt with h | hexp
    · linarith
    · exact absurd hexp (Real.exp_pos _).ne'
  intro hdiff
  set d : ℝ := deriv I 0
  have hd : HasDerivAt I d 0 := hdiff.hasDerivAt
  have hleft : HasDerivWithinAt I 0 (Iic 0) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
      (fun s hs ↦ hHist.I_eq hs) hHist.I_zero
  have hd_zero : d = 0 :=
    ((hd.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
  have hright : HasDerivWithinAt I 1 (Ici 0) 0 := by
    have hexp : HasDerivAt (fun t ↦ (3 - Real.exp (-2 * t)) / 2) 1 0 := by
      have h1 : HasDerivAt (fun t ↦ Real.exp (-2 * t)) (-2) 0 := by
        simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).exp
      refine (((hasDerivAt_const (0 : ℝ) 3).fun_sub h1).div_const 2).congr_deriv ?_
      ring
    refine hexp.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hHist.I_zero]; norm_num)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with s hs1 hs2
    exact hI_Icc s ⟨hs2, hs1.le⟩
  have hd_one : d = 1 :=
    ((hd.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hright.derivWithin (uniqueDiffWithinAt_Ici 0))
  linarith

private lemma counterexample_second_deriv_integral
    {I : ℝ → ℝ} (hI : Continuous I) :
    ∀ t : ℝ,
      deriv (deriv fun s ↦ ∫ ρ in Ioi (0 : ℝ), I (s - ρ) * counterPhi ρ) t =
        (1 / 4) * (I (t - 3) - 2 * I (t - 5) + I (t - 7)) := by
  let P : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, I u
  let Q : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, u * I u
  have hQI : Continuous fun u : ℝ ↦ u * I u := continuous_id.mul hI
  have hP_deriv : ∀ x : ℝ, HasDerivAt P (I x) x :=
    fun x ↦ (hI.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hQ_deriv : ∀ x : ℝ, HasDerivAt Q (x * I x) x :=
    fun x ↦ (hQI.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hI_diff : ∀ a b : ℝ, ∫ u in a..b, I u = P b - P a := fun a b ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hI.intervalIntegrable 0 a) (hI.intervalIntegrable a b)
    dsimp only [P]
    linarith
  have hQ_diff : ∀ a b : ℝ, ∫ u in a..b, u * I u = Q b - Q a := fun a b ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hQI.intervalIntegrable 0 a) (hQI.intervalIntegrable a b)
    dsimp only [Q]
    linarith
  let F : ℝ → ℝ := fun t ↦ ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * counterPhi ρ
  have hF_eq : ∀ t : ℝ, F t =
      (1 / 4) * ((t - 3) * (P (t - 3) - P (t - 5)) - (Q (t - 3) - Q (t - 5)) +
        (7 - t) * (P (t - 5) - P (t - 7)) + (Q (t - 5) - Q (t - 7))) := by
    intro t
    dsimp only [F]
    rw [isDelayDensityOn_counterPhi.integral_Ioi_mul_eq_intervalIntegral (by norm_num)]
    have hi1 : IntervalIntegrable (fun ρ ↦ I (t - ρ) * counterPhi ρ) volume 3 5 :=
      ((hI.comp (continuous_const.sub continuous_id)).mul continuous_counterPhi).intervalIntegrable
        3 5
    have hi2 : IntervalIntegrable (fun ρ ↦ I (t - ρ) * counterPhi ρ) volume 5 7 :=
      ((hI.comp (continuous_const.sub continuous_id)).mul continuous_counterPhi).intervalIntegrable
        5 7
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hcL : EqOn (fun ρ ↦ I (t - ρ) * counterPhi ρ)
        (fun ρ ↦ (1 / 4) * ((t - 3) * I (t - ρ) - (t - ρ) * I (t - ρ))) (uIcc 3 5) := by
      intro ρ hρ
      rw [uIcc_of_le (by norm_num)] at hρ
      dsimp only
      rw [counterPhi_eq_left hρ.1 hρ.2]
      ring
    have hcR : EqOn (fun ρ ↦ I (t - ρ) * counterPhi ρ)
        (fun ρ ↦ (1 / 4) * ((7 - t) * I (t - ρ) + (t - ρ) * I (t - ρ))) (uIcc 5 7) := by
      intro ρ hρ
      rw [uIcc_of_le (by norm_num)] at hρ
      dsimp only
      rw [counterPhi_eq_right hρ.1 hρ.2]
      ring
    rw [intervalIntegral.integral_congr hcL, intervalIntegral.integral_congr hcR,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hL_sub : ∫ ρ in (3 : ℝ)..5, ((t - 3) * I (t - ρ) - (t - ρ) * I (t - ρ)) =
        (t - 3) * (P (t - 3) - P (t - 5)) - (Q (t - 3) - Q (t - 5)) := by
      have hi_a : IntervalIntegrable (fun ρ ↦ (t - 3) * I (t - ρ)) volume 3 5 :=
        (continuous_const.mul (hI.comp (continuous_const.sub continuous_id))).intervalIntegrable 3 5
      have hi_b : IntervalIntegrable (fun ρ ↦ (t - ρ) * I (t - ρ)) volume 3 5 :=
        ((continuous_const.sub continuous_id).mul
          (hI.comp (continuous_const.sub continuous_id))).intervalIntegrable 3 5
      rw [intervalIntegral.integral_sub hi_a hi_b, intervalIntegral.integral_const_mul]
      have hs1 : ∫ ρ in (3 : ℝ)..5, I (t - ρ) = ∫ u in (t - 5)..(t - 3), I u :=
        intervalIntegral.integral_comp_sub_left I t
      have hs2 : ∫ ρ in (3 : ℝ)..5, (t - ρ) * I (t - ρ) =
          ∫ u in (t - 5)..(t - 3), u * I u :=
        intervalIntegral.integral_comp_sub_left (fun u ↦ u * I u) t
      rw [hs1, hs2, hI_diff (t - 5) (t - 3), hQ_diff (t - 5) (t - 3)]
    have hR_add : ∫ ρ in (5 : ℝ)..7, ((7 - t) * I (t - ρ) + (t - ρ) * I (t - ρ)) =
        (7 - t) * (P (t - 5) - P (t - 7)) + (Q (t - 5) - Q (t - 7)) := by
      have hi_a : IntervalIntegrable (fun ρ ↦ (7 - t) * I (t - ρ)) volume 5 7 :=
        (continuous_const.mul (hI.comp (continuous_const.sub continuous_id))).intervalIntegrable 5 7
      have hi_b : IntervalIntegrable (fun ρ ↦ (t - ρ) * I (t - ρ)) volume 5 7 :=
        ((continuous_const.sub continuous_id).mul
          (hI.comp (continuous_const.sub continuous_id))).intervalIntegrable 5 7
      rw [intervalIntegral.integral_add hi_a hi_b, intervalIntegral.integral_const_mul]
      have hs1 : ∫ ρ in (5 : ℝ)..7, I (t - ρ) = ∫ u in (t - 7)..(t - 5), I u :=
        intervalIntegral.integral_comp_sub_left I t
      have hs2 : ∫ ρ in (5 : ℝ)..7, (t - ρ) * I (t - ρ) =
          ∫ u in (t - 7)..(t - 5), u * I u :=
        intervalIntegral.integral_comp_sub_left (fun u ↦ u * I u) t
      rw [hs1, hs2, hI_diff (t - 7) (t - 5), hQ_diff (t - 7) (t - 5)]
    rw [hL_sub, hR_add]
    ring
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F ((1 / 4) * (P (t - 3) - 2 * P (t - 5) + P (t - 7))) t := by
    intro t
    have hP3 := (hP_deriv (t - 3)).comp_sub_const t 3
    have hP5 := (hP_deriv (t - 5)).comp_sub_const t 5
    have hP7 := (hP_deriv (t - 7)).comp_sub_const t 7
    have hQ3 := (hQ_deriv (t - 3)).comp_sub_const t 3
    have hQ5 := (hQ_deriv (t - 5)).comp_sub_const t 5
    have hQ7 := (hQ_deriv (t - 7)).comp_sub_const t 7
    have ht3 : HasDerivAt (fun x : ℝ ↦ x - 3) 1 t := (hasDerivAt_id t).sub_const 3
    have ht7 : HasDerivAt (fun x : ℝ ↦ 7 - x) (-1) t := by
      simpa using (hasDerivAt_const t 7).fun_sub (hasDerivAt_id t)
    have hterm1 := ht3.fun_mul (hP3.fun_sub hP5)
    have hterm2 := hQ3.fun_sub hQ5
    have hterm3 := ht7.fun_mul (hP5.fun_sub hP7)
    have hterm4 := hQ5.fun_sub hQ7
    have hfull := (((hterm1.fun_sub hterm2).fun_add hterm3).fun_add hterm4).const_mul (1 / 4 : ℝ)
    refine (hfull.congr_of_eventuallyEq (Eventually.of_forall hF_eq)).congr_deriv ?_
    ring
  have hdF_eq : deriv F = fun t ↦ (1 / 4) * (P (t - 3) - 2 * P (t - 5) + P (t - 7)) :=
    funext fun t ↦ (hF_deriv t).deriv
  intro t
  rw [hdF_eq]
  have hP3 := (hP_deriv (t - 3)).comp_sub_const t 3
  have hP5 := (hP_deriv (t - 5)).comp_sub_const t 5
  have hP7 := (hP_deriv (t - 7)).comp_sub_const t 7
  have hd2 := ((hP3.fun_sub (hP5.const_mul 2)).fun_add hP7).const_mul (1 / 4 : ℝ)
  exact (hd2.congr_deriv (by ring)).deriv

private lemma counterexample_isIncreasinglySmooth_I_of_S
    {S E I RT RP D : ℝ → ℝ}
    (hEqs : IsSEIRTRPDEqs (fun _ ↦ 1) counterPhi counterPsi (1 / 2) 1 1 S E I RT RP D)
    (hS_sm : IsIncreasinglySmooth 2 S) :
    IsIncreasinglySmooth 2 I := by
  have hI1 : ContDiffOn ℝ 1 I (Ioi 0) :=
    (contDiffOn_one_S_I_Ioi_zero contDiff_const zero_lt_one (by norm_num)
      isDelayDensityOn_counterPsi isDelayDensityOn_counterPhi hEqs).2.1
  refine ⟨by norm_num, fun n ↦ ?_⟩
  induction n with
  | zero => simpa using hI1
  | succ n ih =>
    set U : Set ℝ := Ioi ((n : ℝ) * 2)
    set V : Set ℝ := Ioi (((n + 1 : ℕ) : ℝ) * 2)
    have hVU : V ⊆ U := Ioi_subset_Ioi <| by push_cast; linarith
    have hV_pos : V ⊆ Ioi 0 := Ioi_subset_Ioi (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    have hSn : ContDiffOn ℝ (n + 1 : ℕ) S U := hS_sm.contDiffOn n
    have hIntPsi := contDiffOn_integral_Ioi_mul_shift zero_le_one le_rfl
      isDelayDensityOn_counterPsi ((contDiffOn_const (c := (1 : ℝ)).mul ih).mul hSn)
    have hI_rhs : ContDiffOn ℝ (n + 1 : ℕ)
        (fun t ↦ (∫ τ in Ioi (0 : ℝ), 1 * I (t - τ) * S (t - τ) * counterPsi τ) -
          1 * I t - 1 * I t) V :=
      (hIntPsi.sub (contDiffOn_const.mul (ih.mono hVU))).sub
        (contDiffOn_const.mul (ih.mono hVU))
    exact contDiffOn_succ_of_hasDerivAt_isOpen isOpen_Ioi
      (fun t ht ↦ hEqs.hasDerivAt_I (hV_pos ht)) hI_rhs

/-- Counterexample to the proof's claim in Section 3.3 of `arXiv:2511.11246v2` that the
smoothing step rate is always $r = L$: with $\beta \equiv 1$, strictly positive interior
parameters $p = 1 / 2$, $\gamma = 1$, $\mu = 1$, $c_S = 3$, $c_I = 1$, continuous triangle kernels
$\Psi$ supported on $[1, 2]$ ($L = 2$) and $\Phi$ supported on $[3, 7]$ ($M = 7$), and $D(0) = 0$,
there exists a solution satisfying all hypotheses of Theorem `\ref{the:smoothness}` whose
susceptible component $S$ is not $2$-increasingly smooth. -/
theorem not_always_L_increasinglySmooth :
    ∃ β Φ Ψ S E I RT RP D : ℝ → ℝ,
      ContDiff ℝ ∞ β ∧ (∀ t, 0 < β t) ∧
      Continuous Ψ ∧ IsDelayDensityOn 1 2 Ψ ∧
      Continuous Φ ∧ IsDelayDensityOn 3 7 Φ ∧
      IsSEIRTRPDEqs β Φ Ψ (1 / 2) 1 1 S E I RT RP D ∧
      HasSEIRTRPDHistory 3 1 S I ∧
      HasSEIRTRPDInit (β 0) 1 2 3 7 (1 / 2) 1 3 1 Φ Ψ E RT RP ∧
      D 0 = 0 ∧
      ¬ IsIncreasinglySmooth 2 S := by
  let β : ℝ → ℝ := fun _ ↦ 1
  have hβ_smooth : ContDiff ℝ ∞ β := contDiff_const
  have hβ_pos : ∀ t, 0 < β t := fun _ ↦ zero_lt_one
  obtain ⟨S, E, I, RT, RP, D, hEqs, hHist, hInit, hD0⟩ :=
    exists_seirtrpdSol_constHistory (β := β) (β 0) (1 / 2) 1 1 3 1 hβ_smooth.continuous
      zero_lt_one (by norm_num) isDelayDensityOn_counterPsi isDelayDensityOn_counterPhi
  refine ⟨β, counterPhi, counterPsi, S, E, I, RT, RP, D,
    hβ_smooth, hβ_pos, continuous_counterPsi, isDelayDensityOn_counterPsi,
    continuous_counterPhi, isDelayDensityOn_counterPhi, hEqs, hHist, hInit, hD0, ?_⟩
  intro hS_sm
  have hI_sm : IsIncreasinglySmooth 2 I := counterexample_isIncreasinglySmooth_I_of_S hEqs hS_sm
  have hI_not_diff : ¬ DifferentiableAt ℝ I 0 :=
    counterexample_not_differentiableAt_I_zero hEqs hHist
  have hI1 : ContDiffOn ℝ 1 I (Ioi 0) :=
    (contDiffOn_one_S_I_Ioi_zero hβ_smooth zero_lt_one (by norm_num)
      isDelayDensityOn_counterPsi isDelayDensityOn_counterPhi hEqs).2.1
  have hS4 : ContDiffOn ℝ 4 S (Ioi 6) := by
    convert hS_sm.contDiffOn 3 using 2
    norm_num
  have hI4 : ContDiffOn ℝ 4 I (Ioi 6) := by
    convert hI_sm.contDiffOn 3 using 2
    norm_num
  let F : ℝ → ℝ := fun t ↦ ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * counterPhi ρ
  have hF_eq : EqOn F (fun t ↦ 2 * (deriv S t + I t * S t)) (Ioi 6) := by
    intro t ht
    have ht0 : 0 < t := lt_trans (by norm_num) ht
    have hSd := (hEqs.hasDerivAt_S ht0).deriv
    dsimp only [β] at hSd
    dsimp only [F]
    linarith
  have hdS3 : ContDiffOn ℝ 3 (deriv S) (Ioi 6) :=
    hS4.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hIS3 : ContDiffOn ℝ 3 (fun t ↦ I t * S t) (Ioi 6) :=
    (hI4.mul hS4).of_le (by norm_num)
  have hF3 : ContDiffOn ℝ 3 F (Ioi 6) :=
    (contDiffOn_const.mul (hdS3.add hIS3)).congr hF_eq
  have hdF2 : ContDiffOn ℝ 2 (deriv F) (Ioi 6) :=
    hF3.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hddF1 : ContDiffOn ℝ 1 (deriv (deriv F)) (Ioi 6) :=
    hdF2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hddF_diff7 : DifferentiableAt ℝ (deriv (deriv F)) 7 :=
    (hddF1.differentiableOn one_ne_zero 7 (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds (by norm_num))
  have hI_diff4 : DifferentiableAt ℝ I 4 :=
    (hI1.differentiableOn one_ne_zero 4 (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds (by norm_num))
  have hI_diff2 : DifferentiableAt ℝ I 2 :=
    (hI1.differentiableOn one_ne_zero 2 (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds (by norm_num))
  have hI3_diff7 : DifferentiableAt ℝ (fun t ↦ I (t - 3)) 7 := by
    have hsub : DifferentiableAt ℝ (fun t : ℝ ↦ t - 3) 7 := differentiableAt_id.sub_const 3
    have hcomp := DifferentiableAt.comp (x := 7) (by simpa [show (7 : ℝ) - 3 = 4 by norm_num]
      using hI_diff4) hsub
    exact hcomp
  have hI5_diff7 : DifferentiableAt ℝ (fun t ↦ I (t - 5)) 7 := by
    have hsub : DifferentiableAt ℝ (fun t : ℝ ↦ t - 5) 7 := differentiableAt_id.sub_const 5
    have hcomp := DifferentiableAt.comp (x := 7) (by simpa [show (7 : ℝ) - 5 = 2 by norm_num]
      using hI_diff2) hsub
    exact hcomp
  have hsub_eq : (fun t ↦ I (t - 7)) =
      fun t ↦ 4 * deriv (deriv F) t - I (t - 3) + 2 * I (t - 5) := by
    ext t
    have h2 := counterexample_second_deriv_integral hEqs.continuous_I t
    dsimp only [F]
    linarith
  have hI7_diff7 : DifferentiableAt ℝ (fun t ↦ I (t - 7)) 7 := by
    rw [hsub_eq]
    exact (((hddF_diff7.const_mul 4).sub hI3_diff7).add (hI5_diff7.const_mul 2))
  have hI_diff0 : DifferentiableAt ℝ I 0 := by
    have hadd : DifferentiableAt ℝ (fun x : ℝ ↦ x + 7) 0 := differentiableAt_id.add_const 7
    have hI7_at : DifferentiableAt ℝ (fun t ↦ I (t - 7)) (0 + 7) := by
      simpa using hI7_diff7
    have hcomp := hI7_at.comp 0 hadd
    simpa only [Function.comp_def, add_sub_cancel_right] using hcomp
  exact hI_not_diff hI_diff0

/-- Negation of the universal claim that every solution to System 1 with smooth positive contact
rate, compactly supported delay densities on $[\theta, L]$ and $[\varepsilon, M]$, and strictly
positive interior parameters has $L$-increasingly smooth susceptible compartment $S$. -/
theorem not_forall_L_increasinglySmooth :
    ¬ ∀ (β Φ Ψ : ℝ → ℝ) (θ L ε M p γ μ cS cI : ℝ) (S E I RT RP D : ℝ → ℝ),
        ContDiff ℝ ∞ β → (∀ t, 0 < β t) → 0 < θ → θ < L → 0 < ε → ε < M →
        Continuous Ψ → IsDelayDensityOn θ L Ψ →
        Continuous Φ → IsDelayDensityOn ε M Φ →
        0 < p → p < 1 → 0 < γ → 0 < μ → 0 < cS → 0 < cI →
        IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D →
        HasSEIRTRPDHistory cS cI S I →
        HasSEIRTRPDInit (β 0) θ L ε M p γ cS cI Φ Ψ E RT RP →
        D 0 = 0 →
        IsIncreasinglySmooth L S := by
  intro hall
  obtain ⟨β, Φ, Ψ, S, E, I, RT, RP, D, hβ_smooth, hβ_pos, hΨ_cont, hΨ, hΦ_cont, hΦ,
      hEqs, hHist, hInit, hD0, hnot⟩ := not_always_L_increasinglySmooth
  exact hnot (hall β Φ Ψ 1 2 3 7 (1 / 2) 1 1 3 1 S E I RT RP D
    hβ_smooth hβ_pos zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    hΨ_cont hΨ hΦ_cont hΦ (by norm_num) (by norm_num) zero_lt_one zero_lt_one
    (by norm_num) zero_lt_one hEqs hHist hInit hD0)

end Papers.arxiv_2511_11246
