module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence rates for an inexact linearized ADMM for nonsmooth nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.01060v1, https://arxiv.org/abs/2503.01060v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2503_01060.KLFiniteLength

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Kurdyka–Łojasiewicz and Łojasiewicz Convergence Rates for iL-ADMM (`arXiv:2503.01060v1`)

Formalizes Section 4.3, Lemma 11 (`main_result2`) and Theorem 3 (`corollary`), of
`arXiv:2503.01060v1` (`revision1.tex`), under standard Lean axioms.
See `README.md#formalization-notes` for the Theorem 3 repairs.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped Topology RealInnerProductSpace

public section

/-! ### Public Rate Constant API -/

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

/-- Effective Łojasiewicz energy-decay constant
`c̄ = ubarGamma β₀ θ₀ / (4 * dualCouplingFactor θMax Lh κ σ * (2c + θMax + D_S)² * c_kl²)`. -/
noncomputable def lojasiewiczRateConst (β₀ θ₀ βMax θMax α ρ σ Lh κ MF Lψ D_S c_kl : ℝ) : ℝ :=
  ubarGamma β₀ θ₀ / (4 * dualCouplingFactor θMax Lh κ σ *
    (2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) ^ 2 * c_kl ^ 2)

/-- Definitional unfolding of `lojasiewiczRateConst`. -/
theorem lojasiewiczRateConst_def (β₀ θ₀ βMax θMax α ρ σ Lh κ MF Lψ D_S c_kl : ℝ) :
    P.lojasiewiczRateConst β₀ θ₀ βMax θMax α ρ σ Lh κ MF Lψ D_S c_kl =
      ubarGamma β₀ θ₀ / (4 * dualCouplingFactor θMax Lh κ σ *
        (2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) ^ 2 * c_kl ^ 2) := by rfl

/-- Strict positivity of `lojasiewiczRateConst` under standing algorithm and problem bounds. -/
theorem lojasiewiczRateConst_pos {β₀ θ₀ βMax θMax α ρ σ Lh κ MF Lψ D_S c_kl : ℝ}
    (hβ₀ : 0 < β₀) (hθ₀ : 0 < θ₀) (hα : 0 < α) (hρ : 0 < ρ) (hLh : 0 < Lh)
    (hβ_le : β₀ ≤ βMax) (hθ_le : θ₀ ≤ θMax) (hLψ : 0 ≤ Lψ) (hDS : 0 ≤ D_S) (hc_kl : 0 < c_kl) :
    0 < P.lojasiewiczRateConst β₀ θ₀ βMax θMax α ρ σ Lh κ MF Lψ D_S c_kl := by
  rw [lojasiewiczRateConst_def, subdiffBoundConst_def]
  have := ubarGamma_pos hβ₀ hθ₀; have := dualCouplingFactor_pos θMax Lh κ σ
  have := hβ₀.trans_le hβ_le; have := hθ₀.trans_le hθ_le; positivity

/-- Exact Theorem 3 (`corollary`) Łojasiewicz energy-decay constant under Remark 1's `L_ψ`
formula `psiLipConst` and `c_kl ≤ 1` (covering `φ(s) = s^(1-ν)` where `c_kl = 1 - ν ≤ 1`):
`c̄ = ubarGamma β₀ θ₀ / (4 * (2c + θMax + D_S)²)` without any extra `dualCouplingFactor`. -/
noncomputable def lojasiewiczRateConstExact (β₀ θ₀ βMax θMax α ρ MF Lh Lψ D_S : ℝ) : ℝ :=
  ubarGamma β₀ θ₀ / (4 * (2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) ^ 2)

/-- Definitional unfolding of `lojasiewiczRateConstExact`. -/
theorem lojasiewiczRateConstExact_def (β₀ θ₀ βMax θMax α ρ MF Lh Lψ D_S : ℝ) :
    P.lojasiewiczRateConstExact β₀ θ₀ βMax θMax α ρ MF Lh Lψ D_S =
      ubarGamma β₀ θ₀ /
        (4 * (2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S) ^ 2) := by rfl

/-- Strict positivity of `lojasiewiczRateConstExact`. -/
theorem lojasiewiczRateConstExact_pos {β₀ θ₀ βMax θMax α ρ MF Lh Lψ D_S : ℝ}
    (hβ₀ : 0 < β₀) (hθ₀ : 0 < θ₀) (hα : 0 < α) (hρ : 0 < ρ) (hLh : 0 < Lh)
    (hβ_le : β₀ ≤ βMax) (hθ_le : θ₀ ≤ θMax) (hLψ : 0 ≤ Lψ) (hDS : 0 ≤ D_S) :
    0 < P.lojasiewiczRateConstExact β₀ θ₀ βMax θMax α ρ MF Lh Lψ D_S := by
  rw [lojasiewiczRateConstExact_def, subdiffBoundConst_def]
  have := ubarGamma_pos hβ₀ hθ₀
  have := hβ₀.trans_le hβ_le; have := hθ₀.trans_le hθ_le; positivity

end ConstrainedOptProblem

/-! ### Private Continuity, Telescoping, and Pure-Real Energy-Rate Helpers -/

private lemma continuous_pdX {n p m : ℕ} : Continuous (pdX (n := n) (p := p) (m := m)) :=
  continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous

private lemma continuous_pdY {n p m : ℕ} : Continuous (pdY (n := n) (p := p) (m := m)) :=
  Metric.continuous_iff.2 fun _ ε hε ↦ ⟨ε, hε, fun _ h ↦ by
    rw [dist_eq_norm, ← pdY_sub]; exact (norm_pdY_le _).trans_lt (by rwa [← dist_eq_norm])⟩

private lemma tendsto_lyapMk_seq {n p m : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin p)} {lam : ℕ → EuclideanSpace ℝ (Fin m)} {θ : ℕ → ℝ}
    {zStar : PrimalDualSpace n p m} {γStar : ℝ}
    (hz : Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop (𝓝 zStar))
    (hθ : Tendsto (fun k ↦ θ (k + 1) / 4) atTop (𝓝 γStar)) :
    Tendsto (fun j ↦ lyapMk (pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1))) (y j) (θ (j + 1) / 4))
      atTop (𝓝 (lyapMk zStar (pdY zStar) γStar)) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalDualSpace n p m) _).symm.continuous.tendsto
    _).comp ((hz.comp (tendsto_add_atTop_nat 1)).prodMk_nhds (((WithLp.prodContinuousLinearEquiv 2
    ℝ (EuclideanSpace ℝ (Fin p)) ℝ).symm.continuous.tendsto _).comp
    (((continuous_pdY.tendsto zStar).comp hz).prodMk_nhds hθ)))

private lemma exists_diam_bound_of_isCompact {p : ℕ} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    (hSy : IsCompact Sy) : ∃ D_S ≥ (0 : ℝ), ∀ y ∈ Sy, ∀ y' ∈ Sy, ‖y - y'‖ ≤ D_S :=
  let ⟨R, _, hbd⟩ := hSy.isBounded.exists_pos_norm_le
  ⟨2 * R, by linarith, fun y hy y' hy' ↦ by linarith [norm_sub_le y y', hbd y hy, hbd y' hy']⟩

private lemma sum_range_sub_eq (f : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, (f i - f (i + 1)) = f 0 - f K := by
  induction K with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma step_sum_le_two_norm {n p m : ℕ} (dx : EuclideanSpace ℝ (Fin n))
    (dy : EuclideanSpace ℝ (Fin p)) (dl : EuclideanSpace ℝ (Fin m)) :
    ‖dx‖ + ‖dy‖ + ‖dl‖ ≤ 2 * ‖pdMk dx dy dl‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2; rw [mul_pow, norm_pdMk_sq]
  nlinarith [sq_nonneg (‖dx‖ - ‖dy‖), sq_nonneg (‖dy‖ - ‖dl‖), sq_nonneg (‖dl‖ - ‖dx‖),
    sq_nonneg ‖dx‖, sq_nonneg ‖dy‖, sq_nonneg ‖dl‖]

private lemma lojasiewicz_sublinear_step_bound {ν cBar E₀ a b : ℝ} (hν : ν ∈ Ioo (1 / 2) 1)
    (hcBar : 0 < cBar) (ha : 0 < a) (hab : a ≤ b) (hbE : b ≤ E₀)
    (hrec : cBar * a ^ (2 * ν) ≤ b - a) :
    min (cBar * (2 * ν - 1) / 2) ((2 ^ ((2 * ν - 1) / (2 * ν)) - 1) * E₀ ^ (1 - 2 * ν)) ≤
      a ^ (1 - 2 * ν) - b ^ (1 - 2 * ν) := by
  have h2ν1 : 0 < 2 * ν - 1 := by linarith [hν.1]
  have hb_pos : 0 < b := ha.trans_le hab
  by_cases hratio : a ^ (-2 * ν) ≤ 2 * b ^ (-2 * ν)
  · have ha_lt_b : a < b := by linarith [mul_pos hcBar (Real.rpow_pos_of_pos ha (2 * ν))]
    have hf : ∀ s ∈ Icc a b, HasDerivAt (fun s : ℝ ↦ s ^ (1 - 2 * ν))
        ((1 - 2 * ν) * s ^ (-2 * ν)) s := fun s hs ↦ by
      simpa [show (1 - 2 * ν) - 1 = -2 * ν by ring] using
        Real.hasDerivAt_rpow_const (x := s) (p := 1 - 2 * ν) (Or.inl (ha.trans_le hs.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun s : ℝ ↦ s ^ (1 - 2 * ν)) ha_lt_b
      (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    have h1 : (1 - 2 * ν) * ξ ^ (-2 * ν) * (b - a) = b ^ (1 - 2 * ν) - a ^ (1 - 2 * ν) := by
      rw [← (hf ξ (Ioo_subset_Icc_self hξ)).deriv, hslope, div_mul_cancel₀ _ (by linarith)]
    have h12 : 1 / 2 ≤ b ^ (-2 * ν) * a ^ (2 * ν) := by
      have hm := mul_le_mul_of_nonneg_right hratio (Real.rpow_pos_of_pos ha (2 * ν)).le
      rw [← Real.rpow_add ha, show -2 * ν + 2 * ν = 0 by ring, Real.rpow_zero, mul_assoc] at hm
      linarith
    exact (min_le_left _ _).trans (by
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (ha.trans hξ.1)
          hξ.2.le (by linarith : -2 * ν ≤ 0)) h2ν1.le) hrec (by positivity)
          (mul_nonneg h2ν1.le (Real.rpow_nonneg (ha.trans hξ.1).le _)),
        mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ (2 * ν - 1) * cBar),
        show (2 * ν - 1) * cBar * (b ^ (-2 * ν) * a ^ (2 * ν)) =
          (2 * ν - 1) * b ^ (-2 * ν) * (cBar * a ^ (2 * ν)) by ring])
  · push Not at hratio; have hp : 0 < (2 * ν - 1) / (2 * ν) := div_pos h2ν1 (by linarith [hν.1])
    have hpow := Real.rpow_lt_rpow (by positivity : 0 ≤ 2 * b ^ (-2 * ν)) hratio hp
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hb_pos.le _), ← Real.rpow_mul hb_pos.le,
      ← Real.rpow_mul ha.le, show (-2 * ν) * ((2 * ν - 1) / (2 * ν)) = 1 - 2 * ν by
        field_simp [show ν ≠ 0 by linarith [hν.1]]; ring] at hpow
    exact (min_le_right _ _).trans (by
      have hm := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb_pos hbE
        (by linarith : 1 - 2 * ν ≤ 0)) (sub_nonneg.2 (Real.one_lt_rpow (x := 2) (by norm_num)
          hp).le)
      linarith [hm, show (2 ^ ((2 * ν - 1) / (2 * ν)) - 1) * b ^ (1 - 2 * ν) =
        2 ^ ((2 * ν - 1) / (2 * ν)) * b ^ (1 - 2 * ν) - b ^ (1 - 2 * ν) by ring])

private lemma geom_decay_of_lojasiewicz_rec {E : ℕ → ℝ} {k₁ : ℕ} {cBar ν : ℝ}
    (hcBar : 0 < cBar) (hν : ν ∈ Ioc 0 (1 / 2)) (hE_pos : ∀ i ≥ k₁, 0 < E i)
    (hE_anti : ∀ {a b}, k₁ ≤ a → a ≤ b → E b ≤ E a)
    (hrec : ∀ i ≥ k₁, cBar * (E (i + 1)) ^ (2 * ν) ≤ E i - E (i + 1)) (t : ℕ) :
    E (k₁ + t) ≤ E k₁ / (1 + cBar * (E k₁) ^ (2 * ν - 1)) ^ t := by
  set q := 1 + cBar * (E k₁) ^ (2 * ν - 1); have hq : 0 < q := by positivity [hE_pos k₁ le_rfl]
  induction t with | zero => simp | succ t ih =>
    have hEi1 := hE_pos (k₁ + t + 1) (by omega)
    have hmul := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hEi1 (hE_anti le_rfl (by omega))
        (by linarith [hν.2] : 2 * ν - 1 ≤ 0)) hcBar.le) hEi1.le).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add_one hEi1.ne', sub_add_cancel])
    rw [show k₁ + (t + 1) = k₁ + t + 1 by omega]
    exact ((le_div_iff₀ hq).2 (by dsimp [q]; linarith [hrec (k₁ + t) (by omega)])).trans
      ((div_le_div_of_nonneg_right ih hq.le).trans_eq (by rw [div_div, pow_succ]))

private lemma poly_decay_of_lojasiewicz_rec {E : ℕ → ℝ} {k₁ : ℕ} {cBar ν : ℝ}
    (hcBar : 0 < cBar) (hν : ν ∈ Ioo (1 / 2) 1) (hE_pos : ∀ i ≥ k₁, 0 < E i)
    (hE_anti : ∀ {a b}, k₁ ≤ a → a ≤ b → E b ≤ E a)
    (hrec : ∀ i ≥ k₁, cBar * (E (i + 1)) ^ (2 * ν) ≤ E i - E (i + 1)) :
    ∃ μ > (0 : ℝ), ∀ t : ℕ, (E (k₁ + t)) ^ (1 - ν) ≤
      (1 / (μ * (t : ℝ) + (E k₁) ^ (1 - 2 * ν))) ^ ((1 - ν) / (2 * ν - 1)) := by
  have hEk1 := hE_pos k₁ le_rfl; have h2ν1 : 0 < 2 * ν - 1 := by linarith [hν.1]
  set μ := min (cBar * (2 * ν - 1) / 2) ((2 ^ ((2 * ν - 1) / (2 * ν)) - 1) * (E k₁) ^ (1 - 2 * ν))
  have hμ : 0 < μ := lt_min (by positivity) (mul_pos (sub_pos.2 (Real.one_lt_rpow (by norm_num)
    (div_pos h2ν1 (by linarith [hν.1] : 0 < 2 * ν)))) (Real.rpow_pos_of_pos hEk1 _))
  refine ⟨μ, hμ, fun t ↦ ?_⟩
  have hsublin : ∀ n : ℕ, μ * (n : ℝ) + (E k₁) ^ (1 - 2 * ν) ≤ (E (k₁ + n)) ^ (1 - 2 * ν) :=
    fun n ↦ by induction n with | zero => simp | succ n ih =>
      have hst := lojasiewicz_sublinear_step_bound hν hcBar (hE_pos _ (by omega))
        (hE_anti (by omega) (by omega)) (hE_anti le_rfl (by omega)) (hrec (k₁ + n) (by omega))
      rw [Nat.cast_add, Nat.cast_one, show k₁ + (n + 1) = k₁ + n + 1 by omega]; linarith
  have hEt := hE_pos _ (by omega : k₁ ≤ k₁ + t)
  have hinv : (E (k₁ + t)) ^ (2 * ν - 1) ≤ 1 / (μ * (t : ℝ) + (E k₁) ^ (1 - 2 * ν)) := by
    rw [show 2 * ν - 1 = -(1 - 2 * ν) by ring, Real.rpow_neg hEt.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (hsublin t)
  simpa only [← Real.rpow_mul hEt.le, mul_div_cancel₀ _ h2ν1.ne'] using Real.rpow_le_rpow
    (Real.rpow_nonneg hEt.le _) hinv (div_pos (by linarith [hν.2] : 0 < 1 - ν) h2ν1).le

/-! ### Private Shared `ConstrainedOptProblem` KL & Łojasiewicz Engine -/

namespace ConstrainedOptProblem

section SharedEngine

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m) {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
  {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
  {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
  {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)} {β θ : ℕ → ℝ}
  {lam : ℕ → EuclideanSpace ℝ (Fin m)} (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
  (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF) (hxS : ∀ k, x k ∈ Sx)
  (hyS : ∀ k, y k ∈ Sy) (hlam_bdd : ∃ B, ∀ k, ‖lam k‖ ≤ B)
  (hlips : HasLipschitzNormalCone P.Y NBar κ) (hNBar_mem : ∀ k, -gradient P.h (y k) -
    matrixCLM P.G.transpose (lam (k + 1)) - θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
  (htrans : P.HasUniformTransversality Sy σ) (hρ : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ)

include hseq hsmooth hxS hyS hlam_bdd in
private lemma exists_smooth_lip_diam_bounds (hF_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.F x') :
    ∃ MF Lψ D_S : ℝ, 0 ≤ MF ∧ 0 ≤ Lψ ∧ 0 ≤ D_S ∧ (∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF) ∧
      (∀ k, ‖P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) - P.gradXPsiRho ρ (x k)
        (y k) (lam k)‖ ≤ Lψ * ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k)
        (lam k)‖) ∧ (∀ y' ∈ Sy, ∀ y'' ∈ Sy, ‖y' - y''‖ ≤ D_S) := by
  obtain ⟨B, hB⟩ := hlam_bdd
  obtain ⟨_, _, MF, _, _, hMF⟩ := P.exists_grad_bounds_of_smoothAssump hsmooth
  obtain ⟨Lψ, hLψ, hψ⟩ := P.exists_gradXPsiRho_lip_on_compact ρ hseq.rho_pos.le hsmooth
    hF_diff hMF ((norm_nonneg (lam 0)).trans (hB 0))
  obtain ⟨D_S, hDS_nn, hDS⟩ := exists_diam_bound_of_isCompact hsmooth.compact_Sy
  exact ⟨MF, Lψ, D_S, (norm_nonneg _).trans (hMF (x 0) (hxS 0)), hLψ, hDS_nn,
    fun l ↦ hMF _ (hxS l), fun l ↦ hψ _ (hxS (l + 1)) _ (hxS l) _ (hyS (l + 1)) _ (hyS l) _
      (by simpa [dist_zero_right] using hB _) _ (by simpa [dist_zero_right] using hB _), hDS⟩

section CoreDescent
include hseq hsmooth hyS hlips hNBar_mem htrans hρ

private lemma step_sum_le_sqrt_energy {PStar : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hP_ge : PStar ≤ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4)) :
    ‖x k - x (k - 1)‖ + ‖y k - y (k - 1)‖ + ‖lam k - lam (k - 1)‖ ≤ 8 * Real.sqrt
      (dualCouplingFactor θMax Lh κ σ / ubarGamma β₀ θ₀) * Real.sqrt (P.lyapunovReal ρ
        (x (k - 1)) (y (k - 1)) (lam (k - 1)) (y (k - 2)) (θ (k - 1) / 4) - PStar) := by
  have hdec := P.lyapunov_decrease_step_norm_sq hseq hsmooth hyS hlips hNBar_mem htrans hρ
    (by omega : 1 ≤ k - 1)
  rw [show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega] at hdec
  set dz := pdMk (x k) (y k) (lam k) - pdMk (x (k - 1)) (y (k - 1)) (lam (k - 1))
  set dc := dualCouplingFactor θMax Lh κ σ; set ug := ubarGamma β₀ θ₀
  have hub := ubarGamma_pos hseq.beta0_pos hseq.theta0_pos
  have hdc := dualCouplingFactor_pos θMax Lh κ σ
  have hdz_sq := mul_le_mul_of_nonneg_left (show ug / (16 * dc) * ‖dz‖ ^ 2 ≤ P.lyapunovReal ρ
    (x (k - 1)) (y (k - 1)) (lam (k - 1)) (y (k - 2)) (θ (k - 1) / 4) - PStar by linarith)
    (by positivity : 0 ≤ 16 * (dc / ug))
  rw [← mul_assoc, show 16 * (dc / ug) * (ug / (16 * dc)) = 1 by dsimp [dc, ug]; field_simp
    [hub.ne', hdc.ne'], one_mul] at hdz_sq
  have hdz_le := (Real.le_sqrt_of_sq_le hdz_sq).trans_eq (by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have htwo := step_sum_le_two_norm (x k - x (k - 1)) (y k - y (k - 1)) (lam k - lam (k - 1))
  rw [← pdMk_sub_pdMk] at htwo; linarith

private lemma eventually_eq_of_exists_lyapunovReal_eq {PStar : ℝ}
    (hP_anti : Antitone fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k)
      (θ (k + 1) / 4)) (hP_ge : ∀ k, PStar ≤ P.lyapunovReal ρ (x (k + 1)) (y (k + 1))
      (lam (k + 1)) (y k) (θ (k + 1) / 4)) (hcase1 : ∃ K : ℕ, P.lyapunovReal ρ (x (K + 1))
      (y (K + 1)) (lam (K + 1)) (y K) (θ (K + 1) / 4) = PStar) :
    ∃ K : ℕ, ∃ zStar : PrimalDualSpace n p m, 1 ≤ K ∧ Tendsto (fun k ↦ pdMk (x k) (y k) (lam k))
      atTop (𝓝 zStar) ∧ (∀ k ≥ K, P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k)
      (θ (k + 1) / 4) = PStar) ∧ ∀ k ≥ K, pdMk (x k) (y k) (lam k) = zStar := by
  set zSeq := fun k ↦ pdMk (x k) (y k) (lam k); obtain ⟨K, hPK⟩ := hcase1
  set PSeq := fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4)
  have hP_const : ∀ m ≥ K, PSeq m = PStar := fun m hm ↦ le_antisymm (hPK ▸ hP_anti hm) (hP_ge m)
  have hz_step : ∀ l ≥ K + 1, zSeq (l + 1) = zSeq l := fun l hl ↦ by
    have hdec := P.lyapunov_decrease_step_norm_sq hseq hsmooth hyS hlips hNBar_mem htrans hρ
      (by omega : 1 ≤ l)
    have hP1 : P.lyapunovReal ρ (x l) (y l) (lam l) (y (l - 1)) (θ l / 4) = PStar := by
      simpa only [PSeq, Nat.sub_add_cancel (by omega : 1 ≤ l)] using hP_const (l - 1) (by omega)
    change PSeq l - _ ≤ _ at hdec; rw [hP_const l (by omega), hP1, sub_self] at hdec
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by
      nlinarith [sq_nonneg ‖zSeq (l + 1) - zSeq l‖, div_pos (ubarGamma_pos hseq.beta0_pos
        hseq.theta0_pos) (mul_pos (by norm_num : (0 : ℝ) < 16)
          (dualCouplingFactor_pos θMax Lh κ σ))])))
  have hzk : ∀ m ≥ K + 1, zSeq m = zSeq (K + 1) :=
    fun m hm ↦ Nat.le_induction rfl (fun k hk ih ↦ by rw [hz_step k hk, ih]) m hm
  exact ⟨K + 1, zSeq (K + 1), by omega, tendsto_const_nhds.congr' (eventually_atTop.2
    ⟨K + 1, fun m hm ↦ (hzk m hm).symm⟩), fun k hk ↦ hP_const k (by omega), hzk⟩

private lemma lojasiewicz_energy_recurrence {MF Lψ D_S : ℝ}
    (hf_diff : ∀ k, ContDiffAt ℝ 1 P.f (x k)) (hh_diff : ∀ k, ContDiffAt ℝ 1 P.h (y k))
    (hF_diff : ∀ k, ContDiffAt ℝ 1 P.F (x k)) (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF)
    (hψ_lip : ∀ k, ‖P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) - P.gradXPsiRho ρ (x k)
      (y k) (lam k)‖ ≤ Lψ * ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) - pdMk (x k) (y k)
      (lam k)‖) (hLψ : 0 ≤ Lψ) (hDS : ∀ y' ∈ Sy, ∀ y'' ∈ Sy, ‖y' - y''‖ ≤ D_S)
    {U : Set (LyapunovSpace n p m)} {PStar τ c_kl ν : ℝ} (hc_kl : 0 < c_kl) (hν : ν ∈ Ico 0 1)
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ) U PStar τ
      (TauCeti.lojasiewiczProfile c_kl ν)) {j : ℕ} (hj : 1 ≤ j)
    (hu_mem : lyapMk (pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1))) (y j) (θ (j + 1) / 4) ∈ U)
    (hE_pos : 0 < P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4) -
      PStar) (hE_lt : P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4)
      - PStar < τ) : P.lojasiewiczRateConst β₀ θ₀ βMax θMax α ρ σ Lh κ MF Lψ D_S c_kl *
      (P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4) - PStar) ^
        (2 * ν) ≤ (P.lyapunovReal ρ (x j) (y j) (lam j) (y (j - 1)) (θ j / 4) - PStar) -
      (P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4) - PStar) := by
  set u := lyapMk (pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1))) (y j) (θ (j + 1) / 4)
  set Pj := P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4)
  set M := 2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S
  obtain ⟨p, hp_mem, _, hdec⟩ := P.lyapunov_decrease_subdiff_sq hseq hsmooth hyS hlips hNBar_mem
    htrans hρ hf_diff hh_diff hF_diff hMF hψ_lip hLψ hDS hj
  have hu_val : P.lyapunovFun ρ u = (Pj : EReal) := P.lyapunovFun_eq_coe_lyapunovReal ρ
    (lam (j + 1)) (y j) (θ (j + 1) / 4) (hseq.mem_dom (j + 1)) (hseq.mem_Y (j + 1))
  have h1 := hkl.2 u hu_mem (hu_val ▸ EReal.coe_ne_bot _) (hu_val ▸ EReal.coe_ne_top _)
    (by rw [hu_val, EReal.toReal_coe]; exact ⟨by linarith, by linarith⟩) (innerSL ℝ p)
    ((VariationalAnalysis.mem_innerLimitingSubdiff_iff).1 hp_mem)
  rw [hu_val, EReal.toReal_coe, innerSL_apply_norm, TauCeti.deriv_lojasiewiczProfile hν.2 hE_pos]
    at h1
  have hsq : (Pj - PStar) ^ (2 * ν) ≤ c_kl ^ 2 * ‖p‖ ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hE_pos.le ν)
    rw [mul_one, ← mul_assoc, mul_left_comm _ c_kl, ← Real.rpow_add hE_pos, add_neg_cancel,
      Real.rpow_zero, mul_one] at hp
    have h := sq_le_sq' (by linarith [Real.rpow_nonneg hE_pos.le ν, hc_kl.le, norm_nonneg p]) hp
    rwa [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hE_pos.le, Nat.cast_ofNat,
      mul_comm ν 2] at h
  have := ubarGamma_pos hseq.beta0_pos hseq.theta0_pos; have := dualCouplingFactor_pos θMax Lh κ σ
  have hmul : ubarGamma β₀ θ₀ / (4 * dualCouplingFactor θMax Lh κ σ * M ^ 2 * c_kl ^ 2) *
      (Pj - PStar) ^ (2 * ν) ≤
      ubarGamma β₀ θ₀ / (4 * dualCouplingFactor θMax Lh κ σ * M ^ 2) * ‖p‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hc_kl.ne'])
  rw [lojasiewiczRateConst_def]; linarith

private lemma lojasiewicz_energy_recurrence_exact {MF Mw Lψ D_S : ℝ}
    (hxS : ∀ k, x k ∈ Sx) (hf_diff : ∀ k, ContDiffAt ℝ 1 P.f (x k))
    (hh_diff : ∀ k, ContDiffAt ℝ 1 P.h (y k)) (hF_diff : ∀ k, ContDiffAt ℝ 1 P.F (x k))
    (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF)
    (hF_lip : ∀ k, ‖P.F (x (k + 1)) - P.F (x k)‖ ≤ MF * ‖x (k + 1) - x k‖)
    (hMw : ∀ k, ‖lam k + ρ • P.residual (x k) (y k)‖ ≤ Mw)
    (hLψ : P.psiLipConst Lf LF MF Mw ρ ≤ Lψ) (hDS : ∀ y' ∈ Sy, ∀ y'' ∈ Sy, ‖y' - y''‖ ≤ D_S)
    {U : Set (LyapunovSpace n p m)} {PStar τ c_kl ν : ℝ} (hc_kl : 0 < c_kl) (hc_kl_le : c_kl ≤ 1)
    (hν : ν ∈ Ico 0 1) (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ) U PStar τ
      (TauCeti.lojasiewiczProfile c_kl ν)) {j : ℕ} (hj : 1 ≤ j)
    (hu_mem : lyapMk (pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1))) (y j) (θ (j + 1) / 4) ∈ U)
    (hE_pos : 0 < P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4) -
      PStar) (hE_lt : P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4)
      - PStar < τ) : P.lojasiewiczRateConstExact β₀ θ₀ βMax θMax α ρ MF Lh Lψ D_S *
      (P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4) - PStar) ^
        (2 * ν) ≤ (P.lyapunovReal ρ (x j) (y j) (lam j) (y (j - 1)) (θ j / 4) - PStar) -
      (P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4) - PStar) := by
  set u := lyapMk (pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1))) (y j) (θ (j + 1) / 4)
  set Pj := P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j) (θ (j + 1) / 4)
  set M := 2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S
  obtain ⟨p, hp_mem, _, hdec⟩ := P.lyapunov_decrease_subdiff_sq_of_psiLipConst hseq hsmooth hxS hyS
    hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff hMF hF_lip hMw hLψ hDS hj
  have hu_val : P.lyapunovFun ρ u = (Pj : EReal) := P.lyapunovFun_eq_coe_lyapunovReal ρ
    (lam (j + 1)) (y j) (θ (j + 1) / 4) (hseq.mem_dom (j + 1)) (hseq.mem_Y (j + 1))
  have h1 := hkl.2 u hu_mem (hu_val ▸ EReal.coe_ne_bot _) (hu_val ▸ EReal.coe_ne_top _)
    (by rw [hu_val, EReal.toReal_coe]; exact ⟨by linarith, by linarith⟩) (innerSL ℝ p)
    ((VariationalAnalysis.mem_innerLimitingSubdiff_iff).1 hp_mem)
  rw [hu_val, EReal.toReal_coe, innerSL_apply_norm, TauCeti.deriv_lojasiewiczProfile hν.2 hE_pos]
    at h1
  have hsq : (Pj - PStar) ^ (2 * ν) ≤ c_kl ^ 2 * ‖p‖ ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hE_pos.le ν)
    rw [mul_one, ← mul_assoc, mul_left_comm _ c_kl, ← Real.rpow_add hE_pos, add_neg_cancel,
      Real.rpow_zero, mul_one] at hp
    have h := sq_le_sq' (by linarith [Real.rpow_nonneg hE_pos.le ν, hc_kl.le, norm_nonneg p]) hp
    rwa [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hE_pos.le, Nat.cast_ofNat,
      mul_comm ν 2] at h
  have hc1 : c_kl ^ 2 ≤ 1 := by nlinarith
  have hsq1 : (Pj - PStar) ^ (2 * ν) ≤ ‖p‖ ^ 2 :=
    hsq.trans (mul_le_of_le_one_left (sq_nonneg ‖p‖) hc1)
  have := ubarGamma_pos hseq.beta0_pos hseq.theta0_pos
  have hmul := mul_le_mul_of_nonneg_left hsq1 (by positivity : 0 ≤ ubarGamma β₀ θ₀ / (4 * M ^ 2))
  rw [lojasiewiczRateConstExact_def]; linarith

section FullAndPublic

variable (hf_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.f x')
  (hh_diff : ∀ y' ∈ Sy, ContDiffAt ℝ 1 P.h y')
  (hF_diff : ∀ x' ∈ Sx, ContDiffAt ℝ 1 P.F x') (hg_cont : ContinuousOn P.g Sx)

include hxS hlam_bdd hf_diff hh_diff hF_diff hg_cont

private lemma isKKTPoint_of_tendsto_pdMk {zStar : PrimalDualSpace n p m}
    (hz_lim : Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop (𝓝 zStar)) : pdX zStar ∈ Sx ∧
    pdY zStar ∈ Sy ∧ P.IsKKTWith (pdX zStar) (pdY zStar) (pdLam zStar) ∧
    P.IsKKTPoint (pdX zStar) (pdY zStar) :=
  let h := P.isKKTPoint_of_mem_clusterSet_augLag hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem
    htrans hρ hf_diff hh_diff hF_diff hg_cont.lowerSemicontinuousOn (hg_cont _
      (hsmooth.compact_Sx.isClosed.mem_of_tendsto ((continuous_pdX.tendsto zStar).comp hz_lim)
        (Eventually.of_forall hxS)))
    (Optimization.mem_clusterSet_iff.2 hz_lim.mapClusterPt)
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma kl_tail_bound_of_eventually_mem {U : Set (LyapunovSpace n p m)} {PStar τ : ℝ}
    {ψ : ℝ → ℝ} (hP_lim : Tendsto (fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1))
      (y k) (θ (k + 1) / 4)) atTop (𝓝 PStar)) (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn
      (P.lyapunovFun ρ) U PStar τ ψ) (hu_mem : ∀ᶠ j in atTop, lyapMk (pdMk (x (j + 1))
      (y (j + 1)) (lam (j + 1))) (y j) (θ (j + 1) / 4) ∈ U) :
    Antitone (fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4))
      ∧ ∃ zStar : PrimalDualSpace n p m, Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop
      (𝓝 zStar) ∧ pdX zStar ∈ Sx ∧ pdY zStar ∈ Sy ∧ P.IsKKTWith (pdX zStar) (pdY zStar)
      (pdLam zStar) ∧ P.IsKKTPoint (pdX zStar) (pdY zStar) ∧ ∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∃ C > (0 : ℝ),
      ∀ k ≥ k₁, ‖pdMk (x k) (y k) (lam k) - zStar‖ ≤ C * max (ψ (P.lyapunovReal ρ (x k) (y k)
        (lam k) (y (k - 1)) (θ k / 4) - PStar)) (Real.sqrt (P.lyapunovReal ρ (x (k - 1))
        (y (k - 1)) (lam (k - 1)) (y (k - 2)) (θ (k - 1) / 4) - PStar)) := by
  set s := fun l ↦ ‖x (l + 1) - x l‖ + ‖y (l + 1) - y l‖ + ‖lam (l + 1) - lam l‖
  set zSeq := fun k ↦ pdMk (x k) (y k) (lam k)
  set PSeq := fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4)
  set E := fun k ↦ PSeq k - PStar
  obtain ⟨_, _, _, _, PStar', hP_anti, hP_lim', _⟩ := P.exists_lyapunovReal_limit_and_clusterSet
    hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont
  rcases tendsto_nhds_unique hP_lim hP_lim' with rfl
  have hP_ge : ∀ k, PStar ≤ PSeq k :=
    fun k ↦ le_of_tendsto hP_lim (eventually_atTop.2 ⟨k, fun _ hm ↦ hP_anti hm⟩)
  refine ⟨hP_anti, ?_⟩
  by_cases hcase1 : ∃ K : ℕ, PSeq K = PStar
  · obtain ⟨K, zStar, _, hz_lim, hP_const, hzk⟩ := P.eventually_eq_of_exists_lyapunovReal_eq
      hseq hsmooth hyS hlips hNBar_mem htrans hρ hP_anti hP_ge hcase1
    obtain ⟨hx, hy, hw, hp⟩ := P.isKKTPoint_of_tendsto_pdMk hseq hsmooth hxS hyS hlam_bdd hlips
      hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont hz_lim
    refine ⟨zStar, hz_lim, hx, hy, hw, hp, max K 1 + 1, by omega, 1, one_pos, fun k hk ↦ ?_⟩
    have hPk : P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) = PStar := by
      simpa only [PSeq, Nat.sub_add_cancel (by omega : 1 ≤ k)] using hP_const (k - 1) (by omega)
    rw [hzk k (by omega), sub_self, norm_zero, hPk, sub_self, hkl.1.map_zero]; positivity
  · push Not at hcase1
    have hE_pos : ∀ j, 0 < E j := fun j ↦ sub_pos.2 (lt_of_le_of_ne (hP_ge j) (Ne.symm (hcase1 j)))
    obtain ⟨MF, Lψ, D_S, _, _, _, hMF_bd, hψ_lip, hDS⟩ :=
      P.exists_smooth_lip_diam_bounds hseq hsmooth hxS hyS hlam_bdd hF_diff
    have := ubarGamma_pos hseq.beta0_pos hseq.theta0_pos; have := dualCouplingFactor_pos θMax Lh κ σ
    set M := 2 * P.subdiffBoundConst Lψ βMax α ρ MF Lh θMax + θMax + D_S
    have hM_pos : 0 < M := by
      have := hseq.alpha_pos; have := hseq.rho_pos; have := hsmooth.Lh_pos
      have := hseq.beta0_pos.trans_le ((hseq.beta_bounds 0).1.trans (hseq.beta_bounds 0).2)
      have := hseq.theta0_pos.trans_le ((hseq.theta_bounds 0).1.trans (hseq.theta_bounds 0).2)
      dsimp [M]; rw [subdiffBoundConst_def]; positivity
    set A := (32 * dualCouplingFactor θMax Lh κ σ / ubarGamma β₀ θ₀) * (2 * M)
    obtain ⟨K_u, hK_u⟩ := eventually_atTop.1 hu_mem
    obtain ⟨K_tau, hK_tau⟩ := eventually_atTop.1
      ((hP_lim.sub_const PStar).eventually (Iio_mem_nhds (by simpa using hkl.1.eta_pos)))
    let K₀ := max K_u K_tau; let k₁ := max K₀ 1 + 1
    have hs_nn : ∀ l, 0 ≤ s l := fun l ↦ by dsimp [s]; positivity
    have hstep_K₀ : ∀ j ≥ K₀, s (j + 1) ≤ A * (ψ (E j) - ψ (E (j + 1))) + (1 / 2) * s j := by
      intro j hj; have hM_η : M / (2 * M) = 1 / 2 := by field_simp [hM_pos.ne']
      simpa only [s, A, M, hM_η, E] using P.kl_telescoping_step hseq hsmooth hyS hlips hNBar_mem
        htrans hρ (fun l ↦ hf_diff _ (hxS l)) (fun l ↦ hh_diff _ (hyS l))
        (fun l ↦ hF_diff _ (hxS l)) hMF_bd hψ_lip hDS hkl (by positivity : 0 < 2 * M)
        (hK_u j (by omega)) (hE_pos j) (by simpa [PSeq] using hK_tau j (by omega)) (hE_pos _).le
    have hrange_le : ∀ k ≥ k₁, ∀ K : ℕ, ∑ i ∈ Finset.range K, s (k + i) ≤ (2 * A) *
        ψ (E (k - 1)) + s (k - 1) := fun k hk K ↦ by
      have hsum := Finset.sum_le_sum (s := Finset.range K) fun i _ ↦
        hstep_K₀ (k - 1 + i) (by omega)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.add_assoc] at hsum
      rw [sum_range_sub_eq (fun i ↦ ψ (E (k - 1 + i))) K, Nat.add_zero, mul_sub] at hsum
      have h12 := (le_add_of_nonneg_right (a := ∑ i ∈ Finset.range K, s (k - 1 + i))
        (hs_nn (k - 1 + K))).trans_eq (by rw [← Finset.sum_range_succ (fun i ↦ s (k - 1 + i)),
          Finset.sum_range_succ', Nat.add_zero, add_comm])
      simp_rw [show ∀ i, k - 1 + (i + 1) = k + i by intro i; omega] at hsum h12
      linarith [mul_nonneg (by positivity : 0 ≤ A) (hkl.1.nonneg
        ⟨(hE_pos _).le, by simpa [E, PSeq] using hK_tau (k - 1 + K) (by omega)⟩)]
    have hs_sum : Summable s := (summable_nat_add_iff k₁).1 (summable_of_sum_range_le
      (fun _ ↦ hs_nn _) fun K ↦ by simpa only [Nat.add_comm k₁] using hrange_le k₁ le_rfl K)
    obtain ⟨zStar, hz_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (f := zSeq)
      (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun l ↦ by
        dsimp only [zSeq]; rw [dist_eq_norm, norm_sub_rev, pdMk_sub_pdMk]
        exact norm_pdMk_le_add _ _ _) hs_sum))
    obtain ⟨hx, hy, hw, hp⟩ := P.isKKTPoint_of_tendsto_pdMk hseq hsmooth hxS hyS hlam_bdd hlips
      hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont hz_lim
    set K_e := 8 * Real.sqrt (dualCouplingFactor θMax Lh κ σ / ubarGamma β₀ θ₀)
    refine ⟨zStar, hz_lim, hx, hy, hw, hp, k₁, by omega, 2 * A + K_e, by positivity, fun k hk ↦ ?_⟩
    set a := ψ (P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar)
    set b := Real.sqrt (P.lyapunovReal ρ (x (k - 1)) (y (k - 1)) (lam (k - 1)) (y (k - 2))
      (θ (k - 1) / 4) - PStar)
    have hN : ∀ N, ‖zSeq k - zSeq (k + N)‖ ≤ ∑ i ∈ Finset.range N, s (k + i) := fun N ↦ by
      induction N with | zero => simp | succ N ih =>
        have h : ‖zSeq (k + N) - zSeq (k + N + 1)‖ ≤ s (k + N) := by
          dsimp only [zSeq]; rw [norm_sub_rev, pdMk_sub_pdMk]; exact norm_pdMk_le_add _ _ _
        rw [← Nat.add_assoc, Finset.sum_range_succ]
        linarith [norm_sub_le_norm_sub_add_norm_sub (zSeq k) (zSeq (k + N)) (zSeq (k + N + 1))]
    have htail_le : ‖zSeq k - zStar‖ ≤ (2 * A) * a + s (k - 1) := le_of_tendsto
      ((tendsto_const_nhds.sub (hz_lim.comp (tendsto_add_atTop_nat k))).norm)
      (Eventually.of_forall fun N ↦ by
        simpa only [Function.comp_apply, Nat.add_comm N k, E, PSeq,
          Nat.sub_add_cancel (by omega : 1 ≤ k), a] using (hN N).trans (hrange_le k hk N))
    linarith [mul_le_mul_of_nonneg_left (le_max_left a b) (by positivity : 0 ≤ 2 * A),
      mul_le_mul_of_nonneg_left (le_max_right a b) (by positivity : 0 ≤ K_e),
      show s (k - 1) ≤ K_e * b by
        simpa only [s, Nat.sub_add_cancel (by omega : 1 ≤ k), K_e, b] using
          P.step_sum_le_sqrt_energy hseq hsmooth hyS hlips hNBar_mem htrans hρ (by omega : 2 ≤ k)
            (by simpa only [PSeq, Nat.sub_add_cancel (by omega : 1 ≤ k)] using hP_ge (k - 1))]

private def hasKLRateBranches {n p m : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin p)) (lam : ℕ → EuclideanSpace ℝ (Fin m))
    (zStar : PrimalDualSpace n p m) (E : ℕ → ℝ) (cBar ν : ℝ) : Prop :=
  (ν = 0 → ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, pdMk (x k) (y k) (lam k) = zStar) ∧
    (ν ∈ Ioc 0 (1 / 2) →
      (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, pdMk (x k) (y k) (lam k) = zStar) ∨
      (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∀ k ≥ k₁,
        ‖pdMk (x k) (y k) (lam k) - zStar‖ ≤
          C * Real.sqrt (E k₁) /
            Real.sqrt ((1 + cBar * (E k₁) ^ (2 * ν - 1)) ^ (k - k₁)))) ∧
    (ν ∈ Ioo (1 / 2) 1 →
      (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, pdMk (x k) (y k) (lam k) = zStar) ∨
      (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ k > k₁,
        ‖pdMk (x k) (y k) (lam k) - zStar‖ ≤
          C * (1 / (μ * ((k - k₁ : ℕ) : ℝ) + (E k₁) ^ (1 - 2 * ν))) ^
            ((1 - ν) / (2 * ν - 1))))

private lemma lojasiewicz_rates_of_rec_eventually_mem {U : Set (LyapunovSpace n p m)}
    {PStar τ c_kl ν cBar : ℝ} (hP_lim : Tendsto (fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1))
      (lam (k + 1)) (y k) (θ (k + 1) / 4)) atTop (𝓝 PStar))
    (hcBar_pos : 0 < cBar) (hν : ν ∈ Ico 0 1) (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn
      (P.lyapunovFun ρ) U PStar τ (TauCeti.lojasiewiczProfile c_kl ν)) (hu_mem : ∀ᶠ j in atTop,
      lyapMk (pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1))) (y j) (θ (j + 1) / 4) ∈ U)
    (hrec_step : ∀ {j : ℕ}, 1 ≤ j → lyapMk (pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1))) (y j)
      (θ (j + 1) / 4) ∈ U → 0 < P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j)
        (θ (j + 1) / 4) - PStar → P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1)) (y j)
        (θ (j + 1) / 4) - PStar < τ → cBar * (P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1))
        (y j) (θ (j + 1) / 4) - PStar) ^ (2 * ν) ≤ (P.lyapunovReal ρ (x j) (y j) (lam j)
        (y (j - 1)) (θ j / 4) - PStar) - (P.lyapunovReal ρ (x (j + 1)) (y (j + 1)) (lam (j + 1))
        (y j) (θ (j + 1) / 4) - PStar)) :
    let zSeq : ℕ → PrimalDualSpace n p m := fun k ↦ pdMk (x k) (y k) (lam k)
    let E : ℕ → ℝ := fun k ↦ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar
    ∃ zStar : PrimalDualSpace n p m, Tendsto zSeq atTop (𝓝 zStar) ∧ pdX zStar ∈ Sx ∧
      pdY zStar ∈ Sy ∧ P.IsKKTWith (pdX zStar) (pdY zStar) (pdLam zStar) ∧ P.IsKKTPoint
      (pdX zStar) (pdY zStar) ∧ hasKLRateBranches x y lam zStar E cBar ν := by
  dsimp only [hasKLRateBranches]; set zSeq := fun k ↦ pdMk (x k) (y k) (lam k)
  set PSeq := fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4)
  set E := fun k ↦ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar
  obtain ⟨hP_anti, zStar, hz_lim, hx, hy, hw, hp, k₀, _, C₀, hC₀, htail⟩ :=
    P.kl_tail_bound_of_eventually_mem hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem htrans hρ
      hf_diff hh_diff hF_diff hg_cont hP_lim hkl hu_mem
  have hP_ge : ∀ k, PStar ≤ PSeq k :=
    fun k ↦ le_of_tendsto hP_lim (eventually_atTop.2 ⟨k, fun _ hm ↦ hP_anti hm⟩)
  have hE_eq : ∀ {k : ℕ}, 1 ≤ k → E k = PSeq (k - 1) - PStar := fun hk ↦ by
    dsimp only [E, PSeq]; rw [Nat.sub_add_cancel hk]
  have hE_anti : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → E b ≤ E a := fun ha hab ↦ by
    rw [hE_eq ha, hE_eq (ha.trans hab)]; exact sub_le_sub_right (hP_anti (by omega)) PStar
  refine ⟨zStar, hz_lim, hx, hy, hw, hp, ?_⟩
  by_cases hcase1 : ∃ K : ℕ, PSeq K = PStar
  · obtain ⟨K, zStar', hK, hz_lim', _, hzk⟩ := P.eventually_eq_of_exists_lyapunovReal_eq
      hseq hsmooth hyS hlips hNBar_mem htrans hρ hP_anti hP_ge hcase1
    rcases tendsto_nhds_unique hz_lim hz_lim' with rfl
    exact ⟨fun _ ↦ ⟨K, hK, hzk⟩, fun _ ↦ Or.inl ⟨K, hK, hzk⟩, fun _ ↦ Or.inl ⟨K, hK, hzk⟩⟩
  · push Not at hcase1
    have hE_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < E k := fun {k} hk ↦ by
      rw [hE_eq hk]; exact sub_pos.2 (lt_of_le_of_ne (hP_ge (k - 1)) (Ne.symm (hcase1 (k - 1))))
    obtain ⟨K_u, hK_u⟩ := eventually_atTop.1 hu_mem
    have hP0 : Tendsto (fun k ↦ PSeq k - PStar) atTop (𝓝 0) := by simpa using hP_lim.sub_const PStar
    obtain ⟨K_tau, hK_tau⟩ := eventually_atTop.1
      (hP0.eventually (Iio_mem_nhds (lt_min hkl.1.eta_pos one_pos)))
    have hrec : ∀ {i : ℕ}, max K_u K_tau ≤ i → 1 ≤ i →
        cBar * (E (i + 1)) ^ (2 * ν) ≤ E i - E (i + 1) := fun {i} hi₁ hi₂ ↦ by
      simpa only [E, Nat.add_sub_cancel] using hrec_step hi₂ (hK_u _ (by omega))
        (by simpa [E] using hE_pos (by omega : 1 ≤ i + 1))
        (by simpa only [PSeq] using (hK_tau _ (by omega)).trans_le (min_le_left τ 1))
    have hbr1 : ν = 0 → ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, zSeq k = zStar := fun hν0 ↦ by
      obtain ⟨K_c, hK_c⟩ := eventually_atTop.1 (hP0.eventually (Iio_mem_nhds hcBar_pos))
      set j := max (max K_u K_tau) (K_c + 1) + 1
      have hj := hrec (i := j) (by omega) (by omega : 1 ≤ j)
      rw [hν0, mul_zero, Real.rpow_zero, mul_one, hE_eq (by omega : 1 ≤ j)] at hj
      linarith [hK_c (j - 1) (by omega), hE_pos (by omega : 1 ≤ j + 1)]
    set k₁ := max (max K_u (K_tau + 1)) (max k₀ 2); have hEk1_pos := hE_pos (by omega : 1 ≤ k₁)
    have hEk1_le1 : E k₁ ≤ 1 := by
      rw [hE_eq (by omega)]; exact (hK_tau (k₁ - 1) (by omega)).le.trans (min_le_right τ 1)
    set M1 := max (c_kl / (1 - ν)) 1; set C := C₀ * M1
    have hM1 : 1 ≤ M1 := le_max_right _ _; have hC_pos : 0 < C := mul_pos hC₀ (by linarith)
    have hC_step : ∀ k > k₁, ‖zSeq k - zStar‖ ≤
        C * max ((E (k - 1)) ^ (1 - ν)) (Real.sqrt (E (k - 1))) := fun k hk ↦ by
      have hEk := hE_pos (by omega : 1 ≤ k)
      refine (show ‖zSeq k - zStar‖ ≤ C₀ * max (TauCeti.lojasiewiczProfile c_kl ν (E k))
        (Real.sqrt (E (k - 1))) by
          simpa only [E, show k - 1 - 1 = k - 2 by omega] using htail k (by omega)).trans ?_
      rw [mul_assoc]; gcongr
      exact max_le ((TauCeti.lojasiewiczProfile_of_pos hEk).le.trans (mul_le_mul (le_max_left _ _)
        ((Real.rpow_le_rpow hEk.le (hE_anti (by omega) (by omega)) (by linarith [hν.2])).trans
          (le_max_left _ _)) (Real.rpow_nonneg hEk.le _) (by linarith)))
        (by simpa using mul_le_mul hM1 (le_max_right _ _) (Real.sqrt_nonneg _) (by linarith))
    refine ⟨hbr1, fun hν2 ↦ ?_, fun hν3 ↦ ?_⟩
    · set q := 1 + cBar * (E k₁) ^ (2 * ν - 1)
      have hq_pos : 0 < q := by dsimp [q]; positivity
      have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.2 hq_pos
      have hsqE_pos : 0 < Real.sqrt (E k₁) := Real.sqrt_pos.2 hEk1_pos
      set C₂ := max (C * Real.sqrt q) (‖zSeq k₁ - zStar‖ / Real.sqrt (E k₁))
      have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (mul_pos hC_pos hsqq_pos) (le_max_left _ _)
      refine Or.inr ⟨k₁, by omega, hEk1_pos, C₂, hC₂_pos, fun k hk ↦ ?_⟩
      rcases eq_or_lt_of_le hk with rfl | hk_gt
      · rw [Nat.sub_self, pow_zero, Real.sqrt_one, div_one]
        exact (div_mul_cancel₀ ‖zSeq k₁ - zStar‖ hsqE_pos.ne').symm.le.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hsqE_pos.le)
      · have hgt : ‖zSeq k - zStar‖ ≤
            C * Real.sqrt (E k₁) / Real.sqrt (q ^ (k - 1 - k₁)) := by
          refine (hC_step k hk_gt).trans ?_
          rw [max_eq_right ((Real.rpow_le_rpow_of_exponent_ge (hE_pos (by omega)) ((hE_anti
            (by omega) (by omega)).trans hEk1_le1) (by linarith [hν2.2])).trans_eq
            (Real.sqrt_eq_rpow _).symm), mul_div_assoc]; gcongr
          have hgd := geom_decay_of_lojasiewicz_rec (k₁ := k₁) hcBar_pos hν2
            (fun _ hi ↦ hE_pos (by omega)) (fun ha hab ↦ hE_anti (by omega) hab)
            (fun _ hi ↦ hrec (by omega) (by omega)) (k - 1 - k₁)
          rw [show k₁ + (k - 1 - k₁) = k - 1 by omega] at hgd
          exact (Real.sqrt_le_sqrt hgd).trans_eq (Real.sqrt_div hEk1_pos.le _)
        have hdenom : Real.sqrt (q ^ (k - k₁)) =
            Real.sqrt (q ^ (k - 1 - k₁)) * Real.sqrt q := by
          rw [show k - k₁ = (k - 1 - k₁) + 1 by omega, pow_succ,
            Real.sqrt_mul (pow_nonneg hq_pos.le _)]
        have hsq_prev : 0 < Real.sqrt (q ^ (k - 1 - k₁)) := Real.sqrt_pos.2 (pow_pos hq_pos _)
        have heq : C * Real.sqrt (E k₁) / Real.sqrt (q ^ (k - 1 - k₁)) =
            (C * Real.sqrt q) * Real.sqrt (E k₁) / Real.sqrt (q ^ (k - k₁)) := by
          rw [hdenom]; field_simp [hsqq_pos.ne', hsq_prev.ne']
        exact hgt.trans (heq.le.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hsqE_pos.le) (Real.sqrt_nonneg _)))
    · obtain ⟨μ, hμ_pos, hpoly⟩ := poly_decay_of_lojasiewicz_rec (k₁ := k₁) hcBar_pos hν3
        (fun _ hi ↦ hE_pos (by omega)) (fun ha hab ↦ hE_anti (by omega) hab)
        (fun _ hi ↦ hrec (by omega) (by omega))
      set A := (E k₁) ^ (1 - 2 * ν)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hEk1_pos _
      set p := (1 - ν) / (2 * ν - 1)
      have hp_pos : 0 < p := div_pos (by linarith [hν3.2]) (by linarith [hν3.1])
      set r := 1 + μ / A
      have hr_pos : 0 < r := by dsimp [r]; positivity
      set C₃ := C * r ^ p
      have hC₃_pos : 0 < C₃ := mul_pos hC_pos (Real.rpow_pos_of_pos hr_pos _)
      refine Or.inr ⟨k₁, by omega, hEk1_pos, C₃, hC₃_pos, μ, hμ_pos, fun k hk ↦ ?_⟩
      have hgt : ‖zSeq k - zStar‖ ≤
          C * (1 / (μ * ((k - 1 - k₁ : ℕ) : ℝ) + A)) ^ p := by
        refine (hC_step k hk).trans ?_
        rw [max_eq_left ((Real.sqrt_eq_rpow _).trans_le (Real.rpow_le_rpow_of_exponent_ge
          (hE_pos (by omega)) ((hE_anti (by omega) (by omega)).trans hEk1_le1)
          (by linarith [hν3.1])))]; gcongr
        simpa only [show k₁ + (k - 1 - k₁) = k - 1 by omega] using hpoly (k - 1 - k₁)
      set t := ((k - 1 - k₁ : ℕ) : ℝ)
      have hcast : ((k - k₁ : ℕ) : ℝ) = t + 1 := by
        dsimp [t]; exact_mod_cast (show k - k₁ = (k - 1 - k₁) + 1 by omega)
      have hd1_pos : 0 < μ * t + A := by positivity
      have hd2_pos : 0 < μ * ((k - k₁ : ℕ) : ℝ) + A := by rw [hcast]; positivity
      have hden_le : μ * ((k - k₁ : ℕ) : ℝ) + A ≤ r * (μ * t + A) := by
        rw [hcast]; dsimp [r]
        have hdiff : (1 + μ / A) * (μ * t + A) - (μ * (t + 1) + A) = μ ^ 2 * t / A := by
          field_simp [hA_pos.ne']; ring
        have hnn : 0 ≤ μ ^ 2 * t / A := by positivity
        linarith
      have hfrac : 1 / (μ * t + A) ≤ r * (1 / (μ * ((k - k₁ : ℕ) : ℝ) + A)) := by
        rw [mul_one_div, div_le_div_iff₀ hd1_pos hd2_pos, one_mul]; exact hden_le
      have hpow := (Real.rpow_le_rpow (by positivity) hfrac hp_pos.le).trans_eq
        (Real.mul_rpow hr_pos.le (by positivity))
      exact hgt.trans ((mul_le_mul_of_nonneg_left hpow hC_pos.le).trans_eq
        (by dsimp [C₃]; ring))

private lemma lojasiewicz_rates_of_bounds_eventually_mem {MF Lψ D_S : ℝ}
    (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF)
    (hψ_lip : ∀ k, ‖P.gradXPsiRho ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
      P.gradXPsiRho ρ (x k) (y k) (lam k)‖ ≤ Lψ * ‖pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
        pdMk (x k) (y k) (lam k)‖) (hLψ : 0 ≤ Lψ)
    (hDS : ∀ y' ∈ Sy, ∀ y'' ∈ Sy, ‖y' - y''‖ ≤ D_S) {U : Set (LyapunovSpace n p m)}
    {PStar τ c_kl ν : ℝ} (hP_lim : Tendsto (fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1))
      (lam (k + 1)) (y k) (θ (k + 1) / 4)) atTop (𝓝 PStar)) (hc_kl : 0 < c_kl)
    (hν : ν ∈ Ico 0 1) (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ) U PStar τ
      (TauCeti.lojasiewiczProfile c_kl ν)) (hu_mem : ∀ᶠ j in atTop,
      lyapMk (pdMk (x (j + 1)) (y (j + 1)) (lam (j + 1))) (y j) (θ (j + 1) / 4) ∈ U) :
    let zSeq : ℕ → PrimalDualSpace n p m := fun k ↦ pdMk (x k) (y k) (lam k)
    let E : ℕ → ℝ := fun k ↦ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar
    let cBar : ℝ := P.lojasiewiczRateConst β₀ θ₀ βMax θMax α ρ σ Lh κ MF Lψ D_S c_kl
    ∃ zStar : PrimalDualSpace n p m, Tendsto zSeq atTop (𝓝 zStar) ∧ pdX zStar ∈ Sx ∧
      pdY zStar ∈ Sy ∧ P.IsKKTWith (pdX zStar) (pdY zStar) (pdLam zStar) ∧ P.IsKKTPoint
      (pdX zStar) (pdY zStar) ∧ 0 < cBar ∧ hasKLRateBranches x y lam zStar E cBar ν := by
  have hcBar_pos : 0 < P.lojasiewiczRateConst β₀ θ₀ βMax θMax α ρ σ Lh κ MF Lψ D_S c_kl :=
    P.lojasiewiczRateConst_pos hseq.beta0_pos hseq.theta0_pos hseq.alpha_pos hseq.rho_pos
      hsmooth.Lh_pos ((hseq.beta_bounds 0).1.trans (hseq.beta_bounds 0).2)
      ((hseq.theta_bounds 0).1.trans (hseq.theta_bounds 0).2) hLψ
      (by simpa using hDS (y 0) (hyS 0) (y 0) (hyS 0)) hc_kl
  obtain ⟨zStar, hz, hx, hy, hw, hp, hbr⟩ := P.lojasiewicz_rates_of_rec_eventually_mem hseq hsmooth
    hxS hyS hlam_bdd hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont hP_lim
    hcBar_pos hν hkl hu_mem fun hj hu hE_pos hE_lt ↦ P.lojasiewicz_energy_recurrence hseq hsmooth
      hyS hlips hNBar_mem htrans hρ (fun l ↦ hf_diff _ (hxS l)) (fun l ↦ hh_diff _ (hyS l))
      (fun l ↦ hF_diff _ (hxS l)) hMF hψ_lip hLψ hDS hc_kl hν hkl hj hu hE_pos hE_lt
  exact ⟨zStar, hz, hx, hy, hw, hp, hcBar_pos, hbr⟩

/-! ### Lemma 11 (`main_result2`) and Theorem 3 (`corollary`) -/

/-- **Lemma 11 (`main_result2`, uniform neighborhood form)**: under a uniform subdifferential KL
inequality on an `ε`-neighborhood of `Ω`, `‖z_k - z*‖ ≤ C max {ψ(P_k - P*), √(P_{k-1} - P*)}`. -/
theorem kl_convergence_rate_of_uniform_subdiffKL {PStar ε τ : ℝ} {ψ : ℝ → ℝ}
    (hP_lim : Tendsto (fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k)
      (θ (k + 1) / 4)) atTop (𝓝 PStar)) (hε : 0 < ε) (hkl :
      VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ)
        {u | Metric.infDist u (Optimization.clusterSet
          (fun k ↦ lyapMk (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) (y k) (θ (k + 1) / 4)))
          < ε}
        PStar τ ψ) : ∃ zStar : PrimalDualSpace n p m, Tendsto (fun k ↦ pdMk (x k) (y k) (lam k))
      atTop (𝓝 zStar) ∧ pdX zStar ∈ Sx ∧ pdY zStar ∈ Sy ∧ P.IsKKTWith (pdX zStar) (pdY zStar)
      (pdLam zStar) ∧ P.IsKKTPoint (pdX zStar) (pdY zStar) ∧ ∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∃ C > (0 : ℝ),
      ∀ k ≥ k₁, ‖pdMk (x k) (y k) (lam k) - zStar‖ ≤ C * max (ψ (P.lyapunovReal ρ (x k) (y k)
        (lam k) (y (k - 1)) (θ k / 4) - PStar)) (Real.sqrt (P.lyapunovReal ρ (x (k - 1))
        (y (k - 1)) (lam (k - 1)) (y (k - 2)) (θ (k - 1) / 4) - PStar)) :=
  (P.kl_tail_bound_of_eventually_mem hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem htrans hρ
    hf_diff hh_diff hF_diff hg_cont hP_lim hkl ((P.exists_lyapunovReal_limit_and_clusterSet hseq
      hsmooth hxS hyS hlam_bdd hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff
      hg_cont).2.2.2.1.eventually (Iio_mem_nhds hε))).2

/-- **Lemma 11 (`main_result2`, single-point KL form)**: if `z_k → z*`, `θ_{k+1}/4 → γ*`, and `P`
satisfies `SatisfiesSubdiffKLOn` near `(z*, y*, γ*)`, then the Lemma 11 tail bound holds. -/
theorem kl_convergence_rate_of_subdiffKLAt_limit {zStar : PrimalDualSpace n p m} {γStar : ℝ}
    (hz_lim : Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop (𝓝 zStar))
    (hθ_lim : Tendsto (fun k ↦ θ (k + 1) / 4) atTop (𝓝 γStar)) {U : Set (LyapunovSpace n p m)}
    (hU : U ∈ 𝓝 (lyapMk zStar (pdY zStar) γStar)) {PStar τ : ℝ} {ψ : ℝ → ℝ}
    (hP_lim : Tendsto (fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k)
      (θ (k + 1) / 4)) atTop (𝓝 PStar))
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ) U PStar τ ψ) :
    ∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∃ C > (0 : ℝ), ∀ k ≥ k₁, ‖pdMk (x k) (y k) (lam k) - zStar‖ ≤ C * max
      (ψ (P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar)) (Real.sqrt
      (P.lyapunovReal ρ (x (k - 1)) (y (k - 1)) (lam (k - 1)) (y (k - 2)) (θ (k - 1) / 4) -
        PStar)) := by
  obtain ⟨_, zStar', hz_lim', _, _, _, _, htail⟩ := P.kl_tail_bound_of_eventually_mem hseq hsmooth
    hxS hyS hlam_bdd hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont hP_lim hkl
    ((tendsto_lyapMk_seq hz_lim hθ_lim).eventually hU)
  rcases tendsto_nhds_unique hz_lim hz_lim' with rfl; exact htail

/-- **Theorem 3 (`corollary`, uniform neighborhood form)**: under a uniform Łojasiewicz KL
inequality near `Ω` with `ν ∈ [0, 1)`, yields finite, linear, or polynomial convergence. -/
theorem lojasiewicz_rates_of_uniform_subdiffKL {PStar ε τ c_kl ν : ℝ}
    (hP_lim : Tendsto (fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k)
      (θ (k + 1) / 4)) atTop (𝓝 PStar)) (hε : 0 < ε) (hc_kl : 0 < c_kl) (hν : ν ∈ Ico 0 1)
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ) {u | Metric.infDist u
      (Optimization.clusterSet (fun k ↦ lyapMk (pdMk (x (k + 1)) (y (k + 1)) (lam (k + 1))) (y k)
        (θ (k + 1) / 4))) < ε} PStar τ (TauCeti.lojasiewiczProfile c_kl ν)) :
    let E : ℕ → ℝ := fun k ↦ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar
    ∃ zStar : PrimalDualSpace n p m, Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop (𝓝 zStar) ∧
      pdX zStar ∈ Sx ∧ pdY zStar ∈ Sy ∧ P.IsKKTWith (pdX zStar) (pdY zStar) (pdLam zStar) ∧
      P.IsKKTPoint (pdX zStar) (pdY zStar) ∧ ∃ cBar > (0 : ℝ),
        (ν = 0 → ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, pdMk (x k) (y k) (lam k) = zStar) ∧
        (ν ∈ Ioc 0 (1 / 2) →
          (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, pdMk (x k) (y k) (lam k) = zStar) ∨
          (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∀ k ≥ k₁,
            ‖pdMk (x k) (y k) (lam k) - zStar‖ ≤ C * Real.sqrt (E k₁) /
              Real.sqrt ((1 + cBar * (E k₁) ^ (2 * ν - 1)) ^ (k - k₁)))) ∧
        (ν ∈ Ioo (1 / 2) 1 →
          (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, pdMk (x k) (y k) (lam k) = zStar) ∨
          (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ k > k₁,
            ‖pdMk (x k) (y k) (lam k) - zStar‖ ≤ C * (1 / (μ * ((k - k₁ : ℕ) : ℝ) +
              (E k₁) ^ (1 - 2 * ν))) ^ ((1 - ν) / (2 * ν - 1)))) := by
  obtain ⟨MF, Lψ, D_S, _, hLψ, _, hMF, hψ_lip, hDS⟩ :=
    P.exists_smooth_lip_diam_bounds hseq hsmooth hxS hyS hlam_bdd hF_diff
  obtain ⟨zStar, hz, hx, hy, hw, hp, hcBar, hbr⟩ := P.lojasiewicz_rates_of_bounds_eventually_mem
    hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont hMF
    hψ_lip hLψ hDS hP_lim hc_kl hν hkl ((P.exists_lyapunovReal_limit_and_clusterSet hseq hsmooth hxS
      hyS hlam_bdd hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont).2.2.2.1.eventually
      (Iio_mem_nhds hε))
  exact ⟨zStar, hz, hx, hy, hw, hp, _, hcBar, hbr⟩

/-- **Theorem 3 (`corollary`, explicit-constant limit form)**: under explicit `MF`, `Lψ`, `D_S`
bounds and local Łojasiewicz KL near `(z*, y*, γ*)`, yields rates with `P.lojasiewiczRateConst`. -/
theorem lojasiewicz_rates_of_bounds_at_limit {MF Lψ D_S : ℝ}
    (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF) (hψ_lip : ∀ k, ‖P.gradXPsiRho ρ (x (k + 1)) (y (k + 1))
      (lam (k + 1)) - P.gradXPsiRho ρ (x k) (y k) (lam k)‖ ≤ Lψ * ‖pdMk (x (k + 1)) (y (k + 1))
      (lam (k + 1)) - pdMk (x k) (y k) (lam k)‖) (hLψ : 0 ≤ Lψ)
    (hDS : ∀ y' ∈ Sy, ∀ y'' ∈ Sy, ‖y' - y''‖ ≤ D_S) {zStar : PrimalDualSpace n p m} {γStar : ℝ}
    (hz_lim : Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop (𝓝 zStar))
    (hθ_lim : Tendsto (fun k ↦ θ (k + 1) / 4) atTop (𝓝 γStar)) {U : Set (LyapunovSpace n p m)}
    (hU : U ∈ 𝓝 (lyapMk zStar (pdY zStar) γStar)) {PStar τ c_kl ν : ℝ} (hP_lim : Tendsto (fun k ↦
      P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4)) atTop
      (𝓝 PStar)) (hc_kl : 0 < c_kl) (hν : ν ∈ Ico 0 1) (hkl :
      VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ) U PStar τ
        (TauCeti.lojasiewiczProfile c_kl ν)) :
    let zSeq : ℕ → PrimalDualSpace n p m := fun k ↦ pdMk (x k) (y k) (lam k)
    let E : ℕ → ℝ := fun k ↦ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar
    let cBar : ℝ := P.lojasiewiczRateConst β₀ θ₀ βMax θMax α ρ σ Lh κ MF Lψ D_S c_kl
    (ν = 0 → ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, zSeq k = zStar) ∧
      (ν ∈ Ioc 0 (1 / 2) →
        (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, zSeq k = zStar) ∨
        (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∀ k ≥ k₁,
          ‖zSeq k - zStar‖ ≤ C * Real.sqrt (E k₁) /
            Real.sqrt ((1 + cBar * (E k₁) ^ (2 * ν - 1)) ^ (k - k₁)))) ∧
      (ν ∈ Ioo (1 / 2) 1 →
        (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, zSeq k = zStar) ∨
        (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ k > k₁,
          ‖zSeq k - zStar‖ ≤ C * (1 / (μ * ((k - k₁ : ℕ) : ℝ) + (E k₁) ^ (1 - 2 * ν))) ^
            ((1 - ν) / (2 * ν - 1)))) := by
  obtain ⟨zStar', hz_lim', _, _, _, _, _, hbr⟩ := P.lojasiewicz_rates_of_bounds_eventually_mem
    hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont hMF
    hψ_lip hLψ hDS hP_lim hc_kl hν hkl ((tendsto_lyapMk_seq hz_lim hθ_lim).eventually hU)
  rcases tendsto_nhds_unique hz_lim hz_lim' with rfl; exact hbr

/-- **Theorem 3 (`corollary`, exact-constant form under Remark 1's `L_ψ`)**: when `L_ψ` satisfies
Remark 1's explicit formula `psiLipConst Lf LF MF Mw ρ ≤ Lψ` (with `‖F(x_{k+1}) - F(x_k)‖ ≤
MF ‖x_{k+1} - x_k‖` and `‖λ_k + ρ(F(x_k) + G y_k)‖ ≤ Mw`) and `0 < c_kl ≤ 1` (covering
`φ(s) = s^(1 - ν)` where `c_kl = 1 - ν`), all three Theorem 3 branches hold with the exact
paper constant `cBar = P.lojasiewiczRateConstExact β₀ θ₀ βMax θMax α ρ MF Lh Lψ D_S` and exact
paper indices `k - k₁` (`k ≥ k₁` for `ν ∈ (0, 1/2]` and `k > k₁` for `ν ∈ (1/2, 1)`), retaining
the repaired `∃ C > 0`, `∃ μ > 0`, and explicit finite termination when `E k₁ = 0`. -/
theorem lojasiewicz_rates_exact_of_psiLipConst_at_limit {MF Mw Lψ D_S : ℝ}
    (hMF : ∀ k, ‖fderiv ℝ P.F (x k)‖ ≤ MF)
    (hF_lip : ∀ k, ‖P.F (x (k + 1)) - P.F (x k)‖ ≤ MF * ‖x (k + 1) - x k‖)
    (hMw : ∀ k, ‖lam k + ρ • P.residual (x k) (y k)‖ ≤ Mw)
    (hLψ : P.psiLipConst Lf LF MF Mw ρ ≤ Lψ) (hDS : ∀ y' ∈ Sy, ∀ y'' ∈ Sy, ‖y' - y''‖ ≤ D_S)
    {zStar : PrimalDualSpace n p m} {γStar : ℝ}
    (hz_lim : Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop (𝓝 zStar))
    (hθ_lim : Tendsto (fun k ↦ θ (k + 1) / 4) atTop (𝓝 γStar)) {U : Set (LyapunovSpace n p m)}
    (hU : U ∈ 𝓝 (lyapMk zStar (pdY zStar) γStar)) {PStar τ c_kl ν : ℝ} (hP_lim : Tendsto (fun k ↦
      P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4)) atTop
      (𝓝 PStar)) (hc_kl : 0 < c_kl) (hc_kl_le : c_kl ≤ 1) (hν : ν ∈ Ico 0 1) (hkl :
      VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ) U PStar τ
        (TauCeti.lojasiewiczProfile c_kl ν)) :
    let zSeq : ℕ → PrimalDualSpace n p m := fun k ↦ pdMk (x k) (y k) (lam k)
    let E : ℕ → ℝ := fun k ↦ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar
    let cBar : ℝ := P.lojasiewiczRateConstExact β₀ θ₀ βMax θMax α ρ MF Lh Lψ D_S
    (ν = 0 → ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, zSeq k = zStar) ∧
      (ν ∈ Ioc 0 (1 / 2) →
        (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, zSeq k = zStar) ∨
        (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∀ k ≥ k₁,
          ‖zSeq k - zStar‖ ≤ C * Real.sqrt (E k₁) /
            Real.sqrt ((1 + cBar * (E k₁) ^ (2 * ν - 1)) ^ (k - k₁)))) ∧
      (ν ∈ Ioo (1 / 2) 1 →
        (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, zSeq k = zStar) ∨
        (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ k > k₁,
          ‖zSeq k - zStar‖ ≤ C * (1 / (μ * ((k - k₁ : ℕ) : ℝ) + (E k₁) ^ (1 - 2 * ν))) ^
            ((1 - ν) / (2 * ν - 1)))) := by
  have hMF0 : 0 ≤ MF := (norm_nonneg _).trans (hMF 0)
  have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw 0)
  have hLψ_nn : 0 ≤ Lψ := by
    have hψ_nn : 0 ≤ P.psiLipConst Lf LF MF Mw ρ := by
      rw [psiLipConst_def]
      have := hsmooth.Lf_pos.le; have := hsmooth.LF_pos.le; have := hseq.rho_pos.le
      positivity
    linarith
  have hcBar_pos : 0 < P.lojasiewiczRateConstExact β₀ θ₀ βMax θMax α ρ MF Lh Lψ D_S :=
    P.lojasiewiczRateConstExact_pos hseq.beta0_pos hseq.theta0_pos hseq.alpha_pos hseq.rho_pos
      hsmooth.Lh_pos ((hseq.beta_bounds 0).1.trans (hseq.beta_bounds 0).2)
      ((hseq.theta_bounds 0).1.trans (hseq.theta_bounds 0).2) hLψ_nn
      (by simpa using hDS (y 0) (hyS 0) (y 0) (hyS 0))
  obtain ⟨zStar', hz_lim', _, _, _, _, hbr⟩ := P.lojasiewicz_rates_of_rec_eventually_mem hseq
    hsmooth hxS hyS hlam_bdd hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont hP_lim
    hcBar_pos hν hkl ((tendsto_lyapMk_seq hz_lim hθ_lim).eventually hU)
    fun hj hu hE_pos hE_lt ↦ P.lojasiewicz_energy_recurrence_exact hseq hsmooth hyS hlips hNBar_mem
      htrans hρ hxS (fun l ↦ hf_diff _ (hxS l)) (fun l ↦ hh_diff _ (hyS l))
      (fun l ↦ hF_diff _ (hxS l)) hMF hF_lip hMw hLψ hDS hc_kl hc_kl_le hν hkl hj hu hE_pos hE_lt
  rcases tendsto_nhds_unique hz_lim hz_lim' with rfl; exact hbr

/-- **Theorem 3 (`corollary`, single-point KL form)**: under a local Łojasiewicz KL inequality
near `(z*, y*, γ*)`, derives `MF`, `Lψ`, `D_S` internally and yields all three rate branches. -/
theorem lojasiewicz_rates_of_subdiffKLAt_limit {zStar : PrimalDualSpace n p m} {γStar : ℝ}
    (hz_lim : Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop (𝓝 zStar))
    (hθ_lim : Tendsto (fun k ↦ θ (k + 1) / 4) atTop (𝓝 γStar)) {U : Set (LyapunovSpace n p m)}
    (hU : U ∈ 𝓝 (lyapMk zStar (pdY zStar) γStar)) {PStar τ c_kl ν : ℝ} (hP_lim : Tendsto (fun k ↦
      P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4)) atTop
      (𝓝 PStar)) (hc_kl : 0 < c_kl) (hν : ν ∈ Ico 0 1) (hkl :
      VariationalAnalysis.SatisfiesSubdiffKLOn (P.lyapunovFun ρ) U PStar τ
        (TauCeti.lojasiewiczProfile c_kl ν)) :
    let E : ℕ → ℝ := fun k ↦ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar
    ∃ cBar > (0 : ℝ),
      (ν = 0 → ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, pdMk (x k) (y k) (lam k) = zStar) ∧
      (ν ∈ Ioc 0 (1 / 2) →
        (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, pdMk (x k) (y k) (lam k) = zStar) ∨
        (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∀ k ≥ k₁,
          ‖pdMk (x k) (y k) (lam k) - zStar‖ ≤ C * Real.sqrt (E k₁) /
            Real.sqrt ((1 + cBar * (E k₁) ^ (2 * ν - 1)) ^ (k - k₁)))) ∧
      (ν ∈ Ioo (1 / 2) 1 →
        (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, pdMk (x k) (y k) (lam k) = zStar) ∨
        (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ k > k₁,
          ‖pdMk (x k) (y k) (lam k) - zStar‖ ≤ C * (1 / (μ * ((k - k₁ : ℕ) : ℝ) +
            (E k₁) ^ (1 - 2 * ν))) ^ ((1 - ν) / (2 * ν - 1)))) := by
  obtain ⟨MF, Lψ, D_S, _, hLψ, _, hMF, hψ_lip, hDS⟩ :=
    P.exists_smooth_lip_diam_bounds hseq hsmooth hxS hyS hlam_bdd hF_diff
  obtain ⟨zStar', hz_lim', _, _, _, _, hcBar, hbr⟩ := P.lojasiewicz_rates_of_bounds_eventually_mem
    hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont hMF
    hψ_lip hLψ hDS hP_lim hc_kl hν hkl ((tendsto_lyapMk_seq hz_lim hθ_lim).eventually hU)
  rcases tendsto_nhds_unique hz_lim hz_lim' with rfl; exact ⟨_, hcBar, hbr⟩

/-- **Theorem 3 (`corollary`, `HasSubdiffLojasiewiczAt` form)**: if `P` has the subdifferential
Łojasiewicz property with exponent `ν ∈ (0, 1)` at `u* = (z*, y*, γ*)`, then `P(u*) = P*`
automatically and the iterates converge linearly (`ν ≤ 1/2`) or polynomially (`1/2 < ν`). -/
theorem lojasiewicz_rates_of_hasSubdiffLojasiewiczAt {zStar : PrimalDualSpace n p m} {γStar : ℝ}
    (hz_lim : Tendsto (fun k ↦ pdMk (x k) (y k) (lam k)) atTop (𝓝 zStar))
    (hθ_lim : Tendsto (fun k ↦ θ (k + 1) / 4) atTop (𝓝 γStar)) {PStar ν : ℝ} (hP_lim : Tendsto
      (fun k ↦ P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4))
      atTop (𝓝 PStar)) (hloj : VariationalAnalysis.HasSubdiffLojasiewiczAt (P.lyapunovFun ρ)
      (lyapMk zStar (pdY zStar) γStar) ν) :
    let zSeq : ℕ → PrimalDualSpace n p m := fun k ↦ pdMk (x k) (y k) (lam k)
    let E : ℕ → ℝ := fun k ↦ P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) - PStar
    ∃ cBar > (0 : ℝ),
      (ν ≤ 1 / 2 →
        (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, zSeq k = zStar) ∨
        (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∀ k ≥ k₁,
          ‖zSeq k - zStar‖ ≤ C * Real.sqrt (E k₁) /
            Real.sqrt ((1 + cBar * (E k₁) ^ (2 * ν - 1)) ^ (k - k₁)))) ∧
      (1 / 2 < ν →
        (∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, zSeq k = zStar) ∨
        (∃ k₁ : ℕ, 2 ≤ k₁ ∧ 0 < E k₁ ∧ ∃ C > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ k > k₁,
          ‖zSeq k - zStar‖ ≤ C * (1 / (μ * ((k - k₁ : ℕ) : ℝ) +
            (E k₁) ^ (1 - 2 * ν))) ^ ((1 - ν) / (2 * ν - 1)))) := by
  obtain ⟨_, _, _, _, PStar', _, hP_lim', hP_const⟩ := P.exists_lyapunovReal_limit_and_clusterSet
    hseq hsmooth hxS hyS hlam_bdd hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont
  rcases tendsto_nhds_unique hP_lim hP_lim' with rfl
  obtain ⟨hν_oo, _, _, U, hU, τ, c_kl, hc_kl, hkl⟩ :=
    VariationalAnalysis.hasSubdiffLojasiewiczAt_iff.1 hloj
  rw [hP_const _
      (Optimization.mem_clusterSet_iff.2 (tendsto_lyapMk_seq hz_lim hθ_lim).mapClusterPt),
    EReal.toReal_coe] at hkl
  obtain ⟨cBar, hcBar, _, hbr2, hbr3⟩ := P.lojasiewicz_rates_of_subdiffKLAt_limit hseq hsmooth
    hxS hyS hlam_bdd hlips hNBar_mem htrans hρ hf_diff hh_diff hF_diff hg_cont hz_lim hθ_lim
    hU hP_lim hc_kl ⟨hν_oo.1.le, hν_oo.2⟩ hkl
  exact ⟨cBar, hcBar, fun hle ↦ hbr2 ⟨hν_oo.1, hle⟩, fun hlt ↦ hbr3 ⟨hlt, hν_oo.2⟩⟩

end FullAndPublic
end CoreDescent
end SharedEngine
end ConstrainedOptProblem
end
end Papers.arxiv_2503_01060
