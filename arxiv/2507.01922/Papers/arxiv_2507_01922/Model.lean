module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathilde Gaillard, Ulysse Herbach,
   "Efficient stochastic simulation of gene regulatory networks using hybrid models of
   transcriptional bursting", arXiv:2507.01922 (v3), https://arxiv.org/abs/2507.01922, DOI:
   https://doi.org/10.1007/978-3-032-01436-8_7. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.CocompactMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Bursty Gene Regulatory Network PDMP Model

This module formalizes Section 2 (`sec_model`) and the deterministic flow, waiting-time survival
function, and jump-thinning distribution from Section 3 (`sec_algorithm`) of
Gaillard and Herbach (`arXiv:2507.01922v3`).

## Main declarations

* `GeneState`: the nonnegative orthant state space $\mathbb{R}_+^n \times \mathbb{R}_+^n$
  for mRNA and protein copy levels $(y, z)$.
* `BurstyGeneNetwork`: parameter and regularity structure for an $n$-gene bursty transcriptional
  network with burst frequencies $k_{\mathrm{on},i}(z)$, burst inverse sizes
  $b_i = k_{\mathrm{off},i}/s_{0,i}$, degradation rates $d_{0,i} \neq d_{1,i}$, translation
  rates $s_{1,i}$, and global clock bound $\lambda \ge \sup_z \sum_i k_{\mathrm{on},i}(z)$.
* `logisticKOn`, `toggleSwitchNetwork`: logistic Hill-type interaction rates and a concrete
  two-gene mutual-repression toggle switch network witnessing non-vacuity.
* `flowM`, `flowP`, `flow`: the analytical piecewise-deterministic flow
  $\varphi = (\varphi_{\mathrm{M}}, \varphi_{\mathrm{P}})$, with exact ODE verification,
  semigroup law $\varphi(\varphi(x, s), t) = \varphi(x, s + t)$, spatial Lipschitz continuity,
  and cocompactness (`flowCocompactMap`).
* `waitingTimeSurvival`, `jumpProb`: the first-jump survival probability along $\varphi$ and the
  thinning probability distribution $\mathcal{P}(z)$ on `Option (Fin n)`.

## Source correspondence

* `article_simulation.tex` Section 2 (`sec_model`, lines 124–191), logistic interaction
  formula (line 141), bursty PDMP equations (`eq_model_bursty`, lines 172–178).
* `article_simulation.tex` Section 3 (`sec_algorithm`, lines 193–226): analytical flow
  (`eq_flow_base`, lines 198–205), waiting-time survival (`eq_waiting_time`, line 209),
  rate bound (`eq_jump_rate`, line 215), and thinning probabilities (`eq_jump_probability`,
  lines 220–224).
* `article_simulation.tex` Section 4 (`sec_discussion`, line 284): two-gene toggle switch
  parameters ($d_{0,i} = 0.7$, $d_{1,i} = 0.14$, $k_{0,i} = 0.07$, $k_{1,i} = 1.4$).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_01922

noncomputable section

/-- State space $\mathbb{R}_+^n \times \mathbb{R}_+^n$ of mRNA levels $y \in \mathbb{R}_+^n$ and
protein levels $z \in \mathbb{R}_+^n$ for an $n$-gene regulatory network. -/
abbrev GeneState (n : ℕ) : Type := (Fin n → ℝ≥0) × (Fin n → ℝ≥0)

/-- Parameter and regularity data for an $n$-gene bursty transcriptional regulatory network:
mRNA degradation rates `d0`, translation rates `s1`, protein degradation rates `d1` with
`d0 i ≠ d1 i`, inverse mean burst sizes `b`, continuous nonnegative burst frequency functions
`kOn`, and a positive global Poisson clock rate `rateBound` dominating `∑ i, kOn i z`. -/
structure BurstyGeneNetwork (n : ℕ) where
  /-- mRNA degradation rates $d_{0,i} > 0$. -/
  d0 : Fin n → ℝ
  /-- Translation rates $s_{1,i} \ge 0$. -/
  s1 : Fin n → ℝ
  /-- Protein degradation rates $d_{1,i} > 0$. -/
  d1 : Fin n → ℝ
  /-- Inverse mean burst sizes $b_i = k_{\mathrm{off},i} / s_{0,i} > 0$. -/
  b : Fin n → ℝ
  /-- Protein-dependent burst frequency functions $k_{\mathrm{on},i}(z)$. -/
  kOn : Fin n → (Fin n → ℝ≥0) → ℝ
  /-- Global Poisson clock bound $\lambda > 0$ satisfying
  $\sum_{i=1}^n k_{\mathrm{on},i}(z) \le \lambda$. -/
  rateBound : ℝ
  /-- Positivity of mRNA degradation rates. -/
  d0_pos : ∀ i, 0 < d0 i
  /-- Nonnegativity of translation rates. -/
  s1_nonneg : ∀ i, 0 ≤ s1 i
  /-- Positivity of protein degradation rates. -/
  d1_pos : ∀ i, 0 < d1 i
  /-- Distinctness $d_{0,i} \neq d_{1,i}$ required by the closed-form protein flow. -/
  d0_ne_d1 : ∀ i, d0 i ≠ d1 i
  /-- Positivity of inverse burst sizes. -/
  b_pos : ∀ i, 0 < b i
  /-- Continuity of each burst frequency function $k_{\mathrm{on},i}$. -/
  kOn_continuous : ∀ i, Continuous (kOn i)
  /-- Nonnegativity of each burst frequency function $k_{\mathrm{on},i}$. -/
  kOn_nonneg : ∀ i z, 0 ≤ kOn i z
  /-- Strict positivity of the global clock rate $\lambda$. -/
  rateBound_pos : 0 < rateBound
  /-- Uniform domination $\sum_{i=1}^n k_{\mathrm{on},i}(z) \le \lambda$. -/
  sum_kOn_le_rateBound : ∀ z, ∑ i, kOn i z ≤ rateBound

namespace BurstyGeneNetwork

variable {n : ℕ} (net : BurstyGeneNetwork n)

/-- Total burst rate $\sum_{i=1}^n k_{\mathrm{on},i}(z)$ at protein state $z$. -/
def totalKOn (z : Fin n → ℝ≥0) : ℝ :=
  ∑ i, net.kOn i z

theorem totalKOn_def (z : Fin n → ℝ≥0) :
    net.totalKOn z = ∑ i, net.kOn i z := by
  unfold totalKOn; rfl

theorem totalKOn_nonneg (z : Fin n → ℝ≥0) :
    0 ≤ net.totalKOn z := by
  rw [totalKOn_def]
  exact Finset.sum_nonneg fun i _ ↦ net.kOn_nonneg i z

theorem totalKOn_le_rateBound (z : Fin n → ℝ≥0) :
    net.totalKOn z ≤ net.rateBound := by
  rw [totalKOn_def]
  exact net.sum_kOn_le_rateBound z

theorem continuous_totalKOn : Continuous net.totalKOn := by
  have heq : net.totalKOn = fun z ↦ ∑ i, net.kOn i z := funext net.totalKOn_def
  rw [heq]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (net.kOn_continuous a).add ih

/-- Coupling coefficient $\frac{s_{1,i}}{d_{0,i} - d_{1,i}}$ appearing in the analytical
protein flow formula. -/
def couplingCoeff (i : Fin n) : ℝ :=
  net.s1 i / (net.d0 i - net.d1 i)

theorem couplingCoeff_def (i : Fin n) :
    net.couplingCoeff i = net.s1 i / (net.d0 i - net.d1 i) := by
  unfold couplingCoeff; rfl

private lemma flowPCoeff_nonneg (i : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (Real.exp (-net.d1 i * t) - Real.exp (-net.d0 i * t)) * net.couplingCoeff i := by
  rw [couplingCoeff_def]
  have h1 :
      (Real.exp (-net.d1 i * t) - Real.exp (-net.d0 i * t)) * (net.s1 i / (net.d0 i - net.d1 i)) =
        net.s1 i * ((Real.exp (-net.d1 i * t) - Real.exp (-net.d0 i * t)) /
          (net.d0 i - net.d1 i)) := by
    ring
  rw [h1]
  refine mul_nonneg (net.s1_nonneg i) ?_
  rcases lt_or_gt_of_ne (net.d0_ne_d1 i) with hlt | hgt
  · have hnum : Real.exp (-net.d1 i * t) - Real.exp (-net.d0 i * t) ≤ 0 := by
      rw [sub_nonpos, Real.exp_le_exp]
      nlinarith
    have hden : net.d0 i - net.d1 i < 0 := sub_neg.mpr hlt
    exact div_nonneg_of_nonpos hnum hden.le
  · have hnum : 0 ≤ Real.exp (-net.d1 i * t) - Real.exp (-net.d0 i * t) := by
      rw [sub_nonneg, Real.exp_le_exp]
      nlinarith
    have hden : 0 < net.d0 i - net.d1 i := sub_pos.mpr hgt
    exact div_nonneg hnum hden.le

/-- Analytical mRNA flow component $[\varphi_{\mathrm{M}}(y, z, t)]_i = e^{-d_{0,i} t} y_i$. -/
def flowM (y : Fin n → ℝ≥0) (t : ℝ≥0) : Fin n → ℝ≥0 :=
  fun i ↦ ⟨Real.exp (-net.d0 i * (t : ℝ)) * (y i : ℝ),
    mul_nonneg (Real.exp_nonneg _) (y i).coe_nonneg⟩

/-- Analytical protein flow component
$[\varphi_{\mathrm{P}}(y, z, t)]_i = e^{-d_{1,i} t} z_i +
(e^{-d_{1,i} t} - e^{-d_{0,i} t}) \frac{s_{1,i}}{d_{0,i} - d_{1,i}} y_i$. -/
def flowP (y z : Fin n → ℝ≥0) (t : ℝ≥0) : Fin n → ℝ≥0 :=
  fun i ↦
    ⟨Real.exp (-net.d1 i * (t : ℝ)) * (z i : ℝ) +
        (Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))) *
          net.couplingCoeff i * (y i : ℝ),
      add_nonneg
        (mul_nonneg (Real.exp_nonneg _) (z i).coe_nonneg)
        (mul_nonneg (net.flowPCoeff_nonneg i t t.coe_nonneg) (y i).coe_nonneg)⟩

/-- Combined deterministic ODE flow
$\varphi(y, z, t) = (\varphi_{\mathrm{M}}(y, z, t), \varphi_{\mathrm{P}}(y, z, t))$
on `GeneState n`. -/
def flow (x : GeneState n) (t : ℝ≥0) : GeneState n :=
  (net.flowM x.1 t, net.flowP x.1 x.2 t)

@[simp]
theorem flow_fst (x : GeneState n) (t : ℝ≥0) :
    (net.flow x t).1 = net.flowM x.1 t := by
  unfold flow; rfl

@[simp]
theorem flow_snd (x : GeneState n) (t : ℝ≥0) :
    (net.flow x t).2 = net.flowP x.1 x.2 t := by
  unfold flow; rfl

@[simp]
theorem coe_flowM_apply (y : Fin n → ℝ≥0) (t : ℝ≥0) (i : Fin n) :
    ((net.flowM y t i : ℝ≥0) : ℝ) = Real.exp (-net.d0 i * (t : ℝ)) * (y i : ℝ) := by
  unfold flowM; rfl

@[simp]
theorem coe_flowP_apply (y z : Fin n → ℝ≥0) (t : ℝ≥0) (i : Fin n) :
    ((net.flowP y z t i : ℝ≥0) : ℝ) =
      Real.exp (-net.d1 i * (t : ℝ)) * (z i : ℝ) +
        (Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))) *
          net.couplingCoeff i * (y i : ℝ) := by
  unfold flowP; rfl

@[simp]
theorem flowM_zero (y : Fin n → ℝ≥0) :
    net.flowM y 0 = y := by
  ext i
  simp

@[simp]
theorem flowP_zero (y z : Fin n → ℝ≥0) :
    net.flowP y z 0 = z := by
  ext i
  simp

@[simp]
theorem flow_zero (x : GeneState n) :
    net.flow x 0 = x := by
  ext i <;> simp

theorem flowM_add (y : Fin n → ℝ≥0) (s t : ℝ≥0) :
    net.flowM (net.flowM y s) t = net.flowM y (s + t) := by
  ext i
  simp only [coe_flowM_apply, NNReal.coe_add]
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

theorem flowP_add (y z : Fin n → ℝ≥0) (s t : ℝ≥0) :
    net.flowP (net.flowM y s) (net.flowP y z s) t = net.flowP y z (s + t) := by
  ext i
  simp only [coe_flowP_apply, coe_flowM_apply, NNReal.coe_add]
  have he1 :
      Real.exp (-net.d1 i * (t : ℝ)) * Real.exp (-net.d1 i * (s : ℝ)) =
        Real.exp (-net.d1 i * ((s : ℝ) + (t : ℝ))) := by
    rw [← Real.exp_add]
    ring_nf
  have he0 :
      Real.exp (-net.d0 i * (t : ℝ)) * Real.exp (-net.d0 i * (s : ℝ)) =
        Real.exp (-net.d0 i * ((s : ℝ) + (t : ℝ))) := by
    rw [← Real.exp_add]
    ring_nf
  calc
    Real.exp (-net.d1 i * (t : ℝ)) *
        (Real.exp (-net.d1 i * (s : ℝ)) * (z i : ℝ) +
          (Real.exp (-net.d1 i * (s : ℝ)) - Real.exp (-net.d0 i * (s : ℝ))) *
            net.couplingCoeff i * (y i : ℝ)) +
      (Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))) *
        net.couplingCoeff i * (Real.exp (-net.d0 i * (s : ℝ)) * (y i : ℝ))
      = (Real.exp (-net.d1 i * (t : ℝ)) * Real.exp (-net.d1 i * (s : ℝ))) * (z i : ℝ) +
          (Real.exp (-net.d1 i * (t : ℝ)) * Real.exp (-net.d1 i * (s : ℝ)) -
            Real.exp (-net.d0 i * (t : ℝ)) * Real.exp (-net.d0 i * (s : ℝ))) *
            net.couplingCoeff i * (y i : ℝ) := by ring
    _ = Real.exp (-net.d1 i * ((s : ℝ) + (t : ℝ))) * (z i : ℝ) +
          (Real.exp (-net.d1 i * ((s : ℝ) + (t : ℝ))) -
            Real.exp (-net.d0 i * ((s : ℝ) + (t : ℝ)))) *
            net.couplingCoeff i * (y i : ℝ) := by rw [he1, he0]

theorem flow_add (x : GeneState n) (s t : ℝ≥0) :
    net.flow (net.flow x s) t = net.flow x (s + t) :=
  Prod.ext (net.flowM_add x.1 s t) (net.flowP_add x.1 x.2 s t)

/-- Derivative of the real-valued mRNA coordinate $t \mapsto [\varphi_{\mathrm{M}}(y, z, t)]_i$,
verifying $M_i'(t) = -d_{0,i} M_i(t)$. -/
theorem hasDerivAt_flowM_real (y : Fin n → ℝ≥0) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (-net.d0 i * τ) * (y i : ℝ))
      (-net.d0 i * (Real.exp (-net.d0 i * t) * (y i : ℝ))) t := by
  have hd : HasDerivAt (fun τ : ℝ ↦ -net.d0 i * τ) (-net.d0 i) t := by
    simpa using (hasDerivAt_id t).const_mul (-net.d0 i)
  simpa [mul_assoc, mul_left_comm, mul_comm] using (hd.exp.mul_const (y i : ℝ))

/-- Derivative of the real-valued protein coordinate $t \mapsto [\varphi_{\mathrm{P}}(y, z, t)]_i$,
verifying $P_i'(t) = s_{1,i} M_i(t) - d_{1,i} P_i(t)$. -/
theorem hasDerivAt_flowP_real (y z : Fin n → ℝ≥0) (i : Fin n) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦
        Real.exp (-net.d1 i * τ) * (z i : ℝ) +
          (Real.exp (-net.d1 i * τ) - Real.exp (-net.d0 i * τ)) *
            net.couplingCoeff i * (y i : ℝ))
      (net.s1 i * (Real.exp (-net.d0 i * t) * (y i : ℝ)) -
        net.d1 i *
          (Real.exp (-net.d1 i * t) * (z i : ℝ) +
            (Real.exp (-net.d1 i * t) - Real.exp (-net.d0 i * t)) *
              net.couplingCoeff i * (y i : ℝ))) t := by
  have hd1 : HasDerivAt (fun τ : ℝ ↦ -net.d1 i * τ) (-net.d1 i) t := by
    simpa using (hasDerivAt_id t).const_mul (-net.d1 i)
  have hd0 : HasDerivAt (fun τ : ℝ ↦ -net.d0 i * τ) (-net.d0 i) t := by
    simpa using (hasDerivAt_id t).const_mul (-net.d0 i)
  have hcomb := (hd1.exp.mul_const (z i : ℝ)).add
    (((hd1.exp.sub hd0.exp).mul_const (net.couplingCoeff i)).mul_const (y i : ℝ))
  refine hcomb.congr_deriv ?_
  have hne : net.d0 i - net.d1 i ≠ 0 := sub_ne_zero.mpr (net.d0_ne_d1 i)
  rw [couplingCoeff_def]
  field_simp [hne]
  ring

theorem continuous_flow : Continuous (fun p : GeneState n × ℝ≥0 ↦ net.flow p.1 p.2) := by
  have heq : (fun p : GeneState n × ℝ≥0 ↦ net.flow p.1 p.2) =
      fun p ↦ (net.flowM p.1.1 p.2, net.flowP p.1.1 p.1.2 p.2) := by
    funext p; unfold flow; rfl
  rw [heq]
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    fun_prop
  · refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    fun_prop

theorem continuous_flow_left (t : ℝ≥0) : Continuous (fun x : GeneState n ↦ net.flow x t) :=
  net.continuous_flow.comp (continuous_id.prodMk continuous_const)

theorem continuous_flow_right (x : GeneState n) : Continuous (fun t : ℝ≥0 ↦ net.flow x t) :=
  net.continuous_flow.comp (continuous_const.prodMk continuous_id)

/-- Spatial Lipschitz constant of $\varphi(\cdot, t)$ uniform over all $t \ge 0$. -/
def flowLipConst : ℝ≥0 :=
  ⟨1 + 2 * ∑ i : Fin n, |net.couplingCoeff i|, by
    have hsum : 0 ≤ ∑ i : Fin n, |net.couplingCoeff i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith⟩

theorem one_le_flowLipConst : (1 : ℝ≥0) ≤ net.flowLipConst := by
  rw [← NNReal.coe_le_coe]
  unfold flowLipConst
  have hsum : 0 ≤ ∑ i : Fin n, |net.couplingCoeff i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hsum)

theorem lipschitzWith_flow (t : ℝ≥0) :
    LipschitzWith net.flowLipConst (fun x : GeneState n ↦ net.flow x t) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Prod.dist_eq, max_le_iff]
  have hy : dist (net.flowM x₁.1 t) (net.flowM x₂.1 t) ≤ dist x₁ x₂ := by
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    rw [NNReal.dist_eq, coe_flowM_apply, coe_flowM_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _)]
    have hexp : Real.exp (-net.d0 i * (t : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (net.d0_pos i).le) t.coe_nonneg
    calc
      Real.exp (-net.d0 i * (t : ℝ)) * |(x₁.1 i : ℝ) - (x₂.1 i : ℝ)|
        ≤ 1 * dist (x₁.1 i) (x₂.1 i) := by
          rw [NNReal.dist_eq]
          gcongr
      _ ≤ dist x₁.1 x₂.1 := by
          rw [one_mul]
          exact dist_le_pi_dist x₁.1 x₂.1 i
      _ ≤ dist x₁ x₂ := le_max_left _ _
  refine ⟨hy.trans
    (le_mul_of_one_le_left dist_nonneg (NNReal.coe_le_coe.mpr net.one_le_flowLipConst)), ?_⟩
  rw [dist_pi_le_iff (mul_nonneg net.flowLipConst.coe_nonneg dist_nonneg)]
  intro i
  rw [NNReal.dist_eq, flow_snd, flow_snd, coe_flowP_apply, coe_flowP_apply]
  have he1 : Real.exp (-net.d1 i * (t : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (net.d1_pos i).le) t.coe_nonneg
  have he0 : Real.exp (-net.d0 i * (t : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (net.d0_pos i).le) t.coe_nonneg
  have hdiff_exp : |Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))| ≤ 2 := by
    calc
      |Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))|
        ≤ |Real.exp (-net.d1 i * (t : ℝ))| + |Real.exp (-net.d0 i * (t : ℝ))| := abs_sub _ _
      _ = Real.exp (-net.d1 i * (t : ℝ)) + Real.exp (-net.d0 i * (t : ℝ)) := by
          rw [abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
      _ ≤ 1 + 1 := add_le_add he1 he0
      _ = 2 := by norm_num
  have hrewrite :
      Real.exp (-net.d1 i * (t : ℝ)) * (x₁.2 i : ℝ) +
          (Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))) *
            net.couplingCoeff i * (x₁.1 i : ℝ) -
        (Real.exp (-net.d1 i * (t : ℝ)) * (x₂.2 i : ℝ) +
          (Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))) *
            net.couplingCoeff i * (x₂.1 i : ℝ)) =
      Real.exp (-net.d1 i * (t : ℝ)) * ((x₁.2 i : ℝ) - (x₂.2 i : ℝ)) +
        (Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))) *
          net.couplingCoeff i * ((x₁.1 i : ℝ) - (x₂.1 i : ℝ)) := by
    ring
  rw [hrewrite]
  have hc_le : |net.couplingCoeff i| ≤ ∑ j : Fin n, |net.couplingCoeff j| :=
    Finset.single_le_sum (f := fun j ↦ |net.couplingCoeff j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  calc
    |Real.exp (-net.d1 i * (t : ℝ)) * ((x₁.2 i : ℝ) - (x₂.2 i : ℝ)) +
        (Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))) *
          net.couplingCoeff i * ((x₁.1 i : ℝ) - (x₂.1 i : ℝ))|
      ≤ |Real.exp (-net.d1 i * (t : ℝ)) * ((x₁.2 i : ℝ) - (x₂.2 i : ℝ))| +
          |(Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))) *
            net.couplingCoeff i * ((x₁.1 i : ℝ) - (x₂.1 i : ℝ))| := abs_add_le _ _
    _ = Real.exp (-net.d1 i * (t : ℝ)) * |(x₁.2 i : ℝ) - (x₂.2 i : ℝ)| +
          |Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))| *
            |net.couplingCoeff i| * |(x₁.1 i : ℝ) - (x₂.1 i : ℝ)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ 1 * dist x₁ x₂ + 2 * (∑ j : Fin n, |net.couplingCoeff j|) * dist x₁ x₂ := by
          have hd2 : |(x₁.2 i : ℝ) - (x₂.2 i : ℝ)| ≤ dist x₁ x₂ :=
            ((NNReal.dist_eq _ _).symm.trans_le (dist_le_pi_dist x₁.2 x₂.2 i)).trans
              (le_max_right _ _)
          have hd1 : |(x₁.1 i : ℝ) - (x₂.1 i : ℝ)| ≤ dist x₁ x₂ :=
            ((NNReal.dist_eq _ _).symm.trans_le (dist_le_pi_dist x₁.1 x₂.1 i)).trans
              (le_max_left _ _)
          gcongr
    _ = (net.flowLipConst : ℝ) * dist x₁ x₂ := by
          have hlip : (net.flowLipConst : ℝ) = 1 + 2 * ∑ j : Fin n, |net.couplingCoeff j| := by
            unfold flowLipConst; rfl
          rw [hlip]
          ring

private lemma dist_nnreal_zero (a : ℝ≥0) : dist a 0 = (a : ℝ) := by
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg a.coe_nonneg]

/-- Coercive lower bound showing `dist x 0 ≤ C(t) * dist (net.flow x t) 0`, used to prove that
`net.flow · t` is a cocompact map. -/
theorem dist_le_exp_mul_dist_flow (x : GeneState n) (t : ℝ≥0) :
    dist x 0 ≤
      Real.exp (max (∑ i, net.d0 i) (∑ i, net.d1 i) * (t : ℝ)) * dist (net.flow x t) 0 := by
  set D : ℝ := max (∑ i, net.d0 i) (∑ i, net.d1 i)
  have hD_nonneg : 0 ≤ D :=
    le_trans (Finset.sum_nonneg fun i _ ↦ (net.d0_pos i).le) (le_max_left _ _)
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [dist_pi_le_iff (mul_nonneg (Real.exp_nonneg _) dist_nonneg)]
    intro i
    simp only [Prod.fst_zero, Pi.zero_apply, dist_nnreal_zero]
    have hd0_le : net.d0 i ≤ D :=
      (Finset.single_le_sum (fun j _ ↦ (net.d0_pos j).le) (Finset.mem_univ i)).trans
        (le_max_left _ _)
    have hyi : (x.1 i : ℝ) ≤ Real.exp (D * (t : ℝ)) * (net.flowM x.1 t i : ℝ) := by
      rw [coe_flowM_apply, ← mul_assoc, ← Real.exp_add]
      have hexp1 : 1 ≤ Real.exp (D * (t : ℝ) + -net.d0 i * (t : ℝ)) := by
        rw [Real.one_le_exp_iff]
        nlinarith [t.coe_nonneg]
      nlinarith [(x.1 i).coe_nonneg]
    have hfl : ((net.flowM x.1 t i : ℝ≥0) : ℝ) ≤ dist (net.flow x t) 0 := by
      calc
        ((net.flowM x.1 t i : ℝ≥0) : ℝ) = dist (net.flowM x.1 t i) 0 :=
          (dist_nnreal_zero _).symm
        _ ≤ dist (net.flowM x.1 t) 0 := dist_le_pi_dist (net.flowM x.1 t) 0 i
        _ ≤ dist (net.flow x t) 0 := le_max_left _ _
    exact hyi.trans (mul_le_mul_of_nonneg_left hfl (Real.exp_nonneg _))
  · rw [dist_pi_le_iff (mul_nonneg (Real.exp_nonneg _) dist_nonneg)]
    intro i
    simp only [Prod.snd_zero, Pi.zero_apply, dist_nnreal_zero]
    have hd1_le : net.d1 i ≤ D :=
      (Finset.single_le_sum (fun j _ ↦ (net.d1_pos j).le) (Finset.mem_univ i)).trans
        (le_max_right _ _)
    have hzi_flow : Real.exp (-net.d1 i * (t : ℝ)) * (x.2 i : ℝ) ≤ (net.flowP x.1 x.2 t i : ℝ) := by
      rw [coe_flowP_apply]
      have hnonneg :
          0 ≤ (Real.exp (-net.d1 i * (t : ℝ)) - Real.exp (-net.d0 i * (t : ℝ))) *
            net.couplingCoeff i * (x.1 i : ℝ) :=
        mul_nonneg (net.flowPCoeff_nonneg i t t.coe_nonneg) (x.1 i).coe_nonneg
      linarith
    have hzi : (x.2 i : ℝ) ≤ Real.exp (D * (t : ℝ)) * (net.flowP x.1 x.2 t i : ℝ) := by
      calc
        (x.2 i : ℝ) ≤ Real.exp (D * (t : ℝ) + -net.d1 i * (t : ℝ)) * (x.2 i : ℝ) := by
          have hexp1 : 1 ≤ Real.exp (D * (t : ℝ) + -net.d1 i * (t : ℝ)) := by
            rw [Real.one_le_exp_iff]
            nlinarith [t.coe_nonneg]
          nlinarith [(x.2 i).coe_nonneg]
        _ = Real.exp (D * (t : ℝ)) * (Real.exp (-net.d1 i * (t : ℝ)) * (x.2 i : ℝ)) := by
          rw [Real.exp_add, mul_assoc]
        _ ≤ Real.exp (D * (t : ℝ)) * (net.flowP x.1 x.2 t i : ℝ) :=
          mul_le_mul_of_nonneg_left hzi_flow (Real.exp_nonneg _)
    have hfl : ((net.flowP x.1 x.2 t i : ℝ≥0) : ℝ) ≤ dist (net.flow x t) 0 := by
      calc
        ((net.flowP x.1 x.2 t i : ℝ≥0) : ℝ) = dist (net.flowP x.1 x.2 t i) 0 :=
          (dist_nnreal_zero _).symm
        _ ≤ dist (net.flowP x.1 x.2 t) 0 := dist_le_pi_dist (net.flowP x.1 x.2 t) 0 i
        _ ≤ dist (net.flow x t) 0 := le_max_right _ _
    exact hzi.trans (mul_le_mul_of_nonneg_left hfl (Real.exp_nonneg _))

/-- Cocompact map induced by $x \mapsto \varphi(x, t)$ on `GeneState n`. -/
def flowCocompactMap (t : ℝ≥0) : CocompactMap (GeneState n) (GeneState n) where
  toFun x := net.flow x t
  continuous_toFun := net.continuous_flow_left t
  cocompact_tendsto' := by
    refine CocompactMap.tendsto_of_forall_preimage fun K hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : GeneState n)
    set C : ℝ := Real.exp (max (∑ i, net.d0 i) (∑ i, net.d1 i) * (t : ℝ))
    have hsub : (fun x ↦ net.flow x t) ⁻¹' K ⊆
        Metric.closedBall (0 : GeneState n) (C * max R 0) := by
      intro x hx
      rw [Metric.mem_closedBall]
      have hfx : dist (net.flow x t) 0 ≤ max R 0 :=
        (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
      exact (net.dist_le_exp_mul_dist_flow x t).trans
        (mul_le_mul_of_nonneg_left hfx (Real.exp_nonneg _))
    exact (isCompact_closedBall (0 : GeneState n) (C * max R 0)).of_isClosed_subset
      (hK.isClosed.preimage (net.continuous_flow_left t)) hsub

@[simp]
theorem flowCocompactMap_apply (t : ℝ≥0) (x : GeneState n) :
    (flowCocompactMap net t) x = net.flow x t := by
  unfold flowCocompactMap; rfl

/-- Survival function $\mathbb{P}_{y,z}(T_1 > t) =
\exp\bigl(-\int_0^t \sum_{i=1}^n k_{\mathrm{on},i}(\varphi_{\mathrm{P}}(y, z, \tau))\,d\tau\bigr)$
for the first true jump time starting from `x = (y, z)`. -/
def waitingTimeSurvival (x : GeneState n) (t : ℝ≥0) : ℝ :=
  Real.exp (-∫ τ in (0 : ℝ)..(t : ℝ), net.totalKOn (net.flowP x.1 x.2 τ.toNNReal))

theorem waitingTimeSurvival_def (x : GeneState n) (t : ℝ≥0) :
    net.waitingTimeSurvival x t =
      Real.exp (-∫ τ in (0 : ℝ)..(t : ℝ), net.totalKOn (net.flowP x.1 x.2 τ.toNNReal)) := by
  unfold waitingTimeSurvival; rfl

@[simp]
theorem waitingTimeSurvival_zero (x : GeneState n) :
    net.waitingTimeSurvival x 0 = 1 := by
  simp [waitingTimeSurvival_def]

theorem waitingTimeSurvival_pos (x : GeneState n) (t : ℝ≥0) :
    0 < net.waitingTimeSurvival x t := by
  rw [waitingTimeSurvival_def]
  exact Real.exp_pos _

/-- Thinning jump-selection probability distribution $\mathcal{P}(z)$ on `Option (Fin n)`:
`none` represents a rejected (phantom) jump with probability
$1 - \frac{1}{\lambda} \sum_{i=1}^n k_{\mathrm{on},i}(z)$, and `some i` represents a burst in
gene $i$ with probability $k_{\mathrm{on},i}(z) / \lambda$. -/
def jumpProb (z : Fin n → ℝ≥0) : Option (Fin n) → ℝ
  | none => 1 - net.totalKOn z / net.rateBound
  | some i => net.kOn i z / net.rateBound

@[simp]
theorem jumpProb_none (z : Fin n → ℝ≥0) :
    net.jumpProb z none = 1 - net.totalKOn z / net.rateBound := by
  unfold jumpProb; rfl

@[simp]
theorem jumpProb_some (z : Fin n → ℝ≥0) (i : Fin n) :
    net.jumpProb z (some i) = net.kOn i z / net.rateBound := by
  unfold jumpProb; rfl

theorem jumpProb_nonneg (z : Fin n → ℝ≥0) (opt : Option (Fin n)) :
    0 ≤ net.jumpProb z opt := by
  cases opt with
  | none =>
    simp only [jumpProb_none, sub_nonneg]
    exact (div_le_one net.rateBound_pos).mpr (net.totalKOn_le_rateBound z)
  | some i =>
    simp only [jumpProb_some]
    exact div_nonneg (net.kOn_nonneg i z) net.rateBound_pos.le

theorem sum_jumpProb_eq_one (z : Fin n → ℝ≥0) :
    ∑ opt : Option (Fin n), net.jumpProb z opt = 1 := by
  rw [Fintype.sum_option]
  simp only [jumpProb_none, jumpProb_some, totalKOn_def, ← Finset.sum_div]
  ring

theorem continuous_jumpProb (opt : Option (Fin n)) :
    Continuous (fun z ↦ net.jumpProb z opt) := by
  cases opt with
  | none =>
    simp only [jumpProb_none]
    exact continuous_const.sub (net.continuous_totalKOn.div_const _)
  | some i =>
    simp only [jumpProb_some]
    exact (net.kOn_continuous i).div_const _

end BurstyGeneNetwork

/-- Logistic Hill-type burst frequency function
$k_{\mathrm{on},i}(z) = \frac{k_{0,i} + k_{1,i} \exp(\beta_i + \sum_{j=1}^n \theta_{ji} z_j)}
{1 + \exp(\beta_i + \sum_{j=1}^n \theta_{ji} z_j)}$
from Section 2 of Gaillard and Herbach. -/
def logisticKOn {n : ℕ} (k0 k1 β : Fin n → ℝ) (θ : Fin n → Fin n → ℝ)
    (i : Fin n) (z : Fin n → ℝ≥0) : ℝ :=
  let u := β i + ∑ j : Fin n, θ j i * (z j : ℝ)
  (k0 i + k1 i * Real.exp u) / (1 + Real.exp u)

theorem logisticKOn_nonneg {n : ℕ} {k0 k1 β : Fin n → ℝ} {θ : Fin n → Fin n → ℝ}
    (hk0 : ∀ i, 0 ≤ k0 i) (hk1 : ∀ i, 0 ≤ k1 i) (i : Fin n) (z : Fin n → ℝ≥0) :
    0 ≤ logisticKOn k0 k1 β θ i z := by
  dsimp only [logisticKOn]
  have hden : 0 < 1 + Real.exp (β i + ∑ j : Fin n, θ j i * (z j : ℝ)) := by
    linarith [Real.exp_pos (β i + ∑ j : Fin n, θ j i * (z j : ℝ))]
  refine div_nonneg ?_ hden.le
  exact add_nonneg (hk0 i) (mul_nonneg (hk1 i) (Real.exp_nonneg _))

theorem logisticKOn_le {n : ℕ} {k0 k1 β : Fin n → ℝ} {θ : Fin n → Fin n → ℝ}
    (h01 : ∀ i, k0 i ≤ k1 i) (i : Fin n) (z : Fin n → ℝ≥0) :
    logisticKOn k0 k1 β θ i z ≤ k1 i := by
  dsimp only [logisticKOn]
  set e := Real.exp (β i + ∑ j : Fin n, θ j i * (z j : ℝ))
  have hden : 0 < 1 + e := by linarith [Real.exp_pos (β i + ∑ j : Fin n, θ j i * (z j : ℝ))]
  rw [div_le_iff₀ hden]
  have hk := h01 i
  nlinarith

theorem continuous_logisticKOn {n : ℕ} (k0 k1 β : Fin n → ℝ) (θ : Fin n → Fin n → ℝ) (i : Fin n) :
    Continuous (logisticKOn k0 k1 β θ i) := by
  unfold logisticKOn
  have hu : Continuous fun z : Fin n → ℝ≥0 ↦ β i + ∑ j : Fin n, θ j i * (z j : ℝ) := by
    fun_prop
  have hexp : Continuous fun z : Fin n → ℝ≥0 ↦
      Real.exp (β i + ∑ j : Fin n, θ j i * (z j : ℝ)) := Real.continuous_exp.comp hu
  refine (continuous_const.add (continuous_const.mul hexp)).div (continuous_const.add hexp) ?_
  intro z
  linarith [Real.exp_pos (β i + ∑ j : Fin n, θ j i * (z j : ℝ))]

/-- Concrete two-gene mutual-repression toggle switch network from Section 4 (`fig4`, line 284):
$d_{0,i} = 0.7$, $d_{1,i} = 0.14$, $k_{0,i} = 0.07$, $k_{1,i} = 1.4$, mutual repression
$\theta_{12} = \theta_{21} = -1$, basal drive $\beta_i = 2$, and global rate $\lambda = 2.8$. -/
def toggleSwitchNetwork : BurstyGeneNetwork 2 where
  d0 _ := 7 / 10
  s1 _ := 1
  d1 _ := 14 / 100
  b _ := 1 / 10
  kOn := logisticKOn (fun _ ↦ 7 / 100) (fun _ ↦ 14 / 10) (fun _ ↦ 2)
    (fun j i ↦ if j = i then 0 else -1)
  rateBound := 28 / 10
  d0_pos _ := by norm_num
  s1_nonneg _ := by norm_num
  d1_pos _ := by norm_num
  d0_ne_d1 _ := by norm_num
  b_pos _ := by norm_num
  kOn_continuous i := continuous_logisticKOn _ _ _ _ i
  kOn_nonneg i z := logisticKOn_nonneg (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) i z
  rateBound_pos := by norm_num
  sum_kOn_le_rateBound z := by
    rw [Fin.sum_univ_two]
    have h0 : logisticKOn (fun _ ↦ 7 / 100) (fun _ ↦ 14 / 10) (fun _ ↦ 2)
        (fun j i ↦ if j = i then 0 else -1) 0 z ≤ 14 / 10 :=
      logisticKOn_le (fun _ ↦ by norm_num) 0 z
    have h1 : logisticKOn (fun _ ↦ 7 / 100) (fun _ ↦ 14 / 10) (fun _ ↦ 2)
        (fun j i ↦ if j = i then 0 else -1) 1 z ≤ 14 / 10 :=
      logisticKOn_le (fun _ ↦ by norm_num) 1 z
    linarith

end

end Papers.arxiv_2507_01922
