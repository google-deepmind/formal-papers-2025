module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parul Tiwari, Malavika Smitha, Hammed
   Olawale Fatoyinbo, "Stochastic Modelling and Analysis of Within-Farm Highly Pathogenic Avian
   Influenza Dynamics in Dairy Cattle", arXiv:2512.15118, https://arxiv.org/abs/2512.15118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Basic.Real.Basic

/-!
# Within-Farm HPAI ($SEI_sI_aR$–$B$) Model Formulation and Lipschitz Regularity

Defines the epidemiological rate parameters, canonical six-compartment state space
`EuclideanSpace ℝ (Fin 6)` corresponding to $(S, E, I_s, I_a, R, B)$, the deterministic
$SEI_sI_aR$–$B$ drift vector field, the five-dimensional multiplicative Itô diffusion
coefficients, box-clamped globally Lipschitz truncations on `EuclideanSpace ℝ (Fin 6)`, and the
parameter sets from the numerical section.

## Main declarations

* `Papers.arxiv_2512_15118.idxS`, `idxE`, `idxIs`, `idxIa`, `idxR`, `idxB`: canonical
  compartment indices in `Fin 6`.
* `Papers.arxiv_2512_15118.EpidemiologicalRates`, `NonnegRates`: 19 model rates and noise
  intensities together with nonnegativity and proportion (`0 ≤ ν ≤ 1`) hypotheses.
* `Papers.arxiv_2512_15118.totalPop`, `forceOfInfection`, `odeDrift`, `sdeDiff`,
  `truncatedOdeDrift`, `truncatedSdeDiff`.
* `Papers.arxiv_2512_15118.lipschitzWith_truncatedOdeDrift`,
  `Papers.arxiv_2512_15118.lipschitzWith_truncatedSdeDiff`: global Lipschitz constants on
  `EuclideanSpace ℝ (Fin 6)` for box-truncated vector fields when `NonnegRates p` and `0 < p.K`.
* `Papers.arxiv_2512_15118.baselineRates`, `endemicRates`: concrete parameter sets from the
  numerical experiments (`DFE` subcritical and `EE` supercritical regimes).

## Source correspondence

* `main.tex` (`arXiv:2512.15118v1`, Section 2):
  * Eq. (1), Figure 1, Table 1:
    `EpidemiologicalRates`, `totalPop`, `forceOfInfection`, `odeDrift`.
  * Eq. (2) and Eq. (3): `sdeDiff`.
  * Section 3.1.1 (Eq. (4) local Lipschitz claim): `lipschitzWith_truncatedOdeDrift`,
    `lipschitzWith_truncatedSdeDiff`.
  * Table 2: `baselineRates`, `endemicRates`.

## Formalization Notes

* Table 1 (`main.tex:258`) describes $d$ in prose as symptomatic mortality while Eq. (1),
  Figure 1, Eq. (3), and Eq. (10) apply $d$ to both $I_s$ and $I_a$; our model equations follow
  Eq. (1) and Eq. (3).
* Table 2 (`main.tex:661-700`) omits printing a row for the asymptomatic noise intensity
  $\sigma_a$ (field `sigmaIa` in `EpidemiologicalRates`, present in Eq. (2) and Eq. (3)). In
  `baselineRates`, we set `sigmaIa := 5 / 100` to match the uniform baseline noise intensity `0.05`
  printed for every other compartment ($\sigma_S = \sigma_e = \sigma_s = \sigma_B = 0.05$) and used
  in Section 4.2 (`main.tex:777`, $\sigma_k = 0.050$ for $k = S, E, I_a, I_s$).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_15118

open Real Set
open scoped NNReal

/-! ## Compartment Indices and Parameter Records -/

/-- Compartment index for susceptible cattle $S$. -/
abbrev idxS : Fin 6 := 0

/-- Compartment index for exposed cattle $E$. -/
abbrev idxE : Fin 6 := 1

/-- Compartment index for symptomatic infectious cattle $I_s$. -/
abbrev idxIs : Fin 6 := 2

/-- Compartment index for asymptomatic infectious cattle $I_a$. -/
abbrev idxIa : Fin 6 := 3

/-- Compartment index for removed / recovered cattle $R$. -/
abbrev idxR : Fin 6 := 4

/-- Compartment index for the environmental pathogen load $B$. -/
abbrev idxB : Fin 6 := 5

/-- Complete collection of deterministic transition, shedding, environmental, and multiplicative
noise intensities for the $SEI_sI_aR$–$B$ cattle HPAI model. -/
@[ext]
structure EpidemiologicalRates : Type where
  /-- Susceptible recruitment rate $\Lambda$. -/
  Lambda : ℝ
  /-- Natural cattle mortality rate $\mu$. -/
  mu : ℝ
  /-- Symptomatic direct transmission rate $\beta_s$. -/
  betaS : ℝ
  /-- Asymptomatic direct transmission rate $\beta_a$. -/
  betaA : ℝ
  /-- Environmental transmission rate $\beta_B$. -/
  betaB : ℝ
  /-- Half-saturation constant $K$ for environmental infection. -/
  K : ℝ
  /-- Exposed-to-infectious progression rate $\sigma$. -/
  sigma : ℝ
  /-- Proportion $\nu \in [0, 1]$ of progressing cattle becoming symptomatic. -/
  nu : ℝ
  /-- Removal rate $\gamma$ of symptomatic cattle. -/
  gamma : ℝ
  /-- Removal rate $\delta$ of asymptomatic cattle. -/
  delta : ℝ
  /-- Disease-induced mortality rate $d$. -/
  d : ℝ
  /-- Viral shedding rate $\omega_s$ from symptomatic cattle. -/
  omegaS : ℝ
  /-- Viral shedding rate $\omega_a$ from asymptomatic cattle. -/
  omegaA : ℝ
  /-- Environmental pathogen decay rate $\varepsilon$. -/
  epsilon : ℝ
  /-- Multiplicative noise intensity $\sigma_S$ for compartment $S$. -/
  sigmaS : ℝ
  /-- Multiplicative noise intensity $\sigma_E$ (or $\sigma_e$) for compartment $E$. -/
  sigmaE : ℝ
  /-- Multiplicative noise intensity $\sigma_s$ for compartment $I_s$. -/
  sigmaIs : ℝ
  /-- Multiplicative noise intensity $\sigma_a$ for compartment $I_a$. -/
  sigmaIa : ℝ
  /-- Multiplicative noise intensity $\sigma_B$ for environmental compartment $B$. -/
  sigmaB : ℝ

/-- Standing biological nonnegativity hypotheses on `EpidemiologicalRates`: every rate and noise
intensity is nonnegative and the symptomatic fraction satisfies `0 ≤ ν ≤ 1`. -/
structure NonnegRates (p : EpidemiologicalRates) : Prop where
  Lambda_nonneg : 0 ≤ p.Lambda
  mu_nonneg : 0 ≤ p.mu
  betaS_nonneg : 0 ≤ p.betaS
  betaA_nonneg : 0 ≤ p.betaA
  betaB_nonneg : 0 ≤ p.betaB
  K_nonneg : 0 ≤ p.K
  sigma_nonneg : 0 ≤ p.sigma
  nu_nonneg : 0 ≤ p.nu
  nu_le_one : p.nu ≤ 1
  gamma_nonneg : 0 ≤ p.gamma
  delta_nonneg : 0 ≤ p.delta
  d_nonneg : 0 ≤ p.d
  omegaS_nonneg : 0 ≤ p.omegaS
  omegaA_nonneg : 0 ≤ p.omegaA
  epsilon_nonneg : 0 ≤ p.epsilon
  sigmaS_nonneg : 0 ≤ p.sigmaS
  sigmaE_nonneg : 0 ≤ p.sigmaE
  sigmaIs_nonneg : 0 ≤ p.sigmaIs
  sigmaIa_nonneg : 0 ≤ p.sigmaIa
  sigmaB_nonneg : 0 ≤ p.sigmaB

lemma NonnegRates.one_sub_nu_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p) :
    0 ≤ 1 - p.nu := sub_nonneg.mpr hp.nu_le_one

lemma NonnegRates.sigma_add_mu_pos {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) : 0 < p.sigma + p.mu :=
  add_pos_of_nonneg_of_pos hp.sigma_nonneg hmu

lemma NonnegRates.exitIs_pos {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) : 0 < p.mu + p.d + p.gamma :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hmu hp.d_nonneg) hp.gamma_nonneg

lemma NonnegRates.exitIa_pos {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) : 0 < p.mu + p.d + p.delta :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hmu hp.d_nonneg) hp.delta_nonneg

/-! ## Compartmental State Functions, Drift, and Diffusion -/

/-- Total live cattle population $N = S + E + I_s + I_a + R$. -/
def totalPop (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  x idxS + x idxE + x idxIs + x idxIa + x idxR

theorem totalPop_def (x : EuclideanSpace ℝ (Fin 6)) :
    totalPop x = x idxS + x idxE + x idxIs + x idxIa + x idxR := by rfl

@[simp, grind =]
theorem totalPop_apply (x : EuclideanSpace ℝ (Fin 6)) :
    totalPop x = x 0 + x 1 + x 2 + x 3 + x 4 := by rfl

theorem totalPop_nonneg {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.nonnegOrthant (Fin 6)) :
    0 ≤ totalPop x := by
  rw [ODE.mem_nonnegOrthant_iff] at hx
  rw [totalPop_apply]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hx 0) (hx 1)) (hx 2)) (hx 3)) (hx 4)

/-- Instantaneous force of infection
$\lambda(x) = \beta_s I_s / N + \beta_a I_a / N + \beta_B B / (K + B)$. -/
def forceOfInfection (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  p.betaS * (x idxIs / totalPop x) + p.betaA * (x idxIa / totalPop x) +
    p.betaB * (x idxB / (p.K + x idxB))

theorem forceOfInfection_def (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    forceOfInfection p x = p.betaS * (x idxIs / totalPop x) +
      p.betaA * (x idxIa / totalPop x) + p.betaB * (x idxB / (p.K + x idxB)) := by rfl

@[simp, grind =]
theorem forceOfInfection_apply (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    forceOfInfection p x = p.betaS * (x 2 / totalPop x) + p.betaA * (x 3 / totalPop x) +
      p.betaB * (x 5 / (p.K + x 5)) := by rfl

theorem forceOfInfection_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.nonnegOrthant (Fin 6)) :
    0 ≤ forceOfInfection p x := by
  rw [ODE.mem_nonnegOrthant_iff] at hx
  have hN : 0 ≤ totalPop x := totalPop_nonneg (ODE.mem_nonnegOrthant_iff.mpr hx)
  have hKB : 0 ≤ p.K + x 5 := add_nonneg hK.le (hx 5)
  rw [forceOfInfection_apply]
  exact add_nonneg
    (add_nonneg (mul_nonneg hp.betaS_nonneg (div_nonneg (hx 2) hN))
      (mul_nonneg hp.betaA_nonneg (div_nonneg (hx 3) hN)))
    (mul_nonneg hp.betaB_nonneg (div_nonneg (hx 5) hKB))

theorem forceOfInfection_le {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.nonnegOrthant (Fin 6)) :
    forceOfInfection p x ≤ p.betaS + p.betaA + p.betaB := by
  rw [ODE.mem_nonnegOrthant_iff] at hx
  have h2 : x 2 / totalPop x ≤ 1 := by
    by_cases hN : totalPop x = 0
    · rw [hN, div_zero]; exact zero_le_one
    · have hN_pos : 0 < totalPop x :=
        lt_of_le_of_ne (totalPop_nonneg (ODE.mem_nonnegOrthant_iff.mpr hx)) (Ne.symm hN)
      rw [div_le_one hN_pos, totalPop_apply]
      linarith [hx 0, hx 1, hx 3, hx 4]
  have h3 : x 3 / totalPop x ≤ 1 := by
    by_cases hN : totalPop x = 0
    · rw [hN, div_zero]; exact zero_le_one
    · have hN_pos : 0 < totalPop x :=
        lt_of_le_of_ne (totalPop_nonneg (ODE.mem_nonnegOrthant_iff.mpr hx)) (Ne.symm hN)
      rw [div_le_one hN_pos, totalPop_apply]
      linarith [hx 0, hx 1, hx 2, hx 4]
  have h5 : x 5 / (p.K + x 5) ≤ 1 := by
    rw [div_le_one (add_pos_of_pos_of_nonneg hK (hx 5))]
    linarith
  rw [forceOfInfection_apply]
  calc p.betaS * (x 2 / totalPop x) + p.betaA * (x 3 / totalPop x) +
        p.betaB * (x 5 / (p.K + x 5))
      ≤ p.betaS * 1 + p.betaA * 1 + p.betaB * 1 := by
        have := hp.betaS_nonneg; have := hp.betaA_nonneg; have := hp.betaB_nonneg
        gcongr
    _ = p.betaS + p.betaA + p.betaB := by ring

/-- Deterministic $SEI_sI_aR$–$B$ drift vector field on `EuclideanSpace ℝ (Fin 6)`. -/
def odeDrift (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![
    p.Lambda - forceOfInfection p x * x idxS - p.mu * x idxS,
    forceOfInfection p x * x idxS - p.sigma * x idxE - p.mu * x idxE,
    p.nu * p.sigma * x idxE - (p.mu + p.d + p.gamma) * x idxIs,
    (1 - p.nu) * p.sigma * x idxE - (p.mu + p.d + p.delta) * x idxIa,
    p.gamma * x idxIs + p.delta * x idxIa - p.mu * x idxR,
    p.omegaS * x idxIs + p.omegaA * x idxIa - p.epsilon * x idxB
  ]

theorem odeDrift_def (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    odeDrift p x = WithLp.toLp 2 ![
      p.Lambda - forceOfInfection p x * x idxS - p.mu * x idxS,
      forceOfInfection p x * x idxS - p.sigma * x idxE - p.mu * x idxE,
      p.nu * p.sigma * x idxE - (p.mu + p.d + p.gamma) * x idxIs,
      (1 - p.nu) * p.sigma * x idxE - (p.mu + p.d + p.delta) * x idxIa,
      p.gamma * x idxIs + p.delta * x idxIa - p.mu * x idxR,
      p.omegaS * x idxIs + p.omegaA * x idxIa - p.epsilon * x idxB
    ] := by rfl

@[simp, grind =]
theorem odeDrift_apply_S (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    odeDrift p x 0 = p.Lambda - forceOfInfection p x * x 0 - p.mu * x 0 := by rfl

@[simp, grind =]
theorem odeDrift_apply_E (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    odeDrift p x 1 = forceOfInfection p x * x 0 - p.sigma * x 1 - p.mu * x 1 := by rfl

@[simp, grind =]
theorem odeDrift_apply_Is (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    odeDrift p x 2 = p.nu * p.sigma * x 1 - (p.mu + p.d + p.gamma) * x 2 := by rfl

@[simp, grind =]
theorem odeDrift_apply_Ia (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    odeDrift p x 3 = (1 - p.nu) * p.sigma * x 1 - (p.mu + p.d + p.delta) * x 3 := by rfl

@[simp, grind =]
theorem odeDrift_apply_R (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    odeDrift p x 4 = p.gamma * x 2 + p.delta * x 3 - p.mu * x 4 := by rfl

@[simp, grind =]
theorem odeDrift_apply_B (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    odeDrift p x 5 = p.omegaS * x 2 + p.omegaA * x 3 - p.epsilon * x 5 := by rfl

/-- Boundary inwardness of `odeDrift` on `ODE.nonnegOrthant (Fin 6)`: whenever $x \ge 0$ and
$x_i = 0$, the $i$-th drift component is nonnegative. -/
theorem odeDrift_inward {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.nonnegOrthant (Fin 6))
    (i : Fin 6) (hxi : x i = 0) : 0 ≤ odeDrift p x i := by
  have hfoi := forceOfInfection_nonneg hp hK hx
  rw [ODE.mem_nonnegOrthant_iff] at hx
  have hL := hp.Lambda_nonneg; have hsig := hp.sigma_nonneg; have hnu0 := hp.nu_nonneg
  have hnu1 := hp.one_sub_nu_nonneg; have hgam := hp.gamma_nonneg; have hdel := hp.delta_nonneg
  have hows := hp.omegaS_nonneg; have howa := hp.omegaA_nonneg
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
  fin_cases i
  · simp only [Fin.zero_eta, odeDrift_apply_S] at hxi ⊢; rw [hxi]; simpa using hL
  · simp only [Fin.mk_one, odeDrift_apply_E] at hxi ⊢; rw [hxi]; simpa using mul_nonneg hfoi hx0
  · simp only [Fin.reduceFinMk, odeDrift_apply_Is] at hxi ⊢
    rw [hxi]; simpa using mul_nonneg (mul_nonneg hnu0 hsig) hx1
  · simp only [Fin.reduceFinMk, odeDrift_apply_Ia] at hxi ⊢
    rw [hxi]; simpa using mul_nonneg (mul_nonneg hnu1 hsig) hx1
  · simp only [Fin.reduceFinMk, odeDrift_apply_R] at hxi ⊢
    rw [hxi]; simpa using add_nonneg (mul_nonneg hgam hx2) (mul_nonneg hdel hx3)
  · simp only [Fin.reduceFinMk, odeDrift_apply_B] at hxi ⊢
    rw [hxi]; simpa using add_nonneg (mul_nonneg hows hx2) (mul_nonneg howa hx3)

/-- Exact algebraic sum of the five host drift components:
$(dS + dE + dI_s + dI_a + dR)/dt = \Lambda - \mu N - d(I_s + I_a)$. -/
theorem sum_host_odeDrift (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) :
    odeDrift p x 0 + odeDrift p x 1 + odeDrift p x 2 + odeDrift p x 3 + odeDrift p x 4 =
      p.Lambda - p.mu * totalPop x - p.d * (x 2 + x 3) := by
  simp only [odeDrift_apply_S, odeDrift_apply_E, odeDrift_apply_Is, odeDrift_apply_Ia,
    odeDrift_apply_R, totalPop_apply]
  ring

/-- Five-channel multiplicative Itô diffusion vector field (`k : Fin 5` corresponding to
$(W_S, W_e, W_s, W_a, W_B)$; the removed compartment $R$ has zero diffusion). -/
def sdeDiff (p : EpidemiologicalRates) (k : Fin 5) (x : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun i : Fin 6 ↦
    match k, i with
    | 0, 0 => p.sigmaS * x 0
    | 1, 1 => p.sigmaE * x 1
    | 2, 2 => p.sigmaIs * x 2
    | 3, 3 => p.sigmaIa * x 3
    | 4, 5 => p.sigmaB * x 5
    | _, _ => 0

theorem sdeDiff_def (p : EpidemiologicalRates) (k : Fin 5) (x : EuclideanSpace ℝ (Fin 6)) :
    sdeDiff p k x = WithLp.toLp 2 fun i : Fin 6 ↦
      match k, i with
      | 0, 0 => p.sigmaS * x 0
      | 1, 1 => p.sigmaE * x 1
      | 2, 2 => p.sigmaIs * x 2
      | 3, 3 => p.sigmaIa * x 3
      | 4, 5 => p.sigmaB * x 5
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem sdeDiff_apply (p : EpidemiologicalRates) (k : Fin 5) (x : EuclideanSpace ℝ (Fin 6))
    (i : Fin 6) :
    sdeDiff p k x i =
      match k, i with
      | 0, 0 => p.sigmaS * x 0
      | 1, 1 => p.sigmaE * x 1
      | 2, 2 => p.sigmaIs * x 2
      | 3, 3 => p.sigmaIa * x 3
      | 4, 5 => p.sigmaB * x 5
      | _, _ => 0 := by rfl

/-- Box-truncated deterministic drift `x ↦ odeDrift p (ODE.clampCube hR x)` on `[0, R]^6`. -/
def truncatedOdeDrift (p : EpidemiologicalRates) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  odeDrift p (ODE.clampCube hR x)

theorem truncatedOdeDrift_def (p : EpidemiologicalRates) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin 6)) :
    truncatedOdeDrift p hR x = odeDrift p (ODE.clampCube hR x) := by rfl

@[simp, grind =]
theorem truncatedOdeDrift_apply (p : EpidemiologicalRates) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    truncatedOdeDrift p hR x i = odeDrift p (ODE.clampCube hR x) i := by rfl

theorem truncatedOdeDrift_eq_odeDrift {p : EpidemiologicalRates} {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.boxCube (Fin 6) 0 R) :
    truncatedOdeDrift p hR x = odeDrift p x := by
  rw [truncatedOdeDrift_def, ODE.clampCube_eq_self hR hx]

/-- Box-truncated stochastic diffusion `x ↦ sdeDiff p k (ODE.clampCube hR x)` on `[0, R]^6`. -/
def truncatedSdeDiff (p : EpidemiologicalRates) {R : ℝ} (hR : 0 ≤ R) (k : Fin 5)
    (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  sdeDiff p k (ODE.clampCube hR x)

theorem truncatedSdeDiff_def (p : EpidemiologicalRates) {R : ℝ} (hR : 0 ≤ R) (k : Fin 5)
    (x : EuclideanSpace ℝ (Fin 6)) :
    truncatedSdeDiff p hR k x = sdeDiff p k (ODE.clampCube hR x) := by rfl

@[simp, grind =]
theorem truncatedSdeDiff_apply (p : EpidemiologicalRates) {R : ℝ} (hR : 0 ≤ R) (k : Fin 5)
    (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    truncatedSdeDiff p hR k x i = sdeDiff p k (ODE.clampCube hR x) i := by rfl

theorem truncatedSdeDiff_eq_sdeDiff {p : EpidemiologicalRates} {R : ℝ} (hR : 0 ≤ R)
    {k : Fin 5} {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.boxCube (Fin 6) 0 R) :
    truncatedSdeDiff p hR k x = sdeDiff p k x := by
  rw [truncatedSdeDiff_def, ODE.clampCube_eq_self hR hx]

/-! ## Global Lipschitz Estimates for Box-Truncated Drift and Diffusion -/

private lemma abs_ratio_mul_sub_le {a b N1 c d N2 : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (haN : a ≤ N1) (hbN : b ≤ N1)
    (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (hcN : c ≤ N2) (hdN : d ≤ N2) :
    |a * b / N1 - c * d / N2| ≤ |a - c| + |b - d| + |N1 - N2| := by
  by_cases hN1 : N1 = 0
  · have ha : a = 0 := le_antisymm (hN1 ▸ haN) ha0
    have hb : b = 0 := le_antisymm (hN1 ▸ hbN) hb0
    have hN2_nonneg : 0 ≤ N2 := hc0.trans hcN
    by_cases hN2 : N2 = 0
    · have hc : c = 0 := le_antisymm (hN2 ▸ hcN) hc0
      have hd : d = 0 := le_antisymm (hN2 ▸ hdN) hd0
      simp [hN1, hN2, ha, hb, hc, hd]
    · have hN2_pos : 0 < N2 := lt_of_le_of_ne hN2_nonneg (Ne.symm hN2)
      have hc_div : c / N2 ≤ 1 := (div_le_one hN2_pos).mpr hcN
      calc |a * b / N1 - c * d / N2|
          = (c / N2) * d := by
            rw [ha, hb, zero_mul, zero_div, zero_sub, abs_neg,
              abs_of_nonneg (div_nonneg (mul_nonneg hc0 hd0) hN2_nonneg)]
            ring
        _ ≤ 1 * d := mul_le_mul_of_nonneg_right hc_div hd0
        _ = |b - d| := by rw [one_mul, hb, zero_sub, abs_neg, abs_of_nonneg hd0]
        _ ≤ |a - c| + |b - d| + |N1 - N2| := by linarith [abs_nonneg (a - c), abs_nonneg (N1 - N2)]
  · have hN1_pos : 0 < N1 := lt_of_le_of_ne (ha0.trans haN) (Ne.symm hN1)
    by_cases hN2 : N2 = 0
    · have hc : c = 0 := le_antisymm (hN2 ▸ hcN) hc0
      have hd : d = 0 := le_antisymm (hN2 ▸ hdN) hd0
      have hb_div : b / N1 ≤ 1 := (div_le_one hN1_pos).mpr hbN
      calc |a * b / N1 - c * d / N2|
          = a * (b / N1) := by
            rw [hc, hd, zero_mul, zero_div, sub_zero,
              abs_of_nonneg (div_nonneg (mul_nonneg ha0 hb0) hN1_pos.le)]
            ring
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left hb_div ha0
        _ = |a - c| := by rw [mul_one, hc, sub_zero, abs_of_nonneg ha0]
        _ ≤ |a - c| + |b - d| + |N1 - N2| := by linarith [abs_nonneg (b - d), abs_nonneg (N1 - N2)]
    · have hN2_pos : 0 < N2 := lt_of_le_of_ne (hc0.trans hcN) (Ne.symm hN2)
      have hid : a * b / N1 - c * d / N2 =
          (a - c) * (b / N1) + (c / N2) * (b - d) + (b / N1) * (c / N2) * (N2 - N1) := by
        field_simp
        ring
      have hb_le1 : |b / N1| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg hb0 hN1_pos.le)]
        exact (div_le_one hN1_pos).mpr hbN
      have hc_le1 : |c / N2| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg hc0 hN2_pos.le)]
        exact (div_le_one hN2_pos).mpr hcN
      have hmul_le1 : |b / N1| * |c / N2| ≤ 1 := by
        simpa using mul_le_mul hb_le1 hc_le1 (abs_nonneg _) zero_le_one
      rw [hid]
      calc |(a - c) * (b / N1) + (c / N2) * (b - d) + (b / N1) * (c / N2) * (N2 - N1)|
          ≤ |(a - c) * (b / N1) + (c / N2) * (b - d)| + |(b / N1) * (c / N2) * (N2 - N1)| :=
            abs_add_le _ _
        _ ≤ (|(a - c) * (b / N1)| + |(c / N2) * (b - d)|) +
              |(b / N1) * (c / N2) * (N2 - N1)| := by
            gcongr; exact abs_add_le _ _
        _ = |a - c| * |b / N1| + |c / N2| * |b - d| + (|b / N1| * |c / N2|) * |N2 - N1| := by
            simp only [abs_mul]
        _ ≤ |a - c| * 1 + 1 * |b - d| + 1 * |N2 - N1| := by gcongr
        _ = |a - c| + |b - d| + |N1 - N2| := by rw [abs_sub_comm N2 N1]; ring

private lemma abs_sat_mul_sub_le {K R a b c d : ℝ} (hK : 0 < K)
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hcR : c ≤ R) (hd0 : 0 ≤ d) :
    |a * (b / (K + b)) - c * (d / (K + d))| ≤ |a - c| + (R / K) * |b - d| := by
  have hKb : 0 < K + b := add_pos_of_pos_of_nonneg hK hb0
  have hKd : 0 < K + d := add_pos_of_pos_of_nonneg hK hd0
  have hR0 : 0 ≤ R := hc0.trans hcR
  have hid : a * (b / (K + b)) - c * (d / (K + d)) =
      (a - c) * (b / (K + b)) + (c * K / ((K + b) * (K + d))) * (b - d) := by
    field_simp
    ring
  have hb_le1 : |b / (K + b)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hb0 hKb.le), div_le_one hKb]
    linarith
  have hc_le : |c * K / ((K + b) * (K + d))| ≤ R / K := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hc0 hK.le) (mul_pos hKb hKd).le)]
    have hden : K * K ≤ (K + b) * (K + d) := mul_le_mul (by linarith) (by linarith) hK.le hKb.le
    calc c * K / ((K + b) * (K + d))
        ≤ R * K / (K * K) := by
          exact div_le_div₀ (mul_nonneg hR0 hK.le)
            (mul_le_mul_of_nonneg_right hcR hK.le) (mul_pos hK hK) hden
      _ = R / K := by field_simp
  rw [hid]
  calc |(a - c) * (b / (K + b)) + (c * K / ((K + b) * (K + d))) * (b - d)|
      ≤ |(a - c) * (b / (K + b))| + |(c * K / ((K + b) * (K + d))) * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b / (K + b)| + |c * K / ((K + b) * (K + d))| * |b - d| := by
        simp only [abs_mul]
    _ ≤ |a - c| * 1 + (R / K) * |b - d| := by gcongr
    _ = |a - c| + (R / K) * |b - d| := by ring

private lemma coord_sub_le_dist (x y : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    |x i - y i| ≤ dist x y := by
  calc |x i - y i|
      = ‖(x - y) i‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
    _ = dist x y := (dist_eq_norm x y).symm

private lemma totalPop_sub_le_dist (x y : EuclideanSpace ℝ (Fin 6)) :
    |totalPop x - totalPop y| ≤ 5 * dist x y := by
  have heq : totalPop x - totalPop y =
      (x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) + (x 3 - y 3) + (x 4 - y 4) := by
    simp only [totalPop_apply]; ring
  rw [heq]
  calc |(x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) + (x 3 - y 3) + (x 4 - y 4)|
      ≤ |(x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) + (x 3 - y 3)| + |x 4 - y 4| := abs_add_le _ _
    _ ≤ (|(x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2)| + |x 3 - y 3|) + |x 4 - y 4| := by
        gcongr; exact abs_add_le _ _
    _ ≤ ((|(x 0 - y 0) + (x 1 - y 1)| + |x 2 - y 2|) + |x 3 - y 3|) + |x 4 - y 4| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (((|x 0 - y 0| + |x 1 - y 1|) + |x 2 - y 2|) + |x 3 - y 3|) + |x 4 - y 4| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (((dist x y + dist x y) + dist x y) + dist x y) + dist x y := by
        gcongr <;> exact coord_sub_le_dist x y _
    _ = 5 * dist x y := by ring

private lemma dist_clampCube_le {R : ℝ} (hR : 0 ≤ R) (x y : EuclideanSpace ℝ (Fin 6)) :
    dist (ODE.clampCube hR x) (ODE.clampCube hR y) ≤ dist x y := by
  simpa using (ODE.lipschitzWith_one_clampCube (ι := Fin 6) hR).dist_le_mul x y

private lemma forceOfInfection_mul_S_sub_le {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) {R : ℝ} (hR : 0 ≤ R) (x y : EuclideanSpace ℝ (Fin 6)) :
    |forceOfInfection p (ODE.clampCube hR x) * ODE.clampCube hR x 0 -
        forceOfInfection p (ODE.clampCube hR y) * ODE.clampCube hR y 0| ≤
      (7 * p.betaS + 7 * p.betaA + p.betaB * (1 + R / p.K)) * dist x y := by
  set u := ODE.clampCube hR x
  set v := ODE.clampCube hR y
  have hu : ∀ i : Fin 6, 0 ≤ u i ∧ u i ≤ R :=
    ODE.mem_boxCube_iff.mp (ODE.clampCube_mem_boxCube hR x)
  have hv : ∀ i : Fin 6, 0 ≤ v i ∧ v i ≤ R :=
    ODE.mem_boxCube_iff.mp (ODE.clampCube_mem_boxCube hR y)
  have hu0_le : u 0 ≤ totalPop u := by
    rw [totalPop_apply]; linarith [(hu 1).1, (hu 2).1, (hu 3).1, (hu 4).1]
  have hu2_le : u 2 ≤ totalPop u := by
    rw [totalPop_apply]; linarith [(hu 0).1, (hu 1).1, (hu 3).1, (hu 4).1]
  have hu3_le : u 3 ≤ totalPop u := by
    rw [totalPop_apply]; linarith [(hu 0).1, (hu 1).1, (hu 2).1, (hu 4).1]
  have hv0_le : v 0 ≤ totalPop v := by
    rw [totalPop_apply]; linarith [(hv 1).1, (hv 2).1, (hv 3).1, (hv 4).1]
  have hv2_le : v 2 ≤ totalPop v := by
    rw [totalPop_apply]; linarith [(hv 0).1, (hv 1).1, (hv 3).1, (hv 4).1]
  have hv3_le : v 3 ≤ totalPop v := by
    rw [totalPop_apply]; linarith [(hv 0).1, (hv 1).1, (hv 2).1, (hv 4).1]
  have hS : |u 0 * u 2 / totalPop u - v 0 * v 2 / totalPop v| ≤ 7 * dist x y := by
    have h1 := abs_ratio_mul_sub_le (hu 0).1 (hu 2).1 hu0_le hu2_le
      (hv 0).1 (hv 2).1 hv0_le hv2_le
    have hd := dist_clampCube_le hR x y
    calc |u 0 * u 2 / totalPop u - v 0 * v 2 / totalPop v|
        ≤ |u 0 - v 0| + |u 2 - v 2| + |totalPop u - totalPop v| := h1
      _ ≤ dist u v + dist u v + 5 * dist u v := by
          gcongr <;> [exact coord_sub_le_dist u v 0; exact coord_sub_le_dist u v 2;
            exact totalPop_sub_le_dist u v]
      _ = 7 * dist u v := by ring
      _ ≤ 7 * dist x y := by gcongr
  have hA : |u 0 * u 3 / totalPop u - v 0 * v 3 / totalPop v| ≤ 7 * dist x y := by
    have h1 := abs_ratio_mul_sub_le (hu 0).1 (hu 3).1 hu0_le hu3_le
      (hv 0).1 (hv 3).1 hv0_le hv3_le
    have hd := dist_clampCube_le hR x y
    calc |u 0 * u 3 / totalPop u - v 0 * v 3 / totalPop v|
        ≤ |u 0 - v 0| + |u 3 - v 3| + |totalPop u - totalPop v| := h1
      _ ≤ dist u v + dist u v + 5 * dist u v := by
          gcongr <;> [exact coord_sub_le_dist u v 0; exact coord_sub_le_dist u v 3;
            exact totalPop_sub_le_dist u v]
      _ = 7 * dist u v := by ring
      _ ≤ 7 * dist x y := by gcongr
  have hB : |u 0 * (u 5 / (p.K + u 5)) - v 0 * (v 5 / (p.K + v 5))| ≤
      (1 + R / p.K) * dist x y := by
    have h1 := abs_sat_mul_sub_le (a := u 0) hK (hu 5).1 (hv 0).1 (hv 0).2 (hv 5).1
    have hd := dist_clampCube_le hR x y
    calc |u 0 * (u 5 / (p.K + u 5)) - v 0 * (v 5 / (p.K + v 5))|
        ≤ |u 0 - v 0| + (R / p.K) * |u 5 - v 5| := h1
      _ ≤ dist u v + (R / p.K) * dist u v := by
          have hRK : 0 ≤ R / p.K := div_nonneg hR hK.le
          gcongr <;> exact coord_sub_le_dist u v _
      _ = (1 + R / p.K) * dist u v := by ring
      _ ≤ (1 + R / p.K) * dist x y := by
          have h1RK : 0 ≤ 1 + R / p.K := add_nonneg zero_le_one (div_nonneg hR hK.le)
          exact mul_le_mul_of_nonneg_left hd h1RK
  have hid : forceOfInfection p u * u 0 - forceOfInfection p v * v 0 =
      p.betaS * (u 0 * u 2 / totalPop u - v 0 * v 2 / totalPop v) +
      p.betaA * (u 0 * u 3 / totalPop u - v 0 * v 3 / totalPop v) +
      p.betaB * (u 0 * (u 5 / (p.K + u 5)) - v 0 * (v 5 / (p.K + v 5))) := by
    simp only [forceOfInfection_apply]; ring
  rw [hid]
  calc |p.betaS * (u 0 * u 2 / totalPop u - v 0 * v 2 / totalPop v) +
          p.betaA * (u 0 * u 3 / totalPop u - v 0 * v 3 / totalPop v) +
          p.betaB * (u 0 * (u 5 / (p.K + u 5)) - v 0 * (v 5 / (p.K + v 5)))|
      ≤ |p.betaS * (u 0 * u 2 / totalPop u - v 0 * v 2 / totalPop v) +
          p.betaA * (u 0 * u 3 / totalPop u - v 0 * v 3 / totalPop v)| +
        |p.betaB * (u 0 * (u 5 / (p.K + u 5)) - v 0 * (v 5 / (p.K + v 5)))| := abs_add_le _ _
    _ ≤ (|p.betaS * (u 0 * u 2 / totalPop u - v 0 * v 2 / totalPop v)| +
          |p.betaA * (u 0 * u 3 / totalPop u - v 0 * v 3 / totalPop v)|) +
        |p.betaB * (u 0 * (u 5 / (p.K + u 5)) - v 0 * (v 5 / (p.K + v 5)))| := by
        gcongr; exact abs_add_le _ _
    _ = p.betaS * |u 0 * u 2 / totalPop u - v 0 * v 2 / totalPop v| +
          p.betaA * |u 0 * u 3 / totalPop u - v 0 * v 3 / totalPop v| +
          p.betaB * |u 0 * (u 5 / (p.K + u 5)) - v 0 * (v 5 / (p.K + v 5))| := by
        simp only [abs_mul, abs_of_nonneg hp.betaS_nonneg, abs_of_nonneg hp.betaA_nonneg,
          abs_of_nonneg hp.betaB_nonneg]
    _ ≤ p.betaS * (7 * dist x y) + p.betaA * (7 * dist x y) +
          p.betaB * ((1 + R / p.K) * dist x y) := by
        have hbS := hp.betaS_nonneg; have hbA := hp.betaA_nonneg; have hbB := hp.betaB_nonneg
        gcongr
    _ = (7 * p.betaS + 7 * p.betaA + p.betaB * (1 + R / p.K)) * dist x y := by ring

/-- Explicit global Lipschitz constant for `truncatedOdeDrift p hR` on
`EuclideanSpace ℝ (Fin 6)`. -/
theorem lipschitzWith_truncatedOdeDrift {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzWith L (truncatedOdeDrift p hR) := by
  let L_foi : ℝ := 7 * p.betaS + 7 * p.betaA + p.betaB * (1 + R / p.K)
  let L_coord : ℝ := L_foi + 2 * p.sigma + 2 * p.mu + p.d + p.gamma + p.delta +
    p.omegaS + p.omegaA + p.epsilon
  have hL_foi_nn : 0 ≤ L_foi := by
    have := hp.betaS_nonneg; have := hp.betaA_nonneg; have := hp.betaB_nonneg
    positivity
  have hL_coord_nn : 0 ≤ L_coord := by
    have := hp.sigma_nonneg; have := hp.mu_nonneg; have := hp.d_nonneg
    have := hp.gamma_nonneg; have := hp.delta_nonneg; have := hp.omegaS_nonneg
    have := hp.omegaA_nonneg; have := hp.epsilon_nonneg
    positivity
  have hL_tot_nn : 0 ≤ Real.sqrt 6 * L_coord := by positivity
  refine ⟨(Real.sqrt 6 * L_coord).toNNReal, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ hL_tot_nn]
  intro x y
  set u := ODE.clampCube hR x
  set v := ODE.clampCube hR y
  have hd : dist u v ≤ dist x y := dist_clampCube_le hR x y
  have hcoord (i : Fin 6) : |truncatedOdeDrift p hR x i - truncatedOdeDrift p hR y i| ≤
      L_coord * dist x y := by
    have hfoi := forceOfInfection_mul_S_sub_le hp hK hR x y
    have hdu (j : Fin 6) : |u j - v j| ≤ dist x y := (coord_sub_le_dist u v j).trans hd
    have hmu := hp.mu_nonneg; have hsig := hp.sigma_nonneg; have hnu0 := hp.nu_nonneg
    have hnu1 := hp.one_sub_nu_nonneg; have hd0 := hp.d_nonneg; have hgam := hp.gamma_nonneg
    have hdel := hp.delta_nonneg; have hows := hp.omegaS_nonneg; have howa := hp.omegaA_nonneg
    have heps := hp.epsilon_nonneg; have hdist := dist_nonneg (x := x) (y := y)
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hrew : truncatedOdeDrift p hR x 0 - truncatedOdeDrift p hR y 0 =
          -(forceOfInfection p u * u 0 - forceOfInfection p v * v 0) - p.mu * (u 0 - v 0) := by
        simp only [truncatedOdeDrift_apply, odeDrift_apply_S]; ring
      rw [hrew]
      calc |-(forceOfInfection p u * u 0 - forceOfInfection p v * v 0) - p.mu * (u 0 - v 0)|
          ≤ |-(forceOfInfection p u * u 0 - forceOfInfection p v * v 0)| +
              |p.mu * (u 0 - v 0)| := abs_sub _ _
        _ = |forceOfInfection p u * u 0 - forceOfInfection p v * v 0| + p.mu * |u 0 - v 0| := by
            rw [abs_neg, abs_mul, abs_of_nonneg hmu]
        _ ≤ L_foi * dist x y + p.mu * dist x y := by gcongr; exact hdu 0
        _ ≤ L_coord * dist x y := by
            rw [← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ hdist
            dsimp [L_coord]; linarith
    · have hrew : truncatedOdeDrift p hR x 1 - truncatedOdeDrift p hR y 1 =
          (forceOfInfection p u * u 0 - forceOfInfection p v * v 0) -
            (p.sigma + p.mu) * (u 1 - v 1) := by
        simp only [truncatedOdeDrift_apply, odeDrift_apply_E]; ring
      rw [hrew]
      calc |(forceOfInfection p u * u 0 - forceOfInfection p v * v 0) -
              (p.sigma + p.mu) * (u 1 - v 1)|
          ≤ |forceOfInfection p u * u 0 - forceOfInfection p v * v 0| +
              |(p.sigma + p.mu) * (u 1 - v 1)| := abs_sub _ _
        _ = |forceOfInfection p u * u 0 - forceOfInfection p v * v 0| +
              (p.sigma + p.mu) * |u 1 - v 1| := by
            rw [abs_mul, abs_of_nonneg (add_nonneg hsig hmu)]
        _ ≤ L_foi * dist x y + (p.sigma + p.mu) * dist x y := by gcongr; exact hdu 1
        _ ≤ L_coord * dist x y := by
            rw [← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ hdist
            dsimp [L_coord]; linarith
    · have hrew : truncatedOdeDrift p hR x 2 - truncatedOdeDrift p hR y 2 =
          (p.nu * p.sigma) * (u 1 - v 1) - (p.mu + p.d + p.gamma) * (u 2 - v 2) := by
        simp only [truncatedOdeDrift_apply, odeDrift_apply_Is]; ring
      rw [hrew]
      calc |(p.nu * p.sigma) * (u 1 - v 1) - (p.mu + p.d + p.gamma) * (u 2 - v 2)|
          ≤ |(p.nu * p.sigma) * (u 1 - v 1)| + |(p.mu + p.d + p.gamma) * (u 2 - v 2)| :=
            abs_sub _ _
        _ = (p.nu * p.sigma) * |u 1 - v 1| + (p.mu + p.d + p.gamma) * |u 2 - v 2| := by
            simp only [abs_mul, abs_of_nonneg hnu0, abs_of_nonneg hsig,
              abs_of_nonneg (add_nonneg (add_nonneg hmu hd0) hgam)]
        _ ≤ (p.nu * p.sigma) * dist x y + (p.mu + p.d + p.gamma) * dist x y := by
            gcongr <;> [exact hdu 1; exact hdu 2]
        _ ≤ L_coord * dist x y := by
            rw [← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ hdist
            have hnu_sig : p.nu * p.sigma ≤ 1 * p.sigma :=
              mul_le_mul_of_nonneg_right hp.nu_le_one hsig
            dsimp [L_coord]; linarith
    · have hrew : truncatedOdeDrift p hR x 3 - truncatedOdeDrift p hR y 3 =
          ((1 - p.nu) * p.sigma) * (u 1 - v 1) - (p.mu + p.d + p.delta) * (u 3 - v 3) := by
        simp only [truncatedOdeDrift_apply, odeDrift_apply_Ia]; ring
      rw [hrew]
      calc |((1 - p.nu) * p.sigma) * (u 1 - v 1) - (p.mu + p.d + p.delta) * (u 3 - v 3)|
          ≤ |((1 - p.nu) * p.sigma) * (u 1 - v 1)| + |(p.mu + p.d + p.delta) * (u 3 - v 3)| :=
            abs_sub _ _
        _ = ((1 - p.nu) * p.sigma) * |u 1 - v 1| + (p.mu + p.d + p.delta) * |u 3 - v 3| := by
            simp only [abs_mul, abs_of_nonneg hnu1, abs_of_nonneg hsig,
              abs_of_nonneg (add_nonneg (add_nonneg hmu hd0) hdel)]
        _ ≤ ((1 - p.nu) * p.sigma) * dist x y + (p.mu + p.d + p.delta) * dist x y := by
            gcongr <;> [exact hdu 1; exact hdu 3]
        _ ≤ L_coord * dist x y := by
            rw [← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ hdist
            have h1nu_sig : (1 - p.nu) * p.sigma ≤ 1 * p.sigma :=
              mul_le_mul_of_nonneg_right (by linarith) hsig
            dsimp [L_coord]; linarith
    · have hrew : truncatedOdeDrift p hR x 4 - truncatedOdeDrift p hR y 4 =
          p.gamma * (u 2 - v 2) + p.delta * (u 3 - v 3) - p.mu * (u 4 - v 4) := by
        simp only [truncatedOdeDrift_apply, odeDrift_apply_R]; ring
      rw [hrew]
      calc |p.gamma * (u 2 - v 2) + p.delta * (u 3 - v 3) - p.mu * (u 4 - v 4)|
          ≤ |p.gamma * (u 2 - v 2) + p.delta * (u 3 - v 3)| + |p.mu * (u 4 - v 4)| := abs_sub _ _
        _ ≤ (|p.gamma * (u 2 - v 2)| + |p.delta * (u 3 - v 3)|) + |p.mu * (u 4 - v 4)| := by
            gcongr; exact abs_add_le _ _
        _ = p.gamma * |u 2 - v 2| + p.delta * |u 3 - v 3| + p.mu * |u 4 - v 4| := by
            simp only [abs_mul, abs_of_nonneg hgam, abs_of_nonneg hdel, abs_of_nonneg hmu]
        _ ≤ p.gamma * dist x y + p.delta * dist x y + p.mu * dist x y := by
            gcongr <;> [exact hdu 2; exact hdu 3; exact hdu 4]
        _ ≤ L_coord * dist x y := by
            rw [← add_mul, ← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ hdist
            dsimp [L_coord]; linarith
    · have hrew : truncatedOdeDrift p hR x 5 - truncatedOdeDrift p hR y 5 =
          p.omegaS * (u 2 - v 2) + p.omegaA * (u 3 - v 3) - p.epsilon * (u 5 - v 5) := by
        simp only [truncatedOdeDrift_apply, odeDrift_apply_B]; ring
      rw [hrew]
      calc |p.omegaS * (u 2 - v 2) + p.omegaA * (u 3 - v 3) - p.epsilon * (u 5 - v 5)|
          ≤ |p.omegaS * (u 2 - v 2) + p.omegaA * (u 3 - v 3)| + |p.epsilon * (u 5 - v 5)| :=
            abs_sub _ _
        _ ≤ (|p.omegaS * (u 2 - v 2)| + |p.omegaA * (u 3 - v 3)|) + |p.epsilon * (u 5 - v 5)| := by
            gcongr; exact abs_add_le _ _
        _ = p.omegaS * |u 2 - v 2| + p.omegaA * |u 3 - v 3| + p.epsilon * |u 5 - v 5| := by
            simp only [abs_mul, abs_of_nonneg hows, abs_of_nonneg howa, abs_of_nonneg heps]
        _ ≤ p.omegaS * dist x y + p.omegaA * dist x y + p.epsilon * dist x y := by
            gcongr <;> [exact hdu 2; exact hdu 3; exact hdu 5]
        _ ≤ L_coord * dist x y := by
            rw [← add_mul, ← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ hdist
            dsimp [L_coord]; linarith
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin 6, dist (truncatedOdeDrift p hR x i) (truncatedOdeDrift p hR y i) ^ 2 ≤
      6 * (L_coord * dist x y) ^ 2 := by
    calc ∑ i : Fin 6, dist (truncatedOdeDrift p hR x i) (truncatedOdeDrift p hR y i) ^ 2
        ≤ ∑ _i : Fin 6, (L_coord * dist x y) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.dist_eq]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = 6 * (L_coord * dist x y) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin 6,
          dist (truncatedOdeDrift p hR x i) (truncatedOdeDrift p hR y i) ^ 2)
      ≤ Real.sqrt (6 * (L_coord * dist x y) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt 6 * (L_coord * dist x y) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg hL_coord_nn dist_nonneg)]
    _ = Real.sqrt 6 * L_coord * dist x y := by ring

/-- Global Lipschitz constant for each diffusion channel `truncatedSdeDiff p hR k`. -/
theorem lipschitzWith_truncatedSdeDiff {p : EpidemiologicalRates} (hp : NonnegRates p)
    {R : ℝ} (hR : 0 ≤ R) (k : Fin 5) :
    ∃ L : ℝ≥0, LipschitzWith L (truncatedSdeDiff p hR k) := by
  let σ_max : ℝ := max (max p.sigmaS p.sigmaE) (max p.sigmaIs (max p.sigmaIa p.sigmaB))
  have hσ_max_nn : 0 ≤ σ_max := by
    have := hp.sigmaS_nonneg; positivity
  refine ⟨σ_max.toNNReal, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ hσ_max_nn]
  intro x y
  set u := ODE.clampCube hR x
  set v := ODE.clampCube hR y
  have hd : dist u v ≤ dist x y := dist_clampCube_le hR x y
  have hcoord (i : Fin 6) : |truncatedSdeDiff p hR k x i - truncatedSdeDiff p hR k y i| ≤
      σ_max * |u i - v i| := by
    have hS := hp.sigmaS_nonneg; have hE := hp.sigmaE_nonneg; have hIs := hp.sigmaIs_nonneg
    have hIa := hp.sigmaIa_nonneg; have hB := hp.sigmaB_nonneg
    fin_cases k <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, truncatedSdeDiff_apply,
        sdeDiff_apply, sub_self, abs_zero] <;>
      try positivity
    all_goals
      change |_ * u _ - _ * v _| ≤ _
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    · rw [abs_of_nonneg hS]; exact (le_max_left _ _).trans (le_max_left _ _)
    · rw [abs_of_nonneg hE]; exact (le_max_right _ _).trans (le_max_left _ _)
    · rw [abs_of_nonneg hIs]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [abs_of_nonneg hIa]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [abs_of_nonneg hB]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin 6, dist (truncatedSdeDiff p hR k x i) (truncatedSdeDiff p hR k y i) ^ 2 ≤
      σ_max ^ 2 * ∑ i : Fin 6, dist (u i) (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  calc Real.sqrt (∑ i : Fin 6,
          dist (truncatedSdeDiff p hR k x i) (truncatedSdeDiff p hR k y i) ^ 2)
      ≤ Real.sqrt (σ_max ^ 2 * ∑ i : Fin 6, dist (u i) (v i) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = σ_max * dist u v := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ_max_nn, ← EuclideanSpace.dist_eq]
    _ ≤ σ_max * dist x y := mul_le_mul_of_nonneg_left hd hσ_max_nn

/-- Continuity of `sdeDiff p k` on `EuclideanSpace ℝ (Fin 6)`. -/
theorem continuous_sdeDiff (p : EpidemiologicalRates) (k : Fin 5) :
    Continuous (sdeDiff p k) := by
  have heq : sdeDiff p k = fun x ↦ WithLp.toLp 2 fun i : Fin 6 ↦ sdeDiff p k x i := by
    ext x i; rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hproj (j : Fin 6) : Continuous (fun x : EuclideanSpace ℝ (Fin 6) ↦ x j) :=
    (EuclideanSpace.proj j).continuous
  fin_cases k <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sdeDiff_apply] <;>
    first | exact continuous_const | exact continuous_const.mul (hproj _)

/-- Measurability of `sdeDiff p k` on `EuclideanSpace ℝ (Fin 6)`. -/
theorem measurable_sdeDiff (p : EpidemiologicalRates) (k : Fin 5) :
    Measurable (sdeDiff p k) :=
  (continuous_sdeDiff p k).measurable

/-- Continuity of `odeDrift p` on the entire nonnegative orthant `ODE.nonnegOrthant (Fin 6)`. -/
theorem continuousOn_odeDrift_nonnegOrthant {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) : ContinuousOn (odeDrift p) (ODE.nonnegOrthant (Fin 6)) := by
  intro x hx
  let R : ℝ := ‖x‖ + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨L, hL⟩ := lipschitzWith_truncatedOdeDrift hp hK hR
  have hcont : ContinuousWithinAt (truncatedOdeDrift p hR) (ODE.nonnegOrthant (Fin 6)) x :=
    hL.continuous.continuousAt.continuousWithinAt
  refine hcont.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x zero_lt_one),
      self_mem_nhdsWithin] with y hy_ball hy_orth
    rw [ODE.mem_nonnegOrthant_iff] at hy_orth
    have hy_box : y ∈ ODE.boxCube (Fin 6) 0 R := by
      rw [ODE.mem_boxCube_iff]
      intro i
      refine ⟨hy_orth i, ?_⟩
      have hi : y i ≤ ‖y‖ := (le_abs_self (y i)).trans (by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i)
      have hynorm : ‖y‖ < ‖x‖ + 1 := by
        have hd : dist y x < 1 := hy_ball
        rw [dist_eq_norm] at hd
        linarith [norm_sub_norm_le y x]
      exact hi.trans hynorm.le
    exact (truncatedOdeDrift_eq_odeDrift hR hy_box).symm
  · rw [ODE.mem_nonnegOrthant_iff] at hx
    have hx_box : x ∈ ODE.boxCube (Fin 6) 0 R := by
      rw [ODE.mem_boxCube_iff]
      intro i
      refine ⟨hx i, ?_⟩
      have hi : x i ≤ ‖x‖ := (le_abs_self (x i)).trans (by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
      linarith
    exact (truncatedOdeDrift_eq_odeDrift hR hx_box).symm

/-- Measurability of `odeDrift p` on `EuclideanSpace ℝ (Fin 6)`. -/
theorem measurable_odeDrift (p : EpidemiologicalRates) :
    Measurable (odeDrift p) := by
  have heq : odeDrift p = fun x ↦ WithLp.toLp 2 fun i : Fin 6 ↦ odeDrift p x i := by
    ext x i; rfl
  rw [heq]
  refine (WithLp.measurable_toLp 2 (Fin 6 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hm (j : Fin 6) : Measurable (fun x : EuclideanSpace ℝ (Fin 6) ↦ x j) :=
    (EuclideanSpace.proj j).continuous.measurable
  have hmN : Measurable totalPop := by
    have heqN : totalPop = fun x : EuclideanSpace ℝ (Fin 6) ↦ x 0 + x 1 + x 2 + x 3 + x 4 := by
      ext x; exact totalPop_apply x
    rw [heqN]
    exact (((((hm 0).add (hm 1)).add (hm 2)).add (hm 3)).add (hm 4))
  have hmF : Measurable (forceOfInfection p) := by
    have heqF : forceOfInfection p = fun x : EuclideanSpace ℝ (Fin 6) ↦
        p.betaS * (x 2 / totalPop x) + p.betaA * (x 3 / totalPop x) +
          p.betaB * (x 5 / (p.K + x 5)) := by
      ext x; exact forceOfInfection_apply p x
    rw [heqF]
    exact (((measurable_const.mul ((hm 2).div hmN)).add
      (measurable_const.mul ((hm 3).div hmN))).add
      (measurable_const.mul ((hm 5).div (measurable_const.add (hm 5)))))
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, odeDrift_apply_S, odeDrift_apply_E,
      odeDrift_apply_Is, odeDrift_apply_Ia, odeDrift_apply_R, odeDrift_apply_B] <;>
    fun_prop

/-! ## Concrete Parameter Witnesses from Table 2 -/

/-- Baseline subcritical parameter set from Table 2 (`main.tex:661-700`); Table 2 omits
printing $\sigma_a$, so `sigmaIa` is set to `5 / 100` to match the uniform `0.05` baseline noise
intensity printed for all other compartments and used in Section 4.2 (`main.tex:777`). -/
def baselineRates : EpidemiologicalRates where
  Lambda := 30
  mu := 1 / 100
  betaS := 5 / 1000
  betaA := 4 / 1000
  betaB := 2 / 1000
  K := 500
  sigma := 2 / 10
  nu := 1 / 2
  gamma := 1 / 10
  delta := 5 / 100
  d := 1 / 100
  omegaS := 1 / 2
  omegaA := 4 / 10
  epsilon := 1 / 10
  sigmaS := 5 / 100
  sigmaE := 5 / 100
  sigmaIs := 5 / 100
  sigmaIa := 5 / 100
  sigmaB := 5 / 100

@[simp] theorem baselineRates_Lambda : baselineRates.Lambda = 30 := by rfl
@[simp] theorem baselineRates_mu : baselineRates.mu = 1 / 100 := by rfl
@[simp] theorem baselineRates_betaS : baselineRates.betaS = 5 / 1000 := by rfl
@[simp] theorem baselineRates_betaA : baselineRates.betaA = 4 / 1000 := by rfl
@[simp] theorem baselineRates_betaB : baselineRates.betaB = 2 / 1000 := by rfl
@[simp] theorem baselineRates_K : baselineRates.K = 500 := by rfl
@[simp] theorem baselineRates_sigma : baselineRates.sigma = 2 / 10 := by rfl
@[simp] theorem baselineRates_nu : baselineRates.nu = 1 / 2 := by rfl
@[simp] theorem baselineRates_gamma : baselineRates.gamma = 1 / 10 := by rfl
@[simp] theorem baselineRates_delta : baselineRates.delta = 5 / 100 := by rfl
@[simp] theorem baselineRates_d : baselineRates.d = 1 / 100 := by rfl
@[simp] theorem baselineRates_omegaS : baselineRates.omegaS = 1 / 2 := by rfl
@[simp] theorem baselineRates_omegaA : baselineRates.omegaA = 4 / 10 := by rfl
@[simp] theorem baselineRates_epsilon : baselineRates.epsilon = 1 / 10 := by rfl
@[simp] theorem baselineRates_sigmaS : baselineRates.sigmaS = 5 / 100 := by rfl
@[simp] theorem baselineRates_sigmaE : baselineRates.sigmaE = 5 / 100 := by rfl
@[simp] theorem baselineRates_sigmaIs : baselineRates.sigmaIs = 5 / 100 := by rfl
@[simp] theorem baselineRates_sigmaIa : baselineRates.sigmaIa = 5 / 100 := by rfl
@[simp] theorem baselineRates_sigmaB : baselineRates.sigmaB = 5 / 100 := by rfl

theorem nonnegRates_baselineRates : NonnegRates baselineRates := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [baselineRates]

theorem baselineRates_K_pos : 0 < baselineRates.K := by norm_num [baselineRates]

theorem baselineRates_mu_pos : 0 < baselineRates.mu := by norm_num [baselineRates]

theorem baselineRates_epsilon_pos : 0 < baselineRates.epsilon := by norm_num [baselineRates]

/-- Supercritical endemic parameter set obtained from `baselineRates` by raising the asymptomatic
transmission rate $\beta_a$ to `1 / 2`. -/
def endemicRates : EpidemiologicalRates :=
  { baselineRates with betaA := 1 / 2 }

@[simp] theorem endemicRates_Lambda : endemicRates.Lambda = 30 := by rfl
@[simp] theorem endemicRates_mu : endemicRates.mu = 1 / 100 := by rfl
@[simp] theorem endemicRates_betaS : endemicRates.betaS = 5 / 1000 := by rfl
@[simp] theorem endemicRates_betaA : endemicRates.betaA = 1 / 2 := by rfl
@[simp] theorem endemicRates_betaB : endemicRates.betaB = 2 / 1000 := by rfl
@[simp] theorem endemicRates_K : endemicRates.K = 500 := by rfl
@[simp] theorem endemicRates_sigma : endemicRates.sigma = 2 / 10 := by rfl
@[simp] theorem endemicRates_nu : endemicRates.nu = 1 / 2 := by rfl
@[simp] theorem endemicRates_gamma : endemicRates.gamma = 1 / 10 := by rfl
@[simp] theorem endemicRates_delta : endemicRates.delta = 5 / 100 := by rfl
@[simp] theorem endemicRates_d : endemicRates.d = 1 / 100 := by rfl
@[simp] theorem endemicRates_omegaS : endemicRates.omegaS = 1 / 2 := by rfl
@[simp] theorem endemicRates_omegaA : endemicRates.omegaA = 4 / 10 := by rfl
@[simp] theorem endemicRates_epsilon : endemicRates.epsilon = 1 / 10 := by rfl
@[simp] theorem endemicRates_sigmaS : endemicRates.sigmaS = 5 / 100 := by rfl
@[simp] theorem endemicRates_sigmaE : endemicRates.sigmaE = 5 / 100 := by rfl
@[simp] theorem endemicRates_sigmaIs : endemicRates.sigmaIs = 5 / 100 := by rfl
@[simp] theorem endemicRates_sigmaIa : endemicRates.sigmaIa = 5 / 100 := by rfl
@[simp] theorem endemicRates_sigmaB : endemicRates.sigmaB = 5 / 100 := by rfl

theorem nonnegRates_endemicRates : NonnegRates endemicRates := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [endemicRates, baselineRates]

theorem endemicRates_K_pos : 0 < endemicRates.K := by norm_num [endemicRates, baselineRates]

theorem endemicRates_mu_pos : 0 < endemicRates.mu := by norm_num [endemicRates, baselineRates]

theorem endemicRates_epsilon_pos : 0 < endemicRates.epsilon := by
  norm_num [endemicRates, baselineRates]

end Papers.arxiv_2512_15118

end
end
