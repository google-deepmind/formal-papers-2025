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

public import Papers.arxiv_2512_15118.BasicReproductionNumber

import Mathlib.Topology.Order.IntermediateValue

/-!
# Endemic Equilibrium Reduction and Sharp $\mathcal{R}_0 > 1$ Bifurcation

Formalizes the deterministic endemic equilibrium (EE) analysis of the $SEI_sI_aR$–$B$ cattle HPAI
system: the proportionality constants expressing $(I_s^{**}, I_a^{**}, R^{**}, B^{**})$ in terms of
$E^{**}$, the susceptibility and force-of-infection elimination identities, the normalized scalar
characteristic map, its boundary values at $E = 0$ and $E = \Lambda / (\sigma + \mu)$, its
continuity and strict antitonicity on $[0, \Lambda / (\sigma + \mu)]$, and the sharp existence and
uniqueness theorem establishing a unique endemic equilibrium if and only if $1 < \mathcal{R}_0$
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_15118.alphaS`, `alphaA`, `rhoEE`, `zetaEE`, `cEE`, `directCoeff`,
  `envCoeff`, `endemicLambda`, `endemicS`, `endemicN`, `endemicState`, `endemicCharMap`:
  proportionality constants, parameterized endemic state, and scalar characteristic map.
* `Papers.arxiv_2512_15118.endemicEq_relations`, `endemicScalarEq_iff_endemicCharMap_eq_one`,
  `isEndemicEquilibrium_iff`: exact equivalence between nonnegative steady states with $E > 0$ and
  admissible solutions $E \in (0, \Lambda / (\sigma + \mu))$ of the scalar endemic equation, plus
  explicit verification of all intermediate elimination equations.
* `Papers.arxiv_2512_15118.endemicCharMap_zero`, `endemicCharMap_right`,
  `continuousOn_endemicCharMap`, `strictAntiOn_endemicCharMap`: boundary values ($\mathcal{R}_0$
  and $0$), continuity, and strict antitonicity on $[0, \Lambda / (\sigma + \mu)]$.
* `Papers.arxiv_2512_15118.not_exists_endemicEquilibrium_of_le_one`,
  `existsUnique_endemicEquilibrium_iff`: nonexistence when $\mathcal{R}_0 \le 1$ and unique
  existence if and only if $1 < \mathcal{R}_0$.
* `Papers.arxiv_2512_15118.existsUnique_endemicEquilibrium_endemicRates`,
  `exists_printedR0_lt_one_and_endemicEquilibrium`: concrete supercritical witnesses, including a
  strictly positive 19-parameter regime where `printedR0 < 1` while `1 < basicReprodNum` and a
  unique strictly positive endemic equilibrium exists.

## Source correspondence

* `main.tex` (`arXiv:2512.15118v1`, Section 3.2.3,
  `main.tex:478-631`):
  * Eqs. (7)–(12), Eqs. (13)–(14), and constants
    $(\alpha_s, \alpha_a, \rho, \zeta, c, A_1, A_2)$ (`main.tex:483-541`): `alphaS`, `alphaA`,
    `rhoEE`, `zetaEE`, `cEE`, `directCoeff`, `envCoeff`.
  * Eqs. (15)–(20), and component recovery (`main.tex:542-631`): `endemicLambda`, `endemicS`,
    `endemicN`, `endemicState`, `endemicCharMap`, `endemicEq_relations`,
    `isEndemicEquilibrium_iff`, `existsUnique_endemicEquilibrium_iff`.

## Formalization Notes

* On `envDrivenRates := { baselineRates with betaB := 5 / 1000 }`, every model parameter is
  strictly positive and the printed expression Eq. (6) (`main.tex:438-448`) satisfies
  `printedR0 < 1`, whereas the true next-generation spectral radius satisfies
  `1 < basicReprodNum` and the system admits a unique strictly positive endemic equilibrium
  (`exists_printedR0_lt_one_and_endemicEquilibrium`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_15118

open Real Set

/-! ## Endemic Proportionality Constants and Parameterized State -/

/-- Symptomatic-to-exposed proportionality constant $\alpha_s = \nu\sigma / (\mu + d + \gamma)$. -/
def alphaS (p : EpidemiologicalRates) : ℝ :=
  p.nu * p.sigma / (p.mu + p.d + p.gamma)

theorem alphaS_def : alphaS = fun p ↦ p.nu * p.sigma / (p.mu + p.d + p.gamma) := by rfl

@[simp, grind =]
theorem alphaS_apply (p : EpidemiologicalRates) :
    alphaS p = p.nu * p.sigma / (p.mu + p.d + p.gamma) := by rfl

/-- Asymptomatic-to-exposed proportionality constant
$\alpha_a = (1 - \nu)\sigma / (\mu + d + \delta)$. -/
def alphaA (p : EpidemiologicalRates) : ℝ :=
  (1 - p.nu) * p.sigma / (p.mu + p.d + p.delta)

theorem alphaA_def : alphaA = fun p ↦ (1 - p.nu) * p.sigma / (p.mu + p.d + p.delta) := by rfl

@[simp, grind =]
theorem alphaA_apply (p : EpidemiologicalRates) :
    alphaA p = (1 - p.nu) * p.sigma / (p.mu + p.d + p.delta) := by rfl

/-- Removed-to-exposed proportionality constant
$\rho = (\gamma \alpha_s + \delta \alpha_a) / \mu$. -/
def rhoEE (p : EpidemiologicalRates) : ℝ :=
  (p.gamma * alphaS p + p.delta * alphaA p) / p.mu

theorem rhoEE_def : rhoEE = fun p ↦ (p.gamma * alphaS p + p.delta * alphaA p) / p.mu := by rfl

@[simp, grind =]
theorem rhoEE_apply (p : EpidemiologicalRates) :
    rhoEE p = (p.gamma * alphaS p + p.delta * alphaA p) / p.mu := by rfl

/-- Environmental-to-exposed proportionality constant
$\zeta = (\omega_s \alpha_s + \omega_a \alpha_a) / \varepsilon$. -/
def zetaEE (p : EpidemiologicalRates) : ℝ :=
  (p.omegaS * alphaS p + p.omegaA * alphaA p) / p.epsilon

theorem zetaEE_def :
    zetaEE = fun p ↦ (p.omegaS * alphaS p + p.omegaA * alphaA p) / p.epsilon := by rfl

@[simp, grind =]
theorem zetaEE_apply (p : EpidemiologicalRates) :
    zetaEE p = (p.omegaS * alphaS p + p.omegaA * alphaA p) / p.epsilon := by rfl

/-- Non-susceptible live cattle multiplier $c = 1 + \alpha_s + \alpha_a + \rho$. -/
def cEE (p : EpidemiologicalRates) : ℝ :=
  1 + alphaS p + alphaA p + rhoEE p

theorem cEE_def : cEE = fun p ↦ 1 + alphaS p + alphaA p + rhoEE p := by rfl

@[simp, grind =]
theorem cEE_apply (p : EpidemiologicalRates) :
    cEE p = 1 + alphaS p + alphaA p + rhoEE p := by rfl

/-- Direct cattle-to-cattle transmission coefficient $A_1 = \beta_s \alpha_s + \beta_a \alpha_a$. -/
def directCoeff (p : EpidemiologicalRates) : ℝ :=
  p.betaS * alphaS p + p.betaA * alphaA p

theorem directCoeff_def : directCoeff = fun p ↦ p.betaS * alphaS p + p.betaA * alphaA p := by rfl

@[simp, grind =]
theorem directCoeff_apply (p : EpidemiologicalRates) :
    directCoeff p = p.betaS * alphaS p + p.betaA * alphaA p := by rfl

/-- Environmental transmission coefficient $A_2 = \beta_B \zeta$. -/
def envCoeff (p : EpidemiologicalRates) : ℝ :=
  p.betaB * zetaEE p

theorem envCoeff_def : envCoeff = fun p ↦ p.betaB * zetaEE p := by rfl

@[simp, grind =]
theorem envCoeff_apply (p : EpidemiologicalRates) :
    envCoeff p = p.betaB * zetaEE p := by rfl

/-- Eliminated endemic force of infection
$\lambda^{**}(E) = (\sigma + \mu)\mu E / (\Lambda - (\sigma + \mu)E)$. -/
def endemicLambda (p : EpidemiologicalRates) (E : ℝ) : ℝ :=
  (p.sigma + p.mu) * p.mu * E / (p.Lambda - (p.sigma + p.mu) * E)

theorem endemicLambda_def :
    endemicLambda = fun p E ↦
      (p.sigma + p.mu) * p.mu * E / (p.Lambda - (p.sigma + p.mu) * E) := by rfl

@[simp, grind =]
theorem endemicLambda_apply (p : EpidemiologicalRates) (E : ℝ) :
    endemicLambda p E = (p.sigma + p.mu) * p.mu * E / (p.Lambda - (p.sigma + p.mu) * E) := by rfl

/-- Eliminated endemic susceptible count $S^{**}(E) = (\Lambda - (\sigma + \mu)E) / \mu$. -/
def endemicS (p : EpidemiologicalRates) (E : ℝ) : ℝ :=
  (p.Lambda - (p.sigma + p.mu) * E) / p.mu

theorem endemicS_def : endemicS = fun p E ↦ (p.Lambda - (p.sigma + p.mu) * E) / p.mu := by rfl

@[simp, grind =]
theorem endemicS_apply (p : EpidemiologicalRates) (E : ℝ) :
    endemicS p E = (p.Lambda - (p.sigma + p.mu) * E) / p.mu := by rfl

/-- Eliminated endemic total live cattle population $N^{**}(E) = S^{**}(E) + c E$. -/
def endemicN (p : EpidemiologicalRates) (E : ℝ) : ℝ :=
  endemicS p E + cEE p * E

theorem endemicN_def : endemicN = fun p E ↦ endemicS p E + cEE p * E := by rfl

@[simp, grind =]
theorem endemicN_apply (p : EpidemiologicalRates) (E : ℝ) :
    endemicN p E = endemicS p E + cEE p * E := by rfl

/-- Six-compartment endemic state parameterized by the exposed coordinate $E$. -/
def endemicState (p : EpidemiologicalRates) (E : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![endemicS p E, E, alphaS p * E, alphaA p * E, rhoEE p * E, zetaEE p * E]

theorem endemicState_def (p : EpidemiologicalRates) (E : ℝ) :
    endemicState p E = WithLp.toLp 2
      ![endemicS p E, E, alphaS p * E, alphaA p * E, rhoEE p * E, zetaEE p * E] := by rfl

@[simp, grind =]
theorem endemicState_apply_S (p : EpidemiologicalRates) (E : ℝ) :
    endemicState p E 0 = endemicS p E := by rfl

@[simp, grind =]
theorem endemicState_apply_E (p : EpidemiologicalRates) (E : ℝ) :
    endemicState p E 1 = E := by rfl

@[simp, grind =]
theorem endemicState_apply_Is (p : EpidemiologicalRates) (E : ℝ) :
    endemicState p E 2 = alphaS p * E := by rfl

@[simp, grind =]
theorem endemicState_apply_Ia (p : EpidemiologicalRates) (E : ℝ) :
    endemicState p E 3 = alphaA p * E := by rfl

@[simp, grind =]
theorem endemicState_apply_R (p : EpidemiologicalRates) (E : ℝ) :
    endemicState p E 4 = rhoEE p * E := by rfl

@[simp, grind =]
theorem endemicState_apply_B (p : EpidemiologicalRates) (E : ℝ) :
    endemicState p E 5 = zetaEE p * E := by rfl

/-- Total live population of `endemicState p E` equals `endemicN p E`. -/
theorem totalPop_endemicState (p : EpidemiologicalRates) (E : ℝ) :
    totalPop (endemicState p E) = endemicN p E := by
  simp only [totalPop_apply, endemicState_apply_S, endemicState_apply_E, endemicState_apply_Is,
    endemicState_apply_Ia, endemicState_apply_R, endemicN_apply, cEE_apply]
  ring

/-- Normalized scalar characteristic map whose unit level set `endemicCharMap p E = 1` on
$E \in (0, \Lambda / (\sigma + \mu))$ characterizes the endemic exposed coordinate. -/
def endemicCharMap (p : EpidemiologicalRates) (E : ℝ) : ℝ :=
  (1 / (p.sigma + p.mu)) *
    (directCoeff p * endemicS p E / endemicN p E +
      envCoeff p * endemicS p E / (p.K + zetaEE p * E))

theorem endemicCharMap_def :
    endemicCharMap = fun p E ↦
      (1 / (p.sigma + p.mu)) *
        (directCoeff p * endemicS p E / endemicN p E +
          envCoeff p * endemicS p E / (p.K + zetaEE p * E)) := by rfl

@[simp, grind =]
theorem endemicCharMap_apply (p : EpidemiologicalRates) (E : ℝ) :
    endemicCharMap p E =
      (1 / (p.sigma + p.mu)) *
        (directCoeff p * endemicS p E / endemicN p E +
          envCoeff p * endemicS p E / (p.K + zetaEE p * E)) := by rfl

/-! ## Nonnegativity and Positivity Helpers for Endemic Constants -/

private lemma alphaS_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p) : 0 ≤ alphaS p := by
  have := hp.nu_nonneg; have := hp.sigma_nonneg; have := hp.mu_nonneg
  have := hp.d_nonneg; have := hp.gamma_nonneg
  rw [alphaS_apply]; positivity

private lemma alphaA_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p) : 0 ≤ alphaA p := by
  have := hp.one_sub_nu_nonneg; have := hp.sigma_nonneg; have := hp.mu_nonneg
  have := hp.d_nonneg; have := hp.delta_nonneg
  rw [alphaA_apply]; positivity

private lemma rhoEE_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p) : 0 ≤ rhoEE p :=
  div_nonneg (add_nonneg (mul_nonneg hp.gamma_nonneg (alphaS_nonneg hp))
    (mul_nonneg hp.delta_nonneg (alphaA_nonneg hp))) hp.mu_nonneg

private lemma zetaEE_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p) : 0 ≤ zetaEE p :=
  div_nonneg (add_nonneg (mul_nonneg hp.omegaS_nonneg (alphaS_nonneg hp))
    (mul_nonneg hp.omegaA_nonneg (alphaA_nonneg hp))) hp.epsilon_nonneg

private lemma one_le_cEE {p : EpidemiologicalRates} (hp : NonnegRates p) : 1 ≤ cEE p := by
  rw [cEE_apply]
  linarith [alphaS_nonneg hp, alphaA_nonneg hp, rhoEE_nonneg hp]

private lemma directCoeff_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p) :
    0 ≤ directCoeff p :=
  add_nonneg (mul_nonneg hp.betaS_nonneg (alphaS_nonneg hp))
    (mul_nonneg hp.betaA_nonneg (alphaA_nonneg hp))

private lemma envCoeff_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p) :
    0 ≤ envCoeff p :=
  mul_nonneg hp.betaB_nonneg (zetaEE_nonneg hp)

/-- Closed-form mass-balance expression
$N^{**}(E) = (\Lambda - d(\alpha_s + \alpha_a)E) / \mu$ when $\mu > 0$. -/
theorem endemicN_eq_massBalance {p : EpidemiologicalRates} (hp : NonnegRates p) (hmu : 0 < p.mu)
    (E : ℝ) : endemicN p E = (p.Lambda - p.d * (alphaS p + alphaA p) * E) / p.mu := by
  have hIs : (p.mu + p.d + p.gamma) * alphaS p = p.nu * p.sigma :=
    mul_div_cancel₀ _ (hp.exitIs_pos hmu).ne'
  have hIa : (p.mu + p.d + p.delta) * alphaA p = (1 - p.nu) * p.sigma :=
    mul_div_cancel₀ _ (hp.exitIa_pos hmu).ne'
  rw [eq_div_iff hmu.ne', endemicN_apply, endemicS_apply, cEE_apply, rhoEE_apply]
  have h1 : (p.Lambda - (p.sigma + p.mu) * E) / p.mu * p.mu = p.Lambda - (p.sigma + p.mu) * E :=
    div_mul_cancel₀ _ hmu.ne'
  have h2 : (p.gamma * alphaS p + p.delta * alphaA p) / p.mu * p.mu =
      p.gamma * alphaS p + p.delta * alphaA p :=
    div_mul_cancel₀ _ hmu.ne'
  linear_combination h1 + E * h2 + E * hIs + E * hIa

private lemma d_mul_alpha_sum_le_sigma {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) : p.d * (alphaS p + alphaA p) ≤ p.sigma := by
  have hdS : p.d * alphaS p ≤ p.nu * p.sigma := by
    rw [alphaS_apply]
    have hex := hp.exitIs_pos hmu
    rw [show p.d * (p.nu * p.sigma / (p.mu + p.d + p.gamma)) =
      (p.nu * p.sigma) * (p.d / (p.mu + p.d + p.gamma)) by ring]
    have hle : p.d / (p.mu + p.d + p.gamma) ≤ 1 :=
      (div_le_one hex).mpr (by linarith [hp.gamma_nonneg])
    simpa using mul_le_mul_of_nonneg_left hle (mul_nonneg hp.nu_nonneg hp.sigma_nonneg)
  have hdA : p.d * alphaA p ≤ (1 - p.nu) * p.sigma := by
    rw [alphaA_apply]
    have hex := hp.exitIa_pos hmu
    rw [show p.d * ((1 - p.nu) * p.sigma / (p.mu + p.d + p.delta)) =
      ((1 - p.nu) * p.sigma) * (p.d / (p.mu + p.d + p.delta)) by ring]
    have hle : p.d / (p.mu + p.d + p.delta) ≤ 1 :=
      (div_le_one hex).mpr (by linarith [hp.delta_nonneg])
    simpa using mul_le_mul_of_nonneg_left hle (mul_nonneg hp.one_sub_nu_nonneg hp.sigma_nonneg)
  linarith

/-- Strict positivity of `endemicN p E` across the entire closed interval
$[0, \Lambda / (\sigma + \mu)]$. -/
theorem endemicN_pos_of_mem_Icc {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu)
    {E : ℝ} (hE : E ∈ Icc 0 (p.Lambda / (p.sigma + p.mu))) : 0 < endemicN p E := by
  rw [endemicN_eq_massBalance hp hmu]
  refine div_pos ?_ hmu
  have hsm : 0 < p.sigma + p.mu := hp.sigma_add_mu_pos hmu
  have hd_le : p.d * (alphaS p + alphaA p) ≤ p.sigma := d_mul_alpha_sum_le_sigma hp hmu
  have h1 : p.d * (alphaS p + alphaA p) * E ≤ p.sigma * E :=
    mul_le_mul_of_nonneg_right hd_le hE.1
  have h2 : p.sigma * E ≤ p.sigma * (p.Lambda / (p.sigma + p.mu)) :=
    mul_le_mul_of_nonneg_left hE.2 hp.sigma_nonneg
  have h3 : p.sigma * (p.Lambda / (p.sigma + p.mu)) < p.Lambda := by
    rw [mul_div_assoc', div_lt_iff₀ hsm]
    nlinarith
  linarith

/-! ## Exact Algebraic Reduction and Intermediate Equations -/

/-- Equivalence between the unnormalized scalar endemic balance equation and
`endemicCharMap p E = 1` for admissible $E \in (0, \Lambda / (\sigma + \mu))$. -/
theorem endemicScalarEq_iff_endemicCharMap_eq_one {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) {E : ℝ} (hE : E ∈ Ioo 0 (p.Lambda / (p.sigma + p.mu))) :
    ((p.sigma + p.mu) * p.mu / (p.Lambda - (p.sigma + p.mu) * E) =
        directCoeff p / endemicN p E + envCoeff p / (p.K + zetaEE p * E)) ↔
      endemicCharMap p E = 1 := by
  have hsm : 0 < p.sigma + p.mu := hp.sigma_add_mu_pos hmu
  have hnum : 0 < p.Lambda - (p.sigma + p.mu) * E := by
    linarith [(lt_div_iff₀ hsm).mp hE.2]
  set Q := directCoeff p / endemicN p E + envCoeff p / (p.K + zetaEE p * E)
  rw [endemicCharMap_apply]
  have hfactor : directCoeff p * endemicS p E / endemicN p E +
      envCoeff p * endemicS p E / (p.K + zetaEE p * E) = endemicS p E * Q := by
    dsimp only [Q]; ring
  rw [hfactor, endemicS_apply]
  have hsm_ne := hsm.ne'; have hmu_ne := hmu.ne'; have hnum_ne := hnum.ne'
  constructor
  · intro heq
    rw [← heq]
    field_simp
  · intro heq
    rw [div_eq_iff hnum_ne]
    have h1 : (1 / (p.sigma + p.mu)) * ((p.Lambda - (p.sigma + p.mu) * E) / p.mu * Q) *
        ((p.sigma + p.mu) * p.mu) = 1 * ((p.sigma + p.mu) * p.mu) :=
      congr_arg (· * ((p.sigma + p.mu) * p.mu)) heq
    field_simp at h1
    linarith

/-- Recovery of the susceptible-pressure balance $S^{**} = \Lambda / (\mu + \lambda^{**})$ along
the parameterized branch $E \in (0, \Lambda / (\sigma + \mu))$. -/
theorem endemicS_eq_div_mu_add_endemicLambda {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu)
    {E : ℝ} (hE : E ∈ Ioo 0 (p.Lambda / (p.sigma + p.mu))) :
    endemicS p E = p.Lambda / (p.mu + endemicLambda p E) := by
  have hsm : 0 < p.sigma + p.mu := hp.sigma_add_mu_pos hmu
  have hnum : 0 < p.Lambda - (p.sigma + p.mu) * E := by
    linarith [(lt_div_iff₀ hsm).mp hE.2]
  have hden : p.mu + endemicLambda p E = p.mu * p.Lambda / (p.Lambda - (p.sigma + p.mu) * E) := by
    rw [endemicLambda_apply]
    have := hnum.ne'
    field_simp
    ring
  rw [hden, endemicS_apply]
  have := hnum.ne'; have := hmu.ne'; have := hLambda.ne'
  field_simp

/-- Explicit verification of all intermediate endemic equilibrium proportionality, mass-balance,
and force-of-infection elimination identities along any nonnegative equilibrium with $E > 0$. -/
theorem endemicEq_relations {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K) (heps : 0 < p.epsilon)
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.nonnegOrthant (Fin 6))
    (hE_pos : 0 < x idxE) (hdrift : odeDrift p x = 0) :
    x idxIs = alphaS p * x idxE ∧
      x idxIa = alphaA p * x idxE ∧
      x idxR = rhoEE p * x idxE ∧
      x idxB = zetaEE p * x idxE ∧
      totalPop x = x idxS + cEE p * x idxE ∧
      (p.sigma + p.mu) / x idxS =
        directCoeff p / totalPop x + envCoeff p / (p.K + zetaEE p * x idxE) ∧
      x idxS = p.Lambda / (p.mu + forceOfInfection p x) ∧
      forceOfInfection p x = (p.sigma + p.mu) * x idxE / x idxS ∧
      forceOfInfection p x = endemicLambda p (x idxE) ∧
      forceOfInfection p x =
        x idxE * (directCoeff p / totalPop x + envCoeff p / (p.K + zetaEE p * x idxE)) ∧
      (p.sigma + p.mu) * p.mu / (p.Lambda - (p.sigma + p.mu) * x idxE) =
        directCoeff p / totalPop x + envCoeff p / (p.K + zetaEE p * x idxE) := by
  have hfoi_nn : 0 ≤ forceOfInfection p x := forceOfInfection_nonneg hp hK hx
  have hd0 : odeDrift p x 0 = 0 := by rw [hdrift]; rfl
  have hd1 : odeDrift p x 1 = 0 := by rw [hdrift]; rfl
  have hd2 : odeDrift p x 2 = 0 := by rw [hdrift]; rfl
  have hd3 : odeDrift p x 3 = 0 := by rw [hdrift]; rfl
  have hd4 : odeDrift p x 4 = 0 := by rw [hdrift]; rfl
  have hd5 : odeDrift p x 5 = 0 := by rw [hdrift]; rfl
  rw [odeDrift_apply_S] at hd0
  rw [odeDrift_apply_E] at hd1
  rw [odeDrift_apply_Is] at hd2
  rw [odeDrift_apply_Ia] at hd3
  rw [odeDrift_apply_R] at hd4
  rw [odeDrift_apply_B] at hd5
  have hIs : x 2 = alphaS p * x 1 := by
    rw [alphaS_apply, div_mul_eq_mul_div, eq_div_iff (hp.exitIs_pos hmu).ne']
    linarith
  have hIa : x 3 = alphaA p * x 1 := by
    rw [alphaA_apply, div_mul_eq_mul_div, eq_div_iff (hp.exitIa_pos hmu).ne']
    linarith
  have hR : x 4 = rhoEE p * x 1 := by
    rw [rhoEE_apply, div_mul_eq_mul_div, eq_div_iff hmu.ne']
    linear_combination p.gamma * hIs + p.delta * hIa - hd4
  have hB : x 5 = zetaEE p * x 1 := by
    rw [zetaEE_apply, div_mul_eq_mul_div, eq_div_iff heps.ne']
    linear_combination p.omegaS * hIs + p.omegaA * hIa - hd5
  have hN : totalPop x = x 0 + cEE p * x 1 := by
    rw [totalPop_apply, hIs, hIa, hR, cEE_apply]; ring
  have hmu_foi_pos : 0 < p.mu + forceOfInfection p x := add_pos_of_pos_of_nonneg hmu hfoi_nn
  have h16 : x 0 = p.Lambda / (p.mu + forceOfInfection p x) := by
    rw [eq_div_iff hmu_foi_pos.ne']
    linarith
  have hS_pos : 0 < x 0 := h16.symm ▸ div_pos hLambda hmu_foi_pos
  have h17 : forceOfInfection p x = (p.sigma + p.mu) * x 1 / x 0 := by
    rw [eq_div_iff hS_pos.ne']
    linarith
  have hsum01 : p.Lambda - (p.sigma + p.mu) * x 1 = p.mu * x 0 := by linarith
  have h18 : forceOfInfection p x = endemicLambda p (x 1) := by
    rw [h17, endemicLambda_apply, hsum01]
    have := hS_pos.ne'; have := hmu.ne'
    field_simp
  have h19 : forceOfInfection p x =
      x 1 * (directCoeff p / totalPop x + envCoeff p / (p.K + zetaEE p * x 1)) := by
    rw [forceOfInfection_apply, hIs, hIa, hB, directCoeff_apply, envCoeff_apply]
    ring
  have h20 : (p.sigma + p.mu) * p.mu / (p.Lambda - (p.sigma + p.mu) * x 1) =
      directCoeff p / totalPop x + envCoeff p / (p.K + zetaEE p * x 1) := by
    have heq : endemicLambda p (x 1) =
        x 1 * (directCoeff p / totalPop x + envCoeff p / (p.K + zetaEE p * x 1)) :=
      h18.symm.trans h19
    rw [endemicLambda_apply] at heq
    have hmul : ((p.sigma + p.mu) * p.mu / (p.Lambda - (p.sigma + p.mu) * x 1)) * x 1 =
        (directCoeff p / totalPop x + envCoeff p / (p.K + zetaEE p * x 1)) * x 1 := by
      calc ((p.sigma + p.mu) * p.mu / (p.Lambda - (p.sigma + p.mu) * x 1)) * x 1
          = (p.sigma + p.mu) * p.mu * x 1 / (p.Lambda - (p.sigma + p.mu) * x 1) := by ring
        _ = (directCoeff p / totalPop x + envCoeff p / (p.K + zetaEE p * x 1)) * x 1 := by
            linarith
    exact mul_right_cancel₀ hE_pos.ne' hmul
  have h15 : (p.sigma + p.mu) / x 0 =
      directCoeff p / totalPop x + envCoeff p / (p.K + zetaEE p * x 1) := by
    rw [← h20, hsum01]
    have := hS_pos.ne'; have := hmu.ne'
    field_simp
  exact ⟨hIs, hIa, hR, hB, hN, h15, h16, h17, h18, h19, h20⟩

/-- Exact algebraic characterization of endemic equilibria: a state `x` is a nonnegative steady
state with $E > 0$ if and only if $E \in (0, \Lambda / (\sigma + \mu))$, `x = endemicState p E`,
and the scalar endemic balance equation (equivalently `endemicCharMap p E = 1`) holds. -/
theorem isEndemicEquilibrium_iff {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K) (heps : 0 < p.epsilon)
    (x : EuclideanSpace ℝ (Fin 6)) :
    (x ∈ ODE.nonnegOrthant (Fin 6) ∧ 0 < x idxE ∧ odeDrift p x = 0) ↔
      (x idxE ∈ Ioo 0 (p.Lambda / (p.sigma + p.mu)) ∧
        x = endemicState p (x idxE) ∧
        (p.sigma + p.mu) * p.mu / (p.Lambda - (p.sigma + p.mu) * x idxE) =
          directCoeff p / endemicN p (x idxE) + envCoeff p / (p.K + zetaEE p * x idxE)) := by
  have hsm : 0 < p.sigma + p.mu := hp.sigma_add_mu_pos hmu
  constructor
  · rintro ⟨hx, hE_pos, hdrift⟩
    obtain ⟨hIs, hIa, hR, hB, _, _, h16, _, _, _, h20⟩ :=
      endemicEq_relations hp hLambda hmu hK heps hx hE_pos hdrift
    have hd0 : odeDrift p x 0 = 0 := by rw [hdrift]; rfl
    have hd1 : odeDrift p x 1 = 0 := by rw [hdrift]; rfl
    rw [odeDrift_apply_S] at hd0
    rw [odeDrift_apply_E] at hd1
    have hS_eq : x 0 = endemicS p (x 1) := by
      rw [endemicS_apply, eq_div_iff hmu.ne']
      linarith
    have hS_pos : 0 < x 0 :=
      h16.symm ▸ div_pos hLambda (add_pos_of_pos_of_nonneg hmu (forceOfInfection_nonneg hp hK hx))
    have hnum_pos : 0 < p.Lambda - (p.sigma + p.mu) * x 1 := by
      have : p.Lambda - (p.sigma + p.mu) * x 1 = p.mu * x 0 := by linarith
      rw [this]; exact mul_pos hmu hS_pos
    have hE_lt : x 1 < p.Lambda / (p.sigma + p.mu) := (lt_div_iff₀ hsm).mpr (by linarith)
    have hx_eq : x = endemicState p (x 1) := by
      ext i; fin_cases i
      · exact hS_eq
      · rfl
      · exact hIs
      · exact hIa
      · exact hR
      · exact hB
    have hN_eq : totalPop x = endemicN p (x 1) := by
      conv_lhs => rw [hx_eq]
      exact totalPop_endemicState p (x 1)
    rw [hN_eq] at h20
    exact ⟨⟨hE_pos, hE_lt⟩, hx_eq, h20⟩
  · rintro ⟨hE_mem, hx_eq, h20⟩
    set E := x idxE
    have hE_pos : 0 < E := hE_mem.1
    have hchar : endemicCharMap p E = 1 :=
      (endemicScalarEq_iff_endemicCharMap_eq_one hp hmu hE_mem).mp h20
    have hnum_pos : 0 < p.Lambda - (p.sigma + p.mu) * E := by
      linarith [(lt_div_iff₀ hsm).mp hE_mem.2]
    have hS_pos : 0 < endemicS p E := div_pos hnum_pos hmu
    have hx_nn : x ∈ ODE.nonnegOrthant (Fin 6) := by
      rw [hx_eq, ODE.mem_nonnegOrthant_iff]
      intro i; fin_cases i
      · exact hS_pos.le
      · exact hE_pos.le
      · exact mul_nonneg (alphaS_nonneg hp) hE_pos.le
      · exact mul_nonneg (alphaA_nonneg hp) hE_pos.le
      · exact mul_nonneg (rhoEE_nonneg hp) hE_pos.le
      · exact mul_nonneg (zetaEE_nonneg hp) hE_pos.le
    have hfoi_S : forceOfInfection p (endemicState p E) * endemicS p E = (p.sigma + p.mu) * E := by
      have hid : forceOfInfection p (endemicState p E) * endemicS p E =
          E * (p.sigma + p.mu) * endemicCharMap p E := by
        rw [forceOfInfection_apply, totalPop_endemicState, endemicCharMap_apply]
        simp only [endemicState_apply_Is, endemicState_apply_Ia, endemicState_apply_B,
          directCoeff_apply, envCoeff_apply]
        have := hsm.ne'
        field_simp
      rw [hid, hchar]; ring
    have hdrift : odeDrift p x = 0 := by
      rw [hx_eq]
      ext i; fin_cases i <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp only [PiLp.zero_apply, odeDrift_apply_S, odeDrift_apply_E, odeDrift_apply_Is,
          odeDrift_apply_Ia, odeDrift_apply_R, odeDrift_apply_B, endemicState_apply_S,
          endemicState_apply_E, endemicState_apply_Is, endemicState_apply_Ia,
          endemicState_apply_R, endemicState_apply_B]
      · rw [hfoi_S, endemicS_apply, mul_div_cancel₀ _ hmu.ne']; ring
      · rw [hfoi_S]; ring
      · rw [alphaS_apply]
        have := (hp.exitIs_pos hmu).ne'
        field_simp; ring
      · rw [alphaA_apply]
        have := (hp.exitIa_pos hmu).ne'
        field_simp; ring
      · rw [rhoEE_apply]
        have := hmu.ne'
        field_simp; ring
      · rw [zetaEE_apply]
        have := heps.ne'
        field_simp; ring
    exact ⟨hx_nn, hE_pos, hdrift⟩

/-! ## Boundary Values, Continuity, Strict Antitonicity, and Sharp Bifurcation -/

/-- At $E = 0$, `endemicCharMap p 0` equals the basic reproduction number `basicReprodNum p`. -/
theorem endemicCharMap_zero {p : EpidemiologicalRates} (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) :
    endemicCharMap p 0 = basicReprodNum p := by
  have hS0 : p.Lambda / p.mu ≠ 0 := (div_pos hLambda hmu).ne'
  rw [endemicCharMap_apply, basicReprodNum_apply]
  simp only [endemicS_apply, endemicN_apply, directCoeff_apply, envCoeff_apply, zetaEE_apply,
    alphaS_apply, alphaA_apply, mul_zero, sub_zero, add_zero]
  rw [mul_div_cancel_right₀ _ hS0]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- At the upper admissibility boundary $E = \Lambda / (\sigma + \mu)$, `endemicCharMap`
vanishes. -/
theorem endemicCharMap_right {p : EpidemiologicalRates} (hp : NonnegRates p) (hmu : 0 < p.mu) :
    endemicCharMap p (p.Lambda / (p.sigma + p.mu)) = 0 := by
  have hsm := (hp.sigma_add_mu_pos hmu).ne'
  have hS : endemicS p (p.Lambda / (p.sigma + p.mu)) = 0 := by
    rw [endemicS_apply, mul_div_cancel₀ _ hsm, sub_self, zero_div]
  rw [endemicCharMap_apply, hS]
  simp

/-- Continuity of `endemicCharMap p` on $[0, \Lambda / (\sigma + \mu)]$. -/
theorem continuousOn_endemicCharMap {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K) :
    ContinuousOn (endemicCharMap p) (Icc 0 (p.Lambda / (p.sigma + p.mu))) := by
  have hS_cont : Continuous (endemicS p) := by
    have : endemicS p = fun E ↦ (p.Lambda - (p.sigma + p.mu) * E) / p.mu := rfl
    rw [this]; fun_prop
  have hN_cont : Continuous (endemicN p) := by
    have : endemicN p = fun E ↦ endemicS p E + cEE p * E := rfl
    rw [this]; fun_prop
  have hB_cont : Continuous (fun E : ℝ ↦ p.K + zetaEE p * E) := by fun_prop
  have hq1 : ContinuousOn (fun E ↦ directCoeff p * endemicS p E / endemicN p E)
      (Icc 0 (p.Lambda / (p.sigma + p.mu))) :=
    (continuous_const.mul hS_cont).continuousOn.div hN_cont.continuousOn
      fun E hE ↦ (endemicN_pos_of_mem_Icc hp hLambda hmu hE).ne'
  have hq2 : ContinuousOn (fun E ↦ envCoeff p * endemicS p E / (p.K + zetaEE p * E))
      (Icc 0 (p.Lambda / (p.sigma + p.mu))) :=
    (continuous_const.mul hS_cont).continuousOn.div hB_cont.continuousOn
      fun E hE ↦ (add_pos_of_pos_of_nonneg hK (mul_nonneg (zetaEE_nonneg hp) hE.1)).ne'
  have hchar_eq : endemicCharMap p = fun E ↦ (1 / (p.sigma + p.mu)) *
      (directCoeff p * endemicS p E / endemicN p E +
        envCoeff p * endemicS p E / (p.K + zetaEE p * E)) := rfl
  rw [hchar_eq]
  exact continuousOn_const.mul (hq1.add hq2)

private lemma endemicS_strictAnti {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) {E₁ E₂ : ℝ} (hlt : E₁ < E₂) :
    endemicS p E₂ < endemicS p E₁ := by
  have hsm : 0 < p.sigma + p.mu := hp.sigma_add_mu_pos hmu
  rw [endemicS_apply, endemicS_apply, div_lt_div_iff_of_pos_right hmu]
  nlinarith

private lemma endemicS_nonneg_of_mem_Icc {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) {E : ℝ} (hE : E ∈ Icc 0 (p.Lambda / (p.sigma + p.mu))) :
    0 ≤ endemicS p E := by
  have hsm : 0 < p.sigma + p.mu := hp.sigma_add_mu_pos hmu
  rw [endemicS_apply]
  exact div_nonneg (by linarith [(le_div_iff₀ hsm).mp hE.2]) hmu.le

private lemma endemicQuotients_lt {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K)
    {E₁ E₂ : ℝ} (hE₁ : E₁ ∈ Icc 0 (p.Lambda / (p.sigma + p.mu)))
    (hE₂ : E₂ ∈ Icc 0 (p.Lambda / (p.sigma + p.mu))) (hlt : E₁ < E₂) :
    endemicS p E₂ / endemicN p E₂ < endemicS p E₁ / endemicN p E₁ ∧
      endemicS p E₂ / (p.K + zetaEE p * E₂) < endemicS p E₁ / (p.K + zetaEE p * E₁) := by
  have hS2_nn : 0 ≤ endemicS p E₂ := endemicS_nonneg_of_mem_Icc hp hmu hE₂
  have hS_lt : endemicS p E₂ < endemicS p E₁ := endemicS_strictAnti hp hmu hlt
  have hN1 : 0 < endemicN p E₁ := endemicN_pos_of_mem_Icc hp hLambda hmu hE₁
  have hN2 : 0 < endemicN p E₂ := endemicN_pos_of_mem_Icc hp hLambda hmu hE₂
  have hc_pos : 0 < cEE p := lt_of_lt_of_le zero_lt_one (one_le_cEE hp)
  have hq1_lt : endemicS p E₂ / endemicN p E₂ < endemicS p E₁ / endemicN p E₁ := by
    rw [div_lt_div_iff₀ hN2 hN1, endemicN_apply, endemicN_apply]
    have hE2_pos : 0 < E₂ := lt_of_le_of_lt hE₁.1 hlt
    have hm1 : endemicS p E₂ * E₁ ≤ endemicS p E₂ * E₂ :=
      mul_le_mul_of_nonneg_left hlt.le hS2_nn
    have hm2 : endemicS p E₂ * E₂ < endemicS p E₁ * E₂ :=
      mul_lt_mul_of_pos_right hS_lt hE2_pos
    nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt hm1 hm2) hc_pos]
  have hB1 : 0 < p.K + zetaEE p * E₁ :=
    add_pos_of_pos_of_nonneg hK (mul_nonneg (zetaEE_nonneg hp) hE₁.1)
  have hB_le : p.K + zetaEE p * E₁ ≤ p.K + zetaEE p * E₂ :=
    add_le_add_right (mul_le_mul_of_nonneg_left hlt.le (zetaEE_nonneg hp)) p.K
  have hq2_lt : endemicS p E₂ / (p.K + zetaEE p * E₂) <
      endemicS p E₁ / (p.K + zetaEE p * E₁) :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hS2_nn hB1 hB_le)
      ((div_lt_div_iff_of_pos_right hB1).mpr hS_lt)
  exact ⟨hq1_lt, hq2_lt⟩

private lemma antitoneOn_endemicCharMap {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K) :
    AntitoneOn (endemicCharMap p) (Icc 0 (p.Lambda / (p.sigma + p.mu))) := by
  intro E₁ hE₁ E₂ hE₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · obtain ⟨hq1_lt, hq2_lt⟩ := endemicQuotients_lt hp hLambda hmu hK hE₁ hE₂ hlt
    have hd1 := mul_le_mul_of_nonneg_left hq1_lt.le (directCoeff_nonneg hp)
    have hd2 := mul_le_mul_of_nonneg_left hq2_lt.le (envCoeff_nonneg hp)
    rw [endemicCharMap_apply, endemicCharMap_apply]
    simp only [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add hd1 hd2)
      (one_div_pos.mpr (hp.sigma_add_mu_pos hmu)).le

/-- Strict antitonicity of `endemicCharMap p` on $[0, \Lambda / (\sigma + \mu)]$ whenever
$0 < \mathcal{R}_0$. -/
theorem strictAntiOn_endemicCharMap {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K)
    (hR0 : 0 < basicReprodNum p) :
    StrictAntiOn (endemicCharMap p) (Icc 0 (p.Lambda / (p.sigma + p.mu))) := by
  intro E₁ hE₁ E₂ hE₂ hlt
  obtain ⟨hq1_lt, hq2_lt⟩ := endemicQuotients_lt hp hLambda hmu hK hE₁ hE₂ hlt
  have hnot_both_zero : 0 < directCoeff p ∨ 0 < envCoeff p := by
    by_contra hboth
    push Not at hboth
    have hd0 : directCoeff p = 0 := le_antisymm hboth.1 (directCoeff_nonneg hp)
    have he0 : envCoeff p = 0 := le_antisymm hboth.2 (envCoeff_nonneg hp)
    have h0 : basicReprodNum p = 0 := by
      rw [← endemicCharMap_zero hLambda hmu, endemicCharMap_apply, hd0, he0]
      simp
    exact hR0.ne' h0
  have hsum_lt : directCoeff p * (endemicS p E₂ / endemicN p E₂) +
        envCoeff p * (endemicS p E₂ / (p.K + zetaEE p * E₂)) <
      directCoeff p * (endemicS p E₁ / endemicN p E₁) +
        envCoeff p * (endemicS p E₁ / (p.K + zetaEE p * E₁)) := by
    rcases hnot_both_zero with hd_pos | he_pos
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hq1_lt hd_pos)
        (mul_le_mul_of_nonneg_left hq2_lt.le (envCoeff_nonneg hp))
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hq1_lt.le (directCoeff_nonneg hp))
        (mul_lt_mul_of_pos_left hq2_lt he_pos)
  rw [endemicCharMap_apply, endemicCharMap_apply]
  simp only [mul_div_assoc]
  exact mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr (hp.sigma_add_mu_pos hmu))

/-- Subcritical and critical nonexistence: when $\mathcal{R}_0 \le 1$, no nonnegative endemic
equilibrium with $E > 0$ exists. -/
theorem not_exists_endemicEquilibrium_of_le_one {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K) (heps : 0 < p.epsilon)
    (hR0 : basicReprodNum p ≤ 1) :
    ¬ ∃ x ∈ ODE.nonnegOrthant (Fin 6), 0 < x idxE ∧ odeDrift p x = 0 := by
  rintro ⟨x, hx, hE_pos, hdrift⟩
  obtain ⟨hE_mem, _, h20⟩ := (isEndemicEquilibrium_iff hp hLambda hmu hK heps x).mp
    ⟨hx, hE_pos, hdrift⟩
  have hchar : endemicCharMap p (x idxE) = 1 :=
    (endemicScalarEq_iff_endemicCharMap_eq_one hp hmu hE_mem).mp h20
  have hE_max_pos : 0 < p.Lambda / (p.sigma + p.mu) := div_pos hLambda (hp.sigma_add_mu_pos hmu)
  have h0_mem : (0 : ℝ) ∈ Icc 0 (p.Lambda / (p.sigma + p.mu)) := ⟨le_rfl, hE_max_pos.le⟩
  have hE_Icc : x idxE ∈ Icc 0 (p.Lambda / (p.sigma + p.mu)) := Ioo_subset_Icc_self hE_mem
  rcases eq_or_lt_of_le (basicReprodNum_nonneg hp) with hR0_zero | hR0_pos
  · have hle := antitoneOn_endemicCharMap hp hLambda hmu hK h0_mem hE_Icc hE_mem.1.le
    rw [hchar, endemicCharMap_zero hLambda hmu, ← hR0_zero] at hle
    linarith
  · have hlt := strictAntiOn_endemicCharMap hp hLambda hmu hK hR0_pos h0_mem hE_Icc hE_mem.1
    rw [hchar, endemicCharMap_zero hLambda hmu] at hlt
    linarith

/-- Sharp endemic bifurcation theorem: under standing positive biological rates, the deterministic
$SEI_sI_aR$–$B$ system admits a unique nonnegative endemic equilibrium ($E > 0$) if and only if
$1 < \mathcal{R}_0$. -/
theorem existsUnique_endemicEquilibrium_iff {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hLambda : 0 < p.Lambda) (hmu : 0 < p.mu) (hK : 0 < p.K) (heps : 0 < p.epsilon) :
    (∃! x : EuclideanSpace ℝ (Fin 6),
        x ∈ ODE.nonnegOrthant (Fin 6) ∧ 0 < x idxE ∧ odeDrift p x = 0) ↔
      1 < basicReprodNum p := by
  constructor
  · rintro ⟨x, ⟨hx, hE_pos, hdrift⟩, _⟩
    by_contra hle
    push Not at hle
    exact not_exists_endemicEquilibrium_of_le_one hp hLambda hmu hK heps hle ⟨x, hx, hE_pos, hdrift⟩
  · intro hR0_gt
    have hR0_pos : 0 < basicReprodNum p := zero_lt_one.trans hR0_gt
    set E_max := p.Lambda / (p.sigma + p.mu)
    have hE_max_pos : 0 < E_max := div_pos hLambda (hp.sigma_add_mu_pos hmu)
    have hcont := continuousOn_endemicCharMap hp hLambda hmu hK
    have hanti := strictAntiOn_endemicCharMap hp hLambda hmu hK hR0_pos
    have hmem_iv : (1 : ℝ) ∈ Ioo (endemicCharMap p E_max) (endemicCharMap p 0) := by
      rw [endemicCharMap_right hp hmu, endemicCharMap_zero hLambda hmu]
      exact ⟨zero_lt_one, hR0_gt⟩
    obtain ⟨E, hE_mem, hchar⟩ := intermediate_value_Ioo' hE_max_pos.le hcont hmem_iv
    have h20 := (endemicScalarEq_iff_endemicCharMap_eq_one hp hmu hE_mem).mpr hchar
    have hex : endemicState p E ∈ ODE.nonnegOrthant (Fin 6) ∧
        0 < (endemicState p E) idxE ∧ odeDrift p (endemicState p E) = 0 :=
      (isEndemicEquilibrium_iff hp hLambda hmu hK heps (endemicState p E)).mpr ⟨hE_mem, rfl, h20⟩
    refine ⟨endemicState p E, hex, fun y hy ↦ ?_⟩
    obtain ⟨hyE_mem, hy_eq, hy20⟩ := (isEndemicEquilibrium_iff hp hLambda hmu hK heps y).mp hy
    have hy_char : endemicCharMap p (y idxE) = 1 :=
      (endemicScalarEq_iff_endemicCharMap_eq_one hp hmu hyE_mem).mp hy20
    have hEq : y idxE = E := hanti.injOn (Ioo_subset_Icc_self hyE_mem)
      (Ioo_subset_Icc_self hE_mem) (hy_char.trans hchar.symm)
    rw [hy_eq, hEq]

/-! ## Concrete Supercritical Regimes and `eqn:R0` Threshold Counterexample -/

/-- On `endemicRates`, there exists a unique nonnegative endemic equilibrium with $E > 0$. -/
theorem existsUnique_endemicEquilibrium_endemicRates :
    ∃! x : EuclideanSpace ℝ (Fin 6),
      x ∈ ODE.nonnegOrthant (Fin 6) ∧ 0 < x idxE ∧ odeDrift endemicRates x = 0 :=
  (existsUnique_endemicEquilibrium_iff nonnegRates_endemicRates (by simp) endemicRates_mu_pos
    endemicRates_K_pos endemicRates_epsilon_pos).mpr one_lt_basicReprodNum_endemicRates

/-- Strictly positive parameter set obtained from `baselineRates` by setting $\beta_B = 5 / 1000$,
separating the printed expression `printedR0 < 1` from the true threshold `1 < basicReprodNum`. -/
def envDrivenRates : EpidemiologicalRates :=
  { baselineRates with betaB := 5 / 1000 }

theorem envDrivenRates_def : envDrivenRates = { baselineRates with betaB := 5 / 1000 } := by rfl

/-- Threshold counterexample for `printedR0`: on `envDrivenRates`, all 19 rate and noise
parameters are strictly positive and `printedR0 envDrivenRates < 1`, yet
`1 < basicReprodNum envDrivenRates` and a unique endemic equilibrium exists with all six
compartments strictly positive. -/
theorem exists_printedR0_lt_one_and_endemicEquilibrium :
    NonnegRates envDrivenRates ∧
      (0 < envDrivenRates.Lambda ∧ 0 < envDrivenRates.mu ∧ 0 < envDrivenRates.betaS ∧
        0 < envDrivenRates.betaA ∧ 0 < envDrivenRates.betaB ∧ 0 < envDrivenRates.K ∧
        0 < envDrivenRates.sigma ∧ 0 < envDrivenRates.nu ∧ envDrivenRates.nu < 1 ∧
        0 < envDrivenRates.gamma ∧ 0 < envDrivenRates.delta ∧ 0 < envDrivenRates.d ∧
        0 < envDrivenRates.omegaS ∧ 0 < envDrivenRates.omegaA ∧ 0 < envDrivenRates.epsilon ∧
        0 < envDrivenRates.sigmaS ∧ 0 < envDrivenRates.sigmaE ∧ 0 < envDrivenRates.sigmaIs ∧
        0 < envDrivenRates.sigmaIa ∧ 0 < envDrivenRates.sigmaB) ∧
      printedR0 envDrivenRates < 1 ∧
      1 < basicReprodNum envDrivenRates ∧
      (∃! x : EuclideanSpace ℝ (Fin 6),
        x ∈ ODE.nonnegOrthant (Fin 6) ∧ 0 < x idxE ∧ odeDrift envDrivenRates x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 6),
        x ∈ ODE.nonnegOrthant (Fin 6) → 0 < x idxE → odeDrift envDrivenRates x = 0 →
          ∀ i : Fin 6, 0 < x i) := by
  have hp : NonnegRates envDrivenRates := by
    rw [envDrivenRates_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [baselineRates_Lambda, baselineRates_mu, baselineRates_betaS, baselineRates_betaA,
        baselineRates_K, baselineRates_sigma, baselineRates_nu, baselineRates_gamma,
        baselineRates_delta, baselineRates_d, baselineRates_omegaS, baselineRates_omegaA,
        baselineRates_epsilon, baselineRates_sigmaS, baselineRates_sigmaE, baselineRates_sigmaIs,
        baselineRates_sigmaIa, baselineRates_sigmaB] <;>
      norm_num
  have hpos_all : 0 < envDrivenRates.Lambda ∧ 0 < envDrivenRates.mu ∧ 0 < envDrivenRates.betaS ∧
      0 < envDrivenRates.betaA ∧ 0 < envDrivenRates.betaB ∧ 0 < envDrivenRates.K ∧
      0 < envDrivenRates.sigma ∧ 0 < envDrivenRates.nu ∧ envDrivenRates.nu < 1 ∧
      0 < envDrivenRates.gamma ∧ 0 < envDrivenRates.delta ∧ 0 < envDrivenRates.d ∧
      0 < envDrivenRates.omegaS ∧ 0 < envDrivenRates.omegaA ∧ 0 < envDrivenRates.epsilon ∧
      0 < envDrivenRates.sigmaS ∧ 0 < envDrivenRates.sigmaE ∧ 0 < envDrivenRates.sigmaIs ∧
      0 < envDrivenRates.sigmaIa ∧ 0 < envDrivenRates.sigmaB := by
    rw [envDrivenRates_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [baselineRates_Lambda, baselineRates_mu, baselineRates_betaS, baselineRates_betaA,
        baselineRates_K, baselineRates_sigma, baselineRates_nu, baselineRates_gamma,
        baselineRates_delta, baselineRates_d, baselineRates_omegaS, baselineRates_omegaA,
        baselineRates_epsilon, baselineRates_sigmaS, baselineRates_sigmaE, baselineRates_sigmaIs,
        baselineRates_sigmaIa, baselineRates_sigmaB] <;>
      norm_num
  have hprint : printedR0 envDrivenRates < 1 := by
    rw [envDrivenRates_def]
    simp only [printedR0_apply, baselineRates_Lambda, baselineRates_mu, baselineRates_betaS,
      baselineRates_betaA, baselineRates_K, baselineRates_sigma, baselineRates_nu,
      baselineRates_gamma, baselineRates_delta, baselineRates_d, baselineRates_omegaS,
      baselineRates_omegaA, baselineRates_epsilon]
    norm_num
  have hR0 : 1 < basicReprodNum envDrivenRates := by
    rw [envDrivenRates_def]
    simp only [basicReprodNum_apply, baselineRates_Lambda, baselineRates_mu, baselineRates_betaS,
      baselineRates_betaA, baselineRates_K, baselineRates_sigma, baselineRates_nu,
      baselineRates_gamma, baselineRates_delta, baselineRates_d, baselineRates_omegaS,
      baselineRates_omegaA, baselineRates_epsilon]
    norm_num
  have hex : ∃! x : EuclideanSpace ℝ (Fin 6),
      x ∈ ODE.nonnegOrthant (Fin 6) ∧ 0 < x idxE ∧ odeDrift envDrivenRates x = 0 :=
    (existsUnique_endemicEquilibrium_iff hp hpos_all.1 hpos_all.2.1 hpos_all.2.2.2.2.2.1
      hpos_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).mpr hR0
  refine ⟨hp, hpos_all, hprint, hR0, hex, fun x hx hE hdrift i ↦ ?_⟩
  obtain ⟨hE_mem, hx_eq, _⟩ := (isEndemicEquilibrium_iff hp hpos_all.1 hpos_all.2.1
    hpos_all.2.2.2.2.2.1 hpos_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x).mp ⟨hx, hE, hdrift⟩
  have hsm : 0 < envDrivenRates.sigma + envDrivenRates.mu := hp.sigma_add_mu_pos hpos_all.2.1
  have hnum_pos : 0 < envDrivenRates.Lambda - (envDrivenRates.sigma + envDrivenRates.mu) * x idxE :=
    by linarith [(lt_div_iff₀ hsm).mp hE_mem.2]
  have hS_pos : 0 < endemicS envDrivenRates (x idxE) := div_pos hnum_pos hpos_all.2.1
  have haS : 0 < alphaS envDrivenRates := by
    rw [envDrivenRates_def, alphaS_apply]
    simp only [baselineRates_nu, baselineRates_sigma, baselineRates_mu, baselineRates_d,
      baselineRates_gamma]
    norm_num
  have haA : 0 < alphaA envDrivenRates := by
    rw [envDrivenRates_def, alphaA_apply]
    simp only [baselineRates_nu, baselineRates_sigma, baselineRates_mu, baselineRates_d,
      baselineRates_delta]
    norm_num
  have hrho : 0 < rhoEE envDrivenRates := by
    rw [rhoEE_apply]
    exact div_pos (add_pos (mul_pos hpos_all.2.2.2.2.2.2.2.2.2.1 haS)
      (mul_pos hpos_all.2.2.2.2.2.2.2.2.2.2.1 haA)) hpos_all.2.1
  have hzeta : 0 < zetaEE envDrivenRates := by
    rw [zetaEE_apply]
    exact div_pos (add_pos (mul_pos hpos_all.2.2.2.2.2.2.2.2.2.2.2.2.1 haS)
      (mul_pos hpos_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1 haA)) hpos_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hx_eq]
  fin_cases i
  · exact hS_pos
  · exact hE_mem.1
  · exact mul_pos haS hE_mem.1
  · exact mul_pos haA hE_mem.1
  · exact mul_pos hrho hE_mem.1
  · exact mul_pos hzeta hE_mem.1

end Papers.arxiv_2512_15118

end
end
