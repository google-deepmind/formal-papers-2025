module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Knaeble, Qinyun Lin, Erich
   Kummerfeld, Kenneth A. Frank, "Sensitivity Analysis of the Consistency Assumption",
   arXiv:2512.21379 (v1), https://arxiv.org/abs/2512.21379. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Potential Outcomes on Filtered Probability Spaces (`arXiv:2512.21379v1`, Section 2)

This module formalizes Section 2 ("Notation and definitions") of Brian Knaeble, Qinyun Lin,
Erich Kummerfeld, and Kenneth A. Frank, *"Sensitivity Analysis of the Consistency Assumption"*
(`arXiv:2512.21379v1`).

Each individual $i \in I = \{1, \dots, N\}$ carries a natural three-stage filtered probability
space $(\Omega_i, \mathcal{F}_{i,2}, \mathbb{F}_i, P_i)$ with filtration
$\mathcal{F}_{i,0} \subseteq \mathcal{F}_{i,1} \subseteq \mathcal{F}_{i,2}$ and two interventional
three-stage filtered probability spaces
$\{(\Omega_{i,x}, \mathcal{F}_{i,x,2}, \mathbb{F}_{i,x}, P_{i,x})\}_{x \in \{0, 1\}}$ whose
initial-time restrictions $(\Omega_i, \mathcal{F}_{i,0}, P_i) \cong
(\Omega_{i,x}, \mathcal{F}_{i,x,0}, P_{i,x})$ are isomorphic as probability spaces, along with
optional intermediate-time isomorphisms (`first`) at stage $1$.

## Main declarations

- `Papers.arxiv_2512_21379.boolToReal`: binary indicator map $\mathrm{Bool} \to \mathbb{R}$.
- `Papers.arxiv_2512_21379.ThreeStageSpace`: three-stage filtered probability space
  $(\Omega, \mathcal{F}_2, (\mathcal{F}_0, \mathcal{F}_1, \mathcal{F}_2), P)$ built on
  `MeasureTheory.Filtration`.
- `Papers.arxiv_2512_21379.MeasureSpaceIso`: measure-preserving measurable equivalence between
  two explicit probability spaces (`MeasurableEquiv` + `MeasureTheory.MeasurePreserving`).
- `Papers.arxiv_2512_21379.IndividualTrial`: individual $i$'s natural and interventional
  three-stage filtered probability spaces, initial-time isomorphisms, $\mathcal{F}_{i,1}$-measurable
  treatment $X_i$, $\mathcal{F}_{i,2}$-measurable outcome $Y_i$, and
  $\mathcal{F}_{i,x,2}$-measurable stochastic potential outcomes $Y_{i,x}$ (`stochdef`).
- `Papers.arxiv_2512_21379.IntermediateIso`: intermediate-time isomorphism assumption (`first`)
  transporting $X_i$ measurably and measure-preservingly onto $\Omega_{i,0}$ and $\Omega_{i,1}$.
- `Papers.arxiv_2512_21379.IndividualTrial.propensity`,
  `Papers.arxiv_2512_21379.IndividualTrial.intvPrognosis` (`ints`),
  `Papers.arxiv_2512_21379.IndividualTrial.natCondPrognosis` (`nats`), and
  `Papers.arxiv_2512_21379.IndividualTrial.intermediatePrognosis`: individual expectations and
  intermediate conditional prognosis random variables $R_{i|x}$, with tower-property identities.
- `Papers.arxiv_2512_21379.IndividualTrial.IsConsistent` (`0consdef`) and
  `Papers.arxiv_2512_21379.IndividualTrial.isConsistent_iff_prognosis_eq` (`0conspar`):
  stochastic consistency $(Y_i \mid X_i = x) =^d Y_{i,x}$ and its equivalence with
  $r_{i|x} = r_i(x)$ for dichotomous outcomes under $0 < \pi_i < 1$.
- `Papers.arxiv_2512_21379.PopulationStudy`: finite population $I = \mathrm{Fin}\,N$ (`NeZero N`)
  with uniform measure $\mathrm{Pr}$, observed treatment/outcome realizations $(x_i, y_i)$,
  unconfounding predicates (`back1`, `longconf`, `back2`, `0back3`), and population estimands
  $\tau$ (`taucausal`) and $\psi$ (`psinoncausal`).

## Source correspondence

Source: `Short.tex` (`arXiv:2512.21379v1`).

- Section 2.1, lines 169–201 & Eq. (1) (`Short.tex:190`): `ThreeStageSpace`, `MeasureSpaceIso`,
  `IndividualTrial`, `IntermediateIso`, `PopulationStudy.popMeasure`.
- Section 2.2, lines 202–216 & Eq. (2) (`Short.tex:215`): `IndividualTrial.treat`,
  `IndividualTrial.outcome`, `IndividualTrial.potFalse`, `IndividualTrial.potTrue`,
  `IntermediateIso.intvTreatFalse`, `IntermediateIso.intvTreatTrue`.
- Section 2.3, lines 217–225, Eq. (3) (`Short.tex:219`), Eq. (4) (`Short.tex:219`), line 221:
  `IndividualTrial.propensity`, `IndividualTrial.intvPrognosis`,
  `IndividualTrial.intvPrognosis_false_eq_probReal`,
  `IndividualTrial.intvPrognosis_true_eq_probReal`, `IndividualTrial.natCondPrognosis`,
  `IndividualTrial.natCondPrognosis_eq_integral_natCondMeasure`,
  `IndividualTrial.intermediatePrognosis`,
  `IndividualTrial.setAverage_intermediatePrognosis_eq_natCondPrognosis`.
- Section 2.5, lines 231–264, Eq. (5) (`Short.tex:232`), Eq. (6) (`Short.tex:236`), Eq. (7)
  (`Short.tex:249`), Eq. (8) (`Short.tex:252–255`), Eq. (9) (`Short.tex:258`), Eq. (10)
  (`Short.tex:260`): `IndividualTrial.IsConsistent`,
  `IndividualTrial.isConsistent_iff_prognosis_eq`, `IndividualTrial.IsVersionUnconfounded`,
  `IntermediateIso.IsInterventionalVersionUnconfounded`,
  `PopulationStudy.IsBackgroundUnconfounded`, `PopulationStudy.IsVersionUnconfounded`,
  `PopulationStudy.IsObservedUnconfounded`, `PopulationStudy.IsInterventionalUnconfounded`,
  `PopulationStudy.isObservedUnconfounded_iff_isInterventionalUnconfounded`.
- Section 2.6, lines 279–292, Eq. (11) (`Short.tex:283`), Eq. (12) (`Short.tex:288`):
  `PopulationStudy.causalEstimand`, `PopulationStudy.nonCausalEstimand`,
  `PopulationStudy.nonCausalEstimand_eq_causalEstimand_of_consistent`.

## Formalization Notes

- `Short.tex:221, 251–264` (Eq. (8)): the source writes
  $\forall i \in I,\, (R_{i|0}, R_{i|1}) \perp X_i$,
  where $R_{i|x} := E(Y_i \mid \mathcal{F}_{i,1}) \mid (X_i = x)$ are conditional random variables
  supported on the disjoint events $\{X_i = 0\}$ and $\{X_i = 1\}$, so the joint pair
  $(R_{i|0}, R_{i|1})$ is ill-typed on $\Omega_i$. The ambient-space reading
  $E(Y_i \mid \mathcal{F}_{i,1}) \perp X_i$ (`IndividualTrial.IsVersionUnconfounded`) is well-typed
  without Eq. (1), but under $0 < \pi_i < 1$ it forces $r_{i|1} = r_{i|0}$ and $\psi = 0$
  (`natCondPrognosis_true_eq_false_of_isVersionUnconfounded`,
  `nonCausalEstimand_eq_zero_of_isVersionUnconfounded`). Under Eq. (1) (`IntermediateIso`), the
  non-collapsing interventional repair `IntermediateIso.IsInterventionalVersionUnconfounded`
  ($E(Y_{i,x} \mid \mathcal{F}_{i,x,1}) \perp X_i$ on $\Omega_{i,x}$) eliminates version-effect bias
  while allowing $\tau = \psi \neq 0$ (witnessed in `Applications.lean`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2512_21379

/-- Binary indicator mapping `false ↦ 0` and `true ↦ 1` into `ℝ`. -/
@[expose] def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

theorem boolToReal_def (b : Bool) : boolToReal b = if b then 1 else 0 := rfl

@[simp]
theorem boolToReal_false : boolToReal false = 0 := rfl

@[simp]
theorem boolToReal_true : boolToReal true = 1 := rfl

theorem boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> norm_num

theorem boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> norm_num

theorem measurable_boolToReal : Measurable boolToReal :=
  Measurable.of_discrete

/-- Measure-preserving measurable isomorphism $(\Omega, \mathcal{F}, P) \cong
(\Omega', \mathcal{F}', P')$ between two explicit measurable spaces with measures. -/
structure MeasureSpaceIso {Ω Ω' : Type*} (m : MeasurableSpace Ω) (μ : @Measure Ω m)
    (m' : MeasurableSpace Ω') (μ' : @Measure Ω' m') where
  /-- Underlying measurable equivalence $(\Omega, \mathcal{F}) \simeq^{\mathrm{m}}
  (\Omega', \mathcal{F}')$. -/
  toMeasurableEquiv : @MeasurableEquiv Ω Ω' m m'
  /-- Pushforward of $\mu$ along `toMeasurableEquiv` equals $\mu'$. -/
  measurePreserving : @MeasurePreserving Ω Ω' m m' toMeasurableEquiv μ μ'

namespace MeasureSpaceIso

/-- Reflexive isomorphism of $(\Omega, \mathcal{F}, \mu)$ with itself. -/
@[expose] def refl {Ω : Type*} (m : MeasurableSpace Ω) (μ : @Measure Ω m) :
    MeasureSpaceIso m μ m μ :=
  let _ : MeasurableSpace Ω := m
  { toMeasurableEquiv := MeasurableEquiv.refl Ω
    measurePreserving := MeasurePreserving.id μ }

/-- Symmetric inverse of a measure-space isomorphism. -/
@[expose] def symm {Ω Ω' : Type*} {m : MeasurableSpace Ω} {μ : @Measure Ω m}
    {m' : MeasurableSpace Ω'} {μ' : @Measure Ω' m'} (e : MeasureSpaceIso m μ m' μ') :
    MeasureSpaceIso m' μ' m μ :=
  let _ : MeasurableSpace Ω := m
  let _ : MeasurableSpace Ω' := m'
  { toMeasurableEquiv := e.toMeasurableEquiv.symm
    measurePreserving := e.measurePreserving.symm e.toMeasurableEquiv }

/-- Composition of two measure-space isomorphisms. -/
@[expose] def trans {Ω₁ Ω₂ Ω₃ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : @Measure Ω₁ m₁}
    {m₂ : MeasurableSpace Ω₂} {μ₂ : @Measure Ω₂ m₂}
    {m₃ : MeasurableSpace Ω₃} {μ₃ : @Measure Ω₃ m₃}
    (e₁ : MeasureSpaceIso m₁ μ₁ m₂ μ₂) (e₂ : MeasureSpaceIso m₂ μ₂ m₃ μ₃) :
    MeasureSpaceIso m₁ μ₁ m₃ μ₃ :=
  let _ : MeasurableSpace Ω₁ := m₁
  let _ : MeasurableSpace Ω₂ := m₂
  let _ : MeasurableSpace Ω₃ := m₃
  { toMeasurableEquiv := e₁.toMeasurableEquiv.trans e₂.toMeasurableEquiv
    measurePreserving := e₂.measurePreserving.comp e₁.measurePreserving }

/-- A measure-space isomorphism preserves the measure of preimages of measurable sets. -/
theorem measure_preimage {Ω Ω' : Type*} {m : MeasurableSpace Ω} {μ : @Measure Ω m}
    {m' : MeasurableSpace Ω'} {μ' : @Measure Ω' m'} (e : MeasureSpaceIso m μ m' μ')
    {s : Set Ω'} (hs : MeasurableSet[m'] s) :
    μ (e.toMeasurableEquiv ⁻¹' s) = μ' s := by
  let _ : MeasurableSpace Ω := m
  let _ : MeasurableSpace Ω' := m'
  exact e.measurePreserving.measure_preimage hs.nullMeasurableSet

end MeasureSpaceIso

/-- A three-stage filtered probability space $(\Omega, \mathcal{F}_2, \mathbb{F}, P)$ with
$\mathbb{F} = (\mathcal{F}_0, \mathcal{F}_1, \mathcal{F}_2)$ satisfying
$\mathcal{F}_0 \subseteq \mathcal{F}_1 \subseteq \mathcal{F}_2$ and terminal $\sigma$-algebra
$\mathbb{F}(2) = \mathcal{F}_2$ (Section 2.1). -/
structure ThreeStageSpace (Ω : Type*) where
  /-- Terminal $\sigma$-algebra $\mathcal{F}_2$ at outcome measurement. -/
  m₂ : MeasurableSpace Ω
  /-- Three-stage filtration $\mathbb{F} = (\mathcal{F}_0, \mathcal{F}_1, \mathcal{F}_2)$ indexed by
  `Fin 3`. -/
  filtration : @Filtration Ω (Fin 3) _ m₂
  /-- Terminal stage of the filtration equals $\mathcal{F}_2$. -/
  filtration_two : filtration 2 = m₂
  /-- Probability measure $P$ on $(\Omega, \mathcal{F}_2)$. -/
  prob : @Measure Ω m₂
  /-- $P$ is a probability measure on $(\Omega, \mathcal{F}_2)$. -/
  isProb : @IsProbabilityMeasure Ω m₂ prob

namespace ThreeStageSpace

variable {Ω : Type*} (S : ThreeStageSpace Ω)

/-- Outset background sub-$\sigma$-algebra $\mathcal{F}_0 := \mathbb{F}(0)$. -/
@[expose, instance_reducible] def m₀ : MeasurableSpace Ω := S.filtration 0

/-- Treatment-determination sub-$\sigma$-algebra $\mathcal{F}_1 := \mathbb{F}(1)$. -/
@[expose, instance_reducible] def m₁ : MeasurableSpace Ω := S.filtration 1

theorem m₀_def : S.m₀ = S.filtration 0 := rfl

theorem m₁_def : S.m₁ = S.filtration 1 := rfl

/-- Nestedness $\mathcal{F}_0 \subseteq \mathcal{F}_1$. -/
theorem hm₀₁ : S.m₀ ≤ S.m₁ :=
  S.filtration.mono (by decide : (0 : Fin 3) ≤ 1)

/-- Nestedness $\mathcal{F}_1 \subseteq \mathcal{F}_2$. -/
theorem hm₁₂ : S.m₁ ≤ S.m₂ := by
  simpa only [m₁, ← S.filtration_two] using S.filtration.mono (by decide : (1 : Fin 3) ≤ 2)

/-- Nestedness $\mathcal{F}_0 \subseteq \mathcal{F}_2$. -/
theorem hm₀₂ : S.m₀ ≤ S.m₂ :=
  S.hm₀₁.trans S.hm₁₂

/-- Restriction $P|_{\mathcal{F}_0}$ of the probability measure to $\mathcal{F}_0$. -/
noncomputable def trim₀ : @Measure Ω S.m₀ :=
  @Measure.trim Ω S.m₀ S.m₂ S.prob S.hm₀₂

/-- Restriction $P|_{\mathcal{F}_1}$ of the probability measure to $\mathcal{F}_1$. -/
noncomputable def trim₁ : @Measure Ω S.m₁ :=
  @Measure.trim Ω S.m₁ S.m₂ S.prob S.hm₁₂

/-- Constructor building a `ThreeStageSpace` directly from nested $\sigma$-algebras
`m₀ ≤ m₁ ≤ m₂` and a probability measure on `m₂`. -/
@[expose] def ofNested {Ω : Type*} (m₀ m₁ m₂ : MeasurableSpace Ω) (hm₀₁ : m₀ ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (prob : @Measure Ω m₂) (isProb : @IsProbabilityMeasure Ω m₂ prob) : ThreeStageSpace Ω where
  m₂ := m₂
  filtration :=
    { seq := ![m₀, m₁, m₂]
      mono' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact le_rfl
        · exact hm₀₁
        · exact hm₀₁.trans hm₁₂
        · exact absurd hij (by decide)
        · exact le_rfl
        · exact hm₁₂
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact le_rfl
      le' := fun i ↦ by
        fin_cases i
        · exact hm₀₁.trans hm₁₂
        · exact hm₁₂
        · exact le_rfl }
  filtration_two := rfl
  prob := prob
  isProb := isProb

@[simp]
theorem ofNested_m₀ {Ω : Type*} (m₀ m₁ m₂ : MeasurableSpace Ω) (hm₀₁ : m₀ ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (prob : @Measure Ω m₂) (isProb : @IsProbabilityMeasure Ω m₂ prob) :
    (ofNested m₀ m₁ m₂ hm₀₁ hm₁₂ prob isProb).m₀ = m₀ := rfl

@[simp]
theorem ofNested_m₁ {Ω : Type*} (m₀ m₁ m₂ : MeasurableSpace Ω) (hm₀₁ : m₀ ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (prob : @Measure Ω m₂) (isProb : @IsProbabilityMeasure Ω m₂ prob) :
    (ofNested m₀ m₁ m₂ hm₀₁ hm₁₂ prob isProb).m₁ = m₁ := rfl

@[simp]
theorem ofNested_m₂ {Ω : Type*} (m₀ m₁ m₂ : MeasurableSpace Ω) (hm₀₁ : m₀ ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (prob : @Measure Ω m₂) (isProb : @IsProbabilityMeasure Ω m₂ prob) :
    (ofNested m₀ m₁ m₂ hm₀₁ hm₁₂ prob isProb).m₂ = m₂ := rfl

@[simp]
theorem ofNested_prob {Ω : Type*} (m₀ m₁ m₂ : MeasurableSpace Ω) (hm₀₁ : m₀ ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (prob : @Measure Ω m₂) (isProb : @IsProbabilityMeasure Ω m₂ prob) :
    (ofNested m₀ m₁ m₂ hm₀₁ hm₁₂ prob isProb).prob = prob := rfl

end ThreeStageSpace

/-- Individual $i$'s bundle of natural and interventional three-stage filtered probability spaces
$(\Omega_i, \mathcal{F}_{i,2}, \mathbb{F}_i, P_i)$ and
$\{(\Omega_{i,x}, \mathcal{F}_{i,x,2}, \mathbb{F}_{i,x}, P_{i,x})\}_{x \in \{0, 1\}}$, together
with initial-time isomorphisms at $\mathcal{F}_{i,0}$ and dichotomous random variables $X_i$,
$Y_i$, $Y_{i,0}$, $Y_{i,1}$ (Sections 2.1–2.2). -/
structure IndividualTrial (Ω Ω₀ Ω₁ : Type*) where
  /-- Natural three-stage filtered probability space $(\Omega_i, \mathcal{F}_{i,2}, \mathbb{F}_i,
  P_i)$. -/
  nat : ThreeStageSpace Ω
  /-- Control interventional filtered probability space
  $(\Omega_{i,0}, \mathcal{F}_{i,0,2}, \mathbb{F}_{i,0}, P_{i,0})$. -/
  intvFalse : ThreeStageSpace Ω₀
  /-- Active-treatment interventional filtered probability space
  $(\Omega_{i,1}, \mathcal{F}_{i,1,2}, \mathbb{F}_{i,1}, P_{i,1})$. -/
  intvTrue : ThreeStageSpace Ω₁
  /-- Outset isomorphism $(\Omega_i, \mathcal{F}_{i,0}, P_i) \cong
  (\Omega_{i,0}, \mathcal{F}_{i,0,0}, P_{i,0})$. -/
  initIsoFalse : MeasureSpaceIso nat.m₀ nat.trim₀ intvFalse.m₀ intvFalse.trim₀
  /-- Outset isomorphism $(\Omega_i, \mathcal{F}_{i,0}, P_i) \cong
  (\Omega_{i,1}, \mathcal{F}_{i,1,0}, P_{i,1})$. -/
  initIsoTrue : MeasureSpaceIso nat.m₀ nat.trim₀ intvTrue.m₀ intvTrue.trim₀
  /-- Dichotomous treatment random variable $X_i : \Omega_i \to \{0, 1\}$. -/
  treat : Ω → Bool
  /-- $X_i$ is $\mathcal{F}_{i,1}$-measurable. -/
  measurable_treat_m₁ : @Measurable Ω Bool nat.m₁ inferInstance treat
  /-- Dichotomous natural outcome random variable $Y_i : \Omega_i \to \{0, 1\}$. -/
  outcome : Ω → Bool
  /-- $Y_i$ is $\mathcal{F}_{i,2}$-measurable. -/
  measurable_outcome : @Measurable Ω Bool nat.m₂ inferInstance outcome
  /-- Stochastic potential outcome $Y_{i,0} : \Omega_{i,0} \to \{0, 1\}$ (`stochdef`). -/
  potFalse : Ω₀ → Bool
  /-- $Y_{i,0}$ is $\mathcal{F}_{i,0,2}$-measurable. -/
  measurable_potFalse : @Measurable Ω₀ Bool intvFalse.m₂ inferInstance potFalse
  /-- Stochastic potential outcome $Y_{i,1} : \Omega_{i,1} \to \{0, 1\}$ (`stochdef`). -/
  potTrue : Ω₁ → Bool
  /-- $Y_{i,1}$ is $\mathcal{F}_{i,1,2}$-measurable. -/
  measurable_potTrue : @Measurable Ω₁ Bool intvTrue.m₂ inferInstance potTrue

/-- Intermediate-time isomorphism assumption (`first`, eq. (1), line 190):
$(\Omega_i, \mathcal{F}_{i,1}, P_i) \cong (\Omega_{i,0}, \mathcal{F}_{i,0,1}, P_{i,0}) \cong
(\Omega_{i,1}, \mathcal{F}_{i,1,1}, P_{i,1})$. -/
structure IntermediateIso {Ω Ω₀ Ω₁ : Type*} (T : IndividualTrial Ω Ω₀ Ω₁) where
  /-- Stage-$1$ isomorphism $(\Omega_i, \mathcal{F}_{i,1}, P_i) \cong
  (\Omega_{i,0}, \mathcal{F}_{i,0,1}, P_{i,0})$. -/
  isoFalse : MeasureSpaceIso T.nat.m₁ T.nat.trim₁ T.intvFalse.m₁ T.intvFalse.trim₁
  /-- Stage-$1$ isomorphism $(\Omega_i, \mathcal{F}_{i,1}, P_i) \cong
  (\Omega_{i,1}, \mathcal{F}_{i,1,1}, P_{i,1})$. -/
  isoTrue : MeasureSpaceIso T.nat.m₁ T.nat.trim₁ T.intvTrue.m₁ T.intvTrue.trim₁

namespace IntermediateIso

variable {Ω Ω₀ Ω₁ : Type*} {T : IndividualTrial Ω Ω₀ Ω₁} (h : IntermediateIso T)

/-- Induced isomorphism $(\Omega_{i,0}, \mathcal{F}_{i,0,1}, P_{i,0}) \cong
(\Omega_{i,1}, \mathcal{F}_{i,1,1}, P_{i,1})$ under (`first`). -/
noncomputable def isoFalseToTrue :
    MeasureSpaceIso T.intvFalse.m₁ T.intvFalse.trim₁ T.intvTrue.m₁ T.intvTrue.trim₁ :=
  h.isoFalse.symm.trans h.isoTrue

/-- Transported natural treatment $X_i$ on $\Omega_{i,0}$ under (`first`). -/
def intvTreatFalse : Ω₀ → Bool :=
  let _ : MeasurableSpace Ω := T.nat.m₁
  let _ : MeasurableSpace Ω₀ := T.intvFalse.m₁
  T.treat ∘ h.isoFalse.toMeasurableEquiv.symm

/-- Transported natural treatment $X_i$ on $\Omega_{i,1}$ under (`first`). -/
def intvTreatTrue : Ω₁ → Bool :=
  let _ : MeasurableSpace Ω := T.nat.m₁
  let _ : MeasurableSpace Ω₁ := T.intvTrue.m₁
  T.treat ∘ h.isoTrue.toMeasurableEquiv.symm

theorem intvTreatFalse_def :
    h.intvTreatFalse =
      (let _ : MeasurableSpace Ω := T.nat.m₁
       let _ : MeasurableSpace Ω₀ := T.intvFalse.m₁
       T.treat ∘ h.isoFalse.toMeasurableEquiv.symm) := by rfl

theorem intvTreatTrue_def :
    h.intvTreatTrue =
      (let _ : MeasurableSpace Ω := T.nat.m₁
       let _ : MeasurableSpace Ω₁ := T.intvTrue.m₁
       T.treat ∘ h.isoTrue.toMeasurableEquiv.symm) := by rfl

/-- Under (`first`), the transported treatment on $\Omega_{i,0}$ is $\mathcal{F}_{i,0,1}$-measurable
(Section 2.2, line 205). -/
theorem measurable_intvTreatFalse_m₁ :
    @Measurable Ω₀ Bool T.intvFalse.m₁ inferInstance h.intvTreatFalse := by
  let _ : MeasurableSpace Ω := T.nat.m₁
  let _ : MeasurableSpace Ω₀ := T.intvFalse.m₁
  exact T.measurable_treat_m₁.comp h.isoFalse.toMeasurableEquiv.symm.measurable

/-- Under (`first`), the transported treatment on $\Omega_{i,1}$ is $\mathcal{F}_{i,1,1}$-measurable
(Section 2.2, line 205). -/
theorem measurable_intvTreatTrue_m₁ :
    @Measurable Ω₁ Bool T.intvTrue.m₁ inferInstance h.intvTreatTrue := by
  let _ : MeasurableSpace Ω := T.nat.m₁
  let _ : MeasurableSpace Ω₁ := T.intvTrue.m₁
  exact T.measurable_treat_m₁.comp h.isoTrue.toMeasurableEquiv.symm.measurable

/-- Measurability of `intvTreatFalse` with respect to $\mathcal{F}_{i,0,2}$. -/
theorem measurable_intvTreatFalse :
    @Measurable Ω₀ Bool T.intvFalse.m₂ inferInstance h.intvTreatFalse :=
  h.measurable_intvTreatFalse_m₁.mono T.intvFalse.hm₁₂ le_rfl

/-- Measurability of `intvTreatTrue` with respect to $\mathcal{F}_{i,1,2}$. -/
theorem measurable_intvTreatTrue :
    @Measurable Ω₁ Bool T.intvTrue.m₂ inferInstance h.intvTreatTrue :=
  h.measurable_intvTreatTrue_m₁.mono T.intvTrue.hm₁₂ le_rfl

/-- Under (`first`), $P_{i,0}(X_i = x) = P_i(X_i = x)$ on $\Omega_{i,0}$. -/
theorem prob_intvTreatFalse_eq (x : Bool) :
    T.intvFalse.prob {ω₀ | h.intvTreatFalse ω₀ = x} = T.nat.prob {ω | T.treat ω = x} := by
  have hs_nat : MeasurableSet[T.nat.m₁] {ω | T.treat ω = x} :=
    T.measurable_treat_m₁ (measurableSet_singleton x)
  have hs_intv : MeasurableSet[T.intvFalse.m₁] {ω₀ | h.intvTreatFalse ω₀ = x} :=
    h.measurable_intvTreatFalse_m₁ (measurableSet_singleton x)
  have hiso : T.intvFalse.trim₁ {ω₀ | h.intvTreatFalse ω₀ = x} =
      T.nat.trim₁ {ω | T.treat ω = x} := by
    let _ : MeasurableSpace Ω := T.nat.m₁
    let _ : MeasurableSpace Ω₀ := T.intvFalse.m₁
    have hpre : h.isoFalse.toMeasurableEquiv.symm ⁻¹' {ω | T.treat ω = x} =
        {ω₀ | h.intvTreatFalse ω₀ = x} := rfl
    rw [← hpre]
    exact h.isoFalse.symm.measure_preimage hs_nat
  let _ : MeasurableSpace Ω := T.nat.m₂
  let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
  rw [← trim_measurableSet_eq T.intvFalse.hm₁₂ hs_intv,
    ← trim_measurableSet_eq T.nat.hm₁₂ hs_nat]
  exact hiso

/-- Under (`first`), $P_{i,1}(X_i = x) = P_i(X_i = x)$ on $\Omega_{i,1}$. -/
theorem prob_intvTreatTrue_eq (x : Bool) :
    T.intvTrue.prob {ω₁ | h.intvTreatTrue ω₁ = x} = T.nat.prob {ω | T.treat ω = x} := by
  have hs_nat : MeasurableSet[T.nat.m₁] {ω | T.treat ω = x} :=
    T.measurable_treat_m₁ (measurableSet_singleton x)
  have hs_intv : MeasurableSet[T.intvTrue.m₁] {ω₁ | h.intvTreatTrue ω₁ = x} :=
    h.measurable_intvTreatTrue_m₁ (measurableSet_singleton x)
  have hiso : T.intvTrue.trim₁ {ω₁ | h.intvTreatTrue ω₁ = x} =
      T.nat.trim₁ {ω | T.treat ω = x} := by
    let _ : MeasurableSpace Ω := T.nat.m₁
    let _ : MeasurableSpace Ω₁ := T.intvTrue.m₁
    have hpre : h.isoTrue.toMeasurableEquiv.symm ⁻¹' {ω | T.treat ω = x} =
        {ω₁ | h.intvTreatTrue ω₁ = x} := rfl
    rw [← hpre]
    exact h.isoTrue.symm.measure_preimage hs_nat
  let _ : MeasurableSpace Ω := T.nat.m₂
  let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
  rw [← trim_measurableSet_eq T.intvTrue.hm₁₂ hs_intv,
    ← trim_measurableSet_eq T.nat.hm₁₂ hs_nat]
  exact hiso

/-- Non-collapsing interventional stage-`1` version unconfounding under Eq. (1) (`Short.tex:190`,
repairing the ill-typed Eq. (8) at `Short.tex:254`): on each interventional space $\Omega_{i,x}$,
$E(Y_{i,x} \mid \mathcal{F}_{i,x,1})$ is independent of the transported treatment $X_i$. Unlike
`IndividualTrial.IsVersionUnconfounded`, this allows $\psi \neq 0$ and $\tau \neq 0$. -/
def IsInterventionalVersionUnconfounded : Prop :=
  (let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
   IndepFun (condExp T.intvFalse.m₁ T.intvFalse.prob (boolToReal ∘ T.potFalse))
     h.intvTreatFalse T.intvFalse.prob) ∧
  (let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
   IndepFun (condExp T.intvTrue.m₁ T.intvTrue.prob (boolToReal ∘ T.potTrue))
     h.intvTreatTrue T.intvTrue.prob)

theorem isInterventionalVersionUnconfounded_def :
    h.IsInterventionalVersionUnconfounded ↔
      (let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
       IndepFun (condExp T.intvFalse.m₁ T.intvFalse.prob (boolToReal ∘ T.potFalse))
         h.intvTreatFalse T.intvFalse.prob) ∧
      (let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
       IndepFun (condExp T.intvTrue.m₁ T.intvTrue.prob (boolToReal ∘ T.potTrue))
         h.intvTreatTrue T.intvTrue.prob) := Iff.rfl

end IntermediateIso

namespace IndividualTrial

variable {Ω Ω₀ Ω₁ : Type*} (T : IndividualTrial Ω Ω₀ Ω₁)

/-- Induced outset isomorphism $(\Omega_{i,0}, \mathcal{F}_{i,0,0}, P_{i,0}) \cong
(\Omega_{i,1}, \mathcal{F}_{i,1,0}, P_{i,1})$ (Section 2.1, line 186). -/
noncomputable def initIsoFalseToTrue :
    MeasureSpaceIso T.intvFalse.m₀ T.intvFalse.trim₀ T.intvTrue.m₀ T.intvTrue.trim₀ :=
  T.initIsoFalse.symm.trans T.initIsoTrue

/-- $X_i$ is measurable on the ambient natural $\sigma$-algebra $\mathcal{F}_{i,2}$. -/
theorem measurable_treat : @Measurable Ω Bool T.nat.m₂ inferInstance T.treat :=
  T.measurable_treat_m₁.mono T.nat.hm₁₂ le_rfl

/-- Natural treatment arm event $\{X_i = x\} \subseteq \Omega_i$. -/
def treatEvent (x : Bool) : Set Ω :=
  {ω | T.treat ω = x}

theorem treatEvent_def (x : Bool) : T.treatEvent x = {ω | T.treat ω = x} := by rfl

@[simp]
theorem mem_treatEvent (x : Bool) (ω : Ω) : ω ∈ T.treatEvent x ↔ T.treat ω = x := Iff.rfl

theorem measurableSet_treatEvent_m₁ (x : Bool) : MeasurableSet[T.nat.m₁] (T.treatEvent x) :=
  T.measurable_treat_m₁ (measurableSet_singleton x)

theorem measurableSet_treatEvent (x : Bool) : MeasurableSet[T.nat.m₂] (T.treatEvent x) :=
  T.nat.hm₁₂ _ (T.measurableSet_treatEvent_m₁ x)

/-- Individual propensity probability $\pi_i := P_i(X_i = 1)$ (Section 2.3, line 218). -/
noncomputable def propensity : ℝ :=
  by
    let _ : MeasurableSpace Ω := T.nat.m₂
    exact T.nat.prob.real (T.treatEvent true)

theorem propensity_def :
    T.propensity =
      (let _ : MeasurableSpace Ω := T.nat.m₂; T.nat.prob.real (T.treatEvent true)) := by rfl

/-- Real probability $P_i(X_i = x)$ of treatment arm $x \in \{0, 1\}$. -/
noncomputable def treatArmProb (x : Bool) : ℝ :=
  by
    let _ : MeasurableSpace Ω := T.nat.m₂
    exact T.nat.prob.real (T.treatEvent x)

theorem treatArmProb_def (x : Bool) :
    T.treatArmProb x =
      (let _ : MeasurableSpace Ω := T.nat.m₂; T.nat.prob.real (T.treatEvent x)) := by rfl

@[simp]
theorem treatArmProb_true : T.treatArmProb true = T.propensity := by rfl

/-- Complement probability $P_i(X_i = 0) = 1 - \pi_i$. -/
@[simp]
theorem treatArmProb_false : T.treatArmProb false = 1 - T.propensity := by
  let _ : MeasurableSpace Ω := T.nat.m₂
  have _ : IsProbabilityMeasure T.nat.prob := T.nat.isProb
  have hs : MeasurableSet (T.treatEvent true) := T.measurableSet_treatEvent true
  have hcompl : (T.treatEvent true)ᶜ = T.treatEvent false := by
    ext ω; cases h : T.treat ω <;> simp [treatEvent, h]
  have hadd := measureReal_union (μ := T.nat.prob) disjoint_compl_right hs.compl
  rw [Set.union_compl_self, probReal_univ, hcompl] at hadd
  change T.nat.prob.real (T.treatEvent false) = 1 - T.nat.prob.real (T.treatEvent true)
  linarith

theorem propensity_nonneg : 0 ≤ T.propensity := by
  let _ : MeasurableSpace Ω := T.nat.m₂
  exact measureReal_nonneg

theorem propensity_le_one : T.propensity ≤ 1 := by
  let _ : MeasurableSpace Ω := T.nat.m₂
  have _ : IsProbabilityMeasure T.nat.prob := T.nat.isProb
  exact measureReal_le_one

theorem treatEvent_true_ne_zero (hpos : 0 < T.propensity) :
    T.nat.prob (T.treatEvent true) ≠ 0 := by
  let _ : MeasurableSpace Ω := T.nat.m₂
  intro h0
  have : T.propensity = 0 := by simp [propensity_def, measureReal_def, h0]
  linarith

theorem treatEvent_false_ne_zero (hlt : T.propensity < 1) :
    T.nat.prob (T.treatEvent false) ≠ 0 := by
  let _ : MeasurableSpace Ω := T.nat.m₂
  intro h0
  have hfalse : T.treatArmProb false = 0 := by simp [treatArmProb_def, measureReal_def, h0]
  rw [treatArmProb_false] at hfalse
  linarith

/-- Conditional probability measure $P_i(\cdot \mid X_i = x)$ on $(\Omega_i, \mathcal{F}_{i,2})$. -/
noncomputable def natCondMeasure (x : Bool) : @Measure Ω T.nat.m₂ :=
  let _ : MeasurableSpace Ω := T.nat.m₂
  ProbabilityTheory.cond T.nat.prob (T.treatEvent x)

theorem natCondMeasure_def (x : Bool) :
    T.natCondMeasure x =
      (let _ : MeasurableSpace Ω := T.nat.m₂
       ProbabilityTheory.cond T.nat.prob (T.treatEvent x)) := by rfl

private theorem real_outcome_integrable {α : Type*} (m : MeasurableSpace α) (μ : @Measure α m)
    [_hfin : @IsFiniteMeasure α m μ] {f : α → Bool} (hf : @Measurable α Bool m inferInstance f) :
    let _ : MeasurableSpace α := m
    Integrable (boolToReal ∘ f) μ := by
  let _ : MeasurableSpace α := m
  refine Integrable.of_bound (measurable_boolToReal.comp hf).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (boolToReal_nonneg (f a))]
  exact boolToReal_le_one (f a)

private theorem integral_boolToReal_eq_probReal {α : Type*} (m : MeasurableSpace α)
    (μ : @Measure α m) [_hfin : @IsFiniteMeasure α m μ] {f : α → Bool}
    (hf : @Measurable α Bool m inferInstance f) :
    (let _ : MeasurableSpace α := m; ∫ a, boolToReal (f a) ∂μ) =
      (let _ : MeasurableSpace α := m; μ.real {a | f a = true}) := by
  let _ : MeasurableSpace α := m
  have hind : (fun a ↦ boolToReal (f a)) = {a | f a = true}.indicator (1 : α → ℝ) := by
    ext a; cases h : f a <;> simp [h]
  rw [hind]
  exact integral_indicator_one (s := {a | f a = true}) (hf (measurableSet_singleton true))

/-- Interventional prognosis probability $r_i(x) := E(Y_{i,x})$ (`ints`, eq. (3), line 219). -/
noncomputable def intvPrognosis (x : Bool) : ℝ :=
  match x with
  | false =>
      let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
      ∫ ω₀, boolToReal (T.potFalse ω₀) ∂T.intvFalse.prob
  | true =>
      let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
      ∫ ω₁, boolToReal (T.potTrue ω₁) ∂T.intvTrue.prob

theorem intvPrognosis_def (x : Bool) :
    T.intvPrognosis x =
      match x with
      | false =>
          let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
          ∫ ω₀, boolToReal (T.potFalse ω₀) ∂T.intvFalse.prob
      | true =>
          let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
          ∫ ω₁, boolToReal (T.potTrue ω₁) ∂T.intvTrue.prob := by rfl

@[simp]
theorem intvPrognosis_false_eq_probReal :
    T.intvPrognosis false =
      (let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
       T.intvFalse.prob.real {ω₀ | T.potFalse ω₀ = true}) := by
  let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
  have _ : IsProbabilityMeasure T.intvFalse.prob := T.intvFalse.isProb
  exact integral_boolToReal_eq_probReal T.intvFalse.m₂ T.intvFalse.prob T.measurable_potFalse

@[simp]
theorem intvPrognosis_true_eq_probReal :
    T.intvPrognosis true =
      (let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
       T.intvTrue.prob.real {ω₁ | T.potTrue ω₁ = true}) := by
  let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
  have _ : IsProbabilityMeasure T.intvTrue.prob := T.intvTrue.isProb
  exact integral_boolToReal_eq_probReal T.intvTrue.m₂ T.intvTrue.prob T.measurable_potTrue

theorem intvPrognosis_nonneg (x : Bool) : 0 ≤ T.intvPrognosis x := by
  cases x
  · rw [intvPrognosis_false_eq_probReal]
    let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
    exact measureReal_nonneg
  · rw [intvPrognosis_true_eq_probReal]
    let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
    exact measureReal_nonneg

theorem intvPrognosis_le_one (x : Bool) : T.intvPrognosis x ≤ 1 := by
  cases x
  · rw [intvPrognosis_false_eq_probReal]
    let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
    have _ : IsProbabilityMeasure T.intvFalse.prob := T.intvFalse.isProb
    exact measureReal_le_one
  · rw [intvPrognosis_true_eq_probReal]
    let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
    have _ : IsProbabilityMeasure T.intvTrue.prob := T.intvTrue.isProb
    exact measureReal_le_one

/-- Natural conditional prognosis probability $r_{i|x} := E(Y_i \mid X_i = x)$ (`nats`, eq. (4),
line 219), defined via expectation with respect to $P_i(\cdot \mid X_i = x)$ (set average on
$\{X_i = x\}$). -/
noncomputable def natCondPrognosis (x : Bool) : ℝ :=
  let _ : MeasurableSpace Ω := T.nat.m₂
  ⨍ ω in T.treatEvent x, boolToReal (T.outcome ω) ∂T.nat.prob

theorem natCondPrognosis_def (x : Bool) :
    T.natCondPrognosis x =
      (let _ : MeasurableSpace Ω := T.nat.m₂
       ⨍ ω in T.treatEvent x, boolToReal (T.outcome ω) ∂T.nat.prob) := by rfl

/-- `natCondPrognosis` equals the Bochner expectation of $Y_i$ under $P_i(\cdot \mid X_i = x)$. -/
theorem natCondPrognosis_eq_integral_natCondMeasure (x : Bool) :
    T.natCondPrognosis x =
      (let _ : MeasurableSpace Ω := T.nat.m₂
       ∫ ω, boolToReal (T.outcome ω) ∂T.natCondMeasure x) := by
  let _ : MeasurableSpace Ω := T.nat.m₂
  rw [natCondPrognosis_def, setAverage_eq', natCondMeasure_def, ProbabilityTheory.cond]

/-- `natCondPrognosis` equals the conditional probability $P_i(Y_i = 1 \mid X_i = x)$. -/
theorem natCondPrognosis_eq_cond_probReal (x : Bool) :
    T.natCondPrognosis x =
      (let _ : MeasurableSpace Ω := T.nat.m₂
       (T.natCondMeasure x).real {ω | T.outcome ω = true}) := by
  let _ : MeasurableSpace Ω := T.nat.m₂
  have _ : IsProbabilityMeasure T.nat.prob := T.nat.isProb
  rw [natCondPrognosis_eq_integral_natCondMeasure, natCondMeasure_def]
  exact integral_boolToReal_eq_probReal T.nat.m₂
    (ProbabilityTheory.cond T.nat.prob (T.treatEvent x)) T.measurable_outcome

theorem natCondPrognosis_nonneg (x : Bool) : 0 ≤ T.natCondPrognosis x := by
  rw [natCondPrognosis_eq_cond_probReal]
  let _ : MeasurableSpace Ω := T.nat.m₂
  exact measureReal_nonneg

theorem natCondPrognosis_le_one (x : Bool) : T.natCondPrognosis x ≤ 1 := by
  rw [natCondPrognosis_eq_cond_probReal, natCondMeasure_def]
  let _ : MeasurableSpace Ω := T.nat.m₂
  have _ : IsProbabilityMeasure T.nat.prob := T.nat.isProb
  exact measureReal_le_one

/-- Intermediate $\mathcal{F}_{i,1}$-conditional prognosis random variable
$E(Y_i \mid \mathcal{F}_{i,1})$ on $\Omega_i$, whose conditional law on $\{X_i = x\}$ represents
$R_{i|x} := E(Y_i \mid \mathcal{F}_{i,1}) \mid (X_i = x)$ (Section 2.3, line 221). -/
noncomputable def intermediatePrognosis : Ω → ℝ :=
  let _ : MeasurableSpace Ω := T.nat.m₂
  condExp T.nat.m₁ T.nat.prob (boolToReal ∘ T.outcome)

theorem intermediatePrognosis_def :
    T.intermediatePrognosis =
      (let _ : MeasurableSpace Ω := T.nat.m₂
       condExp T.nat.m₁ T.nat.prob (boolToReal ∘ T.outcome)) := by rfl

/-- $R_{i|x}$'s ambient version $E(Y_i \mid \mathcal{F}_{i,1})$ is $\mathcal{F}_{i,1}$-measurable
(Section 2.3, line 221). -/
theorem measurable_intermediatePrognosis_m₁ :
    @Measurable Ω ℝ T.nat.m₁ inferInstance T.intermediatePrognosis :=
  stronglyMeasurable_condExp.measurable

/-- Tower property (Section 2.3, line 221): the conditional expectation of
$E(Y_i \mid \mathcal{F}_{i,1})$ given $X_i = x$ equals $r_{i|x} = E(Y_i \mid X_i = x)$. -/
theorem setAverage_intermediatePrognosis_eq_natCondPrognosis (x : Bool) :
    (let _ : MeasurableSpace Ω := T.nat.m₂
     ⨍ ω in T.treatEvent x, T.intermediatePrognosis ω ∂T.nat.prob) =
      T.natCondPrognosis x := by
  let _ : MeasurableSpace Ω := T.nat.m₂
  have _ : IsProbabilityMeasure T.nat.prob := T.nat.isProb
  have _ : SigmaFinite (T.nat.prob.trim T.nat.hm₁₂) :=
    (isFiniteMeasure_trim T.nat.hm₁₂).toSigmaFinite
  have hint : Integrable (boolToReal ∘ T.outcome) T.nat.prob :=
    real_outcome_integrable T.nat.m₂ T.nat.prob T.measurable_outcome
  rw [natCondPrognosis_def, setAverage_eq, setAverage_eq, intermediatePrognosis_def,
    setIntegral_condExp T.nat.hm₁₂ hint (T.measurableSet_treatEvent_m₁ x)]
  rfl

/-- Stochastic consistency for arm $x \in \{0, 1\}$ (`0consdef`, eq. (5), line 232):
$(Y_i \mid X_i = x) =^d Y_{i,x}$, formalized via `ProbabilityTheory.IdentDistrib`. -/
def IsArmConsistent (x : Bool) : Prop :=
  match x with
  | false =>
      let _ : MeasurableSpace Ω := T.nat.m₂
      let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
      IdentDistrib T.outcome T.potFalse (T.natCondMeasure false) T.intvFalse.prob
  | true =>
      let _ : MeasurableSpace Ω := T.nat.m₂
      let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
      IdentDistrib T.outcome T.potTrue (T.natCondMeasure true) T.intvTrue.prob

/-- Individual stochastic consistency (`0consdef`, eq. (5), line 232):
$\forall x \in \{0, 1\},\, (Y_i \mid X_i = x) =^d Y_{i,x}$. -/
def IsConsistent : Prop :=
  ∀ x : Bool, T.IsArmConsistent x

@[simp]
theorem isConsistent_iff : T.IsConsistent ↔ ∀ x : Bool, T.IsArmConsistent x := Iff.rfl

private theorem identDistrib_bool_iff_probReal_true {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → Bool} {g : β → Bool} (hf : Measurable f)
    (hg : Measurable g) :
    IdentDistrib f g μ ν ↔ μ.real {a | f a = true} = ν.real {b | g b = true} := by
  refine ⟨fun h ↦ ?_, fun hreal ↦ ⟨hf.aemeasurable, hg.aemeasurable, ?_⟩⟩
  · simp only [measureReal_def]
    exact congrArg ENNReal.toReal (h.measure_mem_eq (measurableSet_singleton true))
  · have htrue : μ (f ⁻¹' {true}) = ν (g ⁻¹' {true}) := by
      have hlt₁ : μ (f ⁻¹' {true}) ≠ ⊤ := measure_ne_top μ _
      have hlt₂ : ν (g ⁻¹' {true}) ≠ ⊤ := measure_ne_top ν _
      exact (ENNReal.toReal_eq_toReal_iff' hlt₁ hlt₂).mp hreal
    have hfalse : μ (f ⁻¹' {false}) = ν (g ⁻¹' {false}) := by
      have hc₁ : (f ⁻¹' {true})ᶜ = f ⁻¹' {false} := by ext a; cases h : f a <;> simp [h]
      have hc₂ : (g ⁻¹' {true})ᶜ = g ⁻¹' {false} := by ext b; cases h : g b <;> simp [h]
      rw [← hc₁, ← hc₂, prob_compl_eq_one_sub (hf (measurableSet_singleton true)),
        prob_compl_eq_one_sub (hg (measurableSet_singleton true)), htrue]
    ext s hs
    rw [Measure.map_apply hf hs, Measure.map_apply hg hs]
    by_cases ht : true ∈ s <;> by_cases hf' : false ∈ s
    · have hs_univ : s = Set.univ := by ext b; cases b <;> simp [ht, hf']
      rw [hs_univ, Set.preimage_univ, Set.preimage_univ, measure_univ, measure_univ]
    · have hs_t : s = {true} := by ext b; cases b <;> simp [ht, hf']
      rw [hs_t, htrue]
    · have hs_f : s = {false} := by ext b; cases b <;> simp [ht, hf']
      rw [hs_f, hfalse]
    · have hs_empty : s = ∅ := by ext b; cases b <;> simp [ht, hf']
      rw [hs_empty, Set.preimage_empty, Set.preimage_empty, measure_empty, measure_empty]

/-- Equivalence of (`0consdef`) and (`0conspar`) for dichotomous outcomes on the control arm
(Section 2.5, lines 234–237): when $P_i(X_i = 0) > 0$ (i.e. $\pi_i < 1$),
$(Y_i \mid X_i = 0) =^d Y_{i,0}$ iff $r_{i|0} = r_i(0)$. -/
theorem isArmConsistent_false_iff (hlt : T.propensity < 1) :
    T.IsArmConsistent false ↔ T.natCondPrognosis false = T.intvPrognosis false := by
  let _ : MeasurableSpace Ω := T.nat.m₂
  let _ : MeasurableSpace Ω₀ := T.intvFalse.m₂
  have _ : IsProbabilityMeasure T.nat.prob := T.nat.isProb
  have _ : IsProbabilityMeasure T.intvFalse.prob := T.intvFalse.isProb
  have hcondProb : IsProbabilityMeasure (T.natCondMeasure false) :=
    cond_isProbabilityMeasure (T.treatEvent_false_ne_zero hlt)
  rw [IsArmConsistent, natCondPrognosis_eq_cond_probReal, intvPrognosis_false_eq_probReal]
  exact identDistrib_bool_iff_probReal_true T.measurable_outcome T.measurable_potFalse

/-- Equivalence of (`0consdef`) and (`0conspar`) for dichotomous outcomes on the active arm
(Section 2.5, lines 234–237): when $P_i(X_i = 1) > 0$ (i.e. $0 < \pi_i$),
$(Y_i \mid X_i = 1) =^d Y_{i,1}$ iff $r_{i|1} = r_i(1)$. -/
theorem isArmConsistent_true_iff (hpos : 0 < T.propensity) :
    T.IsArmConsistent true ↔ T.natCondPrognosis true = T.intvPrognosis true := by
  let _ : MeasurableSpace Ω := T.nat.m₂
  let _ : MeasurableSpace Ω₁ := T.intvTrue.m₂
  have _ : IsProbabilityMeasure T.nat.prob := T.nat.isProb
  have _ : IsProbabilityMeasure T.intvTrue.prob := T.intvTrue.isProb
  have hcondProb : IsProbabilityMeasure (T.natCondMeasure true) :=
    cond_isProbabilityMeasure (T.treatEvent_true_ne_zero hpos)
  rw [IsArmConsistent, natCondPrognosis_eq_cond_probReal, intvPrognosis_true_eq_probReal]
  exact identDistrib_bool_iff_probReal_true T.measurable_outcome T.measurable_potTrue

/-- **Dichotomous Consistency Equivalence** (`0consdef` $\iff$ `0conspar`, lines 234–237):
under probabilistic treatment assignment $0 < \pi_i < 1$, $(Y_i \mid X_i = x) =^d Y_{i,x}$ holds
for all $x \in \{0, 1\}$ if and only if $r_{i|x} = r_i(x)$ holds for all $x \in \{0, 1\}$. -/
theorem isConsistent_iff_prognosis_eq (hpos : 0 < T.propensity) (hlt : T.propensity < 1) :
    T.IsConsistent ↔ ∀ x : Bool, T.natCondPrognosis x = T.intvPrognosis x := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · cases x
    · exact (T.isArmConsistent_false_iff hlt).mp (h false)
    · exact (T.isArmConsistent_true_iff hpos).mp (h true)
  · cases x
    · exact (T.isArmConsistent_false_iff hlt).mpr (h false)
    · exact (T.isArmConsistent_true_iff hpos).mpr (h true)

/-- Ambient-space individual version unconfounding (`Short.tex:254`, Eq. (8)): independence of the
$\mathcal{F}_{i,1}$-conditional prognosis random variable $E(Y_i \mid \mathcal{F}_{i,1})$ and $X_i$
on $(\Omega_i, \mathcal{F}_{i,2}, P_i)$. Because `Short.tex:254` writes $(R_{i|0}, R_{i|1}) \perp
X_i$ using conditional laws on disjoint events $\{X_i = 0\}$ and $\{X_i = 1\}$, this ambient-space
formalization replaces $(R_{i|0}, R_{i|1})$ with $E(Y_i \mid \mathcal{F}_{i,1})$ and forces
$r_{i|1} = r_{i|0}$; see `IntermediateIso.IsInterventionalVersionUnconfounded` for the
non-collapsing interventional formulation under Eq. (1). -/
def IsVersionUnconfounded : Prop :=
  let _ : MeasurableSpace Ω := T.nat.m₂
  IndepFun T.intermediatePrognosis T.treat T.nat.prob

theorem isVersionUnconfounded_def :
    T.IsVersionUnconfounded =
      (let _ : MeasurableSpace Ω := T.nat.m₂
       IndepFun T.intermediatePrognosis T.treat T.nat.prob) := by rfl

/-- Under ambient-space individual version unconfounding (`IsVersionUnconfounded`) and
probabilistic assignment $0 < \pi_i < 1$, both natural conditional prognosis probabilities equal
the unconditional natural prognosis $E(Y_i)$, hence $r_{i|1} = r_{i|0}$. -/
theorem natCondPrognosis_true_eq_false_of_isVersionUnconfounded
    (hunc : T.IsVersionUnconfounded) (hpos : 0 < T.propensity) (hlt : T.propensity < 1) :
    T.natCondPrognosis true = T.natCondPrognosis false := by
  let _ : MeasurableSpace Ω := T.nat.m₂
  have _ : IsProbabilityMeasure T.nat.prob := T.nat.isProb
  have hX : Measurable T.treat := T.measurable_treat
  have hR_int : Integrable T.intermediatePrognosis T.nat.prob := integrable_condExp
  have hind : IndepFun T.treat T.intermediatePrognosis T.nat.prob := hunc.symm
  have arm_eq (b : Bool) (hb : T.nat.prob (T.treatEvent b) ≠ 0) :
      ⨍ ω in T.treatEvent b, T.intermediatePrognosis ω ∂T.nat.prob =
        ∫ ω, T.intermediatePrognosis ω ∂T.nat.prob := by
    have hS : MeasurableSet[MeasurableSpace.comap T.treat inferInstance] (T.treatEvent b) :=
      ⟨{b}, measurableSet_singleton b, rfl⟩
    have hreal : T.nat.prob.real (T.treatEvent b) ≠ 0 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_pos hb (measure_ne_top T.nat.prob _)).ne'
    rw [setAverage_eq]
    have h := Indep.setIntegral_eq_smul (f := id) hX.comap_le hind hR_int.aemeasurable hS
      hR_int.aestronglyMeasurable.aestronglyMeasurable_id_map
    dsimp only [id_eq] at h
    rw [h, inv_smul_smul₀ hreal]
  rw [← T.setAverage_intermediatePrognosis_eq_natCondPrognosis true,
    ← T.setAverage_intermediatePrognosis_eq_natCondPrognosis false,
    arm_eq true (T.treatEvent_true_ne_zero hpos),
    arm_eq false (T.treatEvent_false_ne_zero hlt)]

end IndividualTrial

/-- A finite population $I = \mathrm{Fin}\,N$ (`NeZero N`) of individuals, each equipped with an
`IndividualTrial` and observed dichotomous trial data $(x_i, y_i)_{i \in I}$ (Sections 2.1, 2.4,
2.5, 2.6). -/
structure PopulationStudy (N : ℕ) [NeZero N] (Ω Ω₀ Ω₁ : Fin N → Type*) where
  /-- Individual probability-space bundle for each unit $i \in I$. -/
  unit : ∀ i : Fin N, IndividualTrial (Ω i) (Ω₀ i) (Ω₁ i)
  /-- Observed dichotomous treatment value $x_i \in \{0, 1\}$ for unit $i$. -/
  obsTreat : Fin N → Bool
  /-- Observed dichotomous outcome value $y_i \in \{0, 1\}$ for unit $i$. -/
  obsOutcome : Fin N → Bool

namespace PopulationStudy

variable {N : ℕ} [NeZero N] {Ω Ω₀ Ω₁ : Fin N → Type*} (P : PopulationStudy N Ω Ω₀ Ω₁)

/-- Uniform population probability measure $\mathrm{Pr}$ on $(I, 2^I)$ measuring the proportion of
individuals with a given attribute (Section 2.1, line 200). -/
noncomputable def popMeasure (N : ℕ) : Measure (Fin N) :=
  (N : ℝ≥0∞)⁻¹ • Measure.count

theorem popMeasure_def (N : ℕ) : popMeasure N = (N : ℝ≥0∞)⁻¹ • Measure.count := by rfl

instance instIsProbabilityMeasurePopMeasure : IsProbabilityMeasure (popMeasure N) := by
  constructor
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have huniv : (Set.univ : Set (Fin N)).encard = N := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [popMeasure, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hN0 hNtop

omit [NeZero N] in
/-- Real proportion $\mathrm{Pr}(S) = |S| / N$ under `popMeasure N`. -/
theorem popMeasure_real_apply (S : Set (Fin N)) :
    let _ := Classical.propDecidable
    (popMeasure N).real S = ((Finset.univ.filter (· ∈ S)).card : ℝ) / N := by
  classical
  have hS : S = ↑(Finset.univ.filter (· ∈ S)) := by ext i; simp
  have hc : S.encard = (Finset.univ.filter (· ∈ S)).card := by
    conv_lhs => rw [hS]
    exact Set.encard_coe_eq_coe_finsetCard _
  rw [measureReal_def, popMeasure, smul_apply, Measure.count_apply MeasurableSet.of_discrete,
    hc, ENat.toENNReal_coe, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Integration against `popMeasure N` equals the arithmetic mean $\frac{1}{N}\sum_{i=1}^N f(i)$. -/
theorem integral_popMeasure (f : Fin N → ℝ) :
    ∫ i, f i ∂(popMeasure N) = (∑ i : Fin N, f i) / N := by
  rw [integral_fintype Integrable.of_finite]
  have hsing (i : Fin N) : (popMeasure N).real {i} = (N : ℝ)⁻¹ := by
    rw [measureReal_def, popMeasure, smul_apply, Measure.count_singleton, smul_eq_mul,
      mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [hsing, smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div]

/-- Population-level joint 6-tuple random variable
$(\dot\pi, \dot x, \dot r_0, \dot r_1, \dot r(0), \dot r(1))$ on $I$ (Section 2.5, line 246). -/
noncomputable def popSixTuple (i : Fin N) : ℝ × Bool × ℝ × ℝ × ℝ × ℝ :=
  ((P.unit i).propensity, P.obsTreat i, (P.unit i).natCondPrognosis false,
    (P.unit i).natCondPrognosis true, (P.unit i).intvPrognosis false,
    (P.unit i).intvPrognosis true)

/-- Population propensity random variable $\dot\pi(i) = \pi_i$. -/
noncomputable def dotPropensity (i : Fin N) : ℝ :=
  (P.unit i).propensity

/-- Population natural prognosis pair $(\dot r_0, \dot r_1)(i) = (r_{i|0}, r_{i|1})$. -/
noncomputable def dotNatPrognosis (i : Fin N) : ℝ × ℝ :=
  ((P.unit i).natCondPrognosis false, (P.unit i).natCondPrognosis true)

/-- Population interventional prognosis pair $(\dot r(0), \dot r(1))(i) = (r_i(0), r_i(1))$. -/
noncomputable def dotIntvPrognosis (i : Fin N) : ℝ × ℝ :=
  ((P.unit i).intvPrognosis false, (P.unit i).intvPrognosis true)

/-- Population consistency (`0consdef` across all $i \in I$, line 232). -/
@[expose] def IsConsistent : Prop :=
  ∀ i : Fin N, (P.unit i).IsConsistent

/-- Probabilistic treatment assignment $\forall i \in I,\, 0 < \pi_i < 1$ (line 264). -/
@[expose] def HasProbabilisticAssignment : Prop :=
  ∀ i : Fin N, 0 < (P.unit i).propensity ∧ (P.unit i).propensity < 1

/-- Background unconfounding $(\dot r_0, \dot r_1) \perp_I \dot\pi$ (`back1`, eq. (7), line 249). -/
def IsBackgroundUnconfounded : Prop :=
  IndepFun P.dotNatPrognosis P.dotPropensity (popMeasure N)

/-- Ambient-space population version unconfounding (`Short.tex:254`, Eq. (8)): every unit
satisfies `IndividualTrial.IsVersionUnconfounded` ($E(Y_i \mid \mathcal{F}_{i,1}) \perp X_i$),
which forces $\psi = 0$ under `HasProbabilisticAssignment`. -/
@[expose] def IsVersionUnconfounded : Prop :=
  ∀ i : Fin N, (P.unit i).IsVersionUnconfounded

/-- Observed-treatment natural prognosis unconfounding $(\dot r_0, \dot r_1) \perp_I \dot x$
(`back2`, eq. (9), line 258). -/
def IsObservedUnconfounded : Prop :=
  IndepFun P.dotNatPrognosis P.obsTreat (popMeasure N)

/-- Interventional prognosis unconfounding $(\dot r(0), \dot r(1)) \perp_I \dot x$ (`0back3`,
eq. (10), line 260). -/
def IsInterventionalUnconfounded : Prop :=
  IndepFun P.dotIntvPrognosis P.obsTreat (popMeasure N)

/-- Equivalence of (`back2`) and (`0back3`) under consistency (`0consdef`) and probabilistic
assignment (Section 2.5, lines 259–260). -/
theorem isObservedUnconfounded_iff_isInterventionalUnconfounded
    (hcons : P.IsConsistent) (hprob : P.HasProbabilisticAssignment) :
    P.IsObservedUnconfounded ↔ P.IsInterventionalUnconfounded := by
  have heq : P.dotNatPrognosis = P.dotIntvPrognosis := by
    ext i
    · exact ((P.unit i).isConsistent_iff_prognosis_eq (hprob i).1 (hprob i).2).mp (hcons i) false
    · exact ((P.unit i).isConsistent_iff_prognosis_eq (hprob i).1 (hprob i).2).mp (hcons i) true
  rw [IsObservedUnconfounded, IsInterventionalUnconfounded, heq]

/-- Observed empirical cell proportion $\mathrm{Pr}(x = b_x, y = b_y)$ over $I$
(Section 3.1, lines 325–330). -/
noncomputable def obsJointProb (bx by_ : Bool) : ℝ :=
  (popMeasure N).real {i : Fin N | P.obsTreat i = bx ∧ P.obsOutcome i = by_}

theorem obsJointProb_def (bx by_ : Bool) :
    P.obsJointProb bx by_ =
      (popMeasure N).real {i : Fin N | P.obsTreat i = bx ∧ P.obsOutcome i = by_} := by rfl

/-- Observed empirical treatment prevalence $\mathrm{Pr}(x = 1)$ over $I$. -/
noncomputable def obsTreatProb : ℝ :=
  (popMeasure N).real {i : Fin N | P.obsTreat i = true}

/-- Observed empirical outcome prevalence $\mathrm{Pr}(y = 1)$ over $I$. -/
noncomputable def obsOutcomeProb : ℝ :=
  (popMeasure N).real {i : Fin N | P.obsOutcome i = true}

/-- Partition of unity for the four empirical contingency-table proportions on $I$. -/
theorem obsJointProb_sum_eq_one :
    P.obsJointProb false true + P.obsJointProb true true +
      P.obsJointProb false false + P.obsJointProb true false = 1 := by
  have hp (bx by_ : Bool) :
      P.obsJointProb bx by_ =
        ∫ i, Set.indicator {i : Fin N | P.obsTreat i = bx ∧ P.obsOutcome i = by_}
          (1 : Fin N → ℝ) i ∂(popMeasure N) := by
    rw [obsJointProb]
    exact (integral_indicator_one (s := {i : Fin N | P.obsTreat i = bx ∧ P.obsOutcome i = by_})
      MeasurableSet.of_discrete).symm
  rw [hp, hp, hp, hp, integral_popMeasure, integral_popMeasure, integral_popMeasure,
    integral_popMeasure]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpt (i : Fin N) :
      Set.indicator {j : Fin N | P.obsTreat j = false ∧ P.obsOutcome j = true}
          (1 : Fin N → ℝ) i +
        Set.indicator {j : Fin N | P.obsTreat j = true ∧ P.obsOutcome j = true}
          (1 : Fin N → ℝ) i +
        Set.indicator {j : Fin N | P.obsTreat j = false ∧ P.obsOutcome j = false}
          (1 : Fin N → ℝ) i +
        Set.indicator {j : Fin N | P.obsTreat j = true ∧ P.obsOutcome j = false}
          (1 : Fin N → ℝ) i = 1 := by
    cases hx : P.obsTreat i <;> cases hy : P.obsOutcome i <;> simp [hx, hy]
  calc
    (∑ x, Set.indicator {i | P.obsTreat i = false ∧ P.obsOutcome i = true} (1 : Fin N → ℝ) x) / N +
        (∑ x, Set.indicator {i | P.obsTreat i = true ∧ P.obsOutcome i = true}
          (1 : Fin N → ℝ) x) / N +
        (∑ x, Set.indicator {i | P.obsTreat i = false ∧ P.obsOutcome i = false}
          (1 : Fin N → ℝ) x) / N +
        (∑ x, Set.indicator {i | P.obsTreat i = true ∧ P.obsOutcome i = false}
          (1 : Fin N → ℝ) x) / N
      = (∑ i : Fin N, (1 : ℝ)) / N := by
          rw [← add_div, ← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = 1 := by simp [hN0]

/-- Marginal identity
$\mathrm{Pr}(x = 1) = \mathrm{Pr}(x = 1, y = 1) + \mathrm{Pr}(x = 1, y = 0)$. -/
theorem obsTreatProb_eq_add :
    P.obsTreatProb = P.obsJointProb true true + P.obsJointProb true false := by
  have hunion : {i : Fin N | P.obsTreat i = true} =
      {i : Fin N | P.obsTreat i = true ∧ P.obsOutcome i = true} ∪
        {i : Fin N | P.obsTreat i = true ∧ P.obsOutcome i = false} := by
    ext i; cases hy : P.obsOutcome i <;> simp [hy]
  have hdisj : Disjoint {i : Fin N | P.obsTreat i = true ∧ P.obsOutcome i = true}
      {i : Fin N | P.obsTreat i = true ∧ P.obsOutcome i = false} := by
    rw [Set.disjoint_left]; rintro i ⟨_, h1⟩ ⟨_, h2⟩; rw [h1] at h2; exact Bool.noConfusion h2
  rw [obsTreatProb, obsJointProb, obsJointProb, hunion]
  exact measureReal_union hdisj MeasurableSet.of_discrete

/-- Marginal identity
$\mathrm{Pr}(y = 1) = \mathrm{Pr}(x = 0, y = 1) + \mathrm{Pr}(x = 1, y = 1)$. -/
theorem obsOutcomeProb_eq_add :
    P.obsOutcomeProb = P.obsJointProb false true + P.obsJointProb true true := by
  have hunion : {i : Fin N | P.obsOutcome i = true} =
      {i : Fin N | P.obsTreat i = false ∧ P.obsOutcome i = true} ∪
        {i : Fin N | P.obsTreat i = true ∧ P.obsOutcome i = true} := by
    ext i; cases hx : P.obsTreat i <;> simp [hx]
  have hdisj : Disjoint {i : Fin N | P.obsTreat i = false ∧ P.obsOutcome i = true}
      {i : Fin N | P.obsTreat i = true ∧ P.obsOutcome i = true} := by
    rw [Set.disjoint_left]; rintro i ⟨h1, _⟩ ⟨h2, _⟩; rw [h1] at h2; exact Bool.noConfusion h2
  rw [obsOutcomeProb, obsJointProb, obsJointProb, hunion]
  exact measureReal_union hdisj MeasurableSet.of_discrete

/-- Population causal estimand $\tau := \sum_{i=1}^N (r_i(1) - r_i(0)) / N$
(`taucausal`, eq. (11), line 283). -/
noncomputable def causalEstimand : ℝ :=
  (∑ i : Fin N, ((P.unit i).intvPrognosis true - (P.unit i).intvPrognosis false)) / N

theorem causalEstimand_def :
    P.causalEstimand =
      (∑ i : Fin N, ((P.unit i).intvPrognosis true - (P.unit i).intvPrognosis false)) / N := by
  rfl

/-- Integral representation of $\tau$ against `popMeasure N`. -/
theorem causalEstimand_eq_integral :
    P.causalEstimand =
      ∫ i, ((P.unit i).intvPrognosis true - (P.unit i).intvPrognosis false) ∂(popMeasure N) :=
  (integral_popMeasure _).symm

/-- Population non-causal estimand $\psi := \sum_{i=1}^N (r_{i|1} - r_{i|0}) / N$
(`psinoncausal`, eq. (12), line 288). -/
noncomputable def nonCausalEstimand : ℝ :=
  (∑ i : Fin N, ((P.unit i).natCondPrognosis true - (P.unit i).natCondPrognosis false)) / N

theorem nonCausalEstimand_def :
    P.nonCausalEstimand =
      (∑ i : Fin N, ((P.unit i).natCondPrognosis true - (P.unit i).natCondPrognosis false)) /
        N := by
  rfl

/-- Integral representation of $\psi$ against `popMeasure N`. -/
theorem nonCausalEstimand_eq_integral :
    P.nonCausalEstimand =
      ∫ i, ((P.unit i).natCondPrognosis true - (P.unit i).natCondPrognosis false) ∂(popMeasure N) :=
  (integral_popMeasure _).symm

/-- Under stochastic consistency (`0consdef`) and probabilistic assignment, $\psi = \tau$. -/
theorem nonCausalEstimand_eq_causalEstimand_of_consistent
    (hcons : P.IsConsistent) (hprob : P.HasProbabilisticAssignment) :
    P.nonCausalEstimand = P.causalEstimand := by
  rw [nonCausalEstimand_def, causalEstimand_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := ((P.unit i).isConsistent_iff_prognosis_eq (hprob i).1 (hprob i).2).mp (hcons i)
  rw [hi true, hi false]

/-- Under ambient-space population version unconfounding (`PopulationStudy.IsVersionUnconfounded`)
and probabilistic assignment, $\psi = 0$ (illustrating why the ambient reading of `Short.tex:254`
collapses non-null effects). -/
theorem nonCausalEstimand_eq_zero_of_isVersionUnconfounded
    (hver : P.IsVersionUnconfounded) (hprob : P.HasProbabilisticAssignment) :
    P.nonCausalEstimand = 0 := by
  rw [nonCausalEstimand_def]
  have hsum : ∑ i : Fin N, ((P.unit i).natCondPrognosis true -
      (P.unit i).natCondPrognosis false) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [(P.unit i).natCondPrognosis_true_eq_false_of_isVersionUnconfounded (hver i)
      (hprob i).1 (hprob i).2, sub_self]
  rw [hsum, zero_div]

end PopulationStudy

end Papers.arxiv_2512_21379

end
