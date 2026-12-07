module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassin Bahid, Eduardo Corona, Nancy
   Rodriguez, "A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social
   Phenomena", arXiv:2512.10027 (v1), https://arxiv.org/abs/2512.10027. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10027.SocialPushforward

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Multi-Subsystem Social Dynamics Models, Mirror Symmetry, and Five-Subsystem Network

This module formalizes the two-subsystem and five-subsystem social-dynamics kinetic models on
$[0, 1]$ studied in Sections 5.1 and 5.3 and Appendix D of `arXiv:2512.10027v1` under standard
Lean axioms:

1. **One-dynamic-subsystem model**: Subsystem $0$ evolves on $[0, 1]$ through Dirac-delta
   interactions with subsystem $1$ (`oneDynamicTarget`, `oneDynamicEta`, `oneDynamicPhi`), while
   subsystem $1$ has no net transitions. We prove global $C^1([0, \infty))$ well-posedness,
   positivity, unit total mass, exact stationarity $f(t)_1 = f(0)_1$ in $L^1([0, 1])$,
   conservation of subsystem-$0$ mass, and exact $\gamma$-proportionality of the first-moment
   evolution rate across all four parametric transition families (`phiLeft`, `phiRight`,
   `phiAway`, `phiToward`).
2. **Two-dynamic-subsystem model and mirror reflection symmetry**: Both subsystems evolve on
   $[0, 1]$ via cross-subsystem interactions (`twoDynamicTarget`, `twoDynamicEta`,
   `twoDynamicPhi`). We establish global $C^1([0, \infty))$ well-posedness with individual
   subsystem mass conservation, construct the isometric involution `mirrorTwoSubState` swapping
   subsystems $0 \leftrightarrow 1$ while reflecting microstates $u \mapsto 1 - u$, prove exact
   equivariance of `diracKineticRHS` for the pair $(\phi_L(\gamma), \phi_R(\gamma))$, and deduce
   global preservation of mirror-symmetric states $f_2(t, u) = f_1(t, 1 - u)$ a.e. for all
   $t \ge 0$.
3. **Five-subsystem social network**: Five subsystems on $[0, 1]$ coupled across six directed
   transition channels (`fiveSubTarget`, `fiveSubEta`, `fiveSubPhi`). We prove unconditional
   global $C^1([0, \infty))$ well-posedness, exhibit the non-degenerate uniform initial state
   $f_i^0 \equiv 1/5$, solve the exact closed-form subsystem mass ODE trajectories (including the
   $(m_2(0) + m_3(0) m_1(0) t) e^{-m_3(0) t}$ surge-then-decay profile), and prove the exact
   large-time limits $m_1(t) \to 0$, $m_2(t) \to 0$, and
   $m_0(t) \to m_0(0) + m_1(0) + m_2(0)$ whenever $m_3(0) > 0$.

## Main declarations

- `Papers.«arxiv-2512.10027».existsUnique_oneDynamicSubsystem_Ici`,
  `Papers.«arxiv-2512.10027».oneDynamicSubsystem_snd_eq_initial`,
  `Papers.«arxiv-2512.10027».oneDynamicSubsystem_fst_mass_eq_initial`, and
  `Papers.«arxiv-2512.10027».hasDerivWithinAt_oneDynamicSubsystem_firstMoment`: well-posedness,
  stationary background density, mass conservation, and $\gamma$-linear moment velocity for the
  one-dynamic-subsystem model (with explicit specializations to `phiLeft`, `phiRight`, `phiAway`,
  and `phiToward`).
- `Papers.«arxiv-2512.10027».existsUnique_twoDynamicSubsystem_Ici`,
  `Papers.«arxiv-2512.10027».mirrorTwoSubState`,
  `Papers.«arxiv-2512.10027».mirrorTwoSubState_diracKineticRHS`,
  `Papers.«arxiv-2512.10027».twoDynamicSubsystem_mirror_symmetry`, and
  `Papers.«arxiv-2512.10027».mirrorLinearInitialState_spec`: global well-posedness, per-subsystem
  mass conservation, mirror equivariance, global mirror symmetry, and a non-constant
  mirror-symmetric initial-state witness for the two-dynamic-subsystem model.
- `Papers.«arxiv-2512.10027».existsUnique_fiveSubsystemNetwork_Ici`,
  `Papers.«arxiv-2512.10027».fiveSubUniformInitialState_spec`,
  `Papers.«arxiv-2512.10027».fiveSubsystemNetwork_mass_trajectories`, and
  `Papers.«arxiv-2512.10027».fiveSubsystemNetwork_mass_tendsto`: unconditional global
  well-posedness, non-degenerate initial data, exact closed-form mass trajectories, and asymptotic
  mass transfer for the five-subsystem network.

## Source correspondence

- `main.tex` (`arXiv:2512.10027v1`), Section 5.1 (Equations (8)–(9), Figure 4, lines 572–730),
  Section 5.3 (Figure 11, Table 3, lines 828–932), and Appendix D (lines 1120–1194).

## Domain and Convention Notes

- In Section 5.1 (Equation (9), line 677), the second equation prints
  $\delta_{\phi_{21}^2(x, y) - u} f_1(t, x) f_2(t, y)\,dx\,dy$ in place of
  $\delta_{\phi_{21}^2(x, y) - u} f_2(t, x) f_1(t, y)\,dx\,dy$ (specializing
  Equation (1) at $(h, k, i) = (2, 1, 2)$, formalized in `twoDynamicPhi` and required
  for positivity and the mirror symmetry $f_2(t, u) = f_1(t, 1 - u)$ of lines 682–683).
- In Table 3 (line 902), row 2 writes
  $\phi_{34}^1(x, y) = x + 0.5(1 - x)(1 - y) - u$ (including the Dirac-delta offset $-u$ inside the
  formula for $\phi_{34}^1$); the transition map itself is
  $\phi_{34}^1(x, y) = x + 0.5(1 - x)(1 - y) = \phi_R(1/2)(x, y)$.
- In Table 3 (line 908), the prose description of $\phi_{41}^4$ says
  "$S_4$ moves microstates away from $0.5$", whereas the displayed formula is the attractive
  threshold rule $\phi_T(3/10, 1/2)$ moving microstates toward $0.5$.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2512_10027

/-! ### Shared unit-interval subsystem domains and self-targeted mass conservation -/

/-- Unit-interval microstate domains $D_i = [0, 1]$ for two-subsystem kinetic models. -/
abbrev twoSubDomain : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Unit-interval microstate domains $D_i = [0, 1]$ for five-subsystem kinetic models. -/
abbrev fiveSubDomain : Fin 5 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1

private lemma quasiMeasurePreserving_fst_unitInterval :
    QuasiMeasurePreserving (Function.uncurry (fun x _ : ℝ ↦ x))
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) :=
  Measure.quasiMeasurePreserving_fst

private lemma subsystemMass_eq_initial_of_selfTarget {n : ℕ} {D : Fin n → Set ℝ}
    {φ η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D h)))
    {f : ℝ → KineticSpace n D}
    (hf : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt f (diracKineticRHS D (fun h _ ↦ h) φ η (f t)) (Set.Ici 0) t)
    (i : Fin n) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    subsystemMass (f t) i = subsystemMass (f 0) i := by
  have hd : ∀ s ∈ Set.Ici 0,
      HasDerivWithinAt (fun τ ↦ subsystemMass (f τ) i) 0 (Set.Ici 0) s := by
    intro s hs
    have hraw := hasDerivWithinAt_testPair_dirac hD hη_meas hη_nonneg hη_bdd hφ_qmp
      (hf s hs) i (ψ := fun _ ↦ 1) measurable_const 1 (fun _ ↦ by norm_num)
    simp only [one_mul, mul_one, subsystemMass_def] at hraw ⊢
    refine hraw.congr_deriv ?_
    have hgain : (∑ h : Fin n, ∑ k : Fin n, if h = i then
        ∫ x in D h, ∫ y in D k, η h k x y * (f s h : ℝ → ℝ) x * (f s k : ℝ → ℝ) y else 0) =
        ∑ h : Fin n, if h = i then
          ∑ k : Fin n, ∫ x in D h, ∫ y in D k, η h k x y * (f s h : ℝ → ℝ) x * (f s k : ℝ → ℝ) y
        else 0 :=
      Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> simp
    rw [hgain, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), sub_self]
  exact eq_initial_of_hasDerivWithinAt_zero_Ici hd ht

/-! ### Part 1: One-dynamic-subsystem model and $\gamma$-proportional moment rates -/

/-- Routing map $(h, k) \mapsto h$ for the two-subsystem model with one dynamic subsystem. -/
def oneDynamicTarget : Fin 2 → Fin 2 → Fin 2 := fun h _ ↦ h

/-- Unfolding lemma for `oneDynamicTarget`. -/
theorem oneDynamicTarget_def (h k : Fin 2) : oneDynamicTarget h k = h := by rfl

/-- Encounter rate kernel equal to $1$ on $(h, k) = (0, 1)$ and $0$ on all other pairs. -/
def oneDynamicEta : Fin 2 → Fin 2 → ℝ → ℝ → ℝ :=
  fun h k _ _ ↦ if h = 0 ∧ k = 1 then 1 else 0

/-- Unfolding lemma for `oneDynamicEta`. -/
theorem oneDynamicEta_def (h k : Fin 2) (x y : ℝ) :
    oneDynamicEta h k x y = if h = 0 ∧ k = 1 then 1 else 0 := by rfl

/-- Transition map family assigning $\phi_0$ to the active pair $(0, 1)$ and the trivial first
projection $(x, y) \mapsto x$ to inactive pairs. -/
def oneDynamicPhi (φ₀ : ℝ → ℝ → ℝ) : Fin 2 → Fin 2 → ℝ → ℝ → ℝ :=
  fun h k ↦ if h = 0 ∧ k = 1 then φ₀ else fun x _ ↦ x

/-- Unfolding lemma for `oneDynamicPhi`. -/
theorem oneDynamicPhi_def (φ₀ : ℝ → ℝ → ℝ) (h k : Fin 2) :
    oneDynamicPhi φ₀ h k = if h = 0 ∧ k = 1 then φ₀ else fun x _ ↦ x := by rfl

private lemma measurable_uncurry_oneDynamicEta (h k : Fin 2) :
    Measurable (Function.uncurry (oneDynamicEta h k)) := by
  have heq : Function.uncurry (oneDynamicEta h k) =
      fun _ : ℝ × ℝ ↦ if h = 0 ∧ k = 1 then (1 : ℝ) else 0 := rfl
  rw [heq]
  exact measurable_const

private lemma oneDynamicEta_nonneg (h k : Fin 2) (x y : ℝ) : 0 ≤ oneDynamicEta h k x y := by
  rw [oneDynamicEta_def]
  split_ifs <;> norm_num

private lemma oneDynamicEta_le_one (h k : Fin 2) (x y : ℝ) : oneDynamicEta h k x y ≤ 1 := by
  rw [oneDynamicEta_def]
  split_ifs <;> norm_num

private lemma quasiMeasurePreserving_oneDynamicPhi {φ₀ : ℝ → ℝ → ℝ}
    (hφ₀_qmp : QuasiMeasurePreserving (Function.uncurry φ₀)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    (h k : Fin 2) :
    QuasiMeasurePreserving (Function.uncurry (oneDynamicPhi φ₀ h k))
      ((Measure.restrict volume (twoSubDomain h)).prod
        (Measure.restrict volume (twoSubDomain k)))
      (Measure.restrict volume (twoSubDomain (oneDynamicTarget h k))) := by
  rw [oneDynamicPhi_def]
  split_ifs with h01
  · exact hφ₀_qmp
  · exact quasiMeasurePreserving_fst_unitInterval

/-- Global $C^1([0, \infty); \mathrm{KineticSpace}\ 2\ \mathrm{twoSubDomain})$ existence,
uniqueness, positivity preservation, and unit total mass conservation for the one-dynamic-subsystem
kinetic model with any nonsingular transition map $\phi_0$ on $[0, 1]^2 \to [0, 1]$. -/
theorem existsUnique_oneDynamicSubsystem_Ici {φ₀ : ℝ → ℝ → ℝ}
    (hφ₀_qmp : QuasiMeasurePreserving (Function.uncurry φ₀)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    {f₀ : KineticSpace 2 twoSubDomain} (hf₀_nonneg : IsNonnegState f₀)
    (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 2 twoSubDomain,
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f
          (diracKineticRHS twoSubDomain oneDynamicTarget (oneDynamicPhi φ₀) oneDynamicEta (f t))
          (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace 2 twoSubDomain,
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g
            (diracKineticRHS twoSubDomain oneDynamicTarget (oneDynamicPhi φ₀) oneDynamicEta (g t))
            (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) :=
  existsUnique_dirac_kinetic_solution_Ici (Cη := 1)
    (fun _ ↦ measurableSet_Icc) measurable_uncurry_oneDynamicEta
    (fun h k x _ y _ ↦ oneDynamicEta_nonneg h k x y) zero_lt_one
    (fun h k x _ y _ ↦ oneDynamicEta_le_one h k x y)
    (quasiMeasurePreserving_oneDynamicPhi hφ₀_qmp) hf₀_nonneg hf₀_mass

/-- Unconditional global $C^1([0, \infty))$ well-posedness for the one-dynamic-subsystem model
driven by `phiLeft γ` ($\gamma \in [0, 1]$). -/
theorem existsUnique_oneDynamicSubsystem_phiLeft_Ici {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f₀ : KineticSpace 2 twoSubDomain} (hf₀_nonneg : IsNonnegState f₀)
    (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 2 twoSubDomain,
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (diracKineticRHS twoSubDomain oneDynamicTarget
          (oneDynamicPhi (phiLeft γ)) oneDynamicEta (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace 2 twoSubDomain,
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g (diracKineticRHS twoSubDomain oneDynamicTarget
            (oneDynamicPhi (phiLeft γ)) oneDynamicEta (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) :=
  existsUnique_oneDynamicSubsystem_Ici (quasiMeasurePreserving_phiLeft hγ0 hγ1) hf₀_nonneg hf₀_mass

/-- Unconditional global $C^1([0, \infty))$ well-posedness for the one-dynamic-subsystem model
driven by `phiRight γ` ($\gamma \in [0, 1]$). -/
theorem existsUnique_oneDynamicSubsystem_phiRight_Ici {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f₀ : KineticSpace 2 twoSubDomain} (hf₀_nonneg : IsNonnegState f₀)
    (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 2 twoSubDomain,
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (diracKineticRHS twoSubDomain oneDynamicTarget
          (oneDynamicPhi (phiRight γ)) oneDynamicEta (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace 2 twoSubDomain,
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g (diracKineticRHS twoSubDomain oneDynamicTarget
            (oneDynamicPhi (phiRight γ)) oneDynamicEta (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) :=
  existsUnique_oneDynamicSubsystem_Ici (quasiMeasurePreserving_phiRight hγ0 hγ1) hf₀_nonneg hf₀_mass

/-- Unconditional global $C^1([0, \infty))$ well-posedness for the one-dynamic-subsystem model
driven by `phiAway γ a` ($\gamma \in [0, 1]$, $a \in \mathbb{R}$). -/
theorem existsUnique_oneDynamicSubsystem_phiAway_Ici {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (a : ℝ)
    {f₀ : KineticSpace 2 twoSubDomain} (hf₀_nonneg : IsNonnegState f₀)
    (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 2 twoSubDomain,
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (diracKineticRHS twoSubDomain oneDynamicTarget
          (oneDynamicPhi (phiAway γ a)) oneDynamicEta (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace 2 twoSubDomain,
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g (diracKineticRHS twoSubDomain oneDynamicTarget
            (oneDynamicPhi (phiAway γ a)) oneDynamicEta (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) :=
  existsUnique_oneDynamicSubsystem_Ici (quasiMeasurePreserving_phiAway hγ0 hγ1 a)
    hf₀_nonneg hf₀_mass

/-- Unconditional global $C^1([0, \infty))$ well-posedness for the one-dynamic-subsystem model
driven by `phiToward γ a` ($\gamma \in [0, 1]$, $a \in [0, 1]$). -/
theorem existsUnique_oneDynamicSubsystem_phiToward_Ici {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {f₀ : KineticSpace 2 twoSubDomain} (hf₀_nonneg : IsNonnegState f₀)
    (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 2 twoSubDomain,
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (diracKineticRHS twoSubDomain oneDynamicTarget
          (oneDynamicPhi (phiToward γ a)) oneDynamicEta (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace 2 twoSubDomain,
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g (diracKineticRHS twoSubDomain oneDynamicTarget
            (oneDynamicPhi (phiToward γ a)) oneDynamicEta (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) :=
  existsUnique_oneDynamicSubsystem_Ici (quasiMeasurePreserving_phiToward hγ0 hγ1 ha)
    hf₀_nonneg hf₀_mass

/-- Along any differentiable trajectory of the one-dynamic-subsystem equation on $[0, \infty)$,
the second subsystem density remains identically equal in $L^1([0, 1])$ to its initial state
$f(0)_1$. -/
theorem oneDynamicSubsystem_snd_eq_initial {φ₀ : ℝ → ℝ → ℝ}
    (hφ₀_qmp : QuasiMeasurePreserving (Function.uncurry φ₀)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    {f : ℝ → KineticSpace 2 twoSubDomain}
    (hf : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt f
        (diracKineticRHS twoSubDomain oneDynamicTarget (oneDynamicPhi φ₀) oneDynamicEta (f t))
        (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    f t 1 = f 0 1 := by
  apply Lp.ext
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ (L1.integrable_coeFn (f t 1)).integrableOn)
    (fun _ _ _ ↦ (L1.integrable_coeFn (f 0 1)).integrableOn) fun s hs _ ↦ ?_
  let ψ : ℝ → ℝ := s.indicator fun _ ↦ (1 : ℝ)
  have hψ_meas : Measurable ψ := measurable_const.indicator hs
  have hψ1 : ∀ x, |ψ x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ s <;> simp [ψ, hx]
  have hd : ∀ τ ∈ Set.Ici 0,
      HasDerivWithinAt (fun r ↦ ∫ u in twoSubDomain 1, ψ u * (f r 1 : ℝ → ℝ) u) 0
        (Set.Ici 0) τ := by
    intro τ hτ
    have hraw := hasDerivWithinAt_testPair_dirac (fun _ ↦ measurableSet_Icc)
      measurable_uncurry_oneDynamicEta (fun h k x _ y _ ↦ oneDynamicEta_nonneg h k x y)
      (fun h k x _ y _ ↦ oneDynamicEta_le_one h k x y)
      (quasiMeasurePreserving_oneDynamicPhi hφ₀_qmp) (hf τ hτ) 1 hψ_meas 1 hψ1
    refine hraw.congr_deriv ?_
    simp [Fin.sum_univ_two, oneDynamicTarget_def, oneDynamicEta_def]
  have heq := eq_initial_of_hasDerivWithinAt_zero_Ici hd ht
  have hind : ∀ w : SubsystemL1 twoSubDomain 1,
      (∫ u in s, (w : ℝ → ℝ) u ∂Measure.restrict volume (twoSubDomain 1)) =
        ∫ u in twoSubDomain 1, ψ u * (w : ℝ → ℝ) u := by
    intro w
    rw [← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ s <;> simp [ψ, hu]
  rw [hind (f t 1), hind (f 0 1)]
  exact heq

/-- Along any differentiable trajectory of the one-dynamic-subsystem equation on $[0, \infty)$,
the mass of the evolving subsystem $0$ is conserved for all $t \ge 0$. -/
theorem oneDynamicSubsystem_fst_mass_eq_initial {φ₀ : ℝ → ℝ → ℝ}
    (hφ₀_qmp : QuasiMeasurePreserving (Function.uncurry φ₀)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    {f : ℝ → KineticSpace 2 twoSubDomain}
    (hf : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt f
        (diracKineticRHS twoSubDomain oneDynamicTarget (oneDynamicPhi φ₀) oneDynamicEta (f t))
        (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    subsystemMass (f t) 0 = subsystemMass (f 0) 0 :=
  subsystemMass_eq_initial_of_selfTarget (fun _ ↦ measurableSet_Icc)
    measurable_uncurry_oneDynamicEta (fun h k x _ y _ ↦ oneDynamicEta_nonneg h k x y)
    (fun h k x _ y _ ↦ oneDynamicEta_le_one h k x y)
    (quasiMeasurePreserving_oneDynamicPhi hφ₀_qmp) hf 0 ht

/-- Unit-rate displacement kernel $\Delta_L(x, y) = -x y$ for `phiLeft`. -/
def phiLeftShift (x y : ℝ) : ℝ := -(x * y)

/-- Unfolding lemma for `phiLeftShift`. -/
theorem phiLeftShift_def (x y : ℝ) : phiLeftShift x y = -(x * y) := by rfl

/-- Unit-rate displacement kernel $\Delta_R(x, y) = (1 - x)(1 - y)$ for `phiRight`. -/
def phiRightShift (x y : ℝ) : ℝ := (1 - x) * (1 - y)

/-- Unfolding lemma for `phiRightShift`. -/
theorem phiRightShift_def (x y : ℝ) : phiRightShift x y = (1 - x) * (1 - y) := by rfl

/-- Unit-rate displacement kernel $\Delta_A(a, x, y)$ for `phiAway`. -/
noncomputable def phiAwayShift (a x y : ℝ) : ℝ :=
  if x ≤ a then -(x * y) else (1 - x) * (1 - y)

/-- Unfolding lemma for `phiAwayShift`. -/
theorem phiAwayShift_def (a x y : ℝ) :
    phiAwayShift a x y = if x ≤ a then -(x * y) else (1 - x) * (1 - y) := by rfl

/-- Unit-rate displacement kernel $\Delta_T(a, x, y)$ for `phiToward`. -/
noncomputable def phiTowardShift (a x y : ℝ) : ℝ :=
  if a < x then -((x - a) * y) else (a - x) * (1 - y)

/-- Unfolding lemma for `phiTowardShift`. -/
theorem phiTowardShift_def (a x y : ℝ) :
    phiTowardShift a x y = if a < x then -((x - a) * y) else (a - x) * (1 - y) := by rfl

/-- Exact $\gamma$-factorization $\phi_L(\gamma, x, y) - x = \gamma\,\Delta_L(x, y)$. -/
theorem phiLeft_sub_self (γ x y : ℝ) : phiLeft γ x y - x = γ * phiLeftShift x y := by
  rw [phiLeft_def, phiLeftShift_def]; ring

/-- Exact $\gamma$-factorization $\phi_R(\gamma, x, y) - x = \gamma\,\Delta_R(x, y)$. -/
theorem phiRight_sub_self (γ x y : ℝ) : phiRight γ x y - x = γ * phiRightShift x y := by
  rw [phiRight_def, phiRightShift_def]; ring

/-- Exact $\gamma$-factorization $\phi_A(\gamma, a, x, y) - x = \gamma\,\Delta_A(a, x, y)$. -/
theorem phiAway_sub_self (γ a x y : ℝ) : phiAway γ a x y - x = γ * phiAwayShift a x y := by
  rw [phiAway_def, phiAwayShift_def]
  split_ifs <;> ring

/-- Exact $\gamma$-factorization $\phi_T(\gamma, a, x, y) - x = \gamma\,\Delta_T(a, x, y)$. -/
theorem phiToward_sub_self (γ a x y : ℝ) : phiToward γ a x y - x = γ * phiTowardShift a x y := by
  rw [phiToward_def, phiTowardShift_def]
  split_ifs <;> ring

/-- Exact $\gamma$-linearity of the first-moment evolution rate along any trajectory of the
one-dynamic-subsystem equation whenever $\phi_0(x, y) - x = \gamma\,\Delta(x, y)$ on $[0, 1]^2$:
$\frac{d}{dt} \int_0^1 u\,f_1(t, u)\,du =
\gamma \int_0^1 \int_0^1 \Delta(x, y) f_1(t, x) f_2(0, y)\,dy\,dx$. -/
theorem hasDerivWithinAt_oneDynamicSubsystem_firstMoment {φ₀ Δ : ℝ → ℝ → ℝ} {γ CΔ : ℝ}
    (hφ₀_qmp : QuasiMeasurePreserving (Function.uncurry φ₀)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    (hΔ_meas : Measurable (Function.uncurry Δ))
    (hΔ_bdd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |Δ x y| ≤ CΔ)
    (hshift : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, φ₀ x y - x = γ * Δ x y)
    {f : ℝ → KineticSpace 2 twoSubDomain}
    (hf : ∀ s ∈ Set.Ici 0,
      HasDerivWithinAt f
        (diracKineticRHS twoSubDomain oneDynamicTarget (oneDynamicPhi φ₀) oneDynamicEta (f s))
        (Set.Ici 0) s)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, u * (f τ 0 : ℝ → ℝ) u)
      (γ * ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        Δ x y * (f t 0 : ℝ → ℝ) x * (f 0 1 : ℝ → ℝ) y)
      (Set.Ici 0) t := by
  let μ : Measure ℝ := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
  let ψ : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  have hψ_cont : Continuous ψ := continuous_const.max (continuous_const.min continuous_id)
  have hψ_bdd : ∀ u : ℝ, |ψ u| ≤ 1 := fun u ↦ by
    have h0 : 0 ≤ ψ u := le_max_left 0 _
    have h1 : ψ u ≤ 1 := max_le zero_le_one (min_le_left 1 u)
    rw [abs_of_nonneg h0]
    exact h1
  have hψ_on : ∀ u ∈ Set.Icc (0 : ℝ) 1, ψ u = u := fun u hu ↦ by
    simp [ψ, min_eq_right hu.2, max_eq_right hu.1]
  have hraw := hasDerivWithinAt_testPair_dirac (fun _ ↦ measurableSet_Icc)
    measurable_uncurry_oneDynamicEta (fun h k x _ y _ ↦ oneDynamicEta_nonneg h k x y)
    (fun h k x _ y _ ↦ oneDynamicEta_le_one h k x y)
    (quasiMeasurePreserving_oneDynamicPhi hφ₀_qmp) (hf t ht) 0 hψ_cont.measurable 1 hψ_bdd
  have hfun_eq : (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, ψ u * (f τ 0 : ℝ → ℝ) u) =
      fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, u * (f τ 0 : ℝ → ℝ) u := by
    ext τ
    exact setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by rw [hψ_on u hu]
  rw [hfun_eq] at hraw
  refine hraw.congr_deriv ?_
  simp only [Fin.sum_univ_two, oneDynamicTarget_def, oneDynamicEta_def, Fin.isValue, and_self,
    ↓reduceIte, zero_ne_one, and_false, one_ne_zero, zero_mul, integral_zero, add_zero,
    zero_add, oneDynamicPhi_def, one_mul]
  rw [oneDynamicSubsystem_snd_eq_initial hφ₀_qmp hf ht]
  have hprod_int : ∀ χ : ℝ × ℝ → ℝ, AEMeasurable χ (μ.prod μ) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |χ (x, y)| ≤ max 1 CΔ) →
      Integrable (fun q : ℝ × ℝ ↦ χ q * (f t 0 : ℝ → ℝ) q.1 * (f 0 1 : ℝ → ℝ) q.2)
        (μ.prod μ) := by
    intro χ hχ hχ_bdd
    have hbase : Integrable (fun q : ℝ × ℝ ↦ (f t 0 : ℝ → ℝ) q.1 * (f 0 1 : ℝ → ℝ) q.2)
        (μ.prod μ) := (L1.integrable_coeFn (f t 0)).mul_prod (L1.integrable_coeFn (f 0 1))
    refine Integrable.mono' (hbase.norm.const_mul (max 1 CΔ))
      ((hχ.aestronglyMeasurable.mul
        (L1.integrable_coeFn (f t 0)).aestronglyMeasurable.comp_fst).mul
        (L1.integrable_coeFn (f 0 1)).aestronglyMeasurable.comp_snd) ?_
    have hq1 : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Icc)
    have hq2 : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.2 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hq1, hq2] with q h1 h2
    rw [mul_assoc (χ q), norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hχ_bdd q.1 h1 q.2 h2) (norm_nonneg _)
  have hint1 := hprod_int (fun q ↦ ψ (φ₀ q.1 q.2))
    (hψ_cont.measurable.comp_aemeasurable hφ₀_qmp.aemeasurable)
    (fun x _ y _ ↦ (hψ_bdd _).trans (le_max_left 1 CΔ))
  have hint2 := hprod_int (fun q ↦ ψ q.1) (hψ_cont.measurable.comp measurable_fst).aemeasurable
    (fun x _ _ _ ↦ (hψ_bdd x).trans (le_max_left 1 CΔ))
  have hintΔ := hprod_int (fun q ↦ Δ q.1 q.2) hΔ_meas.aemeasurable
    (fun x hx y hy ↦ (hΔ_bdd x hx y hy).trans (le_max_right 1 CΔ))
  rw [← integral_prod _ hint1, ← integral_prod _ hint2, ← integral_sub hint1 hint2,
    ← integral_prod _ hintΔ, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hq1 : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Icc)
  have hq2 : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.2 ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem measurableSet_Icc)
  have hqφ : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), φ₀ q.1 q.2 ∈ Set.Icc (0 : ℝ) 1 :=
    hφ₀_qmp.tendsto_ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hq1, hq2, hqφ] with q h1 h2 hφ
  have hsub : ψ (φ₀ q.1 q.2) - ψ q.1 = γ * Δ q.1 q.2 := by
    rw [hψ_on _ hφ, hψ_on _ h1, hshift q.1 h1 q.2 h2]
  calc
    ψ (φ₀ q.1 q.2) * (f t 0 : ℝ → ℝ) q.1 * (f 0 1 : ℝ → ℝ) q.2 -
        ψ q.1 * (f t 0 : ℝ → ℝ) q.1 * (f 0 1 : ℝ → ℝ) q.2
      = (ψ (φ₀ q.1 q.2) - ψ q.1) * (f t 0 : ℝ → ℝ) q.1 * (f 0 1 : ℝ → ℝ) q.2 := by ring
    _ = (γ * Δ q.1 q.2) * (f t 0 : ℝ → ℝ) q.1 * (f 0 1 : ℝ → ℝ) q.2 := by rw [hsub]
    _ = γ * (Δ q.1 q.2 * (f t 0 : ℝ → ℝ) q.1 * (f 0 1 : ℝ → ℝ) q.2) := by ring

/-- Exact $\gamma$-proportionality of the first-moment velocity for `phiLeft γ`
($\gamma \in [0, 1]$) in the one-dynamic-subsystem model. -/
theorem hasDerivWithinAt_oneDynamicSubsystem_firstMoment_phiLeft {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {f : ℝ → KineticSpace 2 twoSubDomain}
    (hf : ∀ s ∈ Set.Ici 0,
      HasDerivWithinAt f (diracKineticRHS twoSubDomain oneDynamicTarget
        (oneDynamicPhi (phiLeft γ)) oneDynamicEta (f s)) (Set.Ici 0) s)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, u * (f τ 0 : ℝ → ℝ) u)
      (γ * ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        phiLeftShift x y * (f t 0 : ℝ → ℝ) x * (f 0 1 : ℝ → ℝ) y)
      (Set.Ici 0) t :=
  hasDerivWithinAt_oneDynamicSubsystem_firstMoment (CΔ := 1)
    (quasiMeasurePreserving_phiLeft hγ0 hγ1)
    (measurable_fst.mul measurable_snd).neg
    (fun x hx y hy ↦ by
      rw [phiLeftShift_def, abs_neg, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
      exact (mul_le_of_le_one_right hx.1 hy.2).trans hx.2)
    (fun x _ y _ ↦ phiLeft_sub_self γ x y) hf ht

/-- Exact $\gamma$-proportionality of the first-moment velocity for `phiRight γ`
($\gamma \in [0, 1]$) in the one-dynamic-subsystem model. -/
theorem hasDerivWithinAt_oneDynamicSubsystem_firstMoment_phiRight {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {f : ℝ → KineticSpace 2 twoSubDomain}
    (hf : ∀ s ∈ Set.Ici 0,
      HasDerivWithinAt f (diracKineticRHS twoSubDomain oneDynamicTarget
        (oneDynamicPhi (phiRight γ)) oneDynamicEta (f s)) (Set.Ici 0) s)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, u * (f τ 0 : ℝ → ℝ) u)
      (γ * ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        phiRightShift x y * (f t 0 : ℝ → ℝ) x * (f 0 1 : ℝ → ℝ) y)
      (Set.Ici 0) t :=
  hasDerivWithinAt_oneDynamicSubsystem_firstMoment (CΔ := 1)
    (quasiMeasurePreserving_phiRight hγ0 hγ1)
    ((measurable_const.sub measurable_fst).mul (measurable_const.sub measurable_snd))
    (fun x hx y hy ↦ by
      rw [phiRightShift_def, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2),
        abs_of_nonneg (sub_nonneg.mpr hy.2)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hx.2) (by linarith [hy.1])).trans
        (by linarith [hx.1]))
    (fun x _ y _ ↦ phiRight_sub_self γ x y) hf ht

/-- Exact $\gamma$-proportionality of the first-moment velocity for `phiAway γ a`
($\gamma \in [0, 1]$, $a \in \mathbb{R}$) in the one-dynamic-subsystem model. -/
theorem hasDerivWithinAt_oneDynamicSubsystem_firstMoment_phiAway {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (a : ℝ) {f : ℝ → KineticSpace 2 twoSubDomain}
    (hf : ∀ s ∈ Set.Ici 0,
      HasDerivWithinAt f (diracKineticRHS twoSubDomain oneDynamicTarget
        (oneDynamicPhi (phiAway γ a)) oneDynamicEta (f s)) (Set.Ici 0) s)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, u * (f τ 0 : ℝ → ℝ) u)
      (γ * ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        phiAwayShift a x y * (f t 0 : ℝ → ℝ) x * (f 0 1 : ℝ → ℝ) y)
      (Set.Ici 0) t :=
  hasDerivWithinAt_oneDynamicSubsystem_firstMoment (CΔ := 1)
    (quasiMeasurePreserving_phiAway hγ0 hγ1 a)
    (Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (measurable_fst.mul measurable_snd).neg
      ((measurable_const.sub measurable_fst).mul (measurable_const.sub measurable_snd)))
    (fun x hx y hy ↦ by
      rw [phiAwayShift_def]
      split_ifs
      · rw [abs_neg, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
        exact (mul_le_of_le_one_right hx.1 hy.2).trans hx.2
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2), abs_of_nonneg (sub_nonneg.mpr hy.2)]
        exact (mul_le_of_le_one_right (sub_nonneg.mpr hx.2) (by linarith [hy.1])).trans
          (by linarith [hx.1]))
    (fun x _ y _ ↦ phiAway_sub_self γ a x y) hf ht

/-- Exact $\gamma$-proportionality of the first-moment velocity for `phiToward γ a`
($\gamma \in [0, 1]$, $a \in [0, 1]$) in the one-dynamic-subsystem model. -/
theorem hasDerivWithinAt_oneDynamicSubsystem_firstMoment_phiToward {γ a : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → KineticSpace 2 twoSubDomain}
    (hf : ∀ s ∈ Set.Ici 0,
      HasDerivWithinAt f (diracKineticRHS twoSubDomain oneDynamicTarget
        (oneDynamicPhi (phiToward γ a)) oneDynamicEta (f s)) (Set.Ici 0) s)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, u * (f τ 0 : ℝ → ℝ) u)
      (γ * ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        phiTowardShift a x y * (f t 0 : ℝ → ℝ) x * (f 0 1 : ℝ → ℝ) y)
      (Set.Ici 0) t :=
  hasDerivWithinAt_oneDynamicSubsystem_firstMoment (CΔ := 1)
    (quasiMeasurePreserving_phiToward hγ0 hγ1 ha)
    (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_fst.sub measurable_const).mul measurable_snd).neg
      ((measurable_const.sub measurable_fst).mul (measurable_const.sub measurable_snd)))
    (fun x hx y hy ↦ by
      rw [phiTowardShift_def]
      split_ifs with hax
      · rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hax.le), abs_of_nonneg hy.1]
        exact (mul_le_of_le_one_right (sub_nonneg.mpr hax.le) hy.2).trans
          (by linarith [hx.2, ha.1])
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hax)),
          abs_of_nonneg (sub_nonneg.mpr hy.2)]
        exact (mul_le_of_le_one_right (sub_nonneg.mpr (not_lt.mp hax))
          (by linarith [hy.1])).trans (by linarith [hx.1, ha.2]))
    (fun x _ y _ ↦ phiToward_sub_self γ a x y) hf ht

/-! ### Part 2: Two-dynamic-subsystem model and exact mirror reflection symmetry -/

/-- Routing map $(h, k) \mapsto h$ for the two-dynamic-subsystem model. -/
def twoDynamicTarget : Fin 2 → Fin 2 → Fin 2 := fun h _ ↦ h

/-- Unfolding lemma for `twoDynamicTarget`. -/
theorem twoDynamicTarget_def (h k : Fin 2) : twoDynamicTarget h k = h := by rfl

/-- Cross-subsystem encounter rate kernel equal to $1$ when $h \ne k$ and $0$ when $h = k$. -/
def twoDynamicEta : Fin 2 → Fin 2 → ℝ → ℝ → ℝ :=
  fun h k _ _ ↦ if h ≠ k then 1 else 0

/-- Unfolding lemma for `twoDynamicEta`. -/
theorem twoDynamicEta_def (h k : Fin 2) (x y : ℝ) :
    twoDynamicEta h k x y = if h ≠ k then 1 else 0 := by rfl

/-- Transition map family assigning $\phi_{12}$ to $(0, 1)$, $\phi_{21}$ to $(1, 0)$, and
$(x, y) \mapsto x$ to diagonal pairs. -/
def twoDynamicPhi (φ₁₂ φ₂₁ : ℝ → ℝ → ℝ) : Fin 2 → Fin 2 → ℝ → ℝ → ℝ :=
  fun h k ↦ if h = 0 ∧ k = 1 then φ₁₂ else if h = 1 ∧ k = 0 then φ₂₁ else fun x _ ↦ x

/-- Unfolding lemma for `twoDynamicPhi`. -/
theorem twoDynamicPhi_def (φ₁₂ φ₂₁ : ℝ → ℝ → ℝ) (h k : Fin 2) :
    twoDynamicPhi φ₁₂ φ₂₁ h k =
      if h = 0 ∧ k = 1 then φ₁₂ else if h = 1 ∧ k = 0 then φ₂₁ else fun x _ ↦ x := by rfl

private lemma measurable_uncurry_twoDynamicEta (h k : Fin 2) :
    Measurable (Function.uncurry (twoDynamicEta h k)) := by
  have heq : Function.uncurry (twoDynamicEta h k) =
      fun _ : ℝ × ℝ ↦ if h ≠ k then (1 : ℝ) else 0 := rfl
  rw [heq]
  exact measurable_const

private lemma twoDynamicEta_nonneg (h k : Fin 2) (x y : ℝ) : 0 ≤ twoDynamicEta h k x y := by
  rw [twoDynamicEta_def]
  split_ifs <;> norm_num

private lemma twoDynamicEta_le_one (h k : Fin 2) (x y : ℝ) : twoDynamicEta h k x y ≤ 1 := by
  rw [twoDynamicEta_def]
  split_ifs <;> norm_num

private lemma quasiMeasurePreserving_twoDynamicPhi {φ₁₂ φ₂₁ : ℝ → ℝ → ℝ}
    (hφ₁₂_qmp : QuasiMeasurePreserving (Function.uncurry φ₁₂)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    (hφ₂₁_qmp : QuasiMeasurePreserving (Function.uncurry φ₂₁)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    (h k : Fin 2) :
    QuasiMeasurePreserving (Function.uncurry (twoDynamicPhi φ₁₂ φ₂₁ h k))
      ((Measure.restrict volume (twoSubDomain h)).prod
        (Measure.restrict volume (twoSubDomain k)))
      (Measure.restrict volume (twoSubDomain (twoDynamicTarget h k))) := by
  rw [twoDynamicPhi_def]
  split_ifs
  · exact hφ₁₂_qmp
  · exact hφ₂₁_qmp
  · exact quasiMeasurePreserving_fst_unitInterval

/-- Global $C^1([0, \infty); \mathrm{KineticSpace}\ 2\ \mathrm{twoSubDomain})$ well-posedness,
positivity preservation, unit total mass conservation, and individual subsystem mass invariance
for the two-dynamic-subsystem model with nonsingular cross-transition maps $\phi_{12}$ and
$\phi_{21}$. -/
theorem existsUnique_twoDynamicSubsystem_Ici {φ₁₂ φ₂₁ : ℝ → ℝ → ℝ}
    (hφ₁₂_qmp : QuasiMeasurePreserving (Function.uncurry φ₁₂)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    (hφ₂₁_qmp : QuasiMeasurePreserving (Function.uncurry φ₂₁)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    {f₀ : KineticSpace 2 twoSubDomain} (hf₀_nonneg : IsNonnegState f₀)
    (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 2 twoSubDomain,
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f
          (diracKineticRHS twoSubDomain twoDynamicTarget (twoDynamicPhi φ₁₂ φ₂₁) twoDynamicEta
            (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      (∀ t ∈ Set.Ici 0,
        subsystemMass (f t) 0 = subsystemMass (f 0) 0 ∧
          subsystemMass (f t) 1 = subsystemMass (f 0) 1) ∧
      ∀ g : ℝ → KineticSpace 2 twoSubDomain,
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g
            (diracKineticRHS twoSubDomain twoDynamicTarget (twoDynamicPhi φ₁₂ φ₂₁) twoDynamicEta
              (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) := by
  obtain ⟨f, hC1, hf0, hderiv, hnn, hmass, huniq⟩ :=
    existsUnique_dirac_kinetic_solution_Ici (Cη := 1)
      (fun _ ↦ measurableSet_Icc) measurable_uncurry_twoDynamicEta
      (fun h k x _ y _ ↦ twoDynamicEta_nonneg h k x y) zero_lt_one
      (fun h k x _ y _ ↦ twoDynamicEta_le_one h k x y)
      (quasiMeasurePreserving_twoDynamicPhi hφ₁₂_qmp hφ₂₁_qmp) hf₀_nonneg hf₀_mass
  refine ⟨f, hC1, hf0, hderiv, hnn, hmass, fun t ht ↦ ⟨?_, ?_⟩, huniq⟩
  · exact subsystemMass_eq_initial_of_selfTarget (fun _ ↦ measurableSet_Icc)
      measurable_uncurry_twoDynamicEta (fun h k x _ y _ ↦ twoDynamicEta_nonneg h k x y)
      (fun h k x _ y _ ↦ twoDynamicEta_le_one h k x y)
      (quasiMeasurePreserving_twoDynamicPhi hφ₁₂_qmp hφ₂₁_qmp) hderiv 0 ht
  · exact subsystemMass_eq_initial_of_selfTarget (fun _ ↦ measurableSet_Icc)
      measurable_uncurry_twoDynamicEta (fun h k x _ y _ ↦ twoDynamicEta_nonneg h k x y)
      (fun h k x _ y _ ↦ twoDynamicEta_le_one h k x y)
      (quasiMeasurePreserving_twoDynamicPhi hφ₁₂_qmp hφ₂₁_qmp) hderiv 1 ht

private lemma measurePreserving_unitReflect :
    MeasurePreserving (fun u : ℝ ↦ 1 - u)
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := by
  have hmeas : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  let E : Set ℝ := s ∩ Set.Icc (0 : ℝ) 1
  have hE_meas : MeasurableSet E := hs.inter measurableSet_Icc
  let F : Set ℝ := (fun z : ℝ ↦ z + 1) ⁻¹' E
  have hF_meas : MeasurableSet F := (measurable_id.add_const 1) hE_meas
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 = ((-1 : ℝ) * ·) ⁻¹' F := by
    ext u
    simp only [E, F, mem_inter_iff, mem_preimage, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · convert h1 using 1; ring
      · linarith
      · linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, by linarith, by linarith⟩
      convert h1 using 1; ring
  have hsmul : (ENNReal.ofReal |(-1 : ℝ)| • Measure.map ((-1 : ℝ) * ·) volume) F = volume F :=
    congrArg (fun ν : Measure ℝ ↦ ν F) (Real.smul_map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0))
  rw [smul_apply, Measure.map_apply (measurable_const_mul (-1)) hF_meas, abs_neg, abs_one,
    ENNReal.ofReal_one, one_smul] at hsmul
  rw [hpre, hsmul]
  exact measure_preimage_add_right volume (1 : ℝ) E

private lemma setIntegral_unitInterval_reflect (g : ℝ → ℝ) :
    (∫ u in Set.Icc (0 : ℝ) 1, g (1 - u)) = ∫ u in Set.Icc (0 : ℝ) 1, g u := by
  have hemb : MeasurableEmbedding (fun u : ℝ ↦ 1 - u) :=
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
  rw [← hemb.integral_map g, measurePreserving_unitReflect.map_eq]

/-- Continuous linear involution on `KineticSpace 2 twoSubDomain` swapping subsystem indices
$0 \leftrightarrow 1$ while reflecting the microstate domain $[0, 1]$ via $u \mapsto 1 - u$:
`(mirrorTwoSubState w i)(u) = w(1 - i)(1 - u)` almost everywhere on $[0, 1]$. -/
noncomputable def mirrorTwoSubState :
    KineticSpace 2 twoSubDomain →L[ℝ] KineticSpace 2 twoSubDomain :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ WithLp.toLp 1 fun i : Fin 2 ↦
        Lp.compMeasurePreservingₗ ℝ (fun u : ℝ ↦ 1 - u) measurePreserving_unitReflect (w (1 - i))
      map_add' := fun w₁ w₂ ↦ by
        ext i : 1
        exact map_add
          (Lp.compMeasurePreservingₗ ℝ (fun u : ℝ ↦ 1 - u) measurePreserving_unitReflect)
          (w₁ (1 - i)) (w₂ (1 - i))
      map_smul' := fun c w ↦ by
        ext i : 1
        exact map_smul
          (Lp.compMeasurePreservingₗ ℝ (fun u : ℝ ↦ 1 - u) measurePreserving_unitReflect)
          c (w (1 - i)) }
    1
    (fun w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, kineticSpace_norm_eq, Fin.sum_univ_two,
        Fin.isValue]
      have h0 : ‖Lp.compMeasurePreservingₗ ℝ (fun u : ℝ ↦ 1 - u)
          measurePreserving_unitReflect (w (1 - (0 : Fin 2)))‖ = ‖w 1‖ :=
        Lp.norm_compMeasurePreserving (w 1) measurePreserving_unitReflect
      have h1 : ‖Lp.compMeasurePreservingₗ ℝ (fun u : ℝ ↦ 1 - u)
          measurePreserving_unitReflect (w (1 - (1 : Fin 2)))‖ = ‖w 0‖ :=
        Lp.norm_compMeasurePreserving (w 0) measurePreserving_unitReflect
      rw [h0, h1, add_comm])

/-- Almost-everywhere coordinate formula `(mirrorTwoSubState w i)(u) = w(1 - i)(1 - u)` on
$[0, 1]$. -/
theorem mirrorTwoSubState_coeFn_ae (w : KineticSpace 2 twoSubDomain) (i : Fin 2) :
    (mirrorTwoSubState w i : ℝ → ℝ) =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) 1)]
      fun u ↦ (w (1 - i) : ℝ → ℝ) (1 - u) :=
  Lp.coeFn_compMeasurePreserving (w (1 - i)) measurePreserving_unitReflect

/-- `mirrorTwoSubState` is an exact involution on `KineticSpace 2 twoSubDomain`. -/
@[simp]
theorem mirrorTwoSubState_involutive (w : KineticSpace 2 twoSubDomain) :
    mirrorTwoSubState (mirrorTwoSubState w) = w := by
  ext i : 1
  apply Lp.ext
  have h1 := mirrorTwoSubState_coeFn_ae (mirrorTwoSubState w) i
  have h2 := measurePreserving_unitReflect.quasiMeasurePreserving.ae_eq_comp
    (mirrorTwoSubState_coeFn_ae w (1 - i))
  have hfin : 1 - (1 - i) = i := by fin_cases i <;> rfl
  filter_upwards [h1, h2] with u hu1 hu2
  dsimp only [Function.comp_def] at hu2
  rw [hu1, hu2, hfin]
  congr 1
  ring

private lemma one_sub_twoDynamicPhi_phiLeft_phiRight (γ : ℝ) (i : Fin 2) (x y : ℝ) :
    1 - twoDynamicPhi (phiLeft γ) (phiRight γ) (1 - i) i (1 - x) (1 - y) =
      twoDynamicPhi (phiLeft γ) (phiRight γ) i (1 - i) x y := by
  fin_cases i
  · change 1 - phiRight γ (1 - x) (1 - y) = phiLeft γ x y
    rw [one_sub_phiRight_eq_phiLeft]
    congr 1 <;> ring
  · change 1 - phiLeft γ (1 - x) (1 - y) = phiRight γ x y
    exact (phiRight_eq_one_sub_phiLeft γ x y).symm

/-- Exact equivariance of `diracKineticRHS` under `mirrorTwoSubState` for the coupled lowering and
reinforcing system $(\phi_{12}, \phi_{21}) = (\phi_L(\gamma), \phi_R(\gamma))$
($\gamma \in [0, 1]$). -/
theorem mirrorTwoSubState_diracKineticRHS {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (w : KineticSpace 2 twoSubDomain) :
    mirrorTwoSubState (diracKineticRHS twoSubDomain twoDynamicTarget
      (twoDynamicPhi (phiLeft γ) (phiRight γ)) twoDynamicEta w) =
      diracKineticRHS twoSubDomain twoDynamicTarget
        (twoDynamicPhi (phiLeft γ) (phiRight γ)) twoDynamicEta (mirrorTwoSubState w) := by
  let φ := twoDynamicPhi (phiLeft γ) (phiRight γ)
  have hφ_qmp := quasiMeasurePreserving_twoDynamicPhi
    (quasiMeasurePreserving_phiLeft hγ0 hγ1) (quasiMeasurePreserving_phiRight hγ0 hγ1)
  rw [diracKineticRHS_def, diracKineticRHS_def, map_sub]
  congr 1
  · ext i : 1
    apply Lp.ext
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn)
      (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn) fun s hs _ ↦ ?_
    let ψ : ℝ → ℝ := s.indicator fun _ ↦ (1 : ℝ)
    have hψ_meas : Measurable ψ := measurable_const.indicator hs
    have hψ1 : ∀ u, |ψ u| ≤ 1 := fun u ↦ by by_cases hu : u ∈ s <;> simp [ψ, hu]
    have hind : ∀ v : SubsystemL1 twoSubDomain i,
        (∫ u in s, (v : ℝ → ℝ) u ∂Measure.restrict volume (Set.Icc (0 : ℝ) 1)) =
          ∫ u in Set.Icc (0 : ℝ) 1, ψ u * (v : ℝ → ℝ) u := by
      intro v
      rw [← integral_indicator hs]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ s <;> simp [ψ, hu]
    rw [hind, hind]
    have hmir_ae : (fun u ↦ ψ u * (mirrorTwoSubState (diracGain twoSubDomain twoDynamicTarget
        φ twoDynamicEta w w) i : ℝ → ℝ) u) =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) 1)]
        fun u ↦ ψ (1 - (1 - u)) * (diracGain twoSubDomain twoDynamicTarget φ twoDynamicEta w w
          (1 - i) : ℝ → ℝ) (1 - u) := by
      filter_upwards [mirrorTwoSubState_coeFn_ae
        (diracGain twoSubDomain twoDynamicTarget φ twoDynamicEta w w) i] with u hu
      have h1 : 1 - (1 - u) = u := by ring
      rw [hu, h1]
    have hψ_refl_meas : Measurable (fun u : ℝ ↦ ψ (1 - u)) :=
      hψ_meas.comp (measurable_const.sub measurable_id)
    rw [integral_congr_ae hmir_ae,
      setIntegral_unitInterval_reflect (fun u ↦ ψ (1 - u) *
        (diracGain twoSubDomain twoDynamicTarget φ twoDynamicEta w w (1 - i) : ℝ → ℝ) u),
      integral_test_mul_diracGain (fun _ ↦ measurableSet_Icc) measurable_uncurry_twoDynamicEta
        (fun h k x _ y _ ↦ twoDynamicEta_nonneg h k x y)
        (fun h k x _ y _ ↦ twoDynamicEta_le_one h k x y) hφ_qmp w w (1 - i)
        (ψ := fun u ↦ ψ (1 - u)) hψ_refl_meas ⟨1, fun u ↦ hψ1 (1 - u)⟩,
      integral_test_mul_diracGain (fun _ ↦ measurableSet_Icc) measurable_uncurry_twoDynamicEta
        (fun h k x _ y _ ↦ twoDynamicEta_nonneg h k x y)
        (fun h k x _ y _ ↦ twoDynamicEta_le_one h k x y) hφ_qmp
        (mirrorTwoSubState w) (mirrorTwoSubState w) i hψ_meas ⟨1, hψ1⟩]
    have hsum_collapse : ∀ (v : KineticSpace 2 twoSubDomain) (j : Fin 2) (χ : ℝ → ℝ),
        (∑ h : Fin 2, ∑ k : Fin 2, if twoDynamicTarget h k = j then
          ∫ x in twoSubDomain h, ∫ y in twoSubDomain k,
            twoDynamicEta h k x y * χ (φ h k x y) * (v h : ℝ → ℝ) x * (v k : ℝ → ℝ) y
        else 0) =
          ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
            χ (φ j (1 - j) x y) * (v j : ℝ → ℝ) x * (v (1 - j) : ℝ → ℝ) y := by
      intro v j χ
      fin_cases j <;> simp [Fin.sum_univ_two, twoDynamicTarget_def, twoDynamicEta_def]
    rw [hsum_collapse w (1 - i) (fun u ↦ ψ (1 - u)),
      hsum_collapse (mirrorTwoSubState w) i ψ]
    have hfin : 1 - (1 - i) = i := by fin_cases i <;> rfl
    rw [hfin]
    rw [← setIntegral_unitInterval_reflect (fun x ↦ ∫ y in Set.Icc (0 : ℝ) 1,
      ψ (1 - φ (1 - i) i x y) * (w (1 - i) : ℝ → ℝ) x * (w i : ℝ → ℝ) y)]
    refine integral_congr_ae ?_
    filter_upwards [mirrorTwoSubState_coeFn_ae w i] with x hx
    rw [← setIntegral_unitInterval_reflect (fun y ↦
      ψ (1 - φ (1 - i) i (1 - x) y) * (w (1 - i) : ℝ → ℝ) (1 - x) * (w i : ℝ → ℝ) y)]
    refine integral_congr_ae ?_
    filter_upwards [mirrorTwoSubState_coeFn_ae w (1 - i)] with y hy
    rw [hfin] at hy
    rw [hx, hy, one_sub_twoDynamicPhi_phiLeft_phiRight γ i x y]
  · ext i : 1
    apply Lp.ext
    have hloss_comp := measurePreserving_unitReflect.quasiMeasurePreserving.ae_eq_comp
      (kineticLoss_coeFn_ae (fun _ ↦ measurableSet_Icc) measurable_uncurry_twoDynamicEta
        (fun h k x _ y _ ↦ twoDynamicEta_nonneg h k x y)
        (fun h k x _ y _ ↦ twoDynamicEta_le_one h k x y) w w (1 - i))
    have hloss_rhs := kineticLoss_coeFn_ae (fun _ ↦ measurableSet_Icc)
      measurable_uncurry_twoDynamicEta (fun h k x _ y _ ↦ twoDynamicEta_nonneg h k x y)
      (fun h k x _ y _ ↦ twoDynamicEta_le_one h k x y)
      (mirrorTwoSubState w) (mirrorTwoSubState w) i
    filter_upwards [mirrorTwoSubState_coeFn_ae (kineticLoss twoSubDomain twoDynamicEta w w) i,
      hloss_comp, hloss_rhs, mirrorTwoSubState_coeFn_ae w i] with u hmir hcomp hrhs hwi
    dsimp only [Function.comp_def] at hcomp
    rw [hmir, hcomp, hrhs, kineticLossRaw_def, kineticLossRaw_def, hwi]
    congr 1
    have hfin : 1 - (1 - i) = i := by fin_cases i <;> rfl
    have hsum_loss : ∀ (v : KineticSpace 2 twoSubDomain) (j : Fin 2) (z : ℝ),
        (∑ k : Fin 2, ∫ y in twoSubDomain k, twoDynamicEta j k z y * (v k : ℝ → ℝ) y) =
          ∫ y in Set.Icc (0 : ℝ) 1, (v (1 - j) : ℝ → ℝ) y := by
      intro v j z
      fin_cases j <;> simp [Fin.sum_univ_two, twoDynamicEta_def]
    rw [hsum_loss w (1 - i) (1 - u), hsum_loss (mirrorTwoSubState w) i u, hfin,
      ← setIntegral_unitInterval_reflect (fun y ↦ (w i : ℝ → ℝ) y)]
    refine integral_congr_ae ?_
    filter_upwards [mirrorTwoSubState_coeFn_ae w (1 - i)] with y hy
    rw [hfin] at hy
    exact hy.symm

/-- Global mirror reflection symmetry for the two-dynamic-subsystem model with
$(\phi_{12}, \phi_{21}) = (\phi_L(\gamma), \phi_R(\gamma))$ ($\gamma \in [0, 1]$, including
$\gamma = 2/5$): whenever the initial state satisfies `mirrorTwoSubState f₀ = f₀`, every continuous
solution on $[0, \infty)$ satisfies `mirrorTwoSubState (f t) = f t` and hence
$f_2(t, u) = f_1(t, 1 - u)$ almost everywhere on $[0, 1]$ for all $t \ge 0$. -/
theorem twoDynamicSubsystem_mirror_symmetry {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f₀ : KineticSpace 2 twoSubDomain} (hf₀_nonneg : IsNonnegState f₀)
    (hf₀_mass : totalMass f₀ = 1) (hmirror₀ : mirrorTwoSubState f₀ = f₀)
    {f : ℝ → KineticSpace 2 twoSubDomain} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf0 : f 0 = f₀)
    (hf_deriv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt f (diracKineticRHS twoSubDomain twoDynamicTarget
        (twoDynamicPhi (phiLeft γ) (phiRight γ)) twoDynamicEta (f t)) (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    mirrorTwoSubState (f t) = f t ∧
      (f t 1 : ℝ → ℝ) =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) 1)]
        fun u ↦ (f t 0 : ℝ → ℝ) (1 - u) := by
  obtain ⟨f_sol, _, _, _, _, _, _, huniq⟩ := existsUnique_twoDynamicSubsystem_Ici
    (quasiMeasurePreserving_phiLeft hγ0 hγ1) (quasiMeasurePreserving_phiRight hγ0 hγ1)
    hf₀_nonneg hf₀_mass
  have hg_cont : ContinuousOn (mirrorTwoSubState ∘ f) (Set.Ici 0) :=
    mirrorTwoSubState.continuous.comp_continuousOn hf_cont
  have hg0 : (mirrorTwoSubState ∘ f) 0 = f₀ := by simp [hf0, hmirror₀]
  have hgf : mirrorTwoSubState (f t) = f t := by
    refine (huniq (mirrorTwoSubState ∘ f) hg_cont hg0 (fun s hs ↦ ?_) ht).trans
      (huniq f hf_cont hf0 hf_deriv ht).symm
    have hd := mirrorTwoSubState.hasFDerivAt.comp_hasDerivWithinAt s (hf_deriv s hs)
    rw [mirrorTwoSubState_diracKineticRHS hγ0 hγ1 (f s)] at hd
    exact hd
  refine ⟨hgf, ?_⟩
  have h1 : (mirrorTwoSubState (f t) 1 : ℝ → ℝ) = (f t 1 : ℝ → ℝ) :=
    congrArg (fun w : KineticSpace 2 twoSubDomain ↦ (w 1 : ℝ → ℝ)) hgf
  exact h1 ▸ mirrorTwoSubState_coeFn_ae (f t) 1

/-- Non-constant mirror-symmetric initial state $(f_0^0(u), f_1^0(u)) = (u, 1 - u)$ on $[0, 1]$
for the two-dynamic-subsystem model. -/
noncomputable def mirrorLinearInitialState : KineticSpace 2 twoSubDomain :=
  WithLp.toLp 1 fun i : Fin 2 ↦
    if i = 0 then
      (memLp_one_iff_integrable.mpr
        (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)).toLp id
    else
      (memLp_one_iff_integrable.mpr
        ((continuous_const.sub continuous_id).continuousOn.integrableOn_compact
          isCompact_Icc)).toLp (fun u : ℝ ↦ 1 - u)

/-- `mirrorLinearInitialState` jointly satisfies all hypotheses of
`twoDynamicSubsystem_mirror_symmetry`: componentwise non-negativity, unit total mass, and exact
invariance under `mirrorTwoSubState`. -/
theorem mirrorLinearInitialState_spec :
    IsNonnegState mirrorLinearInitialState ∧
      totalMass mirrorLinearInitialState = 1 ∧
      mirrorTwoSubState mirrorLinearInitialState = mirrorLinearInitialState := by
  let μ : Measure ℝ := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
  have h0_ae : (mirrorLinearInitialState 0 : ℝ → ℝ) =ᵐ[μ] id :=
    (memLp_one_iff_integrable.mpr
      (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)).coeFn_toLp
  have h1_ae : (mirrorLinearInitialState 1 : ℝ → ℝ) =ᵐ[μ] fun u : ℝ ↦ 1 - u :=
    (memLp_one_iff_integrable.mpr
      ((continuous_const.sub continuous_id).continuousOn.integrableOn_compact
        isCompact_Icc)).coeFn_toLp
  refine ⟨?_, ?_, ?_⟩
  · rw [isNonnegState_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · filter_upwards [h0_ae, ae_restrict_mem measurableSet_Icc] with u hu huI
      rw [Pi.zero_apply, hu]
      exact huI.1
    · filter_upwards [h1_ae, ae_restrict_mem measurableSet_Icc] with u hu huI
      rw [Pi.zero_apply, hu]
      exact sub_nonneg.mpr huI.2
  · have hint0 : Integrable id μ :=
      continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    have hint1 : Integrable (fun u : ℝ ↦ 1 - u) μ :=
      (continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc
    rw [totalMass_def, Fin.sum_univ_two, subsystemMass_def, subsystemMass_def,
      integral_congr_ae h0_ae, integral_congr_ae h1_ae, ← integral_add hint0 hint1]
    have hsum : (fun a : ℝ ↦ id a + (1 - a)) = fun _ : ℝ ↦ (1 : ℝ) := by
      ext u; simp
    rw [hsum]
    simp [μ, Real.volume_real_Icc]
  · ext i : 1
    revert i
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · apply Lp.ext
      have hcomp := measurePreserving_unitReflect.quasiMeasurePreserving.ae_eq_comp h1_ae
      filter_upwards [mirrorTwoSubState_coeFn_ae mirrorLinearInitialState 0, hcomp, h0_ae]
        with u hmir hc h0
      dsimp only [Function.comp_def, id] at hc h0 ⊢
      have hfin : (1 : Fin 2) - 0 = 1 := rfl
      rw [hmir, hfin, hc, h0]
      ring
    · apply Lp.ext
      have hcomp := measurePreserving_unitReflect.quasiMeasurePreserving.ae_eq_comp h0_ae
      filter_upwards [mirrorTwoSubState_coeFn_ae mirrorLinearInitialState 1, hcomp, h1_ae]
        with u hmir hc h1
      dsimp only [Function.comp_def, id] at hc ⊢
      have hfin : (1 : Fin 2) - 1 = 0 := rfl
      rw [hmir, hfin, hc, h1]

/-! ### Part 3: Five-subsystem social network, closed-form mass trajectories, and asymptotics -/

/-- Routing map for the five-subsystem social network: $(2, 3) \mapsto 0$, $(1, 3) \mapsto 2$, and
$(h, k) \mapsto h$ on all other pairs. -/
def fiveSubTarget (h k : Fin 5) : Fin 5 :=
  if h = 2 ∧ k = 3 then 0 else if h = 1 ∧ k = 3 then 2 else h

/-- Unfolding lemma for `fiveSubTarget`. -/
theorem fiveSubTarget_def (h k : Fin 5) :
    fiveSubTarget h k = if h = 2 ∧ k = 3 then 0 else if h = 1 ∧ k = 3 then 2 else h := by rfl

/-- Encounter rate kernel for the five-subsystem social network, equal to $1$ on the six active
ordered pairs $(0, 1)$, $(2, 3)$, $(1, 2)$, $(1, 3)$, $(3, 0)$, $(4, 4)$ and $0$ otherwise. -/
def fiveSubEta (h k : Fin 5) (_ _ : ℝ) : ℝ :=
  if (h = 0 ∧ k = 1) ∨ (h = 2 ∧ k = 3) ∨ (h = 1 ∧ k = 2) ∨
      (h = 1 ∧ k = 3) ∨ (h = 3 ∧ k = 0) ∨ (h = 4 ∧ k = 4) then 1
  else 0

/-- Unfolding lemma for `fiveSubEta`. -/
theorem fiveSubEta_def (h k : Fin 5) (x y : ℝ) :
    fiveSubEta h k x y =
      if (h = 0 ∧ k = 1) ∨ (h = 2 ∧ k = 3) ∨ (h = 1 ∧ k = 2) ∨
          (h = 1 ∧ k = 3) ∨ (h = 3 ∧ k = 0) ∨ (h = 4 ∧ k = 4) then 1
      else 0 := by rfl

/-- Microstate transition map family for the five-subsystem social network. -/
noncomputable def fiveSubPhi (h k : Fin 5) : ℝ → ℝ → ℝ :=
  if h = 0 ∧ k = 1 then phiLeft (2 / 5)
  else if h = 2 ∧ k = 3 then phiRight (1 / 2)
  else if h = 1 ∧ k = 2 then phiAway (1 / 2) (1 / 2)
  else if h = 1 ∧ k = 3 then phiLeft (1 / 5)
  else if h = 3 ∧ k = 0 then phiToward (3 / 10) (1 / 2)
  else if h = 4 ∧ k = 4 then phiLeft (2 / 5)
  else fun x _ ↦ x

/-- Unfolding lemma for `fiveSubPhi`. -/
theorem fiveSubPhi_def (h k : Fin 5) :
    fiveSubPhi h k =
      if h = 0 ∧ k = 1 then phiLeft (2 / 5)
      else if h = 2 ∧ k = 3 then phiRight (1 / 2)
      else if h = 1 ∧ k = 2 then phiAway (1 / 2) (1 / 2)
      else if h = 1 ∧ k = 3 then phiLeft (1 / 5)
      else if h = 3 ∧ k = 0 then phiToward (3 / 10) (1 / 2)
      else if h = 4 ∧ k = 4 then phiLeft (2 / 5)
      else fun x _ ↦ x := by rfl

private lemma measurable_uncurry_fiveSubEta (h k : Fin 5) :
    Measurable (Function.uncurry (fiveSubEta h k)) := by
  have heq : Function.uncurry (fiveSubEta h k) =
      fun _ : ℝ × ℝ ↦ fiveSubEta h k 0 0 := rfl
  rw [heq]
  exact measurable_const

private lemma fiveSubEta_nonneg (h k : Fin 5) (x y : ℝ) : 0 ≤ fiveSubEta h k x y := by
  rw [fiveSubEta_def]
  split_ifs <;> norm_num

private lemma fiveSubEta_le_one (h k : Fin 5) (x y : ℝ) : fiveSubEta h k x y ≤ 1 := by
  rw [fiveSubEta_def]
  split_ifs <;> norm_num

private lemma quasiMeasurePreserving_fiveSubPhi (h k : Fin 5) :
    QuasiMeasurePreserving (Function.uncurry (fiveSubPhi h k))
      ((Measure.restrict volume (fiveSubDomain h)).prod
        (Measure.restrict volume (fiveSubDomain k)))
      (Measure.restrict volume (fiveSubDomain (fiveSubTarget h k))) := by
  rw [fiveSubPhi_def]
  split_ifs
  · exact quasiMeasurePreserving_phiLeft (by norm_num) (by norm_num)
  · exact quasiMeasurePreserving_phiRight (by norm_num) (by norm_num)
  · exact quasiMeasurePreserving_phiAway (by norm_num) (by norm_num) (1 / 2)
  · exact quasiMeasurePreserving_phiLeft (by norm_num) (by norm_num)
  · exact quasiMeasurePreserving_phiToward (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  · exact quasiMeasurePreserving_phiLeft (by norm_num) (by norm_num)
  · exact quasiMeasurePreserving_fst_unitInterval

/-- Uniform non-degenerate initial state $f_i^0 \equiv 1/5$ on $[0, 1]$ across all five subsystems
$i \in \{0, \dots, 4\}$. -/
noncomputable def fiveSubUniformInitialState : KineticSpace 5 fiveSubDomain :=
  WithLp.toLp 1 fun _ ↦
    (memLp_one_iff_integrable.mpr
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)).toLp
      (fun _ ↦ (1 / 5 : ℝ))

/-- `fiveSubUniformInitialState` is non-negative, has unit total mass, and assigns strictly
positive mass $1/5 > 0$ to each of the five subsystems. -/
theorem fiveSubUniformInitialState_spec :
    IsNonnegState fiveSubUniformInitialState ∧
      totalMass fiveSubUniformInitialState = 1 ∧
      ∀ i : Fin 5, subsystemMass fiveSubUniformInitialState i = 1 / 5 ∧
        0 < subsystemMass fiveSubUniformInitialState i := by
  have hcae : ∀ i : Fin 5,
      (fiveSubUniformInitialState i : ℝ → ℝ) =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) 1)]
        fun _ ↦ (1 / 5 : ℝ) := fun _ ↦
    (memLp_one_iff_integrable.mpr
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)).coeFn_toLp
  have hmass_i : ∀ i : Fin 5, subsystemMass fiveSubUniformInitialState i = 1 / 5 := by
    intro i
    rw [subsystemMass_def, integral_congr_ae (hcae i)]
    simp [Real.volume_real_Icc]
  refine ⟨?_, ?_, fun i ↦ ⟨hmass_i i, by rw [hmass_i i]; norm_num⟩⟩
  · rw [isNonnegState_iff]
    intro i
    filter_upwards [hcae i] with u hu
    rw [Pi.zero_apply, hu]
    norm_num
  · rw [totalMass_def]
    simp [hmass_i]

/-- Unconditional global $C^1([0, \infty); \mathrm{KineticSpace}\ 5\ \mathrm{fiveSubDomain})$
existence, uniqueness, positivity preservation, and unit total mass conservation for the
five-subsystem social network. -/
theorem existsUnique_fiveSubsystemNetwork_Ici {f₀ : KineticSpace 5 fiveSubDomain}
    (hf₀_nonneg : IsNonnegState f₀) (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace 5 fiveSubDomain,
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (diracKineticRHS fiveSubDomain fiveSubTarget fiveSubPhi fiveSubEta (f t))
          (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace 5 fiveSubDomain,
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g
            (diracKineticRHS fiveSubDomain fiveSubTarget fiveSubPhi fiveSubEta (g t))
            (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) :=
  existsUnique_dirac_kinetic_solution_Ici (Cη := 1)
    (fun _ ↦ measurableSet_Icc) measurable_uncurry_fiveSubEta
    (fun h k x _ y _ ↦ fiveSubEta_nonneg h k x y) zero_lt_one
    (fun h k x _ y _ ↦ fiveSubEta_le_one h k x y)
    quasiMeasurePreserving_fiveSubPhi hf₀_nonneg hf₀_mass

private lemma hasDerivWithinAt_fiveSub_mass {f : ℝ → KineticSpace 5 fiveSubDomain}
    (hf : ∀ s ∈ Set.Ici 0,
      HasDerivWithinAt f (diracKineticRHS fiveSubDomain fiveSubTarget fiveSubPhi fiveSubEta (f s))
        (Set.Ici 0) s)
    (i : Fin 5) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun τ ↦ subsystemMass (f τ) i)
      ((∑ h : Fin 5, ∑ k : Fin 5, if fiveSubTarget h k = i then
          fiveSubEta h k 0 0 * (subsystemMass (f t) h * subsystemMass (f t) k) else 0) -
        ∑ k : Fin 5, fiveSubEta i k 0 0 * (subsystemMass (f t) i * subsystemMass (f t) k))
      (Set.Ici 0) t := by
  have hraw := hasDerivWithinAt_testPair_dirac (fun _ ↦ measurableSet_Icc)
    measurable_uncurry_fiveSubEta (fun h k x _ y _ ↦ fiveSubEta_nonneg h k x y)
    (fun h k x _ y _ ↦ fiveSubEta_le_one h k x y) quasiMeasurePreserving_fiveSubPhi
    (hf t ht) i (ψ := fun _ ↦ 1) measurable_const 1 (fun _ ↦ by norm_num)
  have hterm : ∀ h k : Fin 5,
      (∫ x in fiveSubDomain h, ∫ y in fiveSubDomain k,
        fiveSubEta h k x y * 1 * (f t h : ℝ → ℝ) x * (f t k : ℝ → ℝ) y) =
        fiveSubEta h k 0 0 * (subsystemMass (f t) h * subsystemMass (f t) k) := by
    intro h k
    have hconst : ∀ x y : ℝ,
        fiveSubEta h k x y * 1 * (f t h : ℝ → ℝ) x * (f t k : ℝ → ℝ) y =
          fiveSubEta h k 0 0 * ((f t h : ℝ → ℝ) x * (f t k : ℝ → ℝ) y) := by
      intro x y
      have heta : fiveSubEta h k x y = fiveSubEta h k 0 0 := rfl
      rw [heta]; ring
    simp_rw [hconst, integral_const_mul, integral_mul_const, ← subsystemMass_def]
  simp only [one_mul, subsystemMass_def] at hraw ⊢
  refine hraw.congr_deriv ?_
  congr 1
  · refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · simpa only [one_mul, subsystemMass_def] using hterm h k
    · rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa only [one_mul, subsystemMass_def] using hterm i k

/-- Exact closed-form subsystem mass trajectories for the five-subsystem social network along any
differentiable solution on $[0, \infty)$: subsystems $3$ and $4$ preserve their initial masses,
subsystem $1$ decays exponentially at rate $m_3(0)$, subsystem $2$ follows the surge-then-decay
law $(m_2(0) + m_3(0) m_1(0) t) e^{-m_3(0) t}$, and the combined mass $m_0 + m_1 + m_2$ is
conserved. -/
theorem fiveSubsystemNetwork_mass_trajectories {f : ℝ → KineticSpace 5 fiveSubDomain}
    (hf : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt f (diracKineticRHS fiveSubDomain fiveSubTarget fiveSubPhi fiveSubEta (f t))
        (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    subsystemMass (f t) 3 = subsystemMass (f 0) 3 ∧
      subsystemMass (f t) 4 = subsystemMass (f 0) 4 ∧
      subsystemMass (f t) 1 =
        subsystemMass (f 0) 1 * Real.exp (-subsystemMass (f 0) 3 * t) ∧
      subsystemMass (f t) 2 =
        (subsystemMass (f 0) 2 + subsystemMass (f 0) 3 * subsystemMass (f 0) 1 * t) *
          Real.exp (-subsystemMass (f 0) 3 * t) ∧
      subsystemMass (f t) 0 + subsystemMass (f t) 1 + subsystemMass (f t) 2 =
        subsystemMass (f 0) 0 + subsystemMass (f 0) 1 + subsystemMass (f 0) 2 := by
  have hd0 : ∀ s ∈ Set.Ici 0, HasDerivWithinAt (fun τ ↦ subsystemMass (f τ) 0)
      (subsystemMass (f s) 2 * subsystemMass (f s) 3) (Set.Ici 0) s := fun s hs ↦
    (hasDerivWithinAt_fiveSub_mass hf 0 hs).congr_deriv
      (by simp [Fin.sum_univ_five, fiveSubTarget_def, fiveSubEta_def])
  have hd1_raw : ∀ s ∈ Set.Ici 0, HasDerivWithinAt (fun τ ↦ subsystemMass (f τ) 1)
      (-(subsystemMass (f s) 3 * subsystemMass (f s) 1)) (Set.Ici 0) s := fun s hs ↦
    (hasDerivWithinAt_fiveSub_mass hf 1 hs).congr_deriv
      (by simp [Fin.sum_univ_five, fiveSubTarget_def, fiveSubEta_def]; ring)
  have hd2_raw : ∀ s ∈ Set.Ici 0, HasDerivWithinAt (fun τ ↦ subsystemMass (f τ) 2)
      (subsystemMass (f s) 1 * subsystemMass (f s) 3 -
        subsystemMass (f s) 2 * subsystemMass (f s) 3) (Set.Ici 0) s := fun s hs ↦
    (hasDerivWithinAt_fiveSub_mass hf 2 hs).congr_deriv
      (by simp [Fin.sum_univ_five, fiveSubTarget_def, fiveSubEta_def])
  have hd3 : ∀ s ∈ Set.Ici 0, HasDerivWithinAt (fun τ ↦ subsystemMass (f τ) 3) 0
      (Set.Ici 0) s := fun s hs ↦
    (hasDerivWithinAt_fiveSub_mass hf 3 hs).congr_deriv
      (by simp [Fin.sum_univ_five, fiveSubTarget_def, fiveSubEta_def])
  have hd4 : ∀ s ∈ Set.Ici 0, HasDerivWithinAt (fun τ ↦ subsystemMass (f τ) 4) 0
      (Set.Ici 0) s := fun s hs ↦
    (hasDerivWithinAt_fiveSub_mass hf 4 hs).congr_deriv
      (by simp [Fin.sum_univ_five, fiveSubTarget_def, fiveSubEta_def])
  have hm3 : ∀ s ∈ Set.Ici 0, subsystemMass (f s) 3 = subsystemMass (f 0) 3 :=
    fun s hs ↦ eq_initial_of_hasDerivWithinAt_zero_Ici hd3 hs
  have hm4 : subsystemMass (f t) 4 = subsystemMass (f 0) 4 :=
    eq_initial_of_hasDerivWithinAt_zero_Ici hd4 ht
  have hd1 : ∀ s ∈ Set.Ici 0, HasDerivWithinAt (fun τ ↦ subsystemMass (f τ) 1)
      (-subsystemMass (f 0) 3 * subsystemMass (f s) 1) (Set.Ici 0) s := fun s hs ↦
    (hd1_raw s hs).congr_deriv (by rw [hm3 s hs]; ring)
  have hm1 : ∀ s ∈ Set.Ici 0,
      subsystemMass (f s) 1 = subsystemMass (f 0) 1 * Real.exp (-subsystemMass (f 0) 3 * s) :=
    fun s hs ↦ exp_decay_of_hasDerivWithinAt_Ici hd1 hs
  let c : ℝ := subsystemMass (f 0) 3
  let a : ℝ := subsystemMass (f 0) 1
  have haux2 : ∀ s ∈ Set.Ici 0, HasDerivWithinAt
      (fun τ ↦ Real.exp (c * τ) * subsystemMass (f τ) 2 - c * a * τ) 0 (Set.Ici 0) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (c * τ)) (c * Real.exp (c * s))
        (Set.Ici 0) s := by
      have hlin : HasDerivAt (fun τ ↦ c * τ) c s := by simpa using (hasDerivAt_id s).const_mul c
      simpa [mul_comm] using hlin.exp.hasDerivWithinAt
    have hlin2 : HasDerivWithinAt (fun τ ↦ c * a * τ) (c * a) (Set.Ici 0) s := by
      simpa using ((hasDerivAt_id s).const_mul (c * a)).hasDerivWithinAt
    have hmul := (hexp.mul (hd2_raw s hs)).sub hlin2
    refine hmul.congr_deriv ?_
    rw [hm3 s hs, hm1 s hs]
    have hexp_cancel : Real.exp (c * s) * Real.exp (-c * s) = 1 := by
      rw [← Real.exp_add]
      have h0 : c * s + -c * s = 0 := by ring
      rw [h0, Real.exp_zero]
    calc
      c * Real.exp (c * s) * subsystemMass (f s) 2 +
          Real.exp (c * s) * (a * Real.exp (-c * s) * c - subsystemMass (f s) 2 * c) - c * a
        = c * a * (Real.exp (c * s) * Real.exp (-c * s)) - c * a := by ring
      _ = 0 := by rw [hexp_cancel]; ring
  have heq2 := eq_initial_of_hasDerivWithinAt_zero_Ici haux2 ht
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero] at heq2
  have hm2 : subsystemMass (f t) 2 =
      (subsystemMass (f 0) 2 + c * a * t) * Real.exp (-c * t) := by
    have h1 : Real.exp (c * t) * subsystemMass (f t) 2 = subsystemMass (f 0) 2 + c * a * t := by
      linarith
    calc
      subsystemMass (f t) 2
        = Real.exp (-c * t) * (Real.exp (c * t) * subsystemMass (f t) 2) := by
            rw [← mul_assoc, ← Real.exp_add]
            have h0 : -c * t + c * t = 0 := by ring
            rw [h0, Real.exp_zero, one_mul]
      _ = Real.exp (-c * t) * (subsystemMass (f 0) 2 + c * a * t) := by rw [h1]
      _ = (subsystemMass (f 0) 2 + c * a * t) * Real.exp (-c * t) := mul_comm _ _
  have hd_sum : ∀ s ∈ Set.Ici 0, HasDerivWithinAt
      (fun τ ↦ subsystemMass (f τ) 0 + subsystemMass (f τ) 1 + subsystemMass (f τ) 2) 0
      (Set.Ici 0) s := by
    intro s hs
    exact (((hd0 s hs).add (hd1_raw s hs)).add (hd2_raw s hs)).congr_deriv (by ring)
  exact ⟨hm3 t ht, hm4, hm1 t ht, hm2, eq_initial_of_hasDerivWithinAt_zero_Ici hd_sum ht⟩

/-- Asymptotic mass transfer as $t \to \infty$ in the five-subsystem social network whenever
$m_3(0) > 0$: subsystems $1$ and $2$ empty completely into subsystem $0$, whose mass converges to
$m_0(0) + m_1(0) + m_2(0)$. -/
theorem fiveSubsystemNetwork_mass_tendsto {f : ℝ → KineticSpace 5 fiveSubDomain}
    (hf : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt f (diracKineticRHS fiveSubDomain fiveSubTarget fiveSubPhi fiveSubEta (f t))
        (Set.Ici 0) t)
    (hm3_pos : 0 < subsystemMass (f 0) 3) :
    Tendsto (fun t ↦ subsystemMass (f t) 1) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ subsystemMass (f t) 2) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ subsystemMass (f t) 0) atTop
        (𝓝 (subsystemMass (f 0) 0 + subsystemMass (f 0) 1 + subsystemMass (f 0) 2)) := by
  let c : ℝ := subsystemMass (f 0) 3
  have hc_atTop : Tendsto (fun t : ℝ ↦ c * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hm3_pos tendsto_id
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hc_atTop
    exact h.congr fun t ↦ congrArg Real.exp (by ring)
  have hte0 : Tendsto (fun t : ℝ ↦ (c * t) * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hc_atTop
    refine h.congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [pow_one]
    congr 2
    ring
  have hm1_lim : Tendsto (fun t ↦ subsystemMass (f t) 1) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun t ↦ subsystemMass (f 0) 1 * Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa using hexp0.const_mul (subsystemMass (f 0) 1)
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (fiveSubsystemNetwork_mass_trajectories hf ht).2.2.1.symm
  have hm2_lim : Tendsto (fun t ↦ subsystemMass (f t) 2) atTop (𝓝 0) := by
    have hrhs : Tendsto
        (fun t ↦ subsystemMass (f 0) 2 * Real.exp (-c * t) +
          subsystemMass (f 0) 1 * ((c * t) * Real.exp (-c * t))) atTop (𝓝 0) := by
      simpa using (hexp0.const_mul (subsystemMass (f 0) 2)).add
        (hte0.const_mul (subsystemMass (f 0) 1))
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [(fiveSubsystemNetwork_mass_trajectories hf ht).2.2.2.1]
    dsimp only [c]
    ring
  have hm0_lim : Tendsto (fun t ↦ subsystemMass (f t) 0) atTop
      (𝓝 (subsystemMass (f 0) 0 + subsystemMass (f 0) 1 + subsystemMass (f 0) 2)) := by
    let S₀ : ℝ := subsystemMass (f 0) 0 + subsystemMass (f 0) 1 + subsystemMass (f 0) 2
    have hrhs : Tendsto (fun t ↦ S₀ - subsystemMass (f t) 1 - subsystemMass (f t) 2)
        atTop (𝓝 S₀) := by
      simpa using (tendsto_const_nhds.sub hm1_lim).sub hm2_lim
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsum := (fiveSubsystemNetwork_mass_trajectories hf ht).2.2.2.2
    dsimp only [S₀]
    linarith
  exact ⟨hm1_lim, hm2_lim, hm0_lim⟩

end Papers.arxiv_2512_10027
