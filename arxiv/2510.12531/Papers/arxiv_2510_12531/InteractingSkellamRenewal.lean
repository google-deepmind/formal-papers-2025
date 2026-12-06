module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12531.InteractingSkellam
public import Papers.arxiv_2510_12531.TimeChangedGeneral
public import Papers.arxiv_2510_12531.TimeChangedRenewal

import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2510_12531.FiniteJumpProcesses
import Papers.arxiv_2510_12531.InteractingSkellamProperties
import Papers.arxiv_2510_12531.TimeChangedPair
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Remark 4.1: Renewal Sequence for Time-Changed Homogeneous Interacting Skellam Processes

Formalizes the interacting-Skellam waiting-time renewal claim of Remark 4.1
(`CinqueOrsingher_InteractingPointProcesses_03.tex`, lines 913–917) of Cinque and Orsingher
(*Interacting point processes*, `arXiv:2510.12531v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- `isHomogPoisson_interactingSkellam_jumpCount`: any orderly $\mathbb{N}$-valued counting process
  `N` tracking state changes of a homogeneous `IsInteractingSkellamProcess` `(N₁, N₂)` is a
  homogeneous Poisson process with rate $\bar{\lambda}$;
- `iIndepFun_interactingSkellam_timeChanged_interArrivalTime`,
  `identDistrib_interactingSkellam_timeChanged_interArrivalTime`: the full inter-arrival sequence
  $(J_{f,k})_{k \in \mathbb{N}}$ of `timeChangedProcess N H` is i.i.d.;
- `interactingSkellam_timeChanged_interArrivalTime_tail_eq_laplace`,
  `volterra_interactingSkellam_timeChanged_interArrivalTime_tail`, and
  `bernsteinCaputoDeriv_interactingSkellam_timeChanged_interArrivalTime_tail_of_ac`: common
  survival law $P\{J_{f,k} > t\} = \tilde{l}(t, \bar{\lambda})$ and `(4.4)` eigenfunction equations
  for every $k \in \mathbb{N}$;
- `exists_remark41_interactingSkellam_renewal_witnesses`: concrete $8$-Poisson homogeneous coupled
  `(N₁, N₂, N)` witness realizing all Remark 4.1 properties for both the $\frac{1}{2}$-stable
  Volterra subordinator and the unit-drift exponential subordinator.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

section InteractingSkellamRenewal

private lemma totalRate_const_eq
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t : ℝ) :
    interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
        (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) t =
      interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
        (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0 := by
  simp only [interactingSkellamTotalRate_eq]

/-- **Homogeneous interacting-Skellam jump counter (`Eq. (2.11)`)**: any orderly
$\mathbb{N}$-valued counting process `N` tracking state changes of a homogeneous
`IsInteractingSkellamProcess` `(N₁, N₂)` is a homogeneous Poisson process with constant rate
`barLam = interactingSkellamTotalRate ... 0`. -/
theorem isHomogPoisson_interactingSkellam_jumpCount {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    {N : ℝ → Ω → ℕ} (hmN : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t)) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN_le : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ᵐ ω ∂P, N s ω ≤ N t ω)
    (hN_ind : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N t ω : ℤ)) P)
    (hN_left : ∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | N t ω ≠ N s ω}) (𝓝[<] t) (𝓝 0))
    (hN_stay : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω = N t ω → N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω)
    (hN_one : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω - N t ω = 1 → N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω)
    (hN_two : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun δ ↦ P.real {ω | 2 ≤ N (t + δ) ω - N t ω}) 0 (Ici 0) 0) :
    IsNonhomogeneousPoissonProcess P N (fun _ ↦ interactingSkellamTotalRate
      (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁)
      (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0) := by
  have hraw := isNonhomogeneousPoissonProcess_of_interactingSkellam_jumpCount hproc
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    hmN hN0 hN_le hN_ind hN_left hN_stay hN_one hN_two
  rwa [show interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
        (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) =
      fun _ ↦ interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
        (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0 from
    funext fun t ↦ totalRate_const_eq lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t] at hraw

private lemma monoOn_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → ℕ}
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ∀ᵐ ω ∂P, N s ω ≤ N t ω :=
  hmono.mono fun _ hω ↦ hω hs (hs.trans hst) hst

private lemma measurable_eval_of_uncurry {Ω : Type*} [MeasurableSpace Ω] {N : ℝ → Ω → ℕ}
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (N t) := by
  simpa only [Function.comp_def, id_eq, max_eq_left ht] using
    hmN.comp ((measurable_const (a := t)).prodMk measurable_id)

/-- **Remark 4.1 (Independence of inter-arrival times for interacting Skellam jump counters)**:
for any time-changed orderly jump-counting process `N` tracking a homogeneous
`IsInteractingSkellamProcess` `(N₁, N₂)` with positive total rate $\bar{\lambda} > 0$, the
entire inter-arrival sequence $(J_{f,k})_{k \in \mathbb{N}}$ is mutually independent. -/
theorem iIndepFun_interactingSkellam_timeChanged_interArrivalTime {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hlam_pos : 0 < interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
      (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0)
    {N : ℝ → Ω → ℕ} (hmN : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t)) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    (hN_ind : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N t ω : ℤ)) P)
    (hN_left : ∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | N t ω ≠ N s ω}) (𝓝[<] t) (𝓝 0))
    (hN_stay : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω = N t ω → N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω)
    (hN_one : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω - N t ω = 1 → N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω)
    (hN_two : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun δ ↦ P.real {ω | 2 ≤ N (t + δ) ω - N t ω}) 0 (Ici 0) 0)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) :
    iIndepFun (fun k z ↦ interArrivalTime (timeChangedProcess N H) k z) (P.prod Q) :=
  iIndepFun_interArrivalTime_timeChanged
    (isHomogPoisson_interactingSkellam_jumpCount hproc hmN hN0
      (fun _ _ hs hst ↦ monoOn_ae_le hmono hs hst) hN_ind hN_left hN_stay hN_one hN_two)
    hlam_pos hmono hrc hH hne

/-- **Remark 4.1 (Identical distribution of inter-arrival times for interacting Skellam jump
counters)**: every $J_{f,k}$ has the same distribution as $J_{f,0}$. -/
theorem identDistrib_interactingSkellam_timeChanged_interArrivalTime {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hlam_pos : 0 < interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
      (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0)
    {N : ℝ → Ω → ℕ} (hmN : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t)) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    (hN_ind : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N t ω : ℤ)) P)
    (hN_left : ∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | N t ω ≠ N s ω}) (𝓝[<] t) (𝓝 0))
    (hN_stay : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω = N t ω → N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω)
    (hN_one : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω - N t ω = 1 → N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω)
    (hN_two : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun δ ↦ P.real {ω | 2 ≤ N (t + δ) ω - N t ω}) 0 (Ici 0) 0)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (k : ℕ) :
    IdentDistrib (interArrivalTime (timeChangedProcess N H) k)
      (interArrivalTime (timeChangedProcess N H) 0) (P.prod Q) (P.prod Q) :=
  identDistrib_interArrivalTime_timeChanged
    (isHomogPoisson_interactingSkellam_jumpCount hproc hmN hN0
      (fun _ _ hs hst ↦ monoOn_ae_le hmono hs hst) hN_ind hN_left hN_stay hN_one hN_two)
    hlam_pos hmono hrc hH hne k

/-- **Remark 4.1 (Common waiting-time survival distribution for interacting Skellam jump
counters)**: $(P \otimes Q)\{J_{f,k} > t\} = \tilde{l}(t, \bar{\lambda})$ for all $k \in \mathbb{N}$
and $t \ge 0$. -/
theorem interactingSkellam_timeChanged_interArrivalTime_tail_eq_laplace {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hlam_pos : 0 < interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
      (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0)
    {N : ℝ → Ω → ℕ} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    (hN_ind : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N t ω : ℤ)) P)
    (hN_left : ∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | N t ω ≠ N s ω}) (𝓝[<] t) (𝓝 0))
    (hN_stay : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω = N t ω → N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω)
    (hN_one : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω - N t ω = 1 → N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω)
    (hN_two : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun δ ↦ P.real {ω | 2 ≤ N (t + δ) ω - N t ω}) 0 (Ici 0) 0)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (P.prod Q).real {z | t < interArrivalTime (timeChangedProcess N H) k z} =
      inverseSubordinatorLaplace H Q t (interactingSkellamTotalRate
        (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁)
        (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0) :=
  timeChanged_interArrivalTime_tail_eq_laplace
    (isHomogPoisson_interactingSkellam_jumpCount hproc
      (fun _ ht' ↦ measurable_eval_of_uncurry hmN ht') hN0
      (fun _ _ hs hst ↦ monoOn_ae_le hmono hs hst) hN_ind hN_left hN_stay hN_one hN_two)
    hlam_pos hmN hmono hrc hH hne k ht

/-- **Remark 4.1 (Volterra eigenfunction equation `(4.4)` for every $J_{f,k}$ of an
interacting Skellam jump counter)**. -/
theorem volterra_interactingSkellam_timeChanged_interArrivalTime_tail {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hlam_pos : 0 < interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
      (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0)
    {N : ℝ → Ω → ℕ} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    (hN_ind : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N t ω : ℤ)) P)
    (hN_left : ∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | N t ω ≠ N s ω}) (𝓝[<] t) (𝓝 0))
    (hN_stay : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω = N t ω → N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω)
    (hN_one : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω - N t ω = 1 → N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω)
    (hN_two : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun δ ↦ P.real {ω | 2 ≤ N (t + δ) ω - N t ω}) 0 (Ici 0) 0)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let barLam := interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
      (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}
    S 0 = 1 ∧
      b * (S t - 1) + ∫ s in Ioc 0 t, (S (t - s) - 1) * bernsteinTail 0 ν s =
        -barLam * ∫ s in Ioc 0 t, S s :=
  volterra_timeChanged_interArrivalTime_tail
    (isHomogPoisson_interactingSkellam_jumpCount hproc
      (fun _ ht' ↦ measurable_eval_of_uncurry hmN ht') hN0
      (fun _ _ hs hst ↦ monoOn_ae_le hmono hs hst) hN_ind hN_left hN_stay hN_one hN_two)
    hlam_pos hmN hmono hrc hH hne k ht

/-- **Remark 4.1 (locally-AC Caputo–Bernstein eigenfunction equation `(4.4)` for every
$J_{f,k}$ of an interacting Skellam jump counter)**. -/
theorem bernsteinCaputoDeriv_interactingSkellam_timeChanged_interArrivalTime_tail_of_ac
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hlam_pos : 0 < interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
      (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0)
    {N : ℝ → Ω → ℕ} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    (hN_ind : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N t ω : ℤ)) P)
    (hN_left : ∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | N t ω ≠ N s ω}) (𝓝[<] t) (𝓝 0))
    (hN_stay : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω = N t ω → N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω)
    (hN_one : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ δ ≥ 0, ∀ᵐ ω ∂P,
      N (t + δ) ω - N t ω = 1 → N₁ (t + δ) ω ≠ N₁ t ω ∨ N₂ (t + δ) ω ≠ N₂ t ω)
    (hN_two : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun δ ↦ P.real {ω | 2 ≤ N (t + δ) ω - N t ω}) 0 (Ici 0) 0)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (k : ℕ)
    {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ : ℝ ↦
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let barLam := interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
      (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}
    S 0 = 1 ∧ bernsteinCaputoDeriv 0 b ν S t = -barLam * S t :=
  bernsteinCaputoDeriv_timeChanged_interArrivalTime_tail_of_ac
    (isHomogPoisson_interactingSkellam_jumpCount hproc
      (fun _ ht' ↦ measurable_eval_of_uncurry hmN ht') hN0
      (fun _ _ hs hst ↦ monoOn_ae_le hmono hs hst) hN_ind hN_left hN_stay hN_one hN_two)
    hlam_pos hmN hmono hrc hH hne k hu_deriv hu'_cont hu'_int ht

/-- Concrete $8$-Poisson homogeneous interacting Skellam process `(N₁, N₂)` coupled with its
total jump-counting Poisson process `N`. -/
lemma exists_homog_interactingSkellam_coupled (n₁ n₂ : ℤ)
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hmu₁ : 0 ≤ mu₁) (hmu₂ : 0 ≤ mu₂)
    (hdelta₁ : 0 ≤ delta₁) (hdelta₂ : 0 ≤ delta₂) (heta₁₂ : 0 ≤ eta₁₂) (heta₂₁ : 0 ≤ eta₂₁) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (N₁ N₂ : ℝ → Ω → ℤ) (N : ℝ → Ω → ℕ),
      IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
        (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
        (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) ∧
      Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)) ∧
      IsNonhomogeneousPoissonProcess P N (fun _ ↦ interactingSkellamTotalRate
        (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁)
        (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0) ∧
      Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2) ∧
      (∀ ω, MonotoneOn (fun s ↦ N s ω) (Ici 0)) ∧
      (∀ ω, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω) ∧
      (∀ t ≥ 0, ∀ δ ≥ 0, ∀ ω, N (t + δ) ω = N t ω →
        N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω) := by
  have := isProbabilityMeasure_unitPoissonLaw
  let rates := interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
    (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁)
  have hr_nn : ∀ j : Fin 8, ∀ r ≥ 0, 0 ≤ rates j r := fun j r _ ↦ by
    rcases interactingSkellamRate_eq (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
      (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) r
      with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    fin_cases j <;> dsimp [rates] <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7] <;> positivity
  have hr_cont : ∀ j : Fin 8, ContinuousOn (rates j) (Ici 0) := interactingSkellamRate_continuousOn
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const
  have hr_int : ∀ j : Fin 8, ∀ t ≥ 0, IntegrableOn (rates j) (Ioc 0 t) :=
    fun j t _ ↦ integrableOn_Ioc_of_continuousOn_Ici (hr_cont j) t
  let Ω := Fin 8 → Measure (ℝ × ℝ); let P : Measure Ω := Measure.pi fun _ ↦ unitPoissonLaw
  let U : Fin 8 → Measure (ℝ × ℝ) → ℝ≥0 → ℕ := fun j x t ↦ unitPoissonTimeChange (rates j) t x
  let M : Fin 8 → ℝ → Ω → ℕ := fun j t ω ↦ unitPoissonTimeChange (rates j) t (ω j)
  have hM : ∀ j, IsNonhomogeneousPoissonProcess P (M j) (rates j) :=
    fun j ↦ isNonhomogeneousPoissonProcess_comp_eval hr_nn hr_int j
  have hind_M : iIndepFun (fun (j : Fin 8) ω (t : ℝ≥0) ↦ M j t ω) P :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp U fun j ↦ measurable_pi_iff.mpr fun t ↦
      (isNonhomogeneousPoissonProcess_unitPoissonTimeChange (hr_nn j)
        (hr_int j)).measurable_eval t.2
  let step : Fin 8 → Fin 2 → ℤ := fun j ↦
    ![(interactingSkellamStep j).1, (interactingSkellamStep j).2]
  obtain ⟨hmX, hX0, hiiX, hleftX, hjumpX, hstayX⟩ := infinitesimal_jumps_of_iIndepFun_poisson step
    ![n₁, n₂] (fun j h0 ↦ interactingSkellamStep_ne_zero j (Prod.ext (congrFun h0 0)
      (congrFun h0 1))) hr_nn hr_cont hM hind_M
  let N₁ : ℝ → Ω → ℤ := fun t ω ↦ n₁ + ∑ j : Fin 8, (M j t ω : ℤ) * (interactingSkellamStep j).1
  let N₂ : ℝ → Ω → ℤ := fun t ω ↦ n₂ + ∑ j : Fin 8, (M j t ω : ℤ) * (interactingSkellamStep j).2
  let N : ℝ → Ω → ℕ := fun t ω ↦ ∑ j : Fin 8, M j t ω
  let X : ℝ → Ω → Fin 2 → ℤ := fun t ω i ↦ (![n₁, n₂] : Fin 2 → ℤ) i +
    ∑ j : Fin 8, (M j t ω : ℤ) * step j i
  have hX_eq : ∀ t ω, X t ω 0 = N₁ t ω ∧ X t ω 1 = N₂ t ω := fun t ω ↦
    ⟨by simp [X, N₁, step], by simp [X, N₂, step]⟩
  have hmN₁₂ : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (fun ω ↦ (N₁ t ω, N₂ t ω)) := fun t ht ↦ by
    rw [show (fun ω ↦ (N₁ t ω, N₂ t ω)) = (fun v : Fin 2 → ℤ ↦ (v 0, v 1)) ∘ X t by
      ext ω <;> simp [(hX_eq t ω).1, (hX_eq t ω).2]]
    exact Measurable.of_discrete.comp (hmX ht)
  have hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) := by
    rw [isInteractingSkellamProcess_iff]
    refine ⟨inferInstance, fun t ht ↦ ⟨(hmN₁₂ ht).fst, (hmN₁₂ ht).snd⟩,
      hX0.mono fun ω hω ↦ ⟨(hX_eq 0 ω).1.symm.trans (congrFun hω 0),
        (hX_eq 0 ω).2.symm.trans (congrFun hω 1)⟩, fun k grid hmono ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ⟨fun j ↦ ?_, ?_⟩⟩
    · let ψ : (Fin 2 → ℤ) →+ ℤ × ℤ := ⟨⟨fun v ↦ (v 0, v 1), rfl⟩, fun _ _ ↦ rfl⟩
      exact ((hiiX.map' (f := ψ) Measurable.of_discrete) k grid hmono).congr fun i ↦
        Eventually.of_forall fun ω ↦ Prod.ext (by simp [ψ, N₁, step]) (by simp [ψ, N₂, step])
    · refine (hleftX ht).congr fun s ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
      simp only [mem_ofPred_eq, ne_eq, funext_iff, Fin.forall_fin_two, N₁, N₂, step,
        Matrix.cons_val_zero, Matrix.cons_val_one]; omega
    · let v : Fin 2 → ℤ := ![(interactingSkellamStep j).1, (interactingSkellamStep j).2]
      have hset : ∀ δ, {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
            N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2} =
          {ω | X (t + δ) ω - X t ω = v} := fun δ ↦ Set.ext fun ω ↦ by
        simp only [mem_ofPred_eq, funext_iff, Fin.forall_fin_two, Pi.sub_apply,
          (hX_eq _ ω).1, (hX_eq _ ω).2, v, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hrate : (∑ c : Fin 8, if step c = v then rates c t else 0) = rates j t := by
        rw [Finset.sum_eq_single j (fun c _ hcj ↦ ite_eq_right_iff.mpr fun hcv ↦ absurd
          (interactingSkellamStep_injective (Prod.ext (congrFun hcv 0) (congrFun hcv 1))) hcj)
          fun hj' ↦ absurd (Finset.mem_univ j) hj']
        exact ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0
      simpa only [hset, hrate] using hjumpX ht v fun h0 ↦
        interactingSkellamStep_ne_zero j (Prod.ext (congrFun h0 0) (congrFun h0 1))
    · have hset : ∀ δ, {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} =
          {ω | X (t + δ) ω = X t ω} := fun δ ↦ Set.ext fun ω ↦ by
        simp only [mem_ofPred_eq, funext_iff, Fin.forall_fin_two, (hX_eq _ ω).1, (hX_eq _ ω).2]
      simpa only [hset, interactingSkellamTotalRate_def] using hstayX ht
  have hsub := isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one
  have hM_mono : ∀ j ω, MonotoneOn (fun s ↦ M j s ω) (Ici 0) := fun j ω s hs t' ht' hst ↦ by
    dsimp only [M]; rw [unitPoissonTimeChange_def, unitPoissonTimeChange_def]
    exact Nat.floor_mono <| hsub.monotoneOn (ω j)
      (cumulativeRate_nonneg_of_nonnegOn (hr_nn j) le_rfl s)
      (cumulativeRate_nonneg_of_nonnegOn (hr_nn j) le_rfl t')
      (cumulativeRate_monoOn (hr_nn j) (hr_int j) hs ht' hst)
  have hsum_rate : (fun t ↦ ∑ j : Fin 8, rates j t) = fun _ ↦ interactingSkellamTotalRate
      (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁)
      (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0 := funext fun t ↦ by
    rcases interactingSkellamRate_eq (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
      (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) t
      with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rw [Fin.sum_univ_eight, interactingSkellamTotalRate_eq]
    dsimp only [rates]; rw [h0, h1, h2, h3, h4, h5, h6, h7]; ring
  have hN_pois : IsNonhomogeneousPoissonProcess P N (fun _ ↦ interactingSkellamTotalRate
      (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁)
      (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0) := by
    rw [← hsum_rate]; exact isNonhomogeneousPoissonProcess_sum_of_iIndepFun hr_nn hr_int hM hind_M
  have hrcN : ∀ ω, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω := fun ω x hx ↦ by
    filter_upwards [eventually_all.mpr fun j ↦
      eventually_eq_right_unitPoissonTimeChange (hr_nn j) (hr_cont j) (ω j) hx] with s hs
    exact Finset.sum_congr rfl fun j _ ↦ hs j
  refine ⟨Ω, inferInstance, P, N₁, N₂, N, hproc,
    measurable_uncurry_of_eventually_eq_right hmN₁₂ fun ω t ht ↦ ?_,
    hN_pois, measurable_uncurry_of_eventually_eq_right (fun _ ht ↦ hN_pois.measurable_eval ht) hrcN,
    fun ω s hs t' ht' hst ↦ Finset.sum_le_sum fun j _ ↦ hM_mono j ω hs ht' hst, hrcN,
    fun t ht δ hδ ω heq ↦ ?_⟩
  · filter_upwards [eventually_all.mpr fun j ↦
      eventually_eq_right_unitPoissonTimeChange (hr_nn j) (hr_cont j) (ω j) ht] with s hs
    exact Prod.ext (by simp [N₁, M, hs]) (by simp [N₂, M, hs])
  · have hM_le : ∀ j ∈ (Finset.univ : Finset (Fin 8)), M j t ω ≤ M j (t + δ) ω := fun j _ ↦
      hM_mono j ω ht (add_nonneg ht hδ) (le_add_of_nonneg_right hδ)
    have hM_eq := (Finset.sum_eq_sum_iff_of_le hM_le).mp heq.symm
    exact ⟨by simp [N₁, hM_eq], by simp [N₂, hM_eq]⟩

/-- **Concrete Remark 4.1 witnesses for interacting Skellam jump counters**: for any nonnegative
constant rates with positive total rate $\bar{\lambda} > 0$, constructs an $8$-Poisson coupled
`(N₁, N₂, N)` realizing an i.i.d. renewal sequence $(J_{f,k})_{k \in \mathbb{N}}$ solving both the
$\frac{1}{2}$-stable Volterra and unit-drift Caputo–Bernstein waiting-time equations `(4.4)` for
every $k \in \mathbb{N}$. -/
theorem exists_remark41_interactingSkellam_renewal_witnesses (n₁ n₂ : ℤ)
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hmu₁ : 0 ≤ mu₁) (hmu₂ : 0 ≤ mu₂)
    (hdelta₁ : 0 ≤ delta₁) (hdelta₂ : 0 ≤ delta₂) (heta₁₂ : 0 ≤ eta₁₂) (heta₂₁ : 0 ≤ eta₂₁)
    (hlam_pos : 0 < interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
      (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0) :
    let barLam := interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
      (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (N₁ N₂ : ℝ → Ω → ℤ) (N : ℝ → Ω → ℕ),
      IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
        (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
        (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) ∧
      IsNonhomogeneousPoissonProcess P N (fun _ ↦ barLam) ∧
      (∀ t ≥ 0, ∀ δ ≥ 0, ∀ ω, N (t + δ) ω = N t ω →
        N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω) ∧
      (let ν := alphaStableBernsteinMeasure (1 / 2)
       let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
       let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
         (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
       let Q := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
       let H : ℝ → Measure (ℝ × ℝ) → ℝ := fun r ω ↦ prmSubordinator Q₀ r ω + 0 * r
       iIndepFun (fun k z ↦ interArrivalTime (timeChangedProcess N H) k z) (P.prod Q) ∧
         (∀ k : ℕ, IdentDistrib (interArrivalTime (timeChangedProcess N H) k)
           (interArrivalTime (timeChangedProcess N H) 0) (P.prod Q) (P.prod Q)) ∧
         ∀ (k : ℕ) {t : ℝ}, 0 ≤ t →
           let S : ℝ → ℝ := fun τ ↦
             (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}
           S 0 = 1 ∧
             ∫ s in Ioc 0 t, (S (t - s) - 1) *
                 (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
               -barLam * ∫ s in Ioc 0 t, S s) ∧
      (let Q : Measure ℝ := expMeasure 1
       let H : ℝ → ℝ → ℝ := fun s _ ↦ s
       iIndepFun (fun k z ↦ interArrivalTime (timeChangedProcess N H) k z) (P.prod Q) ∧
         (∀ k : ℕ, IdentDistrib (interArrivalTime (timeChangedProcess N H) k)
           (interArrivalTime (timeChangedProcess N H) 0) (P.prod Q) (P.prod Q)) ∧
         ∀ (k : ℕ) {t : ℝ}, 0 < t →
           let S : ℝ → ℝ := fun τ ↦
             (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}
           S 0 = 1 ∧ S t = Real.exp (-barLam * t) ∧
             bernsteinCaputoDeriv 0 1 0 S t = -barLam * S t) := by
  intro barLam
  obtain ⟨Ω, _, P, N₁, N₂, N, hproc, _, hN_pois, hmN, hmono, hrc, hstay⟩ :=
    exists_homog_interactingSkellam_coupled n₁ n₂ hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂
      heta₂₁
  have := hN_pois.isProbabilityMeasure
  refine ⟨Ω, inferInstance, P, N₁, N₂, N, hproc, hN_pois, hstay, ?_, ?_⟩
  · obtain ⟨hH, htop, _, _, _⟩ := exists_hasBernsteinSubordinatorLaw_half_stable_volterra
    refine ⟨iIndepFun_interArrivalTime_timeChanged hN_pois hlam_pos
        (ae_of_all _ hmono) (ae_of_all _ hrc) hH (Or.inr htop),
      fun k ↦ identDistrib_interArrivalTime_timeChanged hN_pois hlam_pos
        (ae_of_all _ hmono) (ae_of_all _ hrc) hH (Or.inr htop) k, fun k t ht ↦ ?_⟩
    have hv := volterra_timeChanged_interArrivalTime_tail hN_pois hlam_pos hmN
      (ae_of_all _ hmono) (ae_of_all _ hrc) hH (Or.inr htop) k ht
    dsimp only at hv ⊢; rw [zero_mul, zero_add] at hv
    exact ⟨hv.1, (integral_halfStable_tail_eq _ t).trans hv.2⟩
  · have := isProbabilityMeasure_expMeasure one_pos
    let Q : Measure ℝ := expMeasure 1
    let H : ℝ → ℝ → ℝ := fun s _ ↦ s
    have hH : HasBernsteinSubordinatorLaw Q H 1 0 := hasBernsteinSubordinatorLaw_driftOne_id
    refine ⟨iIndepFun_interArrivalTime_timeChanged hN_pois hlam_pos
        (ae_of_all _ hmono) (ae_of_all _ hrc) hH (Or.inl one_pos),
      fun k ↦ identDistrib_interArrivalTime_timeChanged hN_pois hlam_pos
        (ae_of_all _ hmono) (ae_of_all _ hrc) hH (Or.inl one_pos) k, fun k t ht ↦ ?_⟩
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | τ < interArrivalTime (timeChangedProcess N H) k z}
    have hS : Set.EqOn S (fun τ ↦ Real.exp (-barLam * τ)) (Ici 0) := fun r (hr : 0 ≤ r) ↦ by
      have h1 := timeChanged_interArrivalTime_tail_eq_laplace hN_pois hlam_pos hmN
        (ae_of_all _ hmono) (ae_of_all _ hrc) hH (Or.inl one_pos) k hr
      rw [inverseSubordinatorLaplace_def] at h1
      simp_rw [show ∀ z, inverseSubordinator H r z = r from fun z ↦ inverseSubordinator_id hr z]
        at h1
      simpa [S, integral_const, probReal_univ] using h1
    have hcap := bernsteinCaputoDeriv_timeChanged_interArrivalTime_tail_of_ac hN_pois hlam_pos hmN
      (ae_of_all _ hmono) (ae_of_all _ hrc) hH (Or.inl one_pos) k
      (u' := fun r ↦ -barLam * Real.exp (-barLam * r))
      (fun r hr ↦ ((((hasDerivAt_id' r).const_mul (-barLam)).exp).congr_deriv
        (by ring)).congr_of_eventuallyEq (hS.eventuallyEq_of_mem (Ici_mem_nhds hr)))
      (by fun_prop)
      (fun T _ ↦ (Continuous.continuousOn (by fun_prop :
        Continuous fun r : ℝ ↦ -barLam * Real.exp (-barLam * r))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) ht
    exact ⟨hcap.1, hS ht.le, hcap.2⟩

end InteractingSkellamRenewal

end Papers.arxiv_2510_12531
