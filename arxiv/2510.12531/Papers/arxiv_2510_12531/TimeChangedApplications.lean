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

public import Papers.arxiv_2510_12531.BirthDeathMigration
public import Papers.arxiv_2510_12531.InteractingSkellam
public import Papers.arxiv_2510_12531.TimeChanged
public import Papers.arxiv_2510_12531.TimeChangedGeneral
public import Papers.arxiv_2510_12531.TimeChangedRenewal

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2510_12531.FiniteJumpProcesses
import Papers.arxiv_2510_12531.InteractingSkellamRenewal
import Papers.arxiv_2510_12531.TimeChangedPair
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Time-Changed Interacting Skellam, BDM, and Waiting-Time Applications

Formalizes Section 4 (`CinqueOrsingher_InteractingPointProcesses_03.tex`, lines 898–918) of Cinque
and Orsingher (*Interacting point processes*, `arXiv:2510.12531v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- **Corollary 4.1 (i)** (lines 900–911): time-changed homogeneous two-group interacting Skellam
  processes solve the Volterra and pointwise Caputo–Bernstein state equations `(2.2)` for all
  killing rates $a \ge 0$, in unconditional Volterra, locally-AC Caputo–Bernstein, and
  Laplace-uniqueness forms, with unkilled and killed concrete witnesses.
- **Corollary 4.1 (ii)** (lines 900–911): time-changed homogeneous two-population BDM processes
  solve the Volterra and pointwise Caputo–Bernstein state equations `(3.2)` for all killing rates
  $a \ge 0$, in unconditional Volterra, locally-AC Caputo–Bernstein, and Laplace-uniqueness forms,
  with unkilled and killed concrete witnesses.
- **Remark 4.1** (lines 913–917): waiting-time survival distribution
  $P\{J_f > t\} = \tilde{l}(t, \bar{\lambda})$ and `(4.4)` eigenfunction equations for
  `firstJumpTime` across all killing rates $a \ge 0$ (with unkilled and killed witnesses),
  together with equivalence to `interArrivalTime ... 0` when $a = 0$. (Full i.i.d. renewal
  sequences $(J_{f,k})_{k \in \mathbb{N}}$ are formalized in `TimeChangedRenewal` and
  `InteractingSkellamRenewal`.)
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

private lemma killedHalfStable_subordinator_setup {a : ℝ} (ha : 0 < a) :
    let ν := alphaStableBernsteinMeasure (1 / 2)
    let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
    ∀ [SigmaFinite Q₀],
      let P₀ := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
      let Q := P₀.prod (expMeasure a)
      let H : ℝ → Measure (ℝ × ℝ) × ℝ → ℝ := fun r z ↦ prmSubordinator Q₀ r z.1 + 0 * r
      HasBernsteinSubordinatorLaw Q H 0 ν ∧ ν (Ioi 0) = ⊤ ∧
        HasLaw (Prod.snd : Measure (ℝ × ℝ) × ℝ → ℝ) (expMeasure a) Q ∧
        (∀ r ≥ 0, IndepFun (inverseSubordinator H r) Prod.snd Q) := by
  intro ν Q₀ _ P₀ Q H
  obtain ⟨hH₀, htop, _, _, _⟩ := exists_hasBernsteinSubordinatorLaw_half_stable_volterra
  have := hH₀.1.isLevyProcess.isProbabilityMeasure
  have := isProbabilityMeasure_expMeasure ha
  refine ⟨hasBernsteinSubordinatorLaw_prod_fst (R := expMeasure a) hH₀, htop,
    hasLaw_prod_expMeasure_snd (P := P₀) ha, fun r _ ↦ ?_⟩
  refine (hH₀.1.indepFun_inverseSubordinator_prod_snd (Q := expMeasure a) r).congr
    (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
  dsimp only [inverseSubordinator_apply, H]

/-! ### 1. Corollary 4.1 (i): Time-Changed Interacting Skellam Processes -/

section Corollary41_Skellam

/-- Homogeneous right-hand side of the Kolmogorov forward state equation `(2.2)` for a
two-group interacting Skellam-type vector process. -/
@[expose]
def interactingSkellamStateRHS (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ)
    (p : ℝ → ℤ → ℤ → ℝ) (t : ℝ) (h k : ℤ) : ℝ :=
  -(interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
      (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) t) * p t h k +
    lam₁ * lam₂ * p t (h - 1) (k - 1) + mu₁ * mu₂ * p t (h + 1) (k + 1) +
    lam₁ * delta₂ * p t (h - 1) k + delta₁ * lam₂ * p t h (k - 1) +
    mu₁ * delta₂ * p t (h + 1) k + delta₁ * mu₂ * p t h (k + 1) +
    (lam₁ * mu₂ + eta₂₁) * p t (h - 1) (k + 1) +
    (mu₁ * lam₂ + eta₁₂) * p t (h + 1) (k - 1)

/-- Definitional unfolding of `interactingSkellamStateRHS`. -/
lemma interactingSkellamStateRHS_def (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ)
    (p : ℝ → ℤ → ℤ → ℝ) (t : ℝ) (h k : ℤ) :
    interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ p t h k =
      -(interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) t) * p t h k +
        lam₁ * lam₂ * p t (h - 1) (k - 1) + mu₁ * mu₂ * p t (h + 1) (k + 1) +
        lam₁ * delta₂ * p t (h - 1) k + delta₁ * lam₂ * p t h (k - 1) +
        mu₁ * delta₂ * p t (h + 1) k + delta₁ * mu₂ * p t h (k + 1) +
        (lam₁ * mu₂ + eta₂₁) * p t (h - 1) (k + 1) +
        (mu₁ * lam₂ + eta₁₂) * p t (h + 1) (k - 1) := rfl

private def skellamStencilCoeff (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ)
    (j : Fin 9) (_ : ℤ × ℤ) : ℝ :=
  ![-(interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
        (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0),
    lam₁ * lam₂, mu₁ * mu₂, lam₁ * delta₂, delta₁ * lam₂,
    mu₁ * delta₂, delta₁ * mu₂, lam₁ * mu₂ + eta₂₁, mu₁ * lam₂ + eta₁₂] j

private def skellamStencilShift (j : Fin 9) (x : ℤ × ℤ) : ℤ × ℤ :=
  ![x, (x.1 - 1, x.2 - 1), (x.1 + 1, x.2 + 1), (x.1 - 1, x.2), (x.1, x.2 - 1),
    (x.1 + 1, x.2), (x.1, x.2 + 1), (x.1 - 1, x.2 + 1), (x.1 + 1, x.2 - 1)] j

private lemma interactingSkellamStateRHS_eq_finiteStencilOp
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ) (u : ℝ → ℤ → ℤ → ℝ) (t : ℝ)
    (x : ℤ × ℤ) :
    finiteStencilOp Finset.univ
        (skellamStencilCoeff lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
        skellamStencilShift (fun τ m ↦ u τ m.1 m.2) t x =
      interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ u t x.1 x.2 := by
  simp only [finiteStencilOp_def, skellamStencilCoeff, skellamStencilShift, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero,
    interactingSkellamStateRHS_def, interactingSkellamTotalRate_eq]; ring

private lemma interactingSkellam_prob_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁)) (h k : ℤ) :
    P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = if h = n₁ ∧ k = n₂ then 1 else 0 := by
  rcases (isInteractingSkellamProcess_iff ..).mp hproc with ⟨hP, _, h0, _, _, _⟩
  have hae : ({ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} : Set Ω) =ᵐ[P] {ω | h = n₁ ∧ k = n₂} := by
    filter_upwards [h0] with ω hω; simp [hω.1, hω.2, eq_comm]
  rw [measureReal_congr hae]; by_cases hm : h = n₁ ∧ k = n₂ <;> simp [hm]

private lemma interactingSkellam_hasDerivAt_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁)) (h k : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun τ ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k})
      (interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁
        (fun τ a b ↦ P.real {ω | N₁ τ ω = a ∧ N₂ τ ω = b}) x h k) x :=
  hasDerivAt_interactingSkellam_pmf hproc continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    h k hx

private lemma interactingSkellam_stencil_conds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁)) :
    (∀ u t x, finiteStencilOp Finset.univ
        (skellamStencilCoeff lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
        skellamStencilShift (fun τ m ↦ u τ m.1 m.2) t x =
      interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ u t x.1 x.2) ∧
    (∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = if h = n₁ ∧ k = n₂ then 1 else 0) ∧
    (∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁
        (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0) ∧
    (∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁
        (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x) :=
  ⟨interactingSkellamStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁,
   interactingSkellam_prob_zero hproc,
   fun h' k' ↦ hasDerivWithinAt_interactingSkellam_pmf hproc h' k' le_rfl,
   fun h' k' _ hx ↦ interactingSkellam_hasDerivAt_const hproc h' k' hx⟩

/-- **Corollary 4.1 (i) (unconditional Volterra form)**: for a homogeneous
`IsInteractingSkellamProcess`, the subordinated PMF $p^f_{h,k}(t)$ solves the Volterra form of
`(2.2)` for all $t \ge 0$ and $h, k \in \mathbb{Z}$. -/
theorem volterra_interactingSkellam_timeChanged {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (h k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      b * (pf t h k - pf 0 h k) +
          ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) * bernsteinTail 0 ν s =
        ∫ s in Ioc 0 t,
          interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf s h k := by
  have := (isInteractingSkellamProcess_iff ..).mp hproc |>.1
  obtain ⟨h1, h2, h3, h4⟩ := interactingSkellam_stencil_conds hproc
  exact volterra_pair_of_finiteStencil hH hne hmN
    (q := fun m : ℤ × ℤ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0) h1 h2 h3 h4 h k ht

/-- **Corollary 4.1 (i) (unconditional Volterra form, general $a \ge 0$)**: for a homogeneous
`IsInteractingSkellamProcess`, the subordinated PMF $p^f_{h,k}(t)$ solves the Volterra form of
`(2.2)` for all $a \ge 0$, $t \ge 0$, and $h, k \in \mathbb{Z}$. -/
theorem volterra_interactingSkellam_timeChanged_general {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    (h k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      b * (pf t h k - pf 0 h k) +
          ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) * bernsteinTail a ν s =
        ∫ s in Ioc 0 t,
          interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf s h k := by
  have := (isInteractingSkellamProcess_iff ..).mp hproc |>.1
  obtain ⟨h1, h2, h3, h4⟩ := interactingSkellam_stencil_conds hproc
  exact volterra_pair_of_finiteStencil_general ha hH hne hζ hind hmN
    (q := fun m : ℤ × ℤ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0) h1 h2 h3 h4 h k ht

/-- **Corollary 4.1 (i) (pointwise Caputo–Bernstein form `(2.2)`)**: under regularity of
$t \mapsto p^f_{h,k}(t)$, $\mathcal{D}_t^f p^f_{h,k}(t)$ equals `(2.2)` for all $t > 0$. -/
theorem bernsteinCaputoDeriv_interactingSkellam_timeChanged {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    (h k : ℤ)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ h k) t =
        interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf t h k := by
  have := (isInteractingSkellamProcess_iff ..).mp hproc |>.1
  obtain ⟨h1, h2, h3, h4⟩ := interactingSkellam_stencil_conds hproc
  exact bernsteinCaputoDeriv_pair_of_finiteStencil hH hne hs₀ hmN
    (q := fun m : ℤ × ℤ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0) h1 h2 h3 h4
    h k hu_diff hu'_int hD_cont ht

/-- **Corollary 4.1 (i) (locally-AC Caputo–Bernstein form `(2.2)`, $a = 0$)**: removes `hs₀`,
global exponential integrability on $(0, \infty)$, and `hD_cont`. -/
theorem bernsteinCaputoDeriv_interactingSkellam_timeChanged_of_ac {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (h k : ℤ) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ h k) t =
        interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf t h k := by
  have := (isInteractingSkellamProcess_iff ..).mp hproc |>.1
  obtain ⟨h1, h2, h3, h4⟩ := interactingSkellam_stencil_conds hproc
  exact bernsteinCaputoDeriv_pair_of_finiteStencil_of_ac hH hne hmN
    (q := fun m : ℤ × ℤ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0) h1 h2 h3 h4
    h k hu_deriv hu'_cont hu'_int ht

/-- **Corollary 4.1 (i) (locally-AC Caputo–Bernstein form `(2.2)`, general $a \ge 0$)**: removes
`hs₀`, global exponential integrability on $(0, \infty)$, and `hD_cont`. -/
theorem bernsteinCaputoDeriv_interactingSkellam_timeChanged_general_of_ac {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    (h k : ℤ) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ h k) t =
        interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf t h k := by
  have := (isInteractingSkellamProcess_iff ..).mp hproc |>.1
  obtain ⟨h1, h2, h3, h4⟩ := interactingSkellam_stencil_conds hproc
  exact bernsteinCaputoDeriv_pair_of_finiteStencil_general_of_ac ha hH hne hζ hind hmN
    (q := fun m : ℤ × ℤ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0) h1 h2 h3 h4
    h k hu_deriv hu'_cont hu'_int ht

/-- **Corollary 4.1 (i) (Laplace-uniqueness Caputo–Bernstein form `(2.2)`, general $a \ge 0$)**. -/
theorem bernsteinCaputoDeriv_interactingSkellam_timeChanged_general {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {a b s₀ : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    (h k : ℤ)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv a b ν (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ h k) t =
        interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf t h k := by
  have := (isInteractingSkellamProcess_iff ..).mp hproc |>.1
  obtain ⟨h1, h2, h3, h4⟩ := interactingSkellam_stencil_conds hproc
  exact bernsteinCaputoDeriv_pair_of_finiteStencil_general ha hH hne hs₀ hζ hind hmN
    (q := fun m : ℤ × ℤ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0) h1 h2 h3 h4
    h k hu_diff hu'_int hD_cont ht

/-- **Concrete Corollary 4.1 (i) witnesses**: for any nonnegative constant rates and initial
state $(n_1, n_2) \in \mathbb{Z}^2$, constructs an explicit $8$-Poisson homogeneous
`IsInteractingSkellamProcess` `(N₁, N₂)` satisfying BOTH the $\frac{1}{2}$-stable Volterra
state equation and the positive unit-drift Caputo–Bernstein state equation `(2.2)`. -/
theorem exists_interactingSkellam_timeChanged_witnesses (n₁ n₂ : ℤ)
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hmu₁ : 0 ≤ mu₁) (hmu₂ : 0 ≤ mu₂)
    (hdelta₁ : 0 ≤ delta₁) (hdelta₂ : 0 ≤ delta₂) (heta₁₂ : 0 ≤ eta₁₂) (heta₂₁ : 0 ≤ eta₂₁) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℤ),
      IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
        (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
        (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) ∧
      (let ν := alphaStableBernsteinMeasure (1 / 2)
       let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
       let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
         (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
       let Q := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
       let H : ℝ → Measure (ℝ × ℝ) → ℝ := fun r ω ↦ prmSubordinator Q₀ r ω + 0 * r
       ∀ (h k : ℤ) {t : ℝ}, 0 ≤ t →
         let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
         pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
           ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) *
               (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
             ∫ s in Ioc 0 t,
               interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf s h k) ∧
      (let Q : Measure ℝ := expMeasure 1
       let H : ℝ → ℝ → ℝ := fun s _ ↦ s
       ∀ (h k : ℤ) {t : ℝ}, 0 < t →
         let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
         pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
           bernsteinCaputoDeriv 0 1 0 (fun τ ↦ pf τ h k) t =
             interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf t h k) := by
  obtain ⟨Ω, _, P, N₁, N₂, _, hproc, hmN, _⟩ := exists_homog_interactingSkellam_coupled n₁ n₂
    hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁
  have := (isInteractingSkellamProcess_iff ..).mp hproc |>.1
  refine ⟨Ω, inferInstance, P, N₁, N₂, hproc, ?_, ?_⟩
  · obtain ⟨hH, htop, _, _, _⟩ := exists_hasBernsteinSubordinatorLaw_half_stable_volterra
    intro ν Q₀ instQ₀ Q H h k t ht
    have hv := volterra_interactingSkellam_timeChanged hproc hmN hH (Or.inr htop) h k ht
    dsimp only at hv ⊢; rw [zero_mul, zero_add] at hv
    exact ⟨hv.1, (integral_halfStable_tail_eq _ t).trans hv.2⟩
  · intro Q H h k t ht
    obtain ⟨h1, h2, h3, h4⟩ := interactingSkellam_stencil_conds hproc
    exact driftOne_caputo_pair_of_finiteStencil hmN
      (q := fun m : ℤ × ℤ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0) h1 h2 h3 h4 h k ht

/-- **Concrete killed Corollary 4.1 (i) witnesses ($a > 0$)**: constructs an explicit $8$-Poisson
homogeneous `IsInteractingSkellamProcess` `(N₁, N₂)` satisfying BOTH the killed $\frac{1}{2}$-stable
Volterra state equation and the killed unit-drift Caputo–Bernstein state equation `(2.2)`. -/
theorem exists_interactingSkellam_timeChanged_killed_witnesses (n₁ n₂ : ℤ)
    {a : ℝ} (ha : 0 < a) {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hmu₁ : 0 ≤ mu₁) (hmu₂ : 0 ≤ mu₂)
    (hdelta₁ : 0 ≤ delta₁) (hdelta₂ : 0 ≤ delta₂) (heta₁₂ : 0 ≤ eta₁₂) (heta₂₁ : 0 ≤ eta₂₁) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℤ),
      IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
        (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
        (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) ∧
      (let ν := alphaStableBernsteinMeasure (1 / 2)
       let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
       let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
         (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
       let P₀ := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
       let Q := P₀.prod (expMeasure a)
       let H : ℝ → Measure (ℝ × ℝ) × ℝ → ℝ := fun r z ↦ prmSubordinator Q₀ r z.1 + 0 * r
       ∀ (h k : ℤ) {t : ℝ}, 0 ≤ t →
         let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H Prod.snd τ z = h' ∧
             bernsteinTimeChangedProcess a N₂ H Prod.snd τ z = k'}
         pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
           ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) *
               (a + s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
             ∫ s in Ioc 0 t,
               interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf s h k) ∧
      (let Q : Measure ℝ := expMeasure a
       let H : ℝ → ℝ → ℝ := fun s _ ↦ s
       ∀ (h k : ℤ) {t : ℝ}, 0 < t →
         let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H id τ z = h' ∧
             bernsteinTimeChangedProcess a N₂ H id τ z = k'}
         pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
           bernsteinCaputoDeriv a 1 0 (fun τ ↦ pf τ h k) t =
             interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf t h k) := by
  obtain ⟨Ω, _, P, N₁, N₂, _, hproc, hmN, _⟩ := exists_homog_interactingSkellam_coupled n₁ n₂
    hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁
  have := (isInteractingSkellamProcess_iff ..).mp hproc |>.1
  refine ⟨Ω, inferInstance, P, N₁, N₂, hproc, ?_, ?_⟩
  · intro ν Q₀ instQ₀ P₀ Q H h k t ht
    obtain ⟨hH, htop, hζ, hind⟩ := killedHalfStable_subordinator_setup ha
    have hv := volterra_interactingSkellam_timeChanged_general hproc hmN ha.le hH (Or.inr htop)
      (Or.inr hζ) (Or.inr hind) h k ht
    dsimp only at hv ⊢; rw [zero_mul, zero_add] at hv
    exact ⟨hv.1, (integral_killedHalfStable_tail_eq a _ t).trans hv.2⟩
  · intro Q H h k t ht
    obtain ⟨h1, h2, h3, h4⟩ := interactingSkellam_stencil_conds hproc
    exact killedDriftOne_caputo_pair_of_finiteStencil ha hmN
      (q := fun m : ℤ × ℤ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0) h1 h2 h3 h4 h k ht

end Corollary41_Skellam

/-! ### 2. Corollary 4.1 (ii): Time-Changed Birth-Death-Migration Processes -/

section Corollary41_BDM

private def bdmStencilCoeff (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) (j : Fin 7) (x : ℕ × ℕ) : ℝ :=
  ![-((lam₁ + mu₁ + eta₁) * (x.1 : ℝ) + (lam₂ + mu₂ + eta₂) * (x.2 : ℝ)),
    if x.1 = 0 then 0 else lam₁ * ((x.1 - 1 : ℕ) : ℝ),
    if x.2 = 0 then 0 else lam₂ * ((x.2 - 1 : ℕ) : ℝ),
    mu₁ * ((x.1 + 1 : ℕ) : ℝ), mu₂ * ((x.2 + 1 : ℕ) : ℝ),
    if x.2 = 0 then 0 else eta₁ * ((x.1 + 1 : ℕ) : ℝ),
    if x.1 = 0 then 0 else eta₂ * ((x.2 + 1 : ℕ) : ℝ)] j

private def bdmStencilShift (j : Fin 7) (x : ℕ × ℕ) : ℕ × ℕ :=
  ![x, (x.1 - 1, x.2), (x.1, x.2 - 1), (x.1 + 1, x.2), (x.1, x.2 + 1),
    (x.1 + 1, x.2 - 1), (x.1 - 1, x.2 + 1)] j

private lemma bdmStateRHS_eq_finiteStencilOp (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ)
    (u : ℝ → ℕ → ℕ → ℝ) (t : ℝ) (x : ℕ × ℕ) :
    finiteStencilOp Finset.univ (bdmStencilCoeff lam₁ lam₂ mu₁ mu₂ eta₁ eta₂) bdmStencilShift
        (fun τ m ↦ u τ m.1 m.2) t x =
      bdmStateRHS (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
        (fun _ ↦ eta₁) (fun _ ↦ eta₂) u t x.1 x.2 := by
  simp only [finiteStencilOp_def, bdmStencilCoeff, bdmStencilShift, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, bdmStateRHS_def]
  split_ifs <;> ring

/-- **Corollary 4.1 (ii) (unconditional Volterra form)**: for a homogeneous BDM process, the
subordinated PMF $p^f_{h,k}(t)$ solves the Volterra form of `(3.2)` for all $t \ge 0$. -/
theorem volterra_bdm_timeChanged {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (h k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      b * (pf t h k - pf 0 h k) +
          ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) * bernsteinTail 0 ν s =
        ∫ s in Ioc 0 t, bdmStateRHS (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
          (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂) pf s h k := by
  have := hP.isProbabilityMeasure
  exact volterra_pair_of_finiteStencil hH hne hmN
    (q := fun m : ℕ × ℕ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0)
    (bdmStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    hP.prob_zero (fun h' k' ↦ hP.hasDerivWithinAt_prob h' k' le_rfl)
    (fun h' k' _ hx ↦ hP.hasDerivAt_prob h' k' hx) h k ht

/-- **Corollary 4.1 (ii) (unconditional Volterra form, general $a \ge 0$)**: for a homogeneous BDM
process, the subordinated PMF $p^f_{h,k}(t)$ solves the Volterra form of `(3.2)` for all
$a \ge 0$, $t \ge 0$, and $h, k \in \mathbb{N}$. -/
theorem volterra_bdm_timeChanged_general {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    (h k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      b * (pf t h k - pf 0 h k) +
          ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) * bernsteinTail a ν s =
        ∫ s in Ioc 0 t, bdmStateRHS (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
          (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂) pf s h k := by
  have := hP.isProbabilityMeasure
  exact volterra_pair_of_finiteStencil_general ha hH hne hζ hind hmN
    (q := fun m : ℕ × ℕ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0)
    (bdmStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    hP.prob_zero (fun h' k' ↦ hP.hasDerivWithinAt_prob h' k' le_rfl)
    (fun h' k' _ hx ↦ hP.hasDerivAt_prob h' k' hx) h k ht

/-- **Corollary 4.1 (ii) (pointwise Caputo–Bernstein form `(3.2)`)**: under regularity of
$t \mapsto p^f_{h,k}(t)$, $\mathcal{D}_t^f p^f_{h,k}(t)$ equals `bdmStateRHS` `(3.2)`. -/
theorem bernsteinCaputoDeriv_bdm_timeChanged {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    (h k : ℕ)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ h k) t =
        bdmStateRHS (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ eta₁) (fun _ ↦ eta₂) pf t h k := by
  have := hP.isProbabilityMeasure
  exact bernsteinCaputoDeriv_pair_of_finiteStencil hH hne hs₀ hmN
    (q := fun m : ℕ × ℕ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0)
    (bdmStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    hP.prob_zero (fun h' k' ↦ hP.hasDerivWithinAt_prob h' k' le_rfl)
    (fun h' k' _ hx ↦ hP.hasDerivAt_prob h' k' hx) h k hu_diff hu'_int hD_cont ht

/-- **Corollary 4.1 (ii) (locally-AC Caputo–Bernstein form `(3.2)`, $a = 0$)**: removes `hs₀`,
global exponential integrability on $(0, \infty)$, and `hD_cont`. -/
theorem bernsteinCaputoDeriv_bdm_timeChanged_of_ac {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (h k : ℕ) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ h k) t =
        bdmStateRHS (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ eta₁) (fun _ ↦ eta₂) pf t h k := by
  have := hP.isProbabilityMeasure
  exact bernsteinCaputoDeriv_pair_of_finiteStencil_of_ac hH hne hmN
    (q := fun m : ℕ × ℕ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0)
    (bdmStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    hP.prob_zero (fun h' k' ↦ hP.hasDerivWithinAt_prob h' k' le_rfl)
    (fun h' k' _ hx ↦ hP.hasDerivAt_prob h' k' hx) h k hu_deriv hu'_cont hu'_int ht

/-- **Corollary 4.1 (ii) (locally-AC Caputo–Bernstein form `(3.2)`, general $a \ge 0$)**: removes
`hs₀`, global exponential integrability on $(0, \infty)$, and `hD_cont`. -/
theorem bernsteinCaputoDeriv_bdm_timeChanged_general_of_ac {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    (h k : ℕ) {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ h k) t = bdmStateRHS (fun _ ↦ lam₁)
        (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂) pf t h k := by
  have := hP.isProbabilityMeasure
  exact bernsteinCaputoDeriv_pair_of_finiteStencil_general_of_ac ha hH hne hζ hind hmN
    (q := fun m : ℕ × ℕ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0)
    (bdmStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    hP.prob_zero (fun h' k' ↦ hP.hasDerivWithinAt_prob h' k' le_rfl)
    (fun h' k' _ hx ↦ hP.hasDerivAt_prob h' k' hx) h k hu_deriv hu'_cont hu'_int ht

/-- **Corollary 4.1 (ii) (Laplace-uniqueness Caputo–Bernstein form `(3.2)`, general
$a \ge 0$)**. -/
theorem bernsteinCaputoDeriv_bdm_timeChanged_general {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {a b s₀ : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    (h k : ℕ)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv a b ν (fun τ ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦ (P.prod Q).real
      {z | bernsteinTimeChangedProcess a N₁ H ζ τ z = h' ∧
        bernsteinTimeChangedProcess a N₂ H ζ τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      bernsteinCaputoDeriv a b ν (fun τ ↦ pf τ h k) t = bdmStateRHS (fun _ ↦ lam₁)
        (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂) pf t h k := by
  have := hP.isProbabilityMeasure
  exact bernsteinCaputoDeriv_pair_of_finiteStencil_general ha hH hne hs₀ hζ hind hmN
    (q := fun m : ℕ × ℕ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0)
    (bdmStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    hP.prob_zero (fun h' k' ↦ hP.hasDerivWithinAt_prob h' k' le_rfl)
    (fun h' k' _ hx ↦ hP.hasDerivAt_prob h' k' hx) h k hu_diff hu'_int hD_cont ht

private lemma exists_pureDeath_bdm_jointMeas {r : ℝ} (hr : 0 < r) :
    IsBirthDeathMigrationProcess (expMeasure r) (fun τ x ↦ if τ < x then 1 else 0)
        (fun _ _ ↦ 0) 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      Measurable (fun p : ℝ × ℝ ↦ (if max p.1 0 < p.2 then 1 else 0, (0 : ℕ))) := by
  let P : Measure ℝ := expMeasure r
  let N₁ : ℝ → ℝ → ℕ := fun τ x ↦ if τ < x then 1 else 0
  let N₂ : ℝ → ℝ → ℕ := fun _ _ ↦ 0
  have := isProbabilityMeasure_expMeasure hr
  have hprob_val : ∀ (h k : ℕ) {τ : ℝ}, 0 ≤ τ → P.real {x | N₁ τ x = h ∧ N₂ τ x = k} =
      if k = 0 then (if h = 0 then 1 - Real.exp (-(r * τ)) else
        if h = 1 then Real.exp (-(r * τ)) else 0) else 0 := by
    intro h k τ hτ; rcases k with _ | m
    · rcases h with _ | _ | m
      · rw [show {x : ℝ | N₁ τ x = 0 ∧ N₂ τ x = 0} = (Ioi τ)ᶜ by ext x; simp [N₁, N₂],
          measureReal_compl measurableSet_Ioi, probReal_univ,
          TauCeti.Probability.measureReal_Ioi_expMeasure hr τ]; simp [hτ]
      · rw [show {x : ℝ | N₁ τ x = 0 + 1 ∧ N₂ τ x = 0} = Ioi τ by ext x; simp [N₁, N₂],
          TauCeti.Probability.measureReal_Ioi_expMeasure hr τ]; simp [hτ]
      · rw [show {x : ℝ | N₁ τ x = m + 1 + 1 ∧ N₂ τ x = 0} = ∅ by
          ext x; by_cases hx : τ < x <;> simp [N₁, N₂, hx], measureReal_empty]; simp
    · rw [show {x : ℝ | N₁ τ x = h ∧ N₂ τ x = m + 1} = ∅ by ext x; simp [N₂],
        measureReal_empty]; simp
  have hP : IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [isBirthDeathMigrationProcess_iff]
    refine ⟨inferInstance, fun t _ ↦ ⟨Measurable.ite measurableSet_Ioi measurable_const
        measurable_const, measurable_const⟩,
      by filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx; simp [N₁, N₂, hx],
      fun h k t ht ↦ ?_⟩
    have hd_base : HasDerivWithinAt (fun τ ↦ if k = 0 then (if h = 0 then 1 - Real.exp (-(r * τ))
          else if h = 1 then Real.exp (-(r * τ)) else 0) else 0)
        (bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun τ h' k' ↦ P.real {x | N₁ τ x = h' ∧ N₂ τ x = k'}) t h k) (Ici 0) t := by
      rw [bdmStateRHS_def]; rcases k with _ | m
      · rcases h with _ | _ | m
        · have hd : HasDerivAt (fun τ ↦ 1 - Real.exp (-r * τ)) (r * Real.exp (-r * t)) t :=
            ((hasDerivAt_const t (1 : ℝ)).sub
              ((hasDerivAt_id' t).const_mul (-r)).exp).congr_deriv (by ring)
          simpa [neg_mul, hprob_val 1 0 ht] using hd.hasDerivWithinAt
        · have hd : HasDerivAt (fun τ ↦ Real.exp (-r * τ)) (-r * Real.exp (-r * t)) t :=
            (((hasDerivAt_id' t).const_mul (-r)).exp).congr_deriv (by ring)
          simpa [neg_mul, hprob_val 1 0 ht, hprob_val 2 0 ht] using hd.hasDerivWithinAt
        · simpa [hprob_val (m + 2) 0 ht, hprob_val (m + 3) 0 ht] using
            hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
      · simpa [hprob_val h (m + 1) ht, hprob_val (h + 1) (m + 1) ht] using
          hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
    exact hd_base.congr_of_eventuallyEq_of_mem
      (by filter_upwards [self_mem_nhdsWithin] with τ hτ using hprob_val h k hτ) ht
  have hmN : Measurable (fun p : ℝ × ℝ ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)) := by
    refine measurable_uncurry_of_eventually_eq_right
      (fun _ ht ↦ (hP.measurable_eval ht).1.prodMk (hP.measurable_eval ht).2) fun x t ht ↦ ?_
    by_cases htx : t < x
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htx)] with s (hs : s < x)
      simp [N₁, N₂, htx, hs]
    · filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
      simp [N₁, N₂, htx, show ¬ s < x from fun hlt ↦ htx (hs.trans_lt hlt)]
  exact ⟨hP, hmN⟩

/-- **Concrete Corollary 4.1 (ii) witnesses**: pure-death process on $(\mathbb{R}, \mathrm{Exp}(r))$
satisfying the $\frac{1}{2}$-stable Volterra and unit-drift Caputo–Bernstein `(3.2)` equations. -/
theorem exists_bdm_timeChanged_witnesses {r : ℝ} (hr : 0 < r) :
    let P : Measure ℝ := expMeasure r
    let N₁ : ℝ → ℝ → ℕ := fun τ x ↦ if τ < x then 1 else 0
    let N₂ : ℝ → ℝ → ℕ := fun _ _ ↦ 0
    IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (let ν := alphaStableBernsteinMeasure (1 / 2)
       let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
       let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
         (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
       let Q := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
       let H : ℝ → Measure (ℝ × ℝ) → ℝ := fun s ω ↦ prmSubordinator Q₀ s ω + 0 * s
       ∀ (h k : ℕ) {t : ℝ}, 0 ≤ t →
         let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
         pf 0 h k = (if h = 1 ∧ k = 0 then 1 else 0) ∧
           ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) *
               (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
             ∫ s in Ioc 0 t, bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
               (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pf s h k) ∧
      (let Q : Measure ℝ := expMeasure 1
       let H : ℝ → ℝ → ℝ := fun s _ ↦ s
       ∀ (h k : ℕ) {t : ℝ}, 0 < t →
         let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
         pf 0 h k = (if h = 1 ∧ k = 0 then 1 else 0) ∧
           bernsteinCaputoDeriv 0 1 0 (fun τ ↦ pf τ h k) t =
             bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
               (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pf t h k) := by
  intro P N₁ N₂
  obtain ⟨hP, hmN⟩ := exists_pureDeath_bdm_jointMeas hr
  have := hP.isProbabilityMeasure
  refine ⟨hP, ?_, ?_⟩
  · obtain ⟨hH, htop, _, _, _⟩ := exists_hasBernsteinSubordinatorLaw_half_stable_volterra
    intro ν Q₀ instQ₀ Q H h k t ht
    have hv := volterra_bdm_timeChanged hP hmN hH (Or.inr htop) h k ht
    dsimp only at hv ⊢; rw [zero_mul, zero_add] at hv
    exact ⟨hv.1, (integral_halfStable_tail_eq _ t).trans hv.2⟩
  · intro Q H h k t ht
    exact driftOne_caputo_pair_of_finiteStencil hmN
      (q := fun m : ℕ × ℕ ↦ if m.1 = 1 ∧ m.2 = 0 then 1 else 0)
      (bdmStateRHS_eq_finiteStencilOp 0 0 r 0 0 0) hP.prob_zero
      (fun h' k' ↦ hP.hasDerivWithinAt_prob h' k' le_rfl)
      (fun h' k' _ hx ↦ hP.hasDerivAt_prob h' k' hx) h k ht

/-- **Concrete killed Corollary 4.1 (ii) witnesses ($a > 0$)**: pure-death process on
$(\mathbb{R}, \mathrm{Exp}(r))$ satisfying BOTH the killed $\frac{1}{2}$-stable Volterra and killed
unit-drift Caputo–Bernstein `(3.2)` equations. -/
theorem exists_bdm_timeChanged_killed_witnesses {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    let P : Measure ℝ := expMeasure r
    let N₁ : ℝ → ℝ → ℕ := fun τ x ↦ if τ < x then 1 else 0
    let N₂ : ℝ → ℝ → ℕ := fun _ _ ↦ 0
    IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (let ν := alphaStableBernsteinMeasure (1 / 2)
       let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
       let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
         (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
       let P₀ := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
       let Q := P₀.prod (expMeasure a)
       let H : ℝ → Measure (ℝ × ℝ) × ℝ → ℝ := fun s z ↦ prmSubordinator Q₀ s z.1 + 0 * s
       ∀ (h k : ℕ) {t : ℝ}, 0 ≤ t →
         let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H Prod.snd τ z = h' ∧
             bernsteinTimeChangedProcess a N₂ H Prod.snd τ z = k'}
         pf 0 h k = (if h = 1 ∧ k = 0 then 1 else 0) ∧
           ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) *
               (a + s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
             ∫ s in Ioc 0 t, bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
               (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pf s h k) ∧
      (let Q : Measure ℝ := expMeasure a
       let H : ℝ → ℝ → ℝ := fun s _ ↦ s
       ∀ (h k : ℕ) {t : ℝ}, 0 < t →
         let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | bernsteinTimeChangedProcess a N₁ H id τ z = h' ∧
             bernsteinTimeChangedProcess a N₂ H id τ z = k'}
         pf 0 h k = (if h = 1 ∧ k = 0 then 1 else 0) ∧
           bernsteinCaputoDeriv a 1 0 (fun τ ↦ pf τ h k) t =
             bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
               (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pf t h k) := by
  intro P N₁ N₂
  obtain ⟨hP, hmN⟩ := exists_pureDeath_bdm_jointMeas hr
  have := hP.isProbabilityMeasure
  refine ⟨hP, ?_, ?_⟩
  · intro ν Q₀ instQ₀ P₀ Q H h k t ht
    obtain ⟨hH, htop, hζ, hind⟩ := killedHalfStable_subordinator_setup ha
    have hv := volterra_bdm_timeChanged_general hP hmN ha.le hH (Or.inr htop)
      (Or.inr hζ) (Or.inr hind) h k ht
    dsimp only at hv ⊢; rw [zero_mul, zero_add] at hv
    exact ⟨hv.1, (integral_killedHalfStable_tail_eq a _ t).trans hv.2⟩
  · intro Q H h k t ht
    exact killedDriftOne_caputo_pair_of_finiteStencil ha hmN
      (q := fun m : ℕ × ℕ ↦ if m.1 = 1 ∧ m.2 = 0 then 1 else 0)
      (bdmStateRHS_eq_finiteStencilOp 0 0 r 0 0 0) hP.prob_zero
      (fun h' k' ↦ hP.hasDerivWithinAt_prob h' k' le_rfl)
      (fun h' k' _ hx ↦ hP.hasDerivAt_prob h' k' hx) h k ht

end Corollary41_BDM

/-! ### 3. Remark 4.1: Waiting-Time Tail Laplace Identity and Eigenfunction Equations -/

section Remark41

/-- First-jump waiting time $J(\omega) = \inf \{s \ge 0 : N(s, \omega) \ne 0\}$ in `EReal`. -/
@[expose]
def firstJumpTime {Ω : Type*} (N : ℝ → Ω → ℕ) (ω : Ω) : EReal :=
  sInf ((↑) '' {s : ℝ | 0 ≤ s ∧ N s ω ≠ 0})

/-- Definitional unfolding of `firstJumpTime`. -/
lemma firstJumpTime_def {Ω : Type*} (N : ℝ → Ω → ℕ) (ω : Ω) :
    firstJumpTime N ω = sInf ((↑) '' {s : ℝ | 0 ≤ s ∧ N s ω ≠ 0}) := rfl

/-- Homogeneous Poisson zero-count probability $P\{N(t) = 0\} = e^{-\bar{\lambda} t}$. -/
theorem prob_eval_zero_const_of_isNonhomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | N t ω = 0} = Real.exp (-lam_bar * t) := by
  rw [measureReal_def, show {ω | N t ω = 0} = N t ⁻¹' {0} from rfl,
    ← Measure.map_apply (hN.measurable_eval ht) (measurableSet_singleton 0),
    (hN.hasLaw_eval ht).map_eq, ← measureReal_def,
    TauCeti.Probability.poissonMeasure_real_singleton_zero,
    cumulativeRate_const ht, Real.coe_toNNReal _ (mul_nonneg hlam ht), neg_mul]

/-- Pathwise equivalence $\{J > t\} = \{N(t) = 0\}$ for non-decreasing locally right-constant
paths. -/
theorem firstJumpTime_gt_iff_eval_zero {Ω : Type*} {N : ℝ → Ω → ℕ} {ω : Ω} {t : ℝ}
    (ht : 0 ≤ t) (hmono : MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᶠ s in 𝓝[Ici t] t, N s ω = N t ω) :
    (t : EReal) < firstJumpTime N ω ↔ N t ω = 0 := by
  rw [firstJumpTime_def]; constructor
  · intro hlt; by_contra hne
    have hmem : (t : EReal) ∈ (↑) '' {s : ℝ | 0 ≤ s ∧ N s ω ≠ 0} := ⟨t, ⟨ht, hne⟩, rfl⟩
    exact not_lt.mpr (sInf_le hmem) hlt
  · intro h0; change {s | N s ω = N t ω} ∈ 𝓝[Ici t] t at hrc
    rw [Metric.mem_nhdsWithin_iff] at hrc; obtain ⟨δ, hδ, hball⟩ := hrc
    refine (EReal.coe_lt_coe_iff.mpr (by linarith : t < t + δ / 2)).trans_le (le_sInf ?_)
    rintro _ ⟨s, ⟨hs0, hs_ne⟩, rfl⟩; rw [EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt
    rcases le_or_gt s t with hst | hts
    · exact hs_ne (Nat.eq_zero_of_le_zero (h0 ▸ hmono hs0 ht hst))
    · have hbm : s ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]; linarith
      exact hs_ne ((hball ⟨hbm, hts.le⟩).trans h0)

/-- For any non-decreasing locally right-constant path with at least one jump,
`firstJumpTime N ω > t` is equivalent to `interArrivalTime N 0 ω > t`. -/
theorem firstJumpTime_gt_iff_interArrival_zero_gt {Ω : Type*} {N : ℝ → Ω → ℕ} {ω : Ω} {t : ℝ}
    (ht : 0 ≤ t) (hmono : MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω) (hunb : ∃ s ≥ 0, 1 ≤ N s ω) :
    (t : EReal) < firstJumpTime N ω ↔ t < interArrivalTime N 0 ω := by
  rw [firstJumpTime_gt_iff_eval_zero ht hmono (hrc t ht),
    interArrivalTime_def, nthJumpTime_zero, sub_zero,
    lt_nthJumpTime_iff hmono hrc hunb ht, Nat.lt_one_iff]

/-- Almost-sure equivalence $\{J_f > t\} = \{N(L_H(t)) = 0\}$ on `P.prod Q`. -/
theorem timeChanged_firstJumpTime_tail_ae_eq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ({z : Ω × Ω' | (t : EReal) < firstJumpTime (timeChangedProcess N H) z} : Set (Ω × Ω'))
      =ᵐ[P.prod Q] {z : Ω × Ω' | timeChangedProcess N H t z = 0} := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hne' : 0 < b ∨ ν (Ioi 0) ≠ 0 := hne.elim Or.inl fun h ↦ Or.inr (h ▸ ENNReal.top_ne_zero)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).ae (hmono.and hrc),
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae
      ((hH.ae_continuousOn_inverseSubordinator hne).and (hH.ae_unboundedAbove hne'))]
    with z ⟨hz_mono, hz_rc⟩ ⟨hLz_cont, hLz_unb⟩
  have hLz_mono := inversePath_monotoneOn (fun x ↦ H x z.2) hLz_unb
  exact firstJumpTime_gt_iff_eval_zero ht
    (fun a ha b' hb hab ↦ hz_mono (inverseSubordinator_nonneg H a z.2)
      (inverseSubordinator_nonneg H b' z.2) (hLz_mono ha hb hab))
    ((tendsto_nhdsWithin_iff.mpr
      ⟨((hLz_cont.continuousWithinAt ht).mono (Ici_subset_Ici.mpr ht)).tendsto,
        by filter_upwards [self_mem_nhdsWithin] with s (hts : t ≤ s)
           exact hLz_mono ht (ht.trans hts) hts⟩).eventually
      (hz_rc _ (inverseSubordinator_nonneg H t z.2)))

/-- **Remark 4.1 (Laplace tail identity for $N \circ L_H$)**:
$(P \otimes Q)\{N(L_H(t)) = 0\} = \tilde{l}(t, \bar{\lambda})$ for all $t \ge 0$. -/
theorem timeChanged_poisson_zero_prob_eq_laplace {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) {t : ℝ} (ht : 0 ≤ t) :
    (P.prod Q).real {z | timeChangedProcess N H t z = 0} =
      inverseSubordinatorLaplace H Q t lam_bar := by
  have := hN.isProbabilityMeasure; have := hH.1.isLevyProcess.isProbabilityMeasure
  rw [timeChanged_pmf_eq_expectation hmN (fun r _ ↦ hH.1.measurable_inverseSubordinator r) ht 0,
    inverseSubordinatorLaplace_def]
  exact integral_congr_ae (ae_of_all _ fun ω' ↦
    prob_eval_zero_const_of_isNonhomogeneousPoissonProcess hN hlam
      (inverseSubordinator_nonneg H t ω'))

/-- **Remark 4.1 (Waiting-time tail identity)**:
$(P \otimes Q)\{J_f > t\} = \tilde{l}(t, \bar{\lambda})$ for all $t \ge 0$. -/
theorem timeChanged_firstJumpTime_tail_eq_laplace {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    (P.prod Q).real {z | (t : EReal) < firstJumpTime (timeChangedProcess N H) z} =
      inverseSubordinatorLaplace H Q t lam_bar := by
  have := hN.isProbabilityMeasure
  rw [measureReal_congr (timeChanged_firstJumpTime_tail_ae_eq hH hne hmono hrc ht)]
  exact timeChanged_poisson_zero_prob_eq_laplace hN hlam hmN hH ht

private lemma firstJumpTime_tail_setup {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) :
    (∀ {τ : ℝ}, 0 ≤ τ →
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z} =
        inverseSubordinatorLaplace H Q τ lam_bar) ∧
      Set.EqOn (fun τ : ℝ ↦ (P.prod Q).real
          {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z})
        (fun τ : ℝ ↦ inverseSubordinatorLaplace H Q τ lam_bar) (Ici (0 : ℝ)) ∧
      (P.prod Q).real {z | ((0 : ℝ) : EReal) < firstJumpTime (timeChangedProcess N H) z} = 1 ∧
      ∀ r > 0, bernsteinCaputoDeriv 0 b ν
          (fun τ : ℝ ↦ (P.prod Q).real
            {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}) r =
        bernsteinCaputoDeriv 0 b ν (fun τ : ℝ ↦ inverseSubordinatorLaplace H Q τ lam_bar) r := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hS : ∀ {τ : ℝ}, 0 ≤ τ →
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z} =
        inverseSubordinatorLaplace H Q τ lam_bar :=
    fun hr ↦ timeChanged_firstJumpTime_tail_eq_laplace hN hlam hmN hmono hrc hH hne hr
  have hS_eq : Set.EqOn (fun τ : ℝ ↦ (P.prod Q).real
        {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z})
      (fun τ : ℝ ↦ inverseSubordinatorLaplace H Q τ lam_bar) (Ici (0 : ℝ)) :=
    fun _ (hr : _ ∈ Ici (0 : ℝ)) ↦ hS hr
  refine ⟨hS, hS_eq, (hS le_rfl).trans (inverseSubordinatorLaplace_zero
    hH.1.isLevyProcess.zero_apply _), fun r hr ↦ ?_⟩
  rw [bernsteinCaputoDeriv_def, bernsteinCaputoDeriv_def, integral_Ioc_eq_integral_Ioo,
    (hS_eq.eventuallyEq_of_mem (Ici_mem_nhds hr)).deriv_eq, integral_Ioc_eq_integral_Ioo]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [(hS_eq.eventuallyEq_of_mem (Ici_mem_nhds (sub_pos.mpr hs.2))).deriv_eq]

/-- **Remark 4.1 (Volterra eigenfunction equation `(4.4)` for $P\{J_f > t\}$)**. -/
theorem volterra_timeChanged_firstJumpTime_tail {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}
    S 0 = 1 ∧
      b * (S t - 1) + ∫ s in Ioc 0 t, (S (t - s) - 1) * bernsteinTail 0 ν s =
        -lam_bar * ∫ s in Ioc 0 t, S s := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  obtain ⟨hS, _, hS0, _⟩ := firstJumpTime_tail_setup hN hlam hmN hmono hrc hH hne
  refine ⟨hS0, ?_⟩
  have h1 : ∫ s in Ioc 0 t, ((P.prod Q).real {z | ((t - s : ℝ) : EReal) <
        firstJumpTime (timeChangedProcess N H) z} - 1) * bernsteinTail 0 ν s =
      ∫ s in Ioc 0 t,
        (inverseSubordinatorLaplace H Q (t - s) lam_bar - 1) * bernsteinTail 0 ν s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hS (sub_nonneg.mpr hs.2)]
  have h2 : ∫ s in Ioc 0 t, (P.prod Q).real
        {z | (s : EReal) < firstJumpTime (timeChangedProcess N H) z} =
      ∫ s in Ioc 0 t, inverseSubordinatorLaplace H Q s lam_bar :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hS hs.1.le
  dsimp only; rw [hS ht, h1, h2]; exact volterra_inverseSubordinatorLaplace hH hne hlam ht

/-- **Remark 4.1 (locally-AC Caputo–Bernstein eigenfunction equation `(4.4)` for
$P\{J_f > t\}$)**: removes `hs₀`, global exponential integrability on $(0, \infty)$, and
`hD_cont`. -/
theorem bernsteinCaputoDeriv_timeChanged_firstJumpTime_tail_of_ac {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ : ℝ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}
    S 0 = 1 ∧ bernsteinCaputoDeriv 0 b ν S t = -lam_bar * S t := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  obtain ⟨hS, hS_eq, hS0, hD_eq⟩ := firstJumpTime_tail_setup hN hlam hmN hmono hrc hH hne
  refine ⟨hS0, ?_⟩
  dsimp only; rw [hD_eq t ht, hS ht.le]
  exact bernsteinCaputoDeriv_inverseSubordinatorLaplace_of_ac hH hne hlam
    (fun r hr ↦ (hu_deriv r hr).congr_of_eventuallyEq
      (hS_eq.symm.eventuallyEq_of_mem (Ici_mem_nhds hr)))
    hu'_cont hu'_int ht

/-- **Remark 4.1 (Caputo–Bernstein eigenfunction equation `(4.4)` for $P\{J_f > t\}$)**. -/
theorem bernsteinCaputoDeriv_timeChanged_firstJumpTime_tail {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ : ℝ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ : ℝ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν (fun τ : ℝ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}
    S 0 = 1 ∧ bernsteinCaputoDeriv 0 b ν S t = -lam_bar * S t := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  obtain ⟨hS, hS_eq, hS0, hD_eq⟩ := firstJumpTime_tail_setup hN hlam hmN hmono hrc hH hne
  refine ⟨hS0, ?_⟩
  dsimp only; rw [hD_eq t ht, hS ht.le]
  exact bernsteinCaputoDeriv_inverseSubordinatorLaplace hH hne hs₀ hlam
    (fun r hr ↦ (hu_diff r hr).congr_of_eventuallyEq
      (hS_eq.symm.eventuallyEq_of_mem (Ici_mem_nhds hr)))
    (hu'_int.congr_fun (fun r (hr : 0 < r) ↦ by
      dsimp only; rw [(hS_eq.eventuallyEq_of_mem (Ici_mem_nhds hr)).deriv_eq]) measurableSet_Ioi)
    (hD_cont.congr fun r hr ↦ (hD_eq r hr).symm) ht

private lemma unitPoisson_const_setup {lam_bar : ℝ} (hlam : 0 < lam_bar) :
    IsNonhomogeneousPoissonProcess unitPoissonLaw (unitPoissonTimeChange fun _ ↦ lam_bar)
        (fun _ ↦ lam_bar) ∧
      Measurable (fun p : ℝ × Measure (ℝ × ℝ) ↦
        unitPoissonTimeChange (fun _ ↦ lam_bar) (max p.1 0) p.2) ∧
      (∀ᵐ ω ∂unitPoissonLaw, MonotoneOn
        (fun s ↦ unitPoissonTimeChange (fun _ ↦ lam_bar) s ω) (Ici 0)) ∧
      (∀ᵐ ω ∂unitPoissonLaw, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x,
        unitPoissonTimeChange (fun _ ↦ lam_bar) r ω =
          unitPoissonTimeChange (fun _ ↦ lam_bar) x ω) := by
  have hsub := isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one
  have hint : ∀ t ≥ 0, IntegrableOn (fun _ : ℝ ↦ lam_bar) (Ioc 0 t) :=
    fun t _ ↦ integrableOn_Ioc_of_continuousOn_Ici continuousOn_const t
  refine ⟨isNonhomogeneousPoissonProcess_unitPoissonTimeChange (fun _ _ ↦ hlam.le) hint,
    measurable_uncurry_unitPoissonTimeChange (fun _ _ ↦ hlam.le) continuousOn_const,
    ae_of_all _ fun ω s hs t' ht' hst ↦ ?_,
    ae_of_all _ fun ω _ hx ↦
      eventually_eq_right_unitPoissonTimeChange (fun _ _ ↦ hlam.le) continuousOn_const ω hx⟩
  dsimp only; rw [unitPoissonTimeChange_def, unitPoissonTimeChange_def]
  exact Nat.floor_mono <| hsub.monotoneOn ω
    (cumulativeRate_nonneg_of_nonnegOn (fun _ _ ↦ hlam.le) le_rfl s)
    (cumulativeRate_nonneg_of_nonnegOn (fun _ _ ↦ hlam.le) le_rfl t')
    (cumulativeRate_monoOn (fun _ _ ↦ hlam.le) hint hs ht' hst)

/-- **Concrete Remark 4.1 witnesses**: canonical Poisson counter solving both the
$\frac{1}{2}$-stable Volterra and unit-drift Caputo–Bernstein waiting-time equations `(4.4)`. -/
theorem exists_remark41_waitingTime_witnesses {lam_bar : ℝ} (hlam : 0 < lam_bar) :
    let P := unitPoissonLaw
    let N := unitPoissonTimeChange (fun _ ↦ lam_bar)
    IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar) ∧
      (let ν := alphaStableBernsteinMeasure (1 / 2)
       let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
       let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
         (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
       let Q := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
       let H : ℝ → Measure (ℝ × ℝ) → ℝ := fun r ω ↦ prmSubordinator Q₀ r ω + 0 * r
       ∀ {t : ℝ}, 0 ≤ t →
         let S : ℝ → ℝ := fun τ ↦
           (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}
         S 0 = 1 ∧
           ∫ s in Ioc 0 t, (S (t - s) - 1) * (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
             -lam_bar * ∫ s in Ioc 0 t, S s) ∧
      (let Q : Measure ℝ := expMeasure 1
       let H : ℝ → ℝ → ℝ := fun s _ ↦ s
       ∀ {t : ℝ}, 0 < t →
         let S : ℝ → ℝ := fun τ ↦
           (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}
         S 0 = 1 ∧ S t = Real.exp (-lam_bar * t) ∧
           bernsteinCaputoDeriv 0 1 0 S t = -lam_bar * S t) := by
  have := isProbabilityMeasure_unitPoissonLaw
  obtain ⟨hN, hmN, hmono, hrc⟩ := unitPoisson_const_setup hlam
  refine ⟨hN, ?_, ?_⟩
  · obtain ⟨hH, htop, _, _, _⟩ := exists_hasBernsteinSubordinatorLaw_half_stable_volterra
    intro ν Q₀ instQ₀ Q H t ht
    have hv := volterra_timeChanged_firstJumpTime_tail hN hlam.le hmN hmono hrc hH (Or.inr htop) ht
    dsimp only at hv ⊢; rw [zero_mul, zero_add] at hv
    exact ⟨hv.1, (integral_halfStable_tail_eq _ t).trans hv.2⟩
  · intro Q H t ht
    have := isProbabilityMeasure_expMeasure one_pos
    have hH : HasBernsteinSubordinatorLaw Q H 1 0 := hasBernsteinSubordinatorLaw_driftOne_id
    let S : ℝ → ℝ := fun τ ↦ (unitPoissonLaw.prod Q).real {z | (τ : EReal) <
      firstJumpTime (timeChangedProcess (unitPoissonTimeChange fun _ ↦ lam_bar) H) z}
    have hS : Set.EqOn S (fun τ ↦ Real.exp (-lam_bar * τ)) (Ici 0) := fun r (hr : 0 ≤ r) ↦ by
      have h1 := timeChanged_firstJumpTime_tail_eq_laplace hN hlam.le hmN hmono hrc
        hH (Or.inl one_pos) hr
      rw [inverseSubordinatorLaplace_def] at h1
      simp_rw [show ∀ z, inverseSubordinator H r z = r from fun z ↦ inverseSubordinator_id hr z]
        at h1
      simpa [S, integral_const, probReal_univ] using h1
    obtain ⟨hu_diff, hu'_int, hD_cont⟩ := driftOne_caputo_reg_of_hasDerivAt_bound
      (u' := fun r ↦ -lam_bar * Real.exp (-lam_bar * r))
      (fun r hr ↦ ((((hasDerivAt_id' r).const_mul (-lam_bar)).exp).congr_deriv
        (by ring)).congr_of_eventuallyEq (hS.eventuallyEq_of_mem (Ici_mem_nhds hr)))
      (by fun_prop) (fun r hr ↦ by
        rw [abs_mul, abs_neg, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right hlam.le (Real.exp_le_one_iff.mpr (by nlinarith)))
    have hcap := bernsteinCaputoDeriv_timeChanged_firstJumpTime_tail hN hlam.le hmN hmono hrc
      hH (Or.inl one_pos) one_pos hu_diff hu'_int hD_cont ht
    exact ⟨hcap.1, hS ht.le, hcap.2⟩

/-- Almost-sure equivalence $\{J_f > t\} = \{N(L_f(t)) = 0\}$ on `P.prod Q` for general killing
rate $a \ge 0$. -/
theorem bernsteinTimeChanged_firstJumpTime_tail_ae_eq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ({z : Ω × Ω' | (t : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z} :
        Set (Ω × Ω'))
      =ᵐ[P.prod Q] {z : Ω × Ω' | bernsteinTimeChangedProcess a N H ζ t z = 0} := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hfn : bernsteinTimeChangedProcess 0 N H ζ = timeChangedProcess N H := by
      ext r z; exact bernsteinTimeChangedProcess_zero_rate N H ζ r z
    rw [hfn]
    exact timeChanged_firstJumpTime_tail_ae_eq hH hne hmono hrc ht
  · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
    have hne' : 0 < b ∨ ν (Ioi 0) ≠ 0 := hne.elim Or.inl fun h ↦ Or.inr (h ▸ ENNReal.top_ne_zero)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).ae (hmono.and hrc),
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae
        ((hH.ae_continuousOn_inverseSubordinator hne).and
          ((hH.ae_unboundedAbove hne').and (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
            hζ_law)))]
      with z ⟨hz_mono, hz_rc⟩ ⟨hLz_cont, hLz_unb, hζ_pos⟩
    have hLz_mono := inversePath_monotoneOn (fun x ↦ H x z.2) hLz_unb
    have hK_cont : ContinuousOn (fun s ↦ killedInverseSubordinator H ζ s z.2) (Ici 0) :=
      hLz_cont.inf continuousOn_const
    have hK_mono : MonotoneOn (fun s ↦ killedInverseSubordinator H ζ s z.2) (Ici 0) :=
      fun r hr s hs hrs ↦ min_le_min (hLz_mono hr hs hrs) le_rfl
    have hK_nn : ∀ s, 0 ≤ killedInverseSubordinator H ζ s z.2 := fun s ↦
      le_min (inverseSubordinator_nonneg H s z.2) hζ_pos.le
    have hfn : bernsteinTimeChangedProcess a N H ζ = killedTimeChangedProcess N H ζ := by
      ext r z'; exact bernsteinTimeChangedProcess_of_pos ha_pos N H ζ r z'
    rw [hfn]
    exact firstJumpTime_gt_iff_eval_zero ht
      (fun r hr s hs hrs ↦ hz_mono (hK_nn r) (hK_nn s) (hK_mono hr hs hrs))
      ((tendsto_nhdsWithin_iff.mpr
        ⟨((hK_cont.continuousWithinAt ht).mono (Ici_subset_Ici.mpr ht)).tendsto,
          by filter_upwards [self_mem_nhdsWithin] with s (hts : t ≤ s)
             exact hK_mono ht (ht.trans hts) hts⟩).eventually (hz_rc _ (hK_nn t)))

/-- **Remark 4.1 (Laplace tail identity for $N \circ L_f$, general $a \ge 0$)**:
$(P \otimes Q)\{N(L_f(t)) = 0\} = \tilde{l}(t, \bar{\lambda})$ for all $a \ge 0$ and $t \ge 0$. -/
theorem bernsteinTimeChanged_poisson_zero_prob_eq_laplace {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) {ζ : Ω' → ℝ}
    (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q) {t : ℝ} (ht : 0 ≤ t) :
    (P.prod Q).real {z | bernsteinTimeChangedProcess a N H ζ t z = 0} =
      bernsteinInverseSubordinatorLaplace a H ζ Q t lam_bar := by
  have := hN.isProbabilityMeasure; have := hH.1.isLevyProcess.isProbabilityMeasure
  rw [bernsteinTimeChanged_pmf_eq_expectation ha hH hζ hmN ht 0,
    bernsteinInverseSubordinatorLaplace_def]
  refine integral_congr_ae ?_
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact ae_of_all _ fun ω' ↦ by
      simp_rw [bernsteinInverseSubordinator_zero_rate]
      exact prob_eval_zero_const_of_isNonhomogeneousPoissonProcess hN hlam
        (inverseSubordinator_nonneg H t ω')
  · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ_law] with ω' hζ_pos
    rw [bernsteinInverseSubordinator_of_pos ha_pos]
    exact prob_eval_zero_const_of_isNonhomogeneousPoissonProcess hN hlam
      (le_min (inverseSubordinator_nonneg H t ω') hζ_pos.le)

/-- **Remark 4.1 (Waiting-time tail identity, general $a \ge 0$)**:
$(P \otimes Q)\{J_f > t\} = \tilde{l}(t, \bar{\lambda})$ for all $a \ge 0$ and $t \ge 0$. -/
theorem bernsteinTimeChanged_firstJumpTime_tail_eq_laplace {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q) {t : ℝ} (ht : 0 ≤ t) :
    (P.prod Q).real {z | (t : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z} =
      bernsteinInverseSubordinatorLaplace a H ζ Q t lam_bar := by
  have := hN.isProbabilityMeasure
  rw [measureReal_congr (bernsteinTimeChanged_firstJumpTime_tail_ae_eq ha hH hne hζ hmono hrc ht)]
  exact bernsteinTimeChanged_poisson_zero_prob_eq_laplace hN hlam hmN ha hH hζ ht

private lemma bernsteinFirstJumpTime_tail_setup {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q) :
    (∀ {τ : ℝ}, 0 ≤ τ → (P.prod Q).real {z | (τ : EReal) <
          firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z} =
        bernsteinInverseSubordinatorLaplace a H ζ Q τ lam_bar) ∧
      Set.EqOn (fun τ : ℝ ↦ (P.prod Q).real
          {z | (τ : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z})
        (fun τ : ℝ ↦ bernsteinInverseSubordinatorLaplace a H ζ Q τ lam_bar) (Ici (0 : ℝ)) ∧
      (P.prod Q).real {z | ((0 : ℝ) : EReal) <
          firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z} = 1 ∧
      ∀ r > 0, bernsteinCaputoDeriv a b ν (fun τ : ℝ ↦ (P.prod Q).real
            {z | (τ : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z}) r =
        bernsteinCaputoDeriv a b ν
          (fun τ ↦ bernsteinInverseSubordinatorLaplace a H ζ Q τ lam_bar) r := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hS : ∀ {τ : ℝ}, 0 ≤ τ → (P.prod Q).real {z | (τ : EReal) <
        firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z} =
      bernsteinInverseSubordinatorLaplace a H ζ Q τ lam_bar :=
    fun hr ↦ bernsteinTimeChanged_firstJumpTime_tail_eq_laplace hN hlam hmN hmono hrc ha hH hne
      hζ hr
  have hS_eq : Set.EqOn (fun τ : ℝ ↦ (P.prod Q).real
        {z | (τ : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z})
      (fun τ : ℝ ↦ bernsteinInverseSubordinatorLaplace a H ζ Q τ lam_bar) (Ici (0 : ℝ)) :=
    fun _ (hr : _ ∈ Ici (0 : ℝ)) ↦ hS hr
  have hL0 : bernsteinInverseSubordinatorLaplace a H ζ Q 0 lam_bar = 1 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp [inverseSubordinatorLaplace_zero hH.1.isLevyProcess.zero_apply]
    · rcases hζ with h0 | hζ_law; · exact absurd h0 ha_pos.ne'
      simp [bernsteinInverseSubordinatorLaplace_of_pos ha_pos,
        killedInverseSubordinatorLaplace_zero hH.1.isLevyProcess.zero_apply hζ_law]
  refine ⟨hS, hS_eq, (hS le_rfl).trans hL0, fun r hr ↦ ?_⟩
  rw [bernsteinCaputoDeriv_def, bernsteinCaputoDeriv_def, integral_Ioc_eq_integral_Ioo,
    (hS_eq.eventuallyEq_of_mem (Ici_mem_nhds hr)).deriv_eq, integral_Ioc_eq_integral_Ioo]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [(hS_eq.eventuallyEq_of_mem (Ici_mem_nhds (sub_pos.mpr hs.2))).deriv_eq]

/-- **Remark 4.1 (Volterra eigenfunction equation `(4.4)` for $P\{J_f > t\}$, general $a \ge 0$)**.
-/
theorem volterra_bernsteinTimeChanged_firstJumpTime_tail {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {t : ℝ} (ht : 0 ≤ t) :
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z}
    S 0 = 1 ∧
      b * (S t - 1) + ∫ s in Ioc 0 t, (S (t - s) - 1) * bernsteinTail a ν s =
        -lam_bar * ∫ s in Ioc 0 t, S s := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  obtain ⟨hS, _, hS0, _⟩ := bernsteinFirstJumpTime_tail_setup hN hlam hmN hmono hrc ha hH hne hζ
  refine ⟨hS0, ?_⟩
  have h1 : ∫ s in Ioc 0 t, ((P.prod Q).real {z | ((t - s : ℝ) : EReal) <
        firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z} - 1) * bernsteinTail a ν s =
      ∫ s in Ioc 0 t,
        (bernsteinInverseSubordinatorLaplace a H ζ Q (t - s) lam_bar - 1) *
          bernsteinTail a ν s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hS (sub_nonneg.mpr hs.2)]
  have h2 : ∫ s in Ioc 0 t, (P.prod Q).real
        {z | (s : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z} =
      ∫ s in Ioc 0 t, bernsteinInverseSubordinatorLaplace a H ζ Q s lam_bar :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hS hs.1.le
  dsimp only; rw [hS ht, h1, h2]
  exact volterra_bernsteinInverseSubordinatorLaplace ha hH hne hζ hind hlam ht

/-- **Remark 4.1 (locally-AC Caputo–Bernstein eigenfunction equation `(4.4)` for $P\{J_f > t\}$,
general $a \ge 0$)**: removes `hs₀`, global exponential integrability on $(0, \infty)$, and
`hD_cont`. -/
theorem bernsteinCaputoDeriv_bernsteinTimeChanged_firstJumpTime_tail_of_ac {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {a b : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    {u' : ℝ → ℝ}
    (hu_deriv : ∀ r > 0, HasDerivAt (fun τ : ℝ ↦ (P.prod Q).real {z | (τ : EReal) <
      firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z}) (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_int : ∀ T > 0, IntegrableOn u' (Ioc 0 T))
    {t : ℝ} (ht : 0 < t) :
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z}
    S 0 = 1 ∧ bernsteinCaputoDeriv a b ν S t = -lam_bar * S t := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  obtain ⟨hS, hS_eq, hS0, hD_eq⟩ :=
    bernsteinFirstJumpTime_tail_setup hN hlam hmN hmono hrc ha hH hne hζ
  refine ⟨hS0, ?_⟩
  dsimp only; rw [hD_eq t ht, hS ht.le]
  exact bernsteinCaputoDeriv_bernsteinInverseSubordinatorLaplace_of_ac ha hH hne hζ hind hlam
    (fun r hr ↦ (hu_deriv r hr).congr_of_eventuallyEq
      (hS_eq.symm.eventuallyEq_of_mem (Ici_mem_nhds hr)))
    hu'_cont hu'_int ht

/-- **Remark 4.1 (Laplace-uniqueness Caputo–Bernstein eigenfunction equation `(4.4)` for
$P\{J_f > t\}$, general $a \ge 0$)**. -/
theorem bernsteinCaputoDeriv_bernsteinTimeChanged_firstJumpTime_tail {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {a b s₀ : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {ζ : Ω' → ℝ} (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hind : a = 0 ∨ ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ Q)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ : ℝ ↦ (P.prod Q).real {z | (τ : EReal) <
      firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ : ℝ ↦
      (P.prod Q).real {z | (τ : EReal) <
        firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv a b ν (fun τ : ℝ ↦ (P.prod Q).real
      {z | (τ : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H ζ) z}
    S 0 = 1 ∧ bernsteinCaputoDeriv a b ν S t = -lam_bar * S t := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  obtain ⟨hS, hS_eq, hS0, hD_eq⟩ :=
    bernsteinFirstJumpTime_tail_setup hN hlam hmN hmono hrc ha hH hne hζ
  refine ⟨hS0, ?_⟩
  dsimp only; rw [hD_eq t ht, hS ht.le]
  exact bernsteinCaputoDeriv_bernsteinInverseSubordinatorLaplace ha hH hne hs₀ hζ hind hlam
    (fun r hr ↦ (hu_diff r hr).congr_of_eventuallyEq
      (hS_eq.symm.eventuallyEq_of_mem (Ici_mem_nhds hr)))
    (hu'_int.congr_fun (fun r (hr : 0 < r) ↦ by
      dsimp only; rw [(hS_eq.eventuallyEq_of_mem (Ici_mem_nhds hr)).deriv_eq]) measurableSet_Ioi)
    (hD_cont.congr fun r hr ↦ (hD_eq r hr).symm) ht

/-- **Concrete killed Remark 4.1 witnesses ($a > 0$)**: canonical Poisson counter solving both
the killed $\frac{1}{2}$-stable Volterra and killed unit-drift Caputo–Bernstein waiting-time
equations `(4.4)`. -/
theorem exists_remark41_waitingTime_killed_witnesses {a lam_bar : ℝ} (ha : 0 < a)
    (hlam : 0 < lam_bar) :
    let P := unitPoissonLaw
    let N := unitPoissonTimeChange (fun _ ↦ lam_bar)
    IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar) ∧
      (let ν := alphaStableBernsteinMeasure (1 / 2)
       let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
       let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
         (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
       let P₀ := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
       let Q := P₀.prod (expMeasure a)
       let H : ℝ → Measure (ℝ × ℝ) × ℝ → ℝ := fun r z ↦ prmSubordinator Q₀ r z.1 + 0 * r
       ∀ {t : ℝ}, 0 ≤ t →
         let S : ℝ → ℝ := fun τ ↦ (P.prod Q).real
           {z | (τ : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H Prod.snd) z}
         S 0 = 1 ∧
           ∫ s in Ioc 0 t, (S (t - s) - 1) *
               (a + s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
             -lam_bar * ∫ s in Ioc 0 t, S s) ∧
      (let Q : Measure ℝ := expMeasure a
       let H : ℝ → ℝ → ℝ := fun s _ ↦ s
       ∀ {t : ℝ}, 0 < t →
         let S : ℝ → ℝ := fun τ ↦ (P.prod Q).real
           {z | (τ : EReal) < firstJumpTime (bernsteinTimeChangedProcess a N H id) z}
         S 0 = 1 ∧ S t = (a + lam_bar * Real.exp (-(a + lam_bar) * t)) / (a + lam_bar) ∧
           bernsteinCaputoDeriv a 1 0 S t = -lam_bar * S t) := by
  have := isProbabilityMeasure_unitPoissonLaw
  obtain ⟨hN, hmN, hmono, hrc⟩ := unitPoisson_const_setup hlam
  refine ⟨hN, ?_, ?_⟩
  · intro ν Q₀ instQ₀ P₀ Q H t ht
    obtain ⟨hH, htop, hζ, hind⟩ := killedHalfStable_subordinator_setup ha
    have hv := volterra_bernsteinTimeChanged_firstJumpTime_tail hN hlam.le hmN hmono hrc ha.le hH
      (Or.inr htop) (Or.inr hζ) (Or.inr hind) ht
    dsimp only at hv ⊢; rw [zero_mul, zero_add] at hv
    exact ⟨hv.1, (integral_killedHalfStable_tail_eq a _ t).trans hv.2⟩
  · intro Q H t ht
    obtain ⟨hH, hζ, hL_eval, hL_cap⟩ := killedDriftOne_inverseSubordinatorLaplace_caputo ha hlam.le
      ht
    obtain ⟨_, hS_eq, hS0, hD_eq⟩ := bernsteinFirstJumpTime_tail_setup hN hlam.le hmN hmono hrc
      ha.le hH (Or.inl one_pos) (Or.inr hζ)
    have hD_lap : bernsteinCaputoDeriv a 1 0
        (fun τ ↦ bernsteinInverseSubordinatorLaplace a H id Q τ lam_bar) t =
        -lam_bar * bernsteinInverseSubordinatorLaplace a H id Q t lam_bar := by
      simpa only [bernsteinInverseSubordinatorLaplace_of_pos ha] using hL_cap
    refine ⟨hS0, ?_, ?_⟩
    · rw [hS_eq ht.le]; dsimp only
      rw [bernsteinInverseSubordinatorLaplace_of_pos ha]; exact hL_eval
    · rw [hD_eq t ht, hS_eq ht.le]; exact hD_lap

end Remark41

end Papers.arxiv_2510_12531
