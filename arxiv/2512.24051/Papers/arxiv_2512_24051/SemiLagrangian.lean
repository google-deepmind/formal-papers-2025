module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreDuality
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_24051.Semiconcavity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Data.EReal.Operations

/-!
# Semi-Lagrangian Scheme: Dual Lagrangian and Continuous Bolza Representation

Section 3 (lines 602–634) Legendre–Fenchel dual Lagrangian, backward separable Hamilton–Jacobi
viscosity solutions `\eqref{HJb}`, and continuous-time Bolza value representation `\eqref{value}`
for Alessio Basti and Fabio Camilli, *"$L^p$ error estimates for numerical approximation of convex
Hamilton–Jacobi equations"* (`arXiv:2512.24051v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Legendre–Fenchel dual Lagrangian** (`lagrangianEReal`, `lagrangianDom`, `lagrangianOf`,
   `lagrangianDom_eq_univ_of_superlinear`): convexity, Fenchel–Young inequality, coercive linear
   lower bounds, Fenchel–Moreau biconjugation, interval-average Jensen inequality, and
   strict-convexity $C^1$ Legendre duality.
2. **Backward separable Hamilton–Jacobi equation and Bolza problem**
   (`IsBackwardSeparableHJSolution`, `bolzaTrajectory`, `bolzaAdmissible`, `bolzaCost`,
   `bolzaValue`): periodic Crandall–Lions uniqueness, dynamic programming, joint Lipschitz
   continuity, periodic semiconcavity, and viscosity solution identification.

The time-discrete semi-Lagrangian scheme (`Lemma 3.1`, `Theorem 3.2`), discrete optimal controls
(`Lemma 3.3`, `Remark 3.4`), and $L^1$/$L^p$ and fully discrete estimates (`Theorem 3.5`,
`Corollary 3.6`, `Proposition 3.8`, `Corollary 3.9`) are formalized in
`Papers/arxiv-2512.24051/SemiLagrangianDiscrete.lean`,
`Papers/arxiv-2512.24051/SemiLagrangianControl.lean`, and
`Papers/arxiv-2512.24051/SemiLagrangianAdjoint.lean`.

## Source correspondence

- `error_et_adjoint_6.tex` (`arXiv:2512.24051v2`), lines 602–634:
  - Equations `\eqref{HJb}`–`\eqref{value}` (lines 605–633): `IsBackwardSeparableHJSolution`,
    `lagrangianOf`, `bolzaTrajectory`, `bolzaAdmissible`, `bolzaCost`, `bolzaValue`,
    `bolzaValue_dpp`, `isBackwardSeparableHJSolution_bolzaValue`,
    `IsBackwardSeparableHJSolution.eq_bolzaValue`.

## Formalization notes

None in this module. (See `Papers/arxiv-2512.24051/Errata.lean` and
`README.md#formalization-notes` for discrepancies in Section 3.1 Lemma 3.1(iii) and Lemma 3.3.)
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open Asymptotics ContinuousLinearMap Filter InnerProductSpace MeasureTheory MeasureTheory.Measure
  Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Legendre–Fenchel Dual Lagrangian -/

section DualLagrangian

variable {d : ℕ}

/-- Extended-real Legendre–Fenchel conjugate $H_0^*(q) = \sup_p (\langle p, q \rangle - H_0(p))$
on `EuclideanSpace ℝ (Fin d)`. -/
def lagrangianEReal (H₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (H₀ p : EReal)) q

lemma lagrangianEReal_def (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    lagrangianEReal H₀ q =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun p ↦ (H₀ p : EReal)) q := by
  rw [lagrangianEReal]

/-- Effective domain `{q | H₀^*(q) ≠ ⊤}` of the Legendre–Fenchel dual Lagrangian. -/
def lagrangianDom (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {q | lagrangianEReal H₀ q ≠ ⊤}

lemma lagrangianDom_def (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    lagrangianDom H₀ = {q | lagrangianEReal H₀ q ≠ ⊤} := by
  rw [lagrangianDom]

@[simp, grind =]
lemma mem_lagrangianDom_iff {H₀ : EuclideanSpace ℝ (Fin d) → ℝ} {q : EuclideanSpace ℝ (Fin d)} :
    q ∈ lagrangianDom H₀ ↔ lagrangianEReal H₀ q ≠ ⊤ := by
  rw [lagrangianDom_def, Set.mem_ofPred_eq]

/-- Real-valued Legendre–Fenchel dual Lagrangian $L(q) = (H_0^*(q)).\mathrm{toReal}$ on
`EuclideanSpace ℝ (Fin d)`. -/
def lagrangianOf (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun p ↦ (H₀ p : EReal)) q).toReal

lemma lagrangianOf_def (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    lagrangianOf H₀ q =
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun p ↦ (H₀ p : EReal)) q).toReal := by
  rw [lagrangianOf]

lemma lagrangianEReal_ne_bot (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    lagrangianEReal H₀ q ≠ ⊥ := Dynamics.fenchelConjugate_innerₗ_coe_ne_bot H₀ q

lemma coe_lagrangianOf_eq {H₀ : EuclideanSpace ℝ (Fin d) → ℝ} {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ lagrangianDom H₀) : (lagrangianOf H₀ q : EReal) = lagrangianEReal H₀ q := by
  rw [lagrangianOf_def, ← lagrangianEReal_def]
  exact EReal.coe_toReal (mem_lagrangianDom_iff.mp hq) (lagrangianEReal_ne_bot H₀ q)

lemma zero_mem_lagrangianDom {H₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hH₀ : IsPaperHamiltonian H₀) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ lagrangianDom H₀ := by
  rw [mem_lagrangianDom_iff, lagrangianEReal_def]
  exact Dynamics.fenchelConjugate_innerₗ_zero_ne_top hH₀.continuous hH₀.coercive

/-- Convexity of the effective domain `lagrangianDom H₀`. -/
theorem convex_lagrangianDom (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Convex ℝ (lagrangianDom H₀) := by
  rw [lagrangianDom_def]
  simpa only [lagrangianEReal_def] using
    TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (H₀ p : EReal)))

/-- Convexity of `lagrangianOf H₀` on its effective domain `lagrangianDom H₀`. -/
theorem convexOn_lagrangianOf (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ConvexOn ℝ (lagrangianDom H₀) (lagrangianOf H₀) := by
  have hc := TauCeti.convexOn_toReal (TauCeti.convex_epigraph_fenchelConjugate
    (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (H₀ p : EReal)))
    (Dynamics.fenchelConjugate_innerₗ_coe_ne_bot H₀)
  refine ⟨convex_lagrangianDom H₀, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [lagrangianOf_def, smul_eq_mul]
  rw [mem_lagrangianDom_iff, lagrangianEReal_def] at hx hy
  simpa only [smul_eq_mul] using hc.2 hx hy ha hb hab

/-- Continuity of `lagrangianOf H₀` on `interior (lagrangianDom H₀)`. -/
theorem continuousOn_lagrangianOf_interior (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContinuousOn (lagrangianOf H₀) (interior (lagrangianDom H₀)) :=
  ((convexOn_lagrangianOf H₀).subset interior_subset
    (convex_lagrangianDom H₀).interior).continuousOn isOpen_interior

/-- Fenchel–Young inequality on `lagrangianDom H₀`: `⟪p, q⟫ - H₀ p ≤ lagrangianOf H₀ q`. -/
theorem fenchel_young_lagrangianOf {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (p : EuclideanSpace ℝ (Fin d)) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ lagrangianDom H₀) :
    ⟪p, q⟫ - H₀ p ≤ lagrangianOf H₀ q := by
  have h := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun z ↦ (H₀ z : EReal)) p q
  rwa [innerₗ_apply_apply, ← EReal.coe_sub, ← lagrangianEReal_def, ← coe_lagrangianOf_eq hq,
    EReal.coe_le_coe_iff] at h

theorem neg_apply_zero_le_lagrangianOf {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ lagrangianDom H₀) : -H₀ 0 ≤ lagrangianOf H₀ q := by
  simpa using fenchel_young_lagrangianOf 0 hq

/-- Superlinear coercive lower bound on `lagrangianOf H₀`: for every slope `M : ℝ`, there exists
`C : ℝ` such that `M * ‖q‖ - C ≤ lagrangianOf H₀ q` for all `q ∈ lagrangianDom H₀`. -/
theorem exists_linear_le_lagrangianOf {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : Continuous H₀) (M : ℝ) :
    ∃ C : ℝ, ∀ q ∈ lagrangianDom H₀, M * ‖q‖ - C ≤ lagrangianOf H₀ q := by
  obtain ⟨C, hC⟩ := Dynamics.exists_linear_le_toReal_fenchelConjugate_innerₗ hH₀ (le_max_right M 0)
  refine ⟨C, fun q hq ↦ ?_⟩
  rw [mem_lagrangianDom_iff, lagrangianEReal_def] at hq
  have h1 := hC q hq; rw [← lagrangianOf_def] at h1
  nlinarith [le_max_left M 0, norm_nonneg q]

/-- Fenchel–Moreau biconjugation `H₀ p = sup_{q ∈ lagrangianDom H₀} (⟪p, q⟫ - lagrangianOf H₀ q)`
for convex Hamiltonians `H₀`. -/
theorem biconjugate_lagrangianOf {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : ConvexOn ℝ Set.univ H₀) (p : EuclideanSpace ℝ (Fin d)) :
    H₀ p = sSup {r : ℝ | ∃ q ∈ lagrangianDom H₀, r = ⟪p, q⟫ - lagrangianOf H₀ q} := by
  obtain ⟨q₀, hq₀, _⟩ := Dynamics.exists_fenchelConjugate_innerₗ_toReal_eq_neg_zero hH₀
  rw [← lagrangianEReal_def, ← mem_lagrangianDom_iff] at hq₀
  refine le_antisymm (EReal.coe_le_coe_iff.mp ?_)
    (csSup_le ⟨_, ⟨q₀, hq₀, rfl⟩⟩ fun _ ⟨q, hq, hr⟩ ↦
      hr ▸ by linarith [fenchel_young_lagrangianOf p hq])
  rw [← congrFun (Dynamics.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ_coe hH₀) p]
  refine TauCeti.fenchelConjugate_le (innerₗ _) fun q ↦ ?_
  by_cases hq : q ∈ lagrangianDom H₀
  · rw [← lagrangianEReal_def, ← coe_lagrangianOf_eq hq, innerₗ_apply_apply, ← EReal.coe_sub,
      EReal.coe_le_coe_iff, real_inner_comm]
    exact le_csSup ⟨H₀ p, by rintro _ ⟨q', hq', rfl⟩; linarith [fenchel_young_lagrangianOf p hq']⟩
      ⟨q, hq, rfl⟩
  · rw [mem_lagrangianDom_iff, not_not, lagrangianEReal_def] at hq
    rw [hq, EReal.sub_top]; exact bot_le

/-- Interval-average Jensen inequality for `lagrangianOf H₀` via Fenchel–Young and linearity of
`intervalIntegral`. -/
theorem lagrangianOf_interval_average_le {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b : ℝ} (hab : a < b) {α : ℝ → EuclideanSpace ℝ (Fin d)}
    (hα_int : IntegrableOn α (Set.Icc a b) volume)
    (hα_dom : ∀ᵐ s ∂volume.restrict (Set.Icc a b), α s ∈ lagrangianDom H₀)
    (hL_int : IntegrableOn (fun s ↦ lagrangianOf H₀ (α s)) (Set.Icc a b) volume) :
    (b - a)⁻¹ • (∫ s in a..b, α s) ∈ lagrangianDom H₀ ∧
      (b - a) * lagrangianOf H₀ ((b - a)⁻¹ • ∫ s in a..b, α s) ≤
        ∫ s in a..b, lagrangianOf H₀ (α s) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set q_bar : EuclideanSpace ℝ (Fin d) := (b - a)⁻¹ • ∫ s in a..b, α s
  have hα_ioc := hα_int.mono_set Set.Ioc_subset_Icc_self
  have h_ereal : lagrangianEReal H₀ q_bar ≤
      (((b - a)⁻¹ * ∫ s in a..b, lagrangianOf H₀ (α s) : ℝ) : EReal) := by
    rw [lagrangianEReal_def]; refine TauCeti.fenchelConjugate_le (innerₗ _) fun p ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hin_int : Integrable (fun s ↦ ⟪p, α s⟫) (volume.restrict (Set.Ioc a b)) := by
      simpa only [innerSL_apply_apply] using (innerSL ℝ p).integrable_comp hα_ioc
    have hint_le := integral_mono_ae (hin_int.sub (integrable_const (H₀ p)))
      (hL_int.mono_set Set.Ioc_subset_Icc_self)
      ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hα_dom).mono
        fun _ hs ↦ fenchel_young_lagrangianOf p hs)
    change (∫ s in Set.Ioc a b, (⟪p, α s⟫ - H₀ p)) ≤ _ at hint_le
    rw [integral_sub hin_int (integrable_const (H₀ p)), integral_inner hα_ioc p, setIntegral_const,
      Real.volume_real_Ioc_of_le hab.le, smul_eq_mul, ← intervalIntegral.integral_of_le hab.le,
      ← intervalIntegral.integral_of_le hab.le] at hint_le
    rw [show ⟪p, q_bar⟫ = (b - a)⁻¹ * ⟪p, ∫ s in a..b, α s⟫ by simp [q_bar, real_inner_smul_right],
      le_inv_mul_iff₀ hba, mul_sub, mul_inv_cancel_left₀ hba.ne']; linarith
  have hmem : q_bar ∈ lagrangianDom H₀ :=
    mem_lagrangianDom_iff.mpr (ne_top_of_le_ne_top (EReal.coe_ne_top _) h_ereal)
  rw [← coe_lagrangianOf_eq hmem, EReal.coe_le_coe_iff, le_inv_mul_iff₀ hba] at h_ereal
  exact ⟨hmem, h_ereal⟩

/-- Under strict convexity of a `C¹` Hamiltonian `H₀`, `lagrangianOf H₀` is `C¹` on
`range (gradient H₀)`. -/
theorem contDiffOn_one_lagrangianOf {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hH₀_diff : Differentiable ℝ H₀) :
    ContDiffOn ℝ 1 (lagrangianOf H₀) (Set.range (gradient H₀)) := by
  simpa only [funext (lagrangianOf_def H₀)] using
    hH₀_sc.contDiffOn_one_fenchelConjugate_toReal hH₀_diff

/-- Under strict convexity of a `C¹` Hamiltonian `H₀`, `lagrangianOf H₀` is strictly convex on
`range (gradient H₀)`. -/
theorem strictConvexOn_lagrangianOf {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hH₀_diff : Differentiable ℝ H₀) :
    StrictConvexOn ℝ (Set.range (gradient H₀)) (lagrangianOf H₀) := by
  simpa only [funext (lagrangianOf_def H₀)] using
    hH₀_sc.strictConvexOn_fenchelConjugate_toReal hH₀_diff

/-- `HasGradientAt` for `lagrangianOf H₀` at `gradient H₀ p`. -/
theorem hasGradientAt_lagrangianOf {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hH₀_diff : Differentiable ℝ H₀)
    (p : EuclideanSpace ℝ (Fin d)) : HasGradientAt (lagrangianOf H₀) p (gradient H₀ p) := by
  simpa only [funext (lagrangianOf_def H₀)] using
    hH₀_sc.hasGradientAt_fenchelConjugate_toReal hH₀_diff p

theorem gradient_lagrangianOf_gradient {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hH₀_diff : Differentiable ℝ H₀)
    (p : EuclideanSpace ℝ (Fin d)) : gradient (lagrangianOf H₀) (gradient H₀ p) = p :=
  (hasGradientAt_lagrangianOf hH₀_sc hH₀_diff p).gradient

theorem gradient_gradient_lagrangianOf {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hH₀_diff : Differentiable ℝ H₀)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ Set.range (gradient H₀)) :
    gradient H₀ (gradient (lagrangianOf H₀) q) = q := by
  obtain ⟨p, rfl⟩ := hq; rw [gradient_lagrangianOf_gradient hH₀_sc hH₀_diff p]

/-- For superlinear continuous Hamiltonians (`H₀ p / ‖p‖ → +∞` along `cocompact`), the dual
effective domain is all of `EuclideanSpace ℝ (Fin d)`. -/
theorem lagrangianDom_eq_univ_of_superlinear {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_cont : Continuous H₀)
    (hsup : Tendsto (fun p ↦ H₀ p / ‖p‖) (cocompact (EuclideanSpace ℝ (Fin d))) atTop) :
    lagrangianDom H₀ = Set.univ := by
  ext q; simp only [mem_lagrangianDom_iff, mem_univ, iff_true, lagrangianEReal_def]
  obtain ⟨K, hK_cpt, hK_sub⟩ := Filter.mem_cocompact.mp (hsup.eventually_ge_atTop ‖q‖)
  obtain ⟨p₀, -, hp₀⟩ := (hK_cpt.union (isCompact_closedBall 0 1)).exists_isMaxOn
    ⟨0, Or.inr (mem_closedBall_self zero_le_one)⟩
    ((continuous_id.inner continuous_const).sub hH₀_cont).continuousOn
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (max (⟪p₀, q⟫ - H₀ p₀) 0))
    (TauCeti.fenchelConjugate_le (innerₗ _) fun p ↦ ?_)
  rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  by_cases hp : p ∈ K ∪ closedBall 0 1
  · exact (hp₀ hp).trans (le_max_left _ 0)
  · have hp_pos : 0 < ‖p‖ := zero_lt_one.trans (by
      have : p ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := fun h ↦ hp (Or.inr h)
      rwa [mem_closedBall, dist_zero_right, not_le] at this)
    have hmul := (le_div_iff₀ hp_pos).mp (hK_sub fun h ↦ hp (Or.inl h))
    linarith [real_inner_le_norm p q, le_max_right (⟪p₀, q⟫ - H₀ p₀) 0]

end DualLagrangian

/-! ### Backward Separable Hamilton–Jacobi Viscosity Solutions -/

section BackwardHJ

variable {d : ℕ}

/-- Periodic viscosity solution of the backward separable terminal-value problem `\eqref{HJb}`
`-\partial_t u + H₀(Du) - V(x) = 0` on `(0, T) × ℝ^d` with `ℤ^d`-periodicity and terminal datum
`u(T, ·) = g`. -/
def IsBackwardSeparableHJSolution (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc 0 T, Dynamics.IsLatticePeriodic (u t)) ∧ (∀ x, u T x = g x) ∧
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun x p ↦ H₀ p - V x) (Set.Ioo 0 T) Set.univ
      (fun s x ↦ u (T - s) x)

lemma isBackwardSeparableHJSolution_def (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBackwardSeparableHJSolution H₀ V g T u =
      (ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc 0 T, Dynamics.IsLatticePeriodic (u t)) ∧ (∀ x, u T x = g x) ∧
        TauCeti.PDE.IsEvolutiveHJSolutionOn (fun x p ↦ H₀ p - V x) (Set.Ioo 0 T) Set.univ
          (fun s x ↦ u (T - s) x)) := by
  rw [IsBackwardSeparableHJSolution]

@[simp, grind =]
lemma isBackwardSeparableHJSolution_iff {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsBackwardSeparableHJSolution H₀ V g T u ↔
      ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc 0 T, Dynamics.IsLatticePeriodic (u t)) ∧ (∀ x, u T x = g x) ∧
        TauCeti.PDE.IsEvolutiveHJSolutionOn (fun x p ↦ H₀ p - V x) (Set.Ioo 0 T) Set.univ
          (fun s x ↦ u (T - s) x) := by
  rw [isBackwardSeparableHJSolution_def]

private lemma timeRev_contDiffAt {T : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) :
    ContDiffAt ℝ 1 (Function.uncurry fun s x ↦ φ (T - s) x) (T - t₀, x₀) :=
  (show ContDiffAt ℝ 1 (Function.uncurry φ) ((fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
    (T - q.1, q.2)) (T - t₀, x₀)) from by simpa only [sub_sub_cancel] using hφ).comp
    (T - t₀, x₀) ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffAt

private lemma timeRev_deriv {T : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀)) :
    deriv (fun s ↦ φ (T - s) x₀) (T - t₀) = -deriv (fun t ↦ φ t x₀) t₀ := by
  have hline : HasDerivAt (fun t : ℝ ↦ (t, x₀)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) t₀ :=
    (hasDerivAt_id' t₀).prodMk (hasDerivAt_const t₀ x₀)
  have hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ := by
    change DifferentiableAt ℝ ((Function.uncurry φ) ∘ fun t ↦ (t, x₀)) t₀
    exact (hφ.hasFDerivAt.comp_hasDerivAt t₀ hline).differentiableAt
  have hφt' : HasDerivAt (fun t ↦ φ t x₀) (deriv (fun t ↦ φ t x₀) t₀) (T - (T - t₀)) := by
    rw [sub_sub_cancel]; exact hφt.hasDerivAt
  simpa [Function.comp_def] using
    (hφt'.comp (T - t₀) ((hasDerivAt_const (T - t₀) T).sub (hasDerivAt_id' (T - t₀)))).deriv

private lemma touchesAbove_timeRev {T : ℝ} {u φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (ht : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ u φ t₀ x₀) :
    TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ
      (fun s x ↦ u (T - s) x) (fun s x ↦ φ (T - s) x) (T - t₀) x₀ := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht ⊢; rcases ht with ⟨ht₀, _, heq, hle⟩
  rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)] at hle
  have htend : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (T - q.1, q.2))
      (𝓝 (T - t₀, x₀)) (𝓝 (t₀, x₀)) :=
    Continuous.tendsto' (by fun_prop) (T - t₀, x₀) (t₀, x₀) (by ext <;> simp)
  exact ⟨⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩, trivial, by simpa using heq,
    (htend.eventually hle).filter_mono nhdsWithin_le_nhds⟩

private lemma touchesBelow_timeRev {T : ℝ} {u φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (ht : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ u φ t₀ x₀) :
    TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ
      (fun s x ↦ u (T - s) x) (fun s x ↦ φ (T - s) x) (T - t₀) x₀ :=
  TauCeti.PDE.touchesEvoFromBelowOn_iff_neg.mpr
    (touchesAbove_timeRev (TauCeti.PDE.touchesEvoFromBelowOn_iff_neg.mp ht))

/-- Direct space-time test-function touching characterization of
`IsBackwardSeparableHJSolution`: `-∂_t φ + H₀(∇φ) - V(x) ≤ 0` when touched from above and `≥ 0`
when touched from below on `(0, T) × ℝ^d`. -/
theorem isBackwardSeparableHJSolution_iff_touches {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsBackwardSeparableHJSolution H₀ V g T u ↔
      ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc 0 T, Dynamics.IsLatticePeriodic (u t)) ∧ (∀ x, u T x = g x) ∧
        (∀ t₀ x₀ (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
          ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
          TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ u φ t₀ x₀ →
          -deriv (fun t ↦ φ t x₀) t₀ + H₀ (gradient (φ t₀) x₀) - V x₀ ≤ 0) ∧
        (∀ t₀ x₀ (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
          ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
          TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ u φ t₀ x₀ →
          0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + H₀ (gradient (φ t₀) x₀) - V x₀) := by
  rw [isBackwardSeparableHJSolution_iff, TauCeti.PDE.isEvolutiveHJSolutionOn_iff,
    TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff, TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr ⟨fun hsub t₀ x₀ φ hφ ht ↦ ?_, fun hsub s₀ x₀ ψ hψ ht ↦ ?_⟩
      ⟨fun hsup t₀ x₀ φ hφ ht ↦ ?_, fun hsup s₀ x₀ ψ hψ ht ↦ ?_⟩
  · have h := hsub (T - t₀) x₀ _ (timeRev_contDiffAt hφ) (touchesAbove_timeRev ht)
    rw [timeRev_deriv (hφ.differentiableAt one_ne_zero), sub_sub_cancel] at h; linarith
  · have h := hsub (T - s₀) x₀ _ (timeRev_contDiffAt hψ)
      (by simpa only [sub_sub_cancel] using touchesAbove_timeRev ht)
    rw [timeRev_deriv (hψ.differentiableAt one_ne_zero), sub_sub_cancel] at h; linarith
  · have h := hsup (T - t₀) x₀ _ (timeRev_contDiffAt hφ) (touchesBelow_timeRev ht)
    rw [timeRev_deriv (hφ.differentiableAt one_ne_zero), sub_sub_cancel] at h; linarith
  · have h := hsup (T - s₀) x₀ _ (timeRev_contDiffAt hψ)
      (by simpa only [sub_sub_cancel] using touchesBelow_timeRev ht)
    rw [timeRev_deriv (hψ.differentiableAt one_ne_zero), sub_sub_cancel] at h; linarith

/-- At any interior differentiability point `(t₀, x₀) ∈ (0, T) × ℝ^d`, a backward separable HJ
viscosity solution satisfies `-∂_t u(t₀, x₀) + H₀(∇u(t₀, x₀)) - V(x₀) = 0` classically. -/
theorem IsBackwardSeparableHJSolution.neg_deriv_add_eq_zero
    {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} (hH₀ : Continuous H₀) (hV : Continuous V)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsBackwardSeparableHJSolution H₀ V g T u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T) (x₀ : EuclideanSpace ℝ (Fin d))
    (hdiff : DifferentiableAt ℝ (Function.uncurry u) (t₀, x₀)) :
    -deriv (fun t ↦ u t x₀) t₀ + H₀ (gradient (u t₀) x₀) - V x₀ = 0 := by
  let rev : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) := fun q ↦ (T - q.1, q.2)
  have hmap : ContDiff ℝ 1 rev := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hw_cont : ContinuousOn (Function.uncurry fun s x ↦ u (T - s) x) (Set.Ioo 0 T ×ˢ Set.univ) :=
    hu.1.comp hmap.continuous.continuousOn
      fun q hq ↦ ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, trivial⟩
  have hdiff_at : DifferentiableAt ℝ (Function.uncurry u) (rev (T - t₀, x₀)) := by
    simpa only [rev, sub_sub_cancel] using hdiff
  have hw_diff : DifferentiableAt ℝ (Function.uncurry fun s x ↦ u (T - s) x) (T - t₀, x₀) :=
    hdiff_at.comp (T - t₀, x₀) (hmap.differentiable one_ne_zero _)
  have hpde := deriv_add_eq_zero_of_isEvolutiveHJSolutionOn_of_differentiableAt
    ((hH₀.comp continuous_snd).sub (hV.comp continuous_fst)) isOpen_Ioo hw_cont hu.2.2.2
    ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩ x₀ hw_diff
  rw [timeRev_deriv hdiff, sub_sub_cancel] at hpde; linarith

/-- Uniqueness for periodic viscosity solutions of the backward separable HJ equation `\eqref{HJb}`
on `[0, T] × ℝ^d` (`0 < T`). -/
theorem IsBackwardSeparableHJSolution.eq_of_isBackwardSeparableHJSolution
    {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} (hH₀ : Continuous H₀) (hV_cont : Continuous V)
    (hV_per : Dynamics.IsLatticePeriodic V) {T : ℝ} (hT : 0 < T)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : IsBackwardSeparableHJSolution H₀ V g T u₁)
    (hu₂ : IsBackwardSeparableHJSolution H₀ V g T u₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    u₁ t x = u₂ t x := by
  let rev : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) := fun q ↦ (T - q.1, q.2)
  have hmap : Continuous rev := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hmaps : MapsTo rev (Set.Icc 0 T ×ˢ Set.univ) (Set.Icc 0 T ×ˢ Set.univ) :=
    fun q hq ↦ ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, trivial⟩
  have h1 : ContinuousOn (Function.uncurry fun s x ↦ u₁ (T - s) x) (Set.Icc 0 T ×ˢ Set.univ) :=
    hu₁.1.comp hmap.continuousOn hmaps
  have h2 : ContinuousOn (Function.uncurry fun s x ↦ u₂ (T - s) x) (Set.Icc 0 T ×ˢ Set.univ) :=
    hu₂.1.comp hmap.continuousOn hmaps
  have heq := Dynamics.eq_of_isEvolutiveHJSolutionOn_periodic hH₀ hV_cont hV_per hT h1 h2
    (fun s hs ↦ hu₁.2.1 (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (fun s hs ↦ hu₂.2.1 (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    hu₁.2.2.2 hu₂.2.2.2 (fun y ↦ by rw [sub_zero, hu₁.2.2.1 y, hu₂.2.2.1 y])
    (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x
  simpa only [sub_sub_cancel] using heq

end BackwardHJ

/-! ### Continuous-Time Bolza Control Problem and Viscosity Identification -/

section BolzaControl

variable {d : ℕ}

private lemma exists_bound_of_isLatticePeriodic {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_per : Dynamics.IsLatticePeriodic f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ M :=
  hf_per.exists_abs_le hf_cont

/-- Controlled trajectory `X^{x, t}[α](s) = x - ∫ r in t..s, α r` for `\eqref{dyn}`. -/
def bolzaTrajectory (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  x - ∫ r in t..s, α r

lemma bolzaTrajectory_def (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    bolzaTrajectory x t α s = x - ∫ r in t..s, α r := by
  rw [bolzaTrajectory]

@[simp, grind =]
lemma bolzaTrajectory_apply (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    bolzaTrajectory x t α s = x - ∫ r in t..s, α r := by
  rw [bolzaTrajectory_def]

lemma bolzaTrajectory_self (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin d)) : bolzaTrajectory x t α t = x := by
  simp [bolzaTrajectory_apply]

lemma bolzaTrajectory_intShift (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    bolzaTrajectory (Dynamics.intShift k x) t α s =
      Dynamics.intShift k (bolzaTrajectory x t α s) := by
  simp only [bolzaTrajectory_apply, Dynamics.intShift_def]; abel

lemma bolzaTrajectory_sub_bolzaTrajectory (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    bolzaTrajectory x t α s - bolzaTrajectory y t α s = x - y := by
  simp only [bolzaTrajectory_apply]; abel

/-- Admissibility on `Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T))`:
a.e. membership in `lagrangianDom H₀` (guarding against `(⊤ : EReal).toReal = 0`) and integrability
of `lagrangianOf H₀ ∘ α` on `[t, T]`. -/
def bolzaAdmissible (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t T : ℝ)
    (α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T))) : Prop :=
  (∀ᵐ s ∂volume.restrict (Set.Icc t T),
      (α : ℝ → EuclideanSpace ℝ (Fin d)) s ∈ lagrangianDom H₀) ∧
    IntegrableOn (fun s ↦ lagrangianOf H₀ ((α : ℝ → EuclideanSpace ℝ (Fin d)) s))
      (Set.Icc t T) volume

lemma bolzaAdmissible_def (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t T : ℝ)
    (α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T))) :
    bolzaAdmissible H₀ t T α =
      ((∀ᵐ s ∂volume.restrict (Set.Icc t T),
          (α : ℝ → EuclideanSpace ℝ (Fin d)) s ∈ lagrangianDom H₀) ∧
        IntegrableOn (fun s ↦ lagrangianOf H₀ ((α : ℝ → EuclideanSpace ℝ (Fin d)) s))
          (Set.Icc t T) volume) := by
  rw [bolzaAdmissible]

@[simp, grind =]
lemma bolzaAdmissible_iff {H₀ : EuclideanSpace ℝ (Fin d) → ℝ} {t T : ℝ}
    {α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T))} :
    bolzaAdmissible H₀ t T α ↔
      (∀ᵐ s ∂volume.restrict (Set.Icc t T),
          (α : ℝ → EuclideanSpace ℝ (Fin d)) s ∈ lagrangianDom H₀) ∧
        IntegrableOn (fun s ↦ lagrangianOf H₀ ((α : ℝ → EuclideanSpace ℝ (Fin d)) s))
          (Set.Icc t T) volume := by
  rw [bolzaAdmissible_def]

theorem bolzaAdmissible_zero {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : IsPaperHamiltonian H₀) (t T : ℝ) : bolzaAdmissible H₀ t T 0 := by
  have hz := Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T))
  rw [bolzaAdmissible_iff]
  exact ⟨hz.mono fun s hs ↦ hs ▸ zero_mem_lagrangianDom hH₀,
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).congr_fun_ae
      (hz.symm.mono fun s hs ↦ congrArg (lagrangianOf H₀) hs)⟩

/-- When `lagrangianDom H₀ = Set.univ` (superlinear `H₀`), the domain condition in
`bolzaAdmissible` holds automatically for all `L²` controls. -/
theorem bolzaAdmissible_iff_integrableOn_of_lagrangianDom_eq_univ
    {H₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hdom : lagrangianDom H₀ = Set.univ) {t T : ℝ}
    {α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T))} :
    bolzaAdmissible H₀ t T α ↔
      IntegrableOn (fun s ↦ lagrangianOf H₀ ((α : ℝ → EuclideanSpace ℝ (Fin d)) s))
        (Set.Icc t T) volume := by simp [bolzaAdmissible_iff, hdom]

/-- Continuous-time Bolza cost functional `J(α; x, t)` from `\eqref{cost}`. -/
def bolzaCost (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ s in t..T, (lagrangianOf H₀ (α s) + V (bolzaTrajectory x t α s))) +
    g (bolzaTrajectory x t α T)

lemma bolzaCost_def (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin d)) :
    bolzaCost H₀ V g T x t α =
      (∫ s in t..T, (lagrangianOf H₀ (α s) + V (bolzaTrajectory x t α s))) +
        g (bolzaTrajectory x t α T) := by
  rw [bolzaCost]

@[simp, grind =]
lemma bolzaCost_apply (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin d)) :
    bolzaCost H₀ V g T x t α =
      (∫ s in t..T, (lagrangianOf H₀ (α s) + V (bolzaTrajectory x t α s))) +
        g (bolzaTrajectory x t α T) := by
  rw [bolzaCost_def]

/-- Continuous-time Bolza value function `u(x, t) = inf_{α ∈ A(t)} J(α; x, t)` from
`\eqref{value}` (taking `(t, x)` order matching `IsBackwardSeparableHJSolution`). -/
def bolzaValue (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (T t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T)),
    bolzaAdmissible H₀ t T α ∧ r = bolzaCost H₀ V g T x t α}

lemma bolzaValue_def (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (T t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bolzaValue H₀ V g T t x =
      sInf {r : ℝ | ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T)),
        bolzaAdmissible H₀ t T α ∧ r = bolzaCost H₀ V g T x t α} := by
  rw [bolzaValue]

/-- Terminal condition `bolzaValue H₀ V g T T x = g x` at `t = T`. -/
theorem bolzaValue_terminal {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : IsPaperHamiltonian H₀) (V g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : bolzaValue H₀ V g T T x = g x := by
  have hcost : ∀ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc T T)),
      bolzaCost H₀ V g T x T α = g x := fun _ ↦ by simp [bolzaCost_apply]
  rw [bolzaValue_def]
  refine le_antisymm (csInf_le ⟨g x, by rintro _ ⟨α, -, rfl⟩; rw [hcost]⟩
    ⟨0, bolzaAdmissible_zero hH₀ T T, (hcost 0).symm⟩)
    (le_csInf ⟨g x, ⟨0, bolzaAdmissible_zero hH₀ T T, (hcost 0).symm⟩⟩
      (by rintro _ ⟨α, -, rfl⟩; rw [hcost]))

private lemma exists_bolzaAdmissible_lt {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : IsPaperHamiltonian H₀) (T t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T)),
      bolzaAdmissible H₀ t T α ∧ bolzaCost H₀ V g T x t α < bolzaValue H₀ V g T t x + ε := by
  have hne : {r : ℝ | ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T)),
      bolzaAdmissible H₀ t T α ∧ r = bolzaCost H₀ V g T x t α}.Nonempty :=
    ⟨_, ⟨0, bolzaAdmissible_zero hH₀ t T, rfl⟩⟩
  rw [bolzaValue_def]
  rcases exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε) with ⟨_, ⟨α, hα, rfl⟩, h⟩
  exact ⟨α, hα, h⟩

private lemma integrableOn_pot_bolzaTrajectory {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Continuous V) {f : ℝ → EuclideanSpace ℝ (Fin d)} {t T : ℝ} (htT : t ≤ T)
    (hf : IntegrableOn f (Set.Icc t T) volume) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun s ↦ V (bolzaTrajectory x t f s)) (Set.Icc t T) volume := by
  have hprim : ContinuousOn (fun s ↦ ∫ r in t..s, f r) (Set.uIcc t T) :=
    intervalIntegral.continuousOn_primitive_interval (by simpa only [Set.uIcc_of_le htT] using hf)
  rw [Set.uIcc_of_le htT] at hprim
  exact (hV.comp_continuousOn (continuousOn_const.sub hprim)).integrableOn_Icc

private lemma intervalIntegrable_runCost {H₀ V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Continuous V) {f : ℝ → EuclideanSpace ℝ (Fin d)} {t s : ℝ} (hts : t ≤ s)
    (hf_int : IntegrableOn f (Set.Icc t s) volume)
    (hf_L : IntegrableOn (fun τ ↦ lagrangianOf H₀ (f τ)) (Set.Icc t s) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable (fun τ ↦ lagrangianOf H₀ (f τ) + V (bolzaTrajectory x t f τ))
      volume t s :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr hf_L).add
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr
      (integrableOn_pot_bolzaTrajectory hV hts hf_int x))

private lemma bolzaCongr_ae {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {t T : ℝ} (htT : t ≤ T) {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hae : f₁ =ᵐ[volume.restrict (Set.Icc t T)] f₂) :
    (∀ x s, s ∈ Set.Icc t T → bolzaTrajectory x t f₁ s = bolzaTrajectory x t f₂ s) ∧
    (∀ V g x, bolzaCost H₀ V g T x t f₁ = bolzaCost H₀ V g T x t f₂) := by
  have htr : ∀ x s, s ∈ Set.Icc t T → bolzaTrajectory x t f₁ s = bolzaTrajectory x t f₂ s :=
    fun x s hs ↦ by
      simp only [bolzaTrajectory_apply, intervalIntegral.integral_of_le hs.1]
      exact congrArg (x - ·) (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2)) hae))
  refine ⟨htr, fun V g x ↦ ?_⟩
  simp only [bolzaCost_apply, intervalIntegral.integral_of_le htT, htr x T (right_mem_Icc.mpr htT)]
  refine congrArg (· + _) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae,
    ae_restrict_mem measurableSet_Ioc] with s hsEq hsIoc
  rw [hsEq, htr x s (Set.Ioc_subset_Icc_self hsIoc)]

private lemma bolzaCleanRep {H₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hH₀ : IsPaperHamiltonian H₀)
    {t T : ℝ} (htT : t ≤ T)
    (α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T)))
    (hα : bolzaAdmissible H₀ t T α) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin d),
      (∀ s, f s ∈ lagrangianDom H₀) ∧ MemLp f 2 (volume.restrict (Set.Icc t T)) ∧
      IntegrableOn f (Set.Icc t T) volume ∧
      IntegrableOn (fun s ↦ lagrangianOf H₀ (f s)) (Set.Icc t T) volume ∧
      (∀ x s, s ∈ Set.Icc t T → bolzaTrajectory x t α s = bolzaTrajectory x t f s) ∧
      (∀ V g x, bolzaCost H₀ V g T x t α = bolzaCost H₀ V g T x t f) := by
  classical
  have : IsFiniteMeasure (volume.restrict (Set.Icc t T)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    if s ∈ Set.Icc t T ∧ (α : ℝ → EuclideanSpace ℝ (Fin d)) s ∈ lagrangianDom H₀ then
      (α : ℝ → EuclideanSpace ℝ (Fin d)) s else 0
  have hf_ae : (α : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Set.Icc t T)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, (bolzaAdmissible_iff.mp hα).1]
      with s hsIcc hsdom
    exact (ite_eq_left ⟨hsIcc, hsdom⟩).symm
  obtain ⟨htraj, hcost⟩ := bolzaCongr_ae (H₀ := H₀) htT hf_ae
  exact ⟨f, fun s ↦ by dsimp only [f]; split_ifs with h; exacts [h.2, zero_mem_lagrangianDom hH₀],
    (Lp.memLp α).ae_eq hf_ae, ((Lp.memLp α).integrable one_le_two).congr hf_ae,
    (bolzaAdmissible_iff.mp hα).2.congr_fun_ae
      (hf_ae.mono fun _ hs ↦ congrArg (lagrangianOf H₀) hs),
    htraj, hcost⟩

private lemma exists_lp_of_memLp {H₀ : EuclideanSpace ℝ (Fin d) → ℝ} {t T : ℝ} (htT : t ≤ T)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf_lp : MemLp f 2 (volume.restrict (Set.Icc t T)))
    (hf_dom : ∀ s ∈ Set.Icc t T, f s ∈ lagrangianDom H₀)
    (hf_L : IntegrableOn (fun s ↦ lagrangianOf H₀ (f s)) (Set.Icc t T) volume) :
    ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T)),
      bolzaAdmissible H₀ t T α ∧
        (∀ x s, s ∈ Set.Icc t T → bolzaTrajectory x t α s = bolzaTrajectory x t f s) ∧
        (∀ V g x, bolzaCost H₀ V g T x t α = bolzaCost H₀ V g T x t f) := by
  have hae := hf_lp.coeFn_toLp
  obtain ⟨htraj, hcost⟩ := bolzaCongr_ae (H₀ := H₀) htT hae
  refine ⟨hf_lp.toLp f, bolzaAdmissible_iff.mpr ⟨?_, hf_L.congr_fun_ae
    (hae.symm.mono fun _ hs ↦ congrArg (lagrangianOf H₀) hs)⟩, htraj, hcost⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with s hsIcc hsEq
  exact hsEq ▸ hf_dom s hsIcc

private lemma bolzaCost_lower_bound {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_cont : Continuous V) {Mv Mg : ℝ} (hMv : ∀ x, |V x| ≤ Mv) (hMg : ∀ x, |g x| ≤ Mg)
    {T t : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin d))
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf_dom : ∀ s, f s ∈ lagrangianDom H₀)
    (hf_int : IntegrableOn f (Set.Icc t T) volume)
    (hf_L : IntegrableOn (fun s ↦ lagrangianOf H₀ (f s)) (Set.Icc t T) volume) :
    (T - t) * (-H₀ 0 - Mv) - Mg ≤ bolzaCost H₀ V g T x t f := by
  rw [bolzaCost_apply]
  have hi := intervalIntegral.integral_mono_on htT (intervalIntegrable_const (c := -H₀ 0 - Mv))
    (intervalIntegrable_runCost hV_cont htT hf_int hf_L x) fun s _ ↦ by
      linarith [neg_apply_zero_le_lagrangianOf (hf_dom s),
        (abs_le.mp (hMv (bolzaTrajectory x t f s))).1]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith [(abs_le.mp (hMg (bolzaTrajectory x t f T))).1]

private lemma bddBelow_bolzaSet {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T)),
      bolzaAdmissible H₀ t T α ∧ r = bolzaCost H₀ V g T x t α} := by
  obtain ⟨Mv, -, hMv⟩ := exists_bound_of_isLatticePeriodic hV.continuous hV.isLatticePeriodic
  obtain ⟨Mg, -, hMg⟩ := exists_bound_of_isLatticePeriodic hg.continuous hg.isLatticePeriodic
  refine ⟨(T - t) * (-H₀ 0 - Mv) - Mg, fun _ ⟨α, hα, hr⟩ ↦ ?_⟩
  obtain ⟨f, hf_dom, -, hf_int, hf_L, -, hcost⟩ := bolzaCleanRep hH₀ htT α hα
  rw [hr, hcost V g x]; exact bolzaCost_lower_bound hV.continuous hMv hMg htT x hf_dom hf_int hf_L

private lemma bolzaValue_lower_bound {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V) {Mv Mg : ℝ}
    (hMv : ∀ x, |V x| ≤ Mv) (hMg : ∀ x, |g x| ≤ Mg) {T s : ℝ} (hsT : s ≤ T)
    (y : EuclideanSpace ℝ (Fin d)) : (T - s) * (-H₀ 0 - Mv) - Mg ≤ bolzaValue H₀ V g T s y := by
  rw [bolzaValue_def]
  refine le_csInf ⟨_, ⟨0, bolzaAdmissible_zero hH₀ s T, rfl⟩⟩ fun _ ⟨α, hα, hr⟩ ↦ ?_
  obtain ⟨f, hf_dom, -, hf_int, hf_L, -, hcost⟩ := bolzaCleanRep hH₀ hsT α hα
  rw [hr, hcost V g y]; exact bolzaCost_lower_bound hV.continuous hMv hMg hsT y hf_dom hf_int hf_L

private lemma bddBelow_bolzaDPPSet {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t s : ℝ} (hts : t ≤ s) (hsT : s ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t s)),
      bolzaAdmissible H₀ t s α ∧
        r = (∫ τ in t..s, (lagrangianOf H₀ ((α : ℝ → _) τ) +
          V (bolzaTrajectory x t α τ))) + bolzaValue H₀ V g T s (bolzaTrajectory x t α s)} := by
  obtain ⟨Mv, -, hMv⟩ := exists_bound_of_isLatticePeriodic hV.continuous hV.isLatticePeriodic
  obtain ⟨Mg, -, hMg⟩ := exists_bound_of_isLatticePeriodic hg.continuous hg.isLatticePeriodic
  refine ⟨(T - t) * (-H₀ 0 - Mv) - Mg, fun _ ⟨α₁, hα₁, hr⟩ ↦ ?_⟩
  obtain ⟨f₁, hf₁_dom, -, hf₁_int, hf₁_L, htraj₁, hcost₁⟩ := bolzaCleanRep hH₀ hts α₁ hα₁
  have hrun := bolzaCost_lower_bound hV.continuous hMv (fun _ : EuclideanSpace ℝ (Fin d) ↦
    show |(0 : ℝ)| ≤ 0 by simp) hts x hf₁_dom hf₁_int hf₁_L (g := 0)
  have heq : (∫ τ in t..s, (lagrangianOf H₀ ((α₁ : ℝ → _) τ) +
        V (bolzaTrajectory x t α₁ τ))) = bolzaCost H₀ V 0 s x t f₁ := by
    simpa [bolzaCost_apply] using hcost₁ V 0 x
  rw [hr, heq, htraj₁ x s (right_mem_Icc.mpr hts)]
  linarith [bolzaValue_lower_bound hH₀ hV hMv hMg hsT (bolzaTrajectory x t f₁ s)]

private lemma bolzaValue_le_of_memLp {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t : ℝ} (htT : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf_lp : MemLp f 2 (volume.restrict (Set.Icc t T)))
    (hf_dom : ∀ s ∈ Set.Icc t T, f s ∈ lagrangianDom H₀)
    (hf_L : IntegrableOn (fun s ↦ lagrangianOf H₀ (f s)) (Set.Icc t T) volume) :
    bolzaValue H₀ V g T t x ≤ bolzaCost H₀ V g T x t f := by
  obtain ⟨α, hadm, -, hcost⟩ := exists_lp_of_memLp htT hf_lp hf_dom hf_L
  rw [bolzaValue_def, ← hcost V g x]
  exact csInf_le (bddBelow_bolzaSet hH₀ hV hg htT x) ⟨α, hadm, rfl⟩

private lemma bolzaCost_split {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Continuous V)
    {T t s : ℝ} (hts : t ≤ s) (hsT : s ≤ T) (x : EuclideanSpace ℝ (Fin d))
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf_int : IntegrableOn f (Set.Icc t T) volume)
    (hf_L : IntegrableOn (fun τ ↦ lagrangianOf H₀ (f τ)) (Set.Icc t T) volume) :
    (∀ τ ∈ Set.Icc s T,
      bolzaTrajectory x t f τ = bolzaTrajectory (bolzaTrajectory x t f s) s f τ) ∧
    bolzaCost H₀ V g T x t f =
      (∫ τ in t..s, (lagrangianOf H₀ (f τ) + V (bolzaTrajectory x t f τ))) +
        bolzaCost H₀ V g T (bolzaTrajectory x t f s) s f := by
  have htT : t ≤ T := hts.trans hsT
  have htraj_sT : ∀ τ ∈ Set.Icc s T,
      bolzaTrajectory x t f τ = bolzaTrajectory (bolzaTrajectory x t f s) s f τ := fun τ hτ ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (f := f) (a := t) (b := s)
      (c := τ) ((intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr
        (hf_int.mono_set (Set.Icc_subset_Icc_right hsT)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (hf_int.mono_set (fun r hr ↦ ⟨hts.trans hr.1, hr.2.trans hτ.2⟩)))
    simp only [bolzaTrajectory_apply, ← hadj]; abel
  refine ⟨htraj_sT, ?_⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals (a := t) (b := s) (c := T)
    (intervalIntegrable_runCost hV hts (hf_int.mono_set (Set.Icc_subset_Icc_right hsT))
      (hf_L.mono_set (Set.Icc_subset_Icc_right hsT)) x)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hsT).mpr
      (((hf_L.mono_set (Set.Icc_subset_Icc_left hts)).add
        ((integrableOn_pot_bolzaTrajectory hV htT hf_int x).mono_set
          (Set.Icc_subset_Icc_left hts))).congr_fun (fun _ _ ↦ rfl) measurableSet_Icc))
  have hi₂ : (∫ τ in s..T, (lagrangianOf H₀ (f τ) + V (bolzaTrajectory x t f τ))) =
      ∫ τ in s..T, (lagrangianOf H₀ (f τ) +
        V (bolzaTrajectory (bolzaTrajectory x t f s) s f τ)) := by
    simp only [intervalIntegral.integral_of_le hsT]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
      by rw [htraj_sT τ (Set.Ioc_subset_Icc_self hτ)]
  rw [bolzaCost_apply, ← hadj, hi₂, htraj_sT T (right_mem_Icc.mpr hsT), bolzaCost_apply, add_assoc]

/-- Dynamic programming principle for `bolzaValue` on `t ≤ s ≤ T`. -/
theorem bolzaValue_dpp {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t s : ℝ} (hts : t ≤ s) (hsT : s ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    bolzaValue H₀ V g T t x =
      sInf {r : ℝ | ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t s)),
        bolzaAdmissible H₀ t s α ∧
          r = (∫ τ in t..s, (lagrangianOf H₀ ((α : ℝ → _) τ) +
            V (bolzaTrajectory x t α τ))) +
            bolzaValue H₀ V g T s (bolzaTrajectory x t α s)} := by
  have htT : t ≤ T := hts.trans hsT
  have hbdd_rhs := bddBelow_bolzaDPPSet hH₀ hV hg hts hsT x
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨0, bolzaAdmissible_zero hH₀ t s, rfl⟩⟩ fun _ ⟨α₁, hα₁, hr⟩ ↦ ?_
    obtain ⟨f₁, hf₁_dom, hf₁_lp, _, hf₁_L, htraj₁, hcost₁⟩ := bolzaCleanRep hH₀ hts α₁ hα₁
    have heq_run : (∫ τ in t..s, (lagrangianOf H₀ ((α₁ : ℝ → _) τ) +
          V (bolzaTrajectory x t α₁ τ))) =
        ∫ τ in t..s, (lagrangianOf H₀ (f₁ τ) + V (bolzaTrajectory x t f₁ τ)) := by
      simpa [bolzaCost_apply] using hcost₁ V 0 x
    rw [hr, heq_run, htraj₁ x s (right_mem_Icc.mpr hts)]
    set y := bolzaTrajectory x t f₁ s
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨α₂, hα₂, hα₂_lt⟩ := exists_bolzaAdmissible_lt hH₀ T s y hε
    obtain ⟨f₂, hf₂_dom, hf₂_lp, -, hf₂_L, -, hcost₂⟩ := bolzaCleanRep hH₀ hsT α₂ hα₂
    rw [hcost₂ V g y] at hα₂_lt
    let f : ℝ → EuclideanSpace ℝ (Fin d) := (Set.Iic s).piecewise f₁ f₂
    have hf_dom : ∀ τ ∈ Set.Icc t T, f τ ∈ lagrangianDom H₀ := fun τ _ ↦ by
      dsimp only [f, Set.piecewise]; split_ifs <;> [exact hf₁_dom τ; exact hf₂_dom τ]
    have hf_eq₁ : Set.EqOn f f₁ (Set.Icc t s) := fun τ hτ ↦ Set.piecewise_eq_of_mem _ _ _ hτ.2
    have hf_eq₂ : Set.EqOn f f₂ (Set.Ioc s T) :=
      fun τ hτ ↦ Set.piecewise_eq_of_notMem _ _ _ (not_le.mpr hτ.1)
    have hres₁ : (volume.restrict (Set.Icc t T)).restrict (Set.Iic s) =
        volume.restrict (Set.Icc t s) := by
      rw [Measure.restrict_restrict measurableSet_Iic]; congr 1; ext τ
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨h, ⟨ht', _⟩⟩ ↦ ⟨ht', h⟩, fun ⟨ht', hs'⟩ ↦ ⟨hs', ⟨ht', hs'.trans hsT⟩⟩⟩
    have hres₂ : (volume.restrict (Set.Icc t T)).restrict (Set.Iic s)ᶜ =
        volume.restrict (Set.Ioc s T) := by
      rw [Measure.restrict_restrict measurableSet_Iic.compl]; congr 1; ext τ
      simp only [mem_inter_iff, mem_compl_iff, mem_Iic, not_le, mem_Icc, mem_Ioc]
      exact ⟨fun ⟨h, ⟨_, hT'⟩⟩ ↦ ⟨h, hT'⟩, fun ⟨h, hT'⟩ ↦ ⟨h, ⟨hts.trans h.le, hT'⟩⟩⟩
    have hf_lp : MemLp f 2 (volume.restrict (Set.Icc t T)) :=
      MemLp.piecewise measurableSet_Iic.nullMeasurableSet (hres₁.symm ▸ hf₁_lp)
        (hres₂.symm ▸ hf₂_lp.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
    have : IsFiniteMeasure (volume.restrict (Set.Icc t T)) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    have hf_L : IntegrableOn (fun τ ↦ lagrangianOf H₀ (f τ)) (Set.Icc t T) volume := by
      rw [(Set.Icc_union_Ioc_eq_Icc hts hsT).symm]
      exact (hf₁_L.congr_fun (fun τ hτ ↦ congrArg (lagrangianOf H₀) (hf_eq₁ hτ).symm)
        measurableSet_Icc).union ((hf₂_L.mono_set Set.Ioc_subset_Icc_self).congr_fun
          (fun τ hτ ↦ congrArg (lagrangianOf H₀) (hf_eq₂ hτ).symm) measurableSet_Ioc)
    have htraj_ts : ∀ τ ∈ Set.Icc t s, bolzaTrajectory x t f τ = bolzaTrajectory x t f₁ τ :=
      fun τ hτ ↦ by
        simp only [bolzaTrajectory_apply, intervalIntegral.integral_of_le hτ.1]
        exact congrArg (x - ·) (setIntegral_congr_fun measurableSet_Ioc
          fun r hr ↦ hf_eq₁ ⟨hr.1.le, hr.2.trans hτ.2⟩)
    obtain ⟨_, hsplit⟩ := bolzaCost_split (g := g) hV.continuous hts hsT x
      (hf_lp.integrable one_le_two) hf_L
    have hi₁ : (∫ τ in t..s, (lagrangianOf H₀ (f τ) + V (bolzaTrajectory x t f τ))) =
        ∫ τ in t..s, (lagrangianOf H₀ (f₁ τ) + V (bolzaTrajectory x t f₁ τ)) := by
      simp only [intervalIntegral.integral_of_le hts]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
        rw [hf_eq₁ (Set.Ioc_subset_Icc_self hτ), htraj_ts τ (Set.Ioc_subset_Icc_self hτ)]
    have hc₂ : bolzaCost H₀ V g T (bolzaTrajectory x t f s) s f = bolzaCost H₀ V g T y s f₂ := by
      rw [htraj_ts s (right_mem_Icc.mpr hts)]
      refine (bolzaCongr_ae (H₀ := H₀) hsT ?_).2 V g y
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact ae_restrict_of_forall_mem measurableSet_Ioc hf_eq₂
    linarith [bolzaValue_le_of_memLp hH₀ hV hg htT x hf_lp hf_dom hf_L]
  · rw [bolzaValue_def]
    refine le_csInf ⟨_, ⟨0, bolzaAdmissible_zero hH₀ t T, rfl⟩⟩ fun _ ⟨α, hα, hr⟩ ↦ ?_
    obtain ⟨f, hf_dom, hf_lp, hf_int, hf_L, -, hcost⟩ := bolzaCleanRep hH₀ htT α hα
    rw [hr, hcost V g x, (bolzaCost_split hV.continuous hts hsT x hf_int hf_L).2]
    obtain ⟨α₁, hα₁, htraj₁, hcost₁⟩ := exists_lp_of_memLp hts
      (hf_lp.mono_measure (Measure.restrict_mono (Set.Icc_subset_Icc_right hsT) le_rfl))
      (fun τ _ ↦ hf_dom τ) (hf_L.mono_set (Set.Icc_subset_Icc_right hsT))
    have hval_s := bolzaValue_le_of_memLp hH₀ hV hg hsT (bolzaTrajectory x t f s)
      (hf_lp.mono_measure (Measure.restrict_mono (Set.Icc_subset_Icc_left hts) le_rfl))
      (fun τ _ ↦ hf_dom τ) (hf_L.mono_set (Set.Icc_subset_Icc_left hts))
    have heq_run : (∫ τ in t..s, (lagrangianOf H₀ ((α₁ : ℝ → _) τ) +
          V (bolzaTrajectory x t α₁ τ))) =
        ∫ τ in t..s, (lagrangianOf H₀ (f τ) + V (bolzaTrajectory x t f τ)) := by
      simpa [bolzaCost_apply] using hcost₁ V 0 x
    have hrhs_le := csInf_le hbdd_rhs ⟨α₁, hα₁, rfl⟩
    rw [heq_run, htraj₁ x s (right_mem_Icc.mpr hts)] at hrhs_le; linarith

private lemma bolzaValue_dpp_le_const {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t s : ℝ} (hts : t ≤ s) (hsT : s ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ lagrangianDom H₀) :
    bolzaValue H₀ V g T t x ≤ (s - t) * lagrangianOf H₀ q +
      (∫ τ in t..s, V (x - (τ - t) • q)) + bolzaValue H₀ V g T s (x - (s - t) • q) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc t s)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  obtain ⟨αq, hαq, htrajq, hcostq⟩ := exists_lp_of_memLp hts (memLp_const q)
    (fun _ _ ↦ hq) (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  have hstep := bolzaValue_dpp hH₀ hV hg hts hsT x ▸
    csInf_le (bddBelow_bolzaDPPSet hH₀ hV hg hts hsT x) ⟨αq, hαq, rfl⟩
  have htr : ∀ τ : ℝ, bolzaTrajectory x t (fun _ ↦ q) τ = x - (τ - t) • q := fun τ ↦ by
    simp [bolzaTrajectory_apply, intervalIntegral.integral_const]
  have hc : (∫ τ in t..s, (lagrangianOf H₀ ((αq : ℝ → _) τ) + V (bolzaTrajectory x t αq τ))) =
      (∫ τ in t..s, lagrangianOf H₀ q) + ∫ τ in t..s, V (x - (τ - t) • q) := by
    rw [show (∫ τ in t..s, (lagrangianOf H₀ ((αq : ℝ → _) τ) + V (bolzaTrajectory x t αq τ))) =
        ∫ τ in t..s, (lagrangianOf H₀ q + V (x - (τ - t) • q)) by
      simpa [bolzaCost_apply, htr] using hcostq V 0 x]
    exact intervalIntegral.integral_add intervalIntegrable_const
      ((hV.continuous.comp (by fun_prop : Continuous fun τ : ℝ ↦
        x - (τ - t) • q)).intervalIntegrable t s)
  rw [hc, intervalIntegral.integral_const, smul_eq_mul,
    htrajq x s (right_mem_Icc.mpr hts), htr s] at hstep
  exact hstep

/-- `ℤ^d`-lattice periodicity of `bolzaValue`. -/
theorem isLatticePeriodic_bolzaValue {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_per : Dynamics.IsLatticePeriodic V) (hg_per : Dynamics.IsLatticePeriodic g)
    (T t : ℝ) : Dynamics.IsLatticePeriodic (bolzaValue H₀ V g T t) := fun x k ↦ by
  simp only [bolzaValue_def]; congr 1; ext r
  exact exists_congr fun α ↦ and_congr_right fun _ ↦
    by simp only [bolzaCost_apply, bolzaTrajectory_intShift, hV_per _ k, hg_per _ k]

/-- Uniform spatial Lipschitz continuity of `bolzaValue` on `Set.Icc 0 T`. -/
theorem lipschitzWith_bolzaValue {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    LipschitzWith (Real.toNNReal (T * (Kv : ℝ) + (Kg : ℝ))) (bolzaValue H₀ V g T t) := by
  have hK_nn : 0 ≤ T * (Kv : ℝ) + (Kg : ℝ) := by have := ht.1.trans ht.2; positivity
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hK_nn, Real.dist_eq, dist_eq_norm]
  have hside : ∀ a b : EuclideanSpace ℝ (Fin d),
      bolzaValue H₀ V g T t a - bolzaValue H₀ V g T t b ≤
        (T * (Kv : ℝ) + (Kg : ℝ)) * ‖a - b‖ := fun a b ↦ by
    rw [sub_le_iff_le_add]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨α, hα, hα_lt⟩ := exists_bolzaAdmissible_lt hH₀ T t b hε
    obtain ⟨f, hf_dom, hf_lp, hf_int, hf_L, -, hcost⟩ := bolzaCleanRep hH₀ ht.2 α hα
    have hle_a := bolzaValue_le_of_memLp hH₀ hV hg ht.2 a hf_lp (fun s _ ↦ hf_dom s) hf_L
    rw [hcost V g b] at hα_lt
    have hi_a := intervalIntegrable_runCost hV.continuous ht.2 hf_int hf_L a
    have hi_b := intervalIntegrable_runCost hV.continuous ht.2 hf_int hf_L b
    have hint_diff : (∫ s in t..T, (lagrangianOf H₀ (f s) + V (bolzaTrajectory a t f s))) -
        (∫ s in t..T, (lagrangianOf H₀ (f s) + V (bolzaTrajectory b t f s))) ≤
          (T - t) * (Kv : ℝ) * ‖a - b‖ := by
      rw [← intervalIntegral.integral_sub hi_a hi_b]
      refine (intervalIntegral.integral_mono_on ht.2 (hi_a.sub hi_b)
        (intervalIntegrable_const (c := (Kv : ℝ) * ‖a - b‖)) fun s _ ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
      have hd := hV.lipschitzWith.dist_le_mul (bolzaTrajectory a t f s) (bolzaTrajectory b t f s)
      rw [Real.dist_eq, dist_eq_norm, bolzaTrajectory_sub_bolzaTrajectory] at hd
      linarith [(abs_le.mp hd).2]
    have hg_diff : g (bolzaTrajectory a t f T) - g (bolzaTrajectory b t f T) ≤
        (Kg : ℝ) * ‖a - b‖ := by
      have hd := hg.lipschitzWith.dist_le_mul (bolzaTrajectory a t f T) (bolzaTrajectory b t f T)
      rw [Real.dist_eq, dist_eq_norm, bolzaTrajectory_sub_bolzaTrajectory] at hd
      exact (abs_le.mp hd).2
    have hTt : (T - t) * (Kv : ℝ) * ‖a - b‖ ≤ T * (Kv : ℝ) * ‖a - b‖ := by
      gcongr; exact sub_le_self T ht.1
    linarith [bolzaCost_apply H₀ V g T a t f, bolzaCost_apply H₀ V g T b t f]
  have h1 := hside x y; have h2 := norm_sub_rev x y ▸ hside y x
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma bolza_subinterval_norm_le {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t s : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) (hsT : s ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) {f₁ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf₁_dom : ∀ τ, f₁ τ ∈ lagrangianDom H₀) (hf₁_int : IntegrableOn f₁ (Set.Icc t s) volume)
    (hf₁_L : IntegrableOn (fun τ ↦ lagrangianOf H₀ (f₁ τ)) (Set.Icc t s) volume)
    {Mv CL Rhs : ℝ} (hMv : ∀ y, |V y| ≤ Mv)
    (hCL : ∀ q ∈ lagrangianDom H₀, ((T * (Kv : ℝ) + (Kg : ℝ)) + 1) * ‖q‖ - CL ≤
      lagrangianOf H₀ q)
    (hlt : (∫ τ in t..s, (lagrangianOf H₀ (f₁ τ) + V (bolzaTrajectory x t f₁ τ))) +
        bolzaValue H₀ V g T s (bolzaTrajectory x t f₁ s) <
      bolzaValue H₀ V g T s x + Rhs) :
    ∫ τ in t..s, ‖f₁ τ‖ < (CL + Mv) * (s - t) + Rhs := by
  set Ksp : ℝ := T * (Kv : ℝ) + (Kg : ℝ)
  have hKsp0 : 0 ≤ Ksp := mul_nonneg (ht0.trans (hts.trans hsT)) Kv.coe_nonneg |>.trans
    (le_add_of_nonneg_right Kg.coe_nonneg)
  have hle := intervalIntegral.integral_mono_on hts
    ((((intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr hf₁_int.norm).const_mul
      (Ksp + 1)).sub (intervalIntegrable_const (c := CL + Mv)))
    (intervalIntegrable_runCost hV.continuous hts hf₁_int hf₁_L x) fun τ _ ↦ by
      linarith [hCL (f₁ τ) (hf₁_dom τ), (abs_le.mp (hMv (bolzaTrajectory x t f₁ τ))).1]
  rw [intervalIntegral.integral_sub
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr hf₁_int.norm).const_mul _)
    (intervalIntegrable_const (c := CL + Mv)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hle
  have hd_s := (lipschitzWith_bolzaValue hH₀ hV hg ⟨ht0.trans hts, hsT⟩).dist_le_mul
    (bolzaTrajectory x t f₁ s) x
  rw [Real.coe_toNNReal _ hKsp0, Real.dist_eq, dist_eq_norm] at hd_s
  have htr_norm : ‖bolzaTrajectory x t f₁ s - x‖ ≤ ∫ r in t..s, ‖f₁ r‖ := by
    simpa [bolzaTrajectory_apply, sub_sub_cancel_left, norm_neg] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f₁) hts
  linarith [(abs_le.mp hd_s).1, mul_le_mul_of_nonneg_left htr_norm hKsp0]

/-- Uniform temporal Lipschitz continuity of `bolzaValue` on `Set.Icc 0 T`. -/
theorem abs_bolzaValue_sub_time_le {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 T → ∀ ⦃s : ℝ⦄, s ∈ Set.Icc 0 T →
      ∀ x : EuclideanSpace ℝ (Fin d),
        |bolzaValue H₀ V g T t x - bolzaValue H₀ V g T s x| ≤ C * |t - s| := by
  obtain ⟨Mv, -, hMv⟩ := exists_bound_of_isLatticePeriodic hV.continuous hV.isLatticePeriodic
  obtain ⟨CL, hCL⟩ := exists_linear_le_lagrangianOf hH₀.continuous ((T * (Kv : ℝ) + (Kg : ℝ)) + 1)
  set C : ℝ := max 0 (max (|lagrangianOf H₀ 0| + Mv) (CL + Mv))
  have hord : ∀ ⦃t s : ℝ⦄, 0 ≤ t → t ≤ s → s ≤ T → ∀ x : EuclideanSpace ℝ (Fin d),
      |bolzaValue H₀ V g T t x - bolzaValue H₀ V g T s x| ≤ C * (s - t) :=
    fun t s ht0 hts hsT x ↦ by
    have hup : bolzaValue H₀ V g T t x - bolzaValue H₀ V g T s x ≤ C * (s - t) := by
      have h0 := bolzaValue_dpp_le_const hH₀ hV hg hts hsT x (zero_mem_lagrangianDom hH₀)
      simp only [smul_zero, sub_zero, intervalIntegral.integral_const, smul_eq_mul] at h0
      nlinarith [le_abs_self (lagrangianOf H₀ 0), (abs_le.mp (hMv x)).2, sub_nonneg.mpr hts,
        (le_max_left (|lagrangianOf H₀ 0| + Mv) (CL + Mv)).trans (le_max_right 0 _)]
    have hlow : bolzaValue H₀ V g T s x - C * (s - t) ≤ bolzaValue H₀ V g T t x := by
      rw [bolzaValue_dpp hH₀ hV hg hts hsT x]
      refine le_csInf ⟨_, ⟨0, bolzaAdmissible_zero hH₀ t s, rfl⟩⟩ fun _ ⟨α₁, hα₁, hr⟩ ↦ ?_
      obtain ⟨f₁, hf₁_dom, -, hf₁_int, hf₁_L, htraj₁, hcost₁⟩ := bolzaCleanRep hH₀ hts α₁ hα₁
      have heq_run : (∫ τ in t..s, (lagrangianOf H₀ ((α₁ : ℝ → _) τ) +
            V (bolzaTrajectory x t α₁ τ))) =
          ∫ τ in t..s, (lagrangianOf H₀ (f₁ τ) + V (bolzaTrajectory x t f₁ τ)) := by
        simpa [bolzaCost_apply] using hcost₁ V 0 x
      rw [hr, heq_run, htraj₁ x s (right_mem_Icc.mpr hts)]
      by_contra! hlt
      have hC_ge : CL + Mv ≤ C :=
        (le_max_right (|lagrangianOf H₀ 0| + Mv) (CL + Mv)).trans (le_max_right 0 _)
      have hnorm := bolza_subinterval_norm_le hH₀ hV hg ht0 hts hsT x hf₁_dom hf₁_int hf₁_L
        hMv hCL hlt
      have hnorm' : 0 ≤ ∫ τ in t..s, ‖f₁ τ‖ :=
        intervalIntegral.integral_nonneg (μ := volume) hts fun _ _ ↦ norm_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hC_ge (sub_nonneg.mpr hts)
      linarith
    exact abs_le.mpr ⟨by linarith, hup⟩
  refine ⟨C, le_max_left 0 _, fun t ht s hs x ↦ ?_⟩
  rcases le_total t s with hts | hst
  · rw [abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hord ht.1 hts hs.2 x
  · rw [abs_sub_comm (bolzaValue H₀ V g T t x), abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hord hs.1 hst ht.2 x

/-- Joint space-time continuity of `bolzaValue` on `Set.Icc 0 T ×ˢ Set.univ`. -/
theorem continuousOn_bolzaValue {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (Function.uncurry (bolzaValue H₀ V g T)) (Set.Icc 0 T ×ˢ Set.univ) := by
  obtain ⟨Ct, hCt, htime⟩ := abs_bolzaValue_sub_time_le hH₀ hV hg hT
  set Ksp : ℝ := T * (Kv : ℝ) + (Kg : ℝ); have hKsp : 0 ≤ Ksp := by positivity
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (Ct + Ksp)) fun p hp q hq ↦ by
    rw [Real.coe_toNNReal _ (by positivity), Function.uncurry_apply_pair,
      Function.uncurry_apply_pair, Real.dist_eq]
    have ht := (htime hp.1 hq.1 p.2).trans (mul_le_mul_of_nonneg_left
      (by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _ : |p.1 - q.1| ≤ dist p q) hCt)
    have hx := ((Real.dist_eq _ _).symm ▸ (Real.coe_toNNReal Ksp hKsp ▸
      (lipschitzWith_bolzaValue hH₀ hV hg hq.1).dist_le_mul p.2 q.2)).trans
        (mul_le_mul_of_nonneg_left
          (by rw [Prod.dist_eq]; exact le_max_right _ _ : dist p.2 q.2 ≤ dist p q) hKsp)
    linarith [abs_sub_le (bolzaValue H₀ V g T p.1 p.2) (bolzaValue H₀ V g T q.1 p.2)
      (bolzaValue H₀ V g T q.1 q.2)]).continuousOn

/-- Under `IsSemiconcavePotential`, `bolzaValue` is uniformly periodically semiconcave in second
differences with constant `2 * Cg + T * max Cv 0` on `Set.Icc 0 T`. -/
theorem isPeriodicSemiConcaveDiff_bolzaValue {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ) + T * max Cv 0)
      (bolzaValue H₀ V g T t) := by
  have hVp := hV.toIsPaperPotential
  refine ⟨isLatticePeriodic_bolzaValue hVp.isLatticePeriodic hg.isLatticePeriodic T t,
    fun x y ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨α, hα, hα_lt⟩ := exists_bolzaAdmissible_lt hH₀ T t x (half_pos hε)
  obtain ⟨f, hf_dom, hf_lp, hf_int, hf_L, -, hcost⟩ := bolzaCleanRep hH₀ ht.2 α hα
  rw [hcost V g x] at hα_lt
  have hle_p := bolzaValue_le_of_memLp hH₀ hVp hg ht.2 (x + y) hf_lp (fun s _ ↦ hf_dom s) hf_L
  have hle_m := bolzaValue_le_of_memLp hH₀ hVp hg ht.2 (x - y) hf_lp (fun s _ ↦ hf_dom s) hf_L
  have htp : ∀ s, bolzaTrajectory (x + y) t f s = bolzaTrajectory x t f s + y :=
    fun _ ↦ by simp only [bolzaTrajectory_apply]; abel
  have htm : ∀ s, bolzaTrajectory (x - y) t f s = bolzaTrajectory x t f s - y :=
    fun _ ↦ by simp only [bolzaTrajectory_apply]; abel
  have hi_p := intervalIntegrable_runCost hVp.continuous ht.2 hf_int hf_L (x + y)
  have hi_m := intervalIntegrable_runCost hVp.continuous ht.2 hf_int hf_L (x - y)
  have hi_0 := intervalIntegrable_runCost hVp.continuous ht.2 hf_int hf_L x
  have hint_sc : (∫ s in t..T, (lagrangianOf H₀ (f s) + V (bolzaTrajectory (x + y) t f s))) +
      (∫ s in t..T, (lagrangianOf H₀ (f s) + V (bolzaTrajectory (x - y) t f s))) -
      2 * (∫ s in t..T, (lagrangianOf H₀ (f s) + V (bolzaTrajectory x t f s))) ≤
        (T - t) * max Cv 0 * ‖y‖ ^ 2 := by
    rw [← intervalIntegral.integral_add hi_p hi_m, ← intervalIntegral.integral_const_mul 2,
      ← intervalIntegral.integral_sub (hi_p.add hi_m) (hi_0.const_mul 2)]
    refine (intervalIntegral.integral_mono_on (b := T) ht.2 ((hi_p.add hi_m).sub (hi_0.const_mul 2))
      (intervalIntegrable_const (c := max Cv 0 * ‖y‖ ^ 2)) fun s _ ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    rw [htp s, htm s]
    linarith [(hV.isPeriodicSemiConcaveDiff.mono (le_max_left Cv 0)).2 (bolzaTrajectory x t f s) y]
  have hg_sc : g (bolzaTrajectory (x + y) t f T) + g (bolzaTrajectory (x - y) t f T) -
      2 * g (bolzaTrajectory x t f T) ≤ 2 * (Cg : ℝ) * ‖y‖ ^ 2 := by
    rw [htp T, htm T]; exact hg.isPeriodicSemiConcaveDiff.2 (bolzaTrajectory x t f T) y
  have hTt : (T - t) * max Cv 0 * ‖y‖ ^ 2 ≤ T * max Cv 0 * ‖y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_self T ht.1)
      (le_max_right Cv 0)) (sq_nonneg _)
  linarith [bolzaCost_apply H₀ V g T (x + y) t f, bolzaCost_apply H₀ V g T (x - y) t f,
    bolzaCost_apply H₀ V g T x t f]

/-- Under `IsSemiconcavePotential`, `bolzaValue` satisfies `IsPeriodicSemiconcave` uniformly on
`Set.Icc 0 T`. -/
theorem isPeriodicSemiconcave_bolzaValue {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IsPeriodicSemiconcave ((Cg : ℝ) + (T / 2) * max Cv 0) (bolzaValue H₀ V g T t) := by
  rw [isPeriodicSemiconcave_iff_diff
    (lipschitzWith_bolzaValue hH₀ hV.toIsPaperPotential hg ht).continuous,
    show 2 * ((Cg : ℝ) + (T / 2) * max Cv 0) = 2 * (Cg : ℝ) + T * max Cv 0 by ring]
  exact isPeriodicSemiConcaveDiff_bolzaValue hH₀ hV hg ht

private lemma fderiv_uncurry_apply_pair {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (Function.uncurry φ) (t₀, x₀) (a, v) =
      a * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, v⟫ := by
  set Φ := Function.uncurry φ
  have hdiff : DifferentiableAt ℝ Φ (t₀, x₀) := hφ.differentiableAt one_ne_zero
  have hd : deriv (fun t ↦ φ t x₀) t₀ = fderiv ℝ Φ (t₀, x₀) (1, 0) := by
    have hc := (hdiff.hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_id' t₀).prodMk (hasDerivAt_const t₀ x₀))).deriv
    change deriv (Φ ∘ fun t ↦ (t, x₀)) t₀ = _ at hc; exact hc
  have hg : ⟪gradient (φ t₀) x₀, v⟫ = fderiv ℝ Φ (t₀, x₀) (0, v) := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
    change fderiv ℝ (Φ ∘ Prod.mk t₀) x₀ v = _
    rw [(hdiff.hasFDerivAt.comp x₀ ((hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀))).fderiv]
    rfl
  rw [show ((a, v) : ℝ × EuclideanSpace ℝ (Fin d)) =
      a • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) + ((0 : ℝ), v) by ext <;> simp,
    map_add, map_smul, smul_eq_mul, hd, hg]

private lemma bolzaValue_touchesAbove {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T : ℝ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ (bolzaValue H₀ V g T) φ t₀ x₀) :
    -deriv (fun t ↦ φ t x₀) t₀ + H₀ (gradient (φ t₀) x₀) - V x₀ ≤ 0 := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht; rcases ht with ⟨ht₀, -, heq, hle⟩
  rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)] at hle
  suffices hgoal : H₀ (gradient (φ t₀) x₀) ≤ deriv (fun t ↦ φ t x₀) t₀ + V x₀ by linarith
  rw [biconjugate_lagrangianOf hH₀.convexOn (gradient (φ t₀) x₀)]
  refine csSup_le ⟨_, ⟨0, zero_mem_lagrangianDom hH₀, rfl⟩⟩ fun _ ⟨q, hq, hr⟩ ↦ ?_; subst hr
  set γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) := fun h ↦ (t₀ + h, x₀ - h • q)
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (t₀, x₀)) :=
    (Continuous.tendsto' (by fun_prop) 0 (t₀, x₀) (by simp [γ])).mono_left nhdsWithin_le_nhds
  have hev_t : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), t₀ + h < T :=
    ((Continuous.tendsto' (by fun_prop) 0 t₀ (add_zero t₀)).mono_left
      nhdsWithin_le_nhds).eventually (Iio_mem_nhds ht₀.2)
  have hev_ineq : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      (φ t₀ x₀ - φ (t₀ + h) (x₀ - h • q)) / h - V x₀ - (Kv : ℝ) * ‖q‖ * h ≤ lagrangianOf H₀ q := by
    filter_upwards [self_mem_nhdsWithin, hγ_tend.eventually hle, hev_t] with h hh hφu hhT
    have hts : t₀ ≤ t₀ + h := le_add_of_nonneg_right hh.le
    have hstep := bolzaValue_dpp_le_const hH₀ hV hg hts hhT.le x₀ hq
    rw [add_sub_cancel_left] at hstep
    have hV_up : ∫ τ in t₀..(t₀ + h), V (x₀ - (τ - t₀) • q) ≤
        h * V x₀ + h * ((Kv : ℝ) * ‖q‖ * h) := by
      refine (intervalIntegral.integral_mono_on hts ((hV.continuous.comp (by fun_prop :
        Continuous fun τ : ℝ ↦ x₀ - (τ - t₀) • q)).intervalIntegrable t₀ (t₀ + h))
        (intervalIntegrable_const (c := V x₀ + (Kv : ℝ) * ‖q‖ * h)) fun τ hτ ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]; ring)
      have hd := hV.lipschitzWith.dist_le_mul (x₀ - (τ - t₀) • q) x₀
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hτ.1)] at hd
      have h2 : (Kv : ℝ) * ((τ - t₀) * ‖q‖) ≤ (Kv : ℝ) * (h * ‖q‖) := by
        gcongr; exact sub_le_iff_le_add'.mpr hτ.2
      simp only [Function.comp_apply]; linarith [(abs_le.mp hd).2]
    have hφ_le : bolzaValue H₀ V g T (t₀ + h) (x₀ - h • q) ≤ φ (t₀ + h) (x₀ - h • q) := hφu
    have hdiv := (div_le_iff₀ hh).mpr (show φ t₀ x₀ - φ (t₀ + h) (x₀ - h • q) - h * V x₀ -
      h * ((Kv : ℝ) * ‖q‖ * h) ≤ lagrangianOf H₀ q * h by linarith)
    rwa [show (φ t₀ x₀ - φ (t₀ + h) (x₀ - h • q) - h * V x₀ - h * ((Kv : ℝ) * ‖q‖ * h)) / h =
      (φ t₀ x₀ - φ (t₀ + h) (x₀ - h • q)) / h - V x₀ - (Kv : ℝ) * ‖q‖ * h by
      field_simp [hh.ne']] at hdiv
  have hslope : Tendsto (fun h : ℝ ↦ (φ t₀ x₀ - φ (t₀ + h) (x₀ - h • q)) / h -
      V x₀ - (Kv : ℝ) * ‖q‖ * h) (𝓝[>] (0 : ℝ))
      (𝓝 (-deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, q⟫ - V x₀ - 0)) := by
    have hγ_d : HasDerivAt γ ((1 : ℝ), -q) 0 := ((hasDerivAt_id (0 : ℝ)).const_add t₀).prodMk
      ((((hasDerivAt_id (0 : ℝ)).smul_const q).const_sub x₀).congr_deriv (by rw [one_smul]))
    have hΦ0 : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (t₀, x₀))
        (γ 0) := by simpa [γ] using (hφ.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := (hΦ0.comp_hasDerivAt (0 : ℝ) hγ_d).const_sub (φ t₀ x₀)
    rw [fderiv_uncurry_apply_pair hφ 1 (-q), one_mul, inner_neg_right,
      show -(deriv (fun t ↦ φ t x₀) t₀ + -⟪gradient (φ t₀) x₀, q⟫) =
        -deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, q⟫ by ring] at hcomp
    have hsl : Tendsto (fun h : ℝ ↦ (φ t₀ x₀ - φ (t₀ + h) (x₀ - h • q)) / h) (𝓝[>] (0 : ℝ))
        (𝓝 (-deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, q⟫)) := by
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
        (nhdsGT_le_nhdsNE 0)).congr fun h ↦ ?_
      simp [γ, div_eq_inv_mul]
    have ht0 : Tendsto (fun h : ℝ ↦ (Kv : ℝ) * ‖q‖ * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun h : ℝ ↦ (Kv : ℝ) * ‖q‖ * h).tendsto 0).mono_left
        nhdsWithin_le_nhds
    exact (hsl.sub tendsto_const_nhds).sub ht0
  linarith [le_of_tendsto hslope hev_ineq]

private lemma bolzaValue_touchesBelow {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T : ℝ} (hT : 0 < T)
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ (bolzaValue H₀ V g T) φ t₀ x₀) :
    0 ≤ -deriv (fun t ↦ φ t x₀) t₀ + H₀ (gradient (φ t₀) x₀) - V x₀ := by
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at ht; rcases ht with ⟨ht₀, -, heq, hge⟩
  rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)] at hge
  obtain ⟨Mv, -, hMv⟩ := exists_bound_of_isLatticePeriodic hV.continuous hV.isLatticePeriodic
  obtain ⟨Ct, hCt, htime⟩ := abs_bolzaValue_sub_time_le hH₀ hV hg hT.le
  obtain ⟨CL, hCL⟩ := exists_linear_le_lagrangianOf hH₀.continuous ((T * (Kv : ℝ) + (Kg : ℝ)) + 1)
  set R₀ : ℝ := max 0 (CL + Mv + Ct + 1); have hR₀_nn : 0 ≤ R₀ := le_max_left 0 _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ε₀ : ℝ := min (ε / 4) 1
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) zero_lt_one
  have hε' : 0 < (ε / 2) / (R₀ + 1) := div_pos (half_pos hε) (by positivity)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hge.and ((hasFDerivAt_iff_isLittleO.mp
      (hφ.differentiableAt one_ne_zero).hasFDerivAt).bound hε'))
  set h : ℝ := min (min ((T - t₀) / 2) (r₁ / (2 * (R₀ + 1)))) ((ε / 4) / ((Kv : ℝ) * R₀ + 1))
  have hh_pos : 0 < h := lt_min (lt_min (half_pos (sub_pos.mpr ht₀.2))
    (div_pos hr₁ (by positivity))) (div_pos (by positivity) (by positivity))
  have hh_lt_T : t₀ + h < T := by
    have h1 : h ≤ (T - t₀) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [ht₀.2]
  have hts : t₀ < t₀ + h := lt_add_of_pos_right t₀ hh_pos
  have hsT : t₀ + h ≤ T := hh_lt_T.le
  have hne : {r : ℝ | ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t₀ (t₀ + h))),
      bolzaAdmissible H₀ t₀ (t₀ + h) α ∧
        r = (∫ τ in t₀..(t₀ + h), (lagrangianOf H₀ ((α : ℝ → _) τ) +
          V (bolzaTrajectory x₀ t₀ α τ))) +
          bolzaValue H₀ V g T (t₀ + h) (bolzaTrajectory x₀ t₀ α (t₀ + h))}.Nonempty :=
    ⟨_, ⟨0, bolzaAdmissible_zero hH₀ t₀ (t₀ + h), rfl⟩⟩
  have hlt_inf : sInf {r : ℝ | ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Set.Icc t₀ (t₀ + h))), bolzaAdmissible H₀ t₀ (t₀ + h) α ∧
        r = (∫ τ in t₀..(t₀ + h), (lagrangianOf H₀ ((α : ℝ → _) τ) +
          V (bolzaTrajectory x₀ t₀ α τ))) +
          bolzaValue H₀ V g T (t₀ + h) (bolzaTrajectory x₀ t₀ α (t₀ + h))} <
      bolzaValue H₀ V g T t₀ x₀ + ε₀ * h := by
    rw [← bolzaValue_dpp hH₀ hV hg hts.le hsT x₀]
    exact lt_add_of_pos_right _ (mul_pos hε₀_pos hh_pos)
  obtain ⟨_, ⟨α₁, hα₁, rfl⟩, hα₁_lt⟩ := exists_lt_of_csInf_lt hne hlt_inf
  obtain ⟨f₁, hf₁_dom, -, hf₁_int, hf₁_L, htr₁, hc₁⟩ := bolzaCleanRep hH₀ hts.le α₁ hα₁
  have hr₁_eq : (∫ τ in t₀..(t₀ + h), (lagrangianOf H₀ ((α₁ : ℝ → _) τ) +
        V (bolzaTrajectory x₀ t₀ α₁ τ))) =
      ∫ τ in t₀..(t₀ + h), (lagrangianOf H₀ (f₁ τ) + V (bolzaTrajectory x₀ t₀ f₁ τ)) := by
    simpa [bolzaCost_apply] using hc₁ V 0 x₀
  rw [hr₁_eq, htr₁ x₀ (t₀ + h) (right_mem_Icc.mpr hts.le)] at hα₁_lt
  have hf₁_V := integrableOn_pot_bolzaTrajectory hV.continuous hts.le hf₁_int x₀
  have htm : bolzaValue H₀ V g T t₀ x₀ - bolzaValue H₀ V g T (t₀ + h) x₀ ≤ Ct * h := by
    have hd := htime ⟨ht₀.1.le, ht₀.2.le⟩ ⟨by linarith [ht₀.1], hsT⟩ x₀
    rw [show t₀ - (t₀ + h) = -h by ring, abs_neg, abs_of_pos hh_pos] at hd
    exact (abs_le.mp hd).2
  have hnorm_int_le : ∫ τ in t₀..(t₀ + h), ‖f₁ τ‖ ≤ R₀ * h := by
    have h1 := bolza_subinterval_norm_le hH₀ hV hg ht₀.1.le hts.le hsT x₀ hf₁_dom hf₁_int hf₁_L
      hMv hCL (Rhs := (Ct + ε₀) * h) (by linarith)
    rw [add_sub_cancel_left] at h1
    have hR : CL + Mv + (Ct + ε₀) ≤ R₀ := by
      linarith [le_max_right 0 (CL + Mv + Ct + 1), min_le_right (ε / 4) 1]
    exact (h1.trans_le (by nlinarith [hh_pos.le])).le
  have havg := lagrangianOf_interval_average_le hts hf₁_int
    (Eventually.of_forall fun s ↦ hf₁_dom s) hf₁_L
  rw [add_sub_cancel_left] at havg
  set q_h : EuclideanSpace ℝ (Fin d) := h⁻¹ • ∫ τ in t₀..(t₀ + h), f₁ τ
  rcases havg with ⟨hq_dom, hq_jensen⟩
  have hend_eq : bolzaTrajectory x₀ t₀ f₁ (t₀ + h) = x₀ - h • q_h := by
    simp [bolzaTrajectory_apply, q_h, smul_smul, mul_inv_cancel₀ hh_pos.ne']
  have hpt_norm : ‖(h, -(h • q_h))‖ ≤ h * (R₀ + 1) := by
    have hq_norm : ‖q_h‖ ≤ R₀ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
      exact (inv_mul_le_iff₀ hh_pos).mpr (by linarith [hnorm_int_le,
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f₁) hts.le])
    rw [Prod.norm_def, Real.norm_of_nonneg hh_pos.le, norm_neg, norm_smul,
      Real.norm_of_nonneg hh_pos.le]
    exact max_le (le_mul_of_one_le_right hh_pos.le (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) hh_pos.le)
  have hpt_ball : dist (t₀ + h, x₀ - h • q_h) (t₀, x₀) < r₁ := by
    rw [dist_eq_norm, show (t₀ + h, x₀ - h • q_h) - (t₀, x₀) = (h, -(h • q_h)) from by
      ext <;> simp [sub_eq_add_neg]]
    calc ‖(h, -(h • q_h))‖ ≤ h * (R₀ + 1) := hpt_norm
      _ ≤ (r₁ / (2 * (R₀ + 1))) * (R₀ + 1) :=
          mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by positivity)
      _ = r₁ / 2 := by field_simp
      _ < r₁ := half_lt_self hr₁
  obtain ⟨hφu, hlin_err⟩ := hball₁ hpt_ball
  have hV_low : h * V x₀ - (Kv : ℝ) * R₀ * h ^ 2 ≤
      ∫ τ in t₀..(t₀ + h), V (bolzaTrajectory x₀ t₀ f₁ τ) := by
    have hf₁_norm_int : IntegrableOn (fun r ↦ ‖f₁ r‖) (Set.Icc t₀ (t₀ + h)) volume := hf₁_int.norm
    have hstep_tr : ∀ τ ∈ Set.Icc t₀ (t₀ + h),
        ‖bolzaTrajectory x₀ t₀ f₁ τ - x₀‖ ≤ R₀ * h := fun τ hτ ↦ by
      rw [bolzaTrajectory_apply, sub_sub_cancel_left, norm_neg]
      refine (intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (f := f₁) hτ.1).trans ?_
      have hadj_n := intervalIntegral.integral_add_adjacent_intervals
        (f := fun r ↦ ‖f₁ r‖) (a := t₀) (b := τ) (c := t₀ + h)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
          (hf₁_norm_int.mono_set (Set.Icc_subset_Icc_right hτ.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2).mpr
          (hf₁_norm_int.mono_set (Set.Icc_subset_Icc_left hτ.1)))
      linarith [hnorm_int_le,
        intervalIntegral.integral_nonneg (μ := volume) hτ.2 fun r _ ↦ norm_nonneg (f₁ r)]
    have hle := intervalIntegral.integral_mono_on hts.le intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hts.le).mpr hf₁_V) fun τ hτ ↦ by
        have hd := hV.lipschitzWith.dist_le_mul (bolzaTrajectory x₀ t₀ f₁ τ) x₀
        rw [Real.dist_eq, dist_eq_norm] at hd
        have hm := mul_le_mul_of_nonneg_left (hstep_tr τ hτ) Kv.coe_nonneg
        change V x₀ - (Kv : ℝ) * R₀ * h ≤ V (bolzaTrajectory x₀ t₀ f₁ τ)
        linarith [(abs_le.mp hd).1]
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hle
    linarith [show h * (V x₀ - (Kv : ℝ) * R₀ * h) = h * V x₀ - (Kv : ℝ) * R₀ * h ^ 2 by ring]
  have hfy_mul := mul_le_mul_of_nonneg_left
    (fenchel_young_lagrangianOf (gradient (φ t₀) x₀) hq_dom) hh_pos.le
  rw [Real.norm_eq_abs, show (t₀ + h, x₀ - h • q_h) - (t₀, x₀) = (h, -(h • q_h)) from by
    ext <;> simp [sub_eq_add_neg], show fderiv ℝ (Function.uncurry φ) (t₀, x₀) (h, -(h • q_h)) =
    h * deriv (fun t ↦ φ t x₀) t₀ - h * ⟪gradient (φ t₀) x₀, q_h⟫ by
    rw [fderiv_uncurry_apply_pair hφ h (-(h • q_h)), inner_neg_right,
      real_inner_smul_right]; ring] at hlin_err
  have h1 := (abs_le.mp hlin_err).1; dsimp only [Function.uncurry_apply_pair] at h1
  have h2 : ((ε / 2) / (R₀ + 1)) * ‖(h, -(h • q_h))‖ ≤ (ε / 2) * h :=
    (mul_le_mul_of_nonneg_left hpt_norm hε'.le).trans_eq (by field_simp)
  have hkv_sq : (Kv : ℝ) * R₀ * h ^ 2 ≤ (ε / 4) * h := by
    have hm := mul_le_mul_of_nonneg_right (min_le_right _ _ : h ≤ (ε / 4) / ((Kv : ℝ) * R₀ + 1))
      (by positivity : 0 ≤ (Kv : ℝ) * R₀ + 1)
    rw [div_mul_cancel₀ _ (by positivity)] at hm
    have h3 : (Kv : ℝ) * R₀ * h ≤ ε / 4 := by
      linarith [mul_nonneg (mul_nonneg Kv.coe_nonneg hR₀_nn) hh_pos.le, hh_pos]
    linarith [mul_le_mul_of_nonneg_right h3 hh_pos.le,
      show (Kv : ℝ) * R₀ * h * h = (Kv : ℝ) * R₀ * h ^ 2 by ring]
  have hrun_split := intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hts.le).mpr hf₁_L)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hts.le).mpr hf₁_V)
  rw [hrun_split, hend_eq] at hα₁_lt
  have hφ_sub : φ (t₀ + h) (x₀ - h • q_h) ≤ bolzaValue H₀ V g T (t₀ + h) (x₀ - h • q_h) := hφu
  have hε₀h := mul_le_mul_of_nonneg_right (min_le_left (ε / 4) 1 : ε₀ ≤ ε / 4) hh_pos.le
  have hcomb : h * (-ε) ≤
      h * (-deriv (fun t ↦ φ t x₀) t₀ + H₀ (gradient (φ t₀) x₀) - V x₀) := by linarith
  linarith [le_of_mul_le_mul_left hcomb hh_pos]

/-- `bolzaValue H₀ V g T` is a periodic viscosity solution of the backward separable HJ equation
`\eqref{HJb}` on `[0, T] × ℝ^d` (`0 < T`). -/
theorem isBackwardSeparableHJSolution_bolzaValue {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T : ℝ} (hT : 0 < T) :
    IsBackwardSeparableHJSolution H₀ V g T (bolzaValue H₀ V g T) := by
  rw [isBackwardSeparableHJSolution_iff_touches]
  exact ⟨continuousOn_bolzaValue hH₀ hV hg hT.le,
    fun t _ ↦ isLatticePeriodic_bolzaValue hV.isLatticePeriodic hg.isLatticePeriodic T t,
    bolzaValue_terminal hH₀ V g T,
    fun _ _ _ hφ ht ↦ bolzaValue_touchesAbove hH₀ hV hg hφ ht,
    fun _ _ _ hφ ht ↦ bolzaValue_touchesBelow hH₀ hV hg hT hφ ht⟩

/-- Uniqueness identification: every periodic viscosity solution of `\eqref{HJb}` on `[0, T]`
(`0 < T`) coincides with `bolzaValue H₀ V g T`. -/
theorem IsBackwardSeparableHJSolution.eq_bolzaValue {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsBackwardSeparableHJSolution H₀ V g T u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    u t x = bolzaValue H₀ V g T t x :=
  hu.eq_of_isBackwardSeparableHJSolution hH₀.continuous hV.continuous hV.isLatticePeriodic hT
    (isBackwardSeparableHJSolution_bolzaValue hH₀ hV hg hT) ht x

end BolzaControl

end Papers.arxiv_2512_24051
