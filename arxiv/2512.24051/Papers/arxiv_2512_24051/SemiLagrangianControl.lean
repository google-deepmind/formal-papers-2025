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

public import Papers.arxiv_2512_24051.SemiLagrangianDiscrete

import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.EReal.BigOperators
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Data.EReal.Operations

/-!
# Discrete Optimal Controls for the Semi-Lagrangian Scheme (Lemma 3.3, Remark 3.4)

Section 3.1 (lines 686–720) optimal discrete control sets `slOptControls`, uniform control
boundedness (Lemma 3.3(i)), convex-analytic and semiconcave differentiability core, optimal
feedback optimality conditions (Lemma 3.3(iv) and Remark 3.4), differentiability-uniqueness
characterization and almost-everywhere uniqueness (Lemma 3.3(iii)), and interior trajectory
uniqueness (Lemma 3.3(ii)) for Alessio Basti and Fabio Camilli, *"$L^p$ error estimates for
numerical approximation of convex Hamilton–Jacobi equations"* (`arXiv:2512.24051v2`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Optimal discrete control set and Bellman optimality**: `slOptControls`, `slOptControls_def`,
  `mem_slOptControls_iff`, `slOptControls_nonempty`, `slOptControls_tail_mem`,
  `slValue_step_eq_of_mem_slOptControls`, and `lemma_optimal_control_i`.
- **Convex-analytic and semiconcave differentiability core**:
  `mem_range_gradient_of_isMin_slStep`, `hasGradientAt_of_isPeriodicSemiConcaveDiff_touchBelow`,
  `differentiableAt_add_of_isPeriodicSemiConcaveDiff_touchBelow`,
  `hasGradientAt_of_isMin_slStep_semiconcave`, and `hasGradientAt_of_tendsto_gradient`.
- **Lemma 3.3 and Remark 3.4**: `lemma_optimal_control_iv`, `rem_optimal_control_3`,
  `lemma_optimal_control_iii_forward`, `lemma_optimal_control_iii_backward`,
  `lemma_optimal_control_iii_iff`, `ae_unique_slOptControl`,
  `ae_unique_slOptControl_fundamentalCube`, `lemma_optimal_control_ii`, and
  `lemma_optimal_control`.

## Source correspondence

- `error_et_adjoint_6.tex` (`arXiv:2512.24051v2`), lines 686–720:
  - Optimal control set `\eqref{optimal_control_law}` (lines 686–690): `slOptControls`.
  - Lemma 3.3(i) (`\label{lemma:optimal_control}`, line 698): `lemma_optimal_control_i`.
  - Lemma 3.3(ii) (line 699): `lemma_optimal_control_ii`.
  - Lemma 3.3(iii) (`\eqref{optimal_control_1}`, lines 701–706):
    `lemma_optimal_control_iii_forward`, `lemma_optimal_control_iii_backward`,
    `lemma_optimal_control_iii_iff`, `ae_unique_slOptControl`.
  - Lemma 3.3(iv) (`\eqref{optimal_control_2}`, lines 707–711) and Remark 3.4
    (`\eqref{optimal_control_3}`, lines 715–720): `lemma_optimal_control_iv`,
    `rem_optimal_control_3`.

## Formalization notes

In Lemma 3.3 (`\label{lemma:optimal_control}`, lines 693–713):
1. Part `(i)` (`lemma_optimal_control_i`) holds under `(H1)–(H2)`, `(V1)`, `(G1)` alone.
2. Parts `(ii)–(iv)` require semiconcavity of the potential `V` (`IsSemiconcavePotential Kv Cv V`)
   and strict convexity of the Hamiltonian (`StrictConvexOn ℝ Set.univ H₀`) in addition to
   `(H1)–(H2)`, `(V1)`, `(G1)` so that `slValue` is semiconcave (`Lemma 3.1(iii)`) and `L` is
   strictly convex and `C¹` on `Set.range (gradient H₀)`.
3. In `(iii)` (`\eqref{optimal_control_1}`), the backward implication `(⇐)` (unique optimal
   control implies differentiability of `u_n^{\Delta t}` at `x`) requires
   `DifferentiableAt ℝ V x`, whereas the forward implication `(⇒)` deduces
   `DifferentiableAt ℝ V x` from `DifferentiableAt ℝ u_n^{\Delta t} x`.
See `Papers/arxiv-2512.24051/Errata.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open Filter Finset InnerProductSpace MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Optimal Discrete Control Set and Bellman Optimality -/

section OptimalDiscreteControls

variable {d : ℕ}

/-- Optimal discrete control set `\mathcal{A}^{\Delta t, *}(x, n)` from
`\eqref{optimal_control_law}`: admissible controls attaining `slValue H₀ V g dt N n x`. -/
def slOptControls (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (Fin (N - n) → EuclideanSpace ℝ (Fin d)) :=
  {α | slDiscreteAdmissible H₀ n N α ∧
    slValue H₀ V g dt N n x = slDiscreteCost H₀ V g dt N x n α}

/-- Definitional expansion of `slOptControls`. -/
lemma slOptControls_def (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    slOptControls H₀ V g dt N n x =
      {α | slDiscreteAdmissible H₀ n N α ∧
        slValue H₀ V g dt N n x = slDiscreteCost H₀ V g dt N x n α} := by
  rw [slOptControls]

/-- Membership characterization for `slOptControls`. -/
@[simp, grind =]
lemma mem_slOptControls_iff {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {dt : ℝ} {N n : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {α : Fin (N - n) → EuclideanSpace ℝ (Fin d)} :
    α ∈ slOptControls H₀ V g dt N n x ↔
      slDiscreteAdmissible H₀ n N α ∧
        slValue H₀ V g dt N n x = slDiscreteCost H₀ V g dt N x n α := by
  rw [slOptControls_def, Set.mem_ofPred_eq]

/-- Nonemptiness of the optimal discrete control set `slOptControls H₀ V g dt N n x` for `n ≤ N`
and `0 < dt`, without assuming `lagrangianDom H₀` is closed. -/
theorem slOptControls_nonempty {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {dt : ℝ} (hdt : 0 < dt) {N n : ℕ} (hn : n ≤ N)
    (x : EuclideanSpace ℝ (Fin d)) :
    (slOptControls H₀ V g dt N n x).Nonempty := by
  obtain ⟨α, hα, heq⟩ := exists_slOptControl hH₀ hV hg hdt hn x
  exact ⟨α, mem_slOptControls_iff.mpr ⟨hα, heq⟩⟩

private lemma bddBelow_slStep_set {H₀ V : EuclideanSpace ℝ (Fin d) → ℝ} {Kv : ℝ≥0}
    (hV : IsPaperPotential Kv V) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv_lip : ℝ≥0} (hv : LipschitzWith Kv_lip v) (hH₀_cont : Continuous H₀)
    {dt : ℝ} (hdt : 0 ≤ dt) (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ α ∈ lagrangianDom H₀,
      r = v (x - dt • α) + dt * (lagrangianOf H₀ α + V x)} := by
  obtain ⟨Mv, -, hMv⟩ := hV.isLatticePeriodic.exists_abs_le hV.continuous
  obtain ⟨CL, hCL⟩ := exists_linear_le_lagrangianOf hH₀_cont (Kv_lip : ℝ)
  refine ⟨v x - dt * (CL + Mv), fun _ ⟨α, hα, hr⟩ ↦ hr ▸ ?_⟩
  have hd := hv.dist_le_mul (x - dt • α) x
  rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hdt] at hd
  have h1 : v x - (Kv_lip : ℝ) * dt * ‖α‖ ≤ v (x - dt • α) := by
    linarith [(abs_le.mp hd).1]
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (hCL α hα) (abs_le.mp (hMv x)).1) hdt
  linarith

private lemma bddBelow_slDiscreteCost_set {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hV : IsPaperPotential Kv V) (hg : IsPaperInitialDatum Kg Cg g) {dt : ℝ} (hdt : 0 ≤ dt)
    (N n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ α : Fin (N - n) → EuclideanSpace ℝ (Fin d),
      slDiscreteAdmissible H₀ n N α ∧ r = slDiscreteCost H₀ V g dt N x n α} := by
  obtain ⟨Mv, -, hMv⟩ := hV.isLatticePeriodic.exists_abs_le hV.continuous
  obtain ⟨Mg, -, hMg⟩ := hg.isLatticePeriodic.exists_abs_le hg.continuous
  refine ⟨((N - n : ℕ) : ℝ) * dt * (-H₀ 0 - Mv) - Mg, fun _ ⟨α, hα, hr⟩ ↦ ?_⟩
  rw [hr, slDiscreteCost_apply]
  have hc : ∑ _j : Fin (N - n), dt * (-H₀ 0 - Mv) = ((N - n : ℕ) : ℝ) * dt * (-H₀ 0 - Mv) := by
    simp [mul_assoc]
  have hsum : ((N - n : ℕ) : ℝ) * dt * (-H₀ 0 - Mv) ≤
      ∑ j : Fin (N - n), dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1)) :=
    hc ▸ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (by linarith [neg_apply_zero_le_lagrangianOf ((slDiscreteAdmissible_iff.mp hα) j),
        (abs_le.mp (hMv (slDiscreteTraj x dt α j.1))).1]) hdt
  linarith [(abs_le.mp (hMg (slDiscreteTraj x dt α (N - n)))).1]

private lemma slDiscreteCost_succ_eq {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {dt : ℝ} {N n : ℕ}
    (hn : n < N) (x : EuclideanSpace ℝ (Fin d)) (α : Fin (N - n) → EuclideanSpace ℝ (Fin d)) :
    slDiscreteCost H₀ V g dt N x n α =
      slDiscreteCost H₀ V g dt N (x - dt • α ⟨0, Nat.sub_pos_of_lt hn⟩) (n + 1)
        (fun i ↦ α ⟨1 + i.1, by omega⟩) +
        dt * (lagrangianOf H₀ (α ⟨0, Nat.sub_pos_of_lt hn⟩) + V x) := by
  have hm : N - (n + 1) + 1 = N - n := by omega
  let e : Fin ((N - (n + 1)) + 1) ≃ Fin (N - n) := (Fin.castOrderIso hm).toEquiv
  let α₀ : EuclideanSpace ℝ (Fin d) := α ⟨0, Nat.sub_pos_of_lt hn⟩
  let α_tail : Fin (N - (n + 1)) → EuclideanSpace ℝ (Fin d) := fun i ↦ α ⟨1 + i.1, by omega⟩
  let β : Fin (N - (n + 1) + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ α (e i)
  have he0 : β 0 = α₀ := congrArg α (Fin.ext rfl)
  have he_succ : ∀ i : Fin (N - (n + 1)), β i.succ = α_tail i := fun i ↦
    congrArg α (Fin.ext (Nat.add_comm i.1 1))
  have htr : ∀ k, slDiscreteTraj x dt α k = slDiscreteTraj x dt β k := fun k ↦ by
    simp only [slDiscreteTraj_apply]
    congr 2
    exact (Fintype.sum_equiv e _ _ fun i ↦ by simp [β, e]).symm
  have htr_tail : ∀ k, slDiscreteTraj x dt β (k + 1) =
      slDiscreteTraj (x - dt • α₀) dt α_tail k := fun k ↦ by
    simpa [he0, show (fun m ↦ β m.succ) = α_tail from funext he_succ] using
      slDiscreteTraj_succ_tail x dt β k
  rw [slDiscreteCost_apply, slDiscreteCost_apply]
  have hsum : (∑ j : Fin (N - n),
        dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1))) =
      ∑ i : Fin (N - (n + 1) + 1),
        dt * (lagrangianOf H₀ (β i) + V (slDiscreteTraj x dt β i.1)) :=
    (Fintype.sum_equiv e _ _ fun i ↦ by rw [show (e i).1 = i.1 from rfl, htr i.1]).symm
  rw [hsum, Fin.sum_univ_succ, htr (N - n), congrArg (slDiscreteTraj x dt β) hm.symm,
    htr_tail (N - (n + 1))]
  have hsum_tail : (∑ j : Fin (N - (n + 1)),
        dt * (lagrangianOf H₀ (β j.succ) + V (slDiscreteTraj x dt β j.succ.1))) =
      ∑ j : Fin (N - (n + 1)),
        dt * (lagrangianOf H₀ (α_tail j) + V (slDiscreteTraj (x - dt • α₀) dt α_tail j.1)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [he_succ j, Fin.val_succ, htr_tail j.1]
  rw [show slDiscreteTraj x dt β (0 : Fin (N - (n + 1) + 1)).1 = x by simp, hsum_tail, he0]
  change (dt * (lagrangianOf H₀ α₀ + V x) + _) + _ = _; ring

private lemma slOptControls_succ_tail {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {dt : ℝ} (hdt : 0 < dt) {N n : ℕ} (hn : n < N)
    {x : EuclideanSpace ℝ (Fin d)} {α : Fin (N - n) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ slOptControls H₀ V g dt N n x) :
    (fun i : Fin (N - (n + 1)) ↦ α ⟨1 + i.1, by omega⟩) ∈
        slOptControls H₀ V g dt N (n + 1) (x - dt • α ⟨0, Nat.sub_pos_of_lt hn⟩) ∧
      slValue H₀ V g dt N n x =
        slValue H₀ V g dt N (n + 1) (x - dt • α ⟨0, Nat.sub_pos_of_lt hn⟩) +
          dt * (lagrangianOf H₀ (α ⟨0, Nat.sub_pos_of_lt hn⟩) + V x) := by
  rw [mem_slOptControls_iff] at hα
  rcases hα with ⟨hα_adm, hα_eq⟩
  let α₀ : EuclideanSpace ℝ (Fin d) := α ⟨0, Nat.sub_pos_of_lt hn⟩
  let α_tail : Fin (N - (n + 1)) → EuclideanSpace ℝ (Fin d) := fun i ↦ α ⟨1 + i.1, by omega⟩
  have hα₀_dom : α₀ ∈ lagrangianDom H₀ :=
    (slDiscreteAdmissible_iff.mp hα_adm) ⟨0, Nat.sub_pos_of_lt hn⟩
  have htail_adm : slDiscreteAdmissible H₀ (n + 1) N α_tail :=
    slDiscreteAdmissible_iff.mpr fun i ↦
      (slDiscreteAdmissible_iff.mp hα_adm) ⟨1 + i.1, by omega⟩
  have hcost := slDiscreteCost_succ_eq (H₀ := H₀) (V := V) (g := g) (dt := dt) hn x α
  have hstep_le : slValue H₀ V g dt N n x ≤
      slValue H₀ V g dt N (n + 1) (x - dt • α₀) + dt * (lagrangianOf H₀ α₀ + V x) := by
    rw [slValue_eq_slScheme hH₀ hV hg hdt hn.le x, slScheme_eq_slStep H₀ V g dt hn x,
      show slScheme H₀ V g dt N (n + 1) = slValue H₀ V g dt N (n + 1) from
        funext fun y ↦ (slValue_eq_slScheme hH₀ hV hg hdt hn y).symm,
      slStep_def]
    exact csInf_le (bddBelow_slStep_set hV (lipschitzWith_slValue hH₀ hV hg hdt.le rfl hn)
      hH₀.continuous hdt.le x) ⟨α₀, hα₀_dom, rfl⟩
  have htail_le : slValue H₀ V g dt N (n + 1) (x - dt • α₀) ≤
      slDiscreteCost H₀ V g dt N (x - dt • α₀) (n + 1) α_tail := by
    rw [slValue_def]
    exact csInf_le (bddBelow_slDiscreteCost_set hV hg hdt.le N (n + 1) _) ⟨α_tail, htail_adm, rfl⟩
  refine ⟨mem_slOptControls_iff.mpr ⟨htail_adm, by linarith⟩, by linarith⟩

/-- Bellman optimality along an optimal discrete control: for every `j` with `n + j ≤ N`, the
shifted tail `fun i ↦ α ⟨j + i.1, _⟩` is optimal starting from `slDiscreteTraj x dt α j` at
step `n + j`. -/
theorem slOptControls_tail_mem {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {dt : ℝ} (hdt : 0 < dt) {N n : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {α : Fin (N - n) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ slOptControls H₀ V g dt N n x) {j : ℕ} (hj : n + j ≤ N) :
    (fun i : Fin (N - (n + j)) ↦ α ⟨j + i.1, by omega⟩) ∈
      slOptControls H₀ V g dt N (n + j) (slDiscreteTraj x dt α j) := by
  induction j with
  | zero =>
    simpa [slDiscreteTraj_zero] using hα
  | succ j ih =>
    have hj_lt : n + j < N := by omega
    have hprev := ih (by omega)
    have hstep := (slOptControls_succ_tail hH₀ hV hg hdt hj_lt hprev).1
    have htr : slDiscreteTraj x dt α j - dt • α ⟨j + 0, by omega⟩ =
        slDiscreteTraj x dt α (j + 1) :=
      (slDiscreteTraj_succ x dt α (by omega)).symm
    have hcast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
        {f : Fin (N - m₁) → EuclideanSpace ℝ (Fin d)}
        {g' : Fin (N - m₂) → EuclideanSpace ℝ (Fin d)}
        {x₁ x₂ : EuclideanSpace ℝ (Fin d)},
        (∀ i : Fin (N - m₂), f ⟨i.1, by omega⟩ = g' i) → x₁ = x₂ →
        f ∈ slOptControls H₀ V g dt N m₁ x₁ →
        g' ∈ slOptControls H₀ V g dt N m₂ x₂ := by
      rintro m₁ _ rfl f g' x₁ _ hfg rfl hf
      rwa [show g' = f from funext fun i ↦ (hfg i).symm.trans (congrArg f (Fin.ext rfl))]
    exact hcast (Nat.add_assoc n j 1)
      (fun i ↦ congrArg α (Fin.ext (by dsimp only; omega))) htr hstep

/-- Single-step Bellman optimality equation and minimizer inequality along an optimal discrete
control `α ∈ slOptControls H₀ V g dt N n x` at any index `j : Fin (N - n)`. -/
theorem slValue_step_eq_of_mem_slOptControls {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {dt : ℝ} (hdt : 0 < dt) {N n : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {α : Fin (N - n) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ slOptControls H₀ V g dt N n x) (j : Fin (N - n)) :
    slValue H₀ V g dt N (n + j.1) (slDiscreteTraj x dt α j.1) =
        slValue H₀ V g dt N (n + j.1 + 1) (slDiscreteTraj x dt α j.1 - dt • α j) +
          dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1)) ∧
      ∀ β ∈ lagrangianDom H₀,
        slValue H₀ V g dt N (n + j.1 + 1) (slDiscreteTraj x dt α j.1 - dt • α j) +
            dt * lagrangianOf H₀ (α j) ≤
          slValue H₀ V g dt N (n + j.1 + 1) (slDiscreteTraj x dt α j.1 - dt • β) +
            dt * lagrangianOf H₀ β := by
  have hk_lt : n + j.1 < N := by omega
  have htail := slOptControls_tail_mem hH₀ hV hg hdt hα (j := j.1) hk_lt.le
  have hbell := (slOptControls_succ_tail hH₀ hV hg hdt hk_lt htail).2
  have hη : (⟨j.1 + 0, by omega⟩ : Fin (N - n)) = j := Fin.ext (Nat.add_zero j.1)
  simp only [hη] at hbell
  refine ⟨hbell, fun β hβ ↦ ?_⟩
  let Xk := slDiscreteTraj x dt α j.1
  have hstep : slValue H₀ V g dt N (n + j.1) Xk ≤
      slValue H₀ V g dt N (n + j.1 + 1) (Xk - dt • β) + dt * (lagrangianOf H₀ β + V Xk) := by
    rw [slValue_eq_slScheme hH₀ hV hg hdt hk_lt.le Xk,
      slScheme_eq_slStep H₀ V g dt hk_lt Xk,
      show slScheme H₀ V g dt N (n + j.1 + 1) = slValue H₀ V g dt N (n + j.1 + 1) from
        funext fun y ↦ (slValue_eq_slScheme hH₀ hV hg hdt hk_lt y).symm,
      slStep_def]
    exact csInf_le (bddBelow_slStep_set hV (lipschitzWith_slValue hH₀ hV hg hdt.le rfl hk_lt)
      hH₀.continuous hdt.le Xk) ⟨β, hβ, rfl⟩
  linarith

/-- **Lemma 3.3(i) (`\label{lemma:optimal_control}`, line 698)**: uniform bound on all components
of every optimal discrete control `α ∈ slOptControls H₀ V g dt N n x`, independent of `dt`, `N`,
`n`, and `x`, under `(H1)–(H2)`, `(V1)`, and `(G1)` alone. -/
theorem lemma_optimal_control_i {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (T : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {dt : ℝ} {N n : ℕ}, 0 < dt → (N : ℝ) * dt = T → n ≤ N →
      ∀ x, ∀ α ∈ slOptControls H₀ V g dt N n x, ∀ j : Fin (N - n), ‖α j‖ ≤ R := by
  let Ksp : ℝ := max T 0 * (Kv : ℝ) + (Kg : ℝ)
  have hKsp_nn : 0 ≤ Ksp := by positivity
  obtain ⟨CL, hCL⟩ := exists_linear_le_lagrangianOf hH₀.continuous (Ksp + 1)
  refine ⟨max 0 (CL + lagrangianOf H₀ 0), le_max_left 0 _, fun {dt N n} hdt hNT _ x α hα j ↦ ?_⟩
  have hT_nn : 0 ≤ T := hNT ▸ mul_nonneg (Nat.cast_nonneg N) hdt.le
  have hmax : max T 0 = T := max_eq_left hT_nn
  have hKsp_eq : Ksp = T * (Kv : ℝ) + (Kg : ℝ) := by simp [Ksp, hmax]
  obtain ⟨-, hmin⟩ := slValue_step_eq_of_mem_slOptControls hH₀ hV hg hdt hα j
  have h0 := hmin 0 (zero_mem_lagrangianDom hH₀)
  simp only [smul_zero, sub_zero] at h0
  have hlip :=
    (lipschitzWith_slValue hH₀ hV hg hdt.le hNT (by omega : n + j.1 + 1 ≤ N)).dist_le_mul
      (slDiscreteTraj x dt α j.1) (slDiscreteTraj x dt α j.1 - dt • α j)
  rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hdt.le,
    Real.coe_toNNReal _ (hKsp_eq ▸ hKsp_nn), ← hKsp_eq] at hlip
  have hL_up : dt * lagrangianOf H₀ (α j) ≤ dt * (lagrangianOf H₀ 0 + Ksp * ‖α j‖) := by
    nlinarith [(abs_le.mp hlip).2]
  have hL_le : lagrangianOf H₀ (α j) ≤ lagrangianOf H₀ 0 + Ksp * ‖α j‖ :=
    le_of_mul_le_mul_left hL_up hdt
  have hα_dom : α j ∈ lagrangianDom H₀ :=
    (slDiscreteAdmissible_iff.mp (mem_slOptControls_iff.mp hα).1) j
  have hlb := hCL (α j) hα_dom
  exact (show ‖α j‖ ≤ CL + lagrangianOf H₀ 0 by linarith).trans (le_max_right 0 _)

end OptimalDiscreteControls

/-! ### Convex-Analytic and Semiconcave Differentiability Core -/

section ConvexAndSemiconcaveCore

variable {d : ℕ}

private lemma mem_subdifferential_lagrangianEReal_of_sub_norm_le
    {H₀ : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    {α₀ : EuclideanSpace ℝ (Fin d)} (hα₀ : α₀ ∈ lagrangianDom H₀)
    (hlb : ∀ β ∈ lagrangianDom H₀, lagrangianOf H₀ α₀ - K * ‖β - α₀‖ ≤ lagrangianOf H₀ β) :
    ∃ p : EuclideanSpace ℝ (Fin d),
      p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (lagrangianEReal H₀) α₀ := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set (E × ℝ) := {q : E × ℝ | q.2 < lagrangianOf H₀ α₀ - K * ‖q.1 - α₀‖}
  let T : Set (E × ℝ) := {q : E × ℝ | lagrangianEReal H₀ q.1 ≤ (q.2 : EReal)}
  have hS_conv : Convex ℝ S := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    dsimp only [S] at hq₁ hq₂
    change a * q₁.2 + b * q₂.2 <
      lagrangianOf H₀ α₀ - K * ‖(a • q₁.1 + b • q₂.1) - α₀‖
    have hdiff : (a • q₁.1 + b • q₂.1) - α₀ = a • (q₁.1 - α₀) + b • (q₂.1 - α₀) := by
      calc (a • q₁.1 + b • q₂.1) - α₀
          = (a • q₁.1 + b • q₂.1) - (a + b) • α₀ := by rw [hab, one_smul]
        _ = a • (q₁.1 - α₀) + b • (q₂.1 - α₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hnorm : ‖(a • q₁.1 + b • q₂.1) - α₀‖ ≤ a * ‖q₁.1 - α₀‖ + b * ‖q₂.1 - α₀‖ := by
      rw [hdiff]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_smul, Real.norm_of_nonneg (by assumption)]
    have hKnorm : K * ‖(a • q₁.1 + b • q₂.1) - α₀‖ ≤
        a * (K * ‖q₁.1 - α₀‖) + b * (K * ‖q₂.1 - α₀‖) := by
      linarith [mul_le_mul_of_nonneg_left hnorm hK]
    have hlt_comb : a * q₁.2 + b * q₂.2 <
        a * (lagrangianOf H₀ α₀ - K * ‖q₁.1 - α₀‖) +
          b * (lagrangianOf H₀ α₀ - K * ‖q₂.1 - α₀‖) := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hq₂
      · have h1 := mul_lt_mul_of_pos_left hq₁ ha_pos
        have h2 := mul_le_mul_of_nonneg_left hq₂.le hb
        linarith
    linarith [show a * (lagrangianOf H₀ α₀ - K * ‖q₁.1 - α₀‖) +
        b * (lagrangianOf H₀ α₀ - K * ‖q₂.1 - α₀‖) =
        lagrangianOf H₀ α₀ - (a * (K * ‖q₁.1 - α₀‖) + b * (K * ‖q₂.1 - α₀‖)) by
      linear_combination lagrangianOf H₀ α₀ * hab]
  have hS_open : IsOpen S := by
    have heq : S = (fun q : E × ℝ ↦ q.2 + K * ‖q.1 - α₀‖) ⁻¹' Set.Iio (lagrangianOf H₀ α₀) := by
      ext q; simp only [S, Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
      exact lt_sub_iff_add_lt
    rw [heq]; exact isOpen_Iio.preimage (by fun_prop)
  have hT_conv : Convex ℝ T := by
    simpa only [T, funext (lagrangianEReal_def H₀)] using
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) (fun p ↦ (H₀ p : EReal))
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_iff]; rintro ⟨β, r⟩ ⟨hS, hT⟩
    change r < lagrangianOf H₀ α₀ - K * ‖β - α₀‖ at hS
    change lagrangianEReal H₀ β ≤ (r : EReal) at hT
    have hβ_dom : β ∈ lagrangianDom H₀ :=
      mem_lagrangianDom_iff.mpr (ne_top_of_le_ne_top (EReal.coe_ne_top r) hT)
    rw [← coe_lagrangianOf_eq hβ_dom, EReal.coe_le_coe_iff] at hT
    linarith [hlb β hβ_dom]
  obtain ⟨φ, u, hφS, hφT⟩ := geometric_hahn_banach_open hS_conv hS_open hT_conv hdisj
  let ℓ : E →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let c : ℝ := φ (0, 1)
  have hφ_split : ∀ (z : E) (r : ℝ), φ (z, r) = ℓ z + c * r := fun z r ↦ by
    have hz : ((z, r) : E × ℝ) = (z, 0) + r • ((0 : E), (1 : ℝ)) := by simp
    rw [hz, map_add, map_smul, smul_eq_mul, mul_comm c r]; rfl
  have hα₀_T : (α₀, lagrangianOf H₀ α₀) ∈ T := by
    change lagrangianEReal H₀ α₀ ≤ (lagrangianOf H₀ α₀ : EReal)
    rw [coe_lagrangianOf_eq hα₀]
  have hα₀_S : ∀ {ε : ℝ}, 0 < ε → (α₀, lagrangianOf H₀ α₀ - ε) ∈ S := fun {ε} hε ↦ by
    change lagrangianOf H₀ α₀ - ε < lagrangianOf H₀ α₀ - K * ‖α₀ - α₀‖
    simp only [sub_self, norm_zero, mul_zero, sub_zero]; linarith
  have hc_pos : 0 < c := by
    have h1 := hφS (α₀, lagrangianOf H₀ α₀ - 1) (hα₀_S one_pos)
    have h2 := hφT (α₀, lagrangianOf H₀ α₀) hα₀_T
    rw [hφ_split] at h1 h2; linarith
  let p : E := (InnerProductSpace.toDual ℝ E).symm ((-c⁻¹) • ℓ)
  refine ⟨p, ?_⟩
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨lagrangianEReal_ne_bot H₀ α₀, mem_lagrangianDom_iff.mp hα₀, fun β ↦ ?_⟩
  by_cases hβ : β ∈ lagrangianDom H₀
  · rw [← coe_lagrangianOf_eq hα₀, ← coe_lagrangianOf_eq hβ, innerₗ_apply_apply,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hφS (α₀, lagrangianOf H₀ α₀ - ε) (hα₀_S hε)
    have h2 := hφT (β, lagrangianOf H₀ β) (by
      change lagrangianEReal H₀ β ≤ (lagrangianOf H₀ β : EReal); rw [coe_lagrangianOf_eq hβ])
    rw [hφ_split] at h1 h2
    have hcomb : c * (lagrangianOf H₀ α₀ - ε) ≤ c * lagrangianOf H₀ β + ℓ (β - α₀) := by
      rw [map_sub]; linarith
    have hdiv := (div_le_div_iff_of_pos_right hc_pos).mpr hcomb
    have hp_val : ⟪β - α₀, p⟫ = (-c⁻¹) * ℓ (β - α₀) := by
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
      dsimp only [p]
      rw [LinearIsometryEquiv.apply_symm_apply, _root_.smul_apply, smul_eq_mul]
    have hsimp1 : c * (lagrangianOf H₀ α₀ - ε) / c = lagrangianOf H₀ α₀ - ε :=
      mul_div_cancel_left₀ _ hc_pos.ne'
    have hsimp2 : (c * lagrangianOf H₀ β + ℓ (β - α₀)) / c =
        lagrangianOf H₀ β - (-c⁻¹) * ℓ (β - α₀) := by field_simp [hc_pos.ne']; ring
    rw [hsimp1, hsimp2, ← hp_val] at hdiv
    linarith
  · rw [mem_lagrangianDom_iff, not_not] at hβ; rw [hβ]; exact le_top

/-- Regularity of a single-step Bellman minimizer **without** assuming `lagrangianDom H₀` is
closed: if `α₀ ∈ lagrangianDom H₀` minimizes `β ↦ v (x - dt • β) + dt * lagrangianOf H₀ β`
for `Ksp`-Lipschitz `v` and `0 < dt`, then `α₀ ∈ Set.range (gradient H₀) ⊆ interior
(lagrangianDom H₀)` and `lagrangianOf H₀` is differentiable at `α₀`. -/
theorem mem_range_gradient_of_isMin_slStep {H₀ v : EuclideanSpace ℝ (Fin d) → ℝ} {Ksp : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hH₀_sc : StrictConvexOn ℝ Set.univ H₀)
    (hv : LipschitzWith Ksp v) {dt : ℝ} (hdt : 0 < dt) {x α₀ : EuclideanSpace ℝ (Fin d)}
    (hα₀ : α₀ ∈ lagrangianDom H₀)
    (hmin : ∀ β ∈ lagrangianDom H₀,
      v (x - dt • α₀) + dt * lagrangianOf H₀ α₀ ≤ v (x - dt • β) + dt * lagrangianOf H₀ β) :
    α₀ ∈ Set.range (gradient H₀) ∧ DifferentiableAt ℝ (lagrangianOf H₀) α₀ ∧
      ∃ r > 0, ball α₀ r ⊆ lagrangianDom H₀ := by
  have hlb : ∀ β ∈ lagrangianDom H₀,
      lagrangianOf H₀ α₀ - (Ksp : ℝ) * ‖β - α₀‖ ≤ lagrangianOf H₀ β := fun β hβ ↦ by
    have hd := hv.dist_le_mul (x - dt • β) (x - dt • α₀)
    rw [Real.dist_eq, dist_eq_norm, show (x - dt • β) - (x - dt • α₀) = -(dt • (β - α₀)) by
      rw [smul_sub]; abel, norm_neg, norm_smul, Real.norm_of_nonneg hdt.le] at hd
    have hmul : dt * (lagrangianOf H₀ α₀ - (Ksp : ℝ) * ‖β - α₀‖) ≤ dt * lagrangianOf H₀ β := by
      nlinarith [hmin β hβ, (abs_le.mp hd).2]
    exact le_of_mul_le_mul_left hmul hdt
  obtain ⟨p, hp⟩ := mem_subdifferential_lagrangianEReal_of_sub_norm_le Ksp.coe_nonneg hα₀ hlb
  have hbi : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))).flip
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (H₀ z : EReal))) p = (H₀ p : EReal) := by
    rw [flip_innerₗ]
    exact congrFun (Dynamics.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ_coe hH₀.convexOn) p
  have hp' : p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))).flip
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (H₀ z : EReal))) α₀ := by
    rw [flip_innerₗ, ← funext (lagrangianEReal_def H₀)]; exact hp
  have hα₀_sub := (TauCeti.mem_subdifferential_fenchelConjugate_iff
    (innerₗ (EuclideanSpace ℝ (Fin d))) hbi).mp hp'
  have hH₀_diff : Differentiable ℝ H₀ := hH₀.contDiff.differentiable (by norm_num)
  have hα₀_eq : α₀ = gradient H₀ p :=
    (hH₀_sc.mem_subdifferential_iff_eq_gradient (hH₀_diff p)).mp hα₀_sub
  have hopen : IsOpen (Set.range (gradient H₀)) := hH₀_sc.isOpen_range_gradient hH₀_diff
  have hrng_eq : Set.range (gradient H₀) = interior (lagrangianDom H₀) := by
    simpa only [lagrangianDom_def, lagrangianEReal_def] using
      hH₀_sc.range_gradient_eq_interior_effectiveDomain hH₀_diff
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen α₀ ⟨p, hα₀_eq.symm⟩
  exact ⟨⟨p, hα₀_eq.symm⟩,
    hα₀_eq ▸ (hasGradientAt_lagrangianOf hH₀_sc hH₀_diff p).differentiableAt,
    r, hr, hball.trans (hrng_eq ▸ interior_subset)⟩

private lemma hasGradientAt_of_convexOn_eventually_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F Ψ : E → ℝ} {y q : E}
    (hF : ConvexOn ℝ Set.univ F) (hΨ : HasGradientAt Ψ q y) (heq : F y = Ψ y)
    (hle : ∀ᶠ z in 𝓝 y, F z ≤ Ψ z) :
    HasGradientAt F q y := by
  obtain ⟨p, hp⟩ := hF.exists_forall_add_inner_le isOpen_univ (mem_univ y)
  have hpq : p = q := by
    by_contra hne
    set d : E := p - q
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlim : Tendsto (fun t : ℝ ↦ y + t • d) (𝓝[>] 0) (𝓝 y) :=
      (Continuous.tendsto' (by fun_prop) 0 y (by simp)).mono_left nhdsWithin_le_nhds
    have hgrad := (hasGradientAt_iff_isLittleO.mp hΨ).bound (half_pos hd_pos)
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖d‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖d‖ * (t * ‖d‖) := by
      filter_upwards [hlim.eventually (hle.and hgrad), self_mem_nhdsWithin] with t ⟨hz, hg⟩ ht
      have ht_pos : 0 < t := ht
      have h1 := hp (y + t • d) (mem_univ _)
      rw [add_sub_cancel_left] at h1 hg
      have hg' : Ψ (y + t • d) - Ψ y - ⟪q, t • d⟫ ≤ (‖d‖ / 2) * ‖t • d‖ :=
        (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hg)
      have hcomm : ⟪d, p⟫ = ⟪p, d⟫ := real_inner_comm _ _
      have hinner : ⟪t • d, p⟫ - ⟪q, t • d⟫ = t * ‖d‖ ^ 2 := by
        rw [real_inner_smul_left, real_inner_smul_right, hcomm,
          ← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hg'
      linarith
    have hev' : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖d‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
      filter_upwards [hev, self_mem_nhdsWithin] with t ht (ht_pos : 0 < t)
      exact le_of_mul_le_mul_left (by linarith) ht_pos
    have hle_c := le_of_tendsto
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ ‖d‖ ^ 2) (𝓝[>] 0) (𝓝 (‖d‖ ^ 2))) hev'
    nlinarith [sq_pos_of_pos hd_pos]
  subst hpq
  rw [hasGradientAt_iff_isLittleO] at hΨ ⊢
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [hle, Asymptotics.isLittleO_iff.mp hΨ hc] with z hz_le hz_o
  have hlo : 0 ≤ F z - F y - ⟪p, z - y⟫ := by
    have := hp z (mem_univ _); rw [real_inner_comm] at this; linarith
  have hhi : F z - F y - ⟪p, z - y⟫ ≤ Ψ z - Ψ y - ⟪p, z - y⟫ := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hlo]
  exact hhi.trans ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hz_o))

private lemma hasGradientAt_half_mul_norm_sq_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : ℝ) (y : E) :
    HasGradientAt (fun z : E ↦ (C / 2) * ‖z‖ ^ 2) (C • y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((HasFDerivAt.norm_sq (hasFDerivAt_id y)).const_mul (C / 2)).congr_fderiv ?_
  ext v; simp; ring

private lemma hasGradientAt_add_local {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z + g z) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub_local {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z - g z) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

/-- **Touch-from-below semiconcave differentiability**: if `u` is continuous and periodically
semiconcave and a function `ψ` differentiable at `y` touches `u` from below at `y`, then `u` is
differentiable at `y` with the same gradient. -/
theorem hasGradientAt_of_isPeriodicSemiConcaveDiff_touchBelow {Csc : ℝ}
    {u ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u)
    (hu_sc : Dynamics.IsPeriodicSemiConcaveDiff Csc u) {y q : EuclideanSpace ℝ (Fin d)}
    (hψ : HasGradientAt ψ q y) (heq : ψ y = u y) (hle : ∀ᶠ z in 𝓝 y, ψ z ≤ u z) :
    HasGradientAt u q y := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (Csc / 2) * ‖z‖ ^ 2 - u z
  let Ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (Csc / 2) * ‖z‖ ^ 2 - ψ z
  have hF_conv : ConvexOn ℝ Set.univ F :=
    ((Dynamics.isPeriodicSemiConcaveDiff_iff_convexOn hu_cont).mp hu_sc).2
  have hΨ_grad : HasGradientAt Ψ (Csc • y - q) y :=
    hasGradientAt_sub_local (hasGradientAt_half_mul_norm_sq_local Csc y) hψ
  have hF_grad := hasGradientAt_of_convexOn_eventually_le hF_conv hΨ_grad
    (by simp [F, Ψ, heq]) (hle.mono fun z hz ↦ by dsimp [F, Ψ]; linarith)
  have hu_grad : HasGradientAt (fun z ↦ (Csc / 2) * ‖z‖ ^ 2 - F z)
      (Csc • y - (Csc • y - q)) y :=
    hasGradientAt_sub_local (hasGradientAt_half_mul_norm_sq_local Csc y) hF_grad
  have heq_u : (fun z ↦ (Csc / 2) * ‖z‖ ^ 2 - F z) = u := funext fun z ↦ by dsimp [F]; ring
  rw [heq_u, sub_sub_cancel] at hu_grad
  exact hu_grad

/-- **Two-semiconcave sum differentiability**: if continuous semiconcave functions `u₁, u₂` have
sum `u₁ + u₂` touched from below at `x` by a function `φ` differentiable at `x`, then both `u₁`
and `u₂` are differentiable at `x` and `gradient u₁ x + gradient u₂ x = gradient φ x`. -/
theorem differentiableAt_add_of_isPeriodicSemiConcaveDiff_touchBelow {C₁ C₂ : ℝ}
    {u₁ u₂ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₁_cont : Continuous u₁) (hu₂_cont : Continuous u₂)
    (hu₁_sc : Dynamics.IsPeriodicSemiConcaveDiff C₁ u₁)
    (hu₂_sc : Dynamics.IsPeriodicSemiConcaveDiff C₂ u₂) {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (heq : φ x = u₁ x + u₂ x)
    (hle : ∀ᶠ z in 𝓝 x, φ z ≤ u₁ z + u₂ z) :
    DifferentiableAt ℝ u₁ x ∧ DifferentiableAt ℝ u₂ x ∧
      gradient u₁ x + gradient u₂ x = gradient φ x := by
  let F₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (C₁ / 2) * ‖z‖ ^ 2 - u₁ z
  let F₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (C₂ / 2) * ‖z‖ ^ 2 - u₂ z
  let Ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ((C₁ + C₂) / 2) * ‖z‖ ^ 2 - φ z
  have hF₁_conv : ConvexOn ℝ Set.univ F₁ :=
    ((Dynamics.isPeriodicSemiConcaveDiff_iff_convexOn hu₁_cont).mp hu₁_sc).2
  have hF₂_conv : ConvexOn ℝ Set.univ F₂ :=
    ((Dynamics.isPeriodicSemiConcaveDiff_iff_convexOn hu₂_cont).mp hu₂_sc).2
  have hF₁₂_conv : ConvexOn ℝ Set.univ (fun z ↦ F₁ z + F₂ z) := hF₁_conv.add hF₂_conv
  have hΨ_grad : HasGradientAt Ψ ((C₁ + C₂) • x - gradient φ x) x :=
    hasGradientAt_sub_local (hasGradientAt_half_mul_norm_sq_local (C₁ + C₂) x) hφ.hasGradientAt
  have hF₁₂_grad := hasGradientAt_of_convexOn_eventually_le hF₁₂_conv hΨ_grad
    (by simp [F₁, F₂, Ψ, heq]; ring) (hle.mono fun z hz ↦ by dsimp [F₁, F₂, Ψ]; linarith)
  obtain ⟨p₂, hp₂⟩ := hF₂_conv.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  let Ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Ψ z - (F₂ x + ⟪z - x, p₂⟫)
  have hlin : HasGradientAt (fun z ↦ F₂ x + ⟪z - x, p₂⟫) p₂ x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmap : (fun z : EuclideanSpace ℝ (Fin d) ↦ F₂ x + ⟪z - x, p₂⟫) =
        (fun _ ↦ F₂ x - ⟪x, p₂⟫) + ⇑(innerSL ℝ p₂) := funext fun z ↦ by
      dsimp only [Pi.add_apply]
      rw [innerSL_apply_apply, show ⟪p₂, z⟫ = ⟪z, p₂⟫ from real_inner_comm _ _, inner_sub_left]
      ring
    rw [hmap]
    refine ((hasFDerivAt_const (F₂ x - ⟪x, p₂⟫) x).add
      (innerSL ℝ p₂).hasFDerivAt).congr_fderiv ?_
    ext w
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hΨ₁_grad : HasGradientAt Ψ₁ ((C₁ + C₂) • x - gradient φ x - p₂) x :=
    hasGradientAt_sub_local hΨ_grad hlin
  have hF₁_grad := hasGradientAt_of_convexOn_eventually_le hF₁_conv hΨ₁_grad
    (by dsimp only [Ψ₁, F₁, F₂, Ψ]; rw [sub_self, inner_zero_left, heq]; ring)
    (hle.mono fun z hz ↦ by
      have h2 := hp₂ z (mem_univ z)
      dsimp only [Ψ₁, F₁, F₂, Ψ] at *
      linarith)
  have hF₂_grad : HasGradientAt F₂ p₂ x := by
    have hsub := hasGradientAt_sub_local hF₁₂_grad hF₁_grad
    have heq_f₂ : (fun z ↦ F₁ z + F₂ z - F₁ z) = F₂ := funext fun _ ↦ by ring
    have hgrad_eq : (C₁ + C₂) • x - gradient φ x - ((C₁ + C₂) • x - gradient φ x - p₂) = p₂ := by
      abel
    rwa [heq_f₂, hgrad_eq] at hsub
  have hu₁_grad : HasGradientAt u₁ (C₁ • x - ((C₁ + C₂) • x - gradient φ x - p₂)) x := by
    have hsub := hasGradientAt_sub_local (hasGradientAt_half_mul_norm_sq_local C₁ x) hF₁_grad
    have heq_u₁ : (fun z ↦ (C₁ / 2) * ‖z‖ ^ 2 - F₁ z) = u₁ := funext fun z ↦ by
      dsimp only [F₁]; ring
    rwa [heq_u₁] at hsub
  have hu₂_grad : HasGradientAt u₂ (C₂ • x - p₂) x := by
    have hsub := hasGradientAt_sub_local (hasGradientAt_half_mul_norm_sq_local C₂ x) hF₂_grad
    have heq_u₂ : (fun z ↦ (C₂ / 2) * ‖z‖ ^ 2 - F₂ z) = u₂ := funext fun z ↦ by
      dsimp only [F₂]; ring
    rwa [heq_u₂] at hsub
  refine ⟨hu₁_grad.differentiableAt, hu₂_grad.differentiableAt, ?_⟩
  rw [hu₁_grad.gradient, hu₂_grad.gradient, add_smul]; abel

/-- **Semiconcave Bellman step regularity**: when `v` is both `Ksp`-Lipschitz and semiconcave
(`IsPeriodicSemiConcaveDiff`), any step minimizer `α₀ ∈ lagrangianDom H₀` lies in
`Set.range (gradient H₀)`, `lagrangianOf H₀` is differentiable at `α₀`, `v` is differentiable at
`x - dt • α₀`, and `gradient v (x - dt • α₀) = gradient (lagrangianOf H₀) α₀`. -/
theorem hasGradientAt_of_isMin_slStep_semiconcave {H₀ v : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ksp : ℝ≥0} {Csc : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hv_lip : LipschitzWith Ksp v)
    (hv_sc : Dynamics.IsPeriodicSemiConcaveDiff Csc v) {dt : ℝ} (hdt : 0 < dt)
    {x α₀ : EuclideanSpace ℝ (Fin d)} (hα₀ : α₀ ∈ lagrangianDom H₀)
    (hmin : ∀ β ∈ lagrangianDom H₀,
      v (x - dt • α₀) + dt * lagrangianOf H₀ α₀ ≤ v (x - dt • β) + dt * lagrangianOf H₀ β) :
    α₀ ∈ Set.range (gradient H₀) ∧ DifferentiableAt ℝ (lagrangianOf H₀) α₀ ∧
      DifferentiableAt ℝ v (x - dt • α₀) ∧
      gradient v (x - dt • α₀) = gradient (lagrangianOf H₀) α₀ := by
  obtain ⟨hrng, hL_diff, r, hr, hball⟩ :=
    mem_range_gradient_of_isMin_slStep hH₀ hH₀_sc hv_lip hdt hα₀ hmin
  obtain ⟨p, hp⟩ := hrng
  have hH₀_diff : Differentiable ℝ H₀ := hH₀.contDiff.differentiable (by norm_num)
  have hL_grad : HasGradientAt (lagrangianOf H₀) p α₀ :=
    hp ▸ hasGradientAt_lagrangianOf hH₀_sc hH₀_diff p
  let z₀ : EuclideanSpace ℝ (Fin d) := x - dt • α₀
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    v z₀ + dt * lagrangianOf H₀ α₀ - dt * lagrangianOf H₀ (α₀ - dt⁻¹ • (y - z₀))
  have hβ_fderiv : HasFDerivAt (fun y ↦ α₀ - dt⁻¹ • (y - z₀))
      ((-dt⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z₀ := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) α₀ z₀).sub
      (((hasFDerivAt_id z₀).sub (hasFDerivAt_const z₀ z₀)).const_smul dt⁻¹)
    refine h1.congr_fderiv ?_
    ext w; simp [neg_smul]
  have hψ_fderiv :
      HasFDerivAt ψ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p) z₀ := by
    have hL_at : HasFDerivAt (lagrangianOf H₀)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p) (α₀ - dt⁻¹ • (z₀ - z₀)) := by
      simpa using hL_grad.hasFDerivAt
    have hcomp := (hL_at.comp z₀ hβ_fderiv).const_mul dt
    have hsub := (hasFDerivAt_const (𝕜 := ℝ) (v z₀ + dt * lagrangianOf H₀ α₀) z₀).sub hcomp
    refine hsub.congr_fderiv ?_
    ext w; simp [hdt.ne']
  have hψ_grad : HasGradientAt ψ p z₀ := hasGradientAt_iff_hasFDerivAt.mpr hψ_fderiv
  have hle : ∀ᶠ y in 𝓝 z₀, ψ y ≤ v y := by
    filter_upwards [Metric.ball_mem_nhds z₀ (mul_pos hdt hr)] with y hy
    let β : EuclideanSpace ℝ (Fin d) := α₀ - dt⁻¹ • (y - z₀)
    have hβ_mem : β ∈ lagrangianDom H₀ := hball (by
      rw [Metric.mem_ball, dist_eq_norm, show β - α₀ = -(dt⁻¹ • (y - z₀)) by simp [β],
        norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdt.le),
        ← div_eq_inv_mul, div_lt_iff₀ hdt, mul_comm r dt]
      simpa [Metric.mem_ball, dist_eq_norm] using hy)
    have hx_eq : x - dt • β = y := by
      dsimp only [β]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hdt.ne', one_smul]
      dsimp only [z₀]; abel
    have hm := hmin β hβ_mem
    rw [hx_eq] at hm
    dsimp only [ψ]; linarith
  have hv_grad := hasGradientAt_of_isPeriodicSemiConcaveDiff_touchBelow hv_lip.continuous hv_sc
    hψ_grad (by simp [ψ]) hle
  exact ⟨⟨p, hp⟩, hL_diff, hv_grad.differentiableAt,
    by rw [hv_grad.gradient, hL_grad.gradient]⟩

/-- **Mollification gradient-limit differentiability**: if `v` is `K`-Lipschitz and `gradient v y`
converges to `q₀` along differentiability points `y → x`, then `HasGradientAt v q₀ x`. -/
theorem hasGradientAt_of_tendsto_gradient {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : LipschitzWith K v)
    {x q₀ : EuclideanSpace ℝ (Fin d)}
    (hlim : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ ball x δ,
      DifferentiableAt ℝ v y → ‖gradient v y - q₀‖ ≤ ε) :
    HasGradientAt v q₀ x := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := hlim (ε / 2) (half_pos hε)
  let ρ : ℕ → ContDiffBump (0 : E) :=
    fun n ↦ ContDiffBump.shrinking (c := (0 : E)) one_pos n
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  let vn : ℕ → E → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  have hvn_diff : ∀ n y, DifferentiableAt ℝ (vn n) y := fun n y ↦
    (((ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hv.continuous.locallyIntegrable (n := ⊤)).differentiable
      (by simp)) y
  have hfderiv_bd : ∀ n ≥ N, ∀ y ∈ ball x (δ / 2),
      ‖fderiv ℝ (vn n) y - InnerProductSpace.toDual ℝ E q₀‖ ≤ ε / 2 := fun n hn y hy ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun w ↦ ?_
    rw [_root_.sub_apply, InnerProductSpace.toDual_apply_apply]
    have hfd := hv.fderiv_normed_convolution_apply (μ := volume) (ρ n) y w
    have hconv_eq : ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun z ↦ lineDeriv ℝ v z w) y =
        ∫ t, (ρ n).normed volume t * lineDeriv ℝ v (y - t) w := by
      simp [convolution_def]
    have hi1 : Integrable (fun t ↦ (ρ n).normed volume t * lineDeriv ℝ v (y - t) w) volume := by
      have hm : AEStronglyMeasurable (fun t ↦ lineDeriv ℝ v (y - t) w) volume :=
        ((measurable_lineDeriv hv.continuous).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact ((ρ n).integrable_normed.bdd_mul hm
        (Eventually.of_forall fun t ↦ norm_lineDeriv_le_of_lipschitz ℝ hv)).congr
        (Eventually.of_forall fun t ↦ mul_comm _ _)
    have hi2 : Integrable (fun t ↦ (ρ n).normed volume t * ⟪q₀, w⟫) volume :=
      (ρ n).integrable_normed.mul_const _
    have hq_int : ⟪q₀, w⟫ = ∫ t, (ρ n).normed volume t * ⟪q₀, w⟫ := by
      rw [integral_mul_const, (ρ n).integral_normed, one_mul]
    rw [hfd, hconv_eq, Real.norm_eq_abs]
    conv_lhs => arg 1; arg 2; rw [hq_int]
    rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hae : ∀ᵐ t ∂volume, ‖(ρ n).normed volume t * lineDeriv ℝ v (y - t) w -
        (ρ n).normed volume t * ⟪q₀, w⟫‖ ≤ (ρ n).normed volume t * ((ε / 2) * ‖w‖) := by
      filter_upwards [(volume.measurePreserving_sub_left y).quasiMeasurePreserving.ae
        (hv.ae_differentiableAt (μ := volume))] with t ht_diff
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg ((ρ n).nonneg_normed t)]
      by_cases ht_supp : t ∈ Function.support ((ρ n).normed volume)
      · rw [(ρ n).support_normed_eq, mem_ball_zero_iff] at ht_supp
        have hrOut : (ρ n).rOut < δ / 2 := by
          have hr_eq : (ρ n).rOut = 1 / ((n : ℝ) + 1) := ContDiffBump.rOut_shrinking one_pos n
          have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          linarith
        have hyt : y - t ∈ ball x δ := by
          rw [mem_ball, dist_eq_norm] at hy ⊢
          calc ‖y - t - x‖ = ‖(y - x) - t‖ := by congr 1; abel
            _ ≤ ‖y - x‖ + ‖t‖ := norm_sub_le _ _
            _ < δ / 2 + δ / 2 := add_lt_add hy (ht_supp.trans hrOut)
            _ = δ := add_halves δ
        have hld : lineDeriv ℝ v (y - t) w = ⟪gradient v (y - t), w⟫ := by
          rw [ht_diff.lineDeriv_eq_fderiv, inner_gradient_left]
        rw [hld, ← inner_sub_left, Real.norm_eq_abs]
        have hcs : |⟪gradient v (y - t) - q₀, w⟫| ≤ (ε / 2) * ‖w‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hball (y - t) hyt ht_diff) (norm_nonneg w))
        exact mul_le_mul_of_nonneg_left hcs ((ρ n).nonneg_normed t)
      · rw [Function.notMem_support.mp ht_supp, zero_mul, zero_mul]
    have hint := integral_mono_ae (hi1.sub hi2).norm ((ρ n).integrable_normed.mul_const _) hae
    rwa [integral_mul_const, (ρ n).integral_normed, one_mul] at hint
  have hvn_mvt : ∀ n ≥ N, ∀ h : E, x + h ∈ ball x (δ / 2) →
      |vn n (x + h) - vn n x - ⟪q₀, h⟫| ≤ (ε / 2) * ‖h‖ := fun n hn h hh ↦ by
    let φ : E → ℝ := fun z ↦ vn n z - InnerProductSpace.toDual ℝ E q₀ z
    have hdiff : ∀ z ∈ ball x (δ / 2), DifferentiableAt ℝ φ z := fun z _ ↦
      (hvn_diff n z).sub (InnerProductSpace.toDual ℝ E q₀).differentiableAt
    have hbound : ∀ z ∈ ball x (δ / 2), ‖fderiv ℝ φ z‖ ≤ ε / 2 := fun z hz ↦ by
      have hfd : fderiv ℝ φ z = fderiv ℝ (vn n) z - InnerProductSpace.toDual ℝ E q₀ := by
        change fderiv ℝ (fun w ↦ vn n w - InnerProductSpace.toDual ℝ E q₀ w) z = _
        rw [fderiv_fun_sub (hvn_diff n z) (InnerProductSpace.toDual ℝ E q₀).differentiableAt,
          ContinuousLinearMap.fderiv]
      rw [hfd]; exact hfderiv_bd n hn z hz
    have hmvt := (convex_ball x (δ / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
      (mem_ball_self (half_pos hδ)) hh
    simp only [φ, Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply,
      add_sub_cancel_left] at hmvt
    have hsub_in : ⟪q₀, x + h⟫ - ⟪q₀, x⟫ = ⟪q₀, h⟫ := by
      rw [← inner_sub_right, add_sub_cancel_left]
    simpa only [show vn n (x + h) - ⟪q₀, x + h⟫ - (vn n x - ⟪q₀, x⟫) =
      vn n (x + h) - vn n x - ⟪q₀, h⟫ by linarith [hsub_in]] using hmvt
  have hlim_pt : ∀ z : E, Tendsto (fun n ↦ vn n z) atTop (𝓝 (v z)) := fun z ↦ by
    have hdist : ∀ n, dist (vn n z) (v z) ≤ (K : ℝ) * (1 / ((n : ℝ) + 1)) := fun n ↦ by
      rw [← ContDiffBump.rOut_shrinking (c := (0 : E)) one_pos n]
      exact (ρ n).dist_normed_convolution_le hv.continuous.aestronglyMeasurable fun y hy ↦ by
        rw [mem_ball, dist_comm] at hy
        exact (hv.dist_le_mul y z).trans (mul_le_mul_of_nonneg_left (dist_comm y z ▸ hy.le)
          K.coe_nonneg)
    have h0 : Tendsto (fun n : ℕ ↦ (K : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_apply, mul_zero] using
        (tendsto_const_nhds (x := (K : ℝ))).mul (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) hdist h0
  filter_upwards [Metric.ball_mem_nhds (0 : E) (half_pos hδ)] with h hh
  have hh_ball : x + h ∈ ball x (δ / 2) := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  have htend : Tendsto (fun n ↦ |vn n (x + h) - vn n x - ⟪q₀, h⟫|) atTop
      (𝓝 |v (x + h) - v x - ⟪q₀, h⟫|) :=
    (((hlim_pt (x + h)).sub (hlim_pt x)).sub tendsto_const_nhds).abs
  have hle_half :=
    le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun n hn ↦ hvn_mvt n hn h hh_ball⟩)
  rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply]
  exact hle_half.trans (mul_le_mul_of_nonneg_right (half_le_self hε.le) (norm_nonneg h))

end ConvexAndSemiconcaveCore

/-! ### Lemma 3.3(ii)–(iv), Remark 3.4, and Almost-Everywhere Uniqueness -/

section OptimalControlProperties

variable {d : ℕ}

/-- **Lemma 3.3(iv) (`\eqref{optimal_control_2}`, lines 707–711)**: along any optimal discrete
control `α ∈ slOptControls H₀ V g dt N n x`, every component `α j` lies in
`Set.range (gradient H₀)`, `lagrangianOf H₀` is differentiable at `α j`, `slValue ... (n + j + 1)`
is differentiable at `X_j - dt • α j`, and `∇ u_{n+j+1}^{\Delta t}(X_j - dt α_j) = ∇ L(α_j)`. -/
theorem lemma_optimal_control_iv {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N n : ℕ} (hdt : 0 < dt)
    (hNT : (N : ℝ) * dt = T) (_hn : n < N)
    {x : EuclideanSpace ℝ (Fin d)} {α : Fin (N - n) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ slOptControls H₀ V g dt N n x) (j : Fin (N - n)) :
    α j ∈ Set.range (gradient H₀) ∧
      DifferentiableAt ℝ (lagrangianOf H₀) (α j) ∧
      DifferentiableAt ℝ (slValue H₀ V g dt N (n + j.1 + 1))
        (slDiscreteTraj x dt α j.1 - dt • α j) ∧
      gradient (slValue H₀ V g dt N (n + j.1 + 1))
        (slDiscreteTraj x dt α j.1 - dt • α j) = gradient (lagrangianOf H₀) (α j) := by
  have hVp := hV.toIsPaperPotential
  obtain ⟨-, hmin⟩ := slValue_step_eq_of_mem_slOptControls hH₀ hVp hg hdt hα j
  have hk_le : n + j.1 + 1 ≤ N := by omega
  have hαj_dom : α j ∈ lagrangianDom H₀ :=
    (slDiscreteAdmissible_iff.mp (mem_slOptControls_iff.mp hα).1) j
  exact hasGradientAt_of_isMin_slStep_semiconcave hH₀ hH₀_sc
    (lipschitzWith_slValue hH₀ hVp hg hdt.le hNT hk_le)
    (isPeriodicSemiConcaveDiff_slValue hH₀ hV hg hdt.le hNT hk_le)
    hdt hαj_dom hmin

/-- **Remark 3.4 (`\eqref{optimal_control_3}`, lines 715–720)**: specialization of Lemma 3.3(iv)
to the initial step `j = 0`, `k = n`: `∇ u_{n+1}^{\Delta t}(x - dt α₀) = ∇ L(α₀)`. -/
theorem rem_optimal_control_3 {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N n : ℕ} (hdt : 0 < dt)
    (hNT : (N : ℝ) * dt = T) (hn : n < N)
    {x : EuclideanSpace ℝ (Fin d)} {α : Fin (N - n) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ slOptControls H₀ V g dt N n x) :
    α ⟨0, Nat.sub_pos_of_lt hn⟩ ∈ Set.range (gradient H₀) ∧
      DifferentiableAt ℝ (lagrangianOf H₀) (α ⟨0, Nat.sub_pos_of_lt hn⟩) ∧
      DifferentiableAt ℝ (slValue H₀ V g dt N (n + 1))
        (x - dt • α ⟨0, Nat.sub_pos_of_lt hn⟩) ∧
      gradient (slValue H₀ V g dt N (n + 1))
        (x - dt • α ⟨0, Nat.sub_pos_of_lt hn⟩) =
        gradient (lagrangianOf H₀) (α ⟨0, Nat.sub_pos_of_lt hn⟩) := by
  simpa [slDiscreteTraj_zero] using
    lemma_optimal_control_iv hH₀ hH₀_sc hV hg hdt hNT hn hα ⟨0, Nat.sub_pos_of_lt hn⟩

private lemma isPeriodicSemiConcaveDiff_comp_sub {C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Dynamics.IsPeriodicSemiConcaveDiff C u)
    (c : EuclideanSpace ℝ (Fin d)) :
    Dynamics.IsPeriodicSemiConcaveDiff C (fun y ↦ u (y - c)) := by
  refine ⟨fun x k ↦ ?_, fun x y ↦ ?_⟩
  · have h1 : Dynamics.intShift k x - c = Dynamics.intShift k (x - c) := by
      simp [Dynamics.intShift_def]; abel
    dsimp only; rw [h1]; exact hu.1 (x - c) k
  · simpa only [add_sub_right_comm, sub_right_comm] using hu.2 (x - c) y

private lemma isPeriodicSemiConcaveDiff_const_mul {C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Dynamics.IsPeriodicSemiConcaveDiff C u)
    {c : ℝ} (hc : 0 ≤ c) :
    Dynamics.IsPeriodicSemiConcaveDiff (c * C) (fun y ↦ c * u y) := by
  refine ⟨fun x k ↦ by dsimp only; rw [hu.1 x k], fun x y ↦ ?_⟩
  dsimp only
  have heq : c * u (x + y) + c * u (x - y) - 2 * (c * u x) =
      c * (u (x + y) + u (x - y) - 2 * u x) := by ring
  rw [heq, mul_assoc]; exact mul_le_mul_of_nonneg_left (hu.2 x y) hc

private lemma slOptControls_head_grad_eq {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N n : ℕ} (hdt : 0 < dt)
    (hNT : (N : ℝ) * dt = T) (hn : n < N) {x : EuclideanSpace ℝ (Fin d)}
    (hx_diff : DifferentiableAt ℝ (slValue H₀ V g dt N n) x)
    {α : Fin (N - n) → EuclideanSpace ℝ (Fin d)} (hα : α ∈ slOptControls H₀ V g dt N n x) :
    DifferentiableAt ℝ V x ∧
      DifferentiableAt ℝ (lagrangianOf H₀) (α ⟨0, Nat.sub_pos_of_lt hn⟩) ∧
      gradient (slValue H₀ V g dt N n) x =
        gradient (lagrangianOf H₀) (α ⟨0, Nat.sub_pos_of_lt hn⟩) + dt • gradient V x ∧
      α ⟨0, Nat.sub_pos_of_lt hn⟩ =
        gradient H₀ (gradient (slValue H₀ V g dt N n) x - dt • gradient V x) := by
  have hVp := hV.toIsPaperPotential
  let α₀ : EuclideanSpace ℝ (Fin d) := α ⟨0, Nat.sub_pos_of_lt hn⟩
  have hα₀_dom : α₀ ∈ lagrangianDom H₀ :=
    (slDiscreteAdmissible_iff.mp (mem_slOptControls_iff.mp hα).1) ⟨0, Nat.sub_pos_of_lt hn⟩
  let u₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ slValue H₀ V g dt N (n + 1) (y - dt • α₀)
  let u₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ dt * V y
  let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ slValue H₀ V g dt N n y - dt * lagrangianOf H₀ α₀
  have hu₁_cont : Continuous u₁ :=
    (lipschitzWith_slValue hH₀ hVp hg hdt.le hNT hn).continuous.comp
      (continuous_id.sub continuous_const)
  have hu₂_cont : Continuous u₂ := continuous_const.mul hVp.continuous
  have hu₁_sc : Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ) + T * max Cv 0) u₁ :=
    isPeriodicSemiConcaveDiff_comp_sub (isPeriodicSemiConcaveDiff_slValue hH₀ hV hg hdt.le hNT hn)
      (dt • α₀)
  have hu₂_sc : Dynamics.IsPeriodicSemiConcaveDiff (dt * Cv) u₂ :=
    isPeriodicSemiConcaveDiff_const_mul hV.isPeriodicSemiConcaveDiff hdt.le
  have hφ_diff : DifferentiableAt ℝ φ x := hx_diff.sub_const _
  have hφ_grad : gradient φ x = gradient (slValue H₀ V g dt N n) x := by
    have hg1 : HasGradientAt φ (gradient (slValue H₀ V g dt N n) x) x := by
      have hsub := hasGradientAt_sub_local hx_diff.hasGradientAt
        (hasGradientAt_const x (dt * lagrangianOf H₀ α₀))
      rwa [sub_zero] at hsub
    exact hg1.gradient
  obtain ⟨hstep_eq, _⟩ := slValue_step_eq_of_mem_slOptControls hH₀ hVp hg hdt hα
    ⟨0, Nat.sub_pos_of_lt hn⟩
  simp only [Nat.add_zero, slDiscreteTraj_zero] at hstep_eq
  have heq : φ x = u₁ x + u₂ x := by dsimp [φ, u₁, u₂]; linarith
  have hle : ∀ y : EuclideanSpace ℝ (Fin d), φ y ≤ u₁ y + u₂ y := fun y ↦ by
    have hstep : slValue H₀ V g dt N n y ≤
        slValue H₀ V g dt N (n + 1) (y - dt • α₀) + dt * (lagrangianOf H₀ α₀ + V y) := by
      rw [slValue_eq_slScheme hH₀ hVp hg hdt hn.le y, slScheme_eq_slStep H₀ V g dt hn y,
        show slScheme H₀ V g dt N (n + 1) = slValue H₀ V g dt N (n + 1) from
          funext fun w ↦ (slValue_eq_slScheme hH₀ hVp hg hdt hn w).symm,
        slStep_def]
      exact csInf_le (bddBelow_slStep_set hVp (lipschitzWith_slValue hH₀ hVp hg hdt.le hNT hn)
        hH₀.continuous hdt.le y) ⟨α₀, hα₀_dom, rfl⟩
    dsimp [φ, u₁, u₂]; linarith
  obtain ⟨hu₁_diff, hu₂_diff, hgrad_sum⟩ :=
    differentiableAt_add_of_isPeriodicSemiConcaveDiff_touchBelow hu₁_cont hu₂_cont hu₁_sc hu₂_sc
      hφ_diff heq (Eventually.of_forall hle)
  have hVx : DifferentiableAt ℝ V x := by
    have hinv := hu₂_diff.const_mul dt⁻¹
    simpa [u₂, hdt.ne'] using hinv
  have hu₂_grad : gradient u₂ x = dt • gradient V x := by
    have hg2 : HasGradientAt u₂ (dt • gradient V x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact hVx.hasGradientAt.hasFDerivAt.const_mul dt
    exact hg2.gradient
  obtain ⟨hrng, hL_diff, hnext_diff, hnext_grad⟩ :=
    rem_optimal_control_3 hH₀ hH₀_sc hV hg hdt hNT hn hα
  have hu₁_grad : gradient u₁ x = gradient (slValue H₀ V g dt N (n + 1)) (x - dt • α₀) := by
    have htr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - dt • α₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
      ((hasFDerivAt_id x).sub (hasFDerivAt_const (dt • α₀) x)).congr_fderiv (by simp)
    have hcomp := hnext_diff.hasGradientAt.hasFDerivAt.comp x htr
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp :
      HasGradientAt u₁ (gradient (slValue H₀ V g dt N (n + 1)) (x - dt • α₀)) x).gradient
  have hgrad_eq : gradient (slValue H₀ V g dt N n) x =
      gradient (lagrangianOf H₀) α₀ + dt • gradient V x := by
    rw [← hφ_grad, ← hgrad_sum, hu₁_grad, hnext_grad, hu₂_grad]
  have hH₀_diff : Differentiable ℝ H₀ := hH₀.contDiff.differentiable (by norm_num)
  have hα₀_uniq : α₀ = gradient H₀ (gradient (slValue H₀ V g dt N n) x - dt • gradient V x) := by
    rw [show gradient (slValue H₀ V g dt N n) x - dt • gradient V x =
        gradient (lagrangianOf H₀) α₀ by rw [hgrad_eq, add_sub_cancel_right]]
    exact (gradient_gradient_lagrangianOf hH₀_sc hH₀_diff hrng).symm
  exact ⟨hVx, hL_diff, hgrad_eq, hα₀_uniq⟩

private lemma unique_slOptControls_of_differentiableAt_aux {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} (hdt : 0 < dt) {N : ℕ}
    (hNT : (N : ℝ) * dt = T) :
    ∀ m n : ℕ, m = N - n → n < N → ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (slValue H₀ V g dt N n) x →
      ∃! α, α ∈ slOptControls H₀ V g dt N n x := by
  intro m; induction m with
  | zero => intro n hm hn; omega
  | succ m ih =>
    intro n hm hn x hx_diff
    obtain ⟨α, hα⟩ := slOptControls_nonempty hH₀ hV.toIsPaperPotential hg hdt hn.le x
    refine ⟨α, hα, fun β hβ ↦ ?_⟩
    have hα₀ := (slOptControls_head_grad_eq hH₀ hH₀_sc hV hg hdt hNT hn hx_diff hα).2.2.2
    have hβ₀ := (slOptControls_head_grad_eq hH₀ hH₀_sc hV hg hdt hNT hn hx_diff hβ).2.2.2
    have h0_eq : β ⟨0, Nat.sub_pos_of_lt hn⟩ = α ⟨0, Nat.sub_pos_of_lt hn⟩ := by
      rw [hβ₀, hα₀]
    funext j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · have hj_eq : j = ⟨0, Nat.sub_pos_of_lt hn⟩ := Fin.ext hj0
      rw [hj_eq, h0_eq]
    · have hn1 : n + 1 < N := by omega
      have hx1_diff := (rem_optimal_control_3 hH₀ hH₀_sc hV hg hdt hNT hn hα).2.2.1
      have hα_tail := (slOptControls_succ_tail hH₀ hV.toIsPaperPotential hg hdt hn hα).1
      have hβ_tail := (slOptControls_succ_tail hH₀ hV.toIsPaperPotential hg hdt hn hβ).1
      rw [h0_eq] at hβ_tail
      obtain ⟨γ, _, hγ_uniq⟩ := ih (n + 1) (by omega) hn1
        (x - dt • α ⟨0, Nat.sub_pos_of_lt hn⟩) hx1_diff
      have heq_tail : (fun i : Fin (N - (n + 1)) ↦ β ⟨1 + i.1, by omega⟩) =
          (fun i : Fin (N - (n + 1)) ↦ α ⟨1 + i.1, by omega⟩) :=
        (hγ_uniq _ hβ_tail).trans (hγ_uniq _ hα_tail).symm
      have hj_eq := congrFun heq_tail ⟨j.1 - 1, by omega⟩
      have hidx : (⟨1 + (j.1 - 1), by omega⟩ : Fin (N - n)) = j :=
        Fin.ext (by dsimp only; omega)
      rwa [hidx] at hj_eq

/-- **Lemma 3.3(iii) forward (`(⇒)`) and `\eqref{optimal_control_1}`**: if `slValue ... n` is
differentiable at `x`, then `V` is differentiable at `x`, there is a unique optimal control
`α ∈ slOptControls H₀ V g dt N n x`, and `∇ u_n^{\Delta t}(x) = ∇ L(α₀) + \Delta t ∇ V(x)`. -/
theorem lemma_optimal_control_iii_forward {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N n : ℕ} (hdt : 0 < dt)
    (hNT : (N : ℝ) * dt = T) (hn : n < N) {x : EuclideanSpace ℝ (Fin d)}
    (hx_diff : DifferentiableAt ℝ (slValue H₀ V g dt N n) x) :
    DifferentiableAt ℝ V x ∧ (∃! α, α ∈ slOptControls H₀ V g dt N n x) ∧
      ∀ α ∈ slOptControls H₀ V g dt N n x,
        DifferentiableAt ℝ (lagrangianOf H₀) (α ⟨0, Nat.sub_pos_of_lt hn⟩) ∧
        gradient (slValue H₀ V g dt N n) x =
          gradient (lagrangianOf H₀) (α ⟨0, Nat.sub_pos_of_lt hn⟩) + dt • gradient V x := by
  have huniq := unique_slOptControls_of_differentiableAt_aux hH₀ hH₀_sc hV hg hdt hNT (N - n) n
    rfl hn x hx_diff
  obtain ⟨α₀, hα₀, -⟩ := id huniq
  have hhead := slOptControls_head_grad_eq hH₀ hH₀_sc hV hg hdt hNT hn hx_diff hα₀
  exact ⟨hhead.1, huniq, fun α hα ↦
    let h := slOptControls_head_grad_eq hH₀ hH₀_sc hV hg hdt hNT hn hx_diff hα
    ⟨h.2.1, h.2.2.1⟩⟩

private lemma coe_mul_lagrangianEReal_ne_bot {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {dt : ℝ} (hdt : 0 < dt) (v : EuclideanSpace ℝ (Fin d)) :
    (dt : EReal) * lagrangianEReal H₀ v ≠ ⊥ := by
  have hne := lagrangianEReal_ne_bot H₀ v
  cases h : lagrangianEReal H₀ v with
  | bot => exact absurd h hne
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rw [EReal.coe_mul_top_of_pos hdt]; simp

private lemma sum_coe_mul_lagrangianEReal_ne_bot {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {dt : ℝ} (hdt : 0 < dt) {m : ℕ} (s : Finset (Fin m))
    (γ : Fin m → EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ s, (dt : EReal) * lagrangianEReal H₀ (γ j)) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr ⟨coe_mul_lagrangianEReal_ne_bot hdt (γ a), ih⟩

private lemma lowerSemicontinuous_sum_lagrangianEReal {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {dt : ℝ} (hdt : 0 < dt) (m : ℕ) :
    LowerSemicontinuous (fun γ : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin m, (dt : EReal) * lagrangianEReal H₀ (γ j)) := by
  have hterm : ∀ j : Fin m, LowerSemicontinuous (fun γ : Fin m → EuclideanSpace ℝ (Fin d) ↦
      (dt : EReal) * lagrangianEReal H₀ (γ j)) := fun j ↦ by
    have hmul : Continuous fun y : EReal ↦ (dt : EReal) * y :=
      continuous_iff_continuousAt.mpr fun y ↦ (EReal.continuousAt_mul (p := ((dt : EReal), y))
        (Or.inl (EReal.coe_ne_zero.mpr hdt.ne')) (Or.inl (EReal.coe_ne_zero.mpr hdt.ne'))
        (Or.inl (EReal.coe_ne_bot dt)) (Or.inl (EReal.coe_ne_top dt))).comp
        (continuousAt_const.prodMk continuousAt_id)
    have hlsc_L : LowerSemicontinuous (lagrangianEReal H₀) := by
      rw [funext (lagrangianEReal_def H₀)]
      exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _
    exact hmul.comp_lowerSemicontinuous (hlsc_L.comp (continuous_apply j))
      fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hdt.le)
  have hind : ∀ s : Finset (Fin m),
      LowerSemicontinuous (fun γ : Fin m → EuclideanSpace ℝ (Fin d) ↦
        ∑ j ∈ s, (dt : EReal) * lagrangianEReal H₀ (γ j)) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp [lowerSemicontinuous_const]
    | insert a s ha ih =>
      have heq : (fun γ : Fin m → EuclideanSpace ℝ (Fin d) ↦
          ∑ j ∈ insert a s, (dt : EReal) * lagrangianEReal H₀ (γ j)) =
          fun γ ↦ (dt : EReal) * lagrangianEReal H₀ (γ a) +
            ∑ j ∈ s, (dt : EReal) * lagrangianEReal H₀ (γ j) :=
        funext fun γ ↦ Finset.sum_insert ha
      rw [heq]
      exact (hterm a).add' ih fun γ ↦ EReal.continuousAt_add
        (Or.inr (sum_coe_mul_lagrangianEReal_ne_bot hdt s γ))
        (Or.inl (coe_mul_lagrangianEReal_ne_bot hdt (γ a)))
  exact hind Finset.univ

private lemma continuous_slDiscreteTraj {m : ℕ} (dt : ℝ) (k : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      slDiscreteTraj p.1 dt p.2 k) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      slDiscreteTraj p.1 dt p.2 k) =
      fun p ↦ p.1 - dt • ∑ i : Fin m, if i.1 < k then p.2 i else 0 :=
    funext fun p ↦ slDiscreteTraj_apply p.1 dt p.2 k
  rw [heq]
  have hsum : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
        ∑ i : Fin m, if i.1 < k then p.2 i else 0) := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    by_cases hi : i.1 < k <;> simp only [hi, ↓reduceIte] <;> fun_prop
  exact continuous_fst.sub (hsum.const_smul dt)

/-- **Lemma 3.3(iii) backward (`(⇐)`)**: if `V` is differentiable at `x` and `slOptControls`
at `(x, n)` is a singleton `{α}`, then `slValue ... n` is differentiable at `x`. -/
theorem lemma_optimal_control_iii_backward {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N n : ℕ} (hdt : 0 < dt)
    (hNT : (N : ℝ) * dt = T) (hn : n < N) {x : EuclideanSpace ℝ (Fin d)}
    (hVx : DifferentiableAt ℝ V x) (huniq : ∃! α, α ∈ slOptControls H₀ V g dt N n x) :
    DifferentiableAt ℝ (slValue H₀ V g dt N n) x := by
  have hVp := hV.toIsPaperPotential
  obtain ⟨α, hα, hα_uniq⟩ := huniq
  let α₀ : EuclideanSpace ℝ (Fin d) := α ⟨0, Nat.sub_pos_of_lt hn⟩
  obtain ⟨hα₀_rng, -, -, -⟩ := rem_optimal_control_3 hH₀ hH₀_sc hV hg hdt hNT hn hα
  let q₀ : EuclideanSpace ℝ (Fin d) := gradient (lagrangianOf H₀) α₀
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ slValue H₀ V g dt N n y - dt * V y
  have hv_lip : LipschitzWith (Real.toNNReal (T * (Kv : ℝ) + (Kg : ℝ)) +
      Real.toNNReal dt * Kv) v := by
    have hL1 := lipschitzWith_slValue hH₀ hVp hg hdt.le hNT hn.le
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have h1 := hL1.dist_le_mul a b
    have h2 := hVp.lipschitzWith.dist_le_mul a b
    rw [Real.dist_eq] at h1 h2 ⊢
    have hV_diff : |dt * V a - dt * V b| = dt * |V a - V b| := by
      rw [← mul_sub, abs_mul, abs_of_pos hdt]
    have hsub : |v a - v b| ≤ |slValue H₀ V g dt N n a - slValue H₀ V g dt N n b| +
        |dt * V a - dt * V b| := by
      dsimp only [v]
      have heq : (slValue H₀ V g dt N n a - dt * V a) - (slValue H₀ V g dt N n b - dt * V b) =
          (slValue H₀ V g dt N n a - slValue H₀ V g dt N n b) - (dt * V a - dt * V b) := by
        ring
      rw [heq]; exact abs_sub _ _
    have hmul2 : dt * |V a - V b| ≤ dt * ((Kv : ℝ) * dist a b) :=
      mul_le_mul_of_nonneg_left h2 hdt.le
    have hcast : ((Real.toNNReal (T * (Kv : ℝ) + (Kg : ℝ)) + Real.toNNReal dt * Kv : ℝ≥0) : ℝ) =
        ((Real.toNNReal (T * (Kv : ℝ) + (Kg : ℝ)) : ℝ≥0) : ℝ) + dt * (Kv : ℝ) := by
      push_cast; rw [Real.coe_toNNReal dt hdt.le]
    rw [hcast]
    nlinarith [h1, hmul2, hV_diff, hsub]
  have hlim : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ ball x δ,
      DifferentiableAt ℝ v y → ‖gradient v y - q₀‖ ≤ ε := by
    intro ε hε
    by_contra! hneg
    have hseq : ∀ m : ℕ, ∃ y ∈ ball x (1 / ((m : ℝ) + 1)),
        DifferentiableAt ℝ v y ∧ ε < ‖gradient v y - q₀‖ :=
      fun m ↦ hneg (1 / ((m : ℝ) + 1)) (by positivity)
    choose y hy_ball hy_diff hy_gt using hseq
    have hy_lim : Tendsto y atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h1m_inv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have h1m : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [one_div] using h1m_inv
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (mem_ball.mp (hy_ball m)).le) h1m
    have hβ_ex : ∀ m : ℕ, ∃ β ∈ slOptControls H₀ V g dt N n (y m), True := fun m ↦
      let ⟨β, hβ⟩ := slOptControls_nonempty hH₀ hVp hg hdt hn.le (y m); ⟨β, hβ, trivial⟩
    choose β hβ _ using hβ_ex
    obtain ⟨R, hR0, hR_bd⟩ := lemma_optimal_control_i hH₀ hVp hg T
    let K : Set (Fin (N - n) → EuclideanSpace ℝ (Fin d)) :=
      Set.univ.pi fun _ ↦ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    have hK_cpt : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R
    have hβ_K : ∀ m : ℕ, β m ∈ K := fun m j _ ↦
      mem_closedBall_zero_iff.mpr (hR_bd hdt hNT hn.le (y m) (β m) (hβ m) j)
    obtain ⟨β_lim, -, φ, hφ_mono, hφ_lim⟩ := hK_cpt.tendsto_subseq hβ_K
    let L_sum : (Fin (N - n) → EuclideanSpace ℝ (Fin d)) → EReal :=
      fun γ ↦ ∑ j : Fin (N - n), (dt : EReal) * lagrangianEReal H₀ (γ j)
    let rem : EuclideanSpace ℝ (Fin d) × (Fin (N - n) → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p ↦ slValue H₀ V g dt N n p.1 -
        (∑ j : Fin (N - n), dt * V (slDiscreteTraj p.1 dt p.2 j.1)) -
        g (slDiscreteTraj p.1 dt p.2 (N - n))
    have hrem_cont : Continuous rem := by
      have h1 : Continuous (slValue H₀ V g dt N n) :=
        (lipschitzWith_slValue hH₀ hVp hg hdt.le hNT hn.le).continuous
      have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
          (Fin (N - n) → EuclideanSpace ℝ (Fin d)) ↦
          ∑ j : Fin (N - n), dt * V (slDiscreteTraj p.1 dt p.2 j.1)) :=
        continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (hVp.continuous.comp (continuous_slDiscreteTraj dt j.1))
      have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
          (Fin (N - n) → EuclideanSpace ℝ (Fin d)) ↦
          g (slDiscreteTraj p.1 dt p.2 (N - n))) :=
        hg.continuous.comp (continuous_slDiscreteTraj dt (N - n))
      exact ((h1.comp continuous_fst).sub h2).sub h3
    have hep_closed : IsClosed {q : (Fin (N - n) → EuclideanSpace ℝ (Fin d)) × ℝ |
        L_sum q.1 ≤ (q.2 : EReal)} :=
      (lowerSemicontinuous_sum_lagrangianEReal (H₀ := H₀) hdt (N - n)).isClosed_epigraph.preimage
        (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
    have hmem_ep : ∀ m : ℕ, (β (φ m), rem (y (φ m), β (φ m))) ∈
        {q : (Fin (N - n) → EuclideanSpace ℝ (Fin d)) × ℝ | L_sum q.1 ≤ (q.2 : EReal)} := by
      intro m
      obtain ⟨hβ_adm, hβ_cost⟩ := mem_slOptControls_iff.mp (hβ (φ m))
      have hL_eq : L_sum (β (φ m)) = ((∑ j : Fin (N - n),
          dt * lagrangianOf H₀ (β (φ m) j) : ℝ) : EReal) := by
        dsimp only [L_sum]; rw [EReal.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← coe_lagrangianOf_eq ((slDiscreteAdmissible_iff.mp hβ_adm) j), EReal.coe_mul]
      rw [Set.mem_ofPred_eq, hL_eq, EReal.coe_le_coe_iff]
      rw [slDiscreteCost_apply] at hβ_cost
      have hsplit : ∑ j : Fin (N - n),
          dt * (lagrangianOf H₀ (β (φ m) j) + V (slDiscreteTraj (y (φ m)) dt (β (φ m)) j.1)) =
          (∑ j : Fin (N - n), dt * lagrangianOf H₀ (β (φ m) j)) +
            ∑ j : Fin (N - n), dt * V (slDiscreteTraj (y (φ m)) dt (β (φ m)) j.1) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp only [rem]; linarith
    have hlim_ep : (β_lim, rem (x, β_lim)) ∈
        {q : (Fin (N - n) → EuclideanSpace ℝ (Fin d)) × ℝ | L_sum q.1 ≤ (q.2 : EReal)} :=
      hep_closed.mem_of_tendsto
        (hφ_lim.prodMk_nhds (hrem_cont.continuousAt.tendsto.comp
          ((hy_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_lim)))
        (Eventually.of_forall hmem_ep)
    have hβ_lim_adm : slDiscreteAdmissible H₀ n N β_lim :=
      slDiscreteAdmissible_iff.mpr fun j ↦ by
        rw [mem_lagrangianDom_iff]; intro htop
        have hL_top : L_sum β_lim = ⊤ := by
          dsimp only [L_sum]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
            htop, EReal.coe_mul_top_of_pos hdt]
          exact EReal.top_add_of_ne_bot
            (sum_coe_mul_lagrangianEReal_ne_bot hdt (Finset.univ.erase j) β_lim)
        rw [Set.mem_ofPred_eq, hL_top, top_le_iff] at hlim_ep
        exact EReal.coe_ne_top _ hlim_ep
    have hL_lim_eq : L_sum β_lim = ((∑ j : Fin (N - n),
        dt * lagrangianOf H₀ (β_lim j) : ℝ) : EReal) := by
      dsimp only [L_sum]; rw [EReal.coe_finsetSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← coe_lagrangianOf_eq ((slDiscreteAdmissible_iff.mp hβ_lim_adm) j), EReal.coe_mul]
    rw [Set.mem_ofPred_eq, hL_lim_eq, EReal.coe_le_coe_iff] at hlim_ep
    have hcost_le : slDiscreteCost H₀ V g dt N x n β_lim ≤ slValue H₀ V g dt N n x := by
      rw [slDiscreteCost_apply]
      have hsplit : ∑ j : Fin (N - n),
          dt * (lagrangianOf H₀ (β_lim j) + V (slDiscreteTraj x dt β_lim j.1)) =
          (∑ j : Fin (N - n), dt * lagrangianOf H₀ (β_lim j)) +
            ∑ j : Fin (N - n), dt * V (slDiscreteTraj x dt β_lim j.1) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp only [rem] at hlim_ep; linarith
    have hval_le : slValue H₀ V g dt N n x ≤ slDiscreteCost H₀ V g dt N x n β_lim := by
      rw [slValue_def]
      exact csInf_le (bddBelow_slDiscreteCost_set hVp hg hdt.le N n x) ⟨β_lim, hβ_lim_adm, rfl⟩
    have hβ_lim_opt : β_lim ∈ slOptControls H₀ V g dt N n x :=
      mem_slOptControls_iff.mpr ⟨hβ_lim_adm, le_antisymm hval_le hcost_le⟩
    have hβ_eq_α : β_lim = α := hα_uniq β_lim hβ_lim_opt
    have h0_lim : Tendsto (fun m ↦ β (φ m) ⟨0, Nat.sub_pos_of_lt hn⟩) atTop (𝓝 α₀) := by
      have h0_comp : Tendsto (fun m ↦ β (φ m) ⟨0, Nat.sub_pos_of_lt hn⟩) atTop
          (𝓝 (β_lim ⟨0, Nat.sub_pos_of_lt hn⟩)) :=
        (tendsto_pi_nhds.mp hφ_lim) ⟨0, Nat.sub_pos_of_lt hn⟩
      rwa [hβ_eq_α] at h0_comp
    have hgrad_m : ∀ m : ℕ, gradient v (y m) =
        gradient (lagrangianOf H₀) (β m ⟨0, Nat.sub_pos_of_lt hn⟩) := fun m ↦ by
      let bm₀ := β m ⟨0, Nat.sub_pos_of_lt hn⟩
      let rhs : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
        slValue H₀ V g dt N (n + 1) (z - dt • bm₀) + dt * lagrangianOf H₀ bm₀
      have hrhs_cont : Continuous rhs :=
        ((lipschitzWith_slValue hH₀ hVp hg hdt.le hNT hn).continuous.comp
          (continuous_id.sub continuous_const)).add continuous_const
      have hrhs_sc : Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ) + T * max Cv 0) rhs := by
        have h1 := isPeriodicSemiConcaveDiff_comp_sub
          (isPeriodicSemiConcaveDiff_slValue hH₀ hV hg hdt.le hNT hn) (dt • bm₀)
        refine ⟨fun z k ↦ by simp [rhs, h1.1 z k], fun z w ↦ ?_⟩
        dsimp only [rhs]; linarith [h1.2 z w]
      obtain ⟨hstep_eq, _⟩ := slValue_step_eq_of_mem_slOptControls hH₀ hVp hg hdt (hβ m)
        ⟨0, Nat.sub_pos_of_lt hn⟩
      simp only [Nat.add_zero, slDiscreteTraj_zero] at hstep_eq
      have heq_y : v (y m) = rhs (y m) := by dsimp [v, rhs]; linarith
      have hle_all : ∀ z : EuclideanSpace ℝ (Fin d), v z ≤ rhs z := fun z ↦ by
        have hstep : slValue H₀ V g dt N n z ≤
            slValue H₀ V g dt N (n + 1) (z - dt • bm₀) + dt * (lagrangianOf H₀ bm₀ + V z) := by
          rw [slValue_eq_slScheme hH₀ hVp hg hdt hn.le z, slScheme_eq_slStep H₀ V g dt hn z,
            show slScheme H₀ V g dt N (n + 1) = slValue H₀ V g dt N (n + 1) from
              funext fun w ↦ (slValue_eq_slScheme hH₀ hVp hg hdt hn w).symm,
            slStep_def]
          exact csInf_le (bddBelow_slStep_set hVp (lipschitzWith_slValue hH₀ hVp hg hdt.le hNT hn)
            hH₀.continuous hdt.le z)
            ⟨bm₀, (slDiscreteAdmissible_iff.mp (mem_slOptControls_iff.mp (hβ m)).1) _, rfl⟩
        dsimp [v, rhs]; linarith
      have hrhs_grad := hasGradientAt_of_isPeriodicSemiConcaveDiff_touchBelow hrhs_cont hrhs_sc
        (hy_diff m).hasGradientAt heq_y (Eventually.of_forall hle_all)
      obtain ⟨-, -, hnext_diff, hnext_grad⟩ :=
        rem_optimal_control_3 hH₀ hH₀_sc hV hg hdt hNT hn (hβ m)
      have hrhs_grad' : HasGradientAt rhs (gradient (slValue H₀ V g dt N (n + 1))
          (y m - dt • bm₀)) (y m) := by
        have htr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - dt • bm₀)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (y m) :=
          ((hasFDerivAt_id (y m)).sub (hasFDerivAt_const (dt • bm₀) (y m))).congr_fderiv
            (by simp)
        have hcomp := hnext_diff.hasGradientAt.hasFDerivAt.comp (y m) htr
        rw [ContinuousLinearMap.comp_id] at hcomp
        have hsum := hasGradientAt_add_local (hasGradientAt_iff_hasFDerivAt.mpr hcomp)
          (hasGradientAt_const (y m) (dt * lagrangianOf H₀ bm₀))
        rwa [add_zero] at hsum
      have heq_grad :
          gradient v (y m) = gradient (slValue H₀ V g dt N (n + 1)) (y m - dt • bm₀) := by
        rw [← hrhs_grad.gradient, hrhs_grad'.gradient]
      exact heq_grad.trans hnext_grad
    have hH₀_diff : Differentiable ℝ H₀ := hH₀.contDiff.differentiable (by norm_num)
    have hcont_Lgrad : ContinuousAt (gradient (lagrangianOf H₀)) α₀ := by
      have hcd := contDiffOn_one_lagrangianOf hH₀_sc hH₀_diff
      have hopen := hH₀_sc.isOpen_range_gradient hH₀_diff
      have hcont_fd : ContinuousOn (fderiv ℝ (lagrangianOf H₀)) (Set.range (gradient H₀)) := by
        have h1 := hcd.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl
        refine h1.congr fun z hz ↦ ?_
        rw [fderivWithin_eq_fderiv (hopen.uniqueDiffWithinAt hz)
          ((hcd.differentiableOn (by simp) z hz).differentiableAt (hopen.mem_nhds hz))]
      have hcont_g : ContinuousOn (gradient (lagrangianOf H₀)) (Set.range (gradient H₀)) := by
        have heq : (gradient (lagrangianOf H₀)) =
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘
              fderiv ℝ (lagrangianOf H₀) := funext fun _ ↦ rfl
        rw [heq]
        exact ((InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin d))).symm.continuous).comp_continuousOn hcont_fd
      exact hcont_g.continuousAt (hopen.mem_nhds hα₀_rng)
    have hgrad_lim : Tendsto (fun m ↦ gradient v (y (φ m))) atTop (𝓝 q₀) := by
      have hcomp := hcont_Lgrad.tendsto.comp h0_lim
      exact hcomp.congr fun m ↦ (hgrad_m (φ m)).symm
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hgrad_lim ε hε
    have hlt := hM M le_rfl
    rw [dist_eq_norm] at hlt
    exact (hy_gt (φ M)).not_ge hlt.le
  have hv_grad := hasGradientAt_of_tendsto_gradient hv_lip hlim
  have hadd : (fun y ↦ v y + dt * V y) = slValue H₀ V g dt N n := funext fun y ↦ by
    dsimp [v]; ring
  rw [← hadd]
  exact hv_grad.differentiableAt.add (hVx.const_mul dt)

/-- **Lemma 3.3(iii) equivalence (`\eqref{optimal_control_1}`, lines 701–706)**: at any point `x`
where `V` is differentiable, `slValue ... n` is differentiable at `x` if and only if
`slOptControls ... n x` is a singleton `{α}`, in which case `∇ u_n^{\Delta t}(x) = ∇ L(α₀) +
\Delta t ∇ V(x)`. -/
theorem lemma_optimal_control_iii_iff {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N n : ℕ} (hdt : 0 < dt)
    (hNT : (N : ℝ) * dt = T) (hn : n < N) {x : EuclideanSpace ℝ (Fin d)}
    (hVx : DifferentiableAt ℝ V x) :
    DifferentiableAt ℝ (slValue H₀ V g dt N n) x ↔
      ∃! α, α ∈ slOptControls H₀ V g dt N n x :=
  ⟨fun hx ↦ (lemma_optimal_control_iii_forward hH₀ hH₀_sc hV hg hdt hNT hn hx).2.1,
    fun huniq ↦ lemma_optimal_control_iii_backward hH₀ hH₀_sc hV hg hdt hNT hn hVx huniq⟩

/-- **Lemma 3.3(iii) almost-everywhere uniqueness**: `slValue ... n` and `V` are differentiable
almost everywhere on `ℝ^d`, and `slOptControls H₀ V g dt N n x` is a singleton almost
everywhere. -/
theorem ae_unique_slOptControl {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N n : ℕ} (hdt : 0 < dt)
    (hNT : (N : ℝ) * dt = T) (hn : n < N) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (slValue H₀ V g dt N n) x ∧ DifferentiableAt ℝ V x ∧
        ∃! α, α ∈ slOptControls H₀ V g dt N n x := by
  have hVp := hV.toIsPaperPotential
  have hu_ae := (lipschitzWith_slValue hH₀ hVp hg hdt.le hNT hn.le).ae_differentiableAt
    (μ := volume)
  have hV_ae := hVp.lipschitzWith.ae_differentiableAt (μ := volume)
  filter_upwards [hu_ae, hV_ae] with x hx_u hx_V
  exact ⟨hx_u, hx_V, (lemma_optimal_control_iii_forward hH₀ hH₀_sc hV hg hdt hNT hn hx_u).2.1⟩

/-- Almost-everywhere uniqueness of `slOptControls` restricted to the periodic cell
`Dynamics.fundamentalCube d`. -/
theorem ae_unique_slOptControl_fundamentalCube {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N n : ℕ} (hdt : 0 < dt)
    (hNT : (N : ℝ) * dt = T) (hn : n < N) :
    ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Dynamics.fundamentalCube d)),
      DifferentiableAt ℝ (slValue H₀ V g dt N n) x ∧ DifferentiableAt ℝ V x ∧
        ∃! α, α ∈ slOptControls H₀ V g dt N n x :=
  ae_restrict_of_ae (ae_unique_slOptControl hH₀ hH₀_sc hV hg hdt hNT hn)

/-- **Lemma 3.3(ii) (line 699)**: along any optimal control `α ∈ slOptControls H₀ V g dt N n x`
and any interior step `k` with `n < k < N`, the optimal control set starting from
`slDiscreteTraj x dt α (k - n)` at step `k` is the singleton consisting of the shifted tail. -/
theorem lemma_optimal_control_ii {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N n k : ℕ} (hdt : 0 < dt)
    (hNT : (N : ℝ) * dt = T) (hnk : n < k) (hkN : k < N)
    {x : EuclideanSpace ℝ (Fin d)} {α : Fin (N - n) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ slOptControls H₀ V g dt N n x) :
    slOptControls H₀ V g dt N k (slDiscreteTraj x dt α (k - n)) =
      {fun j : Fin (N - k) ↦ α ⟨(k - n) + j.1, by omega⟩} := by
  obtain ⟨m, hm_pos, rfl⟩ : ∃ m : ℕ, 0 < m ∧ k = n + m := ⟨k - n, by omega, by omega⟩
  simp only [Nat.add_sub_cancel_left]
  have htail := slOptControls_tail_mem hH₀ hV.toIsPaperPotential hg hdt hα (j := m) hkN.le
  have hiv := lemma_optimal_control_iv hH₀ hH₀_sc hV hg hdt hNT (by omega : n < N) hα
    ⟨m - 1, by omega⟩
  have htr : slDiscreteTraj x dt α (m - 1) - dt • α ⟨m - 1, by omega⟩ =
      slDiscreteTraj x dt α m := by
    simpa [Nat.sub_add_cancel hm_pos] using
      (slDiscreteTraj_succ x dt α (by omega : m - 1 < N - n)).symm
  have hidx : n + (m - 1) + 1 = n + m := by omega
  have hdiff : DifferentiableAt ℝ (slValue H₀ V g dt N (n + m)) (slDiscreteTraj x dt α m) := by
    have hd := hiv.2.2.1; rw [htr, hidx] at hd; exact hd
  obtain ⟨β, -, hβ_uniq⟩ :=
    (lemma_optimal_control_iii_forward hH₀ hH₀_sc hV hg hdt hNT hkN hdiff).2.1
  ext γ
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hγ ↦ (hβ_uniq γ hγ).trans (hβ_uniq _ htail).symm, fun hγ ↦ hγ ▸ htail⟩

/-- **Bundled Lemma 3.3 (`\label{lemma:optimal_control}`, lines 693–713)**: packages `(i)` uniform
boundedness, `(ii)` interior trajectory uniqueness, `(iii)` differentiability-uniqueness
characterization `\eqref{optimal_control_1}` and a.e. uniqueness, and `(iv)` optimality relation
`\eqref{optimal_control_2}` (`Remark 3.4` at `j = 0`). -/
theorem lemma_optimal_control {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hH₀_sc : StrictConvexOn ℝ Set.univ H₀) (hV : IsSemiconcavePotential Kv Cv V)
    (hg : IsPaperInitialDatum Kg Cg g) (T : ℝ) :
    (∃ R : ℝ, 0 ≤ R ∧ ∀ {dt : ℝ} {N n : ℕ}, 0 < dt → (N : ℝ) * dt = T → n ≤ N →
      ∀ x, ∀ α ∈ slOptControls H₀ V g dt N n x, ∀ j : Fin (N - n), ‖α j‖ ≤ R) ∧
    (∀ {dt : ℝ} {N n k : ℕ}, 0 < dt → (N : ℝ) * dt = T → (hnk : n < k) → (hkN : k < N) →
      ∀ x, ∀ α ∈ slOptControls H₀ V g dt N n x,
        slOptControls H₀ V g dt N k (slDiscreteTraj x dt α (k - n)) =
          {fun j : Fin (N - k) ↦ α ⟨(k - n) + j.1, by omega⟩}) ∧
    (∀ {dt : ℝ} {N n : ℕ}, 0 < dt → (N : ℝ) * dt = T → (hn : n < N) →
      (∀ x, (DifferentiableAt ℝ (slValue H₀ V g dt N n) x →
          DifferentiableAt ℝ V x ∧ (∃! α, α ∈ slOptControls H₀ V g dt N n x) ∧
          ∀ α ∈ slOptControls H₀ V g dt N n x,
            DifferentiableAt ℝ (lagrangianOf H₀) (α ⟨0, Nat.sub_pos_of_lt hn⟩) ∧
            gradient (slValue H₀ V g dt N n) x =
              gradient (lagrangianOf H₀) (α ⟨0, Nat.sub_pos_of_lt hn⟩) + dt • gradient V x) ∧
        (DifferentiableAt ℝ V x → (∃! α, α ∈ slOptControls H₀ V g dt N n x) →
          DifferentiableAt ℝ (slValue H₀ V g dt N n) x)) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        DifferentiableAt ℝ (slValue H₀ V g dt N n) x ∧ DifferentiableAt ℝ V x ∧
          ∃! α, α ∈ slOptControls H₀ V g dt N n x)) ∧
    (∀ {dt : ℝ} {N n : ℕ}, 0 < dt → (N : ℝ) * dt = T → n < N →
      ∀ x, ∀ α ∈ slOptControls H₀ V g dt N n x, ∀ j : Fin (N - n),
        α j ∈ Set.range (gradient H₀) ∧
          DifferentiableAt ℝ (lagrangianOf H₀) (α j) ∧
          DifferentiableAt ℝ (slValue H₀ V g dt N (n + j.1 + 1))
            (slDiscreteTraj x dt α j.1 - dt • α j) ∧
          gradient (slValue H₀ V g dt N (n + j.1 + 1))
            (slDiscreteTraj x dt α j.1 - dt • α j) = gradient (lagrangianOf H₀) (α j)) :=
  ⟨lemma_optimal_control_i hH₀ hV.toIsPaperPotential hg T,
    fun hdt hNT hnk hkN _ _ hα ↦ lemma_optimal_control_ii hH₀ hH₀_sc hV hg hdt hNT hnk hkN hα,
    fun hdt hNT hn ↦ ⟨fun _ ↦
      ⟨fun hx ↦ lemma_optimal_control_iii_forward hH₀ hH₀_sc hV hg hdt hNT hn hx,
        fun hVx huniq ↦ lemma_optimal_control_iii_backward hH₀ hH₀_sc hV hg hdt hNT hn hVx huniq⟩,
      ae_unique_slOptControl hH₀ hH₀_sc hV hg hdt hNT hn⟩,
    fun hdt hNT hn _ _ hα j ↦ lemma_optimal_control_iv hH₀ hH₀_sc hV hg hdt hNT hn hα j⟩

end OptimalControlProperties

end Papers.arxiv_2512_24051
