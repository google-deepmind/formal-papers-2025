module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Boris Shigida, "How
   Memory in Optimization Algorithms Implicitly Modifies the Loss", arXiv:2502.02132 (v3),
   https://arxiv.org/abs/2502.02132v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2502_02132.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Perm

/-!
# Modified Equations and Mini-Batch Training

Formalization of Section 5.1 (Modified Equations), Section 5.2 (Mini-Batch Training), and
Appendix E (Mini-Batch Training: Details) of Cattaneo and Shigida (`arXiv:2502.02132v3`).

## Main declarations

- `modifiedFieldG1`, `modifiedFieldG2`: first- and second-order modified ODE vector fields
  `G₁(θ) = -F^{(n)}(θ, …, θ)` and `G₂(θ) = -(M^{(n)}(θ) / h + (1 / 2) D G₁(θ) G₁(θ))`.
- `modifiedODE_oneStep_match`: `O(h^3)` one-step matching error between solutions of the
  modified ODE `θ'(s) = G₁(θ(s)) + h G₂(θ(s))` and the memoryless iteration step.
- `heavyBallF`, `heavyBall_modifiedODE_field`, `tendsto_modifiedFieldG1_heavyBallF`,
  `tendsto_modifiedFieldG2_heavyBallF`: recovery of the Kovachki–Stuart / Ghosh et al.
  heavy-ball modified ODE.
- `miniBatchF`, `miniBatch_correctionTerm`: permutation-shuffled mini-batch momentum update
  and exact memory correction formula.
- `coeffC3`, `coeffC4`, `miniBatch_perm_expectation_eq`, `tendsto_coeffC3`, `tendsto_coeffC4`:
  exact permutation-expectation decomposition over `Equiv.Perm (Fin (n + 1))` and asymptotic
  coefficients as `n → ∞` for `0 ≤ β < 1`.
- `miniBatchMeanVec`, `miniBatch_perm_expectation_cov_eq`, `miniBatchMeanLoss`,
  `miniBatchModifiedLoss`, `coordPartial_miniBatchModifiedLoss`: covariance decomposition and
  mini-batch GD with momentum modified loss.

## Source correspondence

- `momentum.tex:747-780`: Section 5.1 (`modifiedFieldG1`, `modifiedFieldG2`,
  `modifiedODE_oneStep_match`, `heavyBall_modifiedODE_field`).
- `momentum.tex:782-804`: Section 5.2 (`miniBatchF`, `miniBatch_correctionTerm`,
  `miniBatchModifiedLoss`, `coordPartial_miniBatchModifiedLoss`).
- `momentum.tex:934-962`: Appendix E (`coeffC3`, `coeffC4`, `miniBatch_perm_expectation_eq`,
  `tendsto_coeffC3`, `tendsto_coeffC4`, `miniBatch_perm_expectation_cov_eq`).
-/

public section

namespace Papers.arxiv_2502_02132

open Filter Set Topology

/-! ### Section 5.1: Modified Equations -/

section ModifiedEquations

variable {d : ℕ}

/-- Linear scaling of `correctionTerm` in step size `h`. -/
theorem correctionTerm_eq_smul
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (n : ℕ) (θ : Fin d → ℝ) :
    correctionTerm F h n θ = h • correctionTerm F 1 n θ := by
  ext r; simp [correctionTerm_apply]

/-- First-order modified ODE vector field `G₁(θ) = -F^{(n)}(θ, …, θ)` (`momentum.tex:768`). -/
def modifiedFieldG1 (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (n : ℕ) (θ : Fin d → ℝ) : Fin d → ℝ :=
  -F n (constHistory n θ)

/-- Definitional unfolding of `modifiedFieldG1`. -/
theorem modifiedFieldG1_def (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (n : ℕ) (θ : Fin d → ℝ) :
    modifiedFieldG1 F n θ = -F n (constHistory n θ) := by
  rw [modifiedFieldG1]

/-- Coordinate evaluation of `modifiedFieldG1`. -/
@[simp, grind =]
theorem modifiedFieldG1_apply (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) :
    modifiedFieldG1 F n θ r = -F n (constHistory n θ) r := by
  rw [modifiedFieldG1]; rfl

/-- Second-order modified ODE vector field
`G₂(θ) = -(M^{(n)}(θ) / h + (1 / 2) D G₁(θ) G₁(θ))` (`momentum.tex:769`). -/
noncomputable def modifiedFieldG2
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (n : ℕ) (θ : Fin d → ℝ) : Fin d → ℝ :=
  -(correctionTerm F 1 n θ +
    (1 / 2 : ℝ) • fderiv ℝ (modifiedFieldG1 F n) θ (modifiedFieldG1 F n θ))

/-- Definitional unfolding of `modifiedFieldG2`. -/
theorem modifiedFieldG2_def (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (n : ℕ) (θ : Fin d → ℝ) :
    modifiedFieldG2 F n θ =
      -(correctionTerm F 1 n θ +
        (1 / 2 : ℝ) • fderiv ℝ (modifiedFieldG1 F n) θ (modifiedFieldG1 F n θ)) := by
  rw [modifiedFieldG2]

/-- Coordinate evaluation of `modifiedFieldG2`. -/
@[simp, grind =]
theorem modifiedFieldG2_apply (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) :
    modifiedFieldG2 F n θ r =
      -(correctionTerm F 1 n θ r +
        (1 / 2 : ℝ) * fderiv ℝ (modifiedFieldG1 F n) θ (modifiedFieldG1 F n θ) r) := by
  rw [modifiedFieldG2_def]; simp

private noncomputable def constHistoryCLM (d n : ℕ) :
    (Fin d → ℝ) →L[ℝ] (Fin (n + 1) → Fin d → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ (Fin d → ℝ)

private theorem constHistoryCLM_apply (d n : ℕ) (θ : Fin d → ℝ) :
    constHistoryCLM d n θ = constHistory n θ := by
  ext k j; simp [constHistoryCLM, constHistory_apply]

/-- `modifiedFieldG1 F n` inherits `C^m` smoothness on `D` from `F n` on `D^{n+1}`. -/
theorem contDiffOn_modifiedFieldG1
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {D : Set (Fin d → ℝ)} {n : ℕ} {m : WithTop ℕ∞}
    (hF : ContDiffOn ℝ m (F n) (historyDomain D n)) :
    ContDiffOn ℝ m (modifiedFieldG1 F n) D := by
  have hmap : Set.MapsTo (constHistoryCLM d n) D (historyDomain D n) := by
    intro θ hθ; rw [constHistoryCLM_apply, constHistory_mem_historyDomain_iff]; exact hθ
  have hcomp : ContDiffOn ℝ m (fun θ ↦ F n (constHistory n θ)) D :=
    (hF.comp (constHistoryCLM d n).contDiff.contDiffOn hmap).congr fun θ _ ↦ by
      simp [constHistoryCLM_apply]
  exact hcomp.neg.congr fun θ _ ↦ by rw [modifiedFieldG1_def]

/-- `modifiedFieldG2 F n` is `C^1` on open `D` when `F k` is `C^2` on `D^{k+1}` for `k ≤ n`. -/
theorem contDiffOn_modifiedFieldG2
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {D : Set (Fin d → ℝ)} {n : ℕ} (hD : IsOpen D)
    (hF : ∀ k ≤ n, ContDiffOn ℝ 2 (F k) (historyDomain D k)) :
    ContDiffOn ℝ 1 (modifiedFieldG2 F n) D := by
  rw [hD.contDiffOn_iff]
  intro θ hθ
  have hG₁ : ContDiffAt ℝ 2 (modifiedFieldG1 F n) θ :=
    (contDiffOn_modifiedFieldG1 (hF n le_rfl)).contDiffAt (hD.mem_nhds hθ)
  have hG₁_sq : ContDiffAt ℝ 1
      (fun x ↦ (1 / 2 : ℝ) • fderiv ℝ (modifiedFieldG1 F n) x (modifiedFieldG1 F n x)) θ :=
    ((hG₁.fderiv_right (m := 1) (by norm_num)).clm_apply
      (hG₁.of_le (by norm_num))).const_smul (1 / 2 : ℝ)
  have hcorr : ContDiffAt ℝ 1 (correctionTerm F 1 n) θ := by
    rw [contDiffAt_pi]
    intro r
    have hFn_fderiv : ContDiffAt ℝ 1 (fderiv ℝ (fun v ↦ F n v r)) (constHistory n θ) :=
      (contDiffAt_component_of_contDiffOn (isOpen_historyDomain hD n) (hF n le_rfl)
        ((constHistory_mem_historyDomain_iff D n θ).mpr hθ) r).fderiv_right
        (m := 1) (by norm_num)
    have hsum : ContDiffAt ℝ 1 (fun x ↦ ∑ k : Fin n, ∑ i : Fin d,
        lagPartial (F n) (constHistory n x) r k.succ i *
          ∑ s ∈ Finset.Ico (n - k.succ.1) n, F s (constHistory s x) i) θ := by
      refine ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun i _ ↦ ?_
      have hlag : ContDiffAt ℝ 1 (fun x ↦ lagPartial (F n) (constHistory n x) r k.succ i) θ := by
        have hcomp : ContDiffAt ℝ 1
            (fun x ↦ fderiv ℝ (fun v ↦ F n v r) (constHistoryCLM d n x)) θ := by
          rw [← constHistoryCLM_apply d n θ] at hFn_fderiv
          exact hFn_fderiv.comp θ (constHistoryCLM d n).contDiff.contDiffAt
        have hev : (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (lagBasis k.succ i))
            (fderiv ℝ (fun v ↦ F n v r) (constHistoryCLM d n x))) =
            fun x ↦ lagPartial (F n) (constHistory n x) r k.succ i := by
          ext x; simp [lagPartial_def, constHistoryCLM_apply]
        rw [← hev]
        exact (ContinuousLinearMap.apply ℝ ℝ (lagBasis k.succ i)).contDiff.contDiffAt.comp θ hcomp
      have hFs : ContDiffAt ℝ 1 (fun x ↦ ∑ s ∈ Finset.Ico (n - k.succ.1) n,
          F s (constHistory s x) i) θ := by
        refine ContDiffAt.sum fun s hs ↦ ?_
        have hFs1 : ContDiffAt ℝ 1 (fun v ↦ F s v i) (constHistory s θ) :=
          (contDiffAt_component_of_contDiffOn (isOpen_historyDomain hD s)
            (hF s (Finset.mem_Ico.mp hs).2.le)
            ((constHistory_mem_historyDomain_iff D s θ).mpr hθ) i).of_le (by norm_num)
        rw [← constHistoryCLM_apply d s θ] at hFs1
        have hcomp := hFs1.comp θ (constHistoryCLM d s).contDiff.contDiffAt
        exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
          simp only [Function.comp_apply, constHistoryCLM_apply])
      exact hlag.mul hFs
    exact (hsum.const_smul (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [correctionTerm_apply])
  exact ((hcorr.add hG₁_sq).neg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    rw [modifiedFieldG2_def])

/-- Along a solution `θ` of `θ'(s) = G₁(θ(s)) + h G₂(θ(s))`, the velocity satisfies
`d/ds [θ'(s)] = D(G₁ + h G₂)(θ(s)) θ'(s)` (`momentum.tex:758`). -/
theorem modifiedODE_hasSecondDerivAt
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {n : ℕ} {D : Set (Fin d → ℝ)} (hD : IsOpen D)
    (hG₁ : ContDiffOn ℝ 2 (modifiedFieldG1 F n) D)
    (hG₂ : ContDiffOn ℝ 1 (modifiedFieldG2 F n) D)
    {h s : ℝ} {θ : ℝ → Fin d → ℝ} (hθs : θ s ∈ D)
    (hderiv : HasDerivAt θ (modifiedFieldG1 F n (θ s) + h • modifiedFieldG2 F n (θ s)) s) :
    HasDerivAt (fun u ↦ modifiedFieldG1 F n (θ u) + h • modifiedFieldG2 F n (θ u))
      (fderiv ℝ (fun x ↦ modifiedFieldG1 F n x + h • modifiedFieldG2 F n x) (θ s)
        (modifiedFieldG1 F n (θ s) + h • modifiedFieldG2 F n (θ s))) s := by
  have hd1 := (hG₁.contDiffAt (hD.mem_nhds hθs)).differentiableAt (by norm_num)
  have hd2 := (hG₂.contDiffAt (hD.mem_nhds hθs)).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ
      (fun x ↦ modifiedFieldG1 F n x + h • modifiedFieldG2 F n x) (θ s) :=
    hd1.add (hd2.const_smul h)
  exact hd.hasFDerivAt.comp_hasDerivAt s hderiv

private theorem norm_sub_le_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E} (hz : z ∈ segment ℝ x y) :
    ‖z - x‖ ≤ ‖y - x‖ := by
  rcases hz with ⟨a, b, ha, hb, hab, hcomb⟩
  have hzx : z - x = b • (y - x) := by
    rw [← hcomb, show a = 1 - b from by linarith, sub_smul, one_smul, smul_sub]
    abel
  rw [hzx, norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private theorem hasDerivAt_sub_sq (t s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u - t) ^ 2) (2 * (s - t)) s := by
  convert ((hasDerivAt_id s).sub_const t).mul ((hasDerivAt_id s).sub_const t) using 1
  · ext u; simp; ring
  · simp; ring

private theorem hasDerivAt_sub_cube (t s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u - t) ^ 3) (3 * (s - t) ^ 2) s := by
  convert ((hasDerivAt_id s).sub_const t).mul (hasDerivAt_sub_sq t s) using 1
  · ext u; simp; ring
  · simp; ring

/-- One-step `O(h^3)` matching bound between a solution `θ` of the modified ODE
`θ'(s) = G₁(θ(s)) + h • G₂(θ(s))` on `[t, t + h]` and the second-order memoryless step
`θ(t) - h • (F^{(n)}(θ(t), …, θ(t)) + M^{(n)}(θ(t)))` (`momentum.tex:755-770`). -/
theorem modifiedODE_oneStep_match
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {n : ℕ} {D : Set (Fin d → ℝ)} (hD : IsOpen D) (hDconv : Convex ℝ D)
    (hG₁ : ContDiffOn ℝ 2 (modifiedFieldG1 F n) D)
    (hG₂ : ContDiffOn ℝ 1 (modifiedFieldG2 F n) D)
    {B₁ L₁ M₁ B₂ L₂ h₀ : ℝ} (hh₀ : 0 ≤ h₀)
    (hB₁ : ∀ x ∈ D, ‖modifiedFieldG1 F n x‖ ≤ B₁)
    (hL₁ : ∀ x ∈ D, ‖fderiv ℝ (modifiedFieldG1 F n) x‖ ≤ L₁)
    (hM₁ : ∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ (modifiedFieldG1 F n)) x‖ ≤ M₁)
    (hB₂ : ∀ x ∈ D, ‖modifiedFieldG2 F n x‖ ≤ B₂)
    (hL₂ : ∀ x ∈ D, ‖fderiv ℝ (modifiedFieldG2 F n) x‖ ≤ L₂) :
    ∃ C ≥ 0, ∀ (h : ℝ), 0 ≤ h → h ≤ h₀ → ∀ (t : ℝ) (θ : ℝ → Fin d → ℝ),
      (∀ s ∈ Set.Icc t (t + h), θ s ∈ D) →
      (∀ s ∈ Set.Icc t (t + h),
        HasDerivAt θ (modifiedFieldG1 F n (θ s) + h • modifiedFieldG2 F n (θ s)) s) →
      ‖θ (t + h) - (θ t - h • (F n (constHistory n (θ t)) +
        correctionTerm F h n (θ t)))‖ ≤ C * h ^ 3 := by
  let G₁ := modifiedFieldG1 F n
  let G₂ := modifiedFieldG2 F n
  let b₁ := max 0 B₁; let l₁ := max 0 L₁; let m₁ := max 0 M₁
  let b₂ := max 0 B₂; let l₂ := max 0 L₂
  let V := b₁ + h₀ * b₂
  let A := m₁ * V ^ 2 + l₁ ^ 2 * V / 2
  let B := l₁ * b₂ + l₂ * V
  refine ⟨A / 3 + B / 2, by positivity, fun h hh hhle t θ hθ_mem hθ_deriv ↦ ?_⟩
  have hθt : θ t ∈ D := hθ_mem t ⟨le_rfl, by linarith⟩
  have hdG₁ : ∀ x ∈ D, DifferentiableAt ℝ G₁ x := fun x hx ↦
    (hG₁.contDiffAt (hD.mem_nhds hx)).differentiableAt (by norm_num)
  have hdG₁' : ∀ x ∈ D, DifferentiableAt ℝ (fderiv ℝ G₁) x := fun x hx ↦
    ((hG₁.contDiffAt (hD.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hdG₂ : ∀ x ∈ D, DifferentiableAt ℝ G₂ x := fun x hx ↦
    (hG₂.contDiffAt (hD.mem_nhds hx)).differentiableAt one_ne_zero
  have hb₁ : ∀ x ∈ D, ‖G₁ x‖ ≤ b₁ := fun x hx ↦ le_trans (hB₁ x hx) (le_max_right _ _)
  have hl₁ : ∀ x ∈ D, ‖fderiv ℝ G₁ x‖ ≤ l₁ := fun x hx ↦ le_trans (hL₁ x hx) (le_max_right _ _)
  have hm₁ : ∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ G₁) x‖ ≤ m₁ := fun x hx ↦
    le_trans (hM₁ x hx) (le_max_right _ _)
  have hb₂ : ∀ x ∈ D, ‖G₂ x‖ ≤ b₂ := fun x hx ↦ le_trans (hB₂ x hx) (le_max_right _ _)
  have hl₂ : ∀ x ∈ D, ‖fderiv ℝ G₂ x‖ ≤ l₂ := fun x hx ↦ le_trans (hL₂ x hx) (le_max_right _ _)
  have hθ_lip : ∀ s ∈ Set.Icc t (t + h), ‖θ s - θ t‖ ≤ V * (s - t) := by
    refine fun s hs ↦ norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu ↦ (hθ_deriv u hu).hasDerivWithinAt) (fun u hu ↦ ?_) s hs
    have huD := hθ_mem u ⟨hu.1, hu.2.le⟩
    calc ‖G₁ (θ u) + h • G₂ (θ u)‖
        ≤ ‖G₁ (θ u)‖ + h * ‖G₂ (θ u)‖ := by
          simpa [norm_smul, Real.norm_of_nonneg hh] using norm_add_le (G₁ (θ u)) (h • G₂ (θ u))
      _ ≤ b₁ + h₀ * b₂ := by gcongr; exacts [hb₁ _ huD, hb₂ _ huD]
  let φ : ℝ → Fin d → ℝ := fun s ↦ θ s - θ t - (s - t) • G₁ (θ t)
  let Bφ : ℝ → ℝ := fun s ↦ (l₁ * V / 2) * (s - t) ^ 2 + h * b₂ * (s - t)
  have hφ_bound : ∀ s ∈ Set.Icc t (t + h), ‖φ s‖ ≤ Bφ s := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun s ↦ (G₁ (θ s) - G₁ (θ t)) + h • G₂ (θ s))
      (B' := fun s ↦ l₁ * V * (s - t) + h * b₂) ?_ ?_ (by simp [φ, Bφ]) ?_ ?_
    · exact fun s hs ↦ (((hθ_deriv s hs).sub_const (θ t)).sub
        (((hasDerivAt_id s).sub_const t).smul_const (G₁ (θ t)))).continuousAt.continuousWithinAt
    · intro s hs
      refine (((hθ_deriv s ⟨hs.1, hs.2.le⟩).sub_const (θ t)).sub
        (((hasDerivAt_id s).sub_const t).smul_const (G₁ (θ t)))).hasDerivWithinAt.congr_deriv ?_
      simp only [one_smul]; abel
    · exact fun s ↦ ((((hasDerivAt_sub_sq t s).const_mul (l₁ * V / 2)).add
        (((hasDerivAt_id s).sub_const t).const_mul (h * b₂))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    · intro s hs
      have hsIcc : s ∈ Set.Icc t (t + h) := ⟨hs.1, hs.2.le⟩
      have hG₁_diff := hDconv.norm_image_sub_le_of_norm_fderiv_le hdG₁ hl₁ hθt (hθ_mem s hsIcc)
      calc ‖(G₁ (θ s) - G₁ (θ t)) + h • G₂ (θ s)‖
          ≤ ‖G₁ (θ s) - G₁ (θ t)‖ + h * ‖G₂ (θ s)‖ := by
            simpa [norm_smul, Real.norm_of_nonneg hh] using
              norm_add_le (G₁ (θ s) - G₁ (θ t)) (h • G₂ (θ s))
        _ ≤ l₁ * (V * (s - t)) + h * b₂ := by
            gcongr
            · exact le_trans hG₁_diff
                (mul_le_mul_of_nonneg_left (hθ_lip s hsIcc) (le_max_left _ _))
            · exact hb₂ _ (hθ_mem s hsIcc)
        _ = l₁ * V * (s - t) + h * b₂ := by ring
  let D₁ : Fin d → ℝ := fderiv ℝ G₁ (θ t) (G₁ (θ t))
  let ψ : ℝ → Fin d → ℝ := fun s ↦
    θ s - θ t - (s - t) • (G₁ (θ t) + h • G₂ (θ t)) - (((s - t) ^ 2) / 2) • D₁
  let Bψ : ℝ → ℝ := fun s ↦ (A / 3) * (s - t) ^ 3 + (h * B / 2) * (s - t) ^ 2
  have hψ_all : ∀ s ∈ Set.Icc t (t + h), ‖ψ s‖ ≤ Bψ s := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun s ↦ (G₁ (θ s) - G₁ (θ t) - fderiv ℝ G₁ (θ t) (θ s - θ t)) +
        fderiv ℝ G₁ (θ t) (φ s) + h • (G₂ (θ s) - G₂ (θ t)))
      (B' := fun s ↦ A * (s - t) ^ 2 + h * B * (s - t)) ?_ ?_ (by simp [ψ, Bψ]) ?_ ?_
    · exact fun s hs ↦ ((((hθ_deriv s hs).sub_const (θ t)).sub
        (((hasDerivAt_id s).sub_const t).smul_const (G₁ (θ t) + h • G₂ (θ t)))).sub
        (((hasDerivAt_sub_sq t s).div_const 2).smul_const D₁)).continuousAt.continuousWithinAt
    · intro s hs
      refine ((((hθ_deriv s ⟨hs.1, hs.2.le⟩).sub_const (θ t)).sub
        (((hasDerivAt_id s).sub_const t).smul_const (G₁ (θ t) + h • G₂ (θ t)))).sub
        (((hasDerivAt_sub_sq t s).div_const 2).smul_const D₁)).hasDerivWithinAt.congr_deriv ?_
      have hφ_map : fderiv ℝ G₁ (θ t) (φ s) = fderiv ℝ G₁ (θ t) (θ s - θ t) - (s - t) • D₁ := by
        simp only [φ, map_sub, map_smul, D₁]
      rw [hφ_map, one_smul, show 2 * (s - t) / 2 = s - t from by ring, smul_sub]; abel
    · exact fun s ↦ ((((hasDerivAt_sub_cube t s).const_mul (A / 3)).add
        ((hasDerivAt_sub_sq t s).const_mul (h * B / 2))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    · intro s hs
      have hsIcc : s ∈ Set.Icc t (t + h) := ⟨hs.1, hs.2.le⟩
      have hθs : θ s ∈ D := hθ_mem s hsIcc
      have hseg : segment ℝ (θ t) (θ s) ⊆ D := hDconv.segment_subset hθt hθs
      have hterm1 : ‖G₁ (θ s) - G₁ (θ t) - fderiv ℝ G₁ (θ t) (θ s - θ t)‖ ≤
          m₁ * V ^ 2 * (s - t) ^ 2 := by
        have hfd : ∀ x ∈ segment ℝ (θ t) (θ s),
            ‖fderiv ℝ G₁ x - fderiv ℝ G₁ (θ t)‖ ≤ m₁ * ‖θ s - θ t‖ := fun x hx ↦
          le_trans (hDconv.norm_image_sub_le_of_norm_fderiv_le hdG₁' hm₁ hθt (hseg hx))
            (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) (le_max_left _ _))
        have hmv := (convex_segment (θ t) (θ s)).norm_image_sub_le_of_norm_fderiv_le'
          (fun x hx ↦ hdG₁ x (hseg hx)) hfd
          (left_mem_segment ℝ (θ t) (θ s)) (right_mem_segment ℝ (θ t) (θ s))
        have hsq : ‖θ s - θ t‖ ^ 2 ≤ (V * (s - t)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hθ_lip s hsIcc) 2
        calc ‖G₁ (θ s) - G₁ (θ t) - fderiv ℝ G₁ (θ t) (θ s - θ t)‖
            ≤ m₁ * ‖θ s - θ t‖ ^ 2 := by simpa [mul_assoc, sq] using hmv
          _ ≤ m₁ * (V * (s - t)) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_max_left _ _)
          _ = m₁ * V ^ 2 * (s - t) ^ 2 := by ring
      have hterm2 : ‖fderiv ℝ G₁ (θ t) (φ s)‖ ≤ l₁ * Bφ s :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul (hl₁ _ hθt) (hφ_bound s hsIcc) (norm_nonneg _) (le_max_left _ _))
      have hterm3 : ‖h • (G₂ (θ s) - G₂ (θ t))‖ ≤ h * l₂ * V * (s - t) := by
        have hG₂_diff := hDconv.norm_image_sub_le_of_norm_fderiv_le hdG₂ hl₂ hθt hθs
        calc ‖h • (G₂ (θ s) - G₂ (θ t))‖
            = h * ‖G₂ (θ s) - G₂ (θ t)‖ := by rw [norm_smul, Real.norm_of_nonneg hh]
          _ ≤ h * (l₂ * (V * (s - t))) := by
              gcongr; exact le_trans hG₂_diff
                (mul_le_mul_of_nonneg_left (hθ_lip s hsIcc) (le_max_left _ _))
          _ = h * l₂ * V * (s - t) := by ring
      calc ‖(G₁ (θ s) - G₁ (θ t) - fderiv ℝ G₁ (θ t) (θ s - θ t)) +
              fderiv ℝ G₁ (θ t) (φ s) + h • (G₂ (θ s) - G₂ (θ t))‖
          ≤ ‖G₁ (θ s) - G₁ (θ t) - fderiv ℝ G₁ (θ t) (θ s - θ t)‖ +
              ‖fderiv ℝ G₁ (θ t) (φ s)‖ + ‖h • (G₂ (θ s) - G₂ (θ t))‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ m₁ * V ^ 2 * (s - t) ^ 2 + l₁ * Bφ s + h * l₂ * V * (s - t) :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = A * (s - t) ^ 2 + h * B * (s - t) := by simp only [Bφ, A, B]; ring
  have hψ_eq : ψ (t + h) =
      θ (t + h) - (θ t - h • (F n (constHistory n (θ t)) + correctionTerm F h n (θ t))) := by
    ext r
    simp only [ψ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [correctionTerm_eq_smul, Pi.smul_apply, smul_eq_mul]
    have hG₁r : G₁ (θ t) r = -F n (constHistory n (θ t)) r := modifiedFieldG1_apply F n (θ t) r
    have hG₂r : G₂ (θ t) r = -(correctionTerm F 1 n (θ t) r + (1 / 2 : ℝ) * D₁ r) := by
      simp [G₂, D₁, modifiedFieldG2_apply, G₁]
    rw [hG₁r, hG₂r]; ring
  rw [← hψ_eq]
  refine le_trans (hψ_all (t + h) (Set.right_mem_Icc.mpr (by linarith))) (le_of_eq ?_)
  simp only [Bψ, add_sub_cancel_left]; ring

/-- Heavy-Ball momentum single-step map `F_HB^{(n)}(u) = ∑_{k=0}^n β^k ∇ L(u_k)`
(`momentum.tex:591`). -/
noncomputable def heavyBallF (L : (Fin d → ℝ) → ℝ) (β : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) : Fin d → ℝ :=
  ∑ k : Fin (n + 1), β ^ k.1 • coordGrad L (u k)

/-- Definitional unfolding of `heavyBallF`. -/
theorem heavyBallF_def (L : (Fin d → ℝ) → ℝ) (β : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    heavyBallF L β n u = ∑ k : Fin (n + 1), β ^ k.1 • coordGrad L (u k) := by
  rw [heavyBallF]

/-- Coordinate evaluation of `heavyBallF`. -/
@[simp, grind =]
theorem heavyBallF_apply (L : (Fin d → ℝ) → ℝ) (β : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) :
    heavyBallF L β n u r = ∑ k : Fin (n + 1), β ^ k.1 * coordPartial L (u k) r := by
  rw [heavyBallF_def]; simp [Finset.sum_apply, coordGrad_apply]

private theorem differentiableAt_coordPartial {M : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hM : ContDiffOn ℝ 2 M D) {θ : Fin d → ℝ} (hθ : θ ∈ D) (i : Fin d) :
    DifferentiableAt ℝ (fun x ↦ coordPartial M x i) θ := by
  have hf1 := (hM.contDiffAt (hD.mem_nhds hθ)).fderiv_right (m := 1) (by norm_num)
  have hfn : (fun x ↦ coordPartial M x i) =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (coordBasis i)) (fderiv ℝ M x) := by
    ext x; rw [coordPartial_def]; rfl
  rw [hfn]
  exact (ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).differentiableAt.comp θ
    (hf1.differentiableAt one_ne_zero)

/-- Derivative of `coordGrad L` applied to `v` in coordinate `r` is
`∑ i, v i * coordHess L θ r i`. -/
theorem fderiv_coordGrad_apply {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    (v : Fin d → ℝ) (r : Fin d) :
    fderiv ℝ (coordGrad L) θ v r = ∑ i : Fin d, v i * coordHess L θ r i := by
  have hL2 := hL.contDiffAt (hD.mem_nhds hθ)
  have hgrad_eq : coordGrad L = fun x i ↦ coordPartial L x i := by
    ext x i; exact coordGrad_apply L x i
  rw [hgrad_eq, fderiv_pi (differentiableAt_coordPartial hD hL hθ),
    ContinuousLinearMap.pi_apply,
    fderiv_apply_eq_sum_coordPartial (fun x ↦ coordPartial L x r) θ v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordPartial_def, fderiv_coordPartial_eq_coordHess hL2 r i]

/-- For `G₁(θ) = -c • coordGrad L θ` on open `D` where `L` is `C^2`,
`D G₁(θ)(G₁(θ)) = (c^2 / 2) • coordGrad (fun x ↦ ‖coordGradL2 L x‖^2) θ`. -/
theorem fderiv_neg_smul_coordGrad_self {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D) (c : ℝ) :
    fderiv ℝ (fun x ↦ -c • coordGrad L x) θ (-c • coordGrad L θ) =
      (c ^ 2 / 2 : ℝ) • coordGrad (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ := by
  have hL2 := hL.contDiffAt (hD.mem_nhds hθ)
  have hdiff_grad : DifferentiableAt ℝ (coordGrad L) θ := by
    have hgeq : coordGrad L = fun x i ↦ coordPartial L x i := by
      ext x i; exact coordGrad_apply L x i
    rw [hgeq, differentiableAt_pi]
    exact differentiableAt_coordPartial hD hL hθ
  have hfd : fderiv ℝ (fun x ↦ -c • coordGrad L x) θ = (-c) • fderiv ℝ (coordGrad L) θ :=
    fderiv_fun_const_smul hdiff_grad (-c)
  ext r
  rw [hfd]
  simp only [smul_apply, Pi.smul_apply, smul_eq_mul, map_smul]
  rw [fderiv_coordGrad_apply hD hL hθ (coordGrad L θ) r,
    coordGrad_apply, coordPartial_norm_sq_coordGrad hD hL hθ r]
  have hsum : ∑ i : Fin d, coordGrad L θ i * coordHess L θ r i =
      ∑ i : Fin d, coordHess L θ i r * coordPartial L θ i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [coordGrad_apply, coordHess_comm hL2 r i, mul_comm]
  rw [hsum]; ring

/-- Recovery of the Kovachki–Stuart / Ghosh et al. heavy-ball modified ODE
(`momentum.tex:777-780`): when `G₁(θ) = -(1 - β)⁻¹ • ∇ L(θ)` and the memory contribution is
`-(β / (2 (1 - β)^3)) • ∇ ‖∇ L(θ)‖₂^2`, adding `(1 / 2) D G₁(θ) G₁(θ)` yields
`G₂(θ) = -((1 + β) / (4 (1 - β)^3)) • ∇ ‖∇ L(θ)‖₂^2`. -/
theorem heavyBall_modifiedODE_field {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β : ℝ} (hβ : β ≠ 1) :
    -((β / (2 * (1 - β) ^ 3)) • coordGrad (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ +
      (1 / 2 : ℝ) • fderiv ℝ (fun x ↦ -((1 - β)⁻¹) • coordGrad L x) θ
        (-((1 - β)⁻¹) • coordGrad L θ)) =
      -((1 + β) / (4 * (1 - β) ^ 3)) • coordGrad (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ := by
  rw [fderiv_neg_smul_coordGrad_self hD hL hθ (1 - β)⁻¹]
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  ext r; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [h1β]; ring

/-- Exact first-order modified field for `heavyBallF`:
`G₁^{(n)}(θ) = -(∑_{k=0}^n β^k) • ∇ L(θ)`. -/
theorem modifiedFieldG1_heavyBallF (L : (Fin d → ℝ) → ℝ) (β : ℝ) (n : ℕ) (θ : Fin d → ℝ) :
    modifiedFieldG1 (heavyBallF L β) n θ =
      -(∑ k ∈ Finset.range (n + 1), β ^ k) • coordGrad L θ := by
  ext r
  rw [modifiedFieldG1_apply, heavyBallF_apply, Pi.smul_apply, smul_eq_mul, coordGrad_apply]
  simp_rw [constHistory_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ β ^ k * coordPartial L θ r), ← Finset.sum_mul]; ring

private theorem tendsto_geom_sum_inv {β : ℝ} (hβ : |β| < 1) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), β ^ k) atTop (𝓝 ((1 - β)⁻¹)) := by
  have h1β : 1 - β ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have heq : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), β ^ k) =
      fun n ↦ (1 - β ^ (n + 1)) / (1 - β) := by
    ext n; rw [← geom_sum_mul_neg]; field_simp [h1β]
  rw [heq]
  have hpow : Tendsto (fun n : ℕ ↦ β ^ (n + 1)) atTop (𝓝 0) := by
    simp_rw [pow_succ']
    have h0 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hβ).const_mul β
    rw [mul_zero] at h0; exact h0
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (1 - β)
  rw [sub_zero, one_div] at hlim; exact hlim

/-- Asymptotic first-order heavy-ball ODE field (`momentum.tex:777`): for `0 ≤ β < 1`,
`modifiedFieldG1 (heavyBallF L β) n θ → -(1 - β)⁻¹ • ∇ L(θ)`. -/
theorem tendsto_modifiedFieldG1_heavyBallF (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Tendsto (fun n ↦ modifiedFieldG1 (heavyBallF L β) n θ) atTop
      (𝓝 (-((1 - β)⁻¹) • coordGrad L θ)) := by
  have hβ : |β| < 1 := abs_lt.mpr ⟨by linarith, hβ₁⟩
  simp_rw [modifiedFieldG1_heavyBallF]
  exact ((tendsto_geom_sum_inv hβ).neg).smul_const (coordGrad L θ)

end ModifiedEquations

/-! ### Section 5.2 & Appendix E: Mini-Batch Training -/

section MiniBatch

variable {d : ℕ}

/-- Mini-batch algorithm with random permutation `π : Equiv.Perm (Fin (n + 1))`
(`momentum.tex:786`): `F^{(s)}(u) = ∑_{k=0}^s β^k g^{(π(s - k))}(u_k)` for `s ≤ n`. -/
def miniBatchF (g : ℕ → (Fin d → ℝ) → Fin d → ℝ) (β : ℝ) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (s : ℕ) (u : Fin (s + 1) → Fin d → ℝ) : Fin d → ℝ :=
  if hs : s ≤ n then
    ∑ k : Fin (s + 1),
      β ^ k.1 • g (π ⟨s - k.1, Nat.lt_succ_of_le (le_trans (Nat.sub_le s k.1) hs)⟩).1 (u k)
  else
    0

/-- Definitional unfolding of `miniBatchF`. -/
theorem miniBatchF_def (g : ℕ → (Fin d → ℝ) → Fin d → ℝ) (β : ℝ) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (s : ℕ) (u : Fin (s + 1) → Fin d → ℝ) :
    miniBatchF g β n π s u =
      if hs : s ≤ n then
        ∑ k : Fin (s + 1), β ^ k.1 •
          g (π ⟨s - k.1, Nat.lt_succ_of_le (le_trans (Nat.sub_le s k.1) hs)⟩).1 (u k)
      else 0 := by
  rw [miniBatchF]

/-- Evaluation of `miniBatchF` at step `s ≤ n`. -/
@[simp, grind =]
theorem miniBatchF_apply_of_le (g : ℕ → (Fin d → ℝ) → Fin d → ℝ) (β : ℝ) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) {s : ℕ} (hs : s ≤ n) (u : Fin (s + 1) → Fin d → ℝ) :
    miniBatchF g β n π s u =
      ∑ k : Fin (s + 1), β ^ k.1 •
        g (π ⟨s - k.1, Nat.lt_succ_of_le (le_trans (Nat.sub_le s k.1) hs)⟩).1 (u k) := by
  rw [miniBatchF_def]
  split_ifs; rfl

/-- Exact memory correction term for `miniBatchF` (`momentum.tex:792`). -/
theorem miniBatch_correctionTerm (g : ℕ → (Fin d → ℝ) → Fin d → ℝ) (β h : ℝ) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (θ : Fin d → ℝ) (r : Fin d)
    (hg : ∀ j : Fin (n + 1), DifferentiableAt ℝ (fun x ↦ g j.1 x r) θ) :
    correctionTerm (miniBatchF g β n π) h n θ r =
      h * β * ∑ k : Fin n, β ^ k.1 * ∑ i : Fin d,
        coordPartial (fun x ↦ g (π ⟨n - 1 - k.1,
            Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))⟩).1 x r) θ i *
          ∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1),
            β ^ b * g (π ⟨n - l - b,
              Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))⟩).1 θ i := by
  rw [correctionTerm_apply]
  have hlag : ∀ (k : Fin n) (i : Fin d),
      lagPartial (miniBatchF g β n π n) (constHistory n θ) r k.succ i =
        β * β ^ k.1 * coordPartial (fun x ↦ g (π ⟨n - 1 - k.1,
            Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))⟩).1 x r) θ i := by
    intro k i
    let idx : Fin (n + 1) → Fin (n + 1) := fun m ↦
      π ⟨n - m.1, Nat.lt_succ_of_le (Nat.sub_le n m.1)⟩
    have hfn : (fun v : Fin (n + 1) → Fin d → ℝ ↦ miniBatchF g β n π n v r) =
        fun v ↦ ∑ m : Fin (n + 1), β ^ m.1 * g (idx m).1 (v m) r := by
      ext v; rw [miniBatchF_apply_of_le g β n π le_rfl v]; simp [Finset.sum_apply, idx]
    have hterm : ∀ m : Fin (n + 1), HasFDerivAt
        (fun v : Fin (n + 1) → Fin d → ℝ ↦ β ^ m.1 * g (idx m).1 (v m) r)
        (β ^ m.1 • ((fderiv ℝ (fun x ↦ g (idx m).1 x r) θ).comp
          (ContinuousLinearMap.proj (R := ℝ) m)))
        (constHistory n θ) := by
      intro m
      have hproj := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ Fin d → ℝ) m).hasFDerivAt (x := constHistory n θ)
      have hg_m : HasFDerivAt (fun x ↦ g (idx m).1 x r) (fderiv ℝ (fun x ↦ g (idx m).1 x r) θ)
          (ContinuousLinearMap.proj (R := ℝ) m (constHistory n θ)) := by
        simpa [constHistory_apply] using (hg (idx m)).hasFDerivAt
      exact (hg_m.comp (constHistory n θ) hproj).const_mul (β ^ m.1)
    rw [lagPartial_def, hfn, (HasFDerivAt.fun_sum fun m _ ↦ hterm m).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k.succ]
    · have hidx_eq : idx k.succ = π ⟨n - 1 - k.1,
          Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))⟩ :=
        congrArg π (Fin.ext (by simp [Fin.val_succ]; omega))
      have hbasis_eq : lagBasis k.succ i k.succ = coordBasis i := by
        ext j; rw [lagBasis_apply, coordBasis_apply]; simp
      rw [hidx_eq, hbasis_eq, ← coordPartial_def, Fin.val_succ, pow_succ']
    · intro m _ hm
      have hzero : lagBasis k.succ i m = 0 := by ext j; rw [lagBasis_apply]; simp [hm]
      simp [hzero]
    · intro hk; exact False.elim (hk (Finset.mem_univ k.succ))
  have hinner : ∀ (k : Fin n) (i : Fin d),
      (∑ s ∈ Finset.Ico (n - k.succ.1) n, miniBatchF g β n π s (constHistory s θ) i) =
        ∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1),
          β ^ b * g (π ⟨n - l - b,
            Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))⟩).1 θ i := by
    intro k i
    refine Finset.sum_bij (fun s _ ↦ n - s) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_Icc]
      have := k.2; simp only [Fin.val_succ] at hs; omega
    · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ico] at hs₁ hs₂; omega
    · intro l hl; rw [Finset.mem_Icc] at hl; have := k.2
      refine ⟨n - l, ?_, by omega⟩; rw [Finset.mem_Ico]; simp only [Fin.val_succ]; omega
    · intro s hs
      rw [Finset.mem_Ico] at hs
      have hsn : s ≤ n := hs.2.le
      rw [miniBatchF_apply_of_le g β n π hsn (constHistory s θ)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, constHistory_apply]
      rw [Fin.sum_univ_eq_sum_range (fun b ↦ β ^ b * g (π ⟨s - b,
        Nat.lt_succ_of_le (le_trans (Nat.sub_le s b) hsn)⟩).1 θ i)]
      refine Finset.sum_congr (congrArg Finset.range (by omega)) fun b hb ↦ ?_
      exact congrArg (fun x : Fin (n + 1) ↦ β ^ b * g (π x).1 θ i)
        (Fin.ext (by dsimp only; omega))
  simp_rw [hlag, hinner]
  rw [mul_assoc]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact same-index coefficient `C_3(β)` (`momentum.tex:947`). -/
def coeffC3 (n : ℕ) (β : ℝ) : ℝ :=
  β * ∑ b ∈ Finset.range n, β ^ b * ∑ l ∈ Finset.Icc 1 (b + 1), β ^ (b + 1 - l)

/-- Definitional unfolding of `coeffC3`. -/
theorem coeffC3_def (n : ℕ) (β : ℝ) :
    coeffC3 n β =
      β * ∑ b ∈ Finset.range n, β ^ b * ∑ l ∈ Finset.Icc 1 (b + 1), β ^ (b + 1 - l) := by
  rw [coeffC3]

/-- Exact distinct-index coefficient `C_4(β)` (`momentum.tex:948`). -/
def coeffC4 (n : ℕ) (β : ℝ) : ℝ :=
  β * (∑ k ∈ Finset.range n, β ^ k *
    ∑ l ∈ Finset.Icc 1 (k + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) - coeffC3 n β

/-- Definitional unfolding of `coeffC4`. -/
theorem coeffC4_def (n : ℕ) (β : ℝ) :
    coeffC4 n β =
      β * (∑ k ∈ Finset.range n, β ^ k *
        ∑ l ∈ Finset.Icc 1 (k + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) - coeffC3 n β := by
  rw [coeffC4]

private theorem sum_Icc_sub_eq_sum_range (b : ℕ) (β : ℝ) :
    (∑ l ∈ Finset.Icc 1 (b + 1), β ^ (b + 1 - l)) = ∑ j ∈ Finset.range (b + 1), β ^ j := by
  refine Finset.sum_bij (fun l _ ↦ b + 1 - l) ?_ ?_ ?_ ?_
  · intro l hl; rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
  · intro l₁ hl₁ l₂ hl₂ heq; rw [Finset.mem_Icc] at hl₁ hl₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    refine ⟨b + 1 - j, by rw [Finset.mem_Icc]; omega, by omega⟩
  · intro l _; rfl

/-- Exact polynomial identity for `coeffC3 n β`. -/
theorem coeffC3_mul_eq (n : ℕ) (β : ℝ) :
    (1 - β) ^ 2 * (1 + β) * coeffC3 n β =
      β - β * (1 + β) * β ^ n + β ^ 2 * (β ^ 2) ^ n := by
  rw [coeffC3_def]
  have h1 : (1 - β) * ∑ b ∈ Finset.range n, β ^ b * ∑ l ∈ Finset.Icc 1 (b + 1), β ^ (b + 1 - l) =
      (∑ b ∈ Finset.range n, β ^ b) - β * ∑ b ∈ Finset.range n, (β ^ 2) ^ b := by
    rw [Finset.mul_sum]
    simp_rw [mul_left_comm (1 - β) (β ^ _), sum_Icc_sub_eq_sum_range]
    have hgeom : ∀ b : ℕ, (1 - β) * ∑ j ∈ Finset.range (b + 1), β ^ j = 1 - β ^ (b + 1) :=
      fun b ↦ by rw [mul_comm, geom_sum_mul_neg]
    simp_rw [hgeom, mul_sub, mul_one, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pow_succ', ← pow_mul, two_mul, pow_add]; ring
  calc (1 - β) ^ 2 * (1 + β) *
        (β * ∑ b ∈ Finset.range n, β ^ b * ∑ l ∈ Finset.Icc 1 (b + 1), β ^ (b + 1 - l))
      = β * (1 + β) * ((1 - β) * ((1 - β) * ∑ b ∈ Finset.range n, β ^ b *
          ∑ l ∈ Finset.Icc 1 (b + 1), β ^ (b + 1 - l))) := by ring
    _ = β * (1 + β) * ((∑ b ∈ Finset.range n, β ^ b) * (1 - β)) -
          β ^ 2 * ((∑ b ∈ Finset.range n, (β ^ 2) ^ b) * (1 - β ^ 2)) := by
        rw [h1]; ring
    _ = β * (1 + β) * (1 - β ^ n) - β ^ 2 * (1 - (β ^ 2) ^ n) := by
        rw [geom_sum_mul_neg, geom_sum_mul_neg]
    _ = β - β * (1 + β) * β ^ n + β ^ 2 * (β ^ 2) ^ n := by ring

/-- Exact polynomial identity for `coeffC3 n β + coeffC4 n β`. -/
theorem coeffC3_add_coeffC4_mul_eq (n : ℕ) (β : ℝ) :
    (1 - β) ^ 3 * (coeffC3 n β + coeffC4 n β) =
      β * (1 - ((2 * n + 1 : ℝ) * (1 - β) * β ^ n + β ^ (2 * n + 1))) := by
  have hsum_eq : coeffC3 n β + coeffC4 n β =
      β * ∑ k ∈ Finset.range n, β ^ k *
        ∑ l ∈ Finset.Icc 1 (k + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b := by
    rw [coeffC4_def]; ring
  rw [hsum_eq]
  have hstep1 : (1 - β) * ∑ k ∈ Finset.range n, β ^ k *
      ∑ l ∈ Finset.Icc 1 (k + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b =
      (∑ k ∈ Finset.range n, (k + 1 : ℝ) * β ^ k) -
        β ^ n * ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), β ^ j := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range n,
        (1 - β) * (β ^ k * ∑ l ∈ Finset.Icc 1 (k + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) =
          (k + 1 : ℝ) * β ^ k - β ^ n * ∑ j ∈ Finset.range (k + 1), β ^ j := by
      intro k hk; rw [Finset.mem_range] at hk
      have hsub : (1 - β) * ∑ l ∈ Finset.Icc 1 (k + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b =
          (k + 1 : ℝ) - ∑ l ∈ Finset.Icc 1 (k + 1), β ^ (n - l + 1) := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm, geom_sum_mul_neg],
          Finset.sum_sub_distrib]; simp [Nat.card_Icc]
      have hpow : β ^ k * ∑ l ∈ Finset.Icc 1 (k + 1), β ^ (n - l + 1) =
          β ^ n * ∑ j ∈ Finset.range (k + 1), β ^ j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_bij (fun l _ ↦ k + 1 - l)
          (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega)
          (fun l₁ hl₁ l₂ hl₂ _ ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
          (fun j hj ↦ by rw [Finset.mem_range] at hj; exact ⟨k + 1 - j, by simp; omega, by omega⟩)
          (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [← pow_add, ← pow_add]; congr 1; omega)
      rw [mul_left_comm (1 - β) (β ^ k), hsub, mul_sub, hpow]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpart1 : (1 - β) ^ 2 * ∑ k ∈ Finset.range n, (k + 1 : ℝ) * β ^ k =
      (1 - β ^ n) - n * (1 - β) * β ^ n := by
    have htele : (1 - β) * ∑ k ∈ Finset.range n, (k + 1 : ℝ) * β ^ k =
        (∑ k ∈ Finset.range n, β ^ k) - n * β ^ n := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun (k : ℕ) _ ↦ show
        (1 - β) * ((k + 1 : ℝ) * β ^ k) =
          β ^ k + ((k : ℝ) * β ^ k - ((k + 1 : ℕ) : ℝ) * β ^ (k + 1)) by
        push_cast; rw [pow_succ']; ring),
        Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ (k : ℝ) * β ^ k) n]
      simp; ring
    rw [show (1 - β) ^ 2 * ∑ k ∈ Finset.range n, (k + 1 : ℝ) * β ^ k =
      (1 - β) * ((1 - β) * ∑ k ∈ Finset.range n, (k + 1 : ℝ) * β ^ k) by ring, htele, mul_sub,
      mul_comm (1 - β), geom_sum_mul_neg]; ring
  have hpart2 : (1 - β) ^ 2 * ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), β ^ j =
      n * (1 - β) - β * (1 - β ^ n) := by
    have h1 : (1 - β) * ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), β ^ j =
        n - β * ∑ k ∈ Finset.range n, β ^ k := by
      rw [Finset.mul_sum]
      simp_rw [fun k : ℕ ↦ show (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j = 1 - β * β ^ k by
        rw [mul_comm, geom_sum_mul_neg, pow_succ']]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum]
    rw [show (1 - β) ^ 2 * ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), β ^ j =
      (1 - β) * ((1 - β) * ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), β ^ j) by ring,
      h1, mul_sub, mul_left_comm (1 - β) β,
      mul_comm (1 - β) (∑ k ∈ Finset.range n, β ^ k), geom_sum_mul_neg]; ring
  rw [show (1 - β) ^ 3 * (β * ∑ k ∈ Finset.range n, β ^ k *
      ∑ l ∈ Finset.Icc 1 (k + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) =
    β * ((1 - β) ^ 2 * ((1 - β) * ∑ k ∈ Finset.range n, β ^ k *
      ∑ l ∈ Finset.Icc 1 (k + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b)) by ring,
    hstep1, mul_sub, ← mul_assoc ((1 - β) ^ 2), mul_comm ((1 - β) ^ 2) (β ^ n),
    mul_assoc (β ^ n), hpart1, hpart2,
    show 2 * n + 1 = n + n + 1 from by omega, pow_succ', pow_add]; ring

/-- Asymptotic limit of `coeffC3 n β` for `|β| < 1` (`momentum.tex:947`). -/
theorem tendsto_coeffC3_of_abs_lt_one {β : ℝ} (hβ : |β| < 1) :
    Tendsto (fun n ↦ coeffC3 n β) atTop (𝓝 (β / ((1 - β) ^ 2 * (1 + β)))) := by
  have h1 : 1 - β ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have h2 : 1 + β ≠ 0 := by linarith [(abs_lt.mp hβ).1]
  have hden : (1 - β) ^ 2 * (1 + β) ≠ 0 := mul_ne_zero (pow_ne_zero 2 h1) h2
  have hβ2 : |β ^ 2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg β]
  have hlim1 : Tendsto (fun n : ℕ ↦ β ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hβ
  have hlim2 : Tendsto (fun n : ℕ ↦ (β ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hβ2
  have hnum : Tendsto (fun n : ℕ ↦ β - β * (1 + β) * β ^ n + β ^ 2 * (β ^ 2) ^ n)
      atTop (𝓝 β) := by
    have h0 := ((tendsto_const_nhds (x := β)).sub (hlim1.const_mul (β * (1 + β)))).add
      (hlim2.const_mul (β ^ 2))
    simpa using h0
  have heq : (fun n : ℕ ↦ coeffC3 n β) =
      fun n ↦ (β - β * (1 + β) * β ^ n + β ^ 2 * (β ^ 2) ^ n) / ((1 - β) ^ 2 * (1 + β)) := by
    ext n; rw [← coeffC3_mul_eq n β]; field_simp [hden]
  rw [heq]; exact hnum.div_const ((1 - β) ^ 2 * (1 + β))

/-- Asymptotic limit of `coeffC3 n β` for `0 ≤ β < 1` (`momentum.tex:947`). -/
theorem tendsto_coeffC3 {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Tendsto (fun n ↦ coeffC3 n β) atTop (𝓝 (β / ((1 - β) ^ 2 * (1 + β)))) :=
  tendsto_coeffC3_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hβ₁⟩)

/-- Asymptotic limit of `coeffC3 n β + coeffC4 n β` for `|β| < 1`. -/
theorem tendsto_coeffC3_add_coeffC4_of_abs_lt_one {β : ℝ} (hβ : |β| < 1) :
    Tendsto (fun n ↦ coeffC3 n β + coeffC4 n β) atTop (𝓝 (β / (1 - β) ^ 3)) := by
  have h1 : 1 - β ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have hden : (1 - β) ^ 3 ≠ 0 := pow_ne_zero 3 h1
  have hlim_pow : Tendsto (fun n : ℕ ↦ β ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hβ
  have hlim_npow : Tendsto (fun n : ℕ ↦ (n : ℝ) * β ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_abs_lt_one hβ
  have hlim_odd : Tendsto (fun n : ℕ ↦ β ^ (2 * n + 1)) atTop (𝓝 0) := by
    have h2 : |β ^ 2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg β]
    have ht := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h2).const_mul β
    have heq_odd : (fun n : ℕ ↦ β ^ (2 * n + 1)) = fun n : ℕ ↦ β * (β ^ 2) ^ n := by
      ext n; rw [pow_succ', ← pow_mul, mul_comm 2 n]
    rw [heq_odd]; simpa using ht
  have hlin : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * (1 - β) * β ^ n) atTop (𝓝 0) := by
    have hsub : (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * (1 - β) * β ^ n) =
        fun n : ℕ ↦ 2 * (1 - β) * ((n : ℝ) * β ^ n) + (1 - β) * β ^ n := by
      ext n; ring
    rw [hsub]
    simpa using (hlim_npow.const_mul (2 * (1 - β))).add (hlim_pow.const_mul (1 - β))
  have hnum : Tendsto (fun n : ℕ ↦
      β * (1 - ((2 * (n : ℝ) + 1) * (1 - β) * β ^ n + β ^ (2 * n + 1)))) atTop (𝓝 β) := by
    have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlin.add hlim_odd)).const_mul β
    simpa using ht
  have heq : (fun n : ℕ ↦ coeffC3 n β + coeffC4 n β) = fun n : ℕ ↦
      (β * (1 - ((2 * (n : ℝ) + 1) * (1 - β) * β ^ n + β ^ (2 * n + 1)))) / (1 - β) ^ 3 := by
    ext n; rw [← coeffC3_add_coeffC4_mul_eq n β]; field_simp [hden]
  rw [heq]; exact hnum.div_const ((1 - β) ^ 3)

/-- Asymptotic limit of `coeffC4 n β` for `|β| < 1` (`momentum.tex:948`). -/
theorem tendsto_coeffC4_of_abs_lt_one {β : ℝ} (hβ : |β| < 1) :
    Tendsto (fun n ↦ coeffC4 n β) atTop (𝓝 (2 * β ^ 2 / ((1 - β) ^ 3 * (1 + β)))) := by
  have h1 : 1 - β ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have h2 : 1 + β ≠ 0 := by linarith [(abs_lt.mp hβ).1]
  have heq : (fun n ↦ coeffC4 n β) = fun n ↦ (coeffC3 n β + coeffC4 n β) - coeffC3 n β := by
    ext n; ring
  rw [heq]
  have hsub :=
    (tendsto_coeffC3_add_coeffC4_of_abs_lt_one hβ).sub (tendsto_coeffC3_of_abs_lt_one hβ)
  have hlim : β / (1 - β) ^ 3 - β / ((1 - β) ^ 2 * (1 + β)) =
      2 * β ^ 2 / ((1 - β) ^ 3 * (1 + β)) := by
    field_simp [h1, h2]; ring
  exact hlim ▸ hsub

/-- Asymptotic limit of `coeffC4 n β` for `0 ≤ β < 1` (`momentum.tex:948`). -/
theorem tendsto_coeffC4 {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Tendsto (fun n ↦ coeffC4 n β) atTop (𝓝 (2 * β ^ 2 / ((1 - β) ^ 3 * (1 + β)))) :=
  tendsto_coeffC4_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hβ₁⟩)

/-- Asymptotic limit of `coeffC3 n β + coeffC4 n β` for `0 ≤ β < 1`. -/
theorem tendsto_coeffC3_add_coeffC4 {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Tendsto (fun n ↦ coeffC3 n β + coeffC4 n β) atTop (𝓝 (β / (1 - β) ^ 3)) :=
  tendsto_coeffC3_add_coeffC4_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hβ₁⟩)

/-- Asymptotic limit of `coeffC3 n β - n⁻¹ * coeffC4 n β` for `0 ≤ β < 1`. -/
theorem tendsto_coeffC3_sub_inv_mul_coeffC4 {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Tendsto (fun n : ℕ ↦ coeffC3 n β - (n : ℝ)⁻¹ * coeffC4 n β) atTop
      (𝓝 (β / ((1 - β) ^ 2 * (1 + β)))) := by
  have hβ : |β| < 1 := abs_lt.mpr ⟨by linarith, hβ₁⟩
  have hprod : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * coeffC4 n β) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul (tendsto_coeffC4_of_abs_lt_one hβ)
  simpa using (tendsto_coeffC3_of_abs_lt_one hβ).sub hprod

private theorem correctionTerm_congr
    {F₁ F₂ : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {n : ℕ} (h : ℝ) (θ : Fin d → ℝ)
    (hFn : F₁ n = F₂ n) (hFs : ∀ s < n, F₁ s = F₂ s) :
    correctionTerm F₁ h n θ = correctionTerm F₂ h n θ := by
  ext r; simp only [correctionTerm_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : lagPartial (F₁ n) (constHistory n θ) r k.succ i =
      lagPartial (F₂ n) (constHistory n θ) r k.succ i := by
    simp only [lagPartial_def, hFn]
  have h2 : ∑ s ∈ Finset.Ico (n - k.succ.1) n, F₁ s (constHistory s θ) i =
      ∑ s ∈ Finset.Ico (n - k.succ.1) n, F₂ s (constHistory s θ) i :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hFs s (Finset.mem_Ico.mp hs).2]
  rw [h1, h2]

/-- Exact second-order modified field for `heavyBallF` on open `D` when `L` is `C^2`. -/
theorem modifiedFieldG2_heavyBallF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    (β : ℝ) (n : ℕ) :
    modifiedFieldG2 (heavyBallF L β) n θ =
      -((coeffC3 n β + coeffC4 n β) / 2 + (∑ k ∈ Finset.range (n + 1), β ^ k) ^ 2 / 4) •
        coordGrad (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ := by
  let g : ℕ → (Fin d → ℝ) → Fin d → ℝ := fun _ ↦ coordGrad L
  let π₀ := Equiv.refl (Fin (n + 1))
  have hEq : ∀ s ≤ n, heavyBallF L β s = miniBatchF g β n π₀ s := fun s hs ↦ by
    funext u; rw [heavyBallF_def, miniBatchF_apply_of_le g β n π₀ hs u]
  have hcorr : correctionTerm (heavyBallF L β) 1 n θ =
      ((coeffC3 n β + coeffC4 n β) / 2) • coordGrad (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ := by
    ext r
    rw [correctionTerm_congr 1 θ (hEq n le_rfl) fun s hs ↦ hEq s hs.le]
    have hg : ∀ j : Fin (n + 1), DifferentiableAt ℝ (fun x ↦ g j.1 x r) θ := fun _ ↦ by
      simpa [g, coordGrad_apply] using differentiableAt_coordPartial hD hL hθ r
    rw [miniBatch_correctionTerm g β 1 n π₀ θ r hg]
    dsimp only [g]
    have hdot : ∑ i : Fin d, coordPartial (fun x ↦ coordGrad L x r) θ i * coordGrad L θ i =
        (1 / 2 : ℝ) * coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r := by
      have hL2 := hL.contDiffAt (hD.mem_nhds hθ)
      rw [coordPartial_norm_sq_coordGrad hD hL hθ r]
      have h1 : ∀ i : Fin d, coordPartial (fun x ↦ coordGrad L x r) θ i * coordGrad L θ i =
          coordHess L θ i r * coordPartial L θ i := fun i ↦ by
        have heq : (fun x ↦ coordGrad L x r) = fun x ↦ coordPartial L x r := by
          ext x; exact coordGrad_apply L x r
        rw [heq, coordPartial_def, fderiv_coordPartial_eq_coordHess hL2 r i,
          coordHess_comm hL2 r i, coordGrad_apply]
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i]; ring
    have hsum_i : ∀ k : Fin n,
        (∑ i : Fin d, coordPartial (fun x ↦ coordGrad L x r) θ i *
          ∑ l ∈ Finset.Icc 1 (k.1 + 1),
            ∑ b ∈ Finset.range (n - l + 1), β ^ b * coordGrad L θ i) =
        (∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) *
          ((1 / 2 : ℝ) * coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r) := fun k ↦ by
      simp_rw [← Finset.sum_mul,
        show ∀ (i : Fin d) (S : ℝ), coordPartial (fun x ↦ coordGrad L x r) θ i *
          (S * coordGrad L θ i) = S * (coordPartial (fun x ↦ coordGrad L x r) θ i *
          coordGrad L θ i) from fun _ _ ↦ by ring, ← Finset.mul_sum, hdot]
    have hmul : ∀ k : Fin n,
        β ^ k.1 * ((∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) *
          ((1 / 2 : ℝ) * coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r)) =
        (β ^ k.1 * ∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) *
          ((1 / 2 : ℝ) * coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r) := fun _ ↦ by ring
    simp_rw [hsum_i, hmul, ← Finset.sum_mul]
    have hC : β * ∑ k : Fin n, β ^ k.1 *
        ∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b =
        coeffC3 n β + coeffC4 n β := by
      rw [coeffC4_def, Fin.sum_univ_eq_sum_range (fun k ↦ β ^ k *
        ∑ l ∈ Finset.Icc 1 (k + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b)]; ring
    rw [one_mul, ← mul_assoc, hC, Pi.smul_apply, smul_eq_mul, coordGrad_apply]; ring
  have hG₁_fun : modifiedFieldG1 (heavyBallF L β) n =
      fun x ↦ -(∑ k ∈ Finset.range (n + 1), β ^ k) • coordGrad L x :=
    funext fun x ↦ modifiedFieldG1_heavyBallF L β n x
  rw [modifiedFieldG2_def, hcorr, hG₁_fun,
    fderiv_neg_smul_coordGrad_self hD hL hθ (∑ k ∈ Finset.range (n + 1), β ^ k)]
  ext r; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Asymptotic second-order heavy-ball ODE field (`momentum.tex:779`): for `0 ≤ β < 1`,
`modifiedFieldG2 (heavyBallF L β) n θ → -((1 + β) / (4 * (1 - β)^3)) • ∇ ‖∇ L(θ)‖₂^2`. -/
theorem tendsto_modifiedFieldG2_heavyBallF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Tendsto (fun n ↦ modifiedFieldG2 (heavyBallF L β) n θ) atTop
      (𝓝 (-((1 + β) / (4 * (1 - β) ^ 3)) •
        coordGrad (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ)) := by
  have hβ : |β| < 1 := abs_lt.mpr ⟨by linarith, hβ₁⟩
  have h1β : 1 - β ≠ 0 := by linarith
  simp_rw [modifiedFieldG2_heavyBallF hD hL hθ β]
  have hlim_C : Tendsto (fun n ↦ (coeffC3 n β + coeffC4 n β) / 2) atTop
      (𝓝 ((β / (1 - β) ^ 3) / 2)) :=
    (tendsto_coeffC3_add_coeffC4 hβ₀ hβ₁).div_const 2
  have hlim_S : Tendsto (fun n ↦ (∑ k ∈ Finset.range (n + 1), β ^ k) ^ 2 / 4) atTop
      (𝓝 (((1 - β)⁻¹) ^ 2 / 4)) :=
    ((tendsto_geom_sum_inv hβ).pow 2).div_const 4
  have hsum : (β / (1 - β) ^ 3) / 2 + ((1 - β)⁻¹) ^ 2 / 4 = (1 + β) / (4 * (1 - β) ^ 3) := by
    field_simp [h1β]; ring
  exact ((hsum ▸ hlim_C.add hlim_S).neg).smul_const _

private theorem perm_sum_diag (n : ℕ) (p : Fin (n + 1)) (A : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∑ π : Equiv.Perm (Fin (n + 1)), A (π p) (π p)) =
      (Nat.factorial n : ℝ) * ∑ i : Fin (n + 1), A i i := by
  let S : Fin (n + 1) → Finset (Equiv.Perm (Fin (n + 1))) := fun i ↦
    Finset.univ.filter fun π ↦ π p = i
  have hcard_eq : ∀ i i' : Fin (n + 1), (S i).card = (S i').card := by
    intro i i'
    let σ := Equiv.swap i i'
    have hσ : σ i = i' := Equiv.swap_apply_left i i'
    refine Finset.card_bij (fun π _ ↦ σ * π) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro π hπ; rw [Finset.mem_filter] at hπ ⊢
      exact ⟨Finset.mem_univ _, by rw [Equiv.Perm.mul_apply, hπ.2, hσ]⟩
    · intro π' hπ'; rw [Finset.mem_filter] at hπ'
      refine ⟨σ⁻¹ * π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [Equiv.Perm.mul_apply, hπ'.2]; exact (Equiv.symm_apply_eq σ).mpr hσ.symm
  have hcard_sum : ∑ i : Fin (n + 1), (S i).card = Nat.factorial (n + 1) := by
    simpa [S, Fintype.card_perm] using (Finset.card_eq_sum_card_fiberwise
      (f := fun π : Equiv.Perm (Fin (n + 1)) ↦ π p) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have hcard_val : ∀ i : Fin (n + 1), (S i).card = Nat.factorial n := fun i ↦ by
    have htot : (n + 1) * (S i).card = (n + 1) * Nat.factorial n := by
      rw [← Nat.factorial_succ, ← hcard_sum]; simp_rw [hcard_eq _ i]; simp
    exact Nat.mul_left_cancel (Nat.succ_pos n) htot
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))
    (fun π ↦ π p) (fun π ↦ A (π p) (π p)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfib : (∑ π ∈ S i, A (π p) (π p)) = ∑ _ ∈ S i, A i i :=
    Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
  change (∑ π ∈ S i, A (π p) (π p)) = _
  rw [hfib, Finset.sum_const, nsmul_eq_mul, hcard_val i]

private theorem perm_sum_offDiag {n : ℕ} (hn : 1 ≤ n) {p q : Fin (n + 1)} (hpq : p ≠ q)
    (A : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∑ π : Equiv.Perm (Fin (n + 1)), A (π p) (π q)) =
      (Nat.factorial (n - 1) : ℝ) * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i ≠ j then A i j else 0 := by
  let S : Fin (n + 1) × Fin (n + 1) → Finset (Equiv.Perm (Fin (n + 1))) := fun x ↦
    Finset.univ.filter fun π ↦ (π p, π q) = x
  have hcard_eq : ∀ {a b : Fin (n + 1) × Fin (n + 1)},
      a.1 ≠ a.2 → b.1 ≠ b.2 → (S a).card = (S b).card := by
    intro ⟨i, j⟩ ⟨i', j'⟩ hij hij'
    let σ₁ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i i'
    let σ₂ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (σ₁ j) j'
    let σ := σ₂ * σ₁
    have hσ₁_i : σ₁ i = i' := Equiv.swap_apply_left i i'
    have hσ₁_j_ne : σ₁ j ≠ i' := by rw [← hσ₁_i]; exact σ₁.injective.ne hij.symm
    have hσ_i : σ i = i' := by
      rw [Equiv.Perm.mul_apply, hσ₁_i]; exact Equiv.swap_apply_of_ne_of_ne hσ₁_j_ne.symm hij'
    have hσ_j : σ j = j' := by
      rw [Equiv.Perm.mul_apply]; exact Equiv.swap_apply_left (σ₁ j) j'
    refine Finset.card_bij (fun π _ ↦ σ * π) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro π hπ; rw [Finset.mem_filter, Prod.mk.injEq] at hπ ⊢
      exact ⟨Finset.mem_univ _, by rw [Equiv.Perm.mul_apply, hπ.2.1, hσ_i],
        by rw [Equiv.Perm.mul_apply, hπ.2.2, hσ_j]⟩
    · intro π' hπ'; rw [Finset.mem_filter, Prod.mk.injEq] at hπ'
      refine ⟨σ⁻¹ * π', ?_, by simp⟩
      rw [Finset.mem_filter, Prod.mk.injEq]
      exact ⟨Finset.mem_univ _,
        by rw [Equiv.Perm.mul_apply, hπ'.2.1]; exact (Equiv.symm_apply_eq σ).mpr hσ_i.symm,
        by rw [Equiv.Perm.mul_apply, hπ'.2.2]; exact (Equiv.symm_apply_eq σ).mpr hσ_j.symm⟩
  have hcard_zero : ∀ i : Fin (n + 1), (S (i, i)).card = 0 := fun i ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun π _ h ↦ hpq (π.injective ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm))
  have hcard_sum : ∑ x : Fin (n + 1) × Fin (n + 1), (S x).card = Nat.factorial (n + 1) := by
    simpa [S, Fintype.card_perm] using (Finset.card_eq_sum_card_fiberwise
      (f := fun π : Equiv.Perm (Fin (n + 1)) ↦ (π p, π q)) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hcard_val : ∀ {i j : Fin (n + 1)}, i ≠ j → (S (i, j)).card = Nat.factorial (n - 1) := by
    intro i j hij
    have hsum_c : ∑ x : Fin (n + 1) × Fin (n + 1), (S x).card =
        ((n + 1) * n) * (S (i, j)).card := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ a : Fin (n + 1),
          (∑ b : Fin (n + 1), (S (a, b)).card) = n * (S (i, j)).card := by
        intro a
        have hadd : (∑ b : Fin (n + 1), (S (a, b)).card) + (S (i, j)).card =
            (n + 1) * (S (i, j)).card := by
          have h1 : ∀ b : Fin (n + 1),
              (S (a, b)).card + (if b = a then (S (i, j)).card else 0) = (S (i, j)).card := by
            intro b; split_ifs with hab
            · subst hab; simp [hcard_zero b]
            · rw [hcard_eq (a := (a, b)) (b := (i, j)) (Ne.symm hab) hij, add_zero]
          have hsum := Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) ↦ h1 b
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
          simpa using hsum
        nlinarith
      simp_rw [hrow, Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
    have hfact : Nat.factorial (n + 1) = ((n + 1) * n) * Nat.factorial (n - 1) := by
      rw [Nat.factorial_succ, ← Nat.mul_factorial_pred (by omega : n ≠ 0), mul_assoc]
    exact Nat.mul_left_cancel (Nat.mul_pos (Nat.succ_pos n) hn)
      (hsum_c.symm.trans (hcard_sum.trans hfact))
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))
    (fun π ↦ (π p, π q)) (fun π ↦ A (π p) (π q)), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfib : (∑ π ∈ S (i, j), A (π p) (π q)) = ((S (i, j)).card : ℝ) * A i j := by
    have h1 : (∑ π ∈ S (i, j), A (π p) (π q)) = ∑ _ ∈ S (i, j), A i j :=
      Finset.sum_congr rfl fun π hπ ↦ by
        have h1 : π p = i := congrArg Prod.fst (Finset.mem_filter.mp hπ).2
        have h2 : π q = j := congrArg Prod.snd (Finset.mem_filter.mp hπ).2
        rw [h1, h2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  change (∑ π ∈ S (i, j), A (π p) (π q)) = _
  rw [hfib]
  split_ifs with hij
  · rw [hcard_val hij]
  · push Not at hij; subst hij; rw [hcard_zero i]; simp

private theorem perm_sum_pair {n : ℕ} (hn : 1 ≤ n) (p q : Fin (n + 1))
    (A : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∑ π : Equiv.Perm (Fin (n + 1)), A (π p) (π q)) =
      if p = q then (Nat.factorial n : ℝ) * ∑ i : Fin (n + 1), A i i
      else (Nat.factorial (n - 1) : ℝ) * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i ≠ j then A i j else 0 := by
  split_ifs with hpq
  · subst hpq; exact perm_sum_diag n p A
  · exact perm_sum_offDiag hn hpq A

/-- Exact permutation expectation of the mini-batch memory correction term over
`Equiv.Perm (Fin (n + 1))` for `n ≥ 1` (`momentum.tex:943`). -/
theorem miniBatch_perm_expectation_eq (g : ℕ → (Fin d → ℝ) → Fin d → ℝ) (β h : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (θ : Fin d → ℝ) (r : Fin d)
    (hg : ∀ j : Fin (n + 1), DifferentiableAt ℝ (fun x ↦ g j.1 x r) θ) :
    (Nat.factorial (n + 1) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (n + 1)), correctionTerm (miniBatchF g β n π) h n θ r =
      h * (coeffC3 n β * ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ∑ c : Fin d,
          coordPartial (fun x ↦ g i.1 x r) θ c * g i.1 θ c) +
        coeffC4 n β * (((n + 1 : ℝ) * n)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i ≠ j then ∑ c : Fin d,
            coordPartial (fun x ↦ g i.1 x r) θ c * g j.1 θ c else 0)) := by
  let A : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j ↦
    ∑ c : Fin d, coordPartial (fun x ↦ g i.1 x r) θ c * g j.1 θ c
  let p : Fin n → Fin (n + 1) := fun k ↦
    ⟨n - 1 - k.1, Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))⟩
  let q : ℕ → ℕ → Fin (n + 1) := fun l b ↦
    ⟨n - l - b, Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))⟩
  have hcorr : ∀ π : Equiv.Perm (Fin (n + 1)),
      correctionTerm (miniBatchF g β n π) h n θ r =
        h * β * ∑ k : Fin n, β ^ k.1 * ∑ l ∈ Finset.Icc 1 (k.1 + 1),
          ∑ b ∈ Finset.range (n - l + 1), β ^ b * A (π (p k)) (π (q l b)) := by
    intro π
    rw [miniBatch_correctionTerm g β h n π θ r hg]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    simp only [A, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
        by ring
  let D := (Nat.factorial n : ℝ) * ∑ i : Fin (n + 1), A i i
  let O := (Nat.factorial (n - 1) : ℝ) *
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i ≠ j then A i j else 0
  have hswap : (∑ π : Equiv.Perm (Fin (n + 1)), ∑ k : Fin n, β ^ k.1 *
      ∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1),
        β ^ b * A (π (p k)) (π (q l b))) =
      ∑ k : Fin n, β ^ k.1 * ∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1),
        β ^ b * (if p k = q l b then D else O) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [← Finset.mul_sum]
    exact congrArg (β ^ b * ·) (perm_sum_pair hn (p k) (q l b) A)
  have hsplit_k : ∀ k : Fin n,
      (∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1),
        β ^ b * (if p k = q l b then D else O)) =
      (∑ l ∈ Finset.Icc 1 (k.1 + 1), β ^ (k.1 + 1 - l)) * D +
      ((∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) -
        ∑ l ∈ Finset.Icc 1 (k.1 + 1), β ^ (k.1 + 1 - l)) * O := by
    intro k; have hk_lt : k.1 < n := k.2
    have hl_eq : ∀ l ∈ Finset.Icc 1 (k.1 + 1),
        (∑ b ∈ Finset.range (n - l + 1), β ^ b * (if p k = q l b then D else O)) =
          β ^ (k.1 + 1 - l) * D +
            ((∑ b ∈ Finset.range (n - l + 1), β ^ b) - β ^ (k.1 + 1 - l)) * O := by
      intro l hl; rw [Finset.mem_Icc] at hl
      have hiff : ∀ b ∈ Finset.range (n - l + 1), p k = q l b ↔ b = k.1 + 1 - l := fun b hb ↦ by
        rw [Finset.mem_range] at hb; simp [p, q, Fin.ext_iff]; omega
      have hterm : ∀ b ∈ Finset.range (n - l + 1),
          β ^ b * (if p k = q l b then D else O) =
            (if b = k.1 + 1 - l then β ^ (k.1 + 1 - l) * D else 0) +
              (β ^ b - if b = k.1 + 1 - l then β ^ (k.1 + 1 - l) else 0) * O := fun b hb ↦ by
        rw [ite_congr (propext (hiff b hb)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
        split_ifs with hbe <;> simp [hbe]
      have hmem : k.1 + 1 - l ∈ Finset.range (n - l + 1) := by rw [Finset.mem_range]; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hmem), ← Finset.sum_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hmem)]
    rw [Finset.sum_congr rfl hl_eq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    congr 2; rw [Finset.sum_sub_distrib]
  have hLHS :
      (∑ π : Equiv.Perm (Fin (n + 1)), correctionTerm (miniBatchF g β n π) h n θ r) =
        h * β * ((∑ k : Fin n, β ^ k.1 * ∑ l ∈ Finset.Icc 1 (k.1 + 1), β ^ (k.1 + 1 - l)) * D +
          (∑ k : Fin n, β ^ k.1 *
            ((∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) -
              ∑ l ∈ Finset.Icc 1 (k.1 + 1), β ^ (k.1 + 1 - l))) * O) := by
    simp_rw [hcorr, ← Finset.mul_sum, hswap, hsplit_k, mul_add, ← mul_assoc]
    rw [Finset.sum_add_distrib]; simp_rw [← Finset.sum_mul]; ring
  have hC3 : β * ∑ k : Fin n, β ^ k.1 * ∑ l ∈ Finset.Icc 1 (k.1 + 1), β ^ (k.1 + 1 - l) =
      coeffC3 n β := by
    rw [coeffC3_def, Fin.sum_univ_eq_sum_range (fun k ↦ β ^ k *
      ∑ l ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - l))]
  have hC4 : β * ∑ k : Fin n, β ^ k.1 *
      ((∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) -
        ∑ l ∈ Finset.Icc 1 (k.1 + 1), β ^ (k.1 + 1 - l)) =
      coeffC4 n β := by
    rw [coeffC4_def, ← hC3, Fin.sum_univ_eq_sum_range (fun k ↦ β ^ k *
      ((∑ l ∈ Finset.Icc 1 (k + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) -
        ∑ l ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - l))),
      Fin.sum_univ_eq_sum_range (fun k ↦ β ^ k * ∑ l ∈ Finset.Icc 1 (k + 1), β ^ (k + 1 - l))]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hfact1 : (Nat.factorial (n + 1) : ℝ)⁻¹ * (Nat.factorial n : ℝ) = (n + 1 : ℝ)⁻¹ := by
    have h0 : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    rw [show (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) from by
      exact_mod_cast Nat.factorial_succ n]; field_simp [h0]
  have hfact2 : (Nat.factorial (n + 1) : ℝ)⁻¹ * (Nat.factorial (n - 1) : ℝ) =
      ((n + 1 : ℝ) * n)⁻¹ := by
    have h0 : (Nat.factorial (n - 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n - 1)).ne'
    rw [show (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℝ) * n) * (Nat.factorial (n - 1) : ℝ) from by
      exact_mod_cast (show Nat.factorial (n + 1) = ((n + 1) * n) * Nat.factorial (n - 1) by
        rw [Nat.factorial_succ, ← Nat.mul_factorial_pred (by omega : n ≠ 0), mul_assoc])]
    field_simp [h0]
  rw [hLHS, show (Nat.factorial (n + 1) : ℝ)⁻¹ * (h * β *
      ((∑ k : Fin n, β ^ k.1 * ∑ l ∈ Finset.Icc 1 (k.1 + 1), β ^ (k.1 + 1 - l)) * D +
        (∑ k : Fin n, β ^ k.1 *
          ((∑ l ∈ Finset.Icc 1 (k.1 + 1), ∑ b ∈ Finset.range (n - l + 1), β ^ b) -
            ∑ l ∈ Finset.Icc 1 (k.1 + 1), β ^ (k.1 + 1 - l))) * O)) =
      h * (coeffC3 n β * ((Nat.factorial (n + 1) : ℝ)⁻¹ * D) +
        coeffC4 n β * ((Nat.factorial (n + 1) : ℝ)⁻¹ * O)) from by rw [← hC3, ← hC4]; ring]
  dsimp [D, O]
  rw [← mul_assoc (Nat.factorial (n + 1) : ℝ)⁻¹, hfact1,
    ← mul_assoc (Nat.factorial (n + 1) : ℝ)⁻¹, hfact2]

/-- Empirical mean vector `(n + 1)⁻¹ ∑_{i=0}^n g^{(i)}(θ)` (`momentum.tex:955`). -/
noncomputable def miniBatchMeanVec (g : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (n : ℕ) (θ : Fin d → ℝ) : Fin d → ℝ :=
  (n + 1 : ℝ)⁻¹ • ∑ i : Fin (n + 1), g i.1 θ

/-- Definitional unfolding of `miniBatchMeanVec`. -/
theorem miniBatchMeanVec_def (g : ℕ → (Fin d → ℝ) → Fin d → ℝ) (n : ℕ) (θ : Fin d → ℝ) :
    miniBatchMeanVec g n θ = (n + 1 : ℝ)⁻¹ • ∑ i : Fin (n + 1), g i.1 θ := by
  rw [miniBatchMeanVec]

/-- Coordinate evaluation of `miniBatchMeanVec`. -/
@[simp, grind =]
theorem miniBatchMeanVec_apply (g : ℕ → (Fin d → ℝ) → Fin d → ℝ) (n : ℕ) (θ : Fin d → ℝ)
    (c : Fin d) :
    miniBatchMeanVec g n θ c = (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), g i.1 θ c := by
  rw [miniBatchMeanVec_def]; simp [Finset.sum_apply]

/-- Empirical covariance equals average inner product minus inner product of means. -/
theorem empirical_cov_eq_diag_sub_mean {n : ℕ} (u v : Fin (n + 1) → Fin d → ℝ) :
    let uBar : Fin d → ℝ := (n + 1 : ℝ)⁻¹ • ∑ i : Fin (n + 1), u i
    let vBar : Fin d → ℝ := (n + 1 : ℝ)⁻¹ • ∑ i : Fin (n + 1), v i
    (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ∑ c : Fin d, (u i c - uBar c) * (v i c - vBar c) =
      ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ∑ c : Fin d, u i c * v i c) -
        ∑ c : Fin d, uBar c * vBar c := by
  intro uBar vBar
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  have h1 : ∀ c : Fin d, ∑ i : Fin (n + 1), u i c = (n + 1 : ℝ) * uBar c := fun c ↦ by
    simp only [uBar, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; field_simp [hpos]
  have h2 : ∀ c : Fin d, ∑ i : Fin (n + 1), v i c = (n + 1 : ℝ) * vBar c := fun c ↦ by
    simp only [vBar, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; field_simp [hpos]
  rw [Finset.sum_comm]; conv_rhs => arg 1; arg 2; rw [Finset.sum_comm]
  have hcoord : ∀ c : Fin d,
      (∑ i : Fin (n + 1), (u i c - uBar c) * (v i c - vBar c)) =
        (∑ i : Fin (n + 1), u i c * v i c) - (n + 1 : ℝ) * (uBar c * vBar c) := fun c ↦ by
    rw [Finset.sum_congr rfl fun i _ ↦ show
      (u i c - uBar c) * (v i c - vBar c) =
        u i c * v i c - u i c * vBar c - uBar c * v i c + uBar c * vBar c by ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    push_cast; rw [h1 c, h2 c]; ring
  simp_rw [hcoord, Finset.sum_sub_distrib, ← Finset.mul_sum]; field_simp [hpos]

/-- Exact off-diagonal U-statistic identity (`momentum.tex:953`): for `n ≥ 1`,
`((n + 1) * n)⁻¹ ∑_{i ≠ j} ⟨u_i, v_j⟩ = ⟨ū, v̄⟩ - n⁻¹ * Cov_n(u, v)`. -/
theorem offDiag_inner_sum_eq {n : ℕ} (hn : 1 ≤ n) (u v : Fin (n + 1) → Fin d → ℝ) :
    let uBar : Fin d → ℝ := (n + 1 : ℝ)⁻¹ • ∑ i : Fin (n + 1), u i
    let vBar : Fin d → ℝ := (n + 1 : ℝ)⁻¹ • ∑ i : Fin (n + 1), v i
    ((n + 1 : ℝ) * n)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (if i ≠ j then ∑ c : Fin d, u i c * v j c else 0) =
      (∑ c : Fin d, uBar c * vBar c) -
        (n : ℝ)⁻¹ * ((n + 1 : ℝ)⁻¹ *
          ∑ i : Fin (n + 1), ∑ c : Fin d, (u i c - uBar c) * (v i c - vBar c)) := by
  intro uBar vBar; rw [empirical_cov_eq_diag_sub_mean u v]
  have hn1_pos : (n + 1 : ℝ) ≠ 0 := by positivity
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ c : Fin d, ∑ i : Fin (n + 1), u i c = (n + 1 : ℝ) * uBar c := fun c ↦ by
    simp only [uBar, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; field_simp [hn1_pos]
  have h2 : ∀ c : Fin d, ∑ i : Fin (n + 1), v i c = (n + 1 : ℝ) * vBar c := fun c ↦ by
    simp only [vBar, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; field_simp [hn1_pos]
  have hsplit : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i ≠ j then ∑ c : Fin d, u i c * v j c else 0) =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ c : Fin d, u i c * v j c) -
        (∑ i : Fin (n + 1), ∑ c : Fin d, u i c * v i c) := by
    have hadd : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ c : Fin d, u i c * v j c) =
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i ≠ j then ∑ c : Fin d, u i c * v j c else 0) +
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i = j then ∑ c : Fin d, u i c * v j c else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
    have hdiag : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i = j then ∑ c : Fin d, u i c * v j c else 0) =
        ∑ i : Fin (n + 1), ∑ c : Fin d, u i c * v i c :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_eq_single i] <;> simp_all [eq_comm]
    linarith
  have hprod : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ c : Fin d, u i c * v j c) =
      (n + 1 : ℝ) ^ 2 * ∑ c : Fin d, uBar c * vBar c := by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hcoord : ∀ c : Fin d,
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), u i c * v j c) =
          (n + 1 : ℝ) ^ 2 * (uBar c * vBar c) := fun c ↦ by
      rw [show (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), u i c * v j c) =
        (∑ i : Fin (n + 1), u i c) * (∑ j : Fin (n + 1), v j c) by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul], h1 c, h2 c]; ring
    simp_rw [hcoord, ← Finset.mul_sum]
  rw [hsplit, hprod]
  set S₁ := ∑ c : Fin d, uBar c * vBar c
  set S₂ := ∑ i : Fin (n + 1), ∑ c : Fin d, u i c * v i c
  field_simp [hn_pos, hn1_pos]; ring

private theorem coordPartial_miniBatchMeanVec
    (g : ℕ → (Fin d → ℝ) → Fin d → ℝ) (n : ℕ) (θ : Fin d → ℝ) (r c : Fin d)
    (hg : ∀ j : Fin (n + 1), DifferentiableAt ℝ (fun x ↦ g j.1 x r) θ) :
    coordPartial (fun x ↦ miniBatchMeanVec g n x r) θ c =
      (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), coordPartial (fun x ↦ g i.1 x r) θ c := by
  have hfn : (fun x ↦ miniBatchMeanVec g n x r) =
      fun x ↦ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), g i.1 x r := by
    ext x; rw [miniBatchMeanVec_apply]
  have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin (n + 1), g i.1 x r)
      (∑ i : Fin (n + 1), fderiv ℝ (fun x ↦ g i.1 x r) θ) θ :=
    HasFDerivAt.fun_sum fun i _ ↦ (hg i).hasFDerivAt
  rw [coordPartial_def, hfn, (hsum.const_mul (n + 1 : ℝ)⁻¹).fderiv]
  simp [coordPartial_def]

/-- Exact variance/covariance decomposition of the mini-batch permutation expectation
(`momentum.tex:959-961`) for `n ≥ 1`. -/
theorem miniBatch_perm_expectation_cov_eq (g : ℕ → (Fin d → ℝ) → Fin d → ℝ) (β h : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (θ : Fin d → ℝ) (r : Fin d)
    (hg : ∀ j : Fin (n + 1), DifferentiableAt ℝ (fun x ↦ g j.1 x r) θ) :
    (Nat.factorial (n + 1) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (n + 1)), correctionTerm (miniBatchF g β n π) h n θ r =
      h * ((coeffC3 n β + coeffC4 n β) *
          (∑ c : Fin d, coordPartial (fun x ↦ miniBatchMeanVec g n x r) θ c *
            miniBatchMeanVec g n θ c) +
        (coeffC3 n β - (n : ℝ)⁻¹ * coeffC4 n β) *
          ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ∑ c : Fin d,
            (coordPartial (fun x ↦ g i.1 x r) θ c -
              coordPartial (fun x ↦ miniBatchMeanVec g n x r) θ c) *
            (g i.1 θ c - miniBatchMeanVec g n θ c))) := by
  rw [miniBatch_perm_expectation_eq g β h hn θ r hg]
  let u : Fin (n + 1) → Fin d → ℝ := fun i c ↦ coordPartial (fun x ↦ g i.1 x r) θ c
  let v : Fin (n + 1) → Fin d → ℝ := fun i c ↦ g i.1 θ c
  have huBar : (n + 1 : ℝ)⁻¹ • ∑ i : Fin (n + 1), u i =
      fun c ↦ coordPartial (fun x ↦ miniBatchMeanVec g n x r) θ c := by
    ext c; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, u]
    exact (coordPartial_miniBatchMeanVec g n θ r c hg).symm
  have hvBar : (n + 1 : ℝ)⁻¹ • ∑ i : Fin (n + 1), v i = miniBatchMeanVec g n θ := by
    ext c; simp [miniBatchMeanVec_apply, v]
  have hoff := offDiag_inner_sum_eq hn u v
  have hcov := empirical_cov_eq_diag_sub_mean u v
  dsimp only at hoff hcov
  rw [huBar, hvBar] at hoff hcov
  set diagAvg := (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ∑ c : Fin d, u i c * v i c
  set offAvg := ((n + 1 : ℝ) * n)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if i ≠ j then ∑ c : Fin d, u i c * v j c else 0
  set meanDot := ∑ c : Fin d, coordPartial (fun x ↦ miniBatchMeanVec g n x r) θ c *
    miniBatchMeanVec g n θ c
  set covAvg := (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ∑ c : Fin d,
    (u i c - coordPartial (fun x ↦ miniBatchMeanVec g n x r) θ c) *
      (v i c - miniBatchMeanVec g n θ c)
  have hdiag : diagAvg = meanDot + covAvg := by linarith
  change h * (coeffC3 n β * diagAvg + coeffC4 n β * offAvg) =
    h * ((coeffC3 n β + coeffC4 n β) * meanDot +
      (coeffC3 n β - (n : ℝ)⁻¹ * coeffC4 n β) * covAvg)
  rw [hoff, hdiag]; ring

/-- Average mini-batch loss `L̄(θ) = (n + 1)⁻¹ ∑_{k=0}^n L^{(k)}(θ)`. -/
noncomputable def miniBatchMeanLoss (L : ℕ → (Fin d → ℝ) → ℝ) (n : ℕ) (θ : Fin d → ℝ) : ℝ :=
  (n + 1 : ℝ)⁻¹ * ∑ k : Fin (n + 1), L k.1 θ

/-- Definitional unfolding of `miniBatchMeanLoss`. -/
theorem miniBatchMeanLoss_def (L : ℕ → (Fin d → ℝ) → ℝ) (n : ℕ) (θ : Fin d → ℝ) :
    miniBatchMeanLoss L n θ = (n + 1 : ℝ)⁻¹ * ∑ k : Fin (n + 1), L k.1 θ := by
  rw [miniBatchMeanLoss]

/-- Mini-batch GD with momentum modified loss (`momentum.tex:803`). -/
noncomputable def miniBatchModifiedLoss (L : ℕ → (Fin d → ℝ) → ℝ)
    (n : ℕ) (h β : ℝ) (θ : Fin d → ℝ) : ℝ :=
  miniBatchMeanLoss L n θ +
    (h * β / (2 * (1 - β) ^ 2)) * ‖coordGradL2 (miniBatchMeanLoss L n) θ‖ ^ 2 +
    (h * β / (2 * (1 - β) * (1 + β))) *
      ((n + 1 : ℝ)⁻¹ * ∑ k : Fin (n + 1),
        ‖coordGradL2 (L k.1) θ - coordGradL2 (miniBatchMeanLoss L n) θ‖ ^ 2)

/-- Definitional unfolding of `miniBatchModifiedLoss`. -/
theorem miniBatchModifiedLoss_def (L : ℕ → (Fin d → ℝ) → ℝ)
    (n : ℕ) (h β : ℝ) (θ : Fin d → ℝ) :
    miniBatchModifiedLoss L n h β θ =
      miniBatchMeanLoss L n θ +
        (h * β / (2 * (1 - β) ^ 2)) * ‖coordGradL2 (miniBatchMeanLoss L n) θ‖ ^ 2 +
        (h * β / (2 * (1 - β) * (1 + β))) *
          ((n + 1 : ℝ)⁻¹ * ∑ k : Fin (n + 1),
            ‖coordGradL2 (L k.1) θ - coordGradL2 (miniBatchMeanLoss L n) θ‖ ^ 2) := by
  rw [miniBatchModifiedLoss]

private theorem contDiffOn_miniBatchMeanLoss {L : ℕ → (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    {n : ℕ} (hL : ∀ k : Fin (n + 1), ContDiffOn ℝ 2 (L k.1) D) :
    ContDiffOn ℝ 2 (miniBatchMeanLoss L n) D :=
  ((ContDiffOn.sum fun k _ ↦ hL k).const_smul (n + 1 : ℝ)⁻¹).congr fun x _ ↦ by
    rw [miniBatchMeanLoss_def, smul_eq_mul]

/-- Exact partial derivative of the mini-batch modified loss (`momentum.tex:801-804`):
`(1 - β)⁻¹ ∇ L̃(θ)` equals `(1 - β)⁻¹ ∇ L̄(θ)` plus the `n → ∞` limit of the average
mini-batch memory correction term. -/
theorem coordPartial_miniBatchModifiedLoss {L : ℕ → (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) {n : ℕ} (hL : ∀ k : Fin (n + 1), ContDiffOn ℝ 2 (L k.1) D)
    {θ : Fin d → ℝ} (hθ : θ ∈ D) {h β : ℝ} (hβ1 : β ≠ 1) (hβneg1 : β ≠ -1) (r : Fin d) :
    (1 - β)⁻¹ * coordPartial (miniBatchModifiedLoss L n h β) θ r =
      (1 - β)⁻¹ * coordPartial (miniBatchMeanLoss L n) θ r +
        h * ((β / (1 - β) ^ 3) *
            ∑ c : Fin d, coordPartial (fun x ↦ coordPartial (miniBatchMeanLoss L n) x r) θ c *
              coordPartial (miniBatchMeanLoss L n) θ c +
          (β / ((1 - β) ^ 2 * (1 + β))) * ((n + 1 : ℝ)⁻¹ * ∑ k : Fin (n + 1),
            ∑ c : Fin d,
              (coordPartial (fun x ↦ coordPartial (L k.1) x r) θ c -
                coordPartial (fun x ↦ coordPartial (miniBatchMeanLoss L n) x r) θ c) *
              (coordPartial (L k.1) θ c - coordPartial (miniBatchMeanLoss L n) θ c))) := by
  have hLbar := contDiffOn_miniBatchMeanLoss hL
  have hLbar_at := hLbar.contDiffAt (hD.mem_nhds hθ)
  have hdiff_sub : ∀ k : Fin (n + 1),
      ContDiffOn ℝ 2 (fun x ↦ L k.1 x - miniBatchMeanLoss L n x) D :=
    fun k ↦ (hL k).sub hLbar
  have hsub_grad_eq : ∀ k : Fin (n + 1), ∀ x ∈ D,
      ‖coordGradL2 (L k.1) x - coordGradL2 (miniBatchMeanLoss L n) x‖ ^ 2 =
        ‖coordGradL2 (fun z ↦ L k.1 z - miniBatchMeanLoss L n z) x‖ ^ 2 := by
    intro k x hx
    have hkd := ((hL k).contDiffAt (hD.mem_nhds hx)).differentiableAt (by norm_num)
    have hbd := (hLbar.contDiffAt (hD.mem_nhds hx)).differentiableAt (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, norm_sq_coordGradL2]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [coordGradL2_def, coordPartial_def, fderiv_fun_sub hkd hbd]
    simp [coordPartial_def]
  have hL_mod_nhds :
      miniBatchModifiedLoss L n h β =ᶠ[𝓝 θ] fun x ↦
        miniBatchMeanLoss L n x +
          (h * β / (2 * (1 - β) ^ 2)) * ‖coordGradL2 (miniBatchMeanLoss L n) x‖ ^ 2 +
          (h * β / (2 * (1 - β) * (1 + β))) *
            ((n + 1 : ℝ)⁻¹ * ∑ k : Fin (n + 1),
              ‖coordGradL2 (fun z ↦ L k.1 z - miniBatchMeanLoss L n z) x‖ ^ 2) := by
    filter_upwards [hD.mem_nhds hθ] with x hx
    rw [miniBatchModifiedLoss_def]
    congr 2; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ hsub_grad_eq k x hx
  have h_sq_diff : ∀ {M : (Fin d → ℝ) → ℝ}, ContDiffOn ℝ 2 M D →
      DifferentiableAt ℝ (fun x ↦ ‖coordGradL2 M x‖ ^ 2) θ := by
    intro M hM
    have heq : (fun x ↦ ‖coordGradL2 M x‖ ^ 2) =
        fun x ↦ ∑ i : Fin d, coordPartial M x i * coordPartial M x i :=
      funext fun x ↦ by rw [norm_sq_coordGradL2]; simp only [sq]
    rw [heq]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_coordPartial hD hM hθ i).mul (differentiableAt_coordPartial hD hM hθ i)
  have hd_bar_sq := h_sq_diff hLbar
  have hd_sub_sq : ∀ k : Fin (n + 1), DifferentiableAt ℝ
      (fun x ↦ ‖coordGradL2 (fun z ↦ L k.1 z - miniBatchMeanLoss L n z) x‖ ^ 2) θ :=
    fun k ↦ h_sq_diff (hdiff_sub k)
  have hf_rewr :
      fderiv ℝ (miniBatchModifiedLoss L n h β) θ =
        fderiv ℝ (miniBatchMeanLoss L n) θ +
          (h * β / (2 * (1 - β) ^ 2)) •
            fderiv ℝ (fun x ↦ ‖coordGradL2 (miniBatchMeanLoss L n) x‖ ^ 2) θ +
          (h * β / (2 * (1 - β) * (1 + β))) •
            ((n + 1 : ℝ)⁻¹ • ∑ k : Fin (n + 1),
              fderiv ℝ (fun x ↦
                ‖coordGradL2 (fun z ↦ L k.1 z - miniBatchMeanLoss L n z) x‖ ^ 2) θ) := by
    rw [Filter.EventuallyEq.fderiv_eq hL_mod_nhds]
    have hfd1 := (hLbar_at.differentiableAt (by norm_num)).hasFDerivAt
    have hfd2 := hd_bar_sq.hasFDerivAt.const_mul (h * β / (2 * (1 - β) ^ 2))
    have hfd3 : HasFDerivAt
        (fun x ↦ (h * β / (2 * (1 - β) * (1 + β))) * ((n + 1 : ℝ)⁻¹ *
          ∑ k : Fin (n + 1),
            ‖coordGradL2 (fun z ↦ L k.1 z - miniBatchMeanLoss L n z) x‖ ^ 2))
        ((h * β / (2 * (1 - β) * (1 + β))) • ((n + 1 : ℝ)⁻¹ •
          ∑ k : Fin (n + 1), fderiv ℝ (fun x ↦
            ‖coordGradL2 (fun z ↦ L k.1 z - miniBatchMeanLoss L n z) x‖ ^ 2) θ)) θ :=
      ((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hd_sub_sq k).hasFDerivAt).const_mul
        (n + 1 : ℝ)⁻¹).const_mul (h * β / (2 * (1 - β) * (1 + β)))
    exact ((hfd1.add hfd2).add hfd3).fderiv
  rw [coordPartial_def, hf_rewr]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    ← coordPartial_def]
  rw [coordPartial_norm_sq_coordGrad hD hLbar hθ r]
  have hbar_hess : ∀ c : Fin d, coordHess (miniBatchMeanLoss L n) θ c r =
      coordPartial (fun x ↦ coordPartial (miniBatchMeanLoss L n) x r) θ c := fun c ↦ by
    rw [coordPartial_def, fderiv_coordPartial_eq_coordHess hLbar_at r c,
      coordHess_comm hLbar_at c r]
  have hk_term : ∀ k : Fin (n + 1),
      coordPartial (fun x ↦ ‖coordGradL2 (fun z ↦ L k.1 z - miniBatchMeanLoss L n z) x‖ ^ 2) θ r =
        2 * ∑ c : Fin d,
          (coordPartial (fun x ↦ coordPartial (L k.1) x r) θ c -
            coordPartial (fun x ↦ coordPartial (miniBatchMeanLoss L n) x r) θ c) *
          (coordPartial (L k.1) θ c - coordPartial (miniBatchMeanLoss L n) θ c) := by
    intro k
    rw [coordPartial_norm_sq_coordGrad hD (hdiff_sub k) hθ r]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun c _ ↦ ?_)
    have hsub_at := (hdiff_sub k).contDiffAt (hD.mem_nhds hθ)
    have hf_sub : ∀ z ∈ D, ∀ j,
        coordPartial (fun w ↦ L k.1 w - miniBatchMeanLoss L n w) z j =
          coordPartial (L k.1) z j - coordPartial (miniBatchMeanLoss L n) z j := fun z hz j ↦ by
      have hkd := ((hL k).contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)
      have hbd := (hLbar.contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)
      rw [coordPartial_def, coordPartial_def, coordPartial_def, fderiv_fun_sub hkd hbd]; simp
    have hgrad_r_nhds :
        (fun z ↦ coordPartial (fun w ↦ L k.1 w - miniBatchMeanLoss L n w) z r) =ᶠ[𝓝 θ]
          fun z ↦ coordPartial (L k.1) z r - coordPartial (miniBatchMeanLoss L n) z r := by
      filter_upwards [hD.mem_nhds hθ] with z hz; exact hf_sub z hz r
    have hhess_eq : coordHess (fun z ↦ L k.1 z - miniBatchMeanLoss L n z) θ c r =
        coordPartial (fun x ↦ coordPartial (L k.1) x r) θ c -
          coordPartial (fun x ↦ coordPartial (miniBatchMeanLoss L n) x r) θ c := by
      rw [coordHess_comm hsub_at c r, ← fderiv_coordPartial_eq_coordHess hsub_at r c,
        ← coordPartial_def, coordPartial_def, Filter.EventuallyEq.fderiv_eq hgrad_r_nhds,
        fderiv_fun_sub (differentiableAt_coordPartial hD (hL k) hθ r)
          (differentiableAt_coordPartial hD hLbar hθ r)]
      simp [coordPartial_def]
    rw [hhess_eq, hf_sub θ hθ c]
  simp_rw [hbar_hess, hk_term]
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have h1pβ : 1 + β ≠ 0 := fun h0 ↦ hβneg1 (by linarith)
  simp only [← Finset.mul_sum]; field_simp [h1β, h1pβ]; ring

end MiniBatch

end Papers.arxiv_2502_02132
