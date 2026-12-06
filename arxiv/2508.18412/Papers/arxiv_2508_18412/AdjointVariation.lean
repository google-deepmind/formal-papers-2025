module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_18412.MomentSystem
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Augmented Lagrangian and Continuous Adjoint Variation

This module formalizes the augmented Lagrangian functional, continuous adjoint state PDE, and
space-time integration-by-parts variation (`main_v1.tex:703-743`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_18412.momentAugmentedLagrangian`,
  `Papers.arxiv_2508_18412.augmentedLagrangian_eq_objective`: augmented Lagrangian functional
  and equality with the tracking objective along truncated moment solutions (`main_v1.tex:719-722`).
- `Papers.arxiv_2508_18412.isAdjointStateSol`: continuous space-time adjoint PDE and terminal
  condition (`eq:cont adjoint pde`, `main_v1.tex:735-743`).
- `Papers.arxiv_2508_18412.augmentedLagrangian_deriv_ibp`: integration-by-parts variation of
  the augmented Lagrangian (`eq:cont adjoint ibp`, `main_v1.tex:725-733`).
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Matrix Finset

/-- Augmented Lagrangian functional for the truncated moment control problem (`main_v1.tex:719`):
$\mathscr{L}(\{\mathbf{m}(T;\alpha)\}) = L(\{\mathbf{m}(T;\alpha)\})
+ \int_0^T \int_a^b \lambda(x,t)^\top \bigl(\partial_t \mathbf{m} + A_N \partial_x \mathbf{m}
+ \sqrt{N+1}\,\partial_x \overline{m}_{N+1}\,\mathbf{e}_{N+1}
- (E_N + H) D_N \mathbf{m}\bigr)\,dx\,dt$. -/
noncomputable def momentAugmentedLagrangian (N : ℕ) (a b T : ℝ)
    (m : ℝ → ℝ → Fin (N + 1) → ℝ) (mEq : ℝ → Fin (N + 1) → ℝ)
    (mEqNext : ℝ → ℝ) (E H : ℝ → ℝ → ℝ) (lam : ℝ → ℝ → Fin (N + 1) → ℝ) : ℝ :=
  momentControlObjective N (Set.Icc a b) (fun x ↦ m x T) mEq +
    ∫ t in (0 : ℝ)..T, ∫ x in a..b,
      dotProduct (lam x t)
        ((fun i : Fin (N + 1) ↦ deriv (fun s ↦ m x s i) t) +
          convectionMatrix N *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ m y t i) x) +
          (Real.sqrt ((N : ℝ) + 1) * deriv mEqNext x) • Pi.single ⟨N, Nat.lt_succ_self N⟩ 1 -
          (E x t + H x t) • (sourceMatrix N *ᵥ m x t))

theorem momentAugmentedLagrangian_def (N : ℕ) (a b T : ℝ)
    (m : ℝ → ℝ → Fin (N + 1) → ℝ) (mEq : ℝ → Fin (N + 1) → ℝ)
    (mEqNext : ℝ → ℝ) (E H : ℝ → ℝ → ℝ) (lam : ℝ → ℝ → Fin (N + 1) → ℝ) :
    momentAugmentedLagrangian N a b T m mEq mEqNext E H lam =
      momentControlObjective N (Set.Icc a b) (fun x ↦ m x T) mEq +
        ∫ t in (0 : ℝ)..T, ∫ x in a..b,
          dotProduct (lam x t)
            ((fun i : Fin (N + 1) ↦ deriv (fun s ↦ m x s i) t) +
              convectionMatrix N *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ m y t i) x) +
              (Real.sqrt ((N : ℝ) + 1) * deriv mEqNext x) •
                Pi.single ⟨N, Nat.lt_succ_self N⟩ 1 -
              (E x t + H x t) • (sourceMatrix N *ᵥ m x t)) :=
  by unfold momentAugmentedLagrangian; rfl

/-- When `(m, E, φ, H)` satisfies the truncated moment PDE constraint `isTruncatedMomentSol`,
the augmented Lagrangian equals the tracking objective for any multiplier `lam`
(`main_v1.tex:722`). -/
theorem augmentedLagrangian_eq_objective {N : ℕ} {a b T : ℝ}
    {m : ℝ → ℝ → Fin (N + 1) → ℝ} {mEq : ℝ → Fin (N + 1) → ℝ}
    {mEqNext : ℝ → ℝ} {E φ H : ℝ → ℝ → ℝ} {ρ_ion : ℝ}
    (hsol : isTruncatedMomentSol N m mEqNext E φ H ρ_ion)
    (lam : ℝ → ℝ → Fin (N + 1) → ℝ) :
    momentAugmentedLagrangian N a b T m mEq mEqNext E H lam =
      momentControlObjective N (Set.Icc a b) (fun x ↦ m x T) mEq := by
  rw [momentAugmentedLagrangian_def]
  rw [isTruncatedMomentSol_def] at hsol
  obtain ⟨-, -, -, -, -, h_pde, -, -⟩ := hsol
  have hzero : ∀ x t : ℝ,
      dotProduct (lam x t)
        ((fun i : Fin (N + 1) ↦ deriv (fun s ↦ m x s i) t) +
          convectionMatrix N *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ m y t i) x) +
          (Real.sqrt ((N : ℝ) + 1) * deriv mEqNext x) • Pi.single ⟨N, Nat.lt_succ_self N⟩ 1 -
          (E x t + H x t) • (sourceMatrix N *ᵥ m x t)) = 0 := fun x t ↦ by
    rw [sub_eq_zero.mpr (h_pde x t), dotProduct_zero]
  simp [hzero]

/-- Continuous adjoint PDE and terminal condition (`eq:cont adjoint pde`, `main_v1.tex:735-743`):
$\partial_t \lambda + A_N^\top \partial_x \lambda = -(E_N + H) D_N^\top \lambda$,
$\lambda(x, T) = -(\mathbf{m}(x, T) - \overline{\mathbf{m}}(x))$. -/
def isAdjointStateSol (N : ℕ) (T : ℝ)
    (lam : ℝ → ℝ → Fin (N + 1) → ℝ)
    (m : ℝ → ℝ → Fin (N + 1) → ℝ) (mEq : ℝ → Fin (N + 1) → ℝ)
    (E H : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun s ↦ lam x s i) t) ∧
  (∀ x t : ℝ, ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun y ↦ lam y t i) x) ∧
  (∀ x t : ℝ,
    (fun i : Fin (N + 1) ↦ deriv (fun s ↦ lam x s i) t) +
      (convectionMatrix N)ᵀ *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ lam y t i) x) =
    -(E x t + H x t) • ((sourceMatrix N)ᵀ *ᵥ lam x t)) ∧
  (∀ x : ℝ, lam x T = -(m x T - mEq x))

theorem isAdjointStateSol_def (N : ℕ) (T : ℝ)
    (lam : ℝ → ℝ → Fin (N + 1) → ℝ)
    (m : ℝ → ℝ → Fin (N + 1) → ℝ) (mEq : ℝ → Fin (N + 1) → ℝ)
    (E H : ℝ → ℝ → ℝ) :
    isAdjointStateSol N T lam m mEq E H =
      ((∀ x t : ℝ, ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun s ↦ lam x s i) t) ∧
      (∀ x t : ℝ, ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun y ↦ lam y t i) x) ∧
      (∀ x t : ℝ,
        (fun i : Fin (N + 1) ↦ deriv (fun s ↦ lam x s i) t) +
          (convectionMatrix N)ᵀ *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ lam y t i) x) =
        -(E x t + H x t) • ((sourceMatrix N)ᵀ *ᵥ lam x t)) ∧
      (∀ x : ℝ, lam x T = -(m x T - mEq x))) :=
  by unfold isAdjointStateSol; rfl

private lemma continuousOn_dotProduct {α : Type*} [TopologicalSpace α] {n : ℕ}
    {s : Set α} {u v : α → Fin n → ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun a ↦ dotProduct (u a) (v a)) s :=
  continuousOn_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp_continuousOn hu).mul
      ((continuous_apply i).comp_continuousOn hv)

private lemma continuousOn_mulVec_const {α : Type*} [TopologicalSpace α] {n : ℕ}
    {s : Set α} (A : Matrix (Fin n) (Fin n) ℝ) {v : α → Fin n → ℝ}
    (hv : ContinuousOn v s) :
    ContinuousOn (fun a ↦ A *ᵥ v a) s :=
  continuousOn_pi.mpr fun _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    continuousOn_const.mul ((continuous_apply j).comp_continuousOn hv)

private lemma intervalIntegrable_finsetSum_apply {ι : Type*} {a b : ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  have hpi := IntervalIntegrable.sum s hf
  rwa [show (∑ i ∈ s, f i) = fun x ↦ ∑ i ∈ s, f i x from
    funext fun x ↦ Finset.sum_apply x s f] at hpi

private lemma integrableOn_Ioc_of_continuousOn
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc c d)) :
    IntegrableOn f (Set.uIoc a b ×ˢ Set.uIoc c d) := by
  rw [Set.uIoc_of_le hab, Set.uIoc_of_le hcd]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma integrable_integral_Ioc_of_continuousOn
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    Integrable (fun t ↦ ∫ x in a..b, g x t) (volume.restrict (Set.uIoc c d)) := by
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ g q.2 q.1) (Set.Icc c d ×ˢ Set.Icc a b) :=
    hg.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩
  have hprod := integrableOn_Ioc_of_continuousOn hcd hab hcont
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hprod
  have hleft := hprod.integral_prod_left
  have hrew : (fun t ↦ ∫ x in Set.uIoc a b, g x t) = fun t ↦ ∫ x in a..b, g x t := by
    ext t; rw [Set.uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
  rwa [hrew] at hleft

private lemma intervalIntegrable_integral_of_continuousOn
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    IntervalIntegrable (fun t ↦ ∫ x in a..b, g x t) volume c d :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr
    (by simpa only [IntegrableOn, Set.uIoc_of_le hcd] using
      integrable_integral_Ioc_of_continuousOn hab hcd hg)

private lemma hasDerivAt_intervalIntegral_of_continuousOn
    {a b p₀ ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) {G G' : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 q.2)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b))
    (hG'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ G' q.1 q.2)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Icc a b, ∀ p ∈ Metric.closedBall p₀ ε,
      HasDerivAt (fun r ↦ G r x) (G' p x) p) :
    ∀ p ∈ Metric.ball p₀ ε,
      HasDerivAt (fun r ↦ ∫ x in a..b, G r x) (∫ x in a..b, G' p x) p := by
  intro p hp
  obtain ⟨qmax, _, hqmax⟩ :=
    ((isCompact_closedBall p₀ ε).prod isCompact_Icc).exists_isMaxOn
      ⟨(p₀, a), Metric.mem_closedBall_self hε.le, Set.left_mem_Icc.mpr hab⟩
      (continuous_norm.comp_continuousOn hG'_cont)
  let M : ℝ := ‖G' qmax.1 qmax.2‖
  have hs_nhds : Metric.ball p₀ ε ∈ nhds p := Metric.isOpen_ball.mem_nhds hp
  have hp_cb : p ∈ Metric.closedBall p₀ ε := Metric.ball_subset_closedBall hp
  have hF_meas : ∀ᶠ r in nhds p,
      AEStronglyMeasurable (G r) (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [hs_nhds] with r hr
    have hc : ContinuousOn (G r) (Set.Icc a b) :=
      hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hx ↦ ⟨Metric.ball_subset_closedBall hr, hx⟩
    rw [Set.uIoc_of_le hab]
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (G p) volume a b :=
    (hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ ⟨hp_cb, hx⟩).intervalIntegrable_of_Icc hab
  have hF'_meas : AEStronglyMeasurable (G' p) (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc_of_le hab]
    exact ((hG'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ ⟨hp_cb, hx⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
  have h_bound : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → ∀ r ∈ Metric.ball p₀ ε, ‖G' r x‖ ≤ M :=
    Filter.Eventually.of_forall fun x hx r hr ↦ by
      rw [Set.uIoc_of_le hab] at hx
      exact hqmax (Set.mk_mem_prod (Metric.ball_subset_closedBall hr) (Set.Ioc_subset_Icc_self hx))
  have h_diff : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → ∀ r ∈ Metric.ball p₀ ε,
      HasDerivAt (fun s ↦ G s x) (G' r x) r := Filter.Eventually.of_forall fun x hx r hr ↦ by
    rw [Set.uIoc_of_le hab] at hx
    exact hderiv x (Set.Ioc_subset_Icc_self hx) r (Metric.ball_subset_closedBall hr)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas h_bound intervalIntegrable_const h_diff).2

private lemma hasDerivAt_double_intervalIntegral_of_continuousOn
    {a b T p₀ ε : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) (hε : 0 < ε)
    {F F' : ℝ → ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hF'_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hderiv : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε,
      HasDerivAt (fun r ↦ F r x t) (F' p x t) p) :
    HasDerivAt (fun p ↦ ∫ t in (0 : ℝ)..T, ∫ x in a..b, F p x t)
      (∫ t in (0 : ℝ)..T, ∫ x in a..b, F' p₀ x t) p₀ := by
  let K : Set (ℝ × ℝ × ℝ) := Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)
  have hcomp : IsCompact K := (isCompact_closedBall p₀ ε).prod (isCompact_Icc.prod isCompact_Icc)
  have hne : K.Nonempty :=
    ⟨(p₀, a, 0), Metric.mem_closedBall_self hε.le, Set.left_mem_Icc.mpr hab,
      Set.left_mem_Icc.mpr hT⟩
  obtain ⟨qmax, _, hqmax⟩ := hcomp.exists_isMaxOn hne (continuous_norm.comp_continuousOn hF'_cont)
  let M : ℝ := ‖F' qmax.1 qmax.2.1 qmax.2.2‖
  let I : ℝ → ℝ → ℝ := fun p t ↦ ∫ x in a..b, F p x t
  let I' : ℝ → ℝ → ℝ := fun p t ↦ ∫ x in a..b, F' p x t
  have hinner : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.ball p₀ ε,
      HasDerivAt (fun r ↦ I r t) (I' p t) p := fun t ht p hp ↦ by
    have hp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2 t)
        (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) :=
      hF_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        fun _ hq ↦ ⟨hq.1, hq.2, ht⟩
    have hp'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2 t)
        (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) :=
      hF'_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        fun _ hq ↦ ⟨hq.1, hq.2, ht⟩
    exact hasDerivAt_intervalIntegral_of_continuousOn hab hε hp_cont hp'_cont
      (fun x hx r hr ↦ hderiv x hx t ht r hr) p hp
  have hI_int_of : ∀ p ∈ Metric.closedBall p₀ ε, IntervalIntegrable (I p) volume 0 T :=
    fun p hp ↦ intervalIntegrable_integral_of_continuousOn hab hT
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hq ↦ ⟨hp, hq⟩)
  have hI'_meas : AEStronglyMeasurable (I' p₀) (volume.restrict (Set.uIoc 0 T)) :=
    (integrable_integral_Ioc_of_continuousOn hab hT
      (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hq ↦ ⟨Metric.mem_closedBall_self hε.le, hq⟩)).aestronglyMeasurable
  have hs_nhds : Metric.ball p₀ ε ∈ nhds p₀ := Metric.ball_mem_nhds p₀ hε
  have hI_meas : ∀ᶠ p in nhds p₀,
      AEStronglyMeasurable (I p) (volume.restrict (Set.uIoc 0 T)) := by
    filter_upwards [hs_nhds] with p hp
    rw [Set.uIoc_of_le hT]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (hI_int_of p (Metric.ball_subset_closedBall hp))).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ p ∈ Metric.ball p₀ ε,
      ‖I' p t‖ ≤ M * (b - a) := Filter.Eventually.of_forall fun t ht p hp ↦ by
    rw [Set.uIoc_of_le hT] at ht
    have htIcc : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
    have hint_F' : IntervalIntegrable (fun x ↦ ‖F' p x t‖) volume a b :=
      (continuous_norm.comp_continuousOn (hF'_cont.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        fun _ hx ↦ ⟨Metric.ball_subset_closedBall hp, hx, htIcc⟩)).intervalIntegrable_of_Icc hab
    calc
      ‖I' p t‖ ≤ ∫ x in a..b, ‖F' p x t‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ x in a..b, M := intervalIntegral.integral_mono_on hab hint_F'
        intervalIntegrable_const fun x hx ↦ hqmax
          (Set.mk_mem_prod (Metric.ball_subset_closedBall hp) (Set.mk_mem_prod hx htIcc))
      _ = M * (b - a) := by simp [smul_eq_mul]; ring
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ p ∈ Metric.ball p₀ ε,
      HasDerivAt (fun r ↦ I r t) (I' p t) p := Filter.Eventually.of_forall fun t ht p hp ↦ by
    rw [Set.uIoc_of_le hT] at ht
    exact hinner t (Set.Ioc_subset_Icc_self ht) p hp
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hI_meas
    (hI_int_of p₀ (Metric.mem_closedBall_self hε.le)) hI'_meas h_bound
    intervalIntegrable_const h_diff).2

/-- Integration-by-parts variation of the augmented Lagrangian (`eq:cont adjoint ibp`,
`main_v1.tex:725-733`), proved rigorously from Fubini's theorem on `[a, b] × [0, T]`, temporal
integration by parts using $\partial_{\alpha_k} \mathbf{m}(x, 0) = 0$, and periodic spatial
integration by parts using $\lambda(b, t) = \lambda(a, t)$ and
$\partial_{\alpha_k} \mathbf{m}(b, t) = \partial_{\alpha_k} \mathbf{m}(a, t)$. -/
theorem augmentedLagrangian_deriv_ibp (N : ℕ) {a b T p₀ ε : ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hε : 0 < ε)
    {m : ℝ → ℝ → ℝ → Fin (N + 1) → ℝ} {dm : ℝ → ℝ → Fin (N + 1) → ℝ}
    {mEq : ℝ → Fin (N + 1) → ℝ} {mEqNext : ℝ → ℝ}
    {E H : ℝ → ℝ → ℝ → ℝ} {dE ψ : ℝ → ℝ → ℝ} {lam : ℝ → ℝ → Fin (N + 1) → ℝ}
    (hm_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ m q.1 q.2.1 q.2.2)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hm_dt_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun s ↦ m q.1 q.2.1 s i) q.2.2)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hm_dx_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun y ↦ m q.1 y q.2.2 i) q.2.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hE_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ E q.1 q.2.1 q.2.2)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hH_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hm_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T),
      ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun r ↦ m r q.2.1 q.2.2 i) q.1)
    (hm_dt_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T),
      ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun r ↦ deriv (fun s ↦ m r q.2.1 s i) q.2.2) q.1)
    (hm_dx_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T),
      ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun r ↦ deriv (fun y ↦ m r y q.2.2 i) q.2.1) q.1)
    (hE_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T),
      DifferentiableAt ℝ (fun r ↦ E r q.2.1 q.2.2) q.1)
    (hH_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T),
      DifferentiableAt ℝ (fun r ↦ H r q.2.1 q.2.2) q.1)
    (hm_pderiv_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun r ↦ m r q.2.1 q.2.2 i) q.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hm_dt_pderiv_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ fun i : Fin (N + 1) ↦
        deriv (fun r ↦ deriv (fun s ↦ m r q.2.1 s i) q.2.2) q.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hm_dx_pderiv_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ fun i : Fin (N + 1) ↦
        deriv (fun r ↦ deriv (fun y ↦ m r y q.2.2 i) q.2.1) q.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hE_pderiv_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ deriv (fun r ↦ E r q.2.1 q.2.2) q.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hH_pderiv_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ deriv (fun r ↦ H r q.2.1 q.2.2) q.1)
      (Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)))
    (hdm : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      deriv (fun r ↦ m r x t i) p₀ = dm x t i)
    (hdm_dt : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      deriv (fun r ↦ deriv (fun s ↦ m r x s i) t) p₀ = deriv (fun s ↦ dm x s i) t)
    (hdm_dx : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      deriv (fun r ↦ deriv (fun y ↦ m r y t i) x) p₀ = deriv (fun y ↦ dm y t i) x)
    (hdE : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, deriv (fun r ↦ E r x t) p₀ = dE x t)
    (hψ : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, deriv (fun r ↦ H r x t) p₀ = ψ x t)
    (hmEq_cont : ContinuousOn mEq (Set.Icc a b))
    (hmEqNext_cont : ContinuousOn (deriv mEqNext) (Set.Icc a b))
    (hlam_cont : ContinuousOn (fun q : ℝ × ℝ ↦ lam q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hdm_t_diff : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      DifferentiableAt ℝ (fun s ↦ dm x s i) t)
    (hlam_t_diff : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      DifferentiableAt ℝ (fun s ↦ lam x s i) t)
    (hlam_dt_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun s ↦ lam q.1 s i) q.2)
      (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hdm_x_diff : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      DifferentiableAt ℝ (fun y ↦ dm y t i) x)
    (hlam_x_diff : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin (N + 1),
      DifferentiableAt ℝ (fun y ↦ lam y t i) x)
    (hlam_dx_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun y ↦ lam y q.2 i) q.1)
      (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hdm_init : ∀ x ∈ Set.Icc a b, dm x 0 = 0)
    (hlam_per : ∀ t ∈ Set.Icc 0 T, lam b t = lam a t)
    (hdm_per : ∀ t ∈ Set.Icc 0 T, dm b t = dm a t) :
    HasDerivAt
      (fun p ↦ momentAugmentedLagrangian N a b T (m p) mEq mEqNext (E p) (H p) lam)
      ((∫ x in a..b, dotProduct (m p₀ x T - mEq x + lam x T) (dm x T)) -
        (∫ t in (0 : ℝ)..T, ∫ x in a..b,
          dotProduct
            ((fun i : Fin (N + 1) ↦ deriv (fun s ↦ lam x s i) t) +
              (convectionMatrix N)ᵀ *ᵥ
                (fun i : Fin (N + 1) ↦ deriv (fun y ↦ lam y t i) x) +
              (E p₀ x t + H p₀ x t) • ((sourceMatrix N)ᵀ *ᵥ lam x t))
            (dm x t)) -
        ∫ t in (0 : ℝ)..T, ∫ x in a..b,
          dotProduct (lam x t) ((dE x t + ψ x t) • (sourceMatrix N *ᵥ m p₀ x t)))
      p₀ := by
  have hT_mem : T ∈ Set.Icc 0 T := Set.right_mem_Icc.mpr hT
  let K : Set (ℝ × ℝ × ℝ) := Metric.closedBall p₀ ε ×ˢ (Set.Icc a b ×ˢ Set.Icc 0 T)
  let S : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 0 T
  have hmkT3 : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, q.2, T))
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
  have hm_T_cont : ContinuousOn (fun q : ℝ × ℝ ↦ m q.1 q.2 T)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) := hm_cont.comp hmkT3 fun _ hq ↦ ⟨hq.1, hq.2, hT_mem⟩
  have hmp_T_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun r ↦ m r q.2 T i) q.1)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) :=
    hm_pderiv_cont.comp hmkT3 fun _ hq ↦ ⟨hq.1, hq.2, hT_mem⟩
  have hobj_comp : ∀ n : Fin (N + 1),
      HasDerivAt (fun p ↦ ∫ x in Set.Icc a b, (m p x T n - mEq x n) ^ 2)
        (∫ x in a..b, 2 * (m p₀ x T n - mEq x n) * dm x T n) p₀ := fun n ↦ by
    have heq : (fun p ↦ ∫ x in Set.Icc a b, (m p x T n - mEq x n) ^ 2) =
        fun p ↦ ∫ x in a..b, (m p x T n - mEq x n) ^ 2 := by
      ext p; rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
    rw [heq]
    let G : ℝ → ℝ → ℝ := fun p x ↦ (m p x T n - mEq x n) ^ 2
    let G' : ℝ → ℝ → ℝ := fun p x ↦ 2 * (m p x T n - mEq x n) * deriv (fun r ↦ m r x T n) p
    have hmEq_n : ContinuousOn (fun q : ℝ × ℝ ↦ mEq q.2 n)
        (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) :=
      ((continuous_apply n).comp_continuousOn hmEq_cont).comp continuousOn_snd fun _ hq ↦ hq.2
    have hdiff_n := ((continuous_apply n).comp_continuousOn hm_T_cont).sub hmEq_n
    have hG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 q.2)
        (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) := ContinuousOn.pow hdiff_n 2
    have hG'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ G' q.1 q.2)
        (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) :=
      (continuousOn_const.mul hdiff_n).mul ((continuous_apply n).comp_continuousOn hmp_T_cont)
    have hG_deriv : ∀ x ∈ Set.Icc a b, ∀ p ∈ Metric.closedBall p₀ ε,
        HasDerivAt (fun r ↦ G r x) (G' p x) p := fun x hx p hp ↦ by
      have hsq := ((hm_pderiv (p, x, T) ⟨hp, hx, hT_mem⟩ n).hasDerivAt.sub_const
        (mEq x n)).pow 2
      convert hsq using 1; dsimp only [G']; ring
    have hd := hasDerivAt_intervalIntegral_of_continuousOn hab hε hG_cont hG'_cont hG_deriv
      p₀ (Metric.mem_ball_self hε)
    have hrew : (∫ x in a..b, G' p₀ x) =
        ∫ x in a..b, 2 * (m p₀ x T n - mEq x n) * dm x T n :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hab] at hx; dsimp only [G']; rw [hdm x hx T hT_mem n]
    rwa [hrew] at hd
  have hobj_sum : HasDerivAt
      (fun p ↦ momentControlObjective N (Set.Icc a b) (fun x ↦ m p x T) mEq)
      (∫ x in a..b, dotProduct (m p₀ x T - mEq x) (dm x T)) p₀ := by
    have hfn : (fun p ↦ momentControlObjective N (Set.Icc a b) (fun x ↦ m p x T) mEq) =
        fun p ↦ (1 / 2 : ℝ) * ∑ n : Fin (N + 1),
          ∫ x in Set.Icc a b, (m p x T n - mEq x n) ^ 2 :=
      funext fun p ↦ momentControlObjective_def N (Set.Icc a b) (fun x ↦ m p x T) mEq
    rw [hfn]
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun n _ ↦ hobj_comp n).const_mul (1 / 2 : ℝ)
    have hterm_int : ∀ n : Fin (N + 1),
        IntervalIntegrable (fun x ↦ (m p₀ x T n - mEq x n) * dm x T n) volume a b := fun n ↦ by
      have hdm_T_cont : ContinuousOn (fun x ↦ dm x T n) (Set.Icc a b) :=
        (((continuous_apply n).comp_continuousOn hmp_T_cont).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun _ hx ↦ ⟨Metric.mem_closedBall_self hε.le, hx⟩).congr
          fun x hx ↦ (hdm x hx T hT_mem n).symm
      have hm_p0_cont : ContinuousOn (fun x ↦ m p₀ x T n - mEq x n) (Set.Icc a b) :=
        ((continuous_apply n).comp_continuousOn
          (hm_T_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun _ hx ↦ ⟨Metric.mem_closedBall_self hε.le, hx⟩)).sub
          ((continuous_apply n).comp_continuousOn hmEq_cont)
      exact (hm_p0_cont.mul hdm_T_cont).intervalIntegrable_of_Icc hab
    have hrhs : (1 / 2 : ℝ) * ∑ n : Fin (N + 1),
          (∫ x in a..b, 2 * (m p₀ x T n - mEq x n) * dm x T n) =
        ∫ x in a..b, dotProduct (m p₀ x T - mEq x) (dm x T) := by
      have hmul : ∑ n : Fin (N + 1), (∫ x in a..b, 2 * (m p₀ x T n - mEq x n) * dm x T n) =
          2 * ∑ n : Fin (N + 1), ∫ x in a..b, (m p₀ x T n - mEq x n) * dm x T n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hmul, ← mul_assoc, one_div_mul_cancel (by norm_num), one_mul,
        ← intervalIntegral.integral_finsetSum fun n _ ↦ hterm_int n]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp [dotProduct]
    rwa [hrhs] at hsum
  let res : ℝ → ℝ → ℝ → Fin (N + 1) → ℝ := fun p x t ↦
    (fun i : Fin (N + 1) ↦ deriv (fun s ↦ m p x s i) t) +
      convectionMatrix N *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ m p y t i) x) +
      (Real.sqrt ((N : ℝ) + 1) * deriv mEqNext x) • Pi.single ⟨N, Nat.lt_succ_self N⟩ 1 -
      (E p x t + H p x t) • (sourceMatrix N *ᵥ m p x t)
  let dres : ℝ → ℝ → ℝ → Fin (N + 1) → ℝ := fun p x t ↦
    (fun i : Fin (N + 1) ↦ deriv (fun r ↦ deriv (fun s ↦ m r x s i) t) p) +
      convectionMatrix N *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun r ↦ deriv (fun y ↦ m r y t i) x) p) -
      (E p x t + H p x t) •
        (sourceMatrix N *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun r ↦ m r x t i) p)) -
      (deriv (fun r ↦ E r x t) p + deriv (fun r ↦ H r x t) p) • (sourceMatrix N *ᵥ m p x t)
  have hlam3 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ lam q.2.1 q.2.2) K :=
    hlam_cont.comp continuousOn_snd fun _ hq ↦ hq.2
  have hmEq3 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ deriv mEqNext q.2.1) K :=
    hmEqNext_cont.comp (continuous_fst.comp continuous_snd).continuousOn fun _ hq ↦ hq.2.1
  have hres_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ dotProduct (lam q.2.1 q.2.2)
      (res q.1 q.2.1 q.2.2)) K :=
    continuousOn_dotProduct hlam3
      (((hm_dt_cont.add (continuousOn_mulVec_const (convectionMatrix N) hm_dx_cont)).add
        ((continuousOn_const.mul hmEq3).smul continuousOn_const)).sub
        ((hE_cont.add hH_cont).smul (continuousOn_mulVec_const (sourceMatrix N) hm_cont)))
  have hdres_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ dotProduct (lam q.2.1 q.2.2)
      (dres q.1 q.2.1 q.2.2)) K :=
    continuousOn_dotProduct hlam3
      (((hm_dt_pderiv_cont.add
          (continuousOn_mulVec_const (convectionMatrix N) hm_dx_pderiv_cont)).sub
        ((hE_cont.add hH_cont).smul
          (continuousOn_mulVec_const (sourceMatrix N) hm_pderiv_cont))).sub
        ((hE_pderiv_cont.add hH_pderiv_cont).smul
          (continuousOn_mulVec_const (sourceMatrix N) hm_cont)))
  have hres_deriv : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε,
      HasDerivAt (fun r ↦ dotProduct (lam x t) (res r x t))
        (dotProduct (lam x t) (dres p x t)) p := fun x hx t ht p hp ↦ by
    have hq : (p, x, t) ∈ K := ⟨hp, hx, ht⟩
    have hdt_i : ∀ i : Fin (N + 1), HasDerivAt (fun r ↦ deriv (fun s ↦ m r x s i) t)
        (deriv (fun r ↦ deriv (fun s ↦ m r x s i) t) p) p :=
      fun i ↦ (hm_dt_pderiv (p, x, t) hq i).hasDerivAt
    have hdx_i : ∀ i : Fin (N + 1), HasDerivAt (fun r ↦ (convectionMatrix N *ᵥ
          (fun j ↦ deriv (fun y ↦ m r y t j) x)) i)
        ((convectionMatrix N *ᵥ
          (fun j ↦ deriv (fun r ↦ deriv (fun y ↦ m r y t j) x) p)) i) p := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun j _ ↦
        (hm_dx_pderiv (p, x, t) hq j).hasDerivAt.const_mul (convectionMatrix N i j)
    have hsrc_i : ∀ i : Fin (N + 1),
        HasDerivAt (fun r ↦ (E r x t + H r x t) * (sourceMatrix N *ᵥ m r x t) i)
          ((deriv (fun r ↦ E r x t) p + deriv (fun r ↦ H r x t) p) *
            (sourceMatrix N *ᵥ m p x t) i +
            (E p x t + H p x t) * (sourceMatrix N *ᵥ
              (fun j ↦ deriv (fun r ↦ m r x t j) p)) i) p := fun i ↦ by
      have hDm : HasDerivAt (fun r ↦ (sourceMatrix N *ᵥ m r x t) i)
          ((sourceMatrix N *ᵥ (fun j ↦ deriv (fun r ↦ m r x t j) p)) i) p := by
        simp only [Matrix.mulVec, dotProduct]
        exact HasDerivAt.fun_sum fun j _ ↦
          (hm_pderiv (p, x, t) hq j).hasDerivAt.const_mul (sourceMatrix N i j)
      exact ((hE_pderiv (p, x, t) hq).hasDerivAt.fun_add
        (hH_pderiv (p, x, t) hq).hasDerivAt).mul hDm
    have hcomp : ∀ i : Fin (N + 1),
        HasDerivAt (fun r ↦ lam x t i * res r x t i) (lam x t i * dres p x t i) p := fun i ↦ by
      have h1 := ((hdt_i i).fun_add (hdx_i i)).add_const
        (((Real.sqrt ((N : ℝ) + 1) * deriv mEqNext x) •
          Pi.single ⟨N, Nat.lt_succ_self N⟩ (1 : ℝ)) i)
      have hres_i : HasDerivAt (fun r ↦ res r x t i) (dres p x t i) p := by
        convert h1.fun_sub (hsrc_i i) using 1
        dsimp only [dres, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact hres_i.const_mul (lam x t i)
    simpa [dotProduct] using HasDerivAt.fun_sum fun i _ ↦ hcomp i
  have hlag_deriv := hasDerivAt_double_intervalIntegral_of_continuousOn hab hT hε
    hres_cont hdres_cont hres_deriv
  let dres0 : ℝ → ℝ → Fin (N + 1) → ℝ := fun x t ↦
    (fun i : Fin (N + 1) ↦ deriv (fun s ↦ dm x s i) t) +
      convectionMatrix N *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ dm y t i) x) -
      (E p₀ x t + H p₀ x t) • (sourceMatrix N *ᵥ dm x t) -
      (dE x t + ψ x t) • (sourceMatrix N *ᵥ m p₀ x t)
  have hdres_eq : ∫ t in (0 : ℝ)..T, ∫ x in a..b, dotProduct (lam x t) (dres p₀ x t) =
      ∫ t in (0 : ℝ)..T, ∫ x in a..b, dotProduct (lam x t) (dres0 x t) :=
    intervalIntegral.integral_congr fun t ht ↦ intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hT] at ht; rw [Set.uIcc_of_le hab] at hx
      congr 1; dsimp only [dres, dres0]; ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      simp_rw [hdm_dt x hx t ht, hdm_dx x hx t ht, hdm x hx t ht, hdE x hx t ht, hψ x hx t ht]
  rw [hdres_eq] at hlag_deriv
  have htotal_deriv : HasDerivAt
      (fun p ↦ momentAugmentedLagrangian N a b T (m p) mEq mEqNext (E p) (H p) lam)
      ((∫ x in a..b, dotProduct (m p₀ x T - mEq x) (dm x T)) +
        ∫ t in (0 : ℝ)..T, ∫ x in a..b, dotProduct (lam x t) (dres0 x t)) p₀ := by
    have hfn : (fun p ↦ momentAugmentedLagrangian N a b T (m p) mEq mEqNext (E p) (H p) lam) =
        fun p ↦ momentControlObjective N (Set.Icc a b) (fun x ↦ m p x T) mEq +
          ∫ t in (0 : ℝ)..T, ∫ x in a..b, dotProduct (lam x t) (res p x t) :=
      funext fun p ↦ momentAugmentedLagrangian_def N a b T (m p) mEq mEqNext (E p) (H p) lam
    rw [hfn]; exact hobj_sum.add hlag_deriv
  have hmk0_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (p₀, q)) S :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hmk0_mem : Set.MapsTo (fun q : ℝ × ℝ ↦ (p₀, q)) S K :=
    fun _ hq ↦ ⟨Metric.mem_closedBall_self hε.le, hq⟩
  have hdm_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dm q.1 q.2) S :=
    (hm_pderiv_cont.comp hmk0_cont hmk0_mem).congr
      fun q hq ↦ by ext i; exact (hdm q.1 hq.1 q.2 hq.2 i).symm
  have hdm_dt_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun s ↦ dm q.1 s i) q.2) S :=
    (hm_dt_pderiv_cont.comp hmk0_cont hmk0_mem).congr
      fun q hq ↦ by ext i; exact (hdm_dt q.1 hq.1 q.2 hq.2 i).symm
  have hdm_dx_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ fun i : Fin (N + 1) ↦ deriv (fun y ↦ dm y q.2 i) q.1) S :=
    (hm_dx_pderiv_cont.comp hmk0_cont hmk0_mem).congr
      fun q hq ↦ by ext i; exact (hdm_dx q.1 hq.1 q.2 hq.2 i).symm
  have hdE_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dE q.1 q.2) S :=
    (hE_pderiv_cont.comp hmk0_cont hmk0_mem).congr
      fun q hq ↦ (hdE q.1 hq.1 q.2 hq.2).symm
  have hψ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2) S :=
    (hH_pderiv_cont.comp hmk0_cont hmk0_mem).congr
      fun q hq ↦ (hψ q.1 hq.1 q.2 hq.2).symm
  have hm0_cont : ContinuousOn (fun q : ℝ × ℝ ↦ m p₀ q.1 q.2) S :=
    hm_cont.comp hmk0_cont hmk0_mem
  have outer_int : ∀ (g : ℝ → ℝ → ℝ), ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) S →
      IntervalIntegrable (fun t ↦ ∫ x in a..b, g x t) volume 0 T := fun _ hg ↦
    intervalIntegrable_integral_of_continuousOn hab hT hg
  have inner_int : ∀ (g : ℝ → ℝ → ℝ), ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) S →
      ∀ t ∈ Set.Icc 0 T, IntervalIntegrable (fun x ↦ g x t) volume a b := fun _ hg _ ht ↦
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩).intervalIntegrable_of_Icc hab
  let f1 : ℝ → ℝ → ℝ := fun x t ↦ dotProduct (lam x t) (fun i ↦ deriv (fun s ↦ dm x s i) t)
  let f2 : ℝ → ℝ → ℝ := fun x t ↦
    dotProduct (lam x t) (convectionMatrix N *ᵥ fun i ↦ deriv (fun y ↦ dm y t i) x)
  let f3 : ℝ → ℝ → ℝ := fun x t ↦
    dotProduct (lam x t) ((E p₀ x t + H p₀ x t) • (sourceMatrix N *ᵥ dm x t))
  let f4 : ℝ → ℝ → ℝ := fun x t ↦
    dotProduct (lam x t) ((dE x t + ψ x t) • (sourceMatrix N *ᵥ m p₀ x t))
  have hf1_cont : ContinuousOn (fun q : ℝ × ℝ ↦ f1 q.1 q.2) S :=
    continuousOn_dotProduct hlam_cont hdm_dt_cont
  have hf2_cont : ContinuousOn (fun q : ℝ × ℝ ↦ f2 q.1 q.2) S :=
    continuousOn_dotProduct hlam_cont (continuousOn_mulVec_const (convectionMatrix N) hdm_dx_cont)
  have hf3_cont : ContinuousOn (fun q : ℝ × ℝ ↦ f3 q.1 q.2) S :=
    continuousOn_dotProduct hlam_cont
      (((hE_cont.comp hmk0_cont hmk0_mem).add (hH_cont.comp hmk0_cont hmk0_mem)).smul
        (continuousOn_mulVec_const (sourceMatrix N) hdm_cont))
  have hf4_cont : ContinuousOn (fun q : ℝ × ℝ ↦ f4 q.1 q.2) S :=
    continuousOn_dotProduct hlam_cont
      ((hdE_cont.add hψ_cont).smul (continuousOn_mulVec_const (sourceMatrix N) hm0_cont))
  let g1 : ℝ → ℝ → ℝ := fun x t ↦
    dotProduct (fun i ↦ deriv (fun s ↦ lam x s i) t) (dm x t)
  have hg1_cont : ContinuousOn (fun q : ℝ × ℝ ↦ g1 q.1 q.2) S :=
    continuousOn_dotProduct hlam_dt_cont hdm_cont
  have hibp_time : ∫ t in (0 : ℝ)..T, ∫ x in a..b, f1 x t =
      (∫ x in a..b, dotProduct (lam x T) (dm x T)) -
        ∫ t in (0 : ℝ)..T, ∫ x in a..b, g1 x t := by
    have hprod1 : IntegrableOn (fun q : ℝ × ℝ ↦ f1 q.2 q.1) (Set.uIoc 0 T ×ˢ Set.uIoc a b) :=
      integrableOn_Ioc_of_continuousOn hT hab
        (hf1_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)
    have hprod2 : IntegrableOn (fun q : ℝ × ℝ ↦ g1 q.1 q.2) (Set.uIoc a b ×ˢ Set.uIoc 0 T) :=
      integrableOn_Ioc_of_continuousOn hab hT hg1_cont
    have hpt_x : ∀ x ∈ Set.uIcc a b, (∫ t in (0 : ℝ)..T, f1 x t) =
        dotProduct (lam x T) (dm x T) - ∫ t in (0 : ℝ)..T, g1 x t := fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx
      have hmkX : ContinuousOn (fun t : ℝ ↦ (x, t)) (Set.Icc 0 T) :=
        (continuous_const.prodMk continuous_id).continuousOn
      have hmemX : Set.MapsTo (fun t : ℝ ↦ (x, t)) (Set.Icc 0 T) S := fun _ ht ↦ ⟨hx, ht⟩
      have hlam_c := hlam_cont.comp hmkX hmemX
      have hdm_c := hdm_cont.comp hmkX hmemX
      have hlam_dt_c := hlam_dt_cont.comp hmkX hmemX
      have hdm_dt_c := hdm_dt_cont.comp hmkX hmemX
      have hibp_i : ∀ i : Fin (N + 1),
          ∫ t in (0 : ℝ)..T, lam x t i * deriv (fun s ↦ dm x s i) t =
            lam x T i * dm x T i -
              ∫ t in (0 : ℝ)..T, deriv (fun s ↦ lam x s i) t * dm x t i := fun i ↦ by
        have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (u := fun t ↦ lam x t i) (u' := fun t ↦ deriv (fun s ↦ lam x s i) t)
          (v := fun t ↦ dm x t i) (v' := fun t ↦ deriv (fun s ↦ dm x s i) t)
          (fun t ht ↦ (hlam_t_diff x hx t (Set.uIcc_of_le hT ▸ ht) i).hasDerivAt)
          (fun t ht ↦ (hdm_t_diff x hx t (Set.uIcc_of_le hT ▸ ht) i).hasDerivAt)
          (((continuous_apply i).comp_continuousOn hlam_dt_c).intervalIntegrable_of_Icc hT)
          (((continuous_apply i).comp_continuousOn hdm_dt_c).intervalIntegrable_of_Icc hT)
        simpa [hdm_init x hx] using h
      have hsum1 : (∫ t in (0 : ℝ)..T, f1 x t) =
          ∑ i : Fin (N + 1), ∫ t in (0 : ℝ)..T, lam x t i * deriv (fun s ↦ dm x s i) t :=
        intervalIntegral.integral_finsetSum fun i _ ↦ (((continuous_apply i).comp_continuousOn
          hlam_c).mul ((continuous_apply i).comp_continuousOn hdm_dt_c)).intervalIntegrable_of_Icc
            hT
      have hsum2 : (∫ t in (0 : ℝ)..T, g1 x t) =
          ∑ i : Fin (N + 1), ∫ t in (0 : ℝ)..T, deriv (fun s ↦ lam x s i) t * dm x t i :=
        intervalIntegral.integral_finsetSum fun i _ ↦ (((continuous_apply i).comp_continuousOn
          hlam_dt_c).mul ((continuous_apply i).comp_continuousOn hdm_c)).intervalIntegrable_of_Icc
            hT
      rw [hsum1, hsum2]; simp_rw [hibp_i, Finset.sum_sub_distrib]; rfl
    have hT_cont : ContinuousOn (fun x ↦ dotProduct (lam x T) (dm x T)) (Set.Icc a b) :=
      continuousOn_dotProduct
        (hlam_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, hT_mem⟩)
        (hdm_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, hT_mem⟩)
    have hg1_x_int : IntervalIntegrable (fun x ↦ ∫ t in (0 : ℝ)..T, g1 x t) volume a b :=
      intervalIntegrable_integral_of_continuousOn hT hab
        (hg1_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)
    have hswap1 : (∫ t in (0 : ℝ)..T, ∫ x in a..b, f1 x t) =
        ∫ x in a..b, ∫ t in (0 : ℝ)..T, f1 x t :=
      intervalIntegral_intervalIntegral_swap hprod1
    have hswap2 : (∫ x in a..b, ∫ t in (0 : ℝ)..T, g1 x t) =
        ∫ t in (0 : ℝ)..T, ∫ x in a..b, g1 x t :=
      intervalIntegral_intervalIntegral_swap hprod2
    rw [hswap1, intervalIntegral.integral_congr hpt_x,
      intervalIntegral.integral_sub (hT_cont.intervalIntegrable_of_Icc hab) hg1_x_int, hswap2]
  let g2 : ℝ → ℝ → ℝ := fun x t ↦
    dotProduct ((convectionMatrix N)ᵀ *ᵥ fun i ↦ deriv (fun y ↦ lam y t i) x) (dm x t)
  have hg2_cont : ContinuousOn (fun q : ℝ × ℝ ↦ g2 q.1 q.2) S :=
    continuousOn_dotProduct
      (continuousOn_mulVec_const (convectionMatrix N)ᵀ hlam_dx_cont) hdm_cont
  have hibp_space : ∫ t in (0 : ℝ)..T, ∫ x in a..b, f2 x t =
      -∫ t in (0 : ℝ)..T, ∫ x in a..b, g2 x t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    have hmkT : ContinuousOn (fun x : ℝ ↦ (x, t)) (Set.Icc a b) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hmemT : Set.MapsTo (fun x : ℝ ↦ (x, t)) (Set.Icc a b) S := fun _ hx ↦ ⟨hx, ht⟩
    have hlam_c := hlam_cont.comp hmkT hmemT
    have hdm_c := hdm_cont.comp hmkT hmemT
    have hlam_dx_c := hlam_dx_cont.comp hmkT hmemT
    have hdm_dx_c := hdm_dx_cont.comp hmkT hmemT
    have hpair_int1 : ∀ i j : Fin (N + 1), IntervalIntegrable
        (fun x ↦ convectionMatrix N i j * (lam x t i * deriv (fun y ↦ dm y t j) x)) volume a b :=
      fun i j ↦ (continuousOn_const.mul (((continuous_apply i).comp_continuousOn hlam_c).mul
        ((continuous_apply j).comp_continuousOn hdm_dx_c))).intervalIntegrable_of_Icc hab
    have hpair_int2 : ∀ j i : Fin (N + 1), IntervalIntegrable
        (fun x ↦ convectionMatrix N i j * (deriv (fun y ↦ lam y t i) x * dm x t j)) volume a b :=
      fun j i ↦ (continuousOn_const.mul (((continuous_apply i).comp_continuousOn hlam_dx_c).mul
        ((continuous_apply j).comp_continuousOn hdm_c))).intervalIntegrable_of_Icc hab
    have hibp_ij : ∀ i j : Fin (N + 1),
        ∫ x in a..b, lam x t i * deriv (fun y ↦ dm y t j) x =
          -∫ x in a..b, deriv (fun y ↦ lam y t i) x * dm x t j := fun i j ↦ by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun x ↦ lam x t i) (u' := fun x ↦ deriv (fun y ↦ lam y t i) x)
        (v := fun x ↦ dm x t j) (v' := fun x ↦ deriv (fun y ↦ dm y t j) x)
        (fun x hx ↦ (hlam_x_diff x (Set.uIcc_of_le hab ▸ hx) t ht i).hasDerivAt)
        (fun x hx ↦ (hdm_x_diff x (Set.uIcc_of_le hab ▸ hx) t ht j).hasDerivAt)
        (((continuous_apply i).comp_continuousOn hlam_dx_c).intervalIntegrable_of_Icc hab)
        (((continuous_apply j).comp_continuousOn hdm_dx_c).intervalIntegrable_of_Icc hab)
      rwa [hlam_per t ht, hdm_per t ht, sub_self, zero_sub] at h
    have hlhs : ∫ x in a..b, f2 x t =
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), convectionMatrix N i j *
          ∫ x in a..b, lam x t i * deriv (fun y ↦ dm y t j) x := by
      have hf2_eq : (fun x ↦ f2 x t) = fun x ↦ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          convectionMatrix N i j * (lam x t i * deriv (fun y ↦ dm y t j) x) := by
        ext x; simp only [f2, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hf2_eq, intervalIntegral.integral_finsetSum fun i _ ↦
        intervalIntegrable_finsetSum_apply Finset.univ fun j _ ↦ hpair_int1 i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ hpair_int1 i j]
      exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
    have hrhs : ∫ x in a..b, g2 x t =
        ∑ j : Fin (N + 1), ∑ i : Fin (N + 1), convectionMatrix N i j *
          ∫ x in a..b, deriv (fun y ↦ lam y t i) x * dm x t j := by
      have hg2_eq : (fun x ↦ g2 x t) = fun x ↦ ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
          convectionMatrix N i j * (deriv (fun y ↦ lam y t i) x * dm x t j) := by
        ext x; simp only [g2, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hg2_eq, intervalIntegral.integral_finsetSum fun j _ ↦
        intervalIntegrable_finsetSum_apply Finset.univ fun i _ ↦ hpair_int2 j i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun i _ ↦ hpair_int2 j i]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hlhs, hrhs]; simp_rw [hibp_ij, mul_neg, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  let g3 : ℝ → ℝ → ℝ := fun x t ↦
    dotProduct ((E p₀ x t + H p₀ x t) • ((sourceMatrix N)ᵀ *ᵥ lam x t)) (dm x t)
  have hf3_eq_g3 : ∀ x t : ℝ, f3 x t = g3 x t := fun x t ↦ by
    simp only [f3, g3, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hg3_cont : ContinuousOn (fun q : ℝ × ℝ ↦ g3 q.1 q.2) S :=
    hf3_cont.congr fun q _ ↦ (hf3_eq_g3 q.1 q.2).symm
  have hsplit_inner : ∀ t ∈ Set.Icc 0 T,
      ∫ x in a..b, dotProduct (lam x t) (dres0 x t) =
        (∫ x in a..b, f1 x t) + (∫ x in a..b, f2 x t) -
          (∫ x in a..b, f3 x t) - (∫ x in a..b, f4 x t) := fun t ht ↦ by
    have hpt : (fun x ↦ dotProduct (lam x t) (dres0 x t)) =
        fun x ↦ (f1 x t + f2 x t - f3 x t) - f4 x t := by
      ext x; simp only [dres0, f1, f2, f3, f4, dotProduct_sub, dotProduct_add]
    have i1 := inner_int f1 hf1_cont t ht; have i2 := inner_int f2 hf2_cont t ht
    have i3 := inner_int f3 hf3_cont t ht; have i4 := inner_int f4 hf4_cont t ht
    rw [hpt, intervalIntegral.integral_sub ((i1.add i2).sub i3) i4,
      intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
  have hsplit_outer :
      (∫ t in (0 : ℝ)..T, ∫ x in a..b, dotProduct (lam x t) (dres0 x t)) =
        (∫ t in (0 : ℝ)..T, ∫ x in a..b, f1 x t) + (∫ t in (0 : ℝ)..T, ∫ x in a..b, f2 x t) -
          (∫ t in (0 : ℝ)..T, ∫ x in a..b, f3 x t) - (∫ t in (0 : ℝ)..T, ∫ x in a..b, f4 x t) := by
    have o1 := outer_int f1 hf1_cont; have o2 := outer_int f2 hf2_cont
    have o3 := outer_int f3 hf3_cont; have o4 := outer_int f4 hf4_cont
    rw [intervalIntegral.integral_congr fun t ht ↦ hsplit_inner t (Set.uIcc_of_le hT ▸ ht),
      intervalIntegral.integral_sub ((o1.add o2).sub o3) o4,
      intervalIntegral.integral_sub (o1.add o2) o3, intervalIntegral.integral_add o1 o2]
  have hcomb_obj :
      (∫ x in a..b, dotProduct (m p₀ x T - mEq x) (dm x T)) +
          (∫ x in a..b, dotProduct (lam x T) (dm x T)) =
        ∫ x in a..b, dotProduct (m p₀ x T - mEq x + lam x T) (dm x T) := by
    have hmkT : ContinuousOn (fun x : ℝ ↦ (x, T)) (Set.Icc a b) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hmemT : Set.MapsTo (fun x : ℝ ↦ (x, T)) (Set.Icc a b) S := fun _ hx ↦ ⟨hx, hT_mem⟩
    have hc1 : ContinuousOn (fun x ↦ dotProduct (m p₀ x T - mEq x) (dm x T)) (Set.Icc a b) :=
      continuousOn_dotProduct ((hm0_cont.comp hmkT hmemT).sub hmEq_cont)
        (hdm_cont.comp hmkT hmemT)
    have hc2 : ContinuousOn (fun x ↦ dotProduct (lam x T) (dm x T)) (Set.Icc a b) :=
      continuousOn_dotProduct (hlam_cont.comp hmkT hmemT) (hdm_cont.comp hmkT hmemT)
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hab)
      (hc2.intervalIntegrable_of_Icc hab)]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [add_dotProduct]
  have hcomb_adj :
      (∫ t in (0 : ℝ)..T, ∫ x in a..b, g1 x t) + (∫ t in (0 : ℝ)..T, ∫ x in a..b, g2 x t) +
          (∫ t in (0 : ℝ)..T, ∫ x in a..b, g3 x t) =
        ∫ t in (0 : ℝ)..T, ∫ x in a..b,
          dotProduct
            ((fun i : Fin (N + 1) ↦ deriv (fun s ↦ lam x s i) t) +
              (convectionMatrix N)ᵀ *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ lam y t i) x) +
              (E p₀ x t + H p₀ x t) • ((sourceMatrix N)ᵀ *ᵥ lam x t))
            (dm x t) := by
    have o1 := outer_int g1 hg1_cont; have o2 := outer_int g2 hg2_cont
    have o3 := outer_int g3 hg3_cont
    rw [← intervalIntegral.integral_add o1 o2, ← intervalIntegral.integral_add (o1.add o2) o3]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    have i1 := inner_int g1 hg1_cont t ht; have i2 := inner_int g2 hg2_cont t ht
    have i3 := inner_int g3 hg3_cont t ht
    rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [g1, g2, g3, add_dotProduct]
  have hfinal_eq :
      (∫ x in a..b, dotProduct (m p₀ x T - mEq x) (dm x T)) +
          ∫ t in (0 : ℝ)..T, ∫ x in a..b, dotProduct (lam x t) (dres0 x t) =
        (∫ x in a..b, dotProduct (m p₀ x T - mEq x + lam x T) (dm x T)) -
          (∫ t in (0 : ℝ)..T, ∫ x in a..b,
            dotProduct
              ((fun i : Fin (N + 1) ↦ deriv (fun s ↦ lam x s i) t) +
                (convectionMatrix N)ᵀ *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ lam y t i) x) +
                (E p₀ x t + H p₀ x t) • ((sourceMatrix N)ᵀ *ᵥ lam x t))
              (dm x t)) -
          ∫ t in (0 : ℝ)..T, ∫ x in a..b, f4 x t := by
    have hf3_int_eq : (∫ t in (0 : ℝ)..T, ∫ x in a..b, f3 x t) =
        ∫ t in (0 : ℝ)..T, ∫ x in a..b, g3 x t :=
      intervalIntegral.integral_congr fun _ _ ↦
        intervalIntegral.integral_congr fun _ _ ↦ hf3_eq_g3 _ _
    rw [hsplit_outer, hibp_time, hibp_space, hf3_int_eq]; linarith [hcomb_obj, hcomb_adj]
  rwa [hfinal_eq] at htotal_deriv

end Papers.arxiv_2508_18412
