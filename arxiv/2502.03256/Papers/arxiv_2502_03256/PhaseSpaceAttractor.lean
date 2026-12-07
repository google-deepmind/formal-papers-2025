module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Tapan Saha, Subenoy Chakraborty, "Matter Creation Cosmologies and Accelerated Expansion",
   arXiv:2502.03256 (v2), https://arxiv.org/abs/2502.03256v2, DOI:
   https://doi.org/10.1007/s10714-025-03499-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03256.PhaseSpaceCore

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Critical-Line Lyapunov Stability and Global Logistic Attraction Tools

Non-hyperbolic critical-line Lyapunov stability and global perturbed-logistic convergence theorems
for two-fluid matter creation cosmologies (`arXiv:2502.03256v2`).

## Main declarations

* `isLyapunovStable_center_x`, `isLyapunovStable_center_z`: Lyapunov stability for attracting
  non-hyperbolic critical lines and degenerate boundary equilibria.
* `tendsto_zero_of_hasDerivWithinAt_le_neg_mul_add_tendsto_zero`: linear contraction with decaying
  forcing.
* `tendsto_one_of_logistic_ge`, `tendsto_zero_of_logistic_le`,
  `tendsto_one_of_logistic_affine_ge`, `tendsto_zero_of_logistic_affine_le`,
  `tendsto_target_of_logistic_affine`: global convergence tools on `(0, 1)` and `[0, 1]`.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`), Section 3 and Appendix A.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Metric Set Topology

private lemma hasDerivWithinAt_fst_Ici_attr {f : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {x₀ : ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsLocalForwardODESol f Ω x₀ T γ)
    {s : ℝ} (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (fun u ↦ (γ u).1) (f (γ s)).1 (Ici s) s :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hγ.hasDerivWithinAt_Ici hs)

private lemma hasDerivWithinAt_snd_Ici_attr {f : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {x₀ : ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsLocalForwardODESol f Ω x₀ T γ)
    {s : ℝ} (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (fun u ↦ (γ u).2) (f (γ s)).2 (Ici s) s :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hγ.hasDerivWithinAt_Ici hs)

private theorem tendsto_add_shift_iff {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (T₀ : ℝ) {L : α} : Tendsto (fun t ↦ f (t + T₀)) atTop (𝓝 L) ↔ Tendsto f atTop (𝓝 L) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩
  have heq : f = fun t ↦ f ((t - T₀) + T₀) := by funext t; simp [sub_add_cancel]
  rw [heq]
  exact h.comp (tendsto_id.atTop_add tendsto_const_nhds)

/-! ### 1. Non-Hyperbolic Critical-Line Lyapunov Stability -/

theorem isLyapunovStable_center_x {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {r₀ c₁ C : ℝ}
    (hf₀ : f p₀ = 0) (hr₀ : 0 < r₀) (hc₁ : 0 < c₁) (hC : 0 ≤ C)
    (hcenter : ∀ p ∈ closedBall p₀ r₀,
      (∃ gx : ℝ, (f p).1 = -(p.1 - p₀.1) * gx ∧ c₁ ≤ gx) ∧ |(f p).2| ≤ C * |p.1 - p₀.1|) :
    ODE.IsLyapunovStable f p₀ := by
  rw [ODE.isLyapunovStable_iff]
  refine ⟨hf₀, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min ε r₀
  have hε'_pos : 0 < ε' := lt_min hε hr₀
  have hε'_le : ε' ≤ r₀ := min_le_right _ _
  let K : ℝ := C / c₁ + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := ε' / (K + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_eps : δ < ε' := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨δ, hδ_pos, fun T hT γ hγ h0 t ht ↦ ?_⟩
  by_contra hnot
  rw [not_lt] at hnot
  let S : Set ℝ := {s ∈ Icc 0 T | ε' ≤ ‖γ s - p₀‖}
  have hS_closed : IsClosed S :=
    ((hγ.continuousOn.sub continuousOn_const).norm).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf S
  have hε'_le_eps : ε' ≤ ε := min_le_left _ _
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ht, hε'_le_eps.trans hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have h0_lt_eps : ‖γ 0 - p₀‖ < ε' := h0.trans hδ_lt_eps
  have htstar_pos : 0 < tstar :=
    lt_of_le_of_ne hmem.1.1 fun h ↦ by rw [← h] at hmem; linarith [hmem.2]
  have hsub_cb : ∀ s ∈ Icc 0 tstar, γ s ∈ closedBall p₀ r₀ := fun s hs ↦ by
    rcases hs.2.lt_or_eq with hlt | rfl
    · have hlt_eps : ‖γ s - p₀‖ < ε' := by
        by_contra hge
        rw [not_lt] at hge
        exact (not_le_of_gt hlt) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
          ⟨⟨hs.1, hs.2.trans hmem.1.2⟩, hge⟩)
      exact mem_closedBall_iff_norm.mpr (hlt_eps.le.trans hε'_le)
    · have hcont : ContinuousWithinAt (fun u ↦ ‖γ u - p₀‖) (Ico 0 tstar) tstar :=
        ((hγ.continuousOn tstar hmem.1).sub continuousWithinAt_const).norm.mono
          fun _ hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]
        infer_instance
      have hle_eps : ‖γ tstar - p₀‖ ≤ ε' := le_of_tendsto hcont
        (eventually_nhdsWithin_of_forall fun s hs ↦ by
          by_contra hgt
          exact (not_le_of_gt hs.2)
            (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, (not_le.mp hgt).le⟩))
      exact mem_closedBall_iff_norm.mpr (hle_eps.trans hε'_le)
  have hu_cont : ContinuousOn (fun s ↦ ((γ s).1 - p₀.1) ^ 2) (Icc 0 tstar) :=
    ((continuous_fst.comp_continuousOn (hγ.continuousOn.mono
      (Icc_subset_Icc_right hmem.1.2))).sub continuousOn_const).pow 2
  have hu_deriv : ∀ s ∈ Ico 0 tstar, HasDerivWithinAt (fun u ↦ ((γ u).1 - p₀.1) ^ 2)
      (2 * ((γ s).1 - p₀.1) * (f (γ s)).1) (Ici s) s := fun s hs ↦ by
    have hd := (hasDerivWithinAt_fst_Ici_attr hγ ⟨hs.1, hs.2.trans_le hmem.1.2⟩).sub_const p₀.1
    simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring)
  have hu_bound : ∀ s ∈ Icc 0 tstar,
      ((γ s).1 - p₀.1) ^ 2 ≤ ((γ 0).1 - p₀.1) ^ 2 * Real.exp (-(2 * c₁) * s) := fun s hs ↦ by
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun u ↦ ((γ u).1 - p₀.1) ^ 2)
      (V' := fun u ↦ 2 * ((γ u).1 - p₀.1) * (f (γ u)).1) (a := 0) (b := tstar) (lam := 2 * c₁)
      hu_cont hu_deriv (fun r hr ↦ by
        obtain ⟨⟨gx, hfx, hgx⟩, _⟩ := hcenter (γ r) (hsub_cb r (Ico_subset_Icc_self hr))
        rw [hfx, show 2 * ((γ r).1 - p₀.1) * (-((γ r).1 - p₀.1) * gx) =
            -(2 * gx) * ((γ r).1 - p₀.1) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hs
    simpa only [sub_zero, neg_mul] using hgron
  have hx_bound : ∀ s ∈ Icc 0 tstar,
      |(γ s).1 - p₀.1| ≤ |(γ 0).1 - p₀.1| * Real.exp (-c₁ * s) := fun s hs ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsq := hu_bound s hs
    rw [mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul]
    simpa [mul_comm, mul_assoc, mul_left_comm] using hsq
  let A : ℝ := |(γ 0).1 - p₀.1|
  have hz_cont : ContinuousOn (fun s ↦ (γ s).2) (Icc 0 tstar) :=
    continuous_snd.comp_continuousOn (hγ.continuousOn.mono (Icc_subset_Icc_right hmem.1.2))
  have hexp_cont : ContinuousOn (fun u ↦ (C / c₁) * A * (Real.exp (-c₁ * u) - 1)) (Icc 0 tstar) :=
    (continuousOn_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.sub continuousOn_const))
  have hexp_deriv : ∀ s : ℝ, HasDerivWithinAt (fun u ↦ (C / c₁) * A * (Real.exp (-c₁ * u) - 1))
      (-(C * A * Real.exp (-c₁ * s))) (Ici s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ Real.exp (-c₁ * u)) (Real.exp (-c₁ * s) * (-c₁)) s :=
      (((hasDerivAt_id' s).const_mul (-c₁)).exp).congr_deriv (by ring)
    refine (((h1.sub_const 1).const_mul ((C / c₁) * A)).congr_deriv ?_).hasDerivWithinAt
    field_simp [hc₁.ne']
  have hphi_pos : (γ tstar).2 - (γ 0).2 + (C / c₁) * A * (Real.exp (-c₁ * tstar) - 1) ≤ 0 := by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun u ↦ (γ u).2 - (γ 0).2 + (C / c₁) * A * (Real.exp (-c₁ * u) - 1))
      (V' := fun u ↦ (f (γ u)).2 + (-(C * A * Real.exp (-c₁ * u)))) (a := 0) (b := tstar) (lam := 0)
      ((hz_cont.sub continuousOn_const).add hexp_cont)
      (fun s hs ↦ ((hasDerivWithinAt_snd_Ici_attr hγ ⟨hs.1, hs.2.trans_le hmem.1.2⟩).sub_const
        (γ 0).2).add (hexp_deriv s))
      (fun s hs ↦ by
        obtain ⟨_, hfz⟩ := hcenter (γ s) (hsub_cb s (Ico_subset_Icc_self hs))
        have habs : (f (γ s)).2 ≤ C * |(γ s).1 - p₀.1| := (le_abs_self _).trans hfz
        have hbx : C * |(γ s).1 - p₀.1| ≤ C * (A * Real.exp (-c₁ * s)) :=
          mul_le_mul_of_nonneg_left (hx_bound s (Ico_subset_Icc_self hs)) hC
        simp only [neg_zero, zero_mul]
        linarith)
      ⟨htstar_pos.le, le_rfl⟩
    simpa using hle
  have hphi_neg : -((γ tstar).2 - (γ 0).2) + (C / c₁) * A * (Real.exp (-c₁ * tstar) - 1) ≤ 0 := by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun u ↦ -((γ u).2 - (γ 0).2) + (C / c₁) * A * (Real.exp (-c₁ * u) - 1))
      (V' := fun u ↦ -(f (γ u)).2 + (-(C * A * Real.exp (-c₁ * u))))
      (a := 0) (b := tstar) (lam := 0)
      (((hz_cont.sub continuousOn_const).neg).add hexp_cont)
      (fun s hs ↦ ((hasDerivWithinAt_snd_Ici_attr hγ ⟨hs.1, hs.2.trans_le hmem.1.2⟩).sub_const
        (γ 0).2).neg.add (hexp_deriv s))
      (fun s hs ↦ by
        obtain ⟨_, hfz⟩ := hcenter (γ s) (hsub_cb s (Ico_subset_Icc_self hs))
        have habs : -(f (γ s)).2 ≤ C * |(γ s).1 - p₀.1| := (neg_le_abs _).trans hfz
        have hbx : C * |(γ s).1 - p₀.1| ≤ C * (A * Real.exp (-c₁ * s)) :=
          mul_le_mul_of_nonneg_left (hx_bound s (Ico_subset_Icc_self hs)) hC
        simp only [neg_zero, zero_mul]
        linarith)
      ⟨htstar_pos.le, le_rfl⟩
    simpa using hle
  have hz_diff : |(γ tstar).2 - (γ 0).2| ≤ (C / c₁) * A := by
    have hexp_pos : 0 ≤ Real.exp (-c₁ * tstar) := (Real.exp_pos _).le
    have hterm : (C / c₁) * A * (1 - Real.exp (-c₁ * tstar)) ≤ (C / c₁) * A := by
      nlinarith [show 0 ≤ (C / c₁) * A by positivity]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1_lt : |(γ tstar).1 - p₀.1| < ε' := by
    have hexp_le : Real.exp (-c₁ * tstar) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hA_lt : A < δ := (le_max_left _ _).trans_lt h0
    have h1 := hx_bound tstar ⟨htstar_pos.le, le_rfl⟩
    calc |(γ tstar).1 - p₀.1| ≤ A * Real.exp (-c₁ * tstar) := h1
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
      _ = A := mul_one _
      _ < δ := hA_lt
      _ < ε' := hδ_lt_eps
  have h2_lt : |(γ tstar).2 - p₀.2| < ε' := by
    have hA_lt : A < δ := (le_max_left _ _).trans_lt h0
    have hB_lt : |(γ 0).2 - p₀.2| < δ := (le_max_right _ _).trans_lt h0
    have htri : |(γ tstar).2 - p₀.2| ≤ |(γ tstar).2 - (γ 0).2| + |(γ 0).2 - p₀.2| := by
      simpa [sub_add_sub_cancel] using abs_add_le ((γ tstar).2 - (γ 0).2) ((γ 0).2 - p₀.2)
    have hbound : |(γ tstar).2 - p₀.2| < (C / c₁ + 1) * δ := by
      calc |(γ tstar).2 - p₀.2| ≤ (C / c₁) * A + |(γ 0).2 - p₀.2| := by linarith
        _ < (C / c₁) * δ + δ := by
            have hc_nn : 0 ≤ C / c₁ := div_nonneg hC hc₁.le
            nlinarith [mul_le_mul_of_nonneg_left hA_lt.le hc_nn]
        _ = (C / c₁ + 1) * δ := by ring
    have hKδ : K * δ < ε' := by
      dsimp [K, δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact hbound.trans hKδ
  have hnorm_lt : ‖γ tstar - p₀‖ < ε' := max_lt h1_lt h2_lt
  linarith [hmem.2]

theorem isLyapunovStable_center_z {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {r₀ c₁ C : ℝ}
    (hf₀ : f p₀ = 0) (hr₀ : 0 < r₀) (hc₁ : 0 < c₁) (hC : 0 ≤ C)
    (hcenter : ∀ p ∈ closedBall p₀ r₀,
      (∃ gz : ℝ, (f p).2 = -(p.2 - p₀.2) * gz ∧ c₁ ≤ gz) ∧ |(f p).1| ≤ C * |p.2 - p₀.2|) :
    ODE.IsLyapunovStable f p₀ := by
  let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ e (f (e.symm p))
  have hstab : ODE.IsLyapunovStable g (e p₀) := by
    refine isLyapunovStable_center_x (f := g) (p₀ := e p₀) (r₀ := r₀) (c₁ := c₁) (C := C)
      (by simp [g, e, hf₀]) hr₀ hc₁ hC fun p hp ↦ ?_
    have hp' : e.symm p ∈ closedBall p₀ r₀ := by
      simpa [e, mem_closedBall, Prod.dist_eq, max_comm] using hp
    simpa [g, e] using hcenter (e.symm p) hp'
  simpa [g] using (ODE.isLyapunovStable_conj_iff e f p₀).mp hstab

/-! ### 2. Logistic and Perturbed-Logistic Convergence Tools -/

theorem tendsto_zero_of_hasDerivWithinAt_le_neg_mul_add_tendsto_zero {V V' e : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hV_nn : ∀ t ≥ 0, 0 ≤ V t) (hV_cont : ContinuousOn V (Ici 0))
    (hVd : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici t) t)
    (hle : ∀ t ≥ 0, V' t ≤ -μ * V t + e t) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto V atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp he (μ * ε / 2) (by positivity)
  let a : ℝ := max N₀ 0
  have ha_nn : 0 ≤ a := le_max_right _ _
  have hc : ∀ s ∈ Ici a, V' s ≤ -μ * V s + (μ * ε / 2) := fun s hs ↦ by
    have hs0 : 0 ≤ s := ha_nn.trans hs
    have hes : e s ≤ μ * ε / 2 := by
      have hdist := hN₀ s ((le_max_left _ _).trans hs)
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans hdist.le
    linarith [hle s hs0]
  have hdec : Tendsto (fun t : ℝ ↦ V a * Real.exp (-μ * (t - a))) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ ↦ -μ * (t - a)) atTop atBot := by
      rw [tendsto_atBot]
      intro M
      filter_upwards [eventually_ge_atTop (a - M / μ)] with t ht
      have := mul_le_mul_of_nonneg_left ht hμ.le
      rw [mul_sub, mul_div_cancel₀ _ hμ.ne'] at this
      linarith
    have hprod : Tendsto (fun t : ℝ ↦ V a * Real.exp (-μ * (t - a))) atTop (𝓝 (V a * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hcomp)
    simpa only [mul_zero] using hprod
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdec (ε / 2) (half_pos hε)
  refine ⟨max a N₁, fun t ht ↦ ?_⟩
  have hta : a ≤ t := (le_max_left _ _).trans ht
  have ht1 : N₁ ≤ t := (le_max_right _ _).trans ht
  have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le hμ
    (hV_cont.mono (Ici_subset_Ici.mpr ha_nn))
    (fun s hs ↦ hVd s (ha_nn.trans hs)) hc hta
  have hexp_lt : V a * Real.exp (-μ * (t - a)) < ε / 2 := by
    have hd := hN₁ t ht1
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hcm_le : (μ * ε / 2 / μ) * (1 - Real.exp (-μ * (t - a))) ≤ ε / 2 := by
    have hr : μ * ε / 2 / μ = ε / 2 := by field_simp [hμ.ne']
    rw [hr]
    nlinarith [Real.exp_pos (-μ * (t - a))]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hV_nn t (ha_nn.trans hta))]
  linarith

theorem tendsto_one_of_logistic_ge {y y' : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hy0 : 0 < y 0) (hy_mem : ∀ t ≥ 0, y t ∈ Icc (0 : ℝ) 1)
    (hy_cont : ContinuousOn y (Ici 0))
    (hyd : ∀ t ≥ 0, HasDerivWithinAt y (y' t) (Ici t) t)
    (hge : ∀ t ≥ 0, c * y t * (1 - y t) ≤ y' t) :
    Tendsto y atTop (𝓝 1) := by
  have hy_mono : ∀ t ≥ 0, y 0 ≤ y t := by
    have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (y := fun t ↦ -y t)
      (y' := fun t ↦ -y' t) (B := -y 0) hy_cont.neg
      (fun s hs ↦ (hyd s hs).neg) le_rfl fun s hs _ ↦ by
        obtain ⟨hs0, hs1⟩ := hy_mem s hs
        have hnn : 0 ≤ c * y s * (1 - y s) := mul_nonneg (mul_nonneg hc.le hs0) (by linarith)
        linarith [hge s hs]
    intro t ht
    have h1 : -y t ≤ -y 0 := hle t ht
    linarith
  have hy_pos : ∀ t ≥ 0, 0 < y t := fun t ht ↦ hy0.trans_le (hy_mono t ht)
  let u : ℝ → ℝ := fun t ↦ (1 - y t) / y t
  have hu_cont : ContinuousOn u (Ici 0) :=
    (continuousOn_const.sub hy_cont).div hy_cont fun t ht ↦ (hy_pos t ht).ne'
  have hu_deriv : ∀ t ≥ 0, HasDerivWithinAt u (-y' t / y t ^ 2) (Ici t) t := fun t ht ↦ by
    have hd := (hasDerivWithinAt_const t (Ici t) (1 : ℝ)).fun_div (hyd t ht) (hy_pos t ht).ne'
    have hd' : HasDerivWithinAt (fun s ↦ 1 / y s - 1) (-y' t / y t ^ 2) (Ici t) t := by
      refine (hd.sub_const 1).congr_deriv ?_
      simp
    refine hd'.congr (fun s hs ↦ ?_) ?_
    · have hys : y s ≠ 0 := (hy_pos s (ht.trans hs)).ne'
      dsimp [u]
      field_simp [hys]
    · have hyt : y t ≠ 0 := (hy_pos t ht).ne'
      dsimp [u]
      field_simp [hyt]
  have hu_exp : ∀ t ≥ 0, u t ≤ u 0 * Real.exp (-c * t) := fun t ht ↦ by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hu_cont hu_deriv (lam := c)
      (fun s hs ↦ by
        have hys : 0 < y s := hy_pos s hs
        have hsq : 0 < y s ^ 2 := sq_pos_of_pos hys
        rw [show -c * u s = (-c * y s * (1 - y s)) / y s ^ 2 by
          dsimp [u]; field_simp [hys.ne']]
        exact div_le_div_of_nonneg_right (by linarith [hge s hs]) hsq.le) ht
    simpa only [sub_zero] using hle
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun t ↦ u 0 * Real.exp (-c * t)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      simpa only [mul_zero] using tendsto_const_nhds.mul hexp0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact div_nonneg (by linarith [(hy_mem t ht).2]) (hy_pos t ht).le)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact hu_exp t ht)
  have h1y_lim : Tendsto (fun t ↦ 1 - y t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_lim
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          linarith [(hy_mem t ht).2])
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have h1 : 0 ≤ 1 - y t := by linarith [(hy_mem t ht).2]
          have hys1 : y t ≤ 1 := (hy_mem t ht).2
          have hdiv : 1 - y t ≤ (1 - y t) / y t := by
            rw [le_div_iff₀ (hy_pos t ht)]
            nlinarith
          exact hdiv)
  have hsub : Tendsto (fun t ↦ 1 - (1 - y t)) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h1y_lim
  simpa using hsub

theorem tendsto_zero_of_logistic_le {y y' : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hy0 : y 0 < 1) (hy_mem : ∀ t ≥ 0, y t ∈ Icc (0 : ℝ) 1)
    (hy_cont : ContinuousOn y (Ici 0))
    (hyd : ∀ t ≥ 0, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ≥ 0, y' t ≤ -c * y t * (1 - y t)) :
    Tendsto y atTop (𝓝 0) := by
  have h1 : Tendsto (fun t ↦ 1 - y t) atTop (𝓝 1) := by
    refine tendsto_one_of_logistic_ge hc (by linarith)
      (fun t ht ↦ ⟨by linarith [(hy_mem t ht).2], by linarith [(hy_mem t ht).1]⟩)
      (continuousOn_const.sub hy_cont) (fun t ht ↦ (hyd t ht).const_sub 1)
      fun t ht ↦ by
        rw [show c * (1 - y t) * (1 - (1 - y t)) = -(-c * y t * (1 - y t)) by ring]
        exact neg_le_neg (hle t ht)
  have hsub : Tendsto (fun t ↦ 1 - (1 - y t)) atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub h1
  simpa using hsub

theorem tendsto_one_of_logistic_affine_ge {y y' err : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hy_pos : ∀ t ≥ 0, 0 < y t) (hy_le : ∀ t ≥ 0, y t ≤ 1)
    (hy_cont : ContinuousOn y (Ici 0))
    (hyd : ∀ t ≥ 0, HasDerivWithinAt y (y' t) (Ici t) t)
    (hge : ∀ t ≥ 0, y t * (1 - y t) * (c + err t) ≤ y' t)
    (herr : Tendsto err atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 1) := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp herr (c / 2) (half_pos hc)
  let T₀ : ℝ := max N₀ 0
  have hT₀ : 0 ≤ T₀ := le_max_right _ _
  rw [← tendsto_add_shift_iff T₀]
  refine tendsto_one_of_logistic_ge (y' := fun t ↦ y' (t + T₀)) (half_pos hc)
    (by simpa only [zero_add] using hy_pos T₀ hT₀)
    (fun t ht ↦ ⟨(hy_pos _ (add_nonneg ht hT₀)).le, hy_le _ (add_nonneg ht hT₀)⟩)
    (hy_cont.comp (continuous_id.add continuous_const).continuousOn
      fun t ht ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp ht) hT₀))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have hmaps : MapsTo (fun u : ℝ ↦ u + T₀) (Ici t) (Ici (t + T₀)) :=
      fun u hu ↦ mem_Ici.mpr (add_le_add (mem_Ici.mp hu) le_rfl)
    exact ((hyd (t + T₀) (add_nonneg ht hT₀)).scomp t
      ((hasDerivAt_id' t).add_const T₀).hasDerivWithinAt hmaps).congr_deriv (by simp)
  · have hdist := hN₀ (t + T₀) (by linarith [le_max_left N₀ 0, show 0 ≤ t from ht])
    rw [Real.dist_eq, sub_zero] at hdist
    have herr_low : -(c / 2) ≤ err (t + T₀) := (abs_lt.mp hdist).1.le
    have hprod_nn : 0 ≤ y (t + T₀) * (1 - y (t + T₀)) :=
      mul_nonneg (hy_pos _ (add_nonneg ht hT₀)).le (by linarith [hy_le _ (add_nonneg ht hT₀)])
    calc c / 2 * y (t + T₀) * (1 - y (t + T₀))
        = y (t + T₀) * (1 - y (t + T₀)) * (c - c / 2) := by ring
      _ ≤ y (t + T₀) * (1 - y (t + T₀)) * (c + err (t + T₀)) :=
          mul_le_mul_of_nonneg_left (by linarith) hprod_nn
      _ ≤ y' (t + T₀) := hge (t + T₀) (add_nonneg ht hT₀)

theorem tendsto_zero_of_logistic_affine_le {y y' err : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hy_ge : ∀ t ≥ 0, 0 ≤ y t) (hy_lt : ∀ t ≥ 0, y t < 1)
    (hy_cont : ContinuousOn y (Ici 0))
    (hyd : ∀ t ≥ 0, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ≥ 0, y' t ≤ y t * (1 - y t) * (-c + err t))
    (herr : Tendsto err atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  have h1 : Tendsto (fun t ↦ 1 - y t) atTop (𝓝 1) := by
    refine tendsto_one_of_logistic_affine_ge hc (fun t ht ↦ by linarith [hy_lt t ht])
      (fun t ht ↦ by linarith [hy_ge t ht]) (continuousOn_const.sub hy_cont)
      (fun t ht ↦ (hyd t ht).const_sub 1)
      (fun t ht ↦ ?_) (by simpa only [neg_zero] using herr.neg)
    have h0 := hle t ht
    rw [show (1 - y t) * (1 - (1 - y t)) * (c + -err t) =
        -(y t * (1 - y t) * (-c + err t)) by ring]
    exact neg_le_neg h0
  have hsub : Tendsto (fun t ↦ 1 - (1 - y t)) atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub h1
  simpa using hsub

theorem tendsto_target_of_logistic_affine {y err : ℝ → ℝ} {zstar c : ℝ}
    (hz_pos : 0 < zstar) (hz_lt : zstar < 1) (hc : 0 < c)
    (hy_pos : ∀ t ≥ 0, 0 < y t) (hy_lt : ∀ t ≥ 0, y t < 1)
    (hy_cont : ContinuousOn y (Ici 0))
    (hyd : ∀ t ≥ 0, HasDerivWithinAt y (y t * (1 - y t) * (c * (zstar - y t) + err t)) (Ici t) t)
    (herr : Tendsto err atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 zstar) := by
  let lo : ℝ := zstar / 2
  let hi : ℝ := (1 + zstar) / 2
  have hlo_pos : 0 < lo := by positivity
  have hlo_lt : lo < zstar := by dsimp [lo]; linarith
  have hhi_gt : zstar < hi := by dsimp [hi]; linarith
  have hhi_lt : hi < 1 := by dsimp [hi]; linarith
  let η : ℝ := min (c * (zstar - lo) / 2) (c * (hi - zstar) / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp herr η hη
  let T₀ : ℝ := max N₀ 0
  have hT₀ : 0 ≤ T₀ := le_max_right _ _
  have herr_b : ∀ t ≥ T₀, |err t| < η := fun t ht ↦ by
    have hdist := hN₀ t ((le_max_left _ _).trans ht)
    rwa [Real.dist_eq, sub_zero] at hdist
  have hreach_lo : ∃ t₁ ≥ T₀, lo ≤ y t₁ := by
    by_contra hnone
    push Not at hnone
    have hdrift : ∀ t ≥ T₀, c * (zstar - lo) / 2 * y t * (1 - y t) ≤
        y t * (1 - y t) * (c * (zstar - y t) + err t) := fun t ht ↦ by
      have hyt : y t < lo := hnone t ht
      have hneg : -η ≤ err t := (abs_lt.mp (herr_b t ht)).1.le
      have hη1 : η ≤ c * (zstar - lo) / 2 := min_le_left _ _
      have hprod : 0 ≤ y t * (1 - y t) := mul_nonneg (hy_pos t (hT₀.trans ht)).le
        (by linarith [hy_lt t (hT₀.trans ht)])
      have hc_diff : c * (zstar - lo) ≤ c * (zstar - y t) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
      have hcoeff : c * (zstar - lo) / 2 ≤ c * (zstar - y t) + err t := by linarith
      calc c * (zstar - lo) / 2 * y t * (1 - y t)
          = y t * (1 - y t) * (c * (zstar - lo) / 2) := by ring
        _ ≤ y t * (1 - y t) * (c * (zstar - y t) + err t) :=
            mul_le_mul_of_nonneg_left hcoeff hprod
    have hlim1 : Tendsto (fun s ↦ y (s + T₀)) atTop (𝓝 1) :=
      tendsto_one_of_logistic_ge (by positivity) (by simpa only [zero_add] using hy_pos T₀ hT₀)
        (fun s hs ↦ ⟨(hy_pos _ (add_nonneg hs hT₀)).le, (hy_lt _ (add_nonneg hs hT₀)).le⟩)
        (hy_cont.comp (continuous_id.add continuous_const).continuousOn
          fun s hs ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp hs) hT₀))
        (fun s hs ↦ by
          have hmaps : MapsTo (fun u ↦ u + T₀) (Ici s) (Ici (s + T₀)) :=
            fun u hu ↦ mem_Ici.mpr (add_le_add (mem_Ici.mp hu) le_rfl)
          exact ((hyd (s + T₀) (add_nonneg hs hT₀)).scomp s
            ((hasDerivAt_id' s).add_const T₀).hasDerivWithinAt hmaps).congr_deriv (by simp))
        (fun s hs ↦ hdrift (s + T₀) (by linarith [show 0 ≤ s from hs]))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim1 (1 - lo) (by linarith)
    have ht1 : y (max N₁ 0 + T₀) < lo := hnone _ (by linarith [le_max_right N₁ 0])
    have hdist := hN₁ (max N₁ 0) (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  obtain ⟨t₁, ht₁, hyt₁⟩ := hreach_lo
  have hstay_lo : ∀ t ≥ t₁, lo ≤ y t := by
    have ht₁_nn : 0 ≤ t₁ := hT₀.trans ht₁
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun s ↦ -y (s + t₁))
      (y' := fun s ↦ -(y (s + t₁) * (1 - y (s + t₁)) * (c * (zstar - y (s + t₁)) + err (s + t₁))))
      (B := -lo)
      ((hy_cont.comp (continuous_id.add continuous_const).continuousOn
        fun s hs ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp hs) ht₁_nn)).neg)
      (fun s hs ↦ by
        have hmaps : MapsTo (fun u ↦ u + t₁) (Ici s) (Ici (s + t₁)) :=
          fun u hu ↦ mem_Ici.mpr (add_le_add (mem_Ici.mp hu) le_rfl)
        exact (((hyd (s + t₁) (add_nonneg (mem_Ici.mp hs) ht₁_nn)).scomp s
          ((hasDerivAt_id' s).add_const t₁).hasDerivWithinAt hmaps).congr_deriv (by simp)).neg)
      (by simpa only [zero_add, neg_le_neg_iff] using hyt₁)
      (fun s hs hgt ↦ by
        have hs0 : 0 ≤ s := mem_Ici.mp hs
        have hys : y (s + t₁) < lo := by linarith
        have hneg : -η ≤ err (s + t₁) := (abs_lt.mp (herr_b (s + t₁) (by linarith))).1.le
        have hη1 : η ≤ c * (zstar - lo) / 2 := min_le_left _ _
        have hprod : 0 ≤ y (s + t₁) * (1 - y (s + t₁)) :=
          mul_nonneg (hy_pos (s + t₁) (add_nonneg hs0 ht₁_nn)).le
            (by linarith [hy_lt (s + t₁) (add_nonneg hs0 ht₁_nn)])
        have hc_diff : c * (zstar - lo) ≤ c * (zstar - y (s + t₁)) :=
          mul_le_mul_of_nonneg_left (by linarith) hc.le
        have hcoeff : 0 ≤ c * (zstar - y (s + t₁)) + err (s + t₁) := by
          have hc0 : 0 ≤ c * (zstar - lo) / 2 := by positivity
          linarith
        exact neg_nonpos.mpr (mul_nonneg hprod hcoeff))
    intro t ht
    have h1 := hbar (t - t₁) (sub_nonneg.mpr ht)
    simp only [sub_add_cancel, neg_le_neg_iff] at h1
    exact h1
  have hreach_hi : ∃ t₂ ≥ T₀, y t₂ ≤ hi := by
    by_contra hnone
    push Not at hnone
    have hdrift : ∀ t ≥ T₀, y t * (1 - y t) * (c * (zstar - y t) + err t) ≤
        -(c * (hi - zstar) / 2) * y t * (1 - y t) := fun t ht ↦ by
      have hyt : hi < y t := hnone t ht
      have hpos : err t ≤ η := (abs_lt.mp (herr_b t ht)).2.le
      have hη2 : η ≤ c * (hi - zstar) / 2 := min_le_right _ _
      have hprod : 0 ≤ y t * (1 - y t) := mul_nonneg (hy_pos t (hT₀.trans ht)).le
        (by linarith [hy_lt t (hT₀.trans ht)])
      have hc_diff : c * (zstar - y t) ≤ c * (zstar - hi) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
      have hcoeff : c * (zstar - y t) + err t ≤ -(c * (hi - zstar) / 2) := by linarith
      calc y t * (1 - y t) * (c * (zstar - y t) + err t)
          ≤ y t * (1 - y t) * (-(c * (hi - zstar) / 2)) :=
            mul_le_mul_of_nonneg_left hcoeff hprod
        _ = -(c * (hi - zstar) / 2) * y t * (1 - y t) := by ring
    have hlim0 : Tendsto (fun s ↦ y (s + T₀)) atTop (𝓝 0) :=
      tendsto_zero_of_logistic_le (by positivity) (by simpa only [zero_add] using hy_lt T₀ hT₀)
        (fun s hs ↦ ⟨(hy_pos _ (add_nonneg hs hT₀)).le, (hy_lt _ (add_nonneg hs hT₀)).le⟩)
        (hy_cont.comp (continuous_id.add continuous_const).continuousOn
          fun s hs ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp hs) hT₀))
        (fun s hs ↦ by
          have hmaps : MapsTo (fun u ↦ u + T₀) (Ici s) (Ici (s + T₀)) :=
            fun u hu ↦ mem_Ici.mpr (add_le_add (mem_Ici.mp hu) le_rfl)
          exact ((hyd (s + T₀) (add_nonneg hs hT₀)).scomp s
            ((hasDerivAt_id' s).add_const T₀).hasDerivWithinAt hmaps).congr_deriv (by simp))
        (fun s hs ↦ hdrift (s + T₀) (by linarith [show 0 ≤ s from hs]))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim0 hi (by positivity)
    have ht2 : hi < y (max N₁ 0 + T₀) := hnone _ (by linarith [le_max_right N₁ 0])
    have hdist := hN₁ (max N₁ 0) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    linarith
  obtain ⟨t₂, ht₂, hyt₂⟩ := hreach_hi
  have hstay_hi : ∀ t ≥ t₂, y t ≤ hi := by
    have ht₂_nn : 0 ≤ t₂ := hT₀.trans ht₂
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun s ↦ y (s + t₂))
      (y' := fun s ↦ y (s + t₂) * (1 - y (s + t₂)) * (c * (zstar - y (s + t₂)) + err (s + t₂)))
      (B := hi)
      (hy_cont.comp (continuous_id.add continuous_const).continuousOn
        fun s hs ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp hs) ht₂_nn))
      (fun s hs ↦ by
        have hmaps : MapsTo (fun u ↦ u + t₂) (Ici s) (Ici (s + t₂)) :=
          fun u hu ↦ mem_Ici.mpr (add_le_add (mem_Ici.mp hu) le_rfl)
        exact ((hyd (s + t₂) (add_nonneg (mem_Ici.mp hs) ht₂_nn)).scomp s
          ((hasDerivAt_id' s).add_const t₂).hasDerivWithinAt hmaps).congr_deriv (by simp))
      (by simpa only [zero_add] using hyt₂)
      (fun s hs hgt ↦ by
        have hs0 : 0 ≤ s := mem_Ici.mp hs
        have hys : hi < y (s + t₂) := hgt
        have hpos : err (s + t₂) ≤ η := (abs_lt.mp (herr_b (s + t₂) (by linarith))).2.le
        have hη2 : η ≤ c * (hi - zstar) / 2 := min_le_right _ _
        have hprod : 0 ≤ y (s + t₂) * (1 - y (s + t₂)) :=
          mul_nonneg (hy_pos (s + t₂) (add_nonneg hs0 ht₂_nn)).le
            (by linarith [hy_lt (s + t₂) (add_nonneg hs0 ht₂_nn)])
        have hc_diff : c * (zstar - y (s + t₂)) ≤ c * (zstar - hi) :=
          mul_le_mul_of_nonneg_left (by linarith) hc.le
        have hcoeff : c * (zstar - y (s + t₂)) + err (s + t₂) ≤ 0 := by
          have hc0 : 0 ≤ c * (hi - zstar) / 2 := by positivity
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hprod hcoeff)
    intro t ht
    have h1 := hbar (t - t₂) (sub_nonneg.mpr ht)
    simpa only [sub_add_cancel] using h1
  let T₁ : ℝ := max t₁ t₂
  have hT₁_nn : 0 ≤ T₁ := (hT₀.trans ht₁).trans (le_max_left _ _)
  let m : ℝ := lo * (1 - hi)
  have hm : 0 < m := mul_pos hlo_pos (by linarith)
  have hV_lim : Tendsto (fun s ↦ (y (s + T₁) - zstar) ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivWithinAt_le_neg_mul_add_tendsto_zero
      (V' := fun s ↦ 2 * (y (s + T₁) - zstar) *
        (y (s + T₁) * (1 - y (s + T₁)) * (c * (zstar - y (s + T₁)) + err (s + T₁))))
      (e := fun s ↦ 2 * |err (s + T₁)|) (μ := 2 * c * m)
      (by positivity) (fun _ _ ↦ sq_nonneg _)
      (((hy_cont.comp ((continuous_id.add continuous_const).continuousOn :
        ContinuousOn (fun s ↦ s + T₁) (Ici 0))
        fun s hs ↦ mem_Ici.mpr (add_nonneg (mem_Ici.mp hs) hT₁_nn)).sub continuousOn_const).pow 2)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      (by
        simpa only [Function.comp_def, id_eq, abs_zero, mul_zero] using
          tendsto_const_nhds.mul (herr.comp (tendsto_id.atTop_add tendsto_const_nhds)).abs)
    · have hmaps : MapsTo (fun u ↦ u + T₁) (Ici s) (Ici (s + T₁)) :=
        fun u hu ↦ mem_Ici.mpr (add_le_add (mem_Ici.mp hu) le_rfl)
      have hd : HasDerivWithinAt (fun u ↦ y (u + T₁) - zstar)
          (y (s + T₁) * (1 - y (s + T₁)) * (c * (zstar - y (s + T₁)) + err (s + T₁)))
          (Ici s) s :=
        (((hyd (s + T₁) (add_nonneg hs hT₁_nn)).scomp s
          ((hasDerivAt_id' s).add_const T₁).hasDerivWithinAt hmaps).congr_deriv
          (by simp)).sub_const zstar
      simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring)
    · have hs0 : 0 ≤ s := hs
      have ht_lo : lo ≤ y (s + T₁) := hstay_lo _ (by linarith [le_max_left t₁ t₂])
      have ht_hi : y (s + T₁) ≤ hi := hstay_hi _ (by linarith [le_max_right t₁ t₂])
      have hm_le : m ≤ y (s + T₁) * (1 - y (s + T₁)) :=
        mul_le_mul ht_lo (by linarith) (by linarith) (by linarith)
      have hquad : -2 * c * y (s + T₁) * (1 - y (s + T₁)) * (y (s + T₁) - zstar) ^ 2 ≤
          -(2 * c * m) * (y (s + T₁) - zstar) ^ 2 := by
        have hcm : 2 * c * m ≤ 2 * c * (y (s + T₁) * (1 - y (s + T₁))) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
        calc -2 * c * y (s + T₁) * (1 - y (s + T₁)) * (y (s + T₁) - zstar) ^ 2
            = -(2 * c * (y (s + T₁) * (1 - y (s + T₁)))) * (y (s + T₁) - zstar) ^ 2 := by ring
          _ ≤ -(2 * c * m) * (y (s + T₁) - zstar) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hlin : |2 * (y (s + T₁) - zstar) * y (s + T₁) * (1 - y (s + T₁))| ≤ 2 := by
        have hy01 : 0 ≤ y (s + T₁) * (1 - y (s + T₁)) := by nlinarith
        have hprod1 : y (s + T₁) * (1 - y (s + T₁)) ≤ 1 := by nlinarith
        have hdiff1 : |y (s + T₁) - zstar| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (by linarith : 0 ≤ y (s + T₁)),
          abs_of_nonneg (by linarith : 0 ≤ 1 - y (s + T₁))]
        nlinarith [abs_nonneg (y (s + T₁) - zstar)]
      have herr_term : 2 * (y (s + T₁) - zstar) * y (s + T₁) * (1 - y (s + T₁)) * err (s + T₁) ≤
          2 * |err (s + T₁)| := by
        have h1 := le_abs_self (2 * (y (s + T₁) - zstar) * y (s + T₁) * (1 - y (s + T₁)) *
          err (s + T₁))
        rw [abs_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hlin (abs_nonneg _))
      linarith [show 2 * (y (s + T₁) - zstar) *
          (y (s + T₁) * (1 - y (s + T₁)) * (c * (zstar - y (s + T₁)) + err (s + T₁))) =
          -2 * c * y (s + T₁) * (1 - y (s + T₁)) * (y (s + T₁) - zstar) ^ 2 +
          2 * (y (s + T₁) - zstar) * y (s + T₁) * (1 - y (s + T₁)) * err (s + T₁) by ring]
  have hshift_lim : Tendsto (fun s ↦ y (s + T₁)) atTop (𝓝 zstar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (fun s ↦ Real.sqrt ((y (s + T₁) - zstar) ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hV_lim
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt
  exact (tendsto_add_shift_iff T₁).mp hshift_lim

end Papers.arxiv_2502_03256
