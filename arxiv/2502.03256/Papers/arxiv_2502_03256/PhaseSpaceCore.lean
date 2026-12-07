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

public import PaperLib.Analysis.ODE.Chetaev
public import PaperLib.Analysis.PDE.TuringInstability

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Phase Space Core Infrastructure for Two-Fluid Matter Creation Cosmologies

Reusable planar dynamical-systems tools specialized to the phase space `R = [0, 1] × [0, 1]` and
its invariant/singular subdomains across all models of Halder, de Haro, Pan, Saha, and Chakraborty
(*Matter Creation Cosmologies and Accelerated Expansion*, `arXiv:2502.03256v2`).

## Main declarations

* `unitSquare`, `interiorUnitSquare`, `rectBox`: canonical compact and open phase-space boxes.
* `locallyLipschitzOn_univ_of_contDiff`, `locallyLipschitzOn_of_contDiffOn`: smoothness-to-Lipschitz
  bridges on `ℝ × ℝ` and open subdomains.
* `nonneg_on_Icc_of_hasDerivWithinAt_mul`, `pos_on_Icc_of_hasDerivWithinAt_mul`,
  `local_unitSquare_invariant_of_factored`, `unitSquare_positivelyInvariant_of_factored`,
  `existsUnique_globalForward_unitSquare`: factored-vector-field barrier invariance and global
  well-posedness on `[0, 1]^2` and singular subdomains.
* `isLocallyAsymptoticallyStable_of_diag_neg`, `not_isLyapunovStable_of_diag_opp`,
  `not_isLyapunovStable_of_diag_pos`, `hasFDerivAt_prodMatrixCLM`:
  triangular `2 × 2` Jacobian stability and instability.
* `not_isLyapunovStableIn_chetaev_x_add`, `not_isLyapunovStableIn_chetaev_x_sub`,
  `not_isLyapunovStableIn_chetaev_z_add`, `not_isLyapunovStableIn_chetaev_z_sub`,
  `not_isLyapunovStableIn_edge_z_add`, `not_isLyapunovStableIn_edge_z_sub`,
  `not_isLyapunovStableIn_edge_x_add`, `not_isLyapunovStableIn_edge_x_sub`:
  physical-domain (`IsLyapunovStableIn`) Chetaev and edge-escape instability tools.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`), Section 3 and Appendix A.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Matrix Metric Set Topology

/-! ### 1. Phase-Space Regions -/

/-- The physical cosmological phase space `R = [0, 1]^2`. -/
def unitSquare : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

theorem unitSquare_def :
    unitSquare = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by rfl

@[simp] theorem mem_unitSquare_iff {p : ℝ × ℝ} :
    p ∈ unitSquare ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by rfl

theorem unitSquare_eq_prod : unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext ⟨x, z⟩
  simp only [mem_unitSquare_iff, mem_prod, mem_Icc]
  tauto

theorem isCompact_unitSquare : IsCompact unitSquare := by
  rw [unitSquare_eq_prod]
  exact isCompact_Icc.prod isCompact_Icc

/-- The open interior `(0, 1)^2` of the cosmological phase space. -/
def interiorUnitSquare : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1}

theorem interiorUnitSquare_def :
    interiorUnitSquare = {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1} := by rfl

@[simp] theorem mem_interiorUnitSquare_iff {p : ℝ × ℝ} :
    p ∈ interiorUnitSquare ↔ 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 := by rfl

theorem isOpen_interiorUnitSquare : IsOpen interiorUnitSquare := by
  have heq : interiorUnitSquare = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    ext ⟨x, z⟩
    simp only [mem_interiorUnitSquare_iff, mem_prod, mem_Ioo]
    tauto
  rw [heq]
  exact isOpen_Ioo.prod isOpen_Ioo

theorem interiorUnitSquare_subset_unitSquare : interiorUnitSquare ⊆ unitSquare := by
  intro ⟨x, z⟩ hx
  simp only [mem_interiorUnitSquare_iff] at hx
  exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩

/-- Closed coordinate rectangle `[xLo, xHi] × [zLo, zHi]`. -/
def rectBox (xLo xHi zLo zHi : ℝ) : Set (ℝ × ℝ) :=
  {p | xLo ≤ p.1 ∧ p.1 ≤ xHi ∧ zLo ≤ p.2 ∧ p.2 ≤ zHi}

theorem rectBox_def (xLo xHi zLo zHi : ℝ) :
    rectBox xLo xHi zLo zHi =
      {p : ℝ × ℝ | xLo ≤ p.1 ∧ p.1 ≤ xHi ∧ zLo ≤ p.2 ∧ p.2 ≤ zHi} := by rfl

@[simp] theorem mem_rectBox_iff {xLo xHi zLo zHi : ℝ} {p : ℝ × ℝ} :
    p ∈ rectBox xLo xHi zLo zHi ↔ xLo ≤ p.1 ∧ p.1 ≤ xHi ∧ zLo ≤ p.2 ∧ p.2 ≤ zHi := by rfl

theorem isCompact_rectBox (xLo xHi zLo zHi : ℝ) : IsCompact (rectBox xLo xHi zLo zHi) := by
  have heq : rectBox xLo xHi zLo zHi = Icc xLo xHi ×ˢ Icc zLo zHi := by
    ext ⟨x, z⟩
    simp only [mem_rectBox_iff, mem_prod, mem_Icc]
    tauto
  rw [heq]
  exact isCompact_Icc.prod isCompact_Icc

/-! ### 2. Smoothness, Locally Lipschitz Helpers, and Factored Barrier Invariance -/

theorem locallyLipschitzOn_univ_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 1 f) :
    LocallyLipschitzOn univ f :=
  hf.locallyLipschitz.locallyLipschitzOn

theorem locallyLipschitzOn_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) : LocallyLipschitzOn Ω f := by
  intro x hx
  have h1 : ContDiffAt ℝ 1 f x := hf.contDiffAt (hΩ.mem_nhds hx)
  obtain ⟨K, U, hU, hK⟩ := h1.exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

theorem nonneg_on_Icc_of_hasDerivWithinAt_mul {y g : ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hy : ContinuousOn y (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y s * g s) (Ici s) s) (hy0 : 0 ≤ y 0) :
    ∀ t ∈ Icc 0 T, 0 ≤ y t := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M : ℝ := max M₀ 0
  intro t ht
  by_contra hlt
  rw [not_le] at hlt
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ by subst h; linarith
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let C : Set ℝ := {s ∈ Icc 0 t | 0 ≤ y s}
  have hC_closed : IsClosed C :=
    (hy.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sSup C
  have hmem : tstar ∈ C :=
    hC_closed.csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, hy0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have htstar_lt : tstar < t :=
    lt_of_le_of_ne hmem.1.2 fun h ↦ by rw [h] at hmem; linarith [hmem.2]
  have hneg_after : ∀ s ∈ Ioc tstar t, y s < 0 := fun s hs ↦ by
    by_contra hge
    rw [not_lt] at hge
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hge⟩)
  have hy_tstar : 0 ≤ y tstar := hmem.2
  have hytstar_le : y tstar ≤ 0 := by
    have hcont : ContinuousWithinAt y (Ioc tstar t) tstar :=
      (hy tstar (hsub hmem.1)).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2.trans ht.2⟩
    have hne : (𝓝[Ioc tstar t] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT htstar_lt]
      infer_instance
    exact le_of_tendsto hcont
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg_after s hs).le)
  have hytstar_zero : y tstar = 0 := le_antisymm hytstar_le hy_tstar
  have hV_nonneg : ∀ s ∈ Ico tstar t, 0 ≤ -y s := fun s hs ↦ by
    rcases hs.1.eq_or_lt with h_eq | hgt
    · rw [← h_eq, hytstar_zero, neg_zero]
    · exact (neg_pos.mpr (hneg_after s ⟨hgt, hs.2.le⟩)).le
  have hV_le : -y t ≤ (-y tstar) * Real.exp (-(-M * (t - tstar))) := by
    refine ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -y s)
      (V' := fun s ↦ -(y s * g s)) (a := tstar) (b := t) (lam := -M)
      (hy.mono fun (_ : ℝ) (hr : _ ∈ Icc tstar t) ↦
        ⟨hmem.1.1.trans hr.1, hr.2.trans ht.2⟩).neg
      (fun s hs ↦ (hyd s ⟨hmem.1.1.trans hs.1, hs.2.trans_le ht.2⟩).neg)
      (fun s hs ↦ ?_) ⟨htstar_lt.le, le_rfl⟩
    have hg_abs : |g s| ≤ M₀ := by
      have hsT : s ∈ Icc 0 T := ⟨hmem.1.1.trans hs.1, hs.2.le.trans ht.2⟩
      simpa [Real.norm_eq_abs] using hM₀ s hsT
    have hg_le : g s ≤ M := (le_abs_self _).trans (hg_abs.trans (le_max_left M₀ 0))
    have hV_nn : 0 ≤ -y s := hV_nonneg s hs
    calc -(y s * g s) = (-y s) * g s := by ring
      _ ≤ (-y s) * M := mul_le_mul_of_nonneg_left hg_le hV_nn
      _ = -(-M) * (-y s) := by ring
  rw [hytstar_zero, neg_zero, zero_mul] at hV_le
  linarith

theorem nonpos_on_Icc_of_hasDerivWithinAt_mul {y g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : ContinuousOn y (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y s * g s) (Ici s) s) (hy0 : y 0 ≤ 0) :
    ∀ t ∈ Icc 0 T, y t ≤ 0 := by
  have h := nonneg_on_Icc_of_hasDerivWithinAt_mul hT hy.neg hg
    (fun s hs ↦ (hyd s hs).neg.congr_deriv (by change -(y s * g s) = (-y s) * g s; ring))
    (neg_nonneg.mpr hy0)
  intro t ht
  have ht' : 0 ≤ -y t := h t ht
  linarith

theorem pos_on_Icc_of_hasDerivWithinAt_mul {y g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : ContinuousOn y (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y s * g s) (Ici s) s) (hy0 : 0 < y 0) :
    ∀ t ∈ Icc 0 T, 0 < y t := by
  have hnn := nonneg_on_Icc_of_hasDerivWithinAt_mul hT hy hg hyd hy0.le
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M : ℝ := max M₀ 0
  intro t ht
  rcases (hnn t ht).lt_or_eq with hgt | heq
  · exact hgt
  · exfalso
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ by subst h; linarith
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    let C : Set ℝ := {s ∈ Icc 0 t | y s ≤ 0}
    have hC_closed : IsClosed C :=
      (hy.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let tstar : ℝ := sInf C
    have hmem : tstar ∈ C :=
      hC_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, heq.ge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have htstar_pos : 0 < tstar :=
      lt_of_le_of_ne hmem.1.1 fun h ↦ by rw [← h] at hmem; linarith [hmem.2]
    have hV_le : -y tstar ≤ (-y 0) * Real.exp (-(M * (tstar - 0))) := by
      refine ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -y s)
        (V' := fun s ↦ -(y s * g s)) (a := 0) (b := tstar) (lam := M)
        (hy.mono fun (_ : ℝ) (hr : _ ∈ Icc 0 tstar) ↦
          ⟨hr.1, hr.2.trans (hmem.1.2.trans ht.2)⟩).neg
        (fun s hs ↦ (hyd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩).neg)
        (fun s hs ↦ ?_) ⟨hmem.1.1, le_rfl⟩
      have hg_abs : |g s| ≤ M₀ := by
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans (hmem.1.2.trans ht.2)⟩
        simpa [Real.norm_eq_abs] using hM₀ s hsT
      have hg_low : -M ≤ g s := (abs_le.mp (hg_abs.trans (le_max_left M₀ 0))).1
      have hys_nn : 0 ≤ y s := hnn s ⟨hs.1, hs.2.le.trans (hmem.1.2.trans ht.2)⟩
      calc -(y s * g s) = y s * (-g s) := by ring
        _ ≤ y s * M := mul_le_mul_of_nonneg_left (by linarith) hys_nn
        _ = -M * (-y s) := by ring
    have hy_tstar_eq : y tstar = 0 := le_antisymm hmem.2 (hnn tstar (hsub hmem.1))
    have hneg_lt : (-y 0) * Real.exp (-(M * (tstar - 0))) < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos hy0) (Real.exp_pos _)
    linarith

theorem neg_on_Icc_of_hasDerivWithinAt_mul {y g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : ContinuousOn y (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y s * g s) (Ici s) s) (hy0 : y 0 < 0) :
    ∀ t ∈ Icc 0 T, y t < 0 := by
  have h := pos_on_Icc_of_hasDerivWithinAt_mul hT hy.neg hg
    (fun s hs ↦ (hyd s hs).neg.congr_deriv (by change -(y s * g s) = (-y s) * g s; ring))
    (neg_pos.mpr hy0)
  intro t ht
  have ht' : 0 < -y t := h t ht
  linarith

theorem eq_zero_on_Icc_of_hasDerivWithinAt_mul {y g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : ContinuousOn y (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y s * g s) (Ici s) s) (hy0 : y 0 = 0) :
    ∀ t ∈ Icc 0 T, y t = 0 := fun t ht ↦
  le_antisymm
    (nonpos_on_Icc_of_hasDerivWithinAt_mul hT hy hg hyd hy0.le t ht)
    (nonneg_on_Icc_of_hasDerivWithinAt_mul hT hy hg hyd hy0.ge t ht)

private lemma hasDerivWithinAt_fst_Ici {f : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {x₀ : ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsLocalForwardODESol f Ω x₀ T γ)
    {s : ℝ} (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (fun u ↦ (γ u).1) (f (γ s)).1 (Ici s) s :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hγ.hasDerivWithinAt_Ici hs)

private lemma hasDerivWithinAt_snd_Ici {f : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {x₀ : ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsLocalForwardODESol f Ω x₀ T γ)
    {s : ℝ} (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (fun u ↦ (γ u).2) (f (γ s)).2 (Ici s) s :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hγ.hasDerivWithinAt_Ici hs)

theorem local_unitSquare_invariant_of_factored {f : ℝ × ℝ → ℝ × ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol f Ω x₀ T γ) (hx₀ : x₀ ∈ unitSquare)
    (hg₁ : ContinuousOn g₁ Ω) (hg₂ : ContinuousOn g₂ Ω)
    (hf₁ : ∀ p ∈ Ω, (f p).1 = p.1 * (1 - p.1) * g₁ p)
    (hf₂ : ∀ p ∈ Ω, (f p).2 = p.2 * (1 - p.2) * g₂ p) :
    ∀ t ∈ Icc 0 T, γ t ∈ unitSquare := by
  have hx0_mem : γ 0 ∈ unitSquare := by rwa [hγ.apply_zero]
  rw [mem_unitSquare_iff] at hx0_mem
  have hx_cont : ContinuousOn (fun u ↦ (γ u).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hγ.continuousOn
  have hz_cont : ContinuousOn (fun u ↦ (γ u).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hγ.continuousOn
  have h1x_cont : ContinuousOn (fun u ↦ 1 - (γ u).1) (Icc 0 T) :=
    continuousOn_const.sub hx_cont
  have h1z_cont : ContinuousOn (fun u ↦ 1 - (γ u).2) (Icc 0 T) :=
    continuousOn_const.sub hz_cont
  have hg₁_cont : ContinuousOn (fun u ↦ g₁ (γ u)) (Icc 0 T) :=
    hg₁.comp hγ.continuousOn fun _ ht ↦ hγ.mem_domain ht
  have hg₂_cont : ContinuousOn (fun u ↦ g₂ (γ u)) (Icc 0 T) :=
    hg₂.comp hγ.continuousOn fun _ ht ↦ hγ.mem_domain ht
  have hx_nn : ∀ t ∈ Icc 0 T, 0 ≤ (γ t).1 := by
    refine nonneg_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg hx_cont (h1x_cont.fun_mul hg₁_cont)
      (fun s hs ↦ ?_) hx0_mem.1
    refine (hasDerivWithinAt_fst_Ici hγ hs).congr_deriv ?_
    rw [hf₁ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
    ring
  have hx_le : ∀ t ∈ Icc 0 T, (γ t).1 ≤ 1 := by
    have h1x := nonneg_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg h1x_cont
      (hx_cont.fun_neg.fun_mul hg₁_cont) (fun s hs ↦ ?_) (by linarith [hx0_mem.2.1])
    · intro t ht; linarith [h1x t ht]
    · refine ((hasDerivWithinAt_fst_Ici hγ hs).const_sub (1 : ℝ)).congr_deriv ?_
      rw [hf₁ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
      ring
  have hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ (γ t).2 := by
    refine nonneg_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg hz_cont (h1z_cont.fun_mul hg₂_cont)
      (fun s hs ↦ ?_) hx0_mem.2.2.1
    refine (hasDerivWithinAt_snd_Ici hγ hs).congr_deriv ?_
    rw [hf₂ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
    ring
  have hz_le : ∀ t ∈ Icc 0 T, (γ t).2 ≤ 1 := by
    have h1z := nonneg_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg h1z_cont
      (hz_cont.fun_neg.fun_mul hg₂_cont) (fun s hs ↦ ?_) (by linarith [hx0_mem.2.2.2])
    · intro t ht; linarith [h1z t ht]
    · refine ((hasDerivWithinAt_snd_Ici hγ hs).const_sub (1 : ℝ)).congr_deriv ?_
      rw [hf₂ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
      ring
  intro t ht
  exact ⟨hx_nn t ht, hx_le t ht, hz_nn t ht, hz_le t ht⟩

theorem local_interiorUnitSquare_invariant_of_factored {f : ℝ × ℝ → ℝ × ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol f Ω x₀ T γ) (hx₀ : x₀ ∈ interiorUnitSquare)
    (hg₁ : ContinuousOn g₁ Ω) (hg₂ : ContinuousOn g₂ Ω)
    (hf₁ : ∀ p ∈ Ω, (f p).1 = p.1 * (1 - p.1) * g₁ p)
    (hf₂ : ∀ p ∈ Ω, (f p).2 = p.2 * (1 - p.2) * g₂ p) :
    ∀ t ∈ Icc 0 T, γ t ∈ interiorUnitSquare := by
  have hx0_mem : γ 0 ∈ interiorUnitSquare := by rwa [hγ.apply_zero]
  rw [mem_interiorUnitSquare_iff] at hx0_mem
  have hx_cont : ContinuousOn (fun u ↦ (γ u).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hγ.continuousOn
  have hz_cont : ContinuousOn (fun u ↦ (γ u).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hγ.continuousOn
  have h1x_cont : ContinuousOn (fun u ↦ 1 - (γ u).1) (Icc 0 T) :=
    continuousOn_const.sub hx_cont
  have h1z_cont : ContinuousOn (fun u ↦ 1 - (γ u).2) (Icc 0 T) :=
    continuousOn_const.sub hz_cont
  have hg₁_cont : ContinuousOn (fun u ↦ g₁ (γ u)) (Icc 0 T) :=
    hg₁.comp hγ.continuousOn fun _ ht ↦ hγ.mem_domain ht
  have hg₂_cont : ContinuousOn (fun u ↦ g₂ (γ u)) (Icc 0 T) :=
    hg₂.comp hγ.continuousOn fun _ ht ↦ hγ.mem_domain ht
  have hx_pos : ∀ t ∈ Icc 0 T, 0 < (γ t).1 := by
    refine pos_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg hx_cont (h1x_cont.fun_mul hg₁_cont)
      (fun s hs ↦ ?_) hx0_mem.1
    refine (hasDerivWithinAt_fst_Ici hγ hs).congr_deriv ?_
    rw [hf₁ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
    ring
  have hx_lt : ∀ t ∈ Icc 0 T, (γ t).1 < 1 := by
    have h1x := pos_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg h1x_cont
      (hx_cont.fun_neg.fun_mul hg₁_cont) (fun s hs ↦ ?_) (by linarith [hx0_mem.2.1])
    · intro t ht; linarith [h1x t ht]
    · refine ((hasDerivWithinAt_fst_Ici hγ hs).const_sub (1 : ℝ)).congr_deriv ?_
      rw [hf₁ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
      ring
  have hz_pos : ∀ t ∈ Icc 0 T, 0 < (γ t).2 := by
    refine pos_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg hz_cont (h1z_cont.fun_mul hg₂_cont)
      (fun s hs ↦ ?_) hx0_mem.2.2.1
    refine (hasDerivWithinAt_snd_Ici hγ hs).congr_deriv ?_
    rw [hf₂ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
    ring
  have hz_lt : ∀ t ∈ Icc 0 T, (γ t).2 < 1 := by
    have h1z := pos_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg h1z_cont
      (hz_cont.fun_neg.fun_mul hg₂_cont) (fun s hs ↦ ?_) (by linarith [hx0_mem.2.2.2])
    · intro t ht; linarith [h1z t ht]
    · refine ((hasDerivWithinAt_snd_Ici hγ hs).const_sub (1 : ℝ)).congr_deriv ?_
      rw [hf₂ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
      ring
  intro t ht
  exact ⟨hx_pos t ht, hx_lt t ht, hz_pos t ht, hz_lt t ht⟩

theorem unitSquare_positivelyInvariant_of_factored {f : ℝ × ℝ → ℝ × ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hf₁ : ∀ p, (f p).1 = p.1 * (1 - p.1) * g₁ p)
    (hf₂ : ∀ p, (f p).2 = p.2 * (1 - p.2) * g₂ p) :
    ODE.IsPositivelyInvariant f unitSquare := fun _ hγ h0 t ht ↦
  local_unitSquare_invariant_of_factored (hγ.restrict_Icc ht) h0 hg₁.continuousOn hg₂.continuousOn
    (fun p _ ↦ hf₁ p) (fun p _ ↦ hf₂ p) t ⟨ht, le_rfl⟩

theorem interiorUnitSquare_positivelyInvariant_of_factored {f : ℝ × ℝ → ℝ × ℝ}
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hf₁ : ∀ p, (f p).1 = p.1 * (1 - p.1) * g₁ p)
    (hf₂ : ∀ p, (f p).2 = p.2 * (1 - p.2) * g₂ p) :
    ODE.IsPositivelyInvariant f interiorUnitSquare := fun _ hγ h0 t ht ↦
  local_interiorUnitSquare_invariant_of_factored (hγ.restrict_Icc ht) h0 hg₁.continuousOn
    hg₂.continuousOn (fun p _ ↦ hf₁ p) (fun p _ ↦ hf₂ p) t ⟨ht, le_rfl⟩

theorem local_x_eq_zero_of_factored {f : ℝ × ℝ → ℝ × ℝ} {g₁ : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol f Ω x₀ T γ) (hx0 : x₀.1 = 0)
    (hg₁ : ContinuousOn g₁ Ω) (hf₁ : ∀ p ∈ Ω, (f p).1 = p.1 * (1 - p.1) * g₁ p) :
    ∀ t ∈ Icc 0 T, (γ t).1 = 0 := by
  have hx_cont : ContinuousOn (fun u ↦ (γ u).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hγ.continuousOn
  have h1x_cont : ContinuousOn (fun u ↦ 1 - (γ u).1) (Icc 0 T) :=
    continuousOn_const.sub hx_cont
  have hg₁_cont : ContinuousOn (fun u ↦ g₁ (γ u)) (Icc 0 T) :=
    hg₁.comp hγ.continuousOn fun _ ht ↦ hγ.mem_domain ht
  refine eq_zero_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg hx_cont (h1x_cont.fun_mul hg₁_cont)
    (fun s hs ↦ ?_) (by rw [hγ.apply_zero, hx0])
  refine (hasDerivWithinAt_fst_Ici hγ hs).congr_deriv ?_
  rw [hf₁ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
  ring

theorem local_x_eq_one_of_factored {f : ℝ × ℝ → ℝ × ℝ} {g₁ : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol f Ω x₀ T γ) (hx0 : x₀.1 = 1)
    (hg₁ : ContinuousOn g₁ Ω) (hf₁ : ∀ p ∈ Ω, (f p).1 = p.1 * (1 - p.1) * g₁ p) :
    ∀ t ∈ Icc 0 T, (γ t).1 = 1 := by
  have hx_cont : ContinuousOn (fun u ↦ (γ u).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hγ.continuousOn
  have h1x_cont : ContinuousOn (fun u ↦ 1 - (γ u).1) (Icc 0 T) :=
    continuousOn_const.sub hx_cont
  have hg₁_cont : ContinuousOn (fun u ↦ g₁ (γ u)) (Icc 0 T) :=
    hg₁.comp hγ.continuousOn fun _ ht ↦ hγ.mem_domain ht
  have h := eq_zero_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg h1x_cont
    (hx_cont.fun_neg.fun_mul hg₁_cont)
    (fun s hs ↦ ?_) (by rw [hγ.apply_zero, hx0, sub_self])
  · intro t ht
    have ht' : 1 - (γ t).1 = 0 := h t ht
    linarith
  · refine ((hasDerivWithinAt_fst_Ici hγ hs).const_sub (1 : ℝ)).congr_deriv ?_
    rw [hf₁ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
    ring

theorem local_z_eq_zero_of_factored {f : ℝ × ℝ → ℝ × ℝ} {g₂ : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol f Ω x₀ T γ) (hz0 : x₀.2 = 0)
    (hg₂ : ContinuousOn g₂ Ω) (hf₂ : ∀ p ∈ Ω, (f p).2 = p.2 * (1 - p.2) * g₂ p) :
    ∀ t ∈ Icc 0 T, (γ t).2 = 0 := by
  have hz_cont : ContinuousOn (fun u ↦ (γ u).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hγ.continuousOn
  have h1z_cont : ContinuousOn (fun u ↦ 1 - (γ u).2) (Icc 0 T) :=
    continuousOn_const.sub hz_cont
  have hg₂_cont : ContinuousOn (fun u ↦ g₂ (γ u)) (Icc 0 T) :=
    hg₂.comp hγ.continuousOn fun _ ht ↦ hγ.mem_domain ht
  refine eq_zero_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg hz_cont (h1z_cont.fun_mul hg₂_cont)
    (fun s hs ↦ ?_) (by rw [hγ.apply_zero, hz0])
  refine (hasDerivWithinAt_snd_Ici hγ hs).congr_deriv ?_
  rw [hf₂ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
  ring

theorem local_z_eq_one_of_factored {f : ℝ × ℝ → ℝ × ℝ} {g₂ : ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol f Ω x₀ T γ) (hz0 : x₀.2 = 1)
    (hg₂ : ContinuousOn g₂ Ω) (hf₂ : ∀ p ∈ Ω, (f p).2 = p.2 * (1 - p.2) * g₂ p) :
    ∀ t ∈ Icc 0 T, (γ t).2 = 1 := by
  have hz_cont : ContinuousOn (fun u ↦ (γ u).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hγ.continuousOn
  have h1z_cont : ContinuousOn (fun u ↦ 1 - (γ u).2) (Icc 0 T) :=
    continuousOn_const.sub hz_cont
  have hg₂_cont : ContinuousOn (fun u ↦ g₂ (γ u)) (Icc 0 T) :=
    hg₂.comp hγ.continuousOn fun _ ht ↦ hγ.mem_domain ht
  have h := eq_zero_on_Icc_of_hasDerivWithinAt_mul hγ.nonneg h1z_cont
    (hz_cont.fun_neg.fun_mul hg₂_cont)
    (fun s hs ↦ ?_) (by rw [hγ.apply_zero, hz0, sub_self])
  · intro t ht
    have ht' : 1 - (γ t).2 = 0 := h t ht
    linarith
  · refine ((hasDerivWithinAt_snd_Ici hγ hs).const_sub (1 : ℝ)).congr_deriv ?_
    rw [hf₂ (γ s) (hγ.mem_domain (Ico_subset_Icc_self hs))]
    ring

theorem existsUnique_globalForward_unitSquare {f : ℝ × ℝ → ℝ × ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
    (hlip : LocallyLipschitzOn univ f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hf₁ : ∀ p, (f p).1 = p.1 * (1 - p.1) * g₁ p)
    (hf₂ : ∀ p, (f p).2 = p.2 * (1 - p.2) * g₂ p)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare) :
    ∃ γ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol f univ p₀ γ ∧
      (∀ t ∈ Ici 0, γ t ∈ unitSquare) ∧
      ∀ δ : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol f univ p₀ δ → EqOn δ γ (Ici 0) :=
  ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ hlip isCompact_unitSquare
    (subset_univ _) hp₀ fun _ _ _ hγ t ht ↦
      local_unitSquare_invariant_of_factored hγ hp₀ hg₁.continuousOn hg₂.continuousOn
        (fun p _ ↦ hf₁ p) (fun p _ ↦ hf₂ p) t ht

/-! ### 3. Planar `2 × 2` Triangular Jacobian Stability API -/

private lemma det_finTwo_of_lower_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M 1 0 = 0) :
    M.det = M 0 0 * M 1 1 := by
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero]

private lemma det_finTwo_of_upper_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M 0 1 = 0) :
    M.det = M 0 0 * M 1 1 := by
  rw [Matrix.det_fin_two, h, zero_mul, sub_zero]

theorem charpoly_roots_of_diag_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htri : M 1 0 = 0 ∨ M 0 1 = 0) (μ : ℂ) :
    (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (M 0 0 : ℂ) ∨ μ = (M 1 1 : ℂ) := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  have hfac : ∀ a b : ℂ, μ ^ 2 - (a + b) * μ + a * b = (μ - a) * (μ - b) := fun a b ↦ by ring
  rcases htri with h10 | h01
  · rw [h10, mul_zero, sub_zero, Complex.ofReal_add, Complex.ofReal_mul, hfac,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · rw [h01, zero_mul, sub_zero, Complex.ofReal_add, Complex.ofReal_mul, hfac,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem isLocallyAsymptoticallyStable_of_diag_neg {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : ℝ × ℝ}
    (hf₀ : f p₀ = 0) (hf' : HasFDerivAt f (ODE.prodMatrixCLM M) p₀)
    (htri : M 1 0 = 0 ∨ M 0 1 = 0) (h0 : M 0 0 < 0) (h1 : M 1 1 < 0) :
    ODE.IsLocallyAsymptoticallyStable f p₀ :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hf₀ hf'
    (by rw [Matrix.trace_fin_two]; linarith)
    (by rw [htri.elim det_finTwo_of_lower_zero det_finTwo_of_upper_zero]
        exact mul_pos_of_neg_of_neg h0 h1)

theorem not_isLyapunovStable_of_diag_opp {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : ℝ × ℝ}
    (hf₀ : f p₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f p₀)
    (hf' : HasFDerivAt f (ODE.prodMatrixCLM M) p₀)
    (htri : M 1 0 = 0 ∨ M 0 1 = 0) (hopp : M 0 0 * M 1 1 < 0) :
    ¬ ODE.IsLyapunovStable f p₀ :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg hf₀ hf_c1 hf' <| by
    rw [htri.elim det_finTwo_of_lower_zero det_finTwo_of_upper_zero]
    exact hopp

theorem not_isLyapunovStable_of_diag_pos {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {p₀ : ℝ × ℝ}
    (hf₀ : f p₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f p₀)
    (hf' : HasFDerivAt f (ODE.prodMatrixCLM M) p₀)
    (htri : M 1 0 = 0 ∨ M 0 1 = 0) (h0 : 0 < M 0 0) (h1 : 0 < M 1 1) :
    ¬ ODE.IsLyapunovStable f p₀ :=
  ODE.not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos hf₀ hf_c1 hf'
    (by rw [Matrix.trace_fin_two]; linarith)
    (by rw [htri.elim det_finTwo_of_lower_zero det_finTwo_of_upper_zero]
        exact mul_pos h0 h1)

theorem hasFDerivAt_prodMatrixCLM {f₁ f₂ : ℝ × ℝ → ℝ} {a b c d : ℝ} {p₀ : ℝ × ℝ}
    (h₁ : HasFDerivAt f₁
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀)
    (h₂ : HasFDerivAt f₂
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀) :
    HasFDerivAt (fun p ↦ (f₁ p, f₂ p)) (ODE.prodMatrixCLM !![a, b; c, d]) p₀ := by
  have heq : ODE.prodMatrixCLM !![a, b; c, d] =
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    apply ContinuousLinearMap.ext
    intro q
    ext <;> simp [ODE.prodMatrixCLM_apply]
  rw [heq]
  exact h₁.prodMk h₂

/-! ### 4. Physical-Domain Chetaev and Edge-Escape Instability Tools -/

theorem not_isLyapunovStableIn_chetaev_x_add {f : ℝ × ℝ → ℝ × ℝ} {S Ω : Set (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} {r₀ : ℝ} (hΩ : IsOpen Ω) (hr₀ : 0 < r₀) (hball : closedBall p₀ r₀ ⊆ Ω)
    (hf : LocallyLipschitzOn Ω f) (hdrift : ∀ p ∈ closedBall p₀ r₀, p₀.1 < p.1 → 0 < (f p).1)
    (hacc : ∀ δ > 0, ∃ p ∈ ball p₀ δ ∩ S, p₀.1 < p.1) :
    ¬ ODE.IsLyapunovStableIn f S p₀ :=
  ODE.not_isLyapunovStableIn_of_chetaev hΩ hr₀ hball hf
    ((continuous_fst.sub continuous_const).continuousOn) continuousOn_const
    (fun p hp_cb hp ↦ ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).sub_const p₀.1, by
      simpa using hdrift p hp_cb (sub_pos.mp hp)⟩)
    (fun δ hδ ↦ let ⟨p, hp, hlt⟩ := hacc δ hδ; ⟨p, hp, sub_pos.mpr hlt⟩)

theorem not_isLyapunovStableIn_chetaev_x_sub {f : ℝ × ℝ → ℝ × ℝ} {S Ω : Set (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} {r₀ : ℝ} (hΩ : IsOpen Ω) (hr₀ : 0 < r₀) (hball : closedBall p₀ r₀ ⊆ Ω)
    (hf : LocallyLipschitzOn Ω f) (hdrift : ∀ p ∈ closedBall p₀ r₀, p.1 < p₀.1 → (f p).1 < 0)
    (hacc : ∀ δ > 0, ∃ p ∈ ball p₀ δ ∩ S, p.1 < p₀.1) :
    ¬ ODE.IsLyapunovStableIn f S p₀ :=
  ODE.not_isLyapunovStableIn_of_chetaev hΩ hr₀ hball hf
    ((continuous_const.sub continuous_fst).continuousOn) continuousOn_const
    (fun p hp_cb hp ↦ ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_sub p₀.1, by
      simpa using neg_pos.mpr (hdrift p hp_cb (sub_pos.mp hp))⟩)
    (fun δ hδ ↦ let ⟨p, hp, hlt⟩ := hacc δ hδ; ⟨p, hp, sub_pos.mpr hlt⟩)

theorem not_isLyapunovStableIn_chetaev_z_add {f : ℝ × ℝ → ℝ × ℝ} {S Ω : Set (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} {r₀ : ℝ} (hΩ : IsOpen Ω) (hr₀ : 0 < r₀) (hball : closedBall p₀ r₀ ⊆ Ω)
    (hf : LocallyLipschitzOn Ω f) (hdrift : ∀ p ∈ closedBall p₀ r₀, p₀.2 < p.2 → 0 < (f p).2)
    (hacc : ∀ δ > 0, ∃ p ∈ ball p₀ δ ∩ S, p₀.2 < p.2) :
    ¬ ODE.IsLyapunovStableIn f S p₀ :=
  ODE.not_isLyapunovStableIn_of_chetaev hΩ hr₀ hball hf
    ((continuous_snd.sub continuous_const).continuousOn) continuousOn_const
    (fun p hp_cb hp ↦ ⟨((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).sub_const p₀.2, by
      simpa using hdrift p hp_cb (sub_pos.mp hp)⟩)
    (fun δ hδ ↦ let ⟨p, hp, hlt⟩ := hacc δ hδ; ⟨p, hp, sub_pos.mpr hlt⟩)

theorem not_isLyapunovStableIn_chetaev_z_sub {f : ℝ × ℝ → ℝ × ℝ} {S Ω : Set (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} {r₀ : ℝ} (hΩ : IsOpen Ω) (hr₀ : 0 < r₀) (hball : closedBall p₀ r₀ ⊆ Ω)
    (hf : LocallyLipschitzOn Ω f) (hdrift : ∀ p ∈ closedBall p₀ r₀, p.2 < p₀.2 → (f p).2 < 0)
    (hacc : ∀ δ > 0, ∃ p ∈ ball p₀ δ ∩ S, p.2 < p₀.2) :
    ¬ ODE.IsLyapunovStableIn f S p₀ :=
  ODE.not_isLyapunovStableIn_of_chetaev hΩ hr₀ hball hf
    ((continuous_const.sub continuous_snd).continuousOn) continuousOn_const
    (fun p hp_cb hp ↦ ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_sub p₀.2, by
      simpa using neg_pos.mpr (hdrift p hp_cb (sub_pos.mp hp))⟩)
    (fun δ hδ ↦ let ⟨p, hp, hlt⟩ := hacc δ hδ; ⟨p, hp, sub_pos.mpr hlt⟩)

theorem not_isLyapunovStableIn_edge_z_add {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {x₀ z₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hg : LocallyLipschitzOn univ g)
    (hedge : ∀ z, f (x₀, z) = (0, g z))
    (hdrift : ∀ z ∈ closedBall z₀ r₀, z₀ < z → 0 < g z)
    (hacc : ∀ δ > 0, ∃ z ∈ ball z₀ δ, (x₀, z) ∈ S ∧ z₀ < z) :
    ¬ ODE.IsLyapunovStableIn f S (x₀, z₀) := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 r₀ hr₀
  obtain ⟨y₀, hy₀_ball, hy₀_S, hy₀_gt⟩ := hacc (min δ r₀) (lt_min hδ hr₀)
  obtain ⟨T, hT_pos, γ, hγ_sol, _, hγT, _⟩ := ODE.exists_ball_exit_of_chetaev (f := g)
    (Ω := univ) (x₀ := z₀) (y₀ := y₀) (r₀ := r₀) (V := fun z ↦ z - z₀)
    (V' := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) isOpen_univ (subset_univ _) hg
    ((continuous_id.sub continuous_const).continuousOn) continuousOn_const
    (fun z hz hz_pos ↦
      ⟨(hasFDerivAt_id z).sub_const z₀, by simpa using hdrift z hz (sub_pos.mp hz_pos)⟩)
    (ball_subset_ball (min_le_right _ _) hy₀_ball) (sub_pos.mpr hy₀_gt)
  let Γ : ℝ → ℝ × ℝ := fun t ↦ (x₀, γ t)
  have hΓ_sol : ODE.IsLocalForwardODESol f univ (Γ 0) T Γ := by
    refine ⟨hγ_sol.nonneg, rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    rw [show f (Γ t) = (0, g (γ t)) from hedge (γ t)]
    exact (hasDerivWithinAt_const t (Icc 0 T) x₀).prodMk (hγ_sol.hasDerivWithinAt ht)
  have hΓ0_norm : ‖Γ 0 - (x₀, z₀)‖ < δ := by
    have h0 : ‖y₀ - z₀‖ < min δ r₀ := mem_ball_iff_norm.mp hy₀_ball
    rw [show Γ 0 = (x₀, y₀) by simp [Γ, hγ_sol.apply_zero]]
    change max |x₀ - x₀| |y₀ - z₀| < δ
    simpa [abs_zero] using h0.trans_le (min_le_left _ _)
  have hlt := hδ_stab T hT_pos.le Γ hΓ_sol (by simpa [Γ, hγ_sol.apply_zero] using hy₀_S)
    hΓ0_norm T ⟨hT_pos.le, le_rfl⟩
  have hnorm_eq : ‖Γ T - (x₀, z₀)‖ = r₀ := by
    change max |x₀ - x₀| |γ T - z₀| = r₀
    simpa [abs_zero, Real.norm_eq_abs] using hγT
  linarith

theorem not_isLyapunovStableIn_edge_z_sub {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {x₀ z₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hg : LocallyLipschitzOn univ g)
    (hedge : ∀ z, f (x₀, z) = (0, g z))
    (hdrift : ∀ z ∈ closedBall z₀ r₀, z < z₀ → g z < 0)
    (hacc : ∀ δ > 0, ∃ z ∈ ball z₀ δ, (x₀, z) ∈ S ∧ z < z₀) :
    ¬ ODE.IsLyapunovStableIn f S (x₀, z₀) := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 r₀ hr₀
  obtain ⟨y₀, hy₀_ball, hy₀_S, hy₀_lt⟩ := hacc (min δ r₀) (lt_min hδ hr₀)
  obtain ⟨T, hT_pos, γ, hγ_sol, _, hγT, _⟩ := ODE.exists_ball_exit_of_chetaev (f := g)
    (Ω := univ) (x₀ := z₀) (y₀ := y₀) (r₀ := r₀) (V := fun z ↦ z₀ - z)
    (V' := fun _ ↦ -(ContinuousLinearMap.id ℝ ℝ)) isOpen_univ (subset_univ _) hg
    ((continuous_const.sub continuous_id).continuousOn) continuousOn_const
    (fun z hz hz_pos ↦ ⟨(hasFDerivAt_id z).const_sub z₀, by
      simpa using neg_pos.mpr (hdrift z hz (sub_pos.mp hz_pos))⟩)
    (ball_subset_ball (min_le_right _ _) hy₀_ball) (sub_pos.mpr hy₀_lt)
  let Γ : ℝ → ℝ × ℝ := fun t ↦ (x₀, γ t)
  have hΓ_sol : ODE.IsLocalForwardODESol f univ (Γ 0) T Γ := by
    refine ⟨hγ_sol.nonneg, rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    rw [show f (Γ t) = (0, g (γ t)) from hedge (γ t)]
    exact (hasDerivWithinAt_const t (Icc 0 T) x₀).prodMk (hγ_sol.hasDerivWithinAt ht)
  have hΓ0_norm : ‖Γ 0 - (x₀, z₀)‖ < δ := by
    have h0 : ‖y₀ - z₀‖ < min δ r₀ := mem_ball_iff_norm.mp hy₀_ball
    rw [show Γ 0 = (x₀, y₀) by simp [Γ, hγ_sol.apply_zero]]
    change max |x₀ - x₀| |y₀ - z₀| < δ
    simpa [abs_zero] using h0.trans_le (min_le_left _ _)
  have hlt := hδ_stab T hT_pos.le Γ hΓ_sol (by simpa [Γ, hγ_sol.apply_zero] using hy₀_S)
    hΓ0_norm T ⟨hT_pos.le, le_rfl⟩
  have hnorm_eq : ‖Γ T - (x₀, z₀)‖ = r₀ := by
    change max |x₀ - x₀| |γ T - z₀| = r₀
    simpa [abs_zero, Real.norm_eq_abs] using hγT
  linarith

theorem not_isLyapunovStableIn_edge_x_add {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {x₀ z₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hg : LocallyLipschitzOn univ g)
    (hedge : ∀ x, f (x, z₀) = (g x, 0))
    (hdrift : ∀ x ∈ closedBall x₀ r₀, x₀ < x → 0 < g x)
    (hacc : ∀ δ > 0, ∃ x ∈ ball x₀ δ, (x, z₀) ∈ S ∧ x₀ < x) :
    ¬ ODE.IsLyapunovStableIn f S (x₀, z₀) := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 r₀ hr₀
  obtain ⟨y₀, hy₀_ball, hy₀_S, hy₀_gt⟩ := hacc (min δ r₀) (lt_min hδ hr₀)
  obtain ⟨T, hT_pos, γ, hγ_sol, _, hγT, _⟩ := ODE.exists_ball_exit_of_chetaev (f := g)
    (Ω := univ) (x₀ := x₀) (y₀ := y₀) (r₀ := r₀) (V := fun x ↦ x - x₀)
    (V' := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) isOpen_univ (subset_univ _) hg
    ((continuous_id.sub continuous_const).continuousOn) continuousOn_const
    (fun x hx hx_pos ↦
      ⟨(hasFDerivAt_id x).sub_const x₀, by simpa using hdrift x hx (sub_pos.mp hx_pos)⟩)
    (ball_subset_ball (min_le_right _ _) hy₀_ball) (sub_pos.mpr hy₀_gt)
  let Γ : ℝ → ℝ × ℝ := fun t ↦ (γ t, z₀)
  have hΓ_sol : ODE.IsLocalForwardODESol f univ (Γ 0) T Γ := by
    refine ⟨hγ_sol.nonneg, rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    rw [show f (Γ t) = (g (γ t), 0) from hedge (γ t)]
    exact (hγ_sol.hasDerivWithinAt ht).prodMk (hasDerivWithinAt_const t (Icc 0 T) z₀)
  have hΓ0_norm : ‖Γ 0 - (x₀, z₀)‖ < δ := by
    have h0 : ‖y₀ - x₀‖ < min δ r₀ := mem_ball_iff_norm.mp hy₀_ball
    rw [show Γ 0 = (y₀, z₀) by simp [Γ, hγ_sol.apply_zero]]
    change max |y₀ - x₀| |z₀ - z₀| < δ
    simpa [abs_zero] using h0.trans_le (min_le_left _ _)
  have hlt := hδ_stab T hT_pos.le Γ hΓ_sol (by simpa [Γ, hγ_sol.apply_zero] using hy₀_S)
    hΓ0_norm T ⟨hT_pos.le, le_rfl⟩
  have hnorm_eq : ‖Γ T - (x₀, z₀)‖ = r₀ := by
    change max |γ T - x₀| |z₀ - z₀| = r₀
    simpa [abs_zero, Real.norm_eq_abs] using hγT
  linarith

theorem not_isLyapunovStableIn_edge_x_sub {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {x₀ z₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hg : LocallyLipschitzOn univ g)
    (hedge : ∀ x, f (x, z₀) = (g x, 0))
    (hdrift : ∀ x ∈ closedBall x₀ r₀, x < x₀ → g x < 0)
    (hacc : ∀ δ > 0, ∃ x ∈ ball x₀ δ, (x, z₀) ∈ S ∧ x < x₀) :
    ¬ ODE.IsLyapunovStableIn f S (x₀, z₀) := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 r₀ hr₀
  obtain ⟨y₀, hy₀_ball, hy₀_S, hy₀_lt⟩ := hacc (min δ r₀) (lt_min hδ hr₀)
  obtain ⟨T, hT_pos, γ, hγ_sol, _, hγT, _⟩ := ODE.exists_ball_exit_of_chetaev (f := g)
    (Ω := univ) (x₀ := x₀) (y₀ := y₀) (r₀ := r₀) (V := fun x ↦ x₀ - x)
    (V' := fun _ ↦ -(ContinuousLinearMap.id ℝ ℝ)) isOpen_univ (subset_univ _) hg
    ((continuous_const.sub continuous_id).continuousOn) continuousOn_const
    (fun x hx hx_pos ↦ ⟨(hasFDerivAt_id x).const_sub x₀, by
      simpa using neg_pos.mpr (hdrift x hx (sub_pos.mp hx_pos))⟩)
    (ball_subset_ball (min_le_right _ _) hy₀_ball) (sub_pos.mpr hy₀_lt)
  let Γ : ℝ → ℝ × ℝ := fun t ↦ (γ t, z₀)
  have hΓ_sol : ODE.IsLocalForwardODESol f univ (Γ 0) T Γ := by
    refine ⟨hγ_sol.nonneg, rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    rw [show f (Γ t) = (g (γ t), 0) from hedge (γ t)]
    exact (hγ_sol.hasDerivWithinAt ht).prodMk (hasDerivWithinAt_const t (Icc 0 T) z₀)
  have hΓ0_norm : ‖Γ 0 - (x₀, z₀)‖ < δ := by
    have h0 : ‖y₀ - x₀‖ < min δ r₀ := mem_ball_iff_norm.mp hy₀_ball
    rw [show Γ 0 = (y₀, z₀) by simp [Γ, hγ_sol.apply_zero]]
    change max |y₀ - x₀| |z₀ - z₀| < δ
    simpa [abs_zero] using h0.trans_le (min_le_left _ _)
  have hlt := hδ_stab T hT_pos.le Γ hΓ_sol (by simpa [Γ, hγ_sol.apply_zero] using hy₀_S)
    hΓ0_norm T ⟨hT_pos.le, le_rfl⟩
  have hnorm_eq : ‖Γ T - (x₀, z₀)‖ = r₀ := by
    change max |γ T - x₀| |z₀ - z₀| = r₀
    simpa [abs_zero, Real.norm_eq_abs] using hγT
  linarith

end Papers.arxiv_2502_03256
