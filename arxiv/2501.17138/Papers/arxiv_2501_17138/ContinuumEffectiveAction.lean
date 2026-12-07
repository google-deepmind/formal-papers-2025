module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v3),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17138.ContinuumEuclidean

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Continuum Master Equation and 1PI Effective Action `Γ'_B`

Main declarations: `continuum_master_equation_from_ward`, `continuum_master_equation_from_gaussian`,
`continuumGamma'B`, `continuumGamma'B_eq_at_critical`, `continuumGamma'B_zero_eq_sSup_JB`,
`continuumGamma'B_zero_contDiffAt_and_ward`, `continuum_ward_identity_gamma'B_zero_fderiv`, and
`continuum_ward_identity_gamma'B_zero_iff_W'B`, under standard Lean axioms.

Source: Sections 2–4 & Appendix A of `arXiv:2501.17138v3` (Eqs. (10), (25)–(28)).
-/

public section
namespace Papers.arxiv_2501_17138
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped ContDiff BigOperators Topology RealInnerProductSpace

section ContinuumMasterEquation

private theorem cd_fst_gen {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {U : Set (E₁ × E₂)} (hU : IsOpen U)
    {H : E₁ × E₂ → ℝ} (hH : ContDiffOn ℝ ∞ H U) {x : E₁} {y : E₂} (h : (x, y) ∈ U) :
    ContDiffAt ℝ ∞ (fun x' ↦ H (x', y)) x :=
  (hH.contDiffAt (hU.mem_nhds h)).comp x (f := fun x' ↦ (x', y)) (by fun_prop)

private theorem cd_snd_gen {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {U : Set (E₁ × E₂)} (hU : IsOpen U)
    {H : E₁ × E₂ → ℝ} (hH : ContDiffOn ℝ ∞ H U) {x : E₁} {y : E₂} (h : (x, y) ∈ U) :
    ContDiffAt ℝ ∞ (fun y' ↦ H (x, y')) y :=
  (hH.contDiffAt (hU.mem_nhds h)).comp y (f := fun y' ↦ (x, y')) (by fun_prop)

private theorem fderiv_prod_fst_gen {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K : E₁ × E₂ → ℝ} {x : E₁} {y : E₂}
    (hK : DifferentiableAt ℝ K (x, y)) (v : E₁) :
    fderiv ℝ (fun x' ↦ K (x', y)) x v = fderiv ℝ K (x, y) (v, 0) := by
  have h := congrArg (fun L : E₁ →L[ℝ] ℝ ↦ L v)
    (hK.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv
  simpa [Function.comp_def] using h

private theorem fderiv_prod_snd_gen {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K : E₁ × E₂ → ℝ} {x : E₁} {y : E₂}
    (hK : DifferentiableAt ℝ K (x, y)) (w : E₂) :
    fderiv ℝ (fun y' ↦ K (x, y')) y w = fderiv ℝ K (x, y) (0, w) := by
  have h := congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L w)
    (hK.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv
  simpa [Function.comp_def] using h

private theorem contDiffOn_fderiv_apply_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : ContDiffOn ℝ ∞ H U) (v : E) :
    ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ H p v) U :=
  (hH.fderiv_of_isOpen hU (by simp)).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)

/-- Smoothness of parameterized `iteratedFDeriv` evaluation in a Banach space. -/
theorem contDiffOn_iteratedFDeriv_param {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {r : ℕ} (hs : Fin r → E₂) {U : Set (E₁ × E₂)} (hU : IsOpen U) {H : E₁ × E₂ → ℝ}
    (hH : ContDiffOn ℝ ∞ H U) :
    ContDiffOn ℝ ∞ (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ r (fun y ↦ H (p.1, y)) p.2 hs) U := by
  induction r with
  | zero =>
    exact hH.congr fun p _ ↦ by simp [iteratedFDeriv_zero_apply]
  | succ r ih =>
    have hK := ih (Fin.tail hs)
    refine (contDiffOn_fderiv_apply_gen hU hK ((0 : E₁), hs 0)).congr fun p hp ↦ ?_
    rw [iteratedFDeriv_succ_apply_left]
    have hcd : ContDiffAt ℝ (↑(r + 1) : ℕ∞ω) (fun y' ↦ H (p.1, y')) p.2 :=
      (cd_snd_gen hU hH hp).of_le (by simp)
    have hfd_eq : (fderiv ℝ (iteratedFDeriv ℝ r (fun y' ↦ H (p.1, y'))) p.2 (hs 0)) (Fin.tail hs) =
        fderiv ℝ (fun y ↦ iteratedFDeriv ℝ r (fun y' ↦ H (p.1, y')) y (Fin.tail hs))
          p.2 (hs 0) := by
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ r (fun y' ↦ H (p.1, y'))) p.2 :=
        (hcd.iteratedFDeriv_right (m := 1)
          (by simp only [Nat.cast_add, Nat.cast_one, add_comm]; exact le_rfl)).differentiableAt
          (by simp)
      have hclm : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ r (fun y' ↦ H (p.1, y')) y (Fin.tail hs))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E₂) ℝ (Fin.tail hs)).comp
            (fderiv ℝ (iteratedFDeriv ℝ r (fun y' ↦ H (p.1, y'))) p.2)) p.2 :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E₂) ℝ (Fin.tail hs)).hasFDerivAt.comp
          p.2 hdiff.hasFDerivAt
      rw [hclm.fderiv]; rfl
    rw [hfd_eq, ← fderiv_prod_snd_gen ((hK.contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by simp))]

private theorem fderiv_iteratedFDeriv_comm {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {r : ℕ} (hs : Fin r → E₂) {U : Set (E₁ × E₂)} (hU : IsOpen U) {H : E₁ × E₂ → ℝ}
    (hH : ContDiffOn ℝ ∞ H U) (x : E₁) (y : E₂) (hxy : (x, y) ∈ U) (v : E₁) :
    fderiv ℝ (fun x' ↦ iteratedFDeriv ℝ r (fun y' ↦ H (x', y')) y hs) x v =
      iteratedFDeriv ℝ r (fun y' ↦ fderiv ℝ (fun x' ↦ H (x', y')) x v) y hs := by
  induction r generalizing H y with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ r ih =>
    let K : E₁ × E₂ → ℝ := fun p ↦ iteratedFDeriv ℝ r (fun y' ↦ H (p.1, y')) p.2 (Fin.tail hs)
    have hK := contDiffOn_iteratedFDeriv_param (Fin.tail hs) hU hH
    have hK_at := hK.contDiffAt (hU.mem_nhds hxy)
    have hL_ev : (fun x' ↦ iteratedFDeriv ℝ (r + 1) (fun y' ↦ H (x', y')) y hs) =ᶠ[𝓝 x]
        fun x' ↦ fderiv ℝ K (x', y) ((0 : E₁), hs 0) := by
      filter_upwards [(by fun_prop : Continuous fun x' ↦ (x', y)).tendsto x (hU.mem_nhds hxy)]
        with x' hx'
      rw [iteratedFDeriv_succ_apply_left]
      have hcd : ContDiffAt ℝ (↑(r + 1) : ℕ∞ω) (fun y' ↦ H (x', y')) y :=
        (cd_snd_gen hU hH hx').of_le (by simp)
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ r (fun y' ↦ H (x', y'))) y :=
        (hcd.iteratedFDeriv_right (m := 1)
          (by simp only [Nat.cast_add, Nat.cast_one, add_comm]; exact le_rfl)).differentiableAt
          (by simp)
      have hclm : HasFDerivAt
          (fun z ↦ iteratedFDeriv ℝ r (fun y' ↦ H (x', y')) z (Fin.tail hs))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E₂) ℝ (Fin.tail hs)).comp
            (fderiv ℝ (iteratedFDeriv ℝ r (fun y' ↦ H (x', y'))) y)) y :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E₂) ℝ (Fin.tail hs)).hasFDerivAt.comp
          y hdiff.hasFDerivAt
      have h1 : (fderiv ℝ (iteratedFDeriv ℝ r (fun y' ↦ H (x', y'))) y (hs 0)) (Fin.tail hs) =
          fderiv ℝ (fun z ↦ iteratedFDeriv ℝ r (fun y' ↦ H (x', y')) z (Fin.tail hs)) y
            (hs 0) := by
        rw [hclm.fderiv]; rfl
      rw [h1, ← fderiv_prod_snd_gen ((hK.contDiffAt (hU.mem_nhds hx')).differentiableAt (by simp))]
    have hR_ev : (fun y' ↦ fderiv ℝ K (x, y') (v, (0 : E₂))) =ᶠ[𝓝 y]
        fun y' ↦ iteratedFDeriv ℝ r (fun z ↦ fderiv ℝ (fun x' ↦ H (x', z)) x v) y'
          (Fin.tail hs) := by
      filter_upwards [(by fun_prop : Continuous fun y' ↦ (x, y')).tendsto y (hU.mem_nhds hxy)]
        with y' hy'
      rw [← fderiv_prod_fst_gen ((hK.contDiffAt (hU.mem_nhds hy')).differentiableAt (by simp))]
      exact ih (Fin.tail hs) hH y' hy'
    have hH_fd : ContDiffOn ℝ ∞ (fun p : E₁ × E₂ ↦ fderiv ℝ (fun x' ↦ H (x', p.2)) p.1 v) U :=
      (contDiffOn_fderiv_apply_gen hU hH (v, 0)).congr fun p hp ↦
        fderiv_prod_fst_gen ((hH.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)) v
    have hclm (u : E₁ × E₂) : HasFDerivAt (fun p ↦ fderiv ℝ K p u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ K) (x, y))) (x, y) :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp (x, y)
        ((hK_at.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp)).hasFDerivAt
    rw [hL_ev.fderiv_eq, fderiv_prod_fst_gen (hclm _).differentiableAt, (hclm _).fderiv]
    change fderiv ℝ (fderiv ℝ K) (x, y) (v, 0) ((0 : E₁), hs 0) = _
    rw [hK_at.isSymmSndFDerivAt (by simp) (v, 0) ((0 : E₁), hs 0),
      ← show fderiv ℝ (fun y' ↦ fderiv ℝ K (x, y') (v, 0)) y (hs 0) =
        fderiv ℝ (fderiv ℝ K) (x, y) ((0 : E₁), hs 0) (v, 0) by
        rw [fderiv_prod_snd_gen (hclm _).differentiableAt, (hclm _).fderiv]; rfl,
      hR_ev.fderiv_eq, iteratedFDeriv_succ_apply_left]
    have hcd2 : ContDiffAt ℝ (↑(r + 1) : ℕ∞ω)
        (fun z ↦ fderiv ℝ (fun x' ↦ H (x', z)) x v) y :=
      (cd_snd_gen hU hH_fd hxy).of_le (by simp)
    have hdiff2 : DifferentiableAt ℝ
        (iteratedFDeriv ℝ r (fun z ↦ fderiv ℝ (fun x' ↦ H (x', z)) x v)) y :=
      (hcd2.iteratedFDeriv_right (m := 1)
        (by simp only [Nat.cast_add, Nat.cast_one, add_comm]; exact le_rfl)).differentiableAt
        (by simp)
    have hclm2 : HasFDerivAt (fun y' ↦ iteratedFDeriv ℝ r
        (fun z ↦ fderiv ℝ (fun x' ↦ H (x', z)) x v) y' (Fin.tail hs))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E₂) ℝ (Fin.tail hs)).comp
          (fderiv ℝ (iteratedFDeriv ℝ r (fun z ↦ fderiv ℝ (fun x' ↦ H (x', z)) x v)) y)) y :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E₂) ℝ (Fin.tail hs)).hasFDerivAt.comp
        y hdiff2.hasFDerivAt
    rw [hclm2.fderiv]; rfl

private theorem fderiv_iteratedFDeriv_comm_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (hs : Fin r → E) {s : Set E} (hs_open : IsOpen s) {G : E → ℝ}
    (hG : ContDiffOn ℝ ∞ G s) {y : E} (hy : y ∈ s) (v : E) :
    fderiv ℝ (fun y' ↦ iteratedFDeriv ℝ r G y' hs) y v =
      iteratedFDeriv ℝ r (fun z ↦ fderiv ℝ G z v) y hs := by
  let H : E × E → ℝ := G ∘ fun p ↦ p.1 + p.2
  have hcomm := fderiv_iteratedFDeriv_comm hs (hs_open.preimage (by fun_prop))
    (hG.comp (f := fun p : E × E ↦ p.1 + p.2) (by fun_prop) fun _ h ↦ h) 0 y
    (by simpa using hy) v
  have hL : (fun x' ↦ iteratedFDeriv ℝ r (fun y' ↦ H (x', y')) y hs) =
      fun x' ↦ iteratedFDeriv ℝ r G (x' + y) hs := by
    ext x'; simp only [H, Function.comp_apply]
    rw [show (fun y' ↦ G (x' + y')) = fun y' ↦ G (y' + x') from funext fun _ ↦ congrArg G
      (add_comm _ _), iteratedFDeriv_comp_add_right r x' y, add_comm y x']
  have hR : (fun y' ↦ fderiv ℝ (fun x' ↦ H (x', y')) 0 v) = fun y' ↦ fderiv ℝ G y' v := by
    ext y'; simpa [H] using congrArg (fun (L : E →L[ℝ] ℝ) ↦ L v)
      (fderiv_comp_add_right (f := G) (x := 0) y')
  dsimp only [H] at hL hR; rw [hL, hR] at hcomm
  have h0 : fderiv ℝ (fun x' ↦ iteratedFDeriv ℝ r G (x' + y) hs) 0 v =
      fderiv ℝ (fun y' ↦ iteratedFDeriv ℝ r G y' hs) y v := by
    simpa using congrArg (fun (L : E →L[ℝ] ℝ) ↦ L v)
      (fderiv_comp_add_right (f := fun y' ↦ iteratedFDeriv ℝ r G y' hs) (x := 0) y)
  exact h0.symm.trans hcomm

/-- Abstract Banach-space Ward-identity reduction for `iteratedFDeriv` of all orders `r ≥ 1`. -/
theorem ward_implies_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Set (E × E × ℝ)} (hU : IsOpen U) {F : E → E → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : E × E × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    (hward : ∀ (JB ρ : E) (α : ℝ), (JB, ρ, α) ∈ U → ∀ h : E,
      fderiv ℝ (fun JB' ↦ F JB' ρ α) JB h =
        -⟪JB, h⟫ + α * fderiv ℝ (fun ρ' ↦ F JB ρ' α) ρ h)
    {r : ℕ} (hr : 1 ≤ r) (hs : Fin r → E) {JB ρ : E} {α : ℝ} (hmem : (JB, ρ, α) ∈ U) :
    iteratedFDeriv ℝ r (fun JB' ↦ F JB' ρ α) JB hs =
      (if r = 1 then -⟪JB, hs ⟨0, hr⟩⟫ else
        if h2 : r = 2 then -⟪hs ⟨0, hr⟩, hs ⟨1, by omega⟩⟫ else 0) +
      α ^ r * iteratedFDeriv ℝ r (fun ρ' ↦ F JB ρ' α) ρ hs := by
  let Uα : Set (E × E) := {p | (p.1, p.2, α) ∈ U}
  have hUα : IsOpen Uα := hU.preimage (by fun_prop)
  have hFα : ContDiffOn ℝ ∞ (fun p : E × E ↦ F p.1 p.2 α) Uα :=
    hF.comp (f := fun p : E × E ↦ (p.1, p.2, α)) (by fun_prop) fun _ h ↦ h
  induction r generalizing JB ρ with
  | zero => omega
  | succ r ih =>
    have hsl := cd_fst_gen hUα hFα hmem
    have hsl_ρ := cd_snd_gen hUα hFα hmem
    have hsucc_apply (G : E → ℝ) (y : E) (hG : ContDiffAt ℝ (↑(r + 1) : ℕ∞ω) G y) :
        iteratedFDeriv ℝ (r + 1) G y hs =
          fderiv ℝ (fun z ↦ iteratedFDeriv ℝ r G z (Fin.tail hs)) y (hs 0) := by
      rw [iteratedFDeriv_succ_apply_left]
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ r G) y :=
        (hG.iteratedFDeriv_right (m := 1)
          (by simp only [Nat.cast_add, Nat.cast_one, add_comm]; exact le_rfl)).differentiableAt
          (by simp)
      have hclm : HasFDerivAt (fun z ↦ iteratedFDeriv ℝ r G z (Fin.tail hs))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E) ℝ (Fin.tail hs)).comp
            (fderiv ℝ (iteratedFDeriv ℝ r G) y)) y :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E) ℝ (Fin.tail hs)).hasFDerivAt.comp
          y hdiff.hasFDerivAt
      rw [hclm.fderiv]; rfl
    rw [hsucc_apply _ _ (hsl.of_le (by simp))]
    rcases r with _ | r0
    · rw [hsucc_apply _ _ (hsl_ρ.of_le (by simp))]
      simp only [iteratedFDeriv_zero_apply]
      simpa using hward JB ρ α hmem (hs 0)
    · have hr0 : 1 ≤ r0 + 1 := by omega
      have hsm_d : DifferentiableAt ℝ (fun z ↦ iteratedFDeriv ℝ (r0 + 1)
          (fun ρ' ↦ F z ρ' α) ρ (Fin.tail hs)) JB :=
        (cd_fst_gen hUα (contDiffOn_iteratedFDeriv_param (Fin.tail hs) hUα hFα)
          hmem).differentiableAt (by simp)
      have hev_nhd : ∀ᶠ z in 𝓝 JB, (z, ρ, α) ∈ U :=
        (by fun_prop : Continuous fun z ↦ (z, ρ, α)).tendsto JB (hU.mem_nhds hmem)
      have hderiv_step : fderiv ℝ (fun z ↦ iteratedFDeriv ℝ (r0 + 1) (fun JB' ↦ F JB' ρ α) z
            (Fin.tail hs)) JB (hs 0) =
          (if h2 : r0 + 2 = 2 then -⟪hs ⟨0, hr⟩, hs ⟨1, by omega⟩⟫ else 0) +
          α ^ (r0 + 1) * fderiv ℝ (fun z ↦ iteratedFDeriv ℝ (r0 + 1)
            (fun ρ' ↦ F z ρ' α) ρ (Fin.tail hs)) JB (hs 0) := by
        by_cases h0 : r0 = 0
        · subst h0
          have hev : (fun z ↦ iteratedFDeriv ℝ 1 (fun JB' ↦ F JB' ρ α) z (Fin.tail hs)) =ᶠ[𝓝 JB]
              fun z ↦ -⟪z, hs 1⟫ +
                α * iteratedFDeriv ℝ 1 (fun ρ' ↦ F z ρ' α) ρ (Fin.tail hs) := by
            filter_upwards [hev_nhd] with z hz
            simpa [Fin.tail] using ih hr0 (Fin.tail hs) hz
          have hlin_neg : HasFDerivAt (fun z : E ↦ -⟪z, hs 1⟫) (-innerSL ℝ (hs 1)) JB := by
            have hL : (fun z : E ↦ -⟪z, hs 1⟫) = ⇑(-innerSL ℝ (hs 1)) := by
              ext z; simp [innerSL_apply_apply, real_inner_comm]
            rw [hL]; exact ContinuousLinearMap.hasFDerivAt _
          have hfd := hlin_neg.add (hsm_d.hasFDerivAt.const_mul α)
          rw [hev.fderiv_eq]
          rw [show (fun z ↦ -⟪z, hs 1⟫ + α * iteratedFDeriv ℝ 1 (fun ρ' ↦ F z ρ' α) ρ
            (Fin.tail hs)) = (fun z ↦ -⟪z, hs 1⟫) + fun y ↦ α * iteratedFDeriv ℝ (0 + 1)
              (fun ρ' ↦ F y ρ' α) ρ (Fin.tail hs) from rfl, hfd.fderiv]
          simp [innerSL_apply_apply, real_inner_comm]
        · let c₀ : ℝ := if h2 : r0 + 1 = 2 then -⟪(Fin.tail hs) ⟨0, hr0⟩,
              (Fin.tail hs) ⟨1, by omega⟩⟫ else 0
          have hev : (fun z ↦ iteratedFDeriv ℝ (r0 + 1) (fun JB' ↦ F JB' ρ α) z
                (Fin.tail hs)) =ᶠ[𝓝 JB]
              fun z ↦ c₀ + α ^ (r0 + 1) *
                iteratedFDeriv ℝ (r0 + 1) (fun ρ' ↦ F z ρ' α) ρ (Fin.tail hs) := by
            filter_upwards [hev_nhd] with z hz
            simpa [c₀, h0] using ih hr0 (Fin.tail hs) hz
          rw [hev.fderiv_eq, ((hsm_d.hasFDerivAt.const_mul (α ^ (r0 + 1))).const_add c₀).fderiv]
          simp [h0]
      have hev_ρ : (fun ρ' ↦ fderiv ℝ (fun z ↦ F z ρ' α) JB (hs 0)) =ᶠ[𝓝 ρ]
          fun ρ' ↦ -⟪JB, hs 0⟫ + α * fderiv ℝ (fun r ↦ F JB r α) ρ' (hs 0) := by
        filter_upwards [(by fun_prop : Continuous fun ρ' ↦ (JB, ρ', α)).tendsto ρ
          (hU.mem_nhds hmem)] with ρ' hρ'; exact hward JB ρ' α hρ' (hs 0)
      have hρ_open : IsOpen {ρ' | (JB, ρ', α) ∈ U} := hU.preimage (by fun_prop)
      have hρ_cd : ContDiffOn ℝ ∞ (fun ρ' ↦ F JB ρ' α) {ρ' | (JB, ρ', α) ∈ U} :=
        hFα.comp (f := fun ρ' ↦ (JB, ρ')) (by fun_prop) fun _ h ↦ h
      have hfd_sl := (contDiffOn_fderiv_apply_gen hρ_open hρ_cd (hs 0)).contDiffAt
        (hρ_open.mem_nhds hmem)
      rw [hderiv_step, fderiv_iteratedFDeriv_comm (Fin.tail hs) hUα hFα JB ρ hmem (hs 0)]
      have hcongr : iteratedFDeriv ℝ (r0 + 1) (fun y' ↦ fderiv ℝ (fun x' ↦ F x' y' α) JB (hs 0))
          ρ (Fin.tail hs) =
          iteratedFDeriv ℝ (r0 + 1) (fun ρ' ↦ -⟪JB, hs 0⟫ +
            α * fderiv ℝ (fun r ↦ F JB r α) ρ' (hs 0)) ρ (Fin.tail hs) := by
        simp only [(hev_ρ.iteratedFDeriv ℝ (r0 + 1)).eq_of_nhds]
      rw [hcongr]
      have hadd_fd : iteratedFDeriv ℝ (r0 + 1)
          (fun ρ' ↦ -⟪JB, hs 0⟫ + α * fderiv ℝ (fun r ↦ F JB r α) ρ' (hs 0)) ρ =
          iteratedFDeriv ℝ (r0 + 1) (fun _ : E ↦ -⟪JB, hs 0⟫) ρ +
          iteratedFDeriv ℝ (r0 + 1) (fun ρ' ↦ α * fderiv ℝ (fun r ↦ F JB r α) ρ' (hs 0)) ρ :=
        iteratedFDeriv_add_apply contDiffAt_const ((contDiffAt_const.mul hfd_sl).of_le (by simp))
      rw [hadd_fd, add_apply,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r0), Pi.zero_apply,
        zero_apply, zero_add]
      have hsmul_fd : iteratedFDeriv ℝ (r0 + 1)
          (fun ρ' ↦ α * fderiv ℝ (fun r ↦ F JB r α) ρ' (hs 0)) ρ (Fin.tail hs) =
          α * iteratedFDeriv ℝ (r0 + 1) (fun ρ' ↦ fderiv ℝ (fun r ↦ F JB r α) ρ' (hs 0)) ρ
            (Fin.tail hs) := by
        simpa [Pi.smul_def] using congrFun (congrArg DFunLike.coe
          (iteratedFDeriv_const_smul_apply (hfd_sl.of_le (by simp)) (a := α))) (Fin.tail hs)
      rw [hsmul_fd, ← fderiv_iteratedFDeriv_comm_self (Fin.tail hs) hρ_open hρ_cd hmem (hs 0),
        ← hsucc_apply (fun ρ' ↦ F JB ρ' α) ρ (hsl_ρ.of_le (by simp))]
      simp only [show r0 + 2 ≠ 1 by omega, ↓reduceIte]; ring

end ContinuumMasterEquation

section ContinuumMasterEquationResults

variable {d : ℕ} {Φ : Type*} [MeasurableSpace Φ] (μφ : Measure Φ)
  (S : Φ → ℝ) (φField O : Φ → L2Rd d)

private theorem cont_master_lhs_reduction {r : ℕ} (hr : 1 ≤ r) (hs : Fin r → L2Rd d)
    {c : ℝ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0)
    (hev : (fun α ↦ iteratedFDeriv ℝ r
        (fun JB ↦ continuumWB d μφ S φField O 0 JB α) 0 hs) =ᶠ[𝓝 0]
      fun α ↦ c + α ^ r * g α) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦ (-1 : ℝ) ^ (r - 1) *
        iteratedFDeriv ℝ r (fun JB ↦ continuumWB d μφ S φField O 0 JB α) 0 hs) 0 =
      (-1 : ℝ) ^ (r - 1) * g 0 := by
  have hcd : ContDiffAt ℝ (↑r)
      (fun α ↦ iteratedFDeriv ℝ r (fun JB ↦ continuumWB d μφ S φField O 0 JB α) 0 hs) 0 :=
    ((contDiffAt_const.add
      ((by fun_prop : ContDiffAt ℝ ∞ (fun α : ℝ ↦ α ^ r) 0).mul hg)).of_le
      (by simp)).congr_of_eventuallyEq hev
  have hpow : (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦ c + α ^ r * g α) 0 = g 0 := by
    rw [iteratedDeriv_const_add (by omega : 0 < r), iteratedDeriv_fun_mul
      (by fun_prop : ContDiffAt ℝ (↑r) (fun α : ℝ ↦ α ^ r) 0) (hg.of_le (by simp)),
      Finset.sum_eq_single r (fun k hk _ ↦ by rw [iteratedDeriv_pow,
        zero_pow (Nat.sub_ne_zero_of_lt (by have := Finset.mem_range.mp hk; omega)),
        mul_zero, mul_zero, zero_mul])
        (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim)]
    simp only [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_zero]
    exact inv_mul_cancel_left₀ (by positivity) _
  rw [iteratedDeriv_const_mul (c := (-1 : ℝ) ^ (r - 1)) hcd, mul_left_comm,
    hev.iteratedDeriv_eq r, hpow]

private theorem contDiffAt_iteratedFDeriv_slice {r : ℕ} (hs : Fin r → L2Rd d)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (G : L2Rd d → L2Rd d → ℝ → ℝ)
    (hG : ContDiffOn ℝ ∞ (fun p : L2Rd d × L2Rd d × ℝ ↦ G p.1 p.2.1 p.2.2)
      (continuumExpMomentDomain d δ η)) :
    ContDiffAt ℝ ∞ (fun α : ℝ ↦ iteratedFDeriv ℝ r (fun ρ ↦ G 0 ρ α) 0 hs) 0 := by
  let U' : Set (ℝ × L2Rd d) := {q | ((0 : L2Rd d), q.2, q.1) ∈ continuumExpMomentDomain d δ η}
  have hU' : IsOpen U' := (isOpen_continuumExpMomentDomain d δ η).preimage (by fun_prop)
  have hparam := contDiffOn_iteratedFDeriv_param hs hU'
    (hG.comp (f := fun q : ℝ × L2Rd d ↦ ((0 : L2Rd d), q.2, q.1)) (by fun_prop) fun _ h ↦ h)
  exact (hparam.comp (s := {α : ℝ | (α, (0 : L2Rd d)) ∈ U'})
    (f := fun α : ℝ ↦ (α, (0 : L2Rd d))) (by fun_prop) fun _ h ↦ h).contDiffAt
    ((hU'.preimage (by fun_prop : Continuous fun α : ℝ ↦ (α, (0 : L2Rd d)))).mem_nhds
      (by simp [U', mem_continuumExpMomentDomain, hδ, hη]))

private theorem iteratedFDeriv_comp_smul_banach {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} (hs : Fin r → E) (α : ℝ) {s : Set E} (hs_open : IsOpen s)
    {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F s) {y : E} (hy : α • y ∈ s) :
    iteratedFDeriv ℝ r (fun w ↦ F (α • w)) y hs = α ^ r * iteratedFDeriv ℝ r F (α • y) hs := by
  induction r generalizing y with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ r ih =>
    have hcd_comp : ContDiffAt ℝ ∞ (fun w ↦ F (α • w)) y :=
      (hF.contDiffAt (hs_open.mem_nhds hy)).comp y
        (by fun_prop : ContDiffAt ℝ ∞ (fun w : E ↦ α • w) y)
    have hcd_at : ContDiffAt ℝ ∞ F (α • y) := hF.contDiffAt (hs_open.mem_nhds hy)
    have hsucc (G : E → ℝ) (z : E) (hG : ContDiffAt ℝ (↑(r + 1) : ℕ∞ω) G z) :
        iteratedFDeriv ℝ (r + 1) G z hs =
          fderiv ℝ (fun w ↦ iteratedFDeriv ℝ r G w (Fin.tail hs)) z (hs 0) := by
      rw [iteratedFDeriv_succ_apply_left]
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ r G) z :=
        (hG.iteratedFDeriv_right (m := 1)
          (by simp only [Nat.cast_add, Nat.cast_one, add_comm]; exact le_rfl)).differentiableAt
          (by simp)
      have hclm : HasFDerivAt (fun w ↦ iteratedFDeriv ℝ r G w (Fin.tail hs))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E) ℝ (Fin.tail hs)).comp
            (fderiv ℝ (iteratedFDeriv ℝ r G) z)) z :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ E) ℝ (Fin.tail hs)).hasFDerivAt.comp
          z hdiff.hasFDerivAt
      rw [hclm.fderiv]; rfl
    rw [hsucc _ y (hcd_comp.of_le (by simp)), hsucc _ (α • y) (hcd_at.of_le (by simp))]
    have hev : (fun w ↦ iteratedFDeriv ℝ r (fun z ↦ F (α • z)) w (Fin.tail hs)) =ᶠ[𝓝 y]
        fun w ↦ α ^ r * iteratedFDeriv ℝ r F (α • w) (Fin.tail hs) := by
      filter_upwards [(by fun_prop : Continuous fun w : E ↦ α • w).tendsto y
        (hs_open.mem_nhds hy)] with w hw
      exact ih (Fin.tail hs) hw
    have hparam : ContDiffOn ℝ ∞ (fun p : E × E ↦ iteratedFDeriv ℝ r (fun z ↦ F z) p.2
        (Fin.tail hs)) (Set.univ ×ˢ s) :=
      contDiffOn_iteratedFDeriv_param (Fin.tail hs) (isOpen_univ.prod hs_open)
        (hF.comp contDiff_snd.contDiffOn fun _ h ↦ h.2)
    have hG_diff : DifferentiableAt ℝ (fun w ↦ iteratedFDeriv ℝ r F w (Fin.tail hs)) (α • y) :=
      ((hparam.comp (f := fun w : E ↦ ((0 : E), w)) (by fun_prop)
        fun _ h ↦ ⟨trivial, h⟩).contDiffAt (hs_open.mem_nhds hy)).differentiableAt (by simp)
    have hfd : HasFDerivAt (fun w ↦ α ^ r * iteratedFDeriv ℝ r F (α • w) (Fin.tail hs))
        (α ^ r • (fderiv ℝ (fun w ↦ iteratedFDeriv ℝ r F w (Fin.tail hs)) (α • y)).comp
          (α • ContinuousLinearMap.id ℝ E)) y :=
      (hG_diff.hasFDerivAt.comp y (α • ContinuousLinearMap.id ℝ E).hasFDerivAt).const_mul (α ^ r)
    rw [hev.fderiv_eq, hfd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, pow_succ]
    ring

variable {μφ S φField O}

/-- **Continuum Master Equation via Ward Identity (Eq. (10))**:
For all `r ≥ 1` and all test functions `h_1, …, h_r ∈ L²(ℝ^d)`:
`(r!)⁻¹ (∂/∂α)^r|_{α=0} (-1)^{r-1} D^r_{J_B} W_B[0, 0, α](h_1, …, h_r) =
  (-1)^{r-1} D^r_ρ W[0, 0](h_1, …, h_r)`. -/
theorem continuum_master_equation_from_ward (hS : AEStronglyMeasurable S μφ)
    (hφF : AEStronglyMeasurable φField μφ) (hO : AEStronglyMeasurable O μφ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hint : ∀ k : ℕ, Integrable (fun φ : Φ ↦ (1 + (‖φField φ‖ + ‖O φ‖)) ^ k *
      rexp (-S φ + (δ ^ 2 / 2) * ‖O φ‖ ^ 2 + η * (‖φField φ‖ + ‖O φ‖))) μφ)
    (hμφ : μφ ≠ 0) {r : ℕ} (hr : 1 ≤ r) (hs : Fin r → L2Rd d) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦ (-1 : ℝ) ^ (r - 1) *
        iteratedFDeriv ℝ r (fun JB ↦ continuumWB d μφ S φField O 0 JB α) 0 hs) 0 =
      (-1 : ℝ) ^ (r - 1) * iteratedFDeriv ℝ r (fun ρ ↦ continuumW d μφ S φField O 0 ρ) 0 hs := by
  let U : Set (L2Rd d × L2Rd d × ℝ) :=
    {p | ((0 : L2Rd d), p.1, p.2.1, p.2.2) ∈ continuumExtMomentDomain d δ η}
  have hU : IsOpen U := (isOpen_continuumExtMomentDomain d δ η).preimage (by fun_prop)
  have hF : ContDiffOn ℝ ∞ (fun p : L2Rd d × L2Rd d × ℝ ↦
      continuumW'B d μφ S φField O 0 p.1 p.2.1 p.2.2) U :=
    (contDiffOn_continuumW'B hS hφF hO hδ hη hint hμφ).comp
      (f := fun p : L2Rd d × L2Rd d × ℝ ↦ ((0 : L2Rd d), p.1, p.2.1, p.2.2)) (by fun_prop)
      fun _ h ↦ h
  have hev : (fun α ↦ iteratedFDeriv ℝ r (fun JB ↦ continuumWB d μφ S φField O 0 JB α) 0 hs)
      =ᶠ[𝓝 0] fun α ↦ (if r = 1 then 0 else
        if h2 : r = 2 then -⟪hs ⟨0, hr⟩, hs ⟨1, by omega⟩⟫ else 0) +
        α ^ r * iteratedFDeriv ℝ r (fun ρ ↦ continuumW'B d μφ S φField O 0 0 ρ α) 0 hs := by
    filter_upwards [(by fun_prop : Continuous fun α : ℝ ↦
      ((0 : L2Rd d), (0 : L2Rd d), α)).tendsto 0
        (hU.mem_nhds (by simp [U, mem_continuumExtMomentDomain, hδ, hη]))] with α hα
    have hfun : (fun JB ↦ continuumW'B d μφ S φField O 0 JB 0 α) =
        fun JB ↦ continuumWB d μφ S φField O 0 JB α :=
      funext fun JB ↦ (continuumWB_def d μφ S φField O 0 JB α).symm
    simpa [hfun] using ward_implies_iteratedFDeriv hU hF (fun JB ρ α hm h ↦ by
      linarith [continuum_ward_identity_W'B_fderiv hS hφF hO hδ hη hint hμφ hm h]) hr hs hα
  have hg_cd := contDiffAt_iteratedFDeriv_slice hs hδ hη
    (fun Jφ ρ α ↦ continuumW'B d μφ S φField O Jφ 0 ρ α)
    ((contDiffOn_continuumW'B hS hφF hO hδ hη hint hμφ).comp
      (f := fun p : L2Rd d × L2Rd d × ℝ ↦ (p.1, (0 : L2Rd d), p.2.1, p.2.2)) (by fun_prop)
      fun p hp ↦ (mem_continuumExtMomentDomain d).mpr
        ⟨((mem_continuumExpMomentDomain d).mp hp).1, by
          simpa using ((mem_continuumExpMomentDomain d).mp hp).2.1,
          ((mem_continuumExpMomentDomain d).mp hp).2.2⟩)
  rw [cont_master_lhs_reduction μφ S φField O hr hs hg_cd hev,
    show (fun ρ ↦ continuumW'B d μφ S φField O 0 0 ρ 0) =
      fun ρ ↦ continuumW d μφ S φField O 0 ρ from
      funext fun ρ ↦ continuumW'B_zero_alpha d μφ S φField O 0 ρ]

/-- **Continuum Master Equation via Exact Gaussian Elimination (Eq. (10))**. -/
theorem continuum_master_equation_from_gaussian (hS : AEStronglyMeasurable S μφ)
    (hφF : AEStronglyMeasurable φField μφ) (hO : AEStronglyMeasurable O μφ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hint : ∀ k : ℕ, Integrable (fun φ : Φ ↦ (1 + (‖φField φ‖ + ‖O φ‖)) ^ k *
      rexp (-S φ + (δ ^ 2 / 2) * ‖O φ‖ ^ 2 + η * (‖φField φ‖ + ‖O φ‖))) μφ)
    (hμφ : μφ ≠ 0) {r : ℕ} (hr : 1 ≤ r) (hs : Fin r → L2Rd d) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦ (-1 : ℝ) ^ (r - 1) *
        iteratedFDeriv ℝ r (fun JB ↦ continuumWB d μφ S φField O 0 JB α) 0 hs) 0 =
      (-1 : ℝ) ^ (r - 1) * iteratedFDeriv ℝ r (fun ρ ↦ continuumW d μφ S φField O 0 ρ) 0 hs := by
  let c := iteratedFDeriv ℝ r (fun JB : L2Rd d ↦ -(1 / 2 : ℝ) * ‖JB‖ ^ 2) 0 hs
  have hev : (fun α ↦ iteratedFDeriv ℝ r (fun JB ↦ continuumWB d μφ S φField O 0 JB α) 0 hs)
      =ᶠ[𝓝 0] fun α ↦ c + α ^ r *
        iteratedFDeriv ℝ r (fun ρ ↦ continuumWMod d μφ S φField O 0 ρ α) 0 hs := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with α hα
    have hα' : |α| < δ := by simpa [Real.dist_eq] using hα
    have hs_open : IsOpen {ρ : L2Rd d | (0, ρ, α) ∈ continuumExpMomentDomain d δ η} :=
      (isOpen_continuumExpMomentDomain d δ η).preimage (by fun_prop)
    have hW_cd : ContDiffOn ℝ ∞ (fun ρ ↦ continuumWMod d μφ S φField O 0 ρ α)
        {ρ | (0, ρ, α) ∈ continuumExpMomentDomain d δ η} :=
      (contDiffOn_continuumWMod hS hφF hO hδ hη hint hμφ).comp (f := fun ρ ↦ (0, ρ, α))
        (by fun_prop) fun _ h ↦ h
    have hJB_ev : (fun JB ↦ continuumWB d μφ S φField O 0 JB α) =ᶠ[𝓝 0]
        fun JB ↦ -(1 / 2 : ℝ) * ‖JB‖ ^ 2 + continuumWMod d μφ S φField O 0 (α • JB) α := by
      filter_upwards [(by fun_prop : Continuous fun JB : L2Rd d ↦
        ((0 : L2Rd d), JB, (0 : L2Rd d), α)).tendsto 0
          ((isOpen_continuumExtMomentDomain d δ η).mem_nhds
            (by simp [mem_continuumExtMomentDomain, hη, hα']))] with JB hJB
      have hJB' := (mem_continuumExtMomentDomain d).mp hJB
      rw [continuumWB_def]
      rw [continuumW'B_eq d μφ S φField O 0 JB 0 α
        (continuumUnnormZMod_pos hS hφF hO hδ hint
          ((mem_continuumExpMomentDomain d).mpr ⟨hJB'.1, hJB'.2.1, hJB'.2.2⟩) hμφ)
        (continuumPartitionMod_pos hS hφF hO hδ hη hint hJB'.2.2 hμφ), zero_add]
    have hy0 : α • (0 : L2Rd d) ∈ {ρ | (0, ρ, α) ∈ continuumExpMomentDomain d δ η} := by
      simpa only [smul_zero] using
        (by simp [mem_continuumExpMomentDomain, hη, hα'] : (0 : L2Rd d) ∈ _)
    have hsm_cd : ContDiffAt ℝ (↑r)
        (fun JB : L2Rd d ↦ continuumWMod d μφ S φField O 0 (α • JB) α) 0 :=
      ((hW_cd.contDiffAt (hs_open.mem_nhds hy0)).comp 0
        (by fun_prop : ContDiffAt ℝ ∞ (fun JB : L2Rd d ↦ α • JB) 0)).of_le (by simp)
    have hq_cd : ContDiffAt ℝ (↑r) (fun JB : L2Rd d ↦ -(1 / 2 : ℝ) * ‖JB‖ ^ 2) 0 :=
      (contDiff_const.mul (contDiff_id.norm_sq ℝ)).contDiffAt
    have hadd_fn :
        (fun JB : L2Rd d ↦ -(1 / 2 : ℝ) * ‖JB‖ ^ 2 + continuumWMod d μφ S φField O 0 (α • JB) α) =
        (fun JB : L2Rd d ↦ -(1 / 2 : ℝ) * ‖JB‖ ^ 2) +
          fun JB : L2Rd d ↦ continuumWMod d μφ S φField O 0 (α • JB) α := rfl
    rw [(hJB_ev.iteratedFDeriv ℝ r).eq_of_nhds, hadd_fn,
      iteratedFDeriv_add_apply hq_cd hsm_cd, add_apply,
      iteratedFDeriv_comp_smul_banach hs α hs_open hW_cd hy0, smul_zero]
  rw [cont_master_lhs_reduction μφ S φField O hr hs
    (contDiffAt_iteratedFDeriv_slice hs hδ hη (continuumWMod d μφ S φField O)
      (contDiffOn_continuumWMod hS hφF hO hδ hη hint hμφ)) hev]
  have hg0 : (fun ρ : L2Rd d ↦ continuumWMod d μφ S φField O 0 ρ 0) =
      fun ρ ↦ continuumW d μφ S φField O 0 ρ :=
    funext fun ρ ↦ continuumWMod_zero_alpha d μφ S φField O 0 ρ
  rw [hg0]

end ContinuumMasterEquationResults

section ContinuumEffectiveActionGamma

variable {d : ℕ} {Φ : Type*} [MeasurableSpace Φ] (μφ : Measure Φ)
  (S : Φ → ℝ) (φField O : Φ → L2Rd d)

/-- Continuum 1PI effective action `Γ'_B[φ, B, ρ, α]` via Legendre transform on `L²(ℝ^d)`
(Eq. (26)):
`Γ'_B[φ, B, ρ, α] = sup_{(J_φ, J_B) ∈ D} (W'_B[J_φ, J_B, ρ, α] - ⟨J_φ, φ⟩ - ⟨J_B, B⟩)`. -/
noncomputable def continuumGamma'B (δ η : ℝ) (φ B ρ : L2Rd d) (α : ℝ) : ℝ :=
  sSup {y | ∃ Jφ JB : L2Rd d, (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ η ∧
    y = continuumW'B d μφ S φField O Jφ JB ρ α - (⟪Jφ, φ⟫ + ⟪JB, B⟫)}

theorem continuumGamma'B_def (δ η : ℝ) :
    continuumGamma'B μφ S φField O δ η = fun φ B ρ α ↦
      sSup {y | ∃ Jφ JB : L2Rd d, (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ η ∧
        y = continuumW'B d μφ S φField O Jφ JB ρ α - (⟪Jφ, φ⟫ + ⟪JB, B⟫)} := by rfl

private lemma fderiv_quad_expand_gen {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H × H × H × ℝ → ℝ} {q : H × H × H × ℝ}
    (hF : DifferentiableAt ℝ F q) (δ : H × H × H × ℝ) :
    fderiv ℝ F q δ =
      fderiv ℝ (fun Jφ ↦ F (Jφ, q.2.1, q.2.2.1, q.2.2.2)) q.1 δ.1 +
      fderiv ℝ (fun JB ↦ F (q.1, JB, q.2.2.1, q.2.2.2)) q.2.1 δ.2.1 +
      fderiv ℝ (fun ρ ↦ F (q.1, q.2.1, ρ, q.2.2.2)) q.2.2.1 δ.2.2.1 +
      fderiv ℝ (fun α ↦ F (q.1, q.2.1, q.2.2.1, α)) q.2.2.2 δ.2.2.2 := by
  have hd : δ = (δ.1, (0, (0, 0))) + (0, (δ.2.1, (0, 0))) +
      (0, (0, (δ.2.2.1, 0))) + (0, (0, (0, δ.2.2.2))) := by ext <;> simp
  have h234 : DifferentiableAt ℝ (fun p : H × H × ℝ ↦ F (q.1, p)) (q.2.1, q.2.2.1, q.2.2.2) :=
    hF.comp _ (by fun_prop : DifferentiableAt ℝ (fun p : H × H × ℝ ↦ (q.1, p)) _)
  have h34 : DifferentiableAt ℝ (fun p : H × ℝ ↦ F (q.1, q.2.1, p)) (q.2.2.1, q.2.2.2) :=
    h234.comp _ (by fun_prop : DifferentiableAt ℝ (fun p : H × ℝ ↦ (q.2.1, p)) _)
  have h1 : fderiv ℝ F q (δ.1, (0, (0, 0))) =
      fderiv ℝ (fun Jφ ↦ F (Jφ, q.2.1, q.2.2.1, q.2.2.2)) q.1 δ.1 :=
    (fderiv_prod_fst_gen hF δ.1).symm
  have h2 : fderiv ℝ F q (0, (δ.2.1, (0, 0))) =
      fderiv ℝ (fun JB ↦ F (q.1, JB, q.2.2.1, q.2.2.2)) q.2.1 δ.2.1 :=
    (fderiv_prod_snd_gen hF (δ.2.1, (0, 0))).symm.trans (fderiv_prod_fst_gen h234 δ.2.1).symm
  have h3 : fderiv ℝ F q (0, (0, (δ.2.2.1, 0))) =
      fderiv ℝ (fun ρ ↦ F (q.1, q.2.1, ρ, q.2.2.2)) q.2.2.1 δ.2.2.1 :=
    (fderiv_prod_snd_gen hF (0, (δ.2.2.1, 0))).symm.trans
      ((fderiv_prod_snd_gen h234 (δ.2.2.1, 0)).symm.trans (fderiv_prod_fst_gen h34 δ.2.2.1).symm)
  have h4 : fderiv ℝ F q (0, (0, (0, δ.2.2.2))) =
      fderiv ℝ (fun α ↦ F (q.1, q.2.1, q.2.2.1, α)) q.2.2.2 δ.2.2.2 :=
    (fderiv_prod_snd_gen hF (0, (0, δ.2.2.2))).symm.trans
      ((fderiv_prod_snd_gen h234 (0, δ.2.2.2)).symm.trans (fderiv_prod_snd_gen h34 δ.2.2.2).symm)
  conv_lhs => rw [hd]
  rw [map_add, map_add, map_add, h1, h2, h3, h4]

private lemma continuumExtMomentDomain_slice_convex {δ η : ℝ} {Jφ₀ JB₀ Jφ₁ JB₁ ρ : L2Rd d}
    {α : ℝ} (h0 : (Jφ₀, JB₀, ρ, α) ∈ continuumExtMomentDomain d δ η)
    (h1 : (Jφ₁, JB₁, ρ, α) ∈ continuumExtMomentDomain d δ η) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Jφ₀ + t • (Jφ₁ - Jφ₀), JB₀ + t • (JB₁ - JB₀), ρ, α) ∈ continuumExtMomentDomain d δ η := by
  have hseg (a b : L2Rd d) (ha : ‖a‖ < η) (hb : ‖b‖ < η) : ‖a + t • (b - a)‖ < η := by
    have heq : a + t • (b - a) = (1 - t) • a + t • b := by module
    rw [heq]
    have htri : ‖(1 - t) • a + t • b‖ ≤ (1 - t) * ‖a‖ + t * ‖b‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0])
    have hlt : (1 - t) * ‖a‖ + t * ‖b‖ < η := by
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simpa using ha
      · nlinarith
    exact htri.trans_lt hlt
  have h0' := (mem_continuumExtMomentDomain d).mp h0
  have h1' := (mem_continuumExtMomentDomain d).mp h1
  have hρ_eq : ρ + α • (JB₀ + t • (JB₁ - JB₀)) =
      (ρ + α • JB₀) + t • ((ρ + α • JB₁) - (ρ + α • JB₀)) := by module
  refine (mem_continuumExtMomentDomain d).mpr ⟨hseg _ _ h0'.1 h1'.1, ?_, h0'.2.2⟩
  rw [hρ_eq]
  exact hseg _ _ h0'.2.1 h1'.2.1

section ContinuumGammaAnal
variable {μφ S φField O}
  (hS : AEStronglyMeasurable S μφ) (hφF : AEStronglyMeasurable φField μφ)
  (hO : AEStronglyMeasurable O μφ)
  {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
  (hint : ∀ k : ℕ, Integrable (fun φ : Φ ↦ (1 + (‖φField φ‖ + ‖O φ‖)) ^ k *
    rexp (-S φ + (δ ^ 2 / 2) * ‖O φ‖ ^ 2 + η * (‖φField φ‖ + ‖O φ‖))) μφ)
  (hμφ : μφ ≠ 0)
include hS hφF hO hδ hη hint hμφ

private lemma line_slice_second_deriv_neg_continuumW'B
    {Jφ₀ JB₀ ρ₀ u v : L2Rd d} {α₀ : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hsub : ∀ t ∈ I, (Jφ₀ + t • u, JB₀ + t • v, ρ₀, α₀) ∈ continuumExtMomentDomain d δ η)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    let h : ℝ → ℝ := fun t ↦ -continuumW'B d μφ S φField O (Jφ₀ + t • u) (JB₀ + t • v) ρ₀ α₀
    DifferentiableAt ℝ h t₀ ∧ DifferentiableAt ℝ (deriv h) t₀ ∧ 0 ≤ deriv (deriv h) t₀ := by
  let L_fn : Φ → ℝ := fun φ ↦ ⟪u, φField φ⟫ + α₀ * ⟪v, O φ⟫
  let M : Φ → ℝ := fun φ ↦ ‖φField φ‖ + ‖O φ‖
  let E_dom : Φ → ℝ := fun φ ↦
    rexp (-S φ + (δ ^ 2 / 2) * ‖O φ‖ ^ 2 + η * M φ)
  let w : ℝ → Φ → ℝ := fun t φ ↦
    rexp (-(continuumModifiedAction d S O α₀ φ + ⟪Jφ₀ + t • u, φField φ⟫ +
      ⟪ρ₀ + α₀ • (JB₀ + t • v), O φ⟫))
  have hw_eq (t φ) : w t φ =
      rexp (-(continuumModifiedAction d S O α₀ φ + ⟪Jφ₀, φField φ⟫ +
        ⟪ρ₀ + α₀ • JB₀, O φ⟫) - t * L_fn φ) := by
    simp only [w, L_fn, inner_add_left, real_inner_smul_left, smul_add, smul_smul]; ring_nf
  have hw_unnorm (t : ℝ) :
      continuumUnnormZMod d μφ S φField O (Jφ₀ + t • u) (ρ₀ + α₀ • (JB₀ + t • v)) α₀ =
        ∫ φ, w t φ ∂μφ :=
    continuumUnnormZMod_def d μφ S φField O (Jφ₀ + t • u) (ρ₀ + α₀ • (JB₀ + t • v)) α₀
  have hL_meas : AEStronglyMeasurable L_fn μφ :=
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
      hφF).add (((continuous_inner.comp
        (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable hO).const_mul α₀)
  have hma_meas : AEStronglyMeasurable (continuumModifiedAction d S O α₀) μφ := by
    have hma_eq : continuumModifiedAction d S O α₀ =
        fun φ ↦ S φ - (α₀ ^ 2 / 2 : ℝ) * ‖O φ‖ ^ 2 :=
      funext fun φ ↦ continuumModifiedAction_def d S O α₀ φ
    rw [hma_eq]
    exact hS.sub
      ((((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable hO).const_mul _)
  have hw_meas (t : ℝ) : AEStronglyMeasurable (w t) μφ := by
    have ht_meas : AEStronglyMeasurable (fun φ : Φ ↦ -(continuumModifiedAction d S O α₀ φ +
        ⟪Jφ₀ + t • u, φField φ⟫ + ⟪ρ₀ + α₀ • (JB₀ + t • v), O φ⟫)) μφ :=
      ((hma_meas.add ((continuous_inner.comp
        ((continuous_const (y := Jφ₀ + t • u)).prodMk continuous_id)).comp_aestronglyMeasurable
        hφF)).add ((continuous_inner.comp
        ((continuous_const (y := ρ₀ + α₀ • (JB₀ + t • v))).prodMk
          continuous_id)).comp_aestronglyMeasurable hO)).neg
    exact continuous_exp.comp_aestronglyMeasurable ht_meas
  let K : ℝ := ‖u‖ + |α₀| * ‖v‖
  have hK : 0 ≤ K := by positivity
  have hL_bd (φ : Φ) : |L_fn φ| ≤ K * (1 + M φ) := by
    have h1 : |⟪u, φField φ⟫| ≤ ‖u‖ * ‖φField φ‖ := abs_real_inner_le_norm _ _
    have h2 : |⟪v, O φ⟫| ≤ ‖v‖ * ‖O φ‖ := abs_real_inner_le_norm _ _
    have hM1 : ‖φField φ‖ ≤ M φ := le_add_of_nonneg_right (norm_nonneg _)
    have hM2 : ‖O φ‖ ≤ M φ := le_add_of_nonneg_left (norm_nonneg _)
    have hM : 0 ≤ M φ := by positivity
    calc |L_fn φ| ≤ |⟪u, φField φ⟫| + |α₀ * ⟪v, O φ⟫| := abs_add_le _ _
      _ = |⟪u, φField φ⟫| + |α₀| * |⟪v, O φ⟫| := by rw [abs_mul]
      _ ≤ ‖u‖ * ‖φField φ‖ + |α₀| * (‖v‖ * ‖O φ‖) := add_le_add h1
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ ≤ ‖u‖ * M φ + |α₀| * (‖v‖ * M φ) := add_le_add
        (mul_le_mul_of_nonneg_left hM1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM2 (norm_nonneg _)) (abs_nonneg _))
      _ = K * M φ := by dsimp [K]; ring
      _ ≤ K * (1 + M φ) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hK
  have hw_bd {t : ℝ} (ht : t ∈ I) (φ : Φ) : w t φ ≤ E_dom φ := by
    have hm := (mem_continuumExtMomentDomain d).mp (hsub t ht)
    have hma : -(continuumModifiedAction d S O α₀ φ) = -S φ + (α₀ ^ 2 / 2) * ‖O φ‖ ^ 2 := by
      rw [continuumModifiedAction_def]; ring
    have ha2 : α₀ ^ 2 / 2 ≤ δ ^ 2 / 2 := by nlinarith [sq_abs α₀, abs_lt.mp hm.2.2]
    have h1 : -⟪Jφ₀ + t • u, φField φ⟫ ≤ η * ‖φField φ‖ :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hm.1.le (norm_nonneg _)).trans_eq rfl))
    have h2 : -⟪ρ₀ + α₀ • (JB₀ + t • v), O φ⟫ ≤ η * ‖O φ‖ :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hm.2.1.le (norm_nonneg _)).trans_eq rfl))
    dsimp only [w, E_dom, M]
    exact exp_le_exp.mpr
      (by nlinarith [hma, mul_le_mul_of_nonneg_right ha2 (sq_nonneg ‖O φ‖), h1, h2])
  have hd1 (t φ) : HasDerivAt (w · φ) (-(L_fn φ) * w t φ) t := by
    simp_rw [hw_eq]
    have hlin : HasDerivAt (fun s ↦ -(continuumModifiedAction d S O α₀ φ + ⟪Jφ₀, φField φ⟫ +
        ⟪ρ₀ + α₀ • JB₀, O φ⟫) - s * L_fn φ) (-(L_fn φ)) t := by
      simpa using ((hasDerivAt_id t).mul_const (L_fn φ)).const_sub _
    simpa [mul_comm] using hlin.exp
  have hd2 (t φ) : HasDerivAt (fun s ↦ -(L_fn φ) * w s φ) (L_fn φ ^ 2 * w t φ) t := by
    simpa [sq, neg_mul, mul_neg, neg_neg, mul_assoc] using (hd1 t φ).const_mul (-(L_fn φ))
  have hint_w (t : ℝ) (ht : t ∈ I) : Integrable (w t) μφ := by
    have hm := (mem_continuumExtMomentDomain d).mp (hsub t ht)
    exact integrable_contZModKernel hS hφF hO hδ hint
      ((mem_continuumExpMomentDomain d).mpr ⟨hm.1, hm.2.1, hm.2.2⟩)
  have hb1 (s : ℝ) (hs : s ∈ I) (φ : Φ) :
      ‖-(L_fn φ) * w s φ‖ ≤ K * ((1 + M φ) ^ 1 * E_dom φ) := by
    rw [norm_mul, norm_neg, Real.norm_eq_abs, norm_of_nonneg (exp_pos _).le, pow_one, ← mul_assoc]
    exact mul_le_mul (hL_bd φ) (hw_bd hs φ) (exp_pos _).le (by positivity)
  have hb2 (s : ℝ) (hs : s ∈ I) (φ : Φ) :
      ‖L_fn φ ^ 2 * w s φ‖ ≤ K ^ 2 * ((1 + M φ) ^ 2 * E_dom φ) := by
    rw [norm_mul, norm_of_nonneg (sq_nonneg _), norm_of_nonneg (exp_pos _).le, ← mul_assoc]
    have hsq : L_fn φ ^ 2 ≤ K ^ 2 * (1 + M φ) ^ 2 := by
      rw [← sq_abs (L_fn φ), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hL_bd φ) 2
    exact mul_le_mul hsq (hw_bd hs φ) (exp_pos _).le (by positivity)
  have hg_diff (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s ↦ ∫ φ, w s φ ∂μφ) (∫ φ, -(L_fn φ) * w t φ ∂μφ) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hI.mem_nhds ht)
      (Filter.Eventually.of_forall hw_meas) (hint_w t ht) (hL_meas.neg.mul (hw_meas t))
      (Filter.Eventually.of_forall fun φ s hs ↦ hb1 s hs φ)
      ((hint 1).const_mul K) (Filter.Eventually.of_forall fun φ s _ ↦ hd1 s φ)).2
  have hg'_diff :
      HasDerivAt (fun s ↦ ∫ φ, -(L_fn φ) * w s φ ∂μφ) (∫ φ, L_fn φ ^ 2 * w t₀ φ ∂μφ) t₀ := by
    have hint1 : Integrable (fun φ ↦ -(L_fn φ) * w t₀ φ) μφ :=
      ((hint 1).const_mul K).mono' (hL_meas.neg.mul (hw_meas t₀))
        (Filter.Eventually.of_forall fun φ ↦ hb1 t₀ ht₀ φ)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hI.mem_nhds ht₀)
      (Filter.Eventually.of_forall fun s ↦ hL_meas.neg.mul (hw_meas s))
      hint1 (((continuous_pow 2).comp_aestronglyMeasurable hL_meas).mul (hw_meas t₀))
      (Filter.Eventually.of_forall fun φ s hs ↦ hb2 s hs φ)
      ((hint 2).const_mul (K ^ 2)) (Filter.Eventually.of_forall fun φ s _ ↦ hd2 s φ)).2
  have hg_pos (t : ℝ) (ht : t ∈ I) : 0 < ∫ φ, w t φ ∂μφ := by
    have hm := (mem_continuumExtMomentDomain d).mp (hsub t ht)
    rw [← hw_unnorm t]
    exact continuumUnnormZMod_pos hS hφF hO hδ hint
      ((mem_continuumExpMomentDomain d).mpr ⟨hm.1, hm.2.1, hm.2.2⟩) hμφ
  have hden_pos : 0 < continuumPartitionMod d μφ S φField O α₀ :=
    continuumPartitionMod_pos hS hφF hO hδ hη hint
      ((mem_continuumExtMomentDomain d).mp (hsub t₀ ht₀)).2.2 hμφ
  have hh_eq_on : ∀ t ∈ I, -continuumW'B d μφ S φField O (Jφ₀ + t • u) (JB₀ + t • v) ρ₀ α₀ =
      (1 / 2 : ℝ) * ‖JB₀ + t • v‖ ^ 2 +
        log (∫ φ, w t φ ∂μφ) - log (continuumPartitionMod d μφ S φField O α₀) := by
    intro t ht
    have hm := (mem_continuumExtMomentDomain d).mp (hsub t ht)
    have hnum := continuumUnnormZMod_pos hS hφF hO hδ hint
      ((mem_continuumExpMomentDomain d).mpr ⟨hm.1, hm.2.1, hm.2.2⟩) hμφ
    rw [continuumW'B_eq d μφ S φField O (Jφ₀ + t • u) (JB₀ + t • v) ρ₀ α₀ hnum hden_pos,
      continuumWMod_def, continuumZMod_def, log_div hnum.ne' hden_pos.ne', hw_unnorm t]
    ring
  have hh_ev : (fun t ↦ -continuumW'B d μφ S φField O (Jφ₀ + t • u) (JB₀ + t • v) ρ₀ α₀) =ᶠ[𝓝 t₀]
      fun t ↦ (1 / 2 : ℝ) * ‖JB₀ + t • v‖ ^ 2 +
        log (∫ φ, w t φ ∂μφ) - log (continuumPartitionMod d μφ S φField O α₀) :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds ht₀) hh_eq_on
  have hnorm_expand (s : ℝ) : (1 / 2 : ℝ) * ‖JB₀ + s • v‖ ^ 2 =
      (1 / 2 : ℝ) * ‖JB₀‖ ^ 2 + s * ⟪JB₀, v⟫ + (1 / 2 : ℝ) * ‖v‖ ^ 2 * s ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring
  have hquad_d (t : ℝ) : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖JB₀ + s • v‖ ^ 2)
      (⟪JB₀, v⟫ + ‖v‖ ^ 2 * t) t := by
    simp_rw [hnorm_expand]
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖JB₀‖ ^ 2 + s * ⟪JB₀, v⟫) ⟪JB₀, v⟫ t := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const ⟪JB₀, v⟫).const_add _
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * s ^ 2) (‖v‖ ^ 2 * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * ‖v‖ ^ 2)
      have hdv : (1 / 2 : ℝ) * ‖v‖ ^ 2 * ((↑(2 : ℕ) : ℝ) * t ^ (2 - 1)) = ‖v‖ ^ 2 * t := by
        norm_num; ring
      rwa [hdv] at hp
    exact h1.add h2
  have hh_deriv_on (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖JB₀ + s • v‖ ^ 2 +
        log (∫ φ, w s φ ∂μφ) - log (continuumPartitionMod d μφ S φField O α₀))
        ((⟪JB₀, v⟫ + ‖v‖ ^ 2 * t) + (∫ φ, -(L_fn φ) * w t φ ∂μφ) / ∫ φ, w t φ ∂μφ) t :=
    ((hquad_d t).add ((hg_diff t ht).log (hg_pos t ht).ne')).sub_const _
  have hderiv_ev : deriv (fun s ↦ -continuumW'B d μφ S φField O (Jφ₀ + s • u)
        (JB₀ + s • v) ρ₀ α₀) =ᶠ[𝓝 t₀]
      fun s ↦ (⟪JB₀, v⟫ + ‖v‖ ^ 2 * s) + (∫ φ, -(L_fn φ) * w s φ ∂μφ) / ∫ φ, w s φ ∂μφ :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds ht₀) fun t ht ↦
      (Filter.eventuallyEq_of_mem (hI.mem_nhds ht) hh_eq_on).deriv_eq ▸ (hh_deriv_on t ht).deriv
  have hlin_v : HasDerivAt (fun s : ℝ ↦ ⟪JB₀, v⟫ + ‖v‖ ^ 2 * s) (‖v‖ ^ 2) t₀ := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t₀).const_mul (‖v‖ ^ 2)).const_add ⟪JB₀, v⟫
  have hquot : HasDerivAt (fun s ↦ (∫ φ, -(L_fn φ) * w s φ ∂μφ) / ∫ φ, w s φ ∂μφ)
      (((∫ φ, L_fn φ ^ 2 * w t₀ φ ∂μφ) * (∫ φ, w t₀ φ ∂μφ) -
        (∫ φ, -(L_fn φ) * w t₀ φ ∂μφ) ^ 2) / (∫ φ, w t₀ φ ∂μφ) ^ 2) t₀ := by
    have hq := hg'_diff.fun_div (hg_diff t₀ ht₀) (hg_pos t₀ ht₀).ne'
    rw [← sq] at hq
    exact hq
  have h2_diff := (hlin_v.add hquot).congr_of_eventuallyEq hderiv_ev
  refine ⟨((hh_deriv_on t₀ ht₀).congr_of_eventuallyEq hh_ev).differentiableAt,
    h2_diff.differentiableAt, ?_⟩
  rw [h2_diff.deriv]
  let g0 := ∫ φ, w t₀ φ ∂μφ
  let g1 := ∫ φ, L_fn φ * w t₀ φ ∂μφ
  let g2 := ∫ φ, L_fn φ ^ 2 * w t₀ φ ∂μφ
  let m : ℝ := g1 / g0
  have hg0_pos : 0 < g0 := hg_pos t₀ ht₀
  have hmg1 : -g1 = ∫ φ, -(L_fn φ) * w t₀ φ ∂μφ := by
    rw [← integral_neg]; congr 1; ext φ; ring
  have hint1 : Integrable (fun φ ↦ L_fn φ * w t₀ φ) μφ :=
    ((hint 1).const_mul K).mono' (hL_meas.mul (hw_meas t₀))
      (Filter.Eventually.of_forall fun φ ↦ by
        have h := hb1 t₀ ht₀ φ
        dsimp only [M, E_dom] at h
        simpa only [norm_neg, neg_mul] using h)
  have hint2 : Integrable (fun φ ↦ L_fn φ ^ 2 * w t₀ φ) μφ :=
    ((hint 2).const_mul (K ^ 2)).mono'
      (((continuous_pow 2).comp_aestronglyMeasurable hL_meas).mul (hw_meas t₀))
      (Filter.Eventually.of_forall fun φ ↦ hb2 t₀ ht₀ φ)
  have hvar_eq : ((∫ φ, L_fn φ ^ 2 * w t₀ φ ∂μφ) * (∫ φ, w t₀ φ ∂μφ) -
      (∫ φ, -(L_fn φ) * w t₀ φ ∂μφ) ^ 2) / (∫ φ, w t₀ φ ∂μφ) ^ 2 =
      (∫ φ, (L_fn φ - m) ^ 2 * w t₀ φ ∂μφ) / g0 := by
    have hexp (φ) : (L_fn φ - m) ^ 2 * w t₀ φ =
        L_fn φ ^ 2 * w t₀ φ - 2 * m * (L_fn φ * w t₀ φ) + m ^ 2 * w t₀ φ := by ring
    simp_rw [hexp]
    rw [integral_add (f := fun φ ↦ L_fn φ ^ 2 * w t₀ φ - 2 * m * (L_fn φ * w t₀ φ))
        (g := fun φ ↦ m ^ 2 * w t₀ φ) (hint2.sub (hint1.const_mul (2 * m)))
        ((hint_w t₀ ht₀).const_mul (m ^ 2)),
      integral_sub (f := fun φ ↦ L_fn φ ^ 2 * w t₀ φ) (g := fun φ ↦ 2 * m * (L_fn φ * w t₀ φ))
        hint2 (hint1.const_mul (2 * m)),
      integral_const_mul, integral_const_mul, ← hmg1]
    have hg0_ne : (∫ φ, w t₀ φ ∂μφ) ≠ 0 := hg0_pos.ne'
    dsimp only [g0, g1, g2, m]
    field_simp [hg0_ne]; ring
  rw [hvar_eq]
  exact add_nonneg (sq_nonneg _) (div_nonneg (integral_nonneg fun _ ↦ by positivity) hg0_pos.le)

/-- **Continuum Legendre Transform Characterization (Eq. (26))**:
At any critical point `(Jφ₀, JB₀)` where `D_{Jφ} W'_B = ⟨φ, ·⟩` and `D_{JB} W'_B = ⟨B, ·⟩`,
the Legendre supremum `continuumGamma'B` is unconditionally attained at `(Jφ₀, JB₀)`. -/
theorem continuumGamma'B_eq_at_critical {Jφ₀ JB₀ φ B ρ : L2Rd d} {α : ℝ}
    (hmem : (Jφ₀, JB₀, ρ, α) ∈ continuumExtMomentDomain d δ η)
    (hφ : fderiv ℝ (fun Jφ ↦ continuumW'B d μφ S φField O Jφ JB₀ ρ α) Jφ₀ = innerSL ℝ φ)
    (hB : fderiv ℝ (fun JB ↦ continuumW'B d μφ S φField O Jφ₀ JB ρ α) JB₀ = innerSL ℝ B) :
    continuumGamma'B μφ S φField O δ η φ B ρ α =
      continuumW'B d μφ S φField O Jφ₀ JB₀ ρ α - (⟪Jφ₀, φ⟫ + ⟪JB₀, B⟫) := by
  have hub : ∀ y ∈ {y | ∃ Jφ JB : L2Rd d, (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ η ∧
      y = continuumW'B d μφ S φField O Jφ JB ρ α - (⟪Jφ, φ⟫ + ⟪JB, B⟫)},
      y ≤ continuumW'B d μφ S φField O Jφ₀ JB₀ ρ α - (⟪Jφ₀, φ⟫ + ⟪JB₀, B⟫) := by
    rintro y ⟨Jφ₁, JB₁, hmem1, rfl⟩
    let u := Jφ₁ - Jφ₀; let v := JB₁ - JB₀
    let I : Set ℝ := {t | (Jφ₀ + t • u, JB₀ + t • v, ρ, α) ∈ continuumExtMomentDomain d δ η}
    have hI : IsOpen I := (isOpen_continuumExtMomentDomain d δ η).preimage (by fun_prop)
    have hIcc : Set.Icc (0 : ℝ) 1 ⊆ I := fun t ht ↦
      continuumExtMomentDomain_slice_convex hmem hmem1 ht.1 ht.2
    let f : ℝ → ℝ := fun t ↦ -continuumW'B d μφ S φField O (Jφ₀ + t • u) (JB₀ + t • v) ρ α +
      (⟪Jφ₀ + t • u, φ⟫ + ⟪JB₀ + t • v, B⟫)
    have hlin_f (t : ℝ) : HasDerivAt
        (fun s ↦ ⟪Jφ₀ + s • u, φ⟫ + ⟪JB₀ + s • v, B⟫) (⟪u, φ⟫ + ⟪v, B⟫) t := by
      have ha (a b c : L2Rd d) : HasDerivAt (fun s : ℝ ↦ ⟪a + s • b, c⟫) ⟪b, c⟫ t := by
        simp_rw [inner_add_left, real_inner_smul_left]
        simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const ⟪b, c⟫).const_add ⟪a, c⟫
      exact (ha Jφ₀ u φ).add (ha JB₀ v B)
    have hf_diff : ∀ t ∈ I, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
        0 ≤ deriv (deriv f) t := fun t ht ↦ by
      have hs := line_slice_second_deriv_neg_continuumW'B hS hφF hO hδ hη hint hμφ hI
        (fun _ hs ↦ hs) ht
      have hdf_ev : deriv f =ᶠ[𝓝 t] fun s ↦
          deriv (fun r ↦ -continuumW'B d μφ S φField O (Jφ₀ + r • u) (JB₀ + r • v) ρ α) s +
            (⟪u, φ⟫ + ⟪v, B⟫) := by
        filter_upwards [hI.mem_nhds ht] with s hs
        have hss := line_slice_second_deriv_neg_continuumW'B hS hφF hO hδ hη hint hμφ hI
          (fun _ hr ↦ hr) hs
        exact (hss.1.hasDerivAt.add (hlin_f s)).deriv
      have hdd := (hs.2.1.hasDerivAt.add_const (⟪u, φ⟫ + ⟪v, B⟫)).congr_of_eventuallyEq hdf_ev
      refine ⟨(hs.1.hasDerivAt.add (hlin_f t)).differentiableAt, hdd.differentiableAt, ?_⟩
      rw [hdd.deriv]; exact hs.2.2
    have hdf_mono : MonotoneOn (deriv f) (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hf_diff t (hIcc ht)).2.1.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hf_diff t (hIcc (interior_subset ht))).2.1.differentiableWithinAt)
        fun t ht ↦ (hf_diff t (hIcc (interior_subset ht))).2.2
    have hf0_deriv : deriv f 0 = 0 := by
      have hw_cd : DifferentiableAt ℝ
          (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦
            continuumW'B d μφ S φField O q.1 q.2.1 q.2.2.1 q.2.2.2) (Jφ₀, JB₀, ρ, α) :=
        ((contDiffOn_continuumW'B hS hφF hO hδ hη hint hμφ).contDiffAt
          ((isOpen_continuumExtMomentDomain d δ η).mem_nhds hmem)).differentiableAt (by simp)
      have hlin : HasDerivAt (fun t : ℝ ↦ (Jφ₀ + t • u, JB₀ + t • v, ρ, α))
          (u, v, 0, 0) (0 : ℝ) := by
        have hp := (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add Jφ₀).prodMk
          ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add JB₀).prodMk
            ((hasDerivAt_const (0 : ℝ) ρ).prodMk (hasDerivAt_const (0 : ℝ) α)))
        simpa only [id_eq, one_smul] using hp
      have hw_cd' : HasFDerivAt
          (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦
            continuumW'B d μφ S φField O q.1 q.2.1 q.2.2.1 q.2.2.2)
          (fderiv ℝ (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦
            continuumW'B d μφ S φField O q.1 q.2.1 q.2.2.1 q.2.2.2) (Jφ₀, JB₀, ρ, α))
          (Jφ₀ + (0 : ℝ) • u, JB₀ + (0 : ℝ) • v, ρ, α) := by
        simpa only [zero_smul, add_zero] using hw_cd.hasFDerivAt
      have hγ : HasDerivAt
          (fun t : ℝ ↦ continuumW'B d μφ S φField O (Jφ₀ + t • u) (JB₀ + t • v) ρ α)
          (fderiv ℝ (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦
            continuumW'B d μφ S φField O q.1 q.2.1 q.2.2.1 q.2.2.2)
            (Jφ₀, JB₀, ρ, α) (u, v, 0, 0)) 0 := by
        simpa only [Function.comp_def] using hw_cd'.comp_hasDerivAt (0 : ℝ) hlin
      have hfderiv_val : fderiv ℝ (fun q : L2Rd d × L2Rd d × L2Rd d × ℝ ↦
          continuumW'B d μφ S φField O q.1 q.2.1 q.2.2.1 q.2.2.2) (Jφ₀, JB₀, ρ, α) (u, v, 0, 0) =
          ⟪u, φ⟫ + ⟪v, B⟫ := by
        rw [fderiv_quad_expand_gen hw_cd, hφ, hB]
        simp only [innerSL_apply_apply, real_inner_comm φ u, real_inner_comm B v, add_zero,
          map_zero]
      have hf_0 : HasDerivAt f 0 0 := by
        have hs := hγ.neg.add (hlin_f 0)
        rw [hfderiv_val, neg_add_cancel] at hs; exact hs
      exact hf_0.deriv
    have hf_mono : MonotoneOn f (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hf_diff t (hIcc ht)).1.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hf_diff t (hIcc (interior_subset ht))).1.differentiableWithinAt)
        fun t ht ↦ by
          have ht0 : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
          rw [← hf0_deriv]
          exact hdf_mono (Set.left_mem_Icc.mpr zero_le_one) ht0
            (by rw [interior_Icc] at ht; exact ht.1.le)
    have hle : f 0 ≤ f 1 := hf_mono (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [f, zero_smul, add_zero, one_smul] at hle
    dsimp only [u, v] at hle
    simp only [add_sub_cancel] at hle
    linarith
  exact le_antisymm (csSup_le ⟨_, Jφ₀, JB₀, hmem, rfl⟩ hub)
    (le_csSup ⟨_, hub⟩ ⟨Jφ₀, JB₀, hmem, rfl⟩)

omit hS hφF hO hδ hη hint hμφ in
private lemma fderiv_triple_expand_gen {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H × H × ℝ → ℝ} {q : H × H × ℝ} (hF : DifferentiableAt ℝ F q) (δ : H × H × ℝ) :
    fderiv ℝ F q δ =
      fderiv ℝ (fun x ↦ F (x, q.2.1, q.2.2)) q.1 δ.1 +
      fderiv ℝ (fun y ↦ F (q.1, y, q.2.2)) q.2.1 δ.2.1 +
      fderiv ℝ (fun z ↦ F (q.1, q.2.1, z)) q.2.2 δ.2.2 := by
  have hd : δ = (δ.1, (0 : H × ℝ)) + (0, (δ.2.1, 0)) + (0, (0, δ.2.2)) :=
    Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have hyz : DifferentiableAt ℝ (fun p : H × ℝ ↦ F (q.1, p)) (q.2.1, q.2.2) :=
    hF.comp (q.2.1, q.2.2) (by fun_prop : DifferentiableAt ℝ (fun p : H × ℝ ↦ (q.1, p)) _)
  have h1 : fderiv ℝ F q (δ.1, (0 : H × ℝ)) =
      fderiv ℝ (fun x ↦ F (x, q.2.1, q.2.2)) q.1 δ.1 :=
    (fderiv_prod_fst_gen hF δ.1).symm
  have h2 : fderiv ℝ F q (0, (δ.2.1, 0)) =
      fderiv ℝ (fun y ↦ F (q.1, y, q.2.2)) q.2.1 δ.2.1 :=
    (fderiv_prod_snd_gen hF (δ.2.1, 0)).symm.trans (fderiv_prod_fst_gen hyz δ.2.1).symm
  have h3 : fderiv ℝ F q (0, (0, δ.2.2)) =
      fderiv ℝ (fun z ↦ F (q.1, q.2.1, z)) q.2.2 δ.2.2 :=
    (fderiv_prod_snd_gen hF (0, δ.2.2)).symm.trans (fderiv_prod_snd_gen hyz δ.2.2).symm
  conv_lhs => rw [hd]
  rw [map_add, map_add, h1, h2, h3]

omit hS hφF hO hδ hη hint hμφ in
private theorem hilbert_B_legendre_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {D : Set (H × H × ℝ)} (hD_open : IsOpen D)
    {W_un Γ_un : H × H × ℝ → ℝ} (hW_cd : ContDiffOn ℝ ∞ W_un D)
    {JB₀ ρ₀ : H} {α₀ : ℝ} (hmem : (JB₀, ρ₀, α₀) ∈ D) (M : H ≃L[ℝ] H)
    (hM : (M : H →L[ℝ] H) = fderiv ℝ (fun JB ↦ (InnerProductSpace.toDual ℝ H).symm
      (fderiv ℝ (fun JB' ↦ W_un (JB', ρ₀, α₀)) JB)) JB₀)
    (hΓ_crit : ∀ q ∈ D, ∀ B : H,
      fderiv ℝ (fun JB ↦ W_un (JB, q.2.1, q.2.2)) q.1 = innerSL ℝ B →
      Γ_un (B, q.2.1, q.2.2) = W_un q - ⟪q.1, B⟫) :
    let B₀ := (InnerProductSpace.toDual ℝ H).symm
      (fderiv ℝ (fun JB ↦ W_un (JB, ρ₀, α₀)) JB₀)
    ContDiffAt ℝ ∞ Γ_un (B₀, ρ₀, α₀) ∧
    (∀ h : H, fderiv ℝ (fun B ↦ Γ_un (B, ρ₀, α₀)) B₀ h = -⟪JB₀, h⟫) ∧
    (∀ h : H, fderiv ℝ (fun ρ ↦ Γ_un (B₀, ρ, α₀)) ρ₀ h =
      fderiv ℝ (fun ρ ↦ W_un (JB₀, ρ, α₀)) ρ₀ h) := by
  dsimp only
  let E := H × H × ℝ
  let ι₁ : H →L[ℝ] E := (ContinuousLinearMap.id ℝ H).prod (0 : H →L[ℝ] H × ℝ)
  let Φ_map : E → E := fun q ↦
    ((InnerProductSpace.toDual ℝ H).symm (fderiv ℝ (fun JB ↦ W_un (JB, q.2.1, q.2.2)) q.1),
      q.2.1, q.2.2)
  have hΦ_eq {q : E} (hq : q ∈ D) :
      Φ_map q = ((InnerProductSpace.toDual ℝ H).symm ((fderiv ℝ W_un q).comp ι₁),
        q.2.1, q.2.2) := by
    have hd := (hW_cd.contDiffAt (hD_open.mem_nhds hq)).differentiableAt (by simp)
    have h1_map : HasFDerivAt (fun z : H ↦ (z, (q.2.1, q.2.2))) ι₁ q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const (q.2.1, q.2.2) q.1)
    have h1_fun : (fun z : H ↦ W_un (z, q.2.1, q.2.2)) =
        W_un ∘ fun z : H ↦ (z, (q.2.1, q.2.2)) := rfl
    dsimp only [Φ_map]
    rw [h1_fun, (hd.hasFDerivAt.comp q.1 h1_map).fderiv]
  have hΦ_cd : ContDiffOn ℝ ∞ Φ_map D := by
    have hfd_on : ContDiffOn ℝ ∞ (fderiv ℝ W_un) D := hW_cd.fderiv_of_isOpen hD_open (by simp)
    let toDualInv : (H →L[ℝ] ℝ) →L[ℝ] H :=
      (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let P1 : (E →L[ℝ] ℝ) →L[ℝ] H :=
      toDualInv.comp ((ContinuousLinearMap.compL ℝ H E ℝ).flip ι₁)
    have h1 : ContDiffOn ℝ ∞ (P1 ∘ fderiv ℝ W_un) D := P1.contDiff.comp_contDiffOn hfd_on
    have h2 : ContDiffOn ℝ ∞ (fun q : E ↦ (q.2.1, q.2.2)) D := by fun_prop
    exact (h1.prodMk h2).congr fun q hq ↦ by rw [hΦ_eq hq]; rfl
  let q₀ : E := (JB₀, ρ₀, α₀)
  have hΦ_at : ContDiffAt ℝ ∞ Φ_map q₀ := hΦ_cd.contDiffAt (hD_open.mem_nhds hmem)
  have hΦ_diff : DifferentiableAt ℝ Φ_map q₀ := hΦ_at.differentiableAt (by simp)
  let L : E →L[ℝ] E := fderiv ℝ Φ_map q₀
  let L₁ : E →L[ℝ] H := (ContinuousLinearMap.fst ℝ H (H × ℝ)).comp L
  let πρ : E →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ H (H × ℝ))
  let πα : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ H (H × ℝ))
  have hL_snd (v : E) : (L v).2 = v.2 := by
    have hs : ContinuousLinearMap.snd ℝ H (H × ℝ) ∘ Φ_map = fun q : E ↦ q.2 := rfl
    have hfd := ((ContinuousLinearMap.snd ℝ H (H × ℝ)).hasFDerivAt.comp q₀
      hΦ_diff.hasFDerivAt).fderiv
    have hfd2 : fderiv ℝ (fun q : E ↦ q.2) q₀ = ContinuousLinearMap.snd ℝ H (H × ℝ) :=
      (ContinuousLinearMap.snd ℝ H (H × ℝ)).hasFDerivAt.fderiv
    change ((ContinuousLinearMap.snd ℝ H (H × ℝ)).comp L) v =
      ContinuousLinearMap.snd ℝ H (H × ℝ) v
    rw [← hfd, hs, hfd2]
  have hL₁_fst (u : H) : L₁ (u, 0, 0) = M u := by
    have hmap : HasFDerivAt (fun JB ↦ (JB, ρ₀, α₀)) ι₁ JB₀ :=
      (hasFDerivAt_id JB₀).prodMk (hasFDerivAt_const (ρ₀, α₀) JB₀)
    have hc0 := (ContinuousLinearMap.fst ℝ H (H × ℝ)).hasFDerivAt.comp JB₀
      (hΦ_diff.hasFDerivAt.comp JB₀ hmap)
    have hc : HasFDerivAt (fun JB ↦ (Φ_map (JB, ρ₀, α₀)).1) (L₁.comp ι₁) JB₀ := by
      change HasFDerivAt (fun JB ↦ (Φ_map (JB, ρ₀, α₀)).1)
        (((ContinuousLinearMap.fst ℝ H (H × ℝ)).comp L).comp ι₁) JB₀
      rw [ContinuousLinearMap.comp_assoc]
      exact hc0
    have hfun : (fun JB ↦ (Φ_map (JB, ρ₀, α₀)).1) =
        fun JB ↦ (InnerProductSpace.toDual ℝ H).symm
          (fderiv ℝ (fun JB' ↦ W_un (JB', ρ₀, α₀)) JB) := rfl
    have heq := congrArg (fun (T : H →L[ℝ] H) ↦ T u) (hc.fderiv.symm.trans (by rw [hfun, ← hM]))
    have hu : ι₁ u = (u, 0, 0) := rfl
    rw [← hu]
    exact heq
  let A : H →L[ℝ] H :=
    L₁.comp (ContinuousLinearMap.prod 0 ((ContinuousLinearMap.id ℝ H).prod 0))
  let c : H := L₁ (0, 0, 1)
  have hL_apply (v : E) : L v = (M v.1 + A v.2.1 + v.2.2 • c, v.2.1, v.2.2) := by
    have hv : v = (v.1, 0, 0) + (0, v.2.1, 0) + v.2.2 • (0, 0, (1 : ℝ)) :=
      Prod.ext (by change v.1 = v.1 + 0 + v.2.2 • (0 : H); simp)
        (Prod.ext (by change v.2.1 = 0 + v.2.1 + v.2.2 • (0 : H); simp)
          (by change v.2.2 = 0 + 0 + v.2.2 • (1 : ℝ); simp))
    have hL₁_eq : L₁ v = M v.1 + A v.2.1 + v.2.2 • c := by
      conv_lhs => rw [hv]
      rw [map_add, map_add, map_smul, hL₁_fst]
      rfl
    exact Prod.ext hL₁_eq (hL_snd v)
  let M_inv : H →L[ℝ] H := M.symm.toContinuousLinearMap
  let w_map : E →L[ℝ] H := (ContinuousLinearMap.fst ℝ H (H × ℝ)) -
    A.comp πρ - πα.smulRight c
  let L_inv : E →L[ℝ] E := (M_inv.comp w_map).prod (ContinuousLinearMap.snd ℝ H (H × ℝ))
  have hL_inv_apply (y : E) :
      L_inv y = (M.symm (y.1 - A y.2.1 - y.2.2 • c), y.2.1, y.2.2) := rfl
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse L L_inv
    (fun v ↦ by rw [hL_apply, hL_inv_apply]; exact Prod.ext (by simp; abel) rfl)
    (fun y ↦ by rw [hL_inv_apply, hL_apply]; exact Prod.ext (by simp; abel) rfl)
  have hf' : HasFDerivAt Φ_map (e : E →L[ℝ] E) q₀ := hΦ_diff.hasFDerivAt
  let Ψ : E → E := hΦ_at.localInverse hf' (by simp)
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ (Φ_map q₀) := hΦ_at.to_localInverse hf' (by simp)
  have hΨ_at0 : Ψ (Φ_map q₀) = q₀ := hΦ_at.localInverse_apply_image hf' (by simp)
  have hΨ_strict := hΦ_at.hasStrictFDerivAt hf' (by simp)
  have hΨ_right : ∀ᶠ y in 𝓝 (Φ_map q₀), Φ_map (Ψ y) = y := hΨ_strict.eventually_right_inverse
  have hΨ_mem : ∀ᶠ y in 𝓝 (Φ_map q₀), Ψ y ∈ D :=
    hΨ_strict.localInverse_tendsto (hD_open.mem_nhds hmem)
  let G : E → ℝ := fun y ↦ W_un (Ψ y) - ⟪(Ψ y).1, y.1⟫
  have hΓ_ev : Γ_un =ᶠ[𝓝 (Φ_map q₀)] G := by
    filter_upwards [hΨ_right, hΨ_mem] with y hy hy_mem
    have hy21 : (Ψ y).2.1 = y.2.1 := by simpa only [Φ_map] using congrArg (fun p : E ↦ p.2.1) hy
    have hy22 : (Ψ y).2.2 = y.2.2 := by simpa only [Φ_map] using congrArg (fun p : E ↦ p.2.2) hy
    have hBy : fderiv ℝ (fun JB ↦ W_un (JB, (Ψ y).2.1, (Ψ y).2.2)) (Ψ y).1 = innerSL ℝ y.1 := by
      have h1 := congrArg (fun p : E ↦ p.1) hy
      dsimp only [Φ_map] at h1
      ext z; rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), h1, innerSL_apply_apply]
    have hc := hΓ_crit (Ψ y) hy_mem y.1 hBy
    rw [hy21, hy22] at hc
    exact hc
  have hG_cd : ContDiffAt ℝ ∞ G (Φ_map q₀) := by
    have hW_at0 : ContDiffAt ℝ ∞ W_un (Ψ (Φ_map q₀)) := by
      rw [hΨ_at0]; exact hW_cd.contDiffAt (hD_open.mem_nhds hmem)
    have hW_comp : ContDiffAt ℝ ∞ (W_un ∘ Ψ) (Φ_map q₀) := hW_at0.comp (Φ_map q₀) hΨ_cd
    have hΨ1 : ContDiffAt ℝ ∞ (fun y ↦ (Ψ y).1) (Φ_map q₀) :=
      contDiffAt_fst.comp (Φ_map q₀) hΨ_cd
    exact hW_comp.sub (hΨ1.inner ℝ contDiffAt_fst)
  have hΓ_cd : ContDiffAt ℝ ∞ Γ_un (Φ_map q₀) := hG_cd.congr_of_eventuallyEq hΓ_ev
  have hG_fderiv (dir : E) : fderiv ℝ G (Φ_map q₀) dir = -⟪JB₀, dir.1⟫ +
      fderiv ℝ (fun ρ ↦ W_un (JB₀, ρ, α₀)) ρ₀ dir.2.1 +
      fderiv ℝ (fun α ↦ W_un (JB₀, ρ₀, α)) α₀ dir.2.2 := by
    have hΨ_diff : DifferentiableAt ℝ Ψ (Φ_map q₀) := hΨ_cd.differentiableAt (by simp)
    have hlin_y : HasDerivAt (fun t : ℝ ↦ Φ_map q₀ + t • dir) dir (0 : ℝ) := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add _
    have hΨ_diff' : HasFDerivAt Ψ (fderiv ℝ Ψ (Φ_map q₀)) (Φ_map q₀ + (0 : ℝ) • dir) := by
      simpa only [zero_smul, add_zero] using hΨ_diff.hasFDerivAt
    have hΨ_line : HasDerivAt (fun t : ℝ ↦ Ψ (Φ_map q₀ + t • dir))
        (fderiv ℝ Ψ (Φ_map q₀) dir) 0 := hΨ_diff'.comp_hasDerivAt 0 hlin_y
    set δq := fderiv ℝ Ψ (Φ_map q₀) dir
    have ht_tend : Filter.Tendsto (fun t : ℝ ↦ Φ_map q₀ + t • dir) (𝓝 0) (𝓝 (Φ_map q₀)) := by
      simpa only [zero_smul, add_zero] using hlin_y.continuousAt.tendsto
    have ht_ev : ∀ᶠ t : ℝ in 𝓝 0, Φ_map (Ψ (Φ_map q₀ + t • dir)) = Φ_map q₀ + t • dir :=
      ht_tend.eventually hΨ_right
    have hδρ : δq.2.1 = dir.2.1 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (Ψ (Φ_map q₀ + t • dir)).2.1) δq.2.1 0 :=
        πρ.hasFDerivAt.comp_hasDerivAt 0 hΨ_line
      have h2 : HasDerivAt (fun t : ℝ ↦ (Φ_map q₀ + t • dir).2.1) dir.2.1 0 :=
        πρ.hasFDerivAt.comp_hasDerivAt 0 hlin_y
      have hev_t : (fun t : ℝ ↦ (Ψ (Φ_map q₀ + t • dir)).2.1) =ᶠ[𝓝 0]
          fun t : ℝ ↦ (Φ_map q₀ + t • dir).2.1 := by
        filter_upwards [ht_ev] with t ht
        simpa only [Φ_map] using congrArg (fun p : E ↦ p.2.1) ht
      exact (h1.congr_of_eventuallyEq hev_t.symm).unique h2
    have hδα : δq.2.2 = dir.2.2 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (Ψ (Φ_map q₀ + t • dir)).2.2) δq.2.2 0 :=
        πα.hasFDerivAt.comp_hasDerivAt 0 hΨ_line
      have h2 : HasDerivAt (fun t : ℝ ↦ (Φ_map q₀ + t • dir).2.2) dir.2.2 0 :=
        πα.hasFDerivAt.comp_hasDerivAt 0 hlin_y
      have hev_t : (fun t : ℝ ↦ (Ψ (Φ_map q₀ + t • dir)).2.2) =ᶠ[𝓝 0]
          fun t : ℝ ↦ (Φ_map q₀ + t • dir).2.2 := by
        filter_upwards [ht_ev] with t ht
        simpa only [Φ_map] using congrArg (fun p : E ↦ p.2.2) ht
      exact (h1.congr_of_eventuallyEq hev_t.symm).unique h2
    have hW_diff : DifferentiableAt ℝ W_un q₀ :=
      (hW_cd.contDiffAt (hD_open.mem_nhds hmem)).differentiableAt (by simp)
    have hW_line : HasDerivAt (fun t : ℝ ↦ W_un (Ψ (Φ_map q₀ + t • dir)))
        (fderiv ℝ W_un q₀ δq) 0 := by
      have hW_diff' : HasFDerivAt W_un (fderiv ℝ W_un q₀) (Ψ (Φ_map q₀ + (0 : ℝ) • dir)) := by
        simpa only [zero_smul, add_zero, hΨ_at0] using hW_diff.hasFDerivAt
      exact hW_diff'.comp_hasDerivAt 0 hΨ_line
    have h1_ip : HasDerivAt (fun t : ℝ ↦ ⟪(Ψ (Φ_map q₀ + t • dir)).1, (Φ_map q₀ + t • dir).1⟫)
        (⟪δq.1, (Φ_map q₀).1⟫ + ⟪q₀.1, dir.1⟫) 0 := by
      let π₁ : E →L[ℝ] H := ContinuousLinearMap.fst ℝ H (H × ℝ)
      have h1L : HasDerivAt (fun t : ℝ ↦ (Ψ (Φ_map q₀ + t • dir)).1) δq.1 0 :=
        π₁.hasFDerivAt.comp_hasDerivAt 0 hΨ_line
      have h1R : HasDerivAt (fun t : ℝ ↦ (Φ_map q₀ + t • dir).1) dir.1 0 :=
        π₁.hasFDerivAt.comp_hasDerivAt 0 hlin_y
      have hi := h1L.inner ℝ h1R
      have h0l : (Ψ (Φ_map q₀ + (0 : ℝ) • dir)).1 = q₀.1 := by
        simp only [zero_smul, add_zero, hΨ_at0]
      have h0r : (Φ_map q₀ + (0 : ℝ) • dir).1 = (Φ_map q₀).1 := by
        simp only [zero_smul, add_zero]
      rw [h0l, h0r] at hi
      exact by simpa only [add_comm] using hi
    have hG_line : HasDerivAt (fun t : ℝ ↦ G (Φ_map q₀ + t • dir))
        (fderiv ℝ G (Φ_map q₀) dir) 0 := by
      have hGd : HasFDerivAt G (fderiv ℝ G (Φ_map q₀)) (Φ_map q₀ + (0 : ℝ) • dir) := by
        simpa only [zero_smul, add_zero] using (hG_cd.differentiableAt (by simp)).hasFDerivAt
      exact hGd.comp_hasDerivAt 0 hlin_y
    have hderiv_eq := hG_line.unique (hW_line.sub h1_ip)
    rw [hderiv_eq, fderiv_triple_expand_gen hW_diff δq, hδρ, hδα]
    have hq1 : fderiv ℝ (fun JB ↦ W_un (JB, ρ₀, α₀)) JB₀ δq.1 = ⟪(Φ_map q₀).1, δq.1⟫ :=
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
    dsimp only [q₀]
    rw [hq1, real_inner_comm δq.1]
    ring
  have hΓ_fderiv (dir : E) : fderiv ℝ Γ_un (Φ_map q₀) dir = -⟪JB₀, dir.1⟫ +
      fderiv ℝ (fun ρ ↦ W_un (JB₀, ρ, α₀)) ρ₀ dir.2.1 +
      fderiv ℝ (fun α ↦ W_un (JB₀, ρ₀, α)) α₀ dir.2.2 := by
    rw [hΓ_ev.fderiv_eq]; exact hG_fderiv dir
  have hΓ_diff : DifferentiableAt ℝ Γ_un (Φ_map q₀) := hΓ_cd.differentiableAt (by simp)
  have hΦ21 : (Φ_map q₀).2.1 = ρ₀ := rfl
  have hΦ22 : (Φ_map q₀).2.2 = α₀ := rfl
  have h_B (h : H) : fderiv ℝ (fun B ↦ Γ_un (B, ρ₀, α₀)) (Φ_map q₀).1 h = -⟪JB₀, h⟫ := by
    have hs : fderiv ℝ (fun B ↦ Γ_un (B, ρ₀, α₀)) (Φ_map q₀).1 h =
        fderiv ℝ Γ_un (Φ_map q₀) (h, 0, 0) :=
      fderiv_prod_fst_gen (y := (ρ₀, α₀)) hΓ_diff h
    rw [hs, hΓ_fderiv]
    simp only [map_zero, add_zero]
  have h_rho (h : H) : fderiv ℝ (fun ρ ↦ Γ_un ((Φ_map q₀).1, ρ, α₀)) ρ₀ h =
      fderiv ℝ (fun ρ ↦ W_un (JB₀, ρ, α₀)) ρ₀ h := by
    have hΓ_diff' : DifferentiableAt ℝ Γ_un ((Φ_map q₀).1, (ρ₀, α₀)) := hΓ_diff
    have hyz : DifferentiableAt ℝ (fun p : H × ℝ ↦ Γ_un ((Φ_map q₀).1, p)) (ρ₀, α₀) :=
      hΓ_diff'.comp (ρ₀, α₀)
        ((hasFDerivAt_const ((Φ_map q₀).1) (ρ₀, α₀)).prodMk
          (hasFDerivAt_id (ρ₀, α₀))).differentiableAt
    have hs : fderiv ℝ (fun ρ ↦ Γ_un ((Φ_map q₀).1, ρ, α₀)) ρ₀ h =
        fderiv ℝ Γ_un (Φ_map q₀) (0, h, 0) :=
      (fderiv_prod_fst_gen hyz h).trans (fderiv_prod_snd_gen hΓ_diff (h, 0))
    rw [hs, hΓ_fderiv]
    simp only [inner_zero_right, neg_zero, zero_add, add_zero, map_zero]
  exact ⟨hΓ_cd, h_B, h_rho⟩

/-- **Reduction of `continuumGamma'B` at `φ = 0` to the `JB`-only Legendre Transform**
for `φ`-even continuum theories: `Γ'_B[0, B, ρ, α] = sup_{JB} (W'_B[0, JB, ρ, α] - ⟨JB, B⟩)`. -/
theorem continuumGamma'B_zero_eq_sSup_JB
    (heven : ∀ (Jφ JB ρ : L2Rd d) (α : ℝ),
      (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ η →
      continuumW'B d μφ S φField O (-Jφ) JB ρ α = continuumW'B d μφ S φField O Jφ JB ρ α)
    (B ρ : L2Rd d) (α : ℝ) :
    continuumGamma'B μφ S φField O δ η 0 B ρ α =
      sSup {y | ∃ JB : L2Rd d, (0, JB, ρ, α) ∈ continuumExtMomentDomain d δ η ∧
        y = continuumW'B d μφ S φField O 0 JB ρ α - ⟪JB, B⟫} := by
  let S₁ : Set ℝ := {y | ∃ JB : L2Rd d, (0, JB, ρ, α) ∈ continuumExtMomentDomain d δ η ∧
    y = continuumW'B d μφ S φField O 0 JB ρ α - ⟪JB, B⟫}
  let S₂ : Set ℝ := {y | ∃ Jφ JB : L2Rd d, (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ η ∧
    y = continuumW'B d μφ S φField O Jφ JB ρ α - (⟪Jφ, 0⟫ + ⟪JB, B⟫)}
  change sSup S₂ = sSup S₁
  have hsub : S₁ ⊆ S₂ := fun _ ⟨JB, hm, hy⟩ ↦ ⟨0, JB, hm, by simp [hy]⟩
  have hdom : ∀ y ∈ S₂, ∃ z ∈ S₁, y ≤ z := by
    rintro y ⟨Jφ, JB, hm, rfl⟩
    have hm' := (mem_continuumExtMomentDomain d).mp hm
    have h0m : (0, JB, ρ, α) ∈ continuumExtMomentDomain d δ η :=
      (mem_continuumExtMomentDomain d).mpr ⟨by simpa using hη, hm'.2.1, hm'.2.2⟩
    have hnm : (-Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ η :=
      (mem_continuumExtMomentDomain d).mpr ⟨by simpa using hm'.1, hm'.2.1, hm'.2.2⟩
    refine ⟨continuumW'B d μφ S φField O 0 JB ρ α - ⟪JB, B⟫, ⟨JB, h0m, rfl⟩, ?_⟩
    simp only [inner_zero_right, zero_add, sub_le_sub_iff_right]
    let g : ℝ → ℝ := fun t ↦ -continuumW'B d μφ S φField O (-Jφ + t • (Jφ - -Jφ)) JB ρ α
    let I : Set ℝ := {t | (-Jφ + t • (Jφ - -Jφ), JB, ρ, α) ∈ continuumExtMomentDomain d δ η}
    have hI : IsOpen I := (isOpen_continuumExtMomentDomain d δ η).preimage (by fun_prop)
    have hIcc : Set.Icc (0 : ℝ) 1 ⊆ I := fun t ht ↦ by
      simpa [I] using continuumExtMomentDomain_slice_convex hnm hm ht.1 ht.2
    have hg_diff : ∀ t ∈ I, DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t ∧
        0 ≤ deriv (deriv g) t := fun t ht ↦ by
      have hslice : ∀ s ∈ I, (-Jφ + s • (Jφ - -Jφ), JB + s • 0, ρ, α) ∈
          continuumExtMomentDomain d δ η := fun s hs ↦ by simpa [I] using hs
      simpa [g] using line_slice_second_deriv_neg_continuumW'B hS hφF hO hδ hη hint hμφ hI
        hslice ht
    have hderiv_mono : MonotoneOn (deriv g) (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hg_diff t (hIcc ht)).2.1.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_diff t (hIcc (interior_subset ht))).2.1.differentiableWithinAt)
        fun t ht ↦ (hg_diff t (hIcc (interior_subset ht))).2.2
    have hcont : ContinuousOn g (Set.Icc 0 1) := fun t ht ↦
      (hg_diff t (hIcc ht)).1.continuousAt.continuousWithinAt
    have hdiff_o : DifferentiableOn ℝ g (Set.Ioo 0 1) := fun t ht ↦
      (hg_diff t (hIcc (Ioo_subset_Icc_self ht))).1.differentiableWithinAt
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope g (by norm_num : (0 : ℝ) < 1 / 2)
      (hcont.mono (Set.Icc_subset_Icc_right (by norm_num)))
      (hdiff_o.mono (Set.Ioo_subset_Ioo_right (by norm_num)))
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope g (by norm_num : (1 / 2 : ℝ) < 1)
      (hcont.mono (Set.Icc_subset_Icc_left (by norm_num)))
      (hdiff_o.mono (Set.Ioo_subset_Ioo_left (by norm_num)))
    have hle_d : deriv g c₁ ≤ deriv g c₂ := hderiv_mono
      ⟨hc₁.1.le, hc₁.2.le.trans (by norm_num)⟩ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hc₂.1.le,
        hc₂.2.le⟩ (hc₁.2.le.trans hc₂.1.le)
    rw [hslope₁, hslope₂] at hle_d
    have hg01 : g 0 = g 1 := by
      dsimp only [g]; rw [zero_smul, add_zero, one_smul, add_sub_cancel, heven Jφ JB ρ α hm]
    have hgh : g (1 / 2) = -continuumW'B d μφ S φField O 0 JB ρ α := by
      dsimp only [g]; rw [show -Jφ + (1 / 2 : ℝ) • (Jφ - -Jφ) = 0 by module]
    have hg1 : g 1 = -continuumW'B d μφ S φField O Jφ JB ρ α := by
      dsimp only [g]; rw [one_smul, add_sub_cancel]
    norm_num at hle_d; linarith
  by_cases hne : S₁.Nonempty
  · obtain ⟨y₀, JB₀, hm₀, rfl⟩ := hne
    have hden_pos := continuumPartitionMod_pos hS hφF hO hδ hη hint
      ((mem_continuumExtMomentDomain d).mp hm₀).2.2 hμφ
    let c₀_fn : Φ → ℝ := fun φ ↦ rexp (-S φ - η * ‖O φ‖)
    have hc₀_meas : AEStronglyMeasurable c₀_fn μφ :=
      continuous_exp.comp_aestronglyMeasurable (hS.neg.sub (hO.norm.const_mul η))
    have hc₀_int : Integrable c₀_fn μφ := (hint 0).mono' hc₀_meas <| Filter.Eventually.of_forall
      fun φ ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le, pow_zero, one_mul]
        exact exp_le_exp.mpr
          (by nlinarith [sq_nonneg ‖O φ‖, norm_nonneg (φField φ), norm_nonneg (O φ)])
    have hc₀_pos : 0 < ∫ φ, c₀_fn φ ∂μφ := by
      rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (exp_pos _).le) hc₀_int,
        Function.support_eq_iff (s := Set.univ).mpr ⟨fun _ _ ↦ (exp_pos _).ne', by simp⟩]
      exact Measure.measure_univ_pos.mpr hμφ
    let M : ℝ := (1 / 2 : ℝ) * ‖B‖ ^ 2 + log (continuumPartitionMod d μφ S φField O α) -
      log (∫ φ, c₀_fn φ ∂μφ)
    have hM : ∀ y ∈ S₁, y ≤ M := by
      rintro y ⟨JB, hm, rfl⟩
      have hm' := (mem_continuumExtMomentDomain d).mp hm
      have hnum_pos := continuumUnnormZMod_pos hS hφF hO hδ hint
        ((mem_continuumExpMomentDomain d).mpr ⟨hm'.1, hm'.2.1, hm'.2.2⟩) hμφ
      have hc₀_le : ∫ φ, c₀_fn φ ∂μφ ≤ continuumUnnormZMod d μφ S φField O 0 (ρ + α • JB) α := by
        rw [continuumUnnormZMod_def]
        refine integral_mono hc₀_int (integrable_contZModKernel hS hφF hO hδ hint
          ((mem_continuumExpMomentDomain d).mpr ⟨hm'.1, hm'.2.1, hm'.2.2⟩)) fun φ ↦
            exp_le_exp.mpr ?_
        have hcs := (abs_real_inner_le_norm (ρ + α • JB) (O φ)).trans
          (mul_le_mul_of_nonneg_right hm'.2.1.le (norm_nonneg _))
        rw [continuumModifiedAction_def]
        simp only [inner_zero_left, add_zero]
        linarith [hcs, le_abs_self ⟪ρ + α • JB, O φ⟫,
          show (0 : ℝ) ≤ α ^ 2 / 2 * ‖O φ‖ ^ 2 by positivity]
      have hlog_le := Real.log_le_log hc₀_pos hc₀_le
      have hquad : -(1 / 2 : ℝ) * ‖JB‖ ^ 2 - ⟪JB, B⟫ ≤ (1 / 2 : ℝ) * ‖B‖ ^ 2 := by
        linarith [norm_add_sq_real JB B, sq_nonneg ‖JB + B‖]
      rw [continuumW'B_eq d μφ S φField O 0 JB ρ α hnum_pos hden_pos, continuumWMod_def,
        continuumZMod_def, log_div hnum_pos.ne' hden_pos.ne']
      dsimp only [M]; linarith
    have hne1 : S₁.Nonempty := ⟨_, JB₀, hm₀, rfl⟩
    have hbdd2 : BddAbove S₂ := ⟨M, fun y hy ↦ let ⟨z, hz, hyz⟩ := hdom y hy; hyz.trans (hM z hz)⟩
    exact le_antisymm (csSup_le (hne1.mono hsub) fun y hy ↦
        let ⟨z, hz, hyz⟩ := hdom y hy; hyz.trans (le_csSup ⟨M, hM⟩ hz))
      (csSup_le hne1 fun z hz ↦ le_csSup hbdd2 (hsub hz))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp fun ⟨y, hy⟩ ↦
      let ⟨z, hz, _⟩ := hdom y hy; hne ⟨z, hz⟩]

/-- **Unconditional Continuum Hilbert-Space Legendre Duality & 1PI Ward Identity
(Eqs. (25)–(26))** on `L²(ℝ^d)` at `φ = 0` for `φ`-even theories:
whenever `α₀² ‖D_r (toDual.symm ∘ D_r W_mod)(0, ρ₀ + α₀ • JB₀, α₀)‖ < 1` (in particular near
`α₀ = 0`), the `JB`-block Legendre map has a continuous linear inverse on `L²(ℝ^d)` via
`Units.oneSub`, so `(B, ρ, α) ↦ continuumGamma'B ... 0 B ρ α` is `C^∞` near `(B₀, ρ₀, α₀)`
with `D_B Γ'_B = -⟨JB₀, ·⟩`, `D_ρ Γ'_B = D_ρ W'_B`, and satisfies the **continuum 1PI Ward
identity** `D_B Γ'_B(h) = ⟨B₀, h⟩ - α₀ D_ρ Γ'_B(h)` for all `h ∈ L²(ℝ^d)`. -/
theorem continuumGamma'B_zero_contDiffAt_and_ward {JB₀ ρ₀ : L2Rd d} {α₀ : ℝ}
    (hmem : (0, JB₀, ρ₀, α₀) ∈ continuumExtMomentDomain d δ η)
    (heven : ∀ (Jφ JB ρ : L2Rd d) (α : ℝ),
      (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ η →
      continuumW'B d μφ S φField O (-Jφ) JB ρ α = continuumW'B d μφ S φField O Jφ JB ρ α)
    (hsmall : α₀ ^ 2 * ‖fderiv ℝ (fun r ↦ (InnerProductSpace.toDual ℝ (L2Rd d)).symm
      (fderiv ℝ (fun r' ↦ continuumWMod d μφ S φField O 0 r' α₀) r)) (ρ₀ + α₀ • JB₀)‖ < 1) :
    let B₀ := (InnerProductSpace.toDual ℝ (L2Rd d)).symm
      (fderiv ℝ (fun JB ↦ continuumW'B d μφ S φField O 0 JB ρ₀ α₀) JB₀)
    ContDiffAt ℝ ∞ (fun y : L2Rd d × L2Rd d × ℝ ↦
        continuumGamma'B μφ S φField O δ η 0 y.1 y.2.1 y.2.2) (B₀, ρ₀, α₀) ∧
    (∀ h : L2Rd d,
      fderiv ℝ (fun B ↦ continuumGamma'B μφ S φField O δ η 0 B ρ₀ α₀) B₀ h = -⟪JB₀, h⟫) ∧
    (∀ h : L2Rd d,
      fderiv ℝ (fun ρ ↦ continuumGamma'B μφ S φField O δ η 0 B₀ ρ α₀) ρ₀ h =
        fderiv ℝ (fun ρ ↦ continuumW'B d μφ S φField O 0 JB₀ ρ α₀) ρ₀ h) ∧
    (∀ h : L2Rd d,
      fderiv ℝ (fun B ↦ continuumGamma'B μφ S φField O δ η 0 B ρ₀ α₀) B₀ h =
        ⟪B₀, h⟫ -
          α₀ * fderiv ℝ (fun ρ ↦ continuumGamma'B μφ S φField O δ η 0 B₀ ρ α₀) ρ₀ h) := by
  let D_B : Set (L2Rd d × L2Rd d × ℝ) :=
    {q | (0, q.1, q.2.1, q.2.2) ∈ continuumExtMomentDomain d δ η}
  have hD_open : IsOpen D_B := (isOpen_continuumExtMomentDomain d δ η).preimage (by fun_prop)
  have hW_cd : ContDiffOn ℝ ∞ (fun q : L2Rd d × L2Rd d × ℝ ↦
      continuumW'B d μφ S φField O 0 q.1 q.2.1 q.2.2) D_B :=
    (contDiffOn_continuumW'B hS hφF hO hδ hη hint hμφ).comp
      (f := fun q : L2Rd d × L2Rd d × ℝ ↦ (0, q.1, q.2.1, q.2.2)) (by fun_prop) fun _ h ↦ h
  have hΓ_crit : ∀ q ∈ D_B, ∀ B : L2Rd d,
      fderiv ℝ (fun JB ↦ continuumW'B d μφ S φField O 0 JB q.2.1 q.2.2) q.1 = innerSL ℝ B →
      continuumGamma'B μφ S φField O δ η 0 B q.2.1 q.2.2 =
        continuumW'B d μφ S φField O 0 q.1 q.2.1 q.2.2 - ⟪q.1, B⟫ := by
    intro q hq B hB
    have hcd0 : DifferentiableAt ℝ (fun Jφ ↦ continuumW'B d μφ S φField O Jφ q.1 q.2.1 q.2.2) 0 :=
      (((contDiffOn_continuumW'B hS hφF hO hδ hη hint hμφ).contDiffAt
        ((isOpen_continuumExtMomentDomain d δ η).mem_nhds hq)).comp 0
        (f := fun Jφ : L2Rd d ↦ (Jφ, q.1, q.2.1, q.2.2)) (by fun_prop)).differentiableAt
        (by simp)
    have hphi0 : fderiv ℝ (fun Jφ ↦ continuumW'B d μφ S φField O Jφ q.1 q.2.1 q.2.2) 0 =
        innerSL ℝ 0 := by
      have hev_neg : (fun Jφ ↦ continuumW'B d μφ S φField O (-Jφ) q.1 q.2.1 q.2.2) =ᶠ[𝓝 0]
          fun Jφ ↦ continuumW'B d μφ S φField O Jφ q.1 q.2.1 q.2.2 := by
        have hmem_ev : ∀ᶠ Jφ in 𝓝 (0 : L2Rd d),
            (Jφ, q.1, q.2.1, q.2.2) ∈ continuumExtMomentDomain d δ η :=
          ((isOpen_continuumExtMomentDomain d δ η).preimage
            (by fun_prop : Continuous fun Jφ : L2Rd d ↦ (Jφ, q.1, q.2.1, q.2.2))).mem_nhds hq
        filter_upwards [hmem_ev] with Jφ hJφ
        exact heven Jφ q.1 q.2.1 q.2.2 hJφ
      have hfd_neg : HasFDerivAt
          (fun Jφ ↦ continuumW'B d μφ S φField O (-Jφ) q.1 q.2.1 q.2.2)
          (-(fderiv ℝ (fun Jφ ↦ continuumW'B d μφ S φField O Jφ q.1 q.2.1 q.2.2) 0)) 0 := by
        have hc := (by simpa only [neg_zero] using hcd0.hasFDerivAt :
            HasFDerivAt (fun Jφ ↦ continuumW'B d μφ S φField O Jφ q.1 q.2.1 q.2.2) _ (-0)).comp 0
          ((hasFDerivAt_id (0 : L2Rd d)).neg)
        simpa only [Function.comp_def, ContinuousLinearMap.comp_neg,
          ContinuousLinearMap.comp_id] using hc
      have hfd_eq := hfd_neg.congr_of_eventuallyEq hev_neg.symm
      have hneg_eq := hfd_eq.fderiv.symm.trans hcd0.hasFDerivAt.fderiv
      apply ContinuousLinearMap.ext; intro v
      have hv := congrArg (fun (L : L2Rd d →L[ℝ] ℝ) ↦ L v) hneg_eq
      simp only [neg_apply, innerSL_apply_apply, inner_zero_left] at hv ⊢
      linarith
    have heq := continuumGamma'B_eq_at_critical hS hφF hO hδ hη hint hμφ hq hphi0 hB
    simpa only [inner_zero_right, zero_add] using heq
  let U_B : Set (L2Rd d) := {JB | (0, JB, ρ₀, α₀) ∈ continuumExtMomentDomain d δ η}
  have hU_B_open : IsOpen U_B := (isOpen_continuumExtMomentDomain d δ η).preimage (by fun_prop)
  have hJB₀_mem : JB₀ ∈ U_B := hmem
  let U_r : Set (L2Rd d) := {r | ((0 : L2Rd d), r, α₀) ∈ continuumExpMomentDomain d δ η}
  have hU_r_open : IsOpen U_r := (isOpen_continuumExpMomentDomain d δ η).preimage (by fun_prop)
  let K : L2Rd d → L2Rd d := fun r ↦ (InnerProductSpace.toDual ℝ (L2Rd d)).symm
    (fderiv ℝ (fun r' ↦ continuumWMod d μφ S φField O 0 r' α₀) r)
  have hK_cd : ContDiffOn ℝ ∞ K U_r := by
    have hWMod_r : ContDiffOn ℝ ∞ (fun r ↦ continuumWMod d μφ S φField O 0 r α₀) U_r :=
      (contDiffOn_continuumWMod hS hφF hO hδ hη hint hμφ).comp
        (f := fun r : L2Rd d ↦ ((0 : L2Rd d), r, α₀)) (by fun_prop) fun _ h ↦ h
    let toDualInv : (L2Rd d →L[ℝ] ℝ) →L[ℝ] L2Rd d :=
      (InnerProductSpace.toDual ℝ (L2Rd d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact toDualInv.contDiff.comp_contDiffOn (hWMod_r.fderiv_of_isOpen hU_r_open (by simp))
  have hr₀_mem : ρ₀ + α₀ • JB₀ ∈ U_r := by
    have hm := (mem_continuumExtMomentDomain d).mp hmem
    exact (mem_continuumExpMomentDomain d).mpr ⟨hm.1, hm.2.1, hm.2.2⟩
  have hK_diff : DifferentiableAt ℝ K (ρ₀ + α₀ • JB₀) :=
    (hK_cd.contDiffAt (hU_r_open.mem_nhds hr₀_mem)).differentiableAt (by simp)
  have hG_ev : (fun JB ↦ (InnerProductSpace.toDual ℝ (L2Rd d)).symm
        (fderiv ℝ (fun JB' ↦ continuumW'B d μφ S φField O 0 JB' ρ₀ α₀) JB)) =ᶠ[𝓝 JB₀]
      fun JB ↦ -JB + α₀ • K (ρ₀ + α₀ • JB) := by
    filter_upwards [hU_B_open.mem_nhds hJB₀_mem] with JB hJB
    have hm := (mem_continuumExtMomentDomain d).mp hJB
    have hden_pos : 0 < continuumPartitionMod d μφ S φField O α₀ :=
      continuumPartitionMod_pos hS hφF hO hδ hη hint hm.2.2 hμφ
    have hW_eq_ev : (fun JB' ↦ continuumW'B d μφ S φField O 0 JB' ρ₀ α₀) =ᶠ[𝓝 JB]
        fun JB' ↦ -(1 / 2 : ℝ) * ‖JB'‖ ^ 2 +
          continuumWMod d μφ S φField O 0 (ρ₀ + α₀ • JB') α₀ := by
      filter_upwards [hU_B_open.mem_nhds hJB] with JB' hJB'
      have hm' := (mem_continuumExtMomentDomain d).mp hJB'
      have hnum : 0 < continuumUnnormZMod d μφ S φField O 0 (ρ₀ + α₀ • JB') α₀ :=
        continuumUnnormZMod_pos hS hφF hO hδ hint
          ((mem_continuumExpMomentDomain d).mpr ⟨hm'.1, hm'.2.1, hm'.2.2⟩) hμφ
      exact continuumW'B_eq d μφ S φField O 0 JB' ρ₀ α₀ hnum hden_pos
    have hquad_d : HasFDerivAt (fun JB' : L2Rd d ↦ -(1 / 2 : ℝ) * ‖JB'‖ ^ 2)
        (-innerSL ℝ JB) JB := by
      have hsq : HasFDerivAt (fun x : L2Rd d ↦ ⟪x, x⟫) (2 • innerSL ℝ JB) JB := by
        convert (hasFDerivAt_id JB).inner ℝ (hasFDerivAt_id JB) using 1
        · rfl
        · apply ContinuousLinearMap.ext; intro v
          simp [two_smul, real_inner_comm]
      have hsq' : (fun x : L2Rd d ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2) =
          fun x : L2Rd d ↦ -(1 / 2 : ℝ) * ⟪x, x⟫ := by
        funext x; rw [real_inner_self_eq_norm_sq]
      rw [hsq']
      have hc := hsq.const_mul (-(1 / 2 : ℝ))
      have heq : (-(1 / 2 : ℝ)) • (2 • innerSL ℝ JB) = -innerSL ℝ JB := by
        apply ContinuousLinearMap.ext; intro v; simp
      rwa [heq] at hc
    have hw_d : HasFDerivAt (fun JB' : L2Rd d ↦ continuumWMod d μφ S φField O 0 (ρ₀ + α₀ • JB') α₀)
        (α₀ • fderiv ℝ (fun r' ↦ continuumWMod d μφ S φField O 0 r' α₀) (ρ₀ + α₀ • JB)) JB := by
      have hm_r : (0, ρ₀ + α₀ • JB, α₀) ∈ continuumExpMomentDomain d δ η :=
        (mem_continuumExpMomentDomain d).mpr ⟨hm.1, hm.2.1, hm.2.2⟩
      have hWMod_at : DifferentiableAt ℝ (fun r' ↦ continuumWMod d μφ S φField O 0 r' α₀)
          (ρ₀ + α₀ • JB) :=
        (((contDiffOn_continuumWMod hS hφF hO hδ hη hint hμφ).contDiffAt
          ((isOpen_continuumExpMomentDomain d δ η).mem_nhds hm_r)).comp (ρ₀ + α₀ • JB)
          (f := fun r' : L2Rd d ↦ ((0 : L2Rd d), r', α₀)) (by fun_prop)).differentiableAt
          (by simp)
      have haff : HasFDerivAt (fun JB' : L2Rd d ↦ ρ₀ + α₀ • JB')
          (α₀ • ContinuousLinearMap.id ℝ (L2Rd d)) JB := by
        have hs := ((hasFDerivAt_id (𝕜 := ℝ) JB).const_smul α₀).const_add ρ₀
        simpa using hs
      have hc := hWMod_at.hasFDerivAt.comp JB haff
      have heq : (fderiv ℝ (fun r' ↦ continuumWMod d μφ S φField O 0 r' α₀)
          (ρ₀ + α₀ • JB)).comp (α₀ • ContinuousLinearMap.id ℝ (L2Rd d)) =
          α₀ • fderiv ℝ (fun r' ↦ continuumWMod d μφ S φField O 0 r' α₀) (ρ₀ + α₀ • JB) := by
        apply ContinuousLinearMap.ext; intro v; simp
      rwa [heq] at hc
    have htot := (hquad_d.add hw_d).congr_of_eventuallyEq hW_eq_ev
    have htd : (InnerProductSpace.toDual ℝ (L2Rd d)).symm (innerSL ℝ JB) = JB := by
      apply (InnerProductSpace.toDual ℝ (L2Rd d)).injective
      rw [(InnerProductSpace.toDual ℝ (L2Rd d)).apply_symm_apply]
      apply ContinuousLinearMap.ext; intro v
      rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    rw [htot.fderiv]
    simp only [map_add, map_neg, map_smul, htd]
    rfl
  let T : (L2Rd d →L[ℝ] L2Rd d) := (α₀ ^ 2) • fderiv ℝ K (ρ₀ + α₀ • JB₀)
  have hT_norm : ‖T‖ < 1 := by
    dsimp only [T]
    rw [norm_smul, Real.norm_eq_abs, abs_sq]
    exact hsmall
  let u : (L2Rd d →L[ℝ] L2Rd d)ˣ := Units.oneSub T hT_norm
  let M_unit : (L2Rd d →L[ℝ] L2Rd d)ˣ := -u
  let M : L2Rd d ≃L[ℝ] L2Rd d := ContinuousLinearEquiv.equivOfInverse
    (M_unit : L2Rd d →L[ℝ] L2Rd d) (↑M_unit⁻¹ : L2Rd d →L[ℝ] L2Rd d)
    (fun x ↦ by
      change ((M_unit⁻¹ * M_unit : (L2Rd d →L[ℝ] L2Rd d)ˣ) : L2Rd d →L[ℝ] L2Rd d) x = x
      simp)
    (fun x ↦ by
      change ((M_unit * M_unit⁻¹ : (L2Rd d →L[ℝ] L2Rd d)ˣ) : L2Rd d →L[ℝ] L2Rd d) x = x
      simp)
  have hM : (M : L2Rd d →L[ℝ] L2Rd d) = fderiv ℝ (fun JB ↦
      (InnerProductSpace.toDual ℝ (L2Rd d)).symm
        (fderiv ℝ (fun JB' ↦ continuumW'B d μφ S φField O 0 JB' ρ₀ α₀) JB)) JB₀ := by
    have hK_line : HasFDerivAt (fun JB : L2Rd d ↦ -JB + α₀ • K (ρ₀ + α₀ • JB))
        (-ContinuousLinearMap.id ℝ (L2Rd d) + T) JB₀ := by
      have haff : HasFDerivAt (fun JB : L2Rd d ↦ ρ₀ + α₀ • JB)
          (α₀ • ContinuousLinearMap.id ℝ (L2Rd d)) JB₀ := by
        have hs := ((hasFDerivAt_id (𝕜 := ℝ) JB₀).const_smul α₀).const_add ρ₀
        simpa using hs
      have hKc := ((hK_diff.hasFDerivAt.comp JB₀ haff).const_smul α₀)
      have heq : α₀ • ((fderiv ℝ K (ρ₀ + α₀ • JB₀)).comp
          (α₀ • ContinuousLinearMap.id ℝ (L2Rd d))) = T := by
        apply ContinuousLinearMap.ext; intro v
        simp only [T, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_smul, sq]
      rw [heq] at hKc
      exact (hasFDerivAt_id JB₀).neg.add hKc
    have hM_val : (M : L2Rd d →L[ℝ] L2Rd d) = -ContinuousLinearMap.id ℝ (L2Rd d) + T := by
      change (-(u : L2Rd d →L[ℝ] L2Rd d)) = -ContinuousLinearMap.id ℝ (L2Rd d) + T
      rw [Units.val_oneSub]
      apply ContinuousLinearMap.ext; intro v
      simp only [neg_apply, sub_apply, one_apply_eq_self, add_apply,
        ContinuousLinearMap.id_apply]
      abel
    rw [hM_val, (hK_line.congr_of_eventuallyEq hG_ev).fderiv]
  have hc := hilbert_B_legendre_contDiffAt
    (W_un := fun q : L2Rd d × L2Rd d × ℝ ↦ continuumW'B d μφ S φField O 0 q.1 q.2.1 q.2.2)
    (Γ_un := fun y : L2Rd d × L2Rd d × ℝ ↦ continuumGamma'B μφ S φField O δ η 0 y.1 y.2.1 y.2.2)
    hD_open hW_cd hmem M hM hΓ_crit
  refine ⟨hc.1, hc.2.1, hc.2.2, fun h ↦ ?_⟩
  rw [hc.2.1 h, hc.2.2 h]
  have hB0 : fderiv ℝ (fun JB ↦ continuumW'B d μφ S φField O 0 JB ρ₀ α₀) JB₀ h =
      ⟪(InnerProductSpace.toDual ℝ (L2Rd d)).symm
        (fderiv ℝ (fun JB ↦ continuumW'B d μφ S φField O 0 JB ρ₀ α₀) JB₀), h⟫ :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
  rw [← hB0]
  exact continuum_ward_identity_W'B_fderiv hS hφF hO hδ hη hint hμφ hmem h

/-- **Continuum 1PI Effective Action Ward Identity at `φ = 0` (Eq. (25))**. -/
theorem continuum_ward_identity_gamma'B_zero_fderiv {JB₀ ρ₀ : L2Rd d} {α₀ : ℝ}
    (hmem : (0, JB₀, ρ₀, α₀) ∈ continuumExtMomentDomain d δ η)
    (heven : ∀ (Jφ JB ρ : L2Rd d) (α : ℝ),
      (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ η →
      continuumW'B d μφ S φField O (-Jφ) JB ρ α = continuumW'B d μφ S φField O Jφ JB ρ α)
    (hsmall : α₀ ^ 2 * ‖fderiv ℝ (fun r ↦ (InnerProductSpace.toDual ℝ (L2Rd d)).symm
      (fderiv ℝ (fun r' ↦ continuumWMod d μφ S φField O 0 r' α₀) r)) (ρ₀ + α₀ • JB₀)‖ < 1)
    (h : L2Rd d) :
    let B₀ := (InnerProductSpace.toDual ℝ (L2Rd d)).symm
      (fderiv ℝ (fun JB ↦ continuumW'B d μφ S φField O 0 JB ρ₀ α₀) JB₀)
    fderiv ℝ (fun B ↦ continuumGamma'B μφ S φField O δ η 0 B ρ₀ α₀) B₀ h =
      ⟪B₀, h⟫ - α₀ * fderiv ℝ (fun ρ ↦ continuumGamma'B μφ S φField O δ η 0 B₀ ρ α₀) ρ₀ h :=
  (continuumGamma'B_zero_contDiffAt_and_ward hS hφF hO hδ hη hint hμφ hmem heven hsmall).2.2.2 h

/-- **Equivalence between Continuum `Γ'_B` Ward Identity (Eq. (25)) and `W'_B` Ward Identity
(Eq. (27)) at `φ = 0`**. -/
theorem continuum_ward_identity_gamma'B_zero_iff_W'B {JB₀ ρ₀ : L2Rd d} {α₀ : ℝ}
    (hmem : (0, JB₀, ρ₀, α₀) ∈ continuumExtMomentDomain d δ η)
    (heven : ∀ (Jφ JB ρ : L2Rd d) (α : ℝ),
      (Jφ, JB, ρ, α) ∈ continuumExtMomentDomain d δ η →
      continuumW'B d μφ S φField O (-Jφ) JB ρ α = continuumW'B d μφ S φField O Jφ JB ρ α)
    (hsmall : α₀ ^ 2 * ‖fderiv ℝ (fun r ↦ (InnerProductSpace.toDual ℝ (L2Rd d)).symm
      (fderiv ℝ (fun r' ↦ continuumWMod d μφ S φField O 0 r' α₀) r)) (ρ₀ + α₀ • JB₀)‖ < 1)
    (h : L2Rd d) :
    let B₀ := (InnerProductSpace.toDual ℝ (L2Rd d)).symm
      (fderiv ℝ (fun JB ↦ continuumW'B d μφ S φField O 0 JB ρ₀ α₀) JB₀)
    (fderiv ℝ (fun B ↦ continuumGamma'B μφ S φField O δ η 0 B ρ₀ α₀) B₀ h =
      ⟪B₀, h⟫ - α₀ * fderiv ℝ (fun ρ ↦ continuumGamma'B μφ S φField O δ η 0 B₀ ρ α₀) ρ₀ h) ↔
    (-⟪JB₀, h⟫ = fderiv ℝ (fun JB ↦ continuumW'B d μφ S φField O 0 JB ρ₀ α₀) JB₀ h -
      α₀ * fderiv ℝ (fun ρ ↦ continuumW'B d μφ S φField O 0 JB₀ ρ α₀) ρ₀ h) := by
  have hc := continuumGamma'B_zero_contDiffAt_and_ward hS hφF hO hδ hη hint hμφ hmem heven hsmall
  dsimp only at hc ⊢
  have hB0 : fderiv ℝ (fun JB ↦ continuumW'B d μφ S φField O 0 JB ρ₀ α₀) JB₀ h =
      ⟪(InnerProductSpace.toDual ℝ (L2Rd d)).symm
        (fderiv ℝ (fun JB ↦ continuumW'B d μφ S φField O 0 JB ρ₀ α₀) JB₀), h⟫ :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
  rw [hc.2.1 h, hc.2.2.1 h, hB0]

end ContinuumGammaAnal
end ContinuumEffectiveActionGamma
end Papers.arxiv_2501_17138
