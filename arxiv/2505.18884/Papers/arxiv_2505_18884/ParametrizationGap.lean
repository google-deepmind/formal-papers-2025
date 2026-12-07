module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borna Khodabandeh, Amirabbas Afzali,
   Amirhossein Afsharrad, Seyed Shahabeddin Mousavi, Sanjay Lall, Sajjad Amini, Seyed-Mohsen
   Moosavi-Dezfooli, "LORE: Lagrangian-Optimized Robust Embeddings for Visual Encoders",
   arXiv:2505.18884 (v2), https://arxiv.org/abs/2505.18884v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import PaperLib.Optimization.Conic.Duality
public import Papers.arxiv_2505_18884.Suboptimality

/-!
# Lagrangian Duality, Slater Strong Duality, and Parametrization Gap Bounds

This module formalizes Appendix B of LORE
("Lagrangian-Optimized Robust Embeddings for Visual Encoders", `arXiv:2505.18884v2`):

1. **Weak duality and $O(\xi)$ dual parametrization error**: weak duality in `EReal` and `ℝ`
   (`dualOptValEReal_le_primalOptValEReal`, `dualOptVal_le_primalOptVal`), Lagrangian sensitivity
   in `lam` (`abs_lagrangian_sub_le`), and the dual restriction error bound under $L^1$ density
   (`dualOptVal_sub_paramDualOptVal_le`).
2. **Convexified tightened primal program**: `tightFidelityClass`, `tildePrimalOptVal`,
   `tildeLagrangian`, `tildeLagrangian_eq_lagrangian_add`, and `dualOptVal_ge_tildeInf_sub`.
3. **Unconditional finite-support Slater strong duality**: convexity of `pointwiseAdvLoss` and
   `expectedAdvLoss` (`convexOn_pointwiseAdvLoss`, `convexOn_expectedAdvLoss`) and conic separation
   strong duality with an explicit $L^1$ dual-multiplier bound
   (`finite_support_slater_strong_duality`) proved via `Convex.exists_ne_zero_forall_inner_nonneg`.
4. **Repaired parametrization gap lower bound**: `parametrization_gap_repaired` and
   `parametrization_gap_unit_lipschitz`, carrying both the first-argument Lipschitz constant $L_d$
   and the slack-multiplier penalty $-\eta \mathbb{E}[\tilde\lambda^*(x)]$.

Concrete counterexamples and joint non-vacuity witnesses live in
`Papers.arxiv_2505_18884.ParametrizationWitnesses`.

## Main declarations

* `Papers.arxiv_2505_18884.dualOptValEReal_le_primalOptValEReal`,
  `Papers.arxiv_2505_18884.dualOptVal_le_primalOptVal`
* `Papers.arxiv_2505_18884.abs_lagrangian_sub_le`,
  `Papers.arxiv_2505_18884.dualOptVal_sub_paramDualOptVal_le`
* `Papers.arxiv_2505_18884.tightFidelityClass`, `Papers.arxiv_2505_18884.tildePrimalOptVal`,
  `Papers.arxiv_2505_18884.tildeLagrangian`,
  `Papers.arxiv_2505_18884.tildeLagrangian_eq_lagrangian_add`,
  `Papers.arxiv_2505_18884.dualOptVal_ge_tildeInf_sub`
* `Papers.arxiv_2505_18884.convexOn_pointwiseAdvLoss`,
  `Papers.arxiv_2505_18884.convexOn_expectedAdvLoss`,
  `Papers.arxiv_2505_18884.finite_support_slater_strong_duality`
* `Papers.arxiv_2505_18884.parametrization_gap_repaired`,
  `Papers.arxiv_2505_18884.parametrization_gap_unit_lipschitz`,
  `Papers.arxiv_2505_18884.parametrization_gap_finite_support`

## Source correspondence

* `sec/appendix.tex:271-274`: `dualOptValEReal_le_primalOptValEReal`, `dualOptVal_le_primalOptVal`
* `sec/appendix.tex:275-307`: `tightFidelityClass`, `tildePrimalOptVal`, `tildeLagrangian`,
  `tildeLagrangian_eq_lagrangian_add`, `dualOptVal_ge_tildeInf_sub`,
  `finite_support_slater_strong_duality`
* `sec/appendix.tex:309-342`: `parametrization_gap_repaired`, `parametrization_gap_unit_lipschitz`,
  `parametrization_gap_finite_support`
* `sec/appendix.tex:343-351`: `abs_lagrangian_sub_le`, `dualOptVal_sub_paramDualOptVal_le`

## Formalization Notes

In `arXiv:2505.18884v2`, Appendix B (`sec/appendix.tex:309-342`) concludes $\tilde\lambda^* = 0$
a.e. from complementary slackness, drops $-\eta \mathbb{E}[\tilde\lambda^*(x)]$ in passing from
$d^* \ge \tilde p^* - \eta \mathbb{E}[\tilde\lambda^*(x)]$ to $d^* \ge \tilde p^*$, and drops $L_d$
and pointwise slack alignment in the approximation step; `parametrization_gap_repaired` proves the
corrected lower bound (see `ParametrizationWitnesses.lean` for concrete counterexamples). For
general probability measures, `parametrization_gap_repaired` takes strong duality `htildeStrong` of
the convexified tightened problem as an explicit hypothesis, while
`finite_support_slater_strong_duality` and `parametrization_gap_finite_support` discharge it
unconditionally (with an explicit $L^1$ multiplier bound) whenever $\mu$ has finite support.
In `dualOptVal_sub_paramDualOptVal_le` (`sec/appendix.tex:343-351`), an explicit uniform a.e.
residual bound $M$ on $|d(\phi(x), \phi_0(x)) - \rho m(x)|$ is included because $L^1(\mu)$-closeness
of dual multipliers within $\xi$ only yields an $O(\xi)$ dual error bound under bounded constraint
residuals.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2505_18884

/-! ### 1. Weak Duality and Parameterized Dual Approximation Error -/
section WeakAndParamDual

/-- Weak duality in `EReal`: `⨆ lam ∈ Lambda, ⨅ φ ∈ H, L(φ, lam) ≤ ⨅ φ ∈ H_ρ, l_adv(φ)` whenever
`Lambda ⊆ dualCone X` and integrability holds on feasible `φ ∈ H_ρ` and `lam ∈ Lambda`. -/
theorem dualOptValEReal_le_primalOptValEReal {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} {Δ : Set X} {φ₀ : X → Y} {m : X → ℝ} {ρ : ℝ}
    {H : Set (X → Y)} {Lambda : Set (X → ℝ)} (hLambda : Lambda ⊆ dualCone X)
    (hintAdv : ∀ φ ∈ fidelityClass μ d φ₀ m ρ H,
      Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x) μ)
    (hintL : ∀ φ ∈ fidelityClass μ d φ₀ m ρ H, ∀ lam ∈ Lambda,
      Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x +
        lam x * (d (φ x) (φ₀ x) - ρ * m x)) μ) :
    (⨆ lam ∈ Lambda, ⨅ φ ∈ H, (lagrangian μ d Δ φ₀ m ρ φ lam : EReal)) ≤
      ⨅ φ ∈ fidelityClass μ d φ₀ m ρ H, (expectedAdvLoss μ d Δ φ φ₀ : EReal) := by
  refine iSup₂_le fun lam hlam ↦ le_iInf₂ fun φ hφ ↦ ?_
  exact iInf₂_le_of_le φ (mem_fidelityClass_iff.mp hφ).1 (EReal.coe_le_coe_iff.mpr
    (lagrangian_le_expectedAdvLoss_of_mem hφ (mem_dualCone_iff.mp (hLambda hlam))
      (hintL φ hφ lam hlam) (hintAdv φ hφ)))

/-- Real-valued weak duality `dualOptVal ≤ primalOptVal` when `Lambda ⊆ dualCone X`, `d ≥ 0`,
`fidelityClass` is nonempty, and integrability holds on feasible `φ ∈ H_ρ` and `lam ∈ Lambda`. -/
theorem dualOptVal_le_primalOptVal {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} (hd : ∀ u v, 0 ≤ d u v) {Δ : Set X} {φ₀ : X → Y}
    {m : X → ℝ} {ρ : ℝ} {H : Set (X → Y)} {Lambda : Set (X → ℝ)}
    (hLambda : Lambda ⊆ dualCone X) (hne : (fidelityClass μ d φ₀ m ρ H).Nonempty)
    (hintAdv : ∀ φ ∈ fidelityClass μ d φ₀ m ρ H,
      Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x) μ)
    (hintL : ∀ φ ∈ fidelityClass μ d φ₀ m ρ H, ∀ lam ∈ Lambda,
      Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x +
        lam x * (d (φ x) (φ₀ x) - ρ * m x)) μ) :
    dualOptVal μ d Δ φ₀ m ρ H Lambda ≤ primalOptVal μ d Δ φ₀ m ρ H := by
  have hprimal_nn : 0 ≤ primalOptVal μ d Δ φ₀ m ρ H := by
    rw [primalOptVal_def]
    exact Real.sInf_nonneg fun _ ⟨ψ, _, h⟩ ↦ h ▸ expectedAdvLoss_nonneg μ hd Δ ψ φ₀
  rcases Lambda.eq_empty_or_nonempty with rfl | hLne
  · simp [dualOptVal_def, hprimal_nn]
  · rw [dualOptVal_def]
    refine csSup_le (hLne.image _) ?_
    rintro _ ⟨lam, hlam, rfl⟩
    by_cases hbdd : BddBelow ((fun φ ↦ lagrangian μ d Δ φ₀ m ρ φ lam) '' H)
    · rw [primalOptVal_def]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨φ, hφ, rfl⟩
      dsimp only
      rw [dualEval_def]
      exact (csInf_le hbdd ⟨φ, (mem_fidelityClass_iff.mp hφ).1, rfl⟩).trans
        (lagrangian_le_expectedAdvLoss_of_mem hφ (mem_dualCone_iff.mp (hLambda hlam))
          (hintL φ hφ lam hlam) (hintAdv φ hφ))
    · dsimp only
      rw [dualEval_def, Real.sInf_of_not_bddBelow hbdd]
      exact hprimal_nn

/-- Sensitivity of the Lagrangian with respect to $L^1(\mu)$ perturbations of the dual function
under a uniform a.e. residual bound `|d(φ x, φ₀ x) - ρ * m x| ≤ M`. -/
theorem abs_lagrangian_sub_le {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} {Δ : Set X} {φ₀ : X → Y} {m : X → ℝ} {ρ M : ℝ}
    {φ : X → Y} {lam₁ lam₂ : X → ℝ}
    (hres : ∀ᵐ x ∂μ, |d (φ x) (φ₀ x) - ρ * m x| ≤ M)
    (hint₁ : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x +
      lam₁ x * (d (φ x) (φ₀ x) - ρ * m x)) μ)
    (hint₂ : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x +
      lam₂ x * (d (φ x) (φ₀ x) - ρ * m x)) μ)
    (hintLam : Integrable (fun x ↦ |lam₁ x - lam₂ x|) μ) :
    |lagrangian μ d Δ φ₀ m ρ φ lam₁ - lagrangian μ d Δ φ₀ m ρ φ lam₂| ≤
      M * ∫ x, |lam₁ x - lam₂ x| ∂μ := by
  have hsub_eq : (fun x ↦ (lam₁ x - lam₂ x) * (d (φ x) (φ₀ x) - ρ * m x)) =
      (fun x ↦ (pointwiseAdvLoss d Δ φ φ₀ x + lam₁ x * (d (φ x) (φ₀ x) - ρ * m x)) -
        (pointwiseAdvLoss d Δ φ φ₀ x + lam₂ x * (d (φ x) (φ₀ x) - ρ * m x))) := by
    ext x; ring
  have hint_diff : Integrable (fun x ↦ (lam₁ x - lam₂ x) * (d (φ x) (φ₀ x) - ρ * m x)) μ :=
    hsub_eq ▸ hint₁.sub hint₂
  rw [lagrangian_def, lagrangian_def, ← integral_sub hint₁ hint₂]
  have heq : ∫ x, (pointwiseAdvLoss d Δ φ φ₀ x + lam₁ x * (d (φ x) (φ₀ x) - ρ * m x) -
      (pointwiseAdvLoss d Δ φ φ₀ x + lam₂ x * (d (φ x) (φ₀ x) - ρ * m x))) ∂μ =
      ∫ x, (lam₁ x - lam₂ x) * (d (φ x) (φ₀ x) - ρ * m x) ∂μ := by
    congr 1; exact hsub_eq.symm
  rw [heq, ← Real.norm_eq_abs]
  calc ‖∫ x, (lam₁ x - lam₂ x) * (d (φ x) (φ₀ x) - ρ * m x) ∂μ‖
      ≤ ∫ x, ‖(lam₁ x - lam₂ x) * (d (φ x) (φ₀ x) - ρ * m x)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, |lam₁ x - lam₂ x| * M ∂μ := by
        refine integral_mono_ae hint_diff.norm (hintLam.mul_const M) (hres.mono fun x hx ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = (∫ x, |lam₁ x - lam₂ x| ∂μ) * M := integral_mul_const M _
    _ = M * ∫ x, |lam₁ x - lam₂ x| ∂μ := mul_comm _ M

/-- Parameterized dual approximation error bound: if `Lambda_Ω ⊆ Lambda` approximates every
`lam ∈ Lambda` within $L^1(\mu)$ distance `ξ` and residuals are uniformly bounded by `M` a.e.,
then `0 ≤ dualOptVal ... Lambda - dualOptVal ... Lambda_Ω ≤ M * ξ`. -/
theorem dualOptVal_sub_paramDualOptVal_le {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} {Δ : Set X} {φ₀ : X → Y} {m : X → ℝ} {ρ M ξ : ℝ}
    (hM : 0 ≤ M) (hξ : 0 ≤ ξ) {H : Set (X → Y)} (hH : H.Nonempty)
    {Lambda Lambda_Ω : Set (X → ℝ)} (hsub : Lambda_Ω ⊆ Lambda) (hLΩ : Lambda_Ω.Nonempty)
    (hres : ∀ φ ∈ H, ∀ᵐ x ∂μ, |d (φ x) (φ₀ x) - ρ * m x| ≤ M)
    (happrox : ∀ lam ∈ Lambda, ∃ lam_ω ∈ Lambda_Ω,
      Integrable (fun x ↦ |lam x - lam_ω x|) μ ∧ ∫ x, |lam x - lam_ω x| ∂μ ≤ ξ)
    (hintL : ∀ φ ∈ H, ∀ lam ∈ Lambda,
      Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x +
        lam x * (d (φ x) (φ₀ x) - ρ * m x)) μ)
    (hbdd : BddAbove ((fun lam ↦ dualEval μ d Δ φ₀ m ρ H lam) '' Lambda)) :
    0 ≤ dualOptVal μ d Δ φ₀ m ρ H Lambda - dualOptVal μ d Δ φ₀ m ρ H Lambda_Ω ∧
      dualOptVal μ d Δ φ₀ m ρ H Lambda - dualOptVal μ d Δ φ₀ m ρ H Lambda_Ω ≤ M * ξ := by
  have hlow : dualOptVal μ d Δ φ₀ m ρ H Lambda_Ω ≤ dualOptVal μ d Δ φ₀ m ρ H Lambda := by
    rw [dualOptVal_def, dualOptVal_def]
    exact csSup_le_csSup hbdd (hLΩ.image _) (image_mono hsub)
  have hup : dualOptVal μ d Δ φ₀ m ρ H Lambda ≤ dualOptVal μ d Δ φ₀ m ρ H Lambda_Ω + M * ξ := by
    have hLne : Lambda.Nonempty := hLΩ.mono hsub
    rw [dualOptVal_def]
    refine csSup_le (hLne.image _) ?_
    rintro _ ⟨lam, hlam, rfl⟩
    obtain ⟨lam_ω, hlam_ω, hint_lam, hdist⟩ := happrox lam hlam
    have hpt : ∀ φ ∈ H,
        |lagrangian μ d Δ φ₀ m ρ φ lam - lagrangian μ d Δ φ₀ m ρ φ lam_ω| ≤ M * ξ := by
      intro φ hφ
      exact (abs_lagrangian_sub_le (hres φ hφ) (hintL φ hφ lam hlam)
        (hintL φ hφ lam_ω (hsub hlam_ω)) hint_lam).trans
        (mul_le_mul_of_nonneg_left hdist hM)
    have heval : dualEval μ d Δ φ₀ m ρ H lam ≤ dualEval μ d Δ φ₀ m ρ H lam_ω + M * ξ := by
      by_cases hbw : BddBelow ((fun φ ↦ lagrangian μ d Δ φ₀ m ρ φ lam_ω) '' H)
      · obtain ⟨b, hb⟩ := hbw
        have hbdd_lam : BddBelow ((fun φ ↦ lagrangian μ d Δ φ₀ m ρ φ lam) '' H) := by
          refine ⟨b - M * ξ, ?_⟩
          rintro _ ⟨φ, hφ, rfl⟩
          have h1 := hb ⟨φ, hφ, rfl⟩
          have h2 := (abs_sub_le_iff.mp (hpt φ hφ)).2
          linarith
        have hle_lam_ω : dualEval μ d Δ φ₀ m ρ H lam - M * ξ ≤ dualEval μ d Δ φ₀ m ρ H lam_ω := by
          rw [dualEval_def, dualEval_def]
          refine le_csInf (hH.image _) ?_
          rintro _ ⟨φ, hφ, rfl⟩
          have hcs := csInf_le hbdd_lam ⟨φ, hφ, rfl⟩
          have h1 := (abs_sub_le_iff.mp (hpt φ hφ)).1
          dsimp only at hcs
          linarith
        linarith
      · have hnb_lam : ¬ BddBelow ((fun φ ↦ lagrangian μ d Δ φ₀ m ρ φ lam) '' H) := by
          rintro ⟨b, hb⟩
          refine hbw ⟨b - M * ξ, ?_⟩
          rintro _ ⟨φ, hφ, rfl⟩
          have h1 := hb ⟨φ, hφ, rfl⟩
          have h2 := (abs_sub_le_iff.mp (hpt φ hφ)).1
          linarith
        rw [dualEval_def, dualEval_def, Real.sInf_of_not_bddBelow hnb_lam,
          Real.sInf_of_not_bddBelow hbw]
        exact le_add_of_nonneg_right (mul_nonneg hM hξ)
    have hsup_ω : dualEval μ d Δ φ₀ m ρ H lam_ω ≤ dualOptVal μ d Δ φ₀ m ρ H Lambda_Ω := by
      rw [dualOptVal_def]
      exact le_csSup (hbdd.mono (image_mono hsub)) ⟨lam_ω, hlam_ω, rfl⟩
    linarith
  exact ⟨sub_nonneg.mpr hlow, sub_le_iff_le_add'.mpr (by linarith)⟩

end WeakAndParamDual

/-! ### 2. Convexified Tightened Primal Program -/
section ConvexifiedTightProgram

/-- Tightened convexified fidelity class
$\widetilde{\mathcal{H}}_{\rho,\eta} = \{g \in \mathrm{conv}(\mathcal{H}) \mid
d(g(x), \phi_0(x)) \le \rho m(x) - \eta\text{ a.e.}\}$. -/
def tightFidelityClass {X Y : Type*} [MeasurableSpace X] [AddCommMonoid Y] [Module ℝ Y]
    (μ : Measure X) (d : Y → Y → ℝ) (φ₀ : X → Y) (m : X → ℝ) (ρ η : ℝ)
    (H : Set (X → Y)) : Set (X → Y) :=
  {g ∈ convexHull ℝ H | ∀ᵐ x ∂μ, d (g x) (φ₀ x) ≤ ρ * m x - η}

/-- Definitional expansion of `tightFidelityClass`. -/
lemma tightFidelityClass_def {X Y : Type*} [MeasurableSpace X] [AddCommMonoid Y] [Module ℝ Y]
    (μ : Measure X) (d : Y → Y → ℝ) (φ₀ : X → Y) (m : X → ℝ) (ρ η : ℝ)
    (H : Set (X → Y)) :
    tightFidelityClass μ d φ₀ m ρ η H =
      {g ∈ convexHull ℝ H | ∀ᵐ x ∂μ, d (g x) (φ₀ x) ≤ ρ * m x - η} := by rfl

/-- Membership characterization for `tightFidelityClass`. -/
@[grind =] theorem mem_tightFidelityClass_iff {X Y : Type*} [MeasurableSpace X]
    [AddCommMonoid Y] [Module ℝ Y] {μ : Measure X} {d : Y → Y → ℝ} {φ₀ : X → Y}
    {m : X → ℝ} {ρ η : ℝ} {H : Set (X → Y)} {g : X → Y} :
    g ∈ tightFidelityClass μ d φ₀ m ρ η H ↔
      g ∈ convexHull ℝ H ∧ ∀ᵐ x ∂μ, d (g x) (φ₀ x) ≤ ρ * m x - η := Iff.rfl

/-- Tightened convexified primal optimal value
$\tilde{p}^* = \inf_{g \in \widetilde{\mathcal{H}}_{\rho,\eta}} \ell_{\mathrm{adv}}(g; \phi_0)$. -/
def tildePrimalOptVal {X Y : Type*} [MeasurableSpace X] [Add X]
    [AddCommMonoid Y] [Module ℝ Y]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ η : ℝ)
    (H : Set (X → Y)) : ℝ :=
  sInf ((fun g ↦ expectedAdvLoss μ d Δ g φ₀) '' tightFidelityClass μ d φ₀ m ρ η H)

/-- Definitional expansion of `tildePrimalOptVal`. -/
lemma tildePrimalOptVal_def {X Y : Type*} [MeasurableSpace X] [Add X]
    [AddCommMonoid Y] [Module ℝ Y]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ η : ℝ)
    (H : Set (X → Y)) :
    tildePrimalOptVal μ d Δ φ₀ m ρ η H =
      sInf ((fun g ↦ expectedAdvLoss μ d Δ g φ₀) '' tightFidelityClass μ d φ₀ m ρ η H) := by rfl

/-- When $d \ge 0$, `tildePrimalOptVal` is nonnegative. -/
theorem tildePrimalOptVal_nonneg {X Y : Type*} [MeasurableSpace X] [Add X]
    [AddCommMonoid Y] [Module ℝ Y]
    (μ : Measure X) {d : Y → Y → ℝ} (hd : ∀ u v, 0 ≤ d u v) (Δ : Set X) (φ₀ : X → Y)
    (m : X → ℝ) (ρ η : ℝ) (H : Set (X → Y)) :
    0 ≤ tildePrimalOptVal μ d Δ φ₀ m ρ η H :=
  Real.sInf_nonneg fun _ ⟨g, _, h⟩ ↦ h ▸ expectedAdvLoss_nonneg μ hd Δ g φ₀

/-- Any $g \in \widetilde{\mathcal{H}}_{\rho,\eta}$ upper-bounds `tildePrimalOptVal`
when $d \ge 0$. -/
theorem tildePrimalOptVal_le_of_mem {X Y : Type*} [MeasurableSpace X] [Add X]
    [AddCommMonoid Y] [Module ℝ Y]
    {μ : Measure X} {d : Y → Y → ℝ} (hd : ∀ u v, 0 ≤ d u v) {Δ : Set X} {φ₀ : X → Y}
    {m : X → ℝ} {ρ η : ℝ} {H : Set (X → Y)} {g : X → Y}
    (hg : g ∈ tightFidelityClass μ d φ₀ m ρ η H) :
    tildePrimalOptVal μ d Δ φ₀ m ρ η H ≤ expectedAdvLoss μ d Δ g φ₀ :=
  csInf_le ⟨0, fun _ ⟨ψ, _, h⟩ ↦ h ▸ expectedAdvLoss_nonneg μ hd Δ ψ φ₀⟩ ⟨g, hg, rfl⟩

/-- Tightened Lagrangian functional
$\tilde{L}(g, \lambda) = \mathbb{E}_x[\ell_{\mathrm{adv}}(g, x; \phi_0) +
\lambda(x)(d(g(x), \phi_0(x)) - \rho m(x) + \eta)]$. -/
def tildeLagrangian {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ η : ℝ)
    (g : X → Y) (lam : X → ℝ) : ℝ :=
  ∫ x, (pointwiseAdvLoss d Δ g φ₀ x + lam x * (d (g x) (φ₀ x) - ρ * m x + η)) ∂μ

/-- Definitional expansion of `tildeLagrangian`. -/
lemma tildeLagrangian_def {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ η : ℝ)
    (g : X → Y) (lam : X → ℝ) :
    tildeLagrangian μ d Δ φ₀ m ρ η g lam =
      ∫ x, (pointwiseAdvLoss d Δ g φ₀ x + lam x * (d (g x) (φ₀ x) - ρ * m x + η)) ∂μ := by rfl

/-- Decomposition $\tilde{L}(g, \lambda) = L(g, \lambda) + \eta\,\mathbb{E}[\lambda(x)]$ under
integrability. -/
theorem tildeLagrangian_eq_lagrangian_add {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} {Δ : Set X} {φ₀ : X → Y} {m : X → ℝ} {ρ η : ℝ}
    {g : X → Y} {lam : X → ℝ}
    (hintL : Integrable (fun x ↦ pointwiseAdvLoss d Δ g φ₀ x +
      lam x * (d (g x) (φ₀ x) - ρ * m x)) μ)
    (hintLam : Integrable lam μ) :
    tildeLagrangian μ d Δ φ₀ m ρ η g lam =
      lagrangian μ d Δ φ₀ m ρ g lam + η * ∫ x, lam x ∂μ := by
  have heq : (fun x ↦ pointwiseAdvLoss d Δ g φ₀ x + lam x * (d (g x) (φ₀ x) - ρ * m x + η)) =
      fun x ↦ (pointwiseAdvLoss d Δ g φ₀ x + lam x * (d (g x) (φ₀ x) - ρ * m x)) +
        η * lam x := by
    ext x; ring
  rw [tildeLagrangian_def, heq, integral_add hintL (hintLam.const_mul η), integral_const_mul,
    lagrangian_def]

/-- Lower bound linking `dualOptVal` over `H` to the convexified infimum of `tildeLagrangian` at
any `lam_tilde ∈ Lambda`. -/
theorem dualOptVal_ge_tildeInf_sub {X Y : Type*} [MeasurableSpace X] [Add X]
    [AddCommMonoid Y] [Module ℝ Y]
    {μ : Measure X} {d : Y → Y → ℝ} {Δ : Set X} {φ₀ : X → Y} {m : X → ℝ} {ρ η : ℝ}
    {H : Set (X → Y)} (hH : H.Nonempty) {Lambda : Set (X → ℝ)} {lam_tilde : X → ℝ}
    (hlam : lam_tilde ∈ Lambda)
    (hbddDual : BddAbove ((fun lam ↦ dualEval μ d Δ φ₀ m ρ H lam) '' Lambda))
    (hbddTilde : BddBelow ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) ''
      convexHull ℝ H))
    (hintLam : Integrable lam_tilde μ)
    (hintL : ∀ g ∈ convexHull ℝ H, Integrable (fun x ↦ pointwiseAdvLoss d Δ g φ₀ x +
      lam_tilde x * (d (g x) (φ₀ x) - ρ * m x)) μ) :
    sInf ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) '' convexHull ℝ H) -
        η * ∫ x, lam_tilde x ∂μ ≤
      dualOptVal μ d Δ φ₀ m ρ H Lambda := by
  have h1 : sInf ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) '' convexHull ℝ H) -
      η * ∫ x, lam_tilde x ∂μ ≤ dualEval μ d Δ φ₀ m ρ H lam_tilde := by
    rw [dualEval_def]
    refine le_csInf (hH.image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hφc : φ ∈ convexHull ℝ H := subset_convexHull ℝ H hφ
    have hle := csInf_le hbddTilde ⟨φ, hφc, rfl⟩
    dsimp only at hle ⊢
    rw [tildeLagrangian_eq_lagrangian_add (hintL φ hφc) hintLam] at hle
    linarith
  have h2 : dualEval μ d Δ φ₀ m ρ H lam_tilde ≤ dualOptVal μ d Δ φ₀ m ρ H Lambda := by
    rw [dualOptVal_def]
    exact le_csSup hbddDual ⟨lam_tilde, hlam, rfl⟩
  exact h1.trans h2

end ConvexifiedTightProgram

/-! ### 3. Unconditional Finite-Support Slater Strong Duality -/
section FiniteSupportSlater

/-- Convexity of `g ↦ pointwiseAdvLoss d Δ g φ₀ x` on any convex set `S` when `u ↦ d u c` is
convex and the adversarial suprema on `S` are bounded above. -/
theorem convexOn_pointwiseAdvLoss {X Y : Type*} [Add X] [AddCommMonoid Y] [Module ℝ Y]
    {d : Y → Y → ℝ} (hd : ∀ c, ConvexOn ℝ Set.univ (fun u ↦ d u c))
    {Δ : Set X} (hΔ : Δ.Nonempty) (φ₀ : X → Y) {S : Set (X → Y)} (hS : Convex ℝ S)
    (hbdd : ∀ g ∈ S, ∀ x, BddAbove ((fun δ ↦ d (g (x + δ)) (φ₀ x)) '' Δ)) (x : X) :
    ConvexOn ℝ S (fun g ↦ pointwiseAdvLoss d Δ g φ₀ x) := by
  refine ⟨hS, fun g₁ hg₁ g₂ hg₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [pointwiseAdvLoss_def]
  refine csSup_le (hΔ.image _) ?_
  rintro _ ⟨δ, hδ, rfl⟩
  have hconv := (hd (φ₀ x)).2 (x := g₁ (x + δ)) (y := g₂ (x + δ)) trivial trivial ha hb hab
  change d (a • g₁ (x + δ) + b • g₂ (x + δ)) (φ₀ x) ≤
    a * pointwiseAdvLoss d Δ g₁ φ₀ x + b * pointwiseAdvLoss d Δ g₂ φ₀ x
  have h1 : d (g₁ (x + δ)) (φ₀ x) ≤ pointwiseAdvLoss d Δ g₁ φ₀ x :=
    le_pointwiseAdvLoss (hbdd g₁ hg₁ x) hδ
  have h2 : d (g₂ (x + δ)) (φ₀ x) ≤ pointwiseAdvLoss d Δ g₂ φ₀ x :=
    le_pointwiseAdvLoss (hbdd g₂ hg₂ x) hδ
  calc d (a • g₁ (x + δ) + b • g₂ (x + δ)) (φ₀ x)
      ≤ a * d (g₁ (x + δ)) (φ₀ x) + b * d (g₂ (x + δ)) (φ₀ x) := hconv
    _ ≤ a * pointwiseAdvLoss d Δ g₁ φ₀ x + b * pointwiseAdvLoss d Δ g₂ φ₀ x :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Convexity of `g ↦ expectedAdvLoss μ d Δ g φ₀` on any convex set `S` under pointwise convexity
of `d`, boundedness, and integrability. -/
theorem convexOn_expectedAdvLoss {X Y : Type*} [MeasurableSpace X] [Add X]
    [AddCommMonoid Y] [Module ℝ Y] {μ : Measure X} {d : Y → Y → ℝ}
    (hd : ∀ c, ConvexOn ℝ Set.univ (fun u ↦ d u c))
    {Δ : Set X} (hΔ : Δ.Nonempty) (φ₀ : X → Y) {S : Set (X → Y)} (hS : Convex ℝ S)
    (hbdd : ∀ g ∈ S, ∀ x, BddAbove ((fun δ ↦ d (g (x + δ)) (φ₀ x)) '' Δ))
    (hint : ∀ g ∈ S, Integrable (fun x ↦ pointwiseAdvLoss d Δ g φ₀ x) μ) :
    ConvexOn ℝ S (fun g ↦ expectedAdvLoss μ d Δ g φ₀) := by
  refine ⟨hS, fun g₁ hg₁ g₂ hg₂ a b ha hb hab ↦ ?_⟩
  have hmem : a • g₁ + b • g₂ ∈ S := hS hg₁ hg₂ ha hb hab
  have hpt : ∀ x, pointwiseAdvLoss d Δ (a • g₁ + b • g₂) φ₀ x ≤
      a * pointwiseAdvLoss d Δ g₁ φ₀ x + b * pointwiseAdvLoss d Δ g₂ φ₀ x := fun x ↦
    (convexOn_pointwiseAdvLoss hd hΔ φ₀ hS hbdd x).2 hg₁ hg₂ ha hb hab
  dsimp only
  rw [expectedAdvLoss_def, expectedAdvLoss_def, expectedAdvLoss_def]
  calc ∫ x, pointwiseAdvLoss d Δ (a • g₁ + b • g₂) φ₀ x ∂μ
      ≤ ∫ x, (a * pointwiseAdvLoss d Δ g₁ φ₀ x + b * pointwiseAdvLoss d Δ g₂ φ₀ x) ∂μ :=
        integral_mono (hint _ hmem)
          (((hint g₁ hg₁).const_mul a).add ((hint g₂ hg₂).const_mul b)) hpt
    _ = a • (∫ x, pointwiseAdvLoss d Δ g₁ φ₀ x ∂μ) +
          b • (∫ x, pointwiseAdvLoss d Δ g₂ φ₀ x ∂μ) := by
        rw [integral_add ((hint g₁ hg₁).const_mul a) ((hint g₂ hg₂).const_mul b),
          integral_const_mul, integral_const_mul, smul_eq_mul, smul_eq_mul]

private lemma ae_of_finset_support_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {S : Finset X}
    (hS : μ (S : Set X)ᶜ = 0) (P : X → Prop)
    (h : ∀ x : X, 0 < μ.real {x} → P x) :
    ∀ᵐ x ∂μ, P x := by
  classical
  let T : Set X := {x : X | x ∈ S ∧ ¬ P x}
  have hTsub : T ⊆ (S : Set X) := fun _ hx ↦ hx.1
  have hTc : T.Countable := (S.finite_toSet.subset hTsub).countable
  rw [ae_iff]
  have hsub : {x | ¬ P x} ⊆ (S : Set X)ᶜ ∪ ⋃ x ∈ T, ({x} : Set X) := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inr (Set.mem_biUnion ⟨hxS, hx⟩ (Set.mem_singleton x))
    · exact Or.inl hxS
  refine measure_mono_null hsub (measure_union_null hS ((measure_biUnion_null_iff hTc).mpr ?_))
  intro x hx
  by_contra hne
  exact hx.2 (h x (ENNReal.toReal_pos hne (measure_ne_top μ {x})))

private lemma ae_eq_finset_indicator {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Finset X} (hS : μ (S : Set X)ᶜ = 0) (f : X → ℝ) :
    f =ᵐ[μ] fun x ↦ ∑ s ∈ S, Set.indicator {s} (fun _ ↦ f s) x := by
  classical
  change ∀ᵐ x ∂μ, f x = ∑ s ∈ S, Set.indicator {s} (fun _ ↦ f s) x
  rw [ae_iff]
  refine measure_mono_null ?_ hS
  intro x hx hxS
  refine hx ?_
  rw [Finset.sum_eq_single_of_mem x hxS]
  · simp
  · intro s _ hsx
    simp [Set.indicator_of_notMem, Ne.symm hsx]

private lemma integrable_of_finset_support {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsFiniteMeasure μ] {S : Finset X}
    (hS : μ (S : Set X)ᶜ = 0) (f : X → ℝ) :
    Integrable f μ := by
  classical
  let fS : X → ℝ := fun x ↦ ∑ s ∈ S, Set.indicator {s} (fun _ ↦ f s) x
  have hfS : Integrable fS μ :=
    integrable_finsetSum S fun s _ ↦
      (integrable_const (f s)).indicator (measurableSet_singleton s)
  exact hfS.congr (ae_eq_finset_indicator hS f).symm

private lemma integral_eq_sum_of_finset_support {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsFiniteMeasure μ] {S : Finset X}
    (hS : μ (S : Set X)ᶜ = 0) (f : X → ℝ) :
    (∫ x, f x ∂μ) = ∑ s ∈ S, μ.real {s} * f s := by
  classical
  let fS : X → ℝ := fun x ↦ ∑ s ∈ S, Set.indicator {s} (fun _ ↦ f s) x
  rw [integral_congr_ae (ae_eq_finset_indicator hS f),
    integral_finsetSum S fun s _ ↦
      (integrable_const (f s)).indicator (measurableSet_singleton s)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_indicator (measurableSet_singleton s), setIntegral_const, smul_eq_mul]

private lemma nonneg_of_forall_pos_add_mul_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  let t : ℝ := (-a / 2) / (|b| + 1)
  have ht : 0 < t := div_pos (by linarith) hb1
  have hle : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  have hlt : t * (|b| + 1) = -a / 2 := div_mul_cancel₀ (-a / 2) hb1.ne'
  nlinarith [h t ht, abs_nonneg b]

/-- Unconditional finite-support Slater strong duality for the convexified tightened program:
using `Convex.exists_ne_zero_forall_inner_nonneg`, whenever `μ` is a finitely supported probability
measure on `X`, `u ↦ d u c` is convex, `d ≥ 0`, and `φ_slater ∈ convexHull ℝ H` is strictly
feasible on the support of `μ`, there exists `lam_tilde ≥ 0` attaining `tildePrimalOptVal`
together with an $L^1$ multiplier bound inversely proportional to the strict Slater margin
`s_min > 0`. -/
theorem finite_support_slater_strong_duality {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Add X] [AddCommGroup Y] [Module ℝ Y]
    {μ : Measure X} [IsProbabilityMeasure μ] (hfin : ∃ S : Finset X, μ (S : Set X)ᶜ = 0)
    {d : Y → Y → ℝ} (hd_nn : ∀ u v, 0 ≤ d u v)
    (hd_conv : ∀ c, ConvexOn ℝ Set.univ (fun u ↦ d u c))
    {Δ : Set X} (hΔ : Δ.Nonempty) (φ₀ : X → Y) (m : X → ℝ) (ρ η : ℝ) (H : Set (X → Y))
    (hbdd : ∀ g ∈ convexHull ℝ H, ∀ x, BddAbove ((fun δ ↦ d (g (x + δ)) (φ₀ x)) '' Δ))
    {φ_slater : X → Y} (hφ_mem : φ_slater ∈ convexHull ℝ H)
    (hSlater : ∀ x : X, 0 < μ.real {x} → d (φ_slater x) (φ₀ x) < ρ * m x - η) :
    ∃ lam_tilde : X → ℝ,
      (∀ x, 0 ≤ lam_tilde x) ∧
      (∀ g ∈ convexHull ℝ H, tildePrimalOptVal μ d Δ φ₀ m ρ η H ≤
        tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) ∧
      tildePrimalOptVal μ d Δ φ₀ m ρ η H =
        sInf ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) '' convexHull ℝ H) ∧
      (∀ {s_min : ℝ}, 0 < s_min →
        (∀ x : X, 0 < μ.real {x} → d (φ_slater x) (φ₀ x) + s_min ≤ ρ * m x - η) →
        ∫ x, lam_tilde x ∂μ ≤
          (expectedAdvLoss μ d Δ φ_slater φ₀ - tildePrimalOptVal μ d Δ φ₀ m ρ η H) / s_min) := by
  classical
  obtain ⟨S, hS⟩ := hfin
  let SuppFin : Finset X := S.filter (fun x ↦ 0 < μ.real {x})
  let Supp : Type _ := ↥SuppFin
  let E : Type _ := WithLp 2 (EuclideanSpace ℝ Supp × ℝ)
  let ptilde : ℝ := tildePrimalOptVal μ d Δ φ₀ m ρ η H
  have hSupp_pos : ∀ x : Supp, 0 < μ.real {x.1} := fun x ↦ (Finset.mem_filter.mp x.2).2
  have hSlater_tight : φ_slater ∈ tightFidelityClass μ d φ₀ m ρ η H :=
    ⟨hφ_mem, ae_of_finset_support_pos hS _ fun x hx ↦ (hSlater x hx).le⟩
  have hptilde_le : ∀ g ∈ tightFidelityClass μ d φ₀ m ρ η H,
      ptilde ≤ expectedAdvLoss μ d Δ g φ₀ := fun g hg ↦
    tildePrimalOptVal_le_of_mem hd_nn hg
  have hadv_conv : ConvexOn ℝ (convexHull ℝ H) (fun g ↦ expectedAdvLoss μ d Δ g φ₀) :=
    convexOn_expectedAdvLoss hd_conv hΔ φ₀ (convex_convexHull ℝ H) hbdd
      fun _ _ ↦ integrable_of_finset_support hS _
  let W : Set E :=
    {z | ∃ g ∈ convexHull ℝ H, ∃ r : EuclideanSpace ℝ Supp, ∃ t : ℝ,
      0 < t ∧ (∀ x : Supp, d (g x.1) (φ₀ x.1) - (ρ * m x.1 - η) ≤ r x) ∧
      z = WithLp.toLp 2 (r, expectedAdvLoss μ d Δ g φ₀ - ptilde + t)}
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨g₁, hg₁, r₁, t₁, ht₁, hr₁, rfl⟩ _ ⟨g₂, hg₂, r₂, t₂, ht₂, hr₂, rfl⟩
      a b ha hb hab
    let g : X → Y := a • g₁ + b • g₂
    have hg_mem : g ∈ convexHull ℝ H := convex_convexHull ℝ H hg₁ hg₂ ha hb hab
    have hloss_le : expectedAdvLoss μ d Δ g φ₀ ≤
        a * expectedAdvLoss μ d Δ g₁ φ₀ + b * expectedAdvLoss μ d Δ g₂ φ₀ :=
      hadv_conv.2 hg₁ hg₂ ha hb hab
    let t : ℝ := a * t₁ + b * t₂ +
      (a * expectedAdvLoss μ d Δ g₁ φ₀ + b * expectedAdvLoss μ d Δ g₂ φ₀ -
        expectedAdvLoss μ d Δ g φ₀)
    have ht_base : 0 < a * t₁ + b * t₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab; subst hab; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' ht₁) (mul_nonneg hb ht₂.le)
    have ht_pos : 0 < t := by linarith
    refine ⟨g, hg_mem, a • r₁ + b • r₂, t, ht_pos, fun x ↦ ?_,
      WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · have hdx := (hd_conv (φ₀ x.1)).2 (x := g₁ x.1) (y := g₂ x.1) trivial trivial ha hb hab
      change d (a • g₁ x.1 + b • g₂ x.1) (φ₀ x.1) - (ρ * m x.1 - η) ≤ a * r₁ x + b * r₂ x
      have hr₁' := mul_le_mul_of_nonneg_left (hr₁ x) ha
      have hr₂' := mul_le_mul_of_nonneg_left (hr₂ x) hb
      calc d (a • g₁ x.1 + b • g₂ x.1) (φ₀ x.1) - (ρ * m x.1 - η)
          ≤ a * d (g₁ x.1) (φ₀ x.1) + b * d (g₂ x.1) (φ₀ x.1) -
              (a + b) * (ρ * m x.1 - η) := by rw [hab, one_mul]; exact sub_le_sub_right hdx _
        _ = a * (d (g₁ x.1) (φ₀ x.1) - (ρ * m x.1 - η)) +
              b * (d (g₂ x.1) (φ₀ x.1) - (ρ * m x.1 - η)) := by ring
        _ ≤ a * r₁ x + b * r₂ x := add_le_add hr₁' hr₂'
    · ext x
      simp only [WithLp.ofLp_add 2, WithLp.ofLp_smul 2, Prod.fst_add, Prod.smul_fst,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · simp only [WithLp.ofLp_add 2, WithLp.ofLp_smul 2, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        t]
      have hp : a * ptilde + b * ptilde = ptilde := by rw [← add_mul, hab, one_mul]
      linarith
  have hW_ne : W.Nonempty :=
    ⟨WithLp.toLp 2 (0, expectedAdvLoss μ d Δ φ_slater φ₀ - ptilde + 1),
      φ_slater, hφ_mem, 0, 1, zero_lt_one,
      fun x ↦ sub_nonpos.mpr (hSlater x.1 (hSupp_pos x)).le, rfl⟩
  have h0_not_mem : (0 : E) ∉ W := by
    rintro ⟨g, hg, r, t, ht, hr, heq⟩
    have hfst : r = 0 := by
      have h := congrArg (fun z : E ↦ z.fst) heq.symm
      simpa using h
    have hsnd : expectedAdvLoss μ d Δ g φ₀ - ptilde + t = 0 := by
      have h := congrArg (fun z : E ↦ z.snd) heq.symm
      simpa using h
    have hfeas : g ∈ tightFidelityClass μ d φ₀ m ρ η H := by
      refine ⟨hg, ae_of_finset_support_pos hS _ fun x hx ↦ ?_⟩
      by_cases hxS : x ∈ S
      · have hxF : x ∈ SuppFin := Finset.mem_filter.mpr ⟨hxS, hx⟩
        have hx' := hr ⟨x, hxF⟩
        rw [hfst, PiLp.zero_apply] at hx'
        exact sub_nonpos.mp hx'
      · exfalso
        have hzero : μ.real {x} = 0 := by
          rw [Measure.real_def, measure_mono_null (Set.singleton_subset_iff.mpr hxS) hS]
          simp
        linarith
    linarith [hptilde_le g hfeas]
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let wVec : EuclideanSpace ℝ Supp := v.fst
  let α : ℝ := v.snd
  have hv_inner : ∀ g ∈ convexHull ℝ H, ∀ r : EuclideanSpace ℝ Supp, ∀ t : ℝ,
      0 < t → (∀ x : Supp, d (g x.1) (φ₀ x.1) - (ρ * m x.1 - η) ≤ r x) →
      0 ≤ (∑ x : Supp, wVec x * r x) + α * (expectedAdvLoss μ d Δ g φ₀ - ptilde + t) := by
    intro g hg r t ht hr
    have hle := hvW _ ⟨g, hg, r, t, ht, hr, rfl⟩
    rw [WithLp.prod_inner_apply, PiLp.inner_apply] at hle
    simpa [wVec, α, RCLike.inner_apply, mul_comm] using hle
  have hw_nonneg : ∀ x : Supp, 0 ≤ wVec x := by
    intro x₀
    by_contra hneg
    push Not at hneg
    let B : ℝ := |α * (expectedAdvLoss μ d Δ φ_slater φ₀ - ptilde + 1)| + 1
    let M : ℝ := B / (-wVec x₀)
    have hM : 0 < M := div_pos (by positivity) (neg_pos.mpr hneg)
    let r : EuclideanSpace ℝ Supp := M • EuclideanSpace.single x₀ 1
    have hr : ∀ x : Supp, d (φ_slater x.1) (φ₀ x.1) - (ρ * m x.1 - η) ≤ r x := by
      intro x
      have hx_le : d (φ_slater x.1) (φ₀ x.1) - (ρ * m x.1 - η) ≤ 0 :=
        sub_nonpos.mpr (hSlater x.1 (hSupp_pos x)).le
      have hr_nn : 0 ≤ r x := by
        simp only [r, EuclideanSpace.single, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          PiLp.single_apply]
        split_ifs with hx
        · simp [hM.le]
        · simp
      exact hx_le.trans hr_nn
    have hle := hv_inner φ_slater hφ_mem r 1 zero_lt_one hr
    have hsum : ∑ x : Supp, wVec x * r x = M * wVec x₀ := by
      have hterm : ∀ x : Supp, wVec x * r x =
          if x = x₀ then M * wVec x₀ else 0 := by
        intro x
        simp only [r, EuclideanSpace.single, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          PiLp.single_apply]
        split_ifs with hx
        · subst hx; ring
        · simp
      simp [hterm]
    have hMw : M * wVec x₀ = -B := by
      have hne : wVec x₀ ≠ 0 := hneg.ne
      dsimp [M]; field_simp
    rw [hsum, hMw] at hle
    linarith [le_abs_self (α * (expectedAdvLoss μ d Δ φ_slater φ₀ - ptilde + 1))]
  have hα_nonneg : 0 ≤ α := by
    by_contra hneg
    push Not at hneg
    let B : ℝ := |expectedAdvLoss μ d Δ φ_slater φ₀ - ptilde| + 1
    have hle := hv_inner φ_slater hφ_mem 0 B (by positivity)
      fun x ↦ by simpa using sub_nonpos.mpr (hSlater x.1 (hSupp_pos x)).le
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hle
    have hpos : 0 < expectedAdvLoss μ d Δ φ_slater φ₀ - ptilde + B := by
      dsimp [B]; linarith [neg_abs_le (expectedAdvLoss μ d Δ φ_slater φ₀ - ptilde)]
    nlinarith
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nonneg fun h0 ↦ ?_
    have hα0 : α = 0 := h0.symm
    have hw0 : wVec ≠ 0 := by
      intro hvec
      exact hv0 ((WithLp.equiv 2 (EuclideanSpace ℝ Supp × ℝ)).injective (Prod.ext hvec hα0))
    have hex : ∃ x₀ : Supp, wVec x₀ ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hw0 (PiLp.ext hnone)
    obtain ⟨x₀, hx₀⟩ := hex
    have hx₀_pos : 0 < wVec x₀ := lt_of_le_of_ne (hw_nonneg x₀) hx₀.symm
    let r : EuclideanSpace ℝ Supp :=
      WithLp.toLp 2 (fun x : Supp ↦ d (φ_slater x.1) (φ₀ x.1) - (ρ * m x.1 - η))
    have hle := hv_inner φ_slater hφ_mem r 1 zero_lt_one fun _ ↦ le_rfl
    rw [hα0, zero_mul, add_zero] at hle
    have hneg : ∑ x : Supp, wVec x * r x < 0 := by
      have hle_terms : ∀ x ∈ (Finset.univ : Finset Supp), wVec x * r x ≤ 0 := fun x _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hw_nonneg x)
          (sub_nonpos.mpr (hSlater x.1 (hSupp_pos x)).le)
      have hx₀_neg : wVec x₀ * r x₀ < 0 :=
        mul_neg_of_pos_of_neg hx₀_pos (sub_neg.mpr (hSlater x₀.1 (hSupp_pos x₀)))
      exact (Finset.sum_lt_sum hle_terms ⟨x₀, Finset.mem_univ x₀, hx₀_neg⟩).trans_eq (by simp)
    linarith
  let lam_tilde : X → ℝ := fun x ↦
    if hx : x ∈ SuppFin then wVec ⟨x, hx⟩ / (α * μ.real {x}) else 0
  have hlam_nn : ∀ x : X, 0 ≤ lam_tilde x := by
    intro x
    dsimp [lam_tilde]
    split_ifs with hx
    · exact div_nonneg (hw_nonneg ⟨x, hx⟩) (mul_nonneg hα_pos.le (hSupp_pos ⟨x, hx⟩).le)
    · exact le_rfl
  have hlam_int_eq : ∀ f : X → ℝ,
      ∫ x, lam_tilde x * f x ∂μ = ∑ x : Supp, (wVec x / α) * f x.1 := by
    intro f
    rw [integral_eq_sum_of_finset_support hS (fun x ↦ lam_tilde x * f x)]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x : X ↦ 0 < μ.real {x})]
    have hzero : ∑ x ∈ S.filter (fun x : X ↦ ¬ 0 < μ.real {x}),
        μ.real {x} * (lam_tilde x * f x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hle0 : μ.real {x} ≤ 0 := not_lt.mp (Finset.mem_filter.mp hx).2
      have h0 : μ.real {x} = 0 := le_antisymm hle0 measureReal_nonneg
      rw [h0, zero_mul]
    rw [hzero, add_zero]
    change ∑ x ∈ SuppFin, μ.real {x} * (lam_tilde x * f x) = ∑ x : Supp, (wVec x / α) * f x.1
    rw [← Finset.sum_coe_sort SuppFin]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hlam_val : lam_tilde x.1 = wVec x / (α * μ.real {x.1}) := by
      dsimp [lam_tilde]
      split_ifs with hx'
      · rfl
      · exact absurd x.2 hx'
    rw [hlam_val]
    have hx_ne : μ.real {x.1} ≠ 0 := (hSupp_pos x).ne'
    have hα_ne : α ≠ 0 := hα_pos.ne'
    field_simp
  have htilde_ge : ∀ g ∈ convexHull ℝ H,
      ptilde ≤ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde := by
    intro g hg
    have ht_all : ∀ t : ℝ, 0 < t →
        0 ≤ (tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde - ptilde) + t * 1 := by
      intro t ht
      rw [mul_one]
      let r : EuclideanSpace ℝ Supp :=
        WithLp.toLp 2 (fun x : Supp ↦ d (g x.1) (φ₀ x.1) - (ρ * m x.1 - η))
      have hsep := hv_inner g hg r t ht fun _ ↦ le_rfl
      have hdiv := mul_nonneg (inv_nonneg.mpr hα_pos.le) hsep
      have hsum_eq : α⁻¹ * ∑ x : Supp, wVec x * r x =
          ∫ x, lam_tilde x * (d (g x) (φ₀ x) - ρ * m x + η) ∂μ := by
        rw [hlam_int_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hr_eq : r x = d (g x.1) (φ₀ x.1) - ρ * m x.1 + η := by
          dsimp [r]; ring
        rw [hr_eq]
        ring
      have htilde_eq : tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde =
          expectedAdvLoss μ d Δ g φ₀ +
            ∫ x, lam_tilde x * (d (g x) (φ₀ x) - ρ * m x + η) ∂μ := by
        rw [tildeLagrangian_def, expectedAdvLoss_def,
          integral_add (integrable_of_finset_support hS _) (integrable_of_finset_support hS _)]
      have hmul : α⁻¹ * ((∑ x : Supp, wVec x * r x) +
          α * (expectedAdvLoss μ d Δ g φ₀ - ptilde + t)) =
          (tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde - ptilde) + t := by
        rw [mul_add, hsum_eq, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul, htilde_eq]
        ring
      rwa [hmul] at hdiv
    linarith [nonneg_of_forall_pos_add_mul_nonneg ht_all]
  have hstrong : ptilde =
      sInf ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) '' convexHull ℝ H) := by
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨tildeLagrangian μ d Δ φ₀ m ρ η φ_slater lam_tilde, φ_slater, hφ_mem, rfl⟩ ?_
      rintro _ ⟨g, hg, rfl⟩
      exact htilde_ge g hg
    · have hbdd_t : BddBelow ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) ''
          convexHull ℝ H) :=
        ⟨ptilde, fun _ ⟨g, hg, h⟩ ↦ h ▸ htilde_ge g hg⟩
      rw [show ptilde = tildePrimalOptVal μ d Δ φ₀ m ρ η H from rfl, tildePrimalOptVal_def]
      refine le_csInf ⟨expectedAdvLoss μ d Δ φ_slater φ₀, φ_slater, hSlater_tight, rfl⟩ ?_
      rintro _ ⟨g, hg, rfl⟩
      have hcomp : tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde ≤ expectedAdvLoss μ d Δ g φ₀ := by
        rw [tildeLagrangian_def, expectedAdvLoss_def]
        refine integral_mono_ae (integrable_of_finset_support hS _)
          (integrable_of_finset_support hS _) ?_
        exact hg.2.mono fun x hx ↦ by
          have hnonpos : lam_tilde x * (d (g x) (φ₀ x) - ρ * m x + η) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (hlam_nn x) (by linarith)
          linarith
      exact (csInf_le hbdd_t ⟨g, hg.1, rfl⟩).trans hcomp
  refine ⟨lam_tilde, hlam_nn, htilde_ge, hstrong, fun {s_min} hs_pos hs_slack ↦ ?_⟩
  have hge := htilde_ge φ_slater hφ_mem
  have hneg_part : ∫ x, lam_tilde x * (d (φ_slater x) (φ₀ x) - ρ * m x + η) ∂μ ≤
      -s_min * ∫ x, lam_tilde x ∂μ := by
    calc ∫ x, lam_tilde x * (d (φ_slater x) (φ₀ x) - ρ * m x + η) ∂μ
        ≤ ∫ x, lam_tilde x * (-s_min) ∂μ := by
          refine integral_mono_ae (integrable_of_finset_support hS _)
            (integrable_of_finset_support hS _) ?_
          refine ae_of_finset_support_pos hS _ fun x hx ↦ ?_
          exact mul_le_mul_of_nonneg_left (by linarith [hs_slack x hx]) (hlam_nn x)
      _ = (∫ x, lam_tilde x ∂μ) * (-s_min) := integral_mul_const _ _
      _ = -s_min * ∫ x, lam_tilde x ∂μ := mul_comm _ _
  have htilde_split : tildeLagrangian μ d Δ φ₀ m ρ η φ_slater lam_tilde =
      expectedAdvLoss μ d Δ φ_slater φ₀ +
        ∫ x, lam_tilde x * (d (φ_slater x) (φ₀ x) - ρ * m x + η) ∂μ := by
    rw [tildeLagrangian_def, expectedAdvLoss_def,
      integral_add (integrable_of_finset_support hS _) (integrable_of_finset_support hS _)]
  rw [htilde_split] at hge
  exact (le_div_iff₀ hs_pos).mpr (by linarith)

end FiniteSupportSlater

/-! ### 4. Repaired Parametrization Gap Lower Bounds -/
section ParametrizationGapBounds

/-- Repaired parametrization gap lower bound combining tightened convex strong duality with
the first-argument $L_d$-Lipschitz loss stability theorem (`abs_expectedAdvLoss_sub_le`),
retaining both $L_d$ and the slack-multiplier penalty $-\eta\,\mathbb{E}[\tilde\lambda^*(x)]$. -/
theorem parametrization_gap_repaired {k : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure μ]
    {d : Y → Y → ℝ} {L_d : ℝ} (hd : IsFirstArgLipschitz d L_d) (hLd : 0 ≤ L_d)
    (hd_nn : ∀ u v, 0 ≤ d u v)
    {Δ : Set (EuclideanSpace ℝ (Fin k))} (hΔ : Δ.Nonempty) {ε : ℝ}
    (hΔsub : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    {φ₀ : EuclideanSpace ℝ (Fin k) → Y} {m : EuclideanSpace ℝ (Fin k) → ℝ} {ρ η : ℝ}
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)} (hH : H.Nonempty)
    {Lambda : Set (EuclideanSpace ℝ (Fin k) → ℝ)} {lam_tilde : EuclideanSpace ℝ (Fin k) → ℝ}
    (hlam : lam_tilde ∈ Lambda)
    (hbddDual : BddAbove ((fun lam ↦ dualEval μ d Δ φ₀ m ρ H lam) '' Lambda))
    (hbddTilde : BddBelow ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) ''
      convexHull ℝ H))
    (htildeStrong : tildePrimalOptVal μ d Δ φ₀ m ρ η H ≤
      sInf ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) '' convexHull ℝ H))
    {gStar φ_tilde : EuclideanSpace ℝ (Fin k) → Y}
    (hgMem : gStar ∈ tightFidelityClass μ d φ₀ m ρ η H)
    (hgMin : ∀ g ∈ tightFidelityClass μ d φ₀ m ρ η H,
      expectedAdvLoss μ d Δ gStar φ₀ ≤ expectedAdvLoss μ d Δ g φ₀)
    (hφMem : φ_tilde ∈ H) {L : ℝ≥0}
    (hLip : LipschitzWith L (fun x ↦ gStar x - φ_tilde x))
    (hApprox : ∀ᵐ x ∂μ, L_d * ‖gStar x - φ_tilde x‖ ≤ η)
    (hbddG : ∀ᵐ x ∂μ, BddAbove ((fun δ ↦ d (gStar (x + δ)) (φ₀ x)) '' Δ))
    (hbddPhi : ∀ᵐ x ∂μ, BddAbove ((fun δ ↦ d (φ_tilde (x + δ)) (φ₀ x)) '' Δ))
    (hintG : Integrable (fun x ↦ pointwiseAdvLoss d Δ gStar φ₀ x) μ)
    (hintPhi : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ_tilde φ₀ x) μ)
    (hnorm : Integrable (fun x ↦ ‖gStar x - φ_tilde x‖) μ)
    (hintLam : Integrable lam_tilde μ)
    (hintL : ∀ g ∈ convexHull ℝ H, Integrable (fun x ↦ pointwiseAdvLoss d Δ g φ₀ x +
      lam_tilde x * (d (g x) (φ₀ x) - ρ * m x)) μ) :
    primalOptVal μ d Δ φ₀ m ρ H -
        L_d * (√(k : ℝ) * (L : ℝ) * ε + ∫ x, ‖gStar x - φ_tilde x‖ ∂μ) -
        η * ∫ x, lam_tilde x ∂μ ≤
      dualOptVal μ d Δ φ₀ m ρ H Lambda := by
  have hφ_feas : φ_tilde ∈ fidelityClass μ d φ₀ m ρ H := by
    refine mem_fidelityClass_iff.mpr ⟨hφMem, ?_⟩
    filter_upwards [hgMem.2, hApprox] with x hxg hxap
    have hd_diff : d (φ_tilde x) (φ₀ x) - d (gStar x) (φ₀ x) ≤ L_d * ‖gStar x - φ_tilde x‖ := by
      rw [norm_sub_rev]
      exact (le_abs_self _).trans (isFirstArgLipschitz_iff.mp hd (φ_tilde x) (gStar x) (φ₀ x))
    linarith
  have hp_le : primalOptVal μ d Δ φ₀ m ρ H ≤ expectedAdvLoss μ d Δ φ_tilde φ₀ :=
    primalOptVal_le_of_mem hd_nn hφ_feas
  have hdiff : |expectedAdvLoss μ d Δ gStar φ₀ - expectedAdvLoss μ d Δ φ_tilde φ₀| ≤
      L_d * (√(k : ℝ) * (L : ℝ) * ε + ∫ x, ‖gStar x - φ_tilde x‖ ∂μ) :=
    abs_expectedAdvLoss_sub_le hd hLd hΔ hΔsub hε hLip hbddG hbddPhi hintG hintPhi hnorm
  have htilde_eq : tildePrimalOptVal μ d Δ φ₀ m ρ η H = expectedAdvLoss μ d Δ gStar φ₀ := by
    rw [tildePrimalOptVal_def]
    refine le_antisymm (csInf_le ⟨expectedAdvLoss μ d Δ gStar φ₀, fun _ ⟨g, hg, h⟩ ↦
        h ▸ hgMin g hg⟩ ⟨gStar, hgMem, rfl⟩)
      (le_csInf ⟨expectedAdvLoss μ d Δ gStar φ₀, gStar, hgMem, rfl⟩ ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact hgMin g hg
  have hdual_ge : tildePrimalOptVal μ d Δ φ₀ m ρ η H - η * ∫ x, lam_tilde x ∂μ ≤
      dualOptVal μ d Δ φ₀ m ρ H Lambda :=
    (sub_le_sub_right htildeStrong _).trans
      (dualOptVal_ge_tildeInf_sub hH hlam hbddDual hbddTilde hintLam hintL)
  have hsub_le := (abs_sub_le_iff.mp hdiff).2
  linarith

/-- Specialization of `parametrization_gap_repaired` for unit first-argument Lipschitz constant
$L_d = 1$ and pointwise approximation `‖gStar x - φ_tilde x‖ ≤ η` a.e. -/
theorem parametrization_gap_unit_lipschitz {k : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure μ]
    {d : Y → Y → ℝ} (hd : IsFirstArgLipschitz d 1) (hd_nn : ∀ u v, 0 ≤ d u v)
    {Δ : Set (EuclideanSpace ℝ (Fin k))} (hΔ : Δ.Nonempty) {ε : ℝ}
    (hΔsub : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    {φ₀ : EuclideanSpace ℝ (Fin k) → Y} {m : EuclideanSpace ℝ (Fin k) → ℝ} {ρ η : ℝ}
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)} (hH : H.Nonempty)
    {Lambda : Set (EuclideanSpace ℝ (Fin k) → ℝ)} {lam_tilde : EuclideanSpace ℝ (Fin k) → ℝ}
    (hlam : lam_tilde ∈ Lambda)
    (hbddDual : BddAbove ((fun lam ↦ dualEval μ d Δ φ₀ m ρ H lam) '' Lambda))
    (hbddTilde : BddBelow ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) ''
      convexHull ℝ H))
    (htildeStrong : tildePrimalOptVal μ d Δ φ₀ m ρ η H ≤
      sInf ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) '' convexHull ℝ H))
    {gStar φ_tilde : EuclideanSpace ℝ (Fin k) → Y}
    (hgMem : gStar ∈ tightFidelityClass μ d φ₀ m ρ η H)
    (hgMin : ∀ g ∈ tightFidelityClass μ d φ₀ m ρ η H,
      expectedAdvLoss μ d Δ gStar φ₀ ≤ expectedAdvLoss μ d Δ g φ₀)
    (hφMem : φ_tilde ∈ H) {L : ℝ≥0}
    (hLip : LipschitzWith L (fun x ↦ gStar x - φ_tilde x))
    (hApprox : ∀ᵐ x ∂μ, ‖gStar x - φ_tilde x‖ ≤ η)
    (hbddG : ∀ᵐ x ∂μ, BddAbove ((fun δ ↦ d (gStar (x + δ)) (φ₀ x)) '' Δ))
    (hbddPhi : ∀ᵐ x ∂μ, BddAbove ((fun δ ↦ d (φ_tilde (x + δ)) (φ₀ x)) '' Δ))
    (hintG : Integrable (fun x ↦ pointwiseAdvLoss d Δ gStar φ₀ x) μ)
    (hintPhi : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ_tilde φ₀ x) μ)
    (hnorm : Integrable (fun x ↦ ‖gStar x - φ_tilde x‖) μ)
    (hintLam : Integrable lam_tilde μ)
    (hintL : ∀ g ∈ convexHull ℝ H, Integrable (fun x ↦ pointwiseAdvLoss d Δ g φ₀ x +
      lam_tilde x * (d (g x) (φ₀ x) - ρ * m x)) μ) :
    primalOptVal μ d Δ φ₀ m ρ H - (√(k : ℝ) * (L : ℝ) * ε + η) -
        η * ∫ x, lam_tilde x ∂μ ≤
      dualOptVal μ d Δ φ₀ m ρ H Lambda := by
  have hmain := parametrization_gap_repaired hd zero_le_one hd_nn hΔ hΔsub hε hH hlam hbddDual
    hbddTilde htildeStrong hgMem hgMin hφMem hLip (hApprox.mono fun x hx ↦ by simpa using hx)
    hbddG hbddPhi hintG hintPhi hnorm hintLam hintL
  have hint_norm : ∫ x, ‖gStar x - φ_tilde x‖ ∂μ ≤ η := by
    have hconst : ∫ _x, η ∂μ = η := by simp
    calc ∫ x, ‖gStar x - φ_tilde x‖ ∂μ
        ≤ ∫ _x, η ∂μ := integral_mono_ae hnorm (integrable_const η) hApprox
      _ = η := hconst
  rw [one_mul] at hmain
  linarith

/-- Unconditional finite-support parametrization gap lower bound: when `μ` is a finitely
supported probability measure, `u ↦ d u c` is convex, and `φ_slater ∈ convexHull ℝ H` satisfies
uniform Slater slack `s_min > 0` on the support of `μ`, `finite_support_slater_strong_duality`
discharges strong duality and the $L^1$ multiplier bound automatically. -/
theorem parametrization_gap_finite_support {k : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure μ]
    (hfin : ∃ S : Finset (EuclideanSpace ℝ (Fin k)), μ (S : Set _)ᶜ = 0)
    {d : Y → Y → ℝ} {L_d : ℝ} (hd : IsFirstArgLipschitz d L_d) (hLd : 0 ≤ L_d)
    (hd_nn : ∀ u v, 0 ≤ d u v)
    (hd_conv : ∀ c, ConvexOn ℝ Set.univ (fun u ↦ d u c))
    {Δ : Set (EuclideanSpace ℝ (Fin k))} (hΔ : Δ.Nonempty) {ε : ℝ}
    (hΔsub : Δ ⊆ lInfBall k ε) (hε : 0 ≤ ε)
    {φ₀ : EuclideanSpace ℝ (Fin k) → Y} {m : EuclideanSpace ℝ (Fin k) → ℝ} {ρ η : ℝ}
    (hη : 0 ≤ η)
    {H : Set (EuclideanSpace ℝ (Fin k) → Y)} (hH : H.Nonempty)
    (hne_feas : (fidelityClass μ d φ₀ m ρ H).Nonempty)
    (hbddConv : ∀ g ∈ convexHull ℝ H, ∀ x, BddAbove ((fun δ ↦ d (g (x + δ)) (φ₀ x)) '' Δ))
    {φ_slater : EuclideanSpace ℝ (Fin k) → Y} (hφ_mem : φ_slater ∈ convexHull ℝ H)
    {s_min : ℝ} (hs_pos : 0 < s_min)
    (hs_slack : ∀ x : EuclideanSpace ℝ (Fin k), 0 < μ.real {x} →
      d (φ_slater x) (φ₀ x) + s_min ≤ ρ * m x - η)
    {gStar φ_tilde : EuclideanSpace ℝ (Fin k) → Y}
    (hgMem : gStar ∈ tightFidelityClass μ d φ₀ m ρ η H)
    (hgMin : ∀ g ∈ tightFidelityClass μ d φ₀ m ρ η H,
      expectedAdvLoss μ d Δ gStar φ₀ ≤ expectedAdvLoss μ d Δ g φ₀)
    (hφMem : φ_tilde ∈ H) {L : ℝ≥0}
    (hLip : LipschitzWith L (fun x ↦ gStar x - φ_tilde x))
    (hApprox : ∀ᵐ x ∂μ, L_d * ‖gStar x - φ_tilde x‖ ≤ η) :
    primalOptVal μ d Δ φ₀ m ρ H -
        L_d * (√(k : ℝ) * (L : ℝ) * ε + ∫ x, ‖gStar x - φ_tilde x‖ ∂μ) -
        η * ((expectedAdvLoss μ d Δ φ_slater φ₀ -
          tildePrimalOptVal μ d Δ φ₀ m ρ η H) / s_min) ≤
      dualOptVal μ d Δ φ₀ m ρ H (dualCone (EuclideanSpace ℝ (Fin k))) := by
  obtain ⟨S, hS⟩ := hfin
  have hSlater : ∀ x : EuclideanSpace ℝ (Fin k), 0 < μ.real {x} →
      d (φ_slater x) (φ₀ x) < ρ * m x - η :=
    fun x hx ↦ by linarith [hs_slack x hx]
  obtain ⟨lam_tilde, hlam_nn, htilde_ge, hstrong, hL1⟩ :=
    finite_support_slater_strong_duality ⟨S, hS⟩ hd_nn hd_conv hΔ φ₀ m ρ η H
      hbddConv hφ_mem hSlater
  have hL1_bound := hL1 hs_pos hs_slack
  obtain ⟨φf, hφf⟩ := hne_feas
  have hbddDual : BddAbove ((fun lam ↦ dualEval μ d Δ φ₀ m ρ H lam) ''
      dualCone (EuclideanSpace ℝ (Fin k))) := by
    refine ⟨max 0 (expectedAdvLoss μ d Δ φf φ₀), ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    by_cases hbw : BddBelow ((fun φ ↦ lagrangian μ d Δ φ₀ m ρ φ lam) '' H)
    · have hle1 : dualEval μ d Δ φ₀ m ρ H lam ≤ lagrangian μ d Δ φ₀ m ρ φf lam := by
        rw [dualEval_def]
        exact csInf_le hbw ⟨φf, (mem_fidelityClass_iff.mp hφf).1, rfl⟩
      have hle2 : lagrangian μ d Δ φ₀ m ρ φf lam ≤ expectedAdvLoss μ d Δ φf φ₀ :=
        lagrangian_le_expectedAdvLoss_of_mem hφf (mem_dualCone_iff.mp hlam)
          (integrable_of_finset_support hS _) (integrable_of_finset_support hS _)
      exact (hle1.trans hle2).trans (le_max_right _ _)
    · dsimp only
      rw [dualEval_def, Real.sInf_of_not_bddBelow hbw]
      exact le_max_left _ _
  have hbddTilde : BddBelow ((fun g ↦ tildeLagrangian μ d Δ φ₀ m ρ η g lam_tilde) ''
      convexHull ℝ H) :=
    ⟨tildePrimalOptVal μ d Δ φ₀ m ρ η H, fun _ ⟨g, hg, h⟩ ↦ h ▸ htilde_ge g hg⟩
  have hbddG : ∀ᵐ x ∂μ, BddAbove ((fun δ ↦ d (gStar (x + δ)) (φ₀ x)) '' Δ) :=
    ae_of_all μ fun x ↦ hbddConv gStar hgMem.1 x
  have hbddPhi : ∀ᵐ x ∂μ, BddAbove ((fun δ ↦ d (φ_tilde (x + δ)) (φ₀ x)) '' Δ) :=
    ae_of_all μ fun x ↦ hbddConv φ_tilde (subset_convexHull ℝ H hφMem) x
  have hgap := parametrization_gap_repaired hd hLd hd_nn hΔ hΔsub hε hH
    (mem_dualCone_iff.mpr hlam_nn)
    hbddDual hbddTilde hstrong.le hgMem hgMin hφMem hLip hApprox hbddG hbddPhi
    (integrable_of_finset_support hS _) (integrable_of_finset_support hS _)
    (integrable_of_finset_support hS _) (integrable_of_finset_support hS _)
    (fun _ _ ↦ integrable_of_finset_support hS _)
  have hpen : η * ∫ x, lam_tilde x ∂μ ≤
      η * ((expectedAdvLoss μ d Δ φ_slater φ₀ -
        tildePrimalOptVal μ d Δ φ₀ m ρ η H) / s_min) :=
    mul_le_mul_of_nonneg_left hL1_bound hη
  linarith

end ParametrizationGapBounds

end Papers.arxiv_2505_18884
