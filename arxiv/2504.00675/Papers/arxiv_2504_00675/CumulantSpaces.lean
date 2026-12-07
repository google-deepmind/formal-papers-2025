module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fischer, Jobst Ziebell, "Tikhonov
   Well-Posedness and Differentiability on Asymmetrically Normed Spaces", arXiv:2504.00675 (v2),
   https://arxiv.org/abs/2504.00675v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00675.Preliminaries
public import PaperLib.MeasureTheory.Function.KyFanMetric
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Data.EReal.Operations

/-!
# Section 5, Example 2 (Part I): Cumulant Functionals and Asymmetric Norm Spaces

Formalizes the functional-analytic and measure-theoretic setup of Section 5, Example 2
(`document.tex:940-976`) of Jan Fischer and Jobst Ziebell, *Tikhonov Well-Posedness and
Differentiability on Asymmetrically Normed Spaces*, `arXiv:2504.00675v2`, under standard Lean
axioms, covering the cumulant subspaces, asymmetric norm $p_\mu$, cumulant-generating
functionals, and Properties `(1)` and `(2)`.

## Main declarations

- `Papers.arxiv_2504_00675.cumulantK`, `Papers.arxiv_2504_00675.cumulantM`,
  `Papers.arxiv_2504_00675.cumulantL`: the subspace $\mathcal{K}(\mu) = \{[\phi]_\mu :
  \phi \in X^*\}$ of $\mu$-almost-everywhere equivalence classes of continuous linear functionals,
  its closure $\mathcal{M}(\mu)$ in the topology of convergence in $\mu$-measure, and the
  integrable subspace $\mathcal{L}(\mu) = \mathcal{M}(\mu) \cap L^1(\mu)$.
- `Papers.arxiv_2504_00675.cumulantAsymmNorm`: the asymmetric norm
  $p_\mu(T) = \int_X \max\{-T, 0\}\,d\mu$ on $\mathcal{L}(\mu)$, together with its conjugate
  $\bar{p}_\mu(T) = \int_X \max\{T, 0\}\,d\mu$ and $L^1(\mu)$ coercivity bounds.
- `Papers.arxiv_2504_00675.expCumulant`, `Papers.arxiv_2504_00675.cumulantV`,
  `Papers.arxiv_2504_00675.cumulantWbar`, `Papers.arxiv_2504_00675.cumulantW`: the logarithmic
  moment-generating functional $T \mapsto \ln \int_X \exp[T]\,d\mu$, its restriction $V_\mu$ to
  $\mathcal{K}(\mu)$, its greatest lower semicontinuous extension $\overline{W}_\mu$ on
  $\mathcal{M}(\mu)$ with $\mathrm{epi}\,\overline{W}_\mu = \mathrm{cl}\,\mathrm{epi}\,V_\mu$,
  and its restriction $W_\mu = \overline{W}_\mu \upharpoonright \mathcal{L}(\mu)$.
- `Papers.arxiv_2504_00675.cumulant_eq_on_K` and
  `Papers.arxiv_2504_00675.cumulantWbar_eq_expCumulant_of_lt_top`: Properties `(1)` and `(2)` of
  Example 2 (`document.tex:971-972`).

## Source correspondence

Corresponds to Section 5, Example 2 (`document.tex:940-976`) of `arXiv:2504.00675v2`:

- Spaces $\mathcal{K}(\mu)$, $\mathcal{M}(\mu)$, $\mathcal{L}(\mu)$ and asymmetric norm $p_\mu$
  (`document.tex:941-966`): `Papers.arxiv_2504_00675.cumulantK`,
  `Papers.arxiv_2504_00675.cumulantM`, `Papers.arxiv_2504_00675.cumulantL`,
  `Papers.arxiv_2504_00675.cumulantAsymmNorm`.
- Cumulant-generating functionals $V_\mu$, $\overline{W}_\mu$, $W_\mu$ (`document.tex:954-963`):
  `Papers.arxiv_2504_00675.expCumulant`, `Papers.arxiv_2504_00675.cumulantV`,
  `Papers.arxiv_2504_00675.cumulantWbar`, `Papers.arxiv_2504_00675.cumulantW`,
  `Papers.arxiv_2504_00675.epi_cumulantWbar_eq_closure_epi_cumulantV`,
  `Papers.arxiv_2504_00675.lowerSemicontinuous_cumulantWbar`,
  `Papers.arxiv_2504_00675.isConvexFunc_cumulantW`,
  `Papers.arxiv_2504_00675.isProperFunc_cumulantW`.
- Property `(1)` (`document.tex:971`): `Papers.arxiv_2504_00675.cumulant_eq_on_K`.
- Property `(2)` (`document.tex:972`):
  `Papers.arxiv_2504_00675.cumulantWbar_eq_expCumulant_of_lt_top`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00675

/-! ### 1. Cumulant Subspaces $\mathcal{K}(\mu)$, $\mathcal{M}(\mu)$, and $\mathcal{L}(\mu)$ -/

section Subspaces

lemma tendstoInMeasure_add_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : ℕ → X → ℝ} {f₀ g₀ : X → ℝ}
    (hf : TendstoInMeasure μ f atTop f₀) (hg : TendstoInMeasure μ g atTop g₀) :
    TendstoInMeasure μ (fun n x ↦ f n x + g n x) atTop (fun x ↦ f₀ x + g₀ x) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsum : Tendsto
      (fun n ↦ μ {x | ε / 2 ≤ ‖f n x - f₀ x‖} + μ {x | ε / 2 ≤ ‖g n x - g₀ x‖})
      atTop (𝓝 0) := by
    simpa using (hf (ε / 2) hε2).add (hg (ε / 2) hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  have hsub : {x | ε ≤ ‖(f n x + g n x) - (f₀ x + g₀ x)‖} ⊆
      {x | ε / 2 ≤ ‖f n x - f₀ x‖} ∪ {x | ε / 2 ≤ ‖g n x - g₀ x‖} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    by_contra! hnot
    have htri : ‖(f n x + g n x) - (f₀ x + g₀ x)‖ ≤ ‖f n x - f₀ x‖ + ‖g n x - g₀ x‖ := by
      have heq : (f n x + g n x) - (f₀ x + g₀ x) = (f n x - f₀ x) + (g n x - g₀ x) := by ring
      rw [heq]
      exact norm_add_le _ _
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

lemma tendstoInMeasure_const_smul_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (c : ℝ) {f : ℕ → X → ℝ} {f₀ : X → ℝ} (hf : TendstoInMeasure μ f atTop f₀) :
    TendstoInMeasure μ (fun n x ↦ c * f n x) atTop (fun x ↦ c * f₀ x) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    simp [hε.not_ge]
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    have hset : ∀ n, {x | ε ≤ ‖c * f n x - c * f₀ x‖} = {x | ε / |c| ≤ ‖f n x - f₀ x‖} := by
      intro n
      ext x
      simp only [mem_ofPred_eq, ← mul_sub, Real.norm_eq_abs, abs_mul, div_le_iff₀' hcpos]
    simp_rw [hset]
    exact hf (ε / |c|) (div_pos hε hcpos)

private lemma tendsto_ofAEEqFun_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f g : ℕ → X →ₘ[μ] ℝ} {f₀ g₀ : X →ₘ[μ] ℝ}
    (hf : Tendsto (fun n ↦ KyFanInMeasure.ofAEEqFun (f n)) atTop
      (𝓝 (KyFanInMeasure.ofAEEqFun f₀)))
    (hg : Tendsto (fun n ↦ KyFanInMeasure.ofAEEqFun (g n)) atTop
      (𝓝 (KyFanInMeasure.ofAEEqFun g₀))) :
    Tendsto (fun n ↦ KyFanInMeasure.ofAEEqFun (f n + g n)) atTop
      (𝓝 (KyFanInMeasure.ofAEEqFun (f₀ + g₀))) := by
  rw [KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure] at hf hg ⊢
  refine (tendstoInMeasure_add_real hf hg).congr' (Eventually.of_forall fun n ↦ ?_) ?_
  · filter_upwards [AEEqFun.coeFn_add (f n) (g n)] with x hx; exact hx.symm
  · filter_upwards [AEEqFun.coeFn_add f₀ g₀] with x hx; exact hx.symm

private lemma tendsto_ofAEEqFun_smul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (c : ℝ) {f : ℕ → X →ₘ[μ] ℝ} {f₀ : X →ₘ[μ] ℝ}
    (hf : Tendsto (fun n ↦ KyFanInMeasure.ofAEEqFun (f n)) atTop
      (𝓝 (KyFanInMeasure.ofAEEqFun f₀))) :
    Tendsto (fun n ↦ KyFanInMeasure.ofAEEqFun (c • f n)) atTop
      (𝓝 (KyFanInMeasure.ofAEEqFun (c • f₀))) := by
  rw [KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure] at hf ⊢
  refine (tendstoInMeasure_const_smul_real c hf).congr' (Eventually.of_forall fun n ↦ ?_) ?_
  · filter_upwards [AEEqFun.coeFn_smul c (f n)] with x hx; exact hx.symm
  · filter_upwards [AEEqFun.coeFn_smul c f₀] with x hx; exact hx.symm

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The real vector space $\mathcal{K}(\mu) = \{[\phi]_\mu : \phi \in X^*\}$ of
$\mu$-almost-everywhere equivalence classes of continuous linear functionals on $X$
(`document.tex:945-950`). -/
@[expose] def cumulantK (μ : Measure X) : Submodule ℝ (X →ₘ[μ] ℝ) where
  carrier := {f : X →ₘ[μ] ℝ |
    ∃ φ : StrongDual ℝ X, f = AEEqFun.mk φ φ.continuous.measurable.aestronglyMeasurable}
  zero_mem' := by
    refine ⟨0, AEEqFun.ext ?_⟩
    filter_upwards [AEEqFun.coeFn_zero (α := X) (β := ℝ) (μ := μ),
      AEEqFun.coeFn_mk (0 : StrongDual ℝ X)
        (0 : StrongDual ℝ X).continuous.measurable.aestronglyMeasurable] with x hx0 hxm
    rw [hx0, hxm, zero_apply, Pi.zero_apply]
  add_mem' := by
    rintro f g ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    refine ⟨φ + ψ, AEEqFun.ext ?_⟩
    filter_upwards [AEEqFun.coeFn_add (AEEqFun.mk φ φ.continuous.measurable.aestronglyMeasurable)
        (AEEqFun.mk ψ ψ.continuous.measurable.aestronglyMeasurable),
      AEEqFun.coeFn_mk φ φ.continuous.measurable.aestronglyMeasurable,
      AEEqFun.coeFn_mk ψ ψ.continuous.measurable.aestronglyMeasurable,
      AEEqFun.coeFn_mk (φ + ψ) (φ + ψ).continuous.measurable.aestronglyMeasurable]
      with x hadd h1 h2 h3
    rw [hadd, Pi.add_apply, h1, h2, h3, add_apply]
  smul_mem' := by
    rintro c f ⟨φ, rfl⟩
    refine ⟨c • φ, AEEqFun.ext ?_⟩
    filter_upwards [AEEqFun.coeFn_smul c
        (AEEqFun.mk φ φ.continuous.measurable.aestronglyMeasurable),
      AEEqFun.coeFn_mk φ φ.continuous.measurable.aestronglyMeasurable,
      AEEqFun.coeFn_mk (c • φ) (c • φ).continuous.measurable.aestronglyMeasurable]
      with x hsmul h1 h2
    rw [hsmul, Pi.smul_apply, h1, h2, smul_apply, smul_eq_mul]

lemma cumulantK_def (μ : Measure X) :
    (cumulantK μ : Set (X →ₘ[μ] ℝ)) = {f : X →ₘ[μ] ℝ |
      ∃ φ : StrongDual ℝ X, f = AEEqFun.mk φ φ.continuous.measurable.aestronglyMeasurable} := rfl

lemma mem_cumulantK_iff {μ : Measure X} {f : X →ₘ[μ] ℝ} :
    f ∈ cumulantK μ ↔
      ∃ φ : StrongDual ℝ X, f = AEEqFun.mk φ φ.continuous.measurable.aestronglyMeasurable :=
  Iff.rfl

/-- Every continuous linear functional $\phi \in X^*$ defines an element of $\mathcal{K}(\mu)$. -/
theorem mk_mem_cumulantK (μ : Measure X) (φ : StrongDual ℝ X) :
    AEEqFun.mk φ φ.continuous.measurable.aestronglyMeasurable ∈ cumulantK μ :=
  ⟨φ, rfl⟩

/-- The topology of convergence in $\mu$-measure on `X →ₘ[μ] ℝ` pulled back along
`MeasureTheory.KyFanInMeasure.ofAEEqFun`. -/
abbrev aeeqFunMeasureTopology (μ : Measure X) [IsFiniteMeasure μ] :
    TopologicalSpace (X →ₘ[μ] ℝ) :=
  TopologicalSpace.induced (KyFanInMeasure.ofAEEqFun (α := X) (E := ℝ) (μ := μ)) inferInstance

/-- The closure of $\mathcal{K}(\mu)$ inside the Ky Fan metric space `KyFanInMeasure X ℝ μ`. -/
@[expose] def cumulantMSet (μ : Measure X) [IsFiniteMeasure μ] : Set (KyFanInMeasure X ℝ μ) :=
  closure (KyFanInMeasure.ofAEEqFun '' (cumulantK μ : Set (X →ₘ[μ] ℝ)))

lemma cumulantMSet_def (μ : Measure X) [IsFiniteMeasure μ] :
    cumulantMSet μ =
      closure (KyFanInMeasure.ofAEEqFun '' (cumulantK μ : Set (X →ₘ[μ] ℝ))) := rfl

/-- The subspace $\mathcal{M}(\mu)$ of `X →ₘ[μ] ℝ` obtained as the closure of $\mathcal{K}(\mu)$
in the topology of convergence in $\mu$-measure (`document.tex:952`). -/
@[expose] def cumulantM (μ : Measure X) [IsFiniteMeasure μ] : Submodule ℝ (X →ₘ[μ] ℝ) where
  carrier := {f : X →ₘ[μ] ℝ | KyFanInMeasure.ofAEEqFun f ∈ cumulantMSet μ}
  zero_mem' := subset_closure ⟨0, (cumulantK μ).zero_mem, rfl⟩
  add_mem' {f g} hf hg := by
    rw [mem_ofPred_eq, cumulantMSet, mem_closure_iff_seq_limit] at hf hg ⊢
    obtain ⟨u, hu_mem, hu_tend⟩ := hf
    obtain ⟨v, hv_mem, hv_tend⟩ := hg
    choose fₙ hfₙ_K hfₙ_eq using hu_mem
    choose gₙ hgₙ_K hgₙ_eq using hv_mem
    refine ⟨fun n ↦ KyFanInMeasure.ofAEEqFun (fₙ n + gₙ n),
      fun n ↦ ⟨fₙ n + gₙ n, (cumulantK μ).add_mem (hfₙ_K n) (hgₙ_K n), rfl⟩, ?_⟩
    have hu' : Tendsto (fun n ↦ KyFanInMeasure.ofAEEqFun (fₙ n)) atTop
        (𝓝 (KyFanInMeasure.ofAEEqFun f)) := by simpa only [hfₙ_eq] using hu_tend
    have hv' : Tendsto (fun n ↦ KyFanInMeasure.ofAEEqFun (gₙ n)) atTop
        (𝓝 (KyFanInMeasure.ofAEEqFun g)) := by simpa only [hgₙ_eq] using hv_tend
    exact tendsto_ofAEEqFun_add hu' hv'
  smul_mem' {c f} hf := by
    rw [mem_ofPred_eq, cumulantMSet, mem_closure_iff_seq_limit] at hf ⊢
    obtain ⟨u, hu_mem, hu_tend⟩ := hf
    choose fₙ hfₙ_K hfₙ_eq using hu_mem
    refine ⟨fun n ↦ KyFanInMeasure.ofAEEqFun (c • fₙ n),
      fun n ↦ ⟨c • fₙ n, (cumulantK μ).smul_mem c (hfₙ_K n), rfl⟩, ?_⟩
    have hu' : Tendsto (fun n ↦ KyFanInMeasure.ofAEEqFun (fₙ n)) atTop
        (𝓝 (KyFanInMeasure.ofAEEqFun f)) := by simpa only [hfₙ_eq] using hu_tend
    exact tendsto_ofAEEqFun_smul c hu'

lemma cumulantM_def (μ : Measure X) [IsFiniteMeasure μ] :
    (cumulantM μ : Set (X →ₘ[μ] ℝ)) =
      {f : X →ₘ[μ] ℝ | KyFanInMeasure.ofAEEqFun f ∈ cumulantMSet μ} := rfl

lemma mem_cumulantM_iff {μ : Measure X} [IsFiniteMeasure μ] {f : X →ₘ[μ] ℝ} :
    f ∈ cumulantM μ ↔ KyFanInMeasure.ofAEEqFun f ∈ cumulantMSet μ := Iff.rfl

/-- The subspace topology of convergence in $\mu$-measure on `cumulantM μ` induced via
`MeasureTheory.KyFanInMeasure.ofAEEqFun`. -/
abbrev cumulantMTopology (μ : Measure X) [IsFiniteMeasure μ] :
    TopologicalSpace (cumulantM μ) :=
  TopologicalSpace.induced (fun T : cumulantM μ ↦ KyFanInMeasure.ofAEEqFun T.1) inferInstance

lemma cumulantMTopology_def (μ : Measure X) [IsFiniteMeasure μ] :
    cumulantMTopology μ =
      TopologicalSpace.induced (fun T : cumulantM μ ↦ KyFanInMeasure.ofAEEqFun T.1)
        inferInstance := rfl

/-- The integrable subspace $\mathcal{L}(\mu) = \mathcal{M}(\mu) \cap L^1(\mu)$ of
$\mu$-almost-everywhere equivalence classes in $\mathcal{M}(\mu)$ having integrable
representatives (`document.tex:962`). -/
@[expose] def cumulantL (μ : Measure X) [IsFiniteMeasure μ] : Submodule ℝ (X →ₘ[μ] ℝ) where
  carrier := {f ∈ cumulantM μ | Integrable (f : X → ℝ) μ}
  zero_mem' :=
    ⟨(cumulantM μ).zero_mem,
      (integrable_zero X ℝ μ).congr (AEEqFun.coeFn_zero (α := X) (β := ℝ) (μ := μ)).symm⟩
  add_mem' hf hg :=
    ⟨(cumulantM μ).add_mem hf.1 hg.1,
      (Integrable.add hf.2 hg.2).congr (AEEqFun.coeFn_add _ _).symm⟩
  smul_mem' {c f} hf := by
    have hf2 : Integrable (f : X → ℝ) μ := hf.2
    exact ⟨(cumulantM μ).smul_mem c hf.1, (hf2.smul c).congr (AEEqFun.coeFn_smul c _).symm⟩

lemma cumulantL_def (μ : Measure X) [IsFiniteMeasure μ] :
    (cumulantL μ : Set (X →ₘ[μ] ℝ)) = {f ∈ cumulantM μ | Integrable (f : X → ℝ) μ} := rfl

lemma mem_cumulantL_iff {μ : Measure X} [IsFiniteMeasure μ] {f : X →ₘ[μ] ℝ} :
    f ∈ cumulantL μ ↔ f ∈ cumulantM μ ∧ Integrable (f : X → ℝ) μ := Iff.rfl

/-- Inclusion $\mathcal{K}(\mu) \le \mathcal{M}(\mu)$. -/
theorem cumulantK_le_cumulantM (μ : Measure X) [IsFiniteMeasure μ] :
    cumulantK μ ≤ cumulantM μ :=
  fun f hf ↦ subset_closure ⟨f, hf, rfl⟩

/-- Inclusion $\mathcal{L}(\mu) \le \mathcal{M}(\mu)$. -/
theorem cumulantL_le_cumulantM (μ : Measure X) [IsFiniteMeasure μ] :
    cumulantL μ ≤ cumulantM μ :=
  fun _ hf ↦ hf.1

/-- When $\mu$ is scalarly of first order ($X^* \subseteq L^1(\mu)$), every element of
$\mathcal{K}(\mu)$ is $\mu$-integrable, yielding $\mathcal{K}(\mu) \le \mathcal{L}(\mu)$. -/
theorem cumulantK_le_cumulantL (μ : Measure X) [IsFiniteMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ) :
    cumulantK μ ≤ cumulantL μ := by
  rintro f ⟨φ, rfl⟩
  refine ⟨cumulantK_le_cumulantM μ ⟨φ, rfl⟩, (hμ_int φ).congr ?_⟩
  exact (AEEqFun.coeFn_mk φ φ.continuous.measurable.aestronglyMeasurable).symm

/-- Canonical inclusion of $\mathcal{K}(\mu)$ into $\mathcal{M}(\mu)$. -/
@[expose] def toCumulantM (μ : Measure X) [IsFiniteMeasure μ] (T : cumulantK μ) : cumulantM μ :=
  ⟨T.1, cumulantK_le_cumulantM μ T.2⟩

@[simp]
lemma coe_toCumulantM (μ : Measure X) [IsFiniteMeasure μ] (T : cumulantK μ) :
    (toCumulantM μ T : X →ₘ[μ] ℝ) = T.1 := rfl

/-- Canonical inclusion of $\mathcal{K}(\mu)$ into $\mathcal{L}(\mu)$ for a scalarly first-order
measure $\mu$. -/
@[expose] def toCumulantL (μ : Measure X) [IsFiniteMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ) (T : cumulantK μ) : cumulantL μ :=
  ⟨T.1, cumulantK_le_cumulantL μ hμ_int T.2⟩

@[simp]
lemma coe_toCumulantL (μ : Measure X) [IsFiniteMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ) (T : cumulantK μ) :
    (toCumulantL μ hμ_int T : X →ₘ[μ] ℝ) = T.1 := rfl

/-- Canonical $\mathbb{R}$-linear inclusion $\mathcal{L}(\mu) \to_{\mathbb{R}} \mathcal{M}(\mu)$. -/
@[expose] def cumulantLToM (μ : Measure X) [IsFiniteMeasure μ] :
    cumulantL μ →ₗ[ℝ] cumulantM μ where
  toFun T := ⟨T.1, T.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma cumulantLToM_apply (μ : Measure X) [IsFiniteMeasure μ] (T : cumulantL μ) :
    (cumulantLToM μ T : X →ₘ[μ] ℝ) = T.1 := rfl

@[simp]
lemma cumulantLToM_toCumulantL (μ : Measure X) [IsFiniteMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ) (T : cumulantK μ) :
    cumulantLToM μ (toCumulantL μ hμ_int T) = toCumulantM μ T := rfl

end Subspaces

/-! ### 2. Asymmetric Norm $p_\mu$ on $\mathcal{L}(\mu)$ -/

section AsymmetricNormSpace

private lemma integrable_neg_part {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) :
    Integrable (fun x ↦ max (-f x) 0) μ :=
  Integrable.pos_part (Integrable.neg hf)

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The asymmetric norm $p_\mu(T) = \int_X \max\{-T, 0\}\,d\mu$ on $\mathcal{L}(\mu)$
(`document.tex:962-966`). -/
@[expose] def cumulantAsymmNorm (μ : Measure X) [IsFiniteMeasure μ] :
    AsymmetricNorm (cumulantL μ) where
  toFun T := ∫ x, max (-(T : X → ℝ) x) 0 ∂μ
  nonneg' _ := integral_nonneg fun _ ↦ le_max_right _ _
  eq_zero_of_eq_zero' T hT hnegT := by
    have hT_int : Integrable (fun x ↦ max (-(T : X → ℝ) x) 0) μ := integrable_neg_part T.2.2
    have hpos_ae_eq : (fun x ↦ max (-((-T : cumulantL μ) : X → ℝ) x) 0) =ᵐ[μ]
        fun x ↦ max ((T : X → ℝ) x) 0 := by
      filter_upwards [AEEqFun.coeFn_neg T.1] with x hx
      simp only [Submodule.coe_neg, hx, Pi.neg_apply, neg_neg]
    have hpos_int_zero : ∫ x, max ((T : X → ℝ) x) 0 ∂μ = 0 :=
      (integral_congr_ae hpos_ae_eq).symm.trans hnegT
    have hae_neg : ∀ᵐ x ∂μ, max (-(T : X → ℝ) x) 0 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ le_max_right _ _)
        hT_int).mp hT
    have hae_pos : ∀ᵐ x ∂μ, max ((T : X → ℝ) x) 0 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ le_max_right _ _)
        (Integrable.pos_part T.2.2)).mp hpos_int_zero
    ext1
    apply AEEqFun.ext
    filter_upwards [hae_neg, hae_pos, AEEqFun.coeFn_zero (α := X) (β := ℝ) (μ := μ)]
      with x h1 h2 hz
    have hx1 : -(T : X → ℝ) x ≤ 0 := (le_max_left _ _).trans_eq h1
    have hx2 : (T : X → ℝ) x ≤ 0 := (le_max_left _ _).trans_eq h2
    have h0 : ((0 : cumulantL μ) : X → ℝ) x = 0 := hz
    rw [h0]
    linarith
  smul_nonneg' r hr T := by
    calc ∫ x, max (-((r • T : cumulantL μ) : X → ℝ) x) 0 ∂μ
        = ∫ x, max (-(r * (T : X → ℝ) x)) 0 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [AEEqFun.coeFn_smul r T.1] with x hx
          simp only [Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul]
      _ = ∫ x, r * max (-(T : X → ℝ) x) 0 ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          have hmul : -(r * (T : X → ℝ) x) = r * -(T : X → ℝ) x := by ring
          rw [hmul, ← mul_zero r, ← mul_max_of_nonneg _ _ hr, mul_zero]
      _ = r * ∫ x, max (-(T : X → ℝ) x) 0 ∂μ := integral_const_mul r _
  add_le' S T := by
    calc ∫ x, max (-((S + T : cumulantL μ) : X → ℝ) x) 0 ∂μ
        = ∫ x, max (-((S : X → ℝ) x + (T : X → ℝ) x)) 0 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [AEEqFun.coeFn_add S.1 T.1] with x hx
          simp only [Submodule.coe_add, hx, Pi.add_apply]
      _ ≤ ∫ x, (max (-(S : X → ℝ) x) 0 + max (-(T : X → ℝ) x) 0) ∂μ := by
          refine integral_mono (integrable_neg_part (Integrable.add S.2.2 T.2.2))
            ((integrable_neg_part S.2.2).add (integrable_neg_part T.2.2)) fun x ↦ ?_
          refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
          linarith [le_max_left (-(S : X → ℝ) x) 0, le_max_left (-(T : X → ℝ) x) 0]
      _ = (∫ x, max (-(S : X → ℝ) x) 0 ∂μ) + (∫ x, max (-(T : X → ℝ) x) 0 ∂μ) :=
          integral_add (integrable_neg_part S.2.2) (integrable_neg_part T.2.2)

@[simp]
lemma cumulantAsymmNorm_apply (μ : Measure X) [IsFiniteMeasure μ] (T : cumulantL μ) :
    cumulantAsymmNorm μ T = ∫ x, max (-(T : X → ℝ) x) 0 ∂μ := rfl

/-- Explicit formula for the conjugate asymmetric norm
$\bar{p}_\mu(T) = p_\mu(-T) = \int_X \max\{T, 0\}\,d\mu$ on $\mathcal{L}(\mu)$. -/
theorem cumulantAsymmNorm_conj_apply (μ : Measure X) [IsFiniteMeasure μ] (T : cumulantL μ) :
    (cumulantAsymmNorm μ).conj T = ∫ x, max ((T : X → ℝ) x) 0 ∂μ := by
  rw [AsymmetricNorm.conj_apply, cumulantAsymmNorm_apply]
  refine integral_congr_ae ?_
  filter_upwards [AEEqFun.coeFn_neg T.1] with x hx
  simp only [Submodule.coe_neg, hx, Pi.neg_apply, neg_neg]

/-- Decomposition $\int_X T\,d\mu = \bar{p}_\mu(T) - p_\mu(T)$ on $\mathcal{L}(\mu)$. -/
theorem integral_eq_conj_sub_cumulantAsymmNorm (μ : Measure X) [IsFiniteMeasure μ]
    (T : cumulantL μ) :
    ∫ x, (T : X → ℝ) x ∂μ = (cumulantAsymmNorm μ).conj T - cumulantAsymmNorm μ T := by
  rw [cumulantAsymmNorm_conj_apply, cumulantAsymmNorm_apply,
    ← integral_sub (Integrable.pos_part T.2.2) (integrable_neg_part T.2.2)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rcases le_total 0 ((T : X → ℝ) x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- Decomposition $\|T\|_{L^1(\mu)} = \bar{p}_\mu(T) + p_\mu(T)$ on $\mathcal{L}(\mu)$. -/
theorem integral_abs_eq_conj_add_cumulantAsymmNorm (μ : Measure X) [IsFiniteMeasure μ]
    (T : cumulantL μ) :
    ∫ x, |(T : X → ℝ) x| ∂μ = (cumulantAsymmNorm μ).conj T + cumulantAsymmNorm μ T := by
  rw [cumulantAsymmNorm_conj_apply, cumulantAsymmNorm_apply,
    ← integral_add (Integrable.pos_part T.2.2) (integrable_neg_part T.2.2)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rcases le_total 0 ((T : X → ℝ) x) with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add]

/-- Upper bound $\|T\|_{p_\mu}^s \le \|T\|_{L^1(\mu)}$ between the symmetrized norm and the
$L^1(\mu)$ norm. -/
theorem symmNorm_cumulantAsymmNorm_le_integral_abs (μ : Measure X) [IsFiniteMeasure μ]
    (T : cumulantL μ) :
    (cumulantAsymmNorm μ).symmNorm T ≤ ∫ x, |(T : X → ℝ) x| ∂μ := by
  rw [AsymmetricNorm.symmNorm_apply, ← AsymmetricNorm.conj_apply,
    integral_abs_eq_conj_add_cumulantAsymmNorm]
  exact max_le
    (le_add_of_nonneg_left ((cumulantAsymmNorm μ).conj.nonneg T))
    (le_add_of_nonneg_right ((cumulantAsymmNorm μ).nonneg T))

/-- $L^1(\mu)$-coercivity bound $\|T\|_{L^1(\mu)} \le 2 \|T\|_{p_\mu}^s$ on $\mathcal{L}(\mu)$. -/
theorem integral_abs_le_two_mul_symmNorm_cumulantAsymmNorm (μ : Measure X) [IsFiniteMeasure μ]
    (T : cumulantL μ) :
    ∫ x, |(T : X → ℝ) x| ∂μ ≤ 2 * (cumulantAsymmNorm μ).symmNorm T := by
  rw [integral_abs_eq_conj_add_cumulantAsymmNorm, AsymmetricNorm.symmNorm_apply,
    ← AsymmetricNorm.conj_apply]
  linarith [le_max_left (cumulantAsymmNorm μ T) ((cumulantAsymmNorm μ).conj T),
    le_max_right (cumulantAsymmNorm μ T) ((cumulantAsymmNorm μ).conj T)]

/-- When $\int_X T\,d\mu \ge 0$, we have $p_\mu(T) \le \bar{p}_\mu(T)$. -/
theorem cumulantAsymmNorm_le_conj_of_integral_nonneg {μ : Measure X} [IsFiniteMeasure μ]
    {T : cumulantL μ} (hT : 0 ≤ ∫ x, (T : X → ℝ) x ∂μ) :
    cumulantAsymmNorm μ T ≤ (cumulantAsymmNorm μ).conj T := by
  linarith [integral_eq_conj_sub_cumulantAsymmNorm μ T]

/-- When $\int_X T\,d\mu \ge 0$, the symmetrized norm coincides with $\bar{p}_\mu(T)$. -/
theorem symmNorm_eq_conj_of_integral_nonneg {μ : Measure X} [IsFiniteMeasure μ]
    {T : cumulantL μ} (hT : 0 ≤ ∫ x, (T : X → ℝ) x ∂μ) :
    (cumulantAsymmNorm μ).symmNorm T = (cumulantAsymmNorm μ).conj T := by
  rw [AsymmetricNorm.symmNorm_apply, ← AsymmetricNorm.conj_apply]
  exact max_eq_right (cumulantAsymmNorm_le_conj_of_integral_nonneg hT)

/-- When $\int_X T\,d\mu \ge 0$, $\|T\|_{L^1(\mu)} \le 2 \bar{p}_\mu(T)$. -/
theorem integral_abs_le_two_mul_conj_of_integral_nonneg {μ : Measure X} [IsFiniteMeasure μ]
    {T : cumulantL μ} (hT : 0 ≤ ∫ x, (T : X → ℝ) x ∂μ) :
    ∫ x, |(T : X → ℝ) x| ∂μ ≤ 2 * (cumulantAsymmNorm μ).conj T := by
  linarith [integral_abs_eq_conj_add_cumulantAsymmNorm μ T,
    cumulantAsymmNorm_le_conj_of_integral_nonneg hT]

end AsymmetricNormSpace

/-! ### 3. Cumulant Functionals $V_\mu$, $\overline{W}_\mu$, and $W_\mu$ -/

section CumulantFunctionals

variable {X : Type*} [MeasurableSpace X]

/-- The logarithmic moment-generating (cumulant) functional $f \mapsto \ln \int_X \exp(f)\,d\mu$
as an extended real number, equal to $+\infty$ when $\exp \circ f \notin L^1(\mu)$. -/
@[expose] def expCumulant (μ : Measure X) (f : X → ℝ) : EReal := by
  classical
  exact if Integrable (fun x ↦ Real.exp (f x)) μ then
    ((Real.log (∫ x, Real.exp (f x) ∂μ) : ℝ) : EReal)
  else ⊤

lemma expCumulant_eq_of_integrable {μ : Measure X} {f : X → ℝ}
    (hf : Integrable (fun x ↦ Real.exp (f x)) μ) :
    expCumulant μ f = ((Real.log (∫ x, Real.exp (f x) ∂μ) : ℝ) : EReal) := by
  unfold expCumulant
  split_ifs
  rfl

lemma expCumulant_eq_top_of_not_integrable {μ : Measure X} {f : X → ℝ}
    (hf : ¬ Integrable (fun x ↦ Real.exp (f x)) μ) :
    expCumulant μ f = ⊤ := by
  unfold expCumulant
  split_ifs
  rfl

lemma expCumulant_lt_top_iff {μ : Measure X} {f : X → ℝ} :
    expCumulant μ f < ⊤ ↔ Integrable (fun x ↦ Real.exp (f x)) μ := by
  by_cases hf : Integrable (fun x ↦ Real.exp (f x)) μ
  · simp [expCumulant_eq_of_integrable hf, hf]
  · simp [expCumulant_eq_top_of_not_integrable hf, hf]

lemma expCumulant_ne_bot (μ : Measure X) (f : X → ℝ) : expCumulant μ f ≠ ⊥ := by
  by_cases hf : Integrable (fun x ↦ Real.exp (f x)) μ
  · simp [expCumulant_eq_of_integrable hf]
  · simp [expCumulant_eq_top_of_not_integrable hf]

/-- Almost-everywhere congruence invariance of `expCumulant`. -/
theorem expCumulant_congr_ae {μ : Measure X} {f g : X → ℝ} (hfg : f =ᵐ[μ] g) :
    expCumulant μ f = expCumulant μ g := by
  have hexp : (fun x ↦ Real.exp (f x)) =ᵐ[μ] fun x ↦ Real.exp (g x) :=
    hfg.mono fun x hx ↦ congrArg Real.exp hx
  by_cases hf : Integrable (fun x ↦ Real.exp (f x)) μ
  · have hg : Integrable (fun x ↦ Real.exp (g x)) μ := hf.congr hexp
    rw [expCumulant_eq_of_integrable hf, expCumulant_eq_of_integrable hg, integral_congr_ae hexp]
  · have hg : ¬ Integrable (fun x ↦ Real.exp (g x)) μ := fun h ↦ hf (h.congr hexp.symm)
    rw [expCumulant_eq_top_of_not_integrable hf, expCumulant_eq_top_of_not_integrable hg]

lemma integral_exp_pos (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Integrable (fun x ↦ Real.exp (f x)) μ) :
    0 < ∫ x, Real.exp (f x) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos (f x)).le) hf]
  have hsupp : Function.support (fun x ↦ Real.exp (f x)) = Set.univ := by
    ext x; simp [(Real.exp_pos (f x)).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma aestronglyMeasurable_of_exp {μ : Measure X} {f : X → ℝ}
    (hf : Integrable (fun x ↦ Real.exp (f x)) μ) :
    AEStronglyMeasurable f μ := by
  have hlog : AEStronglyMeasurable (fun x ↦ Real.log (Real.exp (f x))) μ :=
    (Real.measurable_log.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  simpa [Real.log_exp] using hlog

private lemma memLp_exp_rpow_of_integrable_exp {μ : Measure X} {f : X → ℝ}
    (hf : Integrable (fun x ↦ Real.exp (f x)) μ) {a p : ℝ} (hp : 0 < p)
    (hap : a * p = 1) :
    MemLp (fun x ↦ Real.exp (f x) ^ a) (ENNReal.ofReal p) μ := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    (hf.aemeasurable.pow_const a).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have heq : (fun x ↦ ‖Real.exp (f x) ^ a‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (Real.exp (f x)) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (Real.exp_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.exp_nonneg _) _) hp.le,
      ← Real.rpow_mul (Real.exp_nonneg _), hap, Real.rpow_one]
  simp_rw [heq]
  have hfin := hf.hasFiniteIntegral
  simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_nonneg _)] at hfin
  exact hfin

@[simp]
theorem expCumulant_zero (μ : Measure X) [IsProbabilityMeasure μ] :
    expCumulant μ 0 = 0 := by
  have hint : Integrable (fun x : X ↦ Real.exp ((0 : X → ℝ) x)) μ := by
    simp
  rw [expCumulant_eq_of_integrable hint]
  simp

/-- Nonnegativity $\ln \int_X \exp(f)\,d\mu \ge 0$ on a probability space whenever
$\int_X f\,d\mu \ge 0$. -/
theorem expCumulant_nonneg_of_integral_nonneg {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (hnonneg : 0 ≤ ∫ x, f x ∂μ) :
    (0 : EReal) ≤ expCumulant μ f := by
  by_cases hexp : Integrable (fun x ↦ Real.exp (f x)) μ
  · rw [expCumulant_eq_of_integrable hexp, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    refine Real.log_nonneg ?_
    have h1 : ∫ x, (f x + 1) ∂μ ≤ ∫ x, Real.exp (f x) ∂μ :=
      integral_mono (hf.add (integrable_const 1)) hexp fun x ↦ Real.add_one_le_exp (f x)
    have h2 : ∫ x, (f x + 1) ∂μ = (∫ x, f x ∂μ) + 1 := by
      rw [integral_add hf (integrable_const 1)]; simp
    linarith
  · rw [expCumulant_eq_top_of_not_integrable hexp]
    exact le_top

/-- Epigraph convexity of `expCumulant μ` on `X → ℝ`, proved via Hölder's inequality. -/
theorem isEpigraphConvex_expCumulant (μ : Measure X) [IsProbabilityMeasure μ] :
    IsEpigraphConvex (expCumulant μ) := by
  rw [isEpigraphConvex_iff_convex_real]
  rintro ⟨f, r⟩ hr ⟨g, s⟩ hs a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hr hs ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hs
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hr
    · have hexpf : Integrable (fun x ↦ Real.exp (f x)) μ :=
        expCumulant_lt_top_iff.mp (lt_of_le_of_lt hr (EReal.coe_lt_top r))
      have hexpg : Integrable (fun x ↦ Real.exp (g x)) μ :=
        expCumulant_lt_top_iff.mp (lt_of_le_of_lt hs (EReal.coe_lt_top s))
      rw [expCumulant_eq_of_integrable hexpf, EReal.coe_le_coe_iff] at hr
      rw [expCumulant_eq_of_integrable hexpg, EReal.coe_le_coe_iff] at hs
      let p : ℝ := 1 / a
      let q : ℝ := 1 / b
      have hpq : p.HolderConjugate q := Real.holderConjugate_one_div ha_pos hb_pos hab
      have hap : a * p = 1 := mul_one_div_cancel ha_pos.ne'
      have hbq : b * q = 1 := mul_one_div_cancel hb_pos.ne'
      have hpoint : ∀ x, Real.exp ((a • f + b • g) x) =
          Real.exp (f x) ^ a * Real.exp (g x) ^ b := fun x ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Real.exp_add]
        congr 1
        · rw [mul_comm a (f x), Real.exp_mul]
        · rw [mul_comm b (g x), Real.exp_mul]
      have hyoung : ∀ x, Real.exp ((a • f + b • g) x) ≤
          a * Real.exp (f x) + b * Real.exp (g x) := by
        intro x
        rw [hpoint x]
        have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg (Real.exp_nonneg (f x)) a)
          (Real.rpow_nonneg (Real.exp_nonneg (g x)) b) hpq
        rw [← Real.rpow_mul (Real.exp_nonneg _), hap, Real.rpow_one,
          ← Real.rpow_mul (Real.exp_nonneg _), hbq, Real.rpow_one] at hy
        have hdivp : Real.exp (f x) / p = a * Real.exp (f x) := by
          dsimp [p]; field_simp [ha_pos.ne']
        have hdivq : Real.exp (g x) / q = b * Real.exp (g x) := by
          dsimp [q]; field_simp [hb_pos.ne']
        linarith
      have hcomb_meas : AEStronglyMeasurable (fun x ↦ Real.exp ((a • f + b • g) x)) μ :=
        (Real.measurable_exp.comp_aemeasurable
          (((aestronglyMeasurable_of_exp hexpf).const_smul a).add
            ((aestronglyMeasurable_of_exp hexpg).const_smul b)).aemeasurable).aestronglyMeasurable
      have hexp_comb : Integrable (fun x ↦ Real.exp ((a • f + b • g) x)) μ := by
        refine (Integrable.add (hexpf.smul a) (hexpg.smul b)).mono'
          hcomb_meas (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact hyoung x
      have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) _)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) _)
        (memLp_exp_rpow_of_integrable_exp hexpf hpq.pos hap)
        (memLp_exp_rpow_of_integrable_exp hexpg hpq.symm.pos hbq)
      have hF_int : (∫ x, (Real.exp (f x) ^ a) ^ p ∂μ) ^ (1 / p) =
          (∫ x, Real.exp (f x) ∂μ) ^ a := by
        have h1 : (fun x ↦ (Real.exp (f x) ^ a) ^ p) = fun x ↦ Real.exp (f x) := by
          ext x; rw [← Real.rpow_mul (Real.exp_nonneg _), hap, Real.rpow_one]
        rw [h1]
        dsimp [p]
        rw [one_div_one_div]
      have hG_int : (∫ x, (Real.exp (g x) ^ b) ^ q ∂μ) ^ (1 / q) =
          (∫ x, Real.exp (g x) ∂μ) ^ b := by
        have h1 : (fun x ↦ (Real.exp (g x) ^ b) ^ q) = fun x ↦ Real.exp (g x) := by
          ext x; rw [← Real.rpow_mul (Real.exp_nonneg _), hbq, Real.rpow_one]
        rw [h1]
        dsimp [q]
        rw [one_div_one_div]
      rw [hF_int, hG_int] at hholder
      have hcomb_eq : ∫ x, Real.exp ((a • f + b • g) x) ∂μ =
          ∫ x, Real.exp (f x) ^ a * Real.exp (g x) ^ b ∂μ :=
        integral_congr_ae (Eventually.of_forall hpoint)
      rw [expCumulant_eq_of_integrable hexp_comb, EReal.coe_le_coe_iff, hcomb_eq]
      have hIf_pos : 0 < ∫ x, Real.exp (f x) ∂μ := integral_exp_pos μ hexpf
      have hIg_pos : 0 < ∫ x, Real.exp (g x) ∂μ := integral_exp_pos μ hexpg
      have hprod_pos : 0 < ∫ x, Real.exp (f x) ^ a * Real.exp (g x) ^ b ∂μ :=
        hcomb_eq ▸ integral_exp_pos μ hexp_comb
      calc Real.log (∫ x, Real.exp (f x) ^ a * Real.exp (g x) ^ b ∂μ)
          ≤ Real.log ((∫ x, Real.exp (f x) ∂μ) ^ a * (∫ x, Real.exp (g x) ∂μ) ^ b) :=
            Real.log_le_log hprod_pos hholder
        _ = a * Real.log (∫ x, Real.exp (f x) ∂μ) + b * Real.log (∫ x, Real.exp (g x) ∂μ) := by
            rw [Real.log_mul (Real.rpow_pos_of_pos hIf_pos a).ne'
              (Real.rpow_pos_of_pos hIg_pos b).ne', Real.log_rpow hIf_pos, Real.log_rpow hIg_pos]
        _ ≤ a * r + b * s := by nlinarith

section Extensions

variable [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [BorelSpace X]

/-- The cumulant-generating functional $V_\mu : \mathcal{K}(\mu) \to \overline{\mathbb{R}}$,
$T \mapsto \ln \int_X \exp[T]\,d\mu$ (`\label{eq:VMuDefinition}`, `document.tex:954-959`). -/
@[expose] def cumulantV (μ : Measure X) (T : cumulantK μ) : EReal :=
  expCumulant μ (T : X → ℝ)

lemma cumulantV_apply (μ : Measure X) (T : cumulantK μ) :
    cumulantV μ T = expCumulant μ (T : X → ℝ) := rfl

@[simp]
theorem cumulantV_zero (μ : Measure X) [IsProbabilityMeasure μ] :
    cumulantV μ 0 = 0 := by
  rw [cumulantV_apply, ← expCumulant_zero μ]
  exact expCumulant_congr_ae (AEEqFun.coeFn_zero (α := X) (β := ℝ) (μ := μ))

/-- Nonnegativity $V_\mu(T) \ge 0$ for all $T \in \mathcal{K}(\mu)$ when $\mu$ is scalarly of
first order and mean zero. -/
theorem cumulantV_nonneg {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (T : cumulantK μ) :
    (0 : EReal) ≤ cumulantV μ T := by
  obtain ⟨φ, hφ⟩ := T.2
  have hae : (T : X → ℝ) =ᵐ[μ] φ :=
    hφ ▸ AEEqFun.coeFn_mk φ φ.continuous.measurable.aestronglyMeasurable
  refine expCumulant_nonneg_of_integral_nonneg ((hμ_int φ).congr hae.symm) ?_
  rw [integral_congr_ae hae, hμ_zero φ]

/-- Epigraph convexity of $V_\mu$ on $\mathcal{K}(\mu)$. -/
theorem isEpigraphConvex_cumulantV (μ : Measure X) [IsProbabilityMeasure μ] :
    IsEpigraphConvex (cumulantV μ) := by
  rw [isEpigraphConvex_iff_convex_real]
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [mem_ofPred_eq, cumulantV_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add] at hq₁ hq₂ ⊢
  have hcomb : ((a • q₁.1 + b • q₂.1 : cumulantK μ) : X → ℝ) =ᵐ[μ]
      a • (q₁.1 : X → ℝ) + b • (q₂.1 : X → ℝ) := by
    filter_upwards [AEEqFun.coeFn_add (a • q₁.1.1) (b • q₂.1.1),
      AEEqFun.coeFn_smul a q₁.1.1, AEEqFun.coeFn_smul b q₂.1.1] with x h1 h2 h3
    simp [h1, h2, h3]
  rw [expCumulant_congr_ae hcomb]
  have hq₁' : (((q₁.1 : X →ₘ[μ] ℝ) : X → ℝ), q₁.2) ∈
      {q : (X → ℝ) × ℝ | expCumulant μ q.1 ≤ (q.2 : EReal)} := hq₁
  have hq₂' : (((q₂.1 : X →ₘ[μ] ℝ) : X → ℝ), q₂.2) ∈
      {q : (X → ℝ) × ℝ | expCumulant μ q.1 ≤ (q.2 : EReal)} := hq₂
  exact (isEpigraphConvex_iff_convex_real (expCumulant μ)).mp
    (isEpigraphConvex_expCumulant μ) hq₁' hq₂' ha hb hab

/-- The real epigraph of $V_\mu$ embedded inside $\mathcal{M}(\mu) \times \mathbb{R}$. -/
@[expose] def cumulantVEpi (μ : Measure X) [IsFiniteMeasure μ] : Set (cumulantM μ × ℝ) :=
  {q : cumulantM μ × ℝ | ∃ hK : q.1.1 ∈ cumulantK μ,
    cumulantV μ ⟨q.1.1, hK⟩ ≤ (q.2 : EReal)}

/-- The closure $\mathrm{cl}\,\mathrm{epi}\,V_\mu$ in $\mathcal{M}(\mu) \times \mathbb{R}$
equipped with the topology of convergence in $\mu$-measure (`document.tex:961`). -/
@[expose] def cumulantVEpiClosure (μ : Measure X) [IsFiniteMeasure μ] :
    Set (cumulantM μ × ℝ) :=
  @closure (cumulantM μ × ℝ) (@instTopologicalSpaceProd _ _ (cumulantMTopology μ) _)
    (cumulantVEpi μ)

/-- The greatest lower semicontinuous function $\overline{W}_\mu : \mathcal{M}(\mu) \to
\overline{\mathbb{R}}$ lying below $V_\mu$ on $\mathcal{K}(\mu)$, defined via
$\overline{W}_\mu(T) = \inf\{t \in \mathbb{R} : (T, t) ∈ \mathrm{cl}\,\mathrm{epi}\,V_\mu\}$
(`document.tex:961`). -/
@[expose] def cumulantWbar (μ : Measure X) [IsFiniteMeasure μ] (T : cumulantM μ) : EReal :=
  ⨅ (t : ℝ) (_ : (T, t) ∈ cumulantVEpiClosure μ), (t : EReal)

/-- The restriction $W_\mu = \overline{W}_\mu \upharpoonright \mathcal{L}(\mu)$ of
$\overline{W}_\mu$ to $\mathcal{L}(\mu) = \mathcal{M}(\mu) \cap L^1(\mu)$ (`document.tex:962`). -/
@[expose] def cumulantW (μ : Measure X) [IsFiniteMeasure μ] (T : cumulantL μ) : EReal :=
  cumulantWbar μ (cumulantLToM μ T)

lemma cumulantW_apply (μ : Measure X) [IsFiniteMeasure μ] (T : cumulantL μ) :
    cumulantW μ T = cumulantWbar μ (cumulantLToM μ T) := rfl

private lemma cumulantVEpiClosure_upward {μ : Measure X} [IsFiniteMeasure μ]
    {T : cumulantM μ} {t s : ℝ} (ht : (T, t) ∈ cumulantVEpiClosure μ) (hts : t ≤ s) :
    (T, s) ∈ cumulantVEpiClosure μ := by
  let _ : TopologicalSpace (cumulantM μ) := cumulantMTopology μ
  let shift : cumulantM μ × ℝ → cumulantM μ × ℝ := fun q ↦ (q.1, q.2 + (s - t))
  have hcont : Continuous shift := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have himg : shift '' cumulantVEpi μ ⊆ cumulantVEpi μ := by
    rintro _ ⟨⟨U, r⟩, ⟨hK, hr⟩, rfl⟩
    refine ⟨hK, hr.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
    linarith
  have hmem := image_closure_subset_closure_image hcont (mem_image_of_mem shift ht)
  have hsub : (T, s) ∈ closure (cumulantVEpi μ) := by
    simpa [shift] using closure_mono himg hmem
  exact hsub

/-- Exact epigraph identity $\mathrm{epi}\,\overline{W}_\mu = \mathrm{cl}\,\mathrm{epi}\,V_\mu$
(`document.tex:961`). -/
theorem epi_cumulantWbar_eq_closure_epi_cumulantV (μ : Measure X) [IsFiniteMeasure μ] :
    {q : cumulantM μ × ℝ | cumulantWbar μ q.1 ≤ (q.2 : EReal)} = cumulantVEpiClosure μ := by
  let _ : TopologicalSpace (cumulantM μ) := cumulantMTopology μ
  ext ⟨T, r⟩
  simp only [mem_ofPred_eq]
  refine ⟨fun hle ↦ ?_, fun hr ↦ iInf₂_le r hr⟩
  have hclosed : IsClosed (cumulantVEpiClosure μ) := isClosed_closure
  let seq : ℕ → cumulantM μ × ℝ := fun n ↦ (T, r + 1 / ((n : ℝ) + 1))
  have hseq_mem : ∀ n : ℕ, seq n ∈ cumulantVEpiClosure μ := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : cumulantWbar μ T < ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
      lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨t, ht_lt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨ht_mem, htr⟩ := iInf_lt_iff.mp ht_lt
    exact cumulantVEpiClosure_upward ht_mem (EReal.coe_lt_coe_iff.mp htr).le
  have hseq_tend : Tendsto seq atTop (𝓝 (T, r)) := by
    have h1 : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_const_nhds.prodMk_nhds h1
  exact hclosed.mem_of_tendsto hseq_tend (Eventually.of_forall hseq_mem)

/-- Nonnegativity $\overline{W}_\mu(T) \ge 0$ for all $T \in \mathcal{M}(\mu)$ when $\mu$ is a
scalarly first-order mean-zero probability measure. -/
theorem cumulantWbar_nonneg {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (T : cumulantM μ) :
    (0 : EReal) ≤ cumulantWbar μ T := by
  let _ : TopologicalSpace (cumulantM μ) := cumulantMTopology μ
  refine le_iInf₂ fun t ht ↦ ?_
  have hsub : cumulantVEpi μ ⊆ {q : cumulantM μ × ℝ | 0 ≤ q.2} := by
    rintro ⟨U, r⟩ ⟨hK, hr⟩
    exact EReal.coe_le_coe_iff.mp ((cumulantV_nonneg hμ_int hμ_zero ⟨U.1, hK⟩).trans hr)
  have hclosed : IsClosed {q : cumulantM μ × ℝ | 0 ≤ q.2} :=
    isClosed_le continuous_const continuous_snd
  have ht0 : 0 ≤ t := (closure_minimal hsub hclosed ht : (0 : ℝ) ≤ t)
  exact EReal.coe_le_coe_iff.mpr ht0

theorem cumulantWbar_ne_bot {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (T : cumulantM μ) :
    cumulantWbar μ T ≠ ⊥ :=
  ne_bot_of_le_ne_bot (by simp) (cumulantWbar_nonneg hμ_int hμ_zero T)

/-- Inequality $\overline{W}_\mu(T) \le V_\mu(T)$ on $\mathcal{K}(\mu)$. -/
theorem cumulantWbar_le_cumulantV (μ : Measure X) [IsFiniteMeasure μ] (T : cumulantK μ) :
    cumulantWbar μ (toCumulantM μ T) ≤ cumulantV μ T := by
  let _ : TopologicalSpace (cumulantM μ) := cumulantMTopology μ
  by_cases htop : cumulantV μ T = ⊤
  · simp [htop]
  · have hbot : cumulantV μ T ≠ ⊥ := expCumulant_ne_bot μ (T : X → ℝ)
    let r : ℝ := (cumulantV μ T).toReal
    have hr : cumulantV μ T = (r : EReal) := (EReal.coe_toReal htop hbot).symm
    have hmem : (toCumulantM μ T, r) ∈ cumulantVEpi μ := ⟨T.2, hr.le⟩
    have hcl : (toCumulantM μ T, r) ∈ cumulantVEpiClosure μ := subset_closure hmem
    have hle : cumulantWbar μ (toCumulantM μ T) ≤ (r : EReal) :=
      @iInf₂_le EReal ℝ _ _ (fun t _ ↦ (t : EReal)) r hcl
    exact hle.trans hr.symm.le

/-- Lower semicontinuity of $\overline{W}_\mu$ on $\mathcal{M}(\mu)$ equipped with the topology
of convergence in $\mu$-measure (`document.tex:961`). -/
theorem lowerSemicontinuous_cumulantWbar {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0) :
    @LowerSemicontinuous (cumulantM μ) EReal (cumulantMTopology μ) _ (cumulantWbar μ) := by
  let _ : TopologicalSpace (cumulantM μ) := cumulantMTopology μ
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  cases a using EReal.rec with
  | bot =>
    have hemp : cumulantWbar μ ⁻¹' Iic ⊥ = ∅ := by
      ext T
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact bot_lt_iff_ne_bot.mpr (cumulantWbar_ne_bot hμ_int hμ_zero T)
    rw [hemp]
    exact isClosed_empty
  | top =>
    have huniv : cumulantWbar μ ⁻¹' Iic ⊤ = Set.univ := by ext T; simp
    rw [huniv]
    exact isClosed_univ
  | coe r =>
    have heq : cumulantWbar μ ⁻¹' Iic (r : EReal) =
        (fun T : cumulantM μ ↦ (T, r)) ⁻¹' cumulantVEpiClosure μ := by
      ext T
      have h := Set.ext_iff.mp (epi_cumulantWbar_eq_closure_epi_cumulantV μ) (T, r)
      simpa using h
    rw [heq]
    exact isClosed_closure.preimage (continuous_id.prodMk continuous_const)

/-- Maximality of $\overline{W}_\mu$: any lower semicontinuous function $g : \mathcal{M}(\mu) \to
\overline{\mathbb{R}}$ lying below $V_\mu$ on $\mathcal{K}(\mu)$ satisfies $g \le \overline{W}_\mu$
everywhere on $\mathcal{M}(\mu)$ (`document.tex:961`). -/
theorem cumulantWbar_le_of_lowerSemicontinuous {μ : Measure X} [IsFiniteMeasure μ]
    {g : cumulantM μ → EReal}
    (hg_lsc : @LowerSemicontinuous (cumulantM μ) EReal (cumulantMTopology μ) _ g)
    (hg_le : ∀ T : cumulantK μ, g (toCumulantM μ T) ≤ cumulantV μ T) :
    ∀ T : cumulantM μ, g T ≤ cumulantWbar μ T := by
  let _ : TopologicalSpace (cumulantM μ) := cumulantMTopology μ
  have hclosed : IsClosed {q : cumulantM μ × ℝ | g q.1 ≤ (q.2 : EReal)} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨T, r⟩ hnot
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hnot
    obtain ⟨m, hm1, hm2⟩ := exists_between hnot
    cases m using EReal.rec with
    | bot => exact (not_lt_bot hm1).elim
    | top => exact (not_top_lt hm2).elim
    | coe c =>
      have hU1 : {U : cumulantM μ | (c : EReal) < g U} ∈ 𝓝 T :=
        (hg_lsc.isOpen_preimage (c : EReal)).mem_nhds hm2
      have hU2 : Iio c ∈ 𝓝 r := isOpen_Iio.mem_nhds (EReal.coe_lt_coe_iff.mp hm1)
      filter_upwards [prod_mem_nhds hU1 hU2] with ⟨U, s⟩ ⟨hU, hs⟩
      simp only [mem_compl_iff, mem_ofPred_eq, not_le]
      exact lt_trans (EReal.coe_lt_coe_iff.mpr hs) hU
  have hsub : cumulantVEpi μ ⊆ {q : cumulantM μ × ℝ | g q.1 ≤ (q.2 : EReal)} := by
    rintro ⟨U, r⟩ ⟨hK, hr⟩
    have hU : U = toCumulantM μ ⟨U.1, hK⟩ := Subtype.ext rfl
    rw [hU]
    exact (hg_le ⟨U.1, hK⟩).trans hr
  intro T
  refine le_iInf₂ fun t ht ↦ ?_
  exact closure_minimal hsub hclosed ht

lemma cumulantVEpiClosure_mem_iff_seq_limit {μ : Measure X} [IsFiniteMeasure μ]
    {q : cumulantM μ × ℝ} :
    q ∈ cumulantVEpiClosure μ ↔
      ∃ u : ℕ → cumulantM μ × ℝ, (∀ n, u n ∈ cumulantVEpi μ) ∧
        Tendsto (fun n ↦ KyFanInMeasure.ofAEEqFun (u n).1.1) atTop
          (𝓝 (KyFanInMeasure.ofAEEqFun q.1.1)) ∧
        Tendsto (fun n ↦ (u n).2) atTop (𝓝 q.2) := by
  let _ : TopologicalSpace (cumulantM μ) := cumulantMTopology μ
  let emb : cumulantM μ × ℝ → KyFanInMeasure X ℝ μ × ℝ :=
    Prod.map (fun T : cumulantM μ ↦ KyFanInMeasure.ofAEEqFun T.1) id
  have hemb_ind : Topology.IsInducing emb :=
    (Topology.IsInducing.induced _).prodMap Topology.IsInducing.id
  have hcl_iff : q ∈ cumulantVEpiClosure μ ↔ emb q ∈ closure (emb '' cumulantVEpi μ) := by
    change q ∈ closure (cumulantVEpi μ) ↔ emb q ∈ closure (emb '' cumulantVEpi μ)
    rw [hemb_ind.closure_eq_preimage_closure_image (cumulantVEpi μ), mem_preimage]
  rw [hcl_iff, mem_closure_iff_seq_limit]
  refine ⟨fun ⟨w, hw_mem, hw_tend⟩ ↦ ?_, fun ⟨u, hu_mem, hu1, hu2⟩ ↦ ?_⟩
  · choose u hu_mem hu_eq using hw_mem
    have hw_tend' : Tendsto (fun n ↦ emb (u n)) atTop (𝓝 (emb q)) := by
      simpa only [hu_eq] using hw_tend
    have hw_snd : Tendsto (fun n ↦ (emb (u n)).2) atTop (𝓝 (emb q).2) :=
      continuous_snd.continuousAt.tendsto.comp hw_tend'
    exact ⟨u, hu_mem, continuous_fst.continuousAt.tendsto.comp hw_tend', hw_snd⟩
  · exact ⟨fun n ↦ emb (u n), fun n ↦ ⟨u n, hu_mem n, rfl⟩, hu1.prodMk_nhds hu2⟩

/-- Epigraph convexity of $\overline{W}_\mu$ on $\mathcal{M}(\mu)$. -/
theorem isConvexFunc_cumulantWbar (μ : Measure X) [IsProbabilityMeasure μ] :
    IsConvexFunc (cumulantWbar μ) := by
  rw [isConvexFunc_iff, epi_cumulantWbar_eq_closure_epi_cumulantV μ]
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  have ha' : 0 ≤ (a : ℝ) := ha
  have hb' : 0 ≤ (b : ℝ) := hb
  have hab' : (a : ℝ) + (b : ℝ) = 1 := congrArg NNReal.toReal hab
  rw [cumulantVEpiClosure_mem_iff_seq_limit] at hq₁ hq₂ ⊢
  obtain ⟨u, hu_mem, hu1, hu2⟩ := hq₁
  obtain ⟨v, hv_mem, hv1, hv2⟩ := hq₂
  choose hKu hu_le using hu_mem
  choose hKv hv_le using hv_mem
  refine ⟨fun n ↦ (a : ℝ) • u n + (b : ℝ) • v n, fun n ↦ ?_, ?_, ?_⟩
  · refine ⟨(cumulantK μ).add_mem ((cumulantK μ).smul_mem (a : ℝ) (hKu n))
      ((cumulantK μ).smul_mem (b : ℝ) (hKv n)), ?_⟩
    have hcomb := (isEpigraphConvex_iff_convex_real (cumulantV μ)).mp
      (isEpigraphConvex_cumulantV μ)
      (x := (⟨(u n).1.1, hKu n⟩, (u n).2)) (y := (⟨(v n).1.1, hKv n⟩, (v n).2))
      (hu_le n) (hv_le n) ha' hb' hab'
    convert hcomb using 2
  · exact tendsto_ofAEEqFun_add (tendsto_ofAEEqFun_smul (a : ℝ) hu1)
      (tendsto_ofAEEqFun_smul (b : ℝ) hv1)
  · exact (hu2.const_smul (a : ℝ)).add (hv2.const_smul (b : ℝ))

/-- Epigraph convexity of $W_\mu$ on $\mathcal{L}(\mu)$. -/
theorem isConvexFunc_cumulantW (μ : Measure X) [IsProbabilityMeasure μ] :
    IsConvexFunc (cumulantW μ) := by
  rw [isConvexFunc_iff]
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [mem_ofPred_eq, cumulantW_apply] at hq₁ hq₂ ⊢
  have hconv := (isConvexFunc_iff.mp (isConvexFunc_cumulantWbar μ))
    (x := (cumulantLToM μ q₁.1, q₁.2)) (y := (cumulantLToM μ q₂.1, q₂.2))
    hq₁ hq₂ ha hb hab
  convert hconv using 2
  simp [map_add]

/-- Nonnegativity $W_\mu(T) \ge 0$ for all $T \in \mathcal{L}(\mu)$. -/
theorem cumulantW_nonneg {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (T : cumulantL μ) :
    (0 : EReal) ≤ cumulantW μ T :=
  cumulantWbar_nonneg hμ_int hμ_zero (cumulantLToM μ T)

@[simp]
theorem cumulantW_zero {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0) :
    cumulantW μ 0 = 0 := by
  refine le_antisymm ?_ (cumulantW_nonneg hμ_int hμ_zero 0)
  have h0 : cumulantLToM μ (0 : cumulantL μ) = toCumulantM μ 0 := Subtype.ext rfl
  rw [cumulantW_apply, h0]
  exact (cumulantWbar_le_cumulantV μ 0).trans_eq (cumulantV_zero μ)

/-- Properness of $W_\mu : \mathcal{L}(\mu) \to \overline{\mathbb{R}}$ (`W_\mu(0) = 0` and
`W_\mu \ge 0`). -/
theorem isProperFunc_cumulantW {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0) :
    IsProperFunc (cumulantW μ) := by
  rw [isProperFunc_iff]
  refine ⟨fun T ↦ cumulantWbar_ne_bot hμ_int hμ_zero (cumulantLToM μ T), 0, ?_⟩
  simp [cumulantW_zero hμ_int hμ_zero]

end Extensions

end CumulantFunctionals

/-! ### 4. Properties (1) and (2) of Example 2 (`document.tex:970-972`) -/

section PropertiesOneTwo

lemma eLpNorm_indicator_le_of_dom_exp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g h : X → ℝ} (hg : AEStronglyMeasurable g μ) (hh : Integrable h μ)
    (hh_nonneg : ∀ x, 0 ≤ h x) {C : ℝ≥0} {α ε : ℝ} (hα : 0 ≤ α)
    (hdom : ∀ x, C ≤ ‖g x‖₊ → ‖g x‖ ≤ α * h x)
    (hbound : α * ∫ x, h x ∂μ ≤ ε) :
    eLpNorm ({x | C ≤ ‖g x‖₊}.indicator g) 1 μ ≤ ENNReal.ofReal ε := by
  have hpoint : ∀ x,
      ‖({x | C ≤ ‖g x‖₊}.indicator g) x‖ ≤ ‖(α • h) x‖ := by
    intro x
    by_cases hx : C ≤ ‖g x‖₊
    · have hmem : x ∈ {x | C ≤ ‖g x‖₊} := hx
      rw [indicator_of_mem hmem, Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg
        (mul_nonneg hα (hh_nonneg x))]
      exact hdom x hx
    · rw [indicator_of_notMem hx]
      simp only [norm_zero]
      exact norm_nonneg _
  let g₀ : X → ℝ := hg.mk g
  have hset_meas : MeasurableSet {x | C ≤ ‖g₀ x‖₊} :=
    measurableSet_le measurable_const hg.stronglyMeasurable_mk.measurable.nnNorm
  have hind_meas : AEStronglyMeasurable ({x | C ≤ ‖g x‖₊}.indicator g) μ := by
    refine (hg.stronglyMeasurable_mk.indicator hset_meas).aestronglyMeasurable.congr ?_
    filter_upwards [hg.ae_eq_mk] with x hx
    simp only [Set.indicator_apply, mem_ofPred_eq, g₀, hx]
  have hmono : eLpNorm ({x | C ≤ ‖g x‖₊}.indicator g) 1 μ ≤ eLpNorm (α • h) 1 μ :=
    eLpNorm_mono hind_meas hpoint
  have hrhs : eLpNorm (α • h) 1 μ = ENNReal.ofReal (α * ∫ x, h x ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hh.smul α).aestronglyMeasurable]
    simp only [Pi.smul_apply, smul_eq_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg hα (hh_nonneg _))]
    have h_eq : (∫⁻ x, ENNReal.ofReal (α * h x) ∂μ) = ∫⁻ x, ENNReal.ofReal ((α • h) x) ∂μ := rfl
    rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal (hh.smul α)
      (Eventually.of_forall fun x ↦ mul_nonneg hα (hh_nonneg x))]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  exact hmono.trans (hrhs.le.trans (ENNReal.ofReal_le_ofReal hbound))

lemma tendsto_integral_of_ui_tendstoInMeasure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ℕ → X → ℝ} {g : X → ℝ}
    (hui : UniformIntegrable f 1 μ) (hg : Integrable g μ)
    (hinm : TendstoInMeasure μ f atTop g) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
  tendsto_integral_of_L1' g (Eventually.of_forall fun n ↦ (hui.memLp n).integrable le_rfl)
    (tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
      (fun n ↦ hui.aestronglyMeasurable n) (memLp_one_iff_integrable.mpr hg)
      hui.1 hinm)

lemma expCumulant_le_of_tendstoInMeasure_exp_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ℕ → X → ℝ} {T : X → ℝ} (hT_meas : AEStronglyMeasurable T μ)
    (hU_inm : TendstoInMeasure μ U atTop T)
    (hexp_U : ∀ n, Integrable (fun x ↦ Real.exp (U n x)) μ)
    {b : ℕ → ℝ} {b₀ : ℝ} (hb_tend : Tendsto b atTop (𝓝 b₀))
    (hlog_le : ∀ n, Real.log (∫ x, Real.exp (U n x) ∂μ) ≤ b n) :
    expCumulant μ T ≤ (b₀ : EReal) := by
  obtain ⟨ns, hns_mono, hae⟩ := hU_inm.exists_seq_tendsto_ae
  have hfatou : ∫⁻ x, ENNReal.ofReal (Real.exp (T x)) ∂μ ≤
      liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (U (ns k) x)) ∂μ) atTop := by
    refine (lintegral_liminf_le' fun k ↦
      (Real.measurable_exp.comp_aemeasurable
        (aestronglyMeasurable_of_exp (hexp_U (ns k))).aemeasurable).ennreal_ofReal).trans_eq' ?_
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    dsimp only [Function.comp_apply]
    have hlim : Tendsto (fun k ↦ ENNReal.ofReal (Real.exp (U (ns k) x))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (T x)))) :=
      (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp hx
    exact hlim.liminf_eq
  have hlim_le : liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (U (ns k) x)) ∂μ) atTop ≤
      ENNReal.ofReal (Real.exp b₀) := by
    have h_ev : ∀ᶠ k in atTop,
        ∫⁻ x, ENNReal.ofReal (Real.exp (U (ns k) x)) ∂μ ≤ ENNReal.ofReal (Real.exp (b (ns k))) := by
      refine Eventually.of_forall fun k ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hexp_U _)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal
        ((Real.log_le_iff_le_exp (integral_exp_pos μ (hexp_U _))).mp (hlog_le (ns k)))
    have h_tend_rhs : Tendsto (fun k ↦ ENNReal.ofReal (Real.exp (b (ns k)))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp b₀))) :=
      (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
        (hb_tend.comp hns_mono.tendsto_atTop)
    exact (liminf_le_liminf h_ev).trans_eq h_tend_rhs.liminf_eq
  have hT_exp_lint : ∫⁻ x, ENNReal.ofReal (Real.exp (T x)) ∂μ ≤ ENNReal.ofReal (Real.exp b₀) :=
    hfatou.trans hlim_le
  have hT_exp_int : Integrable (fun x ↦ Real.exp (T x)) μ := by
    refine ⟨(Real.measurable_exp.comp_aemeasurable hT_meas.aemeasurable).aestronglyMeasurable, ?_⟩
    have hfin : (∫⁻ x, ‖Real.exp (T x)‖ₑ ∂μ) ≤ ENNReal.ofReal (Real.exp b₀) := by
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_nonneg _)] using hT_exp_lint
    exact lt_of_le_of_lt hfin ENNReal.ofReal_lt_top
  have hT_int_le : ∫ x, Real.exp (T x) ∂μ ≤ Real.exp b₀ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos b₀).le,
      ofReal_integral_eq_lintegral_ofReal hT_exp_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hT_exp_lint
  rw [expCumulant_eq_of_integrable hT_exp_int, EReal.coe_le_coe_iff]
  exact (Real.log_le_iff_le_exp (integral_exp_pos μ hT_exp_int)).mpr hT_int_le

private lemma integrable_exp_one_sub_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg_meas : AEStronglyMeasurable g μ)
    (hg_exp : Integrable (fun x ↦ Real.exp (g x)) μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Integrable (fun x ↦ Real.exp ((1 - θ) * g x)) μ := by
  refine (Integrable.add hg_exp (integrable_const 1)).mono'
    (Real.measurable_exp.comp_aemeasurable
      (hg_meas.aemeasurable.const_mul (1 - θ))).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have h1θ1 : 1 - θ ≤ 1 := by linarith
  have hexp_nonneg : 0 ≤ Real.exp (g x) := Real.exp_nonneg (g x)
  rcases le_total 0 (g x) with hx | hx
  · linarith [Real.exp_le_exp.mpr (mul_le_of_le_one_left hx h1θ1)]
  · linarith [Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos h1θ0 hx), Real.exp_zero]

private lemma uniformIntegrable_exp_one_sub_mul_of_integral_exp_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : ℕ → X → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    {θ M : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hM : 0 ≤ M)
    (hexp : ∀ n, Integrable (fun x ↦ Real.exp (f n x)) μ)
    (hbdd : ∀ n, ∫ x, Real.exp (f n x) ∂μ ≤ M) :
    UniformIntegrable (fun n x ↦ Real.exp ((1 - θ) * f n x)) 1 μ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let q : ℝ := θ / (1 - θ)
  have hq : 0 < q := div_pos hθ0 h1θ
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun n ↦ (Real.measurable_exp.comp_aemeasurable
      ((hf_meas n).aemeasurable.const_mul (1 - θ))).aestronglyMeasurable) fun ε hε ↦ ?_
  let δ : ℝ := if ε = ⊤ then 1 else ε.toReal
  have hδ_pos : 0 < δ := by
    by_cases htop : ε = ⊤
    · simp [δ, htop]
    · simp only [δ, htop, ↓reduceIte]
      exact ENNReal.toReal_pos hε.ne' htop
  have hδ_le : ENNReal.ofReal δ ≤ ε := by
    by_cases htop : ε = ⊤
    · simp [δ, htop]
    · simp only [δ, htop, ↓reduceIte, ENNReal.ofReal_toReal htop, le_rfl]
  let B : ℝ := (M + 1) / δ
  have hB_pos : 0 < B := div_pos (by linarith) hδ_pos
  let C0 : ℝ := max 1 (B ^ (1 / q))
  have hC0_pos : 0 < C0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨⟨C0, hC0_pos.le⟩, fun n ↦ (eLpNorm_indicator_le_of_dom_exp (α := C0 ^ (-q))
    ((Real.measurable_exp.comp_aemeasurable
      ((hf_meas n).aemeasurable.const_mul (1 - θ))).aestronglyMeasurable)
    (hexp n) (fun x ↦ (Real.exp_pos _).le) (by positivity) (fun x hx ↦ ?_) ?_).trans hδ_le⟩
  · change ‖Real.exp ((1 - θ) * f n x)‖ ≤ C0 ^ (-q) * Real.exp (f n x)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hx' : C0 ≤ Real.exp ((1 - θ) * f n x) := by
      have hx0 : C0 ≤ ‖Real.exp ((1 - θ) * f n x)‖ := hx
      rwa [Real.norm_of_nonneg (Real.exp_nonneg _)] at hx0
    have hpow : C0 ^ q ≤ Real.exp (θ * f n x) := by
      calc C0 ^ q ≤ Real.exp ((1 - θ) * f n x) ^ q := Real.rpow_le_rpow hC0_pos.le hx' hq.le
        _ = Real.exp (((1 - θ) * f n x) * q) := (Real.exp_mul _ _).symm
        _ = Real.exp (θ * f n x) := by congr 1; dsimp [q]; field_simp [h1θ.ne']
    have h1 : C0 ^ q * Real.exp ((1 - θ) * f n x) ≤ Real.exp (f n x) := by
      calc C0 ^ q * Real.exp ((1 - θ) * f n x)
          ≤ Real.exp (θ * f n x) * Real.exp ((1 - θ) * f n x) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
        _ = Real.exp (f n x) := by rw [← Real.exp_add]; congr 1; ring
    rw [Real.rpow_neg hC0_pos.le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hC0_pos q)]
    exact h1
  · have hCq : B ≤ C0 ^ q := by
      calc B = (B ^ (1 / q)) ^ q := by rw [← Real.rpow_mul hB_pos.le]; simp [hq.ne']
        _ ≤ C0 ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) (le_max_right _ _) hq.le
    have hCneg : C0 ^ (-q) ≤ δ / (M + 1) := by
      rw [Real.rpow_neg hC0_pos.le]
      have hinv : (C0 ^ q)⁻¹ ≤ B⁻¹ := inv_anti₀ hB_pos hCq
      have hBinv : B⁻¹ = δ / (M + 1) := by dsimp [B]; rw [inv_div]
      rwa [hBinv] at hinv
    have hint_le : ∫ x, Real.exp (f n x) ∂μ ≤ M + 1 := by linarith [hbdd n]
    calc C0 ^ (-q) * ∫ x, Real.exp (f n x) ∂μ
        ≤ (δ / (M + 1)) * (M + 1) := by gcongr
      _ = δ := div_mul_cancel₀ δ (by linarith)

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

lemma exists_seq_cumulantK_epi_of_cumulantWbar_lt_top {μ : Measure X}
    [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    {T : cumulantM μ} (hT : cumulantWbar μ T < ⊤) :
    ∃ (U : ℕ → cumulantK μ) (s : ℕ → ℝ) (R : ℝ), 0 ≤ R ∧
      Tendsto (fun n ↦ KyFanInMeasure.ofAEEqFun (U n).1) atTop
        (𝓝 (KyFanInMeasure.ofAEEqFun T.1)) ∧
      Tendsto s atTop (𝓝 (cumulantWbar μ T).toReal) ∧
      (∀ n, cumulantV μ (U n) ≤ (s n : EReal)) ∧
      (∀ n, Integrable (fun x ↦ Real.exp ((U n : X → ℝ) x)) μ) ∧
      (∀ n, ∫ x, Real.exp ((U n : X → ℝ) x) ∂μ ≤ Real.exp R) := by
  have hT_ne_top : cumulantWbar μ T ≠ ⊤ := hT.ne
  have hT_ne_bot : cumulantWbar μ T ≠ ⊥ := cumulantWbar_ne_bot hμ_int hμ_zero T
  let r : ℝ := (cumulantWbar μ T).toReal
  have hr : cumulantWbar μ T = (r : EReal) := (EReal.coe_toReal hT_ne_top hT_ne_bot).symm
  have hmem_cl : (T, r) ∈ cumulantVEpiClosure μ := by
    rw [← epi_cumulantWbar_eq_closure_epi_cumulantV μ, mem_ofPred_eq]
    exact hr.le
  rw [cumulantVEpiClosure_mem_iff_seq_limit] at hmem_cl
  obtain ⟨q, hq_mem, hU_tend, hs_tend⟩ := hmem_cl
  choose hKq hq_le using hq_mem
  let U : ℕ → cumulantK μ := fun n ↦ ⟨(q n).1.1, hKq n⟩
  let s : ℕ → ℝ := fun n ↦ (q n).2
  obtain ⟨R₀, _, hR₀⟩ := (isBounded_range_of_tendsto _ hs_tend).exists_pos_norm_le
  let R : ℝ := max R₀ 0
  have hs_le_R : ∀ n, s n ≤ R := fun n ↦ by
    have hn : ‖s n‖ ≤ R₀ := hR₀ (s n) (mem_range_self n)
    rw [Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans (hn.trans (le_max_left _ _))
  have hexp_U : ∀ n, Integrable (fun x ↦ Real.exp ((U n : X → ℝ) x)) μ := fun n ↦
    expCumulant_lt_top_iff.mp (lt_of_le_of_lt (hq_le n) (EReal.coe_lt_top _))
  have hint_exp_le : ∀ n, ∫ x, Real.exp ((U n : X → ℝ) x) ∂μ ≤ Real.exp R := by
    intro n
    have hle := hq_le n
    rw [cumulantV_apply, expCumulant_eq_of_integrable (hexp_U n), EReal.coe_le_coe_iff] at hle
    exact ((Real.log_le_iff_le_exp (integral_exp_pos μ (hexp_U n))).mp hle).trans
      (Real.exp_le_exp.mpr (hs_le_R n))
  exact ⟨U, s, R, le_max_right _ _, hU_tend, hs_tend, hq_le, hexp_U, hint_exp_le⟩

private lemma expCumulant_le_cumulantWbar {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (T : cumulantM μ) :
    expCumulant μ (T : X → ℝ) ≤ cumulantWbar μ T := by
  by_cases htop : cumulantWbar μ T = ⊤
  · simp [htop]
  · have hT_lt : cumulantWbar μ T < ⊤ := lt_top_iff_ne_top.mpr htop
    have hT_ne_bot : cumulantWbar μ T ≠ ⊥ := cumulantWbar_ne_bot hμ_int hμ_zero T
    let r : ℝ := (cumulantWbar μ T).toReal
    have hr : cumulantWbar μ T = (r : EReal) := (EReal.coe_toReal htop hT_ne_bot).symm
    obtain ⟨U, s, _, _, hU_tend, hs_tend, hV_le, hexp_U, _⟩ :=
      exists_seq_cumulantK_epi_of_cumulantWbar_lt_top hμ_int hμ_zero hT_lt
    have hlog_le : ∀ n, Real.log (∫ x, Real.exp ((U n : X → ℝ) x) ∂μ) ≤ s n := fun n ↦ by
      have hle := hV_le n
      rwa [cumulantV_apply, expCumulant_eq_of_integrable (hexp_U n), EReal.coe_le_coe_iff] at hle
    rw [hr]
    exact expCumulant_le_of_tendstoInMeasure_exp_le T.1.aestronglyMeasurable
      (KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure.mp hU_tend)
      hexp_U hs_tend hlog_le

/-- **Property (2)** (`document.tex:972`): for every $T \in \mathrm{dom}\,\overline{W}_\mu$,
$\overline{W}_\mu(T) = \ln \int_X \exp[T]\,d\mu$. -/
theorem cumulantWbar_eq_expCumulant_of_lt_top {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    {T : cumulantM μ} (hT : cumulantWbar μ T < ⊤) :
    cumulantWbar μ T = expCumulant μ (T : X → ℝ) := by
  refine le_antisymm ?_ (expCumulant_le_cumulantWbar hμ_int hμ_zero T)
  have hT_exp_int : Integrable (fun x ↦ Real.exp ((T : X → ℝ) x)) μ :=
    expCumulant_lt_top_iff.mp (lt_of_le_of_lt (expCumulant_le_cumulantWbar hμ_int hμ_zero T) hT)
  obtain ⟨U, _, R, _, hU_tend, _, _, hexp_U, hint_exp_le⟩ :=
    exists_seq_cumulantK_epi_of_cumulantWbar_lt_top hμ_int hμ_zero hT
  let _ : TopologicalSpace (cumulantM μ) := cumulantMTopology μ
  have hscaled : ∀ θ : ℝ, 0 < θ → θ < 1 →
      cumulantWbar μ ((1 - θ) • T) ≤ expCumulant μ (fun x ↦ (1 - θ) * (T : X → ℝ) x) := by
    intro θ hθ0 hθ1
    have hui_θ : UniformIntegrable (fun n x ↦ Real.exp ((1 - θ) * (U n : X → ℝ) x)) 1 μ :=
      uniformIntegrable_exp_one_sub_mul_of_integral_exp_le
        (fun n ↦ (U n).1.aestronglyMeasurable) hθ0 hθ1 (Real.exp_pos R).le hexp_U hint_exp_le
    have hlim_exp_int : Integrable (fun x ↦ Real.exp ((1 - θ) * (T : X → ℝ) x)) μ :=
      integrable_exp_one_sub_mul T.1.aestronglyMeasurable hT_exp_int hθ0.le hθ1.le
    have hinm_θ : TendstoInMeasure μ (fun n x ↦ Real.exp ((1 - θ) * (U n : X → ℝ) x)) atTop
        (fun x ↦ Real.exp ((1 - θ) * (T : X → ℝ) x)) := by
      have hU_inm := KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure.mp hU_tend
      refine (exists_seq_tendstoInMeasure_atTop_iff fun n ↦
        (Real.measurable_exp.comp_aemeasurable
          ((U n).1.aemeasurable.const_mul (1 - θ))).aestronglyMeasurable).mpr ?_
      intro ms hms_mono
      obtain ⟨ks, hks_mono, hae_ms⟩ :=
        ((tendstoInMeasure_const_smul_real (1 - θ) hU_inm).comp
          hms_mono.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨ks, hks_mono, ?_⟩
      filter_upwards [hae_ms] with x hx
      exact Real.continuous_exp.continuousAt.tendsto.comp hx
    have hint_tend : Tendsto (fun n ↦ ∫ x, Real.exp ((1 - θ) * (U n : X → ℝ) x) ∂μ) atTop
        (𝓝 (∫ x, Real.exp ((1 - θ) * (T : X → ℝ) x) ∂μ)) :=
      tendsto_integral_of_ui_tendstoInMeasure hui_θ hlim_exp_int hinm_θ
    let rθ : ℝ := Real.log (∫ x, Real.exp ((1 - θ) * (T : X → ℝ) x) ∂μ)
    have hlog_tend : Tendsto (fun n ↦ Real.log (∫ x, Real.exp ((1 - θ) * (U n : X → ℝ) x) ∂μ))
        atTop (𝓝 rθ) :=
      (Real.continuousAt_log (integral_exp_pos μ hlim_exp_int).ne').tendsto.comp hint_tend
    have hmem_epi : ∀ n,
        (toCumulantM μ ((1 - θ) • U n),
          Real.log (∫ x, Real.exp ((1 - θ) * (U n : X → ℝ) x) ∂μ)) ∈ cumulantVEpi μ := by
      intro n
      refine ⟨((1 - θ) • U n).2, ?_⟩
      have hsub : (⟨(toCumulantM μ ((1 - θ) • U n)).1, ((1 - θ) • U n).2⟩ : cumulantK μ) =
          (1 - θ) • U n := Subtype.ext rfl
      rw [hsub]
      have hae_n : (((1 - θ) • U n : cumulantK μ) : X → ℝ) =ᵐ[μ]
          fun x ↦ (1 - θ) * (U n : X → ℝ) x := AEEqFun.coeFn_smul (1 - θ) (U n).1
      rw [cumulantV_apply, expCumulant_congr_ae hae_n,
        expCumulant_eq_of_integrable ((hui_θ.memLp n).integrable le_rfl)]
    have hseq_tend : Tendsto
        (fun n ↦ (toCumulantM μ ((1 - θ) • U n),
          Real.log (∫ x, Real.exp ((1 - θ) * (U n : X → ℝ) x) ∂μ)))
        atTop (𝓝 ((1 - θ) • T, rθ)) := by
      have h2 : Tendsto (fun n ↦ toCumulantM μ ((1 - θ) • U n)) atTop (𝓝 ((1 - θ) • T)) :=
        (Topology.IsInducing.induced _).tendsto_nhds_iff.mpr
          (tendsto_ofAEEqFun_smul (1 - θ) hU_tend)
      exact h2.prodMk_nhds hlog_tend
    have hcl_rθ : ((1 - θ) • T, rθ) ∈ cumulantVEpiClosure μ :=
      isClosed_closure.mem_of_tendsto hseq_tend
        (Eventually.of_forall fun n ↦ subset_closure (hmem_epi n))
    rw [expCumulant_eq_of_integrable hlim_exp_int]
    exact iInf₂_le rθ hcl_rθ
  let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hθ_pos : ∀ k, 0 < θ k := fun k ↦ by positivity
  have hθ_lt_one : ∀ k, θ k < 1 := fun k ↦ by
    dsimp [θ]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hθ_tend : Tendsto θ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdom_tend : Tendsto (fun k ↦ ∫ x, Real.exp ((1 - θ k) * (T : X → ℝ) x) ∂μ) atTop
      (𝓝 (∫ x, Real.exp ((T : X → ℝ) x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ Real.exp ((T : X → ℝ) x) + 1)
      (fun k ↦ (Real.measurable_exp.comp_aemeasurable
        (T.1.aemeasurable.const_mul (1 - θ k))).aestronglyMeasurable)
      (Integrable.add hT_exp_int (integrable_const 1))
      (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      have h1θ0 : 0 ≤ 1 - θ k := sub_nonneg.mpr (hθ_lt_one k).le
      have h1θ1 : 1 - θ k ≤ 1 := by linarith [hθ_pos k]
      have hexp_nonneg : 0 ≤ Real.exp ((T : X → ℝ) x) := Real.exp_nonneg ((T : X → ℝ) x)
      rcases le_total 0 ((T : X → ℝ) x) with hx | hx
      · linarith [Real.exp_le_exp.mpr (mul_le_of_le_one_left hx h1θ1)]
      · linarith [Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos h1θ0 hx), Real.exp_zero]
    · have h1 : Tendsto (fun k ↦ (1 - θ k) * (T : X → ℝ) x) atTop (𝓝 ((T : X → ℝ) x)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_tend).mul_const ((T : X → ℝ) x)
      exact Real.continuous_exp.continuousAt.tendsto.comp h1
  let r0 : ℝ := Real.log (∫ x, Real.exp ((T : X → ℝ) x) ∂μ)
  have hlog0_tend : Tendsto (fun k ↦ Real.log (∫ x, Real.exp ((1 - θ k) * (T : X → ℝ) x) ∂μ))
      atTop (𝓝 r0) :=
    (Real.continuousAt_log (integral_exp_pos μ hT_exp_int).ne').tendsto.comp hdom_tend
  have hT_k_tend : Tendsto (fun k ↦ (1 - θ k) • T) atTop (𝓝 T) := by
    have h1 : Tendsto (fun k ↦ KyFanInMeasure.ofAEEqFun (((1 - θ k) • T).1)) atTop
        (𝓝 (KyFanInMeasure.ofAEEqFun T.1)) := by
      rw [KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure]
      refine tendstoInMeasure_of_tendsto_ae (fun k ↦ ((1 - θ k) • T).1.aestronglyMeasurable) ?_
      filter_upwards [ae_all_iff.mpr fun k ↦ AEEqFun.coeFn_smul (1 - θ k) T.1] with x hx
      have hx' : ∀ k, (((1 - θ k) • T : cumulantM μ) : X → ℝ) x =
          (1 - θ k) * (T : X → ℝ) x := hx
      simp_rw [hx']
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_tend).mul_const ((T : X → ℝ) x)
    exact (Topology.IsInducing.induced _).tendsto_nhds_iff.mpr h1
  have hcl_k : ∀ k, ((1 - θ k) • T, Real.log (∫ x, Real.exp ((1 - θ k) * (T : X → ℝ) x) ∂μ)) ∈
      cumulantVEpiClosure μ := by
    intro k
    rw [← epi_cumulantWbar_eq_closure_epi_cumulantV μ, mem_ofPred_eq]
    exact (hscaled (θ k) (hθ_pos k) (hθ_lt_one k)).trans_eq
      (expCumulant_eq_of_integrable
        (integrable_exp_one_sub_mul T.1.aestronglyMeasurable hT_exp_int
          (hθ_pos k).le (hθ_lt_one k).le))
  have hcl_r0 : (T, r0) ∈ cumulantVEpiClosure μ :=
    isClosed_closure.mem_of_tendsto (hT_k_tend.prodMk_nhds hlog0_tend) (Eventually.of_forall hcl_k)
  rw [expCumulant_eq_of_integrable hT_exp_int]
  exact iInf₂_le r0 hcl_r0

/-- **Property (1)** (`document.tex:971`): $V_\mu$, $\overline{W}_\mu$, and $W_\mu$ coincide on
$\mathcal{K}(\mu)$. -/
theorem cumulant_eq_on_K {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_int : ∀ φ : StrongDual ℝ X, Integrable φ μ)
    (hμ_zero : ∀ φ : StrongDual ℝ X, ∫ x, φ x ∂μ = 0)
    (T : cumulantK μ) :
    cumulantV μ T = cumulantWbar μ (toCumulantM μ T) ∧
      cumulantWbar μ (toCumulantM μ T) = cumulantW μ (toCumulantL μ hμ_int T) := by
  refine ⟨?_, rfl⟩
  refine le_antisymm ?_ (cumulantWbar_le_cumulantV μ T)
  by_cases htop : cumulantWbar μ (toCumulantM μ T) = ⊤
  · simp [htop]
  · rw [cumulantWbar_eq_expCumulant_of_lt_top hμ_int hμ_zero (lt_top_iff_ne_top.mpr htop)]
    rfl

end PropertiesOneTwo

end Papers.arxiv_2504_00675
