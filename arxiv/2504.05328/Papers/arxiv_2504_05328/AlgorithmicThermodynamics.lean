module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, "Watts-Per-Intelligence:
   Part I (Energy Efficiency)", arXiv:2504.05328 (v2), https://arxiv.org/abs/2504.05328.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.KraftChaitin
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.KolmogorovComplexity.Symmetry
public import PaperLib.Computability.KolmogorovComplexity.UpperBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Algorithmic Entropy, Fluctuation Bounds, and Efficiency Limits

Formalization under standard Lean axioms of coarse-grained algorithmic entropy, Landauer energy
and power bounds for isolated systems, integral fluctuation and Markov concentration inequalities,
prefix-free Kolmogorov–Levin symmetry, parametric conditional Kraft–Chaitin and Levin kernel
coding theorems, and repaired extended algorithmic and structural adaptivity efficiency bounds.

## Main declarations

* `Papers.arxiv_2504_05328.algorithmicEntropy`,
  `Papers.arxiv_2504_05328.algorithmicEntropyOn`,
  `Papers.arxiv_2504_05328.algorithmicEntropy_sub_eq`,
  `Papers.arxiv_2504_05328.algorithmicEntropy_sub_of_eq`,
  `Papers.arxiv_2504_05328.algorithmicEntropyOn_listBool_approx`: coarse-grained algorithmic
  entropy on binary words and countable state spaces, exact entropy-change decompositions, and
  encoding invariance up to an additive constant.
* `Papers.arxiv_2504_05328.isolated_energy_bound_of_intelligence`,
  `Papers.arxiv_2504_05328.isolated_power_bound_of_intelligence`,
  `Papers.arxiv_2504_05328.isolated_wpi_bound_of_intelligence`: Landauer energy, power, and
  watts-per-intelligence lower bounds for isolated systems.
* `Papers.arxiv_2504_05328.prob_two_pow_neg_ge_inv_le`,
  `Papers.arxiv_2504_05328.prob_logb_lt_ge_one_sub`,
  `Papers.arxiv_2504_05328.discrete_jarzynski_crooks_fluctuation`,
  `Papers.arxiv_2504_05328.discrete_jarzynski_crooks_fluctuation_eq_one`,
  `Papers.arxiv_2504_05328.algorithmic_kraft_fluctuation`: measure-theoretic Markov concentration
  and discrete Jarzynski–Crooks and algorithmic Kraft fluctuation inequalities.
* `Papers.arxiv_2504_05328.prefixComplexity_sub_le_cond_sub_add_log2`,
  `Papers.arxiv_2504_05328.exists_prefixComplexityCond_le_of_computable_kraft`,
  `Papers.arxiv_2504_05328.exists_prefixComplexityCond_le_log2_kernel`: prefix-free
  Kolmogorov–Levin symmetry inequality, parametric conditional Kraft–Chaitin theorem, and
  conditional Levin coding theorem for computable sub-probability transition kernels.
* `Papers.arxiv_2504_05328.repaired_extended_algorithmic_efficiency_bound`,
  `Papers.arxiv_2504_05328.repaired_fluctuation_efficiency_bound`,
  `Papers.arxiv_2504_05328.repaired_structural_adaptivity_bound`,
  `Papers.arxiv_2504_05328.repaired_fluctuation_adaptivity_bound`: repaired deterministic and
  high-probability intelligence-per-watt and structural adaptivity efficiency upper bounds.

## Source correspondence

Formalizes Section 4 of `main.tex`
(`arXiv:2504.05328v2`):
* `\label{eqn:entropycoarse}` and Eq. (12): `algorithmicEntropy`, `algorithmicEntropyOn`,
  `algorithmicEntropy_sub_eq`, `algorithmicEntropy_sub_eq_add`, `algorithmicEntropy_sub_of_eq`.
* Eq. (13) and isolated Landauer bounds (lines 222–237):
  `isolated_energy_bound_of_intelligence`, `isolated_power_bound_of_intelligence`,
  `isolated_wpi_bound_of_intelligence`.
* Eq. (15) and Markov concentration (`\label{eqn:integralfluctuation}`, lines 262–284):
  `prob_two_pow_neg_ge_inv_le`, `prob_logb_lt_ge_one_sub`,
  `discrete_jarzynski_crooks_fluctuation`, `discrete_jarzynski_crooks_fluctuation_eq_one`,
  `algorithmic_kraft_fluctuation`.
* Algorithmic thermodynamics symmetry and coding estimates (lines 285–302):
  `prefixComplexity_sub_le_cond_sub_add_log2`,
  `exists_prefixComplexityCond_le_of_computable_kraft`,
  `exists_prefixComplexityCond_le_log2_kernel`.
* Repaired Theorem 2 (`\label{thm:AlgBoundExtended}`, Eq. 14) and Theorem 3
  (`\label{thm:AdaptExtended}`, Eq. 16): `repaired_extended_algorithmic_efficiency_bound`,
  `repaired_fluctuation_efficiency_bound`, `repaired_structural_adaptivity_bound`,
  `repaired_fluctuation_adaptivity_bound`.

## Formalization Notes

In `main.tex` (`arXiv:2504.05328v2`, Section 4):
1. In the unnumbered decomposition immediately following `\label{eqn:entropycoarse}` (lines
   213–220), $S_\pi(y) - S_\pi(x)$ is written as $(K(y) - K(x)) + [\log_2 \pi(x) - \log_2 \pi(y)]$,
   which has the opposite sign on the coarse-grained measure term; the exact identity is
   $(K(y) - K(x)) - [\log_2 \pi(x) - \log_2 \pi(y)] =
   (K(y) - K(x)) + [\log_2 \pi(y) - \log_2 \pi(x)]$.
2. In the proof of `\label{thm:AlgBoundExtended}` (line 303), the parenthetical remark
   $-\log(1/\delta) > 0$ reverses the sign of $\log(1/\delta)$ for $0 < \delta < 1$ (since
   $1/\delta > 1$ implies $\log_2(1/\delta) > 0$ and $\log_2 \delta = -\log_2(1/\delta) < 0$), and
   line 315 subsequently treats the subtracted constant as $+\log(1/\delta)$.
3. In `\label{thm:AlgBoundExtended}` (`\label{eq:NovelAlgBoundExtended}`, Eq. 14) and
   `\label{thm:AdaptExtended}` (`\label{eq:NovelAdaptExtended}`, Eq. 16), the stated upper bounds
   omit the Landauer/yield prefactors ($\alpha \tau / E_{\min}$ and $\alpha / E_{\min}$), additive
   coding and Kolmogorov–Levin symmetry constants, and nonnegativity truncation $\max(\cdot, 0)$;
   invert the time-interval factor in Eq. (14) ($1/\tau$ instead of $\tau$ in $I / P = \tau I / E$);
   include a dimensionally inconsistent $1/\tau$ factor in Eq. (16) for the energy ratio
   $\Delta I / \Delta E$; and add rather than subtract $\log(1/\delta)$ in the high-probability
   bound. The repaired statements are formalized in
   `repaired_extended_algorithmic_efficiency_bound`, `repaired_fluctuation_efficiency_bound`,
   `repaired_structural_adaptivity_bound`, and `repaired_fluctuation_adaptivity_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2504_05328

open scoped ENNReal

section CoarseGrainedEntropy

/-- Coarse-grained algorithmic entropy $S_\pi(x) = K(x) + \log_2 \pi(x)$ of a binary word
`x : List Bool` relative to a weight function `π : List Bool → ℝ`. -/
noncomputable def algorithmicEntropy (π : List Bool → ℝ) (x : List Bool) : ℝ :=
  (Computability.prefixComplexity x : ℝ) + Real.logb 2 (π x)

/-- Definitional characterization of `algorithmicEntropy`. -/
lemma algorithmicEntropy_def (π : List Bool → ℝ) (x : List Bool) :
    algorithmicEntropy π x = (Computability.prefixComplexity x : ℝ) + Real.logb 2 (π x) :=
  rfl

/-- Coarse-grained algorithmic entropy $S_\pi(x) = K(\mathrm{enc}(x)) + \log_2 \pi(x)$ on any
encodable state space `α` via the canonical dyadic word bijection
`Computability.binaryWordEquiv`. -/
noncomputable def algorithmicEntropyOn {α : Type*} [Encodable α] (π : α → ℝ) (x : α) : ℝ :=
  (Computability.prefixComplexity (Computability.binaryWordEquiv (Encodable.encode x)) : ℝ) +
    Real.logb 2 (π x)

/-- Definitional characterization of `algorithmicEntropyOn`. -/
lemma algorithmicEntropyOn_def {α : Type*} [Encodable α] (π : α → ℝ) (x : α) :
    algorithmicEntropyOn π x =
      (Computability.prefixComplexity (Computability.binaryWordEquiv (Encodable.encode x)) : ℝ) +
        Real.logb 2 (π x) :=
  rfl

/-- Exact decomposition of coarse-grained algorithmic entropy change into the description-complexity
increment and the coarse-grained measure log-ratio. -/
theorem algorithmicEntropy_sub_eq (π : List Bool → ℝ) (x y : List Bool) :
    algorithmicEntropy π y - algorithmicEntropy π x =
      ((Computability.prefixComplexity y : ℝ) - (Computability.prefixComplexity x : ℝ)) -
        (Real.logb 2 (π x) - Real.logb 2 (π y)) := by
  simp only [algorithmicEntropy_def]
  ring

/-- Additive form of the coarse-grained algorithmic entropy change decomposition. -/
theorem algorithmicEntropy_sub_eq_add (π : List Bool → ℝ) (x y : List Bool) :
    algorithmicEntropy π y - algorithmicEntropy π x =
      ((Computability.prefixComplexity y : ℝ) - (Computability.prefixComplexity x : ℝ)) +
        (Real.logb 2 (π y) - Real.logb 2 (π x)) := by
  simp only [algorithmicEntropy_def]
  ring

/-- For an isolated transition with equal coarse-grained weights `π x = π y`, the algorithmic
entropy change reduces to the prefix-free complexity difference `K(y) - K(x)`. -/
theorem algorithmicEntropy_sub_of_eq {π : List Bool → ℝ} {x y : List Bool} (h : π x = π y) :
    algorithmicEntropy π y - algorithmicEntropy π x =
      (Computability.prefixComplexity y : ℝ) - (Computability.prefixComplexity x : ℝ) := by
  rw [algorithmicEntropy_sub_eq, h, sub_self, sub_zero]

/-- Exact entropy-change decomposition for `algorithmicEntropyOn` on any encodable state space. -/
theorem algorithmicEntropyOn_sub_eq {α : Type*} [Encodable α] (π : α → ℝ) (x y : α) :
    algorithmicEntropyOn π y - algorithmicEntropyOn π x =
      ((Computability.prefixComplexity
          (Computability.binaryWordEquiv (Encodable.encode y)) : ℝ) -
        (Computability.prefixComplexity
          (Computability.binaryWordEquiv (Encodable.encode x)) : ℝ)) -
        (Real.logb 2 (π x) - Real.logb 2 (π y)) := by
  simp only [algorithmicEntropyOn_def]
  ring

/-- Isolated-transition specialization of `algorithmicEntropyOn` when `π x = π y`. -/
theorem algorithmicEntropyOn_sub_of_eq {α : Type*} [Encodable α] {π : α → ℝ} {x y : α}
    (h : π x = π y) :
    algorithmicEntropyOn π y - algorithmicEntropyOn π x =
      (Computability.prefixComplexity
          (Computability.binaryWordEquiv (Encodable.encode y)) : ℝ) -
        (Computability.prefixComplexity
          (Computability.binaryWordEquiv (Encodable.encode x)) : ℝ) := by
  rw [algorithmicEntropyOn_sub_eq, h, sub_self, sub_zero]

/-- On `List Bool`, `algorithmicEntropyOn` and `algorithmicEntropy` agree up to a uniform
additive constant independent of `π` and `x`. -/
theorem algorithmicEntropyOn_listBool_approx :
    ∃ c : ℕ, ∀ (π : List Bool → ℝ) (x : List Bool),
      |algorithmicEntropyOn π x - algorithmicEntropy π x| ≤ (c : ℝ) := by
  let f : List Bool → List Bool := fun x ↦ Computability.binaryWordEquiv (Encodable.encode x)
  have hf : Computable f :=
    Computability.computable_binaryWordEquiv.comp Computable.encode
  let g : List Bool → List Bool :=
    fun w ↦ (Encodable.decode (α := List Bool) (Computability.binaryWordEquiv.symm w)).getD []
  have hg : Computable g :=
    (Primrec.option_getD.comp
      (Primrec.decode.comp Computability.primrec_binaryWordEquiv_symm)
      (Primrec.const [])).to_comp
  obtain ⟨c₁, hc₁⟩ := Computability.prefixComplexity_map_le hf
  obtain ⟨c₂, hc₂⟩ := Computability.prefixComplexity_map_le hg
  refine ⟨max c₁ c₂, fun π x ↦ ?_⟩
  have h₁ : Computability.prefixComplexity (f x) ≤ Computability.prefixComplexity x + c₁ :=
    hc₁ x
  have hgf : g (f x) = x := by
    simp [g, f, Encodable.encodek]
  have h₂ : Computability.prefixComplexity x ≤ Computability.prefixComplexity (f x) + c₂ := by
    simpa [hgf] using hc₂ (f x)
  have h₁' : (Computability.prefixComplexity (f x) : ℝ) ≤
      (Computability.prefixComplexity x : ℝ) + ((max c₁ c₂ : ℕ) : ℝ) := by
    exact_mod_cast h₁.trans (Nat.add_le_add_left (le_max_left c₁ c₂) _)
  have h₂' : (Computability.prefixComplexity x : ℝ) ≤
      (Computability.prefixComplexity (f x) : ℝ) + ((max c₁ c₂ : ℕ) : ℝ) := by
    exact_mod_cast h₂.trans (Nat.add_le_add_left (le_max_right c₁ c₂) _)
  have hdiff : algorithmicEntropyOn π x - algorithmicEntropy π x =
      (Computability.prefixComplexity (f x) : ℝ) - (Computability.prefixComplexity x : ℝ) := by
    simp only [algorithmicEntropyOn_def, algorithmicEntropy_def, f]
    ring
  rw [hdiff, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Isolated-system Landauer energy lower bound in terms of intelligence `I` and yield `α`. -/
theorem isolated_energy_bound_of_intelligence {kB T α N I E : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hα : 0 < α)
    (hI : I ≤ α * N) (hE : (kB * T * Real.log 2) * N ≤ E) :
    (kB * T * Real.log 2) * (I / α) ≤ E := by
  have hc_pos : 0 < kB * T * Real.log 2 :=
    mul_pos (mul_pos hkB hT) (Real.log_pos one_lt_two)
  have hdiv : I / α ≤ N := (div_le_iff₀' hα).mpr hI
  exact (mul_le_mul_of_nonneg_left hdiv hc_pos.le).trans hE

/-- Isolated-system Landauer power lower bound `((kB * T * log 2) / (τ * α)) * I ≤ P`. -/
theorem isolated_power_bound_of_intelligence {kB T α τ N I E P : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hα : 0 < α) (hτ : 0 < τ)
    (hI : I ≤ α * N) (hE : (kB * T * Real.log 2) * N ≤ E) (hP : P = E / τ) :
    ((kB * T * Real.log 2) / (τ * α)) * I ≤ P := by
  have hEb := isolated_energy_bound_of_intelligence hkB hT hα hI hE
  have hdiv := div_le_div_of_nonneg_right hEb hτ.le
  have hα_ne : α ≠ 0 := hα.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have heq : ((kB * T * Real.log 2) * (I / α)) / τ = ((kB * T * Real.log 2) / (τ * α)) * I := by
    field_simp
  rw [hP, ← heq]
  exact hdiv

/-- Isolated-system Landauer watts-per-intelligence lower bound
`(kB * T * log 2) / (τ * α) ≤ P / I`. -/
theorem isolated_wpi_bound_of_intelligence {kB T α τ N I E P : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hα : 0 < α) (hτ : 0 < τ)
    (hI_pos : 0 < I) (hI : I ≤ α * N) (hE : (kB * T * Real.log 2) * N ≤ E) (hP : P = E / τ) :
    (kB * T * Real.log 2) / (τ * α) ≤ P / I := by
  have hPb := isolated_power_bound_of_intelligence hkB hT hα hτ hI hE hP
  exact (le_div_iff₀ hI_pos).mpr hPb

end CoarseGrainedEntropy

section FluctuationAndConcentration

private lemma logb_two_eq_neg_logb_one_div (δ : ℝ) :
    Real.logb 2 δ = -Real.logb 2 (1 / δ) := by
  rw [one_div, Real.logb_inv, neg_neg]

/-- Markov concentration inequality for the exponential fluctuation variable `2 ^ (-ΔK)`: if
`∫ ω, 2 ^ (-ΔK ω) ∂μ ≤ 1`, then `μ.real {ω | 2 ^ (-ΔK ω) ≥ 1 / δ} ≤ δ`. -/
theorem prob_two_pow_neg_ge_inv_le {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    (μ : MeasureTheory.Measure Ω) {ΔK : Ω → ℝ}
    (hint : MeasureTheory.Integrable (fun ω ↦ (2 : ℝ) ^ (-ΔK ω)) μ)
    (hfluct : ∫ ω, (2 : ℝ) ^ (-ΔK ω) ∂μ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (2 : ℝ) ^ (-ΔK ω) ≥ 1 / δ} ≤ δ := by
  have hnonneg : 0 ≤ᵐ[μ] fun ω ↦ (2 : ℝ) ^ (-ΔK ω) :=
    Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg zero_le_two (-ΔK ω)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hnonneg hint (1 / δ)
  have hle : (1 / δ) * μ.real {ω | (2 : ℝ) ^ (-ΔK ω) ≥ 1 / δ} ≤ 1 := hmarkov.trans hfluct
  have hmul := mul_le_mul_of_nonneg_left hle hδ.le
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hcancel : δ * ((1 / δ) * μ.real {ω | (2 : ℝ) ^ (-ΔK ω) ≥ 1 / δ}) =
      μ.real {ω | (2 : ℝ) ^ (-ΔK ω) ≥ 1 / δ} := by
    field_simp
  linarith [hmul, hcancel]

/-- High-probability lower bound `1 - δ ≤ μ.real {ω | Real.logb 2 δ < ΔK ω}` (equivalently
`Real.logb 2 δ = -Real.logb 2 (1 / δ) < ΔK ω`) deduced from the integral fluctuation bound. -/
theorem prob_logb_lt_ge_one_sub {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] {ΔK : Ω → ℝ}
    (hint : MeasureTheory.Integrable (fun ω ↦ (2 : ℝ) ^ (-ΔK ω)) μ)
    (hfluct : ∫ ω, (2 : ℝ) ^ (-ΔK ω) ∂μ ≤ 1) {δ : ℝ} (hδ₀ : 0 < δ) :
    1 - δ ≤ μ.real {ω | Real.logb 2 δ < ΔK ω} := by
  let S : Set Ω := {ω | 1 / δ ≤ (2 : ℝ) ^ (-ΔK ω)}
  have hnull : MeasureTheory.NullMeasurableSet S μ :=
    hint.aemeasurable.nullMeasurable measurableSet_Ici
  have hcompl_eq : Sᶜ = {ω | Real.logb 2 δ < ΔK ω} := by
    ext ω
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have hpow : (2 : ℝ) ^ Real.logb 2 (1 / δ) = 1 / δ :=
      Real.rpow_logb zero_lt_two one_lt_two.ne' (one_div_pos.mpr hδ₀)
    rw [← hpow, Real.rpow_lt_rpow_left_iff one_lt_two, logb_two_eq_neg_logb_one_div δ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hcompl_meas : μ.real Sᶜ = 1 - μ.real S :=
    MeasureTheory.probReal_compl_eq_one_sub₀ hnull
  have hS_le : μ.real S ≤ δ := prob_two_pow_neg_ge_inv_le μ hint hfluct hδ₀
  rw [← hcompl_eq, hcompl_meas]
  linarith

private lemma two_rpow_neg_logb_eq_inv {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (-Real.logb 2 r) = r⁻¹ := by
  rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' hr]

private lemma summable_and_tsum_prod_kernel {q : List Bool → ℝ} {Trev : List Bool → List Bool → ℝ}
    (hq_pos : ∀ y, 0 < q y) (hq_sum : Summable q)
    (hTrev_pos : ∀ y x, 0 < Trev y x) (hTrev_sum : ∀ y, Summable (Trev y))
    (hTrev_le : ∀ y, ∑' x, Trev y x ≤ 1) :
    Summable (fun y ↦ q y * ∑' x, Trev y x) ∧
      (∑' x, ∑' y, q y * Trev y x) = ∑' y, q y * (∑' x, Trev y x) := by
  have hrow_sum : ∀ y, Summable (fun x ↦ q y * Trev y x) := fun y ↦ (hTrev_sum y).mul_left (q y)
  have hrow_tsum : ∀ y, (∑' x, q y * Trev y x) = q y * (∑' x, Trev y x) :=
    fun y ↦ tsum_mul_left
  have houter_sum : Summable (fun y ↦ ∑' x, q y * Trev y x) := by
    refine Summable.of_nonneg_of_le (fun y ↦ tsum_nonneg fun x ↦ mul_nonneg (hq_pos y).le
      (hTrev_pos y x).le) (fun y ↦ ?_) hq_sum
    rw [hrow_tsum y]
    calc q y * (∑' x, Trev y x) ≤ q y * 1 := mul_le_mul_of_nonneg_left (hTrev_le y) (hq_pos y).le
      _ = q y := mul_one (q y)
  have houter_mul : Summable (fun y ↦ q y * ∑' x, Trev y x) :=
    houter_sum.congr hrow_tsum
  have hprod : Summable (fun xy : List Bool × List Bool ↦ q xy.1 * Trev xy.1 xy.2) :=
    (summable_prod_of_nonneg (fun xy ↦ mul_nonneg (hq_pos xy.1).le
      (hTrev_pos xy.1 xy.2).le)).mpr ⟨hrow_sum, houter_sum⟩
  have hprod_swap : Summable (fun xy : List Bool × List Bool ↦ q xy.2 * Trev xy.2 xy.1) :=
    (Equiv.prodComm (List Bool) (List Bool)).summable_iff.mpr hprod
  have hcol_sum : ∀ x, Summable (fun y ↦ q y * Trev y x) := fun x ↦
    hprod_swap.prod_factor x
  have hcomm : (∑' x, ∑' y, q y * Trev y x) = ∑' y, ∑' x, q y * Trev y x :=
    hprod.tsum_comm' (f := fun y x ↦ q y * Trev y x) hrow_sum hcol_sum
  exact ⟨houter_mul, hcomm.trans (tsum_congr hrow_tsum)⟩

/-- Discrete Jarzynski–Crooks integral fluctuation inequality for forward and reverse Markov
kernels on `List Bool`: with `σ(x, y) = log₂((p(x) T(x, y)) / (q(y) Trev(y, x)))`, the forward
path distribution is summable with total mass `1`,
`(2 : ℝ) ^ (-σ x y) = (q y * Trev y x) / (p x * T x y)`, and
`∑' x, ∑' y, (p x * T x y) * 2 ^ (-σ x y) ≤ 1`. -/
theorem discrete_jarzynski_crooks_fluctuation
    {p : List Bool → ℝ} {T : List Bool → List Bool → ℝ}
    {q : List Bool → ℝ} {Trev : List Bool → List Bool → ℝ}
    (hp_pos : ∀ x, 0 < p x) (hp_sum : Summable p) (hp_one : ∑' x, p x = 1)
    (hT_pos : ∀ x y, 0 < T x y) (hT_sum : ∀ x, Summable (T x)) (hT_one : ∀ x, ∑' y, T x y = 1)
    (hq_pos : ∀ y, 0 < q y) (hq_sum : Summable q) (hq_le : ∑' y, q y ≤ 1)
    (hTrev_pos : ∀ y x, 0 < Trev y x) (hTrev_sum : ∀ y, Summable (Trev y))
    (hTrev_le : ∀ y, ∑' x, Trev y x ≤ 1) :
    let σ := fun x y ↦ Real.logb 2 ((p x * T x y) / (q y * Trev y x))
    Summable (fun xy : List Bool × List Bool ↦ p xy.1 * T xy.1 xy.2) ∧
      (∑' x, ∑' y, p x * T x y = 1) ∧
      (∀ x y, (2 : ℝ) ^ (-σ x y) = (q y * Trev y x) / (p x * T x y)) ∧
      (∀ x, ∑' y, T x y * (2 : ℝ) ^ (-σ x y) = (∑' y, q y * Trev y x) / p x) ∧
      (∑' x, ∑' y, (p x * T x y) * (2 : ℝ) ^ (-σ x y) ≤ 1) := by
  dsimp only
  have hfwd_sum : Summable (fun xy : List Bool × List Bool ↦ p xy.1 * T xy.1 xy.2) := by
    refine (summable_prod_of_nonneg (fun xy ↦ mul_nonneg (hp_pos xy.1).le
      (hT_pos xy.1 xy.2).le)).mpr ⟨fun x ↦ (hT_sum x).mul_left (p x), ?_⟩
    simpa [tsum_mul_left, hT_one] using hp_sum
  have hfwd : ∑' x, ∑' y, p x * T x y = 1 := by
    simp_rw [tsum_mul_left, hT_one, mul_one, hp_one]
  have hpt : ∀ x y,
      (2 : ℝ) ^ (-Real.logb 2 ((p x * T x y) / (q y * Trev y x))) =
        (q y * Trev y x) / (p x * T x y) := by
    intro x y
    have hnum : 0 < p x * T x y := mul_pos (hp_pos x) (hT_pos x y)
    have hden : 0 < q y * Trev y x := mul_pos (hq_pos y) (hTrev_pos y x)
    rw [two_rpow_neg_logb_eq_inv (div_pos hnum hden), inv_div]
  have hcond : ∀ x,
      (∑' y, T x y * (2 : ℝ) ^ (-Real.logb 2 ((p x * T x y) / (q y * Trev y x)))) =
        (∑' y, q y * Trev y x) / p x := by
    intro x
    have hterm : ∀ y,
        T x y * (2 : ℝ) ^ (-Real.logb 2 ((p x * T x y) / (q y * Trev y x))) =
          (q y * Trev y x) * (p x)⁻¹ := by
      intro y
      rw [hpt x y]
      have hp_ne : p x ≠ 0 := (hp_pos x).ne'
      have hT_ne : T x y ≠ 0 := (hT_pos x y).ne'
      field_simp
    simp_rw [hterm, tsum_mul_right, div_eq_mul_inv]
  have hprod_term : ∀ x y,
      (p x * T x y) * (2 : ℝ) ^ (-Real.logb 2 ((p x * T x y) / (q y * Trev y x))) =
        q y * Trev y x := by
    intro x y
    rw [hpt x y]
    have hne : p x * T x y ≠ 0 := (mul_pos (hp_pos x) (hT_pos x y)).ne'
    exact mul_div_cancel₀ _ hne
  obtain ⟨houter_mul, hcomm⟩ :=
    summable_and_tsum_prod_kernel hq_pos hq_sum hTrev_pos hTrev_sum hTrev_le
  have hle : (∑' x, ∑' y, (p x * T x y) *
      (2 : ℝ) ^ (-Real.logb 2 ((p x * T x y) / (q y * Trev y x)))) ≤ 1 := by
    simp_rw [hprod_term]
    rw [hcomm]
    calc ∑' y, q y * (∑' x, Trev y x)
        ≤ ∑' y, q y * 1 := houter_mul.tsum_le_tsum
          (fun y ↦ mul_le_mul_of_nonneg_left (hTrev_le y) (hq_pos y).le) (hq_sum.mul_right 1)
      _ = ∑' y, q y := by simp
      _ ≤ 1 := hq_le
  exact ⟨hfwd_sum, hfwd, hpt, hcond, hle⟩

/-- Exact equality `= 1` in the discrete Jarzynski–Crooks integral fluctuation theorem when both
the reverse distribution `q` and reverse kernel `Trev` are normalized to `1`. -/
theorem discrete_jarzynski_crooks_fluctuation_eq_one
    {p : List Bool → ℝ} {T : List Bool → List Bool → ℝ}
    {q : List Bool → ℝ} {Trev : List Bool → List Bool → ℝ}
    (hp_pos : ∀ x, 0 < p x) (hp_sum : Summable p) (hp_one : ∑' x, p x = 1)
    (hT_pos : ∀ x y, 0 < T x y) (hT_sum : ∀ x, Summable (T x)) (hT_one : ∀ x, ∑' y, T x y = 1)
    (hq_pos : ∀ y, 0 < q y) (hq_sum : Summable q) (hq_one : ∑' y, q y = 1)
    (hTrev_pos : ∀ y x, 0 < Trev y x) (hTrev_sum : ∀ y, Summable (Trev y))
    (hTrev_one : ∀ y, ∑' x, Trev y x = 1) :
    ∑' x, ∑' y,
      (p x * T x y) * (2 : ℝ) ^ (-Real.logb 2 ((p x * T x y) / (q y * Trev y x))) = 1 := by
  have h := discrete_jarzynski_crooks_fluctuation hp_pos hp_sum hp_one hT_pos hT_sum hT_one
    hq_pos hq_sum hq_one.le hTrev_pos hTrev_sum (fun y ↦ (hTrev_one y).le)
  have hprod_term : ∀ x y,
      (p x * T x y) * (2 : ℝ) ^ (-Real.logb 2 ((p x * T x y) / (q y * Trev y x))) =
        q y * Trev y x := by
    intro x y
    rw [h.2.2.1 x y]
    exact mul_div_cancel₀ _ (mul_pos (hp_pos x) (hT_pos x y)).ne'
  obtain ⟨_, hcomm⟩ := summable_and_tsum_prod_kernel hq_pos hq_sum hTrev_pos hTrev_sum
    (fun y ↦ (hTrev_one y).le)
  simp_rw [hprod_term]
  rw [hcomm]
  simp_rw [hTrev_one, mul_one, hq_one]

/-- Algorithmic Kraft fluctuation bound: for any positive transition weights `T : List Bool → ℝ`
and fixed initial state `x`, setting `σ_alg y = K(y | x) + log₂ T(y)` yields
`T y * 2 ^ (-σ_alg y) = 2⁻¹ ^ K(y | x)`, which is summable with total sum at most `1`. -/
theorem algorithmic_kraft_fluctuation {T : List Bool → ℝ} (hT_pos : ∀ y, 0 < T y)
    (x : List Bool) :
    let σ_alg := fun y ↦ (Computability.prefixComplexityCond y x : ℝ) + Real.logb 2 (T y)
    Summable (fun y ↦ T y * (2 : ℝ) ^ (-σ_alg y)) ∧
      ∑' y, T y * (2 : ℝ) ^ (-σ_alg y) ≤ 1 := by
  dsimp only
  have hterm : ∀ y : List Bool,
      T y * (2 : ℝ) ^ (-((Computability.prefixComplexityCond y x : ℝ) + Real.logb 2 (T y))) =
        (2 : ℝ)⁻¹ ^ Computability.prefixComplexityCond y x := by
    intro y
    rw [neg_add, Real.rpow_add zero_lt_two, Real.rpow_neg zero_le_two, Real.rpow_natCast,
      inv_pow, two_rpow_neg_logb_eq_inv (hT_pos y), ← mul_assoc,
      mul_comm (T y) (((2 : ℝ) ^ Computability.prefixComplexityCond y x)⁻¹),
      mul_assoc, mul_inv_cancel₀ (hT_pos y).ne', mul_one]
  simp_rw [hterm]
  exact ⟨Computability.summable_two_inv_pow_prefixComplexityCond x,
    Computability.tsum_real_two_inv_pow_prefixComplexityCond_le_one x⟩

end FluctuationAndConcentration

section SymmetryAndConditionalKraft

private lemma nat_log2_le_of_le_mul_add {u k M b : ℕ} (hM : 1 ≤ M) (hu : u ≤ k * M + b) :
    Nat.log2 u ≤ Nat.log2 M + (Nat.log2 (k + b) + 1) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have h1 : k + b < 2 ^ (Nat.log2 (k + b) + 1) := Nat.lt_log2_self
    have h2 : M < 2 ^ (Nat.log2 M + 1) := Nat.lt_log2_self
    have h3 : u ≤ (k + b) * M := by nlinarith
    have h4 : (k + b) * M < 2 ^ (Nat.log2 M + (Nat.log2 (k + b) + 1) + 1) := by
      rw [show Nat.log2 M + (Nat.log2 (k + b) + 1) + 1 =
        (Nat.log2 (k + b) + 1) + (Nat.log2 M + 1) by omega, Nat.pow_add]
      exact Nat.mul_lt_mul'' h1 h2
    exact Nat.le_of_lt_succ ((Nat.log2_lt hu0).mpr (h3.trans_lt h4))

/-- Prefix-free Kolmogorov–Levin symmetry inequality: there exist universal constants `C₁ C₀ : ℕ`
such that `K(y) - K(x) ≤ K(y | x) - K(x | y) + C₁ * ⌊log₂(K(x) + K(y) + 2)⌋ + C₀` for all binary
words `x` and `y`. -/
theorem prefixComplexity_sub_le_cond_sub_add_log2 :
    ∃ C₁ C₀ : ℕ, ∀ x y : List Bool,
      (Computability.prefixComplexity y : ℤ) - (Computability.prefixComplexity x : ℤ) ≤
        (Computability.prefixComplexityCond y x : ℤ) -
          (Computability.prefixComplexityCond x y : ℤ) +
          (C₁ : ℤ) *
            (Nat.log2
              (Computability.prefixComplexity x + Computability.prefixComplexity y + 2) : ℤ) +
          (C₀ : ℤ) := by
  obtain ⟨k₁, k₀, hkl⟩ := Computability.abs_plainComplexityPair_sub_add_le_log2
  obtain ⟨cs, hcs⟩ := Computability.plainComplexityPair_comm_le
  obtain ⟨cpair, hcpair⟩ := Computability.plainComplexityPair_le_add_two_log2
  obtain ⟨c₁, hc₁⟩ := Computability.prefixComplexity_le_plainComplexity_add_prefixComplexityNat
  obtain ⟨c₂, hc₂⟩ := Computability.prefixComplexityCond_le_plainComplexityCond_add
  obtain ⟨c₃, hc₃⟩ := Computability.prefixComplexityNat_le_two_log
  obtain ⟨c₄, hc₄⟩ := Computability.prefixComplexityCond_le_prefixComplexity
  obtain ⟨c₅, hc₅⟩ := Computability.plainComplexityCond_le_plainComplexity
  obtain ⟨c₆, hc₆⟩ := Computability.plainComplexity_le_prefixComplexity
  obtain ⟨c₇, hc₇⟩ := Computability.plainComplexityCond_le_prefixComplexityCond
  let b_cy := c₆
  let b_cxy := c₅ + c₆
  let b_pair := 4 * c₆ + c₅ + cpair + 2
  let b_pair_yx := b_pair + cs
  let r_cy := Nat.log2 (1 + b_cy) + 1
  let r_cxy := Nat.log2 (1 + b_cxy) + 1
  let r_pair := Nat.log2 (3 + b_pair) + 1
  let r_pair_yx := Nat.log2 (3 + b_pair_yx) + 1
  refine ⟨4 + 2 * k₁,
    c₁ + c₂ + 2 * c₃ + c₄ + c₆ + c₇ + 2 * k₀ + cs +
      2 * r_cy + 2 * r_cxy + k₁ * r_pair + k₁ * r_pair_yx,
    fun x y ↦ ?_⟩
  let M := Computability.prefixComplexity x + Computability.prefixComplexity y + 2
  have hM : 1 ≤ M := by omega
  have hCy_ub : Computability.plainComplexity y ≤ 1 * M + b_cy := by
    have := hc₆ y
    omega
  have hCxy_ub : Computability.plainComplexityCond x y ≤ 1 * M + b_cxy := by
    have := hc₅ x y
    have := hc₆ x
    omega
  have hPair_ub : Computability.plainComplexityPair x y + 2 ≤ 3 * M + b_pair := by
    have h1 := hcpair x y
    have h2 := hc₅ y x
    have h3 := hc₆ x
    have h4 := hc₆ y
    have hlog_le :
        Nat.log2 (Computability.plainComplexity x) ≤ Computability.plainComplexity x := by
      rcases eq_or_ne (Computability.plainComplexity x) 0 with hz | hnz
      · simp [hz]
      · exact Nat.lt_two_pow_self.le.trans (Nat.log2_self_le hnz)
    dsimp only [M, b_pair]
    omega
  have hPair_yx_ub : Computability.plainComplexityPair y x + 2 ≤ 3 * M + b_pair_yx := by
    have := hcs y x
    omega
  have hlog_Cy : Nat.log2 (Computability.plainComplexity y) ≤ Nat.log2 M + r_cy :=
    nat_log2_le_of_le_mul_add hM hCy_ub
  have hlog_Cxy : Nat.log2 (Computability.plainComplexityCond x y) ≤ Nat.log2 M + r_cxy :=
    nat_log2_le_of_le_mul_add hM hCxy_ub
  have hlog_Pair : Nat.log2 (Computability.plainComplexityPair x y + 2) ≤ Nat.log2 M + r_pair :=
    nat_log2_le_of_le_mul_add hM hPair_ub
  have hlog_Pair_yx :
      Nat.log2 (Computability.plainComplexityPair y x + 2) ≤ Nat.log2 M + r_pair_yx :=
    nat_log2_le_of_le_mul_add hM hPair_yx_ub
  have hKy : Computability.prefixComplexity y ≤
      Computability.plainComplexity y +
        2 * Nat.log2 (Computability.plainComplexity y) + c₁ + c₃ := by
    have := hc₁ y
    have := hc₃ (Computability.plainComplexity y)
    omega
  have hKxy : Computability.prefixComplexityCond x y ≤
      Computability.plainComplexityCond x y +
        2 * Nat.log2 (Computability.plainComplexityCond x y) + c₂ + c₃ + c₄ := by
    have h1 := hc₂ x y
    have h2 : Computability.prefixComplexityNatCond (Computability.plainComplexityCond x y) y ≤
        Computability.prefixComplexityNat (Computability.plainComplexityCond x y) + c₄ :=
      hc₄ _ y
    have h3 := hc₃ (Computability.plainComplexityCond x y)
    omega
  have hCx : Computability.plainComplexity x ≤ Computability.prefixComplexity x + c₆ := hc₆ x
  have hCyx : Computability.plainComplexityCond y x ≤
      Computability.prefixComplexityCond y x + c₇ := hc₇ y x
  have hkl_xy := (abs_le.mp (hkl x y)).2
  have hkl_yx := (abs_le.mp (hkl y x)).1
  have hcs_yx : (Computability.plainComplexityPair y x : ℤ) ≤
      (Computability.plainComplexityPair x y : ℤ) + (cs : ℤ) := by
    exact_mod_cast hcs y x
  have hmul_xy : (k₁ : ℤ) * (Nat.log2 (Computability.plainComplexityPair x y + 2) : ℤ) ≤
      (k₁ : ℤ) * ((Nat.log2 M : ℤ) + (r_pair : ℤ)) := by
    have hcast : (Nat.log2 (Computability.plainComplexityPair x y + 2) : ℤ) ≤
        (Nat.log2 M : ℤ) + (r_pair : ℤ) := by exact_mod_cast hlog_Pair
    nlinarith
  have hmul_yx : (k₁ : ℤ) * (Nat.log2 (Computability.plainComplexityPair y x + 2) : ℤ) ≤
      (k₁ : ℤ) * ((Nat.log2 M : ℤ) + (r_pair_yx : ℤ)) := by
    have hcast : (Nat.log2 (Computability.plainComplexityPair y x + 2) : ℤ) ≤
        (Nat.log2 M : ℤ) + (r_pair_yx : ℤ) := by exact_mod_cast hlog_Pair_yx
    nlinarith
  have hKy' : (Computability.prefixComplexity y : ℤ) ≤
      (Computability.plainComplexity y : ℤ) + 2 * ((Nat.log2 M : ℤ) + (r_cy : ℤ)) +
        (c₁ : ℤ) + (c₃ : ℤ) := by
    exact_mod_cast show Computability.prefixComplexity y ≤
      Computability.plainComplexity y + 2 * (Nat.log2 M + r_cy) + c₁ + c₃ by omega
  have hKxy' : (Computability.prefixComplexityCond x y : ℤ) ≤
      (Computability.plainComplexityCond x y : ℤ) + 2 * ((Nat.log2 M : ℤ) + (r_cxy : ℤ)) +
        (c₂ : ℤ) + (c₃ : ℤ) + (c₄ : ℤ) := by
    exact_mod_cast show Computability.prefixComplexityCond x y ≤
      Computability.plainComplexityCond x y + 2 * (Nat.log2 M + r_cxy) + c₂ + c₃ + c₄ by omega
  have hCx' : (Computability.plainComplexity x : ℤ) ≤
      (Computability.prefixComplexity x : ℤ) + (c₆ : ℤ) := by exact_mod_cast hCx
  have hCyx' : (Computability.plainComplexityCond y x : ℤ) ≤
      (Computability.prefixComplexityCond y x : ℤ) + (c₇ : ℤ) := by exact_mod_cast hCyx
  dsimp only [M, b_cy, b_cxy, b_pair, b_pair_yx, r_cy, r_cxy, r_pair, r_pair_yx] at *
  push_cast at *
  simp only [mul_add, add_mul, mul_assoc] at hmul_xy hmul_yx hKy' hKxy' ⊢
  linarith

private def reqLengths (req : List Bool → ℕ → ℕ × List Bool) (x : List Bool) (N : ℕ) : List ℕ :=
  (List.range N).map (fun k ↦ (req x k).1)

private lemma reqLengths_succ (req : List Bool → ℕ → ℕ × List Bool) (x : List Bool) (N : ℕ) :
    reqLengths req x (N + 1) = reqLengths req x N ++ [(req x N).1] := by
  simp [reqLengths, List.range_succ]

private lemma computable_reqLengths {req : List Bool → ℕ → ℕ × List Bool}
    (hreq : Computable (Function.uncurry req)) :
    Computable₂ (reqLengths req) := by
  have hstep : Computable₂ (fun (p : List Bool × ℕ) (nacc : ℕ × List ℕ) ↦
      nacc.2 ++ [(Function.uncurry req (p.1, nacc.1)).1]) :=
    Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp (hreq.comp
        ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd))))
  have hrec := Computable.nat_rec Computable.snd (Computable.const ([] : List ℕ)) hstep
  refine Computable₂.mk (hrec.of_eq fun p ↦ ?_)
  dsimp only
  induction p.2 with
  | zero => rfl
  | succ N ih =>
    rw [reqLengths_succ, ← ih]
    rfl

private lemma isSome_kcAllocList_reqLengths {req : List Bool → ℕ → ℕ × List Bool}
    (hkraft : ∀ x : List Bool, (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (req x k).1) ≤ 1)
    (x : List Bool) (N : ℕ) :
    (Computability.kcAllocList (reqLengths req x N)).isSome = true := by
  refine Computability.isSome_kcAllocList_of_sum_le_one ?_
  have hsum_eq :
      ((reqLengths req x N).map (fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d)).sum =
        ∑ k ∈ Finset.range N, (2 : ℝ≥0∞)⁻¹ ^ (req x k).1 := by
    rw [reqLengths, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rfl
  rw [hsum_eq]
  exact (sum_le_tsum (Finset.range N)).trans (hkraft x)

private def kcParamCode (req : List Bool → ℕ → ℕ × List Bool) (x : List Bool) (k : ℕ) :
    Option (List Bool) :=
  (Computability.kcAllocList (reqLengths req x (k + 1))).bind fun af ↦ af.1[k]?

private lemma computable_kcParamCode {req : List Bool → ℕ → ℕ × List Bool}
    (hreq : Computable (Function.uncurry req)) :
    Computable₂ (kcParamCode req) := by
  have hlen : Computable (fun p : List Bool × ℕ ↦ reqLengths req p.1 (p.2 + 1)) :=
    (computable_reqLengths hreq).comp Computable.fst (Computable.succ.comp Computable.snd)
  have halloc := Computability.primrec_kcAllocList.to_comp.comp hlen
  refine Computable₂.mk ((Computable.option_bind halloc
    (Computable.list_getElem?.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.fst)).to₂).of_eq fun p ↦ ?_)
  rfl

private lemma kcParamCode_spec {req : List Bool → ℕ → ℕ × List Bool}
    (hkraft : ∀ x : List Bool, (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (req x k).1) ≤ 1)
    (x : List Bool) (k : ℕ) :
    ∃ (alloc free : List (List Bool)) (hk : k < alloc.length),
      Computability.kcAllocList (reqLengths req x (k + 1)) = some (alloc, free) ∧
        kcParamCode req x k = some (alloc[k]'hk) ∧
        (alloc[k]'hk).length = (req x k).1 := by
  rcases Option.isSome_iff_exists.mp (isSome_kcAllocList_reqLengths hkraft x (k + 1)) with
    ⟨⟨alloc, free⟩, halloc⟩
  have hds_len : (reqLengths req x (k + 1)).length = k + 1 := by simp [reqLengths]
  have hk_ds : k < (reqLengths req x (k + 1)).length := by omega
  have hk_alloc : k < alloc.length := by
    rw [Computability.length_fst_of_kcAllocList_eq_some halloc]
    exact hk_ds
  have hget_len : (alloc[k]'hk_alloc).length = (req x k).1 := by
    have h := Computability.getElem_length_of_kcAllocList_eq_some halloc k hk_ds
    simpa [reqLengths] using h
  refine ⟨alloc, free, hk_alloc, halloc, ?_, hget_len⟩
  simp [kcParamCode, halloc, List.getElem?_eq_getElem hk_alloc]

private lemma kcParamCode_unique_and_prefixFree {req : List Bool → ℕ → ℕ × List Bool}
    (hkraft : ∀ x : List Bool, (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (req x k).1) ≤ 1)
    {x : List Bool} {k₁ k₂ : ℕ} {p₁ p₂ : List Bool}
    (h₁ : kcParamCode req x k₁ = some p₁) (h₂ : kcParamCode req x k₂ = some p₂) :
    (p₁ <+: p₂ → p₁ = p₂) ∧ (p₁ = p₂ → k₁ = k₂) := by
  let N := max k₁ k₂ + 1
  rcases Option.isSome_iff_exists.mp (isSome_kcAllocList_reqLengths hkraft x N) with
    ⟨⟨allocN, freeN⟩, hallocN⟩
  have h_in_N : ∀ {k : ℕ} {p : List Bool}, k < N → kcParamCode req x k = some p →
      ∃ hk : k < allocN.length, allocN[k]'hk = p := by
    intro k p hkN hkp
    rcases kcParamCode_spec hkraft x k with ⟨alloc, free, hk, halloc, hsome, _⟩
    have hp_eq : alloc[k]'hk = p := Option.some.inj (hsome.symm.trans hkp)
    have hsplit : reqLengths req x N =
        reqLengths req x (k + 1) ++
          (List.range (N - (k + 1))).map (fun j ↦ (req x (k + 1 + j)).1) := by
      have hN_eq : (k + 1) + (N - (k + 1)) = N := by omega
      calc reqLengths req x N
          = (List.range ((k + 1) + (N - (k + 1)))).map (fun j ↦ (req x j).1) := by
            rw [hN_eq]; rfl
        _ = reqLengths req x (k + 1) ++
              (List.range (N - (k + 1))).map (fun j ↦ (req x (k + 1 + j)).1) := by
            rw [List.range_add, List.map_append, List.map_map]; rfl
    have hallocN' :
        Computability.kcAllocList (reqLengths req x (k + 1) ++
          (List.range (N - (k + 1))).map (fun j ↦ (req x (k + 1 + j)).1)) =
            some (allocN, freeN) := by
      rwa [← hsplit]
    rcases Computability.prefix_of_kcAllocList_append hallocN' halloc with ⟨tail, htail⟩
    have hkN' : k < allocN.length := by rw [← htail, List.length_append]; omega
    refine ⟨hkN', ?_⟩
    rw [← hp_eq]
    simpa [← htail] using List.getElem_append_left (bs := tail) hk
  rcases h_in_N (by omega) h₁ with ⟨hk₁, rfl⟩
  rcases h_in_N (by omega) h₂ with ⟨hk₂, rfl⟩
  refine ⟨fun hpref ↦ ?_, fun heq ↦ ?_⟩
  · exact Computability.isPrefixFree_fst_of_kcAllocList_eq_some hallocN
      _ (List.getElem_mem hk₁) _ (List.getElem_mem hk₂) hpref
  · exact (Computability.nodup_fst_of_kcAllocList_eq_some hallocN).getElem_inj_iff.mp heq

/-- Parametric conditional Kraft–Chaitin theorem: for any total computable request family
`req : List Bool → ℕ → ℕ × List Bool` whose Kraft weight sum is at most `1` for every auxiliary
input `x`, there exists a uniform constant `c : ℕ` such that
`prefixComplexityCond (req x k).2 x ≤ (req x k).1 + c` for all `x` and `k`. -/
theorem exists_prefixComplexityCond_le_of_computable_kraft
    {req : List Bool → ℕ → ℕ × List Bool}
    (hreq : Computable (Function.uncurry req))
    (hkraft : ∀ x : List Bool, (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (req x k).1) ≤ 1) :
    ∃ c : ℕ, ∀ x : List Bool, ∀ k : ℕ,
      Computability.prefixComplexityCond (req x k).2 x ≤ (req x k).1 + c := by
  let stage (px : List Bool × List Bool) (k : ℕ) : Option ℕ :=
    if kcParamCode req px.2 k = some px.1 then some k else none
  have hstage : Computable₂ stage := by
    have hcode : Computable (fun q : (List Bool × List Bool) × ℕ ↦ kcParamCode req q.1.2 q.2) :=
      (computable_kcParamCode hreq).comp
        (Computable.snd.comp (Computable.fst :
          Computable (fun q : (List Bool × List Bool) × ℕ ↦ q.1)))
        Computable.snd
    have hcond : Computable (fun q : (List Bool × List Bool) × ℕ ↦
        decide (kcParamCode req q.1.2 q.2 = some q.1.1)) :=
      Primrec.eq.decide.to_comp.comp hcode
        (Primrec.option_some.to_comp.comp (Computable.fst.comp Computable.fst))
    exact Computable₂.mk ((Computable.cond hcond
      (Primrec.option_some.to_comp.comp Computable.snd)
      (Computable.const none)).of_eq fun q ↦ by
        dsimp only [stage]
        by_cases h : kcParamCode req q.1.2 q.2 = some q.1.1 <;> simp [h])
  let M : List Bool → List Bool →. List Bool :=
    fun p x ↦ (Nat.rfindOpt (stage (p, x))).map (fun k ↦ (req x k).2)
  have hM_plain : Computability.IsPlainMachine M :=
    Computability.isPlainMachine_iff.mpr
      (Partrec.map (Partrec.rfindOpt hstage.partrec₂)
        (Computable.snd.comp (hreq.comp
          ((Computable.snd.comp Computable.fst).pair Computable.snd))).to₂)
  have hM_pf : Computability.IsPrefixFreeMachine M := by
    refine Computability.isPrefixFreeMachine_iff.mpr ⟨hM_plain, fun x p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
    rcases Part.dom_iff_mem.mp hp₁ with ⟨y₁, hy₁⟩
    rcases Part.dom_iff_mem.mp hp₂ with ⟨y₂, hy₂⟩
    simp only [Part.mem_map_iff] at hy₁ hy₂
    rcases hy₁ with ⟨k₁, hk₁_mem, _⟩
    rcases hy₂ with ⟨k₂, hk₂_mem, _⟩
    rcases Nat.rfindOpt_spec hk₁_mem with ⟨u₁, hk₁⟩
    rcases Nat.rfindOpt_spec hk₂_mem with ⟨u₂, hk₂⟩
    simp only [stage, Option.mem_def] at hk₁ hk₂
    split_ifs at hk₁ with hc₁
    split_ifs at hk₂ with hc₂
    exact (kcParamCode_unique_and_prefixFree hkraft hc₁ hc₂).1 hpref
  obtain ⟨c, hc⟩ := Computability.prefixComplexityCond_le_of_isPrefixFreeMachine hM_pf
  refine ⟨c, fun x k ↦ ?_⟩
  rcases kcParamCode_spec hkraft x k with ⟨alloc, free, hk_lt, _, hsome, hlen⟩
  let p := alloc[k]'hk_lt
  have hdom : (Nat.rfindOpt (stage (p, x))).Dom :=
    Nat.rfindOpt_dom.mpr ⟨k, k, by simp [stage, hsome, p]⟩
  obtain ⟨k', hk'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  simp only [stage, Option.mem_def] at hk'
  split_ifs at hk' with hc'
  have hk_eq : k' = k := (kcParamCode_unique_and_prefixFree hkraft hc' hsome).2 rfl
  have hk_mem : k ∈ Nat.rfindOpt (stage (p, x)) := by
    have hmem := Part.get_mem hdom
    have heq : Part.get (Nat.rfindOpt (stage (p, x))) hdom = k :=
      (Option.some.inj hk').symm.trans hk_eq
    rwa [← heq]
  have hmemM : (req x k).2 ∈ M p x := Part.mem_map (fun j ↦ (req x j).2) hk_mem
  have hle := hc p (req x k).2 x hmemM
  rwa [hlen] at hle

private def firstDyadicLe (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if 2 * b ≤ a * 2 ^ firstDyadicLe a b n then firstDyadicLe a b n else n + 1

private lemma primrec_two_pow : Primrec (fun n : ℕ ↦ 2 ^ n) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun n ↦ ?_
  dsimp only [id_eq]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ]; ring

private lemma primrec_firstDyadicLe :
    Primrec (fun p : (ℕ × ℕ) × ℕ ↦ firstDyadicLe p.1.1 p.1.2 p.2) := by
  have hstep : Primrec₂ (fun (p : (ℕ × ℕ) × ℕ) (nr : ℕ × ℕ) ↦
      if 2 * p.1.2 ≤ p.1.1 * 2 ^ nr.2 then nr.2 else nr.1 + 1) :=
    (Primrec.ite
      (Primrec.nat_le.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (primrec_two_pow.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).to₂
  exact (Primrec.nat_rec' Primrec.snd (Primrec.const 0) hstep).of_eq fun p ↦ by
    dsimp only
    induction p.2 with
    | zero => rfl
    | succ n ih =>
      change (if 2 * p.1.2 ≤ p.1.1 * 2 ^ _ then _ else n + 1) = firstDyadicLe p.1.1 p.1.2 (n + 1)
      rw [ih]
      rfl

private lemma firstDyadicLe_spec (a b n : ℕ) :
    firstDyadicLe a b n ≤ n ∧
      ((∃ m ≤ n, 2 * b ≤ a * 2 ^ m) →
        2 * b ≤ a * 2 ^ firstDyadicLe a b n ∧
          ∀ m < firstDyadicLe a b n, ¬ (2 * b ≤ a * 2 ^ m)) := by
  induction n with
  | zero =>
    refine ⟨le_rfl, fun ⟨m, hm, h⟩ ↦ ?_⟩
    dsimp only [firstDyadicLe]
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨h, fun k hk ↦ by omega⟩
  | succ n ih =>
    rcases ih with ⟨hle, hprop⟩
    dsimp only [firstDyadicLe]
    split_ifs with hcur
    · refine ⟨hle.trans (Nat.le_succ n), fun _ ↦
        ⟨hcur, (hprop ⟨firstDyadicLe a b n, hle, hcur⟩).2⟩⟩
    · have hnone : ∀ m ≤ n, ¬ (2 * b ≤ a * 2 ^ m) := fun m hm h ↦
        hcur (hprop ⟨m, hm, h⟩).1
      refine ⟨le_rfl, fun ⟨m, hm, h⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact ⟨h, fun k hk ↦ hnone k (by omega)⟩
      · exact absurd h (hnone m (Nat.lt_succ_iff.mp hlt))

private lemma firstDyadicLe_kraft_le {q : ℚ} (hq₀ : 0 < q) :
    (2 : ℝ)⁻¹ ^ firstDyadicLe q.num.natAbs q.den (q.den + 1) ≤ (q : ℝ) / 2 := by
  let a := q.num.natAbs
  let b := q.den
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq₀
  have ha_pos : 1 ≤ a := by
    have : 0 < a := Int.natAbs_pos.mpr hnum_pos.ne'
    omega
  have ha_cast : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hb_pos : 0 < b := q.den_pos
  have hex : ∃ m ≤ b + 1, 2 * b ≤ a * 2 ^ m := by
    refine ⟨b + 1, le_rfl, ?_⟩
    have hlt : b < 2 ^ b := Nat.lt_two_pow_self
    have hpow : 2 * b ≤ 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
    exact hpow.trans (Nat.le_mul_of_pos_left _ ha_pos)
  have hge := ((firstDyadicLe_spec a b (b + 1)).2 hex).1
  set d := firstDyadicLe a b (b + 1)
  have hq_eq : q = (a : ℚ) / (b : ℚ) := by
    have h := (Rat.num_div_den q).symm
    rwa [← ha_cast, Int.cast_natCast] at h
  have hb_qpos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb_pos
  have h2_le_rat : (2 : ℚ) ≤ q * (2 : ℚ) ^ d := by
    rw [hq_eq, div_mul_eq_mul_div, le_div_iff₀ hb_qpos]
    exact_mod_cast hge
  have h2_le_real : (2 : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast h2_le_rat
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos zero_lt_two d
  have h1 : (2 : ℝ) / (2 : ℝ) ^ d ≤ (q : ℝ) := (div_le_iff₀ hpow_pos).mpr h2_le_real
  have h2 : (2 : ℝ)⁻¹ ^ d = 1 / (2 : ℝ) ^ d := by rw [inv_pow, one_div]
  linarith [show (2 : ℝ) / (2 : ℝ) ^ d = 2 * (1 / (2 : ℝ) ^ d) by ring]

private lemma firstDyadicLe_le_logb {q : ℚ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    (firstDyadicLe q.num.natAbs q.den (q.den + 1) : ℝ) ≤
      Real.logb 2 (1 / (q : ℝ)) + 2 := by
  let a := q.num.natAbs
  let b := q.den
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq₀
  have ha_pos : 1 ≤ a := by
    have : 0 < a := Int.natAbs_pos.mpr hnum_pos.ne'
    omega
  have ha_cast : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hb_pos : 0 < b := q.den_pos
  have hex : ∃ m ≤ b + 1, 2 * b ≤ a * 2 ^ m := by
    refine ⟨b + 1, le_rfl, ?_⟩
    have hlt : b < 2 ^ b := Nat.lt_two_pow_self
    have hpow : 2 * b ≤ 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
    exact hpow.trans (Nat.le_mul_of_pos_left _ ha_pos)
  rcases (firstDyadicLe_spec a b (b + 1)).2 hex with ⟨hge, hmin⟩
  set d := firstDyadicLe a b (b + 1)
  have hq_eq : q = (a : ℚ) / (b : ℚ) := by
    have h := (Rat.num_div_den q).symm
    rwa [← ha_cast, Int.cast_natCast] at h
  have hb_qpos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb_pos
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    have hge0 : 2 * b ≤ a * 2 ^ 0 := hd_eq ▸ hge
    have hab : a ≤ b := by
      rw [hq_eq, div_le_one hb_qpos] at hq₁
      exact_mod_cast hq₁
    omega
  have hlt_prev : a * 2 ^ (d - 1) < 2 * b :=
    Nat.lt_of_not_ge (hmin (d - 1) (by omega))
  have hrat_prev : (q : ℝ) * (2 : ℝ) ^ (d - 1) < 2 := by
    have hq_prev : q * (2 : ℚ) ^ (d - 1) < 2 := by
      rw [hq_eq, div_mul_eq_mul_div, div_lt_iff₀ hb_qpos]
      exact_mod_cast hlt_prev
    exact_mod_cast hq_prev
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq₀
  have hpow_lt : (2 : ℝ) ^ (d - 1) < (2 : ℝ) ^ (Real.logb 2 (1 / (q : ℝ)) + 1) := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_logb zero_lt_two one_lt_two.ne'
      (one_div_pos.mpr hq_rpos), Real.rpow_one]
    have hdiv : (2 : ℝ) ^ (d - 1) < 2 / (q : ℝ) := (lt_div_iff₀' hq_rpos).mpr hrat_prev
    linarith [show (1 / (q : ℝ)) * 2 = 2 / (q : ℝ) by ring]
  have hnat_rpow : (2 : ℝ) ^ ((d - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Real.logb 2 (1 / (q : ℝ)) + 1) := by
    rwa [Real.rpow_natCast]
  have hexp_lt : ((d - 1 : ℕ) : ℝ) < Real.logb 2 (1 / (q : ℝ)) + 1 :=
    (Real.rpow_lt_rpow_left_iff one_lt_two).mp hnat_rpow
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd_pos
  linarith

private def kernelReq (T : List Bool → List Bool → ℚ) (x : List Bool) (k : ℕ) : ℕ × List Bool :=
  let y := Computability.binaryWordEquiv k
  let q := T x y
  if 0 < q then (firstDyadicLe q.num.natAbs q.den (q.den + 1), y) else (k + 2, [])

/-- Conditional Levin coding theorem: for any computable sub-probability transition kernel
`T : List Bool → List Bool → ℚ`, there exists a constant `C_T : ℕ` such that for all `x, y`
with `0 < T x y ≤ 1`, `K(y | x) ≤ log₂(1 / T(x, y)) + C_T`. -/
theorem exists_prefixComplexityCond_le_log2_kernel
    {T : List Bool → List Bool → ℚ}
    (hT_comp : Computable (Function.uncurry T))
    (hT_nonneg : ∀ x y, 0 ≤ T x y)
    (hT_sum : ∀ x, Summable (fun y ↦ (T x y : ℝ)))
    (hT_le : ∀ x, (∑' y, (T x y : ℝ)) ≤ 1) :
    ∃ C_T : ℕ, ∀ x y : List Bool, 0 < T x y → T x y ≤ 1 →
      (Computability.prefixComplexityCond y x : ℝ) ≤
        Real.logb 2 (1 / (T x y : ℝ)) + (C_T : ℝ) := by
  have hreq : Computable (Function.uncurry (kernelReq T)) := by
    have hy := Computable.comp Computability.primrec_binaryWordEquiv.to_comp
      (Computable.snd : Computable (fun xk : List Bool × ℕ ↦ xk.2))
    have hx : Computable (fun xk : List Bool × ℕ ↦ xk.1) := Computable.fst
    have hxy := Computable.pair hx hy
    have hq := Computable.comp hT_comp hxy
    have hzero : Computable (fun _ : List Bool × ℕ ↦ (0 : ℚ)) := Computable.const (0 : ℚ)
    obtain ⟨flt, hflt_comp, hflt_eq⟩ :=
      ComputablePred.computable_iff.mp Computability.computablePred_rat_lt
    have hfpos_comp := Computable.comp hflt_comp (Computable.pair hzero hq)
    have ha := Computable.comp Computability.primrec_int_natAbs.to_comp
      (Computable.comp Computability.computable_rat_num hq)
    have hb := Computable.comp Computability.computable_rat_den hq
    have hd := Computable.comp primrec_firstDyadicLe.to_comp
      (Computable.pair (Computable.pair ha hb) (Computable.comp Computable.succ hb))
    have hthen := Computable.pair hd hy
    have helse : Computable (fun xk : List Bool × ℕ ↦ (xk.2 + 2, ([] : List Bool))) :=
      Computable.pair
        (Computable.comp Computable.succ (Computable.comp Computable.succ Computable.snd))
        (Computable.const [])
    refine (Computable.cond hfpos_comp hthen helse).of_eq fun xk ↦ ?_
    have hiff : flt (0, T xk.1 (Computability.binaryWordEquiv xk.2)) = true ↔
        0 < T xk.1 (Computability.binaryWordEquiv xk.2) := by
      have h0 := congr_fun hflt_eq (0, T xk.1 (Computability.binaryWordEquiv xk.2))
      simp only [eq_iff_iff] at h0
      exact h0.symm
    change cond (flt (0, T xk.1 (Computability.binaryWordEquiv xk.2))) _ _ =
      kernelReq T xk.1 xk.2
    dsimp only [kernelReq]
    by_cases h : 0 < T xk.1 (Computability.binaryWordEquiv xk.2)
    · rw [hiff.mpr h, Bool.cond_true]
      split_ifs
      rfl
    · have hf : flt (0, T xk.1 (Computability.binaryWordEquiv xk.2)) = false := by
        cases hval : flt (0, T xk.1 (Computability.binaryWordEquiv xk.2))
        · rfl
        · exact absurd (hiff.mp hval) h
      rw [hf, Bool.cond_false]
      split_ifs
      rfl
  have hkraft : ∀ x : List Bool, (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (kernelReq T x k).1) ≤ 1 := by
    intro x
    let f : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (kernelReq T x k).1
    let g : ℕ → ℝ := fun k ↦
      (T x (Computability.binaryWordEquiv k) : ℝ) / 2 + (2 : ℝ)⁻¹ ^ (k + 2)
    have hsum_T : Summable (fun k : ℕ ↦ (T x (Computability.binaryWordEquiv k) : ℝ) / 2) :=
      ((Computability.binaryWordEquiv.summable_iff).mpr (hT_sum x)).div_const 2
    have hsum_tail : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 2)) := by
      have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) := by
        simpa [one_div] using summable_geometric_two
      simpa only [pow_add] using hgeom.mul_right ((2 : ℝ)⁻¹ ^ 2)
    have hsum_g : Summable g := hsum_T.add hsum_tail
    have hfg : ∀ k : ℕ, f k ≤ g k := by
      intro k
      dsimp only [f, g, kernelReq]
      split_ifs with hq
      · have hle := firstDyadicLe_kraft_le hq
        linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 2) by positivity]
      · have hnonneg : (0 : ℝ) ≤ (T x (Computability.binaryWordEquiv k) : ℝ) / 2 :=
          div_nonneg (Rat.cast_nonneg.mpr (hT_nonneg x _)) zero_le_two
        linarith
    have hsum_f : Summable f := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hfg hsum_g
    have htsum_T : (∑' k : ℕ, (T x (Computability.binaryWordEquiv k) : ℝ) / 2) ≤ 1 / 2 := by
      rw [tsum_div_const, Computability.binaryWordEquiv.tsum_eq (fun y ↦ (T x y : ℝ))]
      exact div_le_div_of_nonneg_right (hT_le x) zero_le_two
    have htsum_tail : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2)) = 1 / 2 := by
      have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) := by
        simpa [one_div] using summable_geometric_two
      simp_rw [pow_add]
      rw [tsum_mul_right, tsum_geometric_inv_two]
      norm_num
    have htsum_f : (∑' k : ℕ, f k) ≤ 1 := by
      calc ∑' k : ℕ, f k ≤ ∑' k : ℕ, g k := hsum_f.tsum_le_tsum hfg hsum_g
        _ = (∑' k : ℕ, (T x (Computability.binaryWordEquiv k) : ℝ) / 2) +
              (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2)) := hsum_T.tsum_add hsum_tail
        _ ≤ 1 / 2 + 1 / 2 := add_le_add htsum_T htsum_tail.le
        _ = 1 := by norm_num
    have hterm_enn :
        ∀ k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (kernelReq T x k).1 = ENNReal.ofReal (f k) := fun k ↦ by
      dsimp only [f]
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    simp_rw [hterm_enn, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_f,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal htsum_f
  obtain ⟨c, hc⟩ := exists_prefixComplexityCond_le_of_computable_kraft hreq hkraft
  refine ⟨c + 2, fun x y hpos hle1 ↦ ?_⟩
  let k := Computability.binaryWordEquiv.symm y
  have hk_eq : Computability.binaryWordEquiv k = y :=
    Computability.binaryWordEquiv.apply_symm_apply y
  have hreq_k : kernelReq T x k =
      (firstDyadicLe (T x y).num.natAbs (T x y).den ((T x y).den + 1), y) := by
    dsimp only [kernelReq]
    rw [hk_eq]
    split_ifs
    rfl
  have hcomp_le : Computability.prefixComplexityCond y x ≤
      firstDyadicLe (T x y).num.natAbs (T x y).den ((T x y).den + 1) + c := by
    have h := hc x k
    rwa [hreq_k] at h
  have hcast : (Computability.prefixComplexityCond y x : ℝ) ≤
      (firstDyadicLe (T x y).num.natAbs (T x y).den ((T x y).den + 1) : ℝ) + (c : ℝ) := by
    exact_mod_cast hcomp_le
  have hlog := firstDyadicLe_le_logb hpos hle1
  push_cast
  linarith

end SymmetryAndConditionalKraft

section RepairedEfficiencyBounds

/-- Repaired deterministic extended algorithmic efficiency bound: for any computable
sub-probability transition kernel `T`, there exist constants `C_T C₁ C₀ : ℕ` bounding the
intelligence-per-watt ratio `I / P` in terms of `log₂(1 / T(x, y)) - K(x | y)` plus logarithmic
Kolmogorov–Levin symmetry and coding corrections. -/
theorem repaired_extended_algorithmic_efficiency_bound
    {T : List Bool → List Bool → ℚ}
    (hT_comp : Computable (Function.uncurry T))
    (hT_nonneg : ∀ x y, 0 ≤ T x y)
    (hT_sum : ∀ x, Summable (fun y ↦ (T x y : ℝ)))
    (hT_le : ∀ x, (∑' y, (T x y : ℝ)) ≤ 1) :
    ∃ C_T C₁ C₀ : ℕ, ∀ (x y : List Bool) {τ α E_min E P I : ℝ},
      0 < T x y → T x y ≤ 1 →
      0 < τ → 0 < α → 0 < E_min → E_min ≤ E → P = E / τ →
      I ≤ α * max ((Computability.prefixComplexity y : ℝ) -
        (Computability.prefixComplexity x : ℝ)) 0 →
      I / P ≤ (α * τ / E_min) *
        max (Real.logb 2 (1 / (T x y : ℝ)) - (Computability.prefixComplexityCond x y : ℝ) +
          (C₁ : ℝ) *
            (Nat.log2 (Computability.prefixComplexity x +
              Computability.prefixComplexity y + 2) : ℝ) +
          (C₀ : ℝ) + (C_T : ℝ)) 0 := by
  obtain ⟨C₁, C₀, hsym⟩ := prefixComplexity_sub_le_cond_sub_add_log2
  obtain ⟨C_T, hcode⟩ := exists_prefixComplexityCond_le_log2_kernel hT_comp hT_nonneg hT_sum hT_le
  refine ⟨C_T, C₁, C₀, fun x y {τ α E_min E P I} hT_pos hT_le1 hτ hα hE_min hE hP hI ↦ ?_⟩
  have hsym_real :
      (Computability.prefixComplexity y : ℝ) - (Computability.prefixComplexity x : ℝ) ≤
        (Computability.prefixComplexityCond y x : ℝ) -
          (Computability.prefixComplexityCond x y : ℝ) +
          (C₁ : ℝ) *
            (Nat.log2 (Computability.prefixComplexity x +
              Computability.prefixComplexity y + 2) : ℝ) +
          (C₀ : ℝ) := by
    exact_mod_cast hsym x y
  have hcode_real := hcode x y hT_pos hT_le1
  have hdiff_le :
      (Computability.prefixComplexity y : ℝ) - (Computability.prefixComplexity x : ℝ) ≤
        Real.logb 2 (1 / (T x y : ℝ)) - (Computability.prefixComplexityCond x y : ℝ) +
          (C₁ : ℝ) *
            (Nat.log2 (Computability.prefixComplexity x +
              Computability.prefixComplexity y + 2) : ℝ) +
          (C₀ : ℝ) + (C_T : ℝ) := by
    linarith
  set B := Real.logb 2 (1 / (T x y : ℝ)) - (Computability.prefixComplexityCond x y : ℝ) +
    (C₁ : ℝ) *
      (Nat.log2 (Computability.prefixComplexity x +
        Computability.prefixComplexity y + 2) : ℝ) +
    (C₀ : ℝ) + (C_T : ℝ)
  have hmax : max ((Computability.prefixComplexity y : ℝ) -
      (Computability.prefixComplexity x : ℝ)) 0 ≤ max B 0 :=
    max_le_max hdiff_le le_rfl
  have hI_ub : I ≤ α * max B 0 := hI.trans (mul_le_mul_of_nonneg_left hmax hα.le)
  have hP_lb : E_min / τ ≤ P := by
    rw [hP]
    exact div_le_div_of_nonneg_right hE hτ.le
  have hP_pos : 0 < P := (div_pos hE_min hτ).trans_le hP_lb
  have hdiv1 : I / P ≤ (α * max B 0) / P := div_le_div_of_nonneg_right hI_ub hP_pos.le
  have hnum_nonneg : 0 ≤ α * max B 0 := mul_nonneg hα.le (le_max_right B 0)
  have hdiv2 : (α * max B 0) / P ≤ (α * max B 0) / (E_min / τ) :=
    div_le_div_of_nonneg_left hnum_nonneg (div_pos hE_min hτ) hP_lb
  have heq : (α * max B 0) / (E_min / τ) = (α * τ / E_min) * max B 0 := by
    have hE_ne : E_min ≠ 0 := hE_min.ne'
    have hτ_ne : τ ≠ 0 := hτ.ne'
    field_simp
  exact hdiv1.trans (hdiv2.trans_eq heq)

/-- Repaired high-probability (`1 - δ`) fluctuation-Markov efficiency bound: under an integral
fluctuation inequality `∫ ω, 2 ^ (-(ΔK ω - B ω)) ∂μ ≤ 1`, the event
`B ω - log₂(1 / δ) < ΔK ω` has probability at least `1 - δ`, and on that event whenever
`0 < B ω - log₂(1 / δ)` and `c * ΔK ω ≤ E`, `I / P ≤ I_max * τ / (c * (B ω - log₂(1 / δ)))`. -/
theorem repaired_fluctuation_efficiency_bound
    {Ω : Type*} [MeasureTheory.MeasureSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {ΔK B : Ω → ℝ}
    (hint : MeasureTheory.Integrable (fun ω ↦ (2 : ℝ) ^ (-(ΔK ω - B ω))) μ)
    (hfluct : ∫ ω, (2 : ℝ) ^ (-(ΔK ω - B ω)) ∂μ ≤ 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < Real.logb 2 (1 / δ) ∧
      1 - δ ≤ μ.real {ω | B ω - Real.logb 2 (1 / δ) < ΔK ω} ∧
      ∀ (ω : Ω) {c τ I_max I E P : ℝ},
        0 < B ω - Real.logb 2 (1 / δ) →
        B ω - Real.logb 2 (1 / δ) < ΔK ω →
        0 < c → 0 < τ → 0 < I_max → I ≤ I_max →
        c * ΔK ω ≤ E → P = E / τ →
        I / P ≤ I_max * τ / (c * (B ω - Real.logb 2 (1 / δ))) := by
  refine ⟨Real.logb_pos one_lt_two ((one_lt_div hδ₀).mpr hδ₁), ?_, ?_⟩
  · have hprob := prob_logb_lt_ge_one_sub μ hint hfluct hδ₀
    have hset : {ω | Real.logb 2 δ < ΔK ω - B ω} =
        {ω | B ω - Real.logb 2 (1 / δ) < ΔK ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, logb_two_eq_neg_logb_one_div δ]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rwa [← hset]
  · intro ω c τ I_max I E P hM_pos hM_lt hc hτ hI_max hI_le hE hP
    set M := B ω - Real.logb 2 (1 / δ)
    have hcM_lt : c * M < c * ΔK ω := mul_lt_mul_of_pos_left hM_lt hc
    have hcM_le_E : c * M ≤ E := hcM_lt.le.trans hE
    have hden_pos : 0 < (c * M) / τ := div_pos (mul_pos hc hM_pos) hτ
    have hden_le_P : (c * M) / τ ≤ P := by
      rw [hP]
      exact div_le_div_of_nonneg_right hcM_le_E hτ.le
    have hP_pos : 0 < P := hden_pos.trans_le hden_le_P
    have hdiv1 : I / P ≤ I_max / P := div_le_div_of_nonneg_right hI_le hP_pos.le
    have hdiv2 : I_max / P ≤ I_max / ((c * M) / τ) :=
      div_le_div_of_nonneg_left hI_max.le hden_pos hden_le_P
    have heq : I_max / ((c * M) / τ) = I_max * τ / (c * M) := by
      have hc_ne : c ≠ 0 := hc.ne'
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have hτ_ne : τ ≠ 0 := hτ.ne'
      field_simp
    exact hdiv1.trans (hdiv2.trans_eq heq)

/-- Repaired deterministic structural adaptivity efficiency bound: for a computable
sub-probability structural transition kernel `T_s`, the intelligence-gain-per-energy ratio
`ΔI / ΔE` is bounded by `(α / E_min) * max (log₂(1 / T_s(s₁, s₂)) - K(s₁ | s₂) + ...) 0`
without a spurious `1 / τ` time-interval factor. -/
theorem repaired_structural_adaptivity_bound
    {T_s : List Bool → List Bool → ℚ}
    (hT_comp : Computable (Function.uncurry T_s))
    (hT_nonneg : ∀ s₁ s₂, 0 ≤ T_s s₁ s₂)
    (hT_sum : ∀ s₁, Summable (fun s₂ ↦ (T_s s₁ s₂ : ℝ)))
    (hT_le : ∀ s₁, (∑' s₂, (T_s s₁ s₂ : ℝ)) ≤ 1) :
    ∃ C_T C₁ C₀ : ℕ, ∀ (s₁ s₂ : List Bool) {α E_min ΔE ΔI : ℝ},
      0 < T_s s₁ s₂ → T_s s₁ s₂ ≤ 1 →
      0 < α → 0 < E_min → E_min ≤ ΔE →
      ΔI ≤ α * max ((Computability.prefixComplexity s₂ : ℝ) -
        (Computability.prefixComplexity s₁ : ℝ)) 0 →
      ΔI / ΔE ≤ (α / E_min) *
        max (Real.logb 2 (1 / (T_s s₁ s₂ : ℝ)) - (Computability.prefixComplexityCond s₁ s₂ : ℝ) +
          (C₁ : ℝ) *
            (Nat.log2 (Computability.prefixComplexity s₁ +
              Computability.prefixComplexity s₂ + 2) : ℝ) +
          (C₀ : ℝ) + (C_T : ℝ)) 0 := by
  obtain ⟨C_T, C₁, C₀, hbound⟩ :=
    repaired_extended_algorithmic_efficiency_bound hT_comp hT_nonneg hT_sum hT_le
  refine ⟨C_T, C₁, C₀, fun s₁ s₂ {α E_min ΔE ΔI} hT_pos hT_le1 hα hE_min hΔE hΔI ↦ ?_⟩
  have h := hbound s₁ s₂ (τ := 1) (α := α) (E_min := E_min) (E := ΔE) (P := ΔE) (I := ΔI)
    hT_pos hT_le1 zero_lt_one hα hE_min hΔE (div_one ΔE).symm hΔI
  simpa using h

/-- Repaired high-probability (`1 - δ`) structural adaptivity efficiency bound: under an integral
fluctuation inequality `∫ ω, 2 ^ (-(ΔK_s ω - B_s ω)) ∂μ ≤ 1`, the event
`B_s ω - log₂(1 / δ) < ΔK_s ω` has probability at least `1 - δ`, and on that event whenever
`0 < B_s ω - log₂(1 / δ)` and `c * ΔK_s ω ≤ ΔE`,
`ΔI / ΔE ≤ ΔI_max / (c * (B_s ω - log₂(1 / δ)))`. -/
theorem repaired_fluctuation_adaptivity_bound
    {Ω : Type*} [MeasureTheory.MeasureSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {ΔK_s B_s : Ω → ℝ}
    (hint : MeasureTheory.Integrable (fun ω ↦ (2 : ℝ) ^ (-(ΔK_s ω - B_s ω))) μ)
    (hfluct : ∫ ω, (2 : ℝ) ^ (-(ΔK_s ω - B_s ω)) ∂μ ≤ 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < Real.logb 2 (1 / δ) ∧
      1 - δ ≤ μ.real {ω | B_s ω - Real.logb 2 (1 / δ) < ΔK_s ω} ∧
      ∀ (ω : Ω) {c ΔI_max ΔI ΔE : ℝ},
        0 < B_s ω - Real.logb 2 (1 / δ) →
        B_s ω - Real.logb 2 (1 / δ) < ΔK_s ω →
        0 < c → 0 < ΔI_max → ΔI ≤ ΔI_max →
        c * ΔK_s ω ≤ ΔE →
        ΔI / ΔE ≤ ΔI_max / (c * (B_s ω - Real.logb 2 (1 / δ))) := by
  obtain ⟨hlog, hprob, hpt⟩ := repaired_fluctuation_efficiency_bound μ hint hfluct hδ₀ hδ₁
  refine ⟨hlog, hprob, fun ω {c ΔI_max ΔI ΔE} hM_pos hM_lt hc hΔI_max hΔI_le hΔE ↦ ?_⟩
  have h := hpt ω (c := c) (τ := 1) (I_max := ΔI_max) (I := ΔI) (E := ΔE) (P := ΔE)
    hM_pos hM_lt hc zero_lt_one hΔI_max hΔI_le hΔE (div_one ΔE).symm
  simpa using h

end RepairedEfficiencyBounds

end Papers.arxiv_2504_05328

end
