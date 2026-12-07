/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Cutoff for non-negatively
   curved diffusions", arXiv:2501.01304 (v2), https://arxiv.org/abs/2501.01304v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.DensityVarentropy
public import PaperLib.Probability.LogSobolev.Entropy
public import PaperLib.Probability.MarkovProcess.BakryEmeryCutoff
public import PaperLib.Probability.MarkovProcess.VarentropyCutoff
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Definitions for Cutoff of Non-Negatively Curved Diffusions (`arXiv:2501.01304v2`)

Core definitions from Justin Salez, *Cutoff for non-negatively curved diffusions*
(`arXiv:2501.01304v2`):

1. Information content $\mathcal{I}_X = \log f(X)$, relative entropy
   $\mathrm{Ent}(X) = \int_E f \log f \, d\mu$, and varentropy
   $\mathrm{Varent}(X) = \mathrm{Var}(\mathcal{I}_X)$ with respect to a reference probability
   measure $\mu$.
2. Total-variation distance
   $\mathrm{tv}(X) = \sup_{A \in \mathcal{E}} |\mathbb{P}(X \in A) - \mu(A)|$,
   mixing time $\mathrm{t}_{\mathrm{mix}}(\varepsilon) =
   \inf\{t > 0 : \mathrm{tv}(X_t) \le \varepsilon\}$,
   mixing window $\mathrm{w}_{\mathrm{mix}}(\varepsilon) = \mathrm{t}_{\mathrm{mix}}(\varepsilon) -
   \mathrm{t}_{\mathrm{mix}}(1 - \varepsilon)$, worst-case mixing times over an initial set $S$,
   and the total-variation cutoff criterion.
3. Non-negatively curved Markov diffusions (`IsNonnegCurvedDiffusion`) and positively curved
   Markov diffusions (`IsPositivelyCurvedDiffusion`, curvature $\kappa > 0$) on $L^2(\mu)$
   starting from a deterministic initial state.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2501_01304

/-! ### 1. Information content, relative entropy, and varentropy -/

section InfoContent

variable {E : Type*}

/-- Information content $\mathcal{I}_X(x) = \log f(x)$ of a random variable with density $f$
with respect to a reference measure $\mu$ (`draft.tex`, Section 2). -/
noncomputable def infoContent (f : E → ℝ) (x : E) : ℝ :=
  Real.log (f x)

/-- Definitional unfolding of `infoContent`. -/
lemma infoContent_def (f : E → ℝ) : infoContent f = fun x ↦ Real.log (f x) := by rfl

/-- Pointwise evaluation of `infoContent`. -/
@[simp]
lemma infoContent_apply (f : E → ℝ) (x : E) : infoContent f x = Real.log (f x) := by rfl

end InfoContent

section InformationQuantities

variable {E : Type*} [MeasurableSpace E]

/-- Relative entropy $\mathrm{Ent}(X) = \int_E f \log f \, d\mu$ with respect to $\mu$
(`draft.tex`, Section 2). -/
noncomputable def ent (μ : Measure E) (f : E → ℝ) : ℝ :=
  μ.entropy f

/-- Definitional unfolding of `ent`. -/
lemma ent_def (μ : Measure E) (f : E → ℝ) : ent μ f = μ.entropy f := by rfl

/-- When $\int_E f \, d\mu = 1$, `ent μ f` coincides with `InformationTheory.densityEntropy μ f`. -/
theorem ent_eq_densityEntropy (μ : Measure E) {f : E → ℝ} (hf_int : ∫ x, f x ∂μ = 1) :
    ent μ f = InformationTheory.densityEntropy μ f := by
  rw [ent_def, Measure.entropy_def, InformationTheory.densityEntropy_def, hf_int,
    Real.log_one, mul_zero, sub_zero]

/-- Varentropy $\mathrm{Varent}(X) = \int_E f (\log f)^2 \, d\mu - (\int_E f \log f \, d\mu)^2$
with respect to $\mu$ (`draft.tex`, Section 2). -/
noncomputable def varent (μ : Measure E) (f : E → ℝ) : ℝ :=
  InformationTheory.densityVarentropy μ f

/-- Definitional unfolding of `varent`. -/
lemma varent_def (μ : Measure E) (f : E → ℝ) :
    varent μ f = InformationTheory.densityVarentropy μ f := by rfl

/-- For a probability density $f$ with finite entropy and second log-moment, `varent μ f` equals
the variance $\mathrm{Var}_{f\mu}(\log f)$ of the information content under $f\,d\mu$. -/
theorem varent_eq_variance_infoContent (μ : Measure E) {f : E → ℝ} :
    varent μ f =
      Var[infoContent f; μ.withDensity (fun x ↦ ENNReal.ofReal (f x))] := by
  have hinfo_eq : infoContent f = Real.log ∘ f := by ext x; rfl
  rw [varent_def, InformationTheory.densityVarentropy_def, hinfo_eq]

end InformationQuantities

/-! ### 2. Total variation distance, mixing times, mixing window, and cutoff -/

section MixingDefinitions

variable {E : Type*} [MeasurableSpace E]

/-- Total variation distance $\mathrm{tv}(\nu, \mu) = \sup_{A \in \mathcal{E}} |\nu(A) - \mu(A)| =
\frac{1}{2} \|\nu - \mu\|_{\mathrm{TV}}$ between probability measures (`draft.tex`, Section 1). -/
noncomputable def tvDistProb (ν μ : Measure E) : ℝ :=
  (1 / 2 : ℝ) * tvDist ν μ

/-- Definitional unfolding of `tvDistProb`. -/
lemma tvDistProb_def (ν μ : Measure E) :
    tvDistProb ν μ = (1 / 2 : ℝ) * tvDist ν μ := by rfl

/-- Nonnegativity of `tvDistProb`. -/
lemma tvDistProb_nonneg (ν μ : Measure E) : 0 ≤ tvDistProb ν μ :=
  mul_nonneg (by positivity) tvDist_nonneg

/-- For a probability density $f$ with respect to a probability measure $\mu$,
`tvDistProb (μ.withDensity (ENNReal.ofReal ∘ f)) μ` equals `InformationTheory.densityTV μ f`. -/
theorem tvDistProb_withDensity_eq_densityTV (μ : Measure E) {f : E → ℝ} :
    tvDistProb (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) μ =
      InformationTheory.densityTV μ f := by
  rw [tvDistProb_def, InformationTheory.densityTV_def]

/-- Total-variation distance to equilibrium at time $t > 0$ along a density family
`f : ℝ → Lp ℝ 2 μ`. -/
noncomputable def tvProfile (μ : Measure E) (f : ℝ → Lp ℝ 2 μ) (t : ℝ) : ℝ :=
  tvDistProb (μ.withDensity (fun x ↦ ENNReal.ofReal (f t x))) μ

/-- Definitional unfolding of `tvProfile`. -/
lemma tvProfile_def (μ : Measure E) (f : ℝ → Lp ℝ 2 μ) (t : ℝ) :
    tvProfile μ f t = tvDistProb (μ.withDensity (fun x ↦ ENNReal.ofReal (f t x))) μ := by rfl

/-- Mixing time $\mathrm{t}_{\mathrm{mix}}(\varepsilon) :=
\inf\{t > 0 : \mathrm{tv}(X_t) \le \varepsilon\}$ (`draft.tex`, Section 1). -/
noncomputable def tmix (μ : Measure E) (f : ℝ → Lp ℝ 2 μ) (ε : ℝ) : ℝ :=
  sInf { t : ℝ | 0 < t ∧ tvProfile μ f t ≤ ε }

/-- Definitional unfolding of `tmix`. -/
lemma tmix_def (μ : Measure E) (f : ℝ → Lp ℝ 2 μ) (ε : ℝ) :
    tmix μ f ε = sInf { t : ℝ | 0 < t ∧ tvProfile μ f t ≤ ε } := by rfl

/-- Mixing window $\mathrm{w}_{\mathrm{mix}}(\varepsilon) :=
\mathrm{t}_{\mathrm{mix}}(\varepsilon) - \mathrm{t}_{\mathrm{mix}}(1 - \varepsilon)$
(`draft.tex`, Section 1). -/
noncomputable def wmix (μ : Measure E) (f : ℝ → Lp ℝ 2 μ) (ε : ℝ) : ℝ :=
  tmix μ f ε - tmix μ f (1 - ε)

/-- Definitional unfolding of `wmix`. -/
lemma wmix_def (μ : Measure E) (f : ℝ → Lp ℝ 2 μ) (ε : ℝ) :
    wmix μ f ε = tmix μ f ε - tmix μ f (1 - ε) := by rfl

/-- Worst-case mixing time $\mathrm{t}_{\mathrm{mix}}^{(S)}(\varepsilon) :=
\sup_{x \in S} \mathrm{t}_{\mathrm{mix}}^{(x)}(\varepsilon)$ over a set $S$ of initial states
(`draft.tex`, Section 1). -/
noncomputable def worstCaseTmix {ι : Type*} (μ : Measure E) (f : ι → ℝ → Lp ℝ 2 μ)
    (S : Set ι) (ε : ℝ) : ℝ :=
  sSup ((fun x ↦ tmix μ (f x) ε) '' S)

/-- Definitional unfolding of `worstCaseTmix`. -/
lemma worstCaseTmix_def {ι : Type*} (μ : Measure E) (f : ι → ℝ → Lp ℝ 2 μ)
    (S : Set ι) (ε : ℝ) :
    worstCaseTmix μ f S ε = sSup ((fun x ↦ tmix μ (f x) ε) '' S) := by rfl

/-- Worst-case mixing window $\mathrm{w}_{\mathrm{mix}}^{(S)}(\varepsilon) :=
\mathrm{t}_{\mathrm{mix}}^{(S)}(\varepsilon) - \mathrm{t}_{\mathrm{mix}}^{(S)}(1 - \varepsilon)$. -/
noncomputable def worstCaseWmix {ι : Type*} (μ : Measure E) (f : ι → ℝ → Lp ℝ 2 μ)
    (S : Set ι) (ε : ℝ) : ℝ :=
  worstCaseTmix μ f S ε - worstCaseTmix μ f S (1 - ε)

/-- Definitional unfolding of `worstCaseWmix`. -/
lemma worstCaseWmix_def {ι : Type*} (μ : Measure E) (f : ι → ℝ → Lp ℝ 2 μ)
    (S : Set ι) (ε : ℝ) :
    worstCaseWmix μ f S ε = worstCaseTmix μ f S ε - worstCaseTmix μ f S (1 - ε) := by rfl

/-- Total-variation cutoff criterion
$\lim_{n \to \infty} \frac{\mathrm{t}_{\mathrm{mix}}^{(n)}(1 - \varepsilon)}
{\mathrm{t}_{\mathrm{mix}}^{(n)}(\varepsilon)} = 1$ for all $\varepsilon \in (0, 1)$
(`draft.tex`, Corollary `co:main`). -/
def HasCutoff {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    (μ : ∀ n, Measure (E n)) (f : ∀ n, ℝ → Lp ℝ 2 (μ n)) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    Filter.Tendsto (fun n ↦ tmix (μ n) (f n) (1 - ε) / tmix (μ n) (f n) ε)
      Filter.atTop (nhds 1)

/-- Definitional unfolding of `HasCutoff`. -/
lemma HasCutoff_def {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    (μ : ∀ n, Measure (E n)) (f : ∀ n, ℝ → Lp ℝ 2 (μ n)) :
    HasCutoff μ f ↔
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Filter.Tendsto (fun n ↦ tmix (μ n) (f n) (1 - ε) / tmix (μ n) (f n) ε)
          Filter.atTop (nhds 1) := Iff.rfl

/-- Worst-case total-variation cutoff criterion over initial state sets $S_n$. -/
def HasWorstCaseCutoff {E ι : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    (μ : ∀ n, Measure (E n)) (f : ∀ n, ι n → ℝ → Lp ℝ 2 (μ n)) (S : ∀ n, Set (ι n)) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    Filter.Tendsto
      (fun n ↦ worstCaseTmix (μ n) (f n) (S n) (1 - ε) / worstCaseTmix (μ n) (f n) (S n) ε)
      Filter.atTop (nhds 1)

/-- Definitional unfolding of `HasWorstCaseCutoff`. -/
lemma HasWorstCaseCutoff_def {E ι : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    (μ : ∀ n, Measure (E n)) (f : ∀ n, ι n → ℝ → Lp ℝ 2 (μ n)) (S : ∀ n, Set (ι n)) :
    HasWorstCaseCutoff μ f S ↔
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Filter.Tendsto
          (fun n ↦ worstCaseTmix (μ n) (f n) (S n) (1 - ε) / worstCaseTmix (μ n) (f n) (S n) ε)
          Filter.atTop (nhds 1) := Iff.rfl

end MixingDefinitions

/-! ### 3. Non-negatively and positively curved Markov diffusions -/

section CurvedDiffusions

/-- A **non-negatively curved Markov diffusion** starting from a deterministic state
(`draft.tex`, Section 1): a self-adjoint Markov $C_0$-semigroup $(P_t)_{t \ge 0}$ on $L^2(\mu)$
together with a semigroup-evolving family of positive $L^2(\mu)$ probability densities
$(f_t)_{t > 0}$ whose log-densities lie in $\mathrm{Dom}(L)$ (along with their squares),
satisfy the logarithmic chain rule
$\Gamma(\log f_t, \log f_t) = \frac{1}{f_t}\Gamma(f_t, \log f_t)$, obey the
$CD(0, \infty)$ sub-commutation inequality $\Gamma P_r (\log f_t) \le P_r \Gamma(\log f_t)$, and
concentrate deterministically as $\delta \to 0^+$ in the sense that
$\mathrm{Var}_{f_\delta \mu}(P_{t-\delta} \log f_t) \to 0$. -/
structure IsNonnegCurvedDiffusion {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    (f : ℝ → Lp ℝ 2 μ) : Prop where
  isSelfAdjoint : ProbabilityTheory.IsSelfAdjointSemigroup P
  isMarkov : ProbabilityTheory.IsMarkovL2Semigroup P
  density_nonneg : ∀ {t : ℝ}, 0 < t → 0 ≤ᵐ[μ] f t
  density_integral_one : ∀ {t : ℝ}, 0 < t → ∫ x, f t x ∂μ = 1
  semigroup_evolve : ∀ {δ t : ℝ}, 0 < δ → δ ≤ t → P.realOperator (t - δ) (f δ) = f t
  density_mem_domain : ∀ {t : ℝ}, 0 < t → f t ∈ P.domain
  density_sq_mem_domain : ∀ {t : ℝ}, 0 < t → ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ f t x ^ 2
  density_pos : ∀ {t : ℝ}, 0 < t → ∀ᵐ x ∂μ, 0 < f t x
  log_memLp : ∀ {t : ℝ}, 0 < t → MemLp (fun x ↦ Real.log (f t x)) 2 μ
  log_mem_domain : ∀ {t : ℝ}, 0 < t → ProbabilityTheory.logRealLp μ (f t) ∈ P.domain
  log_sq_mem_domain : ∀ {t : ℝ}, 0 < t →
    ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ ProbabilityTheory.logRealLp μ (f t) x ^ 2
  density_mul_log_mem_domain : ∀ {t : ℝ}, 0 < t →
    ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ f t x * ProbabilityTheory.logRealLp μ (f t) x
  realOperator_log_sq_mem_domain : ∀ {δ t : ℝ}, 0 < δ → δ < t → ∀ r ∈ Set.Icc 0 (t - δ),
    ∃ u ∈ P.domain,
      (u : E → ℝ) =ᵐ[μ] fun x ↦ P.realOperator r (ProbabilityTheory.logRealLp μ (f t)) x ^ 2
  chain_rule_log : ∀ {t : ℝ}, 0 < t →
    ProbabilityTheory.l2CarreDuChamp P
        (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t)) =ᵐ[μ]
      fun x ↦ (1 / f t x) *
        ProbabilityTheory.l2CarreDuChamp P (f t) (ProbabilityTheory.logRealLp μ (f t)) x
  cdZero_log : ∀ {δ t : ℝ}, 0 < δ → δ < t → ∀ r ∈ Set.Icc 0 (t - δ),
    ProbabilityTheory.l2CarreDuChamp P
        (P.realOperator r (ProbabilityTheory.logRealLp μ (f t)))
        (P.realOperator r (ProbabilityTheory.logRealLp μ (f t))) ≤ᵐ[μ]
      ProbabilityTheory.markovL1Op P r
        (ProbabilityTheory.l2CarreDuChampLp P
          (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t)))
  tendsto_var_deterministic : ∀ {t : ℝ}, 0 < t →
    Filter.Tendsto
      (fun δ : ℝ ↦
        Var[P.realOperator (t - δ) (ProbabilityTheory.logRealLp μ (f t));
          μ.withDensity (fun x ↦ ENNReal.ofReal (f δ x))])
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- A **positively curved Markov diffusion** with curvature $\kappa > 0$ (`draft.tex`, Section 1):
a non-negatively curved diffusion obeying the stronger $CD(\kappa, \infty)$ sub-commutation bound
$\Gamma P_r (\log f_t) \le e^{-2\kappa r} P_r \Gamma(\log f_t)$, together with a $P$-invariant dense
ergodic core on which $CD(\kappa, \infty)$ holds (automatically implying spectral gap
$\lambda \ge \kappa$). -/
structure IsPositivelyCurvedDiffusion {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    (f : ℝ → Lp ℝ 2 μ) (κ : ℝ) : Prop extends IsNonnegCurvedDiffusion μ P f where
  curvature_pos : 0 < κ
  cdPos_log : ∀ {δ t : ℝ}, 0 < δ → δ < t → ∀ r ∈ Set.Icc 0 (t - δ),
    ProbabilityTheory.l2CarreDuChamp P
        (P.realOperator r (ProbabilityTheory.logRealLp μ (f t)))
        (P.realOperator r (ProbabilityTheory.logRealLp μ (f t))) ≤ᵐ[μ]
      fun x ↦ Real.exp (-2 * κ * r) *
        ProbabilityTheory.markovL1Op P r
          (ProbabilityTheory.l2CarreDuChampLp P
            (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t))) x
  cdPos_core : ∃ C : Set (Lp ℝ 2 μ), Dense C ∧ (∀ s : ℝ≥0, ∀ g ∈ C, P s g ∈ C) ∧
    (∀ g ∈ C, g ∈ P.domain ∧ ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ g x ^ 2) ∧
    (∀ g ∈ C, ∀ s : ℝ≥0, ProbabilityTheory.l2CarreDuChamp P (P s g) (P s g) ≤ᵐ[μ]
      fun x ↦ Real.exp (-2 * κ * (s : ℝ)) *
        ProbabilityTheory.markovL1Op P s (ProbabilityTheory.l2CarreDuChampLp P g g) x) ∧
    (∀ g ∈ C, Tendsto (fun t : ℝ ↦ P.realOperator t g) atTop
      (𝓝 (Lp.const 2 μ (∫ x, g x ∂μ))))

end CurvedDiffusions

end Papers.arxiv_2501_01304
