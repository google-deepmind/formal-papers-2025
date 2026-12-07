module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Westphal, Stephen Hailes, Mirco
   Musolesi, "A Generalized Information Bottleneck Theory of Deep Learning", arXiv:2509.26327
   (v3), https://arxiv.org/abs/2509.26327v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.GibbsFanoBounds
public import Papers.arxiv_2509_26327.Defs

/-!
# Synergy and Generalization Bounds

This module formalizes the theoretical results connecting synergistic feature-noise processing to
reduced input and noise mutual information (Section 3.1.1, Eqs. 3–4), the bounds, entropy-ratio
characterization, and student cross-entropy upper bound for the augmentation synergy ratio
(Section 3.1.2, Appendix E.2), and concrete non-degenerate joint witnesses from:
Charles Westphal, Stephen Hailes, and Mirco Musolesi,
*A Generalized Information Bottleneck Theory of Deep Learning*, `arXiv:2509.26327v3` (2026).

## Main declarations

- `synergy_noise_input_sum_lt`: strict monotonicity of combined noise and input mutual information
  under higher bivariate synergy at equal joint mutual information (Section 3.1.1, Eqs. 3–4).
- `synergy_noise_input_sum_le`: non-strict counterpart of `synergy_noise_input_sum_lt`.
- `condMutualInfoRV_toReal_le_prod`: chain-rule upper bound
  $I(f(X, \varepsilon); \varepsilon \mid X) \le I(f(X, \varepsilon); (X, \varepsilon))$.
- `bivariateSynergyReal_eq_condMutualInfo_sub`: under the chain rule of mutual information,
  the bivariate synergy decomposes as
  $I(s(X, \varepsilon); \varepsilon \mid X) - I(s(X, \varepsilon); \varepsilon)$.
- `augSynergyRatioReal_nonneg`, `augSynergyRatioReal_le_one`: the augmentation synergy ratio
  $I(f(X, \varepsilon); \varepsilon \mid X) / I(f(X, \varepsilon); (X, \varepsilon))$
  lies in $[0, 1]$.
- `augSynergyRatioReal_eq_condEntropy_div`: Appendix E.2 (`main_paper2.tex:503`) identity rewriting
  the augmentation synergy ratio as the student's conditional entropy divided by the marginal
  output entropy:
  $I(f(X, \varepsilon); \varepsilon \mid X) / I(f(X, \varepsilon); (X, \varepsilon)) =
  H(f(X, \varepsilon) \mid X) / H(f(X, \varepsilon))$.
- `augSynergyRatioReal_le_condCrossEntropy_div`: Section 3.1.2 (`main_paper2.tex:183`) and
  Appendix E.2 (`main_paper2.tex:503`) upper bound showing that for any student conditional
  predictor family $q : \iota \to \mathcal{P}(\gamma)$ dominating the joint support, the
  augmentation synergy ratio is bounded above by the student's conditional cross-entropy divided by
  the marginal output entropy:
  $I(f(X, \varepsilon); \varepsilon \mid X) / I(f(X, \varepsilon); (X, \varepsilon)) \le
  H_\times(f(X, \varepsilon) \mid X; q) / H(f(X, \varepsilon))$.
- `exists_synergy_generalization_witness`: concrete non-degenerate joint witness on independent
  fair Bernoulli input and noise variables (`uniformBoolMeasure.prod uniformBoolMeasure`) with
  $s^+(x, \varepsilon) = x \oplus \varepsilon$ and $s^-(x, \varepsilon) = x$, witnessing equal
  positive total mutual information $\log 2 > 0$, strict synergy ordering $0 < \log 2$, strict
  reduction in combined noise and input mutual information (Eqs. 3–4), and augmentation synergy
  ratios $1$ and $0$.
- `exists_augSynergyRatio_condCrossEntropy_witness`: concrete non-degenerate joint witness
  instantiating `augSynergyRatioReal_le_condCrossEntropy_div` on the fair Bernoulli XOR model
  with uniform student predictor $q(\cdot) = \mathrm{PMF.uniformFintype\ Bool}$, witnessing
  $0 < H(f(X, \varepsilon))$, $H_\times(f(X, \varepsilon) \mid X; q) = \log 2$, and the
  student cross-entropy upper bound.

## Source correspondence

- `main_paper2.tex` lines 163–178 (Eqs. 3–4): `synergy_noise_input_sum_lt`,
  `synergy_noise_input_sum_le`, `bivariateSynergyReal_eq_condMutualInfo_sub`,
  `exists_synergy_generalization_witness`.
- `main_paper2.tex` lines 159, 183–185, 503 (Section 3.1.2 & Appendix E.2):
  `condMutualInfoRV_toReal_le_prod`, `augSynergyRatioReal_nonneg`, `augSynergyRatioReal_le_one`,
  `augSynergyRatioReal_eq_condEntropy_div`, `augSynergyRatioReal_le_condCrossEntropy_div`,
  `exists_synergy_generalization_witness`, `exists_augSynergyRatio_condCrossEntropy_witness`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2509_26327

open MeasureTheory InformationTheory
open scoped ENNReal ProbabilityTheory

section SynergyGeneralization

variable {Ω ι ε γ : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSpace ε]
  [MeasurableSpace γ]

/-- **Synergy reduces combined noise and input mutual information (strict form)**
(Section 3.1.1, Eqs. 3–4):
if $s^+$ combines input $X$ and noise $E$ with strictly greater bivariate synergy than $s^-$ while
preserving total mutual information $I(s^+(X, E); (X, E)) = I(s^-(X, E); (X, E))$, then
$I(s^+(X, E); E) + I(s^+(X, E); X) < I(s^-(X, E); E) + I(s^-(X, E); X)$. -/
theorem synergy_noise_input_sum_lt
    (sPlus sMinus : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω)
    (hsyn : bivariateSynergyReal sMinus X E P < bivariateSynergyReal sPlus X E P)
    (heq : (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal =
      (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal) :
    (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) E P).toReal +
        (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) X P).toReal <
      (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) E P).toReal +
        (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) X P).toReal := by
  rw [bivariateSynergyReal_def, bivariateSynergyReal_def] at hsyn
  linarith

/-- Non-strict counterpart of `synergy_noise_input_sum_lt`: greater or equal bivariate synergy at
equal total mutual information implies smaller or equal combined noise and input mutual
information. -/
theorem synergy_noise_input_sum_le
    (sPlus sMinus : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω)
    (hsyn : bivariateSynergyReal sMinus X E P ≤ bivariateSynergyReal sPlus X E P)
    (heq : (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal =
      (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal) :
    (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) E P).toReal +
        (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) X P).toReal ≤
      (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) E P).toReal +
        (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) X P).toReal := by
  rw [bivariateSynergyReal_def, bivariateSynergyReal_def] at hsyn
  linarith

/-- Helper swapping the pair order inside the second argument of `mutualInfoRV`. -/
private theorem mutualInfoRV_pair_swap
    {U : Ω → γ} {X : Ω → ι} {E : Ω → ε} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hX : AEMeasurable X P) (hE : AEMeasurable E P) :
    mutualInfoRV U (fun ω ↦ (X ω, E ω)) P = mutualInfoRV U (fun ω ↦ (E ω, X ω)) P := by
  have hcomp1 : Prod.swap ∘ (fun ω ↦ (X ω, E ω)) = fun ω ↦ (E ω, X ω) := rfl
  have hcomp2 : Prod.swap ∘ (fun ω ↦ (E ω, X ω)) = fun ω ↦ (X ω, E ω) := rfl
  refine le_antisymm ?_ ?_
  · have hle := mutualInfoRV_comp_le hU (hE.prodMk hX) measurable_id measurable_swap
    rwa [Function.id_comp, hcomp2] at hle
  · have hle := mutualInfoRV_comp_le hU (hX.prodMk hE) measurable_id measurable_swap
    rwa [Function.id_comp, hcomp1] at hle

/-- By the chain rule of mutual information,
$I(f(X, E); (X, E)) = I(f(X, E); X) + I(f(X, E); E \mid X)$, so whenever the joint mutual
information is finite, the conditional mutual information $I(f(X, E); E \mid X)$ is bounded above
by $I(f(X, E); (X, E))$. -/
theorem condMutualInfoRV_toReal_le_prod
    [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace γ] [Nonempty γ]
    (f : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω) [IsProbabilityMeasure P]
    (hf : Measurable f) (hX : AEMeasurable X P) (hE : AEMeasurable E P)
    (hfin : mutualInfoRV (fun ω ↦ f (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P ≠ ⊤) :
    (condMutualInfoRV (fun ω ↦ f (X ω, E ω)) E X P).toReal ≤
      (mutualInfoRV (fun ω ↦ f (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal := by
  have hS : AEMeasurable (fun ω ↦ f (X ω, E ω)) P := hf.comp_aemeasurable (hX.prodMk hE)
  have hchain : mutualInfoRV (fun ω ↦ f (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P =
      mutualInfoRV (fun ω ↦ f (X ω, E ω)) X P +
        condMutualInfoRV (fun ω ↦ f (X ω, E ω)) E X P := by
    rw [mutualInfoRV_pair_swap hS hX hE]
    exact mutualInfoRV_prod_right_eq_add hS hE hX
  have hle : condMutualInfoRV (fun ω ↦ f (X ω, E ω)) E X P ≤
      mutualInfoRV (fun ω ↦ f (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P := by
    rw [hchain]
    exact le_add_self
  exact ENNReal.toReal_mono hfin hle

/-- Chain-rule identity for bivariate synergy (Section 3.1.1):
when total mutual information $I(s(X, E); (X, E))$ is finite,
$\mathrm{pairSyn}(s; X, E) = I(s(X, E); E \mid X) - I(s(X, E); E)$. -/
theorem bivariateSynergyReal_eq_condMutualInfo_sub
    [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace γ] [Nonempty γ]
    (s : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω) [IsProbabilityMeasure P]
    (hs : Measurable s) (hX : AEMeasurable X P) (hE : AEMeasurable E P)
    (hfin : mutualInfoRV (fun ω ↦ s (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P ≠ ⊤) :
    bivariateSynergyReal s X E P =
      (condMutualInfoRV (fun ω ↦ s (X ω, E ω)) E X P).toReal -
        (mutualInfoRV (fun ω ↦ s (X ω, E ω)) E P).toReal := by
  have hS : AEMeasurable (fun ω ↦ s (X ω, E ω)) P := hs.comp_aemeasurable (hX.prodMk hE)
  have hchain : mutualInfoRV (fun ω ↦ s (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P =
      mutualInfoRV (fun ω ↦ s (X ω, E ω)) X P +
        condMutualInfoRV (fun ω ↦ s (X ω, E ω)) E X P := by
    rw [mutualInfoRV_pair_swap hS hX hE]
    exact mutualInfoRV_prod_right_eq_add hS hE hX
  have hfin1 : mutualInfoRV (fun ω ↦ s (X ω, E ω)) X P ≠ ⊤ := by
    intro htop
    rw [hchain, htop, top_add] at hfin
    exact hfin rfl
  have hfin2 : condMutualInfoRV (fun ω ↦ s (X ω, E ω)) E X P ≠ ⊤ := by
    intro htop
    rw [hchain, htop, add_top] at hfin
    exact hfin rfl
  have hreal : (mutualInfoRV (fun ω ↦ s (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal =
      (mutualInfoRV (fun ω ↦ s (X ω, E ω)) X P).toReal +
        (condMutualInfoRV (fun ω ↦ s (X ω, E ω)) E X P).toReal := by
    rw [hchain, ENNReal.toReal_add hfin1 hfin2]
  rw [bivariateSynergyReal_def, hreal]
  ring

/-- The augmentation synergy ratio
$I(f(X, \varepsilon); \varepsilon \mid X) / I(f(X, \varepsilon); (X, \varepsilon))$
is always non-negative (Section 3.1.2, Appendix E.2). -/
theorem augSynergyRatioReal_nonneg
    [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace γ] [Nonempty γ]
    (f : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω) [IsFiniteMeasure P] :
    0 ≤ augSynergyRatioReal f X E P := by
  rw [augSynergyRatioReal_def]
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- The augmentation synergy ratio
$I(f(X, \varepsilon); \varepsilon \mid X) / I(f(X, \varepsilon); (X, \varepsilon))$
is bounded above by $1$ whenever $I(f(X, \varepsilon); (X, \varepsilon)) < \infty$
(Section 3.1.2, Appendix E.2). -/
theorem augSynergyRatioReal_le_one
    [StandardBorelSpace ε] [Nonempty ε] [StandardBorelSpace γ] [Nonempty γ]
    (f : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω) [IsProbabilityMeasure P]
    (hf : Measurable f) (hX : AEMeasurable X P) (hE : AEMeasurable E P)
    (hfin : mutualInfoRV (fun ω ↦ f (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P ≠ ⊤) :
    augSynergyRatioReal f X E P ≤ 1 := by
  rw [augSynergyRatioReal_def]
  exact div_le_one_of_le₀
    (condMutualInfoRV_toReal_le_prod f X E P hf hX hE hfin)
    ENNReal.toReal_nonneg

/-- **Appendix E.2 student-loss rewrite of the augmentation synergy ratio**
(`main_paper2.tex:503`):
for finite discrete random variables, the augmentation synergy ratio equals the conditional
entropy $H(f(X, \varepsilon) \mid X)$ (the optimal student cross-entropy loss) divided by the
total marginal output entropy $H(f(X, \varepsilon))$:
$$\frac{I(f(X, \varepsilon); \varepsilon \mid X)}{I(f(X, \varepsilon); (X, \varepsilon))} =
\frac{H(f(X, \varepsilon) \mid X)}{H(f(X, \varepsilon))}.$$ -/
theorem augSynergyRatioReal_eq_condEntropy_div
    [Fintype ι] [MeasurableSingletonClass ι]
    [Finite ε] [MeasurableSingletonClass ε] [StandardBorelSpace ε] [Nonempty ε]
    [Fintype γ] [MeasurableSingletonClass γ] [StandardBorelSpace γ] [Nonempty γ]
    (f : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω) [IsProbabilityMeasure P]
    (hf : Measurable f) (hX : AEMeasurable X P) (hE : AEMeasurable E P) :
    augSynergyRatioReal f X E P =
      condEntropyRVReal (fun ω ↦ f (X ω, E ω)) X P /
        shannonEntropyRVReal (fun ω ↦ f (X ω, E ω)) P := by
  have : Fintype ε := Fintype.ofFinite ε
  let Y : Ω → γ := fun ω ↦ f (X ω, E ω)
  have hXE : AEMeasurable (fun ω ↦ (X ω, E ω)) P := hX.prodMk hE
  have hY : AEMeasurable Y P := hf.comp_aemeasurable hXE
  have hchain : mutualInfoRV Y (fun ω ↦ (X ω, E ω)) P =
      mutualInfoRV Y X P + condMutualInfoRV Y E X P := by
    rw [mutualInfoRV_pair_swap hY hX hE]
    exact mutualInfoRV_prod_right_eq_add hY hE hX
  have hfin : mutualInfoRV Y (fun ω ↦ (X ω, E ω)) P ≠ ⊤ :=
    mutualInfoRV_ne_top_of_fintype Y (fun ω ↦ (X ω, E ω)) P
  have hfin1 : mutualInfoRV Y X P ≠ ⊤ := by
    intro htop
    rw [hchain, htop, top_add] at hfin
    exact hfin rfl
  have hfin2 : condMutualInfoRV Y E X P ≠ ⊤ := by
    intro htop
    rw [hchain, htop, add_top] at hfin
    exact hfin rfl
  have hchain_real : (mutualInfoRV Y (fun ω ↦ (X ω, E ω)) P).toReal =
      (mutualInfoRV Y X P).toReal + (condMutualInfoRV Y E X P).toReal := by
    rw [hchain, ENNReal.toReal_add hfin1 hfin2]
  have hjoint : (mutualInfoRV Y (fun ω ↦ (X ω, E ω)) P).toReal = shannonEntropyRVReal Y P := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hXE]
    have hcomp : condEntropyRVReal (f ∘ fun ω ↦ (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P = 0 :=
      condEntropyRVReal_comp_self hf hXE
    change condEntropyRVReal Y (fun ω ↦ (X ω, E ω)) P = 0 at hcomp
    rw [hcomp, sub_zero]
  have hmarg : (mutualInfoRV Y X P).toReal =
      shannonEntropyRVReal Y P - condEntropyRVReal Y X P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hX
  have hcmi : (condMutualInfoRV Y E X P).toReal = condEntropyRVReal Y X P := by
    linarith
  rw [augSynergyRatioReal_def]
  change (condMutualInfoRV Y E X P).toReal /
      (mutualInfoRV Y (fun ω ↦ (X ω, E ω)) P).toReal =
    condEntropyRVReal Y X P / shannonEntropyRVReal Y P
  rw [hcmi, hjoint]

/-- **Student cross-entropy upper bound on the augmentation synergy ratio**
(Section 3.1.2, `main_paper2.tex:183`; Appendix E.2, `main_paper2.tex:503`):
for finite discrete random variables and any student conditional predictor family
$q : \iota \to \mathcal{P}(\gamma)$ dominating the joint support of $(X, f(X, \varepsilon))$, the
augmentation synergy ratio is bounded above by the student's conditional cross-entropy loss divided
by the marginal output entropy:
$$\frac{I(f(X, \varepsilon); \varepsilon \mid X)}{I(f(X, \varepsilon); (X, \varepsilon))} \le
\frac{H_\times(f(X, \varepsilon) \mid X; q)}{H(f(X, \varepsilon))}.$$ -/
theorem augSynergyRatioReal_le_condCrossEntropy_div
    [Fintype ι] [MeasurableSingletonClass ι]
    [Finite ε] [MeasurableSingletonClass ε] [StandardBorelSpace ε] [Nonempty ε]
    [Fintype γ] [MeasurableSingletonClass γ] [StandardBorelSpace γ] [Nonempty γ]
    (f : ι × ε → γ) (X : Ω → ι) (E : Ω → ε) (P : Measure Ω) [IsProbabilityMeasure P]
    (hf : Measurable f) (hX : AEMeasurable X P) (hE : AEMeasurable E P)
    (q : ι → PMF γ)
    (hq : ∀ x y, (P.map fun ω ↦ (X ω, f (X ω, E ω))).real {(x, y)} ≠ 0 → (q x y).toReal ≠ 0) :
    augSynergyRatioReal f X E P ≤
      InformationTheory.condCrossEntropyRVReal (fun ω ↦ f (X ω, E ω)) X P q /
        shannonEntropyRVReal (fun ω ↦ f (X ω, E ω)) P := by
  have hY : AEMeasurable (fun ω ↦ f (X ω, E ω)) P := hf.comp_aemeasurable (hX.prodMk hE)
  have hH_nonneg : 0 ≤ shannonEntropyRVReal (fun ω ↦ f (X ω, E ω)) P := by
    rw [shannonEntropyRVReal_def]
    have : IsProbabilityMeasure (P.map fun ω ↦ f (X ω, E ω)) :=
      (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
    exact shannonEntropyReal_nonneg _
  have hq' : ∀ y x, (P.map fun ω ↦ (f (X ω, E ω), X ω)) {(y, x)} ≠ 0 → q x y ≠ 0 := by
    intro y x hyx
    have hswap : P.map (fun ω ↦ (X ω, f (X ω, E ω))) =
        (P.map fun ω ↦ (f (X ω, E ω), X ω)).map Prod.swap := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hY.prodMk hX)]
      rfl
    have hxy_ne : (P.map fun ω ↦ (X ω, f (X ω, E ω))) {(x, y)} ≠ 0 := by
      rw [hswap, Measure.map_apply measurable_swap (measurableSet_singleton (x, y))]
      have hpre : (Prod.swap : γ × ι → ι × γ) ⁻¹' {(x, y)} = {(y, x)} := by
        ext ⟨a, b⟩
        simp [and_comm]
      rwa [hpre]
    have hreal : (P.map fun ω ↦ (X ω, f (X ω, E ω))).real {(x, y)} ≠ 0 := by
      rw [Measure.real, ENNReal.toReal_ne_zero]
      exact ⟨hxy_ne, measure_ne_top _ _⟩
    exact fun h0 ↦ hq x y hreal (by simp [h0])
  rw [augSynergyRatioReal_eq_condEntropy_div f X E P hf hX hE]
  exact div_le_div_of_nonneg_right
    (InformationTheory.condEntropyRVReal_le_condCrossEntropyRVReal
      (fun ω ↦ f (X ω, E ω)) X P q hq') hH_nonneg

end SynergyGeneralization

section Witnesses

private lemma shannonEntropyReal_uniformBoolMeasure :
    shannonEntropyReal uniformBoolMeasure = Real.log 2 := by
  rw [shannonEntropyReal_def]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, Measure.real, uniformBoolMeasure_singleton,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.negMulLog, Real.log_inv]
  ring

private lemma uniformBoolProd_singleton (p : Bool × Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure) {p} = (4 : ℝ≥0∞)⁻¹ := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma map_xor_uniformBoolProd :
    (uniformBoolMeasure.prod uniformBoolMeasure).map (fun p : Bool × Bool ↦ xor p.1 p.2) =
      uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  have hpre : (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {b} =
      {(false, b)} ∪ {(true, !b)} := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> cases b <;> simp
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b), hpre,
    measure_union (by simp) (measurableSet_singleton _), uniformBoolProd_singleton,
    uniformBoolProd_singleton, uniformBoolMeasure_singleton]
  refine (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp ?_
  rw [ENNReal.toReal_add (by simp) (by simp)]
  norm_num

private lemma xor_indep_fst :
    (fun p : Bool × Bool ↦ xor p.1 p.2) ⟂ᵢ[uniformBoolMeasure.prod uniformBoolMeasure]
      (Prod.fst : Bool × Bool → Bool) := by
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_of_finite _).aemeasurable measurable_fst.aemeasurable]
  have hfst : (uniformBoolMeasure.prod uniformBoolMeasure).map (Prod.fst : Bool × Bool → Bool) =
      uniformBoolMeasure := by
    change (uniformBoolMeasure.prod uniformBoolMeasure).fst = uniformBoolMeasure
    rw [Measure.fst_prod]
  rw [map_xor_uniformBoolProd, hfst]
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  have hpre : (fun p : Bool × Bool ↦ (xor p.1 p.2, p.1)) ⁻¹' {(a, b)} = {(b, xor a b)} := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> cases a <;> cases b <;> simp
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton (a, b)), hpre,
    uniformBoolProd_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  exact (ENNReal.toReal_eq_toReal_iff' (by simp)
    (ENNReal.mul_ne_top (by simp) (by simp))).mp (by norm_num)

private lemma xor_indep_snd :
    (fun p : Bool × Bool ↦ xor p.1 p.2) ⟂ᵢ[uniformBoolMeasure.prod uniformBoolMeasure]
      (Prod.snd : Bool × Bool → Bool) := by
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_of_finite _).aemeasurable measurable_snd.aemeasurable]
  have hsnd : (uniformBoolMeasure.prod uniformBoolMeasure).map (Prod.snd : Bool × Bool → Bool) =
      uniformBoolMeasure := by
    change (uniformBoolMeasure.prod uniformBoolMeasure).snd = uniformBoolMeasure
    rw [Measure.snd_prod]
  rw [map_xor_uniformBoolProd, hsnd]
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  have hpre : (fun p : Bool × Bool ↦ (xor p.1 p.2, p.2)) ⁻¹' {(a, b)} = {(xor a b, b)} := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> cases a <;> cases b <;> simp
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton (a, b)), hpre,
    uniformBoolProd_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  exact (ENNReal.toReal_eq_toReal_iff' (by simp)
    (ENNReal.mul_ne_top (by simp) (by simp))).mp (by norm_num)

/-- **Concrete non-degenerate joint witness for synergy and generalization**
(Section 3.1.1, Eqs. 3–4; Section 3.1.2; Appendix E.2):
on independent fair Bernoulli input $X$ and noise $\varepsilon$ under
$P = \mathrm{uniformBoolMeasure} \otimes \mathrm{uniformBoolMeasure}$, comparing the synergistic
XOR map $s^+(x, \varepsilon) = x \oplus \varepsilon$ against the projection
$s^-(x, \varepsilon) = x$ realizes:
- independent input and noise ($X \perp_P \varepsilon$);
- equal positive joint mutual information $I(s^+(X, \varepsilon); (X, \varepsilon)) =
  I(s^-(X, \varepsilon); (X, \varepsilon)) = \log 2 > 0$;
- strictly higher bivariate synergy $0 = \mathrm{pairSyn}(s^-; X, \varepsilon) <
  \mathrm{pairSyn}(s^+; X, \varepsilon) = \log 2$;
- strictly lower combined noise and input mutual information
  $I(s^+(X, \varepsilon); \varepsilon) + I(s^+(X, \varepsilon); X) = 0 < \log 2 =
  I(s^-(X, \varepsilon); \varepsilon) + I(s^-(X, \varepsilon); X)$;
- augmentation synergy ratios $1$ for $s^+$ and $0$ for $s^-$. -/
theorem exists_synergy_generalization_witness :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let X : Bool × Bool → Bool := Prod.fst
    let E : Bool × Bool → Bool := Prod.snd
    let sPlus : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
    let sMinus : Bool × Bool → Bool := fun p ↦ p.1
    X ⟂ᵢ[P] E ∧
      (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal =
        (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal ∧
      0 < (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal ∧
      bivariateSynergyReal sMinus X E P < bivariateSynergyReal sPlus X E P ∧
      (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) E P).toReal +
          (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) X P).toReal <
        (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) E P).toReal +
          (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) X P).toReal ∧
      augSynergyRatioReal sPlus X E P = 1 ∧
      augSynergyRatioReal sMinus X E P = 0 := by
  intro P X E sPlus sMinus
  let YPlus : Bool × Bool → Bool := fun ω ↦ sPlus (X ω, E ω)
  let YMinus : Bool × Bool → Bool := fun ω ↦ sMinus (X ω, E ω)
  have hXE : X ⟂ᵢ[P] E := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    have hid : (fun p : Bool × Bool ↦ (X p, E p)) = id := by
      ext p <;> rfl
    have hfst : P.map X = uniformBoolMeasure := by
      change P.fst = uniformBoolMeasure
      dsimp only [P]
      rw [Measure.fst_prod]
    have hsnd : P.map E = uniformBoolMeasure := by
      change P.snd = uniformBoolMeasure
      dsimp only [P]
      rw [Measure.snd_prod]
    rw [hid, Measure.map_id, hfst, hsnd]
  have hHPlus : shannonEntropyRVReal YPlus P = Real.log 2 := by
    rw [shannonEntropyRVReal_def]
    change shannonEntropyReal
      ((uniformBoolMeasure.prod uniformBoolMeasure).map (fun p : Bool × Bool ↦ xor p.1 p.2)) =
      Real.log 2
    rw [map_xor_uniformBoolProd, shannonEntropyReal_uniformBoolMeasure]
  have hHMinus : shannonEntropyRVReal YMinus P = Real.log 2 := by
    rw [shannonEntropyRVReal_def]
    have hfst : P.map YMinus = uniformBoolMeasure := by
      change P.fst = uniformBoolMeasure
      dsimp only [P]
      rw [Measure.fst_prod]
    rw [hfst, shannonEntropyReal_uniformBoolMeasure]
  have hJointPlus :
      (mutualInfoRV YPlus (fun ω ↦ (X ω, E ω)) P).toReal = Real.log 2 := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (measurable_of_finite YPlus).aemeasurable
      (measurable_fst.prodMk measurable_snd).aemeasurable]
    have hcomp :
        condEntropyRVReal (sPlus ∘ fun ω ↦ (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P = 0 :=
      condEntropyRVReal_comp_self (measurable_of_finite sPlus)
        (measurable_fst.prodMk measurable_snd).aemeasurable
    change condEntropyRVReal YPlus (fun ω ↦ (X ω, E ω)) P = 0 at hcomp
    rw [hcomp, sub_zero, hHPlus]
  have hJointMinus :
      (mutualInfoRV YMinus (fun ω ↦ (X ω, E ω)) P).toReal = Real.log 2 := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      measurable_fst.aemeasurable
      (measurable_fst.prodMk measurable_snd).aemeasurable]
    have hcomp :
        condEntropyRVReal (sMinus ∘ fun ω ↦ (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P = 0 :=
      condEntropyRVReal_comp_self measurable_fst
        (measurable_fst.prodMk measurable_snd).aemeasurable
    change condEntropyRVReal YMinus (fun ω ↦ (X ω, E ω)) P = 0 at hcomp
    rw [hcomp, sub_zero, hHMinus]
  have hJointEq :
      (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal =
        (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal :=
    hJointPlus.trans hJointMinus.symm
  have hJointPos :
      0 < (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) (fun ω ↦ (X ω, E ω)) P).toReal :=
    hJointPlus ▸ Real.log_pos (by norm_num)
  have hPlusX : mutualInfoRV YPlus X P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun
      (measurable_of_finite YPlus).aemeasurable measurable_fst.aemeasurable).mpr xor_indep_fst
  have hPlusE : mutualInfoRV YPlus E P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun
      (measurable_of_finite YPlus).aemeasurable measurable_snd.aemeasurable).mpr xor_indep_snd
  have hMinusE : mutualInfoRV YMinus E P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun
      measurable_fst.aemeasurable measurable_snd.aemeasurable).mpr hXE
  have hMinusX : (mutualInfoRV YMinus X P).toReal = Real.log 2 := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      measurable_fst.aemeasurable measurable_fst.aemeasurable]
    have hcomp : condEntropyRVReal (id ∘ X) X P = 0 :=
      condEntropyRVReal_comp_self measurable_id measurable_fst.aemeasurable
    change condEntropyRVReal YMinus X P = 0 at hcomp
    rw [hcomp, sub_zero, hHMinus]
  have hSynPlus : bivariateSynergyReal sPlus X E P = Real.log 2 := by
    rw [bivariateSynergyReal_def]
    change (mutualInfoRV YPlus (fun ω ↦ (X ω, E ω)) P).toReal -
        (mutualInfoRV YPlus E P).toReal - (mutualInfoRV YPlus X P).toReal = Real.log 2
    rw [hJointPlus, hPlusE, hPlusX]
    simp
  have hSynMinus : bivariateSynergyReal sMinus X E P = 0 := by
    rw [bivariateSynergyReal_def]
    change (mutualInfoRV YMinus (fun ω ↦ (X ω, E ω)) P).toReal -
        (mutualInfoRV YMinus E P).toReal - (mutualInfoRV YMinus X P).toReal = 0
    rw [hJointMinus, hMinusE, hMinusX]
    simp
  have hSynLt : bivariateSynergyReal sMinus X E P < bivariateSynergyReal sPlus X E P := by
    rw [hSynMinus, hSynPlus]
    exact Real.log_pos (by norm_num)
  have hSumLt :
      (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) E P).toReal +
          (mutualInfoRV (fun ω ↦ sPlus (X ω, E ω)) X P).toReal <
        (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) E P).toReal +
          (mutualInfoRV (fun ω ↦ sMinus (X ω, E ω)) X P).toReal :=
    synergy_noise_input_sum_lt sPlus sMinus X E P hSynLt hJointEq
  have hRatioPlus : augSynergyRatioReal sPlus X E P = 1 := by
    rw [augSynergyRatioReal_eq_condEntropy_div sPlus X E P
      (measurable_of_finite sPlus) measurable_fst.aemeasurable measurable_snd.aemeasurable]
    have hcond : condEntropyRVReal YPlus X P = shannonEntropyRVReal YPlus P :=
      (condEntropyRVReal_eq_shannonEntropyRVReal_iff
        (measurable_of_finite YPlus).aemeasurable measurable_fst.aemeasurable).mpr xor_indep_fst
    change condEntropyRVReal YPlus X P / shannonEntropyRVReal YPlus P = 1
    rw [hcond, hHPlus, div_self (Real.log_pos (by norm_num)).ne']
  have hRatioMinus : augSynergyRatioReal sMinus X E P = 0 := by
    rw [augSynergyRatioReal_eq_condEntropy_div sMinus X E P
      measurable_fst measurable_fst.aemeasurable measurable_snd.aemeasurable]
    have hcomp : condEntropyRVReal (id ∘ X) X P = 0 :=
      condEntropyRVReal_comp_self measurable_id measurable_fst.aemeasurable
    change condEntropyRVReal YMinus X P / shannonEntropyRVReal YMinus P = 0
    rw [show condEntropyRVReal YMinus X P = 0 from hcomp, zero_div]
  exact ⟨hXE, hJointEq, hJointPos, hSynLt, hSumLt, hRatioPlus, hRatioMinus⟩

/-- **Non-degenerate joint witness for the student cross-entropy upper bound**
(Section 3.1.2, `main_paper2.tex:183`; Appendix E.2, `main_paper2.tex:503`):
on independent fair Bernoulli input $X$ and noise $\varepsilon$ under
$P = \mathrm{uniformBoolMeasure} \otimes \mathrm{uniformBoolMeasure}$, with synergistic map
$f(x, \varepsilon) = x \oplus \varepsilon$ and uniform student predictor
$q(\cdot) = \mathrm{PMF.uniformFintype\ Bool}$, we have $0 < H(f(X, \varepsilon))$,
$H_\times(f(X, \varepsilon) \mid X; q) = \log 2$, and the upper bound of
`augSynergyRatioReal_le_condCrossEntropy_div` holds. -/
theorem exists_augSynergyRatio_condCrossEntropy_witness :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let X : Bool × Bool → Bool := Prod.fst
    let E : Bool × Bool → Bool := Prod.snd
    let f : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
    let q : Bool → PMF Bool := fun _ ↦ PMF.uniformFintype Bool
    0 < shannonEntropyRVReal (fun ω ↦ f (X ω, E ω)) P ∧
      InformationTheory.condCrossEntropyRVReal (fun ω ↦ f (X ω, E ω)) X P q = Real.log 2 ∧
      augSynergyRatioReal f X E P ≤
        InformationTheory.condCrossEntropyRVReal (fun ω ↦ f (X ω, E ω)) X P q /
          shannonEntropyRVReal (fun ω ↦ f (X ω, E ω)) P := by
  intro P X E f q
  have hH : shannonEntropyRVReal (fun ω ↦ f (X ω, E ω)) P = Real.log 2 := by
    rw [shannonEntropyRVReal_def]
    change shannonEntropyReal
      ((uniformBoolMeasure.prod uniformBoolMeasure).map (fun p : Bool × Bool ↦ xor p.1 p.2)) =
      Real.log 2
    rw [map_xor_uniformBoolProd, shannonEntropyReal_uniformBoolMeasure]
  have hH_pos : 0 < shannonEntropyRVReal (fun ω ↦ f (X ω, E ω)) P :=
    hH ▸ Real.log_pos (by norm_num)
  have hsing : ∀ y x : Bool,
      (P.map fun ω ↦ (f (X ω, E ω), X ω)).real {(y, x)} = (4 : ℝ)⁻¹ := by
    intro y x
    have hpre :
        (fun ω : Bool × Bool ↦ (xor ω.1 ω.2, ω.1)) ⁻¹' {(y, x)} = {(x, xor y x)} := by
      ext ⟨a, b⟩
      cases a <;> cases b <;> cases x <;> cases y <;> simp
    rw [Measure.real, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton (y, x)),
      show (fun ω ↦ (f (X ω, E ω), X ω)) =
        fun ω : Bool × Bool ↦ (xor ω.1 ω.2, ω.1) from rfl,
      hpre, uniformBoolProd_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hq_val : ∀ y x : Bool, (q y x).toReal = (2 : ℝ)⁻¹ := fun y x ↦ by
    dsimp [q]
    norm_num
  have hce : InformationTheory.condCrossEntropyRVReal (fun ω ↦ f (X ω, E ω)) X P q =
      Real.log 2 := by
    rw [InformationTheory.condCrossEntropyRVReal_def, InformationTheory.condCrossEntropyReal_def]
    simp_rw [hsing, hq_val, Fintype.sum_bool, Real.log_inv, neg_neg]
    ring
  have hq : ∀ x y,
      (P.map fun ω ↦ (X ω, f (X ω, E ω))).real {(x, y)} ≠ 0 → (q x y).toReal ≠ 0 := by
    intro x y _
    rw [hq_val x y]
    norm_num
  have hle : augSynergyRatioReal f X E P ≤
      InformationTheory.condCrossEntropyRVReal (fun ω ↦ f (X ω, E ω)) X P q /
        shannonEntropyRVReal (fun ω ↦ f (X ω, E ω)) P :=
    augSynergyRatioReal_le_condCrossEntropy_div f X E P
      (measurable_of_finite f) measurable_fst.aemeasurable measurable_snd.aemeasurable q hq
  exact ⟨hH_pos, hce, hle⟩

end Witnesses

end Papers.arxiv_2509_26327
