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

public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.SufficientEncoder
public import Papers.arxiv_2509_26327.IBUpperBound

import PaperLib.InformationTheory.KullbackLeibler.DataProcessing
import PaperLib.InformationTheory.KullbackLeibler.SelfMutualInfo

/-!
# GIB and Sufficient Statistics in the Limit $\beta = \infty$ (Theorem 2)

This module formalizes Theorem 2 (Appendix C, lines 357–409) from:
Charles Westphal, Stephen Hailes, and Mirco Musolesi,
*A Generalized Information Bottleneck Theory of Deep Learning*, `arXiv:2509.26327v3` (2026).

## Main declarations

- `encoderJointMeasure`: the joint probability distribution on
  $(\mathcal{X} \times \mathcal{Y}) \times \mathcal{Z}$ induced by a source law
  $\rho = P_{\mathcal{X}, Y}$ and a stochastic encoder Markov kernel
  $\kappa = P_{Z \mid \mathcal{X}}$.
- `toReal_mutualInfoRV_le_shannonEntropyRVReal`: the elementary information bound
  $I(Z; Y) \le H(Y)$ for discrete random variables.
- `iSup_encoder_toReal_mutualInfoRV_le`, `iSup_encoder_gibObjectiveEReal_top_eq`,
  `iSup_encoder_gibObjectiveEReal_top_le`: **Theorem 2 (supremum bound at $\beta = \infty$)**:
  at $\beta = \infty$, $\sup_{P_{Z|X}} \mathcal{J}_\infty = \sup_{P_{Z|X}} I(Z; Y) \le H(Y)$.
- `toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff`: **Theorem 2 (equality characterization)**:
  $I(Z; Y) = H(Y) \iff H(Y \mid Z) = 0 \iff$ $Y$ is almost surely a deterministic function of
  $Z$.
- `sufficient_statistic_of_condEntropy_eq_zero`: **Theorem 2 (sufficiency)**:
  when $H(Y \mid Z) = 0$ along a Markov chain $Y - X - Z$, we have $I(X; Y \mid Z) = 0$
  ($X - Z - Y$ Markov) and $I(Z; Y) = I(X; Y)$, so $Z$ is a sufficient statistic for $Y$.
- `iSup_encoder_toReal_mutualInfoRV_eq_iff`,
  `iSup_encoder_toReal_mutualInfoRV_eq_iff_exists_sufficient`,
  `iSup_encoder_toReal_mutualInfoRV_eq_of_condEntropy_eq_zero`:
  **Theorem 2 (supremum attainment equivalence)**:
  for arbitrary finite feature, target, and latent spaces,
  $\sup_{\kappa} (I(Z; Y))_{\mathrm{real}} = H(Y)$ if and only if there exists an encoder
  $\kappa$ with $H(Y \mid Z) = 0$ (equivalently $Y =_{\mathrm{a.e.}} g \circ Z$,
  $I(X; Y \mid Z) = 0$, and $I(Z; Y) = I(X; Y)$).

## Source correspondence

- `main_paper2.tex` lines 364–409 (Appendix C, Theorem 2):
  `iSup_encoder_toReal_mutualInfoRV_le`, `iSup_encoder_gibObjectiveEReal_top_eq`,
  `iSup_encoder_gibObjectiveEReal_top_le`, `toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff`,
  `sufficient_statistic_of_condEntropy_eq_zero`, `iSup_encoder_toReal_mutualInfoRV_eq_iff`,
  `iSup_encoder_toReal_mutualInfoRV_eq_iff_exists_sufficient`,
  `iSup_encoder_toReal_mutualInfoRV_eq_of_condEntropy_eq_zero`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2509_26327

open MeasureTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

section Characterization

variable {Ω η ζ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace η] [Fintype η] [MeasurableSingletonClass η]
  [MeasurableSpace ζ] [MeasurableSingletonClass ζ]

/-- Elementary information inequality: for discrete random variables $(Z, Y)$ on a probability
space $(\Omega, P)$, $(I(Z; Y))_{\mathrm{real}} \le H(Y)$ (Appendix C, line 387). -/
theorem toReal_mutualInfoRV_le_shannonEntropyRVReal [Finite ζ]
    (Z : Ω → ζ) (Y : Ω → η) (P : Measure Ω) [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    (mutualInfoRV Z Y P).toReal ≤ shannonEntropyRVReal Y P :=
  PaperLib.InformationTheory.toReal_mutualInfoRV_le_shannonEntropyRVReal hZ hY

/-- For discrete random variables $(Z, Y)$, equality $(I(Z; Y))_{\mathrm{real}} = H(Y)$ holds
if and only if the conditional entropy $H(Y \mid Z) = 0$ (Appendix C, lines 394–405). -/
theorem toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff_condEntropy_eq_zero [Fintype ζ]
    (Z : Ω → ζ) (Y : Ω → η) (P : Measure Ω) [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    (mutualInfoRV Z Y P).toReal = shannonEntropyRVReal Y P ↔ condEntropyRVReal Y Z P = 0 :=
  PaperLib.InformationTheory.toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff_condEntropy_eq_zero
    hZ hY

/-- Conditional entropy $H(Y \mid Z) = 0$ holds if and only if $Y$ is almost surely a
deterministic function of $Z$, i.e., $\exists g : \mathcal{Z} \to \mathcal{Y}$ with
$Y(\omega) = g(Z(\omega))$ for $P$-almost every $\omega$ (Appendix C, lines 379, 394–405). -/
theorem condEntropyRVReal_eq_zero_iff_ae_deterministic [Fintype ζ]
    (Z : Ω → ζ) (Y : Ω → η) (P : Measure Ω) [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    condEntropyRVReal Y Z P = 0 ↔ ∃ g : ζ → η, Y =ᵐ[P] g ∘ Z :=
  PaperLib.InformationTheory.condEntropyRVReal_eq_zero_iff_ae_deterministic hY hZ

/-- **Theorem 2 (equality characterization)**:
$(I(Z; Y))_{\mathrm{real}} = H(Y)$ if and only if $H(Y \mid Z) = 0$, equivalently $Y$ is almost
surely a deterministic function of $Z$ (Appendix C, lines 378–380). -/
theorem toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff [Finite ζ]
    (Z : Ω → ζ) (Y : Ω → η) (P : Measure Ω) [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    (mutualInfoRV Z Y P).toReal = shannonEntropyRVReal Y P ↔
      ∃ g : ζ → η, Y =ᵐ[P] g ∘ Z :=
  PaperLib.InformationTheory.toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff hZ hY

/-- **Theorem 2 (sufficient statistic consequence)**:
when $H(Y \mid Z) = 0$ (i.e. $Y$ is a.s. deterministic in $Z$), the Markov chain $X - Z - Y$
holds ($I(X; Y \mid Z) = 0$); if in addition $Y - X - Z$ is a Markov chain
($I(Y; Z \mid X) = 0$), then $I(Z; Y) = I(X; Y)$, so $Z$ is a sufficient statistic for $Y$
relative to $X$ (Appendix C, line 380). -/
theorem sufficient_statistic_of_condEntropy_eq_zero
    {ι : Type*} [MeasurableSpace ι] [StandardBorelSpace ι] [Nonempty ι]
    [Nonempty η] [StandardBorelSpace η] [Fintype ζ] [StandardBorelSpace ζ] [Nonempty ζ]
    (X : Ω → ι) (Z : Ω → ζ) (Y : Ω → η) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P)
    (hH : condEntropyRVReal Y Z P = 0) :
    condMutualInfoRV X Y Z P = 0 ∧
      (condMutualInfoRV Y Z X P = 0 → mutualInfoRV Z Y P = mutualInfoRV X Y P) := by
  refine ⟨?_, fun hYXZ ↦
    (PaperLib.InformationTheory.sufficient_statistic_of_condEntropy_eq_zero hX hY hZ hYXZ hH).2⟩
  obtain ⟨g, hg⟩ := (condEntropyRVReal_eq_zero_iff_ae_deterministic Z Y P hZ hY).1 hH
  rw [condMutualInfoRV_comm hX hY hZ, condMutualInfoRV_congr hg .rfl .rfl,
    condMutualInfoRV_comp_eq_zero hZ Measurable.of_discrete hX]

end Characterization

section EncoderDef

variable {η ζ : Type*} [MeasurableSpace η] [MeasurableSpace ζ]

/-- The joint probability measure on $(\mathcal{X} \times \mathcal{Y}) \times \mathcal{Z}$
induced by a source distribution $\rho = P_{\mathcal{X}, Y}$ and a stochastic encoder Markov
kernel $\kappa = P_{Z \mid \mathcal{X}}$ (Appendix C, Theorem 2). -/
public noncomputable abbrev encoderJointMeasure
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (ρ : Measure ((∀ i : Fin (n + 1), α i) × η))
    (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ) :
    Measure (((∀ i : Fin (n + 1), α i) × η) × ζ) :=
  PaperLib.InformationTheory.encoderJointMeasure ρ κ

/-- Unfolding lemma for `encoderJointMeasure`. -/
lemma encoderJointMeasure_def
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (ρ : Measure ((∀ i : Fin (n + 1), α i) × η))
    (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ) :
    encoderJointMeasure ρ κ = ρ ⊗ₘ (κ.comap Prod.fst measurable_fst) :=
  PaperLib.InformationTheory.encoderJointMeasure_def ρ κ

/-- `encoderJointMeasure ρ κ` is a probability measure whenever `ρ` is a probability measure
and `κ` is a Markov kernel. -/
instance instIsProbabilityMeasureEncoderJointMeasure
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (ρ : Measure ((∀ i : Fin (n + 1), α i) × η)) [IsProbabilityMeasure ρ]
    (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ) [ProbabilityTheory.IsMarkovKernel κ] :
    IsProbabilityMeasure (encoderJointMeasure ρ κ) :=
  PaperLib.InformationTheory.instIsProbabilityMeasureEncoderJointMeasure ρ κ

/-- Under `encoderJointMeasure ρ κ`, the target marginal $Y$ has entropy equal to
`shannonEntropyReal ρ.snd`, independent of the encoder $\kappa$. -/
theorem shannonEntropyRVReal_snd_encoderJointMeasure [Fintype η]
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (ρ : Measure ((∀ i : Fin (n + 1), α i) × η)) [IsProbabilityMeasure ρ]
    (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ) [ProbabilityTheory.IsMarkovKernel κ] :
    shannonEntropyRVReal (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.1.2)
      (encoderJointMeasure ρ κ) = shannonEntropyReal ρ.snd :=
  PaperLib.InformationTheory.shannonEntropyRVReal_snd_encoderJointMeasure ρ κ

/-- **Theorem 2 (supremum bound at $\beta = \infty$)**:
for any source law $\rho = P_{\mathcal{X}, Y}$, at $\beta = \infty$ we have
$\mathcal{J}_\infty(\kappa) = I(Z; Y)$ for every encoder $\kappa$ and
$$\sup_{\kappa} (I(Z; Y))_{\mathrm{real}} \le H(Y).$$ -/
theorem iSup_encoder_toReal_mutualInfoRV_le
    [Fintype η] [MeasurableSingletonClass η]
    [Finite ζ] [MeasurableSingletonClass ζ]
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (ρ : Measure ((∀ i : Fin (n + 1), α i) × η)) [IsProbabilityMeasure ρ] :
    (⨆ (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ)
        (_ : ProbabilityTheory.IsMarkovKernel κ),
      (mutualInfoRV
        (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.2)
        (fun ω ↦ ω.1.2)
        (encoderJointMeasure ρ κ)).toReal) ≤
      shannonEntropyReal ρ.snd :=
  PaperLib.InformationTheory.iSup_encoder_toReal_mutualInfoRV_le ρ

/-- **Theorem 2 ($\mathcal{J}_\infty$ supremum reduction, Appendix C)**:
at $\beta = \infty$ (`⊤`), the penalty term of `gibObjectiveEReal` vanishes for any auxiliary
variable $Q$, so $\sup_{\kappa} \mathcal{J}_\infty(\kappa) = \sup_{\kappa} I(Z; Y)$ in
$\overline{\mathbb{R}}$. -/
theorem iSup_encoder_gibObjectiveEReal_top_eq
    {γ : Type*} [MeasurableSpace γ]
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (ρ : Measure ((∀ i : Fin (n + 1), α i) × η))
    (Q : (((∀ i : Fin (n + 1), α i) × η) × ζ) → γ) :
    (⨆ (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ)
        (_ : ProbabilityTheory.IsMarkovKernel κ),
      gibObjectiveEReal
        (fun i (ω : ((∀ j : Fin (n + 1), α j) × η) × ζ) ↦ ω.1.1 i)
        (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) Q (encoderJointMeasure ρ κ) ⊤) =
      ⨆ (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ)
          (_ : ProbabilityTheory.IsMarkovKernel κ),
        (mutualInfoRV
          (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.2)
          (fun ω ↦ ω.1.2)
          (encoderJointMeasure ρ κ) : EReal) := by
  simp_rw [gibObjectiveEReal_top]

/-- **Theorem 2 ($\mathcal{J}_\infty$ supremum upper bound, Appendix C)**:
at $\beta = \infty$ (`⊤`), for any source law $\rho = P_{\mathcal{X}, Y}$ and any $Q$,
$$\sup_{\kappa} \mathcal{J}_\infty(\kappa) = \sup_{\kappa} I(Z; Y) \le H(Y)$$
in $\overline{\mathbb{R}}$. -/
theorem iSup_encoder_gibObjectiveEReal_top_le
    {γ : Type*} [MeasurableSpace γ]
    [Fintype η] [MeasurableSingletonClass η]
    [Finite ζ] [MeasurableSingletonClass ζ]
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (ρ : Measure ((∀ i : Fin (n + 1), α i) × η)) [IsProbabilityMeasure ρ]
    (Q : (((∀ i : Fin (n + 1), α i) × η) × ζ) → γ) :
    (⨆ (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ)
        (_ : ProbabilityTheory.IsMarkovKernel κ),
      gibObjectiveEReal
        (fun i (ω : ((∀ j : Fin (n + 1), α j) × η) × ζ) ↦ ω.1.1 i)
        (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) Q (encoderJointMeasure ρ κ) ⊤) ≤
      (ENNReal.ofReal (shannonEntropyReal ρ.snd) : EReal) := by
  let _ : Fintype ζ := Fintype.ofFinite ζ
  rw [iSup_encoder_gibObjectiveEReal_top_eq]
  refine iSup₂_le fun κ hκ ↦ ?_
  have hfin : mutualInfoRV
      (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.2)
      (fun ω ↦ ω.1.2)
      (encoderJointMeasure ρ κ) ≠ ⊤ :=
    mutualInfoRV_ne_top_of_fintype _ _ (encoderJointMeasure ρ κ)
  have hle : (mutualInfoRV
      (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.2)
      (fun ω ↦ ω.1.2)
      (encoderJointMeasure ρ κ)).toReal ≤ shannonEntropyReal ρ.snd := by
    have h1 := toReal_mutualInfoRV_le_shannonEntropyRVReal
      (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.2)
      (fun ω ↦ ω.1.2)
      (encoderJointMeasure ρ κ)
      measurable_snd.aemeasurable
      measurable_fst.snd.aemeasurable
    rwa [shannonEntropyRVReal_snd_encoderJointMeasure ρ κ] at h1
  rw [← ENNReal.ofReal_toReal hfin]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ENNReal.ofReal_le_ofReal hle)

end EncoderDef

section EncoderOptimization

variable {η ζ : Type*}
  [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
  [MeasurableSpace ζ] [StandardBorelSpace ζ] [Nonempty ζ]

/-- Under `encoderJointMeasure ρ κ`, the conditional independence $Y \perp\!\!\!\perp Z \mid X$
holds (`condMutualInfoRV Y Z X = 0`), expressing the Markov chain $Y - X - Z$. -/
theorem condMutualInfoRV_encoder_markov
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (ρ : Measure ((∀ i : Fin (n + 1), α i) × η)) [IsProbabilityMeasure ρ]
    (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ) [ProbabilityTheory.IsMarkovKernel κ] :
    condMutualInfoRV
      (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.1.2)
      (fun ω ↦ ω.2)
      (fun ω ↦ ω.1.1)
      (encoderJointMeasure ρ κ) = 0 :=
  PaperLib.InformationTheory.condMutualInfoRV_encoder_markov ρ κ

end EncoderOptimization

section SupremumAttainment

variable {η ζ : Type*} [MeasurableSpace η] [MeasurableSpace ζ]

/-- **Theorem 2 (supremum attainment equivalence)**:
for any finite feature space $\mathcal{X}$, finite target space $\mathcal{Y}$, and finite
nonempty latent space $\mathcal{Z}$, the supremum $\sup_{\kappa} (I(Z; Y))_{\mathrm{real}}$
over all stochastic encoders equals $H(Y)$ if and only if there exists a Markov encoder
$\kappa$ attaining $(I(Z; Y))_{\mathrm{real}} = H(Y)$. -/
theorem iSup_encoder_toReal_mutualInfoRV_eq_iff
    [Fintype η] [MeasurableSingletonClass η]
    [Finite ζ] [MeasurableSingletonClass ζ] [Nonempty ζ]
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Finite (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (ρ : Measure ((∀ i : Fin (n + 1), α i) × η)) [IsProbabilityMeasure ρ] :
    (⨆ (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ)
        (_ : ProbabilityTheory.IsMarkovKernel κ),
      (mutualInfoRV
        (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.2)
        (fun ω ↦ ω.1.2)
        (encoderJointMeasure ρ κ)).toReal) = shannonEntropyReal ρ.snd ↔
      ∃ κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ,
        ProbabilityTheory.IsMarkovKernel κ ∧
        (mutualInfoRV
          (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.2)
          (fun ω ↦ ω.1.2)
          (encoderJointMeasure ρ κ)).toReal = shannonEntropyReal ρ.snd :=
  PaperLib.InformationTheory.iSup_encoder_toReal_mutualInfoRV_eq_iff ρ

/-- **Theorem 2 (supremum attainment and sufficiency equivalence)**:
for any finite standard Borel feature space $\mathcal{X}$, target space $\mathcal{Y}$, and
nonempty latent space $\mathcal{Z}$, $\sup_{\kappa} (I(Z; Y))_{\mathrm{real}} = H(Y)$ if and
only if there exists a Markov encoder $\kappa$ under which $H(Y \mid Z) = 0$,
$Y =_{\mathrm{a.e.}} g \circ Z$ for some $g : \mathcal{Z} \to \mathcal{Y}$, $I(X; Y \mid Z) = 0$,
and $I(Z; Y) = I(X; Y)$. -/
theorem iSup_encoder_toReal_mutualInfoRV_eq_iff_exists_sufficient
    [Fintype η] [MeasurableSingletonClass η] [StandardBorelSpace η] [Nonempty η]
    [Fintype ζ] [MeasurableSingletonClass ζ] [StandardBorelSpace ζ] [Nonempty ζ]
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Finite (α i)] [∀ i, MeasurableSingletonClass (α i)]
    [∀ i, StandardBorelSpace (α i)] [∀ i, Nonempty (α i)]
    (ρ : Measure ((∀ i : Fin (n + 1), α i) × η)) [IsProbabilityMeasure ρ] :
    (⨆ (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ)
        (_ : ProbabilityTheory.IsMarkovKernel κ),
      (mutualInfoRV
        (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.2)
        (fun ω ↦ ω.1.2)
        (encoderJointMeasure ρ κ)).toReal) = shannonEntropyReal ρ.snd ↔
      ∃ (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ)
        (_ : ProbabilityTheory.IsMarkovKernel κ),
        condEntropyRVReal
          (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.1.2)
          (fun ω ↦ ω.2)
          (encoderJointMeasure ρ κ) = 0 ∧
        (∃ g : ζ → η,
          (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.1.2) =ᵐ[encoderJointMeasure ρ κ]
            g ∘ fun ω ↦ ω.2) ∧
        condMutualInfoRV
          (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.1.1)
          (fun ω ↦ ω.1.2)
          (fun ω ↦ ω.2)
          (encoderJointMeasure ρ κ) = 0 ∧
        mutualInfoRV
          (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.2)
          (fun ω ↦ ω.1.2)
          (encoderJointMeasure ρ κ) =
          mutualInfoRV
            (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.1.1)
            (fun ω ↦ ω.1.2)
            (encoderJointMeasure ρ κ) :=
  PaperLib.InformationTheory.iSup_encoder_toReal_mutualInfoRV_eq_iff_exists_sufficient ρ

/-- **Theorem 2 (deterministic attainment when $H_\rho(Y \mid X) = 0$)**:
if $H_\rho(Y \mid X) = 0$ and $e : \mathcal{Y} \to \mathcal{Z}$ is injective, then
$\sup_{\kappa} (I(Z; Y))_{\mathrm{real}} = H(Y)$. -/
theorem iSup_encoder_toReal_mutualInfoRV_eq_of_condEntropy_eq_zero
    [Fintype η] [MeasurableSingletonClass η]
    [Finite ζ] [MeasurableSingletonClass ζ]
    {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Fintype (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (ρ : Measure ((∀ i : Fin (n + 1), α i) × η)) [IsProbabilityMeasure ρ]
    (hH : condEntropyRVReal (fun ω ↦ ω.2) (fun ω ↦ ω.1) ρ = 0)
    {e : η → ζ} (he : Function.Injective e) :
    (⨆ (κ : ProbabilityTheory.Kernel (∀ i : Fin (n + 1), α i) ζ)
        (_ : ProbabilityTheory.IsMarkovKernel κ),
      (mutualInfoRV
        (fun ω : ((∀ i : Fin (n + 1), α i) × η) × ζ ↦ ω.2)
        (fun ω ↦ ω.1.2)
        (encoderJointMeasure ρ κ)).toReal) = shannonEntropyReal ρ.snd :=
  PaperLib.InformationTheory.iSup_encoder_toReal_mutualInfoRV_eq_of_condEntropy_eq_zero ρ hH he

end SupremumAttainment

end Papers.arxiv_2509_26327
