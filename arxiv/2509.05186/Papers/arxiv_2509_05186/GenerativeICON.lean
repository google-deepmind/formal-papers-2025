module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin J. Zhang, Siting Liu, Stanley J.
   Osher, Markos A. Katsoulakis, "Probabilistic operator learning: generative modeling and
   uncertainty quantification for foundation models of differential equations", arXiv:2509.05186
   (v2), https://arxiv.org/abs/2509.05186v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.AtomlessTransport
public import Mathlib.Probability.Kernel.Representation
public import Papers.arxiv_2509_05186.ProbabilisticICON

/-!
# Generative In-Context Operator Learning and Variational $(f, \Gamma)$-Divergence GANs

This module formalizes Section 4 of Benjamin J. Zhang, Siting Liu, Stanley J. Osher, and
Markos A. Katsoulakis, *"Probabilistic operator learning: generative modeling and uncertainty
quantification for foundation models of differential equations"* (`arXiv:2509.05186v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_05186.IsCondGenerativeMap`,
  `Papers.arxiv_2509_05186.IsGenICON`: conditional generative models pushing a reference measure
  $\mathbb{P}_x$ forward fiberwise to a target conditional kernel $\kappa$, and their
  specialization to generative in-context operator networks (GenICON).
- `Papers.arxiv_2509_05186.exists_isCondGenerativeMap`,
  `Papers.arxiv_2509_05186.exists_isCondGenerativeMap_of_banach`,
  `Papers.arxiv_2509_05186.exists_isGenICON_of_isAtomless`,
  `Papers.arxiv_2509_05186.exists_isGenICON`,
  `Papers.arxiv_2509_05186.exists_isGenICON_posteriorPredictiveKernel`,
  `Papers.arxiv_2509_05186.exists_isGenICON_iconCondKernel`,
  `Papers.arxiv_2509_05186.IsGenICON.map_ae_eq_iconCondKernel_of_posteriorPredictiveKernel`:
  existence of conditional generative models and generative ICONs on infinite-dimensional
  separable Banach spaces and arbitrary atomless reference probability spaces via measure
  isomorphism to `[0, 1]` and the kernel representation lemma.
- `Papers.arxiv_2509_05186.integral_genICON_eq_iconRegressionOp`,
  `Papers.arxiv_2509_05186.integrable_genICON_iff`,
  `Papers.arxiv_2509_05186.integral_genICON_comp_fst_ae_eq_condExp`,
  `Papers.arxiv_2509_05186.integral_genICON_posteriorPredictive_ae_eq_condExp`,
  `Papers.arxiv_2509_05186.integral_observable_genICON_eq`,
  `Papers.arxiv_2509_05186.iconPredictiveVariance`,
  `Papers.arxiv_2509_05186.predictiveVariance_genICON_eq`: expectation of GenICON with respect
  to the reference measure recovers the optimal $L^2$ ICON conditional expectation operator
  $\mathcal{T}^\star$, together with observable expectation and predictive variance identities for
  uncertainty quantification.
- `Papers.arxiv_2509_05186.genCondKernel`,
  `Papers.arxiv_2509_05186.genJointMeasure`,
  `Papers.arxiv_2509_05186.klGenerator`,
  `Papers.arxiv_2509_05186.klFenchelDual`,
  `Papers.arxiv_2509_05186.le_klFenchelDual`,
  `Papers.arxiv_2509_05186.isGreatest_klFenchelDual`,
  `Papers.arxiv_2509_05186.fGammaPayoff`,
  `Papers.arxiv_2509_05186.fGammaDivergence`,
  `Papers.arxiv_2509_05186.integral_genJointMeasure`,
  `Papers.arxiv_2509_05186.fGammaPayoff_compProd_genJointMeasure`,
  `Papers.arxiv_2509_05186.empiricalGenICONPayoff`,
  `Papers.arxiv_2509_05186.oneSidedGradPenalty`,
  `Papers.arxiv_2509_05186.penalizedEmpiricalKLGenICONPayoff`: generator-induced conditional
  kernels and joint measures, Fenchel duality for the forward KL generator $f(x) = x \log x$ with
  $f^\star(p) = e^{p-1}$, variational $(f, \Gamma)$-divergence disintegration and generator
  reparametrization, empirical minimax objective, and one-sided Lipschitz gradient penalty.

## Source correspondence

- `plaindraft.tex`, Section 4 (`\label{sec:genicon}`, lines
  454–593):
  - Subsection 4.1 (`\label{thm:genicon_existence}`, lines 458–536): `IsCondGenerativeMap`,
    `IsGenICON`,
    `exists_isCondGenerativeMap`, `exists_isCondGenerativeMap_of_banach`,
    `exists_isGenICON_of_isAtomless`, `exists_isGenICON`,
    `exists_isGenICON_posteriorPredictiveKernel`, `exists_isGenICON_iconCondKernel`,
    `IsGenICON.map_ae_eq_iconCondKernel_of_posteriorPredictiveKernel`,
    `integral_genICON_eq_iconRegressionOp`, `integrable_genICON_iff`,
    `integral_genICON_comp_fst_ae_eq_condExp`,
    `integral_genICON_posteriorPredictive_ae_eq_condExp`,
    `integral_observable_genICON_eq`, `iconPredictiveVariance`,
    `predictiveVariance_genICON_eq`.
  - Subsection 4.2 (`\label{sec:icon_gan}`, equations (546), (552), (556), (566)–(571), (587),
    lines 539–592): `genCondKernel`,
    `genJointMeasure`, `fst_genJointMeasure`, `genJointMeasure_eq_compProd_of_isCondGenerativeMap`,
    `klGenerator`, `klFenchelDual`, `le_klFenchelDual`, `eq_klFenchelDual_iff`,
    `klFenchelDual_attainment`, `isGreatest_klFenchelDual`, `sSup_klFenchelDual`,
    `fGammaPayoff`, `fGammaDivergence`, `integral_genJointMeasure`,
    `fGammaPayoff_compProd_genJointMeasure`, `fGammaPayoff_self_klFenchelDual_nonpos`,
    `fGammaPayoff_klFenchelDual_const_one`, `empiricalGenICONPayoff`,
    `oneSidedGradPenalty`, `oneSidedGradPenalty_nonneg`, `oneSidedGradPenalty_eq_zero_iff`,
    `penalizedEmpiricalKLGenICONPayoff`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology RealInnerProductSpace ProbabilityTheory unitInterval

namespace Papers.arxiv_2509_05186

/-! ### Subsection 4.1: Conditional Generative Models and Generative ICON -/

section ConditionalGenerativeModels

variable {X W H Y Z : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace H] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A map $\mathcal{G} : X \times W \to Z$ is a conditional generative model for a target
conditional distribution kernel $\kappa : \mathrm{Kernel}\;W\;Z$ with respect to a reference
measure $\mathbb{P}_x$ on $X$ if $\mathcal{G}$ is jointly measurable and for every conditioning
input $w \in W$, pushing $\mathbb{P}_x$ forward under $x \mapsto \mathcal{G}(x, w)$ yields
$\kappa(w)$. -/
def IsCondGenerativeMap (P_x : Measure X) (κ : Kernel W Z) (G : X × W → Z) : Prop :=
  Measurable G ∧ ∀ w : W, P_x.map (fun x ↦ G (x, w)) = κ w

theorem isCondGenerativeMap_def (P_x : Measure X) (κ : Kernel W Z) (G : X × W → Z) :
    IsCondGenerativeMap P_x κ G =
      (Measurable G ∧ ∀ w : W, P_x.map (fun x ↦ G (x, w)) = κ w) := rfl

@[simp, grind =]
theorem isCondGenerativeMap_iff (P_x : Measure X) (κ : Kernel W Z) (G : X × W → Z) :
    IsCondGenerativeMap P_x κ G ↔
      Measurable G ∧ ∀ w : W, P_x.map (fun x ↦ G (x, w)) = κ w := Iff.rfl

/-- Joint measurability of a conditional generative model $\mathcal{G} : X \times W \to Z$. -/
theorem IsCondGenerativeMap.measurable {P_x : Measure X} {κ : Kernel W Z} {G : X × W → Z}
    (hG : IsCondGenerativeMap P_x κ G) : Measurable G :=
  hG.1

/-- For each fixed conditioning input $w \in W$, the slice $x \mapsto \mathcal{G}(x, w)$ of a
conditional generative model is measurable. -/
theorem IsCondGenerativeMap.measurable_left {P_x : Measure X} {κ : Kernel W Z} {G : X × W → Z}
    (hG : IsCondGenerativeMap P_x κ G) (w : W) : Measurable (fun x ↦ G (x, w)) :=
  hG.1.comp measurable_prodMk_right

/-- For each fixed reference sample $x \in X$, the deterministic operator
$w \mapsto \mathcal{G}(x, w)$ induced by a conditional generative model is measurable. -/
theorem IsCondGenerativeMap.measurable_right {P_x : Measure X} {κ : Kernel W Z} {G : X × W → Z}
    (hG : IsCondGenerativeMap P_x κ G) (x : X) : Measurable (fun w ↦ G (x, w)) :=
  hG.1.comp measurable_prodMk_left

/-- Fiberwise pushforward property $\mathcal{G}(\cdot, w)_\sharp \mathbb{P}_x = \kappa(w)$ of a
conditional generative model. -/
theorem IsCondGenerativeMap.map_eq {P_x : Measure X} {κ : Kernel W Z} {G : X × W → Z}
    (hG : IsCondGenerativeMap P_x κ G) (w : W) :
    P_x.map (fun x ↦ G (x, w)) = κ w :=
  hG.2 w

/-- A map $\mathcal{G} : H \times Y \times (\mathrm{Fin}\;N \to Y \times Z) \to Z$ is a generative
in-context operator network (GenICON) for a predictive kernel
$\kappa : \mathrm{Kernel}\;(Y \times (\mathrm{Fin}\;N \to Y \times Z))\;Z$ with respect to a
reference measure $\mathbb{P}_\eta$ on $H$ if $\mathcal{G}$ is jointly measurable and for every
prompt $(y^J, c) \in Y \times (\mathrm{Fin}\;N \to Y \times Z)$, the pushforward of
$\mathbb{P}_\eta$ under $\eta \mapsto \mathcal{G}(\eta, y^J, c)$ equals $\kappa(y^J, c)$. -/
def IsGenICON {N : ℕ} (P_η : Measure H) (κ : Kernel (Y × (Fin N → Y × Z)) Z)
    (G : H × Y × (Fin N → Y × Z) → Z) : Prop :=
  Measurable G ∧
    ∀ (yJ : Y) (c : Fin N → Y × Z), P_η.map (fun η ↦ G (η, yJ, c)) = κ (yJ, c)

theorem isGenICON_def {N : ℕ} (P_η : Measure H) (κ : Kernel (Y × (Fin N → Y × Z)) Z)
    (G : H × Y × (Fin N → Y × Z) → Z) :
    IsGenICON P_η κ G =
      (Measurable G ∧
        ∀ (yJ : Y) (c : Fin N → Y × Z), P_η.map (fun η ↦ G (η, yJ, c)) = κ (yJ, c)) := rfl

@[simp, grind =]
theorem isGenICON_iff {N : ℕ} (P_η : Measure H) (κ : Kernel (Y × (Fin N → Y × Z)) Z)
    (G : H × Y × (Fin N → Y × Z) → Z) :
    IsGenICON P_η κ G ↔
      Measurable G ∧
        ∀ (yJ : Y) (c : Fin N → Y × Z), P_η.map (fun η ↦ G (η, yJ, c)) = κ (yJ, c) := Iff.rfl

/-- `IsGenICON P_η κ G` is equivalent to `IsCondGenerativeMap P_η κ G` with conditioning space
$W = Y \times (\mathrm{Fin}\;N \to Y \times Z)$. -/
theorem isGenICON_iff_isCondGenerativeMap {N : ℕ} (P_η : Measure H)
    (κ : Kernel (Y × (Fin N → Y × Z)) Z) (G : H × Y × (Fin N → Y × Z) → Z) :
    IsGenICON P_η κ G ↔ IsCondGenerativeMap P_η κ G := by
  simp only [isGenICON_iff, isCondGenerativeMap_iff, Prod.forall]

/-- Equivalence between `IsGenICON P_η κ` and `IsCondGenerativeMap P_η κ` under the product
associativity measurable equivalence
$(H \times Y) \times (\mathrm{Fin}\;N \to Y \times Z) \simeq_{\mathrm{m}}
H \times (Y \times (\mathrm{Fin}\;N \to Y \times Z))$. -/
theorem isGenICON_iff_isCondGenerativeMap_prodAssoc {N : ℕ} (P_η : Measure H)
    (κ : Kernel (Y × (Fin N → Y × Z)) Z)
    (G : (H × Y) × (Fin N → Y × Z) → Z) :
    IsGenICON P_η κ (G ∘ (MeasurableEquiv.prodAssoc).symm) ↔
      IsCondGenerativeMap P_η κ (G ∘ (MeasurableEquiv.prodAssoc).symm) :=
  isGenICON_iff_isCondGenerativeMap P_η κ (G ∘ (MeasurableEquiv.prodAssoc).symm)

/-- Joint measurability of a generative ICON $\mathcal{G}$. -/
theorem IsGenICON.measurable {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η κ G) : Measurable G :=
  hG.1

/-- Viewing a generative ICON as a conditional generative model on prompt space
$Y \times (\mathrm{Fin}\;N \to Y \times Z)$. -/
theorem IsGenICON.isCondGenerativeMap {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η κ G) : IsCondGenerativeMap P_η κ G :=
  (isGenICON_iff_isCondGenerativeMap P_η κ G).mp hG

/-- Viewing a conditional generative model on prompt space
$Y \times (\mathrm{Fin}\;N \to Y \times Z)$ as a generative ICON. -/
theorem IsCondGenerativeMap.isGenICON {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsCondGenerativeMap P_η κ G) : IsGenICON P_η κ G :=
  (isGenICON_iff_isCondGenerativeMap P_η κ G).mpr hG

/-- For each fixed prompt $(y^J, c)$, the reference-noise slice
$\eta \mapsto \mathcal{G}(\eta, y^J, c)$ of a generative ICON is measurable. -/
theorem IsGenICON.measurable_left {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η κ G) (yJ : Y) (c : Fin N → Y × Z) :
    Measurable (fun η ↦ G (η, yJ, c)) :=
  hG.isCondGenerativeMap.measurable_left (yJ, c)

/-- For each fixed reference draw $\eta \in H$, the sample operator
$(y^J, c) \mapsto \mathcal{G}(\eta, y^J, c)$ is measurable. -/
theorem IsGenICON.measurable_sampleOp {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η κ G) (η : H) :
    Measurable (fun w : Y × (Fin N → Y × Z) ↦ G (η, w.1, w.2)) :=
  hG.isCondGenerativeMap.measurable_right η

/-- Fiberwise pushforward identity
$\mathcal{G}(\cdot, y^J, c)_\sharp \mathbb{P}_\eta = \kappa(y^J, c)$ of a generative ICON. -/
theorem IsGenICON.map_eq {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η κ G) (yJ : Y) (c : Fin N → Y × Z) :
    P_η.map (fun η ↦ G (η, yJ, c)) = κ (yJ, c) :=
  hG.2 yJ c

end ConditionalGenerativeModels

/-! ### Existence of Conditional Generative Models and Generative ICON in Infinite Dimensions -/

section ExistenceOfGenICON

/-- **Existence of Conditional Generative Models in Arbitrary Dimensions**:
for any atomless reference probability space $(H, \mathbb{P}_\eta)$, any measurable conditioning
space $W$, and any Markov kernel $\kappa : \mathrm{Kernel}\;W\;Z$ into a nonempty standard Borel
space $Z$, there exists a conditional generative model $\mathcal{G} : H \times W \to Z$ satisfying
`IsCondGenerativeMap P_η κ G`.

The proof follows the two-step construction via the unit interval $[0, 1]$:
1. Transport the atomless reference measure $\mathbb{P}_\eta$ to the uniform measure on $[0, 1]$
   via a measurable map $\tau : H \to [0, 1]$ with
   $\tau_\sharp \mathbb{P}_\eta = \mathbb{U}_{[0,1]}$.
2. Represent the Markov kernel $\kappa$ by a jointly measurable map $f : W \to [0, 1] \to Z$ such
   that $f(w, \cdot)_\sharp \mathbb{U}_{[0,1]} = \kappa(w)$ for all $w \in W$, and set
   $\mathcal{G}(\eta, w) = f(w, \tau(\eta))$. -/
theorem exists_isCondGenerativeMap {H W Z : Type*}
    [MeasurableSpace H] [MeasurableSpace W] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    (P_η : Measure H) [IsProbabilityMeasure P_η] [IsAtomless P_η]
    (κ : Kernel W Z) [IsMarkovKernel κ] :
    ∃ G : H × W → Z, IsCondGenerativeMap P_η κ G := by
  obtain ⟨τ, hτ⟩ :=
    MeasureTheory.IsAtomless.exists_measurePreserving P_η (volume : Measure I)
  obtain ⟨f, hf_meas, hf_map⟩ :=
    ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval κ
  refine ⟨fun p ↦ f p.2 (τ p.1), ?_, fun w ↦ ?_⟩
  · exact hf_meas.comp (measurable_snd.prodMk (hτ.measurable.comp measurable_fst))
  · have hcomp : (fun η ↦ f w (τ η)) = (f w) ∘ τ := rfl
    rw [hcomp, ← Measure.map_map hf_meas.of_uncurry_left hτ.measurable, hτ.map_eq, hf_map w]

/-- **Existence of Conditional Generative Models on Separable Banach Spaces**:
if $H$ is a separable complete normed group equipped with a non-atomic reference probability
measure $\mathbb{P}_\eta$ (`[NullSingletonClass P_η]`), $W$ is any measurable conditioning space,
and $Z$ is a separable complete normed group, then every Markov kernel
$\kappa : \mathrm{Kernel}\;W\;Z$ admits a conditional generative model
$\mathcal{G} : H \times W \to Z$. -/
theorem exists_isCondGenerativeMap_of_banach {H W Z : Type*}
    [NormedAddCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace W]
    [NormedAddCommGroup Z] [CompleteSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (P_η : Measure H) [IsProbabilityMeasure P_η] [NullSingletonClass P_η]
    (κ : Kernel W Z) [IsMarkovKernel κ] :
    ∃ G : H × W → Z, IsCondGenerativeMap P_η κ G := by
  have : IsAtomless P_η := isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact exists_isCondGenerativeMap P_η κ

/-- **Existence of Generative ICON on General Atomless Reference Spaces**:
for any atomless reference probability space $(H, \mathbb{P}_\eta)$, any measurable spaces $Y, Z$
with $Z$ a nonempty standard Borel space, and any Markov predictive kernel
$\kappa : \mathrm{Kernel}\;(Y \times (\mathrm{Fin}\;N \to Y \times Z))\;Z$, there exists a
generative ICON $\mathcal{G} : H \times Y \times (\mathrm{Fin}\;N \to Y \times Z) \to Z$ satisfying
`IsGenICON P_η κ G`. -/
theorem exists_isGenICON_of_isAtomless {H Y Z : Type*}
    [MeasurableSpace H] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {N : ℕ}
    (P_η : Measure H) [IsProbabilityMeasure P_η] [IsAtomless P_η]
    (κ : Kernel (Y × (Fin N → Y × Z)) Z) [IsMarkovKernel κ] :
    ∃ G : H × Y × (Fin N → Y × Z) → Z, IsGenICON P_η κ G := by
  obtain ⟨G, hG⟩ := exists_isCondGenerativeMap P_η κ
  exact ⟨G, hG.isGenICON⟩

/-- **Existence of Generative ICON on Separable Banach Spaces**:
let $H, Z$ be separable Banach spaces, $Y$ be a measurable space, and $\mathbb{P}_\eta$ be a
non-atomic probability measure on $H$ (`[NullSingletonClass P_η]`). For any Markov predictive
kernel $\kappa : \mathrm{Kernel}\;(Y \times (\mathrm{Fin}\;N \to Y \times Z))\;Z$, there exists a
measurable map $\mathcal{G} : H \times Y \times (\mathrm{Fin}\;N \to Y \times Z) \to Z$ such that
`IsGenICON P_η κ G`, i.e., for every $(y^J, c) \in Y \times (\mathrm{Fin}\;N \to Y \times Z)$,
$\mathcal{G}(\cdot, y^J, c)_\sharp \mathbb{P}_\eta = \kappa(y^J, c)$. -/
theorem exists_isGenICON {H Y Z : Type*}
    [NormedAddCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Y]
    [NormedAddCommGroup Z] [CompleteSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] {N : ℕ}
    (P_η : Measure H) [IsProbabilityMeasure P_η] [NullSingletonClass P_η]
    (κ : Kernel (Y × (Fin N → Y × Z)) Z) [IsMarkovKernel κ] :
    ∃ G : H × Y × (Fin N → Y × Z) → Z, IsGenICON P_η κ G := by
  have : IsAtomless P_η := isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact exists_isGenICON_of_isAtomless P_η κ

/-- **Existence of Generative ICON for the Bayesian Posterior Predictive Distribution**:
on separable Banach spaces $H, Z$, measurable condition space $Y$, non-atomic reference probability
measure $\mathbb{P}_\eta$ on $H$, and standard Borel parameter space $A$, there exists a generative
ICON $\mathcal{G} : H \times Y \times (\mathrm{Fin}\;N \to Y \times Z) \to Z$ sampling from
`posteriorPredictiveKernel P_α P_y P_z N`. -/
theorem exists_isGenICON_posteriorPredictiveKernel {A H Y Z : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [NormedAddCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Y]
    [NormedAddCommGroup Z] [CompleteSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsMarkovKernel P_z]
    (P_η : Measure H) [IsProbabilityMeasure P_η] [NullSingletonClass P_η] :
    ∃ G : H × Y × (Fin N → Y × Z) → Z,
      IsGenICON P_η (posteriorPredictiveKernel P_α P_y P_z N) G :=
  exists_isGenICON P_η (posteriorPredictiveKernel P_α P_y P_z N)

/-- **Existence of Generative ICON for the ICON Conditional Distribution**:
on separable Banach spaces $H, Z$ and measurable spaces $A, Y$ with non-atomic reference
probability measure $\mathbb{P}_\eta$ on $H$, there exists a generative ICON
$\mathcal{G} : H \times Y \times (\mathrm{Fin}\;N \to Y \times Z) \to Z$ sampling from
`iconCondKernel P_α P_y P_z N`. -/
theorem exists_isGenICON_iconCondKernel {A H Y Z : Type*}
    [MeasurableSpace A]
    [NormedAddCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Y]
    [NormedAddCommGroup Z] [CompleteSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z]
    (P_η : Measure H) [IsProbabilityMeasure P_η] [NullSingletonClass P_η] :
    ∃ G : H × Y × (Fin N → Y × Z) → Z,
      IsGenICON P_η (iconCondKernel P_α P_y P_z N) G :=
  exists_isGenICON P_η (iconCondKernel P_α P_y P_z N)

/-- If $\mathcal{G}$ is a generative ICON for the Bayesian posterior predictive kernel
`posteriorPredictiveKernel P_α P_y P_z N`, then for `iconPromptMeasure P_α P_y P_z N`-almost every
prompt $w = (y^J, c)$, pushing $\mathbb{P}_\eta$ forward under
$\eta \mapsto \mathcal{G}(\eta, y^J, c)$ recovers the ICON conditional distribution
`iconCondKernel P_α P_y P_z N w`. -/
theorem IsGenICON.map_ae_eq_iconCondKernel_of_posteriorPredictiveKernel {A H Y Z : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace H] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    {P_α : Measure A} {P_y : Measure Y} {P_z : Kernel (A × Y) Z} {N : ℕ}
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsMarkovKernel P_z]
    {P_η : Measure H} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η (posteriorPredictiveKernel P_α P_y P_z N) G) :
    (fun w : Y × (Fin N → Y × Z) ↦ P_η.map (fun η ↦ G (η, w.1, w.2))) =ᵐ[
      iconPromptMeasure P_α P_y P_z N] iconCondKernel P_α P_y P_z N := by
  filter_upwards [posteriorPredictiveKernel_ae_eq_iconCondKernel P_α P_y P_z N] with w hw
  rw [hG.map_eq w.1 w.2, hw]

end ExistenceOfGenICON

/-! ### Mean GenICON is ICON and Uncertainty Quantification -/

section MeanGenICONAndUQ

variable {H W Y Z E : Type*} [MeasurableSpace H] [MeasurableSpace W]
  [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- For a conditional generative model $\mathcal{G} : H \times W \to Z$ of $\kappa$ with reference
measure $\mathbb{P}_\eta$, an observable $\phi : Z \to E$ is $\kappa(w)$-integrable if and only if
$\eta \mapsto \phi(\mathcal{G}(\eta, w))$ is $\mathbb{P}_\eta$-integrable. -/
theorem IsCondGenerativeMap.integrable_observable_iff {P_η : Measure H} {κ : Kernel W Z}
    {G : H × W → Z} (hG : IsCondGenerativeMap P_η κ G) (w : W) {φ : Z → E}
    (hφ : AEStronglyMeasurable φ (κ w)) :
    Integrable (fun η ↦ φ (G (η, w))) P_η ↔ Integrable φ (κ w) := by
  rw [← hG.map_eq w] at hφ ⊢
  exact (integrable_map_measure hφ (hG.measurable_left w).aemeasurable).symm

/-- For a conditional generative model $\mathcal{G} : H \times W \to Z$ of $\kappa$ with reference
measure $\mathbb{P}_\eta$, the expected value of any observable $\phi : Z \to E$ pushed through
$\mathcal{G}(\cdot, w)$ equals $\int_Z \phi(z)\,\mathrm{d}\kappa(w)(z)$. -/
theorem IsCondGenerativeMap.integral_observable_eq {P_η : Measure H} {κ : Kernel W Z}
    {G : H × W → Z} (hG : IsCondGenerativeMap P_η κ G) (w : W) {φ : Z → E}
    (hφ : AEStronglyMeasurable φ (κ w)) :
    ∫ η, φ (G (η, w)) ∂P_η = ∫ z, φ z ∂(κ w) := by
  rw [← hG.map_eq w] at hφ ⊢
  exact (integral_map (hG.measurable_left w).aemeasurable hφ).symm

/-- **Observable Uncertainty Quantification via Generative ICON**:
for any generative ICON $\mathcal{G} : H \times Y \times (\mathrm{Fin}\;N \to Y \times Z) \to Z$
of $\kappa$ and any $\kappa(y^J, c)$-almost everywhere strongly measurable observable
$\phi : Z \to E$,
$$\int_H \phi(\mathcal{G}(\eta, y^J, c))\,\mathrm{d}\mathbb{P}_\eta(\eta) =
\int_Z \phi(z)\,\mathrm{d}\kappa(y^J, c)(z).$$ -/
theorem integral_observable_genICON_eq {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η κ G) (yJ : Y) (c : Fin N → Y × Z) {φ : Z → E}
    (hφ : AEStronglyMeasurable φ (κ (yJ, c))) :
    ∫ η, φ (G (η, yJ, c)) ∂P_η = ∫ z, φ z ∂(κ (yJ, c)) :=
  hG.isCondGenerativeMap.integral_observable_eq (yJ, c) hφ

omit [NormedSpace ℝ E] in
/-- Integrability equivalence for an observable $\phi : Z \to E$ composed with a generative ICON. -/
theorem integrable_observable_genICON_iff {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η κ G) (yJ : Y) (c : Fin N → Y × Z) {φ : Z → E}
    (hφ : AEStronglyMeasurable φ (κ (yJ, c))) :
    Integrable (fun η ↦ φ (G (η, yJ, c))) P_η ↔ Integrable φ (κ (yJ, c)) :=
  hG.isCondGenerativeMap.integrable_observable_iff (yJ, c) hφ

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] [SecondCountableTopology Z]

omit [NormedSpace ℝ Z] in
/-- For a generative ICON $\mathcal{G}$ into a second-countable Borel normed space $Z$, the slice
$\eta \mapsto \mathcal{G}(\eta, y^J, c)$ is $\mathbb{P}_\eta$-integrable if and only if the identity
on $Z$ is $\kappa(y^J, c)$-integrable. -/
theorem integrable_genICON_iff {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η κ G) (yJ : Y) (c : Fin N → Y × Z) :
    Integrable (fun η ↦ G (η, yJ, c)) P_η ↔ Integrable id (κ (yJ, c)) :=
  integrable_observable_genICON_iff hG yJ c stronglyMeasurable_id.aestronglyMeasurable

/-- **Mean GenICON is ICON**:
let $\mathcal{G} : H \times Y \times (\mathrm{Fin}\;N \to Y \times Z) \to Z$ satisfy
`IsGenICON P_η κ G`. For every prompt $(y^J, c) \in Y \times (\mathrm{Fin}\;N \to Y \times Z)$, the
expected value of $\mathcal{G}(\cdot, y^J, c)$ with respect to the reference measure
$\mathbb{P}_\eta$ coincides with the ICON conditional expectation operator
$\mathcal{T}^\star(y^J, c) = \mathrm{iconRegressionOp}\;\kappa\;(y^J, c)$:
$$\int_H \mathcal{G}(\eta, y^J, c)\,\mathrm{d}\mathbb{P}_\eta(\eta) =
\mathrm{iconRegressionOp}\;\kappa\;(y^J, c) = \int_Z z\,\mathrm{d}\kappa(y^J, c)(z).$$ -/
theorem integral_genICON_eq_iconRegressionOp {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η κ G) (yJ : Y) (c : Fin N → Y × Z) :
    ∫ η, G (η, yJ, c) ∂P_η = iconRegressionOp κ (yJ, c) := by
  rw [iconRegressionOp_apply]
  exact integral_observable_genICON_eq hG yJ c stronglyMeasurable_id.aestronglyMeasurable

omit [BorelSpace Z] [SecondCountableTopology Z] in
/-- Predictive variance of the target $z^J \in Z$ around the conditional expectation
$\mathcal{T}^\star(w) = \mathrm{iconRegressionOp}\;\kappa\;w$ under a predictive kernel
$\kappa : \mathrm{Kernel}\;(Y \times (\mathrm{Fin}\;N \to Y \times Z))\;Z$:
$$\mathrm{Var}(z^J \mid w) = \int_Z \|z - \mathcal{T}^\star(w)\|_Z^2\,\mathrm{d}\kappa(w)(z).$$ -/
noncomputable def iconPredictiveVariance {N : ℕ}
    (κ : Kernel (Y × (Fin N → Y × Z)) Z) (w : Y × (Fin N → Y × Z)) : ℝ :=
  ∫ z, ‖z - iconRegressionOp κ w‖ ^ 2 ∂(κ w)

omit [BorelSpace Z] [SecondCountableTopology Z] in
theorem iconPredictiveVariance_def {N : ℕ}
    (κ : Kernel (Y × (Fin N → Y × Z)) Z) (w : Y × (Fin N → Y × Z)) :
    iconPredictiveVariance κ w = ∫ z, ‖z - iconRegressionOp κ w‖ ^ 2 ∂(κ w) := rfl

omit [BorelSpace Z] [SecondCountableTopology Z] in
@[simp]
theorem iconPredictiveVariance_apply {N : ℕ}
    (κ : Kernel (Y × (Fin N → Y × Z)) Z) (w : Y × (Fin N → Y × Z)) :
    iconPredictiveVariance κ w = ∫ z, ‖z - iconRegressionOp κ w‖ ^ 2 ∂(κ w) := rfl

omit [BorelSpace Z] [SecondCountableTopology Z] in
/-- The predictive variance `iconPredictiveVariance κ w` is nonnegative. -/
theorem iconPredictiveVariance_nonneg {N : ℕ}
    (κ : Kernel (Y × (Fin N → Y × Z)) Z) (w : Y × (Fin N → Y × Z)) :
    0 ≤ iconPredictiveVariance κ w :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- **Predictive Variance Identity via Generative ICON**:
for any generative ICON $\mathcal{G}$ of $\kappa$, the second central moment of
$\mathcal{G}(\cdot, y^J, c)$ under the reference measure $\mathbb{P}_\eta$ around the predictive
mean $\mathcal{T}^\star(y^J, c) = \mathrm{iconRegressionOp}\;\kappa\;(y^J, c)$ equals
`iconPredictiveVariance κ (yJ, c)`. -/
theorem predictiveVariance_genICON_eq {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η κ G) (yJ : Y) (c : Fin N → Y × Z) :
    ∫ η, ‖G (η, yJ, c) - iconRegressionOp κ (yJ, c)‖ ^ 2 ∂P_η =
      iconPredictiveVariance κ (yJ, c) := by
  rw [iconPredictiveVariance_apply]
  have hmeas : StronglyMeasurable (fun z : Z ↦ ‖z - iconRegressionOp κ (yJ, c)‖ ^ 2) :=
    ((stronglyMeasurable_id.sub stronglyMeasurable_const).norm).pow 2
  exact integral_observable_genICON_eq hG yJ c hmeas.aestronglyMeasurable

/-- Self-contained variance form of `predictiveVariance_genICON_eq` expressing both the predictive
mean and the variance around it solely in terms of reference draws $\eta \sim \mathbb{P}_\eta$. -/
theorem predictiveVariance_genICON_eq_self_mean {N : ℕ} {P_η : Measure H}
    {κ : Kernel (Y × (Fin N → Y × Z)) Z} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η κ G) (yJ : Y) (c : Fin N → Y × Z) :
    ∫ η, ‖G (η, yJ, c) - ∫ η', G (η', yJ, c) ∂P_η‖ ^ 2 ∂P_η =
      iconPredictiveVariance κ (yJ, c) := by
  rw [integral_genICON_eq_iconRegressionOp hG yJ c]
  exact predictiveVariance_genICON_eq hG yJ c

end MeanGenICONAndUQ

section MeanGenICONHilbert

variable {A H Y Z : Type*} [MeasurableSpace A] [MeasurableSpace H] [MeasurableSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

/-- Sample-space conditional expectation form of **Mean GenICON is ICON**:
if $Z$ is a separable Hilbert space, $Q$ is a finite joint prompt-target measure on
$(Y \times (\mathrm{Fin}\;N \to Y \times Z)) \times Z$ with integrable target coordinate
$\mathrm{Prod.snd}$, and $\mathcal{G}$ is a generative ICON for `Q.condKernel`, then the reference
mean of $\mathcal{G}$ agrees $Q$-almost everywhere with the sample-space conditional expectation
$Q[\mathrm{Prod.snd} \mid \sigma(\mathrm{Prod.fst})]$. -/
theorem integral_genICON_comp_fst_ae_eq_condExp {N : ℕ}
    (Q : Measure ((Y × (Fin N → Y × Z)) × Z)) [IsFiniteMeasure Q]
    (h_int : Integrable Prod.snd Q)
    {P_η : Measure H} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η Q.condKernel G) :
    (fun p : (Y × (Fin N → Y × Z)) × Z ↦ ∫ η, G (η, p.1.1, p.1.2) ∂P_η) =ᵐ[Q]
      Q[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] := by
  simp_rw [integral_genICON_eq_iconRegressionOp hG]
  exact iconRegressionOp_comp_fst_ae_eq_condExp Q h_int

/-- Bayesian posterior predictive form of **Mean GenICON is ICON**:
when $\mathcal{G}$ is a generative ICON for `posteriorPredictiveKernel P_α P_y P_z N`, its
reference mean `fun w ↦ ∫ η, G (η, w.1, w.2) ∂P_η` agrees
`iconPromptMeasure P_α P_y P_z N`-almost everywhere with the optimal ICON operator
`iconRegressionOp (iconCondKernel P_α P_y P_z N)`, and its pullback along `Prod.fst` agrees
`iconJointMeasure P_α P_y P_z N`-almost everywhere with the conditional expectation of the target
$z^J$ given the prompt. -/
theorem integral_genICON_posteriorPredictive_ae_eq_condExp
    [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsMarkovKernel P_z]
    (h_int : Integrable Prod.snd (iconJointMeasure P_α P_y P_z N))
    {P_η : Measure H} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η (posteriorPredictiveKernel P_α P_y P_z N) G) :
    (fun p : (Y × (Fin N → Y × Z)) × Z ↦ ∫ η, G (η, p.1.1, p.1.2) ∂P_η) =ᵐ[
      iconJointMeasure P_α P_y P_z N]
      (iconJointMeasure P_α P_y P_z N)[Prod.snd |
        MeasurableSpace.comap Prod.fst inferInstance] := by
  simp_rw [integral_genICON_eq_iconRegressionOp hG]
  have h_ae_prompt :=
    (iconRegressionOp_iconCondKernel_ae_eq_posteriorPredictive P_α P_y P_z N).symm
  have h_ae_joint :
      (fun p : (Y × (Fin N → Y × Z)) × Z ↦
        iconRegressionOp (posteriorPredictiveKernel P_α P_y P_z N) p.1) =ᵐ[
        iconJointMeasure P_α P_y P_z N]
      (fun p : (Y × (Fin N → Y × Z)) × Z ↦
        iconRegressionOp (iconCondKernel P_α P_y P_z N) p.1) :=
    ae_of_ae_map measurable_fst.aemeasurable h_ae_prompt
  exact h_ae_joint.trans
    (iconRegressionOp_comp_fst_ae_eq_condExp (iconJointMeasure P_α P_y P_z N) h_int)

/-- Least-squares optimality of the reference mean of a generative ICON:
on a separable Hilbert space $Z$, the mean operator
$w \mapsto \int_H \mathcal{G}(\eta, w.1, w.2)\,\mathrm{d}\mathbb{P}_\eta(\eta)$ of any generative
ICON $\mathcal{G}$ for `Q.condKernel` minimizes `iconPopulationMSE Q` over all $L^2$ predictors. -/
theorem iconPopulationMSE_genICON_mean_le {N : ℕ}
    (Q : Measure ((Y × (Fin N → Y × Z)) × Z)) [IsFiniteMeasure Q]
    (hzJ : MemLp Prod.snd 2 Q)
    {P_η : Measure H} {G : H × Y × (Fin N → Y × Z) → Z}
    (hG : IsGenICON P_η Q.condKernel G)
    (T : Y × (Fin N → Y × Z) → Z) (hT_meas : AEStronglyMeasurable T Q.fst)
    (hT : MemLp (fun p ↦ T p.1) 2 Q) :
    iconPopulationMSE Q (fun w ↦ ∫ η, G (η, w.1, w.2) ∂P_η) ≤ iconPopulationMSE Q T := by
  have hmean : (fun w : Y × (Fin N → Y × Z) ↦ ∫ η, G (η, w.1, w.2) ∂P_η) =
      iconRegressionOp Q.condKernel := by
    ext ⟨yJ, c⟩
    exact integral_genICON_eq_iconRegressionOp hG yJ c
  rw [hmean]
  exact iconPopulationMSE_iconRegressionOp_le Q hzJ T hT_meas hT

end MeanGenICONHilbert

/-! ### Subsection 4.2: Generative ICON Based on GANs and Variational $(f, \Gamma)$-Divergence -/

section GeneratorInducedMeasures

variable {H W Z : Type*} [MeasurableSpace H] [MeasurableSpace W] [MeasurableSpace Z]

/-- Conditional distribution kernel
$\mathbb{Q}_{z_\theta^J \mid \mathbf{c}; \theta}(\cdot \mid \mathbf{c}) =
\mathcal{G}_\theta(\cdot, \mathbf{c})_\sharp \mathbb{P}_\eta$ on $Z$ given context
$\mathbf{c} \in W$ induced by a measurable conditional generator
$\mathcal{G}_\theta : H \times W \to Z$ and a reference measure $\mathbb{P}_\eta$ on $H$. -/
noncomputable def genCondKernel (P_η : Measure H) (G_θ : H × W → Z) (hG : Measurable G_θ) :
    Kernel W Z :=
  ((Kernel.const W P_η) ×ₖ Kernel.id).mapOfMeasurable G_θ hG

theorem genCondKernel_def (P_η : Measure H) (G_θ : H × W → Z) (hG : Measurable G_θ) :
    genCondKernel P_η G_θ hG =
      ((Kernel.const W P_η) ×ₖ Kernel.id).mapOfMeasurable G_θ hG := rfl

theorem genCondKernel_eq_map (P_η : Measure H) (G_θ : H × W → Z) (hG : Measurable G_θ) :
    genCondKernel P_η G_θ hG = ((Kernel.const W P_η) ×ₖ Kernel.id).map G_θ := by
  rw [genCondKernel, Kernel.mapOfMeasurable_eq_map _ hG]

instance isSFiniteKernel_genCondKernel (P_η : Measure H)
    (G_θ : H × W → Z) (hG : Measurable G_θ) :
    IsSFiniteKernel (genCondKernel P_η G_θ hG) := by
  rw [genCondKernel_eq_map]; infer_instance

instance isFiniteKernel_genCondKernel (P_η : Measure H) [IsFiniteMeasure P_η]
    (G_θ : H × W → Z) (hG : Measurable G_θ) :
    IsFiniteKernel (genCondKernel P_η G_θ hG) := by
  rw [genCondKernel_eq_map]; infer_instance

/-- When the reference measure $\mathbb{P}_\eta$ is a probability measure,
`genCondKernel P_η G_θ hG` is a Markov kernel. -/
instance isMarkovKernel_genCondKernel (P_η : Measure H) [IsProbabilityMeasure P_η]
    (G_θ : H × W → Z) (hG : Measurable G_θ) :
    IsMarkovKernel (genCondKernel P_η G_θ hG) := by
  rw [genCondKernel_eq_map]
  exact Kernel.IsMarkovKernel.map _ hG

/-- Fiberwise evaluation of `genCondKernel P_η G_θ hG` at $\mathbf{c} \in W$:
$\mathrm{genCondKernel}\;P_\eta\;G_\theta\;hG\;\mathbf{c} =
\mathcal{G}_\theta(\cdot, \mathbf{c})_\sharp \mathbb{P}_\eta$. -/
@[simp]
theorem genCondKernel_apply (P_η : Measure H) [SFinite P_η]
    (G_θ : H × W → Z) (hG : Measurable G_θ) (c : W) :
    genCondKernel P_η G_θ hG c = P_η.map (fun η ↦ G_θ (η, c)) := by
  rw [genCondKernel_eq_map, Kernel.map_apply _ hG, Kernel.prod_apply, Kernel.const_apply,
    Kernel.id_apply]
  ext s hs
  have hmeas_slice : Measurable (fun η ↦ G_θ (η, c)) := hG.comp measurable_prodMk_right
  rw [Measure.map_apply hG hs, Measure.map_apply hmeas_slice hs,
    Measure.prod_apply (hG hs)]
  have h_dirac : (fun η : H ↦ Measure.dirac c (Prod.mk η ⁻¹' (G_θ ⁻¹' s))) =
      ((fun η ↦ G_θ (η, c)) ⁻¹' s).indicator 1 := by
    ext η
    rw [Measure.dirac_apply' _ (measurable_prodMk_left (hG hs))]
    rfl
  rw [h_dirac, lintegral_indicator_one (hmeas_slice hs)]

/-- Setwise evaluation of `genCondKernel P_η G_θ hG` on a measurable set $s \subseteq Z$. -/
theorem genCondKernel_apply' (P_η : Measure H) [SFinite P_η]
    (G_θ : H × W → Z) (hG : Measurable G_θ) (c : W) {s : Set Z} (hs : MeasurableSet s) :
    genCondKernel P_η G_θ hG c s = P_η {η | G_θ (η, c) ∈ s} := by
  have hmeas_slice : Measurable (fun η ↦ G_θ (η, c)) := hG.comp measurable_prodMk_right
  rw [genCondKernel_apply, Measure.map_apply hmeas_slice hs]
  rfl

/-- `genCondKernel P_η G_θ hG` equals the target kernel $\kappa$ if and only if $\mathcal{G}_\theta$
is a conditional generative model for $\kappa$ with reference measure $\mathbb{P}_\eta$. -/
theorem genCondKernel_eq_iff_isCondGenerativeMap (P_η : Measure H) [SFinite P_η]
    (κ : Kernel W Z) (G_θ : H × W → Z) (hG : Measurable G_θ) :
    genCondKernel P_η G_θ hG = κ ↔ IsCondGenerativeMap P_η κ G_θ := by
  rw [Kernel.ext_iff, isCondGenerativeMap_iff]
  simp only [genCondKernel_apply, hG, true_and]

/-- Generator-induced joint measure
$\mathbb{Q}_\theta = \mathbb{Q}_{\mathbf{c}, z_\theta^J; \theta} =
\mathbb{Q}_{\mathbf{c}} \otimes_{\mathrm{m}} \mathbb{Q}_{z_\theta^J \mid \mathbf{c}; \theta}$ on
$W \times Z$ obtained by coupling a context marginal $\mathbb{Q}_{\mathbf{c}}$ on $W$ with
`genCondKernel P_η G_θ hG`. -/
noncomputable def genJointMeasure (Q_c : Measure W) (P_η : Measure H)
    (G_θ : H × W → Z) (hG : Measurable G_θ) : Measure (W × Z) :=
  Q_c ⊗ₘ genCondKernel P_η G_θ hG

theorem genJointMeasure_def (Q_c : Measure W) (P_η : Measure H)
    (G_θ : H × W → Z) (hG : Measurable G_θ) :
    genJointMeasure Q_c P_η G_θ hG = Q_c ⊗ₘ genCondKernel P_η G_θ hG := rfl

instance isFiniteMeasure_genJointMeasure (Q_c : Measure W) [IsFiniteMeasure Q_c]
    (P_η : Measure H) [IsFiniteMeasure P_η] (G_θ : H × W → Z) (hG : Measurable G_θ) :
    IsFiniteMeasure (genJointMeasure Q_c P_η G_θ hG) := by
  rw [genJointMeasure]; infer_instance

/-- When $\mathbb{Q}_{\mathbf{c}}$ and $\mathbb{P}_\eta$ are probability measures,
`genJointMeasure Q_c P_η G_θ hG` is a probability measure on $W \times Z$. -/
instance isProbabilityMeasure_genJointMeasure (Q_c : Measure W) [IsProbabilityMeasure Q_c]
    (P_η : Measure H) [IsProbabilityMeasure P_η] (G_θ : H × W → Z) (hG : Measurable G_θ) :
    IsProbabilityMeasure (genJointMeasure Q_c P_η G_θ hG) := by
  rw [genJointMeasure]; infer_instance

/-- The context marginal ($W$-marginal) of `genJointMeasure Q_c P_η G_θ hG` coincides with
$\mathbb{Q}_{\mathbf{c}}$. -/
@[simp]
theorem fst_genJointMeasure (Q_c : Measure W) [SFinite Q_c]
    (P_η : Measure H) [IsProbabilityMeasure P_η] (G_θ : H × W → Z) (hG : Measurable G_θ) :
    (genJointMeasure Q_c P_η G_θ hG).fst = Q_c := by
  rw [genJointMeasure, Measure.fst_compProd]

/-- Reparametrization of `genJointMeasure Q_c P_η G_θ hG` as the pushforward of the product measure
$\mathbb{Q}_{\mathbf{c}} \otimes \mathbb{P}_\eta$ under
$(\mathbf{c}, \eta) \mapsto (\mathbf{c}, \mathcal{G}_\theta(\eta, \mathbf{c}))$. -/
theorem genJointMeasure_eq_map_prod (Q_c : Measure W) [SFinite Q_c]
    (P_η : Measure H) [SFinite P_η] (G_θ : H × W → Z) (hG : Measurable G_θ) :
    genJointMeasure Q_c P_η G_θ hG =
      (Q_c.prod P_η).map (fun p : W × H ↦ (p.1, G_θ (p.2, p.1))) := by
  have hΨ : Measurable (fun p : W × H ↦ (p.1, G_θ (p.2, p.1))) :=
    measurable_fst.prodMk (hG.comp measurable_swap)
  ext s hs
  rw [genJointMeasure, Measure.compProd_apply hs, Measure.map_apply hΨ hs,
    Measure.prod_apply (hΨ hs)]
  refine lintegral_congr fun c ↦ ?_
  have hmeas_slice : Measurable (fun η ↦ G_θ (η, c)) := hG.comp measurable_prodMk_right
  rw [genCondKernel_apply P_η G_θ hG c, Measure.map_apply hmeas_slice (measurable_prodMk_left hs)]
  rfl

/-- If $\mathcal{G}_\theta$ is a conditional generative model for $\kappa$, then the generator
joint distribution `genJointMeasure Q_c P_η G_θ hG` coincides with the target joint distribution
$\mathbb{Q}_{\mathbf{c}} \otimes_{\mathrm{m}} \kappa$. -/
theorem genJointMeasure_eq_compProd_of_isCondGenerativeMap (Q_c : Measure W)
    (P_η : Measure H) [SFinite P_η] (κ : Kernel W Z) {G_θ : H × W → Z}
    (hG : IsCondGenerativeMap P_η κ G_θ) :
    genJointMeasure Q_c P_η G_θ hG.measurable = Q_c ⊗ₘ κ := by
  rw [genJointMeasure, (genCondKernel_eq_iff_isCondGenerativeMap P_η κ G_θ hG.measurable).mpr hG]

end GeneratorInducedMeasures

/-! ### Fenchel Duality for the Forward KL Divergence Generator -/

section KLFenchelDuality

/-- Univariate convex generator $f_{\mathrm{KL}}(x) = x \log x$ of the forward Kullback–Leibler
divergence. -/
noncomputable def klGenerator (x : ℝ) : ℝ :=
  x * Real.log x

theorem klGenerator_def (x : ℝ) : klGenerator x = x * Real.log x := rfl

@[simp]
theorem klGenerator_one : klGenerator 1 = 0 := by
  simp [klGenerator]

@[simp]
theorem klGenerator_exp (u : ℝ) : klGenerator (Real.exp u) = Real.exp u * u := by
  simp [klGenerator]

/-- Fenchel conjugate $f_{\mathrm{KL}}^\star(p) = e^{p - 1}$ of the forward KL generator
$f_{\mathrm{KL}}(x) = x \log x$ over $(0, \infty)$. -/
noncomputable def klFenchelDual (p : ℝ) : ℝ :=
  Real.exp (p - 1)

theorem klFenchelDual_def (p : ℝ) : klFenchelDual p = Real.exp (p - 1) := rfl

@[simp]
theorem klFenchelDual_one : klFenchelDual 1 = 1 := by
  simp [klFenchelDual]

theorem klFenchelDual_pos (p : ℝ) : 0 < klFenchelDual p :=
  Real.exp_pos (p - 1)

private lemma klFenchelDual_sub_legendre (p x : ℝ) (hx : 0 < x) :
    klFenchelDual p - (x * p - klGenerator x) =
      x * (Real.exp (p - 1 - Real.log x) - (p - 1 - Real.log x + 1)) := by
  have hexp : Real.exp (p - 1) = x * Real.exp (p - 1 - Real.log x) := by
    calc Real.exp (p - 1)
        = Real.exp (Real.log x + (p - 1 - Real.log x)) := by ring_nf
      _ = x * Real.exp (p - 1 - Real.log x) := by rw [Real.exp_add, Real.exp_log hx]
  rw [klFenchelDual, klGenerator, hexp]
  ring

/-- **Fenchel–Young Inequality for the Forward KL Generator**:
for every dual variable $p \in \mathbb{R}$ and every $x > 0$,
$$x p - x \log x \le e^{p - 1}.$$ -/
theorem le_klFenchelDual (p x : ℝ) (hx : 0 < x) :
    x * p - klGenerator x ≤ klFenchelDual p := by
  rw [← sub_nonneg, klFenchelDual_sub_legendre p x hx]
  exact mul_nonneg hx.le (sub_nonneg.mpr (Real.add_one_le_exp (p - 1 - Real.log x)))

/-- **Attainment of the Forward KL Fenchel Conjugate**:
at $x = e^{p - 1} > 0$, the Legendre objective $x p - f_{\mathrm{KL}}(x)$ attains
$f_{\mathrm{KL}}^\star(p) = e^{p - 1}$. -/
theorem klFenchelDual_attainment (p : ℝ) :
    Real.exp (p - 1) * p - klGenerator (Real.exp (p - 1)) = klFenchelDual p := by
  rw [klGenerator_exp, klFenchelDual]
  ring

/-- **Equality Characterization in the Forward KL Fenchel–Young Inequality**:
for $x > 0$, $x p - x \log x = e^{p - 1}$ holds if and only if $x = e^{p - 1}$. -/
theorem eq_klFenchelDual_iff (p : ℝ) {x : ℝ} (hx : 0 < x) :
    x * p - klGenerator x = klFenchelDual p ↔ x = Real.exp (p - 1) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h, klFenchelDual_attainment]⟩
  have hdiff : klFenchelDual p - (x * p - klGenerator x) = 0 := sub_eq_zero.mpr heq.symm
  rw [klFenchelDual_sub_legendre p x hx, mul_eq_zero] at hdiff
  rcases hdiff with hx0 | hexp0
  · exact (hx.ne' hx0).elim
  · have hu : p - 1 - Real.log x = 0 := by
      by_contra hne
      exact (sub_pos.mpr (Real.add_one_lt_exp hne)).ne' hexp0
    have hlog : Real.log x = p - 1 := by linarith
    rw [← hlog, Real.exp_log hx]

/-- For every $p \in \mathbb{R}$, $f_{\mathrm{KL}}^\star(p) = e^{p - 1}$ is the greatest element of
the Legendre image $\{x p - x \log x \mid x > 0\}$. -/
theorem isGreatest_klFenchelDual (p : ℝ) :
    IsGreatest ((fun x : ℝ ↦ x * p - klGenerator x) '' Set.Ioi 0) (klFenchelDual p) := by
  refine ⟨⟨Real.exp (p - 1), Real.exp_pos (p - 1), klFenchelDual_attainment p⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact le_klFenchelDual p x hx

/-- Variational supremum identity for the forward KL Fenchel conjugate:
$$\sup_{x > 0} (x p - x \log x) = e^{p - 1}.$$ -/
theorem sSup_klFenchelDual (p : ℝ) :
    sSup ((fun x : ℝ ↦ x * p - klGenerator x) '' Set.Ioi 0) = klFenchelDual p :=
  (isGreatest_klFenchelDual p).csSup_eq

/-- For every $p \in \mathbb{R}$, $p \le f_{\mathrm{KL}}^\star(p) = e^{p - 1}$ (the $x = 1$ slice of
the Fenchel–Young inequality). -/
theorem self_le_klFenchelDual (p : ℝ) : p ≤ klFenchelDual p := by
  simpa [klGenerator_one] using le_klFenchelDual p 1 zero_lt_one

/-- Equality $p = f_{\mathrm{KL}}^\star(p) = e^{p - 1}$ holds if and only if $p = 1$. -/
theorem self_eq_klFenchelDual_iff (p : ℝ) : p = klFenchelDual p ↔ p = 1 := by
  have h := eq_klFenchelDual_iff p zero_lt_one
  simp only [one_mul, klGenerator_one, sub_zero] at h
  rw [h, eq_comm, Real.exp_eq_one_iff, sub_eq_zero]

end KLFenchelDuality

/-! ### Variational $(f, \Gamma)$-Divergence, Disintegration, and GAN Training Objective -/

section VariationalFGammaGAN

variable {H W Z : Type*} [MeasurableSpace H] [MeasurableSpace W] [MeasurableSpace Z]

/-- Variational $(f, \Gamma)$-divergence discriminator payoff functional
$$\mathbb{E}_{\mathbb{Q}_{\mathrm{real}}}[\mathcal{D}(\mathbf{c}, z^J)] -
\mathbb{E}_{\mathbb{Q}_{\mathrm{gen}}}[(f^\star \circ \mathcal{D})(\mathbf{c}, z^J)]$$
associated with a real joint distribution $\mathbb{Q}_{\mathrm{real}}$, a generated joint
distribution $\mathbb{Q}_{\mathrm{gen}}$, a Fenchel conjugate $f^\star : \mathbb{R} \to \mathbb{R}$,
and a discriminator $\mathcal{D} : W \times Z \to \mathbb{R}$. -/
noncomputable def fGammaPayoff (Q_real Q_gen : Measure (W × Z))
    (fStar : ℝ → ℝ) (D : W × Z → ℝ) : ℝ :=
  (∫ p, D p ∂Q_real) - (∫ p, fStar (D p) ∂Q_gen)

theorem fGammaPayoff_def (Q_real Q_gen : Measure (W × Z))
    (fStar : ℝ → ℝ) (D : W × Z → ℝ) :
    fGammaPayoff Q_real Q_gen fStar D =
      (∫ p, D p ∂Q_real) - (∫ p, fStar (D p) ∂Q_gen) := rfl

/-- Variational $(f, \Gamma)$-divergence
$$\mathfrak{D}_f^\Gamma(\mathbb{Q}_{\mathrm{real}} \,\|\, \mathbb{Q}_{\mathrm{gen}}) =
\sup_{\mathcal{D} \in \Gamma}
\left\{\mathbb{E}_{\mathbb{Q}_{\mathrm{real}}}[\mathcal{D}] -
\mathbb{E}_{\mathbb{Q}_{\mathrm{gen}}}[f^\star \circ \mathcal{D}]\right\}$$
over a discriminator family $\Gamma \subseteq (W \times Z \to \mathbb{R})$. -/
noncomputable def fGammaDivergence (Q_real Q_gen : Measure (W × Z))
    (fStar : ℝ → ℝ) (Γ : Set (W × Z → ℝ)) : ℝ :=
  sSup ((fGammaPayoff Q_real Q_gen fStar) '' Γ)

theorem fGammaDivergence_def (Q_real Q_gen : Measure (W × Z))
    (fStar : ℝ → ℝ) (Γ : Set (W × Z → ℝ)) :
    fGammaDivergence Q_real Q_gen fStar Γ =
      sSup ((fGammaPayoff Q_real Q_gen fStar) '' Γ) := rfl

/-- If the discriminator family $\Gamma$ is bounded above under `fGammaPayoff Q_real Q_gen fStar`,
every $\mathcal{D} \in \Gamma$ gives a lower bound on
`fGammaDivergence Q_real Q_gen fStar Γ`. -/
theorem le_fGammaDivergence (Q_real Q_gen : Measure (W × Z))
    (fStar : ℝ → ℝ) {Γ : Set (W × Z → ℝ)} {D : W × Z → ℝ} (hD : D ∈ Γ)
    (hbdd : BddAbove ((fGammaPayoff Q_real Q_gen fStar) '' Γ)) :
    fGammaPayoff Q_real Q_gen fStar D ≤ fGammaDivergence Q_real Q_gen fStar Γ :=
  le_csSup hbdd (Set.mem_image_of_mem _ hD)

/-- **Disintegration and Generator Reparametrization of Expectations under $\mathbb{Q}_\theta$**:
for any integrable observable $g : W \times Z \to \mathbb{R}$ under
$\mathbb{Q}_\theta = \mathrm{genJointMeasure}\;Q_c\;P_\eta\;G_\theta\;hG$,
$$\int_{W \times Z} g(\mathbf{c}, z)\,\mathrm{d}\mathbb{Q}_\theta(\mathbf{c}, z) =
\int_W \left(\int_H g(\mathbf{c}, \mathcal{G}_\theta(\eta, \mathbf{c}))\,
\mathrm{d}\mathbb{P}_\eta(\eta)\right)\,\mathrm{d}\mathbb{Q}_{\mathbf{c}}(\mathbf{c}).$$ -/
theorem integral_genJointMeasure (Q_c : Measure W) [SFinite Q_c]
    (P_η : Measure H) [SFinite P_η] (G_θ : H × W → Z) (hG : Measurable G_θ)
    {g : W × Z → ℝ} (hg : Integrable g (genJointMeasure Q_c P_η G_θ hG)) :
    ∫ p, g p ∂(genJointMeasure Q_c P_η G_θ hG) =
      ∫ c, (∫ η, g (c, G_θ (η, c)) ∂P_η) ∂Q_c := by
  rw [genJointMeasure] at hg ⊢
  rw [Measure.integral_compProd hg]
  have hae : ∀ᵐ c ∂Q_c, Integrable (fun z ↦ g (c, z)) (genCondKernel P_η G_θ hG c) :=
    ((Measure.integrable_compProd_iff hg.aestronglyMeasurable).mp hg).1
  refine integral_congr_ae ?_
  filter_upwards [hae] with c hc
  have hmeas_slice : Measurable (fun η ↦ G_θ (η, c)) := hG.comp measurable_prodMk_right
  rw [genCondKernel_apply P_η G_θ hG c] at hc ⊢
  exact integral_map hmeas_slice.aemeasurable hc.aestronglyMeasurable

/-- **Disintegration and Generator Reparametrization of the $(f, \Gamma)$-Divergence Payoff**:
when the target joint distribution has the form
$\mathbb{Q}^J = \mathbb{Q}_{\mathbf{c}} \otimes_{\mathrm{m}} \kappa$ and the generator joint
distribution is $\mathbb{Q}_\theta = \mathrm{genJointMeasure}\;Q_c\;P_\eta\;G_\theta\;hG$ (sharing
the same context marginal $\mathbb{Q}_{\mathbf{c}}$), the discriminator payoff factors as an outer
expectation over $\mathbf{c} \sim \mathbb{Q}_{\mathbf{c}}$:
$$\mathrm{fGammaPayoff}\;(\mathbb{Q}_{\mathbf{c}} \otimes_{\mathrm{m}} \kappa)\;\mathbb{Q}_\theta\;
f^\star\;\mathcal{D} = \int_W \left(\int_Z \mathcal{D}(\mathbf{c}, z)\,
\mathrm{d}\kappa(\mathbf{c})(z)
- \int_H (f^\star \circ \mathcal{D})(\mathbf{c}, \mathcal{G}_\theta(\eta, \mathbf{c}))\,
\mathrm{d}\mathbb{P}_\eta(\eta)\right)\,\mathrm{d}\mathbb{Q}_{\mathbf{c}}(\mathbf{c}).$$ -/
theorem fGammaPayoff_compProd_genJointMeasure (Q_c : Measure W) [SFinite Q_c]
    (P_η : Measure H) [SFinite P_η] (κ : Kernel W Z) [IsSFiniteKernel κ]
    (G_θ : H × W → Z) (hG : Measurable G_θ) (fStar : ℝ → ℝ) (D : W × Z → ℝ)
    (hD_real : Integrable D (Q_c ⊗ₘ κ))
    (hD_gen : Integrable (fun p ↦ fStar (D p)) (genJointMeasure Q_c P_η G_θ hG)) :
    fGammaPayoff (Q_c ⊗ₘ κ) (genJointMeasure Q_c P_η G_θ hG) fStar D =
      ∫ c, ((∫ z, D (c, z) ∂(κ c)) - (∫ η, fStar (D (c, G_θ (η, c))) ∂P_η)) ∂Q_c := by
  have h_real_c : Integrable (fun c ↦ ∫ z, D (c, z) ∂(κ c)) Q_c :=
    hD_real.integral_compProd
  have hD_gen' : Integrable (fun p ↦ fStar (D p)) (Q_c ⊗ₘ genCondKernel P_η G_θ hG) := hD_gen
  have h_gen_c : Integrable (fun c ↦ ∫ z, fStar (D (c, z)) ∂(genCondKernel P_η G_θ hG c)) Q_c :=
    hD_gen'.integral_compProd
  have hae : ∀ᵐ c ∂Q_c,
      Integrable (fun z ↦ fStar (D (c, z))) (genCondKernel P_η G_θ hG c) :=
    ((Measure.integrable_compProd_iff hD_gen'.aestronglyMeasurable).mp hD_gen').1
  have h_gen_c' : Integrable (fun c ↦ ∫ η, fStar (D (c, G_θ (η, c))) ∂P_η) Q_c := by
    refine h_gen_c.congr ?_
    filter_upwards [hae] with c hc
    have hmeas_slice : Measurable (fun η ↦ G_θ (η, c)) := hG.comp measurable_prodMk_right
    rw [genCondKernel_apply P_η G_θ hG c] at hc ⊢
    exact integral_map hmeas_slice.aemeasurable hc.aestronglyMeasurable
  rw [fGammaPayoff, Measure.integral_compProd hD_real,
    integral_genJointMeasure Q_c P_η G_θ hG hD_gen, ← integral_sub h_real_c h_gen_c']

/-- For the forward KL Fenchel conjugate $f_{\mathrm{KL}}^\star(p) = e^{p - 1}$, when the generated
distribution equals the target distribution $\mathbb{Q}_{\mathrm{real}}$, the discriminator payoff
is nonpositive for every integrable discriminator $\mathcal{D}$. -/
theorem fGammaPayoff_self_klFenchelDual_nonpos (Q_real : Measure (W × Z))
    {D : W × Z → ℝ} (hD : Integrable D Q_real)
    (hfD : Integrable (fun p ↦ klFenchelDual (D p)) Q_real) :
    fGammaPayoff Q_real Q_real klFenchelDual D ≤ 0 := by
  rw [fGammaPayoff, sub_nonpos]
  exact integral_mono hD hfD fun p ↦ self_le_klFenchelDual (D p)

/-- For any probability distributions $\mathbb{Q}_{\mathrm{real}}$ and $\mathbb{Q}_{\mathrm{gen}}$,
evaluating the forward KL variational payoff at the constant discriminator $\mathcal{D} \equiv 1$
yields $0$. -/
@[simp]
theorem fGammaPayoff_klFenchelDual_const_one (Q_real Q_gen : Measure (W × Z))
    [IsProbabilityMeasure Q_real] [IsProbabilityMeasure Q_gen] :
    fGammaPayoff Q_real Q_gen klFenchelDual (fun _ ↦ 1) = 0 := by
  simp [fGammaPayoff]

/-- If the discriminator family $\Gamma$ contains the constant function $1$ and is bounded above
under `fGammaPayoff Q_real Q_gen klFenchelDual`, then the forward KL variational
$(f, \Gamma)$-divergence between probability measures $\mathbb{Q}_{\mathrm{real}}$ and
$\mathbb{Q}_{\mathrm{gen}}$ is nonnegative. -/
theorem fGammaDivergence_klFenchelDual_nonneg (Q_real Q_gen : Measure (W × Z))
    [IsProbabilityMeasure Q_real] [IsProbabilityMeasure Q_gen]
    {Γ : Set (W × Z → ℝ)} (h1 : (fun _ ↦ (1 : ℝ)) ∈ Γ)
    (hbdd : BddAbove ((fGammaPayoff Q_real Q_gen klFenchelDual) '' Γ)) :
    0 ≤ fGammaDivergence Q_real Q_gen klFenchelDual Γ := by
  rw [← fGammaPayoff_klFenchelDual_const_one Q_real Q_gen]
  exact le_fGammaDivergence Q_real Q_gen klFenchelDual h1 hbdd

/-- When $\mathbb{Q}_{\mathrm{gen}} = \mathbb{Q}_{\mathrm{real}}$ is a probability measure and
$\Gamma$ contains the constant function $1$ and consists of integrable discriminators, the forward
KL variational $(f, \Gamma)$-divergence vanishes:
$\mathfrak{D}_{\mathrm{KL}}^\Gamma(\mathbb{Q}_{\mathrm{real}} \,\|\, \mathbb{Q}_{\mathrm{real}}) =
0$. -/
theorem fGammaDivergence_self_klFenchelDual_eq_zero (Q_real : Measure (W × Z))
    [IsProbabilityMeasure Q_real] {Γ : Set (W × Z → ℝ)}
    (h1 : (fun _ ↦ (1 : ℝ)) ∈ Γ)
    (h_int : ∀ D ∈ Γ, Integrable D Q_real ∧
      Integrable (fun p ↦ klFenchelDual (D p)) Q_real) :
    fGammaDivergence Q_real Q_real klFenchelDual Γ = 0 := by
  have hle : ∀ y ∈ (fGammaPayoff Q_real Q_real klFenchelDual) '' Γ, y ≤ 0 := by
    rintro _ ⟨D, hD, rfl⟩
    exact fGammaPayoff_self_klFenchelDual_nonpos Q_real (h_int D hD).1 (h_int D hD).2
  have hbdd : BddAbove ((fGammaPayoff Q_real Q_real klFenchelDual) '' Γ) := ⟨0, hle⟩
  refine le_antisymm ?_ (fGammaDivergence_klFenchelDual_nonneg Q_real Q_real h1 hbdd)
  exact csSup_le ⟨0, ⟨fun _ ↦ 1, h1, fGammaPayoff_klFenchelDual_const_one Q_real Q_real⟩⟩ hle

/-- If $\mathcal{G}_\theta$ is a conditional generative model for $\kappa$ with reference measure
$\mathbb{P}_\eta$, then $\mathbb{Q}_\theta = \mathrm{genJointMeasure}\;Q_c\;P_\eta\;G_\theta\;hG$
achieves $\mathfrak{D}_{\mathrm{KL}}^\Gamma(\mathbb{Q}_{\mathbf{c}} \otimes_{\mathrm{m}} \kappa
\,\|\, \mathbb{Q}_\theta) = 0$. -/
theorem fGammaDivergence_klFenchelDual_eq_zero_of_isCondGenerativeMap
    (Q_c : Measure W) [IsProbabilityMeasure Q_c]
    (P_η : Measure H) [IsProbabilityMeasure P_η]
    (κ : Kernel W Z) [IsMarkovKernel κ]
    {G_θ : H × W → Z} (hG : IsCondGenerativeMap P_η κ G_θ)
    {Γ : Set (W × Z → ℝ)} (h1 : (fun _ ↦ (1 : ℝ)) ∈ Γ)
    (h_int : ∀ D ∈ Γ, Integrable D (Q_c ⊗ₘ κ) ∧
      Integrable (fun p ↦ klFenchelDual (D p)) (Q_c ⊗ₘ κ)) :
    fGammaDivergence (Q_c ⊗ₘ κ) (genJointMeasure Q_c P_η G_θ hG.measurable) klFenchelDual Γ =
      0 := by
  rw [genJointMeasure_eq_compProd_of_isCondGenerativeMap Q_c P_η κ hG]
  exact fGammaDivergence_self_klFenchelDual_eq_zero (Q_c ⊗ₘ κ) h1 h_int

omit [MeasurableSpace H] [MeasurableSpace W] [MeasurableSpace Z] in
/-- Empirical minimax training objective for a conditional $(f, \Gamma)$-GAN on $M$ prompt-target
samples $\{(\mathbf{c}_m, z_m^J)\}_{m=1}^M$ and reference noise samples $\{\eta_m\}_{m=1}^M$:
$$\frac{1}{M}\sum_{m=1}^M \mathcal{D}(\mathbf{c}_m, z_m^J) -
\frac{1}{M}\sum_{m=1}^M
  (f^\star \circ \mathcal{D})(\mathbf{c}_m, \mathcal{G}(\eta_m, \mathbf{c}_m)).$$ -/
noncomputable def empiricalGenICONPayoff {M : ℕ} (fStar : ℝ → ℝ)
    (D : W × Z → ℝ) (G : H × W → Z)
    (realSamples : Fin M → W × Z) (noiseSamples : Fin M → H) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, D (realSamples m) -
    (M : ℝ)⁻¹ *
      ∑ m : Fin M, fStar (D ((realSamples m).1, G (noiseSamples m, (realSamples m).1)))

omit [MeasurableSpace H] [MeasurableSpace W] [MeasurableSpace Z] in
theorem empiricalGenICONPayoff_def {M : ℕ} (fStar : ℝ → ℝ)
    (D : W × Z → ℝ) (G : H × W → Z)
    (realSamples : Fin M → W × Z) (noiseSamples : Fin M → H) :
    empiricalGenICONPayoff fStar D G realSamples noiseSamples =
      (M : ℝ)⁻¹ * ∑ m : Fin M, D (realSamples m) -
        (M : ℝ)⁻¹ *
          ∑ m : Fin M, fStar (D ((realSamples m).1, G (noiseSamples m, (realSamples m).1))) := rfl

omit [MeasurableSpace H] [MeasurableSpace W] [MeasurableSpace Z] in
/-- Single-sum rearrangement of `empiricalGenICONPayoff`. -/
theorem empiricalGenICONPayoff_eq_mul_sum {M : ℕ} (fStar : ℝ → ℝ)
    (D : W × Z → ℝ) (G : H × W → Z)
    (realSamples : Fin M → W × Z) (noiseSamples : Fin M → H) :
    empiricalGenICONPayoff fStar D G realSamples noiseSamples =
      (M : ℝ)⁻¹ * ∑ m : Fin M,
        (D (realSamples m) -
          fStar (D ((realSamples m).1, G (noiseSamples m, (realSamples m).1)))) := by
  rw [empiricalGenICONPayoff, ← mul_sub, Finset.sum_sub_distrib]

/-- One-sided Lipschitz gradient penalty
$$\max\left(0,
  \frac{\|\nabla_{z^J}\mathcal{D}(\tilde{\mathbf{c}}, \tilde{z}^J)\|^2}{L^2} - 1\right)$$
with target Lipschitz constant $L > 0$ and local gradient norm `gradNorm`. -/
noncomputable def oneSidedGradPenalty (L : ℝ) (gradNorm : ℝ) : ℝ :=
  max 0 (gradNorm ^ 2 / L ^ 2 - 1)

theorem oneSidedGradPenalty_def (L : ℝ) (gradNorm : ℝ) :
    oneSidedGradPenalty L gradNorm = max 0 (gradNorm ^ 2 / L ^ 2 - 1) := rfl

/-- The one-sided Lipschitz gradient penalty is always nonnegative. -/
theorem oneSidedGradPenalty_nonneg (L : ℝ) (gradNorm : ℝ) :
    0 ≤ oneSidedGradPenalty L gradNorm :=
  le_max_left 0 _

/-- For $L > 0$, the one-sided Lipschitz gradient penalty vanishes if and only if the local gradient
norm does not exceed the target Lipschitz constant $L$ (`|gradNorm| ≤ L`). -/
theorem oneSidedGradPenalty_eq_zero_iff {L : ℝ} (hL : 0 < L) (gradNorm : ℝ) :
    oneSidedGradPenalty L gradNorm = 0 ↔ |gradNorm| ≤ L := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  rw [oneSidedGradPenalty, max_eq_left_iff, sub_nonpos, div_le_one hL2,
    sq_le_sq, abs_of_pos hL]

/-- For $L > 0$, the one-sided Lipschitz gradient penalty is strictly positive if and only if the
local gradient norm strictly exceeds $L$ (`L < |gradNorm|`). -/
theorem oneSidedGradPenalty_pos_iff {L : ℝ} (hL : 0 < L) (gradNorm : ℝ) :
    0 < oneSidedGradPenalty L gradNorm ↔ L < |gradNorm| := by
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  rw [oneSidedGradPenalty, lt_max_iff, lt_self_iff_false, false_or, sub_pos,
    one_lt_div hL2, sq_lt_sq, abs_of_pos hL]

omit [MeasurableSpace H] [MeasurableSpace W] [MeasurableSpace Z] in
/-- Full Lipschitz-regularized empirical forward-KL GenICON GAN training objective with penalty
weight `lam` and target Lipschitz constant $L$:
$$\frac{1}{M}\sum_{m=1}^M \mathcal{D}(\mathbf{c}_m, z_m^J)
- \frac{1}{M}\sum_{m=1}^M \exp(\mathcal{D}(\mathbf{c}_m, \mathcal{G}(\eta_m, \mathbf{c}_m)) - 1)
- \lambda \cdot \frac{1}{M}\sum_{m=1}^M
  \max\left(0, \frac{\|\nabla_{z^J}\mathcal{D}(\tilde{\mathbf{c}}_m, \tilde{z}_m^J)\|^2}{L^2}
    - 1\right).$$ -/
noncomputable def penalizedEmpiricalKLGenICONPayoff {M : ℕ}
    (lam L : ℝ) (D : W × Z → ℝ) (G : H × W → Z)
    (realSamples : Fin M → W × Z) (noiseSamples : Fin M → H)
    (interpGradNorms : Fin M → ℝ) : ℝ :=
  empiricalGenICONPayoff klFenchelDual D G realSamples noiseSamples -
    lam * ((M : ℝ)⁻¹ * ∑ m : Fin M, oneSidedGradPenalty L (interpGradNorms m))

omit [MeasurableSpace H] [MeasurableSpace W] [MeasurableSpace Z] in
theorem penalizedEmpiricalKLGenICONPayoff_def {M : ℕ}
    (lam L : ℝ) (D : W × Z → ℝ) (G : H × W → Z)
    (realSamples : Fin M → W × Z) (noiseSamples : Fin M → H)
    (interpGradNorms : Fin M → ℝ) :
    penalizedEmpiricalKLGenICONPayoff lam L D G realSamples noiseSamples interpGradNorms =
      empiricalGenICONPayoff klFenchelDual D G realSamples noiseSamples -
        lam * ((M : ℝ)⁻¹ * ∑ m : Fin M, oneSidedGradPenalty L (interpGradNorms m)) := rfl

omit [MeasurableSpace H] [MeasurableSpace W] [MeasurableSpace Z] in
/-- For a nonnegative penalty weight $\lambda \ge 0$, the Lipschitz-penalized empirical KL
objective is bounded above by the unpenalized empirical KL objective. -/
theorem penalizedEmpiricalKLGenICONPayoff_le {M : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) (L : ℝ) (D : W × Z → ℝ) (G : H × W → Z)
    (realSamples : Fin M → W × Z) (noiseSamples : Fin M → H)
    (interpGradNorms : Fin M → ℝ) :
    penalizedEmpiricalKLGenICONPayoff lam L D G realSamples noiseSamples interpGradNorms ≤
      empiricalGenICONPayoff klFenchelDual D G realSamples noiseSamples := by
  rw [penalizedEmpiricalKLGenICONPayoff, sub_le_self_iff]
  exact mul_nonneg hlam (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun m _ ↦ oneSidedGradPenalty_nonneg L (interpGradNorms m)))

omit [MeasurableSpace H] [MeasurableSpace W] [MeasurableSpace Z] in
/-- When all interpolated local gradient norms satisfy $|\text{interpGradNorms}\;m| \le L$ for
$L > 0$, the one-sided Lipschitz penalty vanishes and `penalizedEmpiricalKLGenICONPayoff` coincides
with the unpenalized empirical KL objective. -/
theorem penalizedEmpiricalKLGenICONPayoff_eq_of_gradNorm_le {M : ℕ}
    (lam : ℝ) {L : ℝ} (hL : 0 < L) (D : W × Z → ℝ) (G : H × W → Z)
    (realSamples : Fin M → W × Z) (noiseSamples : Fin M → H)
    (interpGradNorms : Fin M → ℝ) (h_lip : ∀ m : Fin M, |interpGradNorms m| ≤ L) :
    penalizedEmpiricalKLGenICONPayoff lam L D G realSamples noiseSamples interpGradNorms =
      empiricalGenICONPayoff klFenchelDual D G realSamples noiseSamples := by
  have hzero : ∀ m : Fin M, oneSidedGradPenalty L (interpGradNorms m) = 0 := fun m ↦
    (oneSidedGradPenalty_eq_zero_iff hL (interpGradNorms m)).mpr (h_lip m)
  simp [penalizedEmpiricalKLGenICONPayoff, hzero]

end VariationalFGammaGAN

end Papers.arxiv_2509_05186
