module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonello Tamburrino, Antonio Corbo
   Esposito, Gianpaolo Piscitelli, "Monotonicity of the Laplace transform for tomography in
   dissipative systems", arXiv:2505.08959, https://arxiv.org/abs/2505.08959, DOI:
   https://doi.org/10.1088/1361-6420/ae4823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_08959.EddyCurrentModes
public import Papers.arxiv_2505_08959.FunctionSpaces
public import Papers.arxiv_2505_08959.Monotonicity
public import Papers.arxiv_2505_08959.TransferExistence

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Non-Iterative Monotonicity Imaging for Inverse Obstacle Reconstruction

Two-phase inclusion resistivity profiles $\eta_A$, Loewner monotonicity and contrapositive
inclusion tests for the magneto-quasi-static transfer operator $\mathcal{H}_{\eta_A}(\lambda)$,
non-iterative upper and lower shape-enclosure reconstruction rules (both all-$\lambda$ and
single-parameter $\lambda^*$), three-dimensional coaxial-ball counterexamples for the resistive
direction, and exact three-dimensional open-ball shape recovery under standard Lean axioms.

## Main declarations

- `inclusionResistivity`, `isAdmissibleResistivity_inclusionResistivity`,
  `inclusionResistivity_mono`, `inclusionResistivity_antitone`, `inclusionPoleThreshold`,
  `inclusionTransferOp`.
- `poleThreshold_inclusion_antitone`, `max_poleThreshold_inclusion_eq_left`,
  `transferOp_inclusion_antitone`, `transferOp_inclusion_antitone_of_poleThreshold_lt`,
  `not_subset_of_not_transferOp_inclusion_le`, `transferOp_conductive_inclusion_mono`,
  `not_subset_of_not_transferOp_conductive_inclusion_le`.
- `upperRecon`, `upperReconSingle`, `upperRecon_subset_upperReconSingle`, `subset_upperRecon`,
  `upperRecon_enclosure_chain`, `lowerRecon`, `lowerReconSingle`,
  `lowerReconSingle_subset_lowerRecon`, `lowerRecon_subset`, `lowerRecon_subset_biInter`,
  `lowerRecon_enclosure_chain`.
- `literalUpperRecon`, `literalUpperReconSingle`, `subset_literalUpperRecon_of_conductive`,
  `literalLowerRecon`, `literalLowerReconSingle`, `literalLowerRecon_subset_of_conductive`.
- `tendsto_norm_mulResistivity_sub_zero`, `tendsto_inner_transferOp_of_ae_tendsto`,
  `not_monotransinclu_literal_proper_balls`, `not_literalUpperRecon_enclosure_balls`,
  `not_literalLowerRecon_enclosure_slabs`, `exists_exact_upperRecon_coaxial_balls`.

## Source correspondence

- `\label{incluresis}`, and `\label{etanin0relation}` (`Main_02.tex`,
  Section 5): `inclusionResistivity`, `isAdmissibleResistivity_inclusionResistivity`,
  `inclusionResistivity_mono`, `inclusionResistivity_antitone`.
- `\label{monotransinclu}`, and `\label{monotransinclu:converse}`
  (`Main_02.tex`, Section 5): `transferOp_inclusion_antitone`,
  `transferOp_inclusion_antitone_of_poleThreshold_lt`,
  `not_subset_of_not_transferOp_inclusion_le`, `transferOp_conductive_inclusion_mono`,
  `not_subset_of_not_transferOp_conductive_inclusion_le`,
  `not_monotransinclu_literal_proper_balls`.
- `\label{eqn:r0}`, Equation (774), Equation (791), and
  `\label{eqn:LB_SO}` (`Main_02.tex`, Section 5): `upperRecon`, `upperReconSingle`,
  `upperRecon_enclosure_chain`, `lowerRecon`, `lowerReconSingle`, `lowerRecon_enclosure_chain`,
  `literalUpperRecon`, `literalUpperReconSingle`, `literalLowerRecon`, `literalLowerReconSingle`,
  `not_literalUpperRecon_enclosure_balls`, `not_literalLowerRecon_enclosure_slabs`,
  `exists_exact_upperRecon_coaxial_balls`.

## Formalization Notes

In `arXiv:2505.08959` (`Main_02.tex`, Section 5, lines 726–798), under resistive inclusion
contrast $\eta_i > \eta_{BG} > 0$, the inclusion
implication $A_1 \subseteq A_2 \implies \eta_{A_1} \le \eta_{A_2}$
combines with Loewner antitonicity of $\eta \mapsto \mathcal{H}_\eta(\lambda)$ to reverse the
Loewner inequality in `\label{monotransinclu}`, and the upper/lower enclosure rules
`\label{eqn:r0}`–
`\label{eqn:LB_SO}` (additionally, lines 749 and 756 write $\max\{\lambda_1(\eta_{A_1}),
\lambda_1(\eta_{A_1})\}$ in place of $\max\{\lambda_1(\eta_{A_1}), \lambda_1(\eta_{A_2})\}$). On
disjoint coaxial 3D balls $\Omega_C = B(0, 1)$ and $\Omega_S = B((0, 0, 3), 1)$ with $\mu_0 = 1$,
$\eta_{BG} = 1 < 2 = \eta_i$, and $\lambda^* = 1$, the unreversed inclusion implication and
enclosure chains fail on proper compactly contained open balls and open slab covers
(`not_monotransinclu_literal_proper_balls`, `not_literalUpperRecon_enclosure_balls`,
`not_literalLowerRecon_enclosure_slabs`). Both regimes are formalized here: the reversed Loewner
test yields valid upper/lower enclosures and exact 3D ball recovery for resistive inclusions
$\eta_i \ge \eta_{BG} > 0$ (`upperRecon_enclosure_chain`, `lowerRecon_enclosure_chain`,
`exists_exact_upperRecon_coaxial_balls`), while the unreversed Loewner test holds for conductive
inclusions $0 < \eta_i \le \eta_{BG}$ (`subset_literalUpperRecon_of_conductive`,
`literalLowerRecon_subset_of_conductive`).
-/

public section
noncomputable section

namespace Papers.arxiv_2505_08959

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProduct NNReal RealInnerProductSpace Topology

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Two-Phase Inclusion Resistivity Profile and Contrast Monotonicity -/

/-- Two-phase resistivity profile $\eta_A(x) = \eta_i$ for $x \in A$ and $\eta_{BG}$ for
$x \notin A$. -/
def inclusionResistivity (ηBG ηi : ℝ) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  @ite ℝ (x ∈ A) (Classical.propDecidable _) ηi ηBG

theorem inclusionResistivity_def (ηBG ηi : ℝ) (A : Set (EuclideanSpace ℝ (Fin 3))) :
    inclusionResistivity ηBG ηi A = A.indicator (fun _ ↦ ηi) + Aᶜ.indicator (fun _ ↦ ηBG) := by
  classical ext x; dsimp only [inclusionResistivity, Pi.add_apply]
  by_cases hx : x ∈ A <;> simp [hx]

@[simp, grind =] theorem inclusionResistivity_of_mem (ηBG ηi : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ A) :
    inclusionResistivity ηBG ηi A x = ηi := by
  classical dsimp only [inclusionResistivity]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp, grind =] theorem inclusionResistivity_of_notMem (ηBG ηi : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ A) :
    inclusionResistivity ηBG ηi A x = ηBG := by
  classical dsimp only [inclusionResistivity]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

@[simp] theorem inclusionResistivity_empty (ηBG ηi : ℝ) :
    inclusionResistivity ηBG ηi ∅ = fun _ ↦ ηBG :=
  funext fun x ↦ inclusionResistivity_of_notMem ηBG ηi (notMem_empty x)

@[simp] theorem inclusionResistivity_univ (ηBG ηi : ℝ) :
    inclusionResistivity ηBG ηi Set.univ = fun _ ↦ ηi :=
  funext fun x ↦ inclusionResistivity_of_mem ηBG ηi (mem_univ x)

@[simp] theorem inclusionResistivity_same (η : ℝ) (A : Set (EuclideanSpace ℝ (Fin 3))) :
    inclusionResistivity η η A = fun _ ↦ η := by
  ext x; by_cases hx : x ∈ A <;> simp [hx]

/-- When $\Omega_C \subseteq A$, `inclusionResistivity` equals $\eta_i$ a.e. on $\Omega_C$. -/
theorem inclusionResistivity_eq_const_ae_of_subset {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    (ηBG ηi : ℝ) {A : Set (EuclideanSpace ℝ (Fin 3))} (hsub : SetLike.coe ΩC ⊆ A) :
    inclusionResistivity ηBG ηi A =ᵐ[volume.restrict (SetLike.coe ΩC)] fun _ ↦ ηi :=
  (ae_restrict_iff' ΩC.isOpen.measurableSet).mpr
    (Filter.Eventually.of_forall fun _ hx ↦ inclusionResistivity_of_mem ηBG ηi (hsub hx))

/-- Every measurable anomaly $A \subseteq \mathbb{R}^3$ with $\eta_{BG} > 0$ and $\eta_i > 0$
defines an admissible resistivity $\eta_A \in L^\infty_+(\Omega_C)$. -/
theorem isAdmissibleResistivity_inclusionResistivity (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    {ηBG ηi : ℝ} (hBG : 0 < ηBG) (hi : 0 < ηi)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) :
    IsAdmissibleResistivity ΩC (inclusionResistivity ηBG ηi A) := by
  classical
  have haesm : AEStronglyMeasurable (inclusionResistivity ηBG ηi A)
      (volume.restrict (SetLike.coe ΩC)) := by
    rw [show inclusionResistivity ηBG ηi A = A.piecewise (fun _ ↦ ηi) (fun _ ↦ ηBG) by
      ext x; by_cases hx : x ∈ A <;> simp [hx]]
    exact (measurable_const.piecewise hA measurable_const).aestronglyMeasurable
  refine isAdmissibleResistivity_iff.mpr ⟨memLp_top_of_bound haesm (max ‖ηi‖ ‖ηBG‖)
    (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]),
    min ηBG ηi, lt_min hBG hi,
    Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩

/-- Pointwise monotonicity of $\eta_A$ for resistive inclusions ($\eta_{BG} \le \eta_i$):
$A_1 \subseteq A_2 \implies \eta_{A_1} \le \eta_{A_2}$. -/
theorem inclusionResistivity_mono {ηBG ηi : ℝ} (h : ηBG ≤ ηi)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))} (hsub : A₁ ⊆ A₂)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inclusionResistivity ηBG ηi A₁ x ≤ inclusionResistivity ηBG ηi A₂ x := by
  by_cases hx₁ : x ∈ A₁
  · simp [hx₁, hsub hx₁]
  · by_cases hx₂ : x ∈ A₂ <;> simp [hx₁, hx₂, h]

/-- Pointwise antitonicity of $\eta_A$ for conductive inclusions ($\eta_i \le \eta_{BG}$):
$A_1 \subseteq A_2 \implies \eta_{A_2} \le \eta_{A_1}$. -/
theorem inclusionResistivity_antitone {ηBG ηi : ℝ} (h : ηi ≤ ηBG)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))} (hsub : A₁ ⊆ A₂)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inclusionResistivity ηBG ηi A₂ x ≤ inclusionResistivity ηBG ηi A₁ x := by
  by_cases hx₁ : x ∈ A₁
  · simp [hx₁, hsub hx₁]
  · by_cases hx₂ : x ∈ A₂ <;> simp [hx₁, hx₂, h]

/-- Leading spectral pole threshold $\lambda_1(\eta_A)$ of a measurable inclusion $A$. -/
def inclusionPoleThreshold (μ₀ : ℝ) {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) {ηBG ηi : ℝ} (hBG : 0 < ηBG) (hi : 0 < ηi)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) : ℝ :=
  poleThreshold μ₀ ΩC hΩC (inclusionResistivity ηBG ηi A)
    (isAdmissibleResistivity_inclusionResistivity ΩC hBG hi hA)

theorem inclusionPoleThreshold_def (μ₀ : ℝ) {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) {ηBG ηi : ℝ} (hBG : 0 < ηBG) (hi : 0 < ηi)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) :
    inclusionPoleThreshold μ₀ hΩC hBG hi hA =
      poleThreshold μ₀ ΩC hΩC (inclusionResistivity ηBG ηi A)
        (isAdmissibleResistivity_inclusionResistivity ΩC hBG hi hA) := by rfl
theorem inclusionPoleThreshold_nonpos (μ₀ : ℝ) {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) {ηBG ηi : ℝ} (hBG : 0 < ηBG) (hi : 0 < ηi)
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) :
    inclusionPoleThreshold μ₀ hΩC hBG hi hA ≤ 0 :=
  (inclusionPoleThreshold_def μ₀ hΩC hBG hi hA).symm ▸ poleThreshold_nonpos _ _ _ _ _

/-- MQS transfer operator $\mathcal{H}_A(\lambda) = \mathcal{H}_{\eta_A}(\lambda)$ associated with
a measurable inclusion $A$. -/
def inclusionTransferOp {μ₀ : ℝ} {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hμ₀ : 0 < μ₀) {ηBG ηi : ℝ}
    (hBG : 0 < ηBG) (hi : 0 < ηi) {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A)
    (lam : ℝ) (hlam : inclusionPoleThreshold μ₀ hΩC hBG hi hA < lam) : HL ΩS →L[ℝ] HL ΩS :=
  transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne (inclusionResistivity ηBG ηi A)
    (isAdmissibleResistivity_inclusionResistivity ΩC hBG hi hA) hμ₀ lam hlam

theorem inclusionTransferOp_def {μ₀ : ℝ} {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hμ₀ : 0 < μ₀) {ηBG ηi : ℝ}
    (hBG : 0 < ηBG) (hi : 0 < ηi) {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A)
    (lam : ℝ) (hlam : inclusionPoleThreshold μ₀ hΩC hBG hi hA < lam) :
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam hlam =
      transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne (inclusionResistivity ηBG ηi A)
        (isAdmissibleResistivity_inclusionResistivity ΩC hBG hi hA) hμ₀ lam
        ((inclusionPoleThreshold_def μ₀ hΩC hBG hi hA).symm ▸ hlam) := by rfl

/-! ### Section 2: Obstacle Transfer Monotonicity and Contrapositive Inclusion Tests -/

/-- For resistive inclusions ($\eta_{BG} \le \eta_i$), $A_1 \subseteq A_2$ implies
$\lambda_1(\eta_{A_2}) \le \lambda_1(\eta_{A_1})$. -/
theorem poleThreshold_inclusion_antitone {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC : Opens (EuclideanSpace ℝ (Fin 3))} {hΩC : Bornology.IsBounded (SetLike.coe ΩC)}
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {ηBG ηi : ℝ} (hBG : 0 < ηBG) (hi : ηBG ≤ ηi)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hsub : A₁ ⊆ A₂) :
    inclusionPoleThreshold μ₀ hΩC hBG (hBG.trans_le hi) hA₂ ≤
      inclusionPoleThreshold μ₀ hΩC hBG (hBG.trans_le hi) hA₁ :=
  poleThreshold_antitone hμ₀ hΩC_ne _ _
    (Filter.Eventually.of_forall (inclusionResistivity_mono hi hsub))

/-- When $\eta_{BG} \le \eta_i$ and $A_1 \subseteq A_2$,
$\max\{\lambda_1(\eta_{A_1}), \lambda_1(\eta_{A_2})\} = \lambda_1(\eta_{A_1})$. -/
theorem max_poleThreshold_inclusion_eq_left {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC : Opens (EuclideanSpace ℝ (Fin 3))} {hΩC : Bornology.IsBounded (SetLike.coe ΩC)}
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {ηBG ηi : ℝ} (hBG : 0 < ηBG) (hi : ηBG ≤ ηi)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hsub : A₁ ⊆ A₂) :
    max (inclusionPoleThreshold μ₀ hΩC hBG (hBG.trans_le hi) hA₁)
        (inclusionPoleThreshold μ₀ hΩC hBG (hBG.trans_le hi) hA₂) =
      inclusionPoleThreshold μ₀ hΩC hBG (hBG.trans_le hi) hA₁ :=
  max_eq_left (poleThreshold_inclusion_antitone hμ₀ hΩC_ne hBG hi hA₁ hA₂ hsub)

/-- Obstacle transfer antitonicity for resistive inclusions ($0 < \eta_{BG} \le \eta_i$):
$A_1 \subseteq A_2 \implies \mathcal{H}_{A_2}(\lambda) \le \mathcal{H}_{A_1}(\lambda)$ above
$\max\{\lambda_1(\eta_{A_1}), \lambda_1(\eta_{A_2})\}$. -/
theorem transferOp_inclusion_antitone {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {ηBG ηi : ℝ} (hBG : 0 < ηBG) (hi : ηBG ≤ ηi)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hsub : A₁ ⊆ A₂) {lam : ℝ}
    (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG (hBG.trans_le hi) hA₁)
      (inclusionPoleThreshold μ₀ hΩC hBG (hBG.trans_le hi) hA₂) < lam) :
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG (hBG.trans_le hi) hA₂ lam (max_lt_iff.mp hlam).2 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG (hBG.trans_le hi) hA₁ lam (max_lt_iff.mp hlam).1 :=
  transferOp_antitone hμ₀ hΩC hΩS hΩC_ne _ _ hlam
    (Filter.Eventually.of_forall (inclusionResistivity_mono hi hsub))

/-- Single-threshold corollary of `transferOp_inclusion_antitone` requiring only
$\lambda > \lambda_1(\eta_{A_1})$. -/
theorem transferOp_inclusion_antitone_of_poleThreshold_lt {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {ηBG ηi : ℝ} (hBG : 0 < ηBG) (hi : ηBG ≤ ηi)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hsub : A₁ ⊆ A₂) {lam : ℝ}
    (hlam₁ : inclusionPoleThreshold μ₀ hΩC hBG (hBG.trans_le hi) hA₁ < lam) :
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG (hBG.trans_le hi) hA₂ lam
        ((poleThreshold_inclusion_antitone hμ₀ hΩC_ne hBG hi hA₁ hA₂ hsub).trans_lt hlam₁) ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG (hBG.trans_le hi) hA₁ lam hlam₁ :=
  transferOp_inclusion_antitone hμ₀ hΩC hΩS hΩC_ne hBG hi hA₁ hA₂ hsub (max_lt hlam₁
    ((poleThreshold_inclusion_antitone hμ₀ hΩC_ne hBG hi hA₁ hA₂ hsub).trans_lt hlam₁))

/-- Contrapositive inclusion test for resistive inclusions ($0 < \eta_{BG} \le \eta_i$):
$\mathcal{H}_{A_2}(\lambda) \not\le \mathcal{H}_{A_1}(\lambda)$ implies $A_1 \not\subseteq A_2$. -/
theorem not_subset_of_not_transferOp_inclusion_le {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {ηBG ηi : ℝ} (hBG : 0 < ηBG) (hi : ηBG ≤ ηi)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hex : ∃ (lam : ℝ) (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG (hBG.trans_le hi) hA₁)
        (inclusionPoleThreshold μ₀ hΩC hBG (hBG.trans_le hi) hA₂) < lam),
      ¬ (inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG (hBG.trans_le hi) hA₂ lam
          (max_lt_iff.mp hlam).2 ≤
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG (hBG.trans_le hi) hA₁ lam
          (max_lt_iff.mp hlam).1)) : ¬ (A₁ ⊆ A₂) := by
  obtain ⟨lam, hlam, hnot⟩ := hex
  exact fun hsub ↦ hnot (transferOp_inclusion_antitone hμ₀ hΩC hΩS hΩC_ne hBG hi hA₁ hA₂ hsub hlam)

/-- For conductive inclusions ($0 < \eta_i \le \eta_{BG}$), $A_1 \subseteq A_2$ implies
$\lambda_1(\eta_{A_1}) \le \lambda_1(\eta_{A_2})$. -/
theorem poleThreshold_conductive_inclusion_mono {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC : Opens (EuclideanSpace ℝ (Fin 3))} {hΩC : Bornology.IsBounded (SetLike.coe ΩC)}
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {ηBG ηi : ℝ} (hi_pos : 0 < ηi) (hi : ηi ≤ ηBG)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hsub : A₁ ⊆ A₂) :
    inclusionPoleThreshold μ₀ hΩC (hi_pos.trans_le hi) hi_pos hA₁ ≤
      inclusionPoleThreshold μ₀ hΩC (hi_pos.trans_le hi) hi_pos hA₂ :=
  poleThreshold_antitone hμ₀ hΩC_ne _ _
    (Filter.Eventually.of_forall (inclusionResistivity_antitone hi hsub))

/-- Obstacle transfer isotonicity for conductive inclusions ($0 < \eta_i \le \eta_{BG}$):
$A_1 \subseteq A_2 \implies \mathcal{H}_{A_1}(\lambda) \le \mathcal{H}_{A_2}(\lambda)$. -/
theorem transferOp_conductive_inclusion_mono {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {ηBG ηi : ℝ} (hi_pos : 0 < ηi) (hi : ηi ≤ ηBG)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hsub : A₁ ⊆ A₂) {lam : ℝ}
    (hlam : max (inclusionPoleThreshold μ₀ hΩC (hi_pos.trans_le hi) hi_pos hA₁)
      (inclusionPoleThreshold μ₀ hΩC (hi_pos.trans_le hi) hi_pos hA₂) < lam) :
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ (hi_pos.trans_le hi) hi_pos hA₁ lam
        (max_lt_iff.mp hlam).1 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ (hi_pos.trans_le hi) hi_pos hA₂ lam
        (max_lt_iff.mp hlam).2 :=
  transferOp_antitone hμ₀ hΩC hΩS hΩC_ne _ _ ((max_comm _ _).trans_lt hlam)
    (Filter.Eventually.of_forall (inclusionResistivity_antitone hi hsub))

/-- Contrapositive inclusion test for conductive inclusions ($0 < \eta_i \le \eta_{BG}$):
$\mathcal{H}_{A_1}(\lambda) \not\le \mathcal{H}_{A_2}(\lambda)$ implies $A_1 \not\subseteq A_2$. -/
theorem not_subset_of_not_transferOp_conductive_inclusion_le {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {ηBG ηi : ℝ} (hi_pos : 0 < ηi) (hi : ηi ≤ ηBG)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hex : ∃ (lam : ℝ) (hlam : max (inclusionPoleThreshold μ₀ hΩC (hi_pos.trans_le hi) hi_pos hA₁)
        (inclusionPoleThreshold μ₀ hΩC (hi_pos.trans_le hi) hi_pos hA₂) < lam),
      ¬ (inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ (hi_pos.trans_le hi) hi_pos hA₁ lam
          (max_lt_iff.mp hlam).1 ≤
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ (hi_pos.trans_le hi) hi_pos hA₂ lam
          (max_lt_iff.mp hlam).2)) : ¬ (A₁ ⊆ A₂) := by
  obtain ⟨lam, hlam, hnot⟩ := hex
  exact fun hsub ↦ hnot
    (transferOp_conductive_inclusion_mono hμ₀ hΩC hΩS hΩC_ne hi_pos hi hA₁ hA₂ hsub hlam)

/-! ### Section 3: Non-Iterative Shape-Enclosure Reconstruction Rules -/

section ReconstructionRules
variable (μ₀ : ℝ) (ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3)))
  (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
  (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hμ₀ : 0 < μ₀) {ηBG ηi : ℝ}
  (hBG : 0 < ηBG) (hi : 0 < ηi) {ι : Type*}
  (T : ι → Set (EuclideanSpace ℝ (Fin 3))) (hT : ∀ j, MeasurableSet (T j))
  (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : MeasurableSet A)

/-- Repaired all-$\lambda$ upper-enclosure reconstruction $A^U$ for resistive inclusions. -/
def upperRecon : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ (j : ι) (_ : ∀ (lam : ℝ) (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1), T j
theorem upperRecon_def : upperRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA =
  ⋃ (j : ι) (_ : ∀ (lam : ℝ) (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1), T j := by
  rfl
@[simp] theorem mem_upperRecon_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ upperRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ↔
      ∃ j : ι, (∀ (lam : ℝ) (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
          (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2 ≤
          inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1) ∧
        x ∈ T j := by simp [upperRecon]

/-- Repaired single-parameter upper-enclosure reconstruction $A^U(\lambda^*)$. -/
def upperReconSingle (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ (j : ι) (_ : inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar
      (max_lt_iff.mp (hlamStar j)).2 ≤
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar (max_lt_iff.mp (hlamStar j)).1),
    T j
theorem upperReconSingle_def (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) :
    upperReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar =
      ⋃ (j : ι) (_ : inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar
          (max_lt_iff.mp (hlamStar j)).2 ≤
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar
          (max_lt_iff.mp (hlamStar j)).1), T j := by rfl
@[simp] theorem mem_upperReconSingle_iff (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ upperReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar ↔
      ∃ j : ι, (inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar
          (max_lt_iff.mp (hlamStar j)).2 ≤
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar
          (max_lt_iff.mp (hlamStar j)).1) ∧ x ∈ T j := by simp [upperReconSingle]

/-- Outer single-parameter containment $A^U \subseteq A^U(\lambda^*)$. -/
theorem upperRecon_subset_upperReconSingle (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) :
    upperRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ⊆
      upperReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar := by
  rintro x hx; rw [mem_upperRecon_iff] at hx; rw [mem_upperReconSingle_iff]
  obtain ⟨j, hj, hxT⟩ := hx; exact ⟨j, hj lamStar (hlamStar j), hxT⟩

/-- Exact inner containment $A \subseteq A^U$ when $\eta_{BG} \le \eta_i$ and
$A = \bigcup_{j \in I} T_j$. -/
theorem subset_upperRecon (hcontrast : ηBG ≤ ηi) {I : Set ι} (hAI : A = ⋃ j ∈ I, T j) :
    A ⊆ upperRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA := by
  intro x hx; rw [hAI, mem_iUnion₂] at hx; obtain ⟨j, hjI, hxT⟩ := hx
  rw [mem_upperRecon_iff]; refine ⟨j, fun lam hlam ↦ ?_, hxT⟩
  exact transferOp_inclusion_antitone hμ₀ hΩC hΩS hΩC_ne hBG hcontrast (hT j) hA
    (hAI ▸ subset_biUnion_of_mem hjI) hlam

/-- Complete upper-bound enclosure chain $A \subseteq A^U \subseteq A^U(\lambda^*)$. -/
theorem upperRecon_enclosure_chain (hcontrast : ηBG ≤ ηi) {I : Set ι} (hAI : A = ⋃ j ∈ I, T j)
    (lamStar : ℝ) (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) :
    A ⊆ upperRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ∧
      upperRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ⊆
        upperReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar :=
  ⟨subset_upperRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA hcontrast hAI,
    upperRecon_subset_upperReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar
      hlamStar⟩

/-- Repaired all-$\lambda$ lower-enclosure reconstruction $A^L$ for resistive inclusions. -/
def lowerRecon : Set (EuclideanSpace ℝ (Fin 3)) :=
  SetLike.coe ΩC ∩ ⋂ (j : ι) (_ : ∀ (lam : ℝ)
    (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2), T j
theorem lowerRecon_def : lowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA =
  SetLike.coe ΩC ∩ ⋂ (j : ι) (_ : ∀ (lam : ℝ)
    (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2), T j := by
  rfl
@[simp] theorem mem_lowerRecon_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ lowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ↔
      x ∈ SetLike.coe ΩC ∧ ∀ j : ι, (∀ (lam : ℝ)
        (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
          (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1 ≤
          inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2) →
        x ∈ T j := by simp [lowerRecon]

/-- Repaired single-parameter lower-enclosure reconstruction $A^L(\lambda^*)$. -/
def lowerReconSingle (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) : Set (EuclideanSpace ℝ (Fin 3)) :=
  SetLike.coe ΩC ∩ ⋂ (j : ι) (_ :
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar (max_lt_iff.mp (hlamStar j)).1 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar (max_lt_iff.mp (hlamStar j)).2), T j
theorem lowerReconSingle_def (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) :
    lowerReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar =
      SetLike.coe ΩC ∩ ⋂ (j : ι) (_ :
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar
            (max_lt_iff.mp (hlamStar j)).1 ≤
          inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar
            (max_lt_iff.mp (hlamStar j)).2), T j := by rfl
@[simp] theorem mem_lowerReconSingle_iff (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ lowerReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar ↔
      x ∈ SetLike.coe ΩC ∧ ∀ j : ι, (inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar
          (max_lt_iff.mp (hlamStar j)).1 ≤
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar
          (max_lt_iff.mp (hlamStar j)).2) → x ∈ T j := by simp [lowerReconSingle]

/-- Inner single-parameter containment $A^L(\lambda^*) \subseteq A^L$. -/
theorem lowerReconSingle_subset_lowerRecon (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) :
    lowerReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar ⊆
      lowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA := by
  intro x hx; rw [mem_lowerReconSingle_iff] at hx; rw [mem_lowerRecon_iff]
  exact ⟨hx.1, fun j hj ↦ hx.2 j (hj lamStar (hlamStar j))⟩

/-- Exact outer containment $A^L \subseteq A$ when $\eta_{BG} \le \eta_i$ and
$A = \Omega_C \cap \bigcap_{j \in I} T_j$. -/
theorem lowerRecon_subset (hcontrast : ηBG ≤ ηi) {I : Set ι}
    (hAI : A = SetLike.coe ΩC ∩ ⋂ j ∈ I, T j) :
    lowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ⊆ A := by
  intro x hx; rw [mem_lowerRecon_iff] at hx; rw [hAI, mem_inter_iff, mem_iInter₂]
  refine ⟨hx.1, fun j hjI ↦ hx.2 j fun lam hlam ↦ ?_⟩
  exact transferOp_inclusion_antitone hμ₀ hΩC hΩS hΩC_ne hBG hcontrast hA (hT j)
    (hAI ▸ inter_subset_right.trans (biInter_subset_of_mem hjI)) ((max_comm _ _).trans_lt hlam)

/-- Outer containment $A^L \subseteq A$ for nonempty $I$ with $T_j \subseteq \Omega_C$. -/
theorem lowerRecon_subset_biInter (hcontrast : ηBG ≤ ηi) {I : Set ι} (hI : I.Nonempty)
    (hT_sub : ∀ j ∈ I, T j ⊆ SetLike.coe ΩC) (hAI : A = ⋂ j ∈ I, T j) :
    lowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ⊆ A := by
  obtain ⟨j₀, hj₀⟩ := hI
  refine lowerRecon_subset μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA hcontrast (I := I) ?_
  rw [hAI]; exact (inter_eq_right.mpr ((biInter_subset_of_mem hj₀).trans (hT_sub j₀ hj₀))).symm

/-- Complete lower-bound enclosure chain $A^L(\lambda^*) \subseteq A^L \subseteq A$. -/
theorem lowerRecon_enclosure_chain (hcontrast : ηBG ≤ ηi) {I : Set ι}
    (hAI : A = SetLike.coe ΩC ∩ ⋂ j ∈ I, T j) (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) :
    lowerReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar ⊆
        lowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ∧
      lowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ⊆ A :=
  ⟨lowerReconSingle_subset_lowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar
      hlamStar,
    lowerRecon_subset μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA hcontrast hAI⟩

/-- Unreversed all-$\lambda$ upper-enclosure rule from `\eqref{eqn:r0}`. -/
def literalUpperRecon : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ (j : ι) (_ : ∀ (lam : ℝ) (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2), T j
theorem literalUpperRecon_def : literalUpperRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA =
  ⋃ (j : ι) (_ : ∀ (lam : ℝ) (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2), T j := by
  rfl
@[simp] theorem mem_literalUpperRecon_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ literalUpperRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ↔
      ∃ j : ι, (∀ (lam : ℝ) (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
          (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1 ≤
          inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2) ∧
        x ∈ T j := by simp [literalUpperRecon]

/-- Unreversed single-parameter upper-enclosure rule from `\eqref{eqn:UB_SO}`. -/
def literalUpperReconSingle (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ (j : ι) (_ : inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar
      (max_lt_iff.mp (hlamStar j)).1 ≤
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar (max_lt_iff.mp (hlamStar j)).2), T j
theorem literalUpperReconSingle_def (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) :
    literalUpperReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar =
      ⋃ (j : ι) (_ : inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar
          (max_lt_iff.mp (hlamStar j)).1 ≤
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar
          (max_lt_iff.mp (hlamStar j)).2), T j := by rfl
@[simp] theorem mem_literalUpperReconSingle_iff (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ literalUpperReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar ↔
      ∃ j : ι, (inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar
          (max_lt_iff.mp (hlamStar j)).1 ≤
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar
          (max_lt_iff.mp (hlamStar j)).2) ∧ x ∈ T j := by simp [literalUpperReconSingle]

/-- Unconditional single-parameter containment for `literalUpperRecon`. -/
theorem literalUpperRecon_subset_literalUpperReconSingle (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) :
    literalUpperRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ⊆
      literalUpperReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar := by
  rintro x hx; rw [mem_literalUpperRecon_iff] at hx; rw [mem_literalUpperReconSingle_iff]
  obtain ⟨j, hj, hxT⟩ := hx; exact ⟨j, hj lamStar (hlamStar j), hxT⟩

/-- In the conductive-inclusion regime ($0 < \eta_i \le \eta_{BG}$), `literalUpperRecon` encloses
$A = \bigcup_{j \in I} T_j$. -/
theorem subset_literalUpperRecon_of_conductive (hcond : ηi ≤ ηBG) {I : Set ι}
    (hAI : A = ⋃ j ∈ I, T j) :
    A ⊆ literalUpperRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA := by
  intro x hx; rw [hAI, mem_iUnion₂] at hx; obtain ⟨j, hjI, hxT⟩ := hx
  rw [mem_literalUpperRecon_iff]; refine ⟨j, fun lam hlam ↦ ?_, hxT⟩
  exact transferOp_conductive_inclusion_mono hμ₀ hΩC hΩS hΩC_ne hi hcond (hT j) hA
    (hAI ▸ subset_biUnion_of_mem hjI) hlam

/-- Unreversed all-$\lambda$ lower-enclosure rule from `\eqref{eqn:LB}`. -/
def literalLowerRecon : Set (EuclideanSpace ℝ (Fin 3)) :=
  SetLike.coe ΩC ∩ ⋂ (j : ι) (_ : ∀ (lam : ℝ)
    (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1), T j
theorem literalLowerRecon_def : literalLowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA =
  SetLike.coe ΩC ∩ ⋂ (j : ι) (_ : ∀ (lam : ℝ)
    (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1), T j := by
  rfl
@[simp] theorem mem_literalLowerRecon_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ literalLowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ↔
      x ∈ SetLike.coe ΩC ∧ ∀ j : ι, (∀ (lam : ℝ)
        (hlam : max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
          (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lam),
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lam (max_lt_iff.mp hlam).2 ≤
          inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lam (max_lt_iff.mp hlam).1) →
        x ∈ T j := by simp [literalLowerRecon]

/-- Unreversed single-parameter lower-enclosure rule from `\eqref{eqn:LB_SO}`. -/
def literalLowerReconSingle (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) : Set (EuclideanSpace ℝ (Fin 3)) :=
  SetLike.coe ΩC ∩ ⋂ (j : ι) (_ :
    inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar (max_lt_iff.mp (hlamStar j)).2 ≤
      inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar (max_lt_iff.mp (hlamStar j)).1),
    T j
theorem literalLowerReconSingle_def (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) :
    literalLowerReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar =
      SetLike.coe ΩC ∩ ⋂ (j : ι) (_ :
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar (max_lt_iff.mp (hlamStar j)).2 ≤
          inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar
            (max_lt_iff.mp (hlamStar j)).1), T j := by rfl
@[simp] theorem mem_literalLowerReconSingle_iff (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ literalLowerReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar ↔
      x ∈ SetLike.coe ΩC ∧ ∀ j : ι, (inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA lamStar
          (max_lt_iff.mp (hlamStar j)).2 ≤
        inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi (hT j) lamStar
          (max_lt_iff.mp (hlamStar j)).1) → x ∈ T j := by simp [literalLowerReconSingle]

/-- Unconditional single-parameter containment for `literalLowerRecon`. -/
theorem literalLowerReconSingle_subset_literalLowerRecon (lamStar : ℝ)
    (hlamStar : ∀ j, max (inclusionPoleThreshold μ₀ hΩC hBG hi (hT j))
      (inclusionPoleThreshold μ₀ hΩC hBG hi hA) < lamStar) :
    literalLowerReconSingle μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA lamStar hlamStar ⊆
      literalLowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA := by
  intro x hx; rw [mem_literalLowerReconSingle_iff] at hx; rw [mem_literalLowerRecon_iff]
  exact ⟨hx.1, fun j hj ↦ hx.2 j (hj lamStar (hlamStar j))⟩

/-- In the conductive-inclusion regime ($0 < \eta_i \le \eta_{BG}$), `literalLowerRecon` is
contained in $A = \Omega_C \cap \bigcap_{j \in I} T_j$. -/
theorem literalLowerRecon_subset_of_conductive (hcond : ηi ≤ ηBG) {I : Set ι}
    (hAI : A = SetLike.coe ΩC ∩ ⋂ j ∈ I, T j) :
    literalLowerRecon μ₀ ΩC ΩS hΩC hΩS hΩC_ne hμ₀ hBG hi T hT A hA ⊆ A := by
  intro x hx; rw [mem_literalLowerRecon_iff] at hx; rw [hAI, mem_inter_iff, mem_iInter₂]
  refine ⟨hx.1, fun j hjI ↦ hx.2 j fun lam hlam ↦ ?_⟩
  exact transferOp_conductive_inclusion_mono hμ₀ hΩC hΩS hΩC_ne hi hcond hA (hT j)
    (hAI ▸ inter_subset_right.trans (biInter_subset_of_mem hjI)) ((max_comm _ _).trans_lt hlam)
end ReconstructionRules

/-! ### Section 4: Resolvent Continuity, Counterexamples, and Exact 3D Ball Recovery -/

/-- Dominated-convergence $L^2(\Omega_C)$ multiplier continuity: if $\eta_n \to \eta_{\mathrm{lim}}$
almost everywhere on $\Omega_C$ with $|\eta_{\mathrm{lim}} - \eta_n| \le M$ on $\Omega_C$, then
$\|(\eta_{\mathrm{lim}} - \eta_n) v\|_{L^2(\Omega_C)} \to 0$. -/
theorem tendsto_norm_mulResistivity_sub_zero (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    {η : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hη : ∀ n, MemLp (η n) ⊤ (volume.restrict (SetLike.coe ΩC)))
    {ηLim : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hηLim : MemLp ηLim ⊤ (volume.restrict (SetLike.coe ΩC)))
    (hM : ∃ M : ℝ, ∀ n, ∀ x ∈ SetLike.coe ΩC, |ηLim x - η n x| ≤ M)
    (htend : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), Tendsto (fun n ↦ η n x) atTop (𝓝 (ηLim x)))
    (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe ΩC))) :
    Tendsto (fun n ↦ ‖mulResistivity ΩC (ηLim - η n) (hηLim.sub (hη n)) v‖) atTop (𝓝 0) := by
  obtain ⟨M, hM_le⟩ := hM; let K : ℝ := max M 0
  have hsq_eq (n : ℕ) : ‖mulResistivity ΩC (ηLim - η n) (hηLim.sub (hη n)) v‖ ^ 2 =
      ∫ x in SetLike.coe ΩC, (ηLim x - η n x) ^ 2 * ‖v x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_mulResistivity ΩC (ηLim - η n) (hηLim.sub (hη n)) v] with x hx
    rw [hx, Pi.sub_apply, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hint_dom : Integrable (fun x ↦ K ^ 2 * ‖v x‖ ^ 2) (volume.restrict (SetLike.coe ΩC)) :=
    ((L2.integrable_inner v v).const_mul (K ^ 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_self_eq_norm_sq])
  have hsq_tend : Tendsto (fun n ↦ ∫ x in SetLike.coe ΩC, (ηLim x - η n x) ^ 2 * ‖v x‖ ^ 2)
      atTop (𝓝 0) := by
    have hF_meas (n : ℕ) : AEStronglyMeasurable (fun x ↦ (ηLim x - η n x) ^ 2 * ‖v x‖ ^ 2)
        (volume.restrict (SetLike.coe ΩC)) :=
      ((hηLim.sub (hη n)).aestronglyMeasurable.pow 2).mul ((Lp.aestronglyMeasurable v).norm.pow 2)
    have h_bound (n : ℕ) : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC),
        ‖(ηLim x - η n x) ^ 2 * ‖v x‖ ^ 2‖ ≤ K ^ 2 * ‖v x‖ ^ 2 := by
      refine (ae_restrict_iff' ΩC.isOpen.measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx ↦ ?_)
      have hsq : (ηLim x - η n x) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (le_max_right M 0)]
          exact (hM_le n x hx).trans (le_max_left M 0))
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have h_lim : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC),
        Tendsto (fun n ↦ (ηLim x - η n x) ^ 2 * ‖v x‖ ^ 2) atTop (𝓝 (0 : ℝ)) :=
      htend.mono fun x hx ↦ by
        rw [show (0 : ℝ) = (ηLim x - ηLim x) ^ 2 * ‖v x‖ ^ 2 by simp]
        exact (((tendsto_const_nhds (x := ηLim x)).sub hx).pow 2).mul_const (‖v x‖ ^ 2)
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun x ↦ K ^ 2 * ‖v x‖ ^ 2) hF_meas hint_dom
        h_bound h_lim
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖mulResistivity ΩC (ηLim - η n)
      (hηLim.sub (hη n)) v‖ ^ 2)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp (hsq_tend.congr fun n ↦ (hsq_eq n).symm)
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

private lemma tendsto_symm_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : ℕ → H ≃L[ℝ] H) (eLim : H ≃L[ℝ] H) (T : ℕ → H →L[ℝ] H) (TLim : H →L[ℝ] H)
    (he : ∀ n x, e n x = T n x) (heLim : ∀ x, eLim x = TLim x) {C : ℝ}
    (hinv : ∀ n, ‖((e n).symm : H →L[ℝ] H)‖ ≤ C) {w : H}
    (htend : Tendsto (fun n ↦ ‖(TLim - T n) (eLim.symm w)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (e n).symm w) atTop (𝓝 (eLim.symm w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using htend.const_mul C)
  have hsub : (e n).symm w - eLim.symm w = (e n).symm ((TLim - T n) (eLim.symm w)) :=
    (e n).injective <| by
      rw [map_sub, (e n).apply_symm_apply, (e n).apply_symm_apply, he n,
        sub_apply, ← heLim, eLim.apply_symm_apply]
  rw [hsub]
  exact (le_opNorm ((e n).symm : H →L[ℝ] H) _).trans
    (mul_le_mul_of_nonneg_right (hinv n) (norm_nonneg _))

private lemma norm_forwardImpedanceOp_sub_le (μ₀ : ℝ) (ΩC : Opens Vec3)
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) {α β : Vec3 → ℝ}
    (hα : MemLp α ⊤ (volume.restrict (SetLike.coe ΩC)))
    (hβ : MemLp β ⊤ (volume.restrict (SetLike.coe ΩC))) (lam : ℝ) (v : HL ΩC) :
    ‖(forwardImpedanceOp μ₀ ΩC hΩC β hβ lam -
      forwardImpedanceOp μ₀ ΩC hΩC α hα lam) v‖ ≤
      ‖mulResistivity ΩC (β - α) (hβ.sub hα) (inclHL ΩC v)‖ := by
  rw [DFunLike.congr_fun (forwardImpedanceOp_sub_left μ₀ ΩC hΩC hα hβ lam) v,
    projResistivityOp_apply]
  exact norm_projHL_apply_le ΩC _

/-- Resolvent quadratic-form continuity of `transferOp` at $\lambda \ge 0$ under uniformly
coercive, uniformly bounded almost-everywhere convergence $\eta_n \to \eta_{\mathrm{lim}}$. -/
theorem tendsto_inner_transferOp_of_ae_tendsto {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    {η : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ} (hη : ∀ n, IsAdmissibleResistivity ΩC (η n))
    {ηLim : EuclideanSpace ℝ (Fin 3) → ℝ} (hηLim : IsAdmissibleResistivity ΩC ηLim)
    {η₀ : ℝ} (hη₀_pos : 0 < η₀)
    (hη₀ : ∀ n, ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), η₀ ≤ η n x)
    (hM : ∃ M : ℝ, ∀ n, ∀ x ∈ SetLike.coe ΩC, |ηLim x - η n x| ≤ M)
    (htend : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), Tendsto (fun n ↦ η n x) atTop (𝓝 (ηLim x)))
    {lam : ℝ} (hlam_nn : 0 ≤ lam)
    (hlam : ∀ n, poleThreshold μ₀ ΩC hΩC (η n) (hη n) < lam)
    (hlamLim : poleThreshold μ₀ ΩC hΩC ηLim hηLim < lam) (jS : HL ΩS) :
    Tendsto (fun n ↦ ⟪transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne (η n) (hη n) hμ₀ lam (hlam n) jS, jS⟫_ℝ)
      atTop (𝓝 ⟪transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne ηLim hηLim hμ₀ lam hlamLim jS, jS⟫_ℝ) := by
  have htend_symm : Tendsto
      (fun n ↦ (forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne (η n) (hη n) hμ₀ lam (hlam n)).symm
        ((-lam) • projAcs μ₀ ΩC ΩS hΩC hΩS jS))
      atTop
      (𝓝 ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne ηLim hηLim hμ₀ lam hlamLim).symm
        ((-lam) • projAcs μ₀ ΩC ΩS hΩC hΩS jS))) := by
    refine tendsto_symm_apply (C := η₀⁻¹)
      (fun n ↦ forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne (η n) (hη n) hμ₀ lam (hlam n))
      (forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne ηLim hηLim hμ₀ lam hlamLim)
      (fun n ↦ forwardImpedanceOp μ₀ ΩC hΩC (η n) (hη n).memLp lam)
      (forwardImpedanceOp μ₀ ΩC hΩC ηLim hηLim.memLp lam)
      (fun n ↦ forwardImpedanceEquiv_apply μ₀ ΩC hΩC hΩC_ne (η n) (hη n) hμ₀ lam (hlam n))
      (forwardImpedanceEquiv_apply μ₀ ΩC hΩC hΩC_ne ηLim hηLim hμ₀ lam hlamLim)
      (fun n ↦ ?_) ?_
    · have hle := norm_forwardImpedanceEquiv_symm_le μ₀ ΩC hΩC hΩC_ne (η n) (hη n) hμ₀ lam
        (hlam n) hη₀_pos (hη₀ n)
      have hfac : η₀ * (1 + min 0 lam * tau1 μ₀ ΩC hΩC (η n) (hη n)) = η₀ := by
        rw [min_eq_left hlam_nn, zero_mul, add_zero, mul_one]
      exact hle.trans_eq (congr_arg Inv.inv hfac)
    · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_norm_mulResistivity_sub_zero ΩC (fun n ↦ (hη n).memLp) hηLim.memLp hM htend
          (inclHL ΩC ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne ηLim hηLim hμ₀ lam hlamLim).symm
            ((-lam) • projAcs μ₀ ΩC ΩS hΩC hΩS jS))))
      exact norm_forwardImpedanceOp_sub_le μ₀ ΩC hΩC (hη n).memLp hηLim.memLp lam _
  have hlim : ⟪(forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne ηLim hηLim hμ₀ lam hlamLim).symm
        ((-lam) • projAcs μ₀ ΩC ΩS hΩC hΩS jS), (-lam) • projAcs μ₀ ΩC ΩS hΩC hΩS jS⟫_ℝ =
      ⟪transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne ηLim hηLim hμ₀ lam hlamLim jS, jS⟫_ℝ :=
    (inner_transferOp_eq μ₀ ΩC ΩS hΩC hΩS hΩC_ne ηLim hηLim hμ₀ lam hlamLim jS jS).symm
  exact (hlim ▸ (htend_symm.inner tendsto_const_nhds)).congr fun n ↦
    (inner_transferOp_eq μ₀ ΩC ΩS hΩC hΩS hΩC_ne (η n) (hη n) hμ₀ lam (hlam n) jS jS).symm

section CoaxialCounterexamplesAndRecovery
private abbrev coaxΩC : Opens Vec3 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
private abbrev coaxΩS : Opens Vec3 := ⟨Metric.ball (WithLp.toLp 2 ![0, 0, 3]) 1, Metric.isOpen_ball⟩
private lemma coaxΩC_ne : (SetLike.coe coaxΩC).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
private def coaxH {S : Set Vec3} (hS : MeasurableSet S) : HL coaxΩS →L[ℝ] HL coaxΩS :=
  inclusionTransferOp Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne zero_lt_one
    zero_lt_one zero_lt_two hS 1 ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one)

private lemma coaxH_def {S : Set Vec3} (hS : MeasurableSet S) :
    coaxH hS = inclusionTransferOp Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
      zero_lt_one zero_lt_one zero_lt_two hS 1
      ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) := rfl

private lemma coaxH_eq {S : Set Vec3} (hS : MeasurableSet S)
    (hlam : inclusionPoleThreshold 1 Metric.isBounded_ball zero_lt_one zero_lt_two hS < 1) :
    coaxH hS = inclusionTransferOp Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
      zero_lt_one zero_lt_one zero_lt_two hS 1 hlam := rfl

private lemma coaxH_eq_transferOp {S : Set Vec3} (hS : MeasurableSet S)
    (hlam : poleThreshold 1 coaxΩC Metric.isBounded_ball (inclusionResistivity 1 2 S)
      (isAdmissibleResistivity_inclusionResistivity coaxΩC zero_lt_one zero_lt_two hS) < 1) :
    coaxH hS = transferOp 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
      (inclusionResistivity 1 2 S)
      (isAdmissibleResistivity_inclusionResistivity coaxΩC zero_lt_one zero_lt_two hS)
      zero_lt_one 1 hlam := rfl

private lemma one_le_inclusionResistivity_one_two (S : Set Vec3) (x : Vec3) :
    1 ≤ inclusionResistivity 1 2 S x := by
  by_cases hx : x ∈ S
  · rw [inclusionResistivity_of_mem 1 2 hx]; norm_num
  · rw [inclusionResistivity_of_notMem 1 2 hx]

private lemma abs_sub_inclusionResistivity_one_two_le (c : ℝ) (hc : c = 1 ∨ c = 2)
    (S : Set Vec3) (x : Vec3) : |c - inclusionResistivity 1 2 S x| ≤ 1 := by
  rcases hc with rfl | rfl <;> by_cases hx : x ∈ S
  · rw [inclusionResistivity_of_mem 1 2 hx]; norm_num
  · rw [inclusionResistivity_of_notMem 1 2 hx]; norm_num
  · rw [inclusionResistivity_of_mem 1 2 hx]; norm_num
  · rw [inclusionResistivity_of_notMem 1 2 hx]; norm_num

private lemma norm_axis0_vec (t : ℝ) : ‖(WithLp.toLp 2 ![t, 0, 0] : Vec3)‖ = |t| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg t), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, sq_abs]; simp

private lemma volume_singleton_zero_eq_zero : (volume : Measure Vec3) {0} = 0 := by
  rw [← Submodule.bot_coe (R := ℝ) (M := Vec3)]
  refine Measure.addHaar_submodule volume ⊥ fun htop ↦ ?_
  have hmem : (WithLp.toLp 2 ![1, 0, 0] : Vec3) ∈ (⊥ : Submodule ℝ Vec3) := htop ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  have h0 := congr_arg (fun v : Vec3 ↦ v 0) hmem; norm_num at h0

private lemma volume_hyperplane_coord0_eq_zero :
    (volume : Measure Vec3) {x : Vec3 | x 0 = 0} = 0 := by
  let K : Submodule ℝ Vec3 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).ker
  refine Measure.addHaar_submodule volume K fun htop ↦ ?_
  have hmem : (WithLp.toLp 2 ![1, 0, 0] : Vec3) ∈ K := htop ▸ Submodule.mem_top
  change (WithLp.toLp 2 ![1, 0, 0] : Vec3) 0 = 0 at hmem; norm_num at hmem

private lemma ae_ne_zero : ∀ᵐ x : Vec3 ∂volume, x ≠ 0 := by
  rw [ae_iff, show {a : Vec3 | ¬a ≠ 0} = {0} from by ext; simp]
  exact volume_singleton_zero_eq_zero

private lemma ae_ne_zero_restrict (s : Set Vec3) : ∀ᵐ x ∂volume.restrict s, x ≠ 0 :=
  ae_restrict_of_ae ae_ne_zero

private lemma ae_coord0_ne_zero : ∀ᵐ x : Vec3 ∂volume, x 0 ≠ 0 := by
  rw [ae_iff, show {a : Vec3 | ¬a 0 ≠ 0} = {x : Vec3 | x 0 = 0} from by ext; simp]
  exact volume_hyperplane_coord0_eq_zero

private lemma not_le_of_inner_lt_clm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A B : X →L[ℝ] X} {u : X} (hlt : ⟪B u, u⟫_ℝ < ⟪A u, u⟫_ℝ) : ¬ (A ≤ B) := fun hle ↦ by
  have hge := (ContinuousLinearMap.le_def.mp hle).inner_nonneg_left u
  rw [sub_apply, inner_sub_left] at hge; linarith

private lemma eventually_inv_nat_add_lt {δ : ℝ} (hδ : 0 < δ) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + c) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hN_pos : 0 < (N : ℝ) := (div_pos one_pos hδ).trans hN
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [div_lt_iff₀ (by linarith)]; nlinarith

private lemma inner_symm_lt_of_pos_diff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {e₁ e₂ : X ≃L[ℝ] X} (he₁ : IsSelfAdjoint (e₁ : X →L[ℝ] X))
    (hc₁ : ∃ c₁ > 0, ∀ u : X, c₁ * ‖u‖ ^ 2 ≤ ⟪e₁ u, u⟫_ℝ)
    (hle : (e₁ : X →L[ℝ] X) ≤ (e₂ : X →L[ℝ] X)) {w : X}
    (hpos : 0 < ⟪((e₂ : X →L[ℝ] X) - (e₁ : X →L[ℝ] X)) (e₁.symm w), e₁.symm w⟫_ℝ) :
    ⟪e₂.symm w, w⟫_ℝ < ⟪e₁.symm w, w⟫_ℝ := by
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := hc₁
  refine sub_pos.mp ?_; rw [inner_symm_sub_inner_symm he₁ w]
  have h1 := hc₁_le (e₁.symm w - e₂.symm w)
  have h2 := (ContinuousLinearMap.le_def.mp hle).inner_nonneg_left (e₂.symm w)
  by_contra hnot; push Not at hnot
  have heq : e₂.symm w = e₁.symm w := (sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))))).symm
  rw [heq, sub_self, map_zero, inner_zero_left, zero_add] at hnot; linarith

private lemma inner_symm_lt_of_op_diff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {e₁ e₂ : X ≃L[ℝ] X} {T₁ T₂ D : X →L[ℝ] X}
    (he₁ : (e₁ : X →L[ℝ] X) = T₁) (he₂ : (e₂ : X →L[ℝ] X) = T₂)
    (hsa₁ : IsSelfAdjoint T₁) (hc₁ : ∃ c₁ > 0, ∀ u : X, c₁ * ‖u‖ ^ 2 ≤ ⟪T₁ u, u⟫_ℝ)
    (hle : T₁ ≤ T₂) (hsub : T₂ - T₁ = D) {w : X} (hpos : 0 < ⟪D (e₁.symm w), e₁.symm w⟫_ℝ) :
    ⟪e₂.symm w, w⟫_ℝ < ⟪e₁.symm w, w⟫_ℝ := by
  refine inner_symm_lt_of_pos_diff (he₁.symm ▸ hsa₁) ?_ (he₁.symm ▸ he₂.symm ▸ hle) ?_
  · obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := hc₁
    exact ⟨c₁, hc₁_pos, fun u ↦ (hc₁_le u).trans_eq (by rw [← he₁]; rfl)⟩
  · rwa [he₁, he₂, hsub]

private lemma inner_transferOp_one_eq {μ₀ : ℝ} {ΩC ΩS : Opens Vec3}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {η : Vec3 → ℝ} (hη : IsAdmissibleResistivity ΩC η)
    (hμ₀ : 0 < μ₀) (hlam : poleThreshold μ₀ ΩC hΩC η hη < 1) (u v : HL ΩS) :
    ⟪transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ 1 hlam u, v⟫_ℝ =
      ⟪(forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ 1 hlam).symm
        (projAcs μ₀ ΩC ΩS hΩC hΩS u), projAcs μ₀ ΩC ΩS hΩC hΩS v⟫_ℝ :=
  (inner_transferOp_eq_sq_mul μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ 1 hlam u v).trans
    ((congr_arg (· * _) (one_pow 2)).trans (one_mul _))

private lemma inner_inclusionTransferOp_one_eq {μ₀ : ℝ} {ΩC ΩS : Opens Vec3}
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) {ηBG ηi : ℝ} (hBG : 0 < ηBG) (hi : 0 < ηi)
    {A : Set Vec3} (hA : MeasurableSet A) (hμ₀ : 0 < μ₀)
    (hlam : inclusionPoleThreshold μ₀ hΩC hBG hi hA < 1) (u v : HL ΩS) :
    ⟪inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ hBG hi hA 1 hlam u, v⟫_ℝ =
      ⟪(forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne (inclusionResistivity ηBG ηi A)
        (isAdmissibleResistivity_inclusionResistivity ΩC hBG hi hA) hμ₀ 1
        ((inclusionPoleThreshold_def μ₀ hΩC hBG hi hA).symm ▸ hlam)).symm
        (projAcs μ₀ ΩC ΩS hΩC hΩS u), projAcs μ₀ ΩC ΩS hΩC hΩS v⟫_ℝ :=
  inner_transferOp_one_eq hΩC hΩS hΩC_ne
    (isAdmissibleResistivity_inclusionResistivity ΩC hBG hi hA) hμ₀
    ((inclusionPoleThreshold_def μ₀ hΩC hBG hi hA).symm ▸ hlam) u v

private lemma setIntegral_sub_inclusionResistivity_one_two {ΩC : Opens Vec3}
    {B : Set Vec3} (hB : MeasurableSet B) (hB_sub : B ⊆ SetLike.coe ΩC)
    (h1 : MemLp (fun _ : Vec3 ↦ (1 : ℝ)) ⊤ (volume.restrict (SetLike.coe ΩC)))
    (hB_lp : MemLp (inclusionResistivity 1 2 B) ⊤ (volume.restrict (SetLike.coe ΩC)))
    (v : HL ΩC) :
    ⟪v, projResistivityOp ΩC (inclusionResistivity 1 2 B - fun _ ↦ 1) (hB_lp.sub h1) v⟫_ℝ =
      ∫ x in B, ‖(inclHL ΩC v) x‖ ^ 2 := by
  rw [inner_projResistivityOp_self_eq_setIntegral]
  have hind : (fun x ↦ (inclusionResistivity 1 2 B - fun _ : Vec3 ↦ (1 : ℝ)) x *
      ‖(inclHL ΩC v) x‖ ^ 2) = B.indicator (fun x ↦ ‖(inclHL ΩC v) x‖ ^ 2) := by
    ext x; by_cases hx : x ∈ B
    · simp only [Pi.sub_apply, inclusionResistivity_of_mem 1 2 hx,
        Set.indicator_of_mem hx]; ring
    · simp only [Pi.sub_apply, inclusionResistivity_of_notMem 1 2 hx, sub_self, zero_mul,
        Set.indicator_of_notMem hx]
  rw [hind, setIntegral_indicator hB, inter_eq_right.mpr hB_sub]

private lemma inner_transferOp_lt_const_of_setIntegral_pos {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    {ΩC ΩS : Opens Vec3} (hΩC : Bornology.IsBounded (SetLike.coe ΩC))
    (hΩS : Bornology.IsBounded (SetLike.coe ΩS)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    {B : Set Vec3} (hB : MeasurableSet B) (hB_sub : B ⊆ SetLike.coe ΩC)
    (hlam1 : poleThreshold μ₀ ΩC hΩC (fun _ ↦ 1) (isAdmissibleResistivity_const ΩC zero_lt_one) < 1)
    (hlamB : inclusionPoleThreshold μ₀ hΩC zero_lt_one zero_lt_two hB < 1) (jS : HL ΩS)
    (hint_pos : 0 < ∫ x in B, ‖(inclHL ΩC ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne (fun _ ↦ 1)
      (isAdmissibleResistivity_const ΩC zero_lt_one) hμ₀ 1 hlam1).symm
      (projAcs μ₀ ΩC ΩS hΩC hΩS jS))) x‖ ^ 2) :
    ⟪inclusionTransferOp hΩC hΩS hΩC_ne hμ₀ zero_lt_one zero_lt_two hB 1 hlamB jS, jS⟫_ℝ <
      ⟪transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne (fun _ ↦ 1)
        (isAdmissibleResistivity_const ΩC zero_lt_one) hμ₀ 1 hlam1 jS, jS⟫_ℝ := by
  let hadm1 : IsAdmissibleResistivity ΩC (fun _ ↦ 1) :=
    isAdmissibleResistivity_const ΩC zero_lt_one
  have hadmB : IsAdmissibleResistivity ΩC (inclusionResistivity 1 2 B) :=
    isAdmissibleResistivity_inclusionResistivity ΩC zero_lt_one zero_lt_two hB
  have hlamB' : poleThreshold μ₀ ΩC hΩC (inclusionResistivity 1 2 B) hadmB < 1 :=
    (inclusionPoleThreshold_def μ₀ hΩC zero_lt_one zero_lt_two hB).symm ▸ hlamB
  rw [inner_inclusionTransferOp_one_eq hΩC hΩS hΩC_ne zero_lt_one zero_lt_two hB hμ₀ hlamB jS jS,
    inner_transferOp_one_eq hΩC hΩS hΩC_ne hadm1 hμ₀ hlam1 jS jS]
  refine inner_symm_lt_of_op_diff
    (coe_forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne (fun _ ↦ 1) hadm1 hμ₀ 1 hlam1)
    (coe_forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne (inclusionResistivity 1 2 B) hadmB hμ₀ 1 hlamB')
    (isSelfAdjoint_forwardImpedanceOp μ₀ ΩC hΩC (fun _ ↦ 1) hadm1.memLp 1)
    ⟨1, zero_lt_one, fun u ↦ ?_⟩
    ((forwardImpedanceOp_le_iff μ₀ ΩC hΩC hadm1.memLp hadmB.memLp 1).mp
      (projResistivityOp_mono hadm1.memLp hadmB.memLp
        (Filter.Eventually.of_forall fun x ↦ one_le_inclusionResistivity_one_two B x)))
    (forwardImpedanceOp_sub_left μ₀ ΩC hΩC hadm1.memLp hadmB.memLp 1) ?_
  · have hle1 := le_inner_forwardImpedanceOp_self (hΩC := hΩC) hμ₀.le hadm1 1 u
    have hfac : 1 + min 0 (1 : ℝ) * tau1 μ₀ ΩC hΩC (fun _ ↦ 1) hadm1 = 1 := by
      rw [min_eq_left zero_le_one, zero_mul, add_zero]
    rw [hfac, one_mul] at hle1; rw [real_inner_comm]
    exact (le_inner_projResistivityOp_self hadm1.memLp
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) u).trans hle1
  · rw [real_inner_comm, setIntegral_sub_inclusionResistivity_one_two hB hB_sub
      hadm1.memLp hadmB.memLp]
    exact hint_pos

private lemma tendsto_inner_coaxH_const {S : ℕ → Set Vec3} (hS : ∀ n, MeasurableSet (S n))
    {c : ℝ} (hc : c = 1 ∨ c = 2) (hc_pos : 0 < c)
    (htend : ∀ᵐ x ∂volume.restrict (SetLike.coe coaxΩC),
      Tendsto (fun n ↦ inclusionResistivity 1 2 (S n) x) atTop (𝓝 c)) (jS : HL coaxΩS) :
    Tendsto (fun n ↦ ⟪coaxH (hS n) jS, jS⟫_ℝ) atTop
      (𝓝 ⟪transferOp 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
        (fun _ ↦ c) (isAdmissibleResistivity_const coaxΩC hc_pos) zero_lt_one 1
        ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS, jS⟫_ℝ) := by
  have hcoax (n : ℕ) : coaxH (hS n) =
      transferOp 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
        (inclusionResistivity 1 2 (S n))
        (isAdmissibleResistivity_inclusionResistivity coaxΩC zero_lt_one zero_lt_two (hS n))
        zero_lt_one 1 ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) :=
    coaxH_eq_transferOp (hS n) _
  simp only [hcoax]
  exact tendsto_inner_transferOp_of_ae_tendsto zero_lt_one Metric.isBounded_ball
    Metric.isBounded_ball coaxΩC_ne
    (fun n ↦ isAdmissibleResistivity_inclusionResistivity coaxΩC zero_lt_one zero_lt_two (hS n))
    (isAdmissibleResistivity_const coaxΩC hc_pos) zero_lt_one
    (fun n ↦ Filter.Eventually.of_forall fun x ↦ one_le_inclusionResistivity_one_two (S n) x)
    ⟨1, fun n x _ ↦ abs_sub_inclusionResistivity_one_two_le c hc (S n) x⟩ htend zero_le_one
    (fun n ↦ (poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one)
    ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS

private lemma tendsto_coaxH_shrinking (jS : HL coaxΩS) :
    Tendsto (fun m : ℕ ↦ ⟪coaxH (S := Metric.ball 0 (1 / ((m : ℝ) + 2)))
        Metric.isOpen_ball.measurableSet jS, jS⟫_ℝ) atTop
      (𝓝 ⟪transferOp 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
        (fun _ ↦ 1) (isAdmissibleResistivity_const coaxΩC zero_lt_one) zero_lt_one 1
        ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS, jS⟫_ℝ) :=
  tendsto_inner_coaxH_const (S := fun m : ℕ ↦ Metric.ball 0 (1 / ((m : ℝ) + 2)))
    (fun _ ↦ Metric.isOpen_ball.measurableSet) (Or.inl rfl) zero_lt_one
    ((ae_ne_zero_restrict (SetLike.coe coaxΩC)).mono fun _x hx ↦ tendsto_nhds_of_eventually_eq <|
      (eventually_inv_nat_add_lt (norm_pos_iff.mpr hx) 2 zero_le_two).mono fun _m hm ↦
        inclusionResistivity_of_notMem 1 2 (fun hmem ↦ hm.not_ge (mem_ball_zero_iff.mp hmem).le))
    jS

private lemma exists_proper_balls_inner_lt :
    ∃ (ε r : ℝ) (jS : HL coaxΩS), 0 < ε ∧ ε ≤ 1 / 4 ∧ 2 / 3 ≤ r ∧ r < 1 ∧
      ⟪coaxH (S := Metric.ball 0 r) Metric.isOpen_ball.measurableSet jS, jS⟫_ℝ <
        ⟪coaxH (S := Metric.ball 0 ε) Metric.isOpen_ball.measurableSet jS, jS⟫_ℝ := by
  obtain ⟨_, _, ⟨jS, hlt⟩, _⟩ := not_transferOp_monotone_coaxial_balls
  let v1 : ℝ := ⟪transferOp 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
    (fun _ ↦ 1) (isAdmissibleResistivity_const coaxΩC zero_lt_one) zero_lt_one 1
    ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS, jS⟫_ℝ
  let v2 : ℝ := ⟪transferOp 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
    (fun _ ↦ 2) (isAdmissibleResistivity_const coaxΩC zero_lt_two) zero_lt_one 1
    ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS, jS⟫_ℝ
  have hv : v2 < v1 := hlt
  let mid : ℝ := (v1 + v2) / 2
  have htend_exp : Tendsto (fun n : ℕ ↦ ⟪coaxH (S := Metric.ball 0 (1 - 1 / ((n : ℝ) + 2)))
      Metric.isOpen_ball.measurableSet jS, jS⟫_ℝ) atTop (𝓝 v2) :=
    tendsto_inner_coaxH_const (S := fun n : ℕ ↦ Metric.ball 0 (1 - 1 / ((n : ℝ) + 2)))
      (fun _ ↦ Metric.isOpen_ball.measurableSet) (Or.inr rfl) zero_lt_two
      ((ae_restrict_iff' coaxΩC.isOpen.measurableSet).mpr <| Filter.Eventually.of_forall fun _x hx ↦
        tendsto_nhds_of_eventually_eq <|
          (eventually_inv_nat_add_lt (sub_pos.mpr (mem_ball_zero_iff.mp hx)) 2 zero_le_two).mono
            fun _n hn ↦ inclusionResistivity_of_mem 1 2 (by rw [mem_ball_zero_iff]; linarith))
      jS
  have hmid_gt : v2 < mid := by dsimp [mid]; linarith
  have hmid_lt : mid < v1 := by dsimp [mid]; linarith
  obtain ⟨n, hn_lt, hn_ge⟩ := (((tendsto_order.mp htend_exp).2 mid hmid_gt).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨m, hm_gt, hm_ge⟩ := (((tendsto_order.mp (tendsto_coaxH_shrinking jS)).1 mid hmid_lt).and
    (eventually_ge_atTop 2)).exists
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  refine ⟨1 / ((m : ℝ) + 2), 1 - 1 / ((n : ℝ) + 2), jS, by positivity, ?_, ?_, ?_,
    hn_lt.trans hm_gt⟩
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  · have : 1 / ((n : ℝ) + 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith

private def annularCover (a b c d : ℝ) : Fin 3 → Set Vec3
  | 0 => Metric.ball 0 b
  | 1 => Metric.ball 0 c \ Metric.closedBall 0 a
  | 2 => Metric.ball 0 1 \ Metric.closedBall 0 d

private lemma annularCover_props {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc1 : c < 1) (hd : 0 < d) (hdc : d < c) :
    (∀ j, IsOpen (annularCover a b c d j) ∧ (annularCover a b c d j).Nonempty) ∧
      (⋃ j, annularCover a b c d j) = Metric.ball 0 1 ∧
      Metric.ball 0 c = ⋃ j ∈ ({0, 1} : Set (Fin 3)), annularCover a b c d j := by
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · fin_cases j
    · exact ⟨Metric.isOpen_ball, 0, Metric.mem_ball_self (ha.trans hab)⟩
    · refine ⟨Metric.isOpen_ball.sdiff Metric.isClosed_closedBall, WithLp.toLp 2 ![b, 0, 0], ?_⟩
      change WithLp.toLp 2 ![b, 0, 0] ∈ Metric.ball 0 c \ Metric.closedBall 0 a
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, norm_axis0_vec,
        abs_of_pos (ha.trans hab)]
      exact ⟨hbc, not_le.mpr hab⟩
    · refine ⟨Metric.isOpen_ball.sdiff Metric.isClosed_closedBall, WithLp.toLp 2 ![c, 0, 0], ?_⟩
      change WithLp.toLp 2 ![c, 0, 0] ∈ Metric.ball 0 1 \ Metric.closedBall 0 d
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, norm_axis0_vec,
        abs_of_pos (hd.trans hdc)]
      exact ⟨hc1, not_le.mpr hdc⟩
  · ext x; rw [mem_iUnion]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hx ↦ ?_⟩
    · fin_cases j
      · exact Metric.ball_subset_ball (hbc.trans hc1).le hj
      · exact Metric.ball_subset_ball hc1.le hj.1
      · exact hj.1
    · by_cases hxb : ‖x‖ < b
      · exact ⟨0, mem_ball_zero_iff.mpr hxb⟩
      · by_cases hxc : ‖x‖ < c
        · exact ⟨1, mem_ball_zero_iff.mpr hxc, fun hle ↦ hxb (by
            rw [mem_closedBall_zero_iff] at hle; linarith)⟩
        · exact ⟨2, hx, fun hle ↦ hxc (by
            rw [mem_closedBall_zero_iff] at hle; linarith)⟩
  · ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_cases hxb : ‖x‖ < b
      · exact mem_biUnion (Or.inl rfl) (mem_ball_zero_iff.mpr hxb)
      · exact mem_biUnion (Or.inr rfl) ⟨hx, fun hle ↦ hxb (by
          rw [mem_closedBall_zero_iff] at hle; linarith)⟩
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      rcases hj with rfl | rfl
      · exact Metric.ball_subset_ball hbc.le hxj
      · exact hxj.1

/-- Disproof of the unreversed inclusion implication in `\label{monotransinclu}` under resistive
contrast $\eta_{BG} = 1 < 2 = \eta_i$: there exist nonempty proper compactly contained coaxial open
balls $A_1 = B(0, \varepsilon) \subset A_2 = B(0, r) \Subset B(0, 1) = \Omega_C$ coupled to
$\Omega_S = B((0, 0, 3), 1)$ with $\neg(\mathcal{H}_{A_1}(1) \le \mathcal{H}_{A_2}(1))$. -/
theorem not_monotransinclu_literal_proper_balls :
    let ΩC : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ΩS : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (WithLp.toLp 2 ![0, 0, 3]) 1, Metric.isOpen_ball⟩
    let hΩC_ne : (SetLike.coe ΩC).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    ∃ (ε r : ℝ), 0 < ε ∧ ε < r ∧ r < 1 ∧
      let A₁ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 ε
      let A₂ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 r
      A₁.Nonempty ∧ A₁ ⊂ A₂ ∧ closure A₂ ⊆ SetLike.coe ΩC ∧
        ¬ (inclusionTransferOp (ΩC := ΩC) (ΩS := ΩS) Metric.isBounded_ball Metric.isBounded_ball
            hΩC_ne zero_lt_one zero_lt_one zero_lt_two (A := A₁) Metric.isOpen_ball.measurableSet 1
            ((inclusionPoleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) ≤
          inclusionTransferOp (ΩC := ΩC) (ΩS := ΩS) Metric.isBounded_ball Metric.isBounded_ball
            hΩC_ne zero_lt_one zero_lt_one zero_lt_two (A := A₂) Metric.isOpen_ball.measurableSet 1
            ((inclusionPoleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one)) := by
  intro ΩC ΩS hΩC_ne
  obtain ⟨ε, r, _, hε_pos, hε_le, hr_ge, hr_lt, hlt⟩ := exists_proper_balls_inner_lt
  have hεr : ε < r := by linarith
  rw [coaxH_def, coaxH_def] at hlt
  refine ⟨ε, r, hε_pos, hεr, hr_lt, ⟨0, Metric.mem_ball_self hε_pos⟩,
    ⟨Metric.ball_subset_ball hεr.le, fun hsub ↦ ?_⟩,
    closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hr_lt),
    not_le_of_inner_lt_clm hlt⟩
  have hp₂ : (WithLp.toLp 2 ![ε, 0, 0] : Vec3) ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff, norm_axis0_vec, abs_of_pos hε_pos]; exact hεr
  have hp₁ := hsub hp₂
  rw [mem_ball_zero_iff, norm_axis0_vec, abs_of_pos hε_pos] at hp₁; exact lt_irrefl ε hp₁

/-- Disproof of the unreversed upper-bound enclosure Equation (774) under resistive contrast
$\eta_{BG} = 1 < 2 = \eta_i$: on a 3-open-set cover $\{T_0, T_1, T_2\}$ of $\Omega_C = B(0, 1)$
with $A = T_0 \cup T_1 = B(0, r)$, $0 \in A$ yet $0 \notin A^U_{\mathrm{lit}}(1)$, refuting both
$A \subseteq A^U_{\mathrm{lit}}(1)$ and $A \subseteq A^U_{\mathrm{lit}}$. -/
theorem not_literalUpperRecon_enclosure_balls :
    let ΩC : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ΩS : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (WithLp.toLp 2 ![0, 0, 3]) 1, Metric.isOpen_ball⟩
    let hΩC_ne : (SetLike.coe ΩC).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    ∃ (T : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))) (hT : ∀ j, MeasurableSet (T j))
      (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : MeasurableSet A) (I : Set (Fin 3)),
      (∀ j, IsOpen (T j) ∧ (T j).Nonempty) ∧ (⋃ j, T j) = SetLike.coe ΩC ∧ A = (⋃ j ∈ I, T j) ∧
      (∀ hlamStar,
        ¬ (A ⊆ literalUpperReconSingle 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne
          zero_lt_one zero_lt_one zero_lt_two T hT A hA 1 hlamStar)) ∧
      ¬ (A ⊆ literalUpperRecon 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne
        zero_lt_one zero_lt_one zero_lt_two T hT A hA) := by
  intro ΩC ΩS hΩC_ne
  obtain ⟨ε, r, jS, hε_pos, hε_le, hr_ge, hr_lt, hlt⟩ := exists_proper_balls_inner_lt
  obtain ⟨hTo_ne, hcov, hAI⟩ := annularCover_props (a := ε / 2) (b := ε) (c := r) (d := 1 / 2)
    (by linarith) (by linarith) (by linarith) hr_lt (by norm_num) (by linarith)
  let T := annularCover (ε / 2) ε r (1 / 2)
  have hTm : ∀ j, MeasurableSet (T j) := fun j ↦ (hTo_ne j).1.measurableSet
  have hAm : MeasurableSet (Metric.ball (0 : Vec3) r) := Metric.isOpen_ball.measurableSet
  have hlamStar₀ : ∀ j : Fin 3, max (inclusionPoleThreshold 1 (ΩC := ΩC) Metric.isBounded_ball
      zero_lt_one zero_lt_two (hTm j)) (inclusionPoleThreshold 1 (ΩC := ΩC) Metric.isBounded_ball
      zero_lt_one zero_lt_two hAm) < 1 := fun _ ↦
    max_lt ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one)
      ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one)
  have hnot_single : ∀ hlamStar, ¬ (Metric.ball 0 r ⊆ literalUpperReconSingle 1 ΩC ΩS
      Metric.isBounded_ball Metric.isBounded_ball hΩC_ne zero_lt_one zero_lt_one zero_lt_two T hTm
      (Metric.ball 0 r) hAm 1 hlamStar) := fun hlamStar hsub ↦ by
    obtain ⟨j, hj_le, hj0⟩ := (mem_literalUpperReconSingle_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
      (hsub (Metric.mem_ball_self (by linarith)))
    fin_cases j
    · have hlt' := hlt
      rw [coaxH_eq (S := Metric.ball 0 r) Metric.isOpen_ball.measurableSet
          (max_lt_iff.mp (hlamStar 0)).2,
        coaxH_eq (S := Metric.ball 0 ε) Metric.isOpen_ball.measurableSet
          (max_lt_iff.mp (hlamStar 0)).1] at hlt'
      exact not_le_of_inner_lt_clm hlt' hj_le
    · exact hj0.2 (by rw [mem_closedBall_zero_iff, norm_zero]; linarith)
    · exact hj0.2 (by rw [mem_closedBall_zero_iff, norm_zero]; norm_num)
  exact ⟨T, hTm, Metric.ball 0 r, hAm, {0, 1}, hTo_ne, hcov, hAI, hnot_single,
    fun hsub ↦ hnot_single hlamStar₀ (hsub.trans
      (literalUpperRecon_subset_literalUpperReconSingle 1 ΩC ΩS Metric.isBounded_ball
        Metric.isBounded_ball hΩC_ne zero_lt_one zero_lt_one zero_lt_two T hTm (Metric.ball 0 r)
        hAm 1 hlamStar₀))⟩

private def slabCover (ε : ℝ) : Fin 2 → Set Vec3
  | 0 => Metric.ball 0 1 ∩ {x : Vec3 | x 0 < ε}
  | 1 => Metric.ball 0 1 ∩ {x : Vec3 | -ε < x 0}

private def slabAnomaly (ε : ℝ) : Set Vec3 := Metric.ball 0 1 ∩ {x : Vec3 | -ε < x 0 ∧ x 0 < ε}

private lemma isOpen_slabCover (ε : ℝ) (k : Fin 2) : IsOpen (slabCover ε k) := by
  fin_cases k
  · exact Metric.isOpen_ball.inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const)
  · exact Metric.isOpen_ball.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)

private lemma isOpen_slabAnomaly (ε : ℝ) : IsOpen (slabAnomaly ε) :=
  Metric.isOpen_ball.inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const))

private lemma exists_halfBall_setIntegral_pos {u : HL coaxΩC} (hu : u ≠ 0) :
    0 < (∫ x in slabCover 0 0, ‖(inclHL coaxΩC u) x‖ ^ 2) ∨
      0 < (∫ x in slabCover 0 1, ‖(inclHL coaxΩC u) x‖ ^ 2) := by
  have hint_full : IntegrableOn (fun x ↦ ‖(inclHL coaxΩC u) x‖ ^ 2) (SetLike.coe coaxΩC) volume :=
    (L2.integrable_inner (inclHL coaxΩC u) (inclHL coaxΩC u)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_self_eq_norm_sq])
  have hsum_pos : 0 < (∫ x in slabCover 0 0, ‖(inclHL coaxΩC u) x‖ ^ 2) +
      (∫ x in slabCover 0 1, ‖(inclHL coaxΩC u) x‖ ^ 2) := by
    have hdisj : Disjoint (slabCover 0 0) (slabCover 0 1) := disjoint_left.mpr fun x hxm hxp ↦ by
      change x ∈ Metric.ball 0 1 ∧ x 0 < 0 at hxm; change x ∈ Metric.ball 0 1 ∧ -0 < x 0 at hxp
      linarith [hxm.2, hxp.2]
    rw [← setIntegral_union hdisj (isOpen_slabCover 0 1).measurableSet
      (hint_full.mono_set inter_subset_left) (hint_full.mono_set inter_subset_left)]
    have hae_eq : (slabCover 0 0 ∪ slabCover 0 1 : Set Vec3) =ᵐ[volume] SetLike.coe coaxΩC := by
      rw [Filter.eventuallyEqSet_iff]
      refine ae_coord0_ne_zero.mono fun x hx ↦ ?_
      change (x ∈ Metric.ball 0 1 ∧ x 0 < 0) ∨ (x ∈ Metric.ball 0 1 ∧ -0 < x 0) ↔
        x ∈ Metric.ball 0 1
      rw [neg_zero]; exact ⟨by rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb,
        fun hb ↦ (lt_or_gt_of_ne hx).imp (fun h ↦ ⟨hb, h⟩) (fun h ↦ ⟨hb, h⟩)⟩
    rw [setIntegral_congr_set hae_eq, show (∫ x in SetLike.coe coaxΩC, ‖(inclHL coaxΩC u) x‖ ^ 2) =
        ‖u‖ ^ 2 by
      rw [← norm_inclHL_apply coaxΩC u, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [real_inner_self_eq_norm_sq])]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  by_contra hboth; push Not at hboth; linarith

private lemma coaxH_anti_of_subset {S₁ S₂ : Set Vec3} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (hsub : S₁ ⊆ S₂) : coaxH hS₂ ≤ coaxH hS₁ :=
  transferOp_inclusion_antitone zero_lt_one (ΩC := coaxΩC) (ΩS := coaxΩS)
    Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne zero_lt_one one_le_two hS₁ hS₂ hsub
    (max_lt ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one)
      ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one))

private lemma not_inclusionTransferOp_le_of_not_coaxH_le {S₁ S₂ : Set Vec3}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hnot : ¬ (coaxH hS₁ ≤ coaxH hS₂))
    (hlam₁ : inclusionPoleThreshold 1 (ΩC := coaxΩC) Metric.isBounded_ball zero_lt_one
      zero_lt_two hS₁ < 1)
    (hlam₂ : inclusionPoleThreshold 1 (ΩC := coaxΩC) Metric.isBounded_ball zero_lt_one
      zero_lt_two hS₂ < 1) :
    ¬ (inclusionTransferOp (ΩC := coaxΩC) (ΩS := coaxΩS) Metric.isBounded_ball
        Metric.isBounded_ball coaxΩC_ne zero_lt_one zero_lt_one zero_lt_two hS₁ 1 hlam₁ ≤
      inclusionTransferOp (ΩC := coaxΩC) (ΩS := coaxΩS) Metric.isBounded_ball
        Metric.isBounded_ball coaxΩC_ne zero_lt_one zero_lt_one zero_lt_two hS₂ 1 hlam₂) :=
  hnot

private lemma inner_transferOp_halfBall_lt_const :
    ∃ jS : HL coaxΩS,
      (⟪coaxH (isOpen_slabCover 0 0).measurableSet jS, jS⟫_ℝ <
        ⟪transferOp 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
          (fun _ ↦ 1) (isAdmissibleResistivity_const coaxΩC zero_lt_one) zero_lt_one 1
          ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS, jS⟫_ℝ) ∨
      (⟪coaxH (isOpen_slabCover 0 1).measurableSet jS, jS⟫_ℝ <
        ⟪transferOp 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
          (fun _ ↦ 1) (isAdmissibleResistivity_const coaxΩC zero_lt_one) zero_lt_one 1
          ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS, jS⟫_ℝ) := by
  obtain ⟨jS, _, _, hjS_ne⟩ := exists_projAcs_ne_zero_coaxial_balls (μ₀ := 1) zero_lt_one
  refine ⟨jS, ?_⟩
  have h1 : IsAdmissibleResistivity coaxΩC (fun _ ↦ 1) :=
    isAdmissibleResistivity_const coaxΩC zero_lt_one
  have hlam1 : poleThreshold 1 coaxΩC Metric.isBounded_ball (fun _ ↦ 1) h1 < 1 :=
    (poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one
  have hu1_ne :
      (forwardImpedanceEquiv 1 coaxΩC Metric.isBounded_ball coaxΩC_ne (fun _ ↦ 1) h1 zero_lt_one 1
        hlam1).symm (projAcs 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball jS) ≠ 0 :=
    (map_ne_zero_iff _ (ContinuousLinearEquiv.injective _)).mpr hjS_ne
  rcases exists_halfBall_setIntegral_pos hu1_ne with hneg | hpos
  · exact Or.inl (inner_transferOp_lt_const_of_setIntegral_pos zero_lt_one Metric.isBounded_ball
      Metric.isBounded_ball coaxΩC_ne (isOpen_slabCover 0 0).measurableSet inter_subset_left hlam1
      ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS hneg)
  · exact Or.inr (inner_transferOp_lt_const_of_setIntegral_pos zero_lt_one Metric.isBounded_ball
      Metric.isBounded_ball coaxΩC_ne (isOpen_slabCover 0 1).measurableSet inter_subset_left hlam1
      ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS hpos)

/-- Disproof of the unreversed lower-bound enclosure Equation (791) under resistive contrast
$\eta_{BG} = 1 < 2 = \eta_i$: on a 2-open-slab cover $\{T_0, T_1\}$ of $\Omega_C = B(0, 1)$ with
nonempty open intersection $A = T_0 \cap T_1$, neither $A^L_{\mathrm{lit}}(1) \subseteq A$ nor
$A^L_{\mathrm{lit}} \subseteq A$ holds. -/
theorem not_literalLowerRecon_enclosure_slabs :
    let ΩC : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ΩS : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (WithLp.toLp 2 ![0, 0, 3]) 1, Metric.isOpen_ball⟩
    let hΩC_ne : (SetLike.coe ΩC).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    ∃ (T : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))) (hT : ∀ k, MeasurableSet (T k))
      (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : MeasurableSet A),
      (∀ k, IsOpen (T k) ∧ (T k).Nonempty) ∧ IsOpen A ∧ A.Nonempty ∧
      (⋃ k, T k) = SetLike.coe ΩC ∧ A = SetLike.coe ΩC ∩ (⋂ k ∈ (Set.univ : Set (Fin 2)), T k) ∧
      (∀ hlamStar,
        ¬ (literalLowerReconSingle 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne
          zero_lt_one zero_lt_one zero_lt_two T hT A hA 1 hlamStar ⊆ A)) ∧
      ¬ (literalLowerRecon 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne
        zero_lt_one zero_lt_one zero_lt_two T hT A hA ⊆ A) := by
  intro ΩC ΩS hΩC_ne
  obtain ⟨jS, hhalf⟩ := inner_transferOp_halfBall_lt_const
  have htend_slab : Tendsto (fun m : ℕ ↦ ⟪coaxH (S := slabAnomaly (1 / ((m : ℝ) + 4)))
      (isOpen_slabAnomaly _).measurableSet jS, jS⟫_ℝ) atTop
      (𝓝 ⟪transferOp 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
        (fun _ ↦ 1) (isAdmissibleResistivity_const coaxΩC zero_lt_one) zero_lt_one 1
        ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS, jS⟫_ℝ) :=
    tendsto_inner_coaxH_const (S := fun m : ℕ ↦ slabAnomaly (1 / ((m : ℝ) + 4)))
      (fun _ ↦ (isOpen_slabAnomaly _).measurableSet) (Or.inl rfl) zero_lt_one
      ((ae_restrict_of_ae ae_coord0_ne_zero).mono fun x hx ↦
        tendsto_nhds_of_eventually_eq <|
          (eventually_inv_nat_add_lt (abs_pos.mpr hx) 4 (by norm_num)).mono fun m hm ↦
            inclusionResistivity_of_notMem 1 2 fun hmem ↦ by
              linarith [abs_lt.mpr hmem.2])
      jS
  have hex_m : ∃ (m : ℕ) (k₀ : Fin 2),
      ¬ (coaxH (isOpen_slabAnomaly (1 / ((m : ℝ) + 4))).measurableSet ≤
      coaxH (isOpen_slabCover (1 / ((m : ℝ) + 4)) k₀).measurableSet) := by
    rcases hhalf with hlt0 | hlt1
    · obtain ⟨m, hm⟩ := ((tendsto_order.mp htend_slab).1
        ⟪coaxH (isOpen_slabCover 0 0).measurableSet jS, jS⟫_ℝ hlt0).exists
      refine ⟨m, 0, not_le_of_inner_lt_clm (lt_of_le_of_lt ?_ hm)⟩
      have hle' := coaxH_anti_of_subset (isOpen_slabCover 0 0).measurableSet
        (isOpen_slabCover (1 / ((m : ℝ) + 4)) 0).measurableSet
        (by rintro x ⟨hx1, hx2⟩; have hx2' : x 0 < 0 := hx2
            exact ⟨hx1, hx2'.trans (by positivity)⟩)
      have hge := (ContinuousLinearMap.le_def.mp hle').inner_nonneg_left jS
      rw [sub_apply, inner_sub_left] at hge; linarith
    · obtain ⟨m, hm⟩ := ((tendsto_order.mp htend_slab).1
        ⟪coaxH (isOpen_slabCover 0 1).measurableSet jS, jS⟫_ℝ hlt1).exists
      refine ⟨m, 1, not_le_of_inner_lt_clm (lt_of_le_of_lt ?_ hm)⟩
      have hε_pos : 0 < 1 / ((m : ℝ) + 4) := by positivity
      have hle' := coaxH_anti_of_subset (isOpen_slabCover 0 1).measurableSet
        (isOpen_slabCover (1 / ((m : ℝ) + 4)) 1).measurableSet
        (by rintro x ⟨hx1, hx2⟩; have hx2' : -0 < x 0 := hx2; rw [neg_zero] at hx2'
            exact ⟨hx1, (neg_lt_zero.mpr hε_pos).trans hx2'⟩)
      have hge := (ContinuousLinearMap.le_def.mp hle').inner_nonneg_left jS
      rw [sub_apply, inner_sub_left] at hge; linarith
  obtain ⟨m, k₀, hnot_k₀⟩ := hex_m; let ε : ℝ := 1 / ((m : ℝ) + 4)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 4 := by
    dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hTm : ∀ k, MeasurableSet (slabCover ε k) := fun k ↦ (isOpen_slabCover ε k).measurableSet
  have hAm : MeasurableSet (slabAnomaly ε) := (isOpen_slabAnomaly ε).measurableSet
  have hcov : (⋃ k, slabCover ε k) = SetLike.coe ΩC := by
    ext x; rw [mem_iUnion, Fin.exists_fin_two]
    change (x ∈ Metric.ball 0 1 ∧ x 0 < ε) ∨ (x ∈ Metric.ball 0 1 ∧ -ε < x 0) ↔ x ∈ Metric.ball 0 1
    refine ⟨by rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb, fun hb ↦ ?_⟩
    exact (le_or_gt (x 0) 0).imp (fun h ↦ ⟨hb, h.trans_lt hε_pos⟩)
      (fun h ↦ ⟨hb, (neg_lt_zero.mpr hε_pos).trans h⟩)
  have hAI : slabAnomaly ε = SetLike.coe ΩC ∩ ⋂ k ∈ (Set.univ : Set (Fin 2)), slabCover ε k := by
    ext x; simp only [slabAnomaly, mem_inter_iff, mem_iInter, mem_univ, forall_const,
      Fin.forall_fin_two]
    change x ∈ Metric.ball 0 1 ∧ (-ε < x 0 ∧ x 0 < ε) ↔
      x ∈ Metric.ball 0 1 ∧ (x ∈ Metric.ball 0 1 ∧ x 0 < ε) ∧ (x ∈ Metric.ball 0 1 ∧ -ε < x 0)
    tauto
  have hlamStar₀ : ∀ k : Fin 2, max (inclusionPoleThreshold 1 (ΩC := ΩC) Metric.isBounded_ball
      zero_lt_one zero_lt_two (hTm k)) (inclusionPoleThreshold 1 (ΩC := ΩC) Metric.isBounded_ball
      zero_lt_one zero_lt_two hAm) < 1 := fun _ ↦
    max_lt ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one)
      ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one)
  have hnot_single : ∀ hlamStar, ¬ (literalLowerReconSingle 1 ΩC ΩS Metric.isBounded_ball
      Metric.isBounded_ball hΩC_ne zero_lt_one zero_lt_one zero_lt_two (slabCover ε) hTm
      (slabAnomaly ε) hAm 1 hlamStar ⊆ slabAnomaly ε) := fun hlamStar hsub ↦ by
    fin_cases k₀
    · let p : Vec3 := WithLp.toLp 2 ![1 / 2, 0, 0]
      have hp_ball : p ∈ Metric.ball (0 : Vec3) 1 := by
        rw [mem_ball_zero_iff, norm_axis0_vec]; norm_num
      have hpA := hsub ((mem_literalLowerReconSingle_iff 1 ΩC ΩS Metric.isBounded_ball
        Metric.isBounded_ball hΩC_ne zero_lt_one zero_lt_one zero_lt_two (slabCover ε) hTm
        (slabAnomaly ε) hAm 1 hlamStar).mpr ⟨hp_ball, fun k hk ↦ by
          fin_cases k
          · exact False.elim (not_inclusionTransferOp_le_of_not_coaxH_le hAm (hTm 0) hnot_k₀
              (max_lt_iff.mp (hlamStar 0)).2 (max_lt_iff.mp (hlamStar 0)).1 hk)
          · exact ⟨hp_ball, by simp [p]; linarith⟩⟩)
      have : (p 0 : ℝ) < ε := hpA.2.2; simp only [p, Matrix.cons_val_zero] at this; linarith
    · let p : Vec3 := WithLp.toLp 2 ![-1 / 2, 0, 0]
      have hp_ball : p ∈ Metric.ball (0 : Vec3) 1 := by
        rw [mem_ball_zero_iff, norm_axis0_vec]; norm_num
      have hpA := hsub ((mem_literalLowerReconSingle_iff 1 ΩC ΩS Metric.isBounded_ball
        Metric.isBounded_ball hΩC_ne zero_lt_one zero_lt_one zero_lt_two (slabCover ε) hTm
        (slabAnomaly ε) hAm 1 hlamStar).mpr ⟨hp_ball, fun k hk ↦ by
          fin_cases k
          · exact ⟨hp_ball, by simp [p]; linarith⟩
          · exact False.elim (not_inclusionTransferOp_le_of_not_coaxH_le hAm (hTm 1) hnot_k₀
              (max_lt_iff.mp (hlamStar 1)).2 (max_lt_iff.mp (hlamStar 1)).1 hk)⟩)
      have : -ε < (p 0 : ℝ) := hpA.2.1; simp only [p, Matrix.cons_val_zero] at this; linarith
  refine ⟨slabCover ε, hTm, slabAnomaly ε, hAm, fun k ↦ ⟨isOpen_slabCover ε k, ?_⟩,
    isOpen_slabAnomaly ε, ⟨0, Metric.mem_ball_self zero_lt_one, by simp [hε_pos]⟩, hcov, hAI,
    hnot_single, fun hsub ↦ hnot_single hlamStar₀ ((literalLowerReconSingle_subset_literalLowerRecon
      1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne zero_lt_one zero_lt_one zero_lt_two
      (slabCover ε) hTm (slabAnomaly ε) hAm 1 hlamStar₀).trans hsub)⟩
  fin_cases k <;> exact ⟨0, Metric.mem_ball_self zero_lt_one, by simp [hε_pos]⟩

/-- Exact 3D coaxial-ball shape-recovery benchmark: for $\Omega_C = B(0, 1)$,
$\Omega_S = B((0, 0, 3), 1)$, $\mu_0 = 1$, and resistive contrast $\eta_{BG} = 1 < 2 = \eta_i$,
there exists $\varepsilon \in (0, 1/3)$ such that for $A = B(0, 3\varepsilon) \Subset \Omega_C$
and the 3-open-set cover $T_0 = B(0, 2\varepsilon)$, $T_1 = B(0, 3\varepsilon) \setminus
\overline{B(0, \varepsilon)}$, $T_2 = B(0, 1) \setminus \overline{B(0, 2\varepsilon)}$ of
$\Omega_C$, the exterior annulus $T_2$ is strictly rejected at $\lambda^* = 1$ and both
`upperRecon` and `upperReconSingle` recover $A$ exactly. -/
theorem exists_exact_upperRecon_coaxial_balls :
    let ΩC : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ΩS : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (WithLp.toLp 2 ![0, 0, 3]) 1, Metric.isOpen_ball⟩
    let hΩC_ne : (SetLike.coe ΩC).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 3 ∧
      let A : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (3 * ε)
      let T : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) := fun j ↦ match j with
        | 0 => Metric.ball 0 (2 * ε)
        | 1 => Metric.ball 0 (3 * ε) \ Metric.closedBall 0 ε
        | 2 => Metric.ball 0 1 \ Metric.closedBall 0 (2 * ε)
      ∃ (hT : ∀ j, MeasurableSet (T j)) (hA : MeasurableSet A),
        (∀ j, IsOpen (T j) ∧ (T j).Nonempty) ∧ (⋃ j, T j) = SetLike.coe ΩC ∧
        A = (⋃ j ∈ ({0, 1} : Set (Fin 3)), T j) ∧ closure A ⊆ SetLike.coe ΩC ∧ A ⊂ SetLike.coe ΩC ∧
        upperRecon 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne zero_lt_one
          zero_lt_one zero_lt_two T hT A hA = A ∧
        ∀ hlamStar, upperReconSingle 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne
          zero_lt_one zero_lt_one zero_lt_two T hT A hA 1 hlamStar = A := by
  intro ΩC ΩS hΩC_ne
  obtain ⟨_, _, ⟨jS, hlt⟩, _⟩ := not_transferOp_monotone_coaxial_balls
  let v1 : ℝ := ⟪transferOp 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
    (fun _ ↦ 1) (isAdmissibleResistivity_const coaxΩC zero_lt_one) zero_lt_one 1
    ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS, jS⟫_ℝ
  let v2 : ℝ := ⟪transferOp 1 coaxΩC coaxΩS Metric.isBounded_ball Metric.isBounded_ball coaxΩC_ne
    (fun _ ↦ 2) (isAdmissibleResistivity_const coaxΩC zero_lt_two) zero_lt_one 1
    ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one) jS, jS⟫_ℝ
  have hv : v2 < v1 := hlt
  let mid : ℝ := (v1 + v2) / 2
  have htend_ext : Tendsto (fun n : ℕ ↦ ⟪coaxH
      (S := Metric.ball 0 1 \ Metric.closedBall 0 (2 * (1 / (3 * ((n : ℝ) + 2)))))
      (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet jS, jS⟫_ℝ)
      atTop (𝓝 v2) :=
    tendsto_inner_coaxH_const
      (S := fun n : ℕ ↦ Metric.ball 0 1 \ Metric.closedBall 0 (2 * (1 / (3 * ((n : ℝ) + 2)))))
      (fun _ ↦ (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet)
      (Or.inr rfl) zero_lt_two
      ((ae_restrict_iff' coaxΩC.isOpen.measurableSet).mpr <|
        ae_ne_zero.mono fun x hx_ne hx_ball ↦
          tendsto_nhds_of_eventually_eq <|
            (eventually_inv_nat_add_lt (norm_pos_iff.mpr hx_ne) 2 zero_le_two).mono fun n hn ↦ by
              have h2le : 2 * (1 / (3 * ((n : ℝ) + 2))) < 1 / ((n : ℝ) + 2) := by
                rw [show 2 * (1 / (3 * ((n : ℝ) + 2))) = 2 / (3 * ((n : ℝ) + 2)) by ring,
                  div_lt_div_iff₀ (by positivity) (by positivity)]
                linarith
              have hx_mem : x ∈ Metric.ball (0 : Vec3) 1 \
                  Metric.closedBall 0 (2 * (1 / (3 * ((n : ℝ) + 2)))) :=
                ⟨hx_ball, by rw [mem_closedBall_zero_iff, not_le]; exact h2le.trans hn⟩
              exact inclusionResistivity_of_mem 1 2 hx_mem)
      jS
  have htend_anom : Tendsto (fun n : ℕ ↦ ⟪coaxH
      (S := Metric.ball 0 (3 * (1 / (3 * ((n : ℝ) + 2)))))
      Metric.isOpen_ball.measurableSet jS, jS⟫_ℝ) atTop (𝓝 v1) :=
    (tendsto_coaxH_shrinking jS).congr fun n ↦ by
      have hrad : 1 / ((n : ℝ) + 2) = 3 * (1 / (3 * ((n : ℝ) + 2))) := by field_simp
      simp only [hrad]
  have hmid_gt : v2 < mid := by dsimp [mid]; linarith
  have hmid_lt : mid < v1 := by dsimp [mid]; linarith
  obtain ⟨n, hn_ext, hn_anom⟩ :=
    (((tendsto_order.mp htend_ext).2 mid hmid_gt).and
      ((tendsto_order.mp htend_anom).1 mid hmid_lt)).exists
  let ε : ℝ := 1 / (3 * ((n : ℝ) + 2))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt : ε < 1 / 3 := by
    dsimp [ε]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt₂ := hn_ext.trans hn_anom
  obtain ⟨hTo_ne, hcov, hAI⟩ := annularCover_props (a := ε) (b := 2 * ε) (c := 3 * ε) (d := 2 * ε)
    hε_pos (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨ε, hε_pos, hε_lt, ?_⟩
  let T := annularCover ε (2 * ε) (3 * ε) (2 * ε)
  have hTm : ∀ j, MeasurableSet (T j) := fun j ↦ (hTo_ne j).1.measurableSet
  have hAm : MeasurableSet (Metric.ball (0 : Vec3) (3 * ε)) := Metric.isOpen_ball.measurableSet
  have hssub : Metric.ball (0 : Vec3) (3 * ε) ⊂ SetLike.coe ΩC :=
    ⟨Metric.ball_subset_ball (by linarith), fun hsub ↦ by
      have hp_in : (WithLp.toLp 2 ![3 * ε, 0, 0] : Vec3) ∈ Metric.ball 0 1 := by
        rw [mem_ball_zero_iff, norm_axis0_vec, abs_of_pos (by linarith)]; linarith
      have hp_out := hsub hp_in
      rw [mem_ball_zero_iff, norm_axis0_vec, abs_of_pos (by linarith)] at hp_out
      exact lt_irrefl _ hp_out⟩
  have hsingle_eq : ∀ hlamStar, upperReconSingle 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball
      hΩC_ne zero_lt_one zero_lt_one zero_lt_two T hTm (Metric.ball 0 (3 * ε)) hAm 1 hlamStar =
      Metric.ball 0 (3 * ε) := fun hlamStar ↦ Subset.antisymm
    (fun x hx ↦ by
      obtain ⟨j, hj_le, hxj⟩ := (mem_upperReconSingle_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hx
      fin_cases j
      · exact Metric.ball_subset_ball (by linarith) hxj
      · exact hxj.1
      · have hlt₂' := hlt₂
        rw [coaxH_eq (S := Metric.ball 0 1 \ Metric.closedBall 0 (2 * ε))
            (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet
            (max_lt_iff.mp (hlamStar 2)).1,
          coaxH_eq (S := Metric.ball 0 (3 * ε)) Metric.isOpen_ball.measurableSet
            (max_lt_iff.mp (hlamStar 2)).2] at hlt₂'
        exact False.elim (not_le_of_inner_lt_clm hlt₂' hj_le))
    ((subset_upperRecon 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne zero_lt_one
      zero_lt_one zero_lt_two T hTm (Metric.ball 0 (3 * ε)) hAm one_le_two hAI).trans
      (upperRecon_subset_upperReconSingle 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball
        hΩC_ne zero_lt_one zero_lt_one zero_lt_two T hTm (Metric.ball 0 (3 * ε)) hAm 1 hlamStar))
  have hlamStar₀ : ∀ j : Fin 3, max (inclusionPoleThreshold 1 (ΩC := ΩC) Metric.isBounded_ball
      zero_lt_one zero_lt_two (hTm j)) (inclusionPoleThreshold 1 (ΩC := ΩC) Metric.isBounded_ball
      zero_lt_one zero_lt_two hAm) < 1 := fun _ ↦
    max_lt ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one)
      ((poleThreshold_nonpos _ _ _ _ _).trans_lt zero_lt_one)
  exact ⟨hTm, hAm, hTo_ne, hcov, hAI,
    closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith)), hssub,
    Subset.antisymm ((upperRecon_subset_upperReconSingle 1 ΩC ΩS Metric.isBounded_ball
      Metric.isBounded_ball hΩC_ne zero_lt_one zero_lt_one zero_lt_two T hTm (Metric.ball 0 (3 * ε))
      hAm 1 hlamStar₀).trans (hsingle_eq hlamStar₀).le)
      (subset_upperRecon 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne zero_lt_one
        zero_lt_one zero_lt_two T hTm (Metric.ball 0 (3 * ε)) hAm one_le_two hAI),
    hsingle_eq⟩

end CoaxialCounterexamplesAndRecovery

end Papers.arxiv_2505_08959

end
