module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Vater, Katherine Rossella Foglia,
   Vittorio Colao, Alfio Borzì, "A Low-Rank Symplectic Gradient Adjustment Method for Computing
   Nash Equilibria", arXiv:2510.25716 (v2), https://arxiv.org/abs/2510.25716v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Opial
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.EnlargementCalculus
public import PaperLib.Optimization.QuasiFejer.Averaged
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Metric Operator Framework and Skew-Corrected Fixed-Point Iteration in Hilbert Spaces

This module formalizes the Hilbert-space operator framework of Vater, Foglia, Colao, and Borzì,
*A Low-Rank Symplectic Gradient Adjustment Method for Computing Nash Equilibria*
(`arXiv:2510.25716v2`, Section 4.1):

* The variable skew-corrected operator `skewCorrectedOp`
  ($\Gamma_\tau(z) = (\mathrm{Id} - \tau \mathcal{A}(z))\mathcal{F}(z)$) and its zero-set
  invariance `zeroSetOn_skewCorrectedOp_eq` when $\mathcal{A}(z)^* = -\mathcal{A}(z)$.
* Monotonicity (`GameTheory.IsMonotoneOperatorOn`), strong monotonicity, Lipschitz continuity,
  $\alpha$-averaged nonexpansiveness, and $\beta$-cocoercivity on subsets of a real Hilbert space
  (`def:metric-operators-hilbert`), bridged to `GameTheory.IsStronglyMonotoneOperatorOn`,
  `Optimization.IsAveragedOn`, and `MonotoneOperator.IsCocoerciveOn`.
* Fejér monotonicity and energy descent of $\alpha$-averaged iterations
  (`prop:averaged-basic-facts`).
* Forward-step averaging of $\beta$-cocoercive operators (`prop:cocoercive-averaged`) and an
  explicit counterexample showing why literal `R : C → C` in `def:metric-operators-hilbert`(iv)
  fails `prop:cocoercive-averaged`.
* Forward-step contractivity and linear convergence for Lipschitz strongly monotone operators
  (`prop:avnonexp`).
* Weak convergence (strong in finite dimensions) and the $O(1/\sqrt{N})$ pointwise residual
  estimate for $\alpha$-averaged iterations (`thm:averaged-convergence-rate`).

## Source correspondence

* Equation `(eq:ZerGammaF)` (`main.tex:1011-1021`): `norm_sub_smul_skew_sq`,
  `norm_le_norm_skewCorrectedOp`, `zeroSetOn_skewCorrectedOp_eq`.
* `def:metric-operators-hilbert` (`main.tex:1032-1070`): `GameTheory.IsMonotoneOperatorOn`,
  `IsStronglyMonotoneOnHilbert`, `IsLipschitzOnHilbert`, `IsAveragedNonexpansiveOnHilbert`,
  `IsCocoerciveOnHilbert`, `HoldsLocallyAt`.
* `prop:averaged-basic-facts` (`main.tex:1072-1086`): `averaged_norm_sub_fixedPt_sq_le`,
  `averaged_fejer_monotone`.
* `prop:cocoercive-averaged` (`main.tex:1091-1107`): `cocoercive_forwardStep_isAveraged`,
  `cocoercive_forwardStep_not_averaged_into_self`, `fixedPointsOn_forwardStep_eq_zeroSet`.
* `prop:avnonexp` (`main.tex:1113-1133`): `stronglyMonotone_forwardStep_contraction`,
  `stronglyMonotone_forwardStep_tendsto`.
* `thm:averaged-convergence-rate` (`main.tex:1139-1158`): `averaged_weak_convergence_and_rate`.

## Formalization notes

* `def:metric-operators-hilbert`(iv) (`main.tex:1058`) requires `R : C → C` (`Set.MapsTo R C C`)
  instead of `R : C → H`; under literal `R : C → C`, `prop:cocoercive-averaged` fails even on
  `C = [0, 1] ⊆ ℝ` with `B = id`, `β = 1`, `η = 1`
  (`cocoercive_forwardStep_not_averaged_into_self`). `IsAveragedNonexpansiveOnHilbert` follows
  `Optimization.IsAveragedOn` (`R : H → H` nonexpansive on `C`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_25716

open Filter Topology
open scoped InnerProductSpace

section SkewCorrectedBasics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The zero set `{z ∈ U | F z = 0}` of an operator `F : H → H` on a subset `U ⊆ H`. -/
@[nolint defsWithUnderscore, expose]
def zeroSetOn (U : Set H) (F : H → H) : Set H :=
  {z ∈ U | F z = 0}

omit [InnerProductSpace ℝ H] in
theorem zeroSetOn_def (U : Set H) (F : H → H) :
    zeroSetOn U F = {z ∈ U | F z = 0} :=
  rfl

omit [InnerProductSpace ℝ H] in
@[simp]
theorem mem_zeroSetOn_iff {U : Set H} {F : H → H} {z : H} :
    z ∈ zeroSetOn U F ↔ z ∈ U ∧ F z = 0 :=
  Iff.rfl

/-- The variable skew-corrected operator `Γ_τ(z) = (Id - τ A(z)) F(z)`. -/
@[nolint defsWithUnderscore, expose]
def skewCorrectedOp (F : H → H) (A : H → H →L[ℝ] H) (τ : ℝ) (z : H) : H :=
  F z - τ • A z (F z)

theorem skewCorrectedOp_def (F : H → H) (A : H → H →L[ℝ] H) (τ : ℝ) :
    skewCorrectedOp F A τ = fun z ↦ F z - τ • A z (F z) :=
  rfl

@[simp]
theorem skewCorrectedOp_apply (F : H → H) (A : H → H →L[ℝ] H) (τ : ℝ) (z : H) :
    skewCorrectedOp F A τ z = F z - τ • A z (F z) :=
  rfl

/-- The SGA fixed-point iteration map `T_{η, τ}(z) = z - η Γ_τ(z)`. -/
@[nolint defsWithUnderscore, expose]
def sgaStepOp (F : H → H) (A : H → H →L[ℝ] H) (η τ : ℝ) (z : H) : H :=
  z - η • skewCorrectedOp F A τ z

theorem sgaStepOp_def (F : H → H) (A : H → H →L[ℝ] H) (η τ : ℝ) :
    sgaStepOp F A η τ = fun z ↦ z - η • skewCorrectedOp F A τ z :=
  rfl

@[simp]
theorem sgaStepOp_apply (F : H → H) (A : H → H →L[ℝ] H) (η τ : ℝ) (z : H) :
    sgaStepOp F A η τ z = z - η • skewCorrectedOp F A τ z :=
  rfl

/-- Forward-step operator `T_η(z) = z - η B(z)`. -/
@[nolint defsWithUnderscore, expose]
def forwardStepOp (B : H → H) (η : ℝ) (z : H) : H :=
  z - η • B z

theorem forwardStepOp_def (B : H → H) (η : ℝ) :
    forwardStepOp B η = fun z ↦ z - η • B z :=
  rfl

@[simp]
theorem forwardStepOp_apply (B : H → H) (η : ℝ) (z : H) :
    forwardStepOp B η z = z - η • B z :=
  rfl

/-- `sgaStepOp F A η τ` is the forward-step operator of `skewCorrectedOp F A τ`. -/
theorem sgaStepOp_eq_forwardStepOp (F : H → H) (A : H → H →L[ℝ] H) (η τ : ℝ) :
    sgaStepOp F A η τ = forwardStepOp (skewCorrectedOp F A τ) η :=
  rfl

/-- For a skew-adjoint continuous linear operator `A† = -A`, `⟪A h, h⟫_ℝ = 0`. -/
theorem skewAdjoint_inner_self_eq_zero [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : ContinuousLinearMap.adjoint A = -A) (h : H) : ⟪A h, h⟫_ℝ = 0 := by
  have h1 : ⟪A h, h⟫_ℝ = ⟪h, ContinuousLinearMap.adjoint A h⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right A h h).symm
  rw [hA, neg_apply, inner_neg_right, real_inner_comm] at h1
  have h2 : ⟪A h, h⟫_ℝ = -⟪A h, h⟫_ℝ := by
    simpa [real_inner_comm] using h1
  linarith

/-- Pythagorean identity for `Id - τ A` when `A† = -A`:
`‖h - τ • A h‖² = ‖h‖² + τ² * ‖A h‖²`. -/
theorem norm_sub_smul_skew_sq [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : ContinuousLinearMap.adjoint A = -A) (τ : ℝ) (h : H) :
    ‖h - τ • A h‖ ^ 2 = ‖h‖ ^ 2 + τ ^ 2 * ‖A h‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_right, real_inner_comm, skewAdjoint_inner_self_eq_zero hA h]
  ring

/-- The skew correction never decreases the norm: `‖F z‖ ≤ ‖Γ_τ(z)‖`. -/
theorem norm_le_norm_skewCorrectedOp [CompleteSpace H] {F : H → H} {A : H → H →L[ℝ] H}
    (hA : ∀ z, ContinuousLinearMap.adjoint (A z) = -A z) (τ : ℝ) (z : H) :
    ‖F z‖ ≤ ‖skewCorrectedOp F A τ z‖ := by
  have hsq : ‖F z‖ ^ 2 ≤ ‖skewCorrectedOp F A τ z‖ ^ 2 := by
    rw [skewCorrectedOp_apply, norm_sub_smul_skew_sq (hA z)]
    have hnonneg : 0 ≤ τ ^ 2 * ‖A z (F z)‖ ^ 2 := by positivity
    linarith
  nlinarith [norm_nonneg (F z), norm_nonneg (skewCorrectedOp F A τ z)]

/-- Zero-set invariance `(eq:ZerGammaF)`: `zeroSetOn U Γ_τ = zeroSetOn U F` when `A(z)† = -A(z)`. -/
theorem zeroSetOn_skewCorrectedOp_eq [CompleteSpace H] {U : Set H} {F : H → H}
    {A : H → H →L[ℝ] H} (hA : ∀ z ∈ U, ContinuousLinearMap.adjoint (A z) = -A z) (τ : ℝ) :
    zeroSetOn U (skewCorrectedOp F A τ) = zeroSetOn U F := by
  ext z
  simp only [mem_zeroSetOn_iff]
  refine and_congr_right fun hzU ↦ ?_
  constructor
  · intro hΓ
    have hsq : ‖F z‖ ^ 2 + τ ^ 2 * ‖A z (F z)‖ ^ 2 = 0 := by
      rw [← norm_sub_smul_skew_sq (hA z hzU), ← skewCorrectedOp_apply, hΓ, norm_zero, sq, mul_zero]
    have hFz : ‖F z‖ = 0 := by
      have : 0 ≤ τ ^ 2 * ‖A z (F z)‖ ^ 2 := by positivity
      nlinarith [norm_nonneg (F z)]
    exact norm_eq_zero.mp hFz
  · intro hF
    simp [skewCorrectedOp_apply, hF]

end SkewCorrectedBasics

section MetricOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `h`-strong monotonicity (`h`-coercivity, `h > 0`) of `T : H → H` on `C ⊆ H`, equivalent to
`0 < h ∧ GameTheory.IsStronglyMonotoneOperatorOn C h T`. -/
@[nolint defsWithUnderscore, expose]
def IsStronglyMonotoneOnHilbert (C : Set H) (h : ℝ) (T : H → H) : Prop :=
  0 < h ∧ GameTheory.IsStronglyMonotoneOperatorOn C h T

theorem isStronglyMonotoneOnHilbert_def (C : Set H) (h : ℝ) (T : H → H) :
    IsStronglyMonotoneOnHilbert C h T = (0 < h ∧ GameTheory.IsStronglyMonotoneOperatorOn C h T) :=
  rfl

@[simp]
theorem isStronglyMonotoneOnHilbert_iff {C : Set H} {h : ℝ} {T : H → H} :
    IsStronglyMonotoneOnHilbert C h T ↔
      0 < h ∧ ∀ ⦃z⦄, z ∈ C → ∀ ⦃v⦄, v ∈ C → h * ‖z - v‖ ^ 2 ≤ ⟪T z - T v, z - v⟫_ℝ := by
  rw [IsStronglyMonotoneOnHilbert, GameTheory.isStronglyMonotoneOperatorOn_iff]

/-- `L`-Lipschitz continuity (`L ≥ 0`) of `T : E → F` on `C ⊆ E`. -/
@[nolint defsWithUnderscore, expose]
def IsLipschitzOnHilbert {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (C : Set E) (L : ℝ) (T : E → F) : Prop :=
  0 ≤ L ∧ ∀ ⦃z⦄, z ∈ C → ∀ ⦃v⦄, v ∈ C → ‖T z - T v‖ ≤ L * ‖z - v‖

theorem isLipschitzOnHilbert_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (C : Set E) (L : ℝ) (T : E → F) :
    IsLipschitzOnHilbert C L T =
      (0 ≤ L ∧ ∀ ⦃z⦄, z ∈ C → ∀ ⦃v⦄, v ∈ C → ‖T z - T v‖ ≤ L * ‖z - v‖) :=
  rfl

@[simp]
theorem isLipschitzOnHilbert_iff {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {C : Set E} {L : ℝ} {T : E → F} :
    IsLipschitzOnHilbert C L T ↔
      0 ≤ L ∧ ∀ ⦃z⦄, z ∈ C → ∀ ⦃v⦄, v ∈ C → ‖T z - T v‖ ≤ L * ‖z - v‖ :=
  Iff.rfl

/-- Bridge from `IsLipschitzOnHilbert` to Mathlib `LipschitzOnWith`. -/
theorem isLipschitzOnHilbert_iff_lipschitzOnWith {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {C : Set E} {L : ℝ} {T : E → F} (hL : 0 ≤ L) :
    IsLipschitzOnHilbert C L T ↔ LipschitzOnWith (Real.toNNReal L) T C := by
  rw [isLipschitzOnHilbert_iff, lipschitzOnWith_iff_dist_le_mul]
  refine ⟨fun h x hx y hy ↦ ?_, fun h ↦ ⟨hL, fun z hz v hv ↦ ?_⟩⟩
  · simpa [dist_eq_norm, Real.coe_toNNReal L hL] using h.2 hx hy
  · simpa [dist_eq_norm, Real.coe_toNNReal L hL] using h z hz v hv

/-- `α`-averaged nonexpansiveness (`α ∈ (0, 1)`) of `T : H → H` on `C ⊆ H`. -/
@[nolint defsWithUnderscore, expose]
def IsAveragedNonexpansiveOnHilbert (C : Set H) (α : ℝ) (T : H → H) : Prop :=
  α ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ R : H → H, IsNonexpansiveOn C R ∧ ∀ ⦃z⦄, z ∈ C → T z = (1 - α) • z + α • R z

theorem isAveragedNonexpansiveOnHilbert_def (C : Set H) (α : ℝ) (T : H → H) :
    IsAveragedNonexpansiveOnHilbert C α T = (α ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ R : H → H, IsNonexpansiveOn C R ∧ ∀ ⦃z⦄, z ∈ C → T z = (1 - α) • z + α • R z) :=
  rfl

@[simp]
theorem isAveragedNonexpansiveOnHilbert_iff {C : Set H} {α : ℝ} {T : H → H} :
    IsAveragedNonexpansiveOnHilbert C α T ↔ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ R : H → H, IsNonexpansiveOn C R ∧ ∀ ⦃z⦄, z ∈ C → T z = (1 - α) • z + α • R z :=
  Iff.rfl

/-- `β`-cocoercivity (`β > 0`) of `T : H → H` on `C ⊆ H`. -/
@[nolint defsWithUnderscore, expose]
def IsCocoerciveOnHilbert (C : Set H) (β : ℝ) (T : H → H) : Prop :=
  0 < β ∧ MonotoneOperator.IsCocoerciveOn C β T

theorem isCocoerciveOnHilbert_def (C : Set H) (β : ℝ) (T : H → H) :
    IsCocoerciveOnHilbert C β T = (0 < β ∧ MonotoneOperator.IsCocoerciveOn C β T) :=
  rfl

@[simp]
theorem isCocoerciveOnHilbert_iff {C : Set H} {β : ℝ} {T : H → H} :
    IsCocoerciveOnHilbert C β T ↔ 0 < β ∧ MonotoneOperator.IsCocoerciveOn C β T :=
  Iff.rfl

/-- A property `P : Set H → Prop` holds locally at `zBar ∈ C` on `C` if it holds on `C ∩ U`
for some neighbourhood `U ∈ 𝓝 zBar`. -/
@[nolint defsWithUnderscore, expose]
def HoldsLocallyAt (C : Set H) (zBar : H) (P : Set H → Prop) : Prop :=
  ∃ U ∈ nhds zBar, P (C ∩ U)

omit [InnerProductSpace ℝ H] in
theorem HoldsLocallyAt.mono {C : Set H} {zBar : H} {P Q : Set H → Prop}
    (hP : HoldsLocallyAt C zBar P) (hPQ : ∀ S, P S → Q S) : HoldsLocallyAt C zBar Q :=
  let ⟨U, hU, hPU⟩ := hP; ⟨U, hU, hPQ _ hPU⟩

theorem IsAveragedNonexpansiveOnHilbert.toIsAveragedOn {C : Set H} {α : ℝ} {T : H → H}
    (hT : IsAveragedNonexpansiveOnHilbert C α T) :
    Optimization.IsAveragedOn α C T :=
  ⟨⟨hT.1.1, hT.1.2.le⟩, hT.2⟩

theorem isAveragedNonexpansiveOnHilbert_iff_isAveragedOn {C : Set H} {α : ℝ} {T : H → H} :
    IsAveragedNonexpansiveOnHilbert C α T ↔ α < 1 ∧ Optimization.IsAveragedOn α C T :=
  ⟨fun h ↦ ⟨h.1.2, h.toIsAveragedOn⟩, fun ⟨h1, h⟩ ↦ ⟨⟨h.1.1, h1⟩, h.2⟩⟩

theorem IsAveragedNonexpansiveOnHilbert.isNonexpansiveOn {C : Set H} {α : ℝ} {T : H → H}
    (hT : IsAveragedNonexpansiveOnHilbert C α T) :
    IsNonexpansiveOn C T :=
  hT.toIsAveragedOn.isNonexpansiveOn

/-- **Proposition (`prop:averaged-basic-facts`)**: if `T : H → H` maps `C` into `C` and is
`α`-averaged (`α ∈ (0, 1)`), then `T` is nonexpansive and for every `p ∈ fixedPointsOn C T`
and `x ∈ C`, `‖T x - p‖² ≤ ‖x - p‖² - ((1 - α) / α) * ‖x - T x‖²`. -/
theorem averaged_norm_sub_fixedPt_sq_le {C : Set H} {α : ℝ} {T : H → H}
    (hT : IsAveragedNonexpansiveOnHilbert C α T) {x p : H} (hx : x ∈ C)
    (hp : p ∈ fixedPointsOn C T) :
    ‖T x - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 - ((1 - α) / α) * ‖x - T x‖ ^ 2 := by
  obtain ⟨⟨hα0, hα1⟩, R, hR, hTR⟩ := hT
  have hRp : Function.IsFixedPt R p := by
    have hTp : T p = p := hp.2.eq
    rw [hTR hp.1] at hTp
    have h1 : α • (R p - p) = 0 := by
      have : (1 - α) • p + α • R p - p = 0 := sub_eq_zero.mpr hTp
      convert this using 1
      module
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hα0.ne')
  have hRx : ‖R x - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
    have hd := hR hx hp.1
    rw [hRp.eq] at hd
    nlinarith [norm_nonneg (R x - p), norm_nonneg (x - p)]
  have hstep : x - T x = α • (x - R x) := by
    rw [hTR hx]
    module
  have hnorm_step : ‖x - T x‖ ^ 2 = α ^ 2 * ‖x - R x‖ ^ 2 := by
    rw [hstep, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have havg_eq : (1 - α) • x + α • R x = krasnoselskiiAvg α R x := rfl
  have hnorm_step' : ‖x - krasnoselskiiAvg α R x‖ ^ 2 = α ^ 2 * ‖x - R x‖ ^ 2 := by
    rw [← havg_eq, ← hTR hx]
    exact hnorm_step
  rw [hTR hx, havg_eq, norm_krasnoselskiiAvg_sub_fixedPt_sq α x hRp, hnorm_step']
  have hpos : 0 ≤ α * (‖x - p‖ ^ 2 - ‖R x - p‖ ^ 2) := by
    have := sub_nonneg.mpr hRx
    positivity
  have hid : (1 - α) * ‖x - p‖ ^ 2 + α * ‖R x - p‖ ^ 2 - α * (1 - α) * ‖x - R x‖ ^ 2 =
      ‖x - p‖ ^ 2 - α * (‖x - p‖ ^ 2 - ‖R x - p‖ ^ 2) -
        ((1 - α) / α) * (α ^ 2 * ‖x - R x‖ ^ 2) := by
    field_simp [hα0.ne']
    ring
  linarith

/-- Fejér monotonicity of Picard iterates `T^[k] x₀` for an `α`-averaged map `T : C → C`
(`prop:averaged-basic-facts`): `‖T^[k + 1] x₀ - p‖ ≤ ‖T^[k] x₀ - p‖` for every `p ∈ Fix(T)`. -/
theorem averaged_fejer_monotone {C : Set H} {α : ℝ} {T : H → H}
    (hT : IsAveragedNonexpansiveOnHilbert C α T) (hMaps : Set.MapsTo T C C)
    {x₀ p : H} (hx₀ : x₀ ∈ C) (hp : p ∈ fixedPointsOn C T) (k : ℕ) :
    ‖T^[k + 1] x₀ - p‖ ≤ ‖T^[k] x₀ - p‖ := by
  have hkC : T^[k] x₀ ∈ C := hMaps.iterate k hx₀
  have h1 := averaged_norm_sub_fixedPt_sq_le hT hkC hp
  have hcoeff : 0 ≤ ((1 - α) / α) * ‖T^[k] x₀ - T (T^[k] x₀)‖ ^ 2 := by
    have hα0 : 0 < α := hT.1.1
    have hα1 : α < 1 := hT.1.2
    have := sub_pos.mpr hα1
    positivity
  rw [Function.iterate_succ_apply']
  have hsq : ‖T (T^[k] x₀) - p‖ ^ 2 ≤ ‖T^[k] x₀ - p‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (T (T^[k] x₀) - p), norm_nonneg (T^[k] x₀ - p)]

/-- **Proposition (`prop:cocoercive-averaged`)**: if `B` is `β`-cocoercive on `C`, then for every
`η ∈ (0, 2β)` such that `T_η = Id - η B` maps `C` into `C`, `T_η` is `(η / (2β))`-averaged on
`C` (hence nonexpansive) and `fixedPointsOn C T_η = zeroSetOn C B`. -/
theorem cocoercive_forwardStep_isAveraged {C : Set H} {β η : ℝ} {B : H → H}
    (hB : IsCocoerciveOnHilbert C β B) (hη0 : 0 < η) (hη2 : η < 2 * β) :
    IsAveragedNonexpansiveOnHilbert C (η / (2 * β)) (forwardStepOp B η) := by
  obtain ⟨hβ0, hBcoco⟩ := hB
  let α := η / (2 * β)
  have hα0 : 0 < α := div_pos hη0 (by linarith)
  have hα1 : α < 1 := (div_lt_one (by linarith)).mpr hη2
  refine ⟨⟨hα0, hα1⟩, fun z ↦ z - (2 * β) • B z, ?_, fun z _ ↦ ?_⟩
  · intro x hx y hy
    have h1 : (x - (2 * β) • B x) - (y - (2 * β) • B y) = (x - y) - (2 * β) • (B x - B y) := by
      module
    rw [h1]
    have hsq : ‖(x - y) - (2 * β) • (B x - B y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        inner_smul_right, real_inner_comm]
      have hc := hBcoco hx hy
      nlinarith
    nlinarith [norm_nonneg ((x - y) - (2 * β) • (B x - B y)), norm_nonneg (x - y)]
  · simp only [forwardStepOp]
    have hη_eq : η = (η / (2 * β)) * (2 * β) := by field_simp [hβ0.ne']
    conv_lhs => rw [hη_eq]
    module

theorem fixedPointsOn_forwardStep_eq_zeroSet {C : Set H} {η : ℝ} (hη : η ≠ 0) (B : H → H) :
    fixedPointsOn C (forwardStepOp B η) = zeroSetOn C B := by
  ext z
  simp only [mem_fixedPointsOn_iff, Function.IsFixedPt, forwardStepOp, mem_zeroSetOn_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [sub_eq_self, smul_eq_zero]
  simp [hη]

/-- **Counterexample for literal `Def 4.1(iv)` (`R : C → C`) in `Prop 4.3`**:
for `C = [0, 1] ⊆ ℝ`, `B = id`, `β = 1`, and `η = 1 ∈ (0, 2β)`, `C` is nonempty, closed, and
convex, `B` is `1`-cocoercive on `C`, and `T_η = Id - η B` maps `C` into `C`, yet for every
`α ∈ (0, 1)` (in particular `α = η / (2β) = 1 / 2`), no nonexpansive operator `R : ℝ → ℝ`
satisfying `T_η z = (1 - α) • z + α • R z` on `C` maps `C` into `C` (since
`R 1 = -(1 - α) / α < 0`). -/
theorem cocoercive_forwardStep_not_averaged_into_self :
    let C : Set ℝ := Set.Icc 0 1
    let B : ℝ → ℝ := id
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      IsCocoerciveOnHilbert C 1 B ∧ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 * 1) ∧
      Set.MapsTo (forwardStepOp B 1) C C ∧
      ¬ ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ R : ℝ → ℝ,
        Set.MapsTo R C C ∧ IsNonexpansiveOn C R ∧
          ∀ ⦃z⦄, z ∈ C → forwardStepOp B 1 z = (1 - α) • z + α • R z := by
  intro C B
  refine ⟨⟨0, by simp [C]⟩, isClosed_Icc, convex_Icc 0 1,
    ⟨zero_lt_one, fun {x y} _ _ ↦ ?_⟩, ⟨zero_lt_one, by norm_num⟩, fun x _ ↦ ?_, ?_⟩
  · simp only [B, id_eq, one_mul, real_inner_self_eq_norm_sq, le_rfl]
  · simp only [forwardStepOp_apply, B, id_eq, one_smul, sub_self, C, Set.mem_Icc]
    norm_num
  · rintro ⟨α, ⟨hα0, hα1⟩, R, hRmaps, -, hTR⟩
    have h1C : (1 : ℝ) ∈ C := by simp [C]
    have hR1_mem : R 1 ∈ C := hRmaps h1C
    have hEq := hTR h1C
    simp only [forwardStepOp_apply, B, id_eq, sub_self, smul_eq_mul, mul_one] at hEq
    have hneg : 0 < 1 - α := sub_pos.mpr hα1
    have hR1_nonneg : 0 ≤ R 1 := hR1_mem.1
    nlinarith

/-- **Proposition (`prop:avnonexp`)**: if `B` is `L`-Lipschitz and `h`-strongly monotone
on `C`, then for every `η ∈ (0, 2h / L²)`, `forwardStepOp B η` is a contraction on `C` with
Lipschitz constant `√(1 - η (2h - η L²)) < 1`. -/
theorem stronglyMonotone_forwardStep_contraction {C : Set H} {L h η : ℝ} {B : H → H}
    (hL : IsLipschitzOnHilbert C L B)
    (hh : IsStronglyMonotoneOnHilbert C h B)
    (hη0 : 0 < η) (hη : η < 2 * h / L ^ 2) :
    ∃ q : NNReal, (q : ℝ) = Real.sqrt (1 - η * (2 * h - η * L ^ 2)) ∧ q < 1 ∧
      ∀ ⦃z⦄, z ∈ C → ∀ ⦃v⦄, v ∈ C →
        ‖forwardStepOp B η z - forwardStepOp B η v‖ ≤ (q : ℝ) * ‖z - v‖ := by
  have hLpos : 0 < L := by
    refine lt_of_le_of_ne hL.1 fun h0 ↦ ?_
    rw [← h0] at hη
    norm_num at hη
    linarith
  have hηL : η * L ^ 2 < 2 * h := (lt_div_iff₀ (sq_pos_of_pos hLpos)).mp hη
  have hrad_lt : 1 - η * (2 * h - η * L ^ 2) < 1 := by nlinarith
  let q : NNReal := ⟨Real.sqrt (1 - η * (2 * h - η * L ^ 2)), Real.sqrt_nonneg _⟩
  refine ⟨q, rfl, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hrad_lt)
  · intro z hz v hv
    by_cases hzv : z = v
    · simp [hzv]
    · have hsq : ‖forwardStepOp B η z - forwardStepOp B η v‖ ^ 2 ≤
          (1 - η * (2 * h - η * L ^ 2)) * ‖z - v‖ ^ 2 := by
        have hdiff : forwardStepOp B η z - forwardStepOp B η v =
            (z - v) - η • (B z - B v) := by
          simp only [forwardStepOp]
          module
        rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hη0,
          inner_smul_right, real_inner_comm]
        have hm := (isStronglyMonotoneOnHilbert_iff.mp hh).2 hz hv
        have hl := hL.2 hz hv
        have hl_sq : ‖B z - B v‖ ^ 2 ≤ L ^ 2 * ‖z - v‖ ^ 2 := by
          nlinarith [norm_nonneg (B z - B v), norm_nonneg (z - v)]
        nlinarith [sq_nonneg η]
      have hnonneg_prod : 0 ≤ (1 - η * (2 * h - η * L ^ 2)) * ‖z - v‖ ^ 2 :=
        le_trans (sq_nonneg _) hsq
      have hrad_nonneg : 0 ≤ 1 - η * (2 * h - η * L ^ 2) := by
        have hzv_pos : 0 < ‖z - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzv))
        nlinarith
      have hq_val : (q : ℝ) = Real.sqrt (1 - η * (2 * h - η * L ^ 2)) := rfl
      have hsq' : ‖forwardStepOp B η z - forwardStepOp B η v‖ ^ 2 ≤
          ((q : ℝ) * ‖z - v‖) ^ 2 := by
        rw [mul_pow, hq_val, Real.sq_sqrt hrad_nonneg]
        exact hsq
      nlinarith [norm_nonneg (forwardStepOp B η z - forwardStepOp B η v),
        mul_nonneg (NNReal.coe_nonneg q) (norm_nonneg (z - v))]

/-- Linear convergence of the forward-step Picard iteration `x_{k+1} = x_k - η B(x_k)` to the
unique zero of `B` in `C` when `C` is nonempty, closed, and invariant under `T_η`. -/
theorem stronglyMonotone_forwardStep_tendsto [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hcl : IsClosed C) {L h η : ℝ} {B : H → H}
    (hL : IsLipschitzOnHilbert C L B)
    (hh : IsStronglyMonotoneOnHilbert C h B)
    (hη0 : 0 < η) (hη : η < 2 * h / L ^ 2)
    (hMaps : Set.MapsTo (forwardStepOp B η) C C) :
    ∃ p ∈ zeroSetOn C B,
      (∀ z ∈ zeroSetOn C B, z = p) ∧
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ x₀ ∈ C, (∀ k : ℕ, ‖(forwardStepOp B η)^[k] x₀ - p‖ ≤ q ^ k * ‖x₀ - p‖) ∧
          Tendsto (fun k ↦ (forwardStepOp B η)^[k] x₀) atTop (𝓝 p) := by
  obtain ⟨q, -, hq1, hcontr⟩ :=
    stronglyMonotone_forwardStep_contraction hL hh hη0 hη
  have : CompleteSpace ↥C := hcl.completeSpace_coe
  have hcw : ContractingWith q (hMaps.restrict (forwardStepOp B η) C C) := by
    refine ⟨hq1, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hcontr x.2 y.2
  obtain ⟨x₀, hx₀⟩ := hne
  let x₀Sub : ↥C := ⟨x₀, hx₀⟩
  let fSub := hMaps.restrict (forwardStepOp B η) C C
  let pSub : ↥C := ContractingWith.efixedPoint fSub hcw x₀Sub (edist_ne_top _ _)
  let p : H := pSub.1
  have hpC : p ∈ C := pSub.2
  have hpFix : Function.IsFixedPt (forwardStepOp B η) p :=
    congrArg Subtype.val (hcw.efixedPoint_isFixedPt (edist_ne_top x₀Sub (fSub x₀Sub)))
  have hpZero : p ∈ zeroSetOn C B := by
    rw [← fixedPointsOn_forwardStep_eq_zeroSet hη0.ne' B]
    exact ⟨hpC, hpFix⟩
  refine ⟨p, hpZero, ?_, (q : ℝ), NNReal.coe_nonneg q, hq1, ?_⟩
  · intro z hz
    rw [← fixedPointsOn_forwardStep_eq_zeroSet hη0.ne' B] at hz
    have hle : ‖z - p‖ ≤ (q : ℝ) * ‖z - p‖ := by
      simpa only [hz.2.eq, hpFix.eq] using hcontr hz.1 hpC
    have hq_real : (q : ℝ) < 1 := hq1
    have hnorm0 : ‖z - p‖ = 0 := by nlinarith [norm_nonneg (z - p)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · intro y₀ hy₀
    have hrate : ∀ k : ℕ, ‖(forwardStepOp B η)^[k] y₀ - p‖ ≤ (q : ℝ) ^ k * ‖y₀ - p‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hkC : (forwardStepOp B η)^[k] y₀ ∈ C := hMaps.iterate k hy₀
        rw [Function.iterate_succ_apply']
        calc ‖forwardStepOp B η ((forwardStepOp B η)^[k] y₀) - p‖
            = ‖forwardStepOp B η ((forwardStepOp B η)^[k] y₀) - forwardStepOp B η p‖ := by
                rw [hpFix.eq]
          _ ≤ (q : ℝ) * ‖(forwardStepOp B η)^[k] y₀ - p‖ := hcontr hkC hpC
          _ ≤ (q : ℝ) * ((q : ℝ) ^ k * ‖y₀ - p‖) := by gcongr
          _ = (q : ℝ) ^ (k + 1) * ‖y₀ - p‖ := by ring
    refine ⟨hrate, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hrate ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg q) hq1).mul_const ‖y₀ - p‖

/-- Telescoping sum of squared step sizes for an `α`-averaged iteration (`α ∈ (0, 1)`). -/
private lemma sum_norm_iterate_sub_sq_le {C : Set H} {α : ℝ} {T : H → H}
    (hT : IsAveragedNonexpansiveOnHilbert C α T) (hMaps : Set.MapsTo T C C)
    {x₀ p : H} (hx₀ : x₀ ∈ C) (hp : p ∈ fixedPointsOn C T) (N : ℕ) :
    ((1 - α) / α) * ∑ k ∈ Finset.range (N + 1), ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ 2 ≤
      ‖x₀ - p‖ ^ 2 := by
  have hα0 : 0 < α := hT.1.1
  have hα1 : α < 1 := hT.1.2
  have hcoeff : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα1) hα0
  have hstep : ∀ k : ℕ,
      ((1 - α) / α) * ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ 2 ≤
        ‖T^[k] x₀ - p‖ ^ 2 - ‖T^[k + 1] x₀ - p‖ ^ 2 := by
    intro k
    have hkC : T^[k] x₀ ∈ C := hMaps.iterate k hx₀
    have h1 := averaged_norm_sub_fixedPt_sq_le hT hkC hp
    rw [Function.iterate_succ_apply']
    rw [norm_sub_rev (T^[k] x₀) (T (T^[k] x₀))] at h1
    linarith
  calc ((1 - α) / α) * ∑ k ∈ Finset.range (N + 1), ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ 2
      = ∑ k ∈ Finset.range (N + 1), ((1 - α) / α) * ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ 2 := by
          rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (N + 1), (‖T^[k] x₀ - p‖ ^ 2 - ‖T^[k + 1] x₀ - p‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ‖T^[0] x₀ - p‖ ^ 2 - ‖T^[N + 1] x₀ - p‖ ^ 2 :=
          Finset.sum_range_sub' (fun k ↦ ‖T^[k] x₀ - p‖ ^ 2) (N + 1)
    _ ≤ ‖x₀ - p‖ ^ 2 := by
          simp only [Function.iterate_zero, id_eq]
          nlinarith [norm_nonneg (T^[N + 1] x₀ - p)]

/-- **Theorem (`thm:averaged-convergence-rate`)**: let `C` be a nonempty closed convex subset of a
real Hilbert space `H`, let `T : H → H` map `C` into `C` and be `α`-averaged (`α ∈ (0, 1)`),
and assume `fixedPointsOn C T` is nonempty. Then for every `x₀ ∈ C`:
1. `T^[k] x₀` converges weakly to a point `p ∈ fixedPointsOn C T` (and strongly if `H` is
   finite-dimensional);
2. For every `N ≥ 1`,
   `‖T^[N] x₀ - T (T^[N] x₀)‖ ≤`
   `(2 / √π) * (α * Metric.infDist x₀ (fixedPointsOn C T)) / √(N * α * (1 - α))`. -/
theorem averaged_weak_convergence_and_rate [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    {α : ℝ} {T : H → H} (hT : IsAveragedNonexpansiveOnHilbert C α T)
    (hMaps : Set.MapsTo T C C) (hfix : (fixedPointsOn C T).Nonempty)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    (∃ p ∈ fixedPointsOn C T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (T^[k] x₀)) atTop (𝓝 (toWeakSpace ℝ H p)) ∧
      (FiniteDimensional ℝ H → Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 p))) ∧
    (∀ N : ℕ, 1 ≤ N →
      ‖T^[N] x₀ - T (T^[N] x₀)‖ ≤
        (2 / Real.sqrt Real.pi) *
          (α * Metric.infDist x₀ (fixedPointsOn C T)) /
          Real.sqrt ((N : ℝ) * α * (1 - α))) := by
  have hα0 : 0 < α := hT.1.1
  have hα1 : α < 1 := hT.1.2
  have hne_op : IsNonexpansiveOn C T := hT.isNonexpansiveOn
  have hantitone : Antitone (fun k ↦ ‖T^[k + 1] x₀ - T^[k] x₀‖) :=
    hne_op.antitone_norm_iterate_succ_sub hMaps hx₀
  have hpoint_rate : ∀ p ∈ fixedPointsOn C T, ∀ N : ℕ, 1 ≤ N →
      ‖T^[N] x₀ - T (T^[N] x₀)‖ ≤
        (2 / Real.sqrt Real.pi) * (α * ‖x₀ - p‖) / Real.sqrt ((N : ℝ) * α * (1 - α)) := by
    intro p hp N hN
    have hsum := sum_norm_iterate_sub_sq_le hT hMaps hx₀ hp N
    have hmono_sum : ((N + 1 : ℕ) : ℝ) * ‖T^[N + 1] x₀ - T^[N] x₀‖ ^ 2 ≤
        ∑ k ∈ Finset.range (N + 1), ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ 2 := by
      have hterm : ∀ k ∈ Finset.range (N + 1),
          ‖T^[N + 1] x₀ - T^[N] x₀‖ ^ 2 ≤ ‖T^[k + 1] x₀ - T^[k] x₀‖ ^ 2 := by
        intro k hk
        have hle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 := hantitone hle
        nlinarith [norm_nonneg (T^[N + 1] x₀ - T^[N] x₀), norm_nonneg (T^[k + 1] x₀ - T^[k] x₀)]
      simpa using Finset.sum_le_sum hterm
    have hcoeff_pos : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα1) hα0
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    have hstep_sq : ‖T^[N] x₀ - T (T^[N] x₀)‖ ^ 2 ≤
        (α / ((1 - α) * ((N : ℝ) + 1))) * ‖x₀ - p‖ ^ 2 := by
      have hsucc : T (T^[N] x₀) = T^[N + 1] x₀ := (Function.iterate_succ_apply' T N x₀).symm
      rw [hsucc, norm_sub_rev]
      have h1 : ((1 - α) / α) * (((N : ℝ) + 1) * ‖T^[N + 1] x₀ - T^[N] x₀‖ ^ 2) ≤ ‖x₀ - p‖ ^ 2 := by
        have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
        rw [← hcast]
        exact le_trans (mul_le_mul_of_nonneg_left hmono_sum hcoeff_pos.le) hsum
      have hden_pos : 0 < (1 - α) * ((N : ℝ) + 1) := mul_pos (sub_pos.mpr hα1) hN1_pos
      have h2 : ‖T^[N + 1] x₀ - T^[N] x₀‖ ^ 2 * ((1 - α) * ((N : ℝ) + 1)) ≤ α * ‖x₀ - p‖ ^ 2 := by
        calc ‖T^[N + 1] x₀ - T^[N] x₀‖ ^ 2 * ((1 - α) * ((N : ℝ) + 1))
            = α * (((1 - α) / α) * (((N : ℝ) + 1) * ‖T^[N + 1] x₀ - T^[N] x₀‖ ^ 2)) := by
                field_simp [hα0.ne']
          _ ≤ α * ‖x₀ - p‖ ^ 2 := mul_le_mul_of_nonneg_left h1 hα0.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      exact h2
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hdenom_pos : 0 < (N : ℝ) * α * (1 - α) := by
      have : 0 < 1 - α := sub_pos.mpr hα1
      positivity
    have hconst_le : α / ((1 - α) * ((N : ℝ) + 1)) ≤
        (4 / Real.pi) * (α ^ 2 / ((N : ℝ) * α * (1 - α))) := by
      have hsub_pos : 0 < 1 - α := sub_pos.mpr hα1
      have h1 : (4 / Real.pi) * (α ^ 2 / ((N : ℝ) * α * (1 - α))) =
          (4 * α ^ 2) / (Real.pi * ((N : ℝ) * α * (1 - α))) := by
        rw [div_mul_div_comm]
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff_pos : 0 < 4 * (↑N + 1) - Real.pi * ↑N := by nlinarith
      calc α * (Real.pi * (↑N * α * (1 - α)))
          = (Real.pi * ↑N) * (α ^ 2 * (1 - α)) := by ring
        _ ≤ (4 * (↑N + 1)) * (α ^ 2 * (1 - α)) := by
            gcongr; nlinarith
        _ = 4 * α ^ 2 * ((1 - α) * (↑N + 1)) := by ring
    have hsq_final : ‖T^[N] x₀ - T (T^[N] x₀)‖ ^ 2 ≤
        ((2 / Real.sqrt Real.pi) * (α * ‖x₀ - p‖) / Real.sqrt ((N : ℝ) * α * (1 - α))) ^ 2 := by
      rw [div_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hpi_pos.le,
        Real.sq_sqrt hdenom_pos.le]
      have hrhs : ((2 : ℝ) ^ 2 / Real.pi) * (α ^ 2 * ‖x₀ - p‖ ^ 2) / ((N : ℝ) * α * (1 - α)) =
          ((4 / Real.pi) * (α ^ 2 / ((N : ℝ) * α * (1 - α)))) * ‖x₀ - p‖ ^ 2 := by ring
      rw [hrhs]
      exact le_trans hstep_sq
        (mul_le_mul_of_nonneg_right hconst_le (sq_nonneg _))
    have hrhs_nonneg : 0 ≤ (2 / Real.sqrt Real.pi) * (α * ‖x₀ - p‖) /
        Real.sqrt ((N : ℝ) * α * (1 - α)) := by positivity
    nlinarith [norm_nonneg (T^[N] x₀ - T (T^[N] x₀))]
  refine ⟨?_, ?_⟩
  · -- Weak convergence via Opial's theorem (`opial_tendsto_toWeakSpace`)
    let Tsub : ↥C → ↥C := fun x ↦ ⟨T x.1, hMaps x.2⟩
    have hiter_sub : ∀ (n : ℕ) (x : ↥C), ((Tsub^[n] x : ↥C) : H) = T^[n] (x : H) := by
      intro n x
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    have hTsub_ne : LipschitzWith 1 (fun x : ↥C ↦ (Tsub x : H)) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm] using hne_op x.2 y.2
    have hTsub_areg : ∀ x : ↥C,
        Tendsto (fun n ↦ ‖(Tsub^[n + 1] x : H) - (Tsub^[n] x : H)‖) atTop (𝓝 0) := by
      intro x
      obtain ⟨p, hp⟩ := hfix
      have hant_x : Antitone (fun n ↦ ‖T^[n + 1] (x : H) - T^[n] (x : H)‖) :=
        hne_op.antitone_norm_iterate_succ_sub hMaps x.2
      have hsum_x := sum_norm_iterate_sub_sq_le hT hMaps x.2 hp
      have hcoeff_pos : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα1) hα0
      have hbound : ∀ n : ℕ,
          ‖(Tsub^[n + 1] x : H) - (Tsub^[n] x : H)‖ ≤
            ‖(x : H) - p‖ / Real.sqrt (((1 - α) / α) * ((n : ℝ) + 1)) := by
        intro n
        rw [hiter_sub (n + 1) x, hiter_sub n x]
        have hmono_n : ((n + 1 : ℕ) : ℝ) * ‖T^[n + 1] (x : H) - T^[n] (x : H)‖ ^ 2 ≤
            ∑ k ∈ Finset.range (n + 1), ‖T^[k + 1] (x : H) - T^[k] (x : H)‖ ^ 2 := by
          have hterm : ∀ k ∈ Finset.range (n + 1),
              ‖T^[n + 1] (x : H) - T^[n] (x : H)‖ ^ 2 ≤
                ‖T^[k + 1] (x : H) - T^[k] (x : H)‖ ^ 2 := by
            intro k hk
            have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have h1 := hant_x hle
            nlinarith [norm_nonneg (T^[n + 1] (x : H) - T^[n] (x : H)),
              norm_nonneg (T^[k + 1] (x : H) - T^[k] (x : H))]
          simpa using Finset.sum_le_sum hterm
        have h1 : ((1 - α) / α) * (((n : ℝ) + 1) * ‖T^[n + 1] (x : H) - T^[n] (x : H)‖ ^ 2) ≤
            ‖(x : H) - p‖ ^ 2 := by
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [← hcast]
          exact le_trans (mul_le_mul_of_nonneg_left hmono_n hcoeff_pos.le) (hsum_x n)
        have hden_pos : 0 < ((1 - α) / α) * ((n : ℝ) + 1) := by positivity
        have hsq : ‖T^[n + 1] (x : H) - T^[n] (x : H)‖ ^ 2 ≤
            (‖(x : H) - p‖ / Real.sqrt (((1 - α) / α) * ((n : ℝ) + 1))) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hden_pos.le, le_div_iff₀ hden_pos]
          linarith
        have hrhs_nn : 0 ≤ ‖(x : H) - p‖ / Real.sqrt (((1 - α) / α) * ((n : ℝ) + 1)) := by
          positivity
        nlinarith [norm_nonneg (T^[n + 1] (x : H) - T^[n] (x : H))]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
      have htend_den : Tendsto (fun n : ℕ ↦ Real.sqrt (((1 - α) / α) * ((n : ℝ) + 1)))
          atTop atTop := by
        refine Real.tendsto_sqrt_atTop.comp ?_
        exact Tendsto.const_mul_atTop hcoeff_pos
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop htend_den
    have hTsub_fix : (Function.fixedPoints Tsub).Nonempty := by
      obtain ⟨p, hpC, hpFix⟩ := hfix
      exact ⟨⟨p, hpC⟩, Subtype.ext hpFix⟩
    obtain ⟨pStar, ⟨hpStar_fix, hpStar_lim⟩, -⟩ :=
      PaperLib.StronglyNonexpansive.opial_tendsto_toWeakSpace
        hne hcl hconv hTsub_ne hTsub_areg hTsub_fix ⟨x₀, hx₀⟩
    have hpStar_mem : (pStar : H) ∈ fixedPointsOn C T :=
      ⟨pStar.2, congrArg Subtype.val hpStar_fix.eq⟩
    have hpStar_lim' : Tendsto (fun k ↦ toWeakSpace ℝ H (T^[k] x₀)) atTop
        (𝓝 (toWeakSpace ℝ H (pStar : H))) :=
      hpStar_lim.congr fun k ↦ by rw [hiter_sub k ⟨x₀, hx₀⟩]
    refine ⟨(pStar : H), hpStar_mem, hpStar_lim', fun hfin ↦ ?_⟩
    exact @PaperLib.StronglyNonexpansive.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional
      H _ _ hfin _ _ hpStar_lim'
  · intro N hN
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    have hsub_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hden_pos : 0 < Real.sqrt ((N : ℝ) * α * (1 - α)) := Real.sqrt_pos.mpr (by positivity)
    have hc_nonneg : 0 ≤ (2 / Real.sqrt Real.pi) * α / Real.sqrt ((N : ℝ) * α * (1 - α)) := by
      positivity
    have hrew : (2 / Real.sqrt Real.pi) * (α * Metric.infDist x₀ (fixedPointsOn C T)) /
        Real.sqrt ((N : ℝ) * α * (1 - α)) =
        ((2 / Real.sqrt Real.pi) * α / Real.sqrt ((N : ℝ) * α * (1 - α))) *
          Metric.infDist x₀ (fixedPointsOn C T) := by ring
    rw [hrew]
    by_cases hc0 : (2 / Real.sqrt Real.pi) * α / Real.sqrt ((N : ℝ) * α * (1 - α)) = 0
    · obtain ⟨p, hp⟩ := hfix
      have h1 := hpoint_rate p hp N hN
      have hrew_p : (2 / Real.sqrt Real.pi) * (α * ‖x₀ - p‖) / Real.sqrt ((N : ℝ) * α * (1 - α)) =
          ((2 / Real.sqrt Real.pi) * α / Real.sqrt ((N : ℝ) * α * (1 - α))) * ‖x₀ - p‖ := by ring
      rw [hrew_p, hc0, zero_mul] at h1
      rw [hc0, zero_mul]
      exact h1
    · have hc_pos : 0 < (2 / Real.sqrt Real.pi) * α / Real.sqrt ((N : ℝ) * α * (1 - α)) :=
        lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
      rw [← div_le_iff₀' hc_pos, Metric.le_infDist hfix]
      intro p hp
      rw [div_le_iff₀' hc_pos, dist_eq_norm]
      have h1 := hpoint_rate p hp N hN
      have hrew_p : (2 / Real.sqrt Real.pi) * (α * ‖x₀ - p‖) / Real.sqrt ((N : ℝ) * α * (1 - α)) =
          ((2 / Real.sqrt Real.pi) * α / Real.sqrt ((N : ℝ) * α * (1 - α))) * ‖x₀ - p‖ := by ring
      rwa [hrew_p] at h1

end MetricOperators

end Papers.arxiv_2510_25716
