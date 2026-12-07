module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Preeti Kumari, P. Muthukumar, Jaydeb
   Sarkar, "New norm estimate for composition operators", arXiv:2509.14655 (v2),
   https://arxiv.org/abs/2509.14655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HardyComposition
public import PaperLib.Analysis.ReproducingKernel.NevanlinnaPick
public import PaperLib.Analysis.ReproducingKernel.Operators
public import PaperLib.Analysis.UnitBallSpace.DruryArveson
public import PaperLib.Analysis.Complex.WeightedComposition.Basic

/-!
# Core Definitions and Pointwise Kernel Estimates for Composition Operators

Formalizes the foundational definitions, supremum-norm API on the open unit disc
$\mathbb{D} = B(0, 1) \subseteq \mathbb{C}$, the new norm estimate
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty,$$
the classical Littlewood norm estimate
$$\sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}},$$
the Szegő and de Branges–Rovnyak kernels on $\mathbb{D}$, the monomial-plus-constant symbols
$\varphi(z) = a z^n + b$, the example domains and affine symbols of Section 5, and H. Schwartz's
norm estimate expression of Section 6 from `arXiv:2509.14655v2`.

## Source correspondence

- `bddCO.tex:115-141`: open unit disc $\mathbb{D}$, analytic self-maps `IsDiscSelfMap`,
  composition operator `discCompositionOp` on `TauCeti.HardySpace`, disc supremum norm
  `discSupNorm`, new norm estimate `newNormEstimateFun` / `newNormEstimate`, and classical
  Littlewood bound `classicalNormEstimate`.
- `bddCO.tex:208, 250-258`: Szegő kernel `szegoKernel` and de Branges–Rovnyak kernel
  `deBrangesRovnyakKernel` on $\mathbb{D}$.
- `bddCO.tex:283-294, 353-360`: lower bound
  $|1 - \overline{\varphi(0)}\varphi(z)| \ge 1 - |\varphi(0)|$, bounded holomorphicity of
  $(1 - \overline{\varphi(0)}\varphi)^{-1}$, and upper bound
  $\text{newNormEstimate}(\varphi) \le \text{classicalNormEstimate}(\varphi)$.
- `bddCO.tex:421-423`: monomial-plus-constant symbols `monomialPlusConst`.
- `bddCO.tex:718, 754, 775, 818`: example domains `lunarDomain`, `inscribedSquareDomain`, and
  Deddens symbols `deddensThirdMap`, `deddensHalfMap`.
- `bddCO.tex:173, 875, 882`: H. Schwartz's ratio `schwartzRatio` and estimate
  `schwartzNormEstimate`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2509_14655

/-! ### Disc Supremum Norm and Self-Maps of the Open Unit Disc -/

/-- Supremum norm $\|\psi\|_\infty = \sup_{z \in \mathbb{D}} \|\psi(z)\|$ of a complex function
$\psi : \mathbb{C} \to \mathbb{C}$ over the open unit disc $\mathbb{D} = B(0, 1)$
(`bddCO.tex:139`). -/
noncomputable def discSupNorm (ψ : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖ψ z‖) '' ball (0 : ℂ) 1)

/-- Definitional equation for `discSupNorm`. -/
theorem discSupNorm_def (ψ : ℂ → ℂ) :
    discSupNorm ψ = sSup ((fun z : ℂ ↦ ‖ψ z‖) '' ball (0 : ℂ) 1) := by
  rfl

/-- An analytic self-map of the open unit disc $\mathbb{D} = B(0, 1) \subseteq \mathbb{C}$
(`bddCO.tex:115`). -/
def IsDiscSelfMap (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)

/-- Definitional equation for `IsDiscSelfMap`. -/
theorem isDiscSelfMap_def (φ : ℂ → ℂ) :
    IsDiscSelfMap φ =
      (DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) := by
  rfl

/-- Characterization of `IsDiscSelfMap`. -/
@[grind =]
theorem isDiscSelfMap_iff {φ : ℂ → ℂ} :
    IsDiscSelfMap φ ↔
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  rfl

/-- An analytic self-map of $\mathbb{D}$ is differentiable on $\mathbb{D}$. -/
theorem IsDiscSelfMap.differentiableOn {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
  hφ.1

/-- An analytic self-map of $\mathbb{D}$ maps $\mathbb{D}$ into $\mathbb{D}$. -/
theorem IsDiscSelfMap.mapsTo {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  hφ.2

/-- For a self-map $\varphi$ of $\mathbb{D}$ and $z \in \mathbb{D}$, $\|\varphi(z)\| < 1$. -/
theorem IsDiscSelfMap.norm_apply_lt_one {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖φ z‖ < 1 :=
  mem_ball_zero_iff.mp (hφ.mapsTo hz)

/-- For a self-map $\varphi$ of $\mathbb{D}$ and $z \in \mathbb{D}$, $\|\varphi(z)\| \le 1$. -/
theorem IsDiscSelfMap.norm_apply_le_one {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖φ z‖ ≤ 1 :=
  (hφ.norm_apply_lt_one hz).le

/-- For a self-map $\varphi$ of $\mathbb{D}$, $\|\varphi(0)\| < 1$. -/
theorem IsDiscSelfMap.norm_zero_lt_one {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    ‖φ 0‖ < 1 :=
  hφ.norm_apply_lt_one (mem_ball_self zero_lt_one)

/-- For a self-map $\varphi$ of $\mathbb{D}$, $0 < 1 - \|\varphi(0)\|$. -/
theorem IsDiscSelfMap.one_sub_norm_zero_pos {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    0 < 1 - ‖φ 0‖ :=
  sub_pos.mpr hφ.norm_zero_lt_one

/-- For a self-map $\varphi$ of $\mathbb{D}$, $0 < 1 - \|\varphi(0)\|^2$. -/
theorem IsDiscSelfMap.one_sub_norm_zero_sq_pos {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    0 < 1 - ‖φ 0‖ ^ 2 := by
  have hlt := hφ.norm_zero_lt_one
  have hnn := norm_nonneg (φ 0)
  nlinarith

/-- Every self-map of $\mathbb{D}$ is bounded and holomorphic on $\mathbb{D}$. -/
theorem IsDiscSelfMap.isBoundedHolomorphicOn {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) φ :=
  ⟨hφ.differentiableOn, 1, zero_le_one, fun _ hz ↦ hφ.norm_apply_le_one hz⟩

/-- The composition operator $C_\varphi$ on the Hardy space $H^2(\mathbb{D})$
(`TauCeti.HardySpace`) induced by a self-map $\varphi$ of $\mathbb{D}$ (`bddCO.tex:117`). -/
noncomputable def discCompositionOp (φ : ℂ → ℂ) (hφ : IsDiscSelfMap φ) :
    TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.HardySpace.compositionOp φ hφ.differentiableOn hφ.mapsTo

/-- Definitional equation for `discCompositionOp`. -/
theorem discCompositionOp_def (φ : ℂ → ℂ) (hφ : IsDiscSelfMap φ) :
    discCompositionOp φ hφ =
      TauCeti.HardySpace.compositionOp φ hφ.differentiableOn hφ.mapsTo := by
  rfl

/-- Evaluation of `discCompositionOp` on the open unit disc: $(C_\varphi f)(z) = f(\varphi(z))$
for $z \in \mathbb{D}$. -/
@[simp, grind =]
theorem diskFunction_discCompositionOp {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (f : TauCeti.HardySpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (discCompositionOp φ hφ f).diskFunction z = f.diskFunction (φ z) :=
  TauCeti.HardySpace.diskFunction_compositionOp hφ.differentiableOn hφ.mapsTo f hz

/-- Action of $(C_\varphi)^\dagger$ on reproducing kernels of $H^2(\mathbb{D})$:
$(C_\varphi)^\dagger k_w = k_{\varphi(w)}$. -/
theorem adjoint_discCompositionOp_reproducingKernel {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (w : ball (0 : ℂ) 1) :
    (discCompositionOp φ hφ).adjoint (TauCeti.HardySpace.reproducingKernel w) =
      TauCeti.HardySpace.reproducingKernel ⟨φ w, hφ.mapsTo w.2⟩ :=
  TauCeti.HardySpace.adjoint_compositionOp_reproducingKernel hφ.differentiableOn hφ.mapsTo w

/-! ### Basic Properties of `discSupNorm` -/

/-- The image of $\mathbb{D}$ under $z \mapsto \|\psi(z)\|$ is nonempty. -/
theorem norm_image_ball_nonempty (ψ : ℂ → ℂ) :
    ((fun z : ℂ ↦ ‖ψ z‖) '' ball (0 : ℂ) 1).Nonempty :=
  ⟨‖ψ 0‖, 0, mem_ball_self zero_lt_one, rfl⟩

/-- If $\|\psi(z)\| \le M$ for all $z \in \mathbb{D}$, then the set of norms on $\mathbb{D}$ is
bounded above by $M$. -/
theorem bddAbove_norm_image_ball_of_forall_le {ψ : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ M) :
    BddAbove ((fun z : ℂ ↦ ‖ψ z‖) '' ball (0 : ℂ) 1) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hM z hz

/-- Upper bound for `discSupNorm ψ`: if $\|\psi(z)\| \le M$ for all $z \in \mathbb{D}$, then
$\|\psi\|_\infty \le M$. -/
theorem discSupNorm_le_of_forall_le {ψ : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ M) :
    discSupNorm ψ ≤ M := by
  rw [discSupNorm_def]
  exact csSup_le (norm_image_ball_nonempty ψ) (by rintro _ ⟨z, hz, rfl⟩; exact hM z hz)

/-- Pointwise bound by `discSupNorm ψ`: if $z \in \mathbb{D}$ and $\psi$ is bounded on
$\mathbb{D}$, then $\|\psi(z)\| \le \|\psi\|_\infty$. -/
theorem norm_le_discSupNorm {ψ : ℂ → ℂ}
    (hbdd : BddAbove ((fun w : ℂ ↦ ‖ψ w‖) '' ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖ψ z‖ ≤ discSupNorm ψ := by
  rw [discSupNorm_def]
  exact le_csSup hbdd ⟨z, hz, rfl⟩

/-- If $\psi$ is bounded on $\mathbb{D}$, then `discSupNorm ψ` is nonnegative. -/
theorem discSupNorm_nonneg {ψ : ℂ → ℂ}
    (hbdd : BddAbove ((fun w : ℂ ↦ ‖ψ w‖) '' ball (0 : ℂ) 1)) :
    0 ≤ discSupNorm ψ :=
  (norm_nonneg (ψ 0)).trans (norm_le_discSupNorm hbdd (mem_ball_self zero_lt_one))

/-- For a self-map $\varphi$ of $\mathbb{D}$, the set of norms on $\mathbb{D}$ is bounded above. -/
theorem IsDiscSelfMap.bddAbove_norm_image_ball {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    BddAbove ((fun z : ℂ ↦ ‖φ z‖) '' ball (0 : ℂ) 1) :=
  bddAbove_norm_image_ball_of_forall_le fun _ hz ↦ hφ.norm_apply_le_one hz

/-- For a self-map $\varphi$ of $\mathbb{D}$ and $z \in \mathbb{D}$,
$\|\varphi(z)\| \le \|\varphi\|_\infty$. -/
theorem IsDiscSelfMap.norm_le_discSupNorm {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖φ z‖ ≤ discSupNorm φ :=
  Papers.arxiv_2509_14655.norm_le_discSupNorm hφ.bddAbove_norm_image_ball hz

/-- For a self-map $\varphi$ of $\mathbb{D}$, $\|\varphi(0)\| \le \|\varphi\|_\infty$. -/
theorem IsDiscSelfMap.norm_zero_le_discSupNorm {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    ‖φ 0‖ ≤ discSupNorm φ :=
  hφ.norm_le_discSupNorm (mem_ball_self zero_lt_one)

/-- For a self-map $\varphi$ of $\mathbb{D}$, $\|\varphi\|_\infty \le 1$. -/
theorem IsDiscSelfMap.discSupNorm_le_one {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    discSupNorm φ ≤ 1 :=
  discSupNorm_le_of_forall_le fun _ hz ↦ hφ.norm_apply_le_one hz

/-! ### The New Norm Estimate and the Classical Littlewood Bound -/

/-- The analytic function
$z \mapsto \frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi(z)}$
inside the new norm estimate for $C_\varphi$ (`bddCO.tex:133, 267`). -/
noncomputable def newNormEstimateFun (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.sqrt (1 - ‖φ 0‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ (φ 0) * φ z)

/-- Definitional equation for `newNormEstimateFun`. -/
theorem newNormEstimateFun_def (φ : ℂ → ℂ) (z : ℂ) :
    newNormEstimateFun φ z =
      (Real.sqrt (1 - ‖φ 0‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ (φ 0) * φ z) := by
  rfl

/-- Evaluation of `newNormEstimateFun`. -/
@[simp, grind =]
theorem newNormEstimateFun_apply (φ : ℂ → ℂ) (z : ℂ) :
    newNormEstimateFun φ z =
      (Real.sqrt (1 - ‖φ 0‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ (φ 0) * φ z) := by
  rfl

/-- The new norm estimate
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty$$
for the composition operator $C_\varphi$ on $H^2(\mathbb{D})$ (`bddCO.tex:133, 267`). -/
noncomputable def newNormEstimate (φ : ℂ → ℂ) : ℝ :=
  discSupNorm (newNormEstimateFun φ)

/-- Definitional equation for `newNormEstimate`. -/
theorem newNormEstimate_def (φ : ℂ → ℂ) :
    newNormEstimate φ = discSupNorm (newNormEstimateFun φ) := by
  rfl

/-- The classical Littlewood norm estimate
$$\sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}$$
for the composition operator $C_\varphi$ on $H^2(\mathbb{D})$ (`bddCO.tex:121, 133, 267`). -/
noncomputable def classicalNormEstimate (φ : ℂ → ℂ) : ℝ :=
  Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖))

/-- Definitional equation for `classicalNormEstimate`. -/
theorem classicalNormEstimate_def (φ : ℂ → ℂ) :
    classicalNormEstimate φ = Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) := by
  rfl

/-- For a self-map $\varphi$ of $\mathbb{D}$,
$\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - |\varphi(0)|} =
  \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}$. -/
theorem IsDiscSelfMap.sqrt_one_sub_sq_div_eq_classicalNormEstimate
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    Real.sqrt (1 - ‖φ 0‖ ^ 2) / (1 - ‖φ 0‖) = classicalNormEstimate φ := by
  have hpos : 0 < 1 - ‖φ 0‖ := hφ.one_sub_norm_zero_pos
  have h1 : Real.sqrt (1 - ‖φ 0‖ ^ 2) / (1 - ‖φ 0‖) =
      Real.sqrt ((1 - ‖φ 0‖ ^ 2) / (1 - ‖φ 0‖) ^ 2) := by
    rw [Real.sqrt_div hφ.one_sub_norm_zero_sq_pos.le, Real.sqrt_sq hpos.le]
  rw [h1, classicalNormEstimate_def]
  congr 1
  have hfac : 1 - ‖φ 0‖ ^ 2 = (1 + ‖φ 0‖) * (1 - ‖φ 0‖) := by ring
  rw [hfac, sq]
  exact mul_div_mul_right (1 + ‖φ 0‖) (1 - ‖φ 0‖) hpos.ne'

/-- Equation (2.6) (`bddCO.tex:285-290, 353-355`):
for a self-map $\varphi$ of $\mathbb{D}$ and $z \in \mathbb{D}$,
$$1 - |\varphi(0)| \le 1 - |\varphi(0)| |\varphi(z)| \le |1 - \overline{\varphi(0)}\varphi(z)|.$$ -/
theorem IsDiscSelfMap.one_sub_norm_zero_le_norm_one_sub_conj_mul
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖φ 0‖ ≤ ‖1 - starRingEnd ℂ (φ 0) * φ z‖ := by
  have h1 : 1 - ‖φ 0‖ ≤ 1 - ‖starRingEnd ℂ (φ 0) * φ z‖ := by
    rw [norm_mul, Complex.norm_conj]
    have hle := mul_le_of_le_one_right (norm_nonneg (φ 0)) (hφ.norm_apply_le_one hz)
    linarith
  have h2 : 1 - ‖starRingEnd ℂ (φ 0) * φ z‖ ≤ ‖(1 : ℂ) - starRingEnd ℂ (φ 0) * φ z‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (φ 0) * φ z)
  exact h1.trans h2

/-- For a self-map $\varphi$ of $\mathbb{D}$ and $z \in \mathbb{D}$,
$1 - \overline{\varphi(0)}\varphi(z) \ne 0$. -/
theorem IsDiscSelfMap.one_sub_conj_mul_ne_zero
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - starRingEnd ℂ (φ 0) * φ z ≠ 0 := by
  intro h0
  have hle := hφ.one_sub_norm_zero_le_norm_one_sub_conj_mul hz
  rw [h0, norm_zero] at hle
  linarith [hφ.one_sub_norm_zero_pos]

/-- For a self-map $\varphi$ of $\mathbb{D}$, the function
$z \mapsto (1 - \overline{\varphi(0)}\varphi(z))^{-1}$ is in $H^\infty(\mathbb{D})$
(`bddCO.tex:293`). -/
theorem IsDiscSelfMap.isBoundedHolomorphicOn_inv_one_sub_conj_mul
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z : ℂ ↦ (1 - starRingEnd ℂ (φ 0) * φ z)⁻¹) := by
  refine ⟨?_, (1 - ‖φ 0‖)⁻¹, inv_nonneg.mpr hφ.one_sub_norm_zero_pos.le, fun z hz ↦ ?_⟩
  · refine DifferentiableOn.inv ?_ fun z hz ↦ hφ.one_sub_conj_mul_ne_zero hz
    exact (differentiableOn_const (1 : ℂ)).sub (hφ.differentiableOn.const_mul _)
  · rw [norm_inv]
    exact inv_anti₀ hφ.one_sub_norm_zero_pos (hφ.one_sub_norm_zero_le_norm_one_sub_conj_mul hz)

/-- Norm of `newNormEstimateFun φ z`. -/
theorem norm_newNormEstimateFun (φ : ℂ → ℂ) (z : ℂ) :
    ‖newNormEstimateFun φ z‖ =
      Real.sqrt (1 - ‖φ 0‖ ^ 2) / ‖1 - starRingEnd ℂ (φ 0) * φ z‖ := by
  rw [newNormEstimateFun_apply, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Pointwise upper bound on `newNormEstimateFun`: for a self-map $\varphi$ of $\mathbb{D}$ and
$z \in \mathbb{D}$,
$$\left|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi(z)}\right|
  \le \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$ -/
theorem IsDiscSelfMap.norm_newNormEstimateFun_le_classicalNormEstimate
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖newNormEstimateFun φ z‖ ≤ classicalNormEstimate φ := by
  rw [norm_newNormEstimateFun, ← hφ.sqrt_one_sub_sq_div_eq_classicalNormEstimate]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hφ.one_sub_norm_zero_pos
    (hφ.one_sub_norm_zero_le_norm_one_sub_conj_mul hz)

/-- The image of $\mathbb{D}$ under $z \mapsto \|\text{newNormEstimateFun }\varphi(z)\|$ is
bounded above for any self-map $\varphi$ of $\mathbb{D}$. -/
theorem IsDiscSelfMap.bddAbove_newNormEstimateFun {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    BddAbove ((fun z : ℂ ↦ ‖newNormEstimateFun φ z‖) '' ball (0 : ℂ) 1) :=
  bddAbove_norm_image_ball_of_forall_le fun _ hz ↦
    hφ.norm_newNormEstimateFun_le_classicalNormEstimate hz

/-- Second inequality of Theorem 1.1 and Theorem 2.1 (`bddCO.tex:133, 267, 358`):
for any self-map $\varphi$ of $\mathbb{D}$,
$$\left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  \le \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$ -/
theorem IsDiscSelfMap.newNormEstimate_le_classicalNormEstimate
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    newNormEstimate φ ≤ classicalNormEstimate φ :=
  discSupNorm_le_of_forall_le fun _ hz ↦
    hφ.norm_newNormEstimateFun_le_classicalNormEstimate hz

/-- Lower bound on `newNormEstimate φ` from evaluation at $0 \in \mathbb{D}$:
$\frac{1}{\sqrt{1 - |\varphi(0)|^2}} \le \text{newNormEstimate}(\varphi)$. -/
theorem IsDiscSelfMap.inv_sqrt_one_sub_sq_le_newNormEstimate
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    (Real.sqrt (1 - ‖φ 0‖ ^ 2))⁻¹ ≤ newNormEstimate φ := by
  have h0 : ‖newNormEstimateFun φ 0‖ ≤ newNormEstimate φ :=
    Papers.arxiv_2509_14655.norm_le_discSupNorm hφ.bddAbove_newNormEstimateFun
      (mem_ball_self zero_lt_one)
  have heval : ‖newNormEstimateFun φ 0‖ = (Real.sqrt (1 - ‖φ 0‖ ^ 2))⁻¹ := by
    rw [Papers.arxiv_2509_14655.norm_newNormEstimateFun φ 0]
    have hmul : starRingEnd ℂ (φ 0) * φ 0 = ((‖φ 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj']
      norm_cast
    have hpos : 0 < 1 - ‖φ 0‖ ^ 2 := hφ.one_sub_norm_zero_sq_pos
    have hnorm : ‖(1 : ℂ) - starRingEnd ℂ (φ 0) * φ 0‖ = 1 - ‖φ 0‖ ^ 2 := by
      rw [hmul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
    have hsq : 1 - ‖φ 0‖ ^ 2 = Real.sqrt (1 - ‖φ 0‖ ^ 2) * Real.sqrt (1 - ‖φ 0‖ ^ 2) :=
      (Real.mul_self_sqrt hpos.le).symm
    rw [hnorm]
    calc Real.sqrt (1 - ‖φ 0‖ ^ 2) / (1 - ‖φ 0‖ ^ 2)
        = (Real.sqrt (1 - ‖φ 0‖ ^ 2) * 1) /
            (Real.sqrt (1 - ‖φ 0‖ ^ 2) * Real.sqrt (1 - ‖φ 0‖ ^ 2)) := by
          nth_rw 2 [hsq]
          ring
      _ = 1 / Real.sqrt (1 - ‖φ 0‖ ^ 2) :=
          mul_div_mul_left 1 (Real.sqrt (1 - ‖φ 0‖ ^ 2)) (Real.sqrt_pos.mpr hpos).ne'
      _ = (Real.sqrt (1 - ‖φ 0‖ ^ 2))⁻¹ := one_div _
  rwa [heval] at h0

/-! ### Szegő Kernel, de Branges–Rovnyak Kernel, and Special Symbols -/

/-- The Szegő kernel $\mathbb{S}(z, w) = \frac{1}{1 - z \bar{w}}$ on the open unit disc
$\mathbb{D}$ (`bddCO.tex:208`). -/
noncomputable def szegoKernel (z w : ball (0 : ℂ) 1) : ℂ :=
  (1 - (z : ℂ) * starRingEnd ℂ (w : ℂ))⁻¹

/-- Definitional equation for `szegoKernel`. -/
theorem szegoKernel_def (z w : ball (0 : ℂ) 1) :
    szegoKernel z w = (1 - (z : ℂ) * starRingEnd ℂ (w : ℂ))⁻¹ := by
  rfl

/-- Evaluation of `szegoKernel`. -/
@[simp, grind =]
theorem szegoKernel_apply (z w : ball (0 : ℂ) 1) :
    szegoKernel z w = (1 - (z : ℂ) * starRingEnd ℂ (w : ℂ))⁻¹ := by
  rfl

/-- The Szegő kernel agrees with the scalar reproducing kernel of `TauCeti.HardySpace`. -/
theorem szegoKernel_eq_hardy_kernel (z w : ball (0 : ℂ) 1) :
    szegoKernel z w = RKHS.kernel TauCeti.HardySpace z w 1 := by
  rw [szegoKernel_apply, TauCeti.HardySpace.kernel_apply_one, mul_comm]

/-- For $z, w \in \mathbb{D}$, the Szegő kernel $\mathbb{S}(z, w)$ is nonzero. -/
theorem szegoKernel_ne_zero (z w : ball (0 : ℂ) 1) :
    szegoKernel z w ≠ 0 := by
  rw [szegoKernel_apply]
  refine inv_ne_zero (sub_ne_zero.mpr fun h ↦ ?_)
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.2
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.2
  have hlt : ‖(z : ℂ) * starRingEnd ℂ (w : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg (z : ℂ), norm_nonneg (w : ℂ)]
  rw [← h, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- The de Branges–Rovnyak kernel
$$k_\psi(z, w) = \frac{1 - \psi(z)\overline{\psi(w)}}{1 - z\bar{w}}$$
on $\mathbb{D}$ associated with a symbol $\psi : \mathbb{C} \to \mathbb{C}$
(`bddCO.tex:250-258, 273`). -/
noncomputable def deBrangesRovnyakKernel (ψ : ℂ → ℂ) (z w : ball (0 : ℂ) 1) : ℂ :=
  (1 - ψ (z : ℂ) * starRingEnd ℂ (ψ (w : ℂ))) / (1 - (z : ℂ) * starRingEnd ℂ (w : ℂ))

/-- Definitional equation for `deBrangesRovnyakKernel`. -/
theorem deBrangesRovnyakKernel_def (ψ : ℂ → ℂ) (z w : ball (0 : ℂ) 1) :
    deBrangesRovnyakKernel ψ z w =
      (1 - ψ (z : ℂ) * starRingEnd ℂ (ψ (w : ℂ))) / (1 - (z : ℂ) * starRingEnd ℂ (w : ℂ)) := by
  rfl

/-- Evaluation of `deBrangesRovnyakKernel`. -/
@[simp, grind =]
theorem deBrangesRovnyakKernel_apply (ψ : ℂ → ℂ) (z w : ball (0 : ℂ) 1) :
    deBrangesRovnyakKernel ψ z w =
      (1 - ψ (z : ℂ) * starRingEnd ℂ (ψ (w : ℂ))) / (1 - (z : ℂ) * starRingEnd ℂ (w : ℂ)) := by
  rfl

/-- Factorization $k_\psi(z, w) = (1 - \psi(z)\overline{\psi(w)}) \mathbb{S}(z, w)$
(`bddCO.tex:258`). -/
theorem deBrangesRovnyakKernel_eq_mul_szegoKernel (ψ : ℂ → ℂ) (z w : ball (0 : ℂ) 1) :
    deBrangesRovnyakKernel ψ z w =
      (1 - ψ (z : ℂ) * starRingEnd ℂ (ψ (w : ℂ))) * szegoKernel z w := by
  rw [deBrangesRovnyakKernel_apply, szegoKernel_apply, div_eq_mul_inv]

/-- Evaluation of `deBrangesRovnyakKernel` at $w = 0$:
$k_\psi(z, 0) = 1 - \overline{\psi(0)}\psi(z)$ (`bddCO.tex:277`). -/
@[grind =]
theorem deBrangesRovnyakKernel_zero_right (ψ : ℂ → ℂ) (z : ball (0 : ℂ) 1) :
    deBrangesRovnyakKernel ψ z ⟨0, mem_ball_self zero_lt_one⟩ =
      1 - starRingEnd ℂ (ψ 0) * ψ (z : ℂ) := by
  simp [deBrangesRovnyakKernel_apply, mul_comm]

/-- Evaluation of `deBrangesRovnyakKernel` at $(0, 0)$:
$k_\psi(0, 0) = 1 - |\psi(0)|^2$ (`bddCO.tex:346`). -/
@[grind =]
theorem deBrangesRovnyakKernel_zero_zero (ψ : ℂ → ℂ) :
    deBrangesRovnyakKernel ψ ⟨0, mem_ball_self zero_lt_one⟩ ⟨0, mem_ball_self zero_lt_one⟩ =
      ((1 - ‖ψ 0‖ ^ 2 : ℝ) : ℂ) := by
  rw [deBrangesRovnyakKernel_zero_right]
  have hmul : starRingEnd ℂ (ψ 0) * ψ 0 = ((‖ψ 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj']
    norm_cast
  rw [hmul]
  norm_cast

/-- The monomial-plus-constant map $\varphi(z) = a z^n + b$ studied in Section 3
(`bddCO.tex:422, 457`). -/
def monomialPlusConst (n : ℕ) (a b : ℂ) (z : ℂ) : ℂ :=
  a * z ^ n + b

/-- Definitional equation for `monomialPlusConst`. -/
theorem monomialPlusConst_def (n : ℕ) (a b : ℂ) (z : ℂ) :
    monomialPlusConst n a b z = a * z ^ n + b := by
  rfl

/-- Evaluation of `monomialPlusConst`. -/
@[simp, grind =]
theorem monomialPlusConst_apply (n : ℕ) (a b : ℂ) (z : ℂ) :
    monomialPlusConst n a b z = a * z ^ n + b := by
  rfl

/-- Value of `monomialPlusConst n a b` at $0$ for $0 < n$. -/
@[grind =]
theorem monomialPlusConst_zero {n : ℕ} (hn : 0 < n) (a b : ℂ) :
    monomialPlusConst n a b 0 = b := by
  simp [monomialPlusConst_apply, zero_pow hn.ne']

/-- The lunar domain $\Omega = \{z \in \mathbb{D} : |z - 1| > 1/2\}$ of Example 5.1
(`bddCO.tex:718`). -/
def lunarDomain : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | (1 / 2 : ℝ) < ‖z - 1‖}

/-- Definitional equation for `lunarDomain`. -/
theorem lunarDomain_def :
    lunarDomain = {z ∈ ball (0 : ℂ) 1 | (1 / 2 : ℝ) < ‖z - 1‖} := by
  rfl

/-- Membership characterization for `lunarDomain`. -/
@[grind =]
theorem mem_lunarDomain_iff {z : ℂ} :
    z ∈ lunarDomain ↔ z ∈ ball (0 : ℂ) 1 ∧ (1 / 2 : ℝ) < ‖z - 1‖ := by
  rfl

/-- The interior of the square inscribed in $\mathbb{D}$ with vertices at
$\frac{1}{\sqrt{2}}(\pm 1 \pm i)$ from Examples 5.2 and 5.4
(`bddCO.tex:754, 798`). -/
noncomputable def inscribedSquareDomain : Set ℂ :=
  {z : ℂ | |z.re| < 1 / Real.sqrt 2 ∧ |z.im| < 1 / Real.sqrt 2}

/-- Definitional equation for `inscribedSquareDomain`. -/
theorem inscribedSquareDomain_def :
    inscribedSquareDomain = {z : ℂ | |z.re| < 1 / Real.sqrt 2 ∧ |z.im| < 1 / Real.sqrt 2} := by
  rfl

/-- Membership characterization for `inscribedSquareDomain`. -/
@[grind =]
theorem mem_inscribedSquareDomain_iff {z : ℂ} :
    z ∈ inscribedSquareDomain ↔ |z.re| < 1 / Real.sqrt 2 ∧ |z.im| < 1 / Real.sqrt 2 := by
  rfl

/-- The degree-one polynomial self-map $\varphi(z) = \frac{1}{3}(1 + z)$ of Example 5.3
(`bddCO.tex:775`). -/
noncomputable def deddensThirdMap (z : ℂ) : ℂ :=
  (1 / 3 : ℂ) * (1 + z)

/-- Definitional equation for `deddensThirdMap`. -/
theorem deddensThirdMap_def (z : ℂ) :
    deddensThirdMap z = (1 / 3 : ℂ) * (1 + z) := by
  rfl

/-- Evaluation of `deddensThirdMap`. -/
@[simp, grind =]
theorem deddensThirdMap_apply (z : ℂ) :
    deddensThirdMap z = (1 / 3 : ℂ) * (1 + z) := by
  rfl

/-- The degree-one polynomial self-map $\varphi(z) = \frac{1 + z}{2}$ of Example 5.5
(`bddCO.tex:818`). -/
noncomputable def deddensHalfMap (z : ℂ) : ℂ :=
  (1 + z) / 2

/-- Definitional equation for `deddensHalfMap`. -/
theorem deddensHalfMap_def (z : ℂ) :
    deddensHalfMap z = (1 + z) / 2 := by
  rfl

/-- Evaluation of `deddensHalfMap`. -/
@[simp, grind =]
theorem deddensHalfMap_apply (z : ℂ) :
    deddensHalfMap z = (1 + z) / 2 := by
  rfl

/-- H. Schwartz's ratio
$\frac{\|\varphi\|_\infty + |\varphi(0)|}{\|\varphi\|_\infty - |\varphi(0)|}$
from Proposition 6.1 (`bddCO.tex:882`). -/
noncomputable def schwartzRatio (φ : ℂ → ℂ) : ℝ :=
  (discSupNorm φ + ‖φ 0‖) / (discSupNorm φ - ‖φ 0‖)

/-- Definitional equation for `schwartzRatio`. -/
theorem schwartzRatio_def (φ : ℂ → ℂ) :
    schwartzRatio φ = (discSupNorm φ + ‖φ 0‖) / (discSupNorm φ - ‖φ 0‖) := by
  rfl

/-- H. Schwartz's 1969 thesis norm-bound expression
$$\sqrt{\frac{\|\varphi\|_\infty + |\varphi(0)|}{\|\varphi\|_\infty - |\varphi(0)|}}$$
for a self-map $\varphi$ of $\mathbb{D}$ (`bddCO.tex:173, 875, 900`). -/
noncomputable def schwartzNormEstimate (φ : ℂ → ℂ) : ℝ :=
  Real.sqrt (schwartzRatio φ)

/-- Definitional equation for `schwartzNormEstimate`. -/
theorem schwartzNormEstimate_def (φ : ℂ → ℂ) :
    schwartzNormEstimate φ = Real.sqrt (schwartzRatio φ) := by
  rfl

end Papers.arxiv_2509_14655
