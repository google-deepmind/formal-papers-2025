module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_09075.SobolevWeakSol
public import TauCeti.Topology.Algebra.Module.WeakSpace
import PaperLib.Analysis.BoundedVariation.Helly.Selection
import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weak $L^2$ Convergence and Sequential Continuity of Control-to-State

Weak $L^2([0, T]; E)$ convergence (`IsWeakL2Tendsto`), weak sequential compactness, weak $L^2$
sequential closure of $\mathscr{U}_{\mathrm{ad}}$, Step 1 (weak graph closure of $\mathcal{S}$ via
`\eqref{eq:gonnaTakeALimit}`), and Step 2 (weak-to-strong $L^2$ continuity of $\mathcal{S}$) for
Section 3.1 (`\label{sec:OptControl}`) of Ngo, Parkinson, and Wang (`arXiv:2509.09075v3`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.09075».IsWeakL2Tendsto`,
  `Papers.«arxiv-2509.09075».isWeakL2Tendsto_iff_tendsto_toWeakSpace`: weak sequential
  convergence in $L^2([0, T]; E)$ and Hilbert weak-space characterization.
* `Papers.«arxiv-2509.09075».exists_subseq_isWeakL2Tendsto`: weak sequential compactness of
  bounded sequences in $L^2([0, T]; E)$.
* `Papers.«arxiv-2509.09075».mem_admissibleControls_of_isWeakL2Tendsto`: weak $L^2$ sequential
  closure of $\mathscr{U}_{\mathrm{ad}}$.
* `Papers.«arxiv-2509.09075».controlToState_weaklyClosed`: Step 1 — weak sequential graph closure
  of $\mathcal{S}$ (`\eqref{eq:gonnaTakeALimit}`).
* `Papers.«arxiv-2509.09075».tendsto_L2_controlToState_of_weakL2`: Step 2 — weak-to-strong $L^2$
  continuity of $\mathcal{S}$ via Urysohn's subsequence principle.

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Section 3
  (`\label{sec:OptControl}`), Steps 1–2 (lines 341–352).

## Formalization notes

* Step 1 (`\eqref{eq:gonnaTakeALimit}`, line 347) inherits the omitted integration-by-parts minus
  sign of `\eqref{eq:weakForm}`; formalized with the repaired minus sign via
  `SatisfiesBehavioralWeakEq` (see `README.md#formalization-notes`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric NormedSpace Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_09075

/-! ### 1. Weak Convergence and Weak Sequential Compactness in $L^2([0, T]; E)$ -/

/-- Weak sequential convergence in $L^2([0, T]; E)$: every `w_seq k` and `w` belong to
`MemLp · 2 (volume.restrict (Icc 0 T))`, and
`∫ t in 0..T, ⟪w_seq k t, g t⟫_ℝ → ∫ t in 0..T, ⟪w t, g t⟫_ℝ`
for every test map `g` in `MemLp g 2 (volume.restrict (Icc 0 T))`. -/
def IsWeakL2Tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) (w_seq : ℕ → ℝ → E) (w : ℝ → E) : Prop :=
  (∀ k, MemLp (w_seq k) 2 (volume.restrict (Icc 0 T))) ∧
    MemLp w 2 (volume.restrict (Icc 0 T)) ∧
    ∀ g : ℝ → E, MemLp g 2 (volume.restrict (Icc 0 T)) →
      Tendsto (fun k ↦ ∫ t in 0..T, inner ℝ (w_seq k t) (g t))
        atTop (𝓝 (∫ t in 0..T, inner ℝ (w t) (g t)))

theorem isWeakL2Tendsto_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) (w_seq : ℕ → ℝ → E) (w : ℝ → E) :
    IsWeakL2Tendsto T w_seq w =
      ((∀ k, MemLp (w_seq k) 2 (volume.restrict (Icc 0 T))) ∧
        MemLp w 2 (volume.restrict (Icc 0 T)) ∧
        ∀ g : ℝ → E, MemLp g 2 (volume.restrict (Icc 0 T)) →
          Tendsto (fun k ↦ ∫ t in 0..T, inner ℝ (w_seq k t) (g t))
            atTop (𝓝 (∫ t in 0..T, inner ℝ (w t) (g t)))) := by rfl

@[grind =] theorem isWeakL2Tendsto_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} {w_seq : ℕ → ℝ → E} {w : ℝ → E} :
    IsWeakL2Tendsto T w_seq w ↔
      (∀ k, MemLp (w_seq k) 2 (volume.restrict (Icc 0 T))) ∧
        MemLp w 2 (volume.restrict (Icc 0 T)) ∧
        ∀ g : ℝ → E, MemLp g 2 (volume.restrict (Icc 0 T)) →
          Tendsto (fun k ↦ ∫ t in 0..T, inner ℝ (w_seq k t) (g t))
            atTop (𝓝 (∫ t in 0..T, inner ℝ (w t) (g t))) := by rfl

theorem IsWeakL2Tendsto.subseq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} {w_seq : ℕ → ℝ → E} {w : ℝ → E}
    (hw : IsWeakL2Tendsto T w_seq w) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsWeakL2Tendsto T (fun k ↦ w_seq (φ k)) w :=
  ⟨fun k ↦ hw.1 (φ k), hw.2.1, fun g hg ↦ (hw.2.2 g hg).comp hφ.tendsto_atTop⟩

private theorem continuousOn_memLp_two_Icc {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E]
    {T : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    MemLp g 2 (volume.restrict (Icc 0 T)) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hg.norm
  refine MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) M₀ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hM₀ ⟨t, ht, rfl⟩

private theorem l2_inner_toLp_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Icc 0 T))) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ t in 0..T, inner ℝ (f t) (g t) := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t hft hgt
  rw [hft, hgt]

/-- Characterization of `IsWeakL2Tendsto` via `toWeakSpace` in the Hilbert space
`Lp E 2 (volume.restrict (Icc 0 T))`. -/
theorem isWeakL2Tendsto_iff_tendsto_toWeakSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {w_seq : ℕ → ℝ → E} {w : ℝ → E}
    (hw_seq : ∀ k, MemLp (w_seq k) 2 (volume.restrict (Icc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Icc 0 T))) :
    IsWeakL2Tendsto T w_seq w ↔
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp E 2 (volume.restrict (Icc 0 T)))
          ((hw_seq k).toLp (w_seq k)))
        atTop (𝓝 (toWeakSpace ℝ (Lp E 2 (volume.restrict (Icc 0 T))) (hw.toLp w))) := by
  let μ := volume.restrict (Icc 0 T)
  let H := Lp E 2 μ
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro hweak ℓ
    let G : H := (InnerProductSpace.toDual ℝ H).symm ℓ
    have hG_lp : MemLp G 2 μ := Lp.memLp G
    have hpair := hweak.2.2 G hG_lp
    have hG_toLp : hG_lp.toLp G = G := Lp.toLp_coeFn G hG_lp
    have heq_seq : ∀ k, ℓ ((hw_seq k).toLp (w_seq k)) =
        ∫ t in 0..T, inner ℝ (w_seq k t) (G t) := fun k ↦
      calc ℓ ((hw_seq k).toLp (w_seq k))
          = inner ℝ G ((hw_seq k).toLp (w_seq k)) := by simp [G]
        _ = inner ℝ ((hw_seq k).toLp (w_seq k)) (hG_lp.toLp G) := by rw [real_inner_comm, hG_toLp]
        _ = ∫ t in 0..T, inner ℝ (w_seq k t) (G t) :=
            l2_inner_toLp_eq_intervalIntegral hT (hw_seq k) hG_lp
    have heq_lim : ℓ (hw.toLp w) = ∫ t in 0..T, inner ℝ (w t) (G t) :=
      calc ℓ (hw.toLp w)
          = inner ℝ G (hw.toLp w) := by simp [G]
        _ = inner ℝ (hw.toLp w) (hG_lp.toLp G) := by rw [real_inner_comm, hG_toLp]
        _ = ∫ t in 0..T, inner ℝ (w t) (G t) := l2_inner_toLp_eq_intervalIntegral hT hw hG_lp
    simpa only [heq_seq, heq_lim] using hpair
  · intro htw
    refine ⟨hw_seq, hw, fun g hg ↦ ?_⟩
    let ℓ : StrongDual ℝ H := innerSL ℝ (hg.toLp g)
    have hev := htw ℓ
    have h1 : ∀ k, ℓ ((hw_seq k).toLp (w_seq k)) =
        ∫ t in 0..T, inner ℝ (w_seq k t) (g t) := fun k ↦ by
      change inner ℝ (hg.toLp g) ((hw_seq k).toLp (w_seq k)) = _
      rw [real_inner_comm]
      exact l2_inner_toLp_eq_intervalIntegral hT (hw_seq k) hg
    have h2 : ℓ (hw.toLp w) = ∫ t in 0..T, inner ℝ (w t) (g t) := by
      change inner ℝ (hg.toLp g) (hw.toLp w) = _
      rw [real_inner_comm]
      exact l2_inner_toLp_eq_intervalIntegral hT hw hg
    simpa only [h1, h2] using hev

/-- Strong $L^2([0, T]; E)$ convergence implies `IsWeakL2Tendsto`. -/
theorem isWeakL2Tendsto_of_tendsto_L2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {w_seq : ℕ → ℝ → E} {w : ℝ → E}
    (hw_seq : ∀ k, MemLp (w_seq k) 2 (volume.restrict (Icc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (htend : Tendsto (fun k ↦ ∫ t in 0..T, ‖w_seq k t - w t‖ ^ 2) atTop (𝓝 0)) :
    IsWeakL2Tendsto T w_seq w := by
  rw [isWeakL2Tendsto_iff_tendsto_toWeakSpace hT hw_seq hw]
  let μ := volume.restrict (Icc 0 T)
  have hLp : Tendsto (fun k ↦ (hw_seq k).toLp (w_seq k)) atTop (𝓝 (hw.toLp w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖(hw_seq k).toLp (w_seq k) - hw.toLp w‖ ^ 2) atTop (𝓝 0) := by
      refine htend.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      have hsub := (hw_seq k).sub hw
      rw [← MemLp.toLp_sub (hw_seq k) hw, ← Lp.integral_norm_sq_eq_norm_sq,
        intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hsub.coeFn_toLp] with t ht
      rw [ht, Pi.sub_apply]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr' (Eventually.of_forall fun k ↦ Real.sqrt_sq (norm_nonneg _))
  exact ((toWeakSpaceCLM ℝ (Lp E 2 μ)).continuous.tendsto _).comp hLp

/-- Uniqueness of weak $L^2([0, T]; E)$ limits up to Lebesgue-a.e. equality on `[0, T]`. -/
theorem IsWeakL2Tendsto.ae_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {w_seq : ℕ → ℝ → E} {w₁ w₂ : ℝ → E}
    (hw₁ : IsWeakL2Tendsto T w_seq w₁) (hw₂ : IsWeakL2Tendsto T w_seq w₂) :
    w₁ =ᵐ[volume.restrict (Icc 0 T)] w₂ := by
  have htw₁ := (isWeakL2Tendsto_iff_tendsto_toWeakSpace hT hw₁.1 hw₁.2.1).mp hw₁
  have htw₂ := (isWeakL2Tendsto_iff_tendsto_toWeakSpace hT hw₂.1 hw₂.2.1).mp hw₂
  have heq_weak := tendsto_nhds_unique htw₁ htw₂
  have heq_Lp : hw₁.2.1.toLp w₁ = hw₂.2.1.toLp w₂ := (toWeakSpace ℝ _).injective heq_weak
  exact hw₁.2.1.coeFn_toLp.symm.trans ((Lp.ext_iff.mp heq_Lp).trans hw₂.2.1.coeFn_toLp)

/-- **Weak sequential compactness of bounded sequences in $L^2([0, T]; E)$**
(`Revised_Manuscript1_clean.tex`, Step 3, line 357): every sequence in $L^2([0, T]; E)$ with
uniformly bounded $L^2$ norm admits a weakly convergent subsequence. -/
theorem exists_subseq_isWeakL2Tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T R : ℝ} (hT : 0 ≤ T) {w_seq : ℕ → ℝ → E}
    (hw_seq : ∀ k, MemLp (w_seq k) 2 (volume.restrict (Icc 0 T)))
    (hbdd : ∀ k, ∫ t in 0..T, ‖w_seq k t‖ ^ 2 ≤ R ^ 2) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → E),
      StrictMono φ ∧ IsWeakL2Tendsto T (fun k ↦ w_seq (φ k)) w := by
  let μ := volume.restrict (Icc 0 T)
  let H := Lp E 2 μ
  let U : ℕ → H := fun k ↦ (hw_seq k).toLp (w_seq k)
  let B : ℝ := |R|
  have hU_mem : ∀ k, U k ∈ Metric.closedBall (0 : H) B := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖U k‖ ^ 2 ≤ B ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (U k), sq_abs]
      have hcongr : (∫ t, ‖U k t‖ ^ 2 ∂μ) = ∫ t in 0..T, ‖w_seq k t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
        refine integral_congr_ae ?_
        filter_upwards [(hw_seq k).coeFn_toLp] with t ht
        rw [ht]
      exact hcongr ▸ hbdd k
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg (U k)), Real.sqrt_sq (abs_nonneg R)] at hrt
  have hrefl : Function.Surjective (inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Metric.closedBall (0 : H) B)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl (Metric.isBounded_closedBall)
  obtain ⟨W, φ, hφ, htw⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hU_mem
  have hW_lp : MemLp W 2 μ := Lp.memLp W
  have hW_eq : hW_lp.toLp W = W := Lp.toLp_coeFn W hW_lp
  refine ⟨φ, W, hφ, (isWeakL2Tendsto_iff_tendsto_toWeakSpace hT
    (fun k ↦ hw_seq (φ k)) hW_lp).mpr ?_⟩
  rwa [hW_eq]

/-! ### 2. Step 1 & Step 2: Weak Closure and Weak-Strong Continuity of $\mathcal{S}$ -/

private theorem isMeasurableAdmissible_of_mem {αMax ηMax μMax νMax M T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ admissibleControls αMax ηMax μMax νMax M T) :
    IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u :=
  (mem_admissibleControls_iff.mp hu).2.1

/-- **Weak $L^2$ sequential closure of $\mathscr{U}_{\mathrm{ad}}$**
(`Revised_Manuscript1_clean.tex`, Step 1, line 343): since `admissibleControls` is convex and
strongly closed in $L^2([0, T]; \mathbb{R}^4)$, it is weakly sequentially closed in $L^2$. -/
theorem mem_admissibleControls_of_isWeakL2Tendsto {αMax ηMax μMax νMax M T : ℝ}
    (hT : 0 ≤ T) {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4)}
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu_seq : ∀ k, u_seq k ∈ admissibleControls αMax ηMax μMax νMax M T)
    (hweak : IsWeakL2Tendsto T u_seq u) :
    u ∈ admissibleControls αMax ηMax μMax νMax M T := by
  let μ := volume.restrict (Icc 0 T)
  let H := Lp (EuclideanSpace ℝ (Fin 4)) 2 μ
  let C : Set H := {W : H | (W : ℝ → EuclideanSpace ℝ (Fin 4)) ∈
    admissibleControls αMax ηMax μMax νMax M T}
  have hC_conv : Convex ℝ C := by
    intro W₁ hW₁ W₂ hW₂ a b ha hb hab
    have hae : (↑(a • W₁ + b • W₂) : ℝ → EuclideanSpace ℝ (Fin 4)) =ᵐ[μ]
        a • (W₁ : ℝ → EuclideanSpace ℝ (Fin 4)) + b • (W₂ : ℝ → EuclideanSpace ℝ (Fin 4)) := by
      filter_upwards [Lp.coeFn_add (a • W₁) (b • W₂), Lp.coeFn_smul a W₁,
        Lp.coeFn_smul b W₂] with t hadd ha_t hb_t
      rw [hadd, Pi.add_apply, ha_t, hb_t, Pi.add_apply]
    exact admissibleControls_congr_ae
      (convex_admissibleControls αMax ηMax μMax νMax M T hW₁ hW₂ ha hb hab) hae.symm
  have hC_closed : IsClosed C := by
    refine IsSeqClosed.isClosed fun W_seq W hW_mem hW_tend ↦ ?_
    have hL2 : Tendsto (fun k ↦ ∫ t in 0..T, ‖(W_seq k : ℝ → _) t - (W : ℝ → _) t‖ ^ 2)
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun k ↦ ‖W_seq k - W‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hW_tend).pow 2
      refine hsq.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      rw [← Lp.integral_norm_sq_eq_norm_sq (W_seq k - W),
        intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W_seq k) W] with t ht
      rw [ht, Pi.sub_apply]
    exact mem_admissibleControls_of_tendsto_L2 hT hW_mem (Lp.memLp W) hL2
  have hC_wclosed := hC_closed.isWeakSeqClosed_of_convex hC_conv
  have htw := (isWeakL2Tendsto_iff_tendsto_toWeakSpace hT hweak.1 hweak.2.1).mp hweak
  have hseq_C : ∀ k, (hweak.1 k).toLp (u_seq k) ∈ C := fun k ↦
    admissibleControls_congr_ae (hu_seq k) (hweak.1 k).coeFn_toLp.symm
  have hW_in_C : hweak.2.1.toLp u ∈ C :=
    TauCeti.isWeakSeqClosed_iff.mp hC_wclosed hseq_C htw
  exact admissibleControls_congr_ae hW_in_C hweak.2.1.coeFn_toLp

/-- Compact trajectory subsequence extraction for uniformly Lipschitz state trajectories
`controlToState ... (u_seq k)` (`H^1(0, T) \hookrightarrow L^2(0, T)`, lines 345 and 351). -/
private theorem exists_subseq_pt_and_L2_controlToState
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu_seq : ∀ k, IsMeasurableAdmissibleControl αMax ηMax μMax νMax T (u_seq k)) :
    ∃ (ψ : ℕ → ℕ) (xBar : ℝ → EuclideanSpace ℝ (Fin 6)),
      StrictMono ψ ∧ ContinuousOn xBar (Icc 0 T) ∧ xBar 0 = x₀ ∧
      (∀ t ∈ Icc 0 T,
        Tendsto (fun m ↦ controlToState b δ β γ ξ μStar T x₀ (u_seq (ψ m)) t)
          atTop (𝓝 (xBar t))) ∧
      MemLp xBar 2 (volume.restrict (Icc 0 T)) ∧
      Tendsto (fun m ↦ ∫ t in 0..T,
        ‖controlToState b δ β γ ξ μStar T x₀ (u_seq (ψ m)) t - xBar t‖ ^ 2) atTop (𝓝 0) := by
  let B : ℝ := max (totalPop x₀) (b / δ)
  have hB0 : 0 ≤ B := (totalPop_nonneg hx₀).trans (le_max_left _ _)
  obtain ⟨_, Mf, hMf, _⟩ :=
    exists_lipschitz_bound_behavioralSIRDrift b δ β γ ξ μStar αMax ηMax μMax νMax B
  let x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 6) :=
    fun k ↦ controlToState b δ β γ ξ μStar T x₀ (u_seq k)
  have hsol := fun k ↦
    isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      (hu_seq k)
  have hx_lip : ∀ k, LipschitzOnWith Mf (x_seq k) (Icc 0 T) := fun k ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    obtain ⟨hxk, hxk_nn, _, hxk_tot⟩ := hsol k
    have hxk_box : ∀ τ ∈ Icc 0 T, x_seq k τ ∈ ODE.boxCube (Fin 6) (-B) B := fun τ hτ j ↦
      ⟨(neg_nonpos.mpr hB0).trans (hxk_nn τ hτ j),
        (coord_le_totalPop (hxk_nn τ hτ) j).trans (hxk_tot τ hτ)⟩
    have hf_int := hxk.integrableOn_drift (hu_seq k)
    have hi_0s : IntervalIntegrable
        (fun τ ↦ behavioralSIRDrift b δ β γ ξ μStar (x_seq k τ) (u_seq k τ)) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hf_int.mono_set (Icc_subset_Icc_right hs.2))
    have hi_st : IntervalIntegrable
        (fun τ ↦ behavioralSIRDrift b δ β γ ξ μStar (x_seq k τ) (u_seq k τ)) volume s t :=
      (hf_int.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
    have hdiff : x_seq k s - x_seq k t =
        -(∫ τ in s..t, behavioralSIRDrift b δ β γ ξ μStar (x_seq k τ) (u_seq k τ)) := by
      have h1 := hxk.eq_add_intervalIntegral (hu_seq k) s hs
      have h2 := hxk.eq_add_intervalIntegral (hu_seq k) t ht
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_0s hi_st] at h2
      calc x_seq k s - x_seq k t
          = (x₀ + ∫ τ in 0..s, behavioralSIRDrift b δ β γ ξ μStar (x_seq k τ) (u_seq k τ)) -
            (x₀ + ((∫ τ in 0..s, behavioralSIRDrift b δ β γ ξ μStar (x_seq k τ) (u_seq k τ)) +
              ∫ τ in s..t, behavioralSIRDrift b δ β γ ξ μStar (x_seq k τ) (u_seq k τ))) := by
              rw [← h1, ← h2]
        _ = _ := by abel
    rw [dist_eq_norm, hdiff, norm_neg, Real.dist_eq]
    have hae_bound : ∀ᵐ τ ∂volume, τ ∈ uIoc s t →
        ‖behavioralSIRDrift b δ β γ ξ μStar (x_seq k τ) (u_seq k τ)‖ ≤ Mf := by
      have hae := (ae_restrict_iff' measurableSet_Icc).mp (hu_seq k).ae_mem
      filter_upwards [hae] with τ hτ hτ_mem
      have hτT : τ ∈ Icc 0 T := (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hτ_mem
      exact hMf _ (hxk_box τ hτT) _ (hτ hτT)
    exact abs_sub_comm t s ▸ intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_bound
  let V_state : ℝ≥0 := ⟨(Mf : ℝ) * T, mul_nonneg Mf.coe_nonneg hT⟩
  have hx_var : ∀ k, eVariationOn (x_seq k) (Icc 0 T) ≤ V_state := fun k ↦ by
    calc eVariationOn (x_seq k) (Icc 0 T)
        ≤ (Mf : ℝ≥0∞) * eVariationOn id (Icc 0 T) :=
          (hx_lip k).comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal ((Mf : ℝ) * T) := by
          rw [eVariationOn_id_Icc, sub_zero, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul Mf.coe_nonneg]
      _ = V_state := ENNReal.ofReal_eq_coe_nnreal (mul_nonneg Mf.coe_nonneg hT)
  have hx_norm0 : ∀ k, ‖x_seq k 0‖ ≤ ‖x₀‖ := fun k ↦ by
    dsimp only [x_seq]; rw [(hsol k).1.initial]
  obtain ⟨ψ, xBar, hψ, -, hconv_pt, -, -⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_Icc hx_norm0 hx_var
  have hxBar_0 : xBar 0 = x₀ := by
    have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
    refine tendsto_nhds_unique (hconv_pt 0 h0) ?_
    have h0_eq : (fun m ↦ x_seq (ψ m) 0) = fun _ ↦ x₀ :=
      funext fun m ↦ (hsol (ψ m)).1.initial
    rw [h0_eq]; exact tendsto_const_nhds
  have hxBar_lip : LipschitzOnWith Mf xBar (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    exact le_of_tendsto ((hconv_pt s hs).dist (hconv_pt t ht))
      (Eventually.of_forall fun m ↦ (hx_lip (ψ m)).dist_le_mul s hs t ht)
  have hxBar_cont : ContinuousOn xBar (Icc 0 T) := hxBar_lip.continuousOn
  have hx_norm_le : ∀ k, ∀ t ∈ Icc 0 T, ‖x_seq k t‖ ≤ B := fun k t ht ↦
    (norm_le_totalPop ((hsol k).2.1 t ht)).trans ((hsol k).2.2.2 t ht)
  have hxBar_norm_le : ∀ t ∈ Icc 0 T, ‖xBar t‖ ≤ B := fun t ht ↦
    le_of_tendsto (hconv_pt t ht).norm (Eventually.of_forall fun m ↦ hx_norm_le (ψ m) t ht)
  have hxBar_lp : MemLp xBar 2 (volume.restrict (Icc 0 T)) :=
    continuousOn_memLp_two_Icc hxBar_cont
  have hL2 : Tendsto (fun m ↦ ∫ t in 0..T, ‖x_seq (ψ m) t - xBar t‖ ^ 2) atTop (𝓝 0) := by
    have hdom : IntegrableOn (fun _ : ℝ ↦ (2 * B) ^ 2) (Icc 0 T) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hdct : Tendsto (fun m ↦ ∫ t in Icc 0 T, ‖x_seq (ψ m) t - xBar t‖ ^ 2)
        atTop (𝓝 (∫ _t in Icc 0 T, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * B) ^ 2)
        (fun m ↦ ((((hsol (ψ m)).1.continuousOn.sub hxBar_cont).norm.pow 2).aestronglyMeasurable
          measurableSet_Icc))
        hdom (fun m ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsub : ‖x_seq (ψ m) t - xBar t‖ ≤ 2 * B := by
          linarith [norm_sub_le (x_seq (ψ m) t) (xBar t), hx_norm_le (ψ m) t ht,
            hxBar_norm_le t ht]
        exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simpa using ((hconv_pt t ht).sub_const (xBar t)).norm.pow 2
    rw [MeasureTheory.integral_zero] at hdct
    refine hdct.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ⟨ψ, xBar, hψ, hxBar_cont, hxBar_0, hconv_pt, hxBar_lp, hL2⟩

/-- **Step 1 (`Revised_Manuscript1_clean.tex`, lines 341–348): $\mathcal{S}$ is weakly closed**:
if `u_seq k ∈ admissibleControls ...`, `u_seq` converges weakly in $L^2$ to `u`, and
`controlToState ... (u_seq k)` converges weakly in $L^2$ to `x`, then `u ∈ admissibleControls ...`
and `x =ᵐ[volume.restrict (Icc 0 T)] controlToState ... u`. -/
theorem controlToState_weaklyClosed
    {b δ β γ ξ μStar αMax ηMax μMax νMax M T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hu_seq : ∀ k, u_seq k ∈ admissibleControls αMax ηMax μMax νMax M T)
    (hu_weak : IsWeakL2Tendsto T u_seq u)
    (hx_weak : IsWeakL2Tendsto T (fun k ↦ controlToState b δ β γ ξ μStar T x₀ (u_seq k)) x) :
    u ∈ admissibleControls αMax ηMax μMax νMax M T ∧
      x =ᵐ[volume.restrict (Icc 0 T)] controlToState b δ β γ ξ μStar T x₀ u := by
  have hu_mem : u ∈ admissibleControls αMax ηMax μMax νMax M T :=
    mem_admissibleControls_of_isWeakL2Tendsto hT hu_seq hu_weak
  have hu_meas := isMeasurableAdmissible_of_mem hu_mem
  have hu_seq_m : ∀ k, IsMeasurableAdmissibleControl αMax ηMax μMax νMax T (u_seq k) :=
    fun k ↦ isMeasurableAdmissible_of_mem (hu_seq k)
  refine ⟨hu_mem, ?_⟩
  -- Helly selection on `u_seq` gives a subsequence converging a.e. and strongly in `L^2` to `u`
  obtain ⟨φ, uLim, hφ, huLim_mem, hu_ae_φ, hu_L2_φ⟩ :=
    exists_subseq_ae_and_L2_of_admissibleControls hT hu_seq
  have huLim_weak : IsWeakL2Tendsto T (fun k ↦ u_seq (φ k)) uLim :=
    isWeakL2Tendsto_of_tendsto_L2 hT (fun k ↦ (hu_seq_m (φ k)).memLp 2)
      ((isMeasurableAdmissible_of_mem huLim_mem).memLp 2) hu_L2_φ
  have hu_eq_uLim : u =ᵐ[volume.restrict (Icc 0 T)] uLim :=
    (hu_weak.subseq hφ).ae_eq hT huLim_weak
  -- Further subsequence along which trajectories converge everywhere and strongly in `L^2`
  obtain ⟨ψ, xBar, hψ, hxBar_cont, hxBar_0, hx_pt, hxBar_lp, hx_L2⟩ :=
    exists_subseq_pt_and_L2_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT
      hx₀ (fun k ↦ hu_seq_m (φ k))
  have hxBar_weak : IsWeakL2Tendsto T
      (fun m ↦ controlToState b δ β γ ξ μStar T x₀ (u_seq (φ (ψ m)))) xBar :=
    isWeakL2Tendsto_of_tendsto_L2 hT (fun m ↦ hx_weak.1 (φ (ψ m))) hxBar_lp hx_L2
  have hx_eq_xBar : x =ᵐ[volume.restrict (Icc 0 T)] xBar :=
    ((hx_weak.subseq hφ).subseq hψ).ae_eq hT hxBar_weak
  -- Pass to the limit in the weak formulation `\eqref{eq:gonnaTakeALimit}`
  have hxBar_weakSol : IsBehavioralWeakSol b δ β γ ξ μStar T x₀ u xBar := by
    rw [isBehavioralWeakSol_iff, satisfiesBehavioralWeakEq_def]
    refine ⟨hT, hxBar_cont, hxBar_0, fun ϕ hϕ hsupp ↦ ?_⟩
    let x_sub := fun m ↦ controlToState b δ β γ ξ μStar T x₀ (u_seq (φ (ψ m)))
    let u_sub := fun m ↦ u_seq (φ (ψ m))
    have hsol_m : ∀ m,
        -(∫ t in 0..T, inner ℝ (x_sub m t) (deriv ϕ t)) =
          ∫ t in 0..T, inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x_sub m t) (u_sub m t))
            (ϕ t) := fun m ↦ by
      have hcara := (isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0
        hμS hν0 hT hx₀ (hu_seq_m (φ (ψ m)))).1
      have hw := (isBehavioralWeakSol_iff.mp
        ((isBehavioralWeakSol_iff_isBehavioralCaratheodorySol (hu_seq_m (φ (ψ m)))).mpr
          hcara)).2.2.2
      rw [satisfiesBehavioralWeakEq_def] at hw
      exact hw ϕ hϕ hsupp
    have hdϕ_lp : MemLp (deriv ϕ) 2 (volume.restrict (Icc 0 T)) :=
      continuousOn_memLp_two_Icc (hϕ.continuous_deriv le_rfl).continuousOn
    have hLHS : Tendsto (fun m ↦ -(∫ t in 0..T, inner ℝ (x_sub m t) (deriv ϕ t)))
        atTop (𝓝 (-(∫ t in 0..T, inner ℝ (xBar t) (deriv ϕ t)))) :=
      (hxBar_weak.2.2 (deriv ϕ) hdϕ_lp).neg
    let B : ℝ := max (totalPop x₀) (b / δ)
    have hB0 : 0 ≤ B := (totalPop_nonneg hx₀).trans (le_max_left _ _)
    obtain ⟨_, Mf, hMf, _⟩ :=
      exists_lipschitz_bound_behavioralSIRDrift b δ β γ ξ μStar αMax ηMax μMax νMax B
    obtain ⟨Cϕ0, hCϕ0⟩ :=
      (isCompact_Icc (a := 0) (b := T)).bddAbove_image hϕ.continuous.norm.continuousOn
    let Cϕ : ℝ := max 0 Cϕ0
    have hdom : IntegrableOn (fun _ : ℝ ↦ (Mf : ℝ) * Cϕ) (Icc 0 T) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hu_ae_sub : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        Tendsto (fun m ↦ u_sub m t) atTop (𝓝 (u t)) := by
      filter_upwards [hu_ae_φ, hu_eq_uLim] with t ht htu
      rw [htu]
      exact ht.comp hψ.tendsto_atTop
    have hRHS : Tendsto (fun m ↦ ∫ t in 0..T,
        inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x_sub m t) (u_sub m t)) (ϕ t))
        atTop (𝓝 (∫ t in 0..T,
          inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (xBar t) (u t)) (ϕ t))) := by
      have hdct : Tendsto (fun m ↦ ∫ t in Icc 0 T,
          inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x_sub m t) (u_sub m t)) (ϕ t))
          atTop (𝓝 (∫ t in Icc 0 T,
            inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (xBar t) (u t)) (ϕ t))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (Mf : ℝ) * Cϕ)
          (fun m ↦ ?_) hdom (fun m ↦ ?_) ?_
        · have hxm_sol := (isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1
            hη0 hμ0 hμS hν0 hT hx₀ (hu_seq_m (φ (ψ m)))).1
          exact (aestronglyMeasurable_behavioralSIRDrift b δ β γ ξ μStar
            (hxm_sol.continuousOn.aestronglyMeasurable measurableSet_Icc)
            (hu_seq_m (φ (ψ m))).aestronglyMeasurable).inner
            (hϕ.continuous.aestronglyMeasurable)
        · have hxm := isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0
            hμ0 hμS hν0 hT hx₀ (hu_seq_m (φ (ψ m)))
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            (hu_seq_m (φ (ψ m))).ae_mem] with t ht hut
          have hx_box : x_sub m t ∈ ODE.boxCube (Fin 6) (-B) B := fun j ↦
            ⟨(neg_nonpos.mpr hB0).trans (hxm.2.1 t ht j),
              (coord_le_totalPop (hxm.2.1 t ht) j).trans (hxm.2.2.2 t ht)⟩
          calc ‖inner ℝ (behavioralSIRDrift b δ β γ ξ μStar (x_sub m t) (u_sub m t)) (ϕ t)‖
              ≤ ‖behavioralSIRDrift b δ β γ ξ μStar (x_sub m t) (u_sub m t)‖ * ‖ϕ t‖ :=
                norm_inner_le_norm _ _
            _ ≤ (Mf : ℝ) * Cϕ := mul_le_mul (hMf _ hx_box _ hut)
                ((hCϕ0 ⟨t, ht, rfl⟩).trans (le_max_right 0 Cϕ0)) (norm_nonneg _) Mf.coe_nonneg
        · filter_upwards [ae_restrict_mem measurableSet_Icc, hu_ae_sub] with t ht hut
          have hdrift_t : Tendsto
              (fun m ↦ behavioralSIRDrift b δ β γ ξ μStar (x_sub m t) (u_sub m t))
              atTop (𝓝 (behavioralSIRDrift b δ β γ ξ μStar (xBar t) (u t))) :=
            ((continuous_behavioralSIRDrift b δ β γ ξ μStar).tendsto (xBar t, u t)).comp
              ((hx_pt t ht).prodMk_nhds hut)
          exact hdrift_t.inner tendsto_const_nhds
      simpa only [intervalIntegral.integral_of_le hT,
        Measure.restrict_congr_set Ioc_ae_eq_Icc] using hdct
    exact tendsto_nhds_unique hLHS (hRHS.congr' (Eventually.of_forall fun m ↦ (hsol_m m).symm))
  have hxBar_cara : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u xBar :=
    (isBehavioralWeakSol_iff_isBehavioralCaratheodorySol hu_meas).mp hxBar_weakSol
  have hu_cara := (isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0
    hμS hν0 hT hx₀ hu_meas).1
  have heqOn := hxBar_cara.eqOn hu_meas hu_meas EventuallyEq.rfl hu_cara
  filter_upwards [hx_eq_xBar, ae_restrict_mem measurableSet_Icc] with t hxt ht
  exact hxt.trans (heqOn ht)

/-- **Step 2 (`Revised_Manuscript1_clean.tex`, lines 349–352): $\mathcal{S}$ is weak-strong
continuous**: if `u_seq k ∈ admissibleControls ...` converges weakly in $L^2$ to `u`, then
`u ∈ admissibleControls ...` and `controlToState ... (u_seq k)` converges strongly in
$L^2([0, T]; \mathbb{R}^6)$ to `controlToState ... u`. -/
theorem tendsto_L2_controlToState_of_weakL2
    {b δ β γ ξ μStar αMax ηMax μMax νMax M T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu_seq : ∀ k, u_seq k ∈ admissibleControls αMax ηMax μMax νMax M T)
    (hu_weak : IsWeakL2Tendsto T u_seq u) :
    u ∈ admissibleControls αMax ηMax μMax νMax M T ∧
      Tendsto (fun k ↦ ∫ t in 0..T,
        ‖controlToState b δ β γ ξ μStar T x₀ (u_seq k) t -
          controlToState b δ β γ ξ μStar T x₀ u t‖ ^ 2) atTop (𝓝 0) := by
  have hu_mem : u ∈ admissibleControls αMax ηMax μMax νMax M T :=
    mem_admissibleControls_of_isWeakL2Tendsto hT hu_seq hu_weak
  have hu_seq_m : ∀ k, IsMeasurableAdmissibleControl αMax ηMax μMax νMax T (u_seq k) :=
    fun k ↦ isMeasurableAdmissible_of_mem (hu_seq k)
  refine ⟨hu_mem, Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  -- Extract a strictly monotone index refinement `ms₀` so `ns ∘ ms₀` is `StrictMono`
  let step : ℕ → ℕ → ℕ := fun idx val ↦
    (((hns.eventually_gt_atTop val).and (eventually_gt_atTop idx)).exists).choose
  let ms₀ : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun _ prev ↦ step prev (ns prev)) m
  have hstep_spec : ∀ idx val,
      val < ns (step idx val) ∧ idx < step idx val := fun idx val ↦
    (((hns.eventually_gt_atTop val).and (eventually_gt_atTop idx)).exists).choose_spec
  have hms₀_mono : StrictMono ms₀ := strictMono_nat_of_lt_succ fun m ↦
    (hstep_spec (ms₀ m) (ns (ms₀ m))).2
  have hns_mono : StrictMono (ns ∘ ms₀) := strictMono_nat_of_lt_succ fun m ↦
    (hstep_spec (ms₀ m) (ns (ms₀ m))).1
  let u_sub := fun m ↦ u_seq (ns (ms₀ m))
  obtain ⟨ψ, xBar, hψ, -, -, -, hxBar_lp, hx_L2⟩ :=
    exists_subseq_pt_and_L2_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
      (u_seq := u_sub) (fun m ↦ hu_seq_m (ns (ms₀ m)))
  have hx_sub_lp : ∀ m, MemLp (controlToState b δ β γ ξ μStar T x₀ (u_sub (ψ m))) 2
      (volume.restrict (Icc 0 T)) := fun m ↦ by
    have hsol := (isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0
      hμS hν0 hT hx₀ (hu_seq_m (ns (ms₀ (ψ m))))).1
    exact continuousOn_memLp_two_Icc hsol.continuousOn
  have hxBar_weak : IsWeakL2Tendsto T
      (fun m ↦ controlToState b δ β γ ξ μStar T x₀ (u_sub (ψ m))) xBar :=
    isWeakL2Tendsto_of_tendsto_L2 hT hx_sub_lp hxBar_lp hx_L2
  have hclosed := controlToState_weaklyClosed hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀
    (fun m ↦ hu_seq (ns (ms₀ (ψ m)))) ((hu_weak.subseq hns_mono).subseq hψ) hxBar_weak
  refine ⟨ms₀ ∘ ψ, hx_L2.congr' (Eventually.of_forall fun m ↦ ?_)⟩
  refine intervalIntegral.integral_congr_ae ?_
  have hae := (ae_restrict_iff' measurableSet_Icc).mp hclosed.2
  filter_upwards [hae] with t ht htIoc
  have htIcc : t ∈ Icc 0 T := Ioc_subset_Icc_self (uIoc_of_le hT ▸ htIoc)
  dsimp only [u_sub, Function.comp_apply]
  rw [ht htIcc]


end Papers.arxiv_2509_09075
