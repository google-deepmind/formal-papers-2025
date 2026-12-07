module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayesha Javed, Koondanibha Mitra, Iuliu
   Sorin Pop, "Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate
   diffusion equations", arXiv:2508.07420 (v1), https://arxiv.org/abs/2508.07420v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07420.FrozenAdvection
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Time-Discrete and Linearized Well-Posedness (`arXiv:2508.07420`, §2.3 & Appendix A)

This module formalizes well-posedness and consistency of the double-splitting linearization
(Proposition 2.6), the Appendix A fixed-point contraction inequality and well-posedness/positivity
of the Euler-implicit step (Proposition 2.5 under linear coercivity of $B$), and a 1D
counterexample showing that without linear coercivity of $B$, Problem 1 can fail to admit a weak
solution in $\mathcal{Z}$ for distributional $f \in H^{-1}(\Omega)$ in Javed, Mitra, and Pop
(`arXiv:2508.07420v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_07420.existsUnique_linearizedWeakSolution`,
  `isTimeDiscreteWeakSolution_of_cauchySeq_linearized`: well-posedness and Cauchy-limit
  consistency of Problem 2 (`prob:3`).
* `Papers.arxiv_2508_07420.existsUnique_timeDiscreteWeakSolution`,
  `ae_nonneg_of_isTimeDiscreteWeakSolution`: Appendix A Banach fixed-point existence, uniqueness,
  and almost-everywhere nonnegativity for Problem 1 (`prob:time-disc`), building on the frozen
  advection solver and contraction estimates in `FrozenAdvection.lean`.
* `Papers.arxiv_2508_07420.counterexampleB`, `isSplittingPair_counterexample`,
  `not_isLinearlyCoercive_counterexampleB`,
  `not_exists_isTimeDiscreteWeakSolution_counterexample`: genuine 1D counterexample on $(-1, 1)$
  when $B$ is bounded below and $f = -10\delta_0 \in H^{-1}(-1, 1)$.

## Source correspondence

* `main.tex:516-517, 571-576, 2339-2361` in `arXiv:2508.07420v1`.

## Formalization Notes

* For general $f \in H^{-1}(\Omega)$ and arbitrary sign-changing $L^2(\Omega)$ data in
  `arXiv:2508.07420v1`, Proposition 2.5 existence in $\mathcal{Z}$ uses linear coercivity
  (`IsLinearlyCoercive B`) of $B$ on $\mathbb{R}$ (which holds for `decompCapB` via its `arctan`
  negative-argument extension, whereas constant-$0$ negative extensions like `paperToyCapB` fail
  linear coercivity), while uniqueness (`timeDiscreteWeakSolution_unique`) and almost-everywhere
  nonnegativity (`ae_nonneg_of_isTimeDiscreteWeakSolution`) hold on every `IsSplittingPair`
  without assuming global strict monotonicity `StrictMono B`. Even under `StrictMono B`, when $B$
  is bounded below (`counterexampleB`), `not_exists_isTimeDiscreteWeakSolution_counterexample`
  proves nonexistence in $\mathcal{Z}$ under all standing hypotheses.
-/

public section

namespace Papers.arxiv_2508_07420

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Proposition 2.6: Well-Posedness and Consistency of the Linearized System -/

section LinearizedWellPosedness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Well-posedness of the linearized system**: when $L_b$ and $L_B$ are uniformly bounded
above and below by positive constants and $\tau > 0$, the double-splitting linearized problem
admits a unique weak solution $z \in \mathcal{Z}$. -/
theorem existsUnique_linearizedWeakSolution
    (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω)
    (uPrev sPrev : L2Space Ω) {c_b M_b c_B M_B : ℝ} {L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃! z : ZSpace Ω, IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ z := by
  have hTauWt : IsPosBoundedWeight Ω (1 / τ) (1 / τ) (fun _ ↦ 1 / τ) :=
    isPosBoundedWeight_const (one_div_pos.mpr hτ)
  let hRatio := hLb.mul hLB.inv; let hEff := hTauWt.mul hRatio
  let bPrev := liftL2Scalar b sPrev; let BPrev := liftL2Scalar B sPrev
  let uRhs : L2Space Ω :=
    (1 / τ : ℝ) • (uPrev - bPrev + mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) BPrev)
  obtain ⟨w₀, hw₀, hw_uniq⟩ := existsUnique_h10_weighted_elliptic (mulWeightL2CLM hEff)
    hEff.c_pos (fun x ↦ by rw [mulWeightL2CLM_apply]; exact inner_mulWeightL2_self_ge hEff x) uRhs
    (liftL2Vec (fun r ↦ F (b r)) sPrev) f
  let s₀ : L2Space Ω := sPrev + mulWeightL2 (fun x ↦ (L_B x)⁻¹) (h10Value w₀ - BPrev)
  let u₀ : L2Space Ω := bPrev + mulWeightL2 L_b (s₀ - sPrev)
  have hsmul_wt (v : L2Space Ω) : (1 / τ : ℝ) • mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) v =
      mulWeightL2 (fun x ↦ (1 / τ) * (L_b x * (L_B x)⁻¹)) v := by
    ext1; filter_upwards [Lp.coeFn_smul (1 / τ : ℝ) (mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) v),
      coeFn_mulWeightL2 hRatio v, coeFn_mulWeightL2 hEff v] with x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; ring
  have hz₀ : IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ (mkZ s₀ u₀ w₀) := by
    rw [isLinearizedWeakSolution_iff]
    refine ⟨fun φ ↦ ?_, fun ϕ ↦ ?_, fun ψ ↦ ?_⟩
    · simp only [zU_mkZ, zW_mkZ]
      have hu_rel : (1 / τ : ℝ) • (u₀ - uPrev) = mulWeightL2CLM hEff (h10Value w₀) - uRhs := by
        rw [mulWeightL2CLM_apply]
        have hu_sub : u₀ - uPrev = mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) (h10Value w₀) -
            (uPrev - bPrev + mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) BPrev) := by
          dsimp [u₀]
          rw [add_sub_cancel_left sPrev, ← mulWeightL2_mul hLb hLB.inv, mulWeightL2_sub hRatio]
          abel
        rw [hu_sub, smul_sub, hsmul_wt]
      rw [hu_rel, inner_sub_left]; linarith [hw₀ φ]
    · simp only [zU_mkZ, zS_mkZ]
      rw [show u₀ - bPrev = mulWeightL2 L_b (s₀ - sPrev) from add_sub_cancel_left _ _]
    · simp only [zW_mkZ, zS_mkZ]
      rw [show s₀ - sPrev = mulWeightL2 (fun x ↦ (L_B x)⁻¹) (h10Value w₀ - BPrev) from
        add_sub_cancel_left _ _, mulWeightL2_cancel_inv hLB]
  refine ⟨mkZ s₀ u₀ w₀, hz₀, ?_⟩
  rintro z (hz : IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ z)
  obtain ⟨hz1, _, _⟩ := (isLinearizedWeakSolution_iff _ _ _ _ _ _ _ _ _ _).mp hz
  have hs_z : zS z - sPrev = mulWeightL2 (fun x ↦ (L_B x)⁻¹) (h10Value (zW z) - BPrev) := by
    simpa [mulWeightL2_inv_cancel hLB] using
      congrArg (mulWeightL2 (fun x ↦ (L_B x)⁻¹)) hz.zW_sub_eq.symm
  have hu_z : zU z = bPrev + mulWeightL2 L_b (zS z - sPrev) := sub_eq_iff_eq_add'.mp hz.zU_sub_eq
  have hw_eq : zW z = w₀ := hw_uniq (zW z) fun φ ↦ by
    have hu_rel : (1 / τ : ℝ) • (zU z - uPrev) = mulWeightL2CLM hEff (h10Value (zW z)) - uRhs := by
      rw [mulWeightL2CLM_apply]
      have hu_sub : zU z - uPrev = mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) (h10Value (zW z)) -
          (uPrev - bPrev + mulWeightL2 (fun x ↦ L_b x * (L_B x)⁻¹) BPrev) := by
        rw [hu_z, hs_z, ← mulWeightL2_mul hLb hLB.inv, mulWeightL2_sub hRatio]; abel
      rw [hu_sub, smul_sub, hsmul_wt]
    have hvar := hz1 φ; rw [hu_rel, inner_sub_left] at hvar; linarith
  have hs_eq : zS z = s₀ := by dsimp [s₀]; rw [← hw_eq, ← hs_z, add_sub_cancel]
  exact ext_zSpace hs_eq (by dsimp [u₀]; rw [← hs_eq, hu_z]) hw_eq

/-- **Consistency of the double-splitting linearization**: if the linearized iterates $z_i \in
\mathcal{Z}$ (with uniformly bounded positive weights $L_{b, i}, L_{B, i}$) form a Cauchy
sequence in $\mathcal{Z}$, then $z_i$ converges strongly in $\mathcal{Z}$ to a weak solution of
the time-discrete system. -/
theorem isTimeDiscreteWeakSolution_of_cauchySeq_linearized
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) {τ : ℝ}
    {c_b M_b c_B M_B : ℝ} {L_b L_B : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hLb : ∀ i, IsPosBoundedWeight Ω c_b M_b (L_b i))
    (hLB : ∀ i, IsPosBoundedWeight Ω c_B M_B (L_B i)) {z : ℕ → ZSpace Ω}
    (hz : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (z i)) (L_b i) (L_B i) τ (z (i + 1)))
    (hcauchy : CauchySeq z) :
    ∃ zLim : ZSpace Ω,
      Tendsto z atTop (𝓝 zLim) ∧ IsTimeDiscreteWeakSolution b B F f uPrev τ zLim := by
  obtain ⟨zLim, hzLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨hS, hU, hW⟩ := tendsto_zSpace_iff.mp hzLim
  have hS1 := hS.comp (tendsto_add_atTop_nat 1)
  have hU1 := hU.comp (tendsto_add_atTop_nat 1)
  have hW1 := hW.comp (tendsto_add_atTop_nat 1)
  have hS_diff_norm : Tendsto (fun i ↦ ‖zS (z (i + 1)) - zS (z i)‖) atTop (𝓝 0) := by
    simpa [sub_self] using (hS1.sub hS).norm
  have hwt_zero {c M : ℝ} {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
      (hL : ∀ i, IsPosBoundedWeight Ω c M (L i)) :
      Tendsto (fun i ↦ mulWeightL2 (L i) (zS (z (i + 1)) - zS (z i))) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun i ↦ M * ‖zS (z (i + 1)) - zS (z i)‖) atTop (𝓝 (M * 0)) :=
      tendsto_const_nhds.mul hS_diff_norm
    rw [mul_zero] at hmaj
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_mulWeightL2_le (hL i) _) hmaj)
  have hb_conv :=
    ((continuous_liftL2Scalar hsplit.lipschitzWith_b hsplit.b_zero).tendsto (zS zLim)).comp hS
  have hB_conv :=
    ((continuous_liftL2Scalar hsplit.lipschitzWith_B hsplit.B_zero).tendsto (zS zLim)).comp hS
  have hF_conv :=
    ((continuous_liftL2Vec hΩ_bdd (hF.lipschitzWith_comp_b hsplit)).tendsto (zS zLim)).comp hS
  have hzU_eq : zU zLim = liftL2Scalar b (zS zLim) := sub_eq_zero.mp (tendsto_nhds_unique
    (hU1.sub hb_conv) ((hwt_zero hLb).congr fun i ↦ ((hz i).zU_sub_eq).symm))
  have hzW_eq : h10Value (zW zLim) = liftL2Scalar B (zS zLim) := sub_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_h10Value hW1).sub hB_conv) ((hwt_zero hLB).congr fun i ↦ ((hz i).zW_sub_eq).symm))
  refine ⟨zLim, hzLim, ?_⟩
  rw [isTimeDiscreteWeakSolution_iff]
  refine ⟨fun φ ↦ ?_, fun _ ↦ by rw [hzU_eq], fun _ ↦ by rw [hzW_eq]⟩
  have hlhs := (((tendsto_const_nhds (x := (1 / τ : ℝ))).smul
    (hU1.sub (tendsto_const_nhds (x := uPrev)))).inner
    (𝕜 := ℝ) (tendsto_const_nhds (x := h10Value φ))).add
    ((tendsto_h10Grad hW1).inner (𝕜 := ℝ) (tendsto_const_nhds (x := h10Grad φ)))
  have hrhs := (hF_conv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := h10Grad φ))).add
    (tendsto_const_nhds (x := f φ))
  exact tendsto_nhds_unique hlhs
    (hrhs.congr fun i ↦ (((isLinearizedWeakSolution_iff _ _ _ _ _ _ _ _ _ _).mp (hz i)).1 φ).symm)

end LinearizedWellPosedness

/-! ### Appendix A & Repaired Proposition 2.5: Contraction and Time-Discrete Well-Posedness -/

section ContractionAndWellPosedness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Uniqueness for the time-discrete weak formulation whenever $\tau > 0$ and $\tau L_F < 2$. -/
theorem timeDiscreteWeakSolution_unique [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ * L_F < 2)
    {z₁ z₂ : ZSpace Ω}
    (hz₁ : IsTimeDiscreteWeakSolution b B F f uPrev τ z₁)
    (hz₂ : IsTimeDiscreteWeakSolution b B F f uPrev τ z₂) : z₁ = z₂ := by
  have hfa1 := (isTimeDiscreteWeakSolution_iff_isFrozenAdvectionSolution b B F f uPrev τ z₁).mp hz₁
  have hfa2 := (isTimeDiscreteWeakSolution_iff_isFrozenAdvectionSolution b B F f uPrev τ z₂).mp hz₂
  have hineq := frozenAdvection_contraction_ineq hΩ_bdd hsplit hF hτ hfa1 hfa2
  have hD_nonneg := inner_liftL2Scalar_sub_nonneg hsplit (zS z₁) (zS z₂)
  have hgrad_eq : h10Grad (zW z₁ - zW z₂) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  have hw_eq : zW z₁ = zW z₂ := sub_eq_zero.mp (eq_zero_of_h10Grad_eq_zero hΩ_bdd hgrad_eq)
  have hB_eq : liftL2Scalar B (zS z₁) = liftL2Scalar B (zS z₂) := by
    rw [← hz₁.zW_value_eq, ← hz₂.zW_value_eq, hw_eq]
  have hF_eq : liftL2Vec (fun r ↦ F (b r)) (zS z₁) = liftL2Vec (fun r ↦ F (b r)) (zS z₂) := by
    have hsq := norm_liftL2Vec_comp_b_sub_sq_le hΩ_bdd hsplit hF (zS z₁) (zS z₂)
    rw [hB_eq, sub_self, inner_zero_right, mul_zero] at hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  have hu_eq : zU z₁ = zU z₂ := by
    refine sub_eq_zero.mp (eq_zero_of_forall_inner_h10Value_eq_zero fun φ ↦ ?_)
    have he1 := ((isTimeDiscreteWeakSolution_iff b B F f uPrev τ z₁).mp hz₁).1 φ
    have he2 := ((isTimeDiscreteWeakSolution_iff b B F f uPrev τ z₂).mp hz₂).1 φ
    have hsub_lhs : ⟪(1 / τ : ℝ) • (zU z₁ - uPrev), h10Value φ⟫_ℝ -
        ⟪(1 / τ : ℝ) • (zU z₂ - uPrev), h10Value φ⟫_ℝ =
        (1 / τ) * ⟪zU z₁ - zU z₂, h10Value φ⟫_ℝ := by
      rw [← inner_sub_left, ← smul_sub, sub_sub_sub_cancel_right, real_inner_smul_left]
    rw [hw_eq, hF_eq] at he1
    have hmul : (1 / τ) * ⟪zU z₁ - zU z₂, h10Value φ⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (one_div_ne_zero hτ.ne')
  have hs_eq : zS z₁ = zS z₂ := by
    ext1
    have hb_eq : liftL2Scalar b (zS z₁) = liftL2Scalar b (zS z₂) := by
      rw [← hz₁.zU_eq, ← hz₂.zU_eq, hu_eq]
    have hb_ae : (liftL2Scalar b (zS z₁) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
        liftL2Scalar b (zS z₂) := by rw [hb_eq]
    have hB_ae : (liftL2Scalar B (zS z₁) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
        liftL2Scalar B (zS z₂) := by rw [hB_eq]
    filter_upwards
      [coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero (zS z₁),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero (zS z₂),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS z₁),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS z₂),
        hb_ae, hB_ae] with x hb1 hb2 hB1 hB2 hbeq hBeq
    exact hsplit.eq_of_b_eq_of_B_eq (by rw [← hb1, ← hb2, hbeq]) (by rw [← hB1, ← hB2, hBeq])
  exact ext_zSpace hs_eq hu_eq hw_eq

private theorem norm_le_of_isLinearlyCoercive_liftL2Scalar
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    (hcoerc : IsLinearlyCoercive B) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_S : ℝ, 0 ≤ C_S ∧ ∀ s : L2Space Ω, ‖liftL2Scalar B s‖ ≤ R → ‖s‖ ≤ C_S := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  obtain ⟨c_B, hc_B, C_B, hCB_nn, hB_lb⟩ := (isLinearlyCoercive_iff B).mp hcoerc
  let cConstLp : L2Space Ω := Lp.const 2 (DomainMeasure Ω) C_B
  refine ⟨c_B⁻¹ * (R + ‖cConstLp‖), by positivity, fun s hs ↦ ?_⟩
  let gAbs := liftL2Scalar abs (liftL2Scalar B s)
  have hlip_abs : LipschitzWith 1 (abs : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b
  have h_ae : ∀ᵐ x ∂DomainMeasure Ω,
      ‖(c_B • s : L2Space Ω) x‖ ≤ ‖(gAbs + cConstLp : L2Space Ω) x‖ := by
    filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero s,
      Lp.coeFn_smul c_B s, Lp.coeFn_add gAbs cConstLp,
      coeFn_liftL2Scalar_of_lipschitz_zero hlip_abs abs_zero (liftL2Scalar B s),
      Lp.coeFn_const 2 (DomainMeasure Ω) C_B] with x hxB hsmul hadd hga hc
    have h1 := (hB_lb (s x)).trans_eq (by rw [← hxB])
    rw [hsmul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hc_B]
    have h2 : c_B * |s x| ≤ (gAbs + cConstLp : L2Space Ω) x := by
      rw [hadd, Pi.add_apply, hga, hc, Function.const_apply]; linarith
    exact h2.trans (le_abs_self _)
  have hel : eLpNorm (c_B • s : L2Space Ω) 2 (DomainMeasure Ω) ≤
      eLpNorm (gAbs + cConstLp : L2Space Ω) 2 (DomainMeasure Ω) :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) h_ae
  have hnorm_le : ‖c_B • s‖ ≤ ‖gAbs + cConstLp‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hel
  have hgAbs_le : ‖gAbs‖ ≤ ‖liftL2Scalar B s‖ := by
    have hz0 : liftL2Scalar (Ω := Ω) abs 0 = 0 := by
      ext1
      filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hlip_abs abs_zero (0 : L2Space Ω),
        Lp.coeFn_zero ℝ 2 (DomainMeasure Ω)] with x h1 h2
      rw [h1, h2, Pi.zero_apply, abs_zero]
    have h0 := norm_liftL2Scalar_sub_le hlip_abs abs_zero (liftL2Scalar B s) 0
    simpa [gAbs, hz0] using h0
  have hcw : c_B * ‖s‖ ≤ R + ‖cConstLp‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_B] at hnorm_le
    exact hnorm_le.trans ((norm_add_le _ _).trans (add_le_add (hgAbs_le.trans hs) le_rfl))
  calc ‖s‖ = c_B⁻¹ * (c_B * ‖s‖) := by field_simp
    _ ≤ c_B⁻¹ * (R + ‖cConstLp‖) := mul_le_mul_of_nonneg_left hcw (inv_nonneg.mpr hc_B.le)

/-- **Well-posedness of the time-discrete weak formulation**: on a bounded open domain
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), under `IsSplittingPair`,
`IsLinearlyCoercive B`, `IsAdvectionFlux`, and $\tau \in (0, L_F^{-1})$, the time-discrete system
admits a unique weak solution $z_n = (s_n, u_n, w_n) \in \mathcal{Z}$. -/
theorem existsUnique_timeDiscreteWeakSolution [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    (hcoerc : IsLinearlyCoercive B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) {τ : ℝ} (hτ : τ ∈ Ioo 0 L_F⁻¹) :
    ∃! z : ZSpace Ω, IsTimeDiscreteWeakSolution b B F f uPrev τ z := by
  have hτ_pos : 0 < τ := hτ.1
  have hτLF_lt : τ * L_F < 1 :=
    (mul_lt_mul_of_pos_right hτ.2 hF.L_F_pos).trans_eq (inv_mul_cancel₀ hF.L_F_pos.ne')
  choose FStep hFStep using fun s ↦
    (existsUnique_frozenAdvectionSolution hΩ_bdd hsplit hcoerc F f uPrev hτ_pos s).exists
  let sIter : ℕ → L2Space Ω := fun k ↦ Nat.rec 0 (fun _ sk ↦ zS (FStep sk)) k
  let zIter : ℕ → ZSpace Ω := fun k ↦ FStep (sIter k)
  let wIter : ℕ → H10Space Ω := fun k ↦ zW (zIter k)
  let E : ℕ → ℝ := fun k ↦
    ⟪liftL2Scalar b (sIter (k + 1)) - liftL2Scalar b (sIter k),
      liftL2Scalar B (sIter (k + 1)) - liftL2Scalar B (sIter k)⟫_ℝ
  have hE_nonneg (k : ℕ) : 0 ≤ E k := inner_liftL2Scalar_sub_nonneg hsplit _ _
  have hstep (k : ℕ) :
      E (k + 1) + (τ / 2) * ‖h10Grad (wIter (k + 1) - wIter k)‖ ^ 2 ≤ (1 / 2) * E k :=
    frozenAdvection_contraction_half hΩ_bdd hsplit hF hτ_pos hτLF_lt.le
      (hFStep (sIter (k + 1))) (hFStep (sIter k))
  have hE_geom (k : ℕ) : E k ≤ (1 / 2 : ℝ) ^ k * E 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsk := hstep k
      have h1 : E (k + 1) ≤ (1 / 2) * E k :=
        by nlinarith [sq_nonneg ‖h10Grad (wIter (k + 1) - wIter k)‖]
      exact (h1.trans (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq (by ring)
  let q : ℝ := 1 / Real.sqrt 2
  have hq_nonneg : 0 ≤ q := by dsimp [q]; positivity
  have hq_sq : q ^ 2 = 1 / 2 := by dsimp [q]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hq_lt_one : q < 1 := by nlinarith [hq_nonneg, show q ^ 2 < 1 ^ 2 by rw [hq_sq]; norm_num]
  let D_P : ℝ := domainDiam Ω ^ 2 + 1
  have hDP_nonneg : 0 ≤ D_P := add_nonneg (sq_nonneg (domainDiam Ω)) zero_le_one
  let C_0 : ℝ := Real.sqrt (D_P * (E 0 / τ))
  have hw_cauchy : CauchySeq wIter := by
    refine cauchySeq_of_le_geometric q C_0 hq_lt_one fun k ↦ ?_
    rw [dist_comm, dist_eq_norm]
    have hg_sq : ‖h10Grad (wIter (k + 1) - wIter k)‖ ^ 2 ≤ (E 0 / τ) * (1 / 2 : ℝ) ^ k := by
      have hsk := hstep k; have hEk1 := hE_nonneg (k + 1)
      have h1 : (τ / 2) * ‖h10Grad (wIter (k + 1) - wIter k)‖ ^ 2 ≤
          (1 / 2) * ((1 / 2 : ℝ) ^ k * E 0) :=
        (by linarith : _ ≤ (1 / 2) * E k).trans
          (mul_le_mul_of_nonneg_left (hE_geom k) (by positivity))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / τ)
      have hl : (2 / τ) * ((τ / 2) * ‖h10Grad (wIter (k + 1) - wIter k)‖ ^ 2) =
          ‖h10Grad (wIter (k + 1) - wIter k)‖ ^ 2 := by field_simp
      have hr : (2 / τ) * ((1 / 2) * ((1 / 2 : ℝ) ^ k * E 0)) = (E 0 / τ) * (1 / 2 : ℝ) ^ k := by
        field_simp
      linarith
    have hpoin_sq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_h10Value_le_domainDiam_mul_norm_h10Grad hΩ_bdd (wIter (k + 1) - wIter k)) 2
    have hqk_sq : (q ^ k) ^ 2 = (1 / 2 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, hq_sq]
    have hC0_sq : C_0 ^ 2 = D_P * (E 0 / τ) :=
      Real.sq_sqrt (mul_nonneg hDP_nonneg (div_nonneg (hE_nonneg 0) hτ_pos.le))
    have hrhs_sq : (C_0 * q ^ k) ^ 2 = (domainDiam Ω ^ 2 + 1) * (E 0 / τ) * (1 / 2 : ℝ) ^ k := by
      rw [mul_pow, hC0_sq, hqk_sq]
    have hnorm_sq : ‖wIter (k + 1) - wIter k‖ ^ 2 ≤ (C_0 * q ^ k) ^ 2 := by
      rw [norm_h10_sq_eq (wIter (k + 1) - wIter k), hrhs_sq]
      nlinarith [sq_nonneg (domainDiam Ω)]
    exact le_of_sq_le_sq hnorm_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq_nonneg k))
  obtain ⟨wLim, hwLim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hB_succ : Tendsto (fun k ↦ liftL2Scalar B (sIter (k + 1))) atTop (𝓝 (h10Value wLim)) :=
    (tendsto_h10Value hwLim).congr fun k ↦ (hFStep (sIter k)).zW_value_eq
  let FIter : ℕ → L2VecSpace Ω := fun k ↦ liftL2Vec (fun r ↦ F (b r)) (sIter k)
  have hF_cauchy : CauchySeq FIter := by
    refine cauchySeq_of_le_geometric q (Real.sqrt (L_F * E 0)) hq_lt_one fun k ↦ ?_
    rw [dist_comm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq_nonneg k))
    have h1 := norm_liftL2Vec_comp_b_sub_sq_le hΩ_bdd hsplit hF (sIter (k + 1)) (sIter k)
    have h2 : L_F * E k ≤ (Real.sqrt (L_F * E 0) * q ^ k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hF.L_F_pos.le (hE_nonneg 0)),
        ← pow_mul, mul_comm k 2, pow_mul, hq_sq]
      exact (mul_le_mul_of_nonneg_left (hE_geom k) hF.L_F_pos.le).trans_eq (by ring)
    exact h1.trans h2
  obtain ⟨FLim, hFLim⟩ := cauchySeq_tendsto_of_complete hF_cauchy
  have hB_bdd : ∃ R_B ≥ 0, ∀ k, ‖liftL2Scalar B (sIter (k + 1))‖ ≤ R_B := by
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hB_succ.cauchySeq.isBounded_range
    exact ⟨max R₀ 0, le_max_right _ _, fun k ↦ (hR₀ _ ⟨k, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨R_B, hRB_nn, hRB⟩ := hB_bdd
  obtain ⟨C_S, hCS_nn, hCS_bound⟩ :=
    norm_le_of_isLinearlyCoercive_liftL2Scalar hΩ_bdd hsplit hcoerc hRB_nn
  have hsIter_bdd (k : ℕ) : ‖sIter (k + 1)‖ ≤ C_S := hCS_bound _ (hRB k)
  have hb0_lift : liftL2Scalar (Ω := Ω) b 0 = 0 := by
    ext1
    filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero
        (0 : L2Space Ω), Lp.coeFn_zero ℝ 2 (DomainMeasure Ω)] with x h1 h2
    rw [h1, h2, Pi.zero_apply, hsplit.b_zero]
  let uSeq : ℕ → L2Space Ω := fun k ↦ liftL2Scalar b (sIter (k + 1))
  have hu_bdd (k : ℕ) : ‖uSeq k‖ ≤ C_S := by
    have h0 := norm_liftL2Scalar_sub_le hsplit.lipschitzWith_b hsplit.b_zero (sIter (k + 1)) 0
    rw [hb0_lift, sub_zero, sub_zero, NNReal.coe_one, one_mul] at h0
    exact h0.trans (hsIter_bdd k)
  obtain ⟨uLim, ns, hns, hu_weak⟩ := exists_weakly_convergent_subseq_hilbert uSeq hu_bdd
  have hminty : ∀ r : L2Space Ω,
      0 ≤ ⟪uLim - liftL2Scalar b r, h10Value wLim - liftL2Scalar B r⟫_ℝ := fun r ↦ by
    let aSeq : ℕ → L2Space Ω := fun j ↦ uSeq (ns j) - liftL2Scalar b r
    let bSeq : ℕ → L2Space Ω := fun j ↦ liftL2Scalar B (sIter (ns j + 1)) - liftL2Scalar B r
    let b₀ : L2Space Ω := h10Value wLim - liftL2Scalar B r
    have ha_bdd (j : ℕ) : ‖aSeq j‖ ≤ C_S + ‖liftL2Scalar b r‖ :=
      (norm_sub_le _ _).trans (add_le_add (hu_bdd (ns j)) le_rfl)
    have ha_weak : ∀ ψ : L2Space Ω,
        Tendsto (fun j ↦ ⟪aSeq j, ψ⟫_ℝ) atTop (𝓝 ⟪uLim - liftL2Scalar b r, ψ⟫_ℝ) := fun ψ ↦ by
      have hlim := (hu_weak ψ).sub (tendsto_const_nhds (x := ⟪liftL2Scalar b r, ψ⟫_ℝ))
      refine hlim.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans ?_
      · dsimp [aSeq]; rw [inner_sub_left]
      · rw [inner_sub_left]
    have hb_strong : Tendsto bSeq atTop (𝓝 b₀) :=
      (hB_succ.comp hns.tendsto_atTop).sub (tendsto_const_nhds (x := liftL2Scalar B r))
    have hinner_conv :
        Tendsto (fun j ↦ ⟪aSeq j, bSeq j⟫_ℝ) atTop (𝓝 ⟪uLim - liftL2Scalar b r, b₀⟫_ℝ) := by
      have herr : Tendsto (fun j ↦ ⟪aSeq j, bSeq j - b₀⟫_ℝ) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hmaj := (((hb_strong.sub (tendsto_const_nhds (x := b₀))).norm).const_mul
          (C_S + ‖liftL2Scalar b r‖))
        simp only [sub_self, norm_zero, mul_zero] at hmaj
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hmaj
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (ha_bdd j) (norm_nonneg _))
      have htot := herr.add (ha_weak b₀)
      refine htot.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans ?_
      · rw [inner_sub_right]; ring
      · rw [zero_add]
    exact ge_of_tendsto hinner_conv (Eventually.of_forall fun j ↦
      inner_liftL2Scalar_sub_nonneg hsplit (sIter (ns j + 1)) r)
  obtain ⟨sLim, huLim_eq, hwLim_eq⟩ := exists_sLim_of_monotone_pairs hsplit hminty
  have hFLim_eq : FLim = liftL2Vec (fun r ↦ F (b r)) sLim := by
    have hF_succ_ns : Tendsto (fun j ↦ FIter (ns j + 1)) atTop (𝓝 FLim) :=
      hFLim.comp ((tendsto_add_atTop_nat 1).comp hns.tendsto_atTop)
    have hF_sub_zero :
        Tendsto (fun j ↦ ‖FIter (ns j + 1) - liftL2Vec (fun r ↦ F (b r)) sLim‖)
          atTop (𝓝 0) := by
      have hsq_zero :
          Tendsto (fun j ↦ L_F * ⟪uSeq (ns j) - uLim,
              liftL2Scalar B (sIter (ns j + 1)) - h10Value wLim⟫_ℝ) atTop (𝓝 0) := by
        have herr :
            Tendsto (fun j ↦ ⟪uSeq (ns j) - uLim,
                liftL2Scalar B (sIter (ns j + 1)) - h10Value wLim⟫_ℝ) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hB_diff_norm :
              Tendsto (fun j ↦ ‖liftL2Scalar B (sIter (ns j + 1)) - h10Value wLim‖)
                atTop (𝓝 0) := by
            simpa [sub_self] using
              ((hB_succ.comp hns.tendsto_atTop).sub (tendsto_const_nhds (x := h10Value wLim))).norm
          have hmaj := hB_diff_norm.const_mul (C_S + ‖uLim‖)
          rw [mul_zero] at hmaj
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hmaj
          rw [Real.norm_eq_abs]
          refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (norm_sub_le _ _).trans (add_le_add (hu_bdd (ns j)) le_rfl)
        simpa [mul_zero] using herr.const_mul L_F
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hsq_zero)
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [huLim_eq, hwLim_eq]
      exact norm_liftL2Vec_comp_b_sub_sq_le hΩ_bdd hsplit hF (sIter (ns j + 1)) sLim
    have hF_succ_lim :
        Tendsto (fun j ↦ FIter (ns j + 1)) atTop (𝓝 (liftL2Vec (fun r ↦ F (b r)) sLim)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hF_sub_zero
    exact tendsto_nhds_unique hF_succ_ns hF_succ_lim
  let zLim : ZSpace Ω := mkZ sLim uLim wLim
  have hzLim : IsTimeDiscreteWeakSolution b B F f uPrev τ zLim := by
    rw [isTimeDiscreteWeakSolution_iff]
    refine ⟨fun φ ↦ ?_, fun ϕ ↦ by rw [zU_mkZ, zS_mkZ, huLim_eq],
      fun ψ ↦ by rw [zW_mkZ, zS_mkZ, hwLim_eq]⟩
    have hlhs : Tendsto (fun j ↦
          ⟪(1 / τ : ℝ) • (zU (zIter (ns j)) - uPrev), h10Value φ⟫_ℝ +
            ⟪h10Grad (wIter (ns j)), h10Grad φ⟫_ℝ) atTop
          (𝓝 (⟪(1 / τ : ℝ) • (uLim - uPrev), h10Value φ⟫_ℝ + ⟪h10Grad wLim, h10Grad φ⟫_ℝ)) := by
      have hu_eq (j : ℕ) : zU (zIter (ns j)) = uSeq (ns j) := (hFStep (sIter (ns j))).zU_eq
      have hu_diff :=
        ((hu_weak (h10Value φ)).congr fun j ↦ by rw [← hu_eq]).sub
          (tendsto_const_nhds (x := ⟪uPrev, h10Value φ⟫_ℝ))
      have hu_lim :
          Tendsto (fun j ↦ ⟪(1 / τ : ℝ) • (zU (zIter (ns j)) - uPrev), h10Value φ⟫_ℝ)
            atTop (𝓝 ⟪(1 / τ : ℝ) • (uLim - uPrev), h10Value φ⟫_ℝ) := by
        refine ((tendsto_const_nhds (x := (1 / τ : ℝ))).mul hu_diff).congr'
          (Eventually.of_forall fun j ↦ ?_) |>.trans ?_
        · rw [inner_smul_left, inner_sub_left]; simp
        · rw [inner_smul_left, inner_sub_left]; simp
      have hg_lim :
          Tendsto (fun j ↦ ⟪h10Grad (wIter (ns j)), h10Grad φ⟫_ℝ) atTop
            (𝓝 ⟪h10Grad wLim, h10Grad φ⟫_ℝ) :=
        ((tendsto_h10Grad hwLim).comp hns.tendsto_atTop).inner
          (tendsto_const_nhds (x := h10Grad φ))
      exact hu_lim.add hg_lim
    have hrhs : Tendsto (fun j ↦ ⟪FIter (ns j), h10Grad φ⟫_ℝ + f φ) atTop
        (𝓝 (⟪liftL2Vec (fun r ↦ F (b r)) sLim, h10Grad φ⟫_ℝ + f φ)) := by
      rw [← hFLim_eq]
      exact ((hFLim.comp hns.tendsto_atTop).inner (tendsto_const_nhds (x := h10Grad φ))).add
        tendsto_const_nhds
    exact tendsto_nhds_unique hlhs (hrhs.congr fun j ↦
      (((isFrozenAdvectionSolution_iff _ _ _ _ _ _ _ _).mp (hFStep (sIter (ns j)))).1 φ).symm)
  exact ⟨zLim, hzLim, fun z hz ↦
    timeDiscreteWeakSolution_unique hΩ_bdd hsplit hF hτ_pos (by linarith) hz hzLim⟩

end ContractionAndWellPosedness

/-! ### Proposition 2.5 (Second Claim): Almost-Everywhere Nonnegativity -/

section Nonnegativity

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private theorem exists_negPart_h10
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (w : H10Space Ω) :
    have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
    ∃ (wNeg : H10Space Ω) (S : Set (EuclideanSpace ℝ (Fin d))),
      ((h10Value wNeg : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
        fun x ↦ max (-h10Value w x) 0) ∧
      ((h10Grad wNeg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[DomainMeasure Ω]
        S.indicator (-(h10Grad w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))) ∧
      (∀ᵐ x ∂DomainMeasure Ω, x ∈ S ↔ h10Value w x < 0) ∧
      (∀ v₀ : EuclideanSpace ℝ (Fin d),
        ⟪Lp.const 2 (DomainMeasure Ω) v₀, h10Grad (-wNeg)⟫_ℝ = 0) := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  let wNeg : H10Space Ω :=
    ⟨W1p.posPart ENNReal.ofNat_ne_top (-(w : H1Space Ω)),
      W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top (Submodule.neg_mem _ w.property)⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < W1p.value (-(w : H1Space Ω)) x}
  refine ⟨wNeg, S, ?_, ?_, ?_, fun v₀ ↦ ?_⟩
  · rw [h10Value_def, show (wNeg : H1Space Ω) = W1p.posPart ENNReal.ofNat_ne_top
      (-(w : H1Space Ω)) from rfl, W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value (-(w : H1Space Ω))),
      W1p.value_neg_ae (w : H1Space Ω)] with x h1 h2
    rw [h1, h2, Pi.neg_apply, ← h10Value_def]
  · rw [h10Grad_def, show (wNeg : H1Space Ω) = W1p.posPart ENNReal.ofNat_ne_top
      (-(w : H1Space Ω)) from rfl]
    filter_upwards [W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (-(w : H1Space Ω)),
      Lp.coeFn_neg (h10Grad w)] with x h1 h2
    rw [h1, W1p.gradient_neg, ← h10Grad_def]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  · filter_upwards [W1p.value_neg_ae (w : H1Space Ω)] with x hvneg
    change 0 < W1p.value (-(w : H1Space Ω)) x ↔ h10Value w x < 0
    rw [hvneg, Pi.neg_apply, h10Value_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have h0 : ⟪Lp.const 2 (DomainMeasure Ω) v₀, h10Grad wNeg⟫_ℝ = 0 := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans (W1p0.setIntegral_inner_gradient_eq_zero hΩ_bdd wNeg v₀)
      filter_upwards [Lp.coeFn_const 2 (DomainMeasure Ω) v₀] with x hx
      rw [hx, Function.const_apply, real_inner_comm, h10Grad_def wNeg]
    rw [h10Grad_neg, inner_neg_right, h0, neg_zero]

private theorem pointwise_nonneg_est
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτLF_lt : τ * L_F < 1)
    {uP s : ℝ} (huP : 0 ≤ uP) {g gn ΔF : EuclideanSpace ℝ (Fin d)} {vn : ℝ}
    (hcase : (B s < 0 ∧ vn = -B s ∧ gn = -g) ∨ (0 ≤ B s ∧ vn = 0 ∧ gn = 0))
    (hΔF : ΔF = F (b s) - F (b 0)) :
    (τ / 2) * ‖gn‖ ^ 2 ≤ -vn * (b s - uP) + τ * -⟪g, gn⟫_ℝ - τ * -⟪ΔF, gn⟫_ℝ := by
  rcases hcase with ⟨hBs, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · have hs_neg : s < 0 := by
      by_contra hge; linarith [hsplit.B_zero ▸ hsplit.monotone_B (not_lt.mp hge)]
    have hb_nonpos : b s ≤ 0 := hsplit.b_zero ▸ hsplit.monotone_b hs_neg.le
    have hprod : |b s - b 0| * |B s - B 0| ≤ -(-B s) * (b s - uP) := by
      rw [neg_neg, hsplit.b_zero, hsplit.B_zero, sub_zero, sub_zero, abs_of_nonpos hb_nonpos,
        abs_of_neg hBs]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos huP hBs.le]
    have hg_in : -⟪g, -g⟫_ℝ = ‖-g‖ ^ 2 := by
      rw [inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, norm_neg]
    have hF_y : -⟪ΔF, -g⟫_ℝ ≤ (L_F / 2) * (|b s - b 0| * |B s - B 0|) + (1 / 2) * ‖-g‖ ^ 2 := by
      have hFb := hF.norm_comp_b_sub_sq_le s 0
      rw [← hΔF, mul_assoc] at hFb
      have hcs : -⟪ΔF, -g⟫_ℝ ≤ ‖ΔF‖ * ‖-g‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-ΔF) (-g)
      linarith [hcs, sq_nonneg (‖ΔF‖ - ‖-g‖)]
    rw [hg_in]
    nlinarith [mul_nonneg (abs_nonneg (b s - b 0)) (abs_nonneg (B s - B 0))]
  · simp

private theorem ae_integrand_nonneg_est
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {uPrev : L2Space Ω} {τ : ℝ} (hτ_pos : 0 < τ) (hτLF_lt : τ * L_F < 1)
    (huPrev : 0 ≤ᵐ[DomainMeasure Ω] uPrev) {z : ZSpace Ω}
    {wNeg : H10Space Ω} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hwNeg_val : (h10Value wNeg : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ max (-h10Value (zW z) x) 0)
    (hwNeg_grad : (h10Grad wNeg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[DomainMeasure Ω]
      S.indicator (-(h10Grad (zW z) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))))
    (hS_iff : ∀ᵐ x ∂DomainMeasure Ω, x ∈ S ↔ h10Value (zW z) x < 0)
    (hW_eq_BS : (h10Value (zW z) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ B (zS z x))
    (hU_eq_bS : (zU z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ b (zS z x))
    (ΔF₀ : L2VecSpace Ω)
    (hΔF : ∀ᵐ x ∂DomainMeasure Ω, ΔF₀ x = F (b (zS z x)) - F (b 0)) :
    (fun x ↦ (τ / 2) * ⟪h10Grad wNeg x, h10Grad wNeg x⟫_ℝ) ≤ᵐ[DomainMeasure Ω]
      fun x ↦ (⟪(zU z - uPrev) x, h10Value (-wNeg) x⟫_ℝ +
        τ * ⟪h10Grad (zW z) x, h10Grad (-wNeg) x⟫_ℝ) -
        τ * ⟪ΔF₀ x, h10Grad (-wNeg) x⟫_ℝ := by
  have hnV : (h10Value (-wNeg) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      -h10Value wNeg := by rw [h10Value_neg]; exact Lp.coeFn_neg _
  have hnG : (h10Grad (-wNeg) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[DomainMeasure Ω] -h10Grad wNeg := by rw [h10Grad_neg]; exact Lp.coeFn_neg _
  filter_upwards [huPrev, hwNeg_val, hwNeg_grad, hS_iff, hW_eq_BS, hU_eq_bS, hΔF,
    Lp.coeFn_sub (zU z) uPrev, hnV, hnG]
    with x huP hv hg hS hWB hUb hΔFx hsubU hnegV hnegG
  have ht1 : ⟪(zU z - uPrev) x, h10Value (-wNeg) x⟫_ℝ =
      -(h10Value wNeg x) * (b (zS z x) - uPrev x) := by
    rw [RCLike.inner_apply, conj_trivial, hsubU, Pi.sub_apply, hUb, hnegV, Pi.neg_apply]
  have ht2 : ⟪h10Grad (zW z) x, h10Grad (-wNeg) x⟫_ℝ = -⟪h10Grad (zW z) x, h10Grad wNeg x⟫_ℝ := by
    rw [hnegG, Pi.neg_apply, inner_neg_right]
  have ht3 : ⟪ΔF₀ x, h10Grad (-wNeg) x⟫_ℝ = -⟪ΔF₀ x, h10Grad wNeg x⟫_ℝ := by
    rw [hnegG, Pi.neg_apply, inner_neg_right]
  change (τ / 2) * ⟪h10Grad wNeg x, h10Grad wNeg x⟫_ℝ ≤
    (⟪(zU z - uPrev) x, h10Value (-wNeg) x⟫_ℝ +
      τ * ⟪h10Grad (zW z) x, h10Grad (-wNeg) x⟫_ℝ) -
      τ * ⟪ΔF₀ x, h10Grad (-wNeg) x⟫_ℝ
  rw [real_inner_self_eq_norm_sq, ht1, ht2, ht3]
  refine pointwise_nonneg_est hsplit hF hτ_pos hτLF_lt huP ?_ hΔFx
  by_cases hcond : x ∈ S
  · have hBx : B (zS z x) < 0 := hWB ▸ hS.mp hcond
    exact Or.inl ⟨hBx, by rw [hv, hWB, max_eq_left (neg_nonneg.mpr hBx.le)],
      by rw [hg, Set.indicator_of_mem hcond, Pi.neg_apply]⟩
  · have hBx : 0 ≤ B (zS z x) := hWB ▸ not_lt.mp (mt hS.mpr hcond)
    exact Or.inr ⟨hBx, by rw [hv, hWB, max_eq_right (neg_nonpos.mpr hBx)],
      by rw [hg, Set.indicator_of_notMem hcond]⟩

private theorem grad_negPart_eq_zero_of_comb_le [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {uPrev : L2Space Ω} {τ : ℝ} (hτ_pos : 0 < τ) (hτLF_lt : τ * L_F < 1)
    (huPrev : 0 ≤ᵐ[DomainMeasure Ω] uPrev) {z : ZSpace Ω}
    {wNeg : H10Space Ω} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hwNeg_val : (h10Value wNeg : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ max (-h10Value (zW z) x) 0)
    (hwNeg_grad : (h10Grad wNeg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[DomainMeasure Ω]
      S.indicator (-(h10Grad (zW z) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))))
    (hS_iff : ∀ᵐ x ∂DomainMeasure Ω, x ∈ S ↔ h10Value (zW z) x < 0)
    (hW_eq_BS : (h10Value (zW z) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ B (zS z x))
    (hU_eq_bS : (zU z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ b (zS z x))
    (ΔF₀ : L2VecSpace Ω)
    (hΔF_ae : ∀ᵐ x ∂DomainMeasure Ω, ΔF₀ x = F (b (zS z x)) - F (b 0))
    (hcomb_le : ⟪zU z - uPrev, h10Value (-wNeg)⟫_ℝ +
      τ * ⟪h10Grad (zW z), h10Grad (-wNeg)⟫_ℝ - τ * ⟪ΔF₀, h10Grad (-wNeg)⟫_ℝ ≤ 0) :
    wNeg = 0 := by
  have hi0 := (L2.integrable_inner (𝕜 := ℝ) (h10Grad wNeg) (h10Grad wNeg)).const_mul (τ / 2)
  have hi1 := L2.integrable_inner (𝕜 := ℝ) (zU z - uPrev) (h10Value (-wNeg))
  have hi2 := (L2.integrable_inner (𝕜 := ℝ) (h10Grad (zW z)) (h10Grad (-wNeg))).const_mul τ
  have hi3 := (L2.integrable_inner (𝕜 := ℝ) ΔF₀ (h10Grad (-wNeg))).const_mul τ
  have hint_mono := integral_mono_ae hi0 ((hi1.add hi2).sub hi3)
    (ae_integrand_nonneg_est hsplit hF hτ_pos hτLF_lt huPrev hwNeg_val hwNeg_grad hS_iff
      hW_eq_BS hU_eq_bS ΔF₀ hΔF_ae)
  have hd0 : (τ / 2) * ‖h10Grad wNeg‖ ^ 2 =
      ∫ x, (τ / 2) * ⟪h10Grad wNeg x, h10Grad wNeg x⟫_ℝ ∂DomainMeasure Ω := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  have hd1 := L2.inner_def (𝕜 := ℝ) (zU z - uPrev) (h10Value (-wNeg))
  have hd2 : τ * ⟪h10Grad (zW z), h10Grad (-wNeg)⟫_ℝ =
      ∫ x, τ * ⟪h10Grad (zW z) x, h10Grad (-wNeg) x⟫_ℝ ∂DomainMeasure Ω := by
    rw [L2.inner_def, ← integral_const_mul]
  have hd3 : τ * ⟪ΔF₀, h10Grad (-wNeg)⟫_ℝ =
      ∫ x, τ * ⟪ΔF₀ x, h10Grad (-wNeg) x⟫_ℝ ∂DomainMeasure Ω := by
    rw [L2.inner_def, ← integral_const_mul]
  have hsub := integral_sub (hi1.add hi2) hi3
  have hadd := integral_add hi1 hi2
  simp only [Pi.sub_apply, Pi.add_apply] at hint_mono hsub hadd
  have hgrad_le : (τ / 2) * ‖h10Grad wNeg‖ ^ 2 ≤ 0 := by
    linarith [hint_mono, hd0, hd1, hd2, hd3, hsub, hadd, hcomb_le]
  exact eq_zero_of_h10Grad_eq_zero hΩ_bdd
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))))

/-- **Nonnegativity of time-discrete weak solutions**:
if $u_{n-1} \ge 0$ a.e. and $\langle f, \varphi \rangle \ge 0$ for every a.e. nonnegative
$\varphi \in H^1_0(\Omega)$, then any weak solution $z_n = (s_n, u_n, w_n) \in \mathcal{Z}$ of
the time-discrete system for $\tau \in (0, L_F^{-1})$ satisfies $s_n \ge 0$, $u_n \ge 0$, and
$w_n \ge 0$ a.e. in $\Omega$. -/
theorem ae_nonneg_of_isTimeDiscreteWeakSolution [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ} (hF : IsAdvectionFlux ω Φ b B F L_F)
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ : ℝ} (hτ : τ ∈ Ioo 0 L_F⁻¹)
    (huPrev : 0 ≤ᵐ[DomainMeasure Ω] uPrev)
    (hf : ∀ φ : H10Space Ω, (∀ᵐ x ∂DomainMeasure Ω, 0 ≤ h10Value φ x) → 0 ≤ f φ)
    {z : ZSpace Ω} (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z) :
    (0 ≤ᵐ[DomainMeasure Ω] zS z) ∧ (0 ≤ᵐ[DomainMeasure Ω] zU z) ∧
      (0 ≤ᵐ[DomainMeasure Ω] h10Value (zW z)) := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  have hτ_pos : 0 < τ := hτ.1
  have hτLF_lt : τ * L_F < 1 :=
    (mul_lt_mul_of_pos_right hτ.2 hF.L_F_pos).trans_eq (inv_mul_cancel₀ hF.L_F_pos.ne')
  obtain ⟨wNeg, S, hwNeg_val, hwNeg_grad, hS_iff, hconst_orth⟩ := exists_negPart_h10 hΩ_bdd (zW z)
  have hf_nonpos : f (-wNeg) ≤ 0 := by
    rw [map_neg, neg_nonpos]; exact hf wNeg (hwNeg_val.mono fun _ hx ↦ hx.symm ▸ le_max_right _ _)
  let F0Lp : L2VecSpace Ω := Lp.const 2 (DomainMeasure Ω) (F (b 0))
  have hF0_orth : ⟪F0Lp, h10Grad (-wNeg)⟫_ℝ = 0 := hconst_orth (F (b 0))
  let Fz : L2VecSpace Ω := liftL2Vec (fun r ↦ F (b r)) (zS z)
  let ΔF₀ : L2VecSpace Ω := Fz - F0Lp
  have hfa := (isTimeDiscreteWeakSolution_iff_isFrozenAdvectionSolution b B F f uPrev τ z).mp hz
  have hvar := hfa.first_eq_mul_tau hτ_pos.ne' (-wNeg)
  have hF_sub : ⟪Fz, h10Grad (-wNeg)⟫_ℝ - ⟪F0Lp, h10Grad (-wNeg)⟫_ℝ =
      ⟪ΔF₀, h10Grad (-wNeg)⟫_ℝ := (inner_sub_left _ _ _).symm
  have hcomb_le : ⟪zU z - uPrev, h10Value (-wNeg)⟫_ℝ +
      τ * ⟪h10Grad (zW z), h10Grad (-wNeg)⟫_ℝ - τ * ⟪ΔF₀, h10Grad (-wNeg)⟫_ℝ ≤ 0 := by
    have hτF : τ * ⟪Fz, h10Grad (-wNeg)⟫_ℝ = τ * ⟪ΔF₀, h10Grad (-wNeg)⟫_ℝ :=
      congrArg (τ * ·) (by linarith [hF_sub, hF0_orth])
    linarith [hvar, hτF, mul_nonpos_of_nonneg_of_nonpos hτ_pos.le hf_nonpos]
  have hW_eq_BS : (h10Value (zW z) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ B (zS z x) :=
    hz.zW_value_eq ▸ coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero _
  have hU_eq_bS : (zU z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ b (zS z x) :=
    hz.zU_eq ▸ coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero _
  have hΔF_ae : ∀ᵐ x ∂DomainMeasure Ω, ΔF₀ x = F (b (zS z x)) - F (b 0) := by
    filter_upwards [Lp.coeFn_sub Fz F0Lp,
      coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd (hF.lipschitzWith_comp_b hsplit) (zS z),
      Lp.coeFn_const 2 (DomainMeasure Ω) (F (b 0))] with x hsub hFx hF0
    rw [hsub, Pi.sub_apply, hFx, hF0, Function.const_apply]
  have hwNeg0 : wNeg = 0 := grad_negPart_eq_zero_of_comb_le hΩ_bdd hsplit hF hτ_pos hτLF_lt
    huPrev hwNeg_val hwNeg_grad hS_iff hW_eq_BS hU_eq_bS ΔF₀ hΔF_ae hcomb_le
  have hw_nonneg : 0 ≤ᵐ[DomainMeasure Ω] h10Value (zW z) := by
    have h0 : (h10Value wNeg : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω] 0 := by
      rw [hwNeg0, h10Value_zero]; exact Lp.coeFn_zero ℝ 2 (DomainMeasure Ω)
    filter_upwards [hwNeg_val, h0] with x hx1 hx0
    have hm : max (-h10Value (zW z) x) 0 ≤ 0 := by rw [← hx1, hx0]; rfl
    linarith [le_max_left (-h10Value (zW z) x) 0]
  have hW_meas : Measurable (h10Value (zW z) : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (Lp.stronglyMeasurable (h10Value (zW z))).measurable
  let gZero : EuclideanSpace ℝ (Fin d) → ℝ :=
    {x | h10Value (zW z) x = 0}.indicator (fun x ↦ (zU z - uPrev) x)
  have hgZero_int : Integrable gZero (DomainMeasure Ω) :=
    ((Lp.memLp (zU z - uPrev)).integrable one_le_two).indicator
      (hW_meas (measurableSet_singleton 0))
  have hgZero_nonneg : 0 ≤ᵐ[DomainMeasure Ω] gZero := by
    refine ae_nonneg_of_integral_contDiff_nonneg hgZero_int fun φ hφ_nonneg ↦ ?_
    obtain ⟨Mφ, hMφ, hφM, hgradφM⟩ :=
      (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
    let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      φ x * |(zU z - uPrev) x| +
        τ * ‖(h10Grad (zW z) - ΔF₀) x‖ * ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ +
        (τ * L_F / 2) * (φ x * |zU z x|)
    have hG_int : Integrable G (DomainMeasure Ω) := by
      have h1 : Integrable (fun x ↦ φ x * |(zU z - uPrev) x|) (DomainMeasure Ω) :=
        (((Lp.memLp (zU z - uPrev)).integrable one_le_two).norm.const_mul Mφ).mono'
          (φ.continuous.aestronglyMeasurable.mul
            (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)))
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_abs]
            exact mul_le_mul_of_nonneg_right (hφM x) (abs_nonneg _))
      have hgradφ_meas :
          AEStronglyMeasurable (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) (DomainMeasure Ω) :=
        (Lp.aestronglyMeasurable _).congr (gradientTestFunctionLp_apply_ae 2 φ)
      have h2 : Integrable (fun x ↦ τ * ‖(h10Grad (zW z) - ΔF₀) x‖ *
          ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖) (DomainMeasure Ω) :=
        ((((Lp.memLp (h10Grad (zW z) - ΔF₀)).integrable one_le_two).norm).const_mul
            (τ * Mφ)).mono'
          ((aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable _).norm).mul hgradφ_meas.norm)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hτ_pos.le,
              abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
            nlinarith [mul_nonneg hτ_pos.le (norm_nonneg ((h10Grad (zW z) - ΔF₀) x)), hgradφM x])
      have h3 : Integrable (fun x ↦ (τ * L_F / 2) * (φ x * |zU z x|)) (DomainMeasure Ω) := by
        have hLF := hF.L_F_pos
        refine ((((Lp.memLp (zU z)).integrable one_le_two).norm).const_mul
            ((τ * L_F / 2) * Mφ)).mono'
          (aestronglyMeasurable_const.mul (φ.continuous.aestronglyMeasurable.mul
            (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))))
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
              abs_of_nonneg (by positivity), abs_of_nonneg (hφ_nonneg x)]
            have h0 : 0 ≤ (τ * L_F / 2) * |zU z x| := by positivity
            nlinarith only [le_of_abs_le (hφM x), h0])
      exact (h1.add h2).add h3
    have hG_nonneg : ∀ x, 0 ≤ G x := fun x ↦ by
      have := hφ_nonneg x; have := hF.L_F_pos; positivity
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hδ_pos (k : ℕ) : 0 < δ k := by positivity
    let E : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ {y | 0 < h10Value (zW z) y ∧ h10Value (zW z) y ≤ δ k}
    have hE_meas (k : ℕ) : MeasurableSet (E k) :=
      (measurableSet_lt measurable_const hW_meas).inter (measurableSet_le hW_meas measurable_const)
    have hstep_le (k : ℕ) :
        0 ≤ (∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * gZero x ∂DomainMeasure Ω) +
          ∫ x, (E k).indicator G x ∂DomainMeasure Ω := by
      obtain ⟨ψ, hψ_val, hψ_grad⟩ := exists_trunc_test_h10 (zW z) φ (hδ_pos k)
      have hf_ψ : 0 ≤ f ψ := hf ψ (hψ_val.mono fun x hψx ↦ by
        rw [hψx]; exact mul_nonneg (sub_nonneg.mpr ((div_le_one (hδ_pos k)).mpr (min_le_right _ _)))
          (hφ_nonneg x))
      have hvar_ψ := hfa.first_eq_mul_tau hτ_pos.ne' ψ
      have hF0_ψ : ⟪F0Lp, h10Grad ψ⟫_ℝ = 0 := by
        rw [L2.inner_def]; refine (integral_congr_ae ?_).trans
          (W1p0.setIntegral_inner_gradient_eq_zero hΩ_bdd ψ (F (b 0)))
        filter_upwards [Lp.coeFn_const 2 (DomainMeasure Ω) (F (b 0))] with x hx
        rw [hx, Function.const_apply, real_inner_comm, h10Grad_def ψ]
      have hcomb_nonneg : 0 ≤ ⟪zU z - uPrev, h10Value ψ⟫_ℝ +
          τ * ⟪h10Grad (zW z) - ΔF₀, h10Grad ψ⟫_ℝ := by
        have hinner_Δ : ⟪h10Grad (zW z) - ΔF₀, h10Grad ψ⟫_ℝ =
            ⟪h10Grad (zW z), h10Grad ψ⟫_ℝ - (⟪Fz, h10Grad ψ⟫_ℝ - ⟪F0Lp, h10Grad ψ⟫_ℝ) := by
          rw [inner_sub_left, inner_sub_left]
        dsimp only [Fz] at hinner_Δ; rw [hinner_Δ, hF0_ψ, sub_zero, mul_sub]
        linarith only [hvar_ψ, mul_nonneg hτ_pos.le hf_ψ]
      have hi1 := L2.integrable_inner (𝕜 := ℝ) (zU z - uPrev) (h10Value ψ)
      have hi2 := (L2.integrable_inner (𝕜 := ℝ) (h10Grad (zW z) - ΔF₀) (h10Grad ψ)).const_mul τ
      have hcomb_int : ⟪zU z - uPrev, h10Value ψ⟫_ℝ +
          τ * ⟪h10Grad (zW z) - ΔF₀, h10Grad ψ⟫_ℝ =
          ∫ x, (⟪(zU z - uPrev) x, h10Value ψ x⟫_ℝ +
            τ * ⟪(h10Grad (zW z) - ΔF₀) x, h10Grad ψ x⟫_ℝ) ∂DomainMeasure Ω := by
        rw [L2.inner_def, L2.inner_def, ← integral_const_mul, ← integral_add hi1 hi2]
      have hgrad_lvl : ∀ᵐ x ∂DomainMeasure Ω, h10Value (zW z) x = 0 → h10Grad (zW z) x = 0 := by
        filter_upwards [W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top
          (zW z : H1Space Ω) 0] with x hx h0
        rw [h10Grad_def]; exact hx (by simpa [h10Value_def] using h0)
      have h1_int_φg : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * gZero x)
          (DomainMeasure Ω) :=
        (hgZero_int.norm.const_mul Mφ).mono'
          (φ.continuous.aestronglyMeasurable.mul hgZero_int.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hφM x) (abs_nonneg _))
      have h2_int_ind := hG_int.indicator (hE_meas k)
      have hae_le : (fun x ↦ ⟪(zU z - uPrev) x, h10Value ψ x⟫_ℝ +
            τ * ⟪(h10Grad (zW z) - ΔF₀) x, h10Grad ψ x⟫_ℝ) ≤ᵐ[DomainMeasure Ω]
          fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * gZero x + (E k).indicator G x := by
        filter_upwards [hw_nonneg, hψ_val, hψ_grad, hgrad_lvl, hW_eq_BS, hU_eq_bS, hΔF_ae,
          Lp.coeFn_sub (h10Grad (zW z)) ΔF₀] with x hwx hψvx hψgx hgl hWB hUb hΔFx hsubG
        change 0 ≤ h10Value (zW z) x at hwx
        have hΔF_bound : ‖ΔF₀ x‖ ^ 2 ≤ L_F * |zU z x| * h10Value (zW z) x := by
          have hFb := hF.norm_comp_b_sub_sq_le (zS z x) 0
          rw [← hΔFx, hsplit.b_zero, hsplit.B_zero, sub_zero, sub_zero, ← hUb, ← hWB,
            abs_of_nonneg hwx] at hFb; linarith only [hFb]
        by_cases hw0 : h10Value (zW z) x = 0
        · have hΔ0 : ΔF₀ x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
            (le_antisymm (by simpa [hw0] using hΔF_bound) (sq_nonneg _)))
          have hsubG0 : (h10Grad (zW z) - ΔF₀) x = 0 := by
            rw [hsubG, Pi.sub_apply, hgl hw0, hΔ0, sub_zero]
          have hval0 : min (h10Value (zW z) x) (δ k) = 0 := by rw [hw0]; simp [(hδ_pos k).le]
          rw [hψvx, hval0, zero_div, sub_zero, one_mul, hsubG0, inner_zero_left, mul_zero,
            add_zero, RCLike.inner_apply, conj_trivial,
            Set.indicator_of_notMem (show x ∉ E k by simp [E, hw0]), add_zero]
          simp [gZero, hw0, mul_comm]
        · have hw_pos : 0 < h10Value (zW z) x := lt_of_le_of_ne hwx (Ne.symm hw0)
          rw [show gZero x = 0 by simp [gZero, hw0], mul_zero, zero_add]
          by_cases hw_le : h10Value (zW z) x ≤ δ k
          · rw [Set.indicator_of_mem (show x ∈ E k from ⟨hw_pos, hw_le⟩)]
            have hmin : min (h10Value (zW z) x) (δ k) = h10Value (zW z) x := min_eq_left hw_le
            have h1_nn : 0 ≤ 1 - h10Value (zW z) x / δ k :=
              sub_nonneg.mpr ((div_le_one (hδ_pos k)).mpr hw_le)
            have h1_le1 : 1 - h10Value (zW z) x / δ k ≤ 1 :=
              sub_le_self _ (div_nonneg hw_pos.le (hδ_pos k).le)
            have ht1 : ⟪(zU z - uPrev) x, h10Value ψ x⟫_ℝ ≤ φ x * |(zU z - uPrev) x| := by
              rw [hψvx, hmin, RCLike.inner_apply, conj_trivial]
              calc (1 - h10Value (zW z) x / δ k) * φ x * (zU z - uPrev) x
                  ≤ (1 - h10Value (zW z) x / δ k) * φ x * |(zU z - uPrev) x| :=
                    mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg h1_nn (hφ_nonneg x))
                _ ≤ 1 * φ x * |(zU z - uPrev) x| := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h1_le1 (hφ_nonneg x)) (abs_nonneg _)
                _ = φ x * |(zU z - uPrev) x| := by ring
            have ht2 : τ * ⟪(h10Grad (zW z) - ΔF₀) x, h10Grad ψ x⟫_ℝ ≤
                τ * ‖(h10Grad (zW z) - ΔF₀) x‖ * ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ +
                  (τ * L_F / 2) * (φ x * |zU z x|) := by
              rw [hψgx, hmin, Set.indicator_of_mem hw_le, inner_sub_right, inner_smul_right,
                inner_smul_right, mul_sub]
              have ha : (1 - h10Value (zW z) x / δ k) *
                  ⟪(h10Grad (zW z) - ΔF₀) x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ ≤
                  ‖(h10Grad (zW z) - ΔF₀) x‖ * ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ :=
                (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) h1_nn).trans
                  (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1_le1)
              have hb : -(τ * ((φ x / δ k) *
                  ⟪(h10Grad (zW z) - ΔF₀) x, h10Grad (zW z) x⟫_ℝ)) ≤
                  (τ * L_F / 2) * (φ x * |zU z x|) := by
                have hsub_inn : ⟪(h10Grad (zW z) - ΔF₀) x, h10Grad (zW z) x⟫_ℝ =
                    ‖h10Grad (zW z) x‖ ^ 2 - ⟪ΔF₀ x, h10Grad (zW z) x⟫_ℝ := by
                  rw [hsubG, Pi.sub_apply, inner_sub_left, real_inner_self_eq_norm_sq]
                have hsq_ge : -(‖h10Grad (zW z) x‖ ^ 2 - ⟪ΔF₀ x, h10Grad (zW z) x⟫_ℝ) ≤
                    (1 / 2 : ℝ) * ‖ΔF₀ x‖ ^ 2 := by
                  have hc := real_inner_le_norm (ΔF₀ x) (h10Grad (zW z) x)
                  have hy := mul_le_weighted_sq_half (by norm_num : (0 : ℝ) < 1)
                    ‖ΔF₀ x‖ ‖h10Grad (zW z) x‖
                  linarith only [hc, hy, sq_nonneg ‖h10Grad (zW z) x‖]
                have hfac : 0 ≤ τ * (φ x / δ k) := by
                  have := hφ_nonneg x; have := hδ_pos k; positivity
                have h1 : -(τ * ((φ x / δ k) * ⟪(h10Grad (zW z) - ΔF₀) x, h10Grad (zW z) x⟫_ℝ)) ≤
                    (τ * L_F / 2) * (φ x * |zU z x|) * (h10Value (zW z) x / δ k) := by
                  rw [hsub_inn, show -(τ * ((φ x / δ k) *
                    (‖h10Grad (zW z) x‖ ^ 2 - ⟪ΔF₀ x, h10Grad (zW z) x⟫_ℝ))) =
                    τ * (φ x / δ k) * -(‖h10Grad (zW z) x‖ ^ 2 - ⟪ΔF₀ x, h10Grad (zW z) x⟫_ℝ)
                    by ring]
                  exact (mul_le_mul_of_nonneg_left (hsq_ge.trans
                    (mul_le_mul_of_nonneg_left hΔF_bound (by norm_num))) hfac).trans_eq (by ring)
                exact h1.trans (mul_le_of_le_one_right
                  (by have := hF.L_F_pos; have := hφ_nonneg x; positivity)
                  ((div_le_one (hδ_pos k)).mpr hw_le))
              have hτa := mul_le_mul_of_nonneg_left ha hτ_pos.le
              rw [← mul_assoc] at hτa; linarith only [hτa, hb]
            dsimp only [G]; linarith only [ht1, ht2]
          · rw [Set.indicator_of_notMem (show x ∉ E k by simp [E, hw_le])]
            have hmin : min (h10Value (zW z) x) (δ k) = δ k := min_eq_right (not_le.mp hw_le).le
            rw [hψvx, hψgx, hmin, Set.indicator_of_notMem hw_le, div_self (hδ_pos k).ne',
              sub_self, zero_mul, zero_smul, smul_zero, sub_zero, inner_zero_right,
              inner_zero_right, mul_zero, add_zero]
      have hmono := integral_mono_ae (hi1.add hi2) (h1_int_φg.add h2_int_ind) hae_le
      have haddR := integral_add h1_int_φg h2_int_ind
      simp only [Pi.add_apply] at hmono haddR
      linarith only [hcomb_nonneg, hcomb_int, hmono, haddR]
    have htend_rem : Tendsto (fun k ↦ ∫ x, (E k).indicator G x ∂DomainMeasure Ω) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ ∫ x, (E k).indicator G x ∂DomainMeasure Ω)
          atTop (𝓝 (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂DomainMeasure Ω)) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence G
          (fun k ↦ hG_int.aestronglyMeasurable.indicator (hE_meas k)) hG_int
          (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
        · by_cases hx : x ∈ E k
          · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hG_nonneg x)]
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact hG_nonneg x
        · by_cases hx_pos : 0 < h10Value (zW z) x
          · obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hx_pos
            refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩)
            have hle : δ k ≤ 1 / ((K₀ : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
            exact (Set.indicator_of_notMem
              (show x ∉ E k from fun h ↦ not_lt_of_ge h.2 (lt_of_le_of_lt hle hK₀)) G).symm
          · exact tendsto_const_nhds.congr fun k ↦
              (Set.indicator_of_notMem (show x ∉ E k from fun h ↦ hx_pos h.1) G).symm
      simpa using h0
    have ht := (tendsto_const_nhds
      (x := ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * gZero x ∂DomainMeasure Ω)).add htend_rem
    rw [add_zero] at ht; exact ge_of_tendsto ht (Eventually.of_forall hstep_le)
  have hu_nonneg : 0 ≤ᵐ[DomainMeasure Ω] zU z := by
    filter_upwards [hw_nonneg, huPrev, hgZero_nonneg, hW_eq_BS, hU_eq_bS,
      Lp.coeFn_sub (zU z) uPrev] with x hwx huPx hgZx hWB hUb hsubU
    change 0 ≤ h10Value (zW z) x at hwx; change 0 ≤ uPrev x at huPx
    change 0 ≤ gZero x at hgZx; change 0 ≤ zU z x
    by_cases hw0 : h10Value (zW z) x = 0
    · have h1 : 0 ≤ (zU z - uPrev) x := by simpa [gZero, hw0] using hgZx
      rw [hsubU, Pi.sub_apply] at h1; linarith
    · have hBs_pos : B 0 < B (zS z x) := by
        rw [hsplit.B_zero, ← hWB]; exact lt_of_le_of_ne hwx (Ne.symm hw0)
      have hs_pos : 0 < zS z x := by
        by_contra hle; exact not_lt_of_ge (hsplit.monotone_B (not_lt.mp hle)) hBs_pos
      rw [hUb]; exact hsplit.b_zero ▸ hsplit.monotone_b hs_pos.le
  have hs_nonneg : 0 ≤ᵐ[DomainMeasure Ω] zS z := by
    filter_upwards [hu_nonneg, hw_nonneg, hU_eq_bS, hW_eq_BS] with x hux hwx hUb hWB
    change 0 ≤ zU z x at hux; change 0 ≤ h10Value (zW z) x at hwx; change 0 ≤ zS z x
    exact hsplit.nonneg_of_b_nonneg_of_B_nonneg (hUb ▸ hux) (hWB ▸ hwx)
  exact ⟨hs_nonneg, hu_nonneg, hw_nonneg⟩

end Nonnegativity

/-! ### 1D Counterexample Without `IsLinearlyCoercive B` (`README.md#formalization-notes` Item 3) -/

section NonCoerciveCounterexample

/-- Bounded open interval $(-1, 1) \subseteq \mathbb{R}^1$ used for the non-coercive $B$
counterexample. -/
def counterexampleDomain : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{ x | x 0 ∈ Ioo (-1 : ℝ) 1 }, isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)⟩

theorem isBounded_counterexampleDomain :
    IsBounded (counterexampleDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]
  exact ⟨hx.1.le, hx.2.le⟩

theorem nonempty_counterexampleDomain :
    (counterexampleDomain : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
  ⟨0, by simp [counterexampleDomain]⟩

/-- Splitting function $B(s) = s$ for $s \ge 0$ and $\frac{1}{2}(-1 + (1 - s)^{-2})$ for $s < 0$,
satisfying all hypotheses of `IsSplittingPair` with $\Phi = \mathrm{id}$ and $b = \mathrm{id}$ yet
bounded below by $-1/2$. -/
noncomputable def counterexampleB (s : ℝ) : ℝ :=
  if 0 ≤ s then s else (1 / 2 : ℝ) * (-1 + ((1 - s) ^ 2)⁻¹)

private noncomputable def counterexampleBDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s then 1 else ((1 - s) ^ 3)⁻¹

private theorem counterexampleB_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    counterexampleB s = s := by simp [counterexampleB, hs]
private theorem counterexampleB_of_neg {s : ℝ} (hs : s < 0) :
    counterexampleB s = (1 / 2 : ℝ) * (-1 + ((1 - s) ^ 2)⁻¹) := by simp [counterexampleB, hs.not_ge]
private theorem counterexampleBDeriv_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    counterexampleBDeriv s = 1 := by simp [counterexampleBDeriv, hs]
private theorem counterexampleBDeriv_of_neg {s : ℝ} (hs : s < 0) :
    counterexampleBDeriv s = ((1 - s) ^ 3)⁻¹ := by simp [counterexampleBDeriv, hs.not_ge]

theorem gt_neg_half_counterexampleB (s : ℝ) : -1 / 2 < counterexampleB s := by
  unfold counterexampleB; split_ifs with hs
  · linarith
  · linarith [inv_pos.mpr (sq_pos_of_pos (by linarith : 0 < 1 - s))]

theorem not_isLinearlyCoercive_counterexampleB : ¬ IsLinearlyCoercive counterexampleB := by
  rw [isLinearlyCoercive_iff]; rintro ⟨c_B, hc_B, C_B, hC_B, hlb⟩
  let s : ℝ := -((C_B + 1) / c_B)
  have hs_neg : s < 0 := neg_lt_zero.mpr (div_pos (by linarith) hc_B)
  have hBs_nonpos : counterexampleB s ≤ 0 := by
    rw [counterexampleB_of_neg hs_neg]
    linarith [inv_le_one_of_one_le₀ (by nlinarith : 1 ≤ (1 - s) ^ 2)]
  have h1 := hlb s; rw [abs_of_neg hs_neg, abs_of_nonpos hBs_nonpos] at h1
  have hcs : c_B * -s - C_B = 1 := by dsimp [s]; field_simp; ring
  linarith [gt_neg_half_counterexampleB s]

private theorem hasDerivAt_negBranch {s : ℝ} (hs : s ≤ 0) :
    HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (-1 + ((1 - r) ^ 2)⁻¹)) (((1 - s) ^ 3)⁻¹) s := by
  have h1s_pos : 0 < 1 - s := by linarith
  have hd2 : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 2) ((2 : ℕ) * (1 - s) ^ (2 - 1) * (-1)) s :=
    ((hasDerivAt_id s).const_sub (1 : ℝ)).pow 2
  refine (((hd2.inv (pow_ne_zero 2 h1s_pos.ne')).const_add (-1)).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  have hne : 1 - s ≠ 0 := h1s_pos.ne'; field_simp; ring

private theorem hasDerivAt_counterexampleB (s : ℝ) :
    HasDerivAt counterexampleB (counterexampleBDeriv s) s := by
  have hB_le {r : ℝ} (hr : r ≤ 0) : counterexampleB r = (1 / 2 : ℝ) * (-1 + ((1 - r) ^ 2)⁻¹) := by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · simp [counterexampleB]
    · exact counterexampleB_of_neg hlt
  have hright : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt counterexampleB (counterexampleBDeriv x)
      (Ici 0) x := fun x hx ↦ by
    rw [counterexampleBDeriv_of_nonneg hx]
    exact (hasDerivAt_id x).hasDerivWithinAt.congr
      (fun _ hr ↦ counterexampleB_of_nonneg hr) (counterexampleB_of_nonneg hx)
  have hleft : ∀ x ∈ Iic (0 : ℝ), HasDerivWithinAt counterexampleB (counterexampleBDeriv x)
      (Iic 0) x := fun x hx ↦ by
    have hval : counterexampleBDeriv x = ((1 - x) ^ 3)⁻¹ := by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp [counterexampleBDeriv]
      · exact counterexampleBDeriv_of_neg hlt
    rw [hval]
    exact (hasDerivAt_negBranch hx).hasDerivWithinAt.congr (fun _ hr ↦ hB_le hr) (hB_le hx)
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · exact (hright s hs.le).hasDerivAt (Ici_mem_nhds hs)
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact (hleft 0 le_rfl).union (hright 0 le_rfl)
  · exact (hleft s hs.le).hasDerivAt (Iic_mem_nhds hs)

private theorem continuous_counterexampleBDeriv : Continuous counterexampleBDeriv := by
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), continuousOn_union_iff_of_isClosed
    isClosed_Iic isClosed_Ici]
  refine ⟨ContinuousOn.congr (f := fun r : ℝ ↦ ((1 - r) ^ 3)⁻¹) ?_ fun r hr ↦ ?_,
    (continuousOn_const (c := (1 : ℝ))).congr fun _ hr ↦ counterexampleBDeriv_of_nonneg hr⟩
  · exact ((continuous_const.sub continuous_id).pow 3).continuousOn.inv₀
      fun r hr ↦ pow_ne_zero 3 (by change 1 - r ≠ 0; linarith [mem_Iic.mp hr])
  · rcases eq_or_lt_of_le (mem_Iic.mp hr) with rfl | hlt
    · simp [counterexampleBDeriv]
    · exact counterexampleBDeriv_of_neg hlt

/-- The identity nonlinearity satisfies `IsDiffusionPhi ⊤ id`. -/
theorem isDiffusionPhi_counterexample : IsDiffusionPhi ⊤ id where
  omega_cases := Or.inr rfl
  nonneg_on := fun _ hu ↦ (mem_admissibleHalfOpen_iff.mp hu).1
  locallyLipschitz_on := fun _ _ _ ↦ ⟨1, LipschitzWith.id.lipschitzOnWith⟩
  ae_differentiable_on := Eventually.of_forall fun _ ↦ differentiableAt_id
  strictMonoOn := strictMono_id.strictMonoOn _
  map_zero := rfl
  zero_regularity := Or.inl ⟨1, one_pos, (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt⟩

/-- The splitting axioms `IsSplittingPair ⊤ id id counterexampleB` hold for
$(\omega, \Phi, b, B) = (\infty, \mathrm{id}, \mathrm{id}, \mathrm{counterexampleB})$. -/
theorem isSplittingPair_counterexample : IsSplittingPair ⊤ id id counterexampleB := by
  have hderiv_eq : deriv counterexampleB = counterexampleBDeriv :=
    funext fun s ↦ (hasDerivAt_counterexampleB s).deriv
  have hB_pos (s : ℝ) : 0 < deriv counterexampleB s := by
    rw [hderiv_eq]; unfold counterexampleBDeriv; split_ifs with hs
    · exact one_pos
    · exact inv_pos.mpr (pow_pos (by linarith) 3)
  have hB_le_one (s : ℝ) : deriv counterexampleB s ≤ 1 := by
    rw [hderiv_eq]; unfold counterexampleBDeriv; split_ifs with hs
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  exact
    { contDiff_b := contDiff_id
      contDiff_B := contDiff_one_iff_deriv.mpr
        ⟨fun s ↦ (hasDerivAt_counterexampleB s).differentiableAt,
          hderiv_eq ▸ continuous_counterexampleBDeriv⟩
      b_zero := rfl, B_zero := counterexampleB_of_nonneg le_rfl
      deriv_b_nonneg := fun _ ↦ by simp, deriv_b_le_one := fun _ ↦ by simp
      deriv_B_nonneg := fun s ↦ (hB_pos s).le, deriv_B_le_one := hB_le_one
      deriv_sum_ge_one := fun s ↦ by rw [deriv_id]; linarith [hB_pos s]
      b_le_omega := fun _ _ ↦ le_top, comp_eq_of_lt := fun _ hs _ ↦ counterexampleB_of_nonneg hs
      ge_of_eq_omega := fun s _ htop ↦ absurd htop (EReal.coe_ne_top s) }

/-- `counterexampleB` is globally strictly increasing on $\mathbb{R}$ (yet fails linear
coercivity). -/
theorem strictMono_counterexampleB : StrictMono counterexampleB :=
  strictMono_of_deriv_pos fun s ↦ by
    rw [(hasDerivAt_counterexampleB s).deriv]; unfold counterexampleBDeriv; split_ifs
    · exact one_pos
    · exact inv_pos.mpr (pow_pos (by linarith) 3)

/-- The zero flux satisfies `IsAdvectionFlux` with $L_F = 1$. -/
theorem isAdvectionFlux_counterexample :
    IsAdvectionFlux (d := 1) ⊤ id id counterexampleB 0 1 where
  L_F_pos := one_pos
  norm_sub_sq_le_on := fun _ _ _ _ ↦ by simp [mul_self_nonneg]
  norm_comp_b_sub_sq_le := fun s₁ s₂ ↦ by
    simpa using
      mul_nonneg (abs_nonneg (s₁ - s₂)) (abs_nonneg (counterexampleB s₁ - counterexampleB s₂))

/-- Zero initial data $u_0 = 0$ satisfies `IsValidInitialData` on `counterexampleDomain`. -/
theorem isValidInitialData_counterexample : IsValidInitialData counterexampleDomain ⊤ id 0 :=
  ⟨MemLp.zero, Eventually.of_forall fun _ ↦ le_rfl,
    Or.inr ⟨1, one_pos, Eventually.of_forall fun _ ↦ le_top⟩⟩

private abbrev ioo1D : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

private noncomputable def coordEquiv1D : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  { toLinearEquiv :=
      { toFun := fun x ↦ x 0, invFun := fun t ↦ WithLp.toLp 2 fun _ ↦ t
        left_inv := fun x ↦ by ext i; rw [Fin.eq_zero i]
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    norm_map' := fun x ↦ by
      change ‖x 0‖ = ‖x‖
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] }

private noncomputable def toIntervalW1p :
    H1Space counterexampleDomain →L[ℝ] W1p volume ioo1D 2 :=
  W1p.compAffineIsometryEquivL coordEquiv1D.toAffineIsometryEquiv.symm rfl

/-- Point-evaluation functional $\delta_0 \in H^{-1}(-1, 1)$ taking $w \in H^1_0(-1, 1)$ to the
value of its continuous representative at $0$. -/
noncomputable def deltaZero1D : HMinusOneSpace counterexampleDomain :=
  ((ContinuousMap.evalCLM ℝ (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)).comp
    (W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1))).comp
    (toIntervalW1p.comp (w1p0Submodule volume counterexampleDomain 2).toSubmodule.subtypeL)

/-- Distributional source $f = -10\delta_0 \in H^{-1}(-1, 1)$ for the counterexample. -/
noncomputable def counterexampleSource : HMinusOneSpace counterexampleDomain :=
  (-10 : ℝ) • deltaZero1D

private theorem rep_ge_of_ae_ge {c : ℝ} {u : W1p volume ioo1D 2}
    (hu : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), c ≤ W1p.value u t)
    (x : Icc (-1 : ℝ) 1) :
    c ≤ W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) u x := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  let rep := W1p.intervalRepresentativeL hab u
  have hae : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), c ≤ rep (projIcc (-1) 1 hab.le t) := by
    filter_upwards [hu, W1p.value_ae_eq_intervalRepresentativeL hab u] with t h1 h2
    rwa [← h2]
  by_contra hlt; replace hlt : rep x < c := not_le.mp hlt
  have hopen : IsOpen {y : Icc (-1 : ℝ) 1 | rep y < c} := isOpen_lt rep.continuous continuous_const
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x hlt
  have hx1 : -1 ≤ (x : ℝ) := x.2.1; have hx2 : (x : ℝ) ≤ 1 := x.2.2
  let a := max (-1 : ℝ) ((x : ℝ) - r / 2); let b := min (1 : ℝ) ((x : ℝ) + r / 2)
  have hab' : a < b := by
    dsimp [a, b]; rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub_ioo : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := fun t ht ↦
    ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hlt_on : ∀ t ∈ Ioo a b, rep (projIcc (-1) 1 hab.le t) < c := fun t ht ↦ by
    have ht_icc : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hsub_ioo ht)
    rw [projIcc_of_mem hab.le ht_icc]; apply hr_sub
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right (-1) ((x : ℝ) - r / 2)).trans_lt ht.1],
      by linarith [ht.2.trans_le (min_le_right 1 ((x : ℝ) + r / 2))]⟩
  have hnull : volume.restrict (Ioo (-1 : ℝ) 1) (Ioo a b) = 0 := by
    rw [ae_iff] at hae; exact measure_mono_null (fun t ht ↦ not_le.mpr (hlt_on t ht)) hae
  rw [Measure.restrict_apply isOpen_Ioo.measurableSet, Set.inter_eq_self_of_subset_left hsub_ioo,
    Real.volume_Ioo] at hnull
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab')).ne' hnull

private theorem false_of_half_interval_ode {W σ : ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : 5 ≤ c₀) (hσ_int : IntegrableOn σ (Ioo 0 1))
    (hW_ge : ∀ t ∈ Icc (0 : ℝ) 1, -1 / 2 ≤ W t) (hW1 : W 1 = 0)
    (hW_ftc : ∀ t ∈ Icc (0 : ℝ) 1,
      W t - W 0 = ∫ r in (0 : ℝ)..t, (c₀ + ∫ u in (0 : ℝ)..r, 2 * σ u))
    (hWB : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), W t = counterexampleB (σ t)) : False := by
  have h2σ_int : IntegrableOn (fun u ↦ 2 * σ u) (Ioo 0 1) := hσ_int.const_mul 2
  let G : ℝ → ℝ := fun r ↦ c₀ + ∫ u in (0 : ℝ)..r, 2 * σ u
  have hG0 : G 0 = c₀ := by simp [G]
  have hG_cont : ContinuousOn G (Icc 0 1) := continuousOn_const.add
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo h2σ_int
      (by norm_num))
  let K : Set ℝ := Icc 0 1 ∩ G ⁻¹' Iic 1
  have hK_closed : IsClosed K := hG_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hK_nonempty : K.Nonempty := by
    by_contra hne
    have hgt : ∀ r ∈ Icc (0 : ℝ) 1, 1 ≤ G r := fun r hr ↦
      le_of_lt (not_le.mp fun hle ↦ hne ⟨r, hr, hle⟩)
    have hint : (1 : ℝ) ≤ ∫ r in (0 : ℝ)..1, G r := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
        intervalIntegrable_const (hG_cont.intervalIntegrable_of_Icc (by norm_num)) hgt
      simpa [intervalIntegral.integral_const] using h
    linarith [hW_ftc 1 (by norm_num), hW1, hW_ge 0 (by norm_num)]
  let tStar : ℝ := sInf K
  have htStar_mem : tStar ∈ K :=
    (isCompact_Icc.of_isClosed_subset hK_closed inter_subset_left).sInf_mem hK_nonempty
  have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ by
    have hle1 : G tStar ≤ 1 := htStar_mem.2; rw [← h0, hG0] at hle1; linarith
  have h2t_le : ∀ t ∈ Ioo 0 tStar, 2 * t ≤ 1 + 2 * W t := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans htStar_mem.1.2⟩
    have hG_on : ∀ r ∈ Icc 0 t, 1 ≤ G r := fun r hr ↦ le_of_lt (not_le.mp fun hle ↦
      notMem_of_lt_csInf (hr.2.trans_lt ht.2) ⟨0, fun _ hx ↦ hx.1.1⟩
        ⟨⟨hr.1, hr.2.trans ht_icc.2⟩, hle⟩)
    have hint : t ≤ ∫ r in (0 : ℝ)..t, G r := by
      have h := intervalIntegral.integral_mono_on (μ := volume) ht.1.le intervalIntegrable_const
        ((hG_cont.mono (Icc_subset_Icc_right ht_icc.2)).intervalIntegrable_of_Icc ht.1.le) hG_on
      simpa [intervalIntegral.integral_const] using h
    linarith [hW_ftc t ht_icc, hW_ge 0 (by norm_num)]
  have hσ_lb : ∀ᵐ t ∂volume.restrict (Ioc 0 tStar),
      -Real.sqrt 2 * t ^ (-1 / 2 : ℝ) ≤ 2 * σ t := by
    have hWB_sub := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htStar_mem.1.2) hWB
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [hWB_sub, ae_restrict_mem measurableSet_Ioo] with t hBt ht
    have h2t := h2t_le t ht
    rcases le_or_gt 0 (σ t) with hσ | hσ
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg 2))
        (Real.rpow_nonneg ht.1.le _)).trans (by linarith)
    · rw [hBt, counterexampleB_of_neg hσ] at h2t
      have hinv : 2 * t ≤ ((1 - σ t) ^ 2)⁻¹ := by linarith
      have hsq_le : (1 - σ t) ^ 2 ≤ (2 * t)⁻¹ :=
        (le_inv_comm₀ (mul_pos zero_lt_two ht.1) (sq_pos_of_pos (by linarith))).mp hinv
      have hrpow_sq : (Real.sqrt 2 * t ^ (-1 / 2 : ℝ)) ^ 2 = 2 * t⁻¹ := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul ht.1.le]; norm_num; exact Real.rpow_neg_one t
      have h4sq : (2 * (1 - σ t)) ^ 2 ≤ (Real.sqrt 2 * t ^ (-1 / 2 : ℝ)) ^ 2 := by
        rw [hrpow_sq]
        calc (2 * (1 - σ t)) ^ 2 = 4 * (1 - σ t) ^ 2 := by ring
          _ ≤ 4 * (2 * t)⁻¹ := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
          _ = 2 * t⁻¹ := by field_simp; ring
      have hle_lin := le_of_sq_le_sq h4sq (mul_nonneg (Real.sqrt_nonneg 2)
        (Real.rpow_nonneg ht.1.le _))
      linarith
  have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ -Real.sqrt 2 * t ^ (-1 / 2 : ℝ))
      volume 0 tStar :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul (-Real.sqrt 2)
  have hint_2σ : IntervalIntegrable (fun u ↦ 2 * σ u) volume 0 tStar :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le htStar_pos.le).mpr
      (h2σ_int.mono_set (Ioo_subset_Ioo_right htStar_mem.1.2))
  have hint_le : (∫ t in (0 : ℝ)..tStar, -Real.sqrt 2 * t ^ (-1 / 2 : ℝ)) ≤
      ∫ u in (0 : ℝ)..tStar, 2 * σ u := by
    rw [intervalIntegral.integral_of_le htStar_pos.le,
      intervalIntegral.integral_of_le htStar_pos.le]
    exact integral_mono_ae hint_rpow.1 hint_2σ.1 hσ_lb
  have hrpow_val : (∫ t in (0 : ℝ)..tStar, -Real.sqrt 2 * t ^ (-1 / 2 : ℝ)) =
      -2 * Real.sqrt 2 * tStar ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num; ring
  have htStar_rpow_le : tStar ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow htStar_pos.le htStar_mem.1.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hprod_le := mul_le_mul_of_nonneg_left htStar_rpow_le
    (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
  have hGtStar_le : G tStar ≤ 1 := htStar_mem.2
  have hGtStar_eq : (∫ u in (0 : ℝ)..tStar, 2 * σ u) = G tStar - c₀ := by simp [G]
  have h2_le_sqrt2 : (2 : ℝ) ≤ Real.sqrt 2 := by linarith
  have hsq_bad : (2 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h2_le_sqrt2 2
  rw [Real.sq_sqrt (by norm_num)] at hsq_bad; norm_num at hsq_bad

/-- **Counterexample without linear coercivity of $B$**: on $\Omega = (-1, 1)$ with
$(\omega, \Phi, b, B) = (\infty, \mathrm{id}, \mathrm{id}, \mathrm{counterexampleB})$, $\bm{F} = 0$,
$u_{n-1} = 0$, $\tau = 1/2 \in (0, L_F^{-1})$, and $f = -10\delta_0 \in H^{-1}(\Omega)$, the
time-discrete weak formulation admits **no** solution in $\mathcal{Z}$. -/
theorem not_exists_isTimeDiscreteWeakSolution_counterexample :
    ¬ ∃ z : ZSpace counterexampleDomain,
      IsTimeDiscreteWeakSolution id counterexampleB 0 counterexampleSource 0 (1 / 2) z := by
  rintro ⟨z, hz⟩
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hΩ_bdd := isBounded_counterexampleDomain
  have hsplit := isSplittingPair_counterexample
  have hmp : MeasurePreserving coordEquiv1D.symm (volume.restrict (Ioo (-1 : ℝ) 1))
      (DomainMeasure counterexampleDomain) :=
    coordEquiv1D.symm.measurePreserving.restrict_preimage counterexampleDomain.isOpen.measurableSet
  let w := zW z; let w₁ := toIntervalW1p (w : H1Space counterexampleDomain)
  let rep := W1p.intervalRepresentativeL hab w₁
  let W_fn : ℝ → ℝ := fun t ↦ rep (projIcc (-1) 1 hab.le t)
  let g : ℝ → ℝ := W1p.gradient w₁
  let s₁ : ℝ → ℝ := fun t ↦ zS z (coordEquiv1D.symm t)
  have hs₁_int : IntegrableOn s₁ (Ioo (-1 : ℝ) 1) := by
    have : IsFiniteMeasure (DomainMeasure counterexampleDomain) :=
      isFiniteMeasure_domainMeasure hΩ_bdd
    exact (hmp.integrable_comp_emb coordEquiv1D.symm.toHomeomorph.measurableEmbedding).mpr
      ((Lp.memLp (zS z)).integrable one_le_two)
  have htrace0 : W1p.intervalTraceL hab w₁ = 0 :=
    W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab
      (W1p.compAffineIsometryEquivL_mem_w1p0Submodule _ rfl w.property)
  rw [W1p.intervalTraceL_apply] at htrace0
  have hW_neg1 : W_fn (-1) = 0 := by
    simpa [W_fn, projIcc_of_mem hab.le (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)] using
      congrArg Prod.fst htrace0
  have hW_pos1 : W_fn 1 = 0 := by
    simpa [W_fn, projIcc_of_mem hab.le (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)] using
      congrArg Prod.snd htrace0
  have hWB_1d : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), W_fn t = counterexampleB (s₁ t) := by
    have hW_B : (h10Value w : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[DomainMeasure counterexampleDomain]
        fun x ↦ counterexampleB (zS z x) := by
      rw [hz.zW_value_eq]
      exact coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS z)
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab w₁,
      W1p.value_compAffineIsometryEquivL_ae (p := 2) coordEquiv1D.toAffineIsometryEquiv.symm
        (U := ioo1D) (V := counterexampleDomain) rfl (w : H1Space _),
      hmp.quasiMeasurePreserving.ae hW_B] with t hrep hcomp hB
    have hcomp' : W1p.value w₁ t = W1p.value (w : H1Space counterexampleDomain)
        (coordEquiv1D.symm t) := hcomp
    rw [show W_fn t = rep (projIcc (-1) 1 hab.le t) from rfl, ← hrep, hcomp', ← h10Value_def, hB]
  have hW_ge : ∀ t ∈ Icc (-1 : ℝ) 1, -1 / 2 ≤ W_fn t := fun t ht ↦ by
    have hae_ge : ∀ᵐ r ∂volume.restrict (Ioo (-1 : ℝ) 1), -1 / 2 ≤ W1p.value w₁ r := by
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab w₁, hWB_1d] with r h1 h2
      rw [h1, show rep (projIcc (-1) 1 hab.le r) = W_fn r from rfl, h2]
      exact (gt_neg_half_counterexampleB _).le
    simpa [W_fn, projIcc_of_mem hab.le ht] using rep_ge_of_ae_ge hae_ge ⟨t, ht⟩
  have hF0_zero : liftL2Vec (Ω := counterexampleDomain)
      (fun r : ℝ ↦ (0 : ℝ → EuclideanSpace ℝ (Fin 1)) (id r)) (zS z) = 0 := by
    change liftL2Vec (Ω := counterexampleDomain)
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (zS z) = 0
    ext1; filter_upwards [coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd (LipschitzWith.const 0) (zS z),
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 (DomainMeasure counterexampleDomain)]
      with x h1 h2
    rw [h1, h2, Pi.zero_apply]
  let P : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, 2 * s₁ u
  let J : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun _ ↦ (10 : ℝ)
  have h2s₁_int : IntegrableOn (fun t ↦ 2 * s₁ t) (Ioo (-1 : ℝ) 1) := hs₁_int.const_mul 2
  have hP_wd : HasWeakLineDerivOn volume ioo1D P (fun t ↦ 2 * s₁ t) 1 :=
    hasWeakLineDerivOn_intervalIntegral h2s₁_int.locallyIntegrableOn
      (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
  have hg_loc : LocallyIntegrableOn g (Ioo (-1 : ℝ) 1) := W1p.locallyIntegrableOn_gradient w₁
  have hJ_loc : LocallyIntegrableOn J (Ioo (-1 : ℝ) 1) :=
    ((integrableOn_const (hs := by simp)).indicator measurableSet_Ioo).locallyIntegrableOn
  have hQ_wd : HasWeakLineDerivOn volume ioo1D (fun t ↦ g t - P t - J t) 0 1 := by
    rw [hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, (hg_loc.sub hP_wd.locallyIntegrableOn).sub hJ_loc,
      locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    let φW1p : W1p volume ioo1D 2 := W1p.ofTestFunctionₗ volume ioo1D 2 φ
    let φH1 : H1Space counterexampleDomain :=
      W1p.compAffineIsometryEquivL coordEquiv1D.toAffineIsometryEquiv rfl φW1p
    let φH10 : H10Space counterexampleDomain :=
      ⟨φH1, W1p.compAffineIsometryEquivL_mem_w1p0Submodule coordEquiv1D.toAffineIsometryEquiv rfl
        (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)⟩
    have hφH10_coe : (φH10 : H1Space counterexampleDomain) = φH1 := rfl
    have hφ_cont : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
    have hφ_rep : W1p.intervalRepresentativeL hab φW1p =
        ⟨fun t ↦ φ t.val, hφ_cont.continuous.comp continuous_subtype_val⟩ := by
      rw [W1p.intervalRepresentativeL_eq_iff]
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ,
        ae_restrict_mem measurableSet_Ioo] with t ht hm
      rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self hm)]; rfl
    have htoInt_φ : toIntervalW1p (φH10 : H1Space counterexampleDomain) = φW1p := by
      unfold toIntervalW1p
      exact W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
        coordEquiv1D.toAffineIsometryEquiv (U := counterexampleDomain) (V := ioo1D) rfl rfl φW1p
    have hf_φ : counterexampleSource φH10 = -10 * φ 0 := by
      change -10 * W1p.intervalRepresentativeL hab
        (toIntervalW1p (φH10 : H1Space counterexampleDomain)) ⟨0, by norm_num⟩ = -10 * φ 0
      rw [htoInt_φ, hφ_rep]; rfl
    have hu_φ : ⟪(1 / (1 / 2 : ℝ) : ℝ) • zU z, h10Value φH10⟫_ℝ =
        ∫ t, (φ : ℝ → ℝ) t • (2 * s₁ t) := by
      rw [L2.inner_def, ← hmp.integral_comp coordEquiv1D.symm.toHomeomorph.measurableEmbedding,
        ← setIntegral_smul_eq_integral_smul (μ := volume) φ]
      refine integral_congr_ae ?_
      have hU_id : (zU z : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[DomainMeasure counterexampleDomain]
          zS z := by
        rw [hz.zU_eq]; exact coeFn_liftL2Scalar_of_lipschitz_zero LipschitzWith.id rfl (zS z)
      filter_upwards [hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul (1 / (1 / 2 : ℝ) : ℝ) (zU z)),
        hmp.quasiMeasurePreserving.ae hU_id,
        hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae (p := 2)
          coordEquiv1D.toAffineIsometryEquiv (U := counterexampleDomain) (V := ioo1D) rfl φW1p),
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with t hsm hUid hvcomp hvφ
      rw [h10Value_def, hφH10_coe, show φH1 = W1p.compAffineIsometryEquivL
        coordEquiv1D.toAffineIsometryEquiv rfl φW1p from rfl, hvcomp,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv, coordEquiv1D.apply_symm_apply,
        hvφ, hsm, Pi.smul_apply, hUid]
      change φ t * ((1 / (1 / 2 : ℝ)) * s₁ t) = φ t * (2 * s₁ t); ring
    have hg_φ : ⟪h10Grad (zW z), h10Grad φH10⟫_ℝ = ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t := by
      rw [L2.inner_def, ← hmp.integral_comp coordEquiv1D.symm.toHomeomorph.measurableEmbedding,
        ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ 1]
      refine integral_congr_ae ?_
      have hgφ_ae : (W1p.gradient φW1p : ℝ → ℝ) =ᵐ[volume.restrict ioo1D]
          gradient (φ : ℝ → ℝ) := by
        rw [show φW1p = W1p.ofTestFunctionₗ volume ioo1D 2 φ from rfl, W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae 2 φ
      filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae (p := 2)
          coordEquiv1D.toAffineIsometryEquiv.symm (U := ioo1D) (V := counterexampleDomain) rfl
          (w : H1Space counterexampleDomain),
        hmp.quasiMeasurePreserving.ae (W1p.gradient_compAffineIsometryEquivL_ae (p := 2)
          coordEquiv1D.toAffineIsometryEquiv (U := counterexampleDomain) (V := ioo1D) rfl φW1p),
        hgφ_ae] with t hgw hgφcomp hgφ
      rw [h10Grad_def, h10Grad_def, hφH10_coe, show φH1 = W1p.compAffineIsometryEquivL
        coordEquiv1D.toAffineIsometryEquiv rfl φW1p from rfl, hgφcomp]
      change ⟪W1p.gradient (w : H1Space counterexampleDomain) (coordEquiv1D.symm t),
        coordEquiv1D.symm (W1p.gradient φW1p (coordEquiv1D.toAffineIsometryEquiv
          (coordEquiv1D.symm t)))⟫_ℝ = _
      rw [LinearIsometryEquiv.coe_toAffineIsometryEquiv, coordEquiv1D.apply_symm_apply, hgφ,
        gradient_eq_deriv', ← coordEquiv1D.inner_map_map, coordEquiv1D.apply_symm_apply,
        show coordEquiv1D (W1p.gradient (w : H1Space counterexampleDomain)
          (coordEquiv1D.symm t)) = g t from hgw.symm]
      have hld : lineDeriv ℝ (φ : ℝ → ℝ) t 1 = deriv (φ : ℝ → ℝ) t := by simp
      rw [hld]; simp
    have hJ_φ : ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • J t = -10 * φ 0 := by
      have h1_zero : (φ : ℝ → ℝ) 1 = 0 := image_eq_zero_of_notMem_tsupport
        fun h1 ↦ (lt_irrefl (1 : ℝ)) (φ.tsupport_subset h1).2
      have hcongr : (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • J t) =
          (Ioo (0 : ℝ) 1).indicator (fun t ↦ 10 * deriv (φ : ℝ → ℝ) t) := by
        ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [J, ht, mul_comm]
      rw [hcongr, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (hφ_cont.differentiable one_ne_zero) x)
          ((hφ_cont.continuous_deriv le_rfl).intervalIntegrable 0 1), h1_zero]
      ring
    obtain ⟨hz1, _, _⟩ := (isTimeDiscreteWeakSolution_iff _ _ _ _ _ _ _).mp hz
    have hvar := hz1 φH10
    rw [sub_zero, hF0_zero, inner_zero_left, zero_add] at hvar
    have hP_ibp := hP_wd.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hint_g : Integrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t) volume :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hg_loc φ 1
    have hint_P : Integrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • P t) volume :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hP_wd.locallyIntegrableOn φ 1
    have hint_J : Integrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • J t) volume :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hJ_loc φ 1
    have hint_split : ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • (g t - P t - J t) =
        ((∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t) - ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • P t) -
          ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • J t := by
      have h12 := integral_sub hint_g hint_P
      have h123 := integral_sub (show Integrable (fun t ↦
        lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t - lineDeriv ℝ (φ : ℝ → ℝ) t 1 • P t) volume from
        hint_g.sub hint_P) hint_J
      calc ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • (g t - P t - J t)
          = ∫ t, (lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t - lineDeriv ℝ (φ : ℝ → ℝ) t 1 • P t) -
              lineDeriv ℝ (φ : ℝ → ℝ) t 1 • J t := by
            congr 1; ext t; simp [smul_eq_mul]; ring
        _ = _ := by rw [h123, h12]
    rw [hint_split, hP_ibp, hJ_φ]
    simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero]
    linarith [hvar, hu_φ, hg_φ, hf_φ]
  obtain ⟨c, hc⟩ := hQ_wd.exists_ae_eq_const
  have hg_ae : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), g t = c + P t + J t := by
    filter_upwards [hc] with t ht; linarith
  have hW_ftc_all : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1,
      W_fn b - W_fn a = ∫ r in a..b, g r := fun a ha b hb ↦ by
    simpa [W_fn, projIcc_of_mem hab.le ha, projIcc_of_mem hab.le hb] using
      (W1p.integral_gradient_eq_intervalRepresentativeL_sub hab w₁ ⟨a, ha⟩ ⟨b, hb⟩).symm
  rcases le_or_gt (-5 : ℝ) c with hc_ge | hc_lt
  · refine false_of_half_interval_ode (c₀ := c + 10) (by linarith)
      (hs₁_int.mono_set (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)))
      (fun t ht ↦ hW_ge t ⟨by linarith [ht.1], ht.2⟩) hW_pos1 (fun t ht ↦ ?_)
      (ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)) hWB_1d)
    rw [hW_ftc_all 0 (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) t ⟨by linarith [ht.1], ht.2⟩]
    refine intervalIntegral.integral_congr_ae ?_
    have hg_pos := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)) hg_ae
    rw [ae_restrict_iff' measurableSet_Ioo] at hg_pos
    have hne_ae : ∀ᵐ r : ℝ ∂volume, r ≠ t := ae_iff.mpr (by simp)
    filter_upwards [hg_pos, hne_ae] with r hr hne ht_mem
    rw [uIoc_of_le ht.1] at ht_mem
    have hr_ioo : r ∈ Ioo (0 : ℝ) 1 := ⟨ht_mem.1, (lt_of_le_of_ne ht_mem.2 hne).trans_le ht.2⟩
    rw [hr hr_ioo]; simp [P, J, Set.indicator_of_mem hr_ioo]; ring
  · have hpre : Neg.neg ⁻¹' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 := by
      ext x; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    have hmp_neg : MeasurePreserving Neg.neg (volume.restrict (Ioo (0 : ℝ) 1))
        (volume.restrict (Ioo (-1 : ℝ) 0)) :=
      hpre ▸ (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Ioo
    refine false_of_half_interval_ode (W := fun t ↦ W_fn (-t)) (σ := fun t ↦ s₁ (-t))
      (c₀ := -c) (by linarith) ?_
      (fun t ht ↦ hW_ge (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simpa using hW_neg1)
      (fun t ht ↦ ?_)
      (hmp_neg.quasiMeasurePreserving.ae
        (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo_right (by norm_num : (0 : ℝ) ≤ 1)) hWB_1d))
    · exact (hmp_neg.integrable_comp_emb (Homeomorph.neg ℝ).measurableEmbedding).mpr
        (hs₁_int.mono_set (Ioo_subset_Ioo_right (by norm_num : (0 : ℝ) ≤ 1)))
    · have h1 := hW_ftc_all (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ 0
        (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
      have h2 : W_fn (-t) - W_fn 0 = -(∫ r in (-t)..0, g r) := by linarith
      have hcomp_g : (∫ r in (0 : ℝ)..t, g (-r)) = ∫ r in (-t)..0, g r := by simp
      rw [neg_zero, h2, ← hcomp_g, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      have hg_neg := ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right (by norm_num : (0 : ℝ) ≤ 1)) hg_ae
      have hneg_ae := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_Ioo).mp hg_neg)
      have hne_ae : ∀ᵐ r : ℝ ∂volume, r ≠ t := ae_iff.mpr (by simp)
      filter_upwards [hneg_ae, hne_ae] with r hr hne ht_mem
      rw [uIoc_of_le ht.1] at ht_mem
      have hr_neg : -r ∈ Ioo (-1 : ℝ) 0 :=
        ⟨by linarith [(lt_of_le_of_ne ht_mem.2 hne).trans_le ht.2], neg_lt_zero.mpr ht_mem.1⟩
      have hP_neg : P (-r) = -∫ u in (0 : ℝ)..r, 2 * s₁ (-u) := by
        dsimp [P]
        have hcomp_s : (∫ u in (0 : ℝ)..r, 2 * s₁ (-u)) = ∫ u in (-r)..0, 2 * s₁ u := by simp
        rw [hcomp_s, intervalIntegral.integral_symm]
      rw [hr hr_neg, hP_neg]
      have hnot : -r ∉ Ioo (0 : ℝ) 1 := fun hm ↦ (lt_irrefl (0 : ℝ)) (hm.1.trans hr_neg.2)
      simp [J, Set.indicator_of_notMem hnot]; ring

end NonCoerciveCounterexample

end Papers.arxiv_2508_07420
