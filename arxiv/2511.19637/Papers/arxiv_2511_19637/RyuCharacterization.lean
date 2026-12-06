module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Anton Åkerman, Pontus Giselsson,
   "Extending Douglas-Rachford Splitting for Convex Optimization", arXiv:2511.19637 (v2),
   https://arxiv.org/abs/2511.19637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19637.Foundations
public import PaperLib.Optimization.QuasiFejer.Averaged
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.Abel
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Ryu's Fixed-Point Encoding Characterization and Monotone Convergence Uniqueness

Formalization under standard Lean axioms of Ryu's two characterization theorems
(reproduced as the foundational characterization results in Section 3 of Max Nilsson, Anton Åkerman,
and Pontus Giselsson, "Extending Douglas-Rachford Splitting for Convex Optimization",
`arXiv:2511.19637v2`):

1. **Unconditional convergence region over $\mathcal{A} \times \mathcal{A}$**:
   on any real Hilbert space $\mathcal{H}$ with $\dim \mathcal{H} \ge 2$, the extended
   Douglas–Rachford splitting algorithm converges unconditionally over $\mathcal{A} \times
   \mathcal{A}$ if and only if $\alpha = \beta$ and $\theta \in (0, 2)$, i.e.
   $S(\mathcal{A} \times \mathcal{A}) = \mathbb{R}_{++}\{(1, 1)\} \times (0, 2)$.
   - **Sufficiency** ($\alpha = \beta$, $\theta \in (0, 2)$): the state map `edrStep A B α α θ`
     is $(\theta / 2)$-averaged as a convex combination of $\mathrm{Id}$ and the Peaceman–Rachford
     composition of reflected resolvents (`isAveraged_edrStep_of_eq`), whose
     Krasnosel'ski\v{\i}--Mann sequence converges weakly to a fixed point $z^\star$ while
     $x_2^k - x_1^k \to 0$ strongly; weak-strong demiclosedness of the skew-perturbed saddle
     operator $A \times B^{-1} + \begin{pmatrix} 0 & I \\ -I & 0 \end{pmatrix}$ then forces
     $x_1^k \rightharpoonup J_{\alpha A}(z^\star)$ and $x_2^k \rightharpoonup J_{\alpha A}(z^\star)$
     weakly in arbitrary (possibly infinite-dimensional) Hilbert spaces.
   - **Necessity** ($\dim \mathcal{H} \ge 2$): testing $(0, \partial\iota_{\{0\}})$ forces
     $\theta \in (0, 2)$, and testing a pair of two-dimensional skew-adjoint rotations $S_{t_1},
     S_{t_2}$ with $t_1 = \alpha^{-1}$, $t_2 = -\beta^{-1}$ produces exponential norm blowup
     $\|z^k\|^2 = (1 + \theta^2 (\beta/\alpha - 1)^2 / 4)^k \to \infty$ whenever $\alpha \ne \beta$.
2. **Characterization of frugal, no-lifting resolvent-splitting methods**: modeling causal
two-resolvent single-state schemes
   explicitly via `FrugalNoLiftingResolventScheme`, a scheme satisfies the fixed-point encoding
   property over $\partial\mathcal{F} \times \partial\mathcal{F}$ (or $\mathcal{A} \times
   \mathcal{A}$) on any nontrivial real Hilbert space if and only if, up to invertible scalar state
   rescaling, it coincides with the extended Douglas–Rachford iteration (`IsEquivalentToEDR`).

## Main declarations

- **Douglas–Rachford reduction and convergence over $\mathcal{A} \times \mathcal{A}$**:
  `edrStep_apply_eq_dr`, `isAveraged_edrStep_of_eq`, `edrZSeq_eq_krasnoselskiiMann`,
  `edr_tendstoWeakTriple_of_eq`,
  `mem_uncondConvRegion_maximalMonotone_of_mem_ryu`,
  `exists_orthonormal_pair_of_two_le_rank`, `two_le_rank_of_two_le_finrank`,
  `convergesUnconditionally_maximalMonotone_iff`,
  `uncondConvRegion_maximalMonotone_eq_ryuMonotoneRegion`,
  `convergesUnconditionally_maximalMonotone_iff_of_finrank`,
  `uncondConvRegion_maximalMonotone_eq_ryuMonotoneRegion_of_finrank`.
- **Canonical subdifferential test family**: `inGamma0_halfNormSq`,
  `mem_subdifferential_halfNormSq_iff`, `resolvent_subdifferential_halfNormSq`,
  `inGamma0_inner`, `mem_subdifferential_inner_iff`,
  `resolvent_subdifferential_inner`, `mem_subdifferential_charIndicator_singleton_iff`,
  `resolvent_subdifferential_charIndicator_singleton`.
- **Frugal, no-lifting resolvent schemes and characterization**:
  `FrugalNoLiftingResolventScheme`, `schemeX1`, `schemeX2`, `schemeStep`, `edrScheme`,
  `SatisfiesFixedPointEncoding`, `IsNormalizedEDR`, `IsEquivalentToEDR`,
  `schemeX1_eq_schemeX2_and_mem_zeroSet_of_mem_fixedPoints`,
  `schemeX1_mem_argminSet_of_mem_fixedPoints`,
  `frugalNoLifting_fixedPointEncoding_tfae`,
  `satisfiesFixedPointEncoding_subdifferential_iff_isEquivalentToEDR`,
  `satisfiesFixedPointEncoding_maximalMonotone_iff_isEquivalentToEDR`,
  `satisfiesFixedPointEncoding_subdifferential_iff_isNormalizedEDR`,
  `satisfiesFixedPointEncoding_swapped_iff_isEquivalentToEDR`.
- **Non-vacuity and sharpness witnesses**:
  `exists_nontrivial_frugalNoLifting_fixedPointEncoding`,
  `exists_nontrivial_frugalNoLifting_not_fixedPointEncoding`,
  `exists_subsingleton_fixedPointEncoding_not_isNormalizedEDR`,
  `exists_nontrivial_maximalMonotone_diverge_of_ne_params`.

## Source correspondence

Anchored to `sections/`:
- `1_Introduction.tex` and `3_Problem_setting.tex`:
  - Algorithm 1: `edrStep_apply_eq_dr`, `isAveraged_edrStep_of_eq`, `edrScheme`.
  - Theorem 3.1: `FrugalNoLiftingResolventScheme`,
    `SatisfiesFixedPointEncoding`, `IsNormalizedEDR`, `IsEquivalentToEDR`,
    `frugalNoLifting_fixedPointEncoding_tfae`,
    `satisfiesFixedPointEncoding_subdifferential_iff_isEquivalentToEDR`.
  - Theorem 3.2: `edr_tendstoWeakTriple_of_eq`,
    `convergesUnconditionally_maximalMonotone_iff`,
    `uncondConvRegion_maximalMonotone_eq_ryuMonotoneRegion`,
    `uncondConvRegion_maximalMonotone_eq_ryuMonotoneRegion_of_finrank`.

## Formalization Notes

None.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_19637

/-! ### Reduction to Douglas–Rachford Splitting and Weak Convergence over $\mathcal{A} \times
\mathcal{A}$ -/

section RyuSufficiency

/-- When $\beta = \alpha \ne 0$, the extended Douglas–Rachford update `edrStep A B α α θ z`
reduces to the classical Douglas–Rachford residual step
$z + \theta (J_{\alpha B}(2 J_{\alpha A}(z) - z) - J_{\alpha A}(z))$. -/
theorem edrStep_apply_eq_dr {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) {α : ℝ} (hα : α ≠ 0) (θ : ℝ) (z : H) :
    edrStep A B α α θ z =
      z + θ • (MonotoneOperator.resolvent B α ((2 : ℝ) • MonotoneOperator.resolvent A α z - z) -
        MonotoneOperator.resolvent A α z) := by
  rw [edrStep_def, edrX2_def, edrX1_def, div_self hα, one_smul,
    show (1 + (1 : ℝ)) = (2 : ℝ) by norm_num]

/-- When $\beta = \alpha > 0$ and $\theta \in (0, 2)$, `edrStep A B α α θ` is
$(\theta / 2)$-averaged for all maximally monotone operators $A, B$ on a real Hilbert space. -/
theorem isAveraged_edrStep_of_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A B : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B) {α θ : ℝ} (hα : 0 < α)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 2) :
    IsAveraged (θ / 2) (edrStep A B α α θ) := by
  let R₁ : H → H := (2 : ℝ) • MonotoneOperator.resolvent A α - id
  let R₂ : H → H := (2 : ℝ) • MonotoneOperator.resolvent B α - id
  have hR₁ : LipschitzWith 1 R₁ :=
    isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp (hA.isFirmlyNonexpansive_resolvent hα)
  have hR₂ : LipschitzWith 1 R₂ :=
    isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp (hB.isFirmlyNonexpansive_resolvent hα)
  have hPR : LipschitzWith 1 (R₂ ∘ R₁) := by simpa only [mul_one] using hR₂.comp hR₁
  refine isAveraged_iff.mpr ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, R₂ ∘ R₁, hPR, fun z ↦ ?_⟩
  rw [edrStep_apply_eq_dr A B hα.ne' θ z]
  dsimp only [Function.comp_apply, R₁, R₂, Pi.sub_apply, Pi.smul_apply, id_eq]
  set x₁ : H := MonotoneOperator.resolvent A α z
  set x₂ : H := MonotoneOperator.resolvent B α ((2 : ℝ) • x₁ - z)
  calc z + θ • (x₂ - x₁)
      = (1 - θ / 2) • z + (θ / 2) • ((2 : ℝ) • x₂ - ((2 : ℝ) • x₁ - z)) := by module
    _ = _ := rfl

/-- The state sequence `edrZSeq` coincides with the unit-step Krasnosel'ski\v{\i}--Mann iteration
of `edrStep`. -/
theorem edrZSeq_eq_krasnoselskiiMann {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrZSeq A B z₀ α β θ k = krasnoselskiiMann (edrStep A B α β θ) (fun _ ↦ 1) z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [edrZSeq_succ, ih, krasnoselskiiMann_succ]
    simp

private noncomputable def skewSaddleCLM (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then p 1 else -p 0
      map_add' := fun p q ↦ by
        ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
      map_smul' := fun c p ↦ by
        ext i; fin_cases i <;> simp }
    1 fun p ↦ by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p 1 else -p 0)‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [add_comm]
      have hle : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p 1 else -p 0)‖ ≤ ‖p‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p 1 else -p 0)),
          norm_nonneg p]
      simpa using hle

private lemma skewSaddleCLM_inner_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (p : PiLp 2 (fun _ : Fin 2 ↦ H)) :
    0 ≤ ⟪p, skewSaddleCLM H p⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change 0 ≤ ⟪p 0, p 1⟫_ℝ + ⟪p 1, -p 0⟫_ℝ
  rw [inner_neg_right, real_inner_comm (p 1) (p 0), add_neg_cancel]

/-- **Sufficiency of Ryu's monotone convergence condition**: for any pair of maximally monotone
operators $(A, B)$ on a real Hilbert space $H$ with $\mathrm{zer}(A + B) \ne \varnothing$, any
$\alpha > 0$, $\theta \in (0, 2)$, and any initial point $z^0 \in H$, the extended
Douglas–Rachford sequence `edrTripleSeq A B z₀ α α θ` converges weakly in $H^3$ to some fixed
point $(x^\star, x^\star, z^\star) \in \mathrm{Fix}(A, B, \alpha, \alpha)$. -/
theorem edr_tendstoWeakTriple_of_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Set.Ioo (0 : ℝ) 2)
    (hzer : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty) (z₀ : H) :
    ∃ xStar zStar : H, (xStar, xStar, zStar) ∈ extendedDRFix A B α α ∧
      TendstoWeakTriple (edrTripleSeq A B z₀ α α θ) (xStar, xStar, zStar) := by
  let T : H → H := edrStep A B α α θ
  have hT_avg : IsAveraged (θ / 2) T := isAveraged_edrStep_of_eq hA hB hα hθ
  have hT_avgOn : Optimization.IsAveragedOn (θ / 2) Set.univ T :=
    Optimization.isAveragedOn_univ_of_isAveraged hT_avg
  obtain ⟨R, hR, hfixR, hT_sub, havg⟩ := hT_avgOn.exists_lipschitzWith_one
  have hfixT : (Function.fixedPoints T).Nonempty :=
    (nonempty_zeroSet_opAdd_iff_nonempty_fixedPoints_edrStep hA hB hα hα hθ.1.ne').mp hzer
  have hfixR_ne : (Function.fixedPoints R).Nonempty := hfixR ▸ hfixT
  have hθ2_pos : 0 < θ / 2 := by linarith [hθ.1]
  have hθ2_lt : θ / 2 < 1 := by linarith [hθ.2]
  have hlam1 : ∀ _ : ℕ, (1 : ℝ) ≤ 1 / (θ / 2) := fun _ ↦
    (one_le_div hθ2_pos).mpr hθ2_lt.le
  have hdiv1 : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ) * (1 - (θ / 2) * 1)) := by
    intro hsum
    have h0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ) * (1 - (θ / 2) * 1)) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    have heq : (1 : ℝ) * (1 - (θ / 2) * 1) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    linarith
  obtain ⟨zStar, ⟨hzStar_fix, hz_km⟩, -⟩ :=
    hT_avgOn.existsUnique_mem_and_tendsto_toWeakSpace_krasnoselskiiMann hfixT
      (fun _ ↦ zero_le_one) hlam1 hdiv1 z₀
  have hz_seq_eq : edrZSeq A B z₀ α α θ = krasnoselskiiMann T (fun _ ↦ 1) z₀ := by
    ext k; exact edrZSeq_eq_krasnoselskiiMann A B z₀ α α θ k
  have hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (edrZSeq A B z₀ α α θ k)) atTop
      (𝓝 (toWeakSpace ℝ H zStar)) := by
    simpa only [hz_seq_eq] using hz_km
  have hkm_R : edrZSeq A B z₀ α α θ = krasnoselskiiMann R (fun _ ↦ θ / 2) z₀ := by
    ext k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [edrZSeq_succ, ih, krasnoselskiiMann_succ]
      have hk := havg 1 (krasnoselskiiMann R (fun _ ↦ θ / 2) z₀ k)
      rw [krasnoselskiiAvg_apply, krasnoselskiiAvg_apply] at hk
      simp only [sub_self, zero_smul, one_smul, zero_add, mul_one] at hk
      change T _ = _
      exact hk
  have hdivR : ¬ Summable (fun _ : ℕ ↦ (θ / 2) * (1 - θ / 2)) := by
    intro hsum
    have h0 := hsum.tendsto_atTop_zero
    have heq : (θ / 2) * (1 - θ / 2) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    nlinarith
  have hres_R : Tendsto (fun k ↦
      edrZSeq A B z₀ α α θ k - R (edrZSeq A B z₀ α α θ k)) atTop (𝓝 0) := by
    simpa only [hkm_R] using
      tendsto_sub_krasnoselskiiMann_zero hR (fun _ ↦ hθ2_pos.le) (fun _ ↦ hθ2_lt.le) hdivR z₀
        hfixR_ne
  let z := edrZSeq A B z₀ α α θ
  let x₁ := edrX1Seq A B z₀ α α θ
  let x₂ := edrX2Seq A B z₀ α α θ
  have hdiff_zero : Tendsto (fun k ↦ x₂ k - x₁ k) atTop (𝓝 0) := by
    have hrew : ∀ k : ℕ, x₂ k - x₁ k = (-(1 / 2 : ℝ)) • (z k - R (z k)) := fun k ↦ by
      have hT_step : T (z k) - z k = θ • (x₂ k - x₁ k) := by
        change edrStep A B α α θ (z k) - z k = _; rw [edrStep_def]; abel
      have hT_R : T (z k) - z k = (θ / 2) • (R (z k) - z k) := hT_sub (z k)
      have hmul : θ • (x₂ k - x₁ k) = θ • ((-(1 / 2 : ℝ)) • (z k - R (z k))) := by
        rw [← hT_step, hT_R, smul_smul, show θ * -(1 / 2 : ℝ) = -(θ / 2) by ring, neg_smul,
          ← smul_neg, neg_sub]
      exact smul_right_injective H hθ.1.ne' hmul
    simp_rw [hrew]
    simpa only [smul_zero] using (tendsto_const_nhds.smul hres_R :
      Tendsto (fun k ↦ (-(1 / 2 : ℝ)) • (z k - R (z k))) atTop (𝓝 ((-(1 / 2 : ℝ)) • 0)))
  let xStar : H := edrX1 A α zStar
  have hxStar_fix : (xStar, xStar, zStar) ∈ extendedDRFix A B α α :=
    (mem_fixedPoints_edrStep_iff hθ.1.ne').mp hzStar_fix
  have hbdd_z : Bornology.IsBounded (Set.range z) := hz_weak.isBounded_range_of_toWeakSpace
  have hbdd_x1 : Bornology.IsBounded (Set.range x₁) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd_z
    refine isBounded_iff_forall_norm_le.mpr ⟨max 0 C + ‖zStar‖ + ‖xStar‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hlip : ‖x₁ k - xStar‖ ≤ ‖z k - zStar‖ := by
      have h := (hA.isFirmlyNonexpansive_resolvent hα).lipschitzWith_one.dist_le_mul (z k) zStar
      change ‖MonotoneOperator.resolvent A α (z k) - MonotoneOperator.resolvent A α zStar‖ ≤
        ‖z k - zStar‖
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h
    have hzk : ‖z k‖ ≤ max 0 C := (hC (z k) (Set.mem_range_self k)).trans (le_max_right 0 C)
    have hsub := norm_sub_le (z k) zStar
    have htri : ‖x₁ k‖ ≤ ‖x₁ k - xStar‖ + ‖xStar‖ := by
      calc ‖x₁ k‖ = ‖(x₁ k - xStar) + xStar‖ := by abel_nf
        _ ≤ ‖x₁ k - xStar‖ + ‖xStar‖ := norm_add_le _ _
    linarith
  have hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ xBar : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x₁ (φ k))) atTop (𝓝 (toWeakSpace ℝ H xBar)) →
      xBar = xStar := fun φ hφ xBar hx1_sub ↦ by
    let E₂ := PiLp 2 (fun _ : Fin 2 ↦ H)
    let Mops : Fin 2 → H → Set H := fun i ↦ if i = 0 then A else MonotoneOperator.opInv B
    let M : E₂ → Set E₂ := MonotoneOperator.prodOp Mops
    have hM : MonotoneOperator.IsMaximalMonotone M :=
      MonotoneOperator.IsMaximalMonotone.prodOp fun i ↦ by
        fin_cases i
        · simpa [Mops] using hA
        · simpa [Mops] using hB.opInv
    let S := skewSaddleCLM H
    have hC : MonotoneOperator.IsMaximalMonotone
        (MonotoneOperator.opAdd M (MonotoneOperator.ofFun S)) :=
      hM.add_continuousLinearMap skewSaddleCLM_inner_self
    let u₁ : ℕ → H := fun k ↦ α⁻¹ • (z k - x₁ k)
    let u₂ : ℕ → H := fun k ↦ α⁻¹ • ((2 : ℝ) • x₁ k - z k - x₂ k)
    have hu1_mem : ∀ k, u₁ k ∈ A (x₁ k) := fun k ↦ hA.sub_resolvent_mem hα (z k)
    have hu2_mem : ∀ k, u₂ k ∈ B (x₂ k) := fun k ↦ by
      have hm := hB.sub_resolvent_mem hα ((2 : ℝ) • x₁ k - z k)
      have hx2_eq : x₂ k = MonotoneOperator.resolvent B α ((2 : ℝ) • x₁ k - z k) := by
        change edrX2 A B α α (z k) = _
        rw [edrX2_def, div_self hα.ne', one_smul, show (1 + (1 : ℝ)) = (2 : ℝ) by norm_num]; rfl
      rwa [← hx2_eq] at hm
    have hu_sum : ∀ k, u₁ k + u₂ k = α⁻¹ • (-(x₂ k - x₁ k)) := fun k ↦ by
      dsimp only [u₁, u₂]; rw [← smul_add]; congr 1; rw [two_smul]; abel
    have hu_sum_zero : Tendsto (fun k ↦ u₁ k + u₂ k) atTop (𝓝 0) := by
      simp_rw [hu_sum]
      simpa only [neg_zero, smul_zero] using
        (tendsto_const_nhds.smul hdiff_zero.neg :
          Tendsto (fun k ↦ α⁻¹ • (-(x₂ k - x₁ k))) atTop (𝓝 (α⁻¹ • (-0))))
    let pSeq : ℕ → E₂ := fun k ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x₁ k else u₂ k
    let qSeq : ℕ → E₂ := fun k ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then u₁ k + u₂ k else x₂ k - x₁ k
    have hmem_C : ∀ k, qSeq k ∈ MonotoneOperator.opAdd M (MonotoneOperator.ofFun S) (pSeq k) :=
      fun k ↦ by
        refine ⟨WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then u₁ k else x₂ k, ?_,
          S (pSeq k), rfl, ?_⟩
        · intro i; fin_cases i
          · simpa [Mops, pSeq] using hu1_mem k
          · simpa [Mops, pSeq] using hu2_mem k
        · ext i; rw [PiLp.add_apply]
          fin_cases i <;> simp [qSeq, pSeq, S, skewSaddleCLM, sub_eq_add_neg]
    have hq_zero : Tendsto (fun k ↦ qSeq (φ k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_sq : Tendsto (fun k ↦ ‖u₁ (φ k) + u₂ (φ k)‖ ^ 2 + ‖x₂ (φ k) - x₁ (φ k)‖ ^ 2)
          atTop (𝓝 0) := by
        have h1 := (hu_sum_zero.comp hφ.tendsto_atTop).norm.pow 2
        have h2 := (hdiff_zero.comp hφ.tendsto_atTop).norm.pow 2
        simpa using h1.add h2
      have hnorm_eq : ∀ k, ‖qSeq (φ k)‖ =
          Real.sqrt (‖u₁ (φ k) + u₂ (φ k)‖ ^ 2 + ‖x₂ (φ k) - x₁ (φ k)‖ ^ 2) := fun k ↦ by
        rw [← Real.sqrt_sq (norm_nonneg (qSeq (φ k)))]
        congr 1
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [qSeq]
      simp_rw [hnorm_eq]
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    let u₂Bar : H := α⁻¹ • (xBar - zStar)
    have hu2_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (u₂ (φ k))) atTop
        (𝓝 (toWeakSpace ℝ H u₂Bar)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      have hf_x1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx1_sub) f
      have hf_z := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (hz_weak.comp hφ.tendsto_atTop)) f
      have hf_diff : Tendsto (fun k ↦ f (x₂ (φ k) - x₁ (φ k))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k ↦ f (x₂ (φ k) - x₁ (φ k))) atTop (𝓝 (f 0)) :=
          (f.continuous.tendsto 0).comp (hdiff_zero.comp hφ.tendsto_atTop)
        simpa only [map_zero] using h0
      have hu2_rew : ∀ k, f (u₂ (φ k)) =
          α⁻¹ * (f (x₁ (φ k)) - f (z (φ k)) - f (x₂ (φ k) - x₁ (φ k))) := fun k ↦ by
        have hv : u₂ (φ k) = α⁻¹ • (x₁ (φ k) - z (φ k) - (x₂ (φ k) - x₁ (φ k))) := by
          dsimp only [u₂]; congr 1; rw [two_smul]; abel
        rw [hv, map_smul, map_sub, map_sub, smul_eq_mul]
      simp_rw [hu2_rew]
      have hlim := ((hf_x1.sub hf_z).sub hf_diff).const_mul α⁻¹
      simpa only [sub_zero, u₂Bar, map_smul, map_sub, smul_eq_mul] using hlim
    let pBar : E₂ := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then xBar else u₂Bar
    have hp_weak : Tendsto (fun k ↦ toWeakSpace ℝ E₂ (pSeq (φ k))) atTop
        (𝓝 (toWeakSpace ℝ E₂ pBar)) := by
      rw [MonotoneOperator.tendsto_toWeakSpace_piLp_iff]
      intro i; fin_cases i
      · simpa [pSeq, pBar] using hx1_sub
      · simpa [pSeq, pBar] using hu2_weak
    have h0_mem := hC.mem_of_tendsto_toWeakSpace_of_tendsto hp_weak hq_zero
      (fun k ↦ hmem_C (φ k))
    obtain ⟨m, hmM, _, rfl, hm_sum⟩ := h0_mem
    have hm1 : m 0 + (S pBar) 0 = 0 := congrArg (fun q : E₂ ↦ q 0) hm_sum
    have hS1 : (S pBar) 0 = u₂Bar := by simp [S, skewSaddleCLM, pBar]
    have hm1_eq : m 0 = α⁻¹ • (zStar - xBar) := by
      have h1 : m 0 = -u₂Bar := eq_neg_of_add_eq_zero_left (hS1 ▸ hm1)
      rw [h1]; dsimp only [u₂Bar]; rw [← smul_neg, neg_sub]
    have hm1_mem : α⁻¹ • (zStar - xBar) ∈ A xBar := by
      have hm0 := hmM 0
      simpa [Mops, pBar, hm1_eq] using hm0
    exact (hA.eq_resolvent_iff_mem hα).mpr hm1_mem
  have hx1_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x₁ k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x₁)) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd_x1
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨xBar, τ, hτ, hlim_bar⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x₁ (ν (σ k))) fun k ↦ mem_range_self _
    have hx_eq : xBar = xStar := hcluster (fun k ↦ ν (σ (τ k))) (hνσ.comp hτ) xBar hlim_bar
    exact ⟨fun k ↦ σ (τ k), hx_eq ▸ hlim_bar⟩
  have hx2_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x₂ k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have hf1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx1_weak) f
    have hfd : Tendsto (fun k ↦ f (x₂ k - x₁ k)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ f (x₂ k - x₁ k)) atTop (𝓝 (f 0)) :=
        (f.continuous.tendsto 0).comp hdiff_zero
      simpa only [map_zero] using h0
    have hrew : ∀ k, f (x₂ k) = f (x₁ k) + f (x₂ k - x₁ k) := fun k ↦ by
      rw [← map_add, add_sub_cancel]
    simp_rw [hrew]
    simpa only [add_zero] using hf1.add hfd
  refine ⟨xStar, zStar, hxStar_fix, ?_⟩
  rw [tendstoWeakTriple_iff]
  simp only [edrTripleSeq_def]
  exact ⟨hx1_weak, hx2_weak, hz_weak⟩

/-- Every parameter triple in `ryuMonotoneRegion` lies in
`uncondConvRegion (maximalMonotoneSet H ×ˢ maximalMonotoneSet H)`. -/
theorem mem_uncondConvRegion_maximalMonotone_of_mem_ryu {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α β θ : ℝ}
    (h : (α, β, θ) ∈ ryuMonotoneRegion) :
    ConvergesUnconditionally (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) α β θ := by
  rw [mem_ryuMonotoneRegion_iff] at h
  rcases h with ⟨hα, hαβ, hθ⟩
  dsimp only at hα hαβ hθ
  subst hαβ
  refine ⟨hα, hα, hθ.1.ne', fun z₀ A B hAB hzer ↦ ?_⟩
  rw [Set.mem_prod, mem_maximalMonotoneSet_iff, mem_maximalMonotoneSet_iff] at hAB
  exact edr_tendstoWeakTriple_of_eq hAB.1 hAB.2 hα hθ hzer z₀

end RyuSufficiency

/-! ### Necessity of $\alpha = \beta$ and $\theta \in (0, 2)$ for $\dim H \ge 2$ -/

section RyuNecessity

/-- If `2 ≤ Module.finrank ℝ H`, then `2 ≤ Module.rank ℝ H`. -/
theorem two_le_rank_of_two_le_finrank {H : Type*} [AddCommGroup H] [Module ℝ H]
    (hfin : 2 ≤ Module.finrank ℝ H) : (2 : Cardinal) ≤ Module.rank ℝ H :=
  not_lt.mp fun h ↦ absurd (Module.finrank_lt_of_rank_lt h) (not_lt.mpr hfin)

/-- On any real inner product space $H$ of dimension `2 ≤ Module.rank ℝ H`, there exist two
orthonormal vectors `e₁, e₂ : H`. -/
theorem exists_orthonormal_pair_of_two_le_rank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hrank : (2 : Cardinal) ≤ Module.rank ℝ H) :
    ∃ e₁ e₂ : H, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 := by
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp
    (by simpa using hrank : ((2 : ℕ) : Cardinal) ≤ Module.rank ℝ H)
  have hv0 : v 0 ≠ 0 := hv.ne_zero 0
  let e₁ : H := ‖v 0‖⁻¹ • v 0
  have he₁ : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  let w : H := v 1 - ⟪e₁, v 1⟫_ℝ • e₁
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv1_eq : v 1 = (⟪e₁, v 1⟫_ℝ * ‖v 0‖⁻¹) • v 0 := by
      have hsub := sub_eq_zero.mp hw0
      dsimp only [e₁] at hsub
      rwa [smul_smul] at hsub
    let c : Fin 2 → ℝ := ![-(⟪e₁, v 1⟫_ℝ * ‖v 0‖⁻¹), 1]
    have hc_sum : ∑ i : Fin 2, c i • v i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul]
      nth_rw 2 [hv1_eq]
      exact neg_add_cancel _
    have h1 := Fintype.linearIndependent_iff.mp hv c hc_sum 1
    simp [c] at h1
  let e₂ : H := ‖w‖⁻¹ • w
  have he₂ : ‖e₂‖ = 1 := by
    dsimp only [e₂]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have he11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he1w : ⟪e₁, w⟫_ℝ = 0 := by
    dsimp only [w]
    rw [inner_sub_right, real_inner_smul_right, he11, mul_one, sub_self]
  have he12 : ⟪e₁, e₂⟫_ℝ = 0 := by
    dsimp only [e₂]
    rw [real_inner_smul_right, he1w, mul_zero]
  exact ⟨e₁, e₂, he₁, he₂, he12⟩

private noncomputable def skewRot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e₁ e₂ : H) (t : ℝ) : H →L[ℝ] H :=
  t • ((innerSL ℝ e₁).smulRight e₂ - (innerSL ℝ e₂).smulRight e₁)

private lemma skewRot_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e₁ e₂ : H) (t : ℝ) (x : H) :
    skewRot e₁ e₂ t x = t • (⟪e₁, x⟫_ℝ • e₂ - ⟪e₂, x⟫_ℝ • e₁) := rfl

private lemma skewRot_inner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e₁ e₂ : H) (t : ℝ) (x : H) :
    0 ≤ ⟪x, skewRot e₁ e₂ t x⟫_ℝ := by
  rw [skewRot_apply, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm x e₁, real_inner_comm x e₂]
  linarith

private lemma isMaximalMonotone_ofFun_skewRot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e₁ e₂ : H) (t : ℝ) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (skewRot e₁ e₂ t)) :=
  MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap (skewRot_inner_self e₁ e₂ t)

private lemma skewRot_comb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (t a b : ℝ) :
    skewRot e₁ e₂ t (a • e₁ + b • e₂) = (-t * b) • e₁ + (t * a) • e₂ := by
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₂]
  have hinner1 : ⟪e₁, a • e₁ + b • e₂⟫_ℝ = a := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h11, he₁₂]; ring
  have hinner2 : ⟪e₂, a • e₁ + b • e₂⟫_ℝ = b := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h21, h22]; ring
  rw [skewRot_apply, hinner1, hinner2]
  module

private lemma resolvent_skewRot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (t : ℝ) {γ : ℝ} (hγ : 0 < γ) (a b : ℝ) :
    MonotoneOperator.resolvent (MonotoneOperator.ofFun (skewRot e₁ e₂ t)) γ
        (a • e₁ + b • e₂) =
      ((a + γ * t * b) / (1 + (γ * t) ^ 2)) • e₁ +
        ((b - γ * t * a) / (1 + (γ * t) ^ 2)) • e₂ := by
  symm
  rw [(isMaximalMonotone_ofFun_skewRot e₁ e₂ t).eq_resolvent_iff hγ]
  let d : ℝ := 1 + (γ * t) ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  let a' : ℝ := (a + γ * t * b) / d
  let b' : ℝ := (b - γ * t * a) / d
  refine ⟨skewRot e₁ e₂ t (a' • e₁ + b' • e₂), rfl, ?_⟩
  rw [skewRot_comb he₁ he₂ he₁₂ t a' b']
  have ha_eq : a' + γ * (-t * b') = a := by
    dsimp only [a', b', d]; field_simp [hd_pos.ne']; ring
  have hb_eq : b' + γ * (t * a') = b := by
    dsimp only [a', b', d]; field_simp [hd_pos.ne']; ring
  calc (a' • e₁ + b' • e₂) + γ • ((-t * b') • e₁ + (t * a') • e₂)
      = (a' + γ * (-t * b')) • e₁ + (b' + γ * (t * a')) • e₂ := by module
    _ = a • e₁ + b • e₂ := by rw [ha_eq, hb_eq]

private lemma edrStep_skewRot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ a b : ℝ) :
    edrStep (MonotoneOperator.ofFun (skewRot e₁ e₂ α⁻¹))
        (MonotoneOperator.ofFun (skewRot e₁ e₂ (-β⁻¹))) α β θ (a • e₁ + b • e₂) =
      (a + (θ * (β / α - 1) / 2) * b) • e₁ + (b - (θ * (β / α - 1) / 2) * a) • e₂ := by
  let A := MonotoneOperator.ofFun (skewRot e₁ e₂ α⁻¹)
  let B := MonotoneOperator.ofFun (skewRot e₁ e₂ (-β⁻¹))
  have hx1 : edrX1 A α (a • e₁ + b • e₂) = ((a + b) / 2) • e₁ + ((b - a) / 2) • e₂ := by
    rw [edrX1_def, resolvent_skewRot he₁ he₂ he₁₂ α⁻¹ hα a b, mul_inv_cancel₀ hα.ne']
    norm_num
  have hw : (1 + β / α) • edrX1 A α (a • e₁ + b • e₂) - (β / α) • (a • e₁ + b • e₂) =
      ((1 + β / α) * ((a + b) / 2) - (β / α) * a) • e₁ +
        ((1 + β / α) * ((b - a) / 2) - (β / α) * b) • e₂ := by
    rw [hx1]; module
  have hx2 : edrX2 A B α β (a • e₁ + b • e₂) =
      ((a + (β / α) * b) / 2) • e₁ + ((b - (β / α) * a) / 2) • e₂ := by
    rw [edrX2_def, hw, resolvent_skewRot he₁ he₂ he₁₂ (-β⁻¹) hβ,
      show β * -β⁻¹ = -1 by field_simp [hβ.ne']]
    have he1 : (((1 + β / α) * ((a + b) / 2) - β / α * a) +
        -1 * ((1 + β / α) * ((b - a) / 2) - β / α * b)) / (1 + (-1 : ℝ) ^ 2) =
        (a + (β / α) * b) / 2 := by ring
    have he2 : (((1 + β / α) * ((b - a) / 2) - β / α * b) -
        -1 * ((1 + β / α) * ((a + b) / 2) - β / α * a)) / (1 + (-1 : ℝ) ^ 2) =
        (b - (β / α) * a) / 2 := by ring
    rw [he1, he2]
  rw [edrStep_def, hx1, hx2]
  have h1 : a + θ * ((a + (β / α) * b) / 2 - (a + b) / 2) =
      a + (θ * (β / α - 1) / 2) * b := by ring
  have h2 : b + θ * ((b - (β / α) * a) / 2 - (b - a) / 2) =
      b - (θ * (β / α - 1) / 2) * a := by ring
  rw [← h1, ← h2]
  module

private lemma norm_sq_comb_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (a b : ℝ) :
    ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, he₁, he₂, real_inner_smul_left, real_inner_smul_right, he₁₂]
  ring

private lemma not_convergesUnconditionally_maximalMonotone_of_ne {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hrank : (2 : Cardinal) ≤ Module.rank ℝ H) {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : θ ≠ 0) (hne : α ≠ β) :
    ¬ ConvergesUnconditionally (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) α β θ := by
  intro hconv
  obtain ⟨e₁, e₂, he₁, he₂, he₁₂⟩ := exists_orthonormal_pair_of_two_le_rank hrank
  let A := MonotoneOperator.ofFun (skewRot e₁ e₂ α⁻¹)
  let B := MonotoneOperator.ofFun (skewRot e₁ e₂ (-β⁻¹))
  have hAB : (A, B) ∈ maximalMonotoneSet H ×ˢ maximalMonotoneSet H :=
    ⟨isMaximalMonotone_ofFun_skewRot e₁ e₂ α⁻¹, isMaximalMonotone_ofFun_skewRot e₁ e₂ (-β⁻¹)⟩
  have hzer : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    exact ⟨0, by simp [A], 0, by simp [B], add_zero 0⟩
  obtain ⟨xStar, zStar, -, hweak⟩ := hconv.2.2.2 e₁ A B hAB hzer
  rw [tendstoWeakTriple_iff] at hweak
  simp only [edrTripleSeq_def] at hweak
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hweak.2.2.isBounded_range_of_toWeakSpace
  let c : ℝ := θ * (β / α - 1) / 2
  have hc_ne : c ≠ 0 := by
    have hdiv : β / α - 1 ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq hα.ne').mp hne.symm)
    exact div_ne_zero (mul_ne_zero hθ hdiv) two_ne_zero
  let ab : ℕ → ℝ × ℝ := Nat.rec (1, 0) fun _ p ↦ (p.1 + c * p.2, p.2 - c * p.1)
  have hz_eq : ∀ k : ℕ, edrZSeq A B e₁ α β θ k = (ab k).1 • e₁ + (ab k).2 • e₂ := fun k ↦ by
    induction k with
    | zero => simp [ab]
    | succ k ih =>
      rw [edrZSeq_succ, ih]
      exact edrStep_skewRot he₁ he₂ he₁₂ hα hβ θ (ab k).1 (ab k).2
  have hnorm_eq : ∀ k : ℕ, ‖edrZSeq A B e₁ α β θ k‖ ^ 2 = (1 + c ^ 2) ^ k := fun k ↦ by
    rw [hz_eq, norm_sq_comb_orthonormal he₁ he₂ he₁₂]
    induction k with
    | zero => simp [ab]
    | succ k ih =>
      calc ((ab k).1 + c * (ab k).2) ^ 2 + ((ab k).2 - c * (ab k).1) ^ 2
          = (1 + c ^ 2) * ((ab k).1 ^ 2 + (ab k).2 ^ 2) := by ring
        _ = (1 + c ^ 2) * (1 + c ^ 2) ^ k := by rw [ih]
        _ = (1 + c ^ 2) ^ (k + 1) := by ring
  have hbdd : ∀ k : ℕ, (1 + c ^ 2) ^ k ≤ max 0 C ^ 2 := fun k ↦ by
    rw [← hnorm_eq k]
    have hzk : ‖edrZSeq A B e₁ α β θ k‖ ≤ max 0 C :=
      (hC (edrZSeq A B e₁ α β θ k) (Set.mem_range_self k)).trans (le_max_right 0 C)
    exact pow_le_pow_left₀ (norm_nonneg _) hzk 2
  have hlt : (1 : ℝ) < 1 + c ^ 2 := lt_add_of_pos_right 1 (sq_pos_of_ne_zero hc_ne)
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hlt))
    (max 0 C ^ 2 + 1)
  linarith [hN N le_rfl, hbdd N]

private lemma resolvent_subdifferential_charIndicator_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {γ : ℝ} (hγ : 0 < γ) (z : H) :
    MonotoneOperator.resolvent
        (TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator ({(0 : H)})))
        γ z = 0 := by
  symm
  have hB : MonotoneOperator.IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator ({(0 : H)}))) :=
    isMaximalMonotone_subdifferential_of_inGamma0 (inGamma0_charIndicator_singleton (0 : H))
  rw [hB.eq_resolvent_iff_mem hγ, VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  exact ⟨Set.mem_singleton 0, fun w hw ↦ by simp [Set.mem_singleton_iff.mp hw]⟩

private lemma not_convergesUnconditionally_maximalMonotone_of_not_mem_Ioo {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ_ne : θ ≠ 0) (hθ : θ ∉ Set.Ioo (0 : ℝ) 2) :
    ¬ ConvergesUnconditionally (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) α β θ := by
  intro hconv
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A : H → Set H := MonotoneOperator.ofFun (0 : H → H)
  let B : H → Set H :=
    TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator ({(0 : H)}))
  have hB : MonotoneOperator.IsMaximalMonotone B :=
    isMaximalMonotone_subdifferential_of_inGamma0 (inGamma0_charIndicator_singleton (0 : H))
  have hAB : (A, B) ∈ maximalMonotoneSet H ×ˢ maximalMonotoneSet H :=
    ⟨MonotoneOperator.isMaximalMonotone_zero, hB⟩
  have hzer : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨0, rfl, 0, ?_, add_zero 0⟩
    rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    exact ⟨Set.mem_singleton 0, fun _ _ ↦ by simp⟩
  obtain ⟨xStar, zStar, -, hweak⟩ := hconv.2.2.2 v A B hAB hzer
  rw [tendstoWeakTriple_iff] at hweak
  simp only [edrTripleSeq_def] at hweak
  have hresA : ∀ w : H, MonotoneOperator.resolvent A α w = w := fun w ↦ by
    symm
    rw [MonotoneOperator.isMaximalMonotone_zero.eq_resolvent_iff hα]
    exact ⟨0, rfl, by simp⟩
  have hstep : ∀ w : H, edrStep A B α β θ w = (1 - θ) • w := fun w ↦ by
    rw [edrStep_def, edrX2_def, edrX1_def, hresA w,
      resolvent_subdifferential_charIndicator_zero hβ]
    module
  have hz_eq : ∀ k : ℕ, edrZSeq A B v α β θ k = (1 - θ) ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [edrZSeq_succ, ih, hstep, smul_smul, pow_succ']
  have hnot_lt : 1 ≤ |1 - θ| := by
    by_contra hlt
    push Not at hlt
    have h1 := abs_lt.mp hlt
    exact hθ ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le hnot_lt with heq | hgt
  · have hcases := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq.symm
    rcases hcases with h1 | hm1
    · exact hθ_ne (by linarith)
    · have hf : Tendsto (fun k ↦ ⟪v, edrZSeq A B v α β θ k⟫_ℝ) atTop (𝓝 ⟪v, zStar⟫_ℝ) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak.2.2) (innerSL ℝ v)
      have heven : ∀ k : ℕ, ⟪v, edrZSeq A B v α β θ (2 * k)⟫_ℝ = ‖v‖ ^ 2 := fun k ↦ by
        rw [hz_eq, hm1, pow_mul, neg_one_sq, one_pow, one_smul, real_inner_self_eq_norm_sq]
      have hodd : ∀ k : ℕ, ⟪v, edrZSeq A B v α β θ (2 * k + 1)⟫_ℝ = -‖v‖ ^ 2 := fun k ↦ by
        rw [hz_eq, hm1, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul,
          inner_neg_right, real_inner_self_eq_norm_sq]
      have hlim_even : Tendsto (fun k : ℕ ↦ ⟪v, edrZSeq A B v α β θ (2 * k)⟫_ℝ) atTop
          (𝓝 ⟪v, zStar⟫_ℝ) :=
        hf.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
      have hlim_odd : Tendsto (fun k : ℕ ↦ ⟪v, edrZSeq A B v α β θ (2 * k + 1)⟫_ℝ) atTop
          (𝓝 ⟪v, zStar⟫_ℝ) :=
        hf.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
      simp_rw [heven] at hlim_even
      simp_rw [hodd] at hlim_odd
      have h1 : (‖v‖ ^ 2 : ℝ) = ⟪v, zStar⟫_ℝ := tendsto_nhds_unique tendsto_const_nhds hlim_even
      have h2 : -(‖v‖ ^ 2 : ℝ) = ⟪v, zStar⟫_ℝ := tendsto_nhds_unique tendsto_const_nhds hlim_odd
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      linarith
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hweak.2.2.isBounded_range_of_toWeakSpace
    have hbdd : ∀ k : ℕ, |1 - θ| ^ k * ‖v‖ ≤ max 0 C := fun k ↦ by
      have hzk := (hC (edrZSeq A B v α β θ k) (Set.mem_range_self k)).trans (le_max_right 0 C)
      rw [hz_eq, norm_smul, Real.norm_eq_abs, abs_pow] at hzk
      exact hzk
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt))
      ((max 0 C + 1) / ‖v‖)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmul := (div_le_iff₀ hv_pos).mp (hN N le_rfl)
    linarith [hbdd N]

/-- **Ryu's monotone convergence uniqueness theorem** (iff form): on any real Hilbert space $H$
with `2 ≤ Module.rank ℝ H`, the extended Douglas–Rachford method converges unconditionally over
$\mathcal{A} \times \mathcal{A}$ at $(\alpha, \beta, \theta)$ if and only if
$(\alpha, \beta, \theta) \in \mathbb{R}_{++}\{(1, 1)\} \times (0, 2)$. -/
theorem convergesUnconditionally_maximalMonotone_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hrank : (2 : Cardinal) ≤ Module.rank ℝ H)
    {α β θ : ℝ} :
    ConvergesUnconditionally (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) α β θ ↔
      (α, β, θ) ∈ ryuMonotoneRegion := by
  refine ⟨fun hconv ↦ ?_, mem_uncondConvRegion_maximalMonotone_of_mem_ryu⟩
  have hα : 0 < α := hconv.1
  have hβ : 0 < β := hconv.2.1
  have hθ : θ ≠ 0 := hconv.2.2.1
  have hrank_pos : 0 < Module.rank ℝ H := lt_of_lt_of_le (by norm_num) hrank
  have : Nontrivial H := rank_pos_iff_nontrivial.mp hrank_pos
  by_contra hnot
  rw [mem_ryuMonotoneRegion_iff] at hnot
  dsimp only at hnot
  by_cases hαβ : α = β
  · have hθ_not : θ ∉ Set.Ioo (0 : ℝ) 2 := fun hθ_in ↦ hnot ⟨hα, hαβ, hθ_in⟩
    exact not_convergesUnconditionally_maximalMonotone_of_not_mem_Ioo hα hβ hθ hθ_not hconv
  · exact not_convergesUnconditionally_maximalMonotone_of_ne hrank hα hβ hθ hαβ hconv

/-- **Ryu's monotone convergence uniqueness theorem** (region equality): on any real Hilbert
space $H$ with `2 ≤ Module.rank ℝ H`,
$S(\mathcal{A} \times \mathcal{A}) = \mathbb{R}_{++}\{(1, 1)\} \times (0, 2)$. -/
theorem uncondConvRegion_maximalMonotone_eq_ryuMonotoneRegion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hrank : (2 : Cardinal) ≤ Module.rank ℝ H) :
    uncondConvRegion (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) = ryuMonotoneRegion := by
  ext ⟨α, β, θ⟩
  exact convergesUnconditionally_maximalMonotone_iff hrank

/-- Finite-dimensional corollary of `convergesUnconditionally_maximalMonotone_iff` under
`2 ≤ Module.finrank ℝ H`. -/
theorem convergesUnconditionally_maximalMonotone_iff_of_finrank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hfin : 2 ≤ Module.finrank ℝ H) {α β θ : ℝ} :
    ConvergesUnconditionally (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) α β θ ↔
      (α, β, θ) ∈ ryuMonotoneRegion :=
  convergesUnconditionally_maximalMonotone_iff (two_le_rank_of_two_le_finrank hfin)

/-- Finite-dimensional corollary of `uncondConvRegion_maximalMonotone_eq_ryuMonotoneRegion` under
`2 ≤ Module.finrank ℝ H`. -/
theorem uncondConvRegion_maximalMonotone_eq_ryuMonotoneRegion_of_finrank {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hfin : 2 ≤ Module.finrank ℝ H) :
    uncondConvRegion (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) = ryuMonotoneRegion :=
  uncondConvRegion_maximalMonotone_eq_ryuMonotoneRegion (two_le_rank_of_two_le_finrank hfin)

end RyuNecessity

/-! ### Canonical Closed Proper Convex Test Functions and Resolvents -/

section SubdifferentialTestFamily

/-- The half-squared Hilbert norm $x \mapsto \frac{1}{2}\|x\|^2$ belongs to $\Gamma_0(H)$. -/
theorem inGamma0_halfNormSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    VariationalAnalysis.InGamma0 (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  refine VariationalAnalysis.inGamma0_iff.mpr
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_, ?_⟩
  · exact (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
  · have hconv_on : ConvexOn ℝ Set.univ (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have ha_eq : a = 1 - b := by linarith
      have hid := norm_one_sub_smul_add_smul_sq b x y
      rw [← ha_eq] at hid
      have hle : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
        nlinarith [mul_nonneg ha hb, sq_nonneg ‖x - y‖]
      linarith
    have hep :
        {p : H × ℝ | (((1 / 2 : ℝ) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} =
          {p : H × ℝ | p.1 ∈ Set.univ ∧ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 ≤ p.2} := by
      ext ⟨z, r⟩
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
      exact EReal.coe_le_coe_iff
    rw [hep]
    exact hconv_on.convex_epigraph

/-- The subdifferential of $\frac{1}{2}\|\cdot\|^2$ at $x$ is the singleton $\{x\}$. -/
theorem mem_subdifferential_halfNormSq_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x u : H} :
    u ∈ TauCeti.subdifferential (innerₗ H)
        (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) x ↔ u = x := by
  rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hu := h u
    rw [innerₗ_apply_apply] at hu
    have hid : ‖u - x‖ ^ 2 = 2 * ((1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪u - x, u⟫_ℝ -
        (1 / 2 : ℝ) * ‖u‖ ^ 2) := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm x u]; ring
    have hle0 : ‖u - x‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (u - x)]))
  · rintro rfl x'
    rw [innerₗ_apply_apply]
    have hsq : ‖x'‖ ^ 2 = ‖x' - u‖ ^ 2 + 2 * ⟪x' - u, u⟫_ℝ + ‖u‖ ^ 2 := by
      have h1 : x' = (x' - u) + u := by abel
      conv_lhs => rw [h1, norm_add_sq_real]
    nlinarith [sq_nonneg ‖x' - u‖]

/-- For $\alpha > 0$, the resolvent of $\partial\bigl(\frac{1}{2}\|\cdot\|^2\bigr)$ is
$z \mapsto (1 + \alpha)^{-1} z$. -/
theorem resolvent_subdifferential_halfNormSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α : ℝ} (hα : 0 < α) (z : H) :
    MonotoneOperator.resolvent
        (TauCeti.subdifferential (innerₗ H)
          (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))) α z =
      (1 + α)⁻¹ • z := by
  symm
  rw [(isMaximalMonotone_subdifferential_of_inGamma0 inGamma0_halfNormSq).eq_resolvent_iff hα]
  refine ⟨(1 + α)⁻¹ • z, mem_subdifferential_halfNormSq_iff.mpr rfl, ?_⟩
  rw [smul_smul, ← add_smul, show (1 + α)⁻¹ + α * (1 + α)⁻¹ = (1 + α) * (1 + α)⁻¹ by ring,
    mul_inv_cancel₀ (by linarith), one_smul]

/-- Every continuous linear functional $x \mapsto \langle u, x \rangle$ belongs to $\Gamma_0(H)$. -/
theorem inGamma0_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u : H) :
    VariationalAnalysis.InGamma0 (fun x : H ↦ (⟪u, x⟫_ℝ : EReal)) := by
  refine VariationalAnalysis.inGamma0_iff.mpr
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_, ?_⟩
  · exact (continuous_coe_real_ereal.comp
      (continuous_const.inner continuous_id)).lowerSemicontinuous
  · have hconv_on : ConvexOn ℝ Set.univ (fun x : H ↦ ⟪u, x⟫_ℝ) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp only [smul_eq_mul, inner_add_right, real_inner_smul_right, le_rfl]
    convert hconv_on.convex_epigraph using 1
    ext ⟨z, r⟩
    simp [EReal.coe_le_coe_iff]

/-- The subdifferential of $x \mapsto \langle u, x \rangle$ at any point $x$ is $\{u\}$. -/
theorem mem_subdifferential_inner_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u x w : H} :
    w ∈ TauCeti.subdifferential (innerₗ H) (fun z : H ↦ (⟪u, z⟫_ℝ : EReal)) x ↔ w = u := by
  rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun z : H ↦ ⟪u, z⟫_ℝ)]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hwu := h (x + (w - u))
    rw [innerₗ_apply_apply, add_sub_cancel_left, inner_add_right] at hwu
    have hsq : ‖w - u‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, real_inner_comm u (w - u)]; linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (w - u)]))
  · rintro rfl x'
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm x' w, real_inner_comm x w]
    linarith

/-- For $\alpha > 0$, the resolvent of $\partial\langle u, \cdot \rangle$ is
$z \mapsto z - \alpha u$. -/
theorem resolvent_subdifferential_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : H) {α : ℝ} (hα : 0 < α) (z : H) :
    MonotoneOperator.resolvent
        (TauCeti.subdifferential (innerₗ H) (fun x : H ↦ (⟪u, x⟫_ℝ : EReal))) α z =
      z - α • u := by
  symm
  rw [(isMaximalMonotone_subdifferential_of_inGamma0 (inGamma0_inner u)).eq_resolvent_iff hα]
  exact ⟨u, mem_subdifferential_inner_iff.mpr rfl, sub_add_cancel z (α • u)⟩

/-- The subdifferential of the singleton indicator $\iota_{\{p\}}$ is nonempty at $x$ iff
$x = p$, in which case it equals `Set.univ`. -/
theorem mem_subdifferential_charIndicator_singleton_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p x u : H} :
    u ∈ TauCeti.subdifferential (innerₗ H)
        (VariationalAnalysis.charIndicator ({p} : Set H)) x ↔ x = p := by
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun hxp ↦ ⟨hxp, fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz, hxp, sub_self, map_zero, LinearMap.zero_apply]⟩⟩

/-- For $\alpha > 0$, the resolvent of $\partial\iota_{\{p\}}$ is constantly $p$. -/
theorem resolvent_subdifferential_charIndicator_singleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (p : H) {α : ℝ} (hα : 0 < α) (z : H) :
    MonotoneOperator.resolvent
        (TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator ({p} : Set H)))
        α z = p := by
  symm
  have hmax :=
    isMaximalMonotone_subdifferential_of_inGamma0 (inGamma0_charIndicator_singleton p)
  rw [hmax.eq_resolvent_iff hα]
  exact ⟨α⁻¹ • (z - p), mem_subdifferential_charIndicator_singleton_iff.mpr rfl,
    by rw [smul_inv_smul₀ hα.ne', add_sub_cancel]⟩

end SubdifferentialTestFamily

/-! ### Frugal, No-Lifting Resolvent-Splitting Schemes and Fixed-Point Characterization -/

section FrugalNoLiftingCharacterization

/-- Parameter record of a general frugal, no-lifting ($d = 1$) sequentially causal two-resolvent
splitting method evaluating $J_{\alpha A}$ once and $J_{\beta B}$ once per iteration:
$$x_1 = J_{\alpha A}(\kappa_1 z), \qquad x_2 = J_{\beta B}(\mu_0 z + \mu_1 x_1), \qquad
z^+ = \gamma_0 z + \gamma_1 x_1 + \gamma_2 x_2.$$ -/
structure FrugalNoLiftingResolventScheme where
  /-- Step size $\alpha > 0$ for the first operator resolvent $J_{\alpha A}$. -/
  α : ℝ
  /-- Step size $\beta > 0$ for the second operator resolvent $J_{\beta B}$. -/
  β : ℝ
  /-- Positivity of $\alpha$. -/
  hα : 0 < α
  /-- Positivity of $\beta$. -/
  hβ : 0 < β
  /-- Scalar weight $\kappa_1$ applied to the state $z$ before evaluating $J_{\alpha A}$. -/
  κ₁ : ℝ
  /-- Scalar weight $\mu_0$ on $z$ in the input to $J_{\beta B}$. -/
  μ₀ : ℝ
  /-- Scalar weight $\mu_1$ on $x_1$ in the input to $J_{\beta B}$. -/
  μ₁ : ℝ
  /-- Scalar weight $\gamma_0$ on $z$ in the state update $z^+$. -/
  γ₀ : ℝ
  /-- Scalar weight $\gamma_1$ on $x_1$ in the state update $z^+$. -/
  γ₁ : ℝ
  /-- Scalar weight $\gamma_2$ on $x_2$ in the state update $z^+$. -/
  γ₂ : ℝ

/-- First resolvent evaluation $x_1(z) = J_{\alpha A}(\kappa_1 z)$ of a
`FrugalNoLiftingResolventScheme`. -/
@[expose] noncomputable def schemeX1 {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) (A : H → Set H) (z : H) : H :=
  MonotoneOperator.resolvent A S.α (S.κ₁ • z)
/-- Definitional unfolding of `schemeX1`. -/
theorem schemeX1_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) (A : H → Set H) (z : H) :
    schemeX1 S A z = MonotoneOperator.resolvent A S.α (S.κ₁ • z) := rfl
/-- Evaluation rule for `schemeX1`. -/
@[simp, grind =] theorem schemeX1_apply {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) (A : H → Set H) (z : H) :
    schemeX1 S A z = MonotoneOperator.resolvent A S.α (S.κ₁ • z) := rfl

/-- Second resolvent evaluation $x_2(z) = J_{\beta B}(\mu_0 z + \mu_1 x_1(z))$ of a
`FrugalNoLiftingResolventScheme`. -/
@[expose] noncomputable def schemeX2 {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) (A B : H → Set H) (z : H) : H :=
  MonotoneOperator.resolvent B S.β (S.μ₀ • z + S.μ₁ • schemeX1 S A z)
/-- Definitional unfolding of `schemeX2`. -/
theorem schemeX2_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) (A B : H → Set H) (z : H) :
    schemeX2 S A B z = MonotoneOperator.resolvent B S.β (S.μ₀ • z + S.μ₁ • schemeX1 S A z) := rfl
/-- Evaluation rule for `schemeX2`. -/
@[simp, grind =] theorem schemeX2_apply {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) (A B : H → Set H) (z : H) :
    schemeX2 S A B z = MonotoneOperator.resolvent B S.β (S.μ₀ • z + S.μ₁ • schemeX1 S A z) := rfl

/-- Single-step state update $z^+ = \gamma_0 z + \gamma_1 x_1(z) + \gamma_2 x_2(z)$ of a
`FrugalNoLiftingResolventScheme`. -/
@[expose] noncomputable def schemeStep {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) (A B : H → Set H) (z : H) : H :=
  S.γ₀ • z + S.γ₁ • schemeX1 S A z + S.γ₂ • schemeX2 S A B z
/-- Definitional unfolding of `schemeStep`. -/
theorem schemeStep_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) (A B : H → Set H) (z : H) :
    schemeStep S A B z = S.γ₀ • z + S.γ₁ • schemeX1 S A z + S.γ₂ • schemeX2 S A B z := rfl
/-- Evaluation rule for `schemeStep`. -/
@[simp, grind =] theorem schemeStep_apply {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) (A B : H → Set H) (z : H) :
    schemeStep S A B z = S.γ₀ • z + S.γ₁ • schemeX1 S A z + S.γ₂ • schemeX2 S A B z := rfl

/-- Realization of the extended Douglas–Rachford parameters $(\alpha, \beta, \theta)$ ($\alpha,
\beta > 0$) as a `FrugalNoLiftingResolventScheme`. -/
@[expose] noncomputable def edrScheme (α β θ : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    FrugalNoLiftingResolventScheme where
  α := α
  β := β
  hα := hα
  hβ := hβ
  κ₁ := 1
  μ₀ := -(β / α)
  μ₁ := 1 + β / α
  γ₀ := 1
  γ₁ := -θ
  γ₂ := θ

/-- Evaluation of `schemeX1` on `edrScheme` agrees with `edrX1`. -/
theorem schemeX1_edrScheme {H : Type*} [AddCommGroup H] [Module ℝ H]
    {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (A : H → Set H) (z : H) :
    schemeX1 (edrScheme α β θ hα hβ) A z = edrX1 A α z := by
  simp [edrScheme, edrX1_def]

/-- Evaluation of `schemeX2` on `edrScheme` agrees with `edrX2`. -/
theorem schemeX2_edrScheme {H : Type*} [AddCommGroup H] [Module ℝ H]
    {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (A B : H → Set H) (z : H) :
    schemeX2 (edrScheme α β θ hα hβ) A B z = edrX2 A B α β z := by
  simp [edrScheme, edrX2_def, edrX1_def, sub_eq_add_neg, add_comm]

/-- Evaluation of `schemeStep` on `edrScheme` agrees with `edrStep`. -/
theorem schemeStep_edrScheme {H : Type*} [AddCommGroup H] [Module ℝ H]
    {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (A B : H → Set H) (z : H) :
    schemeStep (edrScheme α β θ hα hβ) A B z = edrStep A B α β θ z := by
  rw [schemeStep_def, edrStep_def, schemeX1_edrScheme, schemeX2_edrScheme]
  simp only [edrScheme]
  module

/-- **Fixed-point encoding property** of a `FrugalNoLiftingResolventScheme` over an operator-pair
class $\mathcal{C}$: for every $(A, B) \in \mathcal{C}$, the fixed-point set of `schemeStep S A B`
and the zero set $\mathrm{zer}(A + B)$ are simultaneously nonempty. -/
@[expose] def SatisfiesFixedPointEncoding {H : Type*} [AddCommGroup H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) (C : Set ((H → Set H) × (H → Set H))) : Prop :=
  ∀ A B : H → Set H, (A, B) ∈ C →
    ((Function.fixedPoints (schemeStep S A B)).Nonempty ↔
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty)
/-- Definitional unfolding of `SatisfiesFixedPointEncoding`. -/
theorem satisfiesFixedPointEncoding_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) (C : Set ((H → Set H) × (H → Set H))) :
    SatisfiesFixedPointEncoding S C =
      (∀ A B : H → Set H, (A, B) ∈ C →
        ((Function.fixedPoints (schemeStep S A B)).Nonempty ↔
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty)) := rfl
/-- Characterization of `SatisfiesFixedPointEncoding`. -/
@[simp, grind =] theorem satisfiesFixedPointEncoding_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {S : FrugalNoLiftingResolventScheme} {C : Set ((H → Set H) × (H → Set H))} :
    SatisfiesFixedPointEncoding S C ↔
      ∀ A B : H → Set H, (A, B) ∈ C →
        ((Function.fixedPoints (schemeStep S A B)).Nonempty ↔
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty) := Iff.rfl

/-- Parameter normalization characterizing extended Douglas–Rachford schemes up to invertible
state scaling $\tilde{z} = \kappa_1 z$: $\gamma_0 = 1$, $\gamma_1 = -\gamma_2$,
$\gamma_2 \ne 0$, $\kappa_1 \ne 0$, $\mu_1 = 1 + \beta/\alpha$, and
$\mu_0 = -(\beta/\alpha)\kappa_1$. -/
@[expose] def IsNormalizedEDR (S : FrugalNoLiftingResolventScheme) : Prop :=
  S.γ₀ = 1 ∧ S.γ₁ = -S.γ₂ ∧ S.γ₂ ≠ 0 ∧ S.κ₁ ≠ 0 ∧
    S.μ₁ = 1 + S.β / S.α ∧ S.μ₀ = -(S.β / S.α) * S.κ₁
/-- Definitional unfolding of `IsNormalizedEDR`. -/
theorem isNormalizedEDR_def (S : FrugalNoLiftingResolventScheme) :
    IsNormalizedEDR S =
      (S.γ₀ = 1 ∧ S.γ₁ = -S.γ₂ ∧ S.γ₂ ≠ 0 ∧ S.κ₁ ≠ 0 ∧
        S.μ₁ = 1 + S.β / S.α ∧ S.μ₀ = -(S.β / S.α) * S.κ₁) := rfl
/-- Characterization of `IsNormalizedEDR`. -/
@[simp, grind =] theorem isNormalizedEDR_iff {S : FrugalNoLiftingResolventScheme} :
    IsNormalizedEDR S ↔
      S.γ₀ = 1 ∧ S.γ₁ = -S.γ₂ ∧ S.γ₂ ≠ 0 ∧ S.κ₁ ≠ 0 ∧
        S.μ₁ = 1 + S.β / S.α ∧ S.μ₀ = -(S.β / S.α) * S.κ₁ := Iff.rfl

/-- Every `edrScheme α β θ` with $\alpha, \beta > 0$ and $\theta \ne 0$ satisfies
`IsNormalizedEDR`. -/
theorem isNormalizedEDR_edrScheme {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : θ ≠ 0) :
    IsNormalizedEDR (edrScheme α β θ hα hβ) := by
  simp [IsNormalizedEDR, edrScheme, hθ]

/-- Equivalence of a `FrugalNoLiftingResolventScheme` to the extended Douglas–Rachford splitting
algorithm on $H$ via an invertible scalar state change $\tilde{z} = \kappa z$ ($\kappa \ne 0$). -/
@[expose] def IsEquivalentToEDR (H : Type*) [AddCommGroup H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) : Prop :=
  ∃ κ α' β' θ' : ℝ, κ ≠ 0 ∧ 0 < α' ∧ 0 < β' ∧ θ' ≠ 0 ∧
    ∀ (A B : H → Set H) (z : H),
      schemeX1 S A z = edrX1 A α' (κ • z) ∧
      schemeX2 S A B z = edrX2 A B α' β' (κ • z) ∧
      κ • schemeStep S A B z = edrStep A B α' β' θ' (κ • z)
/-- Definitional unfolding of `IsEquivalentToEDR`. -/
theorem isEquivalentToEDR_def (H : Type*) [AddCommGroup H] [Module ℝ H]
    (S : FrugalNoLiftingResolventScheme) :
    IsEquivalentToEDR H S =
      (∃ κ α' β' θ' : ℝ, κ ≠ 0 ∧ 0 < α' ∧ 0 < β' ∧ θ' ≠ 0 ∧
        ∀ (A B : H → Set H) (z : H),
          schemeX1 S A z = edrX1 A α' (κ • z) ∧
          schemeX2 S A B z = edrX2 A B α' β' (κ • z) ∧
          κ • schemeStep S A B z = edrStep A B α' β' θ' (κ • z)) := rfl
/-- Characterization of `IsEquivalentToEDR`. -/
@[simp, grind =] theorem isEquivalentToEDR_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {S : FrugalNoLiftingResolventScheme} :
    IsEquivalentToEDR H S ↔
      ∃ κ α' β' θ' : ℝ, κ ≠ 0 ∧ 0 < α' ∧ 0 < β' ∧ θ' ≠ 0 ∧
        ∀ (A B : H → Set H) (z : H),
          schemeX1 S A z = edrX1 A α' (κ • z) ∧
          schemeX2 S A B z = edrX2 A B α' β' (κ • z) ∧
          κ • schemeStep S A B z = edrStep A B α' β' θ' (κ • z) := Iff.rfl

/-- Every `IsNormalizedEDR` scheme is equivalent to the extended Douglas–Rachford algorithm on any
real vector space $H$. -/
theorem IsNormalizedEDR.isEquivalentToEDR {S : FrugalNoLiftingResolventScheme}
    (hS : IsNormalizedEDR S) (H : Type*) [AddCommGroup H] [Module ℝ H] :
    IsEquivalentToEDR H S := by
  rcases hS with ⟨hγ₀, hγ₁, hγ₂, hκ₁, hμ₁, hμ₀⟩
  refine ⟨S.κ₁, S.α, S.β, S.κ₁ * S.γ₂, hκ₁, S.hα, S.hβ, mul_ne_zero hκ₁ hγ₂,
    fun A B z ↦ ?_⟩
  have hx1 : schemeX1 S A z = edrX1 A S.α (S.κ₁ • z) := rfl
  have hx2 : schemeX2 S A B z = edrX2 A B S.α S.β (S.κ₁ • z) := by
    rw [schemeX2_def, edrX2_def, schemeX1_def, edrX1_def, hμ₀, hμ₁]
    congr 1; module
  refine ⟨hx1, hx2, ?_⟩
  rw [schemeStep_def, edrStep_def, ← hx1, ← hx2, hγ₀, hγ₁]
  module

/-- Fixed-point solution recovery: if `IsEquivalentToEDR H S`, then at every fixed point
$z^\star$ of `schemeStep S A B` for maximally monotone $(A, B)$, the two resolvent evaluations
agree at a zero of $A + B$. -/
theorem schemeX1_eq_schemeX2_and_mem_zeroSet_of_mem_fixedPoints {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : FrugalNoLiftingResolventScheme} (heq : IsEquivalentToEDR H S)
    {A B : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B) {zStar : H}
    (hz : zStar ∈ Function.fixedPoints (schemeStep S A B)) :
    schemeX1 S A zStar = schemeX2 S A B zStar ∧
      schemeX1 S A zStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B) := by
  rcases heq with ⟨κ, α', β', θ', hκ, hα', hβ', hθ', hrel⟩
  obtain ⟨hx1, hx2, hstep⟩ := hrel A B zStar
  have hfix_edr : κ • zStar ∈ Function.fixedPoints (edrStep A B α' β' θ') := by
    rw [Function.mem_fixedPoints_iff] at hz ⊢
    rw [← hstep, hz]
  have hmem := (mem_fixedPoints_edrStep_iff hθ').mp hfix_edr
  have h12 : edrX1 A α' (κ • zStar) = edrX2 A B α' β' (κ • zStar) := by
    have h2 := (mem_extendedDRFix_iff.mp hmem).2.2
    rw [← edrX2_def] at h2
    exact h2
  refine ⟨hx1.trans (h12.trans hx2.symm), ?_⟩
  rw [hx1]
  exact (mem_zeroSet_opAdd_iff_exists_mem_extendedDRFix hA hB hα' hβ' _).mpr ⟨κ • zStar, hmem⟩

/-- Constrained minimization recovery: at every fixed point $z^\star$ of `schemeStep S (∂f) (∂g)`
for an `IsEquivalentToEDR` scheme and closed proper convex $f, g$, `schemeX1 S (∂f) zStar`
globally minimizes $f + g$. -/
theorem schemeX1_mem_argminSet_of_mem_fixedPoints {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : FrugalNoLiftingResolventScheme}
    (heq : IsEquivalentToEDR H S) {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g) {zStar : H}
    (hz : zStar ∈ Function.fixedPoints
      (schemeStep S (TauCeti.subdifferential (innerₗ H) f)
        (TauCeti.subdifferential (innerₗ H) g))) :
    schemeX1 S (TauCeti.subdifferential (innerₗ H) f) zStar ∈ argminSet (fun x ↦ f x + g x) := by
  obtain ⟨-, hzer⟩ := schemeX1_eq_schemeX2_and_mem_zeroSet_of_mem_fixedPoints heq
    (isMaximalMonotone_subdifferential_of_inGamma0 hf)
    (isMaximalMonotone_subdifferential_of_inGamma0 hg) hz
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hzer
  obtain ⟨u, hu, w, hw, huw⟩ := hzer
  rw [mem_argminSet_iff_forall_le]
  intro y
  have hfy := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hu y
  have hgy := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hw y
  have hsum := add_le_add hfy hgy
  have hlin : (innerₗ H (y - schemeX1 S (TauCeti.subdifferential (innerₗ H) f) zStar) u : EReal) +
      (innerₗ H (y - schemeX1 S (TauCeti.subdifferential (innerₗ H) f) zStar) w : EReal) = 0 := by
    rw [← EReal.coe_add, ← map_add, huw, map_zero, EReal.coe_zero]
  have hreorder : (f (schemeX1 S (TauCeti.subdifferential (innerₗ H) f) zStar) +
        (innerₗ H (y - schemeX1 S (TauCeti.subdifferential (innerₗ H) f) zStar) u : EReal)) +
      (g (schemeX1 S (TauCeti.subdifferential (innerₗ H) f) zStar) +
        (innerₗ H (y - schemeX1 S (TauCeti.subdifferential (innerₗ H) f) zStar) w : EReal)) =
      (f (schemeX1 S (TauCeti.subdifferential (innerₗ H) f) zStar) +
        g (schemeX1 S (TauCeti.subdifferential (innerₗ H) f) zStar)) +
      ((innerₗ H (y - schemeX1 S (TauCeti.subdifferential (innerₗ H) f) zStar) u : EReal) +
        (innerₗ H (y - schemeX1 S (TauCeti.subdifferential (innerₗ H) f) zStar) w : EReal)) := by
    ac_rfl
  rw [hreorder, hlin, add_zero] at hsum
  exact hsum

private lemma satisfiesFixedPointEncoding_maximalMonotone_of_isEquivalentToEDR {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : FrugalNoLiftingResolventScheme} (heq : IsEquivalentToEDR H S) :
    SatisfiesFixedPointEncoding S (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) := by
  rcases heq with ⟨κ, α', β', θ', hκ, hα', hβ', hθ', hrel⟩
  intro A B hAB
  rw [Set.mem_prod, mem_maximalMonotoneSet_iff, mem_maximalMonotoneSet_iff] at hAB
  have hfix_iff : (Function.fixedPoints (schemeStep S A B)).Nonempty ↔
      (Function.fixedPoints (edrStep A B α' β' θ')).Nonempty := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨κ • z, ?_⟩
      rw [Function.mem_fixedPoints_iff] at hz ⊢
      rw [← (hrel A B z).2.2, hz]
    · rintro ⟨w, hw⟩
      refine ⟨κ⁻¹ • w, ?_⟩
      rw [Function.mem_fixedPoints_iff] at hw ⊢
      apply smul_right_injective H hκ
      dsimp only
      rw [(hrel A B (κ⁻¹ • w)).2.2, smul_inv_smul₀ hκ]
      exact hw
  exact hfix_iff.trans
    (nonempty_zeroSet_opAdd_iff_nonempty_fixedPoints_edrStep hAB.1 hAB.2 hα' hβ' hθ').symm

private lemma isNormalizedEDR_of_satisfiesFixedPointEncoding_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {S : FrugalNoLiftingResolventScheme}
    (hfp : SatisfiesFixedPointEncoding S (subdifferentialOpSet H ×ˢ subdifferentialOpSet H)) :
    IsNormalizedEDR S := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hind_mem : ∀ p : H,
      TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator ({p} : Set H)) ∈
        subdifferentialOpSet H := fun p ↦
    ⟨VariationalAnalysis.charIndicator ({p} : Set H),
      inGamma0_charIndicator_singleton p, rfl⟩
  have hind_zer : ∀ p₁ p₂ : H,
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd
        (TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator ({p₁} : Set H)))
        (TauCeti.subdifferential (innerₗ H)
          (VariationalAnalysis.charIndicator ({p₂} : Set H))))).Nonempty ↔
        p₁ = p₂ := fun p₁ p₂ ↦ by
    simp only [Set.Nonempty, MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff,
      mem_subdifferential_charIndicator_singleton_iff]
    exact ⟨fun ⟨_, _, h1, _, h2, _⟩ ↦ h1.symm.trans h2,
      fun h ↦ ⟨p₁, 0, rfl, 0, h, add_zero 0⟩⟩
  have hind_step : ∀ p₁ p₂ z : H,
      schemeStep S
          (TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator ({p₁} : Set H)))
          (TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator ({p₂} : Set H)))
          z =
        S.γ₀ • z + S.γ₁ • p₁ + S.γ₂ • p₂ := fun p₁ p₂ z ↦ by
    rw [schemeStep_def, schemeX2_def, schemeX1_def,
      resolvent_subdifferential_charIndicator_singleton p₁ S.hα,
      resolvent_subdifferential_charIndicator_singleton p₂ S.hβ]
  have hind_fp : ∀ p₁ p₂ : H,
      (∃ z : H, (1 - S.γ₀) • z = S.γ₁ • p₁ + S.γ₂ • p₂) ↔ p₁ = p₂ := fun p₁ p₂ ↦ by
    have henc := hfp _ _ ⟨hind_mem p₁, hind_mem p₂⟩
    rw [hind_zer] at henc
    refine Iff.trans ?_ henc
    simp only [Set.Nonempty, Function.mem_fixedPoints_iff, hind_step]
    refine exists_congr fun z ↦ ?_
    constructor <;> intro h
    · rw [sub_smul, one_smul] at h
      calc S.γ₀ • z + S.γ₁ • p₁ + S.γ₂ • p₂ = S.γ₀ • z + (S.γ₁ • p₁ + S.γ₂ • p₂) := by abel
        _ = S.γ₀ • z + (z - S.γ₀ • z) := by rw [← h]
        _ = z := by abel
    · rw [sub_smul, one_smul]
      calc z - S.γ₀ • z = (S.γ₀ • z + S.γ₁ • p₁ + S.γ₂ • p₂) - S.γ₀ • z := by nth_rw 1 [← h]
        _ = S.γ₁ • p₁ + S.γ₂ • p₂ := by abel
  have hγ₀ : S.γ₀ = 1 := by
    by_contra hne
    have h1m : 1 - S.γ₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have htrue : ∃ z : H, (1 - S.γ₀) • z = S.γ₁ • v + S.γ₂ • 0 :=
      ⟨(1 - S.γ₀)⁻¹ • (S.γ₁ • v + S.γ₂ • 0), smul_inv_smul₀ h1m _⟩
    exact hv ((hind_fp v 0).mp htrue)
  have hind_eq0 : ∀ p₁ p₂ : H, S.γ₁ • p₁ + S.γ₂ • p₂ = 0 ↔ p₁ = p₂ := fun p₁ p₂ ↦ by
    have h := hind_fp p₁ p₂
    simpa [hγ₀, eq_comm] using h
  have hγ₁₂ : S.γ₁ + S.γ₂ = 0 := by
    have h0 : (S.γ₁ + S.γ₂) • v = 0 := by
      rw [add_smul]; exact (hind_eq0 v v).mpr rfl
    exact (smul_eq_zero.mp h0).resolve_right hv
  have hγ₁ : S.γ₁ = -S.γ₂ := eq_neg_of_add_eq_zero_left hγ₁₂
  have hγ₂ : S.γ₂ ≠ 0 := by
    intro h0
    have h1 : S.γ₁ = 0 := by rw [hγ₁, h0, neg_zero]
    have hv0 : v = 0 := (hind_eq0 v 0).mp (by simp [h1, h0])
    exact hv hv0
  have hκ₁ : S.κ₁ ≠ 0 := by
    intro h0
    let A := TauCeti.subdifferential (innerₗ H)
      (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))
    let B := TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator ({v} : Set H))
    have hA_mem : A ∈ subdifferentialOpSet H := ⟨_, inGamma0_halfNormSq, rfl⟩
    have hzer : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty := by
      refine ⟨v, ?_⟩
      rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
      exact ⟨v, mem_subdifferential_halfNormSq_iff.mpr rfl, -v,
        mem_subdifferential_charIndicator_singleton_iff.mpr rfl, add_neg_cancel v⟩
    obtain ⟨z, hz⟩ := (hfp A B ⟨hA_mem, hind_mem v⟩).mpr hzer
    rw [Function.mem_fixedPoints_iff, schemeStep_def, schemeX2_def, schemeX1_def, h0, zero_smul,
      resolvent_subdifferential_halfNormSq S.hα, smul_zero,
      resolvent_subdifferential_charIndicator_singleton v S.hβ, hγ₀, one_smul, hγ₁, neg_smul,
      smul_zero, neg_zero, add_zero, add_eq_left, smul_eq_zero] at hz
    exact hv (hz.resolve_left hγ₂)
  have hlin_mem : ∀ u : H,
      TauCeti.subdifferential (innerₗ H) (fun x : H ↦ (⟪u, x⟫_ℝ : EReal)) ∈
        subdifferentialOpSet H := fun u ↦
    ⟨fun x : H ↦ (⟪u, x⟫_ℝ : EReal), inGamma0_inner u, rfl⟩
  have hlin_zer : ∀ u₁ u₂ : H,
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd
        (TauCeti.subdifferential (innerₗ H) (fun x : H ↦ (⟪u₁, x⟫_ℝ : EReal)))
        (TauCeti.subdifferential (innerₗ H) (fun x : H ↦ (⟪u₂, x⟫_ℝ : EReal))))).Nonempty ↔
        u₁ + u₂ = 0 := fun u₁ u₂ ↦ by
    simp only [Set.Nonempty, MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff,
      mem_subdifferential_inner_iff]
    exact ⟨fun ⟨_, _, hw1, _, hw2, hsum⟩ ↦ by rwa [← hw1, ← hw2],
      fun hsum ↦ ⟨0, u₁, rfl, u₂, rfl, hsum⟩⟩
  have hlin_fp : ∀ u₁ u₂ : H,
      (∃ z : H, (S.μ₀ + (S.μ₁ - 1) * S.κ₁) • z =
          (S.α * (S.μ₁ - 1)) • u₁ + S.β • u₂) ↔
        u₁ + u₂ = 0 := fun u₁ u₂ ↦ by
    have henc := hfp _ _ ⟨hlin_mem u₁, hlin_mem u₂⟩
    rw [hlin_zer] at henc
    refine Iff.trans ?_ henc
    simp only [Set.Nonempty, Function.mem_fixedPoints_iff]
    refine exists_congr fun z ↦ ?_
    rw [schemeStep_def, schemeX2_def, schemeX1_def,
      resolvent_subdifferential_inner _ S.hα, resolvent_subdifferential_inner _ S.hβ,
      hγ₀, one_smul, hγ₁]
    have hstep_rew : z + (-S.γ₂) • (S.κ₁ • z - S.α • u₁) +
        S.γ₂ • (S.μ₀ • z + S.μ₁ • (S.κ₁ • z - S.α • u₁) - S.β • u₂) =
        z + S.γ₂ • ((S.μ₀ + (S.μ₁ - 1) * S.κ₁) • z -
          ((S.α * (S.μ₁ - 1)) • u₁ + S.β • u₂)) := by module
    rw [hstep_rew, add_eq_left, smul_eq_zero, or_iff_right hγ₂, sub_eq_zero]
  have hμ_comb : S.μ₀ + (S.μ₁ - 1) * S.κ₁ = 0 := by
    by_contra hne
    have htrue : ∃ z : H, (S.μ₀ + (S.μ₁ - 1) * S.κ₁) • z =
        (S.α * (S.μ₁ - 1)) • v + S.β • 0 :=
      ⟨(S.μ₀ + (S.μ₁ - 1) * S.κ₁)⁻¹ • ((S.α * (S.μ₁ - 1)) • v + S.β • 0),
        smul_inv_smul₀ hne _⟩
    have hv0 : v + 0 = 0 := (hlin_fp v 0).mp htrue
    rw [add_zero] at hv0
    exact hv hv0
  have hμ_vec : (S.α * (S.μ₁ - 1)) • v + S.β • (-v) = 0 := by
    obtain ⟨z₀, hz₀⟩ := (hlin_fp v (-v)).mpr (add_neg_cancel v)
    simp only [hμ_comb, zero_smul] at hz₀
    exact hz₀.symm
  have hμ₁_sub : S.α * (S.μ₁ - 1) - S.β = 0 := by
    have h0 : (S.α * (S.μ₁ - 1) - S.β) • v = 0 := by
      calc (S.α * (S.μ₁ - 1) - S.β) • v = (S.α * (S.μ₁ - 1)) • v + S.β • (-v) := by module
        _ = 0 := hμ_vec
    exact (smul_eq_zero.mp h0).resolve_right hv
  have hμ₁ : S.μ₁ = 1 + S.β / S.α := by
    have h1 : S.μ₁ - 1 = S.β / S.α := (eq_div_iff S.hα.ne').mpr (by linarith)
    linarith
  have hμ₀ : S.μ₀ = -(S.β / S.α) * S.κ₁ := by
    have h1 : S.μ₁ - 1 = S.β / S.α := by linarith
    rw [h1] at hμ_comb
    linarith
  exact ⟨hγ₀, hγ₁, hγ₂, hκ₁, hμ₁, hμ₀⟩

/-- **Ryu's fixed-point encoding characterization** (four-way equivalence): on any nontrivial
real Hilbert space $H$, the following are equivalent for a `FrugalNoLiftingResolventScheme`:
1. `SatisfiesFixedPointEncoding S (subdifferentialOpSet H ×ˢ subdifferentialOpSet H)`;
2. `SatisfiesFixedPointEncoding S (maximalMonotoneSet H ×ˢ maximalMonotoneSet H)`;
3. `IsNormalizedEDR S`;
4. `IsEquivalentToEDR H S`. -/
theorem frugalNoLifting_fixedPointEncoding_tfae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (S : FrugalNoLiftingResolventScheme) :
    List.TFAE [
      SatisfiesFixedPointEncoding S (subdifferentialOpSet H ×ˢ subdifferentialOpSet H),
      SatisfiesFixedPointEncoding S (maximalMonotoneSet H ×ˢ maximalMonotoneSet H),
      IsNormalizedEDR S,
      IsEquivalentToEDR H S] := by
  tfae_have 1 → 3 := isNormalizedEDR_of_satisfiesFixedPointEncoding_subdifferential
  tfae_have 3 → 4 := fun h ↦ h.isEquivalentToEDR H
  tfae_have 4 → 2 := satisfiesFixedPointEncoding_maximalMonotone_of_isEquivalentToEDR
  tfae_have 2 → 1 := fun h A B hAB ↦
    h A B ⟨subdifferentialOpSet_subset_maximalMonotoneSet H hAB.1,
      subdifferentialOpSet_subset_maximalMonotoneSet H hAB.2⟩
  tfae_finish

/-- On any nontrivial real Hilbert space, a frugal, no-lifting resolvent-splitting scheme satisfies
the fixed-point encoding property over $\partial\mathcal{F} \times \partial\mathcal{F}$ if and
only if it is equivalent to the extended Douglas–Rachford algorithm. -/
theorem satisfiesFixedPointEncoding_subdifferential_iff_isEquivalentToEDR {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (S : FrugalNoLiftingResolventScheme) :
    SatisfiesFixedPointEncoding S (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) ↔
      IsEquivalentToEDR H S :=
  (frugalNoLifting_fixedPointEncoding_tfae S).out 1 4

/-- On any nontrivial real Hilbert space, a frugal, no-lifting resolvent-splitting scheme satisfies
the fixed-point encoding property over $\mathcal{A} \times \mathcal{A}$ if and only if it is
equivalent to the extended Douglas–Rachford algorithm. -/
theorem satisfiesFixedPointEncoding_maximalMonotone_iff_isEquivalentToEDR {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (S : FrugalNoLiftingResolventScheme) :
    SatisfiesFixedPointEncoding S (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) ↔
      IsEquivalentToEDR H S :=
  (frugalNoLifting_fixedPointEncoding_tfae S).out 2 4

/-- Direct parameter equivalence between fixed-point encoding over $\partial\mathcal{F} \times
\partial\mathcal{F}$ and `IsNormalizedEDR`. -/
theorem satisfiesFixedPointEncoding_subdifferential_iff_isNormalizedEDR {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (S : FrugalNoLiftingResolventScheme) :
    SatisfiesFixedPointEncoding S (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) ↔
      IsNormalizedEDR S :=
  (frugalNoLifting_fixedPointEncoding_tfae S).out 1 3

/-- Operator-order symmetry corollary: a scheme evaluating $J_{\alpha B}$ first and
$J_{\beta A}$ second (`fun A B z ↦ schemeStep S B A z`) satisfies the fixed-point encoding
property over $\partial\mathcal{F} \times \partial\mathcal{F}$ if and only if `S` is equivalent
to the extended Douglas–Rachford algorithm (so the swapped update is equivalent to
`edrStep B A α' β' θ'`). -/
theorem satisfiesFixedPointEncoding_swapped_iff_isEquivalentToEDR {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (S : FrugalNoLiftingResolventScheme) :
    (∀ A B : H → Set H, (A, B) ∈ subdifferentialOpSet H ×ˢ subdifferentialOpSet H →
      ((Function.fixedPoints (fun z ↦ schemeStep S B A z)).Nonempty ↔
        (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty)) ↔
      IsEquivalentToEDR H S := by
  have hsymm :
      (∀ A B : H → Set H, (A, B) ∈ subdifferentialOpSet H ×ˢ subdifferentialOpSet H →
        ((Function.fixedPoints (fun z ↦ schemeStep S B A z)).Nonempty ↔
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty)) ↔
        SatisfiesFixedPointEncoding S (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) := by
    constructor
    · intro h A B hAB
      rw [MonotoneOperator.opAdd_comm A B]
      exact h B A ⟨hAB.2, hAB.1⟩
    · intro h A B hAB
      rw [MonotoneOperator.opAdd_comm A B]
      exact h B A ⟨hAB.2, hAB.1⟩
  exact hsymm.trans (satisfiesFixedPointEncoding_subdifferential_iff_isEquivalentToEDR S)

end FrugalNoLiftingCharacterization

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Positive witness: on any nontrivial real Hilbert space, `edrScheme 1 2 (3 / 2)` is a genuine
non-classical ($\alpha \ne \beta$) frugal, no-lifting resolvent scheme satisfying the fixed-point
encoding property over both $\partial\mathcal{F} \times \partial\mathcal{F}$ and
$\mathcal{A} \times \mathcal{A}$. -/
theorem exists_nontrivial_frugalNoLifting_fixedPointEncoding (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ S : FrugalNoLiftingResolventScheme, S.α ≠ S.β ∧
      SatisfiesFixedPointEncoding S (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) ∧
      SatisfiesFixedPointEncoding S (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) ∧
      IsEquivalentToEDR H S := by
  let S := edrScheme 1 2 (3 / 2) zero_lt_one (by norm_num)
  have hnorm : IsNormalizedEDR S :=
    isNormalizedEDR_edrScheme zero_lt_one (by norm_num) (by norm_num)
  refine ⟨S, by norm_num [S, edrScheme], ?_, ?_, hnorm.isEquivalentToEDR H⟩
  · exact (satisfiesFixedPointEncoding_subdifferential_iff_isNormalizedEDR S).mpr hnorm
  · exact ((frugalNoLifting_fixedPointEncoding_tfae S).out 3 2).mp hnorm

/-- Negative witness: a frugal, no-lifting scheme with uncoupled second resolvent ($\mu_1 = 0$)
fails the fixed-point encoding property over $\partial\mathcal{F} \times \partial\mathcal{F}$
on any nontrivial real Hilbert space. -/
theorem exists_nontrivial_frugalNoLifting_not_fixedPointEncoding (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ S : FrugalNoLiftingResolventScheme,
      ¬ SatisfiesFixedPointEncoding S (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) := by
  let S : FrugalNoLiftingResolventScheme :=
    ⟨1, 1, zero_lt_one, zero_lt_one, 1, 0, 0, 1, -1, 1⟩
  refine ⟨S, fun h ↦ ?_⟩
  have hnorm := (satisfiesFixedPointEncoding_subdifferential_iff_isNormalizedEDR S).mp h
  norm_num [IsNormalizedEDR, S] at hnorm

/-- Sharpness of `[Nontrivial H]` in the fixed-point encoding characterization: on the trivial
zero-dimensional Hilbert space `PUnit`, the degenerate scheme with all linear weights `0`
satisfies `SatisfiesFixedPointEncoding` over $\partial\mathcal{F} \times \partial\mathcal{F}$
yet fails `IsNormalizedEDR`. -/
theorem exists_subsingleton_fixedPointEncoding_not_isNormalizedEDR :
    ∃ S : FrugalNoLiftingResolventScheme,
      SatisfiesFixedPointEncoding S
        (subdifferentialOpSet PUnit ×ˢ subdifferentialOpSet PUnit) ∧
      ¬ IsNormalizedEDR S := by
  let S : FrugalNoLiftingResolventScheme :=
    ⟨1, 1, zero_lt_one, zero_lt_one, 0, 0, 0, 0, 0, 0⟩
  refine ⟨S, fun A B hAB ↦ ?_, fun hnorm ↦ by norm_num [IsNormalizedEDR, S] at hnorm⟩
  have h0 : (0 : PUnit) ∈ Function.fixedPoints (schemeStep S A B) := rfl
  have hzer : (0 : PUnit) ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B) := by
    rcases hAB with ⟨⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩⟩
    obtain ⟨xf, hxf⟩ := hf.exists_ne_top
    obtain ⟨xg, hxg⟩ := hg.exists_ne_top
    have hf0 : f 0 ≠ ⊤ := Subsingleton.elim (0 : PUnit) xf ▸ hxf
    have hg0 : g 0 ≠ ⊤ := Subsingleton.elim (0 : PUnit) xg ▸ hxg
    have hsub : ∀ {φ : PUnit → EReal}, VariationalAnalysis.InGamma0 φ → φ 0 ≠ ⊤ →
        (0 : PUnit) ∈ TauCeti.subdifferential (innerₗ PUnit) φ 0 := fun {φ} hφ h0' ↦ by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨hφ.ne_bot 0, h0', fun x' ↦ ?_⟩
      rw [Subsingleton.elim x' (0 : PUnit)]
      simp
    exact ⟨0, hsub hf hf0, 0, hsub hg hg0, rfl⟩
  exact ⟨fun _ ↦ ⟨0, hzer⟩, fun _ ↦ ⟨0, h0⟩⟩

/-- Divergence witness on $\mathcal{A} \times \mathcal{A}$ when `2 ≤ Module.rank ℝ H`: the
parameters $(\alpha, \beta, \theta) = (1, 2, 1)$ lie outside `ryuMonotoneRegion`, and indeed fail
`ConvergesUnconditionally (maximalMonotoneSet H ×ˢ maximalMonotoneSet H)`. -/
theorem exists_nontrivial_maximalMonotone_diverge_of_ne_params {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hrank : (2 : Cardinal) ≤ Module.rank ℝ H) :
    ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∈
        uncondConvRegion (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) ∧
      ((1 : ℝ), (2 : ℝ), (1 : ℝ)) ∉
        uncondConvRegion (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) := by
  rw [uncondConvRegion_maximalMonotone_eq_ryuMonotoneRegion hrank, mem_ryuMonotoneRegion_iff,
    mem_ryuMonotoneRegion_iff]
  refine ⟨⟨zero_lt_one, rfl, zero_lt_one, by norm_num⟩, ?_⟩
  norm_num

end Witnesses

end Papers.arxiv_2511_19637

end
