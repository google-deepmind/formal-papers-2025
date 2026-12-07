module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2508_14736.EnergySetup

import Papers.arxiv_2508_14736.AffineTranslation
import Papers.arxiv_2508_14736.HolderPotentialOscillation
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Interior $C^{1,\alpha}$ Regularity for Hölder-Continuous Potentials

This module completes Section 3, Proposition 3.3 (`\label{holder sigma}`) of *Borderline
regularity in singular free boundary problems* (`arXiv:2508.14736v1`,
`ASTU4-FINAL.tex`, lines 471–510), under standard Lean axioms.

Given an autonomous $\gamma$-Hölder potential $\sigma : \mathbb{R} \to \mathbb{R}$ with
$0 < \gamma < 1$ and seminorm $K_\sigma \ge 0$, every bounded local minimizer
$u \in W^{1,2}(B_1(0))$ of the variational energy functional
$\mathcal{J}(v, \Omega) = \int_\Omega \bigl(\frac{1}{2} \|\nabla v\|^2 + \sigma(v(x))\bigr)\,dx$
admits a $C^{1,\alpha}$ representative on $B_{1/2}(0)$ with exponent
$\alpha = \gamma / (2 - \gamma) \in (0, 1)$ and interior estimate controlled by
$\|u\|_{L^\infty(B_1)} + K_\sigma^{1/(2-\gamma)}$.

## Main declarations (in `namespace Papers.«arxiv-2508.14736»`)

* `exists_contDiffOn_one_holderOnWith_gradient_of_holder_potential` and
  `exists_contDiffOn_one_holderOnWith_gradient_of_bounded_holder_potential`:
  interior $C^{1,\alpha}$ regularity on $B_{1/2}(0)$ for local and global energy minimizers
  (importing the harmonic replacement and Campanato oscillation bounds from
  `Papers.«arxiv-2508.14736».HolderPotentialOscillation`).
* `holderPotentialC1Alpha_witness_zero`, `holderPotentialC1Alpha_witness_const`, and
  `holderPotentialC1Alpha_witness_affine`: zero, constant, and genuinely nonconstant affine
  non-vacuity witnesses.

## Source correspondence

Coverage of `arXiv:2508.14736v1` (`ASTU4-FINAL.tex`), Section 3
(`lines 471–510`):
* Proposition 3.3 (`\label{holder sigma}`, `lines 471–477`):
  `exists_contDiffOn_one_holderOnWith_gradient_of_holder_potential` and
  `exists_contDiffOn_one_holderOnWith_gradient_of_bounded_holder_potential`.

## Formalization notes

* In `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`, Section 3, Proposition 3.3, `\label{holder sigma}`,
  line 474), the interior $C^{1,\alpha}$ bound is written homogeneously as
  $\|u\|_{C^{1,\alpha}(B_{1/2})} \le C \|u\|_{L^\infty(B_1)}$ with implicit dependence on the
  potential data. Because equation `\eqref{Cariri7}` contributes an inhomogeneous term proportional
  to $K_\sigma^{2/(2-\gamma)} R^{d + 2\alpha}$ to the Campanato iteration independently of
  $\|u\|_{L^\infty(B_1)}$, the formalized estimate records the scale-covariant right-hand side
  $C \bigl(\|u\|_{L^\infty(B_1)} + K_\sigma^{1/(2-\gamma)}\bigr)$ with a constant $C > 0$
  depending only on the dimension and $\gamma$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace Topology
open TauCeti TauCeti.MeasureTheory
open scoped ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Interior $C^{1,\alpha}$ regularity on $B_{1/2}(0)$ -/

section C1AlphaRegularity

variable {n : ℕ}

/-- Restriction of `W1p.gradient u` to any measurable subset `s ⊆ ball 0 1` belongs to
`L²(volume.restrict s)`. -/
private lemma memLp_gradient_of_subset_ball_one
    (u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : MeasurableSet s)
    (hsub : s ⊆ Metric.ball 0 1) :
    MemLp (W1p.gradient u :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict s) := by
  have hmem : MemLp (W1p.gradient u :
      EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) 2
      ((volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).restrict s) :=
    (Lp.memLp (W1p.gradient u)).restrict s
  rwa [Measure.restrict_restrict hs, Set.inter_eq_self_of_subset_left hsub] at hmem

/-- Pointwise bound on an open set upgraded from an almost-everywhere bound for a continuous
function. -/
private lemma abs_le_of_continuousOn_of_ae_restrict_le
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M : ℝ}
    (hf : ContinuousOn f U)
    (hae : ∀ᵐ x ∂volume.restrict U, |f x| ≤ M) :
    ∀ x ∈ U, |f x| ≤ M := by
  let V : Set (EuclideanSpace ℝ (Fin (n + 1))) := U ∩ (fun y ↦ |f y|) ⁻¹' Set.Ioi M
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcont : ContinuousAt (fun y ↦ |f y|) x := hf.abs.continuousAt (hU.mem_nhds hx.1)
    exact Filter.inter_mem (hU.mem_nhds hx.1)
      (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2))
  have hV_null : volume V = 0 := by
    have hsub : V ⊆ U := Set.inter_subset_left
    have hres : volume.restrict U V = volume V := by
      rw [Measure.restrict_apply hV_open.measurableSet, Set.inter_eq_self_of_subset_left hsub]
    rw [← hres]
    exact measure_mono_null (fun _ hx ↦ not_le.mpr hx.2) (ae_iff.mp hae)
  have hV_empty : V = ∅ := (hV_open.measure_eq_zero_iff volume).mp hV_null
  intro x hx
  by_contra hlt
  have hxV : x ∈ V := ⟨hx, not_le.mp hlt⟩
  rw [hV_empty] at hxV
  exact hxV

/-- **Interior $C^{1,\alpha}$ regularity for $\gamma$-Hölder potentials**:
for $0 < \gamma < 1$ and $\alpha = \gamma / (2 - \gamma) \in (0, 1)$, there exists a constant
$C > 0$ depending only on the dimension and $\gamma$ such that every bounded local minimizer
$u \in W^{1,2}(B_1(0))$ of `dirichletPotentialEnergy (fun _ ↦ σ)` with a $\gamma$-Hölder
potential $\sigma : \mathbb{R} \to \mathbb{R}$ admits a $C^1$ representative `uRep` on $B_{1/2}(0)$
whose gradient is bounded and $\alpha$-Hölder continuous with constant
$C \bigl(M_u + K_\sigma^{1/(2-\gamma)}\bigr)$. -/
theorem exists_contDiffOn_one_holderOnWith_gradient_of_holder_potential
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {Kσ : ℝ≥0} {M_u : ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        HolderWith Kσ ⟨γ, hγ0.le⟩ σ →
        0 ≤ M_u →
        (∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value u x| ≤ M_u) →
        IsLocalEnergyMinimizer (fun _ ↦ σ) u →
        ∃ uRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
          ContDiffOn ℝ 1 uRep (Metric.ball 0 (1 / 2)) ∧
          (W1p.value u =ᵐ[volume.restrict (Metric.ball 0 (1 / 2))] uRep) ∧
          (∀ x ∈ Metric.ball 0 (1 / 2), |uRep x| ≤ M_u) ∧
          (∀ x ∈ Metric.ball 0 (1 / 2),
            ‖∇ uRep x‖ ≤ C * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ)))) ∧
          HolderOnWith (Real.toNNReal (C * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ)))))
            ⟨γ / (2 - γ), (div_pos hγ0 (by linarith)).le⟩
            (∇ uRep) (Metric.ball 0 (1 / 2)) := by
  obtain ⟨C_osc, hC_osc, hosc_sq⟩ :=
    setIntegral_norm_gradient_sub_setAverage_sq_le_of_holder_potential (n := n) hγ0 hγ1
  obtain ⟨C_grad, hC_grad, hgrad_sq⟩ :=
    setIntegral_norm_gradient_sq_ball_three_quarters_le_of_holder_potential (n := n) hγ0 hγ1
  let α : ℝ := γ / (2 - γ)
  have hα_pos : 0 < α := div_pos hγ0 (by linarith)
  let αNN : ℝ≥0 := ⟨α, hα_pos.le⟩
  have hαNN_pos : (0 : ℝ≥0) < αNN := Subtype.mk_lt_mk.mpr hα_pos
  have hαNN_coe : (αNN : ℝ) = α := rfl
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω : 0 < ω := Metric.measureReal_ball_pos volume 0 one_pos
  let c_M : ℝ := √(C_osc / ω)
  have hc_M : 0 < c_M := Real.sqrt_pos.mpr (div_pos hC_osc hω)
  let ω_q : ℝ := (1 / 4 : ℝ) ^ (n + 1) * ω
  have hω_q : 0 < ω_q := by positivity
  let c_B : ℝ := √(C_grad / ω_q)
  have hc_B : 0 < c_B := Real.sqrt_pos.mpr (div_pos hC_grad hω_q)
  have h1_sub_pos : 0 < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα_pos))
  let C_camp : ℝ := (2 : ℝ) ^ (n + 1) / (1 - (2 : ℝ) ^ (-α))
  have hC_camp : 0 < C_camp := div_pos (by positivity) h1_sub_pos
  let C_norm : ℝ := c_B + C_camp * (c_M * (1 / 4 : ℝ) ^ α)
  let C_hol : ℝ := 2 * (2 : ℝ) ^ α * (C_camp * c_M + c_B * (1 / 4 : ℝ) ^ (-α))
  let C_tot : ℝ := C_norm + C_hol
  have hC_norm : 0 < C_norm := by positivity
  have hC_hol : 0 < C_hol := by positivity
  have hC_tot : 0 < C_tot := add_pos hC_norm hC_hol
  refine ⟨C_tot, hC_tot, fun {σ Kσ M_u u} hσ hMu hu_bdd hu_min ↦ ?_⟩
  let Q : ℝ := M_u + (Kσ : ℝ) ^ (1 / (2 - γ))
  have hQ_nonneg : 0 ≤ Q := add_nonneg hMu (Real.rpow_nonneg (NNReal.coe_nonneg Kσ) _)
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball 0 (1 / 2)
  let f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := W1p.gradient u
  -- Integrability of `f` on `closedBall x (1 / 4)` for `x ∈ ball 0 (1 / 2)`.
  have hf_int : ∀ x ∈ S, IntegrableOn f (closedBall x (1 / 4)) volume := by
    intro x hx
    have hcb_sub : closedBall x (1 / 4) ⊆ Metric.ball 0 1 := fun z hz ↦ by
      rw [Metric.mem_ball] at hx ⊢
      linarith [Metric.mem_closedBall.mp hz, dist_triangle z x 0]
    have : IsFiniteMeasure (volume.restrict (closedBall x (1 / 4))) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    exact (memLp_gradient_of_subset_ball_one u measurableSet_closedBall hcb_sub).integrable
      one_le_two
  -- Mean oscillation decay `⨍_{closedBall x r} ‖f - ⨍ f‖ ≤ (c_M * Q) * r^α` for `0 < r ≤ 1/4`.
  have hf_osc : ∀ x ∈ S, ∀ r, 0 < r → r ≤ 1 / 4 →
      ⨍ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z‖ ≤ (c_M * Q) * r ^ (αNN : ℝ) := by
    intro x hx r hr hr_le
    have hres_eq : volume.restrict (closedBall x r) = volume.restrict (Metric.ball x r) :=
      Measure.restrict_congr_set
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))
          ).addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr.ne')
    have hlhs_eq : (⨍ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z‖) =
        ⨍ y in Metric.ball x r, ‖f y - ⨍ z in Metric.ball x r, f z‖ := by
      simp only [average, hres_eq]
    rw [hlhs_eq, hαNN_coe]
    have hsub_r : Metric.ball x r ⊆ Metric.ball 0 1 := fun z hz ↦ by
      rw [Metric.mem_ball] at hx hz ⊢
      linarith [dist_triangle z x 0]
    have hmem_r := memLp_gradient_of_subset_ball_one u measurableSet_ball hsub_r
    have : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    let g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun y ↦ f y - ⨍ z in Metric.ball x r, f z
    have hg_mem : MemLp g 2 (volume.restrict (Metric.ball x r)) :=
      hmem_r.sub (memLp_const _)
    have hcs := TauCeti.sq_setAverage_norm_le_setAverage_norm_sq
      (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
      (hg_mem.integrable one_le_two) (hg_mem.integrable_norm_pow two_ne_zero)
    have hvol_r : volume.real (Metric.ball x r) = r ^ (n + 1) * ω := by
      rw [(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).addHaar_real_ball_of_pos x hr,
        finrank_euclideanSpace, Fintype.card_fin]
    have hvol_pos : 0 < volume.real (Metric.ball x r) :=
      Metric.measureReal_ball_pos volume x hr
    have hrpow_split : r ^ ((n + 1 : ℝ) + 2 * α) = r ^ (n + 1) * (r ^ α) ^ 2 := by
      rw [Real.rpow_add hr, show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, mul_comm (2 : ℝ) α, Real.rpow_mul hr.le, Real.rpow_two]
    have hphi := hosc_sq hσ hMu hu_bdd hu_min hx hr hr_le
    have havg_sq : ⨍ y in Metric.ball x r, ‖g y‖ ^ 2 ≤ ((c_M * Q) * r ^ α) ^ 2 := by
      rw [setAverage_eq, smul_eq_mul]
      calc (volume.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r, ‖g y‖ ^ 2
          ≤ (volume.real (Metric.ball x r))⁻¹ *
              (C_osc * Q ^ 2 * r ^ ((n + 1 : ℝ) + 2 * α)) :=
              mul_le_mul_of_nonneg_left hphi (by positivity)
        _ = (r ^ (n + 1) * ω)⁻¹ * (C_osc * Q ^ 2 * (r ^ (n + 1) * (r ^ α) ^ 2)) := by
              rw [hvol_r, hrpow_split]
        _ = (C_osc / ω) * Q ^ 2 * (r ^ α) ^ 2 := by
              have hrn_ne : (r ^ (n + 1) : ℝ) ≠ 0 := pow_ne_zero _ hr.ne'
              field_simp [hrn_ne, hω.ne']
        _ = ((c_M * Q) * r ^ α) ^ 2 := by
              dsimp only [c_M]
              rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hC_osc.le hω.le)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hcs.trans havg_sq)
  -- Coarse-scale average bound `‖⨍_{closedBall x (1/4)} f‖ ≤ c_B * Q`.
  have hf_avg : ∀ x ∈ S, ‖⨍ y in closedBall x (1 / 4), f y‖ ≤ c_B * Q := by
    intro x hx
    have hq_pos : (0 : ℝ) < 1 / 4 := by norm_num
    have hres_eq : volume.restrict (closedBall x (1 / 4)) =
        volume.restrict (Metric.ball x (1 / 4)) :=
      Measure.restrict_congr_set
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))
          ).addHaar_closedBall_ae_eq_ball_of_ne_zero x (1 / 4) hq_pos.ne')
    have havg_eq : (⨍ y in closedBall x (1 / 4), f y) = ⨍ y in Metric.ball x (1 / 4), f y := by
      simp only [average, hres_eq]
    rw [havg_eq]
    have hsub_34 : Metric.ball x (1 / 4) ⊆ Metric.ball 0 (3 / 4) := fun z hz ↦ by
      rw [Metric.mem_ball] at hx hz ⊢
      linarith [dist_triangle z x 0]
    have hsub_1 : Metric.ball x (1 / 4) ⊆ Metric.ball 0 1 :=
      hsub_34.trans (Metric.ball_subset_ball (by norm_num))
    have hmem_q := memLp_gradient_of_subset_ball_one u measurableSet_ball hsub_1
    have : IsFiniteMeasure (volume.restrict (Metric.ball x (1 / 4))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hnorm_avg : ‖⨍ y in Metric.ball x (1 / 4), f y‖ ≤
        ⨍ y in Metric.ball x (1 / 4), ‖f y‖ := by
      rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f)
        (inv_nonneg.mpr measureReal_nonneg)
    have hcs := TauCeti.sq_setAverage_norm_le_setAverage_norm_sq
      (measure_ball_pos volume x hq_pos).ne' measure_ball_lt_top.ne
      (hmem_q.integrable one_le_two) (hmem_q.integrable_norm_pow two_ne_zero)
    have hvol_q : volume.real (Metric.ball x (1 / 4)) = ω_q := by
      rw [(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).addHaar_real_ball_of_pos x hq_pos,
        finrank_euclideanSpace, Fintype.card_fin]
    have hint_grad_u : IntegrableOn (fun y ↦ ‖f y‖ ^ 2) (Metric.ball 0 1) volume :=
      integrable_norm_gradient_sq u
    have hint_le : ∫ y in Metric.ball x (1 / 4), ‖f y‖ ^ 2 ≤ C_grad * Q ^ 2 :=
      (setIntegral_mono_set
        (hint_grad_u.mono_set (Metric.ball_subset_ball (by norm_num)))
        (ae_of_all _ fun _ ↦ sq_nonneg _) hsub_34.eventuallySubset).trans
        (hgrad_sq hσ hMu hu_bdd hu_min)
    have havg_sq : (⨍ y in Metric.ball x (1 / 4), ‖f y‖) ^ 2 ≤ (c_B * Q) ^ 2 := by
      refine hcs.trans ?_
      rw [setAverage_eq, smul_eq_mul, hvol_q]
      calc ω_q⁻¹ * ∫ y in Metric.ball x (1 / 4), ‖f y‖ ^ 2
          ≤ ω_q⁻¹ * (C_grad * Q ^ 2) := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (C_grad / ω_q) * Q ^ 2 := by ring
        _ = (c_B * Q) ^ 2 := by
              dsimp only [c_B]
              rw [mul_pow, Real.sq_sqrt (div_nonneg hC_grad.le hω_q.le)]
    exact hnorm_avg.trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) havg_sq)
  -- Apply Campanato's theorem to `G_rep := preciseRepresentative volume f` on `ball 0 (1 / 2)`.
  let G_rep : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    preciseRepresentative volume f
  have hG_hol_raw := holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le
    hαNN_pos (by norm_num : (0 : ℝ) < 1 / 4) hf_int hf_osc hf_avg
  have hhol_const_le :
      Real.toNNReal (2 * 2 ^ (αNN : ℝ) *
        (2 ^ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) / (1 - 2 ^ (-(αNN : ℝ))) * (c_M * Q) +
          c_B * Q * (1 / 4 : ℝ) ^ (-(αNN : ℝ)))) ≤
      Real.toNNReal (C_tot * Q) := by
    apply Real.toNNReal_mono
    rw [finrank_euclideanSpace, Fintype.card_fin, hαNN_coe]
    have heq : 2 * (2 : ℝ) ^ α *
        ((2 : ℝ) ^ (n + 1) / (1 - (2 : ℝ) ^ (-α)) * (c_M * Q) +
          c_B * Q * (1 / 4 : ℝ) ^ (-α)) = C_hol * Q := by
      dsimp only [C_hol, C_camp]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC_norm.le) hQ_nonneg
  have hG_hol : HolderOnWith (Real.toNNReal (C_tot * Q)) αNN G_rep S :=
    hG_hol_raw.mono_const hhol_const_le
  -- Pointwise norm bound on `G_rep` on `ball 0 (1 / 2)`.
  have hG_norm : ∀ x ∈ S, ‖G_rep x‖ ≤ C_tot * Q := by
    intro x hx
    have hdiff := norm_setAverage_closedBall_sub_preciseRepresentative_le hα_pos
      (hf_int x hx) (hf_osc x hx) (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
    rw [finrank_euclideanSpace, Fintype.card_fin] at hdiff
    have htri := norm_sub_le (⨍ y in closedBall x (1 / 4), f y)
      ((⨍ y in closedBall x (1 / 4), f y) - G_rep x)
    rw [sub_sub_cancel] at htri
    calc ‖G_rep x‖
        ≤ ‖⨍ y in closedBall x (1 / 4), f y‖ +
            ‖(⨍ y in closedBall x (1 / 4), f y) - G_rep x‖ := htri
      _ ≤ c_B * Q + C_camp * ((c_M * Q) * (1 / 4 : ℝ) ^ α) := add_le_add (hf_avg x hx) hdiff
      _ = C_norm * Q := by dsimp only [C_norm]; ring
      _ ≤ C_tot * Q := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC_hol.le) hQ_nonneg
  -- Construct a genuine `C¹` representative `uRep` on `ballOpen 0 (1 / 2)`.
  let B_half : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ballOpen 0 (1 / 2)
  have hsub_half : B_half ≤ ballOpen 0 1 := ballOpen_mono (by norm_num)
  let u_half : W1p volume B_half 2 := W1p.restrictL hsub_half u
  have hG_cont : ContinuousOn G_rep (B_half : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    hG_hol.continuousOn hαNN_pos
  have hU_cont : ContinuousOn (fun x ↦ innerSL ℝ (G_rep x))
      (B_half : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (innerSL ℝ).continuous.comp_continuousOn hG_cont
  have hG_ae : f =ᵐ[volume.restrict (Metric.ball 0 (1 / 2))] G_rep :=
    ae_eq_restrict_preciseRepresentative Metric.isOpen_ball
      ((W1p.locallyIntegrableOn_gradient u).mono_set hsub_half)
  have hgrad_half_ae :
      (W1p.gradient u_half :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[
          volume.restrict (B_half : Set (EuclideanSpace ℝ (Fin (n + 1))))] G_rep :=
    (W1p.gradient_restrictL_ae hsub_half u).trans hG_ae
  have hweak : HasWeakFDerivOn volume B_half (W1p.value u_half)
      (fun x ↦ innerSL ℝ (G_rep x)) := by
    refine (W1p.hasWeakFDerivOn u_half).congr_ae_deriv ?_
    filter_upwards [hgrad_half_ae] with x hx
    rw [hx]
  obtain ⟨uRep, huRep_c1, huRep_ae_half, huRep_fderiv⟩ :=
    hweak.exists_contDiffOn_one_ae_eq hU_cont
  have huRep_ae : W1p.value u =ᵐ[volume.restrict (Metric.ball 0 (1 / 2))] uRep :=
    (W1p.value_restrictL_ae hsub_half u).symm.trans huRep_ae_half
  have huRep_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
      |uRep x| ≤ M_u := by
    refine abs_le_of_continuousOn_of_ae_restrict_le Metric.isOpen_ball huRep_c1.continuousOn ?_
    filter_upwards [huRep_ae, ae_restrict_of_ae_restrict_of_subset hsub_half hu_bdd] with x hx1 hx2
    rwa [← hx1]
  have huRep_grad_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
      ∇ uRep x = G_rep x := by
    intro x hx
    have htoDual : toDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) (G_rep x) =
        innerSL ℝ (G_rep x) := by
      rw [toDual_apply_eq_toDualMap_apply, ← toContinuousLinearMap_toDualMap]; rfl
    have hgrad_at : HasGradientAt uRep (G_rep x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, htoDual]
      exact huRep_fderiv x hx
    exact hgrad_at.gradient
  refine ⟨uRep, huRep_c1, huRep_ae, huRep_bdd, ?_, ?_⟩
  · intro x hx; rw [huRep_grad_eq x hx]; exact hG_norm x hx
  · intro x hx y hy; rw [huRep_grad_eq x hx, huRep_grad_eq y hy]; exact hG_hol x hx y hy

/-- Global-minimizer specialization of
`exists_contDiffOn_one_holderOnWith_gradient_of_holder_potential` when the $\gamma$-Hölder
potential $\sigma : \mathbb{R} \to \mathbb{R}$ is globally bounded on $\mathbb{R}$. -/
theorem exists_contDiffOn_one_holderOnWith_gradient_of_bounded_holder_potential
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {Kσ : ℝ≥0} {M_σ M_u : ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        HolderWith Kσ ⟨γ, hγ0.le⟩ σ →
        (∀ t, |σ t| ≤ M_σ) →
        0 ≤ M_u →
        (∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value u x| ≤ M_u) →
        IsEnergyMinimizer (fun _ ↦ σ) u →
        ∃ uRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
          ContDiffOn ℝ 1 uRep (Metric.ball 0 (1 / 2)) ∧
          (W1p.value u =ᵐ[volume.restrict (Metric.ball 0 (1 / 2))] uRep) ∧
          (∀ x ∈ Metric.ball 0 (1 / 2), |uRep x| ≤ M_u) ∧
          (∀ x ∈ Metric.ball 0 (1 / 2),
            ‖∇ uRep x‖ ≤ C * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ)))) ∧
          HolderOnWith (Real.toNNReal (C * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ)))))
            ⟨γ / (2 - γ), (div_pos hγ0 (by linarith)).le⟩
            (∇ uRep) (Metric.ball 0 (1 / 2)) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_contDiffOn_one_holderOnWith_gradient_of_holder_potential (n := n) hγ0 hγ1
  refine ⟨C, hC, fun {σ Kσ M_σ M_u u} hσ hσ_bdd hMu hu_bdd hu_min ↦ ?_⟩
  have hγNN : (0 : ℝ≥0) < ⟨γ, hγ0.le⟩ := Subtype.mk_lt_mk.mpr hγ0
  have hσ_meas : Measurable (Function.uncurry fun (_ : EuclideanSpace ℝ (Fin (n + 1))) ↦ σ) :=
    (hσ.continuous hγNN).measurable.comp measurable_snd
  have hloc : IsLocalEnergyMinimizer (fun _ ↦ σ) u :=
    hu_min.isLocalEnergyMinimizer hσ_meas (fun _ t ↦ hσ_bdd t) (volume_ballOpen_ne_top 0 1)
  exact hmain hσ hMu hu_bdd hloc

end C1AlphaRegularity

/-! ### 2. Non-vacuity witnesses -/

section Witnesses

variable {n : ℕ}

/-- Non-vacuity witness: the zero minimizer for the zero potential on $B_1(0)$ satisfies the
hypotheses and conclusion of `exists_contDiffOn_one_holderOnWith_gradient_of_holder_potential`. -/
theorem holderPotentialC1Alpha_witness_zero {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ uRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 1 uRep (Metric.ball 0 (1 / 2)) ∧
      (∀ x ∈ Metric.ball 0 (1 / 2), uRep x = 0) ∧
      (∀ x ∈ Metric.ball 0 (1 / 2), ∇ uRep x = 0) := by
  obtain ⟨C, -, hmain⟩ :=
    exists_contDiffOn_one_holderOnWith_gradient_of_holder_potential (n := n) hγ0 hγ1
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ballOpen 0 1
  have h0_bdd : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      |W1p.value (0 : W1p volume B₁ 2) x| ≤ 0 := by
    have hval0 : W1p.value (0 : W1p volume B₁ 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
    have hcoe0 : ((0 : Lp ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
        EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)] 0 :=
      Lp.coeFn_zero ℝ 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    filter_upwards [hcoe0] with x hx
    rw [hval0, hx, Pi.zero_apply, abs_zero]
  obtain ⟨uRep, huRep_c1, -, huRep_bdd, huRep_grad, -⟩ :=
    hmain (HolderWith.zero (C := 0) (r := ⟨γ, hγ0.le⟩)) le_rfl h0_bdd
      (isLocalEnergyMinimizer_zero_zero (n := n))
  refine ⟨uRep, huRep_c1, fun x hx ↦ abs_nonpos_iff.mp (huRep_bdd x hx), fun x hx ↦ ?_⟩
  have hgrad0 : ‖∇ uRep x‖ ≤ 0 := by
    have hz : (0 : ℝ) ^ (1 / (2 - γ)) = 0 := Real.zero_rpow (one_div_ne_zero (by linarith))
    have hg := huRep_grad x hx
    rw [NNReal.coe_zero, hz, add_zero, mul_zero] at hg
    exact hg
  exact norm_le_zero_iff.mp hgrad0

/-- Non-vacuity witness with nonzero amplitude: every constant Sobolev function `W1p.const c`
on $B_1(0)$ is a local energy minimizer for the zero potential and yields the constant $C^1$
representative `x ↦ c` on $B_{1/2}(0)$. -/
theorem holderPotentialC1Alpha_witness_const {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∃ uRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        ContDiffOn ℝ 1 uRep (Metric.ball 0 (1 / 2)) ∧
        (∀ x ∈ Metric.ball 0 (1 / 2), uRep x = c) ∧
        (∀ x ∈ Metric.ball 0 (1 / 2), ‖∇ uRep x‖ ≤ C * |c|) := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ballOpen 0 1
  have : IsFiniteMeasure (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 (volume_ballOpen_ne_top 0 1)
  obtain ⟨C, hC, hmain⟩ :=
    exists_contDiffOn_one_holderOnWith_gradient_of_holder_potential (n := n) hγ0 hγ1
  let u : W1p volume B₁ 2 := W1p.const c
  have hu_val_ae : (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
      volume.restrict (Metric.ball 0 1)] fun _ ↦ c := by
    dsimp only [u]; rw [W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))) c
  have hu_bdd : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value u x| ≤ |c| := by
    filter_upwards [hu_val_ae] with x hx; rw [hx]
  have hu_min : IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u := by
    rw [isLocalEnergyMinimizer_iff]
    intro U hU
    rw [isEnergyMinimizer_iff]
    intro v _
    rw [dirichletPotentialEnergy_zero_potential, dirichletPotentialEnergy_zero_potential]
    have hgrad_zero : (∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖W1p.gradient (W1p.restrictL hU u) x‖ ^ 2) = 0 := by
      have hae : (W1p.gradient (W1p.restrictL hU u) :
          EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[
            volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))] 0 := by
        refine (W1p.gradient_restrictL_ae hU u).trans ?_
        have hg0 : W1p.gradient u = 0 := W1p.gradient_const c
        rw [hg0]; exact ae_restrict_of_ae_restrict_of_subset hU (Lp.coeFn_zero _ 2 _)
      have hsq0 : (fun x ↦ ‖W1p.gradient (W1p.restrictL hU u) x‖ ^ 2) =ᵐ[
          volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with x hx
        rw [hx, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
      rw [integral_congr_ae hsq0, setIntegral_const, smul_zero]
    rw [hgrad_zero, mul_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  obtain ⟨uRep, huRep_c1, huRep_ae, -, huRep_grad, -⟩ :=
    hmain (HolderWith.zero (C := 0) (r := ⟨γ, hγ0.le⟩)) (abs_nonneg c) hu_bdd hu_min
  have huRep_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2), uRep x = c := by
    have hae_sub : ∀ᵐ x ∂volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)), |uRep x - c| ≤ 0 := by
      filter_upwards [huRep_ae,
        ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num)) hu_val_ae]
        with x hx1 hx2
      rw [← hx1, hx2, sub_self, abs_zero]
    have hpt := abs_le_of_continuousOn_of_ae_restrict_le Metric.isOpen_ball
      (huRep_c1.continuousOn.sub continuousOn_const) hae_sub
    exact fun x hx ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hpt x hx))
  refine ⟨C, hC, uRep, huRep_c1, huRep_eq, fun x hx ↦ ?_⟩
  have hz : (0 : ℝ) ^ (1 / (2 - γ)) = 0 := Real.zero_rpow (one_div_ne_zero (by linarith))
  have hg := huRep_grad x hx
  rw [NNReal.coe_zero, hz, add_zero] at hg
  exact hg

/-- Non-vacuity witness with genuinely nonconstant representative and nonzero gradient: for any
intercept `c₀ : ℝ` and nonzero slope `p ≠ 0`, the affine Sobolev function `x ↦ c₀ + ⟪p, x⟫_ℝ` on
$B_1(0)$ is a local energy minimizer for the zero potential and yields the $C^{1,\alpha}$
representative `uRep x = c₀ + ⟪p, x⟫_ℝ` with `∇ uRep x = p ≠ 0` on $B_{1/2}(0)$. -/
theorem holderPotentialC1Alpha_witness_affine {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (c₀ : ℝ) {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
      ∃ uRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        ContDiffOn ℝ 1 uRep (Metric.ball 0 (1 / 2)) ∧
        (∀ x ∈ Metric.ball 0 (1 / 2), uRep x = c₀ + ⟪p, x⟫_ℝ) ∧
        (∀ x ∈ Metric.ball 0 (1 / 2), ∇ uRep x = p) ∧
        (∀ x ∈ Metric.ball 0 (1 / 2), ∇ uRep x ≠ 0) ∧
        (∀ x ∈ Metric.ball 0 (1 / 2), ‖∇ uRep x‖ ≤ C * (|c₀| + ‖p‖)) ∧
        HolderOnWith (Real.toNNReal (C * (|c₀| + ‖p‖)))
          ⟨γ / (2 - γ), (div_pos hγ0 (by linarith)).le⟩
          (∇ uRep) (Metric.ball 0 (1 / 2)) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_contDiffOn_one_holderOnWith_gradient_of_holder_potential (n := n) hγ0 hγ1
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ballOpen 0 1
  let u : W1p volume B₁ 2 := affineW1p B₁ (isBounded_ballOpen 0 1) c₀ p
  have hu_val_ae : (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
      volume.restrict (Metric.ball 0 1)] fun x ↦ c₀ + ⟪p, x⟫_ℝ :=
    value_affineW1p_ae B₁ (isBounded_ballOpen 0 1) c₀ p
  have hu_bdd : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value u x| ≤ |c₀| + ‖p‖ := by
    filter_upwards [hu_val_ae, ae_restrict_mem measurableSet_ball] with x hx hx_mem
    rw [hx, Metric.mem_ball, dist_zero_right] at *
    have hx_le : ‖x‖ ≤ 1 := hx_mem.le
    calc |c₀ + ⟪p, x⟫_ℝ|
        ≤ |c₀| + |⟪p, x⟫_ℝ| := abs_add_le _ _
      _ ≤ |c₀| + ‖p‖ * ‖x‖ := by gcongr; exact abs_real_inner_le_norm p x
      _ ≤ |c₀| + ‖p‖ * 1 := by gcongr
      _ = |c₀| + ‖p‖ := by ring
  have hu_min : IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u := by
    rw [isLocalEnergyMinimizer_sub_affineW1p_iff (isBounded_ballOpen 0 1) measurable_const
      (fun _ _ ↦ le_rfl) c₀ p u, sub_self]
    exact isLocalEnergyMinimizer_zero_zero (n := n)
  obtain ⟨uRep, huRep_c1, huRep_ae, -, huRep_grad, huRep_hol⟩ :=
    hmain (HolderWith.zero (C := 0) (r := ⟨γ, hγ0.le⟩)) (by positivity) hu_bdd hu_min
  have huRep_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
      uRep x = c₀ + ⟪p, x⟫_ℝ := by
    have hae_sub : ∀ᵐ x ∂volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)),
        |uRep x - (c₀ + ⟪p, x⟫_ℝ)| ≤ 0 := by
      filter_upwards [huRep_ae,
        ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num)) hu_val_ae]
        with x hx1 hx2
      rw [← hx1, hx2, sub_self, abs_zero]
    have haff_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ c₀ + ⟪p, x⟫_ℝ)
        (Metric.ball 0 (1 / 2)) :=
      continuousOn_const.add (continuous_const.inner continuous_id).continuousOn
    have hpt := abs_le_of_continuousOn_of_ae_restrict_le Metric.isOpen_ball
      (huRep_c1.continuousOn.sub haff_cont) hae_sub
    exact fun x hx ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hpt x hx))
  have huRep_grad_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
      ∇ uRep x = p := by
    intro x hx
    have hev : uRep =ᶠ[𝓝 x] fun y ↦ c₀ + ⟪p, y⟫_ℝ :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) huRep_eq
    have hfd_aff : HasFDerivAt (fun y ↦ c₀ + ⟪p, y⟫_ℝ) (innerSL ℝ p) x :=
      ((innerSL ℝ p).hasFDerivAt (x := x)).const_add c₀
    have htoDual : toDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) p = innerSL ℝ p := by
      rw [toDual_apply_eq_toDualMap_apply, ← toContinuousLinearMap_toDualMap]; rfl
    have hgrad_at : HasGradientAt uRep p x := by
      rw [hasGradientAt_iff_hasFDerivAt, htoDual]
      exact hfd_aff.congr_of_eventuallyEq hev
    exact hgrad_at.gradient
  have hz : (0 : ℝ) ^ (1 / (2 - γ)) = 0 := Real.zero_rpow (one_div_ne_zero (by linarith))
  have hconst_le :
      Real.toNNReal (C * (|c₀| + ‖p‖ + ((0 : ℝ≥0) : ℝ) ^ (1 / (2 - γ)))) ≤
        Real.toNNReal (C * (|c₀| + ‖p‖)) := by
    rw [NNReal.coe_zero, hz, add_zero]
  refine ⟨C, hC, uRep, huRep_c1, huRep_eq, huRep_grad_eq,
    fun x hx ↦ (huRep_grad_eq x hx).symm ▸ hp, fun x hx ↦ ?_,
    huRep_hol.mono_const hconst_le⟩
  have hg := huRep_grad x hx
  rw [NNReal.coe_zero, hz, add_zero] at hg
  exact hg

end Witnesses

end Papers.arxiv_2508_14736

end
