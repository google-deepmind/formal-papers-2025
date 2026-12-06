module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minseok Kim, Yeongjong Kim, Yeoneung Kim,
   "Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models",
   arXiv:2502.19890 (v1), https://arxiv.org/abs/2502.19890, DOI:
   https://doi.org/10.3934/mbe.2025059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19890.ViscosityHJB

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.Gradient

/-!
# Lyapunov Barrier Comparison Principle and Uniqueness of the HJB Viscosity Solution

This module establishes the viscosity comparison principle on $[0, \infty) \times [\mu, \infty)$
and completes **Theorem 1** (`main.tex:185-198`, `\eqref{eq:hj}`) of Kim, Kim, and Kim,
*Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models*
(`arXiv:2502.19890v1`).

## Main declarations

* `Papers.arxiv_2502_19890.nonneg_of_isHJBViscositySupersol`: automatic nonnegativity of
  continuous viscosity supersolutions with nonnegative exit boundary values.
* `Papers.arxiv_2502_19890.hjb_comparison_principle`: viscosity comparison principle on the
  unbounded state domain $[0, \infty) \times [\mu, \infty)$ via a strict Lyapunov inflow/tangency
  barrier and Crandall–Lions variable doubling.
* `Papers.arxiv_2502_19890.minEradicationTimeVec_isUniqueViscositySol`: **Theorem 1**
  (`main.tex:185-198`), proving that the minimum eradication time $u$ is the unique continuous
  viscosity solution to the HJB boundary-value problem.
* `Papers.arxiv_2502_19890.minEradicationTimeVec_viscosity_nonvacuous`: concrete joint
  non-vacuity witness on the experimental parameter regime $(\beta = 2, \gamma = 10, \mu = 0.01)$.

## Source correspondence

* `main.tex` (`arXiv:2502.19890v1`):
  - Section 2.1, Theorem 1 (`main.tex:185-198`, `\eqref{eq:hj}`):
    `hjb_comparison_principle`, `minEradicationTimeVec_isUniqueViscositySol`.
-/

namespace Papers.arxiv_2502_19890

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

public section

/-! ### 5. Lyapunov Barrier, Variable-Doubling Comparison Principle, and Theorem 1 -/

private lemma inner_euclid2 (z w : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, w⟫_ℝ = z 0 * w 0 + z 1 * w 1 := by
  conv_lhs => rw [euclid2_eta z, euclid2_eta w]
  exact inner_stateVec (z 0) (z 1) (w 0) (w 1)

private lemma norm_sq_euclid2 (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclid2]; ring

private lemma continuous_coord (i : Fin 2) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z i := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) = ⇑(coordCLM i) :=
    funext fun z ↦ (coordCLM_apply i z).symm
  rw [heq]; exact (coordCLM i).continuous

private lemma contDiff_coord {n : WithTop ℕ∞} (i : Fin 2) :
    ContDiff ℝ n fun z : EuclideanSpace ℝ (Fin 2) ↦ z i := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) = ⇑(coordCLM i) :=
    funext fun z ↦ (coordCLM_apply i z).symm
  rw [heq]; exact (coordCLM i).contDiff

private lemma hasFDerivAt_coord (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) (coordCLM i) z := by
  have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) = ⇑(coordCLM i) :=
    funext fun w ↦ (coordCLM_apply i w).symm
  rw [heq]; exact (coordCLM i).hasFDerivAt

private lemma abs_coord_le_norm (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i| ≤ ‖z‖ := by
  have hsq : z i ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_euclid2]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg z))

private lemma norm_le_abs_add_abs (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ≤ |z 0| + |z 1| := by
  have hnn : 0 ≤ |z 0| + |z 1| := by positivity
  have hsq : ‖z‖ ^ 2 ≤ (|z 0| + |z 1|) ^ 2 := by
    rw [norm_sq_euclid2]
    have h0 : z 0 ^ 2 = |z 0| ^ 2 := (sq_abs _).symm
    have h1 : z 1 ^ 2 = |z 1| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
  nlinarith [norm_nonneg z]

private noncomputable def posPow4 (s : ℝ) : ℝ :=
  max s 0 ^ 4

private lemma hasDerivAt_posPow4 (s : ℝ) :
    HasDerivAt posPow4 (4 * max s 0 ^ 3) s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hev : posPow4 =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      simp [posPow4, max_eq_right (le_of_lt hu)]
    simpa [max_eq_right hlt.le] using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, zero_pow (by norm_num), mul_zero, hasDerivAt_iff_tendsto]
    have h0 : Tendsto (fun x' : ℝ ↦ |x'| ^ 3) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_abs (G := ℝ)).tendsto 0).pow 3
    refine squeeze_zero (fun _ ↦ by positivity) (fun x' ↦ ?_) h0
    simp only [posPow4, max_self, zero_pow (by norm_num : 4 ≠ 0), sub_zero,
      smul_eq_mul, mul_zero, Real.norm_eq_abs]
    rcases le_or_gt x' 0 with hx' | hx'
    · simp [max_eq_right hx']
    · rw [max_eq_left hx'.le, abs_of_pos hx', abs_of_pos (pow_pos hx' 4)]
      exact le_of_eq (by field_simp [hx'.ne'])
  · have hev : posPow4 =ᶠ[𝓝 s] fun u ↦ u ^ 4 := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      simp [posPow4, max_eq_left (le_of_lt hu)]
    have hd := (hasDerivAt_pow 4 s).congr_of_eventuallyEq hev
    simpa [max_eq_left hgt.le] using hd

private lemma contDiff_one_posPow4 : ContDiff ℝ 1 posPow4 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_posPow4 s).differentiableAt, ?_⟩
  have hder : deriv posPow4 = fun s ↦ 4 * max s 0 ^ 3 :=
    funext fun s ↦ (hasDerivAt_posPow4 s).deriv
  rw [hder]
  exact continuous_const.mul ((continuous_id.max continuous_const).pow 3)

/-- Truncated barrier domain
$W_M = \{z \in [0, \infty) \times [\mu, \infty) :
  z_0 + z_1 < M \wedge (z_1 = \mu \to z_0 \le \gamma / \beta)\}$. -/
private def barrierDomain (β γ μ M : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z 0 ∧ μ ≤ z 1 ∧ z 0 + z 1 < M ∧ (z 1 = μ → z 0 ≤ γ / β)}

/-- Compact simplex $\Delta_M = \{z \in [0, \infty) \times [\mu, \infty) : z_0 + z_1 \le M\}$. -/
private def sirSimplex (μ M : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z 0 ∧ μ ≤ z 1 ∧ z 0 + z 1 ≤ M}

private lemma isCompact_sirSimplex {μ M : ℝ} (hμ : 0 < μ) : IsCompact (sirSimplex μ M) := by
  have hclosed : IsClosed (sirSimplex μ M) := by
    convert ((isClosed_le (f := fun _ ↦ (0 : ℝ)) continuous_const (continuous_coord 0)).inter
      (isClosed_le (f := fun _ ↦ μ) continuous_const (continuous_coord 1))).inter
      (isClosed_le ((continuous_coord 0).add (continuous_coord 1))
        (g := fun _ ↦ M) continuous_const) using 1
    ext z
    simp [sirSimplex, and_assoc]
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max M 0)).of_isClosed_subset
    hclosed fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]
  have hz0_le : z 0 ≤ M := by linarith [hz.2.1, hz.2.2, hμ]
  have hz1_le : z 1 ≤ M := by linarith [hz.1, hz.2.2]
  calc ‖z‖ ≤ |z 0| + |z 1| := norm_le_abs_add_abs z
    _ = z 0 + z 1 := by rw [abs_of_nonneg hz.1, abs_of_nonneg (hμ.le.trans hz.2.1)]
    _ ≤ max M 0 := hz.2.2.trans (le_max_left M 0)

/-- Strict Lyapunov barrier on `barrierDomain β γ μ M`:
$$B_M(z) = \frac{1}{M - z_0 - z_1} +
  \mathbf{1}_{\{z_1 > \mu\}} \frac{\max(z_0 - \gamma / \beta, 0)^4}{z_1 - \mu}.$$ -/
private noncomputable def hjbBarrier (β γ μ M : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (M - z 0 - z 1)⁻¹ + if μ < z 1 then posPow4 (z 0 - γ / β) / (z 1 - μ) else 0

private lemma hjbBarrier_pos {β γ μ M : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ barrierDomain β γ μ M) : 0 < hjbBarrier β γ μ M z := by
  have h1 : 0 < (M - z 0 - z 1)⁻¹ := inv_pos.mpr (by linarith [hz.2.2.1])
  have h2 : 0 ≤ (if μ < z 1 then posPow4 (z 0 - γ / β) / (z 1 - μ) else 0) := by
    split_ifs with hgt
    · exact div_nonneg (pow_nonneg (le_max_right _ _) 4) (sub_pos.mpr hgt).le
    · exact le_rfl
  dsimp only [hjbBarrier]; linarith

private lemma isCompact_barrierSublevel {β γ μ M C : ℝ} (hμ : 0 < μ) (hC : 0 < C) :
    IsCompact {z ∈ barrierDomain β γ μ M | hjbBarrier β γ μ M z ≤ C} := by
  set K := {z ∈ barrierDomain β γ μ M | hjbBarrier β γ μ M z ≤ C}
  have hsub : K ⊆ sirSimplex μ M := fun z hz ↦ ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1.le⟩
  refine (isCompact_sirSimplex hμ).of_isClosed_subset ?_ hsub
  refine IsSeqClosed.isClosed fun zs z hzs hlim ↦ ?_
  have hz0_lim : Tendsto (fun n ↦ zs n 0) atTop (𝓝 (z 0)) :=
    ((continuous_coord 0).tendsto z).comp hlim
  have hz1_lim : Tendsto (fun n ↦ zs n 1) atTop (𝓝 (z 1)) :=
    ((continuous_coord 1).tendsto z).comp hlim
  have hz0 : 0 ≤ z 0 := ge_of_tendsto hz0_lim (.of_forall fun n ↦ (hzs n).1.1)
  have hz1 : μ ≤ z 1 := ge_of_tendsto hz1_lim (.of_forall fun n ↦ (hzs n).1.2.1)
  -- Uniform gap `M - zs n 0 - zs n 1 ≥ C⁻¹`:
  have hgap_seq : ∀ n, C⁻¹ ≤ M - zs n 0 - zs n 1 := fun n ↦ by
    have hb_le : (M - zs n 0 - zs n 1)⁻¹ ≤ C := by
      have hterm2 : 0 ≤ (if μ < zs n 1 then posPow4 (zs n 0 - γ / β) / (zs n 1 - μ) else 0) := by
        split_ifs with hgt
        · exact div_nonneg (pow_nonneg (le_max_right _ _) 4) (sub_pos.mpr hgt).le
        · exact le_rfl
      have htot := (hzs n).2
      dsimp only [hjbBarrier] at htot
      linarith
    exact (inv_le_comm₀ (by linarith [(hzs n).1.2.2.1]) hC).mp hb_le
  have hgap_z : C⁻¹ ≤ M - z 0 - z 1 :=
    ge_of_tendsto ((tendsto_const_nhds.sub hz0_lim).sub hz1_lim) (.of_forall hgap_seq)
  have hsum_lt : z 0 + z 1 < M := by linarith [inv_pos.mpr hC]
  rcases eq_or_lt_of_le hz1 with hz1_eq | hz1_gt
  · -- Case `z 1 = μ`: prove `z 0 ≤ γ / β` by contradiction.
    have hz0_le : z 0 ≤ γ / β := by
      by_contra hgt
      push Not at hgt
      set α : ℝ := (z 0 - γ / β) / 2
      have hα : 0 < α := by dsimp only [α]; linarith
      have hev0 : ∀ᶠ n in atTop, γ / β + α ≤ zs n 0 :=
        hz0_lim.eventually (Ici_mem_nhds (by dsimp only [α]; linarith))
      have hev1 : ∀ᶠ n in atTop, zs n 1 - μ < α ^ 4 / (C + 1) := by
        have hlim_sub : Tendsto (fun n ↦ zs n 1 - μ) atTop (𝓝 0) := by
          simpa [← hz1_eq] using hz1_lim.sub (tendsto_const_nhds (x := μ))
        exact hlim_sub.eventually (Iio_mem_nhds (by positivity))
      obtain ⟨n, hn0, hn1⟩ := (hev0.and hev1).exists
      have hzs1_gt : μ < zs n 1 :=
        lt_of_le_of_ne (hzs n).1.2.1 fun heq ↦
          by linarith [(hzs n).1.2.2.2 heq.symm]
      have hpow_ge : α ^ 4 ≤ posPow4 (zs n 0 - γ / β) := by
        dsimp only [posPow4]
        refine pow_le_pow_left₀ hα.le ?_ 4
        exact le_trans (by linarith) (le_max_left _ _)
      have hdiv_gt : C + 1 < posPow4 (zs n 0 - γ / β) / (zs n 1 - μ) := by
        rw [lt_div_iff₀ (sub_pos.mpr hzs1_gt)]
        have hm := mul_lt_mul_of_pos_left hn1 (by positivity : 0 < C + 1)
        rw [mul_div_cancel₀ _ (by positivity)] at hm
        linarith
      have hbar_n : C + 1 < hjbBarrier β γ μ M (zs n) := by
        dsimp only [hjbBarrier]
        split_ifs with hg
        · have hinv_pos : 0 < (M - zs n 0 - zs n 1)⁻¹ :=
            inv_pos.mpr (by linarith [(hzs n).1.2.2.1])
          linarith
        · exact absurd hzs1_gt hg
      linarith [(hzs n).2]
    refine ⟨⟨hz0, hz1, hsum_lt, fun _ ↦ hz0_le⟩, ?_⟩
    dsimp only [hjbBarrier]
    split_ifs with hg
    · linarith
    · rw [add_zero]
      exact (inv_le_comm₀ (by linarith) hC).mpr hgap_z
  · -- Case `μ < z 1`: `hjbBarrier` is continuous along `zs n → z`.
    refine ⟨⟨hz0, hz1, hsum_lt, fun heq ↦ absurd heq hz1_gt.ne'⟩, ?_⟩
    have hev_gt : ∀ᶠ n in atTop, μ < zs n 1 := hz1_lim.eventually (Ioi_mem_nhds hz1_gt)
    have hlim_bar : Tendsto (fun n ↦ hjbBarrier β γ μ M (zs n)) atTop
        (𝓝 (hjbBarrier β γ μ M z)) := by
      have hcont_lim : Tendsto
          (fun n ↦ (M - zs n 0 - zs n 1)⁻¹ + posPow4 (zs n 0 - γ / β) / (zs n 1 - μ))
          atTop (𝓝 ((M - z 0 - z 1)⁻¹ + posPow4 (z 0 - γ / β) / (z 1 - μ))) := by
        refine (((tendsto_const_nhds.sub hz0_lim).sub hz1_lim).inv₀ (by linarith)).add ?_
        exact ((contDiff_one_posPow4.continuous.tendsto _).comp
          (hz0_lim.sub tendsto_const_nhds)).div (hz1_lim.sub tendsto_const_nhds)
          (sub_pos.mpr hz1_gt).ne'
      have hz_bar : hjbBarrier β γ μ M z =
          (M - z 0 - z 1)⁻¹ + posPow4 (z 0 - γ / β) / (z 1 - μ) := by
        simp [hjbBarrier, hz1_gt]
      rw [hz_bar]
      exact hcont_lim.congr' (hev_gt.mono fun n hn ↦ by simp [hjbBarrier, hn])
    exact le_of_tendsto hlim_bar (.of_forall fun n ↦ (hzs n).2)

private lemma lowerSemicontinuousOn_hjbBarrier {β γ μ M C : ℝ} :
    LowerSemicontinuousOn (hjbBarrier β γ μ M)
      {z ∈ barrierDomain β γ μ M | hjbBarrier β γ μ M z ≤ C} := by
  set K := {z ∈ barrierDomain β γ μ M | hjbBarrier β γ μ M z ≤ C}
  rw [lowerSemicontinuousOn_iff]
  intro z hz a ha
  rcases eq_or_lt_of_le hz.1.2.1 with hz1_eq | hz1_gt
  · have hbar_z : hjbBarrier β γ μ M z = (M - z 0 - z 1)⁻¹ := by
      dsimp only [hjbBarrier]
      split_ifs with hg
      · linarith
      · rw [add_zero]
    rw [hbar_z] at ha
    have hc1 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (M - w 0 - w 1)⁻¹) z :=
      ((continuousAt_const.sub (continuous_coord 0).continuousAt).sub
        (continuous_coord 1).continuousAt).inv₀ (by simp only [Pi.sub_apply]; linarith [hz.1.2.2.1])
    filter_upwards [(hc1.eventually (Ioi_mem_nhds ha)).filter_mono nhdsWithin_le_nhds] with w hw
    have h2 : 0 ≤ (if μ < w 1 then posPow4 (w 0 - γ / β) / (w 1 - μ) else 0) := by
      split_ifs with hgt
      · exact div_nonneg (pow_nonneg (le_max_right _ _) 4) (sub_pos.mpr hgt).le
      · exact le_rfl
    dsimp only [hjbBarrier]; linarith
  · have hopen : {w : EuclideanSpace ℝ (Fin 2) | μ < w 1 ∧ w 0 + w 1 < M} ∈ 𝓝 z :=
      ((isOpen_lt continuous_const (continuous_coord 1)).inter
        (isOpen_lt ((continuous_coord 0).add (continuous_coord 1)) continuous_const)).mem_nhds
        ⟨hz1_gt, hz.1.2.2.1⟩
    have hc : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (M - w 0 - w 1)⁻¹ + posPow4 (w 0 - γ / β) / (w 1 - μ)) z := by
      refine (((continuousAt_const.sub (continuous_coord 0).continuousAt).sub
        (continuous_coord 1).continuousAt).inv₀
          (by simp only [Pi.sub_apply]; linarith [hz.1.2.2.1])).add ?_
      exact (contDiff_one_posPow4.continuous.continuousAt.comp
        ((continuous_coord 0).continuousAt.sub continuousAt_const)).div
        ((continuous_coord 1).continuousAt.sub continuousAt_const)
        (sub_pos.mpr hz1_gt).ne'
    have hbar_cont : ContinuousAt (hjbBarrier β γ μ M) z :=
      hc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hopen fun w hw ↦ by
        simp [hjbBarrier, hw.1])
    exact (hbar_cont.eventually (Ioi_mem_nhds ha)).filter_mono nhdsWithin_le_nhds

/-- Smoothness (`C^1`) and explicit gradient formula for `hjbBarrier` on the open region
$\Omega \cap \{z_0 + z_1 < M\}$, together with strict Lyapunov decay along all SIR velocities. -/
private lemma contDiffAt_and_lyapunov_hjbBarrier {β γ μ M : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sirOpenDomain μ) (hsum : z 0 + z 1 < M) :
    ContDiffAt ℝ 1 (hjbBarrier β γ μ M) z ∧
      ∀ c ∈ Icc (0 : ℝ) 1, ⟪sirConstVel β γ c z, ∇ (hjbBarrier β γ μ M) z⟫_ℝ < 0 := by
  rw [mem_sirOpenDomain_iff] at hz
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {w | μ < w 1 ∧ w 0 + w 1 < M}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_coord 1)).inter
      (isOpen_lt ((continuous_coord 0).add (continuous_coord 1)) continuous_const)
  have hzU : z ∈ U := ⟨hz.2, hsum⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w ↦ (M - w 0 - w 1)⁻¹ + posPow4 (w 0 - γ / β) / (w 1 - μ)
  have heq_U : hjbBarrier β γ μ M =ᶠ[𝓝 z] g :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hzU) fun w hw ↦ by simp [hjbBarrier, g, hw.1]
  have hg_cd : ContDiffAt ℝ 1 g z := by
    have hc1 : ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ (M - w 0 - w 1)⁻¹) z :=
      ((contDiffAt_const.sub (contDiff_coord 0).contDiffAt).sub
        (contDiff_coord 1).contDiffAt).inv (by linarith)
    have hc2 : ContDiffAt ℝ 1
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ posPow4 (w 0 - γ / β) / (w 1 - μ)) z :=
      (contDiff_one_posPow4.contDiffAt.comp z
        ((contDiff_coord 0).contDiffAt.sub contDiffAt_const)).div
        ((contDiff_coord 1).contDiffAt.sub contDiffAt_const) (sub_pos.mpr hz.2).ne'
    exact hc1.add hc2
  have hbar_cd : ContDiffAt ℝ 1 (hjbBarrier β γ μ M) z := hg_cd.congr_of_eventuallyEq heq_U
  -- Compute exact `HasGradientAt` at `z`:
  set dM := M - z 0 - z 1
  have hdM : 0 < dM := by dsimp only [dM]; linarith
  set dy := z 1 - μ
  have hdy : 0 < dy := sub_pos.mpr hz.2
  set gx : ℝ := (dM ^ 2)⁻¹ + 4 * max (z 0 - γ / β) 0 ^ 3 / dy
  set gy : ℝ := (dM ^ 2)⁻¹ - posPow4 (z 0 - γ / β) / dy ^ 2
  have hg_fderiv : HasFDerivAt g (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (stateVec gx gy)) z := by
    have hd0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (coordCLM 0) z :=
      (hasFDerivAt_coord 0 z)
    have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (coordCLM 1) z :=
      (hasFDerivAt_coord 1 z)
    have hterm1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (M - w 0 - w 1)⁻¹)
        ((dM ^ 2)⁻¹ • (coordCLM 0 + coordCLM 1)) z := by
      have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ M - w 0 - w 1)
          (0 - coordCLM 0 - coordCLM 1) z :=
        ((hasFDerivAt_const M z).sub hd0).sub hd1
      exact ((hasDerivAt_inv hdM.ne').comp_hasFDerivAt z hsub).congr_fderiv (by
        ext v; simp [coordCLM_apply, dM]; ring)
    have hnum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ posPow4 (w 0 - γ / β))
        ((4 * max (z 0 - γ / β) 0 ^ 3) • coordCLM 0) z := by
      have hc := (hasDerivAt_posPow4 (z 0 - γ / β)).comp_hasFDerivAt z (hd0.sub_const (γ / β))
      exact hc.congr_fderiv (by ext v; simp [coordCLM_apply])
    have hden_inv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1 - μ)⁻¹)
        ((-(dy ^ 2)⁻¹) • coordCLM 1) z := by
      have hden : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 - μ) (coordCLM 1) z :=
        hd1.sub_const μ
      exact ((hasDerivAt_inv hdy.ne').comp_hasFDerivAt z hden).congr_fderiv (by
        ext v; simp [coordCLM_apply, dy])
    have hterm2 := (hnum.mul hden_inv).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (div_eq_mul_inv (posPow4 (w 0 - γ / β)) (w 1 - μ)).symm)
    refine (hterm1.add hterm2).congr_fderiv ?_
    ext v
    have hdy_eq : z 1 - μ = dy := rfl
    simp only [add_apply, smul_apply, coordCLM_apply, smul_eq_mul,
      toDual_apply_apply, inner_euclid2, stateVec_zero, stateVec_one, hdy_eq, gx, gy]
    field_simp [hdy.ne']
    ring
  have hbar_grad : ∇ (hjbBarrier β γ μ M) z = stateVec gx gy :=
    (hasGradientAt_iff_hasFDerivAt.mpr (hg_fderiv.congr_of_eventuallyEq heq_U)).gradient
  refine ⟨hbar_cd, fun c hc ↦ ?_⟩
  rw [hbar_grad, inner_euclid2]
  simp only [sirConstVel_zero_coord, sirConstVel_one_coord, stateVec_zero, stateVec_one]
  -- Split into term 1 (`(dM^2)⁻¹ * (-c * z 0 - γ * z 1) < 0`) and term 2 (`≤ 0`):
  have hpart1 : (-β * z 0 * z 1 - c * z 0) * (dM ^ 2)⁻¹ +
      (β * z 0 * z 1 - γ * z 1) * (dM ^ 2)⁻¹ < 0 := by
    have heq : (-β * z 0 * z 1 - c * z 0) * (dM ^ 2)⁻¹ +
        (β * z 0 * z 1 - γ * z 1) * (dM ^ 2)⁻¹ = (-c * z 0 - γ * z 1) * (dM ^ 2)⁻¹ := by ring
    rw [heq]
    refine mul_neg_of_neg_of_pos ?_ (inv_pos.mpr (sq_pos_of_pos hdM))
    have hcz0 : 0 ≤ c * z 0 := mul_nonneg hc.1 hz.1.le
    have hgz1 : 0 < γ * z 1 := mul_pos hγ (hμ.trans hz.2)
    linarith
  have hpart2 : (-β * z 0 * z 1 - c * z 0) * (4 * max (z 0 - γ / β) 0 ^ 3 / dy) -
      (β * z 0 * z 1 - γ * z 1) * (posPow4 (z 0 - γ / β) / dy ^ 2) ≤ 0 := by
    rcases le_or_gt (z 0) (γ / β) with hle | hgt
    · have hm0 : max (z 0 - γ / β) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
      simp [posPow4, hm0]
    · have hm_pos : 0 < max (z 0 - γ / β) 0 := lt_of_lt_of_le (sub_pos.mpr hgt) (le_max_left _ _)
      have ht_a : (-β * z 0 * z 1 - c * z 0) * (4 * max (z 0 - γ / β) 0 ^ 3 / dy) ≤ 0 := by
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have hcz0 : 0 ≤ c * z 0 := mul_nonneg hc.1 hz.1.le
        have hbz : 0 < β * z 0 * z 1 := mul_pos (mul_pos hβ hz.1) (hμ.trans hz.2)
        linarith
      have ht_b : 0 ≤ (β * z 0 * z 1 - γ * z 1) * (posPow4 (z 0 - γ / β) / dy ^ 2) := by
        refine mul_nonneg ?_ (div_nonneg (pow_nonneg (le_max_right _ _) 4) (sq_nonneg dy))
        have hm := mul_lt_mul_of_pos_left hgt hβ
        rw [mul_div_cancel₀ γ hβ.ne'] at hm
        nlinarith [hμ.trans hz.2]
      linarith
  dsimp only [gx, gy]
  linarith

/-- Every continuous viscosity supersolution of $\mathcal{D}[v] = 1$ on
$[0, \infty) \times [\mu, \infty)$ that is nonnegative on the Dirichlet boundary
$\Gamma_D = (\{0\} \times [\mu, \infty)) \cup ([0, \gamma / \beta] \times \{\mu\})$ is nonnegative
everywhere on $[0, \infty) \times [\mu, \infty)$. -/
theorem nonneg_of_isHJBViscositySupersol {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv_cont : ContinuousOn v (sirClosedDomain μ))
    (hv_sup : IsHJBViscositySupersol β γ μ v)
    (hv_bdry : ∀ z ∈ sirDirichletBoundary β γ μ, 0 ≤ v z) :
    ∀ z ∈ sirClosedDomain μ, 0 ≤ v z := by
  intro z_init hz_init
  rw [isHJBViscositySupersol_def] at hv_sup
  have hz_init_c := mem_sirClosedDomain_iff.mp hz_init
  by_contra hneg_init
  push Not at hneg_init
  -- Perturb into `sirOpenDomain μ` using `hv_cont`:
  obtain ⟨z₀, hz₀_open, hv_z₀_neg⟩ : ∃ z₀ ∈ sirOpenDomain μ, v z₀ < 0 := by
    have hev := (hv_cont z_init hz_init).eventually (Iio_mem_nhds hneg_init)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr, hball⟩ := hev
    let z' := stateVec (z_init 0 + r / 3) (z_init 1 + r / 3)
    have hz'_open : z' ∈ sirOpenDomain μ := mem_sirOpenDomain_iff.mpr
      ⟨by simp [z']; linarith [hz_init_c.1], by simp [z']; linarith [hz_init_c.2]⟩
    have hdist : dist z' z_init < r := by
      rw [dist_eq_norm]
      calc ‖z' - z_init‖ ≤ |(z' - z_init) 0| + |(z' - z_init) 1| := norm_le_abs_add_abs _
        _ = r / 3 + r / 3 := by
            simp only [z', PiLp.sub_apply, stateVec_zero, stateVec_one, add_sub_cancel_left,
              abs_of_pos (by positivity : 0 < r / 3)]
        _ < r := by linarith
    exact ⟨z', hz'_open, hball hdist (sirOpenDomain_subset_sirClosedDomain μ hz'_open)⟩
  have hz₀_c := mem_sirOpenDomain_iff.mp hz₀_open
  set σ : ℝ := -v z₀ / 2
  have hσ : 0 < σ := by dsimp only [σ]; linarith
  set M : ℝ := z₀ 0 + z₀ 1 + 2
  have hz₀_W : z₀ ∈ barrierDomain β γ μ M :=
    ⟨hz₀_c.1.le, hz₀_c.2.le, by dsimp only [M]; linarith,
      fun heq ↦ absurd heq hz₀_c.2.ne'⟩
  have hbar_z₀_pos := hjbBarrier_pos hz₀_W
  set δ : ℝ := σ / hjbBarrier β γ μ M z₀
  have hδ : 0 < δ := div_pos hσ hbar_z₀_pos
  -- Upper bound on `-v` over compact `sirSimplex μ M`:
  obtain ⟨w_top, _, hw_top⟩ := (isCompact_sirSimplex (M := M) hμ).exists_isMaxOn
    ⟨z₀, hz₀_c.1.le, hz₀_c.2.le, by dsimp only [M]; linarith⟩
    (hv_cont.neg.mono fun _ hw ↦ mem_sirClosedDomain_iff.mpr ⟨hw.1, hw.2.1⟩)
  set S₀ : ℝ := max (-v w_top) (2 * σ) + 1
  have hS₀_gt : σ < S₀ := by linarith [le_max_right (-v w_top) (2 * σ)]
  set C : ℝ := (S₀ - σ) / δ
  have hC : 0 < C := div_pos (by linarith) hδ
  set K := {w ∈ barrierDomain β γ μ M | hjbBarrier β γ μ M w ≤ C}
  have hz₀_K : z₀ ∈ K := by
    refine ⟨hz₀_W, ?_⟩
    have h1 : σ ≤ S₀ - σ := by linarith [le_max_right (-v w_top) (2 * σ)]
    calc hjbBarrier β γ μ M z₀ = σ / δ := by dsimp only [δ]; field_simp [hbar_z₀_pos.ne']
      _ ≤ (S₀ - σ) / δ := div_le_div_of_nonneg_right h1 hδ.le
  -- Maximize `-v - δ • hjbBarrier` on `K`:
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ -v w - δ * hjbBarrier β γ μ M w
  have hK_sub : K ⊆ sirClosedDomain μ :=
    fun _ hw ↦ mem_sirClosedDomain_iff.mpr ⟨hw.1.1, hw.1.2.1⟩
  have hΦ_usc : UpperSemicontinuousOn Φ K := by
    have h1 : UpperSemicontinuousOn (fun w ↦ -v w) K :=
      (hv_cont.mono hK_sub).neg.upperSemicontinuousOn
    have h2 : UpperSemicontinuousOn (fun w ↦ -(δ * hjbBarrier β γ μ M w)) K := by
      rw [upperSemicontinuousOn_iff]
      intro w hw a ha
      have ha' : -a / δ < hjbBarrier β γ μ M w := by
        rw [div_lt_iff₀ hδ]; linarith
      filter_upwards [lowerSemicontinuousOn_hjbBarrier w hw (-a / δ) ha'] with u hu
      have hm := mul_lt_mul_of_pos_left hu hδ
      have hsimp : δ * (-a / δ) = -a := mul_div_cancel₀ (-a) hδ.ne'
      linarith
    simpa only [Φ, sub_eq_add_neg] using h1.add h2
  obtain ⟨w_star, hw_star_K, hw_max⟩ :=
    hΦ_usc.exists_isMaxOn ⟨z₀, hz₀_K⟩ (isCompact_barrierSublevel hμ hC)
  have hΦ_z₀ : Φ z₀ = σ := by
    dsimp only [Φ, δ, σ]
    rw [div_mul_cancel₀ _ hbar_z₀_pos.ne']; ring
  have hΦ_star_ge : σ ≤ Φ w_star := hΦ_z₀ ▸ hw_max hz₀_K
  -- Moreover `Φ w ≤ Φ w_star` for ALL `w ∈ barrierDomain β γ μ M`!
  have hw_global : ∀ w ∈ barrierDomain β γ μ M, Φ w ≤ Φ w_star := by
    intro w hw
    by_cases hwC : hjbBarrier β γ μ M w ≤ C
    · exact hw_max ⟨hw, hwC⟩
    · push Not at hwC
      have hvw_le : -v w ≤ S₀ := by
        have hm : -v w ≤ -v w_top := hw_top ⟨hw.1, hw.2.1, hw.2.2.1.le⟩
        linarith [le_max_left (-v w_top) (2 * σ)]
      have hdb_gt : S₀ - σ < δ * hjbBarrier β γ μ M w := by
        have hm := mul_lt_mul_of_pos_left hwC hδ
        dsimp only [C] at hm
        rwa [mul_div_cancel₀ _ hδ.ne'] at hm
      dsimp only [Φ]; linarith
  -- `w_star` cannot lie outside `sirOpenDomain μ` (else `Φ w_star < 0`):
  have hw_open : w_star ∈ sirOpenDomain μ := by
    rw [mem_sirOpenDomain_iff]
    refine ⟨lt_of_le_of_ne hw_star_K.1.1 (fun h0 ↦ ?_),
      lt_of_le_of_ne hw_star_K.1.2.1 (fun h1 ↦ ?_)⟩
    · have hbd : w_star ∈ sirDirichletBoundary β γ μ :=
        mem_sirDirichletBoundary_iff.mpr (Or.inl ⟨h0.symm, hw_star_K.1.2.1⟩)
      have hv_nn := hv_bdry w_star hbd
      have hb_pos := hjbBarrier_pos hw_star_K.1
      dsimp only [Φ] at hΦ_star_ge
      nlinarith
    · have hbd : w_star ∈ sirDirichletBoundary β γ μ :=
        mem_sirDirichletBoundary_iff.mpr
          (Or.inr ⟨hw_star_K.1.1, hw_star_K.1.2.2.2 h1.symm, h1.symm⟩)
      have hv_nn := hv_bdry w_star hbd
      have hb_pos := hjbBarrier_pos hw_star_K.1
      dsimp only [Φ] at hΦ_star_ge
      nlinarith
  have hw_open_c := mem_sirOpenDomain_iff.mp hw_open
  -- Smooth test function `ψ(w) := v(w_star) - δ * (B(w) - B(w_star))` touches `v` from below!
  obtain ⟨hbar_cd, hlyap⟩ :=
    contDiffAt_and_lyapunov_hjbBarrier hβ hγ hμ hw_open hw_star_K.1.2.2.1
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w ↦ v w_star - δ * (hjbBarrier β γ μ M w - hjbBarrier β γ μ M w_star)
  have hψ_cd : ContDiffAt ℝ 1 ψ w_star :=
    contDiffAt_const.sub (contDiffAt_const.mul (hbar_cd.sub contDiffAt_const))
  have hψ_tb : TauCeti.PDE.TouchesFromBelowOn (sirOpenDomain μ) v ψ w_star := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff]
    refine ⟨hw_open, by simp [ψ], ?_⟩
    have hopen_sub : {w : EuclideanSpace ℝ (Fin 2) | w ∈ sirOpenDomain μ ∧ w 0 + w 1 < M} ∈
        𝓝[sirOpenDomain μ] w_star :=
      mem_nhdsWithin_of_mem_nhds (((isOpen_sirOpenDomain μ).inter
        (isOpen_lt ((continuous_coord 0).add (continuous_coord 1)) continuous_const)).mem_nhds
        ⟨hw_open, hw_star_K.1.2.2.1⟩)
    filter_upwards [hopen_sub] with w hw
    have hw_c := mem_sirOpenDomain_iff.mp hw.1
    have hw_W : w ∈ barrierDomain β γ μ M :=
      ⟨hw_c.1.le, hw_c.2.le, hw.2, fun heq ↦ absurd heq hw_c.2.ne'⟩
    have hle := hw_global w hw_W
    dsimp only [Φ, ψ] at hle ⊢
    linarith
  have hψ_grad : ∇ ψ w_star = (-δ) • ∇ (hjbBarrier β γ μ M) w_star := by
    have hg1 : HasGradientAt (hjbBarrier β γ μ M) (∇ (hjbBarrier β γ μ M) w_star) w_star :=
      (hbar_cd.differentiableAt one_ne_zero).hasGradientAt
    have hg_tot : HasGradientAt ψ ((-δ) • ∇ (hjbBarrier β γ μ M) w_star) w_star := by
      rw [hasGradientAt_iff_hasFDerivAt] at hg1 ⊢
      refine ((hasFDerivAt_const (v w_star) w_star).sub
        ((hg1.sub (hasFDerivAt_const _ w_star)).const_mul δ)).congr_fderiv ?_
      ext u; simp [smul_eq_mul]
    exact hg_tot.gradient
  have hsup_ineq := hv_sup w_star hw_open ψ hψ_cd hψ_tb
  rw [hψ_grad, hjbHamiltonian_eq_max β γ hw_open_c.1.le] at hsup_ineq
  have hneg_max : max ⟪-sirConstVel β γ 0 w_star, (-δ) • ∇ (hjbBarrier β γ μ M) w_star⟫_ℝ
      ⟪-sirConstVel β γ 1 w_star, (-δ) • ∇ (hjbBarrier β γ μ M) w_star⟫_ℝ < 0 := by
    refine max_lt ?_ ?_
    · rw [inner_neg_left, real_inner_smul_right]
      linarith [mul_neg_of_pos_of_neg hδ (hlyap 0 ⟨le_rfl, zero_le_one⟩)]
    · rw [inner_neg_left, real_inner_smul_right]
      linarith [mul_neg_of_pos_of_neg hδ (hlyap 1 ⟨zero_le_one, le_rfl⟩)]
  linarith

/-- **Viscosity Comparison Principle** on $[0, \infty) \times [\mu, \infty)$:
if $v_1$ is a continuous viscosity subsolution of $\mathcal{D}[v_1] \le 1$, $v_2$ is a continuous
viscosity supersolution of $\mathcal{D}[v_2] \ge 1$, and $v_1 \le v_2$ with $0 \le v_2$ on the
exit boundary $\Gamma_D = (\{0\} \times [\mu, \infty)) \cup ([0, \gamma / \beta] \times \{\mu\})$,
then $v_1 \le v_2$ everywhere on $[0, \infty) \times [\mu, \infty)$. -/
theorem hjb_comparison_principle {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv₁_cont : ContinuousOn v₁ (sirClosedDomain μ))
    (hv₂_cont : ContinuousOn v₂ (sirClosedDomain μ))
    (hv₁_sub : IsHJBViscositySubsol β γ μ v₁)
    (hv₂_sup : IsHJBViscositySupersol β γ μ v₂)
    (hbdry_le : ∀ z ∈ sirDirichletBoundary β γ μ, v₁ z ≤ v₂ z)
    (hbdry_nn : ∀ z ∈ sirDirichletBoundary β γ μ, 0 ≤ v₂ z) :
    ∀ z ∈ sirClosedDomain μ, v₁ z ≤ v₂ z := by
  have hv₂_nn : ∀ z ∈ sirClosedDomain μ, 0 ≤ v₂ z :=
    nonneg_of_isHJBViscositySupersol hβ hγ hμ hv₂_cont hv₂_sup hbdry_nn
  rw [isHJBViscositySubsol_def] at hv₁_sub
  rw [isHJBViscositySupersol_def] at hv₂_sup
  intro z_init hz_init
  have hz_init_c := mem_sirClosedDomain_iff.mp hz_init
  -- Suffices to show `θ * v₁ z_init ≤ v₂ z_init` for every `θ ∈ (0, 1)`:
  have htheta_all : ∀ θ ∈ Ioo (0 : ℝ) 1, θ * v₁ z_init ≤ v₂ z_init := by
    intro θ hθ
    by_contra hgt_init
    push Not at hgt_init
    -- Perturb into `sirOpenDomain μ` by continuity of `θ • v₁ - v₂`:
    obtain ⟨z₀, hz₀_open, hz₀_gt⟩ : ∃ z₀ ∈ sirOpenDomain μ, v₂ z₀ < θ * v₁ z₀ := by
      have hc : ContinuousOn (fun z ↦ θ * v₁ z - v₂ z) (sirClosedDomain μ) :=
        (continuousOn_const.mul hv₁_cont).sub hv₂_cont
      have hpos_init : 0 < θ * v₁ z_init - v₂ z_init := sub_pos.mpr hgt_init
      have hev := (hc z_init hz_init).eventually (Ioi_mem_nhds hpos_init)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      let z' := stateVec (z_init 0 + r / 3) (z_init 1 + r / 3)
      have hz'_open : z' ∈ sirOpenDomain μ := mem_sirOpenDomain_iff.mpr
        ⟨by simp [z']; linarith [hz_init_c.1], by simp [z']; linarith [hz_init_c.2]⟩
      have hdist : dist z' z_init < r := by
        rw [dist_eq_norm]
        calc ‖z' - z_init‖ ≤ |(z' - z_init) 0| + |(z' - z_init) 1| := norm_le_abs_add_abs _
          _ = r / 3 + r / 3 := by
              simp only [z', PiLp.sub_apply, stateVec_zero, stateVec_one, add_sub_cancel_left,
                abs_of_pos (by positivity : 0 < r / 3)]
          _ < r := by linarith
      exact ⟨z', hz'_open, sub_pos.mp (hball hdist
        (sirOpenDomain_subset_sirClosedDomain μ hz'_open))⟩
    have hz₀_c := mem_sirOpenDomain_iff.mp hz₀_open
    set σ : ℝ := (θ * v₁ z₀ - v₂ z₀) / 4
    have hσ : 0 < σ := by dsimp only [σ]; linarith
    set M : ℝ := z₀ 0 + z₀ 1 + 2
    have hM_pos : 0 < M := by dsimp only [M]; linarith [hz₀_c.1, hz₀_c.2, hμ]
    have hz₀_Δ : z₀ ∈ sirSimplex μ M :=
      ⟨hz₀_c.1.le, hz₀_c.2.le, by dsimp only [M]; linarith⟩
    have hz₀_W : z₀ ∈ barrierDomain β γ μ M :=
      ⟨hz₀_c.1.le, hz₀_c.2.le, by dsimp only [M]; linarith,
        fun heq ↦ absurd heq hz₀_c.2.ne'⟩
    have hbar_z₀_pos := hjbBarrier_pos hz₀_W
    set δ : ℝ := 2 * σ / hjbBarrier β γ μ M z₀
    have hδ : 0 < δ := div_pos (by positivity) hbar_z₀_pos
    -- Upper bound `S_M` on `θ * v₁ z - v₂ w` over `(z, w) ∈ Δ_M × Δ_M`:
    have hΔ_cpt := isCompact_sirSimplex (M := M) hμ
    obtain ⟨z_max, _, hz_max⟩ := hΔ_cpt.exists_isMaxOn ⟨z₀, hz₀_Δ⟩
      ((continuousOn_const.mul hv₁_cont).mono fun _ hz ↦
        mem_sirClosedDomain_iff.mpr ⟨hz.1, hz.2.1⟩)
    set S_M : ℝ := max (θ * v₁ z_max) (4 * σ) + 1
    have hSM_bound : ∀ z ∈ sirSimplex μ M, ∀ w ∈ sirSimplex μ M,
        θ * v₁ z - v₂ w ≤ S_M := fun z hz w hw ↦ by
      have h1 : θ * v₁ z ≤ θ * v₁ z_max := hz_max hz
      have h2 : 0 ≤ v₂ w := hv₂_nn w (mem_sirClosedDomain_iff.mpr ⟨hw.1, hw.2.1⟩)
      linarith [le_max_left (θ * v₁ z_max) (4 * σ)]
    set C : ℝ := (S_M - 2 * σ) / δ
    have hC : 0 < C := div_pos (by linarith [le_max_right (θ * v₁ z_max) (4 * σ)]) hδ
    set K := {w ∈ barrierDomain β γ μ M | hjbBarrier β γ μ M w ≤ C}
    have hK_cpt : IsCompact K := isCompact_barrierSublevel hμ hC
    have hz₀_K : z₀ ∈ K := by
      refine ⟨hz₀_W, ?_⟩
      have h1 : 2 * σ ≤ S_M - 2 * σ := by linarith [le_max_right (θ * v₁ z_max) (4 * σ)]
      calc hjbBarrier β γ μ M z₀ = 2 * σ / δ := by dsimp only [δ]; field_simp [hbar_z₀_pos.ne']
        _ ≤ (S_M - 2 * σ) / δ := div_le_div_of_nonneg_right h1 hδ.le
    -- Diagonal maximum `M₀ := max_{w ∈ K} (θ v₁ w - v₂ w - δ B w) ≥ 2 σ`:
    let Φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun w ↦ θ * v₁ w - v₂ w - δ * hjbBarrier β γ μ M w
    have hK_sub : K ⊆ sirClosedDomain μ :=
      fun _ hw ↦ mem_sirClosedDomain_iff.mpr ⟨hw.1.1, hw.1.2.1⟩
    have hΦ₀_usc : UpperSemicontinuousOn Φ₀ K := by
      have hc : UpperSemicontinuousOn (fun w ↦ θ * v₁ w - v₂ w) K :=
        (((continuousOn_const.mul hv₁_cont).sub hv₂_cont).mono hK_sub).upperSemicontinuousOn
      have hb : UpperSemicontinuousOn (fun w ↦ -(δ * hjbBarrier β γ μ M w)) K := by
        rw [upperSemicontinuousOn_iff]
        intro w hw a ha
        have ha' : -a / δ < hjbBarrier β γ μ M w := by rw [div_lt_iff₀ hδ]; linarith
        filter_upwards [lowerSemicontinuousOn_hjbBarrier w hw (-a / δ) ha'] with u hu
        have hm := mul_lt_mul_of_pos_left hu hδ
        rw [mul_div_cancel₀ (-a) hδ.ne'] at hm
        linarith
      simpa only [Φ₀, sub_eq_add_neg, add_assoc] using hc.add hb
    obtain ⟨w₀_max, hw₀_K, hw₀_max⟩ := hΦ₀_usc.exists_isMaxOn ⟨z₀, hz₀_K⟩ hK_cpt
    set M₀ : ℝ := Φ₀ w₀_max
    have hΦ₀_z₀ : Φ₀ z₀ = 2 * σ := by
      dsimp only [Φ₀, δ, σ]
      rw [div_mul_cancel₀ _ hbar_z₀_pos.ne']; ring
    have hM₀_ge : 2 * σ ≤ M₀ := hΦ₀_z₀ ▸ hw₀_max hz₀_K
    -- Variable-doubling sequence `ε_k = (k + 1)⁻¹`:
    let ε_seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have hε_pos : ∀ k, 0 < ε_seq k := fun k ↦ by dsimp only [ε_seq]; positivity
    let Φ_seq : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun k p ↦ θ * v₁ p.1 - v₂ p.2 - δ * hjbBarrier β γ μ M p.2 -
        (1 / (2 * ε_seq k)) * ‖p.1 - p.2‖ ^ 2
    have hex_max : ∀ k : ℕ, ∃ p ∈ sirSimplex μ M ×ˢ K,
        (∀ z ∈ sirSimplex μ M, ∀ w ∈ barrierDomain β γ μ M, Φ_seq k (z, w) ≤ Φ_seq k p) ∧
          M₀ ≤ Φ_seq k p := by
      intro k
      have husc : UpperSemicontinuousOn (Φ_seq k) (sirSimplex μ M ×ˢ K) := by
        have hc1 : UpperSemicontinuousOn
            (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              θ * v₁ p.1 - v₂ p.2 - (1 / (2 * ε_seq k)) * ‖p.1 - p.2‖ ^ 2)
            (sirSimplex μ M ×ˢ K) := by
          have hv1c : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              θ * v₁ p.1) (sirSimplex μ M ×ˢ K) :=
            continuousOn_const.mul (hv₁_cont.comp continuousOn_fst
              fun p hp ↦ mem_sirClosedDomain_iff.mpr ⟨hp.1.1, hp.1.2.1⟩)
          have hv2c : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              v₂ p.2) (sirSimplex μ M ×ˢ K) :=
            hv₂_cont.comp continuousOn_snd fun p hp ↦
              mem_sirClosedDomain_iff.mpr ⟨hp.2.1.1, hp.2.1.2.1⟩
          have hnc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              (1 / (2 * ε_seq k)) * ‖p.1 - p.2‖ ^ 2) (sirSimplex μ M ×ˢ K) :=
            (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2)).continuousOn
          exact ((hv1c.sub hv2c).sub hnc).upperSemicontinuousOn
        have hb2 : UpperSemicontinuousOn
            (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              -(δ * hjbBarrier β γ μ M p.2)) (sirSimplex μ M ×ˢ K) := by
          rw [upperSemicontinuousOn_iff]
          intro p hp a ha
          have ha' : -a / δ < hjbBarrier β γ μ M p.2 := by rw [div_lt_iff₀ hδ]; linarith
          have hev_K := lowerSemicontinuousOn_hjbBarrier p.2 hp.2 (-a / δ) ha'
          have hmaps : Tendsto Prod.snd (𝓝[sirSimplex μ M ×ˢ K] p) (𝓝[K] p.2) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Prod.snd
              (continuous_snd.tendsto p |>.mono_left nhdsWithin_le_nhds)
              (eventually_nhdsWithin_of_forall fun q hq ↦ hq.2)
          filter_upwards [hmaps.eventually hev_K] with q hq
          have hm := mul_lt_mul_of_pos_left hq hδ
          rw [mul_div_cancel₀ (-a) hδ.ne'] at hm
          linarith
        have heq_fun : Φ_seq k = fun p ↦
            (θ * v₁ p.1 - v₂ p.2 - (1 / (2 * ε_seq k)) * ‖p.1 - p.2‖ ^ 2) +
              (-(δ * hjbBarrier β γ μ M p.2)) := by
          ext p; dsimp only [Φ_seq]; ring
        rw [heq_fun]
        exact hc1.add hb2
      have hw₀_prod : (w₀_max, w₀_max) ∈ sirSimplex μ M ×ˢ K :=
        ⟨⟨hw₀_K.1.1, hw₀_K.1.2.1, hw₀_K.1.2.2.1.le⟩, hw₀_K⟩
      obtain ⟨p, hp_mem, hp_max⟩ :=
        husc.exists_isMaxOn ⟨(w₀_max, w₀_max), hw₀_prod⟩ (hΔ_cpt.prod hK_cpt)
      have hM₀_le_p : M₀ ≤ Φ_seq k p := by
        have hdiag : Φ_seq k (w₀_max, w₀_max) = M₀ := by simp [Φ_seq, M₀, Φ₀]
        exact hdiag ▸ hp_max hw₀_prod
      refine ⟨p, hp_mem, fun z hz w hw ↦ ?_, hM₀_le_p⟩
      by_cases hwC : hjbBarrier β γ μ M w ≤ C
      · exact hp_max ⟨hz, hw, hwC⟩
      · push Not at hwC
        have hv_le := hSM_bound z hz w ⟨hw.1, hw.2.1, hw.2.2.1.le⟩
        have hdb_gt : S_M - 2 * σ < δ * hjbBarrier β γ μ M w := by
          have hm := mul_lt_mul_of_pos_left hwC hδ
          dsimp only [C] at hm
          rwa [mul_div_cancel₀ _ hδ.ne'] at hm
        have hnn_pen : 0 ≤ (1 / (2 * ε_seq k)) * ‖z - w‖ ^ 2 :=
          mul_nonneg (by positivity [hε_pos k]) (sq_nonneg _)
        have hlt_2σ : Φ_seq k (z, w) < 2 * σ := by dsimp only [Φ_seq]; linarith
        linarith
    choose ps hps_mem hps_max hps_ge using hex_max
    -- Extract convergent subsequence of `ps` in the compact product `Δ_M × K`:
    obtain ⟨p_lim, hp_lim_mem, sub, hsub_mono, hsub_lim⟩ :=
      (hΔ_cpt.prod hK_cpt).tendsto_subseq hps_mem
    have hz_lim : Tendsto (fun j ↦ (ps (sub j)).1) atTop (𝓝 p_lim.1) :=
      continuous_fst.continuousAt.tendsto.comp hsub_lim
    have hw_lim : Tendsto (fun j ↦ (ps (sub j)).2) atTop (𝓝 p_lim.2) :=
      continuous_snd.continuousAt.tendsto.comp hsub_lim
    -- Penalty bound shows `‖z_k - w_k‖ ^ 2 ≤ 2 * ε_k * S_M`, so `p_lim.1 = p_lim.2`!
    have hdist_sq_le : ∀ k, ‖(ps k).1 - (ps k).2‖ ^ 2 ≤ 2 * ε_seq k * S_M := fun k ↦ by
      have hge := hM₀_ge.trans (hps_ge k)
      have hv_le := hSM_bound (ps k).1 (hps_mem k).1 (ps k).2
        ⟨(hps_mem k).2.1.1, (hps_mem k).2.1.2.1, (hps_mem k).2.1.2.2.1.le⟩
      have hb_pos := mul_pos hδ (hjbBarrier_pos (hps_mem k).2.1)
      dsimp only [Φ_seq] at hge
      have h1 : (1 / (2 * ε_seq k)) * ‖(ps k).1 - (ps k).2‖ ^ 2 ≤ S_M := by linarith
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity [hε_pos k] : 0 ≤ 2 * ε_seq k)
      have hsimp : 2 * ε_seq k * (1 / (2 * ε_seq k) * ‖(ps k).1 - (ps k).2‖ ^ 2) =
          ‖(ps k).1 - (ps k).2‖ ^ 2 := by field_simp [(hε_pos k).ne']
      linarith
    have hε_tendsto : Tendsto ε_seq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hdiff_lim : Tendsto (fun j ↦ ‖(ps (sub j)).1 - (ps (sub j)).2‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun j ↦ hdist_sq_le (sub j)) ?_
      simpa using ((tendsto_const_nhds.mul (hε_tendsto.comp hsub_mono.tendsto_atTop)).mul
        tendsto_const_nhds)
    have hp_eq : p_lim.1 = p_lim.2 := by
      have hnorm_lim : Tendsto (fun j ↦ ‖(ps (sub j)).1 - (ps (sub j)).2‖ ^ 2) atTop
          (𝓝 (‖p_lim.1 - p_lim.2‖ ^ 2)) := ((hz_lim.sub hw_lim).norm.pow 2)
      have hsq0 : ‖p_lim.1 - p_lim.2‖ ^ 2 = 0 := tendsto_nhds_unique hnorm_lim hdiff_lim
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    set w_bar := p_lim.2
    have hw_bar_K : w_bar ∈ K := hp_lim_mem.2
    have hz_lim_bar : Tendsto (fun j ↦ (ps (sub j)).1) atTop (𝓝 w_bar) := hp_eq ▸ hz_lim
    -- `w_bar` cannot lie on `sirDirichletBoundary`, hence `w_bar ∈ sirOpenDomain μ`!
    have hw_bar_open : w_bar ∈ sirOpenDomain μ := by
      have hnot_bdry : w_bar ∉ sirDirichletBoundary β γ μ := by
        intro hbd
        have hθv_le : θ * v₁ w_bar - v₂ w_bar ≤ 0 := by
          have hle := hbdry_le w_bar hbd
          have hnn := hbdry_nn w_bar hbd
          rcases le_or_gt (v₁ w_bar) 0 with hv1 | hv1
          · nlinarith [hθ.1]
          · nlinarith [hθ.2]
        have hv1_lim : Tendsto (fun j ↦ v₁ (ps (sub j)).1) atTop (𝓝 (v₁ w_bar)) :=
          (hv₁_cont w_bar (mem_sirClosedDomain_iff.mpr ⟨hw_bar_K.1.1, hw_bar_K.1.2.1⟩)).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hz_lim_bar, Eventually.of_forall fun j ↦
              mem_sirClosedDomain_iff.mpr ⟨(hps_mem (sub j)).1.1, (hps_mem (sub j)).1.2.1⟩⟩)
        have hv2_lim : Tendsto (fun j ↦ v₂ (ps (sub j)).2) atTop (𝓝 (v₂ w_bar)) :=
          (hv₂_cont w_bar (mem_sirClosedDomain_iff.mpr ⟨hw_bar_K.1.1, hw_bar_K.1.2.1⟩)).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Eventually.of_forall fun j ↦
              mem_sirClosedDomain_iff.mpr ⟨(hps_mem (sub j)).2.1.1, (hps_mem (sub j)).2.1.2.1⟩⟩)
        have hdiff_v_lim : Tendsto
            (fun j ↦ θ * v₁ (ps (sub j)).1 - v₂ (ps (sub j)).2) atTop
            (𝓝 (θ * v₁ w_bar - v₂ w_bar)) :=
          (tendsto_const_nhds.mul hv1_lim).sub hv2_lim
        obtain ⟨j, hj⟩ := (hdiff_v_lim.eventually (Iio_mem_nhds (by linarith :
          θ * v₁ w_bar - v₂ w_bar < σ))).exists
        have hge_j := hM₀_ge.trans (hps_ge (sub j))
        have hb_pos := mul_pos hδ (hjbBarrier_pos (hps_mem (sub j)).2.1)
        have hpen_nn : 0 ≤ (1 / (2 * ε_seq (sub j))) *
            ‖(ps (sub j)).1 - (ps (sub j)).2‖ ^ 2 :=
          mul_nonneg (by positivity [hε_pos (sub j)]) (sq_nonneg _)
        dsimp only [Φ_seq] at hge_j
        linarith
      rw [mem_sirOpenDomain_iff]
      refine ⟨lt_of_le_of_ne hw_bar_K.1.1 (fun h0 ↦
          hnot_bdry (mem_sirDirichletBoundary_iff.mpr (Or.inl ⟨h0.symm, hw_bar_K.1.2.1⟩))),
        lt_of_le_of_ne hw_bar_K.1.2.1 (fun h1 ↦
          hnot_bdry (mem_sirDirichletBoundary_iff.mpr
            (Or.inr ⟨hw_bar_K.1.1, hw_bar_K.1.2.2.2 h1.symm, h1.symm⟩)))⟩
    -- Continuity of `Φ₀` at interior point `w_bar` forces `(1 / (2 * ε)) * ‖z - w‖ ^ 2 → 0`!
    obtain ⟨hbar_cd_bar, _⟩ :=
      contDiffAt_and_lyapunov_hjbBarrier hβ hγ hμ hw_bar_open hw_bar_K.1.2.2.1
    have hpen_tendsto_zero : Tendsto
        (fun j ↦ (1 / ε_seq (sub j)) * ‖(ps (sub j)).1 - (ps (sub j)).2‖ ^ 2) atTop (𝓝 0) := by
      have hv1_lim : Tendsto (fun j ↦ v₁ (ps (sub j)).1) atTop (𝓝 (v₁ w_bar)) :=
        (hv₁_cont w_bar (mem_sirClosedDomain_iff.mpr ⟨hw_bar_K.1.1, hw_bar_K.1.2.1⟩)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hz_lim_bar, Eventually.of_forall fun j ↦
            mem_sirClosedDomain_iff.mpr ⟨(hps_mem (sub j)).1.1, (hps_mem (sub j)).1.2.1⟩⟩)
      have hv2_lim : Tendsto (fun j ↦ v₂ (ps (sub j)).2) atTop (𝓝 (v₂ w_bar)) :=
        (hv₂_cont w_bar (mem_sirClosedDomain_iff.mpr ⟨hw_bar_K.1.1, hw_bar_K.1.2.1⟩)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Eventually.of_forall fun j ↦
            mem_sirClosedDomain_iff.mpr ⟨(hps_mem (sub j)).2.1.1, (hps_mem (sub j)).2.1.2.1⟩⟩)
      have hbar_lim : Tendsto (fun j ↦ hjbBarrier β γ μ M (ps (sub j)).2) atTop
          (𝓝 (hjbBarrier β γ μ M w_bar)) :=
        hbar_cd_bar.continuousAt.tendsto.comp hw_lim
      have htop_lim : Tendsto
          (fun j ↦ 2 * ((θ * v₁ (ps (sub j)).1 - v₂ (ps (sub j)).2 -
            δ * hjbBarrier β γ μ M (ps (sub j)).2) - Φ₀ w_bar)) atTop (𝓝 0) := by
        simpa [Φ₀] using (((((tendsto_const_nhds (x := θ)).mul hv1_lim).sub hv2_lim).sub
          ((tendsto_const_nhds (x := δ)).mul hbar_lim)).sub
          (tendsto_const_nhds (x := Φ₀ w_bar))).const_mul 2
      refine squeeze_zero (fun j ↦ mul_nonneg (by positivity [hε_pos (sub j)]) (sq_nonneg _))
        (fun j ↦ ?_) htop_lim
      have hge_j := hps_ge (sub j)
      have hle_M₀ : Φ₀ w_bar ≤ M₀ := hw₀_max hw_bar_K
      dsimp only [Φ_seq] at hge_j
      have hhalf : (1 / (2 * ε_seq (sub j))) * ‖(ps (sub j)).1 - (ps (sub j)).2‖ ^ 2 =
          ((1 / ε_seq (sub j)) * ‖(ps (sub j)).1 - (ps (sub j)).2‖ ^ 2) / 2 := by ring
      linarith
    -- Pick `j` large so both points lie in `Ω ∩ {x + y < M}` with small penalty:
    set L_M : ℝ := 4 * β * M + γ + 2
    have hL_M : 0 < L_M := by dsimp only [L_M]; positivity
    have hU_open : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z ∈ sirOpenDomain μ ∧ z 0 + z 1 < M} :=
      (isOpen_sirOpenDomain μ).inter
        (isOpen_lt ((continuous_coord 0).add (continuous_coord 1)) continuous_const)
    have hw_bar_U : w_bar ∈ {z : EuclideanSpace ℝ (Fin 2) | z ∈ sirOpenDomain μ ∧ z 0 + z 1 < M} :=
      ⟨hw_bar_open, hw_bar_K.1.2.2.1⟩
    obtain ⟨j, ⟨hz_in, hw_in⟩, hpen_small⟩ :=
      (((hz_lim_bar.eventually (hU_open.mem_nhds hw_bar_U)).and
        (hw_lim.eventually (hU_open.mem_nhds hw_bar_U))).and
        (hpen_tendsto_zero.eventually (Iio_mem_nhds
          (div_pos (sub_pos.mpr hθ.2) (mul_pos zero_lt_two hL_M))))).exists
    set k := sub j
    set z_s := (ps k).1
    set w_s := (ps k).2
    have hz_s_c : 0 < z_s 0 ∧ μ < z_s 1 := mem_sirOpenDomain_iff.mp hz_in.1
    have hw_s_c : 0 < w_s 0 ∧ μ < w_s 1 := mem_sirOpenDomain_iff.mp hw_in.1
    set ε := ε_seq k
    have hε : 0 < ε := hε_pos k
    set p_ε : EuclideanSpace ℝ (Fin 2) := (1 / ε) • (z_s - w_s)
    -- Step 1: Touch `v₁` from above at `z_s`:
    let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ v₁ z_s + (1 / (2 * ε * θ)) * (‖z - w_s‖ ^ 2 - ‖z_s - w_s‖ ^ 2)
    have hφ₁_cd : ContDiffAt ℝ 1 φ₁ z_s :=
      contDiffAt_const.add (contDiffAt_const.mul
        (((contDiff_id.sub contDiff_const).contDiffAt.norm_sq ℝ).sub contDiffAt_const))
    have hφ₁_ta : TauCeti.PDE.TouchesFromAboveOn (sirOpenDomain μ) v₁ φ₁ z_s := by
      rw [TauCeti.PDE.touchesFromAboveOn_iff]
      refine ⟨hz_in.1, by simp [φ₁], ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hz_in)] with z hz
      have hz_c := mem_sirOpenDomain_iff.mp hz.1
      have hz_Δ : z ∈ sirSimplex μ M := ⟨hz_c.1.le, hz_c.2.le, hz.2.le⟩
      have hmax_z := (hps_max k z hz_Δ w_s (hps_mem k).2.1)
      dsimp only [Φ_seq, z_s, w_s, ε, φ₁] at hmax_z ⊢
      have h1 : θ * v₁ z ≤ θ * v₁ z_s + (1 / (2 * ε)) * (‖z - w_s‖ ^ 2 - ‖z_s - w_s‖ ^ 2) := by
        linarith
      have hprod : θ * φ₁ z =
          θ * v₁ z_s + (1 / (2 * ε)) * (‖z - w_s‖ ^ 2 - ‖z_s - w_s‖ ^ 2) := by
        dsimp only [φ₁]; field_simp [hθ.1.ne', hε.ne']
      exact le_of_mul_le_mul_left (by linarith) hθ.1
    have hφ₁_grad : θ • ∇ φ₁ z_s = p_ε := by
      have hg_norm := TauCeti.hasGradientAt_norm_sq_sub w_s z_s
      have hg_φ₁ : HasGradientAt φ₁ ((1 / (ε * θ)) • (z_s - w_s)) z_s := by
        rw [hasGradientAt_iff_hasFDerivAt] at hg_norm ⊢
        refine ((hasFDerivAt_const (v₁ z_s) z_s).add
          ((hg_norm.sub (hasFDerivAt_const _ z_s)).const_mul (1 / (2 * ε * θ)))).congr_fderiv ?_
        ext u
        simp only [add_apply, sub_apply, zero_apply, smul_apply, toDual_apply_apply,
          real_inner_smul_left, smul_eq_mul]
        field_simp [hε.ne', hθ.1.ne']; ring
      rw [hg_φ₁.gradient, smul_smul]
      dsimp only [p_ε]; congr 1; field_simp [hθ.1.ne', hε.ne']
    have hsub_ineq : hjbHamiltonian β γ z_s p_ε ≤ θ := by
      rw [← hφ₁_grad, hjbHamiltonian_smul_nonneg β γ z_s (∇ φ₁ z_s) hθ.1.le]
      exact mul_le_of_le_one_right hθ.1.le (hv₁_sub z_s hz_in.1 φ₁ hφ₁_cd hφ₁_ta)
    -- Step 2: Touch `v₂` from below at `w_s`:
    obtain ⟨hbar_cd_w, hlyap_w⟩ :=
      contDiffAt_and_lyapunov_hjbBarrier hβ hγ hμ hw_in.1 hw_in.2
    let φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun w ↦ v₂ w_s - δ * (hjbBarrier β γ μ M w - hjbBarrier β γ μ M w_s) -
        (1 / (2 * ε)) * (‖w - z_s‖ ^ 2 - ‖w_s - z_s‖ ^ 2)
    have hφ₂_cd : ContDiffAt ℝ 1 φ₂ w_s :=
      (contDiffAt_const.sub (contDiffAt_const.mul (hbar_cd_w.sub contDiffAt_const))).sub
        (contDiffAt_const.mul
          (((contDiff_id.sub contDiff_const).contDiffAt.norm_sq ℝ).sub contDiffAt_const))
    have hφ₂_tb : TauCeti.PDE.TouchesFromBelowOn (sirOpenDomain μ) v₂ φ₂ w_s := by
      rw [TauCeti.PDE.touchesFromBelowOn_iff]
      refine ⟨hw_in.1, by simp [φ₂], ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hw_in)] with w hw
      have hw_c := mem_sirOpenDomain_iff.mp hw.1
      have hw_W : w ∈ barrierDomain β γ μ M :=
        ⟨hw_c.1.le, hw_c.2.le, hw.2, fun heq ↦ absurd heq hw_c.2.ne'⟩
      have hmax_w := hps_max k z_s (hps_mem k).1 w hw_W
      dsimp only [Φ_seq, z_s, w_s, ε, φ₂] at hmax_w ⊢
      rw [norm_sub_rev z_s w, norm_sub_rev z_s w_s] at hmax_w
      linarith
    have hφ₂_grad : ∇ φ₂ w_s = p_ε - δ • ∇ (hjbBarrier β γ μ M) w_s := by
      have hg_bar : HasGradientAt (hjbBarrier β γ μ M) (∇ (hjbBarrier β γ μ M) w_s) w_s :=
        (hbar_cd_w.differentiableAt one_ne_zero).hasGradientAt
      have hg_norm := TauCeti.hasGradientAt_norm_sq_sub z_s w_s
      have hg_φ₂ : HasGradientAt φ₂ (p_ε - δ • ∇ (hjbBarrier β γ μ M) w_s) w_s := by
        rw [hasGradientAt_iff_hasFDerivAt] at hg_bar hg_norm ⊢
        refine (((hasFDerivAt_const (v₂ w_s) w_s).sub
          ((hg_bar.sub (hasFDerivAt_const _ w_s)).const_mul δ)).sub
          ((hg_norm.sub (hasFDerivAt_const _ w_s)).const_mul (1 / (2 * ε)))).congr_fderiv ?_
        ext u; simp only [sub_apply, zero_apply, smul_apply, toDual_apply_apply, inner_sub_left,
          real_inner_smul_left, smul_eq_mul, p_ε]
        field_simp [hε.ne']; ring
      exact hg_φ₂.gradient
    have hsup_ineq : 1 ≤ hjbHamiltonian β γ w_s p_ε := by
      have h1 := hv₂_sup w_s hw_in.1 φ₂ hφ₂_cd hφ₂_tb
      rw [hφ₂_grad, hjbHamiltonian_eq_max β γ hw_s_c.1.le] at h1
      rw [hjbHamiltonian_eq_max β γ hw_s_c.1.le]
      refine h1.trans (max_le_max ?_ ?_)
      · rw [inner_sub_right]
        exact sub_le_self _ (by
          rw [inner_neg_left, real_inner_smul_right]
          linarith [mul_neg_of_pos_of_neg hδ (hlyap_w 0 ⟨le_rfl, zero_le_one⟩)])
      · rw [inner_sub_right]
        exact sub_le_self _ (by
          rw [inner_neg_left, real_inner_smul_right]
          linarith [mul_neg_of_pos_of_neg hδ (hlyap_w 1 ⟨zero_le_one, le_rfl⟩)])
    -- Step 3: Lipschitz bound on `hjbHamiltonian` difference along `(z_s, w_s)`:
    have hH_lip : hjbHamiltonian β γ w_s p_ε - hjbHamiltonian β γ z_s p_ε ≤
        L_M * ((1 / ε) * ‖z_s - w_s‖ ^ 2) := by
      have hp0 : |p_ε 0| ≤ ‖p_ε‖ := abs_coord_le_norm p_ε 0
      have hp1 : |p_ε 1| ≤ ‖p_ε‖ := abs_coord_le_norm p_ε 1
      have hmp0 : |max (p_ε 0) 0| ≤ ‖p_ε‖ := by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self (p_ε 0) |>.trans hp0) (norm_nonneg p_ε)
      have hdz0 : |w_s 0 - z_s 0| ≤ ‖z_s - w_s‖ := by
        rw [abs_sub_comm]; exact abs_coord_le_norm (z_s - w_s) 0
      have hdz1 : |w_s 1 - z_s 1| ≤ ‖z_s - w_s‖ := by
        rw [abs_sub_comm]; exact abs_coord_le_norm (z_s - w_s) 1
      have hw0_M : w_s 0 ≤ M := by linarith [hw_s_c.2, hw_in.2, hμ]
      have hz1_M : z_s 1 ≤ M := by linarith [hz_s_c.1, hz_in.2]
      have hdiff_id : hjbHamiltonian β γ w_s p_ε - hjbHamiltonian β γ z_s p_ε =
          (β * z_s 1 * (w_s 0 - z_s 0) + β * w_s 0 * (w_s 1 - z_s 1)) * p_ε 0 +
            (w_s 0 - z_s 0) * max (p_ε 0) 0 +
            (γ * (w_s 1 - z_s 1) - β * z_s 1 * (w_s 0 - z_s 0) -
              β * w_s 0 * (w_s 1 - z_s 1)) * p_ε 1 := by
        simp only [hjbHamiltonian_def]; ring
      have habs_le : hjbHamiltonian β γ w_s p_ε - hjbHamiltonian β γ z_s p_ε ≤
          L_M * ‖z_s - w_s‖ * ‖p_ε‖ := by
        rw [hdiff_id]
        calc _ ≤ |((β * z_s 1 * (w_s 0 - z_s 0) + β * w_s 0 * (w_s 1 - z_s 1)) * p_ε 0 +
              (w_s 0 - z_s 0) * max (p_ε 0) 0 +
              (γ * (w_s 1 - z_s 1) - β * z_s 1 * (w_s 0 - z_s 0) -
                β * w_s 0 * (w_s 1 - z_s 1)) * p_ε 1)| := le_abs_self _
          _ ≤ |(β * z_s 1 * (w_s 0 - z_s 0) + β * w_s 0 * (w_s 1 - z_s 1)) * p_ε 0| +
                |(w_s 0 - z_s 0) * max (p_ε 0) 0| +
                |(γ * (w_s 1 - z_s 1) - β * z_s 1 * (w_s 0 - z_s 0) -
                  β * w_s 0 * (w_s 1 - z_s 1)) * p_ε 1| :=
              (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
          _ ≤ (2 * β * M * ‖z_s - w_s‖) * ‖p_ε‖ + ‖z_s - w_s‖ * ‖p_ε‖ +
                ((γ + 2 * β * M) * ‖z_s - w_s‖) * ‖p_ε‖ := by
              rw [abs_mul, abs_mul, abs_mul]
              have ha1 : |β * z_s 1 * (w_s 0 - z_s 0) + β * w_s 0 * (w_s 1 - z_s 1)| ≤
                  2 * β * M * ‖z_s - w_s‖ := by
                calc _ ≤ |β * z_s 1 * (w_s 0 - z_s 0)| + |β * w_s 0 * (w_s 1 - z_s 1)| :=
                      abs_add_le _ _
                  _ = β * z_s 1 * |w_s 0 - z_s 0| + β * w_s 0 * |w_s 1 - z_s 1| := by
                      rw [abs_mul, abs_of_nonneg (mul_nonneg hβ.le (hμ.trans hz_s_c.2).le),
                        abs_mul, abs_of_nonneg (mul_nonneg hβ.le hw_s_c.1.le)]
                  _ ≤ β * M * ‖z_s - w_s‖ + β * M * ‖z_s - w_s‖ := by
                      refine add_le_add ?_ ?_
                      · exact mul_le_mul (mul_le_mul_of_nonneg_left hz1_M hβ.le) hdz0
                          (abs_nonneg _) (by positivity)
                      · exact mul_le_mul (mul_le_mul_of_nonneg_left hw0_M hβ.le) hdz1
                          (abs_nonneg _) (by positivity)
                  _ = 2 * β * M * ‖z_s - w_s‖ := by ring
              have ha3 : |γ * (w_s 1 - z_s 1) - β * z_s 1 * (w_s 0 - z_s 0) -
                  β * w_s 0 * (w_s 1 - z_s 1)| ≤ (γ + 2 * β * M) * ‖z_s - w_s‖ := by
                have hid3 : γ * (w_s 1 - z_s 1) - β * z_s 1 * (w_s 0 - z_s 0) -
                    β * w_s 0 * (w_s 1 - z_s 1) =
                    γ * (w_s 1 - z_s 1) - (β * z_s 1 * (w_s 0 - z_s 0) +
                      β * w_s 0 * (w_s 1 - z_s 1)) := by ring
                rw [hid3]
                calc _ ≤ |γ * (w_s 1 - z_s 1)| +
                        |β * z_s 1 * (w_s 0 - z_s 0) + β * w_s 0 * (w_s 1 - z_s 1)| :=
                      abs_sub _ _
                  _ ≤ γ * ‖z_s - w_s‖ + 2 * β * M * ‖z_s - w_s‖ := by
                      rw [abs_mul, abs_of_pos hγ]
                      exact add_le_add (mul_le_mul_of_nonneg_left hdz1 hγ.le) ha1
                  _ = (γ + 2 * β * M) * ‖z_s - w_s‖ := by ring
              refine add_le_add (add_le_add ?_ ?_) ?_
              · exact mul_le_mul ha1 hp0 (abs_nonneg _) (by positivity)
              · exact mul_le_mul hdz0 hmp0 (abs_nonneg _) (norm_nonneg _)
              · exact mul_le_mul ha3 hp1 (abs_nonneg _) (by positivity)
          _ ≤ L_M * ‖z_s - w_s‖ * ‖p_ε‖ := by
              dsimp only [L_M]; nlinarith [norm_nonneg (z_s - w_s), norm_nonneg p_ε]
      have hp_norm : ‖p_ε‖ = (1 / ε) * ‖z_s - w_s‖ := by
        dsimp only [p_ε]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc hjbHamiltonian β γ w_s p_ε - hjbHamiltonian β γ z_s p_ε
          ≤ L_M * ‖z_s - w_s‖ * ((1 / ε) * ‖z_s - w_s‖) := hp_norm ▸ habs_le
        _ = L_M * ((1 / ε) * ‖z_s - w_s‖ ^ 2) := by ring
    have hpen_mul := mul_lt_mul_of_pos_left hpen_small hL_M
    have hsimp_pen : L_M * ((1 - θ) / (2 * L_M)) = (1 - θ) / 2 := by field_simp [hL_M.ne']
    linarith [hθ.2]
  -- Pass to `θ → 1⁻` along `θ_n = 1 - (n + 2)⁻¹`:
  let θ_seq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hθ_mem : ∀ n : ℕ, θ_seq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp only [θ_seq]
    have hpos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
    have hle : ((n : ℝ) + 2)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num : (0 : ℝ) < 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)
    exact ⟨by linarith, by linarith⟩
  have hθ_lim : Tendsto (fun n ↦ θ_seq n * v₁ z_init) atTop (𝓝 (1 * v₁ z_init)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto θ_seq atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hinv
    rw [sub_zero] at h1
    exact h1.mul tendsto_const_nhds
  rw [one_mul] at hθ_lim
  exact le_of_tendsto hθ_lim (.of_forall fun n ↦ htheta_all (θ_seq n) (hθ_mem n))

/-- **Theorem 1 (`main.tex:185-198`, Theorem 1.2 of `[hynd2021eradication]`):**
For $\beta > 0$, $\gamma > 0$, and $\mu > 0$, the minimum eradication time value function
$u = \text{minEradicationTimeVec } \beta\ \gamma\ \mu$ is continuous on
$[0, \infty) \times [\mu, \infty)$, is a Crandall–Lions viscosity solution to
$$\beta x y \partial_x u + x (\partial_x u)^+ +
  (\gamma - \beta x) y \partial_y u = 1 \quad \text{in } (0, \infty) \times (\mu, \infty)$$
satisfying the Dirichlet boundary conditions $u(0, y) = \frac{1}{\gamma} \ln(y / \mu)$ for
$y \ge \mu$ and $u(x, \mu) = 0$ for $0 \le x \le \gamma / \beta$, and is the **unique** continuous
viscosity solution on $[0, \infty) \times [\mu, \infty)$ satisfying these boundary conditions. -/
theorem minEradicationTimeVec_isUniqueViscositySol {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    ContinuousOn (minEradicationTimeVec β γ μ) (sirClosedDomain μ) ∧
      IsHJBViscositySol β γ μ (minEradicationTimeVec β γ μ) ∧
      (∀ y ≥ μ, minEradicationTimeVec β γ μ (stateVec 0 y) = Real.log (y / μ) / γ) ∧
      (∀ x ∈ Icc 0 (γ / β), minEradicationTimeVec β γ μ (stateVec x μ) = 0) ∧
      ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContinuousOn v (sirClosedDomain μ) →
        IsHJBViscositySol β γ μ v →
        (∀ y ≥ μ, v (stateVec 0 y) = Real.log (y / μ) / γ) →
        (∀ x ∈ Icc 0 (γ / β), v (stateVec x μ) = 0) →
        EqOn v (minEradicationTimeVec β γ μ) (sirClosedDomain μ) := by
  have hu_cont := continuousOn_minEradicationTimeVec hβ hγ hμ
  have hu_sol := isHJBViscositySol_minEradicationTimeVec hβ hγ hμ
  have hu_left : ∀ y ≥ μ, minEradicationTimeVec β γ μ (stateVec 0 y) = Real.log (y / μ) / γ :=
    fun y hy ↦ by simp [minEradicationTime_zero_left hβ hγ hμ hy]
  have hu_bot : ∀ x ∈ Icc 0 (γ / β), minEradicationTimeVec β γ μ (stateVec x μ) = 0 :=
    fun x hx ↦ by simp [minEradicationTime_threshold hβ hγ hμ hx.1 hx.2]
  refine ⟨hu_cont, hu_sol, hu_left, hu_bot, fun v hv_cont hv_sol hv_left hv_bot z hz ↦ ?_⟩
  obtain ⟨hu_sub, hu_sup⟩ := isHJBViscositySol_def β γ μ _ ▸ hu_sol
  obtain ⟨hv_sub, hv_sup⟩ := isHJBViscositySol_def β γ μ _ ▸ hv_sol
  have hbdry_eq : ∀ w ∈ sirDirichletBoundary β γ μ,
      v w = minEradicationTimeVec β γ μ w ∧ 0 ≤ v w := by
    intro w hw
    rcases mem_sirDirichletBoundary_iff.mp hw with ⟨hw0, hw1⟩ | ⟨hw0, hw_le, hw1⟩
    · have hw_eta : w = stateVec 0 (w 1) := by ext i; fin_cases i <;> simp [hw0]
      have hv_w : v w = v (stateVec 0 (w 1)) := congrArg v hw_eta
      have hu_w : minEradicationTimeVec β γ μ w =
          minEradicationTimeVec β γ μ (stateVec 0 (w 1)) := congrArg _ hw_eta
      rw [hv_w, hu_w, hv_left (w 1) hw1, hu_left (w 1) hw1]
      exact ⟨rfl, div_nonneg (Real.log_nonneg ((one_le_div hμ).mpr hw1)) hγ.le⟩
    · have hw_eta : w = stateVec (w 0) μ := by ext i; fin_cases i <;> simp [hw1]
      have hv_w : v w = v (stateVec (w 0) μ) := congrArg v hw_eta
      have hu_w : minEradicationTimeVec β γ μ w =
          minEradicationTimeVec β γ μ (stateVec (w 0) μ) := congrArg _ hw_eta
      rw [hv_w, hu_w, hv_bot (w 0) ⟨hw0, hw_le⟩, hu_bot (w 0) ⟨hw0, hw_le⟩]
      exact ⟨rfl, le_rfl⟩
  refine le_antisymm ?_ ?_
  · exact hjb_comparison_principle hβ hγ hμ hv_cont hu_cont hv_sub hu_sup
      (fun w hw ↦ (hbdry_eq w hw).1.le)
      (fun w hw ↦ (hbdry_eq w hw).1 ▸ (hbdry_eq w hw).2) z hz
  · exact hjb_comparison_principle hβ hγ hμ hu_cont hv_cont hu_sub hv_sup
      (fun w hw ↦ (hbdry_eq w hw).1.ge)
      (fun w hw ↦ (hbdry_eq w hw).2) z hz

/-- Joint non-vacuity witness for Theorem 1 (`minEradicationTimeVec_isUniqueViscositySol`) on the
paper's experimental SIR parameter regime ($\beta = 2, \gamma = 10, \mu = 1 / 100$) with strictly
positive interior value $u(5, 1) > 0$. -/
theorem minEradicationTimeVec_viscosity_nonvacuous :
    ∃ (β γ μ : ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      0 < β ∧ 0 < γ ∧ 0 < μ ∧ z ∈ sirOpenDomain μ ∧
        ContinuousOn (minEradicationTimeVec β γ μ) (sirClosedDomain μ) ∧
        IsHJBViscositySol β γ μ (minEradicationTimeVec β γ μ) ∧
        0 < minEradicationTimeVec β γ μ z := by
  refine ⟨2, 10, 1 / 100, stateVec 5 1, by norm_num, by norm_num, by norm_num,
    mem_sirOpenDomain_iff.mpr ⟨by simp, by simp; norm_num⟩,
    continuousOn_minEradicationTimeVec (by norm_num) (by norm_num) (by norm_num),
    isHJBViscositySol_minEradicationTimeVec (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [minEradicationTimeVec_stateVec]
  have hlow := lower_bound_minEradicationTime_of_gt (β := 2) (γ := 10) (μ := 1 / 100)
    (x := 5) (y := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < Real.log (1 / (1 / 100 : ℝ)) / (2 * 10) :=
    div_pos (Real.log_pos (by norm_num)) (by norm_num)
  linarith

end

end Papers.arxiv_2502_19890
