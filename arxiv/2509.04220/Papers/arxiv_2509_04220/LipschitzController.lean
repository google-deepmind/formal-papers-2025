module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max H. Cohen, Eugene Lavretsky, Aaron D.
   Ames, "Compatibility of Multiple Control Barrier Functions for Constrained Nonlinear
   Systems", arXiv:2509.04220 (v1), https://arxiv.org/abs/2509.04220. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04220.MultiECBF
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local Lipschitz Continuity of the Multi-ECBF QP Controller (Lemma 3)

Formalizes Lemma 3 (`main.tex:311–340`) of Cohen, Lavretsky, and
Ames (`arXiv:2509.04220v1`):

1. **Finite continuous Lipschitz selection (`lipschitzOnWith_of_continuousOn_of_mem_finite`)**:
   any continuous map on a convex set that pointwise coincides with one of finitely many
   `K`-Lipschitz maps is globally `K`-Lipschitz on that set.
2. **Active-set KKT branches (`IsValidActiveSet`, `multiECBFActiveBranch`)**: for every valid
   active constraint subset $I$ (containing at most one bound per output channel), the active
   constraint matrix $D_I(x)$ has full row rank on $E_{\mathrm{set}}$, making
   $M_I(x) = D_I(x) G(x)^{-1} D_I(x)^\top$ positive definite and yielding a locally Lipschitz
   closed-form KKT branch.
3. **Local Lipschitz continuity of the QP controller (`locallyLipschitzOn_multiECBFQPController`)**:
   under the hypotheses of Lemma 2 and smoothness of $(f, g, y, G, k_{\mathrm{d}})$ on open
   $E_{\mathrm{set}}$, $u^* : E_{\mathrm{set}} \to \mathbb{R}^m$ is locally Lipschitz continuous
   on $E_{\mathrm{set}}$.

## Source correspondence

- `main.tex` (Section 3.1, Lemma 3,
  lines 311–340): `IsValidActiveSet`, `multiECBFActiveBranch`,
  `locallyLipschitzOn_multiECBFQPController`.

## Formalization Notes

None.
-/

public section

open Dynamics Filter Matrix Optimization Set Topology
open scoped Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_04220

/-! ### 1. Finite Continuous Lipschitz Selection and Matrix-Inverse Lipschitz Helper -/

section LipschitzHelpers

private lemma locallyLipschitzOn_of_contDiffOn_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s) :
    LocallyLipschitzOn s f := by
  intro x₀ hx₀
  have hf_diff : DifferentiableOn ℝ f s := hf.differentiableOn one_ne_zero
  have hf_deriv_cont : ContinuousOn (fderiv ℝ f) s := hf.continuousOn_fderiv_of_isOpen hs le_rfl
  have hnorm_cont : ContinuousAt (fun x ↦ ‖fderiv ℝ f x‖₊) x₀ :=
    (hf_deriv_cont.continuousAt (hs.mem_nhds hx₀)).nnNorm
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp hs x₀ hx₀
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.continuousAt_iff.mp hnorm_cont 1 zero_lt_one
  let r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hball_s : Metric.ball x₀ r ⊆ s :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_ball
  refine ⟨‖fderiv ℝ f x₀‖₊ + 1, Metric.ball x₀ r,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr_pos), ?_⟩
  refine (convex_ball x₀ r).lipschitzOnWith_of_nnNorm_fderivWithin_le
    (hf_diff.mono hball_s) fun x hx ↦ ?_
  have hx_s : x ∈ s := hball_s hx
  have hdiff_at : DifferentiableAt ℝ f x := (hf_diff x hx_s).differentiableAt (hs.mem_nhds hx_s)
  rw [hdiff_at.fderivWithin (Metric.isOpen_ball.uniqueDiffOn x hx)]
  have hd := hr₂_ball (Metric.ball_subset_ball (min_le_right _ _) hx)
  rw [NNReal.dist_eq] at hd
  have hsub : (‖fderiv ℝ f x‖₊ : ℝ) - (‖fderiv ℝ f x₀‖₊ : ℝ) < 1 :=
    lt_of_abs_lt hd
  exact_mod_cast (show (‖fderiv ℝ f x‖₊ : ℝ) ≤ (‖fderiv ℝ f x₀‖₊ : ℝ) + 1 by linarith)

private lemma locallyLipschitzOn_of_lipschitzWith {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {s : Set E} {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LocallyLipschitzOn s f :=
  fun _ _ ↦ ⟨K, univ, Filter.univ_mem, hf.lipschitzOnWith⟩

private lemma locallyLipschitzOn_finset_sum {E F ι : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {s : Set E} (t : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ t, LocallyLipschitzOn s (f i)) :
    LocallyLipschitzOn s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using locallyLipschitzOn_of_lipschitzWith (LipschitzWith.const (0 : F)) (s := s)
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma locallyLipschitzOn_smul_const {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → ℝ} (hf : LocallyLipschitzOn s f) (c : F) :
    LocallyLipschitzOn s (fun x ↦ f x • c) := by
  intro x₀ hx₀
  obtain ⟨K, t, ht_nhds, hlip⟩ := hf hx₀
  refine ⟨K * ‖c‖₊, t, ht_nhds, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
  intro x hx y hy
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm]
  exact (mul_le_mul_of_nonneg_right (hlip x hx y hy) (norm_nonneg c)).trans_eq (by ring)

private lemma locallyLipschitzOn_const_mul {E : Type*}
    [NormedAddCommGroup E]
    {s : Set E} (c : ℝ) {f : E → ℝ} (hf : LocallyLipschitzOn s f) :
    LocallyLipschitzOn s (fun x ↦ c * f x) := by
  simpa [smul_eq_mul, mul_comm] using locallyLipschitzOn_smul_const hf c

private lemma locallyLipschitzOn_mul_real {E : Type*}
    [NormedAddCommGroup E]
    {s : Set E} {f g : E → ℝ} (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x ↦ f x * g x) := by
  intro x₀ hx₀
  obtain ⟨Kf, tf, htf_nhds, hlip_f⟩ := hf hx₀
  obtain ⟨Kg, tg, htg_nhds, hlip_g⟩ := hg hx₀
  obtain ⟨rf, hrf_pos, hrf_ball⟩ := Metric.mem_nhdsWithin_iff.mp htf_nhds
  obtain ⟨rg, hrg_pos, hrg_ball⟩ := Metric.mem_nhdsWithin_iff.mp htg_nhds
  let r := min rf rg
  have hr_pos : 0 < r := lt_min hrf_pos hrg_pos
  let Bf : ℝ := |f x₀| + (Kf : ℝ) * r
  let Bg : ℝ := |g x₀| + (Kg : ℝ) * r
  have hBf_nn : 0 ≤ Bf := by positivity
  have hBg_nn : 0 ≤ Bg := by positivity
  let K : ℝ≥0 := ⟨Bf * (Kg : ℝ) + Bg * (Kf : ℝ), by positivity⟩
  refine ⟨K, Metric.ball x₀ r ∩ s,
    Set.inter_comm s (Metric.ball x₀ r) ▸ inter_mem_nhdsWithin s (Metric.ball_mem_nhds x₀ hr_pos),
    ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hx_f : x ∈ tf := hrf_ball ⟨Metric.ball_subset_ball (min_le_left _ _) hx.1, hx.2⟩
  have hy_f : y ∈ tf := hrf_ball ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩
  have hx_g : x ∈ tg := hrg_ball ⟨Metric.ball_subset_ball (min_le_right _ _) hx.1, hx.2⟩
  have hy_g : y ∈ tg := hrg_ball ⟨Metric.ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩
  have hx₀_f : x₀ ∈ tf := hrf_ball ⟨Metric.mem_ball_self hrf_pos, hx₀⟩
  have hy₀_g : x₀ ∈ tg := hrg_ball ⟨Metric.mem_ball_self hrg_pos, hx₀⟩
  have hfx_bd : |f x| ≤ Bf := by
    have h1 := hlip_f.dist_le_mul x hx_f x₀ hx₀_f
    rw [Real.dist_eq] at h1
    have h2 : dist x x₀ ≤ r := (Metric.mem_ball.mp hx.1).le
    have h3 : |f x| - |f x₀| ≤ |f x - f x₀| := abs_sub_abs_le_abs_sub _ _
    have hKf : (0 : ℝ) ≤ Kf := Kf.coe_nonneg
    nlinarith
  have hgy_bd : |g y| ≤ Bg := by
    have h1 := hlip_g.dist_le_mul y hy_g x₀ hy₀_g
    rw [Real.dist_eq] at h1
    have h2 : dist y x₀ ≤ r := (Metric.mem_ball.mp hy.1).le
    have h3 : |g y| - |g x₀| ≤ |g y - g x₀| := abs_sub_abs_le_abs_sub _ _
    have hKg : (0 : ℝ) ≤ Kg := Kg.coe_nonneg
    nlinarith
  have hdf := hlip_f.dist_le_mul x hx_f y hy_f
  have hdg := hlip_g.dist_le_mul x hx_g y hy_g
  rw [Real.dist_eq] at hdf hdg ⊢
  have hcalc : |f x * g x - f y * g y| ≤
      Bf * ((Kg : ℝ) * dist x y) + ((Kf : ℝ) * dist x y) * Bg :=
    calc |f x * g x - f y * g y|
        = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
      _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
      _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
      _ ≤ Bf * ((Kg : ℝ) * dist x y) + ((Kf : ℝ) * dist x y) * Bg :=
          add_le_add (mul_le_mul hfx_bd hdg (abs_nonneg _) hBf_nn)
            (mul_le_mul hdf hgy_bd (abs_nonneg _) (mul_nonneg Kf.2 dist_nonneg))
  have hrhs : Bf * ((Kg : ℝ) * dist x y) + ((Kf : ℝ) * dist x y) * Bg = (K : ℝ) * dist x y := by
    change Bf * ((Kg : ℝ) * dist x y) + ((Kf : ℝ) * dist x y) * Bg =
      (Bf * (Kg : ℝ) + Bg * (Kf : ℝ)) * dist x y
    ring
  exact hcalc.trans_eq hrhs

private lemma locallyLipschitzOn_comp_lipschitzWith {E F G : Type*}
    [NormedAddCommGroup E] [PseudoMetricSpace F] [PseudoMetricSpace G]
    {s : Set E} {g : F → G} {Kg : ℝ≥0} (hg : LipschitzWith Kg g)
    {f : E → F} (hf : LocallyLipschitzOn s f) :
    LocallyLipschitzOn s (fun x ↦ g (f x)) := by
  intro x₀ hx₀
  obtain ⟨Kf, t, ht_nhds, hlip⟩ := hf hx₀
  exact ⟨Kg * Kf, t, ht_nhds, hg.comp_lipschitzOnWith hlip⟩

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma lipschitzOnWith_of_continuousOn_of_mem_finite {E F F_idx : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F] [Finite F_idx]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} (hf : ContinuousOn f s)
    {g : F_idx → E → F} {K : NNReal} (hg : ∀ i : F_idx, LipschitzOnWith K (g i) s)
    (hcover : ∀ x ∈ s, ∃ i : F_idx, f x = g i x) :
    LipschitzOnWith K f s := by
  have := Fintype.ofFinite F_idx
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦
    hs hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_dist : ∀ t₁ t₂ : ℝ, dist (γ t₁) (γ t₂) = |t₁ - t₂| * dist y x := by
    intro t₁ t₂
    have hdiff : γ t₁ - γ t₂ = (t₁ - t₂) • (y - x) := by
      simp only [γ]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, dist_eq_norm]
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | dist (f (γ t)) (f x) ≤ (K : ℝ) * dist (γ t) x}
  have hA_closed : IsClosed A := by
    have hfγ : ContinuousOn (fun t ↦ f (γ t)) (Icc 0 1) := hf.comp hγ_cont.continuousOn hγ_mem
    have hg_cont : ContinuousOn
        (fun t ↦ dist (f (γ t)) (f x) - (K : ℝ) * dist (γ t) x) (Icc 0 1) :=
      (continuous_dist.comp_continuousOn (hfγ.prodMk continuousOn_const)).sub
        (continuousOn_const.mul
          (continuous_dist.comp_continuousOn (hγ_cont.continuousOn.prodMk continuousOn_const)))
    have hA_eq : A = Icc (0 : ℝ) 1 ∩
        (fun t ↦ dist (f (γ t)) (f x) - (K : ℝ) * dist (γ t) x) ⁻¹' Iic 0 := by
      ext t
      simp [A]
    rw [hA_eq]
    exact hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  let tStar := sSup A
  have htStar_mem : tStar ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have htStar_eq_one : tStar = 1 := by
    by_contra hne
    have htStar_lt : tStar < 1 := lt_of_le_of_ne htStar_mem.1.2 hne
    have hIoc_nhds : Ioc tStar 1 ∈ 𝓝[>] tStar := Ioc_mem_nhdsGT htStar_lt
    have hsub_Icc : Ioc tStar 1 ⊆ Icc 0 1 := fun t ht ↦ ⟨htStar_mem.1.1.trans ht.1.le, ht.2⟩
    have hfγ_cont : ContinuousWithinAt (fun t ↦ f (γ t)) (Ioi tStar) tStar :=
      (((hf.comp hγ_cont.continuousOn hγ_mem) tStar htStar_mem.1).mono
        hsub_Icc).mono_of_mem_nhdsWithin hIoc_nhds
    have hev_all : ∀ᶠ t in 𝓝[>] tStar,
        ∀ i : F_idx, f (γ tStar) ≠ g i (γ tStar) → f (γ t) ≠ g i (γ t) := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : f (γ tStar) = g i (γ tStar)
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hi h
      · have hgγ_cont : ContinuousWithinAt (fun t ↦ g i (γ t)) (Ioi tStar) tStar :=
          ((((hg i).continuousOn.comp hγ_cont.continuousOn hγ_mem) tStar htStar_mem.1).mono
            hsub_Icc).mono_of_mem_nhdsWithin hIoc_nhds
        have hne_tend : Tendsto (fun t ↦ (f (γ t), g i (γ t)))
            (𝓝[>] tStar) (𝓝 (f (γ tStar), g i (γ tStar))) :=
          hfγ_cont.prodMk_nhds hgγ_cont
        have hopen : IsOpen {p : F × F | p.1 ≠ p.2} := isOpen_compl_iff.mpr isClosed_diagonal
        filter_upwards [hne_tend (hopen.mem_nhds hi)] with t ht _
        exact ht
    obtain ⟨t₁, ht₁_mem, ht₁_prop⟩ := (Filter.Eventually.and hIoc_nhds hev_all).exists
    have ht₁_Icc : t₁ ∈ Icc 0 1 := hsub_Icc ht₁_mem
    obtain ⟨i₀, hi₀⟩ := hcover (γ t₁) (hγ_mem t₁ ht₁_Icc)
    have hi₀_star : f (γ tStar) = g i₀ (γ tStar) := by
      by_contra hnot
      exact ht₁_prop i₀ hnot hi₀
    have hlip_i₀ : dist (g i₀ (γ t₁)) (g i₀ (γ tStar)) ≤ (K : ℝ) * dist (γ t₁) (γ tStar) :=
      (hg i₀).dist_le_mul (γ t₁) (hγ_mem t₁ ht₁_Icc) (γ tStar) (hγ_mem tStar htStar_mem.1)
    have hγ0 : γ 0 = x := by simp [γ]
    have hseg : dist (γ t₁) (γ tStar) + dist (γ tStar) x = dist (γ t₁) x := by
      rw [← hγ0, hγ_dist, hγ_dist, hγ_dist, sub_zero, sub_zero,
        abs_of_pos (sub_pos.mpr ht₁_mem.1), abs_of_nonneg htStar_mem.1.1,
        abs_of_nonneg ht₁_Icc.1]
      ring
    have ht₁_A : t₁ ∈ A := by
      refine ⟨ht₁_Icc, ?_⟩
      calc dist (f (γ t₁)) (f x)
          ≤ dist (f (γ t₁)) (f (γ tStar)) + dist (f (γ tStar)) (f x) := dist_triangle _ _ _
        _ = dist (g i₀ (γ t₁)) (g i₀ (γ tStar)) + dist (f (γ tStar)) (f x) := by
            rw [hi₀, hi₀_star]
        _ ≤ (K : ℝ) * dist (γ t₁) (γ tStar) + (K : ℝ) * dist (γ tStar) x :=
            add_le_add hlip_i₀ htStar_mem.2
        _ = (K : ℝ) * (dist (γ t₁) (γ tStar) + dist (γ tStar) x) := by ring
        _ = (K : ℝ) * dist (γ t₁) x := by rw [hseg]
    have hle : t₁ ≤ tStar := le_csSup hA_bdd ht₁_A
    linarith [ht₁_mem.1]
  have h1_mem : (1 : ℝ) ∈ A := htStar_eq_one ▸ htStar_mem
  have hγ1 : γ 1 = y := by simp [γ]
  simpa [hγ1, dist_comm] using h1_mem.2

private lemma locallyLipschitzOn_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E]
    {M : E → Matrix ι ι ℝ} {U : Set E} (hU : IsOpen U)
    (hM : LocallyLipschitzOn U M) (hdet : ∀ x ∈ U, IsUnit (M x).det) :
    LocallyLipschitzOn U (fun x ↦ (M x)⁻¹) := by
  intro x₀ hx₀
  have hM_cont : ContinuousOn M U := hM.continuousOn
  have hinv_cont : ContinuousOn (fun x ↦ (M x)⁻¹) U := by
    have hdet_cont : ContinuousOn (fun x ↦ (M x).det) U :=
      continuous_id.matrix_det.comp_continuousOn hM_cont
    have hadj_cont : ContinuousOn (fun x ↦ (M x).adjugate) U :=
      continuous_id.matrix_adjugate.comp_continuousOn hM_cont
    have hsmul : ContinuousOn (fun x ↦ (M x).det⁻¹ • (M x).adjugate) U :=
      (hdet_cont.inv₀ fun x hx ↦ (hdet x hx).ne_zero).smul hadj_cont
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv] using hsmul
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨K₀, t₀, ht₀_nhds, hlip₀⟩ := hM hx₀
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.mem_nhdsWithin_iff.mp ht₀_nhds
  obtain ⟨r₃, hr₃_pos, hr₃_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hinv_cont x₀ hx₀) 1 zero_lt_one
  let r := min (r₁ / 2) (min (r₂ / 2) (r₃ / 2))
  have hr_pos : 0 < r := by positivity
  let C : ℝ := ‖(M x₀)⁻¹‖ + 1
  have hC_nn : 0 ≤ C := by positivity
  let K₁ : ℝ≥0 := ⟨C * C * (K₀ : ℝ), by positivity⟩
  refine ⟨K₁, Metric.ball x₀ r,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr_pos), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hx_U : x ∈ U := hr₁_ball (Metric.ball_subset_ball
    (by linarith [min_le_left (r₁ / 2) (min (r₂ / 2) (r₃ / 2))]) hx)
  have hy_U : y ∈ U := hr₁_ball (Metric.ball_subset_ball
    (by linarith [min_le_left (r₁ / 2) (min (r₂ / 2) (r₃ / 2))]) hy)
  have hx_t₀ : x ∈ t₀ := hr₂_ball ⟨Metric.ball_subset_ball (by
    have := min_le_right (r₁ / 2) (min (r₂ / 2) (r₃ / 2))
    have := min_le_left (r₂ / 2) (r₃ / 2)
    linarith) hx, hx_U⟩
  have hy_t₀ : y ∈ t₀ := hr₂_ball ⟨Metric.ball_subset_ball (by
    have := min_le_right (r₁ / 2) (min (r₂ / 2) (r₃ / 2))
    have := min_le_left (r₂ / 2) (r₃ / 2)
    linarith) hy, hy_U⟩
  have hx_bound : ‖(M x)⁻¹‖ ≤ C := by
    have hbx : x ∈ Metric.ball x₀ r₃ := Metric.ball_subset_ball (by
      have := min_le_right (r₁ / 2) (min (r₂ / 2) (r₃ / 2))
      have := min_le_right (r₂ / 2) (r₃ / 2)
      linarith) hx
    have hd := hr₃_ball hx_U hbx
    rw [dist_eq_norm] at hd
    have htri := norm_sub_norm_le (M x)⁻¹ (M x₀)⁻¹
    linarith
  have hy_bound : ‖(M y)⁻¹‖ ≤ C := by
    have hby : y ∈ Metric.ball x₀ r₃ := Metric.ball_subset_ball (by
      have := min_le_right (r₁ / 2) (min (r₂ / 2) (r₃ / 2))
      have := min_le_right (r₂ / 2) (r₃ / 2)
      linarith) hy
    have hd := hr₃_ball hy_U hby
    rw [dist_eq_norm] at hd
    have htri := norm_sub_norm_le (M y)⁻¹ (M x₀)⁻¹
    linarith
  have hid : (M x)⁻¹ - (M y)⁻¹ = (M x)⁻¹ * (M y - M x) * (M y)⁻¹ := by
    have hMx : (M x)⁻¹ * M x = 1 := Matrix.nonsing_inv_mul _ (hdet x hx_U)
    have hMy : M y * (M y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (hdet y hy_U)
    have h1 : (M x)⁻¹ - (M y)⁻¹ = (M x)⁻¹ * 1 - 1 * (M y)⁻¹ := by simp
    rw [h1]
    conv_lhs =>
      arg 1
      rw [← hMy]
    conv_lhs =>
      arg 2
      rw [← hMx]
    noncomm_ring
  rw [dist_eq_norm, hid]
  have hM_lip := hlip₀.dist_le_mul x hx_t₀ y hy_t₀
  rw [dist_comm, dist_eq_norm] at hM_lip
  have hmul_bd : ‖(M x)⁻¹ * (M y - M x) * (M y)⁻¹‖ ≤ C * ((K₀ : ℝ) * dist x y) * C :=
    calc ‖(M x)⁻¹ * (M y - M x) * (M y)⁻¹‖
        ≤ ‖(M x)⁻¹ * (M y - M x)‖ * ‖(M y)⁻¹‖ := norm_mul_le _ _
      _ ≤ ‖(M x)⁻¹‖ * ‖M y - M x‖ * ‖(M y)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ C * ((K₀ : ℝ) * dist x y) * C := by
          have h1 : ‖(M x)⁻¹‖ * ‖M y - M x‖ ≤ C * ((K₀ : ℝ) * dist x y) :=
            mul_le_mul hx_bound hM_lip (norm_nonneg _) hC_nn
          exact mul_le_mul h1 hy_bound (norm_nonneg _)
            (mul_nonneg hC_nn (mul_nonneg K₀.2 dist_nonneg))
  have hrhs : C * ((K₀ : ℝ) * dist x y) * C = (K₁ : ℝ) * dist x y := by
    change C * ((K₀ : ℝ) * dist x y) * C = (C * C * (K₀ : ℝ)) * dist x y
    ring
  exact hmul_bd.trans_eq hrhs

end LipschitzHelpers

/-! ### 2. Active-Set KKT Branches and Local Lipschitz Continuity (Lemma 3) -/

section LipschitzMain

variable {n m : ℕ}

/-- Valid active constraint set predicate: at most one side (`inl i` or `inr i`) is active per
output channel `i`. -/
def IsValidActiveSet (m : ℕ) (I : Finset (Fin m ⊕ Fin m)) : Prop :=
  ∀ i : Fin m, ¬(Sum.inl i ∈ I ∧ Sum.inr i ∈ I)

theorem isValidActiveSet_def (m : ℕ) (I : Finset (Fin m ⊕ Fin m)) :
    IsValidActiveSet m I = ∀ i : Fin m, ¬(Sum.inl i ∈ I ∧ Sum.inr i ∈ I) := by rfl

/-- At most `m` constraints in the multi-ECBF QP can be simultaneously active
(`main.tex:320-329`, Lemma 3). -/
theorem card_le_of_isValidActiveSet {m : ℕ} {I : Finset (Fin m ⊕ Fin m)}
    (hI : IsValidActiveSet m I) : I.card ≤ m := by
  classical
  have hinj : Set.InjOn (Sum.elim id id : Fin m ⊕ Fin m → Fin m) (I : Set (Fin m ⊕ Fin m)) := by
    intro a ha b hb hab
    rcases a with i | i <;> rcases b with j | j
    · simpa using hab
    · simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hab
      subst hab
      exact False.elim (hI i ⟨ha, hb⟩)
    · simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hab
      subst hab
      exact False.elim (hI i ⟨hb, ha⟩)
    · simpa using hab
  have hcard := Finset.card_image_of_injOn hinj
  have hsub : I.image (Sum.elim id id) ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
  calc I.card = (I.image (Sum.elim id id)).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card hsub
    _ = m := by simp

/-- Active constraint gradients (`multiECBFConstraintDir`) indexed by any valid active set `I` are
linearly independent over `ℝ` (`main.tex:327-335`, LICQ for Lemma 3). -/
theorem linearIndependent_multiECBFActiveRows {n m : ℕ} (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    {I : Finset (Fin m ⊕ Fin m)} (hI : IsValidActiveSet m I)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ E_set) :
    LinearIndependent ℝ (fun a : {j // j ∈ I} ↦ multiECBFConstraintDir sys y r x a.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro w hw
  let μ : Fin m → ℝ := fun i ↦
    (if hi : Sum.inl i ∈ I then w ⟨Sum.inl i, hi⟩ else 0) -
      (if hi : Sum.inr i ∈ I then w ⟨Sum.inr i, hi⟩ else 0)
  have hBμ : (decouplingMatrix sys y r x)ᵀ *ᵥ μ = 0 := by
    ext l
    have hl := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp l) hw
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply] at hl
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    have hsum_eq : ∑ i : Fin m, decouplingMatrix sys y r x i l * μ i =
        ∑ a : {j // j ∈ I}, w a * (multiECBFConstraintDir sys y r x a.1).ofLp l := by
      have h1 : ∑ a : {j // j ∈ I}, w a * (multiECBFConstraintDir sys y r x a.1).ofLp l =
          ∑ j : Fin m ⊕ Fin m,
            if hj : j ∈ I then
              w ⟨j, hj⟩ * (multiECBFConstraintDir sys y r x j).ofLp l
            else 0 := by
        have h_lhs : ∑ a : {j // j ∈ I}, w a * (multiECBFConstraintDir sys y r x a.1).ofLp l =
            ∑ a : {j // j ∈ I},
              if hj : a.1 ∈ I then
                w ⟨a.1, hj⟩ * (multiECBFConstraintDir sys y r x a.1).ofLp l
              else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by simp [a.2]
        rw [h_lhs, Finset.sum_coe_sort I (fun j ↦
          if hj : j ∈ I then
            w ⟨j, hj⟩ * (multiECBFConstraintDir sys y r x j).ofLp l
          else 0)]
        exact Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [hj]
      rw [h1, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [μ, multiECBFConstraintDir_inl, multiECBFConstraintDir_inr,
        decouplingRow_apply, decouplingMatrix_apply, WithLp.ofLp_neg, Pi.neg_apply]
      split_ifs <;> ring
    rw [hsum_eq, hl]
  have hdetT : IsUnit (decouplingMatrix sys y r x)ᵀ.det := by
    simpa [Matrix.det_transpose] using det_decouplingMatrix_isUnit hrel hx
  have hμ0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT.ne_zero hBμ
  intro ⟨j, hj⟩
  rcases j with i | i
  · have hnot : Sum.inr i ∉ I := fun h2 ↦ hI i ⟨hj, h2⟩
    have hμi := congrFun hμ0 i
    simp only [μ, hj, hnot, ↓reduceDIte, sub_zero, Pi.zero_apply] at hμi
    exact hμi
  · have hnot : Sum.inl i ∉ I := fun h1 ↦ hI i ⟨h1, hj⟩
    have hμi := congrFun hμ0 i
    simp only [μ, hj, hnot, ↓reduceDIte, zero_sub, neg_eq_zero, Pi.zero_apply] at hμi
    exact hμi

/-- Closed-form equality-constrained KKT branch associated with active set `I`. -/
noncomputable def multiECBFActiveBranch (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (I : Finset (Fin m ⊕ Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) := by
  classical
  let D_I : Matrix {j // j ∈ I} (Fin m) ℝ :=
    Matrix.of fun a l ↦ (multiECBFConstraintDir sys y r x a.1).ofLp l
  let c_I : {j // j ∈ I} → ℝ :=
    fun a ↦ multiECBFConstraintVec sys y r hr α yMin yMax x a.1
  let M_I := D_I * (G x)⁻¹ * D_Iᵀ
  let lam_I := -(M_I⁻¹ *ᵥ (c_I + D_I *ᵥ (kd x).ofLp))
  exact WithLp.toLp 2 ((kd x).ofLp + (G x)⁻¹ *ᵥ (D_Iᵀ *ᵥ lam_I))

theorem multiECBFActiveBranch_def (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (I : Finset (Fin m ⊕ Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    multiECBFActiveBranch sys y r hr α yMin yMax G kd I x =
      let D_I : Matrix {j // j ∈ I} (Fin m) ℝ :=
        Matrix.of fun a l ↦ (multiECBFConstraintDir sys y r x a.1).ofLp l
      let c_I : {j // j ∈ I} → ℝ :=
        fun a ↦ multiECBFConstraintVec sys y r hr α yMin yMax x a.1
      let M_I := D_I * (G x)⁻¹ * D_Iᵀ
      let lam_I := -(M_I⁻¹ *ᵥ (c_I + D_I *ᵥ (kd x).ofLp))
      WithLp.toLp 2 ((kd x).ofLp + (G x)⁻¹ *ᵥ (D_Iᵀ *ᵥ lam_I)) := by
  classical
  rfl

private lemma posDef_of_isHermitian_of_dotProduct_mulVec_pos {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hH : M.IsHermitian) (hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)) :
    M.PosDef := by
  classical
  refine ⟨hH, fun w hw ↦ ?_⟩
  have hne : (⇑w : ι → ℝ) ≠ 0 := DFunLike.coe_injective.ne hw
  have h1 : (w.sum fun i xi ↦ w.sum fun j xj ↦ star xi * M i j * xj) = (⇑w) ⬝ᵥ (M *ᵥ ⇑w) := by
    simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [h1]
  exact hpos ⇑w hne

private lemma locallyLipschitzOn_multiECBFInputs {n m : ℕ} (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hg : ∀ l : Fin m, ContDiffOn ℝ 1 (sys.controlCol l) E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set) :
    (∀ j : Fin m ⊕ Fin m,
      LocallyLipschitzOn E_set (fun z ↦ multiECBFConstraintVec sys y r hr α yMin yMax z j)) ∧
    (∀ (j : Fin m ⊕ Fin m) (l : Fin m),
      LocallyLipschitzOn E_set (fun z ↦ (multiECBFConstraintDir sys y r z j).ofLp l)) := by
  have hy_lip : ∀ i : Fin m, LocallyLipschitzOn E_set (fun z ↦ (y z).ofLp i) := fun i ↦
    locallyLipschitzOn_of_contDiffOn_one hE
      ((hy_smooth i).of_le (by exact_mod_cast (show 1 ≤ r i + 1 by omega)))
  have hlie_lip : ∀ (i : Fin m) (k : ℕ), k ≤ r i →
      LocallyLipschitzOn E_set (iteratedLieDeriv sys.f k (fun z ↦ (y z).ofLp i)) := by
    intro i k hk
    have hcd : ContDiffOn ℝ 1 (iteratedLieDeriv sys.f k (fun z ↦ (y z).ofLp i)) E_set := by
      refine contDiffOn_iteratedLieDeriv hE (hf i) (hy_smooth i) k ?_ ?_
      · intro _
        exact_mod_cast (show 1 + (k - 1) ≤ r i by omega)
      · exact_mod_cast (show 1 + k ≤ r i + 1 by omega)
    exact locallyLipschitzOn_of_contDiffOn_one hE hcd
  have hb_lip : ∀ i l : Fin m,
      LocallyLipschitzOn E_set (fun z ↦ (decouplingRow sys y r z i).ofLp l) := by
    intro i l
    have hcd_prev :
        ContDiffOn ℝ 2 (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i)) E_set := by
      refine contDiffOn_iteratedLieDeriv hE (hf i) (hy_smooth i) (r i - 1) ?_ ?_
      · intro _
        exact_mod_cast (show 2 + (r i - 1 - 1) ≤ r i by have := hr i; omega)
      · exact_mod_cast (show 2 + (r i - 1) ≤ r i + 1 by have := hr i; omega)
    have hcd : ContDiffOn ℝ 1
        (lieDeriv (sys.controlCol l)
          (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i))) E_set :=
      contDiffOn_lieDeriv hE (hg l) hcd_prev (by norm_num)
    simpa [decouplingRow_apply] using locallyLipschitzOn_of_contDiffOn_one hE hcd
  have ha_lip : ∀ i : Fin m,
      LocallyLipschitzOn E_set (fun z ↦ multiECBFDriftCoeff sys y r α z i) := by
    intro i
    simp only [multiECBFDriftCoeff_def]
    refine LocallyLipschitzOn.add (hlie_lip i (r i) le_rfl) ?_
    refine locallyLipschitzOn_finset_sum Finset.univ fun j _ ↦ ?_
    exact locallyLipschitzOn_const_mul _ (hlie_lip i (j.1 + 1) (by omega))
  refine ⟨fun j ↦ ?_, fun j l ↦ ?_⟩
  · rcases j with i | i
    · have hc1 : LocallyLipschitzOn E_set
          (fun z ↦ multiECBFDriftCoeff sys y r α z i +
            α i ⟨0, hr i⟩ * ((y z).ofLp i - yMin i)) :=
        LocallyLipschitzOn.add (ha_lip i)
          (locallyLipschitzOn_const_mul _
            (LocallyLipschitzOn.sub (hy_lip i)
              (locallyLipschitzOn_of_lipschitzWith (LipschitzWith.const _))))
      simpa [multiECBFConstraintVec_inl] using hc1
    · have hc2 : LocallyLipschitzOn E_set
          (fun z ↦ -multiECBFDriftCoeff sys y r α z i -
            α i ⟨0, hr i⟩ * ((y z).ofLp i - yMax i)) :=
        LocallyLipschitzOn.sub (LocallyLipschitzOn.neg (ha_lip i))
          (locallyLipschitzOn_const_mul _
            (LocallyLipschitzOn.sub (hy_lip i)
              (locallyLipschitzOn_of_lipschitzWith (LipschitzWith.const _))))
      simpa [multiECBFConstraintVec_inr] using hc2
  · rcases j with i | i
    · simpa [multiECBFConstraintDir_inl] using hb_lip i l
    · have hneg := LocallyLipschitzOn.neg (hb_lip i l)
      convert hneg using 2 with z
      simp [multiECBFConstraintDir_inr]

private lemma multiECBFActiveBranch_posDef {n m : ℕ} (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (I : Finset (Fin m ⊕ Fin m)) (hI : IsValidActiveSet m I)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ E_set) :
    let D_I : Matrix {j // j ∈ I} (Fin m) ℝ :=
      Matrix.of fun a l ↦ (multiECBFConstraintDir sys y r x a.1).ofLp l
    (D_I * (G x)⁻¹ * D_Iᵀ).PosDef := by
  intro D_I
  have hGinv_pd : (G x)⁻¹.PosDef := (hG x hx).inv
  have hGinv_herm : (G x)⁻¹.IsHermitian := hGinv_pd.isHermitian
  refine posDef_of_isHermitian_of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ (_ : l₁ ∈ Finset.univ) ↦
      Finset.sum_congr rfl fun l₂ (_ : l₂ ∈ Finset.univ) ↦ ?_
    have hGij : (G x)⁻¹ l₂ l₁ = (G x)⁻¹ l₁ l₂ := by
      simpa using congr_fun (congr_fun hGinv_herm.eq l₁) l₂
    rw [hGij]
    ring
  · have hquad : w ⬝ᵥ ((D_I * (G x)⁻¹ * D_Iᵀ) *ᵥ w) =
        (D_Iᵀ *ᵥ w) ⬝ᵥ ((G x)⁻¹ *ᵥ (D_Iᵀ *ᵥ w)) := by
      calc w ⬝ᵥ ((D_I * (G x)⁻¹ * D_Iᵀ) *ᵥ w)
          = w ⬝ᵥ (D_I *ᵥ ((G x)⁻¹ *ᵥ (D_Iᵀ *ᵥ w))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (w ᵥ* D_I) ⬝ᵥ ((G x)⁻¹ *ᵥ (D_Iᵀ *ᵥ w)) :=
              Matrix.dotProduct_mulVec w D_I _
        _ = (D_Iᵀ *ᵥ w) ⬝ᵥ ((G x)⁻¹ *ᵥ (D_Iᵀ *ᵥ w)) := by
              rw [Matrix.mulVec_transpose]
    rw [hquad]
    have hDv_ne : D_Iᵀ *ᵥ w ≠ 0 := by
      intro hDv
      have hli := Fintype.linearIndependent_iff.mp
        (linearIndependent_multiECBFActiveRows sys y r hrel hI hx) w
      have hsum : ∑ a : {j // j ∈ I}, w a • multiECBFConstraintDir sys y r x a.1 = 0 := by
        ext l
        have hl := congrFun hDv l
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D_I, Matrix.of_apply,
          Pi.zero_apply] at hl
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          WithLp.ofLp_zero, Pi.zero_apply]
        simpa [mul_comm] using hl
      exact hw (funext (hli hsum))
    let vF : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm (D_Iᵀ *ᵥ w)
    have hvF_ne : vF ≠ 0 := by
      intro hvF
      apply hDv_ne
      ext l
      simpa [vF] using DFunLike.congr_fun hvF l
    have hpos := hGinv_pd.2 hvF_ne
    simpa [vF, Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
      mul_assoc] using hpos

private lemma locallyLipschitzOn_multiECBFActiveBranch {n m : ℕ} (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (hG_lip : LocallyLipschitzOn E_set G)
    {kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hkd_lip : LocallyLipschitzOn E_set kd)
    (hc_lip : ∀ j : Fin m ⊕ Fin m,
      LocallyLipschitzOn E_set (fun z ↦ multiECBFConstraintVec sys y r hr α yMin yMax z j))
    (hd_lip : ∀ (j : Fin m ⊕ Fin m) (l : Fin m),
      LocallyLipschitzOn E_set (fun z ↦ (multiECBFConstraintDir sys y r z j).ofLp l))
    (I : Finset (Fin m ⊕ Fin m)) (hI : IsValidActiveSet m I) :
    LocallyLipschitzOn E_set (multiECBFActiveBranch sys y r hr α yMin yMax G kd I) := by
  classical
  have hpi_lip : ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
      {f : EuclideanSpace ℝ (Fin n) → κ → ℝ},
      (∀ a : κ, LocallyLipschitzOn E_set (fun x ↦ f x a)) →
      LocallyLipschitzOn E_set f := by
    intro κ _ _ f hf_entry
    have heq : f = fun x ↦ ∑ a : κ, (f x a) • Pi.single a (1 : ℝ) := by
      ext x b
      simp [Finset.sum_apply, Pi.single_apply]
    rw [heq]
    exact locallyLipschitzOn_finset_sum Finset.univ fun a _ ↦
      locallyLipschitzOn_smul_const (hf_entry a) _
  have hmat_lip : ∀ {κ₁ κ₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
      {M : EuclideanSpace ℝ (Fin n) → Matrix κ₁ κ₂ ℝ},
      (∀ a b, LocallyLipschitzOn E_set (fun x ↦ M x a b)) →
      LocallyLipschitzOn E_set M := by
    intro κ₁ κ₂ _ _ _ _ M hM
    have heq : M = fun x ↦ ∑ a : κ₁, ∑ b : κ₂, (M x a b) • Matrix.single a b (1 : ℝ) := by
      ext x a' b'
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [heq]
    exact locallyLipschitzOn_finset_sum Finset.univ fun a _ ↦
      locallyLipschitzOn_finset_sum Finset.univ fun b _ ↦
        locallyLipschitzOn_smul_const (hM a b) _
  have hmul_mat : ∀ {κ₁ κ₂ κ₃ : Type} [Fintype κ₁] [DecidableEq κ₁]
      [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₃] [DecidableEq κ₃]
      {A : EuclideanSpace ℝ (Fin n) → Matrix κ₁ κ₂ ℝ}
      {B : EuclideanSpace ℝ (Fin n) → Matrix κ₂ κ₃ ℝ},
      LocallyLipschitzOn E_set A → LocallyLipschitzOn E_set B →
      LocallyLipschitzOn E_set (fun x ↦ A x * B x) := by
    intro κ₁ κ₂ κ₃ _ _ _ _ _ _ A B hA hB
    refine hmat_lip fun a c ↦ ?_
    simp only [Matrix.mul_apply]
    refine locallyLipschitzOn_finset_sum Finset.univ fun b _ ↦ ?_
    let projA : Matrix κ₁ κ₂ ℝ →L[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : κ₂ ↦ ℝ) b).comp
        (LinearMap.proj (R := ℝ) (φ := fun _ : κ₁ ↦ κ₂ → ℝ) a) |>.toContinuousLinearMap
    let projB : Matrix κ₂ κ₃ ℝ →L[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : κ₃ ↦ ℝ) c).comp
        (LinearMap.proj (R := ℝ) (φ := fun _ : κ₂ ↦ κ₃ → ℝ) b) |>.toContinuousLinearMap
    exact locallyLipschitzOn_mul_real
      (locallyLipschitzOn_comp_lipschitzWith projA.lipschitzWith hA)
      (locallyLipschitzOn_comp_lipschitzWith projB.lipschitzWith hB)
  have hmulVec_mat : ∀ {κ₁ κ₂ : Type} [Fintype κ₁] [DecidableEq κ₁]
      [Fintype κ₂] [DecidableEq κ₂]
      {A : EuclideanSpace ℝ (Fin n) → Matrix κ₁ κ₂ ℝ}
      {v : EuclideanSpace ℝ (Fin n) → κ₂ → ℝ},
      LocallyLipschitzOn E_set A → LocallyLipschitzOn E_set v →
      LocallyLipschitzOn E_set (fun x ↦ A x *ᵥ v x) := by
    intro κ₁ κ₂ _ _ _ _ A v hA hv
    refine hpi_lip fun a ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine locallyLipschitzOn_finset_sum Finset.univ fun b _ ↦ ?_
    let projA : Matrix κ₁ κ₂ ℝ →L[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : κ₂ ↦ ℝ) b).comp
        (LinearMap.proj (R := ℝ) (φ := fun _ : κ₁ ↦ κ₂ → ℝ) a) |>.toContinuousLinearMap
    let projV : (κ₂ → ℝ) →L[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : κ₂ ↦ ℝ) b).toContinuousLinearMap
    exact locallyLipschitzOn_mul_real
      (locallyLipschitzOn_comp_lipschitzWith projA.lipschitzWith hA)
      (locallyLipschitzOn_comp_lipschitzWith projV.lipschitzWith hv)
  have hG_det : ∀ x ∈ E_set, IsUnit (G x).det :=
    fun x hx ↦ IsUnit.mk0 (G x).det (hG x hx).det_pos.ne'
  have hG_inv_lip : LocallyLipschitzOn E_set (fun x ↦ (G x)⁻¹) :=
    locallyLipschitzOn_matrix_inv hE hG_lip hG_det
  let D_I : EuclideanSpace ℝ (Fin n) → Matrix {j // j ∈ I} (Fin m) ℝ := fun x ↦
    Matrix.of fun a l ↦ (multiECBFConstraintDir sys y r x a.1).ofLp l
  let c_I : EuclideanSpace ℝ (Fin n) → {j // j ∈ I} → ℝ := fun x a ↦
    multiECBFConstraintVec sys y r hr α yMin yMax x a.1
  have hDI_lip : LocallyLipschitzOn E_set D_I :=
    hmat_lip fun a l ↦ hd_lip a.1 l
  have hDIT_lip : LocallyLipschitzOn E_set (fun x ↦ (D_I x)ᵀ) :=
    hmat_lip fun l a ↦ hd_lip a.1 l
  have hcI_lip : LocallyLipschitzOn E_set c_I :=
    hpi_lip fun a ↦ hc_lip a.1
  have hkd_ofLp_lip : LocallyLipschitzOn E_set (fun x ↦ (kd x).ofLp) :=
    locallyLipschitzOn_comp_lipschitzWith (EuclideanSpace.equiv (Fin m) ℝ).lipschitzWith hkd_lip
  have hMI_lip : LocallyLipschitzOn E_set (fun x ↦ D_I x * (G x)⁻¹ * (D_I x)ᵀ) :=
    hmul_mat (hmul_mat hDI_lip hG_inv_lip) hDIT_lip
  have hMI_det : ∀ x ∈ E_set, IsUnit (D_I x * (G x)⁻¹ * (D_I x)ᵀ).det :=
    fun x hx ↦ IsUnit.mk0 _ (multiECBFActiveBranch_posDef sys y r hrel hG I hI hx).det_pos.ne'
  have hMI_inv_lip : LocallyLipschitzOn E_set (fun x ↦ (D_I x * (G x)⁻¹ * (D_I x)ᵀ)⁻¹) :=
    locallyLipschitzOn_matrix_inv hE hMI_lip hMI_det
  have hlam_lip : LocallyLipschitzOn E_set
      (fun x ↦ -((D_I x * (G x)⁻¹ * (D_I x)ᵀ)⁻¹ *ᵥ (c_I x + D_I x *ᵥ (kd x).ofLp))) :=
    LocallyLipschitzOn.neg (hmulVec_mat hMI_inv_lip
      (LocallyLipschitzOn.add hcI_lip (hmulVec_mat hDI_lip hkd_ofLp_lip)))
  have hvec_lip : LocallyLipschitzOn E_set
      (fun x ↦ (kd x).ofLp + (G x)⁻¹ *ᵥ ((D_I x)ᵀ *ᵥ
        (-((D_I x * (G x)⁻¹ * (D_I x)ᵀ)⁻¹ *ᵥ (c_I x + D_I x *ᵥ (kd x).ofLp))))) :=
    LocallyLipschitzOn.add hkd_ofLp_lip (hmulVec_mat hG_inv_lip (hmulVec_mat hDIT_lip hlam_lip))
  have htoLp_lip : LipschitzWith
      ‖((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap :
        (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m))‖₊
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
    ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap).lipschitzWith
  exact locallyLipschitzOn_comp_lipschitzWith htoLp_lip hvec_lip

private lemma multiECBFQPController_mem_activeBranch {n m : ℕ} (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ E_set) :
    ∃ I : {I : Finset (Fin m ⊕ Fin m) // IsValidActiveSet m I},
      multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd x =
        multiECBFActiveBranch sys y r hr α yMin yMax G kd I.1 x := by
  classical
  let uStar := multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd
  have hopt := multiECBFQPController_spec sys y r hr hrel α hα1 yMin yMax hy hG kd hx
  have hGsymm : (G x).IsSymm := isSymm_of_posDef (hG x hx)
  have hqp :=
    (isMultiECBFQPMinimizer_iff_isQPPrimalOpt sys y r hr α yMin yMax hGsymm kd _).mp hopt
  obtain ⟨lam, hkkt⟩ := exists_isQPKKT_of_isQPPrimalOpt hGsymm hqp
  let c := multiECBFConstraintVec sys y r hr α yMin yMax x
  let J := multiECBFConstraintMatrix sys y r x
  let I : Finset (Fin m ⊕ Fin m) :=
    Finset.univ.filter fun j ↦ c j + ⟪multiECBFConstraintDir sys y r x j, uStar x⟫ = 0
  have hI_valid : IsValidActiveSet m I := by
    intro i ⟨h1, h2⟩
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp only [c, multiECBFConstraintVec_inl, multiECBFConstraintVec_inr,
      multiECBFConstraintDir_inl, multiECBFConstraintDir_inr, inner_neg_left] at h1 h2
    have hpos : 0 < α i ⟨0, hr i⟩ * (yMax i - yMin i) :=
      mul_pos (hα1 i) (sub_pos.mpr (hy i))
    linarith
  refine ⟨⟨I, hI_valid⟩, ?_⟩
  have hlam_zero : ∀ j ∉ I, lam j = 0 := by
    intro j hj
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hcs := hkkt.comp_slack j
    have hdiff : ((-J) *ᵥ (uStar x).ofLp) j - c j =
        -(c j + ⟪multiECBFConstraintDir sys y r x j, uStar x⟫) := by
      simp [J, multiECBFConstraintMatrix_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply,
        mul_comm]
      ring
    rw [hdiff, mul_neg, neg_eq_zero, mul_eq_zero] at hcs
    exact hcs.resolve_right hj
  let D_I : Matrix {j // j ∈ I} (Fin m) ℝ :=
    Matrix.of fun a l ↦ (multiECBFConstraintDir sys y r x a.1).ofLp l
  let c_I : {j // j ∈ I} → ℝ := fun a ↦ c a.1
  let lam_I : {j // j ∈ I} → ℝ := fun a ↦ lam a.1
  have hJT_lam : (-J)ᵀ *ᵥ lam = -(D_Iᵀ *ᵥ lam_I) := by
    ext l
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, J,
      D_I, lam_I, Matrix.of_apply]
    have hsub : ∑ a : {j // j ∈ I}, (multiECBFConstraintDir sys y r x a.1).ofLp l * lam a.1 =
        ∑ j : Fin m ⊕ Fin m, (multiECBFConstraintDir sys y r x j).ofLp l * lam j := by
      rw [← Finset.sum_subtype I (fun _ ↦ Iff.rfl)
        (fun j ↦ (multiECBFConstraintDir sys y r x j).ofLp l * lam j)]
      exact Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by rw [hlam_zero j hj, mul_zero]
    rw [hsub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.neg_apply, multiECBFConstraintMatrix_apply]
    ring
  have hstat := hkkt.stationarity
  rw [hJT_lam] at hstat
  have hGu : G x *ᵥ (uStar x).ofLp = G x *ᵥ (kd x).ofLp + D_Iᵀ *ᵥ lam_I := by
    ext l
    have hl := congrFun hstat l
    change -(G x *ᵥ (kd x).ofLp) l + (G x *ᵥ (uStar x).ofLp) l + -(D_Iᵀ *ᵥ lam_I) l = 0 at hl
    simp only [Pi.add_apply]
    linarith
  have hG_det : IsUnit (G x).det := IsUnit.mk0 (G x).det (hG x hx).det_pos.ne'
  have hGinv_cancel : ∀ v : Fin m → ℝ, (G x)⁻¹ *ᵥ (G x *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG_det, Matrix.one_mulVec]
  have hu_eq : (uStar x).ofLp = (kd x).ofLp + (G x)⁻¹ *ᵥ (D_Iᵀ *ᵥ lam_I) := by
    have hmul := congrArg (fun v : Fin m → ℝ ↦ (G x)⁻¹ *ᵥ v) hGu
    rw [hGinv_cancel, Matrix.mulVec_add, hGinv_cancel] at hmul
    exact hmul
  have hact : c_I + D_I *ᵥ (uStar x).ofLp = 0 := by
    ext ⟨j, hj⟩
    have hj' : c j + ⟪multiECBFConstraintDir sys y r x j, uStar x⟫ = 0 := by
      simpa [I] using hj
    simp only [Pi.add_apply, Pi.zero_apply, c_I, D_I, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    have hdot : ∑ l : Fin m, (multiECBFConstraintDir sys y r x j).ofLp l * (uStar x).ofLp l =
        ⟪multiECBFConstraintDir sys y r x j, uStar x⟫ := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hdot, hj']
  have hact' : c_I + (D_I * (G x)⁻¹ * D_Iᵀ) *ᵥ lam_I + D_I *ᵥ (kd x).ofLp = 0 := by
    rw [hu_eq, Matrix.mulVec_add] at hact
    have hassoc : D_I *ᵥ ((G x)⁻¹ *ᵥ (D_Iᵀ *ᵥ lam_I)) = (D_I * (G x)⁻¹ * D_Iᵀ) *ᵥ lam_I := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hassoc] at hact
    ext a
    have ha := congrFun hact a
    simp only [Pi.add_apply, Pi.zero_apply] at ha ⊢
    linarith
  let M_I := D_I * (G x)⁻¹ * D_Iᵀ
  have hM_det : IsUnit M_I.det :=
    IsUnit.mk0 _ (multiECBFActiveBranch_posDef sys y r hrel hG I hI_valid hx).det_pos.ne'
  have hlamI_eq : lam_I = -(M_I⁻¹ *ᵥ (c_I + D_I *ᵥ (kd x).ofLp)) := by
    have h1 : M_I *ᵥ lam_I = -(c_I + D_I *ᵥ (kd x).ofLp) := by
      ext a
      have ha := congrFun hact' a
      simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply, M_I] at ha ⊢
      linarith
    have h2 := congrArg (fun v : {j // j ∈ I} → ℝ ↦ M_I⁻¹ *ᵥ v) h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mulVec,
      Matrix.mulVec_neg] at h2
    exact h2
  ext l
  change (uStar x).ofLp l =
    ((kd x).ofLp + (G x)⁻¹ *ᵥ (D_Iᵀ *ᵥ -(M_I⁻¹ *ᵥ (c_I + D_I *ᵥ (kd x).ofLp)))) l
  rw [hu_eq, hlamI_eq]

private lemma continuousOn_multiECBFQPObj {n m : ℕ}
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG_cont : ContinuousOn G E_set)
    {kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hkd_cont : ContinuousOn kd E_set) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        multiECBFQPObj G kd p.1 p.2) (E_set ×ˢ univ) := by
  have hsum : ∀ {ι : Type} (s : Finset ι)
      {f : ι → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ},
      (∀ i ∈ s, ContinuousOn (f i) (E_set ×ˢ univ)) →
      ContinuousOn (fun p ↦ ∑ i ∈ s, f i p) (E_set ×ˢ univ) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      have heq : (fun p ↦ ∑ i ∈ insert a s, f i p) = fun p ↦ f a p + ∑ i ∈ s, f i p := by
        ext p; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  simp only [multiECBFQPObj_def]
  refine continuousOn_const.mul ?_
  have hkd_fst : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ (kd p.1).ofLp)
      (E_set ×ˢ univ) :=
    (EuclideanSpace.equiv (Fin m) ℝ).continuous.comp_continuousOn
      (hkd_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
  have hdiff : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      p.2.ofLp - (kd p.1).ofLp) (E_set ×ˢ univ) :=
    ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp continuous_snd).continuousOn.sub hkd_fst
  have hmulV : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      G p.1 *ᵥ (p.2.ofLp - (kd p.1).ofLp)) (E_set ×ˢ univ) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine hsum Finset.univ fun j _ ↦ ?_
    have hGij : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        G p.1 i j) (E_set ×ˢ univ) :=
      (continuous_apply j |>.comp (continuous_apply i)).comp_continuousOn
        (hG_cont.comp continuous_fst.continuousOn Set.mapsTo_fst_prod)
    have hdj : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (p.2.ofLp - (kd p.1).ofLp) j) (E_set ×ˢ univ) :=
      (continuous_apply j).comp_continuousOn hdiff
    exact hGij.mul hdj
  refine hsum Finset.univ fun i _ ↦ ?_
  exact ((continuous_apply i).comp_continuousOn hdiff).mul
    ((continuous_apply i).comp_continuousOn hmulV)

private lemma exists_seq_feasible_tendsto {n m : ℕ} (hm_pos : 0 < m)
    (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hc_cont : ∀ j : Fin m ⊕ Fin m,
      ContinuousOn (fun z ↦ multiECBFConstraintVec sys y r hr α yMin yMax z j) E_set)
    (hd_cont : ∀ j : Fin m ⊕ Fin m,
      ContinuousOn (fun z ↦ multiECBFConstraintDir sys y r z j) E_set)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ E_set)
    {z_seq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hz_mem : ∀ k, z_seq k ∈ E_set) (hz_lim : Tendsto z_seq atTop (𝓝 x₀)) :
    ∃ w : ℕ → EuclideanSpace ℝ (Fin m),
      Tendsto w atTop
        (𝓝 (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd x₀)) ∧
      ∀ᶠ k in atTop, ∀ j : Fin m ⊕ Fin m,
        0 ≤ multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
          ⟪multiECBFConstraintDir sys y r (z_seq k) j, w k⟫ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let uStar0 := multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd x₀
  have hz_within : Tendsto z_seq atTop (𝓝[E_set] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
      (Filter.Eventually.of_forall hz_mem)
  obtain ⟨u_slater, hu_slater⟩ :=
    exists_strictly_feasible_multiECBF sys y r hr hrel α hα1 yMin yMax hy hx₀
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun i : Fin m ↦ (1 / 2 : ℝ) * (α i ⟨0, hr i⟩ * (yMax i - yMin i))
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    have := mul_pos (hα1 i) (sub_pos.mpr (hy i))
    linarith
  have hslater_δ : ∀ j : Fin m ⊕ Fin m,
      δ ≤ multiECBFConstraintVec sys y r hr α yMin yMax x₀ j +
        ⟪multiECBFConstraintDir sys y r x₀ j, u_slater⟫ := fun j ↦
    (Finset.inf'_le _ (Finset.mem_univ (Sum.elim id id j))).trans (hu_slater j)
  let errU : ℕ → Fin m ⊕ Fin m → ℝ := fun k j ↦
    |(multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
      ⟪multiECBFConstraintDir sys y r (z_seq k) j, uStar0⟫) -
     (multiECBFConstraintVec sys y r hr α yMin yMax x₀ j +
      ⟪multiECBFConstraintDir sys y r x₀ j, uStar0⟫)|
  let errS : ℕ → Fin m ⊕ Fin m → ℝ := fun k j ↦
    |(multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
      ⟪multiECBFConstraintDir sys y r (z_seq k) j, u_slater⟫) -
     (multiECBFConstraintVec sys y r hr α yMin yMax x₀ j +
      ⟪multiECBFConstraintDir sys y r x₀ j, u_slater⟫)|
  have herrU_lim : ∀ j, Tendsto (fun k ↦ errU k j) atTop (𝓝 0) := by
    intro j
    let L0 : ℝ := multiECBFConstraintVec sys y r hr α yMin yMax x₀ j +
      ⟪multiECBFConstraintDir sys y r x₀ j, uStar0⟫
    have h1 : Tendsto (fun k ↦ multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
        ⟪multiECBFConstraintDir sys y r (z_seq k) j, uStar0⟫) atTop (𝓝 L0) :=
      ((hc_cont j x₀ hx₀).tendsto.comp hz_within).add
        (((hd_cont j x₀ hx₀).tendsto.comp hz_within).inner
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ uStar0) atTop (𝓝 uStar0)))
    have h2 : Tendsto (fun k ↦ |(multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
        ⟪multiECBFConstraintDir sys y r (z_seq k) j, uStar0⟫) - L0|) atTop (𝓝 |L0 - L0|) :=
      (h1.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ L0) atTop (𝓝 L0))).abs
    simpa [errU, L0] using h2
  have herrS_lim : ∀ j, Tendsto (fun k ↦ errS k j) atTop (𝓝 0) := by
    intro j
    let L0 : ℝ := multiECBFConstraintVec sys y r hr α yMin yMax x₀ j +
      ⟪multiECBFConstraintDir sys y r x₀ j, u_slater⟫
    have h1 : Tendsto (fun k ↦ multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
        ⟪multiECBFConstraintDir sys y r (z_seq k) j, u_slater⟫) atTop (𝓝 L0) :=
      ((hc_cont j x₀ hx₀).tendsto.comp hz_within).add
        (((hd_cont j x₀ hx₀).tendsto.comp hz_within).inner
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ u_slater) atTop (𝓝 u_slater)))
    have h2 : Tendsto (fun k ↦ |(multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
        ⟪multiECBFConstraintDir sys y r (z_seq k) j, u_slater⟫) - L0|) atTop (𝓝 |L0 - L0|) :=
      (h1.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ L0) atTop (𝓝 L0))).abs
    simpa [errS, L0] using h2
  let Δ : ℕ → ℝ := fun k ↦ ∑ j : Fin m ⊕ Fin m, errU k j
  let ΔS : ℕ → ℝ := fun k ↦ ∑ j : Fin m ⊕ Fin m, errS k j
  have hΔ_lim : Tendsto Δ atTop (𝓝 0) := by
    simpa [Δ] using tendsto_finset_sum' Finset.univ fun j _ ↦ herrU_lim j
  have hΔS_lim : Tendsto ΔS atTop (𝓝 0) := by
    simpa [ΔS] using tendsto_finset_sum' Finset.univ fun j _ ↦ herrS_lim j
  let θ : ℕ → ℝ := fun k ↦ min 1 ((2 / δ) * Δ k)
  have hθ_lim : Tendsto θ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (2 / δ) * Δ k) atTop (𝓝 0) := by
      simpa using hΔ_lim.const_mul (2 / δ)
    have h2 : Tendsto (fun k ↦ min (1 : ℝ) ((2 / δ) * Δ k)) atTop (𝓝 (min (1 : ℝ) 0)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).min h1
    simpa [θ] using h2
  let w : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (1 - θ k) • uStar0 + θ k • u_slater
  refine ⟨w, ?_, ?_⟩
  · have h1 : Tendsto (fun k ↦ (1 - θ k) • uStar0) atTop (𝓝 (((1 : ℝ) - 0) • uStar0)) :=
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub hθ_lim).smul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ uStar0) atTop (𝓝 uStar0))
    have h2 : Tendsto (fun k ↦ θ k • u_slater) atTop (𝓝 ((0 : ℝ) • u_slater)) :=
      hθ_lim.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ u_slater) atTop (𝓝 u_slater))
    simpa [w, uStar0] using h1.add h2
  · filter_upwards [hΔS_lim (Iio_mem_nhds (half_pos hδ_pos))] with k hkS j
    have herrU_le : errU k j ≤ Δ k :=
      Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have herrS_le : errS k j ≤ ΔS k :=
      Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hU0 : 0 ≤ multiECBFConstraintVec sys y r hr α yMin yMax x₀ j +
        ⟪multiECBFConstraintDir sys y r x₀ j, uStar0⟫ :=
      (multiECBFQPController_spec sys y r hr hrel α hα1 yMin yMax hy hG kd hx₀).1 j
    have hUk : -Δ k ≤ multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
        ⟪multiECBFConstraintDir sys y r (z_seq k) j, uStar0⟫ := by
      have habs := neg_abs_le ((multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
        ⟪multiECBFConstraintDir sys y r (z_seq k) j, uStar0⟫) -
        (multiECBFConstraintVec sys y r hr α yMin yMax x₀ j +
        ⟪multiECBFConstraintDir sys y r x₀ j, uStar0⟫))
      change -errU k j ≤ _ at habs
      linarith
    have hSk : δ / 2 ≤ multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
        ⟪multiECBFConstraintDir sys y r (z_seq k) j, u_slater⟫ := by
      have habs := neg_abs_le ((multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
        ⟪multiECBFConstraintDir sys y r (z_seq k) j, u_slater⟫) -
        (multiECBFConstraintVec sys y r hr α yMin yMax x₀ j +
        ⟪multiECBFConstraintDir sys y r x₀ j, u_slater⟫))
      change -errS k j ≤ _ at habs
      have := hslater_δ j
      have : ΔS k < δ / 2 := hkS
      linarith
    have hΔ_nn : 0 ≤ Δ k := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hθ_nn : 0 ≤ θ k := le_min zero_le_one (by positivity)
    have hθ_le1 : θ k ≤ 1 := min_le_left _ _
    have hcomb : multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
        ⟪multiECBFConstraintDir sys y r (z_seq k) j, w k⟫ =
        (1 - θ k) * (multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
          ⟪multiECBFConstraintDir sys y r (z_seq k) j, uStar0⟫) +
        θ k * (multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
          ⟪multiECBFConstraintDir sys y r (z_seq k) j, u_slater⟫) := by
      simp only [w, inner_add_right, inner_smul_right]
      ring
    rw [hcomb]
    by_cases hcase : 1 ≤ (2 / δ) * Δ k
    · have hθ1 : θ k = 1 := min_eq_left hcase
      rw [hθ1]
      linarith
    · push Not at hcase
      have hθval : θ k = (2 / δ) * Δ k := min_eq_right hcase.le
      have h1 : (1 - θ k) * (-Δ k) ≤ (1 - θ k) *
          (multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
            ⟪multiECBFConstraintDir sys y r (z_seq k) j, uStar0⟫) :=
        mul_le_mul_of_nonneg_left hUk (sub_nonneg.mpr hθ_le1)
      have h2 : θ k * (δ / 2) ≤ θ k *
          (multiECBFConstraintVec sys y r hr α yMin yMax (z_seq k) j +
            ⟪multiECBFConstraintDir sys y r (z_seq k) j, u_slater⟫) :=
        mul_le_mul_of_nonneg_left hSk hθ_nn
      have hcancel : (1 - θ k) * (-Δ k) + θ k * (δ / 2) = θ k * Δ k := by
        rw [hθval]
        field_simp [hδ_pos.ne']
        ring
      have hnonneg : 0 ≤ θ k * Δ k := mul_nonneg hθ_nn hΔ_nn
      linarith

private lemma continuousOn_multiECBFQPController {n m : ℕ} (hm_pos : 0 < m)
    (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (hG_lip : LocallyLipschitzOn E_set G)
    {kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hkd_lip : LocallyLipschitzOn E_set kd)
    (hc_lip : ∀ j : Fin m ⊕ Fin m,
      LocallyLipschitzOn E_set (fun z ↦ multiECBFConstraintVec sys y r hr α yMin yMax z j))
    (hd_lip : ∀ (j : Fin m ⊕ Fin m) (l : Fin m),
      LocallyLipschitzOn E_set (fun z ↦ (multiECBFConstraintDir sys y r z j).ofLp l)) :
    ContinuousOn
      (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd) E_set := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨uStar, huStar_eq⟩ :
      ∃ uStar, uStar = multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd :=
    ⟨_, rfl⟩
  have huStar_spec : ∀ {x}, x ∈ E_set →
      IsMultiECBFQPMinimizer sys y r hr α yMin yMax G kd x (uStar x) := by
    intro x hx
    rw [huStar_eq]
    exact multiECBFQPController_spec sys y r hr hrel α hα1 yMin yMax hy hG kd hx
  intro x₀ hx₀
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hE x₀ hx₀
  let r₁ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  have hr₁_sub : Metric.closedBall x₀ r₁ ⊆ E_set :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_ball
  have hcomp_ball : IsCompact (Metric.closedBall x₀ r₁) := isCompact_closedBall x₀ r₁
  have hbdd_branch : ∀ I : {I : Finset (Fin m ⊕ Fin m) // IsValidActiveSet m I},
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Metric.closedBall x₀ r₁,
        ‖multiECBFActiveBranch sys y r hr α yMin yMax G kd I.1 x‖ ≤ B := by
    intro I
    have hlip := locallyLipschitzOn_multiECBFActiveBranch sys y r hr hE hrel α yMin yMax
      hG hG_lip hkd_lip hc_lip hd_lip I.1 I.2
    obtain ⟨B, hB⟩ := hcomp_ball.exists_bound_of_continuousOn (hlip.continuousOn.mono hr₁_sub)
    exact ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB x hx).trans (le_max_left _ _)⟩
  choose B_fn hB_nn hB_le using hbdd_branch
  let B_max : ℝ := ∑ I : {I : Finset (Fin m ⊕ Fin m) // IsValidActiveSet m I}, B_fn I
  have hu_bound : ∀ x ∈ Metric.closedBall x₀ r₁, uStar x ∈ Metric.closedBall 0 B_max := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨I, hI⟩ := multiECBFQPController_mem_activeBranch sys y r hr hrel α hα1 yMin yMax hy
      hG kd (hr₁_sub hx)
    rw [huStar_eq, hI]
    exact (hB_le I x hx).trans (Finset.single_le_sum (fun J _ ↦ hB_nn J) (Finset.mem_univ I))
  have hc_cont : ∀ j, ContinuousOn
      (fun z ↦ multiECBFConstraintVec sys y r hr α yMin yMax z j) E_set :=
    fun j ↦ (hc_lip j).continuousOn
  have hd_cont : ∀ j, ContinuousOn
      (fun z ↦ multiECBFConstraintDir sys y r z j) E_set := by
    intro j
    have hd_pi : LocallyLipschitzOn E_set
        (fun z ↦ (multiECBFConstraintDir sys y r z j).ofLp) := by
      have heq : (fun z ↦ (multiECBFConstraintDir sys y r z j).ofLp) =
          fun z ↦ ∑ l : Fin m,
            ((multiECBFConstraintDir sys y r z j).ofLp l) • Pi.single l (1 : ℝ) := by
        ext z l'
        simp [Finset.sum_apply, Pi.single_apply]
      rw [heq]
      exact locallyLipschitzOn_finset_sum Finset.univ fun l _ ↦
        locallyLipschitzOn_smul_const (hd_lip j l) _
    have htoLp_lip : LipschitzWith
        ‖((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap :
          (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m))‖₊
        (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
      ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap).lipschitzWith
    exact (locallyLipschitzOn_comp_lipschitzWith htoLp_lip hd_pi).continuousOn
  obtain ⟨objFn, hobjFn_eq⟩ :
      ∃ objFn : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ,
        objFn = fun p ↦ multiECBFQPObj G kd p.1 p.2 :=
    ⟨_, rfl⟩
  have hobj_cont : ContinuousOn objFn (E_set ×ˢ univ) := by
    rw [hobjFn_eq]
    exact continuousOn_multiECBFQPObj hG_lip.continuousOn hkd_lip.continuousOn
  have hcont_closed : ContinuousWithinAt uStar (Metric.closedBall x₀ r₁) x₀ := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hseq : ∀ k : ℕ, ∃ x_k ∈ Metric.closedBall x₀ r₁,
        dist x_k x₀ < 1 / ((k : ℝ) + 1) ∧ ε ≤ dist (uStar x_k) (uStar x₀) := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact hnot (1 / ((k : ℝ) + 1)) hk_pos
    choose x_seq hx_mem hx_dist hx_eps using hseq
    obtain ⟨uBar, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) B_max).tendsto_subseq
        fun k ↦ hu_bound (x_seq k) (hx_mem k)
    have hxφ_lim : Tendsto (fun k ↦ x_seq (φ k)) atTop (𝓝 x₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hx_dist (φ k)).le) ?_
      have hnat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact hnat.comp hφ_mono.tendsto_atTop
    have hxφ_within : Tendsto (fun k ↦ x_seq (φ k)) atTop (𝓝[E_set] x₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxφ_lim
        (Filter.Eventually.of_forall fun k ↦ hr₁_sub (hx_mem (φ k)))
    have huBar_feas : ∀ j, 0 ≤ multiECBFConstraintVec sys y r hr α yMin yMax x₀ j +
        ⟪multiECBFConstraintDir sys y r x₀ j, uBar⟫ := by
      intro j
      have hlim_j : Tendsto (fun k ↦ multiECBFConstraintVec sys y r hr α yMin yMax (x_seq (φ k)) j +
          ⟪multiECBFConstraintDir sys y r (x_seq (φ k)) j, uStar (x_seq (φ k))⟫) atTop
          (𝓝 (multiECBFConstraintVec sys y r hr α yMin yMax x₀ j +
            ⟪multiECBFConstraintDir sys y r x₀ j, uBar⟫)) :=
        ((hc_cont j x₀ hx₀).tendsto.comp hxφ_within).add
          (((hd_cont j x₀ hx₀).tendsto.comp hxφ_within).inner hφ_lim)
      refine ge_of_tendsto' hlim_j fun k ↦ ?_
      exact (huStar_spec (hr₁_sub (hx_mem (φ k)))).1 j
    obtain ⟨w, hw_lim, hev_feas⟩ := exists_seq_feasible_tendsto hm_pos sys y r hr hrel
      α hα1 yMin yMax hy hG kd hc_cont hd_cont hx₀
      (fun k ↦ hr₁_sub (hx_mem (φ k))) hxφ_lim
    rw [← huStar_eq] at hw_lim
    have hlim_L : Tendsto (fun k ↦ objFn (x_seq (φ k), uStar (x_seq (φ k)))) atTop
        (𝓝 (objFn (x₀, uBar))) :=
      (hobj_cont (x₀, uBar) ⟨hx₀, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hxφ_lim.prodMk_nhds hφ_lim)
          (Filter.Eventually.of_forall fun k ↦ ⟨hr₁_sub (hx_mem (φ k)), trivial⟩))
    have hlim_R : Tendsto (fun k ↦ objFn (x_seq (φ k), w k)) atTop
        (𝓝 (objFn (x₀, uStar x₀))) :=
      (hobj_cont (x₀, uStar x₀) ⟨hx₀, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hxφ_lim.prodMk_nhds hw_lim)
          (Filter.Eventually.of_forall fun k ↦ ⟨hr₁_sub (hx_mem (φ k)), trivial⟩))
    have hopt_uBar : objFn (x₀, uBar) ≤ objFn (x₀, uStar x₀) := by
      refine le_of_tendsto_of_tendsto hlim_L hlim_R ?_
      filter_upwards [hev_feas] with k hk_feas
      simp only [hobjFn_eq]
      exact (huStar_spec (hr₁_sub (hx_mem (φ k)))).2 (w k) hk_feas
    have huBar_min : IsMultiECBFQPMinimizer sys y r hr α yMin yMax G kd x₀ uBar := by
      refine ⟨huBar_feas, fun v hv ↦ ?_⟩
      have h1 : multiECBFQPObj G kd x₀ uBar ≤ multiECBFQPObj G kd x₀ (uStar x₀) := by
        simpa [hobjFn_eq] using hopt_uBar
      exact h1.trans ((huStar_spec hx₀).2 v hv)
    have huBar_eq : uBar = uStar x₀ := by
      rw [huStar_eq]
      exact eq_multiECBFQPController_of_isMinimizer sys y r hr hrel α hα1 yMin yMax hy hG kd hx₀
        huBar_min
    have hdist_lim : Tendsto (fun k ↦ dist (uStar (x_seq (φ k))) (uStar x₀)) atTop (𝓝 0) := by
      rw [← huBar_eq]
      exact tendsto_iff_dist_tendsto_zero.mp hφ_lim
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hdist_lim).2 ε hε)
    have hN0 := hN N le_rfl
    linarith [hx_eps (φ N)]
  have hcont_at : ContinuousWithinAt uStar E_set x₀ :=
    hcont_closed.mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x₀ hr₁_pos))
  simpa [huStar_eq] using hcont_at

/-- **Lemma 3**:
Under the conditions of Lemma 2 on an open set $E_{\mathrm{set}}$, if $f, g, y, k_{\mathrm{d}}, G$
are sufficiently smooth / locally Lipschitz on $E_{\mathrm{set}}$ and $G(x)$ is symmetric positive
definite on $E_{\mathrm{set}}$, then the optimal multi-ECBF QP controller $u^* : E_{\mathrm{set}}
\to \mathbb{R}^m$ is locally Lipschitz continuous on $E_{\mathrm{set}}$. -/
theorem locallyLipschitzOn_multiECBFQPController (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (hG_lip : LocallyLipschitzOn E_set G)
    {kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hkd_lip : LocallyLipschitzOn E_set kd)
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hg : ∀ l : Fin m, ContDiffOn ℝ 1 (sys.controlCol l) E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set) :
    LocallyLipschitzOn E_set
      (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    intro x₀ _
    refine ⟨0, univ, Filter.univ_mem, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x₁ _ x₂ _
    rw [Subsingleton.elim
      (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd x₁)
      (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd x₂)]
    simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  obtain ⟨hc_lip, hd_lip⟩ :=
    locallyLipschitzOn_multiECBFInputs sys y r hr hE α yMin yMax hf hg hy_smooth
  have hu_cont := continuousOn_multiECBFQPController hm_pos sys y r hr hE hrel α hα1
    yMin yMax hy hG hG_lip hkd_lip hc_lip hd_lip
  intro x₀ hx₀
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hE x₀ hx₀
  have hbranch_ball : ∀ I : {I : Finset (Fin m ⊕ Fin m) // IsValidActiveSet m I},
      ∃ (K : NNReal) (δ : ℝ), 0 < δ ∧
        LipschitzOnWith K (multiECBFActiveBranch sys y r hr α yMin yMax G kd I.1)
          (Metric.ball x₀ δ) := by
    intro I
    have hlip_I := locallyLipschitzOn_multiECBFActiveBranch sys y r hr hE hrel α yMin yMax
      hG hG_lip hkd_lip hc_lip hd_lip I.1 I.2
    obtain ⟨K, t, ht_nhds, hlip⟩ := hlip_I hx₀
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp ht_nhds
    let δ' := min (r₀ / 2) (δ / 2)
    have hδ'_pos : 0 < δ' := by positivity
    have hδ'_le1 : δ' ≤ δ := (min_le_right _ _).trans (half_le_self hδ_pos.le)
    have hδ'_le2 : δ' ≤ r₀ := (min_le_left _ _).trans (half_le_self hr₀_pos.le)
    refine ⟨K, δ', hδ'_pos, hlip.mono fun x hx ↦ hδ_ball ⟨?_, ?_⟩⟩
    · exact Metric.ball_subset_ball hδ'_le1 hx
    · exact hr₀_ball (Metric.ball_subset_ball hδ'_le2 hx)
  choose K_fn δ_fn hδ_pos hlip_fn using hbranch_ball
  have : Nonempty {I : Finset (Fin m ⊕ Fin m) // IsValidActiveSet m I} :=
    ⟨⟨∅, fun i ⟨h, _⟩ ↦ by simp at h⟩⟩
  let δ_min : ℝ := min (r₀ / 2) (Finset.univ.inf' Finset.univ_nonempty δ_fn)
  have hδ_min_pos : 0 < δ_min := by
    refine lt_min (half_pos hr₀_pos) ?_
    rw [Finset.lt_inf'_iff]
    intro I _
    exact hδ_pos I
  let K_max : NNReal := Finset.univ.sup K_fn
  have hδ_le : δ_min ≤ r₀ := (min_le_left _ _).trans (half_le_self hr₀_pos.le)
  have hball_sub : Metric.ball x₀ δ_min ⊆ E_set :=
    (Metric.ball_subset_ball hδ_le).trans hr₀_ball
  refine ⟨K_max, Metric.ball x₀ δ_min,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ_min_pos), ?_⟩
  refine lipschitzOnWith_of_continuousOn_of_mem_finite (convex_ball x₀ δ_min)
    (hu_cont.mono hball_sub) ?_ fun x hx ↦
      multiECBFQPController_mem_activeBranch sys y r hr hrel α hα1 yMin yMax hy hG kd
        (hball_sub hx)
  intro I
  have hsub_I : Metric.ball x₀ δ_min ⊆ Metric.ball x₀ (δ_fn I) := by
    refine Metric.ball_subset_ball ?_
    exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ I))
  exact ((hlip_fn I).mono hsub_I).weaken (Finset.le_sup (Finset.mem_univ I))

/-- If `sys.f`, every control column `sys.controlCol l`, and a feedback controller `k` are locally
Lipschitz on `E_set`, then the closed-loop vector field `sys.closedLoopField k` is locally
Lipschitz on `E_set`. -/
theorem locallyLipschitzOn_closedLoopField (sys : ControlAffineSystem n m)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hf : LocallyLipschitzOn E_set sys.f)
    (hg : ∀ l : Fin m, LocallyLipschitzOn E_set (sys.controlCol l))
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hk : LocallyLipschitzOn E_set k) :
    LocallyLipschitzOn E_set (sys.closedLoopField k) := by
  have hk_coord : ∀ l : Fin m, LocallyLipschitzOn E_set (fun x ↦ (k x).ofLp l) := by
    intro l
    have hproj : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp l) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        simpa using PiLp.norm_apply_le (u - v) l
    exact locallyLipschitzOn_comp_lipschitzWith hproj hk
  have hg_coord : ∀ (l : Fin m) (j : Fin n),
      LocallyLipschitzOn E_set (fun x ↦ (sys.controlCol l x).ofLp j) := by
    intro l j
    have hproj : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        simpa using PiLp.norm_apply_le (u - v) j
    exact locallyLipschitzOn_comp_lipschitzWith hproj (hg l)
  have hsum_lip : LocallyLipschitzOn E_set
      (fun x ↦ ∑ l : Fin m, (k x).ofLp l • sys.controlCol l x) := by
    refine locallyLipschitzOn_finset_sum Finset.univ fun l _ ↦ ?_
    have hpi : LocallyLipschitzOn E_set
        (fun x ↦ ((k x).ofLp l • sys.controlCol l x).ofLp) := by
      have heq : (fun x ↦ ((k x).ofLp l • sys.controlCol l x).ofLp) =
          fun x ↦ ∑ j : Fin n,
            ((k x).ofLp l * (sys.controlCol l x).ofLp j) • Pi.single j (1 : ℝ) := by
        ext x j'
        simp [Finset.sum_apply, Pi.single_apply]
      rw [heq]
      exact locallyLipschitzOn_finset_sum Finset.univ fun j _ ↦
        locallyLipschitzOn_smul_const (locallyLipschitzOn_mul_real (hk_coord l) (hg_coord l j)) _
    have htoLp_lip : LipschitzWith
        ‖((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap :
          (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊
        (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).lipschitzWith
    simpa using locallyLipschitzOn_comp_lipschitzWith htoLp_lip hpi
  have heq : sys.closedLoopField k =
      fun x ↦ sys.f x + ∑ l : Fin m, (k x).ofLp l • sys.controlCol l x := by
    funext x
    rw [ControlAffineSystem.closedLoopField_def, ControlAffineSystem.vectorField_eq_add_sum]
  rw [heq]
  exact hf.add hsum_lip

/-- Closed-loop vector field of the optimal multi-ECBF QP controller is locally Lipschitz on
`E_set` (immediate corollary of Lemma 3). -/
theorem locallyLipschitzOn_multiECBF_closedLoopField (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (hG_lip : LocallyLipschitzOn E_set G)
    {kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hkd_lip : LocallyLipschitzOn E_set kd)
    (hf1 : ContDiffOn ℝ 1 sys.f E_set)
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hg : ∀ l : Fin m, ContDiffOn ℝ 1 (sys.controlCol l) E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set) :
    LocallyLipschitzOn E_set
      (sys.closedLoopField
        (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd)) :=
  locallyLipschitzOn_closedLoopField sys
    (locallyLipschitzOn_of_contDiffOn_one hE hf1)
    (fun l ↦ locallyLipschitzOn_of_contDiffOn_one hE (hg l))
    (locallyLipschitzOn_multiECBFQPController sys y r hr hE hrel α hα1 yMin yMax hy
      hG hG_lip hkd_lip hf hg hy_smooth)

end LipschitzMain

end Papers.arxiv_2509_04220
