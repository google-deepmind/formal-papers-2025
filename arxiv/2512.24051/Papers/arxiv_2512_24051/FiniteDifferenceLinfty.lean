module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24051.FiniteDifferenceStability

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Crandall–Lions $L^\infty$ Convergence Rate `O((h + dt)^{1/2})`

Theorem 2.3 (`\label{thm:Linfty_estimate}`, lines 359–366) and convexity-free Remark 2.4
(lines 367–369) for Alessio Basti and Fabio Camilli, *"$L^p$ error estimates for numerical
approximation of convex Hamilton–Jacobi equations"* (`arXiv:2512.24051v2`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Crandall–Lions $L^\infty$ error rate `O((h + dt)^{1/2})`**:
  `thm_Linfty_estimate_monotone` (Remark 2.4), `thm_Linfty_estimate` (Theorem 2.3), and
  `thm_Linfty_estimate_eLpNorm`.

## Source correspondence

- `error_et_adjoint_6.tex` (`arXiv:2512.24051v2`):
  - Theorem 2.3 (`\label{thm:Linfty_estimate}`, lines 359–366) and Remark 2.4 (lines 367–369):
    `thm_Linfty_estimate`, `thm_Linfty_estimate_monotone`, `thm_Linfty_estimate_eLpNorm`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open Filter Finset MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Clamped Numerical and Continuous Hamiltonians -/

section Clamping

variable {d : ℕ}

private def clampScalar (R s : ℝ) : ℝ := max (-R) (min R s)

private lemma clampScalar_sub_bounds {R a b : ℝ} (hR : 0 ≤ R) (hab : a ≤ b) :
    0 ≤ clampScalar R b - clampScalar R a ∧ clampScalar R b - clampScalar R a ≤ b - a := by
  simp only [clampScalar, min_def, max_def]; split_ifs <;> constructor <;> linarith

private lemma abs_clampScalar_le {R s : ℝ} (hR : 0 ≤ R) : |clampScalar R s| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left R s)⟩

private lemma clampScalar_eq_self {R s : ℝ} (hs : |s| ≤ R) : clampScalar R s = s := by
  rcases abs_le.mp hs with ⟨h1, h2⟩; dsimp only [clampScalar]; rw [min_eq_right h2, max_eq_right h1]

private lemma clampScalar_neg {R s : ℝ} (hR : 0 ≤ R) :
    clampScalar R (-s) = -clampScalar R s := by
  simp only [clampScalar, min_def, max_def]; split_ifs <;> linarith

private lemma abs_clampScalar_sub_le {R a b : ℝ} (hR : 0 ≤ R) :
    |clampScalar R a - clampScalar R b| ≤ |a - b| := by
  rcases le_total b a with hba | hab
  · obtain ⟨h1, h2⟩ := clampScalar_sub_bounds hR hba
    rwa [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hba)]
  · obtain ⟨h1, h2⟩ := clampScalar_sub_bounds hR hab
    rwa [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]

private def clampVec (R : ℝ) (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ clampScalar R (p i)

private lemma clampVec_eq_self {R : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hp : ∀ i : Fin d, |p i| ≤ R) : clampVec R p = p := by
  ext i; exact clampScalar_eq_self (hp i)

private lemma clampVec_neg {R : ℝ} (hR : 0 ≤ R) (p : EuclideanSpace ℝ (Fin d)) :
    clampVec R (-p) = -clampVec R p := by
  ext i; exact clampScalar_neg hR

private def clampedNumHam (R : ℝ) (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  F (clampVec R pq.1, clampVec R pq.2)

private def clampedHam (R : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  H (clampVec R p)

private lemma clampedNumHam_consistent {R : ℝ} (hR : 0 ≤ R)
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hcons : ∀ p, F (-p, p) = H p) (p : EuclideanSpace ℝ (Fin d)) :
    clampedNumHam R F (-p, p) = clampedHam R H p := by
  dsimp only [clampedNumHam, clampedHam]; rw [clampVec_neg hR, hcons]

private lemma fdScheme_clampedNumHam_eq {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : IsMonotoneFDScheme R h dt F) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : LipschitzWith K g) (hK : (K : ℝ) ≤ R) (n : ℕ) :
    fdScheme (clampedNumHam R F) g h dt n = fdScheme F g h dt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fdScheme_succ, fdScheme_succ, ih]; ext x
    have hmem := mem_numHamBox_iff.mp (fdScheme_slopes_mem_numHamBox hM hg hK n x)
    simp only [fdStep_apply, clampedNumHam]
    rw [clampVec_eq_self (fun i ↦ (hmem.1 i).trans hK),
      clampVec_eq_self (fun i ↦ (hmem.2 i).trans hK)]

private lemma abs_clampedNumHam_sub_le_sum {R : ℝ} (hR : 0 ≤ R)
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F)
    (pq pq' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    |clampedNumHam R F pq' - clampedNumHam R F pq| ≤
      numHamPartialSupNorm R F * ∑ i : Fin d, (|pq'.1 i - pq.1 i| + |pq'.2 i - pq.2 i|) := by
  have hpq : (clampVec R pq.1, clampVec R pq.2) ∈ numHamBox d R :=
    mem_numHamBox_iff.mpr ⟨fun _ ↦ abs_clampScalar_le hR, fun _ ↦ abs_clampScalar_le hR⟩
  have hpq' : (clampVec R pq'.1, clampVec R pq'.2) ∈ numHamBox d R :=
    mem_numHamBox_iff.mpr ⟨fun _ ↦ abs_clampScalar_le hR, fun _ ↦ abs_clampScalar_le hR⟩
  refine (abs_numHam_sub_le_sum hF hpq hpq').trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ add_le_add
      (abs_clampScalar_sub_le hR) (abs_clampScalar_sub_le hR)) (numHamPartialSupNorm_nonneg R hF))

private lemma clampedNumHam_fdStep_mono {R h dt : ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) (hM : IsMonotoneFDScheme R h dt F)
    {v w : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h0 : v x ≤ w x)
    (hPlus : ∀ i : Fin d, v (x + h • EuclideanSpace.single i 1) ≤
      w (x + h • EuclideanSpace.single i 1))
    (hMinus : ∀ i : Fin d, v (x - h • EuclideanSpace.single i 1) ≤
      w (x - h • EuclideanSpace.single i 1)) :
    fdStep (clampedNumHam R F) h dt v x ≤ fdStep (clampedNumHam R F) h dt w x := by
  have hR := hM.R_pos.le; have hh := hM.h_pos; have hdt := hM.dt_pos
  let pv := clampVec R (-fwdDiffVec h v x); let qv := clampVec R (bwdDiffVec h v x)
  let pw := clampVec R (-fwdDiffVec h w x); let qw := clampVec R (bwdDiffVec h w x)
  have hpq_v : (pv, qv) ∈ numHamBox d R :=
    mem_numHamBox_iff.mpr ⟨fun _ ↦ abs_clampScalar_le hR, fun _ ↦ abs_clampScalar_le hR⟩
  have hpq_w : (pw, qw) ∈ numHamBox d R :=
    mem_numHamBox_iff.mpr ⟨fun _ ↦ abs_clampScalar_le hR, fun _ ↦ abs_clampScalar_le hR⟩
  obtain ⟨ξ, hξ, hmvt⟩ := exists_numHamBox_mvt hF hpq_v hpq_w
  obtain ⟨hp_nn, hq_nn, hcfl⟩ := (rem_monotonicity_cfl hF hM.R_pos hh hdt).mp hM ξ hξ
  have hp_diff (i : Fin d) : pw i - pv i ≤ (w x - v x) / h := by
    let a := -(v (x + h • EuclideanSpace.single i 1) - v x) / h
    let m := -(w (x + h • EuclideanSpace.single i 1) - v x) / h
    let b := -(w (x + h • EuclideanSpace.single i 1) - w x) / h
    have hma : m ≤ a := div_le_div_of_nonneg_right (by linarith [hPlus i]) hh.le
    have hmb : m ≤ b := div_le_div_of_nonneg_right (by linarith [h0]) hh.le
    have h1 := (clampScalar_sub_bounds hR hma).1
    have h2 := (clampScalar_sub_bounds hR hmb).2
    have hbm : b - m = (w x - v x) / h := by dsimp only [b, m]; field_simp [hh.ne']; ring
    have hpw : pw i = clampScalar R b := by
      simp only [pw, clampVec, PiLp.neg_apply, fwdDiffVec_apply, Dynamics.coordFwdDiff_apply,
        neg_div, b]
    have hpv : pv i = clampScalar R a := by
      simp only [pv, clampVec, PiLp.neg_apply, fwdDiffVec_apply, Dynamics.coordFwdDiff_apply,
        neg_div, a]
    rw [hpw, hpv]; linarith
  have hq_diff (i : Fin d) : qw i - qv i ≤ (w x - v x) / h := by
    let a := (v x - v (x - h • EuclideanSpace.single i 1)) / h
    let m := (v x - w (x - h • EuclideanSpace.single i 1)) / h
    let b := (w x - w (x - h • EuclideanSpace.single i 1)) / h
    have hma : m ≤ a := div_le_div_of_nonneg_right (by linarith [hMinus i]) hh.le
    have hmb : m ≤ b := div_le_div_of_nonneg_right (by linarith [h0]) hh.le
    have h1 := (clampScalar_sub_bounds hR hma).1
    have h2 := (clampScalar_sub_bounds hR hmb).2
    have hbm : b - m = (w x - v x) / h := by dsimp only [b, m]; field_simp [hh.ne']; ring
    have hqw : qw i = clampScalar R b := by
      simp only [qw, clampVec, bwdDiffVec_apply, Dynamics.coordBwdDiff_apply, b]
    have hqv : qv i = clampScalar R a := by
      simp only [qv, clampVec, bwdDiffVec_apply, Dynamics.coordBwdDiff_apply, a]
    rw [hqw, hqv]; linarith
  have hF_le : F (pw, qw) - F (pv, qv) ≤
      ((w x - v x) / h) * ∑ i : Fin d, (numHamPartialP i F ξ + numHamPartialQ i F ξ) := by
    rw [hmvt, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hp_diff i) (hp_nn i)
    have h2 := mul_le_mul_of_nonneg_left (hq_diff i) (hq_nn i)
    linarith
  have hdt_F : dt * (F (pw, qw) - F (pv, qv)) ≤ w x - v x := by
    calc dt * (F (pw, qw) - F (pv, qv))
        ≤ dt * (((w x - v x) / h) *
            ∑ i : Fin d, (numHamPartialP i F ξ + numHamPartialQ i F ξ)) :=
          mul_le_mul_of_nonneg_left hF_le hdt.le
      _ = (w x - v x) *
            ((dt * ∑ i : Fin d, (numHamPartialP i F ξ + numHamPartialQ i F ξ)) / h) := by ring
      _ ≤ (w x - v x) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hh).mpr hcfl) (sub_nonneg.mpr h0)
      _ = w x - v x := mul_one _
  simp only [fdStep_apply, clampedNumHam]
  change v x - dt * F (pv, qv) ≤ w x - dt * F (pw, qw); linarith

private lemma norm_gradient_le_of_touchesAbove {Kg : ℝ≥0} {T t₀ : ℝ}
    {u φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu_lip : LipschitzWith Kg (u t₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ u φ t₀ x₀) :
    ‖gradient (φ t₀) x₀‖ ≤ Kg := by
  rcases TauCeti.PDE.touchesEvoFromAboveOn_iff.mp htouch with ⟨ht₀, -, heq, hle⟩
  rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)] at hle
  let p₀ := gradient (φ t₀) x₀
  by_cases hp₀ : p₀ = 0
  · change ‖p₀‖ ≤ Kg; rw [hp₀, norm_zero]; exact Kg.coe_nonneg
  have hp₀_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀
  have hgrad : HasGradientAt (φ t₀) p₀ x₀ :=
    ((hφ.differentiableAt one_ne_zero).comp x₀
      ((differentiableAt_const t₀).prodMk differentiableAt_id)).hasGradientAt
  have hline : HasDerivAt (fun s : ℝ ↦ φ t₀ (x₀ - s • p₀)) (-⟪p₀, p₀⟫) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt] at hgrad
    have hg : HasDerivAt (fun s : ℝ ↦ x₀ - s • p₀) (-p₀) 0 :=
      ((hasDerivAt_const (0 : ℝ) x₀).fun_sub ((hasDerivAt_id' 0).smul_const p₀)).congr_deriv
        (by simp)
    simpa only [Function.comp_def, map_neg, InnerProductSpace.toDual_apply_apply] using
      (by simpa using hgrad : HasFDerivAt (φ t₀) (InnerProductSpace.toDual ℝ _ p₀)
        (x₀ - (0 : ℝ) • p₀)).comp_hasDerivAt 0 hg
  have htend : Tendsto (fun s : ℝ ↦ (t₀, x₀ - s • p₀)) (𝓝[>] 0) (𝓝 (t₀, x₀)) := by
    have hc : Continuous (fun s : ℝ ↦ (t₀, x₀ - s • p₀)) :=
      continuous_const.prodMk (continuous_const.sub (continuous_id.smul continuous_const))
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hneg_ge : -(Kg : ℝ) * ‖p₀‖ ≤ -⟪p₀, p₀⟫ := by
    refine ge_of_tendsto hline.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin, htend.eventually hle] with s (hs : 0 < s) hφ_ge
    change u t₀ (x₀ - s • p₀) ≤ φ t₀ (x₀ - s • p₀) at hφ_ge
    have hd := hu_lip.dist_le_mul x₀ (x₀ - s • p₀)
    rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hs.le] at hd
    have hsub : -(s * ((Kg : ℝ) * ‖p₀‖)) ≤ φ t₀ (x₀ - s • p₀) - φ t₀ x₀ := by
      linarith [(abs_le.mp hd).2, heq]
    simpa only [zero_add, zero_smul, sub_zero, smul_eq_mul] using
      (le_inv_mul_iff₀ hs).mpr (by linarith)
  rw [real_inner_self_eq_norm_sq] at hneg_ge; nlinarith

private lemma isEvolutiveHJSolutionOn_clampedHam {Kg : ℝ≥0} {R T : ℝ} (hKg : (Kg : ℝ) ≤ R)
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith Kg (u t))
    (hu_sol : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ u) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ clampedHam R H p)
      (Set.Ioo 0 T) Set.univ u := by
  rcases TauCeti.PDE.isEvolutiveHJSolutionOn_iff.mp hu_sol with ⟨hu_sub, hu_sup⟩
  rw [TauCeti.PDE.isEvolutiveHJSolutionOn_iff]
  refine ⟨?_, ?_⟩
  · rw [TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff] at hu_sub ⊢
    intro t₀ x₀ φ hφ htouch
    have ht₀ := (TauCeti.PDE.touchesEvoFromAboveOn_iff.mp htouch).1
    have hnorm := norm_gradient_le_of_touchesAbove (hu_lip t₀ ⟨ht₀.1.le, ht₀.2.le⟩) hφ htouch
    have hcl : clampedHam R H (gradient (φ t₀) x₀) = H (gradient (φ t₀) x₀) := by
      dsimp only [clampedHam]
      rw [clampVec_eq_self fun i ↦
        ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ i)).trans (hnorm.trans hKg)]
    rw [hcl]; exact hu_sub t₀ x₀ φ hφ htouch
  · rw [TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff_neg] at hu_sup ⊢
    rw [TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff] at hu_sup ⊢
    intro t₀ x₀ φ hφ htouch
    have ht₀ := (TauCeti.PDE.touchesEvoFromAboveOn_iff.mp htouch).1
    have hneg_lip : LipschitzWith Kg (fun x ↦ -u t₀ x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq, neg_sub_neg, abs_sub_comm] using
          (hu_lip t₀ ⟨ht₀.1.le, ht₀.2.le⟩).dist_le_mul x y
    have hnorm := norm_gradient_le_of_touchesAbove hneg_lip hφ htouch
    have hcl : clampedHam R H (-gradient (φ t₀) x₀) = H (-gradient (φ t₀) x₀) := by
      dsimp only [clampedHam]
      rw [clampVec_eq_self fun i ↦ by
        rw [PiLp.neg_apply, abs_neg]
        exact ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ i)).trans
          (hnorm.trans hKg)]
    rw [hcl]; exact hu_sup t₀ x₀ φ hφ htouch

end Clamping

/-! ### Theorem 2.3 and Remark 2.4: Crandall–Lions $L^\infty$ Convergence Rate -/

section CrandallLionsRate

variable {d : ℕ}

private lemma cl_quad_cancel {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (1 / (2 * γ)) * a ^ 2 ≤ b * a) : a ≤ 2 * b * γ := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · positivity
  · have hdiv : (1 / (2 * γ)) * a ≤ b := le_of_mul_le_mul_right (by nlinarith) hpos
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * γ)
    have hrew : (2 * γ) * ((1 / (2 * γ)) * a) = a := by field_simp [hγ.ne']
    linarith

private lemma cl_eta_grad_le {γ M η r : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hη_nn : 0 ≤ η) (hη_bd : η ≤ γ ^ 2 / (16 * (M + 1))) (hz : η * r ^ 2 ≤ M) :
    2 * η * r ≤ γ / 2 := by
  have hsq : (2 * η * r) ^ 2 ≤ (γ / 2) ^ 2 := by
    have h1 : 4 * η * (η * r ^ 2) ≤ 4 * (γ ^ 2 / (16 * (M + 1))) * M := by gcongr
    have h2 : 4 * (γ ^ 2 / (16 * (M + 1))) * M ≤ (γ / 2) ^ 2 := by
      have hrew : 4 * (γ ^ 2 / (16 * (M + 1))) * M = (γ ^ 2 / 4) * (M / (M + 1)) := by
        field_simp [show M + 1 ≠ 0 by linarith]; ring
      rw [hrew]
      have hdiv : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      exact (mul_le_of_le_one_right (by positivity) hdiv).trans_eq (by ring)
    linarith only [h1, h2, show (2 * η * r) ^ 2 = 4 * η * (η * r ^ 2) by ring]
  have h1 := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h1

private lemma cl_sq_sub_sq_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b - a ≤ c) : b ^ 2 - a ^ 2 ≤ 2 * b * c := by
  rcases le_total b a with hba | hab
  · have h1 : b ^ 2 - a ^ 2 ≤ 0 := by nlinarith
    have h2 : 0 ≤ 2 * b * c := by positivity
    linarith
  · have h1 : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
    have h2 : (b - a) * (b + a) ≤ c * (2 * b) := by gcongr; linarith
    linarith

private lemma cl_continuous_nat_uncurry {v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ∀ n, Continuous (v n)) : Continuous (Function.uncurry v) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨n, y⟩
  have hev : Function.uncurry v =ᶠ[𝓝 (n, y)] fun q ↦ v n q.2 :=
    Filter.eventually_of_mem (((isOpen_discrete {n}).prod isOpen_univ).mem_nhds ⟨rfl, trivial⟩)
      fun ⟨m, z⟩ ⟨(hm : m = n), _⟩ ↦ by subst hm; rfl
  exact ((hv n).continuousAt.comp continuousAt_snd).congr_of_eventuallyEq hev

private lemma cl_fdScheme_sub_init_le {R h dt : ℝ} {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hM : IsMonotoneFDScheme R h dt F)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : LipschitzWith K g) (hK : (K : ℝ) ≤ R)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    |fdScheme F g h dt n x - g x| ≤ (n : ℝ) * dt * numHamSupNorm K F := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := abs_fdScheme_succ_sub_le hF hM hg hK n x
    have htri := abs_sub_le (fdScheme F g h dt (n + 1) x) (fdScheme F g h dt n x) (g x)
    rw [Nat.cast_add, Nat.cast_one]
    linarith

private lemma cl_u_bound_of_periodic {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, Dynamics.IsLatticePeriodic (u t)) :
    ∃ Mu ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ Mu := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d))).exists_bound_of_continuousOn
    (hu_cont.mono (Set.prod_mono subset_rfl (subset_univ _)))
  refine ⟨max M0 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube x
  have hb := hM0 (t, Dynamics.intShift k x)
    ⟨ht, mem_closedBall_zero_iff.mpr (Dynamics.norm_le_sqrt_of_mem_fundamentalCube hk)⟩
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, hu_per t ht x k] at hb
  exact hb.trans (le_max_left _ _)

private lemma cl_v_bound_of_periodic {Kg : ℝ≥0} {R T h dt : ℝ} {N : ℕ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hM : IsMonotoneFDScheme R h dt F) (hNT : (N : ℝ) * dt = T)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_per : Dynamics.IsLatticePeriodic g)
    (hg_lip : LipschitzWith Kg g) (hKg : (Kg : ℝ) ≤ R) :
    ∃ Mv ≥ 0, ∀ n ∈ Finset.range N, ∀ x, |fdScheme F g h dt n x| ≤ Mv := by
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (Real.sqrt d)).exists_bound_of_continuousOn hg_lip.continuous.continuousOn
  have hMF_nn : 0 ≤ numHamSupNorm Kg F := numHamSupNorm_nonneg Kg hF
  have hT_nn : 0 ≤ T := by rw [← hNT]; exact mul_nonneg (Nat.cast_nonneg N) hM.dt_pos.le
  refine ⟨max Mg 0 + T * numHamSupNorm Kg F, by positivity, fun n hn x ↦ ?_⟩
  obtain ⟨k, hk⟩ := Dynamics.exists_intShift_mem_fundamentalCube x
  have hgx : |g x| ≤ max Mg 0 := by
    have hb := hMg (Dynamics.intShift k x)
      (mem_closedBall_zero_iff.mpr (Dynamics.norm_le_sqrt_of_mem_fundamentalCube hk))
    rw [Real.norm_eq_abs, hg_per x k] at hb
    exact hb.trans (le_max_left _ _)
  have hnT : (n : ℝ) * dt ≤ T := by
    rw [← hNT]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hn).le) hM.dt_pos.le
  have h1 := cl_fdScheme_sub_init_le hF hM hg_lip hKg n x
  have h2 : (n : ℝ) * dt * numHamSupNorm Kg F ≤ T * numHamSupNorm Kg F :=
    mul_le_mul_of_nonneg_right hnT hMF_nn
  have htri : |fdScheme F g h dt n x| ≤ |fdScheme F g h dt n x - g x| + |g x| := by
    simpa only [sub_zero] using abs_sub_le (fdScheme F g h dt n x) (g x) 0
  linarith

private lemma cl_test_upper_derivs (γ σ T t_hat t_d η : ℝ)
    (x_hat y_hat : EuclideanSpace ℝ (Fin d)) (lam_g c₀ : ℝ) (htT : t_hat < T) :
    let φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      c₀ + (1 / (2 * γ)) * ‖x - y_hat‖ ^ 2 + (1 / (2 * γ)) * (t - t_d) ^ 2 +
        lam_g * (t - t_hat) + σ / (T - t) + η * ‖x‖ ^ 2
    ContDiffAt ℝ 1 (Function.uncurry φ) (t_hat, x_hat) ∧
      deriv (fun t ↦ φ t x_hat) t_hat = (t_hat - t_d) / γ + lam_g + σ / (T - t_hat) ^ 2 ∧
      gradient (φ t_hat) x_hat = (1 / γ) • (x_hat - y_hat) + (2 * η) • x_hat := by
  intro φ
  have hne : T - t_hat ≠ 0 := sub_ne_zero.mpr htT.ne'
  have hcd : ContDiffAt ℝ 1 (Function.uncurry φ) (t_hat, x_hat) := by
    change ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      c₀ + (1 / (2 * γ)) * ‖q.2 - y_hat‖ ^ 2 + (1 / (2 * γ)) * (q.1 - t_d) ^ 2 +
        lam_g * (q.1 - t_hat) + σ / (T - q.1) + η * ‖q.2‖ ^ 2) (t_hat, x_hat)
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (1 / (2 * γ)) * ‖q.2 - y_hat‖ ^ 2) (t_hat, x_hat) :=
      ((contDiff_const.mul ((contDiff_snd.sub contDiff_const).norm_sq ℝ)).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (1 / (2 * γ)) * (q.1 - t_d) ^ 2 + lam_g * (q.1 - t_hat)) (t_hat, x_hat) :=
      (((contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow 2)).add
        (contDiff_const.mul (contDiff_fst.sub contDiff_const))).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have h3 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        σ / (T - q.1)) (t_hat, x_hat) :=
      contDiffAt_const.div (contDiffAt_const.sub contDiffAt_fst) hne
    have h4 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        η * ‖q.2‖ ^ 2) (t_hat, x_hat) :=
      ((contDiff_const.mul (contDiff_snd.norm_sq ℝ)).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    exact ((((contDiffAt_const.add h1).add h2).add h3).add h4).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by dsimp only; ring)
  have hdt : HasDerivAt (fun t ↦ φ t x_hat)
      ((t_hat - t_d) / γ + lam_g + σ / (T - t_hat) ^ 2) t_hat := by
    have ht1 : HasDerivAt (fun t : ℝ ↦ (1 / (2 * γ)) * (t - t_d) ^ 2)
        ((t_hat - t_d) / γ) t_hat := by
      have hsq := ((hasDerivAt_id' t_hat).sub_const t_d).pow 2
      refine (hsq.const_mul (1 / (2 * γ))).congr_deriv ?_
      simp only [Nat.cast_ofNat, mul_one]; ring
    have ht2 : HasDerivAt (fun t : ℝ ↦ lam_g * (t - t_hat)) lam_g t_hat := by
      simpa using ((hasDerivAt_id' t_hat).sub_const t_hat).const_mul lam_g
    have ht3 : HasDerivAt (fun t : ℝ ↦ σ / (T - t)) (σ / (T - t_hat) ^ 2) t_hat := by
      have hd := (hasDerivAt_const t_hat σ).div
        ((hasDerivAt_const t_hat T).sub (hasDerivAt_id' t_hat)) hne
      exact hd.congr_deriv (by
        simp only [Pi.sub_apply, zero_mul, zero_sub, mul_neg, mul_one, neg_neg])
    have hsum := (((hasDerivAt_const t_hat (c₀ + (1 / (2 * γ)) * ‖x_hat - y_hat‖ ^ 2)).add
      ht1).add ht2).add ht3 |>.add (hasDerivAt_const t_hat (η * ‖x_hat‖ ^ 2))
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv
      (by simp only [zero_add, add_zero])
    simp only [φ, Pi.add_apply]
  have hgrad : HasGradientAt (φ t_hat) ((1 / γ) • (x_hat - y_hat) + (2 * η) • x_hat) x_hat := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hx1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / (2 * γ)) * ‖x - y_hat‖ ^ 2)
        (innerSL ℝ ((1 / γ) • (x_hat - y_hat))) x_hat := by
      have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x - y_hat)
          (ContinuousLinearMap.id ℝ _) x_hat := (hasFDerivAt_id (𝕜 := ℝ) x_hat).sub_const y_hat
      refine (hsub.norm_sq.const_mul (1 / (2 * γ))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_id,
        innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring
    have hx2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ η * ‖x‖ ^ 2)
        (innerSL ℝ ((2 * η) • x_hat)) x_hat := by
      refine ((hasFDerivAt_id (𝕜 := ℝ) x_hat).norm_sq.const_mul η).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_id, id,
        innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring
    have htot := ((hasFDerivAt_const (𝕜 := ℝ) c₀ x_hat).add hx1).add
      (hasFDerivAt_const (𝕜 := ℝ)
        ((1 / (2 * γ)) * (t_hat - t_d) ^ 2 + lam_g * (t_hat - t_hat) + σ / (T - t_hat))
        x_hat) |>.add hx2
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      dsimp [φ]; ring)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, zero_add, add_zero, innerSL_apply_apply]
    rw [InnerProductSpace.toDual_apply_apply, inner_add_left]
  exact ⟨hcd, hdt.deriv, hgrad.gradient⟩

private lemma cl_stencil_grad_err {d : ℕ} {γ h η : ℝ} (hγ : 0 < γ) (hh : 0 < h) (hη : 0 ≤ η)
    (x_hat y_hat : EuclideanSpace ℝ (Fin d)) (c₀ : ℝ) :
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      c₀ - (1 / (2 * γ)) * ‖x_hat - y‖ ^ 2 - η * ‖y‖ ^ 2
    let p_u : EuclideanSpace ℝ (Fin d) := (1 / γ) • (x_hat - y_hat) + (2 * η) • x_hat
    ∀ i : Fin d,
      |(-fwdDiffVec h w y_hat) i - (-p_u) i| ≤
        h / (2 * γ) + 2 * η * ‖x_hat‖ + 2 * η * ‖y_hat‖ + η * h ∧
      |bwdDiffVec h w y_hat i - p_u i| ≤
        h / (2 * γ) + 2 * η * ‖x_hat‖ + 2 * η * ‖y_hat‖ + η * h := by
  intro w p_u i
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have he_sq : ‖ei‖ ^ 2 = 1 := by simp [ei]
  have hin_pos (z : EuclideanSpace ℝ (Fin d)) : ⟪z, ei⟫ = z i := by
    simp [ei, EuclideanSpace.inner_single_right]
  have h1 : ‖x_hat - (y_hat + h • ei)‖ ^ 2 - ‖x_hat - y_hat‖ ^ 2 =
      -2 * h * (x_hat i - y_hat i) + h ^ 2 := by
    rw [show x_hat - (y_hat + h • ei) = (x_hat - y_hat) - h • ei by abel, norm_sub_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, he_sq, sq_abs, real_inner_smul_right,
      hin_pos (x_hat - y_hat), PiLp.sub_apply]
    ring
  have h2 : ‖y_hat + h • ei‖ ^ 2 - ‖y_hat‖ ^ 2 = 2 * h * y_hat i + h ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, he_sq, sq_abs,
      real_inner_smul_right, hin_pos y_hat]
    ring
  have h3 : ‖x_hat - (y_hat - h • ei)‖ ^ 2 - ‖x_hat - y_hat‖ ^ 2 =
      2 * h * (x_hat i - y_hat i) + h ^ 2 := by
    rw [show x_hat - (y_hat - h • ei) = (x_hat - y_hat) + h • ei by abel, norm_add_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, he_sq, sq_abs, real_inner_smul_right,
      hin_pos (x_hat - y_hat), PiLp.sub_apply]
    ring
  have h4 : ‖y_hat - h • ei‖ ^ 2 - ‖y_hat‖ ^ 2 = -2 * h * y_hat i + h ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, he_sq, sq_abs,
      real_inner_smul_right, hin_pos y_hat]
    ring
  have hp_eq : (-fwdDiffVec h w y_hat) i - (-p_u) i =
      h / (2 * γ) + 2 * η * x_hat i + 2 * η * y_hat i + η * h := by
    simp only [PiLp.neg_apply, fwdDiffVec_apply, Dynamics.coordFwdDiff_apply, w, p_u,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hw_sub : (c₀ - (1 / (2 * γ)) * ‖x_hat - (y_hat + h • ei)‖ ^ 2 -
        η * ‖y_hat + h • ei‖ ^ 2) -
        (c₀ - (1 / (2 * γ)) * ‖x_hat - y_hat‖ ^ 2 - η * ‖y_hat‖ ^ 2) =
        -(1 / (2 * γ)) * (‖x_hat - (y_hat + h • ei)‖ ^ 2 - ‖x_hat - y_hat‖ ^ 2) -
          η * (‖y_hat + h • ei‖ ^ 2 - ‖y_hat‖ ^ 2) := by ring
    dsimp only [ei] at hw_sub h1 h2
    rw [hw_sub, h1, h2]
    field_simp [hh.ne', hγ.ne']; ring
  have hq_eq : bwdDiffVec h w y_hat i - p_u i =
      h / (2 * γ) - 2 * η * x_hat i - 2 * η * y_hat i + η * h := by
    simp only [bwdDiffVec_apply, Dynamics.coordBwdDiff_apply, w, p_u, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hw_sub : (c₀ - (1 / (2 * γ)) * ‖x_hat - y_hat‖ ^ 2 - η * ‖y_hat‖ ^ 2) -
        (c₀ - (1 / (2 * γ)) * ‖x_hat - (y_hat - h • ei)‖ ^ 2 - η * ‖y_hat - h • ei‖ ^ 2) =
        (1 / (2 * γ)) * (‖x_hat - (y_hat - h • ei)‖ ^ 2 - ‖x_hat - y_hat‖ ^ 2) +
          η * (‖y_hat - h • ei‖ ^ 2 - ‖y_hat‖ ^ 2) := by ring
    dsimp only [ei] at hw_sub h3 h4
    rw [hw_sub, h3, h4]
    field_simp [hh.ne', hγ.ne']; ring
  have hax : |x_hat i| ≤ ‖x_hat‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x_hat i)
  have hay : |y_hat i| ≤ ‖y_hat‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le y_hat i)
  have ha1 : |h / (2 * γ)| = h / (2 * γ) := abs_of_pos (by positivity)
  have ha2 : |2 * η * x_hat i| ≤ 2 * η * ‖x_hat‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hax (by positivity)
  have ha3 : |2 * η * y_hat i| ≤ 2 * η * ‖y_hat‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hay (by positivity)
  have ha4 : |η * h| = η * h := abs_of_nonneg (mul_nonneg hη hh.le)
  refine ⟨?_, ?_⟩
  · rw [hp_eq]
    have h1a := abs_add_le (h / (2 * γ) + 2 * η * x_hat i + 2 * η * y_hat i) (η * h)
    have h2a := abs_add_le (h / (2 * γ) + 2 * η * x_hat i) (2 * η * y_hat i)
    have h3a := abs_add_le (h / (2 * γ)) (2 * η * x_hat i)
    linarith
  · rw [hq_eq]
    have h1a := abs_add_le (h / (2 * γ) - 2 * η * x_hat i - 2 * η * y_hat i) (η * h)
    have h2a := abs_sub_le (h / (2 * γ) - 2 * η * x_hat i) 0 (2 * η * y_hat i)
    have h3a := abs_sub_le (h / (2 * γ)) 0 (2 * η * x_hat i)
    simp only [sub_zero, zero_sub, abs_neg] at h2a h3a
    linarith

private def clPhi (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (h dt γ lam_g σ T η : ℝ)
    (q : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℕ × EuclideanSpace ℝ (Fin d))) : ℝ :=
  u q.1.1 q.1.2 - fdScheme F g h dt q.2.1 q.2.2 -
    (1 / (2 * γ)) * ‖q.1.2 - q.2.2‖ ^ 2 - (1 / (2 * γ)) * (q.1.1 - q.2.1 * dt) ^ 2 -
    lam_g * (q.1.1 + q.2.1 * dt) - σ / (T - q.1.1) - η * (‖q.1.2‖ ^ 2 + ‖q.2.2‖ ^ 2)

private lemma clPhi_continuousOn {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {T T' R_sp h dt γ lam_g σ η : ℝ} {N : ℕ}
    (hT' : T' < T) (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ∀ n, Continuous (fdScheme F g h dt n)) :
    ContinuousOn (clPhi u F g h dt γ lam_g σ T η)
      ((Set.Icc 0 T' ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) R_sp) ×ˢ
        ((Finset.range N : Set ℕ) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) R_sp)) := by
  let Kdom : Set ((ℝ × EuclideanSpace ℝ (Fin d)) × (ℕ × EuclideanSpace ℝ (Fin d))) :=
    (Set.Icc 0 T' ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) R_sp) ×ˢ
      ((Finset.range N : Set ℕ) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) R_sp)
  have h1 : MapsTo Prod.fst Kdom (Set.Icc 0 T ×ˢ Set.univ) :=
    fun q hq ↦ ⟨⟨hq.1.1.1, hq.1.1.2.trans hT'.le⟩, trivial⟩
  have hdiv : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℕ × EuclideanSpace ℝ (Fin d)) ↦ σ / (T - q.1.1)) Kdom :=
    continuousOn_const.div
      (continuousOn_const.sub (continuous_fst.comp continuous_fst).continuousOn)
      fun q hq ↦ sub_ne_zero.mpr (hq.1.1.2.trans_lt hT').ne'
  have hq : Continuous (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℕ × EuclideanSpace ℝ (Fin d)) ↦ (1 / (2 * γ)) * ‖q.1.2 - q.2.2‖ ^ 2) := by fun_prop
  have hqt : Continuous (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℕ × EuclideanSpace ℝ (Fin d)) ↦
      (1 / (2 * γ)) * (q.1.1 - (q.2.1 : ℝ) * dt) ^ 2) :=
    continuous_const.mul ((continuous_fst.comp continuous_fst |>.sub
      ((continuous_of_discreteTopology.comp (continuous_fst.comp continuous_snd)).mul
        continuous_const)).pow 2)
  have hlin : Continuous (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℕ × EuclideanSpace ℝ (Fin d)) ↦ lam_g * (q.1.1 + (q.2.1 : ℝ) * dt)) :=
    continuous_const.mul ((continuous_fst.comp continuous_fst).add
      ((continuous_of_discreteTopology.comp (continuous_fst.comp continuous_snd)).mul
        continuous_const))
  have hη : Continuous (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      (ℕ × EuclideanSpace ℝ (Fin d)) ↦ η * (‖q.1.2‖ ^ 2 + ‖q.2.2‖ ^ 2)) := by fun_prop
  exact (((((((hu_cont.comp continuousOn_fst h1).sub
    ((cl_continuous_nat_uncurry hv_cont).comp continuous_snd).continuousOn).sub
    hq.continuousOn).sub hqt.continuousOn).sub hlin.continuousOn).sub hdiv).sub hη.continuousOn)

private lemma cl_interior_contradiction
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {R h dt γ η lam_g t_hat c₀_w v0 : ℝ} {n_hat : ℕ}
    {x_hat y_hat : EuclideanSpace ℝ (Fin d)}
    (hF_cd : ContDiff ℝ 1 F) (hcons : ∀ p, F (-p, p) = H p)
    (hR : 0 ≤ R) (hh : 0 < h) (hdt : 0 < dt) (hγ_pos : 0 < γ) (hη_nn : 0 ≤ η)
    (hh_div : h / (2 * γ) ≤ γ / 2) (hdt_div : dt / (2 * γ) ≤ γ / 2)
    (h2η_x : 2 * η * ‖x_hat‖ ≤ γ / 2) (h2η_y : 2 * η * ‖y_hat‖ ≤ γ / 2)
    (hη_h : 2 * (d : ℝ) * numHamPartialSupNorm R F * (η * h) ≤ γ / 2)
    (hlam_eq : 2 * lam_g = (4 * (d : ℝ) * numHamPartialSupNorm R F + 2) * γ)
    (hvisc' : (t_hat - (n_hat : ℝ) * dt) / γ + lam_g +
      clampedHam R H ((1 / γ) • (x_hat - y_hat) + (2 * η) • x_hat) ≤ 0)
    (hmono_w : fdStep (clampedNumHam R F) h dt
      (fun y ↦ c₀_w - (1 / (2 * γ)) * ‖x_hat - y‖ ^ 2 - η * ‖y‖ ^ 2) y_hat ≤ v0)
    (hv_w : v0 - (c₀_w - (1 / (2 * γ)) * ‖x_hat - y_hat‖ ^ 2 - η * ‖y_hat‖ ^ 2) =
      (dt / γ) * (t_hat - (n_hat : ℝ) * dt) + dt ^ 2 / (2 * γ) - lam_g * dt) :
    False := by
  let L_F := numHamPartialSupNorm R F
  have hLF_nn : 0 ≤ L_F := numHamPartialSupNorm_nonneg R hF_cd
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    c₀_w - (1 / (2 * γ)) * ‖x_hat - y‖ ^ 2 - η * ‖y‖ ^ 2
  let p_u : EuclideanSpace ℝ (Fin d) := (1 / γ) • (x_hat - y_hat) + (2 * η) • x_hat
  rw [fdStep_apply] at hmono_w
  set w0 : ℝ := w y_hat
  set cF : ℝ := clampedNumHam R F (-fwdDiffVec h w y_hat, bwdDiffVec h w y_hat)
  have hmono_w' : w0 - dt * cF ≤ v0 := hmono_w
  have hv_w' : v0 - w0 =
      (dt / γ) * (t_hat - (n_hat : ℝ) * dt) + dt ^ 2 / (2 * γ) - lam_g * dt := hv_w
  have hdisc_ineq : -(t_hat - (n_hat : ℝ) * dt) / γ + lam_g - dt / (2 * γ) ≤ cF := by
    have hrew : dt * (-(t_hat - (n_hat : ℝ) * dt) / γ + lam_g - dt / (2 * γ)) =
        -((dt / γ) * (t_hat - (n_hat : ℝ) * dt) + dt ^ 2 / (2 * γ) - lam_g * dt) := by ring
    have h1 : dt * (-(t_hat - (n_hat : ℝ) * dt) / γ + lam_g - dt / (2 * γ)) ≤ dt * cF := by
      linarith only [hrew, hv_w', hmono_w']
    exact le_of_mul_le_mul_left h1 hdt
  have hcons_cl := clampedNumHam_consistent hR hcons p_u
  have hgrad_err := cl_stencil_grad_err hγ_pos hh hη_nn x_hat y_hat c₀_w
  have hF_lip := abs_clampedNumHam_sub_le_sum hR hF_cd (-p_u, p_u)
    (-fwdDiffVec h w y_hat, bwdDiffVec h w y_hat)
  have hsum_err : ∑ i : Fin d,
      (|(-fwdDiffVec h w y_hat) i - (-p_u) i| + |bwdDiffVec h w y_hat i - p_u i|) ≤
      (d : ℝ) * (3 * γ + 2 * (η * h)) := by
    have hterm (i : Fin d) : |(-fwdDiffVec h w y_hat) i - (-p_u) i| +
        |bwdDiffVec h w y_hat i - p_u i| ≤ 3 * γ + 2 * (η * h) := by
      have hi := hgrad_err i
      linarith only [hi.1, hi.2, hh_div, h2η_x, h2η_y]
    calc ∑ i : Fin d, (|(-fwdDiffVec h w y_hat) i - (-p_u) i| + |bwdDiffVec h w y_hat i - p_u i|)
        ≤ ∑ _i : Fin d, (3 * γ + 2 * (η * h)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (d : ℝ) * (3 * γ + 2 * (η * h)) := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  have hF_bd : cF - clampedHam R H p_u ≤ (3 * (d : ℝ) * L_F + 1 / 2) * γ := by
    change clampedNumHam R F (-fwdDiffVec h w y_hat, bwdDiffVec h w y_hat) - clampedHam R H p_u ≤ _
    rw [← hcons_cl]
    have h1 := (le_abs_self _).trans hF_lip
    have h2 : L_F * ∑ i : Fin d, (|(-fwdDiffVec h w y_hat) i - (-p_u) i| +
        |bwdDiffVec h w y_hat i - p_u i|) ≤ L_F * ((d : ℝ) * (3 * γ + 2 * (η * h))) :=
      mul_le_mul_of_nonneg_left hsum_err hLF_nn
    have h3 : L_F * ((d : ℝ) * (3 * γ + 2 * (η * h))) =
        3 * (d : ℝ) * L_F * γ + 2 * (d : ℝ) * L_F * (η * h) := by ring
    linarith only [h1, h2, h3, hη_h]
  rw [neg_div] at hdisc_ineq
  have hcomb : 2 * lam_g - dt / (2 * γ) ≤ (3 * (d : ℝ) * L_F + 1 / 2) * γ := by
    linarith only [hvisc', hdisc_ineq, hF_bd]
  have hlam_eq' : 2 * lam_g = (4 * (d : ℝ) * L_F + 2) * γ := hlam_eq
  have hdlf : 0 ≤ (d : ℝ) * L_F * γ := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hLF_nn) hγ_pos.le
  linarith only [hcomb, hdt_div, hlam_eq', hγ_pos, hdlf]

private def clRateConst (d : ℕ) (Kg : ℝ≥0) (R T : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  let L_F := numHamPartialSupNorm R F
  let M_H := sSup ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg)
  let M_F := numHamSupNorm Kg F
  let lam := 2 * (d : ℝ) * L_F + 1
  let C_x := 2 * (Kg : ℝ) + 1
  let C_t := 2 * M_H + M_F + 1
  2 * lam * T + (Kg : ℝ) * C_x + (M_H + M_F) * C_t + (M_H + M_F) * T + 1

private lemma cl_rate_constants_nonneg {d : ℕ} {Kg : ℝ≥0} {R : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : Continuous H) (hF_cd : ContDiff ℝ 1 F) :
    0 ≤ numHamPartialSupNorm R F ∧
      0 ≤ sSup ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg) ∧
      0 ≤ numHamSupNorm Kg F := by
  have hbdd_H : BddAbove ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg) :=
    ((isCompact_closedBall 0 Kg).image hH.abs).bddAbove
  exact ⟨numHamPartialSupNorm_nonneg R hF_cd,
    (abs_nonneg (H 0)).trans (le_csSup hbdd_H ⟨0, mem_closedBall_self Kg.coe_nonneg, rfl⟩),
    numHamSupNorm_nonneg Kg hF_cd.continuous⟩

private lemma crandall_lions_core_lt
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {Kg : ℝ≥0} {R T h dt : ℝ} {N : ℕ}
    (hH : Continuous H) (hF_cd : ContDiff ℝ 1 F) (hcons : ∀ p, F (-p, p) = H p)
    (hg_per : Dynamics.IsLatticePeriodic g) (hg_lip : LipschitzWith Kg g) (hKg : (Kg : ℝ) ≤ R)
    (hT : 0 < T) (hM : IsMonotoneFDScheme R h dt F) (hNT : (N : ℝ) * dt = T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, Dynamics.IsLatticePeriodic (u t))
    (hu_zero : ∀ x, u 0 x = g x)
    (hu_sub : TauCeti.PDE.IsEvolutiveHJSubsolutionOn (fun _ p ↦ clampedHam R H p)
      (Set.Ioo 0 T) Set.univ u)
    (hu_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith Kg (u t))
    (hu_tlip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x,
      |u t x - u s x| ≤
        sSup ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg) * |t - s|)
    {m : ℕ} (hm : m < N) (x₀ : EuclideanSpace ℝ (Fin d)) :
    u ((m : ℝ) * dt) x₀ - fdScheme F g h dt m x₀ ≤
      clRateConst d Kg R T H F * Real.sqrt (h + dt) := by
  dsimp only [clRateConst]
  set L_F := numHamPartialSupNorm R F
  set M_H := sSup ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg)
  set M_F := numHamSupNorm Kg F
  set lam := 2 * (d : ℝ) * L_F + 1
  set C_x := 2 * (Kg : ℝ) + 1
  set C_t := 2 * M_H + M_F + 1
  have hh := hM.h_pos; have hdt := hM.dt_pos; have hR := hM.R_pos.le
  obtain ⟨hLF_nn, hMH_nn, hMF_nn⟩ := cl_rate_constants_nonneg (Kg := Kg) (R := R) hH hF_cd
  have hmT : (m : ℝ) * dt < T := by
    rw [← hNT]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hm) hdt
  let γ : ℝ := Real.sqrt (h + dt)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (add_pos hh hdt)
  have hγ_sq : γ ^ 2 = h + dt := Real.sq_sqrt (add_pos hh hdt).le
  have hlam_nn : 0 ≤ lam := by positivity
  let C_sup : ℝ := (Kg : ℝ) * C_x + (M_H + M_F) * C_t + (M_H + M_F) * T + 1
  have hCsup_nn : 0 ≤ C_sup := by positivity
  by_cases hγ1 : 1 ≤ γ
  · have h1 := (le_abs_self _).trans
      (hu_tlip ((m : ℝ) * dt) ⟨by positivity, hmT.le⟩ 0 ⟨le_rfl, hT.le⟩ x₀)
    rw [sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hdt.le), hu_zero] at h1
    have h2 := cl_fdScheme_sub_init_le hF_cd.continuous hM hg_lip hKg m x₀
    have hdiff : u ((m : ℝ) * dt) x₀ - fdScheme F g h dt m x₀ ≤ (M_H + M_F) * T := by
      have hm1 : M_H * ((m : ℝ) * dt) ≤ M_H * T := mul_le_mul_of_nonneg_left hmT.le hMH_nn
      have hm2 : (m : ℝ) * dt * M_F ≤ T * M_F := mul_le_mul_of_nonneg_right hmT.le hMF_nn
      linarith only [h1, (abs_le.mp h2).1, hm1, hm2]
    have hC_ge : (M_H + M_F) * T ≤ 2 * lam * T + C_sup := by
      have p1 : 0 ≤ 2 * lam * T := by positivity
      have p2 : 0 ≤ (Kg : ℝ) * C_x := by positivity
      have p3 : 0 ≤ (M_H + M_F) * C_t := by positivity
      dsimp only [C_sup]; linarith only [p1, p2, p3]
    have hmul1 : 2 * lam * T + C_sup ≤ (2 * lam * T + C_sup) * γ :=
      le_mul_of_one_le_right (by positivity) hγ1
    have hgoal : (2 * lam * T + C_sup) * γ =
        (2 * lam * T + (Kg : ℝ) * C_x + (M_H + M_F) * C_t + (M_H + M_F) * T + 1) *
          Real.sqrt (h + dt) := by
      dsimp only [C_sup, γ]; ring
    linarith only [hdiff, hC_ge, hmul1, hgoal]
  push Not at hγ1
  have hh_lt1 : h < 1 := by nlinarith [hγ_sq]
  have hh_div : h / (2 * γ) ≤ γ / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [hγ_sq]
  have hdt_div : dt / (2 * γ) ≤ γ / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [hγ_sq]
  have hv_lip : ∀ n, LipschitzWith Kg (fdScheme F g h dt n) :=
    fun n ↦ lipschitzWith_fdScheme hM hg_lip hKg n
  by_contra hnot
  push Not at hnot
  set gap := u ((m : ℝ) * dt) x₀ - fdScheme F g h dt m x₀
  set δ₀ := gap - (2 * lam * T + C_sup) * γ
  have hδ_gap : 0 < δ₀ := by dsimp only [δ₀, gap, C_sup]; linarith
  obtain ⟨Mu, hMu_nn, hMu⟩ := cl_u_bound_of_periodic hu_cont hu_per
  obtain ⟨Mv, hMv_nn, hMv⟩ := cl_v_bound_of_periodic hF_cd.continuous hM hNT hg_per hg_lip hKg
  set M : ℝ := Mu + Mv + 1
  have hM_pos : 0 < M := by positivity
  set σ : ℝ := min ((δ₀ / 4) * (T - (m : ℝ) * dt)) ((1 / 2) * γ * T ^ 2)
  have hσ_pos : 0 < σ := lt_min (by have := sub_pos.mpr hmT; positivity) (by positivity)
  have hσ_term : σ / (T - (m : ℝ) * dt) ≤ δ₀ / 4 := by
    calc σ / (T - (m : ℝ) * dt)
        ≤ ((δ₀ / 4) * (T - (m : ℝ) * dt)) / (T - (m : ℝ) * dt) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hmT.le)
      _ = δ₀ / 4 := by field_simp [(sub_pos.mpr hmT).ne']
  set η : ℝ := min (min (δ₀ / (8 * (‖x₀‖ ^ 2 + 1))) (γ ^ 2 / (16 * (M + 1))))
    (γ / (4 * ((d : ℝ) * L_F + 1)))
  have hη_pos : 0 < η := by positivity
  have hη_x₀ : η * (2 * ‖x₀‖ ^ 2) ≤ δ₀ / 4 := by
    have h1 : η ≤ δ₀ / (8 * (‖x₀‖ ^ 2 + 1)) := (min_le_left _ _).trans (min_le_left _ _)
    calc η * (2 * ‖x₀‖ ^ 2)
        ≤ (δ₀ / (8 * (‖x₀‖ ^ 2 + 1))) * (2 * ‖x₀‖ ^ 2 + 2) :=
          mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ = δ₀ / 4 := by field_simp; ring
  have hη_small : η ≤ γ ^ 2 / (16 * (M + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hη_h : 2 * (d : ℝ) * L_F * (η * h) ≤ γ / 2 := by
    have h1 : η ≤ γ / (4 * ((d : ℝ) * L_F + 1)) := min_le_right _ _
    have h2 : η * h ≤ γ / (4 * ((d : ℝ) * L_F + 1)) :=
      (mul_le_of_le_one_right hη_pos.le hh_lt1.le).trans h1
    have h3 : 2 * (d : ℝ) * L_F * (η * h) ≤
        2 * (d : ℝ) * L_F * (γ / (4 * ((d : ℝ) * L_F + 1))) := by gcongr
    have h4 : 2 * (d : ℝ) * L_F * (γ / (4 * ((d : ℝ) * L_F + 1))) ≤ γ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [hγ_pos]
    linarith only [h3, h4]
  set T' : ℝ := max ((m : ℝ) * dt) (T - min ((T - (m : ℝ) * dt) / 2) (σ / (2 * (M + 1))))
  have hmT' : (m : ℝ) * dt ≤ T' := le_max_left _ _
  have hT'_lt_T : T' < T := max_lt hmT (by
    have : 0 < min ((T - (m : ℝ) * dt) / 2) (σ / (2 * (M + 1))) :=
      lt_min (by linarith) (by positivity)
    linarith)
  have hbig_T' : M + 1 < σ / (T - T') := by
    set dT := min ((T - (m : ℝ) * dt) / 2) (σ / (2 * (M + 1)))
    have hdT_pos : 0 < dT := lt_min (by linarith) (by positivity)
    have hle : T - T' ≤ dT := by linarith [le_max_right ((m : ℝ) * dt) (T - dT)]
    have h1 := div_le_div_of_nonneg_left hσ_pos.le (sub_pos.mpr hT'_lt_T) hle
    have h2 := div_le_div_of_nonneg_left hσ_pos.le hdT_pos
      (min_le_right ((T - (m : ℝ) * dt) / 2) (σ / (2 * (M + 1))))
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hσ_pos.ne'] at h2
    linarith
  set R_sp : ℝ := max (‖x₀‖ + 1) (Real.sqrt ((M + 1) / η) + h + 1)
  have hx₀_Rsp : ‖x₀‖ ≤ R_sp := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hnorm_Rsp (z : EuclideanSpace ℝ (Fin d)) (hz : η * ‖z‖ ^ 2 ≤ M) : ‖z‖ + h < R_sp := by
    have hsq : ‖z‖ ^ 2 ≤ M / η := (le_div_iff₀ hη_pos).mpr (by rw [mul_comm]; exact hz)
    have h1 : ‖z‖ ≤ Real.sqrt ((M + 1) / η) :=
      Real.le_sqrt_of_sq_le (hsq.trans (div_le_div_of_nonneg_right (by linarith) hη_pos.le))
    linarith [le_max_right (‖x₀‖ + 1) (Real.sqrt ((M + 1) / η) + h + 1)]
  set lam_g : ℝ := lam * γ
  have hlamg_nn : 0 ≤ lam_g := mul_nonneg hlam_nn hγ_pos.le
  let Φ := clPhi u F g h dt γ lam_g σ T η
  let Kdom : Set ((ℝ × EuclideanSpace ℝ (Fin d)) × (ℕ × EuclideanSpace ℝ (Fin d))) :=
    (Set.Icc 0 T' ×ˢ closedBall 0 R_sp) ×ˢ ((Finset.range N : Set ℕ) ×ˢ closedBall 0 R_sp)
  have hKdom_cpt : IsCompact Kdom :=
    (isCompact_Icc.prod (isCompact_closedBall 0 R_sp)).prod
      ((Finset.finite_toSet (Finset.range N)).isCompact.prod (isCompact_closedBall 0 R_sp))
  have hp0_mem : (((m : ℝ) * dt, x₀), (m, x₀)) ∈ Kdom :=
    ⟨⟨⟨mul_nonneg (Nat.cast_nonneg m) hdt.le, hmT'⟩, mem_closedBall_zero_iff.mpr hx₀_Rsp⟩,
     ⟨Finset.mem_range.mpr hm, mem_closedBall_zero_iff.mpr hx₀_Rsp⟩⟩
  have hΦ_cont : ContinuousOn Φ Kdom :=
    clPhi_continuousOn hT'_lt_T hu_cont fun n ↦ (hv_lip n).continuous
  obtain ⟨⟨⟨t_hat, x_hat⟩, ⟨n_hat, y_hat⟩⟩, hhat_mem, hhat_max⟩ :=
    hKdom_cpt.exists_isMaxOn ⟨_, hp0_mem⟩ hΦ_cont
  have hmax_le := isMaxOn_iff.mp hhat_max
  have hΦ_ge0 : δ₀ / 2 + C_sup * γ ≤ Φ ((t_hat, x_hat), (n_hat, y_hat)) := by
    have h1 := hmax_le (((m : ℝ) * dt, x₀), (m, x₀)) hp0_mem
    have hΦ0 : Φ (((m : ℝ) * dt, x₀), (m, x₀)) =
        gap - 2 * lam_g * ((m : ℝ) * dt) - σ / (T - (m : ℝ) * dt) - η * (2 * ‖x₀‖ ^ 2) := by
      simp only [Φ, clPhi, gap, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]; ring
    have hlam_m : 2 * lam_g * ((m : ℝ) * dt) ≤ (2 * lam * T) * γ := by
      have hm_le : (m : ℝ) * dt ≤ T := hmT.le
      calc 2 * lam_g * ((m : ℝ) * dt) = (2 * lam * ((m : ℝ) * dt)) * γ := by
            dsimp [lam_g]; ring
        _ ≤ (2 * lam * T) * γ := by gcongr
    rw [hΦ0] at h1
    dsimp only [δ₀] at hσ_term hη_x₀ ⊢
    linarith
  have hΦ_pos : 0 < Φ ((t_hat, x_hat), (n_hat, y_hat)) := by
    have : 0 < δ₀ / 2 + C_sup * γ := add_pos_of_pos_of_nonneg (half_pos hδ_gap)
      (mul_nonneg hCsup_nn hγ_pos.le)
    linarith
  have ht_icc : t_hat ∈ Set.Icc 0 T := ⟨hhat_mem.1.1.1, hhat_mem.1.1.2.trans hT'_lt_T.le⟩
  have hn_lt : n_hat < N := Finset.mem_range.mp hhat_mem.2.1
  have hn_T : (n_hat : ℝ) * dt ≤ T := by
    rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_lt.le) hdt.le
  have huv_bd : u t_hat x_hat - fdScheme F g h dt n_hat y_hat ≤ Mu + Mv := by
    linarith [(abs_le.mp (hMu t_hat ht_icc x_hat)).2,
      (abs_le.mp (hMv n_hat hhat_mem.2.1 y_hat)).1]
  have hinv2γ_nn : 0 ≤ 1 / (2 * γ) := div_nonneg zero_le_one (mul_pos zero_lt_two hγ_pos).le
  have hpx_nn : 0 ≤ (1 / (2 * γ)) * ‖x_hat - y_hat‖ ^ 2 := mul_nonneg hinv2γ_nn (sq_nonneg _)
  have hpt_nn : 0 ≤ (1 / (2 * γ)) * (t_hat - (n_hat : ℝ) * dt) ^ 2 :=
    mul_nonneg hinv2γ_nn (sq_nonneg _)
  have hsig_nn : 0 ≤ σ / (T - t_hat) := div_nonneg hσ_pos.le (sub_nonneg.mpr ht_icc.2)
  have hηx_nn : 0 ≤ η * ‖x_hat‖ ^ 2 := mul_nonneg hη_pos.le (sq_nonneg _)
  have hηy_nn : 0 ≤ η * ‖y_hat‖ ^ 2 := mul_nonneg hη_pos.le (sq_nonneg _)
  have hlam_hat_nn : 0 ≤ lam_g * (t_hat + (n_hat : ℝ) * dt) :=
    mul_nonneg hlamg_nn (add_nonneg hhat_mem.1.1.1 (mul_nonneg (Nat.cast_nonneg n_hat) hdt.le))
  have hpen_sum_le : (1 / (2 * γ)) * ‖x_hat - y_hat‖ ^ 2 +
      (1 / (2 * γ)) * (t_hat - (n_hat : ℝ) * dt) ^ 2 + σ / (T - t_hat) +
      (η * ‖x_hat‖ ^ 2 + η * ‖y_hat‖ ^ 2) ≤ M := by
    have hΦ_exp : Φ ((t_hat, x_hat), (n_hat, y_hat)) =
        (u t_hat x_hat - fdScheme F g h dt n_hat y_hat) -
        ((1 / (2 * γ)) * ‖x_hat - y_hat‖ ^ 2 +
          (1 / (2 * γ)) * (t_hat - (n_hat : ℝ) * dt) ^ 2 +
          lam_g * (t_hat + (n_hat : ℝ) * dt) + σ / (T - t_hat) +
          (η * ‖x_hat‖ ^ 2 + η * ‖y_hat‖ ^ 2)) := by dsimp only [Φ, clPhi]; ring
    linarith only [hΦ_pos, huv_bd, hlam_hat_nn, hΦ_exp]
  have hη_x : η * ‖x_hat‖ ^ 2 ≤ M := by linarith only [hpen_sum_le, hpx_nn, hpt_nn, hsig_nn, hηy_nn]
  have hη_y : η * ‖y_hat‖ ^ 2 ≤ M := by linarith only [hpen_sum_le, hpx_nn, hpt_nn, hsig_nn, hηx_nn]
  have hx_lt_R : ‖x_hat‖ + h < R_sp := hnorm_Rsp x_hat hη_x
  have hy_lt_R : ‖y_hat‖ + h < R_sp := hnorm_Rsp y_hat hη_y
  have ht_lt_T' : t_hat < T' := lt_of_le_of_ne hhat_mem.1.1.2 fun heq ↦ by
    have hsig : σ / (T - t_hat) ≤ M := by
      linarith only [hpen_sum_le, hpx_nn, hpt_nn, hηx_nn, hηy_nn]
    rw [← heq] at hbig_T'; linarith only [hsig, hbig_T']
  have h2η_x : 2 * η * ‖x_hat‖ ≤ γ / 2 :=
    cl_eta_grad_le hγ_pos hM_pos.le (norm_nonneg _) hη_pos.le hη_small hη_x
  have h2η_y : 2 * η * ‖y_hat‖ ≤ γ / 2 :=
    cl_eta_grad_le hγ_pos hM_pos.le (norm_nonneg _) hη_pos.le hη_small hη_y
  have hxy_bound : ‖x_hat - y_hat‖ ≤ C_x * γ := by
    have hcomp := hmax_le ((t_hat, y_hat), (n_hat, y_hat))
      ⟨⟨hhat_mem.1.1, hhat_mem.2.2⟩, ⟨hhat_mem.2.1, hhat_mem.2.2⟩⟩
    have hdiff_Φ : Φ ((t_hat, y_hat), (n_hat, y_hat)) - Φ ((t_hat, x_hat), (n_hat, y_hat)) =
        (u t_hat y_hat - u t_hat x_hat) + (1 / (2 * γ)) * ‖x_hat - y_hat‖ ^ 2 +
        η * (‖x_hat‖ ^ 2 - ‖y_hat‖ ^ 2) := by
      dsimp only [Φ, clPhi]; rw [sub_self, norm_zero, zero_pow two_ne_zero]; ring
    have hdu : u t_hat x_hat - u t_hat y_hat ≤ (Kg : ℝ) * ‖x_hat - y_hat‖ := by
      have hd := (hu_lip t_hat ht_icc).dist_le_mul x_hat y_hat
      rw [Real.dist_eq, dist_eq_norm] at hd
      exact (le_abs_self _).trans hd
    have hns := cl_sq_sub_sq_le (norm_nonneg x_hat) (norm_nonneg y_hat)
      (norm_nonneg (x_hat - y_hat))
      (by rw [norm_sub_rev]; exact norm_sub_norm_le y_hat x_hat)
    have hηns : η * (‖y_hat‖ ^ 2 - ‖x_hat‖ ^ 2) ≤ (2 * η * ‖y_hat‖) * ‖x_hat - y_hat‖ := by
      have := mul_le_mul_of_nonneg_left hns hη_pos.le
      linarith only [this, show η * (2 * ‖y_hat‖ * ‖x_hat - y_hat‖) =
        2 * η * ‖y_hat‖ * ‖x_hat - y_hat‖ by ring]
    have hineq : (1 / (2 * γ)) * ‖x_hat - y_hat‖ ^ 2 ≤
        ((Kg : ℝ) + 2 * η * ‖y_hat‖) * ‖x_hat - y_hat‖ := by
      linarith only [hcomp, hdiff_Φ, hdu, hηns,
        show ((Kg : ℝ) + 2 * η * ‖y_hat‖) * ‖x_hat - y_hat‖ =
          (Kg : ℝ) * ‖x_hat - y_hat‖ + 2 * η * ‖y_hat‖ * ‖x_hat - y_hat‖ by ring]
    have hbd1 := cl_quad_cancel hγ_pos (norm_nonneg _)
      (add_nonneg Kg.coe_nonneg (mul_nonneg (mul_nonneg zero_le_two hη_pos.le) (norm_nonneg _)))
      hineq
    have h2η_half : 2 * η * ‖y_hat‖ ≤ 1 / 2 := h2η_y.trans (by linarith only [hγ1])
    have hCx : 2 * ((Kg : ℝ) + 2 * η * ‖y_hat‖) ≤ C_x := by
      dsimp only [C_x]; linarith only [h2η_half]
    exact hbd1.trans (by
      rw [show 2 * ((Kg : ℝ) + 2 * η * ‖y_hat‖) * γ = (2 * ((Kg : ℝ) + 2 * η * ‖y_hat‖)) * γ
        by ring]
      exact mul_le_mul_of_nonneg_right hCx hγ_pos.le)
  have hts_bound : |t_hat - (n_hat : ℝ) * dt| ≤ C_t * γ := by
    by_cases hn_T' : (n_hat : ℝ) * dt ≤ t_hat
    · have hcomp := hmax_le (((n_hat : ℝ) * dt, x_hat), (n_hat, y_hat))
        ⟨⟨⟨mul_nonneg (Nat.cast_nonneg n_hat) hdt.le, hn_T'.trans hhat_mem.1.1.2⟩,
          hhat_mem.1.2⟩, ⟨hhat_mem.2.1, hhat_mem.2.2⟩⟩
      have hdiff_Φ : Φ (((n_hat : ℝ) * dt, x_hat), (n_hat, y_hat)) -
          Φ ((t_hat, x_hat), (n_hat, y_hat)) =
          (u ((n_hat : ℝ) * dt) x_hat - u t_hat x_hat) +
          (1 / (2 * γ)) * (t_hat - (n_hat : ℝ) * dt) ^ 2 +
          lam_g * (t_hat - (n_hat : ℝ) * dt) +
          (σ / (T - t_hat) - σ / (T - (n_hat : ℝ) * dt)) := by
        dsimp only [Φ, clPhi]; rw [sub_self, zero_pow two_ne_zero]; ring
      have hdu : u t_hat x_hat - u ((n_hat : ℝ) * dt) x_hat ≤
          M_H * (t_hat - (n_hat : ℝ) * dt) := by
        have hd := hu_tlip t_hat ht_icc ((n_hat : ℝ) * dt)
          ⟨mul_nonneg (Nat.cast_nonneg n_hat) hdt.le, hn_T⟩ x_hat
        rw [abs_of_nonneg (sub_nonneg.mpr hn_T')] at hd
        exact (le_abs_self _).trans hd
      have hsig_le : σ / (T - (n_hat : ℝ) * dt) ≤ σ / (T - t_hat) :=
        div_le_div_of_nonneg_left hσ_pos.le (sub_pos.mpr (ht_lt_T'.trans hT'_lt_T))
          (by linarith only [hn_T'])
      have hlam_diff_nn : 0 ≤ lam_g * (t_hat - (n_hat : ℝ) * dt) :=
        mul_nonneg hlamg_nn (sub_nonneg.mpr hn_T')
      have hineq : (1 / (2 * γ)) * (t_hat - (n_hat : ℝ) * dt) ^ 2 ≤
          M_H * (t_hat - (n_hat : ℝ) * dt) := by
        linarith only [hcomp, hdiff_Φ, hdu, hsig_le, hlam_diff_nn]
      have hbd1 := cl_quad_cancel hγ_pos (sub_nonneg.mpr hn_T') hMH_nn hineq
      rw [abs_of_nonneg (sub_nonneg.mpr hn_T')]
      have hCt : 2 * M_H ≤ C_t := by dsimp only [C_t]; linarith only [hMF_nn]
      exact hbd1.trans (by
        rw [show 2 * M_H * γ = (2 * M_H) * γ by ring]
        exact mul_le_mul_of_nonneg_right hCt hγ_pos.le)
    · push Not at hn_T'
      have hn_pos : 1 ≤ n_hat := by
        by_contra! h0; have : n_hat = 0 := by omega
        subst this; simp at hn_T'; linarith only [hn_T', hhat_mem.1.1.1]
      have hmem_pred : n_hat - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hcomp := hmax_le ((t_hat, x_hat), (n_hat - 1, y_hat))
        ⟨hhat_mem.1, ⟨hmem_pred, hhat_mem.2.2⟩⟩
      have hcast : ((n_hat - 1 : ℕ) : ℝ) * dt = (n_hat : ℝ) * dt - dt := by
        rw [Nat.cast_sub hn_pos, Nat.cast_one]; ring
      have hdiff_Φ : Φ ((t_hat, x_hat), (n_hat - 1, y_hat)) -
          Φ ((t_hat, x_hat), (n_hat, y_hat)) =
          (fdScheme F g h dt n_hat y_hat - fdScheme F g h dt (n_hat - 1) y_hat) +
          (dt * ((n_hat : ℝ) * dt - t_hat) / γ - dt ^ 2 / (2 * γ)) + lam_g * dt := by
        dsimp only [Φ, clPhi]; rw [hcast]; field_simp [hγ_pos.ne']; ring
      have hstep := abs_fdScheme_succ_sub_le hF_cd.continuous hM hg_lip hKg (n_hat - 1) y_hat
      rw [Nat.sub_add_cancel hn_pos] at hstep
      have hdv : fdScheme F g h dt (n_hat - 1) y_hat - fdScheme F g h dt n_hat y_hat ≤
          dt * M_F := by
        rw [abs_sub_comm] at hstep; exact (le_abs_self _).trans hstep
      have hdt_half : dt ^ 2 / (2 * γ) ≤ dt * 1 := by
        have h1 : dt * (dt / (2 * γ)) ≤ dt * (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (hdt_div.trans (by linarith only [hγ1])) hdt.le
        linarith only [h1, show dt ^ 2 / (2 * γ) = dt * (dt / (2 * γ)) by ring]
      have hlam_dt : 0 ≤ lam_g * dt := mul_nonneg hlamg_nn hdt.le
      have hineq : dt * ((n_hat : ℝ) * dt - t_hat) / γ ≤ dt * (M_F + 1) := by
        linarith only [hcomp, hdiff_Φ, hdv, hdt_half, hlam_dt,
          show dt * (M_F + 1) = dt * M_F + dt * 1 by ring]
      have hdiv : ((n_hat : ℝ) * dt - t_hat) / γ ≤ M_F + 1 :=
        (mul_le_mul_iff_right₀ hdt).mp (by
          linarith only [hineq, show dt * ((n_hat : ℝ) * dt - t_hat) / γ =
            (((n_hat : ℝ) * dt - t_hat) / γ) * dt by ring,
            show dt * (M_F + 1) = (M_F + 1) * dt by ring])
      have hle : (n_hat : ℝ) * dt - t_hat ≤ (M_F + 1) * γ := (div_le_iff₀ hγ_pos).mp hdiv
      rw [abs_sub_comm, abs_of_nonneg (sub_pos.mpr hn_T').le]
      have hCt : M_F + 1 ≤ C_t := by dsimp only [C_t]; linarith only [hMH_nn]
      exact hle.trans (mul_le_mul_of_nonneg_right hCt hγ_pos.le)
  have hΦ_le_uv : Φ ((t_hat, x_hat), (n_hat, y_hat)) ≤
      u t_hat x_hat - fdScheme F g h dt n_hat y_hat := by
    dsimp only [Φ, clPhi]; linarith only [hpx_nn, hpt_nn, hlam_hat_nn, hsig_nn, hηx_nn, hηy_nn]
  have hMH_Ct_nn : 0 ≤ M_H * C_t :=
    mul_nonneg hMH_nn (by dsimp only [C_t]; linarith only [hMH_nn, hMF_nn])
  have hMF_Ct_nn : 0 ≤ M_F * C_t :=
    mul_nonneg hMF_nn (by dsimp only [C_t]; linarith only [hMH_nn, hMF_nn])
  have hMHT_nn : 0 ≤ (M_H + M_F) * T := mul_nonneg (add_nonneg hMH_nn hMF_nn) hT.le
  have ht_pos : 0 < t_hat := by
    refine lt_of_le_of_ne hhat_mem.1.1.1 ?_
    intro ht0; subst ht0
    have hgv := cl_fdScheme_sub_init_le hF_cd.continuous hM hg_lip hKg n_hat y_hat
    have hdg : g x_hat - g y_hat ≤ (Kg : ℝ) * ‖x_hat - y_hat‖ := by
      have hd := hg_lip.dist_le_mul x_hat y_hat
      rw [Real.dist_eq, dist_eq_norm] at hd
      exact (le_abs_self _).trans hd
    have hnt : (n_hat : ℝ) * dt ≤ C_t * γ := by
      simpa [abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n_hat) hdt.le)] using hts_bound
    have huv_le : u 0 x_hat - fdScheme F g h dt n_hat y_hat ≤ C_sup * γ := by
      rw [hu_zero]
      have h1 : g x_hat - fdScheme F g h dt n_hat y_hat ≤
          (Kg : ℝ) * ‖x_hat - y_hat‖ + (n_hat : ℝ) * dt * M_F := by
        linarith only [(abs_le.mp hgv).1, hdg]
      have h2 : (Kg : ℝ) * ‖x_hat - y_hat‖ ≤ ((Kg : ℝ) * C_x) * γ :=
        (mul_le_mul_of_nonneg_left hxy_bound Kg.coe_nonneg).trans_eq (by ring)
      have h3 : (n_hat : ℝ) * dt * M_F ≤ (M_F * C_t) * γ :=
        (mul_le_mul_of_nonneg_right hnt hMF_nn).trans_eq (by ring)
      have h4 : (Kg : ℝ) * C_x + M_F * C_t ≤ C_sup := by
        have heq : C_sup = (Kg : ℝ) * C_x + M_F * C_t + M_H * C_t + (M_H + M_F) * T + 1 := by
          dsimp only [C_sup]; ring
        linarith only [heq, hMH_Ct_nn, hMHT_nn]
      have h5 : ((Kg : ℝ) * C_x) * γ + (M_F * C_t) * γ ≤ C_sup * γ :=
        (add_mul ((Kg : ℝ) * C_x) (M_F * C_t) γ).symm.trans_le
          (mul_le_mul_of_nonneg_right h4 hγ_pos.le)
      linarith only [h1, h2, h3, h5]
    linarith only [hδ_gap, hΦ_ge0, hΦ_le_uv, huv_le]
  have hn_pos : 1 ≤ n_hat := by
    by_contra! hn0
    have hn0' : n_hat = 0 := by omega
    subst hn0'
    have hdu := hu_tlip t_hat ht_icc 0 ⟨le_rfl, hT.le⟩ x_hat
    rw [sub_zero, abs_of_nonneg ht_pos.le, hu_zero] at hdu
    have hdg : g x_hat - g y_hat ≤ (Kg : ℝ) * ‖x_hat - y_hat‖ := by
      have hd := hg_lip.dist_le_mul x_hat y_hat
      rw [Real.dist_eq, dist_eq_norm] at hd
      exact (le_abs_self _).trans hd
    have htt : t_hat ≤ C_t * γ := by
      simpa [Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg ht_pos.le] using hts_bound
    have huv_le : u t_hat x_hat - fdScheme F g h dt 0 y_hat ≤ C_sup * γ := by
      rw [fdScheme_zero]
      have h1 : u t_hat x_hat - g y_hat ≤ M_H * t_hat + (Kg : ℝ) * ‖x_hat - y_hat‖ := by
        linarith only [(abs_le.mp hdu).2, hdg]
      have h2 : (Kg : ℝ) * ‖x_hat - y_hat‖ ≤ ((Kg : ℝ) * C_x) * γ :=
        (mul_le_mul_of_nonneg_left hxy_bound Kg.coe_nonneg).trans_eq (by ring)
      have h3 : M_H * t_hat ≤ (M_H * C_t) * γ :=
        (mul_le_mul_of_nonneg_left htt hMH_nn).trans_eq (by ring)
      have h4 : (Kg : ℝ) * C_x + M_H * C_t ≤ C_sup := by
        have heq : C_sup = (Kg : ℝ) * C_x + M_H * C_t + M_F * C_t + (M_H + M_F) * T + 1 := by
          dsimp only [C_sup]; ring
        linarith only [heq, hMF_Ct_nn, hMHT_nn]
      have h5 : ((Kg : ℝ) * C_x) * γ + (M_H * C_t) * γ ≤ C_sup * γ :=
        (add_mul ((Kg : ℝ) * C_x) (M_H * C_t) γ).symm.trans_le
          (mul_le_mul_of_nonneg_right h4 hγ_pos.le)
      linarith only [h1, h2, h3, h5]
    linarith only [hδ_gap, hΦ_ge0, hΦ_le_uv, huv_le]
  let c₀_u : ℝ := u t_hat x_hat - (1 / (2 * γ)) * ‖x_hat - y_hat‖ ^ 2 -
    (1 / (2 * γ)) * (t_hat - (n_hat : ℝ) * dt) ^ 2 - σ / (T - t_hat) - η * ‖x_hat‖ ^ 2
  let φ_u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    c₀_u + (1 / (2 * γ)) * ‖x - y_hat‖ ^ 2 + (1 / (2 * γ)) * (t - (n_hat : ℝ) * dt) ^ 2 +
      lam_g * (t - t_hat) + σ / (T - t) + η * ‖x‖ ^ 2
  obtain ⟨hφu_cd, hφu_dt, hφu_grad⟩ :=
    cl_test_upper_derivs γ σ T t_hat ((n_hat : ℝ) * dt) η x_hat y_hat lam_g c₀_u
      (ht_lt_T'.trans hT'_lt_T)
  have hφu_touch : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ u φ_u t_hat x_hat := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨⟨ht_pos, ht_lt_T'.trans hT'_lt_T⟩, Set.mem_univ _, ?_, ?_⟩
    · dsimp only [φ_u, c₀_u]; ring
    · have hopen_mem : Set.Ioo 0 T' ×ˢ ball (0 : EuclideanSpace ℝ (Fin d)) R_sp ∈
          𝓝[Set.Ioo 0 T ×ˢ Set.univ] (t_hat, x_hat) :=
        nhdsWithin_le_nhds ((isOpen_Ioo.prod isOpen_ball).mem_nhds
          ⟨⟨ht_pos, ht_lt_T'⟩, mem_ball_zero_iff.mpr (by linarith only [hx_lt_R, hh])⟩)
      filter_upwards [hopen_mem] with q hq
      have hq_mem : (q, (n_hat, y_hat)) ∈ Kdom :=
        ⟨⟨Set.Ioo_subset_Icc_self hq.1, ball_subset_closedBall hq.2⟩,
         ⟨hhat_mem.2.1, hhat_mem.2.2⟩⟩
      have hle := hmax_le (q, (n_hat, y_hat)) hq_mem
      have hrew : u q.1 q.2 - φ_u q.1 q.2 - (u t_hat x_hat - φ_u t_hat x_hat) =
          Φ (q, (n_hat, y_hat)) - Φ ((t_hat, x_hat), (n_hat, y_hat)) := by
        dsimp only [Φ, clPhi, φ_u, c₀_u]; ring
      have h0 : φ_u t_hat x_hat = u t_hat x_hat := by dsimp only [φ_u, c₀_u]; ring
      change u q.1 q.2 ≤ φ_u q.1 q.2
      linarith only [hle, hrew, h0]
  have hvisc := (TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff.mp hu_sub) t_hat x_hat φ_u
    hφu_cd hφu_touch
  rw [hφu_dt, hφu_grad] at hvisc
  let p_u : EuclideanSpace ℝ (Fin d) := (1 / γ) • (x_hat - y_hat) + (2 * η) • x_hat
  have hvisc' : (t_hat - (n_hat : ℝ) * dt) / γ + lam_g + clampedHam R H p_u ≤ 0 := by
    have : 0 ≤ σ / (T - t_hat) ^ 2 := div_nonneg hσ_pos.le (sq_nonneg _)
    exact le_trans (by linarith only [this]) hvisc
  let c₀_w : ℝ := u t_hat x_hat -
    (1 / (2 * γ)) * (t_hat - ((n_hat - 1 : ℕ) : ℝ) * dt) ^ 2 -
    lam_g * (t_hat + ((n_hat - 1 : ℕ) : ℝ) * dt) - σ / (T - t_hat) - η * ‖x_hat‖ ^ 2 -
    Φ ((t_hat, x_hat), (n_hat, y_hat))
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    c₀_w - (1 / (2 * γ)) * ‖x_hat - y‖ ^ 2 - η * ‖y‖ ^ 2
  have hn_pred_lt : n_hat - 1 < N := by omega
  have hw_le (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ closedBall 0 R_sp) :
      w y ≤ fdScheme F g h dt (n_hat - 1) y := by
    have hcomp := hmax_le ((t_hat, x_hat), (n_hat - 1, y))
      ⟨hhat_mem.1, ⟨Finset.mem_range.mpr hn_pred_lt, hy⟩⟩
    have hdiff_w : w y - fdScheme F g h dt (n_hat - 1) y =
        Φ ((t_hat, x_hat), (n_hat - 1, y)) - Φ ((t_hat, x_hat), (n_hat, y_hat)) := by
      dsimp only [w, c₀_w, Φ, clPhi]; ring
    linarith only [hcomp, hdiff_w]
  have hy_mem : y_hat ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R_sp := hhat_mem.2.2
  have hy_plus (i : Fin d) :
      y_hat + h • EuclideanSpace.single i 1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R_sp := by
    rw [mem_closedBall_zero_iff]
    calc ‖y_hat + h • EuclideanSpace.single i 1‖
        ≤ ‖y_hat‖ + ‖h • EuclideanSpace.single i (1 : ℝ)‖ := norm_add_le _ _
      _ = ‖y_hat‖ + h := by simp [norm_smul, Real.norm_of_nonneg hh.le]
      _ ≤ R_sp := hy_lt_R.le
  have hy_minus (i : Fin d) :
      y_hat - h • EuclideanSpace.single i 1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R_sp := by
    rw [mem_closedBall_zero_iff]
    calc ‖y_hat - h • EuclideanSpace.single i 1‖
        ≤ ‖y_hat‖ + ‖h • EuclideanSpace.single i (1 : ℝ)‖ := norm_sub_le _ _
      _ = ‖y_hat‖ + h := by simp [norm_smul, Real.norm_of_nonneg hh.le]
      _ ≤ R_sp := hy_lt_R.le
  have hmono_w : fdStep (clampedNumHam R F) h dt w y_hat ≤
      fdScheme F g h dt n_hat y_hat := by
    have hstep := clampedNumHam_fdStep_mono hF_cd hM (hw_le y_hat hy_mem)
      (fun i ↦ hw_le _ (hy_plus i)) (fun i ↦ hw_le _ (hy_minus i))
    have hcl_eq : fdScheme F g h dt n_hat y_hat =
        fdStep (clampedNumHam R F) h dt (fdScheme F g h dt (n_hat - 1)) y_hat := by
      conv_lhs => rw [← fdScheme_clampedNumHam_eq hM hg_lip hKg n_hat,
        ← Nat.sub_add_cancel hn_pos, fdScheme_succ]
      rw [fdScheme_clampedNumHam_eq hM hg_lip hKg (n_hat - 1)]
    rwa [← hcl_eq] at hstep
  have hv_w : fdScheme F g h dt n_hat y_hat - w y_hat =
      (dt / γ) * (t_hat - (n_hat : ℝ) * dt) + dt ^ 2 / (2 * γ) - lam_g * dt := by
    have hcast : ((n_hat - 1 : ℕ) : ℝ) * dt = (n_hat : ℝ) * dt - dt := by
      rw [Nat.cast_sub hn_pos, Nat.cast_one]; ring
    dsimp only [w, c₀_w, Φ, clPhi]
    rw [hcast]
    field_simp [hγ_pos.ne']; ring
  have hlam_eq : 2 * lam_g = (4 * (d : ℝ) * numHamPartialSupNorm R F + 2) * γ := by
    dsimp [lam_g, lam, L_F]; ring
  exact cl_interior_contradiction hF_cd hcons hR hh hdt hγ_pos hη_pos.le hh_div hdt_div
    h2η_x h2η_y hη_h hlam_eq hvisc' hmono_w hv_w

private lemma crandall_lions_lower_lt
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {Kg : ℝ≥0} {R T h dt : ℝ} {N : ℕ}
    (hH : Continuous H) (hF_cd : ContDiff ℝ 1 F) (hcons : ∀ p, F (-p, p) = H p)
    (hg_per : Dynamics.IsLatticePeriodic g) (hg_lip : LipschitzWith Kg g) (hKg : (Kg : ℝ) ≤ R)
    (hT : 0 < T) (hM : IsMonotoneFDScheme R h dt F) (hNT : (N : ℝ) * dt = T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, Dynamics.IsLatticePeriodic (u t))
    (hu_zero : ∀ x, u 0 x = g x)
    (hu_sup : TauCeti.PDE.IsEvolutiveHJSupersolutionOn (fun _ p ↦ clampedHam R H p)
      (Set.Ioo 0 T) Set.univ u)
    (hu_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith Kg (u t))
    (hu_tlip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x,
      |u t x - u s x| ≤
        sSup ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg) * |t - s|)
    {m : ℕ} (hm : m < N) (x₀ : EuclideanSpace ℝ (Fin d)) :
    fdScheme F g h dt m x₀ - u ((m : ℝ) * dt) x₀ ≤
      clRateConst d Kg R T H F * Real.sqrt (h + dt) := by
  let Hn : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ -H (-p)
  let Fn : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun pq ↦ -F (-pq.1, -pq.2)
  let gn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -g x
  let un : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ -u t x
  have hHn_cont : Continuous Hn := (hH.comp continuous_neg).neg
  have hFn_cd : ContDiff ℝ 1 Fn :=
    (hF_cd.comp (contDiff_fst.neg.prodMk contDiff_snd.neg)).neg
  have hcons_n (p : EuclideanSpace ℝ (Fin d)) : Fn (-p, p) = Hn p := by
    simp only [Fn, Hn, neg_neg]
    exact congrArg Neg.neg (by simpa only [neg_neg] using hcons (-p))
  have hgn_per : Dynamics.IsLatticePeriodic gn := fun x k ↦ by dsimp [gn]; rw [hg_per x k]
  have hgn_lip : LipschitzWith Kg gn :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [gn, Real.dist_eq, neg_sub_neg, abs_sub_comm] using hg_lip.dist_le_mul x y
  have hMn : IsMonotoneFDScheme R h dt Fn := by
    rw [isMonotoneFDScheme_def]
    refine ⟨hM.R_pos, hM.h_pos, hM.dt_pos,
      fun v₀ w₀ vPlus vMinus wPlus wMinus hvp hvq hwp hwq h0 hPlus hMinus ↦ ?_⟩
    have hm_ineq := (Eq.mp (isMonotoneFDScheme_def R h dt F) hM).2.2.2 (-w₀) (-v₀)
      (fun i ↦ -wPlus i) (fun i ↦ -wMinus i) (fun i ↦ -vPlus i) (fun i ↦ -vMinus i)
      (fun i ↦ by
        rw [show -(-wPlus i - -w₀) / h = -(-(wPlus i - w₀) / h) by ring, abs_neg]; exact hwp i)
      (fun i ↦ by
        rw [show (-w₀ - -wMinus i) / h = -((w₀ - wMinus i) / h) by ring, abs_neg]; exact hwq i)
      (fun i ↦ by
        rw [show -(-vPlus i - -v₀) / h = -(-(vPlus i - v₀) / h) by ring, abs_neg]; exact hvp i)
      (fun i ↦ by
        rw [show (-v₀ - -vMinus i) / h = -((v₀ - vMinus i) / h) by ring, abs_neg]; exact hvq i)
      (neg_le_neg h0) (fun i ↦ neg_le_neg (hPlus i)) (fun i ↦ neg_le_neg (hMinus i))
    have heq_v1 : WithLp.toLp 2 (fun i ↦ -(-vPlus i - -v₀) / h) =
        -WithLp.toLp 2 (fun i ↦ -(vPlus i - v₀) / h) := by
      ext i; simp only [PiLp.neg_apply]; ring
    have heq_v2 : WithLp.toLp 2 (fun i ↦ (-v₀ - -vMinus i) / h) =
        -WithLp.toLp 2 (fun i ↦ (v₀ - vMinus i) / h) := by
      ext i; simp only [PiLp.neg_apply]; ring
    have heq_w1 : WithLp.toLp 2 (fun i ↦ -(-wPlus i - -w₀) / h) =
        -WithLp.toLp 2 (fun i ↦ -(wPlus i - w₀) / h) := by
      ext i; simp only [PiLp.neg_apply]; ring
    have heq_w2 : WithLp.toLp 2 (fun i ↦ (-w₀ - -wMinus i) / h) =
        -WithLp.toLp 2 (fun i ↦ (w₀ - wMinus i) / h) := by
      ext i; simp only [PiLp.neg_apply]; ring
    rw [heq_v1, heq_v2, heq_w1, heq_w2] at hm_ineq
    simp only [Fn, mul_neg, sub_neg_eq_add]
    linarith
  have hun_cont : ContinuousOn (Function.uncurry un) (Set.Icc 0 T ×ˢ Set.univ) := by
    change ContinuousOn (fun q ↦ -Function.uncurry u q) (Set.Icc 0 T ×ˢ Set.univ)
    exact hu_cont.neg
  have hun_per : ∀ t ∈ Set.Icc 0 T, Dynamics.IsLatticePeriodic (un t) :=
    fun t ht x k ↦ by dsimp [un]; rw [hu_per t ht x k]
  have hun_zero : ∀ x, un 0 x = gn x := fun x ↦ by dsimp [un, gn]; rw [hu_zero x]
  have hun_sub : TauCeti.PDE.IsEvolutiveHJSubsolutionOn (fun _ p ↦ clampedHam R Hn p)
      (Set.Ioo 0 T) Set.univ un := by
    rw [TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff_neg] at hu_sup
    refine hu_sup.congr (fun _ p _ ↦ ?_) (fun _ _ _ _ ↦ rfl)
    dsimp only [clampedHam, Hn]
    rw [clampVec_neg hM.R_pos.le]
  have hun_lip : ∀ t ∈ Set.Icc 0 T, LipschitzWith Kg (un t) := fun t ht ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [un, Real.dist_eq, neg_sub_neg, abs_sub_comm] using (hu_lip t ht).dist_le_mul x y
  have hMH_eq : sSup ((fun p ↦ |Hn p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg) =
      sSup ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg) := by
    congr 1; ext r; constructor <;> rintro ⟨p, hp, rfl⟩ <;>
      refine ⟨-p, ?_, by simp [Hn]⟩ <;> simpa [mem_closedBall_zero_iff, norm_neg] using hp
  have hun_tlip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x,
      |un t x - un s x| ≤
        sSup ((fun p ↦ |Hn p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg) * |t - s| :=
    fun t ht s hs x ↦ by
      have h1 := hu_tlip t ht s hs x
      dsimp only [un]
      rw [hMH_eq, show -u t x - -u s x = -(u t x - u s x) by ring, abs_neg]
      exact h1
  have hMF_eq : numHamSupNorm Kg Fn = numHamSupNorm Kg F := by
    rw [numHamSupNorm_def, numHamSupNorm_def]
    congr 1; ext r; constructor <;> rintro ⟨pq, hpq, rfl⟩
    · refine ⟨(-pq.1, -pq.2), mem_numHamBox_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩, by simp [Fn]⟩
      · simpa only [PiLp.neg_apply, abs_neg] using (mem_numHamBox_iff.mp hpq).1 i
      · simpa only [PiLp.neg_apply, abs_neg] using (mem_numHamBox_iff.mp hpq).2 i
    · refine ⟨(-pq.1, -pq.2), mem_numHamBox_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩, by simp [Fn]⟩
      · simpa only [PiLp.neg_apply, abs_neg] using (mem_numHamBox_iff.mp hpq).1 i
      · simpa only [PiLp.neg_apply, abs_neg] using (mem_numHamBox_iff.mp hpq).2 i
  have hLF_eq : numHamPartialSupNorm R Fn = numHamPartialSupNorm R F := by
    have hneg_der (pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
        (∀ i : Fin d, numHamPartialP i Fn pq = numHamPartialP i F (-pq.1, -pq.2)) ∧
        (∀ i : Fin d, numHamPartialQ i Fn pq = numHamPartialQ i F (-pq.1, -pq.2)) := by
      have hfd : HasFDerivAt Fn
          ((fderiv ℝ F (-pq.1, -pq.2)).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
          pq := by
        have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (-w.1, -w.2)) (-ContinuousLinearMap.id ℝ _) pq :=
          ((-(ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin d)))).prod
            (-(ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin d))))).hasFDerivAt.congr_fderiv
            (ContinuousLinearMap.ext fun v ↦ by ext <;> simp)
        have hF_fd : HasFDerivAt F (fderiv ℝ F (-pq.1, -pq.2)) (-pq.1, -pq.2) :=
          (hF_cd.differentiable one_ne_zero _).hasFDerivAt
        have hcomp := (hF_fd.comp pq hlin).neg
        refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp
      have hfd_eq : fderiv ℝ Fn pq = fderiv ℝ F (-pq.1, -pq.2) := by
        rw [hfd.fderiv, ContinuousLinearMap.comp_id]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [numHamPartialP_def, numHamPartialP_def, hfd_eq]
      · rw [numHamPartialQ_def, numHamPartialQ_def, hfd_eq]
    rw [numHamPartialSupNorm_def, numHamPartialSupNorm_def]
    congr 1; ext r; constructor <;> rintro ⟨pq, hpq, rfl⟩
    · refine ⟨(-pq.1, -pq.2), mem_numHamBox_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
      · simpa only [PiLp.neg_apply, abs_neg] using (mem_numHamBox_iff.mp hpq).1 i
      · simpa only [PiLp.neg_apply, abs_neg] using (mem_numHamBox_iff.mp hpq).2 i
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [(hneg_der pq).1 i, (hneg_der pq).2 i]
    · refine ⟨(-pq.1, -pq.2), mem_numHamBox_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
      · simpa only [PiLp.neg_apply, abs_neg] using (mem_numHamBox_iff.mp hpq).1 i
      · simpa only [PiLp.neg_apply, abs_neg] using (mem_numHamBox_iff.mp hpq).2 i
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hp1 := (hneg_der (-pq.1, -pq.2)).1 i
        have hq1 := (hneg_der (-pq.1, -pq.2)).2 i
        simp only [neg_neg] at hp1 hq1
        rw [hp1, hq1]
  have hscheme_neg : ∀ n x, fdScheme Fn gn h dt n x = -fdScheme F g h dt n x := by
    intro n
    induction n with
    | zero => intro x; simp [gn]
    | succ n ih =>
      intro x
      rw [fdScheme_succ_apply, fdScheme_succ_apply]
      have hfd : fwdDiffVec h (fdScheme Fn gn h dt n) x =
          -fwdDiffVec h (fdScheme F g h dt n) x := by
        ext i; simp only [fwdDiffVec_apply, Dynamics.coordFwdDiff_apply, PiLp.neg_apply, ih]; ring
      have hbd : bwdDiffVec h (fdScheme Fn gn h dt n) x =
          -bwdDiffVec h (fdScheme F g h dt n) x := by
        ext i; simp only [bwdDiffVec_apply, Dynamics.coordBwdDiff_apply, PiLp.neg_apply, ih]; ring
      rw [hfd, hbd, neg_neg, ih x]
      simp only [Fn, neg_neg]
      ring
  have hcore := crandall_lions_core_lt hHn_cont hFn_cd hcons_n hgn_per hgn_lip hKg hT hMn hNT
    hun_cont hun_per hun_zero hun_sub hun_lip hun_tlip hm x₀
  dsimp only [clRateConst] at hcore ⊢
  rw [hMH_eq, hMF_eq, hLF_eq, hscheme_neg m x₀] at hcore
  simpa only [un, sub_neg_eq_add, add_comm (-u ((m : ℝ) * dt) x₀), ← sub_eq_add_neg] using hcore

/-- **Remark 2.4 (`\label{thm:Linfty_estimate}`, lines 359–369): Convexity-Free Crandall–Lions
$L^\infty$ Convergence Rate `O((h + dt)^{1/2})`**.
For any continuous `H`, `C¹` numerical Hamiltonian `F` consistent with `H` (`∀ p, F (-p, p) = H p`),
periodic `Kg`-Lipschitz initial datum `g`, `(Kg : ℝ) ≤ R`, and `0 < T`, there exists `C > 0`
depending only on `T, d, H, F, Kg, R` — strictly independent of `h, dt, N` — such that for any
monotone scheme `(F3)` (`IsMonotoneFDScheme R h dt F`) with `N * dt = T` and any periodic
forward Hamilton–Jacobi viscosity solution `u` on `[0, T]`,
`|fdScheme F g h dt n x - u (n * dt) x| ≤ C * Real.sqrt (h + dt)` for all `n ≤ N` and `x`. -/
theorem thm_Linfty_estimate_monotone {d : ℕ} {Kg : ℝ≥0} {R T : ℝ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : Continuous H) (hF_cd : ContDiff ℝ 1 F) (hcons : ∀ p, F (-p, p) = H p)
    (hg_per : Dynamics.IsLatticePeriodic g) (hg_lip : LipschitzWith Kg g) (hKg : (Kg : ℝ) ≤ R)
    (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {h dt : ℝ} {N : ℕ}, (N : ℝ) * dt = T → IsMonotoneFDScheme R h dt F →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsForwardHJViscositySolution H g T u →
          ∀ n : ℕ, n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
            |fdScheme F g h dt n x - u ((n : ℝ) * dt) x| ≤ C * Real.sqrt (h + dt) := by
  let M_H := sSup ((fun p ↦ |H p|) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) Kg)
  let M_F := numHamSupNorm Kg F
  let C₀ := clRateConst d Kg R T H F
  obtain ⟨hLF_nn, hMH_nn, hMF_nn⟩ := cl_rate_constants_nonneg (Kg := Kg) (R := R) hH hF_cd
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀, clRateConst]
    have hlam : 0 ≤ 2 * (d : ℝ) * numHamPartialSupNorm R F + 1 := by positivity
    have hCx : 0 ≤ 2 * (Kg : ℝ) + 1 := by positivity
    have hCt : 0 ≤ 2 * M_H + M_F + 1 := by positivity
    positivity
  refine ⟨C₀ + M_H + M_F, by positivity, fun {h dt N} hNT hM u hu n hn x ↦ ?_⟩
  have hh := hM.h_pos; have hdt := hM.dt_pos
  have hγ_pos : 0 < Real.sqrt (h + dt) := Real.sqrt_pos.mpr (add_pos hh hdt)
  obtain ⟨_, hu_lip, hu_tlip⟩ := viscosity_lipschitz_regularity hH hg_per hg_lip hT hu
  rcases isForwardHJViscositySolution_iff.mp hu with ⟨hu_cont, hu_per, hu_zero, hu_sol⟩
  have hu_cl := isEvolutiveHJSolutionOn_clampedHam hKg hu_lip hu_sol
  rcases TauCeti.PDE.isEvolutiveHJSolutionOn_iff.mp hu_cl with ⟨hu_sub, hu_sup⟩
  have hbound_lt {m : ℕ} (hm : m < N) :
      |fdScheme F g h dt m x - u ((m : ℝ) * dt) x| ≤ C₀ * Real.sqrt (h + dt) := by
    have hup := crandall_lions_core_lt hH hF_cd hcons hg_per hg_lip hKg hT hM hNT
      hu_cont hu_per hu_zero hu_sub hu_lip hu_tlip hm x
    have hlo := crandall_lions_lower_lt hH hF_cd hcons hg_per hg_lip hKg hT hM hNT
      hu_cont hu_per hu_zero hu_sup hu_lip hu_tlip hm x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases lt_or_eq_of_le hn with hm | h_eq
  · exact (hbound_lt hm).trans (mul_le_mul_of_nonneg_right (by linarith) hγ_pos.le)
  subst n
  have hN_pos : 1 ≤ N := by
    by_contra! hN0
    have hN0' : N = 0 := by omega
    rw [hN0', Nat.cast_zero, zero_mul] at hNT
    linarith
  have hpred_lt : N - 1 < N := by omega
  have hpred := hbound_lt hpred_lt
  have hstep := abs_fdScheme_succ_sub_le hF_cd.continuous hM hg_lip hKg (N - 1) x
  rw [Nat.sub_add_cancel hN_pos] at hstep
  have hpred_T : ((N - 1 : ℕ) : ℝ) * dt ∈ Set.Icc 0 T := by
    have hle : ((N - 1 : ℕ) : ℝ) * dt ≤ (N : ℝ) * dt :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1)) hdt.le
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hdt.le, hle.trans_eq hNT⟩
  have hN_T : (N : ℝ) * dt ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hdt.le, hNT.le⟩
  have hut := hu_tlip ((N : ℝ) * dt) hN_T (((N - 1 : ℕ) : ℝ) * dt) hpred_T x
  have hdiff_t : (N : ℝ) * dt - ((N - 1 : ℕ) : ℝ) * dt = dt := by
    rw [Nat.cast_sub hN_pos, Nat.cast_one]; ring
  rw [hdiff_t, abs_of_pos hdt] at hut
  have htri : |fdScheme F g h dt N x - u ((N : ℝ) * dt) x| ≤
      |fdScheme F g h dt N x - fdScheme F g h dt (N - 1) x| +
      |fdScheme F g h dt (N - 1) x - u (((N - 1 : ℕ) : ℝ) * dt) x| +
      |u (((N - 1 : ℕ) : ℝ) * dt) x - u ((N : ℝ) * dt) x| := by
    have h1 := abs_sub_le (fdScheme F g h dt N x) (fdScheme F g h dt (N - 1) x)
      (u (((N - 1 : ℕ) : ℝ) * dt) x)
    have h2 := abs_sub_le (fdScheme F g h dt N x) (u (((N - 1 : ℕ) : ℝ) * dt) x)
      (u ((N : ℝ) * dt) x)
    linarith
  have hut' : |u (((N - 1 : ℕ) : ℝ) * dt) x - u ((N : ℝ) * dt) x| ≤ M_H * dt := by
    rwa [abs_sub_comm]
  by_cases h1 : dt ≤ 1
  · have hdt_le_sqrt : dt ≤ Real.sqrt (h + dt) := Real.le_sqrt_of_sq_le (by nlinarith)
    calc |fdScheme F g h dt N x - u ((N : ℝ) * dt) x|
        ≤ M_F * dt + C₀ * Real.sqrt (h + dt) + M_H * dt := by linarith
      _ = C₀ * Real.sqrt (h + dt) + (M_H + M_F) * dt := by ring
      _ ≤ C₀ * Real.sqrt (h + dt) + (M_H + M_F) * Real.sqrt (h + dt) := by gcongr
      _ = (C₀ + M_H + M_F) * Real.sqrt (h + dt) := by ring
  · push Not at h1
    have h_init : |fdScheme F g h dt N x - g x| ≤ T * M_F := by
      have h0 := cl_fdScheme_sub_init_le hF_cd.continuous hM hg_lip hKg N x
      rwa [hNT] at h0
    have h_u : |u ((N : ℝ) * dt) x - g x| ≤ M_H * T := by
      have h0 := hu_tlip ((N : ℝ) * dt) hN_T 0 ⟨le_rfl, hT.le⟩ x
      rw [sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hdt.le), hu_zero] at h0
      exact h0.trans_eq (by rw [hNT])
    have htri0 : |fdScheme F g h dt N x - u ((N : ℝ) * dt) x| ≤
        |fdScheme F g h dt N x - g x| + |u ((N : ℝ) * dt) x - g x| := by
      have h1' := abs_sub_le (fdScheme F g h dt N x) (g x) (u ((N : ℝ) * dt) x)
      rwa [abs_sub_comm (g x)] at h1'
    have h1' : (M_H + M_F) * T ≤ C₀ := by
      dsimp only [C₀, clRateConst]
      have p1 : 0 ≤ 2 * (2 * (d : ℝ) * numHamPartialSupNorm R F + 1) * T := by positivity
      have p2 : 0 ≤ (Kg : ℝ) * (2 * (Kg : ℝ) + 1) := by positivity
      have p3 : 0 ≤ (M_H + M_F) * (2 * M_H + M_F + 1) := by positivity
      linarith only [p1, p2, p3]
    have hγ_ge1 : 1 ≤ Real.sqrt (h + dt) :=
      Real.le_sqrt_of_sq_le (by linarith only [hh, h1])
    calc |fdScheme F g h dt N x - u ((N : ℝ) * dt) x|
        ≤ (M_H + M_F) * T := by linarith
      _ ≤ C₀ * 1 := by linarith
      _ ≤ C₀ * Real.sqrt (h + dt) := by gcongr
      _ ≤ (C₀ + M_H + M_F) * Real.sqrt (h + dt) :=
        mul_le_mul_of_nonneg_right (by linarith) hγ_pos.le

/-- **Theorem 2.3 (`\label{thm:Linfty_estimate}`, lines 359–366): Crandall–Lions $L^\infty$
Convergence Rate `O((h + dt)^{1/2})`**.
Under `(H1)`–`(H2)`, `(G1)`, and `(F1)`–`(F2)`, there exists `C > 0` independent of `(h, dt)` and
`N` such that for every monotone scheme `(F3)` (`IsMonotoneFDScheme R h dt F`) with `N * dt = T`
and every periodic forward Hamilton–Jacobi viscosity solution `u` on `[0, T]`,
`|fdScheme F g h dt n x - u (n * dt) x| ≤ C * Real.sqrt (h + dt)` for all `n ≤ N` and `x`. -/
theorem thm_Linfty_estimate {d : ℕ} {Kg Cg : ℝ≥0} {R T : ℝ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {h dt : ℝ} {N : ℕ}, (N : ℝ) * dt = T → IsMonotoneFDScheme R h dt F →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsForwardHJViscositySolution H g T u →
          ∀ n : ℕ, n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
            |fdScheme F g h dt n x - u ((n : ℝ) * dt) x| ≤ C * Real.sqrt (h + dt) :=
  thm_Linfty_estimate_monotone hH.continuous hF.contDiff_one hF.consistent
    hg.isLatticePeriodic hg.lipschitzWith hKg hT

/-- `eLpNorm ... ⊤` version of Theorem 2.3 on `fundamentalCube d`:
`‖u_n^ε - u(·, n * dt)‖_{L^\infty(\mathbb{T}^d)} ≤ C * Real.sqrt (h + dt)` uniformly for
`n ≤ N`, matching `\eqref{stima_Linfty_d}`. -/
theorem thm_Linfty_estimate_eLpNorm {d : ℕ} {Kg Cg : ℝ≥0} {R T : ℝ}
    {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPaperHamiltonian H) (hg : IsPaperInitialDatum Kg Cg g)
    (hF : IsNumericalHamiltonian H F) (hKg : (Kg : ℝ) ≤ R) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {h dt : ℝ} {N : ℕ}, (N : ℝ) * dt = T → IsMonotoneFDScheme R h dt F →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsForwardHJViscositySolution H g T u →
          ∀ n : ℕ, n ≤ N →
            eLpNorm (fun x ↦ fdScheme F g h dt n x - u ((n : ℝ) * dt) x) ⊤
                (volume.restrict (Dynamics.fundamentalCube d)) ≤
              ENNReal.ofReal (C * Real.sqrt (h + dt)) := by
  obtain ⟨C, hC_pos, hC⟩ := thm_Linfty_estimate hH hg hF hKg hT
  refine ⟨C, hC_pos, fun {h dt N} hNT hM u hu n hn ↦ ?_⟩
  have hdt := hM.dt_pos
  have hn_mem : (n : ℝ) * dt ∈ Set.Icc 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg n) hdt.le, ?_⟩
    rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le
  have hper : Dynamics.IsLatticePeriodic (fun x ↦ fdScheme F g h dt n x - u ((n : ℝ) * dt) x) :=
    fun x k ↦ by
      dsimp only
      rw [isLatticePeriodic_fdScheme F hg.isLatticePeriodic h dt n x k,
        (isForwardHJViscositySolution_iff.mp hu).2.1 ((n : ℝ) * dt) hn_mem x k]
  have hcont_u : Continuous (u ((n : ℝ) * dt)) := by
    have hcont := (isForwardHJViscositySolution_iff.mp hu).1
    exact hcont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hn_mem, trivial⟩
  have hcont : Continuous (fun x ↦ fdScheme F g h dt n x - u ((n : ℝ) * dt) x) :=
    (lipschitzWith_fdScheme hM hg.lipschitzWith hKg n).continuous.sub hcont_u
  rw [eLpNorm_top_fundamentalCube_eq_ofReal_sSup hper hcont]
  refine ENNReal.ofReal_le_ofReal (csSup_le ⟨_, 0, rfl⟩ ?_)
  rintro _ ⟨x, rfl⟩
  exact hC hNT hM u hu n hn x

end CrandallLionsRate

end Papers.arxiv_2512_24051
