module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.Stability
public import Papers.arxiv_2506_20308.GalerkinWeakForm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Global Convergence and Joint Non-Vacuity for the Deep RDM (`arXiv:2506.20308v2`)

This module formalizes Appendix A.3 (`Theorem 4`, `thm_convergence`) of `arXiv:2506.20308v2` under
standard Lean axioms: the exact-solution RDM loss bound (Eq. (156)), the full first-order
mean-square global convergence theorem (Eq. (151)), the terminal-enforced architecture
corollary eliminating `\mathbb{M}_N^2[v - \hat{v}]`, and a concrete non-degenerate intended-domain
joint non-vacuity theorem instantiating `IsQuasilinearPDESolution`, `PolyGrowthAssumptions`,
`LipschitzNonlinearAssumptions`, and `EulerMaruyamaMomentAssumptions` simultaneously with a
non-constant affine-transport PDE solution and Gaussian Euler-Maruyama path densities.

## Main declarations

- `Papers.arxiv_2506_20308.discreteRdmLoss_exact_le`: consistency bound
  `L_{\mathrm{rdm}, \pi}(v) ≤ 2 C_{\mathrm{loc}}^2 (1 + C_{\mathrm{EM}}) T h^2`
  (Eq. (156)).
- `Papers.arxiv_2506_20308.convergence_moment_bound`,
  `Papers.arxiv_2506_20308.convergence_moment_bound_of_pos`: `Theorem 4` (`thm_convergence`,
  Eq. (151)), in multiplicative linear-PDE-safe and `min 1 (...)⁻¹` forms.
- `Papers.arxiv_2506_20308.convergence_moment_bound_terminalEnforced`: terminal-enforced
  corollary for `terminalEnforcedApprox` where `\mathbb{M}_N^2[v - \hat{v}] = 0`.
- `Papers.arxiv_2506_20308.joint_nonvacuity_gaussian_pde_convergence`,
  `Papers.arxiv_2506_20308.joint_nonvacuity_semilinear_pde_convergence`: concrete non-degenerate
  `d = 1, q = 1` joint witnesses with linear affine-transport PDE (`N = 2, Cf = 0`) and semilinear
  PDE (`N = 12, Cf = 1 > 0`), driven by i.i.d. `N(0, 1)` Gaussian Euler-Maruyama steps.

## Source correspondence

- Theorem 4 (`thm_convergence`), equations `(eq_converge2)`–`(eq_C1C2)`
  (`manuscript_r1.tex:1979-2031`).
- Terminal-enforcing network discussion (`manuscript_r1.tex:2036-2039`).

## Formalization Notes

In `manuscript_r1.tex:1985`, the step-size bound `0 < h ≤ min{1, (24 C_{\mathrm{nl}}^2 +
12 C_f^2)^{-1}}` would collapse to `h ≤ 0` under Lean's `0⁻¹ = 0` when `C_{\mathrm{nl}} = C_f = 0`;
`convergence_moment_bound` uses the equivalent multiplicative guard `(24 C_{\mathrm{nl}}^2 +
12 C_f^2) h ≤ 1` (`h ≤ 1`), and `convergence_moment_bound_of_pos` states the `min 1 (...)⁻¹` form
when `0 < 24 C_{\mathrm{nl}}^2 + 12 C_f^2`.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius NNReal

/-! ### Measurability, Exact-Solution Loss, and Global Convergence (`Theorem 4`) -/

section GlobalConvHelpers

private lemma measurable_toEuclideanLin_conv {α : Type*} [MeasurableSpace α] {d q : ℕ}
    {A : α → Matrix (Fin d) (Fin q) ℝ} {z : α → EuclideanSpace ℝ (Fin q)}
    (hA : ∀ i j, Measurable fun a ↦ A a i j) (hz : Measurable z) :
    Measurable fun a ↦ (A a).toEuclideanLin (z a) := by
  let ed := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm
  let eq := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin q ↦ ℝ
  have he : (fun a ↦ (A a).toEuclideanLin (z a)) =
      fun a ↦ ed fun i : Fin d ↦ ∑ j : Fin q, A a i j * (eq (z a)) j := by
    funext a
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).injective (funext fun i ↦ by
      simp [ed, eq])
  rw [he]
  exact ed.continuous.measurable.comp (measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      (hA i j).mul ((measurable_pi_apply j).comp (eq.continuous.measurable.comp hz)))

private lemma measurable_emStep_conv {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {N : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))} {barP CEM : ℝ}
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw barP CEM)
    (hvHat : Measurable (Function.uncurry vHat)) (h t : ℝ) :
    Measurable (Function.uncurry (emStep μ σ vHat h t)) := by
  have hpair : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      (t, p.1, vHat t p.1) :=
    measurable_const.prodMk (measurable_fst.prodMk
      (hvHat.comp (measurable_const.prodMk measurable_fst)))
  have hμ : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      h • μ t p.1 (vHat t p.1) := (hEM.measurable_μ.comp hpair).const_smul h
  have hσ : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      (σ t p.1 (vHat t p.1)).toEuclideanLin (Real.sqrt h • p.2) :=
    measurable_toEuclideanLin_conv (fun i j ↦ (hEM.measurable_σ i j).comp hpair)
      (measurable_snd.const_smul (Real.sqrt h))
  have heq : Function.uncurry (emStep μ σ vHat h t) = fun p ↦
      p.1 + (h • μ t p.1 (vHat t p.1) +
        (σ t p.1 (vHat t p.1)).toEuclideanLin (Real.sqrt h • p.2)) := by
    funext p; rw [Function.uncurry_apply_pair, emStep_apply, rdmShift_apply]
  rw [heq]
  exact measurable_fst.add (hμ.add hσ)

private lemma measurable_emPath_conv {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {N : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))} {barP CEM : ℝ}
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw barP CEM)
    (hvHat : Measurable (Function.uncurry vHat)) (n : ℕ) :
    Measurable (emPath μ σ vHat T N X₀ ξSeq n) := by
  induction n with
  | zero =>
    rw [show emPath μ σ vHat T N X₀ ξSeq 0 = X₀ from funext fun ω ↦ emPath_zero ..]
    exact hEM.measurable_X₀
  | succ k ih =>
    have hstep := measurable_emStep_conv hEM hvHat (T / (N : ℝ)) (timeGrid T N k)
    rw [show emPath μ σ vHat T N X₀ ξSeq (k + 1) = fun ω ↦
        emStep μ σ vHat (T / (N : ℝ)) (timeGrid T N k)
          (emPath μ σ vHat T N X₀ ξSeq k ω) (ξSeq (k + 1) ω) from
      funext fun ω ↦ emPath_succ ..]
    exact hstep.comp (ih.prodMk (hEM.measurable_ξSeq (k + 1)))

private lemma measurable_rdmResidual_pair_conv {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {N : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))} {barP CEM : ℝ}
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw barP CEM)
    {t h : ℝ} (hf : Measurable (Function.uncurry (f t)))
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw1 : Measurable (w t)) (hw2 : Measurable (w (t + h))) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      rdmResidual μ σ f h w t p.1 p.2 := by
  have hpair : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      (t, p.1, w t p.1) :=
    measurable_const.prodMk (measurable_fst.prodMk (hw1.comp measurable_fst))
  have hshift : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      p.1 + (h • μ t p.1 (w t p.1) +
        (σ t p.1 (w t p.1)).toEuclideanLin (Real.sqrt h • p.2)) :=
    measurable_fst.add (((hEM.measurable_μ.comp hpair).const_smul h).add
      (measurable_toEuclideanLin_conv (fun i j ↦ (hEM.measurable_σ i j).comp hpair)
        (measurable_snd.const_smul (Real.sqrt h))))
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) ↦
      rdmResidual μ σ f h w t p.1 p.2) = fun p ↦
        (w (t + h) (p.1 + (h • μ t p.1 (w t p.1) +
          (σ t p.1 (w t p.1)).toEuclideanLin (Real.sqrt h • p.2))) - w t p.1) / h -
          f t p.1 (w t p.1) := by ext p; simp [rdmResidual_apply, rdmShift_apply]
  rw [heq]
  exact (((hw2.comp hshift).sub (hw1.comp measurable_fst)).div_const h).sub
    (hf.comp (measurable_fst.prodMk (hw1.comp measurable_fst)))

private lemma expected_rdmResidual_exact_eq {Ωξ : Type*} [MeasurableSpace Ωξ] {d q : ℕ}
    {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hPDE : IsQuasilinearPDESolution μ σ f g T v)
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hhT : h ≤ T - t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ωξ, rdmResidual μ σ f h v t x (ξ ωξ) ∂Pξ =
      rdmOp Pξ ξ μ σ v h t x - quasilinearOp μ σ v t x := by
  have : IsProbabilityMeasure Pξ := hPoly.rdm_noise.isProb
  have hv_self := hPoly.integrable_shifted_v_self ht hh_pos hhT x
  have hsub : Integrable (fun ωξ ↦ v (t + h) (x + rdmShift μ σ v h t x (ξ ωξ)) - v t x) Pξ :=
    hv_self.sub (integrable_const _)
  have heq : (fun ωξ ↦ rdmResidual μ σ f h v t x (ξ ωξ)) =
      fun ωξ ↦ (v (t + h) (x + rdmShift μ σ v h t x (ξ ωξ)) - v t x) / h -
        f t x (v t x) := by
    ext ωξ; rw [rdmResidual_apply]
  rw [heq, integral_sub (hsub.div_const h) (integrable_const _), integral_div,
    integral_const, probReal_univ, one_smul, rdmOp_apply,
    hPDE.pde_eq t ⟨ht.1, ht.2.le⟩ x, div_eq_inv_mul, one_div]

private lemma sq_expected_rdmResidual_exact_le {Ωξ : Type*} [MeasurableSpace Ωξ] {d q : ℕ}
    (hd : 1 ≤ d) {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hPDE : IsQuasilinearPDESolution μ σ f g T v)
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh1 : h ≤ 1) (hhT : h ≤ T - t)
    (x : EuclideanSpace ℝ (Fin d)) :
    |∫ ωξ, rdmResidual μ σ f h v t x (ξ ωξ) ∂Pξ| ^ 2 ≤
      2 * (localTruncConst d q Pξ ξ Cg pv) ^ 2 * h ^ 2 *
        (1 + ‖x‖ ^ (2 * growthExponentBarP pv pμ pσ)) := by
  have h1 : |∫ ωξ, rdmResidual μ σ f h v t x (ξ ωξ) ∂Pξ| ≤
      localTruncConst d q Pξ ξ Cg pv * h * (1 + ‖x‖ ^ growthExponentBarP pv pμ pσ) := by
    rw [expected_rdmResidual_exact_eq hPDE hPoly ht hh_pos hhT x]
    exact rdmOp_sub_quasilinearOp_le_of_le hd hPoly ht hh_pos (le_min hh1 hhT) x
  have hsq : |∫ ωξ, rdmResidual μ σ f h v t x (ξ ωξ) ∂Pξ| ^ 2 ≤
      (localTruncConst d q Pξ ξ Cg pv * h * (1 + ‖x‖ ^ growthExponentBarP pv pμ pσ)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hpow : (‖x‖ ^ growthExponentBarP pv pμ pσ) ^ 2 =
      ‖x‖ ^ (2 * growthExponentBarP pv pμ pσ) := by
    rw [← Real.rpow_natCast (‖x‖ ^ growthExponentBarP pv pμ pσ) 2,
      ← Real.rpow_mul (norm_nonneg x)]
    congr 1; push_cast; ring
  have h2 : (1 + ‖x‖ ^ growthExponentBarP pv pμ pσ) ^ 2 ≤
      2 * (1 + ‖x‖ ^ (2 * growthExponentBarP pv pμ pσ)) := by
    nlinarith [sq_nonneg (1 - ‖x‖ ^ growthExponentBarP pv pμ pσ), hpow]
  calc |∫ ωξ, rdmResidual μ σ f h v t x (ξ ωξ) ∂Pξ| ^ 2
      ≤ (localTruncConst d q Pξ ξ Cg pv * h) ^ 2 *
          (1 + ‖x‖ ^ growthExponentBarP pv pμ pσ) ^ 2 := hsq.trans_eq (by ring)
    _ ≤ (localTruncConst d q Pξ ξ Cg pv * h) ^ 2 *
          (2 * (1 + ‖x‖ ^ (2 * growthExponentBarP pv pμ pσ))) := by gcongr
    _ = 2 * (localTruncConst d q Pξ ξ Cg pv) ^ 2 * h ^ 2 *
          (1 + ‖x‖ ^ (2 * growthExponentBarP pv pμ pσ)) := by ring

private lemma aemeasurable_to_int_conv {Ωξ : Type*} [MeasurableSpace Ωξ] {d q : ℕ}
    {P : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    (hξ : Measurable ξ) {ξLaw : Measure (EuclideanSpace ℝ (Fin q))}
    (hξ_law : Measure.map ξ P = ξLaw) {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ωξ, Φ x (ξ ωξ) ∂P = ∫ z, Φ x z ∂ξLaw := by
  have hmx : Measurable (Φ x) := hΦ.comp (measurable_const.prodMk measurable_id)
  rw [← hξ_law, integral_map hξ.aemeasurable hmx.aestronglyMeasurable]

private lemma timeGrid_mem_Ico_and_step {T : ℝ} (hT : 0 < T) {N n : ℕ} (hN : 0 < N)
    (hn : n < N) :
    timeGrid T N n ∈ Set.Ico 0 T ∧ T / (N : ℝ) ≤ T - timeGrid T N n := by
  have hh_pos : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [timeGrid_apply]; exact mul_nonneg (Nat.cast_nonneg n) hh_pos.le
  · rw [timeGrid_apply]
    calc (n : ℝ) * (T / (N : ℝ)) < (N : ℝ) * (T / (N : ℝ)) :=
          mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hn) hh_pos
      _ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')
  · have hmul : ((n + 1 : ℕ) : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh_pos.le
    rw [mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne'), Nat.cast_add, Nat.cast_one, add_mul,
      one_mul] at hmul
    rw [timeGrid_apply]; linarith

end GlobalConvHelpers

section GlobalConvergence

/-- Consistency bound Eq. (156) for the discrete RDM loss evaluated at the exact PDE
solution `v` over the Euler-Maruyama sampling paths driven by `vHat`:
`L_{\mathrm{rdm}, \pi}(v) ≤ 2 C_{\mathrm{loc}}^2 (1 + C_{\mathrm{EM}}) T h^2`. -/
theorem discreteRdmLoss_exact_le
    {Ω Ωξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωξ] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))}
    {Cg pμ pσ pv CEM : ℝ}
    (hPDE : IsQuasilinearPDESolution μ σ f g T v)
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v vHat Cg pμ pσ pv)
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw
      (growthExponentBarP pv pμ pσ) CEM)
    (hξ_law : Measure.map ξ Pξ = ξLaw)
    (hf_meas : ∀ t ∈ Set.Icc 0 T, Measurable (Function.uncurry (f t)))
    (hh1 : T / (N : ℝ) ≤ 1) :
    discreteRdmLoss P Pξ (emPath μ σ vHat T N X₀ ξSeq) ξ μ σ f T N v ≤
      2 * (localTruncConst d q Pξ ξ Cg pv) ^ 2 * (1 + CEM) * T * (T / (N : ℝ)) ^ 2 := by
  let X := emPath μ σ vHat T N X₀ ξSeq
  let h := T / (N : ℝ)
  let Cloc := localTruncConst d q Pξ ξ Cg pv
  let barP := growthExponentBarP pv pμ pσ
  have : IsProbabilityMeasure P := hEM.isProb
  have : IsProbabilityMeasure Pξ := hPoly.rdm_noise.isProb
  have : IsProbabilityMeasure ξLaw := by rw [← hξ_law]; infer_instance
  have hh_pos : 0 < h := div_pos hT (Nat.cast_pos.mpr hN)
  have hterm : ∀ n < N,
      (∫ x, |∫ ωξ, rdmResidual μ σ f h v (timeGrid T N n) x (ξ ωξ) ∂Pξ| ^ 2 *
          (MeasureTheory.pdf (X n) P volume x).toReal) ≤
        2 * Cloc ^ 2 * (1 + CEM) * h ^ 2 := fun n hn ↦ by
    obtain ⟨htn_mem, hhT⟩ := timeGrid_mem_Ico_and_step hT hN hn
    let tn := timeGrid T N n
    have htn_icc : tn ∈ Set.Icc 0 T := ⟨htn_mem.1, htn_mem.2.le⟩
    have htn1_mem : tn + h ∈ Set.Icc 0 T := ⟨by linarith [htn_mem.1], by linarith⟩
    have hv_tn : Measurable (v tn) :=
      ((hPoly.reg_v.spatial_contDiff4 tn htn_icc).of_le (m := 1)
        (by norm_num)).continuous.measurable
    have hv_tn1 : Measurable (v (tn + h)) :=
      ((hPoly.reg_v.spatial_contDiff4 (tn + h) htn1_mem).of_le (m := 1)
        (by norm_num)).continuous.measurable
    have hRv := measurable_rdmResidual_pair_conv hEM (hf_meas tn htn_icc) hv_tn hv_tn1
    have h1 : (fun x ↦ ∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ) =
        fun x ↦ ∫ z, rdmResidual μ σ f h v tn x z ∂ξLaw :=
      funext fun x ↦ aemeasurable_to_int_conv hPoly.rdm_noise.measurable_ξ hξ_law hRv x
    have hsm_ev : StronglyMeasurable fun x ↦
        |∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ| ^ 2 := by
      have hsm := hRv.stronglyMeasurable.integral_prod_right' (ν := ξLaw)
      rw [show (fun x ↦ |∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ| ^ 2) =
          fun x ↦ |∫ z, rdmResidual μ σ f h v tn x z ∂ξLaw| ^ 2 from
        funext fun x ↦ by rw [congr_fun h1 x]]
      exact ((continuous_pow 2).comp continuous_abs).comp_stronglyMeasurable hsm
    have hX_meas : Measurable (X n) := measurable_emPath_conv hEM hPoly.measurable_vHat n
    have hPDF : HasPDF (X n) P volume := hEM.hasPDF_path n hn.le
    have heq_map := momentFunctional_two_eq_integral_map (T := T) (N := N) (n := n)
      hX_meas hPDF (φ := fun t x ↦ ∫ ωξ, rdmResidual μ σ f h v t x (ξ ωξ) ∂Pξ) hsm_ev
    rw [momentFunctional_def] at heq_map
    simp only [Real.rpow_two] at heq_map
    have heq_lhs : (∫ x, |∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ| ^ 2 *
          (MeasureTheory.pdf (X n) P volume x).toReal) =
        ∫ ω, |∫ ωξ, rdmResidual μ σ f h v tn (X n ω) (ξ ωξ) ∂Pξ| ^ 2 ∂P := by
      calc (∫ x, |∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ| ^ 2 *
              (MeasureTheory.pdf (X n) P volume x).toReal)
          = ∫ x, |∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ| ^ 2 ∂(P.map (X n)) :=
            heq_map
        _ = ∫ ω, |∫ ωξ, rdmResidual μ σ f h v tn (X n ω) (ξ ωξ) ∂Pξ| ^ 2 ∂P :=
            integral_map hX_meas.aemeasurable hsm_ev.aestronglyMeasurable
    have hdom_P : Integrable (fun ω ↦ 2 * Cloc ^ 2 * h ^ 2 * (1 + ‖X n ω‖ ^ (2 * barP))) P :=
      ((integrable_const 1).add (hEM.integrable_moment n hn.le)).const_mul _
    have hbd_P : ∀ ω, |∫ ωξ, rdmResidual μ σ f h v tn (X n ω) (ξ ωξ) ∂Pξ| ^ 2 ≤
        2 * Cloc ^ 2 * h ^ 2 * (1 + ‖X n ω‖ ^ (2 * barP)) := fun ω ↦
      sq_expected_rdmResidual_exact_le hd hPDE hPoly htn_mem hh_pos hh1 hhT (X n ω)
    have hint_P : Integrable
        (fun ω ↦ |∫ ωξ, rdmResidual μ σ f h v tn (X n ω) (ξ ωξ) ∂Pξ| ^ 2) P :=
      hdom_P.mono' (hsm_ev.comp_measurable hX_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_P ω)
    have hdom_eval : ∫ ω, 2 * Cloc ^ 2 * h ^ 2 * (1 + ‖X n ω‖ ^ (2 * barP)) ∂P ≤
        2 * Cloc ^ 2 * h ^ 2 * (1 + CEM) := by
      rw [integral_const_mul, integral_add (integrable_const 1) (hEM.integrable_moment n hn.le),
        integral_const, probReal_univ, one_smul]
      have hnonneg : 0 ≤ 2 * Cloc ^ 2 * h ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith [hEM.moment_bound n hn.le]) hnonneg
    rw [heq_lhs]
    exact (integral_mono hint_P hdom_P hbd_P).trans (hdom_eval.trans_eq (by ring))
  rw [discreteRdmLoss_def]
  have hsum_le : ∑ n ∈ Finset.range N,
      (∫ x, |∫ ωξ, rdmResidual μ σ f h v (timeGrid T N n) x (ξ ωξ) ∂Pξ| ^ 2 *
          (MeasureTheory.pdf (X n) P volume x).toReal) ≤
      ∑ _ ∈ Finset.range N, 2 * Cloc ^ 2 * (1 + CEM) * h ^ 2 :=
    Finset.sum_le_sum fun n hn ↦ hterm n (Finset.mem_range.mp hn)
  calc h * ∑ n ∈ Finset.range N,
        (∫ x, |∫ ωξ, rdmResidual μ σ f h v (timeGrid T N n) x (ξ ωξ) ∂Pξ| ^ 2 *
          (MeasureTheory.pdf (X n) P volume x).toReal)
      ≤ h * ∑ _ ∈ Finset.range N, 2 * Cloc ^ 2 * (1 + CEM) * h ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_le hh_pos.le
    _ = ((N : ℝ) * h) * (2 * Cloc ^ 2 * (1 + CEM) * h ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = 2 * Cloc ^ 2 * (1 + CEM) * T * h ^ 2 := by
        dsimp only [h]; rw [mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')]; ring

/-- **Theorem 4**: global mean-square convergence bound
Eq. (151) for the RDM formulation under `IsQuasilinearPDESolution`,
`PolyGrowthAssumptions`, `LipschitzNonlinearAssumptions`, and `EulerMaruyamaMomentAssumptions`.
Uses the multiplicative step-size condition `(24 C_{\mathrm{nl}}^2 + 12 C_f^2) (T / N) ≤ 1`
(`T / N ≤ 1`), which also covers linear PDEs (`C_{\mathrm{nl}} = C_f = 0`). -/
theorem convergence_moment_bound
    {Ω Ωξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωξ] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))}
    {Cg pμ pσ pv Cμ Cσ Cf Cnl CEM : ℝ}
    (hPDE : IsQuasilinearPDESolution μ σ f g T v)
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v vHat Cg pμ pσ pv)
    (hLip : LipschitzNonlinearAssumptions μ σ f T v Cμ Cσ Cf Cnl)
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw
      (growthExponentBarP pv pμ pσ) CEM)
    (hξ_law : Measure.map ξ Pξ = ξLaw)
    (hf_meas : ∀ t ∈ Set.Icc 0 T, Measurable (Function.uncurry (f t)))
    (hInt_term : Integrable (fun ω ↦
      |v (timeGrid T N N) (emPath μ σ vHat T N X₀ ξSeq N ω) -
        vHat (timeGrid T N N) (emPath μ σ vHat T N X₀ ξSeq N ω)| ^ 2) P)
    (hInt_loss : ∀ n < N, Integrable (fun ω ↦
      |∫ ωξ, rdmResidual μ σ f (T / (N : ℝ)) vHat (timeGrid T N n)
        (emPath μ σ vHat T N X₀ ξSeq n ω) (ξ ωξ) ∂Pξ| ^ 2) P)
    (hh1 : T / (N : ℝ) ≤ 1)
    (hh_stab : (24 * Cnl ^ 2 + 12 * Cf ^ 2) * (T / (N : ℝ)) ≤ 1) :
    ∀ k ∈ Finset.range N,
      momentFunctional P (emPath μ σ vHat T N X₀ ξSeq) T N k 2 (fun t x ↦ v t x - vHat t x) ≤
        convergenceConst1 (localTruncConst d q Pξ ξ Cg pv) CEM Cnl Cf *
          Real.exp (convergenceConst2 Cnl Cf * T) *
          (momentFunctional P (emPath μ σ vHat T N X₀ ξSeq) T N N 2
              (fun t x ↦ v t x - vHat t x) +
            discreteRdmLoss P Pξ (emPath μ σ vHat T N X₀ ξSeq) ξ μ σ f T N vHat +
            T * (T / (N : ℝ)) ^ 2) := by
  let X := emPath μ σ vHat T N X₀ ξSeq
  let h := T / (N : ℝ)
  let Cloc := localTruncConst d q Pξ ξ Cg pv
  let barP := growthExponentBarP pv pμ pσ
  have : IsProbabilityMeasure P := hEM.isProb
  have : IsProbabilityMeasure Pξ := hPoly.rdm_noise.isProb
  have : IsProbabilityMeasure ξLaw := by rw [← hξ_law]; infer_instance
  have hh_pos : 0 < h := div_pos hT (Nat.cast_pos.mpr hN)
  have hInt_dR : ∀ n < N, Integrable (fun ω ↦
      |deltaR Pξ ξ μ σ f h v vHat (timeGrid T N n) (X n ω)| ^ 2) P := fun n hn ↦ by
    obtain ⟨htn_mem, hhT⟩ := timeGrid_mem_Ico_and_step hT hN hn
    let tn := timeGrid T N n
    have htn_icc : tn ∈ Set.Icc 0 T := ⟨htn_mem.1, htn_mem.2.le⟩
    have htn1_mem : tn + h ∈ Set.Icc 0 T := ⟨by linarith [htn_mem.1], by linarith⟩
    have hv_tn : Measurable (v tn) :=
      ((hPoly.reg_v.spatial_contDiff4 tn htn_icc).of_le (m := 1)
        (by norm_num)).continuous.measurable
    have hv_tn1 : Measurable (v (tn + h)) :=
      ((hPoly.reg_v.spatial_contDiff4 (tn + h) htn1_mem).of_le (m := 1)
        (by norm_num)).continuous.measurable
    have hvHat_tn : Measurable (vHat tn) :=
      hPoly.measurable_vHat.comp (measurable_const.prodMk measurable_id)
    have hvHat_tn1 : Measurable (vHat (tn + h)) :=
      hPoly.measurable_vHat.comp (measurable_const.prodMk measurable_id)
    have hRv := measurable_rdmResidual_pair_conv hEM (hf_meas tn htn_icc) hv_tn hv_tn1
    have hRvHat := measurable_rdmResidual_pair_conv hEM (hf_meas tn htn_icc) hvHat_tn hvHat_tn1
    have h1 : (fun x ↦ ∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ) =
        fun x ↦ ∫ z, rdmResidual μ σ f h v tn x z ∂ξLaw :=
      funext fun x ↦ aemeasurable_to_int_conv hPoly.rdm_noise.measurable_ξ hξ_law hRv x
    have h2 : (fun x ↦ ∫ ωξ, rdmResidual μ σ f h vHat tn x (ξ ωξ) ∂Pξ) =
        fun x ↦ ∫ z, rdmResidual μ σ f h vHat tn x z ∂ξLaw :=
      funext fun x ↦ aemeasurable_to_int_conv hPoly.rdm_noise.measurable_ξ hξ_law hRvHat x
    have hdR_sm : StronglyMeasurable fun x ↦ |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2 := by
      have hsm1 := hRv.stronglyMeasurable.integral_prod_right' (ν := ξLaw)
      have hsm2 := hRvHat.stronglyMeasurable.integral_prod_right' (ν := ξLaw)
      have heq : (fun x ↦ |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2) = fun x ↦
          |(∫ z, rdmResidual μ σ f h v tn x z ∂ξLaw) -
            ∫ z, rdmResidual μ σ f h vHat tn x z ∂ξLaw| ^ 2 := by
        ext x; rw [deltaR_apply, ← congr_fun h1 x, ← congr_fun h2 x]
      rw [heq]
      exact ((continuous_pow 2).comp continuous_abs).comp_stronglyMeasurable (hsm1.sub hsm2)
    have hX_meas := measurable_emPath_conv hEM hPoly.measurable_vHat n
    have hdom : Integrable (fun ω ↦
        4 * Cloc ^ 2 * h ^ 2 * (1 + ‖X n ω‖ ^ (2 * barP)) +
          2 * |∫ ωξ, rdmResidual μ σ f h vHat tn (X n ω) (ξ ωξ) ∂Pξ| ^ 2) P :=
      (((integrable_const 1).add (hEM.integrable_moment n hn.le)).const_mul _).add
        ((hInt_loss n hn).const_mul 2)
    refine hdom.mono' (hdR_sm.comp_measurable hX_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), deltaR_apply]
    have hv_bd := sq_expected_rdmResidual_exact_le hd hPDE hPoly htn_mem hh_pos hh1 hhT (X n ω)
    set a := ∫ ωξ, rdmResidual μ σ f h v tn (X n ω) (ξ ωξ) ∂Pξ
    set b := ∫ ωξ, rdmResidual μ σ f h vHat tn (X n ω) (ξ ωξ) ∂Pξ
    have htri : |a - b| ^ 2 ≤ 2 * |a| ^ 2 + 2 * |b| ^ 2 := by
      have h1 : |a - b| ≤ |a| + |b| := abs_sub _ _
      have h2 : |a - b| ^ 2 ≤ (|a| + |b|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [sq_nonneg (|a| - |b|)]
    linarith
  have hstab := stability_moment_bound hd hT hN hPoly hLip hEM hξ_law hf_meas hInt_term hInt_dR
    hh1 hh_stab
  have hdR_sum :
      h * ∑ n ∈ Finset.range N, momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) ≤
      2 * discreteRdmLoss P Pξ X ξ μ σ f T N v +
        2 * discreteRdmLoss P Pξ X ξ μ σ f T N vHat := by
    have hpt : ∀ n ∈ Finset.range N,
        momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) ≤
          2 * (∫ x, |∫ ωξ, rdmResidual μ σ f h v (timeGrid T N n) x (ξ ωξ) ∂Pξ| ^ 2 *
              (MeasureTheory.pdf (X n) P volume x).toReal) +
            2 * (∫ x, |∫ ωξ, rdmResidual μ σ f h vHat (timeGrid T N n) x (ξ ωξ) ∂Pξ| ^ 2 *
              (MeasureTheory.pdf (X n) P volume x).toReal) := fun n hn_mem ↦ by
      have hn : n < N := Finset.mem_range.mp hn_mem
      obtain ⟨htn_mem, hhT⟩ := timeGrid_mem_Ico_and_step hT hN hn
      let tn := timeGrid T N n
      have htn_icc : tn ∈ Set.Icc 0 T := ⟨htn_mem.1, htn_mem.2.le⟩
      have htn1_mem : tn + h ∈ Set.Icc 0 T := ⟨by linarith [htn_mem.1], by linarith⟩
      have hv_tn : Measurable (v tn) :=
        ((hPoly.reg_v.spatial_contDiff4 tn htn_icc).of_le (m := 1)
          (by norm_num)).continuous.measurable
      have hv_tn1 : Measurable (v (tn + h)) :=
        ((hPoly.reg_v.spatial_contDiff4 (tn + h) htn1_mem).of_le (m := 1)
          (by norm_num)).continuous.measurable
      have hvHat_tn : Measurable (vHat tn) :=
        hPoly.measurable_vHat.comp (measurable_const.prodMk measurable_id)
      have hvHat_tn1 : Measurable (vHat (tn + h)) :=
        hPoly.measurable_vHat.comp (measurable_const.prodMk measurable_id)
      have hRv := measurable_rdmResidual_pair_conv hEM (hf_meas tn htn_icc) hv_tn hv_tn1
      have hRvHat := measurable_rdmResidual_pair_conv hEM (hf_meas tn htn_icc) hvHat_tn hvHat_tn1
      have hX_meas := measurable_emPath_conv hEM hPoly.measurable_vHat n
      have hPDF := hEM.hasPDF_path n hn.le
      have h1 : (fun x ↦ ∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ) =
          fun x ↦ ∫ z, rdmResidual μ σ f h v tn x z ∂ξLaw :=
        funext fun x ↦ aemeasurable_to_int_conv hPoly.rdm_noise.measurable_ξ hξ_law hRv x
      have h2 : (fun x ↦ ∫ ωξ, rdmResidual μ σ f h vHat tn x (ξ ωξ) ∂Pξ) =
          fun x ↦ ∫ z, rdmResidual μ σ f h vHat tn x z ∂ξLaw :=
        funext fun x ↦ aemeasurable_to_int_conv hPoly.rdm_noise.measurable_ξ hξ_law hRvHat x
      have hsm_v : StronglyMeasurable fun x ↦
          |∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ| ^ 2 := by
        rw [show (fun x ↦ |∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ| ^ 2) =
            fun x ↦ |∫ z, rdmResidual μ σ f h v tn x z ∂ξLaw| ^ 2 from
          funext fun x ↦ by rw [congr_fun h1 x]]
        exact ((continuous_pow 2).comp continuous_abs).comp_stronglyMeasurable
          (hRv.stronglyMeasurable.integral_prod_right' (ν := ξLaw))
      have hsm_vHat : StronglyMeasurable fun x ↦
          |∫ ωξ, rdmResidual μ σ f h vHat tn x (ξ ωξ) ∂Pξ| ^ 2 := by
        rw [show (fun x ↦ |∫ ωξ, rdmResidual μ σ f h vHat tn x (ξ ωξ) ∂Pξ| ^ 2) =
            fun x ↦ |∫ z, rdmResidual μ σ f h vHat tn x z ∂ξLaw| ^ 2 from
          funext fun x ↦ by rw [congr_fun h2 x]]
        exact ((continuous_pow 2).comp continuous_abs).comp_stronglyMeasurable
          (hRvHat.stronglyMeasurable.integral_prod_right' (ν := ξLaw))
      have hsm_dR : StronglyMeasurable fun x ↦ |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2 := by
        have heq : (fun x ↦ |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2) = fun x ↦
            |(∫ z, rdmResidual μ σ f h v tn x z ∂ξLaw) -
              ∫ z, rdmResidual μ σ f h vHat tn x z ∂ξLaw| ^ 2 := by
          ext x; rw [deltaR_apply, ← congr_fun h1 x, ← congr_fun h2 x]
        rw [heq]
        exact ((continuous_pow 2).comp continuous_abs).comp_stronglyMeasurable
          ((hRv.stronglyMeasurable.integral_prod_right' (ν := ξLaw)).sub
            (hRvHat.stronglyMeasurable.integral_prod_right' (ν := ξLaw)))
      have hm_dR := momentFunctional_two_eq_integral_map (T := T) (N := N) (n := n)
        hX_meas hPDF (φ := deltaR Pξ ξ μ σ f h v vHat) hsm_dR
      have hm_v := momentFunctional_two_eq_integral_map (T := T) (N := N) (n := n)
        hX_meas hPDF (φ := fun t x ↦ ∫ ωξ, rdmResidual μ σ f h v t x (ξ ωξ) ∂Pξ) hsm_v
      have hm_vHat := momentFunctional_two_eq_integral_map (T := T) (N := N) (n := n)
        hX_meas hPDF (φ := fun t x ↦ ∫ ωξ, rdmResidual μ σ f h vHat t x (ξ ωξ) ∂Pξ) hsm_vHat
      have hint_vHat_map : Integrable (fun x ↦
          |∫ ωξ, rdmResidual μ σ f h vHat tn x (ξ ωξ) ∂Pξ| ^ 2) (P.map (X n)) :=
        (integrable_map_measure hsm_vHat.aestronglyMeasurable hX_meas.aemeasurable).mpr
          (hInt_loss n hn)
      have hint_v_map : Integrable (fun x ↦
          |∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ| ^ 2) (P.map (X n)) := by
        have hdom_P : Integrable (fun ω ↦
            2 * Cloc ^ 2 * h ^ 2 * (1 + ‖X n ω‖ ^ (2 * barP))) P :=
          ((integrable_const 1).add (hEM.integrable_moment n hn.le)).const_mul _
        have hbd_P : ∀ ω, |∫ ωξ, rdmResidual μ σ f h v tn (X n ω) (ξ ωξ) ∂Pξ| ^ 2 ≤
            2 * Cloc ^ 2 * h ^ 2 * (1 + ‖X n ω‖ ^ (2 * barP)) := fun ω ↦
          sq_expected_rdmResidual_exact_le hd hPDE hPoly htn_mem hh_pos hh1 hhT (X n ω)
        have hint_P : Integrable (fun ω ↦
            |∫ ωξ, rdmResidual μ σ f h v tn (X n ω) (ξ ωξ) ∂Pξ| ^ 2) P :=
          hdom_P.mono' (hsm_v.comp_measurable hX_meas).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd_P ω)
        exact (integrable_map_measure hsm_v.aestronglyMeasurable hX_meas.aemeasurable).mpr hint_P
      have hint_dR_map : Integrable
          (fun x ↦ |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2) (P.map (X n)) :=
        (integrable_map_measure hsm_dR.aestronglyMeasurable hX_meas.aemeasurable).mpr
          (hInt_dR n hn)
      have hsum_int : Integrable (fun x ↦
          2 * |∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ| ^ 2 +
            2 * |∫ ωξ, rdmResidual μ σ f h vHat tn x (ξ ωξ) ∂Pξ| ^ 2) (P.map (X n)) :=
        (hint_v_map.const_mul 2).add (hint_vHat_map.const_mul 2)
      have hmono : ∫ x, |deltaR Pξ ξ μ σ f h v vHat tn x| ^ 2 ∂(P.map (X n)) ≤
          ∫ x, (2 * |∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ| ^ 2 +
            2 * |∫ ωξ, rdmResidual μ σ f h vHat tn x (ξ ωξ) ∂Pξ| ^ 2) ∂(P.map (X n)) := by
        refine integral_mono hint_dR_map hsum_int fun x ↦ ?_
        rw [deltaR_apply]
        set a := ∫ ωξ, rdmResidual μ σ f h v tn x (ξ ωξ) ∂Pξ
        set b := ∫ ωξ, rdmResidual μ σ f h vHat tn x (ξ ωξ) ∂Pξ
        have h1 : |a - b| ≤ |a| + |b| := abs_sub _ _
        have h2 : |a - b| ^ 2 ≤ (|a| + |b|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        nlinarith [sq_nonneg (|a| - |b|)]
      rw [integral_add (hint_v_map.const_mul 2) (hint_vHat_map.const_mul 2),
        integral_const_mul, integral_const_mul] at hmono
      rw [momentFunctional_def] at hm_v hm_vHat
      simp only [Real.rpow_two] at hm_v hm_vHat
      linarith [hm_dR, hm_v, hm_vHat, hmono]
    rw [discreteRdmLoss_def, discreteRdmLoss_def]
    calc h * ∑ n ∈ Finset.range N, momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat)
        ≤ h * ∑ n ∈ Finset.range N, (2 * (∫ x,
              |∫ ωξ, rdmResidual μ σ f h v (timeGrid T N n) x (ξ ωξ) ∂Pξ| ^ 2 *
                (MeasureTheory.pdf (X n) P volume x).toReal) +
            2 * (∫ x,
              |∫ ωξ, rdmResidual μ σ f h vHat (timeGrid T N n) x (ξ ωξ) ∂Pξ| ^ 2 *
                (MeasureTheory.pdf (X n) P volume x).toReal)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hh_pos.le
      _ = 2 * (h * ∑ n ∈ Finset.range N, ∫ x,
              |∫ ωξ, rdmResidual μ σ f h v (timeGrid T N n) x (ξ ωξ) ∂Pξ| ^ 2 *
                (MeasureTheory.pdf (X n) P volume x).toReal) +
            2 * (h * ∑ n ∈ Finset.range N, ∫ x,
              |∫ ωξ, rdmResidual μ σ f h vHat (timeGrid T N n) x (ξ ωξ) ∂Pξ| ^ 2 *
                (MeasureTheory.pdf (X n) P volume x).toReal) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hloss_v := discreteRdmLoss_exact_le hd hT hN hPDE hPoly hEM hξ_law hf_meas hh1
  let Cst1 := stabilityConst1 Cloc CEM Cnl Cf
  let Cst2 := stabilityConst2 Cnl Cf
  have hCst1_nn : 0 ≤ Cst1 := by
    dsimp only [Cst1]; rw [stabilityConst1_def]
    have : 0 ≤ Cst2 := by dsimp only [Cst2]; rw [stabilityConst2_apply]; positivity
    exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hMN_nn : 0 ≤ momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) := by
    rw [momentFunctional_def]
    exact integral_nonneg fun _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hL_nn : 0 ≤ discreteRdmLoss P Pξ X ξ μ σ f T N vHat := by
    rw [discreteRdmLoss_def]
    refine mul_nonneg hh_pos.le (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ ?_)
    exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hCEM : 0 ≤ 1 + CEM := by linarith [hEM.one_le_CEM]
  have hM1 : 1 ≤ max 1 (2 + 4 * Cloc ^ 2 * (1 + CEM)) := le_max_left _ _
  have hM2 : 2 ≤ max 1 (2 + 4 * Cloc ^ 2 * (1 + CEM)) :=
    (le_add_of_nonneg_right (by positivity) : 2 ≤ 2 + 4 * Cloc ^ 2 * (1 + CEM)).trans
      (le_max_right _ _)
  have hM3 : 1 + 4 * Cloc ^ 2 * (1 + CEM) ≤ max 1 (2 + 4 * Cloc ^ 2 * (1 + CEM)) :=
    (by linarith : 1 + 4 * Cloc ^ 2 * (1 + CEM) ≤ 2 + 4 * Cloc ^ 2 * (1 + CEM)).trans
      (le_max_right _ _)
  intro k hk
  have hsk := hstab k hk
  simp_rw [deltaV_def] at hsk
  have hinner : momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) +
      h * ∑ n ∈ Finset.range N, momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) +
      T * h ^ 2 ≤
      max 1 (2 + 4 * Cloc ^ 2 * (1 + CEM)) *
        (momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) +
          discreteRdmLoss P Pξ X ξ μ σ f T N vHat + T * h ^ 2) := by
    calc momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) +
          h * ∑ n ∈ Finset.range N, momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) +
          T * h ^ 2
        ≤ momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) +
            (2 * (2 * Cloc ^ 2 * (1 + CEM) * T * h ^ 2) +
              2 * discreteRdmLoss P Pξ X ξ μ σ f T N vHat) + T * h ^ 2 := by
            linarith [hdR_sum, hloss_v]
      _ = 1 * momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) +
            2 * discreteRdmLoss P Pξ X ξ μ σ f T N vHat +
            (1 + 4 * Cloc ^ 2 * (1 + CEM)) * (T * h ^ 2) := by ring
      _ ≤ max 1 (2 + 4 * Cloc ^ 2 * (1 + CEM)) *
            momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) +
          max 1 (2 + 4 * Cloc ^ 2 * (1 + CEM)) * discreteRdmLoss P Pξ X ξ μ σ f T N vHat +
          max 1 (2 + 4 * Cloc ^ 2 * (1 + CEM)) * (T * h ^ 2) := by
            gcongr
      _ = max 1 (2 + 4 * Cloc ^ 2 * (1 + CEM)) *
            (momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) +
              discreteRdmLoss P Pξ X ξ μ σ f T N vHat + T * h ^ 2) := by ring
  calc momentFunctional P X T N k 2 (fun t x ↦ v t x - vHat t x)
      ≤ Cst1 * Real.exp (Cst2 * T) *
          (momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) +
            h * ∑ n ∈ Finset.range N, momentFunctional P X T N n 2 (deltaR Pξ ξ μ σ f h v vHat) +
            T * h ^ 2) := hsk
    _ ≤ Cst1 * Real.exp (Cst2 * T) * (max 1 (2 + 4 * Cloc ^ 2 * (1 + CEM)) *
          (momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) +
            discreteRdmLoss P Pξ X ξ μ σ f T N vHat + T * h ^ 2)) :=
        mul_le_mul_of_nonneg_left hinner (mul_nonneg hCst1_nn (Real.exp_pos _).le)
    _ = convergenceConst1 Cloc CEM Cnl Cf * Real.exp (convergenceConst2 Cnl Cf * T) *
          (momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) +
            discreteRdmLoss P Pξ X ξ μ σ f T N vHat + T * h ^ 2) := by
        rw [convergenceConst1_def, convergenceConst2_apply]; ring

/-- **Theorem 4** (`min 1 (...)⁻¹` step-size variant): recovers the
literal source condition `T / N ≤ min 1 (24 C_{\mathrm{nl}}^2 + 12 C_f^2)⁻¹` when
`0 < 24 C_{\mathrm{nl}}^2 + 12 C_f^2`. -/
theorem convergence_moment_bound_of_pos
    {Ω Ωξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωξ] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))}
    {Cg pμ pσ pv Cμ Cσ Cf Cnl CEM : ℝ}
    (hPDE : IsQuasilinearPDESolution μ σ f g T v)
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v vHat Cg pμ pσ pv)
    (hLip : LipschitzNonlinearAssumptions μ σ f T v Cμ Cσ Cf Cnl)
    (hEM : EulerMaruyamaMomentAssumptions P μ σ vHat T N X₀ ξSeq ξLaw
      (growthExponentBarP pv pμ pσ) CEM)
    (hξ_law : Measure.map ξ Pξ = ξLaw)
    (hf_meas : ∀ t ∈ Set.Icc 0 T, Measurable (Function.uncurry (f t)))
    (hInt_term : Integrable (fun ω ↦
      |v (timeGrid T N N) (emPath μ σ vHat T N X₀ ξSeq N ω) -
        vHat (timeGrid T N N) (emPath μ σ vHat T N X₀ ξSeq N ω)| ^ 2) P)
    (hInt_loss : ∀ n < N, Integrable (fun ω ↦
      |∫ ωξ, rdmResidual μ σ f (T / (N : ℝ)) vHat (timeGrid T N n)
        (emPath μ σ vHat T N X₀ ξSeq n ω) (ξ ωξ) ∂Pξ| ^ 2) P)
    (hpos : 0 < 24 * Cnl ^ 2 + 12 * Cf ^ 2)
    (hh_le : T / (N : ℝ) ≤ min 1 (24 * Cnl ^ 2 + 12 * Cf ^ 2)⁻¹) :
    ∀ k ∈ Finset.range N,
      momentFunctional P (emPath μ σ vHat T N X₀ ξSeq) T N k 2 (fun t x ↦ v t x - vHat t x) ≤
        convergenceConst1 (localTruncConst d q Pξ ξ Cg pv) CEM Cnl Cf *
          Real.exp (convergenceConst2 Cnl Cf * T) *
          (momentFunctional P (emPath μ σ vHat T N X₀ ξSeq) T N N 2
              (fun t x ↦ v t x - vHat t x) +
            discreteRdmLoss P Pξ (emPath μ σ vHat T N X₀ ξSeq) ξ μ σ f T N vHat +
            T * (T / (N : ℝ)) ^ 2) := by
  have hh1 : T / (N : ℝ) ≤ 1 := hh_le.trans (min_le_left _ _)
  have hinv : T / (N : ℝ) ≤ (24 * Cnl ^ 2 + 12 * Cf ^ 2)⁻¹ := hh_le.trans (min_le_right _ _)
  have hh_stab : (24 * Cnl ^ 2 + 12 * Cf ^ 2) * (T / (N : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hinv hpos.le).trans_eq (mul_inv_cancel₀ hpos.ne')
  exact convergence_moment_bound hd hT hN hPDE hPoly hLip hEM hξ_law hf_meas hInt_term hInt_loss
    hh1 hh_stab

/-- Terminal-enforced corollary of `Theorem 4`: when `\hat{v}` is constructed via
`terminalEnforcedApprox T N φ g` (Eq. (50)), the terminal error vanishes identically
(`\mathbb{M}_N^2[v - \hat{v}] = 0`). -/
theorem convergence_moment_bound_terminalEnforced
    {Ω Ωξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωξ] {d q : ℕ} (hd : 1 ≤ d)
    {P : Measure Ω} {Pξ : Measure Ωξ} {ξ : Ωξ → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {v φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξSeq : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {ξLaw : Measure (EuclideanSpace ℝ (Fin q))}
    {Cg pμ pσ pv Cμ Cσ Cf Cnl CEM : ℝ}
    (hPDE : IsQuasilinearPDESolution μ σ f g T v)
    (hPoly : PolyGrowthAssumptions Pξ ξ μ σ T v (terminalEnforcedApprox T N φ g) Cg pμ pσ pv)
    (hLip : LipschitzNonlinearAssumptions μ σ f T v Cμ Cσ Cf Cnl)
    (hEM : EulerMaruyamaMomentAssumptions P μ σ (terminalEnforcedApprox T N φ g) T N X₀ ξSeq ξLaw
      (growthExponentBarP pv pμ pσ) CEM)
    (hξ_law : Measure.map ξ Pξ = ξLaw)
    (hf_meas : ∀ t ∈ Set.Icc 0 T, Measurable (Function.uncurry (f t)))
    (hInt_loss : ∀ n < N, Integrable (fun ω ↦
      |∫ ωξ, rdmResidual μ σ f (T / (N : ℝ)) (terminalEnforcedApprox T N φ g) (timeGrid T N n)
        (emPath μ σ (terminalEnforcedApprox T N φ g) T N X₀ ξSeq n ω) (ξ ωξ) ∂Pξ| ^ 2) P)
    (hh1 : T / (N : ℝ) ≤ 1)
    (hh_stab : (24 * Cnl ^ 2 + 12 * Cf ^ 2) * (T / (N : ℝ)) ≤ 1) :
    ∀ k ∈ Finset.range N,
      momentFunctional P (emPath μ σ (terminalEnforcedApprox T N φ g) T N X₀ ξSeq) T N k 2
          (fun t x ↦ v t x - terminalEnforcedApprox T N φ g t x) ≤
        convergenceConst1 (localTruncConst d q Pξ ξ Cg pv) CEM Cnl Cf *
          Real.exp (convergenceConst2 Cnl Cf * T) *
          (discreteRdmLoss P Pξ (emPath μ σ (terminalEnforcedApprox T N φ g) T N X₀ ξSeq)
              ξ μ σ f T N (terminalEnforcedApprox T N φ g) +
            T * (T / (N : ℝ)) ^ 2) := by
  let vHat := terminalEnforcedApprox T N φ g
  let X := emPath μ σ vHat T N X₀ ξSeq
  have hInt_term : Integrable (fun ω ↦
      |v (timeGrid T N N) (X N ω) - vHat (timeGrid T N N) (X N ω)| ^ 2) P := by
    have hzero : (fun ω ↦ |v (timeGrid T N N) (X N ω) - vHat (timeGrid T N N) (X N ω)| ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext ω
      rw [timeGrid_self T hN.ne', hPDE.terminal_eq,
        show vHat T (X N ω) = g (X N ω) from terminalEnforcedApprox_at_terminal hT hN φ g _]
      simp
    rw [hzero]
    exact integrable_zero Ω ℝ P
  have hconv := convergence_moment_bound hd hT hN hPDE hPoly hLip hEM hξ_law hf_meas hInt_term
    hInt_loss hh1 hh_stab
  have hMN0 : momentFunctional P X T N N 2 (fun t x ↦ v t x - vHat t x) = 0 :=
    momentFunctional_terminalEnforcedApprox_eq_zero P X hT hN φ v g hPDE.terminal_eq
  intro k hk
  have hk' := hconv k hk
  dsimp only [X, vHat] at hk' hMN0
  rw [hMN0, zero_add] at hk'
  exact hk'

end GlobalConvergence

/-! ### Concrete Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

section JointNonVacuity

private lemma measurePreserving_coord0_stdGaussian_conv :
    MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) (gaussianReal 0 1) := by
  have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hm2 : Measurable (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable
  refine ⟨hm1, ?_⟩
  rw [← map_pi_eq_stdGaussian (ι := Fin 1), Measure.map_map hm1 hm2]
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq

private lemma integrable_abs_rpow_gaussianReal_one_conv (m : ℝ) (hm : 0 ≤ m) :
    Integrable (fun x : ℝ ↦ |x| ^ m) (gaussianReal 0 1) := by
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hm] using
    (memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal m)
      ENNReal.ofReal_ne_top).integrable_norm_rpow'

private lemma integrable_pow_gaussianReal_one_conv (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) := by
  have habs : Integrable (fun x : ℝ ↦ |x| ^ n) (gaussianReal 0 1) := by
    simpa [Real.rpow_natCast] using
      integrable_abs_rpow_gaussianReal_one_conv (n : ℝ) (Nat.cast_nonneg n)
  exact habs.mono' (continuous_pow n).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])

private lemma isRdmNoise_stdGaussian_one_conv :
    IsRdmNoise (stdGaussian (EuclideanSpace ℝ (Fin 1))) id := by
  have hmp := measurePreserving_coord0_stdGaussian_conv
  have hpull : ∀ {n : ℕ}, Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ n)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := fun {n} ↦
    (integrable_map_measure (continuous_pow n).measurable.aestronglyMeasurable
      hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ integrable_pow_gaussianReal_one_conv n)
  have heval : ∀ {g : ℝ → ℝ}, Measurable g →
      ∫ z : EuclideanSpace ℝ (Fin 1), g (z 0) ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) =
        ∫ x, g x ∂gaussianReal 0 1 := fun hg ↦
    (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
      (by rw [hmp.map_eq])
  have hm2 : ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  have hm3 : ∫ y, y ^ 3 ∂gaussianReal 0 1 = 0 := by
    have hneg : (gaussianReal 0 1).map (fun y : ℝ ↦ -y) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hsymm : ∫ y, y ^ 3 ∂gaussianReal 0 1 = -(∫ y, y ^ 3 ∂gaussianReal 0 1) := by
      conv_lhs => rw [← hneg]
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp_rw [show ∀ y : ℝ, (-y) ^ 3 = -(y ^ 3) from fun y ↦ by ring, integral_neg]
    linarith
  refine ⟨inferInstance, measurable_id,
    fun i ↦ by rw [Fin.eq_zero i]; simpa using hpull (n := 1),
    fun i ↦ by rw [Fin.eq_zero i]; exact (heval measurable_id).trans integral_id_gaussianReal,
    fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]; simpa [id_eq, sq] using hpull (n := 2),
    fun i j ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [sq])).trans
        ((heval (measurable_id.pow_const 2)).trans hm2),
    fun i j k ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k]
      simpa [id_eq, pow_succ, mul_assoc] using hpull (n := 3),
    fun i j k ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp; ring)).trans
        ((heval (measurable_id.pow_const 3)).trans hm3),
    fun i j k l ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k, Fin.eq_zero l]
      have hq : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ |id ω 0 * id ω 0 * id ω 0 * id ω 0|) =
          fun z ↦ |z 0| ^ (4 : ℕ) := by
        ext z; rw [id_eq, abs_mul, abs_mul, abs_mul]; ring
      have habs4 : Integrable (fun x : ℝ ↦ |x| ^ (4 : ℕ)) (gaussianReal 0 1) := by
        simpa [Real.rpow_natCast] using integrable_abs_rpow_gaussianReal_one_conv 4 (by norm_num)
      rw [hq]
      exact (integrable_map_measure (continuous_abs.pow 4).measurable.aestronglyMeasurable
        hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ habs4)⟩

private lemma spatialPartial_const_conv {d : ℕ} (i : Fin d) (c : ℝ) :
    spatialPartial i (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ 0 := by
  ext y; rw [spatialPartial_apply, fderiv_const_apply]; simp

private lemma spatialPartial_iterate_zero_conv {d : ℕ} (i : Fin d) :
    ∀ k : ℕ, (spatialPartial i)^[k] (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = fun _ ↦ 0
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', spatialPartial_iterate_zero_conv i k,
      spatialPartial_const_conv]

private lemma measurePreserving_lift1 :
    MeasurePreserving (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) volume volume := by
  have heq : (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) =
      (@WithLp.toLp 2 (Fin 1 → ℝ)) ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext r i; simp
  rw [heq]
  exact (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma hasPDF_lift1_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hmap : P.map Y = gaussianReal m v) :
    HasPDF (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Y ω)) P volume := by
  have hY_pdf : HasPDF Y P volume :=
    hasPDF_of_map_eq_withDensity hY.aemeasurable (gaussianPDF m v)
      (measurable_gaussianPDF m v).aemeasurable (hmap.trans (gaussianReal_of_var_ne_zero m hv))
  exact MeasureTheory.pdf.quasiMeasurePreserving_hasPDF' Y
    measurePreserving_lift1.quasiMeasurePreserving

/-- **Joint Non-Vacuity Theorem**: concrete non-degenerate intended-domain witness with `d = 1`,
`q = 1`, `T = 1`, `N = 2`, non-constant affine-transport PDE solution `v(t, x) = x 0 + (1 - t)`,
unit drift `μ = e₀`, unit diffusion `σ = 1`, terminal datum `g(x) = x 0`, non-trivial pilot
`vHat = 0`, and i.i.d. `N(0, 1)` Gaussian Euler-Maruyama increments satisfying
`IsQuasilinearPDESolution`, `PolyGrowthAssumptions`, `LipschitzNonlinearAssumptions`, and
`EulerMaruyamaMomentAssumptions` simultaneously, with genuine non-zero initial error
`M_0^2[v - \hat{v}] > 0` and finite `Theorem 4` bound. -/
theorem joint_nonvacuity_gaussian_pde_convergence :
    let P : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1
    let Pξ : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let μ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    let σ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ x 0 + (1 - t)
    let vHat : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let X₀ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ω 0)
    let ξSeq : ℕ → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 1) :=
      fun n ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if n = 1 then ω 1 else ω 2)
    IsQuasilinearPDESolution μ σ f g 1 v ∧
      PolyGrowthAssumptions Pξ id μ σ 1 v vHat 2 0 0 0 ∧
      LipschitzNonlinearAssumptions μ σ f 1 v 0 0 0 0 ∧
      EulerMaruyamaMomentAssumptions P μ σ vHat 1 2 X₀ ξSeq
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) (growthExponentBarP 0 0 0) 1 ∧
      0 < momentFunctional P (emPath μ σ vHat 1 2 X₀ ξSeq) 1 2 0 2
        (fun t x ↦ v t x - vHat t x) ∧
      ∀ k ∈ Finset.range 2,
        momentFunctional P (emPath μ σ vHat 1 2 X₀ ξSeq) 1 2 k 2
            (fun t x ↦ v t x - vHat t x) ≤
          convergenceConst1 (localTruncConst 1 1 Pξ id 2 0) 1 0 0 *
            Real.exp (convergenceConst2 0 0 * 1) *
            (momentFunctional P (emPath μ σ vHat 1 2 X₀ ξSeq) 1 2 2 2
                (fun t x ↦ v t x - vHat t x) +
              discreteRdmLoss P Pξ (emPath μ σ vHat 1 2 X₀ ξSeq) id μ σ f 1 2 vHat +
              1 * (1 / (2 : ℝ)) ^ 2) := by
  intro P Pξ μ σ f g v vHat X₀ ξSeq
  let L₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hv_spatial : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      spatialPartial 0 (v s) y = 1 := fun s y ↦ by
    have hfd := L₀.hasFDerivAt.add (hasFDerivAt_const (1 - s) y)
    rw [spatialPartial_apply, show v s = ⇑L₀ + fun _ ↦ 1 - s from rfl, hfd.fderiv]
    simp [L₀]
  have hhess0 : ∀ t x, hessianX v t x = 0 := fun t x ↦ by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, hessianX_apply,
      show spatialPartial 0 (v t) = fun _ ↦ (1 : ℝ) from funext (hv_spatial t),
      spatialPartial_const_conv]
    rfl
  have hPDE : IsQuasilinearPDESolution μ σ f g 1 v := by
    refine ⟨fun t _ x ↦ ?_, fun x ↦ by simp [v, g]⟩
    have hpt : partialT v t x = -1 := by
      have hd := (hasDerivAt_const t (x 0)).add ((hasDerivAt_const t 1).sub (hasDerivAt_id t))
      rw [partialT_apply,
        show (fun s : ℝ ↦ v s x) = (fun _ ↦ x 0) + ((fun _ ↦ 1) - id) from rfl, hd.deriv]
      norm_num
    have hgrad : gradX v t x = WithLp.toLp 2 (fun _ : Fin 1 ↦ 1) := by
      ext i; rw [Fin.eq_zero i, gradX_apply, ← spatialPartial_apply, hv_spatial t x]
    rw [quasilinearOp_apply, hpt, hgrad, hhess0 t x]
    simp only [μ, Matrix.trace_zero, mul_zero, add_zero, f]
    have hin : inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) = (1 : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    linarith
  have hmp := measurePreserving_coord0_stdGaussian_conv
  have hint_abs8 : Integrable (fun x : ℝ ↦ |x| ^ (8 : ℕ)) (gaussianReal 0 1) := by
    simpa [Real.rpow_natCast] using integrable_abs_rpow_gaussianReal_one_conv 8 (by norm_num)
  have hPoly : PolyGrowthAssumptions Pξ id μ σ 1 v vHat 2 0 0 0 := by
    refine ⟨IsC24On.of_contDiff 1 ?_, measurable_const, by norm_num, le_rfl, le_rfl, le_rfl,
      fun _ _ x ↦ ?_, fun _ _ x ↦ ?_, fun t _ x ↦ ?_,
      isRdmNoise_stdGaussian_one_conv, fun i ↦ ?_⟩
    · exact ((L₀.contDiff.comp contDiff_snd).add (contDiff_const.sub contDiff_fst))
    · have hμ1 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp
      simp [μ, hμ1]
    · have hσ1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [frobenius_norm_sq]; simp)
      simp [σ, hσ1]
    · have hpt_bd : ∀ α ∈ multiIndexSet24 1, |multiDeriv α v t x| ≤
          (if α = (1, 0) then (1 : ℝ) else 0) + (if α = (0, fun _ ↦ 1) then 1 else 0) := by
        intro α hα
        rw [mem_multiIndexSet24_iff] at hα
        by_cases hb0 : α.2 0 = 0
        · have hb_zero : α.2 = 0 := funext fun i ↦ by rw [Fin.eq_zero i]; exact hb0
          have ha1 : α.1 = 1 ∨ α.1 = 2 := by
            have hsum : ∑ i : Fin 1, α.2 i = 0 := by simp [hb0]
            omega
          rw [multiDeriv_apply, hb_zero]
          simp_rw [iteratedSpatialPartial_zero]
          rcases ha1 with ha | ha
          · have hd1 : iteratedDeriv 1 (fun s : ℝ ↦ x 0 + (1 - s)) t = -1 := by
              have hder :=
                (hasDerivAt_const t (x 0)).add ((hasDerivAt_const t 1).sub (hasDerivAt_id t))
              rw [iteratedDeriv_one,
                show (fun s : ℝ ↦ x 0 + (1 - s)) = (fun _ ↦ x 0) + ((fun _ ↦ 1) - id) from rfl,
                hder.deriv]
              norm_num
            rw [ha, hd1]
            split_ifs with h1 h2 <;> norm_num at *
            exfalso; exact h1 (Prod.ext ha hb_zero)
          · have hder1 : deriv (fun s : ℝ ↦ x 0 + (1 - s)) = fun _ ↦ (-1 : ℝ) := by
              ext s
              have hder :=
                (hasDerivAt_const s (x 0)).add ((hasDerivAt_const s 1).sub (hasDerivAt_id s))
              rw [show (fun s' : ℝ ↦ x 0 + (1 - s')) = (fun _ ↦ x 0) + ((fun _ ↦ 1) - id) from rfl,
                hder.deriv]
              norm_num
            have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ x 0 + (1 - s)) t = 0 := by
              rw [iteratedDeriv_succ, iteratedDeriv_one, hder1]; exact deriv_const _ _
            rw [ha, hd2, abs_zero]
            split_ifs <;> norm_num
        · by_cases hb1 : α.2 0 = 1
          · have hsp : ∀ s, iteratedSpatialPartial α.2 (v s) x = 1 := fun s ↦ by
              rw [iteratedSpatialPartial_def]
              simp only [Fin.foldr_succ, Fin.foldr_zero, hb1, Function.iterate_one]
              exact hv_spatial s x
            rw [multiDeriv_apply]; simp_rw [hsp]
            by_cases ha0 : α.1 = 0
            · have hb_one : α.2 = fun _ ↦ 1 := funext fun i ↦ by rw [Fin.eq_zero i]; exact hb1
              have hαeq : α = (0, fun _ ↦ 1) := Prod.ext ha0 hb_one
              have hite : (if α = (0, fun _ ↦ 1) then (1 : ℝ) else 0) = 1 :=
                ite_eq_left_iff.mpr fun h ↦ absurd hαeq h
              have hnn : (0 : ℝ) ≤ if α = (1, 0) then 1 else 0 := by positivity
              rw [ha0, iteratedDeriv_zero, hite]; norm_num; linarith
            · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha0
              have hderiv1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := funext fun _ ↦ deriv_const _ _
              rw [hk, iteratedDeriv_succ', hderiv1, iteratedDeriv_const_zero, abs_zero]
              split_ifs <;> norm_num
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α.2 0 - 1 ≠ 0)
            have hsp : ∀ s, iteratedSpatialPartial α.2 (v s) x = 0 := fun s ↦ by
              rw [iteratedSpatialPartial_def]
              simp only [Fin.foldr_succ, Fin.foldr_zero]
              rw [show α.2 0 = k + 2 by omega, Function.iterate_succ_apply,
                Function.iterate_succ_apply,
                show spatialPartial 0 (v s) = fun _ ↦ (1 : ℝ) from funext (hv_spatial s),
                spatialPartial_const_conv, spatialPartial_iterate_zero_conv]
            rw [multiDeriv_apply]; simp_rw [hsp]
            rw [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, iteratedDeriv_const_zero, abs_zero]
            split_ifs <;> norm_num
      have hsum_le : ∑ α ∈ multiIndexSet24 1, |multiDeriv α v t x| ≤ 2 := by
        calc ∑ α ∈ multiIndexSet24 1, |multiDeriv α v t x|
            ≤ ∑ α ∈ multiIndexSet24 1,
                ((if α = (1, 0) then (1 : ℝ) else 0) +
                  (if α = (0, fun _ ↦ 1) then 1 else 0)) := Finset.sum_le_sum hpt_bd
          _ = (∑ α ∈ multiIndexSet24 1, if α = (1, 0) then (1 : ℝ) else 0) +
                (∑ α ∈ multiIndexSet24 1, if α = (0, fun _ ↦ 1) then (1 : ℝ) else 0) :=
              Finset.sum_add_distrib
          _ ≤ 1 + 1 := by
              rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
              gcongr <;> split_ifs <;> norm_num
          _ = 2 := by norm_num
      rw [Real.rpow_zero]; linarith
    · rw [Fin.eq_zero i, momentOrderBarM_apply]; norm_num
      exact (integrable_map_measure (continuous_abs.pow 8).measurable.aestronglyMeasurable
        hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hint_abs8)
  have hLip : LipschitzNonlinearAssumptions μ σ f 1 v 0 0 0 0 :=
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun _ _ _ _ _ ↦ by simp [μ], fun _ _ _ _ _ ↦ by simp [σ],
      fun _ _ _ _ _ ↦ by simp [f], fun _ _ _ _ ↦ by simp⟩
  have he_meas : Measurable (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) := by fun_prop
  have hIndep_pi : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcoord_law : ∀ i : Fin 3, HasLaw (fun ω : Fin 3 → ℝ ↦ ω i) (gaussianReal 0 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 3 ↦ gaussianReal 0 1) i).map_eq⟩
  have hX₁_eq : emPath μ σ vHat 1 2 X₀ ξSeq 1 = fun ω ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (ω 0 + Real.sqrt (1 / 2) * ω 1) + 1 / 2) := by
    ext ω i; rw [Fin.eq_zero i, emPath_succ, emPath_zero, emStep_apply, rdmShift_apply]
    simp [X₀, ξSeq, μ, σ]; ring
  have hX₂_eq : emPath μ σ vHat 1 2 X₀ ξSeq 2 = fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
      (((ω 0 + Real.sqrt (1 / 2) * ω 1) + 1 / 2) + Real.sqrt (1 / 2) * ω 2) + 1 / 2) := by
    ext ω i; rw [Fin.eq_zero i, emPath_succ, hX₁_eq, emStep_apply, rdmShift_apply]
    simp [ξSeq, μ, σ]; ring
  have hEM : EulerMaruyamaMomentAssumptions P μ σ vHat 1 2 X₀ ξSeq Pξ
      (growthExponentBarP 0 0 0) 1 := by
    refine ⟨inferInstance, le_rfl, measurable_const, fun _ _ ↦ measurable_const,
      by fun_prop, fun _ ↦ by fun_prop, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      have hcoord_eq : ∀ i : Fin 3, P.map (fun ω : Fin 3 → ℝ ↦
          WithLp.toLp 2 (fun _ : Fin 1 ↦ ω i)) = Pξ := fun i ↦ by
        have hcomp : (fun ω : Fin 3 → ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ω i)) =
            (@WithLp.toLp 2 (Fin 1 → ℝ)) ∘
              ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ∘ (fun ω : Fin 3 → ℝ ↦ ω i)) := rfl
        have hm1 : Measurable (@WithLp.toLp 2 (Fin 1 → ℝ)) := by fun_prop
        have hm2 : Measurable (MeasurableEquiv.funUnique (Fin 1) ℝ).symm :=
          (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable
        rw [hcomp, ← Measure.map_map hm1 (hm2.comp (measurable_pi_apply i)),
          ← Measure.map_map hm2 (measurable_pi_apply i), (hcoord_law i).map_eq,
          (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)).symm.map_eq,
          map_pi_eq_stdGaussian]
        rfl
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · simpa [ξSeq] using hcoord_eq 1
      · simpa [ξSeq] using hcoord_eq 2
    · intro n hn
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · rw [show emPath μ σ vHat 1 2 X₀ ξSeq 0 = X₀ from funext fun ω ↦ emPath_zero ..]
        simp only [Nat.zero_add, ↓reduceIte, X₀, ξSeq]
        exact (hIndep_pi.indepFun (by decide : (0 : Fin 3) ≠ 1)).comp he_meas he_meas
      · rw [hX₁_eq]
        simp only [Nat.reduceEqDiff, ↓reduceIte, ξSeq]
        let f₀ : Fin 3 → ℝ → ℝ := fun i r ↦ if i = 1 then Real.sqrt (1 / 2) * r else r
        have hf₀_m : ∀ i, Measurable (f₀ i) := fun i ↦ by fin_cases i <;> fun_prop
        have hIndep_f : iIndepFun (fun i ω ↦ f₀ i (ω i)) P := hIndep_pi.comp f₀ hf₀_m
        have h12 : IndepFun (fun ω : Fin 3 → ℝ ↦ ω 0 + Real.sqrt (1 / 2) * ω 1)
            (fun ω ↦ ω 2) P := by
          have h := hIndep_f.indepFun_add_left
            (fun i ↦ (hf₀_m i).comp (measurable_pi_apply i)) 0 1 2 (by decide) (by decide)
          convert h using 1 <;> (ext ω; simp [f₀])
        have hm1 : Measurable (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r + 1 / 2)) := by
          fun_prop
        exact h12.comp hm1 he_meas
    · intro n hn
      let vHalf : ℝ≥0 := ⟨Real.sqrt (1 / 2) ^ 2, sq_nonneg _⟩
      have hv1_law : HasLaw (fun ω : Fin 3 → ℝ ↦ (ω 0 + Real.sqrt (1 / 2) * ω 1) + 1 / 2)
          (gaussianReal (0 + 1 / 2) (1 + vHalf)) P := by
        have h1 : HasLaw (fun ω : Fin 3 → ℝ ↦ Real.sqrt (1 / 2) * ω 1)
            (gaussianReal (Real.sqrt (1 / 2) * 0) (vHalf * 1)) P :=
          gaussianReal_const_mul (hcoord_law 1) (Real.sqrt (1 / 2))
        rw [mul_zero, mul_one] at h1
        have hind01 : IndepFun (fun ω : Fin 3 → ℝ ↦ ω 0)
            (fun ω : Fin 3 → ℝ ↦ Real.sqrt (1 / 2) * ω 1) P :=
          (hIndep_pi.indepFun (by decide : (0 : Fin 3) ≠ 1)).comp measurable_id
            (measurable_const.mul measurable_id)
        have hsum : HasLaw (fun ω : Fin 3 → ℝ ↦ ω 0 + Real.sqrt (1 / 2) * ω 1)
            (gaussianReal (0 + 0) (1 + vHalf)) P :=
          ⟨by fun_prop, gaussianReal_add_gaussianReal_of_indepFun hind01 (hcoord_law 0) h1⟩
        rw [zero_add] at hsum
        exact gaussianReal_add_const hsum (1 / 2)
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
      · rw [show emPath μ σ vHat 1 2 X₀ ξSeq 0 = X₀ from funext fun ω ↦ emPath_zero ..]
        exact hasPDF_lift1_gaussian (measurable_pi_apply 0) one_ne_zero (hcoord_law 0).map_eq
      · rw [hX₁_eq]
        exact hasPDF_lift1_gaussian (by fun_prop) (by positivity) hv1_law.map_eq
      · rw [hX₂_eq]
        let f₀ : Fin 3 → ℝ → ℝ := fun i r ↦ if i = 1 then Real.sqrt (1 / 2) * r else r
        have hf₀_m : ∀ i, Measurable (f₀ i) := fun i ↦ by fin_cases i <;> fun_prop
        have hIndep_f : iIndepFun (fun i ω ↦ f₀ i (ω i)) P := hIndep_pi.comp f₀ hf₀_m
        have h12 : IndepFun (fun ω : Fin 3 → ℝ ↦ ω 0 + Real.sqrt (1 / 2) * ω 1)
            (fun ω ↦ ω 2) P := by
          have h := hIndep_f.indepFun_add_left
            (fun i ↦ (hf₀_m i).comp (measurable_pi_apply i)) 0 1 2 (by decide) (by decide)
          convert h using 1 <;> (ext ω; simp [f₀])
        have hind12 : IndepFun
            (fun ω : Fin 3 → ℝ ↦ (ω 0 + Real.sqrt (1 / 2) * ω 1) + 1 / 2)
            (fun ω : Fin 3 → ℝ ↦ Real.sqrt (1 / 2) * ω 2) P :=
          h12.comp (measurable_id.add measurable_const) (measurable_const.mul measurable_id)
        have h2 : HasLaw (fun ω : Fin 3 → ℝ ↦ Real.sqrt (1 / 2) * ω 2)
            (gaussianReal (Real.sqrt (1 / 2) * 0) (vHalf * 1)) P :=
          gaussianReal_const_mul (hcoord_law 2) (Real.sqrt (1 / 2))
        rw [mul_zero, mul_one] at h2
        have hsum2 : HasLaw (fun ω : Fin 3 → ℝ ↦
            ((ω 0 + Real.sqrt (1 / 2) * ω 1) + 1 / 2) + Real.sqrt (1 / 2) * ω 2)
            (gaussianReal ((0 + 1 / 2) + 0) ((1 + vHalf) + vHalf)) P :=
          ⟨by fun_prop, gaussianReal_add_gaussianReal_of_indepFun hind12 hv1_law h2⟩
        have hv2_law : HasLaw (fun ω : Fin 3 → ℝ ↦
            (((ω 0 + Real.sqrt (1 / 2) * ω 1) + 1 / 2) + Real.sqrt (1 / 2) * ω 2) + 1 / 2)
            (gaussianReal (((0 + 1 / 2) + 0) + 1 / 2) ((1 + vHalf) + vHalf)) P :=
          gaussianReal_add_const hsum2 (1 / 2)
        exact hasPDF_lift1_gaussian (by fun_prop) (by positivity) hv2_law.map_eq
    · intro n _; rw [growthExponentBarP_apply]; norm_num
    · intro n _; rw [growthExponentBarP_apply]; norm_num
  have hM0_pos : 0 < momentFunctional P (emPath μ σ vHat 1 2 X₀ ξSeq) 1 2 0 2
      (fun t x ↦ v t x - vHat t x) := by
    have hX0_meas : Measurable (emPath μ σ vHat 1 2 X₀ ξSeq 0) :=
      measurable_emPath_conv hEM hPoly.measurable_vHat 0
    have hsm : StronglyMeasurable fun x : EuclideanSpace ℝ (Fin 1) ↦
        |(fun t x ↦ v t x - vHat t x) (timeGrid 1 2 0) x| ^ 2 := by
      rw [timeGrid_zero]
      exact ((continuous_pow 2).comp continuous_abs).comp_stronglyMeasurable
        (L₀.continuous.add continuous_const |>.sub continuous_const).stronglyMeasurable
    have heq : momentFunctional P (emPath μ σ vHat 1 2 X₀ ξSeq) 1 2 0 2
        (fun t x ↦ v t x - vHat t x) =
        ∫ ω, (ω 0 + 1) ^ 2 ∂P := by
      rw [momentFunctional_two_eq_integral_map hX0_meas (hEM.hasPDF_path 0 (Nat.zero_le 2)) hsm,
        integral_map hX0_meas.aemeasurable hsm.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [emPath_zero, X₀, v, vHat]
    have heval : ∫ ω, (ω 0 + 1) ^ 2 ∂P = ∫ y : ℝ, (y + 1) ^ 2 ∂gaussianReal 0 1 := by
      rw [← (hcoord_law 0).map_eq, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
    have hvar : ∫ y : ℝ, (y + 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
      have hint := integrable_pow_gaussianReal_one_conv
      have hm2 : ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by
        have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
        simpa using hv
      have h1 : Integrable (fun y : ℝ ↦ 2 * y) (gaussianReal 0 1) := by
        simpa using (hint 1).const_mul 2
      have h12 : Integrable (fun y : ℝ ↦ y ^ 2 + 2 * y) (gaussianReal 0 1) := (hint 2).add h1
      rw [show (fun y : ℝ ↦ (y + 1) ^ 2) = fun y ↦ (y ^ 2 + 2 * y) + 1 by ext y; ring,
        integral_add h12 (integrable_const 1), integral_add (hint 2) h1,
        integral_const_mul, show (∫ y, y ∂gaussianReal 0 1) = 0 from integral_id_gaussianReal,
        hm2, integral_const, probReal_univ, one_smul]
      norm_num
    rw [heq, heval, hvar]; norm_num
  have hInt_term : Integrable (fun ω ↦
      |v (timeGrid 1 2 2) (emPath μ σ vHat 1 2 X₀ ξSeq 2 ω) -
        vHat (timeGrid 1 2 2) (emPath μ σ vHat 1 2 X₀ ξSeq 2 ω)| ^ 2) P := by
    have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hint_coord : ∀ i : Fin 3, Integrable (fun ω : Fin 3 → ℝ ↦ (ω i) ^ 2) P := fun i ↦
      (integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp
        ((hcoord_law i).map_eq.symm ▸ integrable_pow_gaussianReal_one_conv 2)
    have hdom : Integrable (fun ω : Fin 3 → ℝ ↦
        3 * (ω 0) ^ 2 + 3 * (ω 1) ^ 2 + 3 * (ω 2) ^ 2 + 3) P :=
      (((hint_coord 0).const_mul 3).add ((hint_coord 1).const_mul 3)).add
        ((hint_coord 2).const_mul 3) |>.add (integrable_const 3)
    have hrew : (fun ω : Fin 3 → ℝ ↦
        |v (timeGrid 1 2 2) (emPath μ σ vHat 1 2 X₀ ξSeq 2 ω) -
          vHat (timeGrid 1 2 2) (emPath μ σ vHat 1 2 X₀ ξSeq 2 ω)| ^ 2) =
        fun ω ↦ (ω 0 + Real.sqrt (1 / 2) * ω 1 + Real.sqrt (1 / 2) * ω 2 + 1) ^ 2 := by
      ext ω; rw [hX₂_eq, timeGrid_self 1 (by decide : (2 : ℕ) ≠ 0)]
      simp only [v, vHat, sub_self, add_zero, sub_zero, sq_abs]
      ring_nf
    rw [hrew]
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have hbd := hsq3 (ω 0) (Real.sqrt (1 / 2) * ω 1 + Real.sqrt (1 / 2) * ω 2) 1
    have hbd2 : (Real.sqrt (1 / 2) * ω 1 + Real.sqrt (1 / 2) * ω 2) ^ 2 ≤
        2 * (Real.sqrt (1 / 2) * ω 1) ^ 2 + 2 * (Real.sqrt (1 / 2) * ω 2) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (1 / 2) * ω 1 - Real.sqrt (1 / 2) * ω 2)]
    have hm1 : (Real.sqrt (1 / 2) * ω 1) ^ 2 = (1 / 2) * (ω 1) ^ 2 := by rw [mul_pow, hsq]
    have hm2 : (Real.sqrt (1 / 2) * ω 2) ^ 2 = (1 / 2) * (ω 2) ^ 2 := by rw [mul_pow, hsq]
    nlinarith
  have hInt_loss : ∀ n < 2, Integrable (fun ω ↦
      |∫ ωξ, rdmResidual μ σ f (1 / (2 : ℝ)) vHat (timeGrid 1 2 n)
        (emPath μ σ vHat 1 2 X₀ ξSeq n ω) (id ωξ) ∂Pξ| ^ 2) P := fun _ _ ↦ by
    simp only [rdmResidual_apply, vHat, f, sub_self, zero_div, integral_zero, abs_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact integrable_zero _ _ P
  have hconv := convergence_moment_bound (by norm_num : 1 ≤ 1) zero_lt_one (by norm_num : 0 < 2)
    hPDE hPoly hLip hEM Measure.map_id (fun _ _ ↦ measurable_const) hInt_term hInt_loss
    (by norm_num) (by norm_num)
  exact ⟨hPDE, hPoly, hLip, hEM, hM0_pos, hconv⟩

/-- **Joint Non-Vacuity Theorem (Semilinear `Cf > 0`)**: concrete non-degenerate `d = 1, q = 1,
T = 1, N = 12` semilinear witness with `μ = 0`, `σ = 1`, nonlinear source `f(t, x, y) = y`
(`Cf = 1 > 0`, `Cnl = 0`), terminal datum `g = 1`, exact PDE solution `v(t, x) = exp (t - 1)`,
pilot `vHat = 0`, and i.i.d. `N(0, 1)` Gaussian Euler-Maruyama increments satisfying
`(24 C_{\mathrm{nl}}^2 + 12 C_f^2) (T / N) = 1 ≤ 1`, `M_0^2[v - \hat{v}] > 0`, and `Theorem 4`. -/
theorem joint_nonvacuity_semilinear_pde_convergence :
    let P : Measure (Fin 13 → ℝ) := Measure.pi fun _ : Fin 13 ↦ gaussianReal 0 1
    let Pξ : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let μ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let σ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ y ↦ y
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ Real.exp (t - 1)
    let vHat : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let X₀ : (Fin 13 → ℝ) → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ω 0)
    let ξSeq : ℕ → (Fin 13 → ℝ) → EuclideanSpace ℝ (Fin 1) :=
      fun n ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ω ⟨n % 13, Nat.mod_lt n (by decide)⟩)
    let Cf : ℝ := 1
    0 < Cf ∧
      IsQuasilinearPDESolution μ σ f g 1 v ∧
      PolyGrowthAssumptions Pξ id μ σ 1 v vHat 1 0 0 0 ∧
      LipschitzNonlinearAssumptions μ σ f 1 v 0 0 Cf 0 ∧
      EulerMaruyamaMomentAssumptions P μ σ vHat 1 12 X₀ ξSeq
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) (growthExponentBarP 0 0 0) 1 ∧
      0 < momentFunctional P (emPath μ σ vHat 1 12 X₀ ξSeq) 1 12 0 2
        (fun t x ↦ v t x - vHat t x) ∧
      ∀ k ∈ Finset.range 12,
        momentFunctional P (emPath μ σ vHat 1 12 X₀ ξSeq) 1 12 k 2
            (fun t x ↦ v t x - vHat t x) ≤
          convergenceConst1 (localTruncConst 1 1 Pξ id 1 0) 1 0 Cf *
            Real.exp (convergenceConst2 0 Cf * 1) *
            (momentFunctional P (emPath μ σ vHat 1 12 X₀ ξSeq) 1 12 12 2
                (fun t x ↦ v t x - vHat t x) +
              discreteRdmLoss P Pξ (emPath μ σ vHat 1 12 X₀ ξSeq) id μ σ f 1 12 vHat +
              1 * (1 / (12 : ℝ)) ^ 2) := by
  intro P Pξ μ σ f g v vHat X₀ ξSeq Cf
  have hPDE : IsQuasilinearPDESolution μ σ f g 1 v := by
    refine ⟨fun t _ x ↦ ?_, fun x ↦ by simp [v, g]⟩
    have hpt : partialT v t x = Real.exp (t - 1) := by
      rw [partialT_apply]; simp [v]
    have hgx : gradX v t x = 0 := by
      ext i; rw [gradX_apply, show v t = fun _ ↦ Real.exp (t - 1) from rfl, fderiv_const_apply]
      simp
    have hhx : hessianX v t x = 0 := by
      ext i j; rw [hessianX_apply, show v t = fun _ ↦ Real.exp (t - 1) from rfl,
        spatialPartial_const_conv, spatialPartial_const_conv]
      rfl
    rw [quasilinearOp_apply, hpt, hgx, hhx]; simp [μ, f, v]
  have hmp := measurePreserving_coord0_stdGaussian_conv
  have hint_abs8 : Integrable (fun x : ℝ ↦ |x| ^ (8 : ℕ)) (gaussianReal 0 1) := by
    simpa [Real.rpow_natCast] using integrable_abs_rpow_gaussianReal_one_conv 8 (by norm_num)
  have hPoly : PolyGrowthAssumptions Pξ id μ σ 1 v vHat 1 0 0 0 := by
    refine ⟨IsC24On.of_contDiff 1 ?_, measurable_const, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ _ _ ↦ by simp [μ], fun _ _ _ ↦ ?_, fun t ht x ↦ ?_,
      isRdmNoise_stdGaussian_one_conv, fun i ↦ ?_⟩
    · exact (contDiff_fst.sub contDiff_const).exp
    · have hσ1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [frobenius_norm_sq]; simp)
      simp [σ, hσ1]
    · have hexp_der : deriv (fun s : ℝ ↦ Real.exp (s - 1)) = fun s ↦ Real.exp (s - 1) :=
        funext fun s ↦ by simp
      have hexp_bd : |Real.exp (t - 1)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [ht.2]
      have hpt_bd : ∀ α ∈ multiIndexSet24 1, |multiDeriv α v t x| ≤
          (if α = (1, 0) then (1 : ℝ) else 0) + (if α = (2, 0) then 1 else 0) := by
        intro α hα
        rw [mem_multiIndexSet24_iff] at hα
        by_cases hb0 : α.2 0 = 0
        · have hb_zero : α.2 = 0 := funext fun i ↦ by rw [Fin.eq_zero i]; exact hb0
          have hsum : ∑ i : Fin 1, α.2 i = 0 := by simp [hb0]
          have ha1 : α.1 = 1 ∨ α.1 = 2 := by omega
          rw [multiDeriv_apply, hb_zero]; simp_rw [iteratedSpatialPartial_zero]
          rcases ha1 with ha | ha
          · rw [ha, iteratedDeriv_one, hexp_der]
            have h1 : α = (1, 0) := Prod.ext ha hb_zero
            rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
            linarith [show (0 : ℝ) ≤ if α = (2, 0) then 1 else 0 by positivity]
          · rw [ha, iteratedDeriv_succ, iteratedDeriv_one, hexp_der, hexp_der]
            have h2 : α = (2, 0) := Prod.ext ha hb_zero
            rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
            linarith [show (0 : ℝ) ≤ if α = (1, 0) then 1 else 0 by positivity]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hb0
          have hsp : ∀ s, iteratedSpatialPartial α.2 (v s) x = 0 := fun s ↦ by
            rw [iteratedSpatialPartial_def]
            simp only [Fin.foldr_succ, Fin.foldr_zero, hk, Function.iterate_succ_apply]
            change (spatialPartial 0)^[k] (spatialPartial 0 (fun _ ↦ Real.exp (s - 1))) x = 0
            rw [spatialPartial_const_conv, spatialPartial_iterate_zero_conv]
          rw [multiDeriv_apply]; simp_rw [hsp]
          rw [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, iteratedDeriv_const_zero, abs_zero]
          positivity
      have hsum_le : ∑ α ∈ multiIndexSet24 1, |multiDeriv α v t x| ≤ 2 := by
        calc ∑ α ∈ multiIndexSet24 1, |multiDeriv α v t x|
            ≤ ∑ α ∈ multiIndexSet24 1,
                ((if α = (1, 0) then (1 : ℝ) else 0) + (if α = (2, 0) then 1 else 0)) :=
              Finset.sum_le_sum hpt_bd
          _ = (∑ α ∈ multiIndexSet24 1, if α = (1, 0) then (1 : ℝ) else 0) +
                (∑ α ∈ multiIndexSet24 1, if α = (2, 0) then 1 else 0) :=
              Finset.sum_add_distrib
          _ ≤ 1 + 1 := by
              rw [Finset.sum_ite_eq', Finset.sum_ite_eq']; gcongr <;> split_ifs <;> norm_num
          _ = 2 := by norm_num
      rw [Real.rpow_zero]; linarith
    · rw [Fin.eq_zero i, momentOrderBarM_apply]; norm_num
      exact (integrable_map_measure (continuous_abs.pow 8).measurable.aestronglyMeasurable
        hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hint_abs8)
  have hLip : LipschitzNonlinearAssumptions μ σ f 1 v 0 0 Cf 0 :=
    ⟨le_rfl, le_rfl, zero_le_one, le_rfl, fun _ _ _ _ _ ↦ by simp [μ],
      fun _ _ _ _ _ ↦ by simp [σ], fun _ _ _ y₁ y₂ ↦ by simp [f, Cf], fun _ _ _ _ ↦ by simp⟩
  have he_meas : Measurable (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) := by fun_prop
  have hIndep_pi : iIndepFun (fun (i : Fin 13) (ω : Fin 13 → ℝ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcoord_law : ∀ i : Fin 13, HasLaw (fun ω : Fin 13 → ℝ ↦ ω i) (gaussianReal 0 1) P :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 13 ↦ gaussianReal 0 1) i).map_eq⟩
  let vStep : ℝ≥0 := ⟨1 / 12, by norm_num⟩
  let Z : ℕ → (Fin 13 → ℝ) → ℝ := fun n ω ↦ ω 0 + Real.sqrt (1 / 12) *
    ∑ k ∈ Finset.range n, ω ⟨(k + 1) % 13, Nat.mod_lt (k + 1) (by decide)⟩
  let S : ℕ → Finset (Fin 13) := fun n ↦ insert 0
    ((Finset.range n).image fun k ↦ ⟨(k + 1) % 13, Nat.mod_lt (k + 1) (by decide)⟩)
  let c : Fin 13 → ℝ := fun i ↦ if i = 0 then 1 else Real.sqrt (1 / 12)
  have hX_eq : ∀ n : ℕ, emPath μ σ vHat 1 12 X₀ ξSeq n =
      fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Z n ω) := fun n ↦ by
    induction n with
    | zero => ext ω i; simp [Z, emPath_zero, X₀]
    | succ k ih =>
      ext ω i; rw [Fin.eq_zero i, emPath_succ, ih, emStep_apply, rdmShift_apply]
      simp [Z, ξSeq, μ, σ, Finset.sum_range_succ, mul_add]; ring
  have hS_notMem : ∀ {n : ℕ}, n < 12 →
      (⟨(n + 1) % 13, Nat.mod_lt (n + 1) (by decide)⟩ : Fin 13) ∉ S n := by
    intro n hn hmem
    rcases Finset.mem_insert.mp hmem with h0 | himg
    · have : (n + 1) % 13 = 0 := congr_arg Fin.val h0; omega
    · obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp himg
      rw [Finset.mem_range] at hk
      have : (k + 1) % 13 = (n + 1) % 13 := congr_arg Fin.val hkeq; omega
  have hZ_sum : ∀ {n : ℕ}, n ≤ 12 → ∀ ω : Fin 13 → ℝ, Z n ω = ∑ i ∈ S n, c i * ω i := by
    intro n hn ω
    induction n with
    | zero => simp [Z, S, c]
    | succ k ih =>
      have hk12 : k < 12 := hn
      let ik : Fin 13 := ⟨(k + 1) % 13, Nat.mod_lt (k + 1) (by decide)⟩
      have hik_ne0 : ik ≠ 0 := by intro h; have : (k + 1) % 13 = 0 := congr_arg Fin.val h; omega
      have hS_eq : S (k + 1) = insert ik (S k) := by
        ext j; simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range, ik]
        exact ⟨fun | .inl h => .inr (.inl h)
                   | .inr ⟨m, hm, h⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hm).elim
                       (fun hl ↦ .inr (.inr ⟨m, hl, h⟩)) (fun he ↦ .inl (he ▸ h.symm)),
               fun | .inl h => .inr ⟨k, Nat.lt_succ_self k, h.symm⟩
                   | .inr (.inl h) => .inl h
                   | .inr (.inr ⟨m, hm, h⟩) => .inr ⟨m, Nat.lt_succ_of_lt hm, h⟩⟩
      rw [hS_eq, Finset.sum_insert (hS_notMem hk12), ← ih hk12.le]
      simp [Z, Finset.sum_range_succ, c, hik_ne0, ik, mul_add]; ring
  have hZ_indep : ∀ {n : ℕ}, n < 12 → IndepFun (Z n)
      (fun ω : Fin 13 → ℝ ↦ ω ⟨(n + 1) % 13, Nat.mod_lt (n + 1) (by decide)⟩) P := by
    intro n hn
    let i₀ : Fin 13 := ⟨(n + 1) % 13, Nat.mod_lt (n + 1) (by decide)⟩
    have hdisj : Disjoint (S n) ({i₀} : Finset (Fin 13)) :=
      Finset.disjoint_singleton_right.mpr (hS_notMem hn)
    have hind := hIndep_pi.indepFun_finset (S n) {i₀} hdisj (fun i ↦ measurable_pi_apply i)
    let φ₁ : (S n → ℝ) → ℝ := fun v ↦ ∑ i : S n, c i.1 * v i
    let φ₂ : (({i₀} : Finset (Fin 13)) → ℝ) → ℝ := fun v ↦ v ⟨i₀, Finset.mem_singleton_self i₀⟩
    have hφ₁ : Measurable φ₁ := Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_pi_apply i)
    have hφ₂ : Measurable φ₂ := measurable_pi_apply _
    have hcomp1 : φ₁ ∘ (fun ω (i : S n) ↦ ω i) = Z n := by
      ext ω; simp only [Function.comp_def, φ₁]
      rw [Finset.sum_coe_sort (S n) (fun i ↦ c i * ω i), ← hZ_sum hn.le ω]
    simpa only [hcomp1, Function.comp_def, φ₂] using hind.comp hφ₁ hφ₂
  have hZ_law : ∀ {n : ℕ}, n ≤ 12 →
      HasLaw (Z n) (gaussianReal 0 (1 + (n : ℝ≥0) * vStep)) P := by
    intro n hn
    induction n with
    | zero => simpa [Z] using hcoord_law 0
    | succ k ih =>
      have hk12 : k < 12 := hn
      let i₀ : Fin 13 := ⟨(k + 1) % 13, Nat.mod_lt (k + 1) (by decide)⟩
      have hstep_law : HasLaw (fun ω : Fin 13 → ℝ ↦ Real.sqrt (1 / 12) * ω i₀)
          (gaussianReal 0 vStep) P := by
        have h1 := gaussianReal_const_mul (hcoord_law i₀) (Real.sqrt (1 / 12))
        refine ⟨h1.aemeasurable, h1.map_eq.trans ?_⟩
        congr 1; · exact mul_zero _
        · ext; simp [vStep]; rfl
      have hind : IndepFun (Z k) (fun ω : Fin 13 → ℝ ↦ Real.sqrt (1 / 12) * ω i₀) P :=
        (hZ_indep hk12).comp measurable_id (measurable_const.mul measurable_id)
      have hZ_succ : Z (k + 1) = Z k + fun ω ↦ Real.sqrt (1 / 12) * ω i₀ := by
        ext ω; simp [Z, Finset.sum_range_succ, mul_add, i₀]; ring
      have hadd := gaussianReal_add_gaussianReal_of_indepFun hind (ih hk12.le) hstep_law
      rw [← hZ_succ, zero_add] at hadd
      refine ⟨by fun_prop, hadd.trans ?_⟩
      congr 1; push_cast; ring
  have hEM : EulerMaruyamaMomentAssumptions P μ σ vHat 1 12 X₀ ξSeq Pξ
      (growthExponentBarP 0 0 0) 1 := by
    refine ⟨inferInstance, le_rfl, measurable_const, fun _ _ ↦ measurable_const,
      by fun_prop, fun _ ↦ by fun_prop, ?_, ?_, ?_, ?_, ?_⟩
    · intro n _
      let i₀ : Fin 13 := ⟨(n + 1) % 13, Nat.mod_lt (n + 1) (by decide)⟩
      have hcomp : (ξSeq (n + 1)) = (@WithLp.toLp 2 (Fin 1 → ℝ)) ∘
          ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ∘ (fun ω : Fin 13 → ℝ ↦ ω i₀)) := rfl
      have hm1 : Measurable (@WithLp.toLp 2 (Fin 1 → ℝ)) := by fun_prop
      have hm2 : Measurable (MeasurableEquiv.funUnique (Fin 1) ℝ).symm :=
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable
      rw [hcomp, ← Measure.map_map hm1 (hm2.comp (measurable_pi_apply i₀)),
        ← Measure.map_map hm2 (measurable_pi_apply i₀), (hcoord_law i₀).map_eq,
        (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)).symm.map_eq,
        map_pi_eq_stdGaussian]; rfl
    · intro n hn; rw [hX_eq n]; exact (hZ_indep hn).comp he_meas he_meas
    · intro n hn; rw [hX_eq n]
      exact hasPDF_lift1_gaussian (by fun_prop)
        ((add_pos_of_pos_of_nonneg zero_lt_one (by positivity)).ne') (hZ_law hn).map_eq
    · intro n _; rw [growthExponentBarP_apply]; norm_num
    · intro n _; rw [growthExponentBarP_apply]; norm_num
  have hM0_pos : 0 < momentFunctional P (emPath μ σ vHat 1 12 X₀ ξSeq) 1 12 0 2
      (fun t x ↦ v t x - vHat t x) := by
    have hX0_meas := measurable_emPath_conv hEM hPoly.measurable_vHat 0
    have hsm : StronglyMeasurable fun x : EuclideanSpace ℝ (Fin 1) ↦
        |(fun t x ↦ v t x - vHat t x) (timeGrid 1 12 0) x| ^ 2 := by
      have hce : (fun x : EuclideanSpace ℝ (Fin 1) ↦
          |(fun t x ↦ v t x - vHat t x) (timeGrid 1 12 0) x| ^ 2) =
          fun _ ↦ |Real.exp (-1)| ^ 2 := by ext x; simp [v, vHat]
      rw [hce]; exact stronglyMeasurable_const
    rw [momentFunctional_two_eq_integral_map hX0_meas (hEM.hasPDF_path 0 (Nat.zero_le 12)) hsm,
      integral_map hX0_meas.aemeasurable hsm.aestronglyMeasurable]
    simp only [timeGrid_zero, v, vHat, sub_zero, zero_sub, sq_abs, integral_const,
      probReal_univ, one_smul]
    exact sq_pos_of_pos (Real.exp_pos _)
  have hInt_term : Integrable (fun ω ↦
      |v (timeGrid 1 12 12) (emPath μ σ vHat 1 12 X₀ ξSeq 12 ω) -
        vHat (timeGrid 1 12 12) (emPath μ σ vHat 1 12 X₀ ξSeq 12 ω)| ^ 2) P := by
    have hrew : (fun ω ↦ |v (timeGrid 1 12 12) (emPath μ σ vHat 1 12 X₀ ξSeq 12 ω) -
        vHat (timeGrid 1 12 12) (emPath μ σ vHat 1 12 X₀ ξSeq 12 ω)| ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; rw [timeGrid_self 1 (by decide : (12 : ℕ) ≠ 0)]; simp [v, vHat]
    rw [hrew]; exact integrable_const 1
  have hInt_loss : ∀ n < 12, Integrable (fun ω ↦
      |∫ ωξ, rdmResidual μ σ f (1 / (12 : ℝ)) vHat (timeGrid 1 12 n)
        (emPath μ σ vHat 1 12 X₀ ξSeq n ω) (id ωξ) ∂Pξ| ^ 2) P := fun _ _ ↦ by
    simp only [rdmResidual_apply, vHat, f, sub_self, zero_div, integral_zero, abs_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact integrable_zero _ _ P
  have hconv := convergence_moment_bound_of_pos (by norm_num : 1 ≤ 1) zero_lt_one
    (by norm_num : 0 < 12) hPDE hPoly hLip hEM Measure.map_id (fun _ _ ↦ measurable_snd)
    hInt_term hInt_loss (by norm_num [Cf]) (by norm_num [Cf])
  exact ⟨zero_lt_one, hPDE, hPoly, hLip, hEM, hM0_pos, hconv⟩

end JointNonVacuity

end Papers.arxiv_2506_20308
