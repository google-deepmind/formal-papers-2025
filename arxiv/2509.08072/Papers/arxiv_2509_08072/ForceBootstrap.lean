module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2509_08072.DensityGradientDecay

import PaperLib.Analysis.KineticTransport.KernelInterpolation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Self-Consistent Force-Field Regularity and Dispersive Bootstrap (`arXiv:2509.08072v1`)

Spatial $C^1$ regularity, joint continuity of the force field and its spatial Jacobian, and the
uniform-in-$c$ ($1 \le c \le \infty$) dispersive bootstrap closure for
`selfForceField β w (perturbedFlowDist c E f₀)`.

## Main declarations

- `IsDecayingForceField.mono`: amplitude monotonicity of the dispersive force-field hypothesis.
- `contDiff_selfForceField_perturbedFlowDist`, `fderiv_selfForceField_perturbedFlowDist_apply`,
  `continuous_uncurry_selfForceField_perturbedFlowDist`,
  `continuous_fderiv_selfForceField_perturbedFlowDist`: $C^1$ regularity and joint continuity.
- `forceBootstrapConst`, `forceBootstrapConst_pos`,
  `isDecayingForceField_selfForceField_perturbedFlowDist`: uniform-in-$c$ dispersive force-field
  bootstrap closure.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 4.1 (`(4.1)`--`(4.2)`): self-consistent force-field regularity
  and dispersive bootstrap estimate.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 5. Self-Consistent Force-Field Regularity and Dispersive Bootstrap Closure -/

section SelfForceFieldBootstrap

/-- Monotonicity of `IsDecayingForceField α η₀ E` in the amplitude parameter `η₀`. -/
lemma IsDecayingForceField.mono {α η₀ η₁ : ℝ} {E : ℝ → E3 → E3}
    (hE : IsDecayingForceField α η₀ E) (hη : η₀ ≤ η₁) :
    IsDecayingForceField α η₁ E :=
  ⟨hE.1, hE.2.1, hE.2.2.1, fun t ht x y ↦ (hE.2.2.2 t ht x y).trans hη⟩

private lemma norm_relativisticVelocity_le (c : WithTop ℝ) (p : E3) :
    ‖KineticTransport.relativisticVelocity c p‖ ≤ ‖p‖ := by
  rw [KineticTransport.relativisticVelocity_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (KineticTransport.lorentzFactor_pos c p).le)]
  exact mul_le_of_le_one_left (norm_nonneg p)
    (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c p))

private lemma exists_compact_time_density_spatial_decay {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {s η : ℝ} (hs : 3 < s)
    {f₀ : E3 → E3 → ℝ} (hf₀ : IsSmallInitialData s η f₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (-T) T, ∀ y : E3,
      |momentumAverage (perturbedFlowDist c E f₀ t) y| ≤
        K * TauCeti.PDE.japaneseBracket y ^ (-min s 4) ∧
      ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) y‖ ≤
        K * TauCeti.PDE.japaneseBracket y ^ (-min s 4) := by
  set s₀ := min s 4; have hs₀_pos : 0 ≤ s₀ := le_min (by linarith) (by norm_num)
  have hη_nn : 0 ≤ η := hf₀.nonneg
  obtain ⟨R, D, hR_nn, hD_nn, hRD⟩ := exists_compact_finiteWaveOpInv_bounds hE c hT
  have hp4_int := integrable_jb_neg_rpow_E3 (r := 4) (by norm_num)
  set J₄ := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-4 : ℝ)
  have hJ₄_nn : 0 ≤ J₄ := integral_nonneg fun p ↦
    Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos p).le _
  set C_t := Real.sqrt 2 * (1 + T) * (1 + R)
  have hCt_pos : 0 < C_t := by dsimp [C_t]; positivity
  have hf_b : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s₀ * TauCeti.PDE.japaneseBracket p ^ (8 : ℝ) * |f₀ x p| ≤ η ∧
      TauCeti.PDE.japaneseBracket x ^ s₀ * TauCeti.PDE.japaneseBracket p ^ (8 : ℝ) *
        ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ η := fun x p ↦ by
    have hmul := Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket x)
      (min_le_left s 4)
    have hw := hf₀.weighted_eight x p; rw [show (8 : ℝ) = (8 : ℕ) from rfl, Real.rpow_natCast]
    have hp8 := pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 8
    exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul hp8)
        (abs_nonneg _)).trans hw.1,
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul hp8)
        (norm_nonneg _)).trans hw.2.1⟩
  have hpt_bound : ∀ {t : ℝ}, t ∈ Set.Icc (-T) T → ∀ y p : E3,
      |wavePullbackDist c E f₀ t (y - t • KineticTransport.relativisticVelocity c p) p| ≤
        (1 + R) ^ (s₀ + 8) * η * C_t ^ s₀ * TauCeti.PDE.japaneseBracket y ^ (-s₀) *
          TauCeti.PDE.japaneseBracket p ^ (-4 : ℝ) ∧
      ‖fderiv ℝ (fun y' ↦ wavePullbackDist c E f₀ t y' p)
          (y - t • KineticTransport.relativisticVelocity c p)‖ ≤
        D * (1 + R) ^ (s₀ + 8) * η * C_t ^ s₀ * TauCeti.PDE.japaneseBracket y ^ (-s₀) *
          TauCeti.PDE.japaneseBracket p ^ (-4 : ℝ) := fun {t} ht y p ↦ by
    set z := y - t • KineticTransport.relativisticVelocity c p
    have hz_pos := TauCeti.PDE.japaneseBracket_pos z
    have hp_pos := TauCeti.PDE.japaneseBracket_pos p
    have hy_pos := TauCeti.PDE.japaneseBracket_pos y
    have hsub : TauCeti.PDE.japaneseBracket (t • KineticTransport.relativisticVelocity c p) ≤
        (1 + T) * TauCeti.PDE.japaneseBracket p := by
      rw [TauCeti.PDE.japaneseBracket_apply,
        Real.sqrt_le_left (mul_nonneg (by positivity) (TauCeti.PDE.japaneseBracket_nonneg p)),
        mul_pow, TauCeti.PDE.japaneseBracket_sq, norm_smul, Real.norm_eq_abs]
      have hsq := pow_le_pow_left₀ (by positivity)
        (mul_le_mul (abs_le.mpr ht) (norm_relativisticVelocity_le c p) (norm_nonneg _) hT) 2
      nlinarith [sq_nonneg T, sq_nonneg ‖p‖, norm_nonneg p]
    have hjb_y : TauCeti.PDE.japaneseBracket y ≤ (Real.sqrt 2 * (1 + T)) *
        (TauCeti.PDE.japaneseBracket z * TauCeti.PDE.japaneseBracket p) := by
      have hpeetre := TauCeti.PDE.japaneseBracket_le_mul_sub y z
      rw [sub_sub_cancel] at hpeetre
      exact hpeetre.trans ((mul_le_mul_of_nonneg_left hsub
        (mul_nonneg (Real.sqrt_nonneg _) hz_pos.le)).trans_eq (by ring))
    have hpow_y : TauCeti.PDE.japaneseBracket y ^ s₀ ≤ (Real.sqrt 2 * (1 + T)) ^ s₀ *
        (TauCeti.PDE.japaneseBracket z ^ s₀ * TauCeti.PDE.japaneseBracket p ^ s₀) := by
      have hst := Real.rpow_le_rpow hy_pos.le hjb_y hs₀_pos
      rwa [Real.mul_rpow (by positivity) (mul_nonneg hz_pos.le hp_pos.le),
        Real.mul_rpow hz_pos.le hp_pos.le] at hst
    have hz_inv : TauCeti.PDE.japaneseBracket z ^ (-s₀) ≤ (Real.sqrt 2 * (1 + T)) ^ s₀ *
        TauCeti.PDE.japaneseBracket y ^ (-s₀) * TauCeti.PDE.japaneseBracket p ^ s₀ := by
      rw [Real.rpow_neg hz_pos.le, Real.rpow_neg hy_pos.le, inv_le_iff_one_le_mul₀
        (Real.rpow_pos_of_pos hz_pos s₀)]
      have hy_s : 0 < TauCeti.PDE.japaneseBracket y ^ s₀ := Real.rpow_pos_of_pos hy_pos s₀
      calc (1 : ℝ) = TauCeti.PDE.japaneseBracket y ^ s₀ *
            (TauCeti.PDE.japaneseBracket y ^ s₀)⁻¹ := (mul_inv_cancel₀ hy_s.ne').symm
        _ ≤ ((Real.sqrt 2 * (1 + T)) ^ s₀ * (TauCeti.PDE.japaneseBracket z ^ s₀ *
              TauCeti.PDE.japaneseBracket p ^ s₀)) * (TauCeti.PDE.japaneseBracket y ^ s₀)⁻¹ :=
            mul_le_mul_of_nonneg_right hpow_y (inv_nonneg.mpr hy_s.le)
        _ = (Real.sqrt 2 * (1 + T)) ^ s₀ * (TauCeti.PDE.japaneseBracket y ^ s₀)⁻¹ *
              TauCeti.PDE.japaneseBracket p ^ s₀ * TauCeti.PDE.japaneseBracket z ^ s₀ := by ring
    have hp_comb : TauCeti.PDE.japaneseBracket p ^ s₀ * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) ≤
        TauCeti.PDE.japaneseBracket p ^ (-4 : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      exact Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket p)
        (by linarith [min_le_right s 4])
    have hR1 : (Real.sqrt 2 * (1 + T)) ^ s₀ ≤ C_t ^ s₀ := Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith)) hs₀_pos
    have hjb_inv : TauCeti.PDE.japaneseBracket z ^ (-s₀) *
        TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) ≤
        C_t ^ s₀ * TauCeti.PDE.japaneseBracket y ^ (-s₀) *
          TauCeti.PDE.japaneseBracket p ^ (-4 : ℝ) :=
      ((mul_le_mul_of_nonneg_right hz_inv (Real.rpow_nonneg hp_pos.le _)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hp_comb (mul_nonneg (by positivity)
          (Real.rpow_nonneg hy_pos.le _))).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hR1 (Real.rpow_nonneg hy_pos.le _))
            (Real.rpow_nonneg hp_pos.le _)))
    have hC_step : (1 + R) ^ (s₀ + 8) * η *
        (TauCeti.PDE.japaneseBracket z ^ (-s₀) * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ)) ≤
        (1 + R) ^ (s₀ + 8) * η * C_t ^ s₀ * TauCeti.PDE.japaneseBracket y ^ (-s₀) *
          TauCeti.PDE.japaneseBracket p ^ (-4 : ℝ) :=
      (mul_le_mul_of_nonneg_left hjb_inv (by positivity)).trans_eq (by ring)
    have hv1 := (norm_comp_waveOp_le_japaneseBracket_neg (R := R) (s := s₀) (r := 8) (B := η)
      hR_nn hs₀_pos (by norm_num) (hRD t ht (z, p)).1 (H := f₀)
      (by rw [Real.norm_eq_abs]; exact (hf_b _ _).1)).2
    have hv2 := (norm_comp_waveOp_le_japaneseBracket_neg (R := R) (s := s₀) (r := 8) (B := η)
      hR_nn hs₀_pos (by norm_num) (hRD t ht (z, p)).1
      (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v)) (hf_b _ _).2).2
    rw [max_eq_left hη_nn] at hv1 hv2
    refine ⟨(hv1.trans_eq (by ring)).trans hC_step, ?_⟩
    exact ((norm_fderiv_wavePullbackDist_axis_le hE c hf₀.contDiff z p
      (hRD t ht (z, p)).2).1.trans
      (mul_le_mul_of_nonneg_left (hv2.trans_eq (by ring)) hD_nn)).trans
      ((mul_le_mul_of_nonneg_left hC_step hD_nn).trans_eq (by ring))
  set K₀ := (1 + R) ^ (s₀ + 8) * η * C_t ^ s₀ * J₄
  have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
  refine ⟨max 1 D * K₀, mul_nonneg (by positivity) hK₀_nn, fun t ht y ↦ ⟨?_, ?_⟩⟩
  · have hρ_int : Integrable (fun p : E3 ↦
        wavePullbackDist c E f₀ t (y - t • KineticTransport.relativisticVelocity c p) p) volume :=
      (hp4_int.const_mul ((1 + R) ^ (s₀ + 8) * η * C_t ^ s₀ *
        TauCeti.PDE.japaneseBracket y ^ (-s₀))).mono'
        (hf₀.contDiff.continuous.comp ((contDiff_finiteWaveOpInv hE c t).continuous.comp
          ((continuous_const.sub ((KineticTransport.contDiff_relativisticVelocity
            c).continuous.const_smul t)).prodMk continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ (hpt_bound ht y p).1)
    rw [momentumAverage_perturbedFlowDist_eq, interpFreeFlowIntegral_one_eq, ← Real.norm_eq_abs]
    calc ‖∫ p : E3, wavePullbackDist c E f₀ t
            (y - t • KineticTransport.relativisticVelocity c p) p‖
        ≤ ∫ p : E3, ‖wavePullbackDist c E f₀ t
            (y - t • KineticTransport.relativisticVelocity c p) p‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ p : E3, ((1 + R) ^ (s₀ + 8) * η * C_t ^ s₀ * TauCeti.PDE.japaneseBracket y ^ (-s₀)) *
            TauCeti.PDE.japaneseBracket p ^ (-4 : ℝ) :=
          integral_mono hρ_int.norm (hp4_int.const_mul _) fun p ↦ by
            simpa [mul_assoc] using (hpt_bound ht y p).1
      _ = K₀ * TauCeti.PDE.japaneseBracket y ^ (-s₀) := by
          rw [integral_const_mul]; change _ * J₄ = _; dsimp [K₀]; ring
      _ ≤ max 1 D * K₀ * TauCeti.PDE.japaneseBracket y ^ (-s₀) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK₀_nn (le_max_left 1 D))
            (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos y).le _)
  · rw [fderiv_momentumAverage_perturbedFlowDist hE c hf₀.contDiff
      (hf₀.five_bounds (by linarith)) t y]
    have hfd_int : Integrable (fun p : E3 ↦ fderiv ℝ (fun y' ↦ wavePullbackDist c E f₀ t y' p)
        (y - t • KineticTransport.relativisticVelocity c p)) volume :=
      (hp4_int.const_mul (D * (1 + R) ^ (s₀ + 8) * η * C_t ^ s₀ *
        TauCeti.PDE.japaneseBracket y ^ (-s₀))).mono'
        ((continuous_fderiv_wavePullbackDist_fst_joint hE c hf₀.contDiff).comp
          (continuous_const.prodMk ((continuous_const.sub
            ((KineticTransport.contDiff_relativisticVelocity
              c).continuous.const_smul t)).prodMk continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ (hpt_bound ht y p).2)
    calc ‖∫ p : E3, fderiv ℝ (fun y' ↦ wavePullbackDist c E f₀ t y' p)
            (y - t • KineticTransport.relativisticVelocity c p)‖
        ≤ ∫ p : E3, ‖fderiv ℝ (fun y' ↦ wavePullbackDist c E f₀ t y' p)
            (y - t • KineticTransport.relativisticVelocity c p)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ p : E3, (D * (1 + R) ^ (s₀ + 8) * η * C_t ^ s₀ *
            TauCeti.PDE.japaneseBracket y ^ (-s₀)) *
            TauCeti.PDE.japaneseBracket p ^ (-4 : ℝ) :=
          integral_mono hfd_int.norm (hp4_int.const_mul _) fun p ↦ by
            simpa [mul_assoc] using (hpt_bound ht y p).2
      _ = D * K₀ * TauCeti.PDE.japaneseBracket y ^ (-s₀) := by
          rw [integral_const_mul]; change _ * J₄ = _; dsimp [K₀]; ring
      _ ≤ max 1 D * K₀ * TauCeti.PDE.japaneseBracket y ^ (-s₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 D) hK₀_nn)
            (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos y).le _)

private lemma integrable_kernel_mul_jb_neg_rpow {α C_w s₀ : ℝ}
    {K : E3 → E3} (hK : ShortRangeKernel α C_w K) (hs₀ : 3 < s₀) :
    Integrable (fun z : E3 ↦ TauCeti.PDE.japaneseBracket z ^ (-s₀) * ‖K z‖) volume := by
  have hα2 : α < 2 := hK.2.1; have hC : 0 ≤ C_w := hK.2.2.1.le
  have hK_meas := hK.2.2.2.1; have hK_bound := hK.2.2.2.2
  have haesm : AEStronglyMeasurable
      (fun z : E3 ↦ TauCeti.PDE.japaneseBracket z ^ (-s₀) * ‖K z‖) volume :=
    (TauCeti.PDE.contDiff_japaneseBracket.continuous.rpow_const
      (fun _ ↦ Or.inl (TauCeti.PDE.japaneseBracket_pos _).ne')).aestronglyMeasurable.mul
      hK_meas.norm.aestronglyMeasurable
  have h_ball : IntegrableOn (fun z : E3 ↦ TauCeti.PDE.japaneseBracket z ^ (-s₀) * ‖K z‖)
      (Metric.ball (0 : E3) 1) volume := by
    have hrpow := (TauCeti.integrableOn_norm_rpow_ball (E := E3) (mu := volume) (s := -(α + 1))
      (R := 1) (by rw [finrank_euclideanSpace_fin]; norm_num; linarith)).const_mul C_w
    refine hrpow.mono' haesm.restrict
      (ae_restrict_of_ae ((ae_iff.mpr (by simp : volume {z : E3 | ¬ z ≠ 0} = 0)).mono
        fun z hz ↦ ?_))
    have hjb_le : TauCeti.PDE.japaneseBracket z ^ (-s₀) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (TauCeti.PDE.one_le_japaneseBracket z) (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg
      (TauCeti.PDE.japaneseBracket_pos z).le _) (norm_nonneg _))]
    exact (mul_le_mul hjb_le (hK_bound z hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h_compl : IntegrableOn (fun z : E3 ↦ TauCeti.PDE.japaneseBracket z ^ (-s₀) * ‖K z‖)
      (Metric.ball (0 : E3) 1)ᶜ volume := by
    refine ((integrable_jb_neg_rpow_E3 hs₀).const_mul C_w).integrableOn.mono' haesm.restrict
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun z hz ↦ ?_)
    have h1z : 1 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hKz : ‖K z‖ ≤ C_w := (hK_bound z (norm_pos_iff.mp (zero_lt_one.trans_le h1z))).trans
      (mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos h1z (by linarith [hK.1])))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg
      (TauCeti.PDE.japaneseBracket_pos z).le _) (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_left hKz
      (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos z).le _)).trans_eq (mul_comm _ _)
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : E3) 1)]
  exact h_ball.union h_compl

private lemma jb_sub_neg_rpow_le_ball {s₀ : ℝ} (hs₀ : 0 ≤ s₀) {x₀ x z : E3}
    (hx : x ∈ Metric.ball x₀ 1) :
    TauCeti.PDE.japaneseBracket (x - z) ^ (-s₀) ≤
      (Real.sqrt 2 * (1 + ‖x₀‖ + 1)) ^ s₀ * TauCeti.PDE.japaneseBracket z ^ (-s₀) := by
  have hx_le : TauCeti.PDE.japaneseBracket x ≤ 1 + ‖x₀‖ + 1 := by
    have hnx : ‖x‖ ≤ ‖x₀‖ + 1 := by
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + 1 := add_le_add
            (by simpa [Metric.mem_ball, dist_eq_norm] using hx.le) le_rfl |>.trans_eq (add_comm _ _)
    rw [TauCeti.PDE.japaneseBracket_apply, Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg x, norm_nonneg x₀]
  have hp0 := TauCeti.PDE.japaneseBracket_le_mul_sub z x
  rw [show z - x = -(x - z) from (neg_sub x z).symm,
    TauCeti.PDE.japaneseBracket_apply (-(x - z)), norm_neg,
    ← TauCeti.PDE.japaneseBracket_apply (x - z)] at hp0
  have hxz_pos := TauCeti.PDE.japaneseBracket_pos (x - z)
  have hz_pos := TauCeti.PDE.japaneseBracket_pos z
  have hpow : TauCeti.PDE.japaneseBracket z ^ s₀ ≤
      (Real.sqrt 2 * (1 + ‖x₀‖ + 1)) ^ s₀ * TauCeti.PDE.japaneseBracket (x - z) ^ s₀ :=
    (Real.rpow_le_rpow hz_pos.le ((hp0.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx_le (Real.sqrt_nonneg _)) hxz_pos.le).trans_eq (by ring)))
      hs₀).trans_eq (Real.mul_rpow (by positivity) hxz_pos.le)
  rw [Real.rpow_neg hxz_pos.le, Real.rpow_neg hz_pos.le,
    inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hxz_pos s₀)]
  have hzs_pos : 0 < TauCeti.PDE.japaneseBracket z ^ s₀ := Real.rpow_pos_of_pos hz_pos s₀
  calc (1 : ℝ) = TauCeti.PDE.japaneseBracket z ^ s₀ * (TauCeti.PDE.japaneseBracket z ^ s₀)⁻¹ :=
        (mul_inv_cancel₀ hzs_pos.ne').symm
    _ ≤ ((Real.sqrt 2 * (1 + ‖x₀‖ + 1)) ^ s₀ * TauCeti.PDE.japaneseBracket (x - z) ^ s₀) *
          (TauCeti.PDE.japaneseBracket z ^ s₀)⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hzs_pos.le)
    _ = (Real.sqrt 2 * (1 + ‖x₀‖ + 1)) ^ s₀ * (TauCeti.PDE.japaneseBracket z ^ s₀)⁻¹ *
          TauCeti.PDE.japaneseBracket (x - z) ^ s₀ := by ring

private lemma norm_smulRight_le_E3 (L : E3 →L[ℝ] ℝ) (v : E3) :
    ‖ContinuousLinearMap.smulRight L v‖ ≤ ‖L‖ * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg L) (norm_nonneg v)) fun u ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm L u) (norm_nonneg v)).trans_eq
      (by ring)

private lemma aesm_fderiv_smulRight_sub {g : E3 → E3 →L[ℝ] ℝ} (hg : Continuous g)
    {K : E3 → E3} (hK : Measurable K) :
    AEStronglyMeasurable (fun z : E3 ↦ ContinuousLinearMap.smulRight (g z) (K z)) volume :=
  (((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp continuous_fst).clm_apply
    continuous_snd).comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.prodMk hK.aestronglyMeasurable)

private lemma hasFDerivAt_selfForceField_perturbedFlowDist {c : WithTop ℝ} {α C_w s η : ℝ}
    (hs : 3 < s) {w : E3 → ℝ} (hK : ShortRangeKernel α C_w (gradient w))
    {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (β : ℝ) (t : ℝ) (x : E3) :
    HasFDerivAt (selfForceField β w (perturbedFlowDist c E f₀) t)
      (β • ∫ y : E3, ContinuousLinearMap.smulRight
        (fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) y) (gradient w (x - y))) x := by
  set s₀ := min s 4; have hs₀ : 3 < s₀ := lt_min hs (by norm_num)
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := exists_compact_time_density_spatial_decay hE c hs hf₀ (abs_nonneg t)
  have ht_mem : t ∈ Set.Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  have hρ_cd :=
    contDiff_momentumAverage_perturbedFlowDist hE c hf₀.contDiff (hf₀.five_bounds (by linarith)) t
  have hK_jb := integrable_kernel_mul_jb_neg_rpow hK hs₀
  let M_x : ℝ := K₀ * (Real.sqrt 2 * (1 + ‖x‖ + 1)) ^ s₀
  let F : E3 → E3 → E3 := fun x' z ↦
    momentumAverage (perturbedFlowDist c E f₀ t) (x' - z) • gradient w z
  let F' : E3 → E3 → (E3 →L[ℝ] E3) := fun x' z ↦
    ContinuousLinearMap.smulRight
      (fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) (x' - z)) (gradient w z)
  have hF_meas : ∀ x' : E3, AEStronglyMeasurable (F x') volume := fun x' ↦
    (hρ_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      hK.2.2.2.1.aestronglyMeasurable
  have hF_dom : Integrable (fun z : E3 ↦ F x z) volume :=
    (hK_jb.const_mul M_x).mono' (hF_meas x) (ae_of_all _ fun z ↦ by
      dsimp only [F]; rw [norm_smul, Real.norm_eq_abs]
      exact ((mul_le_mul_of_nonneg_right (hK₀ t ht_mem (x - z)).1 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (jb_sub_neg_rpow_le_ball
          (by linarith) (Metric.mem_ball_self zero_lt_one)) hK₀_nn) (norm_nonneg _))).trans_eq
          (by dsimp [M_x]; ring))
  have hint_diff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall hF_meas) hF_dom
    (aesm_fderiv_smulRight_sub
      ((hρ_cd.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
      hK.2.2.2.1)
    (ae_of_all _ fun z x' hx' ↦ ((norm_smulRight_le_E3 _ _).trans (mul_le_mul_of_nonneg_right
      (hK₀ t ht_mem (x' - z)).2 (norm_nonneg _))).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (jb_sub_neg_rpow_le_ball (by linarith) hx') hK₀_nn)
        (norm_nonneg _)).trans_eq (by dsimp [M_x]; ring)))
    (hK_jb.const_mul M_x)
    (ae_of_all _ fun z x' _ ↦ (((hρ_cd.differentiable one_ne_zero (x' - z)).hasFDerivAt.comp x'
      ((hasFDerivAt_id x').sub_const z)).smul_const (gradient w z)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ rfl))
  have hmain : HasFDerivAt (selfForceField β w (perturbedFlowDist c E f₀) t)
      (β • ∫ z : E3, F' x z) x :=
    (hint_diff.const_smul β).congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ by
      dsimp only [Pi.smul_apply]; rw [selfForceField_apply]; congr 1
      rw [show (fun y : E3 ↦ momentumAverage (perturbedFlowDist c E f₀ t) y • gradient w (x' - y)) =
        fun y ↦ F x' (x' - y) from funext fun y ↦ by simp [F],
        integral_sub_left_eq_self (F x') volume x'])
  simpa only [show (∫ y : E3, ContinuousLinearMap.smulRight
      (fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) y) (gradient w (x - y))) =
      ∫ z : E3, F' x z from by
    rw [show (fun y : E3 ↦ ContinuousLinearMap.smulRight
        (fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) y) (gradient w (x - y))) =
      fun y ↦ F' x (x - y) from funext fun y ↦ by simp [F'],
      integral_sub_left_eq_self (F' x) volume x]] using hmain

private lemma continuousAt_convolution_of_spatial_decay {c : WithTop ℝ} {P V : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α C_w s η : ℝ} (hs : 3 < s) {w : E3 → ℝ} (hK : ShortRangeKernel α C_w (gradient w))
    {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {t₀ : P → ℝ} (ht₀_cont : Continuous t₀)
    {x₀ : P → E3} (hx₀_cont : Continuous x₀) {G : P → E3 → V}
    (hG_meas : ∀ q : P, AEStronglyMeasurable (G q) volume)
    (hG_bound : ∀ K₀ : ℝ, 0 ≤ K₀ → ∀ T : ℝ, 0 ≤ T →
      (∀ t ∈ Set.Icc (-T) T, ∀ y : E3,
        |momentumAverage (perturbedFlowDist c E f₀ t) y| ≤
          K₀ * TauCeti.PDE.japaneseBracket y ^ (-min s 4) ∧
        ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) y‖ ≤
          K₀ * TauCeti.PDE.japaneseBracket y ^ (-min s 4)) →
      ∀ q₀ : P, ∀ q ∈ (t₀ ⁻¹' Set.Icc (-T) T) ∩ (x₀ ⁻¹' Metric.ball (x₀ q₀) 1), ∀ z : E3,
        ‖G q z‖ ≤ K₀ * (Real.sqrt 2 * (1 + ‖x₀ q₀‖ + 1)) ^ (min s 4) *
          (TauCeti.PDE.japaneseBracket z ^ (-min s 4) * ‖gradient w z‖))
    (hG_cont : ∀ z : E3, Continuous (fun q : P ↦ G q z)) :
    Continuous (fun q : P ↦ ∫ z : E3, G q z) := by
  set s₀ := min s 4; have hs₀ : 3 < s₀ := lt_min hs (by norm_num)
  have hK_jb := integrable_kernel_mul_jb_neg_rpow hK hs₀
  rw [continuous_iff_continuousAt]; intro q₀
  set T := |t₀ q₀| + 1
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := exists_compact_time_density_spatial_decay hE c hs hf₀
    (by positivity : 0 ≤ T)
  let S : Set P := (t₀ ⁻¹' Metric.ball (t₀ q₀) 1) ∩ (x₀ ⁻¹' Metric.ball (x₀ q₀) 1)
  have hS_nhds : S ∈ 𝓝 q₀ :=
    (Metric.isOpen_ball.preimage ht₀_cont).inter (Metric.isOpen_ball.preimage hx₀_cont)
      |>.mem_nhds ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩
  have hS_sub : S ⊆ (t₀ ⁻¹' Set.Icc (-T) T) ∩ (x₀ ⁻¹' Metric.ball (x₀ q₀) 1) :=
    fun q hq ↦ ⟨mem_Icc_of_mem_ball_fst (q := (t₀ q, x₀ q)) (q₀ := (t₀ q₀, x₀ q₀))
      ⟨hq.1, mem_univ _⟩, hq.2⟩
  exact (continuousOn_of_dominated (s := S) (F := G) (fun q _ ↦ hG_meas q)
    (fun q hq ↦ ae_of_all _ (hG_bound K₀ hK₀_nn T (by positivity) hK₀ q₀ q (hS_sub hq)))
    (hK_jb.const_mul (K₀ * (Real.sqrt 2 * (1 + ‖x₀ q₀‖ + 1)) ^ s₀))
    (ae_of_all _ fun z ↦ (hG_cont z).continuousOn)).continuousAt hS_nhds

/-- Spatial $C^1$ regularity (`ContDiff ℝ 1`) of `selfForceField β w (perturbedFlowDist c E f₀) t`
for every $t \in \mathbb{R}$ when `gradient w` is a `ShortRangeKernel`, `E` is compact-time
bounded $C^1_b$, and `f₀` satisfies `IsSmallInitialData s η f₀` with $s > 3$. -/
theorem contDiff_selfForceField_perturbedFlowDist {c : WithTop ℝ} {α C_w s η : ℝ}
    (hs : 3 < s) {w : E3 → ℝ} (hK : ShortRangeKernel α C_w (gradient w))
    {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (β t : ℝ) :
    ContDiff ℝ 1 (selfForceField β w (perturbedFlowDist c E f₀) t) := by
  have hρ_cd :=
    contDiff_momentumAverage_perturbedFlowDist hE c hf₀.contDiff (hf₀.five_bounds (by linarith)) t
  let G : E3 → E3 → (E3 →L[ℝ] E3) := fun x z ↦ ContinuousLinearMap.smulRight
    (fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) (x - z)) (gradient w z)
  have hcont := continuousAt_convolution_of_spatial_decay (c := c) hs hK hE hf₀
    (continuous_const (y := t)) continuous_id (G := G)
    (fun _ ↦ aesm_fderiv_smulRight_sub
      ((hρ_cd.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)) hK.2.2.2.1)
    (fun K₀ hK₀_nn T _ hK₀ x₀ x hx z ↦ ((norm_smulRight_le_E3 _ _).trans
      (mul_le_mul_of_nonneg_right (hK₀ t hx.1 (x - z)).2 (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (jb_sub_neg_rpow_le_ball (by linarith [lt_min hs (by norm_num : (3 : ℝ) < 4)]) hx.2)
          hK₀_nn) (norm_nonneg _)).trans_eq (by ring)))
    (fun z ↦ ((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp
      ((hρ_cd.continuous_fderiv one_ne_zero).comp (continuous_id.sub continuous_const))).clm_apply
        continuous_const)
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦
      (hasFDerivAt_selfForceField_perturbedFlowDist hs hK hE hf₀ β t x).differentiableAt,
    (hcont.const_smul β).congr fun x ↦ ?_⟩
  dsimp only [Pi.smul_apply]
  rw [(hasFDerivAt_selfForceField_perturbedFlowDist hs hK hE hf₀ β t x).fderiv]
  congr 1
  rw [show (fun y : E3 ↦ ContinuousLinearMap.smulRight
      (fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) y) (gradient w (x - y))) =
    fun y ↦ G x (x - y) from funext fun y ↦ by simp [G]]
  exact (integral_sub_left_eq_self (G x) volume x).symm

/-- Explicit differentiation-under-the-integral formula for the spatial Fréchet derivative of
`selfForceField β w (perturbedFlowDist c E f₀) t`. -/
theorem fderiv_selfForceField_perturbedFlowDist_apply {c : WithTop ℝ} {α C_w s η : ℝ}
    (hs : 3 < s) {w : E3 → ℝ} (hK : ShortRangeKernel α C_w (gradient w))
    {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (β t : ℝ) (x v : E3) :
    fderiv ℝ (selfForceField β w (perturbedFlowDist c E f₀) t) x v =
      β • ∫ y : E3,
        (fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) y v) • gradient w (x - y) := by
  set s₀ := min s 4; have hs₀ : 3 < s₀ := lt_min hs (by norm_num)
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := exists_compact_time_density_spatial_decay hE c hs hf₀ (abs_nonneg t)
  have hρ_cd := contDiff_momentumAverage_perturbedFlowDist hE c hf₀.contDiff
    (hf₀.five_bounds (by linarith)) t
  have hKm : Measurable (fun y : E3 ↦ gradient w (x - y)) :=
    hK.2.2.2.1.comp (measurable_const.sub measurable_id)
  have haesm := aesm_fderiv_smulRight_sub (hρ_cd.continuous_fderiv one_ne_zero) hKm
  have hK_jb_shift : Integrable (fun y : E3 ↦
      TauCeti.PDE.japaneseBracket (x - y) ^ (-s₀) * ‖gradient w (x - y)‖) volume :=
    ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (Homeomorph.subLeft x).measurableEmbedding).mpr (integrable_kernel_mul_jb_neg_rpow hK hs₀)
  have hint : Integrable (fun y : E3 ↦ ContinuousLinearMap.smulRight
      (fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) y) (gradient w (x - y))) volume :=
    (hK_jb_shift.const_mul (K₀ * (Real.sqrt 2 * (1 + ‖x‖ + 1)) ^ s₀)).mono' haesm
      (ae_of_all _ fun y ↦ by
        have hjb_y := jb_sub_neg_rpow_le_ball (s₀ := s₀) (by linarith)
          (Metric.mem_ball_self (x := x) zero_lt_one) (z := x - y)
        rw [sub_sub_cancel] at hjb_y
        exact ((norm_smulRight_le_E3 _ _).trans (mul_le_mul_of_nonneg_right
          (hK₀ t ⟨neg_abs_le t, le_abs_self t⟩ y).2 (norm_nonneg _))).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjb_y hK₀_nn)
            (norm_nonneg _)).trans_eq (by ring)))
  rw [(hasFDerivAt_selfForceField_perturbedFlowDist hs hK hE hf₀ β t x).fderiv, smul_apply]
  congr 1; exact ((ContinuousLinearMap.apply ℝ E3 v).integral_comp_comm hint).symm

/-- Joint continuity of `(t, x) ↦ selfForceField β w (perturbedFlowDist c E f₀) t x` on
$\mathbb{R} \times \mathbb{R}^3$. -/
theorem continuous_uncurry_selfForceField_perturbedFlowDist {c : WithTop ℝ} {α C_w s η : ℝ}
    (hs : 3 < s) {w : E3 → ℝ} (hK : ShortRangeKernel α C_w (gradient w))
    {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (β : ℝ) :
    Continuous (Function.uncurry (selfForceField β w (perturbedFlowDist c E f₀))) := by
  have hB₅ := hf₀.five_bounds (by linarith)
  have hρ_cont := continuous_uncurry_momentumAverage_perturbedFlowDist hE c hf₀.contDiff
    ⟨hB₅.choose, fun x p ↦ (hB₅.choose_spec x p).1⟩
  let G : (ℝ × E3) → E3 → E3 := fun q z ↦
    momentumAverage (perturbedFlowDist c E f₀ q.1) (q.2 - z) • gradient w z
  have hcont := continuousAt_convolution_of_spatial_decay (c := c) hs hK hE hf₀
    continuous_fst continuous_snd (G := G)
    (fun q ↦ (hρ_cont.comp (continuous_const.prodMk (continuous_const.sub
      continuous_id))).aestronglyMeasurable.smul hK.2.2.2.1.aestronglyMeasurable)
    (fun K₀ hK₀_nn T _ hK₀ q₀ q hq z ↦ by
      dsimp only [G]; rw [norm_smul, Real.norm_eq_abs]
      exact ((mul_le_mul_of_nonneg_right (hK₀ q.1 hq.1 (q.2 - z)).1 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (jb_sub_neg_rpow_le_ball (by linarith [lt_min hs (by norm_num : (3 : ℝ) < 4)]) hq.2)
          hK₀_nn) (norm_nonneg _))).trans_eq (by ring))
    (fun z ↦ (hρ_cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).smul
      continuous_const)
  exact (hcont.const_smul β).congr fun q ↦ by
    dsimp only [Pi.smul_apply]
    change β • ∫ z : E3, G q z = selfForceField β w (perturbedFlowDist c E f₀) q.1 q.2
    rw [selfForceField_apply]; congr 1
    rw [show (fun y : E3 ↦
        momentumAverage (perturbedFlowDist c E f₀ q.1) y • gradient w (q.2 - y)) =
      fun y ↦ G q (q.2 - y) from funext fun y ↦ by simp [G]]
    exact (integral_sub_left_eq_self (G q) volume q.2).symm

/-- Joint continuity of `(t, x) ↦ fderiv ℝ (selfForceField β w (perturbedFlowDist c E f₀) t) x` on
$\mathbb{R} \times \mathbb{R}^3$. -/
theorem continuous_fderiv_selfForceField_perturbedFlowDist {c : WithTop ℝ} {α C_w s η : ℝ}
    (hs : 3 < s) {w : E3 → ℝ} (hK : ShortRangeKernel α C_w (gradient w))
    {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (β : ℝ) :
    Continuous (fun q : ℝ × E3 ↦
      fderiv ℝ (selfForceField β w (perturbedFlowDist c E f₀) q.1) q.2) := by
  have hfd_cont := continuous_fderiv_momentumAverage_perturbedFlowDist hE c hf₀.contDiff
    (hf₀.five_bounds (by linarith))
  let G : (ℝ × E3) → E3 → (E3 →L[ℝ] E3) := fun q z ↦ ContinuousLinearMap.smulRight
    (fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ q.1)) (q.2 - z)) (gradient w z)
  have hcont := continuousAt_convolution_of_spatial_decay (c := c) hs hK hE hf₀
    continuous_fst continuous_snd (G := G)
    (fun q ↦ aesm_fderiv_smulRight_sub
      (hfd_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id))) hK.2.2.2.1)
    (fun K₀ hK₀_nn T _ hK₀ q₀ q hq z ↦ ((norm_smulRight_le_E3 _ _).trans
      (mul_le_mul_of_nonneg_right (hK₀ q.1 hq.1 (q.2 - z)).2 (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (jb_sub_neg_rpow_le_ball (by linarith [lt_min hs (by norm_num : (3 : ℝ) < 4)]) hq.2)
          hK₀_nn) (norm_nonneg _)).trans_eq (by ring)))
    (fun z ↦ ((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp
      (hfd_cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))).clm_apply
        continuous_const)
  exact (hcont.const_smul β).congr fun q ↦ by
    dsimp only [Pi.smul_apply]
    rw [(hasFDerivAt_selfForceField_perturbedFlowDist hs hK hE hf₀ β q.1 q.2).fderiv]; congr 1
    rw [show (fun y : E3 ↦ ContinuousLinearMap.smulRight
        (fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ q.1)) y) (gradient w (q.2 - y))) =
      fun y ↦ G q (q.2 - y) from funext fun y ↦ by simp [G]]
    exact (integral_sub_left_eq_self (G q) volume q.2).symm

/-- Explicit dispersive force-field bootstrap constant $C_{\mathrm{boot}}(\alpha, C_w, s) > 0$
governing the closure estimate for `selfForceField β w (perturbedFlowDist c E f₀)` when
$1 < \alpha < 2$, $C_w > 0$, and $s > 3$. -/
@[expose, nolint defsWithUnderscore] def forceBootstrapConst (α C_w s : ℝ) : ℝ :=
  let K_interp := 2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1
  let I_s := ∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-s)
  let J_5 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
  K_interp *
    ((I_s * J_5) ^ ((2 - α) / 3) * densitySupConst α s ^ ((α + 1) / 3) +
      (80 * I_s * J_5) ^ ((2 - α) / 3) * (2 * gradDensitySupConst α s) ^ ((α + 1) / 3))

lemma forceBootstrapConst_def : forceBootstrapConst = fun α C_w s ↦
    let K_interp := 2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1
    let I_s := ∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-s)
    let J_5 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
    K_interp *
      ((I_s * J_5) ^ ((2 - α) / 3) * densitySupConst α s ^ ((α + 1) / 3) +
        (80 * I_s * J_5) ^ ((2 - α) / 3) * (2 * gradDensitySupConst α s) ^ ((α + 1) / 3)) := rfl

@[simp, grind =] lemma forceBootstrapConst_apply (α C_w s : ℝ) :
    forceBootstrapConst α C_w s =
      (2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1) *
        (((∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-s)) *
            (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))) ^ ((2 - α) / 3) *
            densitySupConst α s ^ ((α + 1) / 3) +
          (80 * (∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-s)) *
              (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))) ^ ((2 - α) / 3) *
            (2 * gradDensitySupConst α s) ^ ((α + 1) / 3)) := rfl

/-- Strict positivity `0 < forceBootstrapConst α C_w s` for $1 < \alpha$, $0 < C_w$, and
$s > 3$. -/
lemma forceBootstrapConst_pos {α C_w s : ℝ} (hα : 1 < α) (hCw : 0 < C_w) (hs : 3 < s) :
    0 < forceBootstrapConst α C_w s := by
  rw [forceBootstrapConst_apply]
  have hI := integral_japaneseBracket_neg_rpow_pos hs
  have hJ := integral_japaneseBracket_neg_rpow_pos (s := 5) (by norm_num)
  have hK : 0 < 2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1 :=
    mul_pos (mul_pos zero_lt_two hCw) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hd := densitySupConst_pos (s := s) hα; have hg := gradDensitySupConst_pos (s := s) hα
  positivity

private lemma rpow_split_combine {α η a : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) :
    (η * a) ^ ((2 - α) / 3) * η ^ ((α + 1) / 3) = η * a ^ ((2 - α) / 3) := by
  rw [Real.mul_rpow hη ha]
  rcases eq_or_lt_of_le hη with rfl | hη0
  · by_cases h0 : (2 - α) / 3 = 0
    · rw [h0, Real.rpow_zero, one_mul, show (α + 1) / 3 = 1 by linarith, Real.rpow_one, zero_mul,
        mul_zero]
    · rw [Real.zero_rpow h0, zero_mul, zero_mul]
  · calc (η ^ ((2 - α) / 3) * a ^ ((2 - α) / 3)) * η ^ ((α + 1) / 3)
        = (η ^ ((2 - α) / 3) * η ^ ((α + 1) / 3)) * a ^ ((2 - α) / 3) := by ring
      _ = η ^ ((2 - α) / 3 + (α + 1) / 3) * a ^ ((2 - α) / 3) := by rw [← Real.rpow_add hη0]
      _ = η * a ^ ((2 - α) / 3) := by
          rw [show (2 - α) / 3 + (α + 1) / 3 = 1 by ring, Real.rpow_one]

private lemma inv_pow_rpow_eq {a : ℝ} (ha : 0 < a) (n : ℕ) (p : ℝ) :
    (a⁻¹ ^ n) ^ p = a ^ (-(n * p)) := by
  rw [inv_pow, ← Real.rpow_natCast a n, ← Real.rpow_neg ha.le, ← Real.rpow_mul ha.le, neg_mul]

/-- Self-consistent force-field bootstrap estimate for `perturbedFlowDist`:
if $1 \le c \le \infty$, $1 < \alpha < 2$, $s > 3$, $\eta_0 \le \alpha$,
$C_W(\alpha)\,\eta_0 \le 1/2$, `ShortRangeKernel α C_w (gradient w)`, `IsDecayingForceField α η₀ E`,
and `IsSmallInitialData s η f₀`, then `selfForceField β w (perturbedFlowDist c E f₀)` is an
`IsDecayingForceField α (forceBootstrapConst α C_w s * |β| * η)` uniformly in $c \ge 1$. -/
theorem isDecayingForceField_selfForceField_perturbedFlowDist {c : WithTop ℝ}
    {α C_w η₀ s η : ℝ} (hc : (1 : WithTop ℝ) ≤ c) (hα1 : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E)
    {f₀ : E3 → E3 → ℝ} (hf₀ : IsSmallInitialData s η f₀) (β : ℝ) :
    IsDecayingForceField α (forceBootstrapConst α C_w s * |β| * η)
      (selfForceField β w (perturbedFlowDist c E f₀)) := by
  have hE_cb := hE.isCompactBoundedForceField
  have hα2 : α < 2 := hK.2.1; have hC_pos : 0 < C_w := hK.2.2.1; have hη_nn : 0 ≤ η := hf₀.nonneg
  refine ⟨continuous_uncurry_selfForceField_perturbedFlowDist hs hK hE_cb hf₀ β,
    contDiff_selfForceField_perturbedFlowDist hs hK hE_cb hf₀ β,
    continuous_fderiv_selfForceField_perturbedFlowDist hs hK hE_cb hf₀ β,
    fun t ht x y ↦ ?_⟩
  have h1t_pos : 0 < 1 + t := by linarith
  set I_s := ∫ u : E3, TauCeti.PDE.japaneseBracket u ^ (-s)
  set J_5 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
  have hI_nn : 0 ≤ I_s := (integral_japaneseBracket_neg_rpow_pos hs).le
  have hJ_nn : 0 ≤ J_5 := (integral_japaneseBracket_neg_rpow_pos (by norm_num)).le
  set K_interp := 2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1
  have hKi_nn : 0 ≤ K_interp :=
    mul_nonneg (mul_nonneg zero_le_two hC_pos.le) (le_trans zero_le_one (le_max_right _ _))
  have hp1 : 0 ≤ (2 - α) / 3 := by linarith
  have hd_pos := densitySupConst_pos (s := s) hα1
  have hg_pos := gradDensitySupConst_pos (s := s) hα1
  obtain ⟨hf₀_int, hf₀_L1⟩ := integral_le_jb_prod_five hs
    hf₀.contDiff.continuous.aestronglyMeasurable fun q ↦ by
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
      exact (hf₀.abs_le q.1 q.2).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
          (by norm_num : (-8 : ℝ) ≤ -5))
        (mul_nonneg hη_nn (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))).trans_eq
          (by ring))
  have hf₀_L1' : ∫ q : E3 × E3, |f₀ q.1 q.2| ≤ η * I_s * J_5 := by
    simpa only [I_s, J_5, Real.norm_eq_abs, Function.uncurry] using hf₀_L1
  have hρ_int := integrable_momentumAverage_perturbedFlowDist hE_cb c hf₀_int t
  have hρ_L1 : ∫ u : E3, |momentumAverage (perturbedFlowDist c E f₀ t) u| ≤ η * I_s * J_5 :=
    (integral_abs_momentumAverage_perturbedFlowDist_le hE_cb c hf₀_int t).trans hf₀_L1'
  have hE_raw := norm_selfForceField_le β hK hρ_int
    (abs_momentumAverage_perturbedFlowDist_le_of_isSmallInitialData hc hα1 hs hη hE hf₀ ht) x
  rw [mul_assoc (|β| * K_interp)] at hE_raw
  have h1t_3 : ((1 + t)⁻¹ ^ 3) ^ ((α + 1) / 3) = (1 + t) ^ (-(α + 1)) := by
    rw [inv_pow_rpow_eq h1t_pos 3 ((α + 1) / 3)]; congr 1; ring
  have hE_decay : (1 + t) ^ (α + 1) * ‖selfForceField β w (perturbedFlowDist c E f₀) t x‖ ≤
      |β| * K_interp * (I_s * J_5) ^ ((2 - α) / 3) * densitySupConst α s ^ ((α + 1) / 3) * η := by
    have hL1_pow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _)
      (hρ_L1.trans_eq (mul_assoc η I_s J_5)) hp1
    have hLinf_pow : (densitySupConst α s * (1 + t)⁻¹ ^ 3 * η) ^ ((α + 1) / 3) =
        densitySupConst α s ^ ((α + 1) / 3) * (1 + t) ^ (-(α + 1)) * η ^ ((α + 1) / 3) := by
      rw [Real.mul_rpow (by positivity) hη_nn, Real.mul_rpow hd_pos.le (by positivity), h1t_3]
    have hcomb : ‖selfForceField β w (perturbedFlowDist c E f₀) t x‖ ≤
        |β| * K_interp * densitySupConst α s ^ ((α + 1) / 3) *
          ((η * (I_s * J_5)) ^ ((2 - α) / 3) * η ^ ((α + 1) / 3)) * (1 + t) ^ (-(α + 1)) :=
      (hE_raw.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hL1_pow hLinf_pow.le (by positivity) (by positivity)) (by positivity))).trans_eq
          (by ring)
    rw [rpow_split_combine hη_nn (mul_nonneg hI_nn hJ_nn)] at hcomb
    calc (1 + t) ^ (α + 1) * ‖selfForceField β w (perturbedFlowDist c E f₀) t x‖
        ≤ (1 + t) ^ (α + 1) * (|β| * K_interp * densitySupConst α s ^ ((α + 1) / 3) *
            (η * (I_s * J_5) ^ ((2 - α) / 3)) * (1 + t) ^ (-(α + 1))) :=
          mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg h1t_pos.le _)
      _ = |β| * K_interp * (I_s * J_5) ^ ((2 - α) / 3) * densitySupConst α s ^ ((α + 1) / 3) *
            η * ((1 + t) ^ (α + 1) * (1 + t) ^ (-(α + 1))) := by ring
      _ = |β| * K_interp * (I_s * J_5) ^ ((2 - α) / 3) * densitySupConst α s ^ ((α + 1) / 3) *
            η := by rw [← Real.rpow_add h1t_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hB₅ := hf₀.five_bounds (by linarith)
  have hfd_int := (integral_le_jb_prod_five hs
    (hf₀.contDiff.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable fun q ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (hf₀.norm_fderiv_le q.1 q.2).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
          (by norm_num : (-9 : ℝ) ≤ -5))
        (mul_nonneg hη_nn (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))).trans_eq
          (by ring))).1
  have hg_grad_int : Integrable (Function.uncurry fun y p : E3 ↦
      ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖) volume :=
    ((integrable_comp_finiteWaveOpInv_iff hE_cb c t
      (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖)).mpr hfd_int).congr
      (ae_of_all _ fun q ↦ by simp [Function.uncurry])
  have hgrad_int : Integrable (fun z : E3 ↦
      ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) z‖) volume :=
    ((KineticTransport.integrable_interpFreeFlowIntegral_volume c 1 t hg_grad_int).const_mul
      (1 + 2 * waveOpDerivConst α * η₀)).mono'
      (((contDiff_momentumAverage_perturbedFlowDist hE_cb c hf₀.contDiff hB₅
        t).continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_fderiv_momentumAverage_pointwise_le hc hα1 hη hsmall hE hf₀.contDiff hB₅ ht z)
  have hgrad_L1 := integral_norm_fderiv_momentumAverage_le_of_isSmallInitialData hc hα1 hs hη hsmall
    hE hf₀ ht
  have hgrad_Linf := fun z ↦ norm_fderiv_momentumAverage_perturbedFlowDist_le_of_isSmallInitialData
    hc hα1 hs hη hsmall hE hf₀ ht z
  have h1t_grad : (1 + t)⁻¹ ^ ((2 - α) / 3) * ((1 + t)⁻¹ ^ 4) ^ ((α + 1) / 3) =
      (1 + t) ^ (-(α + 2)) := by
    have h1a : (1 + t)⁻¹ ^ ((2 - α) / 3) = (1 + t) ^ (-(1 * ((2 - α) / 3))) := by
      simpa using inv_pow_rpow_eq h1t_pos 1 ((2 - α) / 3)
    rw [h1a, inv_pow_rpow_eq h1t_pos 4 ((α + 1) / 3), ← Real.rpow_add h1t_pos]; congr 1; ring
  have hDE_norm : ‖fderiv ℝ (selfForceField β w (perturbedFlowDist c E f₀) t) y‖ ≤
      |β| * K_interp * (80 * I_s * J_5) ^ ((2 - α) / 3) *
        (2 * gradDensitySupConst α s) ^ ((α + 1) / 3) * η * (1 + t) ^ (-(α + 2)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [fderiv_selfForceField_perturbedFlowDist_apply hs hK hE_cb hf₀ β t y v, norm_smul,
      Real.norm_eq_abs]
    let h : E3 → ℝ := fun z ↦ fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) z v
    have h_op : ∀ z : E3,
        |h z| ≤ ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) z‖ * ‖v‖ := fun z ↦
      (Real.norm_eq_abs (h z)).symm.trans_le
        (ContinuousLinearMap.le_opNorm
          (fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) z) v)
    have hh_int : Integrable h volume := (hgrad_int.mul_const ‖v‖).mono'
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((contDiff_momentumAverage_perturbedFlowDist
        hE_cb c hf₀.contDiff hB₅ t).continuous_fderiv one_ne_zero)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs (h z)).symm.trans_le (h_op z))
    have hh_L1 : ∫ z : E3, |h z| ≤ (80 * I_s * J_5 * (1 + t)⁻¹ * η) * ‖v‖ :=
      ((integral_mono hh_int.abs (hgrad_int.mul_const ‖v‖) h_op).trans_eq
        (integral_mul_const _ _)).trans (mul_le_mul_of_nonneg_right hgrad_L1 (norm_nonneg v))
    have hconv := KineticTransport.norm_integral_smul_kernel_sub_three_le (by linarith) hα2
      hC_pos.le hK.2.2.2.1 hK.2.2.2.2 hh_int
      (fun z ↦ (h_op z).trans (mul_le_mul_of_nonneg_right (hgrad_Linf z) (norm_nonneg v))) y
    rw [mul_assoc K_interp] at hconv
    have hpow1 : (∫ z : E3, |h z|) ^ ((2 - α) / 3) ≤
        ((80 * I_s * J_5) * (1 + t)⁻¹ * η) ^ ((2 - α) / 3) * ‖v‖ ^ ((2 - α) / 3) :=
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _)
        (hh_L1.trans_eq (by ring)) hp1).trans_eq (Real.mul_rpow (by positivity) (norm_nonneg v))
    have hpow2 : ((2 * gradDensitySupConst α s * (1 + t)⁻¹ ^ 4 * η) * ‖v‖) ^ ((α + 1) / 3) =
        (2 * gradDensitySupConst α s * (1 + t)⁻¹ ^ 4 * η) ^ ((α + 1) / 3) * ‖v‖ ^ ((α + 1) / 3) :=
      Real.mul_rpow (by positivity) (norm_nonneg v)
    have hv_comb : ‖v‖ ^ ((2 - α) / 3) * ‖v‖ ^ ((α + 1) / 3) = ‖v‖ := by
      rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv0
      · rw [← hv0, Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_add hv0, show (2 - α) / 3 + (α + 1) / 3 = 1 by ring, Real.rpow_one]
    have hstep := (mul_le_mul_of_nonneg_left hconv (abs_nonneg β)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul hpow1 hpow2.le
        (by positivity) (by positivity)) hKi_nn) (abs_nonneg β))
    have hsplit1 : (80 * I_s * J_5 * (1 + t)⁻¹ * η) ^ ((2 - α) / 3) =
        (80 * I_s * J_5) ^ ((2 - α) / 3) * (1 + t)⁻¹ ^ ((2 - α) / 3) * η ^ ((2 - α) / 3) := by
      rw [Real.mul_rpow (by positivity) hη_nn, Real.mul_rpow (by positivity) (by positivity)]
    have hsplit2 : (2 * gradDensitySupConst α s * (1 + t)⁻¹ ^ 4 * η) ^ ((α + 1) / 3) =
        (2 * gradDensitySupConst α s) ^ ((α + 1) / 3) *
          ((1 + t)⁻¹ ^ 4) ^ ((α + 1) / 3) * η ^ ((α + 1) / 3) := by
      rw [Real.mul_rpow (by positivity) hη_nn, Real.mul_rpow (by positivity) (by positivity)]
    have hη_comb : η ^ ((2 - α) / 3) * η ^ ((α + 1) / 3) = η := by
      simpa using rpow_split_combine (α := α) hη_nn (by norm_num : (0 : ℝ) ≤ 1)
    rw [hsplit1, hsplit2] at hstep
    exact hstep.trans_eq (by
      calc |β| * (K_interp * (((80 * I_s * J_5) ^ ((2 - α) / 3) * (1 + t)⁻¹ ^ ((2 - α) / 3) *
              η ^ ((2 - α) / 3) * ‖v‖ ^ ((2 - α) / 3)) *
            ((2 * gradDensitySupConst α s) ^ ((α + 1) / 3) * ((1 + t)⁻¹ ^ 4) ^ ((α + 1) / 3) *
              η ^ ((α + 1) / 3) * ‖v‖ ^ ((α + 1) / 3))))
          = |β| * K_interp * (80 * I_s * J_5) ^ ((2 - α) / 3) *
              (2 * gradDensitySupConst α s) ^ ((α + 1) / 3) *
              ((1 + t)⁻¹ ^ ((2 - α) / 3) * ((1 + t)⁻¹ ^ 4) ^ ((α + 1) / 3)) *
              (η ^ ((2 - α) / 3) * η ^ ((α + 1) / 3)) *
              (‖v‖ ^ ((2 - α) / 3) * ‖v‖ ^ ((α + 1) / 3)) := by ring
        _ = |β| * K_interp * (80 * I_s * J_5) ^ ((2 - α) / 3) *
              (2 * gradDensitySupConst α s) ^ ((α + 1) / 3) * η * (1 + t) ^ (-(α + 2)) * ‖v‖ := by
            rw [h1t_grad, hη_comb, hv_comb]; ring)
  have hDE_decay : (1 + t) ^ (α + 2) *
      ‖fderiv ℝ (selfForceField β w (perturbedFlowDist c E f₀) t) y‖ ≤
      |β| * K_interp * (80 * I_s * J_5) ^ ((2 - α) / 3) *
        (2 * gradDensitySupConst α s) ^ ((α + 1) / 3) * η := by
    calc (1 + t) ^ (α + 2) * ‖fderiv ℝ (selfForceField β w (perturbedFlowDist c E f₀) t) y‖
        ≤ (1 + t) ^ (α + 2) * (|β| * K_interp * (80 * I_s * J_5) ^ ((2 - α) / 3) *
            (2 * gradDensitySupConst α s) ^ ((α + 1) / 3) * η * (1 + t) ^ (-(α + 2))) :=
          mul_le_mul_of_nonneg_left hDE_norm (Real.rpow_nonneg h1t_pos.le _)
      _ = |β| * K_interp * (80 * I_s * J_5) ^ ((2 - α) / 3) *
            (2 * gradDensitySupConst α s) ^ ((α + 1) / 3) * η *
            ((1 + t) ^ (α + 2) * (1 + t) ^ (-(α + 2))) := by ring
      _ = |β| * K_interp * (80 * I_s * J_5) ^ ((2 - α) / 3) *
            (2 * gradDensitySupConst α s) ^ ((α + 1) / 3) * η := by
          rw [← Real.rpow_add h1t_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [forceBootstrapConst_apply]
  change (1 + t) ^ (α + 1) * ‖selfForceField β w (perturbedFlowDist c E f₀) t x‖ +
      (1 + t) ^ (α + 2) * ‖fderiv ℝ (selfForceField β w (perturbedFlowDist c E f₀) t) y‖ ≤
    K_interp * ((I_s * J_5) ^ ((2 - α) / 3) * densitySupConst α s ^ ((α + 1) / 3) +
      (80 * I_s * J_5) ^ ((2 - α) / 3) * (2 * gradDensitySupConst α s) ^ ((α + 1) / 3)) * |β| * η
  linarith [hE_decay, hDE_decay]

end SelfForceFieldBootstrap

end Papers.arxiv_2509_08072
