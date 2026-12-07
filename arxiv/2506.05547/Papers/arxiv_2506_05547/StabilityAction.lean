module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05547.ConstrainedCoercivity
public import Papers.arxiv_2506_05547.SnoidalCurve
public import Papers.arxiv_2506_05547.WeakSolutions

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.Monomial

/-!
# Energy-Space Coercivity and Second Derivative of Action $d''(c) < 0$ (`arXiv:2506.05547`)

This module formalizes the continuous quadratic form $Q_{\mathcal{L}_\Pi}$ on
$H^1_{\mathrm{per}}([0, L]) \times L^2_{\mathrm{per}}([0, L])$, its extension of Section 3.2
Proposition `\ref{leman1}` (`\eqref{positiveL12}`) by Fourier-truncation density to the energy
space $Y = H^1_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$, and the
wave-curve derivative calculations `\eqref{calcL}`–`\eqref{calcL5}` proving $d''(c) < 0$ in
Proposition 4.2 (`\label{propstab}`) of `klein-gordon-cubic4.tex`.

## Main declarations

* `Papers.«arxiv-2506.05547».quadFormLPi`, `continuous_quadFormLPi`,
  `quadFormLPi_eq_l2Inner_constrainedOpLPi`, `quadFormLPi_le_const_mul_norm_sq`,
  `quadFormLPi_coercive_energySpace`: energy-space quadratic form of $\mathcal{L}_\Pi$ and
  $Y$-norm coercivity on $\{(h', c h'')\}^\perp$.
* `Papers.«arxiv-2506.05547».snoidalMomentum`, `snoidalAction`,
  `snoidalWaveCurve_mem_HPerOdd`, `snoidalWaveCurve_deriv_eq_calcL`,
  `snoidalAction_deriv_and_second_deriv_neg`: smooth wave-curve identities `\eqref{calcL}`–
  `\eqref{calcL5}`, first derivative $d'(c) = -\mathcal{F}(h_c, c h'_c)$, and concavity
  $d''(c) < 0$ on `snoidalSpeedDomain L`.

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Section 4, Proposition 4.2 (`\label{propstab}`, `\eqref{positiveL12}`,
    `\eqref{calcL}`–`\eqref{calcL5}`, lines 817–866): `quadFormLPi_coercive_energySpace`,
    `snoidalWaveCurve_deriv_eq_calcL`, `snoidalAction_deriv_and_second_deriv_neg`.

## Formalization notes

* Proposition 3.1 (`\label{prop.WS}`, line 610) wave-speed interval is repaired to
  `snoidalSpeedDomain L` so `c ↦ h_c` is defined and smooth on the nonempty open domain where
  $0 < 1 - c^2 < L^2 / (4\pi^2)$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Energy-Space Quadratic Form $Q_{\mathcal{L}_\Pi}$ and Density Coercivity -/

section QuadForm

private theorem dxCLM_toLower_eq {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (u : HPer L (m₂ + 1)) :
    dxCLM L m₁ (PeriodicSobolev.toLower (Nat.add_le_add_right hle 1) u) =
      PeriodicSobolev.toLower hle (dxCLM L m₂ u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower]

private theorem mulContL2_memLp {L : ℝ}
    (g : C(UnitAddTorus (Fin 1), ℝ)) (u : L2Per L) :
    MemLp (fun z ↦ g z * (u.val : UnitAddTorus (Fin 1) → ℝ) z) 2
      (periodicBoxMeasure 1 L) :=
  ((Lp.memLp u.val).norm.const_mul ‖g‖).mono'
    (g.continuous.aestronglyMeasurable.mul (Lp.memLp u.val).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm z) (abs_nonneg _))

private def mulContL2 {L : ℝ} [hL : Fact (0 < L)] (g : C(UnitAddTorus (Fin 1), ℝ)) :
    L2Per L →L[ℝ] L2Per L :=
  let toFun : L2Per L → L2Per L := fun u ↦
    ⟨(mulContL2_memLp g u).toLp (fun z ↦ g z * (u.val : UnitAddTorus (Fin 1) → ℝ) z),
      memPeriodicSobolev_zero_order hL.out _⟩
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.ext; apply Lp.ext
        filter_upwards [(mulContL2_memLp g (u + v)).coeFn_toLp,
          (mulContL2_memLp g u).coeFn_toLp, (mulContL2_memLp g v).coeFn_toLp,
          Lp.coeFn_add (toFun u).val (toFun v).val, Lp.coeFn_add u.val v.val] with
          z h1 h2 h3 h4 h5
        rw [PeriodicSobolev.val_add (toFun u) (toFun v), h4, Pi.add_apply]
        dsimp only [toFun] at h1 h2 h3 ⊢
        rw [h1, h2, h3, PeriodicSobolev.val_add u v, h5, Pi.add_apply]; ring
      map_smul' := fun r u ↦ by
        apply PeriodicSobolev.ext; apply Lp.ext
        filter_upwards [(mulContL2_memLp g (r • u)).coeFn_toLp,
          (mulContL2_memLp g u).coeFn_toLp,
          Lp.coeFn_smul r (toFun u).val, Lp.coeFn_smul r u.val] with z h1 h2 h3 h4
        rw [RingHom.id_apply, PeriodicSobolev.val_smul r (toFun u), h3, Pi.smul_apply, smul_eq_mul]
        dsimp only [toFun] at h1 h2 ⊢
        rw [h1, h2, PeriodicSobolev.val_smul r u, h4, Pi.smul_apply, smul_eq_mul]; ring }
    ‖g‖
    (fun u ↦ by
      change ‖toFun u‖ ≤ ‖g‖ * ‖u‖
      rw [← norm_toL2_eq_norm_L2Per, ← norm_toL2_eq_norm_L2Per]
      have hsq : ‖PeriodicSobolev.toL2 (toFun u)‖ ^ 2 ≤ (‖g‖ * ‖PeriodicSobolev.toL2 u‖) ^ 2 := by
        rw [mul_pow, ← real_inner_self_eq_norm_sq (PeriodicSobolev.toL2 (toFun u)),
          ← real_inner_self_eq_norm_sq (PeriodicSobolev.toL2 u),
          L2.inner_def, L2.inner_def, ← integral_const_mul]
        simp_rw [RCLike.inner_apply, conj_trivial, ← sq]
        exact integral_mono_of_nonneg (ae_of_all _ fun z ↦ sq_nonneg _)
          ((Lp.memLp (PeriodicSobolev.toL2 u)).integrable_sq.const_mul _) (by
            filter_upwards [(mulContL2_memLp g u).coeFn_toLp] with z hz
            simp only [PeriodicSobolev.toL2_apply, toFun]
            rw [hz, mul_pow, ← sq_abs (g z)]
            exact mul_le_mul_of_nonneg_right
              ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (g.norm_coe_le_norm z))
              (sq_nonneg _))
      nlinarith [norm_nonneg (PeriodicSobolev.toL2 (toFun u)),
        mul_nonneg (norm_nonneg g) (norm_nonneg (PeriodicSobolev.toL2 u))])

private theorem norm_sq_mulContL2 {L : ℝ} [Fact (0 < L)]
    (g : C(UnitAddTorus (Fin 1), ℝ)) (u : L2Per L) :
    ‖PeriodicSobolev.toL2 (mulContL2 g u)‖ ^ 2 =
      ∫ z, g z ^ 2 * ((u.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2 ∂(periodicBoxMeasure 1 L) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(mulContL2_memLp g u).coeFn_toLp] with z hz
  simp only [PeriodicSobolev.toL2_apply, RCLike.inner_apply, conj_trivial]
  have hval : ((mulContL2 g u).val : UnitAddTorus (Fin 1) → ℝ) z =
      g z * (u.val : UnitAddTorus (Fin 1) → ℝ) z := hz
  rw [hval]; ring

/-- Energy-space quadratic form $Q_{\mathcal{L}_\Pi}(p, q) = (1 - c^2) \|\partial_x p\|_{L^2}^2 -
\|p\|_{L^2}^2 + 3\int_0^L h^2 p^2\,dx + \|q - c\partial_x p\|_{L^2}^2$ on
$H^1_{\mathrm{per}}([0, L]) \times L^2_{\mathrm{per}}([0, L])$. -/
def quadFormLPi (L c : ℝ) [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (pq : HPer L 1 × L2Per L) : ℝ :=
  (1 - c ^ 2) * ‖PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2 -
    ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1)‖ ^ 2 +
    3 * ∫ z, h z ^ 2 * ((pq.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2 ∂(periodicBoxMeasure 1 L) +
    ‖PeriodicSobolev.toL2 pq.2 - c • PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2

/-- Definitional unfolding of `quadFormLPi`. -/
theorem quadFormLPi_def {L c : ℝ} [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (pq : HPer L 1 × L2Per L) :
    quadFormLPi L c h pq =
      (1 - c ^ 2) * ‖PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2 -
        ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1)‖ ^ 2 +
        3 * ∫ z, h z ^ 2 * ((pq.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2
          ∂(periodicBoxMeasure 1 L) +
        ‖PeriodicSobolev.toL2 pq.2 - c • PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2 := by
  rfl

/-- Continuity of `quadFormLPi L c h` on $H^1_{\mathrm{per}}([0, L]) \times
L^2_{\mathrm{per}}([0, L])$. -/
theorem continuous_quadFormLPi {L c : ℝ} [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ)) :
    Continuous (quadFormLPi L c h) := by
  have heq : quadFormLPi L c h = fun pq : HPer L 1 × L2Per L ↦
      (1 - c ^ 2) * ‖PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2 -
        ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1)‖ ^ 2 +
        3 * ‖PeriodicSobolev.toL2 (mulContL2 h (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1))‖ ^
          2 +
        ‖PeriodicSobolev.toL2 pq.2 - c • PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2 := by
    ext pq
    rw [quadFormLPi_def, norm_sq_mulContL2]
    congr 3
    simp only [PeriodicSobolev.val_toLower]
  rw [heq]
  have hf1 : Continuous (fun pq : HPer L 1 × L2Per L ↦
      PeriodicSobolev.toL2 (dxCLM L 0 pq.1)) :=
    (PeriodicSobolev.toL2 ∘L dxCLM L 0).continuous.comp continuous_fst
  have hf2 : Continuous (fun pq : HPer L 1 × L2Per L ↦
      PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1)) :=
    (PeriodicSobolev.toL2 ∘L PeriodicSobolev.toLower (by omega : 0 ≤ 1)).continuous.comp
      continuous_fst
  have hf3 : Continuous (fun pq : HPer L 1 × L2Per L ↦
      PeriodicSobolev.toL2 (mulContL2 h (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1))) :=
    (PeriodicSobolev.toL2 ∘L mulContL2 h ∘L
      PeriodicSobolev.toLower (by omega : 0 ≤ 1)).continuous.comp continuous_fst
  have hf4 : Continuous (fun pq : HPer L 1 × L2Per L ↦
      PeriodicSobolev.toL2 pq.2 - c • PeriodicSobolev.toL2 (dxCLM L 0 pq.1)) :=
    (PeriodicSobolev.toL2.continuous.comp continuous_snd).sub (hf1.const_smul c)
  exact (((continuous_const.mul (hf1.norm.pow 2)).sub (hf2.norm.pow 2)).add
    (continuous_const.mul (hf3.norm.pow 2))).add (hf4.norm.pow 2)

/-- Agreement of `quadFormLPi` with the quadratic form of `constrainedOpLPi` on
$H^2_{\mathrm{per}, m}([0, L]) \times H^1_{\mathrm{per}, m}([0, L])$. -/
theorem quadFormLPi_eq_l2Inner_constrainedOpLPi {L c : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (pq : HPerM L 2 × HPerM L 1) :
    quadFormLPi L c h (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1.1,
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1) =
      l2Inner L (constrainedOpLPi L c h pq).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
        l2Inner L (constrainedOpLPi L c h pq).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1) := by
  rw [constrainedOpLPi_eq_lameOpLPi, l2Inner_lameOpLPi_eq_lameOpL,
    l2Inner_lameOpL_eq_lameOpL1_add_norm_sq, l2Inner_lameOpL1_eq_grad_add_potential]
  have hdx : PeriodicSobolev.toL2 (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1.1)) =
      PeriodicSobolev.toL2 (dxCLM L 1 pq.1.1) := by
    rw [dxCLM_toLower_one, PeriodicSobolev.toL2_toLower]
  have hsub : PeriodicSobolev.toL2
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1.1)) =
      PeriodicSobolev.toL2 pq.1.1 := by
    rw [PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_toLower]
  have hnorm_p : ‖PeriodicSobolev.toL2 pq.1.1‖ ^ 2 =
      ∫ z, ((pq.1.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2 ∂(periodicBoxMeasure 1 L) := by
    rw [PeriodicSobolev.toL2_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [RCLike.inner_apply, conj_trivial, ← sq]
  have hi1 : Integrable (fun z : UnitAddTorus (Fin 1) ↦
      ((pq.1.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2) (periodicBoxMeasure 1 L) :=
    (Lp.memLp pq.1.1.val).integrable_sq
  have hi2 : Integrable (fun z : UnitAddTorus (Fin 1) ↦
      h z ^ 2 * ((pq.1.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2) (periodicBoxMeasure 1 L) :=
    hi1.bdd_mul (by fun_prop : Continuous fun z ↦ h z ^ 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (h z)]
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (h.norm_coe_le_norm z))
  have hint_eq : ∫ z, (-1 + 3 * h z ^ 2) * ((pq.1.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2
        ∂(periodicBoxMeasure 1 L) =
      -‖PeriodicSobolev.toL2 pq.1.1‖ ^ 2 +
        3 * ∫ z, h z ^ 2 * ((pq.1.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2
          ∂(periodicBoxMeasure 1 L) := by
    have hfun : (fun z : UnitAddTorus (Fin 1) ↦
          (-1 + 3 * h z ^ 2) * ((pq.1.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2) =
        fun z ↦ -(((pq.1.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2) +
          3 * (h z ^ 2 * ((pq.1.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2) := by
      ext z; ring
    have hi1_neg : Integrable (fun z : UnitAddTorus (Fin 1) ↦
        -(((pq.1.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2)) (periodicBoxMeasure 1 L) := hi1.neg
    have hi2_mul : Integrable (fun z : UnitAddTorus (Fin 1) ↦
        3 * (h z ^ 2 * ((pq.1.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2))
        (periodicBoxMeasure 1 L) := hi2.const_mul 3
    rw [hfun, integral_add hi1_neg hi2_mul, integral_neg, integral_const_mul, hnorm_p]
  rw [quadFormLPi_def, hdx, hsub, PeriodicSobolev.toL2_toLower, hint_eq]
  simp only [PeriodicSobolev.val_toLower]
  ring

/-- Upper bound for `quadFormLPi L c h pq` in terms of the squared energy norm. -/
theorem quadFormLPi_le_const_mul_norm_sq {L c : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (pq : HPer L 1 × L2Per L) :
    quadFormLPi L c h pq ≤
      (max (|1 - c ^ 2| + 2 * c ^ 2 + 3 * ‖h‖ ^ 2) 2) *
        (‖pq.1‖ ^ 2 + ‖PeriodicSobolev.toL2 pq.2‖ ^ 2) := by
  have hp1_sq : ‖pq.1‖ ^ 2 =
      ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1)‖ ^ 2 +
        ‖PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2 := by
    rw [norm_sq_one_eq_L2_add_periodicGradEnergy, PeriodicSobolev.toL2_toLower,
      norm_toL2_dxCLM_sq_eq_periodicGradEnergy]
  have hpot_le : ∫ z, h z ^ 2 * ((pq.1.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2
        ∂(periodicBoxMeasure 1 L) ≤
      ‖h‖ ^ 2 * ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq
        (PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1)),
      L2.inner_def, ← integral_const_mul]
    simp_rw [RCLike.inner_apply, conj_trivial, ← sq]
    refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ by positivity)
      ((Lp.memLp (PeriodicSobolev.toL2
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1))).integrable_sq.const_mul _)
      (ae_of_all _ fun z ↦ ?_)
    simp only [PeriodicSobolev.toL2_apply, PeriodicSobolev.val_toLower]
    rw [← sq_abs (h z)]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (h.norm_coe_le_norm z)) (sq_nonneg _)
  have hq_sq : ‖PeriodicSobolev.toL2 pq.2 - c • PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2 ≤
      2 * ‖PeriodicSobolev.toL2 pq.2‖ ^ 2 +
        2 * c ^ 2 * ‖PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2 := by
    have htri := norm_sub_le (PeriodicSobolev.toL2 pq.2)
      (c • PeriodicSobolev.toL2 (dxCLM L 0 pq.1))
    rw [norm_smul, Real.norm_eq_abs] at htri
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖PeriodicSobolev.toL2 pq.2‖ -
      |c| * ‖PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖), sq_abs c]
  have h1c : (1 - c ^ 2) * ‖PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2 ≤
      |1 - c ^ 2| * ‖PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have hp0_le : ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1)‖ ^ 2 ≤
      ‖pq.1‖ ^ 2 := by rw [hp1_sq]; linarith [sq_nonneg ‖PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖]
  have hpx_le : ‖PeriodicSobolev.toL2 (dxCLM L 0 pq.1)‖ ^ 2 ≤ ‖pq.1‖ ^ 2 := by
    rw [hp1_sq]
    linarith [sq_nonneg ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1)‖]
  rw [quadFormLPi_def]
  have hp_nonneg :
      0 ≤ ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1)‖ ^ 2 :=
    sq_nonneg _
  have hq_nonneg : 0 ≤ ‖PeriodicSobolev.toL2 pq.2‖ ^ 2 := sq_nonneg _
  have hm1 := le_max_left (|1 - c ^ 2| + 2 * c ^ 2 + 3 * ‖h‖ ^ 2) 2
  have hm2 := le_max_right (|1 - c ^ 2| + 2 * c ^ 2 + 3 * ‖h‖ ^ 2) 2
  nlinarith [mul_le_mul_of_nonneg_left hp0_le (by positivity : 0 ≤ 3 * ‖h‖ ^ 2),
    mul_le_mul_of_nonneg_left hpx_le (by positivity : 0 ≤ |1 - c ^ 2| + 2 * c ^ 2),
    sq_nonneg ‖pq.1‖]

private theorem orth_proj_sub_zero {L : ℝ} [Fact (0 < L)]
    (u₁ w₁ : HPer L 2) (u₂ w₂ : HPer L 1)
    (hD : ‖PeriodicSobolev.toL2 w₁‖ ^ 2 + ‖PeriodicSobolev.toL2 w₂‖ ^ 2 ≠ 0) :
    let α := (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) u₁)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w₁) +
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u₂)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂)) /
      (‖PeriodicSobolev.toL2 w₁‖ ^ 2 + ‖PeriodicSobolev.toL2 w₂‖ ^ 2)
    l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (u₁ - α • w₁))
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w₁) +
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (u₂ - α • w₂))
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂) = 0 := by
  intro α
  simp only [l2Inner_def, map_sub, map_smul, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, PeriodicSobolev.toL2_toLower, real_inner_self_eq_norm_sq]
  dsimp only [α]
  simp only [l2Inner_def, PeriodicSobolev.toL2_toLower]
  field_simp [hD]
  ring

private theorem tendsto_orthCoeff_zero {L : ℝ} [Fact (0 < L)]
    (w₁ : HPer L 2) (w₂ : HPer L 1) (D : ℝ) (pq : EnergySpace L)
    (horth : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w₁) +
      l2Inner L pq.2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂) = 0)
    (seq₁ : ℕ → HPerM L 2) (seq₂ : ℕ → HPerM L 1)
    (hs1 : Tendsto (fun n ↦ toLowerHPerM (by omega : 1 ≤ 2) (seq₁ n)) atTop (𝓝 pq.1))
    (hs2 : Tendsto (fun n ↦ toLowerHPerM (by omega : 0 ≤ 1) (seq₂ n)) atTop (𝓝 pq.2)) :
    Tendsto (fun n ↦
      (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (seq₁ n).1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w₁) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (seq₂ n).1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂)) / D) atTop (𝓝 0) := by
  let ℓ₁ := PeriodicSobolev.toL2 ∘L PeriodicSobolev.toLower (by omega : 0 ≤ 1) ∘L
    (periodicZeroMeanSubspace 1 L 1).subtypeL
  let ℓ₂ := PeriodicSobolev.toL2 ∘L (periodicZeroMeanSubspace 1 L 0).subtypeL
  have hc1 : Continuous (fun u : HPerM L 1 ↦ ⟪ℓ₁ u, PeriodicSobolev.toL2 w₁⟫_ℝ) :=
    continuous_inner.comp (ℓ₁.continuous.prodMk continuous_const)
  have hc2 : Continuous (fun v : HPerM L 0 ↦ ⟪ℓ₂ v, PeriodicSobolev.toL2 w₂⟫_ℝ) :=
    continuous_inner.comp (ℓ₂.continuous.prodMk continuous_const)
  have heq : (fun n ↦
      (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (seq₁ n).1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w₁) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (seq₂ n).1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂)) / D) =
      fun n ↦ (⟪ℓ₁ (toLowerHPerM (by omega : 1 ≤ 2) (seq₁ n)), PeriodicSobolev.toL2 w₁⟫_ℝ +
        ⟪ℓ₂ (toLowerHPerM (by omega : 0 ≤ 1) (seq₂ n)), PeriodicSobolev.toL2 w₂⟫_ℝ) / D := by
    ext n; dsimp only [ℓ₁, ℓ₂]
    simp only [l2Inner_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      coe_toLowerHPerM, PeriodicSobolev.toL2_toLower]
  have hlim0 : (⟪ℓ₁ pq.1, PeriodicSobolev.toL2 w₁⟫_ℝ +
        ⟪ℓ₂ pq.2, PeriodicSobolev.toL2 w₂⟫_ℝ) / D = 0 := by
    have h0 : ⟪ℓ₁ pq.1, PeriodicSobolev.toL2 w₁⟫_ℝ + ⟪ℓ₂ pq.2, PeriodicSobolev.toL2 w₂⟫_ℝ = 0 := by
      simpa only [ℓ₁, ℓ₂, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        l2Inner_def, PeriodicSobolev.toL2_toLower] using horth
    rw [h0, zero_div]
  rw [heq, ← hlim0]
  exact ((hc1.continuousAt.tendsto.comp hs1).add
    (hc2.continuousAt.tendsto.comp hs2)).div_const D

private theorem quadFormLPi_coercive_corr {L k c C : ℝ} [Fact (0 < L)]
    (hk : k ∈ Set.Ioo 0 1)
    (hcoer : ∀ pq : HPerM L 2 × HPerM L 1,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
            (dxCLM L 2 (snoidalWaveHPer L k hk 3).1)) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
            (c • dxCLM L 1 (dxCLM L 2 (snoidalWaveHPer L k hk 3).1))) = 0 →
      C * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) pq.1.1‖ ^ 2 +
          ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2) ≤
        l2Inner L (constrainedOpLPi L c (snoidalWaveCont L k hk) pq).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) pq.1.1) +
        l2Inner L (constrainedOpLPi L c (snoidalWaveCont L k hk) pq).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.2.1))
    (hD : ‖PeriodicSobolev.toL2 (dxCLM L 2 (snoidalWaveHPer L k hk 3).1)‖ ^ 2 +
      ‖PeriodicSobolev.toL2 (c • dxCLM L 1 (dxCLM L 2 (snoidalWaveHPer L k hk 3).1))‖ ^ 2 ≠ 0)
    (u₁ : HPerM L 2) (u₂ : HPerM L 1) :
    let h := snoidalWaveCont L k hk
    let h' := dxCLM L 2 (snoidalWaveHPer L k hk 3).1
    let h'' := dxCLM L 1 h'
    let h'M : HPerM L 2 := dxZeroMeanCLM L 2 (snoidalWaveHPer L k hk 3)
    let h''M : HPerM L 1 := dxZeroMeanCLM L 1 h'M
    let α := (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) u₁.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h') +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u₂.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • h''))) /
      (‖PeriodicSobolev.toL2 h'‖ ^ 2 + ‖PeriodicSobolev.toL2 (c • h'')‖ ^ 2)
    let c₁ := u₁ - α • h'M
    let c₂ := u₂ - α • (c • h''M)
    C * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) c₁.1‖ ^ 2 +
        ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) c₂.1)‖ ^ 2) ≤
      quadFormLPi L c h (PeriodicSobolev.toLower (by omega : 1 ≤ 2) c₁.1,
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) c₂.1) := by
  intro h h' h'' h'M h''M α c₁ c₂
  have h1 : c₁.1 = u₁.1 - α • h' := by
    dsimp only [c₁, h'M]; rw [Submodule.coe_sub, Submodule.coe_smul, coe_dxZeroMeanCLM]
  have h2 : c₂.1 = u₂.1 - α • (c • h'') := by
    dsimp only [c₂, h''M, h'M]
    rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, coe_dxZeroMeanCLM,
      coe_dxZeroMeanCLM]
  have horth : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) c₁.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h') +
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) c₂.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • h'')) = 0 := by
    rw [h1, h2]
    exact orth_proj_sub_zero u₁.1 h' u₂.1 (c • h'') hD
  rw [quadFormLPi_eq_l2Inner_constrainedOpLPi h (c₁, c₂), PeriodicSobolev.toL2_toLower]
  exact hcoer (c₁, c₂) horth

private theorem tendsto_corr_pair {L : ℝ} [Fact (0 < L)] (w₁ : HPerM L 2) (w₂ : HPerM L 1)
    (pq : EnergySpace L) (seq₁ : ℕ → HPerM L 2) (seq₂ : ℕ → HPerM L 1)
    (α : ℕ → ℝ) (hα : Tendsto α atTop (𝓝 0))
    (hs1 : Tendsto (fun n ↦ toLowerHPerM (by omega : 1 ≤ 2) (seq₁ n)) atTop (𝓝 pq.1))
    (hs2 : Tendsto (fun n ↦ toLowerHPerM (by omega : 0 ≤ 1) (seq₂ n)) atTop (𝓝 pq.2)) :
    Tendsto (fun n ↦ (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (seq₁ n - α n • w₁).1,
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) (seq₂ n - α n • w₂).1))
      atTop (𝓝 (pq.1.1, pq.2.1)) := by
  have ht1 : Tendsto (fun n ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 2) (seq₁ n - α n • w₁).1)
      atTop (𝓝 pq.1.1) := by
    have h1_eq : (fun n ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 2) (seq₁ n - α n • w₁).1) =
        fun n ↦ (toLowerHPerM (by omega : 1 ≤ 2) (seq₁ n)).1 -
          α n • PeriodicSobolev.toLower (by omega : 1 ≤ 2) w₁.1 := by
      ext n
      rw [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, coe_toLowerHPerM]
    rw [h1_eq, show pq.1.1 = pq.1.1 - (0 : ℝ) • PeriodicSobolev.toLower (by omega : 1 ≤ 2) w₁.1
      by simp]
    exact (continuous_subtype_val.continuousAt.tendsto.comp hs1).sub
      (hα.smul tendsto_const_nhds)
  have ht2 : Tendsto (fun n ↦ PeriodicSobolev.toLower (by omega : 0 ≤ 1) (seq₂ n - α n • w₂).1)
      atTop (𝓝 pq.2.1) := by
    have h2_eq : (fun n ↦ PeriodicSobolev.toLower (by omega : 0 ≤ 1) (seq₂ n - α n • w₂).1) =
        fun n ↦ (toLowerHPerM (by omega : 0 ≤ 1) (seq₂ n)).1 -
          α n • PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂.1 := by
      ext n
      rw [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, coe_toLowerHPerM]
    rw [h2_eq, show pq.2.1 = pq.2.1 - (0 : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂.1
      by simp]
    exact (continuous_subtype_val.continuousAt.tendsto.comp hs2).sub
      (hα.smul tendsto_const_nhds)
  exact ht1.prodMk_nhds ht2

/-- **Energy-space coercivity of $Q_{\mathcal{L}_\Pi}$ (`\label{propstab}`,
`\eqref{positiveL12}`)**: extending `prop_leman1` by Fourier-truncation density from
$H^2_{\mathrm{per}, m} \times H^1_{\mathrm{per}, m}$ to all
$(p, q) \in Y = H^1_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$ orthogonal in
$\mathbb{L}^2_{\mathrm{per}}$ to $(h', c h'')$. -/
theorem quadFormLPi_coercive_energySpace {L k c : ℝ} [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1)
    (hω : snoidalWaveSpeedSq L k = 1 - c ^ 2) :
    let h := snoidalWaveCont L k ⟨hk0, hk1⟩
    let h' := dxCLM L 2 (snoidalWaveHPer L k ⟨hk0, hk1⟩ 3).1
    let h'' := dxCLM L 1 h'
    ∃ C > 0, ∀ pq : EnergySpace L,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) pq.1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h') +
        l2Inner L pq.2.1 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • h'')) = 0 →
      C * (‖pq.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2) ≤
        quadFormLPi L c h (pq.1.1, pq.2.1) := by
  intro h h' h''
  have hω_lame : snoidalOmega L k = 1 - c ^ 2 := by
    rw [snoidalOmega_eq_snoidalWaveSpeedSq, hω]
  obtain ⟨C, hC, hcoer⟩ := (prop_leman1 hk0 hk1 hω_lame).2.2.1
  refine ⟨C, hC, fun pq horth ↦ ?_⟩
  set h'M : HPerM L 2 := dxZeroMeanCLM L 2 (snoidalWaveHPer L k ⟨hk0, hk1⟩ 3)
  set h''M : HPerM L 1 := dxZeroMeanCLM L 1 h'M
  set D : ℝ := ‖PeriodicSobolev.toL2 h'‖ ^ 2 + ‖PeriodicSobolev.toL2 (c • h'')‖ ^ 2
  have hD_pos : 0 < D := by
    have hf1 : 0 < ‖PeriodicSobolev.toL2 h'‖ ^ 2 := by
      have h1 := (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).2.1
      rwa [PeriodicSobolev.toL2_toLower, ← dxCLM_snoidalWaveHPer_three_eq_lameFun1HPer2 ⟨hk0, hk1⟩]
        at h1
    dsimp only [D]; linarith [sq_nonneg ‖PeriodicSobolev.toL2 (c • h'')‖]
  set seq₁ : ℕ → HPerM L 2 := fun n ↦ truncHPerM 2 (boxFinset n) pq.1
  set seq₂ : ℕ → HPerM L 1 := fun n ↦ truncHPerM 1 (boxFinset n) pq.2
  set α : ℕ → ℝ := fun n ↦
    (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (seq₁ n).1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h') +
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (seq₂ n).1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • h''))) / D
  have hbound (n : ℕ) :
      C * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (seq₁ n - α n • h'M).1‖ ^ 2 +
          ‖PeriodicSobolev.toL2
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (seq₂ n - α n • (c • h''M)).1)‖ ^ 2) ≤
        quadFormLPi L c h
          (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (seq₁ n - α n • h'M).1,
            PeriodicSobolev.toLower (by omega : 0 ≤ 1) (seq₂ n - α n • (c • h''M)).1) :=
    quadFormLPi_coercive_corr ⟨hk0, hk1⟩ hcoer hD_pos.ne' (seq₁ n) (seq₂ n)
  have hα_tend : Tendsto α atTop (𝓝 0) :=
    tendsto_orthCoeff_zero h' (c • h'') D pq horth seq₁ seq₂
      (tendsto_truncHPerM (by omega : 1 ≤ 2) pq.1) (tendsto_truncHPerM (by omega : 0 ≤ 1) pq.2)
  have hemb_tend := tendsto_corr_pair h'M (c • h''M) pq seq₁ seq₂ α hα_tend
    (tendsto_truncHPerM (by omega : 1 ≤ 2) pq.1) (tendsto_truncHPerM (by omega : 0 ≤ 1) pq.2)
  have hlhs_tend : Tendsto (fun n ↦
      C * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) (seq₁ n - α n • h'M).1‖ ^ 2 +
        ‖PeriodicSobolev.toL2
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (seq₂ n - α n • (c • h''M)).1)‖ ^ 2))
      atTop (𝓝 (C * (‖pq.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 pq.2.1‖ ^ 2))) :=
    tendsto_const_nhds.mul ((((continuous_norm.pow 2).comp continuous_fst).add
      (((continuous_norm.pow 2).comp PeriodicSobolev.toL2.continuous).comp
        continuous_snd)).continuousAt.tendsto.comp hemb_tend)
  have hrhs_tend := (continuous_quadFormLPi (L := L) (c := c) h).continuousAt.tendsto.comp hemb_tend
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hbound)

end QuadForm

/-! ### 2. Smooth Wave-Curve Differentiation (`\eqref{calcL}`–`\eqref{calcL5}`) & $d''(c) < 0$ -/

section ActionDerivative

/-- Momentum along the smooth snoidal traveling-wave branch:
`snoidalMomentum L hL2pi c = \mathcal{F}(h_c, c h_c')`. -/
def snoidalMomentum (L : ℝ) [Fact (0 < L)] (hL2pi : L < 2 * Real.pi) (c : ℝ) : ℝ :=
  let h₁ := snoidalWaveCurve L hL2pi 1 c
  momentumFunctional L (h₁.1, c • dxCLM L 0 h₁.1)

/-- Scalar action functional along the smooth snoidal traveling-wave branch:
$d(c) = \mathcal{E}(h_c, c h'_c) - c \mathcal{F}(h_c, c h'_c)$. -/
def snoidalAction (L : ℝ) [Fact (0 < L)] (hL2pi : L < 2 * Real.pi) (c : ℝ) : ℝ :=
  let h₁ := snoidalWaveCurve L hL2pi 1 c
  actionFunctional L c (h₁.1, c • dxCLM L 0 h₁.1)

private theorem isOpen_snoidalSpeedDomain {L : ℝ} (hL : 0 < L) (hL2pi : L < 2 * Real.pi) :
    IsOpen (snoidalSpeedDomain L) := by
  have heq : snoidalSpeedDomain L =
      Set.Ioo (-1 : ℝ) (-Real.sqrt (1 - L ^ 2 / (4 * Real.pi ^ 2))) ∪
        Set.Ioo (Real.sqrt (1 - L ^ 2 / (4 * Real.pi ^ 2))) 1 := by
    ext c; exact mem_snoidalSpeedDomain_iff hL hL2pi c
  rw [heq]
  exact isOpen_Ioo.union isOpen_Ioo

private theorem one_sub_sq_mem_Ioo_of_snoidalSpeedDomain {L c : ℝ} (hL : 0 < L)
    (hL2pi : L < 2 * Real.pi) (hc : c ∈ snoidalSpeedDomain L) :
    1 - c ^ 2 ∈ Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2)) := by
  have hmem := (mem_snoidalSpeedDomain_iff hL hL2pi c).1 hc
  have hpos_r : 0 ≤ 1 - L ^ 2 / (4 * Real.pi ^ 2) := by
    have : L ^ 2 / (4 * Real.pi ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [Real.pi_pos]
    linarith
  have hsq : Real.sqrt (1 - L ^ 2 / (4 * Real.pi ^ 2)) ^ 2 = 1 - L ^ 2 / (4 * Real.pi ^ 2) :=
    Real.sq_sqrt hpos_r
  have hr_nn : 0 ≤ Real.sqrt (1 - L ^ 2 / (4 * Real.pi ^ 2)) := Real.sqrt_nonneg _
  rcases hmem with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact ⟨by nlinarith [hr_nn, hsq], by nlinarith [hr_nn, hsq]⟩
  · exact ⟨by nlinarith [hr_nn, hsq], by nlinarith [hr_nn, hsq]⟩

private theorem torusCosCoeff_smoothPeriodicToHPer_eq_zero_of_odd {L : ℝ} [hL : Fact (0 < L)]
    {f : ℝ → ℝ} (hf_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf_per : Function.Periodic f L)
    (hf_odd : ∀ x, f (-x) = -f x) (m : ℕ) (n : Fin 1 → ℤ) :
    torusCosCoeff (smoothPeriodicToHPer L f hf_diff hf_per m).val n = 0 := by
  have hae := (ae_periodicBoxMeasure_iff hL.out).1
    (smoothPeriodicToHPer_val_ae_eq f hf_diff hf_per m)
  rw [torusCosCoeff_congr_ae hae n, torusCosCoeff_def]
  let g : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * (n 0 : ℝ) * x / L) * f x
  have hg_cont : Continuous g := (Real.continuous_cos.comp (by fun_prop)).mul hf_diff.continuous
  have hg_per : Function.Periodic g L := fun x ↦ by
    dsimp only [g]
    have harg : 2 * Real.pi * (n 0 : ℝ) * (x + L) / L =
        2 * Real.pi * (n 0 : ℝ) * x / L + (n 0 : ℤ) * (2 * Real.pi) := by
      field_simp [hL.out.ne']
    rw [harg, Real.cos_add_int_mul_two_pi, hf_per x]
  have hg_odd : ∀ x, g (-x) = -g x := fun x ↦ by
    dsimp only [g]
    rw [show 2 * Real.pi * (n 0 : ℝ) * (-x) / L = -(2 * Real.pi * (n 0 : ℝ) * x / L) by ring,
      Real.cos_neg, hf_odd x, mul_neg]
  have hlift_eq : (fun z : UnitAddTorus (Fin 1) ↦
      (mFourier (-n) z).re * periodicLiftTorus L f z) = periodicLiftTorus L g := by
    ext z
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
    have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
      ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
    rw [hz_eq, periodicLiftTorus_apply hL.out hf_per, periodicLiftTorus_apply hL.out hg_per]
    have hm_re : (mFourier (-n) (fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle))).re =
        Real.cos (2 * Real.pi * (n 0 : ℝ) * (L * r) / L) := by
      rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
      simp only [Pi.neg_apply, Int.cast_neg, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, neg_mul, Complex.ofReal_mul, Complex.ofReal_div]
      rw [show (2 : ℂ) * Real.pi * Complex.I * -((n 0 : ℂ) * ((L * r : ℂ) / L)) =
          ((-(2 * Real.pi * (n 0 : ℝ) * (L * r) / L) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.cos_neg]; ring
    dsimp only [g]; rw [hm_re]
  have hint_zero : ∫ x in (0 : ℝ)..L, g x = 0 := by
    have h1 : ∫ x in (0 : ℝ)..L, g x = ∫ x in (-L)..(0 : ℝ), g x := by
      have hcomp := intervalIntegral.integral_comp_add_right g L (a := -L) (b := 0)
      simp only [neg_add_cancel, zero_add] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun x _ ↦ hg_per x
    have h2 : ∫ x in (-L)..(0 : ℝ), g x = -(∫ x in (0 : ℝ)..L, g x) := by
      have hneg := intervalIntegral.integral_comp_neg g (a := -L) (b := 0)
      simp only [neg_neg, neg_zero, hg_odd, intervalIntegral.integral_neg] at hneg
      linarith
    linarith
  have hbox := integral_periodicLiftTorus_eq hL.out hg_cont
  rw [integral_periodicBoxMeasure_real hL.out.le, pow_one, hint_zero] at hbox
  simp_rw [smul_eq_mul]; rw [hlift_eq]
  exact (mul_eq_zero.1 hbox).resolve_left hL.out.ne'

/-- Every wave $h_c$ on `snoidalSpeedDomain L` is odd (`HPerOdd L m`). -/
theorem snoidalWaveCurve_mem_HPerOdd {L : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi)
    (m : ℕ) {c : ℝ} (hc : c ∈ snoidalSpeedDomain L) :
    (snoidalWaveCurve L hL2pi m c).1 ∈ HPerOdd L m := by
  obtain ⟨hk, hcurve, _⟩ := (prop_WS hL2pi m).2 c hc
  rw [hcurve, snoidalWaveHPer_coe, mem_HPerOdd_iff]
  exact torusCosCoeff_smoothPeriodicToHPer_eq_zero_of_odd (contDiff_snoidalWaveFun L _)
    (snoidalWaveFun_periodic hL.out (by nlinarith [hk.1, hk.2])) (snoidalWaveFun_neg L _) m

private theorem snoidalWaveCurve_toLower_eq {L : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {c : ℝ} (hc : c ∈ snoidalSpeedDomain L) :
    toLowerHPerM hm (snoidalWaveCurve L hL2pi m₂ c) = snoidalWaveCurve L hL2pi m₁ c := by
  obtain ⟨hk₂, hEq₂, _⟩ := (prop_WS hL2pi m₂).2 c hc
  obtain ⟨hk₁, hEq₁, _⟩ := (prop_WS hL2pi m₁).2 c hc
  rw [hEq₂, hEq₁]
  apply Subtype.ext; rw [coe_toLowerHPerM]; exact snoidalWaveHPer_toLower hk₁ hm

private theorem cubeH1_snoidalWaveCurve_eq {L : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi)
    {c : ℝ} (hc : c ∈ snoidalSpeedDomain L) :
    let h := snoidalWaveCurve L hL2pi 2 c
    (1 - c ^ 2) • dxCLM L 0 (dxCLM L 1 h.1) + PeriodicSobolev.toLower (by omega : 0 ≤ 2) h.1 -
      mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h.1)
        (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h.1)) = 0 := by
  intro h
  obtain ⟨hk, hEq, _⟩ := (prop_WS hL2pi 2).2 c hc
  let k := snoidalModulusOfSpeedSq L (1 - c ^ 2)
  have hk_mem : k ∈ Set.Ioo 0 1 := hk
  have hω : 1 - c ^ 2 ∈ Set.Ioo 0 (L ^ 2 / (4 * Real.pi ^ 2)) :=
    one_sub_sq_mem_Ioo_of_snoidalSpeedDomain hL.out hL2pi hc
  have hω_eq : snoidalWaveSpeedSq L k = 1 - c ^ 2 := (snoidalModulusOfSpeedSq_spec hL.out hω).2
  have h_eq2 : h = snoidalWaveHPer L k hk 2 := hEq
  have h_eq1 : PeriodicSobolev.toLower (by omega : 1 ≤ 2) h.1 =
      (snoidalWaveHPer L k hk 1).1 := by rw [h_eq2, snoidalWaveHPer_toLower hk (by omega : 1 ≤ 2)]
  have h_eq0 : PeriodicSobolev.toLower (by omega : 0 ≤ 2) h.1 =
      (snoidalWaveHPer L k hk 0).1 := by rw [h_eq2, snoidalWaveHPer_toLower hk (by omega : 0 ≤ 2)]
  have hper := snoidalWaveFun_periodic (k := k) hL.out (show k ^ 2 < 1 by
    nlinarith [hk_mem.1, hk_mem.2])
  have hdiff := contDiff_snoidalWaveFun L k
  apply PeriodicSobolev.ext; apply Lp.ext
  have hae2 := smoothPeriodicToHPer_val_ae_eq (snoidalWaveFun L k) hdiff hper 2
  have hdx2 : dxCLM L 0 (dxCLM L 1 h.1) =
      smoothPeriodicToHPer L (deriv (deriv (snoidalWaveFun L k)))
        (contDiff_deriv_of_top (contDiff_deriv_of_top hdiff))
        (periodic_deriv (periodic_deriv hper)) 0 := by
    rw [h_eq2, snoidalWaveHPer_coe, dxCLM_smoothPeriodicToHPer hdiff hper 1,
      dxCLM_smoothPeriodicToHPer (contDiff_deriv_of_top hdiff) (periodic_deriv hper) 0]
  have hae_dx2 := smoothPeriodicToHPer_val_ae_eq (deriv (deriv (snoidalWaveFun L k)))
    (contDiff_deriv_of_top (contDiff_deriv_of_top hdiff))
    (periodic_deriv (periodic_deriv hper)) 0
  have hae_mul1 := mulH1L2_ae_eq_val (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h.1)
    (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h.1)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h.1))
  have hae_mul2 := mulH1L2_ae_eq_val (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h.1)
    (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h.1)
  rw [PeriodicSobolev.val_sub, PeriodicSobolev.val_add, PeriodicSobolev.val_smul,
    PeriodicSobolev.val_zero]
  filter_upwards [Lp.coeFn_sub
      ((1 - c ^ 2) • (dxCLM L 0 (dxCLM L 1 h.1)).val +
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h.1).val)
      (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h.1)
        (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h.1))).val,
    Lp.coeFn_add ((1 - c ^ 2) • (dxCLM L 0 (dxCLM L 1 h.1)).val)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h.1).val,
    Lp.coeFn_smul (1 - c ^ 2) (dxCLM L 0 (dxCLM L 1 h.1)).val,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := periodicBoxMeasure 1 L),
    hae_dx2, hae2, hae_mul1, hae_mul2] with z hsub hadd hsmul hzero hdx2e h2e hm1 hm2
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hzero,
    Pi.zero_apply, hdx2, hdx2e]
  simp only [mulH1L2CLM_apply] at hm1 hm2 ⊢
  rw [hm1, hm2, PeriodicSobolev.val_toLower, PeriodicSobolev.val_toLower, h_eq2,
    snoidalWaveHPer_coe, h2e]
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
  have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
  rw [hz_eq, periodicLiftTorus_apply hL.out (periodic_deriv (periodic_deriv hper)),
    periodicLiftTorus_apply hL.out hper]
  have hode := snoidalWave_solves_ode hL.out hk (L * r)
  rw [hω_eq] at hode
  linarith

private theorem torusSinCoeff_hSq_eq_zero {L k : ℝ} [hL : Fact (0 < L)]
    (hk : k ∈ Set.Ioo 0 1) (n : Fin 1 → ℤ) :
    torusSinCoeff (mulH1L2CLM L (snoidalWaveHPer L k hk 1).1
      (snoidalWaveHPer L k hk 0).1).val n = 0 := by
  have hper := snoidalWaveFun_periodic hL.out (by nlinarith [hk.1, hk.2])
  have hdiff := contDiff_snoidalWaveFun L k
  have hper2 : Function.Periodic (fun x ↦ snoidalWaveFun L k x ^ 2) L := periodic_pow hper 2
  have hdiff2 := hdiff.pow 2
  have heq : mulH1L2CLM L (snoidalWaveHPer L k hk 1).1 (snoidalWaveHPer L k hk 0).1 =
      smoothPeriodicToHPer L (fun x ↦ snoidalWaveFun L k x ^ 2) hdiff2 hper2 0 := by
    apply PeriodicSobolev.ext; apply Lp.ext
    filter_upwards [mulH1L2_ae_eq_val (snoidalWaveHPer L k hk 1).1 (snoidalWaveHPer L k hk 0).1,
      snoidalWaveHPer_val_ae_eq (L := L) hk 1, snoidalWaveHPer_val_ae_eq (L := L) hk 0,
      smoothPeriodicToHPer_val_ae_eq (fun x ↦ snoidalWaveFun L k x ^ 2) hdiff2 hper2 0] with
      z hmul h1 h0 hs
    rw [mulH1L2CLM_apply, hmul, h1, h0, hs]
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
    have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
      ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
    rw [hz_eq, snoidalWaveCont_apply hk (L * r), periodicLiftTorus_apply hL.out hper2]; ring
  rw [heq]
  have hae := (ae_periodicBoxMeasure_iff hL.out).1
    (smoothPeriodicToHPer_val_ae_eq (fun x ↦ snoidalWaveFun L k x ^ 2) hdiff2 hper2 0)
  rw [torusSinCoeff_congr_ae hae n, torusSinCoeff_def]
  let g : ℝ → ℝ := fun x ↦ Real.sin (-(2 * Real.pi * (n 0 : ℝ) * x / L)) * snoidalWaveFun L k x ^ 2
  have hg_cont : Continuous g :=
    (Real.continuous_sin.comp (by fun_prop)).mul hdiff2.continuous
  have hg_per : Function.Periodic g L := fun x ↦ by
    dsimp only [g]
    have harg : -(2 * Real.pi * (n 0 : ℝ) * (x + L) / L) =
        -(2 * Real.pi * (n 0 : ℝ) * x / L) + (-n 0 : ℤ) * (2 * Real.pi) := by
      push_cast; field_simp [hL.out.ne']; ring
    rw [harg, Real.sin_add_int_mul_two_pi, hper x]
  have hg_odd : ∀ x, g (-x) = -g x := fun x ↦ by
    dsimp only [g]
    rw [show -(2 * Real.pi * (n 0 : ℝ) * (-x) / L) = -(-(2 * Real.pi * (n 0 : ℝ) * x / L)) by ring,
      Real.sin_neg, snoidalWaveFun_neg, neg_sq]; ring
  have hlift_eq : (fun z : UnitAddTorus (Fin 1) ↦
      (mFourier (-n) z).im * periodicLiftTorus L (fun x ↦ snoidalWaveFun L k x ^ 2) z) =
      periodicLiftTorus L g := by
    ext z
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (z 0)
    have hz_eq : z = fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle) := by
      ext i; rw [Subsingleton.elim i 0, ← hr]; congr 1; field_simp [hL.out.ne']
    rw [hz_eq, periodicLiftTorus_apply hL.out hper2, periodicLiftTorus_apply hL.out hg_per]
    have hm_im : (mFourier (-n) (fun _ : Fin 1 ↦ (((L * r) / L : ℝ) : UnitAddCircle))).im =
        Real.sin (-(2 * Real.pi * (n 0 : ℝ) * (L * r) / L)) := by
      rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
      simp only [Pi.neg_apply, Int.cast_neg, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, neg_mul, Complex.ofReal_mul, Complex.ofReal_div]
      rw [show (2 : ℂ) * Real.pi * Complex.I * -((n 0 : ℂ) * ((L * r : ℂ) / L)) =
          ((-(2 * Real.pi * (n 0 : ℝ) * (L * r) / L) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    dsimp only [g]; rw [hm_im]
  have hint_zero : ∫ x in (0 : ℝ)..L, g x = 0 := by
    have h1 : ∫ x in (0 : ℝ)..L, g x = ∫ x in (-L)..(0 : ℝ), g x := by
      have hcomp := intervalIntegral.integral_comp_add_right g L (a := -L) (b := 0)
      simp only [neg_add_cancel, zero_add] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun x _ ↦ hg_per x
    have h2 : ∫ x in (-L)..(0 : ℝ), g x = -(∫ x in (0 : ℝ)..L, g x) := by
      have hneg := intervalIntegral.integral_comp_neg g (a := -L) (b := 0)
      simp only [neg_neg, neg_zero, hg_odd, intervalIntegral.integral_neg] at hneg
      linarith
    linarith
  have hbox := integral_periodicLiftTorus_eq hL.out hg_cont
  rw [integral_periodicBoxMeasure_real hL.out.le, pow_one, hint_zero] at hbox
  simp_rw [smul_eq_mul]; rw [hlift_eq]
  exact (mul_eq_zero.1 hbox).resolve_left hL.out.ne'

private theorem integral_hSq_mul_odd_eq_zero {L k : ℝ} [hL : Fact (0 < L)]
    (hk : k ∈ Set.Ioo 0 1) {η : HPer L 2} (hη : η ∈ HPerOdd L 2) :
    ∫ z, snoidalWaveCont L k hk z ^ 2 * (η.val : UnitAddTorus (Fin 1) → ℝ) z
      ∂(periodicBoxMeasure 1 L) = 0 := by
  let wSq := mulH1L2CLM L (snoidalWaveHPer L k hk 1).1 (snoidalWaveHPer L k hk 0).1
  have hint_eq : ∫ z, snoidalWaveCont L k hk z ^ 2 * (η.val : UnitAddTorus (Fin 1) → ℝ) z
        ∂(periodicBoxMeasure 1 L) =
      l2Inner L wSq (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η) := by
    rw [l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulH1L2_ae_eq_val (snoidalWaveHPer L k hk 1).1 (snoidalWaveHPer L k hk 0).1,
      snoidalWaveHPer_val_ae_eq (L := L) hk 1, snoidalWaveHPer_val_ae_eq (L := L) hk 0] with
      z hz h1 h0
    simp only [RCLike.inner_apply, conj_trivial, PeriodicSobolev.val_toLower, wSq,
      mulH1L2CLM_apply]
    rw [hz, h1, h0]; ring
  rw [hint_eq, l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply]
  have hs := hasSum_inner_periodicBoxMeasure hL.out wSq.val
    (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η).val
  have hzero : ∀ n : Fin 1 → ℤ,
      L ^ 1 * (torusCosCoeff wSq.val n *
          torusCosCoeff (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η).val n +
        torusSinCoeff wSq.val n *
          torusSinCoeff (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η).val n) = 0 := fun n ↦ by
    rw [PeriodicSobolev.val_toLower, (mem_HPerOdd_iff η).1 hη n, torusSinCoeff_hSq_eq_zero hk n]
    ring
  exact hs.unique (by simpa only [hzero] using hasSum_zero)

private theorem hasDerivAt_snoidalWaveCurve {L : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi)
    (m : ℕ) {c : ℝ} (hc : c ∈ snoidalSpeedDomain L) :
    HasDerivAt (snoidalWaveCurve L hL2pi m) (deriv (snoidalWaveCurve L hL2pi m) c) c :=
  ((((prop_WS hL2pi m).1.contDiffAt
    ((isOpen_snoidalSpeedDomain hL.out hL2pi).mem_nhds hc)).differentiableAt
    (by simp)).hasDerivAt)

/-- **Equations `\eqref{calcL}`–`\eqref{calcL2}` (Proposition 4.2, `\label{propstab}`, lines
828–841)**: differentiating the snoidal traveling wave $c \mapsto h_c$ on `snoidalSpeedDomain L`
yields an odd perturbation $\eta_c = \partial_c h_c \in H^2_{\mathrm{per}, m}$ satisfying
$$\mathcal{L}_1^{(1 - c^2)} \eta_c = -2 c h_c'', \qquad
\mathcal{L}_{1\Pi} \eta_c = -2 c h_c'', \qquad
\mathcal{L}_\Pi (\eta_c, \zeta_c) = \mathcal{L}(\eta_c, \zeta_c) = (-c h_c'', h_c'),$$
where $\zeta_c = \partial_c(c h'_c) = h'_c + c \eta'_c$. -/
theorem snoidalWaveCurve_deriv_eq_calcL {L c : ℝ} [hL : Fact (0 < L)] (hL2pi : L < 2 * Real.pi)
    (hc : c ∈ snoidalSpeedDomain L) :
    let h₃ := snoidalWaveCurve L hL2pi 3 c
    let h₂ := snoidalWaveCurve L hL2pi 2 c
    let η := deriv (snoidalWaveCurve L hL2pi 2) c
    let ζ : HPerM L 1 := dxZeroMeanCLM L 1 h₂ + c • dxZeroMeanCLM L 1 η
    let h' := dxZeroMeanCLM L 2 h₃
    let h'' := dxZeroMeanCLM L 1 h'
    let k := snoidalModulusOfSpeedSq L (1 - c ^ 2)
    have hk : k ∈ Set.Ioo 0 1 := (prop_WS hL2pi 2).2 c hc |>.choose
    let hCont := snoidalWaveCont L k hk
    (η.1 ∈ HPerOdd L 2) ∧
    (∫ z, hCont z ^ 2 * (η.1.val : UnitAddTorus (Fin 1) → ℝ) z ∂(periodicBoxMeasure 1 L) = 0) ∧
    (linearizedOpL1 L (1 - c ^ 2) hCont η.1 = (-2 * c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
      h''.1) ∧
    (periodicFluctProj 1 L 0 (linearizedOpL1 L (1 - c ^ 2) hCont η.1) =
      (-2 * c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) h''.1) ∧
    (linearizedOpL L c hCont (η.1, ζ.1) =
      ((-c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) h''.1,
        PeriodicSobolev.toLower (by omega : 0 ≤ 2) h'.1)) ∧
    (constrainedOpLPi L c hCont (η, ζ) =
      ((-c) • toLowerHPerM (by omega : 0 ≤ 1) h'', toLowerHPerM (by omega : 0 ≤ 2) h')) := by
  intro h₃ h₂ η ζ h' h'' k hk hCont
  have hη_odd : η.1 ∈ HPerOdd L 2 := by
    rw [mem_HPerOdd_iff]; intro n
    let ev : HPerM L 2 →L[ℝ] ℝ :=
      (PeriodicSobolev.cosCoeffCLM n) ∘L (periodicZeroMeanSubspace 1 L 2).subtypeL
    have hcomp := (ev.hasFDerivAt.comp_hasDerivAt c
      (hasDerivAt_snoidalWaveCurve hL2pi 2 hc)).deriv
    have hev0 : (fun t ↦ ev (snoidalWaveCurve L hL2pi 2 t)) =ᶠ[𝓝 c] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_snoidalSpeedDomain hL.out hL2pi).mem_nhds hc] with t ht
      change (PeriodicSobolev.cosCoeffCLM n (snoidalWaveCurve L hL2pi 2 t).1) = 0
      rw [PeriodicSobolev.cosCoeffCLM_apply]
      exact (mem_HPerOdd_iff (snoidalWaveCurve L hL2pi 2 t).1).1
        (snoidalWaveCurve_mem_HPerOdd hL2pi 2 ht) n
    change deriv (fun t ↦ ev (snoidalWaveCurve L hL2pi 2 t)) c = _ at hcomp
    rw [hev0.deriv_eq, deriv_const] at hcomp
    symm
    simpa only [ev, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      PeriodicSobolev.cosCoeffCLM_apply] using hcomp
  have hint0 : ∫ z, hCont z ^ 2 * (η.1.val : UnitAddTorus (Fin 1) → ℝ) z
      ∂(periodicBoxMeasure 1 L) = 0 :=
    integral_hSq_mul_odd_eq_zero hk hη_odd
  have hd_h : HasDerivAt (fun t ↦ (snoidalWaveCurve L hL2pi 2 t).1) η.1 c :=
    (periodicZeroMeanSubspace 1 L 2).subtypeL.hasFDerivAt.comp_hasDerivAt c
      (hasDerivAt_snoidalWaveCurve hL2pi 2 hc)
  have hd_h1 : HasDerivAt (fun t ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 2)
      (snoidalWaveCurve L hL2pi 2 t).1) (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1) c :=
    (PeriodicSobolev.toLower (by omega : 1 ≤ 2)).hasFDerivAt.comp_hasDerivAt c hd_h
  have hd_h0 : HasDerivAt (fun t ↦ PeriodicSobolev.toLower (by omega : 0 ≤ 2)
      (snoidalWaveCurve L hL2pi 2 t).1) (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) c :=
    (PeriodicSobolev.toLower (by omega : 0 ≤ 2)).hasFDerivAt.comp_hasDerivAt c hd_h
  have hd_h2 : HasDerivAt (fun t ↦ dxCLM L 0 (dxCLM L 1 (snoidalWaveCurve L hL2pi 2 t).1))
      (dxCLM L 0 (dxCLM L 1 η.1)) c :=
    (dxCLM L 0 ∘L dxCLM L 1).hasFDerivAt.comp_hasDerivAt c hd_h
  have hd_ω : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * c) c := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * c) c := by simpa using hasDerivAt_pow 2 c
    convert (hasDerivAt_const c (1 : ℝ)).sub hsq using 1; ring
  have hd_t1 :
      HasDerivAt (fun t ↦ (1 - t ^ 2) • dxCLM L 0 (dxCLM L 1 (snoidalWaveCurve L hL2pi 2 t).1))
        ((-2 * c) • dxCLM L 0 (dxCLM L 1 h₂.1) + (1 - c ^ 2) • dxCLM L 0 (dxCLM L 1 η.1)) c := by
    convert hd_ω.smul hd_h2 using 1; module
  have hd_sq : HasDerivAt (fun t ↦
      mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1))
      ((2 : ℝ) • mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1)) c := by
    have h1 := ((mulH1L2CLM L).isBoundedBilinearMap.hasFDerivAt
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1,
        PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1)).comp_hasDerivAt c (hd_h1.prodMk hd_h0)
    have h2 : ((mulH1L2CLM L).isBoundedBilinearMap.deriv
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1,
          PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1))
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1,
          PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) =
        (2 : ℝ) • mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) := by
      rw [IsBoundedBilinearMap.deriv_apply]; dsimp only
      have hto01 (u : HPer L 2) :
          PeriodicSobolev.toLower (by omega : 0 ≤ 1)
              (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u) =
            PeriodicSobolev.toLower (by omega : 0 ≤ 2) u := by
        apply PeriodicSobolev.ext; simp [PeriodicSobolev.val_toLower]
      have hcomm : mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1) =
          mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) := by
        have h0 := mulH1L2CLM_comm_H1 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1)
          (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
        rwa [hto01 h₂.1, hto01 η.1] at h0
      rw [hcomm, two_smul]
    exact h2 ▸ h1
  have hd_cube : HasDerivAt (fun t ↦
      mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1)
        (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1)))
      ((3 : ℝ) • mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1)
        (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1))) c := by
    have h1 := ((mulH1L2CLM L).isBoundedBilinearMap.hasFDerivAt
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1,
        mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1))).comp_hasDerivAt c
      (hd_h1.prodMk hd_sq)
    have h2 : ((mulH1L2CLM L).isBoundedBilinearMap.deriv
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1,
          mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1)))
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1,
          (2 : ℝ) • mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1)) =
        (3 : ℝ) • mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1)
          (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1)) := by
      rw [IsBoundedBilinearMap.deriv_apply]; dsimp only
      have hassoc : mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
            ((2 : ℝ) • mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1)) =
          (2 : ℝ) • mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1)
            (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1)) := by
        rw [map_smul]; congr 1
        apply PeriodicSobolev.ext; apply Lp.ext
        filter_upwards [mulH1L2_ae_eq_val (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
            (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1)),
          mulH1L2_ae_eq_val (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1),
          mulH1L2_ae_eq_val (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1)
            (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1)),
          mulH1L2_ae_eq_val (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1)] with z ha hb hc' hd'
        simp only [mulH1L2CLM_apply] at ha hb hc' hd' ⊢
        rw [ha, hb, hc', hd', PeriodicSobolev.val_toLower, PeriodicSobolev.val_toLower,
          PeriodicSobolev.val_toLower, PeriodicSobolev.val_toLower]; ring
      rw [hassoc]; module
    exact h2 ▸ h1
  have hzero_deriv : (-2 * c) • dxCLM L 0 (dxCLM L 1 h₂.1) +
      (1 - c ^ 2) • dxCLM L 0 (dxCLM L 1 η.1) +
      PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1 -
      (3 : ℝ) • mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1)
        (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1)) = 0 := by
    have hd_all := (hd_t1.add hd_h0).sub hd_cube
    have hev0 : (fun t ↦ (1 - t ^ 2) • dxCLM L 0 (dxCLM L 1 (snoidalWaveCurve L hL2pi 2 t).1) +
          PeriodicSobolev.toLower (by omega : 0 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1 -
          mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1)
            (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2)
                (snoidalWaveCurve L hL2pi 2 t).1)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
                (snoidalWaveCurve L hL2pi 2 t).1))) =ᶠ[𝓝 c]
        fun _ ↦ (0 : L2Per L) := by
      filter_upwards [(isOpen_snoidalSpeedDomain hL.out hL2pi).mem_nhds hc] with t ht
      exact cubeH1_snoidalWaveCurve_eq hL2pi ht
    have h0 := hd_all.deriv
    have hfun_eq :
        (((fun t ↦ (1 - t ^ 2) • dxCLM L 0 (dxCLM L 1 (snoidalWaveCurve L hL2pi 2 t).1)) +
            fun t ↦ PeriodicSobolev.toLower (by omega : 0 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1) -
          fun t ↦ mulH1L2CLM L
            (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1)
            (mulH1L2CLM L
              (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1))) =
        fun t ↦ (1 - t ^ 2) • dxCLM L 0 (dxCLM L 1 (snoidalWaveCurve L hL2pi 2 t).1) +
          PeriodicSobolev.toLower (by omega : 0 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1 -
          mulH1L2CLM L
            (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1)
            (mulH1L2CLM L
              (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1)
              (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
                (snoidalWaveCurve L hL2pi 2 t).1)) := rfl
    rw [hfun_eq, hev0.deriv_eq, deriv_const] at h0
    exact h0.symm
  have hL1_pot : (3 : ℝ) • mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1)
        (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1)) =
      linearizedOpL1 L (1 - c ^ 2) hCont η.1 +
        (1 - c ^ 2) • dxCLM L 0 (dxCLM L 1 η.1) +
        PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1 := by
    have hh2_eq : h₂ = snoidalWaveHPer L k hk 2 := ((prop_WS hL2pi 2).2 c hc).2.1
    apply PeriodicSobolev.ext; apply Lp.ext
    rw [PeriodicSobolev.val_add, PeriodicSobolev.val_add, PeriodicSobolev.val_smul,
      PeriodicSobolev.val_smul]
    filter_upwards [linearizedOpL1_val_ae_eq (ω := 1 - c ^ 2) hCont η.1,
      Lp.coeFn_add ((linearizedOpL1 L (1 - c ^ 2) hCont η.1).val +
          (1 - c ^ 2) • (dxCLM L 0 (dxCLM L 1 η.1)).val)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1).val,
      Lp.coeFn_add (linearizedOpL1 L (1 - c ^ 2) hCont η.1).val
        ((1 - c ^ 2) • (dxCLM L 0 (dxCLM L 1 η.1)).val),
      Lp.coeFn_smul (1 - c ^ 2) (dxCLM L 0 (dxCLM L 1 η.1)).val,
      Lp.coeFn_smul (3 : ℝ) (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1)
        (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1))).val,
      mulH1L2_ae_eq_val (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1)
        (mulH1L2CLM L (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1)),
      mulH1L2_ae_eq_val (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h₂.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h₂.1),
      hh2_eq ▸ snoidalWaveHPer_val_ae_eq (L := L) hk 2] with z hL1 ha1 ha2 hs1 hs2 hm1 hm2 hh2
    dsimp only [hCont]
    simp only [mulH1L2CLM_apply] at hs2 hm1 hm2 ⊢
    rw [hs2, Pi.smul_apply, smul_eq_mul, hm1, hm2, ha1, Pi.add_apply, ha2, Pi.add_apply, hs1,
      Pi.smul_apply, smul_eq_mul, hL1]
    simp only [PeriodicSobolev.val_toLower]
    rw [hh2]
    ring
  have hdx2_eq : dxCLM L 0 (dxCLM L 1 h₂.1) = PeriodicSobolev.toLower (by omega : 0 ≤ 1) h''.1 := by
    have h23 : h₂ = toLowerHPerM (by omega : 2 ≤ 3) h₃ := (snoidalWaveCurve_toLower_eq hL2pi
      (by omega : 2 ≤ 3) hc).symm
    have h1 : dxCLM L 1 h₂.1 = PeriodicSobolev.toLower (by omega : 1 ≤ 2) h'.1 := by
      rw [h23, coe_toLowerHPerM, dxCLM_toLower_eq (by omega : 1 ≤ 2), coe_dxZeroMeanCLM]
    rw [h1, dxCLM_toLower_eq (by omega : 0 ≤ 1), coe_dxZeroMeanCLM h']
  have hcalcL : linearizedOpL1 L (1 - c ^ 2) hCont η.1 =
      (-2 * c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) h''.1 := by
    rw [hL1_pot] at hzero_deriv
    have hsub0 : (-2 * c) • dxCLM L 0 (dxCLM L 1 h₂.1) -
        linearizedOpL1 L (1 - c ^ 2) hCont η.1 = 0 := by
      rw [← hzero_deriv]; module
    have hneg : linearizedOpL1 L (1 - c ^ 2) hCont η.1 =
        (-2 * c) • dxCLM L 0 (dxCLM L 1 h₂.1) := (sub_eq_zero.1 hsub0).symm
    rwa [hdx2_eq] at hneg
  have hcalcL_Pi : periodicFluctProj 1 L 0 (linearizedOpL1 L (1 - c ^ 2) hCont η.1) =
      (-2 * c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) h''.1 := by
    rw [hcalcL, map_smul, periodicFluctProj_eq_self_of_zeroMean]
    rw [PeriodicSobolev.toL2_toLower]
    exact (mem_periodicZeroMeanSubspace_iff h''.1).1 h''.2
  have hζ_val : ζ.1 = dxCLM L 1 h₂.1 + c • dxCLM L 1 η.1 := by
    dsimp only [ζ]; rw [Submodule.coe_add, Submodule.coe_smul, coe_dxZeroMeanCLM, coe_dxZeroMeanCLM]
  have hcalcL1 : linearizedOpL L c hCont (η.1, ζ.1) =
      ((-c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) h''.1,
        PeriodicSobolev.toLower (by omega : 0 ≤ 2) h'.1) := by
    have h1_comp : linearizedOpL1 L 1 hCont η.1 + c • dxCLM L 0 ζ.1 =
        (-c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) h''.1 := by
      have hsplit : linearizedOpL1 L 1 hCont η.1 =
          linearizedOpL1 L (1 - c ^ 2) hCont η.1 - (c ^ 2) • dxCLM L 0 (dxCLM L 1 η.1) := by
        simp only [linearizedOpL1_apply]; module
      rw [hsplit, hcalcL, hζ_val, map_add, map_smul, hdx2_eq, smul_add, smul_smul]; module
    have h2_comp : (-c) • dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1) +
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) ζ.1 =
        PeriodicSobolev.toLower (by omega : 0 ≤ 2) h'.1 := by
      have h23 : h₂ = toLowerHPerM (by omega : 2 ≤ 3) h₃ := (snoidalWaveCurve_toLower_eq hL2pi
        (by omega : 2 ≤ 3) hc).symm
      have hlow_h2 : PeriodicSobolev.toLower (by omega : 0 ≤ 1) (dxCLM L 1 h₂.1) =
          PeriodicSobolev.toLower (by omega : 0 ≤ 2) h'.1 := by
        rw [h23, coe_toLowerHPerM, dxCLM_toLower_eq (by omega : 1 ≤ 2) h₃.1,
          ← coe_dxZeroMeanCLM h₃]
        apply PeriodicSobolev.ext
        rw [PeriodicSobolev.val_toLower, PeriodicSobolev.val_toLower, PeriodicSobolev.val_toLower]
      rw [hζ_val, map_add, map_smul, dxCLM_toLower_eq (by omega : 0 ≤ 1) η.1, hlow_h2]; module
    exact Prod.ext (by simpa only [linearizedOpL_apply] using h1_comp)
      (by simpa only [linearizedOpL_apply] using h2_comp)
  have hcalcL2 : constrainedOpLPi L c hCont (η, ζ) =
      ((-c) • toLowerHPerM (by omega : 0 ≤ 1) h'', toLowerHPerM (by omega : 0 ≤ 2) h') := by
    ext1 <;> apply Subtype.ext
    · simp only [constrainedOpLPi_apply, Submodule.coe_smul, coe_toLowerHPerM]
      rw [hcalcL1]; simp only [map_smul]
      rw [periodicFluctProj_eq_self_of_zeroMean]
      rw [PeriodicSobolev.toL2_toLower]
      exact (mem_periodicZeroMeanSubspace_iff h''.1).1 h''.2
    · simp only [constrainedOpLPi_apply, coe_toLowerHPerM]
      rw [hcalcL1]
  exact ⟨hη_odd, hint0, hcalcL, hcalcL_Pi, hcalcL1, hcalcL2⟩

/-- **Equations `\eqref{calcL3}`–`\eqref{calcL5}` (Proposition 4.2, `\label{propstab}`, lines
842–865)**: along `snoidalSpeedDomain L`,
1. $d'(c) = -\mathcal{F}(h_c, c h'_c) = -c \int_0^L (h'_c)^2\,dx$;
2. $d''(c) = -\langle \mathcal{L}_\Pi(\eta_c, \zeta_c), (\eta_c, \zeta_c)
   \rangle_{\mathbb{L}^2_{\mathrm{per}}} < 0$. -/
theorem snoidalAction_deriv_and_second_deriv_neg {L c : ℝ} [hL : Fact (0 < L)]
    (hL2pi : L < 2 * Real.pi) (hc : c ∈ snoidalSpeedDomain L) :
    HasDerivAt (snoidalAction L hL2pi) (-snoidalMomentum L hL2pi c) c ∧
      (snoidalMomentum L hL2pi c =
        c * ‖PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1)‖ ^ 2) ∧
      (deriv (deriv (snoidalAction L hL2pi)) c < 0) := by
  have hmom_eq (t : ℝ) : snoidalMomentum L hL2pi t =
      t * ‖PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 t).1)‖ ^ 2 := by
    dsimp only [snoidalMomentum]
    rw [momentumFunctional_def, l2Inner_def, PeriodicSobolev.toL2.map_smul, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hd_act : ∀ t ∈ snoidalSpeedDomain L,
      HasDerivAt (snoidalAction L hL2pi) (-snoidalMomentum L hL2pi t) t := by
    intro t ht
    let h_fn : ℝ → HPer L 1 := fun s ↦ (snoidalWaveCurve L hL2pi 1 s).1
    let ψ_fn : ℝ → L2Per L := fun s ↦ s • dxCLM L 0 (h_fn s)
    let η₁ : HPer L 1 := (deriv (snoidalWaveCurve L hL2pi 1) t).1
    let ζ₀ : L2Per L := dxCLM L 0 (h_fn t) + t • dxCLM L 0 η₁
    have hd_h1 : HasDerivAt h_fn η₁ t :=
      (periodicZeroMeanSubspace 1 L 1).subtypeL.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_snoidalWaveCurve hL2pi 1 ht)
    have hd_dxh : HasDerivAt (fun s ↦ dxCLM L 0 (h_fn s)) (dxCLM L 0 η₁) t :=
      (dxCLM L 0).hasFDerivAt.comp_hasDerivAt t hd_h1
    have hd_ψ : HasDerivAt ψ_fn ζ₀ t :=
      ((hasDerivAt_id t).smul hd_dxh).congr_deriv (by simp [ζ₀]; module)
    have hd_h0 : HasDerivAt (fun s ↦ PeriodicSobolev.toLower (by omega : 0 ≤ 1) (h_fn s))
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) η₁) t :=
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1)).hasFDerivAt.comp_hasDerivAt t hd_h1
    have hd_n1 := (norm_toL2_sq_derivWithin hd_dxh.hasDerivWithinAt).hasDerivAt
      (isOpen_univ.mem_nhds trivial)
    have hd_n2 := (norm_toL2_sq_derivWithin hd_ψ.hasDerivWithinAt).hasDerivAt
      (isOpen_univ.mem_nhds trivial)
    have hd_n0 := (norm_toL2_sq_derivWithin hd_h0.hasDerivWithinAt).hasDerivAt
      (isOpen_univ.mem_nhds trivial)
    let i01 : HPer L 1 →L[ℝ] L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1)
    have hd_sq_h : HasDerivAt (fun s ↦ mulH1L2CLM L (h_fn s) (i01 (h_fn s)))
        ((2 : ℝ) • mulH1L2CLM L (h_fn t) (i01 η₁)) t := by
      have h1 := ((mulH1L2CLM L).isBoundedBilinearMap.hasFDerivAt
        (h_fn t, i01 (h_fn t))).comp_hasDerivAt t (hd_h1.prodMk hd_h0)
      have h2 : ((mulH1L2CLM L).isBoundedBilinearMap.deriv (h_fn t, i01 (h_fn t)))
            (η₁, i01 η₁) =
          (2 : ℝ) • mulH1L2CLM L (h_fn t) (i01 η₁) := by
        rw [IsBoundedBilinearMap.deriv_apply]; dsimp only
        rw [mulH1L2CLM_comm_H1 η₁ (h_fn t), two_smul]
      exact h2 ▸ h1
    have hd_l4 : HasDerivAt (fun s ↦ l4Integral L (h_fn s))
        (4 * ∫ z, ((h_fn t).val : UnitAddTorus (Fin 1) → ℝ) z ^ 3 *
          (η₁.val : UnitAddTorus (Fin 1) → ℝ) z ∂(periodicBoxMeasure 1 L)) t := by
      have h_inner := ((l2Inner_derivWithin (s := Set.univ) hd_sq_h.hasDerivWithinAt
          hd_sq_h.hasDerivWithinAt).hasDerivAt
          (isOpen_univ.mem_nhds trivial)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ l4Integral_eq_l2Inner_sq (h_fn s))
      refine h_inner.congr_deriv ?_
      have hsym : l2Inner L ((2 : ℝ) • mulH1L2CLM L (h_fn t) (i01 η₁))
            (mulH1L2CLM L (h_fn t) (i01 (h_fn t))) +
          l2Inner L (mulH1L2CLM L (h_fn t) (i01 (h_fn t)))
            ((2 : ℝ) • mulH1L2CLM L (h_fn t) (i01 η₁)) =
          4 * l2Inner L (mulH1L2CLM L (h_fn t) (i01 (h_fn t)))
            (mulH1L2CLM L (h_fn t) (i01 η₁)) := by
        simp only [l2Inner_def, PeriodicSobolev.toL2.map_smul, real_inner_smul_left,
          real_inner_smul_right]
        rw [real_inner_comm (PeriodicSobolev.toL2 (mulH1L2CLM L (h_fn t) (i01 (h_fn t))))]; ring
      rw [hsym, l2Inner_def, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [mulH1L2_ae_eq_val (h_fn t) (i01 (h_fn t)),
        mulH1L2_ae_eq_val (h_fn t) (i01 η₁)] with z h1 h2
      simp only [PeriodicSobolev.toL2_apply, RCLike.inner_apply, conj_trivial, mulH1L2CLM_apply]
      rw [h1, h2]; simp only [i01, PeriodicSobolev.val_toLower]; ring
    have hd_E := (((hd_n1.add hd_n2).sub hd_n0).add (hd_l4.const_mul (1 / 2 : ℝ))).const_mul
      (1 / 2 : ℝ)
    have hd_F : HasDerivAt (fun s ↦ momentumFunctional L (h_fn s, ψ_fn s))
        (l2Inner L (dxCLM L 0 η₁) (ψ_fn t) + l2Inner L (dxCLM L 0 (h_fn t)) ζ₀) t :=
      ((l2Inner_derivWithin (s := Set.univ) hd_dxh.hasDerivWithinAt
          hd_ψ.hasDerivWithinAt).hasDerivAt
        (isOpen_univ.mem_nhds trivial)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ momentumFunctional_def (h_fn s, ψ_fn s))
    have hd_cF := (hasDerivAt_id t).mul hd_F
    have hd_G := hd_E.sub hd_cF
    refine (hd_G.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [snoidalAction, h_fn, ψ_fn, Pi.sub_apply, Pi.mul_apply, id_eq]
      rw [actionFunctional_def, energyFunctional_def]; rfl
    obtain ⟨hk, hcurve, _⟩ := (prop_WS hL2pi 1).2 t ht
    let k := snoidalModulusOfSpeedSq L (1 - t ^ 2)
    have hω_eq : 1 - t ^ 2 = snoidalWaveSpeedSq L k :=
      (snoidalModulusOfSpeedSq_spec hL.out
        (one_sub_sq_mem_Ioo_of_snoidalSpeedDomain hL.out hL2pi ht)).2.symm
    have hweak := snoidalWave_weak_ode (L := L) hk η₁
    rw [← hω_eq] at hweak
    have h_fn_eq : h_fn t = (snoidalWaveHPer L k hk 1).1 := by
      dsimp only [h_fn]; rw [hcurve]
    have hint_cont : ∫ z, snoidalWaveCont L k hk z ^ 3 * (η₁.val : UnitAddTorus (Fin 1) → ℝ) z
          ∂(periodicBoxMeasure 1 L) =
        ∫ z, ((h_fn t).val : UnitAddTorus (Fin 1) → ℝ) z ^ 3 *
          (η₁.val : UnitAddTorus (Fin 1) → ℝ) z ∂(periodicBoxMeasure 1 L) := by
      refine integral_congr_ae ?_
      filter_upwards [snoidalWaveHPer_val_ae_eq (L := L) hk 1] with z hz
      rw [h_fn_eq, hz]
    rw [hint_cont, h_fn_eq.symm, l2Inner_def, l2Inner_def] at hweak
    have hq_inner : ⟪PeriodicSobolev.toL2 (ψ_fn t), PeriodicSobolev.toL2 ζ₀⟫_ℝ =
        t * ⟪PeriodicSobolev.toL2 (dxCLM L 0 (h_fn t)), PeriodicSobolev.toL2 ζ₀⟫_ℝ := by
      dsimp only [ψ_fn]; rw [PeriodicSobolev.toL2.map_smul, real_inner_smul_left]
    have hF_inner : l2Inner L (dxCLM L 0 η₁) (ψ_fn t) =
        t * l2Inner L (dxCLM L 0 (h_fn t)) (dxCLM L 0 η₁) := by
      dsimp only [ψ_fn]
      rw [l2Inner_def, l2Inner_def, PeriodicSobolev.toL2.map_smul, real_inner_smul_right,
        real_inner_comm]
    rw [hq_inner, hF_inner, show id t = t from rfl, one_mul,
      show snoidalMomentum L hL2pi t = momentumFunctional L (h_fn t, ψ_fn t) from rfl]
    simp only [l2Inner_def]
    linear_combination hweak
  have hd_c := hd_act c hc
  refine ⟨hd_c, hmom_eq c, ?_⟩
  let h₃ := snoidalWaveCurve L hL2pi 3 c
  let h₂ := snoidalWaveCurve L hL2pi 2 c
  let η := deriv (snoidalWaveCurve L hL2pi 2) c
  let ζ : HPerM L 1 := dxZeroMeanCLM L 1 h₂ + c • dxZeroMeanCLM L 1 η
  let h' := dxZeroMeanCLM L 2 h₃
  let h'' := dxZeroMeanCLM L 1 h'
  obtain ⟨hk, hcurve2, _⟩ := (prop_WS hL2pi 2).2 c hc
  let k := snoidalModulusOfSpeedSq L (1 - c ^ 2)
  have hk_mem : k ∈ Set.Ioo 0 1 := hk
  have hω_eq : snoidalWaveSpeedSq L k = 1 - c ^ 2 :=
    (snoidalModulusOfSpeedSq_spec hL.out
      (one_sub_sq_mem_Ioo_of_snoidalSpeedDomain hL.out hL2pi hc)).2
  have hω_lame : snoidalOmega L k = 1 - c ^ 2 := by
    rw [snoidalOmega_eq_snoidalWaveSpeedSq, hω_eq]
  let hCont := snoidalWaveCont L k hk
  have hcalc := snoidalWaveCurve_deriv_eq_calcL hL2pi hc
  have hderiv_ev : deriv (snoidalAction L hL2pi) =ᶠ[𝓝 c] fun t ↦ -snoidalMomentum L hL2pi t := by
    filter_upwards [(isOpen_snoidalSpeedDomain hL.out hL2pi).mem_nhds hc] with t ht
    exact (hd_act t ht).deriv
  have hd_h1 : HasDerivAt (fun t ↦ (snoidalWaveCurve L hL2pi 1 t).1)
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1) c := by
    have heq : (fun t ↦ (toLowerHPerM (by omega : 1 ≤ 2) (snoidalWaveCurve L hL2pi 2 t)).1) =
        fun t ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 2) (snoidalWaveCurve L hL2pi 2 t).1 :=
      funext fun t ↦ coe_toLowerHPerM (by omega : 1 ≤ 2) (snoidalWaveCurve L hL2pi 2 t)
    have hd2 : HasDerivAt (fun t ↦ (toLowerHPerM (by omega : 1 ≤ 2)
          (snoidalWaveCurve L hL2pi 2 t)).1)
        ((PeriodicSobolev.toLower (by omega : 1 ≤ 2) ∘L
          (periodicZeroMeanSubspace 1 L 2).subtypeL) η) c := by
      rw [heq]
      exact (PeriodicSobolev.toLower (by omega : 1 ≤ 2) ∘L
        (periodicZeroMeanSubspace 1 L 2).subtypeL).hasFDerivAt.comp_hasDerivAt c
        (hasDerivAt_snoidalWaveCurve hL2pi 2 hc)
    refine hd2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_snoidalSpeedDomain hL.out hL2pi).mem_nhds hc] with t ht
    rw [snoidalWaveCurve_toLower_eq hL2pi (by omega : 1 ≤ 2) ht]
  have hd_dx1 : HasDerivAt (fun t ↦ dxCLM L 0 (snoidalWaveCurve L hL2pi 1 t).1)
      (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1)) c :=
    (dxCLM L 0).hasFDerivAt.comp_hasDerivAt c hd_h1
  have hd_sq_dx : HasDerivAt
      (fun t ↦ ‖PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 t).1)‖ ^ 2)
      (2 * ⟪PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1),
        PeriodicSobolev.toL2 (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1))⟫_ℝ)
      c :=
    (norm_toL2_sq_derivWithin hd_dx1.hasDerivWithinAt).hasDerivAt (isOpen_univ.mem_nhds trivial)
  have hd_neg_mom : HasDerivAt (fun t ↦ -snoidalMomentum L hL2pi t)
      (-(‖PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1)‖ ^ 2 +
        c * (2 * ⟪PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1),
          PeriodicSobolev.toL2 (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1))⟫_ℝ)))
      c := by
    refine (((hasDerivAt_id c).mul hd_sq_dx).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by simp)
    rw [hmom_eq t]; rfl
  have hd2_eq : deriv (deriv (snoidalAction L hL2pi)) c =
      -(‖PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1)‖ ^ 2 +
        c * (2 * ⟪PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1),
          PeriodicSobolev.toL2
            (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1))⟫_ℝ)) := by
    rw [hderiv_ev.deriv_eq, hd_neg_mom.deriv]
  have hh12_eq : dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1 =
      PeriodicSobolev.toLower (by omega : 0 ≤ 2) h'.1 := by
    have h13 : snoidalWaveCurve L hL2pi 1 c = toLowerHPerM (by omega : 1 ≤ 3) h₃ :=
      (snoidalWaveCurve_toLower_eq hL2pi (by omega : 1 ≤ 3) hc).symm
    rw [h13, coe_toLowerHPerM, dxCLM_toLower_eq (by omega : 0 ≤ 2), coe_dxZeroMeanCLM]
  have hnorm_h' : ‖PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1)‖ ^ 2 =
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h'.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h'.1) := by
    rw [hh12_eq, l2Inner_def, real_inner_self_eq_norm_sq]
  have hcross_eq : c * ⟪PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1),
        PeriodicSobolev.toL2 (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1))⟫_ℝ =
      l2Inner L ((-c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) h''.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) := by
    have hh'1 : PeriodicSobolev.toL2 h'.1 =
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h'.1) :=
      (PeriodicSobolev.toL2_toLower (by omega : 1 ≤ 2) h'.1).symm
    have hdx_h' :
        PeriodicSobolev.toL2 (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h'.1)) =
          PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) h''.1) := by
      rw [dxCLM_toLower_eq (by omega : 0 ≤ 1), PeriodicSobolev.toL2_toLower,
        PeriodicSobolev.toL2_toLower]
      dsimp only [h'']
      rw [coe_dxZeroMeanCLM h']
    rw [hh12_eq, PeriodicSobolev.toL2_toLower, hh'1,
      ← neg_neg ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) h'.1),
        PeriodicSobolev.toL2 (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1))⟫_ℝ,
      ← inner_toL2_dxCLM_skew, hdx_h']
    simp only [l2Inner_def, map_smul, real_inner_smul_left, PeriodicSobolev.toL2_toLower]; ring
  have hζ_inner : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h'.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) ζ.1) =
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h'.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) h'.1) +
        c * ⟪PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1),
          PeriodicSobolev.toL2 (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1))⟫_ℝ := by
    have h23 : h₂ = toLowerHPerM (by omega : 2 ≤ 3) h₃ :=
      (snoidalWaveCurve_toLower_eq hL2pi (by omega : 2 ≤ 3) hc).symm
    have hlow_h2 : PeriodicSobolev.toLower (by omega : 0 ≤ 1) (dxCLM L 1 h₂.1) =
        PeriodicSobolev.toLower (by omega : 0 ≤ 2) h'.1 := by
      rw [h23, coe_toLowerHPerM, dxCLM_toLower_eq (by omega : 1 ≤ 2) h₃.1,
        ← coe_dxZeroMeanCLM h₃]
      apply PeriodicSobolev.ext
      rw [PeriodicSobolev.val_toLower, PeriodicSobolev.val_toLower, PeriodicSobolev.val_toLower]
    have hζ_val : ζ.1 = dxCLM L 1 h₂.1 + c • dxCLM L 1 η.1 := by
      dsimp only [ζ]
      rw [Submodule.coe_add, Submodule.coe_smul, coe_dxZeroMeanCLM, coe_dxZeroMeanCLM]
    rw [hζ_val, map_add, map_smul, hlow_h2, ← dxCLM_toLower_eq (by omega : 0 ≤ 1) η.1, hh12_eq]
    simp only [l2Inner_def, map_add, map_smul, inner_add_right, real_inner_smul_right,
      PeriodicSobolev.toL2_toLower]
  have hpair_eq : -(deriv (deriv (snoidalAction L hL2pi)) c) =
      l2Inner L (constrainedOpLPi L c hCont (η, ζ)).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) +
        l2Inner L (constrainedOpLPi L c hCont (η, ζ)).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) ζ.1) := by
    rw [hcalc.2.2.2.2.2]
    simp only [Submodule.coe_smul, coe_toLowerHPerM]
    rw [hd2_eq, hnorm_h', hζ_inner]
    rw [show c * (2 * ⟪PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1),
        PeriodicSobolev.toL2 (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1))⟫_ℝ) =
      2 * (c * ⟪PeriodicSobolev.toL2 (dxCLM L 0 (snoidalWaveCurve L hL2pi 1 c).1),
        PeriodicSobolev.toL2 (dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) η.1))⟫_ℝ)
      by ring, hcross_eq]
    ring
  have hcoer := (prop_leman1 hk_mem.1 hk_mem.2 hω_lame)
  obtain ⟨C₂, hC₂, hc₂⟩ := hcoer.2.2.2
  have hh3_eq : h₃ = snoidalWaveHPer L k hk 3 := (prop_WS hL2pi 3).2 c hc |>.2.1
  have hh'_eq : h'.1 = dxCLM L 2 (snoidalWaveHPer L k hk 3).1 := by
    dsimp only [h']; rw [hh3_eq, coe_dxZeroMeanCLM]
  have hh''_eq : h''.1 = dxCLM L 1 (dxCLM L 2 (snoidalWaveHPer L k hk 3).1) := by
    dsimp only [h'']; rw [coe_dxZeroMeanCLM, hh'_eq]
  let w₁M : HPerM L 2 := h'
  let w₂M : HPerM L 1 := c • h''
  let D : ℝ := ‖PeriodicSobolev.toL2 w₁M.1‖ ^ 2 + ‖PeriodicSobolev.toL2 w₂M.1‖ ^ 2
  have hD_pos : 0 < D := by
    have hf1 : 0 < ‖PeriodicSobolev.toL2 w₁M.1‖ ^ 2 := by
      have h1 := (l2Inner_lameOpL1_lameFun0_neg L hk_mem.1 hk_mem.2).2.1
      rw [PeriodicSobolev.toL2_toLower, ← dxCLM_snoidalWaveHPer_three_eq_lameFun1HPer2 hk_mem,
        ← hh'_eq] at h1
      exact h1
    dsimp only [D]; linarith [sq_nonneg ‖PeriodicSobolev.toL2 w₂M.1‖]
  let b₀ : ℝ :=
    (l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w₁M.1) +
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) ζ.1)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂M.1)) / D
  let PQ : HPerM L 2 × HPerM L 1 := (η - b₀ • w₁M, ζ - b₀ • w₂M)
  have hPQ_orth :
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) PQ.1.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (dxCLM L 2 (snoidalWaveHPer L k hk 3).1)) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) PQ.2.1)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
            (c • dxCLM L 1 (dxCLM L 2 (snoidalWaveHPer L k hk 3).1))) = 0 := by
    rw [← hh''_eq, ← hh'_eq]
    have h1 : PQ.1.1 = η.1 - b₀ • w₁M.1 := by
      dsimp only [PQ]; rw [Submodule.coe_sub, Submodule.coe_smul]
    have h2 : PQ.2.1 = ζ.1 - b₀ • w₂M.1 := by
      dsimp only [PQ]; rw [Submodule.coe_sub, Submodule.coe_smul]
    rw [h1, h2]
    exact orth_proj_sub_zero η.1 w₁M.1 ζ.1 w₂M.1 hD_pos.ne'
  have hPQ_ne0 : 0 < ‖PeriodicSobolev.toL2 PQ.1.1‖ ^ 2 + ‖PeriodicSobolev.toL2 PQ.2.1‖ ^ 2 := by
    by_contra hle; push Not at hle
    have hPQ0 : PQ = (0, 0) := by
      have h10 : PeriodicSobolev.toL2 PQ.1.1 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1
        (le_antisymm (by linarith [sq_nonneg ‖PeriodicSobolev.toL2 PQ.2.1‖]) (sq_nonneg _)))
      have h20 : PeriodicSobolev.toL2 PQ.2.1 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1
        (le_antisymm (by linarith [sq_nonneg ‖PeriodicSobolev.toL2 PQ.1.1‖]) (sq_nonneg _)))
      ext1 <;> apply Subtype.ext <;> apply PeriodicSobolev.ext
      · simpa only [Submodule.coe_zero, PeriodicSobolev.val_zero, PeriodicSobolev.toL2_apply]
          using h10
      · simpa only [Submodule.coe_zero, PeriodicSobolev.val_zero, PeriodicSobolev.toL2_apply]
          using h20
    have hηζ_span : ∃ α : ℝ, η.1 = α • dxCLM L 2 (snoidalWaveHPer L k hk 3).1 ∧
        ζ.1 = α • (c • dxCLM L 1 (dxCLM L 2 (snoidalWaveHPer L k hk 3).1)) := by
      refine ⟨b₀, ?_, ?_⟩
      · have h1 := congrArg (fun X : HPerM L 2 × HPerM L 1 ↦ X.1.1) hPQ0
        dsimp only [PQ, w₁M] at h1
        rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_zero, sub_eq_zero] at h1
        rwa [← hh'_eq]
      · have h2 := congrArg (fun X : HPerM L 2 × HPerM L 1 ↦ X.2.1) hPQ0
        dsimp only [PQ, w₂M] at h2
        rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_zero,
          sub_eq_zero] at h2
        rwa [← hh''_eq]
    have hker := (hcoer.2.1 (η, ζ)).2 hηζ_span
    rw [hcalc.2.2.2.2.2] at hker
    have hsnd := congrArg (fun X : L2PerM L × L2PerM L ↦ X.2.1) hker
    simp only [coe_toLowerHPerM, Submodule.coe_zero] at hsnd
    have hnorm0 : ‖PeriodicSobolev.toL2 h'.1‖ ^ 2 = 0 := by
      have := congrArg PeriodicSobolev.toL2 hsnd
      rw [PeriodicSobolev.toL2_toLower, map_zero] at this
      rw [this, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    have hf1 : 0 < ‖PeriodicSobolev.toL2 w₁M.1‖ ^ 2 := by
      have h1 := (l2Inner_lameOpL1_lameFun0_neg L hk_mem.1 hk_mem.2).2.1
      rw [PeriodicSobolev.toL2_toLower, ← dxCLM_snoidalWaveHPer_three_eq_lameFun1HPer2 hk_mem,
        ← hh'_eq] at h1
      exact h1
    change ‖PeriodicSobolev.toL2 h'.1‖ ^ 2 > 0 at hf1
    linarith
  have hker_w : constrainedOpLPi L c hCont (w₁M, w₂M) = (0, 0) :=
    (hcoer.2.1 (w₁M, w₂M)).2 ⟨1,
      by simp only [w₁M, one_smul, hh'_eq],
      by simp only [w₂M, Submodule.coe_smul, one_smul, hh''_eq]⟩
  have h_quad_eq : l2Inner L (constrainedOpLPi L c hCont (η, ζ)).1.1
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) +
      l2Inner L (constrainedOpLPi L c hCont (η, ζ)).2.1
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) ζ.1) =
      l2Inner L (constrainedOpLPi L c hCont PQ).1.1
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) PQ.1.1) +
      l2Inner L (constrainedOpLPi L c hCont PQ).2.1
        (PeriodicSobolev.toLower (by omega : 0 ≤ 1) PQ.2.1) := by
    have hsplit1 : η.1 = PQ.1.1 + b₀ • w₁M.1 := by
      dsimp only [PQ]; rw [Submodule.coe_sub, Submodule.coe_smul]; abel
    have hsplit2 : ζ.1 = PQ.2.1 + b₀ • w₂M.1 := by
      dsimp only [PQ]; rw [Submodule.coe_sub, Submodule.coe_smul]; abel
    have hw_orth : l2Inner L (constrainedOpLPi L c hCont PQ).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w₁M.1) +
        l2Inner L (constrainedOpLPi L c hCont PQ).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂M.1) = 0 := by
      have hlpi : l2Inner L (lameOpLPi L c hCont PQ).1.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w₁M.1) +
          l2Inner L (lameOpLPi L c hCont PQ).2.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂M.1) =
          l2Inner L (lameOpL L c hCont (PQ.1.1, PQ.2.1)).1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w₁M.1) +
          l2Inner L (lameOpL L c hCont (PQ.1.1, PQ.2.1)).2
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂M.1) :=
        l2Inner_lameOpLPi_eq_lameOpL c hCont PQ (w₁M, w₂M)
      have hkw_L := (ker_lameOpL_eq_span hk_mem.1 hk_mem.2 hω_lame (w₁M.1, w₂M.1)).2 ⟨1, by
        simp only [w₁M, w₂M, Submodule.coe_smul, one_smul, hh'_eq, hh''_eq,
          dxCLM_snoidalWaveHPer_three_eq_lameFun1HPer2 hk_mem, lameFun1DerivHPer1_def]⟩
      rw [constrainedOpLPi_eq_lameOpLPi, hlpi,
        l2Inner_lameOpL_symm L c hCont (PQ.1.1, PQ.2.1) (w₁M.1, w₂M.1)]
      dsimp only [hCont]
      rw [snoidalWaveCont_eq_snoidalWaveCMap L k hk_mem, hkw_L]
      simp [l2Inner_def]
    have hw2 : l2Inner L (constrainedOpLPi L c hCont (η, ζ)).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w₁M.1) +
        l2Inner L (constrainedOpLPi L c hCont (η, ζ)).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) w₂M.1) = 0 := by
      rw [hcalc.2.2.2.2.2]
      dsimp only [w₁M, w₂M]
      simp only [Submodule.coe_smul, coe_toLowerHPerM, l2Inner_def, map_smul,
        real_inner_smul_left, real_inner_smul_right, PeriodicSobolev.toL2_toLower]
      change (-c) * ⟪PeriodicSobolev.toL2 h''.1, PeriodicSobolev.toL2 h'.1⟫_ℝ +
          c * ⟪PeriodicSobolev.toL2 h'.1, PeriodicSobolev.toL2 h''.1⟫_ℝ = 0
      rw [real_inner_comm (PeriodicSobolev.toL2 h''.1) (PeriodicSobolev.toL2 h'.1)]; ring
    have hη_split : l2Inner L (constrainedOpLPi L c hCont (η, ζ)).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) +
        l2Inner L (constrainedOpLPi L c hCont (η, ζ)).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) ζ.1) =
        l2Inner L (constrainedOpLPi L c hCont (η, ζ)).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) PQ.1.1) +
        l2Inner L (constrainedOpLPi L c hCont (η, ζ)).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) PQ.2.1) := by
      simp only [hsplit1, hsplit2, l2Inner_def, map_add, map_smul, inner_add_right,
        inner_smul_right]
      simp only [← l2Inner_def]
      linear_combination b₀ * hw2
    have hlhs_expand : l2Inner L (constrainedOpLPi L c hCont PQ).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) +
        l2Inner L (constrainedOpLPi L c hCont PQ).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) ζ.1) =
        l2Inner L (constrainedOpLPi L c hCont PQ).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) PQ.1.1) +
        l2Inner L (constrainedOpLPi L c hCont PQ).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) PQ.2.1) := by
      simp only [hsplit1, hsplit2, l2Inner_def, map_add, map_smul, inner_add_right,
        inner_smul_right]
      simp only [← l2Inner_def]
      linear_combination b₀ * hw_orth
    calc
      l2Inner L (constrainedOpLPi L c hCont (η, ζ)).1.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) +
        l2Inner L (constrainedOpLPi L c hCont (η, ζ)).2.1
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) ζ.1)
        = l2Inner L (constrainedOpLPi L c hCont (η, ζ)).1.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) PQ.1.1) +
          l2Inner L (constrainedOpLPi L c hCont (η, ζ)).2.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) PQ.2.1) := hη_split
      _ = l2Inner L (lameOpL L c hCont (η.1, ζ.1)).1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) PQ.1.1) +
          l2Inner L (lameOpL L c hCont (η.1, ζ.1)).2
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) PQ.2.1) := by
          rw [constrainedOpLPi_eq_lameOpLPi, (lameOpLPi_apply c hCont (η, ζ)).1,
            (lameOpLPi_apply c hCont (η, ζ)).2, l2Inner_periodicFluctProj_left]
          rw [PeriodicSobolev.toL2_toLower]
          exact (mem_periodicZeroMeanSubspace_iff PQ.1.1).1 PQ.1.2
      _ = l2Inner L (lameOpL L c hCont (PQ.1.1, PQ.2.1)).1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) +
          l2Inner L (lameOpL L c hCont (PQ.1.1, PQ.2.1)).2
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) ζ.1) := by
          have hs := l2Inner_lameOpL_symm L c hCont (η.1, ζ.1) (PQ.1.1, PQ.2.1)
          simp only [l2Inner_def] at hs ⊢
          exact hs.trans (congrArg₂ (· + ·) (real_inner_comm _ _) (real_inner_comm _ _))
      _ = l2Inner L (constrainedOpLPi L c hCont PQ).1.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) η.1) +
          l2Inner L (constrainedOpLPi L c hCont PQ).2.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) ζ.1) := by
          rw [constrainedOpLPi_eq_lameOpLPi, (lameOpLPi_apply c hCont PQ).1,
            (lameOpLPi_apply c hCont PQ).2, l2Inner_periodicFluctProj_left]
          rw [PeriodicSobolev.toL2_toLower]; exact (mem_periodicZeroMeanSubspace_iff η.1).1 η.2
      _ = l2Inner L (constrainedOpLPi L c hCont PQ).1.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) PQ.1.1) +
          l2Inner L (constrainedOpLPi L c hCont PQ).2.1
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1) PQ.2.1) := hlhs_expand
  have hpos := lt_of_lt_of_le (mul_pos hC₂ hPQ_ne0) (hc₂ PQ hPQ_orth)
  rw [← h_quad_eq, ← hpair_eq] at hpos
  linarith

end ActionDerivative

end Papers.arxiv_2506_05547
