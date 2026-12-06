module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Pascal Sedlmeier,
   "Stability of N-front and N-back solutions in the Barkley model", arXiv:2502.08349,
   https://arxiv.org/abs/2502.08349. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08349.FastFrontBack

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Parameter and Slow-Variable Melnikov Integrals for the Barkley Singular Loop

This module formalizes in Lean with standard axioms the parameter and slow-variable Melnikov
integrals, improper Lebesgue integrability over $\mathbb{R}$, integration-by-parts identities,
$2 \times 2$ Melnikov Jacobian determinant positivity, and twist/inclination sign regimes for
Christian Kuehn and Pascal Sedlmeier, *"Stability of $N$-front and $N$-back solutions in the
Barkley model"*, `arXiv:2502.08349`:

1. **Parameter Melnikov integrals and two-sided exponential integrability**:
   `barkleyMelnikovAF`, `barkleyMelnikovAB`, `barkleyMelnikovBF`, `barkleyMelnikovBB`,
   `barkleyMelnikovDet`, and `barkleyMhat`, together with Lebesgue integrability on $\mathbb{R}$ and
   strict negativity $a_f(r) < 0$, $a_b(r) < 0$ for all $r > 2/3$.
2. **Integration by parts and universal Melnikov determinant positivity**:
   $b_f(r) = -\frac{\mu_0(r) + 2}{2 D_0(r)} a_f(r) > 0$,
   $b_b(r) = -\frac{\mu_0(r) + u_b(r)}{2 D_0(r)} a_b(r)$,
   $\det \begin{pmatrix} a_f(r) & b_f(r) \\ a_b(r) & b_b(r) \end{pmatrix} =
   \frac{2 - u_b(r)}{2 D_0(r)} a_f(r) a_b(r) > 0$, and
   $\widehat{M}(r) = \frac{2 - u_b(r)}{2 D_0(r)} > 0$ analytically for every $r > 2/3$.
3. **Bridge to `PaperLib.Dynamics.fastMelnikovDir`, `PaperLib.Dynamics.fastMelnikovDet`, and
   `PaperLib.Dynamics.fastMelnikovU`**: exact agreement of the Barkley Melnikov integrals with
   the planar Abel–Melnikov functionals of `PaperLib.Dynamics.Flow.TwistedHeteroclinic.Melnikov`,
   universal negativity of the back slow-coupling Melnikov integral $\partial_u Q_b < 0$ for all
   $r > 2/3$, exact algebraic closed form
   $\partial_u Q_f = \bigl(1 - \frac{3}{2\sqrt{2 r / D_0(r)}}\bigr) a_f(r)$ via higher-moment
   integration by parts, exact sign characterization $\partial_u Q_f > 0 \iff 8 r < 9 D_0(r)$,
   explicit double-twisted interval $(2/3, 253/350)$ (including $r = 7/10$), and single-twisted
   large-$r$ regime $(2, +\infty)$.

## Main declarations

* `Papers.arxiv_2502_08349.barkleyMelnikovAF`, `Papers.arxiv_2502_08349.barkleyMelnikovAB`,
  `Papers.arxiv_2502_08349.barkleyMelnikovBF`, `Papers.arxiv_2502_08349.barkleyMelnikovBB`,
  `Papers.arxiv_2502_08349.barkleyMelnikovDet`, `Papers.arxiv_2502_08349.barkleyMhat`,
  `Papers.arxiv_2502_08349.barkleyMtildeF`.
* `Papers.arxiv_2502_08349.barkleyMelnikovAF_neg`,
  `Papers.arxiv_2502_08349.barkleyMelnikovAB_neg`,
  `Papers.arxiv_2502_08349.barkleyMelnikovBF_eq`,
  `Papers.arxiv_2502_08349.barkleyMelnikovBB_eq`,
  `Papers.arxiv_2502_08349.barkleyMelnikovDet_eq`,
  `Papers.arxiv_2502_08349.barkleyMelnikovDet_pos`,
  `Papers.arxiv_2502_08349.barkleyMhat_pos`.
* `Papers.arxiv_2502_08349.fastMelnikovMu_barkleyQfProfile_eq`,
  `Papers.arxiv_2502_08349.fastMelnikovMu_barkleyQbProfile_eq`,
  `Papers.arxiv_2502_08349.fastMelnikovD_barkleyQfProfile_eq`,
  `Papers.arxiv_2502_08349.fastMelnikovD_barkleyQbProfile_eq`,
  `Papers.arxiv_2502_08349.fastMelnikovDet_barkley_eq`,
  `Papers.arxiv_2502_08349.fastMelnikovU_barkleyQbProfile_neg`,
  `Papers.arxiv_2502_08349.fastMelnikovU_barkleyQfProfile_eq`,
  `Papers.arxiv_2502_08349.fastMelnikovU_barkleyQfProfile_pos_iff`,
  `Papers.arxiv_2502_08349.fastMelnikovU_barkleyQfProfile_pos_of_lt`,
  `Papers.arxiv_2502_08349.fastMelnikovU_barkleyQfProfile_neg_of_gt_two`.

## Source correspondence

* Section 3.1 `(R8)`–`(R11)`, Section 3.4 Lemma 3.3 (`\label{hatM}`) & Theorem 3.4
  (`\label{Mhatinftynon0}`), and Section 3.6 Theorem 3.10 (`\label{linind}`):
  `barkleyMelnikovAF`, `barkleyMelnikovAB`, `barkleyMelnikovBF`, `barkleyMelnikovBB`,
  `barkleyMelnikovDet`, `barkleyMhat`, `barkleyMelnikovBF_eq`, `barkleyMelnikovBB_eq`,
  `barkleyMelnikovDet_eq`, `barkleyMelnikovDet_pos`, `barkleyMhat_pos`,
  `fastMelnikovDet_barkley_ne_zero`.
* Section 3.5 Theorem 3.5 (`\label{thmint}`), Lemma 3.8 (`\label{Lemma Melnnonvan}`), and Section
  3.6 Theorem 3.11 (`\eqref{cond}`): `barkleyMtildeF`, `fastMelnikovU_barkleyQbProfile_neg`,
  `fastMelnikovU_barkleyQfProfile_eq`, `fastMelnikovU_barkleyQfProfile_pos_iff`,
  `fastMelnikovU_barkleyQfProfile_pos_of_lt`, `fastMelnikovU_barkleyQfProfile_neg_of_gt_two`,
  `barkleyMu0_add_barkleyUb_pos_of_lt`, `tendsto_barkleyPsiBLiteral3D_atTop_of_lt`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_08349

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Definitions of Barkley Parameter Melnikov Integrals -/

/-- Front $\mu$-Melnikov integral
$a_f(r) = -\frac{1}{D_0(r)} \int_{\mathbb{R}} \exp\bigl(-\frac{\mu_0(r) + 2}{D_0(r)} \xi\bigr)
s_f(\xi; r, D_0(r))^2 \, \mathrm{d}\xi$. -/
noncomputable def barkleyMelnikovAF (r : ℝ) : ℝ :=
  -(1 / barkleyD0 r) * ∫ ξ : ℝ,
    Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
      barkleySfProfile r (barkleyD0 r) ξ ^ 2

theorem barkleyMelnikovAF_def (r : ℝ) :
    barkleyMelnikovAF r =
      -(1 / barkleyD0 r) * ∫ ξ : ℝ,
        Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
          barkleySfProfile r (barkleyD0 r) ξ ^ 2 := rfl

/-- Back $\mu$-Melnikov integral
$a_b(r) = -\frac{1}{D_0(r)} \int_{\mathbb{R}} \exp\bigl(-\frac{\mu_0(r) + u_b(r)}{D_0(r)} \xi\bigr)
s_b(\xi; r, D_0(r))^2 \, \mathrm{d}\xi$. -/
noncomputable def barkleyMelnikovAB (r : ℝ) : ℝ :=
  -(1 / barkleyD0 r) * ∫ ξ : ℝ,
    Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
      barkleySbProfile r (barkleyD0 r) ξ ^ 2

theorem barkleyMelnikovAB_def (r : ℝ) :
    barkleyMelnikovAB r =
      -(1 / barkleyD0 r) * ∫ ξ : ℝ,
        Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
          barkleySbProfile r (barkleyD0 r) ξ ^ 2 := rfl

/-- Front $D$-Melnikov integral
$b_f(r) = \frac{1}{D_0(r)} \int_{\mathbb{R}} \exp\bigl(-\frac{\mu_0(r) + 2}{D_0(r)} \xi\bigr)
s_f(\xi; r, D_0(r)) \dot{s}_f(\xi; r, D_0(r)) \, \mathrm{d}\xi$. -/
noncomputable def barkleyMelnikovBF (r : ℝ) : ℝ :=
  (1 / barkleyD0 r) * ∫ ξ : ℝ,
    Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
      barkleySfProfile r (barkleyD0 r) ξ * deriv (barkleySfProfile r (barkleyD0 r)) ξ

theorem barkleyMelnikovBF_def (r : ℝ) :
    barkleyMelnikovBF r =
      (1 / barkleyD0 r) * ∫ ξ : ℝ,
        Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
          barkleySfProfile r (barkleyD0 r) ξ * deriv (barkleySfProfile r (barkleyD0 r)) ξ := rfl

/-- Back $D$-Melnikov integral
$b_b(r) = \frac{1}{D_0(r)} \int_{\mathbb{R}} \exp\bigl(-\frac{\mu_0(r) + u_b(r)}{D_0(r)} \xi\bigr)
s_b(\xi; r, D_0(r)) \dot{s}_b(\xi; r, D_0(r)) \, \mathrm{d}\xi$. -/
noncomputable def barkleyMelnikovBB (r : ℝ) : ℝ :=
  (1 / barkleyD0 r) * ∫ ξ : ℝ,
    Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
      barkleySbProfile r (barkleyD0 r) ξ * deriv (barkleySbProfile r (barkleyD0 r)) ξ

theorem barkleyMelnikovBB_def (r : ℝ) :
    barkleyMelnikovBB r =
      (1 / barkleyD0 r) * ∫ ξ : ℝ,
        Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
          barkleySbProfile r (barkleyD0 r) ξ * deriv (barkleySbProfile r (barkleyD0 r)) ξ := rfl

/-- Two-by-two parameter Melnikov determinant
$\det \begin{pmatrix} a_f(r) & b_f(r) \\ a_b(r) & b_b(r) \end{pmatrix} =
a_f(r) b_b(r) - b_f(r) a_b(r)$. -/
noncomputable def barkleyMelnikovDet (r : ℝ) : ℝ :=
  barkleyMelnikovAF r * barkleyMelnikovBB r - barkleyMelnikovBF r * barkleyMelnikovAB r

theorem barkleyMelnikovDet_def (r : ℝ) :
    barkleyMelnikovDet r =
      barkleyMelnikovAF r * barkleyMelnikovBB r - barkleyMelnikovBF r * barkleyMelnikovAB r := rfl

/-- Normalized Melnikov slope difference
$\widehat{M}(r) = \frac{b_b(r)}{a_b(r)} - \frac{b_f(r)}{a_f(r)}$. -/
noncomputable def barkleyMhat (r : ℝ) : ℝ :=
  barkleyMelnikovBB r / barkleyMelnikovAB r - barkleyMelnikovBF r / barkleyMelnikovAF r

theorem barkleyMhat_def (r : ℝ) :
    barkleyMhat r =
      barkleyMelnikovBB r / barkleyMelnikovAB r - barkleyMelnikovBF r / barkleyMelnikovAF r := rfl

/-- Normalized front slow-coupling Melnikov function
$\widetilde{M}_f(r) = \frac{D_0(r)}{q_{f,+}(r)^2}
M_{\Phi_r}^u(2, D_0(r), \mu_0(r), q_f(\cdot; r, D_0(r)))$. -/
noncomputable def barkleyMtildeF (r : ℝ) : ℝ :=
  (barkleyD0 r / barkleyQfPlus r ^ 2) *
    PaperLib.Dynamics.fastMelnikovU
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (barkleyQfProfile r (barkleyD0 r))

theorem barkleyMtildeF_def (r : ℝ) :
    barkleyMtildeF r =
      (barkleyD0 r / barkleyQfPlus r ^ 2) *
        PaperLib.Dynamics.fastMelnikovU
          (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
          2 (barkleyD0 r, barkleyMu0 r) (barkleyQfProfile r (barkleyD0 r)) := rfl

/-! ### 2. Two-Sided Exponential Decay and Improper Integrability -/

private lemma integrable_and_tendsto_of_exp_bounds {g : ℝ → ℝ} {C aNeg aPos : ℝ}
    (hg : Continuous g) (haNeg : 0 < aNeg) (haPos : 0 < aPos)
    (hNeg : ∀ ξ ≤ 0, |g ξ| ≤ C * Real.exp (aNeg * ξ))
    (hPos : ∀ ξ > 0, |g ξ| ≤ C * Real.exp (-aPos * ξ)) :
    Integrable g ∧ Tendsto g atBot (𝓝 0) ∧ Tendsto g atTop (𝓝 0) := by
  have hiic : IntegrableOn g (Iic 0) := by
    refine ((integrableOn_exp_mul_Iic haNeg 0).const_mul C).mono' hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with ξ hξ
    rw [Real.norm_eq_abs]; exact hNeg ξ hξ
  have hioi : IntegrableOn g (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr haPos) 0).const_mul C).mono'
      hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    rw [Real.norm_eq_abs]
    simpa [neg_mul] using hPos ξ hξ
  have hint : Integrable g := by
    have hu := hiic.union hioi
    rwa [Set.Iic_union_Ioi, integrableOn_univ] at hu
  have ht_bot : Tendsto g atBot (𝓝 0) := by
    have hmaj : Tendsto (fun ξ : ℝ ↦ C * Real.exp (aNeg * ξ)) atBot (𝓝 0) := by
      have h := (tendsto_const_nhds (x := C)).mul
        (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot haNeg tendsto_id))
      rw [mul_zero] at h; exact h
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
    rw [Real.norm_eq_abs]; exact hNeg ξ hξ
  have ht_top : Tendsto g atTop (𝓝 0) := by
    have hmaj : Tendsto (fun ξ : ℝ ↦ C * Real.exp (-aPos * ξ)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := C)).mul
        (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr haPos) tendsto_id))
      rw [mul_zero] at h; exact h
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    rw [Real.norm_eq_abs]; exact hPos ξ hξ
  exact ⟨hint, ht_bot, ht_top⟩

private lemma barkleyPhi_le_exp (χ : ℝ) :
    barkleyPhi χ ≤ Real.exp ((Real.sqrt 2 / 2) * χ) := by
  have h := one_sub_barkleyPhi (-χ)
  rw [barkleyPhi_neg, sub_sub_cancel, show -(Real.sqrt 2 / 2) * -χ = (Real.sqrt 2 / 2) * χ by
    ring] at h
  rw [h]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (sub_lt_self 1 (barkleyPhi_pos χ)).le

private lemma one_sub_barkleyPhi_le_exp (χ : ℝ) :
    1 - barkleyPhi χ ≤ Real.exp (-(Real.sqrt 2 / 2) * χ) := by
  rw [one_sub_barkleyPhi]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (barkleyPhi_lt_one _).le

private lemma barkleyQfProfile_bounds {r D : ℝ} (hr : 2 / 3 < r) (ξ : ℝ) :
    0 < barkleyQfProfile r D ξ ∧
    barkleyQfProfile r D ξ < barkleyQfPlus r ∧
    barkleyQfProfile r D ξ ≤
      barkleyQfPlus r *
        Real.exp (((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D)) * barkleyQfPlus r * ξ) ∧
    barkleyQfPlus r - barkleyQfProfile r D ξ ≤
      barkleyQfPlus r *
        Real.exp (-(((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D)) * barkleyQfPlus r) * ξ) := by
  have hqf_pos : 0 < barkleyQfPlus r :=
    by linarith [(barkleyQbPlus_bounds hr).1, (barkleyQbPlus_bounds hr).2.1]
  set χ := barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [barkleyQfProfile_def]; exact mul_pos hqf_pos (barkleyPhi_pos χ)
  · rw [barkleyQfProfile_def]; exact mul_lt_of_lt_one_right hqf_pos (barkleyPhi_lt_one χ)
  · rw [barkleyQfProfile_def]
    refine le_trans (mul_le_mul_of_nonneg_left (barkleyPhi_le_exp χ) hqf_pos.le) ?_
    exact le_of_eq (by congr 2; dsimp [χ]; ring)
  · have hsub : barkleyQfPlus r - barkleyQfProfile r D ξ =
        barkleyQfPlus r * (1 - barkleyPhi χ) := by rw [barkleyQfProfile_def]; ring
    rw [hsub]
    refine le_trans (mul_le_mul_of_nonneg_left (one_sub_barkleyPhi_le_exp χ) hqf_pos.le) ?_
    exact le_of_eq (by congr 2; dsimp [χ]; ring)

private lemma barkleyQbProfile_bounds {r D : ℝ} (hr : 2 / 3 < r) (ξ : ℝ) :
    0 < barkleyQbProfile r D ξ ∧
    barkleyQbProfile r D ξ < barkleyQbPlus r ∧
    barkleyQbProfile r D ξ ≤
      barkleyQbPlus r *
        Real.exp (-(((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D)) * barkleyQbPlus r) * ξ) ∧
    barkleyQbPlus r - barkleyQbProfile r D ξ ≤
      barkleyQbPlus r *
        Real.exp (((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D)) * barkleyQbPlus r * ξ) := by
  have hqb_pos : 0 < barkleyQbPlus r := by linarith [(barkleyQbPlus_bounds hr).1]
  set χ := -barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [barkleyQbProfile_def]; exact mul_pos hqb_pos (barkleyPhi_pos χ)
  · rw [barkleyQbProfile_def]; exact mul_lt_of_lt_one_right hqb_pos (barkleyPhi_lt_one χ)
  · rw [barkleyQbProfile_def]
    refine le_trans (mul_le_mul_of_nonneg_left (barkleyPhi_le_exp χ) hqb_pos.le) ?_
    exact le_of_eq (by congr 2; dsimp [χ]; ring)
  · have hsub : barkleyQbPlus r - barkleyQbProfile r D ξ =
        barkleyQbPlus r * (1 - barkleyPhi χ) := by rw [barkleyQbProfile_def]; ring
    rw [hsub]
    refine le_trans (mul_le_mul_of_nonneg_left (one_sub_barkleyPhi_le_exp χ) hqb_pos.le) ?_
    exact le_of_eq (by congr 2; dsimp [χ]; ring)

private lemma barkley_damping_rates {r : ℝ} (hr : 2 / 3 < r) :
    0 < (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r) ∧
    (barkleyMu0 r + 2) / barkleyD0 r =
      (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r) *
        (barkleyQfPlus r - 2 * barkleyQfMinus r) ∧
    (barkleyMu0 r + barkleyUb r) / barkleyD0 r =
      -((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r)) *
        (barkleyQbPlus r - 2 * barkleyQbMinus r) ∧
    0 < (barkleyMu0 r + 2) / barkleyD0 r ∧
    (barkleyMu0 r + 2) / barkleyD0 r <
      (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r) * barkleyQfPlus r ∧
    -2 * ((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r)) * barkleyQbPlus r <
      (barkleyMu0 r + barkleyUb r) / barkleyD0 r ∧
    (barkleyMu0 r + barkleyUb r) / barkleyD0 r <
      (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r) * barkleyQbPlus r := by
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  have hα : 0 < α := by
    have : 0 < (r + 1 / 10) / D₀ := div_pos (by linarith) hD₀
    dsimp [α]; positivity
  have hm := barkleyMu0_matching_identities hr
  have hrad : (1 / 2) * Real.sqrt (2 * D₀ * (r + 1 / 10)) = D₀ * α := by
    have hr10 : 0 < r + 1 / 10 := by linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2) * Real.sqrt (2 * D₀ * (r + 1 / 10))),
      ← Real.sqrt_sq (by positivity : 0 ≤ D₀ * α)]
    congr 1
    have h1 := Real.sq_sqrt (by positivity : 0 ≤ 2 * D₀ * (r + 1 / 10))
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 := Real.sq_sqrt (div_nonneg hr10.le hD₀.le)
    dsimp [α]
    calc ((1 / 2) * Real.sqrt (2 * D₀ * (r + 1 / 10))) ^ 2
        = (1 / 4) * Real.sqrt (2 * D₀ * (r + 1 / 10)) ^ 2 := by ring
      _ = (D₀ ^ 2 / 4) * 2 * ((r + 1 / 10) / D₀) := by rw [h1]; field_simp [hD₀.ne']
      _ = (D₀ ^ 2 / 4) * Real.sqrt 2 ^ 2 * Real.sqrt ((r + 1 / 10) / D₀) ^ 2 := by rw [h2, h3]
      _ = (D₀ * (Real.sqrt 2 / 2 * Real.sqrt ((r + 1 / 10) / D₀))) ^ 2 := by ring
  have hγf : (barkleyMu0 r + 2) / D₀ = α * (barkleyQfPlus r - 2 * barkleyQfMinus r) := by
    have hm1 : 2 + barkleyMu0 r =
        (1 / 2) * Real.sqrt (2 * D₀ * (r + 1 / 10)) * (barkleyQfPlus r - 2 * barkleyQfMinus r) :=
      hm.1
    rw [hrad] at hm1
    have h1 : barkleyMu0 r + 2 = D₀ * (α * (barkleyQfPlus r - 2 * barkleyQfMinus r)) := by
      linarith
    rw [h1, mul_div_cancel_left₀ _ hD₀.ne']
  have hγb : (barkleyMu0 r + barkleyUb r) / D₀ =
      -α * (barkleyQbPlus r - 2 * barkleyQbMinus r) := by
    have hm2 : barkleyUb r + barkleyMu0 r =
        -(1 / 2) * Real.sqrt (2 * D₀ * (r + 1 / 10)) * (barkleyQbPlus r - 2 * barkleyQbMinus r) :=
      hm.2
    have hmul := congrArg (· * (barkleyQbPlus r - 2 * barkleyQbMinus r)) hrad
    have h1 : barkleyMu0 r + barkleyUb r =
        D₀ * (-α * (barkleyQbPlus r - 2 * barkleyQbMinus r)) := by linarith
    rw [h1, mul_div_cancel_left₀ _ hD₀.ne']
  have hSf_gt : 2 / 3 < Real.sqrt (r / (r + 1 / 10)) := by
    rw [show (2 / 3 : ℝ) = Real.sqrt (4 / 9) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hSf_lt : Real.sqrt (r / (r + 1 / 10)) < 1 := by
    calc Real.sqrt (r / (r + 1 / 10))
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith))
            (by rw [div_lt_one (by linarith)]; linarith)
      _ = 1 := Real.sqrt_one
  have hqf_diff : barkleyQfPlus r - 2 * barkleyQfMinus r =
      3 * Real.sqrt (r / (r + 1 / 10)) - 1 := by
    rw [barkleyQfPlus_def, barkleyQfMinus_def]; ring
  have hqf_minus_pos : 0 < barkleyQfMinus r := by rw [barkleyQfMinus_def]; linarith
  have hqb_bounds := barkleyQbPlus_bounds hr
  have hqb_sum : barkleyQbPlus r + barkleyQbMinus r = 2 := by
    rw [barkleyQbPlus_def, barkleyQbMinus_def]; ring
  refine ⟨hα, hγf, hγb, ?_, ?_, ?_, ?_⟩
  · rw [hγf, hqf_diff]; exact mul_pos hα (by linarith)
  · rw [hγf]; exact mul_lt_mul_of_pos_left (by linarith) hα
  · rw [hγb]; nlinarith [hqb_bounds.1, hqb_bounds.2.1, hqb_bounds.2.2]
  · rw [hγb]; nlinarith [hqb_bounds.1, hqb_bounds.2.1, hqb_bounds.2.2]

private lemma front_sq_integrable_and_tendsto {r : ℝ} (hr : 2 / 3 < r) :
    Integrable (fun ξ ↦
      Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleySfProfile r (barkleyD0 r) ξ ^ 2) ∧
    Tendsto (fun ξ ↦
      Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleySfProfile r (barkleyD0 r) ξ ^ 2) atBot (𝓝 0) ∧
    Tendsto (fun ξ ↦
      Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleySfProfile r (barkleyD0 r) ξ ^ 2) atTop (𝓝 0) := by
  obtain ⟨hα, _, _, hγf_pos, hγf_lt, _, _⟩ := barkley_damping_rates hr
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  set γf := (barkleyMu0 r + 2) / D₀
  have hqf_pos : 0 < barkleyQfPlus r :=
    by linarith [(barkleyQbPlus_bounds hr).1, (barkleyQbPlus_bounds hr).2.1]
  have hcont : Continuous (fun ξ ↦ Real.exp (-γf * ξ) * barkleySfProfile r D₀ ξ ^ 2) :=
    ((contDiff_const.mul contDiff_id).exp.mul
      ((contDiff_barkleySfProfile r D₀).pow 2)).continuous
  refine integrable_and_tendsto_of_exp_bounds (C := (α * barkleyQfPlus r ^ 2) ^ 2)
    (aNeg := 2 * α * barkleyQfPlus r - γf) (aPos := 2 * α * barkleyQfPlus r + γf)
    hcont (by linarith) (by nlinarith) (fun ξ _ ↦ ?_) (fun ξ _ ↦ ?_)
  · obtain ⟨hq0, hq1, hq_exp, _⟩ := barkleyQfProfile_bounds hr (D := D₀) ξ
    have hsf_le : barkleySfProfile r D₀ ξ ≤
        α * barkleyQfPlus r ^ 2 * Real.exp (α * barkleyQfPlus r * ξ) := by
      have hsf_eq : barkleySfProfile r D₀ ξ =
          α * barkleyQfProfile r D₀ ξ * (barkleyQfPlus r - barkleyQfProfile r D₀ ξ) :=
        barkleySfProfile_eq_logistic r D₀ ξ
      rw [hsf_eq]
      have hsub : barkleyQfPlus r - barkleyQfProfile r D₀ ξ ≤ barkleyQfPlus r := by linarith
      calc α * barkleyQfProfile r D₀ ξ * (barkleyQfPlus r - barkleyQfProfile r D₀ ξ)
          ≤ α * (barkleyQfPlus r * Real.exp (α * barkleyQfPlus r * ξ)) * barkleyQfPlus r := by
            gcongr
        _ = α * barkleyQfPlus r ^ 2 * Real.exp (α * barkleyQfPlus r * ξ) := by ring
    have hsf_nn : 0 ≤ barkleySfProfile r D₀ ξ := (deriv_barkleyQfProfile_pos hr hD₀ ξ).le
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    calc Real.exp (-γf * ξ) * barkleySfProfile r D₀ ξ ^ 2
        ≤ Real.exp (-γf * ξ) *
            (α * barkleyQfPlus r ^ 2 * Real.exp (α * barkleyQfPlus r * ξ)) ^ 2 := by gcongr
      _ = (α * barkleyQfPlus r ^ 2) ^ 2 *
            (Real.exp (-γf * ξ) * (Real.exp (α * barkleyQfPlus r * ξ) *
              Real.exp (α * barkleyQfPlus r * ξ))) := by ring
      _ = (α * barkleyQfPlus r ^ 2) ^ 2 *
            Real.exp ((2 * α * barkleyQfPlus r - γf) * ξ) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  · obtain ⟨hq0, hq1, _, hsub_exp⟩ := barkleyQfProfile_bounds hr (D := D₀) ξ
    have hsf_le : barkleySfProfile r D₀ ξ ≤
        α * barkleyQfPlus r ^ 2 * Real.exp (-(α * barkleyQfPlus r) * ξ) := by
      have hsf_eq : barkleySfProfile r D₀ ξ =
          α * barkleyQfProfile r D₀ ξ * (barkleyQfPlus r - barkleyQfProfile r D₀ ξ) :=
        barkleySfProfile_eq_logistic r D₀ ξ
      rw [hsf_eq]
      calc α * barkleyQfProfile r D₀ ξ * (barkleyQfPlus r - barkleyQfProfile r D₀ ξ)
          ≤ α * barkleyQfPlus r * (barkleyQfPlus r * Real.exp (-(α * barkleyQfPlus r) * ξ)) := by
            gcongr
        _ = α * barkleyQfPlus r ^ 2 * Real.exp (-(α * barkleyQfPlus r) * ξ) := by ring
    have hsf_nn : 0 ≤ barkleySfProfile r D₀ ξ := (deriv_barkleyQfProfile_pos hr hD₀ ξ).le
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    calc Real.exp (-γf * ξ) * barkleySfProfile r D₀ ξ ^ 2
        ≤ Real.exp (-γf * ξ) *
            (α * barkleyQfPlus r ^ 2 * Real.exp (-(α * barkleyQfPlus r) * ξ)) ^ 2 := by gcongr
      _ = (α * barkleyQfPlus r ^ 2) ^ 2 *
            (Real.exp (-γf * ξ) * (Real.exp (-(α * barkleyQfPlus r) * ξ) *
              Real.exp (-(α * barkleyQfPlus r) * ξ))) := by ring
      _ = (α * barkleyQfPlus r ^ 2) ^ 2 *
            Real.exp (-(2 * α * barkleyQfPlus r + γf) * ξ) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

private lemma back_sq_integrable_and_tendsto {r : ℝ} (hr : 2 / 3 < r) :
    Integrable (fun ξ ↦
      Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
        barkleySbProfile r (barkleyD0 r) ξ ^ 2) ∧
    Tendsto (fun ξ ↦
      Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
        barkleySbProfile r (barkleyD0 r) ξ ^ 2) atBot (𝓝 0) ∧
    Tendsto (fun ξ ↦
      Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
        barkleySbProfile r (barkleyD0 r) ξ ^ 2) atTop (𝓝 0) := by
  obtain ⟨hα, _, _, _, _, hγb_gt, hγb_lt⟩ := barkley_damping_rates hr
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  set γb := (barkleyMu0 r + barkleyUb r) / D₀
  have hqb_pos : 0 < barkleyQbPlus r := by linarith [(barkleyQbPlus_bounds hr).1]
  have hcont : Continuous (fun ξ ↦ Real.exp (-γb * ξ) * barkleySbProfile r D₀ ξ ^ 2) :=
    ((contDiff_const.mul contDiff_id).exp.mul
      ((contDiff_barkleySbProfile r D₀).pow 2)).continuous
  refine integrable_and_tendsto_of_exp_bounds (C := (α * barkleyQbPlus r ^ 2) ^ 2)
    (aNeg := 2 * α * barkleyQbPlus r - γb) (aPos := 2 * α * barkleyQbPlus r + γb)
    hcont (by linarith) (by linarith) (fun ξ _ ↦ ?_) (fun ξ _ ↦ ?_)
  · obtain ⟨hq0, hq1, _, hsub_exp⟩ := barkleyQbProfile_bounds hr (D := D₀) ξ
    have hsb_le : -barkleySbProfile r D₀ ξ ≤
        α * barkleyQbPlus r ^ 2 * Real.exp (α * barkleyQbPlus r * ξ) := by
      have hlog : -barkleySbProfile r D₀ ξ =
          α * barkleyQbProfile r D₀ ξ * (barkleyQbPlus r - barkleyQbProfile r D₀ ξ) := by
        rw [barkleySbProfile_eq_logistic]; dsimp [α]; ring
      rw [hlog]
      calc α * barkleyQbProfile r D₀ ξ * (barkleyQbPlus r - barkleyQbProfile r D₀ ξ)
          ≤ α * barkleyQbPlus r *
              (barkleyQbPlus r * Real.exp (α * barkleyQbPlus r * ξ)) := by gcongr
        _ = α * barkleyQbPlus r ^ 2 * Real.exp (α * barkleyQbPlus r * ξ) := by ring
    have hsb_nn : 0 ≤ -barkleySbProfile r D₀ ξ :=
      neg_nonneg.mpr (deriv_barkleyQbProfile_neg hr hD₀ ξ).le
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), ← neg_sq]
    calc Real.exp (-γb * ξ) * (-barkleySbProfile r D₀ ξ) ^ 2
        ≤ Real.exp (-γb * ξ) *
            (α * barkleyQbPlus r ^ 2 * Real.exp (α * barkleyQbPlus r * ξ)) ^ 2 := by gcongr
      _ = (α * barkleyQbPlus r ^ 2) ^ 2 *
            (Real.exp (-γb * ξ) * (Real.exp (α * barkleyQbPlus r * ξ) *
              Real.exp (α * barkleyQbPlus r * ξ))) := by ring
      _ = (α * barkleyQbPlus r ^ 2) ^ 2 *
            Real.exp ((2 * α * barkleyQbPlus r - γb) * ξ) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  · obtain ⟨hq0, hq1, hq_exp, _⟩ := barkleyQbProfile_bounds hr (D := D₀) ξ
    have hsb_le : -barkleySbProfile r D₀ ξ ≤
        α * barkleyQbPlus r ^ 2 * Real.exp (-(α * barkleyQbPlus r) * ξ) := by
      have hlog : -barkleySbProfile r D₀ ξ =
          α * barkleyQbProfile r D₀ ξ * (barkleyQbPlus r - barkleyQbProfile r D₀ ξ) := by
        rw [barkleySbProfile_eq_logistic]; dsimp [α]; ring
      have hsub : barkleyQbPlus r - barkleyQbProfile r D₀ ξ ≤ barkleyQbPlus r := by linarith
      rw [hlog]
      calc α * barkleyQbProfile r D₀ ξ * (barkleyQbPlus r - barkleyQbProfile r D₀ ξ)
          ≤ α * (barkleyQbPlus r * Real.exp (-(α * barkleyQbPlus r) * ξ)) *
              barkleyQbPlus r := by gcongr
        _ = α * barkleyQbPlus r ^ 2 * Real.exp (-(α * barkleyQbPlus r) * ξ) := by ring
    have hsb_nn : 0 ≤ -barkleySbProfile r D₀ ξ :=
      neg_nonneg.mpr (deriv_barkleyQbProfile_neg hr hD₀ ξ).le
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), ← neg_sq]
    calc Real.exp (-γb * ξ) * (-barkleySbProfile r D₀ ξ) ^ 2
        ≤ Real.exp (-γb * ξ) *
            (α * barkleyQbPlus r ^ 2 * Real.exp (-(α * barkleyQbPlus r) * ξ)) ^ 2 := by gcongr
      _ = (α * barkleyQbPlus r ^ 2) ^ 2 *
            (Real.exp (-γb * ξ) * (Real.exp (-(α * barkleyQbPlus r) * ξ) *
              Real.exp (-(α * barkleyQbPlus r) * ξ))) := by ring
      _ = (α * barkleyQbPlus r ^ 2) ^ 2 *
            Real.exp (-(2 * α * barkleyQbPlus r + γb) * ξ) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- For every $r > 2/3$, the integrand of `barkleyMelnikovAF r` is Lebesgue integrable on
$\mathbb{R}$. -/
theorem integrable_barkleyMelnikovAF_integrand {r : ℝ} (hr : 2 / 3 < r) :
    Integrable (fun ξ : ℝ ↦
      Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleySfProfile r (barkleyD0 r) ξ ^ 2) :=
  (front_sq_integrable_and_tendsto hr).1

/-- For every $r > 2/3$, the integrand of `barkleyMelnikovAB r` is Lebesgue integrable on
$\mathbb{R}$. -/
theorem integrable_barkleyMelnikovAB_integrand {r : ℝ} (hr : 2 / 3 < r) :
    Integrable (fun ξ : ℝ ↦
      Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
        barkleySbProfile r (barkleyD0 r) ξ ^ 2) :=
  (back_sq_integrable_and_tendsto hr).1

/-- For every $r > 2/3$, the integrand of `barkleyMelnikovBF r` is Lebesgue integrable on
$\mathbb{R}$. -/
theorem integrable_barkleyMelnikovBF_integrand {r : ℝ} (hr : 2 / 3 < r) :
    Integrable (fun ξ : ℝ ↦
      Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleySfProfile r (barkleyD0 r) ξ * deriv (barkleySfProfile r (barkleyD0 r)) ξ) := by
  obtain ⟨hα, _, _, _, _, _, _⟩ := barkley_damping_rates hr
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  have hcont : Continuous (fun ξ : ℝ ↦
      Real.exp (-((barkleyMu0 r + 2) / D₀) * ξ) *
        barkleySfProfile r D₀ ξ * deriv (barkleySfProfile r D₀) ξ) :=
    (((contDiff_const.mul contDiff_id).exp.mul (contDiff_barkleySfProfile r D₀)).mul
      (contDiff_barkleySfProfile r D₀).deriv').continuous
  refine ((integrable_barkleyMelnikovAF_integrand hr).const_mul (α * barkleyQfPlus r)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  obtain ⟨hq0, hq1, _, _⟩ := barkleyQfProfile_bounds hr (D := D₀) ξ
  have hsf_pos : 0 < barkleySfProfile r D₀ ξ := deriv_barkleyQfProfile_pos hr hD₀ ξ
  have habs_poly : |barkleyQfPlus r - 2 * barkleyQfProfile r D₀ ξ| ≤ barkleyQfPlus r :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, deriv_barkleySfProfile_eq_poly]
  have heq : Real.exp (-((barkleyMu0 r + 2) / D₀) * ξ) * barkleySfProfile r D₀ ξ *
      (Real.sqrt 2 / 2 * Real.sqrt ((r + 1 / 10) / D₀) * barkleySfProfile r D₀ ξ *
        (barkleyQfPlus r - 2 * barkleyQfProfile r D₀ ξ)) =
      (α * (Real.exp (-((barkleyMu0 r + 2) / D₀) * ξ) * barkleySfProfile r D₀ ξ ^ 2)) *
        (barkleyQfPlus r - 2 * barkleyQfProfile r D₀ ξ) := by dsimp [α]; ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  calc α * (Real.exp (-((barkleyMu0 r + 2) / D₀) * ξ) * barkleySfProfile r D₀ ξ ^ 2) *
        |barkleyQfPlus r - 2 * barkleyQfProfile r D₀ ξ|
      ≤ α * (Real.exp (-((barkleyMu0 r + 2) / D₀) * ξ) * barkleySfProfile r D₀ ξ ^ 2) *
          barkleyQfPlus r := by gcongr
    _ = α * barkleyQfPlus r *
          (Real.exp (-((barkleyMu0 r + 2) / D₀) * ξ) * barkleySfProfile r D₀ ξ ^ 2) := by ring

/-- For every $r > 2/3$, the integrand of `barkleyMelnikovBB r` is Lebesgue integrable on
$\mathbb{R}$. -/
theorem integrable_barkleyMelnikovBB_integrand {r : ℝ} (hr : 2 / 3 < r) :
    Integrable (fun ξ : ℝ ↦
      Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
        barkleySbProfile r (barkleyD0 r) ξ * deriv (barkleySbProfile r (barkleyD0 r)) ξ) := by
  obtain ⟨hα, _, _, _, _, _, _⟩ := barkley_damping_rates hr
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  have hcont : Continuous (fun ξ : ℝ ↦
      Real.exp (-((barkleyMu0 r + barkleyUb r) / D₀) * ξ) *
        barkleySbProfile r D₀ ξ * deriv (barkleySbProfile r D₀) ξ) :=
    (((contDiff_const.mul contDiff_id).exp.mul (contDiff_barkleySbProfile r D₀)).mul
      (contDiff_barkleySbProfile r D₀).deriv').continuous
  refine ((integrable_barkleyMelnikovAB_integrand hr).const_mul (α * barkleyQbPlus r)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  obtain ⟨hq0, hq1, _, _⟩ := barkleyQbProfile_bounds hr (D := D₀) ξ
  have habs_poly : |barkleyQbPlus r - 2 * barkleyQbProfile r D₀ ξ| ≤ barkleyQbPlus r :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, deriv_barkleySbProfile_eq_poly]
  have heq : Real.exp (-((barkleyMu0 r + barkleyUb r) / D₀) * ξ) * barkleySbProfile r D₀ ξ *
      (-(Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀) * barkleySbProfile r D₀ ξ *
        (barkleyQbPlus r - 2 * barkleyQbProfile r D₀ ξ)) =
      -(α * (Real.exp (-((barkleyMu0 r + barkleyUb r) / D₀) * ξ) *
          barkleySbProfile r D₀ ξ ^ 2) *
        (barkleyQbPlus r - 2 * barkleyQbProfile r D₀ ξ)) := by dsimp [α]; ring
  rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  calc α * (Real.exp (-((barkleyMu0 r + barkleyUb r) / D₀) * ξ) * barkleySbProfile r D₀ ξ ^ 2) *
        |barkleyQbPlus r - 2 * barkleyQbProfile r D₀ ξ|
      ≤ α * (Real.exp (-((barkleyMu0 r + barkleyUb r) / D₀) * ξ) * barkleySbProfile r D₀ ξ ^ 2) *
          barkleyQbPlus r := by gcongr
    _ = α * barkleyQbPlus r *
          (Real.exp (-((barkleyMu0 r + barkleyUb r) / D₀) * ξ) *
            barkleySbProfile r D₀ ξ ^ 2) := by ring

/-! ### 3. Signs, Integration by Parts, and Melnikov Determinant Positivity -/

private lemma integral_pos_of_forall_pos {g : ℝ → ℝ} (hg : Integrable g) (hpos : ∀ ξ, 0 < g ξ) :
    0 < ∫ ξ : ℝ, g ξ := by
  have hsupp : Function.support g = Set.univ := Set.eq_univ_of_forall fun ξ ↦ (hpos ξ).ne'
  rw [integral_pos_iff_support_of_nonneg (fun ξ ↦ (hpos ξ).le) hg, hsupp]
  simp

/-- For every $r > 2/3$, `barkleyMelnikovAF r < 0`. -/
theorem barkleyMelnikovAF_neg {r : ℝ} (hr : 2 / 3 < r) : barkleyMelnikovAF r < 0 := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hint_pos : 0 < ∫ ξ : ℝ,
      Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleySfProfile r (barkleyD0 r) ξ ^ 2 :=
    integral_pos_of_forall_pos (integrable_barkleyMelnikovAF_integrand hr) fun ξ ↦
      mul_pos (Real.exp_pos _) (sq_pos_of_pos (deriv_barkleyQfProfile_pos hr hD₀ ξ))
  rw [barkleyMelnikovAF_def]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr hD₀)) hint_pos

/-- For every $r > 2/3$, `barkleyMelnikovAB r < 0`. -/
theorem barkleyMelnikovAB_neg {r : ℝ} (hr : 2 / 3 < r) : barkleyMelnikovAB r < 0 := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hint_pos : 0 < ∫ ξ : ℝ,
      Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
        barkleySbProfile r (barkleyD0 r) ξ ^ 2 :=
    integral_pos_of_forall_pos (integrable_barkleyMelnikovAB_integrand hr) fun ξ ↦
      mul_pos (Real.exp_pos _) (sq_pos_of_neg (deriv_barkleyQbProfile_neg hr hD₀ ξ))
  rw [barkleyMelnikovAB_def]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr hD₀)) hint_pos

private lemma integral_exp_mul_self_mul_deriv {g : ℝ → ℝ} {γ : ℝ}
    (hg : ∀ ξ, HasDerivAt g (deriv g ξ) ξ)
    (hint_sq : Integrable (fun ξ ↦ Real.exp (-γ * ξ) * g ξ ^ 2))
    (hint_prod : Integrable (fun ξ ↦ Real.exp (-γ * ξ) * g ξ * deriv g ξ))
    (hbot : Tendsto (fun ξ ↦ Real.exp (-γ * ξ) * g ξ ^ 2) atBot (𝓝 0))
    (htop : Tendsto (fun ξ ↦ Real.exp (-γ * ξ) * g ξ ^ 2) atTop (𝓝 0)) :
    (∫ ξ : ℝ, Real.exp (-γ * ξ) * g ξ * deriv g ξ) =
      (γ / 2) * ∫ ξ : ℝ, Real.exp (-γ * ξ) * g ξ ^ 2 := by
  let F : ℝ → ℝ := fun ξ ↦ (1 / 2) * (Real.exp (-γ * ξ) * g ξ ^ 2)
  let F' : ℝ → ℝ := fun ξ ↦
    Real.exp (-γ * ξ) * g ξ * deriv g ξ - (γ / 2) * (Real.exp (-γ * ξ) * g ξ ^ 2)
  have hderiv : ∀ ξ, HasDerivAt F (F' ξ) ξ := fun ξ ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-γ * t)) (Real.exp (-γ * ξ) * (-γ)) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul (-γ)).exp
    have hsq : HasDerivAt (fun t : ℝ ↦ g t ^ 2) (2 * g ξ * deriv g ξ) ξ := by
      have hm := ((hg ξ).fun_mul (hg ξ)).congr_deriv
        (by ring : deriv g ξ * g ξ + g ξ * deriv g ξ = 2 * g ξ * deriv g ξ)
      exact hm.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ sq (g t))
    exact ((hexp.fun_mul hsq).const_mul (1 / 2)).congr_deriv (by dsimp [F']; ring)
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have h := hbot.const_mul (1 / 2 : ℝ); rw [mul_zero] at h; exact h
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h := htop.const_mul (1 / 2 : ℝ); rw [mul_zero] at h; exact h
  have hF'_int : Integrable F' := hint_prod.sub (hint_sq.const_mul (γ / 2))
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hF'_int hF_bot hF_top
  rw [sub_zero] at hzero
  have hsplit : (∫ ξ : ℝ, F' ξ) =
      (∫ ξ : ℝ, Real.exp (-γ * ξ) * g ξ * deriv g ξ) -
        (γ / 2) * ∫ ξ : ℝ, Real.exp (-γ * ξ) * g ξ ^ 2 := by
    dsimp [F']
    rw [integral_sub hint_prod (hint_sq.const_mul (γ / 2)), integral_const_mul]
  linarith

/-- **Front Melnikov integration-by-parts identity.** For every $r > 2/3$,
$b_f(r) = -\frac{\mu_0(r) + 2}{2 D_0(r)} a_f(r)$. -/
theorem barkleyMelnikovBF_eq {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMelnikovBF r = -((barkleyMu0 r + 2) / (2 * barkleyD0 r)) * barkleyMelnikovAF r := by
  obtain ⟨hint_sq, hbot, htop⟩ := front_sq_integrable_and_tendsto hr
  have hibp := integral_exp_mul_self_mul_deriv
    (fun ξ ↦ ((contDiff_barkleySfProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt)
    hint_sq (integrable_barkleyMelnikovBF_integrand hr) hbot htop
  rw [barkleyMelnikovBF_def, barkleyMelnikovAF_def, hibp]
  have hD₀ : barkleyD0 r ≠ 0 := (barkleyD0_pos hr).2.ne'
  field_simp [hD₀]

/-- **Back Melnikov integration-by-parts identity.** For every $r > 2/3$,
$b_b(r) = -\frac{\mu_0(r) + u_b(r)}{2 D_0(r)} a_b(r)$. -/
theorem barkleyMelnikovBB_eq {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMelnikovBB r =
      -((barkleyMu0 r + barkleyUb r) / (2 * barkleyD0 r)) * barkleyMelnikovAB r := by
  obtain ⟨hint_sq, hbot, htop⟩ := back_sq_integrable_and_tendsto hr
  have hibp := integral_exp_mul_self_mul_deriv
    (fun ξ ↦ ((contDiff_barkleySbProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt)
    hint_sq (integrable_barkleyMelnikovBB_integrand hr) hbot htop
  rw [barkleyMelnikovBB_def, barkleyMelnikovAB_def, hibp]
  have hD₀ : barkleyD0 r ≠ 0 := (barkleyD0_pos hr).2.ne'
  field_simp [hD₀]

/-- For every $r > 2/3$, `barkleyMelnikovBF r > 0`. -/
theorem barkleyMelnikovBF_pos {r : ℝ} (hr : 2 / 3 < r) : 0 < barkleyMelnikovBF r := by
  rw [barkleyMelnikovBF_eq hr]
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hμ₀ : -8 / 5 < barkleyMu0 r := (barkleyMu0_mem_Ioo hr).1
  have hcoef : -((barkleyMu0 r + 2) / (2 * barkleyD0 r)) < 0 :=
    neg_neg_of_pos (div_pos (by linarith) (by linarith))
  exact mul_pos_of_neg_of_neg hcoef (barkleyMelnikovAF_neg hr)

/-- **Closed-form $2 \times 2$ Melnikov determinant identity.** For every $r > 2/3$,
$\det \begin{pmatrix} a_f(r) & b_f(r) \\ a_b(r) & b_b(r) \end{pmatrix} =
\frac{2 - u_b(r)}{2 D_0(r)} a_f(r) a_b(r)$. -/
theorem barkleyMelnikovDet_eq {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMelnikovDet r =
      ((2 - barkleyUb r) / (2 * barkleyD0 r)) * barkleyMelnikovAF r * barkleyMelnikovAB r := by
  rw [barkleyMelnikovDet_def, barkleyMelnikovBF_eq hr, barkleyMelnikovBB_eq hr]
  have hD₀ : barkleyD0 r ≠ 0 := (barkleyD0_pos hr).2.ne'
  field_simp [hD₀]; ring

/-- **Universal positivity of `barkleyMelnikovDet`.** For every $r > 2/3$,
`0 < barkleyMelnikovDet r`. -/
theorem barkleyMelnikovDet_pos {r : ℝ} (hr : 2 / 3 < r) : 0 < barkleyMelnikovDet r := by
  rw [barkleyMelnikovDet_eq hr]
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hub : barkleyUb r < 4 / 3 := (barkleyUb_mem_Ioo hr).2
  have hcoef : 0 < (2 - barkleyUb r) / (2 * barkleyD0 r) := div_pos (by linarith) (by linarith)
  have hprod : 0 < barkleyMelnikovAF r * barkleyMelnikovAB r :=
    mul_pos_of_neg_of_neg (barkleyMelnikovAF_neg hr) (barkleyMelnikovAB_neg hr)
  linarith [mul_pos hcoef hprod]

/-- For every $r > 2/3$, `barkleyMelnikovDet r ≠ 0`. -/
theorem barkleyMelnikovDet_ne_zero {r : ℝ} (hr : 2 / 3 < r) : barkleyMelnikovDet r ≠ 0 :=
  (barkleyMelnikovDet_pos hr).ne'

/-- **Exact closed form of $\widehat{M}(r)$.** For every $r > 2/3$,
$\widehat{M}(r) = \frac{2 - u_b(r)}{2 D_0(r)}$. -/
theorem barkleyMhat_eq {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMhat r = (2 - barkleyUb r) / (2 * barkleyD0 r) := by
  rw [barkleyMhat_def, barkleyMelnikovBF_eq hr, barkleyMelnikovBB_eq hr]
  have haf : barkleyMelnikovAF r ≠ 0 := (barkleyMelnikovAF_neg hr).ne
  have hab : barkleyMelnikovAB r ≠ 0 := (barkleyMelnikovAB_neg hr).ne
  have hD₀ : barkleyD0 r ≠ 0 := (barkleyD0_pos hr).2.ne'
  field_simp [haf, hab, hD₀]; ring

/-- For every $r > 2/3$, $\widehat{M}(r) > 0$ (and in particular $\widehat{M}(r) \neq 0$). -/
theorem barkleyMhat_pos {r : ℝ} (hr : 2 / 3 < r) : 0 < barkleyMhat r := by
  rw [barkleyMhat_eq hr]
  exact div_pos (by linarith [(barkleyUb_mem_Ioo hr).2]) (by linarith [(barkleyD0_pos hr).2])

/-! ### 4. Bridge to `PaperLib.Dynamics.Flow.TwistedHeteroclinic.Melnikov` and Twist Regimes -/

private lemma deriv_barkleyFastPhi_mu (r q s u D μ : ℝ) :
    deriv (fun t : ℝ ↦
      barkleyFastPhi r q s u ((D, μ) + t • ((0 : ℝ), (1 : ℝ))).1
        ((D, μ) + t • ((0 : ℝ), (1 : ℝ))).2) 0 = s / D := by
  have heq : (fun t : ℝ ↦
      barkleyFastPhi r q s u ((D, μ) + t • ((0 : ℝ), (1 : ℝ))).1
        ((D, μ) + t • ((0 : ℝ), (1 : ℝ))).2) =
      fun t ↦ (s / D) * t + ((u + μ) * s - barkleyF q u r) / D :=
    funext fun t ↦ by simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk,
      add_zero, barkleyFastPhi_def]; ring
  rw [heq]
  exact (((hasDerivAt_id (0 : ℝ)).const_mul (s / D)).add_const _).congr_deriv (by ring) |>.deriv

private lemma deriv_barkleyFastPhi_D (r q s u : ℝ) {D : ℝ} (hD : D ≠ 0) (μ : ℝ) :
    deriv (fun t : ℝ ↦
      barkleyFastPhi r q s u ((D, μ) + t • ((1 : ℝ), (0 : ℝ))).1
        ((D, μ) + t • ((1 : ℝ), (0 : ℝ))).2) 0 = -barkleyFastPhi r q s u D μ / D := by
  have heq : (fun t : ℝ ↦
      barkleyFastPhi r q s u ((D, μ) + t • ((1 : ℝ), (0 : ℝ))).1
        ((D, μ) + t • ((1 : ℝ), (0 : ℝ))).2) =
      fun t ↦ ((u + μ) * s - barkleyF q u r) * (D + t)⁻¹ :=
    funext fun t ↦ by simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
      add_zero, barkleyFastPhi_def, div_eq_mul_inv]
  rw [heq]
  have hdt : HasDerivAt (fun t : ℝ ↦ D + t) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) D).add (hasDerivAt_id 0)).congr_deriv (by ring)
  have hinv := hdt.inv (by simpa using hD)
  refine ((hinv.const_mul ((u + μ) * s - barkleyF q u r)).congr_deriv ?_).deriv
  rw [barkleyFastPhi_def]; simp only [add_zero]; field_simp [hD]

private lemma deriv_barkleyFastPhi_u (r q s u D μ : ℝ) :
    deriv (fun u' ↦ barkleyFastPhi r q s u' D μ) u = (s - q) / D := by
  have heq : (fun u' ↦ barkleyFastPhi r q s u' D μ) =
      fun u' ↦ ((s - q) / D) * u' +
        (μ * s - q * (r - 2 - (r + 1 / 10) * (q - 1) ^ 2)) / D :=
    funext fun u' ↦ by rw [barkleyFastPhi_def, barkleyF_def]; ring
  rw [heq]
  exact (((hasDerivAt_id u).const_mul ((s - q) / D)).add_const _).congr_deriv (by ring) |>.deriv

/-- `PaperLib.Dynamics.fastMelnikovDir` in direction `(0, 1)` ($\mu$) along `barkleyQfProfile`
equals `barkleyMelnikovAF`. -/
theorem fastMelnikovMu_barkleyQfProfile_eq (r : ℝ) :
    PaperLib.Dynamics.fastMelnikovDir
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (0, 1) (barkleyQfProfile r (barkleyD0 r)) =
      barkleyMelnikovAF r := by
  rw [PaperLib.Dynamics.fastMelnikovDir_def, PaperLib.Dynamics.fastMelnikovIntegral_eq_neg_integral,
    barkleyMelnikovAF_def, neg_mul, ← integral_const_mul]
  congr 1; congr 1; ext ξ
  rw [abelIntegratingFactor_barkleyFastPhi, deriv_barkleyFastPhi_mu, ← barkleySfProfile_def]
  ring

/-- `PaperLib.Dynamics.fastMelnikovDir` in direction `(0, 1)` ($\mu$) along `barkleyQbProfile`
equals `barkleyMelnikovAB`. -/
theorem fastMelnikovMu_barkleyQbProfile_eq (r : ℝ) :
    PaperLib.Dynamics.fastMelnikovDir
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (0, 1) (barkleyQbProfile r (barkleyD0 r)) =
      barkleyMelnikovAB r := by
  rw [PaperLib.Dynamics.fastMelnikovDir_def, PaperLib.Dynamics.fastMelnikovIntegral_eq_neg_integral,
    barkleyMelnikovAB_def, neg_mul, ← integral_const_mul]
  congr 1; congr 1; ext ξ
  rw [abelIntegratingFactor_barkleyFastPhi, deriv_barkleyFastPhi_mu, ← barkleySbProfile_def]
  ring

/-- `PaperLib.Dynamics.fastMelnikovDir` in direction `(1, 0)` ($D$) along `barkleyQfProfile`
equals `barkleyMelnikovBF`. -/
theorem fastMelnikovD_barkleyQfProfile_eq {r : ℝ} (hr : 2 / 3 < r) :
    PaperLib.Dynamics.fastMelnikovDir
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (1, 0) (barkleyQfProfile r (barkleyD0 r)) =
      barkleyMelnikovBF r := by
  have hD₀ : barkleyD0 r ≠ 0 := (barkleyD0_pos hr).2.ne'
  rw [PaperLib.Dynamics.fastMelnikovDir_def, PaperLib.Dynamics.fastMelnikovIntegral_eq_neg_integral,
    barkleyMelnikovBF_def, ← integral_const_mul, ← integral_neg]
  congr 1; ext ξ
  rw [abelIntegratingFactor_barkleyFastPhi, deriv_barkleyFastPhi_D _ _ _ _ hD₀,
    ← deriv_deriv_barkleyQfProfile_eq_barkleyFastPhi hr ξ]
  have hsf : deriv (barkleyQfProfile r (barkleyD0 r)) = barkleySfProfile r (barkleyD0 r) :=
    funext fun t ↦ (barkleySfProfile_def r (barkleyD0 r) t).symm
  rw [hsf]; ring

/-- `PaperLib.Dynamics.fastMelnikovDir` in direction `(1, 0)` ($D$) along `barkleyQbProfile`
equals `barkleyMelnikovBB`. -/
theorem fastMelnikovD_barkleyQbProfile_eq {r : ℝ} (hr : 2 / 3 < r) :
    PaperLib.Dynamics.fastMelnikovDir
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (1, 0) (barkleyQbProfile r (barkleyD0 r)) =
      barkleyMelnikovBB r := by
  have hD₀ : barkleyD0 r ≠ 0 := (barkleyD0_pos hr).2.ne'
  rw [PaperLib.Dynamics.fastMelnikovDir_def, PaperLib.Dynamics.fastMelnikovIntegral_eq_neg_integral,
    barkleyMelnikovBB_def, ← integral_const_mul, ← integral_neg]
  congr 1; ext ξ
  rw [abelIntegratingFactor_barkleyFastPhi, deriv_barkleyFastPhi_D _ _ _ _ hD₀,
    ← deriv_deriv_barkleyQbProfile_eq_barkleyFastPhi hr ξ]
  have hsb : deriv (barkleyQbProfile r (barkleyD0 r)) = barkleySbProfile r (barkleyD0 r) :=
    funext fun t ↦ (barkleySbProfile_def r (barkleyD0 r) t).symm
  rw [hsb]; ring

/-- `PaperLib.Dynamics.fastMelnikovDet` for the Barkley singular loop equals
`-barkleyMelnikovDet r`. -/
theorem fastMelnikovDet_barkley_eq {r : ℝ} (hr : 2 / 3 < r) :
    PaperLib.Dynamics.fastMelnikovDet
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (1, 0) (0, 1)
      (barkleyQfProfile r (barkleyD0 r)) (barkleyQbProfile r (barkleyD0 r)) =
      -barkleyMelnikovDet r := by
  rw [PaperLib.Dynamics.fastMelnikovDet_def, fastMelnikovD_barkleyQfProfile_eq hr,
    fastMelnikovMu_barkleyQbProfile_eq, fastMelnikovMu_barkleyQfProfile_eq,
    fastMelnikovD_barkleyQbProfile_eq hr, barkleyMelnikovDet_def]
  ring

/-- For every $r > 2/3$, `PaperLib.Dynamics.fastMelnikovDet` of the Barkley singular loop is
nonzero. -/
theorem fastMelnikovDet_barkley_ne_zero {r : ℝ} (hr : 2 / 3 < r) :
    PaperLib.Dynamics.fastMelnikovDet
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (1, 0) (0, 1)
      (barkleyQfProfile r (barkleyD0 r)) (barkleyQbProfile r (barkleyD0 r)) ≠ 0 := by
  rw [fastMelnikovDet_barkley_eq hr, neg_ne_zero]
  exact barkleyMelnikovDet_ne_zero hr

/-- **Universal back twist inequality.** For every $r > 2/3$,
`PaperLib.Dynamics.fastMelnikovU` along `barkleyQbProfile r (barkleyD0 r)` is strictly negative. -/
theorem fastMelnikovU_barkleyQbProfile_neg {r : ℝ} (hr : 2 / 3 < r) :
    PaperLib.Dynamics.fastMelnikovU
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (barkleyQbProfile r (barkleyD0 r)) < 0 := by
  obtain ⟨hα, _, _, _, _, hγb_gt, hγb_lt⟩ := barkley_damping_rates hr
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  set γb := (barkleyMu0 r + barkleyUb r) / D₀
  have hqb_pos : 0 < barkleyQbPlus r := by linarith [(barkleyQbPlus_bounds hr).1]
  have hint_qsb : Integrable (fun ξ : ℝ ↦
      Real.exp (-γb * ξ) * (-barkleySbProfile r D₀ ξ) * barkleyQbProfile r D₀ ξ) := by
    have hcont : Continuous (fun ξ : ℝ ↦
        Real.exp (-γb * ξ) * (-barkleySbProfile r D₀ ξ) * barkleyQbProfile r D₀ ξ) :=
      (((contDiff_const.mul contDiff_id).exp.mul
        (contDiff_barkleySbProfile r D₀).neg).mul (contDiff_barkleyQbProfile r D₀)).continuous
    refine (integrable_and_tendsto_of_exp_bounds (C := α * barkleyQbPlus r ^ 3)
      (aNeg := α * barkleyQbPlus r - γb) (aPos := 2 * α * barkleyQbPlus r + γb)
      hcont (by linarith) (by linarith) (fun ξ _ ↦ ?_) (fun ξ _ ↦ ?_)).1
    · obtain ⟨hq0, hq1, _, hsub_exp⟩ := barkleyQbProfile_bounds hr (D := D₀) ξ
      have hsb_le : -barkleySbProfile r D₀ ξ ≤
          α * barkleyQbPlus r ^ 2 * Real.exp (α * barkleyQbPlus r * ξ) := by
        have hlog : -barkleySbProfile r D₀ ξ =
            α * barkleyQbProfile r D₀ ξ * (barkleyQbPlus r - barkleyQbProfile r D₀ ξ) := by
          rw [barkleySbProfile_eq_logistic]; dsimp [α]; ring
        rw [hlog]
        calc α * barkleyQbProfile r D₀ ξ * (barkleyQbPlus r - barkleyQbProfile r D₀ ξ)
            ≤ α * barkleyQbPlus r *
                (barkleyQbPlus r * Real.exp (α * barkleyQbPlus r * ξ)) := by gcongr
          _ = α * barkleyQbPlus r ^ 2 * Real.exp (α * barkleyQbPlus r * ξ) := by ring
      have hsb_nn : 0 ≤ -barkleySbProfile r D₀ ξ :=
        neg_nonneg.mpr (deriv_barkleyQbProfile_neg hr hD₀ ξ).le
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hsb_nn) hq0.le)]
      calc Real.exp (-γb * ξ) * (-barkleySbProfile r D₀ ξ) * barkleyQbProfile r D₀ ξ
          ≤ Real.exp (-γb * ξ) * (α * barkleyQbPlus r ^ 2 * Real.exp (α * barkleyQbPlus r * ξ)) *
              barkleyQbPlus r := by gcongr
        _ = α * barkleyQbPlus r ^ 3 *
              (Real.exp (-γb * ξ) * Real.exp (α * barkleyQbPlus r * ξ)) := by ring
        _ = α * barkleyQbPlus r ^ 3 * Real.exp ((α * barkleyQbPlus r - γb) * ξ) := by
              rw [← Real.exp_add]; congr 2; ring
    · obtain ⟨hq0, hq1, hq_exp, _⟩ := barkleyQbProfile_bounds hr (D := D₀) ξ
      have hsb_le : -barkleySbProfile r D₀ ξ ≤
          α * barkleyQbPlus r ^ 2 * Real.exp (-(α * barkleyQbPlus r) * ξ) := by
        have hlog : -barkleySbProfile r D₀ ξ =
            α * barkleyQbProfile r D₀ ξ * (barkleyQbPlus r - barkleyQbProfile r D₀ ξ) := by
          rw [barkleySbProfile_eq_logistic]; dsimp [α]; ring
        have hsub : barkleyQbPlus r - barkleyQbProfile r D₀ ξ ≤ barkleyQbPlus r := by linarith
        rw [hlog]
        calc α * barkleyQbProfile r D₀ ξ * (barkleyQbPlus r - barkleyQbProfile r D₀ ξ)
            ≤ α * (barkleyQbPlus r * Real.exp (-(α * barkleyQbPlus r) * ξ)) *
                barkleyQbPlus r := by gcongr
          _ = α * barkleyQbPlus r ^ 2 * Real.exp (-(α * barkleyQbPlus r) * ξ) := by ring
      have hsb_nn : 0 ≤ -barkleySbProfile r D₀ ξ :=
        neg_nonneg.mpr (deriv_barkleyQbProfile_neg hr hD₀ ξ).le
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hsb_nn) hq0.le)]
      calc Real.exp (-γb * ξ) * (-barkleySbProfile r D₀ ξ) * barkleyQbProfile r D₀ ξ
          ≤ Real.exp (-γb * ξ) *
              (α * barkleyQbPlus r ^ 2 * Real.exp (-(α * barkleyQbPlus r) * ξ)) *
              (barkleyQbPlus r * Real.exp (-(α * barkleyQbPlus r) * ξ)) := by gcongr
        _ = α * barkleyQbPlus r ^ 3 * (Real.exp (-γb * ξ) *
              (Real.exp (-(α * barkleyQbPlus r) * ξ) *
                Real.exp (-(α * barkleyQbPlus r) * ξ))) := by ring
        _ = α * barkleyQbPlus r ^ 3 * Real.exp (-(2 * α * barkleyQbPlus r + γb) * ξ) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hint_tot : Integrable (fun ξ : ℝ ↦
      Real.exp (-γb * ξ) * barkleySbProfile r D₀ ξ *
        ((barkleySbProfile r D₀ ξ - barkleyQbProfile r D₀ ξ) / D₀)) := by
    refine (((integrable_barkleyMelnikovAB_integrand hr).add hint_qsb).div_const D₀).congr
      (Eventually.of_forall fun ξ ↦ ?_)
    simp only [Pi.add_apply]; dsimp [D₀, γb]; ring
  rw [PaperLib.Dynamics.fastMelnikovU_def, PaperLib.Dynamics.fastMelnikovIntegral_eq_neg_integral]
  have hrew : (fun ξ ↦ PaperLib.Dynamics.abelIntegratingFactor
        (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ (barkleyUb r) D₀ (barkleyMu0 r))
        (barkleyQbProfile r D₀) ξ *
        deriv (barkleyQbProfile r D₀) ξ *
        deriv (fun u' ↦ barkleyFastPhi r (barkleyQbProfile r D₀ ξ)
          (deriv (barkleyQbProfile r D₀) ξ) u' D₀ (barkleyMu0 r)) (barkleyUb r)) =
      fun ξ ↦ Real.exp (-γb * ξ) * barkleySbProfile r D₀ ξ *
        ((barkleySbProfile r D₀ ξ - barkleyQbProfile r D₀ ξ) / D₀) := by
    ext ξ
    rw [abelIntegratingFactor_barkleyFastPhi, deriv_barkleyFastPhi_u, ← barkleySbProfile_def]
  rw [hrew, neg_lt_zero]
  refine integral_pos_of_forall_pos hint_tot fun ξ ↦ ?_
  have hsb_neg : barkleySbProfile r D₀ ξ < 0 := deriv_barkleyQbProfile_neg hr hD₀ ξ
  have hqb_pos' : 0 < barkleyQbProfile r D₀ ξ := (barkleyQbProfile_bounds hr (D := D₀) ξ).1
  have hprod_pos : 0 < barkleySbProfile r D₀ ξ *
      ((barkleySbProfile r D₀ ξ - barkleyQbProfile r D₀ ξ) / D₀) :=
    mul_pos_of_neg_of_neg hsb_neg (div_neg_of_neg_of_pos (by linarith) hD₀)
  have hexp_pos : 0 < Real.exp (-γb * ξ) := Real.exp_pos _
  linarith [mul_pos hexp_pos hprod_pos]

private lemma front_pow_integrable_and_tendsto {r : ℝ} (hr : 2 / 3 < r) (k : ℕ) (hk : 2 ≤ k) :
    Integrable (fun ξ ↦
      Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleyQfProfile r (barkleyD0 r) ξ ^ k) ∧
    Tendsto (fun ξ ↦
      Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleyQfProfile r (barkleyD0 r) ξ ^ k) atBot (𝓝 0) ∧
    Tendsto (fun ξ ↦
      Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleyQfProfile r (barkleyD0 r) ξ ^ k) atTop (𝓝 0) := by
  obtain ⟨hα, _, _, hγf_pos, hγf_lt, _, _⟩ := barkley_damping_rates hr
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  set γf := (barkleyMu0 r + 2) / D₀
  have hqf_pos : 0 < barkleyQfPlus r :=
    by linarith [(barkleyQbPlus_bounds hr).1, (barkleyQbPlus_bounds hr).2.1]
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hcont : Continuous (fun ξ ↦ Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ k) :=
    ((contDiff_const.mul contDiff_id).exp.mul
      ((contDiff_barkleyQfProfile r D₀).pow k)).continuous
  refine integrable_and_tendsto_of_exp_bounds (C := barkleyQfPlus r ^ k)
    (aNeg := (k : ℝ) * α * barkleyQfPlus r - γf) (aPos := γf)
    hcont (by nlinarith) hγf_pos (fun ξ _ ↦ ?_) (fun ξ _ ↦ ?_)
  · obtain ⟨hq0, _, hq_exp, _⟩ := barkleyQfProfile_bounds hr (D := D₀) ξ
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq0.le k))]
    have hpow_exp : (Real.exp (α * barkleyQfPlus r * ξ)) ^ k =
        Real.exp ((k : ℝ) * α * barkleyQfPlus r * ξ) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ k
        ≤ Real.exp (-γf * ξ) *
            (barkleyQfPlus r * Real.exp (α * barkleyQfPlus r * ξ)) ^ k := by gcongr
      _ = barkleyQfPlus r ^ k *
            (Real.exp (-γf * ξ) * (Real.exp (α * barkleyQfPlus r * ξ)) ^ k) := by
            rw [mul_pow]; ring
      _ = barkleyQfPlus r ^ k * Real.exp (((k : ℝ) * α * barkleyQfPlus r - γf) * ξ) := by
            rw [hpow_exp, ← Real.exp_add]; congr 2; ring
  · obtain ⟨hq0, hq1, _, _⟩ := barkleyQfProfile_bounds hr (D := D₀) ξ
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq0.le k))]
    calc Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ k
        ≤ Real.exp (-γf * ξ) * barkleyQfPlus r ^ k := by gcongr
      _ = barkleyQfPlus r ^ k * Real.exp (-γf * ξ) := by ring

/-- **Exact algebraic closed form of `PaperLib.Dynamics.fastMelnikovU` along `barkleyQfProfile`.**
For every $r > 2/3$,
$M_{\Phi_r}^u(2, D_0(r), \mu_0(r), q_f) =
\bigl(1 - \frac{3}{2\sqrt{2 r / D_0(r)}}\bigr) a_f(r)$. -/
theorem fastMelnikovU_barkleyQfProfile_eq {r : ℝ} (hr : 2 / 3 < r) :
    PaperLib.Dynamics.fastMelnikovU
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (barkleyQfProfile r (barkleyD0 r)) =
      (1 - 3 / (2 * Real.sqrt (2 * r / barkleyD0 r))) * barkleyMelnikovAF r := by
  obtain ⟨hα, hγf_eq, _, hγf_pos, _, _, _⟩ := barkley_damping_rates hr
  obtain ⟨hint_q2, hbot2, htop2⟩ := front_pow_integrable_and_tendsto hr 2 (by norm_num)
  obtain ⟨hint_q3, hbot3, htop3⟩ := front_pow_integrable_and_tendsto hr 3 (by norm_num)
  obtain ⟨hint_q4, _, _⟩ := front_pow_integrable_and_tendsto hr 4 (by norm_num)
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  set α := (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)
  set γf := (barkleyMu0 r + 2) / D₀
  have hq_deriv : ∀ ξ, HasDerivAt (barkleyQfProfile r D₀) (deriv (barkleyQfProfile r D₀) ξ) ξ :=
    fun ξ ↦ ((contDiff_barkleyQfProfile r D₀).differentiable (by simp) ξ).hasDerivAt
  have hlog_fn : ∀ ξ, barkleyQfProfile r D₀ ξ * barkleySfProfile r D₀ ξ =
      α * barkleyQfPlus r * barkleyQfProfile r D₀ ξ ^ 2 -
        α * barkleyQfProfile r D₀ ξ ^ 3 := fun ξ ↦ by
    rw [barkleySfProfile_eq_logistic]; dsimp [α]; ring
  have hint_qsf : Integrable (fun ξ ↦
      Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ * deriv (barkleyQfProfile r D₀) ξ) := by
    refine ((hint_q2.const_mul (α * barkleyQfPlus r)).sub (hint_q3.const_mul α)).congr
      (Eventually.of_forall fun ξ ↦ ?_)
    simp only [Pi.sub_apply]
    rw [← barkleySfProfile_def, mul_assoc (Real.exp (-γf * ξ)), hlog_fn ξ]; ring
  have hibp2 := integral_exp_mul_self_mul_deriv hq_deriv hint_q2 hint_qsf hbot2 htop2
  have hJ_rel : α * (∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 3) =
      (α * barkleyQfPlus r - γf / 2) *
        ∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 2 := by
    have hexpand : (∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ *
          deriv (barkleyQfProfile r D₀) ξ) =
        α * barkleyQfPlus r * (∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 2) -
          α * ∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 3 := by
      have hfn : (fun ξ ↦ Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ *
            deriv (barkleyQfProfile r D₀) ξ) =
          fun ξ ↦ α * barkleyQfPlus r * (Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 2) -
            α * (Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 3) := funext fun ξ ↦ by
        rw [← barkleySfProfile_def, mul_assoc (Real.exp (-γf * ξ)), hlog_fn ξ]; ring
      rw [hfn, integral_sub (hint_q2.const_mul _) (hint_q3.const_mul _),
        integral_const_mul, integral_const_mul]
    linarith [hibp2, hexpand]
  have hint_q2sf : Integrable (fun ξ ↦
      Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 2 * barkleySfProfile r D₀ ξ) := by
    refine ((hint_q3.const_mul (α * barkleyQfPlus r)).sub (hint_q4.const_mul α)).congr
      (Eventually.of_forall fun ξ ↦ ?_)
    simp only [Pi.sub_apply]
    have h1 : barkleyQfProfile r D₀ ξ ^ 2 * barkleySfProfile r D₀ ξ =
        barkleyQfProfile r D₀ ξ * (barkleyQfProfile r D₀ ξ * barkleySfProfile r D₀ ξ) := by ring
    rw [mul_assoc (Real.exp (-γf * ξ)), h1, hlog_fn ξ]; ring
  have hibp3 : (∫ ξ : ℝ,
        Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 2 * barkleySfProfile r D₀ ξ) =
      (γf / 3) * ∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 3 := by
    let G : ℝ → ℝ := fun ξ ↦ (1 / 3) * (Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 3)
    let G' : ℝ → ℝ := fun ξ ↦
      Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 2 * barkleySfProfile r D₀ ξ -
        (γf / 3) * (Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 3)
    have hderiv : ∀ ξ, HasDerivAt G (G' ξ) ξ := fun ξ ↦ by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-γf * t)) (Real.exp (-γf * ξ) * (-γf)) ξ := by
        simpa using ((hasDerivAt_id ξ).const_mul (-γf)).exp
      have hcub : HasDerivAt (fun t : ℝ ↦ barkleyQfProfile r D₀ t ^ 3)
          (3 * barkleyQfProfile r D₀ ξ ^ 2 * barkleySfProfile r D₀ ξ) ξ := by
        have hsq : HasDerivAt (fun t : ℝ ↦ barkleyQfProfile r D₀ t ^ 2)
            (2 * barkleyQfProfile r D₀ ξ * deriv (barkleyQfProfile r D₀) ξ) ξ :=
          (((hq_deriv ξ).fun_mul (hq_deriv ξ)).congr_deriv (by ring)).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ sq (barkleyQfProfile r D₀ t))
        exact ((hsq.fun_mul (hq_deriv ξ)).congr_deriv
          (by rw [barkleySfProfile_def]; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ pow_succ (barkleyQfProfile r D₀ t) 2)
      exact ((hexp.fun_mul hcub).const_mul (1 / 3)).congr_deriv (by dsimp [G']; ring)
    have hG_bot : Tendsto G atBot (𝓝 0) := by
      have h := hbot3.const_mul (1 / 3 : ℝ); rw [mul_zero] at h; exact h
    have hG_top : Tendsto G atTop (𝓝 0) := by
      have h := htop3.const_mul (1 / 3 : ℝ); rw [mul_zero] at h; exact h
    have hG'_int : Integrable G' := hint_q2sf.sub (hint_q3.const_mul (γf / 3))
    have hzero := integral_of_hasDerivAt_of_tendsto hderiv hG'_int hG_bot hG_top
    rw [sub_zero] at hzero
    have hsplit : (∫ ξ : ℝ, G' ξ) =
        (∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 2 * barkleySfProfile r D₀ ξ) -
          (γf / 3) * ∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 3 := by
      dsimp [G']
      rw [integral_sub hint_q2sf (hint_q3.const_mul (γf / 3)), integral_const_mul]
    linarith
  have hsf2_eq : (∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleySfProfile r D₀ ξ ^ 2) =
      ((α * barkleyQfPlus r + γf) / 3) *
        ∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ * barkleySfProfile r D₀ ξ := by
    have hfn : (fun ξ ↦ Real.exp (-γf * ξ) * barkleySfProfile r D₀ ξ ^ 2) =
        fun ξ ↦ α * barkleyQfPlus r *
            (Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ * barkleySfProfile r D₀ ξ) -
          α * (Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 2 * barkleySfProfile r D₀ ξ) :=
      funext fun ξ ↦ by
        have h1 : barkleySfProfile r D₀ ξ ^ 2 =
            barkleySfProfile r D₀ ξ * barkleySfProfile r D₀ ξ := sq _
        rw [h1, barkleySfProfile_eq_logistic (r := r) (D := D₀) (ξ := ξ)]; dsimp [α]; ring
    have hint_qsf' : Integrable (fun ξ ↦
        Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ * barkleySfProfile r D₀ ξ) :=
      hint_qsf
    rw [hfn, integral_sub (hint_qsf'.const_mul _) (hint_q2sf.const_mul _),
      integral_const_mul, integral_const_mul]
    have hibp2' : (∫ ξ : ℝ,
          Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ * barkleySfProfile r D₀ ξ) =
        (γf / 2) * ∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ ^ 2 := hibp2
    rw [hibp3, hibp2']
    linear_combination -(γf / 3) * hJ_rel
  have hsum_rate : α * barkleyQfPlus r + γf = 2 * Real.sqrt (2 * r / D₀) := by
    rw [hγf_eq]
    have hqf_diff : barkleyQfPlus r + (barkleyQfPlus r - 2 * barkleyQfMinus r) =
        4 * Real.sqrt (r / (r + 1 / 10)) := by
      rw [barkleyQfPlus_def, barkleyQfMinus_def]; ring
    have h1 : α * barkleyQfPlus r + α * (barkleyQfPlus r - 2 * barkleyQfMinus r) =
        2 * Real.sqrt 2 * Real.sqrt ((r + 1 / 10) / D₀) * Real.sqrt (r / (r + 1 / 10)) := by
      calc α * barkleyQfPlus r + α * (barkleyQfPlus r - 2 * barkleyQfMinus r)
          = α * (barkleyQfPlus r + (barkleyQfPlus r - 2 * barkleyQfMinus r)) := by ring
        _ = 2 * Real.sqrt 2 * Real.sqrt ((r + 1 / 10) / D₀) *
              Real.sqrt (r / (r + 1 / 10)) := by rw [hqf_diff]; dsimp [α]; ring
    rw [h1]
    have hr_nn : 0 ≤ r := by linarith
    have hr10 : 0 < r + 1 / 10 := by linarith
    rw [mul_assoc 2, ← Real.sqrt_mul (by norm_num), mul_assoc 2,
      ← Real.sqrt_mul (mul_nonneg (by norm_num) (div_nonneg hr10.le hD₀.le))]
    congr 2; field_simp [hr10.ne', hD₀.ne']
  have hsqrt_pos : 0 < 2 * Real.sqrt (2 * r / D₀) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) hD₀))
  rw [PaperLib.Dynamics.fastMelnikovU_def, PaperLib.Dynamics.fastMelnikovIntegral_eq_neg_integral]
  have hrew : (fun ξ ↦ PaperLib.Dynamics.abelIntegratingFactor
        (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ 2 D₀ (barkleyMu0 r))
        (barkleyQfProfile r D₀) ξ *
        deriv (barkleyQfProfile r D₀) ξ *
        deriv (fun u' ↦ barkleyFastPhi r (barkleyQfProfile r D₀ ξ)
          (deriv (barkleyQfProfile r D₀) ξ) u' D₀ (barkleyMu0 r)) 2) =
      fun ξ ↦ (1 / D₀) * (Real.exp (-γf * ξ) * barkleySfProfile r D₀ ξ ^ 2 -
        Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ * barkleySfProfile r D₀ ξ) := by
    ext ξ
    rw [abelIntegratingFactor_barkleyFastPhi, deriv_barkleyFastPhi_u, ← barkleySfProfile_def]
    dsimp [γf]; ring
  have hint_sf2 : Integrable (fun ξ ↦ Real.exp (-γf * ξ) * barkleySfProfile r D₀ ξ ^ 2) :=
    integrable_barkleyMelnikovAF_integrand hr
  have hint_qsf' : Integrable (fun ξ ↦
      Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ * barkleySfProfile r D₀ ξ) := hint_qsf
  rw [hrew, integral_const_mul, integral_sub hint_sf2 hint_qsf', barkleyMelnikovAF_def]
  change -((1 / D₀) * ((∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleySfProfile r D₀ ξ ^ 2) -
        ∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleyQfProfile r D₀ ξ * barkleySfProfile r D₀ ξ)) =
      (1 - 3 / (2 * Real.sqrt (2 * r / D₀))) *
        (-(1 / D₀) * ∫ ξ : ℝ, Real.exp (-γf * ξ) * barkleySfProfile r D₀ ξ ^ 2)
  rw [hsf2_eq, hsum_rate]
  field_simp [hD₀.ne', hsqrt_pos.ne']

/-- **Exact front twist sign criterion.** For $r > 2/3$,
`0 < PaperLib.Dynamics.fastMelnikovU ... (barkleyQfProfile r (barkleyD0 r)) ↔
8 * r < 9 * barkleyD0 r`. -/
theorem fastMelnikovU_barkleyQfProfile_pos_iff {r : ℝ} (hr : 2 / 3 < r) :
    0 < PaperLib.Dynamics.fastMelnikovU
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (barkleyQfProfile r (barkleyD0 r)) ↔
      8 * r < 9 * barkleyD0 r := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have haf : barkleyMelnikovAF r < 0 := barkleyMelnikovAF_neg hr
  have hrad_pos : 0 < 2 * Real.sqrt (2 * r / barkleyD0 r) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) hD₀))
  rw [fastMelnikovU_barkleyQfProfile_eq hr, mul_pos_iff]
  have hleft_false : ¬ (0 < 1 - 3 / (2 * Real.sqrt (2 * r / barkleyD0 r)) ∧
      0 < barkleyMelnikovAF r) := fun h ↦ not_lt_of_gt haf h.2
  rw [or_iff_right hleft_false]
  constructor
  · rintro ⟨h1, _⟩
    have hdiv : 1 < 3 / (2 * Real.sqrt (2 * r / barkleyD0 r)) := by linarith
    have hlt : 2 * Real.sqrt (2 * r / barkleyD0 r) < 3 := (one_lt_div hrad_pos).mp hdiv
    have hsq : (2 * Real.sqrt (2 * r / barkleyD0 r)) ^ 2 < 3 ^ 2 :=
      sq_lt_sq' (by linarith) hlt
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hD₀.le),
      show (2 : ℝ) ^ 2 * (2 * r / barkleyD0 r) = 8 * r / barkleyD0 r by ring,
      div_lt_iff₀ hD₀] at hsq
    linarith
  · intro hlt
    refine ⟨?_, haf⟩
    have hsq : (2 * Real.sqrt (2 * r / barkleyD0 r)) ^ 2 < 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hD₀.le),
        show (2 : ℝ) ^ 2 * (2 * r / barkleyD0 r) = 8 * r / barkleyD0 r by ring,
        div_lt_iff₀ hD₀]
      linarith
    have hlt' : 2 * Real.sqrt (2 * r / barkleyD0 r) < 3 := by nlinarith
    have hdiv : 1 < 3 / (2 * Real.sqrt (2 * r / barkleyD0 r)) := (one_lt_div hrad_pos).mpr hlt'
    linarith

/-- **Exact front inclination-flip negativity criterion.** For $r > 2/3$,
`PaperLib.Dynamics.fastMelnikovU ... (barkleyQfProfile r (barkleyD0 r)) < 0 ↔
9 * barkleyD0 r < 8 * r`. -/
theorem fastMelnikovU_barkleyQfProfile_neg_iff {r : ℝ} (hr : 2 / 3 < r) :
    PaperLib.Dynamics.fastMelnikovU
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (barkleyQfProfile r (barkleyD0 r)) < 0 ↔
      9 * barkleyD0 r < 8 * r := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have haf : barkleyMelnikovAF r < 0 := barkleyMelnikovAF_neg hr
  have hrad_pos : 0 < 2 * Real.sqrt (2 * r / barkleyD0 r) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) hD₀))
  rw [fastMelnikovU_barkleyQfProfile_eq hr, mul_neg_iff]
  have hleft_false : ¬ (1 - 3 / (2 * Real.sqrt (2 * r / barkleyD0 r)) < 0 ∧
      0 < barkleyMelnikovAF r) := fun h ↦ not_lt_of_gt haf h.2
  rw [or_iff_left hleft_false]
  constructor
  · rintro ⟨h1, _⟩
    have hgt : 3 < 2 * Real.sqrt (2 * r / barkleyD0 r) := (div_lt_one hrad_pos).mp (by linarith)
    have hsq : (3 : ℝ) ^ 2 < (2 * Real.sqrt (2 * r / barkleyD0 r)) ^ 2 :=
      sq_lt_sq' (by linarith) hgt
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hD₀.le),
      show (2 : ℝ) ^ 2 * (2 * r / barkleyD0 r) = 8 * r / barkleyD0 r by ring,
      lt_div_iff₀ hD₀] at hsq
    linarith
  · intro hlt
    refine ⟨?_, haf⟩
    have hsq : (3 : ℝ) ^ 2 < (2 * Real.sqrt (2 * r / barkleyD0 r)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hD₀.le),
        show (2 : ℝ) ^ 2 * (2 * r / barkleyD0 r) = 8 * r / barkleyD0 r by ring,
        lt_div_iff₀ hD₀]
      linarith
    have hgt : 3 < 2 * Real.sqrt (2 * r / barkleyD0 r) := by nlinarith
    have hdiv : 3 / (2 * Real.sqrt (2 * r / barkleyD0 r)) < 1 := (div_lt_one hrad_pos).mpr hgt
    linarith

/-- On the explicit interval $r \in (2/3, 253/350)$, $\mu_0(r) + u_b(r) > 0$. -/
theorem barkleyMu0_add_barkleyUb_pos_of_lt {r : ℝ} (hr : 2 / 3 < r) (hβ : r < 253 / 350) :
    0 < barkleyMu0 r + barkleyUb r := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  obtain ⟨hα, _, hγb, _, _, _, _⟩ := barkley_damping_rates hr
  have hub_gt : 13 / 10 < barkleyUb r := by
    have hu13 : (13 / 10 : ℝ) ∈ Ioo (6 / 5 : ℝ) (4 / 3) := by norm_num
    have hanti := strictAntiOn_barkleyUb hr (bijOn_barkleyRFromU.mapsTo hu13)
      (by rw [barkleyRFromU_def]; linarith)
    rwa [barkleyUb_barkleyRFromU hu13] at hanti
  have hqb_diff_lt : barkleyQbPlus r - 2 * barkleyQbMinus r < -1 / 2 := by
    have h3 : barkleyQbPlus r - 2 * barkleyQbMinus r = 3 * (barkleyQbPlus r - 1) - 1 := by
      rw [barkleyQbPlus_def, barkleyQbMinus_def]; ring
    rw [h3, barkleyQbPlus_sub_one_eq hr]
    have hu1 : 0 < 2 * (barkleyUb r - 1) := by linarith
    rw [sub_lt_iff_lt_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      mul_div_assoc', div_lt_iff₀ hu1]
    linarith
  have hquot_pos : 0 < (barkleyMu0 r + barkleyUb r) / barkleyD0 r := by
    rw [hγb]; nlinarith
  exact (div_pos_iff_of_pos_right hD₀).mp hquot_pos

/-- Unconditional decay `barkleyPsiBLiteral3D r ξ → 0` as $\xi \to +\infty$ for all
$r \in (2/3, 253/350)$. -/
theorem tendsto_barkleyPsiBLiteral3D_atTop_of_lt {r : ℝ} (hr : 2 / 3 < r) (hβ : r < 253 / 350) :
    Tendsto (barkleyPsiBLiteral3D r) atTop (𝓝 0) :=
  tendsto_barkleyPsiBLiteral3D_atTop hr (barkleyMu0_add_barkleyUb_pos_of_lt hr hβ)

/-- **Analytic double-twisted regime.** For every $r \in (2/3, 253/350)$ (in particular at
$r = 7/10$), $8 r < 9 D_0(r)$, so both `PaperLib.Dynamics.fastMelnikovU ... (barkleyQfProfile ...)`
and `barkleyMtildeF r` are strictly positive. -/
theorem fastMelnikovU_barkleyQfProfile_pos_of_lt {r : ℝ} (hr : 2 / 3 < r) (hβ : r < 253 / 350) :
    0 < PaperLib.Dynamics.fastMelnikovU
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (barkleyQfProfile r (barkleyD0 r)) ∧
    0 < barkleyMtildeF r := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hub_mem := barkleyUb_mem_Ioo hr
  have hub_gt : 13 / 10 < barkleyUb r := by
    have hu13 : (13 / 10 : ℝ) ∈ Ioo (6 / 5 : ℝ) (4 / 3) := by norm_num
    have hanti := strictAntiOn_barkleyUb hr (bijOn_barkleyRFromU.mapsTo hu13)
      (by rw [barkleyRFromU_def]; linarith)
    rwa [barkleyUb_barkleyRFromU hu13] at hanti
  have hSf_lt : Real.sqrt (r / (r + 1 / 10)) < 19 / 20 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 20)]
    refine Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith)) ?_
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hqf_diff_lt : barkleyQfPlus r - 2 * barkleyQfMinus r < 37 / 20 := by
    have : barkleyQfPlus r - 2 * barkleyQfMinus r = 3 * Real.sqrt (r / (r + 1 / 10)) - 1 := by
      rw [barkleyQfPlus_def, barkleyQfMinus_def]; ring
    linarith
  have hqb_diff_eq : barkleyQbPlus r - 2 * barkleyQbMinus r =
      (14 - 11 * barkleyUb r) / (2 * (barkleyUb r - 1)) := by
    have h3 : barkleyQbPlus r - 2 * barkleyQbMinus r = 3 * (barkleyQbPlus r - 1) - 1 := by
      rw [barkleyQbPlus_def, barkleyQbMinus_def]; ring
    rw [h3, barkleyQbPlus_sub_one_eq hr]
    have hu1 : barkleyUb r - 1 ≠ 0 := by linarith
    field_simp [hu1]; ring
  have hsum_pos := (barkleyD0_pos hr).1
  have hu1_pos : 0 < barkleyUb r - 1 := by linarith
  have hsum_lt : (barkleyQfPlus r - 2 * barkleyQfMinus r) +
      (barkleyQbPlus r - 2 * barkleyQbMinus r) <
      (103 - 73 * barkleyUb r) / (20 * (barkleyUb r - 1)) := by
    have hrew : (37 / 20 : ℝ) + (14 - 11 * barkleyUb r) / (2 * (barkleyUb r - 1)) =
        (103 - 73 * barkleyUb r) / (20 * (barkleyUb r - 1)) := by
      field_simp [hu1_pos.ne']; ring
    rw [hqb_diff_eq, ← hrew]; linarith
  have h103_pos : 0 < 103 - 73 * barkleyUb r := by linarith [hub_mem.2]
  have hratio_gt : (14 / 27 : ℝ) *
      ((barkleyQfPlus r - 2 * barkleyQfMinus r) + (barkleyQbPlus r - 2 * barkleyQbMinus r)) <
      2 - barkleyUb r := by
    have hpoly : 0 < (10 * barkleyUb r - 13) * (194 - 54 * barkleyUb r) :=
      mul_pos (by linarith) (by linarith [hub_mem.2])
    have hfrac : (14 / 27 : ℝ) * ((103 - 73 * barkleyUb r) / (20 * (barkleyUb r - 1))) <
        2 - barkleyUb r := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact lt_trans (mul_lt_mul_of_pos_left hsum_lt (by norm_num)) hfrac
  have h8r_lt : 8 * r < 9 * barkleyD0 r := by
    rw [barkleyD0_def]
    have hsq : (14 / 27 : ℝ) ^ 2 *
        ((barkleyQfPlus r - 2 * barkleyQfMinus r) +
          (barkleyQbPlus r - 2 * barkleyQbMinus r)) ^ 2 < (2 - barkleyUb r) ^ 2 := by
      rw [← mul_pow]
      exact sq_lt_sq' (by nlinarith [hub_mem.2]) hratio_gt
    have hden_pos : 0 < (r + 1 / 10) *
        ((barkleyQfPlus r - 2 * barkleyQfMinus r) +
          (barkleyQbPlus r - 2 * barkleyQbMinus r)) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_pos hsum_pos)
    rw [mul_div_assoc', lt_div_iff₀ hden_pos]
    have hr_prod : 8 * r * (r + 1 / 10) < 8 * (253 / 350) * (253 / 350 + 1 / 10) := by
      nlinarith
    nlinarith [sq_pos_of_pos hsum_pos]
  have hmu_pos := (fastMelnikovU_barkleyQfProfile_pos_iff hr).mpr h8r_lt
  have hqf_pos : 0 < barkleyQfPlus r :=
    by linarith [(barkleyQbPlus_bounds hr).1, (barkleyQbPlus_bounds hr).2.1]
  refine ⟨hmu_pos, ?_⟩
  rw [barkleyMtildeF_def]
  exact mul_pos (div_pos hD₀ (sq_pos_of_pos hqf_pos)) hmu_pos

/-- **Analytic single-twisted large-$r$ regime.** For every $r > 2$, $9 D_0(r) < 8 r$, so both
`PaperLib.Dynamics.fastMelnikovU ... (barkleyQfProfile ...)` and `barkleyMtildeF r` are strictly
negative. -/
theorem fastMelnikovU_barkleyQfProfile_neg_of_gt_two {r : ℝ} (hr : 2 < r) :
    PaperLib.Dynamics.fastMelnikovU
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (barkleyQfProfile r (barkleyD0 r)) < 0 ∧
    barkleyMtildeF r < 0 := by
  have hr23 : 2 / 3 < r := by linarith
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr23).2
  have hub_mem := barkleyUb_mem_Ioo hr23
  have hub_lt : barkleyUb r < 5 / 4 := by
    have hu54 : (5 / 4 : ℝ) ∈ Ioo (6 / 5 : ℝ) (4 / 3) := by norm_num
    have hanti := strictAntiOn_barkleyUb (bijOn_barkleyRFromU.mapsTo hu54) hr23
      (by rw [barkleyRFromU_def]; linarith)
    rwa [barkleyUb_barkleyRFromU hu54] at hanti
  have hqb_diff_gt : 1 / 2 < barkleyQbPlus r - 2 * barkleyQbMinus r := by
    have h3 : barkleyQbPlus r - 2 * barkleyQbMinus r = 3 * (barkleyQbPlus r - 1) - 1 := by
      rw [barkleyQbPlus_def, barkleyQbMinus_def]; ring
    rw [h3, barkleyQbPlus_sub_one_eq hr23]
    have hu1 : 0 < 2 * (barkleyUb r - 1) := by linarith [hub_mem.1]
    rw [lt_sub_iff_add_lt, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      mul_div_assoc', lt_div_iff₀ hu1]
    linarith
  have hqf_diff_gt : 1 < barkleyQfPlus r - 2 * barkleyQfMinus r := by
    have hSf_gt : 2 / 3 < Real.sqrt (r / (r + 1 / 10)) := by
      rw [show (2 / 3 : ℝ) = Real.sqrt (4 / 9) by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by rw [lt_div_iff₀ (by linarith)]; linarith)
    have : barkleyQfPlus r - 2 * barkleyQfMinus r = 3 * Real.sqrt (r / (r + 1 / 10)) - 1 := by
      rw [barkleyQfPlus_def, barkleyQfMinus_def]; ring
    linarith
  have hD₀_lt_one : barkleyD0 r < 1 := by
    rw [barkleyD0_def, div_lt_one (mul_pos (by linarith) (sq_pos_of_pos (barkleyD0_pos hr23).1))]
    have hnum : 2 * (2 - barkleyUb r) ^ 2 < 2 * (4 / 5) ^ 2 := by nlinarith [hub_mem.1, hub_mem.2]
    have hden : (2 : ℝ) * (3 / 2) ^ 2 < (r + 1 / 10) *
        ((barkleyQfPlus r - 2 * barkleyQfMinus r) +
          (barkleyQbPlus r - 2 * barkleyQbMinus r)) ^ 2 := by nlinarith
    linarith
  have hmu_neg := (fastMelnikovU_barkleyQfProfile_neg_iff hr23).mpr (by linarith)
  have hqf_pos : 0 < barkleyQfPlus r :=
    by linarith [(barkleyQbPlus_bounds hr23).1, (barkleyQbPlus_bounds hr23).2.1]
  exact ⟨hmu_neg, by
    rw [barkleyMtildeF_def]
    exact mul_neg_of_pos_of_neg (div_pos hD₀ (sq_pos_of_pos hqf_pos)) hmu_neg⟩

end Papers.arxiv_2502_08349
