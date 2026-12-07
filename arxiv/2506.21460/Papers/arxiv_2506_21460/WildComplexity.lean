module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Wainwright, "Wild refitting for
   black box prediction", arXiv:2506.21460 (v1), https://arxiv.org/abs/2506.21460. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21460.Defs
public import PaperLib.Probability.Concentration.RademacherConvex

/-!
# Wild Refitting, Wild Complexity, Concavity, and Deterministic Pilot Reductions

This module formalizes, under standard Lean axioms, the wild refitting procedure, wild optimism,
wild noise complexity, the identity relating wild optimism to wild complexity at the refitted
distance, monotonicity and zero-radius collapse of wild refits with respect to the wild noise
scale, concavity and non-increasing slope of the wild complexity over convex function classes,
signed-noise norm invariances, projected and idealized Rademacher complexities (together with their
Lipschitz continuity in the noise vector), and the deterministic pilot-error bounds from Martin J.
Wainwright, *"Wild refitting for black box prediction"* (`arXiv:2506.21460v2`).

## Main declarations

- Wild refitting, wild optimism, and wild complexity:
  `Papers.arxiv_2506_21460.wildResidual`, `Papers.arxiv_2506_21460.wildNoise`,
  `Papers.arxiv_2506_21460.wildResponse`, `Papers.arxiv_2506_21460.wildOptimism`,
  `Papers.arxiv_2506_21460.wildLinearForm`, `Papers.arxiv_2506_21460.wildComplexity`,
  `Papers.arxiv_2506_21460.wildComplexity_nonneg`,
  `Papers.arxiv_2506_21460.wildComplexity_zero`,
  `Papers.arxiv_2506_21460.wildComplexity_mono`,
  `Papers.arxiv_2506_21460.wildOptimism_eq_wildComplexity`,
  `Papers.arxiv_2506_21460.wildComplexity_eq_zero_of_empNorm_wildRefit_eq_zero`,
  `Papers.arxiv_2506_21460.empNorm_wildRefit_mono`.
- Concavity and slope monotonicity of wild complexity:
  `Papers.arxiv_2506_21460.concaveOn_wildComplexity`,
  `Papers.arxiv_2506_21460.wildComplexity_div_antitone`,
  `Papers.arxiv_2506_21460.wildComplexity_mul_le_of_ge_one`.
- Signed noise, projected and idealized complexities, pilot error, and continuity:
  `Papers.arxiv_2506_21460.signedNoise`,
  `Papers.arxiv_2506_21460.projOptimism`,
  `Papers.arxiv_2506_21460.trueOptimism_eq_projOptimism_add`,
  `Papers.arxiv_2506_21460.projNoiseComplexity`,
  `Papers.arxiv_2506_21460.projRademacherComplexity`,
  `Papers.arxiv_2506_21460.idealWildComplexity`,
  `Papers.arxiv_2506_21460.probDeviationTerm`,
  `Papers.arxiv_2506_21460.pilotError`,
  `Papers.arxiv_2506_21460.pilotError_le_empNorm_mul`,
  `Papers.arxiv_2506_21460.projRademacherComplexity_le_idealWildComplexity_add`,
  `Papers.arxiv_2506_21460.idealWildComplexity_le_wildComplexity_add_pilotError`,
  `Papers.arxiv_2506_21460.idealWildComplexity_two_mul_le_wildOptimism_add_pilotError`,
  `Papers.arxiv_2506_21460.idealWildComplexity_two_mul_le_wildOptimism_add_pilotError_of_eq`,
  `Papers.arxiv_2506_21460.lipschitz_vecEmpNorm`,
  `Papers.arxiv_2506_21460.continuous_vecEmpNorm`,
  `Papers.arxiv_2506_21460.lipschitz_vecInfNorm`,
  `Papers.arxiv_2506_21460.continuous_vecInfNorm`,
  `Papers.arxiv_2506_21460.continuous_projNoiseComplexity`,
  `Papers.arxiv_2506_21460.continuous_projRademacherComplexity`,
  `Papers.arxiv_2506_21460.continuous_projNoiseComplexity_comp`,
  `Papers.arxiv_2506_21460.continuous_projRademacherComplexity_comp`,
  `Papers.arxiv_2506_21460.continuous_idealWildComplexity_comp`,
  `Papers.arxiv_2506_21460.continuous_probDeviationTerm`,
  `Papers.arxiv_2506_21460.abs_empNorm_sub_empNorm_le`,
  `Papers.arxiv_2506_21460.abs_apply_le_sqrt_mul_empNorm`,
  `Papers.arxiv_2506_21460.continuous_empNorm_constrainedLeastSquares`,
  `Papers.arxiv_2506_21460.continuous_eval_constrainedLeastSquares`.

## Source correspondence

- `final_wild_refitting.tex` (`arXiv:2506.21460v2`):
  - Section 2.3: wild refitting residuals, wild
    noise, wild responses, and wild optimism.
  - Section 3.1.1: coordinatewise sign-symmetry representation of
    observation noise.
  - Section 3.1.2 and
    Section 7: wild noise complexity, Lemma 1
    (`wildOptimism_eq_wildComplexity`), zero-radius collapse, and monotonicity of the wild refit
    distance in the noise scale $\rho$.
  - Section 3.2: high-probability deviation term
    and pilot estimation error functional.
  - Section 5.1 and Section 5.2: projected optimism, localized noise and Rademacher complexities
    (and their continuity on $\mathbb{R}^n$), idealized wild complexity, and Lemma 4 bounding
    idealized wild complexity via wild optimism and pilot error.
  - Section 5.2.2 and Section 5.3.3:
    Lemma 7 (`concaveOn_wildComplexity`, `wildComplexity_div_antitone`,
    `wildComplexity_mul_le_of_ge_one`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2506_21460

/-! ### 1. Wild refitting, wild optimism, and wild complexity -/

/-- The wild refitting residual $\widetilde{w}_i = y_i - \widetilde{f}(x_i)$ computed from the
response vector $y$ and recentering predictor $\widetilde{f}$. -/
def wildResidual {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (ftil : X → ℝ)
    (i : Fin n) : ℝ :=
  y i - ftil (x i)

/-- The symmetrized wild noise coordinate $w^{\mathrm{wild}}_{\rho, i} =
\rho \varepsilon_i \widetilde{w}_i$ at noise scale $\rho$ and Rademacher realization
$\varepsilon \in \{\pm 1\}^n$. -/
noncomputable def wildNoise {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (ftil : X → ℝ) (ρ : ℝ) (ε : Fin n → Bool) (i : Fin n) : ℝ :=
  ρ * ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i

/-- The wild response coordinate $y^{\mathrm{wild}}_i =
\widehat{f}(x_i) + \rho \varepsilon_i \widetilde{w}_i$ recentered at $\widehat{f}$. -/
noncomputable def wildResponse {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (fhat ftil : X → ℝ) (ρ : ℝ) (ε : Fin n → Bool) (i : Fin n) : ℝ :=
  fhat (x i) + wildNoise x y ftil ρ ε i

/-- The wild optimism $\mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) =
\frac{1}{n} \sum_{i=1}^n \varepsilon_i \widetilde{w}_i
(\widehat{f}^{\mathrm{wild}}(x_i) - \widehat{f}(x_i))$. -/
noncomputable def wildOptimism {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (fhat ftil fwild : X → ℝ) (ε : Fin n → Bool) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i *
      (fwild (x i) - fhat (x i))

/-- The linear functional
$f \mapsto \frac{1}{n} \sum_{i=1}^n \varepsilon_i \widetilde{w}_i (f(x_i) - \widehat{f}(x_i))$
whose supremum over $\mathbb{B}_r(\widehat{f})$ defines the wild complexity $W_n(r)$. -/
noncomputable def wildLinearForm {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (fhat ftil : X → ℝ) (ε : Fin n → Bool) (f : X → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i *
      (f (x i) - fhat (x i))

/-- The wild noise complexity
$W_n(r) = \sup_{f \in \mathbb{B}_r(\widehat{f})} \frac{1}{n} \sum_{i=1}^n \varepsilon_i
\widetilde{w}_i (f(x_i) - \widehat{f}(x_i))$. -/
noncomputable def wildComplexity {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil : X → ℝ) (ε : Fin n → Bool) (r : ℝ) : ℝ :=
  sSup (wildLinearForm x y fhat ftil ε '' empBall x F fhat r)

/-- `wildOptimism` coincides with `wildLinearForm` evaluated at the wild refit `fwild`. -/
theorem wildOptimism_eq_wildLinearForm {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (fhat ftil fwild : X → ℝ) (ε : Fin n → Bool) :
    wildOptimism x y fhat ftil fwild ε = wildLinearForm x y fhat ftil ε fwild :=
  rfl

/-- `wildLinearForm` expressed as an empirical inner product `empInnerVec`. -/
theorem wildLinearForm_eq_empInnerVec {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (fhat ftil : X → ℝ) (ε : Fin n → Bool) (f : X → ℝ) :
    wildLinearForm x y fhat ftil ε f =
      empInnerVec x
        (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i)
        (f - fhat) :=
  rfl

/-- `wildLinearForm` vanishes at the ball center `fhat`. -/
@[simp]
theorem wildLinearForm_self {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (fhat ftil : X → ℝ) (ε : Fin n → Bool) :
    wildLinearForm x y fhat ftil ε fhat = 0 := by
  simp [wildLinearForm]

/-- Cauchy–Schwarz upper bound on `|wildLinearForm x y fhat ftil ε f|`. -/
theorem abs_wildLinearForm_le {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (fhat ftil : X → ℝ) (ε : Fin n → Bool) (f : X → ℝ) :
    |wildLinearForm x y fhat ftil ε f| ≤
      vecEmpNorm (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i) *
        empNorm x (f - fhat) := by
  rw [wildLinearForm_eq_empInnerVec]
  exact abs_empInnerVec_le_vecEmpNorm_mul x _ (f - fhat)

/-- The image of `empBall x F fhat r` under `wildLinearForm` is bounded above for every radius
$r \in \mathbb{R}$. -/
theorem bddAbove_wildLinearForm_image_empBall {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (y : Fin n → ℝ) (fhat ftil : X → ℝ) (ε : Fin n → Bool) (r : ℝ) :
    BddAbove (wildLinearForm x y fhat ftil ε '' empBall x F fhat r) := by
  refine ⟨vecEmpNorm (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i) *
    max r 0, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  calc
    wildLinearForm x y fhat ftil ε f
        ≤ |wildLinearForm x y fhat ftil ε f| := le_abs_self _
    _ ≤ vecEmpNorm (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i) *
          empNorm x (f - fhat) := abs_wildLinearForm_le x y fhat ftil ε f
    _ ≤ vecEmpNorm (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i) *
          max r 0 :=
        mul_le_mul_of_nonneg_left (hf.2.trans (le_max_left r 0)) (vecEmpNorm_nonneg _)

/-- For any $f \in \mathbb{B}_r(\widehat{f})$, its wild linear form value is bounded above by the
wild complexity $W_n(r)$. -/
theorem wildLinearForm_le_wildComplexity {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {y : Fin n → ℝ} {fhat ftil f : X → ℝ} {ε : Fin n → Bool} {r : ℝ}
    (hf : f ∈ empBall x F fhat r) :
    wildLinearForm x y fhat ftil ε f ≤ wildComplexity x F y fhat ftil ε r :=
  le_csSup (bddAbove_wildLinearForm_image_empBall x F y fhat ftil ε r) ⟨f, hf, rfl⟩

/-- If $\widehat{f} \in \mathcal{F}$ and $r \ge 0$, the wild complexity $W_n(r)$ is non-negative. -/
theorem wildComplexity_nonneg {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {y : Fin n → ℝ} {fhat ftil : X → ℝ} {ε : Fin n → Bool} {r : ℝ}
    (hfhat : fhat ∈ F) (hr : 0 ≤ r) :
    0 ≤ wildComplexity x F y fhat ftil ε r := by
  rw [← wildLinearForm_self x y fhat ftil ε]
  exact wildLinearForm_le_wildComplexity (self_mem_empBall hfhat hr)

/-- At radius $r = 0$, the wild complexity $W_n(0)$ equals $0$ whenever $\widehat{f} \in
\mathcal{F}$. -/
@[simp]
theorem wildComplexity_zero {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {y : Fin n → ℝ} {fhat ftil : X → ℝ} {ε : Fin n → Bool} (hfhat : fhat ∈ F) :
    wildComplexity x F y fhat ftil ε 0 = 0 := by
  apply le_antisymm
  · refine csSup_le ⟨0, fhat, self_mem_empBall hfhat le_rfl, wildLinearForm_self _ _ _ _ _⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have hnorm0 : empNorm x (f - fhat) = 0 := le_antisymm hf.2 (empNorm_nonneg x (f - fhat))
    have hle := abs_wildLinearForm_le x y fhat ftil ε f
    rw [hnorm0, mul_zero] at hle
    exact (le_abs_self _).trans hle
  · exact wildComplexity_nonneg hfhat le_rfl

/-- Monotonicity of the wild complexity $W_n(r)$ in the radius $r \ge 0$ when
$\widehat{f} \in \mathcal{F}$. -/
theorem wildComplexity_mono {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {y : Fin n → ℝ} {fhat ftil : X → ℝ} {ε : Fin n → Bool} {r₁ r₂ : ℝ}
    (hfhat : fhat ∈ F) (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    wildComplexity x F y fhat ftil ε r₁ ≤ wildComplexity x F y fhat ftil ε r₂ :=
  csSup_le_csSup (bddAbove_wildLinearForm_image_empBall x F y fhat ftil ε r₂)
    ⟨0, fhat, self_mem_empBall hfhat hr₁, wildLinearForm_self _ _ _ _ _⟩
    (Set.image_mono (empBall_mono h12))

/-! ### 2. Wild optimism to wild complexity and wild-scale monotonicity -/

private lemma wild_leastSquares_obj_eq {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (fhat ftil g : X → ℝ) (ρ : ℝ) (ε : Fin n → Bool) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (wildResponse x y fhat ftil ρ ε i - g (x i)) ^ 2 =
      empNormSq x (g - fhat) - 2 * ρ * wildLinearForm x y fhat ftil ε g +
        (n : ℝ)⁻¹ * ∑ i : Fin n, (wildNoise x y ftil ρ ε i) ^ 2 := by
  have hemp : empNormSq x (g - fhat) = (n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i) - fhat (x i)) ^ 2 := rfl
  rw [hemp]
  unfold wildLinearForm wildResponse wildNoise
  have hsum :
      ∑ i : Fin n,
          (fhat (x i) + ρ * ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i -
            g (x i)) ^ 2 =
        (∑ i : Fin n, (g (x i) - fhat (x i)) ^ 2) -
          2 * ρ * (∑ i : Fin n,
            ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i *
              (g (x i) - fhat (x i))) +
          ∑ i : Fin n,
            (ρ * ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- For any positive wild noise scale $\rho > 0$ and any constrained least-squares wild refit
$\widehat{f}^{\mathrm{wild}}$ on $y^{\mathrm{wild}}$, the wild optimism equals the wild complexity
at radius $\|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n$:
$\mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) =
W_n(\|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n)$. -/
theorem wildOptimism_eq_wildComplexity {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil fwild : X → ℝ) (ρ : ℝ) (ε : Fin n → Bool) (hρ : 0 < ρ)
    (hwild : IsConstrainedLeastSquaresEst x F (wildResponse x y fhat ftil ρ ε) fwild) :
    wildOptimism x y fhat ftil fwild ε =
      wildComplexity x F y fhat ftil ε (empNorm x (fwild - fhat)) := by
  set rwild : ℝ := empNorm x (fwild - fhat)
  have hfwild_ball : fwild ∈ empBall x F fhat rwild := ⟨hwild.1, le_rfl⟩
  apply le_antisymm
  · rw [wildOptimism_eq_wildLinearForm]
    exact wildLinearForm_le_wildComplexity hfwild_ball
  · refine csSup_le ⟨wildLinearForm x y fhat ftil ε fwild, fwild, hfwild_ball, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have hmin := hwild.2 f hf.1
    rw [wild_leastSquares_obj_eq, wild_leastSquares_obj_eq] at hmin
    have hnormSq : empNormSq x (f - fhat) ≤ empNormSq x (fwild - fhat) := by
      rw [← empNorm_sq, ← empNorm_sq]
      exact pow_le_pow_left₀ (empNorm_nonneg x (f - fhat)) hf.2 2
    have h2ρ : 0 < 2 * ρ := by linarith
    have hmul : (2 * ρ) * wildLinearForm x y fhat ftil ε f ≤
        (2 * ρ) * wildLinearForm x y fhat ftil ε fwild := by linarith
    exact le_of_mul_le_mul_left hmul h2ρ

/-- Over a convex function class $\mathcal{F}$ containing $\widehat{f}$ with $n > 0$ and
$\rho > 0$, if a constrained least-squares wild refit $\widehat{f}^{\mathrm{wild}}$ satisfies
$\|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n = 0$, then the wild complexity $W_n(r)$ vanishes
for every radius $r \ge 0$. -/
theorem wildComplexity_eq_zero_of_empNorm_wildRefit_eq_zero {X : Type*} {n : ℕ} (hn : 0 < n)
    {x : Fin n → X} {F : Set (X → ℝ)} {y : Fin n → ℝ} {fhat ftil fwild : X → ℝ}
    {ρ : ℝ} {ε : Fin n → Bool} (hF : Convex ℝ F) (hfhat : fhat ∈ F) (hρ : 0 < ρ)
    (hwild : IsConstrainedLeastSquaresEst x F (wildResponse x y fhat ftil ρ ε) fwild)
    (hzero : empNorm x (fwild - fhat) = 0) {r : ℝ} (hr : 0 ≤ r) :
    wildComplexity x F y fhat ftil ε r = 0 := by
  have hpt : ∀ i : Fin n, fwild (x i) = fhat (x i) := fun i ↦
    sub_eq_zero.mp ((empNorm_eq_zero_iff hn).mp hzero i)
  apply le_antisymm ?_ (wildComplexity_nonneg hfhat hr)
  refine csSup_le ⟨0, fhat, self_mem_empBall hfhat hr, wildLinearForm_self x y fhat ftil ε⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  have hvar := variational_ineq_of_isConstrainedLeastSquaresEst hF hwild hf.1
  have hrew :
      (n : ℝ)⁻¹ * ∑ i : Fin n,
          (wildResponse x y fhat ftil ρ ε i - fwild (x i)) * (f (x i) - fwild (x i)) =
        ρ * wildLinearForm x y fhat ftil ε f := by
    unfold wildResponse wildNoise wildLinearForm
    have hsum :
        ∑ i : Fin n,
            (fhat (x i) + ρ * ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i -
              fwild (x i)) * (f (x i) - fwild (x i)) =
          ρ * ∑ i : Fin n,
            ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i *
              (f (x i) - fhat (x i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hpt i]
      ring
    rw [hsum]
    ring
  rw [hrew] at hvar
  have hmul : ρ * wildLinearForm x y fhat ftil ε f ≤ ρ * 0 := by linarith
  exact le_of_mul_le_mul_left hmul hρ

/-- Monotonicity of the empirical distance $\|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n$ of a
constrained least-squares wild refit over a convex function class $\mathcal{F}$ with respect to the
wild noise scale $0 < \rho_1 \le \rho_2$. -/
theorem empNorm_wildRefit_mono {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {y : Fin n → ℝ} {fhat ftil fwild₁ fwild₂ : X → ℝ} {ρ₁ ρ₂ : ℝ} {ε : Fin n → Bool}
    (hF : Convex ℝ F) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂)
    (hwild₁ : IsConstrainedLeastSquaresEst x F (wildResponse x y fhat ftil ρ₁ ε) fwild₁)
    (hwild₂ : IsConstrainedLeastSquaresEst x F (wildResponse x y fhat ftil ρ₂ ε) fwild₂) :
    empNorm x (fwild₁ - fhat) ≤ empNorm x (fwild₂ - fhat) := by
  rcases hρ.eq_or_lt with rfl | hρ_lt
  · have hzero := empNorm_sub_eq_zero_of_isConstrainedLeastSquaresEst hF hwild₁ hwild₂
    calc
      empNorm x (fwild₁ - fhat)
          ≤ empNorm x (fwild₁ - fwild₂) + empNorm x (fwild₂ - fhat) :=
            empNorm_sub_le x fwild₁ fwild₂ fhat
      _ = empNorm x (fwild₂ - fhat) := by rw [hzero, zero_add]
  · have hmin₁ := hwild₁.2 fwild₂ hwild₂.1
    rw [wild_leastSquares_obj_eq, wild_leastSquares_obj_eq] at hmin₁
    have hmin₂ := hwild₂.2 fwild₁ hwild₁.1
    rw [wild_leastSquares_obj_eq, wild_leastSquares_obj_eq] at hmin₂
    set L₁ : ℝ := wildLinearForm x y fhat ftil ε fwild₁
    set L₂ : ℝ := wildLinearForm x y fhat ftil ε fwild₂
    have hineq₁ : 2 * ρ₁ * (L₂ - L₁) ≤ empNormSq x (fwild₂ - fhat) - empNormSq x (fwild₁ - fhat) :=
      by linarith
    have hineq₂ : empNormSq x (fwild₂ - fhat) - empNormSq x (fwild₁ - fhat) ≤ 2 * ρ₂ * (L₂ - L₁) :=
      by linarith
    have hdiff_ρ : 0 < 2 * (ρ₂ - ρ₁) := by linarith
    have hmul_L : (2 * (ρ₂ - ρ₁)) * 0 ≤ (2 * (ρ₂ - ρ₁)) * (L₂ - L₁) := by linarith
    have hL_nonneg : 0 ≤ L₂ - L₁ := le_of_mul_le_mul_left hmul_L hdiff_ρ
    have hprod_nonneg : 0 ≤ 2 * ρ₁ * (L₂ - L₁) := by positivity
    have hsq_le : (empNorm x (fwild₁ - fhat)) ^ 2 ≤ (empNorm x (fwild₂ - fhat)) ^ 2 := by
      rw [empNorm_sq, empNorm_sq]
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq (empNorm_nonneg x (fwild₂ - fhat))
      (by simpa only [sq] using hsq_le)

/-! ### 3. Concavity and non-increasing slope of wild complexity -/

private lemma wildLinearForm_affine_combination {X : Type*} {n : ℕ} (x : Fin n → X)
    (y : Fin n → ℝ) (fhat ftil f₁ f₂ : X → ℝ) (ε : Fin n → Bool) {α β : ℝ}
    (hαβ : α + β = 1) :
    wildLinearForm x y fhat ftil ε (α • f₁ + β • f₂) =
      α * wildLinearForm x y fhat ftil ε f₁ + β * wildLinearForm x y fhat ftil ε f₂ := by
  have hsub : (α • f₁ + β • f₂) - fhat = α • (f₁ - fhat) + β • (f₂ - fhat) := by
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      α * f₁ z + β * f₂ z - fhat z = α * f₁ z + β * f₂ z - (α + β) * fhat z := by
        rw [hαβ, one_mul]
      _ = α * (f₁ z - fhat z) + β * (f₂ z - fhat z) := by ring
  rw [wildLinearForm_eq_empInnerVec, hsub, empInnerVec_add_right, empInnerVec_smul_right,
    empInnerVec_smul_right, ← wildLinearForm_eq_empInnerVec, ← wildLinearForm_eq_empInnerVec]

/-- Concavity of the wild complexity: for any convex function class $\mathcal{F}$ containing
$\widehat{f}$, the function $r \mapsto W_n(r)$ is concave on $[0, \infty)$. -/
theorem concaveOn_wildComplexity {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil : X → ℝ) (ε : Fin n → Bool)
    (hF : Convex ℝ F) (hfhat : fhat ∈ F) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (wildComplexity x F y fhat ftil ε) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro s hs t ht α β hα hβ hαβ
  simp only [Set.mem_Ici] at hs ht
  simp only [smul_eq_mul]
  set r : ℝ := α * s + β * t
  have hr : 0 ≤ r := add_nonneg (mul_nonneg hα hs) (mul_nonneg hβ ht)
  have hpoint : ∀ fs ∈ empBall x F fhat s, ∀ ft ∈ empBall x F fhat t,
      α * wildLinearForm x y fhat ftil ε fs + β * wildLinearForm x y fhat ftil ε ft ≤
        wildComplexity x F y fhat ftil ε r := by
    intro fs hfs ft hft
    have hfr_mem : α • fs + β • ft ∈ empBall x F fhat r := by
      refine ⟨hF hfs.1 hft.1 hα hβ hαβ, ?_⟩
      have hsub : (α • fs + β • ft) - fhat = α • (fs - fhat) + β • (ft - fhat) := by
        ext z
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          α * fs z + β * ft z - fhat z = α * fs z + β * ft z - (α + β) * fhat z := by
            rw [hαβ, one_mul]
          _ = α * (fs z - fhat z) + β * (ft z - fhat z) := by ring
      calc
        empNorm x ((α • fs + β • ft) - fhat)
            = empNorm x (α • (fs - fhat) + β • (ft - fhat)) := by rw [hsub]
        _ ≤ empNorm x (α • (fs - fhat)) + empNorm x (β • (ft - fhat)) :=
            empNorm_add_le x _ _
        _ = α * empNorm x (fs - fhat) + β * empNorm x (ft - fhat) := by
            rw [empNorm_smul, empNorm_smul, abs_of_nonneg hα, abs_of_nonneg hβ]
        _ ≤ α * s + β * t :=
            add_le_add (mul_le_mul_of_nonneg_left hfs.2 hα) (mul_le_mul_of_nonneg_left hft.2 hβ)
    rw [← wildLinearForm_affine_combination x y fhat ftil fs ft ε hαβ]
    exact wildLinearForm_le_wildComplexity hfr_mem
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hβ1 : β = 1 := by linarith
    subst hβ1
    dsimp only [r]
    simp only [zero_mul, zero_add, one_mul]
    exact le_rfl
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · have hα1 : α = 1 := by linarith
    subst hα1
    dsimp only [r]
    simp only [zero_mul, add_zero, one_mul]
    exact le_rfl
  have h1 : ∀ ft ∈ empBall x F fhat t,
      α * wildComplexity x F y fhat ftil ε s + β * wildLinearForm x y fhat ftil ε ft ≤
        wildComplexity x F y fhat ftil ε r := by
    intro ft hft
    have hsup_s :
        wildComplexity x F y fhat ftil ε s ≤
          (wildComplexity x F y fhat ftil ε r - β * wildLinearForm x y fhat ftil ε ft) / α := by
      refine csSup_le ⟨0, fhat, self_mem_empBall hfhat hs, wildLinearForm_self _ _ _ _ _⟩ ?_
      rintro _ ⟨fs, hfs, rfl⟩
      rw [le_div_iff₀ hα_pos]
      linarith [hpoint fs hfs ft hft]
    have hmul := (le_div_iff₀ hα_pos).mp hsup_s
    linarith
  have hsup_t :
      wildComplexity x F y fhat ftil ε t ≤
        (wildComplexity x F y fhat ftil ε r - α * wildComplexity x F y fhat ftil ε s) / β := by
    refine csSup_le ⟨0, fhat, self_mem_empBall hfhat ht, wildLinearForm_self _ _ _ _ _⟩ ?_
    rintro _ ⟨ft, hft, rfl⟩
    rw [le_div_iff₀ hβ_pos]
    linarith [h1 ft hft]
  have hmul := (le_div_iff₀ hβ_pos).mp hsup_t
  linarith

/-- Non-increasing secant slope of the wild complexity: for any convex function class $\mathcal{F}$
containing $\widehat{f}$ and any $0 < t \le s$, $\frac{W_n(s)}{s} \le \frac{W_n(t)}{t}$. -/
theorem wildComplexity_div_antitone {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil : X → ℝ) (ε : Fin n → Bool)
    (hF : Convex ℝ F) (hfhat : fhat ∈ F) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    wildComplexity x F y fhat ftil ε s / s ≤ wildComplexity x F y fhat ftil ε t / t := by
  have hs : 0 < s := ht.trans_le hts
  have hconc := (concaveOn_wildComplexity x F y fhat ftil ε hF hfhat).2
    (Set.mem_Ici.mpr hs.le) (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    (div_nonneg ht.le hs.le) (sub_nonneg.mpr ((div_le_one hs).mpr hts))
    (add_sub_cancel (t / s) (1 : ℝ))
  simp only [smul_eq_mul, mul_zero, add_zero, wildComplexity_zero hfhat] at hconc
  rw [div_mul_cancel₀ t hs.ne'] at hconc
  rw [div_le_div_iff₀ hs ht]
  have hmul := mul_le_mul_of_nonneg_right hconc hs.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hs.ne'] at hmul
  linarith

/-- Sub-homogeneity of the wild complexity over a convex function class $\mathcal{F}$: for any
$c \ge 1$ and $r \ge 0$, $W_n(c r) \le c W_n(r)$. -/
theorem wildComplexity_mul_le_of_ge_one {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil : X → ℝ) (ε : Fin n → Bool)
    (hF : Convex ℝ F) (hfhat : fhat ∈ F) {c r : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r) :
    wildComplexity x F y fhat ftil ε (c * r) ≤ c * wildComplexity x F y fhat ftil ε r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [wildComplexity_zero hfhat]
  have hcr : r ≤ c * r := le_mul_of_one_le_left hr_pos.le hc
  have hcr_pos : 0 < c * r := hr_pos.trans_le hcr
  have hdiv := wildComplexity_div_antitone x F y fhat ftil ε hF hfhat hr_pos hcr
  rw [div_le_iff₀ hcr_pos] at hdiv
  calc
    wildComplexity x F y fhat ftil ε (c * r)
        ≤ wildComplexity x F y fhat ftil ε r / r * (c * r) := hdiv
    _ = c * wildComplexity x F y fhat ftil ε r := by
        field_simp [hr_pos.ne']

/-! ### 4. Signed noise, projected and idealized complexities, pilot error, and continuity -/

/-- Coordinatewise signed noise vector $w_i = \varepsilon_{w, i} w_{\mathrm{mag}, i}$ obtained by
multiplying a baseline vector by Rademacher signs. -/
def signedNoise {n : ℕ} (wMag : Fin n → ℝ) (εw : Fin n → Bool) (i : Fin n) : ℝ :=
  ProbabilityTheory.rademacherSign (εw i) * wMag i

/-- Coordinatewise absolute value invariance under `signedNoise`. -/
@[simp]
theorem abs_signedNoise {n : ℕ} (wMag : Fin n → ℝ) (εw : Fin n → Bool) (i : Fin n) :
    |signedNoise wMag εw i| = |wMag i| := by
  dsimp [signedNoise]
  rw [abs_mul, ProbabilityTheory.abs_rademacherSign, one_mul]

/-- Coordinatewise square invariance under `signedNoise`. -/
@[simp]
theorem sq_signedNoise {n : ℕ} (wMag : Fin n → ℝ) (εw : Fin n → Bool) (i : Fin n) :
    (signedNoise wMag εw i) ^ 2 = (wMag i) ^ 2 := by
  dsimp [signedNoise]
  rw [mul_pow, ProbabilityTheory.rademacherSign_sq, one_mul]

/-- Invariance of the vector $\ell_\infty$ norm `vecInfNorm` under `signedNoise`. -/
@[simp]
theorem vecInfNorm_signedNoise {n : ℕ} (wMag : Fin n → ℝ) (εw : Fin n → Bool) :
    vecInfNorm (signedNoise wMag εw) = vecInfNorm wMag := by
  apply le_antisymm
  · rw [vecInfNorm_le_iff (vecInfNorm_nonneg wMag)]
    intro i
    rw [abs_signedNoise]
    exact abs_le_vecInfNorm wMag i
  · rw [vecInfNorm_le_iff (vecInfNorm_nonneg (signedNoise wMag εw))]
    intro i
    rw [← abs_signedNoise wMag εw i]
    exact abs_le_vecInfNorm (signedNoise wMag εw) i

/-- Invariance of the squared vector empirical norm `vecEmpNormSq` under `signedNoise`. -/
@[simp]
theorem vecEmpNormSq_signedNoise {n : ℕ} (wMag : Fin n → ℝ) (εw : Fin n → Bool) :
    vecEmpNormSq (signedNoise wMag εw) = vecEmpNormSq wMag := by
  have h1 : vecEmpNormSq (signedNoise wMag εw) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (signedNoise wMag εw i) ^ 2 := rfl
  have h2 : vecEmpNormSq wMag = (n : ℝ)⁻¹ * ∑ i : Fin n, (wMag i) ^ 2 := rfl
  rw [h1, h2]
  simp only [sq_signedNoise]

/-- Invariance of the vector empirical norm `vecEmpNorm` under `signedNoise`. -/
@[simp]
theorem vecEmpNorm_signedNoise {n : ℕ} (wMag : Fin n → ℝ) (εw : Fin n → Bool) :
    vecEmpNorm (signedNoise wMag εw) = vecEmpNorm wMag := by
  have h1 : vecEmpNorm (signedNoise wMag εw) = Real.sqrt (vecEmpNormSq (signedNoise wMag εw)) := rfl
  have h2 : vecEmpNorm wMag = Real.sqrt (vecEmpNormSq wMag) := rfl
  rw [h1, h2, vecEmpNormSq_signedNoise]

/-- Projected optimism $\mathrm{Opt}^\dagger(\widehat{f}) = \langle w, \widehat{f} - f^\dagger
\rangle_n$ centered at a noiseless projection $f^\dagger$. -/
noncomputable def projOptimism {X : Type*} {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ)
    (fproj fhat : X → ℝ) : ℝ :=
  empInnerVec x w (fhat - fproj)

/-- Decomposition of true optimism around a noiseless projection $f^\dagger$:
$\mathrm{Opt}^\star(\widehat{f}) = \mathrm{Opt}^\dagger(\widehat{f}) +
\langle w, f^\dagger - f^* \rangle_n$. -/
theorem trueOptimism_eq_projOptimism_add {X : Type*} {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ)
    (fstar fproj fhat : X → ℝ) :
    trueOptimism x w fstar fhat =
      projOptimism x w fproj fhat + empInnerVec x w (fproj - fstar) := by
  have htrue : trueOptimism x w fstar fhat = empInnerVec x w (fhat - fstar) := rfl
  rw [htrue, projOptimism, ← empInnerVec_add_right]
  congr 1
  ext z
  simp [sub_add_sub_cancel]

/-- Localized noise complexity
$Z_n(r) = \sup_{f \in \mathbb{B}_r(f^\dagger)} \langle w, f - f^\dagger \rangle_n$ centered at
$f^\dagger$. -/
noncomputable def projNoiseComplexity {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (w : Fin n → ℝ) (fproj : X → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun f : X → ℝ ↦ empInnerVec x w (f - fproj)) '' empBall x F fproj r)

/-- Rademacher-symmetrized localized noise complexity
$Z_n^\varepsilon(r) = \sup_{f \in \mathbb{B}_r(f^\dagger)}
\frac{1}{n} \sum_{i=1}^n \varepsilon_i w_i (f(x_i) - f^\dagger(x_i))$. -/
noncomputable def projRademacherComplexity {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (w : Fin n → ℝ) (fproj : X → ℝ) (ε : Fin n → Bool) (r : ℝ) : ℝ :=
  sSup ((fun f : X → ℝ ↦
    empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * w i) (f - fproj)) ''
      empBall x F fproj r)

/-- Idealized wild complexity
$W_n^{\mathrm{ideal}}(r) = \sup_{f \in \mathbb{B}_r(\widehat{f})}
\frac{1}{n} \sum_{i=1}^n \varepsilon_i w_i (f(x_i) - \widehat{f}(x_i))$ defined with the true noise
vector $w$ in place of the wild residuals $\widetilde{w}$. -/
noncomputable def idealWildComplexity {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (w : Fin n → ℝ) (fhat : X → ℝ) (ε : Fin n → Bool) (r : ℝ) : ℝ :=
  sSup ((fun f : X → ℝ ↦
    empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * w i) (f - fhat)) ''
      empBall x F fhat r)

/-- High-probability concentration deviation term
$H_n(t) = (3 r + \|f^\dagger - f^*\|_n) \frac{2 \|w\|_\infty t}{\sqrt{n}}$. -/
noncomputable def probDeviationTerm {X : Type*} {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ)
    (fstar fproj : X → ℝ) (r t : ℝ) : ℝ :=
  (3 * r + empNorm x (fproj - fstar)) * (2 * vecInfNorm w * t / Real.sqrt (n : ℝ))

/-- Pilot estimation error functional
$A_n(\widetilde{f}; R) = \sup_{f \in \mathbb{B}_R(\widehat{f})} \frac{1}{n} \sum_{i=1}^n
\varepsilon_i (\widetilde{f}(x_i) - f^*(x_i)) (f(x_i) - \widehat{f}(x_i))$ over the localized ball
$\mathbb{B}_R(\widehat{f})$ of radius $R$. -/
noncomputable def pilotError {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (fstar fhat ftil : X → ℝ) (ε : Fin n → Bool) (R : ℝ) : ℝ :=
  sSup ((fun f : X → ℝ ↦
    empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * (ftil (x i) - fstar (x i)))
      (f - fhat)) '' empBall x F fhat R)

/-- The image of any empirical ball `empBall x F g r` under `f ↦ empInnerVec x u (f - g)` is
bounded above. -/
theorem bddAbove_empInnerVec_image_empBall {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (u : Fin n → ℝ) (g : X → ℝ) (r : ℝ) :
    BddAbove ((fun f : X → ℝ ↦ empInnerVec x u (f - g)) '' empBall x F g r) := by
  refine ⟨vecEmpNorm u * max r 0, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  calc
    empInnerVec x u (f - g) ≤ |empInnerVec x u (f - g)| := le_abs_self _
    _ ≤ vecEmpNorm u * empNorm x (f - g) := abs_empInnerVec_le_vecEmpNorm_mul x u (f - g)
    _ ≤ vecEmpNorm u * max r 0 :=
        mul_le_mul_of_nonneg_left (hf.2.trans (le_max_left r 0)) (vecEmpNorm_nonneg u)

/-- Non-negativity of `pilotError` whenever $\widehat{f} \in \mathcal{F}$ and $R \ge 0$. -/
theorem pilotError_nonneg {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {fstar fhat ftil : X → ℝ} {ε : Fin n → Bool} (hfhat : fhat ∈ F) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ pilotError x F fstar fhat ftil ε R :=
  le_csSup (bddAbove_empInnerVec_image_empBall x F _ fhat R)
    ⟨fhat, self_mem_empBall hfhat hR, by simp [empInnerVec_zero_right]⟩

/-- Cauchy–Schwarz upper bound $A_n(\widetilde{f}; R) \le \|\widetilde{f} - f^*\|_n R$ for the pilot
error functional. -/
theorem pilotError_le_empNorm_mul {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {fstar fhat ftil : X → ℝ} {ε : Fin n → Bool} (hfhat : fhat ∈ F) {R : ℝ} (hR : 0 ≤ R) :
    pilotError x F fstar fhat ftil ε R ≤ empNorm x (ftil - fstar) * R := by
  refine csSup_le ⟨0, fhat, self_mem_empBall hfhat hR, by simp [empInnerVec_zero_right]⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  have hnorm_eq :
      vecEmpNorm (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * (ftil (x i) - fstar (x i))) =
        empNorm x (ftil - fstar) := by
    have h1 : (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * (ftil (x i) - fstar (x i))) =
        signedNoise (fun i ↦ (ftil - fstar) (x i)) ε := rfl
    have h2 : vecEmpNorm (fun i ↦ (ftil - fstar) (x i)) = empNorm x (ftil - fstar) := rfl
    rw [h1, vecEmpNorm_signedNoise, h2]
  calc
    empInnerVec x
        (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * (ftil (x i) - fstar (x i)))
        (f - fhat)
        ≤ |empInnerVec x
            (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * (ftil (x i) - fstar (x i)))
            (f - fhat)| := le_abs_self _
    _ ≤ vecEmpNorm
          (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * (ftil (x i) - fstar (x i))) *
            empNorm x (f - fhat) :=
        abs_empInnerVec_le_vecEmpNorm_mul x _ (f - fhat)
    _ = empNorm x (ftil - fstar) * empNorm x (f - fhat) := by rw [hnorm_eq]
    _ ≤ empNorm x (ftil - fstar) * R :=
        mul_le_mul_of_nonneg_left hf.2 (empNorm_nonneg x (ftil - fstar))

/-- Whenever $\widehat{f} \in \mathcal{F}$, the projected optimism is bounded above by the
localized noise complexity at radius $\|\widehat{f} - f^\dagger\|_n$:
$\mathrm{Opt}^\dagger(\widehat{f}) \le Z_n(\|\widehat{f} - f^\dagger\|_n)$. -/
theorem projOptimism_le_projNoiseComplexity {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {w : Fin n → ℝ} {fproj fhat : X → ℝ} (hfhat : fhat ∈ F) :
    projOptimism x w fproj fhat ≤
      projNoiseComplexity x F w fproj (empNorm x (fhat - fproj)) :=
  le_csSup (bddAbove_empInnerVec_image_empBall x F w fproj _)
    ⟨fhat, ⟨hfhat, le_rfl⟩, rfl⟩

/-- Monotonicity of $r \mapsto Z_n(r)$ for $0 \le r_1 \le r_2$. -/
theorem projNoiseComplexity_mono {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {w : Fin n → ℝ} {fproj : X → ℝ} (hfproj : fproj ∈ F) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    projNoiseComplexity x F w fproj r₁ ≤ projNoiseComplexity x F w fproj r₂ :=
  csSup_le_csSup (bddAbove_empInnerVec_image_empBall x F w fproj r₂)
    ⟨0, fproj, self_mem_empBall hfproj hr₁, by simp [empInnerVec_zero_right]⟩
    (Set.image_mono (empBall_mono h))

/-- Monotonicity of $r \mapsto W_n^{\mathrm{ideal}}(r)$ for $0 \le r_1 \le r_2$. -/
theorem idealWildComplexity_mono {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {w : Fin n → ℝ} {fhat : X → ℝ} {ε : Fin n → Bool} (hfhat : fhat ∈ F) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    idealWildComplexity x F w fhat ε r₁ ≤ idealWildComplexity x F w fhat ε r₂ :=
  csSup_le_csSup (bddAbove_empInnerVec_image_empBall x F _ fhat r₂)
    ⟨0, fhat, self_mem_empBall hfhat hr₁, by simp [empInnerVec_zero_right]⟩
    (Set.image_mono (empBall_mono h))

/-- Pointwise center-shift inequality from $f^\dagger$ to $\widehat{f}$: for any $r \ge 0$ and
$\|\widehat{f} - f^\dagger\|_n \le r'$,
$Z_n^\varepsilon(r) \le W_n^{\mathrm{ideal}}(r + r') +
\frac{1}{n} \sum_{i=1}^n \varepsilon_i w_i (\widehat{f}(x_i) - f^\dagger(x_i))$. -/
theorem projRademacherComplexity_le_idealWildComplexity_add {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} {w : Fin n → ℝ} {fproj fhat : X → ℝ}
    {ε : Fin n → Bool} (hfproj : fproj ∈ F) {r r' : ℝ} (hr : 0 ≤ r)
    (hr' : empNorm x (fhat - fproj) ≤ r') :
    projRademacherComplexity x F w fproj ε r ≤
      idealWildComplexity x F w fhat ε (r + r') +
        empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * w i) (fhat - fproj) := by
  refine csSup_le
    ⟨0, fproj, self_mem_empBall hfproj hr, by simp [empInnerVec_zero_right]⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  have hf_shift : f ∈ empBall x F fhat (r + r') := empBall_subset_empBall_of_shift hr' hf
  have hsplit : f - fproj = (f - fhat) + (fhat - fproj) := by
    ext z
    simp [sub_add_sub_cancel]
  dsimp only
  rw [hsplit, empInnerVec_add_right]
  exact add_le_add
    (le_csSup (bddAbove_empInnerVec_image_empBall x F _ fhat (r + r')) ⟨f, hf_shift, rfl⟩)
    le_rfl

/-- Deterministic decomposition of the idealized wild complexity: for any radius $R \ge 0$ and
additive-noise responses $y_i = f^*(x_i) + w_i$,
$W_n^{\mathrm{ideal}}(R) \le W_n(R) + A_n(\widetilde{f}; R)$. -/
theorem idealWildComplexity_le_wildComplexity_add_pilotError {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (fstar fhat ftil : X → ℝ) (w : Fin n → ℝ)
    (ε : Fin n → Bool) (hfhat : fhat ∈ F) {R : ℝ} (hR : 0 ≤ R) :
    idealWildComplexity x F w fhat ε R ≤
      wildComplexity x F (fun i ↦ fstar (x i) + w i) fhat ftil ε R +
        pilotError x F fstar fhat ftil ε R := by
  refine csSup_le ⟨0, fhat, self_mem_empBall hfhat hR, by simp [empInnerVec_zero_right]⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  set y : Fin n → ℝ := fun i ↦ fstar (x i) + w i
  have hvec :
      (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * w i) =
        (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * wildResidual x y ftil i) +
          (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * (ftil (x i) - fstar (x i))) := by
    ext i
    simp only [Pi.add_apply, wildResidual, y]
    ring
  rw [hvec, empInnerVec_add_left, ← wildLinearForm_eq_empInnerVec]
  exact add_le_add (wildLinearForm_le_wildComplexity hf)
    (le_csSup (bddAbove_empInnerVec_image_empBall x F _ fhat R) ⟨f, hf, rfl⟩)

/-- Deterministic pilot-replacement Cauchy–Schwarz bound: for any $R \ge 0$,
$W_n^{\mathrm{ideal}}(R) \le W_n(R) + \|\widetilde{f} - f^*\|_n R$. -/
theorem idealWildComplexity_le_wildComplexity_add {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (fstar fhat ftil : X → ℝ) (w : Fin n → ℝ)
    (ε : Fin n → Bool) (hfhat : fhat ∈ F) {R : ℝ} (hR : 0 ≤ R) :
    idealWildComplexity x F w fhat ε R ≤
      wildComplexity x F (fun i ↦ fstar (x i) + w i) fhat ftil ε R +
        empNorm x (ftil - fstar) * R :=
  (idealWildComplexity_le_wildComplexity_add_pilotError x F fstar fhat ftil w ε hfhat hR).trans
    (add_le_add_right (pilotError_le_empNorm_mul hfhat hR) _)

/-- Deterministic reduction from idealized wild complexity at radius $2 r$ to wild optimism plus
pilot error whenever $\widehat{f}^{\mathrm{wild}}$ is a constrained least-squares wild refit at
scale $\rho > 0$ satisfying $2 r \le \|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n$:
$W_n^{\mathrm{ideal}}(2 r) \le \mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) +
A_n(\widetilde{f}; 2 r)$. -/
theorem idealWildComplexity_two_mul_le_wildOptimism_add_pilotError {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (fstar fhat ftil fwild : X → ℝ) (w : Fin n → ℝ)
    (ρ : ℝ) (ε : Fin n → Bool) (hfhat : fhat ∈ F) (hρ : 0 < ρ)
    (hwild : IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + w i) fhat ftil ρ ε) fwild)
    {r : ℝ} (hr : 0 ≤ r) (hdom : 2 * r ≤ empNorm x (fwild - fhat)) :
    idealWildComplexity x F w fhat ε (2 * r) ≤
      wildOptimism x (fun i ↦ fstar (x i) + w i) fhat ftil fwild ε +
        pilotError x F fstar fhat ftil ε (2 * r) := by
  have h2r : 0 ≤ 2 * r := by positivity
  calc
    idealWildComplexity x F w fhat ε (2 * r)
        ≤ wildComplexity x F (fun i ↦ fstar (x i) + w i) fhat ftil ε (2 * r) +
            pilotError x F fstar fhat ftil ε (2 * r) :=
          idealWildComplexity_le_wildComplexity_add_pilotError x F fstar fhat ftil w ε hfhat h2r
    _ ≤ wildComplexity x F (fun i ↦ fstar (x i) + w i) fhat ftil ε (empNorm x (fwild - fhat)) +
          pilotError x F fstar fhat ftil ε (2 * r) :=
        add_le_add (wildComplexity_mono hfhat h2r hdom) le_rfl
    _ = wildOptimism x (fun i ↦ fstar (x i) + w i) fhat ftil fwild ε +
          pilotError x F fstar fhat ftil ε (2 * r) := by
        rw [wildOptimism_eq_wildComplexity x F _ fhat ftil fwild ρ ε hρ hwild]

/-- Exact-radius specialization of `idealWildComplexity_two_mul_le_wildOptimism_add_pilotError` when
$\|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n = 2 r$:
$W_n^{\mathrm{ideal}}(2 r) \le \mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) +
A_n(\widetilde{f}; 2 r)$. -/
theorem idealWildComplexity_two_mul_le_wildOptimism_add_pilotError_of_eq {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (fstar fhat ftil fwild : X → ℝ) (w : Fin n → ℝ)
    (ρ : ℝ) (ε : Fin n → Bool) (hfhat : fhat ∈ F) (hρ : 0 < ρ)
    (hwild : IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + w i) fhat ftil ρ ε) fwild)
    {r : ℝ} (hr : 0 ≤ r) (hdom : empNorm x (fwild - fhat) = 2 * r) :
    idealWildComplexity x F w fhat ε (2 * r) ≤
      wildOptimism x (fun i ↦ fstar (x i) + w i) fhat ftil fwild ε +
        pilotError x F fstar fhat ftil ε (2 * r) :=
  idealWildComplexity_two_mul_le_wildOptimism_add_pilotError x F fstar fhat ftil fwild w ρ ε
    hfhat hρ hwild hr hdom.symm.le

/-! ### 5. Lipschitz bounds and continuity of empirical norms and localized complexities -/

private lemma vecEmpNorm_le_pi_norm {n : ℕ} (v : Fin n → ℝ) :
    vecEmpNorm v ≤ ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hv0 : v = 0 := Subsingleton.elim v 0
    have hid : vecEmpNorm (0 : Fin 0 → ℝ) = empNorm (id : Fin 0 → Fin 0) 0 := rfl
    rw [hv0, hid, empNorm_zero]
    exact norm_nonneg _
  · have hsq : (vecEmpNorm v) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [vecEmpNorm_sq]
      have hv : vecEmpNormSq v = (n : ℝ)⁻¹ * ∑ i : Fin n, (v i) ^ 2 := rfl
      rw [hv]
      have hcoord : ∀ i : Fin n, (v i) ^ 2 ≤ ‖v‖ ^ 2 := fun i ↦ by
        rw [← sq_abs (v i), ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
      have hsum : ∑ i : Fin n, (v i) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc
        (n : ℝ)⁻¹ * ∑ i : Fin n, (v i) ^ 2 ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
        _ = ‖v‖ ^ 2 := inv_mul_cancel_left₀ hn_pos.ne' (‖v‖ ^ 2)
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg v) (by simpa only [sq] using hsq)

private lemma abs_vecEmpNorm_sub_le {n : ℕ} (u₁ u₂ : Fin n → ℝ) :
    |vecEmpNorm u₁ - vecEmpNorm u₂| ≤ vecEmpNorm (u₁ - u₂) := by
  have hid : ∀ v : Fin n → ℝ, vecEmpNorm v = empNorm (id : Fin n → Fin n) v := fun _ ↦ rfl
  rw [hid u₁, hid u₂, hid (u₁ - u₂)]
  have h1 : empNorm id u₁ - empNorm id u₂ ≤ empNorm id (u₁ - u₂) := by
    have h := empNorm_sub_le (id : Fin n → Fin n) u₁ u₂ 0
    simp only [sub_zero] at h
    linarith
  have h2 : empNorm id u₂ - empNorm id u₁ ≤ empNorm id (u₁ - u₂) := by
    have h := empNorm_sub_le (id : Fin n → Fin n) u₂ u₁ 0
    simp only [sub_zero, empNorm_sub_comm id u₂ u₁] at h
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- The vector empirical norm `vecEmpNorm` is $1$-Lipschitz with respect to the sup-norm on
`Fin n → ℝ`. -/
theorem lipschitz_vecEmpNorm {n : ℕ} :
    LipschitzWith 1 (vecEmpNorm (n := n)) :=
  LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact (abs_vecEmpNorm_sub_le u₁ u₂).trans (vecEmpNorm_le_pi_norm (u₁ - u₂))

/-- Continuity of the vector empirical norm `vecEmpNorm` on `Fin n → ℝ`. -/
theorem continuous_vecEmpNorm {n : ℕ} :
    Continuous (vecEmpNorm (n := n)) :=
  lipschitz_vecEmpNorm.continuous

/-- The vector $\ell_\infty$ norm `vecInfNorm` is $1$-Lipschitz with respect to the sup-norm on
`Fin n → ℝ`. -/
theorem lipschitz_vecInfNorm {n : ℕ} :
    LipschitzWith 1 (vecInfNorm (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hstep : ∀ a b : Fin n → ℝ, vecInfNorm a - vecInfNorm b ≤ ‖a - b‖ := fun a b ↦ by
    have hle : vecInfNorm a ≤ vecInfNorm b + ‖a - b‖ := by
      rw [vecInfNorm_le_iff (add_nonneg (vecInfNorm_nonneg b) (norm_nonneg _))]
      intro i
      have hcoord : |a i - b i| ≤ ‖a - b‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (a - b) i
      calc
        |a i| = |(a i - b i) + b i| := by ring_nf
        _ ≤ |a i - b i| + |b i| := abs_add_le _ _
        _ ≤ ‖a - b‖ + vecInfNorm b := add_le_add hcoord (abs_le_vecInfNorm b i)
        _ = vecInfNorm b + ‖a - b‖ := add_comm _ _
    linarith
  exact abs_sub_le_iff.mpr ⟨hstep u₁ u₂, (hstep u₂ u₁).trans_eq (norm_sub_rev u₂ u₁)⟩

/-- Continuity of the vector $\ell_\infty$ norm `vecInfNorm` on `Fin n → ℝ`. -/
theorem continuous_vecInfNorm {n : ℕ} :
    Continuous (vecInfNorm (n := n)) :=
  lipschitz_vecInfNorm.continuous

/-- Continuity of `u ↦ projNoiseComplexity x F u fproj r` on `Fin n → ℝ` when $f^\dagger \in
\mathcal{F}$ and $r \ge 0$. -/
theorem continuous_projNoiseComplexity {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    {fproj : X → ℝ} (hfproj : fproj ∈ F) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun u : Fin n → ℝ ↦ projNoiseComplexity x F u fproj r) := by
  have hstep : ∀ u₁ u₂ : Fin n → ℝ,
      projNoiseComplexity x F u₁ fproj r - projNoiseComplexity x F u₂ fproj r ≤
        vecEmpNorm (u₁ - u₂) * r := fun u₁ u₂ ↦ by
    have hle :
        projNoiseComplexity x F u₁ fproj r ≤
          projNoiseComplexity x F u₂ fproj r + vecEmpNorm (u₁ - u₂) * r := by
      refine csSup_le
        ⟨0, fproj, self_mem_empBall hfproj hr, by simp [empInnerVec_zero_right]⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      dsimp only
      have hu : u₁ = (u₁ - u₂) + u₂ := (sub_add_cancel u₁ u₂).symm
      calc
        empInnerVec x u₁ (f - fproj)
            = empInnerVec x (u₁ - u₂) (f - fproj) + empInnerVec x u₂ (f - fproj) := by
              conv_lhs => rw [hu]
              exact empInnerVec_add_left x (u₁ - u₂) u₂ (f - fproj)
        _ ≤ |empInnerVec x (u₁ - u₂) (f - fproj)| +
              projNoiseComplexity x F u₂ fproj r :=
            add_le_add (le_abs_self _)
              (le_csSup (bddAbove_empInnerVec_image_empBall x F u₂ fproj r) ⟨f, hf, rfl⟩)
        _ ≤ vecEmpNorm (u₁ - u₂) * empNorm x (f - fproj) +
              projNoiseComplexity x F u₂ fproj r :=
            add_le_add (abs_empInnerVec_le_vecEmpNorm_mul x (u₁ - u₂) (f - fproj)) le_rfl
        _ ≤ vecEmpNorm (u₁ - u₂) * r + projNoiseComplexity x F u₂ fproj r :=
            add_le_add (mul_le_mul_of_nonneg_left hf.2 (vecEmpNorm_nonneg _)) le_rfl
        _ = projNoiseComplexity x F u₂ fproj r + vecEmpNorm (u₁ - u₂) * r := add_comm _ _
    linarith
  have hlip : LipschitzWith (Real.toNNReal r)
      (fun u : Fin n → ℝ ↦ projNoiseComplexity x F u fproj r) := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    rw [Real.coe_toNNReal r hr, Real.dist_eq, dist_eq_norm]
    have hsymm : vecEmpNorm (u₂ - u₁) = vecEmpNorm (u₁ - u₂) := by
      have hid : ∀ v : Fin n → ℝ, vecEmpNorm v = empNorm (id : Fin n → Fin n) v := fun _ ↦ rfl
      rw [hid, hid, empNorm_sub_comm]
    have habs :
        |projNoiseComplexity x F u₁ fproj r - projNoiseComplexity x F u₂ fproj r| ≤
          vecEmpNorm (u₁ - u₂) * r :=
      abs_sub_le_iff.mpr ⟨hstep u₁ u₂, (hstep u₂ u₁).trans_eq (by rw [hsymm])⟩
    calc
      |projNoiseComplexity x F u₁ fproj r - projNoiseComplexity x F u₂ fproj r|
          ≤ vecEmpNorm (u₁ - u₂) * r := habs
      _ ≤ ‖u₁ - u₂‖ * r := mul_le_mul_of_nonneg_right (vecEmpNorm_le_pi_norm (u₁ - u₂)) hr
      _ = r * ‖u₁ - u₂‖ := mul_comm _ _
  exact hlip.continuous

/-- Continuity of `u ↦ projRademacherComplexity x F u fproj ε r` on `Fin n → ℝ` when
$f^\dagger \in \mathcal{F}$ and $r \ge 0$. -/
theorem continuous_projRademacherComplexity {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    {fproj : X → ℝ} (hfproj : fproj ∈ F) (ε : Fin n → Bool) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun u : Fin n → ℝ ↦ projRademacherComplexity x F u fproj ε r) := by
  have hsign : Continuous (fun (u : Fin n → ℝ) (i : Fin n) ↦
      ProbabilityTheory.rademacherSign (ε i) * u i) := by fun_prop
  exact (continuous_projNoiseComplexity x F hfproj hr).comp hsign

/-- Continuity of `w ↦ probDeviationTerm x w fstar fproj r t` on `Fin n → ℝ`. -/
theorem continuous_probDeviationTerm {X : Type*} {n : ℕ} (x : Fin n → X) (fstar fproj : X → ℝ)
    (r t : ℝ) :
    Continuous (fun w : Fin n → ℝ ↦ probDeviationTerm x w fstar fproj r t) := by
  unfold probDeviationTerm
  exact continuous_const.mul
    (((continuous_const.mul continuous_vecInfNorm).mul continuous_const).div_const _)

private lemma projNoiseComplexity_nonneg {X : Type*} {n : ℕ} (x : Fin n → X) {F : Set (X → ℝ)}
    (u : Fin n → ℝ) {fproj : X → ℝ} (hfproj : fproj ∈ F) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ projNoiseComplexity x F u fproj r :=
  le_csSup (bddAbove_empInnerVec_image_empBall x F u fproj r)
    ⟨fproj, self_mem_empBall hfproj hr, by simp [empInnerVec_zero_right]⟩

private lemma projNoiseComplexity_zero {X : Type*} {n : ℕ} (x : Fin n → X) {F : Set (X → ℝ)}
    (u : Fin n → ℝ) {fproj : X → ℝ} (hfproj : fproj ∈ F) :
    projNoiseComplexity x F u fproj 0 = 0 := by
  apply le_antisymm ?_ (projNoiseComplexity_nonneg x u hfproj le_rfl)
  refine csSup_le ⟨0, fproj, self_mem_empBall hfproj le_rfl, by simp [empInnerVec_zero_right]⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  have h0 : empNorm x (f - fproj) = 0 := le_antisymm hf.2 (empNorm_nonneg x (f - fproj))
  have hle := abs_empInnerVec_le_vecEmpNorm_mul x u (f - fproj)
  rw [h0, mul_zero] at hle
  exact (le_abs_self _).trans hle

private lemma projNoiseComplexity_sub_le_of_convex {X : Type*} {n : ℕ} (x : Fin n → X)
    {F : Set (X → ℝ)} (hF : Convex ℝ F) {fproj : X → ℝ} (hfproj : fproj ∈ F)
    (u₁ u₂ : Fin n → ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    projNoiseComplexity x F u₁ fproj r₁ - projNoiseComplexity x F u₂ fproj r₂ ≤
      vecEmpNorm (u₁ - u₂) * r₁ + vecEmpNorm u₂ * |r₁ - r₂| := by
  have hnn : 0 ≤ vecEmpNorm (u₁ - u₂) * r₁ + vecEmpNorm u₂ * |r₁ - r₂| :=
    add_nonneg (mul_nonneg (vecEmpNorm_nonneg _) hr₁)
      (mul_nonneg (vecEmpNorm_nonneg _) (abs_nonneg _))
  rcases hr₁.eq_or_lt with rfl | hr₁_pos
  · rw [projNoiseComplexity_zero x u₁ hfproj]
    linarith [projNoiseComplexity_nonneg x (F := F) u₂ hfproj hr₂]
  · have hle :
        projNoiseComplexity x F u₁ fproj r₁ ≤
          projNoiseComplexity x F u₂ fproj r₂ +
            (vecEmpNorm (u₁ - u₂) * r₁ + vecEmpNorm u₂ * |r₁ - r₂|) := by
      refine csSup_le
        ⟨0, fproj, self_mem_empBall hfproj hr₁_pos.le, by simp [empInnerVec_zero_right]⟩ ?_
      rintro _ ⟨f₁, hf₁, rfl⟩
      dsimp only
      set θ : ℝ := min 1 (r₂ / r₁)
      have hθ0 : 0 ≤ θ := le_min zero_le_one (div_nonneg hr₂ hr₁_pos.le)
      have hθ1 : θ ≤ 1 := min_le_left _ _
      set f₂ : X → ℝ := (1 - θ) • fproj + θ • f₁
      have hf₂_sub : f₂ - fproj = θ • (f₁ - fproj) := by
        ext z
        simp only [f₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hf₂_ball : f₂ ∈ empBall x F fproj r₂ := by
        refine ⟨hF hfproj hf₁.1 (by linarith) hθ0 (by ring), ?_⟩
        rw [hf₂_sub, empNorm_smul, abs_of_nonneg hθ0]
        calc
          θ * empNorm x (f₁ - fproj) ≤ (r₂ / r₁) * r₁ :=
            mul_le_mul (min_le_right 1 (r₂ / r₁)) hf₁.2 (empNorm_nonneg _ _)
              (div_nonneg hr₂ hr₁_pos.le)
          _ = r₂ := div_mul_cancel₀ r₂ hr₁_pos.ne'
      have hθr₁ : (1 - θ) * r₁ ≤ |r₁ - r₂| := by
        rcases le_or_gt 1 (r₂ / r₁) with hge | hlt
        · have hθ_eq : θ = 1 := min_eq_left hge
          rw [hθ_eq, sub_self, zero_mul]
          exact abs_nonneg _
        · have hθ_eq : θ = r₂ / r₁ := min_eq_right hlt.le
          have hr₂_lt : r₂ < r₁ := (div_lt_one hr₁_pos).mp hlt
          have hsub : (1 - r₂ / r₁) * r₁ = r₁ - r₂ := by
            field_simp [hr₁_pos.ne']
          rw [hθ_eq, hsub]
          exact le_abs_self _
      have hdecomp :
          empInnerVec x u₁ (f₁ - fproj) =
            empInnerVec x u₂ (f₂ - fproj) + empInnerVec x (u₁ - u₂) (f₁ - fproj) +
              (1 - θ) * empInnerVec x u₂ (f₁ - fproj) := by
        have hu : u₁ = (u₁ - u₂) + u₂ := (sub_add_cancel u₁ u₂).symm
        conv_lhs => rw [hu]
        rw [empInnerVec_add_left, hf₂_sub, empInnerVec_smul_right]
        ring
      have hbd₁ : empInnerVec x u₂ (f₂ - fproj) ≤ projNoiseComplexity x F u₂ fproj r₂ :=
        le_csSup (bddAbove_empInnerVec_image_empBall x F u₂ fproj r₂) ⟨f₂, hf₂_ball, rfl⟩
      have hbd₂ : empInnerVec x (u₁ - u₂) (f₁ - fproj) ≤ vecEmpNorm (u₁ - u₂) * r₁ :=
        (le_abs_self _).trans ((abs_empInnerVec_le_vecEmpNorm_mul x (u₁ - u₂) (f₁ - fproj)).trans
          (mul_le_mul_of_nonneg_left hf₁.2 (vecEmpNorm_nonneg _)))
      have hbd₃ : (1 - θ) * empInnerVec x u₂ (f₁ - fproj) ≤ vecEmpNorm u₂ * |r₁ - r₂| := by
        have hinner : empInnerVec x u₂ (f₁ - fproj) ≤ vecEmpNorm u₂ * r₁ :=
          (le_abs_self _).trans ((abs_empInnerVec_le_vecEmpNorm_mul x u₂ (f₁ - fproj)).trans
            (mul_le_mul_of_nonneg_left hf₁.2 (vecEmpNorm_nonneg _)))
        calc
          (1 - θ) * empInnerVec x u₂ (f₁ - fproj)
              ≤ (1 - θ) * (vecEmpNorm u₂ * r₁) :=
                mul_le_mul_of_nonneg_left hinner (by linarith)
          _ = vecEmpNorm u₂ * ((1 - θ) * r₁) := by ring
          _ ≤ vecEmpNorm u₂ * |r₁ - r₂| :=
                mul_le_mul_of_nonneg_left hθr₁ (vecEmpNorm_nonneg _)
      linarith
    linarith

/-- Joint continuity of `u ↦ projNoiseComplexity x F u fproj (rad u)` on `Fin n → ℝ` when
$\mathcal{F}$ is convex, $f^\dagger \in \mathcal{F}$, and `rad : (Fin n → ℝ) → ℝ` is continuous and
non-negative. -/
theorem continuous_projNoiseComplexity_comp {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (hF : Convex ℝ F) {fproj : X → ℝ} (hfproj : fproj ∈ F)
    {rad : (Fin n → ℝ) → ℝ} (hrad_cont : Continuous rad) (hrad_nonneg : ∀ u, 0 ≤ rad u) :
    Continuous (fun u : Fin n → ℝ ↦ projNoiseComplexity x F u fproj (rad u)) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsymm : ∀ a b : Fin n → ℝ, vecEmpNorm (b - a) = vecEmpNorm (a - b) := fun a b ↦ by
    have hid : ∀ v : Fin n → ℝ, vecEmpNorm v = empNorm (id : Fin n → Fin n) v := fun _ ↦ rfl
    rw [hid, hid, empNorm_sub_comm]
  have hbound : ∀ u : Fin n → ℝ,
      ‖projNoiseComplexity x F u fproj (rad u) -
          projNoiseComplexity x F u₀ fproj (rad u₀)‖ ≤
        vecEmpNorm (u - u₀) * max (rad u) (rad u₀) +
          max (vecEmpNorm u) (vecEmpNorm u₀) * |rad u - rad u₀| := fun u ↦ by
    rw [Real.norm_eq_abs]
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have h1 := projNoiseComplexity_sub_le_of_convex x hF hfproj u u₀
        (hrad_nonneg u) (hrad_nonneg u₀)
      have hm1 : vecEmpNorm (u - u₀) * rad u ≤ vecEmpNorm (u - u₀) * max (rad u) (rad u₀) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (vecEmpNorm_nonneg _)
      have hm2 : vecEmpNorm u₀ * |rad u - rad u₀| ≤
          max (vecEmpNorm u) (vecEmpNorm u₀) * |rad u - rad u₀| :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      linarith
    · have h2 := projNoiseComplexity_sub_le_of_convex x hF hfproj u₀ u
        (hrad_nonneg u₀) (hrad_nonneg u)
      rw [hsymm u u₀, abs_sub_comm] at h2
      have hm1 : vecEmpNorm (u - u₀) * rad u₀ ≤ vecEmpNorm (u - u₀) * max (rad u) (rad u₀) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (vecEmpNorm_nonneg _)
      have hm2 : vecEmpNorm u * |rad u - rad u₀| ≤
          max (vecEmpNorm u) (vecEmpNorm u₀) * |rad u - rad u₀| :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      linarith
  have htend :
      Tendsto (fun u : Fin n → ℝ ↦
        vecEmpNorm (u - u₀) * max (rad u) (rad u₀) +
          max (vecEmpNorm u) (vecEmpNorm u₀) * |rad u - rad u₀|)
        (nhds u₀) (nhds 0) := by
    have hcont : Continuous (fun u : Fin n → ℝ ↦
        vecEmpNorm (u - u₀) * max (rad u) (rad u₀) +
          max (vecEmpNorm u) (vecEmpNorm u₀) * |rad u - rad u₀|) :=
      ((continuous_vecEmpNorm.comp (continuous_id.sub continuous_const)).mul
        (hrad_cont.max continuous_const)).add
        ((continuous_vecEmpNorm.max continuous_const).mul
          (continuous_abs.comp (hrad_cont.sub continuous_const)))
    have hval : vecEmpNorm (u₀ - u₀) * max (rad u₀) (rad u₀) +
        max (vecEmpNorm u₀) (vecEmpNorm u₀) * |rad u₀ - rad u₀| = 0 := by
      have hv0 : vecEmpNorm (0 : Fin n → ℝ) = empNorm (id : Fin n → Fin n) 0 := rfl
      simp [sub_self, hv0, empNorm_zero]
    have ht := (hcont.continuousAt (x := u₀)).tendsto
    simpa only [hval] using ht
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend

/-- Joint continuity of `u ↦ projRademacherComplexity x F u fproj ε (rad u)` on `Fin n → ℝ` when
$\mathcal{F}$ is convex, $f^\dagger \in \mathcal{F}$, and `rad` is continuous and non-negative. -/
theorem continuous_projRademacherComplexity_comp {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (hF : Convex ℝ F) {fproj : X → ℝ} (hfproj : fproj ∈ F)
    (ε : Fin n → Bool) {rad : (Fin n → ℝ) → ℝ} (hrad_cont : Continuous rad)
    (hrad_nonneg : ∀ u, 0 ≤ rad u) :
    Continuous (fun u : Fin n → ℝ ↦ projRademacherComplexity x F u fproj ε (rad u)) := by
  let signMap : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun u i ↦ ProbabilityTheory.rademacherSign (ε i) * u i
  have hsign_cont : Continuous signMap := by fun_prop
  have hsign_inv : ∀ u : Fin n → ℝ, signMap (signMap u) = u := fun u ↦ by
    ext i
    dsimp [signMap]
    rw [← mul_assoc, ← sq, ProbabilityTheory.rademacherSign_sq, one_mul]
  have hcomp :
      (fun u : Fin n → ℝ ↦ projRademacherComplexity x F u fproj ε (rad u)) =
        (fun v : Fin n → ℝ ↦ projNoiseComplexity x F v fproj (rad (signMap v))) ∘ signMap := by
    ext u
    simp only [Function.comp_apply, hsign_inv u]
    rfl
  rw [hcomp]
  exact (continuous_projNoiseComplexity_comp x F hF hfproj (hrad_cont.comp hsign_cont)
    (fun v ↦ hrad_nonneg (signMap v))).comp hsign_cont

private lemma idealWildComplexity_sub_le_of_convex {X : Type*} {n : ℕ} (x : Fin n → X)
    {F : Set (X → ℝ)} (hF : Convex ℝ F) (u₁ u₂ : Fin n → ℝ) {g₁ g₂ : X → ℝ}
    (hg₁ : g₁ ∈ F) (hg₂ : g₂ ∈ F) (ε : Fin n → Bool) {R : ℝ} (hR : 0 ≤ R) :
    idealWildComplexity x F u₁ g₁ ε R - idealWildComplexity x F u₂ g₂ ε R ≤
      vecEmpNorm (u₁ - u₂) * R + 2 * vecEmpNorm u₂ * empNorm x (g₁ - g₂) := by
  have hnn : 0 ≤ vecEmpNorm (u₁ - u₂) * R + 2 * vecEmpNorm u₂ * empNorm x (g₁ - g₂) :=
    add_nonneg (mul_nonneg (vecEmpNorm_nonneg _) hR)
      (mul_nonneg (mul_nonneg zero_le_two (vecEmpNorm_nonneg _)) (empNorm_nonneg _ _))
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hz₁ : idealWildComplexity x F u₁ g₁ ε 0 =
        projNoiseComplexity x F (signedNoise u₁ ε) g₁ 0 := rfl
    have hz₂ : idealWildComplexity x F u₂ g₂ ε 0 =
        projNoiseComplexity x F (signedNoise u₂ ε) g₂ 0 := rfl
    rw [hz₁, hz₂, projNoiseComplexity_zero x _ hg₁, projNoiseComplexity_zero x _ hg₂, sub_self]
    exact hnn
  · have hle :
        idealWildComplexity x F u₁ g₁ ε R ≤
          idealWildComplexity x F u₂ g₂ ε R +
            (vecEmpNorm (u₁ - u₂) * R + 2 * vecEmpNorm u₂ * empNorm x (g₁ - g₂)) := by
      refine csSup_le
        ⟨0, g₁, self_mem_empBall hg₁ hR_pos.le, by simp [empInnerVec_zero_right]⟩ ?_
      rintro _ ⟨f₁, hf₁, rfl⟩
      dsimp only
      set δ : ℝ := empNorm x (g₁ - g₂)
      have hδ : 0 ≤ δ := empNorm_nonneg x (g₁ - g₂)
      have hdenom : 0 < R + δ := by linarith
      set θ : ℝ := R / (R + δ)
      have hθ0 : 0 ≤ θ := div_nonneg hR_pos.le hdenom.le
      have hθ1 : θ ≤ 1 := (div_le_one hdenom).mpr (by linarith)
      set f₂ : X → ℝ := (1 - θ) • g₂ + θ • f₁
      have hf₂_sub : f₂ - g₂ = θ • ((f₁ - g₁) + (g₁ - g₂)) := by
        ext z
        simp only [f₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hf₂_ball : f₂ ∈ empBall x F g₂ R := by
        refine ⟨hF hg₂ hf₁.1 (by linarith) hθ0 (by ring), ?_⟩
        rw [hf₂_sub, empNorm_smul, abs_of_nonneg hθ0]
        calc
          θ * empNorm x ((f₁ - g₁) + (g₁ - g₂))
              ≤ θ * (empNorm x (f₁ - g₁) + empNorm x (g₁ - g₂)) :=
                mul_le_mul_of_nonneg_left (empNorm_add_le x _ _) hθ0
          _ ≤ θ * (R + δ) := mul_le_mul_of_nonneg_left (add_le_add hf₁.2 le_rfl) hθ0
          _ = R := div_mul_cancel₀ R hdenom.ne'
      have hdiff_fg : (f₁ - g₁) - (f₂ - g₂) = (1 - θ) • (f₁ - g₁) - θ • (g₁ - g₂) := by
        ext z
        simp only [f₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hdiff_norm : empNorm x ((f₁ - g₁) - (f₂ - g₂)) ≤ 2 * δ := by
        have h1θ : (1 - θ) * R = θ * δ := by
          dsimp [θ]
          field_simp [hdenom.ne']
          ring
        calc
          empNorm x ((f₁ - g₁) - (f₂ - g₂))
              = empNorm x ((1 - θ) • (f₁ - g₁) + -(θ • (g₁ - g₂))) := by
                rw [hdiff_fg, sub_eq_add_neg]
          _ ≤ empNorm x ((1 - θ) • (f₁ - g₁)) + empNorm x (-(θ • (g₁ - g₂))) :=
                empNorm_add_le x _ _
          _ = (1 - θ) * empNorm x (f₁ - g₁) + θ * δ := by
                rw [empNorm_neg, empNorm_smul, empNorm_smul,
                  abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
          _ ≤ (1 - θ) * R + θ * δ :=
                add_le_add (mul_le_mul_of_nonneg_left hf₁.2 (by linarith)) le_rfl
          _ = 2 * (θ * δ) := by linarith
          _ ≤ 2 * (1 * δ) := by nlinarith
          _ = 2 * δ := by ring
      have hbd₁ :
          empInnerVec x (signedNoise u₂ ε) (f₂ - g₂) ≤ idealWildComplexity x F u₂ g₂ ε R :=
        le_csSup (bddAbove_empInnerVec_image_empBall x F _ g₂ R) ⟨f₂, hf₂_ball, rfl⟩
      have hbd₂ :
          empInnerVec x (signedNoise (u₁ - u₂) ε) (f₁ - g₁) ≤ vecEmpNorm (u₁ - u₂) * R := by
        have h := (le_abs_self _).trans
          (abs_empInnerVec_le_vecEmpNorm_mul x (signedNoise (u₁ - u₂) ε) (f₁ - g₁))
        rw [vecEmpNorm_signedNoise] at h
        exact h.trans (mul_le_mul_of_nonneg_left hf₁.2 (vecEmpNorm_nonneg _))
      have hbd₃ :
          empInnerVec x (signedNoise u₂ ε) ((f₁ - g₁) - (f₂ - g₂)) ≤ 2 * vecEmpNorm u₂ * δ := by
        have h := (le_abs_self _).trans
          (abs_empInnerVec_le_vecEmpNorm_mul x (signedNoise u₂ ε) ((f₁ - g₁) - (f₂ - g₂)))
        rw [vecEmpNorm_signedNoise] at h
        have hmul := mul_le_mul_of_nonneg_left hdiff_norm (vecEmpNorm_nonneg u₂)
        linarith
      have hsplit :
          empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * u₁ i) (f₁ - g₁) =
            empInnerVec x (signedNoise u₂ ε) (f₂ - g₂) +
              empInnerVec x (signedNoise (u₁ - u₂) ε) (f₁ - g₁) +
              empInnerVec x (signedNoise u₂ ε) ((f₁ - g₁) - (f₂ - g₂)) := by
        have hu_split :
            (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * u₁ i) =
              signedNoise (u₁ - u₂) ε + signedNoise u₂ ε := by
          ext i
          simp only [Pi.add_apply, signedNoise, Pi.sub_apply]
          ring
        have hf_split : f₁ - g₁ = (f₂ - g₂) + ((f₁ - g₁) - (f₂ - g₂)) := by
          ext z; simp
        rw [hu_split, empInnerVec_add_left]
        conv_lhs => rhs; rw [hf_split, empInnerVec_add_right]
        ring
      linarith
    linarith

/-- Continuity of `u ↦ idealWildComplexity x F u (g u) ε R` on `Fin n → ℝ` when $\mathcal{F}$ is
convex, $R \ge 0$, `∀ u, g u ∈ F`, and `g` is continuous in `empNorm` at every point `u₀`. -/
theorem continuous_idealWildComplexity_comp {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (hF : Convex ℝ F) {g : (Fin n → ℝ) → (X → ℝ)} (hg : ∀ u, g u ∈ F)
    (hg_cont : ∀ u₀ : Fin n → ℝ, Tendsto (fun u ↦ empNorm x (g u - g u₀)) (nhds u₀) (nhds 0))
    (ε : Fin n → Bool) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (fun u : Fin n → ℝ ↦ idealWildComplexity x F u (g u) ε R) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsymm : ∀ a b : Fin n → ℝ, vecEmpNorm (b - a) = vecEmpNorm (a - b) := fun a b ↦ by
    have hid : ∀ v : Fin n → ℝ, vecEmpNorm v = empNorm (id : Fin n → Fin n) v := fun _ ↦ rfl
    rw [hid, hid, empNorm_sub_comm]
  have hbound : ∀ u : Fin n → ℝ,
      ‖idealWildComplexity x F u (g u) ε R - idealWildComplexity x F u₀ (g u₀) ε R‖ ≤
        vecEmpNorm (u - u₀) * R +
          2 * max (vecEmpNorm u) (vecEmpNorm u₀) * empNorm x (g u - g u₀) := fun u ↦ by
    rw [Real.norm_eq_abs]
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have h1 := idealWildComplexity_sub_le_of_convex x hF u u₀ (hg u) (hg u₀) ε hR
      have hm : 2 * vecEmpNorm u₀ * empNorm x (g u - g u₀) ≤
          2 * max (vecEmpNorm u) (vecEmpNorm u₀) * empNorm x (g u - g u₀) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two) (empNorm_nonneg _ _)
      linarith
    · have h2 := idealWildComplexity_sub_le_of_convex x hF u₀ u (hg u₀) (hg u) ε hR
      rw [hsymm u u₀, empNorm_sub_comm x (g u₀) (g u)] at h2
      have hm : 2 * vecEmpNorm u * empNorm x (g u - g u₀) ≤
          2 * max (vecEmpNorm u) (vecEmpNorm u₀) * empNorm x (g u - g u₀) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two) (empNorm_nonneg _ _)
      linarith
  have htend :
      Tendsto (fun u : Fin n → ℝ ↦
        vecEmpNorm (u - u₀) * R +
          2 * max (vecEmpNorm u) (vecEmpNorm u₀) * empNorm x (g u - g u₀))
        (nhds u₀) (nhds 0) := by
    have ht1 : Tendsto (fun u : Fin n → ℝ ↦ vecEmpNorm (u - u₀) * R) (nhds u₀) (nhds 0) := by
      have hc : Continuous (fun u : Fin n → ℝ ↦ vecEmpNorm (u - u₀) * R) :=
        (continuous_vecEmpNorm.comp (continuous_id.sub continuous_const)).mul continuous_const
      have hv0 : vecEmpNorm (u₀ - u₀) * R = 0 := by
        have hz : vecEmpNorm (0 : Fin n → ℝ) = empNorm (id : Fin n → Fin n) 0 := rfl
        simp [sub_self, hz, empNorm_zero]
      have ht := (hc.continuousAt (x := u₀)).tendsto
      simpa only [hv0] using ht
    have ht2 : Tendsto (fun u : Fin n → ℝ ↦
        2 * max (vecEmpNorm u) (vecEmpNorm u₀) * empNorm x (g u - g u₀)) (nhds u₀) (nhds 0) := by
      have hc : Tendsto (fun u : Fin n → ℝ ↦ 2 * max (vecEmpNorm u) (vecEmpNorm u₀))
          (nhds u₀) (nhds (2 * max (vecEmpNorm u₀) (vecEmpNorm u₀))) :=
        (continuous_const.mul (continuous_vecEmpNorm.max continuous_const)).continuousAt
      simpa only [mul_zero] using hc.mul (hg_cont u₀)
    simpa only [add_zero] using ht1.add ht2
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend

/-- Reverse triangle inequality for the empirical $L^2(\mathbb{P}_n)$ seminorm:
$|\|f\|_n - \|g\|_n| \le \|f - g\|_n$. -/
theorem abs_empNorm_sub_empNorm_le {X : Type*} {n : ℕ} (x : Fin n → X) (f g : X → ℝ) :
    |empNorm x f - empNorm x g| ≤ empNorm x (f - g) := by
  have h1 : empNorm x f ≤ empNorm x (f - g) + empNorm x g := by
    have hf : f = (f - g) + g := (sub_add_cancel f g).symm
    conv_lhs => rw [hf]
    exact empNorm_add_le x (f - g) g
  have h2 : empNorm x g ≤ empNorm x (f - g) + empNorm x f := by
    have hg : g = (g - f) + f := (sub_add_cancel g f).symm
    conv_lhs => rw [hg]
    exact (empNorm_add_le x (g - f) f).trans_eq (by rw [empNorm_sub_comm x g f])
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Pointwise evaluation at any sample point $x_i$ is bounded by $\sqrt{n} \|f\|_n$. -/
theorem abs_apply_le_sqrt_mul_empNorm {X : Type*} {n : ℕ} (x : Fin n → X) (f : X → ℝ)
    (i : Fin n) :
    |f (x i)| ≤ Real.sqrt (n : ℝ) * empNorm x f := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr i.pos
  have hsq : (f (x i)) ^ 2 ≤ (n : ℝ) * empNormSq x f := by
    have hle : (f (x i)) ^ 2 ≤ ∑ j : Fin n, (f (x j)) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (f (x j))) (Finset.mem_univ i)
    refine hle.trans_eq ?_
    change _ = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (x j)) ^ 2)
    rw [mul_inv_cancel_left₀ hn_pos.ne']
  calc
    |f (x i)| = Real.sqrt ((f (x i)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((n : ℝ) * empNormSq x f) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (n : ℝ) * empNorm x f := Real.sqrt_mul (Nat.cast_nonneg n) _

/-- Continuity of $u \mapsto \|\mathcal{M}(f^*(x_1^n) + u) - g\|_n$ on $\mathbb{R}^n$ for any
constrained least-squares selection $\mathcal{M}$ over a convex class $\mathcal{F}$ and any
reference function $g$. -/
theorem continuous_empNorm_constrainedLeastSquares {X : Type*} {n : ℕ} (x : Fin n → X)
    {F : Set (X → ℝ)} (hF : Convex ℝ F) {M : (Fin n → ℝ) → (X → ℝ)}
    (hM : ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y))
    (fstar g : X → ℝ) :
    Continuous (fun u : Fin n → ℝ ↦ empNorm x (M (fun i ↦ fstar (x i) + u i) - g)) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ u : Fin n → ℝ,
      ‖empNorm x (M (fun i ↦ fstar (x i) + u i) - g) -
          empNorm x (M (fun i ↦ fstar (x i) + u₀ i) - g)‖ ≤
        vecEmpNorm (u - u₀) := fun u ↦ by
    rw [Real.norm_eq_abs]
    have hsub : (M (fun i ↦ fstar (x i) + u i) - g) - (M (fun i ↦ fstar (x i) + u₀ i) - g) =
        M (fun i ↦ fstar (x i) + u i) - M (fun i ↦ fstar (x i) + u₀ i) := by
      ext z; simp
    have hy : ((fun i ↦ fstar (x i) + u i) - (fun i ↦ fstar (x i) + u₀ i)) = u - u₀ := by
      ext i; simp
    calc
      |empNorm x (M (fun i ↦ fstar (x i) + u i) - g) -
          empNorm x (M (fun i ↦ fstar (x i) + u₀ i) - g)|
          ≤ empNorm x ((M (fun i ↦ fstar (x i) + u i) - g) -
              (M (fun i ↦ fstar (x i) + u₀ i) - g)) :=
            abs_empNorm_sub_empNorm_le x _ _
      _ = empNorm x (M (fun i ↦ fstar (x i) + u i) - M (fun i ↦ fstar (x i) + u₀ i)) := by
            rw [hsub]
      _ ≤ vecEmpNorm ((fun i ↦ fstar (x i) + u i) - (fun i ↦ fstar (x i) + u₀ i)) :=
            empNorm_sub_le_vecEmpNorm_of_isConstrainedLeastSquaresEst hF (hM _) (hM _)
      _ = vecEmpNorm (u - u₀) := by rw [hy]
  have htend : Tendsto (fun u : Fin n → ℝ ↦ vecEmpNorm (u - u₀)) (nhds u₀) (nhds 0) := by
    have hc : Continuous (fun u : Fin n → ℝ ↦ vecEmpNorm (u - u₀)) :=
      continuous_vecEmpNorm.comp (continuous_id.sub continuous_const)
    have hv0 : vecEmpNorm (u₀ - u₀) = 0 := by
      have hz : vecEmpNorm (0 : Fin n → ℝ) = empNorm (id : Fin n → Fin n) 0 := rfl
      simp [sub_self, hz, empNorm_zero]
    simpa only [hv0] using (hc.continuousAt (x := u₀)).tendsto
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend

/-- Continuity of sample-point evaluation $u \mapsto \mathcal{M}(f^*(x_1^n) + u)(x_i)$ on
$\mathbb{R}^n$ for any constrained least-squares selection $\mathcal{M}$ over a convex class
$\mathcal{F}$. -/
theorem continuous_eval_constrainedLeastSquares {X : Type*} {n : ℕ} (x : Fin n → X)
    {F : Set (X → ℝ)} (hF : Convex ℝ F) {M : (Fin n → ℝ) → (X → ℝ)}
    (hM : ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y))
    (fstar : X → ℝ) (i : Fin n) :
    Continuous (fun u : Fin n → ℝ ↦ M (fun j ↦ fstar (x j) + u j) (x i)) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ u : Fin n → ℝ,
      ‖M (fun j ↦ fstar (x j) + u j) (x i) - M (fun j ↦ fstar (x j) + u₀ j) (x i)‖ ≤
        Real.sqrt (n : ℝ) * vecEmpNorm (u - u₀) := fun u ↦ by
    rw [Real.norm_eq_abs]
    have hpt := abs_apply_le_sqrt_mul_empNorm x
      (M (fun j ↦ fstar (x j) + u j) - M (fun j ↦ fstar (x j) + u₀ j)) i
    have hlip := empNorm_sub_le_vecEmpNorm_of_isConstrainedLeastSquaresEst hF
      (hM (fun j ↦ fstar (x j) + u j)) (hM (fun j ↦ fstar (x j) + u₀ j))
    have hy : ((fun j ↦ fstar (x j) + u j) - (fun j ↦ fstar (x j) + u₀ j)) = u - u₀ := by
      ext j; simp
    rw [hy] at hlip
    exact hpt.trans (mul_le_mul_of_nonneg_left hlip (Real.sqrt_nonneg _))
  have htend :
      Tendsto (fun u : Fin n → ℝ ↦ Real.sqrt (n : ℝ) * vecEmpNorm (u - u₀))
        (nhds u₀) (nhds 0) := by
    have hc : Continuous (fun u : Fin n → ℝ ↦ Real.sqrt (n : ℝ) * vecEmpNorm (u - u₀)) :=
      continuous_const.mul (continuous_vecEmpNorm.comp (continuous_id.sub continuous_const))
    have hv0 : Real.sqrt (n : ℝ) * vecEmpNorm (u₀ - u₀) = 0 := by
      have hz : vecEmpNorm (0 : Fin n → ℝ) = empNorm (id : Fin n → Fin n) 0 := rfl
      simp [sub_self, hz, empNorm_zero]
    simpa only [hv0] using (hc.continuousAt (x := u₀)).tendsto
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend

end Papers.arxiv_2506_21460
