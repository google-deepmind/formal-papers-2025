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

public import Papers.arxiv_2506_21460.EstimationErrorBound
public import Papers.arxiv_2506_21460.GeneralNoiseGuarantees

/-!
# The Master Bound $B(\rho)$ and Linear Estimation Error Guarantees

This module formalizes Section 3.4 of
Martin J. Wainwright, *"Wild refitting for black box prediction"* (`arXiv:2506.21460v2`):

1. **Master bound functions (`masterBoundB1`, `masterBoundB2`, `masterBoundB`)**:
   $$B_1(\rho) := r_{\mathrm{wild}}, \qquad
     B_2(\rho) := \begin{cases} 0 & r_{\mathrm{wild}} = 0, \\
     \dfrac{2 W_n(r_{\mathrm{wild}})}{r_{\mathrm{wild}}} & r_{\mathrm{wild}} > 0, \end{cases}
     \qquad B(\rho) := \max \{B_1(\rho), B_2(\rho)\}.$$
2. **Scale monotonicity and antitonicity**: over a convex function class $\mathcal{F}$ under
   constrained least-squares wild refitting, $\rho \mapsto B_1(\rho)$ is non-decreasing
   (`masterBoundB1_mono`) and $\rho \mapsto B_2(\rho)$ is non-increasing
   (`masterBoundB2_antitone`), including at boundary points $r_{\mathrm{wild}} = 0$.
3. **Deterministic and high-probability master bounds**: quadratic and linear explicit upper bounds
   on $\widehat{r}_n = \|\widehat{f} - f^\dagger\|_n$ in terms of $B(\rho)$, both on
   `jointRademacherMeasure n` and on arbitrary probability spaces under `IsIndepSymmetricNoise μ w`.

## Main declarations

- Master bound definitions and basic identities (in `Papers.arxiv_2506_21460`):
  `masterBoundB1`, `masterBoundB1_def`, `masterBoundB2`, `masterBoundB2_def`, `masterBoundB`,
  `masterBoundB_def`, `masterBoundB2_eq_two_mul_wildOptimism_div`,
  `max_wildRefit_wildComplexity_two_mul_le_masterBound`.
- Monotonicity and antitonicity in the wild noise scale (in `Papers.arxiv_2506_21460`):
  `masterBoundB1_mono`, `masterBoundB2_antitone`.
- Deterministic and high-probability squared/linear master bounds (in `Papers.arxiv_2506_21460`):
  `estError_sq_le_masterBound_of_sq_le_max_wildRefit`,
  `estError_le_masterBound_of_sq_le_max_wildRefit`,
  `measureReal_estError_sq_le_masterBound`,
  `measureReal_estError_le_masterBound`,
  `measureReal_estError_sq_le_masterBound_of_isIndepSymmetricNoise`,
  `measureReal_estError_le_masterBound_of_isIndepSymmetricNoise`,
  `measureReal_estError_sq_le_masterBound_clse_of_isIndepSymmetricNoise`,
  `measureReal_estError_le_masterBound_clse_of_isIndepSymmetricNoise`.

## Source correspondence

- `final_wild_refitting.tex` (`arXiv:2506.21460v2`):
  - Section 3.4: computable master upper
    bound $B(\rho) = \max\{B_1(\rho), B_2(\rho)\}$, monotonicity of $B_1(\rho)$, antitonicity of
    $B_2(\rho)$, and linear upper bounds on $\widehat{r}_n$.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2506_21460

/-! ### 1. Master bound functions -/

/-- First branch $B_1(\rho) := r_{\mathrm{wild}} = \|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n$
of the computable master bound $B(\rho)$. -/
noncomputable def masterBoundB1 {X : Type*} {n : ℕ} (x : Fin n → X) (fhat fwild : X → ℝ) : ℝ :=
  empNorm x (fwild - fhat)

/-- Definitional expansion of `masterBoundB1`. -/
theorem masterBoundB1_def {X : Type*} {n : ℕ} (x : Fin n → X) (fhat fwild : X → ℝ) :
    masterBoundB1 x fhat fwild = empNorm x (fwild - fhat) := by
  unfold masterBoundB1
  rfl

/-- Non-negativity of `masterBoundB1`. -/
theorem masterBoundB1_nonneg {X : Type*} {n : ℕ} (x : Fin n → X) (fhat fwild : X → ℝ) :
    0 ≤ masterBoundB1 x fhat fwild :=
  empNorm_nonneg x (fwild - fhat)

/-- Second branch $B_2(\rho) := \frac{2 W_n(r_{\mathrm{wild}})}{r_{\mathrm{wild}}}$ of the
computable master bound $B(\rho)$, guarded by $0$ when $r_{\mathrm{wild}} = 0$. -/
noncomputable def masterBoundB2 {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil fwild : X → ℝ) (ε : Fin n → Bool) : ℝ :=
  let rwild := empNorm x (fwild - fhat)
  if rwild = 0 then 0 else 2 * wildComplexity x F y fhat ftil ε rwild / rwild

/-- Definitional expansion of `masterBoundB2`. -/
theorem masterBoundB2_def {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil fwild : X → ℝ) (ε : Fin n → Bool) :
    masterBoundB2 x F y fhat ftil fwild ε =
      let rwild := empNorm x (fwild - fhat)
      if rwild = 0 then 0 else 2 * wildComplexity x F y fhat ftil ε rwild / rwild := by
  unfold masterBoundB2
  rfl

/-- At $r_{\mathrm{wild}} = 0$, the guarded branch `masterBoundB2` vanishes. -/
@[simp]
theorem masterBoundB2_eq_zero_of_empNorm_eq_zero {X : Type*} {n : ℕ} {x : Fin n → X}
    {F : Set (X → ℝ)} {y : Fin n → ℝ} {fhat ftil fwild : X → ℝ} {ε : Fin n → Bool}
    (hz : empNorm x (fwild - fhat) = 0) :
    masterBoundB2 x F y fhat ftil fwild ε = 0 := by
  rw [masterBoundB2_def]
  simp only [hz, ↓reduceIte]

/-- For positive wild refit radius $r_{\mathrm{wild}} > 0$, `masterBoundB2` equals
$2 W_n(r_{\mathrm{wild}}) / r_{\mathrm{wild}}$. -/
theorem masterBoundB2_eq_two_mul_wildComplexity_div {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (y : Fin n → ℝ) (fhat ftil fwild : X → ℝ) (ε : Fin n → Bool)
    (hrwild : 0 < empNorm x (fwild - fhat)) :
    masterBoundB2 x F y fhat ftil fwild ε =
      2 * wildComplexity x F y fhat ftil ε (empNorm x (fwild - fhat)) /
        empNorm x (fwild - fhat) := by
  rw [masterBoundB2_def]
  dsimp
  simp only [hrwild.ne', ↓reduceIte]

/-- Non-negativity of `masterBoundB2` whenever $\widehat{f} \in \mathcal{F}$. -/
theorem masterBoundB2_nonneg {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {y : Fin n → ℝ} {fhat ftil fwild : X → ℝ} {ε : Fin n → Bool} (hfhat : fhat ∈ F) :
    0 ≤ masterBoundB2 x F y fhat ftil fwild ε := by
  rw [masterBoundB2_def]
  dsimp
  split_ifs with hz
  · exact le_rfl
  · exact div_nonneg
      (mul_nonneg (by norm_num) (wildComplexity_nonneg hfhat (empNorm_nonneg x _)))
      (empNorm_nonneg x _)

/-- On a constrained least-squares wild refit at $\rho > 0$ with $r_{\mathrm{wild}} > 0$,
$B_2(\rho) = 2\,\mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) / r_{\mathrm{wild}}$. -/
theorem masterBoundB2_eq_two_mul_wildOptimism_div {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (y : Fin n → ℝ) (fhat ftil fwild : X → ℝ) (ρ : ℝ) (ε : Fin n → Bool)
    (hρ : 0 < ρ)
    (hwild : IsConstrainedLeastSquaresEst x F (wildResponse x y fhat ftil ρ ε) fwild)
    (hrwild : 0 < empNorm x (fwild - fhat)) :
    masterBoundB2 x F y fhat ftil fwild ε =
      2 * wildOptimism x y fhat ftil fwild ε / empNorm x (fwild - fhat) := by
  rw [masterBoundB2_eq_two_mul_wildComplexity_div x F y fhat ftil fwild ε hrwild,
    wildOptimism_eq_wildComplexity x F y fhat ftil fwild ρ ε hρ hwild]

/-- Computable master bound $B(\rho) := \max \{B_1(\rho), B_2(\rho)\}$. -/
noncomputable def masterBoundB {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil fwild : X → ℝ) (ε : Fin n → Bool) : ℝ :=
  max (masterBoundB1 x fhat fwild) (masterBoundB2 x F y fhat ftil fwild ε)

/-- Definitional expansion of `masterBoundB`. -/
theorem masterBoundB_def {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil fwild : X → ℝ) (ε : Fin n → Bool) :
    masterBoundB x F y fhat ftil fwild ε =
      max (masterBoundB1 x fhat fwild) (masterBoundB2 x F y fhat ftil fwild ε) := by
  unfold masterBoundB
  rfl

/-- Non-negativity of `masterBoundB`. -/
theorem masterBoundB_nonneg {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil fwild : X → ℝ) (ε : Fin n → Bool) :
    0 ≤ masterBoundB x F y fhat ftil fwild ε :=
  (masterBoundB1_nonneg x fhat fwild).trans (by rw [masterBoundB_def]; exact le_max_left _ _)

/-- At $r_{\mathrm{wild}} = 0$, the master bound `masterBoundB` vanishes. -/
@[simp]
theorem masterBoundB_eq_zero_of_empNorm_eq_zero {X : Type*} {n : ℕ} {x : Fin n → X}
    {F : Set (X → ℝ)} {y : Fin n → ℝ} {fhat ftil fwild : X → ℝ} {ε : Fin n → Bool}
    (hz : empNorm x (fwild - fhat) = 0) :
    masterBoundB x F y fhat ftil fwild ε = 0 := by
  rw [masterBoundB_def, masterBoundB1_def, hz, masterBoundB2_eq_zero_of_empNorm_eq_zero hz,
    max_self]

/-- Justification of the inequality $(\dagger)$ in the master bound summary: when $\mathcal{F}$
is convex containing $\widehat{f}$, $\rho > 0$, $\widehat{f}^{\mathrm{wild}}$ is a constrained
least-squares wild refit, and $r_{\mathrm{wild}} > 0$,
$\max\{r_{\mathrm{wild}}, W_n(2 r_{\mathrm{wild}}) / r_{\mathrm{wild}}\} \le B(\rho) =
\max\{r_{\mathrm{wild}}, 2\,\mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) /
r_{\mathrm{wild}}\}$. -/
theorem max_wildRefit_wildComplexity_two_mul_le_masterBound {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (y : Fin n → ℝ) (fhat ftil fwild : X → ℝ) (ρ : ℝ) (ε : Fin n → Bool)
    (hF : Convex ℝ F) (hfhat : fhat ∈ F) (hρ : 0 < ρ)
    (hwild : IsConstrainedLeastSquaresEst x F (wildResponse x y fhat ftil ρ ε) fwild)
    (hrwild : 0 < empNorm x (fwild - fhat)) :
    max (empNorm x (fwild - fhat))
        (wildComplexity x F y fhat ftil ε (2 * empNorm x (fwild - fhat)) /
          empNorm x (fwild - fhat)) ≤
      masterBoundB x F y fhat ftil fwild ε ∧
    masterBoundB x F y fhat ftil fwild ε =
      max (empNorm x (fwild - fhat))
        (2 * wildOptimism x y fhat ftil fwild ε / empNorm x (fwild - fhat)) := by
  set rwild : ℝ := empNorm x (fwild - fhat)
  have hconc :
      wildComplexity x F y fhat ftil ε (2 * rwild) / (2 * rwild) ≤
        wildComplexity x F y fhat ftil ε rwild / rwild :=
    wildComplexity_div_antitone x F y fhat ftil ε hF hfhat hrwild (by linarith)
  have hbranch2 :
      wildComplexity x F y fhat ftil ε (2 * rwild) / rwild ≤
        2 * wildComplexity x F y fhat ftil ε rwild / rwild := by
    have h2r_pos : 0 < 2 * rwild := by linarith
    have hmul := (div_le_iff₀ h2r_pos).mp hconc
    have hrew :
        wildComplexity x F y fhat ftil ε rwild / rwild * (2 * rwild) =
          2 * wildComplexity x F y fhat ftil ε rwild := by
      field_simp [hrwild.ne']
    rw [hrew] at hmul
    exact div_le_div_of_nonneg_right hmul hrwild.le
  refine ⟨?_, ?_⟩
  · rw [masterBoundB_def, masterBoundB1_def,
      masterBoundB2_eq_two_mul_wildComplexity_div x F y fhat ftil fwild ε hrwild]
    exact max_le_max le_rfl hbranch2
  · rw [masterBoundB_def, masterBoundB1_def,
      masterBoundB2_eq_two_mul_wildOptimism_div x F y fhat ftil fwild ρ ε hρ hwild hrwild]

/-! ### 2. Monotonicity and antitonicity of $B_1(\rho)$ and $B_2(\rho)$ -/

/-- Monotonicity of $B_1(\rho)$ in the wild noise scale $0 < \rho_1 \le \rho_2$. -/
theorem masterBoundB1_mono {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil fwild₁ fwild₂ : X → ℝ) {ρ₁ ρ₂ : ℝ} (ε : Fin n → Bool)
    (hF : Convex ℝ F) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂)
    (hwild₁ : IsConstrainedLeastSquaresEst x F (wildResponse x y fhat ftil ρ₁ ε) fwild₁)
    (hwild₂ : IsConstrainedLeastSquaresEst x F (wildResponse x y fhat ftil ρ₂ ε) fwild₂) :
    masterBoundB1 x fhat fwild₁ ≤ masterBoundB1 x fhat fwild₂ := by
  rw [masterBoundB1_def, masterBoundB1_def]
  exact empNorm_wildRefit_mono hF hρ₁ hρ hwild₁ hwild₂

/-- Antitonicity of $B_2(\rho)$ in the wild noise scale $0 < \rho_1 \le \rho_2$ over a convex
function class $\mathcal{F}$ containing $\widehat{f}$ (holding across both $r_{\mathrm{wild}} = 0$
and $r_{\mathrm{wild}} > 0$ because $W_n$ vanishes identically whenever a CLSE wild refit has zero
radius at $n > 0$). -/
theorem masterBoundB2_antitone {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (y : Fin n → ℝ) (fhat ftil fwild₁ fwild₂ : X → ℝ) {ρ₁ ρ₂ : ℝ} (ε : Fin n → Bool)
    (hF : Convex ℝ F) (hfhat : fhat ∈ F) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂)
    (hwild₁ : IsConstrainedLeastSquaresEst x F (wildResponse x y fhat ftil ρ₁ ε) fwild₁)
    (hwild₂ : IsConstrainedLeastSquaresEst x F (wildResponse x y fhat ftil ρ₂ ε) fwild₂) :
    masterBoundB2 x F y fhat ftil fwild₂ ε ≤ masterBoundB2 x F y fhat ftil fwild₁ ε := by
  set r₁ : ℝ := empNorm x (fwild₁ - fhat)
  set r₂ : ℝ := empNorm x (fwild₂ - fhat)
  have hr_le : r₁ ≤ r₂ := empNorm_wildRefit_mono hF hρ₁ hρ hwild₁ hwild₂
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero1 : r₁ = 0 := by
      change Real.sqrt (((0 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 0, (fwild₁ (x i) - fhat (x i)) ^ 2) = 0
      simp
    have hzero2 : r₂ = 0 := by
      change Real.sqrt (((0 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 0, (fwild₂ (x i) - fhat (x i)) ^ 2) = 0
      simp
    rw [masterBoundB2_eq_zero_of_empNorm_eq_zero hzero1,
      masterBoundB2_eq_zero_of_empNorm_eq_zero hzero2]
  · rcases (empNorm_nonneg x (fwild₁ - fhat)).eq_or_lt with h1_zero | h1_pos
    · have hz1 : r₁ = 0 := h1_zero.symm
      rw [masterBoundB2_eq_zero_of_empNorm_eq_zero hz1]
      have hW_zero : wildComplexity x F y fhat ftil ε r₂ = 0 :=
        wildComplexity_eq_zero_of_empNorm_wildRefit_eq_zero hn hF hfhat hρ₁ hwild₁ hz1
          (empNorm_nonneg x _)
      rw [masterBoundB2_def]
      dsimp
      split_ifs
      · exact le_rfl
      · change 2 * wildComplexity x F y fhat ftil ε r₂ / r₂ ≤ 0
        rw [hW_zero]
        norm_num
    · have h2_pos : 0 < r₂ := h1_pos.trans_le hr_le
      rw [masterBoundB2_eq_two_mul_wildComplexity_div x F y fhat ftil fwild₂ ε h2_pos,
        masterBoundB2_eq_two_mul_wildComplexity_div x F y fhat ftil fwild₁ ε h1_pos]
      have hdiv := wildComplexity_div_antitone x F y fhat ftil ε hF hfhat h1_pos hr_le
      have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [mul_div_assoc] using hmul

/-! ### 3. Deterministic and high-probability quadratic and linear Master Bounds -/

private lemma le_add_sqrt_of_sq_le_mul_add {x p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : x ^ 2 ≤ p * x + q) :
    x ≤ p + Real.sqrt q := by
  have hsq : (x - p / 2) ^ 2 ≤ (Real.sqrt q + p / 2) ^ 2 := by
    rw [sub_sq, add_sq, Real.sq_sqrt hq]
    have hpq : 0 ≤ p * Real.sqrt q := mul_nonneg hp (Real.sqrt_nonneg q)
    linarith
  have hle : x - p / 2 ≤ Real.sqrt q + p / 2 :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  linarith

private lemma sqrt_add_le_add_sqrt' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Deterministic quadratic Master Bound deduction: from the wild-refit estimation error inequality
of Theorem 2(b), replacing $\max\{r_{\mathrm{wild}}^2,
(\widehat{r}_n / r_{\mathrm{wild}}) W_n((2 + 1/t) r_{\mathrm{wild}})\}$ with
$\max\{B(\rho)^2, (1 + 1/(2t)) B(\rho) \widehat{r}_n\}$. -/
theorem estError_sq_le_masterBound_of_sq_le_max_wildRefit {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (fstar fproj fhat ftil fwild : X → ℝ)
    (w : Fin n → ℝ) (ε : Fin n → Bool) (hF : Convex ℝ F) (hfhat : fhat ∈ F)
    {t : ℝ} (ht : 0 < t)
    (h15b :
      let rhat := empNorm x (fhat - fproj)
      let rwild := empNorm x (fwild - fhat)
      rhat ^ 2 ≤
        max (max (rwild ^ 2)
              (if rwild = 0 then 0 else
                (rhat / rwild) *
                  wildComplexity x F (fun i ↦ fstar (x i) + w i) fhat ftil ε
                    ((2 + 1 / t) * rwild)))
            (t ^ 4 / (n : ℝ)) +
          (6 * vecInfNorm w / t) * rhat ^ 2 +
          pilotError x F fstar fhat ftil ε ((2 + 1 / t) * rhat)) :
    let y : Fin n → ℝ := fun i ↦ fstar (x i) + w i
    let rhat := empNorm x (fhat - fproj)
    let B := masterBoundB x F y fhat ftil fwild ε
    rhat ^ 2 ≤
      max (max (B ^ 2) ((1 + 1 / (2 * t)) * B * rhat)) (t ^ 4 / (n : ℝ)) +
        (6 * vecInfNorm w / t) * rhat ^ 2 +
        pilotError x F fstar fhat ftil ε ((2 + 1 / t) * rhat) := by
  dsimp only at h15b ⊢
  set y : Fin n → ℝ := fun i ↦ fstar (x i) + w i
  set rhat : ℝ := empNorm x (fhat - fproj)
  set rwild : ℝ := empNorm x (fwild - fhat)
  set B : ℝ := masterBoundB x F y fhat ftil fwild ε
  have hrhat_nonneg : 0 ≤ rhat := empNorm_nonneg x (fhat - fproj)
  have hB_nonneg : 0 ≤ B := masterBoundB_nonneg x F y fhat ftil fwild ε
  have hB1_le : rwild ≤ B := by
    change masterBoundB1 x fhat fwild ≤ masterBoundB x F y fhat ftil fwild ε
    rw [masterBoundB_def]
    exact le_max_left _ _
  have hB1_sq : rwild ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (empNorm_nonneg x _) hB1_le 2
  have h12t_nonneg : 0 ≤ (1 : ℝ) + 1 / (2 * t) := by positivity
  have hterm2_le :
      (if rwild = 0 then 0 else
        (rhat / rwild) * wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rwild)) ≤
      (1 + 1 / (2 * t)) * B * rhat := by
    rcases (empNorm_nonneg x (fwild - fhat)).eq_or_lt with hz | hpos
    · have hr0 : rwild = 0 := hz.symm
      simp only [hr0, ↓reduceIte]
      exact mul_nonneg (mul_nonneg h12t_nonneg hB_nonneg) hrhat_nonneg
    · have hrne : rwild ≠ 0 := hpos.ne'
      simp only [hrne, ↓reduceIte]
      have hW_sub :
          wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rwild) ≤
            (2 + 1 / t) * wildComplexity x F y fhat ftil ε rwild :=
        wildComplexity_mul_le_of_ge_one x F y fhat ftil ε hF hfhat
          (by linarith [one_div_nonneg.mpr ht.le]) hpos.le
      have hB2_le : 2 * wildComplexity x F y fhat ftil ε rwild / rwild ≤ B := by
        dsimp [B]
        rw [← masterBoundB2_eq_two_mul_wildComplexity_div x F y fhat ftil fwild ε hpos,
          masterBoundB_def]
        exact le_max_right _ _
      have hdiv_nonneg : 0 ≤ rhat / rwild := div_nonneg hrhat_nonneg hpos.le
      have hstep1 :
          (rhat / rwild) * wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rwild) ≤
            (rhat / rwild) * ((2 + 1 / t) * wildComplexity x F y fhat ftil ε rwild) :=
        mul_le_mul_of_nonneg_left hW_sub hdiv_nonneg
      have hrew :
          (rhat / rwild) * ((2 + 1 / t) * wildComplexity x F y fhat ftil ε rwild) =
            (1 + 1 / (2 * t)) * (2 * wildComplexity x F y fhat ftil ε rwild / rwild) * rhat := by
        field_simp [ht.ne', hrne]
      rw [hrew] at hstep1
      exact hstep1.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hB2_le h12t_nonneg) hrhat_nonneg)
  have hmax_le :
      max (max (rwild ^ 2)
            (if rwild = 0 then 0 else
              (rhat / rwild) * wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rwild)))
          (t ^ 4 / (n : ℝ)) ≤
        max (max (B ^ 2) ((1 + 1 / (2 * t)) * B * rhat)) (t ^ 4 / (n : ℝ)) :=
    max_le_max_right _ (max_le_max hB1_sq hterm2_le)
  linarith

/-- Deterministic linear Master Bound: solving the quadratic inequality
`estError_sq_le_masterBound_of_sq_le_max_wildRefit` for $\widehat{r}_n$ whenever
$\alpha := 1 - 6 \|w\|_\infty / t > 0$, yielding
$$\widehat{r}_n \le \frac{1 + 1 / (2 t)}{\alpha}\, B(\rho) +
\sqrt{\frac{t^4 / n + A_n(\widetilde{f}; (2 + 1/t) \widehat{r}_n)}{\alpha}}.$$ -/
theorem estError_le_masterBound_of_sq_le_max_wildRefit {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (fstar fproj fhat ftil fwild : X → ℝ)
    (w : Fin n → ℝ) (ε : Fin n → Bool) (hF : Convex ℝ F) (hfhat : fhat ∈ F)
    {t : ℝ} (ht : 0 < t) (hnoise : 6 * vecInfNorm w < t)
    (h15b :
      let rhat := empNorm x (fhat - fproj)
      let rwild := empNorm x (fwild - fhat)
      rhat ^ 2 ≤
        max (max (rwild ^ 2)
              (if rwild = 0 then 0 else
                (rhat / rwild) *
                  wildComplexity x F (fun i ↦ fstar (x i) + w i) fhat ftil ε
                    ((2 + 1 / t) * rwild)))
            (t ^ 4 / (n : ℝ)) +
          (6 * vecInfNorm w / t) * rhat ^ 2 +
          pilotError x F fstar fhat ftil ε ((2 + 1 / t) * rhat)) :
    let y : Fin n → ℝ := fun i ↦ fstar (x i) + w i
    let rhat := empNorm x (fhat - fproj)
    let α := 1 - 6 * vecInfNorm w / t
    rhat ≤ ((1 + 1 / (2 * t)) / α) * masterBoundB x F y fhat ftil fwild ε +
      Real.sqrt
        ((t ^ 4 / (n : ℝ) + pilotError x F fstar fhat ftil ε ((2 + 1 / t) * rhat)) / α) := by
  dsimp only
  set y : Fin n → ℝ := fun i ↦ fstar (x i) + w i
  set rhat : ℝ := empNorm x (fhat - fproj)
  set B : ℝ := masterBoundB x F y fhat ftil fwild ε
  set α : ℝ := 1 - 6 * vecInfNorm w / t
  set A : ℝ := pilotError x F fstar fhat ftil ε ((2 + 1 / t) * rhat)
  set q : ℝ := (t ^ 4 / (n : ℝ) + A) / α
  have hsq_master :=
    estError_sq_le_masterBound_of_sq_le_max_wildRefit x F fstar fproj fhat ftil fwild w ε
      hF hfhat ht h15b
  dsimp only at hsq_master
  have hdiv_lt : 6 * vecInfNorm w / t < 1 := (div_lt_one ht).mpr hnoise
  have hα_pos : 0 < α := sub_pos.mpr hdiv_lt
  have hα_le_one : α ≤ 1 := by
    have : 0 ≤ 6 * vecInfNorm w / t :=
      div_nonneg (mul_nonneg (by norm_num) (vecInfNorm_nonneg w)) ht.le
    dsimp [α]
    linarith
  have hB_nonneg : 0 ≤ B := masterBoundB_nonneg x F y fhat ftil fwild ε
  have hrhat_nonneg : 0 ≤ rhat := empNorm_nonneg x _
  have hA_nonneg : 0 ≤ A :=
    pilotError_nonneg hfhat (mul_nonneg (by positivity) hrhat_nonneg)
  have ht4_nonneg : 0 ≤ t ^ 4 / (n : ℝ) := by positivity
  have hq_nonneg : 0 ≤ q := div_nonneg (add_nonneg ht4_nonneg hA_nonneg) hα_pos.le
  have h12t_ge_one : 1 ≤ (1 : ℝ) + 1 / (2 * t) := by
    have : 0 ≤ 1 / (2 * t) := by positivity
    linarith
  have hp_nonneg : 0 ≤ ((1 + 1 / (2 * t)) / α) * B :=
    mul_nonneg (div_nonneg (by positivity) hα_pos.le) hB_nonneg
  have hα_rhat : α * rhat ^ 2 ≤
      max (max (B ^ 2) ((1 + 1 / (2 * t)) * B * rhat)) (t ^ 4 / (n : ℝ)) + A := by
    have heq : α * rhat ^ 2 = rhat ^ 2 - (6 * vecInfNorm w / t) * rhat ^ 2 := by
      dsimp [α]
      ring
    linarith
  have hsqrt_le : B / Real.sqrt α ≤ ((1 + 1 / (2 * t)) / α) * B := by
    have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    have hα_le_sqrt : α ≤ Real.sqrt α := by
      have : α ^ 2 ≤ α * 1 := by nlinarith
      exact Real.le_sqrt_of_sq_le (by simpa [mul_one] using this)
    have hdiv1 : B / Real.sqrt α ≤ B / α :=
      div_le_div_of_nonneg_left hB_nonneg hα_pos hα_le_sqrt
    have hdiv2 : B / α ≤ ((1 + 1 / (2 * t)) / α) * B := by
      calc
        B / α = (1 / α) * B := by ring
        _ ≤ ((1 + 1 / (2 * t)) / α) * B :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right h12t_ge_one hα_pos.le) hB_nonneg
    exact hdiv1.trans hdiv2
  rcases le_total (max (B ^ 2) ((1 + 1 / (2 * t)) * B * rhat)) (t ^ 4 / (n : ℝ)) with
      hmax_le | hmax_ge
  · rw [max_eq_right hmax_le] at hα_rhat
    have hsq_q : rhat ^ 2 ≤ q := (le_div_iff₀ hα_pos).mpr (by linarith)
    have hrhat_le : rhat ≤ Real.sqrt q := Real.le_sqrt_of_sq_le hsq_q
    linarith
  · rw [max_eq_left hmax_ge] at hα_rhat
    rcases le_total (B ^ 2) ((1 + 1 / (2 * t)) * B * rhat) with hB2_le | hB2_ge
    · rw [max_eq_right hB2_le] at hα_rhat
      have hsq_lin : rhat ^ 2 ≤ (((1 + 1 / (2 * t)) / α) * B) * rhat + q := by
        have hdiv : α * rhat ^ 2 / α ≤ ((1 + 1 / (2 * t)) * B * rhat + (t ^ 4 / (n : ℝ) + A)) / α :=
          div_le_div_of_nonneg_right (by linarith) hα_pos.le
        have hleft : α * rhat ^ 2 / α = rhat ^ 2 := by field_simp [hα_pos.ne']
        have hright :
            ((1 + 1 / (2 * t)) * B * rhat + (t ^ 4 / (n : ℝ) + A)) / α =
              (((1 + 1 / (2 * t)) / α) * B) * rhat + q := by
          dsimp [q]
          ring
        rw [hleft, hright] at hdiv
        exact hdiv
      exact le_add_sqrt_of_sq_le_mul_add hp_nonneg hq_nonneg hsq_lin
    · rw [max_eq_left hB2_ge] at hα_rhat
      have hsq_sum : rhat ^ 2 ≤ (B / Real.sqrt α) ^ 2 + q := by
        have hdiv : α * rhat ^ 2 / α ≤ (B ^ 2 + (t ^ 4 / (n : ℝ) + A)) / α :=
          div_le_div_of_nonneg_right (by linarith) hα_pos.le
        have hleft : α * rhat ^ 2 / α = rhat ^ 2 := by field_simp [hα_pos.ne']
        have hright : (B ^ 2 + (t ^ 4 / (n : ℝ) + A)) / α = (B / Real.sqrt α) ^ 2 + q := by
          rw [div_pow, Real.sq_sqrt hα_pos.le]
          dsimp [q]
          ring
        rw [hleft, hright] at hdiv
        exact hdiv
      have hrhat_sqrt : rhat ≤ Real.sqrt ((B / Real.sqrt α) ^ 2 + q) :=
        Real.le_sqrt_of_sq_le hsq_sum
      have hadd := sqrt_add_le_add_sqrt' (sq_nonneg (B / Real.sqrt α)) hq_nonneg
      have hB_sqrt_eq : Real.sqrt ((B / Real.sqrt α) ^ 2) = B / Real.sqrt α :=
        Real.sqrt_sq (div_nonneg hB_nonneg (Real.sqrt_nonneg α))
      rw [hB_sqrt_eq] at hadd
      exact hrhat_sqrt.trans (hadd.trans (add_le_add hsqrt_le le_rfl))

/-- High-probability quadratic Master Bound on `jointRademacherMeasure n`: under convex
constrained wild refitting around a firmly non-expansive estimator $\mathcal{M}$, for any $n > 0$,
$\rho > 0$, and $t \ge 3$, with probability at least $1 - 2 e^{-t^2}$,
$$\widehat{r}_n^2 \le \max\Big\{B(\rho)^2, \Big(1 + \frac{1}{2 t}\Big) B(\rho)
\widehat{r}_n, \frac{t^4}{n}\Big\} + \frac{6 \|w\|_\infty}{t} \widehat{r}_n^2 +
A_n\Big(\widetilde{f}; \Big(2 + \frac{1}{t}\Big) \widehat{r}_n\Big).$$ -/
theorem measureReal_estError_sq_le_masterBound {X : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (F : Set (X → ℝ)) (M : (Fin n → ℝ) → (X → ℝ))
    (fstar fproj : X → ℝ) (fhat ftil : RademacherVec n → (X → ℝ))
    (fwild : RademacherVec n → RademacherVec n → (X → ℝ)) (wMag : Fin n → ℝ)
    (ρ : RademacherVec n → RademacherVec n → ℝ)
    (hF : Convex ℝ F) (hM : IsFirmlyNonExpansiveAround x M fstar)
    (hfproj_eq : fproj = M (fun i ↦ fstar (x i)))
    (hfhat_eq : ∀ εw, fhat εw = M (fun i ↦ fstar (x i) + signedNoise wMag εw i))
    (hfproj : fproj ∈ F) (hfhat : ∀ εw, fhat εw ∈ F)
    (hρ : ∀ εw ε, 0 < ρ εw ε)
    (hwild : ∀ εw ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i)
        (fhat εw) (ftil εw) (ρ εw ε) ε)
      (fwild εw ε))
    {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω : RademacherVec n × RademacherVec n |
          let y := fun i ↦ fstar (x i) + signedNoise wMag ω.1 i
          let rhat := empNorm x (fhat ω.1 - fproj)
          let B := masterBoundB x F y (fhat ω.1) (ftil ω.1) (fwild ω.1 ω.2) ω.2
          rhat ^ 2 ≤
            max (max (B ^ 2) ((1 + 1 / (2 * t)) * B * rhat)) (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm wMag / t) * rhat ^ 2 +
              pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)} := by
  have ht_pos : 0 < t := by linarith
  refine (measureReal_estError_sq_le_max_wildRefit hn x F M fstar fproj fhat ftil fwild wMag ρ
    hF hM hfproj_eq hfhat_eq hfproj hfhat hρ hwild ht).trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [← vecInfNorm_signedNoise wMag ω.1] at hω ⊢
  exact estError_sq_le_masterBound_of_sq_le_max_wildRefit x F fstar fproj (fhat ω.1) (ftil ω.1)
    (fwild ω.1 ω.2) (signedNoise wMag ω.1) ω.2 hF (hfhat ω.1) ht_pos hω

/-- High-probability linear Master Bound on `jointRademacherMeasure n`: under the assumptions of
`measureReal_estError_sq_le_masterBound` together with $6 \|w_{\mathrm{mag}}\|_\infty < t$, with
probability at least $1 - 2 e^{-t^2}$,
$$\widehat{r}_n \le \frac{1 + 1 / (2 t)}{1 - 6 \|w_{\mathrm{mag}}\|_\infty / t}\, B(\rho) +
\sqrt{\frac{t^4 / n + A_n(\widetilde{f}; (2 + 1/t) \widehat{r}_n)}
{1 - 6 \|w_{\mathrm{mag}}\|_\infty / t}}.$$ -/
theorem measureReal_estError_le_masterBound {X : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (F : Set (X → ℝ)) (M : (Fin n → ℝ) → (X → ℝ))
    (fstar fproj : X → ℝ) (fhat ftil : RademacherVec n → (X → ℝ))
    (fwild : RademacherVec n → RademacherVec n → (X → ℝ)) (wMag : Fin n → ℝ)
    (ρ : RademacherVec n → RademacherVec n → ℝ)
    (hF : Convex ℝ F) (hM : IsFirmlyNonExpansiveAround x M fstar)
    (hfproj_eq : fproj = M (fun i ↦ fstar (x i)))
    (hfhat_eq : ∀ εw, fhat εw = M (fun i ↦ fstar (x i) + signedNoise wMag εw i))
    (hfproj : fproj ∈ F) (hfhat : ∀ εw, fhat εw ∈ F)
    (hρ : ∀ εw ε, 0 < ρ εw ε)
    (hwild : ∀ εw ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i)
        (fhat εw) (ftil εw) (ρ εw ε) ε)
      (fwild εw ε))
    {t : ℝ} (ht : 3 ≤ t) (hnoise : 6 * vecInfNorm wMag < t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω : RademacherVec n × RademacherVec n |
          let y := fun i ↦ fstar (x i) + signedNoise wMag ω.1 i
          let rhat := empNorm x (fhat ω.1 - fproj)
          let α := 1 - 6 * vecInfNorm wMag / t
          rhat ≤
            ((1 + 1 / (2 * t)) / α) *
                masterBoundB x F y (fhat ω.1) (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              Real.sqrt ((t ^ 4 / (n : ℝ) +
                pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)) / α)} := by
  have ht_pos : 0 < t := by linarith
  refine (measureReal_estError_sq_le_max_wildRefit hn x F M fstar fproj fhat ftil fwild wMag ρ
    hF hM hfproj_eq hfhat_eq hfproj hfhat hρ hwild ht).trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [← vecInfNorm_signedNoise wMag ω.1] at hω ⊢
  exact estError_le_masterBound_of_sq_le_max_wildRefit x F fstar fproj (fhat ω.1) (ftil ω.1)
    (fwild ω.1 ω.2) (signedNoise wMag ω.1) ω.2 hF (hfhat ω.1) ht_pos
    (by rwa [vecInfNorm_signedNoise]) hω

/-- General-noise quadratic Master Bound under `IsIndepSymmetricNoise μ w` for a firmly
non-expansive coordinatewise measurable estimator $\mathcal{M} : \mathbb{R}^n \to \mathcal{F}$
into a compact convex class $\mathcal{F}$. -/
theorem measureReal_estError_sq_le_masterBound_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (hF : Convex ℝ F)
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F))
    (M : (Fin n → ℝ) → (X → ℝ)) (fstar : X → ℝ)
    (hM : IsFirmlyNonExpansiveAround x M fstar)
    (hM_mem : ∀ y : Fin n → ℝ, M y ∈ F)
    (hM_meas : ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i)))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (ftil : Ω → (X → ℝ))
    (fwild : Ω → RademacherVec n → (X → ℝ)) (ρ : Ω → RademacherVec n → ℝ)
    (hρ : ∀ ω ε, 0 < ρ ω ε)
    (hwild : ∀ ω ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + w ω i)
        (M (fun i ↦ fstar (x i) + w ω i)) (ftil ω) (ρ ω ε) ε)
      (fwild ω ε))
    {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let y := fun i ↦ fstar (x i) + w ω.1 i
          let fproj := M (fun i ↦ fstar (x i))
          let fhat := M y
          let rhat := empNorm x (fhat - fproj)
          let B := masterBoundB x F y fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2
          rhat ^ 2 ≤
            max (max (B ^ 2) ((1 + 1 / (2 * t)) * B * rhat)) (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
              pilotError x F fstar fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)} := by
  have ht_pos : 0 < t := by linarith
  refine (measureReal_estError_sq_le_max_wildRefit_of_isIndepSymmetricNoise
    hn x F hF hK M fstar hM hM_mem hM_meas hw ftil fwild ρ hρ hwild ht).trans
      (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact estError_sq_le_masterBound_of_sq_le_max_wildRefit x F fstar
    (M (fun i ↦ fstar (x i))) (M (fun i ↦ fstar (x i) + w ω.1 i)) (ftil ω.1)
    (fwild ω.1 ω.2) (w ω.1) ω.2 hF (hM_mem _) ht_pos hω

/-- General-noise linear Master Bound under `IsIndepSymmetricNoise μ w` for a firmly
non-expansive coordinatewise measurable estimator into a compact convex class $\mathcal{F}$,
localized on the event $6 \|w\|_\infty < t$ (so heavy-tailed/unbounded noise distributions remain
in scope). -/
theorem measureReal_estError_le_masterBound_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (hF : Convex ℝ F)
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F))
    (M : (Fin n → ℝ) → (X → ℝ)) (fstar : X → ℝ)
    (hM : IsFirmlyNonExpansiveAround x M fstar)
    (hM_mem : ∀ y : Fin n → ℝ, M y ∈ F)
    (hM_meas : ∀ i : Fin n, Measurable (fun y : Fin n → ℝ ↦ M y (x i)))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (ftil : Ω → (X → ℝ))
    (fwild : Ω → RademacherVec n → (X → ℝ)) (ρ : Ω → RademacherVec n → ℝ)
    (hρ : ∀ ω ε, 0 < ρ ω ε)
    (hwild : ∀ ω ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + w ω i)
        (M (fun i ↦ fstar (x i) + w ω i)) (ftil ω) (ρ ω ε) ε)
      (fwild ω ε))
    {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | 6 * vecInfNorm (w ω.1) < t →
          let y := fun i ↦ fstar (x i) + w ω.1 i
          let fproj := M (fun i ↦ fstar (x i))
          let fhat := M y
          let rhat := empNorm x (fhat - fproj)
          let α := 1 - 6 * vecInfNorm (w ω.1) / t
          rhat ≤
            ((1 + 1 / (2 * t)) / α) *
                masterBoundB x F y fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              Real.sqrt ((t ^ 4 / (n : ℝ) +
                pilotError x F fstar fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)) / α)} := by
  have ht_pos : 0 < t := by linarith
  refine (measureReal_estError_sq_le_max_wildRefit_of_isIndepSymmetricNoise
    hn x F hF hK M fstar hM hM_mem hM_meas hw ftil fwild ρ hρ hwild ht).trans
      (measureReal_mono ?_)
  intro ω hω hnoise
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact estError_le_masterBound_of_sq_le_max_wildRefit x F fstar
    (M (fun i ↦ fstar (x i))) (M (fun i ↦ fstar (x i) + w ω.1 i)) (ftil ω.1)
    (fwild ω.1 ω.2) (w ω.1) ω.2 hF (hM_mem _) ht_pos hnoise hω

/-- Convex constrained least-squares specialization of
`measureReal_estError_sq_le_masterBound_of_isIndepSymmetricNoise`, requiring no explicit
compactness or measurability assumptions beyond `Convex ℝ F` and global constrained least-squares
optimality of `M`. -/
theorem measureReal_estError_sq_le_masterBound_clse_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (hF : Convex ℝ F)
    (M : (Fin n → ℝ) → (X → ℝ)) (hM : ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) (ftil : Ω → (X → ℝ))
    (fwild : Ω → RademacherVec n → (X → ℝ)) (ρ : Ω → RademacherVec n → ℝ)
    (hρ : ∀ ω ε, 0 < ρ ω ε)
    (hwild : ∀ ω ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + w ω i)
        (M (fun i ↦ fstar (x i) + w ω i)) (ftil ω) (ρ ω ε) ε)
      (fwild ω ε))
    {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | let y := fun i ↦ fstar (x i) + w ω.1 i
          let fproj := M (fun i ↦ fstar (x i))
          let fhat := M y
          let rhat := empNorm x (fhat - fproj)
          let B := masterBoundB x F y fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2
          rhat ^ 2 ≤
            max (max (B ^ 2) ((1 + 1 / (2 * t)) * B * rhat)) (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm (w ω.1) / t) * rhat ^ 2 +
              pilotError x F fstar fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)} := by
  have ht_pos : 0 < t := by linarith
  refine (measureReal_estError_sq_le_max_wildRefit_clse_of_isIndepSymmetricNoise
    hn x F hF M hM hw fstar ftil fwild ρ hρ hwild ht).trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact estError_sq_le_masterBound_of_sq_le_max_wildRefit x F fstar
    (M (fun i ↦ fstar (x i))) (M (fun i ↦ fstar (x i) + w ω.1 i)) (ftil ω.1)
    (fwild ω.1 ω.2) (w ω.1) ω.2 hF (hM _).1 ht_pos hω

/-- Convex constrained least-squares specialization of
`measureReal_estError_le_masterBound_of_isIndepSymmetricNoise`, localized on the event
$6 \|w\|_\infty < t$. -/
theorem measureReal_estError_le_masterBound_clse_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (hF : Convex ℝ F)
    (M : (Fin n → ℝ) → (X → ℝ)) (hM : ∀ y : Fin n → ℝ, IsConstrainedLeastSquaresEst x F y (M y))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar : X → ℝ) (ftil : Ω → (X → ℝ))
    (fwild : Ω → RademacherVec n → (X → ℝ)) (ρ : Ω → RademacherVec n → ℝ)
    (hρ : ∀ ω ε, 0 < ρ ω ε)
    (hwild : ∀ ω ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + w ω i)
        (M (fun i ↦ fstar (x i) + w ω i)) (ftil ω) (ρ ω ε) ε)
      (fwild ω ε))
    {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | 6 * vecInfNorm (w ω.1) < t →
          let y := fun i ↦ fstar (x i) + w ω.1 i
          let fproj := M (fun i ↦ fstar (x i))
          let fhat := M y
          let rhat := empNorm x (fhat - fproj)
          let α := 1 - 6 * vecInfNorm (w ω.1) / t
          rhat ≤
            ((1 + 1 / (2 * t)) / α) *
                masterBoundB x F y fhat (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              Real.sqrt ((t ^ 4 / (n : ℝ) +
                pilotError x F fstar fhat (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)) / α)} := by
  have ht_pos : 0 < t := by linarith
  refine (measureReal_estError_sq_le_max_wildRefit_clse_of_isIndepSymmetricNoise
    hn x F hF M hM hw fstar ftil fwild ρ hρ hwild ht).trans (measureReal_mono ?_)
  intro ω hω hnoise
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact estError_le_masterBound_of_sq_le_max_wildRefit x F fstar
    (M (fun i ↦ fstar (x i))) (M (fun i ↦ fstar (x i) + w ω.1 i)) (ftil ω.1)
    (fwild ω.1 ω.2) (w ω.1) ω.2 hF (hM _).1 ht_pos hnoise hω

end Papers.arxiv_2506_21460
