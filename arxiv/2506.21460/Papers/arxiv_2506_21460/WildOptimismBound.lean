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

public import Papers.arxiv_2506_21460.WildComplexity
public import Papers.arxiv_2506_21460.RademacherConcentration

/-!
# Wild Optimism Bound (Theorem 1 and Lemmas 2–3)

This module formalizes, under standard Lean axioms, the high-probability upper bound on the true
optimism $\mathrm{Opt}^\star(\widehat{f})$ in terms of the wild optimism
$\mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}})$ (Theorem 1, both globally and
event-localized, together with the fixed-design population excess risk corollary) and the
intermediate projected-optimism concentration and center-shift results (Lemmas 2 and 3, both on the
Rademacher sign model and on general probability spaces under independent symmetric noise) from
Martin J. Wainwright, *"Wild refitting for black box prediction"* (`arXiv:2506.21460v2`).

## Main declarations

- Representation of localized complexities as Rademacher suprema:
  `Papers.arxiv_2506_21460.ballCoeffSet`,
  `Papers.arxiv_2506_21460.ballCoeffSet_nonempty`,
  `Papers.arxiv_2506_21460.sum_sq_ballCoeffSet_le`,
  `Papers.arxiv_2506_21460.projNoiseComplexity_eq_rademacherSup`,
  `Papers.arxiv_2506_21460.projRademacherComplexity_eq_rademacherSup`,
  `Papers.arxiv_2506_21460.integral_projRademacherComplexity_eq`,
  `Papers.arxiv_2506_21460.idealWildComplexity_eq_rademacherSup`.
- Lemma 2 (projected optimism decomposition and Rademacher concentration of $Z_n(r)$, on Rademacher
  product spaces and under general `IsIndepSymmetricNoise`, in `Papers.arxiv_2506_21460`):
  `measureReal_trueOptimism_le_projOptimism_add`,
  `measureReal_joint_trueOptimism_le_projOptimism_add`,
  `measureReal_projNoiseComplexity_le_expected_add`,
  `measureReal_max_projOptimism_projNoiseComplexity_le`,
  `measureReal_max_projOptimism_projRademacherComplexity_le`,
  `measureReal_trueOptimism_le_projOptimism_add_of_isIndepSymmetricNoise`,
  `measureReal_max_projOptimism_projRademacherComplexity_le_of_isIndepSymmetricNoise`,
  `measureReal_trueOptimism_le_expected_projRademacherComplexity_add_two`,
  `measureReal_trueOptimism_le_expected_projRademacherComplexity_add`.
- Lemma 3 (center shift from $f^\dagger$ to $\widehat{f}$ and lower Rademacher concentration of
  $W_n^{\mathrm{ideal}}$, in `Papers.arxiv_2506_21460`):
  `expected_projRademacherComplexity_le_expected_idealWildComplexity_add`,
  `expected_projRademacherComplexity_le_expected_idealWildComplexity_estError`,
  `expected_projRademacherComplexity_le_expected_idealWildComplexity`,
  `measureReal_expected_idealWildComplexity_le`,
  `measureReal_joint_expected_idealWildComplexity_le`,
  `measureReal_expected_projRademacherComplexity_le_idealWildComplexity_add`,
  `measureReal_trueOptimism_le_idealWildComplexity_add_three`,
  `measureReal_trueOptimism_le_idealWildComplexity_add`.
- Theorem 1 (wild optimism bound, event-localized wild optimism bound, and excess risk corollary):
  `Papers.arxiv_2506_21460.measureReal_trueOptimism_le_wildOptimism_add`,
  `Papers.arxiv_2506_21460.measureReal_trueOptimism_le_wildOptimism_add_of_eq`,
  `Papers.arxiv_2506_21460.measureReal_trueOptimism_le_wildOptimism_add_on_event`,
  `Papers.arxiv_2506_21460.measureReal_popExcessRisk_le_empExcessRisk_add_two_mul_wildOptimism`.

## Source correspondence

- `final_wild_refitting.tex` (`arXiv:2506.21460v2`):
  - Section 3.2: Theorem 1 (wild optimism upper bound on true optimism) and excess risk
    consequence.
  - Section 5.1: Lemmas 2 and 3 and assembly of the
    proof of Theorem 1.
  - Section 5.2: conditional sign-symmetry
    and Rademacher concentration proofs of Lemmas 2 and 3.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2506_21460

private lemma measurableSet_of_finite' {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (s : Set Ω) : MeasurableSet s :=
  (Set.toFinite s).measurableSet

/-! ### 1. Identification of localized complexities with `rademacherSup` -/

/-- The set of scaled empirical-ball difference vectors
$v_i(f) = \frac{1}{n} w_{\mathrm{mag}, i} (f(x_i) - g(x_i))$ for $f \in \mathbb{B}_r(g)$,
representing localized noise and Rademacher complexities as instances of `rademacherSup`. -/
noncomputable def ballCoeffSet {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (wMag : Fin n → ℝ) (g : X → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  (fun f : X → ℝ ↦ fun i : Fin n ↦ (n : ℝ)⁻¹ * wMag i * (f (x i) - g (x i))) ''
    empBall x F g r

/-- Definitional unfolding of `ballCoeffSet`. -/
theorem ballCoeffSet_def {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (wMag : Fin n → ℝ) (g : X → ℝ) (r : ℝ) :
    ballCoeffSet x F wMag g r =
      (fun f : X → ℝ ↦ fun i : Fin n ↦ (n : ℝ)⁻¹ * wMag i * (f (x i) - g (x i))) ''
        empBall x F g r :=
  rfl

/-- If the center $g$ belongs to $\mathcal{F}$ and $r \ge 0$, then `ballCoeffSet x F wMag g r` is
non-empty (witnessed by the zero vector at $f = g$). -/
theorem ballCoeffSet_nonempty {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    (wMag : Fin n → ℝ) {g : X → ℝ} {r : ℝ} (hg : g ∈ F) (hr : 0 ≤ r) :
    (ballCoeffSet x F wMag g r).Nonempty :=
  ⟨_, ⟨g, self_mem_empBall hg hr, rfl⟩⟩

/-- Every coefficient vector $v \in \mathrm{ballCoeffSet}(x, \mathcal{F}, w_{\mathrm{mag}}, g, r)$
has Euclidean squared norm bounded above by $(\|w_{\mathrm{mag}}\|_\infty r / \sqrt{n})^2$. -/
theorem sum_sq_ballCoeffSet_le {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {wMag : Fin n → ℝ} {g : X → ℝ} {r : ℝ} {v : Fin n → ℝ}
    (hv : v ∈ ballCoeffSet x F wMag g r) :
    ∑ i : Fin n, (v i) ^ 2 ≤ (vecInfNorm wMag * r / Real.sqrt (n : ℝ)) ^ 2 := by
  rcases hv with ⟨f, hf, rfl⟩
  refine (sum_sq_mul_le_of_empNorm_le wMag hf).trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_eq_inv_mul]
  ring

/-- Multiplying `signedNoise wMag εw` coordinatewise by `rademacherSign (ε i)` yields
`signedNoise wMag (rademacherMul εw ε)`. -/
theorem rademacherSign_mul_signedNoise {n : ℕ} (wMag : Fin n → ℝ) (εw ε : RademacherVec n) :
    (fun i : Fin n ↦ ProbabilityTheory.rademacherSign (ε i) * signedNoise wMag εw i) =
      signedNoise wMag (rademacherMul εw ε) := by
  ext i
  change ProbabilityTheory.rademacherSign (ε i) *
      (ProbabilityTheory.rademacherSign (εw i) * wMag i) =
    ProbabilityTheory.rademacherSign (rademacherMul εw ε i) * wMag i
  rw [rademacherSign_rademacherMul]
  ring

/-- For any vector $u \in \mathbb{R}^n$ and Rademacher signs $\varepsilon$, the empirical inner
product $\langle \varepsilon \odot u, f \rangle_n$ equals the Rademacher linear form with
coefficients $v_i = \frac{1}{n} u_i f(x_i)$. -/
theorem empInnerVec_rademacherSign_mul_eq_rademacherLinear {X : Type*} {n : ℕ}
    (x : Fin n → X) (u : Fin n → ℝ) (ε : RademacherVec n) (f : X → ℝ) :
    empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * u i) f =
      rademacherLinear (fun i : Fin n ↦ (n : ℝ)⁻¹ * u i * f (x i)) ε := by
  rw [rademacherLinear_def]
  change (n : ℝ)⁻¹ * ∑ i : Fin n, (ProbabilityTheory.rademacherSign (ε i) * u i) * f (x i) =
    ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * ((n : ℝ)⁻¹ * u i * f (x i))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For signed noise $w = \varepsilon_w \odot w_{\mathrm{mag}}$, the empirical inner product
$\langle w, f \rangle_n$ equals the Rademacher linear form with coefficients
$v_i = \frac{1}{n} w_{\mathrm{mag}, i} f(x_i)$. -/
theorem empInnerVec_signedNoise_eq_rademacherLinear {X : Type*} {n : ℕ} (x : Fin n → X)
    (wMag : Fin n → ℝ) (εw : RademacherVec n) (f : X → ℝ) :
    empInnerVec x (signedNoise wMag εw) f =
      rademacherLinear (fun i : Fin n ↦ (n : ℝ)⁻¹ * wMag i * f (x i)) εw :=
  empInnerVec_rademacherSign_mul_eq_rademacherLinear x wMag εw f

/-- Identification of the localized noise complexity $Z_n(r)$ under signed noise
$w = \varepsilon_w \odot w_{\mathrm{mag}}$ with `rademacherSup` over `ballCoeffSet`. -/
theorem projNoiseComplexity_eq_rademacherSup {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (εw : RademacherVec n) (fproj : X → ℝ) (r : ℝ) :
    projNoiseComplexity x F (signedNoise wMag εw) fproj r =
      rademacherSup (ballCoeffSet x F wMag fproj r) εw := by
  rw [rademacherSup_def, ballCoeffSet_def, Set.image_image]
  change sSup ((fun f : X → ℝ ↦ empInnerVec x (signedNoise wMag εw) (f - fproj)) ''
      empBall x F fproj r) =
    sSup ((fun f : X → ℝ ↦ ∑ i : Fin n, ProbabilityTheory.rademacherSign (εw i) *
      ((n : ℝ)⁻¹ * wMag i * (f (x i) - fproj (x i)))) '' empBall x F fproj r)
  congr 2
  ext f
  exact empInnerVec_signedNoise_eq_rademacherLinear x wMag εw (f - fproj)

/-- Identification of the Rademacher-symmetrized localized noise complexity $Z_n^\varepsilon(r)$
under signed noise $w = \varepsilon_w \odot w_{\mathrm{mag}}$ with `rademacherSup` evaluated at the
product sign vector `rademacherMul εw ε`. -/
theorem projRademacherComplexity_eq_rademacherSup {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (εw : RademacherVec n) (fproj : X → ℝ)
    (ε : RademacherVec n) (r : ℝ) :
    projRademacherComplexity x F (signedNoise wMag εw) fproj ε r =
      rademacherSup (ballCoeffSet x F wMag fproj r) (rademacherMul εw ε) := by
  change sSup ((fun f : X → ℝ ↦
      empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * signedNoise wMag εw i)
        (f - fproj)) '' empBall x F fproj r) =
    rademacherSup (ballCoeffSet x F wMag fproj r) (rademacherMul εw ε)
  rw [rademacherSign_mul_signedNoise]
  exact projNoiseComplexity_eq_rademacherSup x F wMag (rademacherMul εw ε) fproj r

/-- Sign-invariance of the conditional Rademacher expectation
$\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)]$: for every noise-sign realization $\varepsilon_w$, the
expectation of $Z_n^\varepsilon(r)$ over $\varepsilon$ equals the unconditional Rademacher
expectation of `rademacherSup` over `ballCoeffSet x F wMag fproj r`. -/
theorem integral_projRademacherComplexity_eq {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (εw : RademacherVec n) (fproj : X → ℝ) (r : ℝ) :
    ∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε r ∂(rademacherMeasure n) =
      ∫ ε', rademacherSup (ballCoeffSet x F wMag fproj r) ε' ∂(rademacherMeasure n) := by
  simp_rw [projRademacherComplexity_eq_rademacherSup]
  exact integral_rademacherMul_left εw (rademacherSup (ballCoeffSet x F wMag fproj r))

/-- Equality between the conditional Rademacher expectation
$\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)]$ and the noise-sign expectation
$\mathbb{E}_{\varepsilon_w'}[Z_n(r)]$ under signed noise. -/
theorem integral_projRademacherComplexity_eq_integral_projNoiseComplexity {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (εw : RademacherVec n)
    (fproj : X → ℝ) (r : ℝ) :
    ∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε r ∂(rademacherMeasure n) =
      ∫ εw', projNoiseComplexity x F (signedNoise wMag εw') fproj r ∂(rademacherMeasure n) := by
  rw [integral_projRademacherComplexity_eq]
  simp_rw [projNoiseComplexity_eq_rademacherSup]

/-- Identification of the idealized wild complexity $W_n^{\mathrm{ideal}}(r)$ under signed noise
$w = \varepsilon_w \odot w_{\mathrm{mag}}$ with `rademacherSup` over
`ballCoeffSet x F wMag fhat r` evaluated at `rademacherMul εw ε`. -/
theorem idealWildComplexity_eq_rademacherSup {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (εw : RademacherVec n) (fhat : X → ℝ)
    (ε : RademacherVec n) (r : ℝ) :
    idealWildComplexity x F (signedNoise wMag εw) fhat ε r =
      rademacherSup (ballCoeffSet x F wMag fhat r) (rademacherMul εw ε) := by
  change sSup ((fun f : X → ℝ ↦
      empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * signedNoise wMag εw i)
        (f - fhat)) '' empBall x F fhat r) =
    rademacherSup (ballCoeffSet x F wMag fhat r) (rademacherMul εw ε)
  rw [rademacherSign_mul_signedNoise]
  exact projNoiseComplexity_eq_rademacherSup x F wMag (rademacherMul εw ε) fhat r

/-- Sign-invariance of the conditional Rademacher expectation
$\mathbb{E}_\varepsilon[W_n^{\mathrm{ideal}}(r)]$ for any fixed $\varepsilon_w$ and center
$\widehat{f}$. -/
theorem integral_idealWildComplexity_eq {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (εw : RademacherVec n) (fhat : X → ℝ) (r : ℝ) :
    ∫ ε, idealWildComplexity x F (signedNoise wMag εw) fhat ε r ∂(rademacherMeasure n) =
      ∫ ε', rademacherSup (ballCoeffSet x F wMag fhat r) ε' ∂(rademacherMeasure n) := by
  simp_rw [idealWildComplexity_eq_rademacherSup]
  exact integral_rademacherMul_left εw (rademacherSup (ballCoeffSet x F wMag fhat r))

private lemma measureReal_rademacherSup_ballCoeffSet_sub_mean_gt_le {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) {g : X → ℝ}
    (hg : g ∈ F) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (rademacherMeasure n).real
        {ε | ∫ ε', rademacherSup (ballCoeffSet x F wMag g r) ε' ∂(rademacherMeasure n) +
            r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          rademacherSup (ballCoeffSet x F wMag g r) ε} ≤
      Real.exp (-(t ^ 2)) := by
  have hV : (ballCoeffSet x F wMag g r).Nonempty := ballCoeffSet_nonempty wMag hg hr
  have hL_nonneg : 0 ≤ vecInfNorm wMag * r / Real.sqrt (n : ℝ) :=
    div_nonneg (mul_nonneg (vecInfNorm_nonneg wMag) hr) (Real.sqrt_nonneg _)
  have hmul : r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) =
      2 * (vecInfNorm wMag * r / Real.sqrt (n : ℝ)) * t := by ring
  rw [hmul]
  exact measureReal_rademacherSup_sub_mean_gt_le hV hL_nonneg
    (fun _ hv ↦ sum_sq_ballCoeffSet_le hv) ht

private lemma measureReal_mean_sub_rademacherSup_ballCoeffSet_gt_le {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) {g : X → ℝ}
    (hg : g ∈ F) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (rademacherMeasure n).real
        {ε | rademacherSup (ballCoeffSet x F wMag g r) ε +
            r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          ∫ ε', rademacherSup (ballCoeffSet x F wMag g r) ε' ∂(rademacherMeasure n)} ≤
      Real.exp (-(t ^ 2)) := by
  have hV : (ballCoeffSet x F wMag g r).Nonempty := ballCoeffSet_nonempty wMag hg hr
  have hL_nonneg : 0 ≤ vecInfNorm wMag * r / Real.sqrt (n : ℝ) :=
    div_nonneg (mul_nonneg (vecInfNorm_nonneg wMag) hr) (Real.sqrt_nonneg _)
  have hset :
      {ε : RademacherVec n |
        rademacherSup (ballCoeffSet x F wMag g r) ε +
            r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          ∫ ε', rademacherSup (ballCoeffSet x F wMag g r) ε' ∂(rademacherMeasure n)} =
      {ε : RademacherVec n |
        rademacherSup (ballCoeffSet x F wMag g r) ε <
          ∫ ε', rademacherSup (ballCoeffSet x F wMag g r) ε' ∂(rademacherMeasure n) -
            2 * (vecInfNorm wMag * r / Real.sqrt (n : ℝ)) * t} := by
    ext ε
    simp only [Set.mem_ofPred_eq]
    have hmul : r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) =
        2 * (vecInfNorm wMag * r / Real.sqrt (n : ℝ)) * t := by ring
    rw [hmul]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact measureReal_mean_sub_rademacherSup_gt_le hV hL_nonneg
    (fun _ hv ↦ sum_sq_ballCoeffSet_le hv) ht

/-! ### 2. Lemma 2: Projected optimism bound and Rademacher concentration of $Z_n(r)$ -/

/-- Upper tail bound on the linear projection bias term
$\langle \varepsilon_w \odot w_{\mathrm{mag}}, f^\dagger - f^* \rangle_n$ under
`rademacherMeasure n`. -/
theorem measureReal_empInnerVec_signedNoise_gt_le {X : Type*} {n : ℕ} (x : Fin n → X)
    (wMag : Fin n → ℝ) (fstar fproj : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (rademacherMeasure n).real
        {εw | (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar) <
          empInnerVec x (signedNoise wMag εw) (fproj - fstar)} ≤
      Real.exp (-(t ^ 2)) := by
  set v : Fin n → ℝ := fun i ↦ (n : ℝ)⁻¹ * wMag i * (fproj (x i) - fstar (x i))
  set L : ℝ := vecInfNorm wMag * empNorm x (fproj - fstar) / Real.sqrt (n : ℝ)
  have hL_nonneg : 0 ≤ L :=
    div_nonneg (mul_nonneg (vecInfNorm_nonneg wMag) (empNorm_nonneg x (fproj - fstar)))
      (Real.sqrt_nonneg _)
  have hL_sq : ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2 := by
    refine (sum_sq_mul_le_of_empNorm_sub_le wMag (le_refl (empNorm x (fproj - fstar)))).trans_eq ?_
    dsimp [L]
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_eq_inv_mul]
    ring
  have hset :
      {εw : RademacherVec n |
        (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar) <
          empInnerVec x (signedNoise wMag εw) (fproj - fstar)} =
      {εw : RademacherVec n | 2 * L * t < rademacherLinear v εw} := by
    ext εw
    simp only [Set.mem_ofPred_eq, empInnerVec_signedNoise_eq_rademacherLinear]
    have hmul : (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar) =
        2 * L * t := by
      dsimp [L]
      ring
    rw [hmul]
    rfl
  rw [hset]
  exact measureReal_rademacherLinear_gt_two_le hL_nonneg hL_sq ht

/-- Under signed noise $w = \varepsilon_w \odot w_{\mathrm{mag}}$, for any $t \ge 0$, with
probability at least $1 - e^{-t^2}$ over $\varepsilon_w$, every predictor $\widehat{f}$ satisfies
$\mathrm{Opt}^\star(\widehat{f}) \le \mathrm{Opt}^\dagger(\widehat{f}) +
\|f^\dagger - f^*\|_n \frac{2 \|w_{\mathrm{mag}}\|_\infty t}{\sqrt{n}}$. -/
theorem measureReal_trueOptimism_le_projOptimism_add {X : Type*} {n : ℕ} (x : Fin n → X)
    (wMag : Fin n → ℝ) (fstar fproj : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (rademacherMeasure n).real
        {εw | ∀ fhat : X → ℝ,
          trueOptimism x (signedNoise wMag εw) fstar fhat ≤
            projOptimism x (signedNoise wMag εw) fproj fhat +
              (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar)} := by
  refine (measureReal_compl_le_iff (μ := rademacherMeasure n) (measurableSet_of_finite' _)).mp ?_
  have hsub :
      {εw : RademacherVec n | ∀ fhat : X → ℝ,
        trueOptimism x (signedNoise wMag εw) fstar fhat ≤
          projOptimism x (signedNoise wMag εw) fproj fhat +
            (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar)}ᶜ ⊆
      {εw : RademacherVec n |
        (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar) <
          empInnerVec x (signedNoise wMag εw) (fproj - fstar)} := by
    intro εw hεw
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hεw ⊢
    rcases hεw with ⟨fhat, hfhat⟩
    rw [trueOptimism_eq_projOptimism_add x (signedNoise wMag εw) fstar fproj fhat] at hfhat
    linarith
  exact (measureReal_mono hsub).trans
    (measureReal_empInnerVec_signedNoise_gt_le x wMag fstar fproj ht)

/-- Joint-measure upper tail bound for the projection bias term: for any noise-dependent estimator
$\widehat{f} : \mathrm{RademacherVec}(n) \to (\mathcal{X} \to \mathbb{R})$ and $t \ge 0$, the event
$\mathrm{Opt}^\dagger(\widehat{f}) +
\frac{2 \|w_{\mathrm{mag}}\|_\infty t}{\sqrt{n}} \|f^\dagger - f^*\|_n <
\mathrm{Opt}^\star(\widehat{f})$ has probability at most $e^{-t^2}$ under
`jointRademacherMeasure n`. -/
theorem measureReal_joint_trueOptimism_gt_projOptimism_add_le {X : Type*} {n : ℕ}
    (x : Fin n → X) (wMag : Fin n → ℝ) (fstar fproj : X → ℝ)
    (fhat : RademacherVec n → (X → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (jointRademacherMeasure n).real
        {ω | projOptimism x (signedNoise wMag ω.1) fproj (fhat ω.1) +
            (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar) <
          trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1)} ≤
      Real.exp (-(t ^ 2)) := by
  have hsub :
      {ω : RademacherVec n × RademacherVec n |
        projOptimism x (signedNoise wMag ω.1) fproj (fhat ω.1) +
            (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar) <
          trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1)} ⊆
      {ω : RademacherVec n × RademacherVec n |
        ω.1 ∈ {εw |
          (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar) <
            empInnerVec x (signedNoise wMag εw) (fproj - fstar)}} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [trueOptimism_eq_projOptimism_add x (signedNoise wMag ω.1) fstar fproj (fhat ω.1)] at hω
    linarith
  refine (measureReal_mono hsub).trans ?_
  rw [measureReal_jointRademacherMeasure_fst]
  exact measureReal_empInnerVec_signedNoise_gt_le x wMag fstar fproj ht

/-- For any noise-dependent estimator
$\widehat{f} : \mathrm{RademacherVec}(n) \to (\mathcal{X} \to \mathbb{R})$ and $t \ge 0$,
$\mathrm{Opt}^\star(\widehat{f}) \le \mathrm{Opt}^\dagger(\widehat{f}) +
\frac{2 \|w_{\mathrm{mag}}\|_\infty t}{\sqrt{n}} \|f^\dagger - f^*\|_n$ holds with probability at
least $1 - e^{-t^2}$ under `jointRademacherMeasure n`. -/
theorem measureReal_joint_trueOptimism_le_projOptimism_add {X : Type*} {n : ℕ}
    (x : Fin n → X) (wMag : Fin n → ℝ) (fstar fproj : X → ℝ)
    (fhat : RademacherVec n → (X → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
          projOptimism x (signedNoise wMag ω.1) fproj (fhat ω.1) +
            (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar)} := by
  refine (measureReal_compl_le_iff (μ := jointRademacherMeasure n)
    (measurableSet_of_finite' _)).mp ?_
  have hcompl :
      {ω : RademacherVec n × RademacherVec n |
        trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
          projOptimism x (signedNoise wMag ω.1) fproj (fhat ω.1) +
            (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar)}ᶜ =
      {ω : RademacherVec n × RademacherVec n |
        projOptimism x (signedNoise wMag ω.1) fproj (fhat ω.1) +
            (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar) <
          trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1)} := by
    ext ω
    simp
  rw [hcompl]
  exact measureReal_joint_trueOptimism_gt_projOptimism_add_le x wMag fstar fproj fhat ht

/-- Upper tail bound on $Z_n(r) - \mathbb{E}_\varepsilon[Z_n^\varepsilon(r)]$ under
`rademacherMeasure n`. -/
theorem measureReal_projNoiseComplexity_gt_expected_add_le {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (rademacherMeasure n).real
        {εw | (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε r
            ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          projNoiseComplexity x F (signedNoise wMag εw) fproj r} ≤
      Real.exp (-(t ^ 2)) := by
  simp_rw [integral_projRademacherComplexity_eq, projNoiseComplexity_eq_rademacherSup]
  exact measureReal_rademacherSup_ballCoeffSet_sub_mean_gt_le x F wMag hfproj hr ht

/-- Marginal high-probability upper concentration of $Z_n(r)$ around
$\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)]$ under `rademacherMeasure n`. -/
theorem measureReal_rademacher_projNoiseComplexity_le_expected_add {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (rademacherMeasure n).real
        {εw | projNoiseComplexity x F (signedNoise wMag εw) fproj r ≤
          (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε r
            ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} := by
  refine (measureReal_compl_le_iff (μ := rademacherMeasure n) (measurableSet_of_finite' _)).mp ?_
  have hcompl :
      {εw : RademacherVec n | projNoiseComplexity x F (signedNoise wMag εw) fproj r ≤
        (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε r
          ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))}ᶜ =
      {εw : RademacherVec n |
        (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε r
          ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
        projNoiseComplexity x F (signedNoise wMag εw) fproj r} := by
    ext εw
    simp
  rw [hcompl]
  exact measureReal_projNoiseComplexity_gt_expected_add_le x F wMag hfproj hr ht

/-- Upper concentration of $Z_n(r)$ around $\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)]$ on the joint
probability space `jointRademacherMeasure n`. -/
theorem measureReal_projNoiseComplexity_le_expected_add {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | projNoiseComplexity x F (signedNoise wMag ω.1) fproj r ≤
          (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
            ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} := by
  change 1 - Real.exp (-(t ^ 2)) ≤
    (jointRademacherMeasure n).real
      {ω | ω.1 ∈ {εw | projNoiseComplexity x F (signedNoise wMag εw) fproj r ≤
        (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε r
          ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))}}
  rw [measureReal_jointRademacherMeasure_fst]
  exact measureReal_rademacher_projNoiseComplexity_le_expected_add x F wMag hfproj hr ht

/-- Upper tail bound on $Z_n^\varepsilon(r) - \mathbb{E}_\varepsilon[Z_n^\varepsilon(r)]$ on
`jointRademacherMeasure n`. -/
theorem measureReal_projRademacherComplexity_gt_expected_add_le {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (jointRademacherMeasure n).real
        {ω | (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
            ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 r} ≤
      Real.exp (-(t ^ 2)) := by
  simp_rw [integral_projRademacherComplexity_eq, projRademacherComplexity_eq_rademacherSup]
  change (jointRademacherMeasure n).real
      {ω | rademacherMul ω.1 ω.2 ∈
        {ε | ∫ ε', rademacherSup (ballCoeffSet x F wMag fproj r) ε' ∂(rademacherMeasure n) +
            r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          rademacherSup (ballCoeffSet x F wMag fproj r) ε}} ≤
    Real.exp (-(t ^ 2))
  rw [measureReal_jointRademacherMeasure_rademacherMul]
  exact measureReal_rademacherSup_ballCoeffSet_sub_mean_gt_le x F wMag hfproj hr ht

/-- Lower tail bound on $\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)] - Z_n^\varepsilon(r)$ on
`jointRademacherMeasure n`. -/
theorem measureReal_expected_gt_projRademacherComplexity_add_le {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (jointRademacherMeasure n).real
        {ω | projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 r +
            r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          ∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
            ∂(rademacherMeasure n)} ≤
      Real.exp (-(t ^ 2)) := by
  simp_rw [integral_projRademacherComplexity_eq, projRademacherComplexity_eq_rademacherSup]
  change (jointRademacherMeasure n).real
      {ω | rademacherMul ω.1 ω.2 ∈
        {ε | rademacherSup (ballCoeffSet x F wMag fproj r) ε +
            r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          ∫ ε', rademacherSup (ballCoeffSet x F wMag fproj r) ε' ∂(rademacherMeasure n)}} ≤
    Real.exp (-(t ^ 2))
  rw [measureReal_jointRademacherMeasure_rademacherMul]
  exact measureReal_mean_sub_rademacherSup_ballCoeffSet_gt_le x F wMag hfproj hr ht

/-- When $f^\dagger \in \mathcal{F}$, $\widehat{f}(\varepsilon_w) \in \mathcal{F}$, and
$\|\widehat{f}(\varepsilon_w) - f^\dagger\|_n \le r$ for all $\varepsilon_w$,
$\max\{\mathrm{Opt}^\dagger(\widehat{f}), Z_n(r)\} \le \mathbb{E}_\varepsilon[Z_n^\varepsilon(r)] +
r \frac{2 \|w_{\mathrm{mag}}\|_\infty t}{\sqrt{n}}$ holds with probability at least $1 - e^{-t^2}$
under `jointRademacherMeasure n`. -/
theorem measureReal_max_projOptimism_projNoiseComplexity_le {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) (fhat : RademacherVec n → (X → ℝ))
    (hfhat : ∀ εw, fhat εw ∈ F) {r t : ℝ}
    (hshift : ∀ εw, empNorm x (fhat εw - fproj) ≤ r) (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | max (projOptimism x (signedNoise wMag ω.1) fproj (fhat ω.1))
            (projNoiseComplexity x F (signedNoise wMag ω.1) fproj r) ≤
          (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
            ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} := by
  have hr : 0 ≤ r := (empNorm_nonneg x (fhat (fun _ ↦ true) - fproj)).trans
    (hshift (fun _ ↦ true))
  have heq :
      {ω : RademacherVec n × RademacherVec n |
        projNoiseComplexity x F (signedNoise wMag ω.1) fproj r ≤
          (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
            ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} ⊆
      {ω : RademacherVec n × RademacherVec n |
        max (projOptimism x (signedNoise wMag ω.1) fproj (fhat ω.1))
            (projNoiseComplexity x F (signedNoise wMag ω.1) fproj r) ≤
          (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
            ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, max_le_iff] at hω ⊢
    refine ⟨?_, hω⟩
    have h1 := projOptimism_le_projNoiseComplexity (x := x) (F := F)
      (w := signedNoise wMag ω.1) (fproj := fproj) (hfhat ω.1)
    have h2 := projNoiseComplexity_mono (x := x) (F := F) (w := signedNoise wMag ω.1)
      hfproj (empNorm_nonneg x (fhat ω.1 - fproj)) (hshift ω.1)
    exact (h1.trans h2).trans hω
  exact (measureReal_projNoiseComplexity_le_expected_add x F wMag hfproj hr ht).trans
    (measureReal_mono heq)

/-- When $f^\dagger \in \mathcal{F}$, $\widehat{f}(\varepsilon_w) \in \mathcal{F}$, and
$\|\widehat{f}(\varepsilon_w) - f^\dagger\|_n \le r$ for all $\varepsilon_w$,
$\max\{\mathrm{Opt}^\dagger(\widehat{f}), Z_n^\varepsilon(r)\} \le
\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)] + r \frac{2 \|w_{\mathrm{mag}}\|_\infty t}{\sqrt{n}}$
holds with probability at least $1 - 2 e^{-t^2}$ under `jointRademacherMeasure n`. -/
theorem measureReal_max_projOptimism_projRademacherComplexity_le {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) (fhat : RademacherVec n → (X → ℝ))
    (hfhat : ∀ εw, fhat εw ∈ F) {r t : ℝ}
    (hshift : ∀ εw, empNorm x (fhat εw - fproj) ≤ r) (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | max (projOptimism x (signedNoise wMag ω.1) fproj (fhat ω.1))
            (projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 r) ≤
          (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
            ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} := by
  have hr : 0 ≤ r := (empNorm_nonneg x (fhat (fun _ ↦ true) - fproj)).trans
    (hshift (fun _ ↦ true))
  let s₁ : Set (RademacherVec n × RademacherVec n) :=
    {ω | projNoiseComplexity x F (signedNoise wMag ω.1) fproj r ≤
      (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
        ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))}
  let s₂ : Set (RademacherVec n × RademacherVec n) :=
    {ω | projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 r ≤
      (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
        ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))}
  have hs₁ : (jointRademacherMeasure n).real s₁ᶜ ≤ Real.exp (-(t ^ 2)) := by
    rw [measureReal_compl_le_iff (measurableSet_of_finite' s₁)]
    exact measureReal_projNoiseComplexity_le_expected_add x F wMag hfproj hr ht
  have hs₂ : (jointRademacherMeasure n).real s₂ᶜ ≤ Real.exp (-(t ^ 2)) := by
    have hcompl : s₂ᶜ =
        {ω | (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
            ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 r} := by
      ext ω
      simp [s₂]
    rw [hcompl]
    exact measureReal_projRademacherComplexity_gt_expected_add_le x F wMag hfproj hr ht
  have hinter := measureReal_inter_ge_of_compl_le
    (measurableSet_of_finite' s₁) (measurableSet_of_finite' s₂) hs₁ hs₂
  rw [← two_mul] at hinter
  refine hinter.trans (measureReal_mono ?_)
  rintro ω ⟨hω₁, hω₂⟩
  simp only [Set.mem_ofPred_eq, s₁, s₂, max_le_iff] at hω₁ hω₂ ⊢
  refine ⟨?_, hω₂⟩
  have h1 := projOptimism_le_projNoiseComplexity (x := x) (F := F)
    (w := signedNoise wMag ω.1) (fproj := fproj) (hfhat ω.1)
  have h2 := projNoiseComplexity_mono (x := x) (F := F) (w := signedNoise wMag ω.1)
    hfproj (empNorm_nonneg x (fhat ω.1 - fproj)) (hshift ω.1)
  exact (h1.trans h2).trans hω₁

/-- On any probability space $(\Omega, \mu)$ where $w$ satisfies `IsIndepSymmetricNoise μ w`, for
any $t \ge 0$, with probability at least $1 - e^{-t^2}$ every predictor $\widehat{f}$ satisfies
$\mathrm{Opt}^\star(\widehat{f}) \le \mathrm{Opt}^\dagger(\widehat{f}) +
\frac{2 \|w\|_\infty t}{\sqrt{n}} \|f^\dagger - f^*\|_n$. -/
theorem measureReal_trueOptimism_le_projOptimism_add_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fstar fproj : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      μ.real {ω | ∀ fhat : X → ℝ,
        trueOptimism x (w ω) fstar fhat ≤
          projOptimism x (w ω) fproj fhat +
            (2 * vecInfNorm (w ω) * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar)} := by
  let B : Set (Fin n → ℝ) :=
    {u | (2 * vecInfNorm u * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar) <
      empInnerVec x u (fproj - fstar)}
  have hcont_lhs : Continuous (fun u : Fin n → ℝ ↦
      (2 * vecInfNorm u * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar)) :=
    ((((continuous_const.mul continuous_vecInfNorm).mul continuous_const).div_const _).mul
      continuous_const)
  have hcont_rhs : Continuous (fun u : Fin n → ℝ ↦ empInnerVec x u (fproj - fstar)) := by
    have heq : (fun u : Fin n → ℝ ↦ empInnerVec x u (fproj - fstar)) =
        fun u ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u i * (fproj - fstar) (x i) := rfl
    rw [heq]
    fun_prop
  have hB : MeasurableSet B := (isOpen_lt hcont_lhs hcont_rhs).measurableSet
  have hcond : ∀ wMag : Fin n → ℝ,
      (rademacherMeasure n).real
        {εw | (fun i ↦ ProbabilityTheory.rademacherSign (εw i) * wMag i) ∈ B} ≤
          Real.exp (-(t ^ 2)) := fun wMag ↦ by
    have hset :
        {εw : RademacherVec n | (fun i ↦ ProbabilityTheory.rademacherSign (εw i) * wMag i) ∈ B} =
        {εw : RademacherVec n |
          (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar) <
            empInnerVec x (signedNoise wMag εw) (fproj - fstar)} := by
      ext εw
      change (2 * vecInfNorm (signedNoise wMag εw) * t / Real.sqrt (n : ℝ)) *
          empNorm x (fproj - fstar) <
        empInnerVec x (signedNoise wMag εw) (fproj - fstar) ↔ _
      rw [vecInfNorm_signedNoise]
      rfl
    rw [hset]
    exact measureReal_empInnerVec_signedNoise_gt_le x wMag fstar fproj ht
  have hprob := measureReal_le_of_isIndepSymmetricNoise hw hB hcond
  refine one_sub_le_measureReal_of_compl_subset ?_ hprob
  intro ω hω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
  rcases hω with ⟨fhat, hfhat⟩
  rw [trueOptimism_eq_projOptimism_add x (w ω) fstar fproj fhat] at hfhat
  change (2 * vecInfNorm (w ω) * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar) <
    empInnerVec x (w ω) (fproj - fstar)
  linarith

/-- On any probability space $(\Omega, \mu)$ where $w$ satisfies `IsIndepSymmetricNoise μ w`, if
$f^\dagger \in \mathcal{F}$ and an estimator $\widehat{f} : \Omega \to (\mathcal{X} \to \mathbb{R})$
satisfies $\widehat{f}(\omega) \in \mathcal{F}$ and $\|\widehat{f}(\omega) - f^\dagger\|_n \le r$
for all $\omega$, then with probability at least $1 - 2 e^{-t^2}$ under the product measure
$\mu \otimes \mathrm{rademacherMeasure}(n)$,
$\max\{\mathrm{Opt}^\dagger(\widehat{f}), Z_n^\varepsilon(r)\} \le
\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)] + r \frac{2 \|w\|_\infty t}{\sqrt{n}}$. -/
theorem measureReal_max_projOptimism_projRademacherComplexity_le_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    {fproj : X → ℝ} (hfproj : fproj ∈ F) (fhat : Ω → (X → ℝ))
    (hfhat : ∀ ω, fhat ω ∈ F) {r t : ℝ}
    (hshift : ∀ ω, empNorm x (fhat ω - fproj) ≤ r) (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (μ.prod (rademacherMeasure n)).real
        {ω | max (projOptimism x (w ω.1) fproj (fhat ω.1))
            (projRademacherComplexity x F (w ω.1) fproj ω.2 r) ≤
          (∫ ε, projRademacherComplexity x F (w ω.1) fproj ε r ∂(rademacherMeasure n)) +
            r * (2 * vecInfNorm (w ω.1) * t / Real.sqrt (n : ℝ))} := by
  have hne : Nonempty Ω := by
    by_contra! h
    have hempty : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty Set.univ
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hempty, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  have hr : 0 ≤ r := (empNorm_nonneg x (fhat ω₀ - fproj)).trans (hshift ω₀)
  let rhs : (Fin n → ℝ) → ℝ := fun u ↦
    (∫ ε, projRademacherComplexity x F u fproj ε r ∂(rademacherMeasure n)) +
      r * (2 * vecInfNorm u * t / Real.sqrt (n : ℝ))
  let B : Set ((Fin n → ℝ) × RademacherVec n) :=
    {p | rhs p.1 < projNoiseComplexity x F p.1 fproj r ∨
      rhs p.1 < projRademacherComplexity x F p.1 fproj p.2 r}
  have hrhs_cont : Continuous rhs := by
    have hint_eq : (fun u : Fin n → ℝ ↦
        ∫ ε, projRademacherComplexity x F u fproj ε r ∂(rademacherMeasure n)) =
        fun u ↦ ∑ ε : RademacherVec n,
          (rademacherMeasure n).real {ε} • projRademacherComplexity x F u fproj ε r := by
      ext u
      exact integral_fintype Integrable.of_finite
    have hsum_cont : ∀ s : Finset (RademacherVec n),
        Continuous (fun u : Fin n → ℝ ↦ ∑ ε ∈ s,
          (rademacherMeasure n).real {ε} • projRademacherComplexity x F u fproj ε r) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_const (y := (rademacherMeasure n).real {a})).smul
          (continuous_projRademacherComplexity x F hfproj a hr)).add ih
    have hint_cont : Continuous (fun u : Fin n → ℝ ↦
        ∫ ε, projRademacherComplexity x F u fproj ε r ∂(rademacherMeasure n)) := by
      rw [hint_eq]
      exact hsum_cont Finset.univ
    have hdev_cont : Continuous (fun u : Fin n → ℝ ↦
        r * (2 * vecInfNorm u * t / Real.sqrt (n : ℝ))) :=
      continuous_const.mul
        (((continuous_const.mul continuous_vecInfNorm).mul continuous_const).div_const _)
    exact hint_cont.add hdev_cont
  have hsign_meas : Measurable (fun p : (Fin n → ℝ) × RademacherVec n ↦
      fun i : Fin n ↦ ProbabilityTheory.rademacherSign (p.2 i) * p.1 i) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact ((measurable_of_finite (fun σ : RademacherVec n ↦
      ProbabilityTheory.rademacherSign (σ i))).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst)
  have hB : MeasurableSet B := by
    have h1 : MeasurableSet {p : (Fin n → ℝ) × RademacherVec n |
        rhs p.1 < projNoiseComplexity x F p.1 fproj r} :=
      measurableSet_lt (hrhs_cont.measurable.comp measurable_fst)
        ((continuous_projNoiseComplexity x F hfproj hr).measurable.comp measurable_fst)
    have h2 : MeasurableSet {p : (Fin n → ℝ) × RademacherVec n |
        rhs p.1 < projRademacherComplexity x F p.1 fproj p.2 r} :=
      measurableSet_lt (hrhs_cont.measurable.comp measurable_fst)
        ((continuous_projNoiseComplexity x F hfproj hr).measurable.comp hsign_meas)
    exact h1.union h2
  have hcond : ∀ wMag : Fin n → ℝ,
      (jointRademacherMeasure n).real
        {ω | ((fun i ↦ ProbabilityTheory.rademacherSign (ω.1 i) * wMag i), ω.2) ∈ B} ≤
          2 * Real.exp (-(t ^ 2)) := fun wMag ↦ by
    let E₁ : Set (RademacherVec n × RademacherVec n) :=
      {ω | (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
          ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
        projNoiseComplexity x F (signedNoise wMag ω.1) fproj r}
    let E₂ : Set (RademacherVec n × RademacherVec n) :=
      {ω | (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
          ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
        projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 r}
    have hset :
        {ω : RademacherVec n × RademacherVec n |
          ((fun i ↦ ProbabilityTheory.rademacherSign (ω.1 i) * wMag i), ω.2) ∈ B} =
          E₁ ∪ E₂ := by
      ext ω
      change (rhs (signedNoise wMag ω.1) < projNoiseComplexity x F (signedNoise wMag ω.1) fproj r ∨
          rhs (signedNoise wMag ω.1) <
            projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 r) ↔
        ω ∈ E₁ ∪ E₂
      simp only [rhs, vecInfNorm_signedNoise]
      rfl
    have hE₁ : (jointRademacherMeasure n).real E₁ ≤ Real.exp (-(t ^ 2)) := by
      change (jointRademacherMeasure n).real
        {ω | ω.1 ∈ {εw |
          (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε r
              ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
            projNoiseComplexity x F (signedNoise wMag εw) fproj r}} ≤ Real.exp (-(t ^ 2))
      rw [measureReal_jointRademacherMeasure_fst]
      exact measureReal_projNoiseComplexity_gt_expected_add_le x F wMag hfproj hr ht
    have hE₂ : (jointRademacherMeasure n).real E₂ ≤ Real.exp (-(t ^ 2)) :=
      measureReal_projRademacherComplexity_gt_expected_add_le x F wMag hfproj hr ht
    rw [hset, two_mul]
    exact (measureReal_union_le E₁ E₂).trans (add_le_add hE₁ hE₂)
  have hprob := measureReal_prod_rademacher_le_of_isIndepSymmetricNoise hw hB hcond
  refine one_sub_le_measureReal_of_compl_subset ?_ hprob
  intro ω hω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, lt_max_iff] at hω
  rcases hω with hopt | hrade
  · left
    have h1 := projOptimism_le_projNoiseComplexity (x := x) (F := F)
      (w := w ω.1) (fproj := fproj) (hfhat ω.1)
    have h2 := projNoiseComplexity_mono (x := x) (F := F) (w := w ω.1)
      hfproj (empNorm_nonneg x (fhat ω.1 - fproj)) (hshift ω.1)
    exact hopt.trans_le (h1.trans h2)
  · right
    exact hrade

/-- Two-sided joint concentration of $Z_n(r)$ and $Z_n^\varepsilon(r)$ around
$\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)]$ with probability at least $1 - 2 e^{-t^2}$ under
`jointRademacherMeasure n`. -/
theorem measureReal_projNoiseComplexity_and_projRademacherComplexity_conc {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | projNoiseComplexity x F (signedNoise wMag ω.1) fproj r ≤
            (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
              ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) ∧
          (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
              ∂(rademacherMeasure n)) ≤
            projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 r +
              r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} := by
  let s₁ : Set (RademacherVec n × RademacherVec n) :=
    {ω | projNoiseComplexity x F (signedNoise wMag ω.1) fproj r ≤
      (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
        ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))}
  let s₂ : Set (RademacherVec n × RademacherVec n) :=
    {ω | (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
        ∂(rademacherMeasure n)) ≤
      projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 r +
        r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))}
  have hs₁ : (jointRademacherMeasure n).real s₁ᶜ ≤ Real.exp (-(t ^ 2)) := by
    rw [measureReal_compl_le_iff (measurableSet_of_finite' s₁)]
    exact measureReal_projNoiseComplexity_le_expected_add x F wMag hfproj hr ht
  have hs₂ : (jointRademacherMeasure n).real s₂ᶜ ≤ Real.exp (-(t ^ 2)) := by
    have hcompl : s₂ᶜ =
        {ω | projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 r +
            r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          ∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
            ∂(rademacherMeasure n)} := by
      ext ω
      simp [s₂]
    rw [hcompl]
    exact measureReal_expected_gt_projRademacherComplexity_add_le x F wMag hfproj hr ht
  have hinter := measureReal_inter_ge_of_compl_le
    (measurableSet_of_finite' s₁) (measurableSet_of_finite' s₂) hs₁ hs₂
  rw [← two_mul] at hinter
  exact hinter

/-- Combining the linear projection bias bound and the upper concentration of $Z_n(r)$ yields
$\mathrm{Opt}^\star(\widehat{f}) \le \mathbb{E}_\varepsilon[Z_n^\varepsilon(r)] +
(r + \|f^\dagger - f^*\|_n) \frac{2 \|w_{\mathrm{mag}}\|_\infty t}{\sqrt{n}}$ with probability at
least $1 - 2 e^{-t^2}$ under `jointRademacherMeasure n`. -/
theorem measureReal_trueOptimism_le_expected_projRademacherComplexity_add_two {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fstar : X → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) (fhat : RademacherVec n → (X → ℝ))
    (hfhat : ∀ εw, fhat εw ∈ F) {r t : ℝ}
    (hshift : ∀ εw, empNorm x (fhat εw - fproj) ≤ r) (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
          (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
            ∂(rademacherMeasure n)) +
            (r + empNorm x (fproj - fstar)) *
              (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} := by
  have hr : 0 ≤ r := (empNorm_nonneg x (fhat (fun _ ↦ true) - fproj)).trans
    (hshift (fun _ ↦ true))
  let s₁ : Set (RademacherVec n × RademacherVec n) :=
    {ω | trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
      projOptimism x (signedNoise wMag ω.1) fproj (fhat ω.1) +
        (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) * empNorm x (fproj - fstar)}
  let s₂ : Set (RademacherVec n × RademacherVec n) :=
    {ω | projNoiseComplexity x F (signedNoise wMag ω.1) fproj r ≤
      (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
        ∂(rademacherMeasure n)) + r * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))}
  have hs₁ : (jointRademacherMeasure n).real s₁ᶜ ≤ Real.exp (-(t ^ 2)) := by
    rw [measureReal_compl_le_iff (measurableSet_of_finite' s₁)]
    exact measureReal_joint_trueOptimism_le_projOptimism_add x wMag fstar fproj fhat ht
  have hs₂ : (jointRademacherMeasure n).real s₂ᶜ ≤ Real.exp (-(t ^ 2)) := by
    rw [measureReal_compl_le_iff (measurableSet_of_finite' s₂)]
    exact measureReal_projNoiseComplexity_le_expected_add x F wMag hfproj hr ht
  have hinter := measureReal_inter_ge_of_compl_le
    (measurableSet_of_finite' s₁) (measurableSet_of_finite' s₂) hs₁ hs₂
  rw [← two_mul] at hinter
  refine hinter.trans (measureReal_mono ?_)
  rintro ω ⟨hω₁, hω₂⟩
  simp only [Set.mem_ofPred_eq, s₁, s₂] at hω₁ hω₂ ⊢
  have h1 := projOptimism_le_projNoiseComplexity (x := x) (F := F)
    (w := signedNoise wMag ω.1) (fproj := fproj) (hfhat ω.1)
  have h2 := projNoiseComplexity_mono (x := x) (F := F) (w := signedNoise wMag ω.1)
    hfproj (empNorm_nonneg x (fhat ω.1 - fproj)) (hshift ω.1)
  have hproj : projOptimism x (signedNoise wMag ω.1) fproj (fhat ω.1) ≤
      projNoiseComplexity x F (signedNoise wMag ω.1) fproj r := h1.trans h2
  linarith

/-- Whenever $f^\dagger \in \mathcal{F}$, $\widehat{f}(\varepsilon_w) \in \mathcal{F}$, and
$\|\widehat{f}(\varepsilon_w) - f^\dagger\|_n \le r$ for all $\varepsilon_w$, and $t \ge 0$,
$\mathrm{Opt}^\star(\widehat{f}) \le \mathbb{E}_\varepsilon[Z_n^\varepsilon(r)] +
(r + \|f^\dagger - f^*\|_n) \frac{2 \|w_{\mathrm{mag}}\|_\infty t}{\sqrt{n}}$ holds with probability
at least $1 - 3 e^{-t^2}$ under `jointRademacherMeasure n`. -/
theorem measureReal_trueOptimism_le_expected_projRademacherComplexity_add {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fstar : X → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) (fhat : RademacherVec n → (X → ℝ))
    (hfhat : ∀ εw, fhat εw ∈ F) {r t : ℝ}
    (hshift : ∀ εw, empNorm x (fhat εw - fproj) ≤ r) (ht : 0 ≤ t) :
    1 - 3 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
          (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
            ∂(rademacherMeasure n)) +
            (r + empNorm x (fproj - fstar)) *
              (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} := by
  have hle : 1 - 3 * Real.exp (-(t ^ 2)) ≤ 1 - 2 * Real.exp (-(t ^ 2)) := by
    linarith [Real.exp_nonneg (-(t ^ 2))]
  exact hle.trans
    (measureReal_trueOptimism_le_expected_projRademacherComplexity_add_two x F wMag fstar hfproj
      fhat hfhat hshift ht)

/-! ### 3. Lemma 3: Center shift to $\widehat{f}$ and concentration of $W_n^{\mathrm{ideal}}$ -/

/-- Two-radius Rademacher expectation center-shift inequality: for any noise vector
$w \in \mathbb{R}^n$, if $f^\dagger \in \mathcal{F}$, $r \ge 0$, and
$\|\widehat{f} - f^\dagger\|_n \le r'$, then
$\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)] \le
\mathbb{E}_\varepsilon[W_n^{\mathrm{ideal}}(r + r')]$. -/
theorem expected_projRademacherComplexity_le_expected_idealWildComplexity_add {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} {w : Fin n → ℝ} {fproj fhat : X → ℝ}
    (hfproj : fproj ∈ F) {r r' : ℝ} (hr : 0 ≤ r) (hr' : empNorm x (fhat - fproj) ≤ r') :
    ∫ ε, projRademacherComplexity x F w fproj ε r ∂(rademacherMeasure n) ≤
      ∫ ε, idealWildComplexity x F w fhat ε (r + r') ∂(rademacherMeasure n) := by
  have hpt : ∀ ε : RademacherVec n,
      projRademacherComplexity x F w fproj ε r ≤
        idealWildComplexity x F w fhat ε (r + r') +
          empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * w i)
            (fhat - fproj) :=
    fun ε ↦ projRademacherComplexity_le_idealWildComplexity_add (ε := ε) hfproj hr hr'
  have hint := integral_mono (μ := rademacherMeasure n) Integrable.of_finite
    Integrable.of_finite hpt
  rw [integral_add Integrable.of_finite Integrable.of_finite] at hint
  have hlin :
      (fun ε : RademacherVec n ↦
        empInnerVec x (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * w i) (fhat - fproj)) =
      rademacherLinear (fun i : Fin n ↦ (n : ℝ)⁻¹ * w i * ((fhat - fproj) (x i))) :=
    funext fun ε ↦ empInnerVec_rademacherSign_mul_eq_rademacherLinear x w ε (fhat - fproj)
  rw [hlin, integral_rademacherLinear, add_zero] at hint
  exact hint

/-- Exact estimation-error Rademacher expectation center-shift inequality: for any noise vector
$w \in \mathbb{R}^n$, $f^\dagger \in \mathcal{F}$, predictor $\widehat{f}$, and $r \ge 0$,
$\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)] \le
\mathbb{E}_\varepsilon[W_n^{\mathrm{ideal}}(r + \|\widehat{f} - f^\dagger\|_n)]$. -/
theorem expected_projRademacherComplexity_le_expected_idealWildComplexity_estError
    {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)} {w : Fin n → ℝ}
    {fproj fhat : X → ℝ} (hfproj : fproj ∈ F) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ε, projRademacherComplexity x F w fproj ε r ∂(rademacherMeasure n) ≤
      ∫ ε, idealWildComplexity x F w fhat ε (r + empNorm x (fhat - fproj))
        ∂(rademacherMeasure n) :=
  expected_projRademacherComplexity_le_expected_idealWildComplexity_add hfproj hr le_rfl

/-- Equal-radius Rademacher expectation center-shift inequality: for any noise vector
$w \in \mathbb{R}^n$, if $f^\dagger \in \mathcal{F}$, $r \ge 0$, and
$\|\widehat{f} - f^\dagger\|_n \le r$, then
$\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)] \le
\mathbb{E}_\varepsilon[W_n^{\mathrm{ideal}}(2 r)]$. -/
theorem expected_projRademacherComplexity_le_expected_idealWildComplexity {X : Type*} {n : ℕ}
    {x : Fin n → X} {F : Set (X → ℝ)} {w : Fin n → ℝ} {fproj fhat : X → ℝ}
    (hfproj : fproj ∈ F) {r : ℝ} (hr : 0 ≤ r) (hshift : empNorm x (fhat - fproj) ≤ r) :
    ∫ ε, projRademacherComplexity x F w fproj ε r ∂(rademacherMeasure n) ≤
      ∫ ε, idealWildComplexity x F w fhat ε (2 * r) ∂(rademacherMeasure n) := by
  rw [two_mul]
  exact expected_projRademacherComplexity_le_expected_idealWildComplexity_add hfproj hr hshift

/-- Conditional lower-tail bound on $W_n^{\mathrm{ideal}}(R)$ around
$\mathbb{E}_\varepsilon[W_n^{\mathrm{ideal}}(R)]$ for fixed $\varepsilon_w$ and $\widehat{f} \in
\mathcal{F}$. -/
theorem measureReal_expected_gt_idealWildComplexity_add_le {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (εw : RademacherVec n)
    {fhat : X → ℝ} (hfhat : fhat ∈ F) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    (rademacherMeasure n).real
        {ε | idealWildComplexity x F (signedNoise wMag εw) fhat ε R +
            R * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          ∫ ε', idealWildComplexity x F (signedNoise wMag εw) fhat ε' R
            ∂(rademacherMeasure n)} ≤
      Real.exp (-(t ^ 2)) := by
  simp_rw [integral_idealWildComplexity_eq, idealWildComplexity_eq_rademacherSup]
  change (rademacherMeasure n).real
      (rademacherMul εw ⁻¹'
        {ε | rademacherSup (ballCoeffSet x F wMag fhat R) ε +
            R * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          ∫ ε', rademacherSup (ballCoeffSet x F wMag fhat R) ε' ∂(rademacherMeasure n)}) ≤
    Real.exp (-(t ^ 2))
  rw [measureReal_rademacherMul_preimage_left]
  exact measureReal_mean_sub_rademacherSup_ballCoeffSet_gt_le x F wMag hfhat hR ht

/-- For any fixed noise-sign realization $\varepsilon_w$, predictor $\widehat{f} \in \mathcal{F}$,
radius $R \ge 0$, and $t \ge 0$,
$\mathbb{E}_\varepsilon[W_n^{\mathrm{ideal}}(R)] \le W_n^{\mathrm{ideal}}(R) +
R \frac{2 \|w_{\mathrm{mag}}\|_\infty t}{\sqrt{n}}$ holds with probability at least $1 - e^{-t^2}$
over the wild Rademacher vector $\varepsilon$. -/
theorem measureReal_expected_idealWildComplexity_le {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (εw : RademacherVec n)
    {fhat : X → ℝ} (hfhat : fhat ∈ F) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (rademacherMeasure n).real
        {ε | ∫ ε', idealWildComplexity x F (signedNoise wMag εw) fhat ε' R
            ∂(rademacherMeasure n) ≤
          idealWildComplexity x F (signedNoise wMag εw) fhat ε R +
            R * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} := by
  refine (measureReal_compl_le_iff (μ := rademacherMeasure n) (measurableSet_of_finite' _)).mp ?_
  have hcompl :
      {ε : RademacherVec n |
        ∫ ε', idealWildComplexity x F (signedNoise wMag εw) fhat ε' R
            ∂(rademacherMeasure n) ≤
          idealWildComplexity x F (signedNoise wMag εw) fhat ε R +
            R * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))}ᶜ =
      {ε : RademacherVec n |
        idealWildComplexity x F (signedNoise wMag εw) fhat ε R +
            R * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) <
          ∫ ε', idealWildComplexity x F (signedNoise wMag εw) fhat ε' R
            ∂(rademacherMeasure n)} := by
    ext ε
    simp
  rw [hcompl]
  exact measureReal_expected_gt_idealWildComplexity_add_le x F wMag εw hfhat hR ht

/-- For any noise-dependent estimator
$\widehat{f} : \mathrm{RademacherVec}(n) \to (\mathcal{X} \to \mathbb{R})$ with
$\forall \varepsilon_w, \widehat{f}(\varepsilon_w) \in \mathcal{F}$, any noise-dependent radius
$R : \mathrm{RademacherVec}(n) \to \mathbb{R}$ with $\forall \varepsilon_w, 0 \le R(\varepsilon_w)$,
and any $t \ge 0$,
$\mathbb{E}_\varepsilon[W_n^{\mathrm{ideal}}(R)] \le W_n^{\mathrm{ideal}}(R) +
R \frac{2 \|w_{\mathrm{mag}}\|_\infty t}{\sqrt{n}}$ holds with probability at least $1 - e^{-t^2}$
under `jointRademacherMeasure n`. -/
theorem measureReal_joint_expected_idealWildComplexity_le {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ)
    (fhat : RademacherVec n → (X → ℝ)) (hfhat : ∀ εw, fhat εw ∈ F)
    (R : RademacherVec n → ℝ) (hR : ∀ εw, 0 ≤ R εw) {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | ∫ ε', idealWildComplexity x F (signedNoise wMag ω.1) (fhat ω.1) ε' (R ω.1)
            ∂(rademacherMeasure n) ≤
          idealWildComplexity x F (signedNoise wMag ω.1) (fhat ω.1) ω.2 (R ω.1) +
            R ω.1 * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} :=
  measureReal_jointRademacherMeasure_ge_of_forall_fst fun εw ↦
    measureReal_expected_idealWildComplexity_le x F wMag εw (hfhat εw) (hR εw) ht

/-- If $f^\dagger \in \mathcal{F}$, $\widehat{f}(\varepsilon_w) \in \mathcal{F}$, and
$\|\widehat{f}(\varepsilon_w) - f^\dagger\|_n \le r$ for all $\varepsilon_w$, then with probability
at least $1 - e^{-t^2}$ under `jointRademacherMeasure n`,
$\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)] \le W_n^{\mathrm{ideal}}(2 r) +
(2 r) \frac{2 \|w_{\mathrm{mag}}\|_\infty t}{\sqrt{n}}$. -/
theorem measureReal_expected_projRademacherComplexity_le_idealWildComplexity_add {X : Type*}
    {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) (fhat : RademacherVec n → (X → ℝ))
    (hfhat : ∀ εw, fhat εw ∈ F) {r t : ℝ}
    (hshift : ∀ εw, empNorm x (fhat εw - fproj) ≤ r) (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | ∫ ε', projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε' r
            ∂(rademacherMeasure n) ≤
          idealWildComplexity x F (signedNoise wMag ω.1) (fhat ω.1) ω.2 (2 * r) +
            (2 * r) * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))} := by
  have hr : 0 ≤ r := (empNorm_nonneg x (fhat (fun _ ↦ true) - fproj)).trans
    (hshift (fun _ ↦ true))
  have hjoint := measureReal_joint_expected_idealWildComplexity_le x F wMag fhat hfhat
    (fun _ ↦ 2 * r) (fun _ ↦ by positivity) ht
  refine hjoint.trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hshift_exp := expected_projRademacherComplexity_le_expected_idealWildComplexity
    (w := signedNoise wMag ω.1) hfproj hr (hshift ω.1)
  exact hshift_exp.trans hω

/-- High-probability bound on true optimism via idealized wild complexity with failure probability
$3 e^{-t^2}$: if $f^\dagger \in \mathcal{F}$, $\widehat{f}(\varepsilon_w) \in \mathcal{F}$, and
$\|\widehat{f}(\varepsilon_w) - f^\dagger\|_n \le r$ for all $\varepsilon_w$, then
$\mathrm{Opt}^\star(\widehat{f}) \le W_n^{\mathrm{ideal}}(2 r) + H_n(t)$ holds with probability at
least $1 - 3 e^{-t^2}$ under `jointRademacherMeasure n`. -/
theorem measureReal_trueOptimism_le_idealWildComplexity_add_three {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fstar : X → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) (fhat : RademacherVec n → (X → ℝ))
    (hfhat : ∀ εw, fhat εw ∈ F) {r t : ℝ}
    (hshift : ∀ εw, empNorm x (fhat εw - fproj) ≤ r) (ht : 0 ≤ t) :
    1 - 3 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
          idealWildComplexity x F (signedNoise wMag ω.1) (fhat ω.1) ω.2 (2 * r) +
            probDeviationTerm x (signedNoise wMag ω.1) fstar fproj r t} := by
  let s₁ : Set (RademacherVec n × RademacherVec n) :=
    {ω | trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
      (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε r
        ∂(rademacherMeasure n)) +
        (r + empNorm x (fproj - fstar)) * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))}
  let s₂ : Set (RademacherVec n × RademacherVec n) :=
    {ω | ∫ ε', projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε' r
        ∂(rademacherMeasure n) ≤
      idealWildComplexity x F (signedNoise wMag ω.1) (fhat ω.1) ω.2 (2 * r) +
        (2 * r) * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ))}
  have hs₁ : (jointRademacherMeasure n).real s₁ᶜ ≤ 2 * Real.exp (-(t ^ 2)) := by
    rw [measureReal_compl_le_iff (measurableSet_of_finite' s₁)]
    exact measureReal_trueOptimism_le_expected_projRademacherComplexity_add_two x F wMag fstar
      hfproj fhat hfhat hshift ht
  have hs₂ : (jointRademacherMeasure n).real s₂ᶜ ≤ Real.exp (-(t ^ 2)) := by
    rw [measureReal_compl_le_iff (measurableSet_of_finite' s₂)]
    exact measureReal_expected_projRademacherComplexity_le_idealWildComplexity_add x F wMag
      hfproj fhat hfhat hshift ht
  have hinter := measureReal_inter_ge_of_compl_le
    (measurableSet_of_finite' s₁) (measurableSet_of_finite' s₂) hs₁ hs₂
  have h3 : 1 - 3 * Real.exp (-(t ^ 2)) =
      1 - (2 * Real.exp (-(t ^ 2)) + Real.exp (-(t ^ 2))) := by ring
  rw [h3]
  refine hinter.trans (measureReal_mono ?_)
  rintro ω ⟨hω₁, hω₂⟩
  simp only [Set.mem_ofPred_eq, s₁, s₂] at hω₁ hω₂ ⊢
  have hdev : probDeviationTerm x (signedNoise wMag ω.1) fstar fproj r t =
      (3 * r + empNorm x (fproj - fstar)) * (2 * vecInfNorm wMag * t / Real.sqrt (n : ℝ)) := by
    change (3 * r + empNorm x (fproj - fstar)) *
        (2 * vecInfNorm (signedNoise wMag ω.1) * t / Real.sqrt (n : ℝ)) = _
    rw [vecInfNorm_signedNoise]
  linarith

/-- High-probability bound on true optimism via idealized wild complexity: if $f^\dagger \in
\mathcal{F}$, $\widehat{f}(\varepsilon_w) \in \mathcal{F}$, and
$\|\widehat{f}(\varepsilon_w) - f^\dagger\|_n \le r$ for all $\varepsilon_w$, then
$\mathrm{Opt}^\star(\widehat{f}) \le W_n^{\mathrm{ideal}}(2 r) +
(3 r + \|f^\dagger - f^*\|_n) \frac{2 \|w\|_\infty t}{\sqrt{n}}$ holds with probability at least
$1 - 4 e^{-t^2}$ under `jointRademacherMeasure n`. -/
theorem measureReal_trueOptimism_le_idealWildComplexity_add {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fstar : X → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) (fhat : RademacherVec n → (X → ℝ))
    (hfhat : ∀ εw, fhat εw ∈ F) {r t : ℝ}
    (hshift : ∀ εw, empNorm x (fhat εw - fproj) ≤ r) (ht : 0 ≤ t) :
    1 - 4 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
          idealWildComplexity x F (signedNoise wMag ω.1) (fhat ω.1) ω.2 (2 * r) +
            probDeviationTerm x (signedNoise wMag ω.1) fstar fproj r t} := by
  have hle : 1 - 4 * Real.exp (-(t ^ 2)) ≤ 1 - 3 * Real.exp (-(t ^ 2)) := by
    linarith [Real.exp_nonneg (-(t ^ 2))]
  exact hle.trans
    (measureReal_trueOptimism_le_idealWildComplexity_add_three x F wMag fstar hfproj fhat hfhat
      hshift ht)

/-! ### 4. Theorem 1: Wild optimism bound and excess risk bound -/

/-- High-probability upper bound on true optimism via wild optimism: under signed noise
$w = \varepsilon_w \odot w_{\mathrm{mag}}$, if $f^\dagger \in \mathcal{F}$,
$\widehat{f}(\varepsilon_w) \in \mathcal{F}$, and $\|\widehat{f}(\varepsilon_w) - f^\dagger\|_n \le
r$ for all $\varepsilon_w$, and if for every $(\varepsilon_w, \varepsilon)$ the wild refit
$\widehat{f}^{\mathrm{wild}}(\varepsilon_w, \varepsilon)$ at noise scale
$\rho(\varepsilon_w, \varepsilon) > 0$ is a constrained least-squares estimator satisfying
$2 r \le \|\widehat{f}^{\mathrm{wild}}(\varepsilon_w, \varepsilon) -
\widehat{f}(\varepsilon_w)\|_n$, then for any $t \ge 0$, with probability at least $1 - 4 e^{-t^2}$
under `jointRademacherMeasure n`,
$\mathrm{Opt}^\star(\widehat{f}) \le \mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) +
(H_n(t) + A_n(\widetilde{f}; 2 r))$. -/
theorem measureReal_trueOptimism_le_wildOptimism_add {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fstar : X → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) (fhat ftil : RademacherVec n → (X → ℝ))
    (fwild : RademacherVec n → RademacherVec n → (X → ℝ))
    (ρ : RademacherVec n → RademacherVec n → ℝ)
    (hfhat : ∀ εw, fhat εw ∈ F) {r t : ℝ}
    (hshift : ∀ εw, empNorm x (fhat εw - fproj) ≤ r)
    (hρ : ∀ εw ε, 0 < ρ εw ε)
    (hwild : ∀ εw ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i) (fhat εw) (ftil εw)
        (ρ εw ε) ε)
      (fwild εw ε))
    (hnorm_wild : ∀ εw ε, 2 * r ≤ empNorm x (fwild εw ε - fhat εw))
    (ht : 0 ≤ t) :
    1 - 4 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
          wildOptimism x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
            (fhat ω.1) (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
            (probDeviationTerm x (signedNoise wMag ω.1) fstar fproj r t +
              pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2 (2 * r))} := by
  have hr : 0 ≤ r := (empNorm_nonneg x (fhat (fun _ ↦ true) - fproj)).trans
    (hshift (fun _ ↦ true))
  refine (measureReal_trueOptimism_le_idealWildComplexity_add x F wMag fstar hfproj fhat hfhat
    hshift ht).trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hlem4 := idealWildComplexity_two_mul_le_wildOptimism_add_pilotError x F fstar
    (fhat ω.1) (ftil ω.1) (fwild ω.1 ω.2) (signedNoise wMag ω.1) (ρ ω.1 ω.2) ω.2
    (hfhat ω.1) (hρ ω.1 ω.2) (hwild ω.1 ω.2) hr (hnorm_wild ω.1 ω.2)
  linarith

/-- Exact-radius specialization of `measureReal_trueOptimism_le_wildOptimism_add` when
$\|\widehat{f}^{\mathrm{wild}}(\varepsilon_w, \varepsilon) - \widehat{f}(\varepsilon_w)\|_n = 2 r$
for every $(\varepsilon_w, \varepsilon)$. -/
theorem measureReal_trueOptimism_le_wildOptimism_add_of_eq {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fstar : X → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) (fhat ftil : RademacherVec n → (X → ℝ))
    (fwild : RademacherVec n → RademacherVec n → (X → ℝ))
    (ρ : RademacherVec n → RademacherVec n → ℝ)
    (hfhat : ∀ εw, fhat εw ∈ F) {r t : ℝ}
    (hshift : ∀ εw, empNorm x (fhat εw - fproj) ≤ r)
    (hρ : ∀ εw ε, 0 < ρ εw ε)
    (hwild : ∀ εw ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i) (fhat εw) (ftil εw)
        (ρ εw ε) ε)
      (fwild εw ε))
    (hnorm_wild : ∀ εw ε, empNorm x (fwild εw ε - fhat εw) = 2 * r)
    (ht : 0 ≤ t) :
    1 - 4 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
          wildOptimism x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
            (fhat ω.1) (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
            (probDeviationTerm x (signedNoise wMag ω.1) fstar fproj r t +
              pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2 (2 * r))} :=
  measureReal_trueOptimism_le_wildOptimism_add x F wMag fstar hfproj fhat ftil fwild ρ hfhat
    hshift hρ hwild (fun εw ε ↦ (hnorm_wild εw ε).symm.le) ht

/-- Event-localized wild optimism bound: for any deterministic radius $r \ge 0$ and $t \ge 0$, if
$f^\dagger \in \mathcal{F}$ and $\widehat{f}(\varepsilon_w) \in \mathcal{F}$ for all
$\varepsilon_w$, then with probability at least $1 - 4 e^{-t^2}$ under `jointRademacherMeasure n`,
on the event where $\|\widehat{f} - f^\dagger\|_n \le r$, $\rho > 0$,
$\widehat{f}^{\mathrm{wild}}$ is a constrained least-squares wild refit at scale $\rho$, and
$2 r \le \|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n$, one has
$\mathrm{Opt}^\star(\widehat{f}) \le \mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) +
(H_n(t) + A_n(\widetilde{f}; 2 r))$. -/
theorem measureReal_trueOptimism_le_wildOptimism_add_on_event {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fstar : X → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) (fhat ftil : RademacherVec n → (X → ℝ))
    (fwild : RademacherVec n → RademacherVec n → (X → ℝ))
    (ρ : RademacherVec n → RademacherVec n → ℝ)
    (hfhat : ∀ εw, fhat εw ∈ F) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 - 4 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | (empNorm x (fhat ω.1 - fproj) ≤ r ∧ 0 < ρ ω.1 ω.2 ∧
            IsConstrainedLeastSquaresEst x F
              (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i) (fhat ω.1) (ftil ω.1)
                (ρ ω.1 ω.2) ω.2)
              (fwild ω.1 ω.2) ∧
            2 * r ≤ empNorm x (fwild ω.1 ω.2 - fhat ω.1)) →
          trueOptimism x (signedNoise wMag ω.1) fstar (fhat ω.1) ≤
            wildOptimism x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
              (fhat ω.1) (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
              (probDeviationTerm x (signedNoise wMag ω.1) fstar fproj r t +
                pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2 (2 * r))} := by
  classical
  let fhat' : RademacherVec n → (X → ℝ) := fun εw ↦
    if empNorm x (fhat εw - fproj) ≤ r then fhat εw else fproj
  have hfhat' : ∀ εw, fhat' εw ∈ F := fun εw ↦ by
    dsimp [fhat']
    split_ifs
    · exact hfhat εw
    · exact hfproj
  have hshift' : ∀ εw, empNorm x (fhat' εw - fproj) ≤ r := fun εw ↦ by
    dsimp [fhat']
    split_ifs with h
    · exact h
    · rw [sub_self, empNorm_zero]
      exact hr
  refine (measureReal_trueOptimism_le_idealWildComplexity_add x F wMag fstar hfproj fhat' hfhat'
    hshift' ht).trans (measureReal_mono ?_)
  rintro ω hω ⟨hshift_ω, hρ_ω, hwild_ω, hnorm_ω⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have heq_ω : fhat' ω.1 = fhat ω.1 := ite_eq_left_iff.mpr fun hnot ↦ absurd hshift_ω hnot
  rw [heq_ω] at hω
  have hlem4 := idealWildComplexity_two_mul_le_wildOptimism_add_pilotError x F fstar
    (fhat ω.1) (ftil ω.1) (fwild ω.1 ω.2) (signedNoise wMag ω.1) (ρ ω.1 ω.2) ω.2
    (hfhat ω.1) hρ_ω hwild_ω hr hnorm_ω
  linarith

/-- Fixed-design population excess risk upper bound via wild optimism: under signed noise
$w = \varepsilon_w \odot w_{\mathrm{mag}}$, if $f^\dagger \in \mathcal{F}$,
$\widehat{f}(\varepsilon_w) \in \mathcal{F}$, and $\|\widehat{f}(\varepsilon_w) - f^\dagger\|_n \le
r$ for all $\varepsilon_w$, and if for every $(\varepsilon_w, \varepsilon)$ the wild refit
$\widehat{f}^{\mathrm{wild}}(\varepsilon_w, \varepsilon)$ at noise scale
$\rho(\varepsilon_w, \varepsilon) > 0$ is a constrained least-squares estimator satisfying
$2 r \le \|\widehat{f}^{\mathrm{wild}}(\varepsilon_w, \varepsilon) -
\widehat{f}(\varepsilon_w)\|_n$, then for any $t \ge 0$, with probability at least $1 - 4 e^{-t^2}$
under `jointRademacherMeasure n`,
$\overline{\mathcal{E}}(\widehat{f}) \le \widehat{\mathcal{E}}_n(\widehat{f}) +
2 \mathrm{Opt}^{\mathrm{wild}}(\widehat{f}^{\mathrm{wild}}) +
2 (H_n(t) + A_n(\widetilde{f}; 2 r))$. -/
theorem measureReal_popExcessRisk_le_empExcessRisk_add_two_mul_wildOptimism {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fstar : X → ℝ) {fproj : X → ℝ}
    (hfproj : fproj ∈ F) (fhat ftil : RademacherVec n → (X → ℝ))
    (fwild : RademacherVec n → RademacherVec n → (X → ℝ))
    (ρ : RademacherVec n → RademacherVec n → ℝ)
    (hfhat : ∀ εw, fhat εw ∈ F) {r t : ℝ}
    (hshift : ∀ εw, empNorm x (fhat εw - fproj) ≤ r)
    (hρ : ∀ εw ε, 0 < ρ εw ε)
    (hwild : ∀ εw ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i) (fhat εw) (ftil εw)
        (ρ εw ε) ε)
      (fwild εw ε))
    (hnorm_wild : ∀ εw ε, 2 * r ≤ empNorm x (fwild εw ε - fhat εw))
    (ht : 0 ≤ t) :
    1 - 4 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω | popExcessRisk x fstar (fhat ω.1) ≤
          empExcessRisk x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i) fstar (fhat ω.1) +
            2 * wildOptimism x (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
              (fhat ω.1) (ftil ω.1) (fwild ω.1 ω.2) ω.2 +
            2 * (probDeviationTerm x (signedNoise wMag ω.1) fstar fproj r t +
              pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2 (2 * r))} := by
  refine (measureReal_trueOptimism_le_wildOptimism_add x F wMag fstar hfproj fhat ftil fwild ρ
    hfhat hshift hρ hwild hnorm_wild ht).trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [popExcessRisk_eq_empExcessRisk_add_two_mul_trueOptimism x fstar (fhat ω.1)
    (signedNoise wMag ω.1)]
  linarith

end Papers.arxiv_2506_21460
