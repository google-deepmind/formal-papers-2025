module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import Papers.arxiv_2503_02627.Appendix

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Truncated Taylor Decoupling and Exterior Lattice Tail Bounds in Dimension $1$

Formalizes the preliminary lemmas of Section 4.2 (lines 647–738 of `main.tex`) of Gabriel
Mastrilli, *Asymptotic fluctuations of smooth linear statistics of independently perturbed
lattices*, `arXiv:2503.02627v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_02627.HasCharFun1DAsymptotic`,
  `Papers.arxiv_2503_02627.truncLattice1D`: near-origin one-dimensional characteristic-function
  power-law asymptotic and symmetric truncated lattice $\{x \in \mathbb{Z} : |x| \le R\}$.
- `Papers.arxiv_2503_02627.lemma_al_big_main_term`,
  `Papers.arxiv_2503_02627.not_lemma_al_big_main_term_near_zero`: truncated product Taylor
  decoupling bound for $r \ge 1$ and counterexample witnessing necessity of $r \ge 1$ near $0^+$.
- `Papers.arxiv_2503_02627.lemma_al_sup_1remainder_term`: $L^1(\mathbb{P})$ tail bound for
  $|x| > r^\gamma$ when $r^\gamma > 2$.
- `Papers.arxiv_2503_02627.lemma_numero`: parameter selection $(\gamma, p, \beta)$ for
  $\alpha > 1$.

## Source correspondence

- `main.tex`:
  - Lemma 4.1 (lines 680–701): `lemma_al_big_main_term`,
    `lemma_al_big_main_term_of_integrable`, `not_lemma_al_big_main_term_near_zero`.
  - Lemma 4.2 (lines 703–717): `lemma_al_sup_1remainder_term`,
    `lemma_al_sup_1remainder_term_of_integrable`.
  - Lemma 4.3 (lines 720–738): `lemma_numero`.

## Formalization Notes

In `main.tex` (Lemma 4.1, lines 680–687), the cardinality bound
$|\{x \in \mathbb{Z} : |x| \le r^\gamma\}| = O(r^\gamma)$ holds for $r \ge 1$, whereas as
$r \to 0^+$ the truncated lattice equals $\{0\}$ of cardinality $1$; for $\alpha = 3/2$, $p = 3$,
$\gamma = 2$, the right-hand side $C r \to 0$ while $|\Delta| \to 1$
(`not_lemma_al_big_main_term_near_zero`). In Lemma 4.2 (`main.tex` line 704),
an unused parameter $t \in \mathbb{R}$ is listed and omitted here.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real SchwartzMap Topology

/-! ### 1. One-Dimensional Characteristic-Function Asymptotic and Truncated Lattice -/

/-- Near-origin one-dimensional power-law asymptotic $1 - \varphi(k) \sim c |k|^\alpha$. -/
def HasCharFun1DAsymptotic (φ : ℝ → ℂ) (α c : ℝ) : Prop :=
  Tendsto (fun k : ℝ ↦ (1 - φ k) / ((c * |k| ^ α : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 1)

/-- Definitional unfolding of `HasCharFun1DAsymptotic`. -/
theorem hasCharFun1DAsymptotic_def (φ : ℝ → ℂ) (α c : ℝ) :
    HasCharFun1DAsymptotic φ α c =
      Tendsto (fun k : ℝ ↦ (1 - φ k) / ((c * |k| ^ α : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 1) := by rfl

/-- Characterization of `HasCharFun1DAsymptotic` as a punctured-origin ratio limit. -/
@[simp, grind =]
theorem hasCharFun1DAsymptotic_iff {φ : ℝ → ℂ} {α c : ℝ} :
    HasCharFun1DAsymptotic φ α c ↔
      Tendsto (fun k : ℝ ↦ (1 - φ k) / ((c * |k| ^ α : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 1) := by rfl

/-- Equivalence between `HasCharFun1DAsymptotic` on `perturbationCharFun1D X P` and
`HasCharFunRadialAsymptotic` on `euclideanOneEquiv.symm ∘ X`. -/
theorem hasCharFun1DAsymptotic_iff_radial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α c : ℝ} :
    HasCharFun1DAsymptotic (perturbationCharFun1D X P) α c ↔
      HasCharFunRadialAsymptotic
        (perturbationCharFun (fun ω ↦ euclideanOneEquiv.symm (X ω)) P) α (fun _ ↦ c) := by
  rw [hasCharFun1DAsymptotic_iff, hasCharFunRadialAsymptotic_iff]
  have hchar : ∀ k : EuclideanSpace ℝ (Fin 1),
      perturbationCharFun (fun ω ↦ euclideanOneEquiv.symm (X ω)) P k =
        perturbationCharFun1D X P (k 0) := fun k ↦ by
    rw [perturbationCharFun_def, perturbationCharFun1D_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
    dsimp only; rw [PiLp.inner_apply, Fin.sum_univ_one, euclideanOneEquiv_symm_apply]
    simp [mul_comm]
  have hnorm : ∀ k : EuclideanSpace ℝ (Fin 1), ‖k‖ = |k 0| := fun k ↦ by
    rw [← euclideanOneEquiv.norm_map k, euclideanOneEquiv_apply, Real.norm_eq_abs]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmap : Tendsto (fun k : EuclideanSpace ℝ (Fin 1) ↦ k 0) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
        ((by simpa using euclideanOneEquiv.continuous.tendsto 0 :
          Tendsto euclideanOneEquiv (𝓝 0) (𝓝 0)).congr fun k ↦ euclideanOneEquiv_apply k),
        eventually_mem_nhdsWithin.mono fun k hk (h0 : k 0 = 0) ↦
          hk (euclideanOneEquiv.injective (by simpa using h0))⟩
    exact (h.comp hmap).congr fun k ↦ by simp [Function.comp_apply, hchar k, hnorm k]
  · have hmap :
        Tendsto (euclideanOneEquiv.symm : ℝ → EuclideanSpace ℝ (Fin 1)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using euclideanOneEquiv.symm.continuous.tendsto 0),
        eventually_mem_nhdsWithin.mono fun u (hu : u ≠ 0) h0 ↦
          hu (euclideanOneEquiv.symm.injective (by simpa using h0))⟩
    exact (h.comp hmap).congr fun u ↦ by simp [Function.comp_apply, hchar]

/-- Equivalence between `HasCharFun1DAsymptotic` on coordinate `0` and `HasCharFunRadialAsymptotic`
on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasCharFun1DAsymptotic_coord_iff_radial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 1)} {α c : ℝ} :
    HasCharFun1DAsymptotic (perturbationCharFun1D (fun ω ↦ X ω 0) P) α c ↔
      HasCharFunRadialAsymptotic (perturbationCharFun X P) α (fun _ ↦ c) := by
  have heq : (fun ω ↦ euclideanOneEquiv.symm (X ω 0)) = X := by ext ω j; fin_cases j; simp
  simpa [heq] using hasCharFun1DAsymptotic_iff_radial (P := P) (X := fun ω ↦ X ω 0)

/-- Fractional moment integrability $\mathbb{E}[|X|^\mu] < \infty$ for $\mu \in [0, \alpha)$ under
`HasCharFun1DAsymptotic (perturbationCharFun1D X P) α c` with $c > 0$. -/
theorem HasCharFun1DAsymptotic.integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {α c : ℝ}
    (hc : 0 < c) (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D X P) α c) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμα : μ < α) : Integrable (fun ω ↦ |X ω| ^ μ) P :=
  (lemma_char_and_moment_perturbationCharFun
    (euclideanOneEquiv.symm.continuous.measurable.comp_aemeasurable hX)
    (isSlowlyVaryingAtZero_const hc)
    (hasCharFun1DAsymptotic_iff_radial.mp hφ) hμ0 hμα).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply]; rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs])

/-- Quantitative punctured-origin error bound $|\varphi(k) - (1 - c |k|^\alpha)| \le \varepsilon c
|k|^\alpha$ on a small ball $|k| < \delta$ from `HasCharFun1DAsymptotic`. -/
theorem exists_ball_bound_of_hasCharFun1DAsymptotic {φ : ℝ → ℂ} {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hφ0 : φ 0 = 1) (hφ : HasCharFun1DAsymptotic φ α c) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ k : ℝ, |k| < δ →
      ‖φ k - (1 - ((c * |k| ^ α : ℝ) : ℂ))‖ ≤ ε * (c * |k| ^ α) := by
  have hnorm : Tendsto (fun k : ℝ ↦ ‖(1 - φ k) / ((c * |k| ^ α : ℝ) : ℂ) - 1‖)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      (continuous_norm.tendsto (0 : ℂ)).comp (by simpa using hφ.sub_const (1 : ℂ))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hnorm.eventually (gt_mem_nhds hε)))
  refine ⟨δ, hδ_pos, fun k hk ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; simp [hφ0, Real.zero_rpow hα.ne']
  · have hlt := hδ (by simpa [Real.dist_eq] using hk) hk0
    have hpos : 0 < c * |k| ^ α := mul_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr hk0) α)
    have hposC : ((c * |k| ^ α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hident : φ k - (1 - ((c * |k| ^ α : ℝ) : ℂ)) =
        -((1 - φ k) / ((c * |k| ^ α : ℝ) : ℂ) - 1) * ((c * |k| ^ α : ℝ) : ℂ) := by
      field_simp [hposC]; ring
    rw [hident, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_right hlt.le hpos.le

/-- Symmetric truncated one-dimensional integer lattice $\{x \in \mathbb{Z} : |x| \le R\}$. -/
noncomputable def truncLattice1D (R : ℝ) : Finset ℤ := Finset.Icc (-⌊R⌋) ⌊R⌋

/-- Definitional unfolding of `truncLattice1D`. -/
theorem truncLattice1D_def (R : ℝ) : truncLattice1D R = Finset.Icc (-⌊R⌋) ⌊R⌋ := by rfl

/-- Membership in `truncLattice1D R` is equivalent to $|x| \le R$. -/
@[simp, grind =]
theorem mem_truncLattice1D_iff {R : ℝ} {x : ℤ} : x ∈ truncLattice1D R ↔ |(x : ℝ)| ≤ R := by
  rw [truncLattice1D_def, Finset.mem_Icc, abs_le]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_le.mp (by exact_mod_cast Int.le_floor.mp (neg_le.mp h1)),
    Int.le_floor.mp h2⟩, fun ⟨h1, h2⟩ ↦ ⟨neg_le.mpr (Int.le_floor.mpr ?_), Int.le_floor.mpr h2⟩⟩
  rw [Int.cast_neg]; exact neg_le.mp h1

/-- Cardinality upper bound $|\{x \in \mathbb{Z} : |x| \le R\}| \le 3 R$ for $R \ge 1$. -/
theorem card_truncLattice1D_le {R : ℝ} (hR : 1 ≤ R) :
    ((truncLattice1D R).card : ℝ) ≤ 3 * R := by
  rw [truncLattice1D_def, Int.card_Icc]
  have hfl0 : (0 : ℤ) ≤ ⌊R⌋ := Int.floor_nonneg.mpr (zero_le_one.trans hR)
  have hcast : (((⌊R⌋ + 1 - -⌊R⌋).toNat : ℕ) : ℝ) = ((⌊R⌋ + 1 - -⌊R⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcast]; push_cast; linarith [Int.floor_le R]

/-! ### 2. Analytical Helpers: Phase Differences, Taylor Bounds, and Lattice Tails -/

private lemma norm_cexp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  let m : ℝ := (a + b) / 2; let d : ℝ := (a - b) / 2
  have hfactor : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp ((m : ℂ) * Complex.I) *
        (Complex.exp ((d : ℂ) * Complex.I) - Complex.exp ((-d : ℝ) * Complex.I)) := by
    simp only [m, d, mul_sub, ← Complex.exp_add]; congr 2 <;> push_cast <;> ring
  have hsin : Complex.exp ((d : ℂ) * Complex.I) - Complex.exp ((-d : ℝ) * Complex.I) =
      2 * Complex.I * (Real.sin d : ℂ) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hfactor, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two).trans_eq
    (by dsimp [d]; rw [abs_div, Nat.abs_ofNat]; ring)

private lemma abs_schwartz_sub_taylor_le_rpow (f : 𝓢(ℝ, ℝ)) {q : ℝ} (hq1 : 1 ≤ q)
    (hq2 : q ≤ 2) (a h : ℝ) :
    |f (a + h) - f a - deriv f a * h| ≤
      (SchwartzMap.seminorm ℝ 0 2 f + 2 * SchwartzMap.seminorm ℝ 0 0 f +
        SchwartzMap.seminorm ℝ 0 1 f) * |h| ^ q := by
  let M₀ := SchwartzMap.seminorm ℝ 0 0 f; let M₁ := SchwartzMap.seminorm ℝ 0 1 f
  let M₂ := SchwartzMap.seminorm ℝ 0 2 f
  have hM₀_nn : 0 ≤ M₀ := apply_nonneg _ f; have hM₁_nn : 0 ≤ M₁ := apply_nonneg _ f
  have hM₂_nn : 0 ≤ M₂ := apply_nonneg _ f
  have hf_le : ∀ y, |f y| ≤ M₀ := fun y ↦ by
    simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f y
  have hdf_le : ∀ y, |deriv f y| ≤ M₁ := fun y ↦ by
    simpa [Real.norm_eq_abs, iteratedDeriv_one] using SchwartzMap.le_seminorm' ℝ 0 1 f y
  have hddf_le : ∀ y, |deriv (deriv f) y| ≤ M₂ := fun y ↦ by
    have h2 := SchwartzMap.le_seminorm' ℝ 0 2 f y
    rwa [pow_zero, one_mul, iteratedDeriv_succ, iteratedDeriv_one, Real.norm_eq_abs] at h2
  rcases le_or_gt |h| 1 with hh1 | hh1
  · by_cases hh0 : h = 0
    · subst hh0; simp [Real.zero_rpow (zero_lt_one.trans_le hq1).ne']
    · have hh_pos : 0 < |h| := abs_pos.mpr hh0
      let dfS : 𝓢(ℝ, ℝ) := SchwartzMap.derivCLM ℝ ℝ f
      have hf_diff : ∀ y, HasDerivAt f (deriv f y) y := fun _ ↦
        ((f.smooth 1).differentiable one_ne_zero).differentiableAt.hasDerivAt
      have hdf_diff : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y := fun y ↦ by
        have hd : HasDerivAt dfS (deriv dfS y) y :=
          ((dfS.smooth 1).differentiable one_ne_zero).differentiableAt.hasDerivAt
        rwa [show (dfS : ℝ → ℝ) = deriv f from funext (SchwartzMap.derivCLM_apply ℝ f)] at hd
      have h_lip_df : ∀ s ∈ Icc (0 : ℝ) 1,
          |deriv f (a + s * h) - deriv f a| ≤ M₂ * |h| := fun s hs ↦ by
        have hψ : ∀ τ,
            HasDerivAt (fun τ ↦ deriv f (a + τ * h)) (deriv (deriv f) (a + τ * h) * h) τ :=
          fun τ ↦ (hdf_diff _).comp τ (by simpa using ((hasDerivAt_id τ).mul_const h).const_add a)
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) 1)
          (fun τ _ ↦ (hψ τ).differentiableAt) (fun τ _ ↦ by
            rw [(hψ τ).deriv, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hddf_le _) (abs_nonneg h))
          (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hs
        have hmv' : |deriv f (a + s * h) - deriv f a| ≤ M₂ * |h| * |s - 0| := by
          simpa [Real.norm_eq_abs] using hmv
        have hs_le : |s - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2
        exact hmv'.trans (by nlinarith [mul_nonneg hM₂_nn (abs_nonneg h)])
      let φ : ℝ → ℝ := fun s ↦ f (a + s * h) - s * (deriv f a * h)
      have hφ_deriv : ∀ s, HasDerivAt φ ((deriv f (a + s * h) - deriv f a) * h) s := fun s ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ f (a + u * h)) (deriv f (a + s * h) * h) s :=
          (hf_diff _).comp s (by simpa using ((hasDerivAt_id s).mul_const h).const_add a)
        have h2 : HasDerivAt (fun u : ℝ ↦ u * (deriv f a * h)) (deriv f a * h) s := by
          simpa using (hasDerivAt_id s).mul_const (deriv f a * h)
        exact (h1.sub h2).congr_deriv (by ring)
      have hmvφ := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) 1)
        (fun s _ ↦ (hφ_deriv s).differentiableAt) (fun s hs ↦ by
          rw [(hφ_deriv s).deriv, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (h_lip_df s hs) (abs_nonneg h))
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hquad : |f (a + h) - f a - deriv f a * h| ≤ M₂ * |h| ^ 2 := by
        rw [show f (a + h) - f a - deriv f a * h = φ 1 - φ 0 by simp [φ]; ring, ← Real.norm_eq_abs]
        exact hmvφ.trans_eq (by simp [sq, mul_assoc])
      have hpow_le : |h| ^ 2 ≤ |h| ^ q :=
        Real.rpow_two |h| ▸ Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 hq2
      exact (hquad.trans (mul_le_mul_of_nonneg_left hpow_le hM₂_nn)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg h) q))
  · have hone_le : 1 ≤ |h| ^ q := Real.one_le_rpow hh1.le (zero_le_one.trans hq1)
    have hh_le : |h| ≤ |h| ^ q := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh1.le hq1
    have htri : |f (a + h) - f a - deriv f a * h| ≤ 2 * M₀ + M₁ * |h| := by
      calc |f (a + h) - f a - deriv f a * h|
          ≤ (|f (a + h)| + |f a|) + |deriv f a| * |h| := by
            rw [← abs_mul]; exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ (M₀ + M₀) + M₁ * |h| := add_le_add (add_le_add (hf_le _) (hf_le _))
            (mul_le_mul_of_nonneg_right (hdf_le _) (abs_nonneg h))
        _ = 2 * M₀ + M₁ * |h| := by ring
    nlinarith [Real.rpow_nonneg (abs_nonneg h) q]

/-- Summability of $|x|^{-p}$ over $x \in \mathbb{Z}$ for $p > 1$ (with Mathlib's convention
$1 / 0^p = 0$ at $x = 0$). -/
lemma summable_one_div_int_abs_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun x : ℤ ↦ 1 / |(x : ℝ)| ^ p) := by
  have hnat : Summable (fun n : ℕ ↦ 1 / |((n : ℤ) : ℝ)| ^ p) :=
    (Real.summable_one_div_nat_rpow.mpr hp).congr fun n ↦ by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  exact Summable.of_nat_of_neg hnat (hnat.congr fun n ↦ by simp)

/-- Summability of the exterior lattice tail $\sum_{|x| > R} |x|^{-p}$ for $p > 1$. -/
lemma summable_tail_one_div_int_abs_rpow (R : ℝ) {p : ℝ} (hp : 1 < p) :
    Summable (fun x : ℤ ↦ if x ∈ truncLattice1D R then (0 : ℝ) else 1 / |(x : ℝ)| ^ p) :=
  (summable_one_div_int_abs_rpow hp).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    fun _ ↦ by
      split_ifs
      · exact div_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) p)
      · rfl

/-- Integral-comparison upper bound $\sum_{|x| > R} |x|^{-p} \le \frac{2^p}{p - 1} R^{1 - p}$
for $R > 2$ and $p > 1$. -/
lemma tsum_int_tail_rpow_le {R p : ℝ} (hR : 2 < R) (hp : 1 < p) :
    (∑' x : ℤ, if x ∈ truncLattice1D R then (0 : ℝ) else 1 / |(x : ℝ)| ^ p) ≤
      (2 ^ p / (p - 1)) * R ^ (1 - p) := by
  let g : ℤ → ℝ := fun x ↦ if x ∈ truncLattice1D R then 0 else 1 / |(x : ℝ)| ^ p
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ by dsimp [g]; split_ifs <;> positivity
  have hg_sum : Summable g := summable_tail_one_div_int_abs_rpow R hp
  have hg0 : g 0 = 0 := by simp [g, zero_le_two.trans hR.le]
  have hg_even : ∀ n : ℕ, g (-n) = g n := fun _ ↦ by simp [g]
  have hsplit := Summable.tsum_of_nat_of_neg (f := g)
    (hg_sum.comp_injective Int.ofNat_injective)
    (hg_sum.comp_injective (neg_injective.comp Int.ofNat_injective))
  simp_rw [hg0, sub_zero, hg_even] at hsplit
  let M : ℕ := ⌊R⌋.toNat
  have hfl_ge2 : (2 : ℤ) ≤ ⌊R⌋ := Int.le_floor.mpr hR.le
  have hM_cast : (M : ℝ) = (⌊R⌋ : ℝ) := by
    dsimp [M]; exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hM_gt : R / 2 < (M : ℝ) := by rw [hM_cast]; linarith [Int.sub_one_lt_floor R]
  have hM_pos : 0 < (M : ℝ) := (by positivity : 0 < R / 2).trans hM_gt
  have hnat_le : ∀ n : ℕ, n ≤ M → g n = 0 := fun n hn ↦
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by
      rw [mem_truncLattice1D_iff, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
      exact ((Nat.cast_le.mpr hn).trans_eq hM_cast).trans (Int.floor_le R)))
  have hshift : (∑' n : ℕ, g n) = ∑' j : ℕ, g ((M + 1 + j : ℕ) : ℤ) := by
    have h1 := (hg_sum.comp_injective Int.ofNat_injective).sum_add_tsum_nat_add (M + 1)
    dsimp only [Function.comp_apply, Int.ofNat_eq_natCast] at h1
    rw [Finset.sum_eq_zero fun i hi ↦ hnat_le i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      zero_add] at h1
    exact h1.symm.trans (tsum_congr fun j ↦ by congr 2; omega)
  let φ : ℝ → ℝ := fun u ↦ -u ^ (1 - p) / (p - 1)
  have hstep : ∀ j : ℕ, 1 / ((M + 1 + j : ℕ) : ℝ) ^ p ≤
      φ ((M + 1 + j : ℕ) : ℝ) - φ ((M + j : ℕ) : ℝ) := fun j ↦ by
    let a : ℝ := ((M + j : ℕ) : ℝ); have ha_pos : 0 < a := by dsimp [a]; push_cast; linarith
    rw [show ((M + 1 + j : ℕ) : ℝ) = a + 1 by dsimp [a]; push_cast; ring]
    let ψ : ℝ → ℝ := fun u ↦ φ u - u / (a + 1) ^ p
    have hψ_deriv : ∀ u > (0 : ℝ), HasDerivAt ψ (1 / u ^ p - 1 / (a + 1) ^ p) u := fun u hu ↦ by
      have h1 : HasDerivAt φ (1 / u ^ p) u :=
        ((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hu.ne')).neg.div_const
          (p - 1)).congr_deriv
          (by rw [show 1 - p - 1 = -p by ring, Real.rpow_neg hu.le]
              field_simp [(sub_pos.mpr hp).ne']; ring)
      exact h1.sub ((hasDerivAt_id u).div_const ((a + 1) ^ p) |>.congr_deriv (by simp))
    have hmono : MonotoneOn ψ (Icc a (a + 1)) := monotoneOn_of_deriv_nonneg (convex_Icc a (a + 1))
      (fun u hu ↦ (hψ_deriv u (ha_pos.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hψ_deriv u
        (ha_pos.trans_le (interior_subset hu).1)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        have hu' : u ∈ Icc a (a + 1) := interior_subset hu
        have hu_pos : 0 < u := ha_pos.trans_le hu'.1
        rw [(hψ_deriv u hu_pos).deriv, sub_nonneg]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu_pos p)
          (Real.rpow_le_rpow hu_pos.le hu'.2 (zero_lt_one.trans hp).le)
    have hle := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    dsimp [ψ] at hle
    linarith [show (a + 1) / (a + 1) ^ p - a / (a + 1) ^ p = 1 / (a + 1) ^ p by ring]
  have htail_le : (∑' j : ℕ, g ((M + 1 + j : ℕ) : ℤ)) ≤ (M : ℝ) ^ (1 - p) / (p - 1) := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ hg_nn _) fun K ↦ ?_
    calc ∑ j ∈ Finset.range K, g ((M + 1 + j : ℕ) : ℤ)
        ≤ ∑ j ∈ Finset.range K, (1 / ((M + 1 + j : ℕ) : ℝ) ^ p) := Finset.sum_le_sum fun j _ ↦ by
          dsimp [g]; split_ifs
          · positivity
          · simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1 + (j : ℝ))]
      _ ≤ ∑ j ∈ Finset.range K, (φ ((M + 1 + j : ℕ) : ℝ) - φ ((M + j : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = ∑ j ∈ Finset.range K, (φ ((M + (j + 1) : ℕ) : ℝ) - φ ((M + j : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            congr 2; push_cast; ring
      _ = φ ((M + K : ℕ) : ℝ) - φ ((M + 0 : ℕ) : ℝ) :=
          Finset.sum_range_sub (fun j : ℕ ↦ φ ((M + j : ℕ) : ℝ)) K
      _ ≤ (M : ℝ) ^ (1 - p) / (p - 1) := by
          have hφ_nonpos : φ ((M + K : ℕ) : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sub_pos.mpr hp).le
          rw [Nat.add_zero]
          have hφM : -φ (M : ℝ) = (M : ℝ) ^ (1 - p) / (p - 1) := by dsimp [φ]; ring
          linarith
  have hMR : (M : ℝ) ^ (1 - p) ≤ 2 ^ (p - 1) * R ^ (1 - p) := by
    have hR_pos : 0 < R := zero_lt_two.trans hR
    rw [show (M : ℝ) ^ (1 - p) = ((M : ℝ) ^ (p - 1))⁻¹ by
        rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hM_pos.le],
      show 2 ^ (p - 1) * R ^ (1 - p) = ((R / 2) ^ (p - 1))⁻¹ by
        rw [Real.div_rpow hR_pos.le zero_le_two, inv_div, div_eq_mul_inv,
          ← Real.rpow_neg hR_pos.le, show -(p - 1) = 1 - p by ring]]
    exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hR_pos) _)
      (Real.rpow_le_rpow (half_pos hR_pos).le hM_gt.le (sub_pos.mpr hp).le)
  calc (∑' x : ℤ, g x) = 2 * ∑' j : ℕ, g ((M + 1 + j : ℕ) : ℤ) := by rw [hsplit, two_mul, hshift]
    _ ≤ 2 * ((2 ^ (p - 1) * R ^ (1 - p)) / (p - 1)) :=
        mul_le_mul_of_nonneg_left (htail_le.trans (div_le_div_of_nonneg_right hMR
          (sub_pos.mpr hp).le)) zero_le_two
    _ = (2 ^ p / (p - 1)) * R ^ (1 - p) := by
        rw [show (2 : ℝ) ^ p = 2 ^ (1 + (p - 1)) by congr 1; ring,
          Real.rpow_add two_pos, Real.rpow_one]; ring

/-- Almost-everywhere summability, $L^1$ integrability, and triangle inequality for a series of
integrable functions $\sum_{x \in \mathbb{Z}} g_x$ with summable $L^1$ norms. -/
lemma summable_ae_and_integral_abs_tsum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ℤ → Ω → ℝ} (hg : ∀ x : ℤ, Integrable (g x) P)
    (hsum : Summable (fun x : ℤ ↦ ∫ ω, |g x ω| ∂P)) :
    (∀ᵐ ω ∂P, Summable (fun x : ℤ ↦ g x ω)) ∧ Integrable (fun ω ↦ ∑' x : ℤ, g x ω) P ∧
      (∫ ω, |∑' x : ℤ, g x ω| ∂P) ≤ ∑' x : ℤ, ∫ ω, |g x ω| ∂P := by
  have hen : ∀ x, AEMeasurable (fun ω ↦ ‖g x ω‖ₑ) P := fun x ↦ (hg x).1.eNorm
  have hl_eq : ∀ x, (∫⁻ ω, ‖g x ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, |g x ω| ∂P) := fun x ↦ by
    simpa [Real.norm_eq_abs] using (ofReal_integral_norm_eq_lintegral_eNorm (hg x)).symm
  have htsum_lt : (∫⁻ ω, ∑' x : ℤ, ‖g x ω‖ₑ ∂P) < ⊤ := by
    rw [lintegral_tsum hen]; simp_rw [hl_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  have hae_abs : ∀ᵐ ω ∂P, Summable (fun x : ℤ ↦ |g x ω|) :=
    (ae_lt_top' (AEMeasurable.tsum hen) htsum_lt.ne).mono fun ω hω ↦ by
      have h := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by simpa [eNorm_eq_nnNorm] using hω.ne)
      simpa [Real.norm_eq_abs] using h
  have hae_sum : ∀ᵐ ω ∂P, Summable (fun x : ℤ ↦ g x ω) :=
    hae_abs.mono fun _ h ↦ Summable.of_norm (by simpa [Real.norm_eq_abs] using h)
  have hmeas_tsum : AEStronglyMeasurable (fun ω ↦ ∑' x : ℤ, g x ω) P :=
    aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℤ))
      (fun s ↦ s.aestronglyMeasurable_fun_sum fun x _ ↦ (hg x).1)
      (hae_sum.mono fun _ h ↦ h.hasSum)
  have hmeas_norm : AEStronglyMeasurable (fun ω ↦ ∑' x : ℤ, |g x ω|) P :=
    aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℤ))
      (fun s ↦ s.aestronglyMeasurable_fun_sum fun x _ ↦ (hg x).norm.1)
      (hae_abs.mono fun _ h ↦ h.hasSum)
  have hint_norm : Integrable (fun ω ↦ ∑' x : ℤ, |g x ω|) P := ⟨hmeas_norm,
    (lintegral_congr_ae (hae_abs.mono fun ω hω ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hω]
      exact tsum_congr fun x ↦ by rw [← ofReal_norm, Real.norm_eq_abs])).trans_lt
      htsum_lt⟩
  have hae_le : ∀ᵐ ω ∂P, |∑' x : ℤ, g x ω| ≤ ∑' x : ℤ, |g x ω| :=
    hae_abs.mono fun ω hω ↦ by
      have hnorm : Summable (fun x : ℤ ↦ ‖g x ω‖) := by simpa [Real.norm_eq_abs] using hω
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  have hint_tsum : Integrable (fun ω ↦ ∑' x : ℤ, g x ω) P :=
    hint_norm.mono' hmeas_tsum (hae_le.mono fun _ hω ↦ by rw [Real.norm_eq_abs]; exact hω)
  refine ⟨hae_sum, hint_tsum, (integral_mono_ae hint_tsum.norm hint_norm hae_le).trans_eq ?_⟩
  exact (integral_tsum_of_summable_integral_norm (fun x ↦ (hg x).norm)
    (hsum.congr fun _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      by simp [Real.norm_eq_abs]))).symm

/-- Pointwise dyadic-split upper bound on $|f((x + u) / r)|$ for $f \in \mathcal{S}(\mathbb{R})$
and $x \in \mathbb{Z} \setminus \{0\}$ into a rapid-decay term and a fractional-moment term. -/
lemma abs_schwartz_shifted_div_le (f : 𝓢(ℝ, ℝ)) {r : ℝ} (hr : r ≠ 0) {x : ℤ}
    (hx : x ≠ 0) (u : ℝ) (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    |f (((x : ℝ) + u) / r)| ≤
      (SchwartzMap.seminorm ℝ k 0 f * 2 ^ k * |r| ^ k) * (1 / |(x : ℝ)| ^ (k : ℝ)) +
        (SchwartzMap.seminorm ℝ 0 0 f * 2 ^ β * |u| ^ β) * (1 / |(x : ℝ)| ^ β) := by
  let S_k := SchwartzMap.seminorm ℝ k 0 f; let M₀ := SchwartzMap.seminorm ℝ 0 0 f
  have hSk_nn : 0 ≤ S_k := apply_nonneg _ f; have hM₀_nn : 0 ≤ M₀ := apply_nonneg _ f
  have hx_pos : 0 < |(x : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx)
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  rcases le_or_gt (|(x : ℝ)| / 2) |(x : ℝ) + u| with hge | hlt
  · have hdiv_ge : |(x : ℝ)| / (2 * |r|) ≤ |((x : ℝ) + u) / r| := by
      rw [abs_div, div_mul_eq_div_div]; exact div_le_div_of_nonneg_right hge hr_pos.le
    have hsem : |((x : ℝ) + u) / r| ^ k * |f (((x : ℝ) + u) / r)| ≤ S_k := by
      simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm' ℝ k 0 f (((x : ℝ) + u) / r)
    have hmul := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiv_ge k)
      (abs_nonneg _)).trans hsem
    rw [div_pow, mul_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hmul
    have hbd : |f (((x : ℝ) + u) / r)| ≤
        (S_k * 2 ^ k * |r| ^ k) * (1 / |(x : ℝ)| ^ (k : ℝ)) := by
      rw [Real.rpow_natCast]
      calc |f (((x : ℝ) + u) / r)|
          = (|(x : ℝ)| ^ k * |f (((x : ℝ) + u) / r)|) / |(x : ℝ)| ^ k := by
            field_simp [(pow_pos hx_pos k).ne']
        _ ≤ (S_k * (2 ^ k * |r| ^ k)) / |(x : ℝ)| ^ k :=
            div_le_div_of_nonneg_right hmul (pow_pos hx_pos k).le
        _ = (S_k * 2 ^ k * |r| ^ k) * (1 / |(x : ℝ)| ^ k) := by ring
    exact hbd.trans (le_add_of_nonneg_right (by positivity))
  · have hu_gt : |(x : ℝ)| / 2 < |u| := by
      have htri : |(x : ℝ)| ≤ |(x : ℝ) + u| + |u| := by
        simpa [abs_neg] using abs_add_le ((x : ℝ) + u) (-u)
      linarith
    have hpow : 1 ≤ (2 * |u| / |(x : ℝ)|) ^ β :=
      Real.one_le_rpow ((le_div_iff₀ hx_pos).mpr (by linarith)) hβ.le
    have hf_le : |f (((x : ℝ) + u) / r)| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f (((x : ℝ) + u) / r)
    refine (?_ : |f (((x : ℝ) + u) / r)| ≤ (M₀ * 2 ^ β * |u| ^ β) * (1 / |(x : ℝ)| ^ β)).trans
      (le_add_of_nonneg_left (by positivity))
    calc |f (((x : ℝ) + u) / r)| ≤ M₀ * (2 * |u| / |(x : ℝ)|) ^ β :=
          (by linarith : _ ≤ M₀ * 1).trans (mul_le_mul_of_nonneg_left hpow hM₀_nn)
      _ = (M₀ * 2 ^ β * |u| ^ β) * (1 / |(x : ℝ)| ^ β) := by
          rw [Real.div_rpow (by positivity) hx_pos.le, Real.mul_rpow zero_le_two (abs_nonneg _)]
          ring

/-- Summability of $\|g(x / r)\|^\alpha$ over $x \in \mathbb{Z}$ for a Schwartz map $g$,
$\alpha \ge 1$, and $r > 0$. -/
lemma summable_schwartz_div_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : 𝓢(ℝ, E)) {α r : ℝ} (hα : 1 ≤ α) (hr : 0 < r) :
    Summable (fun x : ℤ ↦ ‖g ((x : ℝ) / r)‖ ^ α) := by
  let M := SchwartzMap.seminorm ℝ 0 0 g; let S₂ := SchwartzMap.seminorm ℝ 2 0 g
  have hM_nn : 0 ≤ M := apply_nonneg _ g
  have hmaj : Summable (fun x : ℤ ↦ if x = 0 then ‖g 0‖ ^ α
      else (M ^ (α - 1) * S₂ * r ^ 2) * (1 / |(x : ℝ)| ^ (2 : ℝ))) :=
    ((summable_one_div_int_abs_rpow one_lt_two).mul_left
      (M ^ (α - 1) * S₂ * r ^ 2)).congr_cofinite
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨({0} : Set ℤ)ᶜ,
        (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite,
        fun _ hx ↦ by simp [Set.mem_compl_singleton_iff.mp hx]⟩)
  refine hmaj.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) α) fun x ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0; simp
  · simp only [hx0, ↓reduceIte]
    have hx_pos : 0 < |(x : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx0)
    have hsem := SchwartzMap.le_seminorm' ℝ 2 0 g ((x : ℝ) / r)
    rw [iteratedDeriv_zero, abs_div, abs_of_pos hr, div_pow, div_mul_eq_mul_div,
      div_le_iff₀ (pow_pos hr 2)] at hsem
    have hg_decay : ‖g ((x : ℝ) / r)‖ ≤ S₂ * r ^ 2 / |(x : ℝ)| ^ 2 :=
      (le_div_iff₀ (pow_pos hx_pos 2)).mpr (by linarith)
    have hg_M : ‖g ((x : ℝ) / r)‖ ≤ M := SchwartzMap.norm_le_seminorm ℝ g ((x : ℝ) / r)
    by_cases hg0 : ‖g ((x : ℝ) / r)‖ = 0
    · rw [hg0, Real.zero_rpow (zero_lt_one.trans_le hα).ne']; positivity
    · have hp : 0 < ‖g ((x : ℝ) / r)‖ := (norm_nonneg _).lt_of_ne' hg0
      calc ‖g ((x : ℝ) / r)‖ ^ α = ‖g ((x : ℝ) / r)‖ ^ (α - 1) * ‖g ((x : ℝ) / r)‖ := by
            rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
        _ ≤ M ^ (α - 1) * (S₂ * r ^ 2 / |(x : ℝ)| ^ 2) :=
            mul_le_mul (Real.rpow_le_rpow hp.le hg_M (sub_nonneg.mpr hα)) hg_decay hp.le
              (Real.rpow_nonneg hM_nn _)
        _ = (M ^ (α - 1) * S₂ * r ^ 2) * (1 / |(x : ℝ)| ^ (2 : ℝ)) := by
            rw [Real.rpow_two]; ring

/-! ### 3. Main-Term Taylor Decoupling and Near-Zero Counterexample -/

/-- Moment-hypothesis form of the truncated product Taylor decoupling bound on $|x| \le r^\gamma$
for $r \ge 1$. -/
theorem lemma_al_big_main_term_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ}
    (hξ : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    (α : ℝ) {γ p : ℝ} (hγ : 0 ≤ γ) (hp : 1 < p) (t : ℝ) (f : 𝓢(ℝ, ℝ))
    (hint : Integrable (fun ω ↦ |ξ 0 ω| ^ (1 + 1 / p)) P) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      ‖(∏ x ∈ truncLattice1D (r ^ γ),
          ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (f (((x : ℝ) + ξ x ω) / r) : ℂ) *
            ((r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P) -
        (∏ x ∈ truncLattice1D (r ^ γ),
          ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
            ((f ((x : ℝ) / r) + deriv f ((x : ℝ) / r) * (ξ x ω / r) : ℝ) : ℂ) *
            ((r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P)‖ ≤
        C * (r ^ (γ + (α - 1) / α) / r ^ (1 + 1 / p)) := by
  let q : ℝ := 1 + 1 / p
  have hq1 : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hq2 : q ≤ 2 := by dsimp [q]; linarith [(div_lt_one (zero_lt_one.trans hp)).mpr hp]
  let K : ℝ := SchwartzMap.seminorm ℝ 0 2 f + 2 * SchwartzMap.seminorm ℝ 0 0 f +
    SchwartzMap.seminorm ℝ 0 1 f
  have hK_nn : 0 ≤ K := by
    have h0 := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) f
    have h1 := apply_nonneg (SchwartzMap.seminorm ℝ 0 1) f
    have h2 := apply_nonneg (SchwartzMap.seminorm ℝ 0 2) f
    dsimp [K]; linarith
  have hm_nn : 0 ≤ ∫ ω, |ξ 0 ω| ^ q ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  refine ⟨3 * |t| * K * ∫ ω, |ξ 0 ω| ^ q ∂P, mul_nonneg (by positivity) hm_nn, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let a : ℤ → ℂ := fun x ↦ ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
    (f (((x : ℝ) + ξ x ω) / r) : ℂ) * ((r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P
  let b : ℤ → ℂ := fun x ↦ ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
    ((f ((x : ℝ) / r) + deriv f ((x : ℝ) / r) * (ξ x ω / r) : ℝ) : ℂ) *
    ((r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P
  have hunit : ∀ (g : ℝ → ℝ) (hg : Continuous g) (x : ℤ),
      Integrable (fun ω ↦ Complex.exp (Complex.I * (g (ξ x ω) : ℂ))) P ∧
        ‖∫ ω, Complex.exp (Complex.I * (g (ξ x ω) : ℂ)) ∂P‖ ≤ 1 := fun g hg x ↦ by
    have hcont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * (g u : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hg))
    have hmeas := hcont.aestronglyMeasurable.comp_aemeasurable (hξ x).aemeasurable_fst
    have hnorm : ∀ ω, ‖Complex.exp (Complex.I * (g (ξ x ω) : ℂ))‖ = 1 := fun ω ↦ by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    refine ⟨Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall fun ω ↦ (hnorm ω).le), ?_⟩
    exact (norm_integral_le_integral_norm
      (fun ω ↦ Complex.exp (Complex.I * (g (ξ x ω) : ℂ)))).trans_eq (by simp [hnorm])
  have ha_eq : ∀ x : ℤ, a x = ∫ ω, Complex.exp (Complex.I *
      ((t * f (((x : ℝ) + ξ x ω) / r) * r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P := fun _ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; congr 1; push_cast; ring)
  have hb_eq : ∀ x : ℤ, b x = ∫ ω, Complex.exp (Complex.I *
      ((t * (f ((x : ℝ) / r) + deriv f ((x : ℝ) / r) * (ξ x ω / r)) *
        r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P := fun _ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; congr 1; push_cast; ring)
  have hterm : ∀ x : ℤ, ‖a x - b x‖ ≤
      |t| * r ^ ((α - 1) / α) * K * (∫ ω, |ξ 0 ω| ^ q ∂P) / r ^ q := fun x ↦ by
    rw [ha_eq x, hb_eq x]
    have hint_a :=
      (hunit (fun u ↦ t * f (((x : ℝ) + u) / r) * r ^ ((α - 1) / α)) (by fun_prop) x).1
    have hint_b := (hunit (fun u ↦ t * (f ((x : ℝ) / r) + deriv f ((x : ℝ) / r) * (u / r)) *
      r ^ ((α - 1) / α)) (by fun_prop) x).1
    have hid_q : IdentDistrib (fun ω ↦ |ξ x ω| ^ q) (fun ω ↦ |ξ 0 ω| ^ q) P P :=
      (hξ x).comp (continuous_abs.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hq1)).measurable
    rw [← integral_sub hint_a hint_b]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (((hid_q.integrable_iff.mpr hint).div_const (r ^ q)).const_mul
        (|t| * r ^ ((α - 1) / α) * K))
      (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq ?_
    · dsimp only; refine (norm_cexp_I_mul_sub_le _ _).trans ?_
      have hsub_eq : t * f (((x : ℝ) + ξ x ω) / r) * r ^ ((α - 1) / α) -
          t * (f ((x : ℝ) / r) + deriv f ((x : ℝ) / r) * (ξ x ω / r)) * r ^ ((α - 1) / α) =
          t * r ^ ((α - 1) / α) * (f ((x : ℝ) / r + ξ x ω / r) - f ((x : ℝ) / r) -
            deriv f ((x : ℝ) / r) * (ξ x ω / r)) := by rw [← add_div]; ring
      rw [hsub_eq, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
      have htay := abs_schwartz_sub_taylor_le_rpow f hq1 hq2 ((x : ℝ) / r) (ξ x ω / r)
      rw [abs_div, abs_of_pos hr_pos, Real.div_rpow (abs_nonneg _) hr_pos.le] at htay
      exact (mul_le_mul_of_nonneg_left htay (by positivity)).trans_eq (by ring)
    · rw [integral_const_mul, integral_div, hid_q.integral_eq, mul_div_assoc]
  calc ‖(∏ x ∈ truncLattice1D (r ^ γ), a x) - ∏ x ∈ truncLattice1D (r ^ γ), b x‖
      ≤ ∑ x ∈ truncLattice1D (r ^ γ), ‖a x - b x‖ :=
        TauCeti.norm_prod_sub_prod_le_sum_norm_sub _
          (fun x _ ↦ by
            rw [ha_eq x]
            exact (hunit (fun u ↦ t * f (((x : ℝ) + u) / r) * r ^ ((α - 1) / α))
              (by fun_prop) x).2)
          (fun x _ ↦ by
            rw [hb_eq x]
            exact (hunit (fun u ↦ t * (f ((x : ℝ) / r) + deriv f ((x : ℝ) / r) * (u / r)) *
              r ^ ((α - 1) / α)) (by fun_prop) x).2)
    _ ≤ ∑ _x ∈ truncLattice1D (r ^ γ),
          (|t| * r ^ ((α - 1) / α) * K * (∫ ω, |ξ 0 ω| ^ q ∂P) / r ^ q) :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ ≤ (3 * r ^ γ) * (|t| * r ^ ((α - 1) / α) * K * (∫ ω, |ξ 0 ω| ^ q ∂P) / r ^ q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_truncLattice1D_le (Real.one_le_rpow hr hγ))
          (by positivity)
    _ = (3 * |t| * K * ∫ ω, |ξ 0 ω| ^ q ∂P) * (r ^ (γ + (α - 1) / α) / r ^ q) := by
        rw [Real.rpow_add hr_pos γ ((α - 1) / α)]; ring

/-- Truncated characteristic-function Taylor decoupling bound on $|x| \le r^\gamma$ for $r \ge 1$
under `HasCharFun1DAsymptotic`. -/
theorem lemma_al_big_main_term {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ}
    (hξ : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {α c γ p : ℝ} (hc : 0 < c) (hγ : 1 < γ) (hp : 1 < p) (hpα : 1 + 1 / p < α)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) α c)
    (t : ℝ) (f : 𝓢(ℝ, ℝ)) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      ‖(∏ x ∈ truncLattice1D (r ^ γ),
          ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (f (((x : ℝ) + ξ x ω) / r) : ℂ) *
            ((r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P) -
        (∏ x ∈ truncLattice1D (r ^ γ),
          ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
            ((f ((x : ℝ) / r) + deriv f ((x : ℝ) / r) * (ξ x ω / r) : ℝ) : ℂ) *
            ((r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P)‖ ≤
        C * (r ^ (γ + (α - 1) / α) / r ^ (1 + 1 / p)) :=
  lemma_al_big_main_term_of_integrable hξ α (zero_le_one.trans hγ.le) hp t f
    (hφ.integrable_abs_rpow (hξ 0).aemeasurable_fst hc (by positivity) hpα)

/-- Near-zero counterexample showing that the large-$r$ threshold $1 \le r$ in
`lemma_al_big_main_term` cannot be relaxed to all $r > 0$. -/
theorem not_lemma_al_big_main_term_near_zero :
    let μ₀ : Measure ℝ := paperStableMeasure (3 / 2) 1
    let P : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ ↦ μ₀
    let ξ : ℤ → (ℤ → ℝ) → ℝ := fun x ω ↦ ω x
    let gR : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM
      (SchwartzMap.gaussian (V := ℝ) (b := 1) (by norm_num))
    let f : 𝓢(ℝ, ℝ) := SchwartzMap.derivCLM ℝ ℝ gR
    let α : ℝ := 3 / 2; let c : ℝ := 1; let γ : ℝ := 2; let p : ℝ := 3; let t : ℝ := -Real.pi
    IsProbabilityMeasure P ∧ iIndepFun ξ P ∧ (∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P) ∧
      α ∈ Ioc 1 2 ∧ 0 < c ∧ 1 < γ ∧ 1 < p ∧ 1 + 1 / p < α ∧
      HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) α c ∧
      ¬ ∃ C ≥ 0, ∀ r : ℝ, 0 < r →
        ‖(∏ x ∈ truncLattice1D (r ^ γ),
            ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (f (((x : ℝ) + ξ x ω) / r) : ℂ) *
              ((r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P) -
          (∏ x ∈ truncLattice1D (r ^ γ),
            ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
              ((f ((x : ℝ) / r) + deriv f ((x : ℝ) / r) * (ξ x ω / r) : ℝ) : ℂ) *
              ((r ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P)‖ ≤
          C * (r ^ (γ + (α - 1) / α) / r ^ (1 + 1 / p)) := by
  intro μ₀ P ξ gR f α c γ p t
  have hμ₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_paperStableMeasure (by norm_num) 1
  have hP_prob : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hindep : iIndepFun ξ P := iIndepFun_infinitePi (P := fun _ : ℤ ↦ μ₀) fun _ ↦ measurable_id
  have hξ : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P := fun x ↦
    { aemeasurable_fst := (measurable_pi_apply x).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by dsimp [ξ, P]; rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
  have hchar_eq : perturbationCharFun1D (ξ 0) P = perturbationCharFun1D id μ₀ := by
    ext k; rw [perturbationCharFun1D_eq_charFun (measurable_pi_apply 0).aemeasurable,
      perturbationCharFun1D_eq_charFun aemeasurable_id, Measure.map_id]
    dsimp [ξ, P]; rw [Measure.infinitePi_map_eval]
  have hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) α c := by
    rw [hchar_eq]; exact hasCharFun1DAsymptotic_iff_radial.mpr
      (hasCharFunRadialAsymptotic_paperStableMeasure (α := 3 / 2) (by norm_num))
  refine ⟨hP_prob, hindep, hξ, by norm_num [α], by norm_num [c], by norm_num [γ],
    by norm_num [p], by norm_num [p, α], hφ, ?_⟩
  rintro ⟨C, _, hC⟩
  have hgR_eq : (gR : ℝ → ℝ) = fun y ↦ Real.exp (-y ^ 2) := by
    ext y
    simp [gR, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, Real.norm_eq_abs,
      sq_abs, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.exp_ofReal_re]
  have hf_eq : (f : ℝ → ℝ) = fun y ↦ -2 * y * Real.exp (-y ^ 2) := by
    ext y; rw [SchwartzMap.derivCLM_apply ℝ gR, hgR_eq]
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Real.exp (-y ^ 2) * (-(2 * y ^ 1))) y :=
      ((hasDerivAt_pow 2 y).neg).exp
    exact (hd.congr_deriv (by ring)).deriv
  have hf0 : f 0 = 0 := by rw [hf_eq]; simp
  have hdf0 : deriv f 0 = -2 := by
    rw [hf_eq]
    have hd1 : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2)) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).neg).exp
    exact ((hd1.mul hd2).congr_deriv (by norm_num)).deriv
  let rn : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)⁻¹
  have hrn_pos : ∀ n : ℕ, 0 < rn n := fun _ ↦ inv_pos.mpr (by positivity)
  have hrn_lim : Tendsto rn atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have htrunc : ∀ n : ℕ, truncLattice1D (rn n ^ γ) = {0} := fun n ↦ by
    have hrn_lt1 : rn n < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 2))
    have hfl : ⌊rn n ^ γ⌋ = 0 := Int.floor_eq_iff.mpr
      ⟨by simpa using Real.rpow_nonneg (hrn_pos n).le γ, by
        dsimp [γ]; rw [Real.rpow_two]
        simpa using pow_lt_one₀ (hrn_pos n).le hrn_lt1 two_ne_zero⟩
    rw [truncLattice1D_def, hfl, neg_zero, Finset.Icc_self]
  let I₁ : ℕ → ℂ := fun n ↦ ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
    (f (ξ 0 ω / rn n) : ℂ) * ((rn n ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P
  let I₂ : ℕ → ℂ := fun n ↦ ∫ ω, Complex.exp (Complex.I * (t : ℂ) *
    ((f 0 + deriv f 0 * (ξ 0 ω / rn n) : ℝ) : ℂ) * ((rn n ^ ((α - 1) / α) : ℝ) : ℂ)) ∂P
  have hI₁_lim : Tendsto I₁ atTop (𝓝 1) := by
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω : ℤ → ℝ ↦ Complex.exp (Complex.I * (t : ℂ) *
        (f (ξ 0 ω / rn n) : ℂ) * ((rn n ^ ((α - 1) / α) : ℝ) : ℂ))) P := fun n ↦
      (Complex.continuous_exp.comp (by fun_prop : Continuous fun u : ℝ ↦
        Complex.I * (t : ℂ) * (f (u / rn n) : ℂ) *
          ((rn n ^ ((α - 1) / α) : ℝ) : ℂ))).aestronglyMeasurable.comp_aemeasurable
        (measurable_pi_apply 0).aemeasurable
    have hbnd : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖Complex.exp (Complex.I * (t : ℂ) *
        (f (ξ 0 ω / rn n) : ℂ) * ((rn n ^ ((α - 1) / α) : ℝ) : ℂ))‖ ≤ (1 : ℝ) := fun n ↦
      Filter.Eventually.of_forall fun ω ↦ by
        rw [show Complex.I * (t : ℂ) * (f (ξ 0 ω / rn n) : ℂ) * ((rn n ^ ((α - 1) / α) : ℝ) : ℂ) =
          ((t * f (ξ 0 ω / rn n) * rn n ^ ((α - 1) / α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    have hpt : ∀ ω : ℤ → ℝ, Tendsto (fun n : ℕ ↦ Complex.exp (Complex.I * (t : ℂ) *
        (f (ξ 0 ω / rn n) : ℂ) * ((rn n ^ ((α - 1) / α) : ℝ) : ℂ))) atTop (𝓝 1) := fun ω ↦ by
      suffices harg : Tendsto (fun n : ℕ ↦ f (ξ 0 ω / rn n) * rn n ^ ((α - 1) / α)) atTop (𝓝 0) by
        have hmul : Tendsto (fun n : ℕ ↦ t * (f (ξ 0 ω / rn n) * rn n ^ ((α - 1) / α)))
            atTop (𝓝 0) := by simpa using harg.const_mul t
        have hmulI : Tendsto (fun n : ℕ ↦ Complex.I *
            ((t * (f (ξ 0 ω / rn n) * rn n ^ ((α - 1) / α)) : ℝ) : ℂ)) atTop (𝓝 0) := by
          simpa using ((Complex.continuous_ofReal.tendsto 0).comp hmul).const_mul Complex.I
        have hc := (Complex.continuous_exp.tendsto 0).comp hmulI
        rw [Complex.exp_zero] at hc
        exact hc.congr fun _ ↦ by dsimp only [Function.comp_apply]; congr 1; push_cast; ring
      by_cases hω0 : ξ 0 ω = 0
      · simp [hω0, hf0]
      · have h43 : Tendsto (fun n : ℕ ↦ (SchwartzMap.seminorm ℝ 1 0 f / |ξ 0 ω|) *
            rn n ^ (4 / 3 : ℝ)) atTop (𝓝 0) := by
          have hpow : Tendsto (fun n : ℕ ↦ rn n ^ (4 / 3 : ℝ)) atTop (𝓝 0) := by
            have hcont := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).tendsto 0
            simpa [Function.comp_def, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)] using
              hcont.comp hrn_lim
          simpa using hpow.const_mul (SchwartzMap.seminorm ℝ 1 0 f / |ξ 0 ω|)
        refine squeeze_zero_norm (fun n ↦ ?_) h43
        have h1 := SchwartzMap.le_seminorm' ℝ 1 0 f (ξ 0 ω / rn n)
        rw [pow_one, iteratedDeriv_zero, abs_div, abs_of_pos (hrn_pos n), Real.norm_eq_abs,
          div_mul_eq_mul_div, div_le_iff₀ (hrn_pos n)] at h1
        have hf_le : |f (ξ 0 ω / rn n)| ≤ SchwartzMap.seminorm ℝ 1 0 f * rn n / |ξ 0 ω| :=
          (le_div_iff₀ (abs_pos.mpr hω0)).mpr (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hrn_pos n) _),
          show (α - 1) / α = 1 / 3 by norm_num [α]]
        exact (mul_le_mul_of_nonneg_right hf_le (by positivity)).trans_eq (by
          rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (hrn_pos n),
            Real.rpow_one]; ring)
    simpa [I₁] using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas
      (integrable_const 1) hbnd (Filter.Eventually.of_forall hpt)
  have hI₂_lim : Tendsto I₂ atTop (𝓝 0) := by
    have hI₂_eq : ∀ n : ℕ, I₂ n = Complex.exp (-(((n + 2 : ℕ) : ℝ) : ℂ)) := fun n ↦ by
      let kn : ℝ := rn n ^ (-(2 / 3 : ℝ))
      have hrewrite : I₂ n = perturbationCharFun1D (ξ 0) P kn := by
        rw [perturbationCharFun1D_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [hf0, hdf0, zero_add]
        have hr_pow : (rn n)⁻¹ * rn n ^ ((α - 1) / α) = kn := by
          rw [show (α - 1) / α = 1 / 3 by norm_num [α], ← Real.rpow_neg_one (rn n),
            ← Real.rpow_add (hrn_pos n)]; dsimp [kn]; congr 1; norm_num
        dsimp [t]
        have hreal : -Real.pi * (-2 * (ξ 0 ω / rn n)) * rn n ^ ((α - 1) / α) =
            2 * Real.pi * (kn * ξ 0 ω) := by
          rw [div_eq_mul_inv, show -Real.pi * (-2 * (ξ 0 ω * (rn n)⁻¹)) * rn n ^ ((α - 1) / α) =
            2 * Real.pi * (((rn n)⁻¹ * rn n ^ ((α - 1) / α)) * ξ 0 ω) by ring, hr_pow]
        congr 1; calc Complex.I * (-Real.pi : ℝ) * ((-2 * (ξ 0 ω / rn n) : ℝ) : ℂ) *
              ((rn n ^ ((α - 1) / α) : ℝ) : ℂ)
            = Complex.I * ((-Real.pi * (-2 * (ξ 0 ω / rn n)) *
                rn n ^ ((α - 1) / α) : ℝ) : ℂ) := by push_cast; ring
          _ = 2 * Real.pi * Complex.I * ((kn : ℂ) * (ξ 0 ω : ℂ)) := by rw [hreal]; push_cast; ring
      rw [hrewrite, hchar_eq, perturbationCharFun1D_id_paperStableMeasure (by norm_num) 1 kn]
      have hkn_pow : |kn| ^ (3 / 2 : ℝ) = ((n + 2 : ℕ) : ℝ) := by
        rw [abs_of_pos (Real.rpow_pos_of_pos (hrn_pos n) _)]
        dsimp [kn, rn]
        rw [← Real.rpow_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
          show -(2 / 3 : ℝ) * (3 / 2) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
      rw [NNReal.coe_one, one_mul, hkn_pow]
    rw [show I₂ = fun n : ℕ ↦ Complex.exp (-(((n + 2 : ℕ) : ℝ) : ℂ)) from funext hI₂_eq]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))).congr fun _ ↦ by
      dsimp only [Function.comp_apply]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  have hdiff_lim : Tendsto (fun n : ℕ ↦ ‖I₁ n - I₂ n‖) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_norm.tendsto (1 - 0 : ℂ)).comp (hI₁_lim.sub hI₂_lim)
  have hle_n : ∀ n : ℕ, ‖I₁ n - I₂ n‖ ≤ C * rn n := fun n ↦ by
    have h := hC (rn n) (hrn_pos n)
    rw [htrunc n, Finset.prod_singleton, Finset.prod_singleton] at h
    simp only [Int.cast_zero, zero_add, zero_div] at h
    rwa [← Real.rpow_sub (hrn_pos n),
      show γ + (α - 1) / α - (1 + 1 / p) = 1 by norm_num [γ, α, p], Real.rpow_one] at h
  linarith [le_of_tendsto_of_tendsto hdiff_lim (by simpa using hrn_lim.const_mul C)
    (Filter.Eventually.of_forall hle_n)]

/-! ### 4. Exterior Lattice Tail Bound and Parameter Selection -/

/-- Moment-hypothesis form of the $L^1(\mathbb{P})$ remainder bound on $|x| > r^\gamma$ for
$r^\gamma > 2$. -/
theorem lemma_al_sup_1remainder_term_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ}
    (hξ : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    (α : ℝ) {γ β : ℝ} (hγ : 1 < γ) (hβ : 1 < β) (f : 𝓢(ℝ, ℝ))
    (hint : Integrable (fun ω ↦ |ξ 0 ω| ^ β) P) :
    ∃ C ≥ 0, ∀ r : ℝ, 0 < r → 2 < r ^ γ →
      r ^ ((α - 1) / α) *
        (∫ ω, |∑' x : ℤ, if x ∈ truncLattice1D (r ^ γ) then 0
          else f (((x : ℝ) + ξ x ω) / r)| ∂P) ≤
        C * (r ^ ((α - 1) / α) / r ^ (γ * (β - 1))) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ; have hβ_pos : 0 < β := zero_lt_one.trans hβ
  let k : ℕ := max 2 ⌈γ * β / (γ - 1)⌉₊
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < max 2 ⌈γ * β / (γ - 1)⌉₊)
  have hk_bound : γ * β / (γ - 1) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let S_k := SchwartzMap.seminorm ℝ k 0 f; let M₀ := SchwartzMap.seminorm ℝ 0 0 f
  have hSk_nn : 0 ≤ S_k := apply_nonneg _ f; have hM₀_nn : 0 ≤ M₀ := apply_nonneg _ f
  have hm_nn : 0 ≤ ∫ ω, |ξ 0 ω| ^ β ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β
  let C : ℝ := S_k * 2 ^ k * (2 ^ (k : ℝ) / ((k : ℝ) - 1)) +
    M₀ * 2 ^ β * (∫ ω, |ξ 0 ω| ^ β ∂P) * (2 ^ β / (β - 1))
  have hk1_pos : 0 < (k : ℝ) - 1 := sub_pos.mpr hk_gt1; have hβ1_pos : 0 < β - 1 := sub_pos.mpr hβ
  have hC_nn : 0 ≤ C := add_nonneg
    (mul_nonneg (by positivity) (div_nonneg (by positivity) hk1_pos.le))
    (mul_nonneg (mul_nonneg (by positivity) hm_nn) (div_nonneg (by positivity) hβ1_pos.le))
  refine ⟨C, hC_nn, fun r hr hrγ ↦ ?_⟩
  have hr_gt1 : 1 < r := by
    by_contra! hr1
    exact not_le_of_gt hrγ ((Real.rpow_le_one hr.le hr1 hγ_pos.le).trans (by norm_num))
  let g : ℤ → Ω → ℝ := fun x ω ↦
    if x ∈ truncLattice1D (r ^ γ) then 0 else f (((x : ℝ) + ξ x ω) / r)
  have hg_int : ∀ x : ℤ, Integrable (g x) P := fun x ↦ by
    by_cases hx : x ∈ truncLattice1D (r ^ γ)
    · simp only [g, hx, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [g, hx, ↓reduceIte]
      exact Integrable.of_bound ((f.continuous.comp (by fun_prop : Continuous fun u : ℝ ↦
        ((x : ℝ) + u) / r)).aestronglyMeasurable.comp_aemeasurable (hξ x).aemeasurable_fst) M₀
        (Filter.Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f (((x : ℝ) + ξ x ω) / r))
  have hg_term : ∀ x : ℤ, x ∉ truncLattice1D (r ^ γ) →
      (∫ ω, |g x ω| ∂P) ≤ (S_k * 2 ^ k * r ^ k) * (1 / |(x : ℝ)| ^ (k : ℝ)) +
        (M₀ * 2 ^ β * ∫ ω, |ξ 0 ω| ^ β ∂P) * (1 / |(x : ℝ)| ^ β) := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h0 ↦ hx (by simp [h0, (zero_lt_two.trans hrγ).le])
    have hid_β : IdentDistrib (fun ω ↦ |ξ x ω| ^ β) (fun ω ↦ |ξ 0 ω| ^ β) P P :=
      (hξ x).comp (continuous_abs.rpow_const fun _ ↦ Or.inr hβ_pos.le).measurable
    have hint_x := hid_β.integrable_iff.mpr hint
    let c1 : ℝ := (S_k * 2 ^ k * r ^ k) * (1 / |(x : ℝ)| ^ (k : ℝ))
    let c2 : ℝ := 1 / |(x : ℝ)| ^ β
    have hint_rhs : Integrable (fun ω ↦ c1 + M₀ * 2 ^ β * |ξ x ω| ^ β * c2) P :=
      (integrable_const c1).add ((hint_x.const_mul (M₀ * 2 ^ β)).mul_const c2)
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hint_rhs (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq ?_
    · simp only [g, hx, ↓reduceIte]
      simpa [c1, c2, abs_of_pos hr] using
        abs_schwartz_shifted_div_le f hr.ne' hx0 (ξ x ω) k hβ_pos
    · rw [integral_add (integrable_const c1) ((hint_x.const_mul _).mul_const c2), integral_const,
        probReal_univ, one_smul, integral_mul_const, integral_const_mul, hid_β.integral_eq]
  have hs1 := summable_tail_one_div_int_abs_rpow (r ^ γ) hk_gt1
  have hs2 := summable_tail_one_div_int_abs_rpow (r ^ γ) hβ
  let maj : ℤ → ℝ := fun x ↦ (S_k * 2 ^ k * r ^ k) *
      (if x ∈ truncLattice1D (r ^ γ) then 0 else 1 / |(x : ℝ)| ^ (k : ℝ)) +
    (M₀ * 2 ^ β * ∫ ω, |ξ 0 ω| ^ β ∂P) *
      (if x ∈ truncLattice1D (r ^ γ) then 0 else 1 / |(x : ℝ)| ^ β)
  have hmaj_sum : Summable maj := (hs1.mul_left _).add (hs2.mul_left _)
  have hg_le_maj : ∀ x : ℤ, (∫ ω, |g x ω| ∂P) ≤ maj x := fun x ↦ by
    by_cases hx : x ∈ truncLattice1D (r ^ γ)
    · simp only [g, maj, hx, ↓reduceIte, abs_zero, integral_zero, mul_zero, add_zero, le_rfl]
    · simp only [maj, hx, ↓reduceIte]; exact hg_term x hx
  have hg_sum : Summable (fun x : ℤ ↦ ∫ ω, |g x ω| ∂P) :=
    hmaj_sum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hg_le_maj
  have htsum_bound : (∫ ω, |∑' x : ℤ, g x ω| ∂P) ≤ C / r ^ (γ * (β - 1)) := by
    have hle := ((summable_ae_and_integral_abs_tsum_le hg_int hg_sum).2.2).trans
      (hg_sum.tsum_le_tsum hg_le_maj hmaj_sum)
    rw [(hs1.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left] at hle
    have hle2 := hle.trans (add_le_add
      (mul_le_mul_of_nonneg_left (tsum_int_tail_rpow_le hrγ hk_gt1) (by positivity))
      (mul_le_mul_of_nonneg_left (tsum_int_tail_rpow_le hrγ hβ) (by positivity)))
    have hexp_k : r ^ k * (r ^ γ) ^ (1 - (k : ℝ)) ≤ (r ^ (γ * (β - 1)))⁻¹ := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr.le, ← Real.rpow_add hr,
        ← Real.rpow_neg hr.le]
      exact Real.rpow_le_rpow_of_exponent_le hr_gt1.le
        (by nlinarith [(div_le_iff₀ (sub_pos.mpr hγ)).mp hk_bound])
    have hexp_β : (r ^ γ) ^ (1 - β) = (r ^ (γ * (β - 1)))⁻¹ := by
      rw [← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]; congr 1; ring
    refine hle2.trans ?_; rw [hexp_β, div_eq_mul_inv]
    calc (S_k * 2 ^ k * r ^ k) * ((2 ^ (k : ℝ) / ((k : ℝ) - 1)) * (r ^ γ) ^ (1 - (k : ℝ))) +
            (M₀ * 2 ^ β * ∫ ω, |ξ 0 ω| ^ β ∂P) * ((2 ^ β / (β - 1)) * (r ^ (γ * (β - 1)))⁻¹)
        = (S_k * 2 ^ k * (2 ^ (k : ℝ) / ((k : ℝ) - 1))) * (r ^ k * (r ^ γ) ^ (1 - (k : ℝ))) +
            (M₀ * 2 ^ β * (∫ ω, |ξ 0 ω| ^ β ∂P) * (2 ^ β / (β - 1))) *
              (r ^ (γ * (β - 1)))⁻¹ := by ring
      _ ≤ C * (r ^ (γ * (β - 1)))⁻¹ := by
          dsimp [C]; rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hexp_k (by positivity)) le_rfl
  exact (mul_le_mul_of_nonneg_left htsum_bound (Real.rpow_nonneg hr.le _)).trans_eq (by ring)

/-- $L^1(\mathbb{P})$ remainder bound on $|x| > r^\gamma$ for $r^\gamma > 2$ under
`HasCharFun1DAsymptotic`. -/
theorem lemma_al_sup_1remainder_term {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ}
    (hξ : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {α c γ β : ℝ} (hc : 0 < c) (hγ : 1 < γ) (hβ : 1 < β) (hβα : β < α)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) α c)
    (f : 𝓢(ℝ, ℝ)) :
    ∃ C ≥ 0, ∀ r : ℝ, 0 < r → 2 < r ^ γ →
      r ^ ((α - 1) / α) *
        (∫ ω, |∑' x : ℤ, if x ∈ truncLattice1D (r ^ γ) then 0
          else f (((x : ℝ) + ξ x ω) / r)| ∂P) ≤
        C * (r ^ ((α - 1) / α) / r ^ (γ * (β - 1))) :=
  lemma_al_sup_1remainder_term_of_integrable hξ α hγ hβ f
    (hφ.integrable_abs_rpow (hξ 0).aemeasurable_fst hc (zero_le_one.trans hβ.le) hβα)

/-- Parameter selection $(\gamma, p, \beta)$ simultaneously killing the truncated Taylor remainder
and the exterior lattice tail for every $\alpha > 1$. -/
theorem lemma_numero {α : ℝ} (hα : 1 < α) :
    ∃ γ > 1, ∃ p > 1, ∃ β > 1,
      1 + 1 / p < α ∧ γ + (α - 1) / α < 1 + 1 / p ∧ 1 < β ∧ β < α ∧
      (α - 1) / α < γ * (β - 1) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα; have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hdiv_lt_min : (α - 1) / α < min 1 (α - 1) :=
    lt_min ((div_lt_one hα_pos).mpr (by linarith)) (div_lt_self hα1_pos hα)
  let δ : ℝ := ((α - 1) / α + min 1 (α - 1)) / 2
  have hdiv_lt_δ : (α - 1) / α < δ := by dsimp [δ]; linarith
  have hδ_lt_min : δ < min 1 (α - 1) := by dsimp [δ]; linarith
  have hδ_pos : 0 < δ := (div_pos hα1_pos hα_pos).trans hdiv_lt_δ
  let p : ℝ := 1 / δ
  have hp_gt1 : 1 < p := one_lt_one_div hδ_pos (hδ_lt_min.trans_le (min_le_left _ _))
  have hp_inv : 1 / p = δ := one_div_one_div δ
  let γ : ℝ := (1 + (1 + δ - (α - 1) / α)) / 2
  have hγ_gt1 : 1 < γ := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
  have hβ_low_lt : 1 + (α - 1) / (α * γ) < α := by
    linarith [div_lt_self hα1_pos (show 1 < α * γ by nlinarith)]
  let β : ℝ := (1 + (α - 1) / (α * γ) + α) / 2
  have hβ_gt_low : 1 + (α - 1) / (α * γ) < β := by dsimp [β]; linarith
  have hβ_gt1 : 1 < β := by linarith [div_pos hα1_pos (mul_pos hα_pos hγ_pos)]
  have hγβ : (α - 1) / α < γ * (β - 1) := by
    have h2 := mul_lt_mul_of_pos_left (show (α - 1) / (α * γ) < β - 1 by linarith) hγ_pos
    rwa [show γ * ((α - 1) / (α * γ)) = (α - 1) / α by field_simp [hα_pos.ne', hγ_pos.ne']] at h2
  exact ⟨γ, hγ_gt1, p, hp_gt1, β, hβ_gt1,
    by rw [hp_inv]; linarith [hδ_lt_min.trans_le (min_le_right _ _)],
    by rw [hp_inv]; dsimp [γ]; linarith, hβ_gt1, by dsimp [β]; linarith, hγβ⟩

end Papers.arxiv_2503_02627
