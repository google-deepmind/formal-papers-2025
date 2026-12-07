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

public import Papers.arxiv_2503_02627.PoissonSummation

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Iterated Fourier-Convolution Expansions and Collapse Identities

This module formalizes the general-dimension iterated Fourier-convolution reduction lemmas,
dilation scaling, multilinear $\psi = 1 + (\psi - 1)$ subset expansions, Young's $L^1$ and
$L^\infty$–$L^1$ bounds, permutation invariance, and singleton/pair collapse identities used
across the bounded-variance and heavy-tailed cumulant analyses in Section 3.2 and Section 4.1 of
Gabriel Mastrilli, *Asymptotic
fluctuations of smooth linear statistics of independently perturbed lattices*, `arXiv:2503.02627v1`.

## Main declarations

- `Papers.arxiv_2503_02627.mulSchwartz`, `Papers.arxiv_2503_02627.prodSchwartz`,
  `Papers.arxiv_2503_02627.iteratedConv_dilate_zero`:
  pointwise Schwartz products and dilation rescaling of $n$-fold Fourier convolutions at $0$ in
  arbitrary dimension $d$.
- `Papers.arxiv_2503_02627.iteratedConv_conj_fourierPaperReal_eq`,
  `Papers.arxiv_2503_02627.conj_fourierPaperReal_mul_schwartz`,
  `Papers.arxiv_2503_02627.iteratedConv_schwartz_zero`:
  identification of $n$-fold convolutions of conjugate Fourier transforms of Schwartz functions
  with the conjugate Fourier transform of their pointwise product, and evaluation at $0$.
- `Papers.arxiv_2503_02627.iteratedConv_mul_sub_one_expand`,
  `Papers.arxiv_2503_02627.iteratedConv_schwartz_mul_sub_one_expand`:
  multilinear subset expansion over nonempty $S \subseteq \{0, \dots, n - 1\}$ via
  $\psi(y) = 1 + (\psi(y) - 1)$.
- `Papers.arxiv_2503_02627.integral_norm_iteratedConv_le`,
  `Papers.arxiv_2503_02627.norm_iteratedConv_le_sup_mul_prod_integral`,
  `Papers.arxiv_2503_02627.iteratedConv_perm`,
  `Papers.arxiv_2503_02627.iteratedConv_singleton_schwartz_zero`,
  `Papers.arxiv_2503_02627.iteratedConv_pair_two_zero`,
  `Papers.arxiv_2503_02627.iteratedConv_pair_schwartz_zero_of_three_le`:
  Young's $L^1$ and $L^\infty$–$L^1$ bounds, permutation invariance of `iteratedConv`, and
  singleton/pair collapse formulas.

## Source correspondence

- `main.tex`:
  - Section 3.2.1, Section 4.1: `iteratedConv_dilate_zero`,
    `iteratedConv_conj_fourierPaperReal_eq`, `iteratedConv_schwartz_zero`,
    `iteratedConv_mul_sub_one_expand`, `iteratedConv_schwartz_mul_sub_one_expand`,
    `integral_norm_iteratedConv_le`, `norm_iteratedConv_le_sup_mul_prod_integral`,
    `iteratedConv_perm`, `iteratedConv_singleton_schwartz_zero`,
    `iteratedConv_pair_two_zero`, `iteratedConv_pair_schwartz_zero_of_three_le`.
-/

public section

namespace Papers.arxiv_2503_02627

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Convolution ENNReal FourierTransform NNReal Real RealInnerProductSpace
open scoped SchwartzMap Topology

/-! ### 1. Schwartz Products, Fourier Regularity, and Dilation Scaling -/

/-- Pointwise product of two real-valued Schwartz functions as a Schwartz function. -/
noncomputable def mulSchwartz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : 𝓢(V, ℝ)) : 𝓢(V, ℝ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g

@[simp]
theorem mulSchwartz_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : 𝓢(V, ℝ)) (x : V) :
    mulSchwartz f g x = f x * g x := by rfl

/-- Pointwise product $\prod_{i=0}^{n-1} h_i$ ($n \ge 1$) of real-valued Schwartz functions as a
Schwartz function. -/
noncomputable def prodSchwartz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    {n : ℕ} → (hn : 1 ≤ n) → (Fin n → 𝓢(V, ℝ)) → 𝓢(V, ℝ)
  | 0, hn, _ => absurd hn (by omega)
  | 1, _, h => h 0
  | n + 2, _, h =>
      mulSchwartz (prodSchwartz (by omega : 1 ≤ n + 1) (Fin.init h)) (h (Fin.last (n + 1)))

@[simp]
theorem prodSchwartz_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ {n : ℕ} (hn : 1 ≤ n) (h : Fin n → 𝓢(V, ℝ)) (x : V),
      prodSchwartz hn h x = ∏ i : Fin n, h i x
  | 0, hn, _, _ => absurd hn (by omega)
  | 1, _, h, x => by simp [prodSchwartz]
  | n + 2, _, h, x => by
      simp [prodSchwartz, prodSchwartz_apply (by omega : 1 ≤ n + 1) (Fin.init h) x,
        Fin.prod_univ_castSucc, Fin.init]

@[simp]
theorem powSchwartz_dilateSchwartz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) (k : ℕ) (hk : 1 ≤ k) {r : ℝ} (hr : r ≠ 0) :
    powSchwartz (dilateSchwartz f hr) k hk = dilateSchwartz (powSchwartz f k hk) hr := by
  ext x; simp

private noncomputable def conjFourierSchwartz {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.fourierTransformCLM ℂ (toComplexSchwartz h)

private theorem conjFourierSchwartz_apply {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    conjFourierSchwartz h y = starRingEnd ℂ (fourierPaperReal h y) := by
  change (SchwartzMap.fourierTransformCLM ℂ (toComplexSchwartz h)) y = _
  rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, conj_fourierPaperReal]
  have hcoe : (toComplexSchwartz h : EuclideanSpace ℝ (Fin d) → ℂ) = fun x ↦ (h x : ℂ) := by
    ext x; simp
  rw [hcoe]

theorem continuous_conj_fourierPaperReal_schwartz {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Continuous fun y ↦ starRingEnd ℂ (fourierPaperReal h y) := by
  have heq : (fun y ↦ starRingEnd ℂ (fourierPaperReal h y)) = conjFourierSchwartz h :=
    funext fun y ↦ (conjFourierSchwartz_apply h y).symm
  rw [heq]; exact (conjFourierSchwartz h).continuous

theorem continuous_fourierPaperReal_schwartz {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Continuous (fourierPaperReal h) := by
  have heq : fourierPaperReal h =
      fun y ↦ starRingEnd ℂ (starRingEnd ℂ (fourierPaperReal h y)) :=
    funext fun y ↦ (starRingEnd_self_apply _).symm
  rw [heq]; exact continuous_conj.comp (continuous_conj_fourierPaperReal_schwartz h)

theorem integrable_pow_mul_norm_fourierPaperReal_schwartz {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (k : ℕ) :
    Integrable (fun y ↦ ‖y‖ ^ k * ‖fourierPaperReal h y‖) volume := by
  refine (SchwartzMap.integrable_pow_mul (conjFourierSchwartz h) k (μ := volume)).congr
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [conjFourierSchwartz_apply, RCLike.norm_conj]

theorem integrable_conj_fourierPaperReal_schwartz {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun y ↦ starRingEnd ℂ (fourierPaperReal h y)) volume := by
  have hint := integrable_pow_mul_norm_fourierPaperReal_schwartz h 0
  simp only [pow_zero, one_mul] at hint
  exact hint.mono' (continuous_conj_fourierPaperReal_schwartz h).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by rw [RCLike.norm_conj])

theorem integrable_fourierPaperReal_schwartz {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fourierPaperReal h) volume := by
  have hint := integrable_pow_mul_norm_fourierPaperReal_schwartz h 0
  simp only [pow_zero, one_mul] at hint
  exact hint.mono' (continuous_fourierPaperReal_schwartz h).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ le_rfl)

theorem exists_pow_mul_norm_fourierPaperReal_schwartz_le {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (k : ℕ) :
    ∃ M ≥ 0, ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ k * ‖fourierPaperReal h y‖ ≤ M := by
  refine ⟨SchwartzMap.seminorm ℂ k 0 (conjFourierSchwartz h),
    apply_nonneg (SchwartzMap.seminorm ℂ k 0) _, fun y ↦ ?_⟩
  have hle := SchwartzMap.le_seminorm ℂ k 0 (conjFourierSchwartz h) y
  rwa [norm_iteratedFDeriv_zero, conjFourierSchwartz_apply, RCLike.norm_conj] at hle

theorem bddAbove_norm_fourierPaperReal_schwartz {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    BddAbove (range fun y ↦ ‖fourierPaperReal h y‖) := by
  rcases exists_pow_mul_norm_fourierPaperReal_schwartz_le h 0 with ⟨M, _, hM⟩
  exact ⟨M, by rintro _ ⟨y, rfl⟩; simpa using hM y⟩

theorem bddAbove_norm_conj_fourierPaperReal_schwartz {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    BddAbove (range fun y ↦ ‖starRingEnd ℂ (fourierPaperReal h y)‖) := by
  simp_rw [RCLike.norm_conj]; exact bddAbove_norm_fourierPaperReal_schwartz h

/-- Dilation formula for `fourierPaperReal`:
$\mathcal{F}[f(\cdot / r)](y) = r^d \mathcal{F}[f](r y)$ for $r > 0$. -/
theorem fourierPaperReal_dilate {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {r : ℝ} (hr : 0 < r) (y : EuclideanSpace ℝ (Fin d)) :
    fourierPaperReal (fun x ↦ f (r⁻¹ • x)) y = (r ^ d : ℂ) * fourierPaperReal f (r • y) := by
  rw [fourierPaperReal_def, fourierPaper_eq_fourierInv]
  have hcov := TauCeti.fourierInv_comp_smul (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)) r⁻¹ y
  rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, abs_inv,
    abs_of_pos (pow_pos hr d), inv_inv, inv_inv] at hcov
  rw [hcov, ← fourierPaper_eq_fourierInv, ← fourierPaperReal_def, Complex.real_smul,
    Complex.ofReal_pow]

@[simp]
theorem fourierPaperReal_dilateSchwartz {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {r : ℝ} (hr : 0 < r) (y : EuclideanSpace ℝ (Fin d)) :
    fourierPaperReal (dilateSchwartz f hr.ne') y = (r ^ d : ℂ) * fourierPaperReal f (r • y) := by
  have heq : (dilateSchwartz f hr.ne' : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ f (r⁻¹ • x) :=
    funext fun x ↦ dilateSchwartz_apply f hr.ne' x
  rw [heq]; exact fourierPaperReal_dilate f hr y

private theorem iteratedConv_const_mul {d : ℕ} :
    ∀ {n : ℕ} (_ : 1 ≤ n) (c : ℂ) (F : Fin n → EuclideanSpace ℝ (Fin d) → ℂ)
      (x : EuclideanSpace ℝ (Fin d)),
      iteratedConv n (fun i y ↦ c * F i y) x = c ^ n * iteratedConv n F x
  | 0, hn, _, _, _ => absurd hn (by omega)
  | 1, _, c, F, x => by simp [iteratedConv_one]
  | n + 2, _, c, F, x => by
      have hfun := congrFun (iteratedConv_succ_succ (n := n)
        (fun i (y : EuclideanSpace ℝ (Fin d)) ↦ c * F i y)) x
      have hfun' := congrFun (iteratedConv_succ_succ (n := n) F) x
      rw [hfun, hfun', MeasureTheory.convolution_mul, MeasureTheory.convolution_mul]
      have hinit : Fin.init (fun i (y : EuclideanSpace ℝ (Fin d)) ↦ c * F i y) =
          fun j y ↦ c * Fin.init F j y := rfl
      rw [hinit]
      simp_rw [iteratedConv_const_mul (by omega : 1 ≤ n + 1) c (Fin.init F)]
      have hpull : (∫ t, c * F (Fin.last (n + 1)) t *
            (c ^ (n + 1) * iteratedConv (n + 1) (Fin.init F) (x - t))) =
          (c * c ^ (n + 1)) *
            ∫ t, F (Fin.last (n + 1)) t * iteratedConv (n + 1) (Fin.init F) (x - t) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      rw [hpull, pow_succ' c (n + 1)]

private theorem iteratedConv_comp_smul {d : ℕ} :
    ∀ {n : ℕ} (_ : 1 ≤ n) {r : ℝ} (_ : 0 < r) (F : Fin n → EuclideanSpace ℝ (Fin d) → ℂ)
      (x : EuclideanSpace ℝ (Fin d)),
      iteratedConv n (fun i y ↦ F i (r • y)) x =
        (((r ^ d : ℝ)⁻¹ : ℂ) ^ (n - 1)) * iteratedConv n F (r • x)
  | 0, hn, _, _, _, _ => absurd hn (by omega)
  | 1, _, _, _, F, x => by simp [iteratedConv_one]
  | n + 2, _, r, hr, F, x => by
      have hfun := congrFun (iteratedConv_succ_succ (n := n)
        (fun i (y : EuclideanSpace ℝ (Fin d)) ↦ F i (r • y))) x
      have hfun' := congrFun (iteratedConv_succ_succ (n := n) F) (r • x)
      rw [hfun, hfun', MeasureTheory.convolution_mul, MeasureTheory.convolution_mul]
      have hinit : Fin.init (fun i (y : EuclideanSpace ℝ (Fin d)) ↦ F i (r • y)) =
          fun j y ↦ Fin.init F j (r • y) := rfl
      rw [hinit]
      simp_rw [iteratedConv_comp_smul (by omega : 1 ≤ n + 1) hr (Fin.init F), smul_sub]
      set a : ℂ := ((r ^ d : ℝ)⁻¹ : ℂ)
      have hpull : (∫ t, F (Fin.last (n + 1)) (r • t) *
            (a ^ (n + 1 - 1) * iteratedConv (n + 1) (Fin.init F) (r • x - r • t))) =
          a ^ n * ∫ t, F (Fin.last (n + 1)) (r • t) *
            iteratedConv (n + 1) (Fin.init F) (r • x - r • t) := by
        rw [Nat.add_sub_cancel, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      rw [hpull]
      have hcov := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (fun u ↦ F (Fin.last (n + 1)) u * iteratedConv (n + 1) (Fin.init F) (r • x - u)) r
      rw [finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_of_pos (pow_pos hr d),
        Complex.real_smul] at hcov
      rw [hcov]
      have hinv_eq : (((r ^ d : ℝ)⁻¹ : ℝ) : ℂ) = a := by
        dsimp only [a]; rw [Complex.ofReal_inv]
      have hexp : n + 2 - 1 = n + 1 := by omega
      rw [hinv_eq, hexp, pow_succ a n]
      ring

/-- Dilation rescaling of $n$-fold Fourier convolutions at an arbitrary point $x \in \mathbb{R}^d$
for $n \ge 1$ and $r > 0$. -/
theorem iteratedConv_dilate_apply {d n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (h : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedConv n
        (fun i y ↦ starRingEnd ℂ (fourierPaperReal (dilateSchwartz (h i) hr.ne') y) * φ y) x =
      (r ^ d : ℂ) *
        iteratedConv n (fun i y ↦ starRingEnd ℂ (fourierPaperReal (h i) y) * φ (r⁻¹ • y))
          (r • x) := by
  have hfun : (fun i (y : EuclideanSpace ℝ (Fin d)) ↦
      starRingEnd ℂ (fourierPaperReal (dilateSchwartz (h i) hr.ne') y) * φ y) =
      fun i y ↦ (r ^ d : ℂ) *
        (starRingEnd ℂ (fourierPaperReal (h i) (r • y)) * φ (r⁻¹ • (r • y))) := by
    ext i y
    rw [fourierPaperReal_dilateSchwartz (h i) hr y, map_mul, map_pow, Complex.conj_ofReal,
      inv_smul_smul₀ hr.ne', mul_assoc]
  rw [hfun, iteratedConv_const_mul hn (r ^ d : ℂ),
    iteratedConv_comp_smul hn hr
      (fun i y ↦ starRingEnd ℂ (fourierPaperReal (h i) y) * φ (r⁻¹ • y))]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hpow : ((r ^ d : ℂ) ^ (m + 1)) * (((r ^ d : ℝ)⁻¹ : ℂ) ^ m) = (r ^ d : ℂ) := by
    have hrd : (r ^ d : ℂ) ≠ 0 := pow_ne_zero d (Complex.ofReal_ne_zero.mpr hr.ne')
    rw [Complex.ofReal_pow, pow_succ (r ^ d : ℂ) m,
      mul_comm ((r ^ d : ℂ) ^ m) (r ^ d : ℂ), mul_assoc, ← mul_pow, mul_inv_cancel₀ hrd,
      one_pow, mul_one]
  rw [← mul_assoc, hpow]

/-- Dilation rescaling of $n$-fold Fourier convolutions at $0$ for $n \ge 1$ and $r > 0$:
$$\circledast_{i=1}^n \{\overline{\mathcal{F}[h_{i,r}]} \varphi\}(0) =
  r^d \circledast_{i=1}^n \{\overline{\mathcal{F}[h_i]} \varphi(\cdot / r)\}(0).$$ -/
theorem iteratedConv_dilate_zero {d n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (h : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (φ : EuclideanSpace ℝ (Fin d) → ℂ) :
    iteratedConv n
        (fun i y ↦ starRingEnd ℂ (fourierPaperReal (dilateSchwartz (h i) hr.ne') y) * φ y) 0 =
      (r ^ d : ℂ) *
        iteratedConv n (fun i y ↦ starRingEnd ℂ (fourierPaperReal (h i) y) * φ (r⁻¹ • y)) 0 := by
  simpa using iteratedConv_dilate_apply hn hr h φ 0

/-! ### 2. Iterated Fourier Convolution of Smooth Localized and Schwartz Products -/

/-- For smooth localized real functions $f_0, \dots, f_{n-1}$ ($n \ge 1$), the $n$-fold
convolution of $\overline{\mathcal{F}[f_i]}$ equals $\overline{\mathcal{F}[\prod_i f_i]}$. -/
theorem iteratedConv_conj_fourierPaperReal_of_isSmoothLocalized {d n : ℕ} (hn : 1 ≤ n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, IsSmoothLocalized (f i))
    (y : EuclideanSpace ℝ (Fin d)) :
    iteratedConv n (fun i z ↦ starRingEnd ℂ (fourierPaperReal (f i) z)) y =
      starRingEnd ℂ (fourierPaperReal (fun x ↦ ∏ i : Fin n, f i x) y) := by
  let P₀ : Measure Unit := Measure.dirac ()
  let ξ₀ : Unit → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  have hchar : ∀ z : EuclideanSpace ℝ (Fin d), perturbationCharFun ξ₀ P₀ z = 1 := fun z ↦ by
    rw [perturbationCharFun_def]; simp [P₀, ξ₀]
  have hconv := lemma_fourier_convol (P := P₀) (ξ := ξ₀) hn hf aemeasurable_const
  simp_rw [hchar, mul_one] at hconv
  rcases hconv with ⟨hs_cont, hs_int, hs_fourier, _⟩
  let s : EuclideanSpace ℝ (Fin d) → ℂ :=
    iteratedConv n (fun i z ↦ starRingEnd ℂ (fourierPaperReal (f i) z))
  let G : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ((∏ i : Fin n, f i x : ℝ) : ℂ)
  have hinv_s : 𝓕⁻ s = G := by
    ext x; rw [← fourierPaper_eq_fourierInv, hs_fourier x]; simp [P₀, ξ₀, G, Complex.ofReal_prod]
  have hG_int : Integrable G volume := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    choose M_raw hM_raw using fun i : Fin (m + 1) ↦ ((isSmoothLocalized_iff.mp (hf i)).2.1 0).1
    let M : Fin (m + 1) → ℝ := fun i ↦ max (M_raw i) 0
    have hMi : ∀ i x, |f i x| ≤ M i := fun i x ↦ by
      rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact (hM_raw i x).trans (le_max_left _ _)
    have hf0_int : Integrable (fun x ↦ ‖f 0 x‖) volume := by
      simpa [norm_iteratedFDeriv_zero] using ((isSmoothLocalized_iff.mp (hf 0)).2.1 0).2
    have hG_cont : Continuous G := Complex.continuous_ofReal.comp
      (continuous_finsetProd Finset.univ fun i _ ↦ (isSmoothLocalized_iff.mp (hf i)).1.continuous)
    refine (hf0_int.mul_const (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), M i)).mono'
      hG_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp only [G]
    rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hMi i x) (abs_nonneg _)
  have hFs : 𝓕 s = fun x ↦ G (-x) := by
    ext x
    have h := Real.fourierInv_eq_fourier_neg s (-x)
    rw [neg_neg, hinv_s] at h; exact h.symm
  have hs_eq : s = 𝓕 G := by
    rw [← hinv_s, hs_cont.fourier_fourierInv_eq hs_int (hFs ▸ hG_int.comp_neg)]
  rw [conj_fourierPaperReal]; exact congrFun hs_eq y

/-- For Schwartz functions $h_0, \dots, h_{n-1} \in \mathcal{S}(\mathbb{R}^d)$ ($n \ge 1$), the
$n$-fold convolution of $\overline{\mathcal{F}[h_i]}$ equals
$\overline{\mathcal{F}[\prod_i h_i]}$. -/
theorem iteratedConv_conj_fourierPaperReal_eq {d n : ℕ} (hn : 1 ≤ n)
    (h : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    iteratedConv n (fun i z ↦ starRingEnd ℂ (fourierPaperReal (h i) z)) y =
      starRingEnd ℂ (fourierPaperReal (fun x ↦ ∏ i : Fin n, h i x) y) :=
  iteratedConv_conj_fourierPaperReal_of_isSmoothLocalized hn
    (fun i ↦ isSmoothLocalized_schwartz (h i)) y

/-- Variant of `iteratedConv_conj_fourierPaperReal_eq` written with `prodSchwartz`. -/
theorem iteratedConv_conj_fourierPaperReal_prodSchwartz {d n : ℕ} (hn : 1 ≤ n)
    (h : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    iteratedConv n (fun i z ↦ starRingEnd ℂ (fourierPaperReal (h i) z)) y =
      starRingEnd ℂ (fourierPaperReal (prodSchwartz hn h) y) := by
  have heq : (prodSchwartz hn h : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ ∏ i : Fin n, h i x :=
    funext fun x ↦ prodSchwartz_apply hn h x
  rw [heq]; exact iteratedConv_conj_fourierPaperReal_eq hn h y

/-- Binary convolution of $\overline{\mathcal{F}[h_1]}$ and $\overline{\mathcal{F}[h_2]}$ for
Schwartz functions $h_1, h_2 \in \mathcal{S}(\mathbb{R}^d)$ equals
$\overline{\mathcal{F}[h_1 h_2]}$. -/
theorem conj_fourierPaperReal_mul_schwartz {d : ℕ}
    (h₁ h₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    MeasureTheory.convolution (fun y ↦ starRingEnd ℂ (fourierPaperReal h₁ y))
        (fun y ↦ starRingEnd ℂ (fourierPaperReal h₂ y))
        (ContinuousLinearMap.mul ℂ ℂ) volume =
      fun y ↦ starRingEnd ℂ (fourierPaperReal (mulSchwartz h₁ h₂) y) := by
  ext y
  let h : Fin 2 → 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := ![h₂, h₁]
  have h2 := iteratedConv_conj_fourierPaperReal_eq (by omega : 1 ≤ 2) h y
  rw [iteratedConv_two] at h2
  have hprod :
      (fun x ↦ ∏ i : Fin 2, h i x) = (mulSchwartz h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    ext x; simp [h, Fin.prod_univ_two, mul_comm]
  change (MeasureTheory.convolution (fun y ↦ starRingEnd ℂ (fourierPaperReal (h 1) y))
      (fun y ↦ starRingEnd ℂ (fourierPaperReal (h 0) y))
      (ContinuousLinearMap.mul ℂ ℂ) volume) y = _ at h2
  rw [hprod] at h2; exact h2

/-- Evaluation at $0$ of the $n$-fold convolution of $\overline{\mathcal{F}[h_i]}$ for Schwartz
functions $h_0, \dots, h_{n-1}$ ($n \ge 1$):
$$\circledast_{i=1}^n \{\overline{\mathcal{F}[h_i]}\}(0) =
  \int_{\mathbb{R}^d} \prod_{i=1}^n h_i(x)\,\mathrm{d}x.$$ -/
theorem iteratedConv_schwartz_zero {d n : ℕ} (hn : 1 ≤ n)
    (h : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    iteratedConv n (fun i y ↦ starRingEnd ℂ (fourierPaperReal (h i) y)) 0 =
      ((∫ x : EuclideanSpace ℝ (Fin d), ∏ i : Fin n, h i x : ℝ) : ℂ) := by
  rw [iteratedConv_conj_fourierPaperReal_eq hn h 0, fourierPaperReal_zero,
    integral_complex_ofReal, Complex.conj_ofReal]

/-! ### 3. Multilinear Subset Expansion, Young's Inequality, and Permutation Invariance -/

private lemma exists_bound_of_bddAbove_norm {α E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} (hf : BddAbove (range fun x ↦ ‖f x‖)) :
    ∃ M ≥ 0, ∀ x, ‖f x‖ ≤ M := by
  rcases hf with ⟨B, hB⟩
  exact ⟨max B 0, le_max_right B 0, fun x ↦ (hB ⟨x, rfl⟩).trans (le_max_left B 0)⟩

private lemma convExists_of_integrable_bddAbove {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hg_bdd : BddAbove (range fun y ↦ ‖g y‖)) :
    ConvolutionExists f g (ContinuousLinearMap.mul ℂ ℂ) volume := by
  rcases exists_bound_of_bddAbove_norm hg_bdd with ⟨M, _, hM⟩
  exact ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℂ ℂ) (p := 1) (q := ⊤)
    (memLp_one_iff_integrable.mpr hf)
    (memLp_top_of_bound hg_meas M (Eventually.of_forall hM))

private lemma convExists_realMul_of_integrable_bddAbove {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hg_bdd : BddAbove (range fun y ↦ ‖g y‖)) :
    ConvolutionExists f g (ContinuousLinearMap.mul ℝ ℝ) volume := by
  rcases exists_bound_of_bddAbove_norm hg_bdd with ⟨M, _, hM⟩
  exact ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 1) (q := ⊤)
    (memLp_one_iff_integrable.mpr hf)
    (memLp_top_of_bound hg_meas M (Eventually.of_forall hM))

private lemma integrable_and_bddAbove_iteratedConv {d : ℕ} :
    ∀ {n : ℕ} (_ : 1 ≤ n) {F : Fin n → EuclideanSpace ℝ (Fin d) → ℂ}
      (_ : ∀ i, Integrable (F i) volume)
      (_ : ∀ i, BddAbove (range fun y ↦ ‖F i y‖)),
      Integrable (iteratedConv n F) volume ∧
        BddAbove (range fun y ↦ ‖iteratedConv n F y‖)
  | 0, hn, _, _, _ => absurd hn (by omega)
  | 1, _, _, hF_int, hF_bdd => by rw [iteratedConv_one]; exact ⟨hF_int 0, hF_bdd 0⟩
  | n + 2, _, F, hF_int, hF_bdd => by
      rw [iteratedConv_succ_succ]
      have hinit := integrable_and_bddAbove_iteratedConv (by omega : 1 ≤ n + 1)
        (fun j ↦ hF_int j.castSucc) (fun j ↦ hF_bdd j.castSucc)
      refine ⟨Integrable.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
        (hF_int (Fin.last (n + 1))) hinit.1, ?_⟩
      rcases exists_bound_of_bddAbove_norm (hF_bdd (Fin.last (n + 1))) with ⟨M, _, hM⟩
      refine ⟨M * ∫ t, ‖iteratedConv (n + 1) (Fin.init F) t‖, ?_⟩
      rintro _ ⟨x, rfl⟩; dsimp only; rw [MeasureTheory.convolution_mul]
      have hce := convExists_of_integrable_bddAbove
        (hF_int (Fin.last (n + 1))) hinit.1.aestronglyMeasurable hinit.2 x
      calc ‖∫ t, F (Fin.last (n + 1)) t * iteratedConv (n + 1) (Fin.init F) (x - t)‖
          ≤ ∫ t, ‖F (Fin.last (n + 1)) t * iteratedConv (n + 1) (Fin.init F) (x - t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t, M * ‖iteratedConv (n + 1) (Fin.init F) (x - t)‖ :=
            integral_mono hce.norm ((hinit.1.norm.comp_sub_left x).const_mul M) fun t ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
        _ = M * ∫ t, ‖iteratedConv (n + 1) (Fin.init F) t‖ := by
            rw [integral_const_mul,
              integral_sub_left_eq_self (fun t ↦ ‖iteratedConv (n + 1) (Fin.init F) t‖) volume x]

private lemma convolution_finset_sum_right {d : ℕ} {ι : Type*} (A : Finset ι)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Integrable f volume)
    {G : ι → EuclideanSpace ℝ (Fin d) → ℂ}
    (hG_meas : ∀ s ∈ A, AEStronglyMeasurable (G s) volume)
    (hG_bdd : ∀ s ∈ A, BddAbove (range fun y ↦ ‖G s y‖))
    (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.convolution f (fun y ↦ ∑ s ∈ A, G s y)
        (ContinuousLinearMap.mul ℂ ℂ) volume x =
      ∑ s ∈ A, MeasureTheory.convolution f (G s) (ContinuousLinearMap.mul ℂ ℂ) volume x := by
  classical
  induction A using Finset.induction_on with
  | empty =>
      have h0 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℂ)) = 0 := rfl
      simp [h0]
  | insert a A ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hsum_meas : AEStronglyMeasurable (fun y ↦ ∑ s ∈ A, G s y) volume := by
        convert Finset.aestronglyMeasurable_sum A
          fun s hs ↦ hG_meas s (Finset.mem_insert_of_mem hs)
        simp
      have hsum_bdd : BddAbove (range fun y ↦ ‖∑ s ∈ A, G s y‖) := by
        choose M _ hM using fun s : A ↦
          exists_bound_of_bddAbove_norm (hG_bdd s.1 (Finset.mem_insert_of_mem s.2))
        refine ⟨∑ s : A, M s, ?_⟩
        rintro _ ⟨y, rfl⟩; dsimp only
        rw [← Finset.sum_coe_sort A (fun s ↦ G s y)]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ hM s y)
      have hce1 := convExists_of_integrable_bddAbove
        hf (hG_meas a (Finset.mem_insert_self a A)) (hG_bdd a (Finset.mem_insert_self a A)) x
      have hce2 := convExists_of_integrable_bddAbove hf hsum_meas hsum_bdd x
      have hadd : (fun y ↦ G a y + ∑ s ∈ A, G s y) = G a + fun y ↦ ∑ s ∈ A, G s y := rfl
      rw [hadd, ConvolutionExistsAt.distrib_add hce1 hce2,
        ih (fun s hs ↦ hG_meas s (Finset.mem_insert_of_mem hs))
          (fun s hs ↦ hG_bdd s (Finset.mem_insert_of_mem hs))]

private lemma iteratedConv_add_expand {d : ℕ} :
    ∀ {n : ℕ} (_ : 1 ≤ n) {F₀ F₁ : Fin n → EuclideanSpace ℝ (Fin d) → ℂ}
      (_ : ∀ i, Integrable (F₀ i) volume)
      (_ : ∀ i, BddAbove (range fun y ↦ ‖F₀ i y‖))
      (_ : ∀ i, Integrable (F₁ i) volume)
      (_ : ∀ i, BddAbove (range fun y ↦ ‖F₁ i y‖))
      (x : EuclideanSpace ℝ (Fin d)),
      iteratedConv n (fun i y ↦ F₀ i y + F₁ i y) x =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          iteratedConv n (fun i y ↦ if i ∈ S then F₁ i y else F₀ i y) x
  | 0, hn, _, _, _, _, _, _, _ => absurd hn (by omega)
  | 1, _, F₀, F₁, _, _, _, _, x => by
      have hp : (Finset.univ : Finset (Fin 1)).powerset = {∅, {0}} := by
        ext S
        simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases h0 : (0 : Fin 1) ∈ S
        · right; ext i; fin_cases i; simp [h0]
        · left; ext i; fin_cases i; simp [h0]
      rw [hp, Finset.sum_pair (by simp)]; simp [iteratedConv_one]
  | n + 2, _, F₀, F₁, hF₀_int, hF₀_bdd, hF₁_int, hF₁_bdd, x => by
      let sel : Finset (Fin (n + 2)) → Fin (n + 2) → EuclideanSpace ℝ (Fin d) → ℂ :=
        fun S i y ↦ if i ∈ S then F₁ i y else F₀ i y
      let selInit : Finset (Fin (n + 1)) → Fin (n + 1) → EuclideanSpace ℝ (Fin d) → ℂ :=
        fun T j y ↦ if j ∈ T then F₁ j.castSucc y else F₀ j.castSucc y
      have hsel_props : ∀ T : Finset (Fin (n + 1)),
          Integrable (iteratedConv (n + 1) (selInit T)) volume ∧
            BddAbove (range fun y ↦ ‖iteratedConv (n + 1) (selInit T) y‖) := fun T ↦
        integrable_and_bddAbove_iteratedConv (by omega : 1 ≤ n + 1)
          (fun j ↦ by by_cases hj : j ∈ T <;> simp [selInit, hj, hF₀_int, hF₁_int])
          (fun j ↦ by by_cases hj : j ∈ T <;> simp [selInit, hj, hF₀_bdd, hF₁_bdd])
      have hsum_props := integrable_and_bddAbove_iteratedConv (by omega : 1 ≤ n + 1)
        (F := fun j y ↦ F₀ j.castSucc y + F₁ j.castSucc y)
        (fun j ↦ (hF₀_int j.castSucc).add (hF₁_int j.castSucc))
        (fun j ↦ by
          rcases exists_bound_of_bddAbove_norm (hF₀_bdd j.castSucc) with ⟨M₀, _, hM₀⟩
          rcases exists_bound_of_bddAbove_norm (hF₁_bdd j.castSucc) with ⟨M₁, _, hM₁⟩
          exact ⟨M₀ + M₁, by
            rintro _ ⟨y, rfl⟩; exact (norm_add_le _ _).trans (add_le_add (hM₀ y) (hM₁ y))⟩)
      have hfun := congrFun (iteratedConv_succ_succ (n := n) (fun i y ↦ F₀ i y + F₁ i y)) x
      rw [hfun]
      have hlast_add : (fun y ↦ F₀ (Fin.last (n + 1)) y + F₁ (Fin.last (n + 1)) y) =
          F₀ (Fin.last (n + 1)) + F₁ (Fin.last (n + 1)) := rfl
      have hinit_eq : (Fin.init fun i y ↦ F₀ i y + F₁ i y) =
          fun j y ↦ F₀ j.castSucc y + F₁ j.castSucc y := rfl
      have hceL := convExists_of_integrable_bddAbove
        (hF₀_int (Fin.last (n + 1))) hsum_props.1.aestronglyMeasurable hsum_props.2 x
      have hceR := convExists_of_integrable_bddAbove
        (hF₁_int (Fin.last (n + 1))) hsum_props.1.aestronglyMeasurable hsum_props.2 x
      rw [hlast_add, hinit_eq, ConvolutionExistsAt.add_distrib hceL hceR]
      have hih : iteratedConv (n + 1) (fun j y ↦ F₀ j.castSucc y + F₁ j.castSucc y) =
          fun y ↦ ∑ T ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
            iteratedConv (n + 1) (selInit T) y :=
        funext fun y ↦ iteratedConv_add_expand (by omega : 1 ≤ n + 1)
          (fun j ↦ hF₀_int j.castSucc) (fun j ↦ hF₀_bdd j.castSucc)
          (fun j ↦ hF₁_int j.castSucc) (fun j ↦ hF₁_bdd j.castSucc) y
      rw [hih,
        convolution_finset_sum_right _ (hF₀_int (Fin.last (n + 1)))
          (fun T _ ↦ (hsel_props T).1.aestronglyMeasurable) (fun T _ ↦ (hsel_props T).2) x,
        convolution_finset_sum_right _ (hF₁_int (Fin.last (n + 1)))
          (fun T _ ↦ (hsel_props T).1.aestronglyMeasurable) (fun T _ ↦ (hsel_props T).2) x]
      let P_init := (Finset.univ : Finset (Fin (n + 1))).powerset
      let mapEmb : Finset (Fin (n + 1)) ↪ Finset (Fin (n + 2)) :=
        ⟨fun T ↦ T.map Fin.castSuccEmb, fun T₁ T₂ h ↦ by
          ext j; simpa using congrArg (fun S : Finset (Fin (n + 2)) ↦ j.castSucc ∈ S) h⟩
      let insEmb : Finset (Fin (n + 1)) ↪ Finset (Fin (n + 2)) :=
        ⟨fun T ↦ insert (Fin.last (n + 1)) (T.map Fin.castSuccEmb), fun T₁ T₂ h ↦ by
          ext j; simpa [Fin.castSucc_ne_last] using
            congrArg (fun S : Finset (Fin (n + 2)) ↦ j.castSucc ∈ S) h⟩
      have hdisj : Disjoint (P_init.map mapEmb) (P_init.map insEmb) := by
        rw [Finset.disjoint_left]; intro S hS₁ hS₂
        obtain ⟨T₁, _, rfl⟩ := Finset.mem_map.mp hS₁
        obtain ⟨T₂, _, hEq⟩ := Finset.mem_map.mp hS₂
        have hmem : Fin.last (n + 1) ∈ mapEmb T₁ := by
          rw [← hEq]; exact Finset.mem_insert_self _ _
        change Fin.last (n + 1) ∈ T₁.map Fin.castSuccEmb at hmem
        simp [Fin.castSucc_ne_last] at hmem
      have hunion : P_init.map mapEmb ∪ P_init.map insEmb =
          (Finset.univ : Finset (Fin (n + 2))).powerset := by
        ext S
        simp only [Finset.mem_union, Finset.mem_map, P_init, Finset.mem_powerset,
          Finset.subset_univ, true_and, iff_true]
        let T : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ j.castSucc ∈ S
        by_cases hlast : Fin.last (n + 1) ∈ S
        · right; refine ⟨T, ?_⟩; ext i
          change i ∈ insert (Fin.last (n + 1)) (T.map Fin.castSuccEmb) ↔ i ∈ S
          refine Fin.lastCases (by simp [hlast])
            (fun j ↦ by simp [T, Fin.castSucc_ne_last]) i
        · left; refine ⟨T, ?_⟩; ext i
          change i ∈ T.map Fin.castSuccEmb ↔ i ∈ S
          refine Fin.lastCases (by simp [hlast, Fin.castSucc_ne_last])
            (fun j ↦ by simp [T]) i
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      congr 1
      · refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [congrFun (iteratedConv_succ_succ (n := n) (sel (mapEmb T))) x]
        have hl : sel (mapEmb T) (Fin.last (n + 1)) = F₀ (Fin.last (n + 1)) := by
          ext y
          change (if Fin.last (n + 1) ∈ T.map Fin.castSuccEmb then _ else _) = _
          simp [Fin.castSucc_ne_last]
        have hi : Fin.init (sel (mapEmb T)) = selInit T := by
          ext j y
          change (if j.castSucc ∈ T.map Fin.castSuccEmb then _ else _) = _
          simp [selInit]
        rw [hl, hi]
      · refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [congrFun (iteratedConv_succ_succ (n := n) (sel (insEmb T))) x]
        have hl : sel (insEmb T) (Fin.last (n + 1)) = F₁ (Fin.last (n + 1)) := by
          ext y
          change (if Fin.last (n + 1) ∈ insert (Fin.last (n + 1)) (T.map Fin.castSuccEmb)
            then _ else _) = _
          simp
        have hi : Fin.init (sel (insEmb T)) = selInit T := by
          ext j y
          change (if j.castSucc ∈ insert (Fin.last (n + 1)) (T.map Fin.castSuccEmb)
            then _ else _) = _
          simp [selInit, Fin.castSucc_ne_last]
        rw [hl, hi]

/-- Multilinear subset expansion of `iteratedConv n (fun i y ↦ g i y * ψ y) x` via
$\psi(y) = 1 + (\psi(y) - 1)$ at an arbitrary point $x \in \mathbb{R}^d$. -/
theorem iteratedConv_mul_sub_one_expand_apply {d n : ℕ} (hn : 1 ≤ n)
    {g : Fin n → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_int : ∀ i, Integrable (g i) volume)
    (hg_bdd : ∀ i, BddAbove (range fun y ↦ ‖g i y‖))
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ volume)
    (hψ_bdd : BddAbove (range fun y ↦ ‖ψ y‖))
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedConv n (fun i y ↦ g i y * ψ y) x =
      iteratedConv n g x +
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
          iteratedConv n (fun i y ↦ g i y * if i ∈ S then (ψ y - 1) else 1) x := by
  rcases exists_bound_of_bddAbove_norm hψ_bdd with ⟨C, _, hC⟩
  let F₁ : Fin n → EuclideanSpace ℝ (Fin d) → ℂ := fun i y ↦ g i y * (ψ y - 1)
  have hF₁_int : ∀ i, Integrable (F₁ i) volume := fun i ↦ by
    refine ((hg_int i).norm.mul_const (C + 1)).mono'
      ((hg_int i).aestronglyMeasurable.mul (hψ_meas.sub aestronglyMeasurable_const))
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F₁]; rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖ψ y - 1‖ ≤ ‖ψ y‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ C + 1 := by simp [hC y]
  have hF₁_bdd : ∀ i, BddAbove (range fun y ↦ ‖F₁ i y‖) := fun i ↦ by
    rcases exists_bound_of_bddAbove_norm (hg_bdd i) with ⟨Mg, hMg0, hMg⟩
    refine ⟨Mg * (C + 1), ?_⟩
    rintro _ ⟨y, rfl⟩; dsimp only [F₁]; rw [norm_mul]
    exact mul_le_mul (hMg y) ((norm_sub_le _ _).trans (by simp [hC y])) (norm_nonneg _) hMg0
  have hsplit_g : (fun i y ↦ g i y * ψ y) = fun i y ↦ g i y + F₁ i y := by
    ext i y; dsimp only [F₁]; ring
  rw [hsplit_g, iteratedConv_add_expand hn hg_int hg_bdd hF₁_int hF₁_bdd x]
  have hpow_split : (Finset.univ : Finset (Fin n)).powerset =
      insert ∅ ((Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty) := by
    ext S; simp [Finset.eq_empty_or_nonempty]
  have hnot : (∅ : Finset (Fin n)) ∉
      (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty := by simp
  conv_lhs => rw [hpow_split, Finset.sum_insert hnot]
  have hleft : iteratedConv n (fun i y ↦ if i ∈ (∅ : Finset (Fin n)) then F₁ i y else g i y) x =
      iteratedConv n g x := by
    congr 1
  have hright :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        iteratedConv n (fun i y ↦ if i ∈ S then F₁ i y else g i y) x =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        iteratedConv n (fun i y ↦ g i y * if i ∈ S then (ψ y - 1) else 1) x := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1; ext i y; by_cases hi : i ∈ S <;> simp [F₁, hi]
  rw [hleft, hright]

/-- Multilinear subset expansion of `iteratedConv n (fun i y ↦ g i y * ψ y) 0` over nonempty
subsets $S \subseteq \{0, \dots, n - 1\}$ using $\psi(y) = 1 + (\psi(y) - 1)$. -/
theorem iteratedConv_mul_sub_one_expand {d n : ℕ} (hn : 1 ≤ n)
    {g : Fin n → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_int : ∀ i, Integrable (g i) volume)
    (hg_bdd : ∀ i, BddAbove (range fun y ↦ ‖g i y‖))
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ volume)
    (hψ_bdd : BddAbove (range fun y ↦ ‖ψ y‖)) :
    iteratedConv n (fun i y ↦ g i y * ψ y) 0 =
      iteratedConv n g 0 +
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
          iteratedConv n (fun i y ↦ g i y * if i ∈ S then (ψ y - 1) else 1) 0 :=
  iteratedConv_mul_sub_one_expand_apply hn hg_int hg_bdd hψ_meas hψ_bdd 0

/-- Combined dilation, $\varphi_r = 1 + (\varphi_r - 1)$ subset expansion, and Fourier evaluation
at $0$ for Schwartz functions $h_0, \dots, h_{n-1}$ ($n \ge 1$, $r > 0$), matching
Eq. (17) before partition summation. -/
theorem iteratedConv_schwartz_mul_sub_one_expand {d n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (h : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_bdd : BddAbove (range fun y ↦ ‖φ y‖)) :
    iteratedConv n
        (fun i y ↦ starRingEnd ℂ (fourierPaperReal (dilateSchwartz (h i) hr.ne') y) * φ y) 0 =
      (r ^ d : ℂ) *
        (((∫ x : EuclideanSpace ℝ (Fin d), ∏ i : Fin n, h i x : ℝ) : ℂ) +
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
            iteratedConv n (fun i y ↦
              starRingEnd ℂ (fourierPaperReal (h i) y) *
                if i ∈ S then (φ (r⁻¹ • y) - 1) else 1) 0) := by
  rw [iteratedConv_dilate_zero hn hr h φ]
  have hψ_meas : AEStronglyMeasurable (fun y ↦ φ (r⁻¹ • y)) volume :=
    hφ_meas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hr.ne'))
  have hψ_bdd : BddAbove (range fun y : EuclideanSpace ℝ (Fin d) ↦ ‖φ (r⁻¹ • y)‖) := by
    rcases hφ_bdd with ⟨C, hC⟩
    exact ⟨C, by rintro _ ⟨y, rfl⟩; exact hC ⟨r⁻¹ • y, rfl⟩⟩
  rw [iteratedConv_mul_sub_one_expand hn
    (fun i ↦ integrable_conj_fourierPaperReal_schwartz (h i))
    (fun i ↦ bddAbove_norm_conj_fourierPaperReal_schwartz (h i))
    hψ_meas hψ_bdd, iteratedConv_schwartz_zero hn h]

/-- Iterated Young $L^1$ bound: for $n \ge 1$ and integrable factors $F_i$, `iteratedConv n F` is
integrable and $\|\circledast_{i=1}^n F_i\|_{L^1} \le \prod_i \|F_i\|_{L^1}$. -/
theorem integral_norm_iteratedConv_le {d : ℕ} :
    ∀ {n : ℕ} (_ : 1 ≤ n) {F : Fin n → EuclideanSpace ℝ (Fin d) → ℂ}
      (_ : ∀ i, Integrable (F i) volume),
      Integrable (iteratedConv n F) volume ∧
        ∫ x, ‖iteratedConv n F x‖ ≤ ∏ i : Fin n, ∫ y, ‖F i y‖
  | 0, hn, _, _ => absurd hn (by omega)
  | 1, _, F, hF => by rw [iteratedConv_one, Fin.prod_univ_one]; exact ⟨hF 0, le_rfl⟩
  | n + 2, _, F, hF => by
      rw [iteratedConv_succ_succ]
      have hinit := integral_norm_iteratedConv_le (by omega : 1 ≤ n + 1) (fun j ↦ hF j.castSucc)
      let A := F (Fin.last (n + 1))
      let B := iteratedConv (n + 1) (Fin.init F)
      have hconv_int : Integrable (MeasureTheory.convolution A B
          (ContinuousLinearMap.mul ℂ ℂ) volume) volume :=
        Integrable.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
          (hF (Fin.last (n + 1))) hinit.1
      refine ⟨hconv_int, ?_⟩
      have hprod_int : Integrable (Function.uncurry fun x t ↦ ‖A t‖ * ‖B (x - t)‖)
          (volume.prod volume) :=
        (hF (Fin.last (n + 1))).norm.convolution_integrand
          (ContinuousLinearMap.mul ℝ ℝ) hinit.1.norm
      have hpt : ∀ x, ‖MeasureTheory.convolution A B (ContinuousLinearMap.mul ℂ ℂ) volume x‖ ≤
          ∫ t, ‖A t‖ * ‖B (x - t)‖ := fun x ↦ by
        rw [MeasureTheory.convolution_mul]
        simpa [norm_mul] using norm_integral_le_integral_norm (fun t ↦ A t * B (x - t))
      calc ∫ x, ‖MeasureTheory.convolution A B (ContinuousLinearMap.mul ℂ ℂ) volume x‖
          ≤ ∫ x, ∫ t, ‖A t‖ * ‖B (x - t)‖ :=
            integral_mono hconv_int.norm hprod_int.integral_prod_left hpt
        _ = ∫ t, ∫ x, ‖A t‖ * ‖B (x - t)‖ := integral_integral_swap hprod_int
        _ = (∫ t, ‖A t‖) * ∫ u, ‖B u‖ := by
            have hin : ∀ t, (∫ x, ‖A t‖ * ‖B (x - t)‖) = ‖A t‖ * ∫ u, ‖B u‖ := fun t ↦ by
              rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ ‖B u‖) t]
            simp_rw [hin, integral_mul_const]
        _ ≤ (∫ t, ‖A t‖) * ∏ j : Fin (n + 1), ∫ y, ‖F j.castSucc y‖ :=
            mul_le_mul_of_nonneg_left hinit.2 (integral_nonneg fun _ ↦ norm_nonneg _)
        _ = ∏ i : Fin (n + 2), ∫ y, ‖F i y‖ := by
            conv_rhs => rw [Fin.prod_univ_castSucc, mul_comm]

/-- Pointwise $L^\infty$–$L^1$ Young inequality for `iteratedConv` at any chosen index $j_0$:
if $n \ge 1$, every $F_i$ is integrable, and $\|F_{j_0}(y)\| \le M$ ($M \ge 0$), then
`‖iteratedConv n F x‖ ≤ M * ∏ i ∈ Finset.univ.erase j₀, ∫ y, ‖F i y‖`. -/
theorem norm_iteratedConv_le_sup_mul_prod_integral {d : ℕ} :
    ∀ {n : ℕ} (_ : 1 ≤ n) (j₀ : Fin n) {F : Fin n → EuclideanSpace ℝ (Fin d) → ℂ}
      (_ : ∀ i, Integrable (F i) volume) {M : ℝ} (_ : 0 ≤ M)
      (_ : ∀ y, ‖F j₀ y‖ ≤ M) (x : EuclideanSpace ℝ (Fin d)),
      ‖iteratedConv n F x‖ ≤ M * ∏ i ∈ Finset.univ.erase j₀, ∫ y, ‖F i y‖
  | 0, hn, _, _, _, _, _, _, _ => absurd hn (by omega)
  | 1, _, j₀, F, _, _, _, hM, x => by
      have hj0 : j₀ = 0 := Subsingleton.elim j₀ 0
      subst hj0; simpa [iteratedConv_one] using hM x
  | n + 2, _, j₀, F, hF_int, M, hM0, hM, x => by
      rw [congrFun (iteratedConv_succ_succ (n := n) F) x, MeasureTheory.convolution_mul]
      let A := F (Fin.last (n + 1))
      let B := iteratedConv (n + 1) (Fin.init F)
      have hB_l1 := integral_norm_iteratedConv_le (by omega : 1 ≤ n + 1)
        (fun j ↦ hF_int j.castSucc)
      have hprod_meas : ∀ x', AEStronglyMeasurable (fun t ↦ ‖A t * B (x' - t)‖) volume :=
        fun x' ↦ ((hF_int (Fin.last (n + 1))).aestronglyMeasurable.mul
          (hB_l1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_left_of_right_invariant volume x'))).norm
      refine Fin.lastCases (fun hM_last x' ↦ ?_) (fun k hM_k x' ↦ ?_) j₀ hM x
      · have hdom : Integrable (fun t ↦ M * ‖B (x' - t)‖) volume :=
          (hB_l1.1.norm.comp_sub_left x').const_mul M
        have hpt : ∀ t, ‖A t * B (x' - t)‖ ≤ M * ‖B (x' - t)‖ := fun t ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM_last t) (norm_nonneg _)
        have herase : (Finset.univ : Finset (Fin (n + 2))).erase (Fin.last (n + 1)) =
            (Finset.univ : Finset (Fin (n + 1))).map Fin.castSuccEmb := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.castSucc_ne_last]
        calc ‖∫ t, A t * B (x' - t)‖
            ≤ ∫ t, ‖A t * B (x' - t)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t, M * ‖B (x' - t)‖ := integral_mono (hdom.mono' (hprod_meas x')
              (Eventually.of_forall fun t ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t)) hdom hpt
          _ = M * ∫ u, ‖B u‖ := by
              rw [integral_const_mul, integral_sub_left_eq_self (fun u ↦ ‖B u‖) volume x']
          _ ≤ M * ∏ j : Fin (n + 1), ∫ y, ‖F j.castSucc y‖ :=
              mul_le_mul_of_nonneg_left hB_l1.2 hM0
          _ = M * ∏ i ∈ Finset.univ.erase (Fin.last (n + 1)), ∫ y, ‖F i y‖ := by
              rw [herase, Finset.prod_map]; rfl
      · have hih : ∀ u, ‖B u‖ ≤
            M * ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase k, ∫ y, ‖F j.castSucc y‖ :=
          norm_iteratedConv_le_sup_mul_prod_integral (by omega : 1 ≤ n + 1) k
            (fun j ↦ hF_int j.castSucc) hM0 hM_k
        set K : ℝ := M * ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase k, ∫ y, ‖F j.castSucc y‖
        have hdom : Integrable (fun t ↦ ‖A t‖ * K) volume :=
          (hF_int (Fin.last (n + 1))).norm.mul_const K
        have hpt : ∀ t, ‖A t * B (x' - t)‖ ≤ ‖A t‖ * K := fun t ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hih (x' - t)) (norm_nonneg _)
        have herase : (Finset.univ : Finset (Fin (n + 2))).erase k.castSucc =
            insert (Fin.last (n + 1))
              (((Finset.univ : Finset (Fin (n + 1))).erase k).map Fin.castSuccEmb) := by
          ext i
          refine Fin.lastCases (by simp [(Fin.castSucc_ne_last k).symm])
            (fun j ↦ by simp [Fin.castSucc_ne_last, Fin.castSucc_inj]) i
        have hnotMem : Fin.last (n + 1) ∉
            ((Finset.univ : Finset (Fin (n + 1))).erase k).map Fin.castSuccEmb := by
          simp [Fin.castSucc_ne_last]
        calc ‖∫ t, A t * B (x' - t)‖
            ≤ ∫ t, ‖A t * B (x' - t)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t, ‖A t‖ * K := integral_mono (hdom.mono' (hprod_meas x')
              (Eventually.of_forall fun t ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t)) hdom hpt
          _ = (∫ t, ‖A t‖) * K := integral_mul_const K _
          _ = M * ∏ i ∈ Finset.univ.erase k.castSucc, ∫ y, ‖F i y‖ := by
              rw [herase, Finset.prod_insert hnotMem, Finset.prod_map]
              change (∫ t, ‖F (Fin.last (n + 1)) t‖) *
                  (M * ∏ j ∈ Finset.univ.erase k, ∫ y, ‖F j.castSucc y‖) =
                M * ((∫ y, ‖F (Fin.last (n + 1)) y‖) *
                  ∏ x ∈ Finset.univ.erase k, ∫ y, ‖F x.castSucc y‖)
              ring

private lemma convMul_comm {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ) :
    MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume =
      MeasureTheory.convolution g f (ContinuousLinearMap.mul ℂ ℂ) volume :=
  MeasureTheory.convolution_symm (ContinuousLinearMap.mul ℂ ℂ) (by ext; simp)

private lemma convMul_assoc {d : ℕ} {f g k : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_int : Integrable f volume)
    (hg_int : Integrable g volume) (hg_bdd : BddAbove (range fun y ↦ ‖g y‖))
    (hk_int : Integrable k volume) (hk_bdd : BddAbove (range fun y ↦ ‖k y‖)) :
    MeasureTheory.convolution
        (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume) k
        (ContinuousLinearMap.mul ℂ ℂ) volume =
      MeasureTheory.convolution f
        (MeasureTheory.convolution g k (ContinuousLinearMap.mul ℂ ℂ) volume)
        (ContinuousLinearMap.mul ℂ ℂ) volume := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hfg : ∀ y, ConvolutionExistsAt f g y L volume :=
    convExists_of_integrable_bddAbove hf_int hg_int.aestronglyMeasurable hg_bdd
  have hnk_bdd : BddAbove (range fun y ↦ ‖‖k y‖‖) := by
    rcases exists_bound_of_bddAbove_norm hk_bdd with ⟨M, _, hM⟩
    exact ⟨M, by rintro _ ⟨y, rfl⟩; simpa using hM y⟩
  have hgk : ∀ x, ConvolutionExistsAt (fun z ↦ ‖g z‖) (fun z ↦ ‖k z‖) x
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
    convExists_realMul_of_integrable_bddAbove hg_int.norm hk_int.norm.aestronglyMeasurable hnk_bdd
  let gkNorm : EuclideanSpace ℝ (Fin d) → ℝ :=
    MeasureTheory.convolution (fun z ↦ ‖g z‖) (fun z ↦ ‖k z‖)
      (ContinuousLinearMap.mul ℝ ℝ) volume
  have hgkNorm_meas : AEStronglyMeasurable gkNorm volume :=
    AEStronglyMeasurable.convolution (ContinuousLinearMap.mul ℝ ℝ)
      hg_int.norm.aestronglyMeasurable hk_int.norm.aestronglyMeasurable
  have hgkNorm_bdd : BddAbove (range fun y ↦ ‖gkNorm y‖) := by
    rcases exists_bound_of_bddAbove_norm hk_bdd with ⟨Mk, _, hMk⟩
    refine ⟨(∫ t, ‖g t‖) * Mk, ?_⟩
    rintro _ ⟨x, rfl⟩; dsimp only
    have hgk_val : gkNorm x = ∫ t, ‖g t‖ * ‖k (x - t)‖ := by
      dsimp only [gkNorm]; rw [MeasureTheory.convolution_mul]
    rw [hgk_val,
      Real.norm_of_nonneg (integral_nonneg fun t ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc (∫ t, ‖g t‖ * ‖k (x - t)‖)
        ≤ ∫ t, ‖g t‖ * Mk := integral_mono (hgk x) (hg_int.norm.mul_const Mk) fun t ↦
            mul_le_mul_of_nonneg_left (hMk (x - t)) (norm_nonneg _)
      _ = (∫ t, ‖g t‖) * Mk := integral_mul_const Mk _
  have hfgk : ∀ x₀, ConvolutionExistsAt (fun z ↦ ‖f z‖) gkNorm x₀
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
    convExists_realMul_of_integrable_bddAbove hf_int.norm hgkNorm_meas hgkNorm_bdd
  ext x₀
  exact MeasureTheory.convolution_assoc L L L L (fun a b c ↦ mul_assoc a b c)
    hf_int.aestronglyMeasurable hg_int.aestronglyMeasurable hk_int.aestronglyMeasurable
    (Eventually.of_forall hfg) (Eventually.of_forall hgk) (hfgk x₀)

private lemma convMul_left_comm {d : ℕ} {f g k : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_int : Integrable f volume) (hf_bdd : BddAbove (range fun y ↦ ‖f y‖))
    (hg_int : Integrable g volume) (hg_bdd : BddAbove (range fun y ↦ ‖g y‖))
    (hk_int : Integrable k volume) (hk_bdd : BddAbove (range fun y ↦ ‖k y‖)) :
    MeasureTheory.convolution f
        (MeasureTheory.convolution g k (ContinuousLinearMap.mul ℂ ℂ) volume)
        (ContinuousLinearMap.mul ℂ ℂ) volume =
      MeasureTheory.convolution g
        (MeasureTheory.convolution f k (ContinuousLinearMap.mul ℂ ℂ) volume)
        (ContinuousLinearMap.mul ℂ ℂ) volume := by
  rw [← convMul_assoc hf_int hg_int hg_bdd hk_int hk_bdd,
    convMul_comm f g, convMul_assoc hg_int hf_int hf_bdd hk_int hk_bdd]

private lemma iteratedConv_swap_last_adj {d : ℕ} (m : ℕ)
    {F : Fin (m + 3) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hF_int : ∀ r, Integrable (F r) volume)
    (hF_bdd : ∀ r, BddAbove (range fun y ↦ ‖F r y‖)) :
    iteratedConv (m + 3)
        (F ∘ Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2))) =
      iteratedConv (m + 3) F := by
  let L₀ := (Fin.last (m + 1)).castSucc
  let L₁ := Fin.last (m + 2)
  rw [iteratedConv_succ_succ (n := m + 1) (F ∘ Equiv.swap L₀ L₁),
    iteratedConv_succ_succ (n := m + 1) F,
    iteratedConv_succ_succ (n := m) (Fin.init (F ∘ Equiv.swap L₀ L₁)),
    iteratedConv_succ_succ (n := m) (Fin.init F)]
  have hinit2 : Fin.init (Fin.init (F ∘ Equiv.swap L₀ L₁)) = Fin.init (Fin.init F) := by
    ext r y
    have hr0 : r.castSucc.castSucc ≠ L₀ := by simp [L₀, Fin.castSucc_inj, Fin.castSucc_ne_last]
    have hr1 : r.castSucc.castSucc ≠ L₁ := by simp [L₁, Fin.castSucc_ne_last]
    simp [Fin.init, Equiv.swap_apply_of_ne_of_ne hr0 hr1]
  have htopA : (F ∘ Equiv.swap L₀ L₁) L₁ = F L₀ := by
    dsimp only [Function.comp_apply, L₀, L₁]; rw [Equiv.swap_apply_right]
  have htopB : Fin.init (F ∘ Equiv.swap L₀ L₁) (Fin.last (m + 1)) = F L₁ := by
    dsimp only [Fin.init, Function.comp_apply, L₀, L₁]; rw [Equiv.swap_apply_left]
  have hinit_props := integrable_and_bddAbove_iteratedConv (by omega : 1 ≤ m + 1)
    (F := Fin.init (Fin.init F))
    (fun r ↦ hF_int r.castSucc.castSucc) (fun r ↦ hF_bdd r.castSucc.castSucc)
  rw [hinit2, htopA, htopB]
  exact convMul_left_comm (hF_int L₀) (hF_bdd L₀) (hF_int L₁) (hF_bdd L₁)
    hinit_props.1 hinit_props.2

private lemma iteratedConv_swap_last {d : ℕ} :
    ∀ (m : ℕ) (i : Fin (m + 2)) {F : Fin (m + 2) → EuclideanSpace ℝ (Fin d) → ℂ}
      (_ : ∀ r, Integrable (F r) volume)
      (_ : ∀ r, BddAbove (range fun y ↦ ‖F r y‖)),
      iteratedConv (m + 2) (F ∘ Equiv.swap i (Fin.last (m + 1))) = iteratedConv (m + 2) F
  | 0, i, F, _, _ => by
      fin_cases i
      · rw [iteratedConv_two, iteratedConv_two]; exact convMul_comm (F 0) (F 1)
      · simp
  | m + 1, i, F, hF_int, hF_bdd => by
      refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      refine Fin.lastCases (iteratedConv_swap_last_adj m hF_int hF_bdd) (fun k ↦ ?_) j
      let a := k.castSucc.castSucc
      let b := (Fin.last (m + 1)).castSucc
      let c := Fin.last (m + 2)
      change iteratedConv (m + 3) (F ∘ Equiv.swap a c) = iteratedConv (m + 3) F
      have hab : a ≠ b := by simp [a, b, Fin.castSucc_inj, Fin.castSucc_ne_last]
      have hac : a ≠ c := by simp [a, c, Fin.castSucc_ne_last]
      have hbc : b ≠ c := by simp [b, c, Fin.castSucc_ne_last]
      have hconj : Equiv.swap a c = Equiv.swap a b * (Equiv.swap b c * Equiv.swap a b) := by
        ext r
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hra : r = a
        · subst hra
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · by_cases hrb : r = b
          · subst hrb
            rw [Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
          · by_cases hrc : r = c
            · subst hrc
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
                Equiv.swap_apply_right, Equiv.swap_apply_right]
            · simp [Equiv.swap_apply_of_ne_of_ne hra hrc, Equiv.swap_apply_of_ne_of_ne hra hrb,
                Equiv.swap_apply_of_ne_of_ne hrb hrc]
      have step_ab : ∀ {G : Fin (m + 3) → EuclideanSpace ℝ (Fin d) → ℂ}
          (_ : ∀ r, Integrable (G r) volume)
          (_ : ∀ r, BddAbove (range fun y ↦ ‖G r y‖)),
          iteratedConv (m + 3) (G ∘ Equiv.swap a b) = iteratedConv (m + 3) G := by
        intro G hG_int hG_bdd
        rw [iteratedConv_succ_succ (n := m + 1) (G ∘ Equiv.swap a b),
          iteratedConv_succ_succ (n := m + 1) G]
        have htop : (G ∘ Equiv.swap a b) c = G c := by
          dsimp only [Function.comp_apply]; rw [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        have hinit_eq : Fin.init (G ∘ Equiv.swap a b) =
            (Fin.init G) ∘ Equiv.swap k.castSucc (Fin.last (m + 1)) := by
          ext r y; dsimp only [Fin.init, Function.comp_apply, a, b]
          by_cases hrk : r = k.castSucc
          · subst hrk; simp
          · by_cases hrl : r = Fin.last (m + 1)
            · subst hrl; simp
            · have hr1 : r.castSucc ≠ k.castSucc.castSucc := by simpa [Fin.castSucc_inj] using hrk
              have hr2 : r.castSucc ≠ (Fin.last (m + 1)).castSucc := by
                simpa [Fin.castSucc_inj] using hrl
              rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2, Equiv.swap_apply_of_ne_of_ne hrk hrl]
        change MeasureTheory.convolution ((G ∘ Equiv.swap a b) c)
            (iteratedConv (m + 2) (Fin.init (G ∘ Equiv.swap a b)))
            (ContinuousLinearMap.mul ℂ ℂ) volume =
          MeasureTheory.convolution (G c) (iteratedConv (m + 2) (Fin.init G))
            (ContinuousLinearMap.mul ℂ ℂ) volume
        rw [htop, hinit_eq]
        have hrec_call := iteratedConv_swap_last m k.castSucc (F := Fin.init G)
          (fun r ↦ hG_int r.castSucc) (fun r ↦ hG_bdd r.castSucc)
        exact congrArg (fun fn ↦ MeasureTheory.convolution (G c) fn
          (ContinuousLinearMap.mul ℂ ℂ) volume) hrec_call
      have hcomp1 : (F ∘ ⇑(Equiv.swap a b * Equiv.swap b c)) ∘ Equiv.swap a b =
          F ∘ Equiv.swap a c := by
        ext r y; dsimp only [Function.comp_apply]
        change F ((Equiv.swap a b * (Equiv.swap b c * Equiv.swap a b)) r) y =
          F (Equiv.swap a c r) y
        rw [← hconj]
      rw [← hcomp1]
      have hs1 := step_ab (G := F ∘ ⇑(Equiv.swap a b * Equiv.swap b c))
        (fun r ↦ hF_int _) (fun r ↦ hF_bdd _)
      have hs2 := iteratedConv_swap_last_adj m (F := F ∘ Equiv.swap a b)
        (fun r ↦ hF_int _) (fun r ↦ hF_bdd _)
      have hs3 := step_ab hF_int hF_bdd
      have hcomp2 : (F ∘ Equiv.swap a b) ∘ Equiv.swap b c =
          F ∘ ⇑(Equiv.swap a b * Equiv.swap b c) := rfl
      rw [hcomp2] at hs2
      exact hs1.trans (hs2.trans hs3)

/-- Permutation invariance of `iteratedConv` on $\mathbb{R}^d$: if each factor $F_i$ is integrable
and bounded, then $\circledast_{i=1}^n F_{\sigma(i)} = \circledast_{i=1}^n F_i$ for every
$\sigma \in \mathfrak{S}_n$. -/
theorem iteratedConv_perm {d : ℕ} :
    ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) {F : Fin n → EuclideanSpace ℝ (Fin d) → ℂ}
      (_ : ∀ i, Integrable (F i) volume)
      (_ : ∀ i, BddAbove (range fun y ↦ ‖F i y‖)),
      iteratedConv n (F ∘ σ) = iteratedConv n F
  | 0, _, _, _, _ => by simp
  | 1, σ, F, _, _ => by
      have h0 : σ 0 = 0 := Subsingleton.elim _ _; ext x; simp [iteratedConv_one, h0]
  | n + 2, σ, F, hF_int, hF_bdd => by
      let s := Equiv.swap (σ (Fin.last (n + 1))) (Fin.last (n + 1))
      let τ : Equiv.Perm (Fin (n + 2)) := s * σ
      have hτ_last : τ (Fin.last (n + 1)) = Fin.last (n + 1) := by simp [τ, s]
      let τ₀ : Equiv.Perm (Fin (n + 1)) :=
        { toFun := fun j ↦ (τ j.castSucc).castPred (fun h ↦
            Fin.castSucc_ne_last j (τ.injective (h.trans hτ_last.symm)))
          invFun := fun j ↦ (τ.symm j.castSucc).castPred (fun h ↦ by
            have h1 := congrArg τ h; rw [Equiv.apply_symm_apply, hτ_last] at h1
            exact Fin.castSucc_ne_last j h1)
          left_inv := fun j ↦ by apply Fin.castSucc_injective; simp
          right_inv := fun j ↦ by apply Fin.castSucc_injective; simp }
      have hτ₀_cast : ∀ j : Fin (n + 1), (τ₀ j).castSucc = τ j.castSucc := fun j ↦ by simp [τ₀]
      let H := F ∘ s
      have hFσ : F ∘ σ = H ∘ τ := by
        ext i y; dsimp only [Function.comp_apply, H, τ, s, Equiv.Perm.coe_mul]
        rw [Equiv.swap_apply_self]
      rw [hFσ, iteratedConv_succ_succ n (H ∘ τ)]
      have hlast_eq : (H ∘ τ) (Fin.last (n + 1)) = H (Fin.last (n + 1)) := by
        dsimp only [Function.comp_apply]; rw [hτ_last]
      have hinit_eq : Fin.init (H ∘ τ) = (Fin.init H) ∘ τ₀ := by
        ext j y; dsimp only [Fin.init, Function.comp_apply]; rw [hτ₀_cast]
      have hrec := iteratedConv_perm τ₀
        (F := Fin.init H) (fun j ↦ hF_int (s j.castSucc)) (fun j ↦ hF_bdd (s j.castSucc))
      rw [hlast_eq, hinit_eq, hrec, ← iteratedConv_succ_succ n H]
      exact iteratedConv_swap_last n (σ (Fin.last (n + 1))) hF_int hF_bdd

/-- Singleton collapse at $0$ ($|S| = 1$, $n \ge 2$): replacing the $j$-th Schwartz Fourier factor
by any integrable bounded function $G$ reduces the $n$-fold convolution at $0$ to a single
$\mathbb{R}^d$ integral against $\overline{\mathcal{F}[\prod_{i \ne j} h_i]}(-y)$. -/
theorem iteratedConv_singleton_schwartz_zero {d n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (h : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG_int : Integrable G volume) (hG_bdd : BddAbove (range fun y ↦ ‖G y‖)) :
    iteratedConv n
        (fun i y ↦ if i = j then G y else starRingEnd ℂ (fourierPaperReal (h i) y)) 0 =
      ∫ y : EuclideanSpace ℝ (Fin d),
        G y * starRingEnd ℂ
          (fourierPaperReal (fun u ↦ ∏ i ∈ Finset.univ.erase j, h i u) (-y)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let F : Fin (m + 2) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun i y ↦ if i = j then G y else starRingEnd ℂ (fourierPaperReal (h i) y)
  have hF_int : ∀ i, Integrable (F i) volume := fun i ↦ by
    by_cases hi : i = j
    · simpa [F, hi] using hG_int
    · simpa [F, hi] using integrable_conj_fourierPaperReal_schwartz (h i)
  have hF_bdd : ∀ i, BddAbove (range fun y ↦ ‖F i y‖) := fun i ↦ by
    by_cases hi : i = j
    · simpa [F, hi] using hG_bdd
    · simpa [F, hi] using bddAbove_norm_conj_fourierPaperReal_schwartz (h i)
  let σ := Equiv.swap j (Fin.last (m + 1))
  change iteratedConv (m + 2) F 0 = _
  rw [← congrFun (iteratedConv_perm σ hF_int hF_bdd) 0,
    congrFun (iteratedConv_succ_succ m (F ∘ σ)) 0, MeasureTheory.convolution_mul]
  have htop : (F ∘ σ) (Fin.last (m + 1)) = G := by ext y; simp [F, σ]
  let h' : Fin (m + 1) → 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := fun k ↦ h (σ k.castSucc)
  have hinit : Fin.init (F ∘ σ) =
      fun k y ↦ starRingEnd ℂ (fourierPaperReal (h' k) y) := by
    ext k y
    have hne : σ k.castSucc ≠ j := fun hEq ↦ by
      have h1 : σ (σ k.castSucc) = σ j := congrArg σ hEq
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
      exact Fin.castSucc_ne_last k h1
    simp [Fin.init, F, h', hne]
  have hprod_eq : (fun u ↦ ∏ k : Fin (m + 1), h' k u) =
      fun u ↦ ∏ i ∈ Finset.univ.erase j, h i u := by
    ext u
    let emb : Fin (m + 1) ↪ Fin (m + 2) :=
      ⟨fun k ↦ σ k.castSucc, fun k₁ k₂ hEq ↦ Fin.castSucc_injective _ (σ.injective hEq)⟩
    have hmap : (Finset.univ : Finset (Fin (m + 1))).map emb =
        (Finset.univ : Finset (Fin (m + 2))).erase j := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, emb]
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨fun hEq ↦ ?_, trivial⟩, fun ⟨hij, _⟩ ↦ ?_⟩
      · have h1 := congrArg σ (hk.trans hEq)
        change σ (σ k.castSucc) = σ j at h1
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
        exact Fin.castSucc_ne_last k h1
      · have hne_last : σ i ≠ Fin.last (m + 1) := fun hEq ↦ by
          have h1 := congrArg σ hEq
          rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h1; exact hij h1
        refine ⟨(σ i).castPred hne_last, ?_⟩
        change σ ((σ i).castPred hne_last).castSucc = i
        rw [Fin.castSucc_castPred, Equiv.swap_apply_self]
    rw [← hmap, Finset.prod_map]; rfl
  rw [htop, hinit]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [zero_sub, iteratedConv_conj_fourierPaperReal_eq (by omega : 1 ≤ m + 1) h' (-y), hprod_eq]

/-- Pair collapse at $0$ for $n = 2$ ($j_1 \ne j_2$ in `Fin 2`): reduces to
$\int_{\mathbb{R}^d} G_1(y) G_2(-y)\,\mathrm{d}y$. -/
theorem iteratedConv_pair_two_zero {d : ℕ} {j₁ j₂ : Fin 2} (hj : j₁ ≠ j₂)
    {G₁ G₂ : EuclideanSpace ℝ (Fin d) → ℂ} (K : Fin 2 → EuclideanSpace ℝ (Fin d) → ℂ) :
    iteratedConv 2
        (fun i y ↦ if i = j₁ then G₁ y else if i = j₂ then G₂ y else K i y) 0 =
      ∫ y : EuclideanSpace ℝ (Fin d), G₁ y * G₂ (-y) := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun i y ↦ if i = j₁ then G₁ y else if i = j₂ then G₂ y else K i y
  fin_cases j₁ <;> fin_cases j₂
  · exact absurd rfl hj
  · have hF0 : F 0 = G₁ := by ext y; simp [F]
    have hF1 : F 1 = G₂ := by ext y; simp [F]
    change iteratedConv 2 F 0 = _
    have hcomm := congrFun (convMul_comm G₂ G₁) 0
    rw [iteratedConv_two, hF0, hF1, hcomm, MeasureTheory.convolution_mul]; simp
  · have hF0 : F 0 = G₂ := by ext y; simp [F]
    have hF1 : F 1 = G₁ := by ext y; simp [F]
    change iteratedConv 2 F 0 = _
    rw [iteratedConv_two, hF0, hF1, MeasureTheory.convolution_mul]; simp
  · exact absurd rfl hj

/-- Pair collapse at $0$ for $n \ge 3$ ($j_1 \ne j_2$ in `Fin n`): replacing the $j_1$-th and
$j_2$-th Schwartz Fourier factors by integrable bounded functions $G_1, G_2$ reduces the $n$-fold
convolution at $0$ to a two-variable integral against
$\overline{\mathcal{F}[\prod_{i \notin \{j_1, j_2\}} h_i]}(-(y_1 + y_2))$. -/
theorem iteratedConv_pair_schwartz_zero_of_three_le {d n : ℕ} (hn : 3 ≤ n)
    {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂)
    (h : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {G₁ G₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG₁_int : Integrable G₁ volume) (hG₁_bdd : BddAbove (range fun y ↦ ‖G₁ y‖))
    (hG₂_int : Integrable G₂ volume) (hG₂_bdd : BddAbove (range fun y ↦ ‖G₂ y‖)) :
    iteratedConv n
        (fun i y ↦ if i = j₁ then G₁ y else if i = j₂ then G₂ y else
          starRingEnd ℂ (fourierPaperReal (h i) y)) 0 =
      ∫ y₁ : EuclideanSpace ℝ (Fin d), ∫ y₂ : EuclideanSpace ℝ (Fin d),
        G₁ y₁ * G₂ y₂ * starRingEnd ℂ
          (fourierPaperReal
            (fun u ↦ ∏ i ∈ (Finset.univ.erase j₁).erase j₂, h i u) (-(y₁ + y₂))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let F : Fin (m + 3) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun i y ↦ if i = j₁ then G₁ y else if i = j₂ then G₂ y else
      starRingEnd ℂ (fourierPaperReal (h i) y)
  have hF_int : ∀ i, Integrable (F i) volume := fun i ↦ by
    dsimp only [F]; split_ifs
    · exact hG₁_int
    · exact hG₂_int
    · exact integrable_conj_fourierPaperReal_schwartz (h i)
  have hF_bdd : ∀ i, BddAbove (range fun y ↦ ‖F i y‖) := fun i ↦ by
    dsimp only [F]; split_ifs
    · exact hG₁_bdd
    · exact hG₂_bdd
    · exact bddAbove_norm_conj_fourierPaperReal_schwartz (h i)
  let σ₁ := Equiv.swap j₁ (Fin.last (m + 2))
  let j₂' := σ₁.symm j₂
  have hj₂'_ne : j₂' ≠ Fin.last (m + 2) := fun hEq ↦ by
    have h1 := congrArg σ₁ hEq
    simp only [j₂', Equiv.apply_symm_apply, σ₁, Equiv.swap_apply_right] at h1
    exact hj h1.symm
  let σ₂ := Equiv.swap j₂' (Fin.last (m + 1)).castSucc
  let σ : Equiv.Perm (Fin (m + 3)) := σ₁ * σ₂
  have hσ_top1 : σ (Fin.last (m + 2)) = j₁ := by
    have h2 : Fin.last (m + 2) ≠ (Fin.last (m + 1)).castSucc :=
      (Fin.castSucc_ne_last (Fin.last (m + 1))).symm
    simp [σ, σ₂, Equiv.swap_apply_of_ne_of_ne hj₂'_ne.symm h2, σ₁]
  have hσ_top2 : σ (Fin.last (m + 1)).castSucc = j₂ := by simp [σ, σ₂, σ₁, j₂']
  change iteratedConv (m + 3) F 0 = _
  rw [← congrFun (iteratedConv_perm σ hF_int hF_bdd) 0,
    congrFun (iteratedConv_succ_succ (m + 1) (F ∘ σ)) 0]
  have htop1 : (F ∘ σ) (Fin.last (m + 2)) = G₁ := by ext y; simp [F, hσ_top1]
  have hstep2 := iteratedConv_succ_succ m (Fin.init (F ∘ σ))
  rw [htop1, hstep2]
  have htop2 : Fin.init (F ∘ σ) (Fin.last (m + 1)) = G₂ := by
    ext y; simp [Fin.init, F, hσ_top2, hj.symm]
  let h' : Fin (m + 1) → 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := fun k ↦ h (σ k.castSucc.castSucc)
  have hinit2 : Fin.init (Fin.init (F ∘ σ)) =
      fun k y ↦ starRingEnd ℂ (fourierPaperReal (h' k) y) := by
    ext k y
    have hne1 : σ k.castSucc.castSucc ≠ j₁ := fun hEq ↦
      Fin.castSucc_ne_last k.castSucc (σ.injective (hEq.trans hσ_top1.symm))
    have hne2 : σ k.castSucc.castSucc ≠ j₂ := fun hEq ↦
      Fin.castSucc_ne_last k (Fin.castSucc_injective _ (σ.injective (hEq.trans hσ_top2.symm)))
    simp [Fin.init, F, h', hne1, hne2]
  have hprod_eq : (fun u ↦ ∏ k : Fin (m + 1), h' k u) =
      fun u ↦ ∏ i ∈ (Finset.univ.erase j₁).erase j₂, h i u := by
    ext u
    let emb : Fin (m + 1) ↪ Fin (m + 3) :=
      ⟨fun k ↦ σ k.castSucc.castSucc, fun k₁ k₂ hEq ↦
        Fin.castSucc_injective _ (Fin.castSucc_injective _ (σ.injective hEq))⟩
    have hmap : (Finset.univ : Finset (Fin (m + 1))).map emb =
        ((Finset.univ : Finset (Fin (m + 3))).erase j₁).erase j₂ := by
      ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, emb]
      refine ⟨?_, fun ⟨hi2, hi1, _⟩ ↦ ?_⟩
      · rintro ⟨k, rfl⟩
        exact ⟨fun hEq ↦ Fin.castSucc_ne_last k
            (Fin.castSucc_injective _ (σ.injective (hEq.trans hσ_top2.symm))),
          fun hEq ↦ Fin.castSucc_ne_last k.castSucc (σ.injective (hEq.trans hσ_top1.symm)),
          trivial⟩
      · have hne_l2 : σ.symm i ≠ Fin.last (m + 2) := fun hEq ↦ by
          have h1 : σ (σ.symm i) = σ (Fin.last (m + 2)) := congrArg σ hEq
          rw [Equiv.apply_symm_apply, hσ_top1] at h1; exact hi1 h1
        let a : Fin (m + 2) := (σ.symm i).castPred hne_l2
        have ha_eq : a.castSucc = σ.symm i := Fin.castSucc_castPred _ _
        have hne_l1 : a ≠ Fin.last (m + 1) := fun hEq ↦ by
          have h1 : σ a.castSucc = j₂ := by rw [hEq, hσ_top2]
          rw [ha_eq, Equiv.apply_symm_apply] at h1; exact hi2 h1
        refine ⟨a.castPred hne_l1, ?_⟩
        change σ ((a.castPred hne_l1).castSucc).castSucc = i
        rw [Fin.castSucc_castPred, ha_eq, Equiv.apply_symm_apply]
    rw [← hmap, Finset.prod_map]; rfl
  rw [htop2, hinit2, MeasureTheory.convolution_mul]
  refine integral_congr_ae (Eventually.of_forall fun y₁ ↦ ?_)
  dsimp only
  rw [MeasureTheory.convolution_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y₂ ↦ ?_)
  dsimp only
  have hsub : (0 : EuclideanSpace ℝ (Fin d)) - y₁ - y₂ = -(y₁ + y₂) := by abel
  rw [hsub, iteratedConv_conj_fourierPaperReal_eq (by omega : 1 ≤ m + 1) h' (-(y₁ + y₂)),
    hprod_eq, mul_assoc]

end Papers.arxiv_2503_02627
