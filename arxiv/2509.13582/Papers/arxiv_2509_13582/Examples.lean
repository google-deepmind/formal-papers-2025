module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungwoo Jeong, Alex Townsend, Christopher
   Wang, "Convergence of pivoted Cholesky for Lipschitz kernels", arXiv:2509.13582 (v3),
   https://arxiv.org/abs/2509.13582. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13582.Consequences
public import Papers.arxiv_2509_13582.OtherPivoting
public import Papers.arxiv_2509_13582.SmoothKernels

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Concrete Kernel Instantiations, Unconditional Witnesses, and Statement Counterexamples

Intended-domain instantiations, unconditional joint-hypothesis witnesses for Sections 2–6, and
statement-discrepancy counterexamples accompanying Jeong, Townsend, and Wang (`arXiv:2509.13582v3`):

1. **Ornstein--Uhlenbeck / Matérn-$\frac{1}{2}$ kernel (`isDiagonalLipschitz_maternC0Kernel`,
   `maternC0Kernel_completePivoting_bound`, `maternC0Kernel_exists_completePivoting_bound`,
   `witness_completePivoting_maternC0`, `main.tex:78-84`)**:
   explicit verification that $K(x, y) = \exp(-c\|x - y\|)$ ($c > 0$) is strictly positive
   definite and diagonal-$c$-Lipschitz on any domain $\Omega \subseteq \mathbb{R}^d$, together
   with unconditional existence of a complete-pivoting sequence achieving $\mathcal{O}(n^{-1/d})$.
2. **Shifted Brownian / Wiener kernel on $[0, 1]$ (`shiftedBrownianKernel1D`,
   `shiftedBrownianKernelEuclidean1D`, `isStrictlyPosDefKernel_shiftedBrownianKernel1D`,
   `shiftedBrownianKernel1D_exists_completePivoting_bound`, `main.tex:73, 85, 109`)**:
   proof via Abel summation that $K(x, y) = \min(x + 1, y + 1)$ is strictly positive definite and
   diagonal-$1$-Lipschitz on $[0, 1]$ (while not globally SPD on $\mathbb{R}$), yielding an
   unconditional $\mathcal{O}(n^{-1})$ complete-pivoting bound.
3. **$C^2$ and Matérn-$\frac{3}{2}$ kernels (`isSmoothDiagonalKernel_of_contDiffOn_open`,
   `isSmoothDiagonalKernel_of_contDiff_two_closedBall`,
   `maternC2Kernel_quadratic_completePivoting_bound`,
   `maternC2Kernel_exists_completePivoting_bound`, `main.tex:80-84, 488-489, 563`)**:
   verification that any $C^2$ bivariate kernel on an open neighborhood of $\overline{B}(c_0, R)^2$
   satisfies `IsSmoothDiagonalKernel`, instantiated on `RadialBasis.maternC2Kernel c` ($c > 0$) on
   $[0, 1]^d$ with unconditional existence of a complete-pivoting sequence achieving
   $\mathcal{O}(n^{-2/d})$.
4. **Unconditional witnesses for Sections 4 and 6 (`witness_globalMaxVol_and_localMaxVol`,
   `witness_deltaCompletePivoting_and_etaNet_gridMax`, `witness_matrixCholeskyResidual_bound`,
   `witness_gprPosteriorCov_and_pGreedy`)**:
   explicit parameter-free witnesses inhabiting every hypothesis of Corollaries 4.1–4.2, discrete
   $\eta$-net pivoting, Corollary 6.1, Gaussian process regression posterior covariance decay, and
   P-greedy power-function decay.
5. **Counterexamples to intermediate statement discrepancies
   (`completePivoting_fillDistance_counterexample`, `discretePivoting_gridCapture_counterexample`,
   `main.tex:312-315, 401, 405, 544`)**.

## Main declarations

* `Papers.arxiv_2509_13582.isDiagonalLipschitz_maternC0Kernel`,
  `Papers.arxiv_2509_13582.maternC0Kernel_completePivoting_bound`,
  `Papers.arxiv_2509_13582.maternC0Kernel_exists_completePivoting_bound`,
  `Papers.arxiv_2509_13582.witness_completePivoting_maternC0`
* `Papers.arxiv_2509_13582.shiftedBrownianKernel1D`,
  `Papers.arxiv_2509_13582.shiftedBrownianKernelEuclidean1D`,
  `Papers.arxiv_2509_13582.isStrictlyPosDefKernel_shiftedBrownianKernel1D`,
  `Papers.arxiv_2509_13582.isDiagonalLipschitz_shiftedBrownianKernel1D`,
  `Papers.arxiv_2509_13582.shiftedBrownianKernel1D_exists_completePivoting_bound`
* `Papers.arxiv_2509_13582.isSmoothDiagonalKernel_of_contDiffOn_open`,
  `Papers.arxiv_2509_13582.isSmoothDiagonalKernel_of_contDiff_two_closedBall`,
  `Papers.arxiv_2509_13582.maternC2Kernel_quadratic_completePivoting_bound`,
  `Papers.arxiv_2509_13582.maternC2Kernel_exists_completePivoting_bound`
* `Papers.arxiv_2509_13582.witness_globalMaxVol_and_localMaxVol`,
  `Papers.arxiv_2509_13582.witness_deltaCompletePivoting_and_etaNet_gridMax`,
  `Papers.arxiv_2509_13582.witness_matrixCholeskyResidual_bound`,
  `Papers.arxiv_2509_13582.witness_gprPosteriorCov_and_pGreedy`
* `Papers.arxiv_2509_13582.completePivoting_fillDistance_counterexample`,
  `Papers.arxiv_2509_13582.discretePivoting_gridCapture_counterexample`

## Source correspondence

`main.tex` (`arXiv:2509.13582v3`):
* Section 1 (`main.tex:73-85, 109`): `isDiagonalLipschitz_maternC0Kernel`,
  `maternC0Kernel_completePivoting_bound`, `maternC0Kernel_exists_completePivoting_bound`,
  `shiftedBrownianKernel1D`, `shiftedBrownianKernel1D_exists_completePivoting_bound`.
* Section 3 (`main.tex:312-315`) & Section 5 (`main.tex:544`):
  `completePivoting_fillDistance_counterexample`.
* Section 4 (`main.tex:339-425`): `witness_globalMaxVol_and_localMaxVol`,
  `witness_deltaCompletePivoting_and_etaNet_gridMax`, `discretePivoting_gridCapture_counterexample`.
* Section 5 (`main.tex:488-489, 563`): `isSmoothDiagonalKernel_of_contDiffOn_open`,
  `isSmoothDiagonalKernel_of_contDiff_two_closedBall`,
  `maternC2Kernel_quadratic_completePivoting_bound`, `maternC2Kernel_exists_completePivoting_bound`.
* Section 6 (`main.tex:595-695`): `witness_matrixCholeskyResidual_bound`,
  `witness_gprPosteriorCov_and_pGreedy`.

## Formalization notes

* `completePivoting_fillDistance_counterexample` disproves the intermediate fill-distance claim
  $h_{Z_n} \le 2R / (n^{1/d} - 1)$ for complete pivoting on general domains (`main.tex:312-315`,
  `main.tex:544`).
* `discretePivoting_gridCapture_counterexample` disproves the intermediate grid-capture
  inequality $M \le 4L\eta + R_{i-1}(y, y)$ (`main.tex:401`) and grid-maximizer bound
  $R_{i-1}(y_G, y_G) \ge M - 4L\eta$ (`main.tex:405`).
-/

public section

open Set Function Filter Matrix

namespace Papers.arxiv_2509_13582

/-! ### 1. Intended-Domain Instantiations: Ornstein--Uhlenbeck and Matérn Kernels -/

section IntendedDomainExamples

private lemma continuous_maternC0Kernel {E : Type*} [SeminormedAddCommGroup E] (c : ℝ) :
    Continuous (Function.uncurry (RadialBasis.maternC0Kernel (E := E) c)) := by
  have heq : Function.uncurry (RadialBasis.maternC0Kernel (E := E) c) =
      fun p : E × E ↦ Real.exp (-(c * dist p.1 p.2)) := by
    ext ⟨x, y⟩
    rw [Function.uncurry_apply_pair, RadialBasis.maternC0Kernel_def,
      RadialBasis.maternC0Profile_def, dist_eq_norm]
  rw [heq]
  fun_prop

private lemma unitCube_subset_closedBall_zero (d : ℕ) :
    unitCube d ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    (∑ j : Fin d, ‖x j‖ ^ 2) ≤ ∑ _j : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj := hx j
      rw [Real.norm_of_nonneg hj.1]
      nlinarith [hj.1, hj.2]
    _ = (d : ℝ) := by simp

/-- **Ornstein--Uhlenbeck / Matérn-$\frac{1}{2}$ kernel (`main.tex:78-84`)**:
for any $c > 0$, the kernel $K(x, y) = \exp(-c \|x - y\|)$ (`RadialBasis.maternC0Kernel c`)
satisfies `IsDiagonalLipschitz Ω (RadialBasis.maternC0Kernel c) c` on every subset $\Omega$ of a
seminormed group. -/
theorem isDiagonalLipschitz_maternC0Kernel {V : Type*} [SeminormedAddCommGroup V]
    (Ω : Set V) {c : ℝ} (hc : 0 < c) :
    IsDiagonalLipschitz Ω (RadialBasis.maternC0Kernel c) c := by
  refine ⟨hc, fun x _ y _ ↦ ?_⟩
  rw [RadialBasis.maternC0Kernel_self, RadialBasis.maternC0Kernel_def,
    RadialBasis.maternC0Profile_def, dist_eq_norm]
  have harg_nonneg : 0 ≤ c * ‖x - y‖ := mul_nonneg hc.le (norm_nonneg _)
  have hexp_le_one : Real.exp (-(c * ‖x - y‖)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg_nonneg)
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le_one)]
  linarith [Real.one_sub_le_exp_neg (c * ‖x - y‖)]

/-- **Joint intended-domain instantiation for Theorem 3.2**:
for $d \ge 1$, $n \ge 2$, $c > 0$, $R > 0$, and any nonempty $\Omega \subseteq \overline{B}(c_0, R)
\subset \mathbb{R}^d$, the strictly positive definite kernel $K(x, y) = \exp(-c\|x - y\|)$
satisfies all hypotheses of Theorem 3.2 and achieves
$$\|R_n\|_\infty \le \frac{8 c R}{n^{1/d} - 1}$$
under complete pivoting. -/
theorem maternC0Kernel_completePivoting_bound {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_ne : Ω.Nonempty)
    {c₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c₀ R)
    {c : ℝ} (hc : 0 < c) (z : ℕ → EuclideanSpace ℝ (Fin d))
    (hcp : IsCompletePivoting Ω (RadialBasis.maternC0Kernel c) z n) :
    residualSupNorm Ω (choleskyResidual (RadialBasis.maternC0Kernel c) z n) ≤
      8 * c * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1) :=
  residualSupNorm_le_of_completePivoting hd hn hΩ_ne hR hΩ_sub
    ((RadialBasis.isStrictlyPosDefKernel_maternC0Kernel hc).comp_injective Subtype.val_injective)
    (isDiagonalLipschitz_maternC0Kernel Ω hc) z hcp

/-- **Unconditional existence and $\mathcal{O}(n^{-1/d})$ convergence for Matérn-$\frac{1}{2}$**:
for any nonempty compact domain $\Omega \subseteq \overline{B}(c_0, R) \subset \mathbb{R}^d$
($d \ge 1$, $R > 0$) and $c > 0$, there exists a complete-pivoting sequence $z$ for
$K(x, y) = \exp(-c\|x - y\|)$ achieving both the explicit bound
$\|R_n\|_\infty \le \frac{8 c R}{n^{1/d} - 1}$ for $n \ge 2$ and
$\|R_n\|_\infty = \mathcal{O}(n^{-1/d})$. -/
theorem maternC0Kernel_exists_completePivoting_bound {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {c₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hΩ_sub : Ω ⊆ Metric.closedBall c₀ R)
    {c : ℝ} (hc : 0 < c) :
    ∃ z : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ n : ℕ, IsCompletePivoting Ω (RadialBasis.maternC0Kernel c) z n) ∧
      (∀ n ≥ 2, residualSupNorm Ω (choleskyResidual (RadialBasis.maternC0Kernel c) z n) ≤
        8 * c * R / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) ∧
      (fun n : ℕ ↦ residualSupNorm Ω (choleskyResidual (RadialBasis.maternC0Kernel c) z n))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := by
  have hK : Matrix.IsStrictlyPosDefKernel
      (fun a b : Ω ↦ RadialBasis.maternC0Kernel c a.1 b.1) :=
    (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel hc).comp_injective Subtype.val_injective
  obtain ⟨z, hz⟩ := exists_isCompletePivoting_of_isCompact hΩ_comp hΩ_ne hK
    (continuous_maternC0Kernel c).continuousOn
  exact ⟨z, hz,
    fun n hn ↦ maternC0Kernel_completePivoting_bound hd hn hΩ_ne hR hΩ_sub hc z (hz n),
    residualSupNorm_isBigO_completePivoting hd hΩ_ne hR hΩ_sub hK
      (isDiagonalLipschitz_maternC0Kernel Ω hc) z hz⟩

/-- **Parameter-free unconditional witness for Theorem 3.2 on $[0, 1]^1$**:
for $K(x, y) = \exp(-\|x - y\|)$ on $\Omega = [0, 1]^1$, there exists a complete-pivoting sequence
$z$ satisfying $\|R_n\|_\infty \le \frac{8}{n - 1}$ for every $n \ge 2$. -/
theorem witness_completePivoting_maternC0 :
    ∃ z : ℕ → EuclideanSpace ℝ (Fin 1),
      (∀ n : ℕ, IsCompletePivoting (unitCube 1) (RadialBasis.maternC0Kernel 1) z n) ∧
      (∀ n ≥ 2, residualSupNorm (unitCube 1)
        (choleskyResidual (RadialBasis.maternC0Kernel 1) z n) ≤
        8 / ((n : ℝ) - 1)) := by
  have hsub : unitCube 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simpa using unitCube_subset_closedBall_zero 1
  obtain ⟨z, hz, hbound, _⟩ := maternC0Kernel_exists_completePivoting_bound
    (le_refl 1) (isCompact_unitCube 1) (unitCube_nonempty 1) zero_lt_one hsub zero_lt_one
  refine ⟨z, hz, fun n hn ↦ ?_⟩
  have hb := hbound n hn
  simp only [Nat.cast_one, div_one, Real.rpow_one, mul_one] at hb
  exact hb

/-! ### 2. Shifted Brownian / Wiener Kernel on $[0, 1]$ (`main.tex:73, 85, 109`) -/

/-- **Shifted Brownian / Wiener kernel on $\mathbb{R}$ (`main.tex:73, 85, 109`)**:
$K(x, y) = \min(x + 1, y + 1)$. While not globally positive definite on all of $\mathbb{R}$
(since $K(-2, -2) = -1 < 0$), its restriction to $[0, 1]$ (or $(-1, \infty)$) is strictly
positive definite and diagonal-$1$-Lipschitz. -/
@[expose] def shiftedBrownianKernel1D (x y : ℝ) : ℝ :=
  min (x + 1) (y + 1)

/-- Definitional unfolding of `shiftedBrownianKernel1D`. -/
theorem shiftedBrownianKernel1D_def (x y : ℝ) :
    shiftedBrownianKernel1D x y = min (x + 1) (y + 1) := rfl

/-- Evaluation formula for `shiftedBrownianKernel1D`. -/
@[simp, grind =]
theorem shiftedBrownianKernel1D_apply (x y : ℝ) :
    shiftedBrownianKernel1D x y = min (x + 1) (y + 1) := rfl

/-- Euclidean $1\mathrm{D}$ wrapper `shiftedBrownianKernelEuclidean1D x y = min (x 0 + 1) (y 0 + 1)`
on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def shiftedBrownianKernelEuclidean1D
    (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  shiftedBrownianKernel1D (x 0) (y 0)

/-- Definitional unfolding of `shiftedBrownianKernelEuclidean1D`. -/
theorem shiftedBrownianKernelEuclidean1D_def (x y : EuclideanSpace ℝ (Fin 1)) :
    shiftedBrownianKernelEuclidean1D x y = min (x 0 + 1) (y 0 + 1) := rfl

private lemma abel_prefix_sum {N : ℕ} (a : Fin (N + 1) → ℝ) :
    let d : Fin (N + 1) → ℝ := fun k ↦
      if (k : ℕ) = 0 then a k else a k - a ⟨(k : ℕ) - 1, by omega⟩
    ∀ (m : ℕ) (hm : m < N + 1),
      (∑ k : Fin (N + 1), if (k : ℕ) ≤ m then d k else 0) = a ⟨m, hm⟩ := by
  intro d m
  induction m with
  | zero =>
    intro hm
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp [d]
    · intro k _ hk_ne
      have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk_ne (Fin.ext h)
      simp [hk0]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  | succ m ih =>
    intro hm
    have hm_lt : m < N + 1 := Nat.lt_of_succ_lt hm
    have hsplit : ∀ k : Fin (N + 1), (if (k : ℕ) ≤ m + 1 then d k else 0) =
        (if (k : ℕ) ≤ m then d k else 0) + (if k = ⟨m + 1, hm⟩ then d k else 0) := fun k ↦ by
      by_cases h1 : (k : ℕ) ≤ m
      · have hne : k ≠ ⟨m + 1, hm⟩ := fun h ↦ by
          have hval : (k : ℕ) = m + 1 := congrArg Fin.val h
          omega
        simp [h1, Nat.le_succ_of_le h1, hne]
      · by_cases h2 : k = ⟨m + 1, hm⟩
        · subst h2; simp [h1]
        · have hne : (k : ℕ) ≠ m + 1 := fun h ↦ h2 (Fin.ext h)
          simp [h1, h2, show ¬ (k : ℕ) ≤ m + 1 by omega]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih hm_lt]
    simp [d]

/-- **Strict positive definiteness of the shifted Brownian kernel on $[0, 1]$**:
`shiftedBrownianKernel1D` is strictly positive definite when restricted to `Set.Icc (0 : ℝ) 1`. -/
theorem isStrictlyPosDefKernel_shiftedBrownianKernel1D :
    Matrix.IsStrictlyPosDefKernel
      (fun a b : Set.Icc (0 : ℝ) 1 ↦ shiftedBrownianKernel1D a.1 b.1) := by
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨fun a b ↦ min_comm (a.1 + 1) (b.1 + 1), fun N u hu c hc ↦ ?_⟩
  let f : Fin (N + 1) → ℝ := fun i ↦ (u i).1
  have hf_inj : Function.Injective f := fun i j hij ↦ hu (Subtype.ext hij)
  let σ : Equiv.Perm (Fin (N + 1)) := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hsmono : StrictMono (f ∘ σ) := hmono.strictMono_of_injective (hf_inj.comp σ.injective)
  let a : Fin (N + 1) → ℝ := fun i ↦ f (σ i) + 1
  have ha_smono : StrictMono a := fun i j hij ↦ add_lt_add_left (hsmono hij) 1
  let d : Fin (N + 1) → ℝ := fun k ↦
    if hk : (k : ℕ) = 0 then a k else a k - a ⟨(k : ℕ) - 1, by omega⟩
  have hd_pos : ∀ k : Fin (N + 1), 0 < d k := by
    intro k
    dsimp only [d]
    split_ifs with hk0
    · have hu0 : 0 ≤ (u (σ k)).1 := (u (σ k)).2.1
      dsimp only [a, f]
      linarith
    · have hlt : (⟨(k : ℕ) - 1, by omega⟩ : Fin (N + 1)) < k := by
        rw [Fin.lt_def]
        dsimp only
        omega
      linarith [ha_smono hlt]
  have hmin_eq : ∀ i j : Fin (N + 1),
      min (a i) (a j) = ∑ k : Fin (N + 1), if k ≤ i ∧ k ≤ j then d k else 0 := by
    intro i j
    have hidx : ∀ k : Fin (N + 1), (k ≤ i ∧ k ≤ j) ↔ (k : ℕ) ≤ min (i : ℕ) (j : ℕ) := by
      intro k
      simp only [Fin.le_def, le_min_iff]
    simp_rw [hidx]
    have hmin_lt : min (i : ℕ) (j : ℕ) < N + 1 := lt_of_le_of_lt (min_le_left _ _) i.isLt
    have hsum := abel_prefix_sum a (min (i : ℕ) (j : ℕ)) hmin_lt
    dsimp only at hsum
    rw [show (∑ k : Fin (N + 1), if (k : ℕ) ≤ min (i : ℕ) (j : ℕ) then d k else 0) =
        a ⟨min (i : ℕ) (j : ℕ), hmin_lt⟩ from hsum]
    rcases le_total i j with hij | hji
    · have hmin_nat : min (i : ℕ) (j : ℕ) = (i : ℕ) := Nat.min_eq_left hij
      have hfin : (⟨min (i : ℕ) (j : ℕ), hmin_lt⟩ : Fin (N + 1)) = i := Fin.ext hmin_nat
      rw [hfin, min_eq_left (ha_smono.monotone hij)]
    · have hmin_nat : min (i : ℕ) (j : ℕ) = (j : ℕ) := Nat.min_eq_right hji
      have hfin : (⟨min (i : ℕ) (j : ℕ), hmin_lt⟩ : Fin (N + 1)) = j := Fin.ext hmin_nat
      rw [hfin, min_eq_right (ha_smono.monotone hji)]
  let c' : Fin (N + 1) → ℝ := fun i ↦ c (σ i)
  let S : Fin (N + 1) → ℝ := fun k ↦ ∑ i : Fin (N + 1), if k ≤ i then c' i else 0
  have hquad_eq :
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        c i * c j * shiftedBrownianKernel1D (u i).1 (u j).1) =
      ∑ k : Fin (N + 1), d k * (S k) ^ 2 := by
    rw [← Equiv.sum_comp σ fun i ↦
      ∑ j : Fin (N + 1), c i * c j * shiftedBrownianKernel1D (u i).1 (u j).1]
    have hinner : ∀ i : Fin (N + 1),
        (∑ j : Fin (N + 1), c (σ i) * c j * shiftedBrownianKernel1D (u (σ i)).1 (u j).1) =
          ∑ j : Fin (N + 1), c' i * c' j * min (a i) (a j) := by
      intro i
      rw [← Equiv.sum_comp σ fun j ↦
        c (σ i) * c j * shiftedBrownianKernel1D (u (σ i)).1 (u j).1]
      rfl
    simp_rw [hinner, hmin_eq, Finset.mul_sum]
    have hswap : ∀ i : Fin (N + 1),
        (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          c' i * c' j * (if k ≤ i ∧ k ≤ j then d k else 0)) =
        ∑ k : Fin (N + 1), d k * ((if k ≤ i then c' i else 0) * S k) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hki : k ≤ i
      · simp only [hki, true_and, S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      · simp [hki]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hquad_eq]
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ d k * (S k) ^ 2 :=
    fun k _ ↦ mul_nonneg (hd_pos k).le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hzero_term : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), d k * (S k) ^ 2 = 0 := by
    by_contra hne_all
    push Not at hne_all
    obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hne_all
    have hk₀_pos : 0 < d k₀ * (S k₀) ^ 2 :=
      lt_of_le_of_ne (hnonneg k₀ hk₀_mem) (Ne.symm hk₀_ne)
    have hsum_pos : 0 < ∑ k : Fin (N + 1), d k * (S k) ^ 2 :=
      Finset.sum_pos' hnonneg ⟨k₀, hk₀_mem, hk₀_pos⟩
    linarith
  have hS_zero : ∀ k : Fin (N + 1), S k = 0 := by
    intro k
    have hmul0 := hzero_term k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hmul0 with hd0 | hsq0
    · linarith [hd_pos k]
    · exact sq_eq_zero_iff.mp hsq0
  have hc'_zero : ∀ m : ℕ, ∀ (k : Fin (N + 1)), N - (k : ℕ) = m → c' k = 0 := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hkN : (k : ℕ) = N := by omega
      have hSk : S k = c' k := by
        dsimp only [S]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik
          have hnot : ¬ k ≤ i := by
            rw [Fin.le_def]
            have hne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
            have hi_le : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.isLt
            omega
          simp [hnot]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [← hSk, hS_zero k]
    | succ m ih =>
      intro k hk
      have hk_lt : (k : ℕ) < N := by omega
      let k' : Fin (N + 1) := ⟨(k : ℕ) + 1, by omega⟩
      have hk'_eq : N - (k' : ℕ) = m := by dsimp only [k']; omega
      have hSk_split : S k = c' k + S k' := by
        dsimp only [S]
        have hterm : ∀ i : Fin (N + 1),
            (if k ≤ i then c' i else 0) =
              (if i = k then c' i else 0) + (if k' ≤ i then c' i else 0) := by
          intro i
          by_cases hik : i = k
          · subst hik
            have hnot : ¬ k' ≤ i := by
              rw [Fin.le_def]
              dsimp only [k']
              omega
            simp [hnot]
          · have hne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
            have hiff : k ≤ i ↔ k' ≤ i := by
              simp only [Fin.le_def, k']
              omega
            by_cases hle' : k' ≤ i
            · have hle : k ≤ i := hiff.mpr hle'
              simp [hik, hle, hle']
            · have hle : ¬ k ≤ i := fun h ↦ hle' (hiff.mp h)
              simp [hik, hle, hle']
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]
        simp
      have hck' : c' k' = 0 := ih k' hk'_eq
      have hSk : S k = 0 := hS_zero k
      have hSk' : S k' = 0 := hS_zero k'
      linarith
  apply hc
  ext i
  have h1 : c' (σ.symm i) = 0 := hc'_zero (N - (σ.symm i : ℕ)) (σ.symm i) rfl
  simpa [c'] using h1

/-- **Diagonal $1$-Lipschitz regularity of the shifted Brownian kernel**:
`shiftedBrownianKernel1D` satisfies `IsDiagonalLipschitz Set.univ shiftedBrownianKernel1D 1`. -/
theorem isDiagonalLipschitz_shiftedBrownianKernel1D :
    IsDiagonalLipschitz Set.univ shiftedBrownianKernel1D 1 := by
  refine ⟨zero_lt_one, fun x _ y _ ↦ ?_⟩
  simp only [shiftedBrownianKernel1D_apply, min_self, one_mul, Real.dist_eq]
  rw [abs_le]
  constructor
  · by_cases hxy : x + 1 ≤ y + 1
    · rw [min_eq_left hxy, sub_self]
      linarith [neg_abs_le (x - y)]
    · push Not at hxy
      rw [min_eq_right hxy.le]
      have habs : y - x ≤ |x - y| := by
        rw [← neg_sub x y]
        exact neg_le_abs (x - y)
      linarith
  · by_cases hxy : x + 1 ≤ y + 1
    · rw [min_eq_left hxy, sub_self]
      exact abs_nonneg _
    · push Not at hxy
      rw [min_eq_right hxy.le]
      linarith [le_abs_self (x - y)]

/-- **Unconditional $\mathcal{O}(n^{-1})$ complete-pivoting convergence for the shifted Brownian
kernel on $[0, 1]$ (`main.tex:73, 85, 109`)**:
there exists a complete-pivoting sequence $z$ for `shiftedBrownianKernelEuclidean1D` on
`unitCube 1` achieving $\|R_n\|_\infty \le \frac{8}{n - 1}$ for all $n \ge 2$ and
$\|R_n\|_\infty = \mathcal{O}(n^{-1})$. -/
theorem shiftedBrownianKernel1D_exists_completePivoting_bound :
    ∃ z : ℕ → EuclideanSpace ℝ (Fin 1),
      (∀ n : ℕ, IsCompletePivoting (unitCube 1) shiftedBrownianKernelEuclidean1D z n) ∧
      (∀ n ≥ 2, residualSupNorm (unitCube 1)
        (choleskyResidual shiftedBrownianKernelEuclidean1D z n) ≤ 8 / ((n : ℝ) - 1)) ∧
      (fun n : ℕ ↦ residualSupNorm (unitCube 1)
        (choleskyResidual shiftedBrownianKernelEuclidean1D z n)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  let proj : unitCube 1 → Set.Icc (0 : ℝ) 1 := fun x ↦ ⟨x.1 0, x.2 0⟩
  have hproj_inj : Function.Injective proj := by
    intro a b hab
    apply Subtype.ext
    ext i
    fin_cases i
    exact congrArg Subtype.val hab
  have hK : Matrix.IsStrictlyPosDefKernel
      (fun a b : unitCube 1 ↦ shiftedBrownianKernelEuclidean1D a.1 b.1) :=
    isStrictlyPosDefKernel_shiftedBrownianKernel1D.comp_injective hproj_inj
  have hK_cont : Continuous (Function.uncurry shiftedBrownianKernelEuclidean1D) := by
    have heq : Function.uncurry shiftedBrownianKernelEuclidean1D =
        fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          min (p.1 0 + 1) (p.2 0 + 1) := by
      ext ⟨x, y⟩
      rfl
    rw [heq]
    fun_prop
  obtain ⟨z, hz⟩ := exists_isCompletePivoting_of_isCompact (isCompact_unitCube 1)
    (unitCube_nonempty 1) hK hK_cont.continuousOn
  have hLip : IsDiagonalLipschitz (unitCube 1) shiftedBrownianKernelEuclidean1D 1 := by
    refine ⟨zero_lt_one, fun x _ y _ ↦ ?_⟩
    have h1 := isDiagonalLipschitz_shiftedBrownianKernel1D.2 (x 0) (mem_univ _) (y 0) (mem_univ _)
    have hdist : dist (x 0) (y 0) ≤ dist x y := PiLp.dist_apply_le x y 0
    calc
      |shiftedBrownianKernelEuclidean1D x x - shiftedBrownianKernelEuclidean1D x y|
        = |shiftedBrownianKernel1D (x 0) (x 0) - shiftedBrownianKernel1D (x 0) (y 0)| := rfl
      _ ≤ 1 * dist (x 0) (y 0) := h1
      _ ≤ 1 * dist x y := by linarith
  have hsub : unitCube 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simpa using unitCube_subset_closedBall_zero 1
  refine ⟨z, hz, fun n hn ↦ ?_, ?_⟩
  · have hb := residualSupNorm_le_of_completePivoting (le_refl 1) hn (unitCube_nonempty 1)
      zero_lt_one hsub hK hLip z (hz n)
    simp only [Nat.cast_one, div_one, Real.rpow_one, mul_one] at hb
    exact hb
  · have hbigo := residualSupNorm_isBigO_completePivoting (le_refl 1) (unitCube_nonempty 1)
      zero_lt_one hsub hK hLip z hz
    have hpow : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / ((1 : ℕ) : ℝ))) =
        fun n : ℕ ↦ (n : ℝ)⁻¹ := by
      ext n
      simp [Real.rpow_neg_one]
    rwa [hpow] at hbigo

/-! ### 3. Smooth $C^2$ Kernels and Matérn-$\frac{3}{2}$ Instantiation (`main.tex:488-489, 563`) -/

/-- **Every bivariate kernel $C^2$ on an open neighborhood of $\overline{B}(c_0, R)^2$ satisfies
`IsSmoothDiagonalKernel` (`main.tex:488-489`)**:
if $U \subseteq \mathbb{R}^d \times \mathbb{R}^d$ is open, $\overline{B}(c_0, R)^2 \subseteq U$
($R > 0$), and $K$ is $C^2$ on $U$, then there exist $L > 0$ and $L_0 > 0$ such that
`IsSmoothDiagonalKernel (Metric.closedBall c₀ R) K L L₀`. -/
theorem isSmoothDiagonalKernel_of_contDiffOn_open {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (c₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall c₀ R ×ˢ Metric.closedBall c₀ R ⊆ U)
    (hC2 : ContDiffOn ℝ 2 (Function.uncurry K) U) :
    ∃ L > 0, ∃ L₀ > 0, IsSmoothDiagonalKernel (Metric.closedBall c₀ R) K L L₀ := by
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := Metric.closedBall c₀ R
  have hB_comp : IsCompact B := isCompact_closedBall c₀ R
  have hB_conv : Convex ℝ B := convex_closedBall c₀ R
  have hB_ne : B.Nonempty := ⟨c₀, Metric.mem_closedBall_self hR.le⟩
  have hBB_comp : IsCompact (B ×ˢ B) := hB_comp.prod hB_comp
  have hBB_ne : (B ×ˢ B).Nonempty := hB_ne.prod hB_ne
  let F : E × E → ℝ := Function.uncurry K
  have hF_diffOn : DifferentiableOn ℝ F U := hC2.differentiableOn (by decide)
  have hF_diffAt : ∀ p ∈ U, DifferentiableAt ℝ F p :=
    fun p hp ↦ hF_diffOn.differentiableAt (hU.mem_nhds hp)
  have hF_c1 : ContDiffOn ℝ 1 F U := hC2.of_le (by decide)
  have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ F) U :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp hC2).2.2
  have hfderiv_diffAt : ∀ p ∈ U, DifferentiableAt ℝ (fderiv ℝ F) p :=
    fun p hp ↦ (hfderiv_c1.differentiableOn (by decide)).differentiableAt (hU.mem_nhds hp)
  have hnorm_fderiv_cont : ContinuousOn (fun p : E × E ↦ ‖fderiv ℝ F p‖) (B ×ˢ B) :=
    (hfderiv_c1.continuousOn.mono hsub).norm
  obtain ⟨p₀, _, hp₀_max⟩ := hBB_comp.exists_isMaxOn hBB_ne hnorm_fderiv_cont
  let M₁ : ℝ := ‖fderiv ℝ F p₀‖ + 1
  have hM₁_pos : 0 < M₁ := by positivity
  have hnorm_fderiv_le : ∀ p ∈ B ×ˢ B, ‖fderiv ℝ F p‖ ≤ M₁ := fun p hp ↦
    (hp₀_max hp).trans (le_add_of_nonneg_right zero_le_one)
  have hnorm_fderiv2_cont :
      ContinuousOn (fun p : E × E ↦ ‖fderiv ℝ (fderiv ℝ F) p‖) (B ×ˢ B) :=
    ((hfderiv_c1.continuousOn_fderiv_of_isOpen hU (by decide)).mono hsub).norm
  obtain ⟨p₁, _, hp₁_max⟩ := hBB_comp.exists_isMaxOn hBB_ne hnorm_fderiv2_cont
  let M₂ : ℝ := ‖fderiv ℝ (fderiv ℝ F) p₁‖ + 1
  have hM₂_pos : 0 < M₂ := by positivity
  have hnorm_fderiv2_le : ∀ p ∈ B ×ˢ B, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ M₂ := fun p hp ↦
    (hp₁_max hp).trans (le_add_of_nonneg_right zero_le_one)
  have hBB_conv : Convex ℝ (B ×ˢ B) := hB_conv.prod hB_conv
  have hF_lip : LipschitzOnWith (Real.toNNReal M₁) F (B ×ˢ B) :=
    hBB_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun p hp ↦ hF_diffAt p (hsub hp))
      (fun p hp ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M₁ hM₁_pos.le]
        exact hnorm_fderiv_le p hp)
  have hfderiv_lip : LipschitzOnWith (Real.toNNReal M₂) (fderiv ℝ F) (B ×ˢ B) :=
    hBB_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun p hp ↦ hfderiv_diffAt p (hsub hp))
      (fun p hp ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M₂ hM₂_pos.le]
        exact hnorm_fderiv2_le p hp)
  refine ⟨M₂, hM₂_pos, M₁, hM₁_pos, ?_⟩
  refine ⟨⟨hM₂_pos, fun j x hx y hy ↦ ?_⟩, ⟨hM₁_pos, fun x hx x' hx' y hy ↦ ?_⟩,
    fun x hx y hy ↦ hF_diffAt (x, y) (hsub ⟨hx, hy⟩)⟩
  · let e : E := EuclideanSpace.single j 1
    have he_norm : ‖e‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Finset.sum_eq_single j]
      · simp [e]
      · intro i _ hij; simp [e, hij]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hpf_eq : ∀ a ∈ B, ∀ b ∈ B,
        partialFirst j K a b = fderiv ℝ F (a, b) (e, 0) := by
      intro a ha b hb
      have h1 := HasFDerivAt.comp (g := F) (f := fun u : E ↦ (u, b)) a
        (hF_diffAt (a, b) (hsub ⟨ha, hb⟩)).hasFDerivAt
        ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a))
      have h1' : fderiv ℝ (fun u : E ↦ K u b) a = _ := h1.fderiv
      rw [partialFirst_def, partialCoord_def, h1']
      simp [F, e]
      rfl
    have hps_eq : ∀ a ∈ B, ∀ b ∈ B,
        partialSecond j K a b = fderiv ℝ F (a, b) (0, e) := by
      intro a ha b hb
      have h2 := HasFDerivAt.comp (g := F) (f := fun v : E ↦ (a, v)) b
        (hF_diffAt (a, b) (hsub ⟨ha, hb⟩)).hasFDerivAt
        ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))
      have h2' : fderiv ℝ (fun v : E ↦ K a v) b = _ := h2.fderiv
      rw [partialSecond_def, partialCoord_def, h2']
      simp [F, e]
      rfl
    have hdist_pair : dist (x, y) (x, x) = dist x y := by
      rw [Prod.dist_eq, dist_self, dist_comm, max_eq_right dist_nonneg]
    have hlip_fderiv : dist (fderiv ℝ F (x, y)) (fderiv ℝ F (x, x)) ≤ M₂ * dist x y := by
      have h := hfderiv_lip.dist_le_mul (x, y) ⟨hx, hy⟩ (x, x) ⟨hx, hx⟩
      rwa [Real.coe_toNNReal M₂ hM₂_pos.le, hdist_pair] at h
    have hlip_fderiv' : ‖fderiv ℝ F (x, y) - fderiv ℝ F (x, x)‖ ≤ M₂ * dist x y := by
      rwa [dist_eq_norm] at hlip_fderiv
    have hnorm_e0 : ‖(e, (0 : E))‖ ≤ 1 := by simp [Prod.norm_def, he_norm]
    have hnorm_0e : ‖((0 : E), e)‖ ≤ 1 := by simp [Prod.norm_def, he_norm]
    constructor
    · rw [hpf_eq x hx y hy, hpf_eq x hx x hx, ← sub_apply, ← Real.norm_eq_abs]
      calc
        ‖(fderiv ℝ F (x, y) - fderiv ℝ F (x, x)) (e, 0)‖
          ≤ ‖fderiv ℝ F (x, y) - fderiv ℝ F (x, x)‖ * ‖(e, (0 : E))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M₂ * dist x y) * 1 :=
            mul_le_mul hlip_fderiv' hnorm_e0 (norm_nonneg _)
              (mul_nonneg hM₂_pos.le dist_nonneg)
        _ = M₂ * dist x y := mul_one _
    · rw [hps_eq x hx y hy, hps_eq x hx x hx, ← sub_apply, ← Real.norm_eq_abs]
      calc
        ‖(fderiv ℝ F (x, y) - fderiv ℝ F (x, x)) (0, e)‖
          ≤ ‖fderiv ℝ F (x, y) - fderiv ℝ F (x, x)‖ * ‖((0 : E), e)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M₂ * dist x y) * 1 :=
            mul_le_mul hlip_fderiv' hnorm_0e (norm_nonneg _)
              (mul_nonneg hM₂_pos.le dist_nonneg)
        _ = M₂ * dist x y := mul_one _
  · have hdist_pair : dist (x, y) (x', y) = dist x x' := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    have hF := hF_lip.dist_le_mul (x, y) ⟨hx, hy⟩ (x', y) ⟨hx', hy⟩
    rwa [Real.coe_toNNReal M₁ hM₁_pos.le, hdist_pair] at hF

/-- **Every globally $C^2$ bivariate kernel satisfies `IsSmoothDiagonalKernel` on closed balls
(`main.tex:488-489`)**:
if $K : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ is $C^2$, then for every closed ball
$\overline{B}(c_0, R)$ ($R > 0$), there exist $L > 0$ and $L_0 > 0$ such that
`IsSmoothDiagonalKernel (Metric.closedBall c₀ R) K L L₀`. -/
theorem isSmoothDiagonalKernel_of_contDiff_two_closedBall {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hC2 : ContDiff ℝ 2 (Function.uncurry K))
    (c₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ∃ L > 0, ∃ L₀ > 0, IsSmoothDiagonalKernel (Metric.closedBall c₀ R) K L L₀ :=
  isSmoothDiagonalKernel_of_contDiffOn_open isOpen_univ c₀ hR (Set.subset_univ _) hC2.contDiffOn

/-- **Joint intended-domain instantiation for Theorem 5.3**:
for $d \ge 1$ and $c > 0$, the Matérn-$\frac{3}{2}$ kernel `RadialBasis.maternC2Kernel c`
satisfies all hypotheses of Theorem 5.3 on `unitCube d` (with $K_{\min} = 1$), yielding an
explicit constant $C > 0$ such that
$$\|R_n\|_\infty \le C \left(\frac{2\sqrt{d}}{n^{1/d} - 1}\right)^2$$
for every $n \ge 2$ under complete pivoting. -/
theorem maternC2Kernel_quadratic_completePivoting_bound {d : ℕ} (hd : 1 ≤ d)
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ n ≥ 2, ∀ z : ℕ → EuclideanSpace ℝ (Fin d),
      IsCompletePivoting (unitCube d) (RadialBasis.maternC2Kernel c) z n →
        residualSupNorm (unitCube d)
            (choleskyResidual (RadialBasis.maternC2Kernel c) z n) ≤
          C * (2 * Real.sqrt d / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hR_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hcube_sub := unitCube_subset_closedBall_zero d
  have hC2 : ContDiff ℝ 2 (Function.uncurry (RadialBasis.maternC2Kernel c
      (E := EuclideanSpace ℝ (Fin d)))) :=
    RadialBasis.contDiff_maternC2Kernel c
  obtain ⟨L, hL, L₀, hL₀, hSmooth_ball⟩ :=
    isSmoothDiagonalKernel_of_contDiff_two_closedBall hC2 0 hR_pos
  have hSmooth_cube : IsSmoothDiagonalKernel (unitCube d) (RadialBasis.maternC2Kernel c) L L₀ :=
    ⟨⟨hL, fun j x hx y hy ↦ hSmooth_ball.1.2 j x (hcube_sub hx) y (hcube_sub hy)⟩,
      ⟨hL₀, fun x hx x' hx' y hy ↦
        hSmooth_ball.2.1.2 x (hcube_sub hx) x' (hcube_sub hx') y (hcube_sub hy)⟩,
      fun x hx y hy ↦ hSmooth_ball.2.2 x (hcube_sub hx) y (hcube_sub hy)⟩
  have hconv : Convex ℝ (unitCube d) := by
    intro x hx y hy a b ha hb hab j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc]
    exact ⟨by nlinarith [(hx j).1, (hy j).1], by nlinarith [(hx j).2, (hy j).2]⟩
  have hint : (interior (unitCube d)).Nonempty := by
    let center : EuclideanSpace ℝ (Fin d) :=
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
    refine ⟨center, mem_interior.mpr ⟨Metric.ball center (1 / 4), fun x hx j ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    have hcoord : |x j - (1 / 2 : ℝ)| ≤ dist x center := by
      have h1 : ‖(x - center) j‖ ≤ ‖x - center‖ := PiLp.norm_apply_le (x - center) j
      simpa [center, Real.norm_eq_abs, dist_eq_norm] using h1
    have hsub := abs_lt.mp (lt_of_le_of_lt hcoord (Metric.mem_ball.mp hx))
    simp only [mem_Icc]
    constructor <;> linarith
  refine ⟨Real.sqrt d * (2 * L + L₀ ^ 2 / 1), by positivity, fun n hn z hcp ↦ ?_⟩
  exact residualSupNorm_le_quadratic_of_completePivoting hd hn hconv hint hR_pos hcube_sub
    zero_lt_one (fun w _ ↦ by simp [RadialBasis.maternC2Kernel_self])
    ((RadialBasis.isStrictlyPosDefKernel_maternC2Kernel hc).comp_injective Subtype.val_injective)
    hSmooth_cube z hcp

/-- **Unconditional existence and $\mathcal{O}(n^{-2/d})$ convergence for Matérn-$\frac{3}{2}$**:
for any $d \ge 1$ and $c > 0$, there exist $C > 0$ and a complete-pivoting sequence $z$ for
`RadialBasis.maternC2Kernel c` on `unitCube d` achieving
$\|R_n\|_\infty \le C \left(\frac{2\sqrt{d}}{n^{1/d} - 1}\right)^2$ for every $n \ge 2$ and
$\|R_n\|_\infty = \mathcal{O}(n^{-2/d})$. -/
theorem maternC2Kernel_exists_completePivoting_bound {d : ℕ} (hd : 1 ≤ d)
    {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ z : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ n : ℕ, IsCompletePivoting (unitCube d) (RadialBasis.maternC2Kernel c) z n) ∧
      (∀ n ≥ 2, residualSupNorm (unitCube d)
        (choleskyResidual (RadialBasis.maternC2Kernel c) z n) ≤
        C * (2 * Real.sqrt d / ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) - 1)) ^ 2) ∧
      (fun n : ℕ ↦ residualSupNorm (unitCube d)
        (choleskyResidual (RadialBasis.maternC2Kernel c) z n)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hR_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hcube_sub := unitCube_subset_closedBall_zero d
  have hC2 : ContDiff ℝ 2 (Function.uncurry (RadialBasis.maternC2Kernel c
      (E := EuclideanSpace ℝ (Fin d)))) :=
    RadialBasis.contDiff_maternC2Kernel c
  have hK : Matrix.IsStrictlyPosDefKernel
      (fun a b : unitCube d ↦ RadialBasis.maternC2Kernel c a.1 b.1) :=
    (RadialBasis.isStrictlyPosDefKernel_maternC2Kernel hc).comp_injective Subtype.val_injective
  obtain ⟨z, hz⟩ := exists_isCompletePivoting_of_isCompact (isCompact_unitCube d)
    (unitCube_nonempty d) hK hC2.continuous.continuousOn
  obtain ⟨L, hL, L₀, hL₀, hSmooth_ball⟩ :=
    isSmoothDiagonalKernel_of_contDiff_two_closedBall hC2 0 hR_pos
  have hSmooth_cube : IsSmoothDiagonalKernel (unitCube d) (RadialBasis.maternC2Kernel c) L L₀ :=
    ⟨⟨hL, fun j x hx y hy ↦ hSmooth_ball.1.2 j x (hcube_sub hx) y (hcube_sub hy)⟩,
      ⟨hL₀, fun x hx x' hx' y hy ↦
        hSmooth_ball.2.1.2 x (hcube_sub hx) x' (hcube_sub hx') y (hcube_sub hy)⟩,
      fun x hx y hy ↦ hSmooth_ball.2.2 x (hcube_sub hx) y (hcube_sub hy)⟩
  have hconv : Convex ℝ (unitCube d) := by
    intro x hx y hy a b ha hb hab j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc]
    exact ⟨by nlinarith [(hx j).1, (hy j).1], by nlinarith [(hx j).2, (hy j).2]⟩
  have hint : (interior (unitCube d)).Nonempty := by
    let center : EuclideanSpace ℝ (Fin d) :=
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
    refine ⟨center, mem_interior.mpr ⟨Metric.ball center (1 / 4), fun x hx j ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    have hcoord : |x j - (1 / 2 : ℝ)| ≤ dist x center := by
      have h1 : ‖(x - center) j‖ ≤ ‖x - center‖ := PiLp.norm_apply_le (x - center) j
      simpa [center, Real.norm_eq_abs, dist_eq_norm] using h1
    have hsub := abs_lt.mp (lt_of_le_of_lt hcoord (Metric.mem_ball.mp hx))
    simp only [mem_Icc]
    constructor <;> linarith
  refine ⟨Real.sqrt d * (2 * L + L₀ ^ 2 / 1), by positivity, z, hz, fun n hn ↦ ?_, ?_⟩
  · exact residualSupNorm_le_quadratic_of_completePivoting hd hn hconv hint hR_pos hcube_sub
      zero_lt_one (fun w _ ↦ by simp [RadialBasis.maternC2Kernel_self]) hK hSmooth_cube z (hz n)
  · exact residualSupNorm_isBigO_quadratic_completePivoting hd hconv hint hR_pos hcube_sub
      zero_lt_one (fun w _ ↦ by simp [RadialBasis.maternC2Kernel_self]) hK hSmooth_cube z hz

end IntendedDomainExamples

/-! ### 4. Unconditional Witnesses for Sections 4 and 6 -/

section SectionWitnesses

/-- Canonical embedding $t \mapsto (t) \in \mathbb{R}^1$ used in Section 4 examples. -/
@[expose] noncomputable def r1Pt (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ t

private lemma r1Pt_injective : Function.Injective r1Pt := by
  intro a b hab
  exact congrFun (congrArg (WithLp.equiv 2 (Fin 1 → ℝ)) hab) 0

private lemma dist_r1Pt (a b : ℝ) : dist (r1Pt a) (r1Pt b) = |a - b| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [r1Pt, Real.sqrt_sq_eq_abs]

/-- Two-point domain $\{0, 1\} \subset \mathbb{R}^1$ used in Section 4 witnesses. -/
@[expose] noncomputable def twoPtDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {r1Pt 0, r1Pt 1}

/-- Alternating two-point pivot sequence $z_0 = 0, z_1 = 1, \dots \in \mathbb{R}^1$. -/
@[expose] noncomputable def twoPtSeq : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => r1Pt 0
  | 1 => r1Pt 1
  | _ => r1Pt 0

/-- **Unconditional witness for Corollary 4.1 (`residualSupNorm_le_of_globalMaxVol` and
`residualSupNorm_le_of_localMaxVol`)**:
on $\Omega = \{0, 1\} \subseteq \overline{B}(1/2, 1/2) \subset \mathbb{R}^1$ with kernel
$K(x, y) = \exp(-\|x - y\|)$, the two-point sequence $z_0 = 0, z_1 = 1$ satisfies both
`IsGlobalMaxVolPivots` and `IsLocalMaxVolPivots` for $n = 2$, yielding
$\|R_2\|_\infty \le \frac{8 \cdot 1 \cdot (1/2)}{2^{1/1} - 1}$. -/
theorem witness_globalMaxVol_and_localMaxVol :
    IsGlobalMaxVolPivots twoPtDomain (RadialBasis.maternC0Kernel 1) twoPtSeq 2 ∧
      IsLocalMaxVolPivots twoPtDomain (RadialBasis.maternC0Kernel 1) twoPtSeq 2 ∧
      residualSupNorm twoPtDomain
        (choleskyResidual (RadialBasis.maternC0Kernel 1) twoPtSeq 2) ≤
        8 * 1 * (1 / 2 : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) - 1) := by
  let K := RadialBasis.maternC0Kernel (E := EuclideanSpace ℝ (Fin 1)) (1 : ℝ)
  have hK : Matrix.IsStrictlyPosDefKernel (fun a b : twoPtDomain ↦ K a.1 b.1) :=
    (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel zero_lt_one).comp_injective
      Subtype.val_injective
  have hz_mem : ∀ k < 2, twoPtSeq k ∈ twoPtDomain := by
    intro k hk
    interval_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hinj : Set.InjOn twoPtSeq (Finset.range 2) := by
    intro a ha b hb hab
    have ha' : a < 2 := Finset.mem_range.mp ha
    have hb' : b < 2 := Finset.mem_range.mp hb
    interval_cases a <;> interval_cases b
    · rfl
    · have h01 := r1Pt_injective hab
      norm_num at h01
    · have h10 := r1Pt_injective hab
      norm_num at h10
    · rfl
  have hdet_z : 0 < (kernelGramMatrix K (fun i : Fin 2 ↦ twoPtSeq i)).det := by
    have hinj_fin : Function.Injective (fun i : Fin 2 ↦ (⟨twoPtSeq i,
      hz_mem i i.isLt⟩ : twoPtDomain)) := by
      intro i j hij
      exact Fin.ext (hinj (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt)
        (congrArg Subtype.val hij))
    exact (hK.posDef_of_injective hinj_fin).det_pos
  have hgmv : IsGlobalMaxVolPivots twoPtDomain K twoPtSeq 2 := by
    refine ⟨hz_mem, fun w hw ↦ ?_⟩
    by_cases hw01 : w 0 = w 1
    · have hrow : (kernelGramMatrix K w) 0 = (kernelGramMatrix K w) 1 := by
        ext j
        simp [kernelGramMatrix_apply, hw01]
      have hdet0 : (kernelGramMatrix K w).det = 0 :=
        Matrix.det_zero_of_row_eq (by decide) hrow
      rw [hdet0]
      exact hdet_z.le
    · have hw0 := hw 0
      have hw1 := hw 1
      simp only [twoPtDomain, Set.mem_insert_iff, Set.mem_singleton_iff] at hw0 hw1
      rcases hw0 with h0 | h0 <;> rcases hw1 with h1 | h1
      · exact (hw01 (h0.trans h1.symm)).elim
      · have hweq : w = fun i : Fin 2 ↦ twoPtSeq i := by
          ext i
          fin_cases i <;> simp [twoPtSeq, h0, h1]
        rw [hweq]
      · let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
        have hweq : w = (fun i : Fin 2 ↦ twoPtSeq i) ∘ e := by
          ext i
          fin_cases i <;> simp [twoPtSeq, e, h0, h1]
        have hsub : kernelGramMatrix K w =
            Matrix.reindex e.symm e.symm (kernelGramMatrix K (fun i : Fin 2 ↦ twoPtSeq i)) := by
          ext i j
          simp [hweq]
        rw [hsub, Matrix.det_reindex_self]
      · exact (hw01 (h0.trans h1.symm)).elim
  have hlmv : IsLocalMaxVolPivots twoPtDomain K twoPtSeq 2 := hgmv.isLocalMaxVolPivots
  have hΩ_ne : twoPtDomain.Nonempty := ⟨r1Pt 0, Or.inl rfl⟩
  have hΩ_sub : twoPtDomain ⊆ Metric.closedBall (r1Pt (1 / 2)) (1 / 2) := by
    rintro _ (rfl | rfl) <;> rw [Metric.mem_closedBall, dist_r1Pt] <;> norm_num
  exact ⟨hgmv, hlmv, residualSupNorm_le_of_globalMaxVol (le_refl 1) (le_refl 2)
    hΩ_ne (by norm_num) hΩ_sub hK (isDiagonalLipschitz_maternC0Kernel twoPtDomain zero_lt_one)
    twoPtSeq hinj hgmv⟩

/-- **Unconditional witness for Corollary 4.2 (`residualSupNorm_le_of_deltaCompletePivoting`) and
Section 4.3 discrete $\eta$-net grid maximization (`residualSupNorm_le_of_etaNet_gridMax`)**:
on $\Omega = \{0, 1\} \subseteq \overline{B}(1/2, 1/2) \subset \mathbb{R}^1$ with $K(x, y) =
\exp(-\|x - y\|)$ and $\delta = 1/2$, the sequence $z_0 = 0, z_1 = 1$ satisfies both
`IsDeltaCompletePivoting` and the $\eta$-net grid-maximization hypotheses for $n = 2$. -/
theorem witness_deltaCompletePivoting_and_etaNet_gridMax :
    IsDeltaCompletePivoting twoPtDomain (RadialBasis.maternC0Kernel 1) (1 / 2) twoPtSeq 2 ∧
      residualSupNorm twoPtDomain
        (choleskyResidual (RadialBasis.maternC0Kernel 1) twoPtSeq 2) ≤
        8 * 1 * (1 / 2 : ℝ) / ((1 / 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) - 1)) := by
  let K := RadialBasis.maternC0Kernel (E := EuclideanSpace ℝ (Fin 1)) (1 : ℝ)
  have hK : Matrix.IsStrictlyPosDefKernel (fun a b : twoPtDomain ↦ K a.1 b.1) :=
    (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel zero_lt_one).comp_injective
      Subtype.val_injective
  have hz_mem : ∀ k < 2, twoPtSeq k ∈ twoPtDomain := by
    intro k hk
    interval_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hinj : Set.InjOn twoPtSeq (Finset.range 2) := by
    intro a ha b hb hab
    have ha' : a < 2 := Finset.mem_range.mp ha
    have hb' : b < 2 := Finset.mem_range.mp hb
    interval_cases a <;> interval_cases b
    · rfl
    · have h01 := r1Pt_injective hab; norm_num at h01
    · have h10 := r1Pt_injective hab; norm_num at h10
    · rfl
  have hcp : IsCompletePivoting twoPtDomain K twoPtSeq 2 := by
    refine ⟨hz_mem, ?_⟩
    rintro k hk _ (rfl | rfl)
    · interval_cases k
      · simp [twoPtSeq, K, RadialBasis.maternC0Kernel_self]
      · simp only [twoPtSeq, choleskyResidual_succ, choleskyResidual_zero, K,
          RadialBasis.maternC0Kernel_self, div_one]
        have hle : RadialBasis.maternC0Kernel (1 : ℝ) (r1Pt 1) (r1Pt 0) *
            RadialBasis.maternC0Kernel (1 : ℝ) (r1Pt 0) (r1Pt 1) ≤ 1 := by
          simp only [RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def]
          have h1 : Real.exp (-(1 * ‖r1Pt 1 - r1Pt 0‖)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
          have h2 : Real.exp (-(1 * ‖r1Pt 0 - r1Pt 1‖)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
          nlinarith [Real.exp_pos (-(1 * ‖r1Pt 1 - r1Pt 0‖)),
            Real.exp_pos (-(1 * ‖r1Pt 0 - r1Pt 1‖))]
        linarith
    · interval_cases k
      · simp [twoPtSeq, K, RadialBasis.maternC0Kernel_self]
      · simp only [twoPtSeq, choleskyResidual_succ, choleskyResidual_zero, K,
          RadialBasis.maternC0Kernel_self, div_one]
        have hpos : 0 ≤ RadialBasis.maternC0Kernel (1 : ℝ) (r1Pt 1) (r1Pt 0) *
            RadialBasis.maternC0Kernel (1 : ℝ) (r1Pt 0) (r1Pt 1) := by
          simp only [RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def]
          positivity
        linarith
  have hdcp1 := hcp.isDeltaCompletePivoting hK
  have hdcp : IsDeltaCompletePivoting twoPtDomain K (1 / 2) twoPtSeq 2 := by
    refine ⟨hdcp1.1, fun k hk ↦ ?_⟩
    have hnonneg : 0 ≤ residualSupNorm twoPtDomain (choleskyResidual K twoPtSeq k) :=
      residualSupNorm_nonneg _ _
    linarith [hdcp1.2 k hk]
  let L_step : ℕ → ℝ := fun k ↦
    |choleskyResidual K twoPtSeq k (r1Pt 0) (r1Pt 0) -
      choleskyResidual K twoPtSeq k (r1Pt 0) (r1Pt 1)| +
    |choleskyResidual K twoPtSeq k (r1Pt 1) (r1Pt 1) -
      choleskyResidual K twoPtSeq k (r1Pt 1) (r1Pt 0)| + 1
  have hLip_step : ∀ k < 2,
    IsDiagonalLipschitz twoPtDomain (choleskyResidual K twoPtSeq k) (L_step k) := by
    intro k _
    refine ⟨by dsimp only [L_step]; positivity, ?_⟩
    rintro _ (rfl | rfl) _ (rfl | rfl)
    · simp only [sub_self, abs_zero, dist_self, mul_zero, le_refl]
    · rw [dist_r1Pt]
      norm_num
      dsimp only [L_step]
      linarith [abs_nonneg (choleskyResidual K twoPtSeq k (r1Pt 1) (r1Pt 1) -
        choleskyResidual K twoPtSeq k (r1Pt 1) (r1Pt 0))]
    · rw [dist_r1Pt]
      norm_num
      dsimp only [L_step]
      linarith [abs_nonneg (choleskyResidual K twoPtSeq k (r1Pt 0) (r1Pt 0) -
        choleskyResidual K twoPtSeq k (r1Pt 0) (r1Pt 1))]
    · simp only [sub_self, abs_zero, dist_self, mul_zero, le_refl]
  have hΩ_ne : twoPtDomain.Nonempty := ⟨r1Pt 0, Or.inl rfl⟩
  have hΩ_sub : twoPtDomain ⊆ Metric.closedBall (r1Pt (1 / 2)) (1 / 2) := by
    rintro _ (rfl | rfl) <;> rw [Metric.mem_closedBall, dist_r1Pt] <;> norm_num
  have hL_step_le : ∀ k < 2, L_step k ≤ 5 := by
    intro k hk
    have hdiag_le : ∀ x ∈ twoPtDomain,
        0 ≤ choleskyResidual K twoPtSeq k x x ∧ choleskyResidual K twoPtSeq k x x ≤ 1 := by
      intro x hx
      have hinj_k : Set.InjOn twoPtSeq (Finset.range k) :=
        hinj.mono (Finset.range_mono (by omega))
      have hz_k : ∀ j < k, twoPtSeq j ∈ twoPtDomain := fun j hj ↦ hz_mem j (by omega)
      refine ⟨choleskyResidual_diag_nonneg_on hK twoPtSeq k hinj_k hz_k hx, ?_⟩
      calc choleskyResidual K twoPtSeq k x x
          ≤ K x x := choleskyResidual_diag_anti_on hK twoPtSeq (Nat.zero_le k) hinj_k hz_k hx
        _ = 1 := RadialBasis.maternC0Kernel_self 1 x
    have hoff_le : ∀ x ∈ twoPtDomain, ∀ y ∈ twoPtDomain,
        |choleskyResidual K twoPtSeq k x y| ≤ 1 := by
      intro x hx y hy
      have hinj_k : Set.InjOn twoPtSeq (Finset.range k) :=
        hinj.mono (Finset.range_mono (by omega))
      have hz_k : ∀ j < k, twoPtSeq j ∈ twoPtDomain := fun j hj ↦ hz_mem j (by omega)
      calc |choleskyResidual K twoPtSeq k x y|
          ≤ Real.sqrt (choleskyResidual K twoPtSeq k x x * choleskyResidual K twoPtSeq k y y) :=
            abs_choleskyResidual_le_sqrt_mul_on hK twoPtSeq k hinj_k hz_k hx hy
        _ ≤ Real.sqrt (1 * 1) :=
            Real.sqrt_le_sqrt (mul_le_mul (hdiag_le x hx).2 (hdiag_le y hy).2
              (hdiag_le y hy).1 zero_le_one)
        _ = 1 := by norm_num
    have h1 := abs_sub_le (choleskyResidual K twoPtSeq k (r1Pt 0) (r1Pt 0)) 0
      (choleskyResidual K twoPtSeq k (r1Pt 0) (r1Pt 1))
    have h2 := abs_sub_le (choleskyResidual K twoPtSeq k (r1Pt 1) (r1Pt 1)) 0
      (choleskyResidual K twoPtSeq k (r1Pt 1) (r1Pt 0))
    simp only [sub_zero, zero_sub, abs_neg] at h1 h2
    have h00 := hoff_le (r1Pt 0) (Or.inl rfl) (r1Pt 0) (Or.inl rfl)
    have h01 := hoff_le (r1Pt 0) (Or.inl rfl) (r1Pt 1) (Or.inr rfl)
    have h11 := hoff_le (r1Pt 1) (Or.inr rfl) (r1Pt 1) (Or.inr rfl)
    have h10 := hoff_le (r1Pt 1) (Or.inr rfl) (r1Pt 0) (Or.inl rfl)
    dsimp only [L_step]
    linarith
  have hsup_ge : ∀ k < 2,
      (1 / 2 : ℝ) ≤ residualSupNorm twoPtDomain (choleskyResidual K twoPtSeq k) := by
    intro k hk
    have hbdd : BddAbove ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        |choleskyResidual K twoPtSeq k p.1 p.2|) '' (twoPtDomain ×ˢ twoPtDomain)) :=
      ((Set.Finite.insert (r1Pt 0) (Set.finite_singleton (r1Pt 1))).prod
        (Set.Finite.insert (r1Pt 0) (Set.finite_singleton (r1Pt 1))) |>.image _).bddAbove
    interval_cases k
    · have h1 := abs_apply_le_residualSupNorm hbdd (Or.inl rfl) (Or.inl rfl)
      have h00 : choleskyResidual K twoPtSeq 0 (r1Pt 0) (r1Pt 0) = 1 := by
        simp [K, RadialBasis.maternC0Kernel_self]
      rw [h00, abs_one] at h1; linarith
    · have h1 := abs_apply_le_residualSupNorm hbdd (Or.inr rfl) (Or.inr rfl)
      have h11_val : choleskyResidual K twoPtSeq 1 (r1Pt 1) (r1Pt 1) = 1 - Real.exp (-2) := by
        simp only [twoPtSeq, choleskyResidual_succ, choleskyResidual_zero, K,
          RadialBasis.maternC0Kernel_self, div_one, RadialBasis.maternC0Kernel_def,
          RadialBasis.maternC0Profile_def, ← dist_eq_norm, dist_r1Pt]
        norm_num; rw [← Real.exp_add]; norm_num
      have hexp2 : Real.exp (-2) ≤ 1 / 2 := by
        have hle : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      rw [h11_val, abs_of_nonneg (by linarith)] at h1; linarith
  have hbound := residualSupNorm_le_of_etaNet_gridMax (le_refl 1) (le_refl 2)
    hΩ_ne (by norm_num) hΩ_sub (by norm_num : (0 : ℝ) < 1 / 2) hK
    (isDiagonalLipschitz_maternC0Kernel twoPtDomain zero_lt_one)
    (fun _ ↦ twoPtDomain) (fun _ ↦ (1 / 100 : ℝ)) L_step twoPtSeq hinj
    (fun _ _ ↦ ⟨Subset.rfl, fun x hx ↦ ⟨x, hx, by simp⟩⟩)
    hz_mem (fun k hk y hy ↦ hcp.2 k hk y hy) hLip_step
    (fun k hk ↦ by have hL := hL_step_le k hk; have hS := hsup_ge k hk; linarith)
  exact ⟨hdcp, hbound⟩

/-- **Unconditional witness for Corollary 6.1 (`matrixCholeskyResidual_maxNorm_le`)**:
for the $3 \times 3$ symmetric positive definite Kac--Murdock--Szegő matrix
$A_{i, j} = \exp(-|i - j|)$ ($0 \le i, j < 3$), $G_A > 0$ and the pivot sequence $p_0 = 0, p_1 = 2$
satisfies complete pivoting for $n = 2$, yielding
$$\|A - A_2\|_{\max} \le \frac{4(3 - 1)G_A}{2 - 1}.$$ -/
theorem witness_matrixCholeskyResidual_bound :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (p : ℕ → Fin 3),
      A.PosDef ∧ 0 < discreteDiagLipConst A ∧
      IsCompletePivoting (Set.univ : Set (Fin 3)) (fun a b ↦ A a b) p 2 ∧
      matrixMaxNorm (matrixCholeskyResidual A p 2) ≤
        4 * ((3 : ℝ) - 1) * discreteDiagLipConst A / ((2 : ℝ) - 1) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    kernelGramMatrix (RadialBasis.maternC0Kernel (1 : ℝ)) (fun i : Fin 3 ↦ finToEuclidean i)
  let p : ℕ → Fin 3
    | 0 => 0
    | 1 => 2
    | _ => 1
  have hA : A.PosDef :=
    (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel zero_lt_one).posDef_of_injective
      finToEuclidean_injective
  have hA_entry : ∀ i j : Fin 3, A i j = Real.exp (-|(i : ℝ) - (j : ℝ)|) := by
    intro i j
    dsimp only [A]
    rw [kernelGramMatrix_apply, RadialBasis.maternC0Kernel_def,
      RadialBasis.maternC0Profile_def, ← dist_eq_norm, dist_finToEuclidean, one_mul]
  have hG : 0 < discreteDiagLipConst A := by
    have h01 : |A 0 0 - A 0 1| ≤
        discreteDiagLipConst A * |((0 : Fin 3) : ℝ) - ((1 : Fin 3) : ℝ)| :=
      abs_diag_sub_le_discreteDiagLipConst A 0 1
    rw [hA_entry 0 0, hA_entry 0 1] at h01
    norm_num at h01
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [abs_of_pos (sub_pos.mpr hexp_lt)] at h01
    linarith
  have hexp_sq1 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  have hexp_sq2 : Real.exp (-2) * Real.exp (-2) = Real.exp (-4) := by
    rw [← Real.exp_add]
    norm_num
  have hcp : IsCompletePivoting (Set.univ : Set (Fin 3)) (fun a b ↦ A a b) p 2 := by
    refine ⟨fun _ _ ↦ Set.mem_univ _, fun k hk i _ ↦ ?_⟩
    interval_cases k
    · simp only [choleskyResidual_zero, p, hA_entry]
      fin_cases i <;> norm_num
    · simp only [choleskyResidual_succ, choleskyResidual_zero, p, hA_entry]
      fin_cases i
      · simp [hexp_sq2, Real.exp_le_one_iff]
      · norm_num
        rw [hexp_sq1, hexp_sq2]
        linarith [Real.exp_le_exp.mpr (by norm_num : (-4 : ℝ) ≤ -2)]
      · simp
  exact ⟨A, p, hA, hG, hcp,
    matrixCholeskyResidual_maxNorm_le hA p hcp (by decide) (by decide)⟩

/-- **Unconditional witness for Sections 6.2 and 6.3
(`gprPosteriorCov_supNorm_le_of_completePivoting` and `powerFunction_sq_supNorm_le_of_pGreedy`)**:
for $K(x, y) = \exp(-\|x - y\|)$ on $\Omega = [0, 1]^1$, there exists a sequence $z$ of pairwise
distinct pivots that is simultaneously complete-pivoting and P-greedy at every step $n$, so
both the Gaussian process posterior covariance supremum norm and the squared RKHS power function
supremum norm are bounded by $\frac{8}{n - 1}$ for all $n \ge 2$. -/
theorem witness_gprPosteriorCov_and_pGreedy :
    ∃ z : ℕ → EuclideanSpace ℝ (Fin 1),
      Function.Injective z ∧
      (∀ n : ℕ, IsCompletePivoting (unitCube 1) (RadialBasis.maternC0Kernel 1) z n) ∧
      (∀ n ≥ 2,
        residualSupNorm (unitCube 1)
          (gprPosteriorCov (RadialBasis.maternC0Kernel 1) (fun i : Fin n ↦ z i)) ≤
          8 / ((n : ℝ) - 1)) ∧
      (∀ n ≥ 2,
        let : DecidablePred (· ∈ unitCube 1) := Classical.decPred _
        let hK : Matrix.IsStrictlyPosDefKernel
            (fun a b : unitCube 1 ↦ RadialBasis.maternC0Kernel 1 a.1 b.1) :=
          (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel zero_lt_one).comp_injective
            Subtype.val_injective
        let : RKHS ℝ hK.posSemidef.KolmogorovSpace (unitCube 1) ℝ := hK.posSemidef.rkhs
        ∀ hz : ∀ k < n, z k ∈ unitCube 1,
          residualSupNorm (unitCube 1) (fun x _ ↦
            if hx : x ∈ unitCube 1 then
              (RKHS.powerFunction hK.posSemidef.KolmogorovSpace
                (fun i : Fin n ↦ ⟨z i, hz i i.isLt⟩) ⟨x, hx⟩) ^ 2
            else 0) ≤
          8 / ((n : ℝ) - 1)) := by
  let K := RadialBasis.maternC0Kernel (E := EuclideanSpace ℝ (Fin 1)) (1 : ℝ)
  have hK : Matrix.IsStrictlyPosDefKernel (fun a b : unitCube 1 ↦ K a.1 b.1) :=
    (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel zero_lt_one).comp_injective
      Subtype.val_injective
  have hsub : unitCube 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simpa using unitCube_subset_closedBall_zero 1
  obtain ⟨z, hz, _, _⟩ := maternC0Kernel_exists_completePivoting_bound
    (le_refl 1) (isCompact_unitCube 1) (unitCube_nonempty 1) zero_lt_one hsub zero_lt_one
  have hcube_inf : (unitCube 1).Infinite := by
    have hinj_r1 : Function.Injective r1Pt := r1Pt_injective
    have himg : r1Pt '' Set.Icc (0 : ℝ) 1 ⊆ unitCube 1 := by
      rintro _ ⟨t, ht, rfl⟩ j
      fin_cases j
      exact ht
    exact (Set.Icc_infinite (zero_lt_one (α := ℝ))).image hinj_r1.injOn |>.mono himg
  have hinj_z : Function.Injective z := by
    intro a b hab
    have hlt : a < max a b + 1 := Nat.lt_succ_of_le (le_max_left a b)
    have hlt' : b < max a b + 1 := Nat.lt_succ_of_le (le_max_right a b)
    exact (hz (max a b + 1)).injOn_of_infinite hcube_inf hK
      (Finset.mem_range.mpr hlt) (Finset.mem_range.mpr hlt') hab
  refine ⟨z, hinj_z, hz, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have hgp := gprPosteriorCov_supNorm_le_of_completePivoting (le_refl 1) hn
      (unitCube_nonempty 1) zero_lt_one hsub hK
      (isDiagonalLipschitz_maternC0Kernel (unitCube 1) zero_lt_one) z (hz n) hinj_z.injOn
    simp only [Nat.cast_one, div_one, Real.rpow_one, mul_one] at hgp
    exact hgp
  · intro _ _ _ hz_n
    let : DecidablePred (· ∈ unitCube 1) := Classical.decPred _
    have hpg : IsPGreedyPivots (unitCube 1) hK z n :=
      (isPGreedyPivots_iff_isCompletePivoting (unitCube 1) hK z n hinj_z.injOn).mpr (hz n)
    have hpf := powerFunction_sq_supNorm_le_of_pGreedy (le_refl 1) hn
      (unitCube_nonempty 1) zero_lt_one hsub hK
      (isDiagonalLipschitz_maternC0Kernel (unitCube 1) zero_lt_one) z hpg hinj_z.injOn
    simp only [Nat.cast_one, div_one, Real.rpow_one, mul_one] at hpf
    exact hpf

end SectionWitnesses

/-! ### 5. Counterexamples to Source Statement Discrepancies -/

section StatementCounterexamples

private noncomputable def finMatrixExtend {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 1))
    (A : Matrix (Fin m) (Fin m) ℝ) (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (if hx : ∃ i : Fin m, pts i = x then
    if hy : ∃ j : Fin m, pts j = y then A hx.choose hy.choose else 0
  else 0) + (if x = y ∧ x ∉ Set.range pts then 1 else 0)

private lemma finMatrixExtend_apply {m : ℕ} {pts : Fin m → EuclideanSpace ℝ (Fin 1)}
    (hpts : Function.Injective pts) (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    finMatrixExtend pts A (pts i) (pts j) = A i j := by
  have hx : ∃ a : Fin m, pts a = pts i := ⟨i, rfl⟩
  have hy : ∃ b : Fin m, pts b = pts j := ⟨j, rfl⟩
  have h2 : (if pts i = pts j ∧ pts i ∉ Set.range pts then (1 : ℝ) else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ (h.2 ⟨i, rfl⟩).elim
  dsimp only [finMatrixExtend]
  rw [h2, add_zero, dite_eq_left hx, dite_eq_left hy]
  congr 1
  · exact hpts hx.choose_spec
  · exact hpts hy.choose_spec

private lemma finMatrixExtend_mem_notMem {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 1))
    (A : Matrix (Fin m) (Fin m) ℝ) {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Set.range pts) (hy : y ∉ Set.range pts) :
    finMatrixExtend pts A x y = 0 := by
  have hy' : ¬ ∃ j : Fin m, pts j = y := hy
  simp [finMatrixExtend, hy', hx]

private lemma finMatrixExtend_notMem_mem {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 1))
    (A : Matrix (Fin m) (Fin m) ℝ) {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ Set.range pts) (hy : y ∈ Set.range pts) :
    finMatrixExtend pts A x y = 0 := by
  have hx' : ¬ ∃ i : Fin m, pts i = x := hx
  have hne : x ≠ y := fun hxy ↦ hx (hxy ▸ hy)
  simp [finMatrixExtend, hx', hne]

private lemma finMatrixExtend_notMem {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 1))
    (A : Matrix (Fin m) (Fin m) ℝ) {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ Set.range pts) :
    finMatrixExtend pts A x y = if x = y then 1 else 0 := by
  have hx' : ¬ ∃ i : Fin m, pts i = x := hx
  simp [finMatrixExtend, hx']

private lemma isStrictlyPosDefKernel_finMatrixExtend {m : ℕ}
    {pts : Fin m → EuclideanSpace ℝ (Fin 1)} (hpts : Function.Injective pts)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    Matrix.IsStrictlyPosDefKernel (finMatrixExtend pts A) := by
  classical
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ Set.range pts
    · obtain ⟨i, rfl⟩ := hx
      by_cases hy : y ∈ Set.range pts
      · obtain ⟨j, rfl⟩ := hy
        rw [finMatrixExtend_apply hpts, finMatrixExtend_apply hpts]
        simpa using hA.isHermitian.apply j i
      · rw [finMatrixExtend_mem_notMem pts A ⟨i, rfl⟩ hy,
          finMatrixExtend_notMem_mem pts A hy ⟨i, rfl⟩]
    · by_cases hy : y ∈ Set.range pts
      · rw [finMatrixExtend_notMem_mem pts A hx hy,
          finMatrixExtend_mem_notMem pts A hy hx]
      · rw [finMatrixExtend_notMem pts A hx, finMatrixExtend_notMem pts A hy]
        simp [eq_comm]
  · intro N u hu c hc
    let P : Fin (N + 1) → Prop := fun a ↦ u a ∈ Set.range pts
    let S₁ : Finset (Fin (N + 1)) := Finset.univ.filter P
    let S₂ : Finset (Fin (N + 1)) := Finset.univ.filter fun a ↦ ¬ P a
    have hsplit :
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          c a * c b * finMatrixExtend pts A (u a) (u b)) =
        (∑ a ∈ S₁, ∑ b ∈ S₁, c a * c b * finMatrixExtend pts A (u a) (u b)) +
          ∑ a ∈ S₂, (c a) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      congr 1
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hpa : P a := (Finset.mem_filter.mp ha).2
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
        have hzero : (∑ b ∈ S₂, c a * c b * finMatrixExtend pts A (u a) (u b)) = 0 := by
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          simp [finMatrixExtend_mem_notMem pts A hpa (Finset.mem_filter.mp hb).2]
        rw [hzero, add_zero]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hpa : ¬ P a := (Finset.mem_filter.mp ha).2
        have hterm : ∀ b : Fin (N + 1),
            c a * c b * finMatrixExtend pts A (u a) (u b) = if a = b then (c a) ^ 2 else 0 := by
          intro b
          rw [finMatrixExtend_notMem pts A hpa]
          split_ifs with h1 h2 h2
          · subst h2; ring
          · exact (h2 (hu h1)).elim
          · exact (h1 (h2 ▸ rfl)).elim
          · ring
        simp [hterm]
    let φ : S₁ → Fin m := fun a ↦ (Finset.mem_filter.mp a.2).2.choose
    have hφ_spec : ∀ a : S₁, pts (φ a) = u a.1 :=
      fun a ↦ (Finset.mem_filter.mp a.2).2.choose_spec
    have hφ_inj : Function.Injective φ := fun a b hab ↦
      Subtype.ext (hu (by rw [← hφ_spec a, ← hφ_spec b, hab]))
    have hS₁_rewrite :
        (∑ a ∈ S₁, ∑ b ∈ S₁, c a * c b * finMatrixExtend pts A (u a) (u b)) =
        star (fun a : S₁ ↦ c a.1) ⬝ᵥ ((A.submatrix φ φ) *ᵥ fun a : S₁ ↦ c a.1) := by
      rw [← Finset.sum_coe_sort S₁
        (fun a ↦ ∑ b ∈ S₁, c a * c b * finMatrixExtend pts A (u a) (u b))]
      simp_rw [← Finset.sum_coe_sort S₁ (fun b ↦ c _ * c b * finMatrixExtend pts A (u _) (u b))]
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← hφ_spec a, ← hφ_spec b, finMatrixExtend_apply hpts]
      ring
    have hS₁_nonneg :
        0 ≤ ∑ a ∈ S₁, ∑ b ∈ S₁, c a * c b * finMatrixExtend pts A (u a) (u b) := by
      rw [hS₁_rewrite]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA.submatrix hφ_inj).posSemidef).2 _
    have hS₂_nonneg : 0 ≤ ∑ a ∈ S₂, (c a) ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg (c a)
    rw [hsplit]
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hc
    by_cases hp₀ : P a₀
    · have ha₀_S₁ : a₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hp₀⟩
      have hc₁_ne : (fun a : S₁ ↦ c a.1) ≠ 0 := fun h0 ↦ ha₀ (congrFun h0 ⟨a₀, ha₀_S₁⟩)
      have hS₁_pos :
          0 < ∑ a ∈ S₁, ∑ b ∈ S₁, c a * c b * finMatrixExtend pts A (u a) (u b) := by
        rw [hS₁_rewrite]
        exact (Matrix.posDef_iff_dotProduct_mulVec.mp (hA.submatrix hφ_inj)).2 hc₁_ne
      linarith
    · have ha₀_S₂ : a₀ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hp₀⟩
      have hS₂_pos : 0 < ∑ a ∈ S₂, (c a) ^ 2 :=
        Finset.sum_pos' (fun a _ ↦ sq_nonneg (c a)) ⟨a₀, ha₀_S₂, sq_pos_of_ne_zero ha₀⟩
      linarith

private noncomputable def ce1Pts : Fin 4 → EuclideanSpace ℝ (Fin 1)
  | ⟨0, _⟩ => r1Pt 0
  | ⟨1, _⟩ => r1Pt (1 / 16)
  | ⟨2, _⟩ => r1Pt (1 / 8)
  | ⟨3, _⟩ => r1Pt 1

private noncomputable def ce1Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match (i : ℕ), (j : ℕ) with
    | 0, 0 | 1, 1 | 2, 2 => 1
    | 3, 3 => 1 / 100
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 15 / 16
    | 0, 2 | 2, 0 => 7 / 8
    | _, _ => 0

private lemma ce1Mat_posDef : ce1Mat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ce1Mat]
  · have hquad :
        star v ⬝ᵥ (ce1Mat *ᵥ v) =
          (v 0 + (15 / 16 : ℝ) * v 1 + (7 / 8 : ℝ) * v 2) ^ 2 +
            (31 / 256 : ℝ) * (v 1 + (30 / 31 : ℝ) * v 2) ^ 2 +
            (15 / 124 : ℝ) * v 2 ^ 2 + (1 / 100 : ℝ) * v 3 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, ce1Mat]
      ring
    rw [hquad]
    have h0 : 0 ≤ (v 0 + (15 / 16 : ℝ) * v 1 + (7 / 8 : ℝ) * v 2) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (31 / 256 : ℝ) * (v 1 + (30 / 31 : ℝ) * v 2) ^ 2 := by positivity
    have h2 : 0 ≤ (15 / 124 : ℝ) * v 2 ^ 2 := by positivity
    have h3 : 0 ≤ (1 / 100 : ℝ) * v 3 ^ 2 := by positivity
    by_contra hle
    push Not at hle
    have hs0 : v 0 + (15 / 16 : ℝ) * v 1 + (7 / 8 : ℝ) * v 2 = 0 := by nlinarith
    have hs1 : v 1 + (30 / 31 : ℝ) * v 2 = 0 := by nlinarith
    have hs2 : v 2 = 0 := by nlinarith
    have hs3 : v 3 = 0 := by nlinarith
    apply hv
    ext i
    fin_cases i <;> simp at * <;> linarith

/-- **Counterexample to the complete-pivoting fill-distance claim (`main.tex:312-315, 544`)**:
there exist a nonempty compact set $\Omega \subseteq \overline{B}(c, R) \subset \mathbb{R}^1$
($R = 1/2$), a strictly positive definite kernel $K$ satisfying `IsDiagonalLipschitz Ω K L`
($L = 2$), and a complete-pivoting sequence $z$ for $n = 3$ steps whose pivot set
$Z_3 = \{z_0, z_1, z_2\}$ has fill distance
$$h_{Z_3, \Omega} \ge \frac{7}{8} > \frac{1}{2} = \frac{2R}{3^{1/1} - 1}.$$ -/
theorem completePivoting_fillDistance_counterexample :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (c : EuclideanSpace ℝ (Fin 1)) (R L : ℝ)
      (K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (z : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsCompact Ω ∧ Ω.Nonempty ∧ 0 < R ∧ Ω ⊆ Metric.closedBall c R ∧
        Matrix.IsStrictlyPosDefKernel K ∧ IsDiagonalLipschitz Ω K L ∧
        IsCompletePivoting Ω K z 3 ∧
        2 * R / ((3 : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) - 1) <
          Metric.fillDistance (z '' (Finset.range 3 : Set ℕ)) Ω := by
  have hpts_inj : Function.Injective ce1Pts := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [ce1Pts] at hab ⊢
    all_goals
      have hval := r1Pt_injective hab
      norm_num at hval
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.range ce1Pts
  let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    finMatrixExtend ce1Pts ce1Mat
  let z : ℕ → EuclideanSpace ℝ (Fin 1)
    | 0 => ce1Pts 0
    | 1 => ce1Pts 2
    | 2 => ce1Pts 1
    | _ => ce1Pts 3
  have hK_entry : ∀ i j : Fin 4, K (ce1Pts i) (ce1Pts j) = ce1Mat i j :=
    finMatrixExtend_apply hpts_inj ce1Mat
  have hΩ_ne : Ω.Nonempty := ⟨ce1Pts 0, ⟨0, rfl⟩⟩
  have hΩ_comp : IsCompact Ω := (Set.finite_range ce1Pts).isCompact
  have hΩ_sub : Ω ⊆ Metric.closedBall (r1Pt (1 / 2)) (1 / 2) := by
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall]
    fin_cases i <;> simp [ce1Pts, dist_r1Pt] <;> norm_num
  have hLip : IsDiagonalLipschitz Ω K 2 := by
    refine ⟨by norm_num, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hK_entry, hK_entry]
    fin_cases i <;> fin_cases j <;> simp [ce1Pts, ce1Mat, dist_r1Pt] <;> norm_num
  have hR0 : ∀ i j : Fin 4, choleskyResidual K z 0 (ce1Pts i) (ce1Pts j) = ce1Mat i j := by
    intro i j; exact hK_entry i j
  have hcp : IsCompletePivoting Ω K z 3 := by
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · interval_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro k hk _ ⟨i, rfl⟩
      interval_cases k
      · simp only [z, hR0]
        fin_cases i <;> simp [ce1Mat]; norm_num
      · simp only [choleskyResidual_succ, z, hR0]
        fin_cases i <;> simp [ce1Mat] <;> norm_num
      · simp only [choleskyResidual_succ, z, hR0]
        fin_cases i <;> simp [ce1Mat] <;> norm_num
  refine ⟨Ω, r1Pt (1 / 2), 1 / 2, 2, K, z, hΩ_comp, hΩ_ne, by norm_num, hΩ_sub,
    isStrictlyPosDefKernel_finMatrixExtend hpts_inj ce1Mat_posDef, hLip, hcp, ?_⟩
  have hbound_val : 2 * ((1 : ℝ) / 2) / ((3 : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) - 1) = 1 / 2 := by
    simp only [Nat.cast_one, div_one, Real.rpow_one]
    norm_num
  rw [hbound_val]
  have hinf_le : (7 / 8 : ℝ) ≤
      Metric.infDist (ce1Pts 3) (z '' (Finset.range 3 : Set ℕ)) := by
    have hZ_ne : (z '' (Finset.range 3 : Set ℕ)).Nonempty :=
      ⟨z 0, ⟨0, Finset.mem_coe.mpr (by decide), rfl⟩⟩
    refine (Metric.le_infDist hZ_ne).mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    have hk3 : k < 3 := Finset.mem_range.mp (Finset.mem_coe.mp hk)
    interval_cases k <;> simp [z, ce1Pts, dist_r1Pt] <;> norm_num
  have hfill_ge : (7 / 8 : ℝ) ≤
      Metric.fillDistance (z '' (Finset.range 3 : Set ℕ)) Ω :=
    hinf_le.trans (Metric.le_fillDistance_of_mem hΩ_comp.isBounded ⟨3, rfl⟩)
  linarith

private noncomputable def ce2Pts : Fin 3 → EuclideanSpace ℝ (Fin 1)
  | ⟨0, _⟩ => r1Pt (-10)
  | ⟨1, _⟩ => r1Pt 0
  | ⟨2, _⟩ => r1Pt 1

private noncomputable def ce2Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match (i : ℕ), (j : ℕ) with
    | 0, 0 | 1, 1 | 2, 2 => 10000
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 9999
    | 0, 2 | 2, 0 => 99961 / 10
    | _, _ => 0

private lemma ce2Mat_posDef : ce2Mat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ce2Mat]
  · have hquad :
        star v ⬝ᵥ (ce2Mat *ᵥ v) =
          10000 * (v 0 + (9999 / 10000 : ℝ) * v 1 + (99961 / 100000 : ℝ) * v 2) ^ 2 +
            (19999 / 10000 : ℝ) * (v 1 + (389961 / 199990 : ℝ) * v 2) ^ 2 +
            (19461 / 99995 : ℝ) * v 2 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ce2Mat]
      ring
    rw [hquad]
    have h0 : 0 ≤ 10000 * (v 0 + (9999 / 10000 : ℝ) * v 1 + (99961 / 100000 : ℝ) * v 2) ^ 2 := by
      positivity
    have h1 : 0 ≤ (19999 / 10000 : ℝ) * (v 1 + (389961 / 199990 : ℝ) * v 2) ^ 2 := by positivity
    have h2 : 0 ≤ (19461 / 99995 : ℝ) * v 2 ^ 2 := by positivity
    by_contra hle
    push Not at hle
    have hs0 : v 0 + (9999 / 10000 : ℝ) * v 1 + (99961 / 100000 : ℝ) * v 2 = 0 := by nlinarith
    have hs1 : v 1 + (389961 / 199990 : ℝ) * v 2 = 0 := by nlinarith
    have hs2 : v 2 = 0 := by nlinarith
    apply hv
    ext i
    fin_cases i <;> simp at * <;> linarith

/-- **Counterexample to the discrete-pivoting grid-capture inequality (`main.tex:401, 405`)**:
on $\Omega = \{-10, 0, 1\} \subset \mathbb{R}^1$ with $1$-net $G = \{-10, 0\}$, $L = 1$, and
$z_0 = -10$, there exists a strictly positive definite kernel $K$ satisfying
`IsDiagonalLipschitz Ω K 1` such that
$$\max_{y \in G} \bigl(4 L \eta + R_1(y, y)\bigr) = \frac{59999}{10000} <
  \frac{7798479}{1000000} \le \|R_1\|_\infty.$$ -/
theorem discretePivoting_gridCapture_counterexample :
    ∃ (Ω G : Set (EuclideanSpace ℝ (Fin 1)))
      (K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (z : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsEtaNet G Ω 1 ∧ Matrix.IsStrictlyPosDefKernel K ∧ IsDiagonalLipschitz Ω K 1 ∧
        z 0 ∈ Ω ∧
        (∀ y ∈ G,
          4 * 1 * 1 + choleskyResidual K z 1 y y <
            residualSupNorm Ω (choleskyResidual K z 1)) := by
  have hpts_inj : Function.Injective ce2Pts := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [ce2Pts] at hab ⊢
    all_goals
      have hval := r1Pt_injective hab
      norm_num at hval
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.range ce2Pts
  let G : Set (EuclideanSpace ℝ (Fin 1)) := {ce2Pts 0, ce2Pts 1}
  let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    finMatrixExtend ce2Pts ce2Mat
  let z : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ ce2Pts 0
  have hK_entry : ∀ i j : Fin 3, K (ce2Pts i) (ce2Pts j) = ce2Mat i j :=
    finMatrixExtend_apply hpts_inj ce2Mat
  have hnet : IsEtaNet G Ω 1 := by
    refine ⟨?_, ?_⟩
    · rintro y (rfl | rfl) <;> exact ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨ce2Pts 0, Or.inl rfl, by simp⟩
      · exact ⟨ce2Pts 1, Or.inr rfl, by simp⟩
      · exact ⟨ce2Pts 1, Or.inr rfl, by simp [ce2Pts, dist_r1Pt]⟩
  have hLip : IsDiagonalLipschitz Ω K 1 := by
    refine ⟨zero_lt_one, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hK_entry, hK_entry]
    fin_cases i <;> fin_cases j <;> simp [ce2Pts, ce2Mat, dist_r1Pt] <;> norm_num
  have hR1_00 : choleskyResidual K z 1 (ce2Pts 0) (ce2Pts 0) = 0 := by
    simp only [choleskyResidual_succ, choleskyResidual_zero, z, hK_entry]; norm_num [ce2Mat]
  have hR1_11 : choleskyResidual K z 1 (ce2Pts 1) (ce2Pts 1) = 19999 / 10000 := by
    simp only [choleskyResidual_succ, choleskyResidual_zero, z, hK_entry]; norm_num [ce2Mat]
  have hR1_22 : choleskyResidual K z 1 (ce2Pts 2) (ce2Pts 2) = 7798479 / 1000000 := by
    simp only [choleskyResidual_succ, choleskyResidual_zero, z, hK_entry]; norm_num [ce2Mat]
  have hbdd : BddAbove
      ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        |choleskyResidual K z 1 p.1 p.2|) '' (Ω ×ˢ Ω)) :=
    ((Set.finite_range ce2Pts).prod (Set.finite_range ce2Pts) |>.image _).bddAbove
  have hsup_ge : (7798479 / 1000000 : ℝ) ≤ residualSupNorm Ω (choleskyResidual K z 1) := by
    have h1 := abs_apply_le_residualSupNorm hbdd ⟨2, rfl⟩ ⟨2, rfl⟩
    rw [hR1_22, abs_of_pos (by norm_num)] at h1
    exact h1
  refine ⟨Ω, G, K, z, hnet, isStrictlyPosDefKernel_finMatrixExtend hpts_inj ce2Mat_posDef,
    hLip, ⟨0, rfl⟩, fun y hyG ↦ ?_⟩
  rcases hyG with rfl | rfl
  · rw [hR1_00]; linarith
  · rw [hR1_11]; linarith

end StatementCounterexamples

end Papers.arxiv_2509_13582
