module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, M. Mursaleen,
   "Neural Network Operator-Based Fractal Approximation: Smoothness Preservation and Convergence
   Analysis", arXiv:2505.06229 (v2), https://arxiv.org/abs/2505.06229. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Smoothness
public import Papers.arxiv_2505_06229.BarnsleyHarrington
public import Papers.arxiv_2505_06229.SigmoidalKernel
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Smooth Fractal Approximation via Four-Layer Neural Network Operators

Formalizes Section 6 (four-layer operator $S_{n,r,\rho}$ and Theorem 6.2, lines 723–791) of
Bhat, Khan, and Mursaleen (`arXiv:2505.06229v2`), establishing:
1. The four-layer Hermite-type neural network interpolation operator $S_{n,r,\rho}(f, x)$
   (denoted $S_{n,r,\sigma}(f, x)$ below) introduced by Qian et al., its $C^r$-regularity,
   vanishing of all derivatives of $\xi$ (denoted $\psi$ on lines 739–743 of the v2 source) at
   $0$ up to order $r$, and exact Hermite interpolation of $f^{(s)}(x_l)$ at every uniform node
   $x_l$.
2. Theorem 6.2: for $f \in C^r[a, b]$, $\rho \in \mathcal{A}(m)$ with
   $\xi \in C^r(\mathbb{R})$, uniform partition $\Delta = \{x_0, \dots, x_N\}$ ($N \ge 1$), and
   $|\alpha_i| < 1 / N^r$, the $\alpha$-fractal interpolation function $f^\alpha$ with base
   function $S_{n,r,\rho}(f, \cdot)$ satisfies the Barnsley–Harrington derivative join-up
   condition up to order $r$, hence belongs to $C^r[a, b]$ and interpolates all derivatives
   $f^{(k)}(x_m)$ ($0 \le k \le r$) at the partition nodes.
3. A concrete $C^\infty$ sigmoidal activation witness in $\mathcal{A}(m)$ built from
   `Real.smoothTransition` and a non-degenerate $r = 2, N = 3, n = 2$ instantiation of Theorem 6.2.

## Main declarations

- Four-layer operator: `Papers.arxiv_2505_06229.hermiteKernel`,
  `Papers.arxiv_2505_06229.hermiteWeight`, `Papers.arxiv_2505_06229.fourLayerNNInterpEval`,
  `Papers.arxiv_2505_06229.contDiff_hermiteKernel`,
  `Papers.arxiv_2505_06229.contDiff_fourLayerNNInterpEval`,
  `Papers.arxiv_2505_06229.iteratedDeriv_sigmoidalKernel_zero_of_pos`,
  `Papers.arxiv_2505_06229.iteratedDeriv_hermiteKernel_zero`,
  `Papers.arxiv_2505_06229.iteratedDeriv_hermiteKernel_two_mul_int_ne`,
  `Papers.arxiv_2505_06229.iteratedDerivWithin_fourLayerNNInterpEval_node`.
- Theorem 6.2 & witness: `Papers.arxiv_2505_06229.fifScaleCoeff_uniformPartition`,
  `Papers.arxiv_2505_06229.abs_lt_fifScaleCoeff_pow_uniform`,
  `Papers.arxiv_2505_06229.fourLayerNNInterpEval_uniformPartition_zero`,
  `Papers.arxiv_2505_06229.fourLayerNNInterpEval_uniformPartition_last`,
  `Papers.arxiv_2505_06229.smoothNNAlphaFractalVertical`,
  `Papers.arxiv_2505_06229.smoothNNAlphaFractalFun`,
  `Papers.arxiv_2505_06229.isFIFSmoothJoined_smoothNNAlphaFractal`,
  `Papers.arxiv_2505_06229.smoothNNAlphaFractal_contDiffOn`,
  `Papers.arxiv_2505_06229.smoothNNAlphaFractal_iteratedDerivWithin_eq`,
  `Papers.arxiv_2505_06229.smoothNNAlphaFractal_iteratedDerivWithin_node`,
  `Papers.arxiv_2505_06229.smoothSigmoidal`,
  `Papers.arxiv_2505_06229.inSigmoidalClass_smoothSigmoidal`,
  `Papers.arxiv_2505_06229.contDiff_sigmoidalKernel_smoothSigmoidal`,
  `Papers.arxiv_2505_06229.exists_nondegenerate_smoothNNAlphaFractal_witness`.

## Source correspondence

- `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`, Section 6,
  lines 723–791; note that the kernel $\xi$ from Eq. (1) is denoted $\psi$ on
  lines 739–743): `Papers.arxiv_2505_06229.uniformPartition` (reused from
  `SigmoidalKernel.lean`), `Papers.arxiv_2505_06229.hermiteKernel`,
  `Papers.arxiv_2505_06229.hermiteWeight`, `Papers.arxiv_2505_06229.fourLayerNNInterpEval`,
  `Papers.arxiv_2505_06229.smoothNNAlphaFractalVertical`,
  `Papers.arxiv_2505_06229.smoothNNAlphaFractalFun`,
  `Papers.arxiv_2505_06229.isFIFSmoothJoined_smoothNNAlphaFractal`,
  `Papers.arxiv_2505_06229.smoothNNAlphaFractal_contDiffOn`,
  `Papers.arxiv_2505_06229.smoothNNAlphaFractal_iteratedDerivWithin_eq`,
  `Papers.arxiv_2505_06229.smoothNNAlphaFractal_iteratedDerivWithin_node`.

## Formalization Notes

- **Section 6, Theorem 6.2** (`AA_AK_MI_Fractal_2026.tex`, `arXiv:2505.06229v2`, lines
  742–749): The source states "Let $f, \psi \in C^r[a, b]$ ..." (where $\psi$ denotes the kernel
  $\xi$ from Eq. (1)) without requiring $\xi$ to be $C^r$ at the boundary points
  $\pm 2m$ where $\xi$ is evaluated on $\mathbb{R}$. Because $S_{n,r,\rho}(f, x)$ shifts and
  rescales $\xi$ across $[a, b]$, if $\xi$ is only $C^r$ on $[a, b]$ (for instance, supported on
  $[-2m, 2m]$ with a jump or kink at $\pm 2m$, and $[a, b]$ is disjoint from $[-2m, 2m]$ or does
  not contain $\pm 2m$ in its interior), $S_{n,r,\rho}(f, \cdot)$ and $f^\alpha$ need not even
  be continuous (let alone $C^r$) on $[a, b]$. Here Theorem 6.2 is formalized under the sharp
  repaired regularity hypothesis `hξ : ContDiff ℝ r (sigmoidalKernel m σ)` (global
  $C^r$-regularity of $\xi$ on $\mathbb{R}$, or equivalently on $[-2m, 2m]$ given
  $\mathrm{supp}(\xi) \subseteq [-2m, 2m]$); see the explicit counterexample
  `counterexample_theorem6_2_xi_restricted_regularity` in `Counterexamples.lean` and
  `Papers/arxiv_2505_06229/README.md`.
-/

public section

namespace Papers.arxiv_2505_06229

open NumericalAnalysis (uniformNode uniformNode_def uniformNode_zero uniformNode_self)

section FourLayerNNOperator

open Set
open scoped ContDiff

/-- Hermite-modulated sigmoidal basis kernel $\Psi_j(t) := t^j \xi(t)$ of order $j$. -/
noncomputable def hermiteKernel (m : ℝ) (σ : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  t ^ j * sigmoidalKernel m σ t

/-- Definitional equation for `hermiteKernel`. -/
lemma hermiteKernel_def (m : ℝ) (σ : ℝ → ℝ) (j : ℕ) :
    hermiteKernel m σ j = fun t ↦ t ^ j * sigmoidalKernel m σ t := by rfl

/-- Pointwise evaluation of `hermiteKernel`. -/
@[simp, grind =] lemma hermiteKernel_apply (m : ℝ) (σ : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    hermiteKernel m σ j t = t ^ j * sigmoidalKernel m σ t := by rfl

/-- Hermite neural network weight
$\Omega_{k,j} := \frac{h^j}{(2m)^j j!} f^{(j)}_{[a,b]}(x_k)$ with $h = (b - a)/n$. -/
noncomputable def hermiteWeight (m a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (k j : ℕ) : ℝ :=
  (((b - a) / n) ^ j / ((2 * m) ^ j * (j.factorial : ℝ))) *
    iteratedDerivWithin j f (Set.Icc a b) (uniformNode a b n k)

/-- Definitional equation for `hermiteWeight`. -/
lemma hermiteWeight_def (m a b : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    hermiteWeight m a b n f = fun k j ↦
      (((b - a) / n) ^ j / ((2 * m) ^ j * (j.factorial : ℝ))) *
        iteratedDerivWithin j f (Set.Icc a b) (uniformNode a b n k) := by rfl

/-- Pointwise evaluation of `hermiteWeight`. -/
@[simp, grind =] lemma hermiteWeight_apply (m a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (k j : ℕ) :
    hermiteWeight m a b n f k j =
      (((b - a) / n) ^ j / ((2 * m) ^ j * (j.factorial : ℝ))) *
        iteratedDerivWithin j f (Set.Icc a b) (uniformNode a b n k) := by rfl

/-- Four-layer Hermite neural network interpolation operator
$S_{n,r,\sigma}(f, x) := \sum_{j=0}^{r} \sum_{k=0}^{n} \Omega_{k,j}
\Psi_j\bigl(\frac{2m}{h}(x - x_k)\bigr)$ with $h = (b - a)/n$. -/
noncomputable def fourLayerNNInterpEval (m : ℝ) (σ : ℝ → ℝ) (a b : ℝ) (n r : ℕ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n + 1),
    hermiteWeight m a b n f k j *
      hermiteKernel m σ j ((2 * m / ((b - a) / n)) * (x - uniformNode a b n k))

/-- Definitional equation for `fourLayerNNInterpEval`. -/
lemma fourLayerNNInterpEval_def (m : ℝ) (σ : ℝ → ℝ) (a b : ℝ) (n r : ℕ) (f : ℝ → ℝ) :
    fourLayerNNInterpEval m σ a b n r f = fun x ↦
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n + 1),
        hermiteWeight m a b n f k j *
          hermiteKernel m σ j ((2 * m / ((b - a) / n)) * (x - uniformNode a b n k)) := by rfl

/-- Pointwise expansion of `fourLayerNNInterpEval`. -/
@[simp, grind =] lemma fourLayerNNInterpEval_apply (m : ℝ) (σ : ℝ → ℝ) (a b : ℝ) (n r : ℕ)
    (f : ℝ → ℝ) (x : ℝ) :
    fourLayerNNInterpEval m σ a b n r f x =
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n + 1),
        hermiteWeight m a b n f k j *
          hermiteKernel m σ j ((2 * m / ((b - a) / n)) * (x - uniformNode a b n k)) := by rfl

/-- Global $C^r$-regularity of `hermiteKernel m σ j` when `sigmoidalKernel m σ` is $C^r$. -/
theorem contDiff_hermiteKernel {m : ℝ} {σ : ℝ → ℝ} {r : ℕ}
    (hξ : ContDiff ℝ r (sigmoidalKernel m σ)) (j : ℕ) :
    ContDiff ℝ r (hermiteKernel m σ j) := by
  rw [hermiteKernel_def]; exact (contDiff_id.pow j).mul hξ

/-- Global $C^r$-regularity of $x \mapsto S_{n,r,\sigma}(f, x)$ when $\xi \in C^r(\mathbb{R})$. -/
theorem contDiff_fourLayerNNInterpEval {m : ℝ} {σ : ℝ → ℝ} {r : ℕ}
    (hξ : ContDiff ℝ r (sigmoidalKernel m σ)) (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    ContDiff ℝ r (fourLayerNNInterpEval m σ a b n r f) := by
  rw [fourLayerNNInterpEval_def]
  refine ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦ ?_
  exact contDiff_const.mul ((contDiff_hermiteKernel hξ j).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

private lemma iteratedDeriv_sigmoidalKernel_eq_zero_of_two_mul_le {m : ℝ} {σ : ℝ → ℝ} {r q : ℕ}
    (hσ : InSigmoidalClass m σ) (hξ : ContDiff ℝ r (sigmoidalKernel m σ))
    (hqr : q ≤ r) {x : ℝ} (hx : 2 * m ≤ |x|) :
    iteratedDeriv q (sigmoidalKernel m σ) x = 0 := by
  have hclosed : IsClosed {t : ℝ | iteratedDeriv q (sigmoidalKernel m σ) t = 0} :=
    isClosed_eq (ContDiff.continuous_iteratedDeriv q hξ (by exact_mod_cast hqr)) continuous_const
  change x ∈ {t : ℝ | iteratedDeriv q (sigmoidalKernel m σ) t = 0}
  rw [← hclosed.closure_eq]
  rcases le_abs.mp hx with hpos | hneg
  · have heq : EqOn (sigmoidalKernel m σ) (fun _ ↦ (0 : ℝ)) (Ioi (2 * m)) := fun y hy ↦
      sigmoidalKernel_eq_zero_of_abs_ge hσ ((le_of_lt hy).trans (le_abs_self y))
    exact closure_mono (fun y hy ↦ by simp [heq.iteratedDeriv_of_isOpen isOpen_Ioi q hy])
      (by rw [closure_Ioi]; exact hpos)
  · have heq : EqOn (sigmoidalKernel m σ) (fun _ ↦ (0 : ℝ)) (Iio (-2 * m)) := fun y hy ↦
      sigmoidalKernel_eq_zero_of_abs_ge hσ
        ((by linarith [show y < -2 * m from hy] : 2 * m ≤ -y).trans (neg_le_abs y))
    exact closure_mono (fun y hy ↦ by simp [heq.iteratedDeriv_of_isOpen isOpen_Iio q hy])
      (by rw [closure_Iio]; exact show x ≤ -2 * m by linarith)

/-- Vanishing of all positive-order derivatives of `sigmoidalKernel m σ` at $0$ up to order $r$,
deduced by differentiating the two-term partition of unity $\xi(t) + \xi(t - 2m) = 1$ on
$(0, 2m)$ and passing to the boundary $t \to 2m^-$. -/
theorem iteratedDeriv_sigmoidalKernel_zero_of_pos {m : ℝ} {σ : ℝ → ℝ} {r q : ℕ}
    (hσ : InSigmoidalClass m σ) (hξ : ContDiff ℝ r (sigmoidalKernel m σ))
    (hq1 : 1 ≤ q) (hqr : q ≤ r) :
    iteratedDeriv q (sigmoidalKernel m σ) 0 = 0 := by
  have hm : 0 < m := hσ.pos
  have hIoo_eq : EqOn (fun t : ℝ ↦ sigmoidalKernel m σ t + sigmoidalKernel m σ (t - 2 * m))
      (fun _ ↦ (1 : ℝ)) (Ioo 0 (2 * m)) := fun t ht ↦
    sigmoidalKernel_partition_two hσ (Ioo_subset_Icc_self ht)
  have hIoo_sum_zero : ∀ t ∈ Ioo 0 (2 * m),
      iteratedDeriv q (sigmoidalKernel m σ) t +
        iteratedDeriv q (sigmoidalKernel m σ) (t - 2 * m) = 0 := fun t ht ↦ by
    have hderiv := hIoo_eq.iteratedDeriv_of_isOpen isOpen_Ioo q ht
    have hcomp : ContDiffAt ℝ q (fun x : ℝ ↦ sigmoidalKernel m σ (x - 2 * m)) t :=
      ((hξ.of_le (by exact_mod_cast hqr)).comp (contDiff_id.sub contDiff_const)).contDiffAt
    rw [iteratedDeriv_fun_add ((hξ.of_le (by exact_mod_cast hqr)).contDiffAt) hcomp,
      iteratedDeriv_const, ite_eq_right_iff.mpr (by omega)] at hderiv
    rwa [congrFun (iteratedDeriv_comp_sub_const q (sigmoidalKernel m σ) (2 * m)) t] at hderiv
  have hclosed : IsClosed {t : ℝ | iteratedDeriv q (sigmoidalKernel m σ) t +
      iteratedDeriv q (sigmoidalKernel m σ) (t - 2 * m) = 0} :=
    isClosed_eq ((ContDiff.continuous_iteratedDeriv q hξ (by exact_mod_cast hqr)).add
      ((ContDiff.continuous_iteratedDeriv q hξ (by exact_mod_cast hqr)).comp
        (continuous_id.sub continuous_const))) continuous_const
  have h_at_2m : iteratedDeriv q (sigmoidalKernel m σ) (2 * m) +
      iteratedDeriv q (sigmoidalKernel m σ) (2 * m - 2 * m) = 0 := by
    change 2 * m ∈ {t : ℝ | iteratedDeriv q (sigmoidalKernel m σ) t +
      iteratedDeriv q (sigmoidalKernel m σ) (t - 2 * m) = 0}
    rw [← hclosed.closure_eq]
    exact closure_mono (fun t ht ↦ hIoo_sum_zero t ht)
      (by rw [closure_Ioo (by linarith : (0 : ℝ) ≠ 2 * m)]; exact ⟨by linarith, le_rfl⟩)
  rw [sub_self, iteratedDeriv_sigmoidalKernel_eq_zero_of_two_mul_le hσ hξ hqr
    ((le_refl (2 * m)).trans (le_abs_self (2 * m))), zero_add] at h_at_2m
  exact h_at_2m

/-- Derivatives of `hermiteKernel m σ j` at $0$: $\Psi_j^{(s)}(0) = j!$ if $s = j$, and $0$
otherwise, for all $s \le r$. -/
theorem iteratedDeriv_hermiteKernel_zero {m : ℝ} {σ : ℝ → ℝ} {r : ℕ}
    (hσ : InSigmoidalClass m σ) (hξ : ContDiff ℝ r (sigmoidalKernel m σ))
    (j : ℕ) {s : ℕ} (hs : s ≤ r) :
    iteratedDeriv s (hermiteKernel m σ j) 0 = if s = j then (j.factorial : ℝ) else 0 := by
  change iteratedDeriv s ((fun t : ℝ ↦ t ^ j) * sigmoidalKernel m σ) 0 = _
  rw [iteratedDeriv_mul (contDiff_fun_id.pow j).contDiffAt
    (hξ.of_le (by exact_mod_cast hs)).contDiffAt]
  by_cases hjs : j ≤ s
  · rw [Finset.sum_eq_single j]
    · simp only [iteratedDeriv_fun_pow_zero, ↓reduceIte]
      by_cases hsj : s = j
      · subst hsj
        simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self, iteratedDeriv_zero,
          sigmoidalKernel_zero hσ, mul_one, ↓reduceIte]
      · simp only [hsj, ↓reduceIte]
        rw [iteratedDeriv_sigmoidalKernel_zero_of_pos hσ hξ (by omega) (by omega), mul_zero]
    · intro i _ hij
      simp only [iteratedDeriv_fun_pow_zero, hij, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul]
    · intro hj_mem; exact False.elim (hj_mem (Finset.mem_range_succ_iff.mpr hjs))
  · simp only [show s ≠ j by omega, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have his : i ≤ s := Finset.mem_range_succ_iff.mp hi
    simp only [iteratedDeriv_fun_pow_zero, show i ≠ j by omega, ↓reduceIte, Nat.cast_zero,
      mul_zero, zero_mul]

/-- Vanishing of derivatives of `hermiteKernel m σ j` at nonzero integer multiples $2md$
($d \in \mathbb{Z} \setminus \{0\}$) up to order $r$. -/
theorem iteratedDeriv_hermiteKernel_two_mul_int_ne {m : ℝ} {σ : ℝ → ℝ} {r : ℕ}
    (hσ : InSigmoidalClass m σ) (hξ : ContDiff ℝ r (sigmoidalKernel m σ))
    (j : ℕ) {s : ℕ} (hs : s ≤ r) {d : ℤ} (hd : d ≠ 0) :
    iteratedDeriv s (hermiteKernel m σ j) (2 * m * d) = 0 := by
  have habs : 2 * m ≤ |2 * m * d| := by
    have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
    have hm : 0 ≤ 2 * m := by linarith [hσ.pos]
    rw [abs_mul, abs_of_nonneg hm]; nlinarith
  change iteratedDeriv s ((fun t : ℝ ↦ t ^ j) * sigmoidalKernel m σ) (2 * m * d) = 0
  rw [iteratedDeriv_mul (contDiff_fun_id.pow j).contDiffAt
    (hξ.of_le (by exact_mod_cast hs)).contDiffAt]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have his : i ≤ s := Finset.mem_range_succ_iff.mp hi
  rw [iteratedDeriv_sigmoidalKernel_eq_zero_of_two_mul_le hσ hξ (by omega) habs, mul_zero]

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {a b : ℝ} (hab : a < b)
    {φ : ℝ → ℝ} {r : ℕ} (hφ : ContDiff ℝ r φ) :
    ∀ {s : ℕ}, s ≤ r → EqOn (iteratedDerivWithin s φ (Set.Icc a b)) (iteratedDeriv s φ)
      (Set.Icc a b) := by
  intro s; induction s with
  | zero => intro _ x _; simp
  | succ s ih =>
    intro hs x hx
    have heq := ih (by omega)
    rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hx), iteratedDeriv_succ]
    have h1 : ContDiff ℝ ((s + 1 : ℕ) : ℕ∞ω) φ := hφ.of_le (by exact_mod_cast hs)
    have hdiff : DifferentiableAt ℝ (iteratedDeriv s φ) x :=
      (ContDiff.differentiable_iteratedDeriv s h1
        (by exact_mod_cast Nat.lt_succ_self s)).differentiableAt
    exact hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Exact Hermite node interpolation for `fourLayerNNInterpEval`:
$S_{n,r,\sigma}^{(s)}(f, x_l) = f^{(s)}_{[a,b]}(x_l)$ for every uniform node $x_l$ ($l \le n$) and
every derivative order $s \le r$. -/
theorem iteratedDerivWithin_fourLayerNNInterpEval_node {m : ℝ} {σ : ℝ → ℝ} {r : ℕ}
    (hσ : InSigmoidalClass m σ) (hξ : ContDiff ℝ r (sigmoidalKernel m σ))
    {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ)
    {l : ℕ} (hl : l ≤ n) {s : ℕ} (hs : s ≤ r) :
    iteratedDerivWithin s (fourLayerNNInterpEval m σ a b n r f) (Set.Icc a b)
        (uniformNode a b n l) =
      iteratedDerivWithin s f (Set.Icc a b) (uniformNode a b n l) := by
  rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hab (contDiff_fourLayerNNInterpEval hξ a b n f)
    hs (uniformNode_mem_Icc hab.le n hl)]
  set h : ℝ := (b - a) / n
  set c : ℝ := 2 * m / h
  have hh_ne : h ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.ne') (Nat.cast_ne_zero.mpr hn.ne')
  have hm_ne : 2 * m ≠ 0 := by linarith [hσ.pos]
  have hfac_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hterm : ∀ j k : ℕ,
      iteratedDeriv s (fun x : ℝ ↦ hermiteWeight m a b n f k j *
        hermiteKernel m σ j (c * (x - uniformNode a b n k))) (uniformNode a b n l) =
      if k = l then (if s = j then iteratedDerivWithin s f (Set.Icc a b) (uniformNode a b n l)
        else 0) else 0 := fun j k ↦ by
    have hcdj : ContDiff ℝ s (hermiteKernel m σ j) :=
      (contDiff_hermiteKernel hξ j).of_le (by exact_mod_cast hs)
    rw [iteratedDeriv_const_mul_field]
    have hshift := congrFun (iteratedDeriv_comp_sub_const s
      (fun z : ℝ ↦ hermiteKernel m σ j (c * z)) (uniformNode a b n k)) (uniformNode a b n l)
    change hermiteWeight m a b n f k j * iteratedDeriv s
      (fun x : ℝ ↦ (fun z : ℝ ↦ hermiteKernel m σ j (c * z)) (x - uniformNode a b n k))
      (uniformNode a b n l) = _
    rw [hshift, iteratedDeriv_comp_const_mul hcdj c]; dsimp only
    have harg : c * (uniformNode a b n l - uniformNode a b n k) =
        2 * m * (((l : ℤ) - k : ℤ) : ℝ) := by
      rw [uniformNode_def, uniformNode_def]; dsimp [c, h]; push_cast; field_simp; ring
    rw [harg]
    by_cases hkl : k = l
    · subst hkl
      simp only [sub_self, Int.cast_zero, mul_zero, ↓reduceIte]
      rw [iteratedDeriv_hermiteKernel_zero hσ hξ j hs]
      split_ifs with hsj
      · subst hsj; rw [hermiteWeight_apply]
        have hhc : h * c = 2 * m := mul_div_cancel₀ _ hh_ne
        calc (h ^ s / ((2 * m) ^ s * (s.factorial : ℝ)) *
              iteratedDerivWithin s f (Set.Icc a b) (uniformNode a b n k)) *
              (c ^ s * (s.factorial : ℝ))
            = ((h * c) / (2 * m)) ^ s * ((s.factorial : ℝ) / (s.factorial : ℝ)) *
                iteratedDerivWithin s f (Set.Icc a b) (uniformNode a b n k) := by
              simp only [div_pow, mul_pow]; dsimp [h]; ring
          _ = iteratedDerivWithin s f (Set.Icc a b) (uniformNode a b n k) := by
              rw [hhc, div_self hm_ne, one_pow, div_self hfac_ne, one_mul, one_mul]
      · simp
    · simp only [hkl, ↓reduceIte]
      rw [iteratedDeriv_hermiteKernel_two_mul_int_ne hσ hξ j hs (by omega), mul_zero, mul_zero]
  have hinner_cd : ∀ j k : ℕ, ContDiffAt ℝ s (fun x : ℝ ↦ hermiteWeight m a b n f k j *
      hermiteKernel m σ j (c * (x - uniformNode a b n k))) (uniformNode a b n l) := fun j k ↦
    (contDiff_const.mul (((contDiff_hermiteKernel hξ j).of_le (by exact_mod_cast hs)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).contDiffAt
  rw [fourLayerNNInterpEval_def, iteratedDeriv_fun_sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
    hinner_cd j k]
  simp_rw [iteratedDeriv_fun_sum (f := fun k (x : ℝ) ↦ hermiteWeight m a b n f k _ *
    hermiteKernel m σ _ (c * (x - uniformNode a b n k))) (fun k _ ↦ hinner_cd _ k), hterm]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hkl; simp [hkl]
    · intro hl_mem; exact False.elim (hl_mem (Finset.mem_range_succ_iff.mpr hl))
  · intro j _ hjs; exact Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp_all
  · intro hs_mem; exact False.elim (hs_mem (Finset.mem_range_succ_iff.mpr hs))

end FourLayerNNOperator

section SmoothNNAlphaFractalTheorem

open Dynamics Set
open scoped ContDiff

/-- Horizontal scaling coefficient $a_i = 1 / N$ on a uniform partition of $[a, b]$. -/
lemma fifScaleCoeff_uniformPartition {a b : ℝ} (hab : a < b) (N : ℕ) [NeZero N] (i : Fin N) :
    fifScaleCoeff (uniformPartition a b N) i = 1 / (N : ℝ) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fifScaleCoeff_apply, uniformPartition_last_of_neZero, uniformPartition_zero,
    uniformPartition_apply, uniformPartition_apply, uniformNode_def, uniformNode_def,
    Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp [hba, hN]; ring

/-- Translation of $|\alpha_i| < 1 / N^r$ to the Barnsley–Harrington scaling bound
$|\alpha_i| < a_i^r$ on a uniform partition. -/
lemma abs_lt_fifScaleCoeff_pow_uniform {a b : ℝ} (hab : a < b) {N r : ℕ} [NeZero N]
    {α : Fin N → ℝ} (hα : ∀ i : Fin N, |α i| < 1 / (N : ℝ) ^ r) (i : Fin N) :
    |α i| < (fifScaleCoeff (uniformPartition a b N) i) ^ r := by
  rw [fifScaleCoeff_uniformPartition hab N i, one_div, inv_pow, ← one_div]; exact hα i

private lemma iteratedDerivWithin_fourLayerNNInterpEval_zero {m : ℝ} {σ : ℝ → ℝ} {r k : ℕ}
    (hσ : InSigmoidalClass m σ) (hξ : ContDiff ℝ r (sigmoidalKernel m σ))
    {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) (N : ℕ) (hk : k ≤ r) :
    iteratedDerivWithin k (fourLayerNNInterpEval m σ a b n r f) (Set.Icc a b)
        (uniformPartition a b N 0) =
      iteratedDerivWithin k f (Set.Icc a b) (uniformPartition a b N 0) := by
  have hp0 : uniformPartition a b N 0 = uniformNode a b n 0 := by simp
  rw [hp0]; exact iteratedDerivWithin_fourLayerNNInterpEval_node hσ hξ hab hn f (Nat.zero_le n) hk

private lemma iteratedDerivWithin_fourLayerNNInterpEval_last {m : ℝ} {σ : ℝ → ℝ} {r k : ℕ}
    (hσ : InSigmoidalClass m σ) (hξ : ContDiff ℝ r (sigmoidalKernel m σ))
    {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) (N : ℕ) [NeZero N] (hk : k ≤ r) :
    iteratedDerivWithin k (fourLayerNNInterpEval m σ a b n r f) (Set.Icc a b)
        (uniformPartition a b N (Fin.last N)) =
      iteratedDerivWithin k f (Set.Icc a b) (uniformPartition a b N (Fin.last N)) := by
  have hpN : uniformPartition a b N (Fin.last N) = uniformNode a b n n := by
    rw [uniformPartition_last_of_neZero, uniformNode_self a b hn.ne']
  rw [hpN]; exact iteratedDerivWithin_fourLayerNNInterpEval_node hσ hξ hab hn f le_rfl hk

/-- Left endpoint agreement $S_{n,r,\sigma}(f, x_0) = f(x_0)$ on a uniform partition. -/
lemma fourLayerNNInterpEval_uniformPartition_zero {m : ℝ} {σ : ℝ → ℝ} {r : ℕ}
    (hσ : InSigmoidalClass m σ) (hξ : ContDiff ℝ r (sigmoidalKernel m σ))
    {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) (N : ℕ) :
    fourLayerNNInterpEval m σ a b n r f (uniformPartition a b N 0) =
      f (uniformPartition a b N 0) := by
  simpa only [iteratedDerivWithin_zero] using
    iteratedDerivWithin_fourLayerNNInterpEval_zero hσ hξ hab hn f N (Nat.zero_le r)

/-- Right endpoint agreement $S_{n,r,\sigma}(f, x_N) = f(x_N)$ on a uniform partition. -/
lemma fourLayerNNInterpEval_uniformPartition_last {m : ℝ} {σ : ℝ → ℝ} {r : ℕ}
    (hσ : InSigmoidalClass m σ) (hξ : ContDiff ℝ r (sigmoidalKernel m σ))
    {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) (N : ℕ) [NeZero N] :
    fourLayerNNInterpEval m σ a b n r f (uniformPartition a b N (Fin.last N)) =
      f (uniformPartition a b N (Fin.last N)) := by
  simpa only [iteratedDerivWithin_zero] using
    iteratedDerivWithin_fourLayerNNInterpEval_last hσ hξ hab hn f N (Nat.zero_le r)

/-- Vertical perturbation $q_i(t) := f(\mathcal{L}_i(t)) - \alpha_i S_{n,r,\sigma}(f, t)$
for the smooth neural-network $\alpha$-fractal function on a uniform partition. -/
noncomputable def smoothNNAlphaFractalVertical (a b m : ℝ) (σ : ℝ → ℝ) (N n r : ℕ)
    (α : Fin N → ℝ) (f : ℝ → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  f (fifSubMap (uniformPartition a b N) i t) - α i * fourLayerNNInterpEval m σ a b n r f t

/-- Definitional equation for `smoothNNAlphaFractalVertical`. -/
lemma smoothNNAlphaFractalVertical_def (a b m : ℝ) (σ : ℝ → ℝ) (N n r : ℕ)
    (α : Fin N → ℝ) (f : ℝ → ℝ) (i : Fin N) :
    smoothNNAlphaFractalVertical a b m σ N n r α f i = fun t ↦
      f (fifSubMap (uniformPartition a b N) i t) -
        α i * fourLayerNNInterpEval m σ a b n r f t := by rfl

/-- Pointwise evaluation of `smoothNNAlphaFractalVertical`. -/
@[simp, grind =] lemma smoothNNAlphaFractalVertical_apply (a b m : ℝ) (σ : ℝ → ℝ) (N n r : ℕ)
    (α : Fin N → ℝ) (f : ℝ → ℝ) (i : Fin N) (t : ℝ) :
    smoothNNAlphaFractalVertical a b m σ N n r α f i t =
      f (fifSubMap (uniformPartition a b N) i t) -
        α i * fourLayerNNInterpEval m σ a b n r f t := by rfl

/-- Functional equality identifying `smoothNNAlphaFractalVertical` with the explicit
$\alpha$-fractal vertical perturbation family. -/
lemma smoothNNAlphaFractalVertical_eq_fn (a b m : ℝ) (σ : ℝ → ℝ) (N n r : ℕ)
    (α : Fin N → ℝ) (f : ℝ → ℝ) :
    smoothNNAlphaFractalVertical a b m σ N n r α f =
      fun i t ↦ f (fifSubMap (uniformPartition a b N) i t) -
        α i * fourLayerNNInterpEval m σ a b n r f t := by
  ext i t; exact smoothNNAlphaFractalVertical_apply a b m σ N n r α f i t

/-- The $\alpha$-fractal interpolation function $f^\alpha$ on $[a, b]$ with uniform partition
$x_k = a + k\frac{b - a}{N}$ and four-layer neural network base function
$s(t) = S_{n,r,\sigma}(f, t)$. -/
noncomputable def smoothNNAlphaFractalFun {N n r : ℕ} [NeZero N] (hn : 0 < n)
    {a b m : ℝ} (hab : a < b) {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hξ : ContDiff ℝ r (sigmoidalKernel m σ)) {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1 / (N : ℝ) ^ r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Icc a b)) : ℝ → ℝ :=
  alphaFractalFun (strictMono_uniformPartition hab N)
    (isRBVerticallyContractive_of_isFIFSmoothScale (strictMono_uniformPartition hab N)
      (abs_lt_fifScaleCoeff_pow_uniform hab hα))
    (ContDiff.continuous (contDiff_fourLayerNNInterpEval hξ a b n f)).continuousOn
    (by rw [uniformPartition_zero, uniformPartition_last_of_neZero]; exact hf.continuousOn)
    (fourLayerNNInterpEval_uniformPartition_zero hσ hξ hab hn f N)
    (fourLayerNNInterpEval_uniformPartition_last hσ hξ hab hn f N)

/-- Definitional equation for `smoothNNAlphaFractalFun`. -/
lemma smoothNNAlphaFractalFun_def {N n r : ℕ} [NeZero N] (hn : 0 < n)
    {a b m : ℝ} (hab : a < b) {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hξ : ContDiff ℝ r (sigmoidalKernel m σ)) {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1 / (N : ℝ) ^ r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Icc a b)) :
    smoothNNAlphaFractalFun hn hab hσ hξ hα hf =
      alphaFractalFun (strictMono_uniformPartition hab N)
        (isRBVerticallyContractive_of_isFIFSmoothScale (strictMono_uniformPartition hab N)
          (abs_lt_fifScaleCoeff_pow_uniform hab hα))
        (ContDiff.continuous (contDiff_fourLayerNNInterpEval hξ a b n f)).continuousOn
        (by rw [uniformPartition_zero, uniformPartition_last_of_neZero]; exact hf.continuousOn)
        (fourLayerNNInterpEval_uniformPartition_zero hσ hξ hab hn f N)
        (fourLayerNNInterpEval_uniformPartition_last hσ hξ hab hn f N) := by rfl

private lemma iteratedDerivWithin_smoothNNAlphaFractalVertical {N n r k : ℕ} [NeZero N]
    {a b m : ℝ} (hab : a < b) {σ : ℝ → ℝ} (hξ : ContDiff ℝ r (sigmoidalKernel m σ))
    (α : Fin N → ℝ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ r f (Set.Icc a b))
    (hk : k ≤ r) (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    iteratedDerivWithin k (smoothNNAlphaFractalVertical a b m σ N n r α f i) (Set.Icc a b) t =
      (fifScaleCoeff (uniformPartition a b N) i) ^ k *
          iteratedDerivWithin k f (Set.Icc a b) (fifSubMap (uniformPartition a b N) i t) -
        α i * iteratedDerivWithin k (fourLayerNNInterpEval m σ a b n r f) (Set.Icc a b) t := by
  let p := uniformPartition a b N
  let s := fourLayerNNInterpEval m σ a b n r f
  have hp := strictMono_uniformPartition hab N
  have hI : Set.Icc (p 0) (p (Fin.last N)) = Set.Icc a b := Icc_uniformPartition a b (NeZero.pos N)
  have hs_cd : ContDiffOn ℝ r s (Set.Icc a b) :=
    ContDiff.contDiffOn (contDiff_fourLayerNNInterpEval hξ a b n f)
  let J : ℕ → ℝ → ℝ := fun j u ↦
    (fifScaleCoeff p i) ^ j * iteratedDerivWithin j f (Set.Icc a b) (fifSubMap p i u) -
      α i * iteratedDerivWithin j s (Set.Icc a b) u
  have hzero : EqOn (J 0) (smoothNNAlphaFractalVertical a b m σ N n r α f i) (Set.Icc a b) :=
    fun u _ ↦ by dsimp [J, p, s]; simp [smoothNNAlphaFractalVertical_apply]
  have hc : ∀ j ≤ r, ContinuousOn (J j) (Set.Icc a b) := fun j hj ↦ by
    have hmaps : MapsTo (fifSubMap p i) (Set.Icc a b) (Set.Icc a b) := fun u hu ↦ by
      rw [← hI] at hu ⊢
      exact Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _))
        ((image_fifSubMap_Icc hp i) ▸ Set.mem_image_of_mem _ hu)
    exact (continuousOn_const.mul ((hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj)
      (uniqueDiffOn_Icc hab)).comp (continuous_fifSubMap p i).continuousOn hmaps)).sub
      (continuousOn_const.mul
        (hs_cd.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab)))
  have hd : ∀ j < r, ∀ u ∈ Ioo a b, HasDerivAt (J j) (J (j + 1) u) u := fun j hj u hu ↦ by
    have hS : HasDerivAt (fifSubMap p i) (fifScaleCoeff p i) u := by
      rw [fifSubMap_def]
      simpa using ((hasDerivAt_id u).const_mul (fifScaleCoeff p i)).add_const (fifShiftCoeff p i)
    have ha_pos : 0 < fifScaleCoeff p i := fifScaleCoeff_pos hp i
    have hSu_mem : fifSubMap p i u ∈ Ioo a b := by
      have hleft : a ≤ fifSubMap p i a := by
        rw [← uniformPartition_zero a b N, fifSubMap_zero]
        exact hp.monotone (Fin.zero_le _)
      have hright : fifSubMap p i b ≤ b := by
        rw [← uniformPartition_last_of_neZero a b N, fifSubMap_last hp]
        exact hp.monotone (Fin.le_last _)
      have hlt1 : fifSubMap p i a < fifSubMap p i u := by
        rw [fifSubMap_apply, fifSubMap_apply]; nlinarith [hu.1]
      have hlt2 : fifSubMap p i u < fifSubMap p i b := by
        rw [fifSubMap_apply, fifSubMap_apply]; nlinarith [hu.2]
      exact ⟨lt_of_le_of_lt hleft hlt1, lt_of_lt_of_le hlt2 hright⟩
    have hdf := hf.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hj)
      (Icc_mem_nhds hSu_mem.1 hSu_mem.2)
    have hds := hs_cd.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hj) (Icc_mem_nhds hu.1 hu.2)
    refine (((hdf.comp u hS).const_mul ((fifScaleCoeff p i) ^ j)).sub
      (hds.const_mul (α i))).congr_deriv ?_
    dsimp only [J]; rw [pow_succ']; ring
  exact TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab hzero hc hd hk ht

private lemma fifScaleCoeff_pow_sub_pos {N r k : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} (hp : StrictMono p) (hα : IsFIFSmoothScale r p α) (hkr : k ≤ r) (i : Fin N) :
    0 < fifScaleCoeff p i ^ k - α i := by
  have ha_pos := fifScaleCoeff_pos hp i
  have hα_contr := isRBVerticallyContractive_fifDerivScale hp hα hkr i
  rw [fifDerivScale_apply, abs_div, abs_of_pos (pow_pos ha_pos k),
    div_lt_one (pow_pos ha_pos k)] at hα_contr
  linarith [le_abs_self (α i)]

private lemma fifDerivBranch_smoothNNAlphaFractal_eq {N n r k : ℕ} [NeZero N]
    {a b m : ℝ} (hab : a < b) {σ : ℝ → ℝ} (hξ : ContDiff ℝ r (sigmoidalKernel m σ))
    (α : Fin N → ℝ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ r f (Set.Icc a b))
    (hkr : k ≤ r) (i : Fin N) {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hs_eq : iteratedDerivWithin k (fourLayerNNInterpEval m σ a b n r f) (Set.Icc a b) x =
      iteratedDerivWithin k f (Set.Icc a b) x) :
    fifDerivScale (uniformPartition a b N) α k i *
        iteratedDerivWithin k f (Set.Icc a b) x +
      fifDerivVertical (uniformPartition a b N)
        (smoothNNAlphaFractalVertical a b m σ N n r α f) k i x =
      iteratedDerivWithin k f (Set.Icc a b) (fifSubMap (uniformPartition a b N) i x) := by
  have hp := strictMono_uniformPartition hab N
  have hI : Set.Icc (uniformPartition a b N 0) (uniformPartition a b N (Fin.last N)) =
      Set.Icc a b := Icc_uniformPartition a b (NeZero.pos N)
  rw [fifDerivScale_apply, fifDerivVertical_apply, hI,
    iteratedDerivWithin_smoothNNAlphaFractalVertical hab hξ α hf hkr i hx, hs_eq]
  have hne : fifScaleCoeff (uniformPartition a b N) i ≠ 0 := fifScaleCoeff_ne_zero hp i
  field_simp [hne]; ring

private lemma fifDerivNode_smoothNNAlphaFractal_eq {N n r k : ℕ} [NeZero N] (hn : 0 < n)
    {a b m : ℝ} (hab : a < b) {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hξ : ContDiff ℝ r (sigmoidalKernel m σ)) {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1 / (N : ℝ) ^ r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Icc a b)) (hkr : k ≤ r) :
    fifDerivNodeLeft (uniformPartition a b N) α
        (smoothNNAlphaFractalVertical a b m σ N n r α f) k =
      iteratedDerivWithin k f (Set.Icc a b) (uniformPartition a b N 0) ∧
    fifDerivNodeRight (uniformPartition a b N) α
        (smoothNNAlphaFractalVertical a b m σ N n r α f) k =
      iteratedDerivWithin k f (Set.Icc a b) (uniformPartition a b N (Fin.last N)) := by
  let p := uniformPartition a b N
  have hp := strictMono_uniformPartition hab N
  have hI : Set.Icc (p 0) (p (Fin.last N)) = Set.Icc a b := Icc_uniformPartition a b (NeZero.pos N)
  have hα_bh : IsFIFSmoothScale r p α := abs_lt_fifScaleCoeff_pow_uniform hab hα
  refine ⟨?_, ?_⟩
  · rw [fifDerivNodeLeft_def, hI]
    change iteratedDerivWithin k (smoothNNAlphaFractalVertical a b m σ N n r α f 0)
        (Set.Icc a b) (p 0) / ((fifScaleCoeff p 0) ^ k - α 0) =
      iteratedDerivWithin k f (Set.Icc a b) (p 0)
    rw [iteratedDerivWithin_smoothNNAlphaFractalVertical hab hξ α hf hkr 0
        (uniformPartition_mem_Icc hab.le N 0),
      fifSubMap_zero, Fin.castSucc_zero,
      iteratedDerivWithin_fourLayerNNInterpEval_zero hσ hξ hab hn f N hkr, ← sub_mul,
      mul_div_cancel_left₀ _ (fifScaleCoeff_pow_sub_pos hp hα_bh hkr 0).ne']
  · let iLast : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
    have hi_last : iLast.succ = Fin.last N := Fin.ext (Nat.sub_add_cancel (NeZero.pos N))
    rw [fifDerivNodeRight_def, hI]
    change iteratedDerivWithin k (smoothNNAlphaFractalVertical a b m σ N n r α f iLast)
        (Set.Icc a b) (p (Fin.last N)) / ((fifScaleCoeff p iLast) ^ k - α iLast) =
      iteratedDerivWithin k f (Set.Icc a b) (p (Fin.last N))
    rw [iteratedDerivWithin_smoothNNAlphaFractalVertical hab hξ α hf hkr iLast
        (uniformPartition_mem_Icc hab.le N (Fin.last N)),
      fifSubMap_last hp, hi_last,
      iteratedDerivWithin_fourLayerNNInterpEval_last hσ hξ hab hn f N hkr, ← sub_mul,
      mul_div_cancel_left₀ _ (fifScaleCoeff_pow_sub_pos hp hα_bh hkr iLast).ne']

/-- Verification of the Barnsley–Harrington interior derivative join-up condition up to order $r$
(`Dynamics.IsFIFSmoothJoined`) for the smooth neural-network $\alpha$-fractal interpolation
system. -/
theorem isFIFSmoothJoined_smoothNNAlphaFractal {N n r : ℕ} [NeZero N] (hn : 0 < n)
    {a b m : ℝ} (hab : a < b) {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hξ : ContDiff ℝ r (sigmoidalKernel m σ)) {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1 / (N : ℝ) ^ r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Icc a b)) :
    IsFIFSmoothJoined r (uniformPartition a b N) (fun l ↦ f (uniformPartition a b N l)) α
      (smoothNNAlphaFractalVertical a b m σ N n r α f) := by
  have hp := strictMono_uniformPartition hab N
  refine ⟨?_, fun k _ hkr j ↦ ?_⟩
  · rw [smoothNNAlphaFractalVertical_eq_fn]
    exact isFIFEndpointJoined_alphaFractal (uniformPartition a b N) α hp
      (fourLayerNNInterpEval_uniformPartition_zero hσ hξ hab hn f N)
      (fourLayerNNInterpEval_uniformPartition_last hσ hξ hab hn f N)
  · obtain ⟨hy0, hyN⟩ := fifDerivNode_smoothNNAlphaFractal_eq hn hab hσ hξ hα hf hkr
    let iL : Fin N := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le N 1)⟩
    let iR : Fin N := ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩
    have hL := fifDerivBranch_smoothNNAlphaFractal_eq hab hξ α hf hkr iL
      (uniformPartition_mem_Icc hab.le N (Fin.last N))
      (iteratedDerivWithin_fourLayerNNInterpEval_last hσ hξ hab hn f N hkr)
    have hR := fifDerivBranch_smoothNNAlphaFractal_eq hab hξ α hf hkr iR
      (uniformPartition_mem_Icc hab.le N 0)
      (iteratedDerivWithin_fourLayerNNInterpEval_zero hσ hξ hab hn f N hkr)
    have hidx : iR.castSucc = iL.succ := Fin.ext rfl
    dsimp only
    rw [hyN, hy0, hL, hR, fifSubMap_last hp, fifSubMap_zero, hidx]

/-- **Smoothness preservation for neural-network $\alpha$-fractal functions**:
when $f \in C^r[a, b]$, $\sigma \in \mathcal{A}(m)$ with $\xi \in C^r(\mathbb{R})$, $n \ge 1$,
$N \ge 1$, and $|\alpha_i| < 1 / N^r$, the $\alpha$-fractal function $f^\alpha$ with base function
$S_{n,r,\sigma}(f, \cdot)$ belongs to $C^r[a, b]$. -/
theorem smoothNNAlphaFractal_contDiffOn {N n r : ℕ} [NeZero N] (hn : 0 < n)
    {a b m : ℝ} (hab : a < b) {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hξ : ContDiff ℝ r (sigmoidalKernel m σ)) {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1 / (N : ℝ) ^ r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Icc a b)) :
    ContDiffOn ℝ r (smoothNNAlphaFractalFun hn hab hσ hξ hα hf) (Set.Icc a b) := by
  have hI : Set.Icc (uniformPartition a b N 0) (uniformPartition a b N (Fin.last N)) =
      Set.Icc a b := by rw [uniformPartition_zero, uniformPartition_last_of_neZero]
  have hjoin := isFIFSmoothJoined_smoothNNAlphaFractal hn hab hσ hξ hα hf
  rw [smoothNNAlphaFractalVertical_eq_fn] at hjoin
  have h := alphaFractalFun_contDiffOn (strictMono_uniformPartition hab N)
    (abs_lt_fifScaleCoeff_pow_uniform hab hα)
    (ContDiff.contDiffOn (contDiff_fourLayerNNInterpEval hξ a b n f)) (hI ▸ hf)
    (fourLayerNNInterpEval_uniformPartition_zero hσ hξ hab hn f N)
    (fourLayerNNInterpEval_uniformPartition_last hσ hξ hab hn f N) hjoin
  rw [smoothNNAlphaFractalFun_def]; exact (congrArg (ContDiffOn ℝ r _) hI).mp h

/-- **Derivative IFS characterization for neural-network $\alpha$-fractal functions**:
for every $0 \le k \le r$, the $k$-th derivative within $[a, b]$ of $f^\alpha$ agrees on $[a, b]$
with the fractal interpolation function generated by the $k$-th derivative IFS. -/
theorem smoothNNAlphaFractal_iteratedDerivWithin_eq {N n r : ℕ} [NeZero N] (hn : 0 < n)
    {a b m : ℝ} (hab : a < b) {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hξ : ContDiff ℝ r (sigmoidalKernel m σ)) {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1 / (N : ℝ) ^ r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Icc a b)) {k : ℕ} (hk : k ≤ r) :
    Set.EqOn (iteratedDerivWithin k (smoothNNAlphaFractalFun hn hab hσ hξ hα hf) (Set.Icc a b))
      (univariateFIF (strictMono_uniformPartition hab N)
        (isRBVerticallyContractive_fifDerivScale (strictMono_uniformPartition hab N)
          (abs_lt_fifScaleCoeff_pow_uniform hab hα) hk)
        (continuousOn_fifDerivVertical (strictMono_uniformPartition hab N)
          (contDiffOn_alphaFractalVertical (strictMono_uniformPartition hab N)
            (ContDiff.contDiffOn (contDiff_fourLayerNNInterpEval hξ a b n f))
            (by rwa [uniformPartition_zero, uniformPartition_last_of_neZero])) hk)
        (isFIFEndpointJoined_fifDeriv (strictMono_uniformPartition hab N)
          (abs_lt_fifScaleCoeff_pow_uniform hab hα)
          (smoothNNAlphaFractalVertical_eq_fn a b m σ N n r α f ▸
            isFIFSmoothJoined_smoothNNAlphaFractal hn hab hσ hξ hα hf) hk))
      (Set.Icc a b) := by
  have hI : Set.Icc (uniformPartition a b N 0) (uniformPartition a b N (Fin.last N)) =
      Set.Icc a b := by rw [uniformPartition_zero, uniformPartition_last_of_neZero]
  have h := alphaFractalFun_iteratedDerivWithin_eq (strictMono_uniformPartition hab N)
    (abs_lt_fifScaleCoeff_pow_uniform hab hα)
    (ContDiff.contDiffOn (contDiff_fourLayerNNInterpEval hξ a b n f)) (hI ▸ hf)
    (fourLayerNNInterpEval_uniformPartition_zero hσ hξ hab hn f N)
    (fourLayerNNInterpEval_uniformPartition_last hσ hξ hab hn f N)
    (smoothNNAlphaFractalVertical_eq_fn a b m σ N n r α f ▸
      isFIFSmoothJoined_smoothNNAlphaFractal hn hab hσ hξ hα hf) hk
  rw [smoothNNAlphaFractalFun_def]
  exact (congrArg (fun S ↦ Set.EqOn (iteratedDerivWithin k _ S) _ S) hI).mp h

/-- Hermite node interpolation of derivatives up to order $r$ for `smoothNNAlphaFractalFun`:
$(f^\alpha)^{(k)}_{[a,b]}(x_l) = f^{(k)}_{[a,b]}(x_l)$ for every $0 \le k \le r$ and every
partition node $x_l$. -/
theorem smoothNNAlphaFractal_iteratedDerivWithin_node {N n r : ℕ} [NeZero N] (hn : 0 < n)
    {a b m : ℝ} (hab : a < b) {σ : ℝ → ℝ} (hσ : InSigmoidalClass m σ)
    (hξ : ContDiff ℝ r (sigmoidalKernel m σ)) {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1 / (N : ℝ) ^ r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Icc a b)) {k : ℕ} (hk : k ≤ r) (l : Fin (N + 1)) :
    iteratedDerivWithin k (smoothNNAlphaFractalFun hn hab hσ hξ hα hf) (Set.Icc a b)
        (uniformPartition a b N l) =
      iteratedDerivWithin k f (Set.Icc a b) (uniformPartition a b N l) := by
  have hp := strictMono_uniformPartition hab N
  rw [smoothNNAlphaFractal_iteratedDerivWithin_eq hn hab hσ hξ hα hf hk
    (uniformPartition_mem_Icc hab.le N l), univariateFIF_node]
  rcases k with _ | k
  · simp [fifDerivNode_zero, iteratedDerivWithin_zero]
  · simp_rw [(smoothNNAlphaFractalVertical_eq_fn a b m σ N n r α f).symm]
    obtain ⟨hy0, hyN⟩ := fifDerivNode_smoothNNAlphaFractal_eq hn hab hσ hξ hα hf hk
    refine l.cases ?_ fun i ↦ ?_
    · rw [fifDerivNode_succ_zero, hy0]
    · rw [fifDerivNode_succ_succ, hyN,
        fifDerivBranch_smoothNNAlphaFractal_eq hab hξ α hf hk i
          (uniformPartition_mem_Icc hab.le N (Fin.last N))
          (iteratedDerivWithin_fourLayerNNInterpEval_last hσ hξ hab hn f N hk),
        fifSubMap_last hp]

end SmoothNNAlphaFractalTheorem

section SmoothSigmoidalWitness

open Set
open scoped ContDiff

/-- Smooth $C^\infty$ sigmoidal activation function
$\sigma_m(x) := \mathrm{smoothTransition}\bigl(\frac{x + m}{2m}\bigr) \in \mathcal{A}(m)$. -/
noncomputable def smoothSigmoidal (m x : ℝ) : ℝ :=
  Real.smoothTransition ((x + m) / (2 * m))

/-- Definitional equation for `smoothSigmoidal`. -/
lemma smoothSigmoidal_def (m : ℝ) :
    smoothSigmoidal m = fun x ↦ Real.smoothTransition ((x + m) / (2 * m)) := by rfl

/-- Pointwise evaluation of `smoothSigmoidal`. -/
@[simp, grind =] lemma smoothSigmoidal_apply (m x : ℝ) :
    smoothSigmoidal m x = Real.smoothTransition ((x + m) / (2 * m)) := by rfl

/-- For every $m > 0$, `smoothSigmoidal m` belongs to the Qian–Yu class $\mathcal{A}(m)$. -/
theorem inSigmoidalClass_smoothSigmoidal {m : ℝ} (hm : 0 < m) :
    InSigmoidalClass m (smoothSigmoidal m) := by
  refine ⟨hm, fun x y hxy ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [smoothSigmoidal_apply, smoothSigmoidal_apply]
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · rw [smoothSigmoidal_apply]
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))
  · rw [smoothSigmoidal_apply]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

/-- Global $C^r$-smoothness of `smoothSigmoidal m` for every order $r : \mathbb{N}\infty$. -/
theorem contDiff_smoothSigmoidal (m : ℝ) {r : ℕ∞} : ContDiff ℝ r (smoothSigmoidal m) := by
  rw [smoothSigmoidal_def]
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const (2 * m))

/-- Global $C^r$-smoothness of `sigmoidalKernel m (smoothSigmoidal m)`. -/
theorem contDiff_sigmoidalKernel_smoothSigmoidal (m : ℝ) {r : ℕ∞} :
    ContDiff ℝ r (sigmoidalKernel m (smoothSigmoidal m)) := by
  rw [sigmoidalKernel_def]
  exact ((contDiff_smoothSigmoidal m).comp (contDiff_id.add contDiff_const)).sub
    ((contDiff_smoothSigmoidal m).comp (contDiff_id.sub contDiff_const))

private noncomputable def nnWitnessScales : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 / 18
  | ⟨1, _⟩ => -(1 / 18)
  | ⟨2, _⟩ => 1 / 18

/-- Non-degenerate $r = 2, N = 3, n = 2$ witness on $[0, 1]$ with $f(x) = x^3$,
$\sigma = \mathrm{smoothSigmoidal}\,1$, and $\alpha = (1/18, -1/18, 1/18)$, verifying
$C^2[0, 1]$-regularity of $f^\alpha$ and exact second derivative
$(f^\alpha)''(1/3) = f''(1/3) = 2$. -/
theorem exists_nondegenerate_smoothNNAlphaFractal_witness :
    ∃ (σ : ℝ → ℝ) (α : Fin 3 → ℝ) (f : ℝ → ℝ)
      (hσ : InSigmoidalClass 1 σ) (hξ : ContDiff ℝ 2 (sigmoidalKernel 1 σ))
      (hα : ∀ i : Fin 3, |α i| < 1 / (3 : ℝ) ^ 2) (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1)),
      α 0 ≠ 0 ∧ α 1 ≠ 0 ∧ α 2 ≠ 0 ∧
      ContDiffOn ℝ 2
        (smoothNNAlphaFractalFun (N := 3) (n := 2) (r := 2) (by norm_num) (by norm_num)
          hσ hξ hα hf) (Set.Icc 0 1) ∧
      iteratedDerivWithin 2
        (smoothNNAlphaFractalFun (N := 3) (n := 2) (r := 2) (by norm_num) (by norm_num)
          hσ hξ hα hf) (Set.Icc 0 1) (uniformPartition 0 1 3 1) = 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3
  have hσ := inSigmoidalClass_smoothSigmoidal zero_lt_one
  have hξ : ContDiff ℝ 2 (sigmoidalKernel 1 (smoothSigmoidal 1)) :=
    contDiff_sigmoidalKernel_smoothSigmoidal 1
  have hα : ∀ i : Fin 3, |nnWitnessScales i| < 1 / (3 : ℝ) ^ 2 := by
    intro i; fin_cases i <;> norm_num [nnWitnessScales]
  have hf_cd : ContDiff ℝ 2 f := contDiff_id.pow 3
  have hf : ContDiffOn ℝ 2 f (Set.Icc 0 1) := ContDiff.contDiffOn hf_cd
  have hd2_f : iteratedDerivWithin 2 f (Set.Icc 0 1) (uniformPartition 0 1 3 1) = 2 := by
    have hnode : uniformPartition 0 1 3 1 = 1 / 3 := by
      norm_num [uniformPartition_apply, uniformNode_def]
    rw [hnode, iteratedDerivWithin_Icc_eq_iteratedDeriv (by norm_num : (0 : ℝ) < 1) hf_cd le_rfl
      ⟨by norm_num, by norm_num⟩]
    simp [f, iteratedDeriv_pow, Nat.descFactorial_succ]; norm_num
  refine ⟨smoothSigmoidal 1, nnWitnessScales, f, hσ, hξ, hα, hf,
    by norm_num [nnWitnessScales], by norm_num [nnWitnessScales],
    by norm_num [nnWitnessScales],
    smoothNNAlphaFractal_contDiffOn (by norm_num) (by norm_num) hσ hξ hα hf, ?_⟩
  rw [smoothNNAlphaFractal_iteratedDerivWithin_node
    (by norm_num) (by norm_num) hσ hξ hα hf le_rfl 1, hd2_f]

end SmoothSigmoidalWitness

end Papers.arxiv_2505_06229
