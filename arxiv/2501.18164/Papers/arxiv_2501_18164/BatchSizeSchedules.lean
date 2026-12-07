module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanata Oowada, Hideaki Iiduka, "Faster
   Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size",
   arXiv:2501.18164 (v6), https://arxiv.org/abs/2501.18164. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Batch-Size Schedules, Riemann Zeta Series Bounds, and Reciprocal Batch-Size Sums

Formalization of all constant and increasing batch-size schedules (equations (5)–(6) in Section 3.2)
and reciprocal batch-size summation bounds (Appendix A.1 and Appendix D.3 equations (9)–(10)) of
Kanata Oowada and Hideaki Iiduka, *Faster Convergence of Riemannian Stochastic Gradient Descent
with Increasing Batch Size*, `arXiv:2501.18164v6`, proved under standard Lean axioms:

1. **Block-indicator ceiling identity and batch-size schedules**:
   * `div_eq_of_mem_Ico` and `mul_ceil_div_eq_of_mem_Ico`
     ($m \lceil \frac{t}{(m+1)K} \rceil = m$ on $[mK, (m+1)K)$).
   * `constBS`, `expGrowthBS`, `expGrowthBSNat`, `expGrowthBSCeil` (eq. (5)), and
     `polyGrowthBS`, `polyGrowthBSNat`, `polyGrowthBSCeil` (eq. (6)).
2. **Real-axis properties of `riemannZeta` on $(1, \infty)$**:
   * Series representation `re_riemannZeta_eq_tsum`
     ($\mathrm{Re}\,\zeta(c) = \sum_{m=0}^\infty \frac{1}{(m+1)^c}$ for $c > 1$), lower bound
     `one_le_re_riemannZeta`, positivity `re_riemannZeta_pos`, antitone monotonicity
     `re_riemannZeta_anti`, and asymptotic limit `tendsto_re_riemannZeta_atTop`
     ($\lim_{c \to \infty} \mathrm{Re}\,\zeta(c) = 1$, Appendix D.3 `main.tex:863`).
3. **Reciprocal batch-size sum bounds (Appendix D.3, eqs. (9)–(10))**:
   * `sum_range_inv_expGrowthBS_le_finite` and `sum_range_inv_expGrowthBS_le`.
   * `sum_range_inv_polyGrowthBS_le` (for all $a > 0, b_0 > 0, c > 1$) and
     `sum_range_inv_polyGrowthBS_le_natFloor` (for $1 \leq \min(a, b_0), c > 1$).

## Main declarations

* `Papers.arxiv_2501_18164.mul_ceil_div_eq_of_mem_Ico`,
  `Papers.arxiv_2501_18164.expGrowthBS_eq_zpow_mul_ceil_of_mem_Ico`,
  `Papers.arxiv_2501_18164.polyGrowthBS_eq_mul_ceil_rpow_of_mem_Ico`
* `Papers.arxiv_2501_18164.constBS`,
  `Papers.arxiv_2501_18164.expGrowthBS`,
  `Papers.arxiv_2501_18164.expGrowthBSNat`,
  `Papers.arxiv_2501_18164.expGrowthBSCeil`,
  `Papers.arxiv_2501_18164.polyGrowthBS`,
  `Papers.arxiv_2501_18164.polyGrowthBSNat`,
  `Papers.arxiv_2501_18164.polyGrowthBSCeil`
* `Papers.arxiv_2501_18164.re_riemannZeta_eq_tsum`,
  `Papers.arxiv_2501_18164.one_le_re_riemannZeta`,
  `Papers.arxiv_2501_18164.re_riemannZeta_pos`,
  `Papers.arxiv_2501_18164.re_riemannZeta_anti`,
  `Papers.arxiv_2501_18164.tendsto_re_riemannZeta_atTop`
* `Papers.arxiv_2501_18164.sum_range_inv_expGrowthBS_le_finite`,
  `Papers.arxiv_2501_18164.sum_range_inv_expGrowthBS_le`,
  `Papers.arxiv_2501_18164.sum_range_inv_polyGrowthBS_le`,
  `Papers.arxiv_2501_18164.sum_range_inv_polyGrowthBS_le_natFloor`

## Source correspondence

* Section 3.2 (`main.tex:199–206`), equations (5)–(6):
  `mul_ceil_div_eq_of_mem_Ico`, `expGrowthBS_eq_zpow_mul_ceil_of_mem_Ico`,
  `polyGrowthBS_eq_mul_ceil_rpow_of_mem_Ico`, `expGrowthBS`, `expGrowthBSNat`, `polyGrowthBS`,
  `polyGrowthBSNat`.
* Appendix A.1 (`main.tex:440–447`) and Appendix D.3 (`main.tex:779`, equations (9)–(10) at
  `main.tex:785, 848`, and `main.tex:863`):
  `sum_range_inv_expGrowthBS_le_finite`, `sum_range_inv_expGrowthBS_le`,
  `sum_range_inv_polyGrowthBS_le`, `sum_range_inv_polyGrowthBS_le_natFloor`,
  `re_riemannZeta_anti`, `tendsto_re_riemannZeta_atTop`.

## Formalization notes

* In Appendix D.3 (`arXiv:2501.18164v6`, `main.tex:848`), the bound replacing $(\min(a, b_0))^c$
  by $(\min(a, b_0))^{\lfloor c \rfloor}$ holds when $1 \leq \min(a, b_0)$
  (`sum_range_inv_polyGrowthBS_le_natFloor`) and fails when $0 < \min(a, b_0) < 1$ and
  $c \notin \mathbb{Z}$ (disproved in `appendixD3_floor_exponent_counterexample` in
  `DecayConvergence.lean`), whereas `sum_range_inv_polyGrowthBS_le` holds unconditionally for all
  $a > 0, b_0 > 0, c > 1$.
-/

public section

open Finset Filter Function Real Set
open scoped BigOperators Topology

noncomputable section

namespace Papers.arxiv_2501_18164

/-! ### 1. Block Ceiling Identity and Batch-Size Schedules (5)–(6) -/

/-- For `t ∈ [m * K, (m + 1) * K)`, integer division `t / K` equals the block index `m`. -/
theorem div_eq_of_mem_Ico {K m t : ℕ} (ht : t ∈ Finset.Ico (m * K) ((m + 1) * K)) :
    t / K = m := by
  rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
  exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using h1)
    (by simpa [Nat.mul_comm] using h2)

/-- Block-indicator ceiling identity for the step-wise block index
$m \lceil \frac{t}{(m+1)K} \rceil$: for every `0 < K`, `m : ℕ`, and
`t ∈ [m * K, (m + 1) * K)`, `(m : ℤ) * ⌈(t : ℝ) / (((m + 1) * K : ℕ) : ℝ)⌉ = (m : ℤ)`. -/
theorem mul_ceil_div_eq_of_mem_Ico {K m t : ℕ} (hK : 0 < K)
    (ht : t ∈ Finset.Ico (m * K) ((m + 1) * K)) :
    (m : ℤ) * ⌈(t : ℝ) / (((m + 1) * K : ℕ) : ℝ)⌉ = (m : ℤ) := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · simp
  · rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
    have ht_pos : 0 < t := (Nat.mul_pos hm hK).trans_le h1
    have hdenom_pos : (0 : ℝ) < (((m + 1) * K : ℕ) : ℝ) := by positivity
    have hceil : ⌈(t : ℝ) / (((m + 1) * K : ℕ) : ℝ)⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩
      · simp only [Int.cast_one, sub_self]
        exact div_pos (Nat.cast_pos.mpr ht_pos) hdenom_pos
      · simp only [Int.cast_one]
        exact (div_le_one hdenom_pos).mpr (by exact_mod_cast h2.le)
    rw [hceil, mul_one]

/-- Constant natural-number batch-size schedule `b_t = b`. -/
def constBS (b : ℕ) (_ : ℕ) : ℕ :=
  b

/-- Evaluation of `constBS`. -/
@[simp, grind =]
theorem constBS_apply (b t : ℕ) :
    constBS b t = b := by
  unfold constBS; rfl

/-- Exponential growth batch-size schedule $b_t = b_0 \gamma^{\lfloor t / K \rfloor}$ (real-valued
form). -/
def expGrowthBS (b₀ γ : ℝ) (K t : ℕ) : ℝ :=
  b₀ * γ ^ (t / K)

/-- Evaluation of `expGrowthBS`. -/
@[simp, grind =]
theorem expGrowthBS_apply (b₀ γ : ℝ) (K t : ℕ) :
    expGrowthBS b₀ γ K t = b₀ * γ ^ (t / K) := by
  unfold expGrowthBS; rfl

/-- Positivity of `expGrowthBS b₀ γ K t` when `0 < b₀` and `0 < γ`. -/
theorem expGrowthBS_pos {b₀ γ : ℝ} (hb₀ : 0 < b₀) (hγ : 0 < γ) (K t : ℕ) :
    0 < expGrowthBS b₀ γ K t :=
  mul_pos hb₀ (pow_pos hγ _)

/-- Integer-valued exponential growth batch-size schedule
$b_t = b_0 \gamma^{\lfloor t / K \rfloor}$. -/
def expGrowthBSNat (b₀ γ K t : ℕ) : ℕ :=
  b₀ * γ ^ (t / K)

/-- Evaluation of `expGrowthBSNat`. -/
@[simp, grind =]
theorem expGrowthBSNat_apply (b₀ γ K t : ℕ) :
    expGrowthBSNat b₀ γ K t = b₀ * γ ^ (t / K) := by
  unfold expGrowthBSNat; rfl

/-- Coercing `expGrowthBSNat` to `ℝ` yields `expGrowthBS`. -/
theorem cast_expGrowthBSNat (b₀ γ K t : ℕ) :
    ((expGrowthBSNat b₀ γ K t : ℕ) : ℝ) = expGrowthBS (b₀ : ℝ) (γ : ℝ) K t := by
  simp [expGrowthBSNat, expGrowthBS]

/-- Positivity of `expGrowthBSNat` when `0 < b₀` and `0 < γ`. -/
theorem expGrowthBSNat_pos {b₀ γ : ℕ} (hb₀ : 0 < b₀) (hγ : 0 < γ) (K t : ℕ) :
    0 < expGrowthBSNat b₀ γ K t :=
  Nat.mul_pos hb₀ (Nat.pow_pos hγ)

/-- Natural-number ceiling of the exponential growth batch-size schedule
$b_t = \lceil b_0 \gamma^{\lfloor t / K \rfloor} \rceil_+$. -/
def expGrowthBSCeil (b₀ γ : ℝ) (K t : ℕ) : ℕ :=
  ⌈expGrowthBS b₀ γ K t⌉₊

/-- `expGrowthBS b₀ γ K t` is at most `(expGrowthBSCeil b₀ γ K t : ℝ)`. -/
theorem expGrowthBS_le_cast_expGrowthBSCeil (b₀ γ : ℝ) (K t : ℕ) :
    expGrowthBS b₀ γ K t ≤ (expGrowthBSCeil b₀ γ K t : ℝ) :=
  Nat.le_ceil (expGrowthBS b₀ γ K t)

/-- Polynomial growth batch-size schedule $b_t = (a \lfloor t / K \rfloor + b_0)^c$. -/
def polyGrowthBS (a b₀ c : ℝ) (K t : ℕ) : ℝ :=
  (a * ((t / K : ℕ) : ℝ) + b₀) ^ c

/-- Evaluation of `polyGrowthBS`. -/
@[simp, grind =]
theorem polyGrowthBS_apply (a b₀ c : ℝ) (K t : ℕ) :
    polyGrowthBS a b₀ c K t = (a * ((t / K : ℕ) : ℝ) + b₀) ^ c := by
  unfold polyGrowthBS; rfl

/-- Positivity of `polyGrowthBS a b₀ c K t` when `0 ≤ a` and `0 < b₀`. -/
theorem polyGrowthBS_pos {a b₀ : ℝ} (ha : 0 ≤ a) (hb₀ : 0 < b₀) (c : ℝ) (K t : ℕ) :
    0 < polyGrowthBS a b₀ c K t := by
  rw [polyGrowthBS_apply]
  exact Real.rpow_pos_of_pos (by positivity) c

/-- Natural-number polynomial growth batch-size schedule
$b_t = (a \lfloor t / K \rfloor + b_0)^c$ for integer parameters `a, b₀, c : ℕ`. -/
def polyGrowthBSNat (a b₀ c K t : ℕ) : ℕ :=
  (a * (t / K) + b₀) ^ c

/-- Evaluation of `polyGrowthBSNat`. -/
@[simp, grind =]
theorem polyGrowthBSNat_apply (a b₀ c K t : ℕ) :
    polyGrowthBSNat a b₀ c K t = (a * (t / K) + b₀) ^ c := by
  unfold polyGrowthBSNat; rfl

/-- Coercing `polyGrowthBSNat` to `ℝ` yields `polyGrowthBS`. -/
theorem cast_polyGrowthBSNat (a b₀ c K t : ℕ) :
    ((polyGrowthBSNat a b₀ c K t : ℕ) : ℝ) = polyGrowthBS (a : ℝ) (b₀ : ℝ) (c : ℝ) K t := by
  simp [polyGrowthBSNat, polyGrowthBS, Real.rpow_natCast]

/-- Natural-number ceiling of the polynomial growth batch-size schedule
$b_t = \lceil (a \lfloor t / K \rfloor + b_0)^c \rceil_+$. -/
def polyGrowthBSCeil (a b₀ c : ℝ) (K t : ℕ) : ℕ :=
  ⌈polyGrowthBS a b₀ c K t⌉₊

/-- `polyGrowthBS a b₀ c K t` is at most `(polyGrowthBSCeil a b₀ c K t : ℝ)`. -/
theorem polyGrowthBS_le_cast_polyGrowthBSCeil (a b₀ c : ℝ) (K t : ℕ) :
    polyGrowthBS a b₀ c K t ≤ (polyGrowthBSCeil a b₀ c K t : ℝ) :=
  Nat.le_ceil (polyGrowthBS a b₀ c K t)

/-- Block-ceiling identity for `expGrowthBS b₀ γ K` on `[m * K, (m + 1) * K)` (`0 < K`). -/
theorem expGrowthBS_eq_zpow_mul_ceil_of_mem_Ico (b₀ γ : ℝ) {K m t : ℕ} (hK : 0 < K)
    (ht : t ∈ Finset.Ico (m * K) ((m + 1) * K)) :
    expGrowthBS b₀ γ K t = b₀ * γ ^ ((m : ℤ) * ⌈(t : ℝ) / (((m + 1) * K : ℕ) : ℝ)⌉) := by
  rw [expGrowthBS_apply, div_eq_of_mem_Ico ht, mul_ceil_div_eq_of_mem_Ico hK ht, zpow_natCast]

/-- Block-ceiling identity for `polyGrowthBS a b₀ c K` on `[m * K, (m + 1) * K)` (`0 < K`). -/
theorem polyGrowthBS_eq_mul_ceil_rpow_of_mem_Ico (a b₀ c : ℝ) {K m t : ℕ} (hK : 0 < K)
    (ht : t ∈ Finset.Ico (m * K) ((m + 1) * K)) :
    polyGrowthBS a b₀ c K t =
      (a * (((m : ℤ) * ⌈(t : ℝ) / (((m + 1) * K : ℕ) : ℝ)⌉ : ℤ) : ℝ) + b₀) ^ c := by
  rw [polyGrowthBS_apply, div_eq_of_mem_Ico ht, mul_ceil_div_eq_of_mem_Ico hK ht, Int.cast_natCast]

/-! ### 2. Block-Sum Decomposition and Exponential Batch-Size Reciprocal Bounds -/

/-- Exact block-sum identity over `M * K` steps (`0 < K`):
$\sum_{t=0}^{M K - 1} g(\lfloor t / K \rfloor) = K \sum_{m=0}^{M - 1} g(m)$. -/
theorem sum_range_mul_div {K : ℕ} (hK : 0 < K) (g : ℕ → ℝ) (M : ℕ) :
    (∑ t ∈ Finset.range (M * K), g (t / K)) = (K : ℝ) * ∑ m ∈ Finset.range M, g m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hblock : ∀ t ∈ Finset.range K, (M * K + t) / K = M := by
      intro t ht
      have hdiv : (K * M + t) / K = M + t / K := Nat.mul_add_div hK M t
      rw [Nat.mul_comm M K, hdiv, Nat.div_eq_zero_iff.mpr (Or.inr (Finset.mem_range.mp ht)),
        add_zero]
    rw [Finset.sum_congr rfl fun t ht ↦ congrArg g (hblock t ht)]
    simp

/-- Exact decomposition of a block-indexed sum over `Finset.range T` (`0 < K`) into `T / K` full
blocks of length `K` and a remainder block of length `T % K`. -/
theorem sum_range_div_eq {K : ℕ} (hK : 0 < K) (g : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, g (t / K)) =
      (K : ℝ) * (∑ m ∈ Finset.range (T / K), g m) + ((T % K : ℕ) : ℝ) * g (T / K) := by
  have hdiv_mod : (T / K) * K + T % K = T := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod T K
  conv_lhs => rw [← hdiv_mod]
  rw [Finset.sum_range_add, sum_range_mul_div hK g (T / K)]
  congr 1
  have hrem : ∀ t ∈ Finset.range (T % K), ((T / K) * K + t) / K = T / K := by
    intro t ht
    have hlt : t < K := (Finset.mem_range.mp ht).trans (Nat.mod_lt T hK)
    have hdiv : (K * (T / K) + t) / K = T / K + t / K := Nat.mul_add_div hK (T / K) t
    rw [Nat.mul_comm (T / K) K, hdiv, Nat.div_eq_zero_iff.mpr (Or.inr hlt), add_zero]
  rw [Finset.sum_congr rfl fun t ht ↦ congrArg g (hrem t ht)]
  simp

/-- For any nonnegative block function `g : ℕ → ℝ` and `0 < K`,
$\sum_{t=0}^{T-1} g(\lfloor t / K \rfloor) \leq K \sum_{m=0}^{\lfloor T / K \rfloor} g(m)$. -/
theorem sum_range_div_le {K : ℕ} (hK : 0 < K) {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m) (T : ℕ) :
    (∑ t ∈ Finset.range T, g (t / K)) ≤ (K : ℝ) * ∑ m ∈ Finset.range (T / K + 1), g m := by
  rw [sum_range_div_eq hK g T, Finset.sum_range_succ, mul_add]
  have hrem_le : ((T % K : ℕ) : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Nat.mod_lt T hK).le
  linarith [mul_le_mul_of_nonneg_right hrem_le (hg (T / K))]

/-- Finite-horizon geometric-sum upper bound for the reciprocal exponential growth batch size:
for `0 < b₀`, `1 < γ`, and `0 < K`,
$\sum_{t=0}^{T-1} b_t^{-1} \leq
\frac{K (1 - \gamma^{-\lfloor T / K \rfloor - 1})}{b_0 (1 - \gamma^{-1})}$. -/
theorem sum_range_inv_expGrowthBS_le_finite {b₀ γ : ℝ} (hb₀ : 0 < b₀) (hγ : 1 < γ)
    {K : ℕ} (hK : 0 < K) (T : ℕ) :
    (∑ t ∈ Finset.range T, (expGrowthBS b₀ γ K t)⁻¹) ≤
      (K : ℝ) * (1 - (γ⁻¹) ^ (T / K + 1)) / (b₀ * (1 - γ⁻¹)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_inv_lt : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hsub_ne : 1 - γ⁻¹ ≠ 0 := sub_ne_zero.mpr hγ_inv_lt.ne'
  have hgeom : (∑ m ∈ Finset.range (T / K + 1), (γ⁻¹) ^ m) =
      (1 - (γ⁻¹) ^ (T / K + 1)) / (1 - γ⁻¹) := by
    apply (eq_div_iff hsub_ne).mpr
    have htele := Finset.sum_range_sub' (fun m : ℕ ↦ (γ⁻¹) ^ m) (T / K + 1)
    have hpt : ∀ m : ℕ, (γ⁻¹) ^ m - (γ⁻¹) ^ (m + 1) = (γ⁻¹) ^ m * (1 - γ⁻¹) :=
      fun _ ↦ by ring
    simp_rw [hpt, ← Finset.sum_mul, pow_zero] at htele
    exact htele
  have hpt : ∀ t : ℕ, (expGrowthBS b₀ γ K t)⁻¹ = b₀⁻¹ * (γ⁻¹) ^ (t / K) := by
    intro t
    unfold expGrowthBS
    rw [mul_inv, inv_pow]
  simp_rw [hpt, ← Finset.mul_sum]
  have hblock := sum_range_div_le hK (g := fun m ↦ (γ⁻¹) ^ m) (fun m ↦ by positivity) T
  rw [hgeom] at hblock
  have hmul := mul_le_mul_of_nonneg_left hblock (inv_nonneg.mpr hb₀.le)
  refine hmul.trans_eq ?_
  field_simp [hb₀.ne', hsub_ne]

/-- Uniform reciprocal sum upper bound for the exponential growth batch size:
for `0 < b₀`, `1 < γ`, and `0 < K`,
$\sum_{t=0}^{T-1} b_t^{-1} \leq \frac{K \gamma}{b_0 (\gamma - 1)}$. -/
theorem sum_range_inv_expGrowthBS_le {b₀ γ : ℝ} (hb₀ : 0 < b₀) (hγ : 1 < γ)
    {K : ℕ} (hK : 0 < K) (T : ℕ) :
    (∑ t ∈ Finset.range T, (expGrowthBS b₀ γ K t)⁻¹) ≤
      (K : ℝ) * γ / (b₀ * (γ - 1)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  have h1_sub_inv : 0 < 1 - γ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hγ)
  refine (sum_range_inv_expGrowthBS_le_finite hb₀ hγ hK T).trans ?_
  have hnum_le : (K : ℝ) * (1 - (γ⁻¹) ^ (T / K + 1)) ≤ (K : ℝ) * 1 := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    linarith [pow_nonneg (inv_nonneg.mpr hγ_pos.le) (T / K + 1)]
  have hdiv_le :
      (K : ℝ) * (1 - (γ⁻¹) ^ (T / K + 1)) / (b₀ * (1 - γ⁻¹)) ≤
        (K : ℝ) * 1 / (b₀ * (1 - γ⁻¹)) :=
    div_le_div_of_nonneg_right hnum_le (mul_pos hb₀ h1_sub_inv).le
  refine hdiv_le.trans_eq ?_
  field_simp [hb₀.ne', hγ_pos.ne', hγ_sub.ne', h1_sub_inv.ne']

/-! ### 3. Real-Axis `riemannZeta` Series Properties and Polynomial Batch-Size Bounds -/

/-- For `1 < c`, the $p$-series `fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ c` is summable. -/
theorem summable_one_div_nat_add_one_rpow {c : ℝ} (hc : 1 < c) :
    Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ c) := by
  have h := (Real.summable_one_div_nat_rpow (p := c)).mpr hc
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

/-- For real `c > 1`, `(riemannZeta (c : ℂ)).re` equals the real $p$-series
$\sum_{m=0}^\infty \frac{1}{(m + 1)^c}$. -/
theorem re_riemannZeta_eq_tsum {c : ℝ} (hc : 1 < c) :
    (riemannZeta (c : ℂ)).re = ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ c := by
  have hs : 1 < (c : ℂ).re := by simpa using hc
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hterm : ∀ n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (c : ℂ) =
      (((1 : ℝ) / ((n : ℝ) + 1) ^ c : ℝ) : ℂ) := by
    intro n
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_cpow hn_nn c]
    push_cast
    rfl
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Any finite partial sum of `1 / ((m : ℝ) + 1) ^ c` (`1 < c`) is bounded above by
`(riemannZeta (c : ℂ)).re`. -/
theorem sum_range_one_div_nat_add_one_rpow_le_re_riemannZeta {c : ℝ} (hc : 1 < c) (M : ℕ) :
    (∑ m ∈ Finset.range M, (1 : ℝ) / ((m : ℝ) + 1) ^ c) ≤ (riemannZeta (c : ℂ)).re := by
  rw [re_riemannZeta_eq_tsum hc]
  exact (summable_one_div_nat_add_one_rpow hc).sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity

/-- For `1 < c`, `1 ≤ (riemannZeta (c : ℂ)).re`. -/
theorem one_le_re_riemannZeta {c : ℝ} (hc : 1 < c) :
    1 ≤ (riemannZeta (c : ℂ)).re := by
  have h := sum_range_one_div_nat_add_one_rpow_le_re_riemannZeta hc 1
  simpa using h

/-- For `1 < c`, `0 < (riemannZeta (c : ℂ)).re`. -/
theorem re_riemannZeta_pos {c : ℝ} (hc : 1 < c) :
    0 < (riemannZeta (c : ℂ)).re :=
  zero_lt_one.trans_le (one_le_re_riemannZeta hc)

/-- Antitone monotonicity of `c ↦ (riemannZeta (c : ℂ)).re` on `(1, ∞)`: for `1 < c₁ ≤ c₂`,
`(riemannZeta (c₂ : ℂ)).re ≤ (riemannZeta (c₁ : ℂ)).re`. -/
theorem re_riemannZeta_anti {c₁ c₂ : ℝ} (hc₁ : 1 < c₁) (hcc : c₁ ≤ c₂) :
    (riemannZeta (c₂ : ℂ)).re ≤ (riemannZeta (c₁ : ℂ)).re := by
  have hc₂ : 1 < c₂ := hc₁.trans_le hcc
  rw [re_riemannZeta_eq_tsum hc₂, re_riemannZeta_eq_tsum hc₁]
  exact (summable_one_div_nat_add_one_rpow hc₂).tsum_le_tsum
    (fun m ↦ by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) c₁)
        (Real.rpow_le_rpow_of_exponent_le hm1 hcc))
    (summable_one_div_nat_add_one_rpow hc₁)

/-- Asymptotic limit $\lim_{c \to \infty} \mathrm{Re}\,\zeta(c) = 1$ along the real axis. -/
theorem tendsto_re_riemannZeta_atTop :
    Tendsto (fun c : ℝ ↦ (riemannZeta (c : ℂ)).re) atTop (𝓝 1) := by
  let S₂ : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ (2 : ℝ)
  have hS₂_sum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ (2 : ℝ)) := by
    have h := summable_one_div_nat_add_one_rpow (c := 2) one_lt_two
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      (summable_nat_add_iff 1).mpr h
  have hupper_ev : ∀ᶠ c : ℝ in atTop,
      (riemannZeta (c : ℂ)).re ≤ 1 + (2 : ℝ) ^ (-(c - 2)) * S₂ := by
    filter_upwards [Filter.Ici_mem_atTop (2 : ℝ)] with c hc2
    have hc1 : 1 < c := lt_of_lt_of_le one_lt_two hc2
    rw [re_riemannZeta_eq_tsum hc1,
      (summable_one_div_nat_add_one_rpow hc1).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
    have htail_sum : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ c) :=
      (summable_nat_add_iff 1).mpr (summable_one_div_nat_add_one_rpow hc1)
    have hpt : ∀ k : ℕ,
        (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ c ≤
          (2 : ℝ) ^ (-(c - 2)) * ((1 : ℝ) / ((k : ℝ) + 2) ^ (2 : ℝ)) := by
      intro k
      have hk2_eq : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rw [hk2_eq]
      have hk2_ge : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hexp : c = (c - 2) + 2 := by ring
      have hrpow_ge : (2 : ℝ) ^ (c - 2) * ((k : ℝ) + 2) ^ (2 : ℝ) ≤ ((k : ℝ) + 2) ^ c := by
        nth_rw 2 [hexp]
        rw [Real.rpow_add hk2_pos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow zero_le_two hk2_ge (sub_nonneg.mpr hc2)) (by positivity)
      have hinv := one_div_le_one_div_of_le
        (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hk2_pos 2)) hrpow_ge
      refine hinv.trans_eq ?_
      rw [Real.rpow_neg zero_le_two]
      field_simp
    have htsum_le := htail_sum.tsum_le_tsum hpt (hS₂_sum.mul_left _)
    rw [tsum_mul_left] at htsum_le
    linarith
  have hlower_ev : ∀ᶠ c : ℝ in atTop, 1 ≤ (riemannZeta (c : ℂ)).re := by
    filter_upwards [Filter.Ioi_mem_atTop (1 : ℝ)] with c hc1
    exact one_le_re_riemannZeta hc1
  have htend_pow : Tendsto (fun c : ℝ ↦ (2 : ℝ) ^ (-(c - 2))) atTop (𝓝 0) := by
    have hsub : (fun c : ℝ ↦ (2 : ℝ) ^ (-(c - 2))) = fun c : ℝ ↦ (2 : ℝ) ^ (-(c + -2)) := by
      ext c; rw [sub_eq_add_neg]
    rw [hsub]
    exact (tendsto_rpow_atBot_of_base_gt_one (b := 2) one_lt_two).comp
      (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (-2) tendsto_id))
  have htend_rhs : Tendsto (fun c : ℝ ↦ 1 + (2 : ℝ) ^ (-(c - 2)) * S₂) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (htend_pow.mul_const S₂)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs hlower_ev hupper_ev

/-- Reciprocal sum upper bound for the polynomial growth batch size with exact exponent `c`:
for `0 < a`, `0 < b₀`, `1 < c`, and `0 < K`,
$\sum_{t=0}^{T-1} b_t^{-1} \leq \frac{K \,\mathrm{Re}\,\zeta(c)}{(\min(a, b_0))^c}$. -/
theorem sum_range_inv_polyGrowthBS_le {a b₀ c : ℝ} (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c)
    {K : ℕ} (hK : 0 < K) (T : ℕ) :
    (∑ t ∈ Finset.range T, (polyGrowthBS a b₀ c K t)⁻¹) ≤
      (K : ℝ) * (riemannZeta (c : ℂ)).re / (min a b₀) ^ c := by
  let a_min : ℝ := min a b₀
  have hamin_pos : 0 < a_min := lt_min ha hb₀
  have hamin_rpow_pos : 0 < a_min ^ c := Real.rpow_pos_of_pos hamin_pos c
  have hterm_le : ∀ m : ℕ,
      ((a * (m : ℝ) + b₀) ^ c)⁻¹ ≤ (a_min ^ c)⁻¹ * ((1 : ℝ) / ((m : ℝ) + 1) ^ c) := by
    intro m
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlin : a_min * ((m : ℝ) + 1) ≤ a * (m : ℝ) + b₀ := by
      have h1 : a_min ≤ a := min_le_left a b₀
      have h2 : a_min ≤ b₀ := min_le_right a b₀
      have h3 : a_min * (m : ℝ) ≤ a * (m : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg m)
      linarith
    have hrpow : a_min ^ c * ((m : ℝ) + 1) ^ c ≤ (a * (m : ℝ) + b₀) ^ c := by
      rw [← Real.mul_rpow hamin_pos.le hm1_pos.le]
      exact Real.rpow_le_rpow (mul_nonneg hamin_pos.le hm1_pos.le) hlin (zero_lt_one.trans hc).le
    rw [one_div, ← mul_inv]
    exact inv_anti₀ (mul_pos hamin_rpow_pos (Real.rpow_pos_of_pos hm1_pos c)) hrpow
  calc (∑ t ∈ Finset.range T, (polyGrowthBS a b₀ c K t)⁻¹)
      ≤ (K : ℝ) * ∑ m ∈ Finset.range (T / K + 1), ((a * (m : ℝ) + b₀) ^ c)⁻¹ :=
        sum_range_div_le hK (g := fun m ↦ ((a * (m : ℝ) + b₀) ^ c)⁻¹)
          (fun m ↦ by positivity) T
    _ ≤ (K : ℝ) * ∑ m ∈ Finset.range (T / K + 1),
          (a_min ^ c)⁻¹ * ((1 : ℝ) / ((m : ℝ) + 1) ^ c) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hterm_le m) (Nat.cast_nonneg K)
    _ = (K : ℝ) * (a_min ^ c)⁻¹ *
          ∑ m ∈ Finset.range (T / K + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ c := by
        rw [← Finset.mul_sum, mul_assoc]
    _ ≤ (K : ℝ) * (a_min ^ c)⁻¹ * (riemannZeta (c : ℂ)).re :=
        mul_le_mul_of_nonneg_left
          (sum_range_one_div_nat_add_one_rpow_le_re_riemannZeta hc (T / K + 1))
          (by positivity)
    _ = (K : ℝ) * (riemannZeta (c : ℂ)).re / a_min ^ c := by ring

/-- Reciprocal sum upper bound for the polynomial growth batch size in the floor-exponent form:
when `1 ≤ min a b₀`, `1 < c`, and `0 < K`,
$\sum_{t=0}^{T-1} b_t^{-1} \leq
\frac{K \,\mathrm{Re}\,\zeta(c)}{(\min(a, b_0))^{\lfloor c \rfloor}}$. -/
theorem sum_range_inv_polyGrowthBS_le_natFloor {a b₀ c : ℝ} (hamin1 : 1 ≤ min a b₀) (hc : 1 < c)
    {K : ℕ} (hK : 0 < K) (T : ℕ) :
    (∑ t ∈ Finset.range T, (polyGrowthBS a b₀ c K t)⁻¹) ≤
      (K : ℝ) * (riemannZeta (c : ℂ)).re / (min a b₀) ^ (⌊c⌋₊) := by
  have hamin_pos : 0 < min a b₀ := zero_lt_one.trans_le hamin1
  have ha : 0 < a := hamin_pos.trans_le (min_le_left a b₀)
  have hb₀ : 0 < b₀ := hamin_pos.trans_le (min_le_right a b₀)
  refine (sum_range_inv_polyGrowthBS_le ha hb₀ hc hK T).trans ?_
  have hpow_le : (min a b₀) ^ (⌊c⌋₊) ≤ (min a b₀) ^ c := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hamin1 (Nat.floor_le (zero_lt_one.trans hc).le)
  have hnum_nn : 0 ≤ (K : ℝ) * (riemannZeta (c : ℂ)).re :=
    mul_nonneg (Nat.cast_nonneg K) (re_riemannZeta_pos hc).le
  exact div_le_div_of_nonneg_left hnum_nn (pow_pos hamin_pos ⌊c⌋₊) hpow_le

end Papers.arxiv_2501_18164
