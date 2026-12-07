module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Firmino, Laurentiu Leustean, "Rates
   of (T-)asymptotic regularity of the generalized Krasnoselskii-Mann-type iteration",
   arXiv:2501.09523, https://arxiv.org/abs/2501.09523v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRates.Basic
public import Mathlib.Analysis.Normed.Group.Defs

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Quantitative Lemmas, Moduli of Liminf, and Series Bounds

This module formalizes Section 3 of Paulo Firmino and Laurențiu Leuștean, *Rates of
(T-)asymptotic regularity of the generalized Krasnoselskii-Mann-type iteration*
(`arXiv:2501.09523v2`), excluding the iterate bound `\label{lemma-upper-bound-xnz}` (which depends
on the generalized Krasnoselskii-Mann iteration and is formalized in `LiminfModulus.lean`):

- Upper bounds on partial sums and infinite sums of nonnegative series with a Cauchy modulus,
  together with the induced rate of convergence to $0$ of the terms.
- Lower bound $n \le \theta(n)$ for rates of divergence of series with terms in $[0, 1)$.
- Cauchy moduli for positive integer linear combinations of sequences and series.
- The modulus of liminf (`IsLiminfModulus`), its characterization via frequent visits below
  $(k + 1)^{-1}$ and `Filter.liminf`, and the convergence-rate lemma for sequences satisfying
  $a_{n+1} \le a_n + b_n$ with $\sum b_n < \infty$.
- Series upper-bound helpers for the quantitative parameter conditions `(C1)` and `(C3)`, as well
  as zero-series helpers for the exact convex-combination ($\alpha_n + \beta_n = 1$) and
  error-free ($r_n = 0$) regimes.

## Main declarations

- `one_le_of_sum_range_add_one_le`, `sum_range_le_of_isSeriesCauchyModulus`,
  `tsum_le_of_isSeriesCauchyModulus`, `isRateOfConvergence_zero_of_isSeriesCauchyModulus`
- `le_of_isRateOfDivergence_of_mem_Ico`
- `isCauchyModulus_linearComb_nat`, `isSeriesCauchyModulus_linearComb_nat`
- `IsLiminfModulus`, `isLiminfModulus_def`, `isLiminfModulus_iff`
- `frequently_lt_of_isLiminfModulus`, `exists_isLiminfModulus_iff_frequently`,
  `liminf_eq_zero_of_isLiminfModulus`, `exists_isLiminfModulus_iff_liminf_eq_zero`,
  `isRateOfConvergence_zero_of_isLiminfModulus`
- `sum_le_of_isSeriesCauchyModulus_of_tsum_le`, `tsum_sub_add_le_of_ceil_add_one`,
  `tsum_norm_le_of_ceil_add_one`, `isSeriesCauchyModulus_zero`, `tsum_zero_le_zero`

## Source correspondence

- `main.tex` (Section 3, lines 337–475):
  - `\label{lemma-series-conv-upper-bound}`, `\label{lemma-series-upper-bound}`:
    `one_le_of_sum_range_add_one_le`, `sum_range_le_of_isSeriesCauchyModulus`,
    `tsum_le_of_isSeriesCauchyModulus`.
  - `\label{lemma-series-conv}`: `isRateOfConvergence_zero_of_isSeriesCauchyModulus`.
  - `\label{divergence-rate-geq-k}`: `le_of_isRateOfDivergence_of_mem_Ico`.
  - `\label{cauchy-modulus-linear-comb}`: `isCauchyModulus_linearComb_nat`,
    `isSeriesCauchyModulus_linearComb_nat`.
  - Section 3.1: `IsLiminfModulus`,
    `frequently_lt_of_isLiminfModulus`, `exists_isLiminfModulus_iff_frequently`,
    `liminf_eq_zero_of_isLiminfModulus`, `exists_isLiminfModulus_iff_liminf_eq_zero`,
    `isRateOfConvergence_zero_of_isLiminfModulus`.
  - Section 3.2 (`\eqref{Mabn-Mrn-upper-bounds-series}`,
    `\eqref{Mabn-Mrn-upper-bounds-series-used}`): `sum_le_of_isSeriesCauchyModulus_of_tsum_le`,
    `tsum_sub_add_le_of_ceil_add_one`, `tsum_norm_le_of_ceil_add_one`,
    `isSeriesCauchyModulus_zero`, `tsum_zero_le_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_09523

open Filter Finset Set

section SeriesAndDivergenceBounds

/-- From a nonnegative sequence $a : \mathbb{N} \to \mathbb{R}$ and a natural-number bound
$\sum_{i=0}^{N-1} a_i + 1 \le M$, it follows automatically that $1 \le M$. -/
theorem one_le_of_sum_range_add_one_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {N M : ℕ}
    (hM : (∑ i ∈ Finset.range N, a i) + 1 ≤ (M : ℝ)) : 1 ≤ M := by
  have hsum : 0 ≤ ∑ i ∈ Finset.range N, a i := Finset.sum_nonneg fun i _ ↦ ha i
  exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))

/-- If $(a_n)$ is nonnegative and $\sum_{n=0}^\infty a_n$ has Cauchy modulus $\varphi$, then
every partial sum $\sum_{i=0}^{N-1} a_i$ is bounded above by any natural number $M$ satisfying
$\sum_{i=0}^{\varphi(0)} a_i + 1 \le M$. -/
theorem sum_range_le_of_isSeriesCauchyModulus {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {φ : ℕ → ℕ} (hφ : IsSeriesCauchyModulus a φ) {M : ℕ}
    (hM : (∑ i ∈ Finset.range (φ 0 + 1), a i) + 1 ≤ (M : ℝ)) :
    ∀ N : ℕ, ∑ i ∈ Finset.range N, a i ≤ (M : ℝ) := by
  intro N
  rcases le_or_gt N (φ 0 + 1) with hN | hN
  · have hle : ∑ i ∈ Finset.range N, a i ≤ ∑ i ∈ Finset.range (φ 0 + 1), a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun i _ _ ↦ ha i
    linarith
  · have hsplit := Finset.sum_range_add_sum_Ico a (by omega : φ 0 + 1 ≤ N)
    have hico : Finset.Ico (φ 0 + 1) N = Finset.Icc (φ 0 + 1) (φ 0 + (N - (φ 0 + 1))) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    have htail := sum_Icc_le_of_isSeriesCauchyModulus ha hφ (k := 0) (n := φ 0) le_rfl
      (N - (φ 0 + 1))
    rw [← hico] at htail
    norm_num at htail
    linarith

/-- If $(a_n)$ is nonnegative and $\sum_{n=0}^\infty a_n$ has Cauchy modulus $\varphi$, then
$\sum_{n=0}^\infty a_n \le M$ for every natural number $M$ satisfying
$\sum_{i=0}^{\varphi(0)} a_i + 1 \le M$. -/
theorem tsum_le_of_isSeriesCauchyModulus {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {φ : ℕ → ℕ} (hφ : IsSeriesCauchyModulus a φ) {M : ℕ}
    (hM : (∑ i ∈ Finset.range (φ 0 + 1), a i) + 1 ≤ (M : ℝ)) :
    ∑' n : ℕ, a n ≤ (M : ℝ) :=
  (summable_of_isSeriesCauchyModulus ha hφ).tsum_le_of_sum_range_le
    (sum_range_le_of_isSeriesCauchyModulus ha hφ hM)

/-- If $(a_n)$ is nonnegative and $\sum_{n=0}^\infty a_n$ has Cauchy modulus $\varphi$, then
$(a_n)$ converges to $0$ with rate $\psi(k) = \varphi(k) + 1$. -/
theorem isRateOfConvergence_zero_of_isSeriesCauchyModulus {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {φ : ℕ → ℕ} (hφ : IsSeriesCauchyModulus a φ) :
    IsRateOfConvergence a 0 (fun k ↦ φ k + 1) := by
  intro k n hn
  dsimp only at hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)]
  have htail := sum_Icc_le_of_isSeriesCauchyModulus ha hφ (k := k) (n := n - 1)
    (by omega : φ k ≤ n - 1) 1
  have hsing : Finset.Icc (n - 1 + 1) (n - 1 + 1) = {n} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_singleton]
    omega
  rwa [hsing, Finset.sum_singleton] at htail

/-- If $a_n \in [0, 1)$ for all $n \in \mathbb{N}$ and $\theta$ is a rate of divergence of
$\sum_{n=0}^\infty a_n$, then $n \le \theta(n)$ for all $n \in \mathbb{N}$. -/
theorem le_of_isRateOfDivergence_of_mem_Ico {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Ico (0 : ℝ) 1)
    {θ : ℕ → ℕ} (hθ : IsRateOfDivergence a θ) : ∀ n : ℕ, n ≤ θ n := by
  intro n
  by_contra! hlt
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hsub : ∑ i ∈ Finset.range (θ n + 1), a i ≤ ∑ i ∈ Finset.range n, a i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ ↦ (ha i).1
  have hlt_sum : ∑ i ∈ Finset.range n, a i < ∑ _i ∈ Finset.range n, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn_pos.ne') fun i _ ↦ (ha i).2
  have hones : ∑ _i ∈ Finset.range n, (1 : ℝ) = (n : ℝ) := by simp
  linarith [hθ n]

end SeriesAndDivergenceBounds

section LinearCombinationsNat

/-- For positive natural multipliers $s, t \ge 1$, if $\varphi_1$ and $\varphi_2$ are Cauchy
moduli of $(a_n)$ and $(b_n)$ respectively, then
$k \mapsto \max(\varphi_1(2 s (k + 1) - 1), \varphi_2(2 t (k + 1) - 1))$ is a Cauchy modulus of
$(s a_n + t b_n)$. -/
theorem isCauchyModulus_linearComb_nat {a b : ℕ → ℝ} {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {φ₁ φ₂ : ℕ → ℕ} (hφ₁ : IsCauchyModulus a φ₁) (hφ₂ : IsCauchyModulus b φ₂) :
    IsCauchyModulus (fun n ↦ (s : ℝ) * a n + (t : ℝ) * b n)
      (fun k ↦ max (φ₁ (2 * s * (k + 1) - 1)) (φ₂ (2 * t * (k + 1) - 1))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hlin := isCauchyModulus_linearComb hs_pos ht_pos hφ₁ hφ₂
  have hmod : (fun k : ℕ ↦ max (φ₁ (Nat.ceil (2 * (s : ℝ) * ((k : ℝ) + 1)) - 1))
      (φ₂ (Nat.ceil (2 * (t : ℝ) * ((k : ℝ) + 1)) - 1))) =
      fun k ↦ max (φ₁ (2 * s * (k + 1) - 1)) (φ₂ (2 * t * (k + 1) - 1)) := by
    ext k
    have hcs : Nat.ceil (2 * (s : ℝ) * ((k : ℝ) + 1)) = 2 * s * (k + 1) := by
      rw [show 2 * (s : ℝ) * ((k : ℝ) + 1) = ((2 * s * (k + 1) : ℕ) : ℝ) by push_cast; ring,
        Nat.ceil_natCast]
    have hct : Nat.ceil (2 * (t : ℝ) * ((k : ℝ) + 1)) = 2 * t * (k + 1) := by
      rw [show 2 * (t : ℝ) * ((k : ℝ) + 1) = ((2 * t * (k + 1) : ℕ) : ℝ) by push_cast; ring,
        Nat.ceil_natCast]
    rw [hcs, hct]
  rwa [hmod] at hlin

/-- For positive natural multipliers $s, t \ge 1$, if $\varphi_1$ and $\varphi_2$ are Cauchy
moduli of $\sum_{n=0}^\infty a_n$ and $\sum_{n=0}^\infty b_n$ respectively, then
$k \mapsto \max(\varphi_1(2 s (k + 1) - 1), \varphi_2(2 t (k + 1) - 1))$ is a Cauchy modulus of
$\sum_{n=0}^\infty (s a_n + t b_n)$. -/
theorem isSeriesCauchyModulus_linearComb_nat {a b : ℕ → ℝ} {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {φ₁ φ₂ : ℕ → ℕ} (hφ₁ : IsSeriesCauchyModulus a φ₁) (hφ₂ : IsSeriesCauchyModulus b φ₂) :
    IsSeriesCauchyModulus (fun n ↦ (s : ℝ) * a n + (t : ℝ) * b n)
      (fun k ↦ max (φ₁ (2 * s * (k + 1) - 1)) (φ₂ (2 * t * (k + 1) - 1))) := by
  have hsum : (fun n ↦ ∑ i ∈ Finset.range (n + 1), ((s : ℝ) * a i + (t : ℝ) * b i)) =
      fun n ↦ (s : ℝ) * (∑ i ∈ Finset.range (n + 1), a i) +
        (t : ℝ) * (∑ i ∈ Finset.range (n + 1), b i) := by
    ext n
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [isSeriesCauchyModulus_def, hsum]
  exact isCauchyModulus_linearComb_nat hs ht hφ₁ hφ₂

end LinearCombinationsNat

section LiminfModulus

/-- A mapping $\delta : \mathbb{N} \times \mathbb{N} \to \mathbb{N}$ is a *modulus of liminf* for
a real sequence $(a_n)_{n \in \mathbb{N}}$ if for every $k, L \in \mathbb{N}$ there exists
$N \in [L, \delta(k, L)]$ such that $a_N < (k + 1)^{-1}$. -/
def IsLiminfModulus (a : ℕ → ℝ) (δ : ℕ → ℕ → ℕ) : Prop :=
  ∀ k L : ℕ, ∃ N ∈ Set.Icc L (δ k L), a N < 1 / ((k : ℝ) + 1)

/-- Definitional equality for `IsLiminfModulus`. -/
theorem isLiminfModulus_def (a : ℕ → ℝ) (δ : ℕ → ℕ → ℕ) :
    IsLiminfModulus a δ =
      (∀ k L : ℕ, ∃ N ∈ Set.Icc L (δ k L), a N < 1 / ((k : ℝ) + 1)) :=
  rfl

/-- Characterization of `IsLiminfModulus`. -/
@[simp, grind =]
theorem isLiminfModulus_iff {a : ℕ → ℝ} {δ : ℕ → ℕ → ℕ} :
    IsLiminfModulus a δ ↔ ∀ k L : ℕ, ∃ N ∈ Set.Icc L (δ k L), a N < 1 / ((k : ℝ) + 1) :=
  Iff.rfl

/-- If $\delta$ is a modulus of liminf for $(a_n)$, then $a_n < (k + 1)^{-1}$ holds frequently
along `Filter.atTop` for every $k \in \mathbb{N}$. -/
theorem frequently_lt_of_isLiminfModulus {a : ℕ → ℝ} {δ : ℕ → ℕ → ℕ}
    (hδ : IsLiminfModulus a δ) (k : ℕ) :
    ∃ᶠ n in Filter.atTop, a n < 1 / ((k : ℝ) + 1) := by
  rw [Filter.frequently_atTop]
  intro L
  obtain ⟨N, hN, haN⟩ := hδ k L
  exact ⟨N, hN.1, haN⟩

/-- A sequence $(a_n)$ admits a modulus of liminf if and only if $a_n < (k + 1)^{-1}$ frequently
as $n \to \infty$ for every $k \in \mathbb{N}$. -/
theorem exists_isLiminfModulus_iff_frequently {a : ℕ → ℝ} :
    (∃ δ : ℕ → ℕ → ℕ, IsLiminfModulus a δ) ↔
      ∀ k : ℕ, ∃ᶠ n in Filter.atTop, a n < 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨δ, hδ⟩ k
    exact frequently_lt_of_isLiminfModulus hδ k
  · intro h
    have hex : ∀ k L : ℕ, ∃ N : ℕ, L ≤ N ∧ a N < 1 / ((k : ℝ) + 1) :=
      fun k L ↦ Filter.frequently_atTop.mp (h k) L
    classical
    refine ⟨fun k L ↦ (hex k L).choose, fun k L ↦ ?_⟩
    have hspec := (hex k L).choose_spec
    exact ⟨(hex k L).choose, ⟨hspec.1, le_rfl⟩, hspec.2⟩

/-- If $(a_n)$ is nonnegative and admits a modulus of liminf $\delta$, then
$\liminf_{n \to \infty} a_n = 0$. -/
theorem liminf_eq_zero_of_isLiminfModulus {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {δ : ℕ → ℕ → ℕ} (hδ : IsLiminfModulus a δ) :
    Filter.liminf a Filter.atTop = 0 := by
  have hfreq0 : ∃ᶠ n in Filter.atTop, a n ≤ 1 :=
    (frequently_lt_of_isLiminfModulus hδ 0).mono fun n hn ↦ by
      have hn' : a n < 1 := by simpa using hn
      exact hn'.le
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop a :=
    Filter.IsCoboundedUnder.of_frequently_le hfreq0
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop a :=
    Filter.isBoundedUnder_of ⟨0, ha⟩
  refine le_antisymm ?_ (Filter.le_liminf_of_le hcobdd (Eventually.of_forall ha))
  refine Filter.liminf_le_of_le hbdd fun b hb ↦ ?_
  by_contra! hb_pos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hb_pos
  obtain ⟨n, han, hbn⟩ := ((frequently_lt_of_isLiminfModulus hδ k).and_eventually hb).exists
  linarith

/-- For a nonnegative sequence $(a_n)$ that is cobounded below along `Filter.atTop` (in
particular, whenever $(a_n)$ is bounded above), $(a_n)$ admits a modulus of liminf if and only
if $\liminf_{n \to \infty} a_n = 0$. -/
theorem exists_isLiminfModulus_iff_liminf_eq_zero {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop a) :
    (∃ δ : ℕ → ℕ → ℕ, IsLiminfModulus a δ) ↔ Filter.liminf a Filter.atTop = 0 := by
  constructor
  · rintro ⟨δ, hδ⟩
    exact liminf_eq_zero_of_isLiminfModulus ha hδ
  · intro hlim
    rw [exists_isLiminfModulus_iff_frequently]
    intro k
    refine Filter.frequently_lt_of_liminf_lt hcobdd ?_
    rw [hlim]
    positivity

private lemma le_add_sum_Ico_of_step_le {a b : ℕ → ℝ} (hstep : ∀ n, a (n + 1) ≤ a n + b n)
    (n m : ℕ) : a (n + m) ≤ a n + ∑ i ∈ Finset.Ico n (n + m), b i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep_nm := hstep (n + m)
    have hico : ∑ i ∈ Finset.Ico n (n + m + 1), b i =
        ∑ i ∈ Finset.Ico n (n + m), b i + b (n + m) :=
      Finset.sum_Ico_succ_top (by omega : n ≤ n + m) b
    rw [← Nat.add_assoc]
    linarith

/-- If $(a_n)$ and $(b_n)$ are nonnegative, $\delta$ is a modulus of liminf for $(a_n)$,
$\psi$ is a Cauchy modulus of $\sum_{n=0}^\infty b_n$, and $a_{n+1} \le a_n + b_n$ for all
$n \in \mathbb{N}$, then $\lim_{n \to \infty} a_n = 0$ with rate of convergence
$\varphi(k) = \delta(2k + 1, \psi(2k + 1) + 1)$. -/
theorem isRateOfConvergence_zero_of_isLiminfModulus {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) {δ : ℕ → ℕ → ℕ} {ψ : ℕ → ℕ} (hδ : IsLiminfModulus a δ)
    (hψ : IsSeriesCauchyModulus b ψ) (hstep : ∀ n, a (n + 1) ≤ a n + b n) :
    IsRateOfConvergence a 0 (fun k ↦ δ (2 * k + 1) (ψ (2 * k + 1) + 1)) := by
  intro k n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)]
  obtain ⟨N, hN, haN⟩ := hδ (2 * k + 1) (ψ (2 * k + 1) + 1)
  have hN_le_n : N ≤ n := hN.2.trans hn
  have hrec : a n ≤ a N + ∑ i ∈ Finset.Ico N n, b i := by
    simpa [Nat.add_sub_of_le hN_le_n] using le_add_sum_Ico_of_step_le hstep N (n - N)
  have hsub : Finset.Ico N n ⊆
      Finset.Icc (ψ (2 * k + 1) + 1) (ψ (2 * k + 1) + (n - (ψ (2 * k + 1) + 1))) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Icc]
    have hψ_le_N : ψ (2 * k + 1) + 1 ≤ N := hN.1
    omega
  have hsum_le : ∑ i ∈ Finset.Ico N n, b i ≤
      ∑ i ∈ Finset.Icc (ψ (2 * k + 1) + 1) (ψ (2 * k + 1) + (n - (ψ (2 * k + 1) + 1))), b i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hb i
  have htail := sum_Icc_le_of_isSeriesCauchyModulus hb hψ (k := 2 * k + 1)
    (n := ψ (2 * k + 1)) le_rfl (n - (ψ (2 * k + 1) + 1))
  have hhalf : 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) + 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) =
      1 / ((k : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  linarith

end LiminfModulus

section ParameterSeriesHelpers

/-- Every finite partial sum of a nonnegative series with a Cauchy modulus is bounded above by any
upper bound on its infinite sum. -/
theorem sum_le_of_isSeriesCauchyModulus_of_tsum_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {φ : ℕ → ℕ} (hφ : IsSeriesCauchyModulus a φ) {c : ℝ} (hc : ∑' n : ℕ, a n ≤ c)
    (s : Finset ℕ) : ∑ i ∈ s, a i ≤ c :=
  ((summable_of_isSeriesCauchyModulus ha hφ).sum_le_tsum s fun i _ ↦ ha i).trans hc

/-- If $\alpha_n + \beta_n \le 1$ for all $n \in \mathbb{N}$ and $\sigma_1$ is a Cauchy modulus of
$\sum_{n=0}^\infty (1 - \alpha_n - \beta_n)$, then
$\sum_{n=0}^\infty (1 - \alpha_n - \beta_n) \le M_{\alpha,\beta}$ for every natural number
$M_{\alpha,\beta} \ge \lceil \sum_{i=0}^{\sigma_1(0)} (1 - \alpha_i - \beta_i) \rceil + 1$. -/
theorem tsum_sub_add_le_of_ceil_add_one {α β : ℕ → ℝ} (hαβ : ∀ n, α n + β n ≤ 1)
    {σ₁ : ℕ → ℕ} (hσ₁ : IsSeriesCauchyModulus (fun n ↦ 1 - α n - β n) σ₁) {M_αβ : ℕ}
    (hM : Nat.ceil (∑ i ∈ Finset.range (σ₁ 0 + 1), (1 - α i - β i)) + 1 ≤ M_αβ) :
    ∑' n : ℕ, (1 - α n - β n) ≤ (M_αβ : ℝ) := by
  have ha : ∀ n, 0 ≤ 1 - α n - β n := fun n ↦ by linarith [hαβ n]
  have hceil : (∑ i ∈ Finset.range (σ₁ 0 + 1), (1 - α i - β i)) + 1 ≤ (M_αβ : ℝ) := by
    have h1 : ∑ i ∈ Finset.range (σ₁ 0 + 1), (1 - α i - β i) ≤
        (Nat.ceil (∑ i ∈ Finset.range (σ₁ 0 + 1), (1 - α i - β i)) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (∑ i ∈ Finset.range (σ₁ 0 + 1), (1 - α i - β i)) + 1 : ℕ) : ℝ) ≤
        (M_αβ : ℝ) := Nat.cast_le.mpr hM
    rw [Nat.cast_add, Nat.cast_one] at h2
    linarith
  exact tsum_le_of_isSeriesCauchyModulus ha hσ₁ hceil

/-- If $\sigma_3$ is a Cauchy modulus of $\sum_{n=0}^\infty \|r_n\|$, then
$\sum_{n=0}^\infty \|r_n\| \le M_r$ for every natural number
$M_r \ge \lceil \sum_{i=0}^{\sigma_3(0)} \|r_i\| \rceil + 1$. -/
theorem tsum_norm_le_of_ceil_add_one {X : Type*} [NormedAddCommGroup X] {r : ℕ → X}
    {σ₃ : ℕ → ℕ} (hσ₃ : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) σ₃) {M_r : ℕ}
    (hM : Nat.ceil (∑ i ∈ Finset.range (σ₃ 0 + 1), ‖r i‖) + 1 ≤ M_r) :
    ∑' n : ℕ, ‖r n‖ ≤ (M_r : ℝ) := by
  have ha : ∀ n, 0 ≤ ‖r n‖ := fun n ↦ norm_nonneg (r n)
  have hceil : (∑ i ∈ Finset.range (σ₃ 0 + 1), ‖r i‖) + 1 ≤ (M_r : ℝ) := by
    have h1 : ∑ i ∈ Finset.range (σ₃ 0 + 1), ‖r i‖ ≤
        (Nat.ceil (∑ i ∈ Finset.range (σ₃ 0 + 1), ‖r i‖) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (∑ i ∈ Finset.range (σ₃ 0 + 1), ‖r i‖) + 1 : ℕ) : ℝ) ≤ (M_r : ℝ) :=
      Nat.cast_le.mpr hM
    rw [Nat.cast_add, Nat.cast_one] at h2
    linarith
  exact tsum_le_of_isSeriesCauchyModulus ha hσ₃ hceil

/-- The constant zero function $\varphi(k) = 0$ is a Cauchy modulus of the zero series. -/
theorem isSeriesCauchyModulus_zero :
    IsSeriesCauchyModulus (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) := by
  rw [isSeriesCauchyModulus_iff]
  intro k n p _
  simp only [Finset.sum_const_zero, sub_self, abs_zero]
  positivity

/-- The infinite sum of the zero sequence is bounded above by $(0 : \mathbb{N})$. -/
theorem tsum_zero_le_zero : ∑' _ : ℕ, (0 : ℝ) ≤ ((0 : ℕ) : ℝ) := by
  simp

end ParameterSeriesHelpers

end Papers.arxiv_2501_09523
