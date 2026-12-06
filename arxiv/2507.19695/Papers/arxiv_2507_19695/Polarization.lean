module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geraldo A. Barbosa, "Polar Coding and
   Linear Decoding", arXiv:2507.19695, https://arxiv.org/abs/2507.19695. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# BEC Mutual-Information Polarization and Logistic Channel Density

This module formalizes the binary erasure channel (BEC) mutual-information polarization tree and
the logistic-sigmoid channel-density model from Geraldo A. Barbosa, *"Polar Coding and Linear
Decoding"* (`arXiv:2507.19695`, `paper.md`, lines 43–189,
Eqs. (1)–(7)), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2507_19695.becUpperCapacity`,
  `Papers.arxiv_2507_19695.becLowerCapacity`:
  one-step BEC daughter mutual informations $I_1 = 2 I_0 - I_0^2$ and $I_2 = I_0^2$.
* `Papers.arxiv_2507_19695.becCapacityList`,
  `Papers.arxiv_2507_19695.becCapacity`:
  recursive $n$-step BEC capacity tree $I[2^n]$ (Eqs. (2)–(4)).
* `Papers.arxiv_2507_19695.becGoodChannels`,
  `Papers.arxiv_2507_19695.becBadChannels`,
  `Papers.arxiv_2507_19695.becUnpolarizedChannels`:
  index sets of near-noiseless, near-noisy, and intermediate polarized subchannels.
* `Papers.arxiv_2507_19695.logisticChannelFit`,
  `Papers.arxiv_2507_19695.normalizedChannelDensity`:
  logistic sigmoid fit $f_{LS}(x) = (1 + e^{-(x - \mu)/\beta})^{-1}$ (Eq. (5)) and normalized
  inverse-derivative channel density $D_{\mathrm{norm}}(x)$ (Eqs. (6)–(7)).

## Main results

* `Papers.arxiv_2507_19695.bec_martingale_avg`,
  `Papers.arxiv_2507_19695.becUpperCapacity_eq_becLowerCapacity_iff`:
  one-step martingale identity $I_0 = \frac{1}{2}(I_1 + I_2)$ (Eq. (1)) and equality criterion
  $I_1 = I_2 \iff I_0 \in \{0, 1\}$.
* `Papers.arxiv_2507_19695.becCapacityList_one`, `becCapacityList_two`, `becCapacityList_three`:
  exact symbolic expansions for $I[2]$, $I[4]$, and $I[8]$ (Eqs. (3)–(4)).
* `Papers.arxiv_2507_19695.mean_becCapacity`,
  `Papers.arxiv_2507_19695.mean_becPotential_le`,
  `Papers.arxiv_2507_19695.tendsto_becUnpolarizedChannels_fraction`,
  `Papers.arxiv_2507_19695.tendsto_becGoodChannels_fraction`,
  `Papers.arxiv_2507_19695.tendsto_becBadChannels_fraction`:
  multi-step martingale conservation and geometric BEC channel polarization towards $1$ (fraction
  $1 - \epsilon$) and $0$ (fraction $\epsilon$).
* `Papers.arxiv_2507_19695.hasDerivAt_logisticChannelFit`,
  `Papers.arxiv_2507_19695.normalizedChannelDensity_eq_const_div_deriv`,
  `Papers.arxiv_2507_19695.integral_normalizedChannelDensity`,
  `Papers.arxiv_2507_19695.normalizedChannelDensity_symm`:
  exact derivative of $f_{LS}$, inverse-derivative proportionality (Eq. (6)), normalization
  $\int_0^N D_{\mathrm{norm}}(x)\,dx = N$ (Eq. (7)), and symmetry about $x = \mu$.
-/

public section

noncomputable section

open Finset Filter Topology

namespace Papers.arxiv_2507_19695

/-! ### 1. One-step BEC mutual-information splitting (Eq. (1)) -/

/-- Upper (more reliable) daughter mutual information $I_1 = 2 I_0 - I_0^2$ produced by one step
of Arıkan's BEC channel splitting (`paper.md`, lines 56–68, Eq. (2a)). -/
def becUpperCapacity (I₀ : ℝ) : ℝ :=
  2 * I₀ - I₀ ^ 2

/-- Lower (less reliable) daughter mutual information $I_2 = I_0^2$ produced by one step of
Arıkan's BEC channel splitting (`paper.md`, lines 56–68, Eq. (2a)). -/
def becLowerCapacity (I₀ : ℝ) : ℝ :=
  I₀ ^ 2

/-- For $I_0 = 1 - \epsilon$, the upper daughter mutual information equals $1 - \epsilon^2$
(`paper.md`, line 56). -/
theorem becUpperCapacity_one_sub (ε : ℝ) :
    becUpperCapacity (1 - ε) = 1 - ε ^ 2 := by
  rw [becUpperCapacity]
  ring

/-- For $I_0 = 1 - \epsilon$, the lower daughter mutual information equals $(1 - \epsilon)^2$
(`paper.md`, line 56). -/
theorem becLowerCapacity_one_sub (ε : ℝ) :
    becLowerCapacity (1 - ε) = (1 - ε) ^ 2 :=
  (rfl)

/-- **Eq. (1)** (`paper.md`, line 59): one-step martingale conservation
$I_0 = \frac{1}{2}(I_1 + I_2)$. -/
theorem bec_martingale_avg (I₀ : ℝ) :
    (becUpperCapacity I₀ + becLowerCapacity I₀) / 2 = I₀ := by
  rw [becUpperCapacity, becLowerCapacity]
  ring

/-- Sum form of Eq. (1): $I_1 + I_2 = 2 I_0$ (`paper.md`, line 56). -/
theorem becUpperCapacity_add_becLowerCapacity (I₀ : ℝ) :
    becUpperCapacity I₀ + becLowerCapacity I₀ = 2 * I₀ := by
  rw [becUpperCapacity, becLowerCapacity]
  ring

/-- For $I_0 \in [0, 1]$, the lower daughter capacity does not exceed $I_0$. -/
theorem becLowerCapacity_le_self {I₀ : ℝ} (h0 : 0 ≤ I₀) (h1 : I₀ ≤ 1) :
    becLowerCapacity I₀ ≤ I₀ := by
  rw [becLowerCapacity]
  nlinarith

/-- For $I_0 \in [0, 1]$, $I_0$ does not exceed the upper daughter capacity. -/
theorem self_le_becUpperCapacity {I₀ : ℝ} (h0 : 0 ≤ I₀) (h1 : I₀ ≤ 1) :
    I₀ ≤ becUpperCapacity I₀ := by
  rw [becUpperCapacity]
  nlinarith

/-- For $I_0 \in [0, 1]$, the daughter capacities are ordered $I_2 \le I_1$
(`paper.md`, line 56). -/
theorem becLowerCapacity_le_becUpperCapacity {I₀ : ℝ} (h0 : 0 ≤ I₀) (h1 : I₀ ≤ 1) :
    becLowerCapacity I₀ ≤ becUpperCapacity I₀ :=
  (becLowerCapacity_le_self h0 h1).trans (self_le_becUpperCapacity h0 h1)

/-- Strict separation $I_2 < I_1$ holds if and only if $0 < I_0 < 1$ (`paper.md`, line 56, 62). -/
theorem becLowerCapacity_lt_becUpperCapacity_iff (I₀ : ℝ) :
    becLowerCapacity I₀ < becUpperCapacity I₀ ↔ 0 < I₀ ∧ I₀ < 1 := by
  rw [becLowerCapacity, becUpperCapacity]
  constructor
  · intro h
    have hmul : 0 < I₀ * (1 - I₀) := by linarith
    rcases mul_pos_iff.mp hmul with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨h0, by linarith⟩
    · linarith
  · rintro ⟨h0, h1⟩
    nlinarith

/-- Equality $I_1 = I_2$ holds if and only if $I_0 = 0$ or $I_0 = 1$ (`paper.md`, line 62). -/
theorem becUpperCapacity_eq_becLowerCapacity_iff (I₀ : ℝ) :
    becUpperCapacity I₀ = becLowerCapacity I₀ ↔ I₀ = 0 ∨ I₀ = 1 := by
  rw [becUpperCapacity, becLowerCapacity]
  constructor
  · intro h
    have hfac : I₀ * (1 - I₀) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- `becUpperCapacity` maps $[0, 1]$ into $[0, 1]$. -/
theorem becUpperCapacity_mem_Icc {I₀ : ℝ} (h0 : 0 ≤ I₀) (h1 : I₀ ≤ 1) :
    0 ≤ becUpperCapacity I₀ ∧ becUpperCapacity I₀ ≤ 1 := by
  rw [becUpperCapacity]
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (1 - I₀)]⟩

/-- `becLowerCapacity` maps $[0, 1]$ into $[0, 1]$. -/
theorem becLowerCapacity_mem_Icc {I₀ : ℝ} (h0 : 0 ≤ I₀) (h1 : I₀ ≤ 1) :
    0 ≤ becLowerCapacity I₀ ∧ becLowerCapacity I₀ ≤ 1 := by
  rw [becLowerCapacity]
  exact ⟨sq_nonneg I₀, by nlinarith⟩

/-! ### 2. Recursive BEC capacity tree (Eqs. (2)–(4)) -/

/-- Recursive list $I[2^n]$ of BEC daughter channel capacities after $n$ channel-splitting
generations starting from $I_0 = 1 - \epsilon$ (`paper.md`, lines 66–87, Eqs. (2), (2a)). -/
def becCapacityList : ℕ → ℝ → List ℝ
  | 0, ε => [1 - ε]
  | n + 1, ε => (becCapacityList n ε).flatMap fun x ↦ [becUpperCapacity x, becLowerCapacity x]

/-- Base generation $n = 0$: `becCapacityList 0 ε = [1 - ε]`. -/
@[simp]
theorem becCapacityList_zero (ε : ℝ) : becCapacityList 0 ε = [1 - ε] :=
  (rfl)

/-- Recurrence step for `becCapacityList` (Eqs. (2), (2a)). -/
@[simp]
theorem becCapacityList_succ (n : ℕ) (ε : ℝ) :
    becCapacityList (n + 1) ε =
      (becCapacityList n ε).flatMap fun x ↦ [becUpperCapacity x, becLowerCapacity x] :=
  (rfl)

/-- The length of `becCapacityList n ε` is $2^n$. -/
@[simp]
theorem length_becCapacityList (n : ℕ) (ε : ℝ) :
    (becCapacityList n ε).length = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [becCapacityList_succ, List.length_flatMap, List.map_const', ih, pow_succ]

/-- **Eq. (3), $N = 2$** (`paper.md`, line 74):
$I[2] = [1 - \epsilon^2,\; (1 - \epsilon)^2]$. -/
theorem becCapacityList_one (ε : ℝ) :
    becCapacityList 1 ε = [1 - ε ^ 2, (1 - ε) ^ 2] := by
  simp [becCapacityList, becUpperCapacity_one_sub, becLowerCapacity_one_sub]

/-- **Eq. (3), $N = 4$** (`paper.md`, line 75): exact four-channel expansion of $I[4]$. -/
theorem becCapacityList_two (ε : ℝ) :
    becCapacityList 2 ε =
      [2 * (1 - ε ^ 2) - (1 - ε ^ 2) ^ 2,
       (1 - ε ^ 2) ^ 2,
       2 * (1 - ε) ^ 2 - (1 - ε) ^ 4,
       (1 - ε) ^ 4] := by
  rw [becCapacityList_succ, becCapacityList_one]
  simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    becUpperCapacity, becLowerCapacity]
  refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl (congrArg₂ List.cons (by ring) ?_))
  exact congrArg₂ List.cons (by ring) rfl

/-- **Eq. (4), $N = 8$** (`paper.md`, lines 80–85): exact eight-channel expansion of $I[8]$. -/
theorem becCapacityList_three (ε : ℝ) :
    becCapacityList 3 ε =
      [2 * (2 * (1 - ε ^ 2) - (1 - ε ^ 2) ^ 2) - (2 * (1 - ε ^ 2) - (1 - ε ^ 2) ^ 2) ^ 2,
       (2 * (1 - ε ^ 2) - (1 - ε ^ 2) ^ 2) ^ 2,
       2 * (1 - ε ^ 2) ^ 2 - (1 - ε ^ 2) ^ 4,
       (1 - ε ^ 2) ^ 4,
       2 * (2 * (1 - ε) ^ 2 - (1 - ε) ^ 4) - (2 * (1 - ε) ^ 2 - (1 - ε) ^ 4) ^ 2,
       (2 * (1 - ε) ^ 2 - (1 - ε) ^ 4) ^ 2,
       2 * (1 - ε) ^ 4 - (1 - ε) ^ 8,
       (1 - ε) ^ 8] := by
  rw [becCapacityList_succ, becCapacityList_two]
  simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    becUpperCapacity, becLowerCapacity]
  refine congrArg₂ List.cons rfl
    (congrArg₂ List.cons rfl
    (congrArg₂ List.cons (by ring)
    (congrArg₂ List.cons (by ring)
    (congrArg₂ List.cons rfl
    (congrArg₂ List.cons rfl
    (congrArg₂ List.cons (by ring)
    (congrArg₂ List.cons (by ring) rfl)))))))

/-- Indexed BEC capacity function $I[2^n]_j$ for $j \in \mathrm{Fin}(2^n)$, defined recursively
along the binary splitting tree (`paper.md`, Eqs. (2), (2a)). -/
def becCapacity : (n : ℕ) → ℝ → Fin (2 ^ n) → ℝ
  | 0, ε, _ => 1 - ε
  | n + 1, ε, j =>
    let parent := becCapacity n ε ⟨j.1 / 2, by
      have hj : j.1 < 2 ^ n * 2 := by rw [← pow_succ]; exact j.2
      omega⟩
    if j.1 % 2 = 0 then becUpperCapacity parent else becLowerCapacity parent

/-- At generation $n = 0$, the single channel has capacity $1 - \epsilon$. -/
@[simp]
theorem becCapacity_zero (ε : ℝ) (j : Fin (2 ^ 0)) :
    becCapacity 0 ε j = 1 - ε :=
  (rfl)

/-- Even child $2 j$ applies `becUpperCapacity` to parent $j$. -/
theorem becCapacity_succ_even (n : ℕ) (ε : ℝ) (j : Fin (2 ^ n)) :
    becCapacity (n + 1) ε ⟨2 * j.1, by rw [pow_succ]; omega⟩ =
      becUpperCapacity (becCapacity n ε j) := by
  have hdiv : (2 * j.1) / 2 = j.1 := by omega
  have hmod : (2 * j.1) % 2 = 0 := by omega
  simp [becCapacity, hdiv, hmod]

/-- Odd child $2 j + 1$ applies `becLowerCapacity` to parent $j$. -/
theorem becCapacity_succ_odd (n : ℕ) (ε : ℝ) (j : Fin (2 ^ n)) :
    becCapacity (n + 1) ε ⟨2 * j.1 + 1, by rw [pow_succ]; omega⟩ =
      becLowerCapacity (becCapacity n ε j) := by
  have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
  have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
  simp [becCapacity, hdiv, hmod]

private lemma flatMap_pair_getElem (L : List ℝ) (f g : ℝ → ℝ) (k : ℕ) (hk : k < 2 * L.length) :
    (L.flatMap fun x ↦ [f x, g x])[k]'(by
      simp only [List.length_flatMap, List.length_cons, List.length_nil, Nat.reduceAdd,
        List.map_const', List.sum_replicate, smul_eq_mul]
      omega) =
      if k % 2 = 0 then f (L[k / 2]'(by omega)) else g (L[k / 2]'(by omega)) := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a L' ihL =>
    rcases k with _ | _ | k'
    · simp
    · simp
    · have hk' : k' < 2 * L'.length := by simp at hk; omega
      have hstep := ihL k' hk'
      have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
      have hmod : (k' + 2) % 2 = k' % 2 := by omega
      simpa [List.flatMap_cons, hdiv, hmod] using hstep

/-- The list presentation `becCapacityList n ε` agrees entrywise with `becCapacity n ε`. -/
theorem becCapacityList_eq_ofFn (n : ℕ) (ε : ℝ) :
    becCapacityList n ε = List.ofFn (becCapacity n ε) := by
  induction n with
  | zero =>
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  | succ n ih =>
    apply List.ext_getElem
    · rw [length_becCapacityList, List.length_ofFn]
    · intro i hi₁ hi₂
      have hi : i < 2 ^ (n + 1) := by simpa using hi₂
      have hlen : (becCapacityList (n + 1) ε) =
          (List.ofFn (becCapacity n ε)).flatMap
            fun x ↦ [becUpperCapacity x, becLowerCapacity x] := by
        rw [becCapacityList_succ, ih]
      have hi' : i < 2 * (List.ofFn (becCapacity n ε)).length := by
        rw [List.length_ofFn, ← pow_succ']
        exact hi
      simp only [hlen]
      rw [flatMap_pair_getElem (List.ofFn (becCapacity n ε)) becUpperCapacity
        becLowerCapacity i hi', List.getElem_ofFn, List.getElem_ofFn]
      simp [becCapacity]

/-- For $\epsilon \in [0, 1]$, every polarized BEC subchannel capacity stays in $[0, 1]$. -/
theorem becCapacity_mem_Icc (n : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (j : Fin (2 ^ n)) :
    0 ≤ becCapacity n ε j ∧ becCapacity n ε j ≤ 1 := by
  induction n with
  | zero =>
    rw [becCapacity_zero]
    exact ⟨by linarith, by linarith⟩
  | succ n ih =>
    simp only [becCapacity]
    have hj : j.1 < 2 ^ n * 2 := by rw [← pow_succ]; exact j.2
    have hp := ih ⟨j.1 / 2, by omega⟩
    split_ifs
    · exact becUpperCapacity_mem_Icc hp.1 hp.2
    · exact becLowerCapacity_mem_Icc hp.1 hp.2

/-! ### 3. Multi-step martingale conservation and BEC polarization -/

private def dyadicPairEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by
    have h1 := p.1.2
    have h2 := p.2.2
    rw [pow_succ]
    omega⟩
  invFun k := (⟨k.1 / 2, by
    have hk : k.1 < 2 ^ n * 2 := by rw [← pow_succ]; exact k.2
    omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv := fun ⟨i, a⟩ ↦ by
    have ha := a.2
    ext <;> simp <;> omega
  right_inv k := by
    ext
    simp
    omega

private lemma sum_fin_two_pow_succ {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Fin (2 ^ (n + 1)) → α) :
    ∑ k : Fin (2 ^ (n + 1)), f k =
      ∑ j : Fin (2 ^ n),
        (f ⟨2 * j.1, by rw [pow_succ]; omega⟩ + f ⟨2 * j.1 + 1, by rw [pow_succ]; omega⟩) := by
  rw [← (dyadicPairEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Total capacity across all $2^n$ daughter channels equals $2^n (1 - \epsilon)$
(multi-step martingale conservation). -/
theorem sum_becCapacity (n : ℕ) (ε : ℝ) :
    ∑ j : Fin (2 ^ n), becCapacity n ε j = (2 : ℝ) ^ n * (1 - ε) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_fin_two_pow_succ]
    have hterm : ∀ j : Fin (2 ^ n),
        becCapacity (n + 1) ε ⟨2 * j.1, by rw [pow_succ]; omega⟩ +
          becCapacity (n + 1) ε ⟨2 * j.1 + 1, by rw [pow_succ]; omega⟩ =
          2 * becCapacity n ε j := fun j ↦ by
      rw [becCapacity_succ_even, becCapacity_succ_odd, becUpperCapacity_add_becLowerCapacity]
    simp_rw [hterm, ← Finset.mul_sum, ih, pow_succ]
    ring

/-- Mean capacity across all $2^n$ daughter channels is conserved and equals $I_0 = 1 - \epsilon$
for every generation $n$ (`paper.md`, lines 56–91, Eq. (1)). -/
theorem mean_becCapacity (n : ℕ) (ε : ℝ) :
    (∑ j : Fin (2 ^ n), becCapacity n ε j) / (2 : ℝ) ^ n = 1 - ε := by
  rw [sum_becCapacity]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpos]

/-- One-step exact geometric contraction of the polarization potential $\psi(x) = \sqrt{x(1 - x)}$
under BEC channel splitting:
$\frac{1}{2}(\psi(I_1) + \psi(I_2)) \le \frac{\sqrt{3}}{2}\psi(I_0)$ for all $I_0 \in [0, 1]$. -/
theorem becPotential_one_step_contraction {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (Real.sqrt (becUpperCapacity x * (1 - becUpperCapacity x)) +
      Real.sqrt (becLowerCapacity x * (1 - becLowerCapacity x))) / 2 ≤
      (Real.sqrt 3 / 2) * Real.sqrt (x * (1 - x)) := by
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr h1
  have hfac1 : becUpperCapacity x * (1 - becUpperCapacity x) =
      (x * (1 - x)) * ((2 - x) * (1 - x)) := by
    rw [becUpperCapacity]; ring
  have hfac2 : becLowerCapacity x * (1 - becLowerCapacity x) =
      (x * (1 - x)) * (x * (1 + x)) := by
    rw [becLowerCapacity]; ring
  have hxy : 0 ≤ x * (1 - x) := mul_nonneg h0 hx1
  rw [hfac1, hfac2, Real.sqrt_mul hxy, Real.sqrt_mul hxy]
  have hfactor : Real.sqrt ((2 - x) * (1 - x)) + Real.sqrt (x * (1 + x)) ≤ Real.sqrt 3 := by
    have ha : 0 ≤ (2 - x) * (1 - x) := by nlinarith
    have hb : 0 ≤ x * (1 + x) := by nlinarith
    have hsum_nonneg : 0 ≤ Real.sqrt ((2 - x) * (1 - x)) + Real.sqrt (x * (1 + x)) := by
      positivity
    rw [← Real.sqrt_sq hsum_nonneg]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc 2, ← Real.sqrt_mul ha]
    set t := x * (1 - x)
    have ht0 : 0 ≤ t := hxy
    have ht1 : 4 * t ≤ 1 := by
      have : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg (2 * x - 1)
      linarith
    have hab : (2 - x) * (1 - x) + x * (1 + x) = 2 - 2 * t := by ring
    have hprod : ((2 - x) * (1 - x)) * (x * (1 + x)) = 2 * t + t ^ 2 := by ring
    have hsq_bound : 2 * Real.sqrt (2 * t + t ^ 2) ≤ 1 + 2 * t := by
      have hsq : (2 * Real.sqrt (2 * t + t ^ 2)) ^ 2 ≤ (1 + 2 * t) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]
        nlinarith
      nlinarith [Real.sqrt_nonneg (2 * t + t ^ 2)]
    rw [hprod]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hfactor (Real.sqrt_nonneg (x * (1 - x)))
  linarith

/-- Geometric decay of the mean BEC polarization potential across $n$ generations:
$\frac{1}{2^n}\sum_{j} \sqrt{I[2^n]_j (1 - I[2^n]_j)} \le
(\sqrt{3}/2)^n \sqrt{\epsilon(1 - \epsilon)}$. -/
theorem mean_becPotential_le (n : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (∑ j : Fin (2 ^ n), Real.sqrt (becCapacity n ε j * (1 - becCapacity n ε j))) / (2 : ℝ) ^ n ≤
      (Real.sqrt 3 / 2) ^ n * Real.sqrt (ε * (1 - ε)) := by
  induction n with
  | zero =>
    simp only [pow_zero, div_one, one_mul, becCapacity_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, one_nsmul]
    have heq : (1 - ε) * (1 - (1 - ε)) = ε * (1 - ε) := by ring
    rw [heq]
  | succ n ih =>
    rw [sum_fin_two_pow_succ]
    have hstep : ∑ j : Fin (2 ^ n),
        (Real.sqrt (becCapacity (n + 1) ε ⟨2 * j.1, by rw [pow_succ]; omega⟩ *
            (1 - becCapacity (n + 1) ε ⟨2 * j.1, by rw [pow_succ]; omega⟩)) +
          Real.sqrt (becCapacity (n + 1) ε ⟨2 * j.1 + 1, by rw [pow_succ]; omega⟩ *
            (1 - becCapacity (n + 1) ε ⟨2 * j.1 + 1, by rw [pow_succ]; omega⟩))) ≤
        ∑ j : Fin (2 ^ n),
          Real.sqrt 3 * Real.sqrt (becCapacity n ε j * (1 - becCapacity n ε j)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [becCapacity_succ_even, becCapacity_succ_odd]
      have hj := becCapacity_mem_Icc n h0 h1 j
      have hc := becPotential_one_step_contraction hj.1 hj.2
      linarith
    rw [← Finset.mul_sum] at hstep
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    calc
      (∑ j : Fin (2 ^ n),
          (Real.sqrt (becCapacity (n + 1) ε ⟨2 * j.1, by rw [pow_succ]; omega⟩ *
              (1 - becCapacity (n + 1) ε ⟨2 * j.1, by rw [pow_succ]; omega⟩)) +
            Real.sqrt (becCapacity (n + 1) ε ⟨2 * j.1 + 1, by rw [pow_succ]; omega⟩ *
              (1 - becCapacity (n + 1) ε ⟨2 * j.1 + 1, by rw [pow_succ]; omega⟩)))) /
          (2 : ℝ) ^ (n + 1)
        ≤ (Real.sqrt 3 * ∑ j : Fin (2 ^ n),
            Real.sqrt (becCapacity n ε j * (1 - becCapacity n ε j))) / (2 : ℝ) ^ (n + 1) :=
          div_le_div_of_nonneg_right hstep h2pos.le
      _ = (Real.sqrt 3 / 2) *
            ((∑ j : Fin (2 ^ n),
              Real.sqrt (becCapacity n ε j * (1 - becCapacity n ε j))) / (2 : ℝ) ^ n) := by
          rw [pow_succ]; ring
      _ ≤ (Real.sqrt 3 / 2) * ((Real.sqrt 3 / 2) ^ n * Real.sqrt (ε * (1 - ε))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (Real.sqrt 3 / 2) ^ (n + 1) * Real.sqrt (ε * (1 - ε)) := by
          rw [pow_succ']; ring

/-- Near-noiseless BEC channels at generation $n$ with capacity at least $1 - \delta$. -/
def becGoodChannels (n : ℕ) (ε δ : ℝ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun j ↦ 1 - δ ≤ becCapacity n ε j

/-- Near-noisy BEC channels at generation $n$ with capacity at most $\delta$. -/
def becBadChannels (n : ℕ) (ε δ : ℝ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun j ↦ becCapacity n ε j ≤ δ

/-- Intermediate (unpolarized) BEC channels at generation $n$ with capacity strictly in
$(\delta, 1 - \delta)$. -/
def becUnpolarizedChannels (n : ℕ) (ε δ : ℝ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun j ↦ δ < becCapacity n ε j ∧ becCapacity n ε j < 1 - δ

private lemma becChannels_partition_card (n : ℕ) (ε : ℝ) {r : ℝ} (hr1 : r < 1 / 2) :
    (becGoodChannels n ε r).card + (becBadChannels n ε r).card +
      (becUnpolarizedChannels n ε r).card = 2 ^ n := by
  have hdisj1 : Disjoint (becGoodChannels n ε r) (becBadChannels n ε r) := by
    rw [Finset.disjoint_left]
    intro j hjG hjB
    simp only [becGoodChannels, becBadChannels, Finset.mem_filter, Finset.mem_univ,
      true_and] at hjG hjB
    linarith
  have hdisj2 : Disjoint (becGoodChannels n ε r ∪ becBadChannels n ε r)
      (becUnpolarizedChannels n ε r) := by
    rw [Finset.disjoint_left]
    intro j hjGB hjU
    simp only [Finset.mem_union, becGoodChannels, becBadChannels, becUnpolarizedChannels,
      Finset.mem_filter, Finset.mem_univ, true_and] at hjGB hjU
    rcases hjGB with hG | hB <;> linarith
  have hunion : becGoodChannels n ε r ∪ becBadChannels n ε r ∪ becUnpolarizedChannels n ε r =
      Finset.univ := by
    ext j
    simp only [Finset.mem_union, becGoodChannels, becBadChannels, becUnpolarizedChannels,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hG : 1 - r ≤ becCapacity n ε j
    · exact Or.inl (Or.inl hG)
    · by_cases hB : becCapacity n ε j ≤ r
      · exact Or.inl (Or.inr hB)
      · exact Or.inr ⟨lt_of_not_ge hB, lt_of_not_ge hG⟩
  calc
    (becGoodChannels n ε r).card + (becBadChannels n ε r).card +
        (becUnpolarizedChannels n ε r).card
      = (becGoodChannels n ε r ∪ becBadChannels n ε r).card +
          (becUnpolarizedChannels n ε r).card := by rw [Finset.card_union_of_disjoint hdisj1]
    _ = (becGoodChannels n ε r ∪ becBadChannels n ε r ∪ becUnpolarizedChannels n ε r).card :=
          (Finset.card_union_of_disjoint hdisj2).symm
    _ = (Finset.univ : Finset (Fin (2 ^ n))).card := by rw [hunion]
    _ = 2 ^ n := by simp

/-- Quantitative Markov bound on the fraction of unpolarized BEC channels at generation $n$. -/
theorem card_becUnpolarizedChannels_div_le (n : ℕ) {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ((becUnpolarizedChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n ≤
      (Real.sqrt 3 / 2) ^ n * (Real.sqrt (ε * (1 - ε)) / Real.sqrt (δ * (1 - δ))) := by
  have hcpos : 0 < Real.sqrt (δ * (1 - δ)) := Real.sqrt_pos.mpr (by nlinarith)
  have hsum_ge : Real.sqrt (δ * (1 - δ)) * ((becUnpolarizedChannels n ε δ).card : ℝ) ≤
      ∑ j : Fin (2 ^ n), Real.sqrt (becCapacity n ε j * (1 - becCapacity n ε j)) := by
    calc
      Real.sqrt (δ * (1 - δ)) * ((becUnpolarizedChannels n ε δ).card : ℝ)
        = ∑ _j ∈ becUnpolarizedChannels n ε δ, Real.sqrt (δ * (1 - δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ becUnpolarizedChannels n ε δ,
            Real.sqrt (becCapacity n ε j * (1 - becCapacity n ε j)) := by
            refine Finset.sum_le_sum fun j hj ↦ Real.sqrt_le_sqrt ?_
            have hmem := (Finset.mem_filter.mp hj).2
            nlinarith
      _ ≤ ∑ j : Fin (2 ^ n), Real.sqrt (becCapacity n ε j * (1 - becCapacity n ε j)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.sqrt_nonneg _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv : Real.sqrt (δ * (1 - δ)) * (((becUnpolarizedChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n) ≤
      (Real.sqrt 3 / 2) ^ n * Real.sqrt (ε * (1 - ε)) := by
    calc
      Real.sqrt (δ * (1 - δ)) * (((becUnpolarizedChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n)
        = (Real.sqrt (δ * (1 - δ)) * ((becUnpolarizedChannels n ε δ).card : ℝ)) / (2 : ℝ) ^ n := by
            ring
      _ ≤ (∑ j : Fin (2 ^ n), Real.sqrt (becCapacity n ε j * (1 - becCapacity n ε j))) /
            (2 : ℝ) ^ n := div_le_div_of_nonneg_right hsum_ge h2pos.le
      _ ≤ (Real.sqrt 3 / 2) ^ n * Real.sqrt (ε * (1 - ε)) := mean_becPotential_le n hε0 hε1
  rw [mul_div_assoc', le_div_iff₀ hcpos]
  linarith

private lemma sqrt_three_div_two_lt_one : Real.sqrt 3 / 2 < 1 := by
  have hlt : Real.sqrt 3 < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **BEC Polarization (Unpolarized Fraction)**: for every $\epsilon \in [0, 1]$ and
$0 < \delta < 1/2$, the fraction of unpolarized channels $(\delta, 1 - \delta)$ converges to $0$
as $n \to \infty$ (`paper.md`, Figs. 4 and 9). -/
theorem tendsto_becUnpolarizedChannels_fraction {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Tendsto (fun n : ℕ ↦ ((becUnpolarizedChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 0) := by
  have hgeom : Tendsto (fun n : ℕ ↦ (Real.sqrt 3 / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) sqrt_three_div_two_lt_one
  have hupper : Tendsto (fun n : ℕ ↦
      (Real.sqrt 3 / 2) ^ n * (Real.sqrt (ε * (1 - ε)) / Real.sqrt (δ * (1 - δ))))
      atTop (𝓝 0) := by
    simpa using hgeom.mul_const (Real.sqrt (ε * (1 - ε)) / Real.sqrt (δ * (1 - δ)))
  exact squeeze_zero (fun n ↦ by positivity)
    (fun n ↦ card_becUnpolarizedChannels_div_le n hε0 hε1 hδ0 hδ1) hupper

/-- **BEC Polarization (Good-Channel Condensation)**: for every $\epsilon \in [0, 1]$ and
$0 < \delta < 1/2$, the fraction of near-noiseless channels $I[2^n]_j \ge 1 - \delta$ converges to
$1 - \epsilon$ as $n \to \infty$ (`paper.md`, Figs. 4 and 9). -/
theorem tendsto_becGoodChannels_fraction {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Tendsto (fun n : ℕ ↦ ((becGoodChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 (1 - ε)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hδ' : 0 < min (δ / 2) (η / 4) := lt_min (by linarith) (by linarith)
  set δ' := min (δ / 2) (η / 4)
  have hδ'_le_δ : δ' ≤ δ := (min_le_left _ _).trans (by linarith)
  have hδ'_lt_half : δ' < 1 / 2 := hδ'_le_δ.trans_lt hδ1
  have hδ'_le_η4 : δ' ≤ η / 4 := min_le_right _ _
  have hunp := Metric.tendsto_atTop.mp (tendsto_becUnpolarizedChannels_fraction hε0 hε1 hδ'
    hδ'_lt_half) (η / 4) (by linarith)
  obtain ⟨N₁, hN₁⟩ := hunp
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hU' : ((becUnpolarizedChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n < η / 4 := by
    have h := hN₁ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hG_sub : becGoodChannels n ε δ' ⊆ becGoodChannels n ε δ := by
    intro j hj
    simp only [becGoodChannels, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    linarith
  have hB_sub : becBadChannels n ε δ' ⊆ becBadChannels n ε δ := by
    intro j hj
    simp only [becBadChannels, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    linarith
  have hsum_bounds :
      (1 - δ') * ((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n ≤ 1 - ε ∧
      1 - ε ≤ ((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n +
        δ' * ((becBadChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n +
        ((becUnpolarizedChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n := by
    have hdisj1 : Disjoint (becGoodChannels n ε δ') (becBadChannels n ε δ') := by
      rw [Finset.disjoint_left]
      intro j hjG hjB
      simp only [becGoodChannels, becBadChannels, Finset.mem_filter, Finset.mem_univ,
        true_and] at hjG hjB
      linarith
    have hdisj2 : Disjoint (becGoodChannels n ε δ' ∪ becBadChannels n ε δ')
        (becUnpolarizedChannels n ε δ') := by
      rw [Finset.disjoint_left]
      intro j hjGB hjU
      simp only [Finset.mem_union, becGoodChannels, becBadChannels, becUnpolarizedChannels,
        Finset.mem_filter, Finset.mem_univ, true_and] at hjGB hjU
      rcases hjGB with hG | hB <;> linarith
    have hunion : becGoodChannels n ε δ' ∪ becBadChannels n ε δ' ∪
        becUnpolarizedChannels n ε δ' = Finset.univ := by
      ext j
      simp only [Finset.mem_union, becGoodChannels, becBadChannels, becUnpolarizedChannels,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hG : 1 - δ' ≤ becCapacity n ε j
      · exact Or.inl (Or.inl hG)
      · by_cases hB : becCapacity n ε j ≤ δ'
        · exact Or.inl (Or.inr hB)
        · exact Or.inr ⟨lt_of_not_ge hB, lt_of_not_ge hG⟩
    constructor
    · rw [← mean_becCapacity n ε]
      refine div_le_div_of_nonneg_right ?_ h2pos.le
      calc
        (1 - δ') * ((becGoodChannels n ε δ').card : ℝ)
          = ∑ _j ∈ becGoodChannels n ε δ', (1 - δ') := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ becGoodChannels n ε δ', becCapacity n ε j := by
              refine Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin (2 ^ n), becCapacity n ε j :=
              Finset.sum_le_univ_sum_of_nonneg fun j ↦ (becCapacity_mem_Icc n hε0 hε1 j).1
    · rw [← mean_becCapacity n ε]
      have htot : ∑ j : Fin (2 ^ n), becCapacity n ε j ≤
          ((becGoodChannels n ε δ').card : ℝ) + δ' * ((becBadChannels n ε δ').card : ℝ) +
            ((becUnpolarizedChannels n ε δ').card : ℝ) := by
        rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
        have h1 : ∑ j ∈ becGoodChannels n ε δ', becCapacity n ε j ≤
            ((becGoodChannels n ε δ').card : ℝ) := by
          calc
            ∑ j ∈ becGoodChannels n ε δ', becCapacity n ε j
              ≤ ∑ _j ∈ becGoodChannels n ε δ', (1 : ℝ) :=
                  Finset.sum_le_sum fun j _ ↦ (becCapacity_mem_Icc n hε0 hε1 j).2
            _ = ((becGoodChannels n ε δ').card : ℝ) := by simp
        have h2 : ∑ j ∈ becBadChannels n ε δ', becCapacity n ε j ≤
            δ' * ((becBadChannels n ε δ').card : ℝ) := by
          calc
            ∑ j ∈ becBadChannels n ε δ', becCapacity n ε j
              ≤ ∑ _j ∈ becBadChannels n ε δ', δ' :=
                  Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
            _ = δ' * ((becBadChannels n ε δ').card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have h3 : ∑ j ∈ becUnpolarizedChannels n ε δ', becCapacity n ε j ≤
            ((becUnpolarizedChannels n ε δ').card : ℝ) := by
          calc
            ∑ j ∈ becUnpolarizedChannels n ε δ', becCapacity n ε j
              ≤ ∑ _j ∈ becUnpolarizedChannels n ε δ', (1 : ℝ) :=
                  Finset.sum_le_sum fun j _ ↦ (becCapacity_mem_Icc n hε0 hε1 j).2
            _ = ((becUnpolarizedChannels n ε δ').card : ℝ) := by simp
        linarith
      have hdiv := div_le_div_of_nonneg_right htot h2pos.le
      rw [add_div, add_div] at hdiv
      exact hdiv
  have hG_le_one : ((becGoodChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one h2pos]
    exact_mod_cast (Finset.card_le_univ (becGoodChannels n ε δ)).trans_eq (by simp)
  have hG'_le_G : ((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n ≤
      ((becGoodChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hG_sub) h2pos.le
  have hB'_le_B : ((becBadChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n ≤
      ((becBadChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hB_sub) h2pos.le
  have hB'_le_one : ((becBadChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one h2pos]
    exact_mod_cast (Finset.card_le_univ (becBadChannels n ε δ')).trans_eq (by simp)
  have hG'_le_one : ((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n ≤ 1 :=
    hG'_le_G.trans hG_le_one
  have hsum_orig_eq :
      ((becGoodChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n +
        ((becBadChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n +
        ((becUnpolarizedChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n = 1 := by
    have hcast : ((becGoodChannels n ε δ).card : ℝ) + ((becBadChannels n ε δ).card : ℝ) +
        ((becUnpolarizedChannels n ε δ).card : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast becChannels_partition_card n ε hδ1
    field_simp [h2pos.ne']
    linarith
  have hsum'_eq :
      ((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n +
        ((becBadChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n +
        ((becUnpolarizedChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n = 1 := by
    have hcast : ((becGoodChannels n ε δ').card : ℝ) + ((becBadChannels n ε δ').card : ℝ) +
        ((becUnpolarizedChannels n ε δ').card : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast becChannels_partition_card n ε hδ'_lt_half
    field_simp [h2pos.ne']
    linarith
  have hG_diff_le : ((becGoodChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n -
      ((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n ≤
      ((becUnpolarizedChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n := by
    have hU0 : 0 ≤ ((becUnpolarizedChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n := by positivity
    linarith
  have hlow : 1 - ε - η < ((becGoodChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n := by
    have h1 : 1 - ε ≤ ((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n + δ' +
        ((becUnpolarizedChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n := by
      have : δ' * ((becBadChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n ≤ δ' := by
        calc
          δ' * ((becBadChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n
            = δ' * (((becBadChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n) := by ring
          _ ≤ δ' * 1 := mul_le_mul_of_nonneg_left hB'_le_one hδ'.le
          _ = δ' := mul_one δ'
      linarith [hsum_bounds.2]
    linarith
  have hhigh : ((becGoodChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n < 1 - ε + η := by
    have h1 : ((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n - δ' ≤ 1 - ε := by
      have : (1 - δ') * ((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n =
          ((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n -
            δ' * (((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n) := by ring
      have hmul : δ' * (((becGoodChannels n ε δ').card : ℝ) / (2 : ℝ) ^ n) ≤ δ' := by
        nlinarith
      linarith [hsum_bounds.1]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **BEC Polarization (Bad-Channel Condensation)**: for every $\epsilon \in [0, 1]$ and
$0 < \delta < 1/2$, the fraction of near-noisy channels $I[2^n]_j \le \delta$ converges to
$\epsilon$ as $n \to \infty$ (`paper.md`, Figs. 4 and 9). -/
theorem tendsto_becBadChannels_fraction {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Tendsto (fun n : ℕ ↦ ((becBadChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 ε) := by
  have hgood := tendsto_becGoodChannels_fraction hε0 hε1 hδ0 hδ1
  have hunp := tendsto_becUnpolarizedChannels_fraction hε0 hε1 hδ0 hδ1
  have hsub : Tendsto (fun n : ℕ ↦
      1 - ((becGoodChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n -
        ((becUnpolarizedChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 (1 - (1 - ε) - 0)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hgood).sub hunp
  have heq : (fun n : ℕ ↦ ((becBadChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n) =
      (fun n : ℕ ↦ 1 - ((becGoodChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n -
        ((becUnpolarizedChannels n ε δ).card : ℝ) / (2 : ℝ) ^ n) := by
    funext n
    have hcast : ((becGoodChannels n ε δ).card : ℝ) + ((becBadChannels n ε δ).card : ℝ) +
        ((becUnpolarizedChannels n ε δ).card : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast becChannels_partition_card n ε hδ1
    have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2pos]
    linarith
  rw [heq]
  simpa using hsub

/-! ### 4. Logistic sigmoid fit and normalized channel density (Eqs. (5)–(7)) -/

/-- **Eq. (5)** (`paper.md`, line 158): logistic sigmoid approximation to the sorted channel
capacity distribution, $f_{LS}(x) = (1 + e^{-(x - \mu)/\beta})^{-1} =
\mathrm{Real.sigmoid}((x - \mu)/\beta)$. -/
def logisticChannelFit (μ β x : ℝ) : ℝ :=
  Real.sigmoid ((x - μ) / β)

/-- Explicit exponential form of Eq. (5):
$f_{LS}(x) = \frac{1}{1 + e^{-(x - \mu)/\beta}}$. -/
theorem logisticChannelFit_eq (μ β x : ℝ) :
    logisticChannelFit μ β x = 1 / (1 + Real.exp (-((x - μ) / β))) := by
  rw [logisticChannelFit, Real.sigmoid_def, one_div]

private lemma one_le_real_cosh (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hprod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : 0 ≤ (Real.exp t - 1) ^ 2 := sq_nonneg _
  have hmul : 2 * Real.exp t ≤ Real.exp t * (Real.exp t + Real.exp (-t)) := by nlinarith
  nlinarith

private lemma hasDerivAt_real_sinh (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
  have hfun : Real.sinh = fun y ↦ (Real.exp y - Real.exp (-y)) / 2 := funext Real.sinh_eq
  rw [hfun, Real.cosh_eq]
  have h1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  simpa [sub_neg_eq_add] using (h1.sub h2).div_const 2

private lemma sigmoid_mul_one_sub_eq_inv_two_mul_one_add_cosh (t : ℝ) :
    Real.sigmoid t * (1 - Real.sigmoid t) = 1 / (2 * (1 + Real.cosh t)) := by
  have h1 : 1 - Real.sigmoid t = Real.sigmoid (-t) := (Real.sigmoid_neg t).symm
  rw [h1, Real.sigmoid_def, Real.sigmoid_def, Real.cosh_eq, neg_neg]
  have hp1 : 0 < 1 + Real.exp (-t) := by positivity
  have hp2 : 0 < 1 + Real.exp t := by positivity
  have hcosh : 0 < 1 + (Real.exp t + Real.exp (-t)) / 2 := by positivity
  field_simp [hp1.ne', hp2.ne', hcosh.ne']
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

/-- Exact derivative of the logistic sigmoid fit $f_{LS}(x)$:
$f_{LS}'(x) = \frac{1}{2\beta (1 + \cosh((x - \mu)/\beta))}$ for $\beta \neq 0$. -/
theorem hasDerivAt_logisticChannelFit (μ : ℝ) {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    HasDerivAt (logisticChannelFit μ β)
      (1 / (2 * β * (1 + Real.cosh ((x - μ) / β)))) x := by
  have hfun : logisticChannelFit μ β = Real.sigmoid ∘ fun y : ℝ ↦ (y - μ) / β :=
    funext fun _ ↦ rfl
  rw [hfun]
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - μ) / β) (1 / β) x := by
    simpa using ((hasDerivAt_id x).sub_const μ).div_const β
  have hcomp := (Real.hasDerivAt_sigmoid ((x - μ) / β)).comp x hlin
  have hval : Real.sigmoid ((x - μ) / β) * (1 - Real.sigmoid ((x - μ) / β)) * (1 / β) =
      1 / (2 * β * (1 + Real.cosh ((x - μ) / β))) := by
    rw [sigmoid_mul_one_sub_eq_inv_two_mul_one_add_cosh]
    field_simp [hβ]
  rwa [hval] at hcomp

/-- Reciprocal derivative of the logistic sigmoid fit, deriving the functional form of
**Eq. (6)** (`paper.md`, line 173):
$(f_{LS}'(x))^{-1} = 2\beta (1 + \cosh((x - \mu)/\beta))$. -/
theorem inv_deriv_logisticChannelFit (μ : ℝ) {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    (deriv (logisticChannelFit μ β) x)⁻¹ = 2 * β * (1 + Real.cosh ((x - μ) / β)) := by
  rw [(hasDerivAt_logisticChannelFit μ hβ x).deriv, one_div, inv_inv]

/-- **Eq. (7)** (`paper.md`, line 179): normalized channel density distribution
$D_{\mathrm{norm}}(x) = \frac{N(1 + \cosh((x - \mu)/\beta))}{N + \beta(\sinh((N - \mu)/\beta) +
\sinh(\mu/\beta))}$. -/
def normalizedChannelDensity (N μ β x : ℝ) : ℝ :=
  N * (1 + Real.cosh ((x - μ) / β)) /
    (N + β * (Real.sinh ((N - μ) / β) + Real.sinh (μ / β)))

private lemma integral_one_add_cosh (N μ : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    ∫ x in (0 : ℝ)..N, (1 + Real.cosh ((x - μ) / β)) =
      N + β * (Real.sinh ((N - μ) / β) + Real.sinh (μ / β)) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) N,
      HasDerivAt (fun y : ℝ ↦ y + β * Real.sinh ((y - μ) / β))
        (1 + Real.cosh ((x - μ) / β)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ (y - μ) / β) (1 / β) x := by
      simpa using ((hasDerivAt_id x).sub_const μ).div_const β
    have hsinh : HasDerivAt (fun y : ℝ ↦ Real.sinh ((y - μ) / β))
        (Real.cosh ((x - μ) / β) * (1 / β)) x := by
      simpa [Function.comp_def] using (hasDerivAt_real_sinh ((x - μ) / β)).comp x hlin
    have hmul := hsinh.const_mul β
    have hsimp : β * (Real.cosh ((x - μ) / β) * (1 / β)) = Real.cosh ((x - μ) / β) := by
      field_simp [hβ]
    rw [hsimp] at hmul
    exact (hasDerivAt_id x).add hmul
  have hint : IntervalIntegrable (fun x : ℝ ↦ 1 + Real.cosh ((x - μ) / β))
      MeasureTheory.volume 0 N :=
    (continuous_const.add (Real.continuous_cosh.comp
      ((continuous_id.sub continuous_const).div_const β))).intervalIntegrable 0 N
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hneg : (0 - μ) / β = -(μ / β) := by ring
  rw [hneg, Real.sinh_neg]
  ring

/-- The normalization denominator in Eq. (7) is strictly positive whenever $N > 0$ and
$\beta > 0$. -/
theorem normalizedChannelDensity_denom_pos {N μ β : ℝ} (hN : 0 < N) (hβ : 0 < β) :
    0 < N + β * (Real.sinh ((N - μ) / β) + Real.sinh (μ / β)) := by
  rw [← integral_one_add_cosh N μ hβ.ne']
  have hcont : Continuous (fun x : ℝ ↦ 1 + Real.cosh ((x - μ) / β)) :=
    continuous_const.add (Real.continuous_cosh.comp
      ((continuous_id.sub continuous_const).div_const β))
  have hle : ∫ _x in (0 : ℝ)..N, (2 : ℝ) ≤
      ∫ x in (0 : ℝ)..N, (1 + Real.cosh ((x - μ) / β)) := by
    refine intervalIntegral.integral_mono_on hN.le
      intervalIntegrable_const (hcont.intervalIntegrable 0 N) fun x _ ↦ ?_
    linarith [one_le_real_cosh ((x - μ) / β)]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  linarith

/-- **Eq. (6) $\Rightarrow$ Eq. (7)**: for $N > 0$ and $\beta > 0$, `normalizedChannelDensity` is
proportional to the inverse derivative $1 / f_{LS}'(x)$ with explicit normalization constant. -/
theorem normalizedChannelDensity_eq_const_div_deriv {N μ β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    normalizedChannelDensity N μ β x =
      (N / (2 * β * (N + β * (Real.sinh ((N - μ) / β) + Real.sinh (μ / β))))) /
        deriv (logisticChannelFit μ β) x := by
  rw [normalizedChannelDensity, div_eq_mul_inv (N / _), inv_deriv_logisticChannelFit μ hβ x]
  field_simp [hβ]

/-- **Normalization of Eq. (7)** (`paper.md`, lines 176–180):
$\int_0^N D_{\mathrm{norm}}(x)\,dx = N$ for all $N > 0$, $\beta > 0$, and $\mu \in \mathbb{R}$. -/
theorem integral_normalizedChannelDensity {N μ β : ℝ} (hN : 0 < N) (hβ : 0 < β) :
    ∫ x in (0 : ℝ)..N, normalizedChannelDensity N μ β x = N := by
  set D := N + β * (Real.sinh ((N - μ) / β) + Real.sinh (μ / β))
  have hD : 0 < D := normalizedChannelDensity_denom_pos hN hβ
  have hfun : (fun x : ℝ ↦ normalizedChannelDensity N μ β x) =
      fun x ↦ (N / D) * (1 + Real.cosh ((x - μ) / β)) := by
    funext x
    rw [normalizedChannelDensity]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_one_add_cosh N μ hβ.ne']
  change (N / D) * D = N
  field_simp [hD.ne']

/-- **Positivity of Eq. (7)**: $D_{\mathrm{norm}}(x) > 0$ everywhere when $N > 0$ and
$\beta > 0$. -/
theorem normalizedChannelDensity_pos {N μ β : ℝ} (hN : 0 < N) (hβ : 0 < β) (x : ℝ) :
    0 < normalizedChannelDensity N μ β x := by
  rw [normalizedChannelDensity]
  have hnum : 0 < N * (1 + Real.cosh ((x - μ) / β)) := by
    have hcosh : 0 < 1 + Real.cosh ((x - μ) / β) := by
      linarith [one_le_real_cosh ((x - μ) / β)]
    exact mul_pos hN hcosh
  exact div_pos hnum (normalizedChannelDensity_denom_pos hN hβ)

/-- **Symmetry of Eq. (7)** (`paper.md`, line 182): $D_{\mathrm{norm}}$ is symmetric around
$x = \mu$, i.e., $D_{\mathrm{norm}}(\mu - t) = D_{\mathrm{norm}}(\mu + t)$. -/
theorem normalizedChannelDensity_symm (N μ β t : ℝ) :
    normalizedChannelDensity N μ β (μ - t) = normalizedChannelDensity N μ β (μ + t) := by
  rw [normalizedChannelDensity, normalizedChannelDensity]
  have harg : (μ - t - μ) / β = -((μ + t - μ) / β) := by ring
  rw [harg, Real.cosh_neg]

/-- $D_{\mathrm{norm}}$ attains its global minimum at the center $x = \mu$. -/
theorem normalizedChannelDensity_ge_center {N μ β : ℝ} (hN : 0 < N) (hβ : 0 < β) (x : ℝ) :
    normalizedChannelDensity N μ β μ ≤ normalizedChannelDensity N μ β x := by
  rw [normalizedChannelDensity, normalizedChannelDensity]
  refine div_le_div_of_nonneg_right ?_ (normalizedChannelDensity_denom_pos hN hβ).le
  have h0 : (μ - μ) / β = 0 := by ring
  rw [h0, Real.cosh_zero]
  exact mul_le_mul_of_nonneg_left (by linarith [one_le_real_cosh ((x - μ) / β)]) hN.le

/-- Unconditional non-degenerate witness on the paper's benchmark parameters
($\epsilon = 1/2$ for BEC polarization, $N = 1024, \mu = 512, \beta = 314 / 100$ for Eq. (7)). -/
theorem polarization_and_density_witness :
    (becUpperCapacity (1 - (1 / 2 : ℝ)) = 3 / 4 ∧
     becLowerCapacity (1 - (1 / 2 : ℝ)) = 1 / 4 ∧
     (becUpperCapacity (1 - (1 / 2 : ℝ)) + becLowerCapacity (1 - (1 / 2 : ℝ))) / 2 = 1 / 2) ∧
    (∫ x in (0 : ℝ)..(1024 : ℝ), normalizedChannelDensity 1024 512 (314 / 100) x = 1024 ∧
     normalizedChannelDensity 1024 512 (314 / 100) 0 =
       normalizedChannelDensity 1024 512 (314 / 100) 1024) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [becUpperCapacity_one_sub]; norm_num
  · rw [becLowerCapacity_one_sub]; norm_num
  · rw [bec_martingale_avg]; norm_num
  · exact integral_normalizedChannelDensity (by norm_num) (by norm_num)
  · simpa [show (512 : ℝ) - 512 = 0 by norm_num, show (512 : ℝ) + 512 = 1024 by norm_num] using
      normalizedChannelDensity_symm 1024 512 (314 / 100) 512

end Papers.arxiv_2507_19695
