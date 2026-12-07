module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Xi Wang, "$p$-adic alternated Julia
   sets", arXiv:2507.02133, https://arxiv.org/abs/2507.02133v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Papers.arxiv_2507_02133.PadicMandelbrot

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# $p$-adic Alternated Julia Sets

This module formalizes $p$-adic alternated dynamical systems, $p$-adic alternated orbits, and
$p$-adic alternated filled Julia sets over $\mathbb{C}_p$ (`PadicComplex p`), proved under
standard Lean axioms:

- Polymorphic two-map alternated sequences (`alternatedSeq`), general $p$-adic alternated orbits
  and filled Julia sets (`padicAlternatedGenOrbit`, `padicAlternatedGenJuliaSet`), and quadratic
  specializations $P_p^{c_1 c_2}(z_0)$ (`padicAlternatedSeq`, `padicAlternatedOrbit`) and
  $K_p^{c_1 c_2}$ (`padicAlternatedJuliaSet`).
- Even/odd subsequence boundedness equivalence for quadratic alternation
  (`isBounded_even_padicAlternatedSeq_iff_odd`) and general polynomial pairs $F_1, F_2 \in
  \mathbb{C}_p[X]$ (`isBounded_even_alternatedSeq_eval_iff_odd`), plus preimage boundedness under
  nonconstant $p$-adic polynomials (`isBounded_preimage_eval_of_pos_natDegree`).
- Auxiliary composition identity $K_p(F_1, F_2) = Q_p(F_2 \circ F_1)$
  (`padicAlternatedGenJuliaSet_eval_eq_padicFilledJuliaSet_comp`) and its depressed monic quartic
  specialization (`padicAlternatedQuarticPoly`,
  `padicAlternatedJuliaSet_eq_padicFilledJuliaSet_quartic`).
- Metric total disconnectedness of $\mathbb{C}_p$ (`isTotallyDisconnected_padicComplex`),
  disproof of literal metric connectedness whenever $\|(F_2 \circ F_1).\mathrm{coeff}\,k\|_p \le 1$
  (`not_isConnected_padicAlternatedGenJuliaSet_of_norm_coeff_le_one`), the dynamical
  postcritical-boundedness predicate `IsPostcriticallyBoundedPadic`, sharpness counterexamples at
  $\deg(F_2 \circ F_1) = p$ and for non-unit leading coefficients, the sharp repaired theorem
  (`isPostcriticallyBoundedPadic_comp_of_natDegree_lt`), and the exact
  $\mathcal{M}_p^4$ characterization for $p \ge 5$ (`isPostcriticallyBoundedPadic_quartic_iff`).
- Complete verification of $F_1(z) = z^2 - \frac{1}{4}$, $F_2(z) = z^2 + \frac{1}{2}$
  (`exampleAltF1`, `exampleAltF2`, `exampleAltQuartic`), critical points $\{0, \pm \frac{1}{2}\}$,
  $2$-adic escape $\|F^n(0)\|_2 = 2^{4^n}$ for $n \ge 1$, and $K_p^{-1/4, 1/2} = \overline{B}(0, 1)$
  for all primes $p \ge 5$.

## Main declarations

- `alternatedSeq`, `padicAlternatedGenOrbit`, `padicAlternatedGenJuliaSet`, `padicAlternatedSeq`,
  `padicAlternatedOrbit`, `padicAlternatedJuliaSet`.
- `isBounded_even_padicAlternatedSeq_iff_odd`, `mem_padicAlternatedJuliaSet_iff_even`,
  `mem_padicAlternatedJuliaSet_iff_odd`, `isBounded_preimage_eval_of_pos_natDegree`,
  `isBounded_even_alternatedSeq_eval_iff_odd`.
- `padicAlternatedGenJuliaSet_eval_eq_padicFilledJuliaSet_comp`, `padicAlternatedQuarticPoly`,
  `padicAlternatedJuliaSet_eq_padicFilledJuliaSet_quartic`.
- `isTotallyDisconnected_padicComplex`, `isConnected_padicComplex_iff_exists_singleton`,
  `not_isConnected_padicAlternatedGenJuliaSet_of_norm_coeff_le_one`,
  `exists_padicAlternated_natDegree_le_and_norm_coeff_le_one`,
  `not_forall_isConnected_padicAlternatedGenJuliaSet_of_natDegree_le`,
  `IsPostcriticallyBoundedPadic`, `exists_monic_natDegree_eq_not_isPostcriticallyBoundedPadic`,
  `not_forall_isPostcriticallyBoundedPadic_comp_of_natDegree_le`,
  `not_isPostcriticallyBoundedPadic_nonunit_leadingCoeff`,
  `isPostcriticallyBoundedPadic_comp_of_natDegree_lt`, `isPostcriticallyBoundedPadic_quartic_iff`.
- `exampleAltF1`, `exampleAltF2`, `exampleAltQuartic`, `criticalPoints_exampleAltQuartic`,
  `norm_iterate_exampleAltQuartic_two_zero`, `isPostcriticallyBoundedPadic_exampleAltQuartic`,
  `not_isPostcriticallyBoundedPadic_exampleAltQuartic_two`,
  `padicAlternatedJuliaSet_exampleAlt_eq_closedBall`.

## Source correspondence

Corresponds to Section 5 (`$p$-adic alternated Julia sets`, lines 533–628) of Rui-Xi Wang,
*$p$-adic alternated Julia sets*, `arXiv:2507.02133v2` (`Review.tex`):

- Definition 5.1 ($P_p^{c_1 c_2}(z_0)$): `alternatedSeq`, `padicAlternatedGenOrbit`,
  `padicAlternatedSeq`, `padicAlternatedOrbit`.
- Definition 5.2 ($K_p^{c_1 c_2}$): `padicAlternatedGenJuliaSet`, `padicAlternatedJuliaSet`,
  `preimage_padicAlternatedJuliaSet_swap`, `image_padicAlternatedJuliaSet_subset_swap`.
- Theorem 5.3: `isBounded_even_padicAlternatedSeq_iff_odd`,
  `mem_padicAlternatedJuliaSet_iff_even`, `mem_padicAlternatedJuliaSet_iff_odd`,
  `isBounded_even_alternatedSeq_eval_iff_odd`.
- Theorem 5.4:
  `padicAlternatedGenJuliaSet_eval_eq_padicFilledJuliaSet_comp`, `padicAlternatedQuarticPoly`,
  `padicAlternatedJuliaSet_eq_padicFilledJuliaSet_quartic`.
- Theorem 5.5 (`\label{thm:p-adic connectivity}`, lines 587–596):
  `isTotallyDisconnected_padicComplex`, `isConnected_padicComplex_iff_exists_singleton`,
  `not_isConnected_padicAlternatedGenJuliaSet_of_norm_coeff_le_one`,
  `exists_padicAlternated_natDegree_le_and_norm_coeff_le_one`,
  `not_forall_isConnected_padicAlternatedGenJuliaSet_of_natDegree_le`,
  `IsPostcriticallyBoundedPadic`, `not_isPostcriticallyBoundedPadic_X_pow_add_X`,
  `not_isPostcriticallyBoundedPadic_two_X_sq_add_X`,
  `exists_monic_natDegree_eq_not_isPostcriticallyBoundedPadic`,
  `not_forall_isPostcriticallyBoundedPadic_comp_of_natDegree_le`,
  `not_isPostcriticallyBoundedPadic_nonunit_leadingCoeff`,
  `isPostcriticallyBoundedPadic_comp_of_natDegree_lt`, `isPostcriticallyBoundedPadic_quartic_iff`,
  `padicAlternatedGenJuliaSet_eq_closedBall_of_norm_leadingCoeff_eq_one`,
  `padicAlternatedJuliaSet_eq_closedBall_of_norm_le_one`.
- Subsection 5.1 Example (lines 598–628): `exampleAltF1`, `exampleAltF2`, `exampleAltQuartic`,
  `exampleAltQuartic_eq`, `derivative_exampleAltQuartic`, `criticalPoints_exampleAltQuartic`,
  `eval_exampleAltQuartic_half`, `eval_exampleAltQuartic_neg_half`,
  `isPostcriticallyBoundedPadic_exampleAltQuartic_iff_zero_mem`,
  `norm_zero_iterate_exampleAltQuartic_two_zero`, `norm_iterate_exampleAltQuartic_two_zero`,
  `zero_notMem_padicFilledJuliaSet_exampleAltQuartic_two`,
  `not_isPostcriticallyBoundedPadic_exampleAltQuartic_two`, `norm_coeff_exampleAltQuartic_eq_one`,
  `norm_coeff_exampleAltQuartic_le_one`, `isPostcriticallyBoundedPadic_exampleAltQuartic`,
  `padicAlternatedJuliaSet_exampleAlt_eq_closedBall`.

## Formalization Notes

In `arXiv:2507.02133v2` (Theorem 5.5, lines 587–596):
1. In the metric topology of $\mathbb{C}_p$, every subset is totally disconnected
   (`isTotallyDisconnected_padicComplex`), so any alternated filled Julia set with
   $\|(F_2 \circ F_1).\mathrm{coeff}\,k\|_p \le 1$ contains $\overline{B}(0, 1)$ and fails
   metric connectedness (`not_forall_isConnected_padicAlternatedGenJuliaSet_of_natDegree_le`).
2. Under the dynamical postcritical-boundedness reading (`IsPostcriticallyBoundedPadic`),
   counterexamples occur at $\deg(F_2 \circ F_1) = p$
   (`not_forall_isPostcriticallyBoundedPadic_comp_of_natDegree_le`) and for non-unit leading
   coefficients (`not_isPostcriticallyBoundedPadic_nonunit_leadingCoeff`). Adding
   $\deg(F_2 \circ F_1) < p$ and unit leading coefficient yields the sharp repaired theorems.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_02133

open Polynomial

/-! ### Ultrametric and $p$-adic valuation helpers on `ℂ_[p]` -/

section PadicHelpers

private lemma norm_p_padicComplex (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have hcoe : ((p : ℚ_[p]) : ℂ_[p]) = (p : ℂ_[p]) := map_natCast (algebraMap ℚ_[p] ℂ_[p]) p
  rw [← hcoe, PadicComplex.norm_extends', Padic.norm_p]

private lemma norm_natCast_le_one_padicComplex (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ‖(k : ℂ_[p])‖ ≤ 1 := by
  have hcoe : (((k : ℤ) : ℚ_[p]) : ℂ_[p]) = (k : ℂ_[p]) := by simp
  rw [← hcoe, PadicComplex.norm_extends']; exact Padic.norm_int_le_one (k : ℤ)

private lemma norm_natCast_eq_one_of_not_dvd (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : ¬ p ∣ k) :
    ‖(k : ℂ_[p])‖ = 1 := by
  have hcoe : ((k : ℚ_[p]) : ℂ_[p]) = (k : ℂ_[p]) := map_natCast (algebraMap ℚ_[p] ℂ_[p]) k
  rw [← hcoe, PadicComplex.norm_extends', Padic.norm_natCast_eq_one_iff]
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hk

private lemma norm_add_eq_left_of_norm_lt {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]}
    (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left (le_of_lt h)]

private lemma not_isBounded_range_of_norm_ge_pow {p : ℕ} [Fact p.Prime] {f : ℕ → ℂ_[p]} {r : ℝ}
    (hr : 1 < r) (hf : ∀ m : ℕ, r ^ m ≤ ‖f m‖) :
    ¬ Bornology.IsBounded (Set.range f) := by
  intro hB
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ_[p])] at hB; obtain ⟨C, hC⟩ := hB
  have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (r - 1) ≤ r ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hrm : 1 ≤ r ^ m := one_le_pow₀ hr.le
      calc 1 + ((m + 1 : ℕ) : ℝ) * (r - 1)
          = (1 + (m : ℝ) * (r - 1)) + (r - 1) := by push_cast; ring
        _ ≤ r ^ m + (r - 1) * r ^ m := by nlinarith
        _ = r ^ (m + 1) := by rw [pow_succ]; ring
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (r - 1))
  have hgtC : C < r ^ m := by
    have hm' : C < (m : ℝ) * (r - 1) := (div_lt_iff₀ (sub_pos.mpr hr)).mp hm
    linarith [hbern m]
  have hfm : ‖f m‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self m)
  linarith [hf m]

private lemma exists_pow_eq_padicComplex (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m)
    (w : ℂ_[p]) : ∃ r : ℂ_[p], r ^ m = w := by
  have hdeg : (X ^ m - C w : (ℂ_[p])[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by omega : 0 < m)]; exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ m - C w : (ℂ_[p])[X]) hdeg
  exact ⟨r, sub_eq_zero.mp (by simpa [IsRoot.def] using hr)⟩

end PadicHelpers

/-! ### Alternated sequences, $p$-adic alternated orbits, and $p$-adic alternated Julia sets -/

section AlternatedDefinitions

/-- The alternated sequence generated by two self-maps $F_1, F_2 : \alpha \to \alpha$ from an
initial point $z_0 \in \alpha$, defined recursively by $z_0 = z_0$, $z_{2i+1} = F_1(z_{2i})$, and
$z_{2i+2} = F_2(z_{2i+1})$. -/
def alternatedSeq {α : Type*} (F₁ F₂ : α → α) (z₀ : α) : ℕ → α
  | 0 => z₀
  | k + 1 => if k % 2 = 0 then F₁ (alternatedSeq F₁ F₂ z₀ k) else F₂ (alternatedSeq F₁ F₂ z₀ k)

@[simp, grind =] lemma alternatedSeq_zero {α : Type*} (F₁ F₂ : α → α) (z₀ : α) :
    alternatedSeq F₁ F₂ z₀ 0 = z₀ := rfl

lemma alternatedSeq_succ {α : Type*} (F₁ F₂ : α → α) (z₀ : α) (k : ℕ) :
    alternatedSeq F₁ F₂ z₀ (k + 1) =
      if k % 2 = 0 then F₁ (alternatedSeq F₁ F₂ z₀ k) else F₂ (alternatedSeq F₁ F₂ z₀ k) := rfl

lemma alternatedSeq_one {α : Type*} (F₁ F₂ : α → α) (z₀ : α) :
    alternatedSeq F₁ F₂ z₀ 1 = F₁ z₀ := rfl

lemma alternatedSeq_two {α : Type*} (F₁ F₂ : α → α) (z₀ : α) :
    alternatedSeq F₁ F₂ z₀ 2 = F₂ (F₁ z₀) := rfl

/-- Odd-indexed recurrence $z_{2i+1} = F_1(z_{2i})$ for `alternatedSeq`. -/
lemma alternatedSeq_two_mul_add_one_step {α : Type*} (F₁ F₂ : α → α) (z₀ : α) (i : ℕ) :
    alternatedSeq F₁ F₂ z₀ (2 * i + 1) = F₁ (alternatedSeq F₁ F₂ z₀ (2 * i)) := by
  rw [alternatedSeq_succ, ite_eq_left (Nat.mul_mod_right 2 i)]

/-- Positive even-indexed recurrence $z_{2(i+1)} = F_2(z_{2i+1})$ for `alternatedSeq`. -/
lemma alternatedSeq_two_mul_succ_step {α : Type*} (F₁ F₂ : α → α) (z₀ : α) (i : ℕ) :
    alternatedSeq F₁ F₂ z₀ (2 * (i + 1)) = F₂ (alternatedSeq F₁ F₂ z₀ (2 * i + 1)) := by
  change alternatedSeq F₁ F₂ z₀ ((2 * i + 1) + 1) = _
  rw [alternatedSeq_succ, ite_eq_right (by omega : (2 * i + 1) % 2 ≠ 0)]

/-- Even terms of `alternatedSeq` are the iterates of the composed map $F_2 \circ F_1$. -/
@[simp, grind =] lemma alternatedSeq_two_mul {α : Type*} (F₁ F₂ : α → α) (z₀ : α) (i : ℕ) :
    alternatedSeq F₁ F₂ z₀ (2 * i) = (F₂ ∘ F₁)^[i] z₀ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [alternatedSeq_two_mul_succ_step, alternatedSeq_two_mul_add_one_step, ih,
      Function.iterate_succ_apply', Function.comp_apply]

/-- Odd terms of `alternatedSeq` are images under $F_1$ of iterates of $F_2 \circ F_1$. -/
@[simp, grind =] lemma alternatedSeq_two_mul_add_one {α : Type*} (F₁ F₂ : α → α) (z₀ : α)
    (i : ℕ) : alternatedSeq F₁ F₂ z₀ (2 * i + 1) = F₁ ((F₂ ∘ F₁)^[i] z₀) := by
  rw [alternatedSeq_two_mul_add_one_step, alternatedSeq_two_mul]

/-- Shifting `alternatedSeq` by one step swaps the order of $F_1$ and $F_2$ starting at
$F_1(z_0)$. -/
lemma alternatedSeq_succ_eq_swap {α : Type*} (F₁ F₂ : α → α) (z₀ : α) (k : ℕ) :
    alternatedSeq F₁ F₂ z₀ (k + 1) = alternatedSeq F₂ F₁ (F₁ z₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [alternatedSeq_succ, ih, alternatedSeq_succ]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [ite_eq_right (by omega : (k + 1) % 2 ≠ 0), ite_eq_left hk]
    · rw [ite_eq_left (by omega : (k + 1) % 2 = 0), ite_eq_right (by omega : k % 2 ≠ 0)]

/-- Alternating a map $F$ with itself recovers standard iteration $F^k(z_0)$. -/
@[simp] lemma alternatedSeq_self {α : Type*} (F : α → α) (z₀ : α) (k : ℕ) :
    alternatedSeq F F z₀ k = F^[k] z₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [alternatedSeq_succ, ih, Function.iterate_succ_apply']; split_ifs <;> rfl

/-- The full range of `alternatedSeq` is the union of its even-indexed and odd-indexed ranges. -/
lemma range_alternatedSeq {α : Type*} (F₁ F₂ : α → α) (z₀ : α) :
    Set.range (alternatedSeq F₁ F₂ z₀) =
      (Set.range fun i : ℕ ↦ alternatedSeq F₁ F₂ z₀ (2 * i)) ∪
        (Set.range fun i : ℕ ↦ alternatedSeq F₁ F₂ z₀ (2 * i + 1)) := by
  ext w; simp only [Set.mem_range, Set.mem_union]; constructor
  · rintro ⟨k, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · exact Or.inl ⟨k / 2, by rw [show 2 * (k / 2) = k by omega]⟩
    · exact Or.inr ⟨k / 2, by rw [show 2 * (k / 2) + 1 = k by omega]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> [exact ⟨2 * i, rfl⟩; exact ⟨2 * i + 1, rfl⟩]

/-- Decomposition of the alternated orbit into $\{z_0\}$ and the swapped-order orbit starting at
$F_1(z_0)$. -/
lemma range_alternatedSeq_eq_singleton_union_swap {α : Type*} (F₁ F₂ : α → α) (z₀ : α) :
    Set.range (alternatedSeq F₁ F₂ z₀) =
      {z₀} ∪ Set.range (alternatedSeq F₂ F₁ (F₁ z₀)) := by
  ext w; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]; constructor
  · rintro ⟨k, rfl⟩
    rcases k with _ | k
    · exact Or.inl rfl
    · exact Or.inr ⟨k, (alternatedSeq_succ_eq_swap F₁ F₂ z₀ k).symm⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨k + 1, alternatedSeq_succ_eq_swap F₁ F₂ z₀ k⟩

/-- The $p$-adic alternated orbit of $z_0 \in \mathbb{C}_p$ under two self-maps
$F_1, F_2 : \mathbb{C}_p \to \mathbb{C}_p$. -/
def padicAlternatedGenOrbit (p : ℕ) [Fact p.Prime] (F₁ F₂ : ℂ_[p] → ℂ_[p])
    (z₀ : ℂ_[p]) : Set ℂ_[p] :=
  Set.range (alternatedSeq F₁ F₂ z₀)

lemma padicAlternatedGenOrbit_def (p : ℕ) [Fact p.Prime] (F₁ F₂ : ℂ_[p] → ℂ_[p]) (z₀ : ℂ_[p]) :
    padicAlternatedGenOrbit p F₁ F₂ z₀ = Set.range (alternatedSeq F₁ F₂ z₀) := by rfl

@[simp, grind =] lemma mem_padicAlternatedGenOrbit_iff {p : ℕ} [Fact p.Prime]
    {F₁ F₂ : ℂ_[p] → ℂ_[p]} {z₀ w : ℂ_[p]} :
    w ∈ padicAlternatedGenOrbit p F₁ F₂ z₀ ↔ ∃ k : ℕ, alternatedSeq F₁ F₂ z₀ k = w := by rfl

/-- The general $p$-adic alternated filled Julia set of two self-maps
$F_1, F_2 : \mathbb{C}_p \to \mathbb{C}_p$, consisting of all starting points $z_0 \in \mathbb{C}_p$
whose alternated orbit is bounded in $\mathbb{C}_p$. -/
def padicAlternatedGenJuliaSet (p : ℕ) [Fact p.Prime] (F₁ F₂ : ℂ_[p] → ℂ_[p]) : Set ℂ_[p] :=
  {z₀ : ℂ_[p] | Bornology.IsBounded (padicAlternatedGenOrbit p F₁ F₂ z₀)}

lemma padicAlternatedGenJuliaSet_def (p : ℕ) [Fact p.Prime] (F₁ F₂ : ℂ_[p] → ℂ_[p]) :
    padicAlternatedGenJuliaSet p F₁ F₂ =
      {z₀ : ℂ_[p] | Bornology.IsBounded (padicAlternatedGenOrbit p F₁ F₂ z₀)} := by rfl

@[simp, grind =] lemma mem_padicAlternatedGenJuliaSet_iff {p : ℕ} [Fact p.Prime]
    {F₁ F₂ : ℂ_[p] → ℂ_[p]} {z₀ : ℂ_[p]} :
    z₀ ∈ padicAlternatedGenJuliaSet p F₁ F₂ ↔
      Bornology.IsBounded (padicAlternatedGenOrbit p F₁ F₂ z₀) := by rfl

/-- Alternating a single map $F : \mathbb{C}_p \to \mathbb{C}_p$ with itself recovers the $p$-adic
filled Julia set $Q_p(F)$. -/
@[simp] lemma padicAlternatedGenJuliaSet_self (p : ℕ) [Fact p.Prime] (F : ℂ_[p] → ℂ_[p]) :
    padicAlternatedGenJuliaSet p F F = padicFilledJuliaSet p F := by
  ext z₀
  have heq : alternatedSeq F F z₀ = fun n ↦ F^[n] z₀ := funext (alternatedSeq_self F z₀)
  rw [mem_padicAlternatedGenJuliaSet_iff, padicAlternatedGenOrbit_def, mem_padicFilledJuliaSet_iff,
    heq]

/-- Swapped-order preimage invariance of `padicAlternatedGenJuliaSet`: $F_1^{-1}(K_p(F_2, F_1)) =
K_p(F_1, F_2)$ for arbitrary self-maps $F_1, F_2 : \mathbb{C}_p \to \mathbb{C}_p$. -/
@[simp] theorem preimage_padicAlternatedGenJuliaSet_swap (p : ℕ) [Fact p.Prime]
    (F₁ F₂ : ℂ_[p] → ℂ_[p]) :
    F₁ ⁻¹' padicAlternatedGenJuliaSet p F₂ F₁ = padicAlternatedGenJuliaSet p F₁ F₂ := by
  ext z₀
  simp only [Set.mem_preimage, mem_padicAlternatedGenJuliaSet_iff, padicAlternatedGenOrbit_def]
  rw [range_alternatedSeq_eq_singleton_union_swap F₁ F₂ z₀, Bornology.isBounded_union]
  simp [Bornology.isBounded_singleton]

/-- Applying $F_1$ maps `padicAlternatedGenJuliaSet p F₁ F₂` into the swapped-order set
`padicAlternatedGenJuliaSet p F₂ F₁`. -/
lemma mapsTo_padicAlternatedGenJuliaSet_swap (p : ℕ) [Fact p.Prime] (F₁ F₂ : ℂ_[p] → ℂ_[p]) :
    Set.MapsTo F₁ (padicAlternatedGenJuliaSet p F₁ F₂) (padicAlternatedGenJuliaSet p F₂ F₁) := by
  intro z₀ hz₀; rwa [← Set.mem_preimage, preimage_padicAlternatedGenJuliaSet_swap]

/-- The quadratic $p$-adic alternated sequence generated by $F_1(z) = z^2 + c_1$ and
$F_2(z) = z^2 + c_2$ on $\mathbb{C}_p$. -/
def padicAlternatedSeq (p : ℕ) [Fact p.Prime] (c₁ c₂ z₀ : ℂ_[p]) : ℕ → ℂ_[p] :=
  alternatedSeq (padicQuadraticMap p c₁) (padicQuadraticMap p c₂) z₀

lemma padicAlternatedSeq_def (p : ℕ) [Fact p.Prime] (c₁ c₂ z₀ : ℂ_[p]) :
    padicAlternatedSeq p c₁ c₂ z₀ =
      alternatedSeq (padicQuadraticMap p c₁) (padicQuadraticMap p c₂) z₀ := by rfl

@[simp, grind =] lemma padicAlternatedSeq_zero (p : ℕ) [Fact p.Prime] (c₁ c₂ z₀ : ℂ_[p]) :
    padicAlternatedSeq p c₁ c₂ z₀ 0 = z₀ := rfl

lemma padicAlternatedSeq_two_mul_add_one (p : ℕ) [Fact p.Prime] (c₁ c₂ z₀ : ℂ_[p]) (i : ℕ) :
    padicAlternatedSeq p c₁ c₂ z₀ (2 * i + 1) =
      (padicAlternatedSeq p c₁ c₂ z₀ (2 * i)) ^ 2 + c₁ := by
  rw [padicAlternatedSeq_def, alternatedSeq_two_mul_add_one_step, padicQuadraticMap_apply]

lemma padicAlternatedSeq_two_mul_succ (p : ℕ) [Fact p.Prime] (c₁ c₂ z₀ : ℂ_[p]) (i : ℕ) :
    padicAlternatedSeq p c₁ c₂ z₀ (2 * (i + 1)) =
      (padicAlternatedSeq p c₁ c₂ z₀ (2 * i + 1)) ^ 2 + c₂ := by
  rw [padicAlternatedSeq_def, alternatedSeq_two_mul_succ_step, padicQuadraticMap_apply]

lemma padicAlternatedSeq_succ_eq_swap (p : ℕ) [Fact p.Prime] (c₁ c₂ z₀ : ℂ_[p]) (k : ℕ) :
    padicAlternatedSeq p c₁ c₂ z₀ (k + 1) =
      padicAlternatedSeq p c₂ c₁ (padicQuadraticMap p c₁ z₀) k :=
  alternatedSeq_succ_eq_swap (padicQuadraticMap p c₁) (padicQuadraticMap p c₂) z₀ k

/-- The quadratic $p$-adic alternated orbit $P_p^{c_1 c_2}(z_0) \subseteq \mathbb{C}_p$ of a
starting point $z_0 \in \mathbb{C}_p$ under $F_1(z) = z^2 + c_1$ and $F_2(z) = z^2 + c_2$. -/
def padicAlternatedOrbit (p : ℕ) [Fact p.Prime] (c₁ c₂ z₀ : ℂ_[p]) : Set ℂ_[p] :=
  Set.range (padicAlternatedSeq p c₁ c₂ z₀)

lemma padicAlternatedOrbit_def (p : ℕ) [Fact p.Prime] (c₁ c₂ z₀ : ℂ_[p]) :
    padicAlternatedOrbit p c₁ c₂ z₀ = Set.range (padicAlternatedSeq p c₁ c₂ z₀) := by rfl

lemma padicAlternatedOrbit_eq_gen (p : ℕ) [Fact p.Prime] (c₁ c₂ z₀ : ℂ_[p]) :
    padicAlternatedOrbit p c₁ c₂ z₀ =
      padicAlternatedGenOrbit p (padicQuadraticMap p c₁) (padicQuadraticMap p c₂) z₀ := by rfl

@[simp, grind =] lemma mem_padicAlternatedOrbit_iff {p : ℕ} [Fact p.Prime]
    {c₁ c₂ z₀ w : ℂ_[p]} :
    w ∈ padicAlternatedOrbit p c₁ c₂ z₀ ↔ ∃ k : ℕ, padicAlternatedSeq p c₁ c₂ z₀ k = w := by rfl

/-- The quadratic $p$-adic alternated Julia set $K_p^{c_1 c_2} \subseteq \mathbb{C}_p$ of
$F_1(z) = z^2 + c_1$ and $F_2(z) = z^2 + c_2$, defined as the set of starting points $z_0 \in
\mathbb{C}_p$ whose alternated orbit $P_p^{c_1 c_2}(z_0)$ is bounded in $\mathbb{C}_p$. -/
def padicAlternatedJuliaSet (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℂ_[p]) : Set ℂ_[p] :=
  {z₀ : ℂ_[p] | Bornology.IsBounded (padicAlternatedOrbit p c₁ c₂ z₀)}

lemma padicAlternatedJuliaSet_def (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℂ_[p]) :
    padicAlternatedJuliaSet p c₁ c₂ =
      {z₀ : ℂ_[p] | Bornology.IsBounded (padicAlternatedOrbit p c₁ c₂ z₀)} := by rfl

lemma padicAlternatedJuliaSet_eq_gen (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℂ_[p]) :
    padicAlternatedJuliaSet p c₁ c₂ =
      padicAlternatedGenJuliaSet p (padicQuadraticMap p c₁) (padicQuadraticMap p c₂) := by rfl

@[simp, grind =] lemma mem_padicAlternatedJuliaSet_iff {p : ℕ} [Fact p.Prime]
    {c₁ c₂ z₀ : ℂ_[p]} :
    z₀ ∈ padicAlternatedJuliaSet p c₁ c₂ ↔
      Bornology.IsBounded (padicAlternatedOrbit p c₁ c₂ z₀) := by rfl

/-- When $c_1 = c_2 = c$, the quadratic $p$-adic alternated Julia set $K_p^{c c}$ coincides with
the $p$-adic filled Julia set $Q_p(z^2 + c)$. -/
@[simp] lemma padicAlternatedJuliaSet_self (p : ℕ) [Fact p.Prime] (c : ℂ_[p]) :
    padicAlternatedJuliaSet p c c = padicFilledJuliaSet p (padicQuadraticPoly p c).eval := by
  rw [padicAlternatedJuliaSet_eq_gen, padicAlternatedGenJuliaSet_self,
    eval_padicQuadraticPoly_eq_padicQuadraticMap]

/-- Swapped-order preimage identity $F_{c_1}^{-1}(K_p^{c_2 c_1}) = K_p^{c_1 c_2}$. -/
@[simp] theorem preimage_padicAlternatedJuliaSet_swap (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℂ_[p]) :
    padicQuadraticMap p c₁ ⁻¹' padicAlternatedJuliaSet p c₂ c₁ =
      padicAlternatedJuliaSet p c₁ c₂ := by
  rw [padicAlternatedJuliaSet_eq_gen, padicAlternatedJuliaSet_eq_gen,
    preimage_padicAlternatedGenJuliaSet_swap]

/-- Applying $F_{c_1}(z) = z^2 + c_1$ maps $K_p^{c_1 c_2}$ into $K_p^{c_2 c_1}$. -/
lemma image_padicAlternatedJuliaSet_subset_swap (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℂ_[p]) :
    padicQuadraticMap p c₁ '' padicAlternatedJuliaSet p c₁ c₂ ⊆
      padicAlternatedJuliaSet p c₂ c₁ :=
  Set.image_subset_iff.mpr (preimage_padicAlternatedJuliaSet_swap p c₁ c₂).ge

end AlternatedDefinitions

/-! ### Even/odd subsequence boundedness equivalence -/

section EvenOddBoundedness

/-- Under any two self-maps $F_1, F_2 : \mathbb{C}_p \to \mathbb{C}_p$ that carry bounded sets to
bounded sets, the even subsequence $\{z_{2i}\}_{i \in \mathbb{N}}$ of `alternatedSeq` is bounded if
and only if the odd subsequence $\{z_{2i+1}\}_{i \in \mathbb{N}}$ is bounded. -/
theorem isBounded_even_alternatedSeq_iff_odd_of_mapsBounded (p : ℕ) [Fact p.Prime]
    {F₁ F₂ : ℂ_[p] → ℂ_[p]}
    (hF₁ : ∀ S : Set ℂ_[p], Bornology.IsBounded S → Bornology.IsBounded (F₁ '' S))
    (hF₂ : ∀ S : Set ℂ_[p], Bornology.IsBounded S → Bornology.IsBounded (F₂ '' S))
    (z₀ : ℂ_[p]) :
    Bornology.IsBounded (Set.range fun i : ℕ ↦ alternatedSeq F₁ F₂ z₀ (2 * i)) ↔
      Bornology.IsBounded (Set.range fun i : ℕ ↦ alternatedSeq F₁ F₂ z₀ (2 * i + 1)) := by
  constructor
  · intro heven
    refine (hF₁ _ heven).subset ?_; rintro _ ⟨i, rfl⟩
    exact ⟨alternatedSeq F₁ F₂ z₀ (2 * i), ⟨i, rfl⟩,
      (alternatedSeq_two_mul_add_one_step F₁ F₂ z₀ i).symm⟩
  · intro hodd
    refine ((Bornology.isBounded_singleton (x := z₀)).union (hF₂ _ hodd)).subset ?_
    rintro _ ⟨i, rfl⟩
    rcases i with _ | i; · exact Or.inl rfl
    · exact Or.inr ⟨alternatedSeq F₁ F₂ z₀ (2 * i + 1), ⟨i, rfl⟩,
        (alternatedSeq_two_mul_succ_step F₁ F₂ z₀ i).symm⟩

/-- Preimages of bounded subsets of $\mathbb{C}_p$ under evaluation of any nonconstant polynomial
$P \in \mathbb{C}_p[X]$ ($\deg P \ge 1$) are bounded. -/
theorem isBounded_preimage_eval_of_pos_natDegree (p : ℕ) [Fact p.Prime] {P : (ℂ_[p])[X]}
    (hdeg : 1 ≤ P.natDegree) {S : Set ℂ_[p]} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (P.eval ⁻¹' S) := by
  let d := P.natDegree
  have hd : 1 ≤ d := hdeg
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ_[p])] at hS ⊢
  obtain ⟨R, hR⟩ := hS
  have hlc_pos : 0 < ‖P.leadingCoeff‖ :=
    norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < d)))
  let C_low : ℝ := ∑ k ∈ Finset.range d, ‖P.coeff k‖
  have hC_nonneg : 0 ≤ C_low := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  let M : ℝ := max 1 ((C_low + max R 0 + 1) / ‖P.leadingCoeff‖)
  refine ⟨M, fun z hz ↦ ?_⟩; rw [Metric.mem_closedBall, dist_zero_right]; by_contra! hgt
  have hz_gt1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hgt
  have hz_pos : 0 < ‖z‖ := by linarith
  have hmul_gt : C_low + max R 0 + 1 < ‖P.leadingCoeff‖ * ‖z‖ := by
    have hgt' : (C_low + max R 0 + 1) / ‖P.leadingCoeff‖ < ‖z‖ :=
      lt_of_le_of_lt (le_max_right _ _) hgt
    linarith [(div_lt_iff₀ hlc_pos).mp hgt']
  have hlow_le : ‖∑ k ∈ Finset.range d, P.coeff k * z ^ k‖ ≤ C_low * ‖z‖ ^ (d - 1) := by
    calc ‖∑ k ∈ Finset.range d, P.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range d, ‖P.coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range d, ‖P.coeff k‖ * ‖z‖ ^ (d - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul, norm_pow]; have hk_lt := Finset.mem_range.mp hk
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hz_gt1.le (by omega : k ≤ d - 1)) (norm_nonneg _)
      _ = C_low * ‖z‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have hlead_eq : ‖P.coeff d * z ^ d‖ = (‖P.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (d - 1) := by
    have hcd : P.coeff d = P.leadingCoeff := rfl
    have hzd : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    rw [hcd, norm_mul, norm_pow, hzd, mul_assoc]
  have hpow_pos : 0 < ‖z‖ ^ (d - 1) := pow_pos hz_pos _
  have hpow_ge1 : 1 ≤ ‖z‖ ^ (d - 1) := one_le_pow₀ hz_gt1.le
  have hlow_lt : ‖∑ k ∈ Finset.range d, P.coeff k * z ^ k‖ < ‖P.coeff d * z ^ d‖ := by
    rw [hlead_eq]
    have hlt_factor : C_low < ‖P.leadingCoeff‖ * ‖z‖ := by linarith [le_max_right R 0]
    exact lt_of_le_of_lt hlow_le (mul_lt_mul_of_pos_right hlt_factor hpow_pos)
  have hexp : P.eval z = P.coeff d * z ^ d + ∑ k ∈ Finset.range d, P.coeff k * z ^ k := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]
  have heval_norm : ‖P.eval z‖ = (‖P.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (d - 1) := by
    rw [hexp, norm_add_eq_left_of_norm_lt hlow_lt, hlead_eq]
  have heval_le : ‖P.eval z‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  have hR_lt : R < ‖P.eval z‖ := by
    rw [heval_norm]
    have h1 : R < ‖P.leadingCoeff‖ * ‖z‖ := by linarith [le_max_left R 0]
    calc R < (‖P.leadingCoeff‖ * ‖z‖) * 1 := by linarith
      _ ≤ (‖P.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (d - 1) :=
          mul_le_mul_of_nonneg_left hpow_ge1 (mul_pos hlc_pos hz_pos).le
  linarith

/-- For arbitrary polynomials $F_1, F_2 \in \mathbb{C}_p[X]$ and any starting point $z_0 \in
\mathbb{C}_p$, the even terms $\{z_{2i}\}_{i \in \mathbb{N}}$ of `alternatedSeq F₁.eval F₂.eval z₀`
are bounded if and only if the odd terms $\{z_{2i+1}\}_{i \in \mathbb{N}}$ are bounded. -/
theorem isBounded_even_alternatedSeq_eval_iff_odd (p : ℕ) [Fact p.Prime] (F₁ F₂ : (ℂ_[p])[X])
    (z₀ : ℂ_[p]) :
    Bornology.IsBounded (Set.range fun i : ℕ ↦ alternatedSeq F₁.eval F₂.eval z₀ (2 * i)) ↔
      Bornology.IsBounded (Set.range fun i : ℕ ↦ alternatedSeq F₁.eval F₂.eval z₀ (2 * i + 1)) :=
  isBounded_even_alternatedSeq_iff_odd_of_mapsBounded p
    (fun _ hS ↦ isBounded_image_eval p F₁ hS) (fun _ hS ↦ isBounded_image_eval p F₂ hS) z₀

/-- Even-subsequence characterization of membership in `padicAlternatedGenJuliaSet` for polynomial
maps $F_1, F_2 \in \mathbb{C}_p[X]$. -/
theorem mem_padicAlternatedGenJuliaSet_eval_iff_even (p : ℕ) [Fact p.Prime]
    {F₁ F₂ : (ℂ_[p])[X]} {z₀ : ℂ_[p]} :
    z₀ ∈ padicAlternatedGenJuliaSet p F₁.eval F₂.eval ↔
      Bornology.IsBounded (Set.range fun i : ℕ ↦ alternatedSeq F₁.eval F₂.eval z₀ (2 * i)) := by
  rw [mem_padicAlternatedGenJuliaSet_iff, padicAlternatedGenOrbit_def, range_alternatedSeq,
    Bornology.isBounded_union, ← isBounded_even_alternatedSeq_eval_iff_odd p F₁ F₂ z₀, and_self]

/-- Odd-subsequence characterization of membership in `padicAlternatedGenJuliaSet` for polynomial
maps $F_1, F_2 \in \mathbb{C}_p[X]$. -/
theorem mem_padicAlternatedGenJuliaSet_eval_iff_odd (p : ℕ) [Fact p.Prime]
    {F₁ F₂ : (ℂ_[p])[X]} {z₀ : ℂ_[p]} :
    z₀ ∈ padicAlternatedGenJuliaSet p F₁.eval F₂.eval ↔
      Bornology.IsBounded
        (Set.range fun i : ℕ ↦ alternatedSeq F₁.eval F₂.eval z₀ (2 * i + 1)) := by
  rw [mem_padicAlternatedGenJuliaSet_eval_iff_even,
    isBounded_even_alternatedSeq_eval_iff_odd p F₁ F₂ z₀]

/-- For the quadratic $p$-adic alternated family $F_1(z) = z^2 + c_1$, $F_2(z) = z^2 + c_2$, the
even terms $\{z_{2i}\}_{i \in \mathbb{N}}$ of $P_p^{c_1 c_2}(z_0)$ are bounded if and only if the
odd terms $\{z_{2i+1}\}_{i \in \mathbb{N}}$ are bounded. -/
theorem isBounded_even_padicAlternatedSeq_iff_odd (p : ℕ) [Fact p.Prime] (c₁ c₂ z₀ : ℂ_[p]) :
    Bornology.IsBounded (Set.range fun i : ℕ ↦ padicAlternatedSeq p c₁ c₂ z₀ (2 * i)) ↔
      Bornology.IsBounded (Set.range fun i : ℕ ↦ padicAlternatedSeq p c₁ c₂ z₀ (2 * i + 1)) := by
  simp only [padicAlternatedSeq_def, ← eval_padicQuadraticPoly_eq_padicQuadraticMap]
  exact isBounded_even_alternatedSeq_eval_iff_odd p (padicQuadraticPoly p c₁)
    (padicQuadraticPoly p c₂) z₀

/-- A point $z_0 \in \mathbb{C}_p$ belongs to $K_p^{c_1 c_2}$ if and only if the even terms
$\{z_{2i}\}_{i \in \mathbb{N}}$ of its alternated orbit are bounded. -/
theorem mem_padicAlternatedJuliaSet_iff_even (p : ℕ) [Fact p.Prime] {c₁ c₂ z₀ : ℂ_[p]} :
    z₀ ∈ padicAlternatedJuliaSet p c₁ c₂ ↔
      Bornology.IsBounded (Set.range fun i : ℕ ↦ padicAlternatedSeq p c₁ c₂ z₀ (2 * i)) := by
  rw [padicAlternatedJuliaSet_eq_gen, ← eval_padicQuadraticPoly_eq_padicQuadraticMap,
    ← eval_padicQuadraticPoly_eq_padicQuadraticMap, mem_padicAlternatedGenJuliaSet_eval_iff_even]
  simp only [padicAlternatedSeq_def, eval_padicQuadraticPoly_eq_padicQuadraticMap]

/-- A point $z_0 \in \mathbb{C}_p$ belongs to $K_p^{c_1 c_2}$ if and only if the odd terms
$\{z_{2i+1}\}_{i \in \mathbb{N}}$ of its alternated orbit are bounded. -/
theorem mem_padicAlternatedJuliaSet_iff_odd (p : ℕ) [Fact p.Prime] {c₁ c₂ z₀ : ℂ_[p]} :
    z₀ ∈ padicAlternatedJuliaSet p c₁ c₂ ↔
      Bornology.IsBounded (Set.range fun i : ℕ ↦ padicAlternatedSeq p c₁ c₂ z₀ (2 * i + 1)) := by
  rw [mem_padicAlternatedJuliaSet_iff_even, isBounded_even_padicAlternatedSeq_iff_odd]

end EvenOddBoundedness

/-! ### Auxiliary composition polynomial and reduction to $Q_p(F_2 \circ F_1)$ -/

section AuxiliaryComposition

/-- Whenever $F_1 : \mathbb{C}_p \to \mathbb{C}_p$ maps bounded sets to bounded sets, the $p$-adic
alternated filled Julia set of $F_1$ and $F_2$ equals the $p$-adic filled Julia set $Q_p(F_2 \circ
F_1)$ of their composition. -/
theorem padicAlternatedGenJuliaSet_eq_padicFilledJuliaSet_comp_of_mapsBounded (p : ℕ)
    [Fact p.Prime] {F₁ F₂ : ℂ_[p] → ℂ_[p]}
    (hF₁ : ∀ S : Set ℂ_[p], Bornology.IsBounded S → Bornology.IsBounded (F₁ '' S)) :
    padicAlternatedGenJuliaSet p F₁ F₂ = padicFilledJuliaSet p (F₂ ∘ F₁) := by
  ext z₀
  rw [mem_padicAlternatedGenJuliaSet_iff, padicAlternatedGenOrbit_def, range_alternatedSeq,
    Bornology.isBounded_union, mem_padicFilledJuliaSet_iff]
  have heven : (Set.range fun i : ℕ ↦ alternatedSeq F₁ F₂ z₀ (2 * i)) =
      Set.range fun i : ℕ ↦ (F₂ ∘ F₁)^[i] z₀ := by ext w; simp
  have hodd : (Set.range fun i : ℕ ↦ alternatedSeq F₁ F₂ z₀ (2 * i + 1)) =
      F₁ '' Set.range fun i : ℕ ↦ (F₂ ∘ F₁)^[i] z₀ := by ext w; simp
  rw [heven, hodd]; exact ⟨And.left, fun h ↦ ⟨h, hF₁ _ h⟩⟩

/-- For any two polynomials $F_1, F_2 \in \mathbb{C}_p[X]$ with composition $F = F_2 \circ F_1$,
the $p$-adic alternated filled Julia set of $F_1$ and $F_2$ equals $Q_p(F)$. -/
theorem padicAlternatedGenJuliaSet_eval_eq_padicFilledJuliaSet_comp (p : ℕ) [Fact p.Prime]
    (F₁ F₂ : (ℂ_[p])[X]) :
    padicAlternatedGenJuliaSet p F₁.eval F₂.eval = padicFilledJuliaSet p (F₂.comp F₁).eval := by
  have hcomp : (F₂.comp F₁).eval = F₂.eval ∘ F₁.eval := funext fun _ ↦ eval_comp
  rw [hcomp]
  exact padicAlternatedGenJuliaSet_eq_padicFilledJuliaSet_comp_of_mapsBounded p
    fun _ hS ↦ isBounded_image_eval p F₁ hS

/-- The auxiliary depressed monic quartic polynomial
$F_{c_1, c_2}(X) = (X^2 + c_1)^2 + c_2 = X^4 + 2 c_1 X^2 + (c_1^2 + c_2) \in \mathbb{C}_p[X]$
governing the quadratic $p$-adic alternated system. -/
def padicAlternatedQuarticPoly (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℂ_[p]) : (ℂ_[p])[X] :=
  (padicQuadraticPoly p c₂).comp (padicQuadraticPoly p c₁)

lemma padicAlternatedQuarticPoly_def (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℂ_[p]) :
    padicAlternatedQuarticPoly p c₁ c₂ =
      (padicQuadraticPoly p c₂).comp (padicQuadraticPoly p c₁) := by rfl

/-- Expanded monomial form of `padicAlternatedQuarticPoly`. -/
lemma padicAlternatedQuarticPoly_eq (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℂ_[p]) :
    padicAlternatedQuarticPoly p c₁ c₂ = X ^ 4 + C (2 * c₁) * X ^ 2 + C (c₁ ^ 2 + c₂) := by
  rw [padicAlternatedQuarticPoly_def, padicQuadraticPoly_def, padicQuadraticPoly_def, add_comp,
    X_pow_comp, C_comp, map_add, map_mul, map_ofNat, map_pow]; ring

/-- Representation of `padicAlternatedQuarticPoly` as `depressedMonicPoly p 4` with parameter
vector $(2 c_1, 0, c_1^2 + c_2) \in \mathbb{C}_p^3$. -/
lemma padicAlternatedQuarticPoly_eq_depressedMonicPoly (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℂ_[p]) :
    padicAlternatedQuarticPoly p c₁ c₂ = depressedMonicPoly p 4 ![2 * c₁, 0, c₁ ^ 2 + c₂] := by
  rw [padicAlternatedQuarticPoly_eq, depressedMonicPoly_def, Fin.sum_univ_three]; simp [add_assoc]

@[simp, grind =] lemma eval_padicAlternatedQuarticPoly (p : ℕ) [Fact p.Prime] (c₁ c₂ z : ℂ_[p]) :
    (padicAlternatedQuarticPoly p c₁ c₂).eval z = (z ^ 2 + c₁) ^ 2 + c₂ := by
  rw [padicAlternatedQuarticPoly_def, eval_comp, eval_padicQuadraticPoly, eval_padicQuadraticPoly]

@[simp] lemma natDegree_padicAlternatedQuarticPoly (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℂ_[p]) :
    (padicAlternatedQuarticPoly p c₁ c₂).natDegree = 4 := by
  rw [padicAlternatedQuarticPoly_eq_depressedMonicPoly]
  exact natDegree_depressedMonicPoly p (by decide) _

lemma monic_padicAlternatedQuarticPoly (p : ℕ) [Fact p.Prime] (c₁ c₂ : ℂ_[p]) :
    (padicAlternatedQuarticPoly p c₁ c₂).Monic := by
  rw [padicAlternatedQuarticPoly_eq_depressedMonicPoly]
  exact monic_depressedMonicPoly p (by decide) _

/-- The quadratic $p$-adic alternated Julia set $K_p^{c_1 c_2}$ coincides with the $p$-adic filled
Julia set $Q_p((z^2 + c_1)^2 + c_2)$ of its auxiliary quartic polynomial. -/
theorem padicAlternatedJuliaSet_eq_padicFilledJuliaSet_quartic (p : ℕ) [Fact p.Prime]
    (c₁ c₂ : ℂ_[p]) :
    padicAlternatedJuliaSet p c₁ c₂ =
      padicFilledJuliaSet p (padicAlternatedQuarticPoly p c₁ c₂).eval := by
  rw [padicAlternatedJuliaSet_eq_gen, ← eval_padicQuadraticPoly_eq_padicQuadraticMap,
    ← eval_padicQuadraticPoly_eq_padicQuadraticMap, padicAlternatedQuarticPoly_def,
    padicAlternatedGenJuliaSet_eval_eq_padicFilledJuliaSet_comp]

end AuxiliaryComposition

/-! ### Metric disconnectedness on $\mathbb{C}_p$ and dynamical postcritical boundedness -/

section ConnectivityAndPostcriticalBoundedness

/-- Every subset of the ultrametric space $\mathbb{C}_p$ is totally disconnected in the metric
topology. -/
theorem isTotallyDisconnected_padicComplex (p : ℕ) [Fact p.Prime] (S : Set ℂ_[p]) :
    IsTotallyDisconnected S :=
  isTotallyDisconnected_of_totallyDisconnectedSpace S

/-- In the metric topology of $\mathbb{C}_p$, a subset $S \subseteq \mathbb{C}_p$ is connected if
and only if $S$ is a singleton $\{a\}$. -/
theorem isConnected_padicComplex_iff_exists_singleton (p : ℕ) [Fact p.Prime] {S : Set ℂ_[p]} :
    IsConnected S ↔ ∃ a : ℂ_[p], S = {a} := by
  constructor
  · rintro ⟨⟨a, ha⟩, hpre⟩
    refine ⟨a, Set.ext fun x ↦ ⟨fun hx ↦ hpre.subsingleton hx ha, fun hx ↦ ?_⟩⟩
    rwa [Set.mem_singleton_iff.mp hx]
  · rintro ⟨a, rfl⟩; exact isConnected_singleton

/-- For any polynomial $P \in \mathbb{C}_p[X]$ whose coefficients all have $p$-adic norm at most
$1$, the closed unit disk $\overline{B}(0, 1)$ is contained in $Q_p(P)$. -/
lemma closedBall_subset_padicFilledJuliaSet_of_norm_coeff_le_one (p : ℕ) [Fact p.Prime]
    {P : (ℂ_[p])[X]} (hcoeff : ∀ k : ℕ, ‖P.coeff k‖ ≤ 1) :
    Metric.closedBall (0 : ℂ_[p]) 1 ⊆ padicFilledJuliaSet p P.eval := by
  have hstep : ∀ w : ℂ_[p], ‖w‖ ≤ 1 → ‖P.eval w‖ ≤ 1 := by
    intro w hw
    rw [eval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ ?_
    rw [norm_mul, norm_pow]
    calc ‖P.coeff k‖ * ‖w‖ ^ k
        ≤ 1 * 1 := mul_le_mul (hcoeff k) (pow_le_one₀ (norm_nonneg _) hw)
          (pow_nonneg (norm_nonneg _) k) zero_le_one
      _ = 1 := mul_one 1
  intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [mem_padicFilledJuliaSet_iff]
  refine (Metric.isBounded_closedBall (x := (0 : ℂ_[p])) (r := 1)).subset ?_
  rintro _ ⟨m, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right]; induction m with
  | zero => simpa using hz
  | succ m ih => rw [Function.iterate_succ_apply']; exact hstep _ ih

/-- Whenever all coefficients of $P \in \mathbb{C}_p[X]$ satisfy $\|a_k\|_p \le 1$, the $p$-adic
filled Julia set $Q_p(P)$ contains both $0$ and $1$ and is therefore not connected in the metric
topology of $\mathbb{C}_p$. -/
theorem not_isConnected_padicFilledJuliaSet_of_norm_coeff_le_one (p : ℕ) [Fact p.Prime]
    {P : (ℂ_[p])[X]} (hcoeff : ∀ k : ℕ, ‖P.coeff k‖ ≤ 1) :
    ¬ IsConnected (padicFilledJuliaSet p P.eval) := by
  intro hconn
  have hsub := closedBall_subset_padicFilledJuliaSet_of_norm_coeff_le_one p hcoeff
  exact zero_ne_one (hconn.isPreconnected.subsingleton (hsub (by simp)) (hsub (by simp)))

/-- For any polynomials $F_1, F_2 \in \mathbb{C}_p[X]$ whose composition $F = F_2 \circ F_1$ has all
coefficients of $p$-adic norm at most $1$ (in particular under $\deg(F_2 \circ F_1) \le p$), the
$p$-adic alternated filled Julia set of $F_1$ and $F_2$ is never connected in the metric topology of
$\mathbb{C}_p$. -/
theorem not_isConnected_padicAlternatedGenJuliaSet_of_norm_coeff_le_one (p : ℕ) [Fact p.Prime]
    (F₁ F₂ : (ℂ_[p])[X]) (hcoeff : ∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) :
    ¬ IsConnected (padicAlternatedGenJuliaSet p F₁.eval F₂.eval) := by
  rw [padicAlternatedGenJuliaSet_eval_eq_padicFilledJuliaSet_comp]
  exact not_isConnected_padicFilledJuliaSet_of_norm_coeff_le_one p hcoeff

/-- For $c_1 = c_2 = 0$ ($F_1(z) = F_2(z) = z^2$), the quadratic $p$-adic alternated Julia set
$K_p^{0, 0}$ equals $\overline{B}(0, 1)$. -/
theorem padicAlternatedJuliaSet_zero_zero (p : ℕ) [Fact p.Prime] :
    padicAlternatedJuliaSet p 0 0 = Metric.closedBall (0 : ℂ_[p]) 1 := by
  rw [padicAlternatedJuliaSet_self]
  exact padicFilledJuliaSet_padicQuadraticPoly_of_norm_le_one p (by simp)

/-- Concrete quadratic counterexample to literal metric connectedness: for every prime $p$ (and in
particular $p \ge 5$, where $\deg(z^4) = 4 < p$), $K_p^{0, 0}$ is not connected in
$\mathbb{C}_p$. -/
theorem not_isConnected_padicAlternatedJuliaSet_zero_zero (p : ℕ) [Fact p.Prime] :
    ¬ IsConnected (padicAlternatedJuliaSet p 0 0) := by
  rw [padicAlternatedJuliaSet_zero_zero]; intro hconn
  exact zero_ne_one (hconn.isPreconnected.subsingleton (by simp) (by simp))

/-- Non-vacuity witness for Theorem 5.5 at $p = 2$, $F_1 = F_2 = X$. -/
theorem exists_padicAlternated_natDegree_le_and_norm_coeff_le_one :
    ∃ (p : ℕ) (_ : Fact p.Prime) (F₁ F₂ : (ℂ_[p])[X]),
      (F₂.comp F₁).natDegree ≤ p ∧ ∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1 := by
  refine ⟨2, ⟨Nat.prime_two⟩, X, X, ?_⟩; rw [comp_X, natDegree_X]
  exact ⟨by decide, fun k ↦ by rw [coeff_X]; split_ifs <;> simp⟩

/-- Refutation of literal metric connectedness in Theorem 5.5 under $\deg(F_2 \circ F_1) \le p$ and
$\|(F_2 \circ F_1).\mathrm{coeff}\,k\|_p \le 1$, witnessed by $p = 2$, $F_1 = F_2 = X$. -/
theorem not_forall_isConnected_padicAlternatedGenJuliaSet_of_natDegree_le :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (F₁ F₂ : (ℂ_[p])[X]),
      (F₂.comp F₁).natDegree ≤ p → (∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) →
        IsConnected (padicAlternatedGenJuliaSet p F₁.eval F₂.eval)) := by
  intro h
  have hcoeff : ∀ k : ℕ, ‖((X : (ℂ_[2])[X]).comp X).coeff k‖ ≤ 1 := fun k ↦ by
    rw [comp_X, coeff_X]; split_ifs <;> simp
  exact not_isConnected_padicAlternatedGenJuliaSet_of_norm_coeff_le_one 2 X X hcoeff
    (h 2 X X (by rw [comp_X, natDegree_X]; decide) hcoeff)

/-- Non-vacuity witness (`Monic`, `2 ≤ natDegree`) at $p = 5$, $F_1 = F_2 = X^2$. -/
theorem exists_padicAlternated_two_le_natDegree_le_and_norm_coeff_le_one :
    ∃ (p : ℕ) (_ : Fact p.Prime) (F₁ F₂ : (ℂ_[p])[X]),
      (F₂.comp F₁).Monic ∧ 2 ≤ (F₂.comp F₁).natDegree ∧ (F₂.comp F₁).natDegree ≤ p ∧
        ∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcomp : ((X ^ 2 : (ℂ_[5])[X]).comp (X ^ 2)) = X ^ 4 := by rw [X_pow_comp, ← pow_mul]
  refine ⟨5, this, X ^ 2, X ^ 2, ?_⟩
  rw [hcomp, natDegree_X_pow]
  exact ⟨monic_X_pow 4, by decide, by decide, fun k ↦ by rw [coeff_X_pow]; split_ifs <;> simp⟩

/-- Refutation of literal metric connectedness in Theorem 5.5 (`Monic`, `2 ≤ natDegree`). -/
theorem not_forall_two_le_isConnected_padicAlternatedGenJuliaSet_of_natDegree_le :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (F₁ F₂ : (ℂ_[p])[X]),
      (F₂.comp F₁).Monic → 2 ≤ (F₂.comp F₁).natDegree → (F₂.comp F₁).natDegree ≤ p →
        (∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) →
          IsConnected (padicAlternatedGenJuliaSet p F₁.eval F₂.eval)) := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcomp : ((X ^ 2 : (ℂ_[5])[X]).comp (X ^ 2)) = X ^ 4 := by rw [X_pow_comp, ← pow_mul]
  have hcoeff : ∀ k : ℕ, ‖((X ^ 2 : (ℂ_[5])[X]).comp (X ^ 2)).coeff k‖ ≤ 1 := fun k ↦ by
    rw [hcomp, coeff_X_pow]; split_ifs <;> simp
  exact not_isConnected_padicAlternatedGenJuliaSet_of_norm_coeff_le_one 5 (X ^ 2) (X ^ 2) hcoeff
    (h 5 (X ^ 2) (X ^ 2) (by rw [hcomp]; exact monic_X_pow 4)
      (by rw [hcomp, natDegree_X_pow]; decide) (by rw [hcomp, natDegree_X_pow]; decide) hcoeff)

/-- A polynomial $F \in \mathbb{C}_p[X]$ is postcritically bounded over $\mathbb{C}_p$ if every
critical point $\gamma \in \mathrm{Crit}(F)$ has a bounded forward orbit under $F$ in $\mathbb{C}_p$
(equivalently, $\mathrm{Crit}(F) \subseteq Q_p(F)$). -/
def IsPostcriticallyBoundedPadic (p : ℕ) [Fact p.Prime] (F : (ℂ_[p])[X]) : Prop :=
  ∀ γ ∈ F.criticalPoints, γ ∈ padicFilledJuliaSet p F.eval

lemma isPostcriticallyBoundedPadic_def (p : ℕ) [Fact p.Prime] (F : (ℂ_[p])[X]) :
    IsPostcriticallyBoundedPadic p F =
      (∀ γ ∈ F.criticalPoints, γ ∈ padicFilledJuliaSet p F.eval) := by rfl

@[simp, grind =] lemma isPostcriticallyBoundedPadic_iff {p : ℕ} [Fact p.Prime] {F : (ℂ_[p])[X]} :
    IsPostcriticallyBoundedPadic p F ↔
      ∀ γ ∈ F.criticalPoints, γ ∈ padicFilledJuliaSet p F.eval := by rfl

lemma isPostcriticallyBoundedPadic_iff_subset {p : ℕ} [Fact p.Prime] {F : (ℂ_[p])[X]} :
    IsPostcriticallyBoundedPadic p F ↔ F.criticalPoints ⊆ padicFilledJuliaSet p F.eval := by rfl

/-- A parameter vector $v \in \mathbb{C}_p^{d-1}$ belongs to $\mathcal{M}_p^d$ if and only if
`depressedMonicPoly p d v` is postcritically bounded over $\mathbb{C}_p$. -/
lemma mem_padicMandelbrotSet_iff_isPostcriticallyBoundedPadic {p d : ℕ} [Fact p.Prime]
    {v : Fin (d - 1) → ℂ_[p]} :
    v ∈ padicMandelbrotSet p d ↔ IsPostcriticallyBoundedPadic p (depressedMonicPoly p d v) := by
  rw [mem_padicMandelbrotSet_iff_criticalPoints_subset_padicFilledJuliaSet,
    isPostcriticallyBoundedPadic_iff_subset]

/-- A parameter $c \in \mathbb{C}_p$ belongs to $\mathcal{M}_p^2$ if and only if $z^2 + c$ is
postcritically bounded over $\mathbb{C}_p$. -/
lemma mem_padicQuadraticMandelbrotSet_iff_isPostcriticallyBoundedPadic {p : ℕ}
    [Fact p.Prime] {c : ℂ_[p]} :
    c ∈ padicQuadraticMandelbrotSet p ↔
      IsPostcriticallyBoundedPadic p (padicQuadraticPoly p c) := by
  rw [isPostcriticallyBoundedPadic_iff, criticalPoints_padicQuadraticPoly,
    Set.forall_mem_singleton, mem_padicQuadraticMandelbrotSet_iff_zero_mem_padicFilledJuliaSet]

/-- Every post-critically finite polynomial over $\mathbb{C}_p$ is postcritically bounded. -/
lemma isPostcriticallyBoundedPadic_of_isPostcriticallyFinite (p : ℕ) [Fact p.Prime]
    {F : (ℂ_[p])[X]} (hF : F.IsPostcriticallyFinite) : IsPostcriticallyBoundedPadic p F := by
  rw [isPostcriticallyFinite_iff] at hF; intro γ hγ; rw [mem_padicFilledJuliaSet_iff]
  refine (((Set.finite_singleton γ).union hF).isBounded).subset ?_; rintro _ ⟨n, rfl⟩
  rcases n with _ | n
  · exact Or.inl rfl
  · exact Or.inr (mem_postCriticalSet.mpr ⟨n + 1, by omega, γ, hγ, rfl⟩)

/-- Boundary counterexample at $\deg(F) = p$ for every odd prime $p \ge 3$: the monic polynomial
$F(X) = X^p + X \in \mathbb{C}_p[X]$ has degree $p$ and coefficients in $\{0, 1\}$, yet is not
postcritically bounded over $\mathbb{C}_p$. -/
theorem not_isPostcriticallyBoundedPadic_X_pow_add_X {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ¬ IsPostcriticallyBoundedPadic p (X ^ p + X : (ℂ_[p])[X]) := by
  let v : Fin (p - 1) → ℂ_[p] := fun i ↦ if i.1 = p - 3 then 1 else 0
  have hpoly : depressedMonicPoly p p v = X ^ p + X := by
    rw [depressedMonicPoly_def]; congr 1; rw [Finset.sum_eq_single ⟨p - 3, by omega⟩]
    · simp [v, show p - 2 - (p - 3) = 1 by omega]
    · intro i _ hi; have hne : i.1 ≠ p - 3 := fun heq ↦ hi (Fin.ext heq); simp [v, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  obtain ⟨γ, hγ_pow⟩ := exists_pow_eq_padicComplex p (by omega : 1 ≤ p - 1) (-(p : ℂ_[p])⁻¹)
  have hγ_crit : γ ∈ (X ^ p + X : (ℂ_[p])[X]).criticalPoints := by
    rw [mem_criticalPoints, derivative_add, derivative_X_pow, derivative_X, eval_add, eval_mul,
      eval_C, eval_pow, eval_X, eval_one, hγ_pow]
    have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); simp [hp_ne]
  have hγ_gt : 1 < ‖γ‖ := by
    have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hpow_eq : ‖γ‖ ^ (p - 1) = (p : ℝ) := by
      rw [← norm_pow, hγ_pow, norm_neg, norm_inv, norm_p_padicComplex, inv_inv]
    by_contra! hle; linarith [pow_le_one₀ (n := p - 1) (norm_nonneg _) hle]
  intro hpcb
  have hv_bound : ∀ i : Fin (p - 1), ‖v i‖ ≤ (1 : ℝ) ^ (i.1 + 2) := by
    intro i; dsimp only [v]; split_ifs <;> simp
  have horb :
      Bornology.IsBounded (Set.range fun m : ℕ ↦ (depressedMonicPoly p p v).eval^[m] γ) := by
    rw [hpoly]; exact (mem_padicFilledJuliaSet_iff).mp (hpcb γ hγ_crit)
  exact not_isBounded_orbit_depressedMonicPoly_of_lt (by omega : 2 ≤ p) le_rfl hv_bound hγ_gt horb

/-- Boundary counterexample at $\deg(F) = p = 2$: the non-depressed monic polynomial
$F(X) = X^2 + X \in \mathbb{C}_2[X]$ has degree $2$ and coefficients in $\{0, 1\}$, yet its critical
point $-\frac{1}{2}$ escapes at rate $\|F^n(-1/2)\|_2 = 2^{2^n} \to \infty$. -/
theorem not_isPostcriticallyBoundedPadic_two_X_sq_add_X :
    ¬ IsPostcriticallyBoundedPadic 2 (X ^ 2 + X : (ℂ_[2])[X]) := by
  let F : (ℂ_[2])[X] := X ^ 2 + X
  have hcrit : (-1 / 2 : ℂ_[2]) ∈ F.criticalPoints := by
    rw [mem_criticalPoints]; simp only [F, derivative_add, derivative_X_pow, derivative_X,
      eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]; norm_num
  have hhalf_norm : ‖(-1 / 2 : ℂ_[2])‖ = 2 := by
    have h2 : ‖(2 : ℂ_[2])‖ = (2 : ℝ)⁻¹ := norm_p_padicComplex 2
    rw [show (-1 / 2 : ℂ_[2]) = -(2 : ℂ_[2])⁻¹ by ring, norm_neg, norm_inv, h2]; norm_num
  have hstep : ∀ w : ℂ_[2], 1 < ‖w‖ → ‖F.eval w‖ = ‖w‖ ^ 2 := by
    intro w hw
    have hlt : ‖w‖ < ‖w ^ 2‖ := by
      rw [norm_pow]; simpa using pow_lt_pow_right₀ hw (by decide : 1 < 2)
    rw [show F.eval w = w ^ 2 + w by simp [F], norm_add_eq_left_of_norm_lt hlt, norm_pow]
  have hiter : ∀ m : ℕ, ‖F.eval^[m] (-1 / 2)‖ = (2 : ℝ) ^ (2 ^ m) := by
    intro m; induction m with
    | zero => simpa using hhalf_norm
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hgt : 1 < ‖F.eval^[m] (-1 / 2)‖ := by
        rw [ih]
        calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 ^ m) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow m 2 (by decide))
      rw [hstep _ hgt, ih, ← pow_mul, pow_succ]
  intro hpcb; have hmem := (mem_padicFilledJuliaSet_iff).mp (hpcb (-1 / 2) hcrit)
  refine not_isBounded_range_of_norm_ge_pow (by norm_num : (1 : ℝ) < 2) (fun m ↦ ?_) hmem
  rw [hiter m]; exact pow_le_pow_right₀ (by norm_num) (Nat.lt_pow_self (by decide : 1 < 2)).le

/-- Universal sharpness at $\deg(F_2 \circ F_1) = p$: for **every** prime $p$, there exist
polynomials $F_1, F_2 \in \mathbb{C}_p[X]$ whose composition $F = F_2 \circ F_1$ is monic of degree
$p$ with all coefficients in $\{0, 1\}$ (hence $\|a_k\|_p \le 1$ for all $k$), yet $F$ is not
postcritically bounded over $\mathbb{C}_p$. -/
theorem exists_monic_natDegree_eq_not_isPostcriticallyBoundedPadic (p : ℕ) [Fact p.Prime] :
    ∃ F₁ F₂ : (ℂ_[p])[X],
      (F₂.comp F₁).Monic ∧ (F₂.comp F₁).natDegree = p ∧
        (∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) ∧
        ¬ IsPostcriticallyBoundedPadic p (F₂.comp F₁) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨X, X ^ p + X, ?_⟩; rw [comp_X]
  have hmonic : (X ^ p + X : (ℂ_[p])[X]).Monic := by
    refine (monic_X_pow p).add_of_left ?_
    rw [degree_X (R := ℂ_[p]), degree_X_pow (R := ℂ_[p])]; exact_mod_cast (by omega : 1 < p)
  have hdeg : (X ^ p + X : (ℂ_[p])[X]).natDegree = p := by
    refine (natDegree_add_eq_left_of_natDegree_lt ?_).trans (natDegree_X_pow p)
    rw [natDegree_X (R := ℂ_[p]), natDegree_X_pow (R := ℂ_[p])]; omega
  have hcoeff : ∀ k : ℕ, ‖(X ^ p + X : (ℂ_[p])[X]).coeff k‖ ≤ 1 := by
    intro k; rw [coeff_add, coeff_X_pow, coeff_X]
    by_cases hkp : k = p
    · rw [hkp, ite_eq_left rfl, ite_eq_right (by omega : 1 ≠ p), add_zero, norm_one]
    · rw [ite_eq_right hkp, zero_add]; split_ifs <;> simp
  refine ⟨hmonic, hdeg, hcoeff, ?_⟩
  rcases eq_or_lt_of_le hp2 with rfl | hgt
  · exact not_isPostcriticallyBoundedPadic_two_X_sq_add_X
  · exact not_isPostcriticallyBoundedPadic_X_pow_add_X (by omega)

/-- Refutation of universal postcritical boundedness under $\deg(F_2 \circ F_1) \le p$ and
$\|(F_2 \circ F_1).\mathrm{coeff}\,k\|_p \le 1$, witnessed at $p = 2$. -/
theorem not_forall_isPostcriticallyBoundedPadic_comp_of_natDegree_le :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (F₁ F₂ : (ℂ_[p])[X]),
      (F₂.comp F₁).natDegree ≤ p → (∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) →
        IsPostcriticallyBoundedPadic p (F₂.comp F₁)) := by
  intro h; obtain ⟨F₁, F₂, _, hdeg, hcoeff, hnot⟩ :=
    exists_monic_natDegree_eq_not_isPostcriticallyBoundedPadic 2
  exact hnot (h 2 F₁ F₂ hdeg.le hcoeff)

/-- Refutation of universal postcritical boundedness under `Monic`, $2 \le \deg(F_2 \circ F_1)
\le p$, and $\|(F_2 \circ F_1).\mathrm{coeff}\,k\|_p \le 1$, witnessed at $p = 2$. -/
theorem not_forall_two_le_monic_isPostcriticallyBoundedPadic_comp_of_natDegree_le :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (F₁ F₂ : (ℂ_[p])[X]),
      (F₂.comp F₁).Monic → 2 ≤ (F₂.comp F₁).natDegree → (F₂.comp F₁).natDegree ≤ p →
        (∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) → IsPostcriticallyBoundedPadic p (F₂.comp F₁)) := by
  intro h
  obtain ⟨F₁, F₂, hm, hd, hc, hnot⟩ := exists_monic_natDegree_eq_not_isPostcriticallyBoundedPadic 2
  exact hnot (h 2 F₁ F₂ hm (by omega) hd.le hc)

/-- Sharpness of the unit-leading-coefficient hypothesis when $\deg(F_2 \circ F_1) < p$: for every
prime $p \ge 5$, the degree-$2$ polynomials $F_1(X) = X^2$ and $F_2(X) = p X^2 + X$ over
$\mathbb{C}_p$ satisfy $\deg(F_2 \circ F_1) = 4 < p$ and $\|(F_2 \circ F_1).\mathrm{coeff}\,k\|_p
\le 1$ for all $k$, yet $F_2 \circ F_1 = p X^4 + X^2$ has critical points with unbounded forward
orbits. -/
theorem not_isPostcriticallyBoundedPadic_nonunit_leadingCoeff {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    let F₁ : (ℂ_[p])[X] := X ^ 2
    let F₂ : (ℂ_[p])[X] := C (p : ℂ_[p]) * X ^ 2 + X
    F₁.natDegree = 2 ∧ F₂.natDegree = 2 ∧ (F₂.comp F₁).natDegree = 4 ∧
      (∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) ∧
      ¬ IsPostcriticallyBoundedPadic p (F₂.comp F₁) := by
  dsimp only
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := norm_p_padicComplex p
  have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hcomp : (C (p : ℂ_[p]) * X ^ 2 + X : (ℂ_[p])[X]).comp (X ^ 2) =
      C (p : ℂ_[p]) * X ^ 4 + X ^ 2 := by
    rw [add_comp, mul_comp, C_comp, X_pow_comp, X_comp, ← pow_mul]
  have hdeg1 : (X ^ 2 : (ℂ_[p])[X]).natDegree = 2 := natDegree_X_pow 2
  have hdeg2 : (C (p : ℂ_[p]) * X ^ 2 + X : (ℂ_[p])[X]).natDegree = 2 := by
    have hlead : (C (p : ℂ_[p]) * X ^ 2 : (ℂ_[p])[X]).natDegree = 2 :=
      natDegree_C_mul_X_pow 2 (p : ℂ_[p]) hp_ne
    rw [natDegree_add_eq_left_of_natDegree_lt
      (by rw [hlead, natDegree_X (R := ℂ_[p])]; decide), hlead]
  have hdeg_comp : (C (p : ℂ_[p]) * X ^ 4 + X ^ 2 : (ℂ_[p])[X]).natDegree = 4 := by
    have hlead : (C (p : ℂ_[p]) * X ^ 4 : (ℂ_[p])[X]).natDegree = 4 :=
      natDegree_C_mul_X_pow 4 (p : ℂ_[p]) hp_ne
    rw [natDegree_add_eq_left_of_natDegree_lt
      (by rw [hlead, natDegree_X_pow (R := ℂ_[p])]; decide), hlead]
  have hcoeff : ∀ k : ℕ, ‖(C (p : ℂ_[p]) * X ^ 4 + X ^ 2 : (ℂ_[p])[X]).coeff k‖ ≤ 1 := by
    intro k
    rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_pow]
    by_cases hk4 : k = 4
    · subst hk4
      simp only [ite_true, mul_one]
      rw [ite_eq_right (by decide : (4 : ℕ) ≠ 2), add_zero]
      exact norm_natCast_le_one_padicComplex p p
    · rw [ite_eq_right hk4, mul_zero, zero_add]; split_ifs <;> simp
  rw [hcomp]
  refine ⟨hdeg1, hdeg2, hdeg_comp, hcoeff, ?_⟩
  let F : (ℂ_[p])[X] := C (p : ℂ_[p]) * X ^ 4 + X ^ 2
  obtain ⟨γ, hγ_sq⟩ := exists_pow_eq_padicComplex p (by decide : 1 ≤ 2) (-(2 * (p : ℂ_[p]))⁻¹)
  have hγ_crit : γ ∈ F.criticalPoints := by
    rw [mem_criticalPoints]
    simp only [F, derivative_add, derivative_C_mul, derivative_X_pow, eval_add, eval_mul,
      eval_C, eval_pow, eval_X]
    change (p : ℂ_[p]) * (((4 : ℕ) : ℂ_[p]) * γ ^ (4 - 1)) +
      ((2 : ℕ) : ℂ_[p]) * γ ^ (2 - 1) = 0
    rw [show γ ^ (4 - 1) = γ * γ ^ 2 by ring, hγ_sq]
    push_cast; field_simp [hp_ne]; ring
  have hF_γ : F.eval γ = -(4 * (p : ℂ_[p]))⁻¹ := by
    simp only [F, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [show γ ^ 4 = (γ ^ 2) ^ 2 by ring, hγ_sq]
    field_simp [hp_ne]; ring
  have hnorm_F_γ : ‖F.eval γ‖ = (p : ℝ) := by
    have h4_norm : ‖(4 : ℂ_[p])‖ = 1 :=
      norm_natCast_eq_one_of_not_dvd p (k := 4) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    rw [hF_γ, norm_neg, norm_inv, norm_mul, h4_norm, hp_norm, one_mul, inv_inv]
  have hstep : ∀ w : ℂ_[p], (p : ℝ) ≤ ‖w‖ → 2 * ‖w‖ ≤ ‖F.eval w‖ ∧ (p : ℝ) ≤ ‖F.eval w‖ := by
    intro w hw
    have hw2 : (p : ℝ) * 2 ≤ ‖w‖ ^ 2 := by nlinarith
    have hlead : ‖(p : ℂ_[p]) * w ^ 4‖ = (p : ℝ)⁻¹ * ‖w‖ ^ 4 := by
      rw [norm_mul, hp_norm, norm_pow]
    have hlt : ‖w ^ 2‖ < ‖(p : ℂ_[p]) * w ^ 4‖ := by
      rw [norm_pow, hlead, show ‖w‖ ^ 4 = ‖w‖ ^ 2 * ‖w‖ ^ 2 by ring, inv_mul_eq_div,
        lt_div_iff₀ hp_pos]
      nlinarith
    have hnorm_eq : ‖F.eval w‖ = (p : ℝ)⁻¹ * ‖w‖ ^ 4 := by
      rw [show F.eval w = (p : ℂ_[p]) * w ^ 4 + w ^ 2 by simp [F],
        norm_add_eq_left_of_norm_lt hlt, hlead]
    have hw3 : 2 * (p : ℝ) ≤ ‖w‖ ^ 3 := by
      rw [show ‖w‖ ^ 3 = ‖w‖ ^ 2 * ‖w‖ by ring]; nlinarith
    rw [hnorm_eq, inv_mul_eq_div, show ‖w‖ ^ 4 = ‖w‖ ^ 3 * ‖w‖ by ring]
    exact ⟨(le_div_iff₀ hp_pos).mpr (by nlinarith), (le_div_iff₀ hp_pos).mpr (by nlinarith)⟩
  have hiter : ∀ m : ℕ, (2 : ℝ) ^ m ≤ ‖F.eval^[m + 1] γ‖ ∧ (p : ℝ) ≤ ‖F.eval^[m + 1] γ‖ := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Function.iterate_one, pow_zero, hnorm_F_γ]
      exact ⟨by linarith, le_rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h2w, hpw⟩ := hstep _ ih.2
      refine ⟨?_, hpw⟩
      calc (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
        _ ≤ 2 * ‖F.eval^[m + 1] γ‖ := by linarith [ih.1]
        _ ≤ ‖F.eval (F.eval^[m + 1] γ)‖ := h2w
  intro hpcb; have horb := (mem_padicFilledJuliaSet_iff).mp (hpcb γ hγ_crit)
  have hsub : Bornology.IsBounded (Set.range fun m : ℕ ↦ F.eval^[m + 1] γ) :=
    horb.subset fun _ ⟨m, hm⟩ ↦ ⟨m + 1, hm⟩
  exact not_isBounded_range_of_norm_ge_pow (by norm_num : (1 : ℝ) < 2) (fun m ↦ (hiter m).1) hsub

/-- Refutation of universal postcritical boundedness under $\deg(F_2 \circ F_1) < p$ and
$\|(F_2 \circ F_1).\mathrm{coeff}\,k\|_p \le 1$ without a unit-leading-coefficient hypothesis,
witnessed at $p = 5$. -/
theorem not_forall_isPostcriticallyBoundedPadic_comp_of_natDegree_lt :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (F₁ F₂ : (ℂ_[p])[X]),
      (F₂.comp F₁).natDegree < p → (∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) →
        IsPostcriticallyBoundedPadic p (F₂.comp F₁)) := by
  intro h; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨_, _, hdeg, hcoeff, hnot⟩ :=
    not_isPostcriticallyBoundedPadic_nonunit_leadingCoeff (p := 5) (by decide)
  exact hnot (h 5 _ _ (by omega) hcoeff)

/-- Unit-leading-coefficient generalization of closed-unit-disk invariance: if $P \in
\mathbb{C}_p[X]$ satisfies $\|P.\mathrm{leadingCoeff}\|_p = 1$, $\deg(P) \ge 2$, and
$\|P.\mathrm{coeff}\,k\|_p \le 1$ for all $k \in \mathbb{N}$, then $Q_p(P) = \overline{B}(0, 1)$. -/
theorem padicFilledJuliaSet_eval_eq_closedBall_of_norm_leadingCoeff_eq_one (p : ℕ) [Fact p.Prime]
    {P : (ℂ_[p])[X]} (hlc : ‖P.leadingCoeff‖ = 1) (hdeg : 2 ≤ P.natDegree)
    (hcoeff : ∀ k : ℕ, ‖P.coeff k‖ ≤ 1) :
    padicFilledJuliaSet p P.eval = Metric.closedBall (0 : ℂ_[p]) 1 := by
  let d := P.natDegree; have hd : 2 ≤ d := hdeg
  refine Set.Subset.antisymm ?_
    (closedBall_subset_padicFilledJuliaSet_of_norm_coeff_le_one p hcoeff)
  intro z hz_bdd; rw [mem_padicFilledJuliaSet_iff] at hz_bdd
  rw [Metric.mem_closedBall, dist_zero_right]; by_contra! hgt
  have hescape : ∀ w : ℂ_[p], 1 < ‖w‖ → ‖P.eval w‖ = ‖w‖ ^ d := by
    intro w hw; have hw_pos : 0 < ‖w‖ := by linarith
    have hexp : P.eval w = P.coeff d * w ^ d + ∑ k ∈ Finset.range d, P.coeff k * w ^ k := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    have hlead : ‖P.coeff d * w ^ d‖ = ‖w‖ ^ d := by
      have hcd : P.coeff d = P.leadingCoeff := rfl
      rw [hcd, norm_mul, hlc, one_mul, norm_pow]
    have hne : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    obtain ⟨k, hk, hsum⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
      fun j : ℕ ↦ P.coeff j * w ^ j
    have hk_lt : k < d := Finset.mem_range.mp hk
    have hterm : ‖P.coeff k * w ^ k‖ < ‖P.coeff d * w ^ d‖ := by
      rw [hlead, norm_mul, norm_pow]
      calc ‖P.coeff k‖ * ‖w‖ ^ k
          ≤ 1 * ‖w‖ ^ k := mul_le_mul_of_nonneg_right (hcoeff k) (pow_nonneg hw_pos.le k)
        _ = ‖w‖ ^ k := one_mul _
        _ < ‖w‖ ^ d := pow_lt_pow_right₀ hw hk_lt
    rw [hexp, norm_add_eq_left_of_norm_lt (hsum.trans_lt hterm), hlead]
  have hiter : ∀ m : ℕ, ‖P.eval^[m] z‖ = ‖z‖ ^ (d ^ m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hw_gt : 1 < ‖P.eval^[m] z‖ := by
        rw [ih]
        calc (1 : ℝ) < ‖z‖ ^ 1 := by simpa using hgt
          _ ≤ ‖z‖ ^ (d ^ m) := pow_le_pow_right₀ hgt.le (Nat.one_le_pow m d (by omega))
      rw [hescape _ hw_gt, ih, ← pow_mul, pow_succ]
  refine not_isBounded_range_of_norm_ge_pow hgt (fun m ↦ ?_) hz_bdd
  rw [hiter m]; exact pow_le_pow_right₀ hgt.le (Nat.lt_pow_self (by omega : 1 < d)).le

/-- Whenever $F = F_2 \circ F_1$ satisfies $\|F.\mathrm{leadingCoeff}\|_p = 1$, $\deg(F) \ge 2$, and
$\|F.\mathrm{coeff}\,k\|_p \le 1$ for all $k$, the $p$-adic alternated filled Julia set of $F_1$ and
$F_2$ equals $\overline{B}(0, 1)$. -/
theorem padicAlternatedGenJuliaSet_eq_closedBall_of_norm_leadingCoeff_eq_one (p : ℕ) [Fact p.Prime]
    {F₁ F₂ : (ℂ_[p])[X]} (hlc : ‖(F₂.comp F₁).leadingCoeff‖ = 1)
    (hdeg : 2 ≤ (F₂.comp F₁).natDegree) (hcoeff : ∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) :
    padicAlternatedGenJuliaSet p F₁.eval F₂.eval = Metric.closedBall (0 : ℂ_[p]) 1 := by
  rw [padicAlternatedGenJuliaSet_eval_eq_padicFilledJuliaSet_comp]
  exact padicFilledJuliaSet_eval_eq_closedBall_of_norm_leadingCoeff_eq_one p hlc hdeg hcoeff

/-- Good-reduction critical-point bound: if $P \in \mathbb{C}_p[X]$ satisfies
$1 \le \deg(P) < p$, $\|P.\mathrm{leadingCoeff}\|_p = 1$, and $\|P.\mathrm{coeff}\,k\|_p \le 1$ for
all $k \in \mathbb{N}$, then every critical point $\gamma \in \mathrm{Crit}(P)$ has $\|\gamma\|_p
\le 1$. -/
lemma norm_le_one_of_mem_criticalPoints_of_natDegree_lt (p : ℕ) [Fact p.Prime] {P : (ℂ_[p])[X]}
    (hdeg_pos : 1 ≤ P.natDegree) (hdeg_lt : P.natDegree < p) (hlc : ‖P.leadingCoeff‖ = 1)
    (hcoeff : ∀ k : ℕ, ‖P.coeff k‖ ≤ 1) {γ : ℂ_[p]} (hγ : γ ∈ P.criticalPoints) :
    ‖γ‖ ≤ 1 := by
  let d := P.natDegree; have hd_pos : 1 ≤ d := hdeg_pos; have hd_lt : d < p := hdeg_lt
  by_contra! hgt; have hγ_pos : 0 < ‖γ‖ := by linarith
  have hexp_poly : P = C (P.coeff d) * X ^ d + ∑ k ∈ Finset.range d, C (P.coeff k) * X ^ k := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_range_succ, add_comm]
  have hderiv_eval : P.derivative.eval γ =
      P.coeff d * ((d : ℂ_[p]) * γ ^ (d - 1)) +
        ∑ k ∈ Finset.range d, ((C (P.coeff k) * X ^ k).derivative).eval γ := by
    conv_lhs => rw [hexp_poly]
    rw [derivative_add, derivative_C_mul, derivative_X_pow, map_sum, eval_add, eval_mul, eval_C,
      eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
  have hlead_norm : ‖P.coeff d * ((d : ℂ_[p]) * γ ^ (d - 1))‖ = ‖γ‖ ^ (d - 1) := by
    have hcd : P.coeff d = P.leadingCoeff := rfl
    have hd_norm : ‖(d : ℂ_[p])‖ = 1 :=
      norm_natCast_eq_one_of_not_dvd p (Nat.not_dvd_of_pos_of_lt (by omega) hd_lt)
    rw [hcd, norm_mul, norm_mul, hlc, hd_norm, one_mul, one_mul, norm_pow]
  have hne : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨k, hk, hsum⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    fun j : ℕ ↦ ((C (P.coeff j) * X ^ j).derivative).eval γ
  have hk_lt : k < d := Finset.mem_range.mp hk
  have hterm_lt : ‖((C (P.coeff k) * X ^ k).derivative).eval γ‖ <
      ‖P.coeff d * ((d : ℂ_[p]) * γ ^ (d - 1))‖ := by
    rw [hlead_norm]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [pow_zero, mul_one, derivative_C, eval_zero, norm_zero]; exact pow_pos hγ_pos _
    · rw [derivative_C_mul, derivative_X_pow, eval_mul, eval_mul, eval_C, eval_C, eval_pow,
        eval_X, norm_mul, norm_mul, norm_pow]
      have hck : ‖P.coeff k‖ * ‖(k : ℂ_[p])‖ ≤ 1 := by
        simpa using mul_le_mul (hcoeff k) (norm_natCast_le_one_padicComplex p k)
          (norm_nonneg _) zero_le_one
      calc ‖P.coeff k‖ * (‖(k : ℂ_[p])‖ * ‖γ‖ ^ (k - 1))
          = (‖P.coeff k‖ * ‖(k : ℂ_[p])‖) * ‖γ‖ ^ (k - 1) := by ring
        _ ≤ 1 * ‖γ‖ ^ (k - 1) := mul_le_mul_of_nonneg_right hck (pow_nonneg hγ_pos.le _)
        _ = ‖γ‖ ^ (k - 1) := one_mul _
        _ < ‖γ‖ ^ (d - 1) := pow_lt_pow_right₀ hgt (by omega)
  have hnorm_deriv : ‖P.derivative.eval γ‖ = ‖γ‖ ^ (d - 1) := by
    rw [hderiv_eval, norm_add_eq_left_of_norm_lt (hsum.trans_lt hterm_lt), hlead_norm]
  rw [mem_criticalPoints] at hγ; rw [hγ, norm_zero] at hnorm_deriv
  exact (pow_pos hγ_pos (d - 1)).ne hnorm_deriv

/-- Sharp postcritical-boundedness theorem over $\mathbb{C}_p$: if $\deg(P) < p$,
$\|P.\mathrm{leadingCoeff}\|_p = 1$, and $\|P.\mathrm{coeff}\,k\|_p \le 1$ for all $k \in
\mathbb{N}$, then $P$ is postcritically bounded over $\mathbb{C}_p$. -/
theorem isPostcriticallyBoundedPadic_of_natDegree_lt (p : ℕ) [Fact p.Prime] {P : (ℂ_[p])[X]}
    (hdeg : P.natDegree < p) (hlc : ‖P.leadingCoeff‖ = 1) (hcoeff : ∀ k : ℕ, ‖P.coeff k‖ ≤ 1) :
    IsPostcriticallyBoundedPadic p P := by
  rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hd_pos
  · intro γ _; rw [eq_C_of_natDegree_eq_zero hd0, mem_padicFilledJuliaSet_iff]
    refine (({γ, P.coeff 0} : Set ℂ_[p]).toFinite.isBounded).subset ?_; rintro _ ⟨m, rfl⟩
    dsimp only; rcases m with _ | m
    · simp
    · rw [Function.iterate_succ_apply', eval_C]; simp
  · intro γ hγ
    have hγ_le := norm_le_one_of_mem_criticalPoints_of_natDegree_lt p hd_pos hdeg hlc hcoeff hγ
    refine closedBall_subset_padicFilledJuliaSet_of_norm_coeff_le_one p hcoeff ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using hγ_le

/-- Repaired postcritical-boundedness criterion for $p$-adic alternated polynomial pairs: if
$F_1, F_2 \in \mathbb{C}_p[X]$ satisfy $\deg(F_2 \circ F_1) < p$,
$\|(F_2 \circ F_1).\mathrm{leadingCoeff}\|_p = 1$, and $\|(F_2 \circ F_1).\mathrm{coeff}\,k\|_p \le
1$ for all $k \in \mathbb{N}$, then $F_2 \circ F_1$ is postcritically bounded over
$\mathbb{C}_p$. -/
theorem isPostcriticallyBoundedPadic_comp_of_natDegree_lt (p : ℕ) [Fact p.Prime]
    {F₁ F₂ : (ℂ_[p])[X]} (hdeg : (F₂.comp F₁).natDegree < p)
    (hlc : ‖(F₂.comp F₁).leadingCoeff‖ = 1) (hcoeff : ∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) :
    IsPostcriticallyBoundedPadic p (F₂.comp F₁) :=
  isPostcriticallyBoundedPadic_of_natDegree_lt p hdeg hlc hcoeff

/-- Monic specialization of the postcritical-boundedness criterion for $F_2 \circ F_1$. -/
theorem isPostcriticallyBoundedPadic_comp_of_monic_of_natDegree_lt (p : ℕ) [Fact p.Prime]
    {F₁ F₂ : (ℂ_[p])[X]} (hmonic : (F₂.comp F₁).Monic) (hdeg : (F₂.comp F₁).natDegree < p)
    (hcoeff : ∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) :
    IsPostcriticallyBoundedPadic p (F₂.comp F₁) :=
  isPostcriticallyBoundedPadic_comp_of_natDegree_lt p hdeg
    (by rw [hmonic.leadingCoeff, norm_one]) hcoeff

/-- Direct subset formulation of Theorem 5.5: under $\deg(F_2 \circ F_1) < p$, unit leading
coefficient, and integral coefficients, $\mathrm{Crit}(F_2 \circ F_1) \subseteq K_p(F_1, F_2)$. -/
theorem criticalPoints_comp_subset_padicAlternatedGenJuliaSet_of_natDegree_lt {p : ℕ}
    [Fact p.Prime] {F₁ F₂ : (ℂ_[p])[X]} (hdeg : (F₂.comp F₁).natDegree < p)
    (hlc : ‖(F₂.comp F₁).leadingCoeff‖ = 1) (hcoeff : ∀ k : ℕ, ‖(F₂.comp F₁).coeff k‖ ≤ 1) :
    (F₂.comp F₁).criticalPoints ⊆ padicAlternatedGenJuliaSet p F₁.eval F₂.eval := by
  rw [padicAlternatedGenJuliaSet_eval_eq_padicFilledJuliaSet_comp]
  exact isPostcriticallyBoundedPadic_comp_of_natDegree_lt p hdeg hlc hcoeff

/-- For every prime $p$ and parameters $c_1, c_2 \in \mathbb{C}_p$ with $\|c_1\|_p \le 1$ and
$\|c_2\|_p \le 1$, the quadratic $p$-adic alternated Julia set $K_p^{c_1 c_2}$ equals
$\overline{B}(0, 1)$. -/
theorem padicAlternatedJuliaSet_eq_closedBall_of_norm_le_one (p : ℕ) [Fact p.Prime]
    {c₁ c₂ : ℂ_[p]} (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) :
    padicAlternatedJuliaSet p c₁ c₂ = Metric.closedBall (0 : ℂ_[p]) 1 := by
  rw [padicAlternatedJuliaSet_eq_padicFilledJuliaSet_quartic,
    padicAlternatedQuarticPoly_eq_depressedMonicPoly]
  refine padicFilledJuliaSet_depressedMonicPoly_of_norm_le_one p (by decide) fun i ↦ ?_
  fin_cases i
  · dsimp; rw [norm_mul]
    simpa using mul_le_mul (norm_natCast_le_one_padicComplex p 2) hc₁ (norm_nonneg _) zero_le_one
  · simp
  · dsimp; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hc₂)
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc₁

/-- Exact parameter characterization via $\mathcal{M}_p^4$: for every prime $p \ge 5$ and all
$c_1, c_2 \in \mathbb{C}_p$, the auxiliary quartic polynomial $(z^2 + c_1)^2 + c_2$ is
postcritically bounded over $\mathbb{C}_p$ if and only if $\|c_1\|_p \le 1$ and
$\|c_2\|_p \le 1$. -/
theorem isPostcriticallyBoundedPadic_quartic_iff {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {c₁ c₂ : ℂ_[p]} :
    IsPostcriticallyBoundedPadic p (padicAlternatedQuarticPoly p c₁ c₂) ↔
      ‖c₁‖ ≤ 1 ∧ ‖c₂‖ ≤ 1 := by
  rw [padicAlternatedQuarticPoly_eq_depressedMonicPoly,
    ← mem_padicMandelbrotSet_iff_isPostcriticallyBoundedPadic,
    padicMandelbrotSet_eq_polydisk_of_lt (by decide : 2 ≤ 4) (by omega : 4 < p), Set.mem_ofPred_eq]
  have h2_norm : ‖(2 : ℂ_[p])‖ = 1 :=
    norm_natCast_eq_one_of_not_dvd p (k := 2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  constructor
  · intro hv; have h0 := hv 0; have h2 :=
    hv 2; dsimp at h0 h2; rw [norm_mul, h2_norm, one_mul] at h0
    refine ⟨h0, ?_⟩; rw [show c₂ = (c₁ ^ 2 + c₂) + -(c₁ ^ 2) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 ?_)
    rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) h0
  · rintro ⟨hc₁, hc₂⟩ i; fin_cases i
    · dsimp; rw [norm_mul, h2_norm, one_mul]; exact hc₁
    · simp
    · dsimp; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hc₂)
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc₁

/-- Exact $\mathcal{M}_p^4$ characterization for every prime $p \ge 4$ (as $4$ is not prime). -/
theorem isPostcriticallyBoundedPadic_quartic_iff_of_four_le {p : ℕ} [Fact p.Prime] (hp : 4 ≤ p)
    {c₁ c₂ : ℂ_[p]} :
    IsPostcriticallyBoundedPadic p (padicAlternatedQuarticPoly p c₁ c₂) ↔ ‖c₁‖ ≤ 1 ∧ ‖c₂‖ ≤ 1 :=
  isPostcriticallyBoundedPadic_quartic_iff <|
    lt_of_le_of_ne hp fun h ↦ absurd (h ▸ (Fact.out : p.Prime)) (by decide)

end ConnectivityAndPostcriticalBoundedness

/-! ### Concrete alternated quadratic example: $F_1(z) = z^2 - \frac{1}{4}$, $F_2(z) = z^2 +
\frac{1}{2}$ -/

section AlternatedQuadraticExample

/-- The first quadratic polynomial $F_1(X) = X^2 - \frac{1}{4} \in \mathbb{C}_p[X]$ of the concrete
alternated example. -/
def exampleAltF1 (p : ℕ) [Fact p.Prime] : (ℂ_[p])[X] := padicQuadraticPoly p (-1 / 4)

lemma exampleAltF1_def (p : ℕ) [Fact p.Prime] :
    exampleAltF1 p = padicQuadraticPoly p (-1 / 4) := by rfl

/-- The second quadratic polynomial $F_2(X) = X^2 + \frac{1}{2} \in \mathbb{C}_p[X]$ of the concrete
alternated example. -/
def exampleAltF2 (p : ℕ) [Fact p.Prime] : (ℂ_[p])[X] := padicQuadraticPoly p (1 / 2)

lemma exampleAltF2_def (p : ℕ) [Fact p.Prime] :
    exampleAltF2 p = padicQuadraticPoly p (1 / 2) := by rfl

/-- The auxiliary quartic composition $F = F_2 \circ F_1 \in \mathbb{C}_p[X]$ for
$F_1(z) = z^2 - \frac{1}{4}$ and $F_2(z) = z^2 + \frac{1}{2}$. -/
def exampleAltQuartic (p : ℕ) [Fact p.Prime] : (ℂ_[p])[X] :=
  (exampleAltF2 p).comp (exampleAltF1 p)

lemma exampleAltQuartic_def (p : ℕ) [Fact p.Prime] :
    exampleAltQuartic p = (exampleAltF2 p).comp (exampleAltF1 p) := by rfl

lemma exampleAltQuartic_eq_padicAlternatedQuarticPoly (p : ℕ) [Fact p.Prime] :
    exampleAltQuartic p = padicAlternatedQuarticPoly p (-1 / 4) (1 / 2) := by rfl

/-- Explicit monomial expansion $F(X) = X^4 - \frac{1}{2} X^2 + \frac{9}{16}$ of
`exampleAltQuartic`. -/
theorem exampleAltQuartic_eq (p : ℕ) [Fact p.Prime] :
    exampleAltQuartic p = X ^ 4 - C (1 / 2 : ℂ_[p]) * X ^ 2 + C (9 / 16 : ℂ_[p]) := by
  rw [exampleAltQuartic_eq_padicAlternatedQuarticPoly, padicAlternatedQuarticPoly_eq,
    show (2 * (-1 / 4 : ℂ_[p])) = -(1 / 2 : ℂ_[p]) by norm_num,
    show (-1 / 4 : ℂ_[p]) ^ 2 + 1 / 2 = (9 / 16 : ℂ_[p]) by norm_num, map_neg]; ring

@[simp, grind =] lemma eval_exampleAltQuartic (p : ℕ) [Fact p.Prime] (z : ℂ_[p]) :
    (exampleAltQuartic p).eval z = z ^ 4 - 1 / 2 * z ^ 2 + 9 / 16 := by
  rw [exampleAltQuartic_eq]; simp

@[simp] lemma natDegree_exampleAltQuartic (p : ℕ) [Fact p.Prime] :
    (exampleAltQuartic p).natDegree = 4 :=
  natDegree_padicAlternatedQuarticPoly p (-1 / 4) (1 / 2)

lemma monic_exampleAltQuartic (p : ℕ) [Fact p.Prime] : (exampleAltQuartic p).Monic :=
  monic_padicAlternatedQuarticPoly p (-1 / 4) (1 / 2)

/-- The formal derivative of $F(X) = X^4 - \frac{1}{2} X^2 + \frac{9}{16}$ equals $4 X^3 - X$. -/
theorem derivative_exampleAltQuartic (p : ℕ) [Fact p.Prime] :
    (exampleAltQuartic p).derivative = C 4 * X ^ 3 - X := by
  rw [exampleAltQuartic_eq]
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul, derivative_C,
    add_zero]
  have hhalf : C (1 / 2 : ℂ_[p]) * (C ((2 : ℕ) : ℂ_[p]) * X ^ (2 - 1)) = X := by
    rw [← mul_assoc, ← map_mul, show (1 / 2 : ℂ_[p]) * ((2 : ℕ) : ℂ_[p]) = 1 by norm_num,
      map_one, one_mul, pow_one]
  rw [hhalf]; simp

/-- Over $\mathbb{C}_p$, the critical points of $F(z) = z^4 - \frac{1}{2} z^2 + \frac{9}{16}$ are
$0$, $\frac{1}{2}$, and $-\frac{1}{2}$. -/
theorem criticalPoints_exampleAltQuartic (p : ℕ) [Fact p.Prime] :
    (exampleAltQuartic p).criticalPoints = {0, 1 / 2, -1 / 2} := by
  ext z; rw [mem_criticalPoints, derivative_exampleAltQuartic]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hfac : (4 : ℂ_[p]) * z ^ 3 - z = 4 * z * (z - 1 / 2) * (z + 1 / 2) := by ring
  have h4 : (4 : ℂ_[p]) ≠ 0 := by norm_num
  rw [hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero]; simp only [h4, false_or, sub_eq_zero]
  constructor
  · rintro ((rfl | rfl) | h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by linear_combination h))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · right; ring

/-- $\frac{1}{2}$ is a fixed point of $F(z) = z^4 - \frac{1}{2} z^2 + \frac{9}{16}$. -/
lemma eval_exampleAltQuartic_half (p : ℕ) [Fact p.Prime] :
    (exampleAltQuartic p).eval (1 / 2) = 1 / 2 := by rw [eval_exampleAltQuartic]; norm_num

/-- $-\frac{1}{2}$ maps in one step to the fixed point $\frac{1}{2}$ under
$F(z) = z^4 - \frac{1}{2} z^2 + \frac{9}{16}$. -/
lemma eval_exampleAltQuartic_neg_half (p : ℕ) [Fact p.Prime] :
    (exampleAltQuartic p).eval (-1 / 2) = 1 / 2 := by rw [eval_exampleAltQuartic]; norm_num

/-- Every iterate of $\frac{1}{2}$ under `exampleAltQuartic p` equals $\frac{1}{2}$. -/
lemma iterate_eval_exampleAltQuartic_half (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (exampleAltQuartic p).eval^[n] (1 / 2) = 1 / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, eval_exampleAltQuartic_half]

/-- Every iterate of $-\frac{1}{2}$ under `exampleAltQuartic p` equals $-\frac{1}{2}$ at $n = 0$ and
$\frac{1}{2}$ for $n \ge 1$. -/
lemma iterate_eval_exampleAltQuartic_neg_half (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (exampleAltQuartic p).eval^[n] (-1 / 2) = if n = 0 then -1 / 2 else 1 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [ite_eq_left rfl, eval_exampleAltQuartic_neg_half, ite_eq_right (Nat.succ_ne_zero 0)]
    · rw [ite_eq_right hn, eval_exampleAltQuartic_half, ite_eq_right (Nat.succ_ne_zero n)]

/-- For every prime $p$, the critical point $\frac{1}{2}$ belongs to $Q_p(F)$. -/
lemma half_mem_padicFilledJuliaSet_exampleAltQuartic (p : ℕ) [Fact p.Prime] :
    (1 / 2 : ℂ_[p]) ∈ padicFilledJuliaSet p (exampleAltQuartic p).eval := by
  rw [mem_padicFilledJuliaSet_iff]; refine (({1 / 2} : Set ℂ_[p]).toFinite.isBounded).subset ?_
  rintro _ ⟨n, rfl⟩; dsimp only; rw [iterate_eval_exampleAltQuartic_half]; exact Set.mem_singleton _

/-- For every prime $p$, the preperiodic critical point $-\frac{1}{2}$ belongs to $Q_p(F)$. -/
lemma neg_half_mem_padicFilledJuliaSet_exampleAltQuartic (p : ℕ) [Fact p.Prime] :
    (-1 / 2 : ℂ_[p]) ∈ padicFilledJuliaSet p (exampleAltQuartic p).eval := by
  rw [mem_padicFilledJuliaSet_iff]
  refine (({-1 / 2, 1 / 2} : Set ℂ_[p]).toFinite.isBounded).subset ?_
  rintro _ ⟨n, rfl⟩; dsimp only; rw [iterate_eval_exampleAltQuartic_neg_half]; split_ifs <;> simp

/-- Because $\pm \frac{1}{2}$ are preperiodic for every prime $p$, `exampleAltQuartic p` is
postcritically bounded over $\mathbb{C}_p$ if and only if the critical point $0$ belongs to
$Q_p(F)$. -/
theorem isPostcriticallyBoundedPadic_exampleAltQuartic_iff_zero_mem (p : ℕ) [Fact p.Prime] :
    IsPostcriticallyBoundedPadic p (exampleAltQuartic p) ↔
      (0 : ℂ_[p]) ∈ padicFilledJuliaSet p (exampleAltQuartic p).eval := by
  rw [isPostcriticallyBoundedPadic_iff, criticalPoints_exampleAltQuartic]
  refine ⟨fun h ↦ h 0 (by simp), ?_⟩
  rintro h0 γ (rfl | rfl | rfl)
  · exact h0
  · exact half_mem_padicFilledJuliaSet_exampleAltQuartic p
  · exact neg_half_mem_padicFilledJuliaSet_exampleAltQuartic p

/-- At $n = 0$, the zeroth iterate $F^0(0) = 0$ over $\mathbb{C}_2$ has $2$-adic norm $0$. -/
lemma norm_zero_iterate_exampleAltQuartic_two_zero :
    ‖(exampleAltQuartic 2).eval^[0] 0‖ = 0 := by simp

private lemma norm_nine_div_sixteen_two : ‖(9 / 16 : ℂ_[2])‖ = 16 := by
  have h9 : ‖(9 : ℂ_[2])‖ = 1 := norm_natCast_eq_one_of_not_dvd 2 (k := 9) (by decide)
  have h2 : ‖(2 : ℂ_[2])‖ = (2 : ℝ)⁻¹ := norm_p_padicComplex 2
  rw [norm_div, h9, show (16 : ℂ_[2]) = (2 : ℂ_[2]) ^ 4 by norm_num, norm_pow, h2]; norm_num

private lemma norm_eval_exampleAltQuartic_two_of_ge {w : ℂ_[2]} (hw : 4 ≤ ‖w‖) :
    ‖(exampleAltQuartic 2).eval w‖ = ‖w‖ ^ 4 := by
  have h2 : ‖(2 : ℂ_[2])‖ = (2 : ℝ)⁻¹ := norm_p_padicComplex 2
  have hhalf : ‖(1 / 2 : ℂ_[2])‖ = 2 := by rw [one_div, norm_inv, h2]; norm_num
  have heq : (exampleAltQuartic 2).eval w = w ^ 4 + (-(1 / 2 * w ^ 2) + 9 / 16) := by
    rw [eval_exampleAltQuartic]; ring
  have hlow : ‖-(1 / 2 * w ^ 2) + 9 / 16‖ ≤ max (2 * ‖w‖ ^ 2) 16 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · rw [norm_neg, norm_mul, hhalf, norm_pow]
    · rw [norm_nine_div_sixteen_two]
  have hlt : max (2 * ‖w‖ ^ 2) 16 < ‖w ^ 4‖ := by
    rw [norm_pow, show ‖w‖ ^ 4 = ‖w‖ ^ 2 * ‖w‖ ^ 2 by ring, max_lt_iff]
    have hw2 : 16 ≤ ‖w‖ ^ 2 := by nlinarith
    constructor <;> nlinarith
  rw [heq, norm_add_eq_left_of_norm_lt (hlow.trans_lt hlt), norm_pow]

/-- Exact $2$-adic escape formula for the origin under $F(z) = z^4 - \frac{1}{2} z^2 +
\frac{9}{16}$: for every $n \ge 1$, $\|F^n(0)\|_2 = 2^{4^n}$. -/
theorem norm_iterate_exampleAltQuartic_two_zero {n : ℕ} (hn : 1 ≤ n) :
    ‖(exampleAltQuartic 2).eval^[n] 0‖ = (2 : ℝ) ^ (4 ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    simp only [zero_add, Function.iterate_one, pow_one]
    have h0 : (exampleAltQuartic 2).eval 0 = 9 / 16 := by rw [eval_exampleAltQuartic]; norm_num
    rw [h0, norm_nine_div_sixteen_two]; norm_num
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hprev : ‖(exampleAltQuartic 2).eval^[k + 1] 0‖ = (2 : ℝ) ^ (4 ^ (k + 1)) := ih hk1
    rw [Function.iterate_succ_apply']
    have hge4 : 4 ≤ ‖(exampleAltQuartic 2).eval^[k + 1] 0‖ := by
      rw [hprev]
      have hexp : 4 ≤ 4 ^ (k + 1) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) hk1
      calc (4 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (4 ^ (k + 1)) := pow_le_pow_right₀ (by norm_num) hexp
    rw [norm_eval_exampleAltQuartic_two_of_ge hge4, hprev, ← pow_mul, ← pow_succ]

/-- Over $\mathbb{C}_2$, the origin escapes under $F(z) = z^4 - \frac{1}{2} z^2 + \frac{9}{16}$ and
therefore does not belong to $Q_2(F)$. -/
theorem zero_notMem_padicFilledJuliaSet_exampleAltQuartic_two :
    (0 : ℂ_[2]) ∉ padicFilledJuliaSet 2 (exampleAltQuartic 2).eval := by
  rw [mem_padicFilledJuliaSet_iff]; intro hbdd
  have hsub : Bornology.IsBounded (Set.range fun k : ℕ ↦ (exampleAltQuartic 2).eval^[k + 1] 0) :=
    hbdd.subset fun _ ⟨k, hk⟩ ↦ ⟨k + 1, hk⟩
  refine not_isBounded_range_of_norm_ge_pow (by norm_num : (1 : ℝ) < 2) (fun k ↦ ?_) hsub
  rw [norm_iterate_exampleAltQuartic_two_zero (by omega)]
  exact pow_le_pow_right₀ (by norm_num)
    ((Nat.le_succ k).trans (Nat.lt_pow_self (by decide : 1 < 4)).le)

/-- Over $\mathbb{C}_2$, $0 \notin K_2^{-1/4, 1/2}$. -/
theorem zero_notMem_padicAlternatedJuliaSet_exampleAlt_two :
    (0 : ℂ_[2]) ∉ padicAlternatedJuliaSet 2 (-1 / 4) (1 / 2) := by
  rw [padicAlternatedJuliaSet_eq_padicFilledJuliaSet_quartic,
    ← exampleAltQuartic_eq_padicAlternatedQuarticPoly]
  exact zero_notMem_padicFilledJuliaSet_exampleAltQuartic_two

/-- Over $\mathbb{C}_2$, `exampleAltQuartic 2` is not postcritically bounded. -/
theorem not_isPostcriticallyBoundedPadic_exampleAltQuartic_two :
    ¬ IsPostcriticallyBoundedPadic 2 (exampleAltQuartic 2) := by
  rw [isPostcriticallyBoundedPadic_exampleAltQuartic_iff_zero_mem]
  exact zero_notMem_padicFilledJuliaSet_exampleAltQuartic_two

/-- For every prime $p \ge 5$, each nonzero coefficient ($k \in \{0, 2, 4\}$) of
$F(X) = X^4 - \frac{1}{2} X^2 + \frac{9}{16} \in \mathbb{C}_p[X]$ has $p$-adic norm equal to
$1$. -/
theorem norm_coeff_exampleAltQuartic_eq_one {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {k : ℕ}
    (hk : k = 0 ∨ k = 2 ∨ k = 4) :
    ‖(exampleAltQuartic p).coeff k‖ = 1 := by
  have h2 : ‖(2 : ℂ_[p])‖ = 1 :=
    norm_natCast_eq_one_of_not_dvd p (k := 2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : ‖(3 : ℂ_[p])‖ = 1 :=
    norm_natCast_eq_one_of_not_dvd p (k := 3) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  rw [exampleAltQuartic_eq]
  rcases hk with rfl | rfl | rfl
  · have hc0 : (X ^ 4 - C (1 / 2 : ℂ_[p]) * X ^ 2 + C (9 / 16 : ℂ_[p])).coeff 0 = 9 / 16 := by simp
    rw [hc0, norm_div, show (9 : ℂ_[p]) = (3 : ℂ_[p]) ^ 2 by norm_num,
      show (16 : ℂ_[p]) = (2 : ℂ_[p]) ^ 4 by norm_num, norm_pow, norm_pow, h3, h2]; norm_num
  · have hc2 : (X ^ 4 - C (1 / 2 : ℂ_[p]) * X ^ 2 + C (9 / 16 : ℂ_[p])).coeff 2 = -(1 / 2) := by
      simp
    rw [hc2, norm_neg, norm_div, norm_one, h2, div_one]
  · have hc4 : (X ^ 4 - C (1 / 2 : ℂ_[p]) * X ^ 2 + C (9 / 16 : ℂ_[p])).coeff 4 = 1 := by simp
    rw [hc4, norm_one]

/-- For every prime $p \ge 5$ and every index $k \in \mathbb{N}$, the $k$-th coefficient of
`exampleAltQuartic p` has $p$-adic norm at most $1$. -/
theorem norm_coeff_exampleAltQuartic_le_one {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (k : ℕ) :
    ‖(exampleAltQuartic p).coeff k‖ ≤ 1 := by
  by_cases hk : k = 0 ∨ k = 2 ∨ k = 4
  · exact (norm_coeff_exampleAltQuartic_eq_one hp hk).le
  · push Not at hk; obtain ⟨hk0, hk2, hk4⟩ := hk
    rw [exampleAltQuartic_eq, coeff_add, coeff_sub, coeff_X_pow, ite_eq_right hk4, coeff_C_mul,
      coeff_X_pow, ite_eq_right hk2, coeff_C, ite_eq_right hk0]; simp

/-- For every prime $p \ge 5$, the auxiliary quartic polynomial
$F(z) = z^4 - \frac{1}{2} z^2 + \frac{9}{16}$ is postcritically bounded over $\mathbb{C}_p$. -/
theorem isPostcriticallyBoundedPadic_exampleAltQuartic {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    IsPostcriticallyBoundedPadic p (exampleAltQuartic p) := by
  refine isPostcriticallyBoundedPadic_of_natDegree_lt p
    (by rw [natDegree_exampleAltQuartic]; omega)
    (by rw [(monic_exampleAltQuartic p).leadingCoeff, norm_one])
    (norm_coeff_exampleAltQuartic_le_one hp)

/-- For every prime $p \ge 5$, the $p$-adic filled Julia set $Q_p(F)$ of
$F(z) = z^4 - \frac{1}{2} z^2 + \frac{9}{16}$ equals the closed unit disk $\overline{B}(0, 1)$. -/
theorem padicFilledJuliaSet_exampleAltQuartic_eq_closedBall {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    padicFilledJuliaSet p (exampleAltQuartic p).eval = Metric.closedBall (0 : ℂ_[p]) 1 :=
  padicFilledJuliaSet_eval_eq_closedBall_of_monic_of_norm_coeff_le_one p
    (monic_exampleAltQuartic p) (by rw [natDegree_exampleAltQuartic]; decide)
    (norm_coeff_exampleAltQuartic_le_one hp)

/-- For every prime $p \ge 5$, the $p$-adic alternated Julia set $K_p^{-1/4, 1/2}$ of
$F_1(z) = z^2 - \frac{1}{4}$ and $F_2(z) = z^2 + \frac{1}{2}$ equals $\overline{B}(0, 1)$. -/
theorem padicAlternatedJuliaSet_exampleAlt_eq_closedBall {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    padicAlternatedJuliaSet p (-1 / 4) (1 / 2) = Metric.closedBall (0 : ℂ_[p]) 1 := by
  rw [padicAlternatedJuliaSet_eq_padicFilledJuliaSet_quartic,
    ← exampleAltQuartic_eq_padicAlternatedQuarticPoly]
  exact padicFilledJuliaSet_exampleAltQuartic_eq_closedBall hp

end AlternatedQuadraticExample

end Papers.arxiv_2507_02133
