module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Core Definitions for Bounded Discrete Bridges

This module formalizes the foundational definitions of simple directed lattice walks,
characteristic Laurent polynomials, the kernel equation, pre-v3 Assumption 1 predicates (simple
critical points and squarefree shifted polynomial; Assumption 1 was removed in v3), periodicity,
reduced walks, weighted bridge counts, generating functions, and second-order exponents from
Section 3 and Section 4.4 of Pierre Nicodème, *Bounded Discrete Bridges* (`arXiv:2506.02982v3`).

It also constructs concrete canonical walk witnesses (Motzkin, normalized Motzkin, Dyck,
a cubic branch-point walk, and the paper's named examples) and proves public non-vacuity
theorems certifying that all standing hypotheses hold jointly.
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators
open Polynomial LaurentPolynomial Finset

/-- A simple directed lattice walk with jump range `[-c, d]` and nonnegative rational weights
whose extremal jumps `-c` and `d` carry strictly positive weight (Definition 1,
`def:jumps`, `rhbridge.tex:397`). -/
structure DirectedWalk where
  /-- Magnitude of the largest negative jump `-c`. -/
  c : ℕ
  /-- Value of the largest positive jump `d`. -/
  d : ℕ
  /-- At least one negative jump (`c > 0`). -/
  hc : 0 < c
  /-- At least one positive jump (`d > 0`). -/
  hd : 0 < d
  /-- Rational step weight `p_j` for each integer jump `j`. -/
  weight : ℤ → ℚ
  /-- All step weights are nonnegative. -/
  weight_nonneg : ∀ j, 0 ≤ weight j
  /-- Weights vanish below `-c`. -/
  weight_eq_zero_of_lt : ∀ j, j < -(c : ℤ) → weight j = 0
  /-- Weights vanish above `d`. -/
  weight_eq_zero_of_gt : ∀ j, (d : ℤ) < j → weight j = 0
  /-- The maximal downward jump `-c` has strictly positive weight. -/
  weight_neg_c_pos : 0 < weight (-(c : ℤ))
  /-- The maximal upward jump `d` has strictly positive weight. -/
  weight_d_pos : 0 < weight (d : ℤ)

/-- The integer interval `[-c, d]` containing all possible jumps of `W`. -/
def DirectedWalk.jumpRange (W : DirectedWalk) : Finset ℤ :=
  Finset.Icc (-(W.c : ℤ)) (W.d : ℤ)

/-- The active jump set `S = {j ∈ [-c, d] | p_j > 0}` of `W`. -/
def DirectedWalk.jumpSet (W : DirectedWalk) : Finset ℤ :=
  W.jumpRange.filter (fun j => 0 < W.weight j)

/-- Characteristic Laurent polynomial `P(u) = ∑_{j=-c}^d p_j u^j` (`eq:charpoly`). -/
noncomputable def DirectedWalk.charLaurent (W : DirectedWalk) : LaurentPolynomial ℚ :=
  ∑ j ∈ W.jumpRange, LaurentPolynomial.C (W.weight j) * LaurentPolynomial.T j

/-- Complex evaluation `P(u) = ∑_{j=-c}^d p_j u^j` of the characteristic Laurent polynomial. -/
noncomputable def DirectedWalk.evalP (W : DirectedWalk) (u : ℂ) : ℂ :=
  ∑ j ∈ W.jumpRange, (W.weight j : ℂ) * u ^ j

/-- Real evaluation `P(u) = ∑_{j=-c}^d p_j u^j` of the characteristic Laurent polynomial. -/
noncomputable def DirectedWalk.evalPReal (W : DirectedWalk) (u : ℝ) : ℝ :=
  ∑ j ∈ W.jumpRange, (W.weight j : ℝ) * u ^ j

/-- First derivative `P'(u) = ∑_{j=-c}^d j p_j u^{j-1}` over `ℂ`. -/
noncomputable def DirectedWalk.derivP (W : DirectedWalk) (u : ℂ) : ℂ :=
  ∑ j ∈ W.jumpRange, (W.weight j : ℂ) * (j : ℂ) * u ^ (j - 1)

/-- Second derivative `P''(u) = ∑_{j=-c}^d j(j-1) p_j u^{j-2}` over `ℂ`. -/
noncomputable def DirectedWalk.deriv2P (W : DirectedWalk) (u : ℂ) : ℂ :=
  ∑ j ∈ W.jumpRange, (W.weight j : ℂ) * (j : ℂ) * ((j : ℂ) - 1) * u ^ (j - 2)

/-- First derivative `P'(u)` over `ℝ`. -/
noncomputable def DirectedWalk.derivPReal (W : DirectedWalk) (u : ℝ) : ℝ :=
  ∑ j ∈ W.jumpRange, (W.weight j : ℝ) * (j : ℝ) * u ^ (j - 1)

/-- Second derivative `P''(u)` over `ℝ`. -/
noncomputable def DirectedWalk.deriv2PReal (W : DirectedWalk) (u : ℝ) : ℝ :=
  ∑ j ∈ W.jumpRange, (W.weight j : ℝ) * (j : ℝ) * ((j : ℝ) - 1) * u ^ (j - 2)

/-- Shifted polynomial `Π(u) = u^c P(u) ∈ ℚ[u]` (`eq:dPu`). -/
noncomputable def DirectedWalk.shiftedPoly (W : DirectedWalk) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (W.c + W.d + 1),
    Polynomial.C (W.weight ((k : ℤ) - W.c)) * Polynomial.X ^ k

/-- Kernel polynomial `K(z, u) = u^c - z u^c P(u) ∈ ℂ[u]` (`eq:kerneleq`). -/
noncomputable def DirectedWalk.kernelPoly (W : DirectedWalk) (z : ℂ) : Polynomial ℂ :=
  Polynomial.X ^ W.c - Polynomial.C z * W.shiftedPoly.map (algebraMap ℚ ℂ)

/-- Pre-v3 Assumption 1 condition (removed in `arXiv:2506.02982v3`): no critical point `v ≠ 0`
has `P'(v) = 0` and `P''(v) = 0`. -/
def DirectedWalk.NoRepeatedCriticalPoints (W : DirectedWalk) : Prop :=
  ∀ u : ℂ, u ≠ 0 → W.derivP u = 0 → W.deriv2P u ≠ 0

/-- Pre-v3 Assumption 1 prose condition (removed in `arXiv:2506.02982v3`): the polynomial
`u^c P(u)` has no repeated factor over `ℂ`. -/
def DirectedWalk.SquarefreeShiftedPoly (W : DirectedWalk) : Prop :=
  Squarefree (W.shiftedPoly.map (algebraMap ℚ ℂ))

/-- Strong conjunction of both pre-v3 Assumption 1 conditions (removed in `arXiv:2506.02982v3`;
retained to show counterexamples satisfy even the stronger pre-v3 hypothesis). -/
def DirectedWalk.SatisfiesAssumption1 (W : DirectedWalk) : Prop :=
  W.NoRepeatedCriticalPoints ∧ W.SquarefreeShiftedPoly

/-- A walk admits period `p > 0` if `p` divides `j + c` for every active jump `j ∈ S`,
equivalently `u^c P(u) = H(u^p)` (Definition 2, `def:period`, `rhbridge.tex:424`). -/
def DirectedWalk.AdmitsPeriod (W : DirectedWalk) (p : ℕ) : Prop :=
  0 < p ∧ ∀ j ∈ W.jumpSet, (p : ℤ) ∣ (j + W.c)

/-- The fundamental period `p = gcd {j + c | j ∈ S}` of `W` (Definition 2, `def:period`). -/
def DirectedWalk.fundamentalPeriod (W : DirectedWalk) : ℕ :=
  W.jumpSet.gcd (fun j => (j + W.c).natAbs)

/-- A walk is aperiodic if its fundamental period is `1` (Definition 2, `def:period`). -/
def DirectedWalk.IsAperiodic (W : DirectedWalk) : Prop :=
  W.fundamentalPeriod = 1

/-- A walk is reduced if `gcd(S) = 1` (Definition 2, `def:period`, `rhbridge.tex:440`). -/
def DirectedWalk.IsReduced (W : DirectedWalk) : Prop :=
  W.jumpSet.gcd Int.natAbs = 1

/-- A walk is a probability walk if its step weights sum to `1` (`P(1) = 1`). -/
def DirectedWalk.IsProbabilityWalk (W : DirectedWalk) : Prop :=
  (∑ j ∈ W.jumpRange, W.weight j) = 1

/-- Weight of a concrete `n`-step path `s : Fin n → W.jumpRange`. -/
def DirectedWalk.walkWeight (W : DirectedWalk) {n : ℕ} (s : Fin n → W.jumpRange) : ℚ :=
  ∏ i : Fin n, W.weight (s i).1

/-- Altitude `y_k = ∑_{i < k} s_i` at time `k ∈ {0, ..., n}` of a path `s` starting at `0`. -/
def partialSum {W : DirectedWalk} {n : ℕ} (s : Fin n → W.jumpRange) (k : Fin (n + 1)) : ℤ :=
  ∑ i : Fin n with i.1 < k.1, (s i).1

/-- A path of length `n` is a bridge if it returns to altitude `0` at time `n`. -/
def IsBridge {W : DirectedWalk} {n : ℕ} (s : Fin n → W.jumpRange) : Prop :=
  partialSum s (Fin.last n) = 0

/-- A path strictly exceeds barrier `h` if some altitude `y_k` satisfies `y_k > h`. -/
def ExceedsHeight {W : DirectedWalk} {n : ℕ} (h : ℝ) (s : Fin n → W.jumpRange) : Prop :=
  ∃ k : Fin (n + 1), h < (partialSum s k : ℝ)

/-- A path stays bounded by `h` if every altitude `y_k` satisfies `y_k ≤ h`. -/
def StaysBelowHeight {W : DirectedWalk} {n : ℕ} (h : ℝ) (s : Fin n → W.jumpRange) : Prop :=
  ∀ k : Fin (n + 1), (partialSum s k : ℝ) ≤ h

/-- Total weight `V_n = b_n^{<∞}` of unbounded bridges of length `n`. -/
noncomputable def DirectedWalk.unboundedBridgeCount (W : DirectedWalk) (n : ℕ) : ℚ :=
  ∑ s : Fin n → W.jumpRange, @ite _ (IsBridge s) (Classical.propDecidable _) (W.walkWeight s) 0

/-- Total weight `f_{n, m}` of paths of length `n` staying `≤ h` and ending at altitude `m`. -/
noncomputable def DirectedWalk.boundedWalkWeight (W : DirectedWalk) (h : ℝ) (n : ℕ) (m : ℤ) : ℚ :=
  ∑ s : Fin n → W.jumpRange,
    @ite _ (StaysBelowHeight h s ∧ partialSum s (Fin.last n) = m) (Classical.propDecidable _)
      (W.walkWeight s) 0

/-- Total weight `b_n^{>h}` of bridges of length `n` that strictly exceed barrier `h`. -/
noncomputable def DirectedWalk.bridgeExceedingCount (W : DirectedWalk) (h : ℝ) (n : ℕ) : ℚ :=
  ∑ s : Fin n → W.jumpRange,
    @ite _ (IsBridge s ∧ ExceedsHeight h s) (Classical.propDecidable _) (W.walkWeight s) 0

/-- Conditional probability `β_n^{>h} = b_n^{>h} / b_n^{<∞}` that a bridge exceeds `h`. -/
noncomputable def DirectedWalk.bridgeExceedanceProb (W : DirectedWalk) (h : ℝ) (n : ℕ) : ℝ :=
  (W.bridgeExceedingCount h n : ℝ) / (W.unboundedBridgeCount n : ℝ)

/-- Generating function `B_h(z) = ∑_{n ≥ 0} b_n^{>h} z^n` of bridges exceeding height `h`. -/
noncomputable def DirectedWalk.bridgeExceedingGF (W : DirectedWalk) (h : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (W.bridgeExceedingCount h n : ℂ) * z ^ n

/-- Shifted generating function `B̄_h(z) = ∑_{n ≥ 0} b_{n+1}^{>h} z^n` (`B_h(z) = z B̄_h(z)`). -/
noncomputable def DirectedWalk.bridgeExceedingGFBar (W : DirectedWalk) (h : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (W.bridgeExceedingCount h (n + 1) : ℂ) * z ^ n

/-- Generating function `∑_{n ≥ 0} V_n z^n` of unbounded bridges. -/
noncomputable def DirectedWalk.unboundedBridgeGF (W : DirectedWalk) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (W.unboundedBridgeCount n : ℂ) * z ^ n

/-! ### Basic API lemmas for `DirectedWalk` -/

lemma DirectedWalk.jumpRange_def (W : DirectedWalk) :
    W.jumpRange = Finset.Icc (-(W.c : ℤ)) (W.d : ℤ) := by
  unfold DirectedWalk.jumpRange; rfl

lemma DirectedWalk.jumpSet_def (W : DirectedWalk) :
    W.jumpSet = W.jumpRange.filter (fun j => 0 < W.weight j) := by
  unfold DirectedWalk.jumpSet; rfl

@[simp]
lemma DirectedWalk.mem_jumpRange_iff (W : DirectedWalk) {j : ℤ} :
    j ∈ W.jumpRange ↔ -(W.c : ℤ) ≤ j ∧ j ≤ (W.d : ℤ) := by
  simp [DirectedWalk.jumpRange]

@[simp]
lemma DirectedWalk.mem_jumpSet_iff (W : DirectedWalk) {j : ℤ} :
    j ∈ W.jumpSet ↔ 0 < W.weight j := by
  simp only [DirectedWalk.jumpSet, Finset.mem_filter, DirectedWalk.mem_jumpRange_iff,
    and_iff_right_iff_imp]
  intro hpos
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    linarith [W.weight_eq_zero_of_lt j hlt]
  · by_contra hgt
    push Not at hgt
    linarith [W.weight_eq_zero_of_gt j hgt]

lemma DirectedWalk.neg_c_mem_jumpSet (W : DirectedWalk) : -(W.c : ℤ) ∈ W.jumpSet := by
  simp [W.weight_neg_c_pos]

lemma DirectedWalk.d_mem_jumpSet (W : DirectedWalk) : (W.d : ℤ) ∈ W.jumpSet := by
  simp [W.weight_d_pos]

lemma DirectedWalk.charLaurent_def (W : DirectedWalk) :
    W.charLaurent =
      ∑ j ∈ W.jumpRange, LaurentPolynomial.C (W.weight j) * LaurentPolynomial.T j := by
  unfold DirectedWalk.charLaurent; rfl

lemma DirectedWalk.evalP_def (W : DirectedWalk) (u : ℂ) :
    W.evalP u = ∑ j ∈ W.jumpRange, (W.weight j : ℂ) * u ^ j := by
  unfold DirectedWalk.evalP; rfl

lemma DirectedWalk.evalPReal_def (W : DirectedWalk) (u : ℝ) :
    W.evalPReal u = ∑ j ∈ W.jumpRange, (W.weight j : ℝ) * u ^ j := by
  unfold DirectedWalk.evalPReal; rfl

lemma DirectedWalk.derivP_def (W : DirectedWalk) (u : ℂ) :
    W.derivP u = ∑ j ∈ W.jumpRange, (W.weight j : ℂ) * (j : ℂ) * u ^ (j - 1) := by
  unfold DirectedWalk.derivP; rfl

lemma DirectedWalk.deriv2P_def (W : DirectedWalk) (u : ℂ) :
    W.deriv2P u =
      ∑ j ∈ W.jumpRange, (W.weight j : ℂ) * (j : ℂ) * ((j : ℂ) - 1) * u ^ (j - 2) := by
  unfold DirectedWalk.deriv2P; rfl

lemma DirectedWalk.derivPReal_def (W : DirectedWalk) (u : ℝ) :
    W.derivPReal u = ∑ j ∈ W.jumpRange, (W.weight j : ℝ) * (j : ℝ) * u ^ (j - 1) := by
  unfold DirectedWalk.derivPReal; rfl

lemma DirectedWalk.deriv2PReal_def (W : DirectedWalk) (u : ℝ) :
    W.deriv2PReal u =
      ∑ j ∈ W.jumpRange, (W.weight j : ℝ) * (j : ℝ) * ((j : ℝ) - 1) * u ^ (j - 2) := by
  unfold DirectedWalk.deriv2PReal; rfl

lemma DirectedWalk.shiftedPoly_def (W : DirectedWalk) :
    W.shiftedPoly = ∑ k ∈ Finset.range (W.c + W.d + 1),
      Polynomial.C (W.weight ((k : ℤ) - W.c)) * Polynomial.X ^ k := by
  unfold DirectedWalk.shiftedPoly; rfl

lemma DirectedWalk.kernelPoly_def (W : DirectedWalk) (z : ℂ) :
    W.kernelPoly z =
      Polynomial.X ^ W.c - Polynomial.C z * W.shiftedPoly.map (algebraMap ℚ ℂ) := by
  unfold DirectedWalk.kernelPoly; rfl

lemma DirectedWalk.noRepeatedCriticalPoints_iff (W : DirectedWalk) :
    W.NoRepeatedCriticalPoints ↔ ∀ u : ℂ, u ≠ 0 → W.derivP u = 0 → W.deriv2P u ≠ 0 := by
  unfold DirectedWalk.NoRepeatedCriticalPoints; rfl

lemma DirectedWalk.squarefreeShiftedPoly_iff (W : DirectedWalk) :
    W.SquarefreeShiftedPoly ↔ Squarefree (W.shiftedPoly.map (algebraMap ℚ ℂ)) := by
  unfold DirectedWalk.SquarefreeShiftedPoly; rfl

lemma DirectedWalk.satisfiesAssumption1_iff (W : DirectedWalk) :
    W.SatisfiesAssumption1 ↔ W.NoRepeatedCriticalPoints ∧ W.SquarefreeShiftedPoly := by
  unfold DirectedWalk.SatisfiesAssumption1; rfl

lemma DirectedWalk.admitsPeriod_iff (W : DirectedWalk) {p : ℕ} :
    W.AdmitsPeriod p ↔ 0 < p ∧ ∀ j ∈ W.jumpSet, (p : ℤ) ∣ (j + W.c) := by
  unfold DirectedWalk.AdmitsPeriod; rfl

lemma DirectedWalk.fundamentalPeriod_def (W : DirectedWalk) :
    W.fundamentalPeriod = W.jumpSet.gcd (fun j => (j + W.c).natAbs) := by
  unfold DirectedWalk.fundamentalPeriod; rfl

lemma DirectedWalk.isAperiodic_iff (W : DirectedWalk) :
    W.IsAperiodic ↔ W.fundamentalPeriod = 1 := by
  unfold DirectedWalk.IsAperiodic; rfl

lemma DirectedWalk.isReduced_iff (W : DirectedWalk) :
    W.IsReduced ↔ W.jumpSet.gcd Int.natAbs = 1 := by
  unfold DirectedWalk.IsReduced; rfl

lemma DirectedWalk.isProbabilityWalk_iff (W : DirectedWalk) :
    W.IsProbabilityWalk ↔ (∑ j ∈ W.jumpRange, W.weight j) = 1 := by
  unfold DirectedWalk.IsProbabilityWalk; rfl

lemma DirectedWalk.walkWeight_def (W : DirectedWalk) {n : ℕ} (s : Fin n → W.jumpRange) :
    W.walkWeight s = ∏ i : Fin n, W.weight (s i).1 := by
  unfold DirectedWalk.walkWeight; rfl

lemma partialSum_def {W : DirectedWalk} {n : ℕ} (s : Fin n → W.jumpRange) (k : Fin (n + 1)) :
    partialSum s k = ∑ i : Fin n with i.1 < k.1, (s i).1 := by
  unfold partialSum; rfl

lemma isBridge_iff {W : DirectedWalk} {n : ℕ} {s : Fin n → W.jumpRange} :
    IsBridge s ↔ partialSum s (Fin.last n) = 0 := by
  unfold IsBridge; rfl

lemma exceedsHeight_iff {W : DirectedWalk} {n : ℕ} {h : ℝ} {s : Fin n → W.jumpRange} :
    ExceedsHeight h s ↔ ∃ k : Fin (n + 1), h < (partialSum s k : ℝ) := by
  unfold ExceedsHeight; rfl

lemma staysBelowHeight_iff {W : DirectedWalk} {n : ℕ} {h : ℝ} {s : Fin n → W.jumpRange} :
    StaysBelowHeight h s ↔ ∀ k : Fin (n + 1), (partialSum s k : ℝ) ≤ h := by
  unfold StaysBelowHeight; rfl

lemma DirectedWalk.unboundedBridgeCount_def (W : DirectedWalk) (n : ℕ) :
    W.unboundedBridgeCount n =
      ∑ s : Fin n → W.jumpRange,
        @ite _ (IsBridge s) (Classical.propDecidable _) (W.walkWeight s) 0 := by
  unfold DirectedWalk.unboundedBridgeCount; rfl

lemma DirectedWalk.boundedWalkWeight_def (W : DirectedWalk) (h : ℝ) (n : ℕ) (m : ℤ) :
    W.boundedWalkWeight h n m =
      ∑ s : Fin n → W.jumpRange,
        @ite _ (StaysBelowHeight h s ∧ partialSum s (Fin.last n) = m)
          (Classical.propDecidable _) (W.walkWeight s) 0 := by
  unfold DirectedWalk.boundedWalkWeight; rfl

lemma DirectedWalk.bridgeExceedingCount_def (W : DirectedWalk) (h : ℝ) (n : ℕ) :
    W.bridgeExceedingCount h n =
      ∑ s : Fin n → W.jumpRange,
        @ite _ (IsBridge s ∧ ExceedsHeight h s) (Classical.propDecidable _) (W.walkWeight s) 0 := by
  unfold DirectedWalk.bridgeExceedingCount; rfl

lemma DirectedWalk.bridgeExceedanceProb_def (W : DirectedWalk) (h : ℝ) (n : ℕ) :
    W.bridgeExceedanceProb h n =
      (W.bridgeExceedingCount h n : ℝ) / (W.unboundedBridgeCount n : ℝ) := by
  unfold DirectedWalk.bridgeExceedanceProb; rfl

lemma DirectedWalk.bridgeExceedingGF_def (W : DirectedWalk) (h : ℝ) (z : ℂ) :
    W.bridgeExceedingGF h z = ∑' n : ℕ, (W.bridgeExceedingCount h n : ℂ) * z ^ n := by
  unfold DirectedWalk.bridgeExceedingGF; rfl

lemma DirectedWalk.bridgeExceedingGFBar_def (W : DirectedWalk) (h : ℝ) (z : ℂ) :
    W.bridgeExceedingGFBar h z = ∑' n : ℕ, (W.bridgeExceedingCount h (n + 1) : ℂ) * z ^ n := by
  unfold DirectedWalk.bridgeExceedingGFBar; rfl

lemma DirectedWalk.unboundedBridgeGF_def (W : DirectedWalk) (z : ℂ) :
    W.unboundedBridgeGF z = ∑' n : ℕ, (W.unboundedBridgeCount n : ℂ) * z ^ n := by
  unfold DirectedWalk.unboundedBridgeGF; rfl

lemma DirectedWalk.evalP_ofReal (W : DirectedWalk) (u : ℝ) :
    W.evalP (u : ℂ) = (W.evalPReal u : ℂ) := by
  simp [W.evalP_def, W.evalPReal_def]

lemma DirectedWalk.derivP_ofReal (W : DirectedWalk) (u : ℝ) :
    W.derivP (u : ℂ) = (W.derivPReal u : ℂ) := by
  simp [derivP, derivPReal]

lemma DirectedWalk.deriv2P_ofReal (W : DirectedWalk) (u : ℝ) :
    W.deriv2P (u : ℂ) = (W.deriv2PReal u : ℂ) := by
  simp [deriv2P, deriv2PReal]

/-- `evalP` has derivative `derivP` at every nonzero complex point `u`. -/
theorem DirectedWalk.hasDerivAt_evalP (W : DirectedWalk) {u : ℂ} (hu : u ≠ 0) :
    HasDerivAt W.evalP (W.derivP u) u := by
  have hterm : ∀ j ∈ W.jumpRange,
      HasDerivAt (fun w : ℂ => (W.weight j : ℂ) * w ^ j)
        ((W.weight j : ℂ) * (j : ℂ) * u ^ (j - 1)) u := by
    intro j _
    simpa [mul_assoc] using (hasDerivAt_zpow j u (Or.inl hu)).const_mul (W.weight j : ℂ)
  rw [derivP]
  convert HasDerivAt.sum hterm using 1
  ext w
  simp [evalP]

/-- `derivP` has derivative `deriv2P` at every nonzero complex point `u`. -/
theorem DirectedWalk.hasDerivAt_derivP (W : DirectedWalk) {u : ℂ} (hu : u ≠ 0) :
    HasDerivAt W.derivP (W.deriv2P u) u := by
  have hterm : ∀ j ∈ W.jumpRange,
      HasDerivAt (fun w : ℂ => (W.weight j : ℂ) * (j : ℂ) * w ^ (j - 1))
        ((W.weight j : ℂ) * (j : ℂ) * ((j : ℂ) - 1) * u ^ (j - 2)) u := by
    intro j _
    have hz := hasDerivAt_zpow (j - 1) u (Or.inl hu)
    have hcast : ((j - 1 : ℤ) : ℂ) = (j : ℂ) - 1 := by push_cast; ring
    have hexp : (j - 1 : ℤ) - 1 = j - 2 := by omega
    rw [hcast, hexp] at hz
    simpa [mul_assoc] using hz.const_mul ((W.weight j : ℂ) * (j : ℂ))
  rw [deriv2P]
  convert HasDerivAt.sum hterm using 1
  ext w
  simp [derivP]

/-- `evalPReal` has derivative `derivPReal` at every nonzero real point `u`. -/
theorem DirectedWalk.hasDerivAt_evalPReal (W : DirectedWalk) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt W.evalPReal (W.derivPReal u) u := by
  have hterm : ∀ j ∈ W.jumpRange,
      HasDerivAt (fun w : ℝ => (W.weight j : ℝ) * w ^ j)
        ((W.weight j : ℝ) * (j : ℝ) * u ^ (j - 1)) u := by
    intro j _
    simpa [mul_assoc] using (hasDerivAt_zpow j u (Or.inl hu)).const_mul (W.weight j : ℝ)
  rw [derivPReal]
  convert HasDerivAt.sum hterm using 1
  ext w
  simp [evalPReal]

/-- `derivPReal` has derivative `deriv2PReal` at every nonzero real point `u`. -/
theorem DirectedWalk.hasDerivAt_derivPReal (W : DirectedWalk) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt W.derivPReal (W.deriv2PReal u) u := by
  have hterm : ∀ j ∈ W.jumpRange,
      HasDerivAt (fun w : ℝ => (W.weight j : ℝ) * (j : ℝ) * w ^ (j - 1))
        ((W.weight j : ℝ) * (j : ℝ) * ((j : ℝ) - 1) * u ^ (j - 2)) u := by
    intro j _
    have hz := hasDerivAt_zpow (j - 1) u (Or.inl hu)
    have hcast : ((j - 1 : ℤ) : ℝ) = (j : ℝ) - 1 := by push_cast; ring
    have hexp : (j - 1 : ℤ) - 1 = j - 2 := by omega
    rw [hcast, hexp] at hz
    simpa [mul_assoc] using hz.const_mul ((W.weight j : ℝ) * (j : ℝ))
  rw [deriv2PReal]
  convert HasDerivAt.sum hterm using 1
  ext w
  simp [derivPReal]

/-- Evaluating the shifted polynomial `Π(u) = u^c P(u)` at any `u ≠ 0` agrees with
`u^c * P(u)`. -/
theorem DirectedWalk.shiftedPoly_eval_eq (W : DirectedWalk) {u : ℂ} (hu : u ≠ 0) :
    (W.shiftedPoly.map (algebraMap ℚ ℂ)).eval u = u ^ W.c * W.evalP u := by
  rw [shiftedPoly, evalP, Polynomial.map_sum]
  change (Polynomial.evalRingHom u) (∑ x ∈ Finset.range (W.c + W.d + 1), _) = _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Finset.mul_sum, eq_ratCast]
  refine Finset.sum_bij (fun k _ => (k : ℤ) - W.c) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [DirectedWalk.mem_jumpRange_iff]
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro j hj
    rw [DirectedWalk.mem_jumpRange_iff] at hj
    refine ⟨(j + W.c).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  · intro k _
    have hpow : (u : ℂ) ^ k = u ^ W.c * u ^ ((k : ℤ) - W.c) := by
      rw [← zpow_natCast u k, ← zpow_natCast u W.c, ← zpow_add₀ hu]
      congr 1
      omega
    rw [hpow]
    ring

/-- Evaluating `K(z, u)` at `u ≠ 0` equals `u^c * (1 - z * P(u))`. -/
theorem DirectedWalk.kernelPoly_eval_eq (W : DirectedWalk) (z : ℂ) {u : ℂ} (hu : u ≠ 0) :
    (W.kernelPoly z).eval u = u ^ W.c * (1 - z * W.evalP u) := by
  simp only [kernelPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, W.shiftedPoly_eval_eq hu]
  ring

/-- The fundamental period is always strictly positive because `c + d > 0` and `d ∈ S`. -/
theorem DirectedWalk.fundamentalPeriod_pos (W : DirectedWalk) : 0 < W.fundamentalPeriod := by
  unfold fundamentalPeriod
  by_contra h
  have h0 : W.jumpSet.gcd (fun j => (j + W.c).natAbs) = 0 := Nat.eq_zero_of_not_pos h
  have hdvd := Finset.gcd_dvd (f := fun j : ℤ => (j + W.c).natAbs) W.d_mem_jumpSet
  rw [h0, zero_dvd_iff] at hdvd
  have hcd : (W.d : ℤ) + W.c ≠ 0 := by
    have := W.hc
    have := W.hd
    omega
  exact hcd (Int.natAbs_eq_zero.mp hdvd)

/-- Every walk admits its fundamental period. -/
theorem DirectedWalk.admitsPeriod_fundamentalPeriod (W : DirectedWalk) :
    W.AdmitsPeriod W.fundamentalPeriod := by
  refine ⟨W.fundamentalPeriod_pos, fun j hj => ?_⟩
  have hdvd : W.fundamentalPeriod ∣ (j + W.c).natAbs :=
    Finset.gcd_dvd (f := fun j : ℤ => (j + W.c).natAbs) hj
  exact Int.ofNat_dvd_left.mpr hdvd

/-- A positive integer `p` is a period of `W` iff `p` divides the fundamental period of `W`. -/
theorem DirectedWalk.admitsPeriod_iff_dvd_fundamentalPeriod (W : DirectedWalk) {p : ℕ} :
    W.AdmitsPeriod p ↔ 0 < p ∧ p ∣ W.fundamentalPeriod := by
  constructor
  · rintro ⟨hp, hdvd⟩
    refine ⟨hp, Finset.dvd_gcd fun j hj => ?_⟩
    exact Int.ofNat_dvd_left.mp (hdvd j hj)
  · rintro ⟨hp, hdvd⟩
    refine ⟨hp, fun j hj => ?_⟩
    have h1 := W.admitsPeriod_fundamentalPeriod.2 j hj
    exact dvd_trans (Int.ofNat_dvd.mpr hdvd) h1

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-- `W` admits period `p > 0` iff `Π(u) = H(u^p)` for some polynomial `H ∈ ℚ[u]`
(`eq:dPu`, `rhbridge.tex:1631`). -/
theorem DirectedWalk.admitsPeriod_iff_exists_comp_X_pow (W : DirectedWalk) {p : ℕ} (hp : 0 < p) :
    W.AdmitsPeriod p ↔ ∃ H : Polynomial ℚ, W.shiftedPoly = H.comp (Polynomial.X ^ p) := by
  constructor
  · intro hper
    refine ⟨∑ m ∈ Finset.range (W.c + W.d + 1),
      Polynomial.C (W.weight ((m * p : ℕ) - (W.c : ℤ))) * Polynomial.X ^ m, ?_⟩
    ext n
    rw [shiftedPoly, Polynomial.sum_comp, coeff_finset_sum, coeff_finset_sum]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← pow_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hn : n < W.c + W.d + 1
    · rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte, mul_one]
        by_cases hdiv : p ∣ n
        · rcases hdiv with ⟨m, rfl⟩
          have hm : m < W.c + W.d + 1 := by
            have : m ≤ p * m := Nat.le_mul_of_pos_left m hp
            omega
          rw [Finset.sum_eq_single m]
          · simp [mul_comm p m]
          · intro b _ hb
            have hne : p * m ≠ p * b := fun h => hb (Nat.eq_of_mul_eq_mul_left hp h).symm
            simp [hne]
          · intro hmem
            exact absurd (Finset.mem_range.mpr hm) hmem
        · have hzero : W.weight ((n : ℤ) - W.c) = 0 := by
            by_contra hne
            have hpos : 0 < W.weight ((n : ℤ) - W.c) :=
              lt_of_le_of_ne (W.weight_nonneg _) (Ne.symm hne)
            have hmem : ((n : ℤ) - W.c) ∈ W.jumpSet := W.mem_jumpSet_iff.mpr hpos
            have hdvd := hper.2 _ hmem
            have hsub : ((n : ℤ) - W.c) + W.c = (n : ℤ) := by ring
            rw [hsub] at hdvd
            exact hdiv (Int.ofNat_dvd.mp hdvd)
          rw [hzero]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : n ≠ p * k := fun h => hdiv ⟨k, h⟩
          simp [hne]
      · intro k _ hkn
        simp [Ne.symm hkn]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hn) hmem
    · have hleft : (∑ k ∈ Finset.range (W.c + W.d + 1),
          W.weight ((k : ℤ) - W.c) * if n = k then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hne : n ≠ k := by omega
        simp [hne]
      rw [hleft]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hEq : n = p * k
      · subst hEq
        have hgt : (W.d : ℤ) < (k : ℤ) * (p : ℤ) - W.c := by
          have hmul : (k : ℤ) * (p : ℤ) = ((p * k : ℕ) : ℤ) := by push_cast; ring
          omega
        simp [W.weight_eq_zero_of_gt _ hgt]
      · simp [hEq]
  · rintro ⟨H, hH⟩
    refine ⟨hp, fun j hj => ?_⟩
    have hpos : 0 < W.weight j := W.mem_jumpSet_iff.mp hj
    have hrange := W.mem_jumpRange_iff.mp (Finset.mem_of_mem_filter j hj)
    set n : ℕ := (j + W.c).toNat
    have hn_eq : (n : ℤ) = j + W.c := by omega
    have hn_lt : n < W.c + W.d + 1 := by omega
    have hcoeff_left : W.shiftedPoly.coeff n = W.weight j := by
      rw [shiftedPoly, coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single n]
      · simp [show (n : ℤ) - W.c = j by omega]
      · intro k _ hkn
        simp [Ne.symm hkn]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hn_lt) hmem
    have hcoeff_ne : (H.comp (Polynomial.X ^ p)).coeff n ≠ 0 := by
      rw [← hH, hcoeff_left]
      exact ne_of_gt hpos
    have hdvd_nat : p ∣ n := by
      by_contra hndvd
      apply hcoeff_ne
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, coeff_finset_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
      have hne : n ≠ p * k := fun h => hndvd ⟨k, h⟩
      simp [hne]
    rw [← hn_eq]
    exact Int.ofNat_dvd.mpr hdvd_nat

/-- Second-order upper exponent `r̃` (Definition 3, `def:secorder`, `rhbridge.tex:1109–1118`). -/
def DirectedWalk.secOrderRTilde (W : DirectedWalk) : ℤ :=
  (W.jumpSet.erase (W.d : ℤ)).max' (by
    refine ⟨-(W.c : ℤ), Finset.mem_erase.mpr ⟨?_, W.neg_c_mem_jumpSet⟩⟩
    have := W.hc
    have := W.hd
    omega)

/-- Second-order lower exponent `s̃` (Definition 3, `def:secorder`, `rhbridge.tex:1109–1118`). -/
def DirectedWalk.secOrderSTilde (W : DirectedWalk) : ℤ :=
  (W.jumpSet.erase (-(W.c : ℤ))).min' (by
    refine ⟨(W.d : ℤ), Finset.mem_erase.mpr ⟨?_, W.d_mem_jumpSet⟩⟩
    have := W.hc
    have := W.hd
    omega)

/-- Nonnegative upper second-order exponent `r = max(r̃, 0)` (Definition 3). -/
def DirectedWalk.secOrderR (W : DirectedWalk) : ℤ := max W.secOrderRTilde 0

/-- Nonnegative lower second-order exponent `s = max(-s̃, 0)` (Definition 3). -/
def DirectedWalk.secOrderS (W : DirectedWalk) : ℤ := max (-W.secOrderSTilde) 0

@[simp]
lemma partialSum_zero {W : DirectedWalk} {n : ℕ} (s : Fin n → W.jumpRange) :
    partialSum s 0 = 0 := by
  simp [partialSum]

lemma partialSum_last {W : DirectedWalk} {n : ℕ} (s : Fin n → W.jumpRange) :
    partialSum s (Fin.last n) = ∑ i : Fin n, (s i).1 := by
  simp [partialSum, Fin.is_lt]

lemma DirectedWalk.walkWeight_nonneg (W : DirectedWalk) {n : ℕ} (s : Fin n → W.jumpRange) :
    0 ≤ W.walkWeight s :=
  Finset.prod_nonneg fun i _ => W.weight_nonneg (s i).1

lemma DirectedWalk.bridgeExceedingCount_nonneg (W : DirectedWalk) (h : ℝ) (n : ℕ) :
    0 ≤ W.bridgeExceedingCount h n := by
  classical
  unfold bridgeExceedingCount
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs
  · exact W.walkWeight_nonneg s
  · exact le_rfl

lemma DirectedWalk.unboundedBridgeCount_nonneg (W : DirectedWalk) (n : ℕ) :
    0 ≤ W.unboundedBridgeCount n := by
  classical
  unfold unboundedBridgeCount
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs
  · exact W.walkWeight_nonneg s
  · exact le_rfl

lemma DirectedWalk.bridgeExceedingCount_le_unbounded (W : DirectedWalk) (h : ℝ) (n : ℕ) :
    W.bridgeExceedingCount h n ≤ W.unboundedBridgeCount n := by
  classical
  unfold bridgeExceedingCount unboundedBridgeCount
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact W.walkWeight_nonneg s
  · exact le_rfl

lemma DirectedWalk.bridgeExceedingCount_zero (W : DirectedWalk) {h : ℝ} (hh : 0 ≤ h) :
    W.bridgeExceedingCount h 0 = 0 := by
  classical
  unfold bridgeExceedingCount
  refine Finset.sum_eq_zero fun s _ => ?_
  have hnot : ¬ ExceedsHeight h s := by
    rintro ⟨k, hk⟩
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    simp only [partialSum_zero, Int.cast_zero] at hk
    linarith
  simp [hnot]

/-! ### Canonical concrete walk witnesses and non-vacuity theorems -/

/-- Unweighted Motzkin walk `P(u) = u + 1 + u^{-1}` (`c = 1, d = 1`, aperiodic, reduced). -/
def motzkinWalk : DirectedWalk where
  c := 1
  d := 1
  hc := by omega
  hd := by omega
  weight j := if j = -1 ∨ j = 0 ∨ j = 1 then 1 else 0
  weight_nonneg j := by split_ifs <;> norm_num
  weight_eq_zero_of_lt j hj := by
    have : ¬ (j = -1 ∨ j = 0 ∨ j = 1) := by omega
    simp [this]
  weight_eq_zero_of_gt j hj := by
    have : ¬ (j = -1 ∨ j = 0 ∨ j = 1) := by omega
    simp [this]
  weight_neg_c_pos := by norm_num
  weight_d_pos := by norm_num

/-- Normalized zero-drift Motzkin walk `P(u) = (1/3)(u + 1 + u^{-1})` (`P(1) = 1, P'(1) = 0`). -/
def probMotzkinWalk : DirectedWalk where
  c := 1
  d := 1
  hc := by omega
  hd := by omega
  weight j := if j = -1 ∨ j = 0 ∨ j = 1 then (1 : ℚ) / 3 else 0
  weight_nonneg j := by split_ifs <;> norm_num
  weight_eq_zero_of_lt j hj := by
    have : ¬ (j = -1 ∨ j = 0 ∨ j = 1) := by omega
    simp [this]
  weight_eq_zero_of_gt j hj := by
    have : ¬ (j = -1 ∨ j = 0 ∨ j = 1) := by omega
    simp [this]
  weight_neg_c_pos := by norm_num
  weight_d_pos := by norm_num

/-- Unweighted Dyck walk `P(u) = u + u^{-1}` (`c = 1, d = 1`, fundamental period `2`, reduced). -/
def dyckWalk : DirectedWalk where
  c := 1
  d := 1
  hc := by omega
  hd := by omega
  weight j := if j = -1 ∨ j = 1 then 1 else 0
  weight_nonneg j := by split_ifs <;> norm_num
  weight_eq_zero_of_lt j hj := by
    have : ¬ (j = -1 ∨ j = 1) := by omega
    simp [this]
  weight_eq_zero_of_gt j hj := by
    have : ¬ (j = -1 ∨ j = 1) := by omega
    simp [this]
  weight_neg_c_pos := by norm_num
  weight_d_pos := by norm_num

/-- Aperiodic reduced walk `P(u) = u^3 + 6 u^2 + u + 1 + u^{-1}` exhibiting a real branch point
`ζ = 1/P(v) ∈ (0, ρ)` strictly inside the punctured disk `0 < |z| < ρ`. -/
def branchPointWalk : DirectedWalk where
  c := 1
  d := 3
  hc := by omega
  hd := by omega
  weight j := if j = 2 then 6 else if j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 3 then 1 else 0
  weight_nonneg j := by split_ifs <;> norm_num
  weight_eq_zero_of_lt j hj := by
    have h1 : j ≠ 2 := by omega
    have h2 : ¬ (j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 3) := by omega
    simp [h1, h2]
  weight_eq_zero_of_gt j hj := by
    have h1 : j ≠ 2 := by omega
    have h2 : ¬ (j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 3) := by omega
    simp [h1, h2]
  weight_neg_c_pos := by norm_num
  weight_d_pos := by norm_num

/-- Example 1 (`ex:negcoef`, `rhbridge.tex:822–834`; also referenced by Example 3, `ex:Hj`,
`rhbridge.tex:1421–1443`): `P(u) = (17/24) u + (1/6) u^{-2} + (1/8) u^{-3}`. -/
def exampleNegCoeffWalk : DirectedWalk where
  c := 3
  d := 1
  hc := by omega
  hd := by omega
  weight j := if j = 1 then 17 / 24 else if j = -2 then 1 / 6 else if j = -3 then 1 / 8 else 0
  weight_nonneg j := by split_ifs <;> norm_num
  weight_eq_zero_of_lt j hj := by
    have h1 : j ≠ 1 := by omega
    have h2 : j ≠ -2 := by omega
    have h3 : j ≠ -3 := by omega
    simp [h1, h2, h3]
  weight_eq_zero_of_gt j hj := by
    have h1 : j ≠ 1 := by omega
    have h2 : j ≠ -2 := by omega
    have h3 : j ≠ -3 := by omega
    simp [h1, h2, h3]
  weight_neg_c_pos := by norm_num
  weight_d_pos := by norm_num

/-- Example 4 (`ex:nored`, `rhbridge.tex:1640–1646`): `P(u) = u^9 + u^3 + u^{-3}` (period `6`,
not reduced). -/
def exampleNonReducedWalk : DirectedWalk where
  c := 3
  d := 9
  hc := by omega
  hd := by omega
  weight j := if j = -3 ∨ j = 3 ∨ j = 9 then 1 else 0
  weight_nonneg j := by split_ifs <;> norm_num
  weight_eq_zero_of_lt j hj := by
    have : ¬ (j = -3 ∨ j = 3 ∨ j = 9) := by omega
    simp [this]
  weight_eq_zero_of_gt j hj := by
    have : ¬ (j = -3 ∨ j = 3 ∨ j = 9) := by omega
    simp [this]
  weight_neg_c_pos := by norm_num
  weight_d_pos := by norm_num

/-! ### Closed-form evaluations and non-vacuity of standing hypotheses -/

lemma motzkinWalk_jumpRange : motzkinWalk.jumpRange = {-1, 0, 1} := by
  decide

lemma motzkinWalk_jumpSet : motzkinWalk.jumpSet = {-1, 0, 1} := by
  ext j
  simp only [DirectedWalk.mem_jumpSet_iff, motzkinWalk, Finset.mem_insert, Finset.mem_singleton]
  split_ifs with h <;> simp_all

lemma motzkinWalk_evalP (u : ℂ) :
    motzkinWalk.evalP u = u⁻¹ + 1 + u := by
  rw [DirectedWalk.evalP, motzkinWalk_jumpRange]
  simp [motzkinWalk]
  ring

lemma motzkinWalk_evalPReal (u : ℝ) :
    motzkinWalk.evalPReal u = u⁻¹ + 1 + u := by
  rw [DirectedWalk.evalPReal, motzkinWalk_jumpRange]
  simp [motzkinWalk]
  ring

lemma motzkinWalk_derivP (u : ℂ) :
    motzkinWalk.derivP u = -(u ^ (-2 : ℤ)) + 1 := by
  rw [DirectedWalk.derivP, motzkinWalk_jumpRange]
  simp [motzkinWalk]

lemma motzkinWalk_deriv2P (u : ℂ) :
    motzkinWalk.deriv2P u = 2 * u ^ (-3 : ℤ) := by
  rw [DirectedWalk.deriv2P, motzkinWalk_jumpRange]
  simp [motzkinWalk]
  norm_num

lemma motzkinWalk_shiftedPoly :
    motzkinWalk.shiftedPoly = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  unfold DirectedWalk.shiftedPoly
  simp [motzkinWalk, Finset.sum_range_succ]

lemma probMotzkinWalk_jumpRange : probMotzkinWalk.jumpRange = {-1, 0, 1} := by
  decide

lemma probMotzkinWalk_jumpSet : probMotzkinWalk.jumpSet = {-1, 0, 1} := by
  ext j
  simp only [DirectedWalk.mem_jumpSet_iff, probMotzkinWalk, Finset.mem_insert, Finset.mem_singleton]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma probMotzkinWalk_isProbabilityWalk : probMotzkinWalk.IsProbabilityWalk := by
  unfold DirectedWalk.IsProbabilityWalk
  rw [probMotzkinWalk_jumpRange]
  norm_num [probMotzkinWalk]

lemma probMotzkinWalk_evalP (u : ℂ) :
    probMotzkinWalk.evalP u = (1 / 3 : ℂ) * (u⁻¹ + 1 + u) := by
  rw [DirectedWalk.evalP, probMotzkinWalk_jumpRange]
  simp [probMotzkinWalk]
  ring

lemma probMotzkinWalk_evalPReal (u : ℝ) :
    probMotzkinWalk.evalPReal u = (1 / 3 : ℝ) * (u⁻¹ + 1 + u) := by
  rw [DirectedWalk.evalPReal, probMotzkinWalk_jumpRange]
  simp [probMotzkinWalk]
  ring

lemma probMotzkinWalk_derivP (u : ℂ) :
    probMotzkinWalk.derivP u = (1 / 3 : ℂ) * (-(u ^ (-2 : ℤ)) + 1) := by
  rw [DirectedWalk.derivP, probMotzkinWalk_jumpRange]
  simp [probMotzkinWalk]
  ring

lemma probMotzkinWalk_deriv2P (u : ℂ) :
    probMotzkinWalk.deriv2P u = (2 / 3 : ℂ) * u ^ (-3 : ℤ) := by
  rw [DirectedWalk.deriv2P, probMotzkinWalk_jumpRange]
  simp [probMotzkinWalk]
  ring

lemma probMotzkinWalk_shiftedPoly :
    probMotzkinWalk.shiftedPoly =
      Polynomial.C (1 / 3 : ℚ) * (1 + Polynomial.X + Polynomial.X ^ 2) := by
  unfold DirectedWalk.shiftedPoly
  simp [probMotzkinWalk, Finset.sum_range_succ]
  ring

lemma dyckWalk_jumpRange : dyckWalk.jumpRange = {-1, 0, 1} := by
  decide

lemma dyckWalk_jumpSet : dyckWalk.jumpSet = {-1, 1} := by
  ext j
  simp only [DirectedWalk.mem_jumpSet_iff, dyckWalk, Finset.mem_insert, Finset.mem_singleton]
  split_ifs with h <;> simp_all

lemma dyckWalk_evalP (u : ℂ) : dyckWalk.evalP u = u⁻¹ + u := by
  rw [DirectedWalk.evalP, dyckWalk_jumpRange]
  simp [dyckWalk]

lemma dyckWalk_evalPReal (u : ℝ) : dyckWalk.evalPReal u = u⁻¹ + u := by
  rw [DirectedWalk.evalPReal, dyckWalk_jumpRange]
  simp [dyckWalk]

lemma dyckWalk_derivP (u : ℂ) : dyckWalk.derivP u = -(u ^ (-2 : ℤ)) + 1 := by
  rw [DirectedWalk.derivP, dyckWalk_jumpRange]
  simp [dyckWalk]

lemma dyckWalk_deriv2P (u : ℂ) : dyckWalk.deriv2P u = 2 * u ^ (-3 : ℤ) := by
  rw [DirectedWalk.deriv2P, dyckWalk_jumpRange]
  simp [dyckWalk]
  norm_num

lemma dyckWalk_shiftedPoly : dyckWalk.shiftedPoly = 1 + Polynomial.X ^ 2 := by
  unfold DirectedWalk.shiftedPoly
  simp [dyckWalk, Finset.sum_range_succ]

lemma branchPointWalk_jumpRange : branchPointWalk.jumpRange = {-1, 0, 1, 2, 3} := by
  decide

lemma branchPointWalk_jumpSet : branchPointWalk.jumpSet = {-1, 0, 1, 2, 3} := by
  ext j
  simp only [DirectedWalk.mem_jumpSet_iff, branchPointWalk, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs with h1 h2 <;> simp_all

lemma branchPointWalk_evalP (u : ℂ) :
    branchPointWalk.evalP u = u⁻¹ + 1 + u + 6 * u ^ 2 + u ^ 3 := by
  rw [DirectedWalk.evalP, branchPointWalk_jumpRange]
  simp [branchPointWalk]
  ring

lemma branchPointWalk_evalPReal (u : ℝ) :
    branchPointWalk.evalPReal u = u⁻¹ + 1 + u + 6 * u ^ 2 + u ^ 3 := by
  rw [DirectedWalk.evalPReal, branchPointWalk_jumpRange]
  simp [branchPointWalk]
  ring

lemma branchPointWalk_derivP (u : ℂ) :
    branchPointWalk.derivP u = -(u ^ (-2 : ℤ)) + 1 + 12 * u + 3 * u ^ 2 := by
  rw [DirectedWalk.derivP, branchPointWalk_jumpRange]
  simp [branchPointWalk]
  ring

lemma branchPointWalk_deriv2P (u : ℂ) :
    branchPointWalk.deriv2P u = 2 * u ^ (-3 : ℤ) + 12 + 6 * u := by
  rw [DirectedWalk.deriv2P, branchPointWalk_jumpRange]
  simp [branchPointWalk]
  ring

lemma DirectedWalk.secOrderRTilde_def (W : DirectedWalk) :
    W.secOrderRTilde = (W.jumpSet.erase (W.d : ℤ)).max' (by
      refine ⟨-(W.c : ℤ), Finset.mem_erase.mpr ⟨?_, W.neg_c_mem_jumpSet⟩⟩
      have := W.hc; have := W.hd; omega) := by
  unfold DirectedWalk.secOrderRTilde; rfl

lemma DirectedWalk.secOrderSTilde_def (W : DirectedWalk) :
    W.secOrderSTilde = (W.jumpSet.erase (-(W.c : ℤ))).min' (by
      refine ⟨(W.d : ℤ), Finset.mem_erase.mpr ⟨?_, W.d_mem_jumpSet⟩⟩
      have := W.hc; have := W.hd; omega) := by
  unfold DirectedWalk.secOrderSTilde; rfl

lemma DirectedWalk.secOrderR_def (W : DirectedWalk) :
    W.secOrderR = max W.secOrderRTilde 0 := by
  unfold DirectedWalk.secOrderR; rfl

lemma DirectedWalk.secOrderS_def (W : DirectedWalk) :
    W.secOrderS = max (-W.secOrderSTilde) 0 := by
  unfold DirectedWalk.secOrderS; rfl

lemma motzkinWalk_derivPReal (u : ℝ) :
    motzkinWalk.derivPReal u = -(u ^ (-2 : ℤ)) + 1 := by
  have h := motzkinWalk_derivP (u : ℂ)
  rw [DirectedWalk.derivP_ofReal] at h
  exact_mod_cast h

lemma probMotzkinWalk_derivPReal (u : ℝ) :
    probMotzkinWalk.derivPReal u = (1 / 3 : ℝ) * (-(u ^ (-2 : ℤ)) + 1) := by
  rw [DirectedWalk.derivPReal, probMotzkinWalk_jumpRange]
  simp [probMotzkinWalk]
  ring

lemma dyckWalk_derivPReal (u : ℝ) :
    dyckWalk.derivPReal u = -(u ^ (-2 : ℤ)) + 1 := by
  have h := dyckWalk_derivP (u : ℂ)
  rw [DirectedWalk.derivP_ofReal] at h
  exact_mod_cast h

lemma branchPointWalk_derivPReal (u : ℝ) :
    branchPointWalk.derivPReal u = -(u ^ (-2 : ℤ)) + 1 + 12 * u + 3 * u ^ 2 := by
  have h := branchPointWalk_derivP (u : ℂ)
  rw [DirectedWalk.derivP_ofReal] at h
  exact_mod_cast h

lemma motzkinWalk_c : motzkinWalk.c = 1 := by unfold motzkinWalk; rfl
lemma motzkinWalk_d : motzkinWalk.d = 1 := by unfold motzkinWalk; rfl
lemma motzkinWalk_weight (j : ℤ) :
    motzkinWalk.weight j = if j = -1 ∨ j = 0 ∨ j = 1 then 1 else 0 := by
  unfold motzkinWalk; rfl

lemma probMotzkinWalk_c : probMotzkinWalk.c = 1 := by unfold probMotzkinWalk; rfl
lemma probMotzkinWalk_d : probMotzkinWalk.d = 1 := by unfold probMotzkinWalk; rfl
lemma probMotzkinWalk_weight (j : ℤ) :
    probMotzkinWalk.weight j = if j = -1 ∨ j = 0 ∨ j = 1 then (1 : ℚ) / 3 else 0 := by
  unfold probMotzkinWalk; rfl

lemma dyckWalk_c : dyckWalk.c = 1 := by unfold dyckWalk; rfl
lemma dyckWalk_d : dyckWalk.d = 1 := by unfold dyckWalk; rfl
lemma dyckWalk_weight (j : ℤ) :
    dyckWalk.weight j = if j = -1 ∨ j = 1 then 1 else 0 := by
  unfold dyckWalk; rfl

lemma branchPointWalk_c : branchPointWalk.c = 1 := by unfold branchPointWalk; rfl
lemma branchPointWalk_d : branchPointWalk.d = 3 := by unfold branchPointWalk; rfl
lemma branchPointWalk_weight (j : ℤ) :
    branchPointWalk.weight j =
      if j = 2 then 6 else if j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 3 then 1 else 0 := by
  unfold branchPointWalk; rfl

lemma exampleNegCoeffWalk_c : exampleNegCoeffWalk.c = 3 := by unfold exampleNegCoeffWalk; rfl
lemma exampleNegCoeffWalk_d : exampleNegCoeffWalk.d = 1 := by unfold exampleNegCoeffWalk; rfl
lemma exampleNegCoeffWalk_jumpRange : exampleNegCoeffWalk.jumpRange = {-3, -2, -1, 0, 1} := by
  decide
lemma exampleNegCoeffWalk_evalPReal (u : ℝ) :
    exampleNegCoeffWalk.evalPReal u =
      (17 / 24 : ℝ) * u + (1 / 6 : ℝ) * u ^ (-2 : ℤ) + (1 / 8 : ℝ) * u ^ (-3 : ℤ) := by
  rw [DirectedWalk.evalPReal, exampleNegCoeffWalk_jumpRange]
  simp [exampleNegCoeffWalk]
  ring
lemma exampleNegCoeffWalk_derivPReal (u : ℝ) :
    exampleNegCoeffWalk.derivPReal u =
      (17 / 24 : ℝ) - (1 / 3 : ℝ) * u ^ (-3 : ℤ) - (3 / 8 : ℝ) * u ^ (-4 : ℤ) := by
  rw [DirectedWalk.derivPReal, exampleNegCoeffWalk_jumpRange]
  simp [exampleNegCoeffWalk]
  ring

lemma exampleNonReducedWalk_c : exampleNonReducedWalk.c = 3 := by
  unfold exampleNonReducedWalk; rfl
lemma exampleNonReducedWalk_d : exampleNonReducedWalk.d = 9 := by
  unfold exampleNonReducedWalk; rfl
lemma exampleNonReducedWalk_jumpSet : exampleNonReducedWalk.jumpSet = {-3, 3, 9} := by
  ext j
  simp only [DirectedWalk.mem_jumpSet_iff, exampleNonReducedWalk, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs with h <;> simp_all

lemma branchPointWalk_shiftedPoly :
    branchPointWalk.shiftedPoly =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 := by
  unfold DirectedWalk.shiftedPoly
  simp [branchPointWalk, Finset.sum_range_succ]

private lemma squarefree_of_isCoprime_derivative {p : Polynomial ℂ}
    (h : IsCoprime p (Polynomial.derivative p)) : Squarefree p := by
  intro q hq
  rcases hq with ⟨r, hr⟩
  have hq_dvd_p : q ∣ p := ⟨q * r, by rw [hr]; ring⟩
  have hq_dvd_dp : q ∣ Polynomial.derivative p := by
    rw [hr]
    simp only [Polynomial.derivative_mul]
    refine ⟨q * Polynomial.derivative r + 2 * Polynomial.derivative q * r, ?_⟩
    ring
  rcases h with ⟨a, b, hab⟩
  have hq_dvd_one : q ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hq_dvd_p a) (dvd_mul_of_dvd_right hq_dvd_dp b)
  exact isUnit_of_dvd_one hq_dvd_one

private lemma isCoprime_of_bezout_nat {p : Polynomial ℂ} (d : ℕ) (hd : (d : ℂ) ≠ 0)
    (a b : Polynomial ℂ) (hab : a * p + b * Polynomial.derivative p = (d : Polynomial ℂ)) :
    IsCoprime p (Polynomial.derivative p) := by
  refine ⟨Polynomial.C (d : ℂ)⁻¹ * a, Polynomial.C (d : ℂ)⁻¹ * b, ?_⟩
  have h1 : Polynomial.C (d : ℂ)⁻¹ * (a * p + b * Polynomial.derivative p) =
      Polynomial.C (d : ℂ)⁻¹ * Polynomial.C (d : ℂ) := by
    rw [hab, map_natCast]
  rw [← Polynomial.C_mul, inv_mul_cancel₀ hd, map_one] at h1
  linear_combination h1

/-- Public non-vacuity theorem: the aperiodic reduced Motzkin walk `P(u) = u + 1 + u^{-1}`
jointly satisfies Definition 1, Assumption 1 (both simple critical points and squarefree
shifted polynomial over `ℂ`), aperiodicity (`p = 1`), and reducedness. -/
theorem motzkinWalk_standing_hypotheses :
    motzkinWalk.SatisfiesAssumption1 ∧ motzkinWalk.IsAperiodic ∧ motzkinWalk.IsReduced := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro u hu _
    rw [motzkinWalk_deriv2P]
    exact mul_ne_zero (by norm_num) (zpow_ne_zero _ hu)
  · apply squarefree_of_isCoprime_derivative
    rw [motzkinWalk_shiftedPoly]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow]
    refine isCoprime_of_bezout_nat 3 (by norm_num) 4 (-2 * Polynomial.X - 1) ?_
    simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
      Polynomial.derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_add,
      map_ofNat]
    ring
  · unfold DirectedWalk.IsAperiodic DirectedWalk.fundamentalPeriod
    rw [motzkinWalk_jumpSet]
    decide
  · unfold DirectedWalk.IsReduced
    rw [motzkinWalk_jumpSet]
    decide

/-- Public non-vacuity theorem: the normalized Motzkin walk `P(u) = (1/3)(u + 1 + u^{-1})`
jointly satisfies Definition 1, Assumption 1, aperiodicity, reducedness, and `P(1) = 1`. -/
theorem probMotzkinWalk_standing_hypotheses :
    probMotzkinWalk.SatisfiesAssumption1 ∧ probMotzkinWalk.IsAperiodic ∧
      probMotzkinWalk.IsReduced ∧ probMotzkinWalk.IsProbabilityWalk := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, probMotzkinWalk_isProbabilityWalk⟩
  · intro u hu _
    rw [probMotzkinWalk_deriv2P]
    exact mul_ne_zero (by norm_num) (zpow_ne_zero _ hu)
  · apply squarefree_of_isCoprime_derivative
    rw [probMotzkinWalk_shiftedPoly]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_pow, eq_ratCast]
    refine ⟨4, -2 * Polynomial.X - 1, ?_⟩
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
      Polynomial.derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat]
    have hinv : Polynomial.C (3 : ℂ)⁻¹ * Polynomial.C (3 : ℂ) = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ (by norm_num), map_one]
    have hc : Polynomial.C ((1 / 3 : ℚ) : ℂ) = Polynomial.C (3 : ℂ)⁻¹ := by
      congr 1; norm_num
    rw [hc]
    calc
      4 * (Polynomial.C (3 : ℂ)⁻¹ * (1 + Polynomial.X + Polynomial.X ^ 2)) +
          (-2 * Polynomial.X - 1) * (Polynomial.C (3 : ℂ)⁻¹ * (1 + 2 * Polynomial.X * 1))
          = Polynomial.C (3 : ℂ)⁻¹ * 3 := by ring
      _ = Polynomial.C (3 : ℂ)⁻¹ * Polynomial.C (3 : ℂ) := by rw [map_ofNat]
      _ = 1 := hinv
  · unfold DirectedWalk.IsAperiodic DirectedWalk.fundamentalPeriod
    rw [probMotzkinWalk_jumpSet]
    decide
  · unfold DirectedWalk.IsReduced
    rw [probMotzkinWalk_jumpSet]
    decide

/-- Public non-vacuity theorem: the periodic reduced Dyck walk `P(u) = u + u^{-1}` jointly
satisfies Definition 1, Assumption 1, fundamental period `2`, and reducedness. -/
theorem dyckWalk_standing_hypotheses :
    dyckWalk.SatisfiesAssumption1 ∧ dyckWalk.fundamentalPeriod = 2 ∧ dyckWalk.IsReduced := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro u hu _
    rw [dyckWalk_deriv2P]
    exact mul_ne_zero (by norm_num) (zpow_ne_zero _ hu)
  · apply squarefree_of_isCoprime_derivative
    rw [dyckWalk_shiftedPoly]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
    refine isCoprime_of_bezout_nat 2 (by norm_num) 2 (-Polynomial.X) ?_
    simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_pow,
      Polynomial.derivative_X, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_add,
      map_ofNat]
    ring
  · unfold DirectedWalk.fundamentalPeriod
    rw [dyckWalk_jumpSet]
    decide
  · unfold DirectedWalk.IsReduced
    rw [dyckWalk_jumpSet]
    decide

/-- Public non-vacuity theorem: `branchPointWalk` (`P(u) = u^3 + 6 u^2 + u + 1 + u^{-1}`)
jointly satisfies Definition 1, Assumption 1 (both simple critical points and squarefree
shifted polynomial over `ℂ`), aperiodicity, and reducedness. -/
theorem branchPointWalk_standing_hypotheses :
    branchPointWalk.SatisfiesAssumption1 ∧ branchPointWalk.IsAperiodic ∧
      branchPointWalk.IsReduced := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro u hu h1 h2
    rw [branchPointWalk_derivP] at h1
    rw [branchPointWalk_deriv2P] at h2
    have hpoly1 : 3 * u ^ 4 + 12 * u ^ 3 + u ^ 2 - 1 = 0 := by
      have hmul : u ^ 2 * (-(u ^ (-2 : ℤ)) + 1 + 12 * u + 3 * u ^ 2) = 0 := by
        rw [h1, mul_zero]
      have hz : u ^ 2 * u ^ (-2 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hu]
        simp
      linear_combination hmul + hz
    have hpoly2 : 6 * u ^ 4 + 12 * u ^ 3 + 2 = 0 := by
      have hmul : u ^ 3 * (2 * u ^ (-3 : ℤ) + 12 + 6 * u) = 0 := by
        rw [h2, mul_zero]
      have hz : u ^ 3 * u ^ (-3 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hu]
        simp
      linear_combination hmul - 2 * hz
    have hbez :
        (-324 * u ^ 3 - 390 * u ^ 2 - 204 * u - 1428) * (3 * u ^ 4 + 12 * u ^ 3 + u ^ 2 - 1) +
        (162 * u ^ 3 + 519 * u ^ 2 - 102 * u + 1391) * (6 * u ^ 4 + 12 * u ^ 3 + 2) = 4210 := by
      ring
    rw [hpoly1, hpoly2] at hbez
    norm_num at hbez
  · apply squarefree_of_isCoprime_derivative
    rw [branchPointWalk_shiftedPoly]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_C, eq_ratCast, Rat.cast_ofNat]
    refine isCoprime_of_bezout_nat 1135 (by norm_num)
      (-240 * Polynomial.X ^ 2 - 800 * Polynomial.X + 1116)
      (60 * Polynomial.X ^ 3 + 290 * Polynomial.X ^ 2 - 354 * Polynomial.X + 19) ?_
    have hd6 : Polynomial.derivative (6 : Polynomial ℂ) = 0 := by
      rw [← map_ofNat Polynomial.C 6]
      exact Polynomial.derivative_C
    simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
      Polynomial.derivative_pow, Polynomial.derivative_mul, map_ofNat, hd6,
      zero_mul, zero_add, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  · unfold DirectedWalk.IsAperiodic DirectedWalk.fundamentalPeriod
    rw [branchPointWalk_jumpSet]
    decide
  · unfold DirectedWalk.IsReduced
    rw [branchPointWalk_jumpSet]
    decide

end

end Papers.arxiv_2506_02982
