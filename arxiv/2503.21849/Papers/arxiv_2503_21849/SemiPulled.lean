module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Mallein, Francesco Paparella,
   Emmanuel Schertzer, Zsófia Talyigás, "Selection of the fittest or selection of the luckiest:
   the emergence of Goodhart's law in evolution", arXiv:2503.21849 (v2),
   https://arxiv.org/abs/2503.21849v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2503_21849.Apriori
public import Papers.arxiv_2503_21849.Defs
public import Papers.arxiv_2503_21849.SlopeAndSpeed

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.EReal.Operations

/-!
# Semi-Pulled Traveling Waves: Construction, Existence, and Uniqueness

This module formalizes the semi-pulled regime ($\gamma > \gamma_c(\mu)$, equivalently $v > s$) of
Section S.3 of `arXiv:2503.21849v2` under standard Lean axioms. We construct the explicit
piecewise-linear concave wave profile `semiPulledWave γ μ` as `piProj` of the pointwise minimum
`semiPulledRaw γ μ` of finitely many affine envelopes, establish its concavity, support
`[semiPulledLeftEdge γ μ, 0]`, peak value `γ`, steepness cutoff, repaired integral representation
via `semiPulledSlope`, and subinterval differentiability, prove existence of a traveling wave for
$\gamma \in (\gamma_c(\mu), 1)$, and prove the characterization `prop_sem`.

## Main declarations

- `Papers.arxiv_2503_21849.semiPulledNode`, `Papers.arxiv_2503_21849.semiPulledLine`,
  `Papers.arxiv_2503_21849.semiPulledRaw`, `Papers.arxiv_2503_21849.semiPulledWave`,
  `Papers.arxiv_2503_21849.semiPulledLeftEdge`, `Papers.arxiv_2503_21849.semiPulledSlope`.
- `Papers.arxiv_2503_21849.semiPulledRaw_isConcave`, `semiPulledRaw_eq_neg_of_ge`,
  `semiPulledRaw_eq_line_of_mem_Icc`, `semiPulledRaw_eq_tail_of_le`, `semiPulledRaw_at_peak`,
  `semiPulledRaw_leftEdge_bounds`.
- `Papers.arxiv_2503_21849.semiPulledWave_steepCutoff`, `semiPulledWave_integral_eq`,
  `semiPulledWave_hasDerivAt`, `semiPulledWave_isTravelingWave`.
- `Papers.arxiv_2503_21849.prop_sem`, `prop_sem_integral_eq`, `prop_sem_hasDerivAt`.

## Source correspondence

Corresponds to `luckyArXiv.tex`, Section S.3:
- `\eqref{eq: gint}` (line 1014), `\eqref{eq: slopeSemi}` (line 1029),
  `\eqref{eq: vminussigma}` (line 1037) (Theorem `\ref{x}`, semi-pulled branch, with
  sign-corrected $\int_0^x g'(y)\,\mathrm{d}y = -\int_x^0 g'(y)\,\mathrm{d}y$).
- `\label{prop:sem}` (lines 1212–1265): `prop_sem`.
-/

public section

namespace Papers.arxiv_2503_21849

open MeasureTheory Set

/-! ### 1. Explicit Semi-Pulled Construction -/

/-- Node values at the breakpoints `s - j * v` of the semi-pulled piecewise-linear wave. -/
noncomputable def semiPulledNode (γ μ : ℝ) (j : ℕ) : ℝ :=
  (semiPulledSpeed γ - semiPulledThreshold γ μ) +
    semiPulledSpeed γ * ∑ i ∈ Finset.Ico 1 j, (1 - (i : ℝ) * μ)

/-- Definitional expansion of `semiPulledNode`. -/
theorem semiPulledNode_def : semiPulledNode = fun (γ μ : ℝ) (j : ℕ) ↦
    (semiPulledSpeed γ - semiPulledThreshold γ μ) +
      semiPulledSpeed γ * ∑ i ∈ Finset.Ico 1 j, (1 - (i : ℝ) * μ) := by rfl

/-- Pointwise evaluation of `semiPulledNode`. -/
@[simp] theorem semiPulledNode_apply (γ μ : ℝ) (j : ℕ) :
    semiPulledNode γ μ j = (semiPulledSpeed γ - semiPulledThreshold γ μ) +
      semiPulledSpeed γ * ∑ i ∈ Finset.Ico 1 j, (1 - (i : ℝ) * μ) := by rfl

/-- Affine envelope lines generating the semi-pulled piecewise-linear profile. -/
noncomputable def semiPulledLine (γ μ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  match j with
  | 0 => -x
  | m + 1 => if m < regimeIdxTwo μ + 1 then semiPulledNode γ μ (m + 1) +
      (((m + 1 : ℕ) : ℝ) * μ - 1) * (x - (semiPulledThreshold γ μ -
        ((m + 1 : ℕ) : ℝ) * semiPulledSpeed γ))
    else semiPulledNode γ μ (regimeIdxTwo μ + 2) + (1 + μ) * (x -
      (semiPulledThreshold γ μ - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ))

/-- Definitional expansion of `semiPulledLine`. -/
theorem semiPulledLine_def : semiPulledLine = fun (γ μ : ℝ) (j : ℕ) (x : ℝ) ↦ match j with
    | 0 => -x
    | m + 1 => if m < regimeIdxTwo μ + 1 then semiPulledNode γ μ (m + 1) +
        (((m + 1 : ℕ) : ℝ) * μ - 1) * (x - (semiPulledThreshold γ μ -
          ((m + 1 : ℕ) : ℝ) * semiPulledSpeed γ))
      else semiPulledNode γ μ (regimeIdxTwo μ + 2) + (1 + μ) * (x -
        (semiPulledThreshold γ μ - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ)) := by
  rfl

/-- Pointwise evaluation of `semiPulledLine`. -/
@[simp] theorem semiPulledLine_apply (γ μ : ℝ) (j : ℕ) (x : ℝ) :
    semiPulledLine γ μ j x = match j with
    | 0 => -x
    | m + 1 => if m < regimeIdxTwo μ + 1 then semiPulledNode γ μ (m + 1) +
        (((m + 1 : ℕ) : ℝ) * μ - 1) * (x - (semiPulledThreshold γ μ -
          ((m + 1 : ℕ) : ℝ) * semiPulledSpeed γ))
      else semiPulledNode γ μ (regimeIdxTwo μ + 2) + (1 + μ) * (x -
        (semiPulledThreshold γ μ - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ)) := by
  rfl

/-- Pre-truncation semi-pulled profile as the pointwise minimum of the affine envelopes. -/
noncomputable def semiPulledRaw (γ μ x : ℝ) : ℝ :=
  (Finset.range (regimeIdxTwo μ + 3)).inf' Finset.nonempty_range_add_one
    (fun j ↦ semiPulledLine γ μ j x)

/-- Definitional expansion of `semiPulledRaw`. -/
theorem semiPulledRaw_def : semiPulledRaw = fun (γ μ x : ℝ) ↦
    (Finset.range (regimeIdxTwo μ + 3)).inf' Finset.nonempty_range_add_one
      (fun j ↦ semiPulledLine γ μ j x) := by rfl

/-- Pointwise evaluation of `semiPulledRaw`. -/
@[simp] theorem semiPulledRaw_apply (γ μ x : ℝ) : semiPulledRaw γ μ x =
    (Finset.range (regimeIdxTwo μ + 3)).inf' Finset.nonempty_range_add_one
      (fun j ↦ semiPulledLine γ μ j x) := by rfl

/-- Truncated extended-real semi-pulled traveling wave profile. -/
noncomputable def semiPulledWave (γ μ x : ℝ) : EReal := piProj (semiPulledRaw γ μ x : EReal)

/-- Definitional expansion of `semiPulledWave`. -/
theorem semiPulledWave_def :
    semiPulledWave = fun (γ μ x : ℝ) ↦ piProj (semiPulledRaw γ μ x : EReal) := by rfl

/-- Pointwise evaluation of `semiPulledWave`. -/
@[simp] theorem semiPulledWave_apply (γ μ x : ℝ) :
    semiPulledWave γ μ x = piProj (semiPulledRaw γ μ x : EReal) := by rfl

/-- Left support endpoint of the semi-pulled traveling wave. -/
noncomputable def semiPulledLeftEdge (γ μ : ℝ) : ℝ := sInf {x : ℝ | 0 ≤ semiPulledRaw γ μ x}

/-- Definitional expansion of `semiPulledLeftEdge`. -/
theorem semiPulledLeftEdge_def :
    semiPulledLeftEdge = fun (γ μ : ℝ) ↦ sInf {x : ℝ | 0 ≤ semiPulledRaw γ μ x} := by rfl

/-- Pointwise evaluation of `semiPulledLeftEdge`. -/
@[simp] theorem semiPulledLeftEdge_apply (γ μ : ℝ) :
    semiPulledLeftEdge γ μ = sInf {x : ℝ | 0 ≤ semiPulledRaw γ μ x} := by rfl

/-- Piecewise-constant derivative of the semi-pulled profile on its support. -/
noncomputable def semiPulledSlope (γ μ x : ℝ) : ℝ :=
  if semiPulledThreshold γ μ - semiPulledSpeed γ < x then -1
  else if x ≤ semiPulledThreshold γ μ - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ then
    1 + μ
  else ∑ j ∈ Finset.Icc 1 (regimeIdxTwo μ + 1),
    if x ∈ Ioc (semiPulledThreshold γ μ - ((j + 1 : ℕ) : ℝ) * semiPulledSpeed γ)
        (semiPulledThreshold γ μ - (j : ℝ) * semiPulledSpeed γ) then (j : ℝ) * μ - 1 else 0

/-- Definitional expansion of `semiPulledSlope`. -/
theorem semiPulledSlope_def : semiPulledSlope = fun (γ μ x : ℝ) ↦
    if semiPulledThreshold γ μ - semiPulledSpeed γ < x then -1
    else if x ≤ semiPulledThreshold γ μ -
        ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ then 1 + μ
    else ∑ j ∈ Finset.Icc 1 (regimeIdxTwo μ + 1),
      if x ∈ Ioc (semiPulledThreshold γ μ - ((j + 1 : ℕ) : ℝ) * semiPulledSpeed γ)
          (semiPulledThreshold γ μ - (j : ℝ) * semiPulledSpeed γ) then
        (j : ℝ) * μ - 1
      else 0 := by rfl

/-- Pointwise evaluation of `semiPulledSlope`. -/
@[simp] theorem semiPulledSlope_apply (γ μ x : ℝ) : semiPulledSlope γ μ x =
    if semiPulledThreshold γ μ - semiPulledSpeed γ < x then -1
    else if x ≤ semiPulledThreshold γ μ -
        ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ then 1 + μ
    else ∑ j ∈ Finset.Icc 1 (regimeIdxTwo μ + 1),
      if x ∈ Ioc (semiPulledThreshold γ μ - ((j + 1 : ℕ) : ℝ) * semiPulledSpeed γ)
          (semiPulledThreshold γ μ - (j : ℝ) * semiPulledSpeed γ) then
        (j : ℝ) * μ - 1
      else 0 := by rfl

/-! ### 2. Parameterized Piecewise-Linear Family -/

private noncomputable def spNode (v s μ : ℝ) (j : ℕ) : ℝ :=
  (v - s) + v * ∑ i ∈ Finset.Ico 1 j, (1 - (i : ℝ) * μ)

private noncomputable def spSlope (μ : ℝ) : ℕ → ℝ
  | 0 => -1
  | m + 1 => if m < regimeIdxTwo μ + 1 then ((m + 1 : ℕ) : ℝ) * μ - 1 else 1 + μ

private noncomputable def spLine (v s μ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  match j with
  | 0 => -x
  | m + 1 => if m < regimeIdxTwo μ + 1 then
      spNode v s μ (m + 1) + (((m + 1 : ℕ) : ℝ) * μ - 1) * (x - (s - ((m + 1 : ℕ) : ℝ) * v))
    else spNode v s μ (regimeIdxTwo μ + 2) +
      (1 + μ) * (x - (s - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * v))

private noncomputable def spRaw (v s μ x : ℝ) : ℝ :=
  (Finset.range (regimeIdxTwo μ + 3)).inf' Finset.nonempty_range_add_one
    (fun j ↦ spLine v s μ j x)

private lemma semiPulledLine_eq_spLine (γ μ : ℝ) (j : ℕ) (x : ℝ) :
    semiPulledLine γ μ j x = spLine (semiPulledSpeed γ) (semiPulledThreshold γ μ) μ j x := by
  cases j <;> rfl

private lemma semiPulledRaw_eq_spRaw (γ μ x : ℝ) :
    semiPulledRaw γ μ x = spRaw (semiPulledSpeed γ) (semiPulledThreshold γ μ) μ x := rfl

private lemma spNode_one (v s μ : ℝ) : spNode v s μ 1 = v - s := by simp [spNode]

private lemma spNode_succ {v s μ : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    spNode v s μ (j + 1) = spNode v s μ j + (1 - (j : ℝ) * μ) * v := by
  simp only [spNode, Finset.sum_Ico_succ_top hj]; ring

private lemma spNode_closed (v s μ : ℝ) (k : ℕ) :
    spNode v s μ (k + 1) = ((k + 1 : ℕ) : ℝ) * v / 2 * (2 - (k : ℝ) * μ) - s := by
  induction k with
  | zero => rw [spNode_one]; norm_num
  | succ k ih => rw [spNode_succ (Nat.succ_pos k), ih]; push_cast; ring

private lemma spLine_eq_affine (v s μ : ℝ) (j : ℕ) (x : ℝ) :
    spLine v s μ j x = spLine v s μ j 0 + spSlope μ j * x := by
  cases j with
  | zero => simp [spLine, spSlope]
  | succ m => by_cases hm : m < regimeIdxTwo μ + 1 <;> simp [spLine, spSlope, hm] <;> ring

private lemma spLine_sub_apply {v s μ : ℝ} (j : ℕ) (x y : ℝ) :
    spLine v s μ j x - spLine v s μ j y = spSlope μ j * (x - y) := by
  rw [spLine_eq_affine v s μ j x, spLine_eq_affine v s μ j y]; ring

private lemma spLine_at_break_self (v s μ : ℝ) {j : ℕ} (hj1 : 1 ≤ j)
    (hjK : j ≤ regimeIdxTwo μ + 2) : spLine v s μ j (s - (j : ℝ) * v) = spNode v s μ j := by
  cases j with
  | zero => omega
  | succ m =>
    by_cases hm : m < regimeIdxTwo μ + 1
    · simp only [spLine, hm, ↓reduceIte, sub_self, mul_zero, add_zero]
    · obtain rfl : m = regimeIdxTwo μ + 1 := by omega
      simp only [spLine, lt_self_iff_false, ↓reduceIte, Nat.add_assoc, sub_self, mul_zero,
        add_zero]

private lemma spLine_eq_succ_at_break (v s μ : ℝ) {j : ℕ} (hj : j ≤ regimeIdxTwo μ + 1) :
    spLine v s μ j (s - ((j + 1 : ℕ) : ℝ) * v) =
      spLine v s μ (j + 1) (s - ((j + 1 : ℕ) : ℝ) * v) := by
  rw [spLine_at_break_self v s μ (Nat.succ_pos j) (Nat.succ_le_succ hj)]
  cases j with
  | zero => simp [spLine, spNode_one]
  | succ m =>
    simp only [spLine, (by omega : m < regimeIdxTwo μ + 1), ↓reduceIte,
      spNode_succ (Nat.succ_pos m)]; push_cast; ring

private lemma spSlope_mono {μ : ℝ} (hμ : 0 < μ) {j : ℕ} (hj : j ≤ regimeIdxTwo μ + 1) :
    spSlope μ j ≤ spSlope μ (j + 1) := by
  cases j with
  | zero => simp only [spSlope, Nat.zero_lt_succ, ↓reduceIte]; push_cast; linarith
  | succ m =>
    have hm : m < regimeIdxTwo μ + 1 := by omega
    by_cases hm1 : m + 1 < regimeIdxTwo μ + 1
    · simp only [spSlope, hm, hm1, ↓reduceIte]; push_cast; linarith
    · have hK := (regimeIdxTwo_bounds hμ).1
      simp only [spSlope, hm, (by omega : m + 1 = regimeIdxTwo μ + 1),
        lt_self_iff_false, ↓reduceIte]; push_cast; linarith

private lemma spLine_sub_succ_eq {v s μ : ℝ} (j : ℕ) (hj : j ≤ regimeIdxTwo μ + 1) (x : ℝ) :
    spLine v s μ (j + 1) x - spLine v s μ j x =
      (spSlope μ (j + 1) - spSlope μ j) * (x - (s - ((j + 1 : ℕ) : ℝ) * v)) := by
  have h1 := spLine_sub_apply (v := v) (s := s) (μ := μ) j x (s - ((j + 1 : ℕ) : ℝ) * v)
  have h2 := spLine_sub_apply (v := v) (s := s) (μ := μ) (j + 1) x (s - ((j + 1 : ℕ) : ℝ) * v)
  linarith [spLine_eq_succ_at_break v s μ hj]

private lemma spLine_le_of_le_of_ge {v s μ : ℝ} (hv : 0 < v) (hμ : 0 < μ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ regimeIdxTwo μ + 2)
    {x : ℝ} (hx : s - ((i + 1 : ℕ) : ℝ) * v ≤ x) : spLine v s μ i x ≤ spLine v s μ j x := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | _; · exact le_rfl
    have hle : ((i + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i < m + 1)
    have hxb : s - ((m + 1 : ℕ) : ℝ) * v ≤ x := by linarith [mul_le_mul_of_nonneg_right hle hv.le]
    have hdiff := spLine_sub_succ_eq (v := v) (s := s) (μ := μ) m (by omega) x
    have hmul := mul_nonneg
      (sub_nonneg.2 (spSlope_mono hμ (j := m) (by omega))) (sub_nonneg.2 hxb)
    exact (ih (by omega) (by omega)).trans (by linarith)

private lemma spLine_le_of_ge_of_le {v s μ : ℝ} (hv : 0 < v) (hμ : 0 < μ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ regimeIdxTwo μ + 2)
    {x : ℝ} (hx : x ≤ s - (j : ℝ) * v) : spLine v s μ j x ≤ spLine v s μ i x := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | _; · exact le_rfl
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hdiff := spLine_sub_succ_eq (v := v) (s := s) (μ := μ) m (by omega) x
    have hmul := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.2 (spSlope_mono hμ (j := m) (by omega))) (sub_nonpos.2 (by exact_mod_cast hx))
    exact (by linarith : spLine v s μ (m + 1) x ≤ spLine v s μ m x).trans
      (ih (by omega) (by omega) (by linarith [mul_le_mul_of_nonneg_right hle hv.le]))

private lemma spRaw_eq_neg_of_ge {v s μ : ℝ} (hv : 0 < v) (hμ : 0 < μ)
    {x : ℝ} (hx : s - v ≤ x) : spRaw v s μ x = -x := by
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_range.2 (Nat.succ_pos _))).trans
    (by simp [spLine])) (Finset.le_inf' Finset.nonempty_range_add_one _ fun j hj ↦ ?_)
  simpa [spLine] using spLine_le_of_le_of_ge hv hμ (Nat.zero_le j)
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (by simpa using hx)

private lemma spRaw_eq_line_of_mem_Icc {v s μ : ℝ} (hv : 0 < v) (hμ : 0 < μ)
    {j : ℕ} (hjK : j ≤ regimeIdxTwo μ + 1)
    {x : ℝ} (hx : x ∈ Icc (s - ((j + 1 : ℕ) : ℝ) * v) (s - (j : ℝ) * v)) :
    spRaw v s μ x = spLine v s μ j x :=
  le_antisymm (Finset.inf'_le _ (Finset.mem_range.2 (by omega)))
    (Finset.le_inf' Finset.nonempty_range_add_one _ fun i hi ↦ (le_total i j).elim
      (fun h ↦ spLine_le_of_ge_of_le hv hμ h (by omega) hx.2)
      (fun h ↦ spLine_le_of_le_of_ge hv hμ h (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hx.1))

private lemma spRaw_eq_tail_of_le {v s μ : ℝ} (hv : 0 < v) (hμ : 0 < μ)
    {x : ℝ} (hx : x ≤ s - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * v) :
    spRaw v s μ x = spLine v s μ (regimeIdxTwo μ + 2) x :=
  le_antisymm (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_self _)))
    (Finset.le_inf' Finset.nonempty_range_add_one _ fun _ hi ↦
      spLine_le_of_ge_of_le hv hμ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) le_rfl
        (by exact_mod_cast hx))

private lemma spRaw_concaveOn (v s μ : ℝ) : ConcaveOn ℝ univ (spRaw v s μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ Finset.le_inf' _ _ fun j hj ↦ ?_⟩
  have hx : spRaw v s μ x ≤ spLine v s μ j 0 + spSlope μ j * x :=
    (Finset.inf'_le (fun k ↦ spLine v s μ k x) hj).trans_eq (spLine_eq_affine v s μ j x)
  have hy : spRaw v s μ y ≤ spLine v s μ j 0 + spSlope μ j * y :=
    (Finset.inf'_le (fun k ↦ spLine v s μ k y) hj).trans_eq (spLine_eq_affine v s μ j y)
  have h0 : (a + b) * spLine v s μ j 0 = spLine v s μ j 0 := by rw [hab, one_mul]
  simp only [smul_eq_mul]; rw [spLine_eq_affine v s μ j (a * x + b * y)]; nlinarith

private lemma spRaw_continuous (v s μ : ℝ) : Continuous (spRaw v s μ) := by
  have hl : ∀ j : ℕ, Continuous (spLine v s μ j) := fun j ↦ by
    rw [funext (spLine_eq_affine v s μ j)]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hS : ∀ (S : Finset ℕ) (hS : S.Nonempty),
      Continuous fun x ↦ S.inf' hS (fun j ↦ spLine v s μ j x) := fun S ↦ by
    induction S using Finset.induction with
    | empty => exact fun hS ↦ absurd hS Finset.not_nonempty_empty
    | @insert a S _ ih =>
      intro hne; by_cases hS : S.Nonempty
      · convert (hl a).min (ih hS) using 1; ext x; exact Finset.inf'_insert hS _
      · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS; simpa using hl a
  exact hS _ _

private lemma regimeIdx_le_regimeIdxTwo {μ : ℝ} (hμ : 0 < μ) : regimeIdx μ ≤ regimeIdxTwo μ := by
  rw [regimeIdx_def, regimeIdxTwo_def]
  exact Int.toNat_le_toNat (Int.floor_mono (div_le_div_of_nonneg_right (by norm_num) hμ.le))

private lemma spRaw_strictMonoOn_of_slope {v s μ c : ℝ} (hv : 0 < v) (hμ : 0 < μ) (m : ℕ)
    (hm : m ≤ regimeIdxTwo μ + 2)
    (hslope : ∀ j ∈ Finset.Icc m (regimeIdxTwo μ + 2), 0 < spSlope μ j + c) :
    StrictMonoOn (fun z : ℝ ↦ spRaw v s μ z + c * z) (Iic (s - (m : ℝ) * v)) := by
  intro x _ y hy hxy
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_add_one (n := regimeIdxTwo μ + 2)) (fun j ↦ spLine v s μ j y)
  have hj₀_le : j₀ ≤ regimeIdxTwo μ + 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₀)
  have hj₀_sp : spLine v s μ j₀ y = spRaw v s μ y := hj₀_eq.symm
  set j : ℕ := max j₀ m
  have hj_eq : spLine v s μ j y = spRaw v s μ y := by
    rcases le_or_gt m j₀ with h | h
    · simpa [j, max_eq_left h] using hj₀_sp
    · rw [show j = m from max_eq_right h.le]
      exact le_antisymm (hj₀_sp ▸ spLine_le_of_ge_of_le hv hμ h.le hm hy)
        (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
  have hx_le : spRaw v s μ x ≤ spLine v s μ j x :=
    Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le (max_le hj₀_le hm)))
  dsimp only
  linarith [spLine_sub_apply (v := v) (s := s) (μ := μ) j y x,
    mul_pos (hslope j (Finset.mem_Icc.2 ⟨le_max_right _ _, max_le hj₀_le hm⟩)) (sub_pos.2 hxy)]

private lemma spRaw_antitoneOn_of_slope {v s μ c : ℝ} (hv : 0 < v) (hμ : 0 < μ) (m : ℕ)
    (hm : m ≤ regimeIdxTwo μ + 1)
    (hslope : ∀ j ∈ Finset.range (m + 1), spSlope μ j + c ≤ 0) :
    AntitoneOn (fun z : ℝ ↦ spRaw v s μ z + c * z) (Ici (s - ((m + 1 : ℕ) : ℝ) * v)) := by
  intro x hx y _ hxy
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_add_one (n := regimeIdxTwo μ + 2)) (fun j ↦ spLine v s μ j x)
  have hj₀_le : j₀ ≤ regimeIdxTwo μ + 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₀)
  have hj₀_sp : spLine v s μ j₀ x = spRaw v s μ x := hj₀_eq.symm
  set j : ℕ := min j₀ m
  have hj_eq : spLine v s μ j x = spRaw v s μ x := by
    rcases le_or_gt j₀ m with h | h
    · simpa [j, min_eq_left h] using hj₀_sp
    · rw [show j = m from min_eq_right h.le]
      exact le_antisymm (hj₀_sp ▸ spLine_le_of_le_of_ge hv hμ h.le hj₀_le hx)
        (Finset.inf'_le _ (Finset.mem_range.2 (by omega)))
  have hy_le : spRaw v s μ y ≤ spLine v s μ j y :=
    Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  dsimp only
  linarith [spLine_sub_apply (v := v) (s := s) (μ := μ) j y x,
    mul_nonpos_of_nonpos_of_nonneg (hslope j (Finset.mem_range.2 (by omega))) (sub_nonneg.2 hxy)]

private lemma spSlope_add_pos_of_ge {μ : ℝ} (hμ : 0 ≤ μ) {k j : ℕ} (hkj : k ≤ j) {c : ℝ}
    (hkc : 0 < (k : ℝ) * μ - 1 + c) (htail : 0 < 1 + μ + c) : 0 < spSlope μ j + c := by
  cases j with
  | zero => rw [Nat.le_zero.1 hkj] at hkc; simpa [spSlope] using hkc
  | succ m =>
    by_cases hm : m < regimeIdxTwo μ + 1
    · have hle : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hkj
      simp only [spSlope, hm, ↓reduceIte]; linarith [mul_le_mul_of_nonneg_right hle hμ]
    · simp only [spSlope, hm, ↓reduceIte]; exact htail

private lemma spSlope_add_nonpos_of_le {μ : ℝ} (hμ : 0 ≤ μ) {k j : ℕ} (hjk : j ≤ k)
    (hK : k ≤ regimeIdxTwo μ + 1) {c : ℝ} (hkc : (k : ℝ) * μ - 1 + c ≤ 0)
    (h0 : -1 + c ≤ 0) : spSlope μ j + c ≤ 0 := by
  cases j with
  | zero => simpa [spSlope] using h0
  | succ m =>
    have hle : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    simp only [spSlope, (by omega : m < regimeIdxTwo μ + 1), ↓reduceIte]
    linarith [mul_le_mul_of_nonneg_right hle hμ]

private lemma spRaw_strictMonoOn_left {v s μ : ℝ} (hv : 0 < v) (hμ : 0 < μ) :
    StrictMonoOn (spRaw v s μ) (Iic (s - ((regimeIdx μ + 1 : ℕ) : ℝ) * v)) := by
  have hkK := regimeIdx_le_regimeIdxTwo hμ
  simpa using spRaw_strictMonoOn_of_slope (c := 0) hv hμ (regimeIdx μ + 1) (by omega) fun j hj ↦
    spSlope_add_pos_of_ge hμ.le (Finset.mem_Icc.1 hj).1
      (by have := (regimeIdx_bounds hμ).2; push_cast; linarith) (by linarith)

private lemma spRaw_antitoneOn_right {v s μ : ℝ} (hv : 0 < v) (hμ : 0 < μ) :
    AntitoneOn (spRaw v s μ) (Ici (s - ((regimeIdx μ + 1 : ℕ) : ℝ) * v)) := by
  have hkK := regimeIdx_le_regimeIdxTwo hμ
  simpa using spRaw_antitoneOn_of_slope (c := 0) hv hμ (regimeIdx μ) (Nat.le_succ_of_le hkK)
    fun j hj ↦ spSlope_add_nonpos_of_le hμ.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      (Nat.le_succ_of_le hkK) (by linarith [(regimeIdx_bounds hμ).1]) (by norm_num)

private lemma spRaw_sub_id_strictMonoOn {v s μ : ℝ} (hv : 0 < v) (hμ : 0 < μ) :
    StrictMonoOn (fun z : ℝ ↦ spRaw v s μ z - z)
      (Iic (s - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) * v)) := by
  simpa [sub_eq_add_neg] using spRaw_strictMonoOn_of_slope (c := -1) hv hμ
    (regimeIdxTwo μ + 1) (Nat.le_succ _) fun j hj ↦ spSlope_add_pos_of_ge hμ.le
      (Finset.mem_Icc.1 hj).1 (by have := (regimeIdxTwo_bounds hμ).2; push_cast; linarith)
      (by linarith)

private lemma spRaw_sub_id_antitoneOn {v s μ : ℝ} (hv : 0 < v) (hμ : 0 < μ) :
    AntitoneOn (fun z : ℝ ↦ spRaw v s μ z - z)
      (Ici (s - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) * v)) := by
  simpa [sub_eq_add_neg] using spRaw_antitoneOn_of_slope (c := -1) hv hμ (regimeIdxTwo μ)
    (Nat.le_succ _) fun j hj ↦ spSlope_add_nonpos_of_le hμ.le
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (Nat.le_succ _)
      (by linarith [(regimeIdxTwo_bounds hμ).1]) (by norm_num)

private lemma spRaw_add_id_monotone {v s μ : ℝ} (hμ : 0 < μ) :
    Monotone (fun z : ℝ ↦ spRaw v s μ z + z) := fun x y hxy ↦ by
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_add_one (n := regimeIdxTwo μ + 2)) (fun k ↦ spLine v s μ k y)
  have hslope : 0 ≤ spSlope μ j + 1 := by
    cases j with
    | zero => simp [spSlope]
    | succ m =>
      by_cases hm : m < regimeIdxTwo μ + 1 <;> simp only [spSlope, hm, ↓reduceIte] <;>
        linarith [mul_nonneg (Nat.cast_nonneg (m + 1)) hμ.le]
  have hsp : spLine v s μ j y = spRaw v s μ y := hj_eq.symm
  have hx_le : spRaw v s μ x ≤ spLine v s μ j x := Finset.inf'_le _ hj_mem
  dsimp only
  linarith [spLine_sub_apply (v := v) (s := s) (μ := μ) j y x,
    mul_nonneg hslope (sub_nonneg.2 hxy)]

private lemma spRaw_add_mul_strictMonoOn {v s μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) :
    StrictMonoOn (fun z : ℝ ↦ spRaw v s μ z + μ * z) (Iic (s - (regimeIdx μ : ℝ) * v)) := by
  have hkK := regimeIdx_le_regimeIdxTwo hμ0
  exact spRaw_strictMonoOn_of_slope hv hμ0 (regimeIdx μ) (by omega) fun j hj ↦
    spSlope_add_pos_of_ge hμ0.le (Finset.mem_Icc.1 hj).1
      (by linarith [(regimeIdx_bounds hμ0).2]) (by linarith)

private lemma spRaw_add_mul_antitoneOn {v s μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    AntitoneOn (fun z : ℝ ↦ spRaw v s μ z + μ * z) (Ici (s - (regimeIdx μ : ℝ) * v)) := by
  have hk1 := one_le_regimeIdx_of_lt_one hμ0 hμ1; have hkK := regimeIdx_le_regimeIdxTwo hμ0
  have hcast : (((regimeIdx μ - 1) + 1 : ℕ) : ℝ) = (regimeIdx μ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hk1
  rw [← hcast]
  exact spRaw_antitoneOn_of_slope hv hμ0 (regimeIdx μ - 1) (by omega) fun j hj ↦
    spSlope_add_nonpos_of_le hμ0.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (by omega)
      (by have hb := (regimeIdx_bounds hμ0).1; push_cast at hcast
          rw [← hcast, add_mul, one_mul] at hb; linarith) (by linarith)

private lemma exists_mem_Ioc_break :
    ∀ {a b : ℕ}, a ≤ b → ∀ {s v x : ℝ},
      s - ((b + 1 : ℕ) : ℝ) * v < x → x ≤ s - (a : ℝ) * v →
      ∃ j ∈ Finset.Icc a b, x ∈ Ioc (s - ((j + 1 : ℕ) : ℝ) * v) (s - (j : ℝ) * v)
  | a, b, hab, s, v, x, hlo, hhi => by
    induction b with
    | zero => rw [Nat.le_zero.1 hab] at hhi ⊢; exact ⟨0, by simp, hlo, hhi⟩
    | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | _; · exact ⟨m + 1, by simp, hlo, hhi⟩
      by_cases hx : s - ((m + 1 : ℕ) : ℝ) * v < x
      · obtain ⟨j, hj, hmem⟩ := ih (by omega) hx
        exact ⟨j, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1,
          (Finset.mem_Icc.1 hj).2.trans (Nat.le_succ _)⟩, hmem⟩
      · exact ⟨m + 1, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, hlo, not_lt.1 hx⟩

private lemma exists_mem_Icc_break {a b : ℕ} (hab : a ≤ b) {s v x : ℝ}
    (hlo : s - ((b + 1 : ℕ) : ℝ) * v ≤ x) (hhi : x ≤ s - (a : ℝ) * v) :
    ∃ j ∈ Finset.Icc a b, x ∈ Icc (s - ((j + 1 : ℕ) : ℝ) * v) (s - (j : ℝ) * v) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · have h1 : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a < b + 1)
    have hv : 0 ≤ v := nonneg_of_mul_nonneg_right (by linarith [hhi]) (sub_pos.2 h1)
    exact ⟨b, Finset.mem_Icc.2 ⟨hab, le_rfl⟩, le_rfl, by push_cast; linarith⟩
  · obtain ⟨j, hj, hm⟩ := exists_mem_Ioc_break hab hlt hhi; exact ⟨j, hj, hm.1.le, hm.2⟩

private lemma spLine_shift {v s μ : ℝ} {j : ℕ} (hj : j ≤ regimeIdxTwo μ) (x : ℝ) :
    v + spLine v s μ j x - μ * (s - x) = spLine v s μ (j + 1) (x - v) := by
  cases j with
  | zero => simp [spLine, spNode_one]; ring
  | succ m =>
    simp only [spLine, (by omega : m < regimeIdxTwo μ + 1),
      (by omega : m + 1 < regimeIdxTwo μ + 1), ↓reduceIte, spNode_succ (Nat.succ_pos m)]
    push_cast; ring

/-! ### 3. Concavity, Piecewise Formulas, Support, Cutoff, and Integral Representation -/

private lemma semiPulledSpeed_pos {γ : ℝ} (hγ1 : γ < 1) : 0 < semiPulledSpeed γ := by
  rw [semiPulledSpeed_def]; linarith

/-- `semiPulledRaw γ μ` is concave on `ℝ`. -/
theorem semiPulledRaw_isConcave (γ μ : ℝ) : ConcaveOn ℝ univ (semiPulledRaw γ μ) :=
  spRaw_concaveOn _ _ _

/-- Right branch formula: `semiPulledRaw γ μ x = -x` for `s - v ≤ x`. -/
theorem semiPulledRaw_eq_neg_of_ge {γ μ x : ℝ} (_hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (_hμ1 : μ ≠ 1) (_hcrit : criticalGamma μ < γ)
    (hx : semiPulledThreshold γ μ - semiPulledSpeed γ ≤ x) : semiPulledRaw γ μ x = -x := by
  rw [semiPulledRaw_eq_spRaw]; exact spRaw_eq_neg_of_ge (semiPulledSpeed_pos hγ1) hμ0 hx

/-- Middle branch formulas: on `[s - (j + 1) * v, s - j * v]` for `1 ≤ j ≤ K + 1`,
`semiPulledRaw γ μ x = semiPulledLine γ μ j x`. -/
theorem semiPulledRaw_eq_line_of_mem_Icc {γ μ : ℝ} (_hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (_hμ1 : μ ≠ 1) (_hcrit : criticalGamma μ < γ)
    {j : ℕ} (_hj1 : 1 ≤ j) (hjK : j ≤ regimeIdxTwo μ + 1) {x : ℝ}
    (hx : x ∈ Icc (semiPulledThreshold γ μ - ((j + 1 : ℕ) : ℝ) * semiPulledSpeed γ)
      (semiPulledThreshold γ μ - (j : ℝ) * semiPulledSpeed γ)) :
    semiPulledRaw γ μ x = semiPulledLine γ μ j x := by
  rw [semiPulledRaw_eq_spRaw, semiPulledLine_eq_spLine]
  exact spRaw_eq_line_of_mem_Icc (semiPulledSpeed_pos hγ1) hμ0 hjK hx

/-- Left tail branch formula: on `(-∞, s - (K + 2) * v]`,
`semiPulledRaw γ μ x = semiPulledLine γ μ (K + 2) x`. -/
theorem semiPulledRaw_eq_tail_of_le {γ μ x : ℝ} (_hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (_hμ1 : μ ≠ 1) (_hcrit : criticalGamma μ < γ)
    (hx : x ≤ semiPulledThreshold γ μ - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ) :
    semiPulledRaw γ μ x = semiPulledLine γ μ (regimeIdxTwo μ + 2) x := by
  rw [semiPulledRaw_eq_spRaw, semiPulledLine_eq_spLine]
  exact spRaw_eq_tail_of_le (semiPulledSpeed_pos hγ1) hμ0 hx

/-- Peak evaluation: `semiPulledRaw γ μ (s - (k + 1) * v) = γ`. -/
theorem semiPulledRaw_at_peak {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) :
    semiPulledRaw γ μ
        (semiPulledThreshold γ μ - ((regimeIdx μ + 1 : ℕ) : ℝ) * semiPulledSpeed γ) = γ := by
  set k := regimeIdx μ; set v := semiPulledSpeed γ; set s := semiPulledThreshold γ μ
  have hkK := regimeIdx_le_regimeIdxTwo hμ0; have hv := semiPulledSpeed_pos hγ1
  have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
  rw [semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit (Nat.le_add_left 1 k)
    (Nat.add_le_add_right hkK 1) ⟨by linarith [mul_le_mul_of_nonneg_right hle hv.le], le_rfl⟩,
    semiPulledLine_eq_spLine, spLine_at_break_self v s μ (Nat.le_add_left 1 k) (by omega),
    spNode_closed]
  dsimp only [v, s]; rw [semiPulledSpeed_def, semiPulledThreshold_def]; push_cast; ring

private lemma concaveOn_mul_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ univ f)
    {u w z : ℝ} (huw : u ≤ w) (hwz : w ≤ z) (huz : u < z) :
    (z - w) * f u + (w - u) * f z ≤ (z - u) * f w := by
  have hden : 0 < z - u := sub_pos.2 huz
  have hc := hf.2 (mem_univ u) (mem_univ z)
    (div_nonneg (sub_nonneg.2 hwz) hden.le) (div_nonneg (sub_nonneg.2 huw) hden.le)
    (by field_simp [hden.ne']; ring)
  simp only [smul_eq_mul] at hc
  rw [show (z - w) / (z - u) * u + (w - u) / (z - u) * z = w by field_simp [hden.ne']; ring] at hc
  have hmul := mul_le_mul_of_nonneg_left hc hden.le; field_simp [hden.ne'] at hmul; linarith

private lemma support_iff_Ioo_Icc_of_root_peak {f : ℝ → ℝ} (hf : ConcaveOn ℝ univ f)
    {L m : ℝ} (hLm : L < m) (hm0 : m < 0) (hfL : f L = 0) (hf0 : f 0 = 0) (hfm : 0 < f m) :
    (∀ x : ℝ, 0 < f x ↔ x ∈ Ioo L 0) ∧ (∀ x : ℝ, 0 ≤ f x ↔ x ∈ Icc L 0) := by
  have hnl : ∀ x < L, f x < 0 := fun x hx ↦ by
    have hc := concaveOn_mul_le hf hx.le hLm.le (hx.trans hLm); rw [hfL, mul_zero] at hc
    nlinarith [mul_pos (sub_pos.2 hx) hfm, sub_pos.2 hLm]
  have hnr : ∀ x : ℝ, 0 < x → f x < 0 := fun x hx ↦ by
    have hc := concaveOn_mul_le hf hm0.le hx.le (hm0.trans hx); rw [hf0, mul_zero] at hc
    nlinarith [mul_pos hx hfm, sub_pos.2 hm0]
  have hpos : ∀ x ∈ Ioo L 0, 0 < f x := fun x hx ↦ by
    rcases lt_trichotomy x m with hxm | rfl | hmx
    · have hc := concaveOn_mul_le hf hx.1.le hxm.le hLm; rw [hfL, mul_zero, zero_add] at hc
      nlinarith [mul_pos (sub_pos.2 hx.1) hfm, sub_pos.2 hLm]
    · exact hfm
    · have hc := concaveOn_mul_le hf hmx.le hx.2.le hm0; rw [hf0, mul_zero, add_zero] at hc
      nlinarith [mul_pos (sub_pos.2 hx.2) hfm, sub_pos.2 hm0]
  have hsupp : ∀ x : ℝ, 0 ≤ f x → x ∈ Icc L 0 := fun x hx ↦
    ⟨not_lt.1 fun h ↦ (hnl x h).not_ge hx, not_lt.1 fun h ↦ (hnr x h).not_ge hx⟩
  refine ⟨fun x ↦ ⟨fun hx ↦ ⟨lt_of_le_of_ne (hsupp x hx.le).1 (fun e ↦ by subst e; linarith),
      lt_of_le_of_ne (hsupp x hx.le).2 (fun e ↦ by subst e; linarith)⟩, hpos x⟩,
    fun x ↦ ⟨hsupp x, fun hx ↦ (eq_or_lt_of_le hx.1).elim (fun e ↦ e ▸ hfL.ge) fun h1 ↦
      (eq_or_lt_of_le hx.2).elim (fun e ↦ e ▸ hf0.ge) fun h2 ↦ (hpos x ⟨h1, h2⟩).le⟩⟩

/-- Bounds and support characterization for `semiPulledLeftEdge` and `semiPulledRaw`. -/
theorem semiPulledRaw_leftEdge_bounds {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) :
    let L := semiPulledLeftEdge γ μ; let v := semiPulledSpeed γ
    let s := semiPulledThreshold γ μ; let k := regimeIdx μ
    L < s - ((k + 1 : ℕ) : ℝ) * v ∧ L < s - v ∧ s - v < 0 ∧ L < 0 ∧ semiPulledRaw γ μ L = 0 ∧
      (∀ x : ℝ, 0 < semiPulledRaw γ μ x ↔ x ∈ Ioo L 0) ∧
      (∀ x : ℝ, 0 ≤ semiPulledRaw γ μ x ↔ x ∈ Icc L 0) := by
  dsimp only; set L := semiPulledLeftEdge γ μ; set v := semiPulledSpeed γ
  set s := semiPulledThreshold γ μ; set k := regimeIdx μ
  set m₀ : ℝ := s - ((k + 1 : ℕ) : ℝ) * v; have hv := semiPulledSpeed_pos hγ1
  have hsb : s - v < 0 := sub_neg.2 ((semiPulledThreshold_lt_speed_iff hμ0 hμ1).2 hcrit)
  have hm₀_le : m₀ ≤ s - v := by
    have h1k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith [mul_le_mul_of_nonneg_right h1k hv.le]
  have hm₀_neg : m₀ < 0 := hm₀_le.trans_lt hsb
  have hraw0 : semiPulledRaw γ μ 0 = 0 := by
    rw [semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit hsb.le, neg_zero]
  have hrawm : semiPulledRaw γ μ m₀ = γ := semiPulledRaw_at_peak hγ0 hγ1 hμ0 hμ1 hcrit
  let S : Set ℝ := {x : ℝ | 0 ≤ semiPulledRaw γ μ x}
  have hcont : Continuous (semiPulledRaw γ μ) := spRaw_continuous v s μ
  have hS_bdd : BddBelow S := by
    set bK : ℝ := s - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * v
    set C : ℝ := spNode v s μ (regimeIdxTwo μ + 2)
    refine ⟨bK - (max 0 C + 1) / (1 + μ), fun x hx ↦ not_lt.1 fun hlt ↦ ?_⟩
    have h1 : max 0 C + 1 < (bK - x) * (1 + μ) := (div_lt_iff₀ (by linarith)).1 (by linarith)
    have htail := semiPulledRaw_eq_tail_of_le hγ0 hγ1 hμ0 hμ1 hcrit
      (hlt.le.trans (sub_le_self bK (by positivity)))
    simp only [semiPulledLine_eq_spLine, spLine, lt_self_iff_false, ↓reduceIte] at htail
    change semiPulledRaw γ μ x = C + (1 + μ) * (x - bK) at htail
    linarith [le_max_right 0 C, show (0 : ℝ) ≤ semiPulledRaw γ μ x from hx]
  have hL_eq_inf : L = sInf S := semiPulledLeftEdge_apply γ μ
  have hL_mem : L ∈ S :=
    hL_eq_inf ▸ (isClosed_le continuous_const hcont).csInf_mem ⟨0, hraw0.ge⟩ hS_bdd
  have hL_le_m₀ : L ≤ m₀ :=
    hL_eq_inf ▸ csInf_le hS_bdd (show 0 ≤ semiPulledRaw γ μ m₀ by linarith)
  have hrawL : semiPulledRaw γ μ L = 0 := by
    refine le_antisymm ?_ hL_mem; by_contra hlt
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1
      (hcont.continuousAt.eventually (lt_mem_nhds (not_le.1 hlt)))
    have hy_mem : L - δ / 2 ∈ S := (hδ (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ0)]; linarith)).le
    linarith [show L ≤ L - δ / 2 from hL_eq_inf ▸ csInf_le hS_bdd hy_mem]
  have hLm₀ : L < m₀ := lt_of_le_of_ne hL_le_m₀ fun h ↦ by rw [h, hrawm] at hrawL; linarith
  obtain ⟨hpos_iff, hnonneg_iff⟩ := support_iff_Ioo_Icc_of_root_peak
    (semiPulledRaw_isConcave γ μ) hLm₀ hm₀_neg hrawL hraw0 (by linarith)
  exact ⟨hLm₀, hLm₀.trans_le hm₀_le, hsb, hLm₀.trans hm₀_neg, hrawL, hpos_iff, hnonneg_iff⟩

/-- Concavity of the extended-real wave profile `semiPulledWave γ μ`. -/
theorem semiPulledWave_isConcaveProfile (γ μ : ℝ) : IsConcaveProfile (semiPulledWave γ μ) := by
  rw [semiPulledWave_def]
  exact (isConcaveProfile_coe_of_concaveOn (semiPulledRaw_isConcave γ μ)).comp_piProj

/-- Normalization of `semiPulledWave γ μ` on `[semiPulledLeftEdge γ μ, 0]`. -/
theorem semiPulledWave_isNormalizedWave {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) :
    IsNormalizedWave (semiPulledWave γ μ) (semiPulledLeftEdge γ μ) := by
  obtain ⟨_, _, _, hL0, _, hpos_iff, hnonneg_iff⟩ :=
    semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit
  rw [isNormalizedWave_def]; refine ⟨hL0, Set.ext fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_profileSupport_iff, semiPulledWave_apply, zero_le_piProj_iff, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]; exact hnonneg_iff x
  · rw [semiPulledWave_apply, lt_piProj_iff_of_nonneg le_rfl, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff]; exact hpos_iff x
  · rw [semiPulledWave_apply, piProj_eq_bot_iff, ← EReal.coe_zero, EReal.coe_lt_coe_iff,
      ← not_le]; exact fun h ↦ hx ((hnonneg_iff x).1 h)

/-- Steepness cutoff formula for `semiPulledWave γ μ`. -/
theorem semiPulledWave_steepCutoff {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) :
    steepCutoff (semiPulledWave γ μ) (semiPulledLeftEdge γ μ) = max (semiPulledLeftEdge γ μ)
      (semiPulledThreshold γ μ - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) * semiPulledSpeed γ) := by
  obtain ⟨_, _, hsb, hL0, _, _, hnonneg_iff⟩ :=
    semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit
  set L := semiPulledLeftEdge γ μ; set v := semiPulledSpeed γ; set s := semiPulledThreshold γ μ
  set bK : ℝ := s - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) * v; set d₀ : ℝ := max L bK
  have hv := semiPulledSpeed_pos hγ1
  have hbK_neg : bK < 0 := by
    have h1K : (1 : ℝ) ≤ ((regimeIdxTwo μ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    linarith [mul_le_mul_of_nonneg_right h1K hv.le]
  have hd₀_mem : d₀ ∈ Icc L 0 := ⟨le_max_left L bK, max_le hL0.le hbK_neg.le⟩
  have htoReal : ∀ z ∈ Icc L 0, (semiPulledWave γ μ z).toReal - z = semiPulledRaw γ μ z - z :=
    fun z hz ↦ by
      rw [semiPulledWave_apply, piProj_coe_of_nonneg ((hnonneg_iff z).2 hz), EReal.toReal_coe]
  have hmono := spRaw_sub_id_strictMonoOn (s := s) (μ := μ) hv hμ0
  have hanti := spRaw_sub_id_antitoneOn (s := s) (μ := μ) hv hμ0
  have hd₀_max : IsMaxOn (fun z : ℝ ↦ (semiPulledWave γ μ z).toReal - z) (Icc L 0) d₀ :=
    fun z hz ↦ by
      change (semiPulledWave γ μ z).toReal - z ≤ (semiPulledWave γ μ d₀).toReal - d₀
      rw [htoReal z hz, htoReal d₀ hd₀_mem]
      rcases le_total z d₀ with hzd | hdz
      · rcases eq_or_lt_of_le hzd with rfl | hlt; · exact le_rfl
        have hdK : d₀ = bK := (max_choice L bK).elim
          (fun h ↦ absurd (hz.1.trans_lt hlt) (by dsimp only [d₀] at hlt ⊢; linarith)) id
        exact hmono.monotoneOn (hzd.trans hdK.le) hdK.le hzd
      · exact hanti (le_max_right L bK) ((le_max_right L bK).trans hdz) hdz
  rw [steepCutoff_def]
  refine le_antisymm (csInf_le (bddBelow_Icc.mono fun _ hx ↦ hx.1) ⟨hd₀_mem, hd₀_max⟩)
    (le_csInf ⟨d₀, hd₀_mem, hd₀_max⟩ fun y hy ↦ not_lt.1 fun hyd ↦ ?_)
  have hd_eq : d₀ = bK := (max_choice L bK).elim (fun h ↦ absurd (h ▸ hyd) hy.1.1.not_gt) id
  have hlt_val := hmono (hyd.le.trans hd_eq.le) hd_eq.le hyd
  change semiPulledRaw γ μ y - y < semiPulledRaw γ μ d₀ - d₀ at hlt_val
  rw [← htoReal y hy.1, ← htoReal d₀ hd₀_mem] at hlt_val
  have hy_le := hy.2 hd₀_mem; change (semiPulledWave γ μ d₀).toReal - d₀ ≤ _ at hy_le; linarith

private lemma semiPulledSlope_of_gt {γ μ x : ℝ}
    (hx : semiPulledThreshold γ μ - semiPulledSpeed γ < x) : semiPulledSlope γ μ x = -1 := by
  rw [semiPulledSlope_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma semiPulledSlope_of_le {γ μ x : ℝ} (hγ1 : γ < 1)
    (hx : x ≤ semiPulledThreshold γ μ - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ) :
    semiPulledSlope γ μ x = 1 + μ := by
  have h1K : (1 : ℝ) ≤ ((regimeIdxTwo μ + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hnot : ¬ semiPulledThreshold γ μ - semiPulledSpeed γ < x := by
    linarith [mul_le_mul_of_nonneg_right h1K (semiPulledSpeed_pos hγ1).le]
  rw [semiPulledSlope_apply]; simp only [hnot, hx, ↓reduceIte]

private lemma semiPulledSlope_of_mem_Ioc {γ μ : ℝ} (hγ1 : γ < 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ regimeIdxTwo μ + 1) {x : ℝ}
    (hx : x ∈ Ioc (semiPulledThreshold γ μ - ((j + 1 : ℕ) : ℝ) * semiPulledSpeed γ)
      (semiPulledThreshold γ μ - (j : ℝ) * semiPulledSpeed γ)) :
    semiPulledSlope γ μ x = (j : ℝ) * μ - 1 := by
  have hv := semiPulledSpeed_pos hγ1; have h1j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hj2 : ((j + 1 : ℕ) : ℝ) ≤ ((regimeIdxTwo μ + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : j + 1 ≤ regimeIdxTwo μ + 2)
  have hnot1 : ¬ semiPulledThreshold γ μ - semiPulledSpeed γ < x := by
    linarith [hx.2, mul_le_mul_of_nonneg_right h1j hv.le]
  have hnot2 : ¬ x ≤ semiPulledThreshold γ μ -
      ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ := by
    linarith [hx.1, mul_le_mul_of_nonneg_right hj2 hv.le]
  rw [semiPulledSlope_apply]; simp only [hnot1, hnot2, ↓reduceIte]
  refine (Finset.sum_eq_single_of_mem j (Finset.mem_Icc.2 ⟨hj1, hjK⟩) fun i _ hij ↦ ?_).trans
    (ite_eq_left_iff.mpr fun h ↦ absurd hx h)
  refine ite_eq_right_iff.mpr fun hxi ↦ ?_
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · have h : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
    linarith [hx.2, hxi.1, mul_le_mul_of_nonneg_right h hv.le]
  · have h : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
    linarith [hx.1, hxi.2, mul_le_mul_of_nonneg_right h hv.le]

private lemma hasDerivAt_spLine (v s μ : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (spLine v s μ j) (spSlope μ j) x := by
  rw [funext (spLine_eq_affine v s μ j)]
  have h := (hasDerivAt_const x (spLine v s μ j 0)).add
    ((hasDerivAt_id x).const_mul (spSlope μ j))
  rwa [zero_add, mul_one] at h

private lemma integral_sub_of_breakpoints {f' F : ℝ → ℝ} :
    ∀ (L : List ℝ),
      (∀ a b : ℝ, a ≤ b → (∀ c ∈ L, c ∉ Ioo a b) →
        IntervalIntegrable f' volume a b ∧ ∫ y in a..b, f' y = F b - F a) →
      ∀ a b : ℝ, a ≤ b → IntervalIntegrable f' volume a b ∧ ∫ y in a..b, f' y = F b - F a
  | [], hbase => fun a b hab ↦ hbase a b hab fun _ hc ↦ by simp at hc
  | p :: ps, hbase => integral_sub_of_breakpoints ps fun a b hab hps ↦ by
    set m : ℝ := max a (min b p)
    have ham : a ≤ m := le_max_left _ _; have hmb : m ≤ b := max_le hab (min_le_left _ _)
    have hp_am : p ∉ Ioo a m := fun ⟨hap, hpm⟩ ↦
      lt_irrefl p (((lt_max_iff.1 hpm).resolve_left hap.not_gt).trans_le (min_le_right b p))
    have hp_mb : p ∉ Ioo m b := fun ⟨hmp, hpb⟩ ↦
      hmp.not_ge ((min_eq_right hpb.le) ▸ le_max_right a (min b p))
    obtain ⟨hi1, hv1⟩ := hbase a m ham fun c hc hm ↦ (List.mem_cons.1 hc).elim
      (fun e ↦ hp_am (e ▸ hm)) (fun hc' ↦ hps c hc' ⟨hm.1, hm.2.trans_le hmb⟩)
    obtain ⟨hi2, hv2⟩ := hbase m b hmb fun c hc hm ↦ (List.mem_cons.1 hc).elim
      (fun e ↦ hp_mb (e ▸ hm)) (fun hc' ↦ hps c hc' ⟨ham.trans_lt hm.1, hm.2⟩)
    refine ⟨hi1.trans hi2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hv1, hv2]; ring

private lemma intervalIntegral_semiPulledSlope_eq {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) (x : ℝ) :
    ∫ y in (0 : ℝ)..x, semiPulledSlope γ μ y = semiPulledRaw γ μ x := by
  set v := semiPulledSpeed γ; set s := semiPulledThreshold γ μ; have hv := semiPulledSpeed_pos hγ1
  have hsb : s - v < 0 := sub_neg.2 ((semiPulledThreshold_lt_speed_iff hμ0 hμ1).2 hcrit)
  have hraw0 : semiPulledRaw γ μ 0 = 0 := by
    rw [semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit hsb.le, neg_zero]
  let pts : List ℝ := List.ofFn fun i : Fin (regimeIdxTwo μ + 2) ↦ s - (((i : ℕ) + 1 : ℕ) : ℝ) * v
  have hpiece : ∀ a b : ℝ, a ≤ b → (∀ c ∈ pts, c ∉ Ioo a b) →
      IntervalIntegrable (semiPulledSlope γ μ) volume a b ∧
        ∫ y in a..b, semiPulledSlope γ μ y = semiPulledRaw γ μ b - semiPulledRaw γ μ a := by
    intro a b hab hpts
    rcases eq_or_lt_of_le hab with rfl | hlt; · exact ⟨IntervalIntegrable.refl, by simp⟩
    have hmem_pts : ∀ i : ℕ, 1 ≤ i → i ≤ regimeIdxTwo μ + 2 → s - (i : ℝ) * v ∉ Ioo a b :=
      fun i hi1 hi2 ↦ hpts _
        (List.mem_ofFn.2 ⟨⟨i - 1, by omega⟩, by simp [Nat.sub_add_cancel hi1]⟩)
    set mid : ℝ := (a + b) / 2
    have hmid : mid ∈ Ioo a b := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    have hconst : ∀ j : ℕ, EqOn (fun _ : ℝ ↦ spSlope μ j) (semiPulledSlope γ μ) (uIoc a b) →
        semiPulledRaw γ μ a = semiPulledLine γ μ j a →
        semiPulledRaw γ μ b = semiPulledLine γ μ j b →
        IntervalIntegrable (semiPulledSlope γ μ) volume a b ∧
          ∫ y in a..b, semiPulledSlope γ μ y = semiPulledRaw γ μ b - semiPulledRaw γ μ a :=
      fun j heq ha hb ↦ ⟨(intervalIntegrable_const (c := spSlope μ j)).congr heq, by
        rw [semiPulledLine_eq_spLine] at ha hb
        rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦
          (heq hy).symm), intervalIntegral.integral_const, smul_eq_mul, ha, hb, spLine_sub_apply,
          mul_comm]⟩
    by_cases hgt : s - v < mid
    · have ha_ge : s - v ≤ a := not_lt.1 fun h ↦
        hmem_pts 1 le_rfl (by omega) ⟨by simpa using h, by simpa using hgt.trans hmid.2⟩
      exact hconst 0 (fun t ht ↦ by
          rw [uIoc_of_le hab] at ht
          simpa [spSlope] using (semiPulledSlope_of_gt (ha_ge.trans_lt ht.1)).symm)
        (semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit ha_ge)
        (semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit (ha_ge.trans hab))
    · have hmid_le : mid ≤ s - v := not_lt.1 hgt
      by_cases htail : mid ≤ s - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * v
      · have hb_le : b ≤ s - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * v := not_lt.1 fun h ↦
          hmem_pts (regimeIdxTwo μ + 2) (by omega) le_rfl
            ⟨by exact_mod_cast hmid.1.trans_le htail, by exact_mod_cast h⟩
        exact hconst (regimeIdxTwo μ + 2) (fun t ht ↦ by
            rw [uIoc_of_le hab] at ht
            simpa [spSlope] using (semiPulledSlope_of_le hγ1 (ht.2.trans hb_le)).symm)
          (semiPulledRaw_eq_tail_of_le hγ0 hγ1 hμ0 hμ1 hcrit (hab.trans hb_le))
          (semiPulledRaw_eq_tail_of_le hγ0 hγ1 hμ0 hμ1 hcrit hb_le)
      · obtain ⟨j, hj_Icc, hmid_Ioc⟩ := exists_mem_Ioc_break (by omega : 1 ≤ regimeIdxTwo μ + 1)
          (by exact_mod_cast not_le.1 htail) (by simpa using hmid_le)
        obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.1 hj_Icc
        have ha_ge : s - ((j + 1 : ℕ) : ℝ) * v ≤ a := not_lt.1 fun h ↦
          hmem_pts (j + 1) (by omega) (by omega)
            ⟨by exact_mod_cast h, by exact_mod_cast hmid_Ioc.1.trans hmid.2⟩
        have hb_le : b ≤ s - (j : ℝ) * v := not_lt.1 fun h ↦
          hmem_pts j hj1 (by omega) ⟨hmid.1.trans_le hmid_Ioc.2, h⟩
        exact hconst j (fun t ht ↦ by
            rw [uIoc_of_le hab] at ht
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
            simpa [spSlope, (by omega : m < regimeIdxTwo μ + 1)] using
              (semiPulledSlope_of_mem_Ioc hγ1 hj1 hjK
                ⟨ha_ge.trans_lt ht.1, ht.2.trans hb_le⟩).symm)
          (semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit hj1 hjK
            ⟨ha_ge, hab.trans hb_le⟩)
          (semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit hj1 hjK
            ⟨ha_ge.trans hab, hb_le⟩)
  have hall := integral_sub_of_breakpoints pts hpiece
  rcases le_total 0 x with h0x | hx0
  · rw [(hall 0 x h0x).2, hraw0, sub_zero]
  · rw [intervalIntegral.integral_symm, (hall x 0 hx0).2, hraw0, zero_sub, neg_neg]

/-- Repaired integral representation for `semiPulledWave γ μ` (correcting the sign in
`\eqref{eq: gint}`). -/
theorem semiPulledWave_integral_eq {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) :
    (∀ x ∈ Icc (semiPulledLeftEdge γ μ) 0,
      (semiPulledWave γ μ x).toReal = ∫ y in (0 : ℝ)..x, semiPulledSlope γ μ y) ∧
    (∀ x : ℝ, semiPulledWave γ μ x =
      piProj ((∫ y in (0 : ℝ)..x, semiPulledSlope γ μ y : ℝ) : EReal)) ∧
    (∀ x ∈ Icc (semiPulledLeftEdge γ μ) 0,
      (semiPulledWave γ μ x).toReal = -(∫ y in x..0, semiPulledSlope γ μ y)) ∧
    (∀ x : ℝ, semiPulledWave γ μ x =
      piProj ((-(∫ y in x..0, semiPulledSlope γ μ y) : ℝ) : EReal)) := by
  obtain ⟨_, _, _, _, _, _, hnonneg_iff⟩ := semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit
  have hint := intervalIntegral_semiPulledSlope_eq hγ0 hγ1 hμ0 hμ1 hcrit
  have h1 : ∀ x ∈ Icc (semiPulledLeftEdge γ μ) 0,
      (semiPulledWave γ μ x).toReal = ∫ y in (0 : ℝ)..x, semiPulledSlope γ μ y := fun x hx ↦ by
    rw [hint x, semiPulledWave_apply, piProj_coe_of_nonneg ((hnonneg_iff x).2 hx),
      EReal.toReal_coe]
  refine ⟨h1, fun x ↦ by rw [hint x, semiPulledWave_apply], fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [intervalIntegral.integral_symm, neg_neg]; exact h1 x hx
  · rw [intervalIntegral.integral_symm, neg_neg, hint x, semiPulledWave_apply]

private lemma hasDerivAt_wave_of_spLine {γ μ x : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) (j : ℕ) {S : Set ℝ}
    (hS : IsOpen S) (hx : x ∈ S) (hmem : ∀ t ∈ S, t ∈ Icc (semiPulledLeftEdge γ μ) 0 ∧
      semiPulledRaw γ μ t = spLine (semiPulledSpeed γ) (semiPulledThreshold γ μ) μ j t) :
    HasDerivAt (fun t : ℝ ↦ (semiPulledWave γ μ t).toReal) (spSlope μ j) x := by
  obtain ⟨_, _, _, _, _, _, hnonneg_iff⟩ := semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit
  refine HasDerivAt.congr_of_eventuallyEq
    (hasDerivAt_spLine (semiPulledSpeed γ) (semiPulledThreshold γ μ) μ j x) ?_
  filter_upwards [hS.mem_nhds hx] with t ht
  rw [semiPulledWave_apply, piProj_coe_of_nonneg ((hnonneg_iff t).2 (hmem t ht).1),
    EReal.toReal_coe, (hmem t ht).2]

/-- Combined piecewise differentiability of `t ↦ (semiPulledWave γ μ t).toReal` on every open
linear subinterval of `(L, 0)`. -/
theorem semiPulledWave_hasDerivAt {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) :
    (∀ x ∈ Ioo (semiPulledThreshold γ μ - semiPulledSpeed γ) 0 ∩ Ioo (semiPulledLeftEdge γ μ) 0,
      HasDerivAt (fun t : ℝ ↦ (semiPulledWave γ μ t).toReal) (-1) x) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ regimeIdxTwo μ + 1 →
      ∀ x ∈ Ioo (semiPulledThreshold γ μ - ((j + 1 : ℕ) : ℝ) * semiPulledSpeed γ)
          (semiPulledThreshold γ μ - (j : ℝ) * semiPulledSpeed γ) ∩
          Ioo (semiPulledLeftEdge γ μ) 0,
        HasDerivAt (fun t : ℝ ↦ (semiPulledWave γ μ t).toReal) ((j : ℝ) * μ - 1) x) ∧
    (semiPulledLeftEdge γ μ <
        semiPulledThreshold γ μ - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ →
      ∀ x ∈ Ioo (semiPulledLeftEdge γ μ)
          (semiPulledThreshold γ μ - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ),
        HasDerivAt (fun t : ℝ ↦ (semiPulledWave γ μ t).toReal) (1 + μ) x) := by
  refine ⟨fun x hx ↦ ?_, fun j hj1 hjK x hx ↦ ?_, fun _ x hx ↦ ?_⟩
  · simpa [spSlope] using hasDerivAt_wave_of_spLine hγ0 hγ1 hμ0 hμ1 hcrit 0
      (isOpen_Ioo.inter isOpen_Ioo) hx fun t ht ↦ ⟨⟨ht.2.1.le, ht.2.2.le⟩,
        (semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit ht.1.1.le).trans rfl⟩
  · have h := hasDerivAt_wave_of_spLine hγ0 hγ1 hμ0 hμ1 hcrit j (isOpen_Ioo.inter isOpen_Ioo) hx
      fun t ht ↦ ⟨⟨ht.2.1.le, ht.2.2.le⟩, by
        rw [semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit hj1 hjK ⟨ht.1.1.le, ht.1.2.le⟩,
          semiPulledLine_eq_spLine]⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simpa [spSlope, (by omega : m < regimeIdxTwo μ + 1)] using h
  · have hb_neg : semiPulledThreshold γ μ -
        ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * semiPulledSpeed γ < 0 := by
      have h1K : (1 : ℝ) ≤ ((regimeIdxTwo μ + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
      linarith [mul_le_mul_of_nonneg_right h1K (semiPulledSpeed_pos hγ1).le,
        (semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit).2.2.1]
    simpa [spSlope] using hasDerivAt_wave_of_spLine hγ0 hγ1 hμ0 hμ1 hcrit (regimeIdxTwo μ + 2)
      isOpen_Ioo hx fun t ht ↦ ⟨⟨ht.1.le, (ht.2.trans hb_neg).le⟩, by
        rw [semiPulledRaw_eq_tail_of_le hγ0 hγ1 hμ0 hμ1 hcrit ht.2.le, semiPulledLine_eq_spLine]⟩

/-! ### 4. Existence of the Semi-Pulled Traveling Wave -/

/-- Threshold validity `HasValidThreshold γ μ (semiPulledWave γ μ) (semiPulledThreshold γ μ)`
and `phenoThreshold γ μ (semiPulledWave γ μ) = semiPulledThreshold γ μ`. -/
theorem semiPulledWave_hasValidThreshold {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) :
    HasValidThreshold γ μ (semiPulledWave γ μ) (semiPulledThreshold γ μ) ∧
      phenoThreshold γ μ (semiPulledWave γ μ) = semiPulledThreshold γ μ := by
  set L := semiPulledLeftEdge γ μ; set v := semiPulledSpeed γ
  set s := semiPulledThreshold γ μ; set k := regimeIdx μ
  obtain ⟨hL_peak, hL_sb, hsb, _, _, _, hnonneg_iff⟩ :=
    semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit
  have hnorm := semiPulledWave_isNormalizedWave hγ0 hγ1 hμ0 hμ1 hcrit
  have hsupp := hnorm.hasCompactSupport
  have hsupp_eq : profileSupport (semiPulledWave γ μ) = Icc L 0 :=
    ((isNormalizedWave_def _ L).1 hnorm).2.1
  have hv := semiPulledSpeed_pos hγ1; have hv_eq : v = 1 - γ := semiPulledSpeed_def γ
  have hraw0 : semiPulledRaw γ μ 0 = 0 := by
    rw [semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit hsb.le, neg_zero]
  have hpi : ∀ y ∈ Icc L 0, semiPulledWave γ μ y = (semiPulledRaw γ μ y : EReal) :=
    fun y hy ↦ by rw [semiPulledWave_apply, piProj_coe_of_nonneg ((hnonneg_iff y).2 hy)]
  have hbar_ge_and_lt : phenoBar γ μ (semiPulledWave γ μ) s = (γ : EReal) ∧
      ∀ x : ℝ, s < x → phenoBar γ μ (semiPulledWave γ μ) x < (γ : EReal) := by
    rcases lt_or_gt_of_ne hμ1 with hμ_lt | hμ_gt
    · have hk1 : 1 ≤ k := one_le_regimeIdx_of_lt_one hμ0 hμ_lt
      have hkK := regimeIdx_le_regimeIdxTwo hμ0; set y₀ : ℝ := s - (k : ℝ) * v
      have hle_k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hy₀_mem : y₀ ∈ Icc L 0 :=
        ⟨by linarith [hL_peak, mul_le_mul_of_nonneg_right hle_k hv.le],
          by linarith [hsb, mul_le_mul_of_nonneg_right h1k hv.le]⟩
      have hnode_eq : spNode v s μ (k + 1) = γ := by
        rw [spNode_closed]; dsimp only [v, s, k]
        rw [semiPulledSpeed_def, semiPulledThreshold_def]; push_cast; ring
      have hraw_y₀ : semiPulledRaw γ μ y₀ = γ - (1 - (k : ℝ) * μ) * v := by
        rw [semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit hk1
          (Nat.le_succ_of_le hkK) ⟨by linarith [mul_le_mul_of_nonneg_right hle_k hv.le], le_rfl⟩,
          semiPulledLine_eq_spLine, spLine_at_break_self v s μ hk1 (by omega)]
        linarith [hnode_eq, spNode_succ (v := v) (s := s) (μ := μ) hk1]
      have hterm_y₀ : semiPulledRaw γ μ y₀ + μ * y₀ - μ * s = 2 * γ - 1 := by
        rw [hraw_y₀]; dsimp only [y₀]; rw [hv_eq]; ring
      have hmono := spRaw_add_mul_strictMonoOn (s := s) (μ := μ) hv hμ0
      have hanti := spRaw_add_mul_antitoneOn (s := s) (μ := μ) hv hμ0 hμ_lt
      have hbound_all : ∀ y : ℝ, semiPulledRaw γ μ y + μ * y - μ * s ≤ 2 * γ - 1 := fun y ↦ by
        have hle : semiPulledRaw γ μ y + μ * y ≤ semiPulledRaw γ μ y₀ + μ * y₀ :=
          (le_total y y₀).elim (fun h ↦ hmono.monotoneOn h le_rfl h) (fun h ↦ hanti le_rfl h h)
        linarith
      set M : ℝ → ℝ := fun x ↦ max ((2 * γ - 1) - μ * (x - s)) (-s)
      have hbar_le_M : ∀ x : ℝ, s ≤ x →
          phenoBar γ μ (semiPulledWave γ μ) x ≤ ((1 - γ + M x : ℝ) : EReal) := fun x hsx ↦ by
        rw [phenoBar_eq_iSup_profileSupport hsupp, hsupp_eq, EReal.coe_add]
        refine add_le_add le_rfl (iSup₂_le fun y hy ↦ ?_)
        rw [hpi y hy, min_eq_right hμ_lt.le]; exact_mod_cast (by
          rcases le_or_gt y s with hys | hsy
          · rw [max_eq_left (by linarith : 0 ≤ x - y)]
            exact le_max_of_le_left (by linarith [hbound_all y])
          · rw [semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit (by linarith)]
            exact le_max_of_le_right (by linarith [mul_nonneg hμ0.le (le_max_right (x - y) 0)]))
      have hbar_ge : (γ : EReal) ≤ phenoBar γ μ (semiPulledWave γ μ) s := by
        rw [phenoBar_eq_iSup_profileSupport hsupp, hsupp_eq,
          show (γ : EReal) = ((1 - γ : ℝ) : EReal) + ((2 * γ - 1 : ℝ) : EReal) by
            rw [← EReal.coe_add]; exact congrArg Real.toEReal (by ring)]
        refine add_le_add le_rfl (le_trans (le_of_eq ?_) (le_biSup
          (fun y : ℝ ↦ semiPulledWave γ μ y - ((min 1 μ * max (s - y) 0 : ℝ) : EReal)) hy₀_mem))
        have hsy₀ : 0 ≤ s - y₀ := by
          dsimp only [y₀]; nlinarith [(by exact_mod_cast hk1 : (0 : ℝ) < k)]
        rw [hpi y₀ hy₀_mem, min_eq_right hμ_lt.le, max_eq_left hsy₀]
        exact_mod_cast (by linarith [hterm_y₀] : 2 * γ - 1 = semiPulledRaw γ μ y₀ - μ * (s - y₀))
      have hvs_lt : v - s < γ := by
        obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ_lt
        have hdiff : γ - (v - s) = (k : ℝ) * (2 - ((k : ℝ) + 1) * μ) * (1 - γ) / 2 := by
          dsimp only [v, s, k]; rw [semiPulledSpeed_def, semiPulledThreshold_def]; ring
        linarith [mul_pos (mul_pos hk_pos hsub1) (sub_pos.2 hγ1)]
      refine ⟨le_antisymm ((hbar_le_M s le_rfl).trans_eq (by
        congr 1; dsimp only [M]
        rw [sub_self, mul_zero, sub_zero, max_eq_left (by linarith)]; ring))
        hbar_ge, fun x hx ↦ (hbar_le_M x hx.le).trans_lt (EReal.coe_lt_coe_iff.2 ?_)⟩
      linarith [max_lt (by linarith [mul_pos hμ0 (sub_pos.2 hx)] :
        (2 * γ - 1) - μ * (x - s) < 2 * γ - 1) (by linarith : -s < 2 * γ - 1)]
    · have hk0 : regimeIdx μ = 0 := regimeIdx_eq_zero_of_one_lt hμ_gt
      have hs_eq : s = 1 - 2 * γ := by
        dsimp only [s]; rw [semiPulledThreshold_def, hk0]; norm_num; ring
      have hy₀_mem : s - v ∈ Icc L 0 := ⟨hL_sb.le, hsb.le⟩
      have hraw_y₀ : semiPulledRaw γ μ (s - v) = γ := by
        simpa only [hk0, Nat.zero_add, Nat.cast_one, one_mul, v, s] using
          semiPulledRaw_at_peak hγ0 hγ1 hμ0 hμ1 hcrit
      have hbound_le : ∀ x : ℝ, phenoBar γ μ (semiPulledWave γ μ) x ≤ ((1 - γ - x : ℝ) : EReal) :=
        fun x ↦ by
          rw [phenoBar_eq_iSup_profileSupport hsupp, hsupp_eq, sub_eq_add_neg (1 - γ) x,
            EReal.coe_add]
          refine add_le_add le_rfl (iSup₂_le fun y hy ↦ ?_)
          rw [hpi y hy, min_eq_left hμ_gt.le]
          have hle_y : semiPulledRaw γ μ y + y ≤ 0 := by
            have h := spRaw_add_id_monotone (v := v) (s := s) hμ0 hy.2
            change semiPulledRaw γ μ y + y ≤ semiPulledRaw γ μ 0 + 0 at h; linarith [hraw0]
          exact_mod_cast (by linarith [le_max_left (x - y) 0] :
            semiPulledRaw γ μ y - 1 * max (x - y) 0 ≤ -x)
      have hbar_ge : (γ : EReal) ≤ phenoBar γ μ (semiPulledWave γ μ) s := by
        rw [phenoBar_eq_iSup_profileSupport hsupp, hsupp_eq]; simp_rw [min_eq_left hμ_gt.le]
        refine le_trans (le_of_eq ?_) (add_le_add le_rfl (le_biSup
          (fun y : ℝ ↦ semiPulledWave γ μ y - ((1 * max (s - y) 0 : ℝ) : EReal)) hy₀_mem))
        rw [hpi (s - v) hy₀_mem, hraw_y₀, sub_sub_cancel, max_eq_left hv.le, ← EReal.coe_sub,
          ← EReal.coe_add]
        exact congrArg Real.toEReal (by rw [semiPulledSpeed_def]; ring)
      exact ⟨le_antisymm ((hbound_le s).trans_eq (by congr 1; rw [hs_eq]; ring)) hbar_ge,
        fun x hx ↦ (hbound_le x).trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))⟩
  have hmem_iff (x : ℝ) : (γ : EReal) ≤ phenoProfile γ μ (semiPulledWave γ μ) x ↔
      (γ : EReal) ≤ phenoBar γ μ (semiPulledWave γ μ) x := by
    rw [phenoProfile_def, le_piProj_iff_of_nonneg (EReal.coe_nonneg.2 hγ0.le)]
  have hval : HasValidThreshold γ μ (semiPulledWave γ μ) s := (hasValidThreshold_def _ _ _ _).2
    ⟨fun x hx ↦ not_lt.1 fun hlt ↦ not_lt.2 ((hmem_iff x).1 hx) (hbar_ge_and_lt.2 x hlt),
      fun _ hb ↦ hb ((hmem_iff s).2 hbar_ge_and_lt.1.ge)⟩
  exact ⟨hval, hval.eq_phenoThreshold⟩

private lemma phiOp_semiPulledWave_eq {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) (x : ℝ) :
    let v := semiPulledSpeed γ; let s := semiPulledThreshold γ μ
    let d₀ := max (semiPulledLeftEdge γ μ) (s - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) * v)
    phiOp γ μ s (semiPulledWave γ μ) x =
      ((if 0 < x then v - x - μ * max (s - x) 0
        else if d₀ ≤ x then v + semiPulledRaw γ μ x - μ * max (s - x) 0
        else v + semiPulledRaw γ μ d₀ - (d₀ - x) - μ * max (s - x) 0 : ℝ) : EReal) := by
  dsimp only
  set L := semiPulledLeftEdge γ μ; set v := semiPulledSpeed γ; set s := semiPulledThreshold γ μ
  set bK : ℝ := s - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) * v; set d₀ : ℝ := max L bK
  obtain ⟨_, _, hsb, hL0, _, _, hnonneg_iff⟩ :=
    semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit
  have hnorm := semiPulledWave_isNormalizedWave hγ0 hγ1 hμ0 hμ1 hcrit
  have hsupp_eq : profileSupport (semiPulledWave γ μ) = Icc L 0 :=
    ((isNormalizedWave_def _ L).1 hnorm).2.1
  have hv := semiPulledSpeed_pos hγ1
  have hraw0 : semiPulledRaw γ μ 0 = 0 := by
    rw [semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit hsb.le, neg_zero]
  have hpi : ∀ y ∈ Icc L 0, semiPulledWave γ μ y = (semiPulledRaw γ μ y : EReal) :=
    fun y hy ↦ by rw [semiPulledWave_apply, piProj_coe_of_nonneg ((hnonneg_iff y).2 hy)]
  have hd₀_mem : d₀ ∈ Icc L 0 := by
    have h1K : (1 : ℝ) ≤ ((regimeIdxTwo μ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    exact ⟨le_max_left L _, max_le hL0.le (by linarith [mul_le_mul_of_nonneg_right h1K hv.le])⟩
  have hadd_mono : Monotone (fun y : ℝ ↦ semiPulledRaw γ μ y + y) := spRaw_add_id_monotone hμ0
  have hsub_mono : StrictMonoOn (fun z : ℝ ↦ semiPulledRaw γ μ z - z) (Iic bK) :=
    spRaw_sub_id_strictMonoOn (s := s) (μ := μ) hv hμ0
  have hsub_anti : AntitoneOn (fun z : ℝ ↦ semiPulledRaw γ μ z - z) (Ici bK) :=
    spRaw_sub_id_antitoneOn (s := s) (μ := μ) hv hμ0
  rw [phiOp_eq_psiOp_sub, psiOp_eq_iSup_profileSupport hnorm.hasCompactSupport, hsupp_eq]
  have hsup_eq : (⨆ y ∈ Icc L 0, (semiPulledWave γ μ y - ((|x - y| : ℝ) : EReal))) =
      if 0 < x then ((-x : ℝ) : EReal)
      else if d₀ ≤ x then (semiPulledRaw γ μ x : EReal)
      else ((semiPulledRaw γ μ d₀ - (d₀ - x) : ℝ) : EReal) := by
    let F : ℝ → EReal := fun y ↦ semiPulledWave γ μ y - ((|x - y| : ℝ) : EReal)
    split_ifs with hx0 hdx
    · refine le_antisymm (iSup₂_le fun y hy ↦ ?_) (le_trans (le_of_eq ?_)
        (le_biSup F (right_mem_Icc.2 hL0.le)))
      · rw [hpi y hy, abs_of_nonneg (by linarith [hy.2, hx0])]
        have hle := hadd_mono hy.2; dsimp only at hle; rw [hraw0, add_zero] at hle
        exact_mod_cast (by linarith : semiPulledRaw γ μ y - (x - y) ≤ -x)
      · dsimp only [F]; rw [hpi 0 (right_mem_Icc.2 hL0.le), hraw0, sub_zero, abs_of_pos hx0,
          EReal.coe_zero, zero_sub, EReal.coe_neg]
    · have hx_Icc : x ∈ Icc L 0 := ⟨hd₀_mem.1.trans hdx, not_lt.1 hx0⟩
      refine le_antisymm (iSup₂_le fun y hy ↦ ?_) (le_trans (le_of_eq ?_) (le_biSup F hx_Icc))
      · rw [hpi y hy]; exact_mod_cast (by
          rcases le_total y x with hyx | hxy
          · rw [abs_of_nonneg (sub_nonneg.2 hyx)]; linarith [hadd_mono hyx]
          · rw [abs_of_nonpos (sub_nonpos.2 hxy)]
            have hbx := (le_max_right L bK).trans hdx
            linarith [hsub_anti hbx (hbx.trans hxy) hxy] :
          semiPulledRaw γ μ y - |x - y| ≤ semiPulledRaw γ μ x)
      · dsimp only [F]; rw [hpi x hx_Icc, sub_self, abs_zero, EReal.coe_zero, sub_zero]
    · have hxd : x < d₀ := not_le.1 hdx
      have hsub_le_d₀ : ∀ z : ℝ, L ≤ z → semiPulledRaw γ μ z - z ≤ semiPulledRaw γ μ d₀ - d₀ :=
        fun z hLz ↦ (le_total z d₀).elim
          (fun hzd ↦ (eq_or_lt_of_le hzd).elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ by
            have hdK : d₀ = bK := (max_choice L bK).elim
              (fun h ↦ absurd (hLz.trans_lt hlt) (by dsimp only [d₀] at hlt ⊢; linarith)) id
            exact hsub_mono.monotoneOn (hzd.trans hdK.le) hdK.le hzd)
          (fun hdz ↦ hsub_anti (le_max_right L bK) ((le_max_right L bK).trans hdz) hdz)
      refine le_antisymm (iSup₂_le fun y hy ↦ ?_) (le_trans (le_of_eq ?_) (le_biSup F hd₀_mem))
      · rw [hpi y hy]; exact_mod_cast (by
          rcases le_total y x with hyx | hxy
          · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
            linarith [hadd_mono hyx, hsub_le_d₀ x (hy.1.trans hyx)]
          · rw [abs_of_nonpos (sub_nonpos.2 hxy)]; linarith [hsub_le_d₀ y hy.1] :
          semiPulledRaw γ μ y - |x - y| ≤ semiPulledRaw γ μ d₀ - (d₀ - x))
      · dsimp only [F]; rw [hpi d₀ hd₀_mem, abs_of_neg (sub_neg.2 hxd), neg_sub, EReal.coe_sub]
  rw [hsup_eq]; split_ifs <;> rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff] <;>
    dsimp only [v] <;> rw [semiPulledSpeed_def] <;> ring

/-- Existence of the semi-pulled traveling wave for all `γ ∈ (criticalGamma μ, 1)`, `μ > 0`,
`μ ≠ 1`. -/
theorem semiPulledWave_isTravelingWave {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) :
    IsConcaveProfile (semiPulledWave γ μ) ∧
      IsNormalizedWave (semiPulledWave γ μ) (semiPulledLeftEdge γ μ) ∧
      HasValidThreshold γ μ (semiPulledWave γ μ) (semiPulledThreshold γ μ) ∧
      phenoThreshold γ μ (semiPulledWave γ μ) = semiPulledThreshold γ μ ∧
      IsTravelingWave γ μ (semiPulledWave γ μ) (semiPulledSpeed γ) := by
  set L := semiPulledLeftEdge γ μ; set v := semiPulledSpeed γ
  set s := semiPulledThreshold γ μ; set K := regimeIdxTwo μ
  obtain ⟨_, hL_sb, hsb, _, hrawL, _, hnonneg_iff⟩ :=
    semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit
  have hconc := semiPulledWave_isConcaveProfile γ μ
  have hnorm := semiPulledWave_isNormalizedWave hγ0 hγ1 hμ0 hμ1 hcrit
  obtain ⟨hs_val, hs_eq⟩ := semiPulledWave_hasValidThreshold hγ0 hγ1 hμ0 hμ1 hcrit
  have hv := semiPulledSpeed_pos hγ1; set d₀ : ℝ := max L (s - ((K + 1 : ℕ) : ℝ) * v)
  have h1K : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hline_shift : ∀ {j : ℕ} (x : ℝ), j ≤ K →
      v + semiPulledLine γ μ j x - μ * (s - x) = semiPulledLine γ μ (j + 1) (x - v) :=
    fun x hjK ↦ by simp only [semiPulledLine_eq_spLine]; exact spLine_shift hjK x
  have hK1_of : ∀ {z : ℝ}, s - ((K + 1 : ℕ) : ℝ) * v ≤ z → z < s - v → 1 ≤ K :=
    fun {z} h1 h2 ↦ by
      by_contra hK0; have hKz : K = 0 := by omega
      rw [hKz] at h1; simp only [Nat.zero_add, Nat.cast_one, one_mul] at h1; linarith
  have hneg_lt_L : ∀ z : ℝ, z < L → semiPulledRaw γ μ z < 0 := fun z hz ↦
    not_le.1 fun h ↦ by linarith [((hnonneg_iff z).1 h).1]
  have hshift_Icc : ∀ {z : ℝ} {j : ℕ},
      z ∈ Icc (s - ((j + 1 : ℕ) : ℝ) * v) (s - (j : ℝ) * v) →
      z - v ∈ Icc (s - ((j + 1 + 1 : ℕ) : ℝ) * v) (s - ((j + 1 : ℕ) : ℝ) * v) := fun hz ↦ by
    push_cast at hz ⊢; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hone_step : ∀ x : ℝ,
      genoStep γ μ (phenoThreshold γ μ (semiPulledWave γ μ)) (semiPulledWave γ μ) x =
        semiPulledWave γ μ (x - v) := fun x ↦ by
    rw [hs_eq, genoStep_def, phiOp_semiPulledWave_eq hγ0 hγ1 hμ0 hμ1 hcrit x,
      semiPulledWave_apply]
    change piProj ((if 0 < x then v - x - μ * max (s - x) 0
      else if d₀ ≤ x then v + semiPulledRaw γ μ x - μ * max (s - x) 0
      else v + semiPulledRaw γ μ d₀ - (d₀ - x) - μ * max (s - x) 0 : ℝ) : EReal) = _
    by_cases hright : s - v ≤ x
    · have hdx : d₀ ≤ x :=
        max_le (hL_sb.le.trans hright) (by linarith [mul_le_mul_of_nonneg_right h1K hv.le])
      have htop : (if 0 < x then v - x - μ * max (s - x) 0
          else if d₀ ≤ x then v + semiPulledRaw γ μ x - μ * max (s - x) 0
          else v + semiPulledRaw γ μ d₀ - (d₀ - x) - μ * max (s - x) 0) =
          v - x - μ * max (s - x) 0 := by
        split_ifs; · rfl
        · rw [semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit hright]; ring
      rw [htop]; rcases le_or_gt s x with hsx | hxs
      · rw [max_eq_right (sub_nonpos.2 hsx), mul_zero, sub_zero,
          semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit (by linarith)]; congr 2; ring
      · rw [max_eq_left (sub_nonneg.2 hxs.le)]
        have hmem : x - v ∈ Icc (s - ((1 + 1 : ℕ) : ℝ) * v) (s - ((1 : ℕ) : ℝ) * v) := by
          push_cast; exact ⟨by linarith, by linarith⟩
        rw [semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit le_rfl (Nat.le_add_left 1 K)
          hmem]
        have h0 := hline_shift x (Nat.zero_le K); simp only [semiPulledLine_apply] at h0 ⊢
        rw [show v - x - μ * (s - x) = v + -x - μ * (s - x) by ring, h0]
    · have hxsb : x < s - v := not_le.1 hright
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hsb])]
      by_cases hdx : d₀ ≤ x
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdx h]
        obtain ⟨j, hj_Icc, hx_Icc⟩ := exists_mem_Icc_break
          (hK1_of ((le_max_right L _).trans hdx) hxsb)
          ((le_max_right L _).trans hdx) (by simpa using hxsb.le)
        obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.1 hj_Icc
        have h1j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hxs : x ≤ s := by linarith [hx_Icc.2, mul_le_mul_of_nonneg_right h1j hv.le]
        rw [max_eq_left (sub_nonneg.2 hxs), semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit
            hj1 (Nat.le_succ_of_le hjK) hx_Icc,
          semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit (by omega) (by omega)
            (hshift_Icc hx_Icc), hline_shift x hjK]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdx]; have hxd : x < d₀ := not_le.1 hdx
        have hd_neg : d₀ < s := max_lt (by linarith)
          (by linarith [mul_le_mul_of_nonneg_right h1K hv.le])
        rw [max_eq_left (sub_nonneg.2 (hxd.trans hd_neg).le)]
        rcases le_or_gt (s - ((K + 1 : ℕ) : ℝ) * v) L with hKL | hLK
        · have hd_eq : d₀ = L := max_eq_left hKL
          obtain ⟨j, hj_Icc, hL_Icc⟩ := exists_mem_Icc_break (hK1_of hKL hL_sb) hKL
            (show L ≤ s - ((1 : ℕ) : ℝ) * v by simp only [Nat.cast_one, one_mul]; exact hL_sb.le)
          obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.1 hj_Icc
          have hL_val : v - μ * (s - L) = semiPulledRaw γ μ (L - v) := by
            rw [semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit (by omega) (by omega)
                (hshift_Icc hL_Icc), ← hline_shift L hjK, ← semiPulledRaw_eq_line_of_mem_Icc hγ0
                hγ1 hμ0 hμ1 hcrit hj1 (Nat.le_succ_of_le hjK) hL_Icc, hrawL]; ring
          have hneg_lhs : v + semiPulledRaw γ μ d₀ - (d₀ - x) - μ * (s - x) < 0 := by
            rw [hd_eq, hrawL,
              show v + 0 - (L - x) - μ * (s - x) = (v - μ * (s - L)) + (1 + μ) * (x - L) by ring,
              hL_val]
            linarith [hneg_lt_L (L - v) (by linarith),
              mul_neg_of_pos_of_neg (by linarith : 0 < 1 + μ) (sub_neg.2 (hd_eq ▸ hxd))]
          rw [piProj_coe_of_neg hneg_lhs, piProj_coe_of_neg (hneg_lt_L (x - v) (by linarith))]
        · have hd_eq : d₀ = s - ((K + 1 : ℕ) : ℝ) * v := max_eq_right hLK.le
          have hx_tail : x - v ≤ s - ((K + 2 : ℕ) : ℝ) * v := by
            rw [hd_eq] at hxd; push_cast at hxd ⊢; linarith
          have hd_Icc : s - ((K + 1 : ℕ) : ℝ) * v ∈
              Icc (s - ((K + 1 + 1 : ℕ) : ℝ) * v) (s - ((K + 1 : ℕ) : ℝ) * v) :=
            ⟨by push_cast; linarith, le_rfl⟩
          rw [semiPulledRaw_eq_tail_of_le hγ0 hγ1 hμ0 hμ1 hcrit hx_tail,
            show d₀ = s - ((K + 1 : ℕ) : ℝ) * v from hd_eq,
            semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit (Nat.le_add_left 1 K)
              le_rfl hd_Icc, semiPulledLine_eq_spLine, semiPulledLine_eq_spLine,
            spLine_at_break_self v s μ (Nat.succ_pos K) (by omega)]
          dsimp only [K]; simp only [spLine, lt_irrefl, ↓reduceIte,
            spNode_succ (Nat.succ_pos (regimeIdxTwo μ))]
          congr 2; dsimp only [v, s]; push_cast; ring
  exact ⟨hconc, hnorm, hs_val, hs_eq, isTravelingWave_of_one_step (hs_eq ▸ hs_val) hone_step⟩

/-! ### 5. Characterization of Semi-Pulled Traveling Waves (`prop:sem`) -/

private lemma steepCutoff_le_of_antitone_tail {γ μ v L a : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (ha_mem : a ∈ Icc L 0)
    (hanti : AntitoneOn (fun z : ℝ ↦ (g z).toReal - z) (Icc a 0)) : steepCutoff g L ≤ a := by
  obtain ⟨hd_Icc, _⟩ := steepCutoff_mem hg_conc hg_norm hg_tw
  refine not_lt.1 fun had ↦ ?_
  have ha_max : IsMaxOn (fun z : ℝ ↦ (g z).toReal - z) (Icc L 0) a := fun z hz ↦
    (isMaxOn_steepCutoff hg_conc hg_norm hg_tw hz).trans
      (hanti ⟨le_rfl, ha_mem.2⟩ ⟨had.le, hd_Icc.2⟩ had.le)
  have hd_le : steepCutoff g L ≤ a := by
    rw [steepCutoff_def]; exact csInf_le (bddBelow_Icc.mono fun _ hx ↦ hx.1) ⟨ha_mem, ha_max⟩
  linarith

/-- Characterization and uniqueness (`prop:sem`) of semi-pulled traveling waves (`s < v`). -/
theorem prop_sem {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ) (hμ1 : μ ≠ 1)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (hsv : phenoThreshold γ μ g < v) :
    v = semiPulledSpeed γ ∧ phenoThreshold γ μ g = semiPulledThreshold γ μ ∧
      criticalGamma μ < γ ∧ L = semiPulledLeftEdge γ μ ∧
      steepCutoff g L = max L (semiPulledThreshold γ μ -
        ((regimeIdxTwo μ + 1 : ℕ) : ℝ) * semiPulledSpeed γ) ∧
      (∀ x : ℝ, g x = semiPulledWave γ μ x) := by
  set s := phenoThreshold γ μ g; set d := steepCutoff g L
  set k := regimeIdx μ; set K := regimeIdxTwo μ
  have hv_pos := lem_speed_pos hγ0 hγ1 hμ0 hg_conc hg_norm hg_tw
  have hv_eq : v = semiPulledSpeed γ := by
    have hform := lem_speed_formula hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw; dsimp only at hform
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.trans_lt hsv) (lt_irrefl _)] at hform
    rwa [semiPulledSpeed_def]
  have hv_1g : v = 1 - γ := by rw [hv_eq, semiPulledSpeed_def]
  have hsupp_eq : profileSupport g = Icc L 0 := ((isNormalizedWave_def g L).1 hg_norm).2.1
  have hL_neg : L < 0 := ((isNormalizedWave_def g L).1 hg_norm).1
  obtain ⟨hd_Icc, hd_neg⟩ := steepCutoff_mem hg_conc hg_norm hg_tw
  have h_eq_phi := (g_eq_phiOp_add hg_norm hg_tw).2
  have hstep_neg : ∀ y : ℝ, y ≤ 0 → s ≤ y + v →
      (y + v ≤ 0 → d ≤ y + v ∧ g (y + v) = ((-(y + v) : ℝ) : EReal)) →
      g y = ((-y : ℝ) : EReal) ∧ y ∈ Icc L 0 := fun y _ hxs hle0 ↦ by
    set x : ℝ := y + v
    have hphi : phiOp γ μ s g x = ((v - x : ℝ) : EReal) := by
      rcases lt_or_ge 0 x with hx_pos | hx_le0
      · have hp := phiOp_eq_of_gt_zero hμ0.le hg_norm hg_tw hx_pos; dsimp only at hp
        rwa [max_eq_right (sub_nonpos.2 hxs), mul_zero, sub_zero, ← hv_1g] at hp
      · obtain ⟨hdx, hgx⟩ := hle0 hx_le0
        have hp := phiOp_eq_of_mem_Icc hμ0.le hg_conc hg_norm hg_tw hdx hx_le0; dsimp only at hp
        rwa [hgx, EReal.toReal_coe, max_eq_right (sub_nonpos.2 hxs), mul_zero, sub_zero,
          ← hv_1g] at hp
    have hgy : g y = ((-y : ℝ) : EReal) := by
      rw [(g_eq_phiOp_add hg_norm hg_tw).1 y, hphi, piProj_coe_of_nonneg (by linarith)]
      congr 1; dsimp only [x]; ring
    exact ⟨hgy, by rw [← hsupp_eq, mem_profileSupport_iff, hgy, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]; linarith⟩
  have hd_le_of : ∀ a : ℝ, a ≤ 0 →
      (∀ z ∈ Icc a 0, g z = ((-z : ℝ) : EReal) ∧ z ∈ Icc L 0) → d ≤ a := fun a ha0 hza ↦
    steepCutoff_le_of_antitone_tail hg_conc hg_norm hg_tw (hza a ⟨le_rfl, ha0⟩).2
      fun z₁ hz₁ z₂ hz₂ _ ↦ by
        dsimp only; rw [(hza z₁ hz₁).1, (hza z₂ hz₂).1, EReal.toReal_coe, EReal.toReal_coe]
        linarith
  have h_neg_top : ∀ y ∈ Icc (max s 0 - v) 0, g y = ((-y : ℝ) : EReal) ∧ y ∈ Icc L 0 :=
    fun y hy ↦ hstep_neg y hy.2 (by linarith [hy.1, le_max_left s 0]) fun hx0 ↦ by
      have hx0' : y + v = 0 := le_antisymm hx0 (by linarith [hy.1, le_max_right s 0])
      rw [hx0', neg_zero, EReal.coe_zero]
      exact ⟨hd_neg.le, isNormalizedWave_right_eq_zero hg_norm⟩
  have h_neg_step : ∀ y ∈ Icc (s - v) 0, g y = ((-y : ℝ) : EReal) ∧ y ∈ Icc L 0 := by
    have hind : ∀ n : ℕ, ∀ y ∈ Icc (max (s - v) (-((n + 1 : ℕ) : ℝ) * v)) 0,
        g y = ((-y : ℝ) : EReal) ∧ y ∈ Icc L 0 := fun n ↦ by
      induction n with
      | zero =>
        intro y hy; refine h_neg_top y ⟨le_trans ?_ hy.1, hy.2⟩
        rcases le_or_gt 0 s with h | h
        · rw [max_eq_left h]; exact le_max_left _ _
        · rw [max_eq_right h.le, zero_sub]
          simp only [Nat.zero_add, Nat.cast_one, neg_mul, one_mul, le_max_right]
      | succ m ih =>
        set a : ℝ := max (s - v) (-((m + 1 : ℕ) : ℝ) * v)
        have ha0 : a ≤ 0 := max_le (sub_neg.2 hsv).le
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hv_pos.le)
        have hda : d ≤ a := hd_le_of a ha0 ih
        intro y hy; rcases le_or_gt a y with hay | _
        · exact ih y ⟨hay, hy.2⟩
        · have hy2 : -((m + 2 : ℕ) : ℝ) * v ≤ y := (le_max_right _ _).trans hy.1
          have hxa : a ≤ y + v := max_le
            (by linarith [(le_max_left _ _).trans hy.1]) (by push_cast at hy2 ⊢; linarith)
          exact hstep_neg y hy.2 (by linarith [(le_max_left _ _).trans hy.1]) fun hx0 ↦
            ⟨hda.trans hxa, (ih (y + v) ⟨hxa, hx0⟩).1⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((v - s) / v)
    have hn_mul : v - s < ((n + 1 : ℕ) : ℝ) * v :=
      (div_lt_iff₀ hv_pos).1 (hn.trans (by push_cast; linarith))
    intro y hy; exact hind n y ⟨max_le hy.1 (by rw [neg_mul]; linarith [hy.1, hn_mul]), hy.2⟩
  have hLsb : L < s - v := by
    have hsv_pos : (0 : EReal) < g (s - v) := by
      rw [(h_neg_step (s - v) ⟨le_rfl, (sub_neg.2 hsv).le⟩).1, ← EReal.coe_zero,
        EReal.coe_lt_coe_iff]; linarith
    exact (((isNormalizedWave_def g L).1 hg_norm).2.2.1 (s - v)).1 hsv_pos |>.1
  have hdsb : d ≤ s - v := hd_le_of (s - v) (sub_neg.2 hsv).le h_neg_step
  let b : ℕ → ℝ := fun j ↦ s - (j : ℝ) * v
  have hb_succ (j : ℕ) : b (j + 1) = b j - v := by dsimp only [b]; push_cast; ring
  have hb_anti : Antitone b := fun i j hij ↦
    sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hv_pos.le) s
  have hb_neg_of (j : ℕ) (hj : 1 ≤ j) : b j < 0 := (hb_anti hj).trans_lt (by simpa [b] using hsv)
  have hg_raw_of_pieces : ∀ {N : ℕ}, N ≤ K + 1 →
      (∀ i ≤ N, ∀ y ∈ Icc L 0 ∩ Icc (b (i + 1)) (b i), g y = (spLine v s μ i y : EReal)) →
      ∀ y ∈ Icc L 0, b (N + 1) ≤ y → g y = (spRaw v s μ y : EReal) :=
    fun {N} hNK hpc y hy hby ↦ (le_or_gt (s - v) y).elim
      (fun h ↦ by rw [spRaw_eq_neg_of_ge hv_pos hμ0 h]; exact (h_neg_step y ⟨h, hy.2⟩).1)
      (fun h ↦ by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · exact absurd (by simpa [b] using hby) h.not_ge
        · obtain ⟨i, hi, hp⟩ := exists_mem_Icc_break hN hby (by simpa [b] using h.le)
          rw [spRaw_eq_line_of_mem_Icc hv_pos hμ0 ((Finset.mem_Icc.1 hi).2.trans hNK) hp]
          exact hpc i (Finset.mem_Icc.1 hi).2 y ⟨hy, hp⟩)
  have hind_pieces : ∀ j : ℕ, j ≤ K + 1 →
      (∀ i ≤ j, ∀ y ∈ Icc L 0 ∩ Icc (b (i + 1)) (b i), g y = (spLine v s μ i y : EReal)) ∧
      (L ≤ b (j + 1) → j ≤ K → d ≤ b (j + 1)) := fun j ↦ by
    induction j with
    | zero =>
      refine fun _ ↦ ⟨fun i hi y hy ↦ ?_, fun _ _ ↦ by simpa [b] using hdsb⟩
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      simpa [spLine] using (h_neg_step y ⟨by simpa [b] using hy.2.1, hy.1.2⟩).1
    | succ m ih =>
      intro hm1; obtain ⟨ih_g, ih_d⟩ := ih (by omega)
      have hgm1 : ∀ y ∈ Icc L 0 ∩ Icc (b (m + 2)) (b (m + 1)),
          g y = (spLine v s μ (m + 1) y : EReal) := fun y hy ↦ by
        rcases eq_or_lt_of_le hy.2.2 with hy_eq | hy_lt
        · have hy_prev : y ∈ Icc L 0 ∩ Icc (b (m + 1)) (b m) :=
            ⟨hy.1, hy_eq.ge, by rw [hb_succ m] at hy_eq; linarith⟩
          rw [ih_g m le_rfl y hy_prev, hy_eq]
          exact congrArg Real.toEReal (spLine_eq_succ_at_break v s μ (by omega))
        · have hL_le : L ≤ b (m + 1) := hy.1.1.trans hy_lt.le; set x : ℝ := y + v
          have hx_ge : b (m + 1) ≤ x := by dsimp only [x]; linarith [hy.2.1, hb_succ (m + 1)]
          have hx_le : x ≤ b m := by dsimp only [x]; linarith [hy.2.2, hb_succ m]
          have hx_le_s : x ≤ s := hx_le.trans ((hb_anti (Nat.zero_le m)).trans_eq (by simp [b]))
          have hphi_x : phiOp γ μ s g x = (spLine v s μ (m + 1) y : EReal) := by
            rcases lt_or_ge 0 x with hx_pos | hx_le0
            · obtain rfl : m = 0 := by
                by_contra hm0; linarith [hx_le, hb_neg_of m (Nat.pos_of_ne_zero hm0)]
              have hp := phiOp_eq_of_gt_zero hμ0.le hg_norm hg_tw hx_pos; dsimp only at hp
              rwa [max_eq_left (sub_nonneg.2 hx_le_s), ← hv_1g,
                show v - x - μ * (s - x) = v + spLine v s μ 0 x - μ * (s - x) by
                  simp [spLine]; ring,
                spLine_shift (Nat.zero_le K) x, show x - v = y by dsimp only [x]; ring] at hp
            · have hp := phiOp_eq_of_mem_Icc hμ0.le hg_conc hg_norm hg_tw
                ((ih_d hL_le (by omega)).trans hx_ge) hx_le0; dsimp only at hp
              rwa [ih_g m le_rfl x ⟨⟨hL_le.trans hx_ge, hx_le0⟩, hx_ge, hx_le⟩,
                EReal.toReal_coe, max_eq_left (sub_nonneg.2 hx_le_s), ← hv_1g,
                spLine_shift (by omega : m ≤ K) x, show x - v = y by dsimp only [x]; ring] at hp
          rw [h_eq_phi y hy.1, hphi_x]
      have hcomb : ∀ i ≤ m + 1, ∀ y ∈ Icc L 0 ∩ Icc (b (i + 1)) (b i),
          g y = (spLine v s μ i y : EReal) := fun i hi y hy ↦ by
        rcases eq_or_lt_of_le hi with rfl | h; exacts [hgm1 y hy, ih_g i (by omega) y hy]
      refine ⟨hcomb, fun hL_next hmK ↦ ?_⟩
      refine steepCutoff_le_of_antitone_tail hg_conc hg_norm hg_tw
        ⟨hL_next, (hb_neg_of (m + 2) (by omega)).le⟩ fun z₁ hz₁ z₂ hz₂ hzz ↦ ?_
      have hg1 := hg_raw_of_pieces hm1 hcomb z₁ ⟨hL_next.trans hz₁.1, hz₁.2⟩ hz₁.1
      have hg2 := hg_raw_of_pieces hm1 hcomb z₂ ⟨hL_next.trans hz₂.1, hz₂.2⟩ hz₂.1
      dsimp only; rw [hg1, hg2, EReal.toReal_coe, EReal.toReal_coe]
      exact spRaw_sub_id_antitoneOn hv_pos hμ0
        ((hb_anti (by omega)).trans hz₁.1) ((hb_anti (by omega)).trans hz₂.1) hzz
  obtain ⟨hpieces, _⟩ := hind_pieces (K + 1) le_rfl
  have hd_and_raw : d = max L (b (K + 1)) ∧ ∀ y ∈ Icc L 0, g y = (spRaw v s μ y : EReal) := by
    rcases le_or_gt (b (K + 1)) L with hKL | hLK
    · have hg_Icc : ∀ y ∈ Icc L 0, g y = (spRaw v s μ y : EReal) := fun y hy ↦
        hg_raw_of_pieces le_rfl hpieces y hy (le_trans (hb_anti (Nat.le_succ _)) (hKL.trans hy.1))
      have hd_le_L : d ≤ L := steepCutoff_le_of_antitone_tail hg_conc hg_norm hg_tw
        ⟨le_rfl, hL_neg.le⟩ fun z₁ hz₁ z₂ hz₂ hzz ↦ by
          dsimp only; rw [hg_Icc z₁ hz₁, hg_Icc z₂ hz₂, EReal.toReal_coe, EReal.toReal_coe]
          exact spRaw_sub_id_antitoneOn hv_pos hμ0 (hKL.trans hz₁.1) (hKL.trans hz₂.1) hzz
      exact ⟨by rw [le_antisymm hd_le_L hd_Icc.1, max_eq_left hKL], hg_Icc⟩
    · have hd_le_bK1 : d ≤ b (K + 1) := (hind_pieces K (Nat.le_succ K)).2 hLK.le le_rfl
      have hbK1_neg : b (K + 1) < 0 := hb_neg_of (K + 1) (Nat.succ_pos K)
      have hbK1_mem : b (K + 1) ∈ Icc L 0 ∩ Icc (b (K + 2)) (b (K + 1)) :=
        ⟨⟨hLK.le, hbK1_neg.le⟩, hb_anti (Nat.le_succ _), le_rfl⟩
      have hd_eq : d = b (K + 1) := by
        refine le_antisymm hd_le_bK1 (not_lt.1 fun hd_lt ↦ ?_)
        set z₀ : ℝ := max d (max L (b (K + 2)))
        have hz₀_lt : z₀ < b (K + 1) := max_lt hd_lt (max_lt hLK (by rw [hb_succ]; linarith))
        have hz₀_mem : z₀ ∈ Icc L 0 ∩ Icc (b (K + 2)) (b (K + 1)) :=
          ⟨⟨le_max_of_le_right (le_max_left _ _), (hz₀_lt.trans hbK1_neg).le⟩,
            le_max_of_le_right (le_max_right _ _), hz₀_lt.le⟩
        have hsp_gt : 1 < spSlope μ (K + 1) := by
          have h2 := (regimeIdxTwo_bounds hμ0).2; dsimp only [K]
          simp only [spSlope, Nat.lt_succ_self (regimeIdxTwo μ), ↓reduceIte]
          push_cast at h2 ⊢; linarith
        have hlt_slope : (g z₀).toReal - z₀ < (g (b (K + 1))).toReal - b (K + 1) := by
          rw [hpieces (K + 1) le_rfl z₀ hz₀_mem, hpieces (K + 1) le_rfl (b (K + 1)) hbK1_mem,
            EReal.toReal_coe, EReal.toReal_coe]
          linarith [spLine_sub_apply (v := v) (s := s) (μ := μ) (K + 1) (b (K + 1)) z₀,
            mul_pos (sub_pos.2 hsp_gt) (sub_pos.2 hz₀_lt)]
        linarith [lem_slope_toReal_sub_antitoneOn hg_conc hg_norm hg_tw
          ⟨le_max_left _ _, (hz₀_lt.trans hbK1_neg).le⟩ ⟨hd_le_bK1, hbK1_neg.le⟩ hz₀_lt.le]
      have hg_Icc : ∀ y ∈ Icc L 0, g y = (spRaw v s μ y : EReal) := fun y hy ↦ by
        rcases le_or_gt (b (K + 2)) y with hby | yhb
        · exact hg_raw_of_pieces le_rfl hpieces y hy hby
        · set x : ℝ := y + v
          have hxd : x < d := by rw [hd_eq]; dsimp only [x]; linarith [yhb, hb_succ (K + 1)]
          have hphi := phiOp_eq_of_lt_steepCutoff hμ0.le hg_conc hg_norm hg_tw hxd
          dsimp only at hphi
          have hxs : 0 ≤ s - x := by
            have : d < s := hd_eq ▸ (hb_anti (Nat.succ_pos K)).trans_lt
              (by simpa [b] using sub_lt_self s hv_pos)
            linarith
          have hgd : (g (steepCutoff g L)).toReal = spNode v s μ (K + 1) := by
            change (g d).toReal = _
            rw [hd_eq, hpieces (K + 1) le_rfl (b (K + 1)) hbK1_mem, EReal.toReal_coe]
            exact spLine_at_break_self v s μ (Nat.succ_pos K) (by omega)
          rw [h_eq_phi y hy, hphi, hgd, max_eq_left hxs, ← hv_1g,
            spRaw_eq_tail_of_le hv_pos hμ0 yhb.le]
          congr 1; dsimp only [K]; simp only [spLine, lt_irrefl, ↓reduceIte,
            spNode_succ (Nat.succ_pos (regimeIdxTwo μ))]
          change v + spNode v s μ (regimeIdxTwo μ + 1) - (d - x) - μ * (s - x) = _
          rw [hd_eq]; dsimp only [b, x, K]; push_cast; ring
      exact ⟨by rw [hd_eq, max_eq_right hLK.le], hg_Icc⟩
  obtain ⟨hd_eq, hg_Icc⟩ := hd_and_raw
  obtain ⟨m, hm_Ioo, hgm⟩ := exists_mem_Ioo_eq_gamma hγ0 hγ1 hμ0 hg_conc hg_norm hg_tw
  obtain ⟨_, hle_gamma, _⟩ := iSup_eq_gamma_of_isTravelingWave hγ0 hγ1 hμ0
    hg_conc hg_norm.hasCompactSupport hg_tw
  set m₀ : ℝ := s - ((k + 1 : ℕ) : ℝ) * v
  have hgm' : spRaw v s μ m = γ :=
    EReal.coe_eq_coe_iff.1 ((hg_Icc m ⟨hm_Ioo.1.le, hm_Ioo.2.le⟩).symm.trans hgm)
  have hgL : spRaw v s μ L = 0 := EReal.coe_eq_coe_iff.1
    ((hg_Icc L ⟨le_rfl, hL_neg.le⟩).symm.trans (isNormalizedWave_left_eq_zero hg_norm))
  have hm₀_mem : m₀ ∈ Icc L 0 := ⟨not_lt.1 fun hLm₀ ↦ by
      linarith [spRaw_antitoneOn_right hv_pos hμ0 hLm₀.le (hLm₀.trans hm_Ioo.1).le hm_Ioo.1.le],
    (hb_neg_of (k + 1) (Nat.succ_pos k)).le⟩
  have hm₀_eq_gamma : spRaw v s μ m₀ = γ := le_antisymm
    (EReal.coe_le_coe_iff.1 (hg_Icc m₀ hm₀_mem ▸ hle_gamma m₀))
    (hgm' ▸ (le_total m m₀).elim
      (fun h ↦ (spRaw_strictMonoOn_left hv_pos hμ0).monotoneOn h le_rfl h)
      (fun h ↦ spRaw_antitoneOn_right hv_pos hμ0 le_rfl h h))
  have hs_formula : s = semiPulledThreshold γ μ := by
    have hkK1 : k + 1 ≤ K + 1 := Nat.add_le_add_right (regimeIdx_le_regimeIdxTwo hμ0) 1
    rw [spRaw_eq_line_of_mem_Icc hv_pos hμ0 hkK1 ⟨hb_anti (Nat.le_succ _), le_rfl⟩,
      spLine_at_break_self v s μ (Nat.le_add_left 1 k) (Nat.le_trans hkK1 (Nat.le_succ _)),
      spNode_closed, hv_1g] at hm₀_eq_gamma
    rw [semiPulledThreshold_def]; dsimp only [k] at hm₀_eq_gamma ⊢; push_cast at hm₀_eq_gamma ⊢
    linarith
  have hcrit : criticalGamma μ < γ := by
    rw [← semiPulledThreshold_lt_speed_iff hμ0 hμ1, ← hs_formula, ← hv_eq]; exact hsv
  have hraw_eq : spRaw v s μ = semiPulledRaw γ μ := by rw [hv_eq, hs_formula]; rfl
  have hraw0 : semiPulledRaw γ μ 0 = 0 := hraw_eq ▸ EReal.coe_eq_coe_iff.1
    ((hg_Icc 0 ⟨hL_neg.le, le_rfl⟩).symm.trans (isNormalizedWave_right_eq_zero hg_norm))
  obtain ⟨_, hnonneg_iff⟩ := support_iff_Ioo_Icc_of_root_peak (semiPulledRaw_isConcave γ μ)
    hm_Ioo.1 hm_Ioo.2 (hraw_eq ▸ hgL) hraw0 (by linarith [hraw_eq ▸ hgm'])
  have hL_eq : L = semiPulledLeftEdge γ μ := by
    rw [semiPulledLeftEdge_apply,
      show {x : ℝ | 0 ≤ semiPulledRaw γ μ x} = Icc L 0 from Set.ext hnonneg_iff,
      csInf_Icc hL_neg.le]
  have hg_all : ∀ x : ℝ, g x = semiPulledWave γ μ x := fun x ↦ by
    by_cases hx : x ∈ Icc L 0
    · rw [hg_Icc x hx, hraw_eq, semiPulledWave_apply, piProj_coe_of_nonneg ((hnonneg_iff x).2 hx)]
    · rw [((isNormalizedWave_def g L).1 hg_norm).2.2.2 x hx, semiPulledWave_apply,
        piProj_coe_of_neg (not_le.1 (mt (hnonneg_iff x).1 hx))]
  exact ⟨hv_eq, hs_formula, hcrit, hL_eq,
    by dsimp only [b] at hd_eq; rw [hd_eq, hs_formula, hv_eq], hg_all⟩

/-- Integral representation corollary for any semi-pulled traveling wave (`prop:sem`). -/
theorem prop_sem_integral_eq {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ) (hμ1 : μ ≠ 1)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (hsv : phenoThreshold γ μ g < v) :
    (∀ x ∈ Icc L 0, (g x).toReal = ∫ y in (0 : ℝ)..x, semiPulledSlope γ μ y) ∧
    (∀ x : ℝ, g x = piProj ((∫ y in (0 : ℝ)..x, semiPulledSlope γ μ y : ℝ) : EReal)) ∧
    (∀ x ∈ Icc L 0, (g x).toReal = -(∫ y in x..0, semiPulledSlope γ μ y)) ∧
    (∀ x : ℝ, g x = piProj ((-(∫ y in x..0, semiPulledSlope γ μ y) : ℝ) : EReal)) := by
  obtain ⟨_, _, hcrit, hL_eq, _, hg_all⟩ := prop_sem hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hsv
  simpa only [hg_all, hL_eq] using semiPulledWave_integral_eq hγ0 hγ1 hμ0 hμ1 hcrit

/-- Piecewise differentiability corollary for any semi-pulled traveling wave (`prop:sem`). -/
theorem prop_sem_hasDerivAt {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ) (hμ1 : μ ≠ 1)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (hsv : phenoThreshold γ μ g < v) :
    (∀ x ∈ Ioo (phenoThreshold γ μ g - v) 0 ∩ Ioo L 0,
      HasDerivAt (fun t : ℝ ↦ (g t).toReal) (-1) x) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ regimeIdxTwo μ + 1 →
      ∀ x ∈ Ioo (phenoThreshold γ μ g - ((j + 1 : ℕ) : ℝ) * v)
          (phenoThreshold γ μ g - (j : ℝ) * v) ∩ Ioo L 0,
        HasDerivAt (fun t : ℝ ↦ (g t).toReal) ((j : ℝ) * μ - 1) x) ∧
    (L < phenoThreshold γ μ g - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * v →
      ∀ x ∈ Ioo L (phenoThreshold γ μ g - ((regimeIdxTwo μ + 2 : ℕ) : ℝ) * v),
        HasDerivAt (fun t : ℝ ↦ (g t).toReal) (1 + μ) x) := by
  obtain ⟨hv_eq, hs_eq, hcrit, hL_eq, _, hg_all⟩ :=
    prop_sem hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hsv
  have hfn := funext fun t ↦ congrArg EReal.toReal (hg_all t)
  rw [hfn, hv_eq, hs_eq, hL_eq]; exact semiPulledWave_hasDerivAt hγ0 hγ1 hμ0 hμ1 hcrit

end Papers.arxiv_2503_21849

end
