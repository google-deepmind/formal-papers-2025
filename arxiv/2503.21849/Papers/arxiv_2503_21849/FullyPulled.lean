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
# Fully-Pulled Traveling Waves: Explicit Construction, Existence, and Characterization

This module formalizes the fully-pulled regime ($\gamma \le \gamma_c(\mu)$, $v \le s$) of
Section S.3 of `arXiv:2503.21849v2` under standard Lean axioms. We construct the explicit
piecewise linear concave profile `fullyPulledWave γ μ`, establish its support, peak, integral,
and differentiability properties, prove that it defines a normalized concave traveling wave with
speed `fullyPulledSpeed γ μ` and phenotypic threshold `fullyPulledThreshold γ μ` whenever
$0 < \gamma \le \gamma_c(\mu)$ and $0 < \mu < 1$, and prove the characterization result
`prop_ful`.

## Main declarations

- `Papers.arxiv_2503_21849.fullyPulledNode`,
  `Papers.arxiv_2503_21849.fullyPulledLine`,
  `Papers.arxiv_2503_21849.fullyPulledRaw`,
  `Papers.arxiv_2503_21849.fullyPulledWave`,
  `Papers.arxiv_2503_21849.fullyPulledLeftEdge`,
  `Papers.arxiv_2503_21849.fullyPulledSlope`: explicit piecewise linear fully-pulled wave,
  left edge, and slope function.
- `Papers.arxiv_2503_21849.fullyPulledRaw_isConcave`,
  `Papers.arxiv_2503_21849.fullyPulledRaw_eq_line_of_mem_Icc`,
  `Papers.arxiv_2503_21849.fullyPulledRaw_eq_of_nonneg`,
  `Papers.arxiv_2503_21849.fullyPulledRaw_eq_of_le`,
  `Papers.arxiv_2503_21849.fullyPulledRaw_at_peak`,
  `Papers.arxiv_2503_21849.fullyPulledRaw_leftEdge_bounds`: structural properties of
  `fullyPulledRaw`.
- `Papers.arxiv_2503_21849.fullyPulledWave_integral_eq`,
  `Papers.arxiv_2503_21849.fullyPulledWave_hasDerivAt`: integral representation and piecewise
  derivatives.
- `Papers.arxiv_2503_21849.fullyPulledWave_isTravelingWave`: existence of the fully-pulled
  traveling wave for `γ ≤ criticalGamma μ`.
- `Papers.arxiv_2503_21849.prop_ful`: characterization of fully-pulled traveling waves
  (`v ≤ phenoThreshold γ μ g`, covering the strict `v < s` hypothesis of `v2`).

## Source correspondence

Corresponds to `luckyArXiv.tex`, Section S.3:
- `\eqref{eq: gint}` (line 1014), `\eqref{eq: slopeFully}` (line 1020):
  `fullyPulledWave_integral_eq`, `fullyPulledWave_hasDerivAt` (using the sharp integral sign
  `piProj ((∫ y in 0..x, fullyPulledSlope γ μ y : ℝ) : EReal)`).
- `\label{prop:ful}` (lines 1153–1209): `prop_ful` and `fullyPulledWave_isTravelingWave`
  (in `v2`, `prop:ful` states `v < s`, and our Lean proof covers the stronger `v ≤ s`).
-/

public section

namespace Papers.arxiv_2503_21849

open Set MeasureTheory

/-! ### 1. Explicit Fully-Pulled Piecewise Linear Construction -/

/-- Node height `g(-j * v)` at knot `-j * v` (`j : ℕ`) for the fully-pulled wave. -/
noncomputable def fullyPulledNode (γ μ : ℝ) (j : ℕ) : ℝ :=
  let v := fullyPulledSpeed γ μ
  v * ((j : ℝ) - μ * ((j : ℝ) * ((j : ℝ) + 1) / 2))

/-- Definitional expansion of `fullyPulledNode`. -/
theorem fullyPulledNode_def (γ μ : ℝ) :
    fullyPulledNode γ μ = fun j : ℕ ↦
      fullyPulledSpeed γ μ * ((j : ℝ) - μ * ((j : ℝ) * ((j : ℝ) + 1) / 2)) := by rfl

/-- Pointwise evaluation of `fullyPulledNode`. -/
@[simp]
theorem fullyPulledNode_apply (γ μ : ℝ) (j : ℕ) :
    fullyPulledNode γ μ j =
      fullyPulledSpeed γ μ * ((j : ℝ) - μ * ((j : ℝ) * ((j : ℝ) + 1) / 2)) := by rfl

/-- Affine piece of index `j ≥ 1` with slope `j * μ - 1` passing through `-((j - 1) * v)`. -/
noncomputable def fullyPulledLine (γ μ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  fullyPulledNode γ μ (j - 1) +
    ((j : ℝ) * μ - 1) * (x + ((j - 1 : ℕ) : ℝ) * fullyPulledSpeed γ μ)

/-- Definitional expansion of `fullyPulledLine`. -/
theorem fullyPulledLine_def (γ μ : ℝ) (j : ℕ) :
    fullyPulledLine γ μ j = fun x : ℝ ↦
      fullyPulledNode γ μ (j - 1) +
        ((j : ℝ) * μ - 1) * (x + ((j - 1 : ℕ) : ℝ) * fullyPulledSpeed γ μ) := by rfl

/-- Pointwise evaluation of `fullyPulledLine`. -/
@[simp]
theorem fullyPulledLine_apply (γ μ : ℝ) (j : ℕ) (x : ℝ) :
    fullyPulledLine γ μ j x =
      fullyPulledNode γ μ (j - 1) +
        ((j : ℝ) * μ - 1) * (x + ((j - 1 : ℕ) : ℝ) * fullyPulledSpeed γ μ) := by rfl

/-- Pre-truncation concave piecewise linear fully-pulled envelope. -/
noncomputable def fullyPulledRaw (γ μ x : ℝ) : ℝ :=
  (Finset.Icc 1 (max 1 (regimeIdxTwo μ))).inf'
    (Finset.nonempty_Icc.mpr (le_max_left 1 _))
    (fun j ↦ fullyPulledLine γ μ j x)

/-- Definitional expansion of `fullyPulledRaw`. -/
theorem fullyPulledRaw_def (γ μ : ℝ) :
    fullyPulledRaw γ μ = fun x : ℝ ↦
      (Finset.Icc 1 (max 1 (regimeIdxTwo μ))).inf'
        (Finset.nonempty_Icc.mpr (le_max_left 1 _))
        (fun j ↦ fullyPulledLine γ μ j x) := by rfl

/-- Pointwise evaluation of `fullyPulledRaw`. -/
@[simp]
theorem fullyPulledRaw_apply (γ μ x : ℝ) :
    fullyPulledRaw γ μ x =
      (Finset.Icc 1 (max 1 (regimeIdxTwo μ))).inf'
        (Finset.nonempty_Icc.mpr (le_max_left 1 _))
        (fun j ↦ fullyPulledLine γ μ j x) := by rfl

/-- Truncated extended-real fully-pulled wave profile `piProj ∘ fullyPulledRaw`. -/
noncomputable def fullyPulledWave (γ μ x : ℝ) : EReal :=
  piProj (fullyPulledRaw γ μ x : EReal)

/-- Definitional expansion of `fullyPulledWave`. -/
theorem fullyPulledWave_def (γ μ : ℝ) :
    fullyPulledWave γ μ = fun x : ℝ ↦ piProj (fullyPulledRaw γ μ x : EReal) := by rfl

/-- Pointwise evaluation of `fullyPulledWave`. -/
@[simp]
theorem fullyPulledWave_apply (γ μ x : ℝ) :
    fullyPulledWave γ μ x = piProj (fullyPulledRaw γ μ x : EReal) := by rfl

/-- Left edge `L` of the nonnegative support of `fullyPulledRaw γ μ`. -/
noncomputable def fullyPulledLeftEdge (γ μ : ℝ) : ℝ :=
  sInf {x : ℝ | 0 ≤ fullyPulledRaw γ μ x}

/-- Definitional expansion of `fullyPulledLeftEdge`. -/
theorem fullyPulledLeftEdge_def :
    fullyPulledLeftEdge = fun γ μ : ℝ ↦ sInf {x : ℝ | 0 ≤ fullyPulledRaw γ μ x} := by rfl

/-- Pointwise evaluation of `fullyPulledLeftEdge`. -/
@[simp]
theorem fullyPulledLeftEdge_apply (γ μ : ℝ) :
    fullyPulledLeftEdge γ μ = sInf {x : ℝ | 0 ≤ fullyPulledRaw γ μ x} := by rfl

/-- Piecewise constant slope function for the fully-pulled profile. -/
noncomputable def fullyPulledSlope (γ μ x : ℝ) : ℝ :=
  let K' := max 1 (regimeIdxTwo μ)
  let v := fullyPulledSpeed γ μ
  if 0 < x then -1
  else if x ≤ -(K' : ℝ) * v then (K' : ℝ) * μ - 1
  else if 0 < v then ((min K' (Nat.floor ((-x) / v) + 1) : ℕ) : ℝ) * μ - 1
  else (K' : ℝ) * μ - 1

/-- Definitional expansion of `fullyPulledSlope`. -/
theorem fullyPulledSlope_def (γ μ : ℝ) :
    fullyPulledSlope γ μ = fun x : ℝ ↦
      let K' := max 1 (regimeIdxTwo μ)
      let v := fullyPulledSpeed γ μ
      if 0 < x then -1
      else if x ≤ -(K' : ℝ) * v then (K' : ℝ) * μ - 1
      else if 0 < v then ((min K' (Nat.floor ((-x) / v) + 1) : ℕ) : ℝ) * μ - 1
      else (K' : ℝ) * μ - 1 := by rfl

/-- Pointwise evaluation of `fullyPulledSlope`. -/
@[simp]
theorem fullyPulledSlope_apply (γ μ x : ℝ) :
    fullyPulledSlope γ μ x =
      let K' := max 1 (regimeIdxTwo μ)
      let v := fullyPulledSpeed γ μ
      if 0 < x then -1
      else if x ≤ -(K' : ℝ) * v then (K' : ℝ) * μ - 1
      else if 0 < v then ((min K' (Nat.floor ((-x) / v) + 1) : ℕ) : ℝ) * μ - 1
      else (K' : ℝ) * μ - 1 := by rfl

/-! ### 2. Parameterized Envelope Helpers (`fpNode`, `fpLine`, `fpRaw`) -/

private noncomputable def fpNode (v μ : ℝ) (j : ℕ) : ℝ :=
  v * ((j : ℝ) - μ * ((j : ℝ) * ((j : ℝ) + 1) / 2))

private noncomputable def fpLine (v μ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  fpNode v μ (j - 1) + ((j : ℝ) * μ - 1) * (x + ((j - 1 : ℕ) : ℝ) * v)

private noncomputable def fpRaw (v μ x : ℝ) : ℝ :=
  (Finset.Icc 1 (max 1 (regimeIdxTwo μ))).inf'
    (Finset.nonempty_Icc.mpr (le_max_left 1 _))
    (fun j ↦ fpLine v μ j x)

private lemma fullyPulledLine_eq_fpLine (γ μ : ℝ) (j : ℕ) (x : ℝ) :
    fullyPulledLine γ μ j x = fpLine (fullyPulledSpeed γ μ) μ j x := by rfl

private lemma fullyPulledRaw_eq_fpRaw (γ μ x : ℝ) :
    fullyPulledRaw γ μ x = fpRaw (fullyPulledSpeed γ μ) μ x := by rfl

private lemma fpNode_zero (v μ : ℝ) : fpNode v μ 0 = 0 := by simp [fpNode]

private lemma fpNode_succ (v μ : ℝ) (j : ℕ) :
    fpNode v μ (j + 1) = fpNode v μ j + (1 - ((j : ℝ) + 1) * μ) * v := by
  simp only [fpNode, Nat.cast_add, Nat.cast_one]; ring

private lemma fpNode_eq_factor (v μ : ℝ) (j : ℕ) :
    fpNode v μ j = v * ((j : ℝ) / 2) * (2 - ((j : ℝ) + 1) * μ) := by
  simp only [fpNode]; ring

private lemma fpLine_one (v μ x : ℝ) : fpLine v μ 1 x = (μ - 1) * x := by
  simp [fpLine, fpNode_zero]

private lemma fpLine_at_left (v μ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    fpLine v μ j (-(j : ℝ) * v) = fpNode v μ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [fpLine, Nat.succ_sub_one, Nat.cast_succ]
  rw [fpNode_succ]; ring

private lemma fpLine_succ_sub (v μ : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    fpLine v μ (j + 1) x - fpLine v μ j x = μ * (x + (j : ℝ) * v) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [fpLine, Nat.succ_sub_one, fpNode, Nat.cast_succ]; ring

private lemma fpLine_shift (v μ : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    fpLine v μ (j + 1) (x - v) = fpLine v μ j x + (1 - μ) * v + μ * x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [fpLine, Nat.succ_sub_one, fpNode, Nat.cast_succ]; ring

private lemma two_le_regimeIdxTwo {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    2 ≤ regimeIdxTwo μ := by
  rw [regimeIdxTwo_def]
  have hlt : (2 : ℝ) < 2 / μ := (lt_div_iff₀ hμ0).mpr (by linarith)
  have hle : (2 : ℤ) ≤ ⌊2 / μ⌋ := Int.le_floor.mpr (by exact_mod_cast hlt.le)
  omega

private lemma regimeIdx_succ_le_regimeIdxTwo {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    regimeIdx μ + 1 ≤ regimeIdxTwo μ := by
  obtain ⟨hk_le, _⟩ := regimeIdx_bounds hμ0
  have hdiv : ((regimeIdx μ : ℝ) + 1) < 2 / μ := (lt_div_iff₀ hμ0).2 (by linarith)
  have hle : ((regimeIdx μ + 1 : ℕ) : ℤ) ≤ ⌊2 / μ⌋ := Int.le_floor.mpr (by exact_mod_cast hdiv.le)
  rw [regimeIdxTwo_def]; omega

private lemma one_lt_regimeIdxTwo_mul {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    1 < (regimeIdxTwo μ : ℝ) * μ := by
  obtain ⟨_, hK_gt⟩ := regimeIdxTwo_bounds hμ0; linarith

private lemma fullyPulledSpeed_pos_of {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    0 < fullyPulledSpeed γ μ := by
  obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ1
  rw [fullyPulledSpeed_def]; positivity

private lemma fpRaw_concaveOn (v μ : ℝ) : ConcaveOn ℝ univ (fpRaw v μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, fpRaw]
  refine Finset.le_inf' _ _ fun j hj ↦ ?_
  have hxj : fpRaw v μ x ≤ fpLine v μ j x := Finset.inf'_le _ hj
  have hyj : fpRaw v μ y ≤ fpLine v μ j y := Finset.inf'_le _ hj
  dsimp only [fpRaw] at hxj hyj
  have hlin : a * fpLine v μ j x + b * fpLine v μ j y = fpLine v μ j (a * x + b * y) := by
    have hconst : fpNode v μ (j - 1) + ((j : ℝ) * μ - 1) * ((j - 1 : ℕ) : ℝ) * v =
        (a + b) * (fpNode v μ (j - 1) + ((j : ℝ) * μ - 1) * ((j - 1 : ℕ) : ℝ) * v) := by
      rw [hab, one_mul]
    simp only [fpLine]; linarith
  nlinarith [mul_le_mul_of_nonneg_left hxj ha, mul_le_mul_of_nonneg_left hyj hb]

private lemma fpRaw_le_fpLine (v μ : ℝ) {j : ℕ} (hj1 : 1 ≤ j)
    (hjK : j ≤ max 1 (regimeIdxTwo μ)) (x : ℝ) :
    fpRaw v μ x ≤ fpLine v μ j x :=
  Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hj1, hjK⟩)

private lemma fpLine_mono_right {v μ : ℝ} (hμ : 0 ≤ μ) (hv : 0 ≤ v) {j i : ℕ}
    (hj1 : 1 ≤ j) (hji : j ≤ i) {x : ℝ} (hx : -(j : ℝ) * v ≤ x) :
    fpLine v μ j x ≤ fpLine v μ i x := by
  induction hji with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm1 : 1 ≤ m := hj1.trans hm
    have hmj : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hxm : -(m : ℝ) * v ≤ x := by nlinarith
    have hsub := fpLine_succ_sub v μ hm1 x
    have hnonneg : 0 ≤ μ * (x + (m : ℝ) * v) := mul_nonneg hμ (by linarith)
    linarith

private lemma fpLine_mono_left {v μ : ℝ} (hμ : 0 ≤ μ) (hv : 0 ≤ v) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) {x : ℝ} (hx : x ≤ -((j - 1 : ℕ) : ℝ) * v) :
    fpLine v μ j x ≤ fpLine v μ i x := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm1 : 1 ≤ m := hi1.trans hm
    have hxm : x ≤ -(m : ℝ) * v := by
      have hm_real : (m : ℝ) ≤ ((m + 1 - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      nlinarith
    have hsub := fpLine_succ_sub v μ hm1 x
    have hnonpos : μ * (x + (m : ℝ) * v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)
    have hx' : x ≤ -((m - 1 : ℕ) : ℝ) * v := by
      have hm_real : ((m - 1 : ℕ) : ℝ) ≤ ((m + 1 - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      nlinarith
    exact le_trans (by linarith) (ih hx')

private lemma fpRaw_eq_line_of_mem_Icc {v μ : ℝ} (hμ : 0 ≤ μ) (hv : 0 ≤ v) {j : ℕ}
    (hj1 : 1 ≤ j) (hjK : j ≤ max 1 (regimeIdxTwo μ)) {x : ℝ}
    (hx : x ∈ Icc (-(j : ℝ) * v) (-((j - 1 : ℕ) : ℝ) * v)) :
    fpRaw v μ x = fpLine v μ j x := by
  refine le_antisymm (fpRaw_le_fpLine v μ hj1 hjK x) (Finset.le_inf' _ _ fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi
  rcases le_total i j with hij | hji
  · exact fpLine_mono_left hμ hv hi.1 hij hx.2
  · exact fpLine_mono_right hμ hv hj1 hji hx.1

private lemma fpRaw_eq_of_nonneg {v μ : ℝ} (hμ : 0 ≤ μ) (hv : 0 ≤ v) {x : ℝ} (hx : 0 ≤ x) :
    fpRaw v μ x = (μ - 1) * x := by
  rw [← fpLine_one v μ x]
  refine le_antisymm (fpRaw_le_fpLine v μ le_rfl (le_max_left 1 _) x)
    (Finset.le_inf' _ _ fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi
  exact fpLine_mono_right hμ hv le_rfl hi.1 (by nlinarith)

private lemma fpRaw_eq_of_le {v μ : ℝ} (hμ : 0 ≤ μ) (hv : 0 ≤ v) {x : ℝ}
    (hx : x ≤ -((max 1 (regimeIdxTwo μ) : ℕ) : ℝ) * v) :
    fpRaw v μ x = fpLine v μ (max 1 (regimeIdxTwo μ)) x := by
  set K' : ℕ := max 1 (regimeIdxTwo μ)
  refine le_antisymm (fpRaw_le_fpLine v μ (le_max_left 1 _) le_rfl x)
    (Finset.le_inf' _ _ fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi
  have hK_pred : ((K' - 1 : ℕ) : ℝ) ≤ (K' : ℝ) := Nat.cast_le.mpr (Nat.sub_le K' 1)
  exact fpLine_mono_left hμ hv hi.1 hi.2 (by nlinarith)

private lemma finset_inf'_add (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℝ) (c : ℝ) :
    s.inf' hs f + c = s.inf' hs (fun j ↦ f j + c) := by
  refine le_antisymm (Finset.le_inf' _ _ fun j hj ↦ add_le_add (Finset.inf'_le f hj) le_rfl) ?_
  obtain ⟨j, hj, hj_min⟩ := Finset.exists_mem_eq_inf' hs f
  rw [hj_min]; exact Finset.inf'_le (fun i ↦ f i + c) hj

private lemma fpRaw_mono_add_id {v μ : ℝ} (hμ : 0 ≤ μ) :
    Monotone (fun y : ℝ ↦ fpRaw v μ y + y) := by
  intro x y hxy
  dsimp only [fpRaw]
  rw [finset_inf'_add _ _ _ x, finset_inf'_add _ _ _ y]
  refine Finset.le_inf' _ _ fun j hj ↦ ?_
  refine (Finset.inf'_le (fun i ↦ fpLine v μ i x + x) hj).trans ?_
  simp only [fpLine]
  have hj_nonneg : 0 ≤ (j : ℝ) * μ := mul_nonneg (Nat.cast_nonneg j) hμ
  nlinarith

private lemma fpRaw_anti_sub_id {v μ : ℝ} (hμ : 0 ≤ μ) (hK : (regimeIdxTwo μ : ℝ) * μ ≤ 2)
    (hμ2 : μ ≤ 2) :
    Antitone (fun y : ℝ ↦ fpRaw v μ y - y) := by
  intro x y hxy
  dsimp only [fpRaw]
  simp only [sub_eq_add_neg, finset_inf'_add]
  refine Finset.le_inf' _ _ fun j hj ↦ ?_
  have hle := Finset.inf'_le (fun i ↦ fpLine v μ i y + -y) hj
  rw [Finset.mem_Icc] at hj
  refine le_trans hle ?_
  simp only [fpLine]
  have hj_le : (j : ℝ) * μ ≤ 2 := by
    rcases le_max_iff.1 hj.2 with h1 | hK'
    · have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast h1
      nlinarith
    · have hjK : (j : ℝ) ≤ (regimeIdxTwo μ : ℝ) := Nat.cast_le.mpr hK'
      nlinarith
  nlinarith

private lemma fpRaw_le_node_regimeIdx {v μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (y : ℝ) :
    fpRaw v μ y ≤ fpNode v μ (regimeIdx μ) := by
  set k := regimeIdx μ
  have hk1 : 1 ≤ k := one_le_regimeIdx_of_lt_one hμ0 hμ1
  have hkK : k + 1 ≤ max 1 (regimeIdxTwo μ) :=
    (regimeIdx_succ_le_regimeIdxTwo hμ0 hμ1).trans (le_max_right 1 _)
  obtain ⟨hk_le, hk_gt⟩ := regimeIdx_bounds hμ0
  by_cases hy : -(k : ℝ) * v ≤ y
  · refine (fpRaw_le_fpLine v μ hk1 (Nat.le_of_succ_le hkK) y).trans ?_
    rw [← fpLine_at_left v μ hk1]; simp only [fpLine]; nlinarith
  · have hy' : y ≤ -(k : ℝ) * v := le_of_not_ge hy
    refine (fpRaw_le_fpLine v μ (by omega : 1 ≤ k + 1) hkK y).trans ?_
    simp only [fpLine, Nat.add_sub_cancel]
    have hslope : 0 ≤ ((k + 1 : ℕ) : ℝ) * μ - 1 := by push_cast; linarith
    nlinarith

private lemma fpRaw_at_regimeIdx {v μ : ℝ} (hv : 0 ≤ v) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    fpRaw v μ (-(regimeIdx μ : ℝ) * v) = fpNode v μ (regimeIdx μ) := by
  set k := regimeIdx μ
  have hk1 : 1 ≤ k := one_le_regimeIdx_of_lt_one hμ0 hμ1
  have hkK : k ≤ max 1 (regimeIdxTwo μ) :=
    (Nat.le_of_succ_le (regimeIdx_succ_le_regimeIdxTwo hμ0 hμ1)).trans (le_max_right 1 _)
  have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  rw [fpRaw_eq_line_of_mem_Icc hμ0.le hv hk1 hkK ⟨le_rfl, by nlinarith⟩, fpLine_at_left v μ hk1]

private lemma fpRaw_leftEdge_char {v μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    let K := regimeIdxTwo μ
    let k := regimeIdx μ
    let L₀ := -((K - 1 : ℕ) : ℝ) * v - fpNode v μ (K - 1) / ((K : ℝ) * μ - 1)
    (-(K : ℝ) * v < L₀) ∧ L₀ ≤ -((K - 1 : ℕ) : ℝ) * v ∧ L₀ < -(k : ℝ) * v ∧
      fpRaw v μ L₀ = 0 ∧ sInf {x : ℝ | 0 ≤ fpRaw v μ x} = L₀ ∧
      (∀ x : ℝ, 0 < fpRaw v μ x ↔ x ∈ Ioo L₀ 0) ∧
      (∀ x : ℝ, 0 ≤ fpRaw v μ x ↔ x ∈ Icc L₀ 0) := by
  dsimp only
  set K := regimeIdxTwo μ
  set k := regimeIdx μ
  have hK2 : 2 ≤ K := two_le_regimeIdxTwo hμ0 hμ1
  have hK1 : 1 ≤ K := by omega
  have hmaxK : max 1 K = K := max_eq_right hK1
  obtain ⟨hK_le, hK_gt⟩ := regimeIdxTwo_bounds hμ0
  have hKμ_gt : 1 < (K : ℝ) * μ := one_lt_regimeIdxTwo_mul hμ0 hμ1
  have hslope_pos : 0 < (K : ℝ) * μ - 1 := by linarith
  have hnode_neg : fpNode v μ K < 0 := by
    rw [fpNode_eq_factor]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hnode_prev_nonneg : 0 ≤ fpNode v μ (K - 1) := by
    rw [fpNode_eq_factor]
    have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel hK1
    rw [hcast]; exact mul_nonneg (by positivity) (by linarith)
  set L₀ : ℝ := -((K - 1 : ℕ) : ℝ) * v - fpNode v μ (K - 1) / ((K : ℝ) * μ - 1)
  have hL₀_root : fpLine v μ K L₀ = 0 := by
    simp only [fpLine, L₀]
    have : -((K - 1 : ℕ) : ℝ) * v - fpNode v μ (K - 1) / ((K : ℝ) * μ - 1) +
        ((K - 1 : ℕ) : ℝ) * v = -(fpNode v μ (K - 1) / ((K : ℝ) * μ - 1)) := by ring
    rw [this, mul_neg, mul_div_cancel₀ _ hslope_pos.ne', add_neg_cancel]
  have hL₀_le_prev : L₀ ≤ -((K - 1 : ℕ) : ℝ) * v := by
    have hdiv : 0 ≤ fpNode v μ (K - 1) / ((K : ℝ) * μ - 1) :=
      div_nonneg hnode_prev_nonneg hslope_pos.le
    dsimp [L₀]; linarith
  have hK_lt_L₀ : -(K : ℝ) * v < L₀ := by
    have hval_left := fpLine_at_left v μ hK1
    have hdiff : fpLine v μ K L₀ - fpLine v μ K (-(K : ℝ) * v) =
        ((K : ℝ) * μ - 1) * (L₀ - (-(K : ℝ) * v)) := by simp only [fpLine]; ring
    rw [hL₀_root, hval_left, zero_sub] at hdiff; nlinarith
  have hL₀_mem : L₀ ∈ Icc (-(K : ℝ) * v) (-((K - 1 : ℕ) : ℝ) * v) := ⟨hK_lt_L₀.le, hL₀_le_prev⟩
  have hraw_L₀ : fpRaw v μ L₀ = 0 := by
    rw [fpRaw_eq_line_of_mem_Icc hμ0.le hv.le hK1 (hmaxK ▸ le_rfl) hL₀_mem, hL₀_root]
  have hraw_neg_of_lt_L₀ : ∀ x : ℝ, x < L₀ → fpRaw v μ x < 0 := by
    intro x hx
    by_cases hxK : x ≤ -(K : ℝ) * v
    · have hraw := fpRaw_eq_of_le hμ0.le hv.le (x := x) (by rw [hmaxK]; exact hxK)
      rw [hmaxK] at hraw; rw [hraw, ← hL₀_root]; simp only [fpLine]; nlinarith
    · have hx_mem : x ∈ Icc (-(K : ℝ) * v) (-((K - 1 : ℕ) : ℝ) * v) :=
        ⟨(not_le.1 hxK).le, hx.le.trans hL₀_le_prev⟩
      rw [fpRaw_eq_line_of_mem_Icc hμ0.le hv.le hK1 (hmaxK ▸ le_rfl) hx_mem, ← hL₀_root]
      simp only [fpLine]; nlinarith
  have hsInf : sInf {x : ℝ | 0 ≤ fpRaw v μ x} = L₀ := by
    refine IsLeast.csInf_eq ⟨by simp only [mem_ofPred_eq, hraw_L₀, le_rfl], fun x hx ↦ ?_⟩
    exact le_of_not_gt fun hlt ↦ absurd hx (not_le.2 (hraw_neg_of_lt_L₀ x hlt))
  have hk_succ_le : k + 1 ≤ K := regimeIdx_succ_le_regimeIdxTwo hμ0 hμ1
  have hpeak_pos : 0 < fpRaw v μ (-(k : ℝ) * v) := by
    rw [fpRaw_at_regimeIdx hv.le hμ0 hμ1, fpNode_eq_factor]
    obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ1; positivity
  have hk_lt_prev : L₀ < -(k : ℝ) * v := by
    have hk_real : (k : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hL₀_le_k : L₀ ≤ -(k : ℝ) * v := by nlinarith
    refine lt_of_le_of_ne hL₀_le_k fun heq ↦ ?_
    rw [← heq, hraw_L₀] at hpeak_pos; exact lt_irrefl 0 hpeak_pos
  have hk1 : 1 ≤ k := one_le_regimeIdx_of_lt_one hμ0 hμ1
  have hzero_val : fpRaw v μ 0 = 0 := by rw [fpRaw_eq_of_nonneg hμ0.le hv.le le_rfl, mul_zero]
  have hconc := fpRaw_concaveOn v μ
  have hpos_iff : ∀ x : ℝ, 0 < fpRaw v μ x ↔ x ∈ Ioo L₀ 0 := by
    intro x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hx_ge : L₀ ≤ x :=
        le_of_not_gt fun hlt ↦ absurd hx (not_lt.2 (hraw_neg_of_lt_L₀ x hlt).le)
      have hx_le : x ≤ 0 := by
        by_contra hgt
        rw [fpRaw_eq_of_nonneg hμ0.le hv.le (not_le.1 hgt).le] at hx; nlinarith
      refine ⟨lt_of_le_of_ne hx_ge (fun h ↦ by rw [← h, hraw_L₀] at hx; exact lt_irrefl 0 hx),
        lt_of_le_of_ne hx_le (fun h ↦ by rw [h, hzero_val] at hx; exact lt_irrefl 0 hx)⟩
    · rintro ⟨hxL, hx0⟩
      rcases le_total x (-(k : ℝ) * v) with hxk | hkx
      · set d := -(k : ℝ) * v - L₀
        set a := (-(k : ℝ) * v - x) / d
        set b := (x - L₀) / d
        have hd : 0 < d := sub_pos.2 hk_lt_prev
        have hb : 0 < b := div_pos (sub_pos.2 hxL) hd
        have hab : a + b = 1 := by
          dsimp [a, b, d]; rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
        have hcomb : a * L₀ + b * (-(k : ℝ) * v) = x := by
          dsimp [a, b, d]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring
        have hc := hconc.2 (mem_univ L₀) (mem_univ (-(k : ℝ) * v))
          (div_nonneg (sub_nonneg.2 hxk) hd.le) hb.le hab
        simp only [smul_eq_mul] at hc
        rw [hcomb, hraw_L₀, mul_zero, zero_add] at hc
        exact (mul_pos hb hpeak_pos).trans_le hc
      · set d := (k : ℝ) * v
        set a := (-x) / d
        set b := (x + d) / d
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
        have hd : 0 < d := mul_pos hk_pos hv
        have ha : 0 < a := div_pos (neg_pos.2 hx0) hd
        have hab : a + b = 1 := by
          dsimp [a, b, d]; rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
        have hcomb : a * (-(k : ℝ) * v) + b * 0 = x := by
          dsimp [a, b, d]; rw [mul_zero, add_zero, div_mul_eq_mul_div, div_eq_iff hd.ne']; ring
        have hc := hconc.2 (mem_univ (-(k : ℝ) * v)) (mem_univ (0 : ℝ))
          ha.le (div_nonneg (by linarith : 0 ≤ x + d) hd.le) hab
        simp only [smul_eq_mul] at hc
        rw [hcomb, hzero_val, mul_zero, add_zero] at hc
        exact (mul_pos ha hpeak_pos).trans_le hc
  have hnonneg_iff : ∀ x : ℝ, 0 ≤ fpRaw v μ x ↔ x ∈ Icc L₀ 0 := by
    intro x
    refine ⟨fun hx ↦ ⟨le_of_not_gt fun h ↦ absurd hx (not_le.2 (hraw_neg_of_lt_L₀ x h)), ?_⟩, ?_⟩
    · by_contra hgt
      rw [fpRaw_eq_of_nonneg hμ0.le hv.le (not_le.1 hgt).le] at hx; nlinarith
    · rintro ⟨hxL, hx0⟩
      rcases eq_or_lt_of_le hxL with rfl | hgtL
      · exact hraw_L₀.ge
      · rcases eq_or_lt_of_le hx0 with rfl | hlt0
        · exact hzero_val.ge
        · exact ((hpos_iff x).2 ⟨hgtL, hlt0⟩).le
  exact ⟨hK_lt_L₀, hL₀_le_prev, hk_lt_prev, hraw_L₀, hsInf, hpos_iff, hnonneg_iff⟩

/-! ### 3. Public Properties of `fullyPulledRaw` and `fullyPulledWave` -/

/-- `fullyPulledRaw γ μ` is globally concave on `ℝ`. -/
theorem fullyPulledRaw_isConcave (γ μ : ℝ) : ConcaveOn ℝ univ (fullyPulledRaw γ μ) :=
  fpRaw_concaveOn (fullyPulledSpeed γ μ) μ

/-- For `0 < γ`, `0 < μ < 1`, and `1 ≤ j ≤ K`, `fullyPulledRaw γ μ` agrees with
`fullyPulledLine γ μ j` on `[-j * v, -(j - 1) * v]`. -/
theorem fullyPulledRaw_eq_line_of_mem_Icc {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ regimeIdxTwo μ) {x : ℝ}
    (hx : x ∈ Icc (-(j : ℝ) * fullyPulledSpeed γ μ)
      (-((j - 1 : ℕ) : ℝ) * fullyPulledSpeed γ μ)) :
    fullyPulledRaw γ μ x = fullyPulledLine γ μ j x :=
  fpRaw_eq_line_of_mem_Icc hμ0.le (fullyPulledSpeed_pos_of hγ hμ0 hμ1).le hj1
    (hjK.trans (le_max_right 1 _)) hx

/-- For `0 < γ`, `0 < μ < 1`, and `0 ≤ x`, `fullyPulledRaw γ μ x = (μ - 1) * x`. -/
theorem fullyPulledRaw_eq_of_nonneg {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {x : ℝ} (hx : 0 ≤ x) :
    fullyPulledRaw γ μ x = (μ - 1) * x :=
  fpRaw_eq_of_nonneg hμ0.le (fullyPulledSpeed_pos_of hγ hμ0 hμ1).le hx

/-- For `0 < γ`, `0 < μ < 1`, and `x ≤ -K * v`, `fullyPulledRaw γ μ` agrees with
`fullyPulledLine γ μ K`. -/
theorem fullyPulledRaw_eq_of_le {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {x : ℝ} (hx : x ≤ -(regimeIdxTwo μ : ℝ) * fullyPulledSpeed γ μ) :
    fullyPulledRaw γ μ x = fullyPulledLine γ μ (regimeIdxTwo μ) x := by
  have hK1 : 1 ≤ regimeIdxTwo μ := le_trans (by norm_num) (two_le_regimeIdxTwo hμ0 hμ1)
  have hmax : max 1 (regimeIdxTwo μ) = regimeIdxTwo μ := max_eq_right hK1
  have hv := (fullyPulledSpeed_pos_of hγ hμ0 hμ1).le
  have h := fpRaw_eq_of_le hμ0.le hv (x := x) (by rw [hmax]; exact hx)
  rw [fullyPulledRaw_eq_fpRaw, fullyPulledLine_eq_fpLine]
  rw [hmax] at h
  exact h

/-- Peak value of `fullyPulledRaw γ μ`: `fullyPulledRaw γ μ (-k * v) = γ`. -/
theorem fullyPulledRaw_at_peak {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    fullyPulledRaw γ μ (-(regimeIdx μ : ℝ) * fullyPulledSpeed γ μ) = γ := by
  have hv := (fullyPulledSpeed_pos_of hγ hμ0 hμ1).le
  have hraw : fullyPulledRaw γ μ (-(regimeIdx μ : ℝ) * fullyPulledSpeed γ μ) =
      fpNode (fullyPulledSpeed γ μ) μ (regimeIdx μ) := fpRaw_at_regimeIdx hv hμ0 hμ1
  rw [hraw, fpNode_eq_factor, fullyPulledSpeed_def]
  dsimp only
  obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ1
  field_simp [hk_pos.ne', hsub1.ne']

/-- Left-edge bounds, vanishing at `L`, strict positivity on `(L, 0)`, and nonnegativity on
`[L, 0]` for `fullyPulledRaw γ μ`. -/
theorem fullyPulledRaw_leftEdge_bounds {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    let v := fullyPulledSpeed γ μ
    let L := fullyPulledLeftEdge γ μ
    let k := regimeIdx μ
    let K := regimeIdxTwo μ
    (-(K : ℝ) * v < L) ∧ L ≤ -((K - 1 : ℕ) : ℝ) * v ∧ L < -(k : ℝ) * v ∧
      fullyPulledRaw γ μ L = 0 ∧
      (∀ x : ℝ, 0 < fullyPulledRaw γ μ x ↔ x ∈ Ioo L 0) ∧
      (∀ x : ℝ, 0 ≤ fullyPulledRaw γ μ x ↔ x ∈ Icc L 0) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, hsInf, h5, h6⟩ :=
    fpRaw_leftEdge_char (fullyPulledSpeed_pos_of hγ hμ0 hμ1) hμ0 hμ1
  have hL : fullyPulledLeftEdge γ μ =
      -((regimeIdxTwo μ - 1 : ℕ) : ℝ) * fullyPulledSpeed γ μ -
        fpNode (fullyPulledSpeed γ μ) μ (regimeIdxTwo μ - 1) /
          ((regimeIdxTwo μ : ℝ) * μ - 1) := by
    rw [fullyPulledLeftEdge_apply]
    simp_rw [fullyPulledRaw_eq_fpRaw]
    exact hsInf
  rw [hL]; exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma fullyPulledSlope_of_pos (γ μ : ℝ) {x : ℝ} (hx : 0 < x) :
    fullyPulledSlope γ μ x = -1 := by
  rw [fullyPulledSlope_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma fullyPulledSlope_of_mem_Ioc {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ regimeIdxTwo μ) {x : ℝ}
    (hx : x ∈ Ioc (-(j : ℝ) * fullyPulledSpeed γ μ)
      (-((j - 1 : ℕ) : ℝ) * fullyPulledSpeed γ μ)) :
    fullyPulledSlope γ μ x = (j : ℝ) * μ - 1 := by
  set v := fullyPulledSpeed γ μ
  set K := regimeIdxTwo μ
  have hv : 0 < v := fullyPulledSpeed_pos_of hγ hμ0 hμ1
  have hK1 : 1 ≤ K := le_trans (by norm_num) (two_le_regimeIdxTwo hμ0 hμ1)
  have hx0 : ¬ 0 < x := by
    have : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [hx.2]
  have hxK : ¬ x ≤ -(K : ℝ) * v := by
    have hjK_real : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
    nlinarith [hx.1]
  have hfloor : Nat.floor ((-x) / v) = j - 1 := by
    rw [Nat.floor_eq_iff (div_nonneg (by linarith [not_lt.1 hx0]) hv.le)]
    have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj1
    exact ⟨(le_div_iff₀ hv).2 (by linarith [hx.2]),
      (div_lt_iff₀ hv).2 (by rw [hcast]; linarith [hx.1])⟩
  rw [fullyPulledSlope_apply]
  dsimp only
  rw [max_eq_right hK1, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hxK), ite_eq_left_iff.mpr (fun h ↦ absurd hv h),
    hfloor, Nat.sub_add_cancel hj1, min_eq_right hjK]

private lemma fullyPulledSlope_of_le {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {x : ℝ} (hx : x ≤ -(regimeIdxTwo μ : ℝ) * fullyPulledSpeed γ μ) :
    fullyPulledSlope γ μ x = (regimeIdxTwo μ : ℝ) * μ - 1 := by
  set v := fullyPulledSpeed γ μ
  set K := regimeIdxTwo μ
  have hv : 0 < v := fullyPulledSpeed_pos_of hγ hμ0 hμ1
  have hK1 : 1 ≤ K := le_trans (by norm_num) (two_le_regimeIdxTwo hμ0 hμ1)
  have hKv : (0 : ℝ) < (K : ℝ) * v := by positivity
  have hx0 : ¬ 0 < x := by linarith
  rw [fullyPulledSlope_apply]
  dsimp only
  rw [max_eq_right hK1, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

private lemma intervalIntegral_eq_of_eqOn {f : ℝ → ℝ} {a b c : ℝ}
    (hf : EqOn (fun _ : ℝ ↦ c) f (uIoc a b)) :
    IntervalIntegrable f volume a b ∧ ∫ y in a..b, f y = (b - a) * c := by
  refine ⟨(intervalIntegrable_const (c := c)).congr hf, ?_⟩
  have hcongr : ∫ y in a..b, f y = ∫ _ in a..b, c :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ (hf hy).symm)
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]

private lemma fullyPulledSlope_integral_subinterval {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ regimeIdxTwo μ) {a b : ℝ} (hab : a ≤ b)
    (ha : -(j : ℝ) * fullyPulledSpeed γ μ ≤ a)
    (hb : b ≤ -((j - 1 : ℕ) : ℝ) * fullyPulledSpeed γ μ) :
    IntervalIntegrable (fullyPulledSlope γ μ) volume a b ∧
      ∫ y in a..b, fullyPulledSlope γ μ y =
        fullyPulledRaw γ μ b - fullyPulledRaw γ μ a := by
  set c : ℝ := (j : ℝ) * μ - 1
  have h_eq : EqOn (fun _ : ℝ ↦ c) (fullyPulledSlope γ μ) (uIoc a b) := fun y hy ↦ by
    rw [uIoc_of_le hab] at hy
    exact (fullyPulledSlope_of_mem_Ioc hγ hμ0 hμ1 hj1 hjK ⟨ha.trans_lt hy.1, hy.2.trans hb⟩).symm
  obtain ⟨hint, hval⟩ := intervalIntegral_eq_of_eqOn h_eq
  rw [fullyPulledRaw_eq_line_of_mem_Icc hγ hμ0 hμ1 hj1 hjK ⟨ha, hab.trans hb⟩,
    fullyPulledRaw_eq_line_of_mem_Icc hγ hμ0 hμ1 hj1 hjK ⟨ha.trans hab, hb⟩]
  have hdiff : fullyPulledLine γ μ j b - fullyPulledLine γ μ j a = (b - a) * c := by
    simp only [fullyPulledLine_apply, c]; ring
  exact ⟨hint, hval.trans hdiff.symm⟩

private lemma fullyPulledSlope_integral_nonpos {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {x : ℝ} (hx : x ≤ 0) :
    IntervalIntegrable (fullyPulledSlope γ μ) volume x 0 ∧
      ∫ y in x..(0 : ℝ), fullyPulledSlope γ μ y = -fullyPulledRaw γ μ x := by
  set v := fullyPulledSpeed γ μ
  set K := regimeIdxTwo μ
  have hv : 0 < v := fullyPulledSpeed_pos_of hγ hμ0 hμ1
  have h0 : fullyPulledRaw γ μ 0 = 0 := by
    rw [fullyPulledRaw_eq_of_nonneg hγ hμ0 hμ1 le_rfl, mul_zero]
  have hind : ∀ j : ℕ, j ≤ K → ∀ t : ℝ, -(j : ℝ) * v ≤ t → t ≤ 0 →
      IntervalIntegrable (fullyPulledSlope γ μ) volume t 0 ∧
        ∫ y in t..(0 : ℝ), fullyPulledSlope γ μ y = -fullyPulledRaw γ μ t := by
    intro j
    induction j with
    | zero =>
      intro _ t ht1 ht2
      simp only [Nat.cast_zero, neg_zero, zero_mul] at ht1
      have htz : t = 0 := le_antisymm ht2 ht1
      subst htz
      rw [intervalIntegral.integral_same, h0, neg_zero]
      exact ⟨IntervalIntegrable.refl, rfl⟩
    | succ m ih =>
      intro hmK t ht1 ht2
      have hm_le : m ≤ K := Nat.le_of_succ_le hmK
      by_cases htm : -(m : ℝ) * v ≤ t
      · exact ih hm_le t htm ht2
      · have htm_le : t ≤ -(m : ℝ) * v := (not_le.1 htm).le
        have hm_cast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        have hpart1 := fullyPulledSlope_integral_subinterval hγ hμ0 hμ1
          (Nat.succ_pos m) hmK htm_le ht1 (by rw [hm_cast])
        have hpart2 := ih hm_le (-(m : ℝ) * v) le_rfl
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg m)) hv.le)
        refine ⟨hpart1.1.trans hpart2.1, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hpart1.1 hpart2.1,
          hpart1.2, hpart2.2]; ring
  by_cases hxK : -(K : ℝ) * v ≤ x
  · exact hind K le_rfl x hxK hx
  · have hxK_le : x ≤ -(K : ℝ) * v := (not_le.1 hxK).le
    set c : ℝ := (K : ℝ) * μ - 1
    have h_eq : EqOn (fun _ : ℝ ↦ c) (fullyPulledSlope γ μ) (uIoc x (-(K : ℝ) * v)) :=
      fun y hy ↦ by
        rw [uIoc_of_le hxK_le] at hy
        exact (fullyPulledSlope_of_le hγ hμ0 hμ1 hy.2).symm
    obtain ⟨hint1, hval1⟩ := intervalIntegral_eq_of_eqOn h_eq
    have hdiff1 : fullyPulledRaw γ μ (-(K : ℝ) * v) - fullyPulledRaw γ μ x =
        (-(K : ℝ) * v - x) * c := by
      rw [fullyPulledRaw_eq_of_le hγ hμ0 hμ1 le_rfl, fullyPulledRaw_eq_of_le hγ hμ0 hμ1 hxK_le]
      simp only [fullyPulledLine_apply, c]; ring
    have hpart2 := hind K le_rfl (-(K : ℝ) * v) le_rfl
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg K)) hv.le)
    refine ⟨hint1.trans hpart2.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hpart2.1,
      hval1, hdiff1.symm, hpart2.2]; ring

/-- Integral representation of `fullyPulledWave γ μ` on `[L, 0]` and on all of `ℝ`. -/
theorem fullyPulledWave_integral_eq {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    let L := fullyPulledLeftEdge γ μ
    (∀ x ∈ Icc L 0,
      (fullyPulledWave γ μ x).toReal = ∫ y in (0 : ℝ)..x, fullyPulledSlope γ μ y) ∧
      (∀ x ∈ Icc L 0,
        (fullyPulledWave γ μ x).toReal = -∫ y in x..(0 : ℝ), fullyPulledSlope γ μ y) ∧
      (∀ x : ℝ,
        fullyPulledWave γ μ x =
          piProj ((∫ y in (0 : ℝ)..x, fullyPulledSlope γ μ y : ℝ) : EReal)) ∧
      (∀ x : ℝ,
        fullyPulledWave γ μ x =
          piProj ((-∫ y in x..(0 : ℝ), fullyPulledSlope γ μ y : ℝ) : EReal)) := by
  dsimp only
  obtain ⟨_, _, _, _, _, hnonneg⟩ := fullyPulledRaw_leftEdge_bounds hγ hμ0 hμ1
  have hneg_int : ∀ x : ℝ, x ≤ 0 →
      ∫ y in (0 : ℝ)..x, fullyPulledSlope γ μ y = fullyPulledRaw γ μ x := fun x hx ↦ by
    rw [intervalIntegral.integral_symm,
      (fullyPulledSlope_integral_nonpos hγ hμ0 hμ1 hx).2, neg_neg]
  have h1 : ∀ x ∈ Icc (fullyPulledLeftEdge γ μ) 0,
      (fullyPulledWave γ μ x).toReal = ∫ y in (0 : ℝ)..x, fullyPulledSlope γ μ y := fun x hx ↦ by
    rw [fullyPulledWave_apply, piProj_coe_of_nonneg ((hnonneg x).2 hx), EReal.toReal_coe,
      hneg_int x hx.2]
  have h2 : ∀ x ∈ Icc (fullyPulledLeftEdge γ μ) 0,
      (fullyPulledWave γ μ x).toReal = -∫ y in x..(0 : ℝ), fullyPulledSlope γ μ y := fun x hx ↦ by
    rw [h1 x hx, intervalIntegral.integral_symm]
  have h3 : ∀ x : ℝ,
      fullyPulledWave γ μ x =
        piProj ((∫ y in (0 : ℝ)..x, fullyPulledSlope γ μ y : ℝ) : EReal) := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [fullyPulledWave_apply, hneg_int x hx]
    · have h_eq : EqOn (fun _ : ℝ ↦ (-1 : ℝ)) (fullyPulledSlope γ μ) (uIoc 0 x) :=
        fun y hy ↦ by
          rw [uIoc_of_le hx.le] at hy
          exact (fullyPulledSlope_of_pos γ μ hy.1).symm
      obtain ⟨_, hint⟩ := intervalIntegral_eq_of_eqOn h_eq
      rw [sub_zero, mul_neg_one] at hint
      have hraw_neg : fullyPulledRaw γ μ x < 0 := by
        rw [fullyPulledRaw_eq_of_nonneg hγ hμ0 hμ1 hx.le]; nlinarith
      rw [fullyPulledWave_apply, hint, piProj_coe_of_neg hraw_neg,
        piProj_coe_of_neg (neg_neg_iff_pos.2 hx)]
  refine ⟨h1, h2, h3, fun x ↦ ?_⟩
  rw [h3 x, intervalIntegral.integral_symm 0 x, neg_neg]

/-- Piecewise derivative `HasDerivAt` of `t ↦ (fullyPulledWave γ μ t).toReal` on each
subinterval `(-j * v, -(j - 1) * v) ∩ (L, 0)`. -/
theorem fullyPulledWave_hasDerivAt {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ regimeIdxTwo μ) {x : ℝ}
    (hx : x ∈ Ioo (-(j : ℝ) * fullyPulledSpeed γ μ)
      (-((j - 1 : ℕ) : ℝ) * fullyPulledSpeed γ μ) ∩ Ioo (fullyPulledLeftEdge γ μ) 0) :
    HasDerivAt (fun t ↦ (fullyPulledWave γ μ t).toReal) ((j : ℝ) * μ - 1) x := by
  set v := fullyPulledSpeed γ μ
  obtain ⟨_, _, _, _, hpos, _⟩ := fullyPulledRaw_leftEdge_bounds hγ hμ0 hμ1
  have hline_deriv : HasDerivAt (fun t ↦ fullyPulledLine γ μ j t) ((j : ℝ) * μ - 1) x := by
    have h1 := ((hasDerivAt_id x).add_const (((j - 1 : ℕ) : ℝ) * v)).const_mul ((j : ℝ) * μ - 1)
    have h2 := h1.const_add (fullyPulledNode γ μ (j - 1))
    rw [mul_one] at h2
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp only [fullyPulledLine_apply, id, v])
  refine hline_deriv.congr_of_eventuallyEq ?_
  have hop : IsOpen (Ioo (-(j : ℝ) * v) (-((j - 1 : ℕ) : ℝ) * v) ∩
      Ioo (fullyPulledLeftEdge γ μ) 0) :=
    isOpen_Ioo.inter isOpen_Ioo
  filter_upwards [hop.mem_nhds hx] with t ht
  rw [fullyPulledWave_apply, piProj_coe_of_nonneg ((hpos t).2 ht.2).le, EReal.toReal_coe,
    fullyPulledRaw_eq_line_of_mem_Icc hγ hμ0 hμ1 hj1 hjK ⟨ht.1.1.le, ht.1.2.le⟩]

/-! ### 4. Existence of Fully-Pulled Traveling Waves -/

private lemma fullyPulledWave_isNormalizedWave {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) :
    IsNormalizedWave (fullyPulledWave γ μ) (fullyPulledLeftEdge γ μ) := by
  obtain ⟨_, _, hk_gt, _, hpos, hnonneg⟩ := fullyPulledRaw_leftEdge_bounds hγ hμ0 hμ1
  have hv := fullyPulledSpeed_pos_of hγ hμ0 hμ1
  have hk_nonpos : -(regimeIdx μ : ℝ) * fullyPulledSpeed γ μ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hv.le
  rw [isNormalizedWave_def]
  refine ⟨hk_gt.trans_le hk_nonpos, ?_, ?_, ?_⟩
  · ext x
    rw [mem_profileSupport_iff, fullyPulledWave_apply, zero_le_piProj_iff, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    exact hnonneg x
  · intro x
    rw [fullyPulledWave_apply, lt_piProj_iff_of_nonneg le_rfl, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff]
    exact hpos x
  · intro x hx
    rw [fullyPulledWave_apply, piProj_coe_of_neg (not_le.1 (mt (hnonneg x).1 hx))]

private lemma exists_mem_Icc_piece {N : ℕ} (hN : 1 ≤ N) {v x : ℝ}
    (hx1 : -(N : ℝ) * v ≤ x) (hx2 : x ≤ 0) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ x ∈ Icc (-(j : ℝ) * v) (-((j - 1 : ℕ) : ℝ) * v) := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨1, le_rfl, le_rfl, by simpa using hx1, by simpa using hx2⟩
  | @succ m hm ih =>
    by_cases hxm : -(m : ℝ) * v ≤ x
    · obtain ⟨j, hj1, hjm, hj_mem⟩ := ih hxm
      exact ⟨j, hj1, Nat.le_succ_of_le hjm, hj_mem⟩
    · refine ⟨m + 1, Nat.le_add_left 1 m, le_rfl, ?_⟩
      simp only [Nat.add_sub_cancel]; exact ⟨hx1, (not_le.1 hxm).le⟩

private lemma fpRaw_add_mu_le_of_nonpos {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {y : ℝ} (hy0 : y ≤ 0) :
    fullyPulledRaw γ μ y + μ * y ≤ γ - (1 - μ) * fullyPulledSpeed γ μ := by
  set v := fullyPulledSpeed γ μ
  set k := regimeIdx μ
  set K := regimeIdxTwo μ
  have hv : 0 < v := fullyPulledSpeed_pos_of hγ hμ0 hμ1
  have hk1 : 1 ≤ k := one_le_regimeIdx_of_lt_one hμ0 hμ1
  have hkK : k ≤ max 1 K :=
    (Nat.le_of_succ_le (regimeIdx_succ_le_regimeIdxTwo hμ0 hμ1)).trans (le_max_right 1 K)
  obtain ⟨hk_le, hk_gt⟩ := regimeIdx_bounds hμ0
  have hpeak : fpNode v μ k = γ := by
    rw [← fpRaw_at_regimeIdx hv.le hμ0 hμ1]; exact fullyPulledRaw_at_peak hγ hμ0 hμ1
  rw [fullyPulledRaw_eq_fpRaw]
  rcases eq_or_lt_of_le hk1 with hk_eq | hk_lt
  · have hk_real : (k : ℝ) = 1 := by exact_mod_cast hk_eq.symm
    have hv_eq : (1 - μ) * v = γ := by
      have hnode := fpNode_eq_factor v μ k; rw [hk_real] at hnode; nlinarith [hpeak]
    have hle1 : fpRaw v μ y ≤ fpLine v μ 1 y := fpRaw_le_fpLine v μ le_rfl (le_max_left 1 K) y
    have hline1 : fpLine v μ 1 y = (μ - 1) * y := fpLine_one v μ y
    have h2μ : 0 < 2 * μ - 1 := by rw [hk_real] at hk_gt; linarith
    have hmul : (2 * μ - 1) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2μ.le hy0
    linarith
  · have hkm1_pos : 1 ≤ k - 1 := by omega
    have hkm1_K : k - 1 ≤ max 1 K := (Nat.sub_le k 1).trans hkK
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
    have hnode_prev : fpNode v μ (k - 1) + μ * (-((k - 1 : ℕ) : ℝ) * v) = γ - (1 - μ) * v := by
      have hsucc := fpNode_succ v μ (k - 1)
      rw [Nat.sub_add_cancel hk1, hpeak, hcast] at hsucc
      have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by linarith
      rw [hk_sub]; linarith
    by_cases hy : y ≤ -((k - 1 : ℕ) : ℝ) * v
    · have hle_k := fpRaw_le_fpLine v μ hk1 hkK y
      have hprod : (((k : ℝ) + 1) * μ - 1) * (y + ((k - 1 : ℕ) : ℝ) * v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hid : fpLine v μ k y + μ * y = (fpNode v μ (k - 1) + μ * (-((k - 1 : ℕ) : ℝ) * v)) +
          (((k : ℝ) + 1) * μ - 1) * (y + ((k - 1 : ℕ) : ℝ) * v) := by simp only [fpLine]; ring
      linarith
    · have hy' : -((k - 1 : ℕ) : ℝ) * v ≤ y := (not_le.1 hy).le
      have hle_prev := fpRaw_le_fpLine v μ hkm1_pos hkm1_K y
      have hval_knot := fpLine_at_left v μ hkm1_pos
      have hslope : ((k - 1 : ℕ) : ℝ) * μ - 1 + μ ≤ 0 := by
        have : ((k - 1 : ℕ) : ℝ) * μ - 1 + μ = (k : ℝ) * μ - 1 := by rw [← hcast]; ring
        linarith
      have hprod : (((k - 1 : ℕ) : ℝ) * μ - 1 + μ) * (y + ((k - 1 : ℕ) : ℝ) * v) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hslope (by linarith)
      have hid : fpLine v μ (k - 1) y + μ * y =
          (fpLine v μ (k - 1) (-((k - 1 : ℕ) : ℝ) * v) + μ * (-((k - 1 : ℕ) : ℝ) * v)) +
            (((k - 1 : ℕ) : ℝ) * μ - 1 + μ) * (y + ((k - 1 : ℕ) : ℝ) * v) := by
        simp only [fpLine]; ring
      rw [hval_knot] at hid; linarith

private lemma fullyPulledWave_phenoBar_eq_of_nonneg {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) {x : ℝ} (hx : 0 ≤ x) :
    phenoBar γ μ (fullyPulledWave γ μ) x =
      ((1 - (1 - μ) * fullyPulledSpeed γ μ - μ * x : ℝ) : EReal) := by
  set g := fullyPulledWave γ μ
  set v := fullyPulledSpeed γ μ
  set L := fullyPulledLeftEdge γ μ
  set k := regimeIdx μ
  set K := regimeIdxTwo μ
  have hg_app : ∀ z : ℝ, g z = piProj (fullyPulledRaw γ μ z : EReal) := fullyPulledWave_apply γ μ
  have hg_norm := fullyPulledWave_isNormalizedWave hγ hμ0 hμ1
  have hv : 0 < v := fullyPulledSpeed_pos_of hγ hμ0 hμ1
  have hk1 : 1 ≤ k := one_le_regimeIdx_of_lt_one hμ0 hμ1
  have hk_succ_K : k + 1 ≤ K := regimeIdx_succ_le_regimeIdxTwo hμ0 hμ1
  obtain ⟨_, hL_le, _, _, _, hnonneg⟩ := fullyPulledRaw_leftEdge_bounds hγ hμ0 hμ1
  have hkm1_mem : -((k - 1 : ℕ) : ℝ) * v ∈ Icc L 0 := by
    have hkm1_real : ((k - 1 : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact ⟨hL_le.trans (by nlinarith), mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (Nat.cast_nonneg _)) hv.le⟩
  have hsupp_eq : profileSupport g = Icc L 0 := ((isNormalizedWave_def g L).1 hg_norm).2.1
  have hsup_eq :
      (⨆ y ∈ profileSupport g, (g y - ((min 1 μ * max (x - y) 0 : ℝ) : EReal))) =
        ((γ - (1 - μ) * v - μ * x : ℝ) : EReal) := by
    rw [min_eq_right hμ1.le]
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_) ?_
    · have hy_Icc : y ∈ Icc L 0 := hsupp_eq ▸ hy
      have hgy : g y = (fullyPulledRaw γ μ y : EReal) := by
        rw [hg_app, piProj_coe_of_nonneg ((hnonneg y).2 hy_Icc)]
      rw [hgy, max_eq_left (by linarith [hy_Icc.2, hx]), ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [fpRaw_add_mu_le_of_nonpos hγ hμ0 hμ1 hy_Icc.2]
    · have hterm := le_biSup (fun y : ℝ ↦ g y - ((μ * max (x - y) 0 : ℝ) : EReal))
        (hsupp_eq ▸ hkm1_mem)
      have hmem_k : -((k - 1 : ℕ) : ℝ) * v ∈ Icc (-(k : ℝ) * v) (-((k - 1 : ℕ) : ℝ) * v) := by
        have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
        exact ⟨by nlinarith, le_rfl⟩
      have hy₀_raw :
          fullyPulledRaw γ μ (-((k - 1 : ℕ) : ℝ) * v) = fullyPulledNode γ μ (k - 1) := by
        rw [fullyPulledRaw_eq_line_of_mem_Icc hγ hμ0 hμ1 hk1 (Nat.le_of_succ_le hk_succ_K) hmem_k,
          fullyPulledLine_apply]
        simp only [v]; ring
      have hgy₀ : g (-((k - 1 : ℕ) : ℝ) * v) = (fullyPulledNode γ μ (k - 1) : EReal) := by
        rw [hg_app, hy₀_raw, piProj_coe_of_nonneg (hy₀_raw ▸ (hnonneg _).2 hkm1_mem)]
      have hnode_val : fullyPulledNode γ μ (k - 1) + μ * (-((k - 1 : ℕ) : ℝ) * v) =
          γ - (1 - μ) * v := by
        have hpeak_node : fpNode v μ k = γ := by
          rw [← fpRaw_at_regimeIdx hv.le hμ0 hμ1]; exact fullyPulledRaw_at_peak hγ hμ0 hμ1
        have hsucc := fpNode_succ v μ (k - 1)
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
        rw [Nat.sub_add_cancel hk1, hpeak_node, hcast] at hsucc
        have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by linarith
        have heq : fullyPulledNode γ μ (k - 1) = fpNode v μ (k - 1) := by rfl
        rw [hk_sub, heq]; linarith
      rw [hgy₀, max_eq_left (by linarith [hkm1_mem.2, hx]), ← EReal.coe_sub] at hterm
      have h_rhs :
          fullyPulledNode γ μ (k - 1) - μ * (x - -((k - 1 : ℕ) : ℝ) * v) =
            γ - (1 - μ) * v - μ * x := by
        linarith
      rwa [h_rhs] at hterm
  rw [phenoBar_eq_iSup_profileSupport hg_norm.hasCompactSupport, hsup_eq, ← EReal.coe_add]
  congr 1; ring

private lemma fullyPulledWave_hasValidThreshold {γ μ : ℝ} (hγ0 : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hγc : γ ≤ criticalGamma μ) :
    HasValidThreshold γ μ (fullyPulledWave γ μ) (fullyPulledThreshold γ μ) ∧
      phenoThreshold γ μ (fullyPulledWave γ μ) = fullyPulledThreshold γ μ := by
  set g := fullyPulledWave γ μ
  set v := fullyPulledSpeed γ μ
  set s := fullyPulledThreshold γ μ
  have hv : 0 < v := fullyPulledSpeed_pos_of hγ0 hμ0 hμ1
  have hs_pos : 0 < s := hv.trans_le ((fullyPulledSpeed_le_threshold_iff hμ0 hμ1).2 hγc)
  have hμs : 1 - (1 - μ) * v - μ * s = γ := by
    dsimp only [s]; rw [fullyPulledThreshold_def]; field_simp [hμ0.ne']; ring
  have hbar_s : phenoBar γ μ g s = (γ : EReal) := by
    rw [fullyPulledWave_phenoBar_eq_of_nonneg hγ0 hμ0 hμ1 hs_pos.le, hμs]
  have hprof_s : phenoProfile γ μ g s = (γ : EReal) := by
    rw [phenoProfile_def, hbar_s, piProj_coe_of_nonneg hγ0.le]
  have hval : HasValidThreshold γ μ g s := by
    rw [hasValidThreshold_def]
    refine IsGreatest.isLUB ⟨by simp [hprof_s], fun x hx ↦ ?_⟩
    by_contra hlt
    have hsx : s < x := not_le.1 hlt
    have hlt_bar : phenoBar γ μ g x < (γ : EReal) := by
      rw [fullyPulledWave_phenoBar_eq_of_nonneg hγ0 hμ0 hμ1 (hs_pos.trans hsx).le,
        EReal.coe_lt_coe_iff]
      nlinarith
    rw [mem_ofPred_eq, phenoProfile_def,
      le_piProj_iff_of_nonneg (EReal.coe_nonneg.2 hγ0.le)] at hx
    exact absurd hx (not_le.2 hlt_bar)
  exact ⟨hval, hval.eq_phenoThreshold⟩

private lemma fullyPulledWave_genoStep_eq {γ μ : ℝ} (hγ0 : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγc : γ ≤ criticalGamma μ) (x : ℝ) :
    genoStep γ μ (fullyPulledThreshold γ μ) (fullyPulledWave γ μ) x =
      fullyPulledWave γ μ (x - fullyPulledSpeed γ μ) := by
  set g := fullyPulledWave γ μ
  set v := fullyPulledSpeed γ μ
  set s := fullyPulledThreshold γ μ
  set L := fullyPulledLeftEdge γ μ
  set K := regimeIdxTwo μ
  have hg_app : ∀ z : ℝ, g z = piProj (fullyPulledRaw γ μ z : EReal) := fullyPulledWave_apply γ μ
  have hv : 0 < v := fullyPulledSpeed_pos_of hγ0 hμ0 hμ1
  have hvs : v ≤ s := (fullyPulledSpeed_le_threshold_iff hμ0 hμ1).2 hγc
  have hK2 : 2 ≤ K := two_le_regimeIdxTwo hμ0 hμ1
  have hK1 : 1 ≤ K := by omega
  have hmaxK : max 1 K = K := max_eq_right hK1
  obtain ⟨hK_le, _⟩ := regimeIdxTwo_bounds hμ0
  have hKμ_gt : 1 < (K : ℝ) * μ := one_lt_regimeIdxTwo_mul hμ0 hμ1
  have hg_norm := fullyPulledWave_isNormalizedWave hγ0 hμ0 hμ1
  have hsupp_eq : profileSupport g = Icc L 0 := ((isNormalizedWave_def g L).1 hg_norm).2.1
  obtain ⟨hK_lt_L, hL_le, _, hraw_L, _, hnonneg⟩ := fullyPulledRaw_leftEdge_bounds hγ0 hμ0 hμ1
  have hL_neg : L < 0 := ((isNormalizedWave_def g L).1 hg_norm).1
  have hg0 : g 0 = 0 := isNormalizedWave_right_eq_zero hg_norm
  have hgL : g L = 0 := isNormalizedWave_left_eq_zero hg_norm
  have hg_coe : ∀ y ∈ Icc L 0, g y = (fullyPulledRaw γ μ y : EReal) := fun y hy ↦ by
    rw [hg_app, piProj_coe_of_nonneg ((hnonneg y).2 hy)]
  have hraw0 : fullyPulledRaw γ μ 0 = 0 := by
    rw [fullyPulledRaw_eq_of_nonneg hγ0 hμ0 hμ1 le_rfl, mul_zero]
  have hs_alg : 1 - γ - μ * s = (1 - μ) * v := by
    dsimp only [s]; rw [fullyPulledThreshold_def]; field_simp [hμ0.ne']; ring
  rw [genoStep_def, hg_app, phiOp_eq_psiOp_sub,
    psiOp_eq_iSup_profileSupport hg_norm.hasCompactSupport]
  rcases lt_or_ge 0 x with hx_pos | hx_nonpos
  · have hsup : (⨆ y ∈ profileSupport g, (g y - ((|x - y| : ℝ) : EReal))) =
        ((-x : ℝ) : EReal) := by
      refine le_antisymm (iSup₂_le fun y hy ↦ ?_) ?_
      · have hy_Icc : y ∈ Icc L 0 := hsupp_eq ▸ hy
        have hmono := fpRaw_mono_add_id (v := v) hμ0.le hy_Icc.2
        change fullyPulledRaw γ μ y + y ≤ fullyPulledRaw γ μ 0 + 0 at hmono
        rw [hraw0, add_zero] at hmono
        rw [hg_coe y hy_Icc, abs_of_nonneg (by linarith [hy_Icc.2, hx_pos]), ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        linarith
      · have hterm := le_biSup (fun y : ℝ ↦ g y - ((|x - y| : ℝ) : EReal))
          (hsupp_eq ▸ right_mem_Icc.mpr hL_neg.le)
        rwa [hg0, sub_zero, abs_of_pos hx_pos, ← EReal.coe_zero, ← EReal.coe_sub,
          zero_sub] at hterm
    rw [hsup, ← EReal.coe_add, ← EReal.coe_sub]
    by_cases hxs : x ≤ s
    · rw [max_eq_left (sub_nonneg.2 hxs),
        (by linarith : 1 - γ + -x - μ * (s - x) = (μ - 1) * (x - v))]
      by_cases hxv : v ≤ x
      · rw [fullyPulledRaw_eq_of_nonneg hγ0 hμ0 hμ1 (sub_nonneg.2 hxv)]
      · have hxv' : x - v ∈ Icc (-(1 : ℕ) * v) (-((1 - 1 : ℕ) : ℝ) * v) := by
          simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, neg_zero, zero_mul]
          exact ⟨by linarith, by linarith⟩
        rw [fullyPulledRaw_eq_line_of_mem_Icc hγ0 hμ0 hμ1 le_rfl hK1 hxv', fullyPulledLine_apply]
        simp
    · have hsx : s < x := not_le.1 hxs
      rw [max_eq_right (sub_nonpos.2 hsx.le), mul_zero, sub_zero]
      have hneg1 : 1 - γ + -x < 0 := by
        have h2 : (1 - μ) * (v - s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      have hneg2 : fullyPulledRaw γ μ (x - v) < 0 := by
        rw [fullyPulledRaw_eq_of_nonneg hγ0 hμ0 hμ1 (by linarith)]; nlinarith
      rw [piProj_coe_of_neg hneg1, piProj_coe_of_neg hneg2]
  · have hsx : max (s - x) 0 = s - x := max_eq_left (by linarith)
    by_cases hxL : L ≤ x
    · have hx_Icc : x ∈ Icc L 0 := ⟨hxL, hx_nonpos⟩
      have hsup : (⨆ y ∈ profileSupport g, (g y - ((|x - y| : ℝ) : EReal))) = g x := by
        refine le_antisymm (iSup₂_le fun y hy ↦ ?_) ?_
        · have hy_Icc : y ∈ Icc L 0 := hsupp_eq ▸ hy
          rw [hg_coe y hy_Icc, hg_coe x hx_Icc]
          rcases le_total y x with hyx | hxy
          · have hmono := fpRaw_mono_add_id (v := v) hμ0.le hyx
            change fullyPulledRaw γ μ y + y ≤ fullyPulledRaw γ μ x + x at hmono
            rw [abs_of_nonneg (sub_nonneg.2 hyx), ← EReal.coe_sub, EReal.coe_le_coe_iff]
            linarith
          · have hanti := fpRaw_anti_sub_id (v := v) hμ0.le hK_le (by linarith) hxy
            change fullyPulledRaw γ μ y - y ≤ fullyPulledRaw γ μ x - x at hanti
            rw [abs_of_nonpos (sub_nonpos.2 hxy), ← EReal.coe_sub, EReal.coe_le_coe_iff]
            linarith
        · have hterm := le_biSup (fun y : ℝ ↦ g y - ((|x - y| : ℝ) : EReal)) (hsupp_eq ▸ hx_Icc)
          rwa [sub_self, abs_zero, EReal.coe_zero, sub_zero] at hterm
      rw [hsup, hg_coe x hx_Icc, hsx, ← EReal.coe_add, ← EReal.coe_sub,
        (by linarith : 1 - γ + fullyPulledRaw γ μ x - μ * (s - x) =
          (1 - μ) * v + μ * x + fullyPulledRaw γ μ x)]
      by_cases hxK : x ≤ -((K - 1 : ℕ) : ℝ) * v
      · have hx_mem_K : x ∈ Icc (-(K : ℝ) * v) (-((K - 1 : ℕ) : ℝ) * v) :=
          ⟨hK_lt_L.le.trans hxL, hxK⟩
        rw [fullyPulledRaw_eq_line_of_mem_Icc hγ0 hμ0 hμ1 hK1 le_rfl hx_mem_K,
          fullyPulledLine_eq_fpLine]
        have hxv_le : x - v ≤ -(K : ℝ) * v := by
          have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel hK1
          nlinarith
        have hshift := (fpLine_shift v μ hK1 x).symm
        have hsub := fpLine_succ_sub v μ hK1 (x - v)
        have hle_line : fpLine v μ (K + 1) (x - v) ≤ fpLine v μ K (x - v) := by
          have hmul : μ * ((x - v) + (K : ℝ) * v) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hμ0.le (by linarith)
          linarith
        have hraw_xv := fullyPulledRaw_eq_of_le hγ0 hμ0 hμ1 hxv_le
        rw [fullyPulledLine_eq_fpLine] at hraw_xv
        have hxv_neg : fullyPulledRaw γ μ (x - v) < 0 := by
          by_contra hge
          linarith [hK_lt_L, hxv_le, ((hnonneg (x - v)).1 (not_lt.1 hge)).1]
        have hleft_neg : (1 - μ) * v + μ * x + fpLine v μ K x < 0 := by linarith
        rw [piProj_coe_of_neg hleft_neg, piProj_coe_of_neg hxv_neg]
      · have hx_gt : -((K - 1 : ℕ) : ℝ) * v < x := not_le.1 hxK
        obtain ⟨j, hj1, hjKm1, hj_mem⟩ :=
          exists_mem_Icc_piece (by omega : 1 ≤ K - 1) hx_gt.le hx_nonpos
        have hxv_mem : x - v ∈ Icc (-((j + 1 : ℕ) : ℝ) * v) (-((j + 1 - 1 : ℕ) : ℝ) * v) := by
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj1
          exact ⟨by linarith [hj_mem.1], by nlinarith [hj_mem.2, hcast]⟩
        rw [fullyPulledRaw_eq_line_of_mem_Icc hγ0 hμ0 hμ1 hj1 (hjKm1.trans (Nat.sub_le K 1))
            hj_mem,
          fullyPulledRaw_eq_line_of_mem_Icc hγ0 hμ0 hμ1 (Nat.succ_pos j) (by omega) hxv_mem,
          fullyPulledLine_eq_fpLine, fullyPulledLine_eq_fpLine]
        have hshift := (fpLine_shift v μ hj1 x).symm
        change fpLine v μ j x + (1 - μ) * v + μ * x = fpLine v μ (j + 1) (x - v) at hshift
        rw [(by linarith : (1 - μ) * v + μ * x + fpLine v μ j x = fpLine v μ (j + 1) (x - v))]
    · have hx_lt : x < L := not_le.1 hxL
      have hsup : (⨆ y ∈ profileSupport g, (g y - ((|x - y| : ℝ) : EReal))) =
          ((x - L : ℝ) : EReal) := by
        refine le_antisymm (iSup₂_le fun y hy ↦ ?_) ?_
        · have hy_Icc : y ∈ Icc L 0 := hsupp_eq ▸ hy
          have hanti := fpRaw_anti_sub_id (v := v) hμ0.le hK_le (by linarith) hy_Icc.1
          change fullyPulledRaw γ μ y - y ≤ fullyPulledRaw γ μ L - L at hanti
          rw [hraw_L, zero_sub] at hanti
          rw [hg_coe y hy_Icc, abs_of_nonpos (by linarith [hx_lt, hy_Icc.1]), ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          linarith
        · have hterm := le_biSup (fun y : ℝ ↦ g y - ((|x - y| : ℝ) : EReal))
            (hsupp_eq ▸ left_mem_Icc.mpr hL_neg.le)
          rw [hgL, abs_of_neg (sub_neg.2 hx_lt), ← EReal.coe_zero, ← EReal.coe_sub] at hterm
          simpa using hterm
      have hL_edge : (1 - μ) * v + μ * L < 0 := by
        have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel hK1
        have h1 : μ * L ≤ μ * (-((K - 1 : ℕ) : ℝ) * v) := mul_le_mul_of_nonneg_left hL_le hμ0.le
        have h2 : (1 - (K : ℝ) * μ) * v < 0 := mul_neg_of_neg_of_pos (by linarith) hv
        nlinarith
      have hleft_neg : 1 - γ + (x - L) - μ * (s - x) < 0 := by
        have h2 : (1 + μ) * (x - L) < 0 := mul_neg_of_pos_of_neg (by linarith) (sub_neg.2 hx_lt)
        linarith
      have hxv_neg : fullyPulledRaw γ μ (x - v) < 0 := by
        by_contra hge; linarith [((hnonneg (x - v)).1 (not_lt.1 hge)).1]
      rw [hsup, hsx, ← EReal.coe_add, ← EReal.coe_sub,
        piProj_coe_of_neg hleft_neg, piProj_coe_of_neg hxv_neg]

/-- Existence of the fully-pulled traveling wave for `0 < γ ≤ criticalGamma μ` and `0 < μ < 1`. -/
theorem fullyPulledWave_isTravelingWave {γ μ : ℝ} (hγ0 : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγc : γ ≤ criticalGamma μ) :
    let g := fullyPulledWave γ μ
    let L := fullyPulledLeftEdge γ μ
    let v := fullyPulledSpeed γ μ
    let s := fullyPulledThreshold γ μ
    IsConcaveProfile g ∧
      IsNormalizedWave g L ∧
      HasValidThreshold γ μ g s ∧
      phenoThreshold γ μ g = s ∧
      IsTravelingWave γ μ g v ∧
      steepCutoff g L = L := by
  dsimp only
  set g := fullyPulledWave γ μ
  set L := fullyPulledLeftEdge γ μ
  set v := fullyPulledSpeed γ μ
  set s := fullyPulledThreshold γ μ
  have hg_app : ∀ z : ℝ, g z = piProj (fullyPulledRaw γ μ z : EReal) := fullyPulledWave_apply γ μ
  have hconc : IsConcaveProfile g :=
    (isConcaveProfile_coe_of_concaveOn (fullyPulledRaw_isConcave γ μ)).comp_piProj
  have hnorm : IsNormalizedWave g L := fullyPulledWave_isNormalizedWave hγ0 hμ0 hμ1
  obtain ⟨hval, hs_eq⟩ := fullyPulledWave_hasValidThreshold hγ0 hμ0 hμ1 hγc
  have htw : IsTravelingWave γ μ g v := by
    refine isTravelingWave_of_one_step (hs_eq ▸ hval) fun x ↦ ?_
    rw [hs_eq]; exact fullyPulledWave_genoStep_eq hγ0 hμ0 hμ1 hγc x
  have hd : steepCutoff g L = L := by
    obtain ⟨hd_Icc, _⟩ := steepCutoff_mem hconc hnorm htw
    refine le_antisymm ?_ hd_Icc.1
    rw [steepCutoff_def]
    have hL_lt_0 : L < 0 := ((isNormalizedWave_def g L).1 hnorm).1
    refine csInf_le (bddBelow_Icc.mono (fun _ hz ↦ hz.1)) ⟨left_mem_Icc.mpr hL_lt_0.le, ?_⟩
    intro z hz
    obtain ⟨_, _, _, _, _, hnonneg⟩ := fullyPulledRaw_leftEdge_bounds hγ0 hμ0 hμ1
    obtain ⟨hK_le, _⟩ := regimeIdxTwo_bounds hμ0
    change (g z).toReal - z ≤ (g L).toReal - L
    rw [hg_app L, piProj_coe_of_nonneg ((hnonneg L).2 (left_mem_Icc.mpr hL_lt_0.le)),
      EReal.toReal_coe, hg_app z, piProj_coe_of_nonneg ((hnonneg z).2 hz), EReal.toReal_coe]
    exact fpRaw_anti_sub_id (v := v) hμ0.le hK_le (by linarith) hz.1
  exact ⟨hconc, hnorm, hval, hs_eq, htw, hd⟩

/-! ### 5. Characterization of Fully-Pulled Traveling Waves (`prop:ful`) -/

private lemma prop_ful_speed_eq {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (hvs : v ≤ phenoThreshold γ μ g) :
    1 - γ - μ * phenoThreshold γ μ g = (1 - μ) * v := by
  have hv_formula := lem_speed_formula hγ0 hγ1 hμ0 hμ1.ne hg_conc hg_norm hg_tw
  dsimp only at hv_formula
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvs h)] at hv_formula
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.2 hμ1.ne'
  rw [hv_formula]; field_simp [h1μ]

private lemma prop_ful_step {γ μ v L : ℝ} (hμ0 : 0 < μ) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (hv_pos : 0 < v)
    (hs_alg : 1 - γ - μ * phenoThreshold γ μ g = (1 - μ) * v) (hvs : v ≤ phenoThreshold γ μ g)
    {j : ℕ} (hj1 : 1 ≤ j) (hdj : steepCutoff g L ≤ -(j : ℝ) * v)
    (hgj : ∀ y ∈ Icc (-(j : ℝ) * v) (-((j - 1 : ℕ) : ℝ) * v), (g y).toReal = fpLine v μ j y)
    {x : ℝ} (hx : x ∈ Icc (-((j + 1 : ℕ) : ℝ) * v) (-(j : ℝ) * v)) :
    g x = piProj (fpLine v μ (j + 1) x : EReal) := by
  have hxv_mem : x + v ∈ Icc (-(j : ℝ) * v) (-((j - 1 : ℕ) : ℝ) * v) := by
    have hcast1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj1
    rw [hcast1] at hx
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2, hcast2]⟩
  have hxv0 : x + v ≤ 0 := by
    have h0 : -((j - 1 : ℕ) : ℝ) * v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hv_pos.le
    linarith [hxv_mem.2]
  have hphi := phiOp_eq_of_mem_Icc hμ0.le hg_conc hg_norm hg_tw (hdj.trans hxv_mem.1) hxv0
  dsimp only at hphi
  rw [hgj (x + v) hxv_mem, max_eq_left (by linarith : 0 ≤ phenoThreshold γ μ g - (x + v))] at hphi
  have hshift := fpLine_shift v μ hj1 (x + v)
  rw [add_sub_cancel_right] at hshift
  rw [(g_eq_phiOp_add hg_norm hg_tw).1 x, hphi]
  congr 2; linarith

private lemma prop_ful_ind {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (hvs : v ≤ phenoThreshold γ μ g) :
    ∀ j : ℕ, 1 ≤ j → j ≤ regimeIdxTwo μ - 1 →
      L ≤ -(j : ℝ) * v ∧ steepCutoff g L ≤ -(j : ℝ) * v ∧
        ∀ x ∈ Icc (-(j : ℝ) * v) (-((j - 1 : ℕ) : ℝ) * v), (g x).toReal = fpLine v μ j x := by
  set s := phenoThreshold γ μ g
  set d := steepCutoff g L
  set K := regimeIdxTwo μ
  have hK2 : 2 ≤ K := two_le_regimeIdxTwo hμ0 hμ1
  have hv_pos : 0 < v := lem_speed_pos hγ0 hγ1 hμ0 hg_conc hg_norm hg_tw
  have hs_alg := prop_ful_speed_eq hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hvs
  obtain ⟨hK_le, _⟩ := regimeIdxTwo_bounds hμ0
  have hsupp_eq : profileSupport g = Icc L 0 := ((isNormalizedWave_def g L).1 hg_norm).2.1
  intro j hj1
  induction j, hj1 using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨_, hd_neg⟩ := steepCutoff_mem hg_conc hg_norm hg_tw
    have hg0 : g 0 = 0 := isNormalizedWave_right_eq_zero hg_norm
    have hg_val : ∀ x ∈ Icc (-v) 0, g x = (((μ - 1) * x : ℝ) : EReal) := by
      intro x hx
      have hphi_eq : phiOp γ μ s g (x + v) = (((μ - 1) * x : ℝ) : EReal) := by
        rcases eq_or_lt_of_le hx.1 with rfl | hlt
        · have h0 := phiOp_eq_of_mem_Icc hμ0.le hg_conc hg_norm hg_tw hd_neg.le le_rfl
          dsimp only at h0
          rw [neg_add_cancel, h0, hg0, EReal.toReal_zero, add_zero, sub_zero,
            max_eq_left (by linarith : 0 ≤ s)]
          congr 1; linarith
        · have hpos := phiOp_eq_of_gt_zero hμ0.le hg_norm hg_tw (by linarith : 0 < x + v)
          dsimp only at hpos
          rw [hpos, max_eq_left (by linarith [hx.2] : 0 ≤ s - (x + v))]
          congr 1; linarith
      rw [(g_eq_phiOp_add hg_norm hg_tw).1 x, hphi_eq,
        piProj_coe_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hx.2)]
    have hL_le : L ≤ -v := by
      have hmem : -v ∈ profileSupport g := by
        rw [mem_profileSupport_iff, hg_val (-v) ⟨le_rfl, by linarith⟩, ← EReal.coe_zero,
          EReal.coe_le_coe_iff]
        nlinarith
      exact (hsupp_eq ▸ hmem).1
    have hd_le : d ≤ -v := by
      by_contra hlt
      have hvd : -v < d := not_le.1 hlt
      have hmax := isMaxOn_steepCutoff hg_conc hg_norm hg_tw ⟨hL_le, by linarith⟩
      change (g (-v)).toReal - (-v) ≤ (g d).toReal - d at hmax
      rw [hg_val (-v) ⟨le_rfl, by linarith⟩, hg_val d ⟨hvd.le, hd_neg.le⟩,
        EReal.toReal_coe, EReal.toReal_coe] at hmax
      nlinarith
    refine ⟨by simpa using hL_le, by simpa using hd_le, fun x hx ↦ ?_⟩
    simp only [Nat.cast_one, neg_mul, one_mul, Nat.sub_self, Nat.cast_zero, neg_zero,
      zero_mul] at hx
    rw [hg_val x hx, EReal.toReal_coe, fpLine_one]
  | @succ m hm ih =>
    intro hmK
    obtain ⟨_, hdm, hgm⟩ := ih (Nat.le_of_succ_le hmK)
    have hnode_nonneg : ∀ n : ℕ, n + 1 ≤ K → 0 ≤ fpNode v μ n := fun n hn ↦ by
      rw [fpNode_eq_factor]
      have hn_real : ((n : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hn
      exact mul_nonneg (by positivity) (by nlinarith)
    have hline_nonneg : ∀ x ∈ Icc (-((m + 1 : ℕ) : ℝ) * v) (-(m : ℝ) * v),
        0 ≤ fpLine v μ (m + 1) x := fun x hx ↦ by
      have hnm := hnode_nonneg m (by omega)
      have hnm1 := hnode_nonneg (m + 1) (by omega)
      rcases le_total (((m + 1 : ℕ) : ℝ) * μ - 1) 0 with hslope | hslope
      · have hdiff : fpLine v μ (m + 1) x - fpNode v μ m =
            (((m + 1 : ℕ) : ℝ) * μ - 1) * (x + (m : ℝ) * v) := by
          simp only [fpLine, Nat.add_sub_cancel]; ring
        have hmul :=
          mul_nonneg_of_nonpos_of_nonpos hslope (by linarith [hx.2] : x + (m : ℝ) * v ≤ 0)
        linarith
      · have hdiff : fpLine v μ (m + 1) x - fpNode v μ (m + 1) =
            (((m + 1 : ℕ) : ℝ) * μ - 1) * (x + ((m + 1 : ℕ) : ℝ) * v) := by
          rw [← fpLine_at_left v μ (Nat.succ_pos m)]; simp only [fpLine]; ring
        have hmul :=
          mul_nonneg hslope (by linarith [hx.1] : 0 ≤ x + ((m + 1 : ℕ) : ℝ) * v)
        linarith
    have hg_val : ∀ x ∈ Icc (-((m + 1 : ℕ) : ℝ) * v) (-(m : ℝ) * v),
        g x = (fpLine v μ (m + 1) x : EReal) := fun x hx ↦ by
      rw [prop_ful_step hμ0 hg_conc hg_norm hg_tw hv_pos hs_alg hvs hm hdm hgm hx,
        piProj_coe_of_nonneg (hline_nonneg x hx)]
    have hL_le : L ≤ -((m + 1 : ℕ) : ℝ) * v := by
      have hmem_Icc : -((m + 1 : ℕ) : ℝ) * v ∈ Icc (-((m + 1 : ℕ) : ℝ) * v) (-(m : ℝ) * v) :=
        ⟨le_rfl, by push_cast; nlinarith⟩
      have hmem : -((m + 1 : ℕ) : ℝ) * v ∈ profileSupport g := by
        rw [mem_profileSupport_iff, hg_val _ hmem_Icc, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact hline_nonneg _ hmem_Icc
      exact (hsupp_eq ▸ hmem).1
    have htoReal : ∀ x ∈ Icc (-((m + 1 : ℕ) : ℝ) * v) (-((m + 1 - 1 : ℕ) : ℝ) * v),
        (g x).toReal = fpLine v μ (m + 1) x := fun x hx ↦ by
      simp only [Nat.add_sub_cancel] at hx; rw [hg_val x hx, EReal.toReal_coe]
    have hd_le : d ≤ -((m + 1 : ℕ) : ℝ) * v := by
      by_contra hlt
      have hmd : -((m + 1 : ℕ) : ℝ) * v < d := not_le.1 hlt
      have hm_mem' : -((m + 1 : ℕ) : ℝ) * v ∈
          Icc (-((m + 1 : ℕ) : ℝ) * v) (-((m + 1 - 1 : ℕ) : ℝ) * v) := by
        simp only [Nat.add_sub_cancel]; exact ⟨le_rfl, by push_cast; nlinarith⟩
      have hmax := isMaxOn_steepCutoff hg_conc hg_norm hg_tw ⟨hL_le,
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hv_pos.le⟩
      change (g (-((m + 1 : ℕ) : ℝ) * v)).toReal - (-((m + 1 : ℕ) : ℝ) * v) ≤
        (g d).toReal - d at hmax
      rw [htoReal _ hm_mem', htoReal d (by simp only [Nat.add_sub_cancel]; exact ⟨hmd.le, hdm⟩)]
        at hmax
      have hdiff : fpLine v μ (m + 1) d - fpLine v μ (m + 1) (-((m + 1 : ℕ) : ℝ) * v) =
          (((m + 1 : ℕ) : ℝ) * μ - 1) * (d - (-((m + 1 : ℕ) : ℝ) * v)) := by
        simp only [fpLine]; ring
      have hm_real : ((m + 1 : ℕ) : ℝ) < (regimeIdxTwo μ : ℝ) := Nat.cast_lt.2 (by omega)
      have hslope_lt : ((m + 1 : ℕ) : ℝ) * μ - 2 < 0 := by nlinarith
      nlinarith
    exact ⟨hL_le, hd_le, htoReal⟩

private lemma prop_ful_left_piece {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (hvs : v ≤ phenoThreshold γ μ g) :
    L = -((regimeIdxTwo μ - 1 : ℕ) : ℝ) * v -
        fpNode v μ (regimeIdxTwo μ - 1) / ((regimeIdxTwo μ : ℝ) * μ - 1) ∧
      steepCutoff g L = L ∧
      (∀ x : ℝ, g x = piProj (fpRaw v μ x : EReal)) := by
  set d := steepCutoff g L
  set K := regimeIdxTwo μ
  have hK2 : 2 ≤ K := two_le_regimeIdxTwo hμ0 hμ1
  have hK1 : 1 ≤ K := by omega
  have hKm1_pos : 1 ≤ K - 1 := by omega
  have hmaxK : max 1 K = K := max_eq_right hK1
  have hv_pos : 0 < v := lem_speed_pos hγ0 hγ1 hμ0 hg_conc hg_norm hg_tw
  have hs_alg := prop_ful_speed_eq hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hvs
  obtain ⟨hK_le, _⟩ := regimeIdxTwo_bounds hμ0
  have hnorm_fields := (isNormalizedWave_def g L).1 hg_norm
  have hind := prop_ful_ind hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hvs
  obtain ⟨_, hd_Km1, hg_Km1⟩ := hind (K - 1) hKm1_pos le_rfl
  obtain ⟨hK_lt_L₀, hL₀_le_prev, _, hraw_L₀, _, _, hnonneg_raw⟩ :=
    fpRaw_leftEdge_char hv_pos hμ0 hμ1
  set L₀ := -((K - 1 : ℕ) : ℝ) * v - fpNode v μ (K - 1) / ((K : ℝ) * μ - 1)
  have hL₀_mem_K : L₀ ∈ Icc (-(K : ℝ) * v) (-((K - 1 : ℕ) : ℝ) * v) := ⟨hK_lt_L₀.le, hL₀_le_prev⟩
  have hline_L₀ : fpLine v μ K L₀ = 0 := by
    rw [← fpRaw_eq_line_of_mem_Icc hμ0.le hv_pos.le hK1 (hmaxK ▸ le_rfl) hL₀_mem_K]; exact hraw_L₀
  have hKμ_gt : 1 < (K : ℝ) * μ := one_lt_regimeIdxTwo_mul hμ0 hμ1
  have hg_K_eq : ∀ x ∈ Icc (-(K : ℝ) * v) (-((K - 1 : ℕ) : ℝ) * v),
      g x = piProj (fpLine v μ K x : EReal) := fun x hx ↦ by
    have hcastK : K - 1 + 1 = K := Nat.sub_add_cancel hK1
    have hx' : x ∈ Icc (-((K - 1 + 1 : ℕ) : ℝ) * v) (-((K - 1 : ℕ) : ℝ) * v) := by rwa [hcastK]
    simpa only [hcastK] using
      prop_ful_step hμ0 hg_conc hg_norm hg_tw hv_pos hs_alg hvs hKm1_pos hd_Km1 hg_Km1 hx'
  have hline_K_nonneg : ∀ y : ℝ, L₀ ≤ y → 0 ≤ fpLine v μ K y := fun y hy ↦ by
    have hdiff : fpLine v μ K y - fpLine v μ K L₀ = ((K : ℝ) * μ - 1) * (y - L₀) := by
      simp only [fpLine]; ring
    rw [hline_L₀, sub_zero] at hdiff
    nlinarith [mul_nonneg (by linarith : 0 ≤ (K : ℝ) * μ - 1) (sub_nonneg.2 hy)]
  have hL_eq : L = L₀ := by
    have hL₀_Icc : L₀ ∈ Icc L 0 := by
      rw [← hnorm_fields.2.1, mem_profileSupport_iff, hg_K_eq L₀ hL₀_mem_K, hline_L₀]; simp
    have hL₀_le_L : L₀ ≤ L := by
      by_contra hlt
      have hL_lt : L < L₀ := not_le.1 hlt
      let y : ℝ := max (-(K : ℝ) * v) ((L + L₀) / 2)
      have hy_lt : y < L₀ := max_lt hK_lt_L₀ (by linarith)
      have hy_mem_K : y ∈ Icc (-(K : ℝ) * v) (-((K - 1 : ℕ) : ℝ) * v) :=
        ⟨le_max_left _ _, hy_lt.le.trans hL₀_le_prev⟩
      have hy_Icc : y ∈ Icc L 0 :=
        ⟨(by linarith : L ≤ (L + L₀) / 2).trans (le_max_right _ _), hy_lt.le.trans hL₀_Icc.2⟩
      have hy_supp : (0 : EReal) ≤ g y :=
        mem_profileSupport_iff.1 (hnorm_fields.2.1.symm ▸ hy_Icc)
      have hy_neg : fpLine v μ K y < 0 := by rw [← hline_L₀]; simp only [fpLine]; nlinarith
      rw [hg_K_eq y hy_mem_K, zero_le_piProj_iff, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at hy_supp
      linarith
    exact le_antisymm hL₀_Icc.1 hL₀_le_L
  have hd_eq : d = L := by
    obtain ⟨hd_Icc, _⟩ := steepCutoff_mem hg_conc hg_norm hg_tw
    refine le_antisymm ?_ hd_Icc.1
    rcases eq_or_lt_of_le (hL_eq ▸ hL₀_le_prev : L ≤ -((K - 1 : ℕ) : ℝ) * v) with hL_prev | hL_lt
    · exact hd_Km1.trans hL_prev.symm.le
    · have hKμ_lt : (K : ℝ) * μ - 2 < 0 := by
        have hnot : (K : ℝ) * μ ≠ 2 := fun heq ↦ by
          have hnode0 : fpNode v μ (K - 1) = 0 := by
            rw [fpNode_eq_factor, (by exact_mod_cast Nat.sub_add_cancel hK1 :
              ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ)), heq, sub_self, mul_zero]
          have hL₀_eq : L₀ = -((K - 1 : ℕ) : ℝ) * v := by
            dsimp [L₀]; rw [hnode0, zero_div, sub_zero]
          linarith
        exact lt_of_le_of_ne (by linarith) (by intro h; apply hnot; linarith)
      by_contra hlt
      have hLd : L < d := not_le.1 hlt
      have hd_mem_K : d ∈ Icc (-(K : ℝ) * v) (-((K - 1 : ℕ) : ℝ) * v) :=
        ⟨(hL_eq ▸ hK_lt_L₀).le.trans hLd.le, hd_Km1⟩
      have hgd : (g d).toReal = fpLine v μ K d := by
        rw [hg_K_eq d hd_mem_K, piProj_coe_of_nonneg (hline_K_nonneg d (hL_eq ▸ hLd.le)),
          EReal.toReal_coe]
      have hgL : (g L).toReal = fpLine v μ K L := by
        rw [isNormalizedWave_left_eq_zero hg_norm, EReal.toReal_zero, hL_eq, hline_L₀]
      have hmax := isMaxOn_steepCutoff hg_conc hg_norm hg_tw (left_mem_Icc.mpr hnorm_fields.1.le)
      change (g L).toReal - L ≤ (g d).toReal - d at hmax
      rw [hgL, hgd] at hmax
      have hdiff : fpLine v μ K d - fpLine v μ K L = ((K : ℝ) * μ - 1) * (d - L) := by
        simp only [fpLine]; ring
      nlinarith
  have hg_all : ∀ x : ℝ, g x = piProj (fpRaw v μ x : EReal) := fun x ↦ by
    by_cases hx : x ∈ Icc L 0
    · rw [piProj_coe_of_nonneg ((hnonneg_raw x).2 (hL_eq ▸ hx))]
      have hg_supp : (0 : EReal) ≤ g x := mem_profileSupport_iff.1 (hnorm_fields.2.1.symm ▸ hx)
      have hgx_fin : ((g x).toReal : EReal) = g x :=
        EReal.coe_toReal (hg_conc.ne_top x) fun hbot ↦ by
          rw [hbot] at hg_supp; exact absurd hg_supp (not_le.2 EReal.bot_lt_zero)
      rw [← hgx_fin, EReal.coe_eq_coe_iff]
      by_cases hxK : x ≤ -((K - 1 : ℕ) : ℝ) * v
      · have hx_mem_K : x ∈ Icc (-(K : ℝ) * v) (-((K - 1 : ℕ) : ℝ) * v) :=
          ⟨(hL_eq ▸ hK_lt_L₀).le.trans hx.1, hxK⟩
        rw [hg_K_eq x hx_mem_K, piProj_coe_of_nonneg (hline_K_nonneg x (hL_eq ▸ hx.1)),
          EReal.toReal_coe,
          fpRaw_eq_line_of_mem_Icc hμ0.le hv_pos.le hK1 (hmaxK ▸ le_rfl) hx_mem_K]
      · have hx_gt : -((K - 1 : ℕ) : ℝ) * v < x := not_le.1 hxK
        obtain ⟨j, hj1, hjKm1, hj_mem⟩ := exists_mem_Icc_piece hKm1_pos hx_gt.le hx.2
        have hjK : j ≤ max 1 K := hjKm1.trans ((Nat.sub_le K 1).trans (le_max_right 1 K))
        rw [(hind j hj1 hjKm1).2.2 x hj_mem,
          fpRaw_eq_line_of_mem_Icc hμ0.le hv_pos.le hj1 hjK hj_mem]
    · have hx_not : ¬ 0 ≤ fpRaw v μ x := fun h0 ↦ hx (hL_eq ▸ (hnonneg_raw x).1 h0)
      rw [hnorm_fields.2.2.2 x hx, piProj_coe_of_neg (not_le.1 hx_not)]
  exact ⟨hL_eq, hd_eq, hg_all⟩

/-- `prop:ful` (`luckyArXiv.tex:1153-1209`): characterization of fully-pulled traveling waves
(proved under `v ≤ phenoThreshold γ μ g`, covering the strict `v < s` hypothesis of `v2`). -/
theorem prop_ful {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ) (hμ_ne : μ ≠ 1)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (hvs : v ≤ phenoThreshold γ μ g) :
    μ < 1 ∧
      v = fullyPulledSpeed γ μ ∧
      phenoThreshold γ μ g = fullyPulledThreshold γ μ ∧
      γ ≤ criticalGamma μ ∧
      L = fullyPulledLeftEdge γ μ ∧
      steepCutoff g L = L ∧
      (∀ x : ℝ, g x = fullyPulledWave γ μ x) ∧
      (∀ x : ℝ,
        g x = piProj ((∫ y in (0 : ℝ)..x, fullyPulledSlope γ μ y : ℝ) : EReal)) ∧
      (∀ x : ℝ,
        g x = piProj ((-∫ y in x..(0 : ℝ), fullyPulledSlope γ μ y : ℝ) : EReal)) ∧
      (∀ {j : ℕ}, 1 ≤ j → j ≤ regimeIdxTwo μ →
        ∀ x ∈ Ioo (-(j : ℝ) * v) (-((j - 1 : ℕ) : ℝ) * v) ∩ Ioo L 0,
          HasDerivAt (fun t ↦ (g t).toReal) ((j : ℝ) * μ - 1) x) := by
  have hμ1 : μ < 1 := by
    rcases lt_or_gt_of_ne hμ_ne with h | h
    · exact h
    · have hlt := (phenoThreshold_lt_speed_of_one_lt hγ0 hγ1 h hg_conc hg_norm hg_tw).1
      exact absurd hvs (not_le.2 hlt)
  have hv_pos : 0 < v := lem_speed_pos hγ0 hγ1 hμ0 hg_conc hg_norm hg_tw
  obtain ⟨hL_eq, hd_eq, hg_all⟩ :=
    prop_ful_left_piece hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hvs
  have hsup_eq : ⨆ y : ℝ, g y = (fpNode v μ (regimeIdx μ) : EReal) := by
    have hnode_pos : 0 < fpNode v μ (regimeIdx μ) := by
      rw [fpNode_eq_factor]; obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ1; positivity
    refine le_antisymm (iSup_le fun y ↦ ?_) ?_
    · rw [hg_all y]
      exact (piProj_le_self _).trans (EReal.coe_le_coe_iff.2 (fpRaw_le_node_regimeIdx hμ0 hμ1 y))
    · have hpeak_g : g (-(regimeIdx μ : ℝ) * v) = (fpNode v μ (regimeIdx μ) : EReal) := by
        rw [hg_all, fpRaw_at_regimeIdx hv_pos.le hμ0 hμ1, piProj_coe_of_nonneg hnode_pos.le]
      rw [← hpeak_g]; exact le_iSup g _
  obtain ⟨hsup_gamma, _, _⟩ :=
    iSup_eq_gamma_of_isTravelingWave hγ0 hγ1 hμ0 hg_conc hg_norm.hasCompactSupport hg_tw
  have hnode_gamma : fpNode v μ (regimeIdx μ) = γ := by
    rw [hsup_gamma] at hsup_eq; exact EReal.coe_eq_coe_iff.1 hsup_eq.symm
  have hv_eq : v = fullyPulledSpeed γ μ := by
    rw [fpNode_eq_factor] at hnode_gamma
    rw [fullyPulledSpeed_def]; dsimp only
    obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ1
    rw [eq_div_iff (mul_ne_zero hk_pos.ne' hsub1.ne')]; linarith
  have hs_eq : phenoThreshold γ μ g = fullyPulledThreshold γ μ := by
    have hs_alg := prop_ful_speed_eq hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hvs
    rw [hv_eq] at hs_alg
    rw [fullyPulledThreshold_def, eq_div_iff hμ0.ne']; linarith
  have hγc : γ ≤ criticalGamma μ := by
    rw [← fullyPulledSpeed_le_threshold_iff hμ0 hμ1, ← hv_eq, ← hs_eq]; exact hvs
  have hg_wave : ∀ x : ℝ, g x = fullyPulledWave γ μ x := fun x ↦ by
    rw [hg_all x, hv_eq, fullyPulledWave_apply, fullyPulledRaw_eq_fpRaw]
  have hL_edge : L = fullyPulledLeftEdge γ μ := by
    obtain ⟨_, _, _, _, hsInf, _, _⟩ :=
      fpRaw_leftEdge_char (fullyPulledSpeed_pos_of hγ0 hμ0 hμ1) hμ0 hμ1
    rw [hL_eq, hv_eq, fullyPulledLeftEdge_apply]
    simp_rw [fullyPulledRaw_eq_fpRaw]
    exact hsInf.symm
  obtain ⟨_, _, hint1, hint2⟩ := fullyPulledWave_integral_eq hγ0 hμ0 hμ1
  have hderiv : ∀ {j : ℕ}, 1 ≤ j → j ≤ regimeIdxTwo μ →
      ∀ x ∈ Ioo (-(j : ℝ) * v) (-((j - 1 : ℕ) : ℝ) * v) ∩ Ioo L 0,
        HasDerivAt (fun t ↦ (g t).toReal) ((j : ℝ) * μ - 1) x := by
    intro j hj1 hjK x hx
    rw [hv_eq, hL_edge] at hx
    refine (fullyPulledWave_hasDerivAt hγ0 hμ0 hμ1 hj1 hjK hx).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [hg_wave]
  refine ⟨hμ1, hv_eq, hs_eq, hγc, hL_edge, hd_eq, hg_wave, ?_, ?_, hderiv⟩
  · intro x; rw [hg_wave x, hint1 x]
  · intro x; rw [hg_wave x, hint2 x]

end Papers.arxiv_2503_21849

end

