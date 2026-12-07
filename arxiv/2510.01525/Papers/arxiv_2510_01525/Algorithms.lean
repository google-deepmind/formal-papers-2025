module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woojin Kim, James R. Luedtke, "On Integer
   Programming for the Binarized Neural Network Verification Problem", arXiv:2510.01525 (v1),
   https://arxiv.org/abs/2510.01525v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01525.InputSubproblems
public import Papers.arxiv_2510_01525.IpFormulation
public import Papers.arxiv_2510_01525.LayerwiseCuts
public import Papers.arxiv_2510_01525.SingleNeuronHull

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verification Algorithms, Approximation Invariants, and Early Termination

Formalization of the linear $\ell_1$/$\ell_\infty$ input-perturbation constraints (Section 2.1.2)
and the two-phase layerwise cut-generation and verification algorithms (`VerifyBnn`,
`PhaseOneFixVar`, `PhaseTwoFixVar`, `GenTwoVarIneq`, `UpdateInApprox`, candidate `score`,
inner/outer approximation invariants, tightened Single-IP equivalence, and early-termination
criteria in Section 3.3) from `section2.tex` and
`section3.tex`, under standard Lean axioms.

## Main declarations

- **Linear $\ell_1$ / $\ell_\infty$ perturbation constraints & zero-radius verification**:
  `IsL1LinearFeasible`, `lpNorm_one_le_iff_exists_isL1LinearFeasible`,
  `IsLinftyLinearFeasible`, `lpNorm_top_le_iff_isLinftyLinearFeasible`,
  `lpNorm_eq_zero_iff`, `BinarizedNetwork.isEpsVerified_zero_of_isPredictedClass`.
- **Cut sets, outer approximations, and step-soundness**: `signVal`, `fixedSet`, `twoVarCutSet`,
  `hiddenOuterApprox`, `StepSoundOuter`, `BinarizedNetwork.reachableLayer_subset_of_stepSoundOuter`,
  `BinarizedNetwork.stepSoundOuter_update`.
- **Inner approximations (`UpdateInApprox`) & candidate score**: `InApprox`, `emptyInApprox`,
  `stepLayerFinset`, `propagateFrom`, `updateInApprox`, `updateInApprox_subset_outer`,
  `updateInApprox_subset_reachableLayer`, `candidateScore`, `candidateScore_nonneg`,
  `candidateScore_le_two`, `one_le_candidateScore_of_forall_twoVarIneq`.
- **Algorithms 2–4 (`PhaseOneFixVar`, `PhaseTwoFixVar`, `GenTwoVarIneq`)**:
  `phaseOneInputCuts`, `phaseOneHiddenCuts`, `phaseOneFixedCuts`, `phaseOneOuter`,
  `phaseOneOuter_stepSound`, `isVarFixPrunedByInApprox`, `isTwoVarPrunedByInApprox`,
  `phaseTwoFixVar`, `phaseTwoFixVar_sound`, `genTwoVarIneq`, `genTwoVarIneq_sound`.

## Source correspondence

Corresponds to `section2.tex` (Section 2.1.2) and
`section3.tex` (Section 3.3, Algorithms 1–5 and equation for
`score`) of `arXiv:2510.01525v1`. In `section3.tex` line 121, the prose writes $i > k$ for
two-variable inequalities, whereas Theorem 6 and Algorithm 4 both use $i < k$; we follow $i < k$
(symmetry holds via `isTwoVarIneq_comm`).

## Formalization Notes

None in the sections formalized in this module (see `README.md#formalization-notes` for
the two discrepancies in `section2.tex` and `appendix.tex`).
-/

public section

namespace Papers.arxiv_2510_01525

open Matrix
open scoped ENNReal

/-! ### Linear $\ell_1$ / $\ell_\infty$ input constraints and zero-radius verification -/

section LinearInputConstraints

/-- Auxiliary-variable linear formulation of the $\ell_1$ input perturbation constraint
`‖x₀ - xbar‖₁ ≤ ε`: `|x₀ j - xbar j| ≤ u j` and `∑ j, u j ≤ ε`. -/
@[expose]
def IsL1LinearFeasible {n : ℕ} (x₀ xbar : Fin n → ℝ) (ε : ℝ) (u : Fin n → ℝ) : Prop :=
  (∀ j, x₀ j - xbar j ≤ u j ∧ -(x₀ j - xbar j) ≤ u j) ∧ ∑ j, u j ≤ ε

lemma isL1LinearFeasible_def {n : ℕ} (x₀ xbar : Fin n → ℝ) (ε : ℝ) (u : Fin n → ℝ) :
    IsL1LinearFeasible x₀ xbar ε u =
      ((∀ j, x₀ j - xbar j ≤ u j ∧ -(x₀ j - xbar j) ≤ u j) ∧ ∑ j, u j ≤ ε) :=
  rfl

@[simp, grind =]
lemma isL1LinearFeasible_iff {n : ℕ} (x₀ xbar : Fin n → ℝ) (ε : ℝ) (u : Fin n → ℝ) :
    IsL1LinearFeasible x₀ xbar ε u ↔
      (∀ j, x₀ j - xbar j ≤ u j ∧ -(x₀ j - xbar j) ≤ u j) ∧ ∑ j, u j ≤ ε :=
  Iff.rfl

/-- Equivalence between `lpNorm 1 (x₀ - xbar) ≤ ε` and feasibility of `IsL1LinearFeasible`. -/
theorem lpNorm_one_le_iff_exists_isL1LinearFeasible {n : ℕ} (x₀ xbar : Fin n → ℝ) (ε : ℝ) :
    (∃ u : Fin n → ℝ, IsL1LinearFeasible x₀ xbar ε u) ↔ lpNorm 1 (x₀ - xbar) ≤ ε := by
  rw [lpNorm_one_eq]
  constructor
  · rintro ⟨u, hu_abs, hu_sum⟩
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hu_sum
    rw [Pi.sub_apply, abs_le]
    exact ⟨by linarith [(hu_abs j).2], (hu_abs j).1⟩
  · intro hsum
    refine ⟨fun j ↦ |x₀ j - xbar j|, fun j ↦ ⟨le_abs_self _, neg_le_abs _⟩, ?_⟩
    simpa only [Pi.sub_apply] using hsum

/-- Direct linear inequality formulation of the $\ell_\infty$ input perturbation constraint
`‖x₀ - xbar‖_∞ ≤ ε`. -/
@[expose]
def IsLinftyLinearFeasible {n : ℕ} (x₀ xbar : Fin n → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ j, x₀ j - xbar j ≤ ε ∧ -(x₀ j - xbar j) ≤ ε

lemma isLinftyLinearFeasible_def {n : ℕ} (x₀ xbar : Fin n → ℝ) (ε : ℝ) :
    IsLinftyLinearFeasible x₀ xbar ε =
      (0 ≤ ε ∧ ∀ j, x₀ j - xbar j ≤ ε ∧ -(x₀ j - xbar j) ≤ ε) :=
  rfl

@[simp, grind =]
lemma isLinftyLinearFeasible_iff {n : ℕ} (x₀ xbar : Fin n → ℝ) (ε : ℝ) :
    IsLinftyLinearFeasible x₀ xbar ε ↔
      0 ≤ ε ∧ ∀ j, x₀ j - xbar j ≤ ε ∧ -(x₀ j - xbar j) ≤ ε :=
  Iff.rfl

/-- Equivalence between `IsLinftyLinearFeasible` and `lpNorm ⊤ (x₀ - xbar) ≤ ε`. -/
theorem lpNorm_top_le_iff_isLinftyLinearFeasible {n : ℕ} (x₀ xbar : Fin n → ℝ) (ε : ℝ) :
    IsLinftyLinearFeasible x₀ xbar ε ↔ lpNorm ⊤ (x₀ - xbar) ≤ ε := by
  rw [lpNorm_top_eq]
  cases n with
  | zero => simp [IsLinftyLinearFeasible]
  | succ m =>
    have : Nonempty (Fin (m + 1)) := ⟨0⟩
    rw [ciSup_le_iff (Set.finite_range (fun j ↦ |(x₀ - xbar) j|)).bddAbove]
    constructor
    · rintro ⟨_, hcoord⟩ j
      rw [Pi.sub_apply, abs_le]
      exact ⟨by linarith [(hcoord j).2], (hcoord j).1⟩
    · intro hcoord
      refine ⟨le_trans (abs_nonneg _) (hcoord 0), fun j ↦ ?_⟩
      have habs := abs_le.mp (hcoord j)
      rw [Pi.sub_apply] at habs
      exact ⟨habs.2, by linarith [habs.1]⟩

/-- For any `p ≠ 0`, `lpNorm p x = 0` if and only if `x = 0`. -/
theorem lpNorm_eq_zero_iff {n : ℕ} {p : ENNReal} (hp : p ≠ 0) (x : Fin n → ℝ) :
    lpNorm p x = 0 ↔ x = 0 := by
  rcases p.trichotomy with rfl | rfl | hp'
  · exact absurd rfl hp
  · cases n with
    | zero =>
      have hx0 : x = 0 := Subsingleton.elim x 0
      exact ⟨fun _ ↦ hx0, fun _ ↦ by rw [hx0, lpNorm_zero]⟩
    | succ m =>
      have : Nonempty (Fin (m + 1)) := ⟨0⟩
      rw [lpNorm_top_eq]
      constructor
      · intro hsup
        funext j
        have hle : |x j| ≤ ⨆ k, |x k| :=
          le_ciSup (Set.finite_range (fun k ↦ |x k|)).bddAbove j
        rw [hsup] at hle
        exact abs_nonpos_iff.mp hle
      · rintro rfl; simp
  · rw [lpNorm_def, WithLp.equiv_symm_apply, PiLp.norm_eq_sum hp',
      Real.rpow_eq_zero (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (div_ne_zero one_ne_zero hp'.ne'),
      Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    constructor
    · intro h
      funext j
      have hj := h j (Finset.mem_univ j)
      rw [Real.rpow_eq_zero (norm_nonneg _) hp'.ne', PiLp.toLp_apply, norm_eq_zero] at hj
      exact hj
    · rintro rfl j _; simp [Real.zero_rpow hp'.ne']

namespace BinarizedNetwork

/-- Every predicted class `tbar` at `xbar` is `0`-verified for `p ≠ 0`. -/
theorem isEpsVerified_zero_of_isPredictedClass {L : ℕ} (net : BinarizedNetwork L) (q : ℕ)
    {p : ENNReal} (hp : p ≠ 0) {xbar : Fin (net.width 0) → ℝ}
    {tbar : Fin (net.width (Fin.last (L + 1)))}
    (hpred : net.IsPredictedClass xbar tbar) :
    net.IsEpsVerified q p xbar tbar 0 := by
  rw [net.isEpsVerified_iff q p xbar tbar 0]
  intro x hx t _
  have hnorm : lpNorm p (x - xbar) = 0 := le_antisymm hx.2 (lpNorm_nonneg p (x - xbar))
  have hxeq : x = xbar := sub_eq_zero.mp ((lpNorm_eq_zero_iff hp (x - xbar)).mp hnorm)
  rw [hxeq]
  exact hpred t

end BinarizedNetwork

end LinearInputConstraints

/-! ### Layerwise cut sets, outer approximations, and step-soundness -/

section CutSetsAndOuter

/-- Sign multiplier in `{-1, 1}` encoded by `Bool` (`true ↦ 1`, `false ↦ -1`). -/
@[expose]
def signVal (b : Bool) : ℝ :=
  if b then 1 else -1

lemma signVal_def (b : Bool) : signVal b = if b then 1 else -1 := rfl

@[simp] lemma signVal_true : signVal true = 1 := rfl
@[simp] lemma signVal_false : signVal false = -1 := rfl

theorem signVal_eq_neg_one_or_one (b : Bool) : signVal b = -1 ∨ signVal b = 1 := by
  cases b <;> simp

theorem one_sub_signVal_div_two (b : Bool) : (1 - signVal b) / 2 = if !b then 1 else 0 := by
  cases b <;> norm_num

/-- Binary hypercube restricted by a finite set `F` of variable fixings `(i, v)`. -/
@[expose]
def fixedSet (n : ℕ) (F : Finset (Fin n × Bool)) : Set (Fin n → ℝ) :=
  {x | (∀ j, Optimization.IsBinary (x j)) ∧ ∀ p ∈ F, x p.1 = if p.2 then 1 else 0}

lemma fixedSet_def (n : ℕ) (F : Finset (Fin n × Bool)) :
    fixedSet n F =
      {x | (∀ j, Optimization.IsBinary (x j)) ∧ ∀ p ∈ F, x p.1 = if p.2 then 1 else 0} :=
  rfl

@[simp, grind =]
lemma mem_fixedSet_iff (n : ℕ) (F : Finset (Fin n × Bool)) (x : Fin n → ℝ) :
    x ∈ fixedSet n F ↔
      (∀ j, Optimization.IsBinary (x j)) ∧ ∀ p ∈ F, x p.1 = if p.2 then 1 else 0 :=
  Iff.rfl

theorem fixedSet_subset_binary (n : ℕ) (F : Finset (Fin n × Bool)) :
    fixedSet n F ⊆ {x | ∀ j, Optimization.IsBinary (x j)} :=
  fun _ hx ↦ hx.1

theorem fixedSet_mono (n : ℕ) {F₁ F₂ : Finset (Fin n × Bool)} (hF : F₁ ⊆ F₂) :
    fixedSet n F₂ ⊆ fixedSet n F₁ :=
  fun _ hx ↦ ⟨hx.1, fun p hp ↦ hx.2 p (hF hp)⟩

theorem fixedSet_insert (n : ℕ) (i : Fin n) (b : Bool) (F : Finset (Fin n × Bool)) :
    fixedSet n (insert (i, !b) F) =
      fixedSet n F ∩
        {x | (∀ j, Optimization.IsBinary (x j)) ∧ IsVarFixed x i (signVal b)} := by
  ext x
  simp only [mem_fixedSet_iff, Finset.mem_insert, forall_eq_or_imp, Set.mem_inter_iff,
    Set.mem_ofPred_eq, isVarFixed_iff, one_sub_signVal_div_two]
  tauto

/-- A variable-fixing set `F` is functional when no neuron is fixed to both `0` and `1`. -/
@[expose]
def IsFunctionalFixing {n : ℕ} (F : Finset (Fin n × Bool)) : Prop :=
  ∀ i v₁ v₂, (i, v₁) ∈ F → (i, v₂) ∈ F → v₁ = v₂

lemma isFunctionalFixing_def {n : ℕ} (F : Finset (Fin n × Bool)) :
    IsFunctionalFixing F = (∀ i v₁ v₂, (i, v₁) ∈ F → (i, v₂) ∈ F → v₁ = v₂) :=
  rfl

@[simp, grind =]
lemma isFunctionalFixing_iff {n : ℕ} (F : Finset (Fin n × Bool)) :
    IsFunctionalFixing F ↔ ∀ i v₁ v₂, (i, v₁) ∈ F → (i, v₂) ∈ F → v₁ = v₂ :=
  Iff.rfl

/-- Any nonempty `fixedSet` arises from a functional variable-fixing set. -/
theorem isFunctionalFixing_of_fixedSet_nonempty {n : ℕ} {F : Finset (Fin n × Bool)}
    (hne : (fixedSet n F).Nonempty) : IsFunctionalFixing F := by
  obtain ⟨x, hx⟩ := hne
  intro i v₁ v₂ hv₁ hv₂
  have h1 := hx.2 (i, v₁) hv₁
  have h2 := hx.2 (i, v₂) hv₂
  cases v₁ <;> cases v₂ <;> simp at h1 h2
  · rfl
  · linarith
  · linarith
  · rfl

/-- Functional `fixedSet` coincides with `fixedBinaryBox`. -/
theorem fixedSet_eq_fixedBinaryBox_of_functional {n : ℕ} {F : Finset (Fin n × Bool)}
    (hfunc : IsFunctionalFixing F) :
    fixedSet n F =
      fixedBinaryBox (F.image Prod.fst)
        (fun i ↦ if (i, true) ∈ F then 1 else 0) := by
  classical
  ext x
  simp only [mem_fixedSet_iff, mem_fixedBinaryBox_iff, Finset.mem_image]
  refine and_congr_right fun _ ↦ ⟨fun h i ⟨⟨i', v⟩, hv, hi'⟩ ↦ ?_, fun h ⟨i, v⟩ hv ↦ ?_⟩
  · dsimp only at hi'
    subst hi'
    have hmem := h (i', v) hv
    by_cases ht : (i', true) ∈ F
    · have hv_eq : v = true := hfunc i' v true hv ht
      subst hv_eq; simpa [ht] using hmem
    · have hv_eq : v = false := by cases v with | false => rfl | true => exact absurd hv ht
      subst hv_eq; simpa [ht] using hmem
  · have hmem := h i ⟨(i, v), hv, rfl⟩
    by_cases ht : (i, true) ∈ F
    · have hv_eq : v = true := hfunc i v true hv ht
      subst hv_eq; simpa [ht] using hmem
    · have hv_eq : v = false := by cases v with | false => rfl | true => exact absurd hv ht
      subst hv_eq; simpa [ht] using hmem

/-- Closed-form `varFixOpt` over a functional `fixedSet`. -/
theorem varFixOpt_fixedSet_eq_of_functional {n : ℕ} (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {F : Finset (Fin n × Bool)} (hfunc : IsFunctionalFixing F) :
    varFixOpt w c (fixedSet n F) =
      ∑ j ∈ F.image Prod.fst, c * ((w j : ℤ) : ℝ) *
          (if (j, true) ∈ F then 1 else 0) +
        ∑ j ∈ (F.image Prod.fst)ᶜ, max (c * ((w j : ℤ) : ℝ)) 0 := by
  classical
  rw [fixedSet_eq_fixedBinaryBox_of_functional hfunc]
  refine varFixOpt_fixedBinaryBox_eq w hc (F.image Prod.fst) fun j _ ↦ ?_
  exact Optimization.isBinary_ite _

/-- Set of vectors satisfying a finite collection `C` of two-variable inequalities. -/
@[expose]
def twoVarCutSet (n : ℕ) (C : Finset (Fin n × Bool × Fin n × Bool)) : Set (Fin n → ℝ) :=
  {x | ∀ cut ∈ C, IsTwoVarIneq x cut.1 cut.2.2.1 (signVal cut.2.1) (signVal cut.2.2.2)}

lemma twoVarCutSet_def (n : ℕ) (C : Finset (Fin n × Bool × Fin n × Bool)) :
    twoVarCutSet n C =
      {x | ∀ cut ∈ C, IsTwoVarIneq x cut.1 cut.2.2.1 (signVal cut.2.1) (signVal cut.2.2.2)} :=
  rfl

@[simp, grind =]
lemma mem_twoVarCutSet_iff (n : ℕ) (C : Finset (Fin n × Bool × Fin n × Bool))
    (x : Fin n → ℝ) :
    x ∈ twoVarCutSet n C ↔
      ∀ cut ∈ C, IsTwoVarIneq x cut.1 cut.2.2.1 (signVal cut.2.1) (signVal cut.2.2.2) :=
  Iff.rfl

theorem twoVarCutSet_mono (n : ℕ) {C₁ C₂ : Finset (Fin n × Bool × Fin n × Bool)}
    (hC : C₁ ⊆ C₂) :
    twoVarCutSet n C₂ ⊆ twoVarCutSet n C₁ :=
  fun _ hx cut hcut ↦ hx cut (hC hcut)

/-- Hidden-layer outer approximation $X_{\mathrm{out}}^\ell$ defined by variable fixings `F`
and two-variable valid inequalities `C`. -/
@[expose]
def hiddenOuterApprox (n : ℕ) (F : Finset (Fin n × Bool))
    (C : Finset (Fin n × Bool × Fin n × Bool)) : Set (Fin n → ℝ) :=
  fixedSet n F ∩ twoVarCutSet n C

lemma hiddenOuterApprox_def (n : ℕ) (F : Finset (Fin n × Bool))
    (C : Finset (Fin n × Bool × Fin n × Bool)) :
    hiddenOuterApprox n F C = fixedSet n F ∩ twoVarCutSet n C :=
  rfl

@[simp, grind =]
lemma mem_hiddenOuterApprox_iff (n : ℕ) (F : Finset (Fin n × Bool))
    (C : Finset (Fin n × Bool × Fin n × Bool)) (x : Fin n → ℝ) :
    x ∈ hiddenOuterApprox n F C ↔ x ∈ fixedSet n F ∧ x ∈ twoVarCutSet n C :=
  Iff.rfl

theorem hiddenOuterApprox_subset_binary (n : ℕ) (F : Finset (Fin n × Bool))
    (C : Finset (Fin n × Bool × Fin n × Bool)) :
    hiddenOuterApprox n F C ⊆ {x | ∀ j, Optimization.IsBinary (x j)} :=
  fun _ hx ↦ hx.1.1

theorem hiddenOuterApprox_finite (n : ℕ) (F : Finset (Fin n × Bool))
    (C : Finset (Fin n × Bool × Fin n × Bool)) :
    (hiddenOuterApprox n F C).Finite := by
  have hbin : {x : Fin n → ℝ | ∀ j, Optimization.IsBinary (x j)} ⊆
      Set.range (fun f : Fin n → Bool ↦ fun j ↦ if f j then (1 : ℝ) else 0) := by
    intro x hx
    refine ⟨fun j ↦ decide (x j = 1), funext fun j ↦ ?_⟩
    rcases hx j with h0 | h1
    · simp [h0]
    · simp [h1]
  exact ((Set.finite_range _).subset hbin).subset (hiddenOuterApprox_subset_binary n F C)

theorem hiddenOuterApprox_mono (n : ℕ) {F₁ F₂ : Finset (Fin n × Bool)}
    {C₁ C₂ : Finset (Fin n × Bool × Fin n × Bool)} (hF : F₁ ⊆ F₂) (hC : C₁ ⊆ C₂) :
    hiddenOuterApprox n F₂ C₂ ⊆ hiddenOuterApprox n F₁ C₁ :=
  fun _ hx ↦ ⟨fixedSet_mono n hF hx.1, twoVarCutSet_mono n hC hx.2⟩

theorem hiddenOuterApprox_insert_varFix (n : ℕ) (i : Fin n) (b : Bool)
    (F : Finset (Fin n × Bool)) (C : Finset (Fin n × Bool × Fin n × Bool)) :
    hiddenOuterApprox n (insert (i, !b) F) C =
      hiddenOuterApprox n F C ∩
        {x | (∀ j, Optimization.IsBinary (x j)) ∧ IsVarFixed x i (signVal b)} := by
  ext x
  simp only [mem_hiddenOuterApprox_iff, fixedSet_insert, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

theorem hiddenOuterApprox_insert_twoVar (n : ℕ) (i : Fin n) (bi : Bool) (k : Fin n) (bk : Bool)
    (F : Finset (Fin n × Bool)) (C : Finset (Fin n × Bool × Fin n × Bool)) :
    hiddenOuterApprox n F (insert (i, bi, k, bk) C) =
      hiddenOuterApprox n F C ∩
        {x | (∀ j, Optimization.IsBinary (x j)) ∧
          IsTwoVarIneq x i k (signVal bi) (signVal bk)} := by
  ext x
  simp only [mem_hiddenOuterApprox_iff, mem_twoVarCutSet_iff, Finset.mem_insert,
    forall_eq_or_imp, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hf, hc1, hc⟩ ↦ ⟨⟨hf, hc⟩, hf.1, hc1⟩, fun ⟨⟨hf, hc⟩, _, hc1⟩ ↦ ⟨hf, hc1, hc⟩⟩

/-- Step-soundness of a layerwise family of outer approximations `Xout`: for every layer `k`,
the binary step image of `Xout k.castSucc` is contained in `Xout k.succ`. -/
@[expose]
def StepSoundOuter {L : ℕ} (net : BinarizedNetwork L)
    (Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.castSucc) → ℝ)) : Prop :=
  ∀ (k : Fin L) (x : Fin (net.width k.castSucc.castSucc) → ℝ),
    x ∈ Xout k.castSucc → (fun i ↦ binaryStep (net.layerAffine k.castSucc x i)) ∈ Xout k.succ

lemma stepSoundOuter_def {L : ℕ} (net : BinarizedNetwork L)
    (Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.castSucc) → ℝ)) :
    StepSoundOuter net Xout =
      (∀ (k : Fin L) (x : Fin (net.width k.castSucc.castSucc) → ℝ),
        x ∈ Xout k.castSucc →
          (fun i ↦ binaryStep (net.layerAffine k.castSucc x i)) ∈ Xout k.succ) :=
  rfl

@[simp, grind =]
lemma stepSoundOuter_iff {L : ℕ} (net : BinarizedNetwork L)
    (Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.castSucc) → ℝ)) :
    StepSoundOuter net Xout ↔
      ∀ (k : Fin L) (x : Fin (net.width k.castSucc.castSucc) → ℝ),
        x ∈ Xout k.castSucc → (fun i ↦ binaryStep (net.layerAffine k.castSucc x i)) ∈ Xout k.succ :=
  by rfl

namespace BinarizedNetwork

/-- `reachableLayer` itself satisfies `StepSoundOuter`. -/
theorem reachableLayer_stepSoundOuter {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    StepSoundOuter net (net.reachableLayer q p xbar ε) := by
  intro k x hx
  rw [reachableLayer_succ]
  exact ⟨x, hx, rfl⟩

/-- Any step-sound outer approximation containing `X^0` at layer `0` contains `X^ℓ` at every
layer `ℓ`. -/
theorem reachableLayer_subset_of_stepSoundOuter {L : ℕ} (net : BinarizedNetwork L) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    {Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.castSucc) → ℝ)}
    (h0 : net.perturbedInputs q p xbar ε ⊆ Xout 0) (hstep : StepSoundOuter net Xout) :
    ∀ ℓ : Fin (L + 1), net.reachableLayer q p xbar ε ℓ ⊆ Xout ℓ := by
  intro ℓ
  induction ℓ using Fin.induction with
  | zero => rwa [reachableLayer_zero]
  | succ k ih =>
    intro y hy
    rw [reachableLayer_succ] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hstep k x (ih hx)

/-- Refining layer `k₀.succ` of a step-sound family `Xout` to a subset `S_new ⊆ Xout k₀.succ`
that still contains the step image of `Xout k₀.castSucc` preserves `StepSoundOuter`. -/
theorem stepSoundOuter_update {L : ℕ} (net : BinarizedNetwork L)
    {Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.castSucc) → ℝ)}
    (hstep : StepSoundOuter net Xout) (k₀ : Fin L)
    {S_new : Set (Fin (net.width k₀.succ.castSucc) → ℝ)} (hsub : S_new ⊆ Xout k₀.succ)
    (hvalid : ∀ x ∈ Xout k₀.castSucc,
      (fun i ↦ binaryStep (net.layerAffine k₀.castSucc x i)) ∈ S_new) :
    StepSoundOuter net (Function.update Xout k₀.succ S_new) := by
  rw [stepSoundOuter_iff net]
  intro k x hx
  have hx_old : x ∈ Xout k.castSucc := by
    by_cases hkc : k.castSucc = k₀.succ
    · revert x
      rw [hkc]
      intro x hx
      exact hsub (by simpa using hx)
    · simpa [hkc] using hx
  by_cases hk : k = k₀
  · subst hk
    simpa using hvalid x hx_old
  · have hne : k.succ ≠ k₀.succ := fun h ↦ hk (Fin.succ_inj.mp h)
    simpa [hne] using hstep k x hx_old

end BinarizedNetwork

end CutSetsAndOuter

/-! ### Inner approximations (`UpdateInApprox`) and candidate score -/

section InnerApproxAndScore

/-- Layerwise finite inner approximations `X_in = (X_in^0, ..., X_in^L)`. -/
abbrev InApprox {L : ℕ} (net : BinarizedNetwork L) :=
  (ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.castSucc) → ℝ)

/-- Empty initial inner approximation `(∅, ..., ∅)` across all layers. -/
@[expose]
def emptyInApprox {L : ℕ} (net : BinarizedNetwork L) : InApprox net :=
  fun _ ↦ ∅

@[simp]
lemma emptyInApprox_apply {L : ℕ} (net : BinarizedNetwork L) (ℓ : Fin (L + 1)) :
    emptyInApprox net ℓ = ∅ :=
  rfl

/-- Forward propagation of a finite set `S` through layer `k`. -/
@[expose]
noncomputable def stepLayerFinset {L : ℕ} (net : BinarizedNetwork L) (k : Fin L)
    (S : Finset (Fin (net.width k.castSucc.castSucc) → ℝ)) :
    Finset (Fin (net.width k.succ.castSucc) → ℝ) :=
  let := Classical.propDecidable
  S.image fun x i ↦ binaryStep (net.layerAffine k.castSucc x i)

lemma stepLayerFinset_def {L : ℕ} (net : BinarizedNetwork L) (k : Fin L)
    (S : Finset (Fin (net.width k.castSucc.castSucc) → ℝ)) :
    stepLayerFinset net k S =
      (let := Classical.propDecidable
      S.image fun x i ↦ binaryStep (net.layerAffine k.castSucc x i)) :=
  rfl

/-- Forward propagation of `Xf` starting at layer `ℓ₀` through layers `ℓ ≥ ℓ₀`. -/
@[expose]
noncomputable def propagateFrom {L : ℕ} (net : BinarizedNetwork L) (ℓ₀ : Fin (L + 1))
    (Xf : Finset (Fin (net.width ℓ₀.castSucc) → ℝ)) : InApprox net :=
  Fin.induction
    (if h : (0 : Fin (L + 1)) = ℓ₀ then h ▸ Xf else ∅)
    (fun k ih ↦ if h : k.succ = ℓ₀ then h ▸ Xf else stepLayerFinset net k ih)

@[simp]
lemma propagateFrom_self {L : ℕ} (net : BinarizedNetwork L) (ℓ₀ : Fin (L + 1))
    (Xf : Finset (Fin (net.width ℓ₀.castSucc) → ℝ)) :
    propagateFrom net ℓ₀ Xf ℓ₀ = Xf := by
  cases ℓ₀ using Fin.cases with
  | zero =>
    change (if h : (0 : Fin (L + 1)) = 0 then h ▸ Xf else ∅) = Xf
    rw [dite_eq_left rfl]
  | succ k =>
    change (if h : k.succ = k.succ then h ▸ Xf else stepLayerFinset net k _) = Xf
    rw [dite_eq_left rfl]

lemma propagateFrom_of_lt {L : ℕ} (net : BinarizedNetwork L) {ℓ₀ ℓ : Fin (L + 1)}
    (hlt : ℓ.val < ℓ₀.val) (Xf : Finset (Fin (net.width ℓ₀.castSucc) → ℝ)) :
    propagateFrom net ℓ₀ Xf ℓ = ∅ := by
  induction ℓ using Fin.induction with
  | zero =>
    have hne : (0 : Fin (L + 1)) ≠ ℓ₀ := fun h ↦ by subst h; simp at hlt
    change (if h : (0 : Fin (L + 1)) = ℓ₀ then h ▸ Xf else ∅) = ∅
    rw [dite_eq_right hne]
  | succ k ih =>
    have hne : k.succ ≠ ℓ₀ := fun h ↦ by subst h; simp at hlt
    have hk_lt : k.castSucc.val < ℓ₀.val := Nat.lt_trans (Nat.lt_succ_self k.val) hlt
    change (if h : k.succ = ℓ₀ then h ▸ Xf else
      stepLayerFinset net k (propagateFrom net ℓ₀ Xf k.castSucc)) = ∅
    rw [dite_eq_right hne, ih hk_lt]
    simp [stepLayerFinset]

lemma propagateFrom_succ_of_ne {L : ℕ} (net : BinarizedNetwork L) (ℓ₀ : Fin (L + 1))
    (Xf : Finset (Fin (net.width ℓ₀.castSucc) → ℝ)) {k : Fin L} (hne : k.succ ≠ ℓ₀) :
    propagateFrom net ℓ₀ Xf k.succ =
      stepLayerFinset net k (propagateFrom net ℓ₀ Xf k.castSucc) := by
  change (if h : k.succ = ℓ₀ then h ▸ Xf else
    stepLayerFinset net k (propagateFrom net ℓ₀ Xf k.castSucc)) =
    stepLayerFinset net k (propagateFrom net ℓ₀ Xf k.castSucc)
  rw [dite_eq_right hne]

/-- Updates the layerwise inner approximation `Xin` by inserting `Xf` at layer `ℓ₀` and
propagating forward through all subsequent layers. -/
@[expose]
noncomputable def updateInApprox {L : ℕ} (net : BinarizedNetwork L) (ℓ₀ : Fin (L + 1))
    (Xin : InApprox net) (Xf : Finset (Fin (net.width ℓ₀.castSucc) → ℝ)) : InApprox net :=
  fun ℓ ↦ Xin ℓ ∪ propagateFrom net ℓ₀ Xf ℓ

lemma updateInApprox_def {L : ℕ} (net : BinarizedNetwork L) (ℓ₀ : Fin (L + 1))
    (Xin : InApprox net) (Xf : Finset (Fin (net.width ℓ₀.castSucc) → ℝ)) :
    updateInApprox net ℓ₀ Xin Xf = fun ℓ ↦ Xin ℓ ∪ propagateFrom net ℓ₀ Xf ℓ :=
  rfl

lemma subset_updateInApprox {L : ℕ} (net : BinarizedNetwork L) (ℓ₀ : Fin (L + 1))
    (Xin : InApprox net) (Xf : Finset (Fin (net.width ℓ₀.castSucc) → ℝ)) (ℓ : Fin (L + 1)) :
    Xin ℓ ⊆ updateInApprox net ℓ₀ Xin Xf ℓ :=
  show Xin ℓ ⊆ updateInApprox net ℓ₀ Xin Xf ℓ from Finset.subset_union_left

@[simp]
lemma updateInApprox_self {L : ℕ} (net : BinarizedNetwork L) (ℓ₀ : Fin (L + 1))
    (Xin : InApprox net) (Xf : Finset (Fin (net.width ℓ₀.castSucc) → ℝ)) :
    updateInApprox net ℓ₀ Xin Xf ℓ₀ = Xin ℓ₀ ∪ Xf := by
  rw [updateInApprox_def net]
  simp

lemma updateInApprox_of_lt {L : ℕ} (net : BinarizedNetwork L) {ℓ₀ ℓ : Fin (L + 1)}
    (hlt : ℓ.val < ℓ₀.val) (Xin : InApprox net)
    (Xf : Finset (Fin (net.width ℓ₀.castSucc) → ℝ)) :
    updateInApprox net ℓ₀ Xin Xf ℓ = Xin ℓ := by
  simp [updateInApprox, propagateFrom_of_lt net hlt Xf]

/-- Invariant `X_in^ℓ ⊆ X_out^ℓ` preserved by `updateInApprox` whenever `X_out` is
step-sound and `X_f^ℓ₀ ⊆ X_out^ℓ₀`. -/
theorem updateInApprox_subset_outer {L : ℕ} (net : BinarizedNetwork L)
    {Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.castSucc) → ℝ)}
    (hstep : StepSoundOuter net Xout) {Xin : InApprox net}
    (hXin : ∀ ℓ, (Xin ℓ : Set (Fin (net.width ℓ.castSucc) → ℝ)) ⊆ Xout ℓ)
    {ℓ₀ : Fin (L + 1)} {Xf : Finset (Fin (net.width ℓ₀.castSucc) → ℝ)}
    (hXf : (Xf : Set (Fin (net.width ℓ₀.castSucc) → ℝ)) ⊆ Xout ℓ₀) :
    ∀ ℓ, (updateInApprox net ℓ₀ Xin Xf ℓ : Set (Fin (net.width ℓ.castSucc) → ℝ)) ⊆ Xout ℓ := by
  have hprop : ∀ ℓ, (propagateFrom net ℓ₀ Xf ℓ : Set _) ⊆ Xout ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      by_cases h : (0 : Fin (L + 1)) = ℓ₀
      · subst h; rw [propagateFrom_self]; exact hXf
      · change ((if h' : (0 : Fin (L + 1)) = ℓ₀ then h' ▸ Xf else ∅ : Finset _) : Set _) ⊆
          Xout 0
        rw [dite_eq_right h, Finset.coe_empty]
        exact Set.empty_subset _
    | succ k ih =>
      by_cases h : k.succ = ℓ₀
      · subst h; rw [propagateFrom_self]; exact hXf
      · rw [propagateFrom_succ_of_ne net ℓ₀ Xf h]
        rintro _ hy
        simp only [stepLayerFinset, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hstep k x (ih hx)
  intro ℓ
  rw [updateInApprox, Finset.coe_union]
  exact Set.union_subset (hXin ℓ) (hprop ℓ)

/-- Reachability invariant `X_in^ℓ ⊆ X^ℓ` preserved by `updateInApprox` when `X_f^ℓ₀ ⊆ X^ℓ₀`. -/
theorem updateInApprox_subset_reachableLayer {L : ℕ} (net : BinarizedNetwork L) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) {Xin : InApprox net}
    (hXin : ∀ ℓ, (Xin ℓ : Set _) ⊆ net.reachableLayer q p xbar ε ℓ)
    {ℓ₀ : Fin (L + 1)} {Xf : Finset (Fin (net.width ℓ₀.castSucc) → ℝ)}
    (hXf : (Xf : Set _) ⊆ net.reachableLayer q p xbar ε ℓ₀) :
    ∀ ℓ, (updateInApprox net ℓ₀ Xin Xf ℓ : Set _) ⊆ net.reachableLayer q p xbar ε ℓ :=
  updateInApprox_subset_outer net (net.reachableLayer_stepSoundOuter q p xbar ε) hXin hXf

/-- Candidate score $\mathrm{score}(i, c_i, k, c_k)$ on a finite inner approximation `S`. -/
@[expose]
noncomputable def candidateScore {n : ℕ} (S : Finset (Fin n → ℝ))
    (i : Fin n) (ci : ℝ) (k : Fin n) (ck : ℝ) : ℝ :=
  let := Classical.propDecidable
  (((S.filter fun x ↦ x i = (-ci + 1) / 2).card +
    (S.filter fun x ↦ x k = (-ck + 1) / 2).card : ℕ) : ℝ) / (S.card : ℝ)

lemma candidateScore_def {n : ℕ} (S : Finset (Fin n → ℝ))
    (i : Fin n) (ci : ℝ) (k : Fin n) (ck : ℝ) :
    candidateScore S i ci k ck =
      let := Classical.propDecidable
      (((S.filter fun x ↦ x i = (-ci + 1) / 2).card +
        (S.filter fun x ↦ x k = (-ck + 1) / 2).card : ℕ) : ℝ) / (S.card : ℝ) :=
  rfl

theorem candidateScore_nonneg {n : ℕ} (S : Finset (Fin n → ℝ))
    (i : Fin n) (ci : ℝ) (k : Fin n) (ck : ℝ) :
    0 ≤ candidateScore S i ci k ck := by
  rw [candidateScore_def]
  positivity

theorem candidateScore_le_two {n : ℕ} (S : Finset (Fin n → ℝ))
    (i : Fin n) (ci : ℝ) (k : Fin n) (ck : ℝ) :
    candidateScore S i ci k ck ≤ 2 := by
  classical
  rw [candidateScore_def]
  by_cases hS : S.card = 0
  · simp [hS]
  · have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    rw [div_le_iff₀ hpos]
    have h1 : (S.filter fun x ↦ x i = (-ci + 1) / 2).card ≤ S.card := Finset.card_filter_le _ _
    have h2 : (S.filter fun x ↦ x k = (-ck + 1) / 2).card ≤ S.card := Finset.card_filter_le _ _
    have hnat : (S.filter fun x ↦ x i = (-ci + 1) / 2).card +
        (S.filter fun x ↦ x k = (-ck + 1) / 2).card ≤ 2 * S.card := by omega
    exact_mod_cast hnat

theorem candidateScore_comm {n : ℕ} (S : Finset (Fin n → ℝ))
    (i : Fin n) (ci : ℝ) (k : Fin n) (ck : ℝ) :
    candidateScore S i ci k ck = candidateScore S k ck i ci := by
  classical
  simp only [candidateScore_def, Nat.cast_add, add_comm]

/-- Whenever every binary point in nonempty `S` satisfies `IsTwoVarIneq x i k ci ck`, at least
half of the total weight (`score ≥ 1`) is achieved. -/
theorem one_le_candidateScore_of_forall_twoVarIneq {n : ℕ} {S : Finset (Fin n → ℝ)}
    (hne : S.Nonempty) (hbin : ∀ x ∈ S, ∀ j, Optimization.IsBinary (x j))
    {i k : Fin n} {ci ck : ℝ} (hci : ci = -1 ∨ ci = 1) (hck : ck = -1 ∨ ck = 1)
    (hvalid : ∀ x ∈ S, IsTwoVarIneq x i k ci ck) :
    1 ≤ candidateScore S i ci k ck := by
  classical
  rw [candidateScore_def]
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [one_le_div hpos]
  have hsub : S ⊆ (S.filter fun x ↦ x i = (-ci + 1) / 2) ∪
      (S.filter fun x ↦ x k = (-ck + 1) / 2) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hneither
    push Not at hneither
    have h1 : x i ≠ (-ci + 1) / 2 := hneither.1 hx
    have h2 : x k ≠ (-ck + 1) / 2 := hneither.2 hx
    have hv := (isTwoVarIneq_iff x i k ci ck).mp (hvalid x hx)
    rcases hbin x hx i with hi | hi <;> rcases hbin x hx k with hk | hk <;>
      rcases hci with rfl | rfl <;> rcases hck with rfl | rfl
    all_goals
      simp only [hi, hk] at h1 h2 hv
      norm_num at *
  have hcard : S.card ≤ (S.filter fun x ↦ x i = (-ci + 1) / 2).card +
      (S.filter fun x ↦ x k = (-ck + 1) / 2).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  exact_mod_cast hcard

end InnerApproxAndScore

/-! ### Algorithms 1–4: Phase 1/2 cut generation, pruning, and Single-IP equivalence -/

section VerificationAlgorithms

/-- Phase 1 variable-fixing cuts at layer 1 (`ℓ = 0`) over `perturbedInputs q p xbar ε`. -/
@[expose]
noncomputable def phaseOneInputCuts {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    Finset (Fin (net.width (0 : Fin (L + 2)).succ) × Bool) :=
  let := Classical.propDecidable
  Finset.univ.filter fun pair ↦
    varFixOpt (net.weight 0 pair.1) (signVal (!pair.2)) (net.perturbedInputs q p xbar ε) ≤
      signVal (!pair.2) * refThresholdInput q (net.weight 0 pair.1) (net.bias 0 pair.1) / 2

lemma phaseOneInputCuts_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    phaseOneInputCuts net q p xbar ε =
      (let := Classical.propDecidable
      Finset.univ.filter fun pair ↦
        varFixOpt (net.weight 0 pair.1) (signVal (!pair.2)) (net.perturbedInputs q p xbar ε) ≤
          signVal (!pair.2) * refThresholdInput q (net.weight 0 pair.1) (net.bias 0 pair.1) / 2) :=
  rfl

/-- Phase 1 variable-fixing cuts at hidden layer `k + 2` (`k : Fin L`) over `fixedSet _ Fprev`. -/
@[expose]
noncomputable def phaseOneHiddenCuts {L : ℕ} (net : BinarizedNetwork (L + 1)) (k : Fin L)
    (Fprev : Finset (Fin (net.width k.succ.castSucc.castSucc) × Bool)) :
    Finset (Fin (net.width k.succ.succ.castSucc) × Bool) :=
  let := Classical.propDecidable
  Finset.univ.filter fun pair ↦
    varFixOpt (net.weight k.succ.castSucc pair.1) (signVal (!pair.2)) (fixedSet _ Fprev) ≤
      signVal (!pair.2) * (refThresholdHidden (net.weight k.succ.castSucc pair.1)
        (net.bias k.succ.castSucc pair.1) : ℝ) / 2

lemma phaseOneHiddenCuts_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (k : Fin L)
    (Fprev : Finset (Fin (net.width k.succ.castSucc.castSucc) × Bool)) :
    phaseOneHiddenCuts net k Fprev =
      (let := Classical.propDecidable
      Finset.univ.filter fun pair ↦
        varFixOpt (net.weight k.succ.castSucc pair.1) (signVal (!pair.2)) (fixedSet _ Fprev) ≤
          signVal (!pair.2) * (refThresholdHidden (net.weight k.succ.castSucc pair.1)
            (net.bias k.succ.castSucc pair.1) : ℝ) / 2) :=
  rfl

/-- Recursive Phase 1 variable-fixing sets across all hidden layers `ℓ : Fin (L + 1)`. -/
@[expose]
noncomputable def phaseOneFixedCuts {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    (ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool) :=
  Fin.induction
    (phaseOneInputCuts net q p xbar ε)
    (fun k ih ↦ phaseOneHiddenCuts net k ih)

lemma phaseOneFixedCuts_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    phaseOneFixedCuts net q p xbar ε =
      Fin.induction
        (phaseOneInputCuts net q p xbar ε)
        (fun k ih ↦ phaseOneHiddenCuts net k ih) :=
  rfl

@[simp]
lemma phaseOneFixedCuts_zero {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    phaseOneFixedCuts net q p xbar ε 0 = phaseOneInputCuts net q p xbar ε :=
  show phaseOneFixedCuts net q p xbar ε 0 = phaseOneInputCuts net q p xbar ε from
    Fin.induction_zero ..

@[simp]
lemma phaseOneFixedCuts_succ {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (k : Fin L) :
    phaseOneFixedCuts net q p xbar ε k.succ =
      phaseOneHiddenCuts net k (phaseOneFixedCuts net q p xbar ε k.castSucc) :=
  show phaseOneFixedCuts net q p xbar ε k.succ =
      phaseOneHiddenCuts net k (phaseOneFixedCuts net q p xbar ε k.castSucc) from
    Fin.induction_succ ..

/-- Phase 1 outer approximation family `(X^0, X_out^1, ..., X_out^L)` across all layers
`0 ≤ ℓ ≤ L + 1`. -/
@[expose]
noncomputable def phaseOneOuter {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    (ℓ : Fin (L + 2)) → Set (Fin (net.width ℓ.castSucc) → ℝ) :=
  Fin.cases (net.perturbedInputs q p xbar ε) fun ℓ ↦
    fixedSet _ (phaseOneFixedCuts net q p xbar ε ℓ)

lemma phaseOneOuter_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    phaseOneOuter net q p xbar ε =
      Fin.cases (net.perturbedInputs q p xbar ε) fun ℓ ↦
        fixedSet _ (phaseOneFixedCuts net q p xbar ε ℓ) :=
  rfl

@[simp]
lemma phaseOneOuter_zero {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    phaseOneOuter net q p xbar ε 0 = net.perturbedInputs q p xbar ε :=
  show phaseOneOuter net q p xbar ε 0 = net.perturbedInputs q p xbar ε from Fin.cases_zero ..

@[simp]
lemma phaseOneOuter_succ {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (ℓ : Fin (L + 1)) :
    phaseOneOuter net q p xbar ε ℓ.succ =
      fixedSet _ (phaseOneFixedCuts net q p xbar ε ℓ) :=
  show phaseOneOuter net q p xbar ε ℓ.succ =
      fixedSet _ (phaseOneFixedCuts net q p xbar ε ℓ) from
    Fin.cases_succ ..

/-- Phase 1 outer approximations satisfy `StepSoundOuter` unconditionally when `0 < q`. -/
theorem phaseOneOuter_stepSound {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    StepSoundOuter net (phaseOneOuter net q p xbar ε) := by
  classical
  intro k
  cases k using Fin.cases with
  | zero =>
    intro x hx
    change x ∈ net.perturbedInputs q p xbar ε at hx
    rw [phaseOneOuter_succ, phaseOneFixedCuts_zero]
    change (fun i ↦ binaryStep (net.layerAffine 0 x i)) ∈
      fixedSet _ (phaseOneInputCuts net q p xbar ε)
    rw [mem_fixedSet_iff]
    refine ⟨fun i ↦ binaryStep_isBinary _, fun pair hpair ↦ ?_⟩
    simp only [phaseOneInputCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hpair
    have hne : (net.perturbedInputs q p xbar ε).Nonempty := ⟨x, hx⟩
    have hbdd : BddAbove (varFixObjSet (net.weight 0 pair.1) (signVal (!pair.2))
        (net.perturbedInputs q p xbar ε)) :=
      bddAbove_varFixObjSet_of_quantizedBox _ _ fun _ hx' ↦ hx'.1
    have hle := (varFixOpt_le_iff _ _ hne hbdd _).mp hpair x hx
    have hfix := (net.input_propEqui hq pair.1 (signVal_eq_neg_one_or_one (!pair.2)) hx.1).mp hle
    simpa [one_sub_signVal_div_two] using hfix
  | succ k' =>
    intro x hx
    change x ∈ fixedSet _ (phaseOneFixedCuts net q p xbar ε k'.castSucc) at hx
    rw [phaseOneOuter_succ, phaseOneFixedCuts_succ, mem_fixedSet_iff]
    refine ⟨fun i ↦ binaryStep_isBinary _, fun pair hpair ↦ ?_⟩
    simp only [phaseOneHiddenCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hpair
    have hne : (fixedSet _ (phaseOneFixedCuts net q p xbar ε k'.castSucc)).Nonempty := ⟨x, hx⟩
    have hbdd : BddAbove (varFixObjSet (net.weight k'.succ.castSucc pair.1) (signVal (!pair.2))
        (fixedSet _ (phaseOneFixedCuts net q p xbar ε k'.castSucc))) :=
      bddAbove_varFixObjSet_of_binary _ _ (fixedSet_subset_binary _ _)
    have hle := (varFixOpt_le_iff _ _ hne hbdd _).mp hpair x hx
    have hfix := (net.hidden_propEqui k'.succ.castSucc pair.1
      (signVal_eq_neg_one_or_one (!pair.2)) hx.1).mp hle
    simpa [one_sub_signVal_div_two] using hfix

/-- Every reachable layer `X^ℓ` is contained in the Phase 1 outer approximation. -/
theorem reachableLayer_subset_phaseOneOuter {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) :
    ∀ ℓ : Fin (L + 2), net.reachableLayer q p xbar ε ℓ ⊆ phaseOneOuter net q p xbar ε ℓ :=
  net.reachableLayer_subset_of_stepSoundOuter q p xbar ε (by rw [phaseOneOuter_zero])
    (phaseOneOuter_stepSound net hq p xbar ε)

/-- When `xbar ∈ quantizedBox` and `0 ≤ ε`, every Phase 1 fixing set `F^ℓ` is functional, so
the closed-form `varFixOpt_fixedSet_eq_of_functional` formula applies at every layer `ℓ ≥ 2`. -/
theorem phaseOneFixedCuts_functional {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q)
    (p : ENNReal) {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    {ε : ℝ} (hε : 0 ≤ ε) (ℓ : Fin (L + 1)) :
    IsFunctionalFixing (phaseOneFixedCuts net q p xbar ε ℓ) := by
  apply isFunctionalFixing_of_fixedSet_nonempty
  rw [← phaseOneOuter_succ net q p xbar ε ℓ]
  exact (net.reachableLayer_nonempty q p hxbar hε ℓ.succ).mono
    (reachableLayer_subset_phaseOneOuter net hq p xbar ε ℓ.succ)

/-- Inner-approximation pruning test for candidate variable fixings. -/
@[expose]
def isVarFixPrunedByInApprox {n : ℕ} (Xin_ℓ : Finset (Fin n → ℝ)) (i : Fin n) (c : ℝ) : Prop :=
  ∃ x ∈ Xin_ℓ, (c - 1) / 2 < c * x i

lemma isVarFixPrunedByInApprox_def {n : ℕ} (Xin_ℓ : Finset (Fin n → ℝ)) (i : Fin n) (c : ℝ) :
    isVarFixPrunedByInApprox Xin_ℓ i c = (∃ x ∈ Xin_ℓ, (c - 1) / 2 < c * x i) :=
  rfl

@[simp, grind =]
lemma isVarFixPrunedByInApprox_iff {n : ℕ} (Xin_ℓ : Finset (Fin n → ℝ)) (i : Fin n) (c : ℝ) :
    isVarFixPrunedByInApprox Xin_ℓ i c ↔ ∃ x ∈ Xin_ℓ, (c - 1) / 2 < c * x i :=
  Iff.rfl

/-- Soundness of inner-approximation pruning for variable fixing. -/
theorem not_varFix_of_isVarFixPrunedByInApprox {n : ℕ} {Xin_ℓ : Finset (Fin n → ℝ)}
    {Xout : Set (Fin n → ℝ)} (hsub : (Xin_ℓ : Set (Fin n → ℝ)) ⊆ Xout)
    {i : Fin n} {b : Bool} (hprune : isVarFixPrunedByInApprox Xin_ℓ i (signVal b)) :
    ¬ ∀ x ∈ Xout, IsVarFixed x i (signVal b) := by
  intro hall
  obtain ⟨x, hxIn, hgt⟩ := hprune
  have heq := (isVarFixed_iff_mul_eq x i (signVal_eq_neg_one_or_one b)).mp (hall x (hsub hxIn))
  linarith

/-- Inner-approximation pruning test for candidate two-variable inequalities. -/
@[expose]
def isTwoVarPrunedByInApprox {n : ℕ} (Xin_ℓ : Finset (Fin n → ℝ))
    (i : Fin n) (ci : ℝ) (k : Fin n) (ck : ℝ) : Prop :=
  ∃ x ∈ Xin_ℓ, (ci + ck) / 2 < ci * x i + ck * x k

lemma isTwoVarPrunedByInApprox_def {n : ℕ} (Xin_ℓ : Finset (Fin n → ℝ))
    (i : Fin n) (ci : ℝ) (k : Fin n) (ck : ℝ) :
    isTwoVarPrunedByInApprox Xin_ℓ i ci k ck =
      (∃ x ∈ Xin_ℓ, (ci + ck) / 2 < ci * x i + ck * x k) :=
  rfl

@[simp, grind =]
lemma isTwoVarPrunedByInApprox_iff {n : ℕ} (Xin_ℓ : Finset (Fin n → ℝ))
    (i : Fin n) (ci : ℝ) (k : Fin n) (ck : ℝ) :
    isTwoVarPrunedByInApprox Xin_ℓ i ci k ck ↔
      ∃ x ∈ Xin_ℓ, (ci + ck) / 2 < ci * x i + ck * x k :=
  Iff.rfl

/-- Soundness of inner-approximation pruning for two-variable inequalities. -/
theorem not_twoVarIneq_of_isTwoVarPrunedByInApprox {n : ℕ} {Xin_ℓ : Finset (Fin n → ℝ)}
    {Xout : Set (Fin n → ℝ)} (hsub : (Xin_ℓ : Set (Fin n → ℝ)) ⊆ Xout)
    {i k : Fin n} {ci ck : ℝ}
    (hprune : isTwoVarPrunedByInApprox Xin_ℓ i ci k ck) :
    ¬ ∀ x ∈ Xout, IsTwoVarIneq x i k ci ck := by
  intro hall
  obtain ⟨x, hxIn, hgt⟩ := hprune
  have hle := (isTwoVarIneq_iff x i k ci ck).mp (hall x (hsub hxIn))
  linarith

/-- Select an optimal witness `{x*} ⊆ S` achieving `varFixOpt w c S` when `S` is finite and
nonempty (and `∅` when `S` is empty). -/
@[expose]
noncomputable def chooseOptWitness {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    {S : Set (Fin n → ℝ)} (hfin : S.Finite) : Finset (Fin n → ℝ) :=
  let := Classical.propDecidable
  if hne : S.Nonempty then
    let f : (Fin n → ℝ) → ℝ := fun x ↦ c * ∑ j, ((w j : ℤ) : ℝ) * x j
    {Classical.choose (Finset.mem_image.mp
      (Finset.max'_mem (hfin.toFinset.image f)
        (((Set.Finite.toFinset_nonempty hfin).mpr hne).image f)))}
  else ∅

lemma chooseOptWitness_def {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    {S : Set (Fin n → ℝ)} (hfin : S.Finite) :
    chooseOptWitness w c hfin =
      (let := Classical.propDecidable
      if hne : S.Nonempty then
        let f : (Fin n → ℝ) → ℝ := fun x ↦ c * ∑ j, ((w j : ℤ) : ℝ) * x j
        {Classical.choose (Finset.mem_image.mp
          (Finset.max'_mem (hfin.toFinset.image f)
            (((Set.Finite.toFinset_nonempty hfin).mpr hne).image f)))}
      else ∅) :=
  rfl

theorem chooseOptWitness_subset {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    {S : Set (Fin n → ℝ)} (hfin : S.Finite) :
    (chooseOptWitness w c hfin : Set (Fin n → ℝ)) ⊆ S := by
  classical
  rw [chooseOptWitness]
  split_ifs with hne
  · intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact hfin.mem_toFinset.mp (Classical.choose_spec (Finset.mem_image.mp
      (Finset.max'_mem _ _))).1
  · simp

/-- Unfixed neurons `N^ℓ \ F^ℓ` not yet constrained by `F`. -/
@[expose]
noncomputable def unfixedNeurons {n : ℕ} (F : Finset (Fin n × Bool)) : Finset (Fin n) :=
  let := Classical.propDecidable
  Finset.univ.filter fun i ↦ ∀ v : Bool, (i, v) ∉ F

lemma unfixedNeurons_def {n : ℕ} (F : Finset (Fin n × Bool)) :
    unfixedNeurons F =
      (let := Classical.propDecidable
      Finset.univ.filter fun i ↦ ∀ v : Bool, (i, v) ∉ F) :=
  rfl

/-- Candidate variable fixings `(i, b)` for unfixed neurons `i ∈ N^ℓ \ F^ℓ`. -/
@[expose]
noncomputable def phaseTwoVarCandidates {n : ℕ} (F : Finset (Fin n × Bool)) :
    List (Fin n × Bool) :=
  let := Classical.propDecidable
  (unfixedNeurons F).toList.flatMap fun i ↦ [(i, true), (i, false)]

lemma phaseTwoVarCandidates_def {n : ℕ} (F : Finset (Fin n × Bool)) :
    phaseTwoVarCandidates F =
      (let := Classical.propDecidable
      (unfixedNeurons F).toList.flatMap fun i ↦ [(i, true), (i, false)]) :=
  rfl

/-- Candidate two-variable inequalities `P^ℓ = {(i, c_i, k, c_k) : i, k ∈ N^ℓ \ F^ℓ, i < k}`. -/
@[expose]
noncomputable def twoVarCandidates {n : ℕ} (F : Finset (Fin n × Bool)) :
    Finset (Fin n × Bool × Fin n × Bool) :=
  let := Classical.propDecidable
  Finset.univ.filter fun c ↦
    c.1 < c.2.2.1 ∧ (∀ v : Bool, (c.1, v) ∉ F) ∧ (∀ v : Bool, (c.2.2.1, v) ∉ F)

lemma twoVarCandidates_def {n : ℕ} (F : Finset (Fin n × Bool)) :
    twoVarCandidates F =
      (let := Classical.propDecidable
      Finset.univ.filter fun c ↦
        c.1 < c.2.2.1 ∧ (∀ v : Bool, (c.1, v) ∉ F) ∧ (∀ v : Bool, (c.2.2.1, v) ∉ F)) :=
  rfl

/-- Candidate two-variable inequalities sorted in descending order of `candidateScore`. -/
@[expose]
noncomputable def sortedTwoVarCandidates {n : ℕ} (Xin_ℓ : Finset (Fin n → ℝ))
    (F : Finset (Fin n × Bool)) : List (Fin n × Bool × Fin n × Bool) :=
  let := Classical.propDecidable
  (twoVarCandidates F).toList.mergeSort fun a b ↦
    decide (candidateScore Xin_ℓ b.1 (signVal b.2.1) b.2.2.1 (signVal b.2.2.2) ≤
      candidateScore Xin_ℓ a.1 (signVal a.2.1) a.2.2.1 (signVal a.2.2.2))

lemma sortedTwoVarCandidates_def {n : ℕ} (Xin_ℓ : Finset (Fin n → ℝ))
    (F : Finset (Fin n × Bool)) :
    sortedTwoVarCandidates Xin_ℓ F =
      (let := Classical.propDecidable
      (twoVarCandidates F).toList.mergeSort fun a b ↦
        decide (candidateScore Xin_ℓ b.1 (signVal b.2.1) b.2.2.1 (signVal b.2.2.2) ≤
          candidateScore Xin_ℓ a.1 (signVal a.2.1) a.2.2.1 (signVal a.2.2.2))) :=
  rfl

/-- Single candidate step of Phase 2 variable fixing with inner-approximation pruning. -/
@[expose]
noncomputable def phaseTwoFixVarStep {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (ℓ : Fin (L + 1)) {Xprev : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hfin : Xprev.Finite)
    (state : InApprox net × Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (cand : Fin (net.width ℓ.succ.castSucc) × Bool) :
    InApprox net × Finset (Fin (net.width ℓ.succ.castSucc) × Bool) :=
  let (Xin, F) := state
  let (i, b) := cand
  @ite _ (isVarFixPrunedByInApprox (Xin ℓ.succ) i (signVal b)) (Classical.propDecidable _)
    state
    (let Xf := chooseOptWitness (net.weight ℓ.castSucc i) (signVal b) hfin
     let Xin' := updateInApprox net ℓ.succ Xin (stepLayerFinset net ℓ Xf)
     let F' := @ite _ (varFixOpt (net.weight ℓ.castSucc i) (signVal b) Xprev ≤
         signVal b * net.layerRefThreshold q ℓ.castSucc i / 2) (Classical.propDecidable _)
       (insert (i, !b) F) F
     (Xin', F'))

lemma phaseTwoFixVarStep_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (ℓ : Fin (L + 1)) {Xprev : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hfin : Xprev.Finite)
    (state : InApprox net × Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (cand : Fin (net.width ℓ.succ.castSucc) × Bool) :
    phaseTwoFixVarStep net q ℓ hfin state cand =
      (let (Xin, F) := state
       let (i, b) := cand
       @ite _ (isVarFixPrunedByInApprox (Xin ℓ.succ) i (signVal b)) (Classical.propDecidable _)
         state
         (let Xf := chooseOptWitness (net.weight ℓ.castSucc i) (signVal b) hfin
          let Xin' := updateInApprox net ℓ.succ Xin (stepLayerFinset net ℓ Xf)
          let F' := @ite _ (varFixOpt (net.weight ℓ.castSucc i) (signVal b) Xprev ≤
              signVal b * net.layerRefThreshold q ℓ.castSucc i / 2) (Classical.propDecidable _)
            (insert (i, !b) F) F
          (Xin', F'))) :=
  rfl

/-- Phase 2 variable-fixing pass over all unfixed candidate neurons at layer `ℓ`. -/
@[expose]
noncomputable def phaseTwoFixVar {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (ℓ : Fin (L + 1)) {Xprev : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hfin : Xprev.Finite)
    (Xin : InApprox net) (F : Finset (Fin (net.width ℓ.succ.castSucc) × Bool)) :
    InApprox net × Finset (Fin (net.width ℓ.succ.castSucc) × Bool) :=
  (phaseTwoVarCandidates F).foldl (phaseTwoFixVarStep net q ℓ hfin) (Xin, F)

lemma phaseTwoFixVar_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (ℓ : Fin (L + 1)) {Xprev : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hfin : Xprev.Finite)
    (Xin : InApprox net) (F : Finset (Fin (net.width ℓ.succ.castSucc) × Bool)) :
    phaseTwoFixVar net q ℓ hfin Xin F =
      (phaseTwoVarCandidates F).foldl (phaseTwoFixVarStep net q ℓ hfin) (Xin, F) :=
  rfl

/-- Single candidate step of two-variable cut generation with consecutive-failure bound
`maxFail`. -/
@[expose]
noncomputable def genTwoVarIneqStep {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (ℓ : Fin (L + 1)) {Xprev : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hfin : Xprev.Finite) (maxFail : ℕ)
    (state : InApprox net ×
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool ×
        Fin (net.width ℓ.succ.castSucc) × Bool) × ℕ)
    (cand : Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool) :
    InApprox net ×
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool ×
        Fin (net.width ℓ.succ.castSucc) × Bool) × ℕ :=
  let (Xin, C, failCount) := state
  let (i, bi, k, bk) := cand
  if maxFail ≤ failCount then
    state
  else @ite _ (isTwoVarPrunedByInApprox (Xin ℓ.succ) i (signVal bi) k (signVal bk))
    (Classical.propDecidable _)
    state
    (let Fset := twoVarIneqFeasSet (net.weight ℓ.castSucc k)
      (net.layerRefThreshold q ℓ.castSucc k) (signVal bk) Xprev
     let hFfin : Fset.Finite := hfin.subset (twoVarIneqFeasSet_subset _ _ _ Xprev)
     let Xf := chooseOptWitness (net.weight ℓ.castSucc i) (signVal bi) hFfin
     let Xin' := updateInApprox net ℓ.succ Xin (stepLayerFinset net ℓ Xf)
     @ite _ (Fset = ∅ ∨
         twoVarIneqOpt (net.weight ℓ.castSucc i) (net.weight ℓ.castSucc k)
             (net.layerRefThreshold q ℓ.castSucc k) (signVal bi) (signVal bk) Xprev ≤
           signVal bi * net.layerRefThreshold q ℓ.castSucc i / 2)
       (Classical.propDecidable _)
       (Xin', insert (i, bi, k, bk) C, 0)
       (Xin', C, failCount + 1))

lemma genTwoVarIneqStep_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (ℓ : Fin (L + 1)) {Xprev : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hfin : Xprev.Finite) (maxFail : ℕ)
    (state : InApprox net ×
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool ×
        Fin (net.width ℓ.succ.castSucc) × Bool) × ℕ)
    (cand : Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool) :
    genTwoVarIneqStep net q ℓ hfin maxFail state cand =
      (let (Xin, C, failCount) := state
       let (i, bi, k, bk) := cand
       if maxFail ≤ failCount then
         state
       else @ite _ (isTwoVarPrunedByInApprox (Xin ℓ.succ) i (signVal bi) k (signVal bk))
         (Classical.propDecidable _)
         state
         (let Fset := twoVarIneqFeasSet (net.weight ℓ.castSucc k)
           (net.layerRefThreshold q ℓ.castSucc k) (signVal bk) Xprev
          let hFfin : Fset.Finite := hfin.subset (twoVarIneqFeasSet_subset _ _ _ Xprev)
          let Xf := chooseOptWitness (net.weight ℓ.castSucc i) (signVal bi) hFfin
          let Xin' := updateInApprox net ℓ.succ Xin (stepLayerFinset net ℓ Xf)
          @ite _ (Fset = ∅ ∨
              twoVarIneqOpt (net.weight ℓ.castSucc i) (net.weight ℓ.castSucc k)
                  (net.layerRefThreshold q ℓ.castSucc k) (signVal bi) (signVal bk) Xprev ≤
                signVal bi * net.layerRefThreshold q ℓ.castSucc i / 2)
            (Classical.propDecidable _)
            (Xin', insert (i, bi, k, bk) C, 0)
            (Xin', C, failCount + 1))) :=
  rfl

/-- Phase 2 two-variable inequality generation pass over sorted candidates at layer `ℓ`. -/
@[expose]
noncomputable def genTwoVarIneq {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (ℓ : Fin (L + 1)) {Xprev : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hfin : Xprev.Finite) (maxFail : ℕ) (Xin : InApprox net)
    (F : Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (C : Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool)) :
    InApprox net ×
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool) :=
  let res := (sortedTwoVarCandidates (Xin ℓ.succ) F).foldl
    (genTwoVarIneqStep net q ℓ hfin maxFail) (Xin, C, 0)
  (res.1, res.2.1)

lemma genTwoVarIneq_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (ℓ : Fin (L + 1)) {Xprev : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hfin : Xprev.Finite) (maxFail : ℕ) (Xin : InApprox net)
    (F : Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (C : Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool)) :
    genTwoVarIneq net q ℓ hfin maxFail Xin F C =
      (let res := (sortedTwoVarCandidates (Xin ℓ.succ) F).foldl
         (genTwoVarIneqStep net q ℓ hfin maxFail) (Xin, C, 0)
       (res.1, res.2.1)) :=
  rfl

private lemma castSucc_ne_succ {n : ℕ} (ℓ : Fin n) : ℓ.castSucc ≠ ℓ.succ := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

private lemma stepLayerFinset_subset_of_step {L : ℕ} (net : BinarizedNetwork (L + 1))
    (ℓ : Fin (L + 1)) {S : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    {T : Set (Fin (net.width ℓ.succ.castSucc) → ℝ)}
    (hstep : ∀ x ∈ S, (fun t ↦ binaryStep (net.layerAffine ℓ.castSucc x t)) ∈ T)
    {Xf : Finset (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hXf : (Xf : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)) ⊆ S) :
    (stepLayerFinset net ℓ Xf : Set (Fin (net.width ℓ.succ.castSucc) → ℝ)) ⊆ T := by
  rintro _ hy
  simp only [stepLayerFinset, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact hstep x (hXf hx)

private lemma subset_hiddenOuterApprox_insert_varFix_of_not_pruned {n : ℕ}
    {Xin_ℓ : Finset (Fin n → ℝ)} {F : Finset (Fin n × Bool)}
    {C : Finset (Fin n × Bool × Fin n × Bool)} {i : Fin n} {b : Bool}
    (hsub : (Xin_ℓ : Set (Fin n → ℝ)) ⊆ hiddenOuterApprox n F C)
    (hnot : ¬ isVarFixPrunedByInApprox Xin_ℓ i (signVal b)) :
    (Xin_ℓ : Set (Fin n → ℝ)) ⊆ hiddenOuterApprox n (insert (i, !b) F) C := by
  intro x hx
  rw [hiddenOuterApprox_insert_varFix]
  refine ⟨hsub hx, (hsub hx).1.1, ?_⟩
  rw [isVarFixed_iff_mul_eq x i (signVal_eq_neg_one_or_one b)]
  have hle : signVal b * x i ≤ (signVal b - 1) / 2 := by
    by_contra hlt
    exact hnot ⟨x, hx, not_le.mp hlt⟩
  rcases (hsub hx).1.1 i with hx_bin | hx_bin <;>
    rcases signVal_eq_neg_one_or_one b with hb | hb <;>
    rw [hx_bin, hb] at hle ⊢ <;>
    linarith

private lemma subset_hiddenOuterApprox_insert_twoVar_of_not_pruned {n : ℕ}
    {Xin_ℓ : Finset (Fin n → ℝ)} {F : Finset (Fin n × Bool)}
    {C : Finset (Fin n × Bool × Fin n × Bool)} {i k : Fin n} {bi bk : Bool}
    (hsub : (Xin_ℓ : Set (Fin n → ℝ)) ⊆ hiddenOuterApprox n F C)
    (hnot : ¬ isTwoVarPrunedByInApprox Xin_ℓ i (signVal bi) k (signVal bk)) :
    (Xin_ℓ : Set (Fin n → ℝ)) ⊆ hiddenOuterApprox n F (insert (i, bi, k, bk) C) := by
  intro x hx
  rw [hiddenOuterApprox_insert_twoVar]
  refine ⟨hsub hx, (hsub hx).1.1, ?_⟩
  rw [isTwoVarIneq_iff]
  by_contra hlt
  exact hnot ⟨x, hx, not_le.mp hlt⟩

private theorem varFix_cut_valid_at_layer {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (ℓ : Fin (L + 1))
    {Xprev : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hXprev_box : ∀ x ∈ Xprev, ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hXprev_dom : ∀ x ∈ Xprev,
      (ℓ = 0 → ∀ j, ∃ k : ℕ, (k : ℝ) = (q : ℝ) * x j) ∧
      (ℓ ≠ 0 → ∀ j, Optimization.IsBinary (x j)))
    (i : Fin (net.width ℓ.succ.castSucc)) (b : Bool)
    (hopt : varFixOpt (net.weight ℓ.castSucc i) (signVal b) Xprev ≤
      signVal b * net.layerRefThreshold q ℓ.castSucc i / 2) :
    ∀ x ∈ Xprev,
      (fun t ↦ binaryStep (net.layerAffine ℓ.castSucc x t)) ∈
        {y | (∀ j, Optimization.IsBinary (y j)) ∧ IsVarFixed y i (signVal b)} := by
  intro x hx
  refine ⟨fun j ↦ binaryStep_isBinary _, ?_⟩
  rw [isVarFixed_iff]
  have hbdd : BddAbove (varFixObjSet (net.weight ℓ.castSucc i) (signVal b) Xprev) :=
    bddAbove_varFixObjSet_of_box _ _ hXprev_box
  have hle := (varFixOpt_le_iff _ _ ⟨x, hx⟩ hbdd _).mp hopt x hx
  cases ℓ using Fin.cases with
  | zero =>
    simp only [BinarizedNetwork.layerRefThreshold_def, Fin.val_castSucc, Fin.val_zero,
      ↓reduceIte] at hle
    have hx_q : x ∈ quantizedBox (net.width 0) q := ⟨hXprev_box x hx, (hXprev_dom x hx).1 rfl⟩
    exact (net.input_propEqui hq i (signVal_eq_neg_one_or_one b) hx_q).mp hle
  | succ k =>
    simp only [BinarizedNetwork.layerRefThreshold_def, Fin.val_castSucc, Fin.val_succ,
      Nat.succ_ne_zero, ↓reduceIte] at hle
    exact (net.hidden_propEqui k.succ.castSucc i (signVal_eq_neg_one_or_one b)
      ((hXprev_dom x hx).2 (Fin.succ_ne_zero k))).mp hle

private theorem twoVar_cut_valid_at_layer {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (ℓ : Fin (L + 1))
    {Xprev : Set (Fin (net.width ℓ.castSucc.castSucc) → ℝ)}
    (hXprev_box : ∀ x ∈ Xprev, ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hXprev_dom : ∀ x ∈ Xprev,
      (ℓ = 0 → ∀ j, ∃ k : ℕ, (k : ℝ) = (q : ℝ) * x j) ∧
      (ℓ ≠ 0 → ∀ j, Optimization.IsBinary (x j)))
    (i k : Fin (net.width ℓ.succ.castSucc)) (bi bk : Bool)
    (hopt : twoVarIneqFeasSet (net.weight ℓ.castSucc k)
          (net.layerRefThreshold q ℓ.castSucc k) (signVal bk) Xprev = ∅ ∨
        twoVarIneqOpt (net.weight ℓ.castSucc i) (net.weight ℓ.castSucc k)
            (net.layerRefThreshold q ℓ.castSucc k) (signVal bi) (signVal bk) Xprev ≤
          signVal bi * net.layerRefThreshold q ℓ.castSucc i / 2) :
    ∀ x ∈ Xprev,
      (fun t ↦ binaryStep (net.layerAffine ℓ.castSucc x t)) ∈
        {y | (∀ j, Optimization.IsBinary (y j)) ∧
          IsTwoVarIneq y i k (signVal bi) (signVal bk)} := by
  intro x hx
  refine ⟨fun j ↦ binaryStep_isBinary _, ?_⟩
  let y : Fin (net.width ℓ.succ.castSucc) → ℝ :=
    fun t ↦ binaryStep (net.layerAffine ℓ.castSucc x t)
  by_cases hfix_k : y k = (1 - signVal bk) / 2
  · exact isTwoVarIneq_of_isVarFixed_right (binaryStep_isBinary _)
      (signVal_eq_neg_one_or_one bi) (signVal_eq_neg_one_or_one bk) hfix_k
  · have hact_k : y k = (1 + signVal bk) / 2 := by
      rcases binaryStep_isBinary (net.layerAffine ℓ.castSucc x k) with hy | hy <;>
        rcases signVal_eq_neg_one_or_one bk with hbk | hbk <;>
        { dsimp only [y] at hfix_k ⊢
          simp only [hy, hbk] at hfix_k ⊢
          norm_num at * }
    have hbdd : BddAbove (varFixObjSet (net.weight ℓ.castSucc i) (signVal bi)
        (twoVarIneqFeasSet (net.weight ℓ.castSucc k) (net.layerRefThreshold q ℓ.castSucc k)
          (signVal bk) Xprev)) :=
      bddAbove_twoVarIneqObjSet_of_box _ _ _ _ _ hXprev_box
    cases ℓ using Fin.cases with
    | zero =>
      have hx_q : x ∈ quantizedBox (net.width 0) q := ⟨hXprev_box x hx, (hXprev_dom x hx).1 rfl⟩
      have hgt_k : signVal bk * refThresholdInput q (net.weight 0 k) (net.bias 0 k) / 2 <
          signVal bk * ∑ j, ((net.weight 0 k j : ℤ) : ℝ) * x j :=
        (net.input_propEqui_gt hq k (signVal_eq_neg_one_or_one bk) hx_q).mpr hact_k
      have hx_feas : x ∈ twoVarIneqFeasSet (net.weight (0 : Fin (L + 1)).castSucc k)
          (net.layerRefThreshold q (0 : Fin (L + 1)).castSucc k) (signVal bk) Xprev := by
        rw [mem_twoVarIneqFeasSet_iff]
        refine ⟨hx, ?_⟩
        simp only [BinarizedNetwork.layerRefThreshold_def, Fin.val_castSucc, Fin.val_zero,
          ↓reduceIte]
        exact hgt_k.le
      rcases hopt with hFempty | hopt_le
      · rw [hFempty] at hx_feas
        exact hx_feas.elim
      · have hle := (varFixOpt_le_iff _ _ ⟨x, hx_feas⟩ hbdd _).mp hopt_le x hx_feas
        simp only [BinarizedNetwork.layerRefThreshold_def, Fin.val_castSucc, Fin.val_zero,
          ↓reduceIte] at hle
        have hfix_i := (net.input_propEqui hq i (signVal_eq_neg_one_or_one bi) hx_q).mp hle
        exact isTwoVarIneq_of_isVarFixed_left (binaryStep_isBinary _)
          (signVal_eq_neg_one_or_one bi) (signVal_eq_neg_one_or_one bk) hfix_i
    | succ m =>
      have hx_b := (hXprev_dom x hx).2 (Fin.succ_ne_zero m)
      have hgt_k : signVal bk * (refThresholdHidden (net.weight m.succ.castSucc k)
          (net.bias m.succ.castSucc k) : ℝ) / 2 <
          signVal bk * ∑ j, ((net.weight m.succ.castSucc k j : ℤ) : ℝ) * x j :=
        (net.hidden_propEqui_gt m.succ.castSucc k (signVal_eq_neg_one_or_one bk) hx_b).mpr hact_k
      have hx_feas : x ∈ twoVarIneqFeasSet (net.weight m.succ.castSucc k)
          (net.layerRefThreshold q m.succ.castSucc k) (signVal bk) Xprev := by
        rw [mem_twoVarIneqFeasSet_iff]
        refine ⟨hx, ?_⟩
        simp only [BinarizedNetwork.layerRefThreshold_def, Fin.val_castSucc, Fin.val_succ,
          Nat.succ_ne_zero, ↓reduceIte]
        exact hgt_k.le
      rcases hopt with hFempty | hopt_le
      · rw [hFempty] at hx_feas
        exact hx_feas.elim
      · have hle := (varFixOpt_le_iff _ _ ⟨x, hx_feas⟩ hbdd _).mp hopt_le x hx_feas
        simp only [BinarizedNetwork.layerRefThreshold_def, Fin.val_castSucc, Fin.val_succ,
          Nat.succ_ne_zero, ↓reduceIte] at hle
        have hfix_i := (net.hidden_propEqui m.succ.castSucc i
          (signVal_eq_neg_one_or_one bi) hx_b).mp hle
        exact isTwoVarIneq_of_isVarFixed_left (binaryStep_isBinary _)
          (signVal_eq_neg_one_or_one bi) (signVal_eq_neg_one_or_one bk) hfix_i

/-- `phaseTwoFixVar` shrinks `hiddenOuterApprox` validly while preserving `StepSoundOuter`
and the inner-approximation invariant `X_in^ℓ ⊆ X_out^ℓ`. -/
theorem phaseTwoFixVar_sound {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q)
    (ℓ : Fin (L + 1))
    {Xout : (m : Fin (L + 2)) → Set (Fin (net.width m.castSucc) → ℝ)}
    (hstep : StepSoundOuter net Xout) (hfin : (Xout ℓ.castSucc).Finite)
    (hXprev_box : ∀ x ∈ Xout ℓ.castSucc, ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hXprev_dom : ∀ x ∈ Xout ℓ.castSucc,
      (ℓ = 0 → ∀ j, ∃ k : ℕ, (k : ℝ) = (q : ℝ) * x j) ∧
      (ℓ ≠ 0 → ∀ j, Optimization.IsBinary (x j)))
    {Xin : InApprox net}
    {F : Finset (Fin (net.width ℓ.succ.castSucc) × Bool)}
    {C : Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool)}
    (hXout_eq : Xout ℓ.succ = hiddenOuterApprox _ F C)
    (hXin : ∀ m, (Xin m : Set _) ⊆ Xout m) :
    let res := phaseTwoFixVar net q ℓ hfin Xin F
    let Xout' := Function.update Xout ℓ.succ (hiddenOuterApprox _ res.2 C)
    hiddenOuterApprox _ res.2 C ⊆ hiddenOuterApprox _ F C ∧
      StepSoundOuter net Xout' ∧
      ∀ m, (res.1 m : Set _) ⊆ Xout' m := by
  classical
  have hfold : ∀ (cands : List (Fin (net.width ℓ.succ.castSucc) × Bool))
      (st : InApprox net × Finset (Fin (net.width ℓ.succ.castSucc) × Bool)),
      hiddenOuterApprox _ st.2 C ⊆ hiddenOuterApprox _ F C →
      StepSoundOuter net (Function.update Xout ℓ.succ (hiddenOuterApprox _ st.2 C)) →
      (∀ m, (st.1 m : Set _) ⊆ Function.update Xout ℓ.succ (hiddenOuterApprox _ st.2 C) m) →
      let res := cands.foldl (phaseTwoFixVarStep net q ℓ hfin) st
      hiddenOuterApprox _ res.2 C ⊆ hiddenOuterApprox _ F C ∧
        StepSoundOuter net (Function.update Xout ℓ.succ (hiddenOuterApprox _ res.2 C)) ∧
        ∀ m, (res.1 m : Set _) ⊆ Function.update Xout ℓ.succ (hiddenOuterApprox _ res.2 C) m := by
    intro cands
    induction cands with
    | nil => intro st hsub hst hxin; exact ⟨hsub, hst, hxin⟩
    | cons cand rest ih =>
      intro st hsub hst hxin
      obtain ⟨Xin_c, F_c⟩ := st
      obtain ⟨i, b⟩ := cand
      dsimp only [List.foldl_cons, phaseTwoFixVarStep]
      split_ifs with hprune hopt
      · exact ih (Xin_c, F_c) hsub hst hxin
      · let S_new := hiddenOuterApprox _ (insert (i, !b) F_c) C
        let Xout_c := Function.update Xout ℓ.succ (hiddenOuterApprox _ F_c C)
        let Xout_n := Function.update Xout ℓ.succ S_new
        have hS_sub : S_new ⊆ hiddenOuterApprox _ F_c C :=
          hiddenOuterApprox_mono _ (Finset.subset_insert _ _) Finset.Subset.rfl
        have hXout_n_eq : Xout_n = Function.update Xout_c ℓ.succ S_new := by
          funext m; simp [Xout_n, Xout_c]
        have hne : ℓ.castSucc ≠ ℓ.succ := castSucc_ne_succ ℓ
        have hvalid : ∀ x ∈ Xout_c ℓ.castSucc,
            (fun t ↦ binaryStep (net.layerAffine ℓ.castSucc x t)) ∈ S_new := by
          intro x hx
          have hx_prev : x ∈ Xout ℓ.castSucc := by simpa [Xout_c, hne] using hx
          dsimp only [S_new]
          rw [hiddenOuterApprox_insert_varFix]
          refine ⟨by simpa [Xout_c] using hst ℓ x hx,
            varFix_cut_valid_at_layer net hq ℓ hXprev_box hXprev_dom i b hopt x hx_prev⟩
        have hst_n : StepSoundOuter net Xout_n := by
          rw [hXout_n_eq]
          exact net.stepSoundOuter_update hst ℓ (by simpa [Xout_c] using hS_sub) hvalid
        have hxin_c' : ∀ m, (Xin_c m : Set _) ⊆ Xout_n m := by
          intro m
          by_cases hm : m = ℓ.succ
          · subst hm
            simpa [Xout_n, S_new] using subset_hiddenOuterApprox_insert_varFix_of_not_pruned
              (by simpa [Xout_c] using hxin ℓ.succ) hprune
          · simpa [Xout_n, Xout_c, hm] using hxin m
        have hXf_sub := stepLayerFinset_subset_of_step net ℓ
          (fun x hx ↦ by simpa [Xout_n] using hvalid x (by simpa [Xout_c, hne] using hx))
          (chooseOptWitness_subset (net.weight ℓ.castSucc i) (signVal b) hfin)
        exact ih _ (hS_sub.trans hsub) hst_n
          (updateInApprox_subset_outer net hst_n hxin_c' (by simpa [Xout_n] using hXf_sub))
      · let Xout_c := Function.update Xout ℓ.succ (hiddenOuterApprox _ F_c C)
        have hne : ℓ.castSucc ≠ ℓ.succ := castSucc_ne_succ ℓ
        have hXf_sub := stepLayerFinset_subset_of_step net ℓ
          (fun x hx ↦ hst ℓ x (by simpa [Xout_c, hne] using hx))
          (chooseOptWitness_subset (net.weight ℓ.castSucc i) (signVal b) hfin)
        exact ih _ hsub hst (updateInApprox_subset_outer net hst hxin hXf_sub)
  have hinit_eq : Function.update Xout ℓ.succ (hiddenOuterApprox _ F C) = Xout := by
    rw [← hXout_eq, Function.update_eq_self]
  refine hfold (phaseTwoVarCandidates F) (Xin, F) Set.Subset.rfl ?_ ?_
  · rwa [hinit_eq]
  · intro m; dsimp only; rw [hinit_eq]; exact hXin m

/-- `genTwoVarIneq` shrinks `hiddenOuterApprox` validly while preserving `StepSoundOuter`
and the inner-approximation invariant `X_in^ℓ ⊆ X_out^ℓ`. -/
theorem genTwoVarIneq_sound {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q)
    (ℓ : Fin (L + 1))
    {Xout : (m : Fin (L + 2)) → Set (Fin (net.width m.castSucc) → ℝ)}
    (hstep : StepSoundOuter net Xout) (hfin : (Xout ℓ.castSucc).Finite)
    (hXprev_box : ∀ x ∈ Xout ℓ.castSucc, ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hXprev_dom : ∀ x ∈ Xout ℓ.castSucc,
      (ℓ = 0 → ∀ j, ∃ k : ℕ, (k : ℝ) = (q : ℝ) * x j) ∧
      (ℓ ≠ 0 → ∀ j, Optimization.IsBinary (x j)))
    (maxFail : ℕ) {Xin : InApprox net}
    {F : Finset (Fin (net.width ℓ.succ.castSucc) × Bool)}
    {C : Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool)}
    (hXout_eq : Xout ℓ.succ = hiddenOuterApprox _ F C)
    (hXin : ∀ m, (Xin m : Set _) ⊆ Xout m) :
    let res := genTwoVarIneq net q ℓ hfin maxFail Xin F C
    let Xout' := Function.update Xout ℓ.succ (hiddenOuterApprox _ F res.2)
    hiddenOuterApprox _ F res.2 ⊆ hiddenOuterApprox _ F C ∧
      StepSoundOuter net Xout' ∧
      ∀ m, (res.1 m : Set _) ⊆ Xout' m := by
  classical
  have hfold : ∀ (cands : List (Fin (net.width ℓ.succ.castSucc) × Bool ×
      Fin (net.width ℓ.succ.castSucc) × Bool))
      (st : InApprox net × Finset (Fin (net.width ℓ.succ.castSucc) × Bool ×
        Fin (net.width ℓ.succ.castSucc) × Bool) × ℕ),
      hiddenOuterApprox _ F st.2.1 ⊆ hiddenOuterApprox _ F C →
      StepSoundOuter net (Function.update Xout ℓ.succ (hiddenOuterApprox _ F st.2.1)) →
      (∀ m, (st.1 m : Set _) ⊆ Function.update Xout ℓ.succ (hiddenOuterApprox _ F st.2.1) m) →
      let res := cands.foldl (genTwoVarIneqStep net q ℓ hfin maxFail) st
      hiddenOuterApprox _ F res.2.1 ⊆ hiddenOuterApprox _ F C ∧
        StepSoundOuter net (Function.update Xout ℓ.succ (hiddenOuterApprox _ F res.2.1)) ∧
        ∀ m, (res.1 m : Set _) ⊆ Function.update Xout ℓ.succ (hiddenOuterApprox _ F res.2.1) m := by
    intro cands
    induction cands with
    | nil => intro st hsub hst hxin; exact ⟨hsub, hst, hxin⟩
    | cons cand rest ih =>
      intro st hsub hst hxin
      obtain ⟨Xin_c, C_c, fc⟩ := st
      obtain ⟨i, bi, k, bk⟩ := cand
      dsimp only [List.foldl_cons, genTwoVarIneqStep]
      split_ifs with hfail hprune hopt
      · exact ih (Xin_c, C_c, fc) hsub hst hxin
      · exact ih (Xin_c, C_c, fc) hsub hst hxin
      · let S_new := hiddenOuterApprox _ F (insert (i, bi, k, bk) C_c)
        let Xout_c := Function.update Xout ℓ.succ (hiddenOuterApprox _ F C_c)
        let Xout_n := Function.update Xout ℓ.succ S_new
        have hS_sub : S_new ⊆ hiddenOuterApprox _ F C_c :=
          hiddenOuterApprox_mono _ Finset.Subset.rfl (Finset.subset_insert _ _)
        have hXout_n_eq : Xout_n = Function.update Xout_c ℓ.succ S_new := by
          funext m; simp [Xout_n, Xout_c]
        have hne : ℓ.castSucc ≠ ℓ.succ := castSucc_ne_succ ℓ
        have hvalid : ∀ x ∈ Xout_c ℓ.castSucc,
            (fun t ↦ binaryStep (net.layerAffine ℓ.castSucc x t)) ∈ S_new := by
          intro x hx
          have hx_prev : x ∈ Xout ℓ.castSucc := by simpa [Xout_c, hne] using hx
          dsimp only [S_new]
          rw [hiddenOuterApprox_insert_twoVar]
          refine ⟨by simpa [Xout_c] using hst ℓ x hx,
            twoVar_cut_valid_at_layer net hq ℓ hXprev_box hXprev_dom i k bi bk hopt x hx_prev⟩
        have hst_n : StepSoundOuter net Xout_n := by
          rw [hXout_n_eq]
          exact net.stepSoundOuter_update hst ℓ (by simpa [Xout_c] using hS_sub) hvalid
        have hxin_c' : ∀ m, (Xin_c m : Set _) ⊆ Xout_n m := by
          intro m
          by_cases hm : m = ℓ.succ
          · subst hm
            simpa [Xout_n, S_new] using subset_hiddenOuterApprox_insert_twoVar_of_not_pruned
              (by simpa [Xout_c] using hxin ℓ.succ) hprune
          · simpa [Xout_n, Xout_c, hm] using hxin m
        let hFfin : (twoVarIneqFeasSet (net.weight ℓ.castSucc k)
            (net.layerRefThreshold q ℓ.castSucc k) (signVal bk) (Xout ℓ.castSucc)).Finite :=
          hfin.subset (twoVarIneqFeasSet_subset _ _ _ _)
        have hXf_sub := stepLayerFinset_subset_of_step net ℓ
          (fun x hx ↦ by simpa [Xout_n] using hvalid x (by simpa [Xout_c, hne] using hx))
          ((chooseOptWitness_subset (net.weight ℓ.castSucc i) (signVal bi) hFfin).trans
            (twoVarIneqFeasSet_subset _ _ _ _))
        exact ih _ (hS_sub.trans hsub) hst_n
          (updateInApprox_subset_outer net hst_n hxin_c' (by simpa [Xout_n] using hXf_sub))
      · let Xout_c := Function.update Xout ℓ.succ (hiddenOuterApprox _ F C_c)
        have hne : ℓ.castSucc ≠ ℓ.succ := castSucc_ne_succ ℓ
        let hFfin : (twoVarIneqFeasSet (net.weight ℓ.castSucc k)
            (net.layerRefThreshold q ℓ.castSucc k) (signVal bk) (Xout ℓ.castSucc)).Finite :=
          hfin.subset (twoVarIneqFeasSet_subset _ _ _ _)
        have hXf_sub := stepLayerFinset_subset_of_step net ℓ
          (fun x hx ↦ hst ℓ x (by simpa [Xout_c, hne] using hx))
          ((chooseOptWitness_subset (net.weight ℓ.castSucc i) (signVal bi) hFfin).trans
            (twoVarIneqFeasSet_subset _ _ _ _))
        exact ih _ hsub hst (updateInApprox_subset_outer net hst hxin hXf_sub)
  have hinit_eq : Function.update Xout ℓ.succ (hiddenOuterApprox _ F C) = Xout := by
    rw [← hXout_eq, Function.update_eq_self]
  refine hfold (sortedTwoVarCandidates (Xin ℓ.succ) F) (Xin, C, 0) Set.Subset.rfl ?_ ?_
  · rwa [hinit_eq]
  · intro m; dsimp only; rw [hinit_eq]; exact hXin m

end VerificationAlgorithms

end Papers.arxiv_2510_01525
