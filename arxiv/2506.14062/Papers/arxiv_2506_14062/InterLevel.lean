module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilith Orion Hafner, Adriano Meligrana,
   "Exact and Efficient Sampling from Dynamic Discrete Distributions with Finite-Precision
   Weights", arXiv:2506.14062 (v2), https://arxiv.org/abs/2506.14062. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.DiscreteRejection.Basic
public import PaperLib.Probability.MonteCarlo.DiscreteRejection.GeometricCost
public import Papers.arxiv_2506_14062.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Inter-Level Rejection Sampling

This module formalizes exact inter-level rejection sampling for the Exact BUcket Sampling (EBUS)
algorithm of Hafner and Meligrana (`arXiv:2506.14062v2`).

Given normalized finite-precision weights across `N` exponent levels and a global shift `G`,
each nonempty level `ℓ` receives `A_ℓ = ⌊W_ℓ * 2 ^ G⌋ + 1` points: `q_ℓ = ⌊W_ℓ * 2 ^ G⌋` safe
points that accept immediately and one extra boundary point representing `f_ℓ = {W_ℓ * 2 ^ G}`.
One outer iteration draws `x` uniformly from `Fin A(G)` and scans levels from the highest
nonempty level down to `0`; on the boundary point of level `ℓ`, it invokes a lazy base-`2 ^ b`
fractional comparison subroutine until a strict digit inequality occurs or `0 ≤ s` is reached.

## Main declarations

- Boundary refinement: `boundaryRefinementStep`, `boundaryRefinementStep_def`,
  `boundaryRefinementPMF`, `boundaryRefinementPMF_eq`, `boundaryRefinementPMF_rec`,
  `boundaryRefinementPMF_eq_radixCompareLoopPMF`, `map_fst_boundaryRefinementPMF_true`,
  `toReal_map_fst_boundaryRefinementPMF_true`, `map_fst_boundaryRefinementPMF_false`,
  `toReal_map_fst_boundaryRefinementPMF_false`, `tsum_steps_boundaryRefinementPMF_le_two`,
  `tsum_steps_boundaryRefinementPMF_level_le_two`.
- One outer iteration: `InterLevelRoundOutcome`, `InterLevelRoundOutcome.work`, `upperApproxSum`,
  `totalApproxWeight_pos`, `levelPointOutcomePMF`, `interLevelScanLoop`, `interLevelRoundPMF`,
  `interLevelRound_accept_level`, `interLevelRound_accept_level_toReal`,
  `interLevelRound_accept_any_toReal`, `interLevelRound_map_outcome_none_lt_one`.
- Stopped execution and complexity: `interLevelTracePMF`, `interLevelPMF`,
  `map_getD_outcome_traceAccept_interLevelTracePMF`, `interLevelPMF_toReal_apply`,
  `interLevelPMF_apply`, `interLevelRound_expected_boundary_entries`,
  `interLevelTracePMF_expected_boundary_entries`,
  `interLevelTracePMF_expected_boundary_entries_le_nonempty`,
  `interLevelTracePMF_expected_boundary_entries_le`,
  `interLevelTracePMF_expected_boundary_entries_le_of_good`,
  `interLevelTracePMF_expected_boundary_entries_le_of_stronglyGood`,
  `interLevelRound_expected_scanned_levels_le`, `interLevelTracePMF_expected_work_le`,
  `exists_interLevel_nontrivial_witness`.

## Source correspondence

- `lineno-lipics-v2021-sample-article.tex`:
  - Section 3.1 (`alg:inter-level` lines 8–18) & Appendix A (`lem:boundary-refinement`):
    `boundaryRefinementStep`, `boundaryRefinementPMF`,
    `boundaryRefinementPMF_eq_radixCompareLoopPMF`, `map_fst_boundaryRefinementPMF_true`,
    `map_fst_boundaryRefinementPMF_false`, `tsum_steps_boundaryRefinementPMF_le_two`.
  - Section 3.1 (`alg:inter-level` lines 3–21) & Appendix A (`lem:inter-level-one-round`):
    `InterLevelRoundOutcome`, `interLevelRoundPMF`, `interLevelRound_accept_level_toReal`,
    `interLevelRound_accept_any_toReal`, `interLevelRound_map_outcome_none_lt_one`.
  - Section 3.1 (`thm:inter-level-exactness`, `cor:slow-path-overhead`), Section 3.3
    (`cor:good-shift-overhead`, `cor:one-outer-iteration-scan`), & Appendix A:
    `interLevelTracePMF`, `interLevelPMF`, `interLevelPMF_toReal_apply`,
    `interLevelTracePMF_expected_boundary_entries_le`,
    `interLevelTracePMF_expected_boundary_entries_le_of_good`,
    `interLevelTracePMF_expected_boundary_entries_le_of_stronglyGood`,
    `interLevelRound_expected_scanned_levels_le`, `interLevelTracePMF_expected_work_le`.

## Formalization notes

See Papers/arxiv-2506.14062/README.md (## Formalization Notes): `lem:boundary-refinement`
minimal-`D` stopping proof note (`MainGuarantee.exists_min_terminating_digit_s_neg`).
-/

@[expose] public section

namespace Papers.arxiv_2506_14062

open scoped BigOperators ENNReal

/-! ### Private Measure-Sum and Disintegration Helpers -/

section Helpers

private lemma tsum_bind_ennreal {ι κ : Type*} (μ : PMF ι) (K : ι → PMF κ) (f : κ → ℝ≥0∞) :
    ∑' y : κ, (μ.bind K) y * f y = ∑' x : ι, μ x * ∑' y : κ, K x y * f y := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]; exact tsum_congr fun _ ↦ ENNReal.tsum_mul_left

private lemma tsum_map_ennreal {ι κ : Type*} (μ : PMF ι) (g : ι → κ) (f : κ → ℝ≥0∞) :
    ∑' y : κ, (μ.map g) y * f y = ∑' x : ι, μ x * f (g x) := by
  rw [← PMF.bind_pure_comp, tsum_bind_ennreal]
  exact tsum_congr fun x ↦ congrArg (μ x * ·) (by classical rw [tsum_eq_single (g x)] <;> simp_all)

private lemma summable_of_pmf_mul_le_support {ι : Type*} (μ : PMF ι) (g : ι → ℝ)
    (hg0 : ∀ i, 0 ≤ g i) (C : ℝ) (hC : ∀ i ∈ μ.support, g i ≤ C) :
    Summable (fun i ↦ (μ i).toReal * g i) ∧ ∑' i : ι, (μ i).toReal * g i ≤ C := by
  have hμ := ENNReal.summable_toReal μ.tsum_coe_ne_top
  have hle : ∀ i : ι, (μ i).toReal * g i ≤ (μ i).toReal * C := fun i ↦ by
    by_cases hi : i ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (hC i hi) ENNReal.toReal_nonneg
    · simp [(μ.apply_eq_zero_iff i).mpr hi]
  have hs := Summable.of_nonneg_of_le (fun i ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 i)) hle
    (hμ.mul_right C)
  exact ⟨hs, (hs.tsum_le_tsum hle (hμ.mul_right C)).trans_eq (by
    rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun i ↦ μ.apply_ne_top i), μ.tsum_coe,
      ENNReal.toReal_one, one_mul])⟩

private lemma pmf_mul_ofReal_eq {ι : Type*} (μ : PMF ι) (x : ℝ) (i : ι) :
    μ i * ENNReal.ofReal x = ENNReal.ofReal ((μ i).toReal * x) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal (μ.apply_ne_top i)]
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]

private lemma summable_and_tsum_of_ennreal {β : Type*} (μ : PMF β) (g : β → ℝ)
    (hg0 : ∀ r, 0 ≤ g r) {val : ℝ} (hval : 0 ≤ val)
    (henn : ∑' r : β, μ r * ENNReal.ofReal (g r) = ENNReal.ofReal val) :
    Summable (fun r : β ↦ (μ r).toReal * g r) ∧ ∑' r : β, (μ r).toReal * g r = val := by
  have hpt : (fun r : β ↦ (μ r).toReal * g r) = fun r ↦ (μ r * ENNReal.ofReal (g r)).toReal :=
    funext fun r ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 r)]
  refine ⟨(ENNReal.summable_toReal (by rw [henn]; exact ENNReal.ofReal_ne_top)).congr
    fun r ↦ (congrFun hpt r).symm, ?_⟩
  rw [hpt, ← ENNReal.tsum_toReal_eq fun r ↦
    ENNReal.mul_ne_top (μ.apply_ne_top r) ENNReal.ofReal_ne_top, henn, ENNReal.toReal_ofReal hval]

private lemma summable_and_tsum_map_of_summable {γ β : Type*} (ν : PMF γ) (φ : γ → β)
    (g : β → ℝ) (hg0 : ∀ r, 0 ≤ g r) (hsum : Summable (fun p : γ ↦ (ν p).toReal * g (φ p))) :
    Summable (fun r : β ↦ ((ν.map φ) r).toReal * g r) ∧
      ∑' r : β, ((ν.map φ) r).toReal * g r = ∑' p : γ, (ν p).toReal * g (φ p) := by
  have hnn : ∀ p : γ, 0 ≤ (ν p).toReal * g (φ p) :=
    fun p ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 (φ p))
  refine summable_and_tsum_of_ennreal (ν.map φ) g hg0 (tsum_nonneg hnn) ?_
  rw [tsum_map_ennreal]; simp_rw [fun p ↦ pmf_mul_ofReal_eq ν (g (φ p)) p]
  exact (ENNReal.ofReal_tsum_of_nonneg hnn hsum).symm

private lemma summable_and_tsum_bind_fintype {ι β : Type*} [Fintype ι] (μ : PMF ι)
    (K : ι → PMF β) (g : β → ℝ) (hg0 : ∀ r, 0 ≤ g r)
    (hK : ∀ i : ι, Summable (fun r : β ↦ (K i r).toReal * g r)) :
    Summable (fun r : β ↦ ((μ.bind K) r).toReal * g r) ∧
      ∑' r : β, ((μ.bind K) r).toReal * g r =
        ∑ i : ι, (μ i).toReal * ∑' r : β, (K i r).toReal * g r := by
  have hnn_i : ∀ i : ι, 0 ≤ (μ i).toReal * ∑' r : β, (K i r).toReal * g r :=
    fun i ↦ mul_nonneg ENNReal.toReal_nonneg
      (tsum_nonneg fun r ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 r))
  refine summable_and_tsum_of_ennreal (μ.bind K) g hg0 (Finset.sum_nonneg fun i _ ↦ hnn_i i) ?_
  rw [tsum_bind_ennreal, tsum_fintype]
  simp_rw [fun i : ι ↦ show μ i * ∑' r : β, K i r * ENNReal.ofReal (g r) =
      ENNReal.ofReal ((μ i).toReal * ∑' r : β, (K i r).toReal * g r) by
    rw [show ∑' r : β, K i r * ENNReal.ofReal (g r) =
        ENNReal.ofReal (∑' r : β, (K i r).toReal * g r) by
      simp_rw [fun r ↦ pmf_mul_ofReal_eq (K i) (g r) r]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun r ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 r)) (hK i)).symm, pmf_mul_ofReal_eq]]
  exact (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn_i i).symm

private lemma summable_and_tsum_pure {β : Type*} (a : β) (g : β → ℝ) :
    Summable (fun r : β ↦ (PMF.pure a r).toReal * g r) ∧
      ∑' r : β, (PMF.pure a r).toReal * g r = g a := by
  classical
  have hpt : (fun r : β ↦ (PMF.pure a r).toReal * g r) = fun r ↦ if r = a then g a else 0 :=
    funext fun r ↦ by by_cases hra : r = a <;> simp [hra]
  rw [hpt]
  refine ⟨summable_of_ne_finset_zero (s := {a}) fun r hr ↦
    ite_eq_right (Finset.notMem_singleton.mp hr), ?_⟩
  rw [tsum_eq_single a (fun r hr ↦ by simp [hr])]; simp
end Helpers

/-! ### Boundary-Refinement Subroutine -/
section BoundaryRefinement

/-- Single base-`2 ^ b` digit comparison step of the boundary-refinement subroutine
(`alg:inter-level`, lines 10–17): shifts exponent `s' = s + b`, draws `r ~ Unif(Fin (2 ^ b))`,
computes `t = Int.toNat ⌊(ss : ℝ) * 2 ^ s'⌋ % 2 ^ b`, returns `(true, 1)` if `r.val < t`,
returns `(false, 1)` if `t < r.val ∨ 0 ≤ s'`, and otherwise invokes `cont` with step count
incremented by `1`. -/
noncomputable def boundaryRefinementStep (b : ℕ) (hb : 1 ≤ b) (ss : ℕ) (s : ℤ)
    (cont : PMF (Bool × ℕ)) : PMF (Bool × ℕ) :=
  let s' := s + (b : ℤ); let t := Int.toNat ⌊(ss : ℝ) * (2 : ℝ) ^ s'⌋ % 2 ^ b
  (PMF.uniformFin (2 ^ b) (Nat.one_le_pow b 2 (by have := hb; omega))).bind fun r ↦
    if r.val < t then PMF.pure (true, 1) else if t < r.val ∨ 0 ≤ s' then PMF.pure (false, 1)
    else cont.map fun p ↦ (p.1, p.2 + 1)

/-- Unfolding formula for `boundaryRefinementStep`. -/
lemma boundaryRefinementStep_def (b : ℕ) (hb : 1 ≤ b) (ss : ℕ) (s : ℤ) (cont : PMF (Bool × ℕ)) :
    boundaryRefinementStep b hb ss s cont =
      let s' := s + (b : ℤ); let t := Int.toNat ⌊(ss : ℝ) * (2 : ℝ) ^ s'⌋ % 2 ^ b
      (PMF.uniformFin (2 ^ b) (Nat.one_le_pow b 2 (by have := hb; omega))).bind fun r ↦
        if r.val < t then PMF.pure (true, 1) else if t < r.val ∨ 0 ≤ s' then PMF.pure (false, 1)
        else cont.map fun p ↦ (p.1, p.2 + 1) := rfl

/-- When `0 ≤ s + b`, `boundaryRefinementStep b hb ss s cont` terminates in `1` step regardless
of `cont`. -/
lemma boundaryRefinementStep_eq_of_nonneg (b : ℕ) (hb : 1 ≤ b) (ss : ℕ) {s : ℤ}
    (hs : 0 ≤ s + (b : ℤ)) (cont₁ cont₂ : PMF (Bool × ℕ)) :
    boundaryRefinementStep b hb ss s cont₁ = boundaryRefinementStep b hb ss s cont₂ := by
  dsimp [boundaryRefinementStep]
  refine congr_arg ((PMF.uniformFin (2 ^ b) (Nat.one_le_pow b 2 (by have := hb; omega))).bind ·)
    (funext fun r ↦ ?_)
  by_cases hlt : r.val < Int.toNat ⌊(ss : ℝ) * (2 : ℝ) ^ (s + (b : ℤ))⌋ % 2 ^ b
  · rw [ite_eq_left hlt, ite_eq_left hlt]
  · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_left (Or.inr hs), ite_eq_left (Or.inr hs)]

/-- Operational boundary-refinement loop (`alg:inter-level`, lines 8–18): repeatedly shifts
`s ← s + b` and compares uniform base-`2 ^ b` digits against `⌊(ss : ℝ) * 2 ^ s⌋ % 2 ^ b`
until a strict inequality occurs or `0 ≤ s` is reached, returning `(accepted?, digitSteps)`. -/
noncomputable def boundaryRefinementPMF (b : ℕ) (hb : 1 ≤ b) (ss : ℕ) (s : ℤ) : PMF (Bool × ℕ) :=
  boundaryRefinementStep b hb ss s
    (if s + (b : ℤ) < 0 then boundaryRefinementPMF b hb ss (s + (b : ℤ)) else PMF.pure (false, 0))
termination_by (-s).toNat
decreasing_by omega

/-- Direct unfolding equation for `boundaryRefinementPMF`. -/
lemma boundaryRefinementPMF_eq (b : ℕ) (hb : 1 ≤ b) (ss : ℕ) (s : ℤ) :
    boundaryRefinementPMF b hb ss s = boundaryRefinementStep b hb ss s
      (if s + (b : ℤ) < 0 then boundaryRefinementPMF b hb ss (s + (b : ℤ))
        else PMF.pure (false, 0)) := by rw [boundaryRefinementPMF]

/-- Unconditional recursive unfolding equation for `boundaryRefinementPMF`. -/
theorem boundaryRefinementPMF_rec (b : ℕ) (hb : 1 ≤ b) (ss : ℕ) (s : ℤ) :
    boundaryRefinementPMF b hb ss s =
      boundaryRefinementStep b hb ss s (boundaryRefinementPMF b hb ss (s + (b : ℤ))) := by
  rw [boundaryRefinementPMF_eq]
  by_cases h : s + (b : ℤ) < 0
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact boundaryRefinementStep_eq_of_nonneg b hb ss (not_lt.mp h) _ _

private lemma dyadicMinDigits_eq_one_of_nonneg {b : ℕ} (hb : 1 ≤ b) {s : ℤ}
    (hs : 0 ≤ s + (b : ℤ)) : ProbabilityTheory.dyadicMinDigits b s = 1 := by
  have hdef : ProbabilityTheory.dyadicMinDigits b s = max 1 (((-s).toNat + b - 1) / b) := rfl
  have hdiv : ((-s).toNat + b - 1) / b < 2 := Nat.div_lt_of_lt_mul (by omega)
  rw [hdef]; omega

private lemma dyadicMinDigits_eq_succ_of_neg {b : ℕ} (hb : 1 ≤ b) {s : ℤ}
    (hs : s + (b : ℤ) < 0) :
    ProbabilityTheory.dyadicMinDigits b s =
      ProbabilityTheory.dyadicMinDigits b (s + (b : ℤ)) + 1 := by
  have hdef₁ : ProbabilityTheory.dyadicMinDigits b s = max 1 (((-s).toNat + b - 1) / b) := rfl
  have hdef₂ : ProbabilityTheory.dyadicMinDigits b (s + (b : ℤ)) =
      max 1 (((-(s + (b : ℤ))).toNat + b - 1) / b) := rfl
  have hb_pos : 0 < b := by omega
  have hdiv : ((-s).toNat + b - 1) / b = ((-s).toNat - b + b - 1) / b + 1 := by
    rw [show (-s).toNat + b - 1 = ((-s).toNat - b + b - 1) + 1 * b by omega,
      Nat.add_mul_div_right _ 1 hb_pos]
  have hge1 : 1 ≤ ((-s).toNat - b + b - 1) / b := (Nat.le_div_iff_mul_le hb_pos).mpr (by omega)
  rw [hdef₁, hdef₂, show (-(s + (b : ℤ))).toNat = (-s).toNat - b by omega, hdiv]; omega

private lemma tail_dyadicFractDigit (b : ℕ) (m g : ℤ) (D : ℕ) :
    Fin.tail (ProbabilityTheory.dyadicFractDigit b m g (D + 1)) =
      ProbabilityTheory.dyadicFractDigit b m (g + (b : ℤ)) D := by
  ext k; simp only [Fin.tail, ProbabilityTheory.dyadicFractDigit_def]
  exact congrArg
    (fun e : ℤ ↦ ((Int.floor ((m : ℝ) * (2 : ℝ) ^ e)) % ((2 ^ b : ℕ) : ℤ)).toNat)
    (by simp only [Fin.val_succ]; push_cast; ring)

private lemma dyadicFractDigit_zero_val (b ss : ℕ) (s : ℤ) (D : ℕ) :
    (ProbabilityTheory.dyadicFractDigit b (ss : ℤ) s (D + 1) 0 : ℕ) =
      Int.toNat ⌊(ss : ℝ) * (2 : ℝ) ^ (s + (b : ℤ))⌋ % 2 ^ b := by
  rw [ProbabilityTheory.dyadicFractDigit_eq_toNat_mod b (Nat.cast_nonneg ss)]; simp

private lemma radixCompareLoopPMF_sigma_eq {B : ℕ} (hB : 1 ≤ B) {D₁ D₂ : ℕ}
    {d₁ : Fin D₁ → Fin B} {d₂ : Fin D₂ → Fin B}
    (h : (⟨D₁, d₁⟩ : Σ D : ℕ, Fin D → Fin B) = ⟨D₂, d₂⟩) :
    ProbabilityTheory.radixCompareLoopPMF B hB D₁ d₁ =
      ProbabilityTheory.radixCompareLoopPMF B hB D₂ d₂ :=
  congrArg (fun p : Σ D : ℕ, Fin D → Fin B ↦ ProbabilityTheory.radixCompareLoopPMF B hB p.1 p.2) h

private lemma boundaryRefinementStep_eq_radixCompareStepPMF (b : ℕ) (hb : 1 ≤ b) (ss : ℕ)
    (s : ℤ) (d0 : Fin (2 ^ b))
    (hd0 : (d0 : ℕ) = Int.toNat ⌊(ss : ℝ) * (2 : ℝ) ^ (s + (b : ℤ))⌋ % 2 ^ b)
    (cont : PMF (Bool × ℕ)) (hcont : 0 ≤ s + (b : ℤ) → cont = PMF.pure (false, 0)) :
    boundaryRefinementStep b hb ss s cont =
      ProbabilityTheory.radixCompareStepPMF (2 ^ b)
        (Nat.one_le_pow b 2 (by have := hb; omega)) d0 cont := by
  rw [boundaryRefinementStep_def, ProbabilityTheory.radixCompareStepPMF_def]
  refine congr_arg
    ((PMF.uniformFin (2 ^ b) (Nat.one_le_pow b 2 (by have := hb; omega))).bind ·)
    (funext fun r ↦ ?_)
  have hlt_iff : r < d0 ↔ r.val < Int.toNat ⌊(ss : ℝ) * (2 : ℝ) ^ (s + (b : ℤ))⌋ % 2 ^ b := by
    rw [Fin.lt_def, hd0]
  have hgt_iff : d0 < r ↔ Int.toNat ⌊(ss : ℝ) * (2 : ℝ) ^ (s + (b : ℤ))⌋ % 2 ^ b < r.val := by
    rw [Fin.lt_def, hd0]
  by_cases h1 : r.val < Int.toNat ⌊(ss : ℝ) * (2 : ℝ) ^ (s + (b : ℤ))⌋ % 2 ^ b
  · rw [ite_eq_left h1, ite_eq_left (hlt_iff.mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hlt_iff.mp h))]
    by_cases h2 : Int.toNat ⌊(ss : ℝ) * (2 : ℝ) ^ (s + (b : ℤ))⌋ % 2 ^ b < r.val
    · rw [ite_eq_left (Or.inl h2), ite_eq_left (hgt_iff.mpr h2)]
    · rw [ite_eq_right (fun h ↦ h2 (hgt_iff.mp h))]
      by_cases hs : 0 ≤ s + (b : ℤ)
      · rw [ite_eq_left (Or.inr hs), hcont hs, PMF.pure_map]
      · rw [ite_eq_right (not_or.mpr ⟨h2, hs⟩)]

/-- Operational equivalence between the boundary-refinement loop `boundaryRefinementPMF` and
the terminating base-`2 ^ b` fractional comparison loop `ProbabilityTheory.radixCompareLoopPMF`
on `dyadicFractDigit`. -/
theorem boundaryRefinementPMF_eq_radixCompareLoopPMF (b : ℕ) (hb : 1 ≤ b) (ss : ℕ) (s : ℤ) :
    boundaryRefinementPMF b hb ss s =
      ProbabilityTheory.radixCompareLoopPMF (2 ^ b) (Nat.one_le_pow b 2 (by omega))
        (ProbabilityTheory.dyadicMinDigits b s)
        (ProbabilityTheory.dyadicFractDigit b (ss : ℤ) s
          (ProbabilityTheory.dyadicMinDigits b s)) := by
  induction hn : (-s).toNat using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    let h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
    by_cases hneg : s + (b : ℤ) < 0
    · set D' := ProbabilityTheory.dyadicMinDigits b (s + (b : ℤ))
      set d := ProbabilityTheory.dyadicFractDigit b (ss : ℤ) s (D' + 1)
      rw [boundaryRefinementPMF_rec b hb ss s,
        ih (-(s + (b : ℤ))).toNat (by omega) (s + (b : ℤ)) rfl,
        radixCompareLoopPMF_sigma_eq h2b (by rw [dyadicMinDigits_eq_succ_of_neg hb hneg] :
          (⟨ProbabilityTheory.dyadicMinDigits b s, _⟩ : Σ D, Fin D → Fin (2 ^ b)) = ⟨D' + 1, d⟩),
        ProbabilityTheory.radixCompareLoopPMF_succ, tail_dyadicFractDigit]
      exact boundaryRefinementStep_eq_radixCompareStepPMF b hb ss s (d 0)
        (dyadicFractDigit_zero_val b ss s D') _ (fun hs ↦ False.elim ((not_le.mpr hneg) hs))
    · set d := ProbabilityTheory.dyadicFractDigit b (ss : ℤ) s 1
      rw [boundaryRefinementPMF_eq, ite_eq_right hneg,
        radixCompareLoopPMF_sigma_eq h2b
          (by rw [dyadicMinDigits_eq_one_of_nonneg hb (not_lt.mp hneg)] :
            (⟨ProbabilityTheory.dyadicMinDigits b s, _⟩ : Σ D, Fin D → Fin (2 ^ b)) = ⟨1, d⟩),
        ProbabilityTheory.radixCompareLoopPMF_succ, ProbabilityTheory.radixCompareLoopPMF_zero]
      exact boundaryRefinementStep_eq_radixCompareStepPMF b hb ss s (d 0)
        (dyadicFractDigit_zero_val b ss s 0) _ (fun _ ↦ rfl)

/-- Worst-case step bound for `boundaryRefinementPMF`: every outcome in its support uses at most
`ProbabilityTheory.dyadicMinDigits b s` digit comparisons. -/
theorem mem_support_boundaryRefinementPMF_steps_le {b : ℕ} {hb : 1 ≤ b} {ss : ℕ} {s : ℤ}
    {p : Bool × ℕ} (hp : p ∈ (boundaryRefinementPMF b hb ss s).support) :
    p.2 ≤ ProbabilityTheory.dyadicMinDigits b s := by
  rw [boundaryRefinementPMF_eq_radixCompareLoopPMF] at hp
  exact ProbabilityTheory.mem_support_radixCompareLoopPMF_steps_le hp

/-- Every outcome in the support of `boundaryRefinementPMF` executes at least `1` step. -/
theorem one_le_steps_of_mem_support_boundaryRefinementPMF {b : ℕ} {hb : 1 ≤ b} {ss : ℕ} {s : ℤ}
    {p : Bool × ℕ} (hp : p ∈ (boundaryRefinementPMF b hb ss s).support) :
    1 ≤ p.2 := by
  rw [boundaryRefinementPMF_eq_radixCompareLoopPMF] at hp
  have h1 := ProbabilityTheory.one_le_dyadicMinDigits b s
  obtain ⟨D', hD'⟩ : ∃ D', ProbabilityTheory.dyadicMinDigits b s = D' + 1 :=
    ⟨ProbabilityTheory.dyadicMinDigits b s - 1, by omega⟩
  rw [radixCompareLoopPMF_sigma_eq (Nat.one_le_pow b 2 (by omega)) (by rw [hD'] :
    (⟨ProbabilityTheory.dyadicMinDigits b s, _⟩ : Σ D, Fin D → Fin (2 ^ b)) =
      ⟨D' + 1, ProbabilityTheory.dyadicFractDigit b (ss : ℤ) s (D' + 1)⟩)] at hp
  exact ProbabilityTheory.one_le_steps_of_mem_support_radixCompareLoopPMF hp

/-- Summability of expected digit-comparison steps under `boundaryRefinementPMF`. -/
lemma summable_steps_boundaryRefinementPMF (b : ℕ) (hb : 1 ≤ b) (ss : ℕ) (s : ℤ) :
    Summable (fun p : Bool × ℕ ↦ ((boundaryRefinementPMF b hb ss s p).toReal) * (p.2 : ℝ)) :=
  (summable_of_pmf_mul_le_support (boundaryRefinementPMF b hb ss s) (fun p ↦ (p.2 : ℝ))
    (fun p ↦ Nat.cast_nonneg p.2) (ProbabilityTheory.dyadicMinDigits b s : ℝ)
    (fun _ hp ↦ Nat.cast_le.mpr (mem_support_boundaryRefinementPMF_steps_le hp))).1

/-- General Bernoulli acceptance probability of `boundaryRefinementPMF b hb ss s`. -/
theorem map_fst_boundaryRefinementPMF_true_general (b : ℕ) (hb : 1 ≤ b) (ss : ℕ) (s : ℤ) :
    ((boundaryRefinementPMF b hb ss s).map Prod.fst) true =
      ENNReal.ofReal (Int.fract ((ss : ℝ) * (2 : ℝ) ^ s)) := by
  rw [boundaryRefinementPMF_eq_radixCompareLoopPMF]
  simpa using ProbabilityTheory.map_fst_radixCompareLoopPMF_dyadicFractDigit b (ss : ℤ) s
    (ProbabilityTheory.dyadicMinDigits b s) (ProbabilityTheory.le_add_dyadicMinDigits_mul hb s)

/-- Exact `ℝ≥0∞` acceptance probability of the boundary-refinement subroutine
(`lem:boundary-refinement`): accepts with probability `ENNReal.ofReal (Int.fract (W_ℓ * 2 ^ G))`.
-/
theorem map_fst_boundaryRefinementPMF_true {fmt : FloatFormat} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) :
    ((boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights ℓ) (G + ℓ)).map Prod.fst) true =
      ENNReal.ofReal (Int.fract (levelExactWeight weights ℓ * (2 : ℝ) ^ G)) := by
  rw [map_fst_boundaryRefinementPMF_true_general, levelExactWeight_mul_two_zpow, add_comm ℓ G]

/-- Real-valued acceptance probability of the boundary-refinement subroutine
(`lem:boundary-refinement`): equals `Int.fract (W_ℓ * 2 ^ G)`. -/
theorem toReal_map_fst_boundaryRefinementPMF_true {fmt : FloatFormat} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) :
    (((boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights ℓ) (G + ℓ)).map
      Prod.fst) true).toReal =
      Int.fract (levelExactWeight weights ℓ * (2 : ℝ) ^ G) := by
  rw [map_fst_boundaryRefinementPMF_true, ENNReal.toReal_ofReal (Int.fract_nonneg _)]

/-- Exact `ℝ≥0∞` rejection/restart probability of the boundary-refinement subroutine
(`lem:boundary-refinement`): equals `ENNReal.ofReal (1 - Int.fract (W_ℓ * 2 ^ G))`. -/
theorem map_fst_boundaryRefinementPMF_false {fmt : FloatFormat} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) :
    ((boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights ℓ) (G + ℓ)).map Prod.fst) false =
      ENNReal.ofReal (1 - Int.fract (levelExactWeight weights ℓ * (2 : ℝ) ^ G)) := by
  set μ := (boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights ℓ) (G + ℓ)).map Prod.fst
  have htot : μ false + μ true = 1 := by
    have hsum := μ.tsum_coe; rwa [tsum_fintype, Fintype.sum_bool, add_comm] at hsum
  rw [ENNReal.eq_sub_of_add_eq (μ.apply_ne_top true) htot,
    show μ true = ENNReal.ofReal (Int.fract (levelExactWeight weights ℓ * (2 : ℝ) ^ G))
      from map_fst_boundaryRefinementPMF_true weights G ℓ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (Int.fract_nonneg _)]

/-- Real-valued rejection/restart probability of the boundary-refinement subroutine: equals
`1 - Int.fract (W_ℓ * 2 ^ G)`. -/
theorem toReal_map_fst_boundaryRefinementPMF_false {fmt : FloatFormat} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) :
    (((boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights ℓ) (G + ℓ)).map
      Prod.fst) false).toReal =
      1 - Int.fract (levelExactWeight weights ℓ * (2 : ℝ) ^ G) := by
  rw [map_fst_boundaryRefinementPMF_false,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Int.fract_lt_one _).le)]

/-- Universal constant bound: the expected number of digit-comparison steps in
`boundaryRefinementPMF b hb ss s` is at most `2` whenever `1 ≤ b`. -/
theorem tsum_steps_boundaryRefinementPMF_le_two (b : ℕ) (hb : 1 ≤ b) (ss : ℕ) (s : ℤ) :
    ∑' p : Bool × ℕ, ((boundaryRefinementPMF b hb ss s p).toReal) * (p.2 : ℝ) ≤ 2 := by
  simp_rw [boundaryRefinementPMF_eq_radixCompareLoopPMF b hb ss s]
  exact ProbabilityTheory.tsum_steps_radixCompareLoopPMF_le_two
    (by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb) _ _

/-- Level specialization of `tsum_steps_boundaryRefinementPMF_le_two`: expected digit comparisons
upon entering boundary refinement at level `ℓ` is at most `2`. -/
theorem tsum_steps_boundaryRefinementPMF_level_le_two {fmt : FloatFormat} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) :
    ∑' p : Bool × ℕ,
      ((boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights ℓ) (G + ℓ) p).toReal) *
        (p.2 : ℝ) ≤ 2 :=
  tsum_steps_boundaryRefinementPMF_le_two fmt.b fmt.hb (levelSigSum weights ℓ) (G + ℓ)

end BoundaryRefinement

/-! ### One Outer Iteration of Exact Inter-Level Sampling -/

section OneRound

/-- Outcome record of a single outer iteration of exact inter-level sampling (`alg:inter-level`):
returns `outcome = some i` when level `i` is accepted (or `none` on restart), together with
the number of scanned levels, boundary-refinement entries (`0` or `1`), and base-`2 ^ b` digit
comparison steps used. -/
@[ext]
structure InterLevelRoundOutcome (N : ℕ) where
  /-- Accepted level index `some i`, or `none` if the outer iteration restarts. -/
  outcome : Option (Fin N)
  /-- Number of exponent levels scanned in the descending loop (`1 ≤ scannedLevels ≤ N`). -/
  scannedLevels : ℕ
  /-- Number of boundary-refinement subroutine entries (`0` on fast path, `1` on slow path). -/
  boundaryEntries : ℕ
  /-- Number of digit-comparison steps executed in boundary refinement (`0` on fast path). -/
  digitSteps : ℕ

/-- Total elementary inter-level operations (`scannedLevels + digitSteps`) in one outer round. -/
def InterLevelRoundOutcome.work {N : ℕ} (r : InterLevelRoundOutcome N) : ℕ :=
  r.scannedLevels + r.digitSteps

/-- Unfolding formula for `InterLevelRoundOutcome.work`. -/
lemma InterLevelRoundOutcome.work_def {N : ℕ} (r : InterLevelRoundOutcome N) :
    r.work = r.scannedLevels + r.digitSteps := rfl

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

/-- Cumulative approximate weight `∑_{j > i} A_j` of levels strictly above `i` scanned before
level `i` in the descending loop of `alg:inter-level`. -/
noncomputable def upperApproxSum (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (i : Fin fmt.N) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin fmt.N ↦ i < j),
    approxLevelWeight weights G (fmt.levelExp j)

/-- Unfolding formula for `upperApproxSum`. -/
lemma upperApproxSum_def (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (i : Fin fmt.N) :
    upperApproxSum weights G i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin fmt.N ↦ i < j),
        approxLevelWeight weights G (fmt.levelExp j) := rfl

/-- Any nonempty weight configuration (`0 < activeCount weights`) has strictly positive
`totalApproxWeight`. -/
theorem totalApproxWeight_pos (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) (G : ℤ) :
    0 < totalApproxWeight weights G := by
  let topIdx := topNonemptyLevelIdx weights hne
  have hsig := levelSigSum_topNonemptyLevelExp_pos weights hne
  rw [topNonemptyLevelExp_def] at hsig
  have hA_top : 0 < approxLevelWeight weights G (fmt.levelExp topIdx) := by
    rw [approxLevelWeight_eq_of_sigSum_pos G hsig]; omega
  have hle : approxLevelWeight weights G (fmt.levelExp topIdx) ≤ totalApproxWeight weights G :=
    Finset.single_le_sum (f := fun i : Fin fmt.N ↦ approxLevelWeight weights G (fmt.levelExp i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ topIdx)
  omega

/-- Outcome distribution for a point at offset `offset < A_i` inside level `i`'s bucket when
level `i` is reached after scanning `topIdx.val - i.val + 1` levels: accepts `some i` immediately
on the `A_i - 1` safe points and invokes `boundaryRefinementPMF` on the single boundary point. -/
noncomputable def levelPointOutcomePMF (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (topIdx : Fin fmt.N) (i : Fin fmt.N) (offset : ℕ) :
    PMF (InterLevelRoundOutcome fmt.N) :=
  let scanned := topIdx.val - i.val + 1
  if offset < approxLevelWeight weights G (fmt.levelExp i) - 1 then
    PMF.pure ⟨some i, scanned, 0, 0⟩
  else
    (boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights (fmt.levelExp i))
      (G + fmt.levelExp i)).map fun p ↦ ⟨if p.1 then some i else none, scanned, 1, p.2⟩

/-- Unfolding formula for `levelPointOutcomePMF`. -/
lemma levelPointOutcomePMF_def (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (topIdx : Fin fmt.N) (i : Fin fmt.N) (offset : ℕ) :
    levelPointOutcomePMF weights G topIdx i offset =
      let scanned := topIdx.val - i.val + 1
      if offset < approxLevelWeight weights G (fmt.levelExp i) - 1 then
        PMF.pure ⟨some i, scanned, 0, 0⟩
      else
        (boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights (fmt.levelExp i))
          (G + fmt.levelExp i)).map fun p ↦ ⟨if p.1 then some i else none, scanned, 1, p.2⟩ := rfl

/-- Operational descending level-scanning loop of `alg:inter-level` (lines 4–21): scans levels
from `topIdx` down to `0`, subtracting `A_i` from `rem` at each passed level until `rem < A_i`. -/
noncomputable def interLevelScanLoop (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (topIdx : Fin fmt.N) :
    (k : ℕ) → k ≤ topIdx.val + 1 → ℕ → PMF (InterLevelRoundOutcome fmt.N)
  | 0, _, _ => PMF.pure ⟨none, topIdx.val + 1, 0, 0⟩
  | remSteps + 1, hle, rem =>
      let i : Fin fmt.N := ⟨remSteps, by omega⟩
      let A_i := approxLevelWeight weights G (fmt.levelExp i)
      if rem < A_i then levelPointOutcomePMF weights G topIdx i rem
      else interLevelScanLoop weights G topIdx remSteps (by omega) (rem - A_i)

end OneRound

/-- Single outer iteration of exact inter-level sampling (`alg:inter-level`, lines 3–21): draws
`x ~ Unif(Fin (totalApproxWeight weights G))` and scans levels from `topNonemptyLevelIdx` down
to `0`. -/
noncomputable def interLevelRoundPMF (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) : PMF (InterLevelRoundOutcome fmt.N) :=
  let topIdx := topNonemptyLevelIdx weights hne
  (PMF.uniformFin (totalApproxWeight weights G) (totalApproxWeight_pos weights hne G)).bind
    fun x ↦ interLevelScanLoop weights G topIdx (topIdx.val + 1) le_rfl x.val

/-- Unfolding formula for `interLevelRoundPMF`. -/
lemma interLevelRoundPMF_def (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) :
    interLevelRoundPMF fmt weights G hne =
      let topIdx := topNonemptyLevelIdx weights hne
      (PMF.uniformFin (totalApproxWeight weights G) (totalApproxWeight_pos weights hne G)).bind
        fun x ↦ interLevelScanLoop weights G topIdx (topIdx.val + 1) le_rfl x.val := rfl

section OneRoundProps
variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

private noncomputable def upperSumFrom (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin fmt.N ↦ n ≤ j.val),
    approxLevelWeight weights G (fmt.levelExp j)

private lemma upperSumFrom_eq_upperApproxSum (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (i : Fin fmt.N) : upperSumFrom weights G (i.val + 1) = upperApproxSum weights G i := by
  dsimp [upperSumFrom, upperApproxSum]
  refine Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.lt_def, Nat.succ_le_iff]) fun _ _ ↦ rfl

private lemma upperSumFrom_succ (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (m : ℕ) (hm : m < fmt.N) :
    upperSumFrom weights G m =
      upperSumFrom weights G (m + 1) + approxLevelWeight weights G (fmt.levelExp ⟨m, hm⟩) := by
  dsimp [upperSumFrom]
  rw [show (Finset.univ.filter fun j : Fin fmt.N ↦ m ≤ j.val) =
      insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin fmt.N ↦ m + 1 ≤ j.val) by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega, Finset.sum_insert (by simp), add_comm]

private lemma upperSumFrom_top_succ (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (hne : 0 < activeCount weights) :
    upperSumFrom weights G ((topNonemptyLevelIdx weights hne).val + 1) = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    rw [Finset.mem_filter] at hj
    rw [approxLevelWeight_eq_zero_of_sigSum_zero G
      (levelSigSum_eq_zero_of_topNonemptyLevelExp_lt weights hne
        ((fmt.levelExp_lt_iff _ _).mpr (by rw [Fin.lt_def]; omega)))]

private lemma upperApproxSum_add_le_totalApproxWeight
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (i : Fin fmt.N) :
    upperApproxSum weights G i + approxLevelWeight weights G (fmt.levelExp i) ≤
      totalApproxWeight weights G := by
  rw [← upperSumFrom_eq_upperApproxSum, ← upperSumFrom_succ weights G i.val i.isLt]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _

private lemma upperApproxSum_add_le_of_lt
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) {i₁ i₂ : Fin fmt.N} (hlt : i₁ < i₂) :
    upperApproxSum weights G i₂ + approxLevelWeight weights G (fmt.levelExp i₂) ≤
      upperApproxSum weights G i₁ := by
  rw [← upperSumFrom_eq_upperApproxSum, ← upperSumFrom_succ weights G i₂.val i₂.isLt,
    upperApproxSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj ⊢; omega)
    fun _ _ _ ↦ Nat.zero_le _

private lemma interLevelScanLoop_eq_of_mem_interval
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (i : Fin fmt.N) (x : ℕ) (hx_ge : upperApproxSum weights G i ≤ x)
    (hx_lt : x < upperApproxSum weights G i + approxLevelWeight weights G (fmt.levelExp i)) :
    ∀ (n : ℕ) (hn : n ≤ topNonemptyLevelIdx weights hne + 1) (rem : ℕ),
      i.val < n → x = upperSumFrom weights G n + rem →
      interLevelScanLoop weights G (topNonemptyLevelIdx weights hne) n hn rem =
        levelPointOutcomePMF weights G (topNonemptyLevelIdx weights hne) i
          (x - upperApproxSum weights G i)
  | 0, _, _, hi, _ => by omega
  | m + 1, hn, rem, hi, hinv => by
      dsimp [interLevelScanLoop]
      have hm : m < fmt.N := by omega
      let j : Fin fmt.N := ⟨m, hm⟩
      by_cases hmi : m = i.val
      · have hji : j = i := Fin.ext hmi
        have hrem_eq : rem = x - upperApproxSum weights G i := by
          have := upperSumFrom_eq_upperApproxSum weights G i; rw [← hmi] at this; omega
        rw [ite_eq_left (by
          change rem < approxLevelWeight weights G (fmt.levelExp j); rw [hrem_eq, hji]; omega)]
        change levelPointOutcomePMF weights G (topNonemptyLevelIdx weights hne) j rem = _
        rw [hji, hrem_eq]
      · have hle_j : upperSumFrom weights G (m + 1) + approxLevelWeight weights G (fmt.levelExp j) ≤
            upperApproxSum weights G i := by
          have := upperApproxSum_add_le_of_lt weights G
            (by rw [Fin.lt_def]; dsimp [j]; omega : i < j)
          rwa [← upperSumFrom_eq_upperApproxSum] at this
        dsimp only [j] at hle_j
        rw [ite_eq_right
          (by omega : ¬ rem < approxLevelWeight weights G (fmt.levelExp ⟨m, hm⟩))]
        exact interLevelScanLoop_eq_of_mem_interval weights G hne i x hx_ge hx_lt m (by omega)
          (rem - approxLevelWeight weights G (fmt.levelExp ⟨m, hm⟩)) (by omega)
          (by rw [upperSumFrom_succ weights G m hm]; omega)

private noncomputable def levelBucketEquiv (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    (Σ i : Fin fmt.N, Fin (approxLevelWeight weights G (fmt.levelExp i))) ≃
      Fin (totalApproxWeight weights G) :=
  Equiv.ofBijective
    (fun p ↦ ⟨upperApproxSum weights G p.1 + p.2.val,
      lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _)
        (upperApproxSum_add_le_totalApproxWeight weights G p.1)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨i₁, off₁⟩ ⟨i₂, off₂⟩ h
      have heq : upperApproxSum weights G i₁ + off₁.val =
          upperApproxSum weights G i₂ + off₂.val := congrArg Fin.val h
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have := upperApproxSum_add_le_of_lt weights G hlt; omega
      · exact congrArg (Sigma.mk i₁) (Fin.ext (Nat.add_left_cancel heq))
      · have := upperApproxSum_add_le_of_lt weights G hgt; omega,
      by simp only [Fintype.card_sigma, Fintype.card_fin]; rfl⟩)

private lemma interLevelScanLoop_levelBucketEquiv
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (p : Σ i : Fin fmt.N, Fin (approxLevelWeight weights G (fmt.levelExp i))) :
    interLevelScanLoop weights G (topNonemptyLevelIdx weights hne)
        ((topNonemptyLevelIdx weights hne).val + 1) le_rfl
        (levelBucketEquiv weights G p).val =
      levelPointOutcomePMF weights G (topNonemptyLevelIdx weights hne) p.1 p.2.val := by
  rcases p with ⟨i, off⟩
  have hval : (levelBucketEquiv weights G ⟨i, off⟩).val =
      upperApproxSum weights G i + off.val := rfl
  have hA_pos : 0 < approxLevelWeight weights G (fmt.levelExp i) := Nat.zero_lt_of_lt off.isLt
  have hsig_pos : 0 < levelSigSum weights (fmt.levelExp i) := by
    by_contra h0; rw [approxLevelWeight_eq_zero_of_sigSum_zero G (by omega)] at hA_pos; omega
  have hi_le := Fin.le_iff_val_le_val.mp (le_topNonemptyLevelIdx_of_pos weights hne hsig_pos)
  have heq := interLevelScanLoop_eq_of_mem_interval weights G hne i
    (levelBucketEquiv weights G ⟨i, off⟩).val
    (by rw [hval]; exact Nat.le_add_right _ _) (by rw [hval]; exact Nat.add_lt_add_left off.isLt _)
    ((topNonemptyLevelIdx weights hne).val + 1) le_rfl
    (levelBucketEquiv weights G ⟨i, off⟩).val (by omega)
    (by rw [upperSumFrom_top_succ weights G hne, zero_add])
  rwa [show (levelBucketEquiv weights G ⟨i, off⟩).val - upperApproxSum weights G i = off.val
    by rw [hval]; omega] at heq

private lemma mem_support_interLevelRoundPMF_elim {weights : ι → Option (NormalizedWeight fmt)}
    {G : ℤ} {hne : 0 < activeCount weights} {r : InterLevelRoundOutcome fmt.N}
    (hr : r ∈ (interLevelRoundPMF fmt weights G hne).support) :
    ∃ (i : Fin fmt.N),
      r = ⟨some i, (topNonemptyLevelIdx weights hne).val - i.val + 1, 0, 0⟩ ∨
      ∃ p ∈ (boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights (fmt.levelExp i))
        (G + fmt.levelExp i)).support,
        r = ⟨if p.1 then some i else none,
          (topNonemptyLevelIdx weights hne).val - i.val + 1, 1, p.2⟩ := by
  rw [interLevelRoundPMF_def, PMF.mem_support_bind_iff] at hr
  obtain ⟨x, _, hx⟩ := hr
  set p := (levelBucketEquiv weights G).symm x
  rw [← (levelBucketEquiv weights G).apply_symm_apply x, interLevelScanLoop_levelBucketEquiv] at hx
  refine ⟨p.1, ?_⟩
  dsimp [levelPointOutcomePMF] at hx; split_ifs at hx
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hx; exact Or.inl hx
  · rw [PMF.mem_support_map_iff] at hx; obtain ⟨q, hq, rfl⟩ := hx; exact Or.inr ⟨q, hq, rfl⟩

end OneRoundProps

/-- Support bounds on `scannedLevels` for `interLevelRoundPMF`: always in `[1, fmt.N]`. -/
theorem mem_support_interLevelRoundPMF_scannedLevels_bounds (fmt : FloatFormat)
    {ι : Type*} [Fintype ι] (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) {r : InterLevelRoundOutcome fmt.N}
    (hr : r ∈ (interLevelRoundPMF fmt weights G hne).support) :
    1 ≤ r.scannedLevels ∧ r.scannedLevels ≤ fmt.N := by
  obtain ⟨i, rfl | ⟨_, _, rfl⟩⟩ := mem_support_interLevelRoundPMF_elim hr <;> dsimp only <;> omega

/-- Support bound on `boundaryEntries` for `interLevelRoundPMF`: at most `1` per outer round. -/
theorem mem_support_interLevelRoundPMF_boundaryEntries_le_one (fmt : FloatFormat)
    {ι : Type*} [Fintype ι] (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) {r : InterLevelRoundOutcome fmt.N}
    (hr : r ∈ (interLevelRoundPMF fmt weights G hne).support) :
    r.boundaryEntries ≤ 1 := by
  obtain ⟨i, rfl | ⟨_, _, rfl⟩⟩ := mem_support_interLevelRoundPMF_elim hr <;> norm_num

/-- Uniform support bound on `digitSteps` for `interLevelRoundPMF`: at most
`ProbabilityTheory.dyadicMinDigits fmt.b (G + fmt.eMin)` per outer round. -/
theorem mem_support_interLevelRoundPMF_digitSteps_le (fmt : FloatFormat)
    {ι : Type*} [Fintype ι] (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) {r : InterLevelRoundOutcome fmt.N}
    (hr : r ∈ (interLevelRoundPMF fmt weights G hne).support) :
    r.digitSteps ≤ ProbabilityTheory.dyadicMinDigits fmt.b (G + fmt.eMin) := by
  obtain ⟨i, rfl | ⟨q, hq, rfl⟩⟩ := mem_support_interLevelRoundPMF_elim hr
  · exact Nat.zero_le _
  · dsimp only; have hmin := fmt.eMin_le_levelExp i
    exact (mem_support_boundaryRefinementPMF_steps_le hq).trans
      (max_le_max_left 1 (Nat.div_le_div_right (by omega)))

private lemma map_outcome_levelPointOutcomePMF_some {fmt : FloatFormat} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (topIdx : Fin fmt.N) (i i₀ : Fin fmt.N) (offset : ℕ) :
    ((levelPointOutcomePMF weights G topIdx i offset).map InterLevelRoundOutcome.outcome)
      (some i₀) =
      if i = i₀ then
        if offset < approxLevelWeight weights G (fmt.levelExp i₀) - 1 then 1
        else ENNReal.ofReal (Int.fract (levelExactWeight weights (fmt.levelExp i₀) * (2 : ℝ) ^ G))
      else 0 := by
  classical
  dsimp [levelPointOutcomePMF]
  by_cases hi : i = i₀
  · subst hi; rw [ite_eq_left rfl]; split_ifs with hoff
    · rw [PMF.pure_map, PMF.pure_apply]; simp
    · rw [PMF.map_comp, PMF.map_apply,
        ← map_fst_boundaryRefinementPMF_true weights G (fmt.levelExp i), PMF.map_apply]
      exact tsum_congr fun p ↦ by rcases p with ⟨_ | _, n⟩ <;> simp
  · rw [ite_eq_right hi]; split_ifs with hoff
    · rw [PMF.pure_map, PMF.pure_apply]; simp [Ne.symm hi]
    · rw [PMF.map_comp, PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun p ↦ by rcases p with ⟨_ | _, n⟩ <;> simp [Ne.symm hi]

private lemma sum_fin_succ_split {M : Type*} [AddCommMonoid M] (n q : ℕ) (hn : n = q + 1)
    (f : ℕ → M) : (∑ off : Fin n, f off.val) = (∑ j : Fin q, f j.val) + f q := by
  subst hn; rw [Fin.sum_univ_castSucc]; simp

/-- Exact `ℝ≥0∞` single-round probability of accepting level `i` in `interLevelRoundPMF`
(`lem:inter-level-one-round`). -/
theorem interLevelRound_accept_level (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (i : Fin fmt.N) :
    ((interLevelRoundPMF fmt weights G hne).map InterLevelRoundOutcome.outcome) (some i) =
      ENNReal.ofReal ((levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G) /
        (totalApproxWeight weights G : ℝ)) := by
  let topIdx := topNonemptyLevelIdx weights hne
  let A := totalApproxWeight weights G
  have hA_real : (0 : ℝ) < (A : ℝ) := by exact_mod_cast totalApproxWeight_pos weights hne G
  rw [interLevelRoundPMF_def, PMF.map_bind, PMF.bind_apply, tsum_fintype,
    ← Equiv.sum_comp (levelBucketEquiv weights G), Finset.sum_congr rfl (fun p _ ↦ by
      rw [PMF.uniformFin_apply, interLevelScanLoop_levelBucketEquiv]),
    Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ hji ↦ Finset.sum_eq_zero fun off _ ↦ by
      rw [map_outcome_levelPointOutcomePMF_some, ite_eq_right hji, mul_zero])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i))), ← Finset.mul_sum]
  by_cases hsig : levelSigSum weights (fmt.levelExp i) = 0
  · rw [Finset.sum_eq_zero (fun off _ ↦
        Fin.elim0 (off.cast (approxLevelWeight_eq_zero_of_sigSum_zero G hsig))),
      mul_zero, show levelExactWeight weights (fmt.levelExp i) = 0 by
        rw [levelExactWeight_def, hsig]; simp,
      zero_mul, zero_div, ENNReal.ofReal_zero]
  · have hsig_pos : 0 < levelSigSum weights (fmt.levelExp i) := Nat.pos_of_ne_zero hsig
    set q := Int.toNat ⌊levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G⌋
    have hAi := approxLevelWeight_eq_of_sigSum_pos G hsig_pos
    let bval := ENNReal.ofReal
      (Int.fract (levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G))
    rw [Finset.sum_congr rfl (fun off _ ↦ by
        rw [map_outcome_levelPointOutcomePMF_some, ite_eq_left rfl]),
      sum_fin_succ_split _ q hAi (fun off ↦
        if off < approxLevelWeight weights G (fmt.levelExp i) - 1 then (1 : ℝ≥0∞) else bval),
      show ∑ j : Fin q, (if j.val < approxLevelWeight weights G (fmt.levelExp i) - 1
          then (1 : ℝ≥0∞) else bval) = (q : ℝ≥0∞) by
        rw [Finset.sum_congr rfl (fun j _ ↦ ite_eq_left (by omega)), Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, mul_one],
      ite_eq_right (by omega), ← ENNReal.ofReal_natCast q,
      ← ENNReal.ofReal_add (Nat.cast_nonneg q) (Int.fract_nonneg _),
      show (q : ℝ) + Int.fract (levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G) =
        levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G by
        rw [show (q : ℝ) = (⌊levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G⌋ : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg
            (floor_levelExactWeight_mul_nonneg weights G (fmt.levelExp i)), Int.floor_add_fract],
      ENNReal.ofReal_div_of_pos hA_real, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]

/-- Real-valued single-round probability of accepting level `i` in `interLevelRoundPMF`
(`lem:inter-level-one-round`): equals `(W_i * 2 ^ G) / A`. -/
theorem interLevelRound_accept_level_toReal (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (i : Fin fmt.N) :
    (((interLevelRoundPMF fmt weights G hne).map InterLevelRoundOutcome.outcome)
      (some i)).toReal =
      (levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G) /
        (totalApproxWeight weights G : ℝ) := by
  rw [interLevelRound_accept_level, ENNReal.toReal_ofReal]
  have := levelExactWeight_nonneg weights (fmt.levelExp i); positivity

/-- Real-valued single-round probability of accepting some level in `interLevelRoundPMF`
(`lem:inter-level-one-round`): equals `M / A`. -/
theorem interLevelRound_accept_any_toReal (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights) :
    1 - (((interLevelRoundPMF fmt weights G hne).map InterLevelRoundOutcome.outcome)
      none).toReal =
      totalExactMass weights G / (totalApproxWeight weights G : ℝ) := by
  set μ := (interLevelRoundPMF fmt weights G hne).map InterLevelRoundOutcome.outcome
  have htot : (∑ i : Fin fmt.N, μ (some i)) + μ none = 1 := by
    have hsum := μ.tsum_coe; rwa [tsum_fintype, Fintype.sum_option, add_comm] at hsum
  have hreal := congrArg ENNReal.toReal (ENNReal.eq_sub_of_add_eq (μ.apply_ne_top none) htot).symm
  rw [ENNReal.toReal_sub_of_le (μ.coe_le_one none) ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_sum fun i _ ↦ μ.apply_ne_top (some i)] at hreal
  rw [hreal, totalExactMass_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ interLevelRound_accept_level_toReal fmt weights G hne i

/-- Total exact mass `totalExactMass weights G` is strictly positive whenever
`0 < activeCount weights`. -/
theorem totalExactMass_pos {fmt : FloatFormat} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) (G : ℤ) :
    0 < totalExactMass weights G := by
  let topIdx := topNonemptyLevelIdx weights hne
  have hsig := levelSigSum_topNonemptyLevelExp_pos weights hne
  rw [topNonemptyLevelExp_def] at hsig
  exact lt_of_lt_of_le (by rw [levelExactWeight_def]; positivity) (Finset.single_le_sum
    (f := fun i : Fin fmt.N ↦ levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G)
    (fun i _ ↦ by have := levelExactWeight_nonneg weights (fmt.levelExp i); positivity)
    (Finset.mem_univ topIdx))

/-- Every nonempty sampler (`0 < activeCount weights`) has strictly positive single-round
acceptance probability (`(roundPMF.map outcome) none < 1`). -/
theorem interLevelRound_map_outcome_none_lt_one (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights) :
    (interLevelRoundPMF fmt weights G hne).map InterLevelRoundOutcome.outcome none < 1 := by
  have hA : (0 : ℝ) < (totalApproxWeight weights G : ℝ) := by
    exact_mod_cast totalApproxWeight_pos weights hne G
  have hlt_real : (((interLevelRoundPMF fmt weights G hne).map
      InterLevelRoundOutcome.outcome) none).toReal < 1 := by
    have hacc := interLevelRound_accept_any_toReal fmt weights G hne
    have hpos : 0 < totalExactMass weights G / (totalApproxWeight weights G : ℝ) :=
      div_pos (totalExactMass_pos weights hne G) hA
    linarith
  rw [← ENNReal.toReal_one] at hlt_real
  exact (ENNReal.toReal_lt_toReal
    (((interLevelRoundPMF fmt weights G hne).map InterLevelRoundOutcome.outcome).apply_ne_top none)
    ENNReal.one_ne_top).mp hlt_real

/-! ### Full Stopped Inter-Level Sampling and Complexity Guarantees -/

section StoppedSampler

/-- Stopped execution trace distribution of exact inter-level sampling (`alg:inter-level`),
repeating independent outer rounds until the first accepting round. -/
noncomputable def interLevelTracePMF (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) : PMF (PMF.RetryTrace (InterLevelRoundOutcome fmt.N)) :=
  PMF.retryTracePMF (interLevelRoundPMF fmt weights G hne) InterLevelRoundOutcome.outcome
    (interLevelRound_map_outcome_none_lt_one fmt weights G hne)

/-- Unfolding formula for `interLevelTracePMF`. -/
lemma interLevelTracePMF_def (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) :
    interLevelTracePMF fmt weights G hne =
      PMF.retryTracePMF (interLevelRoundPMF fmt weights G hne) InterLevelRoundOutcome.outcome
        (interLevelRound_map_outcome_none_lt_one fmt weights G hne) := rfl

/-- Exact level distribution returned by `alg:inter-level` upon termination. -/
noncomputable def interLevelPMF (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) : PMF (Fin fmt.N) :=
  PMF.retryPMF ((interLevelRoundPMF fmt weights G hne).map InterLevelRoundOutcome.outcome)
    (interLevelRound_map_outcome_none_lt_one fmt weights G hne)

/-- Unfolding formula for `interLevelPMF`. -/
lemma interLevelPMF_def (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) :
    interLevelPMF fmt weights G hne =
      PMF.retryPMF ((interLevelRoundPMF fmt weights G hne).map InterLevelRoundOutcome.outcome)
        (interLevelRound_map_outcome_none_lt_one fmt weights G hne) := rfl

/-- Extracting the accepted level from the final round of `interLevelTracePMF` recovers
`interLevelPMF` identically. -/
theorem map_getD_outcome_traceAccept_interLevelTracePMF (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) :
    (interLevelTracePMF fmt weights G hne).map
        (fun t ↦ t.2.2.outcome.getD ⟨0, fmt.hN⟩) =
      interLevelPMF fmt weights G hne :=
  PMF.map_getD_decode_traceAccept_retryTracePMF (interLevelRoundPMF fmt weights G hne)
    InterLevelRoundOutcome.outcome (interLevelRound_map_outcome_none_lt_one fmt weights G hne)
    ⟨0, fmt.hN⟩

/-- Exactness of inter-level sampling (`thm:inter-level-exactness`): `interLevelPMF` returns
level `i` with real probability `W_i / ∑_j W_j`, independent of the global shift `G`. -/
theorem interLevelPMF_toReal_apply (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) (i : Fin fmt.N) :
    (interLevelPMF fmt weights G hne i).toReal =
      levelExactWeight weights (fmt.levelExp i) / totalRawWeight weights := by
  have hA_ne : (totalApproxWeight weights G : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (totalApproxWeight_pos weights hne G))
  have hpow_ne : (2 : ℝ) ^ G ≠ 0 := by positivity
  rw [interLevelPMF_def, PMF.retryPMF_toReal_apply,
    interLevelRound_accept_level_toReal fmt weights G hne i,
    interLevelRound_accept_any_toReal fmt weights G hne,
    div_div_div_cancel_right₀ hA_ne, totalExactMass_eq_mul_two_zpow weights G,
    mul_div_mul_right _ _ hpow_ne]

/-- Exact `ℝ≥0∞` evaluation of `interLevelPMF` at level `i`. -/
theorem interLevelPMF_apply (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) (i : Fin fmt.N) :
    interLevelPMF fmt weights G hne i =
      ENNReal.ofReal (levelExactWeight weights (fmt.levelExp i) / totalRawWeight weights) := by
  rw [← ENNReal.ofReal_toReal ((interLevelPMF fmt weights G hne).apply_ne_top i),
    interLevelPMF_toReal_apply]

private lemma levelPointOutcomePMF_expectation (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (topIdx : Fin fmt.N)
    (i : Fin fmt.N) (off : ℕ) (g : InterLevelRoundOutcome fmt.N → ℝ) (hg0 : ∀ r, 0 ≤ g r)
    (hsum : Summable (fun p : Bool × ℕ ↦
      (boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights (fmt.levelExp i))
        (G + fmt.levelExp i) p).toReal *
        g ⟨if p.1 then some i else none, topIdx.val - i.val + 1, 1, p.2⟩)) :
    Summable (fun r : InterLevelRoundOutcome fmt.N ↦
      (levelPointOutcomePMF weights G topIdx i off r).toReal * g r) ∧
    ∑' r : InterLevelRoundOutcome fmt.N,
        (levelPointOutcomePMF weights G topIdx i off r).toReal * g r =
      if off < approxLevelWeight weights G (fmt.levelExp i) - 1 then
        g ⟨some i, topIdx.val - i.val + 1, 0, 0⟩
      else
        ∑' p : Bool × ℕ,
          (boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights (fmt.levelExp i))
            (G + fmt.levelExp i) p).toReal *
            g ⟨if p.1 then some i else none, topIdx.val - i.val + 1, 1, p.2⟩ := by
  rw [levelPointOutcomePMF_def]; split_ifs with hoff
  · exact summable_and_tsum_pure _ g
  · exact summable_and_tsum_map_of_summable _ _ g hg0 hsum

private lemma round_expectation_bucket_sum (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (g : InterLevelRoundOutcome fmt.N → ℝ) (hg0 : ∀ r, 0 ≤ g r)
    (hK : ∀ (i : Fin fmt.N) (off : Fin (approxLevelWeight weights G (fmt.levelExp i))),
      Summable (fun r : InterLevelRoundOutcome fmt.N ↦
        (levelPointOutcomePMF weights G (topNonemptyLevelIdx weights hne) i off.val r).toReal *
          g r)) :
    ∑' r : InterLevelRoundOutcome fmt.N,
        (interLevelRoundPMF fmt weights G hne r).toReal * g r =
      (totalApproxWeight weights G : ℝ)⁻¹ *
        ∑ i : Fin fmt.N,
          ∑ off : Fin (approxLevelWeight weights G (fmt.levelExp i)),
            ∑' r : InterLevelRoundOutcome fmt.N,
              (levelPointOutcomePMF weights G
                (topNonemptyLevelIdx weights hne) i off.val r).toReal * g r := by
  rw [interLevelRoundPMF_def, (summable_and_tsum_bind_fintype
    (PMF.uniformFin (totalApproxWeight weights G) (totalApproxWeight_pos weights hne G))
    (fun x ↦ interLevelScanLoop weights G (topNonemptyLevelIdx weights hne)
      ((topNonemptyLevelIdx weights hne).val + 1) le_rfl x.val)
    g hg0 fun x ↦ by
      set p := (levelBucketEquiv weights G).symm x
      rw [← (levelBucketEquiv weights G).apply_symm_apply x, interLevelScanLoop_levelBucketEquiv]
      exact hK p.1 p.2).2,
    ← Equiv.sum_comp (levelBucketEquiv weights G), Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun off _ ↦ by
    rw [interLevelScanLoop_levelBucketEquiv, PMF.uniformFin_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]

private lemma round_expectation_boundary_only (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (g : InterLevelRoundOutcome fmt.N → ℝ) (hg0 : ∀ r, 0 ≤ g r) (c : ℕ → ℝ)
    (hsafe_val : ∀ i : Fin fmt.N,
      g ⟨some i, (topNonemptyLevelIdx weights hne).val - i.val + 1, 0, 0⟩ = 0)
    (hbnd_val : ∀ (i : Fin fmt.N) (p : Bool × ℕ),
      g ⟨if p.1 then some i else none,
        (topNonemptyLevelIdx weights hne).val - i.val + 1, 1, p.2⟩ = c p.2)
    (hc_sum : ∀ i : Fin fmt.N,
      Summable (fun p : Bool × ℕ ↦
        (boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights (fmt.levelExp i))
          (G + fmt.levelExp i) p).toReal * c p.2)) :
    ∑' r : InterLevelRoundOutcome fmt.N,
        (interLevelRoundPMF fmt weights G hne r).toReal * g r =
      (totalApproxWeight weights G : ℝ)⁻¹ *
        ∑ i ∈ nonemptyLevelIndices weights,
          ∑' p : Bool × ℕ,
            (boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights (fmt.levelExp i))
              (G + fmt.levelExp i) p).toReal * c p.2 := by
  let topIdx := topNonemptyLevelIdx weights hne
  have hpoint := fun (i : Fin fmt.N) (off : Fin (approxLevelWeight weights G (fmt.levelExp i))) ↦
    levelPointOutcomePMF_expectation fmt weights G topIdx i off.val g hg0
      ((hc_sum i).congr fun p ↦ by rw [hbnd_val i p])
  rw [round_expectation_bucket_sum fmt weights G hne g hg0 (fun i off ↦ (hpoint i off).1)]
  congr 1
  have hlevel : ∀ i : Fin fmt.N,
      ∑ off : Fin (approxLevelWeight weights G (fmt.levelExp i)),
        ∑' r : InterLevelRoundOutcome fmt.N,
          (levelPointOutcomePMF weights G topIdx i off.val r).toReal * g r =
      if 0 < levelSigSum weights (fmt.levelExp i) then
        ∑' p : Bool × ℕ,
          (boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights (fmt.levelExp i))
            (G + fmt.levelExp i) p).toReal * c p.2
      else 0 := by
    intro i; rw [Finset.sum_congr rfl fun off _ ↦ (hpoint i off).2]
    by_cases hsig : levelSigSum weights (fmt.levelExp i) = 0
    · rw [ite_eq_right (by omega)]
      exact Finset.sum_eq_zero fun off _ ↦
        Fin.elim0 (off.cast (approxLevelWeight_eq_zero_of_sigSum_zero G hsig))
    · have hsig_pos : 0 < levelSigSum weights (fmt.levelExp i) := Nat.pos_of_ne_zero hsig
      rw [ite_eq_left hsig_pos]
      set q := Int.toNat ⌊levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G⌋
      have hAi := approxLevelWeight_eq_of_sigSum_pos G hsig_pos
      let bval := ∑' p : Bool × ℕ,
        (boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights (fmt.levelExp i))
          (G + fmt.levelExp i) p).toReal * c p.2
      rw [Finset.sum_congr rfl (fun off _ ↦ by
          rw [hsafe_val i, tsum_congr fun p ↦ by rw [hbnd_val i p]]),
        sum_fin_succ_split _ q hAi (fun off ↦
          if off < approxLevelWeight weights G (fmt.levelExp i) - 1 then (0 : ℝ) else bval),
        Finset.sum_eq_zero (fun j _ ↦ ite_eq_left (by omega)), zero_add, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl (fun i _ ↦ hlevel i), ← Finset.sum_filter]; rfl

/-- Exact single-round expected number of boundary-refinement entries in `interLevelRoundPMF`:
equals `nonemptyLevelCount weights / totalApproxWeight weights G`. -/
theorem interLevelRound_expected_boundary_entries (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights) :
    ∑' r : InterLevelRoundOutcome fmt.N,
        (interLevelRoundPMF fmt weights G hne r).toReal * (r.boundaryEntries : ℝ) =
      (nonemptyLevelCount weights : ℝ) / (totalApproxWeight weights G : ℝ) := by
  rw [round_expectation_boundary_only fmt weights G hne (fun r ↦ (r.boundaryEntries : ℝ))
    (fun r ↦ Nat.cast_nonneg r.boundaryEntries) (fun _ ↦ 1) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun i ↦ (ENNReal.summable_toReal (boundaryRefinementPMF fmt.b fmt.hb
      (levelSigSum weights (fmt.levelExp i)) (G + fmt.levelExp i)).tsum_coe_ne_top).congr
      fun p ↦ by simp),
    Finset.sum_congr rfl (fun i _ ↦ by
      set ν := boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights (fmt.levelExp i))
        (G + fmt.levelExp i)
      simp_rw [mul_one]
      rw [← ENNReal.tsum_toReal_eq (fun p ↦ ν.apply_ne_top p), ν.tsum_coe, ENNReal.toReal_one]),
    Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_mul_inv, mul_comm]; rfl

/-- Exact expected total number of boundary-refinement entries across `interLevelTracePMF`:
equals `nonemptyLevelCount weights / totalExactMass weights G`. -/
theorem interLevelTracePMF_expected_boundary_entries (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights) :
    ∑' t : PMF.RetryTrace (InterLevelRoundOutcome fmt.N),
        (interLevelTracePMF fmt weights G hne t).toReal *
          PMF.traceCost (fun r ↦ (r.boundaryEntries : ℝ)) t =
      (nonemptyLevelCount weights : ℝ) / totalExactMass weights G := by
  have hA_ne : (totalApproxWeight weights G : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (totalApproxWeight_pos weights hne G))
  rw [interLevelTracePMF_def,
    PMF.tsum_traceCost_retryTracePMF (interLevelRoundPMF fmt weights G hne)
      InterLevelRoundOutcome.outcome (interLevelRound_map_outcome_none_lt_one fmt weights G hne)
      (fun r ↦ Nat.cast_nonneg r.boundaryEntries)
      (summable_of_pmf_mul_le_support (interLevelRoundPMF fmt weights G hne)
        (fun r ↦ (r.boundaryEntries : ℝ)) (fun r ↦ Nat.cast_nonneg r.boundaryEntries) (1 : ℝ)
        (fun _ hr ↦ (Nat.cast_le.mpr
          (mem_support_interLevelRoundPMF_boundaryEntries_le_one fmt weights G hne hr)).trans_eq
          Nat.cast_one)).1,
    interLevelRound_expected_boundary_entries fmt weights G hne,
    interLevelRound_accept_any_toReal fmt weights G hne, div_div_div_cancel_right₀ hA_ne]

/-- Slow-path overhead bound (`cor:slow-path-overhead`, nonempty-level form): expected total
boundary-refinement entries across `interLevelTracePMF` is at most
`nonemptyLevelCount weights / totalExactMass weights G`. -/
theorem interLevelTracePMF_expected_boundary_entries_le_nonempty (fmt : FloatFormat)
    {ι : Type*} [Fintype ι] (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ)
    (hne : 0 < activeCount weights) :
    ∑' t : PMF.RetryTrace (InterLevelRoundOutcome fmt.N),
        (interLevelTracePMF fmt weights G hne t).toReal *
          PMF.traceCost (fun r ↦ (r.boundaryEntries : ℝ)) t ≤
      (nonemptyLevelCount weights : ℝ) / totalExactMass weights G :=
  (interLevelTracePMF_expected_boundary_entries fmt weights G hne).le

/-- Slow-path overhead bound (`cor:slow-path-overhead`): expected total boundary-refinement
entries across `interLevelTracePMF` is at most `fmt.N / totalExactMass weights G`. -/
theorem interLevelTracePMF_expected_boundary_entries_le (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights) :
    ∑' t : PMF.RetryTrace (InterLevelRoundOutcome fmt.N),
        (interLevelTracePMF fmt weights G hne t).toReal *
          PMF.traceCost (fun r ↦ (r.boundaryEntries : ℝ)) t ≤
      (fmt.N : ℝ) / totalExactMass weights G :=
  (interLevelTracePMF_expected_boundary_entries fmt weights G hne).trans_le
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (nonemptyLevelCount_le_N weights)) (totalExactMass_pos weights hne G).le)

/-- Good-shift slow-path overhead bound (`cor:good-shift-overhead`): under
`IsGoodShift fmt K weights G` and `fmt.N < 2 ^ K`, expected total boundary-refinement entries
across `interLevelTracePMF` is at most `fmt.N / (2 ^ K - fmt.N)`. -/
theorem interLevelTracePMF_expected_boundary_entries_le_of_good (fmt : FloatFormat)
    {ι : Type*} [Fintype ι] (weights : ι → Option (NormalizedWeight fmt))
    (K : ℕ) (G : ℤ) (hne : 0 < activeCount weights)
    (hgood : IsGoodShift fmt K weights G) (hNK : fmt.N < 2 ^ K) :
    ∑' t : PMF.RetryTrace (InterLevelRoundOutcome fmt.N),
        (interLevelTracePMF fmt weights G hne t).toReal *
          PMF.traceCost (fun r ↦ (r.boundaryEntries : ℝ)) t ≤
      (fmt.N : ℝ) / ((2 ^ K : ℝ) - (fmt.N : ℝ)) := by
  have hA_ge : (2 ^ K : ℝ) ≤ (totalApproxWeight weights G : ℝ) := by exact_mod_cast hgood
  exact (interLevelTracePMF_expected_boundary_entries_le fmt weights G hne).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg fmt.N) (sub_pos.mpr (by exact_mod_cast hNK))
      (by linarith [totalApproxWeight_sub_N_le_totalExactMass weights G]))

/-- Strongly-good-shift slow-path overhead bound (`cor:good-shift-overhead`): when
`IsStronglyGoodShift fmt L weights G` and `fmt.N < 2 ^ L`, expected total boundary-refinement
entries across `interLevelTracePMF` is at most `fmt.N / (2 ^ L - fmt.N)`. -/
theorem interLevelTracePMF_expected_boundary_entries_le_of_stronglyGood (fmt : FloatFormat)
    {ι : Type*} [Fintype ι] (weights : ι → Option (NormalizedWeight fmt))
    (L : ℕ) (G : ℤ) (hne : 0 < activeCount weights)
    (hsg : IsStronglyGoodShift fmt L weights G) (hNL : fmt.N < 2 ^ L) :
    ∑' t : PMF.RetryTrace (InterLevelRoundOutcome fmt.N),
        (interLevelTracePMF fmt weights G hne t).toReal *
          PMF.traceCost (fun r ↦ (r.boundaryEntries : ℝ)) t ≤
      (fmt.N : ℝ) / ((2 ^ L : ℝ) - (fmt.N : ℝ)) :=
  interLevelTracePMF_expected_boundary_entries_le_of_good fmt weights L G hne hsg hNL

private lemma unit_bucket_of_two_mul_b_le_sub {fmt : FloatFormat} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (hne : 0 < activeCount weights) (hact : activeCount weights < 2 ^ fmt.b)
    (hsafe : IsSafeShift fmt weights G) (i : Fin fmt.N)
    (hdist : 2 * fmt.b ≤ (topNonemptyLevelIdx weights hne).val - i.val) :
    approxLevelWeight weights G (fmt.levelExp i) ≤ 1 := by
  by_cases hsig : levelSigSum weights (fmt.levelExp i) = 0
  · rw [approxLevelWeight_eq_zero_of_sigSum_zero G hsig]; exact Nat.zero_le 1
  · have hsig_pos : 0 < levelSigSum weights (fmt.levelExp i) := Nat.pos_of_ne_zero hsig
    let topIdx := topNonemptyLevelIdx weights hne
    let lam := fmt.levelExp topIdx
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hpow_top : (2 : ℝ) ^ ((fmt.b : ℤ) - 1 + (lam + G)) < (2 : ℝ) ^ (fmt.b : ℤ) := by
      have hss_r : (2 : ℝ) ^ ((fmt.b : ℤ) - 1) ≤ (levelSigSum weights lam : ℝ) := by
        rw [← show ((2 ^ (fmt.b - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((fmt.b : ℤ) - 1) by
          rw [Nat.cast_pow, ← zpow_natCast,
            show ((fmt.b - 1 : ℕ) : ℤ) = (fmt.b : ℤ) - 1 by have := fmt.hb; omega]; norm_num]
        exact_mod_cast two_pow_pred_le_levelSigSum_topNonemptyLevelExp weights hne
      calc (2 : ℝ) ^ ((fmt.b : ℤ) - 1 + (lam + G))
          = (2 : ℝ) ^ ((fmt.b : ℤ) - 1) * (2 : ℝ) ^ (lam + G) := zpow_add₀ h2ne _ _
        _ ≤ (levelSigSum weights lam : ℝ) * (2 : ℝ) ^ (lam + G) :=
              mul_le_mul_of_nonneg_right hss_r (by positivity)
        _ = levelExactWeight weights lam * (2 : ℝ) ^ G :=
              (levelExactWeight_mul_two_zpow weights G lam).symm
        _ ≤ (approxLevelWeight weights G lam : ℝ) :=
              levelExactWeight_mul_le_approxLevelWeight weights G lam
        _ < (2 : ℝ) ^ (fmt.b : ℤ) := by
              exact_mod_cast lt_of_le_of_lt
                (Finset.single_le_sum (f := fun j ↦ approxLevelWeight weights G (fmt.levelExp j))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ topIdx)) hsafe
    have hlamG : lam + G ≤ 0 := by
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_top; omega
    have hlog_lt := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hact
    have hexp_le : fmt.levelExp i + G ≤
        -(fmt.b : ℤ) - ((Nat.log 2 (activeCount weights) + 1 : ℕ) : ℤ) := by
      have hi_le := Fin.le_iff_val_le_val.mp (le_topNonemptyLevelIdx_of_pos weights hne hsig_pos)
      dsimp only [lam] at hlamG; rw [FloatFormat.levelExp_def] at hlamG ⊢; omega
    have hW_lt_one : levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G < 1 := by
      calc levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G
          = (levelSigSum weights (fmt.levelExp i) : ℝ) * (2 : ℝ) ^ (fmt.levelExp i + G) :=
              levelExactWeight_mul_two_zpow weights G (fmt.levelExp i)
        _ < ((activeCount weights : ℝ) * (2 : ℝ) ^ (fmt.b : ℤ)) *
              (2 : ℝ) ^ (-(fmt.b : ℤ) - ((Nat.log 2 (activeCount weights) + 1 : ℕ) : ℤ)) :=
              lt_of_lt_of_le (mul_lt_mul_of_pos_right
                (by exact_mod_cast levelSigSum_lt_activeCount_mul weights hsig_pos) (by positivity))
                (mul_le_mul_of_nonneg_left
                  (zpow_le_zpow_right₀ (by norm_num) hexp_le) (by positivity))
        _ = (activeCount weights : ℝ) *
              (2 : ℝ) ^ (-((Nat.log 2 (activeCount weights) + 1 : ℕ) : ℤ)) := by
              rw [mul_assoc, ← zpow_add₀ h2ne]; congr 2; ring
        _ < (2 : ℝ) ^ ((Nat.log 2 (activeCount weights) + 1 : ℕ) : ℤ) *
              (2 : ℝ) ^ (-((Nat.log 2 (activeCount weights) + 1 : ℕ) : ℤ)) :=
              mul_lt_mul_of_pos_right (by exact_mod_cast (Nat.lt_pow_succ_log_self
                (by norm_num : 1 < 2) (activeCount weights) :
                activeCount weights < 2 ^ (Nat.log 2 (activeCount weights) + 1))) (by positivity)
        _ = 1 := by rw [← zpow_add₀ h2ne, add_neg_cancel, zpow_zero]
    rw [approxLevelWeight_eq_of_sigSum_pos G hsig_pos, Int.floor_eq_zero_iff.mpr
      ⟨mul_nonneg (levelExactWeight_nonneg weights (fmt.levelExp i)) (by positivity), hW_lt_one⟩]
    simp

private lemma two_mul_sum_Icc_one (n : ℕ) :
    2 * ∑ p ∈ Finset.Icc 1 n, p = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext x; simp; omega,
      Finset.sum_insert (by simp), mul_add, ih]; ring

/-- Expected scan length of one outer iteration (`cor:one-outer-iteration-scan`): under
`0 < activeCount weights`, `activeCount weights < 2 ^ fmt.b`, `IsSafeShift fmt weights G`, and
`IsGoodShift fmt K weights G`, the expected number of scanned levels in `interLevelRoundPMF`
is at most `2 * b + N * (N + 1) / 2 ^ (K + 1)`. -/
theorem interLevelRound_expected_scanned_levels_le (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (K : ℕ) (G : ℤ)
    (hne : 0 < activeCount weights) (hact : activeCount weights < 2 ^ fmt.b)
    (hsafe : IsSafeShift fmt weights G) (hgood : IsGoodShift fmt K weights G) :
    ∑' r : InterLevelRoundOutcome fmt.N,
        (interLevelRoundPMF fmt weights G hne r).toReal * (r.scannedLevels : ℝ) ≤
      2 * (fmt.b : ℝ) + ((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / (2 : ℝ) ^ (K + 1) := by
  let topIdx := topNonemptyLevelIdx weights hne
  let A := totalApproxWeight weights G
  have hA_real : (0 : ℝ) < (A : ℝ) := by exact_mod_cast totalApproxWeight_pos weights hne G
  have hpoint := fun (i : Fin fmt.N) (off : Fin (approxLevelWeight weights G (fmt.levelExp i))) ↦
    levelPointOutcomePMF_expectation fmt weights G topIdx i off.val
      (fun r ↦ (r.scannedLevels : ℝ)) (fun r ↦ Nat.cast_nonneg r.scannedLevels)
      (((ENNReal.summable_toReal (boundaryRefinementPMF fmt.b fmt.hb
        (levelSigSum weights (fmt.levelExp i)) (G + fmt.levelExp i)).tsum_coe_ne_top).mul_right
        ((topIdx.val - i.val + 1 : ℕ) : ℝ)).congr fun _ ↦ rfl)
  rw [round_expectation_bucket_sum fmt weights G hne (fun r ↦ (r.scannedLevels : ℝ))
    (fun r ↦ Nat.cast_nonneg r.scannedLevels) (fun i off ↦ (hpoint i off).1),
    Finset.sum_congr rfl fun i _ ↦ by
      have hconst : ∀ off : Fin (approxLevelWeight weights G (fmt.levelExp i)),
          ∑' r : InterLevelRoundOutcome fmt.N,
            (levelPointOutcomePMF weights G topIdx i off.val r).toReal * (r.scannedLevels : ℝ) =
            ((topIdx.val - i.val + 1 : ℕ) : ℝ) := fun off ↦ by
        rw [(hpoint i off).2]; dsimp only
        set ν := boundaryRefinementPMF fmt.b fmt.hb (levelSigSum weights (fmt.levelExp i))
          (G + fmt.levelExp i)
        rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun p ↦ ν.apply_ne_top p),
          ν.tsum_coe, ENNReal.toReal_one, one_mul, ite_self]
      rw [Finset.sum_congr rfl fun off _ ↦ hconst off, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]]
  let S_low := Finset.univ.filter fun i : Fin fmt.N ↦ i ≤ topIdx ∧ 2 * fmt.b ≤ topIdx.val - i.val
  have htail_real :
      ∑ i ∈ S_low, ((topIdx.val - i.val + 1 - 2 * fmt.b : ℕ) : ℝ) ≤
        ((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / 2 := by
    have hcast_le : (∑ i ∈ S_low, ((topIdx.val - i.val + 1 - 2 * fmt.b : ℕ) : ℝ)) ≤
        ((∑ p ∈ Finset.Icc 1 fmt.N, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_injOn
        (fun i : Fin fmt.N ↦ topIdx.val - i.val + 1 - 2 * fmt.b)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          dsimp only [S_low] at hi₁ hi₂
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.le_iff_val_le_val] at hi₁ hi₂; dsimp only at heq; ext; omega)
        (fun x hx ↦ by
          rw [Finset.mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
          dsimp only [S_low] at hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_Icc]; have htop_lt := topIdx.isLt; omega)
        (fun _ _ ↦ le_rfl) (fun b _ _ ↦ Nat.zero_le b)
    have h2_real : (2 : ℝ) * ((∑ p ∈ Finset.Icc 1 fmt.N, p : ℕ) : ℝ) =
        (fmt.N : ℝ) * ((fmt.N : ℝ) + 1) := by exact_mod_cast two_mul_sum_Icc_one fmt.N
    linarith
  have hterm_le : ∀ i : Fin fmt.N,
      (approxLevelWeight weights G (fmt.levelExp i) : ℝ) *
          ((topIdx.val - i.val + 1 : ℕ) : ℝ) ≤
        (approxLevelWeight weights G (fmt.levelExp i) : ℝ) * (2 * (fmt.b : ℝ)) +
          if i ∈ S_low then ((topIdx.val - i.val + 1 - 2 * fmt.b : ℕ) : ℝ) else 0 := by
    intro i; by_cases hle : i ≤ topIdx
    · by_cases hdist : 2 * fmt.b ≤ topIdx.val - i.val
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle, hdist⟩),
          show ((topIdx.val - i.val + 1 : ℕ) : ℝ) =
            2 * (fmt.b : ℝ) + ((topIdx.val - i.val + 1 - 2 * fmt.b : ℕ) : ℝ) by exact_mod_cast
            (by omega : topIdx.val - i.val + 1 = 2 * fmt.b + (topIdx.val - i.val + 1 - 2 * fmt.b)),
          mul_add]
        have hA1 : (approxLevelWeight weights G (fmt.levelExp i) : ℝ) ≤ 1 := by
          exact_mod_cast unit_bucket_of_two_mul_b_le_sub weights G hne hact hsafe i hdist
        linarith [mul_le_of_le_one_left (Nat.cast_nonneg (topIdx.val - i.val + 1 - 2 * fmt.b)) hA1]
      · rw [ite_eq_right (by simp [S_low, hdist]), add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) (Nat.cast_nonneg _)
    · rw [ite_eq_right (by simp [S_low, hle]), add_zero, approxLevelWeight_eq_zero_of_sigSum_zero G
        (levelSigSum_eq_zero_of_topNonemptyLevelExp_lt weights hne
          ((fmt.levelExp_lt_iff _ _).mpr (not_le.mp hle)))]; simp
  have htot_sum :
      ∑ i : Fin fmt.N, (approxLevelWeight weights G (fmt.levelExp i) : ℝ) *
          ((topIdx.val - i.val + 1 : ℕ) : ℝ) ≤
        (A : ℝ) * (2 * (fmt.b : ℝ)) + ((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / 2 :=
    (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans (by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, ← totalApproxWeight_def,
        Finset.sum_ite_mem, Finset.univ_inter]
      exact add_le_add_right htail_real _)
  have hinv_le : (A : ℝ)⁻¹ ≤ ((2 : ℝ) ^ K)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast hgood)
  calc (A : ℝ)⁻¹ * ∑ i : Fin fmt.N, (approxLevelWeight weights G (fmt.levelExp i) : ℝ) *
          ((topIdx.val - i.val + 1 : ℕ) : ℝ)
      ≤ (A : ℝ)⁻¹ * ((A : ℝ) * (2 * (fmt.b : ℝ)) + ((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / 2) :=
          mul_le_mul_of_nonneg_left htot_sum (inv_nonneg.mpr hA_real.le)
    _ = 2 * (fmt.b : ℝ) + (((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / 2) * (A : ℝ)⁻¹ := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hA_real.ne', one_mul, mul_comm (A : ℝ)⁻¹]
    _ ≤ 2 * (fmt.b : ℝ) + (((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / 2) * ((2 : ℝ) ^ K)⁻¹ := by
          linarith [mul_le_mul_of_nonneg_left hinv_le
            (by positivity : 0 ≤ ((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / 2)]
    _ = 2 * (fmt.b : ℝ) + ((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / (2 : ℝ) ^ (K + 1) := by
          rw [pow_succ', ← div_div, div_eq_mul_inv (((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / 2)]

/-- Single-round expected digit-comparison steps in `interLevelRoundPMF`: bounded above by
`2 * fmt.N / totalApproxWeight weights G`. -/
theorem interLevelRound_expected_digitSteps_le (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights) :
    ∑' r : InterLevelRoundOutcome fmt.N,
        (interLevelRoundPMF fmt weights G hne r).toReal * (r.digitSteps : ℝ) ≤
      2 * (fmt.N : ℝ) / (totalApproxWeight weights G : ℝ) := by
  have hA_pos : (0 : ℝ) < (totalApproxWeight weights G : ℝ) := by
    exact_mod_cast totalApproxWeight_pos weights hne G
  rw [round_expectation_boundary_only fmt weights G hne (fun r ↦ (r.digitSteps : ℝ))
    (fun r ↦ Nat.cast_nonneg r.digitSteps) (fun n ↦ (n : ℝ)) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun i ↦ summable_steps_boundaryRefinementPMF fmt.b fmt.hb
      (levelSigSum weights (fmt.levelExp i)) (G + fmt.levelExp i)), div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hA_pos.le)
  calc ∑ i ∈ nonemptyLevelIndices weights, _
      ≤ ∑ _i ∈ nonemptyLevelIndices weights, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦
          tsum_steps_boundaryRefinementPMF_level_le_two weights G (fmt.levelExp i)
    _ ≤ 2 * (fmt.N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (nonemptyLevelCount_le_N weights))
          (by norm_num)

/-- Total expected inter-level work across the stopped execution trace (`thm:main-guarantee`
inter-level runtime): under `0 < activeCount weights`, `activeCount weights < 2 ^ fmt.b`,
`IsSafeShift fmt weights G`, `IsGoodShift fmt K weights G`, and `fmt.N < 2 ^ K`, the expected
sum of scanned levels and boundary-refinement digit comparisons is bounded by an explicit
closed-form constant depending only on `(fmt.b, fmt.N, K)`. -/
theorem interLevelTracePMF_expected_work_le (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (K : ℕ) (G : ℤ)
    (hne : 0 < activeCount weights) (hact : activeCount weights < 2 ^ fmt.b)
    (hsafe : IsSafeShift fmt weights G) (hgood : IsGoodShift fmt K weights G)
    (hNK : fmt.N < 2 ^ K) :
    ∑' t : PMF.RetryTrace (InterLevelRoundOutcome fmt.N),
        (interLevelTracePMF fmt weights G hne t).toReal *
          PMF.traceCost (fun r ↦ (r.scannedLevels : ℝ) + (r.digitSteps : ℝ)) t ≤
      (2 * (fmt.b : ℝ) * (2 ^ K : ℝ) + ((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / 2 + 2 * (fmt.N : ℝ)) /
        ((2 ^ K : ℝ) - (fmt.N : ℝ)) := by
  have hden_pos : (0 : ℝ) < (2 ^ K : ℝ) - (fmt.N : ℝ) := sub_pos.mpr (by exact_mod_cast hNK)
  have hA_ge : (2 ^ K : ℝ) ≤ (totalApproxWeight weights G : ℝ) := by exact_mod_cast hgood
  have hA_pos : (0 : ℝ) < (totalApproxWeight weights G : ℝ) := lt_of_lt_of_le (by positivity) hA_ge
  have hsumm_scan := (summable_of_pmf_mul_le_support (interLevelRoundPMF fmt weights G hne)
    (fun r ↦ (r.scannedLevels : ℝ)) (fun r ↦ Nat.cast_nonneg r.scannedLevels) (fmt.N : ℝ)
    (fun _ hr ↦ Nat.cast_le.mpr
      (mem_support_interLevelRoundPMF_scannedLevels_bounds fmt weights G hne hr).2)).1
  have hsumm_dig := (summable_of_pmf_mul_le_support (interLevelRoundPMF fmt weights G hne)
    (fun r ↦ (r.digitSteps : ℝ)) (fun r ↦ Nat.cast_nonneg r.digitSteps)
    (ProbabilityTheory.dyadicMinDigits fmt.b (G + fmt.eMin) : ℝ)
    (fun _ hr ↦ Nat.cast_le.mpr
      (mem_support_interLevelRoundPMF_digitSteps_le fmt weights G hne hr))).1
  have h1 := PMF.tsum_traceCost_retryTracePMF_le (interLevelRoundPMF fmt weights G hne)
    InterLevelRoundOutcome.outcome (interLevelRound_map_outcome_none_lt_one fmt weights G hne)
    (fun r ↦ add_nonneg (Nat.cast_nonneg r.scannedLevels) (Nat.cast_nonneg r.digitSteps))
    ((hsumm_scan.add hsumm_dig).congr fun r ↦ by ring)
    (B := 2 * (fmt.b : ℝ) + ((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / (2 : ℝ) ^ (K + 1) +
      2 * (fmt.N : ℝ) / (2 ^ K : ℝ))
    (p_acc := ((2 ^ K : ℝ) - (fmt.N : ℝ)) / (2 ^ K : ℝ)) (div_pos hden_pos (by positivity))
    (by
      have hdig_K := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * (fmt.N : ℝ))
        (by positivity : (0 : ℝ) < (2 ^ K : ℝ)) hA_ge
      rw [show (fun r : InterLevelRoundOutcome fmt.N ↦
            (interLevelRoundPMF fmt weights G hne r).toReal *
              ((r.scannedLevels : ℝ) + (r.digitSteps : ℝ))) =
          fun r ↦ (interLevelRoundPMF fmt weights G hne r).toReal * (r.scannedLevels : ℝ) +
            (interLevelRoundPMF fmt weights G hne r).toReal * (r.digitSteps : ℝ)
        from funext fun r ↦ mul_add _ _ _, hsumm_scan.tsum_add hsumm_dig]
      linarith [interLevelRound_expected_scanned_levels_le fmt weights K G hne hact hsafe hgood,
        interLevelRound_expected_digitSteps_le fmt weights G hne])
    (by
      rw [interLevelRound_accept_any_toReal fmt weights G hne]
      calc ((2 ^ K : ℝ) - (fmt.N : ℝ)) / (2 ^ K : ℝ)
          ≤ ((totalApproxWeight weights G : ℝ) - (fmt.N : ℝ)) /
              (totalApproxWeight weights G : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hA_pos]
            linarith [mul_nonneg (sub_nonneg.mpr hA_ge) (Nat.cast_nonneg fmt.N)]
        _ ≤ totalExactMass weights G / (totalApproxWeight weights G : ℝ) :=
            div_le_div_of_nonneg_right (totalApproxWeight_sub_N_le_totalExactMass weights G)
              hA_pos.le)
  refine h1.trans_eq ?_
  have h2K_ne : (2 : ℝ) ^ K ≠ 0 := by positivity
  rw [pow_succ']; field_simp [hden_pos.ne', h2K_ne]

end StoppedSampler

/-! ### Non-Vacuity Witness in IEEE-64 -/

section Witness

private def interW0 : NormalizedWeight ieee64FloatFormat :=
  (⟨⟨1023, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩ :
    PositiveBinaryFloat 53 11).normalize (by norm_num) (by norm_num) (by norm_num)

private def interW1 : NormalizedWeight ieee64FloatFormat :=
  (⟨⟨976, by decide⟩, ⟨2 ^ 51, by decide⟩, by decide, by decide⟩ :
    PositiveBinaryFloat 53 11).normalize (by norm_num) (by norm_num) (by norm_num)

private def interWitnessWeights : Fin 2 → Option (NormalizedWeight ieee64FloatFormat)
  | 0 => some interW0
  | 1 => some interW1

private lemma interWitness_levelSigSum (i : Fin ieee64FloatFormat.N) :
    levelSigSum interWitnessWeights (ieee64FloatFormat.levelExp i) =
      if i.val = 1074 then 2 ^ 63 else if i.val = 1027 then 3 * 2 ^ 62 else 0 := by
  have hl0 : interW0.level.val = 1074 := by decide
  have hl1 : interW1.level.val = 1027 := by decide
  have hs0 : interW0.sig = 2 ^ 63 := by decide
  have hs1 : interW1.sig = 3 * 2 ^ 62 := by decide
  rw [levelSigSum_def, Fin.sum_univ_two]
  change itemLevelSig (some interW0) (ieee64FloatFormat.levelExp i) +
    itemLevelSig (some interW1) (ieee64FloatFormat.levelExp i) = _
  simp only [itemLevelSig_some, NormalizedWeight.exp_def, FloatFormat.levelExp_inj, Fin.ext_iff,
    hl0, hl1]
  rw [hs0, hs1]; split_ifs <;> omega

private lemma sum_eq_pairSet {M : Type*} [AddCommMonoid M]
    (f : Fin ieee64FloatFormat.N → M)
    (h0 : ∀ i : Fin ieee64FloatFormat.N, i.val ≠ 1074 → i.val ≠ 1027 → f i = 0) :
    ∑ i : Fin ieee64FloatFormat.N, f i = f ⟨1074, by decide⟩ + f ⟨1027, by decide⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨1074, by decide⟩, ⟨1027, by decide⟩} : Finset _))
      (fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact h0 i (fun h ↦ hi.1 (Fin.ext h)) (fun h ↦ hi.2 (Fin.ext h))),
    Finset.sum_pair (by intro h; apply_fun Fin.val at h; norm_num at h)]

/-- Concrete non-degenerate IEEE-64 inter-level sampling witness (`b = 64`, `N = 2098`, `K = 32`,
`L = 46`, `G = 46`) with two normal `PositiveBinaryFloat 53 11` weights (`1.0` at exponent `-63`
and `1.5 * 2 ^ (-47)` at exponent `-110`):
- satisfies `IsSafeShift`, `IsGoodShift`, and `IsStronglyGoodShift`;
- exercises a genuinely fractional boundary (`Int.fract (W_{-110} * 2 ^ 46) = 3 / 4 ∈ (0, 1)`)
  and positive single-round restart probability `5 / (2 ^ 48 + 8) > 0`;
- recovers exact output probabilities `2 ^ 48 / (2 ^ 48 + 3)` at level `1074` and
  `3 / (2 ^ 48 + 3)` at level `1027`;
- satisfies the slow-path boundary-entry bound `≤ 2098 / (2 ^ 32 - 2098)`. -/
theorem exists_interLevel_nontrivial_witness :
    ∃ (weights : Fin 2 → Option (NormalizedWeight ieee64FloatFormat)) (G : ℤ)
      (hne : 0 < activeCount weights),
      activeCount weights = 2 ∧
      nonemptyLevelCount weights = 2 ∧
      IsSafeShift ieee64FloatFormat weights G ∧
      IsGoodShift ieee64FloatFormat ieee64ShiftSchedule.K weights G ∧
      IsStronglyGoodShift ieee64FloatFormat ieee64ShiftSchedule.L weights G ∧
      Int.fract (levelExactWeight weights (-110) * (2 : ℝ) ^ G) = 3 / 4 ∧
      (((interLevelRoundPMF ieee64FloatFormat weights G hne).map
        InterLevelRoundOutcome.outcome) none).toReal = 5 / ((2 : ℝ) ^ (48 : ℕ) + 8) ∧
      (interLevelPMF ieee64FloatFormat weights G hne ⟨1074, by decide⟩).toReal =
        (2 : ℝ) ^ (48 : ℕ) / ((2 : ℝ) ^ (48 : ℕ) + 3) ∧
      (interLevelPMF ieee64FloatFormat weights G hne ⟨1027, by decide⟩).toReal =
        3 / ((2 : ℝ) ^ (48 : ℕ) + 3) ∧
      (∑' t : PMF.RetryTrace (InterLevelRoundOutcome ieee64FloatFormat.N),
        (interLevelTracePMF ieee64FloatFormat weights G hne t).toReal *
          PMF.traceCost (fun r ↦ (r.boundaryEntries : ℝ)) t) ≤
        (ieee64FloatFormat.N : ℝ) /
          ((2 ^ ieee64ShiftSchedule.K : ℝ) - (ieee64FloatFormat.N : ℝ)) := by
  have hne : 0 < activeCount interWitnessWeights := by decide
  have hexp0 : ieee64FloatFormat.levelExp ⟨1074, by decide⟩ = -63 := by
    rw [FloatFormat.levelExp_def, ieee64FloatFormat_eMin]; norm_num
  have hexp1 : ieee64FloatFormat.levelExp ⟨1027, by decide⟩ = -110 := by
    rw [FloatFormat.levelExp_def, ieee64FloatFormat_eMin]; norm_num
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hW0 : levelExactWeight interWitnessWeights (-63) = 1 := by
    rw [levelExactWeight_def, ← hexp0, interWitness_levelSigSum]; simp only [↓reduceIte]
    rw [hexp0]; push_cast
    rw [show (9223372036854775808 : ℝ) = (2 : ℝ) ^ (63 : ℤ) by norm_num, ← zpow_add₀ h2ne]; norm_num
  have hW1 : levelExactWeight interWitnessWeights (-110) = 3 * (2 : ℝ) ^ (-48 : ℤ) := by
    rw [levelExactWeight_def, ← hexp1, interWitness_levelSigSum]
    simp only [↓reduceIte, show (1027 : ℕ) ≠ 1074 by omega]; rw [hexp1]; push_cast
    rw [show (13835058055282163712 : ℝ) = 3 * (2 : ℝ) ^ (62 : ℤ) by norm_num, mul_assoc,
      ← zpow_add₀ h2ne]; norm_num
  have hW1_scaled : levelExactWeight interWitnessWeights (-110) * (2 : ℝ) ^ (46 : ℤ) = 3 / 4 := by
    rw [hW1, mul_assoc, ← zpow_add₀ h2ne]; norm_num
  have hA_tot : totalApproxWeight interWitnessWeights 46 = 2 ^ 46 + 2 := by
    rw [totalApproxWeight_def, sum_eq_pairSet _ (fun i h1 h2 ↦ by
      rw [approxLevelWeight_eq_zero_iff, interWitness_levelSigSum]; simp [h1, h2]),
      approxLevelWeight_eq_of_sigSum_pos 46 (by rw [interWitness_levelSigSum]; norm_num),
      approxLevelWeight_eq_of_sigSum_pos 46 (by rw [interWitness_levelSigSum]; norm_num), hexp0,
      hexp1, show ⌊levelExactWeight interWitnessWeights (-110) * (2 : ℝ) ^ (46 : ℤ)⌋ = 0 by
        rw [hW1_scaled, Int.floor_eq_zero_iff]; norm_num, hW0, one_mul,
      show (2 : ℝ) ^ (46 : ℤ) = ((2 ^ 46 : ℕ) : ℝ) by norm_num, Int.floor_natCast]; simp
  have hz48 : (2 : ℝ) ^ (-48 : ℤ) = ((2 : ℝ) ^ (48 : ℕ))⁻¹ := by norm_num
  have hW_tot : totalRawWeight interWitnessWeights =
      ((2 : ℝ) ^ (48 : ℕ) + 3) / (2 : ℝ) ^ (48 : ℕ) := by
    rw [totalRawWeight_def, sum_eq_pairSet _ (fun i h1 h2 ↦ by
      rw [levelExactWeight_def, interWitness_levelSigSum]; simp [h1, h2]),
      hexp0, hexp1, hW0, hW1, hz48]; field_simp
  have hgood : IsGoodShift ieee64FloatFormat ieee64ShiftSchedule.K interWitnessWeights 46 := by
    rw [isGoodShift_iff, hA_tot, ieee64ShiftSchedule_K]; norm_num
  have hpos : (2 : ℝ) ^ (48 : ℕ) + 3 ≠ 0 := by positivity
  have h48 : (2 : ℝ) ^ (48 : ℕ) ≠ 0 := by positivity
  exact ⟨interWitnessWeights, 46, hne, by decide,
    by rw [nonemptyLevelCount_def, nonemptyLevelIndices_def, Finset.card_filter,
        sum_eq_pairSet _ (fun i h1 h2 ↦ by rw [interWitness_levelSigSum]; simp [h1, h2]),
        interWitness_levelSigSum, interWitness_levelSigSum]; norm_num,
    by rw [isSafeShift_iff, hA_tot, ieee64FloatFormat_b]; norm_num, hgood,
    by rw [isStronglyGoodShift_iff, hA_tot, ieee64ShiftSchedule_L]; norm_num,
    by rw [hW1_scaled, Int.fract_eq_iff]; exact ⟨by norm_num, by norm_num, 0, by norm_num⟩,
    by have hacc := interLevelRound_accept_any_toReal ieee64FloatFormat interWitnessWeights 46 hne
       rw [totalExactMass_eq_mul_two_zpow, hW_tot, hA_tot] at hacc; push_cast at hacc; linarith,
    by rw [interLevelPMF_toReal_apply, hexp0, hW0, hW_tot]; field_simp [hpos],
    by rw [interLevelPMF_toReal_apply, hexp1, hW1, hW_tot, hz48]; field_simp [hpos, h48],
    interLevelTracePMF_expected_boundary_entries_le_of_good ieee64FloatFormat interWitnessWeights
      ieee64ShiftSchedule.K 46 hne hgood
      (by rw [ieee64FloatFormat_N, ieee64ShiftSchedule_K]; norm_num)⟩
end Witness
end Papers.arxiv_2506_14062
