module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.QPTBlocks
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Cryptographic Primitives and Quantum Information Helpers

This module defines the cryptographic primitives used in Sections 2 and 5 of `arXiv:2506.19542`,
together with statistical distance on countable `PMF`s, mixture density matrices, a spectral
projector threshold lemma for quantum state distinguishability, and stateful QPT quantum channels
for adaptive IND-CPA adversaries.

## Main definitions

* `statDist`: statistical (total variation) distance `½ ∑' a, |p(a) - q(a)|` on arbitrary `PMF`s.
* `QuantumState.mixDensity`: mixture density matrix `∑' ρ, μ(ρ) · ρ.density`.
* `spectralProjGe`: spectral projector onto eigenvalues `≥ t` of a Hermitian matrix.
* `QuantumChannelQPT`: uniform QPT channel mapping `(cls, ρ)` to `(cls', ρ')`.
* `QuantumOWF`, `QuantumPRG`, `EFIDPair`, `QEFIDPair`, `EFIPair`: quantumly-secure one-way
  functions (`def:OWFs`), PRGs, EFID pairs (`lem:EFID_OWF`), QEFID pairs (`C:ChuGolGra24`), and
  EFI pairs (`ITCS:BCQ23`).
* `QSKE`, `QCCCSKE`, `QCCCPKE`, `ClassicalPKE`: adaptive IND-CPA quantum and QCCC symmetric-key
  and public-key encryption schemes (`def:QSKE`, `def:QCCC_SKE`, `def:QCCC_PKE`, `lem:PKE`).
* `MixedOWSG`, `EVOWPuzz`, `OWPuzz`: mixed-state one-way state generators (`TQC:MorYam24`),
  efficiently verifiable one-way puzzles (`C:ChuGolGra24`), and one-way puzzles (`STOC:KhuTom24`).

## Main results

* `abs_sub_map_bool_le_statDist`, `exists_bool_distinguisher_eq_statDist`, `statDist_bind_le`:
  operational and data-processing properties of `statDist`.
* `isDensityMatrix_mixDensity`, `trace_mul_mixDensity`: density-matrix and trace laws for
  `QuantumState.mixDensity`.
* `spectralProjGe_trace_le`, `one_sub_spectralProjGe_trace_le`: spectral projector threshold
  bounds used in the `QSKE → EFIPair` reduction.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder MatrixOrder

/-! ### Statistical Distance on Countable `PMF`s -/

/-- Statistical (total variation) distance `½ ∑' a, |p(a) - q(a)|` on arbitrary `PMF`s. -/
@[expose] noncomputable def statDist {α : Type*} (p q : PMF α) : ℝ :=
  (1 / 2 : ℝ) * ∑' a : α, |(p a).toReal - (q a).toReal|

/-- Formula expressing `statDist p q` as half the `ℓ¹` sum of mass differences. -/
theorem statDist_eq_half_tsum {α : Type*} (p q : PMF α) :
    statDist p q = (1 / 2 : ℝ) * ∑' a : α, |(p a).toReal - (q a).toReal| := rfl

/-- Real-valued probabilities of a `PMF` are summable. -/
theorem summable_pmf_toReal {α : Type*} (p : PMF α) : Summable (fun a => (p a).toReal) := by
  have hsum : HasSum (fun a => p a) 1 := p.hasSum_coe_one
  exact ENNReal.summable_toReal (by rw [hsum.tsum_eq]; exact ENNReal.one_ne_top)

/-- The real probabilities of a `PMF` sum to `1`. -/
theorem tsum_pmf_toReal {α : Type*} (p : PMF α) : ∑' a : α, (p a).toReal = 1 := by
  have h1 := ENNReal.tsum_toReal_eq (f := fun a => p a) (fun a => p.apply_ne_top a)
  rw [← h1, p.tsum_coe, ENNReal.toReal_one]

/-- Pointwise absolute differences of two `PMF`s are summable. -/
theorem summable_abs_sub_pmf {α : Type*} (p q : PMF α) :
    Summable (fun a => |(p a).toReal - (q a).toReal|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun a => ?_)
    ((summable_pmf_toReal p).add (summable_pmf_toReal q))
  have hp : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
  have hq : 0 ≤ (q a).toReal := ENNReal.toReal_nonneg
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp, abs_of_nonneg hq])

/-- `statDist` is nonnegative. -/
theorem statDist_nonneg {α : Type*} (p q : PMF α) : 0 ≤ statDist p q :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)

/-- `statDist` is symmetric. -/
theorem statDist_comm {α : Type*} (p q : PMF α) : statDist p q = statDist q p := by
  simp only [statDist, abs_sub_comm]

/-- `statDist p p = 0`. -/
@[simp] theorem statDist_self {α : Type*} (p : PMF α) : statDist p p = 0 := by
  simp [statDist]

/-- Triangle inequality for `statDist`. -/
theorem statDist_triangle {α : Type*} (p r q : PMF α) :
    statDist p q ≤ statDist p r + statDist r q := by
  unfold statDist
  rw [← mul_add, ← Summable.tsum_add (summable_abs_sub_pmf p r) (summable_abs_sub_pmf r q)]
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun a => abs_sub_le _ _ _)
    (summable_abs_sub_pmf p q) ((summable_abs_sub_pmf p r).add (summable_abs_sub_pmf r q)))
    (by norm_num)

/-- `statDist` is at most `1`. -/
theorem statDist_le_one {α : Type*} (p q : PMF α) : statDist p q ≤ 1 := by
  unfold statDist
  have hle : ∑' a : α, |(p a).toReal - (q a).toReal| ≤
      ∑' a : α, ((p a).toReal + (q a).toReal) := by
    refine Summable.tsum_le_tsum (fun a => ?_) (summable_abs_sub_pmf p q)
      ((summable_pmf_toReal p).add (summable_pmf_toReal q))
    have hp : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
    have hq : 0 ≤ (q a).toReal := ENNReal.toReal_nonneg
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp, abs_of_nonneg hq])
  rw [Summable.tsum_add (summable_pmf_toReal p) (summable_pmf_toReal q),
    tsum_pmf_toReal, tsum_pmf_toReal] at hle
  linarith

/-- Helper: real probability of `true` under `p.map D`. -/
private theorem pmf_map_bool_toReal {α : Type*} (p : PMF α) (D : α → Bool) :
    ((p.map D) true).toReal = ∑' a : α, if D a then (p a).toReal else 0 := by
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun a => by
    split_ifs <;> [exact p.apply_ne_top a; exact ENNReal.zero_ne_top])]
  refine tsum_congr fun a => ?_
  by_cases h : D a = true
  · simp [h]
  · simp [h]

/-- Every Boolean distinguisher achieves advantage at most `statDist p q`. -/
theorem abs_sub_map_bool_le_statDist {α : Type*} (p q : PMF α) (D : α → Bool) :
    |((p.map D) true).toReal - ((q.map D) true).toReal| ≤ statDist p q := by
  have hp_ind : Summable (fun a => if D a then (p a).toReal else 0) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_pmf_toReal p)
  have hq_ind : Summable (fun a => if D a then (q a).toReal else 0) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_pmf_toReal q)
  have hp_comp : Summable (fun a => if !D a then (p a).toReal else 0) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_pmf_toReal p)
  have hq_comp : Summable (fun a => if !D a then (q a).toReal else 0) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_pmf_toReal q)
  have hdiff_t : ((p.map D) true).toReal - ((q.map D) true).toReal =
      ∑' a : α, if D a then (p a).toReal - (q a).toReal else 0 := by
    rw [pmf_map_bool_toReal, pmf_map_bool_toReal, ← Summable.tsum_sub hp_ind hq_ind]
    refine tsum_congr fun a => by cases D a <;> simp
  have hdiff_f : ((p.map D) true).toReal - ((q.map D) true).toReal =
      -(∑' a : α, if !D a then (p a).toReal - (q a).toReal else 0) := by
    have hsum0 : (∑' a : α, ((p a).toReal - (q a).toReal)) = 0 := by
      rw [Summable.tsum_sub (summable_pmf_toReal p) (summable_pmf_toReal q),
        tsum_pmf_toReal, tsum_pmf_toReal, sub_self]
    have hsplit : (∑' a : α, ((p a).toReal - (q a).toReal)) =
        (∑' a : α, if D a then (p a).toReal - (q a).toReal else 0) +
        (∑' a : α, if !D a then (p a).toReal - (q a).toReal else 0) := by
      have hs1 : Summable (fun a => if D a then (p a).toReal - (q a).toReal else 0) :=
        (hp_ind.sub hq_ind).congr fun a => by cases D a <;> simp
      have hs2 : Summable (fun a => if !D a then (p a).toReal - (q a).toReal else 0) :=
        (hp_comp.sub hq_comp).congr fun a => by cases D a <;> simp
      rw [← Summable.tsum_add hs1 hs2]
      refine tsum_congr fun a => by cases D a <;> simp
    linarith
  have habs_t : |((p.map D) true).toReal - ((q.map D) true).toReal| ≤
      ∑' a : α, if D a then |(p a).toReal - (q a).toReal| else 0 := by
    rw [hdiff_t]
    have hs : Summable (fun a => if D a then |(p a).toReal - (q a).toReal| else 0) :=
      Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
        (fun a => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (summable_abs_sub_pmf p q)
    have hs_n : Summable (fun a => ‖if D a then (p a).toReal - (q a).toReal else 0‖) :=
      hs.congr fun a => by cases D a <;> simp
    calc |∑' a, if D a then (p a).toReal - (q a).toReal else 0|
        ≤ ∑' a, |if D a then (p a).toReal - (q a).toReal else 0| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_n
      _ = ∑' a, if D a then |(p a).toReal - (q a).toReal| else 0 :=
          tsum_congr fun a => by cases D a <;> simp
  have habs_f : |((p.map D) true).toReal - ((q.map D) true).toReal| ≤
      ∑' a : α, if !D a then |(p a).toReal - (q a).toReal| else 0 := by
    rw [hdiff_f, abs_neg]
    have hs : Summable (fun a => if !D a then |(p a).toReal - (q a).toReal| else 0) :=
      Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
        (fun a => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (summable_abs_sub_pmf p q)
    have hs_n : Summable (fun a => ‖if !D a then (p a).toReal - (q a).toReal else 0‖) :=
      hs.congr fun a => by cases D a <;> simp
    calc |∑' a, if !D a then (p a).toReal - (q a).toReal else 0|
        ≤ ∑' a, |if !D a then (p a).toReal - (q a).toReal else 0| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_n
      _ = ∑' a, if !D a then |(p a).toReal - (q a).toReal| else 0 :=
          tsum_congr fun a => by cases D a <;> simp
  have htot : (∑' a : α, if D a then |(p a).toReal - (q a).toReal| else 0) +
      (∑' a : α, if !D a then |(p a).toReal - (q a).toReal| else 0) =
      ∑' a : α, |(p a).toReal - (q a).toReal| := by
    have hs1 : Summable (fun a => if D a then |(p a).toReal - (q a).toReal| else 0) :=
      Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
        (fun a => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (summable_abs_sub_pmf p q)
    have hs2 : Summable (fun a => if !D a then |(p a).toReal - (q a).toReal| else 0) :=
      Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
        (fun a => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (summable_abs_sub_pmf p q)
    rw [← Summable.tsum_add hs1 hs2]
    refine tsum_congr fun a => by cases D a <;> simp
  unfold statDist
  linarith

/-- The optimal unbounded distinguisher `D a := (q a < p a)` attains `statDist p q` exactly. -/
theorem exists_bool_distinguisher_eq_statDist {α : Type*} (p q : PMF α) :
    ∃ D : α → Bool, ((p.map D) true).toReal - ((q.map D) true).toReal = statDist p q := by
  classical
  let D : α → Bool := fun a => decide ((q a).toReal < (p a).toReal)
  refine ⟨D, ?_⟩
  have hp_ind : Summable (fun a => if D a then (p a).toReal else 0) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_pmf_toReal p)
  have hq_ind : Summable (fun a => if D a then (q a).toReal else 0) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_pmf_toReal q)
  have hdiff : ((p.map D) true).toReal - ((q.map D) true).toReal =
      ∑' a : α, if D a then (p a).toReal - (q a).toReal else 0 := by
    rw [pmf_map_bool_toReal, pmf_map_bool_toReal, ← Summable.tsum_sub hp_ind hq_ind]
    refine tsum_congr fun a => by cases D a <;> simp
  have hsum0 : ∑' a : α, ((p a).toReal - (q a).toReal) = 0 := by
    rw [Summable.tsum_sub (summable_pmf_toReal p) (summable_pmf_toReal q),
      tsum_pmf_toReal, tsum_pmf_toReal, sub_self]
  have h2 : ∑' a : α, |(p a).toReal - (q a).toReal| =
      2 * (∑' a : α, if D a then (p a).toReal - (q a).toReal else 0) := by
    have hpt (a : α) : |(p a).toReal - (q a).toReal| =
        2 * (if D a then (p a).toReal - (q a).toReal else 0) - ((p a).toReal - (q a).toReal) := by
      dsimp only [D]
      by_cases h : (q a).toReal < (p a).toReal
      · simp only [h, decide_true, ↓reduceIte, abs_of_pos (sub_pos.mpr h)]; ring
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_sub]
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
    have hs1 : Summable (fun a => 2 * (if D a then (p a).toReal - (q a).toReal else 0)) := by
      have hs : Summable (fun a => if D a then (p a).toReal - (q a).toReal else 0) :=
        (hp_ind.sub hq_ind).congr fun a => by cases D a <;> simp
      exact hs.mul_left 2
    have hs2 : Summable (fun a => (p a).toReal - (q a).toReal) :=
      (summable_pmf_toReal p).sub (summable_pmf_toReal q)
    simp_rw [hpt]
    rw [Summable.tsum_sub hs1 hs2, tsum_mul_left, hsum0, sub_zero]
  rw [hdiff, statDist, h2]
  ring

/-- Data-processing inequality for `statDist` under randomized kernels `PMF.bind`. -/
theorem statDist_bind_le {α β : Type*} (p q : PMF α) (K : α → PMF β) :
    statDist (p.bind K) (q.bind K) ≤ statDist p q := by
  obtain ⟨D, hD⟩ := exists_bool_distinguisher_eq_statDist (p.bind K) (q.bind K)
  rw [← hD]
  have h1 (μ : PMF α) :
      (((μ.bind K).map D) true).toReal = ∑' a : α, (μ a).toReal * ((K a).map D true).toReal := by
    rw [PMF.map_bind, PMF.bind_apply, ENNReal.tsum_toReal_eq (fun a =>
      ENNReal.mul_ne_top (μ.apply_ne_top a) (PMF.apply_ne_top _ _))]
    exact tsum_congr fun a => ENNReal.toReal_mul
  have hs (μ : PMF α) : Summable (fun a => (μ a).toReal * ((K a).map D true).toReal) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by
          rw [ENNReal.ofReal_one]; exact PMF.coe_le_one ((K a).map D) true)))
      (summable_pmf_toReal μ)
  rw [h1 p, h1 q, ← Summable.tsum_sub (hs p) (hs q)]
  have hsub : (∑' a : α, ((p a).toReal * ((K a).map D true).toReal -
      (q a).toReal * ((K a).map D true).toReal)) =
      ∑' a : α, ((p a).toReal - (q a).toReal) * ((K a).map D true).toReal :=
    tsum_congr fun a => by ring
  rw [hsub]
  have hsum0 : ∑' a : α, ((p a).toReal - (q a).toReal) * (1 / 2 : ℝ) = 0 := by
    rw [tsum_mul_right, Summable.tsum_sub (summable_pmf_toReal p) (summable_pmf_toReal q),
      tsum_pmf_toReal, tsum_pmf_toReal, sub_self, zero_mul]
  have hshift :
      (∑' a : α, ((p a).toReal - (q a).toReal) * ((K a).map D true).toReal) =
      ∑' a : α, ((p a).toReal - (q a).toReal) * (((K a).map D true).toReal - 1 / 2) := by
    have hsm : Summable (fun a => ((p a).toReal - (q a).toReal) * ((K a).map D true).toReal) := by
      simpa only [sub_mul] using (hs p).sub (hs q)
    have hsh : Summable (fun a => ((p a).toReal - (q a).toReal) * (1 / 2 : ℝ)) :=
      ((summable_pmf_toReal p).sub (summable_pmf_toReal q)).mul_right _
    rw [← sub_zero (∑' a, _), ← hsum0, ← Summable.tsum_sub hsm hsh]
    exact tsum_congr fun a => by ring
  rw [hshift]
  have hdom : Summable (fun a => (1 / 2 : ℝ) * |(p a).toReal - (q a).toReal|) :=
    (summable_abs_sub_pmf p q).mul_left _
  have hterm (a : α) :
      ((p a).toReal - (q a).toReal) * (((K a).map D true).toReal - 1 / 2) ≤
        (1 / 2 : ℝ) * |(p a).toReal - (q a).toReal| := by
    have h0 : 0 ≤ ((K a).map D true).toReal := ENNReal.toReal_nonneg
    have h1' : ((K a).map D true).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        rw [ENNReal.ofReal_one]; exact PMF.coe_le_one ((K a).map D) true)
    have hab : |((K a).map D true).toReal - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ((p a).toReal - (q a).toReal) * (((K a).map D true).toReal - 1 / 2)
        ≤ |((p a).toReal - (q a).toReal) * (((K a).map D true).toReal - 1 / 2)| := le_abs_self _
      _ = |(p a).toReal - (q a).toReal| * |((K a).map D true).toReal - 1 / 2| := abs_mul _ _
      _ ≤ |(p a).toReal - (q a).toReal| * (1 / 2) :=
          mul_le_mul_of_nonneg_left hab (abs_nonneg _)
      _ = (1 / 2 : ℝ) * |(p a).toReal - (q a).toReal| := mul_comm _ _
  have hs_lhs : Summable (fun a =>
      ((p a).toReal - (q a).toReal) * (((K a).map D true).toReal - 1 / 2)) := by
    have hsm : Summable (fun a => ((p a).toReal - (q a).toReal) * ((K a).map D true).toReal) := by
      simpa only [sub_mul] using (hs p).sub (hs q)
    have hsh : Summable (fun a => ((p a).toReal - (q a).toReal) * (1 / 2 : ℝ)) :=
      ((summable_pmf_toReal p).sub (summable_pmf_toReal q)).mul_right _
    simpa only [mul_sub] using hsm.sub hsh
  calc ∑' a, ((p a).toReal - (q a).toReal) * (((K a).map D true).toReal - 1 / 2)
      ≤ ∑' a, (1 / 2 : ℝ) * |(p a).toReal - (q a).toReal| :=
        Summable.tsum_le_tsum hterm hs_lhs hdom
    _ = statDist p q := by rw [tsum_mul_left]; rfl

/-- Data-processing inequality for `statDist` under deterministic maps `PMF.map`. -/
theorem statDist_map_le {α β : Type*} (p q : PMF α) (f : α → β) :
    statDist (p.map f) (q.map f) ≤ statDist p q := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact statDist_bind_le p q (PMF.pure ∘ f)

/-! ### Quantum Mixture Density Matrices and Spectral Projector Threshold Lemma -/

/-- Every entry of a density matrix has norm at most `1`. -/
theorem norm_density_entry_le_one {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (i j : ι) : ‖ρ i j‖ ≤ 1 := by
  classical
  have hdiag_nonneg (k : ι) : 0 ≤ (ρ k k).re := by
    have hv := hρ.posSemidef.dotProduct_mulVec_nonneg (Pi.single k 1)
    have hq : star (Pi.single k (1 : ℂ)) ⬝ᵥ (ρ *ᵥ Pi.single k 1) = ρ k k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hq] at hv
    exact (Complex.nonneg_iff.mp hv).1
  have hdiag_le_one (k : ι) : (ρ k k).re ≤ 1 := by
    have hsum : ∑ l : ι, (ρ l l).re = 1 := by
      rw [← Complex.re_sum]
      change ρ.trace.re = 1
      rw [hρ.trace_eq_one, Complex.one_re]
    rw [← hsum]
    exact Finset.single_le_sum (fun l _ => hdiag_nonneg l) (Finset.mem_univ k)
  by_cases hij : i = j
  · subst hij
    have him : (ρ i i).im = 0 := by
      have hv := hρ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1)
      have hq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (ρ *ᵥ Pi.single i 1) = ρ i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hq] at hv
      exact (Complex.nonneg_iff.mp hv).2.symm
    have hnorm : ‖ρ i i‖ = (ρ i i).re := by
      conv_lhs => rw [← Complex.re_add_im (ρ i i)]
      rw [him, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.norm_real, Real.norm_of_nonneg (hdiag_nonneg i)]
    rw [hnorm]
    exact hdiag_le_one i
  · by_cases h0 : ρ i j = 0
    · simp [h0]
    · set c : ℂ := ρ i j / (‖ρ i j‖ : ℂ)
      have hc_norm : ‖c‖ = 1 := by
        simp [c, Complex.norm_real, div_self (norm_ne_zero_iff.mpr h0)]
      have hcc : star c * c = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
        simp
      have hcr : star c * ρ i j = (‖ρ i j‖ : ℂ) := by
        simp only [c, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow, sq, mul_div_cancel_right₀]
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      let v : ι → ℂ := Pi.single i c - Pi.single j 1
      have hv := (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg v)).1
      have hji : ρ j i = star (ρ i j) := by
        have hh := congrFun (congrFun hρ.posSemidef.isHermitian.eq j) i
        simpa [Matrix.conjTranspose_apply] using hh.symm
      have hform : (star v ⬝ᵥ (ρ *ᵥ v)).re = (ρ i i).re + (ρ j j).re - 2 * ‖ρ i j‖ := by
        have hmul (a : ι) : (ρ *ᵥ v) a = ρ a i * c - ρ a j := by
          simp only [Matrix.mulVec, dotProduct, v, Pi.sub_apply, Pi.single_apply, mul_sub,
            Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, mul_one]
        have h1 : star v ⬝ᵥ (ρ *ᵥ v) =
            star c * c * ρ i i - star c * ρ i j - c * ρ j i + ρ j j := by
          simp only [dotProduct, hmul, v, Pi.star_apply, Pi.sub_apply, star_sub, Pi.single_apply,
            sub_mul, Finset.sum_sub_distrib, apply_ite star, star_zero, star_one, ite_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
          ring
        rw [h1, hcc, one_mul, hcr, hji]
        have hcr2 : c * star (ρ i j) = (‖ρ i j‖ : ℂ) := by
          have := congrArg star hcr
          simpa [Complex.star_def, mul_comm] using this
        rw [hcr2]
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
        ring
      rw [hform] at hv
      have hsum2 : (ρ i i).re + (ρ j j).re ≤ 1 := by
        have hsum : ∑ l : ι, (ρ l l).re = 1 := by
          rw [← Complex.re_sum]
          change ρ.trace.re = 1
          rw [hρ.trace_eq_one, Complex.one_re]
        rw [← hsum]
        have hpair : (ρ i i).re + (ρ j j).re = ∑ l ∈ ({i, j} : Finset ι), (ρ l l).re := by
          rw [Finset.sum_pair hij]
        rw [hpair]
        exact Finset.sum_le_univ_sum_of_nonneg hdiag_nonneg
      linarith

/-- Mixture density matrix `∑' ρ, μ(ρ) · ρ.density` of a distribution over `q`-qubit states. -/
noncomputable def QuantumState.mixDensity {q : ℕ} (μ : PMF (QuantumState q)) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  Matrix.of fun i j => ∑' ρ : QuantumState q, ((μ ρ).toReal : ℂ) * ρ.density i j

/-- Entrywise summability of `QuantumState.mixDensity`. -/
theorem summable_mixDensity_entry {q : ℕ} (μ : PMF (QuantumState q)) (i j : Fin q → Bool) :
    Summable (fun ρ : QuantumState q => ((μ ρ).toReal : ℂ) * ρ.density i j) := by
  refine Summable.of_norm_bounded (g := fun ρ => (μ ρ).toReal) (summable_pmf_toReal μ) fun ρ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg
    (norm_density_entry_le_one ρ.isDensityMatrix i j)

/-- Helper: finite sums of summable `ℂ`-valued functions are summable. -/
private theorem summable_finsetSum {α ι : Type*} {s : Finset ι} {f : ι → α → ℂ}
    (h : ∀ i ∈ s, Summable (f i)) : Summable (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    have h1 := h k (Finset.mem_insert_self k t)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun a => (Finset.sum_insert (f := fun i => f i a) hk).symm

/-- `QuantumState.mixDensity μ` is a valid density matrix. -/
theorem isDensityMatrix_mixDensity {q : ℕ} (μ : PMF (QuantumState q)) :
    IsDensityMatrix (QuantumState.mixDensity μ) := by
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, QuantumState.mixDensity, Matrix.of_apply,
        Complex.star_def, Complex.conj_tsum]
      refine tsum_congr fun ρ => ?_
      rw [map_mul, Complex.conj_ofReal]
      congr 1
      have hh := congrFun (congrFun ρ.isDensityMatrix.posSemidef.isHermitian.eq i) j
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using hh
    · intro x
      have hquad : star x ⬝ᵥ (QuantumState.mixDensity μ *ᵥ x) =
          ∑' ρ : QuantumState q, ((μ ρ).toReal : ℂ) * (star x ⬝ᵥ (ρ.density *ᵥ x)) := by
        have h1 (i : Fin q → Bool) :
            star (x i) * ∑ j, (∑' ρ, ((μ ρ).toReal : ℂ) * ρ.density i j) * x j =
            ∑' ρ, ((μ ρ).toReal : ℂ) * (star (x i) * ∑ j, ρ.density i j * x j) := by
          have h2 (j : Fin q → Bool) :
              (∑' ρ, ((μ ρ).toReal : ℂ) * ρ.density i j) * x j =
              ∑' ρ, ((μ ρ).toReal : ℂ) * (ρ.density i j * x j) := by
            rw [← tsum_mul_right]
            exact tsum_congr fun ρ => by ring
          have hsum_j :
              ∑ j, (∑' ρ, ((μ ρ).toReal : ℂ) * ρ.density i j) * x j =
              ∑ j, ∑' ρ, ((μ ρ).toReal : ℂ) * (ρ.density i j * x j) :=
            Finset.sum_congr rfl fun j _ => h2 j
          rw [hsum_j, ← Summable.tsum_finsetSum (fun j _ =>
            (summable_mixDensity_entry μ i j).mul_right (x j) |>.congr (fun ρ => by ring)),
            ← tsum_mul_left]
          refine tsum_congr fun ρ => ?_
          rw [← Finset.mul_sum]; ring
        have hsum_i :
            star x ⬝ᵥ (QuantumState.mixDensity μ *ᵥ x) =
            ∑ i, ∑' ρ, ((μ ρ).toReal : ℂ) * (star (x i) * ∑ j, ρ.density i j * x j) := by
          simp only [dotProduct, Matrix.mulVec, QuantumState.mixDensity, Matrix.of_apply]
          exact Finset.sum_congr rfl fun i _ => h1 i
        rw [hsum_i, ← Summable.tsum_finsetSum]
        · refine tsum_congr fun ρ => ?_
          rw [← Finset.mul_sum]
          rfl
        · intro i _
          have hsj : Summable (fun ρ : QuantumState q =>
              ∑ j, ((μ ρ).toReal : ℂ) * (ρ.density i j * x j)) :=
            summable_finsetSum fun j _ =>
              ((summable_mixDensity_entry μ i j).mul_right (x j)).congr (fun ρ => by ring)
          exact (hsj.mul_left (star (x i))).congr fun ρ => by
            rw [← Finset.mul_sum]; ring
      rw [hquad, Complex.nonneg_iff]
      have hterm_nn (ρ : QuantumState q) :
          0 ≤ (((μ ρ).toReal : ℂ) * (star x ⬝ᵥ (ρ.density *ᵥ x))).re ∧
          (((μ ρ).toReal : ℂ) * (star x ⬝ᵥ (ρ.density *ᵥ x))).im = 0 := by
        have hnn := Complex.nonneg_iff.mp (ρ.isDensityMatrix.posSemidef.dotProduct_mulVec_nonneg x)
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero]
        exact ⟨mul_nonneg ENNReal.toReal_nonneg hnn.1, by rw [← hnn.2, mul_zero]⟩
      have hsum_q : Summable (fun ρ : QuantumState q =>
          ((μ ρ).toReal : ℂ) * (star x ⬝ᵥ (ρ.density *ᵥ x))) := by
        have hs1 : ∀ i : Fin q → Bool, Summable (fun ρ : QuantumState q =>
            ((μ ρ).toReal : ℂ) * (star (x i) * ∑ j, ρ.density i j * x j)) := fun i => by
          have hsj : Summable (fun ρ : QuantumState q =>
              ∑ j, ((μ ρ).toReal : ℂ) * (ρ.density i j * x j)) :=
            summable_finsetSum fun j _ =>
              ((summable_mixDensity_entry μ i j).mul_right (x j)).congr (fun ρ => by ring)
          exact (hsj.mul_left (star (x i))).congr fun ρ => by
            rw [← Finset.mul_sum]; ring
        exact (summable_finsetSum fun i _ => hs1 i).congr fun ρ => by
          rw [← Finset.mul_sum]; rfl
      constructor
      · rw [Complex.re_tsum hsum_q]
        exact tsum_nonneg fun ρ => (hterm_nn ρ).1
      · rw [Complex.im_tsum hsum_q]
        symm
        exact (tsum_congr fun ρ => (hterm_nn ρ).2).trans tsum_zero
  · simp only [Matrix.trace, Matrix.diag_apply, QuantumState.mixDensity, Matrix.of_apply]
    rw [← Summable.tsum_finsetSum (fun i _ => summable_mixDensity_entry μ i i)]
    have htr (ρ : QuantumState q) :
        ∑ i : Fin q → Bool, ((μ ρ).toReal : ℂ) * ρ.density i i = ((μ ρ).toReal : ℂ) := by
      rw [← Finset.mul_sum]
      change ((μ ρ).toReal : ℂ) * ρ.density.trace = ((μ ρ).toReal : ℂ)
      rw [ρ.isDensityMatrix.trace_eq_one, mul_one]
    simp_rw [htr]
    rw [← Complex.ofReal_tsum, tsum_pmf_toReal, Complex.ofReal_one]

/-- Linearity of `Tr(E · mixDensity μ)` with respect to the mixture `μ`. -/
theorem trace_mul_mixDensity {q : ℕ} (μ : PMF (QuantumState q))
    (E : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    (E * QuantumState.mixDensity μ).trace =
      ∑' ρ : QuantumState q, ((μ ρ).toReal : ℂ) * (E * ρ.density).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, QuantumState.mixDensity,
    Matrix.of_apply]
  have h1 (i j : Fin q → Bool) :
      E i j * (∑' ρ, ((μ ρ).toReal : ℂ) * ρ.density j i) =
      ∑' ρ, ((μ ρ).toReal : ℂ) * (E i j * ρ.density j i) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ρ => by ring
  have hsum_ij (i j : Fin q → Bool) :
      Summable (fun ρ : QuantumState q => ((μ ρ).toReal : ℂ) * (E i j * ρ.density j i)) :=
    ((summable_mixDensity_entry μ j i).mul_left (E i j)).congr fun ρ => by ring
  have h2 (i : Fin q → Bool) :
      ∑ j, E i j * (∑' ρ, ((μ ρ).toReal : ℂ) * ρ.density j i) =
      ∑' ρ, ((μ ρ).toReal : ℂ) * ∑ j, E i j * ρ.density j i := by
    rw [Finset.sum_congr rfl fun j _ => h1 i j, ← Summable.tsum_finsetSum (fun j _ => hsum_ij i j)]
    exact tsum_congr fun ρ => by rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => h2 i,
    ← Summable.tsum_finsetSum (fun i _ =>
      (summable_finsetSum fun j _ => hsum_ij i j).congr fun ρ => by rw [← Finset.mul_sum])]
  exact tsum_congr fun ρ => by rw [← Finset.mul_sum]

/-- Spectral projector onto eigenvalues `≥ t` of a Hermitian matrix `H`. -/
noncomputable def spectralProjGe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) : Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
    (Matrix.diagonal fun i : ι => if t ≤ hH.eigenvalues i then (1 : ℂ) else 0)

/-- `spectralProjGe` is Hermitian. -/
theorem isHermitian_spectralProjGe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (spectralProjGe hH t).IsHermitian := by
  unfold spectralProjGe
  rw [Unitary.conjStarAlgAut_apply]
  change ((hH.eigenvectorUnitary : Matrix ι ι ℂ) * _ *
    ((hH.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ).IsHermitian
  have hdiag :
      (Matrix.diagonal fun i : ι => if t ≤ hH.eigenvalues i then (1 : ℂ) else 0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; funext i; by_cases hi : t ≤ hH.eigenvalues i <;> simp [hi]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hdiag.eq, Matrix.mul_assoc]

/-- `spectralProjGe` is idempotent (`P * P = P`). -/
theorem spectralProjGe_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    spectralProjGe hH t * spectralProjGe hH t = spectralProjGe hH t := by
  unfold spectralProjGe
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1; congr 1; funext i
  by_cases hi : t ≤ hH.eigenvalues i <;> simp [hi]

/-- `spectralProjGe` is positive semidefinite. -/
theorem posSemidef_spectralProjGe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (spectralProjGe hH t).PosSemidef := by
  have hsq : (spectralProjGe hH t)ᴴ * spectralProjGe hH t = spectralProjGe hH t := by
    rw [(isHermitian_spectralProjGe hH t).eq, spectralProjGe_mul_self]
  exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self _

/-- `1 - spectralProjGe` is positive semidefinite. -/
theorem posSemidef_one_sub_spectralProjGe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (1 - spectralProjGe hH t).PosSemidef := by
  have hsq : (1 - spectralProjGe hH t)ᴴ * (1 - spectralProjGe hH t) = 1 - spectralProjGe hH t := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (isHermitian_spectralProjGe hH t).eq,
      Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, spectralProjGe_mul_self]
    abel
  exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self _

/-- Helper: trace of product of two PSD matrices has nonnegative real part. -/
theorem re_trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  let S := CFC.sqrt B
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have htr : (A * B).trace = (Sᴴ * A * S).trace := by
    rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hS.isHermitian.eq]
  rw [htr]
  exact (Complex.nonneg_iff.mp (hA.conjTranspose_mul_mul_same S).trace_nonneg).1

/-- Cauchy–Schwarz inequality for `Re Tr(A * Bᴴ)` on finite complex matrices. -/
theorem re_trace_mul_conjTranspose_le_sqrt {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) :
    (A * Bᴴ).trace.re ≤
      Real.sqrt (A * Aᴴ).trace.re * Real.sqrt (B * Bᴴ).trace.re := by
  classical
  let a : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij => A ij.1 ij.2
  let b : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij => B ij.1 ij.2
  have hinner (X Y : Matrix ι ι ℂ) :
      inner ℂ (WithLp.toLp 2 fun ij : ι × ι => Y ij.1 ij.2)
        (WithLp.toLp 2 fun ij : ι × ι => X ij.1 ij.2) = (X * Yᴴ).trace := by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
  have hnorm (X : Matrix ι ι ℂ) :
      ‖(WithLp.toLp 2 fun ij : ι × ι => X ij.1 ij.2 : EuclideanSpace ℂ (ι × ι))‖ =
        Real.sqrt (X * Xᴴ).trace.re := by
    have h1 := @norm_sq_eq_re_inner ℂ (EuclideanSpace ℂ (ι × ι)) _ _ _
      (WithLp.toLp 2 fun ij : ι × ι => X ij.1 ij.2)
    rw [hinner X X] at h1
    rw [← Real.sqrt_sq (norm_nonneg _), h1]; rfl
  have hcs := re_inner_le_norm (𝕜 := ℂ) b a
  change (inner ℂ b a).re ≤ ‖b‖ * ‖a‖ at hcs
  rw [hinner A B, hnorm B, hnorm A, mul_comm] at hcs
  exact hcs

/-- Markov-type operator bound: for PSD `H` and threshold `t > 0`,
`Tr(P_t σ) ≤ t⁻¹ Tr(H σ)` for every density matrix `σ`. -/
theorem spectralProjGe_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H σ : Matrix ι ι ℂ} (hH : H.PosSemidef) (hσ : IsDensityMatrix σ) {t : ℝ} (ht : 0 < t) :
    (spectralProjGe hH.isHermitian t * σ).trace.re ≤ (1 / t) * (H * σ).trace.re := by
  have hsub_psd : (((1 / t : ℝ) : ℂ) • H - spectralProjGe hH.isHermitian t).PosSemidef := by
    let U := hH.isHermitian.eigenvectorUnitary
    have hdiag :
        (Matrix.diagonal fun i : ι =>
          (((1 / t) * hH.isHermitian.eigenvalues i -
            if t ≤ hH.isHermitian.eigenvalues i then 1 else 0 : ℝ) : ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [Complex.nonneg_iff]
      refine ⟨?_, (Complex.ofReal_im _).symm⟩
      rw [Complex.ofReal_re]
      have hev : 0 ≤ hH.isHermitian.eigenvalues i := hH.eigenvalues_nonneg i
      by_cases hle : t ≤ hH.isHermitian.eigenvalues i
      · simp only [hle, ↓reduceIte, sub_nonneg, one_div]
        rw [inv_mul_eq_div, one_le_div ht]
        exact hle
      · simp only [hle, ↓reduceIte, sub_zero]
        positivity
    have hconj :
        ((1 / t : ℝ) : ℂ) • H - spectralProjGe hH.isHermitian t =
          Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun i : ι =>
            (((1 / t) * hH.isHermitian.eigenvalues i -
              if t ≤ hH.isHermitian.eigenvalues i then 1 else 0 : ℝ) : ℂ)) := by
      unfold spectralProjGe
      conv_lhs => arg 1; arg 2; rw [hH.isHermitian.spectral_theorem]
      rw [← map_smul, ← map_sub]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, smul_eq_mul, Complex.ofReal_sub,
          Complex.ofReal_mul]
        by_cases hle : t ≤ hH.isHermitian.eigenvalues i <;> simp [hle]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hconj, Unitary.conjStarAlgAut_apply]
    change ((U : Matrix ι ι ℂ) * _ * ((U : Matrix ι ι ℂ))ᴴ).PosSemidef
    have hUeq : (U : Matrix ι ι ℂ) * (Matrix.diagonal fun i : ι =>
        (((1 / t) * hH.isHermitian.eigenvalues i -
          if t ≤ hH.isHermitian.eigenvalues i then 1 else 0 : ℝ) : ℂ)) *
        ((U : Matrix ι ι ℂ))ᴴ =
      (((U : Matrix ι ι ℂ))ᴴ)ᴴ * (Matrix.diagonal fun i : ι =>
        (((1 / t) * hH.isHermitian.eigenvalues i -
          if t ≤ hH.isHermitian.eigenvalues i then 1 else 0 : ℝ) : ℂ)) *
        ((U : Matrix ι ι ℂ))ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hUeq]
    exact hdiag.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)ᴴ
  have hnn := re_trace_mul_nonneg_of_posSemidef hsub_psd hσ.posSemidef
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
  linarith

/-- Spectral projector error bound: if `0 ≤ M ≤ 1`, `M ≤ H`, and `P = spectralProjGe H t`
(`t > 0`), then for any density matrix `τ`,
`Tr((1 - P) τ) ≤ √t + √(1 - Tr(M τ))`. -/
theorem one_sub_spectralProjGe_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H M τ : Matrix ι ι ℂ} (hH : H.PosSemidef) (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) (hMH : (H - M).PosSemidef) (hτ : IsDensityMatrix τ)
    {t : ℝ} (ht : 0 < t) :
    ((1 - spectralProjGe hH.isHermitian t) * τ).trace.re ≤
      Real.sqrt t + Real.sqrt (1 - (M * τ).trace.re) := by
  set P := spectralProjGe hH.isHermitian t
  set Q := 1 - P
  have hP_sq : P * P = P := spectralProjGe_mul_self _ _
  have hQ_herm : Qᴴ = Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (isHermitian_spectralProjGe _ _).eq]
  have hQ_sq : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hP_sq]; abel
  have hQ_psd : Q.PosSemidef := posSemidef_one_sub_spectralProjGe _ _
  have hQHQ : ((t : ℂ) • Q - Q * H * Q).PosSemidef := by
    let U := hH.isHermitian.eigenvectorUnitary
    have hU : Unitary.conjStarAlgAut ℂ _ U 1 = (1 : Matrix ι ι ℂ) := map_one _
    have hQ_eq : Q = Unitary.conjStarAlgAut ℂ _ U
        (Matrix.diagonal fun i : ι => if t ≤ hH.isHermitian.eigenvalues i then (0 : ℂ) else 1) := by
      dsimp only [Q, P, spectralProjGe]
      rw [← hU, ← map_sub]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij; by_cases hle : t ≤ hH.isHermitian.eigenvalues i <;> simp [hle]
      · simp [hij]
    have hdiag :
        (Matrix.diagonal fun i : ι =>
          if t ≤ hH.isHermitian.eigenvalues i then (0 : ℂ)
          else ((t - hH.isHermitian.eigenvalues i : ℝ) : ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      by_cases hle : t ≤ hH.isHermitian.eigenvalues i
      · simp [hle]
      · simp only [hle, ↓reduceIte, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im,
          and_true]
        linarith
    have hconj :
        (t : ℂ) • Q - Q * H * Q = Unitary.conjStarAlgAut ℂ _ U
          (Matrix.diagonal fun i : ι =>
            if t ≤ hH.isHermitian.eigenvalues i then (0 : ℂ)
            else ((t - hH.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
      rw [hQ_eq]
      conv_lhs => arg 2; arg 1; arg 2; rw [hH.isHermitian.spectral_theorem]
      rw [← map_smul, ← map_mul, ← map_mul, ← map_sub]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
          smul_eq_mul]
        by_cases hle : t ≤ hH.isHermitian.eigenvalues i
        · simp [hle]
        · simp [hle, Complex.ofReal_sub]
      · simp [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij]
    rw [hconj, Unitary.conjStarAlgAut_apply]
    change ((U : Matrix ι ι ℂ) * _ * ((U : Matrix ι ι ℂ))ᴴ).PosSemidef
    have hUeq : (U : Matrix ι ι ℂ) * (Matrix.diagonal fun i : ι =>
        if t ≤ hH.isHermitian.eigenvalues i then (0 : ℂ)
        else ((t - hH.isHermitian.eigenvalues i : ℝ) : ℂ)) * ((U : Matrix ι ι ℂ))ᴴ =
      (((U : Matrix ι ι ℂ))ᴴ)ᴴ * (Matrix.diagonal fun i : ι =>
        if t ≤ hH.isHermitian.eigenvalues i then (0 : ℂ)
        else ((t - hH.isHermitian.eigenvalues i : ℝ) : ℂ)) * ((U : Matrix ι ι ℂ))ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hUeq]
    exact hdiag.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)ᴴ
  have hQMQ_le_t : (Q * M * Q * τ).trace.re ≤ t := by
    have h1 : (Q * (H - M) * Q).PosSemidef := by
      have := hMH.conjTranspose_mul_mul_same Q
      rwa [hQ_herm] at this
    have h2 : ((t : ℂ) • (1 : Matrix ι ι ℂ) - (t : ℂ) • Q).PosSemidef := by
      have : (t : ℂ) • (1 : Matrix ι ι ℂ) - (t : ℂ) • Q = (t : ℂ) • P := by
        simp [Q, smul_sub]
      rw [this]
      exact (posSemidef_spectralProjGe _ _).smul (Complex.nonneg_iff.mpr ⟨ht.le, rfl⟩)
    have hsum : ((t : ℂ) • (1 : Matrix ι ι ℂ) - Q * M * Q).PosSemidef := by
      have heq : (t : ℂ) • (1 : Matrix ι ι ℂ) - Q * M * Q =
          ((t : ℂ) • (1 : Matrix ι ι ℂ) - (t : ℂ) • Q) +
          ((t : ℂ) • Q - Q * H * Q) + Q * (H - M) * Q := by
        rw [Matrix.mul_sub Q H M, Matrix.sub_mul (Q * H) (Q * M) Q,
          sub_add_sub_cancel, sub_add_sub_cancel]
      rw [heq]
      exact (h2.add hQHQ).add h1
    have hnn := re_trace_mul_nonneg_of_posSemidef hsum hτ.posSemidef
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hτ.trace_eq_one, Complex.sub_re, smul_eq_mul, mul_one, Complex.ofReal_re] at hnn
    linarith
  have hsplit : (Q * τ).trace.re = (Q * M * τ).trace.re + (Q * (1 - M) * τ).trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add]
    simp
  -- Bound both terms via `re_trace_mul_conjTranspose_le_sqrt`.
  let Rτ := CFC.sqrt τ
  let RM := CFC.sqrt M
  let R1M := CFC.sqrt (1 - M)
  have hRτ_h : Rτᴴ = Rτ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)).isHermitian.eq
  have hRM_h : RMᴴ = RM := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hR1M_h : R1Mᴴ = R1M :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - M))).isHermitian.eq
  have hRτ2 : Rτ * Rτ = τ := CFC.sqrt_mul_sqrt_self τ hτ.posSemidef.nonneg
  have hRM2 : RM * RM = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hR1M2 : R1M * R1M = 1 - M := CFC.sqrt_mul_sqrt_self (1 - M) hM1.nonneg
  have hterm1 : (Q * M * τ).trace.re ≤ Real.sqrt t := by
    let A := Rτ * Q * RM
    let B := Rτ * RM
    have hAB : (A * Bᴴ).trace = (Q * M * τ).trace := by
      dsimp only [A, B]
      rw [Matrix.conjTranspose_mul, hRM_h, hRτ_h, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc RM RM, hRM2, ← Matrix.mul_assoc Q M, Matrix.trace_mul_comm Rτ,
        Matrix.mul_assoc, hRτ2]
    have hAA : (A * Aᴴ).trace = (Q * M * Q * τ).trace := by
      dsimp only [A]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRM_h, hQ_herm, hRτ_h]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc RM RM, hRM2, Matrix.trace_mul_comm Rτ]
      simp only [Matrix.mul_assoc, hRτ2]
    have hBB : (B * Bᴴ).trace = (M * τ).trace := by
      dsimp only [B]
      rw [Matrix.conjTranspose_mul, hRM_h, hRτ_h, Matrix.mul_assoc, ← Matrix.mul_assoc RM RM, hRM2,
        Matrix.trace_mul_comm Rτ, Matrix.mul_assoc, hRτ2]
    have hM_le1 : (M * τ).trace.re ≤ 1 := by
      have hnn := re_trace_mul_nonneg_of_posSemidef hM1 hτ.posSemidef
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hτ.trace_eq_one, Complex.sub_re,
        Complex.one_re] at hnn
      linarith
    have hcs := re_trace_mul_conjTranspose_le_sqrt A B
    rw [hAB, hAA, hBB] at hcs
    calc (Q * M * τ).trace.re
        ≤ Real.sqrt (Q * M * Q * τ).trace.re * Real.sqrt (M * τ).trace.re := hcs
      _ ≤ Real.sqrt t * 1 := by
          refine mul_le_mul (Real.sqrt_le_sqrt hQMQ_le_t) (Real.sqrt_le_one.mpr hM_le1)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt t := mul_one _
  have hterm2 : (Q * (1 - M) * τ).trace.re ≤ Real.sqrt (1 - (M * τ).trace.re) := by
    let A := Rτ * Q * R1M
    let B := Rτ * R1M
    have hAB : (A * Bᴴ).trace = (Q * (1 - M) * τ).trace := by
      dsimp only [A, B]
      rw [Matrix.conjTranspose_mul, hR1M_h, hRτ_h, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc R1M R1M, hR1M2, ← Matrix.mul_assoc Q (1 - M), Matrix.trace_mul_comm Rτ,
        Matrix.mul_assoc, hRτ2]
    have hAA : (A * Aᴴ).trace = (Q * (1 - M) * Q * τ).trace := by
      dsimp only [A]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR1M_h, hQ_herm, hRτ_h]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R1M R1M, hR1M2, Matrix.trace_mul_comm Rτ]
      simp only [Matrix.mul_assoc, hRτ2]
    have hBB : (B * Bᴴ).trace.re = 1 - (M * τ).trace.re := by
      have h1 : (B * Bᴴ).trace = ((1 - M) * τ).trace := by
        dsimp only [B]
        rw [Matrix.conjTranspose_mul, hR1M_h, hRτ_h, Matrix.mul_assoc, ← Matrix.mul_assoc R1M R1M,
          hR1M2, Matrix.trace_mul_comm Rτ, Matrix.mul_assoc, hRτ2]
      rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hτ.trace_eq_one, Complex.sub_re,
        Complex.one_re]
    have hQ1MQ_le1 : (Q * (1 - M) * Q * τ).trace.re ≤ 1 := by
      have hsub1 : (1 - Q * (1 - M) * Q).PosSemidef := by
        have heq : 1 - Q * (1 - M) * Q = P + Q * M * Q := by
          have h1 : Q * (1 - M) * Q = Q - Q * M * Q := by
            rw [Matrix.mul_sub Q 1 M, mul_one, Matrix.sub_mul Q (Q * M) Q, hQ_sq]
          rw [h1, sub_eq_iff_eq_add, add_assoc, add_sub_cancel, add_comm]
          exact (sub_add_cancel (1 : Matrix ι ι ℂ) P).symm
        rw [heq]
        have hQMQ : (Q * M * Q).PosSemidef := by
          have := hM.conjTranspose_mul_mul_same Q
          rwa [hQ_herm] at this
        exact (posSemidef_spectralProjGe _ _).add hQMQ
      have hnn := re_trace_mul_nonneg_of_posSemidef hsub1 hτ.posSemidef
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hτ.trace_eq_one, Complex.sub_re,
        Complex.one_re] at hnn
      linarith
    have hcs := re_trace_mul_conjTranspose_le_sqrt A B
    rw [hAB, hAA, hBB] at hcs
    calc (Q * (1 - M) * τ).trace.re
        ≤ Real.sqrt (Q * (1 - M) * Q * τ).trace.re * Real.sqrt (1 - (M * τ).trace.re) := hcs
      _ ≤ 1 * Real.sqrt (1 - (M * τ).trace.re) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hQ1MQ_le1) (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 - (M * τ).trace.re) := one_mul _
  linarith

/-! ### Stateful Quantum Channels for Adaptive QPT Adversaries -/

/-- A uniform QPT quantum channel taking a classical string `x` and a `q`-qubit input state `ρ`,
and producing a classical bit-string output together with an `outWidth |x| q`-qubit quantum state.
Used to model stateful quantum adversaries in adaptive IND-CPA games. -/
structure QuantumChannelQPT where
  /-- Total register width as a function of `(|x|, q)`. -/
  width : ℕ → ℕ → ℕ
  /-- Output quantum register width (prefix wires retained after tracing out ancillas). -/
  outWidth : ℕ → ℕ → ℕ
  /-- Controller running on `(x, q)` initialized with `ρ ⊗ |0…0⟩`. -/
  program : List Bool × ℕ → WordOracleComp DeviceOp (List Bool)
  /-- Total width is computable in polynomial time. -/
  polyTime_width : ComputableInPolyTime (fun p : ℕ × ℕ => width p.1 p.2)
    (encPair encUnary encUnary) encUnary
  /-- Output width is computable in polynomial time. -/
  polyTime_outWidth : ComputableInPolyTime (fun p : ℕ × ℕ => outWidth p.1 p.2)
    (encPair encUnary encUnary) encUnary
  /-- Input register fits inside total register. -/
  inWidth_le : ∀ n q, q ≤ width n q
  /-- Output register fits inside total register. -/
  outWidth_le : ∀ n q, outWidth n q ≤ width n q
  /-- Controller is strict oracle polynomial-time. -/
  oraclePPT : IsOraclePPTOn (encPair encBits encUnary) encBits program

/-- Output distribution of a `QuantumChannelQPT` on classical input `x` and `q`-qubit state `ρ`. -/
noncomputable def QuantumChannelQPT.eval (Q : QuantumChannelQPT) (x : List Bool) {q : ℕ}
    (ρ : QuantumState q) : PMF (List Bool × QuantumState (Q.outWidth x.length q)) :=
  (ProbOracleComp.runWith (qHandler (Q.width x.length q)) (Q.program (x, q))
    (ρ.toDevice (Q.inWidth_le x.length q))).map
    (fun p => (p.1, (deviceToQuantumState p.2).traceSuffix (Q.outWidth_le x.length q)))

/-- Semantic unfolding of `QuantumChannelQPT.eval`. -/
theorem QuantumChannelQPT.eval_eq (Q : QuantumChannelQPT) (x : List Bool) {q : ℕ}
    (ρ : QuantumState q) :
    Q.eval x ρ = (ProbOracleComp.runWith (qHandler (Q.width x.length q)) (Q.program (x, q))
      (ρ.toDevice (Q.inWidth_le x.length q))).map
      (fun p => (p.1, (deviceToQuantumState p.2).traceSuffix (Q.outWidth_le x.length q))) := by
  rfl

/-- Iterated Kleisli composition of a Markov kernel `f : α → PMF α` for `k` steps. -/
@[expose] noncomputable def bindIterate {α : Type*} (k : ℕ) (f : α → PMF α) (a : α) : PMF α :=
  match k with
  | 0 => PMF.pure a
  | k + 1 => (bindIterate k f a).bind f

@[simp] theorem bindIterate_zero {α : Type*} (f : α → PMF α) (a : α) :
    bindIterate 0 f a = PMF.pure a := rfl

@[simp] theorem bindIterate_succ {α : Type*} (k : ℕ) (f : α → PMF α) (a : α) :
    bindIterate (k + 1) f a = (bindIterate k f a).bind f := rfl

/-! ### One-Way Functions, PRGs, EFID, QEFID, and EFI Pairs -/

/-- **Quantumly-Secure One-Way Function (OWF)** (`def:OWFs`): a classical deterministic
polynomial-time function `f : {0,1}* → {0,1}*` that no uniform QPT adversary can invert with
non-negligible probability on uniform `λ`-bit inputs. -/
structure QuantumOWF where
  /-- The deterministic function `f : {0,1}* → {0,1}*`. -/
  f : List Bool → List Bool
  /-- `f` is computable in deterministic polynomial time. -/
  polyTime_f : ComputableInPolyTime f encBits encBits
  /-- No uniform QPT adversary inverts `f` with non-negligible probability. -/
  oneWay : ∀ A : ClassicalQPT,
    Negligible fun lam =>
      (((BitString.uniformList lam).bind fun x =>
        (A.eval (encPair encUnary encBits (lam, f x))).map fun x' =>
          decide (f x' = f x)) true).toNNReal

/-- **Quantumly-Secure Pseudorandom Generator (PRG)**: a deterministic polynomial-time expanding
function `G : {0,1}^λ → {0,1}^{outLen λ}` whose output on uniform seeds is indistinguishable from
uniform against all uniform QPT adversaries. -/
structure QuantumPRG (outLen : ℕ → ℕ) where
  /-- The deterministic generator `G`. -/
  G : List Bool → List Bool
  /-- `G` is computable in deterministic polynomial time. -/
  polyTime_G : ComputableInPolyTime G encBits encBits
  /-- `G` maps `λ`-bit seeds to `outLen λ`-bit outputs. -/
  length_G : ∀ s : List Bool, (G s).length = outLen s.length
  /-- Strict length expansion `λ < outLen λ`. -/
  stretch : ∀ lam, lam < outLen lam
  /-- Pseudorandomness against all uniform QPT distinguishers. -/
  indistinguishable : ∀ A : ClassicalQPT,
    Negligible fun lam =>
      Real.toNNReal
        |(((BitString.uniformList lam).bind fun s =>
            A.evalBit (encPair encUnary encBits (lam, G s))) true).toReal -
         (((BitString.uniformList (outLen lam)).bind fun y =>
            A.evalBit (encPair encUnary encBits (lam, y))) true).toReal|

/-- **EFID Pair** (`Gol90`, `lem:EFID_OWF`): a pair of classical PPT-samplable distributions over
bit strings that are statistically far (`≥ 1 / poly(λ)`) yet computationally indistinguishable
against all uniform QPT adversaries. -/
structure EFIDPair where
  /-- First classical PPT distribution `D₀(1^λ)`. -/
  d₀ : ℕ → ProbComp (List Bool)
  /-- Second classical PPT distribution `D₁(1^λ)`. -/
  d₁ : ℕ → ProbComp (List Bool)
  /-- `d₀` is classical strict PPT. -/
  ppt_d₀ : IsPPTOn encUnary encBits d₀
  /-- `d₁` is classical strict PPT. -/
  ppt_d₁ : IsPPTOn encUnary encBits d₁
  /-- `D₀(1^λ)` and `D₁(1^λ)` are statistically far (`≥ 1 / poly(λ)` eventually). -/
  statFar : ∃ p : Polynomial ℕ, ∃ N : ℕ, ∀ lam ≥ N,
    1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
      statDist (ProbComp.eval (d₀ lam)) (ProbComp.eval (d₁ lam))
  /-- `D₀(1^λ)` and `D₁(1^λ)` are computationally indistinguishable against QPT adversaries. -/
  compInd : ∀ A : ClassicalQPT,
    Negligible fun lam =>
      Real.toNNReal
        |(((ProbComp.eval (d₀ lam)).bind fun x =>
            A.evalBit (encPair encUnary encBits (lam, x))) true).toReal -
         (((ProbComp.eval (d₁ lam)).bind fun x =>
            A.evalBit (encPair encUnary encBits (lam, x))) true).toReal|

/-- **QEFID Pair** (`C:ChuGolGra24`): a pair of QPT-samplable classical distributions that are
statistically far yet computationally indistinguishable against all uniform QPT adversaries. -/
structure QEFIDPair where
  /-- First QPT classical-output sampler `D₀(1^λ)`. -/
  d₀ : ClassicalQPT
  /-- Second QPT classical-output sampler `D₁(1^λ)`. -/
  d₁ : ClassicalQPT
  /-- Statistical distance is at least inverse-polynomial eventually. -/
  statFar : ∃ p : Polynomial ℕ, ∃ N : ℕ, ∀ lam ≥ N,
    1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
      statDist (d₀.eval (encUnary lam)) (d₁.eval (encUnary lam))
  /-- Computational indistinguishability against all uniform QPT adversaries. -/
  compInd : ∀ A : ClassicalQPT,
    Negligible fun lam =>
      Real.toNNReal
        |(((d₀.eval (encUnary lam)).bind fun x =>
            A.evalBit (encPair encUnary encBits (lam, x))) true).toReal -
         (((d₁.eval (encUnary lam)).bind fun x =>
            A.evalBit (encPair encUnary encBits (lam, x))) true).toReal|

/-- **EFI Pair** (`ITCS:BCQ23`): an efficiently samplable pair of quantum mixed-state ensembles
whose trace distance is at least inverse-polynomial, yet no uniform QPT algorithm distinguishes
them with non-negligible advantage. -/
structure EFIPair where
  /-- Common output qubit register width `w(λ)`. -/
  outWidth : ℕ → ℕ
  /-- `outWidth` is computable in polynomial time. -/
  polyTime_outWidth : ComputableInPolyTime outWidth encUnary encUnary
  /-- First QPT quantum-state sampler `G₀(1^λ)`. -/
  g₀ : QuantumOutputQPT
  /-- Second QPT quantum-state sampler `G₁(1^λ)`. -/
  g₁ : QuantumOutputQPT
  /-- Output width of `g₀` on `1^λ` equals `outWidth λ`. -/
  outWidth_g₀ : ∀ lam, g₀.outWidth (encUnary lam).length = outWidth lam
  /-- Output width of `g₁` on `1^λ` equals `outWidth λ`. -/
  outWidth_g₁ : ∀ lam, g₁.outWidth (encUnary lam).length = outWidth lam
  /-- Trace distance between the mixed states is at least inverse-polynomial eventually. -/
  statFar : ∃ p : Polynomial ℕ, ∃ N : ℕ, ∀ lam ≥ N,
    1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
      traceDistance
        (QuantumState.mixDensity ((g₀.eval (encUnary lam)).map
          (QuantumState.cast (outWidth_g₀ lam))))
        (QuantumState.mixDensity ((g₁.eval (encUnary lam)).map
          (QuantumState.cast (outWidth_g₁ lam))))
  /-- Computational indistinguishability against all uniform `QuantumInputQPT` adversaries. -/
  compInd : ∀ A : QuantumInputQPT,
    Negligible fun lam =>
      Real.toNNReal
        |(((g₀.eval (encUnary lam)).bind fun ρ =>
            A.evalBit (encUnary lam) ρ) true).toReal -
         (((g₁.eval (encUnary lam)).bind fun ρ =>
            A.evalBit (encUnary lam) ρ) true).toReal|

/-! ### Symmetric-Key and Public-Key Encryption (`QSKE`, `QCCCSKE`, `QCCCPKE`, `ClassicalPKE`) -/

/-- Adaptive quantum-stateful IND-CPA adversary for `QSKE` (`def:QSKE`): makes `q₁(λ)` adaptive
pre-challenge encryption queries, selects equal-length challenge messages `(msg₀, msg₁)`, makes
`q₂(λ)` adaptive post-challenge encryption queries, and outputs a guess bit `b'`. -/
structure QSKEIndCpaAdversary where
  /-- Number of adaptive encryption queries before the challenge. -/
  q₁ : ℕ → ℕ
  /-- Number of adaptive encryption queries after the challenge. -/
  q₂ : ℕ → ℕ
  /-- Pre-challenge query bound is computable in polynomial time. -/
  polyTime_q₁ : ComputableInPolyTime q₁ encUnary encUnary
  /-- Post-challenge query bound is computable in polynomial time. -/
  polyTime_q₂ : ComputableInPolyTime q₂ encUnary encUnary
  /-- Stateful query channel outputting `encPair encBits encBits (msg, cls')` and quantum state. -/
  queryStep : QuantumChannelQPT
  /-- Challenge channel outputting `encPair encBits (encPair encBits encBits) (m₀, (m₁, cls'))`
  and quantum state. -/
  chooseChallenge : QuantumChannelQPT
  /-- Final distinguishing measurement outputting the guess bit `b'`. -/
  finish : QuantumInputQPT

/-- Pre-challenge `(cls, q)` states reachable in `t` adaptive oracle steps of `queryStep`
starting from `(encUnary lam, 0)` when every oracle ciphertext has classical length `≤ Lc`
(when `isCls = true`) or quantum width `≤ Wq` (when `isCls = false`). -/
inductive IndCpaReachPre (isCls : Bool) (queryStep : QuantumChannelQPT)
    (lam Lc Wq : ℕ) : ℕ → List Bool → ℕ → Prop
  | zero : IndCpaReachPre isCls queryStep lam Lc Wq 0 (encUnary lam) 0
  | step {t cls q out} {ρ : QuantumState q}
      {ρ' : QuantumState (queryStep.outWidth cls.length q)}
      (hprev : IndCpaReachPre isCls queryStep lam Lc Wq t cls q)
      (hstep : (out, ρ') ∈ (queryStep.eval cls ρ).support)
      (ct : List Bool) (wct : ℕ)
      (hct : if isCls then ct.length ≤ Lc else wct ≤ Wq) :
      IndCpaReachPre isCls queryStep lam Lc Wq (t + 1)
        (if isCls then encPair encBits encBits (ct, dropFrame out) else dropFrame out)
        (if isCls then queryStep.outWidth cls.length q
          else queryStep.outWidth cls.length q + wct)

/-- Post-challenge `(cls, q)` states reachable in `t` adaptive oracle steps after
`chooseChallenge` when every oracle ciphertext has classical length `≤ Lc` (when `isCls = true`)
or quantum width `≤ Wq` (when `isCls = false`). -/
inductive IndCpaReachPost (isCls : Bool) (q₁ : ℕ → ℕ)
    (queryStep chooseChallenge : QuantumChannelQPT)
    (lam Lc Wq : ℕ) : ℕ → List Bool → ℕ → Prop
  | challenge {cls q chOut} {ρ : QuantumState q}
      {ρc : QuantumState (chooseChallenge.outWidth cls.length q)}
      (hpre : IndCpaReachPre isCls queryStep lam Lc Wq (q₁ lam) cls q)
      (hch : (chOut, ρc) ∈ (chooseChallenge.eval cls ρ).support)
      (heq : (unframe chOut).length = (unframe (dropFrame chOut)).length)
      (ct : List Bool) (wct : ℕ)
      (hct : if isCls then ct.length ≤ Lc else wct ≤ Wq) :
      IndCpaReachPost isCls q₁ queryStep chooseChallenge lam Lc Wq 0
        (if isCls then encPair encBits encBits (ct, dropFrame (dropFrame chOut))
          else dropFrame (dropFrame chOut))
        (if isCls then chooseChallenge.outWidth cls.length q
          else chooseChallenge.outWidth cls.length q + wct)
  | step {t cls q out} {ρ : QuantumState q}
      {ρ' : QuantumState (queryStep.outWidth cls.length q)}
      (hprev : IndCpaReachPost isCls q₁ queryStep chooseChallenge lam Lc Wq t cls q)
      (hstep : (out, ρ') ∈ (queryStep.eval cls ρ).support)
      (ct : List Bool) (wct : ℕ)
      (hct : if isCls then ct.length ≤ Lc else wct ≤ Wq) :
      IndCpaReachPost isCls q₁ queryStep chooseChallenge lam Lc Wq (t + 1)
        (if isCls then encPair encBits encBits (ct, dropFrame out) else dropFrame out)
        (if isCls then queryStep.outWidth cls.length q
          else queryStep.outWidth cls.length q + wct)

/-- Total polynomial resource bound for an adaptive `QSKEIndCpaAdversary` (`def:QSKE`,
`def:QCCC_SKE`): along any `q₁(λ) + 1 + q₂(λ)`-step execution where oracle ciphertexts have
classical length `≤ Lc` (`isCls = true`) or quantum width `≤ Wq` (`isCls = false`), every queried
and challenge message has length `≤ pMsg.eval lam`, and every intermediate classical state and
quantum register width is bounded by `pCls.eval (lam + Lc + Wq)` and
`pQ.eval (lam + Lc + Wq)`. -/
@[expose] def QSKEIndCpaAdversary.HasPolyResource (A : QSKEIndCpaAdversary) (isCls : Bool) :
    Prop :=
  ∃ (pMsg pCls pQ : Polynomial ℕ), ∀ (lam Lc Wq : ℕ),
    (∀ t ≤ A.q₁ lam, ∀ cls q,
      IndCpaReachPre isCls A.queryStep lam Lc Wq t cls q →
        cls.length ≤ pCls.eval (lam + Lc + Wq) ∧ q ≤ pQ.eval (lam + Lc + Wq) ∧
        (t < A.q₁ lam → ∀ (ρ : QuantumState q) out ρ',
          (out, ρ') ∈ (A.queryStep.eval cls ρ).support →
            (unframe out).length ≤ pMsg.eval lam)) ∧
    (∀ cls q, IndCpaReachPre isCls A.queryStep lam Lc Wq (A.q₁ lam) cls q →
      ∀ (ρ : QuantumState q) chOut ρc,
        (chOut, ρc) ∈ (A.chooseChallenge.eval cls ρ).support →
        (unframe chOut).length = (unframe (dropFrame chOut)).length →
        (unframe chOut).length ≤ pMsg.eval lam) ∧
    (∀ t ≤ A.q₂ lam, ∀ cls q,
      IndCpaReachPost isCls A.q₁ A.queryStep A.chooseChallenge lam Lc Wq t cls q →
        cls.length ≤ pCls.eval (lam + Lc + Wq) ∧ q ≤ pQ.eval (lam + Lc + Wq) ∧
        (t < A.q₂ lam → ∀ (ρ : QuantumState q) out ρ',
          (out, ρ') ∈ (A.queryStep.eval cls ρ).support →
            (unframe out).length ≤ pMsg.eval lam))

/-- **Quantum Symmetric Key Encryption (QSKE)** (`def:QSKE`, `TQC:MorYam24`) syntax. -/
structure QSKEScheme where
  /-- Key generation `Gen(1^λ) → sk`. -/
  gen : ClassicalQPT
  /-- Encryption `Enc(sk, msg) → ct` producing a quantum ciphertext state. -/
  enc : QuantumOutputQPT
  /-- Decryption `Dec(sk, ct) → msg'`. -/
  dec : QuantumInputQPT

/-- One adaptive encryption-oracle step of the `QSKE` IND-CPA game. -/
@[expose] noncomputable def QSKEScheme.oracleStep (S : QSKEScheme) (step : QuantumChannelQPT)
    (sk : List Bool) (st : List Bool × (q : ℕ) × QuantumState q) :
    PMF (List Bool × (q : ℕ) × QuantumState q) :=
  (step.eval st.1 st.2.2).bind fun ⟨out, ρ'⟩ =>
    let msg := unframe out
    let cls' := dropFrame out
    (S.enc.eval (encPair encBits encBits (sk, msg))).map fun ct =>
      (cls', ⟨_, ρ'.tensor ct⟩)

/-- Step expansion of `QSKEScheme.oracleStep`. -/
theorem QSKEScheme.oracleStep_eq (S : QSKEScheme) (step : QuantumChannelQPT)
    (sk : List Bool) (st : List Bool × (q : ℕ) × QuantumState q) :
    S.oracleStep step sk st =
      (step.eval st.1 st.2.2).bind fun ⟨out, ρ'⟩ =>
        (S.enc.eval (encPair encBits encBits (sk, unframe out))).map fun ct =>
          (dropFrame out, ⟨_, ρ'.tensor ct⟩) := rfl

/-- Full adaptive quantum-stateful IND-CPA game (`def:QSKE` steps 1–6) for `QSKEScheme`.
Returns `false` if the adversary submits challenge messages of unequal length. -/
@[expose] noncomputable def QSKEScheme.indCpaGame (S : QSKEScheme) (A : QSKEIndCpaAdversary)
    (lam : ℕ) (b : Bool) : PMF Bool :=
  (S.gen.eval (encUnary lam)).bind fun sk =>
    (bindIterate (A.q₁ lam) (S.oracleStep A.queryStep sk)
      (encUnary lam, ⟨0, QuantumState.zero 0⟩)).bind fun st1 =>
      (A.chooseChallenge.eval st1.1 st1.2.2).bind fun ⟨chOut, ρc⟩ =>
        let m₀ := unframe chOut
        let rest := dropFrame chOut
        let m₁ := unframe rest
        let cls' := dropFrame rest
        if m₀.length = m₁.length then
          (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
            (bindIterate (A.q₂ lam) (S.oracleStep A.queryStep sk)
              (cls', ⟨_, ρc.tensor ctStar⟩)).bind fun st2 =>
              A.finish.evalBit st2.1 st2.2.2
        else
          PMF.pure false

/-- Game expansion of `QSKEScheme.indCpaGame`. -/
theorem QSKEScheme.indCpaGame_eq (S : QSKEScheme) (A : QSKEIndCpaAdversary)
    (lam : ℕ) (b : Bool) :
    S.indCpaGame A lam b =
      (S.gen.eval (encUnary lam)).bind fun sk =>
        (bindIterate (A.q₁ lam) (S.oracleStep A.queryStep sk)
          (encUnary lam, ⟨0, QuantumState.zero 0⟩)).bind fun st1 =>
          (A.chooseChallenge.eval st1.1 st1.2.2).bind fun ⟨chOut, ρc⟩ =>
            let m₀ := unframe chOut; let rest := dropFrame chOut
            let m₁ := unframe rest; let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                (bindIterate (A.q₂ lam) (S.oracleStep A.queryStep sk)
                  (cls', ⟨_, ρc.tensor ctStar⟩)).bind fun st2 => A.finish.evalBit st2.1 st2.2.2
            else PMF.pure false := rfl

/-- Correctness of a `QSKEScheme` (`def:QSKE`). -/
@[expose] def QSKEScheme.IsCorrect (S : QSKEScheme) : Prop :=
  ∀ msg : ℕ → List Bool, PolynomiallyBounded (fun lam => (msg lam).length) →
    Negligible fun lam =>
      (((S.gen.eval (encUnary lam)).bind fun sk =>
        (S.enc.eval (encPair encBits encBits (sk, msg lam))).bind fun ct =>
          (S.dec.eval sk ct).map fun msg' => decide (msg' ≠ msg lam)) true).toNNReal

/-- Adaptive IND-CPA security of a `QSKEScheme` (`def:QSKE`). -/
@[expose] def QSKEScheme.IsIndCpaSecure (S : QSKEScheme) : Prop :=
  ∀ A : QSKEIndCpaAdversary, A.HasPolyResource false →
    Negligible fun lam =>
      Real.toNNReal
        |(S.indCpaGame A lam true true).toReal - (S.indCpaGame A lam false true).toReal|

/-- A correct, IND-CPA secure **QSKE** scheme (`def:QSKE`). -/
structure QSKE extends QSKEScheme where
  /-- Correctness for all polynomial-length message families. -/
  correct : toQSKEScheme.IsCorrect
  /-- IND-CPA security against all adaptive quantum-stateful QPT adversaries. -/
  indCpa : toQSKEScheme.IsIndCpaSecure

/-- **QCCC Symmetric Key Encryption (QCCC SKE)** (`def:QCCC_SKE`, `STOC:KhuTom24`) syntax, where
all local computations are QPT and ciphertexts are classical bit strings. -/
structure QCCCSKEScheme where
  /-- Key generation `Gen(1^λ) → sk`. -/
  gen : ClassicalQPT
  /-- Encryption `Enc(sk, msg) → ct` producing a classical ciphertext. -/
  enc : ClassicalQPT
  /-- Decryption `Dec(sk, ct) → msg'`. -/
  dec : ClassicalQPT

/-- One adaptive encryption-oracle step of the `QCCC SKE` IND-CPA game: the adversary keeps a
quantum workspace while exchanging classical queries and ciphertexts. -/
@[expose] noncomputable def QCCCSKEScheme.oracleStep (S : QCCCSKEScheme)
    (step : QuantumChannelQPT) (sk : List Bool) (st : List Bool × (q : ℕ) × QuantumState q) :
    PMF (List Bool × (q : ℕ) × QuantumState q) :=
  (step.eval st.1 st.2.2).bind fun ⟨out, ρ'⟩ =>
    let msg := unframe out
    let cls' := dropFrame out
    (S.enc.eval (encPair encBits encBits (sk, msg))).map fun ct =>
      (encPair encBits encBits (ct, cls'), ⟨_, ρ'⟩)

/-- Step expansion of `QCCCSKEScheme.oracleStep`. -/
theorem QCCCSKEScheme.oracleStep_eq (S : QCCCSKEScheme) (step : QuantumChannelQPT)
    (sk : List Bool) (st : List Bool × (q : ℕ) × QuantumState q) :
    S.oracleStep step sk st =
      (step.eval st.1 st.2.2).bind fun ⟨out, ρ'⟩ =>
        (S.enc.eval (encPair encBits encBits (sk, unframe out))).map fun ct =>
          (encPair encBits encBits (ct, dropFrame out), ⟨_, ρ'⟩) := rfl

/-- Full adaptive IND-CPA game (`def:QCCC_SKE`) for `QCCCSKEScheme`. -/
@[expose] noncomputable def QCCCSKEScheme.indCpaGame (S : QCCCSKEScheme) (A : QSKEIndCpaAdversary)
    (lam : ℕ) (b : Bool) : PMF Bool :=
  (S.gen.eval (encUnary lam)).bind fun sk =>
    (bindIterate (A.q₁ lam) (S.oracleStep A.queryStep sk)
      (encUnary lam, ⟨0, QuantumState.zero 0⟩)).bind fun st1 =>
      (A.chooseChallenge.eval st1.1 st1.2.2).bind fun ⟨chOut, ρc⟩ =>
        let m₀ := unframe chOut
        let rest := dropFrame chOut
        let m₁ := unframe rest
        let cls' := dropFrame rest
        if m₀.length = m₁.length then
          (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
            (bindIterate (A.q₂ lam) (S.oracleStep A.queryStep sk)
              (encPair encBits encBits (ctStar, cls'), ⟨_, ρc⟩)).bind fun st2 =>
              A.finish.evalBit st2.1 st2.2.2
        else
          PMF.pure false

/-- Game expansion of `QCCCSKEScheme.indCpaGame`. -/
theorem QCCCSKEScheme.indCpaGame_eq (S : QCCCSKEScheme) (A : QSKEIndCpaAdversary)
    (lam : ℕ) (b : Bool) :
    S.indCpaGame A lam b =
      (S.gen.eval (encUnary lam)).bind fun sk =>
        (bindIterate (A.q₁ lam) (S.oracleStep A.queryStep sk)
          (encUnary lam, ⟨0, QuantumState.zero 0⟩)).bind fun st1 =>
          (A.chooseChallenge.eval st1.1 st1.2.2).bind fun ⟨chOut, ρc⟩ =>
            let m₀ := unframe chOut; let rest := dropFrame chOut
            let m₁ := unframe rest; let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (S.enc.eval (encPair encBits encBits (sk, if b then m₁ else m₀))).bind fun ctStar =>
                (bindIterate (A.q₂ lam) (S.oracleStep A.queryStep sk)
                  (encPair encBits encBits (ctStar, cls'), ⟨_, ρc⟩)).bind fun st2 =>
                  A.finish.evalBit st2.1 st2.2.2
            else PMF.pure false := rfl

/-- Correctness of a `QCCCSKEScheme` (`def:QCCC_SKE`). -/
@[expose] def QCCCSKEScheme.IsCorrect (S : QCCCSKEScheme) : Prop :=
  ∀ msg : ℕ → List Bool, PolynomiallyBounded (fun lam => (msg lam).length) →
    Negligible fun lam =>
      (((S.gen.eval (encUnary lam)).bind fun sk =>
        (S.enc.eval (encPair encBits encBits (sk, msg lam))).bind fun ct =>
          (S.dec.eval (encPair encBits encBits (sk, ct))).map fun msg' =>
            decide (msg' ≠ msg lam)) true).toNNReal

/-- Adaptive IND-CPA security of a `QCCCSKEScheme` (`def:QCCC_SKE`). -/
@[expose] def QCCCSKEScheme.IsIndCpaSecure (S : QCCCSKEScheme) : Prop :=
  ∀ A : QSKEIndCpaAdversary, A.HasPolyResource true →
    Negligible fun lam =>
      Real.toNNReal
        |(S.indCpaGame A lam true true).toReal - (S.indCpaGame A lam false true).toReal|

/-- A correct, IND-CPA secure **QCCC SKE** scheme (`def:QCCC_SKE`). -/
structure QCCCSKE extends QCCCSKEScheme where
  /-- Correctness for all polynomial-length message families. -/
  correct : toQCCCSKEScheme.IsCorrect
  /-- IND-CPA security against all adaptive quantum-stateful QPT adversaries. -/
  indCpa : toQCCCSKEScheme.IsIndCpaSecure

/-- Two-stage quantum-stateful IND-CPA adversary for public-key encryption (`def:QCCC_PKE`,
`lem:PKE`): given `(1^λ, pk)` chooses equal-length `(m₀, m₁)` together with a classical/quantum
state `(cls', ρ')`, then receives `ct_b` and outputs a guess bit `b'`. -/
structure PKEIndCpaAdversary where
  /-- First stage taking `encPair encUnary encBits (lam, pk)` on `|0⟩`, outputting
  `encPair encBits (encPair encBits encBits) (m₀, (m₁, cls'))` and quantum state `ρ'`. -/
  chooseChallenge : QuantumChannelQPT
  /-- Second stage taking `encPair encBits encBits (ct, cls')` and `ρ'`, outputting guess `b'`. -/
  finish : QuantumInputQPT

/-- **QCCC Public Key Encryption (QCCC PKE)** (`def:QCCC_PKE`, `STOC:KhuTom24`) syntax, where
`Gen`, `Enc`, `Dec` are QPT and `pk`, `sk`, `ct` are classical bit strings. -/
structure QCCCPKEScheme where
  /-- Key generation `Gen(1^λ) → encPair encBits encBits (pk, sk)`. -/
  gen : ClassicalQPT
  /-- Encryption `Enc(pk, msg) → ct`. -/
  enc : ClassicalQPT
  /-- Decryption `Dec(sk, ct) → msg'`. -/
  dec : ClassicalQPT

/-- IND-CPA security game (`def:QCCC_PKE` steps 1–4, using `pk` in step 3) for `QCCCPKEScheme`. -/
@[expose] noncomputable def QCCCPKEScheme.indCpaGame (S : QCCCPKEScheme) (A : PKEIndCpaAdversary)
    (lam : ℕ) (b : Bool) : PMF Bool :=
  (S.gen.eval (encUnary lam)).bind fun pksk =>
    let pk := unframe pksk
    (A.chooseChallenge.eval (encPair encUnary encBits (lam, pk)) (QuantumState.zero 0)).bind
      fun ⟨chOut, ρc⟩ =>
        let m₀ := unframe chOut
        let rest := dropFrame chOut
        let m₁ := unframe rest
        let cls' := dropFrame rest
        if m₀.length = m₁.length then
          (S.enc.eval (encPair encBits encBits (pk, if b then m₁ else m₀))).bind fun ctStar =>
            A.finish.evalBit (encPair encBits encBits (ctStar, cls')) ρc
        else
          PMF.pure false

/-- Game expansion of `QCCCPKEScheme.indCpaGame`. -/
theorem QCCCPKEScheme.indCpaGame_eq (S : QCCCPKEScheme) (A : PKEIndCpaAdversary)
    (lam : ℕ) (b : Bool) :
    S.indCpaGame A lam b =
      (S.gen.eval (encUnary lam)).bind fun pksk =>
        let pk := unframe pksk
        (A.chooseChallenge.eval (encPair encUnary encBits (lam, pk)) (QuantumState.zero 0)).bind
          fun ⟨chOut, ρc⟩ =>
            let m₀ := unframe chOut; let rest := dropFrame chOut
            let m₁ := unframe rest; let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (S.enc.eval (encPair encBits encBits (pk, if b then m₁ else m₀))).bind fun ctStar =>
                A.finish.evalBit (encPair encBits encBits (ctStar, cls')) ρc
            else PMF.pure false := rfl

/-- Correctness of a `QCCCPKEScheme` (`def:QCCC_PKE`). -/
@[expose] def QCCCPKEScheme.IsCorrect (S : QCCCPKEScheme) : Prop :=
  ∀ msg : ℕ → List Bool, PolynomiallyBounded (fun lam => (msg lam).length) →
    Negligible fun lam =>
      (((S.gen.eval (encUnary lam)).bind fun pksk =>
        let pk := unframe pksk
        let sk := dropFrame pksk
        (S.enc.eval (encPair encBits encBits (pk, msg lam))).bind fun ct =>
          (S.dec.eval (encPair encBits encBits (sk, ct))).map fun msg' =>
            decide (msg' ≠ msg lam)) true).toNNReal

/-- IND-CPA security of a `QCCCPKEScheme` (`def:QCCC_PKE`). -/
@[expose] def QCCCPKEScheme.IsIndCpaSecure (S : QCCCPKEScheme) : Prop :=
  ∀ A : PKEIndCpaAdversary,
    Negligible fun lam =>
      Real.toNNReal
        |(S.indCpaGame A lam true true).toReal - (S.indCpaGame A lam false true).toReal|

/-- A correct, IND-CPA secure **QCCC PKE** scheme (`def:QCCC_PKE`). -/
structure QCCCPKE extends QCCCPKEScheme where
  /-- Correctness for all polynomial-length message families. -/
  correct : toQCCCPKEScheme.IsCorrect
  /-- IND-CPA security against all quantum-stateful QPT adversaries. -/
  indCpa : toQCCCPKEScheme.IsIndCpaSecure

/-- **Post-Quantum Classical PKE** (`lem:PKE`, `thm:CCC_OWF_PKE`): classical PPT algorithms
`(Gen, Enc, Dec)` satisfying correctness and IND-CPA security against all uniform QPT
adversaries. -/
structure ClassicalPKE where
  /-- Classical PPT key generation `Gen(1^λ) → (pk, sk)`. -/
  gen : ℕ → ProbComp (List Bool × List Bool)
  /-- Classical PPT encryption `Enc(pk, msg) → ct`. -/
  enc : List Bool × List Bool → ProbComp (List Bool)
  /-- Classical PPT decryption `Dec(sk, ct) → msg'`. -/
  dec : List Bool × List Bool → ProbComp (List Bool)
  /-- `gen` is strict PPT. -/
  ppt_gen : IsPPTOn encUnary (encPair encBits encBits) gen
  /-- `enc` is strict PPT. -/
  ppt_enc : IsPPTOn (encPair encBits encBits) encBits enc
  /-- `dec` is strict PPT. -/
  ppt_dec : IsPPTOn (encPair encBits encBits) encBits dec
  /-- Correctness for all polynomial-length message families. -/
  correct : ∀ msg : ℕ → List Bool, PolynomiallyBounded (fun lam => (msg lam).length) →
    Negligible fun lam =>
      (((ProbComp.eval (gen lam)).bind fun pksk =>
        (ProbComp.eval (enc (pksk.1, msg lam))).bind fun ct =>
          (ProbComp.eval (dec (pksk.2, ct))).map fun msg' =>
            decide (msg' ≠ msg lam)) true).toNNReal
  /-- IND-CPA security against all uniform QPT adversaries. -/
  indCpa : ∀ A : PKEIndCpaAdversary,
    let game (lam : ℕ) (b : Bool) : PMF Bool :=
      (ProbComp.eval (gen lam)).bind fun pksk =>
        (A.chooseChallenge.eval (encPair encUnary encBits (lam, pksk.1))
          (QuantumState.zero 0)).bind fun ⟨chOut, ρc⟩ =>
            let m₀ := unframe chOut
            let rest := dropFrame chOut
            let m₁ := unframe rest
            let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (ProbComp.eval (enc (pksk.1, if b then m₁ else m₀))).bind fun ctStar =>
                A.finish.evalBit (encPair encBits encBits (ctStar, cls')) ρc
            else
              PMF.pure false
    Negligible fun lam =>
      Real.toNNReal |(game lam true true).toReal - (game lam false true).toReal|

/-! ### One-Way State Generators (`MixedOWSG`) and One-Way Puzzles (`EVOWPuzz`, `OWPuzz`) -/

/-- **Mixed-State One-Way State Generator (OWSG)** (`TQC:MorYam24`, Section 2 & `cor:QQQ_OWSG_EFI`):
a triple `(KeyGen, StateGen, Ver)` of QPT algorithms with classical keys and mixed quantum state
outputs satisfying correctness and multi-copy one-wayness. -/
structure MixedOWSG where
  /-- Key generation `KeyGen(1^λ) → k`. -/
  keyGen : ClassicalQPT
  /-- State generation `StateGen(1^λ, k) → ϕ_k`. -/
  stateGen : QuantumOutputQPT
  /-- Verification `Ver(1^λ, k', ϕ) → {0, 1}`. -/
  ver : QuantumInputQPT
  /-- Correctness: `Ver(1^λ, k, ϕ_k)` accepts with overwhelming probability. -/
  correct : Negligible fun lam =>
    (((keyGen.eval (encUnary lam)).bind fun k =>
      (stateGen.eval (encPair encUnary encBits (lam, k))).bind fun ϕ =>
        (ver.evalBit (encPair encUnary encBits (lam, k)) ϕ).map not) true).toNNReal
  /-- Multi-copy one-wayness: for every polynomial copy count `t(λ)` and QPT adversary `A`
  receiving `t(λ)` independent copies of `ϕ_k`, the probability that `Ver(1^λ, A(ϕ_k^{⊗t}), ϕ_k)`
  accepts on a fresh copy is negligible. -/
  oneWay : ∀ (t : Polynomial ℕ) (A : QuantumInputQPT),
    Negligible fun lam =>
      (((keyGen.eval (encUnary lam)).bind fun k =>
        (PMF.iid (stateGen.eval (encPair encUnary encBits (lam, k))) (t.eval lam)).bind
          fun copies =>
            (A.eval (encUnary lam) (QuantumState.tensorTuple copies)).bind fun k' =>
              (stateGen.eval (encPair encUnary encBits (lam, k))).bind fun ϕ =>
                ver.evalBit (encPair encUnary encBits (lam, k')) ϕ) true).toNNReal

/-- **Efficiently Verifiable One-Way Puzzle (EV-OWPuzz)** (`C:ChuGolGra24`, `cor:QQC_EVOWPuzz`):
a QPT sampler `Samp(1^λ) → (k, s)` and an efficient QPT verifier `Ver(1^λ, k', s) → {0, 1}`
satisfying correctness and QPT one-wayness. -/
structure EVOWPuzz where
  /-- QPT puzzle sampler outputting `encPair encBits encBits (k, s)`. -/
  samp : ClassicalQPT
  /-- Efficient QPT verification algorithm taking `(1^λ, (k', s))`. -/
  ver : ClassicalQPT
  /-- Correctness: `Ver(1^λ, k, s) = 1` with overwhelming probability. -/
  correct : Negligible fun lam =>
    (((samp.eval (encUnary lam)).bind fun ks =>
      (ver.evalBit (encPair encUnary (encPair encBits encBits)
        (lam, (unframe ks, dropFrame ks)))).map not) true).toNNReal
  /-- One-wayness against all uniform QPT adversaries `A(1^λ, s) → k'`. -/
  oneWay : ∀ A : ClassicalQPT,
    Negligible fun lam =>
      (((samp.eval (encUnary lam)).bind fun ks =>
        let s := dropFrame ks
        (A.eval (encPair encUnary encBits (lam, s))).bind fun k' =>
          ver.evalBit (encPair encUnary (encPair encBits encBits) (lam, (k', s)))) true).toNNReal

/-- **Quantum-Sampler One-Way Puzzle (OWPuzz)** (`STOC:KhuTom24`, `cor:QQC_EVOWPuzz`): a QPT
sampler `Samp(1^λ) → (k, s)` and an unbounded verification relation `Ver(1^λ, k', s) → PMF Bool`
satisfying correctness and QPT one-wayness. -/
structure OWPuzz where
  /-- QPT puzzle sampler outputting `encPair encBits encBits (k, s)`. -/
  samp : ClassicalQPT
  /-- Unbounded (possibly randomized) verification algorithm `Ver(λ, k', s)`. -/
  ver : ℕ → List Bool → List Bool → PMF Bool
  /-- Correctness: `Ver(λ, k, s) = true` with overwhelming probability. -/
  correct : Negligible fun lam =>
    (((samp.eval (encUnary lam)).bind fun ks =>
      (ver lam (unframe ks) (dropFrame ks)).map not) true).toNNReal
  /-- One-wayness against all uniform QPT adversaries `A(1^λ, s) → k'`. -/
  oneWay : ∀ A : ClassicalQPT,
    Negligible fun lam =>
      (((samp.eval (encUnary lam)).bind fun ks =>
        let s := dropFrame ks
        (A.eval (encPair encUnary encBits (lam, s))).bind fun k' =>
          ver lam k' s) true).toNNReal

end Papers.arxiv_2506_19542
