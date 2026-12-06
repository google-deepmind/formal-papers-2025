module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2507_05719.NnomialMultiset

/-!
# Boltzmann Distributions on Multisets and Numbers

This module formalizes discrete probability distributions (`PMF`), frequentist learning `flrn`,
channel composition, uniform distributions on nonempty `Finset`s, multiset-coefficient
distributions, mean and variance on `PMF (Fin N)`, and the two discrete Boltzmann distributions
from Sections 5 and 6 of Bart Jacobs (arXiv:2507.05719): the Boltzmann-on-multisets distribution
`boltzmannMlt` and the Boltzmann-on-numbers distribution `boltzmannNum`.

## Main declarations

* `Papers.arxiv_2507_05719.flrn`: Frequentist learning normalizing a nonempty multiset
  `φ : Sym X K` into `PMF X`, together with evaluation `Papers.arxiv_2507_05719.flrn_apply` and
  naturality `Papers.arxiv_2507_05719.flrn_map`.
* `Papers.arxiv_2507_05719.channelComp`: Kleisli composition of probability channels, with
  `Papers.arxiv_2507_05719.channelComp_apply` and `Papers.arxiv_2507_05719.bind_channelComp`.
* `Papers.arxiv_2507_05719.uniformPMF`: Uniform `PMF` on a nonempty finite set `s : Finset α`.
* `Papers.arxiv_2507_05719.multisetCoefPMF`: Multiset-coefficient distribution on `Sym X K`.
* `Papers.arxiv_2507_05719.pmfMean`, `Papers.arxiv_2507_05719.pmfVar`,
  `Papers.arxiv_2507_05719.sum_toReal_pmf`,
  `Papers.arxiv_2507_05719.pmfVar_eq_sum_sq_sub_mean_sq`: Real-valued expectation and variance
  on `PMF (Fin N)`.
* `Papers.arxiv_2507_05719.boltzmannMlt`: Boltzmann-on-multisets distribution on `Sym (Fin N) K`
  for total energy `i ≤ (N - 1) * K`.
* `Papers.arxiv_2507_05719.boltzmannMlt_rev`: Reversal invariance of `boltzmannMlt` under
  `revertSym`.
* `Papers.arxiv_2507_05719.boltzmannMlt_eq_map_acc_uniform`: `boltzmannMlt` as the image under
  `acc` of the uniform distribution on fixed-sum sequences.
* `Papers.arxiv_2507_05719.eisbergConfigOne`, `Papers.arxiv_2507_05719.eisbergConfigTwo`,
  `Papers.arxiv_2507_05719.eisbergConfigThree`,
  `Papers.arxiv_2507_05719.multisetsWithSum_four_four_three`,
  `Papers.arxiv_2507_05719.card_multisetsWithSum_four_four_three`,
  `Papers.arxiv_2507_05719.boltzmannMlt_eisberg_example`: Concrete `N = 4, K = 4, i = 3` physics
  example.
* `Papers.arxiv_2507_05719.boltzmannNum`: Boltzmann-on-numbers distribution on `Fin N`, defined
  as the pushforward `(boltzmannMlt hN hi).bind (flrn hK)`, with closed-form evaluation
  `Papers.arxiv_2507_05719.boltzmannNum_apply`.
* `Papers.arxiv_2507_05719.boltzmannNum_rev`: Reversal invariance under `Fin.rev`.
* `Papers.arxiv_2507_05719.boltzmannNum_mean`: Mean `pmfMean (boltzmannNum hN hK hi) = i / K`.
* `Papers.arxiv_2507_05719.boltzmannNum_apply_eq_nnomial_div`: Closed $N$-nomial ratio formula
  for `boltzmannNum`.
* `Papers.arxiv_2507_05719.boltzmannNum_eq_map_proj_uniform`: `boltzmannNum` as every coordinate
  marginal of the uniform distribution on fixed-sum sequences.
* `Papers.arxiv_2507_05719.boltzmannNum_eisberg_example`: Concrete `N = 4, K = 4, i = 3`
  evaluation of `boltzmannNum`.
* `Papers.arxiv_2507_05719.boltzmannNumAltProp_counterexample_k_zero_and_out_of_range`: Explicit
  `K = 0` and out-of-range coordinate counterexample for Proposition `\label{BoltzmannNumAltProp}`.

## Source correspondence

Formalizes Sections 5 and 6 of Bart
Jacobs, *"Discrete Boltzmann distributions via multisets and their coefficients"*,
`arXiv:2507.05719` (`boltzmann-coefficients.tex`):

* Equation `\label{FlrnEqn}`: `Papers.arxiv_2507_05719.flrn`,
  `Papers.arxiv_2507_05719.flrn_apply`.
* Definition `\label{PushDef}`: `PMF.map`, `PMF.bind`,
  `Papers.arxiv_2507_05719.channelComp`, `Papers.arxiv_2507_05719.bind_channelComp`.
* Equation `\label{MltCoefDstEqn}`: `Papers.arxiv_2507_05719.multisetCoefPMF`.
* Definition `\label{BoltzmannMltDef}`:
  `Papers.arxiv_2507_05719.boltzmannMlt`, `Papers.arxiv_2507_05719.boltzmannMlt_apply`.
* Example `\label{PhysicsMltEx}`:
  `Papers.arxiv_2507_05719.eisbergConfigOne`, `Papers.arxiv_2507_05719.eisbergConfigTwo`,
  `Papers.arxiv_2507_05719.eisbergConfigThree`,
  `Papers.arxiv_2507_05719.card_multisetsWithSum_four_four_three`,
  `Papers.arxiv_2507_05719.boltzmannMlt_eisberg_example`.
* Lemma `\label{BoltzmannMltLem}` item `\label{BoltzmannMltLemRev}`:
  `Papers.arxiv_2507_05719.boltzmannMlt_rev`.
* Lemma `\label{BoltzmannMltLem}` item `\label{BoltzmannMltLemIm}`:
  `Papers.arxiv_2507_05719.boltzmannMlt_eq_map_acc_uniform`.
* Definition `\label{BoltzmannNumDef}`:
  `Papers.arxiv_2507_05719.boltzmannNum`, `Papers.arxiv_2507_05719.boltzmannNum_apply`.
* Example `\label{PhysicsNumEx}`: `Papers.arxiv_2507_05719.boltzmannNum_eisberg_example`.
* Lemma `\label{BoltzmannNumLem}` item `\label{BoltzmannNumLemRevNum}`:
  `Papers.arxiv_2507_05719.boltzmannNum_rev` (via naturality
  `Papers.arxiv_2507_05719.flrn_map`).
* Lemma `\label{BoltzmannNumLem}` item `\label{BoltzmannNumLemMean}`:
  `Papers.arxiv_2507_05719.boltzmannNum_mean`.
* Proposition `\label{BoltzmannNumAltProp}` item `\label{BoltzmannNumAltPropNom}`:
  `Papers.arxiv_2507_05719.boltzmannNum_apply_eq_nnomial_div`.
* Proposition `\label{BoltzmannNumAltProp}` item `\label{BoltzmannNumAltPropProj}`:
  `Papers.arxiv_2507_05719.boltzmannNum_eq_map_proj_uniform`.

## Formalization Notes

* In Example `\label{PhysicsMltEx}`, the introductory sentence writes `\natMlt[3](\finset{4})`
  instead of `\natMlt[4](\finset{4})` (`K = 4`), and the table header writes `0, ..., 4`
  instead of `0, ..., 3`; in the proof of Lemma `\label{BoltzmannMltLem}` item
  `\label{BoltzmannMltLemRev}`, `\revert_{K}` appears once in place of `\revert_{N-1}`.
* In Example `\label{PhysicsNumEx}`, the explicit expansion includes an extraneous
  `+ \frac{0}{4 \cdot 20}\bigket{4}` term outside `\finset{4} = \{0, 1, 2, 3\}`.
* Proposition `\label{BoltzmannNumAltProp}` states `K \ge 0`, whereas `boltzmannNum` requires
  `1 \le K` (as in Definition `\label{BoltzmannNumDef}`, since `\flrn` requires a nonempty
  multiset, `K - 1` appears in item `\label{BoltzmannNumAltPropNom}`, and item
  `\label{BoltzmannNumAltPropProj}` requires a coordinate index in `Fin K`). Also, item
  `\label{BoltzmannNumAltPropProj}` prints the index bound `0 \le n < N` instead of
  `0 \le n < K`.
-/

public section

namespace Papers.arxiv_2507_05719

open scoped ENNReal

/-! ### General discrete distribution operations -/

private lemma sum_count_toFinset_eq_card {X : Type*} [DecidableEq X] (m : Multiset X) :
    ∑ x ∈ m.toFinset, m.count x = m.card :=
  Multiset.sum_count_eq_card fun _ hx ↦ Multiset.mem_toFinset.mpr hx

private lemma count_map_eq_sum_toFinset {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (m : Multiset X) (y : Y) :
    (m.map f).count y = ∑ x ∈ m.toFinset, if f x = y then m.count x else 0 := by
  rw [Multiset.count_map]
  have hsum :
      ∑ x ∈ m.toFinset, (if f x = y then m.count x else 0) =
        ∑ x ∈ m.toFinset, (m.filter fun x ↦ f x = y).count x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Multiset.count_filter]
  rw [hsum]
  symm
  refine (Multiset.sum_count_eq_card fun x hx ↦ ?_).trans ?_
  · rw [Multiset.mem_filter] at hx
    exact Multiset.mem_toFinset.mpr hx.1
  · simp [eq_comm]

/-- Frequentist learning `flrn`: normalizes a nonempty multiset `φ : Sym X K` (with `1 ≤ K`) into
a discrete probability distribution in `PMF X`. -/
noncomputable def flrn {X : Type*} [DecidableEq X] {K : ℕ} (hK : 1 ≤ K) (φ : Sym X K) :
    PMF X :=
  PMF.ofFinset (fun x ↦ (φ.val.count x : ℝ≥0∞) / (K : ℝ≥0∞)) φ.val.toFinset
    (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_count_toFinset_eq_card, φ.2, ← div_eq_mul_inv]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top K))
    (fun x hx ↦ by
      rw [Multiset.mem_toFinset] at hx
      rw [Multiset.count_eq_zero_of_notMem hx, Nat.cast_zero, ENNReal.zero_div])

/-- Pointwise evaluation of `flrn hK φ`. -/
@[simp]
theorem flrn_apply {X : Type*} [DecidableEq X] {K : ℕ} (hK : 1 ≤ K) (φ : Sym X K) (x : X) :
    flrn hK φ x = (φ.val.count x : ℝ≥0∞) / (K : ℝ≥0∞) := by
  rfl

/-- Naturality of frequentist learning: pushing `flrn hK φ` along `f : X → Y` equals
`flrn hK (φ.map f)`. -/
theorem flrn_map {X Y : Type*} [DecidableEq X] [DecidableEq Y] {K : ℕ} (hK : 1 ≤ K)
    (f : X → Y) (φ : Sym X K) :
    (flrn hK φ).map f = flrn hK (φ.map f) := by
  classical
  refine PMF.ext fun y ↦ ?_
  rw [PMF.map_apply, flrn_apply]
  rw [tsum_eq_sum (s := φ.val.toFinset) fun x hx ↦ by
    rw [Multiset.mem_toFinset] at hx
    have hzero : flrn hK φ x = 0 := by
      rw [flrn_apply, Multiset.count_eq_zero_of_notMem hx, Nat.cast_zero, ENNReal.zero_div]
    simp [hzero]]
  simp_rw [flrn_apply, eq_comm (a := y), div_eq_mul_inv]
  have hite :
      (∑ x ∈ φ.val.toFinset, if f x = y then (φ.val.count x : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹ else 0) =
        (∑ x ∈ φ.val.toFinset, if f x = y then (φ.val.count x : ℝ≥0∞) else 0) * (K : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hite]
  have hcast :
      (∑ x ∈ φ.val.toFinset, if f x = y then (φ.val.count x : ℝ≥0∞) else 0) =
        ((∑ x ∈ φ.val.toFinset, if f x = y then φ.val.count x else 0 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  have hcnt : (φ.map f).val.count y = (φ.val.map f).count y := by
    rw [Sym.val_eq_coe, Sym.coe_map, ← Sym.val_eq_coe]
  rw [hcast, ← count_map_eq_sum_toFinset, ← hcnt]

/-- Kleisli composition of discrete channels `c : X → PMF Y` and `d : Y → PMF Z`. -/
noncomputable def channelComp {X Y Z : Type*} (d : Y → PMF Z) (c : X → PMF Y) : X → PMF Z :=
  fun x ↦ (c x).bind d

/-- Pointwise evaluation of `channelComp d c`. -/
@[simp]
theorem channelComp_apply {X Y Z : Type*} (d : Y → PMF Z) (c : X → PMF Y) (x : X) :
    channelComp d c x = (c x).bind d := by
  rfl

/-- Pushforward along a channel composite equals iterated pushforward. -/
theorem bind_channelComp {X Y Z : Type*} (ω : PMF X) (c : X → PMF Y) (d : Y → PMF Z) :
    ω.bind (channelComp d c) = (ω.bind c).bind d :=
  (PMF.bind_bind ω c d).symm

/-- Uniform discrete probability distribution on a nonempty finite set `s : Finset α`. -/
noncomputable def uniformPMF {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) :
    PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      have hcongr :
          ∑ a ∈ s, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) = ∑ _a ∈ s, (s.card : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun a ha ↦ ite_eq_left ha
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
        (ENNReal.natCast_ne_top s.card))
    (fun a ha ↦ ite_eq_right ha)

/-- Pointwise evaluation of `uniformPMF s hs`. -/
@[simp]
theorem uniformPMF_apply {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  rfl

/-- Multiset-coefficient distribution on `Sym X K` for a nonempty finite type `X`, weighting
each multiset `φ` by `multisetCoef φ / Fintype.card X ^ K`. -/
noncomputable def multisetCoefPMF (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (K : ℕ) : PMF (Sym X K) :=
  PMF.ofFintype
    (fun φ : Sym X K ↦ (multisetCoef φ : ℝ≥0∞) / ((Fintype.card X ^ K : ℕ) : ℝ≥0∞))
    (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_multisetCoef, ← div_eq_mul_inv]
      have hpos : 0 < Fintype.card X ^ K := Nat.pow_pos Fintype.card_pos
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _))

/-- Pointwise evaluation of `multisetCoefPMF X K`. -/
@[simp]
theorem multisetCoefPMF_apply {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {K : ℕ} (φ : Sym X K) :
    multisetCoefPMF X K φ = (multisetCoef φ : ℝ≥0∞) / ((Fintype.card X ^ K : ℕ) : ℝ≥0∞) := by
  rfl

/-- Real-valued mean (expected value) of a distribution `ω : PMF (Fin N)`. -/
noncomputable def pmfMean {N : ℕ} (ω : PMF (Fin N)) : ℝ :=
  ∑ j : Fin N, (ω j).toReal * (j.val : ℝ)

/-- Definitional unfolding of `pmfMean`. -/
theorem pmfMean_def {N : ℕ} (ω : PMF (Fin N)) :
    pmfMean ω = ∑ j : Fin N, (ω j).toReal * (j.val : ℝ) := by
  rfl

/-- Real-valued variance of a distribution `ω : PMF (Fin N)`. -/
noncomputable def pmfVar {N : ℕ} (ω : PMF (Fin N)) : ℝ :=
  ∑ j : Fin N, (ω j).toReal * ((j.val : ℝ) - pmfMean ω) ^ 2

/-- Definitional unfolding of `pmfVar`. -/
theorem pmfVar_def {N : ℕ} (ω : PMF (Fin N)) :
    pmfVar ω = ∑ j : Fin N, (ω j).toReal * ((j.val : ℝ) - pmfMean ω) ^ 2 := by
  rfl

/-- The real-valued weights `(ω j).toReal` of `ω : PMF (Fin N)` sum to `1`. -/
theorem sum_toReal_pmf {N : ℕ} (ω : PMF (Fin N)) :
    ∑ j : Fin N, (ω j).toReal = 1 := by
  have hsum : ∑ j : Fin N, ω j = 1 := (tsum_fintype (fun j : Fin N ↦ ω j)).symm.trans ω.tsum_coe
  rw [← ENNReal.toReal_sum fun j _ ↦ ω.apply_ne_top j, hsum, ENNReal.toReal_one]

/-- Variance identity `Var(ω) = E[X^2] - E[X]^2` for `ω : PMF (Fin N)`. -/
theorem pmfVar_eq_sum_sq_sub_mean_sq {N : ℕ} (ω : PMF (Fin N)) :
    pmfVar ω = (∑ j : Fin N, (ω j).toReal * (j.val : ℝ) ^ 2) - (pmfMean ω) ^ 2 := by
  rw [pmfVar_def]
  have hterm :
      ∀ j : Fin N,
        (ω j).toReal * ((j.val : ℝ) - pmfMean ω) ^ 2 =
          (ω j).toReal * (j.val : ℝ) ^ 2 - 2 * pmfMean ω * ((ω j).toReal * (j.val : ℝ)) +
            (pmfMean ω) ^ 2 * (ω j).toReal := by
    intro j
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← pmfMean_def, sum_toReal_pmf]
  ring

/-! ### Boltzmann distribution on multisets -/

/-- The Boltzmann-on-multisets distribution `boltzmannMlt hN hi : PMF (Sym (Fin N) K)`, assigning
weight `multisetCoef φ / nnomial N K i` to multisets `φ` of sum `i` and `0` elsewhere. -/
noncomputable def boltzmannMlt {N K i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) :
    PMF (Sym (Fin N) K) :=
  PMF.ofFinset
    (fun φ ↦ if multisetSum φ = i then (multisetCoef φ : ℝ≥0∞) / (nnomial N K i : ℝ≥0∞) else 0)
    (multisetsWithSum N K i)
    (by
      have hcongr :
          ∑ φ ∈ multisetsWithSum N K i,
              (if multisetSum φ = i then
                (multisetCoef φ : ℝ≥0∞) / (nnomial N K i : ℝ≥0∞) else 0) =
            ∑ φ ∈ multisetsWithSum N K i,
              (multisetCoef φ : ℝ≥0∞) * (nnomial N K i : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_congr rfl fun φ hφ ↦ ?_
        rw [mem_multisetsWithSum_iff] at hφ
        rw [ite_eq_left hφ, div_eq_mul_inv]
      rw [hcongr, ← Finset.sum_mul, ← Nat.cast_sum, ← nnomial_eq_sum_multisetCoef,
        ← div_eq_mul_inv]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (nnomial_pos hN hi).ne')
        (ENNReal.natCast_ne_top _))
    (fun φ hφ ↦ by
      rw [mem_multisetsWithSum_iff] at hφ
      exact ite_eq_right hφ)

/-- Pointwise evaluation of `boltzmannMlt hN hi`. -/
@[simp]
theorem boltzmannMlt_apply {N K i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K)
    (φ : Sym (Fin N) K) :
    boltzmannMlt hN hi φ =
      if multisetSum φ = i then (multisetCoef φ : ℝ≥0∞) / (nnomial N K i : ℝ≥0∞) else 0 := by
  rfl

/-- Evaluation of `boltzmannMlt` on a multiset `φ ∈ multisetsWithSum N K i`. -/
theorem boltzmannMlt_apply_of_mem {N K i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K)
    {φ : Sym (Fin N) K} (hφ : φ ∈ multisetsWithSum N K i) :
    boltzmannMlt hN hi φ = (multisetCoef φ : ℝ≥0∞) / (nnomial N K i : ℝ≥0∞) := by
  rw [mem_multisetsWithSum_iff] at hφ
  rw [boltzmannMlt_apply, ite_eq_left hφ]

/-- Evaluation of `boltzmannMlt` off the fixed-sum slice `multisetSum φ = i`. -/
theorem boltzmannMlt_apply_of_ne {N K i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K)
    {φ : Sym (Fin N) K} (hφ : multisetSum φ ≠ i) :
    boltzmannMlt hN hi φ = 0 := by
  rw [boltzmannMlt_apply, ite_eq_right hφ]

/-- The support of `boltzmannMlt hN hi` is exactly `multisetsWithSum N K i`. -/
theorem support_boltzmannMlt {N K i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) :
    (boltzmannMlt hN hi).support = (multisetsWithSum N K i : Set (Sym (Fin N) K)) := by
  ext φ
  rw [PMF.mem_support_iff, Finset.mem_coe, mem_multisetsWithSum_iff]
  by_cases hsum : multisetSum φ = i
  · simp only [boltzmannMlt_apply, hsum, ↓reduceIte, iff_true, ne_eq]
    rw [ENNReal.div_eq_zero_iff]
    push Not
    exact ⟨Nat.cast_ne_zero.mpr (multisetCoef_pos φ).ne', ENNReal.natCast_ne_top _⟩
  · simp [boltzmannMlt_apply_of_ne hN hi hsum, hsum]

/-- Reversal symmetry of `boltzmannMlt`: mapping `revertSym` sends `boltzmannMlt hN hi` to
`boltzmannMlt hN (Nat.sub_le ((N - 1) * K) i)`. -/
theorem boltzmannMlt_rev {N K i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) :
    (boltzmannMlt hN hi).map revertSym = boltzmannMlt hN (Nat.sub_le ((N - 1) * K) i) := by
  refine PMF.ext fun ψ ↦ ?_
  have htsum :
      (boltzmannMlt hN hi).map revertSym ψ = boltzmannMlt hN hi (revertSym ψ) := by
    rw [PMF.map_apply, ← tsum_ite_eq (revertSym ψ) (boltzmannMlt hN hi)]
    refine tsum_congr fun φ ↦ ?_
    by_cases h : φ = revertSym ψ
    · have hrev : ψ = revertSym φ := by rw [h, revertSym_revertSym]
      rw [ite_eq_left hrev, ite_eq_left h]
    · have hrev : ψ ≠ revertSym φ := fun h' ↦ h (by rw [h', revertSym_revertSym])
      rw [ite_eq_right hrev, ite_eq_right h]
  rw [htsum, boltzmannMlt_apply, boltzmannMlt_apply]
  have hsum_iff : multisetSum (revertSym ψ) = i ↔ multisetSum ψ = (N - 1) * K - i := by
    rw [multisetSum_revertSym hN ψ]
    have hle := multisetSum_le hN ψ
    omega
  simp only [hsum_iff, multisetCoef_revertSym, nnomial_rev hN hi]

/-- The Boltzmann-on-multisets distribution is the image under `acc` of the uniform distribution
on sequences in `seqsWithSum N K i`. -/
theorem boltzmannMlt_eq_map_acc_uniform {N K i : ℕ} (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) :
    (uniformPMF (seqsWithSum N K i) (seqsWithSum_nonempty hN hi)).map acc =
      boltzmannMlt hN hi := by
  refine PMF.ext fun φ ↦ ?_
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [uniformPMF_apply, ← nnomial_eq_card_seqsWithSum]
  by_cases hφ : multisetSum φ = i
  · rw [boltzmannMlt_apply, ite_eq_left hφ]
    trans ∑ v : Fin K → Fin N, if acc v = φ then (nnomial N K i : ℝ≥0∞)⁻¹ else 0
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : acc v = φ
      · have hmem : v ∈ seqsWithSum N K i := by
          rw [mem_seqsWithSum_iff, ← multisetSum_acc, hv, hφ]
        rw [ite_eq_left hv.symm, ite_eq_left hmem, ite_eq_left hv]
      · rw [ite_eq_right (Ne.symm hv), ite_eq_right hv]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        card_acc_fiber, nsmul_eq_mul, div_eq_mul_inv]
  · rw [boltzmannMlt_apply_of_ne hN hi hφ]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hv1 hv2
    · rw [mem_seqsWithSum_iff, ← multisetSum_acc, ← hv1] at hv2
      exact absurd hv2 hφ
    · rfl
    · rfl

/-! ### Physics multiset example -/

/-- First Eisberg-Resnick configuration `3|0⟩ + 1|3⟩` in `Sym (Fin 4) 4`. -/
def eisbergConfigOne : Sym (Fin 4) 4 :=
  ⟨{(0 : Fin 4), 0, 0, 3}, by simp⟩

/-- Second Eisberg-Resnick configuration `2|0⟩ + 1|1⟩ + 1|2⟩` in `Sym (Fin 4) 4`. -/
def eisbergConfigTwo : Sym (Fin 4) 4 :=
  ⟨{(0 : Fin 4), 0, 1, 2}, by simp⟩

/-- Third Eisberg-Resnick configuration `1|0⟩ + 3|1⟩` in `Sym (Fin 4) 4`. -/
def eisbergConfigThree : Sym (Fin 4) 4 :=
  ⟨{(0 : Fin 4), 1, 1, 1}, by simp⟩

private lemma sym_fin_four_eq_of_counts {φ ψ : Sym (Fin 4) 4}
    (h0 : φ.val.count 0 = ψ.val.count 0) (h1 : φ.val.count 1 = ψ.val.count 1)
    (h2 : φ.val.count 2 = ψ.val.count 2) (h3 : φ.val.count 3 = ψ.val.count 3) :
    φ = ψ := by
  refine Sym.ext (Multiset.ext.mpr fun j ↦ ?_)
  fin_cases j <;> assumption

private lemma eisbergConfig_sums :
    multisetSum eisbergConfigOne = 3 ∧ multisetSum eisbergConfigTwo = 3 ∧
      multisetSum eisbergConfigThree = 3 := by
  rw [multisetSum_eq_map_sum, multisetSum_eq_map_sum, multisetSum_eq_map_sum]
  simp [eisbergConfigOne, eisbergConfigTwo, eisbergConfigThree]

private lemma eisbergConfig_counts :
    (eisbergConfigOne.val.count 0 = 3 ∧ eisbergConfigOne.val.count 1 = 0 ∧
      eisbergConfigOne.val.count 2 = 0 ∧ eisbergConfigOne.val.count 3 = 1) ∧
    (eisbergConfigTwo.val.count 0 = 2 ∧ eisbergConfigTwo.val.count 1 = 1 ∧
      eisbergConfigTwo.val.count 2 = 1 ∧ eisbergConfigTwo.val.count 3 = 0) ∧
    (eisbergConfigThree.val.count 0 = 1 ∧ eisbergConfigThree.val.count 1 = 3 ∧
      eisbergConfigThree.val.count 2 = 0 ∧ eisbergConfigThree.val.count 3 = 0) := by
  simp only [eisbergConfigOne, eisbergConfigTwo, eisbergConfigThree]
  decide

private lemma eisbergConfig_coefs :
    multisetCoef eisbergConfigOne = 4 ∧ multisetCoef eisbergConfigTwo = 12 ∧
      multisetCoef eisbergConfigThree = 4 := by
  rw [multisetCoef_eq_factorial_div, multisetCoef_eq_factorial_div,
    multisetCoef_eq_factorial_div, Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [eisbergConfig_counts]
  decide

private lemma eisbergConfig_pairwise_ne :
    eisbergConfigOne ≠ eisbergConfigTwo ∧ eisbergConfigOne ≠ eisbergConfigThree ∧
      eisbergConfigTwo ≠ eisbergConfigThree := by
  have hcnt := eisbergConfig_counts
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have hc := congrArg (fun φ : Sym (Fin 4) 4 ↦ φ.val.count 0) h
    omega
  · have hc := congrArg (fun φ : Sym (Fin 4) 4 ↦ φ.val.count 0) h
    omega
  · have hc := congrArg (fun φ : Sym (Fin 4) 4 ↦ φ.val.count 0) h
    omega

/-- Explicit enumeration of `multisetsWithSum 4 4 3` as the three Eisberg-Resnick
configurations. -/
theorem multisetsWithSum_four_four_three :
    multisetsWithSum 4 4 3 = {eisbergConfigOne, eisbergConfigTwo, eisbergConfigThree} := by
  ext φ
  simp only [mem_multisetsWithSum_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hsum
    have hcard : φ.val.count 0 + φ.val.count 1 + φ.val.count 2 + φ.val.count 3 = 4 := by
      have h := sum_count_eq_size φ
      rw [Fin.sum_univ_four] at h
      exact h
    have hsum' : φ.val.count 1 + 2 * φ.val.count 2 + 3 * φ.val.count 3 = 3 := by
      rw [multisetSum_def, Fin.sum_univ_four] at hsum
      change
        φ.val.count 0 * 0 + φ.val.count 1 * 1 + φ.val.count 2 * 2 + φ.val.count 3 * 3 = 3 at hsum
      omega
    have hcnt := eisbergConfig_counts
    have hc3 : φ.val.count 3 ≤ 1 := by omega
    interval_cases hc3v : φ.val.count 3
    · have hc2 : φ.val.count 2 ≤ 1 := by omega
      interval_cases hc2v : φ.val.count 2
      · right; right
        refine sym_fin_four_eq_of_counts ?_ ?_ ?_ ?_ <;> omega
      · right; left
        refine sym_fin_four_eq_of_counts ?_ ?_ ?_ ?_ <;> omega
    · left
      refine sym_fin_four_eq_of_counts ?_ ?_ ?_ ?_ <;> omega
  · rintro (rfl | rfl | rfl)
    · exact eisbergConfig_sums.1
    · exact eisbergConfig_sums.2.1
    · exact eisbergConfig_sums.2.2

/-- There are exactly three multisets in `Sym (Fin 4) 4` with sum `3`. -/
theorem card_multisetsWithSum_four_four_three : (multisetsWithSum 4 4 3).card = 3 := by
  obtain ⟨h12, h13, h23⟩ := eisbergConfig_pairwise_ne
  rw [multisetsWithSum_four_four_three]
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma ennreal_div_cancel_nat {c a b : ℕ} (hc : c ≠ 0) :
    ((c * a : ℕ) : ℝ≥0∞) / ((c * b : ℕ) : ℝ≥0∞) = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  rw [Nat.cast_mul, Nat.cast_mul]
  exact ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hc) (ENNReal.natCast_ne_top c)

/-- Eisberg-Resnick multiset example (`N = 4`, `K = 4`, `i = 3`): `nnomial 4 4 3 = 20`, and
the three configurations have `boltzmannMlt` probabilities `1 / 5`, `3 / 5`, and `1 / 5`. -/
theorem boltzmannMlt_eisberg_example :
    nnomial 4 4 3 = 20 ∧
      boltzmannMlt (N := 4) (K := 4) (i := 3) (by omega) (by omega) eisbergConfigOne = 1 / 5 ∧
      boltzmannMlt (N := 4) (K := 4) (i := 3) (by omega) (by omega) eisbergConfigTwo = 3 / 5 ∧
      boltzmannMlt (N := 4) (K := 4) (i := 3) (by omega) (by omega) eisbergConfigThree =
        1 / 5 := by
  obtain ⟨h12, h13, h23⟩ := eisbergConfig_pairwise_ne
  obtain ⟨hs1, hs2, hs3⟩ := eisbergConfig_sums
  obtain ⟨hc1, hc2, hc3⟩ := eisbergConfig_coefs
  have hnn : nnomial 4 4 3 = 20 := by
    rw [nnomial_eq_sum_multisetCoef, multisetsWithSum_four_four_three,
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton, hc1, hc2, hc3]
    norm_num
  refine ⟨hnn, ?_, ?_, ?_⟩
  · rw [boltzmannMlt_apply, ite_eq_left hs1, hc1, hnn]
    simpa using ennreal_div_cancel_nat (c := 4) (a := 1) (b := 5) (by decide)
  · rw [boltzmannMlt_apply, ite_eq_left hs2, hc2, hnn]
    simpa using ennreal_div_cancel_nat (c := 4) (a := 3) (b := 5) (by decide)
  · rw [boltzmannMlt_apply, ite_eq_left hs3, hc3, hnn]
    simpa using ennreal_div_cancel_nat (c := 4) (a := 1) (b := 5) (by decide)

/-! ### Boltzmann distribution on numbers -/

/-- The Boltzmann-on-numbers distribution `boltzmannNum hN hK hi : PMF (Fin N)`, obtained by
pushing `boltzmannMlt hN hi` forward along the frequentist-learning channel `flrn hK`. -/
noncomputable def boltzmannNum {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hi : i ≤ (N - 1) * K) :
    PMF (Fin N) :=
  (boltzmannMlt hN hi).bind (flrn hK)

/-- Definitional unfolding of `boltzmannNum`. -/
theorem boltzmannNum_def {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hi : i ≤ (N - 1) * K) :
    boltzmannNum hN hK hi = (boltzmannMlt hN hi).bind (flrn hK) := by
  rfl

/-- Explicit sum formula for `boltzmannNum hN hK hi j` over fixed-sum multisets. -/
theorem boltzmannNum_apply {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hi : i ≤ (N - 1) * K)
    (j : Fin N) :
    boltzmannNum hN hK hi j =
      ∑ φ ∈ multisetsWithSum N K i,
        ((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) / ((nnomial N K i * K : ℕ) : ℝ≥0∞) := by
  rw [boltzmannNum_def, PMF.bind_apply, tsum_fintype]
  have hsub :
      ∑ φ : Sym (Fin N) K, boltzmannMlt hN hi φ * flrn hK φ j =
        ∑ φ ∈ multisetsWithSum N K i, boltzmannMlt hN hi φ * flrn hK φ j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun φ _ hφ ↦ ?_
    rw [mem_multisetsWithSum_iff] at hφ
    rw [boltzmannMlt_apply_of_ne hN hi hφ, zero_mul]
  rw [hsub]
  refine Finset.sum_congr rfl fun φ hφ ↦ ?_
  rw [boltzmannMlt_apply_of_mem hN hi hφ, flrn_apply]
  have hnn_ne : (nnomial N K i : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (nnomial_pos hN hi).ne'
  have hK_ne : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hnn_ne) (Or.inr hK_ne)]
  ring

/-- Reversal symmetry of `boltzmannNum`: mapping `Fin.rev` sends `boltzmannNum hN hK hi` to
`boltzmannNum hN hK (Nat.sub_le ((N - 1) * K) i)`. -/
theorem boltzmannNum_rev {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hi : i ≤ (N - 1) * K) :
    (boltzmannNum hN hK hi).map Fin.rev = boltzmannNum hN hK (Nat.sub_le ((N - 1) * K) i) := by
  calc
    (boltzmannNum hN hK hi).map Fin.rev
      = ((boltzmannMlt hN hi).bind (flrn hK)).map Fin.rev := by rw [boltzmannNum_def]
    _ = (boltzmannMlt hN hi).bind fun φ ↦ (flrn hK φ).map Fin.rev := PMF.map_bind ..
    _ = (boltzmannMlt hN hi).bind fun φ ↦ flrn hK (φ.map Fin.rev) := by simp_rw [flrn_map]
    _ = (boltzmannMlt hN hi).bind (flrn hK ∘ revertSym) := by
        refine congr_arg _ (funext fun φ ↦ ?_)
        rw [Function.comp_apply, revertSym_def]
    _ = ((boltzmannMlt hN hi).map revertSym).bind (flrn hK) := (PMF.bind_map ..).symm
    _ = (boltzmannMlt hN (Nat.sub_le ((N - 1) * K) i)).bind (flrn hK) := by rw [boltzmannMlt_rev]
    _ = boltzmannNum hN hK (Nat.sub_le ((N - 1) * K) i) := (boltzmannNum_def ..).symm

/-- Mean of the Boltzmann-on-numbers distribution: `pmfMean (boltzmannNum hN hK hi) = i / K`. -/
theorem boltzmannNum_mean {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hi : i ≤ (N - 1) * K) :
    pmfMean (boltzmannNum hN hK hi) = (i : ℝ) / (K : ℝ) := by
  rw [pmfMean_def]
  have hden_ne_nat : nnomial N K i * K ≠ 0 := Nat.mul_ne_zero (nnomial_pos hN hi).ne' (by omega)
  have hterm :
      ∀ j : Fin N,
        (boltzmannNum hN hK hi j).toReal * (j.val : ℝ) =
          ∑ φ ∈ multisetsWithSum N K i,
            ((multisetCoef φ : ℝ) / ((nnomial N K i : ℝ) * (K : ℝ))) *
              ((φ.val.count j : ℝ) * (j.val : ℝ)) := by
    intro j
    rw [boltzmannNum_apply, ENNReal.toReal_sum fun φ _ ↦
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr hden_ne_nat)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_mul,
      Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_comm]
  have hphi :
      ∀ φ ∈ multisetsWithSum N K i,
        (∑ j : Fin N,
            ((multisetCoef φ : ℝ) / ((nnomial N K i : ℝ) * (K : ℝ))) *
              ((φ.val.count j : ℝ) * (j.val : ℝ))) =
          ((multisetCoef φ : ℝ) * (i : ℝ)) / ((nnomial N K i : ℝ) * (K : ℝ)) := by
    intro φ hφ
    rw [mem_multisetsWithSum_iff] at hφ
    rw [← Finset.mul_sum]
    have hsum_j : ∑ j : Fin N, (φ.val.count j : ℝ) * (j.val : ℝ) = (i : ℝ) := by
      have hnat : ∑ j : Fin N, φ.val.count j * j.val = i := by
        rw [← multisetSum_def, hφ]
      have hcast :
          ∑ j : Fin N, (φ.val.count j : ℝ) * (j.val : ℝ) =
            ((∑ j : Fin N, φ.val.count j * j.val : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.cast_mul]
      rw [hcast, hnat]
    rw [hsum_j]
    ring
  rw [Finset.sum_congr rfl hphi, ← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum,
    ← nnomial_eq_sum_multisetCoef]
  have hnn_ne : (nnomial N K i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (nnomial_pos hN hi).ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Purely $N$-nomial formula for `boltzmannNum hN hK hi j`: equals
`nnomial N (K - 1) (i - j.val) / nnomial N K i` when `j.val ≤ i` and `0` otherwise. -/
theorem boltzmannNum_apply_eq_nnomial_div {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hi : i ≤ (N - 1) * K) (j : Fin N) :
    boltzmannNum hN hK hi j =
      if j.val ≤ i then (nnomial N (K - 1) (i - j.val) : ℝ≥0∞) / (nnomial N K i : ℝ≥0∞)
      else 0 := by
  rw [boltzmannNum_apply]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_multisetCoef_mul_count hK j, ← div_eq_mul_inv]
  by_cases hj : j.val ≤ i
  · simp only [hj, ↓reduceIte, Nat.cast_mul]
    rw [mul_comm (nnomial N K i : ℝ≥0∞) (K : ℝ≥0∞)]
    exact ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top K)
  · simp [hj]

/-- Coordinate marginal formulation: for every `k : Fin K`, pushing forward the uniform
distribution on `seqsWithSum N K i` along the `k`-th projection equals `boltzmannNum hN hK hi`. -/
theorem boltzmannNum_eq_map_proj_uniform {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hi : i ≤ (N - 1) * K) (k : Fin K) :
    (uniformPMF (seqsWithSum N K i) (seqsWithSum_nonempty hN hi)).map (fun v ↦ v k) =
      boltzmannNum hN hK hi := by
  refine PMF.ext fun j ↦ ?_
  rw [PMF.map_apply, tsum_fintype, boltzmannNum_apply_eq_nnomial_div]
  simp_rw [uniformPMF_apply, ← nnomial_eq_card_seqsWithSum]
  trans ∑ v : Fin K → Fin N,
      if seqSum v = i ∧ v k = j then (nnomial N K i : ℝ≥0∞)⁻¹ else 0
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv1 : v k = j <;> by_cases hv2 : seqSum v = i
    · rw [ite_eq_left hv1.symm, ite_eq_left (mem_seqsWithSum_iff.mpr hv2),
        ite_eq_left ⟨hv2, hv1⟩]
    · have hmem : v ∉ seqsWithSum N K i := fun h ↦ hv2 (mem_seqsWithSum_iff.mp h)
      rw [ite_eq_left hv1.symm, ite_eq_right hmem, ite_eq_right (fun h ↦ hv2 h.1)]
    · rw [ite_eq_right (Ne.symm hv1), ite_eq_right (fun h ↦ hv1 h.2)]
    · rw [ite_eq_right (Ne.symm hv1), ite_eq_right (fun h ↦ hv1 h.2)]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_seqsWithSum_proj_eq, nsmul_eq_mul]
    split_ifs with hj
    · rw [div_eq_mul_inv]
    · simp

/-- Eisberg-Resnick numbers example (`N = 4`, `K = 4`, `i = 3`): `boltzmannNum` evaluates on
`0, 1, 2, 3 : Fin 4` to `1 / 2`, `3 / 10`, `3 / 20`, and `1 / 20`. -/
theorem boltzmannNum_eisberg_example :
    boltzmannNum (N := 4) (K := 4) (i := 3) (by omega) (by omega) (by omega) 0 = 1 / 2 ∧
      boltzmannNum (N := 4) (K := 4) (i := 3) (by omega) (by omega) (by omega) 1 = 3 / 10 ∧
      boltzmannNum (N := 4) (K := 4) (i := 3) (by omega) (by omega) (by omega) 2 = 3 / 20 ∧
      boltzmannNum (N := 4) (K := 4) (i := 3) (by omega) (by omega) (by omega) 3 = 1 / 20 := by
  obtain ⟨hnn0, hnn1, hnn2, hnn3, _⟩ := nnomial_four_three_examples
  have hnn4 : nnomial 4 4 3 = 20 := boltzmannMlt_eisberg_example.1
  rw [boltzmannNum_apply_eq_nnomial_div, boltzmannNum_apply_eq_nnomial_div,
    boltzmannNum_apply_eq_nnomial_div, boltzmannNum_apply_eq_nnomial_div]
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_le, Nat.one_le_ofNat, Nat.sub_zero, ↓reduceIte]
  have h2 : ((2 : Fin 4).val ≤ 3) := by decide
  have h3 : ((3 : Fin 4).val ≤ 3) := by decide
  have hv2 : 3 - (2 : Fin 4).val = 1 := by decide
  have hv3 : 3 - (3 : Fin 4).val = 0 := by decide
  simp only [h2, h3, hv2, hv3, ↓reduceIte, show (3 - 1 : ℕ) = 2 by rfl, hnn0, hnn1, hnn2, hnn3,
    hnn4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using ennreal_div_cancel_nat (c := 10) (a := 1) (b := 2) (by decide)
  · simpa using ennreal_div_cancel_nat (c := 2) (a := 3) (b := 10) (by decide)
  · norm_num
  · norm_num

/-- Counterexample witnessing why `boltzmannNum` and its coordinate-projection identity require
`1 ≤ K` and `k : Fin K` (`n < K`) rather than `0 ≤ K` and `n < N`:
1. At `N = 2, K = 0, i = 0`, every multiset in `Sym (Fin 2) 0` has zero multiplicity at every
   level, so the `BoltzmannNumEqn` numerator sum vanishes at every `j : Fin 2` and no probability
   distribution on `Fin 2` can be proportional to it.
2. At `K = 0`, `Fin 0` is empty; at `N = 3, K = 2`, the index `n = 2` satisfies `n < N` yet
   `¬ (n < K)`, so the `n`-th coordinate projection on `Fin K → Fin N` does not exist. -/
theorem boltzmannNumAltProp_counterexample_k_zero_and_out_of_range :
    (∑ φ ∈ multisetsWithSum 2 0 0, multisetCoef φ * φ.val.count 0 = 0 ∧
      ¬ ∃ p : Fin 2 → ℝ, (∀ j, ∃ c : ℝ, p j = c * ∑ φ ∈ multisetsWithSum 2 0 0,
        ((multisetCoef φ * φ.val.count j : ℕ) : ℝ)) ∧ ∑ j, p j = 1) ∧
      IsEmpty (Fin 0) ∧
      (2 < 3 ∧ ¬ (2 < 2)) := by
  have hcount : ∀ j : Fin 2, ∑ φ ∈ multisetsWithSum 2 0 0, multisetCoef φ * φ.val.count j = 0 := by
    intro j
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    have h0 : φ.val = 0 := Multiset.card_eq_zero.mp φ.2
    rw [h0, Multiset.count_zero, Nat.mul_zero]
  refine ⟨⟨hcount 0, ?_⟩, inferInstance, by decide⟩
  rintro ⟨p, hp, hsum⟩
  have hp0 : ∀ j : Fin 2, p j = 0 := by
    intro j
    obtain ⟨c, hc⟩ := hp j
    have hcast :
        ∑ φ ∈ multisetsWithSum 2 0 0, ((multisetCoef φ * φ.val.count j : ℕ) : ℝ) = 0 := by
      exact_mod_cast hcount j
    rw [hc, hcast, mul_zero]
  have hzero : ∑ j : Fin 2, p j = 0 := Finset.sum_eq_zero fun j _ ↦ hp0 j
  linarith

end Papers.arxiv_2507_05719
