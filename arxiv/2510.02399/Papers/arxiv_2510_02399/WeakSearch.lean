module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhan Habib, "Simple Quantum Algorithm for
   Approximate $k$-Mismatch Problem", arXiv:2510.02399 (v1), https://arxiv.org/abs/2510.02399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import Papers.arxiv_2510_02399.AmplitudeAmplification
public import Papers.arxiv_2510_02399.ReversibleGadgets
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Search (Section 5.1)

This module formalizes Subsection 5.1 ("Weak Search"; `main.tex:442-665`) of `arXiv:2510.02399`:

1. **Source Discrepancy Counterexample (`weakSearch_literal_unsquared_counterexample`)**:
   In `main.tex:462`, the hypothesis of Theorem (Weak Search) is literally written without squaring
   the amplitude modulus: `|⟨j, F(j), 0^x | D | j, 0, 0^x⟩| ≥ 2/3`. Because `(2/3)² + (√5/3)² = 1`
   with `√5/3 > 2/3`, the single-qubit rotation `ambiguousDecider` satisfies this literal unsquared
   condition simultaneously for `F ≡ 0` and `F ≡ 1`, so no black-box circuit construction can
   simultaneously achieve accept probability `≤ 1/3` on `F ≡ 0` and `≥ 2/3` on `F ≡ 1`.
2. **Success Boosting and `Weak_Search_Auxiliary` (Algorithm 2, `main.tex:532-546`)**:
   `weakSearchAuxCircuit` prepares uniform `j ∈ [0..2^n - 1]`, runs `r = 18 * (4n + 20) = O(log N)`
   parallel copies of `D`, and computes their majority bit via `cleanReversible` on
   `majorityDeMorganCircuit r`. Hoeffding's inequality (`Cslib.Probability.PMF.pi_sum_*`) bounds
   the boosted error below `exp(-(4n + 20)) ≤ 2^(-(4n + 20))`.
3. **`Weak_Search` (Algorithm 3, `main.tex:566-580`) and Theorem (Weak Search)**
   (`main.tex:459-470`): under the intended probability hypothesis
   (matching the prose at `main.tex:449-457` and application at `main.tex:854-857`),
   `weakSearchCircuit` achieves false-positive probability `≤ 1/9 ≤ 1/3` unconditionally,
   accept probability `≥ 7/9 ≥ 2/3` on `F⁻¹({1, 2})` whenever `F⁻¹({1}) ≠ ∅`,
   `O(√N log N) = Õ(√N)` queries to `D`/`D⁻¹`, and circuit size `Õ(√N) · (D.length + x + n²)`.

## Main definitions

- `Papers.arxiv_2510_02399.ambiguousDecider`: 1-gate counterexample circuit for `main.tex:462`.
- `Papers.arxiv_2510_02399.weakSearchAuxCircuit`: Algorithm 2 (`Weak_Search_Auxiliary`).
- `Papers.arxiv_2510_02399.weakSearchCircuit`: Algorithm 3 (`Weak_Search`).

## Main results

- `Papers.arxiv_2510_02399.weakSearch_literal_unsquared_counterexample`: refutation of the
  literal unsquared amplitude condition in `main.tex:462`.
- `Papers.arxiv_2510_02399.weakSearch`: repaired Theorem (Weak Search) (`main.tex:459-470`).
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib Cslib.Quantum Cslib.Probability Finset Real

/-! ### Part 1: Counterexample to literal unsquared amplitude bound (`main.tex:462`) -/

/-- Basis input state `|j, b, 0^x⟩` on `n + 1 + x` qubits. -/
@[expose] def deciderBasis (n x : ℕ) (j : Fin n → Bool) (b : Bool) : Fin (n + 1 + x) → Bool :=
  fun q ↦
    if h1 : q.val < n then j ⟨q.val, h1⟩
    else if q.val = n then b
    else false

/-- Coordinate of `deciderBasis` in the `n`-bit index register (`q < n`). -/
theorem deciderBasis_apply_lt {n x : ℕ} (j : Fin n → Bool) (b : Bool) (q : Fin (n + 1 + x))
    (hq : q.val < n) :
    deciderBasis n x j b q = j ⟨q.val, hq⟩ := by
  simp [deciderBasis, hq]

/-- Coordinate of `deciderBasis` at the output qubit (`q = n`). -/
theorem deciderBasis_apply_eq {n x : ℕ} (j : Fin n → Bool) (b : Bool) (q : Fin (n + 1 + x))
    (hq : q.val = n) :
    deciderBasis n x j b q = b := by
  simp [deciderBasis, hq]

/-- Coordinate of `deciderBasis` in the `x`-qubit ancilla register (`n < q`). -/
theorem deciderBasis_apply_gt {n x : ℕ} (j : Fin n → Bool) (b : Bool) (q : Fin (n + 1 + x))
    (hq : n < q.val) :
    deciderBasis n x j b q = false := by
  have h1 : ¬q.val < n := by omega
  have h2 : q.val ≠ n := by omega
  simp [deciderBasis, h1, h2]

/-- Single-qubit rotation `R = [[√5/3, -2/3], [2/3, √5/3]]`, satisfying `|R_{00}| = √5/3 > 2/3`
and `|R_{10}| = 2/3 ≥ 2/3` simultaneously. -/
noncomputable def ambiguousGate : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = false ∧ x 0 = false then ((Real.sqrt 5 / 3 : ℝ) : ℂ)
      else if y 0 = false ∧ x 0 = true then ((-2 / 3 : ℝ) : ℂ)
      else if y 0 = true ∧ x 0 = false then ((2 / 3 : ℝ) : ℂ)
      else ((Real.sqrt 5 / 3 : ℝ) : ℂ), by
    have hsq : ((Real.sqrt 5 / 3 : ℝ) : ℂ) * ((Real.sqrt 5 / 3 : ℝ) : ℂ) = 5 / 9 := by
      rw [← Complex.ofReal_mul]
      have hr : Real.sqrt 5 / 3 * (Real.sqrt 5 / 3) = 5 / 9 := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [hr]; norm_num
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
      (fun j : Fin 1 → Bool ↦
        (if y 0 = false ∧ j 0 = false then ((Real.sqrt 5 / 3 : ℝ) : ℂ)
          else if y 0 = false ∧ j 0 = true then ((-2 / 3 : ℝ) : ℂ)
          else if y 0 = true ∧ j 0 = false then ((2 / 3 : ℝ) : ℂ)
          else ((Real.sqrt 5 / 3 : ℝ) : ℂ)) *
        star (if x 0 = false ∧ j 0 = false then ((Real.sqrt 5 / 3 : ℝ) : ℂ)
          else if x 0 = false ∧ j 0 = true then ((-2 / 3 : ℝ) : ℂ)
          else if x 0 = true ∧ j 0 = false then ((2 / 3 : ℝ) : ℂ)
          else ((Real.sqrt 5 / 3 : ℝ) : ℂ)))
      (fun b : Bool ↦
        (if y 0 = false ∧ b = false then ((Real.sqrt 5 / 3 : ℝ) : ℂ)
          else if y 0 = false ∧ b = true then ((-2 / 3 : ℝ) : ℂ)
          else if y 0 = true ∧ b = false then ((2 / 3 : ℝ) : ℂ)
          else ((Real.sqrt 5 / 3 : ℝ) : ℂ)) *
        star (if x 0 = false ∧ b = false then ((Real.sqrt 5 / 3 : ℝ) : ℂ)
          else if x 0 = false ∧ b = true then ((-2 / 3 : ℝ) : ℂ)
          else if x 0 = true ∧ b = false then ((2 / 3 : ℝ) : ℂ)
          else ((Real.sqrt 5 / 3 : ℝ) : ℂ))) fun _ ↦ rfl,
      Fintype.sum_bool,
      if_congr (show (y = x) ↔ y 0 = x 0 from
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
        ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    · have h49 : ((-2 / 3 : ℝ) : ℂ) * ((-2 / 3 : ℝ) : ℂ) = 4 / 9 := by push_cast; ring
      linear_combination hsq + h49
    · push_cast; ring
    · push_cast; ring
    · have h49 : ((2 / 3 : ℝ) : ℂ) * ((2 / 3 : ℝ) : ℂ) = 4 / 9 := by push_cast; ring
      linear_combination hsq + h49⟩

/-- Single-gate circuit applying `ambiguousGate` to the output qubit `n` of `Fin (n + 1 + x)`. -/
noncomputable def ambiguousDecider (n x : ℕ) : Circuit (n + 1 + x) :=
  [⟨1, ambiguousGate, wire1 ⟨n, by omega⟩⟩]

/-- `ambiguousDecider n x` satisfies the literal unsquared amplitude inequality
`‖⟨j, b, 0^x | D | j, 0, 0^x⟩‖ ≥ 2/3` (`main.tex:462`) for **both** `b = false` and `b = true`
simultaneously on every input `j`. -/
theorem ambiguousDecider_satisfies_literal_unsquared (n x : ℕ) (j : Fin n → Bool) (b : Bool) :
    (2 / 3 : ℝ) ≤
      ‖(Circuit.eval (ambiguousDecider n x) (ket (deciderBasis n x j false))).ofLp
        (deciderBasis n x j b)‖ := by
  rw [ambiguousDecider, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ket_apply,
    PlacedGate.matrix_apply]
  have hoff : ∀ q : Fin (n + 1 + x), (¬∃ i : Fin 1, wire1 ⟨n, by omega⟩ i = q) →
      deciderBasis n x j b q = deciderBasis n x j false q := by
    intro q hq
    have hqn : q.val ≠ n := fun h ↦ hq ⟨0, Fin.ext h.symm⟩
    simp [deciderBasis, hqn]
  dsimp only
  split_ifs with hcond
  · have hcomp_in : (deciderBasis n x j false ∘ wire1 ⟨n, by omega⟩) 0 = false := by
      simp [deciderBasis, wire1_apply]
    have hcomp_out : (deciderBasis n x j b ∘ wire1 ⟨n, by omega⟩) 0 = b := by
      simp [deciderBasis, wire1_apply]
    change (2 / 3 : ℝ) ≤
      ‖(ambiguousGate : Matrix _ _ ℂ)
        (deciderBasis n x j b ∘ wire1 ⟨n, by omega⟩)
        (deciderBasis n x j false ∘ wire1 ⟨n, by omega⟩)‖
    simp only [ambiguousGate, Matrix.of_apply, hcomp_in, hcomp_out]
    cases b
    · simp only [and_self, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 5 / 3)]
      have h45 : (2 : ℝ) ≤ Real.sqrt 5 := by
        have : (2 : ℝ) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 5]
      linarith
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte, and_self, Complex.norm_real,
        Real.norm_eq_abs]
      norm_num
  · exact absurd hoff hcond

/-- **Counterexample to the literal unsquared hypothesis in `main.tex:462`**: for any `n, x, y : ℕ`
(in particular every `n ≥ 1`) and any black-box Weak Search construction
`B : Circuit (n + 1 + x) → Circuit (n + 1 + y)`, there is no way for `B` to satisfy the Weak Search
conclusion for all functions `F` compatible with the literal unsquared condition
`‖⟨j, F(j), 0^x | D | j, 0, 0^x⟩‖ ≥ 2/3`. -/
theorem weakSearch_literal_unsquared_counterexample {n x y : ℕ}
    (B : Circuit (n + 1 + x) → Circuit (n + 1 + y)) :
    ¬∀ (F : (Fin n → Bool) → Fin 3) (D : Circuit (n + 1 + x)),
      (∀ j, F j = 0 ∨ F j = 1 →
        (2 / 3 : ℝ) ≤
          ‖(Circuit.eval D (ket (deciderBasis n x j false))).ofLp
            (deciderBasis n x j (F j == 1))‖) →
      ((¬∃ j, F j = 1) ∨
        (2 / 3 : ℝ) ≤ ∑ j ∈ univ.filter (fun j ↦ F j = 1 ∨ F j = 2),
          measureProb (Circuit.run (B D) (zeroBits (n + 1 + y)))
            (univ.filter fun w ↦ (fun i : Fin n ↦ w ⟨i.val, by omega⟩) = j ∧
              w ⟨n, by omega⟩ = true)) ∧
      (∑ j ∈ univ.filter (fun j ↦ F j = 0),
        measureProb (Circuit.run (B D) (zeroBits (n + 1 + y)))
          (univ.filter fun w ↦ (fun i : Fin n ↦ w ⟨i.val, by omega⟩) = j ∧
            w ⟨n, by omega⟩ = true) ≤ 1 / 3) := by
  intro hB
  let D := ambiguousDecider n x
  have hF0 := hB (fun _ ↦ 0) D (fun j _ ↦ by
    simpa using ambiguousDecider_satisfies_literal_unsquared n x j false)
  have hF1 := hB (fun _ ↦ 1) D (fun j _ ↦ by
    simpa using ambiguousDecider_satisfies_literal_unsquared n x j true)
  have hle : ∑ j : Fin n → Bool,
      measureProb (Circuit.run (B D) (zeroBits (n + 1 + y)))
        (univ.filter fun w ↦ (fun i : Fin n ↦ w ⟨i.val, by omega⟩) = j ∧
          w ⟨n, by omega⟩ = true) ≤ 1 / 3 := by
    simpa using hF0.2
  have hex1 : ∃ j : Fin n → Bool, (1 : Fin 3) = 1 := ⟨zeroBits n, rfl⟩
  have hge : (2 / 3 : ℝ) ≤ ∑ j : Fin n → Bool,
      measureProb (Circuit.run (B D) (zeroBits (n + 1 + y)))
        (univ.filter fun w ↦ (fun i : Fin n ↦ w ⟨i.val, by omega⟩) = j ∧
          w ⟨n, by omega⟩ = true) := by
    rcases hF1.1 with hno | hprob
    · exact absurd hex1 hno
    · simpa using hprob
  linarith

/-! ### Part 2: Hoeffding majority-vote boosting (`Success_Boosting`) -/

/-- Number of parallel repetitions for `Success_Boosting`: `r = 18 * (4 * n + 20) = O(n)`. -/
@[expose] def boostReps (n : ℕ) : ℕ := 18 * (4 * n + 20)

/-- Hoeffding upper bound on majority error for `r` i.i.d. quantum runs of `D`:
if the output bit `b` is `true` with probability `p ≥ 2/3` (resp. `≤ 1/3`), then the majority
of `r` independent runs fails with probability at most `exp (-r / 18)`. -/
private theorem hoeffding_majority_upper {w r : ℕ} (D : Circuit w) (x : Fin w → Bool)
    (outWire : Fin w)
    (hp : measureProb (Circuit.run D x) (univ.filter fun y ↦ y outWire = true) ≤ 1 / 3) :
    ∑ ω ∈ univ.filter (fun ω : Fin r → Fin w → Bool ↦
        Cslib.majority r (fun k ↦ ω k outWire) = true),
      ∏ k : Fin r, ‖(Circuit.run D x).ofLp (ω k)‖ ^ 2 ≤ Real.exp (-(r : ℝ) / 18) := by
  let μ : PMF (Fin w → Bool) := Circuit.measure D x
  let pFam : Fin r → PMF (Fin w → Bool) := fun _ ↦ μ
  let score : Fin r → (Fin w → Bool) → ℝ := fun _ y ↦ if y outWire then 1 else 0
  have hscore : ∀ i a, a ∈ (pFam i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := fun _ a _ ↦ by
    simp only [score]; cases a outWire <;> simp
  have hmean_i (i : Fin r) :
      ∑ a : Fin w → Bool, (pFam i a).toReal * score i a =
        measureProb (Circuit.run D x) (univ.filter fun y ↦ y outWire = true) := by
    simp only [pFam, μ, Circuit.measure_apply, score, mul_ite, mul_one, mul_zero, ← sum_filter,
      measureProb]
    refine sum_congr rfl fun a _ ↦ ?_
    exact ENNReal.toReal_ofReal (by positivity)
  have hhoeff := PMF.pi_sum_ge_mean_add_card_mul pFam score hscore (γ := 1 / 6) (by norm_num)
  have hexp : -2 * (Fintype.card (Fin r) : ℝ) * (1 / 6 : ℝ) ^ 2 = -(r : ℝ) / 18 := by
    simp only [Fintype.card_fin]; ring
  rw [hexp] at hhoeff
  -- Connect our finite sum to `(PMF.pi pFam).toOuterMeasure`
  let S : Finset (Fin r → Fin w → Bool) :=
    univ.filter fun ω ↦ Cslib.majority r (fun k ↦ ω k outWire) = true
  have hsub : (↑S : Set (Fin r → Fin w → Bool)) ⊆
      {ω | (∑ i : Fin r, ∑ a, (pFam i a).toReal * score i a) + Fintype.card (Fin r) * (1 / 6 : ℝ) ≤
        ∑ i : Fin r, score i (ω i)} := by
    intro ω hω
    have hmaj : Cslib.majority r (fun k ↦ ω k outWire) = true := (mem_filter.mp hω).2
    have hwt : (r + 1) / 2 ≤ BitString.weight (fun k : Fin r ↦ ω k outWire) := by
      simpa [Cslib.majority, Cslib.threshold] using hmaj
    have hsum_eq :
        ∑ i : Fin r, score i (ω i) = (BitString.weight (fun k : Fin r ↦ ω k outWire) : ℝ) := by
      rw [BitString.weight, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [score]; cases ω k outWire <;> simp
    simp only [Set.mem_ofPred_eq, hmean_i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      hsum_eq]
    have hwt_r : (r : ℝ) / 2 ≤ (BitString.weight (fun k : Fin r ↦ ω k outWire) : ℝ) := by
      have h2 : r ≤ 2 * ((r + 1) / 2) := by omega
      have : (r : ℝ) ≤ 2 * ((BitString.weight (fun k : Fin r ↦ ω k outWire) : ℝ)) := by
        exact_mod_cast le_trans h2 (Nat.mul_le_mul_left 2 hwt)
      linarith
    nlinarith
  have hprob_eq :
      ((PMF.pi pFam).toOuterMeasure (↑S)).toReal =
        ∑ ω ∈ S, ∏ k : Fin r, ‖(Circuit.run D x).ofLp (ω k)‖ ^ 2 := by
    rw [PMF.toOuterMeasure_apply_finset]
    have hterm (ω : Fin r → Fin w → Bool) :
        PMF.pi pFam ω = ENNReal.ofReal (∏ k : Fin r, ‖(Circuit.run D x).ofLp (ω k)‖ ^ 2) := by
      simp only [PMF.pi_apply, pFam, μ, Circuit.measure_apply]
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ prod_nonneg fun _ _ ↦ by positivity),
      ENNReal.toReal_ofReal (sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by positivity)]
  rw [← hprob_eq]
  let E : Set (Fin r → Fin w → Bool) :=
    {ω | (∑ i : Fin r, ∑ a, (pFam i a).toReal * score i a) +
      Fintype.card (Fin r) * (1 / 6 : ℝ) ≤ ∑ i : Fin r, score i (ω i)}
  have hmono : (PMF.pi pFam).toOuterMeasure (↑S) ≤ (PMF.pi pFam).toOuterMeasure E :=
    (PMF.pi pFam).toOuterMeasure.mono hsub
  have hne_top : (PMF.pi pFam).toOuterMeasure E ≠ ⊤ :=
    Cslib.Probability.PMF.toOuterMeasure_ne_top (PMF.pi pFam) E
  exact (ENNReal.toReal_mono hne_top hmono).trans hhoeff

private theorem hoeffding_majority_lower {w r : ℕ} (D : Circuit w) (x : Fin w → Bool)
    (outWire : Fin w)
    (hp : 2 / 3 ≤ measureProb (Circuit.run D x) (univ.filter fun y ↦ y outWire = true)) :
    ∑ ω ∈ univ.filter (fun ω : Fin r → Fin w → Bool ↦
        Cslib.majority r (fun k ↦ ω k outWire) = false),
      ∏ k : Fin r, ‖(Circuit.run D x).ofLp (ω k)‖ ^ 2 ≤ Real.exp (-(r : ℝ) / 18) := by
  let μ : PMF (Fin w → Bool) := Circuit.measure D x
  let pFam : Fin r → PMF (Fin w → Bool) := fun _ ↦ μ
  let score : Fin r → (Fin w → Bool) → ℝ := fun _ y ↦ if y outWire then 1 else 0
  have hscore : ∀ i a, a ∈ (pFam i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := fun _ a _ ↦ by
    simp only [score]; cases a outWire <;> simp
  have hmean_i (i : Fin r) :
      ∑ a : Fin w → Bool, (pFam i a).toReal * score i a =
        measureProb (Circuit.run D x) (univ.filter fun y ↦ y outWire = true) := by
    simp only [pFam, μ, Circuit.measure_apply, score, mul_ite, mul_one, mul_zero, ← sum_filter,
      measureProb]
    refine sum_congr rfl fun a _ ↦ ENNReal.toReal_ofReal (by positivity)
  have hhoeff := PMF.pi_sum_le_mean_sub_card_mul pFam score hscore (γ := 1 / 6) (by norm_num)
  have hexp : -2 * (Fintype.card (Fin r) : ℝ) * (1 / 6 : ℝ) ^ 2 = -(r : ℝ) / 18 := by
    simp only [Fintype.card_fin]; ring
  rw [hexp] at hhoeff
  let S : Finset (Fin r → Fin w → Bool) :=
    univ.filter fun ω ↦ Cslib.majority r (fun k ↦ ω k outWire) = false
  have hsub : (↑S : Set (Fin r → Fin w → Bool)) ⊆
      {ω | ∑ i : Fin r, score i (ω i) ≤
        (∑ i : Fin r, ∑ a, (pFam i a).toReal * score i a) -
          Fintype.card (Fin r) * (1 / 6 : ℝ)} := by
    intro ω hω
    have hmaj : Cslib.majority r (fun k ↦ ω k outWire) = false := (mem_filter.mp hω).2
    have hwt : BitString.weight (fun k : Fin r ↦ ω k outWire) ≤ r / 2 := by
      have : BitString.weight (fun k : Fin r ↦ ω k outWire) < (r + 1) / 2 := by
        simpa [Cslib.majority, Cslib.threshold] using hmaj
      omega
    have hsum_eq :
        ∑ i : Fin r, score i (ω i) = (BitString.weight (fun k : Fin r ↦ ω k outWire) : ℝ) := by
      rw [BitString.weight, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [score]; cases ω k outWire <;> simp
    simp only [Set.mem_ofPred_eq, hmean_i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      hsum_eq]
    have hwt_r : (BitString.weight (fun k : Fin r ↦ ω k outWire) : ℝ) ≤ (r : ℝ) / 2 := by
      have h2 : 2 * BitString.weight (fun k : Fin r ↦ ω k outWire) ≤ r := by omega
      have : 2 * (BitString.weight (fun k : Fin r ↦ ω k outWire) : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast h2
      linarith
    nlinarith
  have hprob_eq :
      ((PMF.pi pFam).toOuterMeasure (↑S)).toReal =
        ∑ ω ∈ S, ∏ k : Fin r, ‖(Circuit.run D x).ofLp (ω k)‖ ^ 2 := by
    rw [PMF.toOuterMeasure_apply_finset]
    have hterm (ω : Fin r → Fin w → Bool) :
        PMF.pi pFam ω = ENNReal.ofReal (∏ k : Fin r, ‖(Circuit.run D x).ofLp (ω k)‖ ^ 2) := by
      simp only [PMF.pi_apply, pFam, μ, Circuit.measure_apply]
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ prod_nonneg fun _ _ ↦ by positivity),
      ENNReal.toReal_ofReal (sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by positivity)]
  rw [← hprob_eq]
  let E : Set (Fin r → Fin w → Bool) :=
    {ω | ∑ i : Fin r, score i (ω i) ≤
      (∑ i : Fin r, ∑ a, (pFam i a).toReal * score i a) - Fintype.card (Fin r) * (1 / 6 : ℝ)}
  have hmono : (PMF.pi pFam).toOuterMeasure (↑S) ≤ (PMF.pi pFam).toOuterMeasure E :=
    (PMF.pi pFam).toOuterMeasure.mono hsub
  have hne_top : (PMF.pi pFam).toOuterMeasure E ≠ ⊤ :=
    Cslib.Probability.PMF.toOuterMeasure_ne_top (PMF.pi pFam) E
  exact (ENNReal.toReal_mono hne_top hmono).trans hhoeff

/-! ### Part 3: Algorithm 2 (`Weak_Search_Auxiliary`, `main.tex:538-546`) -/

/-- Total qubit width of `Weak_Search_Auxiliary` for `n` index bits and `x` decider ancillas. -/
@[expose] noncomputable def weakAuxWidth (n x : ℕ) : ℕ :=
  n + 1 + boostReps n * (n + 1 + x) + ((majorityDeMorganCircuit (boostReps n)).size + 1)

/-- Index register `j : Fin n` of `weakSearchAuxCircuit`. -/
noncomputable def weakAuxRegJ (n x : ℕ) : Fin n ↪ Fin (weakAuxWidth n x) :=
  blockEmb 0 (by unfold weakAuxWidth; omega)

/-- Output bit wire `b` of `weakSearchAuxCircuit` (wire `n`). -/
noncomputable def weakAuxOutBit (n x : ℕ) : Fin (weakAuxWidth n x) :=
  ⟨n, by unfold weakAuxWidth; omega⟩

/-- Block embedding of the `k`-th parallel copy of `D` inside `weakSearchAuxCircuit`. -/
noncomputable def weakAuxCopy (n x : ℕ) (k : Fin (boostReps n)) :
    Fin (n + 1 + x) ↪ Fin (weakAuxWidth n x) :=
  blockEmb (n + 1 + k.val * (n + 1 + x)) (by
    have hk : k.val + 1 ≤ boostReps n := k.isLt
    unfold weakAuxWidth; nlinarith)

/-- Output-bit wire of the `k`-th parallel copy of `D`. -/
private noncomputable def weakAuxCopyOut (n x : ℕ) :
    Fin (boostReps n) ↪ Fin (weakAuxWidth n x) where
  toFun k := weakAuxCopy n x k ⟨n, by omega⟩
  inj' k₁ k₂ h := by
    have hval := congrArg Fin.val h
    simp only [weakAuxCopy, blockEmb_apply_val] at hval
    have hpos : 0 < n + 1 + x := by omega
    have hmul : k₁.val * (n + 1 + x) = k₂.val * (n + 1 + x) := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos hmul)

/-- Ancilla wires for `cleanReversible (majorityDeMorganCircuit (boostReps n))`. -/
private noncomputable def weakAuxMajAnc (n x : ℕ) :
    Fin ((majorityDeMorganCircuit (boostReps n)).size + 1) ↪ Fin (weakAuxWidth n x) :=
  blockEmb (n + 1 + boostReps n * (n + 1 + x)) (by unfold weakAuxWidth; omega)

private noncomputable def weakSearchStageMaj (n x : ℕ) : Circuit (weakAuxWidth n x) :=
  let r := boostReps n
  cleanReversible (majorityDeMorganCircuit r) (weakAuxCopyOut n x) (wire1 (weakAuxOutBit n x))
    (weakAuxMajAnc n x)
    (fun k _ h ↦ by
      have := congrArg Fin.val h; simp [weakAuxCopyOut, weakAuxCopy, weakAuxOutBit] at this)
    (fun k a h ↦ by
      have hk : k.val + 1 ≤ r := k.isLt
      have := congrArg Fin.val h
      simp only [weakAuxCopyOut, Function.Embedding.coeFn_mk, weakAuxCopy, weakAuxMajAnc,
        blockEmb_apply_val] at this
      nlinarith)
    (fun _ a h ↦ by have := congrArg Fin.val h; simp [weakAuxOutBit, weakAuxMajAnc] at this; omega)

/-- **Algorithm 2 (`Weak_Search_Auxiliary`, `main.tex:538-546`)**:
prepares uniform `j ∈ [0..2^n - 1]`, copies `j` into `r = boostReps n` parallel registers,
applies `D` on each copy, and computes the majority bit `b` onto `weakAuxOutBit n x`. -/
noncomputable def weakSearchAuxCircuit (n x : ℕ) (D : Circuit (n + 1 + x)) :
    Circuit (weakAuxWidth n x) :=
  let r := boostReps n
  let copyIdx : Fin r → Fin n ↪ Fin (weakAuxWidth n x) := fun k ↦
    (blockEmb 0 (by omega : 0 + n ≤ n + 1 + x)).trans (weakAuxCopy n x k)
  let stageH := hadamardLayer (weakAuxRegJ n x)
  let stageCopy := (List.finRange r).flatMap fun k ↦
    cnotCopy (weakAuxRegJ n x) (copyIdx k) (fun i l h ↦ by
      have := congrArg Fin.val h
      simp [weakAuxRegJ, copyIdx, weakAuxCopy] at this; omega)
  let stageD := (List.finRange r).flatMap fun k ↦ D.mapWires (weakAuxCopy n x k)
  stageH ++ stageCopy ++ stageD ++ weakSearchStageMaj n x

/-- Gate count bound for `weakSearchAuxCircuit`. -/
theorem length_weakSearchAuxCircuit_le (n x : ℕ) (D : Circuit (n + 1 + x)) :
    (weakSearchAuxCircuit n x D).length ≤
      boostReps n * (D.length + n) + n + 6 * (2 + boostReps n * (2 * (boostReps n + 2))) + 1 := by
  unfold weakSearchAuxCircuit
  simp only [List.length_append, length_hadamardLayer, List.length_flatMap, length_cnotCopy,
    length_mapWires, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
  have hmaj : (weakSearchStageMaj n x).length ≤
      6 * (2 + boostReps n * (2 * (boostReps n + 2))) + 1 := by
    unfold weakSearchStageMaj
    dsimp only
    have h := length_cleanReversible_le (majorityDeMorganCircuit (boostReps n))
      (weakAuxCopyOut n x) (wire1 (weakAuxOutBit n x)) (weakAuxMajAnc n x)
      (fun k _ h ↦ by
        have := congrArg Fin.val h; simp [weakAuxCopyOut, weakAuxCopy, weakAuxOutBit] at this)
      (fun k a h ↦ by
        have hk : k.val + 1 ≤ boostReps n := k.isLt
        have := congrArg Fin.val h
        simp only [weakAuxCopyOut, Function.Embedding.coeFn_mk, weakAuxCopy, weakAuxMajAnc,
          blockEmb_apply_val] at this
        nlinarith)
      (fun _ a h ↦ by
        have := congrArg Fin.val h; simp [weakAuxOutBit, weakAuxMajAnc] at this; omega)
    have hmsize := size_majorityDeMorganCircuit_le (boostReps n)
    omega
  nlinarith

/-- Exact marginal probability of `(j, b)` in `weakSearchAuxCircuit n x D`:
equals `(1 / 2^n)` times the probability that `boostReps n` i.i.d. runs of `D` on `|j, 0, 0^x⟩`
have majority output equal to `b`. -/
theorem measureProb_weakSearchAuxCircuit_jb (n x : ℕ) (D : Circuit (n + 1 + x))
    (j : Fin n → Bool) (b : Bool) :
    measureProb (Circuit.run (weakSearchAuxCircuit n x D) (zeroBits (weakAuxWidth n x)))
        (univ.filter fun w ↦ w ∘ weakAuxRegJ n x = j ∧ w (weakAuxOutBit n x) = b) =
      (2 ^ n : ℝ)⁻¹ *
        ∑ ω ∈ univ.filter (fun ω : Fin (boostReps n) → Fin (n + 1 + x) → Bool ↦
            Cslib.majority (boostReps n) (fun k ↦ ω k ⟨n, by omega⟩) = b),
          ∏ k : Fin (boostReps n),
            ‖(Circuit.run D (deciderBasis n x j false)).ofLp (ω k)‖ ^ 2 := by
  let r := boostReps n
  let W := weakAuxWidth n x
  let dW := n + 1 + x
  let copyIdx : Fin r → Fin n ↪ Fin W := fun k ↦
    (blockEmb 0 (by omega : 0 + n ≤ dW)).trans (weakAuxCopy n x k)
  let pack : (Fin n → Bool) × (Fin r → Fin dW → Bool) → (Fin W → Bool) :=
    fun ⟨j', ω⟩ q ↦
      if h1 : q.val < n then j' ⟨q.val, h1⟩
      else if h2 : q.val = n then false
      else if h3 : q.val < n + 1 + r * dW then
        ω ⟨(q.val - (n + 1)) / dW, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
          ⟨(q.val - (n + 1)) % dW, Nat.mod_lt _ (by omega)⟩
      else false
  have hpack_J (j' : Fin n → Bool) (ω : Fin r → Fin dW → Bool) :
      pack (j', ω) ∘ weakAuxRegJ n x = j' := by
    ext i; simp [pack, weakAuxRegJ, i.isLt]
  have hpack_B (j' : Fin n → Bool) (ω : Fin r → Fin dW → Bool) :
      pack (j', ω) (weakAuxOutBit n x) = false := by
    simp [pack, weakAuxOutBit]
  have hpack_copy (j' : Fin n → Bool) (ω : Fin r → Fin dW → Bool) (k : Fin r) :
      pack (j', ω) ∘ weakAuxCopy n x k = ω k := by
    ext i
    have hk : k.val + 1 ≤ r := k.isLt
    have hi : i.val < dW := i.isLt
    have h1 : ¬(i.val + (n + 1 + k.val * dW) < n) := by omega
    have h2 : ¬(i.val + (n + 1 + k.val * dW) = n) := by omega
    have h3 : i.val + (n + 1 + k.val * dW) < n + 1 + r * dW := by nlinarith
    have hsub : i.val + (n + 1 + k.val * dW) - (n + 1) = i.val + k.val * dW := by omega
    have hdiv : (i.val + k.val * dW) / dW = k.val := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
    have hmod : (i.val + k.val * dW) % dW = i.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    change pack (j', ω) ⟨i.val + (n + 1 + k.val * dW), _⟩ = ω k i
    dsimp only [pack]
    simp only [h1, h2, h3, ↓reduceDIte, hsub, hdiv, hmod, Fin.eta]
  have hpack_anc (j' : Fin n → Bool) (ω : Fin r → Fin dW → Bool)
      (a : Fin ((majorityDeMorganCircuit r).size + 1)) :
      pack (j', ω) (weakAuxMajAnc n x a) = false := by
    have h1 : ¬(a.val + (n + 1 + r * dW) < n) := by omega
    have h2 : ¬(a.val + (n + 1 + r * dW) = n) := by omega
    have h3 : ¬(a.val + (n + 1 + r * dW) < n + 1 + r * dW) := by omega
    change pack (j', ω) ⟨a.val + (n + 1 + r * dW), _⟩ = false
    dsimp only [pack]
    simp only [h1, h2, h3, ↓reduceDIte]
  have hpack_inj : Function.Injective pack := by
    rintro ⟨j₁, ω₁⟩ ⟨j₂, ω₂⟩ h
    have hj : j₁ = j₂ := by rw [← hpack_J j₁ ω₁, ← hpack_J j₂ ω₂, h]
    have hω : ω₁ = ω₂ := funext fun k ↦ by
      rw [← hpack_copy j₁ ω₁ k, ← hpack_copy j₂ ω₂ k, h]
    subst hj; subst hω; rfl
  -- Stage 1+2+3 produces exact superposition `∑ (j', ω), amp(j', ω) • ket (pack (j', ω))`
  let amp : (Fin n → Bool) × (Fin r → Fin dW → Bool) → ℂ :=
    fun ⟨j', ω⟩ ↦
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        ∏ k : Fin r, (Circuit.run D (deciderBasis n x j' false)).ofLp (ω k)
  have hcopy_disj (k : Fin r) (i l : Fin n) : weakAuxRegJ n x i ≠ copyIdx k l := by
    intro h; have := congrArg Fin.val h; simp [weakAuxRegJ, copyIdx, weakAuxCopy] at this; omega
  let stage123 : Circuit W :=
    hadamardLayer (weakAuxRegJ n x) ++
      ((List.finRange r).flatMap fun k ↦ cnotCopy (weakAuxRegJ n x) (copyIdx k) (hcopy_disj k)) ++
      ((List.finRange r).flatMap fun k ↦ D.mapWires (weakAuxCopy n x k))
  have hstage123 :
      Circuit.eval stage123 (ket (zeroBits W)) = ∑ u, amp u • ket (pack u) := by
    -- Stage 2: copying `j'` into all `r` copies gives
    -- `pack (j', fun _ ↦ deciderBasis n x j' false)`
    have hcopy_ket (j' : Fin n → Bool) :
        Circuit.eval ((List.finRange r).flatMap fun k ↦
            cnotCopy (weakAuxRegJ n x) (copyIdx k) (hcopy_disj k))
            (ket (glue (weakAuxRegJ n x) j' (zeroBits W))) =
          ket (pack (j', fun _ ↦ deciderBasis n x j' false)) := by
      have hpre (t : ℕ) (ht : t ≤ r) :
          Circuit.eval
              (((List.finRange r).take t).flatMap fun k ↦
                cnotCopy (weakAuxRegJ n x) (copyIdx k) (hcopy_disj k))
              (ket (glue (weakAuxRegJ n x) j' (zeroBits W))) =
            ket (pack (j', fun k ↦
              if k.val < t then deciderBasis n x j' false else zeroBits dW)) := by
        induction t with
        | zero =>
          simp only [List.take_zero, List.flatMap_nil, Circuit.eval_nil]
          congr 1; ext q
          by_cases hq : q.val < n
          · have hqJ : q = weakAuxRegJ n x ⟨q.val, hq⟩ := Fin.ext (by simp [weakAuxRegJ])
            rw [hqJ, glue_apply_emb]; simp [pack, weakAuxRegJ, hq]
          · rw [glue_of_not (weakAuxRegJ n x) _ _ (fun i h ↦ hq (by rw [← h]; simp [weakAuxRegJ]))]
            simp only [zeroBits_apply, pack, hq, ↓reduceDIte]
            split_ifs with h2 h3 h4
            · rfl
            · exact absurd h4 (Nat.not_lt_zero _)
            · rfl
            · rfl
        | succ t ih =>
          let k0 : Fin r := ⟨t, ht⟩
          have htake : (List.finRange r).take (t + 1) = (List.finRange r).take t ++ [k0] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
            rfl
          rw [htake, List.flatMap_append, List.flatMap_singleton, Circuit.eval_append,
            ih (by omega), eval_cnotCopy_ket]
          congr 1; ext q
          by_cases hqk : ∃ i : Fin n, copyIdx k0 i = q
          · obtain ⟨i, rfl⟩ := hqk
            rw [glue_apply_emb (copyIdx k0)]
            have h1 :
                pack (j', fun k ↦ if k.val < t then deciderBasis n x j' false else zeroBits dW)
                  (copyIdx k0 i) = false := by
              have hc := congrFun (hpack_copy j'
                (fun k ↦ if k.val < t then deciderBasis n x j' false else zeroBits dW) k0)
                ⟨i.val, by omega⟩
              simp only [Function.comp_apply] at hc
              rw [show copyIdx k0 i = weakAuxCopy n x k0 ⟨i.val, by omega⟩ from rfl, hc]
              simp [k0]
            have h2 :
                pack (j', fun k ↦ if k.val < t then deciderBasis n x j' false else zeroBits dW)
                  (weakAuxRegJ n x i) = j' i := by
              simpa only [Function.comp_apply] using congrFun (hpack_J j'
                (fun k ↦ if k.val < t then deciderBasis n x j' false else zeroBits dW)) i
            rw [h1, h2, Bool.false_xor]
            have hc := congrFun (hpack_copy j'
              (fun k ↦ if k.val < t + 1 then deciderBasis n x j' false else zeroBits dW) k0)
              ⟨i.val, by omega⟩
            simp only [Function.comp_apply] at hc
            rw [show copyIdx k0 i = weakAuxCopy n x k0 ⟨i.val, by omega⟩ from rfl, hc]
            simp [k0, deciderBasis, i.isLt]
          · rw [glue_of_not (copyIdx k0) _ _ (forall_not_of_not_exists hqk)]
            by_cases h1 : q.val < n
            · simp [pack, h1]
            · by_cases h2 : q.val = n
              · simp [pack, h2]
              · by_cases h3 : q.val < n + 1 + r * dW
                · simp only [pack, h1, h2, h3, ↓reduceDIte]
                  have hne_div : (q.val - (n + 1)) / dW ≠ t ∨ n ≤ (q.val - (n + 1)) % dW := by
                    by_contra hcon
                    push Not at hcon
                    apply hqk
                    refine ⟨⟨(q.val - (n + 1)) % dW, hcon.2⟩, ?_⟩
                    ext
                    simp only [copyIdx, Function.Embedding.trans_apply, blockEmb_apply_val,
                      weakAuxCopy, k0, add_zero]
                    have := Nat.div_add_mod (q.val - (n + 1)) dW
                    rw [hcon.1, mul_comm] at this
                    dsimp only [dW] at this ⊢
                    omega
                  rcases hne_div with hne | hge
                  · have hiff :
                        (q.val - (n + 1)) / dW < t ↔ (q.val - (n + 1)) / dW < t + 1 := by omega
                    simp [hiff]
                  · split_ifs <;>
                      simp [deciderBasis, (show ¬(q.val - (n + 1)) % dW < n by omega)]
                · simp [pack, h1, h2, h3]
      have hr := hpre r le_rfl
      rw [List.take_of_length_le (by simp)] at hr
      simpa only [Fin.is_lt, ↓reduceIte] using hr
    -- Stage 3: `r` disjoint copies of `D` via `Circuit.matrix_flatMap_mapWires`
    let L : List (Fin dW ↪ Fin W) := (List.finRange r).map (weakAuxCopy n x)
    have hflat : ((List.finRange r).flatMap fun k ↦ D.mapWires (weakAuxCopy n x k)) =
        L.flatMap (Circuit.mapWires · D) := by simp [L, List.flatMap_map]
    have hpair : L.Pairwise fun e e' ↦ ∀ i i', e i ≠ e' i' := by
      simp only [L, List.pairwise_map]
      refine List.Pairwise.imp (fun {k₁ k₂ : Fin r} (hne : k₁ ≠ k₂) i₁ i₂ heq ↦ ?_)
        (List.nodup_finRange r)
      have hval := congrArg Fin.val heq
      simp only [weakAuxCopy, blockEmb_apply_val] at hval
      have hdiv : (i₁.val + k₁.val * dW) / dW = (i₂.val + k₂.val * dW) / dW := by
        congr 1; dsimp only [dW]; omega
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt i₁.isLt, Nat.div_eq_of_lt i₂.isLt, zero_add, zero_add] at hdiv
      exact hne (Fin.ext hdiv)
    ext y
    rw [Circuit.eval_append, Circuit.eval_append,
      eval_hadamardLayer_ket_zero (weakAuxRegJ n x) (fun _ ↦ rfl), map_smul, map_sum]
    simp_rw [hcopy_ket]
    rw [map_smul, map_sum, hflat]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Circuit.eval_ket_apply, Circuit.matrix_flatMap_mapWires D L hpair, ket_apply]
    by_cases hvalid : y (weakAuxOutBit n x) = false ∧
        ∀ a : Fin ((majorityDeMorganCircuit r).size + 1), y (weakAuxMajAnc n x a) = false
    · let uY : (Fin n → Bool) × (Fin r → Fin dW → Bool) :=
        (y ∘ weakAuxRegJ n x, fun k ↦ y ∘ weakAuxCopy n x k)
      have hy_eq : y = pack uY := by
        ext q
        by_cases h1 : q.val < n
        · simp only [pack, uY, h1, ↓reduceDIte, Function.comp_apply]
          exact congrArg y (Fin.ext (by simp [weakAuxRegJ]))
        · by_cases h2 : q.val = n
          · have hq : q = weakAuxOutBit n x := Fin.ext h2
            rw [hq, hvalid.1]; simp [pack, weakAuxOutBit]
          · by_cases h3 : q.val < n + 1 + r * dW
            · let k : Fin r :=
                ⟨(q.val - (n + 1)) / dW, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
              let i : Fin dW := ⟨(q.val - (n + 1)) % dW, Nat.mod_lt _ (by omega)⟩
              have hq : q = weakAuxCopy n x k i := Fin.ext <| by
                simp only [weakAuxCopy, blockEmb_apply_val, k, i]
                have := Nat.div_add_mod (q.val - (n + 1)) dW
                rw [mul_comm] at this
                dsimp only [dW] at this ⊢; omega
              simp only [pack, h1, h2, h3, ↓reduceDIte, uY, Function.comp_apply]
              exact congrArg y hq
            · let a : Fin ((majorityDeMorganCircuit r).size + 1) :=
                ⟨q.val - (n + 1 + r * dW), by
                  have := q.isLt; dsimp only [W, weakAuxWidth, r, dW] at this h3 ⊢; omega⟩
              have hq : q = weakAuxMajAnc n x a := Fin.ext <| by
                simp only [weakAuxMajAnc, blockEmb_apply_val, a]
                dsimp only [r, dW] at h3 ⊢; omega
              rw [hq, hvalid.2 a, hpack_anc uY.1 uY.2 a]
      rw [sum_eq_single uY]
      · simp only [hy_eq, ↓reduceIte, mul_one]
        rw [sum_eq_single uY.1]
        · have hoff : ∀ q, (∀ e ∈ L, ∀ i, e i ≠ q) →
              pack uY q = pack (uY.1, fun _ ↦ deciderBasis n x uY.1 false) q := by
            intro q hq
            by_cases h1 : q.val < n
            · simp [pack, h1]
            · by_cases h2 : q.val = n
              · simp [pack, h2]
              · by_cases h3 : q.val < n + 1 + r * dW
                · exfalso
                  let k : Fin r := ⟨(q.val - (n + 1)) / dW,
                    Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
                  let i : Fin dW := ⟨(q.val - (n + 1)) % dW, Nat.mod_lt _ (by omega)⟩
                  refine hq (weakAuxCopy n x k) (List.mem_map_of_mem (List.mem_finRange k)) i ?_
                  ext; simp only [weakAuxCopy, blockEmb_apply_val, k, i]
                  have := Nat.div_add_mod (q.val - (n + 1)) dW
                  rw [mul_comm] at this
                  dsimp only [dW] at this ⊢; omega
                · simp [pack, h1, h2, h3]
          split_ifs with hcond
          · have hprod :
                (L.map fun e : Fin dW ↪ Fin W ↦
                  (Circuit.matrix D : Matrix _ _ ℂ) (pack uY ∘ e)
                    (pack (uY.1, fun _ ↦ deciderBasis n x uY.1 false) ∘ e)).prod =
                ∏ k : Fin r, (Circuit.run D (deciderBasis n x uY.1 false)).ofLp (uY.2 k) := by
              simp only [L, List.map_map, Function.comp_def]
              rw [← List.ofFn_eq_map, List.prod_ofFn]
              refine prod_congr rfl fun k _ ↦ ?_
              change (Circuit.matrix D : Matrix _ _ ℂ) (pack uY ∘ weakAuxCopy n x k)
                (pack (uY.1, fun _ ↦ deciderBasis n x uY.1 false) ∘ weakAuxCopy n x k) = _
              rw [hpack_copy uY.1 uY.2 k,
                hpack_copy uY.1 (fun _ ↦ deciderBasis n x uY.1 false) k, ← Circuit.eval_ket_apply]
              rfl
            rw [hprod]
          · exact absurd hoff hcond
        · intro j' _ hj'
          split_ifs with h
          · exfalso
            apply hj'; ext i
            have hnotL : ∀ e ∈ L, ∀ l, e l ≠ weakAuxRegJ n x i := by
              intro e he l hl
              simp only [L, List.mem_map] at he; obtain ⟨k, _, rfl⟩ := he
              have := congrArg Fin.val hl; simp [weakAuxCopy, weakAuxRegJ] at this; omega
            have hi := h (weakAuxRegJ n x i) hnotL
            simpa only [← Function.comp_apply (f := pack _), hpack_J] using hi.symm
          · rfl
        · intro h; exact absurd (mem_univ _) h
      · intro u _ hu
        have : y ≠ pack u := fun h ↦ hu (hpack_inj (hy_eq.symm.trans h)).symm
        simp [this]
      · intro h; exact absurd (mem_univ _) h
    · have hne (u : (Fin n → Bool) × (Fin r → Fin dW → Bool)) : y ≠ pack u := by
        intro h; apply hvalid
        exact ⟨by rw [h, hpack_B], fun a ↦ by rw [h, hpack_anc]⟩
      conv_rhs => rw [sum_eq_zero fun u _ ↦ by simp [hne u]]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun j' _ ↦ ?_)
      split_ifs with h
      · exfalso
        apply hvalid
        refine ⟨?_, fun a ↦ ?_⟩
        · have hnotL : ∀ e ∈ L, ∀ l, e l ≠ weakAuxOutBit n x := by
            intro e he l hl; simp only [L, List.mem_map] at he; obtain ⟨k, _, rfl⟩ := he
            have := congrArg Fin.val hl; simp [weakAuxCopy, weakAuxOutBit] at this; omega
          rw [h (weakAuxOutBit n x) hnotL]
          exact hpack_B j' (fun _ ↦ deciderBasis n x j' false)
        · have hnotL : ∀ e ∈ L, ∀ l, e l ≠ weakAuxMajAnc n x a := by
            intro e he l hl; simp only [L, List.mem_map] at he; obtain ⟨k, _, rfl⟩ := he
            have hk : k.val + 1 ≤ r := k.isLt; have hl' : l.val < dW := l.isLt
            have := congrArg Fin.val hl
            simp only [weakAuxCopy, weakAuxMajAnc, blockEmb_apply_val] at this
            dsimp only [r, dW] at hk hl'; nlinarith
          rw [h (weakAuxMajAnc n x a) hnotL]
          exact hpack_anc j' (fun _ ↦ deciderBasis n x j' false) a
      · rfl
  have hmaj_ket (u : (Fin n → Bool) × (Fin r → Fin dW → Bool)) :
      Circuit.eval (weakSearchStageMaj n x) (ket (pack u)) =
        ket (Function.update (pack u) (weakAuxOutBit n x)
          (Cslib.majority r (fun k ↦ u.2 k ⟨n, by omega⟩))) := by
    rw [weakSearchStageMaj, eval_cleanReversible_ket _ _ _ _ _ _ _ (hpack_anc u.1 u.2)]
    congr 1; ext q
    have hcomp : pack u ∘ weakAuxCopyOut n x = fun k ↦ u.2 k ⟨n, by omega⟩ := by
      ext k; exact congrFun (hpack_copy u.1 u.2 k) ⟨n, by omega⟩
    by_cases hqb : q = weakAuxOutBit n x
    · subst hqb
      have hg := glue_apply_emb (wire1 (weakAuxOutBit n x))
        (fun l ↦ pack u (wire1 (weakAuxOutBit n x) l) ^^
          (majorityDeMorganCircuit r).eval Circuits.Boolean.interpretation
            (pack u ∘ weakAuxCopyOut n x) l)
        (pack u) 0
      rw [wire1_apply] at hg
      rw [Function.update_self, hg, hpack_B, Bool.false_xor, hcomp, eval_majorityDeMorganCircuit]
    · rw [Function.update_of_ne hqb,
        glue_of_not (wire1 (weakAuxOutBit n x)) _ _ (fun _ h ↦ hqb h.symm)]
  have horth : Orthonormal ℂ (fun u ↦ ket (pack u)) := by
    rw [orthonormal_iff_ite]; intro u₁ u₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_eq_single (pack u₁)]
    · simp only [Pi.star_apply, ket_apply, ↓reduceIte, star_one, mul_one]
      by_cases h : u₁ = u₂
      · subst h; simp
      · simp [h, show pack u₁ ≠ pack u₂ from fun hp ↦ h (hpack_inj hp)]
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (mem_univ _) h
  have hrun : Circuit.run (weakSearchAuxCircuit n x D) (zeroBits W) =
      Circuit.eval (weakSearchStageMaj n x) (∑ u, amp u • ket (pack u)) := by
    change Circuit.eval (stage123 ++ weakSearchStageMaj n x) (ket (zeroBits W)) = _
    rw [Circuit.eval_append, hstage123]
  rw [hrun]
  let Q : (Fin n → Bool) × (Fin r → Fin dW → Bool) → Prop :=
    fun u ↦ u.1 = j ∧ Cslib.majority r (fun k ↦ u.2 k ⟨n, by omega⟩) = b
  change measureProb ((Circuit.eval (weakSearchStageMaj n x)).toLinearIsometry
      (∑ u, amp u • ket (pack u))) _ = _
  have hJ (u : (Fin n → Bool) × (Fin r → Fin dW → Bool)) :
      Function.update (pack u) (weakAuxOutBit n x)
        (Cslib.majority r (fun k ↦ u.2 k ⟨n, by omega⟩)) ∘ weakAuxRegJ n x = u.1 := by
    ext i
    rw [Function.comp_apply, Function.update_of_ne (by
      intro h; have := congrArg Fin.val h; simp [weakAuxRegJ, weakAuxOutBit] at this; omega)]
    exact congrFun (hpack_J u.1 u.2) i
  rw [measureProb_map_sum_orthonormal (Circuit.eval (weakSearchStageMaj n x)).toLinearIsometry
    horth amp (univ.filter fun w ↦ w ∘ weakAuxRegJ n x = j ∧ w (weakAuxOutBit n x) = b) Q]
  · have hdom :
        univ.filter Q = ({j} : Finset (Fin n → Bool)) ×ˢ
          univ.filter (fun ω : Fin r → Fin dW → Bool ↦
            Cslib.majority r (fun k ↦ ω k ⟨n, by omega⟩) = b) := by
      ext ⟨j', ω⟩; simp [Q, eq_comm, and_comm]
    rw [hdom, sum_product, sum_singleton]
    simp only [amp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n), norm_prod, prod_pow, ← mul_sum]
    rfl
  · intro u hu
    simp only [LinearIsometryEquiv.coe_toLinearIsometry, hmaj_ket, measureProb_ket, mem_filter,
      mem_univ, true_and]
    rw [hJ u, Function.update_self, hu.1, hu.2]
    simp
  · intro u hu
    simp only [LinearIsometryEquiv.coe_toLinearIsometry, hmaj_ket, measureProb_ket, mem_filter,
      mem_univ, true_and]
    rw [hJ u, Function.update_self]
    simp only [Q] at hu; simp only [hu, ↓reduceIte]

/-! ### Part 4: Algorithm 3 (`Weak_Search`, `main.tex:566-580`) and Theorem (Weak Search) -/

/-- Phase-register width `p` for `Weak_Search` on `N = 2^n` (`T = 2 * N`). -/
@[expose] noncomputable def weakSearchPhaseBits (n : ℕ) : ℕ :=
  nextPow2Exp (Nat.ceil (4 * Real.sqrt (2 * (2 ^ n : ℝ))))

/-- Total qubit width of `Weak_Search` (`Algorithm 3`, `main.tex:566-580`). -/
@[expose] noncomputable def weakSearchWidth (n x : ℕ) : ℕ :=
  qsearchWidth (weakSearchPhaseBits n) (weakAuxWidth n x) 0

/-- Output index register `j : Fin n` of `weakSearchCircuit`. -/
noncomputable def weakSearchOutJ (n x : ℕ) : Fin n ↪ Fin (weakSearchWidth n x) :=
  (weakAuxRegJ n x).trans (qsearchOutReg (weakSearchPhaseBits n) (weakAuxWidth n x) 0)

/-- Output flag wire `f` of `weakSearchCircuit`. -/
noncomputable def weakSearchOutFlag (n x : ℕ) : Fin (weakSearchWidth n x) :=
  qsearchOutFlag (weakSearchPhaseBits n) (weakAuxWidth n x) 0

private noncomputable def weakSearchCtrlSchi (n x : ℕ) :
    Fin (weakSearchPhaseBits n) →
      Circuit (trialWidth (weakSearchPhaseBits n) (weakAuxWidth n x) 0) :=
  fun r ↦
    [placeCtrlZ (a := trialRegK (weakSearchPhaseBits n) (weakAuxWidth n x) 0 r)
      (b := trialRegA (weakSearchPhaseBits n) (weakAuxWidth n x) 0 (weakAuxOutBit n x)) (by
        intro h; have := congrArg Fin.val h; simp at this; omega)]

private noncomputable def weakSearchFlagAt (n x : ℕ) :
    Fin 6 → Circuit (qsearchWidth (weakSearchPhaseBits n) (weakAuxWidth n x) 0) :=
  fun s ↦
    [placeCnot
      (a := qsearchSlotOut (weakSearchPhaseBits n) (weakAuxWidth n x) 0 s (weakAuxOutBit n x))
      (b := qsearchSlotFlag (weakSearchPhaseBits n) (weakAuxWidth n x) 0 s) (by
        intro h
        have hlt := qsearchSlotOut_val_lt (weakSearchPhaseBits n) (weakAuxWidth n x) 0 s
          (weakAuxOutBit n x)
        have := congrArg Fin.val h; simp [qsearchSlotFlag_apply_val] at this; omega)]

/-- **Algorithm 3 (`Weak_Search`, `main.tex:566-580`)**:
applies 6-slot `qsearchCircuit` to `weakSearchAuxCircuit n x D` with `χ_N(j, b) = b`
(implemented by a single `CZ` gate per step and a single `CNOT` gate per slot flag) and
`T = 2 * 2^n`. -/
noncomputable def weakSearchCircuit (n x : ℕ) (D : Circuit (n + 1 + x)) :
    Circuit (weakSearchWidth n x) :=
  qsearchCircuit (weakSearchAuxCircuit n x D) (weakSearchCtrlSchi n x) (weakSearchFlagAt n x)

/-- Operation tags for Weak Search: forward and inverse calls to decider `D`. -/
inductive WeakSearchOp where
  | callD
  | callDInv
  deriving DecidableEq

/-- Unitary inversion of `WeakSearchOp` (swapping `callD` and `callDInv`). -/
@[expose] def WeakSearchOp.inv : WeakSearchOp → WeakSearchOp
  | .callD => .callDInv
  | .callDInv => .callD

@[simp] theorem WeakSearchOp.inv_callD : WeakSearchOp.inv .callD = .callDInv := rfl
@[simp] theorem WeakSearchOp.inv_callDInv : WeakSearchOp.inv .callDInv = .callD := rfl

/-- Structured `QueryOp` representation of `weakSearchAuxCircuit` parameterized by `Dops`. -/
noncomputable def weakSearchAuxOps {Tag : Type*} (n x : ℕ)
    (Dops : List (QueryOp (n + 1 + x) Tag)) :
    List (QueryOp (weakAuxWidth n x) Tag) :=
  let r := boostReps n
  let copyIdx : Fin r → Fin n ↪ Fin (weakAuxWidth n x) := fun k ↦
    (blockEmb 0 (by omega : 0 + n ≤ n + 1 + x)).trans (weakAuxCopy n x k)
  let stageH := hadamardLayer (weakAuxRegJ n x)
  let stageCopy := (List.finRange r).flatMap fun k ↦
    cnotCopy (weakAuxRegJ n x) (copyIdx k) (fun i l h ↦ by
      have := congrArg Fin.val h
      simp [weakAuxRegJ, copyIdx, weakAuxCopy] at this; omega)
  let stageD := (List.finRange r).flatMap fun k ↦ QueryOp.mapWires (weakAuxCopy n x k) Dops
  QueryOp.ofElemCircuit stageH ++ QueryOp.ofElemCircuit stageCopy ++ stageD ++
    QueryOp.ofElemCircuit (weakSearchStageMaj n x)

theorem toCircuit_weakSearchAuxOps {Tag : Type*} (n x : ℕ)
    {D : Circuit (n + 1 + x)} {Dops : List (QueryOp (n + 1 + x) Tag)}
    (hD : QueryOp.toCircuit Dops = D) :
    QueryOp.toCircuit (weakSearchAuxOps n x Dops) = weakSearchAuxCircuit n x D := by
  unfold weakSearchAuxOps weakSearchAuxCircuit
  simp only [QueryOp.toCircuit_append, QueryOp.toCircuit_ofElemCircuit,
    QueryOp.toCircuit_flatMap, QueryOp.toCircuit_mapWires, hD]

theorem allElemOver_weakSearchAuxOps {Tag : Type*} (n x : ℕ)
    {Dops : List (QueryOp (n + 1 + x) Tag)}
    (hD : QueryOp.AllElemOver ElementaryGateSet Dops) :
    QueryOp.AllElemOver ElementaryGateSet (weakSearchAuxOps n x Dops) := by
  unfold weakSearchAuxOps weakSearchStageMaj
  simp only [QueryOp.allElemOver_append, QueryOp.allElemOver_flatMap]
  refine ⟨⟨⟨QueryOp.allElemOver_ofElemCircuit (isOver_hadamardLayer _),
    QueryOp.allElemOver_ofElemCircuit (fun g hg ↦ by
      simp only [List.mem_flatMap] at hg
      obtain ⟨k, _, hgk⟩ := hg
      exact isOver_cnotCopy _ _ _ g hgk)⟩,
    fun k _ ↦ QueryOp.allElemOver_mapWires _ hD⟩,
    QueryOp.allElemOver_ofElemCircuit (isOver_cleanReversible _ _ _ _ _ _ _)⟩

theorem allCallsSat_weakSearchAuxOps {Tag : Type*} (n x : ℕ)
    {Dops : List (QueryOp (n + 1 + x) Tag)}
    {P_D : Tag → Circuit (n + 1 + x) → Prop}
    {P : Tag → Circuit (weakAuxWidth n x) → Prop}
    (hPD : ∀ k t C, P_D t C → P t (C.mapWires (weakAuxCopy n x k)))
    (hD : QueryOp.AllCallsSat P_D Dops) :
    QueryOp.AllCallsSat P (weakSearchAuxOps n x Dops) := by
  unfold weakSearchAuxOps
  simp only [QueryOp.allCallsSat_append, QueryOp.allCallsSat_flatMap]
  refine ⟨⟨⟨QueryOp.allCallsSat_ofElemCircuit _ _, QueryOp.allCallsSat_ofElemCircuit _ _⟩,
    fun k _ ↦ QueryOp.allCallsSat_mapWires _ (hPD k) hD⟩,
    QueryOp.allCallsSat_ofElemCircuit _ _⟩

theorem callCountPred_weakSearchAuxOps {Tag : Type*} (n x : ℕ)
    (pred : Tag → Bool) (Dops : List (QueryOp (n + 1 + x) Tag)) :
    QueryOp.callCountPred pred (weakSearchAuxOps n x Dops) =
      boostReps n * QueryOp.callCountPred pred Dops := by
  unfold weakSearchAuxOps
  simp only [QueryOp.callCountPred_append, QueryOp.callCountPred_ofElemCircuit, zero_add, add_zero,
    QueryOp.callCountPred_flatMap, QueryOp.callCountPred_mapWires]
  rw [show ((List.finRange (boostReps n)).map fun _ ↦ QueryOp.callCountPred pred Dops) =
      List.replicate (boostReps n) (QueryOp.callCountPred pred Dops) from by
    simp [List.map_const']]
  simp

/-- Structured `QueryOp` representation of `weakSearchCircuit` parameterized by `Dops` and
`invTag`. -/
noncomputable def weakSearchOps {Tag : Type*} (n x : ℕ)
    (Dops : List (QueryOp (n + 1 + x) Tag)) (invTag : Tag → Tag) :
    List (QueryOp (weakSearchWidth n x) Tag) :=
  qsearchOps (weakSearchAuxOps n x Dops) invTag
    (fun r ↦ QueryOp.ofElemCircuit (weakSearchCtrlSchi n x r))
    (fun s ↦ QueryOp.ofElemCircuit (weakSearchFlagAt n x s))

theorem toCircuit_weakSearchOps {Tag : Type*} (n x : ℕ)
    {D : Circuit (n + 1 + x)} {Dops : List (QueryOp (n + 1 + x) Tag)}
    (hD : QueryOp.toCircuit Dops = D) (invTag : Tag → Tag) :
    QueryOp.toCircuit (weakSearchOps n x Dops invTag) = weakSearchCircuit n x D :=
  toCircuit_qsearchOps (toCircuit_weakSearchAuxOps n x hD) invTag
    (fun _ ↦ QueryOp.toCircuit_ofElemCircuit _) (fun _ ↦ QueryOp.toCircuit_ofElemCircuit _)

theorem allElemOver_weakSearchOps {Tag : Type*} (n x : ℕ)
    {Dops : List (QueryOp (n + 1 + x) Tag)}
    (hD : QueryOp.AllElemOver ElementaryGateSet Dops) (invTag : Tag → Tag) :
    QueryOp.AllElemOver ElementaryGateSet (weakSearchOps n x Dops invTag) :=
  allElemOver_qsearchOps (allElemOver_weakSearchAuxOps n x hD) invTag
    (fun _ ↦ QueryOp.allElemOver_ofElemCircuit (fun g hg ↦ by
      simp only [weakSearchCtrlSchi, List.mem_singleton] at hg
      subst hg; exact IsElementaryGate.ctrlZ))
    (fun _ ↦ QueryOp.allElemOver_ofElemCircuit (fun g hg ↦ by
      simp only [weakSearchFlagAt, List.mem_singleton] at hg
      subst hg; exact IsElementaryGate.cnot))

theorem allCallsSat_weakSearchOps {Tag : Type*} (n x : ℕ)
    {Dops : List (QueryOp (n + 1 + x) Tag)}
    {P_D : Tag → Circuit (n + 1 + x) → Prop}
    {P : Tag → Circuit (weakSearchWidth n x) → Prop} (invTag : Tag → Tag)
    (hPD : ∀ (e : Fin (n + 1 + x) ↪ Fin (weakSearchWidth n x)) t C,
      P_D t C → P t (C.mapWires e))
    (hPDInv : ∀ (e : Fin (n + 1 + x) ↪ Fin (weakSearchWidth n x)) t C,
      P_D t C → P (invTag t) ((circuitInv C).mapWires e))
    (hD : QueryOp.AllCallsSat P_D Dops) :
    QueryOp.AllCallsSat P (weakSearchOps n x Dops invTag) := by
  let P_A : Tag → Circuit (weakAuxWidth n x) → Prop := fun t C ↦
    ∃ k : Fin (boostReps n), ∃ C₀ : Circuit (n + 1 + x),
      P_D t C₀ ∧ C = C₀.mapWires (weakAuxCopy n x k)
  refine allCallsSat_qsearchOps (P_A := P_A) invTag
    (fun e t C ⟨k, C₀, ht, hC⟩ ↦ by
      rw [hC, mapWires_mapWires]; exact hPD _ t C₀ ht)
    (fun e t C ⟨k, C₀, ht, hC⟩ ↦ by
      rw [hC, circuitInv_mapWires, mapWires_mapWires]; exact hPDInv _ t C₀ ht)
    (allCallsSat_weakSearchAuxOps n x (fun k t C ht ↦ ⟨k, C, ht, rfl⟩) hD)
    (fun _ _ ↦ QueryOp.allCallsSat_ofElemCircuit _ _)
    (fun _ ↦ QueryOp.allCallsSat_ofElemCircuit _ _)

theorem callCountPred_weakSearchOps {Tag : Type*} (n x : ℕ)
    (pred : Tag → Bool) (Dops : List (QueryOp (n + 1 + x) Tag)) (invTag : Tag → Tag) :
    QueryOp.callCountPred pred (weakSearchOps n x Dops invTag) =
      (2 + 4 * 2 ^ weakSearchPhaseBits n) * (boostReps n * QueryOp.callCountPred pred Dops) +
        4 * (2 ^ weakSearchPhaseBits n - 1) *
          (boostReps n * QueryOp.callCountPred (fun t ↦ pred (invTag t)) Dops) := by
  have hc := callCountPred_qsearchOps pred (weakSearchAuxOps n x Dops) invTag
    (fun r ↦ QueryOp.ofElemCircuit (weakSearchCtrlSchi n x r))
    (fun s ↦ QueryOp.ofElemCircuit (weakSearchFlagAt n x s))
    (sChi := 0) (sFlag := 0)
    (fun _ ↦ QueryOp.callCountPred_ofElemCircuit _ _)
    (fun _ ↦ QueryOp.callCountPred_ofElemCircuit _ _)
  rw [callCountPred_weakSearchAuxOps,
    show QueryOp.callCountPred (fun t ↦ pred (invTag t)) (weakSearchAuxOps n x Dops) =
      boostReps n * QueryOp.callCountPred (fun t ↦ pred (invTag t)) Dops from
      callCountPred_weakSearchAuxOps n x (fun t ↦ pred (invTag t)) Dops] at hc
  calc QueryOp.callCountPred pred (weakSearchOps n x Dops invTag)
      = QueryOp.callCountPred pred (qsearchOps (weakSearchAuxOps n x Dops) invTag
          (fun r ↦ QueryOp.ofElemCircuit (weakSearchCtrlSchi n x r))
          (fun s ↦ QueryOp.ofElemCircuit (weakSearchFlagAt n x s))) := rfl
    _ = _ := by
      rw [hc]
      have h1 : 1 ≤ 2 ^ weakSearchPhaseBits n := Nat.one_le_two_pow
      zify [h1]
      ring

private theorem exp_neg_boostReps_le (n : ℕ) :
    Real.exp (-((boostReps n : ℝ)) / 18) ≤ ((2 : ℝ) ^ (4 * n + 20))⁻¹ := by
  have hdiv : -((boostReps n : ℝ)) / 18 = -((4 * n + 20 : ℕ) : ℝ) := by
    unfold boostReps; push_cast; ring
  rw [hdiv, Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (2 : ℝ) ^ (4 * n + 20) ≤ (Real.exp 1) ^ (4 * n + 20) := pow_le_pow_left₀ (by norm_num) h2e _
    _ = Real.exp ((4 * n + 20 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

theorem two_pow_weakSearchPhaseBits_le (n : ℕ) :
    (2 ^ weakSearchPhaseBits n : ℝ) ≤ 8 * Real.sqrt (2 * (2 ^ n : ℝ)) + 2 := by
  set T : ℝ := 2 * (2 ^ n : ℝ)
  have hceil_pos : 1 ≤ Nat.ceil (4 * Real.sqrt T) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have h1 : (2 ^ weakSearchPhaseBits n : ℝ) ≤ 2 * (Nat.ceil (4 * Real.sqrt T) : ℝ) := by
    exact_mod_cast nextPow2_le_two_mul hceil_pos
  have h2 : (Nat.ceil (4 * Real.sqrt T) : ℝ) < 4 * Real.sqrt T + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

private theorem weakSearchCtrlSchi_spec (n x : ℕ) (r : Fin (weakSearchPhaseBits n))
    (k : Fin (weakSearchPhaseBits n) → Bool) (z : Fin (weakAuxWidth n x) → Bool) :
    let p := weakSearchPhaseBits n
    let m := weakAuxWidth n x
    Circuit.eval (weakSearchCtrlSchi n x r)
      (ket (glue (trialRegA p m 0) z
        (glue (trialRegK p m 0) k (zeroBits (trialWidth p m 0))))) =
    (if k r && z (weakAuxOutBit n x) then (-1 : ℂ) else 1) •
      ket (glue (trialRegA p m 0) z
        (glue (trialRegK p m 0) k (zeroBits (trialWidth p m 0)))) := by
  intro p m
  simp only [weakSearchCtrlSchi, Circuit.eval_cons, Circuit.eval_nil, eval_placeCtrlZ_ket]
  have hK : glue (trialRegA p m 0) z (glue (trialRegK p m 0) k (zeroBits (trialWidth p m 0)))
      (trialRegK p m 0 r) = k r := by
    rw [glue_of_not (trialRegA p m 0) _ _ (fun i h ↦ by
      have := congrArg Fin.val h; simp at this; omega), glue_apply_emb]
  have hA : glue (trialRegA p m 0) z (glue (trialRegK p m 0) k (zeroBits (trialWidth p m 0)))
      (trialRegA p m 0 (weakAuxOutBit n x)) = z (weakAuxOutBit n x) := glue_apply_emb _ _ _ _
  rw [hK, hA]

private theorem weakSearchFlagAt_spec (n x : ℕ) (s : Fin 6)
    (y : Fin (qsearchWidth (weakSearchPhaseBits n) (weakAuxWidth n x) 0) → Bool)
    (hy : y (qsearchSlotFlag (weakSearchPhaseBits n) (weakAuxWidth n x) 0 s) = false) :
    Circuit.eval (weakSearchFlagAt n x s) (ket y) =
      ket (Function.update y (qsearchSlotFlag (weakSearchPhaseBits n) (weakAuxWidth n x) 0 s)
        ((y ∘ qsearchSlotOut (weakSearchPhaseBits n) (weakAuxWidth n x) 0 s)
          (weakAuxOutBit n x))) := by
  simp only [weakSearchFlagAt, Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket, hy,
    Bool.false_xor]
  rfl

private theorem weakSearch_false_positive_le {n x : ℕ} (F : (Fin n → Bool) → Fin 3)
    (D : Circuit (n + 1 + x))
    (hD : ∀ j : Fin n → Bool, F j = 0 ∨ F j = 1 →
      (2 / 3 : ℝ) ≤ measureProb (Circuit.run D (deciderBasis n x j false))
        (univ.filter fun w ↦
          (fun i : Fin n ↦ w ⟨i.val, by omega⟩) = j ∧
            w ⟨n, by omega⟩ = decide (F j = 1))) :
    measureProb (Circuit.run (weakSearchCircuit n x D) (zeroBits (weakSearchWidth n x)))
      (univ.filter fun w ↦
        w (weakSearchOutFlag n x) = true ∧ F (w ∘ weakSearchOutJ n x) = 0) ≤ 1 / 9 := by
  let p := weakSearchPhaseBits n
  let m := weakAuxWidth n x
  let A := weakSearchAuxCircuit n x D
  let χ : (Fin m → Bool) → Bool := fun z ↦ z (weakAuxOutBit n x)
  let ψ := Circuit.run (weakSearchCircuit n x D) (zeroBits (weakSearchWidth n x))
  have hSchi := weakSearchCtrlSchi_spec n x
  have hflag := weakSearchFlagAt_spec n x
  obtain ⟨_, hsound0_raw, hsub_bound⟩ :=
    measureProb_qsearchCircuit A χ (weakSearchCtrlSchi n x) (weakSearchFlagAt n x) hSchi hflag
  have hexp_le_pow := exp_neg_boostReps_le n
  set T : ℝ := 2 * (2 ^ n : ℝ)
  have hT_pos : 0 < T := by positivity
  have h2p_le : (2 ^ p : ℝ) ≤ 8 * Real.sqrt T + 2 := two_pow_weakSearchPhaseBits_le n
  let E0 : Finset (Fin m → Bool) :=
    univ.filter fun z ↦ χ z = true ∧ F (z ∘ weakAuxRegJ n x) = 0
  have hE0_sub : E0 ⊆ goodSet χ := fun z hz ↦ mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.1⟩
  have haux_E0 :
      measureProb (Circuit.eval A (ket (zeroBits m))) E0 ≤ ((2 : ℝ) ^ (4 * n + 20))⁻¹ := by
    have hpart :
        measureProb (Circuit.run A (zeroBits m)) E0 =
          ∑ j ∈ univ.filter (fun j : Fin n → Bool ↦ F j = 0),
            measureProb (Circuit.run A (zeroBits m))
              (univ.filter fun w ↦ w ∘ weakAuxRegJ n x = j ∧ w (weakAuxOutBit n x) = true) := by
      simp only [measureProb]
      rw [← sum_biUnion]
      · congr 1; ext w; simp [E0, χ, and_comm]
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_filter]; intro w _ h1 h2; exact hne (h1.1.symm.trans h2.1)
    change measureProb (Circuit.run A (zeroBits m)) E0 ≤ _
    rw [hpart]
    have hterm : ∀ j ∈ univ.filter (fun j : Fin n → Bool ↦ F j = 0),
        measureProb (Circuit.run A (zeroBits m))
          (univ.filter fun w ↦ w ∘ weakAuxRegJ n x = j ∧ w (weakAuxOutBit n x) = true) ≤
        (2 ^ n : ℝ)⁻¹ * Real.exp (-((boostReps n : ℝ)) / 18) := by
      intro j hj
      have hFj : F j = 0 := (mem_filter.mp hj).2
      rw [measureProb_weakSearchAuxCircuit_jb n x D j true]
      gcongr
      refine hoeffding_majority_upper D (deciderBasis n x j false) ⟨n, by omega⟩ ?_
      have h0 := hD j (Or.inl hFj)
      have hdec : decide (F j = 1) = false := by simp [hFj]
      rw [hdec] at h0
      have hle_false :
          measureProb (Circuit.run D (deciderBasis n x j false))
            (univ.filter fun w ↦ (fun i : Fin n ↦ w ⟨i.val, by omega⟩) = j ∧
              w ⟨n, by omega⟩ = false) ≤
          measureProb (Circuit.run D (deciderBasis n x j false))
            (univ.filter fun w ↦ w ⟨n, by omega⟩ = false) :=
        measureProb_mono _ (fun w hw ↦ mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2.2⟩)
      have hcompl := measureProb_compl (Circuit.run D (deciderBasis n x j false))
        (univ.filter fun w ↦ w ⟨n, by omega⟩ = true)
      rw [Circuit.norm_run, one_pow] at hcompl
      have hfc : (univ.filter fun w : Fin (n + 1 + x) → Bool ↦ w ⟨n, by omega⟩ = true)ᶜ =
          univ.filter fun w ↦ w ⟨n, by omega⟩ = false := by ext w; simp
      rw [hfc] at hcompl
      linarith
    calc ∑ j ∈ univ.filter (fun j : Fin n → Bool ↦ F j = 0),
          measureProb (Circuit.run A (zeroBits m))
            (univ.filter fun w ↦ w ∘ weakAuxRegJ n x = j ∧ w (weakAuxOutBit n x) = true)
        ≤ ∑ _j ∈ univ.filter (fun j : Fin n → Bool ↦ F j = 0),
            (2 ^ n : ℝ)⁻¹ * Real.exp (-((boostReps n : ℝ)) / 18) := sum_le_sum hterm
      _ ≤ ∑ _j : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * Real.exp (-((boostReps n : ℝ)) / 18) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity)
      _ = Real.exp (-((boostReps n : ℝ)) / 18) := by
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
              mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ ((2 : ℝ) ^ (4 * n + 20))⁻¹ := hexp_le_pow
  let S₁ : Finset (Fin (weakSearchWidth n x) → Bool) :=
    univ.filter fun w ↦ w (qsearchOutFlag p m 0) = true ∧ w ∘ qsearchOutReg p m 0 ∈ E0
  let S₂ : Finset (Fin (weakSearchWidth n x) → Bool) :=
    univ.filter fun w ↦ w (qsearchOutFlag p m 0) = true ∧ χ (w ∘ qsearchOutReg p m 0) = false
  have hset_eq :
      (univ.filter fun w : Fin (weakSearchWidth n x) → Bool ↦
        w (weakSearchOutFlag n x) = true ∧ F (w ∘ weakSearchOutJ n x) = 0) ⊆ S₁ ∪ S₂ := by
    intro w hw
    rcases mem_filter.mp hw with ⟨_, hw1, hw2⟩
    rw [mem_union]
    cases hχ : χ (w ∘ qsearchOutReg p m 0)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ w, hw1, hχ⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ w, hw1, mem_filter.mpr ⟨mem_univ _, hχ, hw2⟩⟩)
  have hsound0 : measureProb ψ S₂ = 0 := hsound0_raw
  have hunion :
      measureProb ψ (univ.filter fun w ↦
        w (weakSearchOutFlag n x) = true ∧ F (w ∘ weakSearchOutJ n x) = 0) ≤
      measureProb ψ S₁ := by
    have h1 := measureProb_mono ψ hset_eq
    have h2 : measureProb ψ (S₁ ∪ S₂) ≤ measureProb ψ S₁ + measureProb ψ S₂ := by
      simp only [measureProb]
      have hiu := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun w ↦ ‖ψ.ofLp w‖ ^ 2)
      have hnn : 0 ≤ ∑ w ∈ S₁ ∩ S₂, ‖ψ.ofLp w‖ ^ 2 :=
        Finset.sum_nonneg fun w _ ↦ sq_nonneg _
      linarith
    linarith
  have hsub := hsub_bound E0 hE0_sub
  have h2p_sq : (2 ^ p : ℝ) ^ 2 ≤ 256 * (2 ^ n : ℝ) + 8 := by
    have hsq : (2 ^ p : ℝ) ^ 2 ≤ (8 * Real.sqrt T + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2p_le 2
    have hTsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
    have hcross : (8 * Real.sqrt T + 2) ^ 2 ≤ 2 * ((8 * Real.sqrt T) ^ 2 + 2 ^ 2) := by
      nlinarith [sq_nonneg (8 * Real.sqrt T - 2)]
    nlinarith [hsq, hcross, hTsq, show T = 2 * (2 ^ n : ℝ) from rfl]
  have hpow_ge : (2 : ℝ) ^ 20 * (2 ^ n : ℝ) ≤ (2 : ℝ) ^ (4 * n + 20) := by
    rw [pow_add, mul_comm ((2 : ℝ) ^ (4 * n))]
    gcongr
    · norm_num
    · omega
  have hnum : (2 + 16 * (2 ^ p : ℝ) ^ 2) * ((2 : ℝ) ^ (4 * n + 20))⁻¹ ≤ 1 / 9 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    have h2n_ge : (1 : ℝ) ≤ (2 ^ n : ℝ) := one_le_pow₀ (by norm_num)
    have h2_20 : (2 : ℝ) ^ 20 = 1048576 := by norm_num
    nlinarith [h2p_sq, hpow_ge, h2n_ge, h2_20]
  exact hunion.trans (hsub.trans ((mul_le_mul_of_nonneg_left haux_E0 (by positivity)).trans hnum))

private theorem length_weakSearchCircuit_le (n x : ℕ) (D : Circuit (n + 1 + x)) :
    ((weakSearchCircuit n x D).length : ℝ) ≤
      (256 * Real.sqrt (2 * (2 ^ n : ℝ)) + 128) *
        ((boostReps n : ℝ) * ((D.length : ℝ) + (n : ℝ) + 2 * (x : ℝ) + 4) +
          100 * ((boostReps n : ℝ) ^ 2 + 1)) +
      100 * (n : ℝ) + 1000 := by
  let p := weakSearchPhaseBits n
  let m := weakAuxWidth n x
  let A := weakSearchAuxCircuit n x D
  set T : ℝ := 2 * (2 ^ n : ℝ)
  have hT_pos : 0 < T := by positivity
  have h2p_le : (2 ^ p : ℝ) ≤ 8 * Real.sqrt T + 2 := two_pow_weakSearchPhaseBits_le n
  have hlenQ := length_qsearchCircuit_le A (weakSearchCtrlSchi n x) (weakSearchFlagAt n x)
    (sChi := 1) (sFlag := 1) (fun _ ↦ rfl) (fun _ ↦ le_rfl)
  have hlenA := length_weakSearchAuxCircuit_le n x D
  have hmsize := size_majorityDeMorganCircuit_le (boostReps n)
  have hm_le : m ≤ boostReps n * (n + 1 + x) + n + 4 + 2 * boostReps n * (boostReps n + 2) := by
    have hmul : boostReps n * (2 * (boostReps n + 2)) =
        2 * boostReps n * (boostReps n + 2) := by ring
    rw [hmul] at hmsize
    change n + 1 + boostReps n * (n + 1 + x) +
        ((majorityDeMorganCircuit (boostReps n)).size + 1) ≤ _
    omega
  have hA_le : A.length ≤
      boostReps n * (D.length + n) + n + 13 + 12 * boostReps n * (boostReps n + 2) := by
    linarith [hlenA]
  have hp_le : p ≤ n + 6 := by
    unfold p weakSearchPhaseBits
    have hceil_le : Nat.ceil (4 * Real.sqrt T) ≤ 2 ^ (n + 6) := by
      refine Nat.ceil_le.mpr ?_
      have hT_le : T ≤ (2 ^ (n + 1) : ℝ) := by
        simp only [T, pow_succ]; ring_nf; rfl
      have hsq_le : Real.sqrt T ≤ (2 ^ (n + 1) : ℝ) := by
        have h1le : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
        calc Real.sqrt T ≤ Real.sqrt ((2 ^ (n + 1) : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [hT_le, h1le])
          _ = 2 ^ (n + 1) := Real.sqrt_sq (by positivity)
      have hpow : 4 * (2 ^ (n + 1) : ℝ) ≤ (2 ^ (n + 6) : ℝ) := by
        rw [show (2 ^ (n + 6) : ℝ) = 32 * (2 ^ (n + 1) : ℝ) by rw [pow_add, pow_add]; ring]
        have hnn : (0 : ℝ) ≤ (2 ^ (n + 1) : ℝ) := by positivity
        linarith
      have : ((2 ^ (n + 6) : ℕ) : ℝ) = (2 ^ (n + 6) : ℝ) := by push_cast; rfl
      rw [this]; linarith
    exact nextPow2Exp_le_of_le_pow hceil_le
  have hlen_r : ((weakSearchCircuit n x D).length : ℝ) ≤
      2 * (A.length : ℝ) +
        4 * ((p : ℝ) + (A.length : ℝ) +
          (2 ^ p : ℝ) * (1 + 2 * (A.length : ℝ) + 4 * (m : ℝ) + 2)) +
        6 + 6 * ((m : ℝ) + 55) := by
    have h1 : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_two_pow
    have hle' : ((weakSearchCircuit n x D).length : ℝ) ≤
        ((2 * A.length +
          4 * (p + A.length + 2 ^ p * (1 + 2 * A.length + 4 * m + 2)) +
          6 * 1 + 6 * (m + 55) : ℕ) : ℝ) := by
      have hsub : 2 ^ p - 1 ≤ 2 ^ p := Nat.sub_le _ _
      exact_mod_cast hlenQ.trans (by dsimp only [p, m, A]; gcongr)
    push_cast at hle'
    linarith
  have hr_ge : (1 : ℝ) ≤ boostReps n := by unfold boostReps; norm_cast; omega
  have hcomb :
      (2 * (A.length : ℝ) + 4 * (m : ℝ) + 3) ≤
        8 * ((boostReps n : ℝ) * ((D.length : ℝ) + (n : ℝ) + 2 * (x : ℝ) + 4) +
          100 * ((boostReps n : ℝ) ^ 2 + 1)) := by
    have hAr : (A.length : ℝ) ≤ (boostReps n : ℝ) * ((D.length : ℝ) + (n : ℝ)) +
        (n : ℝ) + 13 + 12 * (boostReps n : ℝ) * ((boostReps n : ℝ) + 2) := by
      exact_mod_cast hA_le
    have hmr : (m : ℝ) ≤ (boostReps n : ℝ) * ((n : ℝ) + 1 + (x : ℝ)) + (n : ℝ) + 4 +
        2 * (boostReps n : ℝ) * ((boostReps n : ℝ) + 2) := by
      exact_mod_cast hm_le
    have hn_le_r : (n : ℝ) ≤ boostReps n := by unfold boostReps; norm_cast; omega
    nlinarith [hAr, hmr, hn_le_r, hr_ge, Nat.cast_nonneg (α := ℝ) D.length,
      Nat.cast_nonneg (α := ℝ) x]
  have hpr : (p : ℝ) ≤ (n : ℝ) + 6 := by exact_mod_cast hp_le
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt (2 * (2 ^ n : ℝ)) := Real.sqrt_nonneg _
  have hfac_nn : (0 : ℝ) ≤ (boostReps n : ℝ) * ((D.length : ℝ) + (n : ℝ) + 2 * (x : ℝ) + 4) +
      100 * ((boostReps n : ℝ) ^ 2 + 1) := by positivity
  nlinarith [hlen_r, h2p_le, hcomb, hpr, hsqrt_nn, hfac_nn,
    show T = 2 * (2 ^ n : ℝ) from rfl]

/-- **Theorem (Weak Search) (`main.tex:459-470`, with repaired probability hypothesis matching
`main.tex:449-457` and `main.tex:854-857`)**:
Let `n ≥ 1`, `N = 2^n`, `F : (Fin n → Bool) → Fin 3`, and let `D : Circuit (n + 1 + x)` be a
quantum circuit such that for every `j : Fin n → Bool` with `F j = 0` or `F j = 1`, measuring
`D |j, 0, 0^x⟩` outputs `(j, F j)` (tracing out ancillas) with probability at least `2/3`.
Then `B := weakSearchCircuit n x D` satisfies:
1. Unconditionally, `∑_{j : F j = 0} Pr[B outputs (j, 1)] ≤ 1/9 ≤ 1/3`.
2. Whenever `∃ j, F j = 1`, `∑_{j : F j ∈ {1, 2}} Pr[B outputs (j, 1)] ≥ 7/9 ≥ 2/3`.
3. `B` makes `O(√N · n) = Õ(√N)` calls to `D`/`D⁻¹` and has circuit size
   `O(√N · n · (D.length + x + n²))` (and preserves `ElementaryGateSet ∪ O` whenever `D` is over
   `ElementaryGateSet ∪ O` with `O` closed under inverse). -/
theorem weakSearch {n x : ℕ} (F : (Fin n → Bool) → Fin 3)
    (D : Circuit (n + 1 + x))
    (hD : ∀ j : Fin n → Bool, F j = 0 ∨ F j = 1 →
      (2 / 3 : ℝ) ≤ measureProb (Circuit.run D (deciderBasis n x j false))
        (univ.filter fun w ↦
          (fun i : Fin n ↦ w ⟨i.val, by omega⟩) = j ∧
            w ⟨n, by omega⟩ = decide (F j = 1))) :
    let B := weakSearchCircuit n x D
    let ψ := Circuit.run B (zeroBits (weakSearchWidth n x))
    -- (1) False-positive bound `≤ 1/3` (in fact `≤ 1/9`)
    (measureProb ψ (univ.filter fun w ↦
        w (weakSearchOutFlag n x) = true ∧ F (w ∘ weakSearchOutJ n x) = 0) ≤ 1 / 3) ∧
    -- (2) Positive/neutral find bound `≥ 2/3` (in fact `≥ 7/9`) whenever `F⁻¹({1}) ≠ ∅`
    ((∃ j, F j = 1) →
      2 / 3 ≤ measureProb ψ (univ.filter fun w ↦
        w (weakSearchOutFlag n x) = true ∧
          (F (w ∘ weakSearchOutJ n x) = 1 ∨ F (w ∘ weakSearchOutJ n x) = 2))) ∧
    -- (3) Circuit size bound: `Õ(√N)` factor over `D`
    ((B.length : ℝ) ≤
      (256 * Real.sqrt (2 * (2 ^ n : ℝ)) + 128) *
        ((boostReps n : ℝ) * ((D.length : ℝ) + (n : ℝ) + 2 * (x : ℝ) + 4) +
          100 * ((boostReps n : ℝ) ^ 2 + 1)) +
      100 * (n : ℝ) + 1000) ∧
    -- (4) Formal query decomposition over `ElementaryGateSet` with `Õ(√N)` calls to `D`/`D⁻¹`
    (∃ ops : List (QueryOp (weakSearchWidth n x) WeakSearchOp),
      QueryOp.toCircuit ops = B ∧
      QueryOp.AllElemOver ElementaryGateSet ops ∧
      QueryOp.AllCallsSat (fun tag sub ↦ match tag with
        | .callD => ∃ e : Fin (n + 1 + x) ↪ Fin (weakSearchWidth n x), sub = D.mapWires e
        | .callDInv => ∃ e : Fin (n + 1 + x) ↪ Fin (weakSearchWidth n x),
            sub = (circuitInv D).mapWires e) ops ∧
      ((QueryOp.callCount .callD ops + QueryOp.callCount .callDInv ops : ℕ) : ℝ) ≤
        (64 * Real.sqrt (2 * (2 ^ n : ℝ)) + 14) * (boostReps n : ℝ)) := by
  intro B ψ
  have hfp_le_ninth := weakSearch_false_positive_le F D hD
  refine ⟨hfp_le_ninth.trans (by norm_num), ?_, length_weakSearchCircuit_le n x D, ?_⟩
  · rintro ⟨j₀, hj₀⟩
    let p := weakSearchPhaseBits n
    let m := weakAuxWidth n x
    let A := weakSearchAuxCircuit n x D
    let χ : (Fin m → Bool) → Bool := fun z ↦ z (weakAuxOutBit n x)
    have hSchi := weakSearchCtrlSchi_spec n x
    have hflag := weakSearchFlagAt_spec n x
    have hprob_tot :=
      (measureProb_qsearchCircuit A χ (weakSearchCtrlSchi n x) (weakSearchFlagAt n x) hSchi hflag).1
    have hexp_le_pow := exp_neg_boostReps_le n
    set T : ℝ := 2 * (2 ^ n : ℝ)
    have hT_pos : 0 < T := by positivity
    have h2p_ge : 4 * Real.sqrt T ≤ (2 ^ p : ℝ) := by
      have h1 : (Nat.ceil (4 * Real.sqrt T) : ℝ) ≤ (2 ^ p : ℝ) := by
        exact_mod_cast le_nextPow2 (Nat.ceil (4 * Real.sqrt T))
      exact (Nat.le_ceil _).trans h1
    have ha_ge : T⁻¹ ≤ measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ) := by
      have hmono :
          measureProb (Circuit.run A (zeroBits m))
            (univ.filter fun w ↦ w ∘ weakAuxRegJ n x = j₀ ∧ w (weakAuxOutBit n x) = true) ≤
          measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ) :=
        measureProb_mono _ (fun w hw ↦ mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2.2⟩)
      rw [measureProb_weakSearchAuxCircuit_jb n x D j₀ true] at hmono
      have hfail := hoeffding_majority_lower (r := boostReps n) D (deciderBasis n x j₀ false)
        ⟨n, by omega⟩ (by
        have h1 := hD j₀ (Or.inr hj₀)
        have hdec : decide (F j₀ = 1) = true := by simp [hj₀]
        rw [hdec] at h1
        exact h1.trans (measureProb_mono _ fun w hw ↦
          mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2.2⟩))
      have hsum_all :
          ∑ ω : Fin (boostReps n) → Fin (n + 1 + x) → Bool,
            ∏ k : Fin (boostReps n),
              ‖(Circuit.run D (deciderBasis n x j₀ false)).ofLp (ω k)‖ ^ 2 = 1 := by
        rw [← Fintype.prod_sum
          (fun _ w ↦ ‖(Circuit.run D (deciderBasis n x j₀ false)).ofLp w‖ ^ 2)]
        have h1 : ∑ w : Fin (n + 1 + x) → Bool,
            ‖(Circuit.run D (deciderBasis n x j₀ false)).ofLp w‖ ^ 2 = 1 := by
          rw [← measureProb, measureProb_univ, Circuit.norm_run, one_pow]
        simp [h1]
      have hsplit_maj :
          ∑ ω ∈ univ.filter (fun ω : Fin (boostReps n) → Fin (n + 1 + x) → Bool ↦
              Cslib.majority (boostReps n) (fun k ↦ ω k ⟨n, by omega⟩) = true),
            ∏ k : Fin (boostReps n),
              ‖(Circuit.run D (deciderBasis n x j₀ false)).ofLp (ω k)‖ ^ 2 +
          ∑ ω ∈ univ.filter (fun ω : Fin (boostReps n) → Fin (n + 1 + x) → Bool ↦
              Cslib.majority (boostReps n) (fun k ↦ ω k ⟨n, by omega⟩) = false),
            ∏ k : Fin (boostReps n),
              ‖(Circuit.run D (deciderBasis n x j₀ false)).ofLp (ω k)‖ ^ 2 = 1 := by
        rw [← sum_union]
        · convert hsum_all using 2; ext ω
          cases Cslib.majority (boostReps n) (fun k ↦ ω k ⟨n, by omega⟩) <;> simp
        · rw [Finset.disjoint_filter]; intro ω _ h1 h2; rw [h1] at h2; simp at h2
      have hexp_half : Real.exp (-((boostReps n : ℝ)) / 18) ≤ 1 / 2 := by
        refine hexp_le_pow.trans ?_
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (4 * n + 20) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hsucc_half : (1 / 2 : ℝ) ≤
          ∑ ω ∈ univ.filter (fun ω : Fin (boostReps n) → Fin (n + 1 + x) → Bool ↦
              Cslib.majority (boostReps n) (fun k ↦ ω k ⟨n, by omega⟩) = true),
            ∏ k : Fin (boostReps n),
              ‖(Circuit.run D (deciderBasis n x j₀ false)).ofLp (ω k)‖ ^ 2 := by
        linarith
      calc T⁻¹ = (2 ^ n : ℝ)⁻¹ * (1 / 2 : ℝ) := by simp only [T]; ring
        _ ≤ (2 ^ n : ℝ)⁻¹ *
            ∑ ω ∈ univ.filter (fun ω : Fin (boostReps n) → Fin (n + 1 + x) → Bool ↦
                Cslib.majority (boostReps n) (fun k ↦ ω k ⟨n, by omega⟩) = true),
              ∏ k : Fin (boostReps n),
                ‖(Circuit.run D (deciderBasis n x j₀ false)).ofLp (ω k)‖ ^ 2 := by
            gcongr
        _ ≤ measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ) := hmono
    set a := measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ)
    set pt := measureProb
      (Circuit.run (qsearchTrialCircuit A (weakSearchCtrlSchi n x)) (zeroBits (trialWidth p m 0)))
      (univ.filter fun y ↦ y ∘ trialRegA p m 0 ∈ goodSet χ)
    have hpt_bounds : 0 ≤ pt ∧ pt ≤ 1 := by
      refine ⟨measureProb_nonneg _ _, ?_⟩
      calc pt ≤ measureProb _ univ := measureProb_le_measureProb_univ _ _
        _ = 1 := by rw [measureProb_univ, Circuit.norm_run, one_pow]
    have ha_bounds := successProb_mem_Icc (Circuit.eval A) χ
    have htot_ge :
        8 / 9 ≤ measureProb ψ (univ.filter fun w ↦ w (weakSearchOutFlag n x) = true) := by
      rw [show measureProb ψ (univ.filter fun w ↦ w (weakSearchOutFlag n x) = true) =
          1 - (1 - a) ^ 2 * (1 - pt) ^ 4 from hprob_tot]
      by_cases hhigh : 3 / 4 ≤ a
      · have h1 : (1 - a) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h2 : (1 - pt) ^ 4 ≤ 1 := by
          calc (1 - pt) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
            _ = 1 := one_pow 4
        nlinarith [sq_nonneg (1 - a)]
      · have hpt7 := seven_sixteenths_le_measureProb_qsearchTrialCircuit hT_pos h2p_ge A χ
          (weakSearchCtrlSchi n x) hSchi ha_ge (not_le.mp hhigh)
        have h1 : (1 - a) ^ 2 ≤ 1 := by
          calc (1 - a) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
            _ = 1 := one_pow 2
        have h2 : (1 - pt) ^ 4 ≤ (9 / 16 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 4
        have hprod : (1 - a) ^ 2 * (1 - pt) ^ 4 ≤ 1 * (9 / 16 : ℝ) ^ 4 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        norm_num at hprod ⊢; linarith
    have hsplit :
        measureProb ψ (univ.filter fun w ↦ w (weakSearchOutFlag n x) = true) =
        measureProb ψ (univ.filter fun w ↦
          w (weakSearchOutFlag n x) = true ∧ F (w ∘ weakSearchOutJ n x) = 0) +
        measureProb ψ (univ.filter fun w ↦
          w (weakSearchOutFlag n x) = true ∧
            (F (w ∘ weakSearchOutJ n x) = 1 ∨ F (w ∘ weakSearchOutJ n x) = 2)) := by
      simp only [measureProb]
      rw [← sum_union]
      · congr 1; ext w; simp only [mem_filter, mem_univ, true_and, mem_union]
        have hfin3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by intro c; fin_cases c <;> simp
        constructor
        · intro hw; rcases hfin3 (F (w ∘ weakSearchOutJ n x)) with h0 | h12
          · exact Or.inl ⟨hw, h0⟩
          · exact Or.inr ⟨hw, h12⟩
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      · rw [Finset.disjoint_filter]
        intro w _ h1 h2; rw [h1.2] at h2; rcases h2.2 with h | h <;> simp at h
    linarith
  · let Dops : List (QueryOp (n + 1 + x) WeakSearchOp) := [.call .callD D]
    let ops := weakSearchOps n x Dops WeakSearchOp.inv
    refine ⟨ops, toCircuit_weakSearchOps n x (by simp [Dops]) WeakSearchOp.inv,
      allElemOver_weakSearchOps n x (by simp [Dops]) WeakSearchOp.inv, ?_, ?_⟩
    · refine allCallsSat_weakSearchOps n x (P_D := fun tag sub ↦ tag = .callD ∧ sub = D)
        WeakSearchOp.inv
        (fun e t C ⟨ht, hC⟩ ↦ by subst ht; exact ⟨e, congrArg (Circuit.mapWires e) hC⟩)
        (fun e t C ⟨ht, hC⟩ ↦ by
          subst ht; exact ⟨e, congrArg (fun C' ↦ (circuitInv C').mapWires e) hC⟩)
        (by simp [Dops])
    · have hcD := callCountPred_weakSearchOps n x (fun t ↦ decide (t = .callD))
        Dops WeakSearchOp.inv
      have hcDi := callCountPred_weakSearchOps n x (fun t ↦ decide (t = .callDInv))
        Dops WeakSearchOp.inv
      have hcnts : QueryOp.callCountPred (fun t ↦ decide (t = .callD)) Dops = 1 ∧
          QueryOp.callCountPred (fun t ↦ decide (t = .callDInv)) Dops = 0 ∧
          QueryOp.callCountPred (fun t ↦ decide (WeakSearchOp.inv t = .callD)) Dops = 0 ∧
          QueryOp.callCountPred (fun t ↦ decide (WeakSearchOp.inv t = .callDInv)) Dops = 1 := by
        simp [Dops]
      change ((QueryOp.callCountPred (fun t ↦ decide (t = .callD)) ops +
          QueryOp.callCountPred (fun t ↦ decide (t = .callDInv)) ops : ℕ) : ℝ) ≤ _
      rw [hcD, hcDi, hcnts.1, hcnts.2.1, hcnts.2.2.1, hcnts.2.2.2]
      simp only [mul_one, mul_zero, add_zero, zero_add]
      have hnat_eq :
          (2 + 4 * 2 ^ weakSearchPhaseBits n) * boostReps n +
            4 * (2 ^ weakSearchPhaseBits n - 1) * boostReps n +
            2 * boostReps n = 8 * 2 ^ weakSearchPhaseBits n * boostReps n := by
        zify [Nat.one_le_two_pow (n := weakSearchPhaseBits n)]; ring
      have hcast :
          ((((2 + 4 * 2 ^ weakSearchPhaseBits n) * boostReps n +
              4 * (2 ^ weakSearchPhaseBits n - 1) * boostReps n +
              2 * boostReps n : ℕ) : ℝ)) =
            ((8 * 2 ^ weakSearchPhaseBits n * boostReps n : ℕ) : ℝ) :=
        congrArg Nat.cast hnat_eq
      push_cast at hcast ⊢
      have hboost : (0 : ℝ) ≤ boostReps n := Nat.cast_nonneg _
      nlinarith [two_pow_weakSearchPhaseBits_le n]

end Papers.arxiv_2510_02399
