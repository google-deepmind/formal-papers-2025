module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan De Gregorio, David Sánchez, Raúl
   Toral, "Information-theoretic analysis of temporal dependence in discrete stochastic
   processes: Application to precipitation predictability", arXiv:2510.11276 (v2),
   https://arxiv.org/abs/2510.11276, DOI: https://doi.org/10.1063/5.0307092. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11276.BinaryMarkov
public import Papers.arxiv_2510_11276.Defs
public import Papers.arxiv_2510_11276.PeriodicMemory
public import Papers.arxiv_2510_11276.PredictabilityGain

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Second-Order Binary Zero-Gain Characterization, Counterexamples, and Non-Vacuity

Formalization of the second part of Appendix B (`\label{sec:AppB}`, Eqs. (B12)–(B16), Fig. 8
`\label{fig:m=2}`) of Juan De Gregorio, David Sánchez, and Raúl Toral, *"Information-theoretic
analysis of temporal dependence in discrete stochastic processes: Application to precipitation
predictability"* (`arXiv:2510.11276v2`), formalized under standard Lean axioms, together with
sharp repairs and two compiling counterexamples (`prop6CexAProcess`, `prop6CexBProcess`) for the
unlabelled second Proposition of Appendix B (Proposition 6), a verification of the Fig. 8
benchmark, and a joint intended-domain non-vacuity theorem.

## Main declarations

- `pair2`: canonical $2$-block `(a, b) : Fin 2 → Fin 2` on the binary alphabet `Fin 2`.
- `cleared_trans_eq_of_predictabilityGain_zero`: for any strictly stationary binary process with
  strictly positive $2$-block probabilities, $\mathcal{G}_0 = 0$ implies the cleared-denominator
  transition relation $p(0\mid 1,1)(1 - p(0\mid 0,0)) = p(0\mid 1,0)(1 - p(0\mid 0,1))$.
- `predictabilityGain_zero_of_condTransProb_mul`,
  `predictabilityGain_zero_iff_condTransProb_mul`,
  `predictabilityGain_zero_iff_condTransProb_ratio`,
  `predictabilityGain_order2_zero_iff_ratio`: sharp repairs of Appendix B Proposition 6 under
  strictly positive $2$-block probabilities and non-degenerate boundary transition probabilities.
- `fig6Process_satisfies_prop6`: verification that `fig6Process` (`p(0|0,0) = 1/2`,
  `p(0|0,1) = 4/5`, `p(0|1,0) = 3/5`, `p(0|1,1) = 6/25`) satisfies all hypotheses and Eq. (B12)
  of Repaired Proposition 6.
- `prop6CexATransition`, `prop6CexAStationary`, `prop6CexAMeasure`, `prop6CexAProcess`,
  `isStationaryProcess_prop6CexA`, `processMemory_prop6CexA`, `blockProb_prop6CexA_pos`,
  `prop6CexA_refutes_unrepaired_prop6`: Counterexample A (`(1, 1/4, 0, 1/2)` with
  `π = (1/8, 1/4, 1/4, 3/8)`), minimal memory $m = 2$ and strictly positive $2$-blocks satisfying
  Eq. (B12) with $\mathcal{G}_0 > 0$.
- `prop6CexBTransition`, `prop6CexBStationary`, `prop6CexBMeasure`, `prop6CexBProcess`,
  `isStationaryProcess_prop6CexB`, `processMemory_prop6CexB`, `blockProb_prop6CexB_pos`,
  `prop6CexB_refutes_unrepaired_prop6`: Counterexample B (`(0, 1, 1, 0)` with
  `π = (1/6, 1/6, 1/6, 1/2)`), minimal memory $m = 2$, strictly positive $2$-blocks, and strictly
  positive Eq. (B12) denominators `p(0|1,0) = 1`, `1 - p(0|0,0) = 1` with $\mathcal{G}_0 > 0$.
- `joint_intended_domain_nonvacuity`: simultaneous non-degenerate witness verification of the
  paper's main theorem hypotheses across Markov orders $m = 1, 2, 3$.

## Source correspondence

Corresponds to Appendix B (`\label{sec:AppB}`, Eqs. (B12)–(B16), Fig. 8 `\label{fig:m=2}`) of
`main_v1.tex` (`arXiv:2510.11276v2`). See `README.md#formalization-notes` for the
Proposition 6 counterexamples (`prop6CexAProcess`, `prop6CexBProcess`) and repaired hypotheses.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_11276

section SecondOrderBinaryProp6

/-- Canonical $2$-tuple `(a, b) : Fin 2 → Fin 2` on the binary alphabet. -/
def pair2 (a b : Fin 2) : Fin 2 → Fin 2 := Fin.cons a (Fin.cons b Fin.elim0)

@[simp]
lemma pair2_zero (a b : Fin 2) : pair2 a b 0 = a := rfl

@[simp]
lemma pair2_one (a b : Fin 2) : pair2 a b 1 = b := rfl

private def triple2 (a b c : Fin 2) : Fin 3 → Fin 2 :=
  Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))

@[simp]
private lemma triple2_zero (a b c : Fin 2) : triple2 a b c 0 = a := rfl

@[simp]
private lemma triple2_one (a b c : Fin 2) : triple2 a b c 1 = b := rfl

@[simp]
private lemma triple2_two (a b c : Fin 2) : triple2 a b c 2 = c := rfl

private def single2 (a : Fin 2) : Fin 1 → Fin 2 := fun _ ↦ a

@[simp]
private lemma single2_zero (a : Fin 2) : single2 a 0 = a := rfl

private lemma sFin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> decide

@[simp]
private lemma sfin2_cons_zero {α : Type*} (a b : α) :
    @Fin.cons 1 (fun _ ↦ α) a (@Fin.cons 0 (fun _ ↦ α) b Fin.elim0) 0 = a := rfl

@[simp]
private lemma sfin2_cons_one {α : Type*} (a b : α) :
    @Fin.cons 1 (fun _ ↦ α) a (@Fin.cons 0 (fun _ ↦ α) b Fin.elim0) 1 = b := rfl

private lemma sSum_fin_two {M : Type*} [AddCommMonoid M]
    (f : (Fin 2 → Fin 2) → M) :
    ∑ u : Fin 2 → Fin 2, f u = ∑ a : Fin 2, ∑ b : Fin 2, f (pair2 a b) := by
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ pair2 p.1 p.2
      invFun := fun u ↦ (u 0, u 1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
      right_inv := fun u ↦ funext fun i ↦ by fin_cases i <;> rfl }
  exact (Equiv.sum_comp e f).symm.trans (Fintype.sum_prod_type _)

private lemma cons_single2 (a b : Fin 2) :
    (Fin.cons a (single2 b) : Fin 2 → Fin 2) = pair2 a b := by
  ext i; fin_cases i <;> rfl

private lemma snoc_single2 (a b : Fin 2) :
    (Fin.snoc (single2 a) b : Fin 2 → Fin 2) = pair2 a b := by
  ext i; fin_cases i <;> rfl

private lemma snoc_pair2 (a b c : Fin 2) :
    (Fin.snoc (pair2 a b) c : Fin 3 → Fin 2) = triple2 a b c := by
  ext i; fin_cases i <;> rfl

private lemma cons_pair2 (a b c : Fin 2) :
    (Fin.cons a (pair2 b c) : Fin 3 → Fin 2) = triple2 a b c := by
  ext i; fin_cases i <;> rfl

private lemma sum_blockProb_pair2_fst {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2}
    (hX : IsStationaryProcess X μ) (a : Fin 2) :
    blockProb μ X 1 (single2 a) =
      blockProb μ X 2 (pair2 a 0) + blockProb μ X 2 (pair2 a 1) := by
  rw [← sum_blockProb_snoc hX.aemeasurable (single2 a), Fin.sum_univ_two,
    snoc_single2, snoc_single2]

private lemma sum_blockProb_pair2_snd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2}
    (hX : IsStationaryProcess X μ) (b : Fin 2) :
    blockProb μ X 1 (single2 b) =
      blockProb μ X 2 (pair2 0 b) + blockProb μ X 2 (pair2 1 b) := by
  rw [← sum_blockProb_cons hX (single2 b), Fin.sum_univ_two, cons_single2, cons_single2]

private lemma blockProb_pair2_01_eq_10 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2}
    (hX : IsStationaryProcess X μ) :
    blockProb μ X 2 (pair2 0 1) = blockProb μ X 2 (pair2 1 0) := by
  have h1 := sum_blockProb_pair2_fst hX 0
  have h2 := sum_blockProb_pair2_snd hX 0
  linarith

private lemma sum_blockProb_pair2_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2}
    (hX : IsStationaryProcess X μ) :
    blockProb μ X 2 (pair2 0 0) + blockProb μ X 2 (pair2 0 1) +
      blockProb μ X 2 (pair2 1 0) + blockProb μ X 2 (pair2 1 1) = 1 := by
  have h := sum_blockProb_eq_one hX.aemeasurable 2
  rw [sSum_fin_two, Fin.sum_univ_two] at h
  simp_rw [Fin.sum_univ_two] at h
  linarith

private lemma predictabilityGain_zero_iff_blockProb_det {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2}
    (hX : IsStationaryProcess X μ) :
    predictabilityGain μ X 0 = 0 ↔
      blockProb μ X 2 (pair2 0 0) * blockProb μ X 2 (pair2 1 1) =
        blockProb μ X 2 (pair2 0 1) ^ 2 := by
  rw [predictabilityGain_eq_zero_iff_localNullHyp hX 0]
  have hp0 : blockProb μ X 1 (single2 0) =
      blockProb μ X 2 (pair2 0 0) + blockProb μ X 2 (pair2 0 1) :=
    sum_blockProb_pair2_fst hX 0
  have hp1 : blockProb μ X 1 (single2 1) =
      blockProb μ X 2 (pair2 1 0) + blockProb μ X 2 (pair2 1 1) :=
    sum_blockProb_pair2_fst hX 1
  have h01 : blockProb μ X 2 (pair2 0 1) = blockProb μ X 2 (pair2 1 0) :=
    blockProb_pair2_01_eq_10 hX
  have hsum : blockProb μ X 2 (pair2 0 0) + blockProb μ X 2 (pair2 0 1) +
      blockProb μ X 2 (pair2 1 0) + blockProb μ X 2 (pair2 1 1) = 1 :=
    sum_blockProb_pair2_eq_one hX
  refine ⟨fun hloc ↦ ?_, fun hdet w y ↦ ?_⟩
  · have hspec := hloc (single2 0) (0 : Fin 2)
    have hsnoc1 : Fin.snoc (tailBlock (Nat.le_succ 0) (single2 0)) (0 : Fin 2) = single2 0 := by
      ext i; fin_cases i; rfl
    rw [blockProb_zero_eq_one, mul_one, snoc_single2, hsnoc1] at hspec
    change blockProb μ X 2 (pair2 0 0) =
      blockProb μ X 1 (single2 0) * blockProb μ X 1 (single2 0) at hspec
    rw [hp0] at hspec
    nlinarith
  · have hw : w = single2 (w 0) := funext fun i ↦ by fin_cases i; rfl
    have hsnoc0 : ∀ a : Fin 2, Fin.snoc (tailBlock (Nat.le_succ 0) (single2 a)) y = single2 y :=
      fun a ↦ by ext i; fin_cases i; rfl
    rw [hw, blockProb_zero_eq_one, mul_one, snoc_single2, hsnoc0]
    change blockProb μ X 2 (pair2 (w 0) y) =
      blockProb μ X 1 (single2 (w 0)) * blockProb μ X 1 (single2 y)
    rw [← h01] at hsum hp1
    rw [sq] at hdet
    rcases sFin2_cases (w 0) with ha | ha <;> rcases sFin2_cases y with hb | hb
    · rw [ha, hb, hp0]
      calc blockProb μ X 2 (pair2 0 0)
          = blockProb μ X 2 (pair2 0 0) * (blockProb μ X 2 (pair2 0 0) +
              blockProb μ X 2 (pair2 0 1) + blockProb μ X 2 (pair2 0 1) +
              blockProb μ X 2 (pair2 1 1)) := by rw [hsum, mul_one]
        _ = (blockProb μ X 2 (pair2 0 0) + blockProb μ X 2 (pair2 0 1)) *
              (blockProb μ X 2 (pair2 0 0) + blockProb μ X 2 (pair2 0 1)) := by
            linear_combination hdet
    · rw [ha, hb, hp0, hp1]
      calc blockProb μ X 2 (pair2 0 1)
          = blockProb μ X 2 (pair2 0 1) * (blockProb μ X 2 (pair2 0 0) +
              blockProb μ X 2 (pair2 0 1) + blockProb μ X 2 (pair2 0 1) +
              blockProb μ X 2 (pair2 1 1)) := by rw [hsum, mul_one]
        _ = (blockProb μ X 2 (pair2 0 0) + blockProb μ X 2 (pair2 0 1)) *
              (blockProb μ X 2 (pair2 0 1) + blockProb μ X 2 (pair2 1 1)) := by
            linear_combination -hdet
    · rw [ha, hb, ← h01, hp0, hp1]
      calc blockProb μ X 2 (pair2 0 1)
          = blockProb μ X 2 (pair2 0 1) * (blockProb μ X 2 (pair2 0 0) +
              blockProb μ X 2 (pair2 0 1) + blockProb μ X 2 (pair2 0 1) +
              blockProb μ X 2 (pair2 1 1)) := by rw [hsum, mul_one]
        _ = (blockProb μ X 2 (pair2 0 1) + blockProb μ X 2 (pair2 1 1)) *
              (blockProb μ X 2 (pair2 0 0) + blockProb μ X 2 (pair2 0 1)) := by
            linear_combination -hdet
    · rw [ha, hb, hp1]
      calc blockProb μ X 2 (pair2 1 1)
          = blockProb μ X 2 (pair2 1 1) * (blockProb μ X 2 (pair2 0 0) +
              blockProb μ X 2 (pair2 0 1) + blockProb μ X 2 (pair2 0 1) +
              blockProb μ X 2 (pair2 1 1)) := by rw [hsum, mul_one]
        _ = (blockProb μ X 2 (pair2 0 1) + blockProb μ X 2 (pair2 1 1)) *
              (blockProb μ X 2 (pair2 0 1) + blockProb μ X 2 (pair2 1 1)) := by
            linear_combination hdet

private lemma balance_pair2_00 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2}
    (hX : IsStationaryProcess X μ) :
    blockProb μ X 2 (pair2 0 0) * (1 - condTransProb μ X 2 (pair2 0 0) 0) =
      blockProb μ X 2 (pair2 0 1) * condTransProb μ X 2 (pair2 1 0) 0 := by
  have hcons := sum_blockProb_cons hX (pair2 0 0)
  rw [Fin.sum_univ_two, cons_pair2, cons_pair2, ← snoc_pair2 0 0 0, ← snoc_pair2 1 0 0,
    blockProb_snoc_eq_mul_condTransProb hX.aemeasurable 2 (pair2 0 0) 0,
    blockProb_snoc_eq_mul_condTransProb hX.aemeasurable 2 (pair2 1 0) 0,
    ← blockProb_pair2_01_eq_10 hX] at hcons
  linarith

private lemma balance_pair2_10 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2}
    (hX : IsStationaryProcess X μ) :
    blockProb μ X 2 (pair2 1 1) * condTransProb μ X 2 (pair2 1 1) 0 =
      blockProb μ X 2 (pair2 0 1) * (1 - condTransProb μ X 2 (pair2 0 1) 0) := by
  have hcons := sum_blockProb_cons hX (pair2 1 0)
  rw [Fin.sum_univ_two, cons_pair2, cons_pair2, ← snoc_pair2 0 1 0, ← snoc_pair2 1 1 0,
    blockProb_snoc_eq_mul_condTransProb hX.aemeasurable 2 (pair2 0 1) 0,
    blockProb_snoc_eq_mul_condTransProb hX.aemeasurable 2 (pair2 1 1) 0,
    ← blockProb_pair2_01_eq_10 hX] at hcons
  linarith

/-- Cleared-denominator necessity for zero initial predictability gain: for any strictly
stationary binary process (`Fin 2`) with strictly positive $2$-block probabilities,
$\mathcal{G}_0 = 0$ implies
$$p(0 \mid 1, 1)\bigl(1 - p(0 \mid 0, 0)\bigr) = p(0 \mid 1, 0)\bigl(1 - p(0 \mid 0, 1)\bigr).$$ -/
theorem cleared_trans_eq_of_predictabilityGain_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2}
    (hX : IsStationaryProcess X μ) (hpos : ∀ w : Fin 2 → Fin 2, 0 < blockProb μ X 2 w)
    (hG : predictabilityGain μ X 0 = 0) :
    condTransProb μ X 2 (pair2 1 1) 0 * (1 - condTransProb μ X 2 (pair2 0 0) 0) =
      condTransProb μ X 2 (pair2 1 0) 0 * (1 - condTransProb μ X 2 (pair2 0 1) 0) := by
  have hdet := (predictabilityGain_zero_iff_blockProb_det hX).1 hG
  have hb00 := balance_pair2_00 hX
  have hb10 := balance_pair2_10 hX
  have h01 : 0 < blockProb μ X 2 (pair2 0 1) := hpos (pair2 0 1)
  have hsq : blockProb μ X 2 (pair2 0 1) ^ 2 *
      (condTransProb μ X 2 (pair2 1 1) 0 * (1 - condTransProb μ X 2 (pair2 0 0) 0)) =
      blockProb μ X 2 (pair2 0 1) ^ 2 *
        (condTransProb μ X 2 (pair2 1 0) 0 * (1 - condTransProb μ X 2 (pair2 0 1) 0)) := by
    calc blockProb μ X 2 (pair2 0 1) ^ 2 *
          (condTransProb μ X 2 (pair2 1 1) 0 * (1 - condTransProb μ X 2 (pair2 0 0) 0))
        = (blockProb μ X 2 (pair2 0 0) * (1 - condTransProb μ X 2 (pair2 0 0) 0)) *
            (blockProb μ X 2 (pair2 1 1) * condTransProb μ X 2 (pair2 1 1) 0) := by
          rw [← hdet]; ring
      _ = (blockProb μ X 2 (pair2 0 1) * condTransProb μ X 2 (pair2 1 0) 0) *
            (blockProb μ X 2 (pair2 0 1) * (1 - condTransProb μ X 2 (pair2 0 1) 0)) := by
          rw [hb00, hb10]
      _ = blockProb μ X 2 (pair2 0 1) ^ 2 *
            (condTransProb μ X 2 (pair2 1 0) 0 * (1 - condTransProb μ X 2 (pair2 0 1) 0)) := by
          ring
  exact mul_left_cancel₀ (sq_pos_of_pos h01).ne' hsq

/-- Cleared-denominator sufficiency for zero initial predictability gain: for any strictly
stationary binary process (`Fin 2`), if the cleared-denominator relation
$$p(0 \mid 1, 1)\bigl(1 - p(0 \mid 0, 0)\bigr) = p(0 \mid 1, 0)\bigl(1 - p(0 \mid 0, 1)\bigr)$$
holds and the transition probabilities avoid the reducible boundary faces (specifically,
`(0 < p(0|1,0) ∨ p(0|0,0) < 1) ∧ (0 < p(0|1,1) ∨ p(0|0,1) < 1)` and
`0 < blockProb μ X 2 (pair2 0 1)`), then $\mathcal{G}_0 = 0$. -/
theorem predictabilityGain_zero_of_condTransProb_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2}
    (hX : IsStationaryProcess X μ) (h01_pos : 0 < blockProb μ X 2 (pair2 0 1))
    (hnd1 : 0 < condTransProb μ X 2 (pair2 1 0) 0 ∨ condTransProb μ X 2 (pair2 0 0) 0 < 1)
    (hnd2 : 0 < condTransProb μ X 2 (pair2 1 1) 0 ∨ condTransProb μ X 2 (pair2 0 1) 0 < 1)
    (hmul : condTransProb μ X 2 (pair2 1 1) 0 * (1 - condTransProb μ X 2 (pair2 0 0) 0) =
      condTransProb μ X 2 (pair2 1 0) 0 * (1 - condTransProb μ X 2 (pair2 0 1) 0)) :
    predictabilityGain μ X 0 = 0 := by
  rw [predictabilityGain_zero_iff_blockProb_det hX]
  set π00 := blockProb μ X 2 (pair2 0 0)
  set π01 := blockProb μ X 2 (pair2 0 1)
  set π11 := blockProb μ X 2 (pair2 1 1)
  set p00 := condTransProb μ X 2 (pair2 0 0) 0
  set p01 := condTransProb μ X 2 (pair2 0 1) 0
  set p10 := condTransProb μ X 2 (pair2 1 0) 0
  set p11 := condTransProb μ X 2 (pair2 1 1) 0
  have hb00 : π00 * (1 - p00) = π01 * p10 := balance_pair2_00 hX
  have hb10 : π11 * p11 = π01 * (1 - p01) := balance_pair2_10 hX
  have ha_pos : 0 < 1 - p00 := by
    rcases hnd1 with hp10 | hp00
    · by_contra! hle
      have h0 : 1 - p00 = 0 :=
        le_antisymm hle (sub_nonneg.mpr (condTransProb_le_one hX.aemeasurable _ _ _))
      rw [h0, mul_zero] at hb00
      linarith [mul_pos h01_pos hp10]
    · exact sub_pos.mpr hp00
  have hc_pos : 0 < p11 := by
    rcases hnd2 with hp11 | hp01
    · exact hp11
    · by_contra! hle
      have h0 : p11 = 0 := le_antisymm hle (condTransProb_nonneg _ _ _ _ _)
      rw [h0, mul_zero] at hb10
      linarith [mul_pos h01_pos (sub_pos.mpr hp01)]
  have hprod_eq : (1 - p00) * p11 * (π00 * π11) = (1 - p00) * p11 * π01 ^ 2 := by
    calc (1 - p00) * p11 * (π00 * π11)
        = (π00 * (1 - p00)) * (π11 * p11) := by ring
      _ = (π01 * p10) * (π01 * (1 - p01)) := by rw [hb00, hb10]
      _ = (p10 * (1 - p01)) * π01 ^ 2 := by ring
      _ = (p11 * (1 - p00)) * π01 ^ 2 := by rw [hmul]
      _ = (1 - p00) * p11 * π01 ^ 2 := by ring
  exact mul_left_cancel₀ (mul_pos ha_pos hc_pos).ne' hprod_eq

/-- Cleared-product characterization of zero initial predictability gain: for any strictly
stationary binary process (`Fin 2`) with strictly positive $2$-block probabilities and boundary
non-degeneracy `(0 < p(0|1,0) ∨ p(0|0,0) < 1) ∧ (0 < p(0|1,1) ∨ p(0|0,1) < 1)`,
$$\mathcal{G}_0 = 0 \iff
p(0 \mid 1, 1)\bigl(1 - p(0 \mid 0, 0)\bigr) = p(0 \mid 1, 0)\bigl(1 - p(0 \mid 0, 1)\bigr).$$ -/
theorem predictabilityGain_zero_iff_condTransProb_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2}
    (hX : IsStationaryProcess X μ) (hpos : ∀ w : Fin 2 → Fin 2, 0 < blockProb μ X 2 w)
    (hnd1 : 0 < condTransProb μ X 2 (pair2 1 0) 0 ∨ condTransProb μ X 2 (pair2 0 0) 0 < 1)
    (hnd2 : 0 < condTransProb μ X 2 (pair2 1 1) 0 ∨ condTransProb μ X 2 (pair2 0 1) 0 < 1) :
    predictabilityGain μ X 0 = 0 ↔
      condTransProb μ X 2 (pair2 1 1) 0 * (1 - condTransProb μ X 2 (pair2 0 0) 0) =
        condTransProb μ X 2 (pair2 1 0) 0 * (1 - condTransProb μ X 2 (pair2 0 1) 0) :=
  ⟨cleared_trans_eq_of_predictabilityGain_zero hX hpos,
   predictabilityGain_zero_of_condTransProb_mul hX (hpos (pair2 0 1)) hnd1 hnd2⟩

/-- Ratio characterization of zero initial predictability gain: for any strictly stationary
binary process (`Fin 2`) with strictly positive $2$-block probabilities, non-zero denominators
`0 < p(0|1,0)` and `p(0|0,0) < 1`, and upper-right non-degeneracy
`0 < p(0|1,1) ∨ p(0|0,1) < 1`,
$$\mathcal{G}_0 = 0 \iff
\frac{p(0 \mid 1, 1)}{p(0 \mid 1, 0)} = \frac{1 - p(0 \mid 0, 1)}{1 - p(0 \mid 0, 0)}.$$ -/
theorem predictabilityGain_zero_iff_condTransProb_ratio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2}
    (hX : IsStationaryProcess X μ) (hpos : ∀ w : Fin 2 → Fin 2, 0 < blockProb μ X 2 w)
    (hp10 : 0 < condTransProb μ X 2 (pair2 1 0) 0)
    (hp00 : condTransProb μ X 2 (pair2 0 0) 0 < 1)
    (hnd2 : 0 < condTransProb μ X 2 (pair2 1 1) 0 ∨ condTransProb μ X 2 (pair2 0 1) 0 < 1) :
    predictabilityGain μ X 0 = 0 ↔
      condTransProb μ X 2 (pair2 1 1) 0 / condTransProb μ X 2 (pair2 1 0) 0 =
        (1 - condTransProb μ X 2 (pair2 0 1) 0) /
          (1 - condTransProb μ X 2 (pair2 0 0) 0) := by
  rw [predictabilityGain_zero_iff_condTransProb_mul hX hpos (Or.inl hp10) hnd2,
    div_eq_div_iff hp10.ne' (sub_pos.mpr hp00).ne',
    mul_comm (1 - condTransProb μ X 2 (pair2 0 1) 0)]

/-- Ratio characterization of zero initial predictability gain for explicit $2$nd-order Markov
kernels: specialization of `predictabilityGain_zero_iff_condTransProb_ratio` to
`orderMarkovProcess` generated by a $2$nd-order binary kernel `Q` and strictly positive stationary
$2$-block law `π`. -/
theorem predictabilityGain_order2_zero_iff_ratio
    (Q : (Fin 2 → Fin 2) → PMF (Fin 2)) (π : PMF (Fin 2 → Fin 2))
    (hπ : IsStationaryBlockLaw (by omega : 1 ≤ 2) Q π)
    (hπ_pos : ∀ w : Fin 2 → Fin 2, 0 < (π w).toReal)
    (hp10 : 0 < (Q (pair2 1 0) 0).toReal) (hp00 : (Q (pair2 0 0) 0).toReal < 1)
    (hnd2 : 0 < (Q (pair2 1 1) 0).toReal ∨ (Q (pair2 0 1) 0).toReal < 1) :
    predictabilityGain
        (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q))
        (orderMarkovProcess (by omega : 1 ≤ 2)) 0 = 0 ↔
      (Q (pair2 1 1) 0).toReal / (Q (pair2 1 0) 0).toReal =
        (1 - (Q (pair2 0 1) 0).toReal) / (1 - (Q (pair2 0 0) 0).toReal) := by
  let μ := TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q)
  let X := orderMarkovProcess (α := Fin 2) (by omega : 1 ≤ 2)
  have hstat := isStationaryProcess_orderMarkovProcess_of_isStationaryBlockLaw
    (by omega : 1 ≤ 2) Q π hπ
  have hpos : ∀ w : Fin 2 → Fin 2, 0 < blockProb μ X 2 w := fun w ↦ by
    rw [blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2) Q π w]; exact hπ_pos w
  have hc : ∀ w : Fin 2 → Fin 2, condTransProb μ X 2 w 0 = (Q w 0).toReal := fun w ↦
    condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2) Q π w 0 (hpos w)
  rw [predictabilityGain_zero_iff_condTransProb_ratio hstat hpos
    (hc (pair2 1 0) ▸ hp10) (hc (pair2 0 0) ▸ hp00)
    (by rcases hnd2 with h | h <;> [exact Or.inl (hc (pair2 1 1) ▸ h);
      exact Or.inr (hc (pair2 0 1) ▸ h)]),
    hc (pair2 1 1), hc (pair2 1 0), hc (pair2 0 1), hc (pair2 0 0)]

/-- Verification that the binary order-$2$ benchmark `fig6Process` (`p(0|0,0) = 1/2`,
`p(0|0,1) = 4/5`, `p(0|1,0) = 3/5`, `p(0|1,1) = 6/25`) satisfies every non-degeneracy hypothesis
and the conditional transition ratio identity, yielding $\mathcal{G}_0 = 0$ even though $m = 2$. -/
theorem fig6Process_satisfies_prop6 :
    (∀ w : Fin 2 → Fin 2, 0 < blockProb fig6Measure fig6Process 2 w) ∧
      0 < condTransProb fig6Measure fig6Process 2 (pair2 1 0) 0 ∧
      condTransProb fig6Measure fig6Process 2 (pair2 0 0) 0 < 1 ∧
      0 < condTransProb fig6Measure fig6Process 2 (pair2 1 1) 0 ∧
      condTransProb fig6Measure fig6Process 2 (pair2 1 1) 0 /
          condTransProb fig6Measure fig6Process 2 (pair2 1 0) 0 =
        (1 - condTransProb fig6Measure fig6Process 2 (pair2 0 1) 0) /
          (1 - condTransProb fig6Measure fig6Process 2 (pair2 0 0) 0) ∧
      predictabilityGain fig6Measure fig6Process 0 = 0 := by
  have hproc : fig6Process = orderMarkovProcess (by omega : 1 ≤ 2) := rfl
  have hpos : ∀ w : Fin 2 → Fin 2, 0 < blockProb fig6Measure fig6Process 2 w := fun w ↦ by
    rw [fig6Measure_def, hproc,
      blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2) fig6Transition fig6Stationary w,
      fig6Stationary_toReal, fig6StatReal_apply]
    split_ifs <;> positivity
  have hc00 : condTransProb fig6Measure fig6Process 2 (pair2 0 0) 0 = 1 / 2 := by
    rw [fig6Measure_def, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      fig6Transition fig6Stationary (pair2 0 0) 0 (hpos _), fig6Transition_apply]
    norm_num
  have hc01 : condTransProb fig6Measure fig6Process 2 (pair2 0 1) 0 = 4 / 5 := by
    rw [fig6Measure_def, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      fig6Transition fig6Stationary (pair2 0 1) 0 (hpos _), fig6Transition_apply]
    norm_num
  have hc10 : condTransProb fig6Measure fig6Process 2 (pair2 1 0) 0 = 3 / 5 := by
    rw [fig6Measure_def, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      fig6Transition fig6Stationary (pair2 1 0) 0 (hpos _), fig6Transition_apply]
    norm_num
  have hc11 : condTransProb fig6Measure fig6Process 2 (pair2 1 1) 0 = 6 / 25 := by
    rw [fig6Measure_def, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      fig6Transition fig6Stationary (pair2 1 1) 0 (hpos _), fig6Transition_apply]
    norm_num
  have hp10 : 0 < condTransProb fig6Measure fig6Process 2 (pair2 1 0) 0 := by rw [hc10]; norm_num
  have hp00 : condTransProb fig6Measure fig6Process 2 (pair2 0 0) 0 < 1 := by rw [hc00]; norm_num
  have hp11 : 0 < condTransProb fig6Measure fig6Process 2 (pair2 1 1) 0 := by rw [hc11]; norm_num
  have hrat :
      condTransProb fig6Measure fig6Process 2 (pair2 1 1) 0 /
          condTransProb fig6Measure fig6Process 2 (pair2 1 0) 0 =
        (1 - condTransProb fig6Measure fig6Process 2 (pair2 0 1) 0) /
          (1 - condTransProb fig6Measure fig6Process 2 (pair2 0 0) 0) := by
    rw [hc00, hc01, hc10, hc11]; norm_num
  exact ⟨hpos, hp10, hp00, hp11, hrat,
    (predictabilityGain_zero_iff_condTransProb_ratio isStationaryProcess_fig6Process hpos
      hp10 hp00 (Or.inl hp11)).2 hrat⟩

/-! ### Second-Order Binary Counterexamples -/

/-- Second-order binary transition kernel with `p(0|0,0) = 1`, `p(0|0,1) = 1/4`, `p(0|1,0) = 0`,
and `p(0|1,1) = 1/2`. -/
def prop6CexATransition : (Fin 2 → Fin 2) → PMF (Fin 2) :=
  fun u ↦
    if u 0 = 0 then
      if u 1 = 0 then fin2PMF 1 (by norm_num) (by norm_num)
      else fin2PMF (1 / 4) (by norm_num) (by norm_num)
    else
      if u 1 = 0 then fin2PMF 0 (by norm_num) (by norm_num)
      else fin2PMF (1 / 2) (by norm_num) (by norm_num)

/-- Real-valued stationary $2$-block weights for `prop6CexATransition`:
`π(0,0) = 1/8`, `π(0,1) = 1/4`, `π(1,0) = 1/4`, `π(1,1) = 3/8`. -/
def prop6CexAStatReal (u : Fin 2 → Fin 2) : ℝ :=
  if u 0 = 0 then
    if u 1 = 0 then 1 / 8 else 1 / 4
  else
    if u 1 = 0 then 1 / 4 else 3 / 8

/-- Stationary $2$-block distribution of `prop6CexATransition`. -/
def prop6CexAStationary : PMF (Fin 2 → Fin 2) :=
  realPMF prop6CexAStatReal (fun u ↦ by dsimp [prop6CexAStatReal]; split_ifs <;> positivity) (by
    rw [sSum_fin_two, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, prop6CexAStatReal, pair2_zero, pair2_one]
    norm_num)

@[simp]
private lemma prop6CexAStationary_toReal (u : Fin 2 → Fin 2) :
    (prop6CexAStationary u).toReal = prop6CexAStatReal u := realPMF_toReal _ _ _ u

/-- Stationary Markov path measure on `ℕ → Fin 2 → Fin 2` for `prop6CexATransition`. -/
def prop6CexAMeasure : Measure (ℕ → Fin 2 → Fin 2) :=
  TauCeti.Probability.markovChainLaw prop6CexAStationary.toMeasure
    (orderMarkovKernel prop6CexATransition)

/-- Coordinate process on `ℕ → Fin 2` for `prop6CexATransition`. -/
def prop6CexAProcess (n : ℕ) (ω : ℕ → Fin 2 → Fin 2) : Fin 2 :=
  orderMarkovProcess (by omega : 1 ≤ 2) n ω

/-- `prop6CexAMeasure` is a probability measure. -/
instance isProbabilityMeasure_prop6CexAMeasure : IsProbabilityMeasure prop6CexAMeasure := by
  dsimp only [prop6CexAMeasure]
  infer_instance

private lemma isStationaryBlockLaw_fin2_of (Q : (Fin 2 → Fin 2) → PMF (Fin 2))
    (π : PMF (Fin 2 → Fin 2))
    (h : ∀ a b : Fin 2, (π (pair2 a b)).toReal =
      (π (pair2 0 a)).toReal * (Q (pair2 0 a) b).toReal +
        (π (pair2 1 a)).toReal * (Q (pair2 1 a) b).toReal) :
    IsStationaryBlockLaw (by omega : 1 ≤ 2) Q π := by
  intro v
  have hv : v = pair2 (v 0) (v 1) := by ext i; fin_cases i <;> rfl
  rw [hv]
  generalize v 0 = a; generalize v 1 = b
  rw [h a b, sSum_fin_two, Fin.sum_univ_two]
  simp_rw [Fin.sum_univ_two]
  have hlast : pair2 a b ⟨2 - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = b := rfl
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  rw [hlast]
  simp only [Nat.reduceSub, Fin.forall_fin_one, Fin.val_zero, zero_add, h0, h1,
    pair2_zero, pair2_one]
  rcases sFin2_cases a with rfl | rfl <;> rcases sFin2_cases b with rfl | rfl <;>
    simp

/-- Strict stationarity of `prop6CexAProcess` under `prop6CexAMeasure`. -/
theorem isStationaryProcess_prop6CexA : IsStationaryProcess prop6CexAProcess prop6CexAMeasure := by
  refine isStationaryProcess_orderMarkovProcess_of_isStationaryBlockLaw (by omega : 1 ≤ 2)
    prop6CexATransition prop6CexAStationary
    (isStationaryBlockLaw_fin2_of prop6CexATransition prop6CexAStationary fun a b ↦ ?_)
  rcases sFin2_cases a with rfl | rfl <;> rcases sFin2_cases b with rfl | rfl <;>
    · simp only [prop6CexAStationary_toReal, prop6CexAStatReal, prop6CexATransition,
        pair2_zero, pair2_one, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        fin2PMF_apply_zero, fin2PMF_apply_one]
      norm_num

private lemma prop6CexA_prefix1_iff (a b : Fin 2) :
    (∀ i : Fin 1, pair2 a b ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega : 1 ≤ 2)⟩ = single2 0 i) ↔
      a = 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Minimal memory order of `prop6CexAProcess` is `m = 2`. -/
theorem processMemory_prop6CexA :
    HasFiniteMemory prop6CexAMeasure prop6CexAProcess ∧
      processMemory prop6CexAMeasure prop6CexAProcess = 2 ∧
      0 < predictabilityGain prop6CexAMeasure prop6CexAProcess 1 := by
  refine processMemory_eq_of_hasMarkovMemory isStationaryProcess_prop6CexA (by omega)
    (hasMarkovMemory_orderMarkovProcess (by omega) prop6CexATransition prop6CexAStationary) ?_
  rw [hasMarkovMemory_def]; push Not
  refine ⟨2, by omega, pair2 0 0, 0, ?_⟩
  have hproc : prop6CexAProcess = orderMarkovProcess (by omega : 1 ≤ 2) := rfl
  have hsnoc : (Fin.snoc (pair2 0 0) (0 : Fin 2) : Fin 3 → Fin 2) = triple2 0 0 0 :=
    snoc_pair2 0 0 0
  have htail : tailBlock (Nat.le_succ 1) (pair2 0 0) = single2 0 := by
    ext i; fin_cases i; rfl
  have hsnoc_tail : (Fin.snoc (single2 0) (0 : Fin 2) : Fin 2 → Fin 2) = pair2 0 0 :=
    snoc_single2 0 0
  have hbp1 : blockProb prop6CexAMeasure prop6CexAProcess 1 (single2 0) = 3 / 8 := by
    rw [prop6CexAMeasure, hproc,
      blockProb_orderMarkovProcess_le (by omega : 1 ≤ 2) prop6CexATransition
        prop6CexAStationary (by omega : 1 ≤ 2),
      sSum_fin_two, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, prop6CexAStationary_toReal, prop6CexA_prefix1_iff,
      prop6CexAStatReal, pair2_zero, pair2_one]
    norm_num
  have hbp2 : blockProb prop6CexAMeasure prop6CexAProcess 2 (pair2 0 0) = 1 / 8 := by
    rw [prop6CexAMeasure, hproc,
      blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2) prop6CexATransition prop6CexAStationary,
      prop6CexAStationary_toReal, prop6CexAStatReal]
    norm_num
  have hbp3 : blockProb prop6CexAMeasure prop6CexAProcess 3 (triple2 0 0 0) = 1 / 8 := by
    rw [← snoc_pair2 0 0 0, prop6CexAMeasure, hproc,
      blockProb_orderMarkovProcess_succ_eq (by omega : 1 ≤ 2) prop6CexATransition
        prop6CexAStationary (pair2 0 0) 0,
      prop6CexAStationary_toReal, prop6CexAStatReal]
    norm_num [prop6CexATransition]
  rw [hsnoc, htail, hsnoc_tail, hbp1, hbp2, hbp3]
  norm_num

/-- Every $2$-block has strictly positive probability under `prop6CexAMeasure`. -/
theorem blockProb_prop6CexA_pos (w : Fin 2 → Fin 2) :
    0 < blockProb prop6CexAMeasure prop6CexAProcess 2 w := by
  have hproc : prop6CexAProcess = orderMarkovProcess (by omega : 1 ≤ 2) := rfl
  rw [prop6CexAMeasure, hproc,
    blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2) prop6CexATransition prop6CexAStationary w,
    prop6CexAStationary_toReal, prop6CexAStatReal]
  split_ifs <;> positivity

/-- Boundary-degenerate $2$nd-order binary witness: `prop6CexAProcess` has minimal memory `m = 2`,
strictly positive $2$-block support, and satisfies the conditional transition ratio identity in both
ratio and cleared-product forms while
`0 < predictabilityGain prop6CexAMeasure prop6CexAProcess 0`. -/
theorem prop6CexA_refutes_unrepaired_prop6 :
    condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 1 1) 0 /
        condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 1 0) 0 =
      (1 - condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 0 1) 0) /
        (1 - condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 0 0) 0) ∧
    condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 1 1) 0 *
        (1 - condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 0 0) 0) =
      condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 1 0) 0 *
        (1 - condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 0 1) 0) ∧
    0 < predictabilityGain prop6CexAMeasure prop6CexAProcess 0 := by
  have hproc : prop6CexAProcess = orderMarkovProcess (by omega : 1 ≤ 2) := rfl
  have hc00 : condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 0 0) 0 = 1 := by
    rw [prop6CexAMeasure, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      prop6CexATransition prop6CexAStationary (pair2 0 0) 0 (blockProb_prop6CexA_pos _)]
    norm_num [prop6CexATransition]
  have hc01 : condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 0 1) 0 = 1 / 4 := by
    rw [prop6CexAMeasure, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      prop6CexATransition prop6CexAStationary (pair2 0 1) 0 (blockProb_prop6CexA_pos _)]
    norm_num [prop6CexATransition]
  have hc10 : condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 1 0) 0 = 0 := by
    rw [prop6CexAMeasure, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      prop6CexATransition prop6CexAStationary (pair2 1 0) 0 (blockProb_prop6CexA_pos _)]
    norm_num [prop6CexATransition]
  have hc11 : condTransProb prop6CexAMeasure prop6CexAProcess 2 (pair2 1 1) 0 = 1 / 2 := by
    rw [prop6CexAMeasure, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      prop6CexATransition prop6CexAStationary (pair2 1 1) 0 (blockProb_prop6CexA_pos _)]
    norm_num [prop6CexATransition]
  have hG : 0 < predictabilityGain prop6CexAMeasure prop6CexAProcess 0 := by
    refine lt_of_le_of_ne (predictabilityGain_nonneg isStationaryProcess_prop6CexA 0) fun heq ↦ ?_
    have hdet :=
      (predictabilityGain_zero_iff_blockProb_det isStationaryProcess_prop6CexA).1 heq.symm
    have h00 : blockProb prop6CexAMeasure prop6CexAProcess 2 (pair2 0 0) = 1 / 8 := by
      rw [prop6CexAMeasure, hproc, blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
        prop6CexATransition prop6CexAStationary, prop6CexAStationary_toReal, prop6CexAStatReal]
      norm_num
    have h01 : blockProb prop6CexAMeasure prop6CexAProcess 2 (pair2 0 1) = 1 / 4 := by
      rw [prop6CexAMeasure, hproc, blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
        prop6CexATransition prop6CexAStationary, prop6CexAStationary_toReal, prop6CexAStatReal]
      norm_num
    have h11 : blockProb prop6CexAMeasure prop6CexAProcess 2 (pair2 1 1) = 3 / 8 := by
      rw [prop6CexAMeasure, hproc, blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
        prop6CexATransition prop6CexAStationary, prop6CexAStationary_toReal, prop6CexAStatReal]
      norm_num
    rw [h00, h01, h11] at hdet
    norm_num at hdet
  refine ⟨?_, ?_, hG⟩
  · rw [hc00, hc01, hc10, hc11]; norm_num
  · rw [hc00, hc01, hc10, hc11]; norm_num

/-- Second-order binary transition kernel with `p(0|0,0) = 0`, `p(0|0,1) = 1`, `p(0|1,0) = 1`,
and `p(0|1,1) = 0`. -/
def prop6CexBTransition : (Fin 2 → Fin 2) → PMF (Fin 2) :=
  fun u ↦
    if u 0 = 0 then
      if u 1 = 0 then fin2PMF 0 (by norm_num) (by norm_num)
      else fin2PMF 1 (by norm_num) (by norm_num)
    else
      if u 1 = 0 then fin2PMF 1 (by norm_num) (by norm_num)
      else fin2PMF 0 (by norm_num) (by norm_num)

/-- Real-valued stationary $2$-block weights for `prop6CexBTransition`:
`π(0,0) = 1/6`, `π(0,1) = 1/6`, `π(1,0) = 1/6`, `π(1,1) = 1/2`. -/
def prop6CexBStatReal (u : Fin 2 → Fin 2) : ℝ :=
  if u 0 = 1 ∧ u 1 = 1 then 1 / 2 else 1 / 6

/-- Stationary $2$-block distribution of `prop6CexBTransition`. -/
def prop6CexBStationary : PMF (Fin 2 → Fin 2) :=
  realPMF prop6CexBStatReal (fun u ↦ by dsimp [prop6CexBStatReal]; split_ifs <;> positivity) (by
    rw [sSum_fin_two, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two]
    simp only [prop6CexBStatReal, pair2_zero, pair2_one, Fin.isValue, Fin.reduceEq,
      and_self, and_true, true_and, ↓reduceIte]
    norm_num)

@[simp]
private lemma prop6CexBStationary_toReal (u : Fin 2 → Fin 2) :
    (prop6CexBStationary u).toReal = prop6CexBStatReal u := realPMF_toReal _ _ _ u

/-- Stationary Markov path measure on `ℕ → Fin 2 → Fin 2` for `prop6CexBTransition`. -/
def prop6CexBMeasure : Measure (ℕ → Fin 2 → Fin 2) :=
  TauCeti.Probability.markovChainLaw prop6CexBStationary.toMeasure
    (orderMarkovKernel prop6CexBTransition)

/-- Coordinate process on `ℕ → Fin 2` for `prop6CexBTransition`. -/
def prop6CexBProcess (n : ℕ) (ω : ℕ → Fin 2 → Fin 2) : Fin 2 :=
  orderMarkovProcess (by omega : 1 ≤ 2) n ω

/-- `prop6CexBMeasure` is a probability measure. -/
instance isProbabilityMeasure_prop6CexBMeasure : IsProbabilityMeasure prop6CexBMeasure := by
  dsimp only [prop6CexBMeasure]
  infer_instance

/-- Strict stationarity of `prop6CexBProcess` under `prop6CexBMeasure`. -/
theorem isStationaryProcess_prop6CexB : IsStationaryProcess prop6CexBProcess prop6CexBMeasure := by
  refine isStationaryProcess_orderMarkovProcess_of_isStationaryBlockLaw (by omega : 1 ≤ 2)
    prop6CexBTransition prop6CexBStationary
    (isStationaryBlockLaw_fin2_of prop6CexBTransition prop6CexBStationary fun a b ↦ ?_)
  rcases sFin2_cases a with rfl | rfl <;> rcases sFin2_cases b with rfl | rfl <;>
    · simp only [prop6CexBStationary_toReal, prop6CexBStatReal, prop6CexBTransition,
        pair2_zero, pair2_one, Fin.isValue, Fin.reduceEq, and_self, and_true, true_and,
        ↓reduceIte, fin2PMF_apply_zero, fin2PMF_apply_one]
      norm_num

/-- Minimal memory order of `prop6CexBProcess` is `m = 2`. -/
theorem processMemory_prop6CexB :
    HasFiniteMemory prop6CexBMeasure prop6CexBProcess ∧
      processMemory prop6CexBMeasure prop6CexBProcess = 2 ∧
      0 < predictabilityGain prop6CexBMeasure prop6CexBProcess 1 := by
  refine processMemory_eq_of_hasMarkovMemory isStationaryProcess_prop6CexB (by omega)
    (hasMarkovMemory_orderMarkovProcess (by omega) prop6CexBTransition prop6CexBStationary) ?_
  rw [hasMarkovMemory_def]; push Not
  refine ⟨2, by omega, pair2 0 0, 0, ?_⟩
  have hproc : prop6CexBProcess = orderMarkovProcess (by omega : 1 ≤ 2) := rfl
  have hsnoc : (Fin.snoc (pair2 0 0) (0 : Fin 2) : Fin 3 → Fin 2) = triple2 0 0 0 :=
    snoc_pair2 0 0 0
  have htail : tailBlock (Nat.le_succ 1) (pair2 0 0) = single2 0 := by
    ext i; fin_cases i; rfl
  have hsnoc_tail : (Fin.snoc (single2 0) (0 : Fin 2) : Fin 2 → Fin 2) = pair2 0 0 :=
    snoc_single2 0 0
  have hbp1 : blockProb prop6CexBMeasure prop6CexBProcess 1 (single2 0) = 1 / 3 := by
    rw [prop6CexBMeasure, hproc,
      blockProb_orderMarkovProcess_le (by omega : 1 ≤ 2) prop6CexBTransition
        prop6CexBStationary (by omega : 1 ≤ 2),
      sSum_fin_two, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, prop6CexBStationary_toReal, prop6CexA_prefix1_iff,
      prop6CexBStatReal, pair2_zero, pair2_one]
    norm_num
  have hbp2 : blockProb prop6CexBMeasure prop6CexBProcess 2 (pair2 0 0) = 1 / 6 := by
    rw [prop6CexBMeasure, hproc,
      blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2) prop6CexBTransition prop6CexBStationary,
      prop6CexBStationary_toReal, prop6CexBStatReal]
    norm_num
  have hbp3 : blockProb prop6CexBMeasure prop6CexBProcess 3 (triple2 0 0 0) = 0 := by
    rw [← snoc_pair2 0 0 0, prop6CexBMeasure, hproc,
      blockProb_orderMarkovProcess_succ_eq (by omega : 1 ≤ 2) prop6CexBTransition
        prop6CexBStationary (pair2 0 0) 0,
      prop6CexBStationary_toReal, prop6CexBStatReal]
    norm_num [prop6CexBTransition]
  rw [hsnoc, htail, hsnoc_tail, hbp1, hbp2, hbp3]
  norm_num

/-- Every $2$-block has strictly positive probability under `prop6CexBMeasure`. -/
theorem blockProb_prop6CexB_pos (w : Fin 2 → Fin 2) :
    0 < blockProb prop6CexBMeasure prop6CexBProcess 2 w := by
  have hproc : prop6CexBProcess = orderMarkovProcess (by omega : 1 ≤ 2) := rfl
  rw [prop6CexBMeasure, hproc,
    blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2) prop6CexBTransition prop6CexBStationary w,
    prop6CexBStationary_toReal, prop6CexBStatReal]
  split_ifs <;> positivity

/-- Reducible $2$nd-order binary witness with non-zero ratio denominators: `prop6CexBProcess` has
minimal memory `m = 2`, strictly positive $2$-block support, strictly positive denominators
`p(0|1,0) = 1 > 0` and `1 - p(0|0,0) = 1 > 0`, and satisfies the conditional transition ratio
identity (`0 / 1 = (1 - 1) / 1`) while
`0 < predictabilityGain prop6CexBMeasure prop6CexBProcess 0`. -/
theorem prop6CexB_refutes_unrepaired_prop6 :
    0 < condTransProb prop6CexBMeasure prop6CexBProcess 2 (pair2 1 0) 0 ∧
      condTransProb prop6CexBMeasure prop6CexBProcess 2 (pair2 0 0) 0 < 1 ∧
      condTransProb prop6CexBMeasure prop6CexBProcess 2 (pair2 1 1) 0 /
          condTransProb prop6CexBMeasure prop6CexBProcess 2 (pair2 1 0) 0 =
        (1 - condTransProb prop6CexBMeasure prop6CexBProcess 2 (pair2 0 1) 0) /
          (1 - condTransProb prop6CexBMeasure prop6CexBProcess 2 (pair2 0 0) 0) ∧
      0 < predictabilityGain prop6CexBMeasure prop6CexBProcess 0 := by
  have hproc : prop6CexBProcess = orderMarkovProcess (by omega : 1 ≤ 2) := rfl
  have hc00 : condTransProb prop6CexBMeasure prop6CexBProcess 2 (pair2 0 0) 0 = 0 := by
    rw [prop6CexBMeasure, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      prop6CexBTransition prop6CexBStationary (pair2 0 0) 0 (blockProb_prop6CexB_pos _)]
    norm_num [prop6CexBTransition]
  have hc01 : condTransProb prop6CexBMeasure prop6CexBProcess 2 (pair2 0 1) 0 = 1 := by
    rw [prop6CexBMeasure, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      prop6CexBTransition prop6CexBStationary (pair2 0 1) 0 (blockProb_prop6CexB_pos _)]
    norm_num [prop6CexBTransition]
  have hc10 : condTransProb prop6CexBMeasure prop6CexBProcess 2 (pair2 1 0) 0 = 1 := by
    rw [prop6CexBMeasure, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      prop6CexBTransition prop6CexBStationary (pair2 1 0) 0 (blockProb_prop6CexB_pos _)]
    norm_num [prop6CexBTransition]
  have hc11 : condTransProb prop6CexBMeasure prop6CexBProcess 2 (pair2 1 1) 0 = 0 := by
    rw [prop6CexBMeasure, hproc, condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
      prop6CexBTransition prop6CexBStationary (pair2 1 1) 0 (blockProb_prop6CexB_pos _)]
    norm_num [prop6CexBTransition]
  have hG : 0 < predictabilityGain prop6CexBMeasure prop6CexBProcess 0 := by
    refine lt_of_le_of_ne (predictabilityGain_nonneg isStationaryProcess_prop6CexB 0) fun heq ↦ ?_
    have hdet :=
      (predictabilityGain_zero_iff_blockProb_det isStationaryProcess_prop6CexB).1 heq.symm
    have h00 : blockProb prop6CexBMeasure prop6CexBProcess 2 (pair2 0 0) = 1 / 6 := by
      rw [prop6CexBMeasure, hproc, blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
        prop6CexBTransition prop6CexBStationary, prop6CexBStationary_toReal, prop6CexBStatReal]
      norm_num
    have h01 : blockProb prop6CexBMeasure prop6CexBProcess 2 (pair2 0 1) = 1 / 6 := by
      rw [prop6CexBMeasure, hproc, blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
        prop6CexBTransition prop6CexBStationary, prop6CexBStationary_toReal, prop6CexBStatReal]
      norm_num
    have h11 : blockProb prop6CexBMeasure prop6CexBProcess 2 (pair2 1 1) = 1 / 2 := by
      rw [prop6CexBMeasure, hproc, blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2)
        prop6CexBTransition prop6CexBStationary, prop6CexBStationary_toReal, prop6CexBStatReal]
      norm_num
    rw [h00, h01, h11] at hdet
    norm_num at hdet
  refine ⟨?_, ?_, ?_, hG⟩
  · rw [hc10]; norm_num
  · rw [hc00]; norm_num
  · rw [hc00, hc01, hc10, hc11]; norm_num

/-- **Joint Intended-Domain Non-Vacuity**: simultaneously witnesses non-degenerate strictly
stationary finite-alphabet stochastic processes satisfying all standing and local hypotheses of the
paper's main theorems across Markov orders `m = 1` (`fig2Process`), `m = 2` (`fig6Process` with
$\mathcal{G}_0 = 0$), and `m = 3` (`fig1Process`), together with positive first-order gain on
`binaryFirstOrderProcess`. -/
theorem joint_intended_domain_nonvacuity :
    (IsStationaryProcess fig2Process fig2Measure ∧
      HasFiniteMemory fig2Measure fig2Process ∧
      processMemory fig2Measure fig2Process = 1 ∧
      0 < predictabilityGain fig2Measure fig2Process 0) ∧
    (IsStationaryProcess fig6Process fig6Measure ∧
      HasFiniteMemory fig6Measure fig6Process ∧
      processMemory fig6Measure fig6Process = 2 ∧
      predictabilityGain fig6Measure fig6Process 0 = 0) ∧
    (IsStationaryProcess fig1Process fig1Measure ∧
      HasFiniteMemory fig1Measure fig1Process ∧
      processMemory fig1Measure fig1Process = 3 ∧
      0 < predictabilityGain fig1Measure fig1Process 2) ∧
    (IsStationaryProcess binaryFirstOrderProcess
        (binaryFirstOrderMeasure (3 / 4) (2 / 3)) ∧
      0 < predictabilityGain (binaryFirstOrderMeasure (3 / 4) (2 / 3))
        binaryFirstOrderProcess 0) := by
  have hstat0 : IsStationaryProcess binaryFirstOrderProcess
      (binaryFirstOrderMeasure (3 / 4) (2 / 3)) :=
    isStationaryProcess_binaryFirstOrderProcess (p00 := 3 / 4) (p11 := 2 / 3)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨isStationaryProcess_fig2Process, processMemory_fig2Process⟩,
    ⟨isStationaryProcess_fig6Process, processMemory_fig6Process.1, processMemory_fig6Process.2.1,
      fig6Process_satisfies_prop6.2.2.2.2.2⟩,
    ⟨isStationaryProcess_fig1Process, processMemory_fig1Process⟩, ⟨hstat0, ?_⟩⟩
  have hgain0 : predictabilityGain (binaryFirstOrderMeasure (3 / 4) (2 / 3))
      binaryFirstOrderProcess 0 = binaryFirstOrderGain (3 / 4) (2 / 3) :=
    predictabilityGain_binaryFirstOrderProcess (p00 := 3 / 4) (p11 := 2 / 3)
      (by norm_num) (by norm_num) (by norm_num)
  rw [hgain0]
  by_contra! hle
  have hzero : binaryFirstOrderGain (3 / 4) (2 / 3) = 0 :=
    le_antisymm hle (hgain0 ▸ predictabilityGain_nonneg hstat0 0)
  have hsum := (binaryFirstOrderGain_eq_zero_iff (p00 := 3 / 4) (p11 := 2 / 3)
    (by norm_num) (by norm_num)).1 hzero
  norm_num at hsum

end SecondOrderBinaryProp6

end Papers.arxiv_2510_11276

end
