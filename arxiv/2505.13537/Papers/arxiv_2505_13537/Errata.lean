module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romi Lifshitz, "Noise-Robust Self-Testing:
   Detecting Non-Locality in Noisy Non-Local Inputs", arXiv:2505.13537 (v1),
   https://arxiv.org/abs/2505.13537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13537.NoiseRobustness

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Verified Source Discrepancy Counterexamples (`arXiv:2505.13537v1`)

Formal counterexamples on canonical carriers verifying six compiled-source discrepancies in
`main.tex` (`arXiv:2505.13537v1`) under standard Lean axioms.

## Main declarations

- `erratum_msgScoreOperator_unfiltered`: unfiltered MSG sums collapse to `4 • 1` or `1`.
- `erratum_convApprox`: `ωc ≠ ωv` fails when `ωv < ωc` (`chshGame`, `η = 1 / 2`) and Eq. (21)
  (`main.tex:646`) fails at finite `n` (`η = 1`, `n = 4`).
- `erratum_noiseTolUnconvincing`: at `η*`, `convincingness → 1 / 2` (never `1`) and stays `< 1`.
- `erratum_strictlyIncGap_twoQubit`, `erratum_strictlyIncGap_fourQubit`: 2-qubit (`singletState`)
  and 4-qubit (`nonMonoGapGame`) counterexamples to unconditional gap monotonicity.
- `erratum_etastarLessEtadag`: finite-`n` CHSH failures of `η* < η†` at `n = 1` and `n = 2`.
- `erratum_eq899_vs_table1_table3`, `erratum_table2_discrepancies`: Bernstein vs. power-basis
  mismatch (`main.tex:899`) and Table 2 discrepancies for MSG and `2-CHSH-OPT (η' = 0.90)`.

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`): Definition II.32, Eq. (12) (`465–474`), Theorem III.4 &
  Eq. (21) (`631–654`), `main.tex:899` & Table 2 (`1102–1109`), Theorem VI.6 (`1187–1199`),
  Lemma 2 (`1201–1211`), and Lemma 3 (`1184, 1429–1437`).

## Formalization notes

See `README.md#formalization-notes` for full details on all six discrepancies and their
repaired statements in `MsgGrid.lean`, `Convincingness.lean`, `GappedScore.lean`, and
`NoiseRobustness.lean`.
-/

public section

namespace Papers.arxiv_2505_13537

open Filter MeasureTheory ProbabilityTheory Set
open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder ProbabilityTheory Topology
  unitInterval
open QuantumInformation

/-! ### Discrepancy 1: Unfiltered MSG Score Operator (`main.tex:465–474`) -/

section ErratumMsgOperator

/-- Unfiltered MSG score operator summing uniformly over Alice and Bob outcome triples
`a, b : Fin 3 → Bool` without parity or consistency filtering. -/
noncomputable def msgScoreOperatorUnfilteredTriple :
    CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  (1 / 18 : ℂ) • ∑ x : Fin 6, ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
    kron (msgAlicePOVM x a)
      (msgBobPOVM (msgLineCells x 0) (b 0) +
        msgBobPOVM (msgLineCells x 1) (b 1) +
        msgBobPOVM (msgLineCells x 2) (b 2))

/-- Unfiltered MSG score operator with independent per-cell Bob summation. -/
noncomputable def msgScoreOperatorUnfilteredMarginal :
    CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  (1 / 18 : ℂ) • ∑ x : Fin 6, ∑ a : Fin 3 → Bool,
    kron (msgAlicePOVM x a) (∑ y : Fin 3, ∑ b : Bool, msgBobPOVM (msgLineCells x y) b)

private def erratumFinThreeBoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun b := (b 0, b 1, b 2)
  invFun t
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨b0, b1, b2⟩; rfl

/-- The triple-sum unfiltered MSG operator collapses identically to `4 • 1`. -/
theorem msgScoreOperatorUnfilteredTriple_eq :
    msgScoreOperatorUnfilteredTriple = (4 : ℂ) • 1 := by
  have hb_sum : ∀ x : Fin 6,
      (∑ b : Fin 3 → Bool,
        (msgBobPOVM (msgLineCells x 0) (b 0) +
          msgBobPOVM (msgLineCells x 1) (b 1) +
          msgBobPOVM (msgLineCells x 2) (b 2))) = (12 : ℂ) • 1 := by
    intro x
    have hconst (A : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
        (∑ _ : Bool, A) = (2 : ℂ) • A := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, ← Nat.cast_smul_eq_nsmul ℂ]
      norm_num
    have h_cell (y : Fin 3) : (∑ b : Bool, msgBobPOVM (msgLineCells x y) b) = 1 :=
      (msgBobPOVM (msgLineCells x y)).sum_eq_one
    have hsum0 : (∑ b0 : Bool, ∑ _b1 : Bool, ∑ _b2 : Bool,
        msgBobPOVM (msgLineCells x 0) b0) = (4 : ℂ) • 1 := by
      simp only [hconst, ← Finset.smul_sum, h_cell 0, smul_smul]
      norm_num
    have hsum1 : (∑ _b0 : Bool, ∑ b1 : Bool, ∑ _b2 : Bool,
        msgBobPOVM (msgLineCells x 1) b1) = (4 : ℂ) • 1 := by
      simp only [hconst, ← Finset.smul_sum, h_cell 1, smul_smul]
      norm_num
    have hsum2 : (∑ _b0 : Bool, ∑ _b1 : Bool, ∑ b2 : Bool,
        msgBobPOVM (msgLineCells x 2) b2) = (4 : ℂ) • 1 := by
      simp only [h_cell 2, hconst, smul_smul]
      norm_num
    calc (∑ b : Fin 3 → Bool,
          (msgBobPOVM (msgLineCells x 0) (b 0) +
            msgBobPOVM (msgLineCells x 1) (b 1) +
            msgBobPOVM (msgLineCells x 2) (b 2)))
        = ∑ t : Bool × Bool × Bool,
            (msgBobPOVM (msgLineCells x 0) t.1 +
              msgBobPOVM (msgLineCells x 1) t.2.1 +
              msgBobPOVM (msgLineCells x 2) t.2.2) :=
          Fintype.sum_equiv erratumFinThreeBoolEquiv _ _ fun _ ↦ rfl
      _ = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
            (msgBobPOVM (msgLineCells x 0) b0 +
              msgBobPOVM (msgLineCells x 1) b1 +
              msgBobPOVM (msgLineCells x 2) b2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
      _ = (4 : ℂ) • 1 + (4 : ℂ) • 1 + (4 : ℂ) • 1 := by
          simp only [Finset.sum_add_distrib, hsum0, hsum1, hsum2]
      _ = (12 : ℂ) • 1 := by
          rw [← add_smul, ← add_smul]; norm_num
  have hx_sum : ∀ x : Fin 6,
      (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
        kron (msgAlicePOVM x a)
          (msgBobPOVM (msgLineCells x 0) (b 0) +
            msgBobPOVM (msgLineCells x 1) (b 1) +
            msgBobPOVM (msgLineCells x 2) (b 2))) = (12 : ℂ) • 1 := by
    intro x
    simp_rw [← kron_sum_right, hb_sum x, ← kron_sum_left, (msgAlicePOVM x).sum_eq_one,
      kron_smul_right, kron_one_one]
  rw [msgScoreOperatorUnfilteredTriple]
  simp_rw [hx_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- The marginal-sum unfiltered MSG operator collapses identically to `1`. -/
theorem msgScoreOperatorUnfilteredMarginal_eq :
    msgScoreOperatorUnfilteredMarginal = 1 := by
  have hx_sum : ∀ x : Fin 6,
      (∑ a : Fin 3 → Bool,
        kron (msgAlicePOVM x a) (∑ y : Fin 3, ∑ b : Bool, msgBobPOVM (msgLineCells x y) b)) =
        (3 : ℂ) • 1 := by
    intro x
    have hy : (∑ y : Fin 3, ∑ b : Bool, msgBobPOVM (msgLineCells x y) b) = (3 : ℂ) • 1 := by
      simp_rw [fun y ↦ (msgBobPOVM (msgLineCells x y)).sum_eq_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
      norm_num
    rw [hy]
    simp_rw [← kron_sum_left, (msgAlicePOVM x).sum_eq_one, kron_smul_right, kron_one_one]
  rw [msgScoreOperatorUnfilteredMarginal]
  simp_rw [hx_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- Both unfiltered MSG operators exceed `classicalBound msgGame = 17 / 18` even on the separable
maximally mixed state (`4` and `1`), whereas `msgScoreOperator` gives `1 / 2` on `maximallyMixed`
and `1` on `msgOptState`. -/
theorem erratum_msgScoreOperator_unfiltered :
    let ρ_mix := maximallyMixed ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
    (CStarMatrix.trace (ρ_mix * msgScoreOperatorUnfilteredTriple)).re = 4 ∧
      classicalBound msgGame <
        (CStarMatrix.trace (ρ_mix * msgScoreOperatorUnfilteredTriple)).re ∧
      (CStarMatrix.trace (ρ_mix * msgScoreOperatorUnfilteredMarginal)).re = 1 ∧
      classicalBound msgGame <
        (CStarMatrix.trace (ρ_mix * msgScoreOperatorUnfilteredMarginal)).re ∧
      (CStarMatrix.trace (ρ_mix * msgScoreOperator)).re = 1 / 2 ∧
      (CStarMatrix.trace (msgOptState * msgScoreOperator)).re = 1 := by
  intro ρ_mix
  have htr_mix : CStarMatrix.trace ρ_mix = 1 :=
    (isDensityMatrix_maximallyMixed ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))).trace_eq_one
  have h3 : (CStarMatrix.trace (ρ_mix * msgScoreOperatorUnfilteredTriple)).re = 4 := by
    rw [msgScoreOperatorUnfilteredTriple_eq, CStarMatrix.mul_smul, mul_one,
      CStarMatrix.trace_smul, htr_mix, smul_eq_mul, mul_one]
    norm_num
  have hm : (CStarMatrix.trace (ρ_mix * msgScoreOperatorUnfilteredMarginal)).re = 1 := by
    rw [msgScoreOperatorUnfilteredMarginal_eq, mul_one, htr_mix]
    norm_num
  have hmix_eq : msgDepolarizedState 0 (le_refl 0) zero_le_one = ρ_mix := by
    rw [msgDepolarizedState_def, depolarizing4Qubit_kron (le_refl 0) zero_le_one
      isDensityMatrix_eprState.trace_eq_one isDensityMatrix_eprState.trace_eq_one]
    norm_num
    ext ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
    change (kron (maximallyMixed (Fin 2 × Fin 2)) (maximallyMixed (Fin 2 × Fin 2)))
        ((a1, b1), (a2, b2)) ((c1, d1), (c2, d2)) =
      ρ_mix ((a1, a2), (b1, b2)) ((c1, c2), (d1, d2))
    simp only [ρ_mix, kron_apply, maximallyMixed_apply, Fintype.card_prod, Fintype.card_fin,
      Prod.ext_iff]
    by_cases ha1 : a1 = c1 <;> by_cases ha2 : a2 = c2 <;>
      by_cases hb1 : b1 = d1 <;> by_cases hb2 : b2 = d2 <;>
      simp [ha1, ha2, hb1, hb2]
    norm_num
  have hrep_mix : (CStarMatrix.trace (ρ_mix * msgScoreOperator)).re = 1 / 2 := by
    rw [← hmix_eq, ← gameScore_msgGame_bipartiteCorrelation
      (isDensityMatrix_msgDepolarizedState (le_refl 0) zero_le_one),
      msg_depolarized_score (le_refl 0) zero_le_one]
    norm_num
  have hrep_opt : (CStarMatrix.trace (msgOptState * msgScoreOperator)).re = 1 := by
    rw [← gameScore_msgGame_bipartiteCorrelation isDensityMatrix_msgOptState,
      ← msgOptCorrelation_def]
    exact gameScore_msgOptCorrelation
  refine ⟨h3, ?_, hm, ?_, hrep_mix, hrep_opt⟩ <;> rw [msg_classicalBound] <;> linarith

end ErratumMsgOperator

/-! ### Discrepancy 2: Missing Directionality & Rounding Error (`main.tex:631–654`) -/

section ErratumConvApprox

/-- Counterexample to non-directional convincingness decay and exact finite-`n` rounding
cancellation:
1. On `chshGame` at `η = 1 / 2` (`ωv = 1 / 2 + √2 / 16 < 3 / 4 = ωc`, so `ωc ≠ ωv`),
   `gameConvincingness` converges to `1` and violates every `C * exp (-n * (ωv - ωc) ^ 2)` bound.
2. On `chshGame` at `η = 1` and `n = 4` (`ωc < ωv`), `exp (-8 * (ωv - ωc) ^ 2)` is strictly less
   than `exp (-8 * (roundHalfUp (4 * ωv) / 4 - ωc) ^ 2)`. -/
theorem erratum_convApprox :
    let h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let ρ := depolarizing2Qubit (1 / 2) h0 h1 eprState
    let P := quantumCorrelation ρ
      ((depolarizing2Qubit (1 / 2) h0 h1).map_isDensityMatrix isDensityMatrix_eprState)
      chshOptAlice chshOptBob
    let ωc := classicalBound chshGame
    let ωv := gameScore chshGame P
    ωc ≠ ωv ∧
      Tendsto (fun n : ℕ ↦ gameConvincingness n chshGame P) atTop (𝓝 1) ∧
      (¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        gameConvincingness n chshGame P ≤ C * Real.exp (-(n : ℝ) * (ωv - ωc) ^ 2)) ∧
      (let P1 := quantumCorrelation eprState isDensityMatrix_eprState chshOptAlice chshOptBob
       let ωv1 := gameScore chshGame P1
       Real.exp (-2 * (4 : ℝ) * (ωv1 - ωc) ^ 2) <
         Real.exp (-2 * (4 : ℝ) *
           ((roundHalfUp ((4 : ℝ) * ωv1) : ℝ) / 4 - ωc) ^ 2)) := by
  intro h0 h1 ρ P ωc ωv
  have hscore : ωv = 1 / 2 + Real.sqrt 2 / 16 := by
    dsimp only [ωv, P, ρ]
    rw [chsh_depolarized_score h0 h1]
    ring
  have h2lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlt : ωv < ωc := by
    rw [hscore, show ωc = 3 / 4 from chsh_classicalBound]
    linarith
  have htend : Tendsto (fun n : ℕ ↦ gameConvincingness n chshGame P) atTop (𝓝 1) :=
    tendsto_convincingness_one_of_gt hlt
  have hnobd : ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      gameConvincingness n chshGame P ≤ C * Real.exp (-(n : ℝ) * (ωv - ωc) ^ 2) := by
    rintro ⟨C, _, hbd⟩
    have hgap : 0 < (ωv - ωc) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
    have hexp : Tendsto (fun n : ℕ ↦ C * Real.exp (-(n : ℝ) * (ωv - ωc) ^ 2)) atTop (𝓝 0) := by
      have h0' : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * (ωv - ωc) ^ 2)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hm := tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hgap)
        simpa only [Function.comp_def, neg_mul] using hm
      simpa using h0'.const_mul C
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
        ((hexp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and hbd))
    linarith [(hN N le_rfl).1, (hN N le_rfl).2.1, (hN N le_rfl).2.2]
  refine ⟨hlt.ne', htend, hnobd, ?_⟩
  intro P1 ωv1
  have h1s : ωv1 = 1 / 2 + Real.sqrt 2 / 4 := chsh_opt_score_epr
  have h2lo : (1.4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2hi : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr3 : roundHalfUp ((4 : ℝ) * ωv1) = 3 := by
    rw [roundHalfUp_def, h1s]
    refine Nat.floor_eq_iff (by linarith) |>.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hωc : ωc = 3 / 4 := chsh_classicalBound
  rw [hr3, hωc, h1s]
  refine Real.exp_lt_exp.mpr ?_
  have hpos : 0 < (1 / 2 + Real.sqrt 2 / 4 - 3 / 4 : ℝ) ^ 2 :=
    sq_pos_of_ne_zero (by linarith)
  norm_num
  nlinarith

end ErratumConvApprox

/-! ### Discrepancy 3: Asymptotic `1 / 2` Limit at `η*` (`main.tex:1184, 1429–1437`) -/

section ErratumNoiseTolUnconvincing

/-- At the critical visibility `η*` (`ωv = ωc`), `convincingness` converges to `1 / 2` (never `1`),
remains strictly `< 1` for every `n ≥ 1` across CHSH, 2-CHSH, and MSG, and equals `1 / 2` at every
odd `n = 2 * m + 1` when `ωc = 1 / 2`. -/
theorem erratum_noiseTolUnconvincing :
    Tendsto (fun n : ℕ ↦ convincingness n (classicalBoundUnit chshGame)
        (chshDepolarizedScoreUnit etaStarCHSHUnit)) atTop (𝓝 (1 / 2)) ∧
      (¬ Tendsto (fun n : ℕ ↦ convincingness n (classicalBoundUnit chshGame)
          (chshDepolarizedScoreUnit etaStarCHSHUnit)) atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ ↦ convincingness n (classicalBoundUnit twoChshGame)
          (twoChshDepolarizedScoreUnit etaStarTwoChshUnit)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n : ℕ ↦ convincingness n (classicalBoundUnit msgGame)
          (msgDepolarizedScoreUnit etaStarMSGUnit)) atTop (𝓝 (1 / 2)) ∧
      (∀ n : ℕ, 1 ≤ n →
        convincingness n (classicalBoundUnit chshGame)
          (chshDepolarizedScoreUnit etaStarCHSHUnit) < 1 ∧
        convincingness n (classicalBoundUnit twoChshGame)
          (twoChshDepolarizedScoreUnit etaStarTwoChshUnit) < 1 ∧
        convincingness n (classicalBoundUnit msgGame)
          (msgDepolarizedScoreUnit etaStarMSGUnit) < 1) ∧
      (∀ m : ℕ, convincingness (2 * m + 1) ⟨1 / 2, by norm_num, by norm_num⟩
          ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 2) := by
  have hc_chsh := chshDepolarizedScoreUnit_props.2.2
  have hc_two := twoChshDepolarizedScoreUnit_props.2.2
  have hc_msg := msgDepolarizedScoreUnit_props.2.2
  have ht_chsh : Tendsto (fun n : ℕ ↦ convincingness n (classicalBoundUnit chshGame)
      (chshDepolarizedScoreUnit etaStarCHSHUnit)) atTop (𝓝 (1 / 2)) := by
    simpa only [hc_chsh] using tendsto_convincingness_self_one_half
      (by rw [classicalBoundUnit_coe, chsh_classicalBound]; norm_num)
      (by rw [classicalBoundUnit_coe, chsh_classicalBound]; norm_num)
  have ht_two : Tendsto (fun n : ℕ ↦ convincingness n (classicalBoundUnit twoChshGame)
      (twoChshDepolarizedScoreUnit etaStarTwoChshUnit)) atTop (𝓝 (1 / 2)) := by
    simpa only [hc_two] using tendsto_convincingness_self_one_half
      (by rw [classicalBoundUnit_coe, twoChsh_classicalBound]; norm_num)
      (by rw [classicalBoundUnit_coe, twoChsh_classicalBound]; norm_num)
  have ht_msg : Tendsto (fun n : ℕ ↦ convincingness n (classicalBoundUnit msgGame)
      (msgDepolarizedScoreUnit etaStarMSGUnit)) atTop (𝓝 (1 / 2)) := by
    simpa only [hc_msg] using tendsto_convincingness_self_one_half
      (by rw [classicalBoundUnit_coe, msg_classicalBound]; norm_num)
      (by rw [classicalBoundUnit_coe, msg_classicalBound]; norm_num)
  have hnot1 : ¬ Tendsto (fun n : ℕ ↦ convincingness n (classicalBoundUnit chshGame)
      (chshDepolarizedScoreUnit etaStarCHSHUnit)) atTop (𝓝 1) := by
    intro ht1
    have heq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique ht_chsh ht1
    norm_num at heq
  have hlt1 : ∀ n : ℕ, 1 ≤ n →
      convincingness n (classicalBoundUnit chshGame)
        (chshDepolarizedScoreUnit etaStarCHSHUnit) < 1 ∧
      convincingness n (classicalBoundUnit twoChshGame)
        (twoChshDepolarizedScoreUnit etaStarTwoChshUnit) < 1 ∧
      convincingness n (classicalBoundUnit msgGame)
        (msgDepolarizedScoreUnit etaStarMSGUnit) < 1 := by
    intro n hn
    have hround_ge (ωc : unitInterval) (hge : (1 / 2 : ℝ) ≤ (ωc : ℝ)) :
        1 ≤ roundHalfUp ((n : ℝ) * (ωc : ℝ)) := by
      rw [roundHalfUp_def, Nat.le_floor_iff (by positivity)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hc_chsh]
      exact convincingness_lt_one_of_pos
        (by rw [classicalBoundUnit_coe, chsh_classicalBound]; norm_num)
        (hround_ge _ (by rw [classicalBoundUnit_coe, chsh_classicalBound]; norm_num))
    · rw [hc_two]
      exact convincingness_lt_one_of_pos
        (by rw [classicalBoundUnit_coe, twoChsh_classicalBound]; norm_num)
        (hround_ge _ (by rw [classicalBoundUnit_coe, twoChsh_classicalBound]; norm_num))
    · rw [hc_msg]
      exact convincingness_lt_one_of_pos
        (by rw [classicalBoundUnit_coe, msg_classicalBound]; norm_num)
        (hround_ge _ (by rw [classicalBoundUnit_coe, msg_classicalBound]; norm_num))
  have hhalf_odd : ∀ m : ℕ, convincingness (2 * m + 1)
      ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 2 := by
    intro m
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hr : roundHalfUp (((2 * m + 1 : ℕ) : ℝ) * (p : ℝ)) = m + 1 := by
      rw [roundHalfUp_def]
      refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
      · change ((m + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) + 1 / 2
        push_cast; linarith
      · change ((2 * m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) + 1 / 2 < ((m + 1 : ℕ) : ℝ) + 1
        push_cast; linarith
    have hle_eq : Bin(2 * m + 1, p).real (Set.Iic m) =
        Bin(2 * m + 1, p).real (Set.Ici (m + 1)) := by
      rw [show (Set.Iic m : Set ℕ) = {k | k ≤ m} from rfl,
        show (Set.Ici (m + 1) : Set ℕ) = {k | m + 1 ≤ k} from rfl,
        TauCeti.Probability.binomial_cumulative_eq_regularizedIncompleteBeta (by omega) p,
        TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta p]
      have h1mp : 1 - (p : ℝ) = (p : ℝ) := by change (1 - (1 / 2 : ℝ)) = 1 / 2; norm_num
      have ha : ((2 * m + 1 : ℕ) : ℝ) - (m : ℝ) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      have hb : ((2 * m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 1 := by push_cast; ring
      rw [h1mp, ha, hb]
    have hcompl : Bin(2 * m + 1, p).real (Set.Iic m) +
        Bin(2 * m + 1, p).real (Set.Ici (m + 1)) = 1 := by
      have hc : (Set.Iic m)ᶜ = Set.Ici (m + 1) := by ext j; simp
      rw [← hc, probReal_compl_eq_one_sub .of_discrete]
      ring
    rw [convincingness_def, hr]
    linarith
  exact ⟨ht_chsh, hnot1, ht_two, ht_msg, hlt1, hhalf_odd⟩

end ErratumNoiseTolUnconvincing

/-! ### Discrepancy 4: Missing Monotonicity Hypotheses (`main.tex:1201–1211`) -/

section ErratumStrictlyIncGap

/-- Pure two-qubit singlet ket `(|01⟩ - |10⟩) / √2`. -/
@[expose] noncomputable def singletKet : Fin 2 × Fin 2 → ℂ
  | (0, 1) => (Real.sqrt 2 : ℂ)⁻¹
  | (1, 0) => -(Real.sqrt 2 : ℂ)⁻¹
  | _ => 0

/-- Pure two-qubit singlet density matrix `|Ψ⁻⟩⟨Ψ⁻|`. -/
@[expose] noncomputable def singletState : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  CStarMatrix.pureState singletKet

private lemma inv_sqrt2_complex_star : star (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]

private lemma inv_sqrt2_complex_sq :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, h2, one_div]

/-- `singletState` is a valid density matrix. -/
theorem isDensityMatrix_singletState : CStarMatrix.IsDensityMatrix singletState := by
  rw [CStarMatrix.isDensityMatrix_iff]
  refine ⟨CStarMatrix.pureState_nonneg singletKet, ?_⟩
  rw [CStarMatrix.trace_def, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply,
    singletState, CStarMatrix.pureState_apply, singletKet, star_zero, mul_zero, star_neg,
    inv_sqrt2_complex_star, neg_mul, mul_neg, neg_neg, inv_sqrt2_complex_sq]
  norm_num

private lemma trace_singletState_mul_kron_zz :
    CStarMatrix.trace (singletState * kron pauliZMat pauliZMat) = -1 := by
  simp only [singletState, CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_mul, Matrix.mul_apply, CStarMatrix.ofMatrix_symm_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, CStarMatrix.pureState_apply, singletKet,
    kron_apply, pauliZMat_apply, pauliZMat_apply_zero_zero, pauliZMat_apply_zero_one,
    pauliZMat_apply_one_zero, pauliZMat_apply_one_one]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg,
    star_zero, star_neg, inv_sqrt2_complex_star, zero_mul, mul_zero, add_zero, zero_add, neg_mul,
    mul_neg, neg_neg, mul_one, inv_sqrt2_complex_sq]
  norm_num

private lemma trace_singletState_mul_kron_xx :
    CStarMatrix.trace (singletState * kron pauliXMat pauliXMat) = -1 := by
  simp only [singletState, CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_mul, Matrix.mul_apply, CStarMatrix.ofMatrix_symm_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, CStarMatrix.pureState_apply, singletKet,
    kron_apply, pauliXMat_apply, pauliXMat_apply_zero_zero, pauliXMat_apply_zero_one,
    pauliXMat_apply_one_zero, pauliXMat_apply_one_one]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, star_zero, star_neg,
    inv_sqrt2_complex_star, zero_mul, mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
    mul_one, inv_sqrt2_complex_sq]
  norm_num

/-- Two-qubit counterexample to unconditional depolarizing gap monotonicity: using `singletState`
as reference state for `chshGame` with `(chshOptAlice, chshOptBob)`, the depolarized gap strictly
decreases across `0 ≤ η₁ < η₂ ≤ 1`. -/
theorem erratum_strictlyIncGap_twoQubit :
    StrictAntiOn (fun η : unitInterval ↦
      gameScore chshGame (quantumCorrelation
        (depolarizing2Qubit η η.2.1 η.2.2 singletState)
        ((depolarizing2Qubit η η.2.1 η.2.2).map_isDensityMatrix isDensityMatrix_singletState)
        chshOptAlice chshOptBob) - classicalBound chshGame) Set.univ := by
  have hval (η : unitInterval) :
      gameScore chshGame (quantumCorrelation
        (depolarizing2Qubit η η.2.1 η.2.2 singletState)
        ((depolarizing2Qubit η η.2.1 η.2.2).map_isDensityMatrix isDensityMatrix_singletState)
        chshOptAlice chshOptBob) - classicalBound chshGame =
      -(Real.sqrt 2 / 4) * (η : ℝ) ^ 2 - 1 / 4 := by
    rw [gameScore_chsh_eq_trace_bellOperator, chsh_classicalBound,
      depolarizing2Qubit_apply η.2.1 η.2.2 isDensityMatrix_singletState.trace_eq_one,
      CStarMatrix.add_mul, CStarMatrix.smul_mul, CStarMatrix.smul_mul,
      CStarMatrix.trace_add, CStarMatrix.trace_smul, CStarMatrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Complex.add_re, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hs : (CStarMatrix.trace (singletState * chshBellOperator chshOptAlice chshOptBob)).re =
        -(2 * Real.sqrt 2) := by
      rw [chshBellOperator_opt_eq, CStarMatrix.mul_smul, mul_add, CStarMatrix.trace_smul,
        CStarMatrix.trace_add, trace_singletState_mul_kron_zz,
        trace_singletState_mul_kron_xx, smul_eq_mul]
      norm_num
      ring
    have hm : (CStarMatrix.trace
        (maximallyMixed (Fin 2 × Fin 2) * chshBellOperator chshOptAlice chshOptBob)).re = 0 := by
      have h := chsh_opt_score_maximallyMixed
      rw [gameScore_chsh_eq_trace_bellOperator] at h
      linarith
    rw [hs, hm]
    ring
  intro η₁ _ η₂ _ hη
  dsimp only
  rw [hval η₁, hval η₂]
  have hsq : (η₁ : ℝ) ^ 2 < (η₂ : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hη (unitInterval.nonneg η₁) (by norm_num)
  have hpos : 0 < Real.sqrt 2 / 4 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  linarith [mul_lt_mul_of_pos_left hsq hpos]

/-- Trine single-qubit involution matrices `cos(2πx/3) σ_z + sin(2πx/3) σ_x` for `x : Fin 3`. -/
@[expose] noncomputable def triMat (x : Fin 3) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  match x with
  | 0 => pauliZMat
  | 1 => (-1 / 2 : ℂ) • pauliZMat + ((Real.sqrt 3 / 2 : ℝ) : ℂ) • pauliXMat
  | 2 => (-1 / 2 : ℂ) • pauliZMat - ((Real.sqrt 3 / 2 : ℝ) : ℂ) • pauliXMat

/-- Pattern-matching evaluation of `triMat`. -/
theorem triMat_apply (x : Fin 3) :
    triMat x = match x with
      | 0 => pauliZMat
      | 1 => (-1 / 2 : ℂ) • pauliZMat + ((Real.sqrt 3 / 2 : ℝ) : ℂ) • pauliXMat
      | 2 => (-1 / 2 : ℂ) • pauliZMat - ((Real.sqrt 3 / 2 : ℝ) : ℂ) • pauliXMat := by
  fin_cases x <;> rfl

/-- Self-adjointness of `triMat x`. -/
theorem star_triMat (x : Fin 3) : star (triMat x) = triMat x := by
  fin_cases x
  · exact star_pauliZMat
  · simp [triMat, star_add, star_smul, star_pauliZMat, star_pauliXMat]
  · simp [triMat, star_sub, star_smul, star_pauliZMat, star_pauliXMat]

private lemma triMat_mul_sq_aux (b : ℂ) (hb : b * b = 3 / 4) :
    ((-1 / 2 : ℂ) • pauliZMat + b • pauliXMat) *
      ((-1 / 2 : ℂ) • pauliZMat + b • pauliXMat) = 1 := by
  calc ((-1 / 2 : ℂ) • pauliZMat + b • pauliXMat) *
        ((-1 / 2 : ℂ) • pauliZMat + b • pauliXMat)
      = ((-1 / 2 : ℂ) * (-1 / 2 : ℂ)) • (pauliZMat * pauliZMat) +
          ((-1 / 2 : ℂ) * b) • (pauliZMat * pauliXMat + pauliXMat * pauliZMat) +
          (b * b) • (pauliXMat * pauliXMat) := by
        simp only [add_mul, mul_add, CStarMatrix.smul_mul, CStarMatrix.mul_smul, smul_smul,
          smul_add, mul_comm b (-1 / 2 : ℂ)]
        abel
    _ = 1 := by
        rw [pauliZMat_mul_self, pauliXMat_mul_self, pauliZMat_mul_pauliXMat_add, smul_zero,
          add_zero, hb, ← add_smul]
        norm_num

/-- Involution identity `triMat x * triMat x = 1`. -/
theorem triMat_sq (x : Fin 3) : triMat x * triMat x = 1 := by
  have hb : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) = 3 / 4 := by
    norm_cast; rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 :
      triMat 2 = (-1 / 2 : ℂ) • pauliZMat + (-((Real.sqrt 3 / 2 : ℝ) : ℂ)) • pauliXMat := by
    simp [triMat, sub_eq_add_neg]
  fin_cases x
  · exact pauliZMat_mul_self
  · exact triMat_mul_sq_aux _ hb
  · change triMat 2 * triMat 2 = 1
    rw [h2]
    exact triMat_mul_sq_aux _ (by rw [neg_mul_neg]; exact hb)

/-- Projective trine single-qubit POVMs indexed by `x : Fin 3`. -/
@[expose] noncomputable def triSingleObs (x : Fin 3) : QuantumObservable (Fin 2) (Fin 2) :=
  observableOfInvolution (triMat x) (star_triMat x) (triMat_sq x)

/-- Pointwise evaluation of `triSingleObs`. -/
@[simp] theorem triSingleObs_apply (x : Fin 3) (a : Fin 2) :
    triSingleObs x a =
      if a = 0 then (1 / 2 : ℂ) • (1 + triMat x) else (1 / 2 : ℂ) • (1 - triMat x) := by rfl

private lemma triMat_transpose (x : Fin 3) : (triMat x).transpose = triMat x := by
  ext i j
  fin_cases x <;> fin_cases i <;> fin_cases j <;> simp [triMat, CStarMatrix.transpose_apply]

private lemma trace_triMat (x : Fin 3) : CStarMatrix.trace (triMat x) = 0 := by
  fin_cases x <;> simp [triMat, CStarMatrix.trace_add, CStarMatrix.trace_sub,
    CStarMatrix.trace_smul, trace_pauliZMat, trace_pauliXMat]

private lemma trace_triMat_mul (x y : Fin 3) :
    CStarMatrix.trace (triMat x * triMat y) = if x = y then 2 else -1 := by
  have hzx : CStarMatrix.trace (pauliZMat * pauliXMat) = 0 := by
    simp [CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two,
      CStarMatrix.ofMatrix_symm_mul, Matrix.mul_apply, CStarMatrix.ofMatrix_symm_apply]
  have hxz : CStarMatrix.trace (pauliXMat * pauliZMat) = 0 := by
    simp [CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two,
      CStarMatrix.ofMatrix_symm_mul, Matrix.mul_apply, CStarMatrix.ofMatrix_symm_apply]
  have h2 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) = 3 / 4 := by
    norm_cast; rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  fin_cases x <;> fin_cases y <;>
    simp only [↓reduceIte, Fin.isValue, Fin.zero_eta, triMat, add_mul, mul_add, sub_mul, mul_sub,
      CStarMatrix.smul_mul, CStarMatrix.mul_smul, smul_smul, CStarMatrix.trace_add,
      CStarMatrix.trace_sub, CStarMatrix.trace_smul, pauliZMat_mul_self, pauliXMat_mul_self, hzx,
      hxz, CStarMatrix.trace_one, Fintype.card_fin, smul_eq_mul, h2] <;>
    norm_num

private lemma trace_epr_triSingleObs (x y : Fin 3) (a b : Fin 2) :
    CStarMatrix.trace (eprState * kron (triSingleObs x a) (triSingleObs y b)) =
      (1 / 4 : ℂ) * (1 + (if a = 0 then (1 : ℂ) else -1) *
        (if b = 0 then (1 : ℂ) else -1) * (if x = y then (1 : ℂ) else -1 / 2)) := by
  rw [trace_eprState_mul_kron]
  have ha : triSingleObs x a =
      (1 / 2 : ℂ) • (1 + (if a = 0 then (1 : ℂ) else -1) • triMat x) := by
    fin_cases a <;> simp [triSingleObs, observableOfInvolution_apply, sub_eq_add_neg, neg_smul]
  have hb : (triSingleObs y b).transpose =
      (1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • triMat y) := by
    have hb0 : triSingleObs y b =
        (1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • triMat y) := by
      fin_cases b <;> simp [triSingleObs, observableOfInvolution_apply, sub_eq_add_neg, neg_smul]
    ext i j
    rw [CStarMatrix.transpose_apply, hb0]
    have hty := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M i j) (triMat_transpose y)
    rw [CStarMatrix.transpose_apply] at hty
    simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.one_apply, smul_eq_mul]
    rw [hty]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [ha, hb]
  simp only [add_mul, mul_add, CStarMatrix.smul_mul, CStarMatrix.mul_smul, smul_smul, one_mul,
    mul_one, CStarMatrix.trace_smul, CStarMatrix.trace_add, CStarMatrix.trace_one, trace_triMat,
    trace_triMat_mul x y, Fintype.card_fin, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> split_ifs <;> simp <;> ring

private lemma pauliZObs_formula (c : Fin 2) :
    pauliZObs c = (1 / 2 : ℂ) • (1 + (if c = 0 then (1 : ℂ) else -1) • pauliZMat) := by
  rw [pauliZObs_eq]
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [CStarMatrix.stdBasis_apply, pauliZMat_apply,
      pauliZMat_apply_zero_zero, pauliZMat_apply_zero_one,
      pauliZMat_apply_one_zero, pauliZMat_apply_one_one] <;> norm_num

private lemma trace_epr_pauliZObs (a b : Fin 2) :
    CStarMatrix.trace (eprState * kron (pauliZObs a) (pauliZObs b)) =
      if a = b then (1 / 2 : ℂ) else 0 := by
  rw [trace_eprState_mul_kron]
  have hz_tr : pauliZMat.transpose = pauliZMat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.transpose_apply]
  have ha : pauliZObs a = (1 / 2 : ℂ) • (1 + (if a = 0 then (1 : ℂ) else -1) • pauliZMat) :=
    pauliZObs_formula a
  have hb : (pauliZObs b).transpose =
      (1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • pauliZMat) := by
    ext i j
    rw [CStarMatrix.transpose_apply, pauliZObs_formula b]
    have htz := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M i j) hz_tr
    rw [CStarMatrix.transpose_apply] at htz
    simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.one_apply, smul_eq_mul]
    rw [htz]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [ha, hb]
  simp only [add_mul, mul_add, CStarMatrix.smul_mul, CStarMatrix.mul_smul, smul_smul, one_mul,
    mul_one, CStarMatrix.trace_smul, CStarMatrix.trace_add, CStarMatrix.trace_one, trace_pauliZMat,
    pauliZMat_mul_self, Fintype.card_fin, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp <;> norm_num

private lemma trace_mix_kron_triSingleObs (x y : Fin 3) (a b : Fin 2) :
    CStarMatrix.trace
      (maximallyMixed (Fin 2 × Fin 2) * kron (triSingleObs x a) (triSingleObs y b)) = 1 / 4 := by
  rw [maximallyMixed_def, CStarMatrix.smul_mul, one_mul, CStarMatrix.trace_smul, trace_kron]
  have htr (z : Fin 3) (c : Fin 2) : CStarMatrix.trace (triSingleObs z c) = 1 := by
    have hc : triSingleObs z c =
        (1 / 2 : ℂ) • (1 + (if c = 0 then (1 : ℂ) else -1) • triMat z) := by
      fin_cases c <;> simp [triSingleObs, observableOfInvolution_apply, sub_eq_add_neg, neg_smul]
    rw [hc, CStarMatrix.trace_smul, CStarMatrix.trace_add, CStarMatrix.trace_one,
      CStarMatrix.trace_smul, trace_triMat]
    simp [Fintype.card_fin]
  rw [htr x a, htr y b, mul_one, Fintype.card_prod, Fintype.card_fin]
  simp

private lemma trace_mix_kron_pauliZObs (a b : Fin 2) :
    CStarMatrix.trace (maximallyMixed (Fin 2 × Fin 2) * kron (pauliZObs a) (pauliZObs b)) =
      1 / 4 := by
  rw [maximallyMixed_def, CStarMatrix.smul_mul, one_mul, CStarMatrix.trace_smul, trace_kron]
  have htr (c : Fin 2) : CStarMatrix.trace (pauliZObs c) = 1 := by
    rw [pauliZObs_formula c, CStarMatrix.trace_smul, CStarMatrix.trace_add, CStarMatrix.trace_one,
      CStarMatrix.trace_smul, trace_pauliZMat]
    simp [Fintype.card_fin]
  rw [htr a, htr b, mul_one, Fintype.card_prod, Fintype.card_fin]
  simp

/-- Question probability distribution for the 4-qubit non-monotonicity counterexample game
`nonMonoGapGame`. -/
@[expose] noncomputable def nonMonoPi : Fin 3 ⊕ Fin 2 → Fin 3 ⊕ Fin 2 → ℝ
  | .inl x, .inl y => if x = y ∨ y = x + 1 then (19 / 120 : ℝ) else 0
  | .inr _, .inr _ => (1 / 80 : ℝ)
  | _, _ => 0

/-- Winning predicate for the 4-qubit non-monotonicity counterexample game `nonMonoGapGame`. -/
@[expose] noncomputable def nonMonoWin :
    Fin 3 ⊕ Fin 2 → Fin 3 ⊕ Fin 2 → Fin 2 × Fin 2 → Fin 2 × Fin 2 → Bool
  | .inl x, .inl y, a, b =>
      if x = y then ((a.1 == a.2) == (b.1 == b.2)) else !((a.1 == a.2) == (b.1 == b.2))
  | .inr x, .inr y, a, b => !(chshGame.win x y a.1 b.1)
  | _, _, _, _ => false

/-- Normalization of `nonMonoPi`: total probability mass equals `1`. -/
theorem nonMonoPi_sum : ∑ x : Fin 3 ⊕ Fin 2, ∑ y : Fin 3 ⊕ Fin 2, nonMonoPi x y = 1 := by
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, nonMonoPi]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
    zero_ne_one, one_ne_zero, or_self, or_true, or_false, ↓reduceIte,
    Finset.sum_const_zero, add_zero, zero_add]
  norm_num

/-- Explicit 4-qubit bipartite non-local game (`X = Y = Fin 3 ⊕ Fin 2`, `A = B = Fin 2 × Fin 2`)
witnessing the failure of unconditional 4-qubit gap monotonicity even when
`k_mixed < classicalBound < k_ideal`. -/
noncomputable def nonMonoGapGame :
    NonLocalGame (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) where
  pi := nonMonoPi
  pi_nonneg x y := by
    rcases x with x | x <;> rcases y with y | y
    · dsimp only [nonMonoPi]; split_ifs <;> norm_num
    · norm_num [nonMonoPi]
    · norm_num [nonMonoPi]
    · norm_num [nonMonoPi]
  pi_sum := nonMonoPi_sum
  win := nonMonoWin

/-- Definitional unfolding of `nonMonoGapGame.pi`. -/
theorem nonMonoGapGame_pi_eq : nonMonoGapGame.pi = nonMonoPi := by rfl

/-- Definitional unfolding of `nonMonoGapGame.win`. -/
theorem nonMonoGapGame_win_eq : nonMonoGapGame.win = nonMonoWin := by rfl

/-- Alice's measurement strategy for `nonMonoGapGame` on two qubits `Fin 2 × Fin 2`. -/
@[expose] noncomputable def nonMonoAliceProd :
    Fin 3 ⊕ Fin 2 → QuantumObservable (Fin 2 × Fin 2) (Fin 2 × Fin 2)
  | .inl x => kronObservable pauliZObs (triSingleObs x)
  | .inr x => kronObservable (chshOptAlice x) pauliZObs

/-- Bob's measurement strategy for `nonMonoGapGame` on two qubits `Fin 2 × Fin 2`. -/
@[expose] noncomputable def nonMonoBobProd :
    Fin 3 ⊕ Fin 2 → QuantumObservable (Fin 2 × Fin 2) (Fin 2 × Fin 2)
  | .inl y => kronObservable pauliZObs (triSingleObs y)
  | .inr y => kronObservable (chshOptBob y) pauliZObs

private lemma nonMono_tri_det_le (f g : Fin 3 → Bool) :
    (∑ x : Fin 3, ∑ y : Fin 3, if x = y ∨ y = x + 1 then
      (if (if x = y then (f x == g y) else !(f x == g y)) then (1 : ℕ) else 0) else 0) ≤ 5 := by
  revert f g; decide

private lemma nonMono_antiChsh_det_le (f g : Fin 2 → Fin 2) :
    (∑ x : Fin 2, ∑ y : Fin 2, if !(chshGame.win x y (f x) (g y)) then (1 : ℕ) else 0) ≤ 3 := by
  simp only [chshGame_win]
  revert f g; decide

/-- The classical bound of `nonMonoGapGame` equals `199 / 240`. -/
theorem nonMonoGapGame_classicalBound : classicalBound nonMonoGapGame = 199 / 240 := by
  refine le_antisymm ?_ ?_
  · rw [classicalBound_le_iff]
    intro f g
    let f1 : Fin 3 → Bool := fun x ↦ (f (.inl x)).1 == (f (.inl x)).2
    let g1 : Fin 3 → Bool := fun y ↦ (g (.inl y)).1 == (g (.inl y)).2
    let f2 : Fin 2 → Fin 2 := fun x ↦ (f (.inr x)).1
    let g2 : Fin 2 → Fin 2 := fun y ↦ (g (.inr y)).1
    have htri : ((∑ x : Fin 3, ∑ y : Fin 3, if x = y ∨ y = x + 1 then
        (if (if x = y then (f1 x == g1 y) else !(f1 x == g1 y)) then (1 : ℕ) else 0) else 0 : ℕ) :
        ℝ) ≤ 5 := by exact_mod_cast nonMono_tri_det_le f1 g1
    have hanti : ((∑ x : Fin 2, ∑ y : Fin 2,
        if !(chshGame.win x y (f2 x) (g2 y)) then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast nonMono_antiChsh_det_le f2 g2
    have hw_inl (x y : Fin 3) :
        (if nonMonoGapGame.win (.inl x) (.inl y) (f (.inl x)) (g (.inl y)) then
          nonMonoGapGame.pi (.inl x) (.inl y) else 0) =
        if x = y ∨ y = x + 1 then
          (if (if x = y then (f1 x == g1 y) else !(f1 x == g1 y)) then (19 / 120 : ℝ) else 0)
        else 0 := by
      change (if (if x = y then (f1 x == g1 y) else !(f1 x == g1 y)) then
        (if x = y ∨ y = x + 1 then (19 / 120 : ℝ) else 0) else 0) = _
      by_cases hxy : x = y ∨ y = x + 1 <;>
        cases hw : (if x = y then (f1 x == g1 y) else !(f1 x == g1 y)) <;> simp [hxy]
    have hw_inr (x y : Fin 2) :
        (if nonMonoGapGame.win (.inr x) (.inr y) (f (.inr x)) (g (.inr y)) then
          nonMonoGapGame.pi (.inr x) (.inr y) else 0) =
        if !(chshGame.win x y (f2 x) (g2 y)) then (1 / 80 : ℝ) else 0 := by rfl
    have hsplit1 : (∑ x : Fin 3, ∑ y : Fin 3,
        if x = y ∨ y = x + 1 then
          (if (if x = y then (f1 x == g1 y) else !(f1 x == g1 y)) then (19 / 120 : ℝ) else 0)
        else 0) =
        (19 / 120 : ℝ) * ((∑ x : Fin 3, ∑ y : Fin 3, if x = y ∨ y = x + 1 then
          (if (if x = y then (f1 x == g1 y) else !(f1 x == g1 y)) then (1 : ℕ) else 0) else 0 : ℕ) :
          ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x = y ∨ y = x + 1 <;>
        cases hw : (if x = y then (f1 x == g1 y) else !(f1 x == g1 y)) <;> simp [hxy]
    have hsplit2 : (∑ x : Fin 2, ∑ y : Fin 2,
        if !(chshGame.win x y (f2 x) (g2 y)) then (1 / 80 : ℝ) else 0) =
        (1 / 80 : ℝ) * ((∑ x : Fin 2, ∑ y : Fin 2,
          if !(chshGame.win x y (f2 x) (g2 y)) then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      cases hw : !(chshGame.win x y (f2 x) (g2 y)) <;> simp
    rw [detScore_def, Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    have hz12 : (∑ x : Fin 3, ∑ y : Fin 2,
        if nonMonoGapGame.win (.inl x) (.inr y) (f (.inl x)) (g (.inr y)) then
          nonMonoGapGame.pi (.inl x) (.inr y) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      change (if false then (0 : ℝ) else 0) = 0
      simp
    have hz21 : (∑ x : Fin 2, ∑ y : Fin 3,
        if nonMonoGapGame.win (.inr x) (.inl y) (f (.inr x)) (g (.inl y)) then
          nonMonoGapGame.pi (.inr x) (.inl y) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      change (if false then (0 : ℝ) else 0) = 0
      simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hz12, hz21, add_zero, zero_add]
    simp_rw [hw_inl, hw_inr, hsplit1, hsplit2]
    linarith
  · let f : Fin 3 ⊕ Fin 2 → Fin 2 × Fin 2
      | .inl 0 => (0, 0)
      | .inl 1 => (0, 0)
      | .inl 2 => (0, 1)
      | .inr _ => (0, 0)
    let g : Fin 3 ⊕ Fin 2 → Fin 2 × Fin 2
      | .inl 0 => (0, 0)
      | .inl 1 => (0, 1)
      | .inl 2 => (0, 1)
      | .inr _ => (1, 0)
    have hdet : detScore nonMonoGapGame f g = 199 / 240 := by
      rw [detScore_def, Fintype.sum_sum_type]
      simp_rw [Fintype.sum_sum_type, nonMonoGapGame_win_eq, nonMonoGapGame_pi_eq]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, nonMonoWin, nonMonoPi, chshGame_win, f, g]
      norm_num
    exact hdet ▸ detScore_le_classicalBound nonMonoGapGame f g

private lemma nonMono_prod_score (ρ₁ ρ₂ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hρ₁ : CStarMatrix.IsDensityMatrix ρ₁) (hρ₂ : CStarMatrix.IsDensityMatrix ρ₂) :
    let P := bipartiteQuantumCorrelation (permute4Qubit (kron ρ₁ ρ₂))
      (isDensityMatrix_permute4Qubit (isDensityMatrix_kron hρ₁ hρ₂))
      nonMonoAliceProd nonMonoBobProd
    gameScore nonMonoGapGame P =
      (19 / 120 : ℝ) * (∑ x : Fin 3, ∑ y : Fin 3, if x = y ∨ y = x + 1 then
        ∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2,
          (if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
            (CStarMatrix.trace (ρ₁ * kron (pauliZObs a1) (pauliZObs b1)) *
              CStarMatrix.trace (ρ₂ * kron (triSingleObs x a2) (triSingleObs y b2))).re
          else 0) else 0) +
      (1 / 20 : ℝ) * (1 - gameScore chshGame
        (quantumCorrelation ρ₁ hρ₁ chshOptAlice chshOptBob)) := by
  intro P
  have hprob_inl (x y : Fin 3) (a1 a2 b1 b2 : Fin 2) :
      P.prob (.inl x) (.inl y) (a1, a2) (b1, b2) =
        (CStarMatrix.trace (ρ₁ * kron (pauliZObs a1) (pauliZObs b1)) *
          CStarMatrix.trace (ρ₂ * kron (triSingleObs x a2) (triSingleObs y b2))).re := by
    dsimp only [P]
    rw [bipartiteQuantumCorrelation_prob, nonMonoAliceProd, nonMonoBobProd,
      kronObservable_apply, kronObservable_apply, trace_permute4Qubit_kron_mul_kron]
  have hprob_inr (x y : Fin 2) :
      (∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
        if nonMonoGapGame.win (.inr x) (.inr y) a b then P.prob (.inr x) (.inr y) a b else 0) =
      ∑ a1 : Fin 2, ∑ b1 : Fin 2,
        if !(chshGame.win x y a1 b1) then
          (quantumCorrelation ρ₁ hρ₁ chshOptAlice chshOptBob).prob x y a1 b1 else 0 := by
    simp only [Fintype.sum_prod_type]
    have hsum_z (a1 b1 : Fin 2) :
        (∑ a2 : Fin 2, ∑ b2 : Fin 2, P.prob (.inr x) (.inr y) (a1, a2) (b1, b2)) =
          (quantumCorrelation ρ₁ hρ₁ chshOptAlice chshOptBob).prob x y a1 b1 := by
      simp only [P, bipartiteQuantumCorrelation_prob, nonMonoAliceProd, nonMonoBobProd,
        kronObservable_apply, ← Complex.re_sum, quantumCorrelation_prob]
      congr 1
      simp_rw [trace_permute4Qubit_kron_mul_kron, ← Finset.mul_sum, ← CStarMatrix.trace_sum,
        ← Finset.mul_sum, ← kron_sum_right, (pauliZObs).sum_eq_one, ← kron_sum_left,
        (pauliZObs).sum_eq_one, kron_one_one, mul_one, hρ₂.trace_eq_one, mul_one]
    have hcell (a1 b1 : Fin 2) :
        (∑ a2 : Fin 2, ∑ b2 : Fin 2,
          if nonMonoGapGame.win (.inr x) (.inr y) (a1, a2) (b1, b2) then
            P.prob (.inr x) (.inr y) (a1, a2) (b1, b2) else 0) =
        if !(chshGame.win x y a1 b1) then
          (quantumCorrelation ρ₁ hρ₁ chshOptAlice chshOptBob).prob x y a1 b1 else 0 := by
      change (∑ a2 : Fin 2, ∑ b2 : Fin 2,
          if !(chshGame.win x y a1 b1) then P.prob (.inr x) (.inr y) (a1, a2) (b1, b2) else 0) = _
      cases h : !(chshGame.win x y a1 b1)
      · simp
      · simp only [↓reduceIte, hsum_z a1 b1]
    calc (∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2,
          if nonMonoGapGame.win (.inr x) (.inr y) (a1, a2) (b1, b2) then
            P.prob (.inr x) (.inr y) (a1, a2) (b1, b2) else 0)
        = ∑ a1 : Fin 2, ∑ b1 : Fin 2, ∑ a2 : Fin 2, ∑ b2 : Fin 2,
          if nonMonoGapGame.win (.inr x) (.inr y) (a1, a2) (b1, b2) then
            P.prob (.inr x) (.inr y) (a1, a2) (b1, b2) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a1 : Fin 2, ∑ b1 : Fin 2,
          if !(chshGame.win x y a1 b1) then
            (quantumCorrelation ρ₁ hρ₁ chshOptAlice chshOptBob).prob x y a1 b1 else 0 :=
          Finset.sum_congr rfl fun a1 _ ↦ Finset.sum_congr rfl fun b1 _ ↦ hcell a1 b1
  have hcompl_chsh :
      (∑ x : Fin 2, ∑ y : Fin 2, nonMonoGapGame.pi (.inr x) (.inr y) *
        ∑ a1 : Fin 2, ∑ b1 : Fin 2,
          if !(chshGame.win x y a1 b1) then
            (quantumCorrelation ρ₁ hρ₁ chshOptAlice chshOptBob).prob x y a1 b1 else 0) =
      (1 / 20 : ℝ) * (1 - gameScore chshGame
        (quantumCorrelation ρ₁ hρ₁ chshOptAlice chshOptBob)) := by
    let Q := quantumCorrelation ρ₁ hρ₁ chshOptAlice chshOptBob
    have hxy (x y : Fin 2) :
        (∑ a1 : Fin 2, ∑ b1 : Fin 2, if !(chshGame.win x y a1 b1) then Q.prob x y a1 b1 else 0) +
          (∑ a1 : Fin 2, ∑ b1 : Fin 2, if chshGame.win x y a1 b1 then Q.prob x y a1 b1 else 0) =
          1 := by
      rw [← Finset.sum_add_distrib]
      trans ∑ a1 : Fin 2, ∑ b1 : Fin 2, Q.prob x y a1 b1
      · refine Finset.sum_congr rfl fun a1 _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b1 _ ↦ by cases chshGame.win x y a1 b1 <;> simp
      · exact Q.sum_eq_one x y
    have hsum1 : (∑ x : Fin 2, ∑ y : Fin 2, (1 / 4 : ℝ) * ∑ a1 : Fin 2, ∑ b1 : Fin 2,
        if !(chshGame.win x y a1 b1) then Q.prob x y a1 b1 else 0) +
        gameScore chshGame Q = 1 := by
      rw [gameScore_def]
      simp only [chshGame_pi]
      rw [← Finset.sum_add_distrib]
      trans ∑ x : Fin 2, ∑ y : Fin 2, (1 / 4 : ℝ)
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← mul_add, hxy x y, mul_one]
      · norm_num
    have h80 : (∑ x : Fin 2, ∑ y : Fin 2, nonMonoGapGame.pi (.inr x) (.inr y) *
        ∑ a1 : Fin 2, ∑ b1 : Fin 2,
          if !(chshGame.win x y a1 b1) then Q.prob x y a1 b1 else 0) =
        (1 / 20 : ℝ) * ∑ x : Fin 2, ∑ y : Fin 2, (1 / 4 : ℝ) * ∑ a1 : Fin 2, ∑ b1 : Fin 2,
          if !(chshGame.win x y a1 b1) then Q.prob x y a1 b1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hpi : nonMonoGapGame.pi (.inr x) (.inr y) = 1 / 80 := rfl
      rw [hpi]
      ring
    rw [h80]
    linarith
  rw [gameScore_def, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  have hz12 : (∑ x : Fin 3, ∑ y : Fin 2, nonMonoGapGame.pi (.inl x) (.inr y) *
      ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
        if nonMonoGapGame.win (.inl x) (.inr y) a b then
          P.prob (.inl x) (.inr y) a b else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    have hpi : nonMonoGapGame.pi (.inl x) (.inr y) = 0 := rfl
    rw [hpi, zero_mul]
  have hz21 : (∑ x : Fin 2, ∑ y : Fin 3, nonMonoGapGame.pi (.inr x) (.inl y) *
      ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
        if nonMonoGapGame.win (.inr x) (.inl y) a b then
          P.prob (.inr x) (.inl y) a b else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    have hpi : nonMonoGapGame.pi (.inr x) (.inl y) = 0 := rfl
    rw [hpi, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hz12, hz21, add_zero, zero_add]
  simp_rw [hprob_inr]
  rw [hcompl_chsh]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x = y ∨ y = x + 1
  · have hpi : nonMonoGapGame.pi (.inl x) (.inl y) = 19 / 120 := by
      change nonMonoPi (.inl x) (.inl y) = _
      simp [nonMonoPi, hxy]
    rw [hpi]
    simp only [hxy, ↓reduceIte]
    congr 1
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a1 _ ↦ Finset.sum_congr rfl fun a2 _ ↦
      Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦ ?_
    change (if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
        P.prob (.inl x) (.inl y) (a1, a2) (b1, b2) else 0) = _
    rw [hprob_inl]
  · have hpi : nonMonoGapGame.pi (.inl x) (.inl y) = 0 := by
      change nonMonoPi (.inl x) (.inl y) = _
      simp [nonMonoPi, hxy]
    rw [hpi, zero_mul]
    simp only [hxy, ↓reduceIte, mul_zero]

private lemma nonMono_tri_ideal :
    (∑ x : Fin 3, ∑ y : Fin 3, if x = y ∨ y = x + 1 then
      ∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2,
        (if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
          (CStarMatrix.trace (eprState * kron (pauliZObs a1) (pauliZObs b1)) *
            CStarMatrix.trace (eprState * kron (triSingleObs x a2) (triSingleObs y b2))).re
        else 0) else 0) = 21 / 4 := by
  have hxy (x y : Fin 3) :
      (∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2,
        (if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
          (CStarMatrix.trace (eprState * kron (pauliZObs a1) (pauliZObs b1)) *
            CStarMatrix.trace (eprState * kron (triSingleObs x a2) (triSingleObs y b2))).re
        else 0)) = if x = y then (1 : ℝ) else 3 / 4 := by
    simp_rw [trace_epr_pauliZObs, trace_epr_triSingleObs, Fin.sum_univ_two]
    fin_cases x <;> fin_cases y <;> norm_num
  simp_rw [hxy]
  simp [Fin.sum_univ_three]
  norm_num

private lemma nonMono_tri_mix_left (ρ₂ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hρ₂ : CStarMatrix.IsDensityMatrix ρ₂) :
    (∑ x : Fin 3, ∑ y : Fin 3, if x = y ∨ y = x + 1 then
      ∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2,
        (if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
          (CStarMatrix.trace (maximallyMixed (Fin 2 × Fin 2) *
              kron (pauliZObs a1) (pauliZObs b1)) *
            CStarMatrix.trace (ρ₂ * kron (triSingleObs x a2) (triSingleObs y b2))).re
        else 0) else 0) = 3 := by
  have hxy (x y : Fin 3) :
      (∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2,
        (if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
          (CStarMatrix.trace (maximallyMixed (Fin 2 × Fin 2) *
              kron (pauliZObs a1) (pauliZObs b1)) *
            CStarMatrix.trace (ρ₂ * kron (triSingleObs x a2) (triSingleObs y b2))).re
        else 0)) = 1 / 2 := by
    simp_rw [trace_mix_kron_pauliZObs]
    have hre (a2 b2 : Fin 2) :
        ((1 / 4 : ℂ) * CStarMatrix.trace (ρ₂ * kron (triSingleObs x a2) (triSingleObs y b2))).re =
          (1 / 4 : ℝ) * (CStarMatrix.trace
            (ρ₂ * kron (triSingleObs x a2) (triSingleObs y b2))).re := by
      have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
      rw [h14, Complex.re_ofReal_mul]
    simp_rw [hre]
    have hpair (a2 b2 : Fin 2) :
        (∑ a1 : Fin 2, ∑ b1 : Fin 2,
          if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
            (1 / 4 : ℝ) * (CStarMatrix.trace
              (ρ₂ * kron (triSingleObs x a2) (triSingleObs y b2))).re
          else 0) =
        (1 / 2 : ℝ) * (CStarMatrix.trace
          (ρ₂ * kron (triSingleObs x a2) (triSingleObs y b2))).re := by
      by_cases he : x = y <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [he, Fin.sum_univ_two] <;> ring
    let f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun a1 a2 b1 b2 ↦
      if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
        (1 / 4 : ℝ) * (CStarMatrix.trace (ρ₂ * kron (triSingleObs x a2) (triSingleObs y b2))).re
      else 0
    have hswap : (∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2, f a1 a2 b1 b2) =
        ∑ a2 : Fin 2, ∑ b2 : Fin 2, ∑ a1 : Fin 2, ∑ b1 : Fin 2, f a1 a2 b1 b2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2 _ ↦ ?_
      have h1 : (∑ a1 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2, f a1 a2 b1 b2) =
          ∑ a1 : Fin 2, ∑ b2 : Fin 2, ∑ b1 : Fin 2, f a1 a2 b1 b2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1, Finset.sum_comm]
    change (∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2, f a1 a2 b1 b2) = 1 / 2
    rw [hswap]
    have hp : (∑ a2 : Fin 2, ∑ b2 : Fin 2, ∑ a1 : Fin 2, ∑ b1 : Fin 2, f a1 a2 b1 b2) =
        ∑ a2 : Fin 2, ∑ b2 : Fin 2, (1 / 2 : ℝ) *
          (CStarMatrix.trace (ρ₂ * kron (triSingleObs x a2) (triSingleObs y b2))).re :=
      Finset.sum_congr rfl fun a2 _ ↦ Finset.sum_congr rfl fun b2 _ ↦ hpair a2 b2
    rw [hp]
    simp_rw [← Finset.mul_sum, ← Complex.re_sum, ← CStarMatrix.trace_sum]
    have hsum : (∑ a2 : Fin 2, ∑ b2 : Fin 2,
        ρ₂ * kron (triSingleObs x a2) (triSingleObs y b2)) = ρ₂ := by
      simp_rw [← Finset.mul_sum]
      have h1 : (∑ a2 : Fin 2, ∑ b2 : Fin 2,
          kron (triSingleObs x a2) (triSingleObs y b2)) = 1 := by
        simp_rw [← kron_sum_right, (triSingleObs y).sum_eq_one, ← kron_sum_left,
          (triSingleObs x).sum_eq_one, kron_one_one]
      rw [h1, mul_one]
    rw [hsum, hρ₂.trace_eq_one, Complex.one_re, mul_one]
  simp_rw [hxy]
  simp [Fin.sum_univ_three]; norm_num

private lemma nonMono_tri_mix_right (ρ₁ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hρ₁ : CStarMatrix.IsDensityMatrix ρ₁) :
    (∑ x : Fin 3, ∑ y : Fin 3, if x = y ∨ y = x + 1 then
      ∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2,
        (if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
          (CStarMatrix.trace (ρ₁ * kron (pauliZObs a1) (pauliZObs b1)) *
            CStarMatrix.trace (maximallyMixed (Fin 2 × Fin 2) *
              kron (triSingleObs x a2) (triSingleObs y b2))).re
        else 0) else 0) = 3 := by
  have hxy (x y : Fin 3) :
      (∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2,
        (if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
          (CStarMatrix.trace (ρ₁ * kron (pauliZObs a1) (pauliZObs b1)) *
            CStarMatrix.trace (maximallyMixed (Fin 2 × Fin 2) *
              kron (triSingleObs x a2) (triSingleObs y b2))).re
        else 0)) = 1 / 2 := by
    simp_rw [trace_mix_kron_triSingleObs]
    have hre (a1 b1 : Fin 2) :
        (CStarMatrix.trace (ρ₁ * kron (pauliZObs a1) (pauliZObs b1)) * (1 / 4 : ℂ)).re =
          (1 / 4 : ℝ) * (CStarMatrix.trace (ρ₁ * kron (pauliZObs a1) (pauliZObs b1))).re := by
      have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
      rw [mul_comm, h14, Complex.re_ofReal_mul]
    simp_rw [hre]
    have hpair (a1 b1 : Fin 2) :
        (∑ a2 : Fin 2, ∑ b2 : Fin 2,
          if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
            (1 / 4 : ℝ) * (CStarMatrix.trace (ρ₁ * kron (pauliZObs a1) (pauliZObs b1))).re
          else 0) =
        (1 / 2 : ℝ) * (CStarMatrix.trace (ρ₁ * kron (pauliZObs a1) (pauliZObs b1))).re := by
      by_cases he : x = y <;> fin_cases a1 <;> fin_cases b1 <;>
        simp [he, Fin.sum_univ_two] <;> ring
    let f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun a1 a2 b1 b2 ↦
      if (if x = y then (a1 == a2) == (b1 == b2) else !((a1 == a2) == (b1 == b2))) then
        (1 / 4 : ℝ) * (CStarMatrix.trace (ρ₁ * kron (pauliZObs a1) (pauliZObs b1))).re
      else 0
    have hswap : (∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2, f a1 a2 b1 b2) =
        ∑ a1 : Fin 2, ∑ b1 : Fin 2, ∑ a2 : Fin 2, ∑ b2 : Fin 2, f a1 a2 b1 b2 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    change (∑ a1 : Fin 2, ∑ a2 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2, f a1 a2 b1 b2) = 1 / 2
    rw [hswap]
    have hp : (∑ a1 : Fin 2, ∑ b1 : Fin 2, ∑ a2 : Fin 2, ∑ b2 : Fin 2, f a1 a2 b1 b2) =
        ∑ a1 : Fin 2, ∑ b1 : Fin 2, (1 / 2 : ℝ) *
          (CStarMatrix.trace (ρ₁ * kron (pauliZObs a1) (pauliZObs b1))).re :=
      Finset.sum_congr rfl fun a1 _ ↦ Finset.sum_congr rfl fun b1 _ ↦ hpair a1 b1
    rw [hp]
    simp_rw [← Finset.mul_sum, ← Complex.re_sum, ← CStarMatrix.trace_sum]
    have hsum : (∑ a1 : Fin 2, ∑ b1 : Fin 2, ρ₁ * kron (pauliZObs a1) (pauliZObs b1)) = ρ₁ := by
      simp_rw [← Finset.mul_sum]
      have h1 : (∑ a1 : Fin 2, ∑ b1 : Fin 2, kron (pauliZObs a1) (pauliZObs b1)) = 1 := by
        simp_rw [← kron_sum_right, (pauliZObs).sum_eq_one, ← kron_sum_left,
          (pauliZObs).sum_eq_one, kron_one_one]
      rw [h1, mul_one]
    rw [hsum, hρ₁.trace_eq_one, Complex.one_re, mul_one]
  simp_rw [hxy]
  simp [Fin.sum_univ_three]; norm_num

/-- Four-qubit counterexample to unconditional depolarizing gap monotonicity: on `nonMonoGapGame`
under `permute4Qubit (depolarizing4Qubit η (kron eprState eprState))`, we have
`k_mixed = 1 / 2 < classicalBound nonMonoGapGame < k_ideal`, yet `gap (1 / 10) < gap (1 / 20) <
gap 0`. -/
theorem erratum_strictlyIncGap_fourQubit :
    let k_ideal := (137 / 160 : ℝ) - Real.sqrt 2 / 80
    let k_mixed := (1 / 2 : ℝ)
    let gap := fun η : unitInterval ↦
      let ρ := permute4Qubit (depolarizing4Qubit η η.2.1 η.2.2 (kron eprState eprState))
      gameScore nonMonoGapGame (bipartiteQuantumCorrelation ρ
        (isDensityMatrix_permute4Qubit ((depolarizing4Qubit η η.2.1 η.2.2).map_isDensityMatrix
          (isDensityMatrix_kron isDensityMatrix_eprState isDensityMatrix_eprState)))
        nonMonoAliceProd nonMonoBobProd) - classicalBound nonMonoGapGame
    k_mixed < classicalBound nonMonoGapGame ∧
      classicalBound nonMonoGapGame < k_ideal ∧
      gap ⟨1 / 10, by norm_num, by norm_num⟩ < gap ⟨1 / 20, by norm_num, by norm_num⟩ ∧
      gap ⟨1 / 20, by norm_num, by norm_num⟩ < gap 0 := by
  intro k_ideal k_mixed gap
  have hk_eq (η : unitInterval) :
      gap η = -(Real.sqrt 2 / 80) * (η : ℝ) ^ 2 + (57 / 160 : ℝ) * (η : ℝ) ^ 4 +
        1 / 2 - 199 / 240 := by
    dsimp only [gap]
    rw [nonMonoGapGame_classicalBound]
    let ρ := permute4Qubit (depolarizing4Qubit η η.2.1 η.2.2 (kron eprState eprState))
    let hρ : CStarMatrix.IsDensityMatrix ρ :=
      isDensityMatrix_permute4Qubit ((depolarizing4Qubit η η.2.1 η.2.2).map_isDensityMatrix
        (isDensityMatrix_kron isDensityMatrix_eprState isDensityMatrix_eprState))
    let ρ_id := permute4Qubit (kron eprState eprState)
    let h_id : CStarMatrix.IsDensityMatrix ρ_id :=
      isDensityMatrix_permute4Qubit (isDensityMatrix_kron isDensityMatrix_eprState
        isDensityMatrix_eprState)
    let ρ_p1 := permute4Qubit (kron eprState (maximallyMixed (Fin 2 × Fin 2)))
    let h_p1 : CStarMatrix.IsDensityMatrix ρ_p1 :=
      isDensityMatrix_permute4Qubit (isDensityMatrix_kron isDensityMatrix_eprState
        (isDensityMatrix_maximallyMixed _))
    let ρ_p2 := permute4Qubit (kron (maximallyMixed (Fin 2 × Fin 2)) eprState)
    let h_p2 : CStarMatrix.IsDensityMatrix ρ_p2 :=
      isDensityMatrix_permute4Qubit (isDensityMatrix_kron (isDensityMatrix_maximallyMixed _)
        isDensityMatrix_eprState)
    let ρ_mx := permute4Qubit
      (kron (maximallyMixed (Fin 2 × Fin 2)) (maximallyMixed (Fin 2 × Fin 2)))
    let h_mx : CStarMatrix.IsDensityMatrix ρ_mx :=
      isDensityMatrix_permute4Qubit (isDensityMatrix_kron (isDensityMatrix_maximallyMixed _)
        (isDensityMatrix_maximallyMixed _))
    have hlin : ρ =
        (((η : ℝ) ^ 4 : ℝ) : ℂ) • ρ_id +
          (((η : ℝ) ^ 2 * (1 - (η : ℝ) ^ 2) : ℝ) : ℂ) • ρ_p1 +
          (((η : ℝ) ^ 2 * (1 - (η : ℝ) ^ 2) : ℝ) : ℂ) • ρ_p2 +
          (((1 - (η : ℝ) ^ 2) ^ 2 : ℝ) : ℂ) • ρ_mx := by
      have h4 := depolarizing4Qubit_kron η.2.1 η.2.2
        isDensityMatrix_eprState.trace_eq_one isDensityMatrix_eprState.trace_eq_one
      ext i j
      have hij := congrArg (fun M : CStarMatrix _ _ ℂ ↦
        M (eprToAliceBobEquiv.symm i) (eprToAliceBobEquiv.symm j)) h4
      simpa only [ρ, ρ_id, ρ_p1, ρ_p2, ρ_mx, permute4Qubit_def, reindexCStar_apply,
        CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul, Complex.ofReal_pow] using hij
    have hscore_split : gameScore nonMonoGapGame
        (bipartiteQuantumCorrelation ρ hρ nonMonoAliceProd nonMonoBobProd) =
        (η : ℝ) ^ 4 * gameScore nonMonoGapGame (bipartiteQuantumCorrelation ρ_id h_id
          nonMonoAliceProd nonMonoBobProd) +
        ((η : ℝ) ^ 2 * (1 - (η : ℝ) ^ 2)) * gameScore nonMonoGapGame
          (bipartiteQuantumCorrelation ρ_p1 h_p1 nonMonoAliceProd nonMonoBobProd) +
        ((η : ℝ) ^ 2 * (1 - (η : ℝ) ^ 2)) * gameScore nonMonoGapGame
          (bipartiteQuantumCorrelation ρ_p2 h_p2 nonMonoAliceProd nonMonoBobProd) +
        ((1 - (η : ℝ) ^ 2) ^ 2) * gameScore nonMonoGapGame (bipartiteQuantumCorrelation ρ_mx
          h_mx nonMonoAliceProd nonMonoBobProd) := by
      rw [gameScore_def, gameScore_def, gameScore_def, gameScore_def, gameScore_def]
      have hprob_lin (x y a b) :
          (bipartiteQuantumCorrelation ρ hρ nonMonoAliceProd nonMonoBobProd).prob x y a b =
            (η : ℝ) ^ 4 * (bipartiteQuantumCorrelation ρ_id h_id nonMonoAliceProd
              nonMonoBobProd).prob x y a b +
            ((η : ℝ) ^ 2 * (1 - (η : ℝ) ^ 2)) * (bipartiteQuantumCorrelation ρ_p1 h_p1
              nonMonoAliceProd nonMonoBobProd).prob x y a b +
            ((η : ℝ) ^ 2 * (1 - (η : ℝ) ^ 2)) * (bipartiteQuantumCorrelation ρ_p2 h_p2
              nonMonoAliceProd nonMonoBobProd).prob x y a b +
            ((1 - (η : ℝ) ^ 2) ^ 2) * (bipartiteQuantumCorrelation ρ_mx h_mx nonMonoAliceProd
              nonMonoBobProd).prob x y a b := by
        simp only [bipartiteQuantumCorrelation_prob]
        rw [hlin, CStarMatrix.add_mul, CStarMatrix.add_mul, CStarMatrix.add_mul,
          CStarMatrix.trace_add, CStarMatrix.trace_add, CStarMatrix.trace_add,
          CStarMatrix.smul_mul, CStarMatrix.smul_mul, CStarMatrix.smul_mul, CStarMatrix.smul_mul,
          CStarMatrix.trace_smul, CStarMatrix.trace_smul, CStarMatrix.trace_smul,
          CStarMatrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          Complex.add_re, Complex.add_re, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul]
      have hxw (x y : Fin 3 ⊕ Fin 2) (a b : Fin 2 × Fin 2) :
          nonMonoGapGame.pi x y * (if nonMonoGapGame.win x y a b then
            (bipartiteQuantumCorrelation ρ hρ nonMonoAliceProd nonMonoBobProd).prob x y a b
            else 0) =
          (η : ℝ) ^ 4 * (nonMonoGapGame.pi x y * (if nonMonoGapGame.win x y a b then
            (bipartiteQuantumCorrelation ρ_id h_id nonMonoAliceProd nonMonoBobProd).prob x y a b
            else 0)) +
          ((η : ℝ) ^ 2 * (1 - (η : ℝ) ^ 2)) * (nonMonoGapGame.pi x y *
            (if nonMonoGapGame.win x y a b then
              (bipartiteQuantumCorrelation ρ_p1 h_p1 nonMonoAliceProd nonMonoBobProd).prob x y a b
              else 0)) +
          ((η : ℝ) ^ 2 * (1 - (η : ℝ) ^ 2)) * (nonMonoGapGame.pi x y *
            (if nonMonoGapGame.win x y a b then
              (bipartiteQuantumCorrelation ρ_p2 h_p2 nonMonoAliceProd nonMonoBobProd).prob x y a b
              else 0)) +
          ((1 - (η : ℝ) ^ 2) ^ 2) * (nonMonoGapGame.pi x y *
            (if nonMonoGapGame.win x y a b then
              (bipartiteQuantumCorrelation ρ_mx h_mx nonMonoAliceProd nonMonoBobProd).prob x y a b
              else 0)) := by
        by_cases hw : nonMonoGapGame.win x y a b
        · simp only [hw, ↓reduceIte, hprob_lin]; ring
        · simp [hw]
      simp_rw [Finset.mul_sum, hxw, Finset.sum_add_distrib]
    have sid := nonMono_prod_score eprState eprState isDensityMatrix_eprState
      isDensityMatrix_eprState
    have sp1 := nonMono_prod_score eprState (maximallyMixed _) isDensityMatrix_eprState
      (isDensityMatrix_maximallyMixed _)
    have sp2 := nonMono_prod_score (maximallyMixed _) eprState
      (isDensityMatrix_maximallyMixed _) isDensityMatrix_eprState
    have smx := nonMono_prod_score (maximallyMixed _) (maximallyMixed _)
      (isDensityMatrix_maximallyMixed _) (isDensityMatrix_maximallyMixed _)
    rw [nonMono_tri_ideal, chsh_opt_score_epr] at sid
    rw [nonMono_tri_mix_right eprState isDensityMatrix_eprState, chsh_opt_score_epr] at sp1
    rw [nonMono_tri_mix_left eprState isDensityMatrix_eprState,
      chsh_opt_score_maximallyMixed] at sp2
    rw [nonMono_tri_mix_left (maximallyMixed _) (isDensityMatrix_maximallyMixed _),
      chsh_opt_score_maximallyMixed] at smx
    change gameScore nonMonoGapGame (bipartiteQuantumCorrelation ρ hρ nonMonoAliceProd
      nonMonoBobProd) - 199 / 240 = _
    rw [hscore_split, sid, sp1, sp2, smx]
    ring
  have h2lo : (1.414 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2hi : Real.sqrt 2 < 1.415 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hbound : k_mixed < classicalBound nonMonoGapGame ∧
      classicalBound nonMonoGapGame < k_ideal := by
    rw [nonMonoGapGame_classicalBound]
    dsimp only [k_ideal, k_mixed]
    constructor <;> linarith
  have h0 : gap 0 = 1 / 2 - 199 / 240 := by
    rw [hk_eq 0]; norm_num
  have h20 : gap ⟨1 / 20, by norm_num, by norm_num⟩ =
      -(Real.sqrt 2 / 80) * (1 / 20 : ℝ) ^ 2 + (57 / 160 : ℝ) * (1 / 20 : ℝ) ^ 4 +
        1 / 2 - 199 / 240 :=
    hk_eq ⟨1 / 20, by norm_num, by norm_num⟩
  have h10 : gap ⟨1 / 10, by norm_num, by norm_num⟩ =
      -(Real.sqrt 2 / 80) * (1 / 10 : ℝ) ^ 2 + (57 / 160 : ℝ) * (1 / 10 : ℝ) ^ 4 +
        1 / 2 - 199 / 240 :=
    hk_eq ⟨1 / 10, by norm_num, by norm_num⟩
  refine ⟨hbound.1, hbound.2, ?_, ?_⟩
  · rw [h10, h20]; nlinarith [h2lo, h2hi]
  · rw [h20, h0]; nlinarith [h2lo, h2hi]

end ErratumStrictlyIncGap

/-! ### Discrepancy 5: Finite-`n` Failures of `η* < η†` (`main.tex:1187–1199`) -/

section ErratumEtastarLessEtadag

private lemma chsh_convincingness_one (η : unitInterval) :
    convincingness 1 (classicalBoundUnit chshGame) (chshDepolarizedScoreUnit η) = 3 / 4 := by
  have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2lt : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr : roundHalfUp ((1 : ℝ) * (chshDepolarizedScoreUnit η : ℝ)) = 1 := by
    rw [roundHalfUp_def, chshDepolarizedScoreUnit_coe, one_mul]
    have hsq_nn : 0 ≤ (η : ℝ) ^ 2 := sq_nonneg _
    have hsq_le : (η : ℝ) ^ 2 ≤ 1 := by nlinarith [η.2.1, η.2.2]
    refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩ <;> push_cast <;>
      nlinarith [h2nn, h2lt, hsq_nn, hsq_le]
  have hsum := convincingness_eq_sum 1 (classicalBoundUnit chshGame) (chshDepolarizedScoreUnit η)
  simp only [Nat.cast_one] at hsum
  rw [hr, show (Finset.Icc 1 1 : Finset ℕ) = {1} from rfl, Finset.sum_singleton,
    classicalBoundUnit_coe, chsh_classicalBound] at hsum
  simpa using hsum

private lemma chsh_roundHalfUp_two_lt {η : unitInterval} (hη : (η : ℝ) < etaStarCHSH) :
    roundHalfUp ((2 : ℝ) * (chshDepolarizedScoreUnit η : ℝ)) = 1 := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (η : ℝ) ^ 2 < 1 / Real.sqrt 2 := by
    have hlt := pow_lt_pow_left₀ hη η.2.1 (by norm_num : 2 ≠ 0)
    have hs : etaStarCHSH ^ 2 = 1 / Real.sqrt 2 := by
      rw [etaStarCHSH_def]
      exact Real.sq_sqrt (div_nonneg zero_le_one h2pos.le)
    linarith
  have hmul : (Real.sqrt 2 / 2) * (η : ℝ) ^ 2 < 1 / 2 := by
    calc (Real.sqrt 2 / 2) * (η : ℝ) ^ 2
        < (Real.sqrt 2 / 2) * (1 / Real.sqrt 2) :=
          mul_lt_mul_of_pos_left hsq (half_pos h2pos)
      _ = 1 / 2 := by field_simp [h2pos.ne']
  rw [roundHalfUp_def, chshDepolarizedScoreUnit_coe]
  refine Nat.floor_eq_iff (by nlinarith [sq_nonneg (η : ℝ), h2pos]) |>.mpr ⟨?_, ?_⟩ <;>
    push_cast <;> nlinarith [sq_nonneg (η : ℝ), h2pos]

private lemma chsh_roundHalfUp_two_ge {η : unitInterval} (hη : etaStarCHSH ≤ (η : ℝ)) :
    roundHalfUp ((2 : ℝ) * (chshDepolarizedScoreUnit η : ℝ)) = 2 := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2lt : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq_ge : 1 / Real.sqrt 2 ≤ (η : ℝ) ^ 2 := by
    have hle := pow_le_pow_left₀ etaStarCHSH_pos.le hη 2
    have hs : etaStarCHSH ^ 2 = 1 / Real.sqrt 2 := by
      rw [etaStarCHSH_def]
      exact Real.sq_sqrt (div_nonneg zero_le_one h2pos.le)
    linarith
  have hmul : 1 / 2 ≤ (Real.sqrt 2 / 2) * (η : ℝ) ^ 2 := by
    calc (1 / 2 : ℝ) = (Real.sqrt 2 / 2) * (1 / Real.sqrt 2) := by
          field_simp [h2pos.ne']
      _ ≤ (Real.sqrt 2 / 2) * (η : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (half_pos h2pos).le
  have hsq_le : (η : ℝ) ^ 2 ≤ 1 := by nlinarith [η.2.1, η.2.2]
  rw [roundHalfUp_def, chshDepolarizedScoreUnit_coe]
  refine Nat.floor_eq_iff (by nlinarith [sq_nonneg (η : ℝ), h2pos]) |>.mpr ⟨?_, ?_⟩ <;>
    push_cast <;> nlinarith [sq_nonneg (η : ℝ), h2pos, h2lt]

/-- Finite-`n` counterexamples to `etaStarCHSH < sigCrossing` on `chshGame`:
1. `(n = 1, α = 1 / 20)`: `sigCrossingSet = ∅` (no crossing exists anywhere in `[0, 1]`).
2. `(n = 1, α = 3 / 4)`: `sigCrossingSet` is nonempty (`[0, 1]`), yet `sigCrossing = 0 <
   etaStarCHSH`.
3. `(n = 2, α = 9 / 16)`: `sigCrossingSet = [etaStarCHSH, 1]` and `sigCrossing = etaStarCHSH`. -/
theorem erratum_etastarLessEtadag :
    let ωc := classicalBoundUnit chshGame
    let ωfn := chshDepolarizedScoreUnit
    sigCrossingSet 1 ωc ωfn (1 / 20) = ∅ ∧
    ((sigCrossingSet 1 ωc ωfn (3 / 4)).Nonempty ∧
      sigCrossing 1 ωc ωfn (3 / 4) = 0 ∧
      sigCrossing 1 ωc ωfn (3 / 4) < etaStarCHSH) ∧
    (sigCrossingSet 2 ωc ωfn (9 / 16) = Set.Icc etaStarCHSH 1 ∧
      (sigCrossingSet 2 ωc ωfn (9 / 16)).Nonempty ∧
      sigCrossing 2 ωc ωfn (9 / 16) = etaStarCHSH ∧
      ¬ (etaStarCHSH < sigCrossing 2 ωc ωfn (9 / 16))) := by
  intro ωc ωfn
  have h1_empty : sigCrossingSet 1 ωc ωfn (1 / 20) = ∅ := by
    ext x
    simp only [sigCrossingSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_exists]
    intro η ⟨_, hle⟩
    rw [chsh_convincingness_one η] at hle
    norm_num at hle
  have h1_set_34 : sigCrossingSet 1 ωc ωfn (3 / 4) = Set.Icc 0 1 := by
    ext x
    simp only [sigCrossingSet_def, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨η, rfl, _⟩; exact η.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl, (chsh_convincingness_one ⟨x, hx⟩).le⟩
  have h1_zero_34 : sigCrossing 1 ωc ωfn (3 / 4) = 0 := by
    rw [sigCrossing_def, h1_set_34, csInf_Icc zero_le_one]
  have h2_set : sigCrossingSet 2 ωc ωfn (9 / 16) = Set.Icc etaStarCHSH 1 := by
    ext x
    simp only [sigCrossingSet_def, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨η, rfl, hle⟩
      refine ⟨?_, η.2.2⟩
      by_contra hlt
      push Not at hlt
      have hconv : convincingness 2 ωc (ωfn η) = 15 / 16 := by
        have hsum := convincingness_eq_sum 2 ωc (ωfn η)
        dsimp only [ωfn] at hsum
        simp only [Nat.cast_ofNat] at hsum
        rw [chsh_roundHalfUp_two_lt hlt,
          show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
          Finset.sum_pair (by norm_num), classicalBoundUnit_coe, chsh_classicalBound] at hsum
        rw [hsum]
        norm_num [Nat.choose]
      linarith
    · intro ⟨hlo, hhi⟩
      let ηx : unitInterval := ⟨x, etaStarCHSH_pos.le.trans hlo, hhi⟩
      refine ⟨ηx, rfl, ?_⟩
      have hconv : convincingness 2 ωc (ωfn ηx) = 9 / 16 := by
        have hsum := convincingness_eq_sum 2 ωc (ωfn ηx)
        dsimp only [ωfn] at hsum
        simp only [Nat.cast_ofNat] at hsum
        have hlo' : etaStarCHSH ≤ (ηx : ℝ) := hlo
        rw [chsh_roundHalfUp_two_ge hlo',
          show (Finset.Icc 2 2 : Finset ℕ) = {2} from rfl,
          Finset.sum_singleton, classicalBoundUnit_coe, chsh_classicalBound] at hsum
        rw [hsum]
        norm_num [Nat.choose]
      exact hconv.le
  have h2_eq : sigCrossing 2 ωc ωfn (9 / 16) = etaStarCHSH := by
    rw [sigCrossing_def, h2_set, csInf_Icc etaStarCHSH_lt_one.le]
  refine ⟨h1_empty,
    ⟨⟨0, by rw [h1_set_34]; norm_num⟩, h1_zero_34, h1_zero_34 ▸ etaStarCHSH_pos⟩,
    ⟨h2_set, ⟨1, by rw [h2_set]; exact ⟨etaStarCHSH_lt_one.le, le_rfl⟩⟩, h2_eq, ?_⟩⟩
  rw [h2_eq]
  exact lt_irrefl _

end ErratumEtastarLessEtadag

/-! ### Discrepancy 6: Formula and Table 2 Discrepancies (`main.tex:899, 1102–1109`) -/

section ErratumTablesAndFormulas

private lemma erratum_neg_log_one_div_twenty_bounds :
    (2.9957322729 : ℝ) < -Real.log (1 / 20 : ℝ) ∧ -Real.log (1 / 20 : ℝ) < 2.9957322742 := by
  have heq : -Real.log (1 / 20 : ℝ) = 2 * Real.log 2 + Real.log 5 := by
    rw [show (1 / 20 : ℝ) = ((2 : ℝ) * 10)⁻¹ by norm_num, Real.log_inv, neg_neg,
      Real.log_mul (by norm_num) (by norm_num), Real.log_ten_eq]
    ring
  rw [heq]
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_five_gt_d9],
    by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]⟩

/-- Comparison of Bernstein vs. power-basis coefficients for `(0.63748, 0.74686, 0.21875)`:
`fourQubitBernsteinPoly 0.63748 0.74686 0.21875 η = 0.30936 * η ^ 2 + 0.10937 * η ^ 4 + 0.21875`,
whereas `fourQubitBernsteinPoly 0.10937 0.30936 0.21875 1 = 0.10937 < 0.546875`. -/
theorem erratum_eq899_vs_table1_table3 :
    (∀ η : ℝ, fourQubitBernsteinPoly (63748 / 100000) (74686 / 100000) (21875 / 100000) η =
      (30936 / 100000 : ℝ) * η ^ 2 + (10937 / 100000 : ℝ) * η ^ 4 + 21875 / 100000) ∧
      fourQubitBernsteinPoly (10937 / 100000) (30936 / 100000) (21875 / 100000) 1 =
        10937 / 100000 ∧
      fourQubitBernsteinPoly (10937 / 100000) (30936 / 100000) (21875 / 100000) 1 <
        546875 / 1000000 := by
  refine ⟨fun η ↦ ?_, ?_, ?_⟩
  · rw [fourQubitBernsteinPoly_def]; ring
  · rw [fourQubitBernsteinPoly_def]; norm_num
  · rw [fourQubitBernsteinPoly_def]; norm_num

/-- Exact arithmetic verification of gapped-expression constants and `gappedScore` values:
1. `1 / 2 - 17 / 18 = -4 / 9 ≠ -1.389`, and `gappedScore (2 / 9) (5 / 18) (1 / 2) (17 / 18)` lies
   in `(422, 423)` at `N_res = 1000` and `(4224, 4225)` at `N_res = 10000` (`α = 1 / 20`).
2. For `(0.25411, -0.00097, 0.36133, 0.546875)` at `α = 1 / 20`, `gappedScore` lies in
   `(621, 622)` at `N_res = 1000` and `(6213, 6214)` at `N_res = 10000`. -/
theorem erratum_table2_discrepancies :
    (1 / 2 - 17 / 18 : ℝ) = -4 / 9 ∧
      (-4 / 9 : ℝ) ≠ -1389 / 1000 ∧
      (-1389 / 1000 : ℝ) ^ 2 ≠ (16 / 81 : ℝ) ∧
      (422 : ℝ) < gappedScore (2 / 9) (5 / 18) (1 / 2) (17 / 18) 1000 (1 / 20) ∧
      gappedScore (2 / 9) (5 / 18) (1 / 2) (17 / 18) 1000 (1 / 20) < 423 ∧
      (4224 : ℝ) < gappedScore (2 / 9) (5 / 18) (1 / 2) (17 / 18) 10000 (1 / 20) ∧
      gappedScore (2 / 9) (5 / 18) (1 / 2) (17 / 18) 10000 (1 / 20) < 4225 ∧
      (621 : ℝ) < gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000)
        (546875 / 1000000) 1000 (1 / 20) ∧
      gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000)
        (546875 / 1000000) 1000 (1 / 20) < 622 ∧
      gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000)
        (546875 / 1000000) 10000 (1 / 20) =
        10 * gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000)
          (546875 / 1000000) 1000 (1 / 20) ∧
      (6213 : ℝ) < gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000)
        (546875 / 1000000) 10000 (1 / 20) ∧
      gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000)
        (546875 / 1000000) 10000 (1 / 20) < 6214 := by
  obtain ⟨hlog_lo, hlog_hi⟩ := erratum_neg_log_one_div_twenty_bounds
  have hlog_pos : 0 < -Real.log (1 / 20 : ℝ) := lt_trans (by norm_num) hlog_lo
  obtain ⟨hm1, _⟩ := gappedScore_table2_1k_bounds
  obtain ⟨hm10, _⟩ := gappedScore_table2_10k_bounds
  have hratio :
      ((25411 / 100000 + (-97 / 100000 : ℝ)) / |(36133 / 100000 : ℝ) - 546875 / 1000000|) ^ 2 =
        ((50628 : ℝ) / 37109) ^ 2 := by
    rw [show |(36133 / 100000 : ℝ) - 546875 / 1000000| = 37109 / 200000 by norm_num]
    ring
  have h1k_lo : (621 : ℝ) <
      gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000) (546875 / 1000000)
        1000 (1 / 20) := by
    rw [gappedScore_def, hratio, mul_div_assoc', lt_div_iff₀ hlog_pos]
    norm_num at *
    nlinarith
  have h1k_hi :
      gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000) (546875 / 1000000)
        1000 (1 / 20) < 622 := by
    rw [gappedScore_def, hratio, mul_div_assoc', div_lt_iff₀ hlog_pos]
    norm_num at *
    nlinarith
  have hscale :
      gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000) (546875 / 1000000)
        10000 (1 / 20) =
      10 * gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000) (546875 / 1000000)
        1000 (1 / 20) := by
    rw [gappedScore_def, gappedScore_def]
    ring
  have h10k_lo : (6213 : ℝ) <
      gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000) (546875 / 1000000)
        10000 (1 / 20) := by
    rw [gappedScore_def, hratio, mul_div_assoc', lt_div_iff₀ hlog_pos]
    norm_num at *
    nlinarith
  have h10k_hi :
      gappedScore (25411 / 100000) (-97 / 100000) (36133 / 100000) (546875 / 1000000)
        10000 (1 / 20) < 6214 := by
    rw [gappedScore_def, hratio, mul_div_assoc', div_lt_iff₀ hlog_pos]
    norm_num at *
    nlinarith
  exact ⟨by norm_num, by norm_num, by norm_num, hm1.1, hm1.2, hm10.1, hm10.2,
    h1k_lo, h1k_hi, hscale, h10k_lo, h10k_hi⟩

end ErratumTablesAndFormulas

end Papers.arxiv_2505_13537
