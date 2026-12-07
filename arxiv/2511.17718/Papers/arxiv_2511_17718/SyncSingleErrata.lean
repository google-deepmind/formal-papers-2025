module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Mirhosseini, Jie Luo, "Unified
   Error Analysis for Synchronous and Asynchronous Two-User Random Access", arXiv:2511.17718
   (v2), https://arxiv.org/abs/2511.17718. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17718.SyncSingleBound

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# `README.md#formalization-notes` Counterexamples for Theorem 2

Formalizes the literal Theorem 2 (`\label{GEP1}`, lines 173–192 of
`ISIT2026_Arxiv_Version.tex`, `arXiv:2511.17718v2`) bound variants
and exhibits genuine-carrier universal counterexamples (holding over all codebooks `C` and all
decoder rules `dec`) refuting both literal discrepancies:

1. `syncSingleLiteralCapBound_counterexample`: replacing union-bound cap `1` with `1 / |R_1|`
   (even with repaired non-strict `≤` in the RCU tail probability) yields
   `7 / 15 < 3 / 5 ≤ syncAvgGEP1`.
2. `syncSingleLiteralStrictBound_counterexample`: using strict `<` (`ℓ_g < ℓ_{g̃}`) instead of
   non-strict `≤` in the RCU tail probability (even with cap `1`) yields
   `0 < 1 / 2 ≤ syncAvgGEP1`.
3. `syncSingleLiteralPaperBound_counterexample`: refutes the full literal Theorem 2 RHS on both
   mechanisms.

## Main declarations

- `Papers.arxiv_2511_17718.rcuSingleStrictEmpty`,
  `Papers.arxiv_2511_17718.syncSingleLiteralCapBound`,
  `Papers.arxiv_2511_17718.syncSingleLiteralStrictBound`,
  `Papers.arxiv_2511_17718.syncSingleLiteralPaperBound`.
- `Papers.arxiv_2511_17718.syncSingleLiteralCapBound_counterexample`,
  `Papers.arxiv_2511_17718.syncSingleLiteralStrictBound_counterexample`,
  `Papers.arxiv_2511_17718.syncSingleLiteralPaperBound_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

section Helpers

private def singleRealPrior {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hsum, ENNReal.ofReal_one])

@[simp] private theorem toReal_singleRealPrior {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) (a : α) :
    (singleRealPrior w hw hsum a).toReal = w a := by
  rw [singleRealPrior, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw a)]

private theorem single_toReal_pmf_eq_one_of_unique {α : Type*} [Unique α]
    (μ : PMF α) (x : α) : (μ x).toReal = 1 := by
  let _ : Fintype α := Fintype.ofFinite α
  have h := PMF.sum_toReal_eq_one μ
  rw [Fintype.sum_unique] at h
  simpa [Subsingleton.elim x default] using h

end Helpers

section Thm2LiteralExpressions

variable {X₁ G₁ X₂ G₂ Y : Type*} {N : ℕ}

/-- Strict `<` RCU tail probability for Theorem 2 (`ℓ_g < ℓ_{g̃}`, line 180). -/
def rcuSingleStrictEmpty [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (y : Fin N → Y) : ℝ := by
  classical
  exact ∑ x₁' : Fin N → X₁,
    if syncSingleLikelihood W E₁ E₂ prior g x₁ y <
        syncSingleLikelihood W E₁ E₂ prior gTilde x₁' y
    then (E₁.wordPMF gTilde.1 x₁').toReal else 0

/-- Theorem 2 bound with the literal `1 / |R₁|` union-bound cap (with non-strict `≤` RCU). -/
def syncSingleLiteralCapBound [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) : ℝ := by
  classical
  exact ∑ g ∈ P₁.op,
    ((∑ gTilde ∈ P₁.op,
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
            min (1 / (P₁.op.card : ℝ))
              ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
                rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y)) +
      2 * ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
        singleMissCollBoundEmpty W E₁ E₂ prior g gTilde +
      2 * ∑ gTilde ∈ P₁.collision.filter (·.1 = g.1),
        singleMissCollBoundOne W E₁ E₂ prior g gTilde)

/-- Theorem 2 bound with strict `<` in the RCU tail probability (even with cap `1`). -/
def syncSingleLiteralStrictBound [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) : ℝ := by
  classical
  exact ∑ g ∈ P₁.op,
    ((∑ gTilde ∈ P₁.op,
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
            min 1 ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
              rcuSingleStrictEmpty W E₁ E₂ prior g gTilde x₁ y)) +
      2 * ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
        singleMissCollBoundEmpty W E₁ E₂ prior g gTilde +
      2 * ∑ gTilde ∈ P₁.collision.filter (·.1 = g.1),
        singleMissCollBoundOne W E₁ E₂ prior g gTilde)

/-- Full literal RHS of Theorem 2 (`\label{GEP1}`, lines 173–192 of
`ISIT2026_Arxiv_Version.tex`): both `1 / |R₁|` cap and strict `<` RCU tail probability. -/
def syncSingleLiteralPaperBound [Fintype X₁] [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (P₁ : RegionPartition (G₁ × G₂))
    (prior : PMF (G₁ × G₂)) : ℝ := by
  classical
  exact ∑ g ∈ P₁.op,
    ((∑ gTilde ∈ P₁.op,
        (prior g).toReal * ∑ x₁ : Fin N → X₁, ∑ y : Fin N → Y,
          (E₁.wordPMF g.1 x₁).toReal * (singleUserCondOutPMF W E₂ g.2 x₁ y).toReal *
            min (1 / (P₁.op.card : ℝ))
              ((2 : ℝ) ^ ((N : ℝ) * E₁.rate gTilde.1) *
                rcuSingleStrictEmpty W E₁ E₂ prior g gTilde x₁ y)) +
      2 * ∑ gTilde ∈ P₁.margin ∪ P₁.collision,
        singleMissCollBoundEmpty W E₁ E₂ prior g gTilde +
      2 * ∑ gTilde ∈ P₁.collision.filter (·.1 = g.1),
        singleMissCollBoundOne W E₁ E₂ prior g gTilde)

private lemma rcuSingleStrictEmpty_le_prob [Fintype X₁] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (prior : PMF (G₁ × G₂))
    (g gTilde : G₁ × G₂) (x₁ : Fin N → X₁) (y : Fin N → Y) :
    rcuSingleStrictEmpty W E₁ E₂ prior g gTilde x₁ y ≤
      rcuSingleProbEmpty W E₁ E₂ prior g gTilde x₁ y := by
  classical
  rw [rcuSingleStrictEmpty, rcuSingleProbEmpty_def]
  refine Finset.sum_le_sum fun x₁' _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact False.elim (h2 (le_of_lt h1))
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private lemma syncSingleLiteralPaperBound_le_cap [Fintype X₁] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    syncSingleLiteralPaperBound W E₁ E₂ P₁ prior ≤
      syncSingleLiteralCapBound W E₁ E₂ P₁ prior := by
  classical
  rw [syncSingleLiteralPaperBound, syncSingleLiteralCapBound]
  refine Finset.sum_le_sum fun g _ ↦ add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine Finset.sum_le_sum fun gTilde _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₁ _ ↦
    Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      (min_le_min_left _ (mul_le_mul_of_nonneg_left
        (rcuSingleStrictEmpty_le_prob W E₁ E₂ prior g gTilde x₁ y)
        (Real.rpow_nonneg zero_le_two _)))
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg

private lemma syncSingleLiteralPaperBound_le_strict [Fintype X₁] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (P₁ : RegionPartition (G₁ × G₂)) (prior : PMF (G₁ × G₂)) :
    syncSingleLiteralPaperBound W E₁ E₂ P₁ prior ≤
      syncSingleLiteralStrictBound W E₁ E₂ P₁ prior := by
  classical
  have hc : 1 / (P₁.op.card : ℝ) ≤ 1 := by
    rcases P₁.op.card.eq_zero_or_pos with h0 | hpos
    · simp [h0]
    · exact div_le_self zero_le_one (by exact_mod_cast hpos)
  rw [syncSingleLiteralPaperBound, syncSingleLiteralStrictBound]
  refine Finset.sum_le_sum fun g _ ↦ add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine Finset.sum_le_sum fun gTilde _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x₁ _ ↦
    Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (min_le_min_right _ hc)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg

end Thm2LiteralExpressions

/-- Universal counterexample refuting the `1 / |R₁|` union-bound cap in Theorem 2 (`\label{GEP1}`,
even with non-strict `≤` in RCU): on a `Unit`-output channel (`N = 1`, `G₁ = Fin 3`, `G₂ = Unit`),
`syncSingleLiteralCapBound = 7 / 15 < 3 / 5 ≤ syncAvgGEP1` for every codebook and decoder. -/
theorem syncSingleLiteralCapBound_counterexample :
    ∃ (W : DiscreteChannel (Unit × Unit) Unit)
      (E₁ : CodeEnsemble Unit (Fin 3) 1) (E₂ : CodeEnsemble Unit Unit 1)
      (P₁ : RegionPartition (Fin 3 × Unit)) (prior : PMF (Fin 3 × Unit)),
      syncSingleLiteralCapBound W E₁ E₂ P₁ prior = 7 / 15 ∧
        (7 : ℝ) / 15 < 3 / 5 ∧
        (∀ C : SyncCodebook E₁ E₂,
          ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁),
            3 / 5 ≤ syncAvgGEP1 W E₁ E₂ P₁ prior C dec) ∧
        (¬ ∃ C : SyncCodebook E₁ E₂,
          syncAvgGEP1 W E₁ E₂ P₁ prior C (subDecoder1Rule W E₁ E₂ P₁ prior C.1) ≤
            syncSingleLiteralCapBound W E₁ E₂ P₁ prior) := by
  classical
  let W : DiscreteChannel (Unit × Unit) Unit := fun _ ↦ PMF.pure ()
  let E₁ : CodeEnsemble Unit (Fin 3) 1 :=
    { inputDist := fun _ ↦ PMF.pure ()
      msgCount := fun g ↦ if g = 0 then 2 else 1
      rate := fun g ↦ if g = 0 then 1 else 0
      msgCount_pos := fun g ↦ by split_ifs <;> omega
      msgCount_le_two_rpow := fun g ↦ by split_ifs <;> simp }
  let E₂ : CodeEnsemble Unit Unit 1 :=
    { inputDist := fun _ ↦ PMF.pure ()
      msgCount := fun _ ↦ 1
      rate := fun _ ↦ 0
      msgCount_pos := fun _ ↦ by omega
      msgCount_le_two_rpow := fun _ ↦ by simp }
  let P₁ : RegionPartition (Fin 3 × Unit) :=
    { op := Finset.univ
      margin := ∅
      collision := ∅
      disjoint_op_margin := Finset.disjoint_empty_right _
      disjoint_op_collision := Finset.disjoint_empty_right _
      disjoint_margin_collision := Finset.disjoint_empty_left _
      mem_trichotomy := fun g ↦ Or.inl (Finset.mem_univ g) }
  let w : Fin 3 × Unit → ℝ := fun g ↦ if g.1 = 0 then 4 / 5 else 1 / 10
  have hw : ∀ g, 0 ≤ w g := fun g ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hsum : ∑ g : Fin 3 × Unit, w g = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique]
    rw [Fin.sum_univ_three]
    simp [w]; norm_num
  let prior : PMF (Fin 3 × Unit) := singleRealPrior w hw hsum
  have hlik : ∀ (g : Fin 3 × Unit) x₁ y, syncSingleLikelihood W E₁ E₂ prior g x₁ y =
      if g.1 = 0 then 2 / 5 else 1 / 10 := by
    intro g x₁ y
    rw [syncSingleLikelihood_def, single_toReal_pmf_eq_one_of_unique, toReal_singleRealPrior]
    rcases g with ⟨i, _⟩
    fin_cases i <;> simp [w, E₁]
    norm_num
  have hbound : syncSingleLiteralCapBound W E₁ E₂ P₁ prior = 7 / 15 := by
    rw [syncSingleLiteralCapBound]
    simp only [P₁, Finset.empty_union, Finset.filter_empty, Finset.sum_empty, mul_zero,
      add_zero]
    have hcard : ((Finset.univ : Finset (Fin 3 × Unit)).card : ℝ) = 3 := by simp
    simp_rw [hcard, rcuSingleProbEmpty_def, Fintype.sum_unique,
      single_toReal_pmf_eq_one_of_unique, one_mul, hlik]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_three]
    simp [prior, w, E₁]
    norm_num
  have hgap : (7 : ℝ) / 15 < 3 / 5 := by norm_num
  have hgep : ∀ C : SyncCodebook E₁ E₂,
      ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁),
        3 / 5 ≤ syncAvgGEP1 W E₁ E₂ P₁ prior C dec := by
    intro C dec
    rw [syncAvgGEP1_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique]
    rw [Fin.sum_univ_three]
    have hc : ∀ i : Fin 3,
        ((∑ w₁ : Fin (E₁.msgCount i),
            subDecoder1CondErr W E₁ E₂ P₁ C dec (i, default) w₁ default) /
          ((E₁.msgCount i : ℝ) * (E₂.msgCount (default : Unit) : ℝ))) *
            (prior (i, default)).toReal =
        ((∑ w₁ : Fin (E₁.msgCount i),
            if dec default ≠ .decoded ⟨i, w₁⟩ then (1 : ℝ) else 0) /
          (E₁.msgCount i : ℝ)) * w (i, default) := by
      intro i
      rw [toReal_singleRealPrior]
      have hi2 : E₂.msgCount (default : Unit) = 1 := rfl
      simp only [hi2, Nat.cast_one, mul_one]
      congr 2
      refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
      rw [subDecoder1CondErr_def, regionCondErr_of_mem_op P₁ (Finset.mem_univ _),
        Fintype.sum_unique, single_toReal_pmf_eq_one_of_unique]
    rw [hc 0, hc 1, hc 2]
    have h0m : E₁.msgCount 0 = 2 := rfl
    have h1m : E₁.msgCount 1 = 1 := rfl
    have h2m : E₁.msgCount 2 = 1 := rfl
    cases hd : dec default with
    | collision =>
      simp [w, h0m]
      norm_num
    | decoded est =>
      by_cases hk0 : est.1 = 0
      · have hw0 : (1 : ℝ) ≤ ∑ w₁ : Fin (E₁.msgCount 0),
            if DecoderDecision.decoded est ≠ .decoded ⟨0, w₁⟩ then (1 : ℝ) else 0 := by
          let w0 : Fin (E₁.msgCount 0) := ⟨0, by rw [h0m]; omega⟩
          let w1 : Fin (E₁.msgCount 0) := ⟨1, by rw [h0m]; omega⟩
          have h0_sum : (∑ w₁ : Fin (E₁.msgCount 0),
              if DecoderDecision.decoded est ≠ .decoded ⟨0, w₁⟩ then (1 : ℝ) else 0) =
              (if DecoderDecision.decoded est ≠ .decoded ⟨0, w0⟩ then (1 : ℝ) else 0) +
              (if DecoderDecision.decoded est ≠ .decoded ⟨0, w1⟩ then (1 : ℝ) else 0) := by
            let e : Fin 2 ≃ Fin (E₁.msgCount 0) := Equiv.cast (by rw [h0m])
            rw [← Equiv.sum_comp e, Fin.sum_univ_two]
            rfl
          rw [h0_sum]
          by_cases he0 : est = ⟨0, w0⟩
          · have hne1 : DecoderDecision.decoded est ≠ .decoded ⟨0, w1⟩ := by
              intro h
              have hm : est = ⟨0, w1⟩ := DecoderDecision.decoded.inj h
              rw [he0] at hm
              have hval := congrArg (fun m : MsgCode E₁ ↦ (m.2 : ℕ)) hm
              simp [w0, w1] at hval
            rw [ite_eq_left hne1]
            have h0_nn : 0 ≤ (if DecoderDecision.decoded est ≠ .decoded ⟨0, w0⟩
                then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            linarith
          · have hne0 : DecoderDecision.decoded est ≠ .decoded ⟨0, w0⟩ :=
              fun h ↦ he0 (DecoderDecision.decoded.inj h)
            rw [ite_eq_left hne0]
            have h1_nn : 0 ≤ (if DecoderDecision.decoded est ≠ .decoded ⟨0, w1⟩
                then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            linarith
        have hne1 : ∀ w₁ : Fin (E₁.msgCount 1),
            DecoderDecision.decoded est ≠ .decoded ⟨1, w₁⟩ := by
          intro w₁ h
          have h1 := congrArg Sigma.fst (DecoderDecision.decoded.inj h)
          change est.1 = 1 at h1
          rw [hk0] at h1
          simp at h1
        have hne2 : ∀ w₁ : Fin (E₁.msgCount 2),
            DecoderDecision.decoded est ≠ .decoded ⟨2, w₁⟩ := by
          intro w₁ h
          have h1 := congrArg Sigma.fst (DecoderDecision.decoded.inj h)
          change est.1 = 2 at h1
          rw [hk0] at h1
          simp at h1
        have h1_val : (∑ w₁ : Fin (E₁.msgCount 1),
            if DecoderDecision.decoded est ≠ .decoded ⟨1, w₁⟩ then (1 : ℝ) else 0) = 1 := by
          simp [hne1, h1m]
        have h2_val : (∑ w₁ : Fin (E₁.msgCount 2),
            if DecoderDecision.decoded est ≠ .decoded ⟨2, w₁⟩ then (1 : ℝ) else 0) = 1 := by
          simp [hne2, h2m]
        rw [h1_val, h2_val]
        simp only [w, Fin.isValue, ↓reduceIte, Fin.reduceEq, h0m, h1m, h2m, Nat.cast_ofNat,
          Nat.cast_one, div_one]
        linarith
      · have hne0 : ∀ w₁ : Fin (E₁.msgCount 0),
            DecoderDecision.decoded est ≠ .decoded ⟨0, w₁⟩ := by
          intro w₁ h
          apply hk0
          exact congrArg Sigma.fst (DecoderDecision.decoded.inj h)
        have h0_val : (∑ w₁ : Fin (E₁.msgCount 0),
            if DecoderDecision.decoded est ≠ .decoded ⟨0, w₁⟩ then (1 : ℝ) else 0) = 2 := by
          simp [hne0, h0m]
        have h1_nn : 0 ≤ (∑ w₁ : Fin (E₁.msgCount 1),
            if DecoderDecision.decoded est ≠ .decoded ⟨1, w₁⟩ then (1 : ℝ) else 0) /
              (E₁.msgCount 1 : ℝ) * w (1, ()) :=
          mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            (Nat.cast_nonneg _)) (hw _)
        have h2_nn : 0 ≤ (∑ w₁ : Fin (E₁.msgCount 2),
            if DecoderDecision.decoded est ≠ .decoded ⟨2, w₁⟩ then (1 : ℝ) else 0) /
              (E₁.msgCount 2 : ℝ) * w (2, ()) :=
          mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            (Nat.cast_nonneg _)) (hw _)
        rw [h0_val]
        simp only [w, Fin.isValue, ↓reduceIte, h0m, Nat.cast_ofNat] at *
        linarith
  refine ⟨W, E₁, E₂, P₁, prior, hbound, hgap, hgep, ?_⟩
  rintro ⟨C, hC⟩
  have h1 := hgep C (subDecoder1Rule W E₁ E₂ P₁ prior C.1)
  linarith

/-- Universal counterexample refuting strict `>` in Theorem 2's RCU tail probability (even with cap
`1`): `syncSingleLiteralStrictBound = 0 < 1 / 2 ≤ syncAvgGEP1` for every codebook and decoder. -/
theorem syncSingleLiteralStrictBound_counterexample :
    ∃ (W : DiscreteChannel (Unit × Unit) Unit)
      (E₁ : CodeEnsemble Unit (Fin 2) 1) (E₂ : CodeEnsemble Unit Unit 1)
      (P₁ : RegionPartition (Fin 2 × Unit)) (prior : PMF (Fin 2 × Unit)),
      syncSingleLiteralStrictBound W E₁ E₂ P₁ prior = 0 ∧
        (∀ C : SyncCodebook E₁ E₂,
          ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁),
            1 / 2 ≤ syncAvgGEP1 W E₁ E₂ P₁ prior C dec) ∧
        (¬ ∃ C : SyncCodebook E₁ E₂,
          syncAvgGEP1 W E₁ E₂ P₁ prior C (subDecoder1Rule W E₁ E₂ P₁ prior C.1) ≤
            syncSingleLiteralStrictBound W E₁ E₂ P₁ prior) := by
  classical
  let W : DiscreteChannel (Unit × Unit) Unit := fun _ ↦ PMF.pure ()
  let E₁ : CodeEnsemble Unit (Fin 2) 1 :=
    { inputDist := fun _ ↦ PMF.pure ()
      msgCount := fun _ ↦ 1
      rate := fun _ ↦ 0
      msgCount_pos := fun _ ↦ by omega
      msgCount_le_two_rpow := fun _ ↦ by simp }
  let E₂ : CodeEnsemble Unit Unit 1 :=
    { inputDist := fun _ ↦ PMF.pure ()
      msgCount := fun _ ↦ 1
      rate := fun _ ↦ 0
      msgCount_pos := fun _ ↦ by omega
      msgCount_le_two_rpow := fun _ ↦ by simp }
  let P₁ : RegionPartition (Fin 2 × Unit) :=
    { op := Finset.univ
      margin := ∅
      collision := ∅
      disjoint_op_margin := Finset.disjoint_empty_right _
      disjoint_op_collision := Finset.disjoint_empty_right _
      disjoint_margin_collision := Finset.disjoint_empty_left _
      mem_trichotomy := fun g ↦ Or.inl (Finset.mem_univ g) }
  let prior : PMF (Fin 2 × Unit) := PMF.uniformFintype (Fin 2 × Unit)
  have hprior : ∀ g : Fin 2 × Unit, (prior g).toReal = 1 / 2 := fun g ↦ by
    simp [prior]
  have hlik : ∀ g x₁ y, syncSingleLikelihood W E₁ E₂ prior g x₁ y = 1 / 2 := by
    intro g x₁ y
    rw [syncSingleLikelihood_def, single_toReal_pmf_eq_one_of_unique, hprior]
    simp [E₁]
  have hzero : syncSingleLiteralStrictBound W E₁ E₂ P₁ prior = 0 := by
    rw [syncSingleLiteralStrictBound]
    simp only [P₁, Finset.empty_union, Finset.filter_empty, Finset.sum_empty, mul_zero,
      add_zero]
    simp [rcuSingleStrictEmpty, hlik]
  have hgep : ∀ C : SyncCodebook E₁ E₂,
      ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁),
        1 / 2 ≤ syncAvgGEP1 W E₁ E₂ P₁ prior C dec := by
    intro C dec
    rw [syncAvgGEP1_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_unique]
    rw [Fin.sum_univ_two]
    have hc : ∀ i : Fin 2,
        ((subDecoder1CondErr W E₁ E₂ P₁ C dec (i, default) default default) /
          ((E₁.msgCount i : ℝ) * (E₂.msgCount (default : Unit) : ℝ))) *
            (prior (i, default)).toReal =
        (if dec default ≠ .decoded ⟨i, default⟩ then (1 : ℝ) / 2 else 0) := by
      intro i
      have hi1 : E₁.msgCount i = 1 := rfl
      have hi2 : E₂.msgCount (default : Unit) = 1 := rfl
      simp only [hi1, hi2, Nat.cast_one, mul_one, div_one, hprior]
      rw [subDecoder1CondErr_def, regionCondErr_of_mem_op P₁ (Finset.mem_univ _),
        Fintype.sum_unique, single_toReal_pmf_eq_one_of_unique]
      have h0d : (default : Fin (E₁.msgCount i)) = 0 := Subsingleton.elim _ _
      have hud : (default : Fin 1 → Unit) = fun _ ↦ () := Subsingleton.elim _ _
      simp [h0d, hud]
    rw [hc 0, hc 1]
    cases hd : dec default with
    | collision => simp
    | decoded est =>
      by_cases h0 : est = ⟨0, default⟩
      · have hne : DecoderDecision.decoded est ≠ .decoded ⟨1, default⟩ := by
          intro h
          rw [h0] at h
          have h1 := congrArg Sigma.fst (DecoderDecision.decoded.inj h)
          simp at h1
        rw [ite_eq_right (not_not.mpr (congrArg DecoderDecision.decoded h0)), ite_eq_left hne]
        norm_num
      · have hne0 : DecoderDecision.decoded est ≠ .decoded ⟨0, default⟩ :=
          fun h ↦ h0 (DecoderDecision.decoded.inj h)
        rw [ite_eq_left hne0]
        have h1_nn : 0 ≤ (if DecoderDecision.decoded est ≠ .decoded ⟨1, default⟩
            then (1 : ℝ) / 2 else 0) := by
          split_ifs <;> norm_num
        linarith
  refine ⟨W, E₁, E₂, P₁, prior, hzero, hgep, ?_⟩
  rintro ⟨C, hC⟩
  have h1 := hgep C (subDecoder1Rule W E₁ E₂ P₁ prior C.1)
  linarith

/-- Universal counterexample refuting the full literal Theorem 2 formula
`syncSingleLiteralPaperBound` (lines 173–192 of `ISIT2026_Arxiv_Version.tex`). -/
theorem syncSingleLiteralPaperBound_counterexample :
    (∃ (W : DiscreteChannel (Unit × Unit) Unit)
        (E₁ : CodeEnsemble Unit (Fin 3) 1) (E₂ : CodeEnsemble Unit Unit 1)
        (P₁ : RegionPartition (Fin 3 × Unit)) (prior : PMF (Fin 3 × Unit)),
        syncSingleLiteralPaperBound W E₁ E₂ P₁ prior ≤ 7 / 15 ∧
          ∀ C : SyncCodebook E₁ E₂,
            ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁),
              3 / 5 ≤ syncAvgGEP1 W E₁ E₂ P₁ prior C dec) ∧
    (∃ (W : DiscreteChannel (Unit × Unit) Unit)
        (E₁ : CodeEnsemble Unit (Fin 2) 1) (E₂ : CodeEnsemble Unit Unit 1)
        (P₁ : RegionPartition (Fin 2 × Unit)) (prior : PMF (Fin 2 × Unit)),
        syncSingleLiteralPaperBound W E₁ E₂ P₁ prior ≤ 0 ∧
          ∀ C : SyncCodebook E₁ E₂,
            ∀ dec : (Fin 1 → Unit) → DecoderDecision (MsgCode E₁),
              1 / 2 ≤ syncAvgGEP1 W E₁ E₂ P₁ prior C dec) := by
  constructor
  · obtain ⟨W, E₁, E₂, P₁, prior, hcap, _, hgep, _⟩ :=
      syncSingleLiteralCapBound_counterexample
    exact ⟨W, E₁, E₂, P₁, prior,
      le_trans (syncSingleLiteralPaperBound_le_cap W E₁ E₂ P₁ prior) hcap.le, hgep⟩
  · obtain ⟨W, E₁, E₂, P₁, prior, hzero, hgep, _⟩ :=
      syncSingleLiteralStrictBound_counterexample
    exact ⟨W, E₁, E₂, P₁, prior,
      le_trans (syncSingleLiteralPaperBound_le_strict W E₁ E₂ P₁ prior) hzero.le, hgep⟩

end Papers.arxiv_2511_17718
