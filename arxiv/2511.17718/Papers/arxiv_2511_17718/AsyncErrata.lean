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

public import Papers.arxiv_2511_17718.AsyncBound

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# `README.md#formalization-notes` Counterexamples for Theorem 4

Formalizes the literal Theorem 4 (`\label{Theorem1UserDecodingD}`, lines 266–292 of
`ISIT2026_Arxiv_Version.tex`, `arXiv:2511.17718v2`) bound variants
and exhibits genuine-carrier universal counterexamples (holding over all asynchronous
multi-codebooks `C` and all decoder rules `dec`) refuting both literal discrepancies:

1. `asyncLiteralCapBound_counterexample`: replacing union-bound cap `1` with `1 / |R_{D_{g_S}}|`
   (even with repaired non-strict `≤` in the RCU tail probability) yields
   `7 / 15 < 3 / 5 ≤ asyncAvgGEP_D`.
2. `asyncLiteralStrictBound_counterexample`: using strict `<` (`ℓ_{g_U} < ℓ_{g̃_U}`) instead of
   non-strict `≤` in the RCU tail probability (even with cap `1`) yields
   `0 < 1 / 2 ≤ asyncAvgGEP_D`.
3. `asyncLiteralPaperBound_counterexample`: refutes the full literal Theorem 4 RHS on both
   mechanisms.

## Main declarations

- `Papers.arxiv_2511_17718.rcuAsyncStrictProb`,
  `Papers.arxiv_2511_17718.asyncLiteralCapBound`,
  `Papers.arxiv_2511_17718.asyncLiteralStrictBound`,
  `Papers.arxiv_2511_17718.asyncLiteralPaperBound`.
- `Papers.arxiv_2511_17718.asyncLiteralCapBound_counterexample`,
  `Papers.arxiv_2511_17718.asyncLiteralStrictBound_counterexample`,
  `Papers.arxiv_2511_17718.asyncLiteralPaperBound_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

universe u v w

section Helpers

private def asyncRealPrior {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hsum, ENNReal.ofReal_one])

@[simp] private theorem toReal_asyncRealPrior {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) (a : α) :
    (asyncRealPrior w hw hsum a).toReal = w a := by
  rw [asyncRealPrior, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw a)]

private theorem async_toReal_pmf_eq_one_of_unique {α : Type*} [Unique α]
    (μ : PMF α) (x : α) : (μ x).toReal = 1 := by
  let _ : Fintype α := Fintype.ofFinite α
  have h := PMF.sum_toReal_eq_one μ
  rw [Fintype.sum_unique] at h
  simpa [Subsingleton.elim x default] using h

private lemma async_inv_card_le_one {α : Type*} (s : Finset α) :
    1 / (s.card : ℝ) ≤ 1 := by
  rcases s.card.eq_zero_or_pos with h0 | hpos
  · simp [h0]
  · exact div_le_self zero_le_one (by exact_mod_cast hpos)

@[instance_reducible] private def uniqueAsyncAlphUnit (u : AsyncIdx 1) :
    Unique (asyncAlph Unit Unit u) where
  default := match u with | .inl _ => () | .inr _ => ()
  uniq a := match u, a with | .inl _, () => rfl | .inr _, () => rfl

private def codeVecFinEquiv (n : ℕ) : Fin n ≃ AsyncCodeVec (Fin n) Unit 1 where
  toFun k u := match u with | .inl _ => k | .inr _ => ()
  invFun g := g (.inl 0)
  left_inv _ := rfl
  right_inv g := by
    funext u
    rcases u with j | j
    · fin_cases j; rfl
    · cases (g (.inr j) : Unit); rfl

@[simp] private lemma codeVecFinEquiv_apply_inl (n : ℕ) (i : Fin n) (j : Fin 1) :
    codeVecFinEquiv n i (.inl j) = i := rfl

@[simp] private lemma codeVecFinEquiv_apply_inr (n : ℕ) (i : Fin n) (j : Fin 1) :
    codeVecFinEquiv n i (.inr j) = () := rfl

private def asyncHeadCode {G₁ G₂ : Type v} (gU : AsyncCodeVec G₁ G₂ 1) : G₁ := gU (.inl 0)

@[simp] private lemma asyncHeadCode_codeVecFinEquiv (n : ℕ) (i : Fin n) :
    asyncHeadCode (codeVecFinEquiv n i) = i := rfl

private def asyncSingletonPair {X₁ X₂ : Type u} {G₁ G₂ : Type v} {N : ℕ}
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (m : MsgCode E₁) : AsyncSubsetPair E₁ E₂ ({.inl 0} : Finset (AsyncIdx 1)) :=
  fun u ↦ match h : u.1, u.2 with
    | .inl _, _ => m
    | .inr _, hu => False.elim (by simp at hu)

end Helpers

section Thm4LiteralExpressions

variable {X₁ X₂ : Type u} {G₁ G₂ : Type v} {Y : Type w} {N L : ℕ}

/-- Strict `<` asynchronous RCU tail probability (`ℓ_{g_U} < ℓ_{g̃_U}`, lines 274–275 of
`ISIT2026_Arxiv_Version.tex`). -/
def rcuAsyncStrictProb [Fintype X₁] [Fintype X₂] (W : DiscreteChannel (X₁ × X₂) Y)
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (idle₁ : X₁) (idle₂ : X₂)
    (T₂ : ℕ) {D : Finset (AsyncIdx L)} (S : Finset (AsyncIdx L)) (hSD : S ⊆ D)
    (prior : PMF (AsyncCodeVec G₁ G₂ L)) (gU gTildeU : AsyncCodeVec G₁ G₂ L)
    (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y) : ℝ := by
  classical
  exact ∑ xDS : ∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1,
    if asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gU xD y <
        asyncLikelihood W E₁ E₂ idle₁ idle₂ T₂ D prior gTildeU
          (combineSubsetSplit hSD (fun u : S ↦ xD ⟨u.1, hSD u.2⟩) xDS) y
    then (PMF.pi (fun u : (D \ S : Finset (AsyncIdx L)) ↦
      (asyncEns E₁ E₂ u.1).wordPMF (gTildeU u.1)) xDS).toReal
    else 0

/-- Theorem 4 bound with the literal `1 / |R_{D_{g_S}}|` union-bound cap (with non-strict `≤` in
RCU). -/
def asyncLiteralCapBound [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L)) (prior : PMF (AsyncCodeVec G₁ G₂ L)) : ℝ := by
  classical
  exact ∑ gU ∈ P_D.op,
    ((∑ S ∈ D.ssubsets.attach,
        ((∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            (prior gU).toReal *
              ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
                (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
                  (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
                  min (1 / ((P_D.op.filter
                      (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u)).card : ℝ))
                    ((2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
                      rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S.1
                        (Finset.mem_ssubsets.mp S.2).1 prior gU gTildeU xD y)) +
        2 * ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
              (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
              prior gU gTildeU)) +
    2 * ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
      asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU)

/-- Theorem 4 bound with strict `<` in the RCU tail probability (even with cap `1`). -/
def asyncLiteralStrictBound [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L)) (prior : PMF (AsyncCodeVec G₁ G₂ L)) : ℝ := by
  classical
  exact ∑ gU ∈ P_D.op,
    ((∑ S ∈ D.ssubsets.attach,
        ((∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            (prior gU).toReal *
              ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
                (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
                  (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
                  min 1 ((2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1,
                      (asyncEns E₁ E₂ u).rate (gTildeU u)) *
                    rcuAsyncStrictProb W E₁ E₂ idle₁ idle₂ T₂ S.1
                      (Finset.mem_ssubsets.mp S.2).1 prior gU gTildeU xD y)) +
        2 * ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
              (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
              prior gU gTildeU)) +
    2 * ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
      asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU)

/-- Full literal RHS of Theorem 4 (`\label{Theorem1UserDecodingD}`, lines 266–292 of
`ISIT2026_Arxiv_Version.tex`): both `1 / |R_{D_{g_S}}|` cap and strict `<` RCU tail probability. -/
def asyncLiteralPaperBound [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L)) (prior : PMF (AsyncCodeVec G₁ G₂ L)) : ℝ := by
  classical
  exact ∑ gU ∈ P_D.op,
    ((∑ S ∈ D.ssubsets.attach,
        ((∑ gTildeU ∈ P_D.op.filter (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            (prior gU).toReal *
              ∑ xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1, ∑ y : Fin (N * L + T₂) → Y,
                (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
                  (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal *
                  min (1 / ((P_D.op.filter
                      (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u)).card : ℝ))
                    ((2 : ℝ) ^ ((N : ℝ) * ∑ u ∈ D \ S.1, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
                      rcuAsyncStrictProb W E₁ E₂ idle₁ idle₂ T₂ S.1
                        (Finset.mem_ssubsets.mp S.2).1 prior gU gTildeU xD y)) +
        2 * ∑ gTildeU ∈ (P_D.margin ∪ P_D.collision).filter
              (fun gTildeU ↦ ∀ u ∈ S.1, gTildeU u = gU u),
            asyncMissCollBoundSub W E₁ E₂ idle₁ idle₂ T₂ S.1 (Finset.mem_ssubsets.mp S.2).1
              prior gU gTildeU)) +
    2 * ∑ gTildeU ∈ P_D.collision.filter (fun gTildeU ↦ ∀ u ∈ D, gTildeU u = gU u),
      asyncMissCollBoundFull W E₁ E₂ idle₁ idle₂ T₂ D prior gU gTildeU)

private lemma rcuAsyncStrictProb_le_prob [Fintype X₁] [Fintype X₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) {D : Finset (AsyncIdx L)}
    (S : Finset (AsyncIdx L)) (hSD : S ⊆ D) (prior : PMF (AsyncCodeVec G₁ G₂ L))
    (gU gTildeU : AsyncCodeVec G₁ G₂ L) (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1)
    (y : Fin (N * L + T₂) → Y) :
    rcuAsyncStrictProb W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU xD y ≤
      rcuAsyncProb W E₁ E₂ idle₁ idle₂ T₂ S hSD prior gU gTildeU xD y := by
  classical
  rw [rcuAsyncStrictProb, rcuAsyncProb_def]
  refine Finset.sum_le_sum fun xDS _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact False.elim (h2 (le_of_lt h1))
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private lemma asyncLiteralPaperBound_le_cap [Fintype X₁] [Fintype X₂]
    [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L)) (prior : PMF (AsyncCodeVec G₁ G₂ L)) :
    asyncLiteralPaperBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior ≤
      asyncLiteralCapBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior := by
  classical
  rw [asyncLiteralPaperBound, asyncLiteralCapBound]
  refine Finset.sum_le_sum fun gU _ ↦ add_le_add (Finset.sum_le_sum fun S _ ↦
    add_le_add ?_ le_rfl) le_rfl
  refine Finset.sum_le_sum fun gTildeU _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xD _ ↦
    Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      (min_le_min_left _ (mul_le_mul_of_nonneg_left
        (rcuAsyncStrictProb_le_prob W E₁ E₂ idle₁ idle₂ T₂ S.1
          (Finset.mem_ssubsets.mp S.2).1 prior gU gTildeU xD y)
        (Real.rpow_nonneg zero_le_two _)))
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg

private lemma asyncLiteralPaperBound_le_strict [Fintype X₁] [Fintype X₂]
    [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
    (E₂ : CodeEnsemble X₂ G₂ N) (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L))
    (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L)) (prior : PMF (AsyncCodeVec G₁ G₂ L)) :
    asyncLiteralPaperBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior ≤
      asyncLiteralStrictBound W E₁ E₂ idle₁ idle₂ T₂ D P_D prior := by
  classical
  rw [asyncLiteralPaperBound, asyncLiteralStrictBound]
  refine Finset.sum_le_sum fun gU _ ↦ add_le_add (Finset.sum_le_sum fun S _ ↦
    add_le_add ?_ le_rfl) le_rfl
  refine Finset.sum_le_sum fun gTildeU _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xD _ ↦
    Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      (min_le_min_right _ (async_inv_card_le_one _))
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg

end Thm4LiteralExpressions

/-- Universal counterexample refuting the `1 / |R_{D_{g_S}}|` union-bound cap in Theorem 4
(`\label{Theorem1UserDecodingD}`, even with non-strict `≤` in RCU): on a `Unit`-output staggered
frame model (`L = 1`, `T₂ = 0`, `N = 1`, `D = {.inl 0}`, `G₁ = Fin 3`, `G₂ = Unit`),
`asyncLiteralCapBound = 7 / 15 < 3 / 5 ≤ asyncAvgGEP_D` for every codebook and decoder. -/
theorem asyncLiteralCapBound_counterexample :
    ∃ (W : DiscreteChannel (Unit × Unit) Unit)
      (E₁ : CodeEnsemble Unit (Fin 3) 1) (E₂ : CodeEnsemble Unit Unit 1)
      (D : Finset (AsyncIdx 1)) (P_D : RegionPartition (AsyncCodeVec (Fin 3) Unit 1))
      (prior : PMF (AsyncCodeVec (Fin 3) Unit 1)),
      asyncLiteralCapBound W E₁ E₂ () () 0 D P_D prior = 7 / 15 ∧
        (7 : ℝ) / 15 < 3 / 5 ∧
        (∀ C : AsyncCodebook E₁ E₂ 1,
          ∀ dec : (Fin (1 * 1 + 0) → Unit) → DecoderDecision (AsyncSubsetPair E₁ E₂ D),
            3 / 5 ≤ asyncAvgGEP_D W E₁ E₂ () () 0 D P_D prior C dec) ∧
        (¬ ∃ C : AsyncCodebook E₁ E₂ 1,
          asyncAvgGEP_D W E₁ E₂ () () 0 D P_D prior C
              (subDecoderDRule W E₁ E₂ () () 0 D P_D prior C) ≤
            asyncLiteralCapBound W E₁ E₂ () () 0 D P_D prior) := by
  classical
  let _ : ∀ u : AsyncIdx 1, Unique (asyncAlph Unit Unit u) := uniqueAsyncAlphUnit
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
  let D : Finset (AsyncIdx 1) := {.inl 0}
  let P_D : RegionPartition (AsyncCodeVec (Fin 3) Unit 1) :=
    { op := Finset.univ
      margin := ∅
      collision := ∅
      disjoint_op_margin := Finset.disjoint_empty_right _
      disjoint_op_collision := Finset.disjoint_empty_right _
      disjoint_margin_collision := Finset.disjoint_empty_left _
      mem_trichotomy := fun gU ↦ Or.inl (Finset.mem_univ gU) }
  let w : AsyncCodeVec (Fin 3) Unit 1 → ℝ := fun gU ↦
    if asyncHeadCode gU = 0 then 4 / 5 else 1 / 10
  have hw : ∀ gU, 0 ≤ w gU := fun gU ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hsum : ∑ gU : AsyncCodeVec (Fin 3) Unit 1, w gU = 1 := by
    rw [← Equiv.sum_comp (codeVecFinEquiv 3), Fin.sum_univ_three]
    simp only [w, asyncHeadCode_codeVecFinEquiv, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
  let prior : PMF (AsyncCodeVec (Fin 3) Unit 1) := asyncRealPrior w hw hsum
  have hssub : D.ssubsets = {∅} := by
    ext S; simp [Finset.mem_ssubsets, D, Finset.ssubset_singleton_iff]
  have hattach : (D.ssubsets.attach : Finset {S // S ∈ D.ssubsets}) =
      {⟨∅, hssub ▸ Finset.mem_singleton_self ∅⟩} := by
    ext ⟨S, hS⟩
    have hS' : S = ∅ := by simpa [hssub] using hS
    simp [hS']
  have hlik : ∀ gU xD y, asyncLikelihood W E₁ E₂ () () 0 D prior gU xD y =
      if asyncHeadCode gU = 0 then 2 / 5 else 1 / 10 := by
    intro gU xD y
    rw [asyncLikelihood_def, async_toReal_pmf_eq_one_of_unique, toReal_asyncRealPrior, one_mul]
    simp only [D, Finset.sum_singleton, asyncEns_inl, w, Nat.cast_one, one_mul]
    change (if asyncHeadCode gU = 0 then (4 : ℝ) / 5 else 1 / 10) *
        (2 : ℝ) ^ (-E₁.rate (asyncHeadCode gU)) =
      if asyncHeadCode gU = 0 then 2 / 5 else 1 / 10
    by_cases h0 : asyncHeadCode gU = 0
    · simp only [h0, ↓reduceIte, E₁]; norm_num
    · simp only [h0, ↓reduceIte, E₁, neg_zero, Real.rpow_zero, mul_one]
  have hbound : asyncLiteralCapBound W E₁ E₂ () () 0 D P_D prior = 7 / 15 := by
    rw [asyncLiteralCapBound]
    have hcard : ((Finset.univ : Finset (AsyncCodeVec (Fin 3) Unit 1)).card : ℝ) = 3 := by
      rw [Finset.card_univ, Fintype.card_congr (codeVecFinEquiv 3).symm, Fintype.card_fin]
      simp
    simp only [P_D, Finset.empty_union, Finset.filter_empty, Finset.sum_empty, mul_zero,
      add_zero, hattach, Finset.sum_singleton, Nat.cast_one, one_mul]
    have hrate : ∀ gU : AsyncCodeVec (Fin 3) Unit 1,
        (asyncEns E₁ E₂ (.inl 0)).rate (gU (.inl 0)) = E₁.rate (asyncHeadCode gU) := fun _ ↦ rfl
    have hprior : ∀ gU : AsyncCodeVec (Fin 3) Unit 1, (prior gU).toReal = w gU :=
      fun gU ↦ toReal_asyncRealPrior w hw hsum gU
    have hrew : ∀ gU : AsyncCodeVec (Fin 3) Unit 1,
        (∑ gTildeU ∈ (Finset.univ : Finset (AsyncCodeVec (Fin 3) Unit 1)).filter
            (fun gTildeU ↦ ∀ u ∈ (∅ : Finset (AsyncIdx 1)), gTildeU u = gU u),
          (prior gU).toReal * ∑ xD : ∀ u : D, AsyncWord Unit Unit 1 1 u.1,
            ∑ y : Fin (1 * 1 + 0) → Unit,
              (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
                (asyncSubsetOutPMF W E₁ E₂ () () 0 D gU xD y).toReal *
                min (1 / (((Finset.univ : Finset (AsyncCodeVec (Fin 3) Unit 1)).filter
                    (fun gTildeU ↦ ∀ u ∈ (∅ : Finset (AsyncIdx 1)), gTildeU u = gU u)).card : ℝ))
                  ((2 : ℝ) ^ (∑ u ∈ D \ ∅, (asyncEns E₁ E₂ u).rate (gTildeU u)) *
                    rcuAsyncProb W E₁ E₂ () () 0 ∅ (Finset.empty_subset _) prior gU gTildeU xD y)) =
        ∑ gTildeU : AsyncCodeVec (Fin 3) Unit 1, w gU *
          min (1 / 3) ((2 : ℝ) ^ E₁.rate (asyncHeadCode gTildeU) *
            if (if asyncHeadCode gU = 0 then (2 : ℝ) / 5 else 1 / 10) ≤
                (if asyncHeadCode gTildeU = 0 then (2 : ℝ) / 5 else 1 / 10)
            then 1 else 0) := by
      intro gU
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true, hcard,
        Finset.sdiff_empty, one_mul, Fintype.sum_unique, async_toReal_pmf_eq_one_of_unique,
        rcuAsyncProb_def]
      simp_rw [hprior, hlik]
      simp only [D, Finset.sum_singleton]
      simp_rw [hrate]
    have hsum1 : (∑ gU : AsyncCodeVec (Fin 3) Unit 1,
        ∑ gTildeU : AsyncCodeVec (Fin 3) Unit 1, w gU *
          min (1 / 3) ((2 : ℝ) ^ E₁.rate (asyncHeadCode gTildeU) *
            if (if asyncHeadCode gU = 0 then (2 : ℝ) / 5 else 1 / 10) ≤
                (if asyncHeadCode gTildeU = 0 then (2 : ℝ) / 5 else 1 / 10)
            then 1 else 0)) = 7 / 15 := by
      rw [← Equiv.sum_comp (codeVecFinEquiv 3)]
      simp_rw [← Equiv.sum_comp (codeVecFinEquiv 3)]
      simp only [Fin.sum_univ_three, w, asyncHeadCode_codeVecFinEquiv, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, E₁]
      norm_num
    rw [Finset.sum_congr rfl fun gU _ ↦ hrew gU]
    exact hsum1
  have hgap : (7 : ℝ) / 15 < 3 / 5 := by norm_num
  have hgep : ∀ C : AsyncCodebook E₁ E₂ 1,
      ∀ dec : (Fin (1 * 1 + 0) → Unit) → DecoderDecision (AsyncSubsetPair E₁ E₂ D),
        3 / 5 ≤ asyncAvgGEP_D W E₁ E₂ () () 0 D P_D prior C dec := by
    intro C dec
    rw [asyncAvgGEP_D_def, ← Equiv.sum_comp (codeVecFinEquiv 3)]
    have hc : ∀ i : Fin 3,
        ((∑ wU : ∀ u : AsyncIdx 1, Fin ((asyncEns E₁ E₂ u).msgCount (codeVecFinEquiv 3 i u)),
            subDecoderDCondErr W E₁ E₂ () () 0 D P_D C dec (codeVecFinEquiv 3 i) wU) /
          ∏ u : AsyncIdx 1, ((asyncEns E₁ E₂ u).msgCount (codeVecFinEquiv 3 i u) : ℝ)) *
          (prior (codeVecFinEquiv 3 i)).toReal =
        ((∑ w₀ : Fin (E₁.msgCount i),
            if dec default ≠ .decoded (asyncSingletonPair E₁ E₂ ⟨i, w₀⟩)
            then (1 : ℝ) else 0) /
          (E₁.msgCount i : ℝ)) * w (codeVecFinEquiv 3 i) := by
      intro i
      rw [toReal_asyncRealPrior]
      have hprod : (∏ u : AsyncIdx 1, ((asyncEns E₁ E₂ u).msgCount
          (codeVecFinEquiv 3 i u) : ℝ)) = (E₁.msgCount i : ℝ) := by
        rw [Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_one]
        simp [asyncEns_inl, asyncEns_inr, E₂]
      rw [hprod]
      let eW : (Fin (E₁.msgCount i)) ≃
          (∀ u : AsyncIdx 1, Fin ((asyncEns E₁ E₂ u).msgCount (codeVecFinEquiv 3 i u))) :=
        { toFun := fun w₀ u ↦ match u with
            | .inl j => Fin.cast (by fin_cases j; rfl) w₀
            | .inr j => Fin.cast (by fin_cases j; rfl) (⟨0, by simp [E₂]⟩ : Fin (E₂.msgCount ()))
          invFun := fun wU ↦ Fin.cast rfl (wU (.inl 0))
          left_inv := fun _ ↦ rfl
          right_inv := fun wU ↦ by
            funext u
            rcases u with j | j
            · fin_cases j; rfl
            · fin_cases j
              exact Fin.ext (Nat.lt_one_iff.mp (wU (.inr 0)).isLt).symm }
      rw [← Equiv.sum_comp eW]
      congr 2
      refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
      rw [subDecoderDCondErr_def, regionCondErr_of_mem_op P_D (Finset.mem_univ _),
        Fintype.sum_unique, async_toReal_pmf_eq_one_of_unique]
      have hpair : asyncRestrictPair D (codeVecFinEquiv 3 i) (eW w₀) =
          asyncSingletonPair E₁ E₂ ⟨i, w₀⟩ := by
        funext ⟨u, hu⟩
        have hu0 : u = .inl 0 := Finset.mem_singleton.mp hu
        subst hu0
        rw [asyncRestrictPair_apply]
        rfl
      rw [hpair]
    rw [Fin.sum_univ_three, hc 0, hc 1, hc 2]
    have h0m : E₁.msgCount 0 = 2 := rfl
    have h1m : E₁.msgCount 1 = 1 := rfl
    have h2m : E₁.msgCount 2 = 1 := rfl
    cases hd : dec default with
    | collision =>
      simp only [w, asyncHeadCode_codeVecFinEquiv, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        ne_eq, reduceCtorEq, not_false_eq_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, h0m, Nat.cast_ofNat, div_self,
        OfNat.ofNat_ne_zero, one_mul, h1m, h2m, Nat.cast_one, div_one]
      norm_num
    | decoded est =>
      let u0 : AsyncIdx 1 := .inl 0
      let m0 : MsgCode E₁ := est ⟨u0, Finset.mem_singleton_self u0⟩
      by_cases hk0 : m0.1 = 0
      · have hw0 : (1 : ℝ) ≤ ∑ w₀ : Fin (E₁.msgCount 0),
            if DecoderDecision.decoded est ≠ .decoded (asyncSingletonPair E₁ E₂ ⟨0, w₀⟩)
            then (1 : ℝ) else 0 := by
          let w0 : Fin (E₁.msgCount 0) := ⟨0, by rw [h0m]; omega⟩
          let w1 : Fin (E₁.msgCount 0) := ⟨1, by rw [h0m]; omega⟩
          have h0_sum : (∑ w₀ : Fin (E₁.msgCount 0),
              if DecoderDecision.decoded est ≠ .decoded (asyncSingletonPair E₁ E₂ ⟨0, w₀⟩)
              then (1 : ℝ) else 0) =
              (if DecoderDecision.decoded est ≠
                  .decoded (asyncSingletonPair E₁ E₂ ⟨0, w0⟩)
                then (1 : ℝ) else 0) +
              (if DecoderDecision.decoded est ≠
                  .decoded (asyncSingletonPair E₁ E₂ ⟨0, w1⟩)
                then (1 : ℝ) else 0) := by
            let e : Fin 2 ≃ Fin (E₁.msgCount 0) := Equiv.cast (by rw [h0m])
            rw [← Equiv.sum_comp e, Fin.sum_univ_two]
            rfl
          rw [h0_sum]
          by_cases he0 : est = asyncSingletonPair E₁ E₂ ⟨0, w0⟩
          · have hne1 : DecoderDecision.decoded est ≠
                .decoded (asyncSingletonPair E₁ E₂ ⟨0, w1⟩) := by
              intro h
              have hm : est = asyncSingletonPair E₁ E₂ ⟨0, w1⟩ := DecoderDecision.decoded.inj h
              rw [he0] at hm
              have hval := congrArg
                (fun f : AsyncSubsetPair E₁ E₂ D ↦ (f ⟨u0, Finset.mem_singleton_self u0⟩).2.val)
                hm
              simp [asyncSingletonPair, u0, w0, w1] at hval
            rw [ite_eq_left hne1]
            have h0_nn : 0 ≤ (if DecoderDecision.decoded est ≠
                .decoded (asyncSingletonPair E₁ E₂ ⟨0, w0⟩) then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            linarith
          · have hne0 : DecoderDecision.decoded est ≠
                .decoded (asyncSingletonPair E₁ E₂ ⟨0, w0⟩) :=
              fun h ↦ he0 (DecoderDecision.decoded.inj h)
            rw [ite_eq_left hne0]
            have h1_nn : 0 ≤ (if DecoderDecision.decoded est ≠
                .decoded (asyncSingletonPair E₁ E₂ ⟨0, w1⟩) then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            linarith
        have hne1 : ∀ w₀ : Fin (E₁.msgCount 1),
            DecoderDecision.decoded est ≠
              .decoded (asyncSingletonPair E₁ E₂ ⟨1, w₀⟩) := by
          intro w₀ h
          have hf := congrArg
            (fun f : AsyncSubsetPair E₁ E₂ D ↦ (f ⟨u0, Finset.mem_singleton_self u0⟩).1)
            (DecoderDecision.decoded.inj h)
          change m0.1 = (1 : Fin 3) at hf
          rw [hk0] at hf
          simp at hf
        have hne2 : ∀ w₀ : Fin (E₁.msgCount 2),
            DecoderDecision.decoded est ≠
              .decoded (asyncSingletonPair E₁ E₂ ⟨2, w₀⟩) := by
          intro w₀ h
          have hf := congrArg
            (fun f : AsyncSubsetPair E₁ E₂ D ↦ (f ⟨u0, Finset.mem_singleton_self u0⟩).1)
            (DecoderDecision.decoded.inj h)
          change m0.1 = (2 : Fin 3) at hf
          rw [hk0] at hf
          simp at hf
        have h1_val : (∑ w₀ : Fin (E₁.msgCount 1),
            if DecoderDecision.decoded est ≠ .decoded (asyncSingletonPair E₁ E₂ ⟨1, w₀⟩)
            then (1 : ℝ) else 0) = 1 := by
          simp [hne1, h1m]
        have h2_val : (∑ w₀ : Fin (E₁.msgCount 2),
            if DecoderDecision.decoded est ≠ .decoded (asyncSingletonPair E₁ E₂ ⟨2, w₀⟩)
            then (1 : ℝ) else 0) = 1 := by
          simp [hne2, h2m]
        rw [h1_val, h2_val]
        simp only [w, asyncHeadCode_codeVecFinEquiv, Fin.isValue, ↓reduceIte, Fin.reduceEq, h0m,
          h1m, h2m, Nat.cast_ofNat, Nat.cast_one, div_one]
        linarith
      · have hne0 : ∀ w₀ : Fin (E₁.msgCount 0),
            DecoderDecision.decoded est ≠ .decoded (asyncSingletonPair E₁ E₂ ⟨0, w₀⟩) := by
          intro w₀ h
          apply hk0
          exact congrArg
            (fun f : AsyncSubsetPair E₁ E₂ D ↦ (f ⟨u0, Finset.mem_singleton_self u0⟩).1)
            (DecoderDecision.decoded.inj h)
        have h0_val : (∑ w₀ : Fin (E₁.msgCount 0),
            if DecoderDecision.decoded est ≠ .decoded (asyncSingletonPair E₁ E₂ ⟨0, w₀⟩)
            then (1 : ℝ) else 0) = 2 := by
          simp [hne0, h0m]
        have h1_nn : 0 ≤ (∑ w₀ : Fin (E₁.msgCount 1),
            if DecoderDecision.decoded est ≠ .decoded (asyncSingletonPair E₁ E₂ ⟨1, w₀⟩)
            then (1 : ℝ) else 0) / (E₁.msgCount 1 : ℝ) * w (codeVecFinEquiv 3 1) :=
          mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            (Nat.cast_nonneg _)) (hw _)
        have h2_nn : 0 ≤ (∑ w₀ : Fin (E₁.msgCount 2),
            if DecoderDecision.decoded est ≠ .decoded (asyncSingletonPair E₁ E₂ ⟨2, w₀⟩)
            then (1 : ℝ) else 0) / (E₁.msgCount 2 : ℝ) * w (codeVecFinEquiv 3 2) :=
          mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            (Nat.cast_nonneg _)) (hw _)
        rw [h0_val]
        simp only [w, asyncHeadCode_codeVecFinEquiv, Fin.isValue, Fin.reduceEq, ↓reduceIte, h0m,
          Nat.cast_ofNat] at *
        linarith
  refine ⟨W, E₁, E₂, D, P_D, prior, hbound, hgap, hgep, ?_⟩
  rintro ⟨C, hC⟩
  have h1 := hgep C (subDecoderDRule W E₁ E₂ () () 0 D P_D prior C)
  linarith

/-- Universal counterexample refuting strict `>` in Theorem 4's RCU tail probability (even with cap
`1`): `asyncLiteralStrictBound = 0 < 1 / 2 ≤ asyncAvgGEP_D` for every codebook and decoder. -/
theorem asyncLiteralStrictBound_counterexample :
    ∃ (W : DiscreteChannel (Unit × Unit) Unit)
      (E₁ : CodeEnsemble Unit (Fin 2) 1) (E₂ : CodeEnsemble Unit Unit 1)
      (D : Finset (AsyncIdx 1)) (P_D : RegionPartition (AsyncCodeVec (Fin 2) Unit 1))
      (prior : PMF (AsyncCodeVec (Fin 2) Unit 1)),
      asyncLiteralStrictBound W E₁ E₂ () () 0 D P_D prior = 0 ∧
        (∀ C : AsyncCodebook E₁ E₂ 1,
          ∀ dec : (Fin (1 * 1 + 0) → Unit) → DecoderDecision (AsyncSubsetPair E₁ E₂ D),
            1 / 2 ≤ asyncAvgGEP_D W E₁ E₂ () () 0 D P_D prior C dec) ∧
        (¬ ∃ C : AsyncCodebook E₁ E₂ 1,
          asyncAvgGEP_D W E₁ E₂ () () 0 D P_D prior C
              (subDecoderDRule W E₁ E₂ () () 0 D P_D prior C) ≤
            asyncLiteralStrictBound W E₁ E₂ () () 0 D P_D prior) := by
  classical
  let _ : ∀ u : AsyncIdx 1, Unique (asyncAlph Unit Unit u) := uniqueAsyncAlphUnit
  have _ : Nonempty (AsyncCodeVec (Fin 2) Unit 1) := ⟨codeVecFinEquiv 2 0⟩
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
  let D : Finset (AsyncIdx 1) := {.inl 0}
  let P_D : RegionPartition (AsyncCodeVec (Fin 2) Unit 1) :=
    { op := Finset.univ
      margin := ∅
      collision := ∅
      disjoint_op_margin := Finset.disjoint_empty_right _
      disjoint_op_collision := Finset.disjoint_empty_right _
      disjoint_margin_collision := Finset.disjoint_empty_left _
      mem_trichotomy := fun gU ↦ Or.inl (Finset.mem_univ gU) }
  let prior : PMF (AsyncCodeVec (Fin 2) Unit 1) := PMF.uniformFintype (AsyncCodeVec (Fin 2) Unit 1)
  have hcard : Fintype.card (AsyncCodeVec (Fin 2) Unit 1) = 2 := by
    rw [Fintype.card_congr (codeVecFinEquiv 2).symm, Fintype.card_fin]
  have hprior : ∀ gU : AsyncCodeVec (Fin 2) Unit 1, (prior gU).toReal = 1 / 2 := fun gU ↦ by
    rw [PMF.uniformFintype_apply, hcard]
    simp [ENNReal.toReal_inv]
  have hlik : ∀ gU xD y, asyncLikelihood W E₁ E₂ () () 0 D prior gU xD y = 1 / 2 := by
    intro gU xD y
    rw [asyncLikelihood_def, async_toReal_pmf_eq_one_of_unique, hprior]
    simp [D, asyncEns_inl, E₁]
  have hzero : asyncLiteralStrictBound W E₁ E₂ () () 0 D P_D prior = 0 := by
    rw [asyncLiteralStrictBound]
    simp only [P_D, Finset.empty_union, Finset.filter_empty, Finset.sum_empty, mul_zero,
      add_zero]
    simp [rcuAsyncStrictProb, hlik]
  have hgep : ∀ C : AsyncCodebook E₁ E₂ 1,
      ∀ dec : (Fin (1 * 1 + 0) → Unit) → DecoderDecision (AsyncSubsetPair E₁ E₂ D),
        1 / 2 ≤ asyncAvgGEP_D W E₁ E₂ () () 0 D P_D prior C dec := by
    intro C dec
    rw [asyncAvgGEP_D_def, ← Equiv.sum_comp (codeVecFinEquiv 2), Fin.sum_univ_two]
    have hc : ∀ i : Fin 2,
        ((∑ wU : ∀ u : AsyncIdx 1, Fin ((asyncEns E₁ E₂ u).msgCount (codeVecFinEquiv 2 i u)),
            subDecoderDCondErr W E₁ E₂ () () 0 D P_D C dec (codeVecFinEquiv 2 i) wU) /
          ∏ u : AsyncIdx 1, ((asyncEns E₁ E₂ u).msgCount (codeVecFinEquiv 2 i u) : ℝ)) *
          (prior (codeVecFinEquiv 2 i)).toReal =
        (if dec default ≠ .decoded (asyncSingletonPair E₁ E₂ ⟨i, default⟩)
        then (1 : ℝ) / 2 else 0) := by
      intro i
      have hprod : (∏ u : AsyncIdx 1, ((asyncEns E₁ E₂ u).msgCount
          (codeVecFinEquiv 2 i u) : ℝ)) = 1 := by
        rw [Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_one]
        simp [asyncEns_inl, asyncEns_inr, E₁, E₂]
      let _ : ∀ u : AsyncIdx 1,
          Unique (Fin ((asyncEns E₁ E₂ u).msgCount (codeVecFinEquiv 2 i u))) := fun u ↦ by
        rcases u with j | j
        · simp only [asyncEns_inl, E₁]; exact inferInstance
        · simp only [asyncEns_inr, E₂]; exact inferInstance
      rw [hprod, div_one, Fintype.sum_unique, hprior, subDecoderDCondErr_def,
        regionCondErr_of_mem_op P_D (Finset.mem_univ _), Fintype.sum_unique,
        async_toReal_pmf_eq_one_of_unique]
      have hpair : asyncRestrictPair D (codeVecFinEquiv 2 i) default =
          asyncSingletonPair E₁ E₂ ⟨i, default⟩ := by
        funext ⟨u, hu'⟩
        have hu0 : u = .inl 0 := Finset.mem_singleton.mp hu'
        subst hu0
        rw [asyncRestrictPair_apply]
        exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
      have hud : (default : Fin (1 * 1 + 0) → Unit) = fun _ ↦ () := Subsingleton.elim _ _
      rw [hpair, hud]
      simp
    rw [hc 0, hc 1]
    cases hd : dec default with
    | collision => simp
    | decoded est =>
      by_cases h0 : est = asyncSingletonPair E₁ E₂ ⟨0, default⟩
      · have hne : DecoderDecision.decoded est ≠
            .decoded (asyncSingletonPair E₁ E₂ ⟨1, default⟩) := by
          intro h
          rw [h0] at h
          have hf := congrArg
            (fun f : AsyncSubsetPair E₁ E₂ D ↦ (f ⟨.inl 0, Finset.mem_singleton_self _⟩).1)
            (DecoderDecision.decoded.inj h)
          change (0 : Fin 2) = 1 at hf
          exact absurd hf (by decide)
        rw [ite_eq_right (not_not.mpr (congrArg DecoderDecision.decoded h0)), ite_eq_left hne]
        norm_num
      · have hne0 : DecoderDecision.decoded est ≠
            .decoded (asyncSingletonPair E₁ E₂ ⟨0, default⟩) :=
          fun h ↦ h0 (DecoderDecision.decoded.inj h)
        rw [ite_eq_left hne0]
        have h1_nn : 0 ≤ (if DecoderDecision.decoded est ≠
            .decoded (asyncSingletonPair E₁ E₂ ⟨1, default⟩) then (1 : ℝ) / 2 else 0) := by
          split_ifs <;> norm_num
        linarith
  refine ⟨W, E₁, E₂, D, P_D, prior, hzero, hgep, ?_⟩
  rintro ⟨C, hC⟩
  have h1 := hgep C (subDecoderDRule W E₁ E₂ () () 0 D P_D prior C)
  linarith

/-- Universal counterexample refuting the full literal Theorem 4 formula `asyncLiteralPaperBound`
(lines 266–292 of `ISIT2026_Arxiv_Version.tex`). -/
theorem asyncLiteralPaperBound_counterexample :
    (∃ (W : DiscreteChannel (Unit × Unit) Unit)
        (E₁ : CodeEnsemble Unit (Fin 3) 1) (E₂ : CodeEnsemble Unit Unit 1)
        (D : Finset (AsyncIdx 1)) (P_D : RegionPartition (AsyncCodeVec (Fin 3) Unit 1))
        (prior : PMF (AsyncCodeVec (Fin 3) Unit 1)),
        asyncLiteralPaperBound W E₁ E₂ () () 0 D P_D prior ≤ 7 / 15 ∧
          ∀ C : AsyncCodebook E₁ E₂ 1,
            ∀ dec : (Fin (1 * 1 + 0) → Unit) → DecoderDecision (AsyncSubsetPair E₁ E₂ D),
              3 / 5 ≤ asyncAvgGEP_D W E₁ E₂ () () 0 D P_D prior C dec) ∧
    (∃ (W : DiscreteChannel (Unit × Unit) Unit)
        (E₁ : CodeEnsemble Unit (Fin 2) 1) (E₂ : CodeEnsemble Unit Unit 1)
        (D : Finset (AsyncIdx 1)) (P_D : RegionPartition (AsyncCodeVec (Fin 2) Unit 1))
        (prior : PMF (AsyncCodeVec (Fin 2) Unit 1)),
        asyncLiteralPaperBound W E₁ E₂ () () 0 D P_D prior ≤ 0 ∧
          ∀ C : AsyncCodebook E₁ E₂ 1,
            ∀ dec : (Fin (1 * 1 + 0) → Unit) → DecoderDecision (AsyncSubsetPair E₁ E₂ D),
              1 / 2 ≤ asyncAvgGEP_D W E₁ E₂ () () 0 D P_D prior C dec) := by
  constructor
  · obtain ⟨W, E₁, E₂, D, P_D, prior, hcap, _, hgep, _⟩ :=
      asyncLiteralCapBound_counterexample
    exact ⟨W, E₁, E₂, D, P_D, prior,
      le_trans (asyncLiteralPaperBound_le_cap W E₁ E₂ () () 0 D P_D prior) hcap.le, hgep⟩
  · obtain ⟨W, E₁, E₂, D, P_D, prior, hzero, hgep, _⟩ :=
      asyncLiteralStrictBound_counterexample
    exact ⟨W, E₁, E₂, D, P_D, prior,
      le_trans (asyncLiteralPaperBound_le_strict W E₁ E₂ () () 0 D P_D prior) hzero.le, hgep⟩

end Papers.arxiv_2511_17718
