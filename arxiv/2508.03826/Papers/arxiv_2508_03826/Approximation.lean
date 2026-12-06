module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2508_03826.Automata
public import Papers.arxiv_2508_03826.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Geometric Distributions, Universal Approximation, and Refutation of KL Density

Formalization of Section 5.1 (`main.tex:527-586`) and Appendix B Lemma `thrm:app:kl`
(`main.tex:808-824`) of Smayan Agarwal, Shobhit Singh, and Aalok Thakkar, *Identity Testing for
Stochastic Languages* (`arXiv:2508.03826`).

## Main definitions

- `Papers.arxiv_2508_03826.geometricDist`: geometric distribution `P_w^α` over `Σ⁺`
  (`def:kleene-dist`, `main.tex:531-541`).
- `Papers.arxiv_2508_03826.finiteConvexComb`: finite convex combination of stochastic languages.
- `Papers.arxiv_2508_03826.IsFiniteConvexCombGeometric`: membership in the convex hull of
  geometric distributions.
- `Papers.arxiv_2508_03826.uniformGeomDist`: full-support sub-exponential distribution
  `w ↦ (2 |Σ|)^{-|w|}` over any finite nonempty alphabet `Σ`.

## Main results

- `Papers.arxiv_2508_03826.geometricDist_isNonnegRational`: every geometric distribution belongs
  to `Stoch_{ℝ⁺}^{rat}(Σ)` (`main.tex:540`).
- `Papers.arxiv_2508_03826.l1Dist_dirac_geometric` and
  `Papers.arxiv_2508_03826.exists_geometric_l1Dist_dirac_lt`: exact identity
  `‖δ_w - P_w^α‖₁ = 2 (1 - α)` and Dirac approximation (`thm:dirac-approx`, `main.tex:545-558`).
- `Papers.arxiv_2508_03826.universal_approximation_l1` and
  `Papers.arxiv_2508_03826.universal_approximation_linfty`: density of finite convex
  combinations of geometric distributions in `Stoch(Σ)` under `ℓ₁` and `ℓ_∞`
  (`thm:universal-sup-approx`, `main.tex:562-583`).
- `Papers.arxiv_2508_03826.not_kl_dense_geometric_of_nontrivial` and
  `Papers.arxiv_2508_03826.not_reverse_kl_dense_geometric`: unconditional disproofs of Lemma
  `thrm:app:kl` (`main.tex:808-824`) in both forward KL (for every finite alphabet with `|Σ| ≥ 2`)
  and reverse KL (for every nonempty countable alphabet).
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators ENNReal Matrix
open Filter Topology

public section

section GeometricDistributions

variable {A : Type*}

/-- Raw probability mass function for the geometric distribution `P_w^α` (`def:kleene-dist`,
`main.tex:531-538`), assigning `α (1 - α)^k` to `w^{k+1}` and `0` elsewhere. -/
noncomputable def geometricProb (w : NonemptyWord A) (α : ℝ) (u : NonemptyWord A) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, u = w.powSucc k then α * (1 - α) ^ (Classical.choose h) else 0

/-- Evaluation of `geometricProb` on powers `w^{k+1}`. -/
@[simp]
theorem geometricProb_powSucc (w : NonemptyWord A) (α : ℝ) (k : ℕ) :
    geometricProb w α (w.powSucc k) = α * (1 - α) ^ k := by
  classical
  unfold geometricProb
  have hex : ∃ m : ℕ, w.powSucc k = w.powSucc m := ⟨k, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hcho : Classical.choose hex = k :=
    NonemptyWord.powSucc_injective w (Classical.choose_spec hex).symm
  rw [hcho]

/-- Evaluation of `geometricProb` off the set of positive powers of `w`. -/
theorem geometricProb_of_not_powSucc (w : NonemptyWord A) (α : ℝ) {u : NonemptyWord A}
    (h : ¬ ∃ k : ℕ, u = w.powSucc k) :
    geometricProb w α u = 0 := by
  classical
  unfold geometricProb
  change (if h' : ∃ k : ℕ, u = w.powSucc k then _ else 0) = 0
  simp only [h, ↓reduceDIte]

/-- **Definition (`def:kleene-dist`, `main.tex:531-541`)**: the geometric stochastic language
`P_w^α` over `A⁺` for `w ∈ A⁺` and `α ∈ (0, 1)`. -/
noncomputable def geometricDist (w : NonemptyWord A) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    StochasticLanguage A where
  prob := geometricProb w α
  nonneg u := by
    classical
    unfold geometricProb
    split_ifs with h
    · exact mul_nonneg h0.le (pow_nonneg (by linarith) _)
    · exact le_rfl
  hasSum_one := by
    have hgeom : HasSum (fun k : ℕ ↦ α * (1 - α) ^ k) 1 := by
      have h := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - α)
        (by linarith : 1 - α < 1)).mul_left α
      have hval : α * (1 - (1 - α))⁻¹ = 1 := by
        rw [sub_sub_cancel, mul_inv_cancel₀ h0.ne']
      rwa [hval] at h
    have hext : geometricProb w α =
        Function.extend w.powSucc (fun k : ℕ ↦ α * (1 - α) ^ k) 0 := by
      ext u
      by_cases h : ∃ k : ℕ, u = w.powSucc k
      · rcases h with ⟨k, rfl⟩
        rw [geometricProb_powSucc, (NonemptyWord.powSucc_injective w).extend_apply]
      · rw [geometricProb_of_not_powSucc w α h]
        have hnot : ¬ ∃ k : ℕ, w.powSucc k = u := by
          rintro ⟨k, hk⟩; exact h ⟨k, hk.symm⟩
        rw [Function.extend_apply' _ _ _ hnot]
        rfl
    rw [hext]
    exact (hasSum_extend_zero (NonemptyWord.powSucc_injective w)).mpr hgeom

/-- Evaluation of `geometricDist` on `w^{k+1}`. -/
@[simp]
theorem geometricDist_powSucc (w : NonemptyWord A) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (k : ℕ) :
    geometricDist w α h0 h1 (w.powSucc k) = α * (1 - α) ^ k :=
  geometricProb_powSucc w α k

/-- Evaluation of `geometricDist` off the powers of `w`. -/
theorem geometricDist_of_not_powSucc (w : NonemptyWord A) (α : ℝ) (h0 : 0 < α) (h1 : α < 1)
    {u : NonemptyWord A} (h : ¬ ∃ k : ℕ, u = w.powSucc k) :
    geometricDist w α h0 h1 u = 0 :=
  geometricProb_of_not_powSucc w α h

/-- Explicit `(w.length + 2)`-state, 1-register non-negative linear CRA realizing
`geometricDist w α`. -/
private noncomputable def geometricCRA [DecidableEq A] (w : NonemptyWord A) (α : ℝ) :
    LinearCRA A (Option (Fin (w.length + 1))) Unit where
  q₀ := some 0
  x₀ _ := 1
  δ q a :=
    match q with
    | none => none
    | some p =>
      if hp : p.1 < w.length then
        if a = w.toList[p.1]'hp then some ⟨p.1 + 1, Nat.succ_lt_succ hp⟩ else none
      else
        if a = w.toList[0]'w.length_pos then some ⟨1, Nat.succ_lt_succ w.length_pos⟩ else none
  updMat q a :=
    match q with
    | none => 0
    | some p =>
      if p.1 < w.length then 1
      else if a = w.toList[0]'w.length_pos then Matrix.of fun _ _ ↦ 1 - α else 0
  finVec q _ :=
    match q with
    | none => 0
    | some p => if p.1 = w.length then α else 0

private lemma geometricCRA_run_none [DecidableEq A] (w : NonemptyWord A) (α : ℝ) (l : List A) :
    (geometricCRA w α).runState none l = none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [LinearCRA.runState_cons]
    exact ih

private lemma powSucc_toList_eq_replicate_flatten (w : NonemptyWord A) (k : ℕ) :
    (w.powSucc k).toList = (List.replicate (k + 1) w.toList).flatten := by
  induction k with
  | zero => simp [NonemptyWord.powSucc_zero]
  | succ k ih =>
    have h1 : (w.powSucc (k + 1)).toList = w.toList ++ (w.powSucc k).toList := by
      rw [NonemptyWord.powSucc_succ, NonemptyWord.toList_append]
    rw [h1, ih, List.replicate_succ (n := k + 1), List.flatten_cons]

private lemma powSucc_toList_succ_right (w : NonemptyWord A) (k : ℕ) :
    (w.powSucc (k + 1)).toList = (w.powSucc k).toList ++ w.toList := by
  rw [powSucc_toList_eq_replicate_flatten, powSucc_toList_eq_replicate_flatten,
    List.replicate_succ', List.flatten_concat]

private lemma geometricCRA_run_segment [DecidableEq A] (w : NonemptyWord A) (α : ℝ)
    (i : ℕ) (hi : i ≤ w.length) (c : ℝ) :
    (geometricCRA w α).runState (some ⟨i, Nat.lt_succ_of_le hi⟩) (w.toList.drop i) =
      some ⟨w.length, Nat.lt_succ_self _⟩ ∧
    (geometricCRA w α).runVec (some ⟨i, Nat.lt_succ_of_le hi⟩) (fun _ ↦ c) (w.toList.drop i) =
      fun _ ↦ c := by
  have hrec : ∀ d : ℕ, ∀ i : ℕ, (hi : i ≤ w.length) → w.length - i = d →
      (geometricCRA w α).runState (some ⟨i, Nat.lt_succ_of_le hi⟩) (w.toList.drop i) =
        some ⟨w.length, Nat.lt_succ_self _⟩ ∧
      (geometricCRA w α).runVec (some ⟨i, Nat.lt_succ_of_le hi⟩) (fun _ ↦ c) (w.toList.drop i) =
        fun _ ↦ c := by
    intro d
    induction d with
    | zero =>
      intro i hi hsub
      have heq : i = w.length := by omega
      subst heq
      have hdrop : w.toList.drop w.length = [] := List.drop_eq_nil_of_le (le_rfl)
      rw [hdrop]
      exact ⟨by simp, by simp⟩
    | succ d ih =>
      intro i hi hsub
      have hilt : i < w.length := by omega
      have hdrop : w.toList.drop i = w.toList[i]'hilt :: w.toList.drop (i + 1) :=
        List.drop_eq_getElem_cons hilt
      rw [hdrop, LinearCRA.runState_cons, LinearCRA.runVec_cons]
      have hδ : (geometricCRA w α).δ (some ⟨i, Nat.lt_succ_of_le hi⟩) (w.toList[i]'hilt) =
          some ⟨i + 1, Nat.succ_lt_succ hilt⟩ := by
        simp [geometricCRA, hilt]
      have hupd : (geometricCRA w α).updMat (some ⟨i, Nat.lt_succ_of_le hi⟩)
          (w.toList[i]'hilt) *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
        simp [geometricCRA, hilt]
      rw [hδ, hupd]
      exact ih (i + 1) (Nat.succ_le_of_lt hilt) (by omega)
  exact hrec (w.length - i) i hi rfl

private lemma geometricCRA_run_powSucc [DecidableEq A] (w : NonemptyWord A) (α : ℝ) (k : ℕ) :
    (geometricCRA w α).runState (some 0) (w.powSucc k).toList =
      some ⟨w.length, Nat.lt_succ_self _⟩ ∧
    (geometricCRA w α).runVec (some 0) (fun _ ↦ 1) (w.powSucc k).toList =
      fun _ ↦ (1 - α) ^ k := by
  have hrun_append : ∀ (q : Option (Fin (w.length + 1))) (x : Unit → ℝ) (l₁ l₂ : List A),
      (geometricCRA w α).runState q (l₁ ++ l₂) =
        (geometricCRA w α).runState ((geometricCRA w α).runState q l₁) l₂ ∧
      (geometricCRA w α).runVec q x (l₁ ++ l₂) =
        (geometricCRA w α).runVec ((geometricCRA w α).runState q l₁)
          ((geometricCRA w α).runVec q x l₁) l₂ := by
    intro q x l₁ l₂
    induction l₁ generalizing q x with
    | nil => simp
    | cons a l₁ ih =>
      simp only [List.cons_append, LinearCRA.runState_cons, LinearCRA.runVec_cons]
      exact ih _ _
  induction k with
  | zero =>
    have h0 := geometricCRA_run_segment w α 0 (Nat.zero_le _) 1
    simpa [NonemptyWord.powSucc_zero] using h0
  | succ k ih =>
    have hlist : (w.powSucc (k + 1)).toList = (w.powSucc k).toList ++ w.toList :=
      powSucc_toList_succ_right w k
    rw [hlist, (hrun_append (some 0) (fun _ ↦ 1) (w.powSucc k).toList w.toList).1,
      (hrun_append (some 0) (fun _ ↦ 1) (w.powSucc k).toList w.toList).2, ih.1, ih.2]
    have hcons : w.toList = w.toList[0]'w.length_pos :: w.toList.drop 1 := by
      simpa using List.drop_eq_getElem_cons w.length_pos
    rw [hcons, LinearCRA.runState_cons, LinearCRA.runVec_cons]
    have hδ : (geometricCRA w α).δ (some ⟨w.length, Nat.lt_succ_self _⟩)
        (w.toList[0]'w.length_pos) = some ⟨1, Nat.succ_lt_succ w.length_pos⟩ := by
      simp [geometricCRA]
    have hupd : (geometricCRA w α).updMat (some ⟨w.length, Nat.lt_succ_self _⟩)
        (w.toList[0]'w.length_pos) *ᵥ (fun _ ↦ (1 - α) ^ k) = fun _ ↦ (1 - α) ^ (k + 1) := by
      ext ⟨⟩
      simp [geometricCRA, Matrix.mulVec, dotProduct, pow_succ']
    rw [hδ, hupd]
    exact geometricCRA_run_segment w α 1 w.length_pos ((1 - α) ^ (k + 1))

private lemma geometricCRA_accept_iff [DecidableEq A] (w : NonemptyWord A) (α : ℝ) :
    ∀ (l : List A) (i : ℕ) (hi : i ≤ w.length),
      (geometricCRA w α).runState (some ⟨i, Nat.lt_succ_of_le hi⟩) l =
        some ⟨w.length, Nat.lt_succ_self _⟩ →
      (l = [] ∧ i = w.length) ∨
        ∃ k : ℕ, l = w.toList.drop i ++ (List.replicate k w.toList).flatten := by
  have hwlen : w.toList.length = w.length := rfl
  intro l
  induction l with
  | nil =>
    intro i hi hst
    simp only [LinearCRA.runState_nil, Option.some.injEq, Fin.ext_iff] at hst
    exact Or.inl ⟨rfl, hst⟩
  | cons a l ih =>
    intro i hi hst
    rw [LinearCRA.runState_cons] at hst
    by_cases hilt : i < w.length
    · by_cases ha : a = w.toList[i]'hilt
      · have hδ : (geometricCRA w α).δ (some ⟨i, Nat.lt_succ_of_le hi⟩) a =
            some ⟨i + 1, Nat.succ_lt_succ hilt⟩ := by
          simp [geometricCRA, hilt, ha]
        rw [hδ] at hst
        rcases ih (i + 1) (Nat.succ_le_of_lt hilt) hst with ⟨rfl, hlen⟩ | ⟨k, hk⟩
        · refine Or.inr ⟨0, ?_⟩
          have hdrop : w.toList.drop i = [w.toList[i]'hilt] := by
            rw [List.drop_eq_getElem_cons hilt, List.drop_eq_nil_of_le (by omega)]
          rw [hdrop, ha]
          simp
        · refine Or.inr ⟨k, ?_⟩
          have hdrop : w.toList.drop i = w.toList[i]'hilt :: w.toList.drop (i + 1) :=
            List.drop_eq_getElem_cons hilt
          rw [hdrop, ha, hk]
          simp
      · have hδ : (geometricCRA w α).δ (some ⟨i, Nat.lt_succ_of_le hi⟩) a = none := by
          simp [geometricCRA, hilt, ha]
        rw [hδ, geometricCRA_run_none] at hst
        cases hst
    · have hieq : i = w.length := by omega
      subst hieq
      by_cases ha : a = w.toList[0]'w.length_pos
      · have hδ : (geometricCRA w α).δ (some ⟨w.length, Nat.lt_succ_self _⟩) a =
            some ⟨1, Nat.succ_lt_succ w.length_pos⟩ := by
          simp [geometricCRA, ha]
        rw [hδ] at hst
        rcases ih 1 w.length_pos hst with ⟨rfl, hlen⟩ | ⟨k, hk⟩
        · refine Or.inr ⟨1, ?_⟩
          have hw1 : w.toList = [w.toList[0]'w.length_pos] := by
            have := List.drop_eq_getElem_cons w.length_pos
            rw [List.drop_zero, List.drop_eq_nil_of_le (by omega)] at this
            exact this
          have hdropW : w.toList.drop w.length = [] := List.drop_eq_nil_of_le (le_of_eq hwlen.symm)
          rw [hdropW, List.nil_append, List.replicate_one, List.flatten_singleton, ha]
          exact hw1.symm
        · refine Or.inr ⟨k + 1, ?_⟩
          have hwcons : w.toList = w.toList[0]'w.length_pos :: w.toList.drop 1 := by
            simpa using List.drop_eq_getElem_cons w.length_pos
          have hdropW : w.toList.drop w.length = [] := List.drop_eq_nil_of_le (le_of_eq hwlen.symm)
          rw [hdropW, List.nil_append, List.replicate_succ, List.flatten_cons, ha, hk,
            ← List.cons_append, ← hwcons]
      · have hδ : (geometricCRA w α).δ (some ⟨w.length, Nat.lt_succ_self _⟩) a = none := by
          simp [geometricCRA, ha]
        rw [hδ, geometricCRA_run_none] at hst
        cases hst

/-- Every geometric distribution is a non-negative rational stochastic language
(`main.tex:540`, `𝒢(Σ) ⊂ Stoch_{ℝ⁺}^{rat}(Σ)`). -/
theorem geometricDist_isNonnegRational (w : NonemptyWord A) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    IsNonnegRationalStochasticLanguage (geometricDist w α h0 h1) := by
  classical
  have hnn : (geometricCRA w α).IsNonneg := by
    rw [LinearCRA.isNonneg_iff]
    refine ⟨fun _ ↦ by simp [geometricCRA], ?_, ?_⟩
    · intro q a i j
      cases q with
      | none => simp [geometricCRA]
      | some p =>
        unfold geometricCRA
        dsimp only
        split_ifs
        · simp
        · simp; linarith
        · simp
    · intro q i
      cases q with
      | none => simp [geometricCRA]
      | some p =>
        unfold geometricCRA
        dsimp only
        split_ifs
        · exact h0.le
        · exact le_rfl
  have hsem : (geometricCRA w α).semantics = geometricDist w α h0 h1 := by
    ext u
    by_cases hu : ∃ k : ℕ, u = w.powSucc k
    · rcases hu with ⟨k, rfl⟩
      rw [geometricDist_powSucc, LinearCRA.semantics_eq]
      have hq0 : (geometricCRA w α).q₀ = some 0 := rfl
      have hx0 : (geometricCRA w α).x₀ = fun _ ↦ 1 := rfl
      rw [hq0, hx0, (geometricCRA_run_powSucc w α k).1, (geometricCRA_run_powSucc w α k).2]
      simp [geometricCRA, dotProduct]
    · rw [geometricDist_of_not_powSucc w α h0 h1 hu, LinearCRA.semantics_eq]
      have hq0 : (geometricCRA w α).q₀ = some 0 := rfl
      rw [hq0]
      cases hst : (geometricCRA w α).runState (some 0) u.toList with
      | none => simp [geometricCRA, dotProduct]
      | some p =>
        by_cases hp : p.1 = w.length
        · exfalso
          have hpeq : p = ⟨w.length, Nat.lt_succ_self _⟩ := Fin.ext hp
          rw [hpeq] at hst
          rcases geometricCRA_accept_iff w α u.toList 0 (Nat.zero_le _) hst with
            ⟨hnil, _⟩ | ⟨k, hk⟩
          · exact u.nonempty hnil
          · apply hu
            refine ⟨k, ?_⟩
            apply NonemptyWord.ext
            rw [powSucc_toList_eq_replicate_flatten, List.replicate_succ, List.flatten_cons]
            simpa using hk
        · simp [geometricCRA, hp, dotProduct]
  have hWsem : (geometricCRA w α).toWeightedAutomaton.semantics = geometricDist w α h0 h1 := by
    ext u
    rw [(geometricCRA w α).semantics_toWeightedAutomaton u, hsem]
  rw [← hWsem]
  exact isNonnegRational_of_fintype (geometricCRA w α).toWeightedAutomaton
    ((geometricCRA w α).toWeightedAutomaton_isNonneg hnn)
    (by
      rw [hWsem, isStochasticLanguage_iff]
      exact ⟨(geometricDist w α h0 h1).nonneg, (geometricDist w α h0 h1).hasSum_one⟩)

end GeometricDistributions

section DiracAndUniversalApproximation

variable {A : Type*}

/-- Exact `ℓ₁` distance between the Dirac distribution `δ_w` and the geometric distribution
`P_w^α`: `‖δ_w - P_w^α‖₁ = 2 (1 - α)` (`thm:dirac-approx`, `main.tex:545-558`). -/
theorem l1Dist_dirac_geometric (w : NonemptyWord A) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    l1Dist (diracDist w) (geometricDist w α h0 h1) = 2 * (1 - α) := by
  rw [l1Dist_eq]
  have hterm : (fun u : NonemptyWord A ↦ |diracDist w u - geometricDist w α h0 h1 u|) =
      Function.extend w.powSucc (fun k : ℕ ↦ if k = 0 then 1 - α else α * (1 - α) ^ k) 0 := by
    ext u
    by_cases h : ∃ k : ℕ, u = w.powSucc k
    · rcases h with ⟨k, rfl⟩
      rw [(NonemptyWord.powSucc_injective w).extend_apply, geometricDist_powSucc]
      cases k with
      | zero =>
        have hw0 : w.powSucc 0 = w := rfl
        rw [hw0, diracDist_self, pow_zero, mul_one, abs_of_nonneg (by linarith)]
        simp
      | succ k =>
        have hne : w.powSucc (k + 1) ≠ w := by
          intro heq
          have hlen := congrArg NonemptyWord.length heq
          simp only [NonemptyWord.length_powSucc] at hlen
          have := w.length_pos
          nlinarith
        rw [diracDist_of_ne hne, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg h0.le (pow_nonneg (by linarith) _))]
        simp
    · rw [geometricDist_of_not_powSucc w α h0 h1 h]
      have hne : u ≠ w := fun heq ↦ h ⟨0, heq⟩
      rw [diracDist_of_ne hne, sub_self, abs_zero]
      have hnot : ¬ ∃ k : ℕ, w.powSucc k = u := by rintro ⟨k, hk⟩; exact h ⟨k, hk.symm⟩
      rw [Function.extend_apply' _ _ _ hnot]
      rfl
  rw [hterm]
  have hsum_nat : HasSum (fun k : ℕ ↦ if k = 0 then 1 - α else α * (1 - α) ^ k) (2 * (1 - α)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    have hgeom : HasSum (fun k : ℕ ↦ α * (1 - α) ^ (k + 1)) (1 - α) := by
      have h := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - α)
        (by linarith : 1 - α < 1)).mul_left (α * (1 - α))
      have hval : α * (1 - α) * (1 - (1 - α))⁻¹ = 1 - α := by
        rw [sub_sub_cancel, mul_assoc, mul_comm (1 - α), ← mul_assoc, mul_inv_cancel₀ h0.ne',
          one_mul]
      rw [hval] at h
      exact h.congr_fun fun k ↦ by rw [pow_succ']; ring
    have heq : 2 * (1 - α) - (1 - α) = 1 - α := by ring
    rwa [heq]
  exact ((hasSum_extend_zero (NonemptyWord.powSucc_injective w)).mpr hsum_nat).tsum_eq

/-- **Lemma (`thm:dirac-approx`, `main.tex:545-558`)**: for every word `w ∈ A⁺` and every `ε > 0`,
there exists a geometric distribution `P_w^α` with `‖δ_w - P_w^α‖₁ < ε`. -/
theorem exists_geometric_l1Dist_dirac_lt (w : NonemptyWord A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : ℝ) (h0 : 0 < α) (h1 : α < 1),
      l1Dist (diracDist w) (geometricDist w α h0 h1) < ε := by
  let α : ℝ := max (1 / 2) (1 - ε / 4)
  have h0 : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h1 : α < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨α, h0, h1, ?_⟩
  rw [l1Dist_dirac_geometric]
  have hle : 1 - ε / 4 ≤ α := le_max_right _ _
  linarith

/-- Finite convex combination `∑_{i : Fin k} lam i * ps i` of stochastic languages. -/
def finiteConvexComb (k : ℕ) (lam : Fin k → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hsum : ∑ i, lam i = 1) (ps : Fin k → StochasticLanguage A) : StochasticLanguage A where
  prob u := ∑ i, lam i * ps i u
  nonneg u := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (ps i |>.nonneg u)
  hasSum_one := by
    have h := hasSum_sum (s := Finset.univ) fun i _ ↦ (ps i).hasSum_one.mul_left (lam i)
    simp only [mul_one, hsum] at h
    exact h.congr_fun fun u ↦ by simp [StochasticLanguage.apply_eq_prob]

/-- Pointwise evaluation of `finiteConvexComb`. -/
@[simp]
theorem finiteConvexComb_apply (k : ℕ) (lam : Fin k → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hsum : ∑ i, lam i = 1) (ps : Fin k → StochasticLanguage A) (u : NonemptyWord A) :
    finiteConvexComb k lam hlam hsum ps u = ∑ i, lam i * ps i u := by rfl

/-- Convexity of `ℓ₁` distance under finite convex combinations. -/
theorem l1Dist_finiteConvexComb_le (k : ℕ) (lam : Fin k → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hsum : ∑ i, lam i = 1) (ps qs : Fin k → StochasticLanguage A) :
    l1Dist (finiteConvexComb k lam hlam hsum ps) (finiteConvexComb k lam hlam hsum qs) ≤
      ∑ i, lam i * l1Dist (ps i) (qs i) := by
  simp only [l1Dist_eq]
  have hterm : ∀ u : NonemptyWord A,
      |finiteConvexComb k lam hlam hsum ps u - finiteConvexComb k lam hlam hsum qs u| ≤
        ∑ i : Fin k, lam i * |ps i u - qs i u| := by
    intro u
    simp only [finiteConvexComb_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hlam i)]
  have hsumm_rhs : Summable (fun u : NonemptyWord A ↦ ∑ i : Fin k, lam i * |ps i u - qs i u|) :=
    summable_sum fun i _ ↦ (summable_abs_sub (ps i) (qs i)).mul_left (lam i)
  calc ∑' u, |finiteConvexComb k lam hlam hsum ps u - finiteConvexComb k lam hlam hsum qs u|
      ≤ ∑' u, ∑ i : Fin k, lam i * |ps i u - qs i u| :=
        (summable_abs_sub _ _).tsum_le_tsum hterm hsumm_rhs
    _ = ∑ i : Fin k, ∑' u, lam i * |ps i u - qs i u| :=
        Summable.tsum_finsetSum fun i _ ↦ (summable_abs_sub (ps i) (qs i)).mul_left (lam i)
    _ = ∑ i : Fin k, lam i * ∑' u, |ps i u - qs i u| := by
        refine Finset.sum_congr rfl fun i _ ↦ tsum_mul_left

/-- Normalized restriction of a stochastic language `p` to a finite set `S` with positive mass. -/
noncomputable def restrictNormalize [DecidableEq A] (p : StochasticLanguage A)
    (S : Finset (NonemptyWord A)) (hS : 0 < ∑ w ∈ S, p w) : StochasticLanguage A where
  prob u := if u ∈ S then p u / (∑ w ∈ S, p w) else 0
  nonneg u := by
    split_ifs
    · exact div_nonneg (p.nonneg u) hS.le
    · exact le_rfl
  hasSum_one := by
    have hfin : HasSum (fun u : NonemptyWord A ↦ if u ∈ S then p u / (∑ w ∈ S, p w) else 0)
        (∑ u ∈ S, if u ∈ S then p u / (∑ w ∈ S, p w) else 0) :=
      hasSum_sum_of_ne_finset_zero fun u hu ↦ by simp [hu]
    have hval : (∑ u ∈ S, if u ∈ S then p u / (∑ w ∈ S, p w) else 0) = 1 := by
      have h1 : (∑ u ∈ S, if u ∈ S then p u / (∑ w ∈ S, p w) else 0) =
          ∑ u ∈ S, p u / (∑ w ∈ S, p w) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [hu]
      rw [h1, ← Finset.sum_div, div_self hS.ne']
    rwa [hval] at hfin

/-- Exact `ℓ₁` truncation-and-normalization error (`main.tex:570-576`):
`‖p - p|_S / p(S)‖₁ = 2 (1 - p(S))`. -/
theorem l1Dist_restrictNormalize [DecidableEq A] (p : StochasticLanguage A)
    (S : Finset (NonemptyWord A)) (hS : 0 < ∑ w ∈ S, p w) :
    l1Dist p (restrictNormalize p S hS) = 2 * (1 - ∑ w ∈ S, p w) := by
  set m : ℝ := ∑ w ∈ S, p w
  have hp_hasSum : HasSum (fun w : NonemptyWord A ↦ p w) 1 := by
    simpa [StochasticLanguage.apply_eq_prob] using p.hasSum_one
  have hm_le : m ≤ 1 := sum_le_hasSum S (fun w _ ↦ p.nonneg w) hp_hasSum
  have hm_pos : 0 < m := hS
  have h1 : HasSum (fun u : NonemptyWord A ↦ if u ∈ S then |p u - p u / m| else 0)
      (1 - m) := by
    have hfin : HasSum (fun u : NonemptyWord A ↦ if u ∈ S then |p u - p u / m| else 0)
        (∑ u ∈ S, if u ∈ S then |p u - p u / m| else 0) :=
      hasSum_sum_of_ne_finset_zero fun u hu ↦ by simp [hu]
    have hval : (∑ u ∈ S, if u ∈ S then |p u - p u / m| else 0) = 1 - m := by
      have heq : (∑ u ∈ S, if u ∈ S then |p u - p u / m| else 0) =
          ∑ u ∈ S, (1 / m - 1) * p u := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [hu, ↓reduceIte]
        have hpu : p u ≤ p u / m :=
          (le_div_iff₀ hm_pos).mpr (mul_le_of_le_one_right (p.nonneg u) hm_le)
        rw [abs_of_nonpos (sub_nonpos.mpr hpu)]
        ring
      rw [heq, ← Finset.mul_sum]
      change (1 / m - 1) * m = 1 - m
      field_simp
    rwa [hval] at hfin
  have h2 : HasSum (fun u : NonemptyWord A ↦ if u ∈ S then 0 else p u) (1 - m) := by
    have hfin : HasSum (fun u : NonemptyWord A ↦ if u ∈ S then p u else 0) m := by
      have h : HasSum (fun u : NonemptyWord A ↦ if u ∈ S then p u else 0)
          (∑ u ∈ S, if u ∈ S then p u else 0) :=
        hasSum_sum_of_ne_finset_zero fun u hu ↦ by simp [hu]
      have hval : (∑ u ∈ S, if u ∈ S then p u else 0) = m := by
        refine Finset.sum_congr rfl fun u hu ↦ by simp [hu]
      rwa [hval] at h
    have hsub := hp_hasSum.sub hfin
    refine hsub.congr_fun fun u ↦ ?_
    by_cases hu : u ∈ S <;> simp [hu]
  have htot := h1.add h2
  have htot_eq : HasSum (fun u : NonemptyWord A ↦ |p u - restrictNormalize p S hS u|)
      (2 * (1 - m)) := by
    have h2m : (1 - m) + (1 - m) = 2 * (1 - m) := by ring
    rw [h2m] at htot
    refine htot.congr_fun fun u ↦ ?_
    have hrn : restrictNormalize p S hS u = if u ∈ S then p u / m else 0 := rfl
    rw [hrn]
    by_cases hu : u ∈ S
    · simp [hu]
    · simp [hu, p.apply_nonneg u]
  rw [l1Dist_eq]
  exact htot_eq.tsum_eq

/-- Membership in the convex hull of geometric distributions (`main.tex:562-565, 810`). -/
def IsFiniteConvexCombGeometric (p : StochasticLanguage A) : Prop :=
  ∃ (k : ℕ) (ws : Fin k → NonemptyWord A) (αs : Fin k → ℝ)
    (hα0 : ∀ i, 0 < αs i) (hα1 : ∀ i, αs i < 1)
    (lam : Fin k → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1),
    p = finiteConvexComb k lam hlam hsum
      (fun i ↦ geometricDist (ws i) (αs i) (hα0 i) (hα1 i))

/-- Characterization of `IsFiniteConvexCombGeometric`. -/
theorem isFiniteConvexCombGeometric_iff {p : StochasticLanguage A} :
    IsFiniteConvexCombGeometric p ↔
      ∃ (k : ℕ) (ws : Fin k → NonemptyWord A) (αs : Fin k → ℝ)
        (hα0 : ∀ i, 0 < αs i) (hα1 : ∀ i, αs i < 1)
        (lam : Fin k → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1),
        p = finiteConvexComb k lam hlam hsum
          (fun i ↦ geometricDist (ws i) (αs i) (hα0 i) (hα1 i)) :=
  Iff.rfl

/-- **Theorem (`thm:universal-sup-approx`, `main.tex:562-581`)**: finite convex combinations of
geometric distributions are dense in `Stoch(Σ)` with respect to the `ℓ₁` norm. -/
theorem universal_approximation_l1 (p : StochasticLanguage A) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : StochasticLanguage A, IsFiniteConvexCombGeometric q ∧ l1Dist p q < ε := by
  classical
  let η : ℝ := min (1 / 2) (ε / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_eps : η ≤ ε / 4 := min_le_right _ _
  have hev : ∀ᶠ S : Finset (NonemptyWord A) in atTop, 1 - η < ∑ w ∈ S, p w :=
    p.hasSum_one.eventually (Ioi_mem_nhds (by linarith))
  rcases hev.exists with ⟨S, hS_gt⟩
  have hS_pos : 0 < ∑ w ∈ S, p w := by linarith
  let pS : StochasticLanguage A := restrictNormalize p S hS_pos
  have hpS_err : l1Dist p pS < ε / 2 := by
    rw [l1Dist_restrictNormalize]
    linarith
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let ws : Fin S.card → NonemptyWord A := fun i ↦ (eS i).1
  let lam : Fin S.card → ℝ := fun i ↦ pS (ws i)
  have hlam : ∀ i, 0 ≤ lam i := fun i ↦ pS.nonneg (ws i)
  have hsum_lam : ∑ i : Fin S.card, lam i = 1 := by
    have h1 : ∑ i : Fin S.card, lam i = ∑ u : S, pS u.1 := Equiv.sum_comp eS (fun u : S ↦ pS u.1)
    rw [h1, Finset.sum_coe_sort S (fun u ↦ pS u)]
    have h2 : ∑ u ∈ S, pS u = ∑ u ∈ S, p u / (∑ w ∈ S, p w) :=
      Finset.sum_congr rfl fun u hu ↦ by
        rw [StochasticLanguage.apply_eq_prob]
        simp [pS, restrictNormalize, hu]
    rw [h2, ← Finset.sum_div, div_self hS_pos.ne']
  have hpS_eq_dirac :
      pS = finiteConvexComb S.card lam hlam hsum_lam (fun i ↦ diracDist (ws i)) := by
    ext u
    rw [← StochasticLanguage.apply_eq_prob, ← StochasticLanguage.apply_eq_prob,
      finiteConvexComb_apply]
    have h1 : ∑ i : Fin S.card, lam i * diracDist (ws i) u =
        ∑ v : S, pS v.1 * diracDist v.1 u :=
      Equiv.sum_comp eS (fun v : S ↦ pS v.1 * diracDist v.1 u)
    rw [h1, Finset.sum_coe_sort S (fun v ↦ pS v * diracDist v u)]
    have hsupp : ∀ w, w ∉ S → pS w = 0 := fun w hw ↦ by
      rw [StochasticLanguage.apply_eq_prob]
      simp [pS, restrictNormalize, hw]
    exact (finiteSupport_eq_convexCombination_dirac pS S hsupp).2.2 u
  let α : ℝ := max (1 / 2) (1 - ε / 8)
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hα1 : α < 1 := max_lt (by norm_num) (by linarith)
  let q : StochasticLanguage A :=
    finiteConvexComb S.card lam hlam hsum_lam (fun i ↦ geometricDist (ws i) α hα0 hα1)
  refine ⟨q, ⟨S.card, ws, fun _ ↦ α, fun _ ↦ hα0, fun _ ↦ hα1, lam, hlam, hsum_lam, rfl⟩, ?_⟩
  have hq_err : l1Dist pS q ≤ ε / 4 := by
    conv_lhs => rw [hpS_eq_dirac]
    calc l1Dist (finiteConvexComb S.card lam hlam hsum_lam (fun i ↦ diracDist (ws i))) q
        ≤ ∑ i : Fin S.card, lam i * l1Dist (diracDist (ws i)) (geometricDist (ws i) α hα0 hα1) :=
          l1Dist_finiteConvexComb_le _ _ _ _ _ _
      _ = ∑ i : Fin S.card, lam i * (2 * (1 - α)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [l1Dist_dirac_geometric]
      _ = (∑ i : Fin S.card, lam i) * (2 * (1 - α)) := (Finset.sum_mul _ _ _).symm
      _ = 2 * (1 - α) := by rw [hsum_lam, one_mul]
      _ ≤ ε / 4 := by
          have : 1 - ε / 8 ≤ α := le_max_right _ _
          linarith
  calc l1Dist p q ≤ l1Dist p pS + l1Dist pS q := l1Dist_triangle p pS q
    _ < ε / 2 + ε / 4 := by linarith
    _ < ε := by linarith

/-- Corollary (`main.tex:583`): finite convex combinations of geometric distributions are dense in
`Stoch(Σ)` with respect to the `ℓ_∞` norm. -/
theorem universal_approximation_linfty (p : StochasticLanguage A) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : StochasticLanguage A, IsFiniteConvexCombGeometric q ∧ linftyDist p q < ε := by
  rcases universal_approximation_l1 p hε with ⟨q, hq, hlt⟩
  exact ⟨q, hq, lt_of_le_of_lt (linftyDist_le_l1Dist p q) hlt⟩

end DiracAndUniversalApproximation

section RefutationOfKLDensity

/-- Every Dirac distribution `δ_w` is sub-exponential (`def:subexp`). -/
theorem diracDist_isSubexponential {A : Type*} (w : NonemptyWord A) :
    IsSubexponentialDist (diracDist w) := by
  rw [isSubexponentialDist_iff]
  refine ⟨Real.exp (w.length : ℝ), Real.exp_pos _, 1, one_pos, fun t _ ↦ ?_⟩
  by_cases htw : t ≤ (w.length : ℝ)
  · have htail : tailMassGe (diracDist w) t = 1 := by
      rw [tailMassGe_eq]
      have heq : (fun u : NonemptyWord A ↦ if t ≤ (u.length : ℝ) then diracDist w u else 0) =
          diracDist w := by
        ext u
        by_cases hu : u = w
        · subst hu; simp [htw]
        · simp [diracDist_of_ne hu]
      rw [heq]
      exact (diracDist w).hasSum_one.tsum_eq
    rw [htail, div_one, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  · have htail : tailMassGe (diracDist w) t = 0 := by
      rw [tailMassGe_eq]
      have hzero : ∀ u : NonemptyWord A, (if t ≤ (u.length : ℝ) then diracDist w u else 0) = 0 := by
        intro u
        by_cases hu : u = w
        · subst hu; simp [htw]
        · simp [diracDist_of_ne hu]
      simp [hzero]
    rw [htail]
    positivity

/-- Full-support sub-exponential distribution `w ↦ (2 |A|)^{-|w|}` over any finite nonempty
alphabet `A`. -/
noncomputable def uniformGeomDist {A : Type*} [Fintype A] [Nonempty A] :
    StochasticLanguage A where
  prob w := ((2 * (Fintype.card A : ℝ))⁻¹) ^ w.length
  nonneg w := by
    have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  hasSum_one := by
    have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have hnn : ∀ w : NonemptyWord A, 0 ≤ ((2 * (Fintype.card A : ℝ))⁻¹) ^ w.length := fun w ↦ by
      positivity
    rw [hasSum_nonemptyWord_iff_sigma hnn]
    have hslice : ∀ n : ℕ,
        ∑ v : Fin (n + 1) → A, ((2 * (Fintype.card A : ℝ))⁻¹) ^ (NonemptyWord.ofFn v).length =
          (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      simp only [NonemptyWord.length_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      rw [← mul_pow]
      congr 1
      field_simp
    simp_rw [hslice]
    have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [hval] at hgeom
    exact hgeom.congr_fun fun n ↦ by rw [pow_succ']

/-- Pointwise formula for `uniformGeomDist`. -/
theorem uniformGeomDist_apply {A : Type*} [Fintype A] [Nonempty A] (w : NonemptyWord A) :
    uniformGeomDist w = ((2 * (Fintype.card A : ℝ))⁻¹) ^ w.length := by rfl

/-- `uniformGeomDist` assigns strictly positive probability to every word `w ∈ A⁺`. -/
theorem uniformGeomDist_pos {A : Type*} [Fintype A] [Nonempty A] (w : NonemptyWord A) :
    0 < uniformGeomDist w := by
  rw [uniformGeomDist_apply w]
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  positivity

/-- `uniformGeomDist` is sub-exponential (`def:subexp`, `main.tex:761-767`), with `c = 4` and
`K = (log 2)⁻¹`. -/
theorem uniformGeomDist_isSubexponential {A : Type*} [Fintype A] [Nonempty A] :
    IsSubexponentialDist (uniformGeomDist (A := A)) := by
  rw [isSubexponentialDist_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4, by norm_num, (Real.log 2)⁻¹, inv_pos.mpr hlog2, fun t ht ↦ ?_⟩
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  let m : ℕ := Nat.floor t
  have hm_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  have htail_le : tailMassGe (uniformGeomDist (A := A)) t ≤ 2 * (1 / 2 : ℝ) ^ m := by
    have hsum_ge : HasSum (fun n : ℕ ↦ if t ≤ ((n + 1 : ℕ) : ℝ) then (1 / 2 : ℝ) ^ (n + 1) else 0)
        (tailMassGe (uniformGeomDist (A := A)) t) := by
      have hnn : ∀ w : NonemptyWord A,
          0 ≤ (if t ≤ (w.length : ℝ) then uniformGeomDist w else 0) :=
        fun w ↦ by split_ifs <;> [exact uniformGeomDist.nonneg w; exact le_rfl]
      rw [tailMassGe_eq]
      have h := (hasSum_nonemptyWord_iff_sigma hnn).mp
        (summable_tailMassGe (uniformGeomDist (A := A)) t).hasSum
      refine h.congr_fun fun n ↦ ?_
      simp only [NonemptyWord.length_ofFn, uniformGeomDist_apply]
      split_ifs with hle
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
        congr 1
        field_simp
      · simp
    have hdom : HasSum (fun n : ℕ ↦ if m ≤ n + 1 then (1 / 2 : ℝ) ^ (n + 1) else 0)
        (if m = 0 then 1 else (1 / 2 : ℝ) ^ (m - 1)) := by
      cases m with
      | zero =>
        simp only [Nat.zero_le, ↓reduceIte]
        have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
        have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
        rw [hval] at hgeom
        exact hgeom.congr_fun fun n ↦ by rw [pow_succ']
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hsum_drop : ∑ i ∈ Finset.range m',
            (if m' + 1 ≤ i + 1 then (1 / 2 : ℝ) ^ (i + 1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hilt : i < m' := Finset.mem_range.mp hi
          simp [show ¬ m' + 1 ≤ i + 1 by omega]
        have htail_hasSum : HasSum
            (fun n : ℕ ↦ if m' + 1 ≤ (n + m') + 1 then (1 / 2 : ℝ) ^ ((n + m') + 1) else 0)
            ((1 / 2 : ℝ) ^ m' - ∑ i ∈ Finset.range m',
              if m' + 1 ≤ i + 1 then (1 / 2 : ℝ) ^ (i + 1) else 0) := by
          rw [hsum_drop, sub_zero]
          have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ (m' + 1))
          have hval : (1 / 2 : ℝ) ^ (m' + 1) * (1 - 1 / 2)⁻¹ = (1 / 2 : ℝ) ^ m' := by
            rw [pow_succ]; ring
          rw [hval] at hgeom
          exact hgeom.congr_fun fun n ↦ by
            simp only [show m' + 1 ≤ n + m' + 1 by omega, ↓reduceIte]
            rw [← pow_add]; congr 1; omega
        exact (hasSum_nat_add_iff' m').mp htail_hasSum
    have hle_pt : ∀ n : ℕ,
        (if t ≤ ((n + 1 : ℕ) : ℝ) then (1 / 2 : ℝ) ^ (n + 1) else 0) ≤
          if m ≤ n + 1 then (1 / 2 : ℝ) ^ (n + 1) else 0 := by
      intro n
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hm_le : (m : ℝ) ≤ t := Nat.floor_le ht
        have : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := hm_le.trans h1
        exact h2 (Nat.cast_le.mp this)
      · positivity
      · exact le_rfl
    have hcmp : tailMassGe (uniformGeomDist (A := A)) t ≤
        (if m = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (m - 1)) := by
      rw [← hsum_ge.tsum_eq, ← hdom.tsum_eq]
      exact hsum_ge.summable.tsum_le_tsum hle_pt hdom.summable
    have hbound : (if m = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (m - 1)) ≤ 2 * (1 / 2 : ℝ) ^ m := by
      cases m with
      | zero => norm_num
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
        linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) m']
    exact hcmp.trans hbound
  have hexp_eq : (1 / 2 : ℝ) ^ m = Real.exp (-(m : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      one_div, inv_pow]
  have hpow_le : (1 / 2 : ℝ) ^ m ≤ 2 * Real.exp (-t / (Real.log 2)⁻¹) := by
    rw [hexp_eq, div_inv_eq_mul]
    have h2eq : (2 : ℝ) * Real.exp (-t * Real.log 2) = Real.exp ((1 - t) * Real.log 2) := by
      have : (1 - t) * Real.log 2 = Real.log 2 + (-t * Real.log 2) := by ring
      rw [this, Real.exp_add, Real.exp_log (by norm_num)]
    rw [h2eq]
    apply Real.exp_le_exp.mpr
    have : -(m : ℝ) ≤ 1 - t := by linarith
    exact mul_le_mul_of_nonneg_right this hlog2.le
  linarith

/-- Any single geometric distribution puts positive mass on at most one word of any fixed
length `n`. -/
private lemma geometricDist_unique_of_length {A : Type*} (w : NonemptyWord A) (α : ℝ)
    (h0 : 0 < α) (h1 : α < 1) {u₁ u₂ : NonemptyWord A}
    (h₁ : geometricDist w α h0 h1 u₁ ≠ 0) (h₂ : geometricDist w α h0 h1 u₂ ≠ 0)
    (hlen : u₁.length = u₂.length) : u₁ = u₂ := by
  have hex₁ : ∃ k₁ : ℕ, u₁ = w.powSucc k₁ := by
    by_contra h; exact h₁ (geometricDist_of_not_powSucc w α h0 h1 h)
  have hex₂ : ∃ k₂ : ℕ, u₂ = w.powSucc k₂ := by
    by_contra h; exact h₂ (geometricDist_of_not_powSucc w α h0 h1 h)
  rcases hex₁ with ⟨k₁, rfl⟩
  rcases hex₂ with ⟨k₂, rfl⟩
  simp only [NonemptyWord.length_powSucc] at hlen
  have hk : k₁ + 1 = k₂ + 1 := Nat.eq_of_mul_eq_mul_right w.length_pos hlen
  have hk' : k₁ = k₂ := Nat.succ.inj hk
  rw [hk']

/-- Every finite convex combination of `k` geometric distributions assigns positive probability to
at most `k` words of any given length `n + 1`. -/
theorem card_support_len_finiteConvexCombGeometric_le {A : Type*}
    (k : ℕ) (ws : Fin k → NonemptyWord A) (αs : Fin k → ℝ)
    (hα0 : ∀ i, 0 < αs i) (hα1 : ∀ i, αs i < 1)
    (lam : Fin k → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) (n : ℕ)
    (S : Finset (Fin (n + 1) → A))
    (hS : ∀ v ∈ S, finiteConvexComb k lam hlam hsum
      (fun i ↦ geometricDist (ws i) (αs i) (hα0 i) (hα1 i)) (NonemptyWord.ofFn v) ≠ 0) :
    S.card ≤ k := by
  classical
  let q := finiteConvexComb k lam hlam hsum
    (fun i ↦ geometricDist (ws i) (αs i) (hα0 i) (hα1 i))
  let S_i : Fin k → Finset (Fin (n + 1) → A) := fun i ↦
    S.filter fun v : Fin (n + 1) → A ↦
      geometricDist (ws i) (αs i) (hα0 i) (hα1 i) (NonemptyWord.ofFn v) ≠ 0
  have hsub : S ⊆ Finset.univ.biUnion S_i := by
    intro v hv
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_i, Finset.mem_filter]
    by_contra hall
    push Not at hall
    apply hS v hv
    simp only [finiteConvexComb_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hall i hv, mul_zero]
  have hcard_i : ∀ i : Fin k, (S_i i).card ≤ 1 := by
    intro i
    rw [Finset.card_le_one]
    intro v₁ hv₁ v₂ hv₂
    simp only [S_i, Finset.mem_filter] at hv₁ hv₂
    have heq := geometricDist_unique_of_length (ws i) (αs i) (hα0 i) (hα1 i) hv₁.2 hv₂.2
      (by simp [NonemptyWord.length_ofFn])
    have hl : List.ofFn v₁ = List.ofFn v₂ := congrArg NonemptyWord.toList heq
    exact List.ofFn_injective hl
  calc S.card
      ≤ (Finset.univ.biUnion S_i).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin k, (S_i i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ hcard_i i
    _ = k := by simp

/-- **Refutation of Lemma `thrm:app:kl` (`main.tex:808-824`), forward KL**:
over every finite alphabet `A` with at least two symbols (`[Nontrivial A]`), the sub-exponential
distribution `uniformGeomDist` has infinite forward KL divergence `D_KL(uniformGeomDist ‖ q) = ∞`
to *every* finite convex combination `q` of geometric distributions. -/
theorem not_kl_dense_geometric_of_nontrivial {A : Type*} [Fintype A] [Nontrivial A] :
    ∀ q : StochasticLanguage A, IsFiniteConvexCombGeometric q →
      klDivergence (uniformGeomDist (A := A)) q = ⊤ := by
  classical
  rintro q ⟨k, ws, αs, hα0, hα1, lam, hlam, hsum, rfl⟩
  have hcardA : 2 ≤ Fintype.card A := Fintype.one_lt_card
  have hpow : k < (Fintype.card A) ^ (k + 1) := by
    calc k < 2 ^ (k + 1) := lt_trans (Nat.lt_succ_self k) (Nat.lt_two_pow_self)
      _ ≤ (Fintype.card A) ^ (k + 1) := Nat.pow_le_pow_left hcardA (k + 1)
  set supp := Finset.univ.filter fun v : Fin (k + 1) → A ↦
    finiteConvexComb k lam hlam hsum
      (fun i ↦ geometricDist (ws i) (αs i) (hα0 i) (hα1 i)) (NonemptyWord.ofFn v) ≠ 0
  have hsupp_lt : supp.card < (Finset.univ : Finset (Fin (k + 1) → A)).card := by
    have hle : supp.card ≤ k :=
      card_support_len_finiteConvexCombGeometric_le k ws αs hα0 hα1 lam hlam hsum k supp
        fun v hv ↦ (Finset.mem_filter.mp hv).2
    have huniv : (Finset.univ : Finset (Fin (k + 1) → A)).card = (Fintype.card A) ^ (k + 1) := by
      simp
    omega
  have hne : (Finset.univ \ supp).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin (k + 1) → A)) ⊆ supp :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  rcases hne with ⟨v, hv⟩
  rw [Finset.mem_sdiff] at hv
  have hq0 : finiteConvexComb k lam hlam hsum
      (fun i ↦ geometricDist (ws i) (αs i) (hα0 i) (hα1 i)) (NonemptyWord.ofFn v) = 0 := by
    by_contra hne0
    exact hv.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne0⟩)
  exact klDivergence_eq_top_of_pos_of_zero (uniformGeomDist_pos (NonemptyWord.ofFn v)) hq0

/-- Explicit negation of the density claim in Lemma `thrm:app:kl` (`main.tex:808-811`) under
forward KL divergence on every finite alphabet with `|Σ| ≥ 2`. -/
theorem refutation_thrm_app_kl_forward {A : Type*} [Finite A] [Nontrivial A] :
    ¬ (∀ D : StochasticLanguage A, IsSubexponentialDist D →
        ∀ ε : ℝ, 0 < ε → ∃ q : StochasticLanguage A,
          IsFiniteConvexCombGeometric q ∧ klDivergence D q < ENNReal.ofReal ε) := by
  have : Fintype A := Fintype.ofFinite A
  intro hclaim
  rcases hclaim (uniformGeomDist (A := A)) uniformGeomDist_isSubexponential 1 one_pos with
    ⟨q, hq, hlt⟩
  rw [not_kl_dense_geometric_of_nontrivial q hq] at hlt
  exact not_top_lt hlt

/-- **Refutation of Lemma `thrm:app:kl` (`main.tex:808-824`), reverse KL**:
even over a unary alphabet (`|Σ| = 1`), every finite convex combination `q` of geometric
distributions has infinite support and therefore infinite reverse KL divergence
`D_KL(q ‖ δ_w) = ∞` to every Dirac distribution `δ_w` (which is sub-exponential). -/
theorem not_reverse_kl_dense_geometric {A : Type*} [Countable A] (w : NonemptyWord A) :
    ∀ q : StochasticLanguage A, IsFiniteConvexCombGeometric q →
      klDivergence q (diracDist w) = ⊤ := by
  rintro q ⟨k, ws, αs, hα0, hα1, lam, hlam, hsum, rfl⟩
  have hex_i : ∃ i : Fin k, 0 < lam i := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : Fin k, lam i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hlam i)
    linarith
  rcases hex_i with ⟨i₀, hi₀⟩
  let u : NonemptyWord A := (ws i₀).powSucc w.length
  have hu_ne : u ≠ w := by
    intro heq
    have hlen := congrArg NonemptyWord.length heq
    simp only [u, NonemptyWord.length_powSucc] at hlen
    have hpos := (ws i₀).length_pos
    nlinarith
  have hpos_q : 0 < finiteConvexComb k lam hlam hsum
      (fun i ↦ geometricDist (ws i) (αs i) (hα0 i) (hα1 i)) u := by
    rw [finiteConvexComb_apply]
    have hle : lam i₀ * geometricDist (ws i₀) (αs i₀) (hα0 i₀) (hα1 i₀) u ≤
        ∑ i : Fin k, lam i * geometricDist (ws i) (αs i) (hα0 i) (hα1 i) u :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hlam i) ((geometricDist _ _ _ _).nonneg u))
        (Finset.mem_univ i₀)
    have hterm_pos : 0 < lam i₀ * geometricDist (ws i₀) (αs i₀) (hα0 i₀) (hα1 i₀) u := by
      rw [geometricDist_powSucc]
      exact mul_pos hi₀ (mul_pos (hα0 i₀) (pow_pos (by linarith [hα1 i₀]) _))
    exact lt_of_lt_of_le hterm_pos hle
  exact klDivergence_eq_top_of_pos_of_zero hpos_q (diracDist_of_ne hu_ne)

/-- Non-vacuity witness for the refutation of `thrm:app:kl`: on `A = Bool`, both the target class
`IsSubexponentialDist` and the approximant class `IsFiniteConvexCombGeometric` are inhabited, yet
their forward KL distance is identically `∞`. -/
theorem refutation_thrm_app_kl_nonvacuous :
    ∃ (D q : StochasticLanguage Bool),
      IsSubexponentialDist D ∧ IsFiniteConvexCombGeometric q ∧ klDivergence D q = ⊤ := by
  let q : StochasticLanguage Bool :=
    geometricDist (NonemptyWord.singleton true) (1 / 2) (by norm_num) (by norm_num)
  have hq : IsFiniteConvexCombGeometric q :=
    ⟨1, fun _ ↦ NonemptyWord.singleton true, fun _ ↦ 1 / 2, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ 1, fun _ ↦ by norm_num, by simp,
      by
        ext u
        rw [← StochasticLanguage.apply_eq_prob, ← StochasticLanguage.apply_eq_prob,
          finiteConvexComb_apply]
        simp [q]⟩
  exact ⟨uniformGeomDist, q, uniformGeomDist_isSubexponential, hq,
    not_kl_dense_geometric_of_nontrivial q hq⟩

end RefutationOfKLDensity

end

end Papers.arxiv_2508_03826
