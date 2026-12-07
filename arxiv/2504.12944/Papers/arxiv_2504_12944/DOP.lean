module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Fairley, Rob Shone, Peter Jacko,
   Jefferson Huang, "A Bi-Objective Markov Decision Process Design approach to redundancy
   allocation with dynamic maintenance for a parallel system", arXiv:2504.12944 (v2),
   https://arxiv.org/abs/2504.12944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2504_12944.Dynamics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Design-Only Problem (BO-DOP, `ε`-`δ`-DOP, `ε`-`δ`-DOP-G, and F-DOP)

This module formalizes the static Bi-Objective Design-Only Problem (`BO-DOP`) in both binary
(`x_{ij} ∈ {0, 1}` with symmetry breaking) and general-integer (`x_i ∈ ℕ`) representations, the
augmented `ε`-`δ`-DOP and `ε`-`δ`-DOP-G formulations, the Failure Design-Only Problem (`F-DOP`),
and the exact equivalence between the binary and general-integer formulations.

## Main declarations

* `Papers.arxiv_2504_12944.binVal`, `Papers.arxiv_2504_12944.dopCopyCount`,
  `Papers.arxiv_2504_12944.IsDOPSymmetryBroken`, `Papers.arxiv_2504_12944.dopCanonicalBin`,
  `Papers.arxiv_2504_12944.dopCanonicalBin_dopCopyCount`: binary design encoding and symmetry
  breaking.
* `Papers.arxiv_2504_12944.bodopOpObjBin`, `Papers.arxiv_2504_12944.bodopFailObjBin`,
  `Papers.arxiv_2504_12944.bodopBiObjBin`, `Papers.arxiv_2504_12944.bodopOpObjInt`,
  `Papers.arxiv_2504_12944.bodopFailObjInt`, `Papers.arxiv_2504_12944.bodopBiObjInt`:
  binary and general-integer BO-DOP objectives.
* `Papers.arxiv_2504_12944.dopLastUsageCost`, `Papers.arxiv_2504_12944.edopGObj`,
  `Papers.arxiv_2504_12944.edopObjBin`, `Papers.arxiv_2504_12944.fdopObj`,
  `Papers.arxiv_2504_12944.IsEDOPGFeasible`, `Papers.arxiv_2504_12944.IsEDOPBinFeasible`:
  augmented `ε`-`δ`-DOP / `ε`-`δ`-DOP-G / `F-DOP` objectives and feasibility predicates.
* `Papers.arxiv_2504_12944.exp_fdopObj`, `Papers.arxiv_2504_12944.fdopObj_le_iff`,
  `Papers.arxiv_2504_12944.bodopFailObjBin_eq_bodopFailObjInt`,
  `Papers.arxiv_2504_12944.bodopOpObjBin_eq_bodopOpObjInt`,
  `Papers.arxiv_2504_12944.edopObjBin_eq_edopGObj`: exact order-isomorphism of `F-DOP` and
  exact equivalence between binary and general-integer objectives.

## Source correspondence

Corresponds to Section 3.3 (`\label{paper1:methodology:dop}`, Eqs. 14–18 and F-DOP) and Appendix
B.1 (`\label{sec:supp3:bound}`, Eqs. 23–26) of `arXiv:2504.12944v2`
(`main_short.tex`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2504_12944

/-! ### 1. Binary Design Encoding and Symmetry Breaking -/

/-- Real `{0, 1}` indicator associated with a Boolean design variable. -/
def binVal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Definitional equality for `binVal`. -/
lemma binVal_def (b : Bool) : binVal b = if b then 1 else 0 := by
  dsimp only [binVal]

@[simp] lemma binVal_true : binVal true = 1 := by simp [binVal_def]

@[simp] lemma binVal_false : binVal false = 0 := by simp [binVal_def]

lemma binVal_nonneg (b : Bool) : 0 ≤ binVal b := by cases b <;> simp

lemma binVal_le_one (b : Bool) : binVal b ≤ 1 := by cases b <;> simp

/-- Integer copy count induced by a binary design matrix `x`. -/
def dopCopyCount {N : ℕ} {M : Fin N → ℕ}
    (x : (i : Fin N) → Fin (M i) → Bool) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin (M i) ↦ x i j = true).card

/-- Definitional equality for `dopCopyCount`. -/
lemma dopCopyCount_def {N : ℕ} {M : Fin N → ℕ}
    (x : (i : Fin N) → Fin (M i) → Bool) :
    dopCopyCount x = fun i ↦ (Finset.univ.filter fun j : Fin (M i) ↦ x i j = true).card := by
  funext i; dsimp only [dopCopyCount]

@[simp] lemma dopCopyCount_apply {N : ℕ} {M : Fin N → ℕ}
    (x : (i : Fin N) → Fin (M i) → Bool) (i : Fin N) :
    dopCopyCount x i = (Finset.univ.filter fun j : Fin (M i) ↦ x i j = true).card := by
  dsimp only [dopCopyCount]

lemma dopCopyCount_le {N : ℕ} {M : Fin N → ℕ}
    (x : (i : Fin N) → Fin (M i) → Bool) (i : Fin N) :
    dopCopyCount x i ≤ M i :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin (M i))

/-- Symmetry-breaking predicate on binary designs: installing copy `j + 1` requires installing
copy `j`. -/
def IsDOPSymmetryBroken {N : ℕ} {M : Fin N → ℕ}
    (x : (i : Fin N) → Fin (M i) → Bool) : Prop :=
  ∀ (i : Fin N) (j : Fin (M i)) (hj : j.val + 1 < M i),
    x i ⟨j.val + 1, hj⟩ = true → x i j = true

/-- Definitional equality for `IsDOPSymmetryBroken`. -/
lemma isDOPSymmetryBroken_def {N : ℕ} {M : Fin N → ℕ}
    (x : (i : Fin N) → Fin (M i) → Bool) :
    IsDOPSymmetryBroken x =
      (∀ (i : Fin N) (j : Fin (M i)) (hj : j.val + 1 < M i),
        x i ⟨j.val + 1, hj⟩ = true → x i j = true) := by
  dsimp only [IsDOPSymmetryBroken]

@[simp] lemma isDOPSymmetryBroken_iff {N : ℕ} {M : Fin N → ℕ}
    {x : (i : Fin N) → Fin (M i) → Bool} :
    IsDOPSymmetryBroken x ↔
      ∀ (i : Fin N) (j : Fin (M i)) (hj : j.val + 1 < M i),
        x i ⟨j.val + 1, hj⟩ = true → x i j = true := by
  rw [isDOPSymmetryBroken_def]

/-- Canonical symmetry-broken binary design associated with integer copy counts `d`. -/
def dopCanonicalBin {N : ℕ} {M : Fin N → ℕ} (d : Fin N → ℕ) :
    (i : Fin N) → Fin (M i) → Bool :=
  fun i j ↦ decide (j.val < d i)

@[simp] lemma dopCanonicalBin_apply {N : ℕ} {M : Fin N → ℕ} (d : Fin N → ℕ)
    (i : Fin N) (j : Fin (M i)) :
    dopCanonicalBin (M := M) d i j = decide (j.val < d i) := by
  dsimp only [dopCanonicalBin]

lemma isDOPSymmetryBroken_dopCanonicalBin {N : ℕ} {M : Fin N → ℕ} (d : Fin N → ℕ) :
    IsDOPSymmetryBroken (dopCanonicalBin (M := M) d) := by
  rw [isDOPSymmetryBroken_iff]
  intro i j hj hsucc
  simp only [dopCanonicalBin_apply, decide_eq_true_eq] at hsucc ⊢
  omega

lemma dopCopyCount_dopCanonicalBin {N : ℕ} {M : Fin N → ℕ} {d : Fin N → ℕ}
    (hd : ∀ i, d i ≤ M i) :
    dopCopyCount (dopCanonicalBin (M := M) d) = d := by
  funext i
  rw [dopCopyCount_apply]
  refine (Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_).trans (Finset.card_range (d i))
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dopCanonicalBin_apply,
      decide_eq_true_eq] at hj
    exact Finset.mem_range.mpr hj
  · intro j₁ _ j₂ _ heq; exact Fin.ext heq
  · intro k hk
    have hklt : k < d i := Finset.mem_range.mp hk
    exact ⟨⟨k, lt_of_lt_of_le hklt (hd i)⟩, by simp [hklt], rfl⟩

private lemma downward_of_isDOPSymmetryBroken {N : ℕ} {M : Fin N → ℕ}
    {x : (i : Fin N) → Fin (M i) → Bool} (hx : IsDOPSymmetryBroken x)
    (i : Fin N) {a b : ℕ} (hb : b < M i) (hab : a ≤ b) (hxb : x i ⟨b, hb⟩ = true) :
    x i ⟨a, lt_of_le_of_lt hab hb⟩ = true := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact hxb
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hxb
    · have hm : m < M i := by omega
      exact ih hm (Nat.lt_succ_iff.mp hlt) (hx i ⟨m, hm⟩ hb hxb)

/-- Every symmetry-broken binary design coincides with `dopCanonicalBin (dopCopyCount x)`. -/
theorem dopCanonicalBin_dopCopyCount {N : ℕ} {M : Fin N → ℕ}
    {x : (i : Fin N) → Fin (M i) → Bool} (hx : IsDOPSymmetryBroken x) :
    dopCanonicalBin (M := M) (dopCopyCount x) = x := by
  funext i j
  rw [dopCanonicalBin_apply, dopCopyCount_apply]
  by_cases hxj : x i j = true
  · rw [hxj, decide_eq_true_eq]
    have hsub :
        (Finset.univ.filter fun k : Fin (M i) ↦ k.val ≤ j.val) ⊆
          Finset.univ.filter fun k : Fin (M i) ↦ x i k = true := fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact downward_of_isDOPSymmetryBroken hx i j.isLt hk hxj
    have hcard :
        (Finset.univ.filter fun k : Fin (M i) ↦ k.val ≤ j.val).card = j.val + 1 := by
      refine (Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_).trans (Finset.card_range (j.val + 1))
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ _ k₂ _ heq; exact Fin.ext heq
      · intro m hm
        have hmlt : m < j.val + 1 := Finset.mem_range.mp hm
        refine ⟨⟨m, lt_of_lt_of_le hmlt j.isLt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    have hle := Finset.card_le_card hsub
    omega
  · have hxf : x i j = false := Bool.eq_false_iff.mpr hxj
    rw [hxf, decide_eq_false_iff_not, not_lt]
    have hsub :
        (Finset.univ.filter fun k : Fin (M i) ↦ x i k = true) ⊆
          Finset.univ.filter fun k : Fin (M i) ↦ k.val < j.val := fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hge
      exact hxj (downward_of_isDOPSymmetryBroken hx i k.isLt (by omega) hk)
    have hcard :
        (Finset.univ.filter fun k : Fin (M i) ↦ k.val < j.val).card = j.val := by
      refine (Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_).trans (Finset.card_range j.val)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr hk
      · intro k₁ _ k₂ _ heq; exact Fin.ext heq
      · intro m hm
        have hmlt : m < j.val := Finset.mem_range.mp hm
        refine ⟨⟨m, lt_trans hmlt j.isLt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hmlt
    exact (Finset.card_le_card hsub).trans_eq hcard

/-! ### 2. BO-DOP, `ε`-`δ`-DOP, `ε`-`δ`-DOP-G, and F-DOP Objectives -/

/-- Operational cost objective `g^o_DOP(x)` for a binary design `x`. -/
noncomputable def bodopOpObjBin {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin (P.copies i),
    P.repairCost i * fullyActiveFailProb P i * binVal (x i j)) +
  (∑ i : Fin N, ∑ j : Fin (P.copies i),
    P.usageCost i * fullyActiveProb P i * binVal (x i j) *
      (∏ k ∈ Finset.univ.filter (· < i),
        ∏ l : Fin (P.copies k), (1 - fullyActiveProb P k * binVal (x k l))) *
      (∏ l ∈ Finset.univ.filter (· < j), (1 - fullyActiveProb P i * binVal (x i l))))

/-- Definitional equality for `bodopOpObjBin`. -/
lemma bodopOpObjBin_def {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    bodopOpObjBin P x =
      (∑ i : Fin N, ∑ j : Fin (P.copies i),
        P.repairCost i * fullyActiveFailProb P i * binVal (x i j)) +
      (∑ i : Fin N, ∑ j : Fin (P.copies i),
        P.usageCost i * fullyActiveProb P i * binVal (x i j) *
          (∏ k ∈ Finset.univ.filter (· < i),
            ∏ l : Fin (P.copies k), (1 - fullyActiveProb P k * binVal (x k l))) *
          (∏ l ∈ Finset.univ.filter (· < j),
            (1 - fullyActiveProb P i * binVal (x i l)))) := by
  dsimp only [bodopOpObjBin]

/-- System failure probability objective `g^f_DOP(x)` for a binary design `x`. -/
noncomputable def bodopFailObjBin {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin (P.copies i), (1 - fullyActiveProb P i * binVal (x i j))

/-- Definitional equality for `bodopFailObjBin`. -/
lemma bodopFailObjBin_def {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    bodopFailObjBin P x =
      ∏ i : Fin N, ∏ j : Fin (P.copies i), (1 - fullyActiveProb P i * binVal (x i j)) := by
  dsimp only [bodopFailObjBin]

/-- Bi-objective vector `(g^o_DOP(x), g^f_DOP(x))` for a binary design `x`. -/
noncomputable def bodopBiObjBin {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) : Fin 2 → ℝ :=
  ![bodopOpObjBin P x, bodopFailObjBin P x]

/-- Definitional equality for `bodopBiObjBin`. -/
lemma bodopBiObjBin_def {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    bodopBiObjBin P x = ![bodopOpObjBin P x, bodopFailObjBin P x] := by
  dsimp only [bodopBiObjBin]

@[simp] lemma bodopBiObjBin_zero {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    bodopBiObjBin P x 0 = bodopOpObjBin P x := by simp [bodopBiObjBin_def]

@[simp] lemma bodopBiObjBin_one {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    bodopBiObjBin P x 1 = bodopFailObjBin P x := by simp [bodopBiObjBin_def]

/-- Operational cost objective `g^o_DOP(x)` for a general-integer design `x : Fin N → ℕ`. -/
noncomputable def bodopOpObjInt {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) : ℝ :=
  (∑ i : Fin N, P.repairCost i * fullyActiveFailProb P i * (x i : ℝ)) +
  (∑ i : Fin N, P.usageCost i * (1 - fullyActiveFailProb P i ^ x i) *
    ∏ k ∈ Finset.univ.filter (· < i), fullyActiveFailProb P k ^ x k)

/-- Definitional equality for `bodopOpObjInt`. -/
lemma bodopOpObjInt_def {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) :
    bodopOpObjInt P x =
      (∑ i : Fin N, P.repairCost i * fullyActiveFailProb P i * (x i : ℝ)) +
      (∑ i : Fin N, P.usageCost i * (1 - fullyActiveFailProb P i ^ x i) *
        ∏ k ∈ Finset.univ.filter (· < i), fullyActiveFailProb P k ^ x k) := by
  dsimp only [bodopOpObjInt]

/-- System failure probability objective `g^f_DOP(x)` for a general-integer design `x`. -/
noncomputable def bodopFailObjInt {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) : ℝ :=
  ∏ i : Fin N, fullyActiveFailProb P i ^ x i

/-- Definitional equality for `bodopFailObjInt`. -/
lemma bodopFailObjInt_def {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) :
    bodopFailObjInt P x = ∏ i : Fin N, fullyActiveFailProb P i ^ x i := by
  dsimp only [bodopFailObjInt]

lemma bodopFailObjInt_pos {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) :
    0 < bodopFailObjInt P x := by
  rw [bodopFailObjInt_def]
  exact Finset.prod_pos fun i _ ↦ pow_pos (fullyActiveFailProb_pos P i) (x i)

/-- Bi-objective vector `(g^o_DOP(x), g^f_DOP(x))` for an integer design `x : Fin N → ℕ`. -/
noncomputable def bodopBiObjInt {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) : Fin 2 → ℝ :=
  ![bodopOpObjInt P x, bodopFailObjInt P x]

/-- Definitional equality for `bodopBiObjInt`. -/
lemma bodopBiObjInt_def {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) :
    bodopBiObjInt P x = ![bodopOpObjInt P x, bodopFailObjInt P x] := by
  dsimp only [bodopBiObjInt]

@[simp] lemma bodopBiObjInt_zero {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) :
    bodopBiObjInt P x 0 = bodopOpObjInt P x := by simp [bodopBiObjInt_def]

@[simp] lemma bodopBiObjInt_one {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) :
    bodopBiObjInt P x 1 = bodopFailObjInt P x := by simp [bodopBiObjInt_def]

/-- Usage cost `c_N` of the final component type when `0 < N` (and `0` when `N = 0`). -/
def dopLastUsageCost {N : ℕ} (P : DMPParams N) : ℝ :=
  if hN : 0 < N then P.usageCost ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ else 0

/-- Definitional equality for `dopLastUsageCost`. -/
lemma dopLastUsageCost_def {N : ℕ} (P : DMPParams N) :
    dopLastUsageCost P =
      if hN : 0 < N then P.usageCost ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ else 0 := by
  dsimp only [dopLastUsageCost]

@[simp] lemma dopLastUsageCost_of_pos {N : ℕ} (P : DMPParams N) (hN : 0 < N) :
    dopLastUsageCost P = P.usageCost ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
  simp [dopLastUsageCost_def, hN]

@[simp] lemma dopLastUsageCost_zero (P : DMPParams 0) : dopLastUsageCost P = 0 := by
  simp [dopLastUsageCost_def]

/-- Augmented single-objective function of `ε`-`δ`-DOP-G for integer copy counts `x`. -/
noncomputable def edopGObj {N : ℕ} (P : DMPParams N) (δ : ℝ) (x : Fin N → ℕ) : ℝ :=
  bodopOpObjInt P x + (1 + δ) * dopLastUsageCost P * bodopFailObjInt P x

/-- Definitional equality for `edopGObj`. -/
lemma edopGObj_def {N : ℕ} (P : DMPParams N) (δ : ℝ) (x : Fin N → ℕ) :
    edopGObj P δ x =
      bodopOpObjInt P x + (1 + δ) * dopLastUsageCost P * bodopFailObjInt P x := by
  dsimp only [edopGObj]

lemma edopGObj_of_pos {N : ℕ} (hN : 0 < N) (P : DMPParams N) (δ : ℝ) (x : Fin N → ℕ) :
    edopGObj P δ x =
      (∑ i : Fin N, P.repairCost i * fullyActiveFailProb P i * (x i : ℝ)) +
      (∑ i : Fin N, P.usageCost i * (1 - fullyActiveFailProb P i ^ x i) *
        ∏ k ∈ Finset.univ.filter (· < i), fullyActiveFailProb P k ^ x k) +
      (1 + δ) * P.usageCost ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ *
        ∏ i : Fin N, fullyActiveFailProb P i ^ x i := by
  rw [edopGObj_def, bodopOpObjInt_def, bodopFailObjInt_def, dopLastUsageCost_of_pos P hN]

/-- Augmented single-objective function of `ε`-`δ`-DOP for a binary design `x`. -/
noncomputable def edopObjBin {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) : ℝ :=
  bodopOpObjBin P x + (1 + δ) * dopLastUsageCost P * bodopFailObjBin P x

/-- Definitional equality for `edopObjBin`. -/
lemma edopObjBin_def {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    edopObjBin P δ x =
      bodopOpObjBin P x + (1 + δ) * dopLastUsageCost P * bodopFailObjBin P x := by
  dsimp only [edopObjBin]

lemma edopObjBin_of_pos {N : ℕ} (hN : 0 < N) (P : DMPParams N) (δ : ℝ)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    edopObjBin P δ x =
      bodopOpObjBin P x +
        (1 + δ) * P.usageCost ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ * bodopFailObjBin P x := by
  rw [edopObjBin_def, dopLastUsageCost_of_pos P hN]

/-- Log-failure objective `\sum_{i=1}^N \log(q_i) x_i` of the Failure Design-Only Problem
(F-DOP). -/
noncomputable def fdopObj {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) : ℝ :=
  ∑ i : Fin N, Real.log (fullyActiveFailProb P i) * (x i : ℝ)

/-- Definitional equality for `fdopObj`. -/
lemma fdopObj_def {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) :
    fdopObj P x = ∑ i : Fin N, Real.log (fullyActiveFailProb P i) * (x i : ℝ) := by
  dsimp only [fdopObj]

/-- Feasibility predicate for `ε`-`δ`-DOP-G (`A x ≤ b` and `\sum_i \log(q_i) x_i ≤ ε`). -/
def IsEDOPGFeasible {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (ε : ℝ) (x : Fin N → ℕ) : Prop :=
  kc.Satisfies x ∧ fdopObj P x ≤ ε

/-- Definitional equality for `IsEDOPGFeasible`. -/
lemma isEDOPGFeasible_def {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (ε : ℝ) (x : Fin N → ℕ) :
    IsEDOPGFeasible P kc ε x = (kc.Satisfies x ∧ fdopObj P x ≤ ε) := by
  dsimp only [IsEDOPGFeasible]

@[simp] lemma isEDOPGFeasible_iff {N K : ℕ} {P : DMPParams N} {kc : KnapsackConstraint K N}
    {ε : ℝ} {x : Fin N → ℕ} :
    IsEDOPGFeasible P kc ε x ↔ kc.Satisfies x ∧ fdopObj P x ≤ ε := by
  rw [isEDOPGFeasible_def]

/-- Feasibility predicate for binary `ε`-`δ`-DOP (symmetry breaking, knapsack constraints, and
log-failure bound `≤ ε`). -/
def IsEDOPBinFeasible {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (ε : ℝ) (x : (i : Fin N) → Fin (P.copies i) → Bool) : Prop :=
  IsDOPSymmetryBroken x ∧ kc.Satisfies (dopCopyCount x) ∧ fdopObj P (dopCopyCount x) ≤ ε

/-- Definitional equality for `IsEDOPBinFeasible`. -/
lemma isEDOPBinFeasible_def {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (ε : ℝ) (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    IsEDOPBinFeasible P kc ε x =
      (IsDOPSymmetryBroken x ∧ kc.Satisfies (dopCopyCount x) ∧ fdopObj P (dopCopyCount x) ≤ ε) := by
  dsimp only [IsEDOPBinFeasible]

@[simp] lemma isEDOPBinFeasible_iff {N K : ℕ} {P : DMPParams N} {kc : KnapsackConstraint K N}
    {ε : ℝ} {x : (i : Fin N) → Fin (P.copies i) → Bool} :
    IsEDOPBinFeasible P kc ε x ↔
      IsDOPSymmetryBroken x ∧ kc.Satisfies (dopCopyCount x) ∧ fdopObj P (dopCopyCount x) ≤ ε := by
  rw [isEDOPBinFeasible_def]

/-! ### 3. F-DOP Order-Isomorphism and Binary/Integer Equivalence -/

/-- Exponentiating `fdopObj` recovers the exact failure probability `bodopFailObjInt`. -/
theorem exp_fdopObj {N : ℕ} (P : DMPParams N) (x : Fin N → ℕ) :
    Real.exp (fdopObj P x) = bodopFailObjInt P x := by
  rw [fdopObj_def, bodopFailObjInt_def, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (fullyActiveFailProb_pos P i)]

/-- Order-isomorphism between `fdopObj` and `bodopFailObjInt`. -/
theorem fdopObj_le_iff {N : ℕ} (P : DMPParams N) (x y : Fin N → ℕ) :
    fdopObj P x ≤ fdopObj P y ↔ bodopFailObjInt P x ≤ bodopFailObjInt P y := by
  rw [← exp_fdopObj P x, ← exp_fdopObj P y, Real.exp_le_exp]

/-- Strict order-isomorphism between `fdopObj` and `bodopFailObjInt`. -/
theorem fdopObj_lt_iff {N : ℕ} (P : DMPParams N) (x y : Fin N → ℕ) :
    fdopObj P x < fdopObj P y ↔ bodopFailObjInt P x < bodopFailObjInt P y := by
  rw [← exp_fdopObj P x, ← exp_fdopObj P y, Real.exp_lt_exp]

private lemma sum_binVal_eq_dopCopyCount {N : ℕ} {M : Fin N → ℕ}
    (x : (i : Fin N) → Fin (M i) → Bool) (i : Fin N) :
    ∑ j : Fin (M i), binVal (x i j) = (dopCopyCount x i : ℝ) := by
  rw [dopCopyCount_apply]; simp_rw [binVal_def]; simp

private lemma prod_one_sub_binVal_eq_pow {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (i : Fin N) :
    (∏ j : Fin (P.copies i), (1 - fullyActiveProb P i * binVal (x i j))) =
      fullyActiveFailProb P i ^ dopCopyCount x i := by
  rw [dopCopyCount_apply]
  have hterm : ∀ j : Fin (P.copies i),
      1 - fullyActiveProb P i * binVal (x i j) =
        if x i j = true then fullyActiveFailProb P i else 1 := fun j ↦ by
    cases x i j <;> simp [one_sub_fullyActiveProb]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private lemma telescoping_fin_prod_sum :
    ∀ (m : ℕ) (a : Fin m → ℝ),
      (∑ j : Fin m, a j * ∏ l ∈ Finset.univ.filter (· < j), (1 - a l)) =
        1 - ∏ j : Fin m, (1 - a j)
  | 0, _ => by simp
  | m + 1, a => by
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hcast : ∀ j : Fin m,
        (∏ l ∈ Finset.univ.filter (· < j.castSucc), (1 - a l)) =
          ∏ l ∈ Finset.univ.filter (· < j), (1 - a l.castSucc) := fun j ↦ by
      refine Finset.prod_bij (fun l hl ↦ ⟨l.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.val_castSucc] at hl
        exact lt_trans hl j.isLt⟩) ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.val_castSucc] at hl ⊢
        exact hl
      · intro l₁ _ l₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro l hl
        refine ⟨l.castSucc, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.val_castSucc] at hl ⊢
        exact hl
      · intro _ _; congr 2
    have hlast :
        (∏ l ∈ Finset.univ.filter (· < Fin.last m), (1 - a l)) =
          ∏ l : Fin m, (1 - a l.castSucc) := by
      refine Finset.prod_bij (fun l hl ↦ ⟨l.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.val_last] at hl
        exact hl⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro l₁ _ l₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro l _; exact ⟨l.castSucc, by simp [Fin.lt_def], by ext; rfl⟩
      · intro _ _; congr 2
    simp_rw [hcast]
    rw [telescoping_fin_prod_sum m (fun l ↦ a l.castSucc), hlast]
    ring

/-- Binary failure probability equals the integer failure probability of `dopCopyCount x`. -/
theorem bodopFailObjBin_eq_bodopFailObjInt {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    bodopFailObjBin P x = bodopFailObjInt P (dopCopyCount x) := by
  rw [bodopFailObjBin_def, bodopFailObjInt_def]
  exact Finset.prod_congr rfl fun i _ ↦ prod_one_sub_binVal_eq_pow P x i

/-- Binary operational cost equals the integer operational cost of `dopCopyCount x`. -/
theorem bodopOpObjBin_eq_bodopOpObjInt {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    bodopOpObjBin P x = bodopOpObjInt P (dopCopyCount x) := by
  rw [bodopOpObjBin_def, bodopOpObjInt_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, sum_binVal_eq_dopCopyCount]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod_lt :
        (∏ k ∈ Finset.univ.filter (· < i),
          ∏ l : Fin (P.copies k), (1 - fullyActiveProb P k * binVal (x k l))) =
          ∏ k ∈ Finset.univ.filter (· < i), fullyActiveFailProb P k ^ dopCopyCount x k :=
      Finset.prod_congr rfl fun k _ ↦ prod_one_sub_binVal_eq_pow P x k
    have hinner :
        (∑ j : Fin (P.copies i),
          P.usageCost i * fullyActiveProb P i * binVal (x i j) *
            (∏ k ∈ Finset.univ.filter (· < i),
              ∏ l : Fin (P.copies k), (1 - fullyActiveProb P k * binVal (x k l))) *
            (∏ l ∈ Finset.univ.filter (· < j),
              (1 - fullyActiveProb P i * binVal (x i l)))) =
          P.usageCost i *
            (∏ k ∈ Finset.univ.filter (· < i),
              ∏ l : Fin (P.copies k), (1 - fullyActiveProb P k * binVal (x k l))) *
            (∑ j : Fin (P.copies i),
              (fullyActiveProb P i * binVal (x i j)) *
                ∏ l ∈ Finset.univ.filter (· < j),
                  (1 - fullyActiveProb P i * binVal (x i l))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner, hprod_lt,
      telescoping_fin_prod_sum (P.copies i) (fun j ↦ fullyActiveProb P i * binVal (x i j)),
      prod_one_sub_binVal_eq_pow P x i]
    ring

/-- Binary `ε`-`δ`-DOP objective equals the integer `ε`-`δ`-DOP-G objective of
`dopCopyCount x`. -/
theorem edopObjBin_eq_edopGObj {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    edopObjBin P δ x = edopGObj P δ (dopCopyCount x) := by
  rw [edopObjBin_def, edopGObj_def, bodopOpObjBin_eq_bodopOpObjInt,
    bodopFailObjBin_eq_bodopFailObjInt]

/-- Binary log-failure sum equals `fdopObj` evaluated at `dopCopyCount x`. -/
theorem dopLogFailBin_eq_fdopObj {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    (∑ i : Fin N, ∑ j : Fin (P.copies i),
      Real.log (fullyActiveFailProb P i) * (if x i j then (1 : ℝ) else 0)) =
      fdopObj P (dopCopyCount x) := by
  rw [fdopObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  simp_rw [← binVal_def]; exact sum_binVal_eq_dopCopyCount x i

end Papers.arxiv_2504_12944
