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

public import Papers.arxiv_2511_17718.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asynchronous Staggered-Frame Random-Access Model and Subset Generalized Error Performance

Formalizes the two-user staggered-frame asynchronous multiple-access transmission model and
subset-decoding generalized error performance `GEP_D` from Section III of Mirhosseini and Luo
(`arXiv:2511.17718v2`).

## Main declarations

- Slot families: `AsyncIdx`, `asyncAlph`, `asyncIndex`, `asyncEns`, `AsyncWord`, `AsyncCodeVec`,
  `AsyncSubsetPair`, `AsyncCodebook`, `asyncCodebookPMF`.
- Staggered channel & subset marginalization: `asyncUser1Seq`, `asyncUser2Seq`,
  `asyncBlockChannel`, `combineSubsetWords`, `combineDisjointWords`, `combineSubsetSplit`,
  `asyncSubsetOutPMF`, `toReal_asyncSubsetOutPMF_marginal_union`,
  `toReal_asyncSubsetOutPMF_marginal_subset`, `pmfExpect_asyncBlockChannel_outside`,
  `pmfExpect_asyncCodebookPMF`, `pmfExpect_asyncCodebookPMF_restrict`.
- Sub-decoder performance: `asyncRestrictPair`, `subDecoderDCondErr`, `asyncGEP_D`,
  `asyncAvgGEP_D` (in `namespace Papers.arxiv_2511_17718`).

## Source correspondence & errata

`ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`): Section III-A
(`\label{FigAsynchronous}`, lines 219–245), III-B (`\label{ExtendedGEPM}`, lines 247–260), and
Appendix C (`\label{AppGEPD}`, lines 650–811). Source discrepancies: None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2511_17718

universe u v w

/-! ### Universal slot index set `U` and per-slot dependent families -/

section AsyncFamilies

/-- Universal set of message indices `U = {[i, j] : i ∈ {1, 2}, j ∈ {1, ..., L}}` (`.inl j` for
`[1, j]` and `.inr j` for `[2, j]`). -/
abbrev AsyncIdx (L : ℕ) : Type := Fin L ⊕ Fin L

/-- Per-slot channel input alphabet (`X₁` on user-1 slots, `X₂` on user-2 slots). -/
@[expose] def asyncAlph (X₁ X₂ : Type u) {L : ℕ} : AsyncIdx L → Type u :=
  Sum.elim (fun _ ↦ X₁) (fun _ ↦ X₂)
lemma asyncAlph_def (X₁ X₂ : Type u) {L : ℕ} :
    @asyncAlph X₁ X₂ L = Sum.elim (fun _ ↦ X₁) (fun _ ↦ X₂) := rfl
theorem asyncAlph_inl (X₁ X₂ : Type u) {L : ℕ} (j : Fin L) : asyncAlph X₁ X₂ (.inl j) = X₁ := rfl
theorem asyncAlph_inr (X₁ X₂ : Type u) {L : ℕ} (j : Fin L) : asyncAlph X₁ X₂ (.inr j) = X₂ := rfl

instance instFintypeAsyncAlph {X₁ X₂ : Type u} [Fintype X₁] [Fintype X₂] {L : ℕ} :
    ∀ u : AsyncIdx L, Fintype (asyncAlph X₁ X₂ u)
  | .inl _ => inferInstanceAs (Fintype X₁) | .inr _ => inferInstanceAs (Fintype X₂)
instance instDecidableEqAsyncAlph {X₁ X₂ : Type u} [DecidableEq X₁] [DecidableEq X₂] {L : ℕ} :
    ∀ u : AsyncIdx L, DecidableEq (asyncAlph X₁ X₂ u)
  | .inl _ => inferInstanceAs (DecidableEq X₁) | .inr _ => inferInstanceAs (DecidableEq X₂)

/-- Per-slot coding-index space (`G₁` on user-1 slots, `G₂` on user-2 slots). -/
@[expose] def asyncIndex (G₁ G₂ : Type v) {L : ℕ} : AsyncIdx L → Type v :=
  Sum.elim (fun _ ↦ G₁) (fun _ ↦ G₂)
lemma asyncIndex_def (G₁ G₂ : Type v) {L : ℕ} :
    @asyncIndex G₁ G₂ L = Sum.elim (fun _ ↦ G₁) (fun _ ↦ G₂) := rfl
theorem asyncIndex_inl (G₁ G₂ : Type v) {L : ℕ} (j : Fin L) :
    asyncIndex G₁ G₂ (.inl j) = G₁ := rfl
theorem asyncIndex_inr (G₁ G₂ : Type v) {L : ℕ} (j : Fin L) :
    asyncIndex G₁ G₂ (.inr j) = G₂ := rfl

instance instFintypeAsyncIndex {G₁ G₂ : Type v} [Fintype G₁] [Fintype G₂] {L : ℕ} :
    ∀ u : AsyncIdx L, Fintype (asyncIndex G₁ G₂ u)
  | .inl _ => inferInstanceAs (Fintype G₁) | .inr _ => inferInstanceAs (Fintype G₂)
instance instDecidableEqAsyncIndex {G₁ G₂ : Type v} [DecidableEq G₁] [DecidableEq G₂] {L : ℕ} :
    ∀ u : AsyncIdx L, DecidableEq (asyncIndex G₁ G₂ u)
  | .inl _ => inferInstanceAs (DecidableEq G₁) | .inr _ => inferInstanceAs (DecidableEq G₂)

/-- Per-slot random blockcode ensemble (`E₁` on user-1 slots, `E₂` on user-2 slots). -/
@[expose] def asyncEns {X₁ X₂ : Type u} {G₁ G₂ : Type v} {N : ℕ}
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) {L : ℕ} :
    ∀ u : AsyncIdx L, CodeEnsemble (asyncAlph X₁ X₂ u) (asyncIndex G₁ G₂ u) N
  | .inl _ => E₁ | .inr _ => E₂
lemma asyncEns_inl {X₁ X₂ : Type u} {G₁ G₂ : Type v} {N L : ℕ}
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (j : Fin L) :
    asyncEns E₁ E₂ (.inl j) = E₁ := rfl
lemma asyncEns_inr {X₁ X₂ : Type u} {G₁ G₂ : Type v} {N L : ℕ}
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (j : Fin L) :
    asyncEns E₁ E₂ (.inr j) = E₂ := rfl

/-- Length-`N` codeword at asynchronous slot `u : AsyncIdx L`. -/
abbrev AsyncWord (X₁ X₂ : Type u) (N L : ℕ) (u : AsyncIdx L) : Type u :=
  Fin N → asyncAlph X₁ X₂ u

/-- Full coding-index vector `g_U = (g_{ij})_{[i,j] ∈ U}` across all `2L` slots. -/
abbrev AsyncCodeVec (G₁ G₂ : Type v) (L : ℕ) : Type v := ∀ u : AsyncIdx L, asyncIndex G₁ G₂ u

/-- Restricted message-code pair `(w_D, g_D)` over a subset `D : Finset (AsyncIdx L)`. -/
abbrev AsyncSubsetPair {X₁ X₂ : Type u} {G₁ G₂ : Type v} {N L : ℕ}
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (D : Finset (AsyncIdx L)) : Type _ :=
  ∀ u : D, MsgCode (asyncEns E₁ E₂ u.1)

/-- Deterministic asynchronous multi-codebook across all `2L` slots `u : AsyncIdx L`. -/
abbrev AsyncCodebook {X₁ X₂ : Type u} {G₁ G₂ : Type v} {N : ℕ}
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (L : ℕ) : Type _ :=
  ∀ u : AsyncIdx L, UserCodebook (asyncEns E₁ E₂ u)

section
variable {X₁ X₂ : Type u} {G₁ G₂ : Type v} [Fintype G₁] [Fintype G₂] {N : ℕ}
  (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (L : ℕ)

/-- Joint ensemble distribution over asynchronous multi-codebooks across `2L` slots. -/
def asyncCodebookPMF : PMF (AsyncCodebook E₁ E₂ L) :=
  PMF.pi fun u ↦ (asyncEns E₁ E₂ u).userCodebookPMF
lemma asyncCodebookPMF_def :
    asyncCodebookPMF E₁ E₂ L = PMF.pi fun u ↦ (asyncEns E₁ E₂ u).userCodebookPMF := by
  rw [asyncCodebookPMF]
@[simp] theorem asyncCodebookPMF_apply (C : AsyncCodebook E₁ E₂ L) :
    asyncCodebookPMF E₁ E₂ L C = ∏ u : AsyncIdx L, (asyncEns E₁ E₂ u).userCodebookPMF (C u) := by
  rw [asyncCodebookPMF_def, PMF.pi_apply]
theorem toReal_asyncCodebookPMF_apply (C : AsyncCodebook E₁ E₂ L) :
    (asyncCodebookPMF E₁ E₂ L C).toReal =
      ∏ u : AsyncIdx L, ((asyncEns E₁ E₂ u).userCodebookPMF (C u)).toReal := by
  rw [asyncCodebookPMF_def, toReal_pi_apply]
end
end AsyncFamilies

/-! ### Staggered asynchronous transmission sequences and block channel -/

section StaggeredTransmission
variable {X₁ X₂ : Type u} {Y : Type w}

section
variable (idle₁ : X₁) {N L : ℕ} (T₂ : ℕ) (x₁ : Fin L → Fin N → X₁)

/-- User 1's concatenated transmission `[X_1^{(N)}(1), ..., X_1^{(N)}(L), idling^{(T₂)}]`. -/
def asyncUser1Seq : Fin (N * L + T₂) → X₁ := fun t ↦
  if h : t.val < N * L then x₁ ⟨t.val / N, Nat.div_lt_of_lt_mul h⟩
    ⟨t.val % N, Nat.mod_lt t.val (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h)⟩ else idle₁

lemma asyncUser1Seq_def (t : Fin (N * L + T₂)) : asyncUser1Seq idle₁ T₂ x₁ t =
    if h : t.val < N * L then x₁ ⟨t.val / N, Nat.div_lt_of_lt_mul h⟩
      ⟨t.val % N, Nat.mod_lt t.val (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h)⟩
    else idle₁ := by rw [asyncUser1Seq]
theorem asyncUser1Seq_of_lt {t : Fin (N * L + T₂)} (ht : t.val < N * L) :
    asyncUser1Seq idle₁ T₂ x₁ t = x₁ ⟨t.val / N, Nat.div_lt_of_lt_mul ht⟩
      ⟨t.val % N, Nat.mod_lt t.val (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ht)⟩ := by
  rw [asyncUser1Seq_def, dite_eq_left ht]
@[simp] theorem asyncUser1Seq_of_le {t : Fin (N * L + T₂)} (ht : N * L ≤ t.val) :
    asyncUser1Seq idle₁ T₂ x₁ t = idle₁ := by
  rw [asyncUser1Seq_def, dite_eq_right (not_lt.mpr ht)]
@[simp] theorem asyncUser1Seq_block (j : Fin L) (k : Fin N)
    (hlt : j.val * N + k.val < N * L + T₂) :
    asyncUser1Seq idle₁ T₂ x₁ ⟨j.val * N + k.val, hlt⟩ = x₁ j k := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  have hltNL : j.val * N + k.val < N * L := by
    have h1 : j.val * N + k.val < (j.val + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left k.isLt _
    exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_right N j.isLt) (Nat.mul_comm L N).le)
  rw [asyncUser1Seq_of_lt idle₁ T₂ x₁ hltNL]
  have hdiv : (j.val * N + k.val) / N = j.val := by
    rw [add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt k.isLt, zero_add]
  have hmod : (j.val * N + k.val) % N = k.val := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  congr 1 <;> exact Fin.ext (by assumption)
end

section
variable (idle₂ : X₂) {N L : ℕ} (T₂ : ℕ) (x₂ : Fin L → Fin N → X₂)

/-- User 2's staggered transmission `[idling^{(T₂)}, X_2^{(N)}(1), ..., X_2^{(N)}(L)]`. -/
def asyncUser2Seq : Fin (N * L + T₂) → X₂ := fun t ↦
  if h : T₂ ≤ t.val then
    have hlt := Nat.sub_lt_left_of_lt_add h (Nat.lt_of_lt_of_eq t.isLt (add_comm (N * L) T₂))
    x₂ ⟨(t.val - T₂) / N, Nat.div_lt_of_lt_mul hlt⟩
      ⟨(t.val - T₂) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt)⟩
  else idle₂
lemma asyncUser2Seq_def (t : Fin (N * L + T₂)) :
    asyncUser2Seq idle₂ T₂ x₂ t = if h : T₂ ≤ t.val then
      have hlt := Nat.sub_lt_left_of_lt_add h (Nat.lt_of_lt_of_eq t.isLt (add_comm (N * L) T₂))
      x₂ ⟨(t.val - T₂) / N, Nat.div_lt_of_lt_mul hlt⟩
        ⟨(t.val - T₂) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt)⟩
    else idle₂ := by rw [asyncUser2Seq]
@[simp] theorem asyncUser2Seq_of_lt {t : Fin (N * L + T₂)} (ht : t.val < T₂) :
    asyncUser2Seq idle₂ T₂ x₂ t = idle₂ := by
  rw [asyncUser2Seq_def, dite_eq_right (not_le.mpr ht)]
theorem asyncUser2Seq_of_le {t : Fin (N * L + T₂)} (ht : T₂ ≤ t.val) :
    asyncUser2Seq idle₂ T₂ x₂ t = x₂ ⟨(t.val - T₂) / N, Nat.div_lt_of_lt_mul
        (Nat.sub_lt_left_of_lt_add ht (Nat.lt_of_lt_of_eq t.isLt (add_comm (N * L) T₂)))⟩
      ⟨(t.val - T₂) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by
        have hlt := Nat.sub_lt_left_of_lt_add ht (Nat.lt_of_lt_of_eq t.isLt (add_comm (N * L) T₂))
        simp [h0] at hlt)⟩ := by rw [asyncUser2Seq_def, dite_eq_left ht]
@[simp] theorem asyncUser2Seq_block (j : Fin L) (k : Fin N)
    (hlt : T₂ + (j.val * N + k.val) < N * L + T₂) :
    asyncUser2Seq idle₂ T₂ x₂ ⟨T₂ + (j.val * N + k.val), hlt⟩ = x₂ j k := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  rw [asyncUser2Seq_of_le idle₂ T₂ x₂ (Nat.le_add_right _ _)]
  have hsub : T₂ + (j.val * N + k.val) - T₂ = j.val * N + k.val := Nat.add_sub_cancel_left _ _
  have hdiv : (T₂ + (j.val * N + k.val) - T₂) / N = j.val := by
    rw [hsub, add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt k.isLt, zero_add]
  have hmod : (T₂ + (j.val * N + k.val) - T₂) % N = k.val := by
    rw [hsub, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  congr 1 <;> exact Fin.ext (by assumption)
end

section
variable (W : DiscreteChannel (X₁ × X₂) Y) (idle₁ : X₁) (idle₂ : X₂) {N L : ℕ} (T₂ : ℕ)
  (x : ∀ u : AsyncIdx L, AsyncWord X₁ X₂ N L u)

/-- Blocklength-`(N * L + T₂)` memoryless channel induced by staggered transmission `x`. -/
def asyncBlockChannel : PMF (Fin (N * L + T₂) → Y) :=
  dmcExtend (N * L + T₂) W (pairSeq (asyncUser1Seq idle₁ T₂ fun j ↦ x (.inl j))
    (asyncUser2Seq idle₂ T₂ fun j ↦ x (.inr j)))
lemma asyncBlockChannel_def : asyncBlockChannel W idle₁ idle₂ T₂ x =
    dmcExtend (N * L + T₂) W (pairSeq (asyncUser1Seq idle₁ T₂ fun j ↦ x (.inl j))
      (asyncUser2Seq idle₂ T₂ fun j ↦ x (.inr j))) := by rw [asyncBlockChannel]
theorem asyncBlockChannel_apply (y : Fin (N * L + T₂) → Y) :
    asyncBlockChannel W idle₁ idle₂ T₂ x y =
      ∏ t : Fin (N * L + T₂), W (asyncUser1Seq idle₁ T₂ (fun j ↦ x (.inl j)) t,
        asyncUser2Seq idle₂ T₂ (fun j ↦ x (.inr j)) t) (y t) := by
  rw [asyncBlockChannel_def, dmcExtend_apply, PMF.pi_apply]; simp_rw [pairSeq_apply]
theorem toReal_asyncBlockChannel_apply (y : Fin (N * L + T₂) → Y) :
    (asyncBlockChannel W idle₁ idle₂ T₂ x y).toReal =
      ∏ t : Fin (N * L + T₂), (W (asyncUser1Seq idle₁ T₂ (fun j ↦ x (.inl j)) t,
        asyncUser2Seq idle₂ T₂ (fun j ↦ x (.inr j)) t) (y t)).toReal := by
  rw [asyncBlockChannel_apply]; exact ENNReal.toReal_prod Finset.univ _
end
end StaggeredTransmission

/-! ### Subset recombination and marginalized conditional output channel -/

section SubsetMarginalization
variable {X₁ X₂ : Type u} {G₁ G₂ : Type v} {Y : Type w} {N L : ℕ}

section
variable {S : Finset (AsyncIdx L)} (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1)
  (xSc : ∀ u : (Sᶜ : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1)

/-- Combine a codeword tuple `xS` on `S` and `xSc` on `Sᶜ` into a full tuple on `AsyncIdx L`. -/
def combineSubsetWords : ∀ u : AsyncIdx L, AsyncWord X₁ X₂ N L u := fun u ↦
  if hu : u ∈ S then xS ⟨u, hu⟩ else xSc ⟨u, Finset.mem_compl.mpr hu⟩
lemma combineSubsetWords_def (u : AsyncIdx L) : combineSubsetWords xS xSc u =
    if hu : u ∈ S then xS ⟨u, hu⟩ else xSc ⟨u, Finset.mem_compl.mpr hu⟩ := by
  rw [combineSubsetWords]
@[simp] theorem combineSubsetWords_of_mem {u : AsyncIdx L} (hu : u ∈ S) :
    combineSubsetWords xS xSc u = xS ⟨u, hu⟩ := by rw [combineSubsetWords_def, dite_eq_left hu]
@[simp] theorem combineSubsetWords_of_notMem {u : AsyncIdx L} (hu : u ∉ S) :
    combineSubsetWords xS xSc u = xSc ⟨u, Finset.mem_compl.mpr hu⟩ := by
  rw [combineSubsetWords_def, dite_eq_right hu]
end

@[simp] theorem combineSubsetWords_restrict_self (S : Finset (AsyncIdx L))
    (x : ∀ u : AsyncIdx L, AsyncWord X₁ X₂ N L u) :
    combineSubsetWords (fun u : S ↦ x u.1) (fun u : (Sᶜ : Finset (AsyncIdx L)) ↦ x u.1) = x := by
  funext u; by_cases hu : u ∈ S <;> simp [hu]

/-- Combine two codeword tuples over disjoint subsets `S, T` into a tuple over `S ∪ T`. -/
def combineDisjointWords {S T : Finset (AsyncIdx L)} (_hDisj : Disjoint S T)
    (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1) (xT : ∀ u : T, AsyncWord X₁ X₂ N L u.1) :
    ∀ u : (S ∪ T : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1 := fun u ↦
  if hu : u.1 ∈ S then xS ⟨u.1, hu⟩ else xT ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hu⟩
lemma combineDisjointWords_def {S T : Finset (AsyncIdx L)} (hDisj : Disjoint S T)
    (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1) (xT : ∀ u : T, AsyncWord X₁ X₂ N L u.1)
    (u : (S ∪ T : Finset (AsyncIdx L))) : combineDisjointWords hDisj xS xT u = if hu : u.1 ∈ S
      then xS ⟨u.1, hu⟩ else xT ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hu⟩ := by
  rw [combineDisjointWords]
@[simp] theorem combineDisjointWords_of_mem_left {S T : Finset (AsyncIdx L)}
    (hDisj : Disjoint S T) (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1)
    (xT : ∀ u : T, AsyncWord X₁ X₂ N L u.1) (u : (S ∪ T : Finset (AsyncIdx L))) (hu : u.1 ∈ S) :
    combineDisjointWords hDisj xS xT u = xS ⟨u.1, hu⟩ := by
  rw [combineDisjointWords_def, dite_eq_left hu]
@[simp] theorem combineDisjointWords_of_mem_right {S T : Finset (AsyncIdx L)}
    (hDisj : Disjoint S T) (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1)
    (xT : ∀ u : T, AsyncWord X₁ X₂ N L u.1) (u : (S ∪ T : Finset (AsyncIdx L))) (hu : u.1 ∈ T) :
    combineDisjointWords hDisj xS xT u = xT ⟨u.1, hu⟩ := by
  rw [combineDisjointWords_def, dite_eq_right (Finset.disjoint_right.mp hDisj hu)]

/-- Combine a codeword tuple on `S ⊆ D` with one on `D \ S` directly into a tuple on `D`. -/
def combineSubsetSplit {S D : Finset (AsyncIdx L)} (_hSD : S ⊆ D)
    (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1)
    (xDS : ∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1) :
    ∀ u : D, AsyncWord X₁ X₂ N L u.1 := fun u ↦
  if hu : u.1 ∈ S then xS ⟨u.1, hu⟩ else xDS ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩
lemma combineSubsetSplit_def {S D : Finset (AsyncIdx L)} (hSD : S ⊆ D)
    (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1)
    (xDS : ∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1) (u : D) :
    combineSubsetSplit hSD xS xDS u = if hu : u.1 ∈ S then xS ⟨u.1, hu⟩
      else xDS ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩ := by rw [combineSubsetSplit]
@[simp] theorem combineSubsetSplit_of_mem {S D : Finset (AsyncIdx L)} (hSD : S ⊆ D)
    (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1)
    (xDS : ∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1) (u : D) (hu : u.1 ∈ S) :
    combineSubsetSplit hSD xS xDS u = xS ⟨u.1, hu⟩ := by
  rw [combineSubsetSplit_def, dite_eq_left hu]
@[simp] theorem combineSubsetSplit_of_notMem {S D : Finset (AsyncIdx L)} (hSD : S ⊆ D)
    (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1)
    (xDS : ∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1) (u : D) (hu : u.1 ∉ S) :
    combineSubsetSplit hSD xS xDS u = xDS ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩ := by
  rw [combineSubsetSplit_def, dite_eq_right hu]

section OutPMF
variable (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N)
  (E₂ : CodeEnsemble X₂ G₂ N) (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ)

/-- Marginalized conditional output law `P(Y^{(NL+T₂)} | X_S^{(N)}, g_{U \ S})` obtained by
averaging `asyncBlockChannel` over independent ensemble codewords on `Sᶜ` under `gU`. -/
def asyncSubsetOutPMF (S : Finset (AsyncIdx L)) (gU : AsyncCodeVec G₁ G₂ L)
    (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1) : PMF (Fin (N * L + T₂) → Y) :=
  (PMF.pi fun u : (Sᶜ : Finset (AsyncIdx L)) ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)).bind
    fun xSc ↦ asyncBlockChannel W idle₁ idle₂ T₂ (combineSubsetWords xS xSc)
lemma asyncSubsetOutPMF_def (S : Finset (AsyncIdx L)) (gU : AsyncCodeVec G₁ G₂ L)
    (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1) :
    asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU xS =
      (PMF.pi fun u : (Sᶜ : Finset (AsyncIdx L)) ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)).bind
        fun xSc ↦ asyncBlockChannel W idle₁ idle₂ T₂ (combineSubsetWords xS xSc) := by
  rw [asyncSubsetOutPMF]
theorem toReal_asyncSubsetOutPMF_apply [Fintype X₁] [Fintype X₂] (S : Finset (AsyncIdx L))
    (gU : AsyncCodeVec G₁ G₂ L) (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1)
    (y : Fin (N * L + T₂) → Y) :
    (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU xS y).toReal =
      ∑ xSc : (∀ u : (Sᶜ : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1),
        (PMF.pi (fun u : (Sᶜ : Finset (AsyncIdx L)) ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1))
            xSc).toReal *
          (asyncBlockChannel W idle₁ idle₂ T₂ (combineSubsetWords xS xSc) y).toReal := by
  rw [asyncSubsetOutPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
theorem sum_toReal_asyncSubsetOutPMF [Fintype Y] (S : Finset (AsyncIdx L))
    (gU : AsyncCodeVec G₁ G₂ L) (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1) :
    ∑ y : Fin (N * L + T₂) → Y, (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU xS y).toReal = 1 :=
  PMF.sum_toReal_eq_one _

/-- Extensionally rewriting the subset and codeword tuple preserves `asyncSubsetOutPMF`. -/
theorem asyncSubsetOutPMF_congr {S₁ S₂ : Finset (AsyncIdx L)} (hS : S₁ = S₂)
    (gU : AsyncCodeVec G₁ G₂ L) (x₁ : ∀ u : S₁, AsyncWord X₁ X₂ N L u.1)
    (x₂ : ∀ u : S₂, AsyncWord X₁ X₂ N L u.1)
    (hx : ∀ (u : AsyncIdx L) (hu₁ : u ∈ S₁) (hu₂ : u ∈ S₂), x₁ ⟨u, hu₁⟩ = x₂ ⟨u, hu₂⟩) :
    asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S₁ gU x₁ =
      asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S₂ gU x₂ := by
  subst hS; have hxEq : x₁ = x₂ := funext fun ⟨u, hu⟩ ↦ hx u hu hu; subst hxEq; rfl

/-- Marginalization / tower identity over disjoint subset unions: integrating `asyncSubsetOutPMF`
over the fresh words on `T` (`Disjoint S T`) yields `asyncSubsetOutPMF` conditioned on `S`. -/
theorem toReal_asyncSubsetOutPMF_marginal_union [Fintype X₁] [Fintype X₂]
    {S T : Finset (AsyncIdx L)} (hDisj : Disjoint S T) (gU : AsyncCodeVec G₁ G₂ L)
    (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y) :
    (∑ xT : (∀ u : T, AsyncWord X₁ X₂ N L u.1),
      (PMF.pi (fun u : T ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xT).toReal *
        (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ (S ∪ T) gU
          (combineDisjointWords hDisj xS xT) y).toReal) =
      (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU xS y).toReal := by
  let p : ∀ u : (Sᶜ : Finset (AsyncIdx L)), PMF (AsyncWord X₁ X₂ N L u.1) :=
    fun u ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)
  let T' : Finset (Sᶜ : Finset (AsyncIdx L)) := Finset.univ.filter fun u ↦ u.1 ∈ T
  let Uc : Finset (Sᶜ : Finset (AsyncIdx L)) := Finset.univ.filter fun u ↦ u.1 ∉ T
  have hDisj' : Disjoint T' Uc := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  let eT : T ≃ T' :=
    { toFun := fun u ↦ ⟨⟨u.1, Finset.mem_compl.mpr (Finset.disjoint_right.mp hDisj u.2)⟩,
        by simp [T', u.2]⟩, invFun := fun u ↦ ⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eUc : ((S ∪ T)ᶜ : Finset (AsyncIdx L)) ≃ Uc :=
    { toFun := fun u ↦ ⟨⟨u.1, Finset.mem_compl.mpr fun h ↦
          (Finset.mem_compl.mp u.2) (Finset.mem_union_left T h)⟩,
        by simp [Uc, show u.1 ∉ T from fun h ↦
          (Finset.mem_compl.mp u.2) (Finset.mem_union_right S h)]⟩,
      invFun := fun u ↦ ⟨u.1.1, Finset.mem_compl.mpr fun h ↦ (Finset.mem_union.mp h).elim
        (Finset.mem_compl.mp u.1.2) (Finset.mem_filter.mp u.2).2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let ePT : (∀ u : T, AsyncWord X₁ X₂ N L u.1) ≃ (∀ u : T', AsyncWord X₁ X₂ N L u.1.1) :=
    { toFun := fun x u ↦ x (eT.symm u), invFun := fun x u ↦ x (eT u),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let ePUc : (∀ u : ((S ∪ T)ᶜ : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1) ≃
      (∀ u : Uc, AsyncWord X₁ X₂ N L u.1.1) :=
    { toFun := fun x u ↦ x (eUc.symm u), invFun := fun x u ↦ x (eUc u),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hsum := sum_pi_toReal_disjoint_sets p hDisj' (fun xT' xUc' ↦
    (asyncBlockChannel W idle₁ idle₂ T₂
      (combineSubsetWords (combineDisjointWords hDisj xS (ePT.symm xT')) (ePUc.symm xUc'))
      y).toReal)
  have hLHS : (∑ xSc, (PMF.pi p xSc).toReal * (asyncBlockChannel W idle₁ idle₂ T₂
      (combineSubsetWords (combineDisjointWords hDisj xS (ePT.symm fun u : T' ↦ xSc u.1))
        (ePUc.symm fun u : Uc ↦ xSc u.1)) y).toReal) =
      (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU xS y).toReal := by
    rw [toReal_asyncSubsetOutPMF_apply]; refine Finset.sum_congr rfl fun xSc _ ↦ ?_
    congr 4; funext u; by_cases huS : u ∈ S
    · simp [huS]
    · by_cases huT : u ∈ T <;> simp [huS, huT, ePT, ePUc, eT, eUc]
  rw [hLHS] at hsum; rw [hsum, ← Equiv.sum_comp ePT]; refine Finset.sum_congr rfl fun xT _ ↦ ?_
  rw [toReal_asyncSubsetOutPMF_apply, ← Equiv.sum_comp ePUc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xUc _ ↦ ?_
  have hpT : (PMF.pi (fun u : T ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xT).toReal =
      (PMF.pi (fun u : T' ↦ p u.1) (ePT xT)).toReal := by
    rw [toReal_pi_apply, toReal_pi_apply, ← Equiv.prod_comp eT]; rfl
  have hpUc : (PMF.pi (fun u : ((S ∪ T)ᶜ : Finset (AsyncIdx L)) ↦
      (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xUc).toReal =
      (PMF.pi (fun u : Uc ↦ p u.1) (ePUc xUc)).toReal := by
    rw [toReal_pi_apply, toReal_pi_apply, ← Equiv.prod_comp eUc]; rfl
  simp only [hpT, hpUc, Equiv.symm_apply_apply, mul_assoc]

/-- Subset form (`S ⊆ D`) of the marginalization / tower identity for `asyncSubsetOutPMF`. -/
theorem toReal_asyncSubsetOutPMF_marginal_subset [Fintype X₁] [Fintype X₂]
    {S D : Finset (AsyncIdx L)} (hSD : S ⊆ D) (gU : AsyncCodeVec G₁ G₂ L)
    (xS : ∀ u : S, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y) :
    (∑ xDS : (∀ u : (D \ S : Finset (AsyncIdx L)), AsyncWord X₁ X₂ N L u.1),
      (PMF.pi (fun u : (D \ S : Finset (AsyncIdx L)) ↦
          (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xDS).toReal *
        (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU
          (combineSubsetSplit hSD xS xDS) y).toReal) =
      (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ S gU xS y).toReal := by
  have hDisj : Disjoint S (D \ S) := disjoint_sdiff_self_right
  rw [← toReal_asyncSubsetOutPMF_marginal_union W E₁ E₂ idle₁ idle₂ T₂ hDisj gU xS y]
  refine Finset.sum_congr rfl fun xDS _ ↦ ?_
  rw [asyncSubsetOutPMF_congr W E₁ E₂ idle₁ idle₂ T₂ (Finset.union_sdiff_of_subset hSD).symm gU
    (combineSubsetSplit hSD xS xDS) (combineDisjointWords hDisj xS xDS)
    fun u huD _ ↦ by by_cases huS : u ∈ S <;> simp [huS, Finset.mem_sdiff.mpr, huD]]
end OutPMF

private lemma pmfExpect_pi_userCodebookPMF_family {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂]
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (idx : ι → AsyncIdx L)
    (g : ∀ i : ι, asyncIndex G₁ G₂ (idx i))
    (w : ∀ i : ι, Fin ((asyncEns E₁ E₂ (idx i)).msgCount (g i)))
    (F : (∀ i : ι, AsyncWord X₁ X₂ N L (idx i)) → ℝ) :
    pmfExpect (PMF.pi fun i : ι ↦ (asyncEns E₁ E₂ (idx i)).userCodebookPMF)
        (fun C ↦ F (fun i ↦ C i ⟨g i, w i⟩)) =
      ∑ x : (∀ i : ι, AsyncWord X₁ X₂ N L (idx i)),
        (PMF.pi (fun i : ι ↦ (asyncEns E₁ E₂ (idx i)).wordPMF (g i)) x).toReal * F x := by
  classical
  rw [pmfExpect_eq_sum]
  let Ω : (Σ i : ι, MsgCode (asyncEns E₁ E₂ (idx i))) → Type u :=
    fun p ↦ AsyncWord X₁ X₂ N L (idx p.1)
  let q : ∀ p, PMF (Ω p) := fun p ↦ (asyncEns E₁ E₂ (idx p.1)).wordPMF p.2.1
  let S : Finset (Σ i : ι, MsgCode (asyncEns E₁ E₂ (idx i))) :=
    Finset.univ.image fun i : ι ↦ ⟨i, ⟨g i, w i⟩⟩
  let eAll : (∀ i : ι, UserCodebook (asyncEns E₁ E₂ (idx i))) ≃ ∀ p, Ω p :=
    { toFun := fun C p ↦ C p.1 p.2, invFun := fun f i p ↦ f ⟨i, p⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eS : (∀ i : ι, AsyncWord X₁ X₂ N L (idx i)) ≃ (∀ p : S, Ω p.1) :=
    { toFun := fun x p ↦ x p.1.1, left_inv := fun _ ↦ rfl
      invFun := fun xS i ↦ xS ⟨⟨i, ⟨g i, w i⟩⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      right_inv := fun _ ↦ by
        funext ⟨_, hp⟩; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp; cases hj; rfl }
  have hLHS : (∑ C : (∀ i : ι, UserCodebook (asyncEns E₁ E₂ (idx i))),
        (PMF.pi (fun i : ι ↦ (asyncEns E₁ E₂ (idx i)).userCodebookPMF) C).toReal *
          F (fun i ↦ C i ⟨g i, w i⟩)) =
      ∑ ω : ∀ p, Ω p, (PMF.pi q ω).toReal * (F ∘ eS.symm) (fun p : S ↦ ω p.1) := by
    rw [← Equiv.sum_comp eAll.symm]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hprod : (PMF.pi (fun i : ι ↦ (asyncEns E₁ E₂ (idx i)).userCodebookPMF)
        (eAll.symm ω)).toReal = (PMF.pi q ω).toReal := by
      rw [toReal_pi_apply, toReal_pi_apply]
      simp_rw [CodeEnsemble.userCodebookPMF_def, toReal_pi_apply]
      exact (Fintype.prod_sigma (fun p : (Σ i : ι, MsgCode (asyncEns E₁ E₂ (idx i))) ↦
        ((asyncEns E₁ E₂ (idx p.1)).wordPMF p.2.1 (ω p)).toReal)).symm
    rw [hprod]; rfl
  rw [hLHS, sum_pi_toReal_restrict q S (F ∘ eS.symm), ← Equiv.sum_comp eS]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpi : (PMF.pi (fun p : S ↦ q p.1) (eS x)).toReal =
      (PMF.pi (fun i : ι ↦ (asyncEns E₁ E₂ (idx i)).wordPMF (g i)) x).toReal := by
    rw [toReal_pi_apply, toReal_pi_apply]
    let eIdx : ι ≃ S :=
      { toFun := fun i ↦ ⟨⟨i, ⟨g i, w i⟩⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        invFun := fun p ↦ p.1.1, left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, hp⟩ ↦ by obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp; cases hj; rfl }
    rw [← Equiv.prod_comp eIdx]; rfl
  rw [hpi]; simp [Function.comp]

/-- Integrating the staggered block channel over the random codebooks outside `D` yields
`asyncSubsetOutPMF` conditioned on `xD` and `gU_{U \ D}`. -/
theorem pmfExpect_asyncBlockChannel_outside [Finite X₁] [Finite X₂] [Fintype G₁] [Fintype G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L)) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (xD : ∀ u : D, AsyncWord X₁ X₂ N L u.1) (y : Fin (N * L + T₂) → Y) :
    pmfExpect (PMF.pi fun u : (Dᶜ : Finset (AsyncIdx L)) ↦ (asyncEns E₁ E₂ u.1).userCodebookPMF)
        (fun CDc ↦ (asyncBlockChannel W idle₁ idle₂ T₂
          (combineSubsetWords xD (fun u ↦ CDc u ⟨gU u.1, wU u.1⟩)) y).toReal) =
      (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal := by
  cases nonempty_fintype X₁; cases nonempty_fintype X₂; rw [toReal_asyncSubsetOutPMF_apply]
  exact pmfExpect_pi_userCodebookPMF_family E₁ E₂ (fun u : (Dᶜ : Finset (AsyncIdx L)) ↦ u.1)
    (fun u ↦ gU u.1) (fun u ↦ wU u.1)
    (fun xDc ↦ (asyncBlockChannel W idle₁ idle₂ T₂ (combineSubsetWords xD xDc) y).toReal)

/-- Expectation of `F (fun u ↦ C u ⟨gU u, wU u⟩)` under `asyncCodebookPMF E₁ E₂ L` equals the
expectation over independent codewords `xU` drawn from `(asyncEns E₁ E₂ u).wordPMF (gU u)`. -/
theorem pmfExpect_asyncCodebookPMF [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂]
    (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (F : (∀ u : AsyncIdx L, AsyncWord X₁ X₂ N L u) → ℝ) :
    pmfExpect (asyncCodebookPMF E₁ E₂ L) (fun C ↦ F (fun u ↦ C u ⟨gU u, wU u⟩)) =
      ∑ xU : (∀ u : AsyncIdx L, AsyncWord X₁ X₂ N L u),
        (PMF.pi (fun u : AsyncIdx L ↦ (asyncEns E₁ E₂ u).wordPMF (gU u)) xU).toReal * F xU := by
  rw [asyncCodebookPMF_def]; exact pmfExpect_pi_userCodebookPMF_family E₁ E₂ id gU wU F

/-- Integrating a `D`-dependent weight times the channel likelihood over `asyncCodebookPMF`
marginalizes the codewords on `Dᶜ` to `asyncSubsetOutPMF`. -/
theorem pmfExpect_asyncCodebookPMF_restrict [Fintype X₁] [Fintype X₂] [Fintype G₁] [Fintype G₂]
    (W : DiscreteChannel (X₁ × X₂) Y) (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ) (D : Finset (AsyncIdx L)) (gU : AsyncCodeVec G₁ G₂ L)
    (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))
    (φ : (∀ u : D, AsyncWord X₁ X₂ N L u.1) → ℝ) (y : Fin (N * L + T₂) → Y) :
    pmfExpect (asyncCodebookPMF E₁ E₂ L) (fun C ↦ φ (fun u : D ↦ C u.1 ⟨gU u.1, wU u.1⟩) *
        (asyncBlockChannel W idle₁ idle₂ T₂ (fun u ↦ C u ⟨gU u, wU u⟩) y).toReal) =
      ∑ xD : (∀ u : D, AsyncWord X₁ X₂ N L u.1),
        (PMF.pi (fun u : D ↦ (asyncEns E₁ E₂ u.1).wordPMF (gU u.1)) xD).toReal *
          (φ xD * (asyncSubsetOutPMF W E₁ E₂ idle₁ idle₂ T₂ D gU xD y).toReal) := by
  rw [pmfExpect_asyncCodebookPMF E₁ E₂ gU wU
    (fun xU ↦ φ (fun u : D ↦ xU u.1) * (asyncBlockChannel W idle₁ idle₂ T₂ xU y).toReal)]
  have h1 := sum_pi_toReal_disjoint_sets (fun u : AsyncIdx L ↦ (asyncEns E₁ E₂ u).wordPMF (gU u))
    disjoint_compl_right (S := D) (T := Dᶜ) fun xD xDc ↦
      φ xD * (asyncBlockChannel W idle₁ idle₂ T₂ (combineSubsetWords xD xDc) y).toReal
  simp_rw [combineSubsetWords_restrict_self] at h1; rw [h1]
  refine Finset.sum_congr rfl fun xD _ ↦ ?_
  rw [toReal_asyncSubsetOutPMF_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
end SubsetMarginalization

/-! ### Conditional error probability `P_{eD}(g_U)` and `GEP_D` for sub-decoder `D_D` -/

section AsyncGEP
variable {X₁ X₂ : Type u} {G₁ G₂ : Type v} {Y : Type w} {N L : ℕ}
section
variable {E₁ : CodeEnsemble X₁ G₁ N} {E₂ : CodeEnsemble X₂ G₂ N}
  (D : Finset (AsyncIdx L)) (gU : AsyncCodeVec G₁ G₂ L)
  (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))

/-- Restrict a full asynchronous message-code selection `(g_U, w_U)` to the target subset `D`. -/
def asyncRestrictPair : AsyncSubsetPair E₁ E₂ D := fun u ↦ ⟨gU u.1, wU u.1⟩
lemma asyncRestrictPair_def :
    asyncRestrictPair D gU wU = fun u ↦ ⟨gU u.1, wU u.1⟩ := by funext u; rw [asyncRestrictPair]
@[simp] theorem asyncRestrictPair_apply (u : D) :
    asyncRestrictPair D gU wU u = ⟨gU u.1, wU u.1⟩ := by rw [asyncRestrictPair_def]
end

/-- Product of slot message-set cardinalities is strictly positive for every `gU`. -/
theorem prod_asyncEns_msgCount_pos (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (gU : AsyncCodeVec G₁ G₂ L) :
    0 < ∏ u : AsyncIdx L, ((asyncEns E₁ E₂ u).msgCount (gU u) : ℝ) :=
  Finset.prod_pos fun u _ ↦ Nat.cast_pos.mpr ((asyncEns E₁ E₂ u).msgCount_pos (gU u))
theorem prod_asyncEns_msgCount_ne_zero (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N)
    (gU : AsyncCodeVec G₁ G₂ L) :
    (∏ u : AsyncIdx L, ((asyncEns E₁ E₂ u).msgCount (gU u) : ℝ)) ≠ 0 :=
  ne_of_gt (prod_asyncEns_msgCount_pos E₁ E₂ gU)

section CondErrAndGEP
variable [Fintype Y] (W : DiscreteChannel (X₁ × X₂) Y)
  (E₁ : CodeEnsemble X₁ G₁ N) (E₂ : CodeEnsemble X₂ G₂ N) (idle₁ : X₁) (idle₂ : X₂) (T₂ : ℕ)
  (D : Finset (AsyncIdx L)) (P_D : RegionPartition (AsyncCodeVec G₁ G₂ L))
section
variable (C : AsyncCodebook E₁ E₂ L)
  (rule_D : (Fin (N * L + T₂) → Y) → DecoderDecision (AsyncSubsetPair E₁ E₂ D))
  (gU : AsyncCodeVec G₁ G₂ L) (wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)))

/-- Conditional error probability `P_{eD}(g_U)` of asynchronous sub-decoder `D_D` given
multi-codebook `C`, transmitted coding vector `g_U`, and messages `w_U`. -/
def subDecoderDCondErr : ℝ :=
  regionCondErr P_D gU (asyncRestrictPair D gU wU)
    (asyncBlockChannel W idle₁ idle₂ T₂ fun u ↦ C u ⟨gU u, wU u⟩) rule_D
lemma subDecoderDCondErr_def : subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C rule_D gU wU =
    regionCondErr P_D gU (asyncRestrictPair D gU wU)
      (asyncBlockChannel W idle₁ idle₂ T₂ fun u ↦ C u ⟨gU u, wU u⟩) rule_D := by
  rw [subDecoderDCondErr]
theorem subDecoderDCondErr_nonneg :
    0 ≤ subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C rule_D gU wU := by
  rw [subDecoderDCondErr_def]; exact regionCondErr_nonneg _ _ _ _ _
theorem subDecoderDCondErr_le_one :
    subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C rule_D gU wU ≤ 1 := by
  rw [subDecoderDCondErr_def]; exact regionCondErr_le_one _ _ _ _ _
end

variable [Fintype G₁] [Fintype G₂] (prior : PMF (AsyncCodeVec G₁ G₂ L))
  (C : AsyncCodebook E₁ E₂ L)
  (rule_D : (Fin (N * L + T₂) → Y) → DecoderDecision (AsyncSubsetPair E₁ E₂ D))

/-- Generalized error performance `GEP_D = ∑_{g_U} P_{eD}(g_U) P(g_U)` of asynchronous sub-decoder
`D_D` for a fixed message selection `w_U` per `g_U`. -/
def asyncGEP_D (wU : ∀ gU : AsyncCodeVec G₁ G₂ L,
    ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))) : ℝ :=
  ∑ gU : AsyncCodeVec G₁ G₂ L,
    subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C rule_D gU (wU gU) * (prior gU).toReal
lemma asyncGEP_D_def (wU : ∀ gU : AsyncCodeVec G₁ G₂ L,
    ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))) :
    asyncGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C rule_D wU = ∑ gU : AsyncCodeVec G₁ G₂ L,
      subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C rule_D gU (wU gU) *
        (prior gU).toReal := by rw [asyncGEP_D]
theorem asyncGEP_D_nonneg (wU : ∀ gU : AsyncCodeVec G₁ G₂ L,
    ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))) :
    0 ≤ asyncGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C rule_D wU := by
  rw [asyncGEP_D_def]; exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (subDecoderDCondErr_nonneg _ _ _ _ _ _ _ _ _ _ _ _) ENNReal.toReal_nonneg
theorem asyncGEP_D_le_one (wU : ∀ gU : AsyncCodeVec G₁ G₂ L,
    ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u))) :
    asyncGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C rule_D wU ≤ 1 := by
  rw [asyncGEP_D_def]
  calc _ ≤ ∑ gU : AsyncCodeVec G₁ G₂ L, 1 * (prior gU).toReal := Finset.sum_le_sum fun _ _ ↦
        mul_le_mul_of_nonneg_right (subDecoderDCondErr_le_one _ _ _ _ _ _ _ _ _ _ _ _)
          ENNReal.toReal_nonneg
    _ = 1 := by simp [PMF.sum_toReal_eq_one]

/-- Message-averaged generalized error performance `GEP_D` of asynchronous sub-decoder `D_D` for a
fixed deterministic asynchronous multi-codebook `C`. -/
def asyncAvgGEP_D : ℝ :=
  ∑ gU : AsyncCodeVec G₁ G₂ L,
    ((∑ wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)),
        subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C rule_D gU wU) /
      ∏ u : AsyncIdx L, ((asyncEns E₁ E₂ u).msgCount (gU u) : ℝ)) * (prior gU).toReal
lemma asyncAvgGEP_D_def : asyncAvgGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C rule_D =
    ∑ gU : AsyncCodeVec G₁ G₂ L,
      ((∑ wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)),
          subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C rule_D gU wU) /
        ∏ u : AsyncIdx L, ((asyncEns E₁ E₂ u).msgCount (gU u) : ℝ)) *
        (prior gU).toReal := by rw [asyncAvgGEP_D]
theorem asyncAvgGEP_D_nonneg :
    0 ≤ asyncAvgGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C rule_D := by
  rw [asyncAvgGEP_D_def]; exact Finset.sum_nonneg fun gU _ ↦ mul_nonneg (div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ subDecoderDCondErr_nonneg _ _ _ _ _ _ _ _ _ _ _ _)
    (le_of_lt (prod_asyncEns_msgCount_pos E₁ E₂ gU))) ENNReal.toReal_nonneg
theorem asyncAvgGEP_D_le_one :
    asyncAvgGEP_D W E₁ E₂ idle₁ idle₂ T₂ D P_D prior C rule_D ≤ 1 := by
  rw [asyncAvgGEP_D_def]
  have hterm : ∀ gU : AsyncCodeVec G₁ G₂ L,
      (∑ wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)),
          subDecoderDCondErr W E₁ E₂ idle₁ idle₂ T₂ D P_D C rule_D gU wU) /
        (∏ u : AsyncIdx L, ((asyncEns E₁ E₂ u).msgCount (gU u) : ℝ)) ≤ 1 := by
    intro gU; rw [div_le_one (prod_asyncEns_msgCount_pos E₁ E₂ gU)]
    calc _ ≤ ∑ _wU : ∀ u : AsyncIdx L, Fin ((asyncEns E₁ E₂ u).msgCount (gU u)), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ subDecoderDCondErr_le_one _ _ _ _ _ _ _ _ _ _ _ _
      _ = ∏ u : AsyncIdx L, ((asyncEns E₁ E₂ u).msgCount (gU u) : ℝ) := by
          simp [Fintype.card_pi, Fintype.card_fin]
  calc _ ≤ ∑ gU : AsyncCodeVec G₁ G₂ L, 1 * (prior gU).toReal := Finset.sum_le_sum fun gU _ ↦
        mul_le_mul_of_nonneg_right (hterm gU) ENNReal.toReal_nonneg
    _ = 1 := by simp [PMF.sum_toReal_eq_one]
end CondErrAndGEP
end AsyncGEP
end Papers.arxiv_2511_17718
