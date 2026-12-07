module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v3),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Order.Partition.Pairing
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing
public import PaperLib.Order.Partition.Pairing
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Probability.Moments.Isserlis
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Combinatorial Wick-Contraction Proof of the Master Equation (Section 3)

Main declarations: `bPhiRel`, `IsConnectedBContraction`, `isConnectedBContraction_of_connected`,
`isConnectedBContraction_iff_connected`, `not_isConnectedBContraction_of_lt`,
`isEmpty_isConnectedBContraction_of_lt`, `card_isConnectedBContraction_two_zero`,
`isConnectedBContractionPermEquiv`, `card_isConnectedBContraction_eq_factorial`,
`card_filter_isConnectedBContraction_eq_factorial`, `bContractionWeight_eq_one`,
`alphaExpansion`, `inv_factorial_mul_iteratedDeriv_alphaExpansion`, `master_equation_from_wick`,
`integral_bField_mul_pow_sum_eq_isserlis`, `wickConnectedBCorr`, `wickConnectedBCorr_self`,
`master_equation_from_wick_qft`, under standard Lean axioms.
Source: Section 3 (lines 194–229, Figs. 1, 2, 5, 6) of `arXiv:2501.17138v3`.
-/

public section

namespace Papers.arxiv_2501_17138

open Finset Real
open scoped BigOperators Nat

/-! ### 1. Connected `B`-Contractions and `r!` Bijection -/

/-- Edge relation of the `B`-contraction + internal `φ`-adjacency graph on `Fin r ⊕ Fin k`. -/
def bPhiRel {r k : ℕ} (P : Finpartition (univ : Finset (Fin r ⊕ Fin k)))
    (phiAdj : Fin k → Fin k → Prop) (u v : Fin r ⊕ Fin k) : Prop :=
  v ∈ P.part u ∨ ∃ j₁ j₂ : Fin k, u = Sum.inr j₁ ∧ v = Sum.inr j₂ ∧ phiAdj j₁ j₂
theorem bPhiRel_def {r k : ℕ} (P : Finpartition (univ : Finset (Fin r ⊕ Fin k)))
    (phiAdj : Fin k → Fin k → Prop) : bPhiRel P phiAdj = fun u v ↦
      v ∈ P.part u ∨ ∃ j₁ j₂ : Fin k, u = Sum.inr j₁ ∧ v = Sum.inr j₂ ∧ phiAdj j₁ j₂ := by
  funext u v; rw [bPhiRel]
@[simp] theorem bPhiRel_apply {r k : ℕ} (P : Finpartition (univ : Finset (Fin r ⊕ Fin k)))
    (phiAdj : Fin k → Fin k → Prop) (u v : Fin r ⊕ Fin k) : bPhiRel P phiAdj u v ↔
      v ∈ P.part u ∨ ∃ j₁ j₂ : Fin k, u = Sum.inr j₁ ∧ v = Sum.inr j₂ ∧ phiAdj j₁ j₂ := by
  rw [bPhiRel]

/-- Connected `B`-contraction predicate: `P` is a pairing, every component contains an external
`B`-leg, and no two external `B`-legs pair directly (except `r = 2, k = 0`). -/
def IsConnectedBContraction {r k : ℕ} (phiAdj : Fin k → Fin k → Prop)
    (P : Finpartition (univ : Finset (Fin r ⊕ Fin k))) : Prop :=
  P.IsPairing ∧
    (∀ v : Fin r ⊕ Fin k, ∃ i : Fin r, Relation.EqvGen (bPhiRel P phiAdj) (Sum.inl i) v) ∧
    ((r = 2 ∧ k = 0) ∨ ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂)
theorem isConnectedBContraction_def {r k : ℕ} (phiAdj : Fin k → Fin k → Prop) :
    IsConnectedBContraction (r := r) (k := k) phiAdj = fun P ↦ P.IsPairing ∧
      (∀ v : Fin r ⊕ Fin k, ∃ i : Fin r, Relation.EqvGen (bPhiRel P phiAdj) (Sum.inl i) v) ∧
      ((r = 2 ∧ k = 0) ∨ ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂) := by
  funext P; rw [IsConnectedBContraction]
@[simp] theorem isConnectedBContraction_iff {r k : ℕ} (phiAdj : Fin k → Fin k → Prop)
    (P : Finpartition (univ : Finset (Fin r ⊕ Fin k))) :
    IsConnectedBContraction phiAdj P ↔ P.IsPairing ∧
      (∀ v : Fin r ⊕ Fin k, ∃ i : Fin r, Relation.EqvGen (bPhiRel P phiAdj) (Sum.inl i) v) ∧
      ((r = 2 ∧ k = 0) ∨ ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂) := by
  rw [IsConnectedBContraction]

private lemma eqvGen_mem_iff {α : Type*} (R : α → α → Prop) (S : Set α)
    (hS : ∀ a b, R a b → (a ∈ S ↔ b ∈ S)) {u v : α} (h : Relation.EqvGen R u v) :
    u ∈ S ↔ v ∈ S := by
  induction h with
  | rel a b hab => exact hS a b hab
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Single-component connectedness (`0 < r`) implies `IsConnectedBContraction`. -/
theorem isConnectedBContraction_of_connected {r k : ℕ} (hr : 0 < r)
    (phiAdj : Fin k → Fin k → Prop) {P : Finpartition (univ : Finset (Fin r ⊕ Fin k))}
    (hP : P.IsPairing) (hconn : ∀ u v, Relation.EqvGen (bPhiRel P phiAdj) u v) :
    IsConnectedBContraction phiAdj P := by
  refine ⟨hP, fun v ↦ ⟨⟨0, hr⟩, hconn _ v⟩, ?_⟩
  by_cases hne : ∃ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) ∧ i₁ ≠ i₂
  · left; rcases hne with ⟨i₁, i₂, hmem, hi⟩
    have hp2 : P.part (Sum.inl i₂) = {Sum.inl i₁, Sum.inl i₂} := by
      rw [hP.part_eq_pair (Sum.inl i₂), (hP.toPerfectMatching_apply_eq_iff _ _).mpr
        ⟨hmem, fun h ↦ hi (Sum.inl.inj h)⟩]; ext x; simp [or_comm]
    have hp1 : P.part (Sum.inl i₁) = {Sum.inl i₁, Sum.inl i₂} := by
      rw [P.part_eq_of_mem (P.part_mem.mpr (mem_univ _)) hmem, hp2]
    have hall : ∀ v : Fin r ⊕ Fin k, v = Sum.inl i₁ ∨ v = Sum.inl i₂ := fun v ↦ by
      refine (eqvGen_mem_iff _ {Sum.inl i₁, Sum.inl i₂} (fun a b hab ↦ ?_)
        (hconn (Sum.inl i₁) v)).mp (.inl rfl)
      rcases hab with hab | ⟨_, _, rfl, rfl, _⟩
      · constructor
        · rintro (rfl | rfl) <;> simpa [hp1, hp2] using hab
        · rw [Finpartition.mem_part_comm] at hab; rintro (rfl | rfl) <;> simpa [hp1, hp2] using hab
      · simp
    refine ⟨?_, by_contra fun hk0 ↦ by
      rcases hall (Sum.inr ⟨0, Nat.pos_of_ne_zero hk0⟩) with h | h <;> cases h⟩
    have hc : Fintype.card (Fin r) = #{i₁, i₂} := by
      rw [← card_univ]; congr 1; ext i; rcases hall (Sum.inl i) with h | h <;> simp [Sum.inl.inj h]
    rw [card_pair hi, Fintype.card_fin] at hc; exact hc
  · right; push Not at hne; exact hne

private lemma partnerInr_exists {r k : ℕ} {P : Finpartition (univ : Finset (Fin r ⊕ Fin k))}
    (hP : P.IsPairing) (hno : ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂)
    (i : Fin r) : ∃ j : Fin k, hP.toPerfectMatching.val (Sum.inl i) = Sum.inr j := by
  rcases h : hP.toPerfectMatching.val (Sum.inl i) with i' | j
  · have hm : Sum.inl i' ∈ P.part (Sum.inl i) := by rw [hP.part_eq_pair, ← h]; simp
    exact absurd (h.trans (congrArg Sum.inl (hno i' i hm))) (hP.toPerfectMatching.apply_ne _)
  · exact ⟨j, rfl⟩
private noncomputable def partnerInr {r k : ℕ}
    {P : Finpartition (univ : Finset (Fin r ⊕ Fin k))} (hP : P.IsPairing)
    (hno : ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂) (i : Fin r) : Fin k :=
  (partnerInr_exists hP hno i).choose
private lemma partnerInr_spec {r k : ℕ} {P : Finpartition (univ : Finset (Fin r ⊕ Fin k))}
    (hP : P.IsPairing) (hno : ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂)
    (i : Fin r) : hP.toPerfectMatching.val (Sum.inl i) = Sum.inr (partnerInr hP hno i) :=
  (partnerInr_exists hP hno i).choose_spec
private lemma partnerInr_injective {r k : ℕ} {P : Finpartition (univ : Finset (Fin r ⊕ Fin k))}
    (hP : P.IsPairing) (hno : ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂) :
    Function.Injective (partnerInr hP hno) := fun i₁ i₂ hij ↦ Sum.inl.inj <|
  hP.toPerfectMatching.val.injective <|
    (partnerInr_spec hP hno i₁).trans (hij ▸ (partnerInr_spec hP hno i₂).symm)

/-- For `k < r` (except `r = 2, k = 0`), no connected `B`-contraction pairing exists. -/
theorem not_isConnectedBContraction_of_lt {r k : ℕ} (hkr : k < r) (hnot : ¬ (r = 2 ∧ k = 0))
    (phiAdj : Fin k → Fin k → Prop) (P : Finpartition (univ : Finset (Fin r ⊕ Fin k))) :
    ¬ IsConnectedBContraction phiAdj P := by
  rintro ⟨hP, _, h20 | hno⟩
  · exact hnot h20
  · have hle := Fintype.card_le_of_injective _ (partnerInr_injective hP hno)
    simp only [Fintype.card_fin] at hle; omega

theorem isEmpty_isConnectedBContraction_of_lt {r k : ℕ} (hkr : k < r)
    (hnot : ¬ (r = 2 ∧ k = 0)) (phiAdj : Fin k → Fin k → Prop) :
    IsEmpty {P : Finpartition (univ : Finset (Fin r ⊕ Fin k)) //
      IsConnectedBContraction phiAdj P} :=
  ⟨fun ⟨P, hP⟩ ↦ not_isConnectedBContraction_of_lt hkr hnot phiAdj P hP⟩

/-- At `r = 2, k = 0`, there is a unique connected `B`-contraction pairing (bare propagator). -/
theorem card_isConnectedBContraction_two_zero (phiAdj : Fin 0 → Fin 0 → Prop) :
    Nat.card {P : Finpartition (univ : Finset (Fin 2 ⊕ Fin 0)) //
      IsConnectedBContraction phiAdj P} = 1 := by
  classical
  have hc : Fintype.card (TauCeti.PerfectMatching (Fin 2 ⊕ Fin 0)) = 1 := by
    rw [TauCeti.card_perfectMatching (Fin 2 ⊕ Fin 0) (m := 1) (by simp)]; decide
  let _ := (Fintype.card_eq_one_iff_nonempty_unique.mp hc).some
  let D : TauCeti.PerfectMatching (Fin 2 ⊕ Fin 0) := default
  let P₀ : {P : Finpartition (univ : Finset (Fin 2 ⊕ Fin 0)) //
      IsConnectedBContraction phiAdj P} :=
    ⟨D.toFinpartition, D.isPairing_toFinpartition,
      fun v ↦ match v with
        | .inl i => ⟨i, .refl _⟩
        | .inr j => j.elim0,
      .inl ⟨rfl, rfl⟩⟩
  let _ : Unique {P : Finpartition (univ : Finset (Fin 2 ⊕ Fin 0)) //
      IsConnectedBContraction phiAdj P} := ⟨⟨P₀⟩, fun ⟨P, hP⟩ ↦ Subtype.ext <| by
    have hsub : hP.1.toPerfectMatching = D := Subsingleton.elim _ _
    dsimp only [P₀]; rw [← hP.1.toFinpartition_toPerfectMatching, hsub]⟩
  exact Nat.card_unique

private def permToMatching {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    TauCeti.PerfectMatching (Fin r ⊕ Fin r) :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun u ↦ match u with | Sum.inl i => Sum.inr (σ i) | Sum.inr j => Sum.inl (σ.symm j))
    (fun u ↦ by cases u <;> simp) (fun u ↦ by cases u <;> simp)
private lemma permToMatching_apply {r : ℕ} (σ : Equiv.Perm (Fin r)) (u : Fin r ⊕ Fin r) :
    (permToMatching σ).val u =
      match u with | Sum.inl i => Sum.inr (σ i) | Sum.inr j => Sum.inl (σ.symm j) :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ u
private lemma no_self_inl_of_perm {r : ℕ} (σ : Equiv.Perm (Fin r)) (i₁ i₂ : Fin r)
    (hm : Sum.inl i₁ ∈ (permToMatching σ).toFinpartition.part (Sum.inl i₂)) : i₁ = i₂ := by
  rw [(permToMatching σ).part_toFinpartition] at hm; simpa [permToMatching_apply] using hm

/-- At `k = r`, connected `B`-contractions of `Fin r ⊕ Fin r` biject with `Equiv.Perm (Fin r)`. -/
noncomputable def isConnectedBContractionPermEquiv (r : ℕ) (phiAdj : Fin r → Fin r → Prop) :
    {P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) //
      IsConnectedBContraction phiAdj P} ≃ Equiv.Perm (Fin r) where
  toFun P :=
    have hno := P.2.2.2.elim (fun ⟨_, hr0⟩ i₁ ↦ Fin.elim0 (hr0 ▸ i₁)) id
    Equiv.ofBijective (partnerInr P.2.1 hno)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨partnerInr_injective P.2.1 hno, rfl⟩)
  invFun σ :=
    ⟨(permToMatching σ).toFinpartition, (permToMatching σ).isPairing_toFinpartition, fun v ↦ by
      rcases v with i | j
      · exact ⟨i, .refl _⟩
      · exact ⟨σ.symm j, Relation.EqvGen.rel _ _ (.inl <| by
          rw [(permToMatching σ).part_toFinpartition]; simp [permToMatching_apply])⟩,
      .inr (no_self_inl_of_perm σ)⟩
  left_inv P := by
    apply Subtype.ext; dsimp only; have hP := P.2.1
    conv_rhs => rw [← hP.toFinpartition_toPerfectMatching]
    congr 1; apply Subtype.ext; ext u
    have hno := P.2.2.2.elim (fun ⟨_, hr0⟩ i₁ ↦ Fin.elim0 (hr0 ▸ i₁)) id
    rcases u with i | j
    · simp [permToMatching_apply, partnerInr_spec hP hno i]
    · simp only [permToMatching_apply]
      let fBij := Equiv.ofBijective (partnerInr hP hno)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨partnerInr_injective hP hno, rfl⟩)
      set i := fBij.symm j
      have hspec := partnerInr_spec hP hno i
      change hP.toPerfectMatching.val (Sum.inl i) = Sum.inr (fBij i) at hspec
      rw [fBij.apply_symm_apply] at hspec
      exact (hP.toPerfectMatching.apply_eq_of_apply_eq hspec).symm
  right_inv σ := Equiv.ext fun i ↦ by
    have hspec := partnerInr_spec (permToMatching σ).isPairing_toFinpartition
      (no_self_inl_of_perm σ) i
    rw [(permToMatching σ).toPerfectMatching_toFinpartition, permToMatching_apply] at hspec
    exact Sum.inr.inj hspec.symm

/-- At `k = r`, there are `r !` connected `B`-contraction pairings. -/
theorem card_isConnectedBContraction_eq_factorial (r : ℕ) (phiAdj : Fin r → Fin r → Prop) :
    Nat.card {P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) //
      IsConnectedBContraction phiAdj P} = Nat.factorial r := by
  rw [Nat.card_congr (isConnectedBContractionPermEquiv r phiAdj), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

theorem card_filter_isConnectedBContraction_eq_factorial (r : ℕ) (phiAdj : Fin r → Fin r → Prop)
    [DecidablePred (IsConnectedBContraction (r := r) (k := r) phiAdj)] :
    #(univ.filter fun P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) ↦
      IsConnectedBContraction phiAdj P) = Nat.factorial r := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_isConnectedBContraction_eq_factorial]

/-- Dividing the `r !` Wick `B`-contractions by the Taylor weight `r !` equals `1`. -/
theorem bContractionWeight_eq_one (r : ℕ) (phiAdj : Fin r → Fin r → Prop) :
    (Nat.factorial r : ℝ)⁻¹ * (Nat.card {P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) //
      IsConnectedBContraction phiAdj P} : ℝ) = 1 := by
  rw [card_isConnectedBContraction_eq_factorial]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))

/-! ### 2. `α`-Expansion and Master Equation (Eq. (228)) -/

/-- Truncated formal `α`-expansion `∑ k ≤ N, (k ! : ℝ)⁻¹ * α ^ k * corrTerm k`. -/
noncomputable def alphaExpansion (corrTerm : ℕ → ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  ∑ k ∈ range (N + 1), (Nat.factorial k : ℝ)⁻¹ * α ^ k * corrTerm k
theorem alphaExpansion_def (corrTerm : ℕ → ℝ) (N : ℕ) : alphaExpansion corrTerm N =
    fun α ↦ ∑ k ∈ range (N + 1), (Nat.factorial k : ℝ)⁻¹ * α ^ k * corrTerm k := by
  funext α; rw [alphaExpansion]
@[simp] theorem alphaExpansion_apply (corrTerm : ℕ → ℝ) (N : ℕ) (α : ℝ) :
    alphaExpansion corrTerm N α =
      ∑ k ∈ range (N + 1), (Nat.factorial k : ℝ)⁻¹ * α ^ k * corrTerm k := by rw [alphaExpansion]

/-- Differentiating `alphaExpansion corrTerm N` `r` times at `α = 0` isolates the `k = r` term. -/
theorem inv_factorial_mul_iteratedDeriv_alphaExpansion (corrTerm : ℕ → ℝ) {r N : ℕ}
    (hrN : r ≤ N) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (alphaExpansion corrTerm N) 0 =
      (Nat.factorial r : ℝ)⁻¹ * corrTerm r := by
  have hsum : iteratedDeriv r (alphaExpansion corrTerm N) 0 = corrTerm r := by
    rw [show alphaExpansion corrTerm N = fun α ↦ ∑ k ∈ range (N + 1),
        ((Nat.factorial k : ℝ)⁻¹ * corrTerm k) * α ^ k from funext fun α ↦ by
      simp only [alphaExpansion_apply]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [iteratedDeriv_fun_sum (fun k _ ↦ by fun_prop), Finset.sum_eq_single r]
    · rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow, Nat.descFactorial_self,
        Nat.sub_self, pow_zero, mul_one]
      have hrf : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      field_simp
    · intro k _ hkr; rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow]
      rcases lt_or_gt_of_ne hkr with hlt | hgt
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
      · rw [zero_pow (Nat.sub_pos_of_lt hgt).ne']; simp
    · intro hr; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hrN)) hr
  rw [hsum]

/-- Master Equation (Eq. (228)): `(r !)⁻¹ ∂_α^r|_{α=0} ⟨B...B⟩ = obsCorr` with unit factor. -/
theorem master_equation_from_wick {r N : ℕ} (hrN : r ≤ N)
    (phiAdj : Fin r → Fin r → Prop) (corrTerm : ℕ → ℝ) (obsCorr : ℝ)
    (hkr : corrTerm r = (Nat.card {P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) //
      IsConnectedBContraction phiAdj P} : ℝ) * obsCorr) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (alphaExpansion corrTerm N) 0 = obsCorr := by
  rw [inv_factorial_mul_iteratedDeriv_alphaExpansion corrTerm hrN, hkr, ← mul_assoc,
    bContractionWeight_eq_one, one_mul]

/-! ### 3. QFT Wick-Contraction Derivation of `hkr` and the Master Equation (Section 3) -/

/-- When `0 < r`, `0 < k`, and the internal `φ`-adjacency `phiAdj` is connected on `Fin k`,
`IsConnectedBContraction phiAdj P` is equivalent to single-component connectedness of
`bPhiRel P phiAdj` together with `P.IsPairing`. -/
theorem isConnectedBContraction_iff_connected {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (phiAdj : Fin k → Fin k → Prop) (hphi : ∀ j₁ j₂ : Fin k, Relation.EqvGen phiAdj j₁ j₂)
    {P : Finpartition (univ : Finset (Fin r ⊕ Fin k))} :
    IsConnectedBContraction phiAdj P ↔
      P.IsPairing ∧ ∀ u v : Fin r ⊕ Fin k, Relation.EqvGen (bPhiRel P phiAdj) u v := by
  constructor
  · rintro ⟨hP, hreach, h2⟩
    refine ⟨hP, fun u v ↦ ?_⟩
    obtain ⟨i₁, hi₁⟩ := hreach u
    obtain ⟨i₂, hi₂⟩ := hreach v
    obtain ⟨j₀⟩ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have liftPhi : ∀ {a b : Fin k},
        Relation.EqvGen phiAdj a b →
          Relation.EqvGen (bPhiRel P phiAdj) (Sum.inr a) (Sum.inr b) := by
      intro a b hab
      induction hab with
      | rel x y hxy => exact Relation.EqvGen.rel _ _ (.inr ⟨x, y, rfl, rfl, hxy⟩)
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    have hno : ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂ := by
      intro a b hmem
      rcases h2 with ⟨_, hk0⟩ | h
      · omega
      · exact h a b hmem
    have h_to_j0 : ∀ i : Fin r,
        Relation.EqvGen (bPhiRel P phiAdj) (Sum.inl i) (Sum.inr j₀) := by
      intro i
      obtain ⟨j, hj⟩ := partnerInr_exists hP hno i
      have hpart : Sum.inr j ∈ P.part (Sum.inl i) := by
        rw [hP.part_eq_pair (Sum.inl i), hj]; simp
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (.inl hpart))
        (liftPhi (hphi j j₀))
    exact Relation.EqvGen.trans _ _ _ hi₁.symm
      (Relation.EqvGen.trans _ _ _ (h_to_j0 i₁)
        (Relation.EqvGen.trans _ _ _ (h_to_j0 i₂).symm hi₂))
  · rintro ⟨hP, hconn⟩
    exact isConnectedBContraction_of_connected hr phiAdj hP hconn

/-- Site indexing map for `r` external `B`-legs and `k` internal `Bφⁿ` vertices. -/
def siteIdx {V : Type*} {r k : ℕ} (xs : Fin r → V) (ys : Fin k → V) :
    Fin r ⊕ Fin k → V :=
  Sum.elim xs ys

/-- Free `B`-propagator pairing kernel `δ_{site u, site v}` (Eq. (7)). -/
def bPropagatorKernel {V : Type*} [DecidableEq V] {r k : ℕ}
    (xs : Fin r → V) (ys : Fin k → V) (u v : Fin r ⊕ Fin k) : ℝ :=
  if siteIdx xs ys u = siteIdx xs ys v then 1 else 0

theorem bPropagatorKernel_def {V : Type*} [DecidableEq V] {r k : ℕ}
    (xs : Fin r → V) (ys : Fin k → V) :
    bPropagatorKernel xs ys = fun u v ↦ if siteIdx xs ys u = siteIdx xs ys v then 1 else 0 := by
  funext u v; rw [bPropagatorKernel]

private lemma prod_b_eval_siteIdx {V : Type*} {r k : ℕ} (xs : Fin r → V) (ys : Fin k → V)
    (B : EuclideanSpace ℝ V) :
    (∏ u : Fin r ⊕ Fin k, B (siteIdx xs ys u)) =
      (∏ i : Fin r, B (xs i)) * (∏ j : Fin k, B (ys j)) := by
  rw [Fintype.prod_sum_type]; rfl

/-- **Gaussian Wick Expansion (Isserlis' Theorem) for `r` external `B`-legs and `k` `B`-vertices**:
under the centered unit-covariance Gaussian `B ~ N(0, I)` (`Δ_{BB}(x-y) = δ_{x,y}`, Eq. (7)),
the `B`-expectation of `(∏ i, B(xs i)) * (∑ y, B(y) c(y))^k` expands as a sum over all Wick
pair partitions `P` of `Fin r ⊕ Fin k` weighted by `B`-propagator `δ`-contractions. -/
theorem integral_bField_mul_pow_sum_eq_isserlis {V : Type*} [Fintype V] [DecidableEq V]
    (r k : ℕ) (xs : Fin r → V) (c : V → ℝ) :
    ∫ B : EuclideanSpace ℝ V, (∏ i : Fin r, B (xs i)) * (∑ y : V, B y * c y) ^ k
        ∂(ProbabilityTheory.multivariateGaussian 0 1) =
      ∑ ys : Fin k → V, (∏ j : Fin k, c (ys j)) *
        ∑ P ∈ univ.filter (fun P : Finpartition (univ : Finset (Fin r ⊕ Fin k)) ↦ P.IsPairing),
          ∏ e ∈ P.parts, ProbabilityTheory.pairBlockWeight (bPropagatorKernel xs ys) e := by
  have hsum_pow : ∀ B : EuclideanSpace ℝ V,
      (∑ y : V, B y * c y) ^ k = ∑ ys : Fin k → V, (∏ j : Fin k, c (ys j)) *
        (∏ j : Fin k, B (ys j)) := by
    intro B
    rw [Finset.sum_pow' (s := univ) (f := fun y ↦ B y * c y) k]
    refine Finset.sum_congr rfl fun ys _ ↦ ?_
    rw [Finset.prod_mul_distrib, mul_comm]
  have hint_term : ∀ ys : Fin k → V, MeasureTheory.Integrable
      (fun B : EuclideanSpace ℝ V ↦ (∏ j : Fin k, c (ys j)) *
        (∏ u : Fin r ⊕ Fin k, B (siteIdx xs ys u)))
      (ProbabilityTheory.multivariateGaussian 0 1) := fun ys ↦
    (ProbabilityTheory.integrable_prod_eval_multivariateGaussian_zero 1 univ
      (siteIdx xs ys)).const_mul _
  have h_eq : (fun B : EuclideanSpace ℝ V ↦
      (∏ i : Fin r, B (xs i)) * (∑ y : V, B y * c y) ^ k) =
      fun B : EuclideanSpace ℝ V ↦ ∑ ys : Fin k → V, (∏ j : Fin k, c (ys j)) *
        (∏ u : Fin r ⊕ Fin k, B (siteIdx xs ys u)) := by
    ext B
    rw [hsum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ys _ ↦ ?_
    rw [prod_b_eval_siteIdx]; ring
  rw [h_eq, MeasureTheory.integral_finsetSum _ (fun ys _ ↦ hint_term ys)]
  refine Finset.sum_congr rfl fun ys _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hIs := ProbabilityTheory.integral_prod_eval_multivariateGaussian_zero
    (S := (1 : Matrix V V ℝ)) Matrix.PosSemidef.one
    (univ : Finset (Fin r ⊕ Fin k)) (siteIdx xs ys)
  simpa [bPropagatorKernel_def, Matrix.one_apply] using hIs

/-- Connected `k`-th order `B`-contraction Wick correlation term at external sites `xs`
against connected `O`-correlators `connO` (excluding direct external-external `B`-pairings). -/
noncomputable def wickConnectedBCorr {V : Type*} [Fintype V] [DecidableEq V]
    (r k : ℕ) (xs : Fin r → V)
    (connO : ∀ {m : ℕ}, (Fin m → V) → ℝ)
    (phiAdj : Fin k → Fin k → Prop) : ℝ := by
  classical
  exact ∑ ys : Fin k → V, connO ys *
    ∑ P : Finpartition (univ : Finset (Fin r ⊕ Fin k)),
      if IsConnectedBContraction phiAdj P ∧
          (∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂) then
        ∏ e ∈ P.parts, ProbabilityTheory.pairBlockWeight (bPropagatorKernel xs ys) e
      else 0

private lemma pairBlockWeight_bPropagator_perm {V : Type*} [DecidableEq V]
    {r : ℕ} (xs ys : Fin r → V) (σ : Equiv.Perm (Fin r)) :
    ∏ e ∈ (permToMatching σ).toFinpartition.parts,
        ProbabilityTheory.pairBlockWeight (bPropagatorKernel xs ys) e =
      if ∀ i : Fin r, ys (σ i) = xs i then 1 else 0 := by
  let P := (permToMatching σ).toFinpartition
  have hP : P.IsPairing := (permToMatching σ).isPairing_toFinpartition
  have hinj : Function.Injective (fun i : Fin r ↦ P.part (Sum.inl i)) := by
    intro i₁ i₂ heq
    dsimp only at heq
    have hself : Sum.inl i₁ ∈ P.part (Sum.inl i₁) := by
      rw [hP.part_eq_pair]; simp
    have hmem : Sum.inl i₁ ∈ P.part (Sum.inl i₂) := by
      rw [← heq]; exact hself
    exact no_self_inl_of_perm σ i₁ i₂ hmem
  have hparts : P.parts = univ.image (fun i : Fin r ↦ P.part (Sum.inl i)) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro he
      obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts he
      have hpe : P.part u = e := P.part_eq_of_mem he hu
      rcases u with i | j
      · exact ⟨i, hpe⟩
      · refine ⟨σ.symm j, ?_⟩
        rw [← hpe]
        refine P.part_eq_of_mem (P.part_mem.mpr (mem_univ _)) ?_
        rw [(permToMatching σ).part_toFinpartition]
        simp [permToMatching_apply]
    · rintro ⟨i, rfl⟩
      exact P.part_mem.mpr (mem_univ _)
  rw [hparts, Finset.prod_image (fun i₁ _ i₂ _ h ↦ hinj h)]
  have hterm : ∀ i : Fin r,
      ProbabilityTheory.pairBlockWeight (bPropagatorKernel xs ys) (P.part (Sum.inl i)) =
        if ys (σ i) = xs i then 1 else 0 := by
    intro i
    have hpi : P.part (Sum.inl i) = {Sum.inl i, Sum.inr (σ i)} := by
      rw [hP.part_eq_pair (Sum.inl i), (permToMatching σ).toPerfectMatching_toFinpartition,
        permToMatching_apply]
    have hsym : bPropagatorKernel xs ys (Sum.inl i) (Sum.inr (σ i)) =
        bPropagatorKernel xs ys (Sum.inr (σ i)) (Sum.inl i) := by
      simp [bPropagatorKernel_def, eq_comm]
    rw [hpi, ProbabilityTheory.pairBlockWeight_pair (by simp) hsym]
    simp only [bPropagatorKernel_def, siteIdx, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ ↦ by simp [h i]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

/-- For `k < r`, `wickConnectedBCorr` vanishes identically (no `B`-vertex can avoid external
`B`-pairings when `k < r`). -/
theorem wickConnectedBCorr_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {r k : ℕ} (hkr : k < r) (xs : Fin r → V)
    (connO : ∀ {m : ℕ}, (Fin m → V) → ℝ) (phiAdj : Fin k → Fin k → Prop) :
    wickConnectedBCorr r k xs connO phiAdj = 0 := by
  classical
  unfold wickConnectedBCorr
  have hnone : ∀ P : Finpartition (univ : Finset (Fin r ⊕ Fin k)),
      ¬ (IsConnectedBContraction phiAdj P ∧
        (∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂)) := by
    rintro P ⟨⟨hP, _⟩, hno⟩
    exact absurd (Fintype.card_le_of_injective _ (partnerInr_injective hP hno)) (by simp [hkr])
  refine Finset.sum_eq_zero fun ys _ ↦ mul_eq_zero_of_right _ ?_
  exact Finset.sum_eq_zero fun P _ ↦ by
    split_ifs with h
    · exact absurd h (hnone P)
    · rfl

/-- **Derivation of `hkr` from Wick's Theorem and `B`-propagator `δ`-collapse**: at order `k = r`,
summing over the `r !` connected `B`-contractions collapses each `δ(xᵢ, y_{σ(i)})`, proving
`wickConnectedBCorr r r = Nat.card {P // IsConnectedBContraction phiAdj P} * connO xs`. -/
theorem wickConnectedBCorr_self {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (xs : Fin r → V) (connO : ∀ {m : ℕ}, (Fin m → V) → ℝ)
    (hconnO_sym : ∀ (σ : Equiv.Perm (Fin r)) (ys : Fin r → V), connO (ys ∘ σ) = connO ys)
    (phiAdj : Fin r → Fin r → Prop) :
    wickConnectedBCorr r r xs connO phiAdj =
      (Nat.card {P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) //
        IsConnectedBContraction phiAdj P} : ℝ) * connO xs := by
  classical
  unfold wickConnectedBCorr
  have hfilt : ∀ ys : Fin r → V,
      (∑ P : Finpartition (univ : Finset (Fin r ⊕ Fin r)),
        if IsConnectedBContraction phiAdj P ∧
            (∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂) then
          ∏ e ∈ P.parts, ProbabilityTheory.pairBlockWeight (bPropagatorKernel xs ys) e
        else 0) =
      ∑ P ∈ univ.filter (fun P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) ↦
        IsConnectedBContraction phiAdj P),
        ∏ e ∈ P.parts, ProbabilityTheory.pairBlockWeight (bPropagatorKernel xs ys) e := by
    intro ys
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    rintro ⟨_, _, h2 | hno⟩
    · intro i₁ i₂ _
      rcases h2 with ⟨_, hr0⟩
      exact Fin.elim0 (hr0 ▸ i₁)
    · exact hno
  simp_rw [hfilt, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hP_sum : ∀ P : Finpartition (univ : Finset (Fin r ⊕ Fin r)),
      IsConnectedBContraction phiAdj P →
      (∑ ys : Fin r → V, connO ys *
        ∏ e ∈ P.parts, ProbabilityTheory.pairBlockWeight (bPropagatorKernel xs ys) e) =
        connO xs := by
    intro P hP
    let σ := isConnectedBContractionPermEquiv r phiAdj ⟨P, hP⟩
    have hPeq : P = (permToMatching σ).toFinpartition := by
      have hinv := (isConnectedBContractionPermEquiv r phiAdj).left_inv ⟨P, hP⟩
      exact (congrArg Subtype.val hinv).symm
    rw [hPeq]
    simp_rw [pairBlockWeight_bPropagator_perm xs _ σ]
    have hsingle : (∑ ys : Fin r → V, connO ys *
        (if ∀ i : Fin r, ys (σ i) = xs i then (1 : ℝ) else 0)) = connO (xs ∘ σ.symm) := by
      rw [Finset.sum_eq_single (xs ∘ σ.symm)]
      · simp
      · intro ys _ hne
        have hnot : ¬ ∀ i : Fin r, ys (σ i) = xs i := by
          intro h
          apply hne
          ext j
          simpa using h (σ.symm j)
        simp [hnot]
      · intro hmem; exact absurd (mem_univ _) hmem
    rw [hsingle]
    simpa [Function.comp_def] using (hconnO_sym σ (xs ∘ σ.symm)).symm
  calc
    ∑ P ∈ univ.filter (fun P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) ↦
        IsConnectedBContraction phiAdj P),
      ∑ ys : Fin r → V, connO ys *
        ∏ e ∈ P.parts, ProbabilityTheory.pairBlockWeight (bPropagatorKernel xs ys) e
      = ∑ _P ∈ univ.filter (fun P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) ↦
          IsConnectedBContraction phiAdj P), connO xs := by
        refine Finset.sum_congr rfl fun P hP ↦ hP_sum P (Finset.mem_filter.mp hP).2
    _ = (Nat.card {P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) //
          IsConnectedBContraction phiAdj P} : ℝ) * connO xs := by
        rw [Finset.sum_const, nsmul_eq_mul, card_filter_isConnectedBContraction_eq_factorial,
          card_isConnectedBContraction_eq_factorial]

/-- **QFT Wick-Contraction Proof of the Master Equation (Eq. (10)) without an assumed `hkr`**:
derives the order-`r` proportionality `corrTerm r = r! * connO xs` directly from the Isserlis
`B`-propagator Wick contraction (`integral_bField_mul_pow_sum_eq_isserlis` /
`wickConnectedBCorr_self`), then extracts the `α^r / r!` Taylor coefficient. -/
theorem master_equation_from_wick_qft {V : Type*} [Fintype V] [DecidableEq V]
    {r N : ℕ} (hrN : r ≤ N) (xs : Fin r → V)
    (connO : ∀ {m : ℕ}, (Fin m → V) → ℝ)
    (hconnO_sym : ∀ (σ : Equiv.Perm (Fin r)) (ys : Fin r → V), connO (ys ∘ σ) = connO ys)
    (phiAdj : ∀ k, Fin k → Fin k → Prop) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r
      (alphaExpansion (fun k ↦ wickConnectedBCorr r k xs connO (phiAdj k)) N) 0 =
      connO xs :=
  master_equation_from_wick hrN (phiAdj r)
    (fun k ↦ wickConnectedBCorr r k xs connO (phiAdj k)) (connO xs)
    (wickConnectedBCorr_self xs connO hconnO_sym (phiAdj r))

end Papers.arxiv_2501_17138
