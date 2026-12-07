module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550, https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15550.WordNonLinking

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Positive-or-Commutator Dichotomy for Non-Linking Words

This module proves the first half of the forward combinatorial planar-boundary non-linking
classification (Buser–Semmler, Theorem 6.2): every primitive, cyclically reduced, non-linking word
over `{a, b, a⁻¹, b⁻¹}` admits a `D_4` generator renaming after which it is either cyclically
rotated to the commutator `[a, b, a⁻¹, b⁻¹]` or positive (containing only `{a, b}`).

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

public section

/-! ## 1. Renaming Combinators and Basic Ray Lemmas -/

/-- Identity generator renaming. -/
def renId : GenRenaming where
  toFun := id
  map_inv _ := rfl
  bijective := Function.bijective_id

/-- Evaluation of `renId` on any letter. -/
@[simp] theorem renId_apply (x : Letter) : renId x = x := by simp [renId]

/-- Composition of two generator renamings. -/
def renComp (τ σ : GenRenaming) : GenRenaming where
  toFun x := τ (σ x)
  map_inv x := by rw [σ.map_inv, τ.map_inv]
  bijective := τ.bijective.comp σ.bijective

/-- Evaluation of `renComp` on any letter. -/
@[simp] theorem renComp_apply (τ σ : GenRenaming) (x : Letter) :
    renComp τ σ x = τ (σ x) := by simp [renComp]

/-- Generator renaming swapping `a ↔ b` and `a⁻¹ ↔ b⁻¹`. -/
def renSwapAB : GenRenaming where
  toFun x := (1 - x.1, x.2)
  map_inv x := by rcases x with ⟨i, s⟩; simp [letterInv_def]
  bijective := by
    have hinv : Function.Involutive (fun x : Letter ↦ (1 - x.1, x.2)) := by
      rintro ⟨i, s⟩; fin_cases i <;> rfl
    exact hinv.bijective

private def renFlipAll : GenRenaming where
  toFun := letterInv
  map_inv _ := rfl
  bijective := Function.Involutive.bijective letterInv_letterInv

private def renFlipB : GenRenaming where
  toFun x := if x.1 = 1 then letterInv x else x
  map_inv x := by
    rcases letter_cases x with rfl | rfl | rfl | rfl <;>
      simp [letA_def, letAInv_def, letB_def, letBInv_def, letterInv_def]
  bijective := by
    have hinv : Function.Involutive (fun x : Letter ↦ if x.1 = 1 then letterInv x else x) := by
      intro x; rcases letter_cases x with rfl | rfl | rfl | rfl <;>
        simp [letA_def, letAInv_def, letB_def, letBInv_def, letterInv_def]
    exact hinv.bijective

private def renFlipA : GenRenaming := renComp renFlipB renFlipAll

/-- `renSwapAB` maps `letA` to `letB`. -/
theorem renSwapAB_letA : renSwapAB letA = letB := by simp [renSwapAB, letA_def, letB_def]

/-- `renSwapAB` maps `letB` to `letA`. -/
theorem renSwapAB_letB : renSwapAB letB = letA := by simp [renSwapAB, letA_def, letB_def]

private theorem renSwapAB_letAInv : renSwapAB letAInv = letBInv := by
  simp [renSwapAB, letAInv_def, letBInv_def]

private theorem renSwapAB_letBInv : renSwapAB letBInv = letAInv := by
  simp [renSwapAB, letAInv_def, letBInv_def]

/-- Extract the pairwise non-linking condition from `IsNonLinkingWord`. -/
theorem not_raysLink_of_nl {w : List Letter} (hnl : IsNonLinkingWord w) (i j : ℕ) :
    ¬ RaysLink
      (backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hnl.isCycReduced.ne_nil))
      (forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hnl.isCycReduced.ne_nil))
      (backwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hnl.isCycReduced.ne_nil))
      (forwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hnl.isCycReduced.ne_nil)) :=
  (isNonLinkingWord_def w ▸ hnl).2 i j

private theorem rayLt_of_ne_zero {α β : ℕ → Letter} (hne : α 0 ≠ β 0) :
    rayLt α β ↔ (letterRank (α 0)).val < (letterRank (β 0)).val := by
  refine ⟨fun h ↦ ?_, rayLt_of_letterRank_lt⟩
  have hle := letterRank_val_le_of_rayLt h
  have hnv : (letterRank (α 0)).val ≠ (letterRank (β 0)).val :=
    fun hv ↦ hne (letterRank_injective ((ZMod.val_injective 4) hv))
  omega

private theorem rayCycLt_same_ab {α β γ : ℕ → Letter} (h0 : α 0 = β 0) (hne : α 0 ≠ γ 0) :
    rayCycLt α β γ ↔ rayLt α β := by
  have hnv : (letterRank (α 0)).val ≠ (letterRank (γ 0)).val :=
    fun hv ↦ hne (letterRank_injective ((ZMod.val_injective 4) hv))
  rcases lt_or_gt_of_ne hnv with hlt | hgt
  · have hαγ : rayLt α γ := rayLt_of_letterRank_lt hlt
    have hβγ : rayLt β γ := rayLt_of_letterRank_lt (h0 ▸ hlt)
    rw [rayCycLt_def]
    exact ⟨by rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
              · exact h
              · exact absurd hαγ (rayLt_asymm h)
              · exact absurd hαγ (rayLt_asymm h),
      fun h ↦ Or.inl ⟨h, hβγ⟩⟩
  · have hγα : rayLt γ α := rayLt_of_letterRank_lt hgt
    have hγβ : rayLt γ β := rayLt_of_letterRank_lt (h0 ▸ hgt)
    rw [rayCycLt_def]
    exact ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
              · exact absurd hγβ (rayLt_asymm h)
              · exact absurd hγβ (rayLt_asymm h)
              · exact h,
      fun h ↦ Or.inr (Or.inr ⟨hγα, h⟩)⟩

private theorem rayCycLt_same_bc {α β γ : ℕ → Letter} (h0 : β 0 = γ 0) (hne : β 0 ≠ α 0) :
    rayCycLt α β γ ↔ rayLt β γ :=
  ⟨fun h ↦ (rayCycLt_same_ab h0 hne).mp (rayCycLt_rot h),
   fun h ↦ rayCycLt_rot (rayCycLt_rot ((rayCycLt_same_ab h0 hne).mpr h))⟩

private theorem rayCycLt_or_swap {α β γ : ℕ → Letter}
    (hab : α ≠ β) (hbc : β ≠ γ) (hca : γ ≠ α) :
    rayCycLt α β γ ∨ rayCycLt α γ β := by
  rcases rayLt_trichotomous α β with h1 | rfl | h1
  · rcases rayLt_trichotomous β γ with h2 | rfl | h2
    · exact Or.inl (rayCycLt_def α β γ ▸ Or.inl ⟨h1, h2⟩)
    · exact absurd rfl hbc
    · rcases rayLt_trichotomous α γ with h3 | rfl | h3
      · exact Or.inr (rayCycLt_def α γ β ▸ Or.inl ⟨h3, h2⟩)
      · exact absurd rfl hca
      · exact Or.inl (rayCycLt_def α β γ ▸ Or.inr (Or.inr ⟨h3, h1⟩))
  · exact absurd rfl hab
  · rcases rayLt_trichotomous β γ with h2 | rfl | h2
    · rcases rayLt_trichotomous α γ with h3 | rfl | h3
      · exact Or.inr (rayCycLt_def α γ β ▸ Or.inr (Or.inr ⟨h1, h3⟩))
      · exact absurd rfl hca
      · exact Or.inl (rayCycLt_def α β γ ▸ Or.inr (Or.inl ⟨h2, h3⟩))
    · exact absurd rfl hbc
    · exact Or.inr (rayCycLt_def α γ β ▸ Or.inr (Or.inl ⟨h2, h1⟩))

private theorem zmod4_step_iff_cyc (r x y : ZMod 4) (hxr : x ≠ r) (hyr : y ≠ r) (hxy : x ≠ y) :
    (x - (r + 2 + 3)).val < (y - (r + 2 + 3)).val ↔
      (r.val < x.val ∧ x.val < y.val) ∨
      (x.val < y.val ∧ y.val < r.val) ∨
      (y.val < r.val ∧ r.val < x.val) := by
  fin_cases r <;> fin_cases x <;> fin_cases y <;>
    first | exact absurd rfl hxr | exact absurd rfl hyr | exact absurd rfl hxy | decide

private theorem rayLt_of_prepend_iff {ρ α β : ℕ → Letter}
    (hα : α 0 ≠ ρ 0) (hβ : β 0 ≠ ρ 0) (α' β' : ℕ → Letter)
    (hα0 : α' 0 = letterInv (ρ 0)) (hαs : ∀ n, α' (n + 1) = α n)
    (hβ0 : β' 0 = letterInv (ρ 0)) (hβs : ∀ n, β' (n + 1) = β n) :
    rayLt α' β' ↔ rayCycLt ρ α β := by
  by_cases h0 : α 0 = β 0
  · rw [rayCycLt_same_bc h0 hα, rayLt_def, rayLt_def]
    constructor
    · rintro ⟨n, hpre, hlt⟩
      cases n with
      | zero => simp [hα0, hβ0] at hlt
      | succ m =>
        cases m with
        | zero =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hα0, hβ0, hαs, hβs, h0] at hlt
          exact absurd hlt (lt_irrefl _)
        | succ k =>
          refine ⟨k + 1, fun j hj ↦ by simpa only [hαs, hβs] using hpre (j + 1) (by omega), ?_⟩
          have hk2 : k + 1 + 1 ≠ 0 := by omega
          have hk1 : k + 1 ≠ 0 := by omega
          simp only [hk2, hk1, ↓reduceIte, show k + 1 + 1 - 1 = k + 1 by omega,
            show k + 1 - 1 = k by omega, hαs, hβs] at hlt ⊢
          exact hlt
    · rintro ⟨n, hpre, hlt⟩
      cases n with
      | zero => simp [h0] at hlt
      | succ k =>
        refine ⟨k + 2, fun j hj ↦ ?_, ?_⟩
        · cases j with
          | zero => rw [hα0, hβ0]
          | succ m => rw [hαs, hβs]; exact hpre m (by omega)
        · have hk2 : k + 2 ≠ 0 := by omega
          have hk1 : k + 1 ≠ 0 := by omega
          simp only [hk2, hk1, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
            show k + 1 - 1 = k by omega, hαs, hβs] at hlt ⊢
          exact hlt
  · have hstep_iff : rayLt α' β' ↔
        stepRank (letterInv (ρ 0)) (α 0) < stepRank (letterInv (ρ 0)) (β 0) := by
      rw [rayLt_def]
      constructor
      · rintro ⟨n, hpre, hlt⟩
        cases n with
        | zero => simp [hα0, hβ0] at hlt
        | succ m =>
          cases m with
          | zero =>
            simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, hα0, hβ0, hαs, hβs] using hlt
          | succ k =>
            have h1 := hpre 1 (by omega); rw [hαs, hβs] at h1; exact absurd h1 h0
      · intro hlt
        refine ⟨1, fun k hk ↦ by rw [show k = 0 by omega, hα0, hβ0], ?_⟩
        simpa only [one_ne_zero, ↓reduceIte, Nat.sub_self, hα0, hβ0, hαs, hβs] using hlt
    rw [hstep_iff, stepRank_def, stepRank_def, letterRank_letterInv, rayCycLt_def,
      rayLt_of_ne_zero (Ne.symm hα), rayLt_of_ne_zero h0, rayLt_of_ne_zero hβ]
    exact zmod4_step_iff_cyc (letterRank (ρ 0)) (letterRank (α 0)) (letterRank (β 0))
      (fun h ↦ hα (letterRank_injective h))
      (fun h ↦ hβ (letterRank_injective h))
      (fun h ↦ h0 (letterRank_injective h))

/-! ## 2. Positive-or-Commutator Dichotomy -/

private def chordPair (w : List Letter) (hw : w ≠ []) (i : ℕ) : Finset (ZMod 4) :=
  {letterRank (backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) 0),
   letterRank (forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) 0)}

private theorem zmod4_pair_eq_02 (a b : ZMod 4) :
    ({a, b} : Finset (ZMod 4)) = {0, 2} → (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  simp only [Finset.Subset.antisymm_iff, Finset.subset_iff, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  revert a b; decide

private theorem zmod4_pair_eq_13 (a b : ZMod 4) :
    ({a, b} : Finset (ZMod 4)) = {1, 3} → (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
  simp only [Finset.Subset.antisymm_iff, Finset.subset_iff, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  revert a b; decide

private theorem no_both_diagonals {w : List Letter} (hnl : IsNonLinkingWord w) :
    (∀ i : ℕ, chordPair w hnl.isCycReduced.ne_nil i ≠ ({0, 2} : Finset (ZMod 4))) ∨
    (∀ j : ℕ, chordPair w hnl.isCycReduced.ne_nil j ≠ ({1, 3} : Finset (ZMod 4))) := by
  have hw := hnl.isCycReduced.ne_nil
  by_contra hboth; push Not at hboth
  rcases hboth with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  set u₁ := backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw)
  set v₁ := forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw)
  set u₂ := backwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw)
  set v₂ := forwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw)
  have h1 := zmod4_pair_eq_02 (letterRank (u₁ 0)) (letterRank (v₁ 0)) hi
  have h2 := zmod4_pair_eq_13 (letterRank (u₂ 0)) (letterRank (v₂ 0)) hj
  have hlink : RaysLink u₁ v₁ u₂ v₂ := by
    rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · exact raysLink_of_lt_lt_lt (rayLt_of_letterRank_lt (by rw [hu1, hu2]; decide))
        (rayLt_of_letterRank_lt (by rw [hu2, hv1]; decide))
        (rayLt_of_letterRank_lt (by rw [hv1, hv2]; decide))
    · rw [raysLink_comm_right]
      exact raysLink_of_lt_lt_lt (rayLt_of_letterRank_lt (by rw [hu1, hv2]; decide))
        (rayLt_of_letterRank_lt (by rw [hv2, hv1]; decide))
        (rayLt_of_letterRank_lt (by rw [hv1, hu2]; decide))
    · rw [raysLink_comm_left]
      exact raysLink_of_lt_lt_lt (rayLt_of_letterRank_lt (by rw [hv1, hu2]; decide))
        (rayLt_of_letterRank_lt (by rw [hu2, hu1]; decide))
        (rayLt_of_letterRank_lt (by rw [hu1, hv2]; decide))
    · rw [raysLink_comm_left, raysLink_comm_right]
      exact raysLink_of_lt_lt_lt (rayLt_of_letterRank_lt (by rw [hv1, hv2]; decide))
        (rayLt_of_letterRank_lt (by rw [hv2, hu1]; decide))
        (rayLt_of_letterRank_lt (by rw [hu1, hu2]; decide))
  exact not_raysLink_of_nl hnl i j hlink

private theorem chordPair_swapAB {w : List Letter} (hw : w ≠ []) (i : ℕ) :
    chordPair (w.map renSwapAB) (by simpa using hw) i = ({0, 2} : Finset (ZMod 4)) ↔
      chordPair w hw i = ({1, 3} : Finset (ZMod 4)) := by
  have hrank : ∀ x : Letter, letterRank (renSwapAB x) = 3 - letterRank x := by
    intro x; rcases letter_cases x with rfl | rfl | rfl | rfl
    · rw [renSwapAB_letA, letterRank_letB, letterRank_letA]; decide
    · rw [renSwapAB_letAInv, letterRank_letBInv, letterRank_letAInv]; decide
    · rw [renSwapAB_letB, letterRank_letA, letterRank_letB]; decide
    · rw [renSwapAB_letBInv, letterRank_letAInv, letterRank_letBInv]; decide
  have hfw : forwardRay ((w.map renSwapAB).rotate i)
      (by simpa [List.rotate_eq_nil_iff] using hw) 0 =
      renSwapAB (forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) 0) := by
    rw [forwardRay_rotate (w.map renSwapAB) (by simpa using hw), forwardRay_rotate w hw,
      forwardRay_apply, forwardRay_apply]
    simp
  have hbw : backwardRay ((w.map renSwapAB).rotate i)
      (by simpa [List.rotate_eq_nil_iff] using hw) 0 =
      renSwapAB (backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) 0) := by
    rw [backwardRay_rotate (w.map renSwapAB) (by simpa using hw) i 0,
      backwardRay_rotate w hw i 0]
    simp only [List.length_map, List.getElem_map, renSwapAB.map_inv]
  rw [chordPair, chordPair, hfw, hbw, hrank, hrank]
  generalize letterRank (backwardRay (w.rotate i) _ 0) = a
  generalize letterRank (forwardRay (w.rotate i) _ 0) = b
  simp only [Finset.Subset.antisymm_iff, Finset.subset_iff, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  revert a b; decide

private theorem corner_counts_balanced {w : List Letter} (hcyc : IsCycReduced w)
    (hd02 : ∀ i : ℕ, chordPair w hcyc.ne_nil i ≠ ({0, 2} : Finset (ZMod 4))) :
    (Finset.univ.filter fun i : Fin w.length ↦
      chordPair w hcyc.ne_nil i.val = ({0, 1} : Finset (ZMod 4))).card =
    (Finset.univ.filter fun i : Fin w.length ↦
      chordPair w hcyc.ne_nil i.val = ({2, 3} : Finset (ZMod 4))).card ∧
    (Finset.univ.filter fun i : Fin w.length ↦
      chordPair w hcyc.ne_nil i.val = ({1, 2} : Finset (ZMod 4))).card =
    (Finset.univ.filter fun i : Fin w.length ↦
      chordPair w hcyc.ne_nil i.val = ({3, 0} : Finset (ZMod 4))).card := by
  have hw := hcyc.ne_nil
  set N := w.length
  have hN : 0 < N := List.length_pos_of_ne_nil hw
  let rb : Fin N → ZMod 4 := fun i ↦
    letterRank (backwardRay (w.rotate i.val) (by simpa [List.rotate_eq_nil_iff] using hw) 0)
  let rf : Fin N → ZMod 4 := fun i ↦
    letterRank (forwardRay (w.rotate i.val) (by simpa [List.rotate_eq_nil_iff] using hw) 0)
  have hne_bf : ∀ i : Fin N, rb i ≠ rf i := by
    intro i h; have hEq := letterRank_injective h
    rw [backwardRay_rotate w hw i.val 0, forwardRay_rotate w hw, forwardRay_apply] at hEq
    simp only [Nat.zero_mod, Nat.sub_zero, zero_add] at hEq
    have hc := (isCycReduced_def w ▸ hcyc).2 ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN⟩
    have hmod1 : ((i.val + N - 1) % N + 1) % N = i.val % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + N - 1 + 1 = i.val + N by omega,
        Nat.add_mod_right]
    dsimp only [N] at hc hmod1
    exact (by simpa only [Fin.getElem_fin, hmod1] using hc : _ ≠ _) hEq
  let sh : Fin N ≃ Fin N :=
    { toFun := fun i ↦ ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩
      invFun := fun i ↦ ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN⟩
      left_inv := fun i ↦ by
        ext; simp only; have hi := i.isLt
        by_cases h1 : i.val + 1 < N
        · rw [Nat.mod_eq_of_lt h1, show i.val + 1 + N - 1 = i.val + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rw [show i.val + 1 = N by omega, Nat.mod_self, show 0 + N - 1 = i.val by omega,
            Nat.mod_eq_of_lt hi]
      right_inv := fun i ↦ by
        ext; simp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + N - 1 + 1 = i.val + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  have hsh : ∀ i : Fin N, rb (sh i) = rf i + 2 := fun i ↦ by
    dsimp only [rb, rf, sh, Equiv.coe_fn_mk]
    rw [backwardRay_rotate w hw, forwardRay_rotate w hw, forwardRay_apply]
    simp only [Nat.zero_mod, Nat.sub_zero, zero_add, letterRank_letterInv]
    have hi := i.isLt
    have hidx : ((i.val + 1) % N + N - 1) % N = i.val % N := by
      by_cases hlt : i.val + 1 < N
      · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + N - 1 = i.val + N by omega, Nat.add_mod_right]
      · rw [show i.val + 1 = N by omega, Nat.mod_self, show 0 + N - 1 = i.val by omega]
    congr 1
    exact congrArg (fun k : Fin w.length ↦ letterRank w[k.1])
      (Fin.ext (a := ⟨((i.val + 1) % N + N - 1) % N, Nat.mod_lt _ hN⟩)
        (b := ⟨i.val % N, Nat.mod_lt _ hN⟩) (by simpa [N] using hidx))
  have hcard_shift : ∀ r : ZMod 4,
      (Finset.univ.filter fun i : Fin N ↦ rb i = r).card =
      (Finset.univ.filter fun i : Fin N ↦ rf i = r + 2).card := fun r ↦ by
    refine Finset.card_bij (fun i _ ↦ sh.symm i) ?_ (fun _ _ _ _ h ↦ sh.symm.injective h) ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h1 := hsh (sh.symm i); rw [Equiv.apply_symm_apply, hi] at h1
      have : r + 2 = rf (sh.symm i) + (2 + 2) := by rw [← add_assoc, ← h1]
      rw [show (2 : ZMod 4) + 2 = 0 by decide, add_zero] at this; exact this.symm
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨sh j, ?_, sh.symm_apply_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsh, hj, add_assoc,
        show (2 : ZMod 4) + 2 = 0 by decide, add_zero]
  have hcard_mem : ∀ r : ZMod 4,
      (Finset.univ.filter fun i : Fin N ↦ r ∈ chordPair w hw i.val).card =
      (Finset.univ.filter fun i : Fin N ↦ rb i = r).card +
      (Finset.univ.filter fun i : Fin N ↦ rf i = r).card := fun r ↦ by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        chordPair, Finset.mem_insert, Finset.mem_singleton, rb, rf, eq_comm]
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne_bf i (h1.trans h2.symm)
  have h02_eq :
      (Finset.univ.filter fun i : Fin N ↦ (0 : ZMod 4) ∈ chordPair w hw i.val).card =
      (Finset.univ.filter fun i : Fin N ↦ (2 : ZMod 4) ∈ chordPair w hw i.val).card := by
    rw [hcard_mem 0, hcard_mem 2, hcard_shift 0, hcard_shift 2,
      show (0 : ZMod 4) + 2 = 2 by decide, show (2 : ZMod 4) + 2 = 0 by decide, add_comm]
  have h13_eq :
      (Finset.univ.filter fun i : Fin N ↦ (1 : ZMod 4) ∈ chordPair w hw i.val).card =
      (Finset.univ.filter fun i : Fin N ↦ (3 : ZMod 4) ∈ chordPair w hw i.val).card := by
    rw [hcard_mem 1, hcard_mem 3, hcard_shift 1, hcard_shift 3,
      show (1 : ZMod 4) + 2 = 3 by decide, show (3 : ZMod 4) + 2 = 1 by decide, add_comm]
  have hpair_cases : ∀ i : Fin N,
      chordPair w hw i.val = {0, 1} ∨ chordPair w hw i.val = {1, 2} ∨
      chordPair w hw i.val = {2, 3} ∨ chordPair w hw i.val = {3, 0} ∨
      chordPair w hw i.val = {1, 3} := by
    intro i; have hne := hne_bf i; have hnd := hd02 i.val
    change ({rb i, rf i} : Finset (ZMod 4)) ≠ {0, 2} at hnd
    change ({rb i, rf i} : Finset (ZMod 4)) = {0, 1} ∨ ({rb i, rf i} : Finset (ZMod 4)) = {1, 2} ∨
      ({rb i, rf i} : Finset (ZMod 4)) = {2, 3} ∨ ({rb i, rf i} : Finset (ZMod 4)) = {3, 0} ∨
      ({rb i, rf i} : Finset (ZMod 4)) = {1, 3}
    generalize rb i = a at hne hnd ⊢; generalize rf i = b at hne hnd ⊢
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hne | exact absurd (by decide) hnd | decide
  let F : Finset (ZMod 4) → Finset (Fin N) :=
    fun p ↦ Finset.univ.filter fun i : Fin N ↦ chordPair w hw i.val = p
  have hdisj : ∀ {p q : Finset (ZMod 4)}, p ≠ q → Disjoint (F p) (F q) := fun hpq ↦ by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hpq (h1.symm.trans h2)
  have hsum2 : ∀ (r : ZMod 4) (p q : Finset (ZMod 4)), p ≠ q →
      (∀ i : Fin N, r ∈ chordPair w hw i.val ↔
        chordPair w hw i.val = p ∨ chordPair w hw i.val = q) →
      (Finset.univ.filter fun i : Fin N ↦ r ∈ chordPair w hw i.val).card =
        (F p).card + (F q).card := fun r p q hpq hiff ↦ by
    rw [← Finset.card_union_of_disjoint (hdisj hpq)]; congr 1; ext i
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hiff]
  have hsum3 : ∀ (r : ZMod 4) (p q t : Finset (ZMod 4)), p ≠ q → p ≠ t → q ≠ t →
      (∀ i : Fin N, r ∈ chordPair w hw i.val ↔
        chordPair w hw i.val = p ∨ chordPair w hw i.val = q ∨ chordPair w hw i.val = t) →
      (Finset.univ.filter fun i : Fin N ↦ r ∈ chordPair w hw i.val).card =
        (F p).card + (F q).card + (F t).card := fun r p q t hpq hpt hqt hiff ↦ by
    rw [← Finset.card_union_of_disjoint (hdisj hpq),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj hpt, hdisj hqt⟩)]
    congr 1; ext i
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hiff, or_assoc]
  have h0_sum := hsum2 0 {0, 1} {3, 0} (by decide) fun i ↦ by
    rcases hpair_cases i with h | h | h | h | h <;> rw [h] <;> decide
  have h2_sum := hsum2 2 {1, 2} {2, 3} (by decide) fun i ↦ by
    rcases hpair_cases i with h | h | h | h | h <;> rw [h] <;> decide
  have h1_sum := hsum3 1 {0, 1} {1, 2} {1, 3} (by decide) (by decide) (by decide) fun i ↦ by
    rcases hpair_cases i with h | h | h | h | h <;> rw [h] <;> decide
  have h3_sum := hsum3 3 {2, 3} {3, 0} {1, 3} (by decide) (by decide) (by decide) fun i ↦ by
    rcases hpair_cases i with h | h | h | h | h <;> rw [h] <;> decide
  change (F {0, 1}).card = (F {2, 3}).card ∧ (F {1, 2}).card = (F {3, 0}).card
  omega

private theorem exists_renaming_pos_of_adj_inv {w : List Letter} (hw : w ≠ [])
    (b : Letter) (hb : b = letB ∨ b = letBInv)
    (hstep : ∀ k : ℕ, (hk : k + 1 < w.length) →
      ((w[k]'(by omega) = letA ∨ w[k]'(by omega) = b) ↔
       (w[k + 1]'hk = letA ∨ w[k + 1]'hk = b))) :
    ∃ σ : GenRenaming, ∀ x ∈ w.map σ, x = letA ∨ x = letB := by
  have hN : 0 < w.length := List.length_pos_of_ne_nil hw
  have hall : ∀ k : ℕ, (hk : k < w.length) →
      ((w[k]'hk = letA ∨ w[k]'hk = b) ↔ (w[0]'hN = letA ∨ w[0]'hN = b)) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (hstep k hk).symm.trans (ih (by omega))
  by_cases h0 : w[0]'hN = letA ∨ w[0]'hN = b
  · have hmem : ∀ y ∈ w, y = letA ∨ y = b := fun y hy ↦ by
      rw [List.mem_iff_getElem] at hy; rcases hy with ⟨k, hk, rfl⟩; exact (hall k hk).mpr h0
    rcases hb with rfl | rfl
    · exact ⟨renId, fun x hx ↦ by
        rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; exact hmem y hy⟩
    · refine ⟨renFlipB, fun x hx ↦ ?_⟩
      rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
      rcases hmem y hy with rfl | rfl
      · left; simp [renFlipB, letA_def]
      · right; simp [renFlipB, letB_def, letBInv_def, letterInv_def]
  · have hmem : ∀ y ∈ w, ¬ (y = letA ∨ y = b) := fun y hy ↦ by
      rw [List.mem_iff_getElem] at hy; rcases hy with ⟨k, hk, rfl⟩; rwa [hall k hk]
    rcases hb with rfl | rfl
    · refine ⟨renFlipAll, fun x hx ↦ ?_⟩
      rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
      rcases letter_cases y with rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) (hmem _ hy)
      · simp [renFlipAll]
      · exact absurd (Or.inr rfl) (hmem _ hy)
      · simp [renFlipAll]
    · refine ⟨renFlipA, fun x hx ↦ ?_⟩
      rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
      rcases letter_cases y with rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) (hmem _ hy)
      · left; simp [renFlipA, renComp, renFlipAll, renFlipB, letA_def]
      · right; simp [renFlipA, renComp, renFlipAll, renFlipB, letB_def, letterInv_def]
      · exact absurd (Or.inr rfl) (hmem _ hy)

private theorem chordPair_succ_eq {w : List Letter} (hw : w ≠ []) (k : ℕ) (hk : k + 1 < w.length) :
    chordPair w hw (k + 1) =
      {letterRank (letterInv (w[k]'(by omega))), letterRank (w[k + 1]'hk)} := by
  have hbw : backwardRay (w.rotate (k + 1)) (by simpa [List.rotate_eq_nil_iff] using hw) 0 =
      letterInv (w[k]'(by omega)) := by
    rw [backwardRay_rotate w hw (k + 1) 0]; simp only [Nat.zero_mod, Nat.sub_zero]; congr 2
    rw [show k + 1 + w.length - 1 = k + w.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hfw : forwardRay (w.rotate (k + 1)) (by simpa [List.rotate_eq_nil_iff] using hw) 0 =
      w[k + 1]'hk := by
    rw [forwardRay_rotate w hw, forwardRay_apply, zero_add]; congr 1; exact Nat.mod_eq_of_lt hk
  rw [chordPair, hbw, hfw]

private theorem exists_min_rayLt {α : Type*} (f : α → ℕ → Letter)
    (hf : Function.Injective f) (A : Finset α) (hA : A.Nonempty) :
    ∃ m ∈ A, ∀ x ∈ A, x = m ∨ rayLt (f m) (f x) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact absurd hA Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs
      rcases rayLt_trichotomous (f a) (f m) with hlt | heq | hgt
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · rcases hmin x hxs with rfl | hmx
          · exact Or.inr hlt
          · exact Or.inr (rayLt_trans hlt hmx)
      · exact absurd (hf heq) (fun h ↦ ha (h ▸ hm))
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun h ↦ Or.inr (h ▸ hgt)) (hmin x)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ Or.inl (Finset.mem_singleton.mp hx)⟩

private theorem exists_max_rayLt {α : Type*} (f : α → ℕ → Letter)
    (hf : Function.Injective f) (A : Finset α) (hA : A.Nonempty) :
    ∃ M ∈ A, ∀ x ∈ A, x = M ∨ rayLt (f x) (f M) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact absurd hA Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨M, hM, hmax⟩ := ih hs
      rcases rayLt_trichotomous (f a) (f M) with hlt | heq | hgt
      · exact ⟨M, Finset.mem_insert_of_mem hM, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun h ↦ Or.inr (h ▸ hlt)) (hmax x)⟩
      · exact absurd (hf heq) (fun h ↦ ha (h ▸ hM))
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · rcases hmax x hxs with rfl | hxM
          · exact Or.inr hgt
          · exact Or.inr (rayLt_trans hxM hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ Or.inl (Finset.mem_singleton.mp hx)⟩

private theorem zmod4_cyc_lt_of_rank_ne (a b c : ZMod 4)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (a.val < b.val ∧ b.val < c.val) ∨ (b.val < c.val ∧ c.val < a.val) ∨
      (c.val < a.val ∧ a.val < b.val) ↔ (b - a).val < (c - a).val := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hca | decide

private theorem zmod4_eq_add3_of_ne (r c : ZMod 4) (h0 : c ≠ r) (h1 : c ≠ r + 1) (h2 : c ≠ r + 2) :
    c = r + 3 := by
  fin_cases r <;> fin_cases c <;>
    first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2 | rfl

private theorem zmod4_eq_add1_of_ne (r c : ZMod 4) (h0 : c ≠ r) (h2 : c ≠ r + 2) (h3 : c ≠ r + 3) :
    c = r + 1 := by
  fin_cases r <;> fin_cases c <;>
    first | exact absurd rfl h0 | exact absurd rfl h2 | exact absurd rfl h3 | rfl

private theorem exists_renaming_commutator_of_four_corners {w : List Letter}
    (hprim : w.IsPrimitive) (hnl : IsNonLinkingWord w)
    (hd02 : ∀ i : ℕ, chordPair w hnl.isCycReduced.ne_nil i ≠ ({0, 2} : Finset (ZMod 4)))
    (hc01 : ∃ i : Fin w.length,
      chordPair w hnl.isCycReduced.ne_nil i.val = ({0, 1} : Finset (ZMod 4)))
    (hc12 : ∃ i : Fin w.length,
      chordPair w hnl.isCycReduced.ne_nil i.val = ({1, 2} : Finset (ZMod 4)))
    (hc23 : ∃ i : Fin w.length,
      chordPair w hnl.isCycReduced.ne_nil i.val = ({2, 3} : Finset (ZMod 4)))
    (hc30 : ∃ i : Fin w.length,
      chordPair w hnl.isCycReduced.ne_nil i.val = ({3, 0} : Finset (ZMod 4))) :
    ∃ σ : GenRenaming, w.map σ ~r [letA, letB, letAInv, letBInv] := by
  have hcyc := hnl.isCycReduced
  have hw := hcyc.ne_nil
  set N := w.length
  have hN : 0 < N := List.length_pos_of_ne_nil hw
  let E := Fin N ⊕ Fin N
  let rayOf : E → ℕ → Letter := fun p ↦ match p with
    | Sum.inl i => backwardRay (w.rotate i.val) (by simpa [List.rotate_eq_nil_iff] using hw)
    | Sum.inr i => forwardRay (w.rotate i.val) (by simpa [List.rotate_eq_nil_iff] using hw)
  have hray_inj : Function.Injective rayOf := by
    intro p q hpq; cases p with
    | inl i => cases q with
      | inl j =>
        have hmod := (backwardRay_rotate_eq_iff hprim i.val j.val).mp hpq
        rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
        exact congrArg Sum.inl (Fin.ext hmod)
      | inr j => exact absurd hpq.symm (forwardRay_rotate_ne_backwardRay_rotate hcyc j.val i.val)
    | inr i => cases q with
      | inl j => exact absurd hpq (forwardRay_rotate_ne_backwardRay_rotate hcyc i.val j.val)
      | inr j =>
        have hmod := (forwardRay_rotate_eq_iff hprim i.val j.val).mp hpq
        rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
        exact congrArg Sum.inr (Fin.ext hmod)
  let partner : E → E := fun p ↦ match p with | Sum.inl i => Sum.inr i | Sum.inr i => Sum.inl i
  have hpart_inv : ∀ p : E, partner (partner p) = p := fun p ↦ by cases p <;> rfl
  have hnolink : ∀ p q : E, ¬ RaysLink (rayOf p) (rayOf (partner p))
      (rayOf q) (rayOf (partner q)) := by
    intro p q; cases p with
    | inl i => cases q with
      | inl j => exact not_raysLink_of_nl hnl i.val j.val
      | inr j => rw [raysLink_comm_right]; exact not_raysLink_of_nl hnl i.val j.val
    | inr i => cases q with
      | inl j => rw [raysLink_comm_left]; exact not_raysLink_of_nl hnl i.val j.val
      | inr j =>
        rw [raysLink_comm_left, raysLink_comm_right]; exact not_raysLink_of_nl hnl i.val j.val
  let rankOf : E → ZMod 4 := fun p ↦ letterRank (rayOf p 0)
  have hrank_ne_part : ∀ p : E, rankOf p ≠ rankOf (partner p) := by
    have hne_i : ∀ i : Fin N,
        backwardRay (w.rotate i.val) (by simpa [List.rotate_eq_nil_iff] using hw) 0 ≠
        forwardRay (w.rotate i.val) (by simpa [List.rotate_eq_nil_iff] using hw) 0 := by
      intro i hEq
      rw [backwardRay_rotate w hw i.val 0, forwardRay_rotate w hw, forwardRay_apply] at hEq
      simp only [Nat.zero_mod, Nat.sub_zero, zero_add] at hEq
      have hc := (isCycReduced_def w ▸ hcyc).2 ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN⟩
      have hmod1 : ((i.val + N - 1) % N + 1) % N = i.val % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + N - 1 + 1 = i.val + N by omega,
          Nat.add_mod_right]
      dsimp only [N] at hc hmod1
      exact (by simpa only [Fin.getElem_fin, hmod1] using hc : _ ≠ _) hEq
    intro p h; have h0 := letterRank_injective h
    cases p with | inl i => exact hne_i i h0 | inr i => exact hne_i i h0.symm
  have hno02 : ∀ p : E, (rankOf p = 0 → rankOf (partner p) ≠ 2) ∧
      (rankOf p = 2 → rankOf (partner p) ≠ 0) := by
    intro p; constructor <;> intro h1 h2
    · cases p with
      | inl i => exact hd02 i.val (by
          change ({rankOf (Sum.inl i), rankOf (partner (Sum.inl i))} : Finset (ZMod 4)) = {0, 2}
          rw [h1, h2])
      | inr i => exact hd02 i.val (by
          change ({rankOf (partner (Sum.inr i)), rankOf (Sum.inr i)} : Finset (ZMod 4)) = {0, 2}
          rw [h1, h2, Finset.pair_comm])
    · cases p with
      | inl i => exact hd02 i.val (by
          change ({rankOf (Sum.inl i), rankOf (partner (Sum.inl i))} : Finset (ZMod 4)) = {0, 2}
          rw [h1, h2, Finset.pair_comm])
      | inr i => exact hd02 i.val (by
          change ({rankOf (partner (Sum.inr i)), rankOf (Sum.inr i)} : Finset (ZMod 4)) = {0, 2}
          rw [h1, h2])
  let shFwd : Fin N → Fin N := fun i ↦ ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩
  let shBwd : Fin N → Fin N := fun i ↦ ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN⟩
  have hsh_fb : ∀ i : Fin N, shFwd (shBwd i) = i := fun i ↦ by
    ext; simp only [shFwd, shBwd]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + N - 1 + 1 = i.val + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hsh_bf : ∀ i : Fin N, shBwd (shFwd i) = i := fun i ↦ by
    ext; simp only [shFwd, shBwd]; have hi := i.isLt
    by_cases h1 : i.val + 1 < N
    · rw [Nat.mod_eq_of_lt h1, show i.val + 1 + N - 1 = i.val + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    · rw [show i.val + 1 = N by omega, Nat.mod_self, show 0 + N - 1 = i.val by omega,
        Nat.mod_eq_of_lt hi]
  let step : E → E := fun p ↦ match p with
    | Sum.inr i => Sum.inl (shFwd i)
    | Sum.inl i => Sum.inr (shBwd i)
  have hstep_inv : ∀ p : E, step (step p) = p := fun p ↦ by
    cases p with | inl i => simp [step, hsh_fb] | inr i => simp [step, hsh_bf]
  have hstep_ray0 : ∀ p : E, rayOf (step p) 0 = letterInv (rayOf p 0) := by
    intro p; cases p with
    | inr i =>
      dsimp only [step, rayOf, shFwd]
      rw [backwardRay_rotate w hw _ 0, forwardRay_rotate w hw, forwardRay_apply]
      simp only [Nat.zero_mod, Nat.sub_zero, zero_add]; congr 2; have hi := i.isLt
      by_cases h1 : i.val + 1 < N
      · rw [Nat.mod_eq_of_lt h1, show i.val + 1 + N - 1 = i.val + N by omega, Nat.add_mod_right]
      · rw [show i.val + 1 = N by omega, Nat.mod_self, show 0 + N - 1 = i.val by omega]
    | inl i =>
      dsimp only [step, rayOf, shBwd]
      rw [forwardRay_rotate w hw, forwardRay_apply, backwardRay_rotate w hw _ 0]
      simp only [Nat.zero_mod, Nat.sub_zero, zero_add, letterInv_letterInv]
      congr 1; exact Nat.mod_mod _ _
  have hstep_rays : ∀ (p : E) (n : ℕ), rayOf (step p) (n + 1) = rayOf (partner p) n := by
    intro p n; cases p with
    | inr i =>
      dsimp only [step, partner, rayOf, shFwd]
      rw [backwardRay_rotate w hw _ (n + 1), backwardRay_rotate w hw _ n]
      congr 2; have hi := i.isLt; have hnm := Nat.mod_lt n hN
      change ((i.val + 1) % N + N - 1 - (n + 1) % N) % N = (i.val + N - 1 - n % N) % N
      have hstep_i : ((i.val + 1) % N + N - 1) % N = i.val := by
        by_cases hlt : i.val + 1 < N
        · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + N - 1 = i.val + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rw [show i.val + 1 = N by omega, Nat.mod_self, show 0 + N - 1 = i.val by omega,
            Nat.mod_eq_of_lt hi]
      by_cases hn1 : n % N + 1 < N
      · have hnp : (n + 1) % N = n % N + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt hn1]
        rw [hnp]
        by_cases hlt : i.val + 1 < N
        · rw [Nat.mod_eq_of_lt hlt]; congr 1; omega
        · rw [show i.val + 1 = N by omega, Nat.mod_self,
            ← Nat.add_mod_right (0 + N - 1 - (n % N + 1)) N]; congr 1; omega
      · have hnp0 : (n + 1) % N = 0 := by
          rw [← Nat.mod_add_mod, show n % N + 1 = N by omega, Nat.mod_self]
        rw [hnp0, Nat.sub_zero, show n % N = N - 1 by omega,
          show i.val + N - 1 - (N - 1) = i.val by omega, hstep_i, Nat.mod_eq_of_lt hi]
    | inl i =>
      dsimp only [step, partner, rayOf, shBwd]
      rw [forwardRay_rotate w hw, forwardRay_rotate w hw, forwardRay_apply, forwardRay_apply]
      congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show n + 1 + (i.val + N - 1) = n + i.val + N by omega, Nat.add_mod_right]
  have hstep_rank : ∀ p : E, rankOf (step p) = rankOf p + 2 := fun p ↦ by
    simp only [rankOf, hstep_ray0, letterRank_letterInv]
  have hstep_rev : ∀ p q : E, rankOf p = rankOf q → rayLt (rayOf p) (rayOf q) →
      rayLt (rayOf (step q)) (rayOf (step p)) := by
    intro p q hr hlt
    have hp0 : rayOf p 0 = rayOf q 0 := letterRank_injective hr
    have hpp' : rayOf (partner p) 0 ≠ rayOf p 0 :=
      fun h ↦ hrank_ne_part p (congrArg letterRank h.symm)
    have hqp' : rayOf (partner q) 0 ≠ rayOf p 0 :=
      fun h ↦ hrank_ne_part q (hr.symm.trans (congrArg letterRank h.symm))
    have hcyc_pqp' : rayCycLt (rayOf p) (rayOf q) (rayOf (partner p)) :=
      (rayCycLt_same_ab hp0 (Ne.symm hpp')).mpr hlt
    have hnot_cyc : ¬ rayCycLt (rayOf (partner p)) (rayOf (partner q)) (rayOf p) :=
      fun hc ↦ hnolink p q (raysLink_def _ _ _ _ ▸ Or.inl ⟨hcyc_pqp', hc⟩)
    have hp'_ne_q' : rayOf (partner p) ≠ rayOf (partner q) := fun h ↦ by
      have := Function.Involutive.injective hpart_inv (hray_inj h)
      subst this; exact rayLt_irrefl _ hlt
    have hcyc_qp : rayCycLt (rayOf p) (rayOf (partner q)) (rayOf (partner p)) := by
      rcases rayCycLt_or_swap (fun h ↦ hpp' (congrFun h 0).symm) hp'_ne_q'
          (fun h ↦ hqp' (congrFun h 0)) with h | h
      · exact absurd (rayCycLt_rot h) hnot_cyc
      · exact h
    exact (rayLt_of_prepend_iff hqp' hpp' (rayOf (step q)) (rayOf (step p))
      (by rw [hstep_ray0, hp0]) (hstep_rays q) (hstep_ray0 p) (hstep_rays p)).mpr hcyc_qp
  -- Nonempty rank buckets `S r` and their min / max
  let S : ZMod 4 → Finset E := fun r ↦ Finset.univ.filter fun p : E ↦ rankOf p = r
  have hex_pair : ∀ r s : ZMod 4, r ≠ s →
      (∃ i : Fin N, chordPair w hw i.val = ({r, s} : Finset (ZMod 4))) →
      ∃ p ∈ S r, partner p ∈ S s := by
    rintro r s hrs ⟨i, hi⟩
    have hr : r ∈ ({rankOf (Sum.inl i), rankOf (Sum.inr i)} : Finset (ZMod 4)) := by
      change r ∈ chordPair w hw i.val; rw [hi]; exact Finset.mem_insert_self r {s}
    have hs : s ∈ ({rankOf (Sum.inl i), rankOf (Sum.inr i)} : Finset (ZMod 4)) := by
      change s ∈ chordPair w hw i.val; rw [hi]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
    rcases hr with hr | hr <;> rcases hs with hs | hs
    · exact absurd (hr.trans hs.symm) hrs
    · exact ⟨Sum.inl i, by simp [S, hr.symm], by simp [S, partner, hs.symm]⟩
    · exact ⟨Sum.inr i, by simp [S, hr.symm], by simp [S, partner, hs.symm]⟩
    · exact absurd (hr.trans hs.symm) hrs
  obtain ⟨q01, hq01, hq01'⟩ := hex_pair 0 1 (by decide) hc01
  obtain ⟨q21, hq21, hq21'⟩ := hex_pair 2 1 (by decide) (by simpa [Finset.pair_comm] using hc12)
  obtain ⟨q23, hq23, hq23'⟩ := hex_pair 2 3 (by decide) hc23
  obtain ⟨q03, hq03, hq03'⟩ := hex_pair 0 3 (by decide) (by simpa [Finset.pair_comm] using hc30)
  have hS_ne : ∀ r : ZMod 4, (S r).Nonempty := fun r ↦ by
    fin_cases r
    · exact ⟨q01, hq01⟩
    · exact ⟨partner q01, hq01'⟩
    · exact ⟨q23, hq23⟩
    · exact ⟨partner q23, hq23'⟩
  obtain ⟨m0, hm0_mem, hm0⟩ := exists_min_rayLt rayOf hray_inj (S 0) (hS_ne 0)
  obtain ⟨M0, hM0_mem, hM0⟩ := exists_max_rayLt rayOf hray_inj (S 0) (hS_ne 0)
  obtain ⟨m1, hm1_mem, hm1⟩ := exists_min_rayLt rayOf hray_inj (S 1) (hS_ne 1)
  obtain ⟨M1, hM1_mem, hM1⟩ := exists_max_rayLt rayOf hray_inj (S 1) (hS_ne 1)
  obtain ⟨m2, hm2_mem, hm2⟩ := exists_min_rayLt rayOf hray_inj (S 2) (hS_ne 2)
  obtain ⟨M2, hM2_mem, hM2⟩ := exists_max_rayLt rayOf hray_inj (S 2) (hS_ne 2)
  obtain ⟨m3, hm3_mem, hm3⟩ := exists_min_rayLt rayOf hray_inj (S 3) (hS_ne 3)
  obtain ⟨M3, hM3_mem, hM3⟩ := exists_max_rayLt rayOf hray_inj (S 3) (hS_ne 3)
  have hrank_of_mem : ∀ {r : ZMod 4} {p : E}, p ∈ S r → rankOf p = r :=
    fun hp ↦ (Finset.mem_filter.mp hp).2
  have hmem_of_rank : ∀ {r : ZMod 4} {p : E}, rankOf p = r → p ∈ S r :=
    fun hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
  have hz_ne : ∀ (r a b : ZMod 4), a ≠ b → r + a ≠ r + b :=
    fun _ _ _ h heq ↦ h (add_left_cancel heq)
  have hcyc_rk : ∀ {a b c : E},
      (rankOf b - rankOf a).val < (rankOf c - rankOf a).val →
      rankOf a ≠ rankOf b → rankOf b ≠ rankOf c → rankOf c ≠ rankOf a →
      rayCycLt (rayOf a) (rayOf b) (rayOf c) := by
    intro a b c hlt hab hbc hca
    rw [rayCycLt_def, rayLt_of_ne_zero (fun h ↦ hab (congrArg letterRank h)),
      rayLt_of_ne_zero (fun h ↦ hbc (congrArg letterRank h)),
      rayLt_of_ne_zero (fun h ↦ hca (congrArg letterRank h))]
    exact (zmod4_cyc_lt_of_rank_ne (rankOf a) (rankOf b) (rankOf c) hab hbc hca).mpr hlt
  -- Uniform chord-extreme lemmas for `r ∈ {0, 2}`
  have hmin_partner : ∀ {r : ZMod 4} {m q M' : E},
      m ∈ S r → (∀ x ∈ S r, x = m ∨ rayLt (rayOf m) (rayOf x)) →
      (∀ p : E, rankOf p = r → rankOf (partner p) ≠ r + 2) →
      q ∈ S r → partner q ∈ S (r + 3) →
      M' ∈ S (r + 3) → (∀ y ∈ S (r + 3), y = M' ∨ rayLt (rayOf y) (rayOf M')) →
      partner m = M' := by
    intro r m q M' hm_m hm hforb hq hq' hM'_m hM'
    have hrm : rankOf m = r := hrank_of_mem hm_m
    have hrp : rankOf (partner m) = r + 3 := by
      refine zmod4_eq_add3_of_ne r _ (fun h ↦ hrank_ne_part m (hrm.trans h.symm)) ?_ (hforb m hrm)
      intro h1
      have hqm : q ≠ m := fun h ↦
        hz_ne r 1 3 (by decide) (h1.symm.trans (h ▸ hrank_of_mem hq'))
      have hc1 : rayCycLt (rayOf m) (rayOf q) (rayOf (partner m)) :=
        (rayCycLt_same_ab (letterRank_injective (hrm.trans (hrank_of_mem hq).symm))
          (fun h ↦ hrank_ne_part m (congrArg letterRank h))).mpr ((hm q hq).resolve_left hqm)
      have hc2 : rayCycLt (rayOf (partner m)) (rayOf (partner q)) (rayOf m) :=
        hcyc_rk (by rw [h1, hrank_of_mem hq', hrm]; ring_nf; decide)
          (by rw [h1, hrank_of_mem hq']; exact hz_ne r 1 3 (by decide))
          (by rw [hrank_of_mem hq', hrm]; simpa using hz_ne r 3 0 (by decide))
          (by rw [hrm, h1]; simpa using hz_ne r 0 1 (by decide))
      exact hnolink m q (raysLink_def _ _ _ _ ▸ Or.inl ⟨hc1, hc2⟩)
    rcases hM' (partner m) (hmem_of_rank hrp) with heq | hlt
    · exact heq
    · exfalso; set x := partner M'
      have hx_ne : rankOf x ≠ r + 3 :=
        fun h ↦ hrank_ne_part M' ((hrank_of_mem hM'_m).trans h.symm)
      have hc2 : rayCycLt (rayOf (partner m)) (rayOf M') (rayOf m) :=
        (rayCycLt_same_ab (letterRank_injective (hrp.trans (hrank_of_mem hM'_m).symm))
          (fun h ↦ hrank_ne_part m (congrArg letterRank h).symm)).mpr hlt
      have hc1 : rayCycLt (rayOf m) (rayOf x) (rayOf (partner m)) := by
        by_cases hxr : rankOf x = r
        · have hxm : x ≠ m := fun h ↦ by
            have := congrArg partner h; rw [hpart_inv] at this; exact rayLt_irrefl _ (this ▸ hlt)
          exact (rayCycLt_same_ab (letterRank_injective (hrm.trans hxr.symm))
            (fun h ↦ hrank_ne_part m (congrArg letterRank h))).mpr
            ((hm x (hmem_of_rank hxr)).resolve_left hxm)
        · refine hcyc_rk ?_ (fun h ↦ hxr (hrm ▸ h.symm)) (fun h ↦ hx_ne (h.trans hrp))
            (fun h ↦ hrank_ne_part m h.symm)
          rw [hrm, hrp, show r + 3 - r = 3 by ring]
          have hne0 : rankOf x - r ≠ 0 := sub_ne_zero.mpr hxr
          have hne3 : rankOf x - r ≠ 3 := fun h ↦ hx_ne (eq_add_of_sub_eq' h)
          generalize rankOf x - r = d at hne0 hne3
          fin_cases d <;> first | exact absurd rfl hne0 | exact absurd rfl hne3 | decide
      exact hnolink m M' (raysLink_def _ _ _ _ ▸ Or.inr ⟨hc1, hc2⟩)
  have hmax_partner : ∀ {r : ZMod 4} {M q m' : E},
      M ∈ S r → (∀ x ∈ S r, x = M ∨ rayLt (rayOf x) (rayOf M)) →
      (∀ p : E, rankOf p = r → rankOf (partner p) ≠ r + 2) →
      q ∈ S r → partner q ∈ S (r + 1) →
      m' ∈ S (r + 1) → (∀ y ∈ S (r + 1), y = m' ∨ rayLt (rayOf m') (rayOf y)) →
      partner M = m' := by
    intro r M q m' hM_m hM hforb hq hq' hm'_m hm'
    have hrM : rankOf M = r := hrank_of_mem hM_m
    have hrp : rankOf (partner M) = r + 1 := by
      refine zmod4_eq_add1_of_ne r _ (fun h ↦ hrank_ne_part M (hrM.trans h.symm)) (hforb M hrM) ?_
      intro h3
      have hqM : q ≠ M := fun h ↦
        hz_ne r 3 1 (by decide) (h3.symm.trans (h ▸ hrank_of_mem hq'))
      have hc1 : rayCycLt (rayOf q) (rayOf M) (rayOf (partner q)) :=
        (rayCycLt_same_ab (letterRank_injective ((hrank_of_mem hq).trans hrM.symm))
          (fun h ↦ hrank_ne_part q (congrArg letterRank h))).mpr ((hM q hq).resolve_left hqM)
      have hc2 : rayCycLt (rayOf (partner q)) (rayOf (partner M)) (rayOf q) :=
        hcyc_rk (by rw [hrank_of_mem hq', h3, hrank_of_mem hq]; ring_nf; decide)
          (by rw [hrank_of_mem hq', h3]; exact hz_ne r 1 3 (by decide))
          (by rw [h3, hrank_of_mem hq]; simpa using hz_ne r 3 0 (by decide))
          (by rw [hrank_of_mem hq, hrank_of_mem hq']; simpa using hz_ne r 0 1 (by decide))
      exact hnolink q M (raysLink_def _ _ _ _ ▸ Or.inl ⟨hc1, hc2⟩)
    rcases hm' (partner M) (hmem_of_rank hrp) with heq | hlt
    · exact heq
    · exfalso; set x := partner m'
      have hx_ne : rankOf x ≠ r + 1 :=
        fun h ↦ hrank_ne_part m' ((hrank_of_mem hm'_m).trans h.symm)
      have hc1 : rayCycLt (rayOf M) (rayOf m') (rayOf (partner M)) :=
        (rayCycLt_same_bc (letterRank_injective ((hrank_of_mem hm'_m).trans hrp.symm))
          (fun h ↦ hrank_ne_part M
            ((congrArg letterRank h).symm.trans ((hrank_of_mem hm'_m).trans hrp.symm)))).mpr hlt
      have hc2 : rayCycLt (rayOf (partner M)) (rayOf x) (rayOf M) := by
        by_cases hxr : rankOf x = r
        · have hxM : x ≠ M := fun h ↦ by
            have := congrArg partner h; rw [hpart_inv] at this; exact rayLt_irrefl _ (this ▸ hlt)
          exact (rayCycLt_same_bc (letterRank_injective (hxr.trans hrM.symm))
            (fun h ↦ hrank_ne_part M (hrM.trans (hxr.symm.trans (congrArg letterRank h))))).mpr
            ((hM x (hmem_of_rank hxr)).resolve_left hxM)
        · refine hcyc_rk ?_ (fun h ↦ hx_ne (h.symm.trans hrp))
            (fun h ↦ hxr (h.trans hrM)) (fun h ↦ hrank_ne_part M h)
          rw [hrM, hrp, show r - (r + 1) = 3 by rw [show r - (r + 1) = -1 by ring]; decide]
          have hne0 : rankOf x - (r + 1) ≠ 0 := sub_ne_zero.mpr hx_ne
          have hne3 : rankOf x - (r + 1) ≠ 3 := fun h ↦
            hxr (by have := eq_add_of_sub_eq' h; rw [this, add_assoc,
              show (1 : ZMod 4) + 3 = 0 by decide, add_zero])
          generalize rankOf x - (r + 1) = d at hne0 hne3
          fin_cases d <;> first | exact absurd rfl hne0 | exact absurd rfl hne3 | decide
      exact hnolink M m' (raysLink_def _ _ _ _ ▸ Or.inl ⟨hc1, hc2⟩)
  -- Step swaps min and max across opposite ranks
  have hstep_min : ∀ (r : ZMod 4) (m M : E), m ∈ S r → M ∈ S (r + 2) →
      (∀ x ∈ S r, x = m ∨ rayLt (rayOf m) (rayOf x)) →
      (∀ x ∈ S (r + 2), x = M ∨ rayLt (rayOf x) (rayOf M)) → step m = M := by
    intro r m M hm_m hM_m hmin hmax
    have hsm : step m ∈ S (r + 2) := hmem_of_rank (by rw [hstep_rank, hrank_of_mem hm_m])
    rcases hmax (step m) hsm with heq | hlt
    · exact heq
    · exfalso
      have hsM : step M ∈ S r := hmem_of_rank (by
        rw [hstep_rank, hrank_of_mem hM_m, add_assoc,
          show (2 : ZMod 4) + 2 = 0 by decide, add_zero])
      rcases hmin (step M) hsM with heq' | hlt'
      · exact rayLt_irrefl _ (by rw [← heq', hstep_inv] at hlt; exact hlt)
      · have hrev := hstep_rev m (step M) ((hrank_of_mem hm_m).trans (hrank_of_mem hsM).symm) hlt'
        rw [hstep_inv] at hrev; exact rayLt_asymm hlt hrev
  have hs_m0 : step m0 = M2 := hstep_min 0 m0 M2 hm0_mem hM2_mem hm0 hM2
  have hs_m1 : step m1 = M3 := hstep_min 1 m1 M3 hm1_mem hM3_mem hm1 hM3
  have hs_m2 : step m2 = M0 := hstep_min 2 m2 M0 hm2_mem hM0_mem hm2 hM0
  have hs_m3 : step m3 = M1 := hstep_min 3 m3 M1 hm3_mem hM1_mem hm3 hM1
  have hpart_m0 : partner m0 = M3 :=
    hmin_partner hm0_mem hm0 (fun p hp ↦ (hno02 p).1 hp) hq03 hq03' hM3_mem hM3
  have hpart_M0 : partner M0 = m1 :=
    hmax_partner hM0_mem hM0 (fun p hp ↦ (hno02 p).1 hp) hq01 hq01' hm1_mem hm1
  have hpart_m2 : partner m2 = M1 :=
    hmin_partner hm2_mem hm2 (fun p hp ↦ (hno02 p).2 hp) hq21 hq21' hM1_mem hM1
  have hpart_M2 : partner M2 = m3 :=
    hmax_partner hM2_mem hM2 (fun p hp ↦ (hno02 p).2 hp) hq23 hq23' hm3_mem hm3
  -- Trace the 4-cycle under `T := partner ∘ step` starting at `m0`
  let T : E → E := fun p ↦ partner (step p)
  have hT1 : T m0 = m3 := by simp [T, hs_m0, hpart_M2]
  have hT2 : T m3 = m2 := by simp [T, hs_m3, ← hpart_m2, hpart_inv]
  have hT3 : T m2 = m1 := by simp [T, hs_m2, hpart_M0]
  have hT4 : T m1 = m0 := by simp [T, hs_m1, ← hpart_m0, hpart_inv]
  have hsh_add : ∀ (i : Fin N) (k : ℕ), (shFwd^[k] i).val = (i.val + k) % N := fun i k ↦ by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      rw [Function.iterate_succ_apply']; simp only [shFwd, ih]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hsh_N : ∀ i : Fin N, shFwd^[N] i = i := fun i ↦ by
    ext; rw [hsh_add, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hshB_N : ∀ i : Fin N, shBwd^[N] i = i := fun i ↦ by
    have hinv : ∀ k (j : Fin N), shFwd^[k] (shBwd^[k] j) = j := fun k ↦ by
      induction k with
      | zero => intro j; rfl
      | succ k ih =>
        intro j; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, hsh_fb]
    have h1 := hinv N i; rw [hsh_N] at h1; exact h1
  have hT_N : ∀ p : E, T^[N] p = p := fun p ↦ by
    have hTr : ∀ k (i : Fin N), T^[k] (Sum.inr i) = Sum.inr (shFwd^[k] i) := fun k ↦ by
      induction k with
      | zero => intro i; rfl
      | succ k ih => intro i; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hTl : ∀ k (i : Fin N), T^[k] (Sum.inl i) = Sum.inl (shBwd^[k] i) := fun k ↦ by
      induction k with
      | zero => intro i; rfl
      | succ k ih => intro i; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases p with
    | inr i => rw [hTr, hsh_N]
    | inl i => rw [hTl, hshB_N]
  have hN_ge4 : 4 ≤ N := by
    by_contra hlt4
    have hcases : N = 1 ∨ N = 2 ∨ N = 3 := by omega
    have hN_eq := hT_N m0
    rcases hcases with h1 | h2 | h3
    · rw [h1] at hN_eq; simp only [Function.iterate_one, hT1] at hN_eq
      exact absurd ((hrank_of_mem hm3_mem).symm.trans (hN_eq ▸ hrank_of_mem hm0_mem)) (by decide)
    · rw [h2] at hN_eq; simp only [Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq, hT1, hT2] at hN_eq
      exact absurd ((hrank_of_mem hm2_mem).symm.trans (hN_eq ▸ hrank_of_mem hm0_mem)) (by decide)
    · rw [h3] at hN_eq; simp only [Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq, hT1, hT2, hT3] at hN_eq
      exact absurd ((hrank_of_mem hm1_mem).symm.trans (hN_eq ▸ hrank_of_mem hm0_mem)) (by decide)
  have hlet : ∀ (p : E) (r : ZMod 4) (c : Letter), p ∈ S r → letterRank c = r →
      rayOf p 0 = c := fun p r c hp hc ↦ letterRank_injective ((hrank_of_mem hp).trans hc.symm)
  cases hm0_eq : m0 with
  | inr i0 =>
    have hm3_eq : m3 = Sum.inr (shFwd i0) := by rw [← hT1, hm0_eq]
    have hm2_eq : m2 = Sum.inr (shFwd (shFwd i0)) := by rw [← hT2, hm3_eq]
    have hm1_eq : m1 = Sum.inr (shFwd (shFwd (shFwd i0))) := by rw [← hT3, hm2_eq]
    have hmod4 : (i0.val + 4) % N = i0.val := by
      have h4eq : shFwd^[4] i0 = i0 := Sum.inr.inj (by rw [← hm0_eq, ← hT4, hm1_eq]; rfl)
      rw [← hsh_add i0 4, h4eq]
    have hN4 : N = 4 := by
      by_contra hne4; have hi0 := i0.isLt
      by_cases hlt : i0.val + 4 < N
      · rw [Nat.mod_eq_of_lt hlt] at hmod4; omega
      · have hsub : (i0.val + 4) % N = i0.val + 4 - N := by
          conv_lhs => rw [show i0.val + 4 = (i0.val + 4 - N) + N by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod4; omega
    have hfwd_get : ∀ (k : ℕ) (r : ZMod 4) (c : Letter),
        (Sum.inr (shFwd^[k] i0) : E) ∈ S r → letterRank c = r →
        w[(i0.val + k) % N]'(Nat.mod_lt _ hN) = c := fun k r c hp hc ↦ by
      have h := hlet _ r c hp hc
      dsimp only [rayOf] at h
      rw [forwardRay_rotate w hw, forwardRay_apply, zero_add, hsh_add] at h
      simpa only [N, Nat.mod_mod] using h
    have h0 : w[i0.val % N]'(Nat.mod_lt _ hN) = letAInv := by
      simpa using hfwd_get 0 0 letAInv (hm0_eq ▸ hm0_mem) letterRank_letAInv
    have h1 := hfwd_get 1 3 letBInv (hm3_eq ▸ hm3_mem) letterRank_letBInv
    have h2 := hfwd_get 2 2 letA (hm2_eq ▸ hm2_mem) letterRank_letA
    have h3 := hfwd_get 3 1 letB (hm1_eq ▸ hm1_mem) letterRank_letB
    refine ⟨renFlipAll, ⟨i0.val, ?_⟩⟩
    rw [← List.map_rotate]
    refine List.ext_getElem (by simp [N, hN4]) fun k hk1 hk2 ↦ ?_
    have hk4 : k < 4 := by simpa using hk2
    simp only [List.getElem_map, List.getElem_rotate, show (k + i0.val) % w.length =
      (i0.val + k) % N by rw [add_comm]]
    match k with
    | 0 => simp [h0, renFlipAll]
    | 1 => simp [h1, renFlipAll]
    | 2 => simp [h2, renFlipAll]
    | 3 => simp [h3, renFlipAll]
  | inl i0 =>
    have hm3_eq : m3 = Sum.inl (shBwd i0) := by rw [← hT1, hm0_eq]
    have hm2_eq : m2 = Sum.inl (shBwd (shBwd i0)) := by rw [← hT2, hm3_eq]
    have hm1_eq : m1 = Sum.inl (shBwd (shBwd (shBwd i0))) := by rw [← hT3, hm2_eq]
    have hsh_sub : ∀ k : ℕ, k ≤ 4 → (shBwd^[k] i0).val = (i0.val + N - k) % N := fun k hk ↦ by
      induction k with
      | zero => simp [Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
      | succ k ih =>
        rw [Function.iterate_succ_apply']; simp only [shBwd, ih (by omega)]
        rw [show (i0.val + N - k) % N + N - 1 = (i0.val + N - k) % N + (N - 1) by omega,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i0.val + N - k + (N - 1) = i0.val + N - (k + 1) + N by omega, Nat.add_mod_right]
    have hmod4 : (i0.val + N - 4) % N = i0.val := by
      have h4eq : shBwd^[4] i0 = i0 := Sum.inl.inj (by rw [← hm0_eq, ← hT4, hm1_eq]; rfl)
      rw [← hsh_sub 4 le_rfl, h4eq]
    have hN4 : N = 4 := by
      by_contra hne4; have hi0 := i0.isLt
      by_cases hlt : i0.val + N - 4 < N
      · rw [Nat.mod_eq_of_lt hlt] at hmod4; omega
      · have hsub : (i0.val + N - 4) % N = i0.val - 4 := by
          conv_lhs => rw [show i0.val + N - 4 = (i0.val - 4) + N by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hmod4; omega
    have hbwd_get : ∀ (k : ℕ) (hk : k < 4) (r : ZMod 4) (c : Letter),
        (Sum.inl (shBwd^[k] i0) : E) ∈ S r → letterRank c = r →
        w[(i0.val + (3 - k)) % N]'(Nat.mod_lt _ hN) = letterInv c := fun k hk r c hp hc ↦ by
      have h := hlet _ r c hp hc
      simp only [rayOf, backwardRay_rotate w hw _ 0, Nat.zero_mod, Nat.sub_zero] at h
      have hinv := congrArg letterInv h; rw [letterInv_letterInv] at hinv
      have hidx : ((shBwd^[k] i0).val + w.length - 1) % w.length = (i0.val + (3 - k)) % N := by
        change ((shBwd^[k] i0).val + N - 1) % N = (i0.val + (3 - k)) % N
        rw [hsh_sub k (by omega),
          show (i0.val + N - k) % N + N - 1 = (i0.val + N - k) % N + (N - 1) by omega,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i0.val + N - k + (N - 1) = (i0.val + (3 - k)) + N by omega, Nat.add_mod_right]
      simpa only [hidx] using hinv
    have h3 : w[(i0.val + 3) % N]'(Nat.mod_lt _ hN) = letA := by
      simpa using hbwd_get 0 (by omega) 0 letAInv (hm0_eq ▸ hm0_mem) letterRank_letAInv
    have h2 : w[(i0.val + 2) % N]'(Nat.mod_lt _ hN) = letB := by
      simpa using hbwd_get 1 (by omega) 3 letBInv (hm3_eq ▸ hm3_mem) letterRank_letBInv
    have h1 : w[(i0.val + 1) % N]'(Nat.mod_lt _ hN) = letAInv := by
      simpa using hbwd_get 2 (by omega) 2 letA (hm2_eq ▸ hm2_mem) letterRank_letA
    have h0 : w[i0.val % N]'(Nat.mod_lt _ hN) = letBInv := by
      simpa using hbwd_get 3 (by omega) 1 letB (hm1_eq ▸ hm1_mem) letterRank_letB
    refine ⟨renComp renSwapAB renFlipAll, ⟨i0.val, ?_⟩⟩
    rw [← List.map_rotate]
    refine List.ext_getElem (by simp [N, hN4]) fun k hk1 hk2 ↦ ?_
    have hk4 : k < 4 := by simpa using hk2
    simp only [List.getElem_map, List.getElem_rotate, show (k + i0.val) % w.length =
      (i0.val + k) % N by rw [add_comm]]
    match k with
    | 0 => simp [h0, renComp, renFlipAll, renSwapAB_letB]
    | 1 => simp [h1, renComp, renFlipAll, renSwapAB_letA]
    | 2 => simp [h2, renComp, renFlipAll, renSwapAB_letBInv]
    | 3 => simp [h3, renComp, renFlipAll, renSwapAB_letAInv]

private theorem zmod4_adj_inv (a b : ZMod 4) :
    a + 2 ≠ b → ({a + 2, b} : Finset (ZMod 4)) ≠ {0, 2} →
    (({a + 2, b} : Finset (ZMod 4)) ≠ {1, 2} → ({a + 2, b} : Finset (ZMod 4)) ≠ {3, 0} →
      ((a = 2 ∨ a = 1) ↔ (b = 2 ∨ b = 1))) ∧
    (({a + 2, b} : Finset (ZMod 4)) ≠ {0, 1} → ({a + 2, b} : Finset (ZMod 4)) ≠ {2, 3} →
      ((a = 2 ∨ a = 3) ↔ (b = 2 ∨ b = 3))) := by
  decide +revert

private theorem adj_inv_of_corner_zero (x y : Letter) (hred : letterInv x ≠ y)
    (hnd : ({letterRank (letterInv x), letterRank y} : Finset (ZMod 4)) ≠ {0, 2}) :
    (({letterRank (letterInv x), letterRank y} : Finset (ZMod 4)) ≠ {1, 2} →
      ({letterRank (letterInv x), letterRank y} : Finset (ZMod 4)) ≠ {3, 0} →
      ((x = letA ∨ x = letB) ↔ (y = letA ∨ y = letB))) ∧
    (({letterRank (letterInv x), letterRank y} : Finset (ZMod 4)) ≠ {0, 1} →
      ({letterRank (letterInv x), letterRank y} : Finset (ZMod 4)) ≠ {2, 3} →
      ((x = letA ∨ x = letBInv) ↔ (y = letA ∨ y = letBInv))) := by
  have hmem : ∀ z : Letter,
      ((z = letA ∨ z = letB) ↔ (letterRank z = 2 ∨ letterRank z = 1)) ∧
      ((z = letA ∨ z = letBInv) ↔ (letterRank z = 2 ∨ letterRank z = 3)) := fun z ↦ by
    simp only [← letterRank_injective.eq_iff, letterRank_letA, letterRank_letB, letterRank_letBInv,
      and_self]
  rw [letterRank_letterInv] at hnd ⊢
  have hred' : letterRank x + 2 ≠ letterRank y := fun h ↦
    hred (letterRank_injective (by rw [letterRank_letterInv, h]))
  rw [(hmem x).1, (hmem y).1, (hmem x).2, (hmem y).2]
  exact zmod4_adj_inv (letterRank x) (letterRank y) hred' hnd

/-- Every primitive, cyclically reduced, non-linking word admits a `D_4` generator renaming after
which it is either cyclically rotated to the commutator `[a, b, a⁻¹, b⁻¹]` or positive (all letters
in `{a, b}`). -/
theorem dichotomy_pos_or_commutator {w : List Letter}
    (hprim : w.IsPrimitive) (hnl : IsNonLinkingWord w) :
    ∃ σ : GenRenaming,
      (w.map σ ~r [letA, letB, letAInv, letBInv]) ∨
      (∀ x ∈ w.map σ, x = letA ∨ x = letB) := by
  have haux : ∀ (u : List Letter), u.IsPrimitive → (hu_nl : IsNonLinkingWord u) →
      (∀ i : ℕ, chordPair u hu_nl.isCycReduced.ne_nil i ≠ ({0, 2} : Finset (ZMod 4))) →
      ∃ σ : GenRenaming,
        (u.map σ ~r [letA, letB, letAInv, letBInv]) ∨
        (∀ x ∈ u.map σ, x = letA ∨ x = letB) := by
    intro u hu_prim hu_nl hd02
    have hu_cyc := hu_nl.isCycReduced; have hu_ne := hu_cyc.ne_nil
    obtain ⟨hbal1, hbal2⟩ := corner_counts_balanced hu_cyc hd02
    have hred_adj : ∀ k : ℕ, (hk : k + 1 < u.length) →
        letterInv (u[k]'(by omega)) ≠ u[k + 1]'hk := fun k hk ↦ by
      have hc := (isCycReduced_def u ▸ hu_cyc).2 ⟨k, by omega⟩
      simpa only [Fin.getElem_fin, Nat.mod_eq_of_lt hk] using hc
    by_cases h12 : (Finset.univ.filter fun i : Fin u.length ↦
        chordPair u hu_ne i.val = ({1, 2} : Finset (ZMod 4))).card = 0
    · have h30 : (Finset.univ.filter fun i : Fin u.length ↦
          chordPair u hu_ne i.val = ({3, 0} : Finset (ZMod 4))).card = 0 := by omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h12 h30
      refine (exists_renaming_pos_of_adj_inv hu_ne letB (Or.inl rfl) fun k hk ↦ ?_).imp
        fun _ h ↦ Or.inr h
      have hcp := chordPair_succ_eq hu_ne k hk
      have hnd := hd02 (k + 1); rw [hcp] at hnd
      have ha1 := h12 (Finset.mem_univ ⟨k + 1, hk⟩); rw [hcp] at ha1
      have ha2 := h30 (Finset.mem_univ ⟨k + 1, hk⟩); rw [hcp] at ha2
      exact (adj_inv_of_corner_zero _ _ (hred_adj k hk) hnd).1 ha1 ha2
    · by_cases h01 : (Finset.univ.filter fun i : Fin u.length ↦
          chordPair u hu_ne i.val = ({0, 1} : Finset (ZMod 4))).card = 0
      · have h23 : (Finset.univ.filter fun i : Fin u.length ↦
            chordPair u hu_ne i.val = ({2, 3} : Finset (ZMod 4))).card = 0 := by omega
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h01 h23
        refine (exists_renaming_pos_of_adj_inv hu_ne letBInv (Or.inr rfl) fun k hk ↦ ?_).imp
          fun _ h ↦ Or.inr h
        have hcp := chordPair_succ_eq hu_ne k hk
        have hnd := hd02 (k + 1); rw [hcp] at hnd
        have ha1 := h01 (Finset.mem_univ ⟨k + 1, hk⟩); rw [hcp] at ha1
        have ha2 := h23 (Finset.mem_univ ⟨k + 1, hk⟩); rw [hcp] at ha2
        exact (adj_inv_of_corner_zero _ _ (hred_adj k hk) hnd).2 ha1 ha2
      · obtain ⟨i01, hi01⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h01)
        obtain ⟨i12, hi12⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h12)
        have h23_pos : 0 < (Finset.univ.filter fun i : Fin u.length ↦
            chordPair u hu_ne i.val = ({2, 3} : Finset (ZMod 4))).card := by
          rw [← hbal1]; exact Nat.pos_of_ne_zero h01
        have h30_pos : 0 < (Finset.univ.filter fun i : Fin u.length ↦
            chordPair u hu_ne i.val = ({3, 0} : Finset (ZMod 4))).card := by
          rw [← hbal2]; exact Nat.pos_of_ne_zero h12
        obtain ⟨i23, hi23⟩ := Finset.card_pos.mp h23_pos
        obtain ⟨i30, hi30⟩ := Finset.card_pos.mp h30_pos
        obtain ⟨σ, hcomm⟩ := exists_renaming_commutator_of_four_corners hu_prim hu_nl hd02
          ⟨i01, (Finset.mem_filter.mp hi01).2⟩ ⟨i12, (Finset.mem_filter.mp hi12).2⟩
          ⟨i23, (Finset.mem_filter.mp hi23).2⟩ ⟨i30, (Finset.mem_filter.mp hi30).2⟩
        exact ⟨σ, Or.inl hcomm⟩
  rcases no_both_diagonals hnl with h02 | h13
  · exact haux w hprim hnl h02
  · have hprim' : (w.map renSwapAB).IsPrimitive := (renSwapAB.isPrimitive_map w).mpr hprim
    have hnl' : IsNonLinkingWord (w.map renSwapAB) := (renSwapAB.isNonLinkingWord_map w).mpr hnl
    have hd02' : ∀ i : ℕ, chordPair (w.map renSwapAB) hnl'.isCycReduced.ne_nil i ≠
        ({0, 2} : Finset (ZMod 4)) := fun i h ↦
      h13 i ((chordPair_swapAB hnl.isCycReduced.ne_nil i).mp h)
    obtain ⟨τ, hres⟩ := haux (w.map renSwapAB) hprim' hnl' hd02'
    refine ⟨renComp τ renSwapAB, ?_⟩
    have hmap : w.map (renComp τ renSwapAB) = (w.map renSwapAB).map τ := by rw [List.map_map]; rfl
    rwa [hmap]

end

end Papers.arxiv_2501_15550
