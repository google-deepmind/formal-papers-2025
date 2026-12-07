module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, "Optimum 1-Step
   Majority-Logic Decoding of Binary Reed-Muller Codes", arXiv:2508.08736 (v3),
   https://arxiv.org/abs/2508.08736. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08736.Decoder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `RM(1, 5)` Overlapping 1-Step Majority-Logic Decoding Bound

This module formalizes the `RM(1, 5)` witness showing that the paper's overlapping 1-step
majority-logic decoder (`boxRecoveryFamily 1 5`, `rmOneStepErrorMLD 1 5`) corrects up to `6` errors
uniformly across every message symbol, exceeding Peterson–Weldon's orthogonal 1-step
majority-logic upper bound `(32 - 1) / (2 * (4 - 1)) = 31 / 6 < 6` (Section 3, Theorem 2 /
Proposition 1 discussion in `arXiv:2508.08736v3`).

## Main declarations

- `Papers.arxiv_2508_08736.rm15_peterson_weldon_bound_lt_six`: numerical inequality
  `((2 ^ 5 : ℝ) - 1) / (2 * ((2 ^ (1 + 1) : ℝ) - 1)) < 6`.
- `Papers.arxiv_2508_08736.rm15_box_recovery_six_errors`: proof that `rmOneStepErrorMLD 1 5 y = a`
  whenever `hammingDist y (rmEncode 1 5 a) ≤ 6`.

## Source correspondence

- `RM_Decoding_arxiv.tex` (`arXiv:2508.08736v3`, Section 3, Theorem 2 and Proposition 1): see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_08736

private lemma rm15_eq_empty_or_singleton_fin {m : ℕ} {S : Finset (Fin m)} (hS : S.card ≤ 1) :
    S = ∅ ∨ ∃ i, S = {i} := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · exact Or.inl (Finset.card_eq_zero.mp h0)
  · exact Or.inr (Finset.card_eq_one.mp h1)

private lemma rm15_zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Numerical comparison for `RM(1, 5)` (`n = 32`, `d⊥ = 4`): Peterson–Weldon's orthogonal
1S-MLD upper bound `(32 - 1) / (2 * (4 - 1)) = 31 / 6` is strictly less than `6`. -/
theorem rm15_peterson_weldon_bound_lt_six :
    ((2 ^ 5 : ℝ) - 1) / (2 * ((2 ^ (1 + 1) : ℝ) - 1)) < 6 := by
  norm_num

private lemma rm15_zmod2_add_self (x : Fin 5 → ZMod 2) : x + x = 0 := by
  ext i
  rcases rm15_zmod2_eq_zero_or_one (x i) with h0 | h1
  · simp only [Pi.add_apply, Pi.zero_apply, h0, add_zero]
  · simp only [Pi.add_apply, Pi.zero_apply, h1]
    decide

private lemma rm15_zmod2_eq_of_add_eq_zero {x y : Fin 5 → ZMod 2} (h : x + y = 0) : x = y := by
  calc x = x + 0 := (add_zero x).symm
    _ = x + (x + y) := by rw [h]
    _ = (x + x) + y := (add_assoc x x y).symm
    _ = y := by rw [rm15_zmod2_add_self, zero_add]

private lemma card_nonzero_of_finrank_two {P : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hP : Module.finrank (ZMod 2) P = 2)
    [DecidablePred fun x : Fin 5 → ZMod 2 ↦ x ∈ P ∧ x ≠ 0] :
    (Finset.univ.filter fun x : Fin 5 → ZMod 2 ↦ x ∈ P ∧ x ≠ 0).card = 3 := by
  classical
  rw [Finset.filter_congr_decidable]
  have hcardP : (Finset.univ.filter fun x : Fin 5 → ZMod 2 ↦ x ∈ P).card = 4 := by
    have hnc : (P : Set (Fin 5 → ZMod 2)).ncard = 4 := by
      rw [← Nat.card_coe_set_eq]
      exact (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := P)).trans
        (by rw [Nat.card_zmod, hP]; decide)
    have hcoe : ((Finset.univ.filter fun x : Fin 5 → ZMod 2 ↦ x ∈ P : Finset _) :
        Set (Fin 5 → ZMod 2)) = (P : Set (Fin 5 → ZMod 2)) := by ext x; simp
    rw [← Set.ncard_coe_finset, hcoe, hnc]
  have hsplit : (Finset.univ.filter fun x : Fin 5 → ZMod 2 ↦ x ∈ P) =
      insert 0 (Finset.univ.filter fun x : Fin 5 → ZMod 2 ↦ x ∈ P ∧ x ≠ 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hx; by_cases hx0 : x = 0 <;> simp [hx, hx0]
    · rintro (rfl | ⟨hx, _⟩)
      · exact P.zero_mem
      · exact hx
  have h0not : (0 : Fin 5 → ZMod 2) ∉
      Finset.univ.filter fun x : Fin 5 → ZMod 2 ↦ x ∈ P ∧ x ≠ 0 := by simp
  rw [hsplit, Finset.card_insert_of_notMem h0not] at hcardP
  omega

private lemma rm15_two_subspace_eq_span_of_pair {P : Submodule (ZMod 2) (Fin 5 → ZMod 2)}
    (hP : Module.finrank (ZMod 2) P = 2) {x y : Fin 5 → ZMod 2}
    (hxP : x ∈ P) (hyP : y ∈ P) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) :
    Submodule.span (ZMod 2) {x, y} = P := by
  have hlin : LinearIndependent (ZMod 2) ![x, y] := by
    rw [linearIndependent_fin2]
    refine ⟨hy0, fun a ha ↦ ?_⟩
    rcases rm15_zmod2_eq_zero_or_one a with rfl | rfl
    · simp only [zero_smul, Matrix.cons_val_zero] at ha
      exact hx0 ha.symm
    · simp only [one_smul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero] at ha
      exact hxy ha.symm
  have hspan_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {x, y}) = 2 := by
    have hrange : ({x, y} : Set (Fin 5 → ZMod 2)) = Set.range ![x, y] := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      tauto
    rw [hrange, finrank_span_eq_card hlin, Fintype.card_fin]
  have hsub : Submodule.span (ZMod 2) {x, y} ≤ P :=
    Submodule.span_le.mpr (Set.pair_subset hxP hyP)
  exact Submodule.eq_of_le_of_finrank_eq hsub (by rw [hspan_dim, hP])

private lemma card_filter_not_isDiag_sym2 {α : Type*} [DecidableEq α] (A : Finset α) :
    (A.sym2.filter fun p ↦ ¬ p.IsDiag).card = A.card.choose 2 := by
  have heq : (A.sym2.filter fun p ↦ ¬ p.IsDiag) = A.offDiag.image Sym2.mk.uncurry := by
    ext p
    induction p using Sym2.ind with | _ a b =>
    simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
      Finset.mem_image, Finset.mem_offDiag, Function.uncurry_apply_pair, Prod.exists]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
    · rintro ⟨a', b', ⟨ha', hb', hab'⟩, hmk⟩
      rcases Sym2.eq_iff.mp hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨ha', hb'⟩, hab'⟩
      · exact ⟨⟨hb', ha'⟩, Ne.symm hab'⟩
  have h2to1 : 2 * (A.offDiag.image Sym2.mk.uncurry).card = A.offDiag.card := by
    have hsum : ∑ p ∈ A.offDiag.image Sym2.mk.uncurry,
        (A.offDiag.filter fun q : α × α ↦ Sym2.mk.uncurry q = p).card = A.offDiag.card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := Sym2.mk.uncurry)]
      intro q hq
      exact Finset.mem_image_of_mem _ hq
    have hconst : ∀ p ∈ A.offDiag.image Sym2.mk.uncurry,
        (A.offDiag.filter fun q : α × α ↦ Sym2.mk.uncurry q = p).card = 2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
      have haA := (Finset.mem_offDiag.mp hab).1
      have hbA := (Finset.mem_offDiag.mp hab).2.1
      have hne := (Finset.mem_offDiag.mp hab).2.2
      have hpair : (A.offDiag.filter fun q : α × α ↦
          Sym2.mk.uncurry q = Function.uncurry Sym2.mk (a, b)) = {(a, b), (b, a)} := by
        ext ⟨c, d⟩
        rw [Finset.mem_filter, Finset.mem_offDiag]
        simp only [Function.uncurry_apply_pair, Sym2.eq_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hcd⟩; exact hcd
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨haA, hbA, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hbA, haA, Ne.symm hne⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hpair, Finset.card_pair (fun heq ↦ hne (Prod.mk.inj heq).1)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum
  have hoff := A.offDiag_card
  have hch := Nat.choose_two_right A.card
  rw [heq]
  have : 2 * A.card.choose 2 = A.card * (A.card - 1) := by
    rw [hch]
    have heven := Nat.even_mul_pred_self A.card
    rw [even_iff_two_dvd] at heven
    omega
  have hoff' : A.offDiag.card = A.card * (A.card - 1) := by
    rw [hoff, Nat.mul_sub_left_distrib, mul_one]
  omega

private lemma card_two_subspaces_subset_six_le_four {E0 : Finset (Fin 5 → ZMod 2)}
    (h0 : (0 : Fin 5 → ZMod 2) ∉ E0) (hcard6 : E0.card = 6)
    (nz : Submodule (ZMod 2) (Fin 5 → ZMod 2) → Finset (Fin 5 → ZMod 2))
    (hnz : ∀ P x, x ∈ nz P ↔ x ∈ P ∧ x ≠ 0)
    [DecidablePred fun P : Submodule (ZMod 2) (Fin 5 → ZMod 2) ↦
      Module.finrank (ZMod 2) P = 2 ∧ nz P ⊆ E0] :
    (Finset.univ.filter fun P : Submodule (ZMod 2) (Fin 5 → ZMod 2) ↦
      Module.finrank (ZMod 2) P = 2 ∧ nz P ⊆ E0).card ≤ 4 := by
  classical
  rw [Finset.filter_congr_decidable]
  let Q3 := Finset.univ.filter fun P : Submodule (ZMod 2) (Fin 5 → ZMod 2) ↦
    Module.finrank (ZMod 2) P = 2 ∧ nz P ⊆ E0
  let pairsOf : Finset (Fin 5 → ZMod 2) → Finset (Sym2 (Fin 5 → ZMod 2)) :=
    fun A ↦ A.sym2.filter fun p ↦ ¬ p.IsDiag
  by_contra hgt
  change ¬ Q3.card ≤ 4 at hgt
  have hge5 : 5 ≤ Q3.card := by omega
  have hdisj : (Q3 : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))).Pairwise
      fun P P' ↦ Disjoint (pairsOf (nz P)) (pairsOf (nz P')) := by
    intro P hP P' hP' hne
    have hPdim := (Finset.mem_filter.mp (Finset.mem_coe.mp hP)).2.1
    have hP'dim := (Finset.mem_filter.mp (Finset.mem_coe.mp hP')).2.1
    rw [Finset.disjoint_left]
    intro p hp hp'
    induction p using Sym2.ind with | _ x y =>
    simp only [pairsOf, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, hnz]
      at hp hp'
    have h1 := rm15_two_subspace_eq_span_of_pair hPdim hp.1.1.1 hp.1.2.1 hp.1.1.2 hp.1.2.2 hp.2
    have h2 := rm15_two_subspace_eq_span_of_pair hP'dim hp'.1.1.1 hp'.1.2.1 hp'.1.1.2 hp'.1.2.2 hp.2
    exact hne (h1.symm.trans h2)
  have hsubE0 : Q3.biUnion (fun P ↦ pairsOf (nz P)) ⊆ pairsOf E0 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨P, hPQ, hpP⟩
    have hnzSub : nz P ⊆ E0 := (Finset.mem_filter.mp hPQ).2.2
    simp only [pairsOf, Finset.mem_filter] at hpP ⊢
    exact ⟨Finset.sym2_mono hnzSub hpP.1, hpP.2⟩
  have hcardP : ∀ P ∈ Q3, (pairsOf (nz P)).card = 3 := by
    intro P hP
    have hdim := (Finset.mem_filter.mp hP).2.1
    have hnzEq : nz P = Finset.univ.filter fun x : Fin 5 → ZMod 2 ↦ x ∈ P ∧ x ≠ 0 := by
      ext x; simp [hnz]
    rw [card_filter_not_isDiag_sym2, hnzEq, card_nonzero_of_finrank_two hdim]
    decide
  have hsum_eq : (Q3.biUnion fun P ↦ pairsOf (nz P)).card = 3 * Q3.card := by
    rw [Finset.card_biUnion (fun P hP P' hP' hne ↦ hdisj hP hP' hne)]
    rw [Finset.sum_congr rfl hcardP, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcardE0pairs : (pairsOf E0).card = 15 := by
    rw [card_filter_not_isDiag_sym2, hcard6]
    decide
  have hle5 : Q3.card ≤ 5 := by
    have hle := Finset.card_le_card hsubE0
    rw [hsum_eq, hcardE0pairs] at hle
    omega
  have hQ3_eq5 : Q3.card = 5 := by omega
  have hfull : Q3.biUnion (fun P ↦ pairsOf (nz P)) = pairsOf E0 :=
    Finset.eq_of_subset_of_card_le hsubE0 (by rw [hsum_eq, hQ3_eq5, hcardE0pairs])
  have hclosed : ∀ a ∈ E0, ∀ b ∈ E0, a ≠ b → a + b ∈ E0 := by
    intro a ha b hb hab
    have hp : s(a, b) ∈ pairsOf E0 := by
      simp only [pairsOf, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
      exact ⟨⟨ha, hb⟩, hab⟩
    rw [← hfull] at hp
    rcases Finset.mem_biUnion.mp hp with ⟨P, hPQ, hpP⟩
    simp only [pairsOf, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, hnz]
      at hpP
    have hnzSub : nz P ⊆ E0 := (Finset.mem_filter.mp hPQ).2.2
    have hmemP : a + b ∈ P := P.add_mem hpP.1.1.1 hpP.1.2.1
    have hne0 : a + b ≠ 0 := fun heq ↦ hab (rm15_zmod2_eq_of_add_eq_zero heq)
    exact hnzSub ((hnz P (a + b)).mpr ⟨hmemP, hne0⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < E0.card)
  have habE0 : a + b ∈ E0 := hclosed a ha b hb hab
  have hdiff : ¬ E0 ⊆ {a, b, a + b} := by
    intro hsub
    have hle := Finset.card_le_card hsub
    have hle3 : ({a, b, a + b} : Finset (Fin 5 → ZMod 2)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
    omega
  rw [Finset.not_subset] at hdiff
  rcases hdiff with ⟨c, hcE0, hcnot⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcnot
  rcases hcnot with ⟨hca, hcb, hcab⟩
  have hacE0 : a + c ∈ E0 := hclosed a ha c hcE0 (Ne.symm hca)
  have hbcE0 : b + c ∈ E0 := hclosed b hb c hcE0 (Ne.symm hcb)
  have habcE0 : a + b + c ∈ E0 := hclosed (a + b) habE0 c hcE0 (Ne.symm hcab)
  have hsub7 : {a, b, a + b, c, a + c, b + c, a + b + c} ⊆ E0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hha0 : a ≠ 0 := fun hz ↦ h0 (hz ▸ ha)
  have hhb0 : b ≠ 0 := fun hz ↦ h0 (hz ▸ hb)
  have hhc0 : c ≠ 0 := fun hz ↦ h0 (hz ▸ hcE0)
  have hxab0 : a + b ≠ 0 := fun h ↦ hab (rm15_zmod2_eq_of_add_eq_zero h)
  have h7card : ({a, b, a + b, c, a + c, b + c, a + b + c} : Finset (Fin 5 → ZMod 2)).card = 7 := by
    have hab_c : a + b ≠ c := Ne.symm hcab
    have ha_b : a ≠ b := hab
    have ha_ab : a ≠ a + b := fun heq ↦ hhb0 (by
      calc b = a + (a + b) := by rw [← add_assoc, rm15_zmod2_add_self, zero_add]
        _ = a + a := by rw [← heq]
        _ = 0 := rm15_zmod2_add_self a)
    have ha_c : a ≠ c := Ne.symm hca
    have ha_ac : a ≠ a + c := fun heq ↦ hhc0 (by
      calc c = a + (a + c) := by rw [← add_assoc, rm15_zmod2_add_self, zero_add]
        _ = a + a := by rw [← heq]
        _ = 0 := rm15_zmod2_add_self a)
    have ha_bc : a ≠ b + c := fun heq ↦ hcab (by
      calc c = b + (b + c) := by rw [← add_assoc, rm15_zmod2_add_self, zero_add]
        _ = b + a := by rw [← heq]
        _ = a + b := add_comm b a)
    have ha_abc : a ≠ a + b + c := fun heq ↦ hcb (by
      calc c = (a + b) + (a + b + c) := by
            rw [← add_assoc, rm15_zmod2_add_self, zero_add]
        _ = (a + b) + a := by rw [← heq]
        _ = (a + a) + b := by ac_rfl
        _ = b := by rw [rm15_zmod2_add_self, zero_add])
    have hb_ab : b ≠ a + b := fun heq ↦ hha0 (by
      calc a = b + (a + b) := by rw [add_comm a b, ← add_assoc, rm15_zmod2_add_self, zero_add]
        _ = b + b := by rw [← heq]
        _ = 0 := rm15_zmod2_add_self b)
    have hb_c : b ≠ c := Ne.symm hcb
    have hb_ac : b ≠ a + c := fun heq ↦ ha_bc (by
      calc a = (a + c) + c := by rw [add_assoc, rm15_zmod2_add_self, add_zero]
        _ = b + c := by rw [heq])
    have hb_bc : b ≠ b + c := fun heq ↦ hhc0 (by
      calc c = b + (b + c) := by rw [← add_assoc, rm15_zmod2_add_self, zero_add]
        _ = b + b := by rw [← heq]
        _ = 0 := rm15_zmod2_add_self b)
    have hb_abc : b ≠ a + b + c := fun heq ↦ hca (by
      calc c = (a + b) + (a + b + c) := by
            rw [← add_assoc, rm15_zmod2_add_self, zero_add]
        _ = (a + b) + b := by rw [← heq]
        _ = a + (b + b) := add_assoc a b b
        _ = a := by rw [rm15_zmod2_add_self, add_zero])
    have hab_ac : a + b ≠ a + c := fun heq ↦ hcb (by
      calc c = a + (a + c) := by rw [← add_assoc, rm15_zmod2_add_self, zero_add]
        _ = a + (a + b) := by rw [← heq]
        _ = b := by rw [← add_assoc, rm15_zmod2_add_self, zero_add])
    have hab_bc : a + b ≠ b + c := fun heq ↦ hca (by
      calc c = b + (b + c) := by rw [← add_assoc, rm15_zmod2_add_self, zero_add]
        _ = b + (a + b) := by rw [← heq]
        _ = a := by rw [add_comm a b, ← add_assoc, rm15_zmod2_add_self, zero_add])
    have hab_abc : a + b ≠ a + b + c := fun heq ↦ hhc0 (by
      calc c = (a + b) + (a + b + c) := by rw [← add_assoc, rm15_zmod2_add_self, zero_add]
        _ = (a + b) + (a + b) := by rw [← heq]
        _ = 0 := rm15_zmod2_add_self _)
    have hc_ac : c ≠ a + c := fun heq ↦ hha0 (by
      calc a = (a + c) + c := by rw [add_assoc, rm15_zmod2_add_self, add_zero]
        _ = c + c := by rw [← heq]
        _ = 0 := rm15_zmod2_add_self c)
    have hc_bc : c ≠ b + c := fun heq ↦ hhb0 (by
      calc b = (b + c) + c := by rw [add_assoc, rm15_zmod2_add_self, add_zero]
        _ = c + c := by rw [← heq]
        _ = 0 := rm15_zmod2_add_self c)
    have hc_abc : c ≠ a + b + c := fun heq ↦ hxab0 (by
      calc a + b = (a + b + c) + c := by rw [add_assoc, rm15_zmod2_add_self, add_zero]
        _ = c + c := by rw [← heq]
        _ = 0 := rm15_zmod2_add_self c)
    have hac_bc : a + c ≠ b + c := fun heq ↦ hab (by
      calc a = (a + c) + c := by rw [add_assoc, rm15_zmod2_add_self, add_zero]
        _ = (b + c) + c := by rw [heq]
        _ = b := by rw [add_assoc, rm15_zmod2_add_self, add_zero])
    have hac_abc : a + c ≠ a + b + c := fun heq ↦ hhb0 (by
      calc b = (a + c) + (a + b + c) := by
            calc b = ((a + c) + (a + c)) + b := by rw [rm15_zmod2_add_self, zero_add]
              _ = (a + c) + (a + b + c) := by ac_rfl
        _ = (a + c) + (a + c) := by rw [← heq]
        _ = 0 := rm15_zmod2_add_self _)
    have hbc_abc : b + c ≠ a + b + c := fun heq ↦ hha0 (by
      calc a = (b + c) + (a + b + c) := by
            calc a = ((b + c) + (b + c)) + a := by rw [rm15_zmod2_add_self, zero_add]
              _ = (b + c) + (a + b + c) := by ac_rfl
        _ = (b + c) + (b + c) := by rw [← heq]
        _ = 0 := rm15_zmod2_add_self _)
    rw [Finset.card_insert_of_notMem (by simp [ha_b, ha_ab, ha_c, ha_ac, ha_bc, ha_abc]),
      Finset.card_insert_of_notMem (by simp [hb_ab, hb_c, hb_ac, hb_bc, hb_abc]),
      Finset.card_insert_of_notMem (by simp [hab_c, hab_ac, hab_bc, hab_abc]),
      Finset.card_insert_of_notMem (by simp [hc_ac, hc_bc, hc_abc]),
      Finset.card_insert_of_notMem (by simp [hac_bc, hac_abc]),
      Finset.card_pair hbc_abc]
  have hle7 := Finset.card_le_card hsub7
  omega

/-- `RM(1, 5)` overlapping 1S-MLD theorem (`README.md#formalization-notes` witness for Theorem 2):
the paper's `boxRecoveryFamily 1 5` corrects up to `6` errors uniformly across every message symbol
(both `a₀` and the first-order symbols `a₁..a₅`), exceeding Peterson–Weldon's orthogonal bound
`(32 - 1) / (2 * (4 - 1)) = 31 / 6 < 6`. -/
theorem rm15_box_recovery_six_errors
    {a : {S : Finset (Fin 5) // S.card ≤ 1} → ZMod 2}
    {y : (Fin 5 → ZMod 2) → ZMod 2}
    (herr : hammingDist y (rmEncode 1 5 a) ≤ 6) :
    rmOneStepErrorMLD 1 5 y = a := by
  classical
  ext S
  rw [rmOneStepErrorMLD_def]
  refine oneStepMLDSymbol_eq_of_two_mul_corrupted_lt
    (G := rmGenMatrix 1 5) (a := a) (j := S)
    (fun b ↦ sum_col_rmGenMatrix_boxRecoveryFamily (by omega) S b) ?_
  rw [card_boxRecoveryFamily 1 5 S]
  let corr : Finset (Option (rmPetalSubspaces 1 S.1)) :=
    Finset.univ.filter fun b ↦
      ∑ i ∈ boxRecoveryFamily 1 5 S b, (y i - Matrix.vecMul a (rmGenMatrix 1 5) i) ≠ 0
  let E : Finset (Fin 5 → ZMod 2) := Finset.univ.filter fun x ↦ y x ≠ rmEncode 1 5 a x
  have hEcard : E.card ≤ 6 := herr
  have hhit_mem : ∀ b ∈ corr, ∃ i ∈ boxRecoveryFamily 1 5 S b, i ∈ E := by
    intro b hb
    have hne : ∑ i ∈ boxRecoveryFamily 1 5 S b,
        (y i - Matrix.vecMul a (rmGenMatrix 1 5) i) ≠ 0 :=
      (Finset.mem_filter.mp hb).2
    by_contra hnone
    push Not at hnone
    refine hne (Finset.sum_eq_zero fun i hi ↦ ?_)
    have hiE : i ∉ E := hnone i hi
    have hyi : y i = rmEncode 1 5 a i := by simpa [E] using hiE
    rw [← rmEncode_eq_vecMul, hyi, sub_self]
  rcases rm15_eq_empty_or_singleton_fin S.2 with hS0 | ⟨j₀, hSj⟩
  · -- Order-0 symbol `S = ∅`: `1 + qBinom 2 5 2 = 1 + 155 = 156` votes, petals `{u, v, u + v}`
    have hq52 : qBinom (2 : ℕ) (5 - S.1.card) (1 + 1 - S.1.card) = 155 := by
      rw [hS0, Finset.card_empty]
      decide
    rw [hq52]
    suffices hle : corr.card ≤ 76 by
      have hcorr_eq : (Finset.univ.filter fun b : Option (rmPetalSubspaces 1 S.1) ↦
          ∑ i ∈ boxRecoveryFamily 1 5 S b,
            (y i - Matrix.vecMul a (rmGenMatrix 1 5) i) ≠ 0) = corr := rfl
      rw [hcorr_eq]
      omega
    let kerFin : ℕ := if (0 : Fin 5 → ZMod 2) ∈ E then 1 else 0
    let E0 : Finset (Fin 5 → ZMod 2) := E.erase 0
    have h0_notin_E0 : (0 : Fin 5 → ZMod 2) ∉ E0 := Finset.notMem_erase 0 E
    have hE0_card : kerFin + E0.card = E.card := by
      by_cases h0E : (0 : Fin 5 → ZMod 2) ∈ E
      · have hc := Finset.card_erase_add_one h0E
        change (if (0 : Fin 5 → ZMod 2) ∈ E then 1 else 0) + (E.erase 0).card = E.card
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h0E h]
        omega
      · have heq : E0 = E := Finset.erase_eq_of_notMem h0E
        simp [kerFin, h0E, heq]
    let Q := Finset.univ.filter fun F : Submodule (ZMod 2) (Fin 5 → ZMod 2) ↦
      rmKernelSubmodule S.1 ≤ F ∧ Module.finrank (ZMod 2) F = 2
    have hkerS : rmKernelSubmodule S.1 = ⊥ := by
      ext x
      simp [hS0, mem_rmKernelSubmodule_iff, funext_iff]
    let nz : Submodule (ZMod 2) (Fin 5 → ZMod 2) → Finset (Fin 5 → ZMod 2) :=
      fun P ↦ Finset.univ.filter fun x ↦ x ∈ P ∧ x ≠ 0
    have hcorr_split : corr.card ≤ kerFin +
        (Q.filter fun F ↦ ((nz F ∩ E0).card = 1 ∨ (nz F ∩ E0).card = 3)).card := by
      let corrSome := corr.filter fun b ↦ b ≠ none
      have hnone_le : (corr.filter fun b ↦ b = none).card ≤ kerFin := by
        by_cases h0E : (0 : Fin 5 → ZMod 2) ∈ E
        · simp only [kerFin, h0E, ↓reduceIte]
          have hsub1 : corr.filter (fun b ↦ b = none) ⊆ {none} := fun b hb ↦ by
            simp [(Finset.mem_filter.mp hb).2]
          exact (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton])
        · simp only [kerFin, h0E, ↓reduceIte]
          suffices hemp : corr.filter (fun b ↦ b = none) = ∅ by simp [hemp]
          rw [Finset.filter_eq_empty_iff]
          intro b hb
          rintro rfl
          obtain ⟨i, hiR, hiE⟩ := hhit_mem none hb
          rw [boxRecoveryFamily_none, hS0, mem_rmKernelFinset_iff] at hiR
          have hi0 : i = 0 := funext fun j ↦ hiR j (Finset.notMem_empty j)
          exact h0E (hi0 ▸ hiE)
      have hcard_add : corr.card = (corr.filter fun b ↦ b = none).card + corrSome.card :=
        (Finset.card_filter_add_card_filter_not (fun b ↦ b = none) (s := corr)).symm
      have hsome_le : corrSome.card ≤
          (Q.filter fun F ↦ ((nz F ∩ E0).card = 1 ∨ (nz F ∩ E0).card = 3)).card := by
        refine Finset.card_le_card_of_injOn (fun b ↦ match b with | none => ⊥ | some F => F.1)
          ?_ ?_
        · rintro (_ | F) hb
          · simp [corrSome] at hb
          · have hFmem : F.1 ∈ Q := by
              have hFsub := mem_rmPetalSubspaces_iff.mp F.2
              simpa [Q] using hFsub
            have hcorrB := (Finset.mem_filter.mp hb).1
            have hneSum : ∑ i ∈ rmPetalFinset S.1 F.1,
                (y i - Matrix.vecMul a (rmGenMatrix 1 5) i) ≠ 0 := by
              simpa [corr, boxRecoveryFamily_some] using (Finset.mem_filter.mp hcorrB).2
            have hpet_eq : rmPetalFinset S.1 F.1 = nz F.1 := by
              ext x
              simp only [mem_rmPetalFinset_iff, hS0, mem_rmKernelFinset_iff, nz, Finset.mem_filter,
                Finset.mem_univ, true_and, Finset.notMem_empty, not_false_eq_true, forall_true_left]
              constructor
              · rintro ⟨hxF, hnz⟩; exact ⟨hxF, fun hz ↦ hnz (fun j ↦ congrFun hz j)⟩
              · rintro ⟨hxF, hnz⟩; exact ⟨hxF, fun hz ↦ hnz (funext hz)⟩
            rw [hpet_eq] at hneSum
            have hodd : (nz F.1 ∩ E0).card % 2 = 1 := by
              have hsplit : ∑ i ∈ nz F.1, (y i - Matrix.vecMul a (rmGenMatrix 1 5) i) =
                  ∑ i ∈ nz F.1 ∩ E0, (1 : ZMod 2) := by
                have hzero_out : ∀ i ∈ nz F.1, i ∉ nz F.1 ∩ E0 →
                    y i - Matrix.vecMul a (rmGenMatrix 1 5) i = 0 := by
                  intro i hiF hinot
                  have hi_notE0 : i ∉ E0 := fun hiE0 ↦ hinot (Finset.mem_inter.mpr ⟨hiF, hiE0⟩)
                  have hi_ne0 : i ≠ 0 := (Finset.mem_filter.mp hiF).2.2
                  have hi_notE : i ∉ E := fun hiE ↦ hi_notE0 (Finset.mem_erase.mpr ⟨hi_ne0, hiE⟩)
                  have hyi : y i = rmEncode 1 5 a i := by simpa [E] using hi_notE
                  rw [← rmEncode_eq_vecMul, hyi, sub_self]
                have hone_in : ∀ i ∈ nz F.1 ∩ E0,
                    y i - Matrix.vecMul a (rmGenMatrix 1 5) i = 1 := by
                  intro i hi
                  have hiE : i ∈ E := Finset.erase_subset 0 E (Finset.mem_inter.mp hi).2
                  have hne : y i ≠ rmEncode 1 5 a i := (Finset.mem_filter.mp hiE).2
                  rw [rmEncode_eq_vecMul] at hne
                  rcases rm15_zmod2_eq_zero_or_one (y i) with hy0 | hy1 <;>
                    rcases rm15_zmod2_eq_zero_or_one (Matrix.vecMul a (rmGenMatrix 1 5) i) with
                      hx0 | hx1
                  · exact False.elim (hne (hy0.trans hx0.symm))
                  · rw [hy0, hx1]; decide
                  · rw [hy1, hx0]; decide
                  · exact False.elim (hne (hy1.trans hx1.symm))
                rw [← Finset.sum_subset Finset.inter_subset_left hzero_out]
                exact Finset.sum_congr rfl hone_in
              rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one] at hneSum
              by_contra hev
              have hdvd : 2 ∣ (nz F.1 ∩ E0).card := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
              rcases hdvd with ⟨t, ht⟩
              apply hneSum
              rw [ht, Nat.cast_mul, Nat.cast_ofNat]
              have h2 : (2 : ZMod 2) = 0 := by decide
              rw [h2, zero_mul]
            have hle3 : (nz F.1 ∩ E0).card ≤ 3 := by
              calc (nz F.1 ∩ E0).card ≤ (nz F.1).card :=
                    Finset.card_le_card Finset.inter_subset_left
                _ = 3 := card_nonzero_of_finrank_two ((Finset.mem_filter.mp hFmem).2.2)
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hFmem, ?_⟩)
            interval_cases h : (nz F.1 ∩ E0).card
            · simp at hodd
            · exact Or.inl rfl
            · simp at hodd
            · exact Or.inr rfl
        · rintro (_ | F₁) h₁ (_ | F₂) h₂ heq
          · simp [corrSome] at h₁
          · simp [corrSome] at h₁
          · simp [corrSome] at h₂
          · exact congrArg some (Subtype.ext heq)
      omega
    -- Double-count point-subspace incidences & pairs in `E0` over all 2-subspaces in `Q`
    let Q1 := Q.filter fun F ↦ (nz F ∩ E0).card = 1
    let Q2 := Q.filter fun F ↦ (nz F ∩ E0).card = 2
    let Q3' := Q.filter fun F ↦ (nz F ∩ E0).card = 3
    have hdisj13 : Disjoint Q1 Q3' := Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ by omega
    have hunion13 : (Q.filter fun F ↦ ((nz F ∩ E0).card = 1 ∨ (nz F ∩ E0).card = 3)) =
        Q1 ∪ Q3' := by
      ext F; simp only [Q1, Q3', Finset.mem_filter, Finset.mem_union]; tauto
    have hcard13 : (Q.filter fun F ↦ ((nz F ∩ E0).card = 1 ∨ (nz F ∩ E0).card = 3)).card =
        Q1.card + Q3'.card := by
      rw [hunion13, Finset.card_union_of_disjoint hdisj13]
    have hinc_count : Q1.card + 2 * Q2.card + 3 * Q3'.card = 15 * E0.card := by
      have hcomm :
          (∑ F ∈ Q, (nz F ∩ E0).card) =
            ∑ x ∈ E0, (Q.filter fun F ↦ x ∈ nz F).card := by
        have hl : (∑ F ∈ Q, (nz F ∩ E0).card) =
            ∑ F ∈ Q, ∑ x ∈ E0, if x ∈ nz F then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm,
            Finset.sum_const, smul_eq_mul, mul_one]
        have hr : (∑ x ∈ E0, (Q.filter fun F ↦ x ∈ nz F).card) =
            ∑ x ∈ E0, ∑ F ∈ Q, if x ∈ nz F then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hl, Finset.sum_comm, hr]
      have hLHS : (∑ F ∈ Q, (nz F ∩ E0).card) = Q1.card + 2 * Q2.card + 3 * Q3'.card := by
        have hpart : Q = Q1 ∪ Q2 ∪ Q3' ∪ (Q.filter fun F ↦ (nz F ∩ E0).card = 0) := by
          ext F
          simp only [Finset.mem_union, Finset.mem_filter, Q1, Q2, Q3']
          constructor
          · intro hFQ
            have hle3 : (nz F ∩ E0).card ≤ 3 := by
              calc (nz F ∩ E0).card ≤ (nz F).card := Finset.card_le_card Finset.inter_subset_left
                _ = 3 := card_nonzero_of_finrank_two ((Finset.mem_filter.mp hFQ).2.2)
            interval_cases h : (nz F ∩ E0).card
            · exact Or.inr ⟨hFQ, rfl⟩
            · exact Or.inl (Or.inl (Or.inl ⟨hFQ, rfl⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨hFQ, rfl⟩))
            · exact Or.inl (Or.inr ⟨hFQ, rfl⟩)
          · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        have h0sum : ∑ F ∈ Q.filter (fun F ↦ (nz F ∩ E0).card = 0), (nz F ∩ E0).card = 0 :=
          Finset.sum_eq_zero fun F hF ↦ (Finset.mem_filter.mp hF).2
        have hd12 : Disjoint Q1 Q2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hd12_3 : Disjoint (Q1 ∪ Q2) Q3' :=
          Finset.disjoint_left.mpr fun F h12 h3 ↦ by
            simp only [Q1, Q2, Q3', Finset.mem_union, Finset.mem_filter] at h12 h3
            omega
        have hd123_0 : Disjoint (Q1 ∪ Q2 ∪ Q3') (Q.filter fun F ↦ (nz F ∩ E0).card = 0) :=
          Finset.disjoint_left.mpr fun F h123 h0 ↦ by
            simp only [Q1, Q2, Q3', Finset.mem_union, Finset.mem_filter] at h123 h0
            omega
        rw [hpart, Finset.sum_union hd123_0, h0sum, add_zero, Finset.sum_union hd12_3,
          Finset.sum_union hd12]
        have hs1 : ∑ F ∈ Q1, (nz F ∩ E0).card = Q1.card := by
          rw [Finset.sum_congr rfl fun F hF ↦ (Finset.mem_filter.mp hF).2,
            Finset.sum_const, smul_eq_mul, mul_one]
        have hs2 : ∑ F ∈ Q2, (nz F ∩ E0).card = 2 * Q2.card := by
          rw [Finset.sum_congr rfl fun F hF ↦ (Finset.mem_filter.mp hF).2,
            Finset.sum_const, smul_eq_mul, mul_comm]
        have hs3 : ∑ F ∈ Q3', (nz F ∩ E0).card = 3 * Q3'.card := by
          rw [Finset.sum_congr rfl fun F hF ↦ (Finset.mem_filter.mp hF).2,
            Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hs1, hs2, hs3]
      have hRHS : (∑ x ∈ E0, (Q.filter fun F ↦ x ∈ nz F).card) = 15 * E0.card := by
        have heach : ∀ x ∈ E0, (Q.filter fun F ↦ x ∈ nz F).card = 15 := by
          intro x hxE0
          have hx_notS : x ∉ rmKernelFinset S.1 := by
            intro hxK
            rw [hS0, mem_rmKernelFinset_iff] at hxK
            have hx0 : x = 0 := funext fun j ↦ hxK j (Finset.notMem_empty j)
            exact h0_notin_E0 (hx0 ▸ hxE0)
          have hpet := card_rmPetalFamily_filter_mem (r := 1) (m := 5) S.2 hx_notS
          have hqb15 : qBinom (2 : ℕ) (5 - S.1.card - 1) (1 - S.1.card) = 15 := by
            rw [hS0, Finset.card_empty]
            decide
          rw [hqb15] at hpet
          rw [← hpet]
          refine Finset.card_bij (fun F _ ↦ rmPetalFinset S.1 F) ?_ ?_ ?_
          · intro F hF
            rcases Finset.mem_filter.mp hF with ⟨hFQ, hxF⟩
            have hFsub : F ∈ rmPetalSubspaces 1 S.1 :=
              mem_rmPetalSubspaces_iff.mpr (Finset.mem_filter.mp hFQ).2
            refine Finset.mem_filter.mpr ⟨mem_rmPetalFamily_iff.mpr ⟨F, hFsub, rfl⟩, ?_⟩
            rw [mem_rmPetalFinset_iff]
            exact ⟨(Finset.mem_filter.mp hxF).2.1, hx_notS⟩
          · intro F₁ hF₁ F₂ hF₂ heq
            exact rmPetalFinset_injOn 1 S.1
              (mem_rmPetalSubspaces_iff.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hF₁).1).2)
              (mem_rmPetalSubspaces_iff.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hF₂).1).2)
              heq
          · intro T hT
            rcases Finset.mem_filter.mp hT with ⟨hTfam, hxT⟩
            obtain ⟨F, hFsub, rfl⟩ := mem_rmPetalFamily_iff.mp hTfam
            have hFQ : F ∈ Q :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_rmPetalSubspaces_iff.mp hFsub⟩
            have hxnz : x ∈ nz F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (mem_rmPetalFinset_iff.mp hxT).1, fun hx0 ↦ h0_notin_E0 (hx0 ▸ hxE0)⟩
            exact ⟨F, Finset.mem_filter.mpr ⟨hFQ, hxnz⟩, rfl⟩
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
      exact hLHS.symm.trans (hcomm.trans hRHS)
    have hpair_count : Q2.card + 3 * Q3'.card = E0.card.choose 2 := by
      let pairsOf : Finset (Fin 5 → ZMod 2) → Finset (Sym2 (Fin 5 → ZMod 2)) :=
        fun A ↦ A.sym2.filter fun p ↦ ¬ p.IsDiag
      have hp_eq : pairsOf E0 = Q.biUnion (fun F ↦ pairsOf (nz F ∩ E0)) := by
        ext p
        induction p using Sym2.ind with | _ x y =>
        simp only [pairsOf, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
          Finset.mem_biUnion, Finset.mem_inter, nz, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hx, hy⟩, hxy⟩
          have hx0 : x ≠ 0 := fun hz ↦ h0_notin_E0 (hz ▸ hx)
          have hy0 : y ≠ 0 := fun hz ↦ h0_notin_E0 (hz ▸ hy)
          let P := Submodule.span (ZMod 2) {x, y}
          have hlin : LinearIndependent (ZMod 2) ![x, y] := by
            rw [linearIndependent_fin2]
            refine ⟨hy0, fun a ha ↦ ?_⟩
            rcases rm15_zmod2_eq_zero_or_one a with rfl | rfl
            · simp only [zero_smul, Matrix.cons_val_zero] at ha
              exact hx0 ha.symm
            · simp only [one_smul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                Matrix.cons_val_zero] at ha
              exact hxy ha.symm
          have hdimP : Module.finrank (ZMod 2) P = 2 := by
            have hrange : ({x, y} : Set (Fin 5 → ZMod 2)) = Set.range ![x, y] := by
              ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
                Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]; tauto
            rw [show P = Submodule.span (ZMod 2) (Set.range ![x, y]) by simp [P, hrange],
              finrank_span_eq_card hlin, Fintype.card_fin]
          refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hkerS]; exact bot_le, hdimP⟩,
            ⟨⟨⟨Submodule.subset_span (Set.mem_insert x _), hx0⟩, hx⟩,
              ⟨Submodule.subset_span (Set.mem_insert_of_mem x rfl), hy0⟩, hy⟩, hxy⟩
        · rintro ⟨F, _, ⟨⟨⟨_, _⟩, hx⟩, ⟨⟨_, _⟩, hy⟩⟩, hxy⟩
          exact ⟨⟨hx, hy⟩, hxy⟩
      have hdisjP : (Q : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))).Pairwise
          fun F F' ↦ Disjoint (pairsOf (nz F ∩ E0)) (pairsOf (nz F' ∩ E0)) := by
        intro F hF F' hF' hne
        have hFdim := (Finset.mem_filter.mp (Finset.mem_coe.mp hF)).2.2
        have hF'dim := (Finset.mem_filter.mp (Finset.mem_coe.mp hF')).2.2
        rw [Finset.disjoint_left]
        intro p hp hp'
        induction p using Sym2.ind with | _ x y =>
        simp only [pairsOf, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
          Finset.mem_inter, nz, Finset.mem_univ, true_and] at hp hp'
        have h1 := rm15_two_subspace_eq_span_of_pair hFdim hp.1.1.1.1 hp.1.2.1.1
          hp.1.1.1.2 hp.1.2.1.2 hp.2
        have h2 := rm15_two_subspace_eq_span_of_pair hF'dim hp'.1.1.1.1 hp'.1.2.1.1
          hp'.1.1.1.2 hp'.1.2.1.2 hp.2
        exact hne (h1.symm.trans h2)
      have hcard_union : (pairsOf E0).card = ∑ F ∈ Q, (nz F ∩ E0).card.choose 2 := by
        rw [hp_eq, Finset.card_biUnion (fun F hF F' hF' hne ↦ hdisjP hF hF' hne)]
        refine Finset.sum_congr rfl fun F _ ↦ card_filter_not_isDiag_sym2 _
      rw [card_filter_not_isDiag_sym2] at hcard_union
      have hpart : Q = Q2 ∪ Q3' ∪ (Q1 ∪ Q.filter fun F ↦ (nz F ∩ E0).card = 0) := by
        ext F
        simp only [Finset.mem_union, Finset.mem_filter, Q1, Q2, Q3']
        constructor
        · intro hFQ
          have hle3 : (nz F ∩ E0).card ≤ 3 := by
            calc (nz F ∩ E0).card ≤ (nz F).card := Finset.card_le_card Finset.inter_subset_left
              _ = 3 := card_nonzero_of_finrank_two ((Finset.mem_filter.mp hFQ).2.2)
          interval_cases h : (nz F ∩ E0).card
          · exact Or.inr (Or.inr ⟨hFQ, rfl⟩)
          · exact Or.inr (Or.inl ⟨hFQ, rfl⟩)
          · exact Or.inl (Or.inl ⟨hFQ, rfl⟩)
          · exact Or.inl (Or.inr ⟨hFQ, rfl⟩)
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h
      have hd23 : Disjoint Q2 Q3' := Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega
      have hd23_10 : Disjoint (Q2 ∪ Q3') (Q1 ∪ Q.filter fun F ↦ (nz F ∩ E0).card = 0) :=
        Finset.disjoint_left.mpr fun F h23 h10 ↦ by
          simp only [Q1, Q2, Q3', Finset.mem_union, Finset.mem_filter] at h23 h10
          omega
      have h10zero : ∑ F ∈ Q1 ∪ Q.filter (fun F ↦ (nz F ∩ E0).card = 0),
          (nz F ∩ E0).card.choose 2 = 0 := by
        refine Finset.sum_eq_zero fun F hF ↦ ?_
        simp only [Q1, Finset.mem_union, Finset.mem_filter] at hF
        rcases hF with ⟨_, h1⟩ | ⟨_, h0c⟩
        · rw [h1]; decide
        · rw [h0c]; decide
      rw [hpart, Finset.sum_union hd23_10, h10zero, add_zero, Finset.sum_union hd23] at hcard_union
      have hs2 : ∑ F ∈ Q2, (nz F ∩ E0).card.choose 2 = Q2.card := by
        have hch : ∀ F ∈ Q2, (nz F ∩ E0).card.choose 2 = 1 := fun F hF ↦ by
          rw [(Finset.mem_filter.mp hF).2]; decide
        rw [Finset.sum_congr rfl hch, Finset.sum_const, smul_eq_mul, mul_one]
      have hs3 : ∑ F ∈ Q3', (nz F ∩ E0).card.choose 2 = 3 * Q3'.card := by
        have hch : ∀ F ∈ Q3', (nz F ∩ E0).card.choose 2 = 3 := fun F hF ↦ by
          rw [(Finset.mem_filter.mp hF).2]; decide
        rw [Finset.sum_congr rfl hch, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hs2, hs3] at hcard_union
      exact hcard_union.symm
    have hQ3_le : E0.card = 6 → Q3'.card ≤ 4 := by
      intro hE6
      have hsub : Q3' ⊆ Finset.univ.filter fun P : Submodule (ZMod 2) (Fin 5 → ZMod 2) ↦
          Module.finrank (ZMod 2) P = 2 ∧ nz P ⊆ E0 := by
        intro F hF
        rcases Finset.mem_filter.mp hF with ⟨hFQ, h3⟩
        have hdim := (Finset.mem_filter.mp hFQ).2.2
        have hle3 : (nz F).card = 3 := card_nonzero_of_finrank_two hdim
        have heq_inter : nz F ∩ E0 = nz F :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hnz_sub : nz F ⊆ E0 := by
          rw [← heq_inter]
          exact Finset.inter_subset_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdim, hnz_sub⟩
      exact (Finset.card_le_card hsub).trans
        (card_two_subspaces_subset_six_le_four h0_notin_E0 hE6 nz fun P x ↦ by simp [nz])
    have hch_bound : E0.card ≤ 6 → E0.card.choose 2 ≤ 15 := by
      intro h6
      interval_cases h : E0.card <;> decide
    have hQ3_le_small : E0.card ≤ 5 → Q3'.card ≤ 3 := by
      intro h5
      have hch5 : E0.card.choose 2 ≤ 10 := by
        interval_cases h : E0.card <;> decide
      omega
    by_cases hE6 : E0.card = 6
    · have h4 := hQ3_le hE6
      have h15 : E0.card.choose 2 = 15 := by rw [hE6]; decide
      omega
    · have h5 : E0.card ≤ 5 := by omega
      have h3 := hQ3_le_small h5
      have h10 : E0.card.choose 2 ≤ 10 := by
        interval_cases h : E0.card <;> decide
      omega
  · -- First-order symbol `S = {j₀}`: `1 + qBinom 2 4 1 = 1 + 15 = 16` votes are pairwise disjoint!
    have hScard1 : S.1.card = 1 := by rw [hSj, Finset.card_singleton]
    have hq41 : qBinom (2 : ℕ) (5 - S.1.card) (1 + 1 - S.1.card) = 15 := by
      rw [hScard1]
      decide
    rw [hq41]
    have hdisjB : ((Finset.univ : Finset (Option (rmPetalSubspaces 1 S.1))) :
        Set (Option (rmPetalSubspaces 1 S.1))).Pairwise
        fun b₁ b₂ ↦ Disjoint (boxRecoveryFamily 1 5 S b₁) (boxRecoveryFamily 1 5 S b₂) := by
      intro b₁ _ b₂ _ hne
      rcases b₁ with _ | F₁ <;> rcases b₂ with _ | F₂
      · exact False.elim (hne rfl)
      · rw [boxRecoveryFamily_none, boxRecoveryFamily_some]
        exact (disjoint_rmPetalFinset S.1 F₂.1).symm
      · rw [boxRecoveryFamily_some, boxRecoveryFamily_none]
        exact disjoint_rmPetalFinset S.1 F₁.1
      · have hFne : F₁ ≠ F₂ := fun h ↦ hne (congrArg some h)
        have hrem := (remark_one_reed_specialization (r := 1) (m := 5) (by omega) hScard1).2.2.1
        rw [boxRecoveryFamily_some, boxRecoveryFamily_some]
        refine hrem ?_ ?_ (fun heq ↦ hFne (Subtype.ext (rmPetalFinset_injOn 1 S.1 F₁.2 F₂.2 heq)))
        · exact Finset.mem_coe.mpr (mem_rmPetalFamily_iff.mpr ⟨F₁.1, F₁.2, rfl⟩)
        · exact Finset.mem_coe.mpr (mem_rmPetalFamily_iff.mpr ⟨F₂.1, F₂.2, rfl⟩)
    choose f hfR hfE using hhit_mem
    have hinj : ∀ b₁ ∈ corr, ∀ b₂ ∈ corr, ∀ h₁ h₂, f b₁ h₁ = f b₂ h₂ → b₁ = b₂ := by
      intro b₁ _ b₂ _ h₁ h₂ heq
      by_contra hne
      exact Finset.disjoint_left.mp (hdisjB (Finset.mem_coe.mpr (Finset.mem_univ b₁))
        (Finset.mem_coe.mpr (Finset.mem_univ b₂)) hne) (hfR b₁ h₁) (heq ▸ hfR b₂ h₂)
    have hle6 : corr.card ≤ 6 := calc
      corr.card = corr.attach.card := Finset.card_attach.symm
      _ ≤ E.card := Finset.card_le_card_of_injOn (fun b ↦ f b.1 b.2)
          (fun b _ ↦ hfE b.1 b.2)
          (fun b₁ _ b₂ _ heq ↦ Subtype.ext (hinj b₁.1 b₁.2 b₂.1 b₂.2 b₁.2 b₂.2 heq))
      _ ≤ 6 := hEcard
    have hcorr_eq : (Finset.univ.filter fun b : Option (rmPetalSubspaces 1 S.1) ↦
        ∑ i ∈ boxRecoveryFamily 1 5 S b, (y i - Matrix.vecMul a (rmGenMatrix 1 5) i) ≠ 0) =
        corr := rfl
    rw [hcorr_eq]
    omega

end Papers.arxiv_2508_08736
