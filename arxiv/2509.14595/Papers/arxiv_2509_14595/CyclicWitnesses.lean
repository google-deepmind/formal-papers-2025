module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keane Maverick Irawan (Keane Maverick),
   "Monochromatic 4-AP avoidance in 2-colorings of Z/pZ for primes p >= 5 and a computation of
   W_c(4,2)", arXiv:2509.14595 (v2), https://arxiv.org/abs/2509.14595. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Ramsey.CyclicProgression
public import Papers.arxiv_2509_14595.Preliminaries

/-!
# Cyclic 4-AP Bridge, Composite-Multiple Lifting, and Satisfiable Modulus Witnesses

This module connects `AvoidsNondegFourAP` on cyclic Boolean words to the cyclic progression-Ramsey
framework of `PaperLib.Combinatorics.Ramsey.CyclicProgression` and establishes satisfiability
witnesses across all `18` positive moduli `M ∈ {1, ..., 12} ∪ {14, 15, 18, 21, 22, 33}` together
with the lower bound `13 ≤ Nat.cyclicVanDerWaerden 2 4`, strictly inside
`namespace Papers.arxiv_2509_14595`:

1. **Bridge to `ZMod.IsCyclicArithProgRamsey`**: Characterizes `ZMod.IsNondegArithProg 4 a d` via
   `(fourAPSet a d).card = 4`, `ZMod.HasMonoNondegArithProg M (fun _ : Bool ↦ 4) c` via
   `¬ AvoidsNondegFourAP c`, and `ZMod.IsCyclicArithProgRamsey M (fun _ : Fin 2 ↦ 4)` via
   nonexistence of a Boolean word satisfying `AvoidsNondegFourAP`.
2. **Algebraic composite-multiple lifting and SAT witnesses**: Proves that any word
   `w : ZMod p → α` avoiding nonzero-step monochromatic `4`-APs lifts via `ZMod.castHom` to a
   word on `ZMod (k * p)` avoiding non-degenerate monochromatic `4`-APs for `1 ≤ k ≤ 3`
   (`avoidsNondegFourAP_comp_castHom`). Combined with base witnesses on `ZMod p` for
   `p ∈ {1, 3, 4, 5, 6, 7, 11}`, this proves satisfiability for `1 ≤ M ≤ 12` and
   `M ∈ {14, 15, 18, 21, 22, 33}`, including the explicit length-`22` and length-`33` witness
   words `witnessMod22` and `witnessMod33`, as well as `13 ≤ Nat.cyclicVanDerWaerden 2 4`.

## Main declarations

- `isNondegArithProg_four_iff_card_fourAPSet`,
  `hasMonoNondegArithProg_four_iff_not_avoidsNondegFourAP`,
  `isCyclicArithProgRamsey_four_two_iff`, `not_isCyclicArithProgRamsey_four_two_iff`:
  bridge between `AvoidsNondegFourAP` and `ZMod.IsCyclicArithProgRamsey`.
- `avoidsNondegFourAP_comp_castHom`, `witnessMod22`, `witnessMod22_def`, `witnessMod22_apply`,
  `avoidsNondegFourAP_witnessMod22`, `witnessMod33`, `witnessMod33_def`, `witnessMod33_apply`,
  `avoidsNondegFourAP_witnessMod33`, `exists_avoidsNondegFourAP_of_le_twelve`,
  `not_isCyclicArithProgRamsey_of_le_twelve`, `not_isCyclicArithProgRamsey_fourteen_two_four`,
  `not_isCyclicArithProgRamsey_fifteen_two_four`, `not_isCyclicArithProgRamsey_eighteen_two_four`,
  `not_isCyclicArithProgRamsey_twentyOne_two_four`,
  `not_isCyclicArithProgRamsey_twentyTwo_two_four`,
  `not_isCyclicArithProgRamsey_thirtyThree_two_four`,
  `thirteen_le_cyclicVanDerWaerden_two_four`: composite-multiple lifting, explicit composite
  witnesses, and `1 ≤ M ≤ 12` existence.

## Source correspondence

- `\label{sec:wc42}`: `isCyclicArithProgRamsey_four_two_iff`,
  `not_isCyclicArithProgRamsey_four_two_iff`, `thirteen_le_cyclicVanDerWaerden_two_four`.
- `\label{thm:wc42}`: `avoidsNondegFourAP_witnessMod33`,
  `not_isCyclicArithProgRamsey_thirtyThree_two_four`.
- `\label{sec:wc42-sweep}`: `avoidsNondegFourAP_comp_castHom`, `witnessMod22`,
  `avoidsNondegFourAP_witnessMod22`, `witnessMod33`, `avoidsNondegFourAP_witnessMod33`, and the
  satisfiable modulus lemmas for `1 ≤ M ≤ 12` and `M ∈ {14, 15, 18, 21, 22, 33}`.

## Formalization Notes

None. Note that `Nat.cyclicVanDerWaerden r k` follows the argument order `(r, k)` (`r` colors,
progression length `k`), so the source paper's `W_c(4, 2)` corresponds to
`Nat.cyclicVanDerWaerden 2 4`.
-/

public section

namespace Papers.arxiv_2509_14595

open scoped Papers.arxiv_2509_14595

/-! ### 1. Bridge between `AvoidsNondegFourAP` and `ZMod.IsCyclicArithProgRamsey` -/

section Bridge

/-- A `4`-term progression `(a + u • d)_{u : Fin 4}` in `ZMod M` satisfies
`ZMod.IsNondegArithProg 4 a d` if and only if its residue window `fourAPSet a d` has cardinality
`4`. -/
theorem isNondegArithProg_four_iff_card_fourAPSet {M : ℕ} {a d : ZMod M} :
    ZMod.IsNondegArithProg 4 a d ↔ (fourAPSet a d).card = 4 := by
  rw [ZMod.isNondegArithProg_iff, card_fourAPSet_eq_four_iff, fourAPTuple_def]

/-- For any modulus `M` and Boolean coloring `c : ZMod M → Bool`, `c` admits a monochromatic
non-degenerate `4`-term arithmetic progression (`ZMod.HasMonoNondegArithProg`) if and only if
`¬ AvoidsNondegFourAP c`. -/
theorem hasMonoNondegArithProg_four_iff_not_avoidsNondegFourAP {M : ℕ} {c : ZMod M → Bool} :
    ZMod.HasMonoNondegArithProg M (fun _ : Bool ↦ 4) c ↔ ¬ AvoidsNondegFourAP c := by
  rw [ZMod.hasMonoNondegArithProg_iff, avoidsNondegFourAP_iff]
  push Not
  constructor
  · rintro ⟨b, a, d, hnd, hc⟩
    refine ⟨a, d, isNondegArithProg_four_iff_card_fourAPSet.mp hnd, ?_⟩
    rw [zmodIsMonoFourAP_iff_forall_fin4]
    have hc0 : c a = b := by simpa using hc 0
    intro u
    simpa [fourAPTuple_apply, hc0] using hc u
  · rintro ⟨a, d, hcard, hmono⟩
    refine ⟨c a, a, d, isNondegArithProg_four_iff_card_fourAPSet.mpr hcard, ?_⟩
    have hall := zmodIsMonoFourAP_iff_forall_fin4.mp hmono
    intro u
    simpa [fourAPTuple_apply] using hall u

/-- A residue cycle `ZMod M` has the `2`-color `4`-term cyclic arithmetic progression Ramsey
property (`ZMod.IsCyclicArithProgRamsey M (fun _ : Fin 2 ↦ 4)`) if and only if no `2`-coloring
`w : ZMod M → Bool` satisfies `AvoidsNondegFourAP w`. -/
theorem isCyclicArithProgRamsey_four_two_iff {M : ℕ} :
    ZMod.IsCyclicArithProgRamsey M (fun _ : Fin 2 ↦ 4) ↔
      ¬ ∃ w : ZMod M → Bool, AvoidsNondegFourAP w := by
  let e : Bool ≃ Fin 2 :=
    { toFun := fun b ↦ if b then 1 else 0
      invFun := fun i ↦ decide (i = 1)
      left_inv := by decide
      right_inv := by decide }
  rw [← ZMod.isCyclicArithProgRamsey_comp_equiv e, ZMod.isCyclicArithProgRamsey_iff]
  change (∀ w : ZMod M → Bool, ZMod.HasMonoNondegArithProg M (fun _ : Bool ↦ 4) w) ↔ _
  simp only [hasMonoNondegArithProg_four_iff_not_avoidsNondegFourAP, not_exists]

/-- Negated bridge between `ZMod.IsCyclicArithProgRamsey M (fun _ : Fin 2 ↦ 4)` and existence of a
Boolean witness `w : ZMod M → Bool` avoiding monochromatic non-degenerate `4`-APs. -/
theorem not_isCyclicArithProgRamsey_four_two_iff {M : ℕ} :
    ¬ ZMod.IsCyclicArithProgRamsey M (fun _ : Fin 2 ↦ 4) ↔
      ∃ w : ZMod M → Bool, AvoidsNondegFourAP w := by
  rw [isCyclicArithProgRamsey_four_two_iff, not_not]

end Bridge

/-! ### 2. Algebraic composite-multiple lifting and SAT witnesses -/

section CompositeLifting

/-- Algebraic composite-multiple lifting for `4`-AP avoidance: if `1 ≤ k ≤ 3` and `w : ZMod p → α`
avoids monochromatic `4`-APs for every nonzero step in `ZMod p`, then the lifted `p`-periodic word
`w ∘ ZMod.castHom (dvd_mul_left p k) (ZMod p)` on `ZMod (k * p)` avoids all monochromatic
non-degenerate `4`-APs. -/
theorem avoidsNondegFourAP_comp_castHom {p k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {α : Type*}
    {w : ZMod p → α} (hw : AvoidsNonzeroFourAP w) :
    AvoidsNondegFourAP (w ∘ ZMod.castHom (dvd_mul_left p k) (ZMod p)) := by
  let φ := ZMod.castHom (dvd_mul_left p k) (ZMod p)
  rw [avoidsNondegFourAP_iff]
  intro i d hcard hmono
  have hmono_p : ZModIsMonoFourAP w (φ i) (φ d) := by
    rw [zmodIsMonoFourAP_iff] at hmono ⊢
    simpa only [Function.comp_apply, map_add, map_nsmul] using hmono
  have hφd : φ d ≠ 0 := by
    intro hzero
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective d
    have hm0 : (m : ZMod p) = 0 := by simpa [φ] using hzero
    obtain ⟨q, rfl⟩ := (CharP.intCast_eq_zero_iff (ZMod p) p m).mp hm0
    have hk_zero : k • (((p : ℤ) * q : ℤ) : ZMod (k * p)) = 0 := by
      have hcast : k • (((p : ℤ) * q : ℤ) : ZMod (k * p)) =
          ((((k * p : ℕ) : ℤ) * q : ℤ) : ZMod (k * p)) := by
        push_cast; rw [nsmul_eq_mul]; ring
      rw [hcast, CharP.intCast_eq_zero_iff (ZMod (k * p)) (k * p)]
      exact dvd_mul_right _ q
    have hnd := isNondegArithProg_four_iff_card_fourAPSet.mpr hcard
    exact (ZMod.isNondegArithProg_iff_nsmul_ne_zero i _).mp hnd k (by omega) (by omega) hk_zero
  exact (avoidsNonzeroFourAP_iff.mp hw) (φ i) (φ d) hφd hmono_p

private lemma list_getD_append_left {α : Type*} :
    ∀ (l₁ l₂ : List α) (i : ℕ) (d : α), i < l₁.length → (l₁ ++ l₂).getD i d = l₁.getD i d
  | [], _, i, _, hi => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: tl, l₂, i + 1, d, hi =>
    list_getD_append_left tl l₂ i d (Nat.lt_of_succ_lt_succ hi)

private lemma list_getD_append_right {α : Type*} :
    ∀ (l₁ l₂ : List α) (i : ℕ) (d : α), l₁.length ≤ i →
      (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d
  | [], l₂, i, d, _ => by simp
  | _ :: _, _, 0, _, hi => absurd hi (Nat.not_le_of_gt (Nat.succ_pos _))
  | _ :: tl, l₂, i + 1, d, hi => by
    simpa [Nat.succ_sub_succ_eq_sub] using
      list_getD_append_right tl l₂ i d (Nat.le_of_succ_le_succ hi)

private lemma wordOfList_append_two_eq_comp_castHom {p : ℕ} [NeZero p] (l : List Bool)
    (hl : l.length = p) :
    (wordOfList (l ++ l) : ZMod (2 * p) → Bool) =
      wordOfList l ∘ ZMod.castHom (dvd_mul_left p 2) (ZMod p) := by
  ext x
  have hx_lt : x.val < 2 * p := x.val_lt
  have hcast_val : (ZMod.castHom (dvd_mul_left p 2) (ZMod p) x).val = x.val % p := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
  rw [wordOfList_apply, Function.comp_apply, wordOfList_apply, hcast_val]
  by_cases hlt : x.val < p
  · rw [list_getD_append_left l l x.val false (hl ▸ hlt), Nat.mod_eq_of_lt hlt]
  · have hge : p ≤ x.val := by omega
    rw [list_getD_append_right l l x.val false (hl ▸ hge), hl,
      Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

private lemma wordOfList_append_three_eq_comp_castHom {p : ℕ} [NeZero p] (l : List Bool)
    (hl : l.length = p) :
    (wordOfList (l ++ l ++ l) : ZMod (3 * p) → Bool) =
      wordOfList l ∘ ZMod.castHom (dvd_mul_left p 3) (ZMod p) := by
  ext x
  have hx_lt : x.val < 3 * p := x.val_lt
  have hcast_val : (ZMod.castHom (dvd_mul_left p 3) (ZMod p) x).val = x.val % p := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
  have hlen2 : (l ++ l).length = 2 * p := by simp [hl]; omega
  rw [wordOfList_apply, Function.comp_apply, wordOfList_apply, hcast_val]
  by_cases hlt2 : x.val < 2 * p
  · rw [list_getD_append_left (l ++ l) l x.val false (hlen2 ▸ hlt2)]
    by_cases hlt1 : x.val < p
    · rw [list_getD_append_left l l x.val false (hl ▸ hlt1), Nat.mod_eq_of_lt hlt1]
    · have hge1 : p ≤ x.val := by omega
      rw [list_getD_append_right l l x.val false (hl ▸ hge1), hl,
        Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
  · have hge2 : 2 * p ≤ x.val := by omega
    have hmod : x.val % p = x.val - 2 * p := by
      have h1 : x.val % p = (x.val - p) % p := Nat.mod_eq_sub_mod (by omega)
      have h2 : (x.val - p) % p = (x.val - 2 * p) % p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.sub_sub, ← Nat.two_mul]
      rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
    rw [list_getD_append_right (l ++ l) l x.val false (hlen2 ▸ hge2), hlen2, hmod]

private lemma avoidsNonzeroFourAP_one : AvoidsNonzeroFourAP (fun _ : ZMod 1 ↦ false) := by
  rw [avoidsNonzeroFourAP_iff]
  intro _ d hd
  exact False.elim (hd (Subsingleton.elim d 0))

private lemma avoidsNonzeroFourAP_sweepThree :
    AvoidsNonzeroFourAP (wordOfList [false, false, true] : ZMod 3 → Bool) := by decide

private lemma avoidsNonzeroFourAP_sweepFour :
    AvoidsNonzeroFourAP (wordOfList [false, false, true, true] : ZMod 4 → Bool) := by decide

private lemma avoidsNonzeroFourAP_sweepSix :
    AvoidsNonzeroFourAP
      (wordOfList [false, false, false, true, true, true] : ZMod 6 → Bool) := by decide

private lemma avoidsNonzeroFourAP_sweepSeven :
    AvoidsNonzeroFourAP
      (wordOfList [false, false, false, true, false, true, true] : ZMod 7 → Bool) := by decide

private lemma avoidsNonzeroFourAP_sweepElevenA :
    AvoidsNonzeroFourAP
      (wordOfList [true, true, true, false, true, true, false, true, false, false, false] :
        ZMod 11 → Bool) := by decide

private lemma avoidsNonzeroFourAP_sweepElevenB :
    AvoidsNonzeroFourAP
      (wordOfList [false, false, false, true, false, true, true, false, true, true, true] :
        ZMod 11 → Bool) := by decide

/-- Explicit `2`-coloring of `ZMod 22` encoding the length-`22` witness word
`RRRBRRBRBBBRRRBRRBRBBB` (`RRRBRRBRBBB` repeated twice). -/
@[expose] def witnessMod22 : ZMod 22 → Bool :=
  wordOfList [true, true, true, false, true, true, false, true, false, false, false,
    true, true, true, false, true, true, false, true, false, false, false]

/-- Definitional equality for `witnessMod22`. -/
theorem witnessMod22_def :
    witnessMod22 =
      wordOfList [true, true, true, false, true, true, false, true, false, false, false,
        true, true, true, false, true, true, false, true, false, false, false] := rfl

@[simp, grind =] theorem witnessMod22_apply (i : ZMod 22) :
    witnessMod22 i =
      ([true, true, true, false, true, true, false, true, false, false, false,
        true, true, true, false, true, true, false, true, false, false, false] : List Bool).getD
        i.val false := rfl

/-- The explicit length-`22` witness word `witnessMod22` (`RRRBRRBRBBBRRRBRRBRBBB`) avoids all
monochromatic non-degenerate `4`-APs in `ZMod 22`. -/
theorem avoidsNondegFourAP_witnessMod22 : AvoidsNondegFourAP witnessMod22 := by
  let l₁₁ : List Bool := [true, true, true, false, true, true, false, true, false, false, false]
  have heq : witnessMod22 = (wordOfList (l₁₁ ++ l₁₁) : ZMod (2 * 11) → Bool) := rfl
  rw [heq, wordOfList_append_two_eq_comp_castHom l₁₁ rfl]
  exact avoidsNondegFourAP_comp_castHom (by omega) (by omega) avoidsNonzeroFourAP_sweepElevenA

/-- Explicit `2`-coloring of `ZMod 33` encoding the length-`33` witness word
`BBBRBRRBRRRBBBRBRRBRRRBBBRBRRBRRR` (`BBBRBRRBRRR` repeated three times). -/
@[expose] def witnessMod33 : ZMod 33 → Bool :=
  wordOfList [false, false, false, true, false, true, true, false, true, true, true,
    false, false, false, true, false, true, true, false, true, true, true,
    false, false, false, true, false, true, true, false, true, true, true]

/-- Definitional equality for `witnessMod33`. -/
theorem witnessMod33_def :
    witnessMod33 =
      wordOfList [false, false, false, true, false, true, true, false, true, true, true,
        false, false, false, true, false, true, true, false, true, true, true,
        false, false, false, true, false, true, true, false, true, true, true] := rfl

@[simp, grind =] theorem witnessMod33_apply (i : ZMod 33) :
    witnessMod33 i =
      ([false, false, false, true, false, true, true, false, true, true, true,
        false, false, false, true, false, true, true, false, true, true, true,
        false, false, false, true, false, true, true, false, true, true, true] : List Bool).getD
        i.val false := rfl

/-- The explicit length-`33` witness word `witnessMod33` (`BBBRBRRBRRRBBBRBRRBRRRBBBRBRRBRRR`)
avoids all monochromatic non-degenerate `4`-APs in `ZMod 33`. -/
theorem avoidsNondegFourAP_witnessMod33 : AvoidsNondegFourAP witnessMod33 := by
  let l₁₁ : List Bool := [false, false, false, true, false, true, true, false, true, true, true]
  have heq : witnessMod33 = (wordOfList (l₁₁ ++ l₁₁ ++ l₁₁) : ZMod (3 * 11) → Bool) := rfl
  rw [heq, wordOfList_append_three_eq_comp_castHom l₁₁ rfl]
  exact avoidsNondegFourAP_comp_castHom (by omega) (by omega) avoidsNonzeroFourAP_sweepElevenB

/-- Every positive modulus `1 ≤ M ≤ 12` admits a `2`-coloring `w : ZMod M → Bool` avoiding all
monochromatic non-degenerate `4`-APs. -/
theorem exists_avoidsNondegFourAP_of_le_twelve {M : ℕ} (hM1 : 1 ≤ M) (hM12 : M ≤ 12) :
    ∃ w : ZMod M → Bool, AvoidsNondegFourAP w := by
  rcases (by omega : M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨
      M = 7 ∨ M = 8 ∨ M = 9 ∨ M = 10 ∨ M = 11 ∨ M = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, avoidsNonzeroFourAP_one.avoidsNondegFourAP⟩
  · exact ⟨_, avoidsNondegFourAP_comp_castHom (k := 2) (by omega) (by omega)
      avoidsNonzeroFourAP_one⟩
  · exact ⟨_, avoidsNonzeroFourAP_sweepThree.avoidsNondegFourAP⟩
  · exact ⟨_, avoidsNonzeroFourAP_sweepFour.avoidsNondegFourAP⟩
  · exact ⟨_, avoidsNonzeroFourAP_wordOfList_five.avoidsNondegFourAP⟩
  · exact ⟨_, avoidsNonzeroFourAP_sweepSix.avoidsNondegFourAP⟩
  · exact ⟨_, avoidsNonzeroFourAP_sweepSeven.avoidsNondegFourAP⟩
  · exact ⟨_, avoidsNondegFourAP_comp_castHom (k := 2) (by omega) (by omega)
      avoidsNonzeroFourAP_sweepFour⟩
  · exact ⟨_, avoidsNondegFourAP_comp_castHom (k := 3) (by omega) (by omega)
      avoidsNonzeroFourAP_sweepThree⟩
  · exact ⟨_, avoidsNondegFourAP_comp_castHom (k := 2) (by omega) (by omega)
      avoidsNonzeroFourAP_wordOfList_five⟩
  · exact ⟨_, avoidsNonzeroFourAP_sweepElevenB.avoidsNondegFourAP⟩
  · exact ⟨_, avoidsNondegFourAP_comp_castHom (k := 2) (by omega) (by omega)
      avoidsNonzeroFourAP_sweepSix⟩

/-- No positive modulus `1 ≤ M ≤ 12` has the `2`-color `4`-term cyclic arithmetic progression
Ramsey property. -/
theorem not_isCyclicArithProgRamsey_of_le_twelve {M : ℕ} (hM1 : 1 ≤ M) (hM12 : M ≤ 12) :
    ¬ ZMod.IsCyclicArithProgRamsey M (fun _ : Fin 2 ↦ 4) :=
  not_isCyclicArithProgRamsey_four_two_iff.mpr (exists_avoidsNondegFourAP_of_le_twelve hM1 hM12)

/-- `ZMod 14` is not cyclic progression-Ramsey for `2` colors and `4`-term progressions
(`14 = 2 * 7`). -/
theorem not_isCyclicArithProgRamsey_fourteen_two_four :
    ¬ ZMod.IsCyclicArithProgRamsey 14 (fun _ : Fin 2 ↦ 4) :=
  not_isCyclicArithProgRamsey_four_two_iff.mpr
    ⟨_, avoidsNondegFourAP_comp_castHom (k := 2) (p := 7) (by omega) (by omega)
      avoidsNonzeroFourAP_sweepSeven⟩

/-- `ZMod 15` is not cyclic progression-Ramsey for `2` colors and `4`-term progressions
(`15 = 3 * 5`). -/
theorem not_isCyclicArithProgRamsey_fifteen_two_four :
    ¬ ZMod.IsCyclicArithProgRamsey 15 (fun _ : Fin 2 ↦ 4) :=
  not_isCyclicArithProgRamsey_four_two_iff.mpr
    ⟨_, avoidsNondegFourAP_comp_castHom (k := 3) (p := 5) (by omega) (by omega)
      avoidsNonzeroFourAP_wordOfList_five⟩

/-- `ZMod 18` is not cyclic progression-Ramsey for `2` colors and `4`-term progressions
(`18 = 3 * 6`). -/
theorem not_isCyclicArithProgRamsey_eighteen_two_four :
    ¬ ZMod.IsCyclicArithProgRamsey 18 (fun _ : Fin 2 ↦ 4) :=
  not_isCyclicArithProgRamsey_four_two_iff.mpr
    ⟨_, avoidsNondegFourAP_comp_castHom (k := 3) (p := 6) (by omega) (by omega)
      avoidsNonzeroFourAP_sweepSix⟩

/-- `ZMod 21` is not cyclic progression-Ramsey for `2` colors and `4`-term progressions
(`21 = 3 * 7`). -/
theorem not_isCyclicArithProgRamsey_twentyOne_two_four :
    ¬ ZMod.IsCyclicArithProgRamsey 21 (fun _ : Fin 2 ↦ 4) :=
  not_isCyclicArithProgRamsey_four_two_iff.mpr
    ⟨_, avoidsNondegFourAP_comp_castHom (k := 3) (p := 7) (by omega) (by omega)
      avoidsNonzeroFourAP_sweepSeven⟩

/-- `ZMod 22` is not cyclic progression-Ramsey for `2` colors and `4`-term progressions, witnessed
by `witnessMod22`. -/
theorem not_isCyclicArithProgRamsey_twentyTwo_two_four :
    ¬ ZMod.IsCyclicArithProgRamsey 22 (fun _ : Fin 2 ↦ 4) :=
  not_isCyclicArithProgRamsey_four_two_iff.mpr ⟨witnessMod22, avoidsNondegFourAP_witnessMod22⟩

/-- `ZMod 33` is not cyclic progression-Ramsey for `2` colors and `4`-term progressions, witnessed
by `witnessMod33`. -/
theorem not_isCyclicArithProgRamsey_thirtyThree_two_four :
    ¬ ZMod.IsCyclicArithProgRamsey 33 (fun _ : Fin 2 ↦ 4) :=
  not_isCyclicArithProgRamsey_four_two_iff.mpr ⟨witnessMod33, avoidsNondegFourAP_witnessMod33⟩

/-- Lower bound `13 ≤ Nat.cyclicVanDerWaerden 2 4` from satisfiability at `M = 12`. -/
theorem thirteen_le_cyclicVanDerWaerden_two_four : 13 ≤ Nat.cyclicVanDerWaerden 2 4 := by
  have hgt : 12 < Nat.cyclicVanDerWaerden 2 4 :=
    (Nat.lt_cyclicVanDerWaerden_iff_of_two_le (by omega) (by omega)).mpr
      ⟨12, le_rfl, not_isCyclicArithProgRamsey_of_le_twelve (by omega) le_rfl⟩
  omega

end CompositeLifting

end Papers.arxiv_2509_14595
