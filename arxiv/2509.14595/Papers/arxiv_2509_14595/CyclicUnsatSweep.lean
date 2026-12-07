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
# Symmetry-Reduced Unit-Propagation UNSAT Sweep (`13 ≤ M ≤ 27`)

This module formalizes the first half of the symmetry-reduced unit-propagation UNSAT sweep for
`2`-color `4`-term cyclic arithmetic progression avoidance on
`ZMod M`, covering all UNSAT moduli `M ∈ {13, 16, 17, 19, 20, 23, 24, 25, 26, 27}` strictly
inside `namespace Papers.arxiv_2509_14595`.

Using dihedral boundary normalization (`w 0 = false`, `w (-1) = true`), every candidate coloring
`w : ZMod M → Bool` avoiding monochromatic non-degenerate `4`-APs is refuted by a finite
case-split and `4`-AP unit-propagation tree (`b0`..`r3`, `cq`).

## Main declarations

- `isCyclicArithProgRamsey_thirteen_two_four`, `isCyclicArithProgRamsey_seventeen_two_four`,
  `isCyclicArithProgRamsey_nineteen_two_four`, `isCyclicArithProgRamsey_twentyThree_two_four`:
  cyclic progression-Ramsey UNSAT results for prime moduli `p ∈ {13, 17, 19, 23}`.
- `isCyclicArithProgRamsey_sixteen_two_four`, `isCyclicArithProgRamsey_twenty_two_four`,
  `isCyclicArithProgRamsey_twentyFour_two_four`, `isCyclicArithProgRamsey_twentyFive_two_four`,
  `isCyclicArithProgRamsey_twentySix_two_four`, `isCyclicArithProgRamsey_twentySeven_two_four`:
  cyclic progression-Ramsey UNSAT results for composite moduli
  `M ∈ {16, 20, 24, 25, 26, 27}`.

## Source correspondence

- `\label{sec:wc42-sweep}`: UNSAT sweep for `M ∈ {13, 16, 17, 19, 20, 23, 24, 25, 26, 27}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_14595

open scoped Papers.arxiv_2509_14595

/-! ### 1. Unit-propagation lemmas and dihedral boundary normalization -/

section UnsatSweepLower

private def natAt {M : ℕ} (w : ZMod M → Bool) (n : ℕ) : Bool := w (n : ZMod M)

private def validQuad (M x₀ d x₁ x₂ x₃ : ℕ) : Bool :=
  (d % M != 0) && ((2 * d) % M != 0) && ((3 * d) % M != 0) &&
    ((x₀ + d) % M == x₁ % M) && ((x₀ + 2 * d) % M == x₂ % M) &&
    ((x₀ + 3 * d) % M == x₃ % M)

private lemma natCast_ne_zero_of_mod_ne_zero {M u : ℕ} (h : u % M ≠ 0) :
    (u : ZMod M) ≠ 0 := by
  intro h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast, ZMod.val_zero] at hval
  exact h hval

private lemma natCast_eq_of_mod_eq {M u v : ℕ} (h : u % M = v % M) :
    (u : ZMod M) = (v : ZMod M) := by
  rw [← ZMod.natCast_mod u M, ← ZMod.natCast_mod v M, h]

private lemma cq {M : ℕ} {w : ZMod M → Bool} (hw : AvoidsNondegFourAP w)
    {b : Bool} {x₀ x₁ x₂ x₃ : ℕ} (d : ℕ)
    (h0 : natAt w x₀ = b) (h1 : natAt w x₁ = b) (h2 : natAt w x₂ = b) (h3 : natAt w x₃ = b)
    (hok : validQuad M x₀ d x₁ x₂ x₃ = true := by rfl) : False := by
  simp only [validQuad, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hd1, hd2⟩, hd3⟩, he1⟩, he2⟩, he3⟩
  have hnd : ZMod.IsNondegArithProg 4 (x₀ : ZMod M) (d : ZMod M) := by
    rw [ZMod.isNondegArithProg_iff_nsmul_ne_zero]
    intro u hu hlt
    rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl
    · simpa using natCast_ne_zero_of_mod_ne_zero hd1
    · have h2 : 2 • (d : ZMod M) = ((2 * d : ℕ) : ZMod M) := by
        rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [h2]; exact natCast_ne_zero_of_mod_ne_zero hd2
    · have h3' : 3 • (d : ZMod M) = ((3 * d : ℕ) : ZMod M) := by
        rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [h3']; exact natCast_ne_zero_of_mod_ne_zero hd3
  have hcard : (fourAPSet (x₀ : ZMod M) (d : ZMod M)).card = 4 := by
    rw [card_fourAPSet_eq_four_iff, fourAPTuple_def]
    exact ZMod.isNondegArithProg_iff.mp hnd
  have hx1 : (x₀ : ZMod M) + (d : ZMod M) = (x₁ : ZMod M) := by
    simpa [Nat.cast_add] using natCast_eq_of_mod_eq he1
  have hx2 : (x₀ : ZMod M) + 2 • (d : ZMod M) = (x₂ : ZMod M) := by
    simpa [Nat.cast_add, Nat.cast_mul, nsmul_eq_mul] using natCast_eq_of_mod_eq he2
  have hx3 : (x₀ : ZMod M) + 3 • (d : ZMod M) = (x₃ : ZMod M) := by
    simpa [Nat.cast_add, Nat.cast_mul, nsmul_eq_mul] using natCast_eq_of_mod_eq he3
  have hmono : ZModIsMonoFourAP w (x₀ : ZMod M) (d : ZMod M) := by
    rw [zmodIsMonoFourAP_iff, hx1, hx2, hx3]
    exact ⟨h0.trans h1.symm, h0.trans h2.symm, h0.trans h3.symm⟩
  exact (avoidsNondegFourAP_iff.mp hw) (x₀ : ZMod M) (d : ZMod M) hcard hmono

private lemma b0 {M : ℕ} {w : ZMod M → Bool} (h : AvoidsNondegFourAP w)
    {x₁ x₂ x₃ : ℕ} (d x₀ : ℕ) (h1 : natAt w x₁ = false) (h2 : natAt w x₂ = false)
    (h3 : natAt w x₃ = false) (hok : validQuad M x₀ d x₁ x₂ x₃ = true := by rfl) :
    natAt w x₀ = true := by
  cases h0 : natAt w x₀ <;> first | rfl | exact False.elim (cq h d h0 h1 h2 h3 hok)

private lemma r0 {M : ℕ} {w : ZMod M → Bool} (h : AvoidsNondegFourAP w)
    {x₁ x₂ x₃ : ℕ} (d x₀ : ℕ) (h1 : natAt w x₁ = true) (h2 : natAt w x₂ = true)
    (h3 : natAt w x₃ = true) (hok : validQuad M x₀ d x₁ x₂ x₃ = true := by rfl) :
    natAt w x₀ = false := by
  cases h0 : natAt w x₀ <;> first | rfl | exact False.elim (cq h d h0 h1 h2 h3 hok)

private lemma b1 {M : ℕ} {w : ZMod M → Bool} (h : AvoidsNondegFourAP w)
    {x₀ x₂ x₃ : ℕ} (d x₁ : ℕ) (h0 : natAt w x₀ = false) (h2 : natAt w x₂ = false)
    (h3 : natAt w x₃ = false) (hok : validQuad M x₀ d x₁ x₂ x₃ = true := by rfl) :
    natAt w x₁ = true := by
  cases h1 : natAt w x₁ <;> first | rfl | exact False.elim (cq h d h0 h1 h2 h3 hok)

private lemma r1 {M : ℕ} {w : ZMod M → Bool} (h : AvoidsNondegFourAP w)
    {x₀ x₂ x₃ : ℕ} (d x₁ : ℕ) (h0 : natAt w x₀ = true) (h2 : natAt w x₂ = true)
    (h3 : natAt w x₃ = true) (hok : validQuad M x₀ d x₁ x₂ x₃ = true := by rfl) :
    natAt w x₁ = false := by
  cases h1 : natAt w x₁ <;> first | rfl | exact False.elim (cq h d h0 h1 h2 h3 hok)

private lemma b2 {M : ℕ} {w : ZMod M → Bool} (h : AvoidsNondegFourAP w)
    {x₀ x₁ x₃ : ℕ} (d x₂ : ℕ) (h0 : natAt w x₀ = false) (h1 : natAt w x₁ = false)
    (h3 : natAt w x₃ = false) (hok : validQuad M x₀ d x₁ x₂ x₃ = true := by rfl) :
    natAt w x₂ = true := by
  cases h2 : natAt w x₂ <;> first | rfl | exact False.elim (cq h d h0 h1 h2 h3 hok)

private lemma r2 {M : ℕ} {w : ZMod M → Bool} (h : AvoidsNondegFourAP w)
    {x₀ x₁ x₃ : ℕ} (d x₂ : ℕ) (h0 : natAt w x₀ = true) (h1 : natAt w x₁ = true)
    (h3 : natAt w x₃ = true) (hok : validQuad M x₀ d x₁ x₂ x₃ = true := by rfl) :
    natAt w x₂ = false := by
  cases h2 : natAt w x₂ <;> first | rfl | exact False.elim (cq h d h0 h1 h2 h3 hok)

private lemma b3 {M : ℕ} {w : ZMod M → Bool} (h : AvoidsNondegFourAP w)
    {x₀ x₁ x₂ : ℕ} (d x₃ : ℕ) (h0 : natAt w x₀ = false) (h1 : natAt w x₁ = false)
    (h2 : natAt w x₂ = false) (hok : validQuad M x₀ d x₁ x₂ x₃ = true := by rfl) :
    natAt w x₃ = true := by
  cases h3 : natAt w x₃ <;> first | rfl | exact False.elim (cq h d h0 h1 h2 h3 hok)

private lemma r3 {M : ℕ} {w : ZMod M → Bool} (h : AvoidsNondegFourAP w)
    {x₀ x₁ x₂ : ℕ} (d x₃ : ℕ) (h0 : natAt w x₀ = true) (h1 : natAt w x₁ = true)
    (h2 : natAt w x₂ = true) (hok : validQuad M x₀ d x₁ x₂ x₃ = true := by rfl) :
    natAt w x₃ = false := by
  cases h3 : natAt w x₃ <;> first | rfl | exact False.elim (cq h d h0 h1 h2 h3 hok)

private lemma isCyclicArithProgRamsey_of_boundary {M : ℕ} (hM : 4 ≤ M)
    (hnorm : ∀ {w : ZMod M → Bool}, AvoidsNondegFourAP w →
      natAt w 0 = false → natAt w (M - 1) = true → False) :
    ZMod.IsCyclicArithProgRamsey M (fun _ : Fin 2 ↦ 4) := by
  have : NeZero M := ⟨by omega⟩
  let e : Bool ≃ Fin 2 :=
    { toFun := fun b ↦ if b then 1 else 0
      invFun := fun i ↦ decide (i = 1)
      left_inv := by decide
      right_inv := by decide }
  rw [← ZMod.isCyclicArithProgRamsey_comp_equiv e, ZMod.isCyclicArithProgRamsey_iff]
  intro w
  by_contra hnot
  have hw : AvoidsNondegFourAP w := by
    rw [avoidsNondegFourAP_iff]
    intro a d hcard hmono
    apply hnot
    rw [ZMod.hasMonoNondegArithProg_iff]
    refine ⟨w a, a, d, ?_, ?_⟩
    · dsimp only [Function.comp_apply]
      rw [ZMod.isNondegArithProg_iff]
      rw [card_fourAPSet_eq_four_iff, fourAPTuple_def] at hcard
      exact hcard
    · intro u
      have hall := zmodIsMonoFourAP_iff_forall_fin4.mp hmono u
      simpa [fourAPTuple_apply] using hall
  have hnonconst : ∃ i j : ZMod M, w i ≠ w j := by
    by_contra hconst
    push Not at hconst
    have hnd : ZMod.IsNondegArithProg 4 (0 : ZMod M) (1 : ZMod M) := by
      rw [ZMod.isNondegArithProg_iff_nsmul_ne_zero]
      intro u hu hlt h0
      have hval := congrArg ZMod.val h0
      rw [nsmul_one, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
      omega
    have hcard : (fourAPSet (0 : ZMod M) 1).card = 4 := by
      rw [card_fourAPSet_eq_four_iff, fourAPTuple_def]
      exact ZMod.isNondegArithProg_iff.mp hnd
    exact (avoidsNondegFourAP_iff.mp hw) 0 1 hcard ⟨hconst 0 _, hconst 0 _, hconst 0 _⟩
  obtain ⟨g, hg0, hgm1⟩ := exists_smul_zero_eq_false_and_neg_one_eq_true hnonconst
  have hw' : AvoidsNondegFourAP (g • w) := (avoidsNondegFourAP_prod_smul_iff g w).mpr hw
  have h0' : natAt (g • w) 0 = false := by simpa [natAt] using hg0
  have hm1' : natAt (g • w) (M - 1) = true := by
    simpa [natAt, natCast_sub_eq_neg (by omega : 1 ≤ M)] using hgm1
  exact hnorm hw' h0' hm1'

/-! ### 2. UNSAT theorems for `M ∈ {13, 16, 17, 19, 20, 23, 24, 25, 26, 27}` -/

/-- `ZMod 13` (prime modulus `M = 13`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_thirteen_two_four :
    ZMod.IsCyclicArithProgRamsey 13 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h12 ↦ by
    cases h11 : natAt w 11
    · cases h2 : natAt w 2
      · have h9 := b0 h 2 9 h11 h0 h2; have h4 := b3 h 2 4 h11 h0 h2
        exact cq h 3 (b3 h 1 3 h0 (r3 h 5 1 h12 h4 h9) h2) (b3 h 4 6 (r0 h 5 7 h12 h4 h9) h11 h2)
          h9 h12
      · cases h7 : natAt w 7
        · have h9 := b1 h 2 9 h7 h11 h0; have h6 := r0 h 3 6 h9 h12 h2
          exact cq h 5 h12 (b0 h 1 4 (r3 h 3 5 h9 h12 h2) h6 h7) h9 (b0 h 6 1 h7 h0 h6)
        · have h4 := r3 h 5 4 h2 h7 h12; have h10 := r0 h 5 10 h2 h7 h12
          have h5 := b0 h 6 5 h11 h4 h10
          exact cq h 1 (r3 h 3 8 h12 h2 h5) (r3 h 2 9 (b3 h 6 3 h11 h4 h10) h5 h7) h10 h11
    · cases h5 : natAt w 5
      · cases h9 : natAt w 9
        · have h1 := b0 h 4 1 h5 h9 h0; have h4 := b3 h 4 4 h5 h9 h0; have h7 := r3 h 3 7 h11 h1 h4
          exact cq h 2 (b3 h 1 10 h7 (r0 h 3 8 h11 h1 h4) h9) h12 h1 (b0 h 2 3 h5 h7 h9)
        · have h10 := r1 h 1 10 h9 h11 h12; have h2 := b3 h 5 2 h0 h5 h10
          exact cq h 3 h10 h0 (r0 h 6 3 h9 h2 (b0 h 5 8 h0 h5 h10)) (r0 h 3 6 h9 h12 h2)
      · have h4 := r3 h 6 4 h12 h5 h11; have h2 := b1 h 2 2 h0 h4 (r0 h 6 6 h12 h5 h11)
        exact cq h 4 (r0 h 3 9 h12 h2 h5) h0 h4 (r2 h 3 8 h2 h5 h11)

/-- `ZMod 16` (modulus `M = 16`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_sixteen_two_four :
    ZMod.IsCyclicArithProgRamsey 16 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h15 ↦ by
    cases h13 : natAt w 13
    · cases h10 : natAt w 10
      · have h7 := b0 h 3 7 h10 h13 h0; have h3 := b3 h 3 3 h10 h13 h0
        have h11 := r2 h 4 11 h3 h7 h15; have h5 := b2 h 5 5 h11 h0 h10
        exact cq h 7 h11 (r2 h 3 2 (b2 h 1 12 h10 h11 h13) h15 h5) (r3 h 2 9 h3 h5 h7) h0
      · cases h4 : natAt w 4
        · cases h6 : natAt w 6
          · have h3 := b2 h 3 3 h13 h0 h6; have h11 := b3 h 7 11 h6 h13 h4
            have h7 := r1 h 4 7 h3 h11 h15; have h5 := b1 h 1 5 h4 h6 h7
            exact cq h 1 h6 h7 (r2 h 3 8 (b1 h 2 2 h0 h4 h6) h5 h11) (r1 h 6 9 h3 h15 h5)
          · cases h11 : natAt w 11
            · have h2 := b3 h 7 2 h13 h4 h11; have h14 := r3 h 4 14 h2 h6 h10
              have h12 := b1 h 1 12 h11 h13 h14; have h1 := b2 h 3 1 h11 h14 h4
              exact cq h 2 (r1 h 7 3 h12 h10 h1) (r3 h 3 5 h12 h15 h2) (r1 h 5 7 h2 h12 h1) (r1 h 3
                9 h6 h12 h15)
            · cases h8 : natAt w 8
              · have h12 := b3 h 4 12 h0 h4 h8; have h1 := r1 h 5 1 h12 h6 h11
                have h5 := b1 h 4 5 h1 (r0 h 1 9 h10 h11 h12) h13
                exact cq h 1 h0 h1 (r2 h 3 2 h12 h15 h5) (r2 h 7 3 h5 h12 h10)
              · have h5 := b1 h 4 5 (r0 h 7 1 h8 h15 h6) (r1 h 1 9 h8 h10 h11) h13
                exact cq h 2 (r3 h 2 12 h6 h8 h10) (r3 h 3 14 h5 h8 h11) h0 (r0 h 3 2 h5 h8 h11)
        · have h5 := r0 h 5 5 h10 h15 h4; have h9 := r3 h 5 9 h10 h15 h4
          have h1 := b0 h 4 1 h5 h9 h13; have h7 := r2 h 3 7 h1 h4 h10
          exact cq h 1 h1 (b2 h 5 2 (r2 h 7 8 h10 h1 h15) h13 h7) (b0 h 2 3 h5 h7 h9) h4
    · cases h6 : natAt w 6
      · cases h1 : natAt w 1
        · have h11 := b2 h 5 11 h1 h6 h0; have h9 := r0 h 2 9 h11 h13 h15
          have h7 := r1 h 4 7 (b1 h 3 3 h0 h6 h9) h11 h15
          exact cq h 1 h11 (b1 h 5 12 h7 h1 h6) h13 (b3 h 7 14 h9 h0 h7)
        · exact cq h 4 h1 (b3 h 5 5 h6 (r0 h 2 11 h13 h15 h1) h0) (b3 h 3 9 h0 (r3 h 2 3 h13 h15
            h1) h6) h13
      · have h4 := r3 h 7 4 h15 h6 h13; have h12 := b3 h 4 12 h0 h4 (r0 h 7 8 h15 h6 h13)
        have h14 := r2 h 1 14 h12 h13 h15
        exact cq h 5 h13 (b2 h 2 2 h14 h0 h4) (b2 h 7 7 (r1 h 3 9 h6 h12 h15) h0 h14) h12

/-- `ZMod 17` (prime modulus `M = 17`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_seventeen_two_four :
    ZMod.IsCyclicArithProgRamsey 17 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h16 ↦ by
    cases h14 : natAt w 14
    · cases h3 : natAt w 3
      · have h11 := b0 h 3 11 h14 h0 h3; have h6 := b3 h 3 6 h14 h0 h3
        have h4 := r3 h 5 4 h6 h11 h16; have h2 := b2 h 1 2 h0 (r0 h 5 1 h6 h11 h16) h3
        exact cq h 6 h3 (r1 h 7 9 h2 h16 h6) (r2 h 4 15 (b1 h 7 7 h0 h14 h4) h11 h2) h4
      · cases h7 : natAt w 7
        · have h4 := b3 h 7 4 h0 h7 h14; have h10 := b0 h 7 10 h0 h7 h14
          have h5 := r3 h 6 5 h4 h10 h16; have h6 := b2 h 8 6 h7 (r0 h 6 15 h4 h10 h16) h14
          exact cq h 2 h5 h7 (r2 h 3 9 h3 h6 (b1 h 5 12 h7 h0 h5)) (r1 h 5 11 h6 h16 h4)
        · have h12 := r0 h 4 12 h16 h3 h7; have h11 := r3 h 4 11 h16 h3 h7
          exact cq h 7 h16 (b2 h 6 6 h11 h0 h12) (b2 h 1 13 h11 h12 h14) h3
    · cases h12 : natAt w 12
      · cases h5 : natAt w 5
        · have h13 := r2 h 3 13 (b0 h 5 7 h12 h0 h5) (b3 h 5 10 h12 h0 h5) h16
          exact cq h 5 h16 (b2 h 8 4 h5 h13 h12) (b1 h 4 9 h5 h13 h0) h14
        · cases h1 : natAt w 1
          · have h6 := b1 h 6 6 h0 h12 h1
            exact cq h 1 (b3 h 3 4 h12 (r0 h 8 15 h6 h14 h5) h1) h5 h6 (b2 h 6 7 h12 h1 (r3 h 8 13
              h6 h14 h5))
          · have h9 := r3 h 4 9 h14 h1 h5
            exact cq h 5 h1 (b2 h 3 6 h0 (r3 h 2 3 h14 h16 h1) h9) (b2 h 1 11 h9 (r0 h 4 10 h14 h1
              h5) h12) h16
      · have h1 := r3 h 2 1 h12 h14 h16; have h9 := b2 h 8 9 (r0 h 2 10 h12 h14 h16) h1 h0
        have h2 := r1 h 7 2 h12 h9 h16
        exact cq h 3 (b3 h 1 3 h0 h1 h2) (b3 h 2 6 h0 h2 (r1 h 5 4 h16 h9 h14)) h9 h12

/-- `ZMod 19` (prime modulus `M = 19`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_nineteen_two_four :
    ZMod.IsCyclicArithProgRamsey 19 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h18 ↦ by
    cases h17 : natAt w 17
    · cases h2 : natAt w 2
      · have h15 := b0 h 2 15 h17 h0 h2; have h4 := b3 h 2 4 h17 h0 h2
        have h7 := r1 h 8 7 h18 h15 h4; have h12 := b2 h 5 12 h2 h7 h17
        have h14 := b2 h 7 14 h0 h7 h2
        exact cq h 4 (r3 h 8 1 h15 h4 h12) (r1 h 9 5 h15 h14 h4) (r0 h 3 9 h12 h15 h18) (r1 h 1 13
          h12 h14 h15)
      · cases h5 : natAt w 5
        · have h15 := r1 h 3 15 (b2 h 7 12 h17 h5 h0) h18 h2
          exact cq h 8 (b0 h 2 13 h15 h17 h0) h2 (b2 h 5 10 h0 h5 h15) h18
        · have h15 := r0 h 3 15 h18 h2 h5; have h13 := b0 h 2 13 h15 h17 h0
          exact cq h 1 (r1 h 9 14 h5 (b2 h 4 4 h15 h0 (r3 h 3 8 h18 h2 h5)) h13) h15 (r0 h 8 16 h5
            h13 h2) h17
    · cases h8 : natAt w 8
      · cases h5 : natAt w 5
        · have h16 := b2 h 8 16 h0 h8 h5; have h15 := r0 h 1 15 h16 h17 h18
          exact cq h 6 h17 (b2 h 4 4 h15 h0 h8) (b2 h 5 10 h0 h5 h15) h16
        · have h11 := r2 h 6 11 h18 h5 h17; have h3 := b0 h 8 3 h11 h0 h8
          exact cq h 9 h11 (r2 h 2 1 (b3 h 8 16 h11 h0 h8) h18 h3) (r1 h 7 10 h3 h17 h5) h0
      · have h9 := r0 h 9 9 h18 h8 h17; have h7 := r3 h 9 7 h18 h8 h17; cases h2 : natAt w 2
        · have h14 := b2 h 7 14 h0 h7 h2; have h11 := r1 h 3 11 h8 h14 h17
          exact cq h 1 (b3 h 2 13 h7 h9 h11) h14 (b2 h 4 15 h7 h11 h0) (b1 h 5 16 h11 h2 h7)
        · have h5 := r2 h 3 5 h18 h2 h8
          exact cq h 3 h8 (b3 h 2 11 h5 h7 h9) (b1 h 5 14 h9 h0 h5) h17

/-- `ZMod 20` (modulus `M = 20`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_twenty_two_four :
    ZMod.IsCyclicArithProgRamsey 20 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h19 ↦ by
    cases h18 : natAt w 18
    · cases h9 : natAt w 9
      · have h7 := b3 h 9 7 h0 h9 h18; have h11 := b0 h 9 11 h0 h9 h18
        have h15 := r2 h 4 15 h7 h11 h19; have h3 := r1 h 4 3 h19 h7 h11
        exact cq h 2 (r3 h 5 16 (b3 h 6 1 h3 h9 h15) (b2 h 3 6 h0 h3 h9) h11) h18 h0 (r0 h 5 2 h7
          (b1 h 3 12 h9 h15 h18) (b0 h 6 17 h3 h9 h15))
      · cases h2 : natAt w 2
        · have h4 := b3 h 2 4 h18 h0 h2; have h14 := r2 h 5 14 h4 h9 h19
          exact cq h 2 h4 (b3 h 4 6 h14 h18 h2) (b1 h 6 8 h2 h14 h0) (b0 h 4 10 h14 h18 h2)
        · cases h16 : natAt w 16
          · have h14 := b0 h 2 14 h16 h18 h0; have h4 := r0 h 5 4 h9 h14 h19
            exact cq h 2 (b3 h 4 8 h16 h0 h4) (b2 h 6 10 h18 h4 h16) (b0 h 4 12 h16 h0 h4) h14
          · exact cq h 6 (b2 h 5 10 h0 (r3 h 3 5 h16 h19 h2) (r0 h 7 15 h2 h9 h16)) h16 h2 (b1 h 5
              8 (r3 h 7 3 h2 h9 h16) (r0 h 3 13 h16 h19 h2) h18)
    · cases h17 : natAt w 17
      · cases h3 : natAt w 3
        · have h14 := b0 h 3 14 h17 h0 h3; have h6 := b3 h 3 6 h17 h0 h3
          have h10 := r1 h 4 10 h6 h14 h18; have h16 := b0 h 7 16 h3 h10 h17
          exact cq h 1 (r1 h 5 9 (b3 h 7 4 h3 h10 h17) h14 h19) h10 (r2 h 5 11 (b1 h 1 1 h0 (r2 h 4
            2 h14 h18 h6) h3) h6 h16) (r0 h 2 12 h14 h16 h18)
        · cases h14 : natAt w 14
          · have h11 := b0 h 3 11 h14 h17 h0; have h7 := r2 h 4 7 h19 h3 h11
            have h1 := b3 h 7 1 h0 h7 h14
            exact cq h 1 (r3 h 2 5 h19 h1 h3) (r1 h 5 6 h1 h11 (b2 h 1 16 h14 (r1 h 4 15 h11 h19
              h3) h17)) h7 (r1 h 5 8 h3 (b0 h 7 13 h0 h7 h14) h18)
          · cases h5 : natAt w 5
            · cases h10 : natAt w 10
              · have h15 := b3 h 5 15 h0 h5 h10; have h11 := r0 h 4 11 h15 h19 h3
                exact cq h 5 (b2 h 7 4 h10 h17 h11) (b2 h 2 9 h5 (r3 h 4 7 h15 h19 h3) h11) h14 h19
              · have h2 := r3 h 4 2 h10 h14 h18; have h4 := b2 h 2 4 h0 h2 (r0 h 4 6 h10 h14 h18)
                exact cq h 3 (b1 h 4 1 h17 h5 (r1 h 5 9 h4 h14 h19)) h4 (b1 h 5 7 h2 (r0 h 6 12 h18
                  h4 h10) h17) h10
            · have h12 := r2 h 7 12 h18 h5 h19; have h16 := r0 h 9 16 h5 h14 h3
              exact cq h 4 (r1 h 5 9 (b3 h 4 4 h12 h16 h0) h14 h19) (r2 h 5 13 h3 (b0 h 4 8 h12 h16
                h0) h18) h17 (r1 h 2 1 h19 h3 h5)
      · have h16 := r0 h 1 16 h17 h18 h19; cases h8 : natAt w 8
        · have h12 := b1 h 4 12 h8 h16 h0; have h4 := b2 h 4 4 h16 h0 h8
          exact cq h 2 (b3 h 5 15 h0 (r1 h 7 5 h18 h12 h19) (r3 h 6 10 h12 h18 h4)) h17 h19 (b0 h 5
            1 (r0 h 6 6 h12 h18 h4) (r2 h 7 11 h17 h4 h18) h16)
        · have h10 := r0 h 9 10 h19 h8 h17; have h6 := r3 h 9 6 h19 h8 h17; cases h1 : natAt w 1
          · have h11 := b2 h 5 11 h1 h6 h16; have h5 := r1 h 6 5 h19 h11 h17
            have h4 := r1 h 7 4 h17 h11 h18
            exact cq h 4 (b0 h 1 3 h4 h5 h6) (b3 h 1 7 h4 h5 h6) h11 (b3 h 5 15 h0 h5 h10)
          · exact cq h 4 h17 h1 (b1 h 5 5 h0 h10 (r0 h 2 15 h17 h19 h1)) (b3 h 3 9 h0 (r3 h 2 3 h17
              h19 h1) h6)

/-- `ZMod 23` (prime modulus `M = 23`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_twentyThree_two_four :
    ZMod.IsCyclicArithProgRamsey 23 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h22 ↦ by
    cases h20 : natAt w 20
    · cases h17 : natAt w 17
      · have h14 := b0 h 3 14 h17 h20 h0; have h3 := b3 h 3 3 h17 h20 h0
        have h18 := r1 h 4 18 h14 h22 h3; have h19 := b2 h 1 19 h17 h18 h20; cases h2 : natAt w 2
        · have h10 := b2 h 8 10 h17 h2 h18; have h12 := r0 h 7 12 h19 h3 h10
          have h5 := r2 h 9 5 h10 h19 h14
          exact cq h 3 (b0 h 8 4 h12 h20 h5) (b1 h 5 7 h2 h12 h17) h10 (b0 h 5 13 h18 h0 h5)
        · exact cq h 1 (r0 h 11 15 h3 h14 h2) (r0 h 3 16 h19 h22 h2) h17 h18
      · cases h10 : natAt w 10
        · have h7 := b3 h 10 7 h0 h10 h20; have h12 := r1 h 5 12 h7 h17 h22
          have h8 := r2 h 9 8 (b0 h 10 13 h0 h10 h20) h22 h17
          exact cq h 8 (b0 h 2 6 h8 h10 h12) (b3 h 2 14 h8 h10 h12) h22 h7
        · cases h3 : natAt w 3
          · have h6 := b3 h 3 6 h20 h0 h3; cases h1 : natAt w 1
            · have h2 := b2 h 1 2 h0 h1 h3
              exact cq h 6 (r3 h 4 14 h2 h6 h10) h20 h3 (r0 h 8 9 h17 h2 h10)
            · have h8 := r3 h 7 8 h10 h17 h1
              exact cq h 8 h6 (b1 h 6 14 h8 h20 h3) h22 (b0 h 8 7 (r1 h 9 15 h6 h1 h10) h0 h8)
          · have h19 := r0 h 7 19 h3 h10 h17; have h8 := r1 h 9 8 h22 h17 h3
            exact cq h 5 h17 h22 (b2 h 4 4 h19 h0 h8) (b0 h 11 9 h20 h8 h19)
    · cases h18 : natAt w 18
      · cases h13 : natAt w 13
        · have h8 := b0 h 5 8 h13 h18 h0; have h5 := b3 h 5 5 h13 h18 h0
          have h2 := r1 h 3 2 h22 h5 h8; cases h1 : natAt w 1
          · exact cq h 6 h8 (b0 h 11 14 h2 h13 h1) h20 (b3 h 1 3 h0 h1 h2)
          · exact cq h 7 h2 (r3 h 4 9 h20 h1 h5) (r0 h 4 16 h20 h1 h5) h0
        · have h6 := r1 h 7 6 h22 h13 h20; have h12 := b2 h 6 12 h0 h6 h18
          have h5 := r2 h 8 5 h12 h20 h13; have h17 := b2 h 11 17 h18 h6 h5
          exact cq h 1 (r3 h 5 4 h12 h17 h22) h5 h6 (r0 h 5 7 h12 h17 h22)
      · have h16 := r0 h 2 16 h18 h20 h22; have h1 := r3 h 2 1 h18 h20 h22
        have h8 := b1 h 8 8 h0 h16 h1; cases h2 : natAt w 2
        · have h3 := b3 h 1 3 h0 h1 h2
          exact cq h 1 (r2 h 5 13 h3 h8 h18) (r0 h 4 14 h18 h22 h3) (r3 h 6 15 h20 h3 (b1 h 7 9 h2
            h16 h0)) h16
        · have h14 := r2 h 6 14 h2 h8 h20
          exact cq h 11 h8 (b0 h 9 19 (r2 h 3 5 h22 h2 h8) h14 h0) (b2 h 7 7 h16 h0 h14) h18

/-- `ZMod 24` (modulus `M = 24`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_twentyFour_two_four :
    ZMod.IsCyclicArithProgRamsey 24 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h23 ↦ by
    cases h21 : natAt w 21
    · cases h18 : natAt w 18
      · have h15 := b0 h 3 15 h18 h21 h0; have h3 := b3 h 3 3 h18 h21 h0
        have h19 := r1 h 4 19 h15 h23 h3; have h20 := b2 h 1 20 h18 h19 h21; cases h5 : natAt w 5
        · have h10 := b3 h 5 10 h19 h0 h5
          exact cq h 4 (r0 h 7 13 h20 h3 h10) (r1 h 3 17 (b0 h 5 14 h19 h0 h5) h20 h23) h21 (r3 h 5
            1 h10 h15 h20)
        · have h10 := r1 h 5 10 h5 h15 h20
          exact cq h 1 h3 (b3 h 9 4 (r1 h 2 1 h23 h3 h5) h10 h19) h5 (b1 h 4 6 (r2 h 3 2 h20 h23
            h5) h10 (r2 h 9 14 h20 h5 h23))
      · cases h6 : natAt w 6
        · have h3 := b2 h 3 3 h21 h0 h6; have h15 := b2 h 9 15 h21 h6 h0
          have h19 := r1 h 4 19 h15 h23 h3; have h8 := b1 h 11 8 h21 h19 h6
          have h13 := r2 h 5 13 h3 h8 h18; have h17 := b1 h 4 17 h13 h21 (r1 h 7 1 h18 h8 h15)
          exact cq h 3 h13 (r1 h 1 16 h15 h17 h18) h19 (r1 h 5 22 h17 h3 h8)
        · cases h7 : natAt w 7
          · have h14 := b2 h 7 14 h0 h7 h21; have h10 := r1 h 4 10 h6 h14 h18
            have h17 := b1 h 7 17 h10 h0 h7; have h8 := r2 h 9 8 h14 h23 h17
            exact cq h 5 (b2 h 4 4 (r2 h 3 20 h14 h17 h23) h0 h8) (b2 h 1 9 h7 h8 h10) h14 (b3 h 11
              19 h10 h21 h8)
          · cases h4 : natAt w 4
            · cases h8 : natAt w 8
              · have h20 := b0 h 4 20 h0 h4 h8; have h9 := r0 h 11 9 h20 h7 h18
                have h1 := b0 h 4 1 (r3 h 11 5 h20 h7 h18) h9 (r2 h 7 13 h23 h6 h20)
                exact cq h 1 h8 h9 (r3 h 11 10 h1 (b3 h 4 12 h0 h4 h8) h23) (r3 h 5 11 h20 h1 h6)
              · have h9 := r3 h 1 9 h6 h7 h8; have h13 := r1 h 5 13 h8 h18 h23
                have h1 := b0 h 4 1 (r0 h 1 5 h6 h7 h8) h9 h13
                exact cq h 2 h9 (r0 h 7 11 h18 h1 h8) h13 (r3 h 7 15 h18 h1 h8)
            · have h5 := r1 h 1 5 h4 h6 h7; have h13 := r0 h 5 13 h18 h23 h4
              have h9 := r3 h 5 9 h18 h23 h4
              exact cq h 2 h9 (r1 h 7 11 h4 h18 (b0 h 4 1 h5 h9 h13)) h13 (r3 h 11 15 h6 (b3 h 4 17
                h5 h9 h13) h4)
    · cases h10 : natAt w 10
      · cases h17 : natAt w 17
        · have h3 := b0 h 7 3 h10 h17 h0; have h7 := b3 h 7 7 h10 h17 h0
          have h19 := r0 h 4 19 h23 h3 h7; have h5 := b2 h 5 5 h19 h0 h10
          have h4 := b3 h 9 4 (r2 h 2 1 h21 h23 h3) h10 h19
          exact cq h 4 (r0 h 1 2 h3 h4 h5) (r3 h 1 6 h3 h4 h5) h10 (r1 h 7 14 h7 h21 h4)
        · have h19 := r1 h 2 19 h17 h21 h23; have h5 := b2 h 5 5 h19 h0 h10
          have h1 := r2 h 4 1 h17 h21 h5; have h11 := r1 h 6 11 h5 h17 h23
          have h16 := b0 h 9 16 h1 h10 h19; cases h2 : natAt w 2
          · exact cq h 10 h17 (b3 h 1 3 h0 h1 h2) (b1 h 11 13 h2 h0 h11) h23
          · exact cq h 1 (r3 h 5 7 h16 h21 h2) (r3 h 3 8 h23 h2 h5) (r1 h 7 9 h2 h16 h23) h10
      · have h12 := r0 h 11 12 h23 h10 h21; have h8 := r3 h 11 8 h23 h10 h21
        have h4 := b1 h 4 4 h0 h8 h12; cases h16 : natAt w 16
        · have h20 := b3 h 4 20 h8 h12 h16; have h22 := r2 h 1 22 h20 h21 h23
          have h18 := b3 h 10 18 h12 h22 h8
          exact cq h 3 (r0 h 5 13 h18 h23 h4) h16 (r1 h 1 19 h18 h20 h21) h22
        · have h22 := r3 h 6 22 h4 h10 h16; have h2 := b0 h 10 2 h12 h22 h8
          have h18 := b3 h 10 18 h12 h22 h8
          exact cq h 2 (r3 h 5 7 h16 h21 h2) (r3 h 5 9 h18 h23 h4) (r0 h 5 11 h16 h21 h2) (r0 h 5
            13 h18 h23 h4)

/-- `ZMod 25` (modulus `M = 25`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_twentyFive_two_four :
    ZMod.IsCyclicArithProgRamsey 25 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h24 ↦ by
    cases h23 : natAt w 23
    · cases h21 : natAt w 21
      · have h19 := b0 h 2 19 h21 h23 h0; have h2 := b3 h 2 2 h21 h23 h0; cases h4 : natAt w 4
        · have h17 := b0 h 4 17 h21 h0 h4; have h8 := b3 h 4 8 h21 h0 h4
          have h1 := r3 h 9 1 h24 h8 h17
          exact cq h 1 h17 (b0 h 11 18 h4 (r0 h 9 15 h24 h8 h17) h1) h19 (b0 h 3 20 h23 h1 h4)
        · have h14 := r0 h 5 14 h19 h24 h4; have h5 := b1 h 9 5 h21 h14 h23
          exact cq h 3 h0 (r1 h 1 3 h2 h4 h5) (r2 h 1 6 h4 h5 (b1 h 7 7 h0 h14 h21)) (r3 h 5 9 h19
            h24 h4)
      · cases h16 : natAt w 16
        · have h7 := b1 h 9 7 h23 h16 h0; have h10 := r1 h 11 10 h24 h21 h7
          have h4 := b1 h 6 4 h23 h10 h16; have h18 := r2 h 11 18 h21 h7 h4
          have h9 := b2 h 9 9 h16 h0 h18; have h19 := r0 h 5 19 h24 h4 h9
          exact cq h 4 h9 (b1 h 3 13 h10 h16 h19) (b1 h 1 17 h16 h18 h19) h21
        · cases h2 : natAt w 2
          · have h4 := b3 h 2 4 h23 h0 h2; cases h1 : natAt w 1
            · have h3 := b3 h 1 3 h0 h1 h2
              exact cq h 3 (r0 h 12 17 h4 h16 h3) (r1 h 4 20 h16 h24 h3) h23 h1
            · have h6 := r3 h 5 6 h16 h21 h1; have h19 := b0 h 4 19 h23 h2 h6
              have h10 := b3 h 4 10 h23 h2 h6
              exact cq h 2 (r2 h 3 7 h1 h4 h10) (r3 h 5 9 h19 h24 h4) (r0 h 5 11 h16 h21 h1) (r1 h
                3 13 h10 h16 h19)
          · have h18 := r0 h 3 18 h21 h24 h2; have h13 := r2 h 11 13 h16 h2 h24
            exact cq h 5 (r0 h 6 15 h21 h2 (b0 h 5 8 h13 h18 h23)) (r1 h 4 20 h16 h24 (b3 h 5 3 h13
              h18 h23)) h0 (r3 h 3 5 h21 h24 h2)
    · cases h11 : natAt w 11
      · cases h14 : natAt w 14
        · have h3 := b0 h 11 3 h14 h0 h11; have h22 := b3 h 11 22 h14 h0 h11
          have h21 := r0 h 1 21 h22 h23 h24; have h1 := r2 h 2 1 h22 h24 h3
          have h16 := b1 h 5 16 h11 h21 h1; have h13 := b2 h 12 13 h14 h1 h0
          exact cq h 1 (r2 h 5 8 h23 h3 h13) (r3 h 6 9 h16 h22 h3) (r1 h 3 10 (b1 h 7 7 h0 h14 h21)
            h13 h16) h11
        · cases h7 : natAt w 7
          · have h18 := b1 h 7 18 h11 h0 h7; cases h3 : natAt w 3
            · have h15 := b3 h 4 15 h3 h7 h11; have h6 := r2 h 8 6 h15 h23 h14
              exact cq h 4 h14 h18 (b0 h 3 22 h0 h3 h6) (b1 h 5 1 (r2 h 3 21 h15 h18 h24) h6 h11)
            · have h13 := r0 h 5 13 h18 h23 h3
              exact cq h 5 (b1 h 2 9 h7 h11 h13) h14 (b2 h 6 19 h7 h13 h0) h24
          · have h15 := r2 h 8 15 h24 h7 h23; have h5 := r0 h 9 5 h14 h23 h7
            exact cq h 5 h11 (r3 h 9 16 h14 h23 h7) (r2 h 11 21 h24 (b2 h 5 10 h0 h5 h15) h7) (r2 h
              6 1 h14 (b1 h 5 20 h15 h0 h5) h7)
      · have h12 := r0 h 12 12 h24 h11 h23; have h10 := r3 h 12 10 h24 h11 h23
        cases h15 : natAt w 15
        · have h5 := b1 h 5 5 h0 h10 h15; have h18 := r0 h 6 18 h24 h5 h11
          exact cq h 5 (b1 h 6 6 h0 h12 h18) h11 (b1 h 1 16 h15 (r2 h 6 17 h5 h11 h23) h18) (b3 h 3
            21 h12 h15 h18)
        · have h19 := r2 h 4 19 h11 h15 h23; have h7 := r1 h 8 7 h24 h15 h23
          have h13 := b1 h 6 13 h7 h19 h0
          exact cq h 1 h7 (r2 h 5 8 h23 (b2 h 9 3 h10 h19 h12) h13) (r0 h 2 9 h11 h13 h15) h10

/-- `ZMod 26` (modulus `M = 26`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_twentySix_two_four :
    ZMod.IsCyclicArithProgRamsey 26 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h25 ↦ by
    cases h24 : natAt w 24
    · cases h12 : natAt w 12
      · have h10 := b3 h 12 10 h0 h12 h24; have h14 := b0 h 12 14 h0 h12 h24
        have h3 := r0 h 11 3 h14 h25 h10; have h21 := r3 h 11 21 h14 h25 h10
        exact cq h 10 h10 (b0 h 9 20 h3 h12 h21) (b3 h 9 4 h3 h12 h21) h14
      · cases h2 : natAt w 2
        · have h22 := b0 h 2 22 h24 h0 h2; have h4 := b3 h 2 4 h24 h0 h2
          have h20 := r3 h 8 20 h22 h4 h12
          exact cq h 4 h4 (b1 h 6 8 h2 (r0 h 8 14 h22 h4 h12) h20) h12 (b0 h 4 16 h20 h24 h2)
        · cases h20 : natAt w 20
          · have h22 := b1 h 2 22 h20 h24 h0; have h6 := r3 h 10 6 h2 h12 h22
            exact cq h 5 h25 (b3 h 12 4 h20 h6 (r0 h 10 18 h2 h12 h22)) (b1 h 11 9 h24 h20 (r3 h 3
              5 h22 h25 h2)) (b0 h 6 14 h20 h0 h6)
          · have h4 := r0 h 8 4 h12 h20 h2; have h10 := r3 h 8 10 h12 h20 h2
            have h16 := b3 h 6 16 h24 h4 h10
            exact cq h 4 (r3 h 2 22 h16 (b0 h 6 18 h24 h4 h10) h20) h0 h4 (r0 h 4 8 h12 h16 h20)
    · cases h23 : natAt w 23
      · cases h3 : natAt w 3
        · have h20 := b0 h 3 20 h23 h0 h3; have h6 := b3 h 3 6 h23 h0 h3
          have h2 := r2 h 4 2 h20 h24 h6; have h13 := r2 h 7 13 h25 h6 h20
          have h18 := b1 h 5 18 h13 h23 h2
          exact cq h 1 (r2 h 9 10 h18 (b1 h 1 1 h0 h2 h3) (b0 h 10 19 h3 h13 h23)) (r0 h 7 11 h18
            h25 h6) (r1 h 6 12 h6 h18 h24) h13
        · cases h17 : natAt w 17
          · have h20 := b1 h 3 20 h17 h23 h0; cases h1 : natAt w 1
            · have h7 := b1 h 10 7 h23 h17 h1
              exact cq h 5 (r3 h 4 11 h25 h3 h7) (r2 h 9 16 h24 h7 h25) (r0 h 4 21 h25 h3 h7) h0
            · have h11 := b1 h 6 11 (r3 h 2 5 h25 h1 h3) h17 h23
              exact cq h 5 (r0 h 9 2 h11 h20 h3) (r2 h 4 7 h25 h3 h11) (r3 h 9 12 h11 h20 h3) h17
          · have h5 := b2 h 5 5 (r1 h 4 21 h17 h25 h3) h0 (r1 h 7 10 h3 h17 h24)
            exact cq h 4 (r2 h 6 11 h25 h5 h17) (r3 h 12 15 h5 h17 h3) (r0 h 12 19 h5 h17 h3) h23
      · have h22 := r0 h 1 22 h23 h24 h25; cases h6 : natAt w 6
        · have h16 := b2 h 10 16 h22 h6 h0; have h7 := r1 h 9 7 h24 h16 h25
          have h11 := b1 h 11 11 h0 h22 h7; have h4 := r2 h 7 4 h16 h23 h11
          exact cq h 3 (b1 h 2 2 h0 h4 h6) (b1 h 1 5 h4 h6 h7) (b2 h 1 8 h6 h7 (r3 h 12 9 h25 h11
            h23)) h11
        · have h11 := b2 h 11 11 (r2 h 9 15 h23 h6 h24) h0 h22; have h18 := r1 h 7 18 h11 h25 h6
          have h9 := r3 h 12 9 h25 h11 h23; have h1 := b3 h 9 1 h0 h9 h18
          exact cq h 2 (r3 h 2 3 h23 h25 h1) (r0 h 6 5 h11 (b0 h 9 17 h0 h9 h18) h23) (r3 h 3 7 h24
            h1 (b3 h 4 4 h18 h22 h0)) h9

/-- `ZMod 27` (modulus `M = 27`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_twentySeven_two_four :
    ZMod.IsCyclicArithProgRamsey 27 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h26 ↦ by
    cases h24 : natAt w 24
    · cases h21 : natAt w 21
      · have h18 := b0 h 3 18 h21 h24 h0; have h3 := b3 h 3 3 h21 h24 h0
        have h22 := r1 h 4 22 h18 h26 h3; have h23 := b2 h 1 23 h21 h22 h24; cases h4 : natAt w 4
        · have h11 := r2 h 12 11 (b2 h 10 14 h21 h4 h24) h26 h23
          exact cq h 5 h18 h23 (b0 h 10 1 h11 h21 h4) (b3 h 11 6 h0 h11 h22)
        · have h17 := r2 h 13 17 h18 h4 h3
          exact cq h 11 (b0 h 5 12 h17 h22 h0) h23 (b1 h 10 7 h24 h17 h0) h18
      · cases h16 : natAt w 16
        · have h8 := b1 h 8 8 h0 h16 h24; cases h1 : natAt w 1
          · have h20 := b1 h 4 20 h16 h24 h1; have h14 := r1 h 6 14 h8 h20 h26
            exact cq h 11 h20 (b0 h 10 4 h14 h24 (r2 h 13 7 h8 h21 h20)) (b0 h 13 15 h1 h14 h0) h26
          · have h14 := r0 h 7 14 h21 h1 h8; have h15 := r3 h 7 15 h21 h1 h8
            have h13 := b0 h 1 13 h14 h15 h16; have h17 := b3 h 1 17 h14 h15 h16
            have h25 := r3 h 4 25 h13 h17 h21
            have h23 := r3 h 11 23 h17 h1 (b2 h 12 12 h15 h0 h24)
            exact cq h 1 (b1 h 4 19 h15 h23 h0) (b3 h 11 20 h14 h25 (r0 h 4 9 h13 h17 h21)) h21 (b0
              h 1 22 h23 h24 h25)
        · have h11 := r0 h 5 11 h16 h21 h26; have h4 := r3 h 5 4 h16 h21 h26
          have h17 := b0 h 7 17 h24 h4 h11; have h18 := b3 h 7 18 h24 h4 h11
          have h15 := r0 h 1 15 h16 h17 h18; have h19 := r3 h 1 19 h16 h17 h18
          exact cq h 11 (b2 h 12 12 h15 h0 h24) (b3 h 4 23 h11 h15 h19) (b0 h 4 7 h11 h15 h19) h18
    · cases h22 : natAt w 22
      · cases h5 : natAt w 5
        · have h17 := b0 h 5 17 h22 h0 h5; have h10 := b3 h 5 10 h22 h0 h5
          have h3 := r0 h 7 3 h10 h17 h24; have h4 := r3 h 7 4 h10 h17 h24
          have h2 := b0 h 1 2 h3 h4 h5; have h6 := b3 h 1 6 h3 h4 h5
          have h25 := r0 h 4 25 h2 h6 h10; have h18 := r2 h 8 18 h2 h10 h26
          exact cq h 1 (b3 h 11 9 h3 (r3 h 4 14 h2 h6 h10) h25) h10 (b1 h 7 11 h4 h18 h25) (b3 h 7
            12 h18 h25 h5)
        · cases h11 : natAt w 11
          · have h6 := b3 h 11 6 h0 h11 h22; have h16 := b0 h 11 16 h0 h11 h22
            exact cq h 13 (r0 h 10 23 h6 h16 h26) (r3 h 10 9 h6 h16 h26) h22 (r0 h 8 8 h16 h24 h5)
          · have h20 := r0 h 6 20 h26 h5 h11; have h17 := r3 h 6 17 h26 h5 h11
            exact cq h 1 (r2 h 7 19 h5 (b0 h 5 12 h17 h22 h0) h26) h20 (r2 h 11 21 h26 (b2 h 10 10
              h17 h0 h20) h5) h22
      · have h20 := r0 h 2 20 h22 h24 h26; have h1 := r3 h 2 1 h22 h24 h26; cases h3 : natAt w 3
        · have h2 := b2 h 1 2 h0 h1 h3; have h10 := b1 h 10 10 h0 h20 h3
          have h18 := r2 h 8 18 h2 h10 h26; have h15 := b2 h 12 15 h18 h3 h0
          have h8 := r0 h 7 8 h15 h22 h2; have h4 := r0 h 11 4 h15 h26 h10
          exact cq h 1 h10 (b1 h 10 11 h1 (r3 h 11 21 h15 h26 h10) h4) (b3 h 4 12 h0 h4 h8) (b2 h 5
            13 h3 h8 h18)
        · have h18 := r0 h 4 18 h22 h26 h3; have h14 := b3 h 7 14 h20 h0 (r3 h 4 7 h22 h26 h3)
          exact cq h 1 (b3 h 10 21 h18 h1 (r3 h 8 11 h14 h22 h3)) h22 (b1 h 5 23 h18 h1 (r0 h 8 6
            h14 h22 h3)) h24

end UnsatSweepLower

end Papers.arxiv_2509_14595
