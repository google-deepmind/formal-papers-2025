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

public import Papers.arxiv_2509_14595.CyclicWitnesses
public import Papers.arxiv_2509_14595.CyclicUnsatSweep

/-!
# Upper UNSAT Sweep (`28 ≤ M ≤ 34`), Evaluation of `W_c(4, 2) = 34`, and Prime Nonexistence

This module completes the cyclic `4`-term arithmetic progression (`4`-AP) avoidance sweep and
derives the exact cyclic van der Waerden threshold and prime nonexistence theorems strictly inside
`namespace Papers.arxiv_2509_14595`:

1. **Upper UNSAT sweep (`M ∈ {28, 29, 30, 31, 32, 34}`)**: Using dihedral boundary normalization
   (`w 0 = false`, `w (-1) = true`) and unit propagation, we prove `ZMod.IsCyclicArithProgRamsey`
   for the remaining UNSAT moduli `M ∈ {28, 29, 30, 31, 32, 34}`, including `M = 34`.
2. **Exact cyclic van der Waerden evaluation (`W_c(4, 2) = 34`)**: Combining the `M = 33` witness
   (`not_isCyclicArithProgRamsey_thirtyThree_two_four`), the `M = 34` UNSAT bound
   (`isCyclicArithProgRamsey_thirtyFour_two_four`), and Chvátal's upper bound
   `Nat.isArithProgRamsey_thirtyFive_two_four` for `M ≥ 35`, we establish
   `cyclicVanDerWaerden_two_four : Nat.cyclicVanDerWaerden 2 4 = 34` and
   `cyclicVanDerWaerdenPaper_four_two : cyclicVanDerWaerdenPaper 4 2 = 34`.
3. **Complete `M ≥ 1` classification and prime nonexistence (`p ≥ 13`)**: We classify all positive
   moduli `M ≥ 1` (`isCyclicArithProgRamsey_four_two_iff_modulus`,
   `exists_avoidsNondegFourAP_iff_modulus`) and deduce nonexistence of monochromatic `4`-AP avoiding
   `2`-colorings on `ZMod p` and `ℤ` for every prime `p ≥ 13`.

## Main declarations

- `isCyclicArithProgRamsey_twentyEight_two_four`, `isCyclicArithProgRamsey_twentyNine_two_four`,
  `isCyclicArithProgRamsey_thirty_two_four`, `isCyclicArithProgRamsey_thirtyOne_two_four`,
  `isCyclicArithProgRamsey_thirtyTwo_two_four`, `isCyclicArithProgRamsey_thirtyFour_two_four`:
  cyclic progression-Ramsey UNSAT results for `M ∈ {28, 29, 30, 31, 32, 34}`.
- `cyclicVanDerWaerden_two_four`, `cyclicVanDerWaerdenPaper`,
  `cyclicVanDerWaerdenPaper_four_two`: exact evaluation `W_c(4, 2) = 34`.
- `isCyclicArithProgRamsey_four_two_iff_modulus`, `exists_avoidsNondegFourAP_iff_modulus`:
  complete classification across all positive moduli `M ≥ 1`.
- `not_exists_avoidsNondegFourAP_of_prime_ge_thirteen`,
  `not_exists_avoidsNonzeroFourAP_of_prime_ge_thirteen`,
  `not_exists_avoidsMonoFourAPNondiv_of_prime_ge_thirteen`: unconditional nonexistence for all
  primes `p ≥ 13` on `ZMod p` and `ℤ`.

## Source correspondence

- `\label{sec:wc42}`, `\label{sec:wc42-sweep}`: `isCyclicArithProgRamsey_four_two_iff_modulus`,
  `exists_avoidsNondegFourAP_iff_modulus`, and upper UNSAT sweep.
- `\label{thm:wc42}`: `cyclicVanDerWaerden_two_four`, `cyclicVanDerWaerdenPaper_four_two`,
  `isCyclicArithProgRamsey_thirtyFour_two_four`.
- `\label{cor:prime-classification}` (`p ≥ 13` direction):
  `not_exists_avoidsNondegFourAP_of_prime_ge_thirteen`,
  `not_exists_avoidsNonzeroFourAP_of_prime_ge_thirteen`,
  `not_exists_avoidsMonoFourAPNondiv_of_prime_ge_thirteen`.

## Formalization Notes

None. Note that `Nat.cyclicVanDerWaerden r k` takes `(r, k)` (`r` colors, progression length
`k`), whereas the source paper writes `W_c(k, r)` (`cyclicVanDerWaerdenPaper k r`).
-/

public section

namespace Papers.arxiv_2509_14595

open scoped Papers.arxiv_2509_14595

/-! ### 1. Unit-propagation helpers and upper UNSAT sweep (`M ∈ {28, 29, 30, 31, 32, 34}`) -/

section UnsatSweepUpper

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
  rw [isCyclicArithProgRamsey_four_two_iff]
  rintro ⟨w, hw⟩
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

/-- `ZMod 28` (modulus `M = 28`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_twentyEight_two_four :
    ZMod.IsCyclicArithProgRamsey 28 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h27 ↦ by
    cases h25 : natAt w 25
    · cases h22 : natAt w 22
      · have h19 := b0 h 3 19 h22 h25 h0; have h3 := b3 h 3 3 h22 h25 h0
        have h23 := r1 h 4 23 h19 h27 h3; have h24 := b2 h 1 24 h22 h23 h25
        have h17 := b0 h 11 17 h0 (r1 h 8 11 h3 h19 h27) h22; have h10 := r1 h 7 10 h3 h17 h24
        exact cq h 1 (b1 h 6 16 h10 h22 h0) h17 (b3 h 8 18 h22 (r2 h 3 2 h24 h27 (b1 h 10 5 h23 (r2
          h 12 15 h19 h3 h27) h25)) h10) h19
      · cases h4 : natAt w 4
        · cases h12 : natAt w 12
          · have h20 := b2 h 8 20 h4 h12 h0; have h16 := b1 h 12 16 h4 h0 h12
            have h18 := r1 h 2 18 h16 h20 h22; have h23 := b1 h 5 23 h18 h0 (r1 h 11 5 h22 h16 h27)
            exact cq h 3 h12 (r0 h 12 15 h27 (b1 h 7 11 h4 h18 h25) h23) h18 (r1 h 1 21 h20 h22
              h23)
          · have h17 := r1 h 5 17 h12 h22 h27; cases h2 : natAt w 2
            · have h19 := b0 h 13 19 h4 h17 h2
              exact cq h 1 h2 (r1 h 12 3 h19 (b3 h 13 15 h4 h17 h2) h27) h4 (r0 h 7 5 h12 h19 (b0 h
                2 26 h0 h2 h4))
            · have h20 := r0 h 10 20 h2 h12 h22; have h24 := b1 h 4 24 h20 h0 h4
              have h18 := r1 h 6 18 h12 h24 h2
              exact cq h 1 (b0 h 8 9 h17 h25 (r3 h 3 5 h24 h27 h2)) (b2 h 10 10 h18 h0 h20) (b1 h 7
                11 h4 h18 h25) h12
        · have h17 := r0 h 5 17 h22 h27 h4; have h9 := r3 h 5 9 h22 h27 h4
          have h1 := b0 h 8 1 h9 h17 h25; have h5 := b3 h 8 5 h9 h17 h25
          have h3 := r2 h 2 3 h27 h1 h5
          exact cq h 8 h0 (r1 h 7 8 h1 (b3 h 6 15 h25 h3 h9) h22) (r2 h 11 16 h22 h5 h27) (r1 h 5
            24 (b0 h 6 19 h25 h3 h9) h1 (b2 h 3 6 h0 h3 h9))
    · cases h12 : natAt w 12
      · cases h8 : natAt w 8
        · have h4 := b1 h 4 4 h0 h8 h12; have h24 := b2 h 12 24 h0 h12 h8
          have h26 := r2 h 1 26 h24 h25 h27; have h18 := b2 h 10 18 h26 h8 h0
          have h21 := r1 h 3 21 h18 h24 h27; have h11 := r1 h 7 11 h4 h18 h25
          exact cq h 1 (b2 h 9 2 h12 h21 h11) (b2 h 5 3 h21 h26 h8) h4 (b3 h 11 5 h0 h11 (r2 h 2 22
            h18 (b1 h 8 20 h12 h0 h8) h24))
        · cases h6 : natAt w 6
          · have h18 := b3 h 6 18 h0 h6 h12; have h9 := r0 h 9 9 h18 h27 h8
            have h17 := r3 h 9 17 h18 h27 h8
            exact cq h 8 (b3 h 3 15 h6 h9 h12) (b1 h 11 23 h12 h6 h17) (b1 h 3 3 h0 h6 h9) (b3 h 11
              11 h6 h17 h0)
          · cases h4 : natAt w 4
            · have h16 := b1 h 12 16 h4 h0 h12
              exact cq h 13 (r3 h 9 15 h16 h25 h6) h0 (r1 h 7 13 h6 (b2 h 8 20 h4 h12 h0) h27) (r2
                h 10 26 h6 h16 h8)
            · have h20 := b2 h 10 20 h0 (r3 h 2 10 h4 h6 h8) (r0 h 2 2 h4 h6 h8)
              exact cq h 12 (r3 h 12 16 h8 h20 h4) h0 h12 (r0 h 12 24 h8 h20 h4)
      · have h14 := r0 h 13 14 h27 h12 h25; have h10 := r3 h 13 10 h27 h12 h25
        cases h2 : natAt w 2
        · have h24 := r0 h 1 24 h25 (b2 h 12 26 h2 h14 h10) h27
          have h13 := r1 h 7 13 (b1 h 4 6 h2 h10 h14) (b2 h 10 20 h0 h10 h2) h27
          exact cq h 8 (b0 h 11 19 h2 h13 h24) h27 (b3 h 11 7 h2 h13 h24) (b1 h 13 15 h2 h0 h13)
        · have h7 := r2 h 5 7 h25 h2 h12; have h21 := b3 h 7 21 h0 h7 h14
          have h3 := r0 h 9 3 h12 h21 h2; have h11 := r3 h 9 11 h12 h21 h2
          exact cq h 2 (b3 h 4 15 h3 h7 h11) (b2 h 7 17 h3 h10 (r1 h 3 24 h21 h27 h2)) (b3 h 8 19
            (r1 h 2 23 h21 h25 h27) h3 h11) h21

/-- `ZMod 29` (prime modulus `M = 29`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_twentyNine_two_four :
    ZMod.IsCyclicArithProgRamsey 29 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h28 ↦ by
    cases h27 : natAt w 27
    · cases h25 : natAt w 25
      · have h23 := b0 h 2 23 h25 h27 h0; have h2 := b3 h 2 2 h25 h27 h0; cases h9 : natAt w 9
        · have h18 := b2 h 9 18 h0 h9 h27; have h4 := r3 h 5 4 h18 h23 h28
          have h10 := r2 h 8 10 h23 h2 h18
          exact cq h 1 (b3 h 6 16 h27 h4 h10) (b1 h 8 17 h9 h25 h4) h18 (b1 h 10 19 h9 h0 h10)
        · have h4 := r2 h 5 4 h23 h28 h9; have h16 := r2 h 7 16 h2 h9 h23
          exact cq h 1 (b1 h 9 7 h27 h16 h25) (b3 h 4 8 h25 h0 h4) h9 (b2 h 6 10 h27 h4 h16)
      · cases h2 : natAt w 2
        · have h4 := b3 h 2 4 h27 h0 h2; cases h9 : natAt w 9
          · have h18 := b2 h 9 18 h0 h9 h27; have h23 := r1 h 5 23 h18 h28 h4
            exact cq h 1 (b2 h 7 16 h2 h9 h23) (b1 h 6 17 (r1 h 7 11 h4 h18 h25) h23 h0) h18 (b0 h
              4 19 h23 h27 h2)
          · have h23 := r0 h 5 23 h28 h4 h9; have h12 := r1 h 13 12 h28 h25 h9
            exact cq h 1 (b2 h 9 3 (r3 h 5 14 h28 h4 h9) h23 h12) h4 (b0 h 12 5 (r1 h 8 17 h9 h25
              h4) h0 h12) (b3 h 4 6 h23 h27 h2)
        · have h22 := r0 h 3 22 h25 h28 h2; have h5 := r3 h 3 5 h25 h28 h2
          have h17 := b2 h 12 17 h22 h5 h0; have h10 := b1 h 12 10 h27 h22 h5
          have h3 := r1 h 7 3 h25 h10 h17; have h6 := r0 h 11 6 h17 h28 h10
          exact cq h 1 (b1 h 14 7 h22 (r3 h 11 21 h17 h28 h10) h6) (b3 h 5 8 h22 h27 h3) (b3 h 3 9
            h0 h3 h6) h10
    · cases h13 : natAt w 13
      · cases h26 : natAt w 26
        · have h10 := b3 h 13 10 h0 h13 h26; have h16 := b0 h 13 16 h0 h13 h26
          have h22 := r2 h 6 22 h10 h16 h28; have h4 := r1 h 6 4 h27 h10 h16
          have h2 := b3 h 9 2 h4 h13 h22; have h24 := b0 h 9 24 h4 h13 h22
          exact cq h 3 h0 (r2 h 8 3 h16 h24 (b1 h 11 11 h0 h22 h4)) (r2 h 4 6 h27 h2 h10) (r2 h 7 9
            h24 h2 h16)
        · have h25 := r0 h 1 25 h26 h27 h28; cases h7 : natAt w 7
          · have h18 := b2 h 11 18 h25 h7 h0; have h8 := r1 h 10 8 h27 h18 h28
            exact cq h 1 h18 (b2 h 6 19 h7 h13 h25) (b3 h 12 20 h13 h25 h8) (b1 h 8 21 h13 h0 h8)
          · have h21 := b2 h 4 21 h13 (r2 h 10 17 h26 h7 h27) h25; have h2 := r2 h 5 2 h21 h26 h7
            have h14 := r1 h 7 14 h7 h21 h28; have h8 := b2 h 6 8 h25 h2 h14
            exact cq h 4 (r0 h 9 10 (b1 h 6 19 h13 h25 h2) h28 h8) h14 (r2 h 10 18 h27 h8 h28) (r1
              h 14 22 h8 h7 h21)
      · have h14 := r0 h 14 14 h28 h13 h27; have h12 := r3 h 14 12 h28 h13 h27
        cases h3 : natAt w 3
        · have h23 := b1 h 9 23 h14 h3 h12; have h18 := r1 h 5 18 h13 h23 h28
          have h6 := b1 h 6 6 h0 h12 h18
          exact cq h 9 (r2 h 4 2 h23 h27 h6) (r2 h 12 11 (b2 h 2 16 h12 h14 h18) h28 h23) (r2 h 7
            20 h6 h13 h27) h0
        · have h8 := r2 h 5 8 h27 h3 h13; have h10 := b1 h 2 10 h8 h12 h14
          have h4 := b1 h 4 4 h0 h8 h12
          exact cq h 7 h0 (r1 h 3 7 h4 h10 h13) h14 (r0 h 6 21 h27 h4 h10)

/-- `ZMod 30` (modulus `M = 30`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_thirty_two_four :
    ZMod.IsCyclicArithProgRamsey 30 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h29 ↦ by
    cases h27 : natAt w 27
    · cases h24 : natAt w 24
      · have h21 := b0 h 3 21 h24 h27 h0; have h3 := b3 h 3 3 h24 h27 h0
        have h25 := r1 h 4 25 h21 h29 h3; cases h5 : natAt w 5
        · exact cq h 13 (b0 h 5 20 h25 h0 h5) h3 (b2 h 11 16 h24 h5 h27) h29
        · exact cq h 6 (r1 h 8 13 h5 h21 h29) (r2 h 14 19 h21 h5 h3) h25 (r1 h 2 1 h29 h3 h5)
      · cases h8 : natAt w 8
        · have h19 := b2 h 11 19 h27 h8 h0; have h14 := r0 h 5 14 h19 h24 h29
          have h4 := r3 h 5 4 h19 h24 h29; have h12 := b3 h 4 12 h0 h4 h8
          have h26 := b0 h 4 26 h0 h4 h8; have h22 := b1 h 8 22 h14 h0 h8
          have h28 := r3 h 2 28 h22 h24 h26
          exact cq h 1 (b1 h 7 21 h14 h28 (r0 h 7 5 h12 h19 h26)) h22 (b0 h 5 23 h28 (r3 h 7 3 h12
            h19 h26) h8) h24
        · cases h18 : natAt w 18
          · have h9 := b1 h 9 9 h0 h18 h27; have h4 := r2 h 5 4 h24 h29 h9
            have h11 := b2 h 7 11 h27 h4 h18; have h20 := r1 h 9 20 h11 h29 h8
            have h26 := b2 h 8 26 (r2 h 1 10 h8 h9 h11) h18 h4; have h2 := b3 h 14 2 h20 h4 h18
            exact cq h 1 (r3 h 6 14 h26 h2 h8) (r3 h 2 15 h9 h11 (b0 h 7 13 h20 h27 h4)) (r1 h 8 16
              h8 h24 h2) (r2 h 9 17 h29 h8 h26)
          · cases h6 : natAt w 6
            · have h3 := b2 h 3 3 h27 h0 h6; have h13 := r2 h 5 13 h3 h8 h18
              have h20 := b2 h 7 20 h6 h13 h27; have h17 := r3 h 9 17 h20 h29 h8
              exact cq h 1 (b0 h 5 1 h6 (r0 h 9 11 h20 h29 h8) (r2 h 13 16 h20 h3 h29)) (b3 h 5 2
                h17 (r2 h 2 22 h18 h20 h24) h27) h3 (b0 h 13 4 h17 h0 h13)
            · have h12 := r1 h 6 12 h6 h18 h24; have h22 := r2 h 14 22 h24 h8 h6
              have h17 := b1 h 5 17 h12 h22 h27
              exact cq h 5 h24 h29 (b3 h 4 4 h22 (r3 h 9 26 h29 h8 h17) h0) (b0 h 11 9 (r0 h 9 20
                h29 h8 h17) (r2 h 7 1 h17 h24 h8) h12)
    · cases h13 : natAt w 13
      · cases h26 : natAt w 26
        · have h9 := b3 h 13 9 h0 h13 h26; have h17 := b0 h 13 17 h0 h13 h26; cases h2 : natAt w 2
          · have h28 := b1 h 2 28 h26 h0 h2
            exact cq h 5 h29 (b2 h 2 4 h0 h2 (r0 h 11 6 h17 h28 h9)) h9 (b0 h 6 14 (r3 h 11 20 h17
              h28 h9) h26 h2)
          · have h22 := r1 h 5 22 h17 h27 h2; have h4 := b3 h 4 4 h22 h26 h0
            exact cq h 2 (r0 h 14 20 h4 (b0 h 4 18 h22 h26 h0) h2) h22 (r0 h 5 24 h29 h4 h9) h26
        · have h28 := r2 h 1 28 h26 h27 h29; cases h23 : natAt w 23
          · have h18 := b1 h 5 18 h13 h23 h28; have h7 := r1 h 11 7 h26 h18 h29
            have h16 := b0 h 7 16 h23 h0 h7; have h14 := b3 h 7 14 h23 h0 h7
            exact cq h 11 (r3 h 2 20 h14 h16 h18) (r1 h 13 1 h18 h14 h27) (r0 h 2 12 h14 h16 h18)
              h23
          · exact cq h 11 h23 (b3 h 2 4 h28 h0 (r3 h 3 2 h23 h26 h29)) (b0 h 5 15 (r0 h 3 20 h23
              h26 h29) (r1 h 2 25 h23 h27 h29) h0) h26
      · have h15 := r0 h 14 15 h29 h13 h27; have h11 := r3 h 14 11 h29 h13 h27
        cases h23 : natAt w 23
        · have h19 := b2 h 4 19 h11 h15 h23; have h10 := b2 h 5 10 h0 (r2 h 8 5 h19 h27 h13) h15
          have h7 := b3 h 7 7 (r2 h 3 16 h10 h13 h19) h23 h0
          exact cq h 3 (r3 h 6 25 h7 h13 h19) (r2 h 9 28 h10 h19 h7) (r0 h 6 1 h7 h13 h19) (r0 h 3
            4 h7 h10 h13)
        · have h25 := r1 h 2 25 h23 h27 h29; have h20 := b1 h 5 20 h15 h25 h0
          have h4 := r3 h 7 4 h13 h20 h27
          exact cq h 5 (b3 h 4 8 (r2 h 3 26 h20 h23 h29) h0 h4) h13 (b2 h 7 18 h4 h11 h25) h23

/-- `ZMod 31` (prime modulus `M = 31`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_thirtyOne_two_four :
    ZMod.IsCyclicArithProgRamsey 31 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h30 ↦ by
    cases h28 : natAt w 28
    · cases h25 : natAt w 25
      · have h22 := b0 h 3 22 h25 h28 h0; have h3 := b3 h 3 3 h25 h28 h0
        have h26 := r1 h 4 26 h22 h30 h3; have h27 := b2 h 1 27 h25 h26 h28
        have h15 := r2 h 12 15 h22 h3 h27; have h2 := r2 h 3 2 h27 h30 (b1 h 10 5 h26 h15 h25)
        exact cq h 7 (b0 h 13 20 h2 h15 h28) h27 h3 (b3 h 13 10 h2 h15 h28)
      · cases h14 : natAt w 14
        · have h17 := b0 h 14 17 h0 h14 h28; have h12 := r2 h 13 12 h17 h30 h25
          have h20 := b1 h 8 20 h12 h28 (r1 h 6 5 h30 (b3 h 14 11 h0 h14 h28) h17)
          exact cq h 4 (b1 h 1 13 h12 h14 (r0 h 5 15 h20 h25 h30)) h17 (b1 h 7 21 h14 h28 (r3 h 5 4
            h20 h25 h30)) h25
        · cases h3 : natAt w 3
          · have h6 := b3 h 3 6 h28 h0 h3; have h22 := r2 h 8 22 h6 h14 h30
            have h16 := b0 h 6 16 h22 h28 h3
            exact cq h 13 (r2 h 7 23 (b3 h 6 9 h22 h28 h3) h16 h30) (r2 h 11 5 h14 h25 h16) (r2 h
              12 18 h25 h6 h30) h0
          · have h5 := r3 h 11 5 h3 h14 h25; have h23 := r0 h 11 23 h3 h14 h25
            have h18 := b2 h 13 18 h23 h5 h0; have h10 := b1 h 13 10 h28 h23 h5
            have h22 := r3 h 4 22 h10 h14 h18; have h2 := r1 h 8 2 h25 h10 h18
            exact cq h 1 (b1 h 14 9 (r2 h 8 26 h10 h18 h3) h23 (r0 h 4 6 h10 h14 h18)) h10 (b1 h 11
              11 h0 h22 h2) (b2 h 10 12 h23 h2 h22)
    · cases h26 : natAt w 26
      · cases h5 : natAt w 5
        · have h21 := b0 h 5 21 h26 h0 h5; have h10 := b3 h 5 10 h26 h0 h5
          have h19 := r0 h 11 19 h30 h10 h21; have h12 := b1 h 7 12 h5 h19 h26
          exact cq h 1 h0 (r3 h 11 1 h30 h10 h21) (r1 h 5 2 h28 (b1 h 12 7 h26 h19 h0) h12) (r0 h 9
            3 h12 h21 h30)
        · cases h8 : natAt w 8
          · have h13 := b1 h 13 13 h0 h26 h8; have h20 := r0 h 8 20 h28 h5 h13
            have h21 := r3 h 8 21 h28 h5 h13; have h16 := b0 h 5 16 h21 h26 h0
            have h10 := b2 h 10 10 h21 h0 h20
            exact cq h 1 (r3 h 3 19 h10 h13 h16) h20 h21 (r2 h 6 22 h10 h16 h28)
          · have h2 := r1 h 3 2 h30 h5 h8; have h19 := r2 h 11 19 h28 h8 h30
            have h9 := b3 h 7 9 h19 h26 h2
            exact cq h 1 h0 (r1 h 4 1 h28 h5 h9) h2 (r0 h 2 3 h5 (b1 h 12 7 h26 h19 h0) h9)
      · have h24 := r0 h 2 24 h26 h28 h30; have h1 := r3 h 2 1 h26 h28 h30; cases h6 : natAt w 6
        · have h19 := b2 h 13 19 h24 h6 h1; have h8 := r1 h 11 8 h28 h19 h30
          have h16 := b2 h 8 16 h0 h8 h24; have h2 := r1 h 14 2 h19 h16 h30
          exact cq h 1 (r2 h 10 5 h16 h26 (b1 h 9 15 h6 h24 h2)) h6 (r3 h 4 7 h26 h30 (b3 h 1 3 h0
            h1 h2)) h8
        · have h17 := r2 h 11 17 h26 h6 h28
          exact cq h 1 h0 h1 (r1 h 7 2 h26 (b2 h 8 9 h24 h1 h17) (b2 h 15 16 h17 h1 h0)) (r2 h 4 3
            h26 h30 (b3 h 7 7 h17 h24 h0))

/-- `ZMod 32` (modulus `M = 32`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_thirtyTwo_two_four :
    ZMod.IsCyclicArithProgRamsey 32 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h31 ↦ by
    cases h29 : natAt w 29
    · cases h3 : natAt w 3
      · have h26 := b0 h 3 26 h29 h0 h3; have h6 := b3 h 3 6 h29 h0 h3; cases h16 : natAt w 16
        · have h10 := b3 h 13 10 h3 h16 h29; have h22 := b0 h 13 22 h3 h16 h29
          cases h8 : natAt w 8
          · have h24 := b3 h 8 24 h0 h8 h16
            exact cq h 12 h16 (r3 h 2 28 h22 h24 h26) h8 (r0 h 2 20 h22 h24 h26)
          · have h17 := r3 h 9 17 h22 h31 h8; have h23 := b1 h 6 23 h17 h29 h3
            have h24 := b2 h 12 24 h0 (r3 h 2 12 h6 h8 h10) (r0 h 2 4 h6 h8 h10)
            exact cq h 4 (r0 h 9 13 h22 h31 h8) h17 (r0 h 1 21 h22 h23 h24) (r3 h 1 25 h22 h23 h24)
        · have h21 := r1 h 5 21 h16 h26 h31; have h28 := r0 h 10 28 h6 h16 h26
          have h14 := b0 h 7 14 h21 h28 h3
          exact cq h 1 h0 (r0 h 15 1 h16 h31 h14) (r0 h 4 2 h6 (b3 h 7 10 h21 h28 h3) h14) h3
      · cases h17 : natAt w 17
        · cases h7 : natAt w 7
          · have h19 := b0 h 10 19 h29 h7 h17; have h27 := b3 h 10 27 h29 h7 h17
            exact cq h 6 (r1 h 8 11 h3 h19 h27) h17 (r1 h 4 23 h19 h27 h31) h29
          · have h11 := r3 h 4 11 h31 h3 h7; have h15 := r1 h 8 15 h7 (b2 h 6 23 h11 h17 h29) h31
            exact cq h 2 (b0 h 14 1 h15 h29 h11) h3 (b2 h 10 5 h17 (r0 h 4 27 h31 h3 h7) h15) h7
        · have h21 := r0 h 14 21 h3 h17 h31; have h5 := b0 h 8 5 (r3 h 14 13 h3 h17 h31) h21 h29
          have h1 := r1 h 2 1 h31 h3 h5
          exact cq h 10 h5 (b1 h 14 15 h1 h29 (r2 h 6 11 h31 h5 h17)) (b1 h 4 25 h21 h29 h1) h3
    · cases h27 : natAt w 27
      · cases h22 : natAt w 22
        · have h17 := b0 h 5 17 h22 h27 h0; have h5 := b3 h 5 5 h22 h27 h0
          have h11 := r2 h 6 11 h31 h5 h17; have h1 := b3 h 11 1 h0 h11 h22
          exact cq h 13 (r3 h 12 9 h5 h17 h29) h22 (r3 h 2 3 h29 h31 h1) (r2 h 15 16 (b1 h 7 18 h11
            (r0 h 12 25 h5 h17 h29) h0) h1 h31)
        · cases h4 : natAt w 4
          · cases h8 : natAt w 8
            · have h28 := b0 h 4 28 h0 h4 h8; have h30 := r2 h 1 30 h28 h29 h31
              exact cq h 2 h29 h31 (b2 h 3 1 h27 h30 h4) (b2 h 5 3 (r1 h 3 25 h22 h28 h31) h30 h8)
            · have h15 := r1 h 7 15 h8 h22 h29; have h17 := r3 h 9 17 h22 h31 h8
              exact cq h 3 (b0 h 15 2 h17 h0 h15) (b2 h 10 5 h17 h27 h15) h8 (b0 h 2 11 (r0 h 9 13
                h22 h31 h8) h15 h17)
          · have h15 := r0 h 7 15 h22 h29 h4; have h11 := r3 h 7 11 h22 h29 h4
            have h13 := r1 h 9 13 h4 h22 h31; have h9 := b0 h 2 9 h11 h13 h15
            have h17 := b3 h 2 17 h11 h13 h15
            exact cq h 3 (r0 h 12 5 h17 h29 h9) (r2 h 9 8 h22 h31 h17) h11 (r3 h 5 14 h31 h4 h9)
      · have h25 := r0 h 2 25 h27 h29 h31; have h1 := r3 h 2 1 h27 h29 h31; cases h9 : natAt w 9
        · have h17 := b2 h 8 17 h1 h9 h25; have h13 := r2 h 14 13 h17 h31 h27
          exact cq h 6 h31 (b1 h 4 5 h1 h9 h13) (b2 h 2 11 (r1 h 10 7 h29 h17 h27) h9 h13) h17
        · have h13 := r1 h 14 13 h31 h27 h9; have h7 := b1 h 6 7 h1 h13 (r2 h 10 19 h31 h9 h29)
          have h5 := b3 h 12 5 h1 h13 h25
          exact cq h 2 (r3 h 2 11 h5 h7 h9) h13 (r1 h 6 15 h9 (b0 h 12 21 h1 h13 h25) h27) (r1 h 10
            17 h7 h27 h5)

/-- `ZMod 34` (modulus `M = 34`) is cyclic progression-Ramsey for `2` colors and
`4`-term arithmetic progressions. -/
theorem isCyclicArithProgRamsey_thirtyFour_two_four :
    ZMod.IsCyclicArithProgRamsey 34 (fun _ : Fin 2 ↦ 4) :=
  isCyclicArithProgRamsey_of_boundary (by omega) fun {w} h h0 h33 ↦ by
    cases h31 : natAt w 31
    · cases h3 : natAt w 3
      · have h28 := b0 h 3 28 h31 h0 h3; have h6 := b3 h 3 6 h31 h0 h3; cases h17 : natAt w 17
        · have h11 := b3 h 14 11 h3 h17 h31; have h23 := b0 h 14 23 h3 h17 h31
          have h21 := r0 h 12 21 h33 h11 h23; have h19 := b1 h 16 19 h3 (r3 h 12 1 h33 h11 h23) h17
          exact cq h 6 h3 (r2 h 10 9 h23 h33 h19) (r2 h 4 15 (b2 h 10 7 h21 h31 h17) h11 h19) h21
        · have h5 := r3 h 11 5 h6 h17 h28; have h29 := r0 h 11 29 h6 h17 h28
          have h24 := b0 h 5 24 h29 h0 h5; have h15 := r1 h 9 15 h6 h24 h33
          have h8 := r2 h 9 8 h24 h33 h17
          exact cq h 1 (b2 h 13 21 h29 h8 h0) (b2 h 7 22 h8 h15 h29) (b1 h 8 23 h15 h31 h5) h24
      · cases h7 : natAt w 7
        · cases h25 : natAt w 25
          · have h28 := b1 h 3 28 h25 h31 h0; have h16 := b1 h 9 16 h7 h25 h0; cases h5 : natAt w 5
            · have h23 := b2 h 16 23 h25 h7 h5
              exact cq h 8 h31 h5 (r1 h 10 13 h3 h23 h33) (r0 h 12 21 h33 (b1 h 14 11 h31 h25 h5)
                h23)
            · exact cq h 10 h31 h7 (r0 h 11 17 h28 h5 h16) (r3 h 11 27 h28 h5 h16)
          · have h29 := r1 h 4 29 h25 h33 h3; have h5 := r1 h 14 5 h25 (b2 h 12 19 h29 h7 h31) h33
            exact cq h 7 h3 (b3 h 5 10 h29 h0 h5) (b1 h 12 17 h5 h29 h7) (b0 h 5 24 h29 h0 h5)
        · have h29 := r0 h 4 29 h33 h3 h7; have h11 := r3 h 4 11 h33 h3 h7
          have h23 := r2 h 10 23 h3 (b1 h 16 13 h31 h29 h11) h33
          exact cq h 5 h7 (b0 h 11 12 h23 h0 h11) (b1 h 6 17 h11 h23 h29) (b3 h 11 22 h23 h0 h11)
    · cases h29 : natAt w 29
      · cases h5 : natAt w 5
        · have h17 := r1 h 7 17 (b3 h 5 10 h29 h0 h5) (b0 h 5 24 h29 h0 h5) h31
          have h13 := r1 h 14 13 h33 (b0 h 12 27 h5 h17 h29) (b3 h 12 7 h5 h17 h29)
          exact cq h 12 h31 (b1 h 4 9 h5 h13 h17) (b2 h 8 21 h5 h13 h29) h33
        · cases h21 : natAt w 21
          · have h2 := r1 h 3 2 h33 h5 (b1 h 13 8 h29 h21 h0); cases h1 : natAt w 1
            · have h15 := b2 h 14 15 h21 h1 h29
              exact cq h 4 (r2 h 6 9 h31 (b3 h 1 3 h0 h1 h2) h15) (r3 h 16 13 h33 h15 h31) (r0 h 16
                17 h33 h15 h31) h21
            · have h3 := r3 h 2 3 h31 h33 h1; have h9 := r3 h 4 9 h31 h1 h5
              exact cq h 5 h1 (b2 h 3 6 h0 h3 h9) (b3 h 8 11 h21 h29 h3) (b3 h 7 16 h29 h2 h9)
          · have h27 := r1 h 6 27 h21 h33 h5; have h11 := b2 h 16 11 (r2 h 8 13 h31 h5 h21) h29 h27
            exact cq h 2 (r3 h 12 23 h21 h33 h11) (r2 h 14 25 h31 h11 h5) h27 h29
      · have h27 := r0 h 2 27 h29 h31 h33; have h1 := r3 h 2 1 h29 h31 h33; cases h7 : natAt w 7
        · exact cq h 9 h0 (r1 h 12 9 h31 (b2 h 14 21 h27 h7 h1) h33) (r0 h 15 18 h33 (b3 h 7 14 h27
            h0 h7) h29) h27
        · have h3 := r2 h 4 3 h29 h33 h7; have h19 := r2 h 12 19 h29 h7 h31
          exact cq h 10 (b1 h 8 11 h3 h19 h27) (b0 h 16 21 h3 h19 h1) h31 h7

end UnsatSweepUpper

/-! ### 2. Evaluation of `W_c(4, 2) = 34`, modulus classification, and prime nonexistence -/

section Classification

/-- Exact `2`-color `4`-term cyclic van der Waerden number: `W_c(2, 4) = 34`
(`W_c(4, 2) = 34` in the `(k, r)` argument convention of the source paper). -/
@[simp] theorem cyclicVanDerWaerden_two_four : Nat.cyclicVanDerWaerden 2 4 = 34 := by
  apply le_antisymm
  · refine (Nat.cyclicVanDerWaerden_le_iff_of_two_le (by omega) (by omega)).mpr fun M hM ↦ ?_
    rcases eq_or_lt_of_le hM with rfl | h35
    · exact isCyclicArithProgRamsey_thirtyFour_two_four
    · exact Nat.isArithProgRamsey_thirtyFive_two_four.isCyclicArithProgRamsey h35
  · have hgt : 33 < Nat.cyclicVanDerWaerden 2 4 :=
      (Nat.lt_cyclicVanDerWaerden_iff_of_two_le (by omega) (by omega)).mpr
        ⟨33, le_rfl, not_isCyclicArithProgRamsey_thirtyThree_two_four⟩
    omega

/-- Cyclic van der Waerden number `W_c(k, r)` in the `(k, r)` argument convention of the source
paper (progression length `k`, `r` colors), equal to `Nat.cyclicVanDerWaerden r k`. -/
noncomputable abbrev cyclicVanDerWaerdenPaper (k r : ℕ) : ℕ := Nat.cyclicVanDerWaerden r k

/-- Exact cyclic van der Waerden number `W_c(4, 2) = 34` in the `(k, r)` argument convention of
the source paper. -/
theorem cyclicVanDerWaerdenPaper_four_two : cyclicVanDerWaerdenPaper 4 2 = 34 :=
  cyclicVanDerWaerden_two_four

/-- Complete classification of `2`-color `4`-term cyclic arithmetic progression Ramsey moduli
`M ≥ 1`: every `2`-coloring of `ZMod M` contains a monochromatic non-degenerate `4`-AP if and only
if `13 ≤ M` and `M ∉ {14, 15, 18, 21, 22, 33}`. -/
theorem isCyclicArithProgRamsey_four_two_iff_modulus {M : ℕ} (hM : 1 ≤ M) :
    ZMod.IsCyclicArithProgRamsey M (fun _ : Fin 2 ↦ 4) ↔
      13 ≤ M ∧ M ≠ 14 ∧ M ≠ 15 ∧ M ≠ 18 ∧ M ≠ 21 ∧ M ≠ 22 ∧ M ≠ 33 := by
  by_cases h12 : M ≤ 12
  · exact iff_of_false (not_isCyclicArithProgRamsey_of_le_twelve hM h12) (by omega)
  · by_cases h34 : 34 ≤ M
    · have hram : ZMod.IsCyclicArithProgRamsey M (fun _ : Fin 2 ↦ 4) :=
        Nat.isCyclicArithProgRamsey_of_cyclicVanDerWaerden_le
          (by simpa [cyclicVanDerWaerden_two_four] using h34)
      exact iff_of_true hram (by omega)
    · rcases (by omega : M = 13 ∨ M = 14 ∨ M = 15 ∨ M = 16 ∨ M = 17 ∨ M = 18 ∨ M = 19 ∨
          M = 20 ∨ M = 21 ∨ M = 22 ∨ M = 23 ∨ M = 24 ∨ M = 25 ∨ M = 26 ∨ M = 27 ∨
          M = 28 ∨ M = 29 ∨ M = 30 ∨ M = 31 ∨ M = 32 ∨ M = 33) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact iff_of_true isCyclicArithProgRamsey_thirteen_two_four (by omega)
      · exact iff_of_false not_isCyclicArithProgRamsey_fourteen_two_four (by omega)
      · exact iff_of_false not_isCyclicArithProgRamsey_fifteen_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_sixteen_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_seventeen_two_four (by omega)
      · exact iff_of_false not_isCyclicArithProgRamsey_eighteen_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_nineteen_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_twenty_two_four (by omega)
      · exact iff_of_false not_isCyclicArithProgRamsey_twentyOne_two_four (by omega)
      · exact iff_of_false not_isCyclicArithProgRamsey_twentyTwo_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_twentyThree_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_twentyFour_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_twentyFive_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_twentySix_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_twentySeven_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_twentyEight_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_twentyNine_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_thirty_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_thirtyOne_two_four (by omega)
      · exact iff_of_true isCyclicArithProgRamsey_thirtyTwo_two_four (by omega)
      · exact iff_of_false not_isCyclicArithProgRamsey_thirtyThree_two_four (by omega)

/-- Complete satisfiability classification for `AvoidsNondegFourAP` on `ZMod M` (`1 ≤ M`): a
`2`-coloring avoiding monochromatic non-degenerate `4`-APs exists if and only if `M ≤ 12` or
`M ∈ {14, 15, 18, 21, 22, 33}`. -/
theorem exists_avoidsNondegFourAP_iff_modulus {M : ℕ} (hM : 1 ≤ M) :
    (∃ w : ZMod M → Bool, AvoidsNondegFourAP w) ↔
      M ≤ 12 ∨ M = 14 ∨ M = 15 ∨ M = 18 ∨ M = 21 ∨ M = 22 ∨ M = 33 := by
  rw [← not_isCyclicArithProgRamsey_four_two_iff, isCyclicArithProgRamsey_four_two_iff_modulus hM]
  omega

/-- For every prime `p ≥ 13`, no `2`-coloring `w : ZMod p → Bool` avoids monochromatic
non-degenerate `4`-term arithmetic progressions. -/
theorem not_exists_avoidsNondegFourAP_of_prime_ge_thirteen {p : ℕ} (hp : p.Prime)
    (hp13 : 13 ≤ p) : ¬ ∃ w : ZMod p → Bool, AvoidsNondegFourAP w := by
  rw [← isCyclicArithProgRamsey_four_two_iff, isCyclicArithProgRamsey_four_two_iff_modulus hp.pos]
  refine ⟨hp13, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hp (by decide)

/-- For every prime `p ≥ 13`, no `2`-coloring `w : ZMod p → Bool` avoids monochromatic `4`-term
arithmetic progressions of nonzero step. -/
theorem not_exists_avoidsNonzeroFourAP_of_prime_ge_thirteen {p : ℕ} (hp : p.Prime)
    (hp13 : 13 ≤ p) : ¬ ∃ w : ZMod p → Bool, AvoidsNonzeroFourAP w :=
  fun ⟨w, hw⟩ ↦
    not_exists_avoidsNondegFourAP_of_prime_ge_thirteen hp hp13 ⟨w, hw.avoidsNondegFourAP⟩

/-- For every prime `p ≥ 13`, no global `2`-coloring `c : ℤ → Bool` (periodic or aperiodic) avoids
monochromatic `4`-term arithmetic progressions of steps not divisible by `p`. -/
theorem not_exists_avoidsMonoFourAPNondiv_of_prime_ge_thirteen {p : ℕ} (hp : p.Prime)
    (hp13 : 13 ≤ p) : ¬ ∃ c : ℤ → Bool, AvoidsMonoFourAPNondiv p c := by
  rintro ⟨c, hc⟩
  let g : Bool → Fin 2 := fun b ↦ if b then 1 else 0
  have hginj : Function.Injective g := by decide
  obtain ⟨i, a, d, hd, hu⟩ := Nat.hasMonoArithProg_iff.mp
    ((Nat.isArithProgRamsey_iff.mp Nat.isArithProgRamsey_thirtyFive_two_four)
      (fun x : Fin 35 ↦ g (c (x.1 : ℤ))))
  obtain ⟨_, h0⟩ := hu 0 (by omega)
  obtain ⟨_, h1⟩ := hu 1 (by omega)
  obtain ⟨_, h2⟩ := hu 2 (by omega)
  obtain ⟨ha3, h3⟩ := hu 3 (by omega)
  have hndvd : ¬ p ∣ d :=
    hp.coprime_iff_not_dvd.mp (Nat.coprime_of_lt_prime hd.ne' (by omega) hp)
  have hc01 : c (a : ℤ) = c ((a + d : ℕ) : ℤ) := by
    simpa using hginj (h0.trans h1.symm)
  have hc02 : c (a : ℤ) = c ((a + 2 * d : ℕ) : ℤ) := by
    simpa using hginj (h0.trans h2.symm)
  have hc03 : c (a : ℤ) = c ((a + 3 * d : ℕ) : ℤ) := by
    simpa using hginj (h0.trans h3.symm)
  have hmono : IsMonoFourAP c (a : ℤ) (d : ℤ) := by
    rw [isMonoFourAP_iff]
    exact ⟨by simpa [Nat.cast_add] using hc01,
      by simpa [Nat.cast_add, Nat.cast_mul] using hc02,
      by simpa [Nat.cast_add, Nat.cast_mul] using hc03⟩
  exact (avoidsMonoFourAPNondiv_iff_pos_step.mp hc) (a : ℤ) d hd hndvd hmono

end Classification

end Papers.arxiv_2509_14595
