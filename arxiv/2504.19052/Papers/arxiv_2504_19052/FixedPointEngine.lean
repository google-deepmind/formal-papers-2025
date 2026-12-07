module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On the Largest Prime factor
   of the k-generalized Pell numbers", arXiv:2504.19052 (v1), https://arxiv.org/abs/2504.19052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Papers.arxiv_2504_19052.SmartAndGuzman

/-!
# Binary Fixed-Point Interval Arithmetic, `atanh` Bounds, and Inhomogeneous Certificate Engine

This module implements the pure-`Nat` kernel-computable binary fixed-point interval arithmetic,
dyadic `atanh` Taylor-remainder bounds, fixed-point binary exponentiation enclosures, and the
inhomogeneous simultaneous-approximation multiplier certificate checker supporting the $k$-Pell
linear-form reductions of Herbert Batte, *On the Largest Prime factor of the $k$-generalized Pell
numbers* (`arXiv:2504.19052v1`).

## Main declarations

- `nat_shiftLeft_eq`, `nat_shiftRight_eq`, `nat_beq_eq_true`,
  `nat_beq_eq_false`, `nat_ble_eq_true`, `nat_add_eq`, `nat_sub_eq`,
  `nat_mul_eq`, `nat_div_eq`, `nat_pow_eq`: normalization lemmas rewriting pure-`Nat`
  kernel primitives (`Nat.shiftLeft`, `Nat.shiftRight`, `Nat.beq`, `Nat.ble`, `Nat.add`, `Nat.sub`,
  `Nat.mul`, `Nat.div`, `Nat.pow`) to standard arithmetic operators and relations.
- `twoPowNat`, `twoPowNat_def`, `twoPowNat_eq_pow`, `natOfWords`,
  `natOfWords_def`: exact powers of two and big-endian 64-bit limb assembly.
- `sqShLo`, `sqShLo_def`, `sqShHi`, `sqShHi_def`, `sqShLo_cast_le`,
  `le_sqShHi_cast`, `sqIterLo`, `sqIterLo_zero`, `sqIterLo_succ`,
  `sqIterHi`, `sqIterHi_zero`, `sqIterHi_succ`, `sqIterLo_le`,
  `le_sqIterHi`, `mul_shiftRight_le`, `le_mul_shiftRight_succ`: fixed-point squaring,
  iterated squaring, and shifted-product interval enclosures.
- `powFixedLo`, `powFixedLo_zero`, `powFixedLo_def`, `powFixedHi`,
  `powFixedHi_zero`, `powFixedHi_def`, `powFixedLo_le`, `le_powFixedHi`,
  `le_powFixedHi_of_lt_two_pow`: binary exponentiation in fixed-point arithmetic and certified
  lower and upper bounds on $r^e$.
- `atanhSumLo`, `atanhSumLo_def`, `atanhSumHi`, `atanhSumHi_def`,
  `atanhNatLo`, `atanhNatLo_def`, `atanhNatHi`, `atanhNatHi_def`,
  `atanhNatLo_le`, `le_atanhNatHi`: dyadic `atanh` partial-sum evaluators and certified
  enclosures for $\frac{1}{2}\log\frac{1+u}{1-u}$ derived from `Complex.LogBounds`.
- `checkInhomogCert`, `checkInhomogCert_def`, `le_abs_inhomog_of_checkInhomogCert`:
  pure-`Nat` inhomogeneous simultaneous-approximation multiplier checker and soundness theorem.

## Source correspondence

Supports Section 2.3 (Lemma 2.2) and Section 4 (equations (4.2)–(4.4)) of `arXiv:2504.19052v1`:
- Certified binary fixed-point power and logarithm primitives for $\alpha(k)$ and Machin-type prime
  logarithm enclosures (Section 4): `powFixedLo`, `powFixedHi`, `powFixedLo_le`,
  `le_powFixedHi`, `le_powFixedHi_of_lt_two_pow`, `atanhNatLo`, `atanhNatHi`,
  `atanhNatLo_le`, `le_atanhNatHi`.
- Certified inhomogeneous simultaneous-approximation lower bounds (Lemma 2.2,
  equations (4.2)–(4.4)): `checkInhomogCert`,
  `le_abs_inhomog_of_checkInhomogCert`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_19052

/-! ### Pure-`Nat` Binary Fixed-Point Primitives and Interval Bounds -/

/-- Rewrite `Nat.shiftLeft a b` as `a * 2 ^ b`. -/
theorem nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

/-- Rewrite `Nat.shiftRight a b` as `a / 2 ^ b`. -/
theorem nat_shiftRight_eq (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b :=
  Nat.shiftRight_eq_div_pow a b

/-- Equivalence between `Nat.beq a b = true` and `a = b`. -/
theorem nat_beq_eq_true (a b : ℕ) : (Nat.beq a b = true) ↔ a = b := Nat.beq_eq.to_iff

/-- Equivalence between `Nat.beq a b = false` and `a ≠ b`. -/
theorem nat_beq_eq_false (a b : ℕ) : (Nat.beq a b = false) ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

/-- Equivalence between `Nat.ble a b = true` and `a ≤ b`. -/
theorem nat_ble_eq_true (a b : ℕ) : (Nat.ble a b = true) ↔ a ≤ b := Nat.ble_eq.to_iff

/-- Rewrite `Nat.add a b` as `a + b`. -/
theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl

/-- Rewrite `Nat.sub a b` as `a - b`. -/
theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl

/-- Rewrite `Nat.mul a b` as `a * b`. -/
theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl

/-- Rewrite `Nat.div a b` as `a / b`. -/
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

/-- Rewrite `Nat.pow a b` as `a ^ b`. -/
theorem nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

/-- Exact power of two `2 ^ sh` computed via `Nat.shiftLeft 1 sh`. -/
@[expose] def twoPowNat (sh : ℕ) : ℕ := Nat.shiftLeft 1 sh

/-- Definitional formula for `twoPowNat`. -/
theorem twoPowNat_def (sh : ℕ) : twoPowNat sh = Nat.shiftLeft 1 sh := rfl

@[simp, grind =]
theorem twoPowNat_eq_pow (sh : ℕ) : twoPowNat sh = 2 ^ sh := by
  rw [twoPowNat_def, nat_shiftLeft_eq, one_mul]

/-- Assemble a natural number from big-endian 64-bit limbs. -/
@[expose] def natOfWords : List ℕ → ℕ :=
  List.foldl (fun acc w ↦ Nat.add (Nat.shiftLeft acc 64) w) 0

/-- Definitional formula for `natOfWords`. -/
theorem natOfWords_def :
    natOfWords = List.foldl (fun acc w ↦ Nat.add (Nat.shiftLeft acc 64) w) 0 :=
  rfl

/-- Fixed-point squaring lower bound `⌊x^2 / 2^sh⌋`. -/
@[expose] def sqShLo (sh x : ℕ) : ℕ := Nat.shiftRight (Nat.pow x 2) sh

/-- Fixed-point squaring upper bound `⌊x^2 / 2^sh⌋ + 1`. -/
@[expose] def sqShHi (sh x : ℕ) : ℕ := Nat.add (Nat.shiftRight (Nat.pow x 2) sh) 1

/-- Iterated fixed-point squaring lower bound (`w^(2^d)`). -/
@[expose] def sqIterLo (sh : ℕ) : ℕ → ℕ → ℕ
  | 0, w => w
  | Nat.succ d, w => sqIterLo sh d (sqShLo sh w)

/-- Iterated fixed-point squaring upper bound (`w^(2^d)`). -/
@[expose] def sqIterHi (sh : ℕ) : ℕ → ℕ → ℕ
  | 0, w => w
  | Nat.succ d, w => sqIterHi sh d (sqShHi sh w)

@[simp, grind =]
theorem sqIterLo_zero (sh w : ℕ) : sqIterLo sh 0 w = w := rfl

@[simp, grind =]
theorem sqIterLo_succ (sh d w : ℕ) : sqIterLo sh (d + 1) w = sqIterLo sh d (sqShLo sh w) := rfl

@[simp, grind =]
theorem sqIterHi_zero (sh w : ℕ) : sqIterHi sh 0 w = w := rfl

@[simp, grind =]
theorem sqIterHi_succ (sh d w : ℕ) : sqIterHi sh (d + 1) w = sqIterHi sh d (sqShHi sh w) := rfl

/-- Certified lower bound on $(x / 2^{\mathrm{sh}})^2$ produced by `sqShLo`. -/
theorem sqShLo_cast_le (sh x : ℕ) :
    ((sqShLo sh x : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ ((x : ℝ) / (2 : ℝ) ^ sh) ^ 2 := by
  rw [sqShLo, nat_shiftRight_eq, nat_pow_eq]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hnat : ((x ^ 2 / 2 ^ sh : ℕ) : ℝ) * (2 : ℝ) ^ sh ≤ (x : ℝ) ^ 2 := by
    exact_mod_cast Nat.div_mul_le_self (x ^ 2) (2 ^ sh)
  calc
    ((x ^ 2 / 2 ^ sh : ℕ) : ℝ) / (2 : ℝ) ^ sh
      ≤ ((x : ℝ) ^ 2 / (2 : ℝ) ^ sh) / (2 : ℝ) ^ sh :=
        div_le_div_of_nonneg_right ((le_div_iff₀ h2).mpr hnat) h2.le
    _ = ((x : ℝ) / (2 : ℝ) ^ sh) ^ 2 := by ring

/-- Certified strict upper bound on $(x / 2^{\mathrm{sh}})^2$ produced by `sqShHi`. -/
theorem le_sqShHi_cast (sh x : ℕ) :
    ((x : ℝ) / (2 : ℝ) ^ sh) ^ 2 < ((sqShHi sh x : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  rw [sqShHi, nat_add_eq, nat_shiftRight_eq, nat_pow_eq]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hnat : (x : ℝ) ^ 2 < (((x ^ 2 / 2 ^ sh : ℕ) : ℝ) + 1) * (2 : ℝ) ^ sh := by
    have h := Nat.lt_mul_div_succ (x ^ 2) (pow_pos (by decide : 0 < 2) sh)
    have hR : (x : ℝ) ^ 2 < (2 : ℝ) ^ sh * (((x ^ 2 / 2 ^ sh : ℕ) : ℝ) + 1) := by
      exact_mod_cast h
    linarith
  have hdiv : (x : ℝ) ^ 2 / (2 : ℝ) ^ sh < ((x ^ 2 / 2 ^ sh : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ h2).mpr hnat
  calc
    ((x : ℝ) / (2 : ℝ) ^ sh) ^ 2
      = ((x : ℝ) ^ 2 / (2 : ℝ) ^ sh) / (2 : ℝ) ^ sh := by ring
    _ < (((x ^ 2 / 2 ^ sh : ℕ) : ℝ) + 1) / (2 : ℝ) ^ sh := div_lt_div_of_pos_right hdiv h2
    _ = ((x ^ 2 / 2 ^ sh + 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh := by push_cast; rfl

/-- Certified lower bound on $r^{2^d}$ produced by `sqIterLo` when $0 \le r$ and
$w / 2^{\mathrm{sh}} \le r$. -/
theorem sqIterLo_le (sh d w : ℕ) {r : ℝ} (hr : 0 ≤ r) (hw : (w : ℝ) / (2 : ℝ) ^ sh ≤ r) :
    ((sqIterLo sh d w : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ r ^ (2 ^ d) := by
  induction d generalizing w r with
  | zero => simpa [sqIterLo] using hw
  | succ d ih =>
    rw [sqIterLo, pow_succ', pow_mul]
    exact ih (sqShLo sh w) (sq_nonneg r)
      ((sqShLo_cast_le sh w).trans (pow_le_pow_left₀ (by positivity) hw 2))

/-- Certified upper bound on $r^{2^d}$ produced by `sqIterHi` when
$0 \le r \le w / 2^{\mathrm{sh}}$. -/
theorem le_sqIterHi (sh d w : ℕ) {r : ℝ} (hr : 0 ≤ r) (hw : r ≤ (w : ℝ) / (2 : ℝ) ^ sh) :
    r ^ (2 ^ d) ≤ ((sqIterHi sh d w : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  induction d generalizing w r with
  | zero => simpa [sqIterHi] using hw
  | succ d ih =>
    rw [sqIterHi, pow_succ', pow_mul]
    exact ih (sqShHi sh w) (sq_nonneg r)
      ((pow_le_pow_left₀ hr hw 2).trans (le_sqShHi_cast sh w).le)

/-- Fixed-point power lower bound `(xLo / 2^sh)^e * 2^sh`. -/
@[expose] def powFixedLo (sh : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | Nat.succ fuel, e, xLo =>
    if Nat.beq e 0 then Nat.shiftLeft 1 sh
    else
      let h := powFixedLo sh fuel (Nat.shiftRight e 1) (sqShLo sh xLo)
      if Nat.beq (Nat.mod e 2) 0 then h
      else Nat.shiftRight (Nat.mul h xLo) sh

@[simp, grind =]
theorem powFixedLo_zero (sh e xLo : ℕ) : powFixedLo sh 0 e xLo = 0 := rfl

/-- Definitional formula for `powFixedLo`. -/
theorem powFixedLo_def (sh fuel e xLo : ℕ) :
    powFixedLo sh fuel e xLo =
      match fuel with
      | 0 => 0
      | fuel + 1 =>
        if Nat.beq e 0 then Nat.shiftLeft 1 sh
        else
          let h := powFixedLo sh fuel (Nat.shiftRight e 1) (sqShLo sh xLo)
          if Nat.beq (Nat.mod e 2) 0 then h
          else Nat.shiftRight (Nat.mul h xLo) sh := by
  cases fuel <;> rfl

/-- Fixed-point power upper bound `(xHi / 2^sh)^e * 2^sh`. -/
@[expose] def powFixedHi (sh : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.shiftLeft 1 sh
  | Nat.succ fuel, e, xHi =>
    if Nat.beq e 0 then Nat.shiftLeft 1 sh
    else
      let h := powFixedHi sh fuel (Nat.shiftRight e 1) (sqShHi sh xHi)
      if Nat.beq (Nat.mod e 2) 0 then h
      else Nat.add (Nat.shiftRight (Nat.mul h xHi) sh) 1

@[simp, grind =]
theorem powFixedHi_zero (sh e xHi : ℕ) : powFixedHi sh 0 e xHi = Nat.shiftLeft 1 sh := rfl

/-- Definitional formula for `powFixedHi`. -/
theorem powFixedHi_def (sh fuel e xHi : ℕ) :
    powFixedHi sh fuel e xHi =
      match fuel with
      | 0 => Nat.shiftLeft 1 sh
      | fuel + 1 =>
        if Nat.beq e 0 then Nat.shiftLeft 1 sh
        else
          let h := powFixedHi sh fuel (Nat.shiftRight e 1) (sqShHi sh xHi)
          if Nat.beq (Nat.mod e 2) 0 then h
          else Nat.add (Nat.shiftRight (Nat.mul h xHi) sh) 1 := by
  cases fuel <;> rfl

/-- Fixed-point product lower bound `⌊a * b / 2^sh⌋ / 2^sh ≤ (a / 2^sh) * (b / 2^sh)`. -/
theorem mul_shiftRight_le (sh a b : ℕ) :
    ((Nat.shiftRight (Nat.mul a b) sh : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤
      ((a : ℝ) / (2 : ℝ) ^ sh) * ((b : ℝ) / (2 : ℝ) ^ sh) := by
  rw [nat_shiftRight_eq, nat_mul_eq]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hnat : ((a * b / 2 ^ sh : ℕ) : ℝ) * (2 : ℝ) ^ sh ≤ (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a * b) (2 ^ sh)
  calc
    ((a * b / 2 ^ sh : ℕ) : ℝ) / (2 : ℝ) ^ sh
      ≤ ((a : ℝ) * (b : ℝ) / (2 : ℝ) ^ sh) / (2 : ℝ) ^ sh :=
        div_le_div_of_nonneg_right ((le_div_iff₀ h2).mpr hnat) h2.le
    _ = ((a : ℝ) / (2 : ℝ) ^ sh) * ((b : ℝ) / (2 : ℝ) ^ sh) := by ring

/-- Fixed-point product strict upper bound
`(a / 2^sh) * (b / 2^sh) < (⌊a * b / 2^sh⌋ + 1) / 2^sh`. -/
theorem le_mul_shiftRight_succ (sh a b : ℕ) :
    ((a : ℝ) / (2 : ℝ) ^ sh) * ((b : ℝ) / (2 : ℝ) ^ sh) <
      ((Nat.add (Nat.shiftRight (Nat.mul a b) sh) 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  rw [nat_add_eq, nat_shiftRight_eq, nat_mul_eq]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hnat : (a : ℝ) * (b : ℝ) < (((a * b / 2 ^ sh : ℕ) : ℝ) + 1) * (2 : ℝ) ^ sh := by
    have h := Nat.lt_mul_div_succ (a * b) (pow_pos (by decide : 0 < 2) sh)
    have hR : (a : ℝ) * (b : ℝ) < (2 : ℝ) ^ sh * (((a * b / 2 ^ sh : ℕ) : ℝ) + 1) := by
      exact_mod_cast h
    linarith
  have hdiv : (a : ℝ) * (b : ℝ) / (2 : ℝ) ^ sh < ((a * b / 2 ^ sh : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ h2).mpr hnat
  calc
    ((a : ℝ) / (2 : ℝ) ^ sh) * ((b : ℝ) / (2 : ℝ) ^ sh)
      = ((a : ℝ) * (b : ℝ) / (2 : ℝ) ^ sh) / (2 : ℝ) ^ sh := by ring
    _ < (((a * b / 2 ^ sh : ℕ) : ℝ) + 1) / (2 : ℝ) ^ sh := div_lt_div_of_pos_right hdiv h2
    _ = ((a * b / 2 ^ sh + 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh := by push_cast; rfl

/-- Certified lower bound on $r^e$ produced by `powFixedLo` when $0 \le r$ and
$x_{\mathrm{lo}} / 2^{\mathrm{sh}} \le r$. -/
theorem powFixedLo_le (sh fuel e xLo : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hx : (xLo : ℝ) / (2 : ℝ) ^ sh ≤ r) :
    ((powFixedLo sh fuel e xLo : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ r ^ e := by
  induction fuel generalizing e xLo r with
  | zero =>
    rw [powFixedLo_zero, Nat.cast_zero, zero_div]
    positivity
  | succ fuel ih =>
    rw [powFixedLo_def]
    by_cases he : e = 0
    · subst he
      have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
      have hb0 : Nat.beq 0 0 = true := (nat_beq_eq_true 0 0).mpr rfl
      simp only [hb0, ↓reduceIte, pow_zero]
      rw [nat_shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, div_self h2.ne']
    · have hbeq : Nat.beq e 0 = false := (nat_beq_eq_false e 0).mpr he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hx2 : ((sqShLo sh xLo : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ r ^ 2 :=
        (sqShLo_cast_le sh xLo).trans (pow_le_pow_left₀ (by positivity) hx 2)
      have hrec := ih (e / 2) (sqShLo sh xLo) (sq_nonneg r) hx2
      rw [nat_shiftRight_eq, pow_one]
      have he_eq : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      rcases Nat.mod_two_eq_zero_or_one e with hmod | hmod
      · have hb : Nat.beq (Nat.mod e 2) 0 = true := (nat_beq_eq_true _ _).mpr hmod
        simp only [hb, ↓reduceIte]
        calc
          ((powFixedLo sh fuel (e / 2) (sqShLo sh xLo) : ℕ) : ℝ) / (2 : ℝ) ^ sh
            ≤ (r ^ 2) ^ (e / 2) := hrec
          _ = r ^ (2 * (e / 2)) := by rw [← pow_mul]
          _ = r ^ e := by conv_rhs => rw [he_eq, hmod, add_zero]
      · have hb : Nat.beq (Nat.mod e 2) 0 = false :=
          (nat_beq_eq_false _ _).mpr (by change e % 2 ≠ 0; omega)
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        calc
          ((Nat.shiftRight (Nat.mul (powFixedLo sh fuel (e / 2) (sqShLo sh xLo)) xLo) sh : ℕ) : ℝ) /
              (2 : ℝ) ^ sh
            ≤ (((powFixedLo sh fuel (e / 2) (sqShLo sh xLo) : ℕ) : ℝ) / (2 : ℝ) ^ sh) *
                ((xLo : ℝ) / (2 : ℝ) ^ sh) := mul_shiftRight_le sh _ xLo
          _ ≤ (r ^ 2) ^ (e / 2) * r := mul_le_mul hrec hx (by positivity) (by positivity)
          _ = r ^ (2 * (e / 2) + 1) := by rw [← pow_mul, pow_succ]
          _ = r ^ e := by conv_rhs => rw [he_eq, hmod]

private lemma le_powFixedHi_aux (sh : ℕ) :
    ∀ (fuel e xHi : ℕ) {r : ℝ}, 0 ≤ r → (r ≤ 1 ∨ e < 2 ^ fuel) →
      r ≤ (xHi : ℝ) / (2 : ℝ) ^ sh →
        r ^ e ≤ ((powFixedHi sh fuel e xHi : ℕ) : ℝ) / (2 : ℝ) ^ sh
  | 0, e, xHi, r, hr, hcond, _ => by
    rw [powFixedHi_zero, nat_shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
    rw [div_self h2.ne']
    rcases hcond with hr1 | he
    · exact pow_le_one₀ hr hr1
    · obtain rfl : e = 0 := by omega
      rw [pow_zero]
  | Nat.succ fuel, e, xHi, r, hr, hcond, hrx => by
    rw [powFixedHi_def]
    by_cases he : e = 0
    · subst he
      have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
      have hb0 : Nat.beq 0 0 = true := (nat_beq_eq_true 0 0).mpr rfl
      simp only [hb0, ↓reduceIte, pow_zero]
      rw [nat_shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, div_self h2.ne']
    · have hbeq : Nat.beq e 0 = false := (nat_beq_eq_false e 0).mpr he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hx2 : r ^ 2 ≤ ((sqShHi sh xHi : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
        (pow_le_pow_left₀ hr hrx 2).trans (le_sqShHi_cast sh xHi).le
      have hcond' : r ^ 2 ≤ 1 ∨ e / 2 < 2 ^ fuel :=
        hcond.imp (fun hr1 ↦ by nlinarith) (by rw [pow_succ']; omega)
      have ih := le_powFixedHi_aux sh fuel (e / 2) (sqShHi sh xHi) (sq_nonneg r) hcond' hx2
      rw [nat_shiftRight_eq, pow_one]
      have he_eq : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      rcases Nat.mod_two_eq_zero_or_one e with hmod | hmod
      · have hb : Nat.beq (Nat.mod e 2) 0 = true := (nat_beq_eq_true _ _).mpr hmod
        simp only [hb, ↓reduceIte]
        calc
          r ^ e = r ^ (2 * (e / 2)) := by conv_lhs => rw [he_eq, hmod, add_zero]
          _ = (r ^ 2) ^ (e / 2) := by rw [pow_mul]
          _ ≤ ((powFixedHi sh fuel (e / 2) (sqShHi sh xHi) : ℕ) : ℝ) / (2 : ℝ) ^ sh := ih
      · have hb : Nat.beq (Nat.mod e 2) 0 = false :=
          (nat_beq_eq_false _ _).mpr (by change e % 2 ≠ 0; omega)
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        calc
          r ^ e = r ^ (2 * (e / 2) + 1) := by conv_lhs => rw [he_eq, hmod]
          _ = (r ^ 2) ^ (e / 2) * r := by rw [pow_succ, pow_mul]
          _ ≤ (((powFixedHi sh fuel (e / 2) (sqShHi sh xHi) : ℕ) : ℝ) / (2 : ℝ) ^ sh) *
                ((xHi : ℝ) / (2 : ℝ) ^ sh) := mul_le_mul ih hrx hr (by positivity)
          _ ≤ ((Nat.add (Nat.shiftRight
                (Nat.mul (powFixedHi sh fuel (e / 2) (sqShHi sh xHi)) xHi) sh) 1 : ℕ) : ℝ) /
                (2 : ℝ) ^ sh := (le_mul_shiftRight_succ sh _ xHi).le

/-- Certified upper bound on $r^e$ produced by `powFixedHi` when $0 \le r \le 1$ and
$r \le x_{\mathrm{hi}} / 2^{\mathrm{sh}}$. -/
theorem le_powFixedHi (sh fuel e xHi : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hrx : r ≤ (xHi : ℝ) / (2 : ℝ) ^ sh) :
    r ^ e ≤ ((powFixedHi sh fuel e xHi : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
  le_powFixedHi_aux sh fuel e xHi hr (Or.inl hr1) hrx

/-- Certified upper bound on $r^e$ produced by `powFixedHi` for arbitrary $r \ge 0$ whenever
$e < 2^{\mathrm{fuel}}$ and $r \le x_{\mathrm{hi}} / 2^{\mathrm{sh}}$. -/
theorem le_powFixedHi_of_lt_two_pow (sh fuel e xHi : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (he : e < 2 ^ fuel) (hrx : r ≤ (xHi : ℝ) / (2 : ℝ) ^ sh) :
    r ^ e ≤ ((powFixedHi sh fuel e xHi : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
  le_powFixedHi_aux sh fuel e xHi hr (Or.inr he) hrx

/-! ### Dyadic `atanh` Series Engine and `Complex.LogBounds` Certification -/

/-- Partial sum lower bound `2^sh * ∑_{j=0}^{2^d - 1} w^j / (2(a + j) + 1)`. -/
@[expose] def atanhSumLo (sh wLo : ℕ) : ℕ → ℕ → ℕ
  | 0, a => Nat.div (Nat.shiftLeft 1 sh) (Nat.add (Nat.mul 2 a) 1)
  | Nat.succ d, a =>
    Nat.add (atanhSumLo sh wLo d a)
      (Nat.shiftRight
        (Nat.mul (sqIterLo sh d wLo) (atanhSumLo sh wLo d (Nat.add a (Nat.shiftLeft 1 d)))) sh)

/-- Definitional formula for `atanhSumLo`. -/
theorem atanhSumLo_def (sh wLo d a : ℕ) :
    atanhSumLo sh wLo d a =
      match d with
      | 0 => Nat.div (Nat.shiftLeft 1 sh) (Nat.add (Nat.mul 2 a) 1)
      | d + 1 =>
        Nat.add (atanhSumLo sh wLo d a)
          (Nat.shiftRight
            (Nat.mul (sqIterLo sh d wLo)
              (atanhSumLo sh wLo d (Nat.add a (Nat.shiftLeft 1 d)))) sh) := by
  cases d <;> rfl

/-- Partial sum upper bound for `2^sh * ∑_{j=0}^{2^d - 1} w^j / (2(a + j) + 1)`. -/
@[expose] def atanhSumHi (sh wHi : ℕ) : ℕ → ℕ → ℕ
  | 0, a => Nat.add (Nat.div (Nat.shiftLeft 1 sh) (Nat.add (Nat.mul 2 a) 1)) 1
  | Nat.succ d, a =>
    Nat.add (atanhSumHi sh wHi d a)
      (Nat.add (Nat.shiftRight
        (Nat.mul (sqIterHi sh d wHi) (atanhSumHi sh wHi d (Nat.add a (Nat.shiftLeft 1 d)))) sh) 1)

/-- Definitional formula for `atanhSumHi`. -/
theorem atanhSumHi_def (sh wHi d a : ℕ) :
    atanhSumHi sh wHi d a =
      match d with
      | 0 => Nat.add (Nat.div (Nat.shiftLeft 1 sh) (Nat.add (Nat.mul 2 a) 1)) 1
      | d + 1 =>
        Nat.add (atanhSumHi sh wHi d a)
          (Nat.add (Nat.shiftRight
            (Nat.mul (sqIterHi sh d wHi)
              (atanhSumHi sh wHi d (Nat.add a (Nat.shiftLeft 1 d)))) sh) 1) := by
  cases d <;> rfl

/-- Certified lower bound for `2^sh * atanh(u)` given `uLo / 2^sh ≤ u ≤ uHi / 2^sh < 1`. -/
@[expose] def atanhNatLo (sh depth uLo uHi : ℕ) : ℕ :=
  let one := Nat.shiftLeft 1 sh
  if Nat.ble one uHi then 0
  else
    let wLo := sqShLo sh uLo
    let wHi := sqShHi sh uHi
    let mainLo := Nat.shiftRight (Nat.mul uLo (atanhSumLo sh wLo depth 0)) sh
    let uPowHi := Nat.add (Nat.shiftRight (Nat.mul uHi (sqIterHi sh depth wHi)) sh) 1
    let rem := Nat.add (Nat.div (Nat.shiftLeft uPowHi sh) (Nat.sub one uHi)) 1
    Nat.sub mainLo rem

/-- Certified upper bound for `2^sh * atanh(u)` given `u ≤ uHi / 2^sh < 1`. -/
@[expose] def atanhNatHi (sh depth uHi : ℕ) : ℕ :=
  let one := Nat.shiftLeft 1 sh
  if Nat.ble one uHi then 0
  else
    let wHi := sqShHi sh uHi
    let mainHi := Nat.add (Nat.shiftRight (Nat.mul uHi (atanhSumHi sh wHi depth 0)) sh) 1
    let uPowHi := Nat.add (Nat.shiftRight (Nat.mul uHi (sqIterHi sh depth wHi)) sh) 1
    let rem := Nat.add (Nat.div (Nat.shiftLeft uPowHi sh) (Nat.sub one uHi)) 1
    Nat.add mainHi rem

private lemma atanhSumLo_le (sh wLo : ℕ) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : (wLo : ℝ) / (2 : ℝ) ^ sh ≤ w) :
    ∀ d a : ℕ,
      ((atanhSumLo sh wLo d a : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤
        ∑ j ∈ Finset.range (2 ^ d), w ^ j / (2 * ((a + j : ℕ) : ℝ) + 1)
  | 0, a => by
    rw [atanhSumLo, pow_zero, Finset.range_one, Finset.sum_singleton, pow_zero, add_zero, one_div]
    rw [show Nat.div (Nat.shiftLeft 1 sh) (Nat.add (Nat.mul 2 a) 1) = 2 ^ sh / (2 * a + 1) by
      rw [nat_div_eq, nat_shiftLeft_eq, one_mul, nat_add_eq, nat_mul_eq]]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
    have hden : (0 : ℝ) < (2 * (a : ℝ) + 1) := by positivity
    have hnat : ((2 ^ sh / (2 * a + 1) : ℕ) : ℝ) * (2 * (a : ℝ) + 1) ≤ (2 : ℝ) ^ sh := by
      exact_mod_cast Nat.div_mul_le_self (2 ^ sh) (2 * a + 1)
    have h1 : ((2 ^ sh / (2 * a + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ sh / (2 * (a : ℝ) + 1) :=
      (le_div_iff₀ hden).mpr hnat
    calc
      ((2 ^ sh / (2 * a + 1) : ℕ) : ℝ) / (2 : ℝ) ^ sh
        ≤ ((2 : ℝ) ^ sh / (2 * (a : ℝ) + 1)) / (2 : ℝ) ^ sh := div_le_div_of_nonneg_right h1 h2.le
      _ = (2 * (a : ℝ) + 1)⁻¹ := by field_simp
  | Nat.succ d, a => by
    rw [atanhSumLo, nat_add_eq, Nat.cast_add, add_div, pow_succ', two_mul,
      Finset.sum_range_add, nat_shiftLeft_eq, one_mul, nat_add_eq]
    have hL := atanhSumLo_le sh wLo hw0 hw d a
    have hR := atanhSumLo_le sh wLo hw0 hw d (a + 2 ^ d)
    have hp := sqIterLo_le sh d wLo hw0 hw
    have hmul : ((Nat.shiftRight (Nat.mul (sqIterLo sh d wLo)
        (atanhSumLo sh wLo d (a + 2 ^ d))) sh : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤
        w ^ (2 ^ d) * ∑ j ∈ Finset.range (2 ^ d),
          w ^ j / (2 * (((a + 2 ^ d) + j : ℕ) : ℝ) + 1) :=
      (mul_shiftRight_le sh _ _).trans (mul_le_mul hp hR (by positivity) (pow_nonneg hw0 _))
    rw [Finset.mul_sum] at hmul
    have hsum : (∑ j ∈ Finset.range (2 ^ d),
        w ^ (2 ^ d) * (w ^ j / (2 * (((a + 2 ^ d) + j : ℕ) : ℝ) + 1))) =
        ∑ j ∈ Finset.range (2 ^ d), w ^ (2 ^ d + j) / (2 * ((a + (2 ^ d + j) : ℕ) : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_div_assoc', ← pow_add, add_assoc]
    rw [← hsum]
    exact add_le_add hL hmul

private lemma le_atanhSumHi (sh wHi : ℕ) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : w ≤ (wHi : ℝ) / (2 : ℝ) ^ sh) :
    ∀ d a : ℕ,
      ∑ j ∈ Finset.range (2 ^ d), w ^ j / (2 * ((a + j : ℕ) : ℝ) + 1) ≤
        ((atanhSumHi sh wHi d a : ℕ) : ℝ) / (2 : ℝ) ^ sh
  | 0, a => by
    rw [atanhSumHi, pow_zero, Finset.range_one, Finset.sum_singleton, pow_zero, add_zero, one_div]
    rw [show Nat.add (Nat.div (Nat.shiftLeft 1 sh) (Nat.add (Nat.mul 2 a) 1)) 1 =
      2 ^ sh / (2 * a + 1) + 1 by
      rw [nat_add_eq, nat_div_eq, nat_shiftLeft_eq, one_mul, nat_add_eq, nat_mul_eq]]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
    have hden : (0 : ℝ) < (2 * (a : ℝ) + 1) := by positivity
    have hnat : (2 : ℝ) ^ sh < (((2 ^ sh / (2 * a + 1) : ℕ) : ℝ) + 1) * (2 * (a : ℝ) + 1) := by
      have h := Nat.lt_mul_div_succ (2 ^ sh) (by positivity : 0 < 2 * a + 1)
      have hR : (2 : ℝ) ^ sh < (2 * (a : ℝ) + 1) * (((2 ^ sh / (2 * a + 1) : ℕ) : ℝ) + 1) := by
        exact_mod_cast h
      linarith
    have h1 : (2 : ℝ) ^ sh / (2 * (a : ℝ) + 1) < ((2 ^ sh / (2 * a + 1) : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀ hden).mpr hnat
    calc
      (2 * (a : ℝ) + 1)⁻¹
        = ((2 : ℝ) ^ sh / (2 * (a : ℝ) + 1)) / (2 : ℝ) ^ sh := by field_simp
      _ ≤ (((2 ^ sh / (2 * a + 1) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ sh :=
          div_le_div_of_nonneg_right h1.le h2.le
      _ = ((2 ^ sh / (2 * a + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh := by push_cast; rfl
  | Nat.succ d, a => by
    rw [atanhSumHi, nat_add_eq, Nat.cast_add, add_div, pow_succ', two_mul,
      Finset.sum_range_add, nat_shiftLeft_eq, one_mul, nat_add_eq]
    have hL := le_atanhSumHi sh wHi hw0 hw d a
    have hR := le_atanhSumHi sh wHi hw0 hw d (a + 2 ^ d)
    have hp := le_sqIterHi sh d wHi hw0 hw
    have hmul : w ^ (2 ^ d) * ∑ j ∈ Finset.range (2 ^ d),
        w ^ j / (2 * (((a + 2 ^ d) + j : ℕ) : ℝ) + 1) ≤
        ((Nat.add (Nat.shiftRight (Nat.mul (sqIterHi sh d wHi)
          (atanhSumHi sh wHi d (a + 2 ^ d))) sh) 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
      (mul_le_mul hp hR (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans
        (le_mul_shiftRight_succ sh _ _).le
    rw [Finset.mul_sum] at hmul
    have hsum : (∑ j ∈ Finset.range (2 ^ d),
        w ^ (2 ^ d) * (w ^ j / (2 * (((a + 2 ^ d) + j : ℕ) : ℝ) + 1))) =
        ∑ j ∈ Finset.range (2 ^ d), w ^ (2 ^ d + j) / (2 * ((a + (2 ^ d + j) : ℕ) : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_div_assoc', ← pow_add, add_assoc]
    rw [← hsum]
    exact add_le_add hL hmul

private lemma real_atanh_eq_log_div {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) =
      (1 / 2 : ℝ) * (Real.log (1 + u) - Real.log (1 - u)) := by
  rw [Real.log_div (by linarith) (by linarith)]

private lemma real_log_taylor_re (N : ℕ) (x : ℝ) :
    (Complex.logTaylor N (x : ℂ)).re =
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ (j + 1) * x ^ j / (j : ℝ) := by
  rw [Complex.logTaylor]
  simp only [Complex.re_sum, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_one,
    ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma atanh_poly_sub_taylor (N : ℕ) (u : ℝ) :
    (1 / 2 : ℝ) * ((Complex.logTaylor (2 * N + 1) (u : ℂ)).re -
      (Complex.logTaylor (2 * N + 1) ((-u : ℝ) : ℂ)).re) =
      ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
  rw [real_log_taylor_re, real_log_taylor_re, ← Finset.sum_sub_distrib, Finset.mul_sum]
  induction N with
  | zero => simp
  | succ N ih =>
    have hid : 2 * (N + 1) + 1 = (2 * N + 1) + 2 := by ring
    rw [hid, Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * N + 1 + 1 = (2 * N + 1) + 1 by ring, ih, Finset.sum_range_succ]
    have h_even : (1 / 2 : ℝ) * ((-1 : ℝ) ^ (2 * N + 1 + 1) * u ^ (2 * N + 1) /
          ((2 * N + 1 : ℕ) : ℝ) -
        (-1 : ℝ) ^ (2 * N + 1 + 1) * (-u) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) =
        u ^ (2 * N + 1) / (2 * (N : ℝ) + 1) := by
      have hpow1 : (-1 : ℝ) ^ (2 * N + 1 + 1) = 1 := by
        rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring, pow_mul, neg_one_sq, one_pow]
      have hpow2 : (-u) ^ (2 * N + 1) = -(u ^ (2 * N + 1)) := by
        rw [neg_pow, show (-1 : ℝ) ^ (2 * N + 1) = -1 by
          rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]]
        ring
      rw [hpow1, hpow2]
      push_cast
      ring
    have h_odd : (1 / 2 : ℝ) * ((-1 : ℝ) ^ (2 * N + 1 + 1 + 1) * u ^ (2 * N + 1 + 1) /
          ((2 * N + 1 + 1 : ℕ) : ℝ) -
        (-1 : ℝ) ^ (2 * N + 1 + 1 + 1) * (-u) ^ (2 * N + 1 + 1) /
          ((2 * N + 1 + 1 : ℕ) : ℝ)) = 0 := by
      have hpow : (-u) ^ (2 * N + 1 + 1) = u ^ (2 * N + 1 + 1) := by
        rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring, pow_mul, neg_sq, ← pow_mul]
      rw [hpow, sub_self, mul_zero]
    rw [show 2 * N + 1 + 1 = (2 * N + 1) + 1 by ring] at h_even h_odd
    linarith

private lemma abs_atanh_sub_partial_sum {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (N : ℕ) :
    |(1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) -
      ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)| ≤
      u ^ (2 * N + 1) / (1 - u) := by
  have hz : ‖(u : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_nonneg hu0] using hu1
  have hb1 := Complex.norm_log_sub_logTaylor_le (2 * N) hz
  have hb2 := Complex.norm_log_one_sub_inv_add_logTaylor_neg_le (2 * N) hz
  have h1re : (Complex.log (1 + (u : ℂ))).re = Real.log (1 + u) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log (by linarith),
      Complex.ofReal_re]
  have h2re : (Complex.log (1 - (u : ℂ))⁻¹).re = -Real.log (1 - u) := by
    have hpos : 0 < (1 - u)⁻¹ := inv_pos.mpr (by linarith)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
      ← Complex.ofReal_log hpos.le, Complex.ofReal_re, Real.log_inv]
  have hnorm1 : |Real.log (1 + u) - (Complex.logTaylor (2 * N + 1) (u : ℂ)).re| ≤
      u ^ (2 * N + 1) * (1 - u)⁻¹ / (2 * (N : ℝ) + 1) := by
    have hle := (Complex.abs_re_le_norm (Complex.log (1 + (u : ℂ)) -
      Complex.logTaylor (2 * N + 1) (u : ℂ))).trans hb1
    rw [Complex.sub_re, h1re] at hle
    simpa [Complex.norm_real, abs_of_nonneg hu0] using hle
  have hnorm2 : |-Real.log (1 - u) + (Complex.logTaylor (2 * N + 1) ((-u : ℝ) : ℂ)).re| ≤
      u ^ (2 * N + 1) * (1 - u)⁻¹ / (2 * (N : ℝ) + 1) := by
    have hle := (Complex.abs_re_le_norm (Complex.log (1 - (u : ℂ))⁻¹ +
      Complex.logTaylor (2 * N + 1) (-(u : ℂ)))).trans hb2
    rw [Complex.add_re, h2re, ← Complex.ofReal_neg] at hle
    simpa [Complex.norm_real, abs_of_nonneg hu0] using hle
  have hsum_tri : |(Real.log (1 + u) - Real.log (1 - u)) -
      ((Complex.logTaylor (2 * N + 1) (u : ℂ)).re -
        (Complex.logTaylor (2 * N + 1) ((-u : ℝ) : ℂ)).re)| ≤
      2 * (u ^ (2 * N + 1) * (1 - u)⁻¹ / (2 * (N : ℝ) + 1)) := by
    have hid : (Real.log (1 + u) - Real.log (1 - u)) -
        ((Complex.logTaylor (2 * N + 1) (u : ℂ)).re -
          (Complex.logTaylor (2 * N + 1) ((-u : ℝ) : ℂ)).re) =
        (Real.log (1 + u) - (Complex.logTaylor (2 * N + 1) (u : ℂ)).re) +
          (-Real.log (1 - u) + (Complex.logTaylor (2 * N + 1) ((-u : ℝ) : ℂ)).re) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith)
  rw [real_atanh_eq_log_div hu0 hu1, ← atanh_poly_sub_taylor N u, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hbound : (1 / 2 : ℝ) * (2 * (u ^ (2 * N + 1) * (1 - u)⁻¹ / (2 * (N : ℝ) + 1))) ≤
      u ^ (2 * N + 1) / (1 - u) := by
    have hdiv : u ^ (2 * N + 1) * (1 - u)⁻¹ / (2 * (N : ℝ) + 1) ≤
        u ^ (2 * N + 1) * (1 - u)⁻¹ := by
      exact div_le_self (mul_nonneg (pow_nonneg hu0 _) (inv_nonneg.mpr (by linarith)))
        (by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity])
    linarith [show u ^ (2 * N + 1) * (1 - u)⁻¹ = u ^ (2 * N + 1) / (1 - u) by ring]
  exact (mul_le_mul_of_nonneg_left hsum_tri (by positivity)).trans hbound

private lemma atanh_rem_bound (sh depth uHi : ℕ) {u : ℝ} (hu0 : 0 ≤ u)
    (huHi : u ≤ (uHi : ℝ) / (2 : ℝ) ^ sh) (hcond : uHi < 2 ^ sh) :
    let one := Nat.shiftLeft 1 sh
    let wHi := sqShHi sh uHi
    let uPowHi := Nat.add (Nat.shiftRight (Nat.mul uHi (sqIterHi sh depth wHi)) sh) 1
    let rem := Nat.add (Nat.div (Nat.shiftLeft uPowHi sh) (Nat.sub one uHi)) 1
    u ^ (2 * 2 ^ depth + 1) / (1 - u) ≤ (rem : ℝ) / (2 : ℝ) ^ sh := by
  intro one wHi uPowHi rem
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hone : one = 2 ^ sh := by dsimp [one]; exact (nat_shiftLeft_eq 1 sh).trans (one_mul _)
  have hwHi : u ^ 2 ≤ (wHi : ℝ) / (2 : ℝ) ^ sh :=
    (pow_le_pow_left₀ hu0 huHi 2).trans (le_sqShHi_cast sh uHi).le
  have hp : (u ^ 2) ^ (2 ^ depth) ≤ ((sqIterHi sh depth wHi : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
    le_sqIterHi sh depth wHi (sq_nonneg u) hwHi
  have hupow : u ^ (2 * 2 ^ depth + 1) ≤ (uPowHi : ℝ) / (2 : ℝ) ^ sh := by
    calc
      u ^ (2 * 2 ^ depth + 1) = u * (u ^ 2) ^ (2 ^ depth) := by rw [pow_succ', pow_mul]
      _ ≤ ((uHi : ℝ) / (2 : ℝ) ^ sh) * (((sqIterHi sh depth wHi : ℕ) : ℝ) / (2 : ℝ) ^ sh) :=
          mul_le_mul huHi hp (by positivity) (by positivity)
      _ ≤ (uPowHi : ℝ) / (2 : ℝ) ^ sh := (le_mul_shiftRight_succ sh _ _).le
  have hden_pos_nat : 0 < one - uHi := by omega
  have hden_real : ((one - uHi : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ 1 - u := by
    rw [hone, Nat.cast_sub hcond.le, Nat.cast_pow, Nat.cast_ofNat]
    have hdiv : ((2 : ℝ) ^ sh - (uHi : ℝ)) / (2 : ℝ) ^ sh = 1 - (uHi : ℝ) / (2 : ℝ) ^ sh := by
      field_simp
    linarith
  have hden_pos : (0 : ℝ) < ((one - uHi : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
    div_pos (by exact_mod_cast hden_pos_nat) h2
  have hdiv_le : u ^ (2 * 2 ^ depth + 1) / (1 - u) ≤
      ((uPowHi : ℝ) / (2 : ℝ) ^ sh) / (((one - uHi : ℕ) : ℝ) / (2 : ℝ) ^ sh) :=
    div_le_div₀ (by positivity) hupow hden_pos hden_real
  have hsimp : ((uPowHi : ℝ) / (2 : ℝ) ^ sh) / (((one - uHi : ℕ) : ℝ) / (2 : ℝ) ^ sh) =
      (((uPowHi * 2 ^ sh : ℕ) : ℝ) / ((one - uHi : ℕ) : ℝ)) / (2 : ℝ) ^ sh := by
    push_cast
    field_simp
  have hrem_nat : ((uPowHi * 2 ^ sh : ℕ) : ℝ) / ((one - uHi : ℕ) : ℝ) < (rem : ℝ) := by
    have hnat := Nat.lt_mul_div_succ (uPowHi * 2 ^ sh) hden_pos_nat
    have hdiv : ((uPowHi * 2 ^ sh : ℕ) : ℝ) <
        ((one - uHi : ℕ) : ℝ) * ((((uPowHi * 2 ^ sh) / (one - uHi) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hnat
    have hdiv2 : ((uPowHi * 2 ^ sh : ℕ) : ℝ) / ((one - uHi : ℕ) : ℝ) <
        (((uPowHi * 2 ^ sh) / (one - uHi) : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀ (by exact_mod_cast hden_pos_nat)).mpr (by linarith)
    have hrem_eq : (rem : ℝ) = (((uPowHi * 2 ^ sh) / (one - uHi) : ℕ) : ℝ) + 1 := by
      simp only [rem, nat_add_eq, nat_div_eq, nat_shiftLeft_eq, nat_sub_eq, Nat.cast_add,
        Nat.cast_one]
    linarith
  exact hdiv_le.trans (hsimp ▸ (div_lt_div_of_pos_right hrem_nat h2).le)

/-- Definitional formula for `sqShLo`. -/
theorem sqShLo_def (sh x : ℕ) : sqShLo sh x = Nat.shiftRight (Nat.pow x 2) sh := rfl

/-- Definitional formula for `sqShHi`. -/
theorem sqShHi_def (sh x : ℕ) : sqShHi sh x = Nat.add (Nat.shiftRight (Nat.pow x 2) sh) 1 := rfl

/-- Definitional formula for `atanhNatLo`. -/
theorem atanhNatLo_def (sh depth uLo uHi : ℕ) :
    atanhNatLo sh depth uLo uHi =
      let one := Nat.shiftLeft 1 sh
      if Nat.ble one uHi then 0
      else
        let wLo := sqShLo sh uLo
        let wHi := sqShHi sh uHi
        let mainLo := Nat.shiftRight (Nat.mul uLo (atanhSumLo sh wLo depth 0)) sh
        let uPowHi := Nat.add (Nat.shiftRight (Nat.mul uHi (sqIterHi sh depth wHi)) sh) 1
        let rem := Nat.add (Nat.div (Nat.shiftLeft uPowHi sh) (Nat.sub one uHi)) 1
        Nat.sub mainLo rem :=
  rfl

/-- Definitional formula for `atanhNatHi`. -/
theorem atanhNatHi_def (sh depth uHi : ℕ) :
    atanhNatHi sh depth uHi =
      let one := Nat.shiftLeft 1 sh
      if Nat.ble one uHi then 0
      else
        let wHi := sqShHi sh uHi
        let mainHi := Nat.add (Nat.shiftRight (Nat.mul uHi (atanhSumHi sh wHi depth 0)) sh) 1
        let uPowHi := Nat.add (Nat.shiftRight (Nat.mul uHi (sqIterHi sh depth wHi)) sh) 1
        let rem := Nat.add (Nat.div (Nat.shiftLeft uPowHi sh) (Nat.sub one uHi)) 1
        Nat.add mainHi rem :=
  rfl

/-- Certified lower bound on $\frac{1}{2}\log\frac{1+u}{1-u}$ produced by `atanhNatLo` for
$u \in [0, 1)$ enclosed in
$[u_{\mathrm{lo}} / 2^{\mathrm{sh}}, u_{\mathrm{hi}} / 2^{\mathrm{sh}}]$. -/
theorem atanhNatLo_le (sh depth uLo uHi : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (huLo : (uLo : ℝ) / (2 : ℝ) ^ sh ≤ u) (huHi : u ≤ (uHi : ℝ) / (2 : ℝ) ^ sh) :
    ((atanhNatLo sh depth uLo uHi : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤
      (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) := by
  have hlog_nonneg : 0 ≤ Real.log ((1 + u) / (1 - u)) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  rw [atanhNatLo]
  by_cases hcond : Nat.shiftLeft 1 sh ≤ uHi
  · have hb : Nat.ble (Nat.shiftLeft 1 sh) uHi = true := (nat_ble_eq_true _ _).mpr hcond
    simp only [hb, ↓reduceIte, Nat.cast_zero, zero_div]
    positivity
  · have hb : Nat.ble (Nat.shiftLeft 1 sh) uHi = false := by
      rw [← Bool.not_eq_true, nat_ble_eq_true]; exact hcond
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have huHi_lt : uHi < 2 ^ sh := by rw [nat_shiftLeft_eq, one_mul] at hcond; omega
    have hwLo : ((sqShLo sh uLo : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ u ^ 2 :=
      (sqShLo_cast_le sh uLo).trans (pow_le_pow_left₀ (by positivity) huLo 2)
    have hsum := atanhSumLo_le sh (sqShLo sh uLo) (sq_nonneg u) hwLo depth 0
    have hmain :
        ((Nat.shiftRight (Nat.mul uLo (atanhSumLo sh (sqShLo sh uLo) depth 0)) sh : ℕ) : ℝ) /
          (2 : ℝ) ^ sh ≤
          ∑ j ∈ Finset.range (2 ^ depth), u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
      have h1 := (mul_shiftRight_le sh uLo _).trans
        (mul_le_mul huLo hsum (by positivity) (by positivity))
      rw [Finset.mul_sum] at h1
      refine h1.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [zero_add, pow_add, pow_mul, pow_one, mul_div_assoc', mul_comm u ((u ^ 2) ^ j)]
    have hrem := atanh_rem_bound sh depth uHi hu0 huHi huHi_lt
    have habs := abs_atanh_sub_partial_sum hu0 hu1 (2 ^ depth)
    have h1 : -(u ^ (2 * 2 ^ depth + 1) / (1 - u)) ≤
        (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) -
          ∑ j ∈ Finset.range (2 ^ depth), u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) :=
      (abs_le.mp habs).1
    dsimp only at hrem
    let mainN := Nat.shiftRight (Nat.mul uLo (atanhSumLo sh (sqShLo sh uLo) depth 0)) sh
    let remN := Nat.add (Nat.div (Nat.shiftLeft (Nat.add (Nat.shiftRight (Nat.mul uHi
      (sqIterHi sh depth (sqShHi sh uHi))) sh) 1) sh) (Nat.sub (Nat.shiftLeft 1 sh) uHi)) 1
    have hsub : (mainN : ℝ) / (2 : ℝ) ^ sh - (remN : ℝ) / (2 : ℝ) ^ sh ≤
        (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) := by
      change ((Nat.shiftRight (Nat.mul uLo (atanhSumLo sh (sqShLo sh uLo) depth 0)) sh : ℕ) : ℝ) /
          (2 : ℝ) ^ sh - _ ≤ _ at *
      linarith
    by_cases hpos : remN ≤ mainN
    · have hcast : ((Nat.sub mainN remN : ℕ) : ℝ) = (mainN : ℝ) - (remN : ℝ) := by
        rw [nat_sub_eq, Nat.cast_sub hpos]
      change ((Nat.sub mainN remN : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ _
      rw [hcast, sub_div]
      exact hsub
    · have h0 : Nat.sub mainN remN = 0 := by rw [nat_sub_eq]; omega
      change ((Nat.sub mainN remN : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ _
      rw [h0, Nat.cast_zero, zero_div]
      positivity

/-- Certified upper bound on $\frac{1}{2}\log\frac{1+u}{1-u}$ produced by `atanhNatHi` for
$0 \le u \le u_{\mathrm{hi}} / 2^{\mathrm{sh}} < 1$. -/
theorem le_atanhNatHi (sh depth uHi : ℕ) {u : ℝ} (hu0 : 0 ≤ u)
    (huHi : u ≤ (uHi : ℝ) / (2 : ℝ) ^ sh) (hcond : uHi < 2 ^ sh) :
    (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) ≤
      ((atanhNatHi sh depth uHi : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hu1 : u < 1 := huHi.trans_lt ((div_lt_one h2).mpr (by exact_mod_cast hcond))
  rw [atanhNatHi]
  have hb : Nat.ble (Nat.shiftLeft 1 sh) uHi = false := by
    rw [← Bool.not_eq_true, nat_ble_eq_true, nat_shiftLeft_eq, one_mul]
    omega
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  have hwHi : u ^ 2 ≤ ((sqShHi sh uHi : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
    (pow_le_pow_left₀ hu0 huHi 2).trans (le_sqShHi_cast sh uHi).le
  have hsum := le_atanhSumHi sh (sqShHi sh uHi) (sq_nonneg u) hwHi depth 0
  have hmain : ∑ j ∈ Finset.range (2 ^ depth), u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤
      ((Nat.add (Nat.shiftRight (Nat.mul uHi
        (atanhSumHi sh (sqShHi sh uHi) depth 0)) sh) 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
    have h1 := (mul_le_mul huHi hsum (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by positivity)).trans (le_mul_shiftRight_succ sh uHi _).le
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zero_add, pow_add, pow_mul, pow_one, mul_div_assoc', mul_comm u ((u ^ 2) ^ j)]
  have hrem := atanh_rem_bound sh depth uHi hu0 huHi hcond
  have habs := abs_atanh_sub_partial_sum hu0 hu1 (2 ^ depth)
  rw [nat_add_eq, Nat.cast_add, add_div]
  have h2abs := (abs_le.mp habs).2
  dsimp only at hrem
  have hgoal : (1 / 2 : ℝ) * Real.log (1 / (1 - u) + u / (1 - u)) =
      (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) := by
    rw [← add_div]
  rw [hgoal]
  let mainHiN := Nat.add (Nat.shiftRight (Nat.mul uHi
    (atanhSumHi sh (sqShHi sh uHi) depth 0)) sh) 1
  let remN := Nat.add (Nat.div (Nat.shiftLeft (Nat.add (Nat.shiftRight (Nat.mul uHi
    (sqIterHi sh depth (sqShHi sh uHi))) sh) 1) sh) (Nat.sub (Nat.shiftLeft 1 sh) uHi)) 1
  have hsum_le :
      (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u)) ≤
        (mainHiN : ℝ) / (2 : ℝ) ^ sh + (remN : ℝ) / (2 : ℝ) ^ sh := by
    linarith
  rw [← add_div] at hsum_le
  exact hsum_le

/-! ### Pure-`Nat` Inhomogeneous Simultaneous-Approximation Certificate Checker -/

/-- Pure-`Nat` certificate checker for lower-bounding an inhomogeneous linear form
$|a x_2 + b x_3 + c x_5 + d x_7 - m_5 x_{\mathrm{5th}} + x_{\mathrm{inhom}}| \ge
c_3 / 2^{\mathrm{twoPowExp}}$ via a dyadic multiplier $q / 2^{\mathrm{qSh}}$ when
$a + b + c + d \le 2^{\mathrm{abcdBits}}$ and $m_5 \le 2^{\mathrm{coef5Bits}}$. -/
@[expose] def checkInhomogCert (sh qSh abcdBits coef5Bits c3Num twoPowExp
    l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi l5thLo l5thHi linhomLo linhomHi q : ℕ) : Bool :=
  if Nat.beq q 0 then false
  else
    let nmax := fun x y ↦ if Nat.ble x y then y else x
    let nmin := fun x y ↦ if Nat.ble x y then x else y
    let totSh := Nat.add sh qSh
    let half := Nat.shiftLeft 1 (Nat.sub totSh 1)
    let rErr := fun lo hi ↦
      let loQ := Nat.mul q lo
      let hiQ := Nat.mul q hi
      let p := Nat.shiftRight (Nat.add loQ half) totSh
      let pSh := Nat.shiftLeft p totSh
      nmax (Nat.sub hiQ pSh) (Nat.sub pSh loQ)
    let eMax := nmax (nmax (rErr l2Lo l2Hi) (rErr l3Lo l3Hi))
      (nmax (rErr l5Lo l5Hi) (rErr l7Lo l7Hi))
    let e5th := rErr l5thLo l5thHi
    let errBound := Nat.add (Nat.shiftLeft eMax abcdBits) (Nat.shiftLeft e5th coef5Bits)
    let inhLo := Nat.mul q linhomLo
    let inhHi := Nat.mul q linhomHi
    let mInt := Nat.shiftRight inhLo totSh
    let loFloor := Nat.shiftLeft mInt totSh
    let hiCeil := Nat.shiftLeft (Nat.add mInt 1) totSh
    if Nat.ble (Nat.add loFloor 1) inhLo && Nat.ble (Nat.add inhHi 1) hiCeil then
      let gap := nmin (Nat.sub inhLo loFloor) (Nat.sub hiCeil inhHi)
      if Nat.ble (Nat.add errBound 1) gap then
        let remMargin := Nat.sub gap errBound
        Nat.ble (Nat.shiftLeft (Nat.mul c3Num q) sh) (Nat.shiftLeft remMargin twoPowExp)
      else false
    else false

/-- Definitional formula for `checkInhomogCert`. -/
theorem checkInhomogCert_def (sh qSh abcdBits coef5Bits c3Num twoPowExp
    l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi l5thLo l5thHi linhomLo linhomHi q : ℕ) :
    checkInhomogCert sh qSh abcdBits coef5Bits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi l5thLo l5thHi linhomLo linhomHi q =
      if Nat.beq q 0 then false
      else
        let nmax := fun x y ↦ if Nat.ble x y then y else x
        let nmin := fun x y ↦ if Nat.ble x y then x else y
        let totSh := Nat.add sh qSh
        let half := Nat.shiftLeft 1 (Nat.sub totSh 1)
        let rErr := fun lo hi ↦
          let loQ := Nat.mul q lo
          let hiQ := Nat.mul q hi
          let p := Nat.shiftRight (Nat.add loQ half) totSh
          let pSh := Nat.shiftLeft p totSh
          nmax (Nat.sub hiQ pSh) (Nat.sub pSh loQ)
        let eMax := nmax (nmax (rErr l2Lo l2Hi) (rErr l3Lo l3Hi))
          (nmax (rErr l5Lo l5Hi) (rErr l7Lo l7Hi))
        let e5th := rErr l5thLo l5thHi
        let errBound := Nat.add (Nat.shiftLeft eMax abcdBits) (Nat.shiftLeft e5th coef5Bits)
        let inhLo := Nat.mul q linhomLo
        let inhHi := Nat.mul q linhomHi
        let mInt := Nat.shiftRight inhLo totSh
        let loFloor := Nat.shiftLeft mInt totSh
        let hiCeil := Nat.shiftLeft (Nat.add mInt 1) totSh
        if Nat.ble (Nat.add loFloor 1) inhLo && Nat.ble (Nat.add inhHi 1) hiCeil then
          let gap := nmin (Nat.sub inhLo loFloor) (Nat.sub hiCeil inhHi)
          if Nat.ble (Nat.add errBound 1) gap then
            let remMargin := Nat.sub gap errBound
            Nat.ble (Nat.shiftLeft (Nat.mul c3Num q) sh) (Nat.shiftLeft remMargin twoPowExp)
          else false
        else false :=
  rfl

private lemma nmax_eq_max (x y : ℕ) : (if Nat.ble x y then y else x) = max x y := by
  rcases hb : Nat.ble x y
  · rw [← Bool.not_eq_true, Nat.ble_eq] at hb
    simp [max_eq_left (le_of_not_ge hb)]
  · rw [Nat.ble_eq] at hb
    simp [max_eq_right hb]

private lemma nmin_eq_min (x y : ℕ) : (if Nat.ble x y then x else y) = min x y := by
  rcases hb : Nat.ble x y
  · rw [← Bool.not_eq_true, Nat.ble_eq] at hb
    simp [min_eq_right (le_of_not_ge hb)]
  · rw [Nat.ble_eq] at hb
    simp [min_eq_left hb]

private lemma scaled_mul_enclosure (sh qSh q lo hi : ℕ) {v : ℝ}
    (hv : (lo : ℝ) / (2 : ℝ) ^ sh ≤ v ∧ v ≤ (hi : ℝ) / (2 : ℝ) ^ sh) :
    ((q * lo : ℕ) : ℝ) ≤ (q : ℝ) * (v / (2 : ℝ) ^ qSh) * (2 : ℝ) ^ (sh + qSh) ∧
      (q : ℝ) * (v / (2 : ℝ) ^ qSh) * (2 : ℝ) ^ (sh + qSh) ≤ ((q * hi : ℕ) : ℝ) := by
  have hnn : (0 : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ sh := by positivity
  have hid2 : v * ((q : ℝ) * (2 : ℝ) ^ sh) =
      (q : ℝ) * (v / (2 : ℝ) ^ qSh) * (2 : ℝ) ^ (sh + qSh) := by
    rw [pow_add]; field_simp
  have hidL : ((lo : ℝ) / (2 : ℝ) ^ sh) * ((q : ℝ) * (2 : ℝ) ^ sh) = ((q * lo : ℕ) : ℝ) := by
    push_cast; field_simp
  have hidR : ((hi : ℝ) / (2 : ℝ) ^ sh) * ((q : ℝ) * (2 : ℝ) ^ sh) = ((q * hi : ℕ) : ℝ) := by
    push_cast; field_simp
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hv.1 hnn],
    by linarith [mul_le_mul_of_nonneg_right hv.2 hnn]⟩

private lemma sub_cast_le_cast_sub (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · linarith [show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast le_of_not_ge h,
      Nat.cast_nonneg (α := ℝ) (a - b)]

private lemma distInt_mul_div_le (sh qSh q lo hi p : ℕ) {v : ℝ}
    (hv : (lo : ℝ) / (2 : ℝ) ^ sh ≤ v ∧ v ≤ (hi : ℝ) / (2 : ℝ) ^ sh) :
    Real.distInt ((q : ℝ) * (v / (2 : ℝ) ^ qSh)) ≤
      ((max (hi * q - p * 2 ^ (sh + qSh)) (p * 2 ^ (sh + qSh) - lo * q) : ℕ) : ℝ) /
        (2 : ℝ) ^ (sh + qSh) := by
  have h2tot : (0 : ℝ) < (2 : ℝ) ^ (sh + qSh) := by positivity
  obtain ⟨hlo, hhi⟩ := scaled_mul_enclosure sh qSh q lo hi hv
  rw [mul_comm q lo] at hlo
  rw [mul_comm q hi] at hhi
  set P := p * 2 ^ (sh + qSh)
  set E := max (hi * q - P) (P - lo * q)
  have hsub1 : ((hi * q : ℕ) : ℝ) - (P : ℝ) ≤ (E : ℝ) :=
    (sub_cast_le_cast_sub _ _).trans (by exact_mod_cast le_max_left (hi * q - P) (P - lo * q))
  have hsub2 : (P : ℝ) - ((lo * q : ℕ) : ℝ) ≤ (E : ℝ) :=
    (sub_cast_le_cast_sub _ _).trans (by exact_mod_cast le_max_right (hi * q - P) (P - lo * q))
  have habs_scaled :
      |(q : ℝ) * (v / (2 : ℝ) ^ qSh) * (2 : ℝ) ^ (sh + qSh) - (P : ℝ)| ≤ (E : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hp_eq : ((p : ℤ) : ℝ) = (P : ℝ) / (2 : ℝ) ^ (sh + qSh) := by
    dsimp [P]; push_cast; field_simp
  refine (Real.distInt_le_abs_sub_int _ (p : ℤ)).trans ?_
  rw [hp_eq, le_div_iff₀ h2tot]
  have hid : |(q : ℝ) * (v / (2 : ℝ) ^ qSh) - (P : ℝ) / (2 : ℝ) ^ (sh + qSh)| *
      (2 : ℝ) ^ (sh + qSh) =
      |(q : ℝ) * (v / (2 : ℝ) ^ qSh) * (2 : ℝ) ^ (sh + qSh) - (P : ℝ)| := by
    have hmul : ((q : ℝ) * (v / (2 : ℝ) ^ qSh) - (P : ℝ) / (2 : ℝ) ^ (sh + qSh)) *
        (2 : ℝ) ^ (sh + qSh) =
        (q : ℝ) * (v / (2 : ℝ) ^ qSh) * (2 : ℝ) ^ (sh + qSh) - (P : ℝ) := by
      rw [sub_mul, div_mul_cancel₀ _ h2tot.ne']
    rw [← hmul, abs_mul, abs_of_pos h2tot]
  linarith

private lemma le_distInt_mul_div (sh qSh q lo hi mInt : ℕ) {v : ℝ}
    (hv : (lo : ℝ) / (2 : ℝ) ^ sh ≤ v ∧ v ≤ (hi : ℝ) / (2 : ℝ) ^ sh)
    (hlo_gt : mInt * 2 ^ (sh + qSh) < q * lo)
    (hhi_lt : q * hi < (mInt + 1) * 2 ^ (sh + qSh)) :
    ((min (q * lo - mInt * 2 ^ (sh + qSh)) ((mInt + 1) * 2 ^ (sh + qSh) - q * hi) : ℕ) : ℝ) /
        (2 : ℝ) ^ (sh + qSh) ≤
      Real.distInt ((q : ℝ) * (v / (2 : ℝ) ^ qSh)) := by
  have h2tot : (0 : ℝ) < (2 : ℝ) ^ (sh + qSh) := by positivity
  obtain ⟨ht_lo, ht_hi⟩ := scaled_mul_enclosure sh qSh q lo hi hv
  set t := (q : ℝ) * (v / (2 : ℝ) ^ qSh)
  set gap := min (q * lo - mInt * 2 ^ (sh + qSh)) ((mInt + 1) * 2 ^ (sh + qSh) - q * hi)
  have hg1 : (gap : ℝ) ≤ ((q * lo : ℕ) : ℝ) - (mInt : ℝ) * (2 : ℝ) ^ (sh + qSh) := by
    have hc : (gap : ℝ) ≤ ((q * lo - mInt * 2 ^ (sh + qSh) : ℕ) : ℝ) := by
      exact_mod_cast min_le_left _ _
    rw [Nat.cast_sub hlo_gt.le] at hc; push_cast at hc ⊢; exact hc
  have hg2 : (gap : ℝ) ≤ ((mInt : ℝ) + 1) * (2 : ℝ) ^ (sh + qSh) - ((q * hi : ℕ) : ℝ) := by
    have hc : (gap : ℝ) ≤ (((mInt + 1) * 2 ^ (sh + qSh) - q * hi : ℕ) : ℝ) := by
      exact_mod_cast min_le_right _ _
    rw [Nat.cast_sub hhi_lt.le] at hc; push_cast at hc ⊢; exact hc
  rw [Real.distInt_def, div_le_iff₀ h2tot, ← abs_of_pos h2tot, ← abs_mul, sub_mul]
  rcases le_or_gt (round t) (mInt : ℤ) with hle | hgt
  · have hr : (round t : ℝ) ≤ (mInt : ℝ) := by exact_mod_cast hle
    have hmul_r : (round t : ℝ) * (2 : ℝ) ^ (sh + qSh) ≤ (mInt : ℝ) * (2 : ℝ) ^ (sh + qSh) :=
      mul_le_mul_of_nonneg_right hr h2tot.le
    exact le_trans (by linarith) (le_abs_self _)
  · have hr : (mInt : ℝ) + 1 ≤ (round t : ℝ) := by
      exact_mod_cast (by omega : (mInt : ℤ) + 1 ≤ round t)
    have hmul_r :
        ((mInt : ℝ) + 1) * (2 : ℝ) ^ (sh + qSh) ≤ (round t : ℝ) * (2 : ℝ) ^ (sh + qSh) :=
      mul_le_mul_of_nonneg_right hr h2tot.le
    exact le_trans (by linarith) (neg_le_abs _)

/-- Soundness of `checkInhomogCert`: when the certificate evaluates to `true`, the
simultaneous-approximation multiplier bound yields
$c_3 / 2^{\mathrm{twoPowExp}} \le |a x_2 + b x_3 + c x_5 + d x_7 - m_5 x_{\mathrm{5th}} +
x_{\mathrm{inhom}}|$. -/
theorem le_abs_inhomog_of_checkInhomogCert
    {sh qSh abcdBits coef5Bits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi l5thLo l5thHi linhomLo linhomHi q
      a b c d m5 : ℕ}
    {x2 x3 x5 x7 x5th xinhom : ℝ}
    (hcert : checkInhomogCert sh qSh abcdBits coef5Bits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi l5thLo l5thHi linhomLo linhomHi q = true)
    (habcd : (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ abcdBits)
    (hm5 : (m5 : ℝ) ≤ (2 : ℝ) ^ coef5Bits)
    (hx2 : (l2Lo : ℝ) / (2 : ℝ) ^ sh ≤ x2 ∧ x2 ≤ (l2Hi : ℝ) / (2 : ℝ) ^ sh)
    (hx3 : (l3Lo : ℝ) / (2 : ℝ) ^ sh ≤ x3 ∧ x3 ≤ (l3Hi : ℝ) / (2 : ℝ) ^ sh)
    (hx5 : (l5Lo : ℝ) / (2 : ℝ) ^ sh ≤ x5 ∧ x5 ≤ (l5Hi : ℝ) / (2 : ℝ) ^ sh)
    (hx7 : (l7Lo : ℝ) / (2 : ℝ) ^ sh ≤ x7 ∧ x7 ≤ (l7Hi : ℝ) / (2 : ℝ) ^ sh)
    (hx5th : (l5thLo : ℝ) / (2 : ℝ) ^ sh ≤ x5th ∧ x5th ≤ (l5thHi : ℝ) / (2 : ℝ) ^ sh)
    (hxinhom : (linhomLo : ℝ) / (2 : ℝ) ^ sh ≤ xinhom ∧
      xinhom ≤ (linhomHi : ℝ) / (2 : ℝ) ^ sh) :
    (c3Num : ℝ) / (2 : ℝ) ^ twoPowExp ≤
      |(a : ℝ) * x2 + (b : ℝ) * x3 + (c : ℝ) * x5 + (d : ℝ) * x7 -
        (m5 : ℝ) * x5th + xinhom| := by
  rw [checkInhomogCert_def] at hcert
  by_cases hq0 : q = 0
  · subst hq0
    rw [(nat_beq_eq_true 0 0).mpr rfl] at hcert
    exact absurd hcert Bool.false_ne_true
  rw [(nat_beq_eq_false q 0).mpr hq0] at hcert
  simp only [Bool.false_eq_true, ↓reduceIte, nmax_eq_max, nmin_eq_min, nat_add_eq, nat_sub_eq,
    nat_mul_eq, nat_shiftLeft_eq, nat_shiftRight_eq, one_mul] at hcert
  set totSh := sh + qSh
  set half := 2 ^ (totSh - 1)
  set p2 := (q * l2Lo + half) / 2 ^ totSh
  set p3 := (q * l3Lo + half) / 2 ^ totSh
  set p5 := (q * l5Lo + half) / 2 ^ totSh
  set p7 := (q * l7Lo + half) / 2 ^ totSh
  set p5th := (q * l5thLo + half) / 2 ^ totSh
  set e2 := max (q * l2Hi - p2 * 2 ^ totSh) (p2 * 2 ^ totSh - q * l2Lo)
  set e3 := max (q * l3Hi - p3 * 2 ^ totSh) (p3 * 2 ^ totSh - q * l3Lo)
  set e5 := max (q * l5Hi - p5 * 2 ^ totSh) (p5 * 2 ^ totSh - q * l5Lo)
  set e7 := max (q * l7Hi - p7 * 2 ^ totSh) (p7 * 2 ^ totSh - q * l7Lo)
  set e5th := max (q * l5thHi - p5th * 2 ^ totSh) (p5th * 2 ^ totSh - q * l5thLo)
  set eMax := max (max e2 e3) (max e5 e7)
  set errBound := eMax * 2 ^ abcdBits + e5th * 2 ^ coef5Bits
  set mInt := (q * linhomLo) / 2 ^ totSh
  by_cases hcond1 :
      (Nat.ble (mInt * 2 ^ totSh + 1) (q * linhomLo) &&
        Nat.ble (q * linhomHi + 1) ((mInt + 1) * 2 ^ totSh)) = true
  · simp only [hcond1, ↓reduceIte] at hcert
    obtain ⟨hb_lo, hb_hi⟩ := Bool.and_eq_true_iff.mp hcond1
    rw [nat_ble_eq_true] at hb_lo hb_hi
    set gap := min (q * linhomLo - mInt * 2 ^ totSh) ((mInt + 1) * 2 ^ totSh - q * linhomHi)
    by_cases hcond2 : Nat.ble (errBound + 1) gap = true
    · simp only [hcond2, ↓reduceIte, nat_ble_eq_true] at hcert
      rw [nat_ble_eq_true] at hcond2
      have hd2 : Real.distInt ((q : ℝ) * (x2 / (2 : ℝ) ^ qSh)) ≤ (e2 : ℝ) / (2 : ℝ) ^ totSh := by
        simpa only [mul_comm q, totSh, e2] using distInt_mul_div_le sh qSh q l2Lo l2Hi p2 hx2
      have hd3 : Real.distInt ((q : ℝ) * (x3 / (2 : ℝ) ^ qSh)) ≤ (e3 : ℝ) / (2 : ℝ) ^ totSh := by
        simpa only [mul_comm q, totSh, e3] using distInt_mul_div_le sh qSh q l3Lo l3Hi p3 hx3
      have hd5 : Real.distInt ((q : ℝ) * (x5 / (2 : ℝ) ^ qSh)) ≤ (e5 : ℝ) / (2 : ℝ) ^ totSh := by
        simpa only [mul_comm q, totSh, e5] using distInt_mul_div_le sh qSh q l5Lo l5Hi p5 hx5
      have hd7 : Real.distInt ((q : ℝ) * (x7 / (2 : ℝ) ^ qSh)) ≤ (e7 : ℝ) / (2 : ℝ) ^ totSh := by
        simpa only [mul_comm q, totSh, e7] using distInt_mul_div_le sh qSh q l7Lo l7Hi p7 hx7
      have hd5th :
          Real.distInt ((q : ℝ) * (x5th / (2 : ℝ) ^ qSh)) ≤ (e5th : ℝ) / (2 : ℝ) ^ totSh := by
        simpa only [mul_comm q, totSh, e5th] using
          distInt_mul_div_le sh qSh q l5thLo l5thHi p5th hx5th
      have hd_inh : (gap : ℝ) / (2 : ℝ) ^ totSh ≤
          Real.distInt ((q : ℝ) * (xinhom / (2 : ℝ) ^ qSh)) :=
        le_distInt_mul_div sh qSh q linhomLo linhomHi mInt hxinhom
          (Nat.lt_of_succ_le hb_lo) (Nat.lt_of_succ_le hb_hi)
      have he2 : (e2 : ℝ) ≤ (eMax : ℝ) :=
        Nat.cast_le.mpr ((le_max_left e2 e3).trans (le_max_left _ _))
      have he3 : (e3 : ℝ) ≤ (eMax : ℝ) :=
        Nat.cast_le.mpr ((le_max_right e2 e3).trans (le_max_left _ _))
      have he5 : (e5 : ℝ) ≤ (eMax : ℝ) :=
        Nat.cast_le.mpr ((le_max_left e5 e7).trans (le_max_right _ _))
      have he7 : (e7 : ℝ) ≤ (eMax : ℝ) :=
        Nat.cast_le.mpr ((le_max_right e5 e7).trans (le_max_right _ _))
      let η : Fin 5 → ℝ :=
        ![x2 / (2 : ℝ) ^ qSh, x3 / (2 : ℝ) ^ qSh, x5 / (2 : ℝ) ^ qSh,
          x7 / (2 : ℝ) ^ qSh, x5th / (2 : ℝ) ^ qSh]
      let xc : Fin 5 → ℤ := ![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ), -(m5 : ℤ)]
      have hsim := abs_inhomLinearForm_ge_of_mul_distInt q (xinhom / (2 : ℝ) ^ qSh) η xc
      rw [Fin.sum_univ_five, Fin.sum_univ_five] at hsim
      simp only [η, xc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_natCast, Int.cast_neg, abs_neg, Nat.abs_cast] at hsim
      have h2tot_pos : (0 : ℝ) < (2 : ℝ) ^ totSh := by positivity
      have herr_sum :
          (a : ℝ) * Real.distInt ((q : ℝ) * (x2 / (2 : ℝ) ^ qSh)) +
            (b : ℝ) * Real.distInt ((q : ℝ) * (x3 / (2 : ℝ) ^ qSh)) +
            (c : ℝ) * Real.distInt ((q : ℝ) * (x5 / (2 : ℝ) ^ qSh)) +
            (d : ℝ) * Real.distInt ((q : ℝ) * (x7 / (2 : ℝ) ^ qSh)) +
            (m5 : ℝ) * Real.distInt ((q : ℝ) * (x5th / (2 : ℝ) ^ qSh)) ≤
            (errBound : ℝ) / (2 : ℝ) ^ totSh := by
        calc
          _ ≤ (a + b + c + d : ℝ) * ((eMax : ℝ) / (2 : ℝ) ^ totSh) +
                (m5 : ℝ) * ((e5th : ℝ) / (2 : ℝ) ^ totSh) := by
              nlinarith [div_le_div_of_nonneg_right he2 h2tot_pos.le,
                div_le_div_of_nonneg_right he3 h2tot_pos.le,
                div_le_div_of_nonneg_right he5 h2tot_pos.le,
                div_le_div_of_nonneg_right he7 h2tot_pos.le,
                Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b,
                Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) d,
                Nat.cast_nonneg (α := ℝ) m5]
          _ ≤ (errBound : ℝ) / (2 : ℝ) ^ totSh := by
              have h1 := mul_le_mul_of_nonneg_right habcd
                (show (0 : ℝ) ≤ (eMax : ℝ) / (2 : ℝ) ^ totSh by positivity)
              have h2 := mul_le_mul_of_nonneg_right hm5
                (show (0 : ℝ) ≤ (e5th : ℝ) / (2 : ℝ) ^ totSh by positivity)
              have hid : (2 : ℝ) ^ abcdBits * ((eMax : ℝ) / (2 : ℝ) ^ totSh) +
                  (2 : ℝ) ^ coef5Bits * ((e5th : ℝ) / (2 : ℝ) ^ totSh) =
                  (errBound : ℝ) / (2 : ℝ) ^ totSh := by dsimp [errBound]; push_cast; ring
              linarith
      set τ := (a : ℝ) * x2 + (b : ℝ) * x3 + (c : ℝ) * x5 + (d : ℝ) * x7 -
        (m5 : ℝ) * x5th + xinhom
      have hlin_eq : xinhom / (2 : ℝ) ^ qSh +
          ((a : ℝ) * (x2 / (2 : ℝ) ^ qSh) + (b : ℝ) * (x3 / (2 : ℝ) ^ qSh) +
            (c : ℝ) * (x5 / (2 : ℝ) ^ qSh) + (d : ℝ) * (x7 / (2 : ℝ) ^ qSh) +
            -(m5 : ℝ) * (x5th / (2 : ℝ) ^ qSh)) = τ / (2 : ℝ) ^ qSh := by
        dsimp [τ]; ring
      rw [hlin_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ qSh)] at hsim
      have hrem_cast : ((gap - errBound : ℕ) : ℝ) / (2 : ℝ) ^ totSh ≤
          (q : ℝ) * (|τ| / (2 : ℝ) ^ qSh) := by
        rw [Nat.cast_sub (by omega : errBound ≤ gap), sub_div]; linarith
      have hrem_sh : ((gap - errBound : ℕ) : ℝ) ≤ (q : ℝ) * |τ| * (2 : ℝ) ^ sh := by
        have hmul := mul_le_mul_of_nonneg_right hrem_cast h2tot_pos.le
        have hid1 : (((gap - errBound : ℕ) : ℝ) / (2 : ℝ) ^ totSh) * (2 : ℝ) ^ totSh =
            ((gap - errBound : ℕ) : ℝ) := div_mul_cancel₀ _ h2tot_pos.ne'
        have hid2 : (q : ℝ) * (|τ| / (2 : ℝ) ^ qSh) * (2 : ℝ) ^ totSh =
            (q : ℝ) * |τ| * (2 : ℝ) ^ sh := by
          dsimp [totSh]; rw [pow_add]; field_simp
        linarith
      have hcert_real :
          (c3Num : ℝ) * (q : ℝ) * (2 : ℝ) ^ sh ≤
            ((gap - errBound : ℕ) : ℝ) * (2 : ℝ) ^ twoPowExp := by exact_mod_cast hcert
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
      have h2sh_pos : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
      have h2exp_pos : (0 : ℝ) < (2 : ℝ) ^ twoPowExp := by positivity
      rw [div_le_iff₀ h2exp_pos]
      have hcomb : (c3Num : ℝ) * ((q : ℝ) * (2 : ℝ) ^ sh) ≤
          (|τ| * (2 : ℝ) ^ twoPowExp) * ((q : ℝ) * (2 : ℝ) ^ sh) := by
        linarith [mul_le_mul_of_nonneg_right hrem_sh h2exp_pos.le]
      exact le_of_mul_le_mul_right hcomb (mul_pos hq_pos h2sh_pos)
    · simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hcert
  · simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hcert

end Papers.arxiv_2504_19052
