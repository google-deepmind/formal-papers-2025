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

public import PaperLib.Data.Int.KPellBinet
public import Papers.arxiv_2504_19052.FixedPointEngine

/-!
# Certified Dyadic Logarithm Constants and $k$-Pell Linear-Form Certificate Checkers

This module builds on `Papers.arxiv_2504_19052.FixedPointEngine` and
`PaperLib.Data.Int.KPellBinet` to provide kernel-computable pure-`Nat` dyadic fixed-point
enclosures and certificate checkers for the constants in Section 4 of Herbert Batte,
*On the Largest Prime factor of the $k$-generalized Pell numbers* (`arXiv:2504.19052v1`):

1. **Fixed-point division and square root**: `divFixedLo`, `divFixedHi`, `sqrtFixedLo`,
   `sqrtFixedHi` with real-number enclosure proofs.
2. **Machin-type prime logarithm enclosures**: `log2Lo`/`Hi`, `log3Lo`/`Hi`, `log5Lo`/`Hi`,
   `log7Lo`/`Hi` for $\log 2, \log 3, \log 5, \log 7$ via `FixedPointEngine.atanhNatLo`/`Hi`.
3. **Golden ratio constants and $\tau_2 / \log \varphi$ checker**: `logPhiLo`/`Hi`,
   `logTenDivLo`/`Hi` for $\log \varphi$ and $\log(10/(5-\sqrt{5}))$, `rPhiLo`/`Hi` for
   $\varphi^{-2}$, `invFPhiLo`/`Hi` for $10/(5-\sqrt{5})$, and `checkTau2DivLogPhiCert`.
4. **Certified $k$-Pell root and constants**: `checkKPellInvRootBracket`,
   `approxKPellInvRoot`, `kPellInvRootBracket`, `kPellLogAlphaLo`/`Hi`, and
   `kPellNegLogBinetLo`/`Hi` enclosing $(\alpha(k))^{-1}$, $\log \alpha(k)$, and
   $-\log f_k(\alpha(k))$.
5. **Certified $\tau_1(k) / \log \alpha(k)$ checkers**: `checkKPellTau1Cert` and batch checker
   `checkKPellTau1Batch` with universal soundness theorems.

## Source correspondence

Supports Section 4 of `arXiv:2504.19052v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_19052

open Int Real

/-! ### Fixed-Point Division and Square Root -/

/-- Fixed-point quotient lower bound `⌊xLo * 2^sh / yHi⌋` for `x / y`. -/
@[expose] def divFixedLo (sh xLo yHi : ℕ) : ℕ := Nat.div (Nat.shiftLeft xLo sh) yHi

/-- Definitional formula for `divFixedLo`. -/
theorem divFixedLo_def (sh xLo yHi : ℕ) :
    divFixedLo sh xLo yHi = Nat.div (Nat.shiftLeft xLo sh) yHi :=
  rfl

/-- Fixed-point quotient upper bound `⌊xHi * 2^sh / yLo⌋ + 1` for `x / y`. -/
@[expose] def divFixedHi (sh xHi yLo : ℕ) : ℕ := Nat.add (Nat.div (Nat.shiftLeft xHi sh) yLo) 1

/-- Definitional formula for `divFixedHi`. -/
theorem divFixedHi_def (sh xHi yLo : ℕ) :
    divFixedHi sh xHi yLo = Nat.add (Nat.div (Nat.shiftLeft xHi sh) yLo) 1 :=
  rfl

/-- Certified lower bound on `x / y` produced by `divFixedLo`. -/
theorem divFixedLo_le (sh xLo yHi : ℕ) {x y : ℝ}
    (hxLo : (xLo : ℝ) / (2 : ℝ) ^ sh ≤ x) (hy0 : 0 < y) (hyHi : y ≤ (yHi : ℝ) / (2 : ℝ) ^ sh)
    (hyHiPos : 0 < yHi) :
    ((divFixedLo sh xLo yHi : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ x / y := by
  rw [divFixedLo_def, nat_div_eq, nat_shiftLeft_eq]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hyHiR : (0 : ℝ) < (yHi : ℝ) := by exact_mod_cast hyHiPos
  have hnat : ((xLo * 2 ^ sh / yHi : ℕ) : ℝ) * (yHi : ℝ) ≤ (xLo : ℝ) * (2 : ℝ) ^ sh := by
    exact_mod_cast Nat.div_mul_le_self (xLo * 2 ^ sh) yHi
  have hq : ((xLo * 2 ^ sh / yHi : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤
      ((xLo : ℝ) / (2 : ℝ) ^ sh) / ((yHi : ℝ) / (2 : ℝ) ^ sh) := by
    rw [div_div_div_cancel_right₀ h2.ne', div_le_div_iff₀ h2 hyHiR]
    exact hnat
  have hx0 : 0 ≤ (xLo : ℝ) / (2 : ℝ) ^ sh := by positivity
  exact hq.trans (div_le_div₀ (hx0.trans hxLo) hxLo hy0 hyHi)

/-- Certified upper bound on `x / y` produced by `divFixedHi`. -/
theorem le_divFixedHi (sh xHi yLo : ℕ) {x y : ℝ}
    (hxHi : x ≤ (xHi : ℝ) / (2 : ℝ) ^ sh) (hyLo : (yLo : ℝ) / (2 : ℝ) ^ sh ≤ y)
    (hyLoPos : 0 < yLo) :
    x / y ≤ ((divFixedHi sh xHi yLo : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  rw [divFixedHi_def, nat_add_eq, nat_div_eq, nat_shiftLeft_eq]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hyLoR : (0 : ℝ) < (yLo : ℝ) := by exact_mod_cast hyLoPos
  have hyLoDiv : (0 : ℝ) < (yLo : ℝ) / (2 : ℝ) ^ sh := div_pos hyLoR h2
  have hnat : (xHi : ℝ) * (2 : ℝ) ^ sh <
      (yLo : ℝ) * (((xHi * 2 ^ sh / yLo : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ (xHi * 2 ^ sh) hyLoPos
  have hq : ((xHi : ℝ) / (2 : ℝ) ^ sh) / ((yLo : ℝ) / (2 : ℝ) ^ sh) <
      (((xHi * 2 ^ sh / yLo + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ sh := by
    rw [div_div_div_cancel_right₀ h2.ne', div_lt_div_iff₀ hyLoR h2]
    push_cast; linarith
  exact (div_le_div₀ (by positivity) hxHi hyLoDiv hyLo).trans hq.le

private lemma divFixed_enclosure (sh xLo xHi yLo yHi : ℕ) {x y : ℝ}
    (hx : (xLo : ℝ) / (2 : ℝ) ^ sh ≤ x ∧ x ≤ (xHi : ℝ) / (2 : ℝ) ^ sh)
    (hy0 : 0 < y) (hy : (yLo : ℝ) / (2 : ℝ) ^ sh ≤ y ∧ y ≤ (yHi : ℝ) / (2 : ℝ) ^ sh)
    (hyLoPos : 0 < yLo) (hyHiPos : 0 < yHi) :
    ((divFixedLo sh xLo yHi : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ x / y ∧
      x / y ≤ ((divFixedHi sh xHi yLo : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
  ⟨divFixedLo_le sh xLo yHi hx.1 hy0 hy.2 hyHiPos,
    le_divFixedHi sh xHi yLo hx.2 hy.1 hyLoPos⟩

private lemma shiftRight_one_lo_le (sh a : ℕ) {x : ℝ}
    (ha : (a : ℝ) / (2 : ℝ) ^ sh ≤ 2 * x) :
    ((Nat.shiftRight a 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ x := by
  rw [nat_shiftRight_eq, pow_one]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hnat : ((a / 2 : ℕ) : ℝ) * 2 ≤ (a : ℝ) := by exact_mod_cast Nat.div_mul_le_self a 2
  rw [div_le_iff₀ h2] at ha ⊢; linarith

private lemma le_shiftRight_one_hi (sh b : ℕ) {x : ℝ}
    (hb : 2 * x ≤ (b : ℝ) / (2 : ℝ) ^ sh) :
    x ≤ ((Nat.add (Nat.shiftRight b 1) 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  rw [nat_add_eq, nat_shiftRight_eq, pow_one]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hnat : (b : ℝ) < 2 * (((b / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ b (by decide : 0 < 2)
  rw [le_div_iff₀ h2] at hb ⊢; push_cast; linarith

private lemma nat_sub_div_le (sh a b : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hle : (a : ℝ) / (2 : ℝ) ^ sh - (b : ℝ) / (2 : ℝ) ^ sh ≤ z) :
    ((Nat.sub a b : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ z := by
  rw [nat_sub_eq]
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, sub_div]; exact hle
  · rw [show a - b = 0 by omega, Nat.cast_zero, zero_div]; exact hz

private lemma le_nat_sub_div (sh a b : ℕ) {z : ℝ}
    (hba : (b : ℝ) / (2 : ℝ) ^ sh ≤ (a : ℝ) / (2 : ℝ) ^ sh)
    (hle : z ≤ (a : ℝ) / (2 : ℝ) ^ sh - (b : ℝ) / (2 : ℝ) ^ sh) :
    z ≤ ((Nat.sub a b : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hab : b ≤ a := by exact_mod_cast (div_le_div_iff_of_pos_right h2).mp hba
  rw [nat_sub_eq, Nat.cast_sub hab, sub_div]; exact hle

/-- One pure-`Nat` Newton step `⌊(x + ⌊target / x⌋) / 2⌋` for integer square root. -/
@[expose] def sqrtNewtonStep (target x : ℕ) : ℕ :=
  if Nat.beq x 0 then 0 else Nat.shiftRight (Nat.add x (Nat.div target x)) 1

/-- Structurally recursive Newton iteration for integer square root (`O(log log target)` depth). -/
@[expose] def sqrtNewton (target : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | Nat.succ fuel, x => sqrtNewton target fuel (sqrtNewtonStep target x)

/-- Kernel-reducible integer square root `⌊√target⌋` starting from `init` with `fuel` Newton steps,
verified by a constant-time check. -/
@[expose] def sqrtNatWith (target init fuel : ℕ) : ℕ :=
  if Nat.beq target 0 then 0
  else
    let x := sqrtNewton target fuel init
    if Nat.ble (Nat.mul x x) target &&
        Nat.ble (Nat.add target 1) (Nat.mul (Nat.add x 1) (Nat.add x 1)) then x
    else Nat.sqrt target

/-- Definitional formula for `sqrtNatWith`. -/
theorem sqrtNatWith_def (target init fuel : ℕ) :
    sqrtNatWith target init fuel =
      if Nat.beq target 0 then 0
      else
        let x := sqrtNewton target fuel init
        if Nat.ble (Nat.mul x x) target &&
            Nat.ble (Nat.add target 1) (Nat.mul (Nat.add x 1) (Nat.add x 1)) then x
        else Nat.sqrt target := rfl

private lemma sqrtNatWith_bounds (target init fuel : ℕ) :
    sqrtNatWith target init fuel * sqrtNatWith target init fuel ≤ target ∧
      target < (sqrtNatWith target init fuel + 1) * (sqrtNatWith target init fuel + 1) := by
  rw [sqrtNatWith_def]
  by_cases h0 : target = 0
  · subst h0; simp
  · have hb0 : Nat.beq target 0 = false := (nat_beq_eq_false target 0).mpr h0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    set x := sqrtNewton target fuel init
    by_cases hc : (Nat.ble (Nat.mul x x) target &&
        Nat.ble (Nat.add target 1) (Nat.mul (Nat.add x 1) (Nat.add x 1))) = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      rw [nat_ble_eq_true, nat_mul_eq] at h1
      rw [nat_ble_eq_true, nat_add_eq, nat_mul_eq, nat_add_eq] at h2
      exact ⟨h1, by omega⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.sqrt_le target, Nat.lt_succ_sqrt target⟩

/-- Fixed-point square root lower bound `⌊√n * 2^sh⌋`. -/
@[expose] def sqrtFixedLo (sh n : ℕ) : ℕ :=
  sqrtNatWith (Nat.shiftLeft n (Nat.mul 2 sh)) (Nat.shiftLeft (Nat.add n 1) sh) 20

/-- Definitional formula for `sqrtFixedLo`. -/
theorem sqrtFixedLo_def (sh n : ℕ) :
    sqrtFixedLo sh n =
      sqrtNatWith (Nat.shiftLeft n (Nat.mul 2 sh)) (Nat.shiftLeft (Nat.add n 1) sh) 20 := rfl

/-- Fixed-point square root upper bound `⌊√n * 2^sh⌋ + 1`. -/
@[expose] def sqrtFixedHi (sh n : ℕ) : ℕ := Nat.add (sqrtFixedLo sh n) 1

/-- Definitional formula for `sqrtFixedHi`. -/
theorem sqrtFixedHi_def (sh n : ℕ) :
    sqrtFixedHi sh n = Nat.add (sqrtFixedLo sh n) 1 := rfl

/-- Certified enclosure of `Real.sqrt n` produced by `sqrtFixedLo` and `sqrtFixedHi`. -/
theorem sqrtFixed_enclosure (sh n : ℕ) :
    ((sqrtFixedLo sh n : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ Real.sqrt n ∧
      Real.sqrt n ≤ ((sqrtFixedHi sh n : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  rw [sqrtFixedHi_def, sqrtFixedLo_def, nat_add_eq, nat_shiftLeft_eq, nat_mul_eq,
    nat_shiftLeft_eq, nat_add_eq]
  set s := sqrtNatWith (n * 2 ^ (2 * sh)) ((n + 1) * 2 ^ sh) 20
  obtain ⟨hloNat, hhiNat⟩ :=
    sqrtNatWith_bounds (n * 2 ^ (2 * sh)) ((n + 1) * 2 ^ sh) 20
  have hloSq : ((s : ℝ) / (2 : ℝ) ^ sh) ^ 2 ≤ (n : ℝ) := by
    have hR : (s : ℝ) ^ 2 ≤ (n : ℝ) * (2 : ℝ) ^ (2 * sh) := by
      exact_mod_cast (by rw [sq]; exact hloNat : s ^ 2 ≤ n * 2 ^ (2 * sh))
    rw [div_pow, ← pow_mul, mul_comm sh 2]; exact (div_le_iff₀ (by positivity)).mpr hR
  have hhiSq : (n : ℝ) < (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh) ^ 2 := by
    have hR : (n : ℝ) * (2 : ℝ) ^ (2 * sh) < ((s + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (by rw [sq]; exact hhiNat : n * 2 ^ (2 * sh) < (s + 1) ^ 2)
    rw [div_pow, ← pow_mul, mul_comm sh 2]; exact (lt_div_iff₀ (by positivity)).mpr hR
  exact ⟨Real.le_sqrt_of_sq_le hloSq, (Real.sqrt_lt' (by positivity)).mpr hhiSq |>.le⟩

/-! ### Machin-Type Prime Logarithm Enclosures -/

/-- Certified lower bound on `atanh(1 / a)` at fixed-point shift `sh` and depth `depth`. -/
@[expose] def atanhInvLo (sh depth a : ℕ) : ℕ :=
  let uLo := Nat.div (Nat.shiftLeft 1 sh) a
  atanhNatLo sh depth uLo (Nat.add uLo 1)

/-- Certified upper bound on `atanh(1 / a)` at fixed-point shift `sh` and depth `depth`. -/
@[expose] def atanhInvHi (sh depth a : ℕ) : ℕ :=
  atanhNatHi sh depth (Nat.add (Nat.div (Nat.shiftLeft 1 sh) a) 1)

/-- Certified enclosure of `(1 / 2) * log ((1 + 1 / a) / (1 - 1 / a))`
for `3 ≤ a` and `1 ≤ sh`. -/
theorem atanhInv_enclosure (sh depth a : ℕ) (ha : 3 ≤ a) (hsh : 1 ≤ sh) :
    ((atanhInvLo sh depth a : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤
        (1 / 2 : ℝ) * Real.log ((1 + 1 / (a : ℝ)) / (1 - 1 / (a : ℝ))) ∧
      (1 / 2 : ℝ) * Real.log ((1 + 1 / (a : ℝ)) / (1 - 1 / (a : ℝ))) ≤
        ((atanhInvHi sh depth a : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  have haPos : 0 < a := by omega
  have hu0 : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
  have hu1 : 1 / (a : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < a))
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have huLo : ((Nat.div (Nat.shiftLeft 1 sh) a : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ 1 / (a : ℝ) := by
    rw [nat_div_eq, nat_shiftLeft_eq, one_mul, div_le_div_iff₀ h2 (by positivity), one_mul]
    exact_mod_cast Nat.div_mul_le_self (2 ^ sh) a
  have huHi : 1 / (a : ℝ) ≤
      ((Nat.add (Nat.div (Nat.shiftLeft 1 sh) a) 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
    rw [nat_add_eq, nat_div_eq, nat_shiftLeft_eq, one_mul, div_le_div_iff₀ (by positivity) h2,
      one_mul]
    have hnat : (2 : ℝ) ^ sh < (a : ℝ) * (((2 ^ sh / a : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (2 ^ sh) haPos
    push_cast; linarith
  have hcond : Nat.add (Nat.div (Nat.shiftLeft 1 sh) a) 1 < 2 ^ sh := by
    rw [nat_add_eq, nat_div_eq, nat_shiftLeft_eq, one_mul]
    have hpow2 : 2 ≤ 2 ^ sh := Nat.le_self_pow (by omega) 2
    have h1 : 3 * (2 ^ sh / a) ≤ a * (2 ^ sh / a) := Nat.mul_le_mul_right _ ha
    have h2' : a * (2 ^ sh / a) ≤ 2 ^ sh := Nat.mul_div_le (2 ^ sh) a
    omega
  exact ⟨atanhNatLo_le sh depth _ _ hu0 hu1 huLo huHi, le_atanhNatHi sh depth _ hu0 huHi hcond⟩

private lemma atanhInv_eq_log_div {a : ℝ} (ha : 1 < a) :
    (1 / 2 : ℝ) * Real.log ((1 + 1 / a) / (1 - 1 / a)) =
      (1 / 2 : ℝ) * (Real.log (a + 1) - Real.log (a - 1)) := by
  have ha0 : a ≠ 0 := by linarith
  rw [show (1 + 1 / a) / (1 - 1 / a) = (a + 1) / (a - 1) by field_simp,
    Real.log_div (by linarith) (by linarith)]

private lemma machin_L31_eq :
    (1 / 2 : ℝ) * Real.log ((1 + 1 / (31 : ℝ)) / (1 - 1 / (31 : ℝ))) =
      (1 / 2 : ℝ) * (4 * Real.log 2 - Real.log 3 - Real.log 5) := by
  rw [atanhInv_eq_log_div (by norm_num),
    show (31 : ℝ) + 1 = (2 : ℝ) ^ 5 by norm_num, Real.log_pow,
    show (31 : ℝ) - 1 = 2 * 3 * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  norm_num; ring

private lemma machin_L49_eq :
    (1 / 2 : ℝ) * Real.log ((1 + 1 / (49 : ℝ)) / (1 - 1 / (49 : ℝ))) =
      (1 / 2 : ℝ) * (2 * Real.log 5 - 3 * Real.log 2 - Real.log 3) := by
  rw [atanhInv_eq_log_div (by norm_num),
    show (49 : ℝ) + 1 = 2 * (5 : ℝ) ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, show (49 : ℝ) - 1 = (2 : ℝ) ^ 4 * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num; ring

private lemma machin_L161_eq :
    (1 / 2 : ℝ) * Real.log ((1 + 1 / (161 : ℝ)) / (1 - 1 / (161 : ℝ))) =
      (1 / 2 : ℝ) * (4 * Real.log 3 - 4 * Real.log 2 - Real.log 5) := by
  rw [atanhInv_eq_log_div (by norm_num),
    show (161 : ℝ) + 1 = 2 * (3 : ℝ) ^ 4 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, show (161 : ℝ) - 1 = (2 : ℝ) ^ 5 * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num; ring

private lemma machin_L97_eq :
    (1 / 2 : ℝ) * Real.log ((1 + 1 / (97 : ℝ)) / (1 - 1 / (97 : ℝ))) =
      (1 / 2 : ℝ) * (2 * Real.log 7 - 4 * Real.log 2 - Real.log 3) := by
  rw [atanhInv_eq_log_div (by norm_num),
    show (97 : ℝ) + 1 = 2 * (7 : ℝ) ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, show (97 : ℝ) - 1 = (2 : ℝ) ^ 5 * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num; ring

/-- Certified lower bound for `2^sh * Real.log 2`. -/
@[expose] def log2Lo (sh depth : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul 14 (atanhInvLo sh depth 31))
    (Nat.mul 10 (atanhInvLo sh depth 49))) (Nat.mul 6 (atanhInvLo sh depth 161))

/-- Certified upper bound for `2^sh * Real.log 2`. -/
@[expose] def log2Hi (sh depth : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul 14 (atanhInvHi sh depth 31))
    (Nat.mul 10 (atanhInvHi sh depth 49))) (Nat.mul 6 (atanhInvHi sh depth 161))

/-- Certified lower bound for `2^sh * Real.log 3`. -/
@[expose] def log3Lo (sh depth : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul 22 (atanhInvLo sh depth 31))
    (Nat.mul 16 (atanhInvLo sh depth 49))) (Nat.mul 10 (atanhInvLo sh depth 161))

/-- Certified upper bound for `2^sh * Real.log 3`. -/
@[expose] def log3Hi (sh depth : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul 22 (atanhInvHi sh depth 31))
    (Nat.mul 16 (atanhInvHi sh depth 49))) (Nat.mul 10 (atanhInvHi sh depth 161))

/-- Certified lower bound for `2^sh * Real.log 5`. -/
@[expose] def log5Lo (sh depth : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul 32 (atanhInvLo sh depth 31))
    (Nat.mul 24 (atanhInvLo sh depth 49))) (Nat.mul 14 (atanhInvLo sh depth 161))

/-- Certified upper bound for `2^sh * Real.log 5`. -/
@[expose] def log5Hi (sh depth : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul 32 (atanhInvHi sh depth 31))
    (Nat.mul 24 (atanhInvHi sh depth 49))) (Nat.mul 14 (atanhInvHi sh depth 161))

/-- Certified lower bound for `2^sh * Real.log 7`. -/
@[expose] def log7Lo (sh depth : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.mul 39 (atanhInvLo sh depth 31))
    (Nat.mul 28 (atanhInvLo sh depth 49))) (Nat.mul 17 (atanhInvLo sh depth 161)))
    (atanhInvLo sh depth 97)

/-- Certified upper bound for `2^sh * Real.log 7`. -/
@[expose] def log7Hi (sh depth : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.mul 39 (atanhInvHi sh depth 31))
    (Nat.mul 28 (atanhInvHi sh depth 49))) (Nat.mul 17 (atanhInvHi sh depth 161)))
    (atanhInvHi sh depth 97)

private lemma machin3_enclosure (sh depth c1 c2 c3 : ℕ) (hsh : 1 ≤ sh) {v : ℝ}
    (hv : v = (c1 : ℝ) * ((1 / 2 : ℝ) * Real.log ((1 + 1 / (31 : ℝ)) / (1 - 1 / (31 : ℝ)))) +
      (c2 : ℝ) * ((1 / 2 : ℝ) * Real.log ((1 + 1 / (49 : ℝ)) / (1 - 1 / (49 : ℝ)))) +
      (c3 : ℝ) * ((1 / 2 : ℝ) * Real.log ((1 + 1 / (161 : ℝ)) / (1 - 1 / (161 : ℝ))))) :
    ((Nat.add (Nat.add (Nat.mul c1 (atanhInvLo sh depth 31))
        (Nat.mul c2 (atanhInvLo sh depth 49)))
        (Nat.mul c3 (atanhInvLo sh depth 161)) : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ v ∧
      v ≤ ((Nat.add (Nat.add (Nat.mul c1 (atanhInvHi sh depth 31))
        (Nat.mul c2 (atanhInvHi sh depth 49)))
        (Nat.mul c3 (atanhInvHi sh depth 161)) : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  have h31 := atanhInv_enclosure sh depth 31 (by omega) hsh
  have h49 := atanhInv_enclosure sh depth 49 (by omega) hsh
  have h161 := atanhInv_enclosure sh depth 161 (by omega) hsh
  have hL : ((Nat.add (Nat.add (Nat.mul c1 (atanhInvLo sh depth 31))
        (Nat.mul c2 (atanhInvLo sh depth 49)))
        (Nat.mul c3 (atanhInvLo sh depth 161)) : ℕ) : ℝ) / (2 : ℝ) ^ sh =
      (c1 : ℝ) * ((atanhInvLo sh depth 31 : ℝ) / (2 : ℝ) ^ sh) +
      (c2 : ℝ) * ((atanhInvLo sh depth 49 : ℝ) / (2 : ℝ) ^ sh) +
      (c3 : ℝ) * ((atanhInvLo sh depth 161 : ℝ) / (2 : ℝ) ^ sh) := by
    simp only [nat_add_eq, nat_mul_eq]; push_cast; ring
  have hR : ((Nat.add (Nat.add (Nat.mul c1 (atanhInvHi sh depth 31))
        (Nat.mul c2 (atanhInvHi sh depth 49)))
        (Nat.mul c3 (atanhInvHi sh depth 161)) : ℕ) : ℝ) / (2 : ℝ) ^ sh =
      (c1 : ℝ) * ((atanhInvHi sh depth 31 : ℝ) / (2 : ℝ) ^ sh) +
      (c2 : ℝ) * ((atanhInvHi sh depth 49 : ℝ) / (2 : ℝ) ^ sh) +
      (c3 : ℝ) * ((atanhInvHi sh depth 161 : ℝ) / (2 : ℝ) ^ sh) := by
    simp only [nat_add_eq, nat_mul_eq]; push_cast; ring
  rw [hL, hR, hv]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h31.1 (Nat.cast_nonneg c1),
      mul_le_mul_of_nonneg_left h49.1 (Nat.cast_nonneg c2),
      mul_le_mul_of_nonneg_left h161.1 (Nat.cast_nonneg c3)],
    by linarith [mul_le_mul_of_nonneg_left h31.2 (Nat.cast_nonneg c1),
      mul_le_mul_of_nonneg_left h49.2 (Nat.cast_nonneg c2),
      mul_le_mul_of_nonneg_left h161.2 (Nat.cast_nonneg c3)]⟩

/-- Certified enclosure of `Real.log 2` for `1 ≤ sh`. -/
theorem log2_enclosure (sh depth : ℕ) (hsh : 1 ≤ sh) :
    ((log2Lo sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 2 ∧
      Real.log 2 ≤ ((log2Hi sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
  machin3_enclosure sh depth 14 10 6 hsh
    (by rw [machin_L31_eq, machin_L49_eq, machin_L161_eq]; norm_num; ring)

/-- Certified enclosure of `Real.log 3` for `1 ≤ sh`. -/
theorem log3_enclosure (sh depth : ℕ) (hsh : 1 ≤ sh) :
    ((log3Lo sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 3 ∧
      Real.log 3 ≤ ((log3Hi sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
  machin3_enclosure sh depth 22 16 10 hsh
    (by rw [machin_L31_eq, machin_L49_eq, machin_L161_eq]; norm_num; ring)

/-- Certified enclosure of `Real.log 5` for `1 ≤ sh`. -/
theorem log5_enclosure (sh depth : ℕ) (hsh : 1 ≤ sh) :
    ((log5Lo sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 5 ∧
      Real.log 5 ≤ ((log5Hi sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
  machin3_enclosure sh depth 32 24 14 hsh
    (by rw [machin_L31_eq, machin_L49_eq, machin_L161_eq]; norm_num; ring)

/-- Certified enclosure of `Real.log 7` for `1 ≤ sh`. -/
theorem log7_enclosure (sh depth : ℕ) (hsh : 1 ≤ sh) :
    ((log7Lo sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 7 ∧
      Real.log 7 ≤ ((log7Hi sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  have hm := machin3_enclosure sh depth 39 28 17 hsh (v := Real.log 7 -
    (1 / 2 : ℝ) * Real.log ((1 + 1 / (97 : ℝ)) / (1 - 1 / (97 : ℝ))))
    (by rw [machin_L31_eq, machin_L49_eq, machin_L161_eq, machin_L97_eq]; norm_num; ring)
  have h97 := atanhInv_enclosure sh depth 97 (by omega) hsh
  simp only [log7Lo, log7Hi, nat_add_eq, Nat.cast_add, add_div] at hm ⊢
  exact ⟨by linarith [hm.1, h97.1], by linarith [hm.2, h97.2]⟩

/-! ### Golden Ratio Constants and $\tau_2 / \log \varphi$ Checker -/

/-- Certified lower bound for `2^sh * Real.log Real.goldenRatio`. -/
@[expose] def logPhiLo (sh depth : ℕ) : ℕ :=
  let s5Lo := sqrtFixedLo sh 5
  let s5Hi := Nat.add s5Lo 1
  let numLo := Nat.sub s5Lo (Nat.shiftLeft 2 sh)
  let numHi := Nat.sub s5Hi (Nat.shiftLeft 2 sh)
  let denLo := Nat.add s5Lo (Nat.shiftLeft 6 sh)
  let denHi := Nat.add s5Hi (Nat.shiftLeft 6 sh)
  Nat.div (Nat.add (Nat.mul 2 (log2Lo sh depth))
    (Nat.mul 2 (atanhNatLo sh depth (divFixedLo sh numLo denHi) (divFixedHi sh numHi denLo)))) 3

/-- Certified upper bound for `2^sh * Real.log Real.goldenRatio`. -/
@[expose] def logPhiHi (sh depth : ℕ) : ℕ :=
  let s5Lo := sqrtFixedLo sh 5
  let s5Hi := Nat.add s5Lo 1
  let numHi := Nat.sub s5Hi (Nat.shiftLeft 2 sh)
  let denLo := Nat.add s5Lo (Nat.shiftLeft 6 sh)
  Nat.add (Nat.div (Nat.add (Nat.mul 2 (log2Hi sh depth))
    (Nat.mul 2 (atanhNatHi sh depth (divFixedHi sh numHi denLo)))) 3) 1

private lemma two_mul_twoPow_le_sqrt5 (sh : ℕ) : Nat.shiftLeft 2 sh ≤ sqrtFixedLo sh 5 := by
  simp only [sqrtFixedLo_def, nat_shiftLeft_eq, nat_mul_eq, nat_add_eq]
  have hhi := (sqrtNatWith_bounds (5 * 2 ^ (2 * sh)) ((5 + 1) * 2 ^ sh) 20).2
  have h : (2 * 2 ^ sh) * (2 * 2 ^ sh) = 4 * 2 ^ (2 * sh) := by
    rw [show 2 * sh = sh + sh by omega, pow_add]; ring
  nlinarith

private lemma sqrt5_hi_lt_three_mul_twoPow (sh : ℕ) (hsh : 1 ≤ sh) :
    sqrtFixedHi sh 5 < Nat.shiftLeft 3 sh := by
  simp only [sqrtFixedHi_def, sqrtFixedLo_def, nat_add_eq, nat_shiftLeft_eq, nat_mul_eq]
  have hpow : 2 ≤ 2 ^ sh := Nat.le_self_pow (by omega) 2
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 3 * 2 ^ sh = m + 1 := ⟨3 * 2 ^ sh - 1, by omega⟩
  have hlo := (sqrtNatWith_bounds (5 * 2 ^ (2 * sh)) ((5 + 1) * 2 ^ sh) 20).1
  have hlt : 5 * 2 ^ (2 * sh) < m * m := by
    rw [show 2 ^ (2 * sh) = (2 ^ sh) ^ 2 by rw [mul_comm, pow_mul]]
    nlinarith
  nlinarith

/-- Certified enclosure of `Real.log Real.goldenRatio` for `1 ≤ sh`. -/
theorem logPhi_enclosure (sh depth : ℕ) (hsh : 1 ≤ sh) :
    ((logPhiLo sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ Real.log goldenRatio ∧
      Real.log goldenRatio ≤ ((logPhiHi sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  have hs5 := sqrtFixed_enclosure sh 5
  have hs5hi_le : Real.sqrt 5 ≤ ((sqrtFixedLo sh 5 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
    simpa [sqrtFixedHi_def, nat_add_eq] using hs5.2
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  let u := (Real.sqrt 5 - 2) / (Real.sqrt 5 + 6)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one (by positivity)]; linarith
  have hφ_cube : goldenRatio ^ 3 = 2 + Real.sqrt 5 := by
    have hsq := Real.goldenRatio_sq
    calc goldenRatio ^ 3 = (goldenRatio + 1) * goldenRatio := by rw [← hsq]; ring
      _ = 2 * goldenRatio + 1 := by linear_combination hsq
      _ = 2 + Real.sqrt 5 := by rw [Real.goldenRatio]; ring
  have hlog_id : 3 * Real.log goldenRatio =
      2 * Real.log 2 + 2 * ((1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))) := by
    have hden : Real.sqrt 5 + 6 ≠ 0 := by positivity
    rw [show (1 + u) / (1 - u) = (2 + Real.sqrt 5) / 4 by dsimp [u]; field_simp; ring, ← hφ_cube]
    conv_rhs =>
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hs5_ge : 2 * 2 ^ sh ≤ sqrtFixedLo sh 5 := by
    simpa only [nat_shiftLeft_eq] using two_mul_twoPow_le_sqrt5 sh
  have hs5_lt : sqrtFixedLo sh 5 + 1 < 3 * 2 ^ sh := by
    simpa only [sqrtFixedHi_def, nat_add_eq, nat_shiftLeft_eq] using
      sqrt5_hi_lt_three_mul_twoPow sh hsh
  set s5Lo := sqrtFixedLo sh 5
  set s5Hi := Nat.add s5Lo 1
  set numLo := Nat.sub s5Lo (Nat.shiftLeft 2 sh)
  set numHi := Nat.sub s5Hi (Nat.shiftLeft 2 sh)
  set denLo := Nat.add s5Lo (Nat.shiftLeft 6 sh)
  set denHi := Nat.add s5Hi (Nat.shiftLeft 6 sh)
  have hnumLo_eq : numLo = s5Lo - 2 * 2 ^ sh := by
    change Nat.sub s5Lo (Nat.shiftLeft 2 sh) = _; rw [nat_sub_eq, nat_shiftLeft_eq]
  have hnumHi_eq : numHi = s5Hi - 2 * 2 ^ sh := by
    change Nat.sub s5Hi (Nat.shiftLeft 2 sh) = _; rw [nat_sub_eq, nat_shiftLeft_eq]
  have hdenLo_eq : denLo = s5Lo + 6 * 2 ^ sh := by
    change Nat.add s5Lo (Nat.shiftLeft 6 sh) = _; rw [nat_add_eq, nat_shiftLeft_eq]
  have hdenHi_eq : denHi = s5Hi + 6 * 2 ^ sh := by
    change Nat.add s5Hi (Nat.shiftLeft 6 sh) = _; rw [nat_add_eq, nat_shiftLeft_eq]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hnumLo : (numLo : ℝ) / (2 : ℝ) ^ sh ≤ Real.sqrt 5 - 2 := by
    rw [hnumLo_eq, Nat.cast_sub hs5_ge]; push_cast
    rw [sub_div, mul_div_cancel_right₀ _ h2.ne']; linarith [hs5.1]
  have hnumHi : Real.sqrt 5 - 2 ≤ (numHi : ℝ) / (2 : ℝ) ^ sh := by
    have hs5Hi_ge : 2 * 2 ^ sh ≤ s5Hi := by change 2 * 2 ^ sh ≤ s5Lo + 1; omega
    rw [hnumHi_eq, Nat.cast_sub hs5Hi_ge]; push_cast
    rw [sub_div, mul_div_cancel_right₀ _ h2.ne']; linarith
  have hdenLo : (denLo : ℝ) / (2 : ℝ) ^ sh ≤ Real.sqrt 5 + 6 := by
    rw [hdenLo_eq]; push_cast; rw [add_div, mul_div_cancel_right₀ _ h2.ne']; linarith [hs5.1]
  have hdenHi : Real.sqrt 5 + 6 ≤ (denHi : ℝ) / (2 : ℝ) ^ sh := by
    rw [hdenHi_eq]; push_cast; rw [add_div, mul_div_cancel_right₀ _ h2.ne']; linarith
  have hu := divFixed_enclosure sh numLo numHi denLo denHi ⟨hnumLo, hnumHi⟩
    (by positivity) ⟨hdenLo, hdenHi⟩ (by rw [hdenLo_eq]; positivity) (by rw [hdenHi_eq]; positivity)
  have huHi_lt : divFixedHi sh numHi denLo < 2 ^ sh := by
    rw [divFixedHi_def, nat_add_eq, nat_div_eq, nat_shiftLeft_eq]
    have hnum_le : numHi ≤ 2 ^ sh := by
      rw [hnumHi_eq]; change s5Lo + 1 - 2 * 2 ^ sh ≤ 2 ^ sh; omega
    have hden_ge : 8 * 2 ^ sh ≤ denLo := by rw [hdenLo_eq]; omega
    have hdiv_le : numHi * 2 ^ sh / denLo ≤ 2 ^ sh / 8 := by
      refine (Nat.div_le_div_right (Nat.mul_le_mul_right _ hnum_le)).trans
        ((Nat.div_le_div_left hden_ge (by positivity)).trans_eq ?_)
      exact Nat.mul_div_mul_right (2 ^ sh) 8 (by positivity)
    have hpow : 2 ≤ 2 ^ sh := Nat.le_self_pow (by omega) 2
    omega
  have hata := And.intro (atanhNatLo_le sh depth _ _ hu0 hu1 hu.1 hu.2)
    (le_atanhNatHi sh depth _ hu0 hu.2 huHi_lt)
  have hlog2 := log2_enclosure sh depth hsh
  set tLo := Nat.add (Nat.mul 2 (log2Lo sh depth))
    (Nat.mul 2 (atanhNatLo sh depth (divFixedLo sh numLo denHi) (divFixedHi sh numHi denLo)))
  set tHi := Nat.add (Nat.mul 2 (log2Hi sh depth))
    (Nat.mul 2 (atanhNatHi sh depth (divFixedHi sh numHi denLo)))
  have h3Lo : (tLo : ℝ) / (2 : ℝ) ^ sh ≤ 3 * Real.log goldenRatio := by
    rw [hlog_id]; dsimp [tLo]; push_cast
    conv_lhs => rw [add_div, mul_div_assoc, mul_div_assoc]
    linarith [hlog2.1, hata.1]
  have h3Hi : 3 * Real.log goldenRatio ≤ (tHi : ℝ) / (2 : ℝ) ^ sh := by
    rw [hlog_id]; dsimp [tHi]; push_cast
    conv_rhs => rw [add_div, mul_div_assoc, mul_div_assoc]
    linarith [hlog2.2, hata.2]
  constructor
  · change ((Nat.div tLo 3 : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ Real.log goldenRatio
    have hnat : ((Nat.div tLo 3 : ℕ) : ℝ) * 3 ≤ (tLo : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self tLo 3
    rw [div_le_iff₀ h2] at h3Lo ⊢; linarith
  · change Real.log goldenRatio ≤ ((Nat.add (Nat.div tHi 3) 1 : ℕ) : ℝ) / (2 : ℝ) ^ sh
    have hnat : (tHi : ℝ) < 3 * (((Nat.div tHi 3 : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ tHi (by decide : 0 < 3)
    rw [le_div_iff₀ h2] at h3Hi ⊢; push_cast; linarith

private lemma ten_div_five_sub_sqrt_five_eq_sqrt_mul_phi :
    (10 : ℝ) / (5 - Real.sqrt 5) = Real.sqrt 5 * goldenRatio := by
  have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_ne : (5 : ℝ) - Real.sqrt 5 ≠ 0 := by
    have : Real.sqrt 5 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  rw [div_eq_iff h5_ne, Real.goldenRatio]
  calc (10 : ℝ) = ((5 + Real.sqrt 5) * (5 - Real.sqrt 5)) / 2 := by
        rw [show (5 + Real.sqrt 5) * (5 - Real.sqrt 5) = 25 - Real.sqrt 5 ^ 2 by ring, hsqrt5]
        norm_num
    _ = Real.sqrt 5 * ((1 + Real.sqrt 5) / 2) * (5 - Real.sqrt 5) := by
        have : Real.sqrt 5 * (1 + Real.sqrt 5) = Real.sqrt 5 ^ 2 + Real.sqrt 5 := by ring
        rw [mul_div_assoc', this, hsqrt5]; ring

private lemma log_ten_div_five_sub_sqrt_five_eq :
    Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) = (1 / 2 : ℝ) * Real.log 5 + Real.log goldenRatio := by
  rw [ten_div_five_sub_sqrt_five_eq_sqrt_mul_phi,
    Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne' Real.goldenRatio_pos.ne',
    Real.log_sqrt (by norm_num)]
  ring

/-- Certified lower bound for `2^sh * Real.log (10 / (5 - Real.sqrt 5))`. -/
@[expose] def logTenDivLo (sh depth : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight (log5Lo sh depth) 1) (logPhiLo sh depth)

/-- Certified upper bound for `2^sh * Real.log (10 / (5 - Real.sqrt 5))`. -/
@[expose] def logTenDivHi (sh depth : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.shiftRight (log5Hi sh depth) 1) 1) (logPhiHi sh depth)

/-- Certified enclosure of `Real.log (10 / (5 - Real.sqrt 5))` for `1 ≤ sh`. -/
theorem logTenDiv_enclosure (sh depth : ℕ) (hsh : 1 ≤ sh) :
    ((logTenDivLo sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) ∧
      Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) ≤
        ((logTenDivHi sh depth : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  have h5 := log5_enclosure sh depth hsh
  have hphi := logPhi_enclosure sh depth hsh
  rw [log_ten_div_five_sub_sqrt_five_eq]
  constructor
  · rw [logTenDivLo, nat_add_eq, Nat.cast_add, add_div]
    exact add_le_add (shiftRight_one_lo_le sh _ (by linarith [h5.1])) hphi.1
  · rw [logTenDivHi, nat_add_eq, Nat.cast_add, add_div]
    exact add_le_add (le_shiftRight_one_hi sh _ (by linarith [h5.2])) hphi.2

/-- Certified lower bound for `2^sh * (Real.goldenRatio ^ 2)⁻¹`. -/
@[expose]
def rPhiLo (sh : ℕ) : ℕ := Nat.shiftRight (Nat.sub (Nat.shiftLeft 3 sh) (sqrtFixedHi sh 5)) 1

/-- Certified upper bound for `2^sh * (Real.goldenRatio ^ 2)⁻¹`. -/
@[expose] def rPhiHi (sh : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight (Nat.sub (Nat.shiftLeft 3 sh) (sqrtFixedLo sh 5)) 1) 1

private lemma goldenRatio_sq_inv_eq : (goldenRatio ^ 2)⁻¹ = (3 - Real.sqrt 5) / 2 := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Real.goldenRatio_sq_eq]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- Certified enclosure of `(Real.goldenRatio ^ 2)⁻¹` for `1 ≤ sh`. -/
theorem rPhi_enclosure (sh : ℕ) (hsh : 1 ≤ sh) :
    ((rPhiLo sh : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ (goldenRatio ^ 2)⁻¹ ∧
      (goldenRatio ^ 2)⁻¹ ≤ ((rPhiHi sh : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  rw [goldenRatio_sq_inv_eq]
  have hs5 : ((sqrtFixedLo sh 5 : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ Real.sqrt 5 ∧
      Real.sqrt 5 ≤ ((sqrtFixedHi sh 5 : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
    simpa using sqrtFixed_enclosure sh 5
  have hlt : sqrtFixedHi sh 5 < 3 * 2 ^ sh := by
    simpa only [nat_shiftLeft_eq] using sqrt5_hi_lt_three_mul_twoPow sh hsh
  have hle_lo : sqrtFixedLo sh 5 ≤ 3 * 2 ^ sh := by
    rw [sqrtFixedHi_def, nat_add_eq] at hlt; omega
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  constructor
  · refine shiftRight_one_lo_le sh _ ?_
    rw [nat_sub_eq, nat_shiftLeft_eq, Nat.cast_sub hlt.le, div_le_iff₀ h2]; push_cast
    linarith [(le_div_iff₀ h2).mp hs5.2]
  · refine le_shiftRight_one_hi sh _ ?_
    rw [nat_sub_eq, nat_shiftLeft_eq, Nat.cast_sub hle_lo, le_div_iff₀ h2]; push_cast
    linarith [(div_le_iff₀ h2).mp hs5.1]

/-- Certified lower bound for `2^sh * (10 / (5 - Real.sqrt 5))`. -/
@[expose]
def invFPhiLo (sh : ℕ) : ℕ := Nat.shiftRight (Nat.add (Nat.shiftLeft 5 sh) (sqrtFixedLo sh 5)) 1

/-- Certified upper bound for `2^sh * (10 / (5 - Real.sqrt 5))`. -/
@[expose] def invFPhiHi (sh : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight (Nat.add (Nat.shiftLeft 5 sh) (sqrtFixedHi sh 5)) 1) 1

private lemma ten_div_five_sub_sqrt_five_eq_five_add :
    (10 : ℝ) / (5 - Real.sqrt 5) = (5 + Real.sqrt 5) / 2 := by
  rw [ten_div_five_sub_sqrt_five_eq_sqrt_mul_phi, Real.goldenRatio]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- Certified enclosure of `10 / (5 - Real.sqrt 5)` for any `sh`. -/
theorem invFPhi_enclosure (sh : ℕ) :
    ((invFPhiLo sh : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ (10 : ℝ) / (5 - Real.sqrt 5) ∧
      (10 : ℝ) / (5 - Real.sqrt 5) ≤ ((invFPhiHi sh : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  rw [ten_div_five_sub_sqrt_five_eq_five_add]
  have hs5 : ((sqrtFixedLo sh 5 : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ Real.sqrt 5 ∧
      Real.sqrt 5 ≤ ((sqrtFixedHi sh 5 : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
    simpa using sqrtFixed_enclosure sh 5
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  constructor
  · refine shiftRight_one_lo_le sh _ ?_
    rw [nat_add_eq, nat_shiftLeft_eq, div_le_iff₀ h2]; push_cast
    linarith [(div_le_iff₀ h2).mp hs5.1]
  · refine le_shiftRight_one_hi sh _ ?_
    rw [nat_add_eq, nat_shiftLeft_eq, le_div_iff₀ h2]; push_cast
    linarith [(le_div_iff₀ h2).mp hs5.2]

private lemma invFPhiLo_pos (sh : ℕ) : 0 < invFPhiLo sh := by
  rw [invFPhiLo, nat_shiftRight_eq, pow_one, nat_add_eq, nat_shiftLeft_eq]
  have h1 : 1 ≤ 2 ^ sh := Nat.one_le_pow sh 2 (by decide)
  omega

/-- Pure-`Nat` certificate checker for a 4-variable ratio-normalized inhomogeneous linear form. -/
@[expose] def checkDivLogInhomogCert (sh abcdBits c3Num twoPowExp
    l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi dLo dHi inhLo inhHi q : ℕ) : Bool :=
  if Nat.ble 1 sh && Nat.ble 1 dLo then
    let one := Nat.shiftLeft 1 sh
    checkInhomogCert sh 0 abcdBits 0 c3Num twoPowExp
      (divFixedLo sh l2Lo dHi) (divFixedHi sh l2Hi dLo)
      (divFixedLo sh l3Lo dHi) (divFixedHi sh l3Hi dLo)
      (divFixedLo sh l5Lo dHi) (divFixedHi sh l5Hi dLo)
      (divFixedLo sh l7Lo dHi) (divFixedHi sh l7Hi dLo)
      one one
      (divFixedLo sh inhLo dHi) (divFixedHi sh inhHi dLo) q
  else false

/-- Definitional formula for `checkDivLogInhomogCert`. -/
theorem checkDivLogInhomogCert_def (sh abcdBits c3Num twoPowExp
    l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi dLo dHi inhLo inhHi q : ℕ) :
    checkDivLogInhomogCert sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi dLo dHi inhLo inhHi q =
      if Nat.ble 1 sh && Nat.ble 1 dLo then
        let one := Nat.shiftLeft 1 sh
        checkInhomogCert sh 0 abcdBits 0 c3Num twoPowExp
          (divFixedLo sh l2Lo dHi) (divFixedHi sh l2Hi dLo)
          (divFixedLo sh l3Lo dHi) (divFixedHi sh l3Hi dLo)
          (divFixedLo sh l5Lo dHi) (divFixedHi sh l5Hi dLo)
          (divFixedLo sh l7Lo dHi) (divFixedHi sh l7Hi dLo)
          one one (divFixedLo sh inhLo dHi) (divFixedHi sh inhHi dLo) q
      else false :=
  rfl

private lemma checkInhomogCert_coef5Bits_congr_one
    (sh abcdBits c5A c5B c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi linhomLo linhomHi q : ℕ)
    (hsh : 1 ≤ sh) :
    checkInhomogCert sh 0 abcdBits c5A c3Num twoPowExp
        l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi (Nat.shiftLeft 1 sh) (Nat.shiftLeft 1 sh)
        linhomLo linhomHi q =
      checkInhomogCert sh 0 abcdBits c5B c3Num twoPowExp
        l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi (Nat.shiftLeft 1 sh) (Nat.shiftLeft 1 sh)
        linhomLo linhomHi q := by
  simp only [checkInhomogCert_def, add_zero, nat_shiftLeft_eq, nat_shiftRight_eq,
    nat_mul_eq, nat_add_eq, nat_sub_eq, one_mul]
  have hp : (q * 2 ^ sh + 2 ^ (sh - 1)) / 2 ^ sh = q := by
    have hlt : 2 ^ (sh - 1) < 2 ^ sh := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  have he5 : (if Nat.ble (q * 2 ^ sh - (q * 2 ^ sh + 2 ^ (sh - 1)) / 2 ^ sh * 2 ^ sh)
      ((q * 2 ^ sh + 2 ^ (sh - 1)) / 2 ^ sh * 2 ^ sh - q * 2 ^ sh)
    then (q * 2 ^ sh + 2 ^ (sh - 1)) / 2 ^ sh * 2 ^ sh - q * 2 ^ sh
    else q * 2 ^ sh - (q * 2 ^ sh + 2 ^ (sh - 1)) / 2 ^ sh * 2 ^ sh) = 0 := by
    rw [hp, Nat.sub_self]; simp
  rw [he5, Nat.zero_mul, Nat.zero_mul]

private lemma le_abs_div_inhomog_of_checkDivLogInhomogCert
    {sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi dLo dHi inhLo inhHi q a b c d m5 : ℕ}
    {den inh : ℝ}
    (hcert : checkDivLogInhomogCert sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi dLo dHi inhLo inhHi q = true)
    (habcd : (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ abcdBits)
    (hl2 : (l2Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 2 ∧ Real.log 2 ≤ (l2Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl3 : (l3Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 3 ∧ Real.log 3 ≤ (l3Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl5 : (l5Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 5 ∧ Real.log 5 ≤ (l5Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl7 : (l7Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 7 ∧ Real.log 7 ≤ (l7Hi : ℝ) / (2 : ℝ) ^ sh)
    (hdenPos : 0 < den)
    (hden : (dLo : ℝ) / (2 : ℝ) ^ sh ≤ den ∧ den ≤ (dHi : ℝ) / (2 : ℝ) ^ sh)
    (hinh : (inhLo : ℝ) / (2 : ℝ) ^ sh ≤ inh ∧ inh ≤ (inhHi : ℝ) / (2 : ℝ) ^ sh) :
    (c3Num : ℝ) / (2 : ℝ) ^ twoPowExp ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 - (m5 : ℝ) * den + inh) / den| := by
  rw [checkDivLogInhomogCert_def] at hcert
  by_cases hcond : (Nat.ble 1 sh && Nat.ble 1 dLo) = true
  · simp only [hcond, ↓reduceIte] at hcert
    obtain ⟨hsh_b, hdLo_b⟩ := Bool.and_eq_true_iff.mp hcond
    have hsh : 1 ≤ sh := (nat_ble_eq_true 1 sh).mp hsh_b
    have hdLoPos : 0 < dLo := (nat_ble_eq_true 1 dLo).mp hdLo_b
    have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
    have hdHiPos : 0 < dHi := by
      have h1 : (0 : ℝ) < (dLo : ℝ) / (2 : ℝ) ^ sh := div_pos (by exact_mod_cast hdLoPos) h2
      exact_mod_cast (div_pos_iff_of_pos_right h2).mp (h1.trans_le (hden.1.trans hden.2))
    have hx2 := divFixed_enclosure sh l2Lo l2Hi dLo dHi hl2 hdenPos hden hdLoPos hdHiPos
    have hx3 := divFixed_enclosure sh l3Lo l3Hi dLo dHi hl3 hdenPos hden hdLoPos hdHiPos
    have hx5 := divFixed_enclosure sh l5Lo l5Hi dLo dHi hl5 hdenPos hden hdLoPos hdHiPos
    have hx7 := divFixed_enclosure sh l7Lo l7Hi dLo dHi hl7 hdenPos hden hdLoPos hdHiPos
    have hxinh := divFixed_enclosure sh inhLo inhHi dLo dHi hinh hdenPos hden hdLoPos hdHiPos
    have hx1 : ((Nat.shiftLeft 1 sh : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ (1 : ℝ) ∧
        (1 : ℝ) ≤ ((Nat.shiftLeft 1 sh : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
      rw [nat_shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, div_self h2.ne']
      exact ⟨le_rfl, le_rfl⟩
    rw [checkInhomogCert_coef5Bits_congr_one sh abcdBits 0 m5 c3Num twoPowExp
      _ _ _ _ _ _ _ _ _ _ q hsh] at hcert
    have hm5 : (m5 : ℝ) ≤ (2 : ℝ) ^ m5 := by exact_mod_cast (Nat.lt_two_pow_self (n := m5)).le
    have hmain := le_abs_inhomog_of_checkInhomogCert hcert habcd hm5 hx2 hx3 hx5 hx7 hx1 hxinh
    have hid : (a : ℝ) * (Real.log 2 / den) + (b : ℝ) * (Real.log 3 / den) +
        (c : ℝ) * (Real.log 5 / den) + (d : ℝ) * (Real.log 7 / den) -
        (m5 : ℝ) * 1 + inh / den =
        ((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 - (m5 : ℝ) * den + inh) / den := by
      field_simp [hdenPos.ne']
    exact hid ▸ hmain
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcert

/-- Pure-`Nat` certificate checker for `τ₂ / log φ`. -/
@[expose] def checkTau2DivLogPhiCert (sh abcdBits c3Num twoPowExp
    l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi lPhiLo lPhiHi lInhPhiLo lInhPhiHi q : ℕ) : Bool :=
  checkDivLogInhomogCert sh abcdBits c3Num twoPowExp
    l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi lPhiLo lPhiHi lInhPhiLo lInhPhiHi q

/-- Definitional formula for `checkTau2DivLogPhiCert`. -/
theorem checkTau2DivLogPhiCert_def (sh abcdBits c3Num twoPowExp
    l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi lPhiLo lPhiHi lInhPhiLo lInhPhiHi q : ℕ) :
    checkTau2DivLogPhiCert sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi lPhiLo lPhiHi lInhPhiLo lInhPhiHi q =
      checkDivLogInhomogCert sh abcdBits c3Num twoPowExp
        l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi lPhiLo lPhiHi lInhPhiLo lInhPhiHi q :=
  rfl

/-- Soundness of `checkTau2DivLogPhiCert`: produces a certified lower bound on `|τ₂ / log φ|`. -/
theorem le_abs_tau2_div_log_phi_of_checkTau2DivLogPhiCert
    {sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi lPhiLo lPhiHi lInhPhiLo lInhPhiHi q
      a b c d n : ℕ}
    (hcert : checkTau2DivLogPhiCert sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi lPhiLo lPhiHi lInhPhiLo lInhPhiHi q = true)
    (habcd : (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ abcdBits)
    (hl2 : (l2Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 2 ∧ Real.log 2 ≤ (l2Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl3 : (l3Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 3 ∧ Real.log 3 ≤ (l3Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl5 : (l5Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 5 ∧ Real.log 5 ≤ (l5Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl7 : (l7Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 7 ∧ Real.log 7 ≤ (l7Hi : ℝ) / (2 : ℝ) ^ sh)
    (hlPhi : (lPhiLo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log goldenRatio ∧
      Real.log goldenRatio ≤ (lPhiHi : ℝ) / (2 : ℝ) ^ sh)
    (hlInh : (lInhPhiLo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) ∧
      Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) ≤ (lInhPhiHi : ℝ) / (2 : ℝ) ^ sh) :
    (c3Num : ℝ) / (2 : ℝ) ^ twoPowExp ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 + Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) -
          2 * (n : ℝ) * Real.log goldenRatio) / Real.log goldenRatio| := by
  have hlogPhiPos : 0 < Real.log goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have h := le_abs_div_inhomog_of_checkDivLogInhomogCert (m5 := 2 * n) hcert habcd hl2 hl3 hl5 hl7
    hlogPhiPos hlPhi hlInh
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc,
    show ∀ x y z : ℝ, x - y + z = x + z - y from fun _ _ _ ↦ by ring] using h

/-! ### Certified $k$-Pell Root, Logarithms, and $\tau_1(k) / \log \alpha(k)$ Checkers -/

private def hKPell (k : ℕ) (x : ℝ) : ℝ := 1 - 3 * x + x ^ 2 + x ^ (k + 1)

/-- For `k ≥ 2`, `r = (Int.kPellRoot k)⁻¹` satisfies `1 - 3*r + r^2 + r^(k+1) = 0`. -/
theorem kPellInvRoot_eqn {k : ℕ} (hk : 2 ≤ k) :
    1 - 3 * (kPellRoot k)⁻¹ + (kPellRoot k)⁻¹ ^ 2 + (kPellRoot k)⁻¹ ^ (k + 1) = 0 := by
  set α := kPellRoot k
  set r := α⁻¹
  have hα_pos : 0 < α := kPellRoot_pos hk
  have hαr : r * α = 1 := inv_mul_cancel₀ hα_pos.ne'
  have hα := sub_one_mul_aeval_kPellCharPoly_factored hk α
  rw [aeval_kPellRoot hk, mul_zero] at hα
  have hk_succ : α ^ (k + 1) = α ^ k * α := pow_succ α k
  have hk_sub : α ^ k = α ^ (k - 1) * α := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hk_two : α ^ (k + 1) = α ^ 2 * α ^ (k - 1) := by rw [hk_succ, hk_sub]; ring
  have h1 : r ^ (k + 1) * α ^ (k + 1) = (r * α) ^ (k + 1) := (mul_pow r α (k + 1)).symm
  have h2 : r ^ 2 * α ^ (k + 1) = (r * α) ^ 2 * α ^ (k - 1) := by
    rw [hk_two, ← mul_assoc, ← mul_pow]
  have h3 : r * α ^ (k + 1) = (r * α) * α ^ k := by
    rw [hk_succ, mul_comm (α ^ k) α, ← mul_assoc]
  have hmul : (1 - 3 * r + r ^ 2 + r ^ (k + 1)) * α ^ (k + 1) = 0 := by
    calc (1 - 3 * r + r ^ 2 + r ^ (k + 1)) * α ^ (k + 1)
        = α ^ (k + 1) - 3 * (r * α ^ (k + 1)) + r ^ 2 * α ^ (k + 1) +
            r ^ (k + 1) * α ^ (k + 1) := by ring
      _ = α ^ (k + 1) - 3 * (r * α) * α ^ k + (r * α) ^ 2 * α ^ (k - 1) +
            (r * α) ^ (k + 1) := by rw [h1, h2, h3]; ring
      _ = α ^ (k - 1) * (α ^ 2 - 3 * α + 1) + 1 := by
          rw [hαr, one_pow, one_pow, mul_one, one_mul, hk_succ, hk_sub]; ring
      _ = 0 := by linear_combination -hα
  exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero (k + 1) hα_pos.ne')

private lemma pow_sub_pow_eq (x y : ℝ) :
    ∀ m : ℕ, y ^ m - x ^ m = (y - x) * ∑ j ∈ Finset.range m, y ^ j * x ^ (m - 1 - j)
  | 0 => by simp
  | Nat.succ m => by
    rw [Finset.sum_range_succ, Nat.succ_sub_one, Nat.sub_self, pow_zero, mul_one]
    have ih := pow_sub_pow_eq x y m
    have hsum : ∑ j ∈ Finset.range m, y ^ j * x ^ (m - j) =
        x * ∑ j ∈ Finset.range m, y ^ j * x ^ (m - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < m := Finset.mem_range.mp hj
      rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ']; ring
    rw [hsum, pow_succ' y m, pow_succ' x m]; linear_combination x * ih

private lemma add_one_mul_half_pow_le {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k ≤ 3 / 4 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
    have hpow : (1 / 2 : ℝ) ^ (m + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    push_cast at ih ⊢
    linarith [show ((m : ℝ) + 2 + 1 + 1) * ((1 / 2 : ℝ) ^ (m + 2) * (1 / 2)) =
      ((m : ℝ) + 2 + 1) * (1 / 2 : ℝ) ^ (m + 2) * (1 / 2) + (1 / 2) * (1 / 2 : ℝ) ^ (m + 2) by
        ring]

private lemma hKPell_strictAnti {k : ℕ} (hk : 2 ≤ k) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1 / 2) :
    hKPell k y < hKPell k x := by
  have hy0 : 0 ≤ y := hx.trans hxy.le
  have hsum_le : ∑ j ∈ Finset.range (k + 1), y ^ j * x ^ (k - j) ≤
      ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
    calc ∑ j ∈ Finset.range (k + 1), y ^ j * x ^ (k - j)
        ≤ ∑ _j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : y ^ j ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ hy0 hy j
          have h2 : x ^ (k - j) ≤ (1 / 2 : ℝ) ^ (k - j) :=
            pow_le_pow_left₀ hx (hxy.le.trans hy) _
          exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
            (by rw [← pow_add, Nat.add_sub_of_le hj'])
      _ = ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by simp
  have hpow : y ^ (k + 1) - x ^ (k + 1) =
      (y - x) * ∑ j ∈ Finset.range (k + 1), y ^ j * x ^ (k - j) := by
    simpa only [Nat.add_sub_cancel] using pow_sub_pow_eq x y (k + 1)
  have hdiff : hKPell k x - hKPell k y =
      (y - x) * (3 - (x + y) - ∑ j ∈ Finset.range (k + 1), y ^ j * x ^ (k - j)) := by
    dsimp [hKPell]; linear_combination -hpow
  have hfac : 0 < 3 - (x + y) - ∑ j ∈ Finset.range (k + 1), y ^ j * x ^ (k - j) := by
    linarith [add_one_mul_half_pow_le hk]
  linarith [mul_pos (sub_pos.mpr hxy) hfac]

/-- Pure-`Nat` checker verifying that `[rLo / 2^sh, rHi / 2^sh] ⊆ [1/3, 1/2]` strictly encloses
`r = (Int.kPellRoot k)⁻¹` via `h_k(rLo) > 0 > h_k(rHi)`. -/
@[expose] def checkKPellInvRootBracket (sh k rLo rHi : ℕ) : Bool :=
  if Nat.ble 2 k && Nat.ble 1 sh then
    let one := Nat.shiftLeft 1 sh
    let fuel := Nat.add (Nat.log2 (Nat.add k 1)) 2
    let lhsLo := Nat.mul 3 rLo
    let rhsLo := Nat.add (Nat.add one (sqShLo sh rLo)) (powFixedLo sh fuel (Nat.add k 1) rLo)
    let lhsHi := Nat.add (Nat.add one (sqShHi sh rHi)) (powFixedHi sh fuel (Nat.add k 1) rHi)
    let rhsHi := Nat.mul 3 rHi
    Nat.ble one (Nat.mul 3 rLo) && Nat.ble rLo rHi && Nat.ble (Nat.mul 2 rHi) one &&
      Nat.ble (Nat.add lhsLo 1) rhsLo && Nat.ble (Nat.add lhsHi 1) rhsHi
  else false

/-- Definitional formula for `checkKPellInvRootBracket`. -/
theorem checkKPellInvRootBracket_def (sh k rLo rHi : ℕ) :
    checkKPellInvRootBracket sh k rLo rHi =
      if Nat.ble 2 k && Nat.ble 1 sh then
        let one := Nat.shiftLeft 1 sh
        let fuel := Nat.add (Nat.log2 (Nat.add k 1)) 2
        let lhsLo := Nat.mul 3 rLo
        let rhsLo := Nat.add (Nat.add one (sqShLo sh rLo)) (powFixedLo sh fuel (Nat.add k 1) rLo)
        let lhsHi := Nat.add (Nat.add one (sqShHi sh rHi)) (powFixedHi sh fuel (Nat.add k 1) rHi)
        let rhsHi := Nat.mul 3 rHi
        Nat.ble one (Nat.mul 3 rLo) && Nat.ble rLo rHi && Nat.ble (Nat.mul 2 rHi) one &&
          Nat.ble (Nat.add lhsLo 1) rhsLo && Nat.ble (Nat.add lhsHi 1) rhsHi
      else false :=
  rfl

/-- Soundness of `checkKPellInvRootBracket`: certifies `2 ≤ k`, `1 ≤ sh`, `0 < rLo`, `rHi < 2^sh`,
and `rLo / 2^sh ≤ (Int.kPellRoot k)⁻¹ ≤ rHi / 2^sh`. -/
theorem kPellInvRoot_enclosure_of_checkKPellInvRootBracket {sh k rLo rHi : ℕ}
    (hcert : checkKPellInvRootBracket sh k rLo rHi = true) :
    2 ≤ k ∧ 1 ≤ sh ∧ 0 < rLo ∧ rHi < 2 ^ sh ∧
      ((rLo : ℝ) / (2 : ℝ) ^ sh ≤ (kPellRoot k)⁻¹ ∧
        (kPellRoot k)⁻¹ ≤ (rHi : ℝ) / (2 : ℝ) ^ sh) := by
  rw [checkKPellInvRootBracket_def] at hcert
  by_cases hcond : (Nat.ble 2 k && Nat.ble 1 sh) = true
  · simp only [hcond, ↓reduceIte] at hcert
    obtain ⟨hk_b, hsh_b⟩ := Bool.and_eq_true_iff.mp hcond
    have hk : 2 ≤ k := (nat_ble_eq_true 2 k).mp hk_b
    have hsh : 1 ≤ sh := (nat_ble_eq_true 1 sh).mp hsh_b
    simp only [Bool.and_eq_true, nat_ble_eq_true, nat_add_eq, nat_mul_eq, nat_shiftLeft_eq,
      one_mul] at hcert
    obtain ⟨⟨⟨⟨h13, hlo_hi⟩, h12⟩, hhLo⟩, hhHi⟩ := hcert
    have hpow2 : 2 ≤ 2 ^ sh := Nat.le_self_pow (by omega) 2
    have hrLoPos : 0 < rLo := by omega
    have hrHi_lt : rHi < 2 ^ sh := by omega
    have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
    set xLo : ℝ := (rLo : ℝ) / (2 : ℝ) ^ sh
    set xHi : ℝ := (rHi : ℝ) / (2 : ℝ) ^ sh
    set r : ℝ := (kPellRoot k)⁻¹
    have hxLo0 : 0 ≤ xLo := by positivity
    have hxHi_half : xHi ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2 (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (by omega : rHi * 2 ≤ 1 * 2 ^ sh)
    have hxLo_half : xLo ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hlo_hi) h2.le).trans hxHi_half
    set fuel := (k + 1).log2 + 2
    have hpowLo := powFixedLo_le sh fuel (k + 1) rLo hxLo0 le_rfl
    have hpowHi := le_powFixedHi sh fuel (k + 1) rHi (by positivity) (hxHi_half.trans (by norm_num))
      le_rfl
    have hsqLo := sqShLo_cast_le sh rLo
    have hsqHi := le_sqShHi_cast sh rHi
    have hfxLo_pos : 0 < hKPell k xLo := by
      have hhLo' : (3 * (rLo : ℝ)) <
          (2 : ℝ) ^ sh + (sqShLo sh rLo : ℕ) + (powFixedLo sh fuel (k + 1) rLo : ℕ) := by
        exact_mod_cast hhLo
      have h1 : 3 * xLo < 1 + ((sqShLo sh rLo : ℕ) : ℝ) / (2 : ℝ) ^ sh +
          ((powFixedLo sh fuel (k + 1) rLo : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
        rw [← div_self h2.ne', ← add_div, ← add_div]
        exact (div_lt_div_of_pos_right hhLo' h2).trans_eq' (by ring)
      dsimp [hKPell]; linarith
    have hfxHi_neg : hKPell k xHi < 0 := by
      have hhHi' : (2 : ℝ) ^ sh + (sqShHi sh rHi : ℕ) + (powFixedHi sh fuel (k + 1) rHi : ℕ) <
          3 * (rHi : ℝ) := by exact_mod_cast hhHi
      have h1 : 1 + ((sqShHi sh rHi : ℕ) : ℝ) / (2 : ℝ) ^ sh +
          ((powFixedHi sh fuel (k + 1) rHi : ℕ) : ℝ) / (2 : ℝ) ^ sh < 3 * xHi := by
        rw [← div_self h2.ne', ← add_div, ← add_div]
        exact (div_lt_div_of_pos_right hhHi' h2).trans_eq (by ring)
      dsimp [hKPell]; linarith
    have hr_eqn : hKPell k r = 0 := kPellInvRoot_eqn hk
    have hα_pos : 0 < kPellRoot k := kPellRoot_pos hk
    have hr0 : 0 ≤ r := by positivity
    have hr_half : r ≤ 1 / 2 := by
      have := two_lt_kPellRoot hk
      have hrα : r * kPellRoot k = 1 := inv_mul_cancel₀ hα_pos.ne'
      nlinarith
    have hxLo_le_r : xLo ≤ r := by
      by_contra! hlt
      linarith [hKPell_strictAnti hk hr0 hlt hxLo_half]
    have hr_le_xHi : r ≤ xHi := by
      by_contra! hlt
      linarith [hKPell_strictAnti hk (by positivity) hlt hr_half]
    exact ⟨hk, hsh, hrLoPos, hrHi_lt, hxLo_le_r, hr_le_xHi⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcert

/-- One pure-`Nat` fixed-point Newton step for `h_k(r) = 1 - 3r + r^2 + r^(k+1) = 0`. -/
@[expose] def approxKPellInvRootStep (sh k r : ℕ) : ℕ :=
  let one := Nat.shiftLeft 1 sh
  let fuel := Nat.add (Nat.log2 (Nat.add k 1)) 2
  let r2 := sqShLo sh r
  let rk := powFixedLo sh fuel k r
  let rk1 := Nat.shiftRight (Nat.mul rk r) sh
  let pos := Nat.add one (Nat.add r2 rk1)
  let neg := Nat.mul 3 r
  let subDen := Nat.add (Nat.mul 2 r) (Nat.mul (Nat.add k 1) rk)
  let threeOne := Nat.mul 3 one
  if Nat.ble threeOne subDen then r
  else
    let den := Nat.sub threeOne subDen
    if Nat.ble neg pos then Nat.add r (Nat.div (Nat.shiftLeft (Nat.sub pos neg) sh) den)
    else Nat.sub r (Nat.div (Nat.shiftLeft (Nat.sub neg pos) sh) den)

/-- Pure-`Nat` Newton iteration for `(Int.kPellRoot k)⁻¹` at shift `sh`. -/
@[expose] def approxKPellInvRoot (sh k rInit : ℕ) : ℕ → ℕ
  | 0 => rInit
  | Nat.succ iters => approxKPellInvRoot sh k (approxKPellInvRootStep sh k rInit) iters

/-- Pure-`Nat` root bracket `(rLo, rHi)` around the Newton iterate for `(Int.kPellRoot k)⁻¹`. -/
@[expose] def kPellInvRootBracket (sh k rPhiLo : ℕ) : ℕ × ℕ :=
  let rInit := if Nat.ble k 3 then Nat.div (Nat.shiftLeft 41 sh) 100 else rPhiLo
  let iters := Nat.add (Nat.log2 (Nat.add sh 2)) 4
  let rEst := approxKPellInvRoot sh k rInit iters
  let pad := Nat.add (Nat.mul 4 (Nat.log2 (Nat.add k 1))) 24
  (Nat.sub rEst pad, Nat.add rEst pad)

/-- Adaptive `atanh` depth sufficient for `sh` bits at order `k`. -/
@[expose] def kPellAtanhDepth (sh k : ℕ) : ℕ :=
  let needTerms := Nat.div (Nat.add sh 32) (Nat.mul 2 (Nat.add k 1))
  if Nat.beq needTerms 0 then 0 else Nat.add (Nat.log2 needTerms) 1

/-- Lower bound for `2^sh * w` where `w = (r - rφ) / (r + rφ)`. -/
@[expose] def kPellWLo (sh rLo rHi rPhiHi : ℕ) : ℕ :=
  divFixedLo sh (Nat.sub rLo rPhiHi) (Nat.add rHi rPhiHi)

/-- Upper bound for `2^sh * w` where `w = (r - rφ) / (r + rφ)`. -/
@[expose] def kPellWHi (sh rLo rHi rPhiLo : ℕ) : ℕ :=
  divFixedHi sh (Nat.sub rHi rPhiLo) (Nat.add rLo rPhiLo)

/-- Certified lower bound for `2^sh * Real.log (Int.kPellRoot k)`. -/
@[expose] def kPellLogAlphaLo (sh depth rLo rHi lPhiLo rPhiLo : ℕ) : ℕ :=
  Nat.sub (Nat.mul 2 lPhiLo) (Nat.mul 2 (atanhNatHi sh depth (kPellWHi sh rLo rHi rPhiLo)))

/-- Certified upper bound for `2^sh * Real.log (Int.kPellRoot k)`. -/
@[expose] def kPellLogAlphaHi (sh depth rLo rHi lPhiHi rPhiLo rPhiHi : ℕ) : ℕ :=
  Nat.sub (Nat.mul 2 lPhiHi)
    (Nat.mul 2 (atanhNatLo sh depth (kPellWLo sh rLo rHi rPhiHi) (kPellWHi sh rLo rHi rPhiLo)))

/-- Certified enclosure of `Real.log (Int.kPellRoot k)`. -/
theorem kPellLogAlpha_enclosure (sh depth k rLo rHi lPhiLo lPhiHi rPhiLo rPhiHi : ℕ)
    (hk : 2 ≤ k)
    (hr : (rLo : ℝ) / (2 : ℝ) ^ sh ≤ (kPellRoot k)⁻¹ ∧
      (kPellRoot k)⁻¹ ≤ (rHi : ℝ) / (2 : ℝ) ^ sh)
    (hlPhi : (lPhiLo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log goldenRatio ∧
      Real.log goldenRatio ≤ (lPhiHi : ℝ) / (2 : ℝ) ^ sh)
    (hrPhi : (rPhiLo : ℝ) / (2 : ℝ) ^ sh ≤ (goldenRatio ^ 2)⁻¹ ∧
      (goldenRatio ^ 2)⁻¹ ≤ (rPhiHi : ℝ) / (2 : ℝ) ^ sh)
    (hrPhiPos : 0 < rPhiLo) (hwHi : kPellWHi sh rLo rHi rPhiLo < 2 ^ sh) :
    ((kPellLogAlphaLo sh depth rLo rHi lPhiLo rPhiLo : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤
        Real.log (kPellRoot k) ∧
      Real.log (kPellRoot k) ≤
        ((kPellLogAlphaHi sh depth rLo rHi lPhiHi rPhiLo rPhiHi : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  set r : ℝ := (kPellRoot k)⁻¹
  set rφ : ℝ := (goldenRatio ^ 2)⁻¹
  have hα_pos : 0 < kPellRoot k := kPellRoot_pos hk
  have hα_gt1 : 1 < kPellRoot k := one_lt_kPellRoot hk
  have hrφ_pos : 0 < rφ := by positivity
  have hrφ_lt_r : rφ < r := inv_strictAnti₀ hα_pos (kPellRoot_lt_goldenRatio_sq hk)
  set w : ℝ := (r - rφ) / (r + rφ)
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : w < 1 := by dsimp [w]; rw [div_lt_one (by positivity)]; linarith
  have hw_quot : (1 + w) / (1 - w) = goldenRatio ^ 2 / kPellRoot k := by
    have hsum : r + rφ ≠ 0 := by positivity
    rw [show (1 + w) / (1 - w) = r / rφ by dsimp [w]; field_simp [hrφ_pos.ne', hsum]; ring]
    dsimp [r, rφ]; rw [div_eq_mul_inv, inv_inv, mul_comm]; rfl
  have hlog_id : Real.log (kPellRoot k) =
      2 * Real.log goldenRatio - 2 * ((1 / 2 : ℝ) * Real.log ((1 + w) / (1 - w))) := by
    rw [hw_quot, Real.log_div (by positivity) hα_pos.ne', Real.log_pow]; push_cast; ring
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hnumLo : ((Nat.sub rLo rPhiHi : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ r - rφ :=
    nat_sub_div_le sh rLo rPhiHi (by linarith) (by linarith [hr.1, hrPhi.2])
  have hnumHi : r - rφ ≤ ((Nat.sub rHi rPhiLo : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
    le_nat_sub_div sh rHi rPhiLo (by linarith [hrPhi.1, hr.2]) (by linarith [hrPhi.1, hr.2])
  have hdenLo : ((Nat.add rLo rPhiLo : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ r + rφ := by
    rw [nat_add_eq, Nat.cast_add, add_div]; linarith [hr.1, hrPhi.1]
  have hdenHi : r + rφ ≤ ((Nat.add rHi rPhiHi : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
    rw [nat_add_eq, Nat.cast_add, add_div]; linarith [hr.2, hrPhi.2]
  have hdenLoPos : 0 < Nat.add rLo rPhiLo := by rw [nat_add_eq]; omega
  have hdenHiPos : 0 < Nat.add rHi rPhiHi := by
    have : rPhiLo ≤ rPhiHi := by
      exact_mod_cast (div_le_div_iff_of_pos_right h2).mp (hrPhi.1.trans hrPhi.2)
    rw [nat_add_eq]; omega
  have hw_enc := divFixed_enclosure sh (Nat.sub rLo rPhiHi) (Nat.sub rHi rPhiLo)
    (Nat.add rLo rPhiLo) (Nat.add rHi rPhiHi) ⟨hnumLo, hnumHi⟩
    (by positivity) ⟨hdenLo, hdenHi⟩ hdenLoPos hdenHiPos
  change ((kPellWLo sh rLo rHi rPhiHi : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ w ∧
    w ≤ ((kPellWHi sh rLo rHi rPhiLo : ℕ) : ℝ) / (2 : ℝ) ^ sh at hw_enc
  have hataLo := atanhNatLo_le sh depth _ _ hw0 hw1 hw_enc.1 hw_enc.2
  have hataHi := le_atanhNatHi sh depth _ hw0 hw_enc.2 hwHi
  have hlogα_pos : 0 < Real.log (kPellRoot k) := Real.log_pos hα_gt1
  constructor
  · refine nat_sub_div_le sh _ _ hlogα_pos.le ?_
    simp only [nat_mul_eq]; push_cast
    rw [mul_div_assoc, mul_div_assoc]; linarith [hlPhi.1, hataHi, hlog_id]
  · refine le_nat_sub_div sh _ _ ?_ ?_
    · simp only [nat_mul_eq]; push_cast
      rw [mul_div_assoc, mul_div_assoc]; linarith [hlPhi.2, hataLo, hlog_id, hlogα_pos]
    · simp only [nat_mul_eq]; push_cast
      rw [mul_div_assoc, mul_div_assoc]; linarith [hlPhi.2, hataLo, hlog_id]

private lemma inv_kPellBinetCoeff_eq {k : ℕ} (hk : 2 ≤ k) :
    (kPellBinetCoeff k (kPellRoot k))⁻¹ =
      1 + kPellRoot k - (k : ℝ) * (kPellRoot k)⁻¹ ^ k / (1 - (kPellRoot k)⁻¹) := by
  set α := kPellRoot k
  set r := α⁻¹
  have hα_pos : 0 < α := kPellRoot_pos hk
  have hα_gt2 : 2 < α := two_lt_kPellRoot hk
  have hr_pos : 0 < r := inv_pos.mpr hα_pos
  have hαr : α * r = 1 := mul_inv_cancel₀ hα_pos.ne'
  have hr_lt : r < 1 / 2 := by nlinarith
  have h1r : 1 - r ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  have heq : 1 - 3 * r + r ^ 2 + r ^ (k + 1) = 0 := kPellInvRoot_eqn hk
  have h_num : (((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1)) * r ^ 2 =
      1 - r ^ 2 - (k : ℝ) * r ^ (k + 1) := by
    have h1 : (((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1)) * r ^ 2 =
        (k : ℝ) * (1 - 3 * r + r ^ 2) + (1 - r ^ 2) := by
      calc (((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1)) * r ^ 2
          = ((k : ℝ) + 1) * (α * r) ^ 2 - 3 * (k : ℝ) * (α * r) * r +
              ((k : ℝ) - 1) * r ^ 2 := by ring
        _ = (k : ℝ) * (1 - 3 * r + r ^ 2) + (1 - r ^ 2) := by rw [hαr]; ring
    rw [h1]; linear_combination (k : ℝ) * heq
  have h_cross : (((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1)) * (r * (1 - r)) =
      (1 - r ^ 2 - (k : ℝ) * r ^ (k + 1)) * (α - 1) := by
    apply mul_right_cancel₀ hr_pos.ne'
    calc (((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1)) * (r * (1 - r)) * r
        = ((((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α +
            ((k : ℝ) - 1)) * r ^ 2) * (1 - r) := by ring
      _ = (1 - r ^ 2 - (k : ℝ) * r ^ (k + 1)) * (α * r - r) := by rw [h_num, hαr]
      _ = (1 - r ^ 2 - (k : ℝ) * r ^ (k + 1)) * (α - 1) * r := by ring
  have hrhs : 1 + α - (k : ℝ) * r ^ k / (1 - r) =
      (1 - r ^ 2 - (k : ℝ) * r ^ (k + 1)) / (r * (1 - r)) := by
    have hpow : r ^ (k + 1) = r ^ k * r := by rw [pow_succ]
    field_simp [hr_pos.ne', h1r]
    rw [hpow]; linear_combination (1 - r) * hαr
  rw [kPellBinetCoeff_def, inv_div, hrhs, div_eq_div_iff hα1 (mul_ne_zero hr_pos.ne' h1r)]
  exact h_cross

/-- Lower bound for `2^sh * (kPellBinetCoeff k (kPellRoot k))⁻¹`. -/
@[expose] def kPellInvFLo (sh k rHi : ℕ) : ℕ :=
  let one := Nat.shiftLeft 1 sh
  let fuel := Nat.add (Nat.log2 (Nat.add k 1)) 2
  let invRLo := divFixedLo sh one rHi
  let rkHi := powFixedHi sh fuel k rHi
  let tailHi := divFixedHi sh (Nat.mul k rkHi) (Nat.sub one rHi)
  Nat.sub (Nat.add one invRLo) tailHi

/-- Upper bound for `2^sh * (kPellBinetCoeff k (kPellRoot k))⁻¹`. -/
@[expose] def kPellInvFHi (sh k rLo : ℕ) : ℕ :=
  let one := Nat.shiftLeft 1 sh
  let fuel := Nat.add (Nat.log2 (Nat.add k 1)) 2
  let invRHi := divFixedHi sh one rLo
  let rkLo := powFixedLo sh fuel k rLo
  let tailLo := divFixedLo sh (Nat.mul k rkLo) (Nat.sub one rLo)
  Nat.sub (Nat.add one invRHi) tailLo

/-- Lower bound for `2^sh * z` where `z = (invFPhi - invF) / (invFPhi + invF)`. -/
@[expose] def kPellZLo (sh k rLo : ℕ) : ℕ :=
  let invFHi := kPellInvFHi sh k rLo
  divFixedLo sh (Nat.sub (invFPhiLo sh) invFHi) (Nat.add (invFPhiHi sh) invFHi)

/-- Upper bound for `2^sh * z` where `z = (invFPhi - invF) / (invFPhi + invF)`. -/
@[expose] def kPellZHi (sh k rHi : ℕ) : ℕ :=
  let invFLo := kPellInvFLo sh k rHi
  divFixedHi sh (Nat.sub (invFPhiHi sh) invFLo) (Nat.add (invFPhiLo sh) invFLo)

/-- Certified lower bound for `2^sh * (-Real.log (kPellBinetCoeff k (kPellRoot k)))`. -/
@[expose] def kPellNegLogBinetLo (sh depth k rHi lInhPhiLo : ℕ) : ℕ :=
  Nat.sub lInhPhiLo (Nat.mul 2 (atanhNatHi sh depth (kPellZHi sh k rHi)))

/-- Certified upper bound for `2^sh * (-Real.log (kPellBinetCoeff k (kPellRoot k)))`. -/
@[expose] def kPellNegLogBinetHi (sh depth k rLo rHi lInhPhiHi : ℕ) : ℕ :=
  Nat.sub lInhPhiHi
    (Nat.mul 2 (atanhNatLo sh depth (kPellZLo sh k rLo) (kPellZHi sh k rHi)))

/-- Certified enclosure of `-Real.log (Int.kPellBinetCoeff k (Int.kPellRoot k))`. -/
theorem kPellNegLogBinet_enclosure (sh depth k rLo rHi lInhPhiLo lInhPhiHi : ℕ)
    (hk : 2 ≤ k) (hr : (rLo : ℝ) / (2 : ℝ) ^ sh ≤ (kPellRoot k)⁻¹ ∧
      (kPellRoot k)⁻¹ ≤ (rHi : ℝ) / (2 : ℝ) ^ sh)
    (hrLoPos : 0 < rLo) (hrHi_lt : rHi < 2 ^ sh)
    (hlInh : (lInhPhiLo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) ∧
      Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) ≤ (lInhPhiHi : ℝ) / (2 : ℝ) ^ sh)
    (hzHi : kPellZHi sh k rHi < 2 ^ sh) :
    ((kPellNegLogBinetLo sh depth k rHi lInhPhiLo : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤
        -Real.log (kPellBinetCoeff k (kPellRoot k)) ∧
      -Real.log (kPellBinetCoeff k (kPellRoot k)) ≤
        ((kPellNegLogBinetHi sh depth k rLo rHi lInhPhiHi : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
  set α := kPellRoot k
  set r := α⁻¹
  set f := kPellBinetCoeff k α
  set invF := f⁻¹
  set invFPhi : ℝ := (10 : ℝ) / (5 - Real.sqrt 5)
  have hf_pos : 0 < f := kPellBinetCoeff_kPellRoot_pos hk
  have hf_lt : f < 1 / 2 := kPellBinetCoeff_kPellRoot_lt hk
  have hα_pos : 0 < α := kPellRoot_pos hk
  have hr_pos : 0 < r := inv_pos.mpr hα_pos
  have hr_lt_one : r < 1 := by have := one_lt_kPellRoot hk; nlinarith [mul_inv_cancel₀ hα_pos.ne']
  have h1r_pos : 0 < 1 - r := by linarith
  have hinvF_eq : invF = 1 + r⁻¹ - (k : ℝ) * r ^ k / (1 - r) := by
    simpa [invF, f, α, r] using inv_kPellBinetCoeff_eq hk
  have hinvFPhi_eq : invFPhi = 1 + goldenRatio ^ 2 := by
    dsimp [invFPhi]; rw [ten_div_five_sub_sqrt_five_eq_five_add, Real.goldenRatio_sq_eq]; ring
  have hinvFPhi_pos : 0 < invFPhi := by rw [hinvFPhi_eq]; positivity
  have hinvF_pos : 0 < invF := inv_pos.mpr hf_pos
  have hinvF_lt : invF < invFPhi := by
    have hα_lt : α < goldenRatio ^ 2 := kPellRoot_lt_goldenRatio_sq hk
    have htail_pos : 0 < (k : ℝ) * r ^ k / (1 - r) := by positivity
    rw [hinvF_eq, hinvFPhi_eq, show r⁻¹ = α by simp [r]]; linarith
  set z : ℝ := (invFPhi - invF) / (invFPhi + invF)
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hlog_id : -Real.log f =
      Real.log invFPhi - 2 * ((1 / 2 : ℝ) * Real.log ((1 + z) / (1 - z))) := by
    have hquot : (1 + z) / (1 - z) = invFPhi / invF := by
      have hsum : invFPhi + invF ≠ 0 := by linarith
      dsimp [z]; field_simp [hinvF_pos.ne', hsum]; ring
    rw [hquot, Real.log_div hinvFPhi_pos.ne' hinvF_pos.ne', Real.log_inv]; ring
  have h2 : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hrLo_le_rHi : rLo ≤ rHi := by
    exact_mod_cast (div_le_div_iff_of_pos_right h2).mp (hr.1.trans hr.2)
  have hrHiPos : 0 < rHi := lt_of_lt_of_le hrLoPos hrLo_le_rHi
  have h1_enc : ((Nat.shiftLeft 1 sh : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ (1 : ℝ) ∧
      (1 : ℝ) ≤ ((Nat.shiftLeft 1 sh : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
    rw [nat_shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, div_self h2.ne']
    exact ⟨le_rfl, le_rfl⟩
  have h1s : ((Nat.shiftLeft 1 sh : ℕ) : ℝ) / (2 : ℝ) ^ sh = 1 := le_antisymm h1_enc.1 h1_enc.2
  have hinvR := divFixed_enclosure sh (Nat.shiftLeft 1 sh) (Nat.shiftLeft 1 sh) rLo rHi
    h1_enc hr_pos hr hrLoPos hrHiPos
  rw [one_div] at hinvR
  set fuel := Nat.add (Nat.log2 (Nat.add k 1)) 2
  have hk_rkLo : ((Nat.mul k (powFixedLo sh fuel k rLo) : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤
      (k : ℝ) * r ^ k := by
    rw [nat_mul_eq, Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (powFixedLo_le sh fuel k rLo hr_pos.le hr.1) (by positivity)
  have hk_rkHi : (k : ℝ) * r ^ k ≤
      ((Nat.mul k (powFixedHi sh fuel k rHi) : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
    rw [nat_mul_eq, Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_powFixedHi sh fuel k rHi hr_pos.le hr_lt_one.le hr.2) (by positivity)
  have h1mrLo : ((Nat.sub (Nat.shiftLeft 1 sh) rHi : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ 1 - r := by
    rw [nat_sub_eq, nat_shiftLeft_eq, one_mul, Nat.cast_sub hrHi_lt.le]
    push_cast; rw [sub_div, div_self h2.ne']; linarith [hr.2]
  have h1mrHi : 1 - r ≤ ((Nat.sub (Nat.shiftLeft 1 sh) rLo : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
    rw [nat_sub_eq, nat_shiftLeft_eq, one_mul, Nat.cast_sub (hrLo_le_rHi.trans hrHi_lt.le)]
    push_cast; rw [sub_div, div_self h2.ne']; linarith [hr.1]
  have h1mrLoPos : 0 < Nat.sub (Nat.shiftLeft 1 sh) rHi := by
    rw [nat_sub_eq, nat_shiftLeft_eq, one_mul]; omega
  have h1mrHiPos : 0 < Nat.sub (Nat.shiftLeft 1 sh) rLo := by
    rw [nat_sub_eq, nat_shiftLeft_eq, one_mul]; omega
  have htailLo := divFixedLo_le sh (Nat.mul k (powFixedLo sh fuel k rLo))
    (Nat.sub (Nat.shiftLeft 1 sh) rLo) hk_rkLo h1r_pos h1mrHi h1mrHiPos
  have htailHi := le_divFixedHi sh (Nat.mul k (powFixedHi sh fuel k rHi))
    (Nat.sub (Nat.shiftLeft 1 sh) rHi) hk_rkHi h1mrLo h1mrLoPos
  have hinvFLo : ((kPellInvFLo sh k rHi : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ invF := by
    refine nat_sub_div_le sh _ _ hinvF_pos.le ?_
    rw [nat_add_eq, Nat.cast_add, add_div, h1s]; linarith [hinvR.1, htailHi, hinvF_eq]
  have hinvFHi : invF ≤ ((kPellInvFHi sh k rLo : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
    have ha_ge : 1 + r⁻¹ ≤ ((Nat.add (Nat.shiftLeft 1 sh)
        (divFixedHi sh (Nat.shiftLeft 1 sh) rLo) : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
      rw [nat_add_eq, Nat.cast_add, add_div, h1s]; linarith [hinvR.2]
    refine le_nat_sub_div sh _ _ (by linarith [htailLo, hinvF_eq, hinvF_pos]) (by linarith)
  have hinvFPhi := invFPhi_enclosure sh
  have hzNumLo : ((Nat.sub (invFPhiLo sh) (kPellInvFHi sh k rLo) : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤
      invFPhi - invF :=
    nat_sub_div_le sh _ _ (by linarith) (by linarith [hinvFPhi.1, hinvFHi])
  have hzNumHi : invFPhi - invF ≤
      ((Nat.sub (invFPhiHi sh) (kPellInvFLo sh k rHi) : ℕ) : ℝ) / (2 : ℝ) ^ sh :=
    le_nat_sub_div sh _ _ (by linarith [hinvFLo, hinvF_lt, hinvFPhi.2])
      (by linarith [hinvFLo, hinvFPhi.2])
  have hzDenLo : ((Nat.add (invFPhiLo sh) (kPellInvFLo sh k rHi) : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤
      invFPhi + invF := by
    rw [nat_add_eq, Nat.cast_add, add_div]; linarith [hinvFPhi.1, hinvFLo]
  have hzDenHi : invFPhi + invF ≤
      ((Nat.add (invFPhiHi sh) (kPellInvFHi sh k rLo) : ℕ) : ℝ) / (2 : ℝ) ^ sh := by
    rw [nat_add_eq, Nat.cast_add, add_div]; linarith [hinvFPhi.2, hinvFHi]
  have hzDenLoPos : 0 < Nat.add (invFPhiLo sh) (kPellInvFLo sh k rHi) := by
    rw [nat_add_eq]; exact Nat.add_pos_left (invFPhiLo_pos sh) _
  have hzDenHiPos : 0 < Nat.add (invFPhiHi sh) (kPellInvFHi sh k rLo) := by
    have h2' : 0 < invFPhiHi sh := by
      exact_mod_cast (div_pos_iff_of_pos_right h2).mp (hinvFPhi_pos.trans_le hinvFPhi.2)
    rw [nat_add_eq]; omega
  have hz_enc := divFixed_enclosure sh
    (Nat.sub (invFPhiLo sh) (kPellInvFHi sh k rLo))
    (Nat.sub (invFPhiHi sh) (kPellInvFLo sh k rHi))
    (Nat.add (invFPhiLo sh) (kPellInvFLo sh k rHi))
    (Nat.add (invFPhiHi sh) (kPellInvFHi sh k rLo))
    ⟨hzNumLo, hzNumHi⟩ (by linarith) ⟨hzDenLo, hzDenHi⟩ hzDenLoPos hzDenHiPos
  change ((kPellZLo sh k rLo : ℕ) : ℝ) / (2 : ℝ) ^ sh ≤ z ∧
    z ≤ ((kPellZHi sh k rHi : ℕ) : ℝ) / (2 : ℝ) ^ sh at hz_enc
  have hataLo := atanhNatLo_le sh depth _ _ hz0 hz1 hz_enc.1 hz_enc.2
  have hataHi := le_atanhNatHi sh depth _ hz0 hz_enc.2 hzHi
  have hf_neg_log_pos : 0 < -Real.log f := by
    have := Real.log_neg hf_pos (by linarith); linarith
  constructor
  · refine nat_sub_div_le sh _ _ hf_neg_log_pos.le ?_
    simp only [nat_mul_eq]; push_cast; rw [mul_div_assoc]; linarith [hlInh.1, hataHi, hlog_id]
  · refine le_nat_sub_div sh _ _ ?_ ?_
    · simp only [nat_mul_eq]; push_cast
      rw [mul_div_assoc]; linarith [hlInh.2, hataLo, hlog_id, hf_neg_log_pos]
    · simp only [nat_mul_eq]; push_cast; rw [mul_div_assoc]; linarith [hlInh.2, hataLo, hlog_id]

/-- Pure-`Nat` certificate checker for `τ₁(k) / log α(k)`, computing and rigorously certifying the
inverse root `r = (Int.kPellRoot k)⁻¹` inside Lean's kernel. -/
@[expose] def checkKPellTau1Cert (sh abcdBits c3Num twoPowExp
    l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
    lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi : ℕ) (k q : ℕ) : Bool :=
  if Nat.ble 2 k && Nat.ble 1 sh && Nat.ble 1 rPhiLo then
    let br := kPellInvRootBracket sh k rPhiLo
    let rLo := br.1
    let rHi := br.2
    if checkKPellInvRootBracket sh k rLo rHi then
      let wHi := kPellWHi sh rLo rHi rPhiLo
      let zHi := kPellZHi sh k rHi
      if Nat.ble (Nat.add wHi 1) (Nat.shiftLeft 1 sh) &&
          Nat.ble (Nat.add zHi 1) (Nat.shiftLeft 1 sh) then
        let depth := kPellAtanhDepth sh k
        let logAlphaLo := kPellLogAlphaLo sh depth rLo rHi lPhiLo rPhiLo
        let logAlphaHi := kPellLogAlphaHi sh depth rLo rHi lPhiHi rPhiLo rPhiHi
        let negLogFLo := kPellNegLogBinetLo sh depth k rHi lInhPhiLo
        let negLogFHi := kPellNegLogBinetHi sh depth k rLo rHi lInhPhiHi
        checkDivLogInhomogCert sh abcdBits c3Num twoPowExp
          l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
          logAlphaLo logAlphaHi negLogFLo negLogFHi q
      else false
    else false
  else false

/-- Definitional formula for `checkKPellTau1Cert`. -/
theorem checkKPellTau1Cert_def (sh abcdBits c3Num twoPowExp
    l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
    lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi k q : ℕ) :
    checkKPellTau1Cert sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
      lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi k q =
      if Nat.ble 2 k && Nat.ble 1 sh && Nat.ble 1 rPhiLo then
        let br := kPellInvRootBracket sh k rPhiLo
        let rLo := br.1
        let rHi := br.2
        if checkKPellInvRootBracket sh k rLo rHi then
          let wHi := kPellWHi sh rLo rHi rPhiLo
          let zHi := kPellZHi sh k rHi
          if Nat.ble (Nat.add wHi 1) (Nat.shiftLeft 1 sh) &&
              Nat.ble (Nat.add zHi 1) (Nat.shiftLeft 1 sh) then
            let depth := kPellAtanhDepth sh k
            let logAlphaLo := kPellLogAlphaLo sh depth rLo rHi lPhiLo rPhiLo
            let logAlphaHi := kPellLogAlphaHi sh depth rLo rHi lPhiHi rPhiLo rPhiHi
            let negLogFLo := kPellNegLogBinetLo sh depth k rHi lInhPhiLo
            let negLogFHi := kPellNegLogBinetHi sh depth k rLo rHi lInhPhiHi
            checkDivLogInhomogCert sh abcdBits c3Num twoPowExp
              l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
              logAlphaLo logAlphaHi negLogFLo negLogFHi q
          else false
        else false
      else false :=
  rfl

/-- Soundness of `checkKPellTau1Cert`: produces a certified lower bound on
`|τ₁(k) / log α(k)|`. -/
theorem le_abs_tau1_div_log_alpha_of_checkKPellTau1Cert
    {sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
      lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi k q a b c d n : ℕ}
    (hcert : checkKPellTau1Cert sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
      lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi k q = true)
    (habcd : (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ abcdBits)
    (hl2 : (l2Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 2 ∧ Real.log 2 ≤ (l2Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl3 : (l3Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 3 ∧ Real.log 3 ≤ (l3Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl5 : (l5Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 5 ∧ Real.log 5 ≤ (l5Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl7 : (l7Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 7 ∧ Real.log 7 ≤ (l7Hi : ℝ) / (2 : ℝ) ^ sh)
    (hlPhi : (lPhiLo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log goldenRatio ∧
      Real.log goldenRatio ≤ (lPhiHi : ℝ) / (2 : ℝ) ^ sh)
    (hlInh : (lInhPhiLo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) ∧
      Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) ≤ (lInhPhiHi : ℝ) / (2 : ℝ) ^ sh)
    (hrPhi : (rPhiLo : ℝ) / (2 : ℝ) ^ sh ≤ (goldenRatio ^ 2)⁻¹ ∧
      (goldenRatio ^ 2)⁻¹ ≤ (rPhiHi : ℝ) / (2 : ℝ) ^ sh) :
    (c3Num : ℝ) / (2 : ℝ) ^ twoPowExp ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 - (n : ℝ) * Real.log (kPellRoot k) -
          Real.log (kPellBinetCoeff k (kPellRoot k))) / Real.log (kPellRoot k)| := by
  rw [checkKPellTau1Cert_def] at hcert
  by_cases hcond1 : (Nat.ble 2 k && Nat.ble 1 sh && Nat.ble 1 rPhiLo) = true
  · simp only [hcond1, ↓reduceIte] at hcert
    obtain ⟨_, hrPhi_b⟩ := Bool.and_eq_true_iff.mp hcond1
    have hrPhiPos : 0 < rPhiLo := (nat_ble_eq_true 1 rPhiLo).mp hrPhi_b
    set br := kPellInvRootBracket sh k rPhiLo
    by_cases hbr : checkKPellInvRootBracket sh k br.1 br.2 = true
    · simp only [hbr, ↓reduceIte] at hcert
      obtain ⟨hk, _, hrLoPos, hrHi_lt, hr⟩ :=
        kPellInvRoot_enclosure_of_checkKPellInvRootBracket hbr
      by_cases hwz :
          (Nat.ble (Nat.add (kPellWHi sh br.1 br.2 rPhiLo) 1) (Nat.shiftLeft 1 sh) &&
          Nat.ble (Nat.add (kPellZHi sh k br.2) 1) (Nat.shiftLeft 1 sh)) = true
      · simp only [hwz, ↓reduceIte] at hcert
        obtain ⟨hw_b, hz_b⟩ := Bool.and_eq_true_iff.mp hwz
        have hwHi : kPellWHi sh br.1 br.2 rPhiLo < 2 ^ sh := by
          have := (nat_ble_eq_true _ _).mp hw_b
          rw [nat_add_eq, nat_shiftLeft_eq, one_mul] at this; omega
        have hzHi : kPellZHi sh k br.2 < 2 ^ sh := by
          have := (nat_ble_eq_true _ _).mp hz_b
          rw [nat_add_eq, nat_shiftLeft_eq, one_mul] at this; omega
        set depth := kPellAtanhDepth sh k
        have hlogα := kPellLogAlpha_enclosure sh depth k br.1 br.2 lPhiLo lPhiHi rPhiLo rPhiHi
          hk hr hlPhi hrPhi hrPhiPos hwHi
        have hnegLogF := kPellNegLogBinet_enclosure sh depth k br.1 br.2 lInhPhiLo lInhPhiHi
          hk hr hrLoPos hrHi_lt hlInh hzHi
        have hlogα_pos : 0 < Real.log (kPellRoot k) := Real.log_pos (one_lt_kPellRoot hk)
        have hmain := le_abs_div_inhomog_of_checkDivLogInhomogCert (m5 := n) hcert habcd
          hl2 hl3 hl5 hl7 hlogα_pos hlogα hnegLogF
        simpa only [show ∀ x : ℝ, x + -Real.log (kPellBinetCoeff k (kPellRoot k)) =
          x - Real.log (kPellBinetCoeff k (kPellRoot k)) from fun _ ↦ sub_eq_add_neg _ _]
          using hmain
      · simp only [hwz, Bool.false_eq_true, ↓reduceIte] at hcert
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hcert
  · simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hcert

/-- Batch pure-`Nat` checker verifying `checkKPellTau1Cert` for every `(k, q)` in `entries`. -/
@[expose] def checkKPellTau1Batch (sh abcdBits c3Num twoPowExp
    l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
    lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi : ℕ)
    (entries : List (ℕ × ℕ)) : Bool :=
  entries.all fun entry ↦
    checkKPellTau1Cert sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
      lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi entry.1 entry.2

/-- Definitional formula for `checkKPellTau1Batch`. -/
theorem checkKPellTau1Batch_def (sh abcdBits c3Num twoPowExp
    l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
    lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi : ℕ)
    (entries : List (ℕ × ℕ)) :
    checkKPellTau1Batch sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
      lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi entries =
      entries.all (fun entry ↦
        checkKPellTau1Cert sh abcdBits c3Num twoPowExp
          l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
          lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi entry.1 entry.2) :=
  rfl

/-- Soundness of `checkKPellTau1Batch`: certifies the lower bound on `|τ₁(k) / log α(k)|` for
every `(k, q) ∈ entries`. -/
theorem le_abs_tau1_div_log_alpha_of_checkKPellTau1Batch
    {sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
      lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi : ℕ}
    {entries : List (ℕ × ℕ)}
    (hcert : checkKPellTau1Batch sh abcdBits c3Num twoPowExp
      l2Lo l2Hi l3Lo l3Hi l5Lo l5Hi l7Lo l7Hi
      lPhiLo lPhiHi lInhPhiLo lInhPhiHi rPhiLo rPhiHi entries = true)
    (hl2 : (l2Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 2 ∧ Real.log 2 ≤ (l2Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl3 : (l3Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 3 ∧ Real.log 3 ≤ (l3Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl5 : (l5Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 5 ∧ Real.log 5 ≤ (l5Hi : ℝ) / (2 : ℝ) ^ sh)
    (hl7 : (l7Lo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log 7 ∧ Real.log 7 ≤ (l7Hi : ℝ) / (2 : ℝ) ^ sh)
    (hlPhi : (lPhiLo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log goldenRatio ∧
      Real.log goldenRatio ≤ (lPhiHi : ℝ) / (2 : ℝ) ^ sh)
    (hlInh : (lInhPhiLo : ℝ) / (2 : ℝ) ^ sh ≤ Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) ∧
      Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) ≤ (lInhPhiHi : ℝ) / (2 : ℝ) ^ sh)
    (hrPhi : (rPhiLo : ℝ) / (2 : ℝ) ^ sh ≤ (goldenRatio ^ 2)⁻¹ ∧
      (goldenRatio ^ 2)⁻¹ ≤ (rPhiHi : ℝ) / (2 : ℝ) ^ sh) :
    ∀ entry ∈ entries, ∀ a b c d n : ℕ,
      (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ abcdBits →
      (c3Num : ℝ) / (2 : ℝ) ^ twoPowExp ≤
        |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
            (d : ℝ) * Real.log 7 - (n : ℝ) * Real.log (kPellRoot entry.1) -
            Real.log (kPellBinetCoeff entry.1 (kPellRoot entry.1))) /
          Real.log (kPellRoot entry.1)| := by
  intro entry hentry a b c d n habcd
  have hmem := List.all_eq_true.mp hcert entry hentry
  exact le_abs_tau1_div_log_alpha_of_checkKPellTau1Cert hmem habcd
    hl2 hl3 hl5 hl7 hlPhi hlInh hrPhi

end Papers.arxiv_2504_19052
