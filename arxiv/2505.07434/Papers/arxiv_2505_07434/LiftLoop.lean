module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Viglietta, Yasuyuki Kachi,
   "Efficient Lifting of Discrete Logarithms Modulo Prime Powers", arXiv:2505.07434,
   https://arxiv.org/abs/2505.07434v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giovanni Viglietta and Yasuyuki Kachi,
"Efficient Lifting of Discrete Logarithms Modulo Prime Powers", arXiv:2505.07434 (v2),
https://arxiv.org/abs/2505.07434v2. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, algorithms, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07434.Algorithm

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting Loop Invariants and Step Equivalence

Loop-invariant machinery for the discrete-logarithm lifting algorithms of Giovanni Viglietta and
Yasuyuki Kachi, *Efficient Lifting of Discrete Logarithms Modulo Prime Powers*
(`arXiv:2505.07434v2`), formalized in Lean under standard Lean axioms.

This module proves that the single-iteration updates of Listing 1 (`liftStepPair`) and Listing 3
(`liftStepPairOpt`) agree pointwise with `(e ^ d % p ^ k, e ^ p % p ^ k)` whenever
`p ^ r ∣ e - 1` and `d < p`, proves the unified main-loop invariant (`liftLoop_spec`) establishing
congruence soundness, base-`p` digit bounds, and exact equivalence between `liftLoop` and
`liftLoopOpt`, and proves $p$-adic valuation invariance (`emultiplicity_pow_sub_one_eq`) across
prime-to-`p` multiples of `orderOf (a : ZMod p)`.

## Main declarations

- `liftStepPair_eq`, `liftStepPairOpt_eq`, `liftStepPairOpt_eq_liftStepPair`: exact evaluation of
  the `(f, e')` updates in Listings 1 and 3 and their pointwise equality.
- `liftLoop_spec`, `liftLoopOpt_eq_liftLoop`: unified main-loop invariant proving congruence
  soundness, digit bound `yFinal < u * p ^ (k - r)`, residue preservation `yFinal ≡ y [MOD u]`,
  and exact equality `liftLoopOpt = liftLoop`.
- `emultiplicity_pow_sub_one_eq`: equality of extended $p$-adic valuations
  `emultiplicity (p : ℤ) (a ^ s - 1) = emultiplicity (p : ℤ) (a ^ orderOf (a : ZMod p) - 1)` when
  `p` is prime, `orderOf (a : ZMod p) ∣ s`, and `¬ p ∣ s`.

## Source correspondence

- Section 3, Theorem 4 (`\label{t:1}`, `lines 287–312, 322–336`): `liftLoop_spec`.
- Section 4 (`\label{s:4}`, `lines 377–442`) and Listing 3:
  `liftStepPair_eq`, `liftStepPairOpt_eq`, `liftStepPairOpt_eq_liftStepPair`,
  `liftLoopOpt_eq_liftLoop`.
- Section 5 (`\label{s:5}`, `line 458`): `emultiplicity_pow_sub_one_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_07434

open ZMod

/-! ### Step-pair evaluation and equivalence between Listings 1 and 3 -/

/-- Exact evaluation of `liftStepPair`: whenever `(p : ℤ) ^ r ∣ e - 1` and `d < p`,
`liftStepPair p k ((p : ℤ) ^ k) e d r = ((e ^ d) % p ^ k, (e ^ p) % p ^ k)`. -/
theorem liftStepPair_eq {p k r d : ℕ} {e : ℤ}
    (hdvd : (p : ℤ) ^ r ∣ e - 1) (hd : d < p) :
    liftStepPair p k ((p : ℤ) ^ k) e d r =
      ((e ^ d) % (p : ℤ) ^ k, (e ^ p) % (p : ℤ) ^ k) := by
  rw [liftStepPair_def]
  split_ifs with h2r
  · exact Prod.ext
      (pow_emod_eq_one_add_mul_of_two_mul_ge hdvd h2r d).symm
      (pow_emod_eq_one_add_mul_of_two_mul_ge hdvd h2r p).symm
  · refine Prod.ext rfl ?_
    dsimp only
    rw [← Int.mul_emod, ← pow_add, Nat.add_sub_of_le (le_of_lt hd)]

/-- Exact evaluation of `liftStepPairOpt`: for a prime `p`, `1 ≤ k`, `(p : ℤ) ^ r ∣ e - 1`, and
`d < p`, `liftStepPairOpt p k ((p : ℤ) ^ k) e d r = ((e ^ d) % p ^ k, (e ^ p) % p ^ k)`. -/
theorem liftStepPairOpt_eq {p k r d : ℕ} {e : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (hdvd : (p : ℤ) ^ r ∣ e - 1) (hd : d < p) :
    liftStepPairOpt p k ((p : ℤ) ^ k) e d r =
      ((e ^ d) % (p : ℤ) ^ k, (e ^ p) % (p : ℤ) ^ k) := by
  rw [liftStepPairOpt_def]
  split_ifs with h2r h3r
  · exact Prod.ext
      (pow_emod_eq_one_add_mul_of_two_mul_ge hdvd h2r d).symm
      (pow_emod_eq_one_add_mul_of_two_mul_ge hdvd h2r p).symm
  · exact Prod.ext
      (pow_emod_eq_one_add_quad_of_three_mul_ge hdvd h3r d).symm
      (pow_emod_eq_one_add_quad_of_three_mul_ge hdvd h3r p).symm
  · have hm2 : (2 : ℤ) ≤ (p : ℤ) ^ k := by
      calc
        (2 : ℤ) ≤ (p : ℤ) ^ 1 := by
          rw [pow_one]
          exact_mod_cast hp.two_le
        _ ≤ (p : ℤ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hk
    exact powDual_eq_pow_emod_pair hm2 (le_of_lt hd) e 15

/-- Pointwise equivalence between the optimized and basic single-step updates `liftStepPairOpt`
and `liftStepPair`. -/
theorem liftStepPairOpt_eq_liftStepPair {p k r d : ℕ} {e : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (hdvd : (p : ℤ) ^ r ∣ e - 1) (hd : d < p) :
    liftStepPairOpt p k ((p : ℤ) ^ k) e d r = liftStepPair p k ((p : ℤ) ^ k) e d r := by
  rw [liftStepPairOpt_eq hp hk hdvd hd, liftStepPair_eq hdvd hd]

/-! ### Unified main-loop invariant and equivalence between `liftLoop` and `liftLoopOpt` -/

private lemma modEq_one_add_of_pow_modEq {p k r : ℕ} {e e0 h : ℤ}
    (hrk : r < k)
    (he : e ≡ e0 [ZMOD (p : ℤ) ^ k])
    (he0 : e0 ≡ 1 + h * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)]) :
    e ≡ 1 + h * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)] :=
  (he.of_dvd (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hrk))).trans he0

private lemma dvd_sub_one_of_modEq_one_add {p r : ℕ} {e h : ℤ}
    (he : e ≡ 1 + h * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)]) :
    (p : ℤ) ^ r ∣ e - 1 := by
  have he_r : e ≡ 1 + h * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ r] :=
    he.of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_succ r))
  have h1 : 1 + h * (p : ℤ) ^ r ≡ 1 [ZMOD (p : ℤ) ^ r] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-h, by ring⟩
  exact (he_r.trans h1).symm.dvd

private lemma lift_digit_step_modEq {p k r d : ℕ} {b' c e f g h : ℤ}
    (hr1 : 1 ≤ r) (hrk : r < k)
    (hbc : (p : ℤ) ^ r ∣ b' - c)
    (he : e ≡ 1 + h * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)])
    (hf : f ≡ e ^ d [ZMOD (p : ℤ) ^ k])
    (hd_eq : (d : ℤ) = (g * ((b' - c) / (p : ℤ) ^ r)) % (p : ℤ))
    (hg : g * (h * b') ≡ 1 [ZMOD (p : ℤ)]) :
    (p : ℤ) ^ (r + 1) ∣ b' - (c * f) % (p : ℤ) ^ k := by
  have hdvd_e : (p : ℤ) ^ r ∣ e - 1 := dvd_sub_one_of_modEq_one_add he
  have h2r : r + 1 ≤ r + r := by omega
  have hf_r1 : f ≡ 1 + (e - 1) * (d : ℤ) [ZMOD (p : ℤ) ^ (r + 1)] :=
    (hf.of_dvd (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hrk))).trans
      (pow_modEq_one_add_mul_of_two_mul_ge hdvd_e h2r d)
  have he_sub : e - 1 ≡ h * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)] := by
    have hsub := he.sub_right 1
    simpa only [add_sub_cancel_left] using hsub
  have hf_h : f ≡ 1 + h * (d : ℤ) * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)] := by
    refine hf_r1.trans ?_
    have hmul := (he_sub.mul_right (d : ℤ)).add_left 1
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hc_mod_p : c ≡ b' [ZMOD (p : ℤ)] := by
    have hp_dvd : (p : ℤ) ∣ b' - c :=
      dvd_trans (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) hr1) hbc
    exact Int.modEq_iff_dvd.mpr hp_dvd
  set q : ℤ := (b' - c) / (p : ℤ) ^ r
  have hq_mul : (p : ℤ) ^ r * q = b' - c := Int.mul_ediv_cancel' hbc
  have hd_mod_p : (d : ℤ) ≡ g * q [ZMOD (p : ℤ)] := by
    rw [hd_eq]
    exact Int.mod_modEq (g * q) (p : ℤ)
  have hchd_mod_p : c * h * (d : ℤ) ≡ q [ZMOD (p : ℤ)] := by
    calc
      c * h * (d : ℤ) ≡ b' * h * (g * q) [ZMOD (p : ℤ)] :=
        ((hc_mod_p.mul_right h).mul hd_mod_p)
      _ = (g * (h * b')) * q := by ring
      _ ≡ 1 * q [ZMOD (p : ℤ)] := hg.mul_right q
      _ = q := one_mul q
  have hchd_pr : c * h * (d : ℤ) * (p : ℤ) ^ r ≡ b' - c [ZMOD (p : ℤ) ^ (r + 1)] := by
    obtain ⟨t, ht⟩ := hchd_mod_p.dvd
    rw [Int.modEq_iff_dvd, pow_succ']
    refine ⟨t, ?_⟩
    calc
      b' - c - c * h * (d : ℤ) * (p : ℤ) ^ r
          = (q - c * h * (d : ℤ)) * (p : ℤ) ^ r := by linarith
      _ = ((p : ℤ) * t) * (p : ℤ) ^ r := by rw [ht]
      _ = (p : ℤ) * (p : ℤ) ^ r * t := by ring
  have hcf_mod : (c * f) % (p : ℤ) ^ k ≡ b' [ZMOD (p : ℤ) ^ (r + 1)] := by
    calc
      (c * f) % (p : ℤ) ^ k ≡ c * f [ZMOD (p : ℤ) ^ (r + 1)] :=
        (Int.mod_modEq _ _).of_dvd (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hrk))
      _ ≡ c * (1 + h * (d : ℤ) * (p : ℤ) ^ r) [ZMOD (p : ℤ) ^ (r + 1)] := hf_h.mul_left c
      _ = c + c * h * (d : ℤ) * (p : ℤ) ^ r := by ring
      _ ≡ c + (b' - c) [ZMOD (p : ℤ) ^ (r + 1)] := hchd_pr.add_left c
      _ = b' := by ring
  exact hcf_mod.dvd

/-- Unified loop invariant and equivalence theorem for `liftLoop` and `liftLoopOpt`.
Starting from state `(c, e, v = p ^ r, y, r, u)` satisfying the loop invariants, both `liftLoop`
and `liftLoopOpt` return the same `yFinal` satisfying `yFinal < u * p ^ (k - r)`,
`a ^ (s * yFinal + z') ≡ b' [ZMOD p ^ k]`, and `yFinal ≡ y [MOD u]`. -/
theorem liftLoop_spec {p k s z' : ℕ} {a b' g h : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k)
    (hb'_lo : 0 ≤ b') (hb'_hi : b' < (p : ℤ) ^ k)
    (c e : ℤ) (y r u : ℕ)
    (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hg : r < k → g * (h * b') ≡ 1 [ZMOD (p : ℤ)])
    (hc_lo : 0 ≤ c) (hc_hi : c < (p : ℤ) ^ k)
    (hc_pow : c ≡ a ^ (s * y + z') [ZMOD (p : ℤ) ^ k])
    (hbc : (p : ℤ) ^ r ∣ b' - c)
    (he_pow : e ≡ a ^ (s * u) [ZMOD (p : ℤ) ^ k])
    (he_step : ∀ j, r + j < k →
      e ^ (p ^ j) ≡ 1 + h * (p : ℤ) ^ (r + j) [ZMOD (p : ℤ) ^ (r + j + 1)])
    (hy_lt : y < u) :
    let yFinal := liftLoop p k ((p : ℤ) ^ k) b' g c e ((p : ℤ) ^ r) y r u
    liftLoopOpt p k ((p : ℤ) ^ k) b' g c e ((p : ℤ) ^ r) y r u = yFinal ∧
      a ^ (s * yFinal + z') ≡ b' [ZMOD (p : ℤ) ^ k] ∧
      yFinal < u * p ^ (k - r) ∧
      yFinal ≡ y [MOD u] := by
  generalize hn : k - r = n
  induction n using Nat.strong_induction_on generalizing c e y r u with
  | ind n ih =>
    by_cases hcond : b' ≠ c ∧ r < k
    · rcases hcond with ⟨hbc_ne, hr_lt⟩
      have he_r : e ≡ 1 + h * (p : ℤ) ^ r [ZMOD (p : ℤ) ^ (r + 1)] := by
        simpa only [pow_zero, pow_one, add_zero] using he_step 0 (by omega)
      have hdvd_e : (p : ℤ) ^ r ∣ e - 1 := dvd_sub_one_of_modEq_one_add he_r
      set d := liftDigit p b' c ((p : ℤ) ^ r) g
      have hd_lt : d < p := liftDigit_lt hp.pos b' c ((p : ℤ) ^ r) g
      have hd_coe : (d : ℤ) = (g * ((b' - c) / (p : ℤ) ^ r)) % (p : ℤ) :=
        liftDigit_coe hp.pos b' c ((p : ℤ) ^ r) g
      have hfe_eq :
          liftStepPair p k ((p : ℤ) ^ k) e d r =
            ((e ^ d) % (p : ℤ) ^ k, (e ^ p) % (p : ℤ) ^ k) :=
        liftStepPair_eq hdvd_e hd_lt
      have hfe_opt :
          liftStepPairOpt p k ((p : ℤ) ^ k) e d r =
            liftStepPair p k ((p : ℤ) ^ k) e d r :=
        liftStepPairOpt_eq_liftStepPair hp hk hdvd_e hd_lt
      set c' : ℤ := (c * ((e ^ d) % (p : ℤ) ^ k)) % (p : ℤ) ^ k
      set e' : ℤ := (e ^ p) % (p : ℤ) ^ k
      have hm_pos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (Int.natCast_pos.mpr hp.pos) k
      have hc'_lo : 0 ≤ c' := Int.emod_nonneg _ hm_pos.ne'
      have hc'_hi : c' < (p : ℤ) ^ k := Int.emod_lt_of_pos _ hm_pos
      have hc'_pow : c' ≡ a ^ (s * (y + d * u) + z') [ZMOD (p : ℤ) ^ k] := by
        calc
          c' ≡ c * ((e ^ d) % (p : ℤ) ^ k) [ZMOD (p : ℤ) ^ k] := Int.mod_modEq _ _
          _ ≡ c * e ^ d [ZMOD (p : ℤ) ^ k] := (Int.mod_modEq _ _).mul_left c
          _ ≡ a ^ (s * y + z') * (a ^ (s * u)) ^ d [ZMOD (p : ℤ) ^ k] :=
            hc_pow.mul (he_pow.pow d)
          _ = a ^ (s * (y + d * u) + z') := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
      have hbc' : (p : ℤ) ^ (r + 1) ∣ b' - c' :=
        lift_digit_step_modEq hr1 hr_lt hbc he_r (Int.mod_modEq (e ^ d) _) hd_coe (hg hr_lt)
      have he'_pow : e' ≡ a ^ (s * (u * p)) [ZMOD (p : ℤ) ^ k] := by
        calc
          e' ≡ e ^ p [ZMOD (p : ℤ) ^ k] := Int.mod_modEq _ _
          _ ≡ (a ^ (s * u)) ^ p [ZMOD (p : ℤ) ^ k] := he_pow.pow p
          _ = a ^ (s * (u * p)) := by
            rw [← pow_mul]
            congr 1
            ring
      have he'_step : ∀ j, r + 1 + j < k →
          e' ^ (p ^ j) ≡ 1 + h * (p : ℤ) ^ (r + 1 + j) [ZMOD (p : ℤ) ^ (r + 1 + j + 1)] := by
        intro j hj
        have he'_mod : e' ^ (p ^ j) ≡ e ^ (p ^ (j + 1)) [ZMOD (p : ℤ) ^ k] := by
          have h1 : e' ^ (p ^ j) ≡ (e ^ p) ^ (p ^ j) [ZMOD (p : ℤ) ^ k] :=
            (Int.mod_modEq (e ^ p) _).pow (p ^ j)
          rw [← pow_mul, ← pow_succ'] at h1
          exact h1
        have hstep_j := he_step (j + 1) (by omega)
        rw [show r + (j + 1) = r + 1 + j by omega] at hstep_j
        exact modEq_one_add_of_pow_modEq hj he'_mod hstep_j
      have hy'_lt : y + d * u < u * p := by
        have hd_le : d + 1 ≤ p := hd_lt
        nlinarith
      have hlt_n : k - (r + 1) < n := by omega
      have hih := ih (k - (r + 1)) hlt_n c' e' (y + d * u) (r + 1) (u * p)
        (by omega) (by omega) (fun _ ↦ hg hr_lt) hc'_lo hc'_hi hc'_pow hbc'
        he'_pow he'_step hy'_lt rfl
      have hstep_basic :
          liftLoop p k ((p : ℤ) ^ k) b' g c e ((p : ℤ) ^ r) y r u =
            liftLoop p k ((p : ℤ) ^ k) b' g c' e' ((p : ℤ) ^ (r + 1))
              (y + d * u) (r + 1) (u * p) := by
        rw [liftLoop_step p k ((p : ℤ) ^ k) b' g c e ((p : ℤ) ^ r) y r u hbc_ne hr_lt]
        dsimp only
        rw [hfe_eq, ← pow_succ]
      have hstep_opt :
          liftLoopOpt p k ((p : ℤ) ^ k) b' g c e ((p : ℤ) ^ r) y r u =
            liftLoopOpt p k ((p : ℤ) ^ k) b' g c' e' ((p : ℤ) ^ (r + 1))
              (y + d * u) (r + 1) (u * p) := by
        rw [liftLoopOpt_step p k ((p : ℤ) ^ k) b' g c e ((p : ℤ) ^ r) y r u hbc_ne hr_lt]
        dsimp only
        rw [hfe_opt, hfe_eq, ← pow_succ]
      rcases hih with ⟨heq_opt, hsound, hbound, hmod_u⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstep_opt, hstep_basic]
        exact heq_opt
      · rw [hstep_basic]
        exact hsound
      · rw [hstep_basic, ← hn]
        have hexp : u * p * p ^ (k - (r + 1)) = u * p ^ (k - r) := by
          rw [mul_assoc, ← pow_succ', show k - (r + 1) + 1 = k - r by omega]
        rw [← hexp]
        exact hbound
      · rw [hstep_basic]
        have h1 : liftLoop p k ((p : ℤ) ^ k) b' g c' e' ((p : ℤ) ^ (r + 1))
            (y + d * u) (r + 1) (u * p) ≡ y + d * u [MOD u] :=
          hmod_u.of_dvd (dvd_mul_right u p)
        have h2 : y + d * u ≡ y [MOD u] := by
          rw [Nat.ModEq, Nat.add_mul_mod_self_right]
        exact h1.trans h2
    · have hstop_basic := liftLoop_stop p k ((p : ℤ) ^ k) b' g c e ((p : ℤ) ^ r) y r u hcond
      have hstop_opt := liftLoopOpt_stop p k ((p : ℤ) ^ k) b' g c e ((p : ℤ) ^ r) y r u hcond
      have hbc_eq : b' = c := by
        by_contra hne
        have hr_eq : r = k := by omega
        subst hr_eq
        obtain ⟨t, ht⟩ := hbc
        have hm_pos : (0 : ℤ) < (p : ℤ) ^ r := pow_pos (Int.natCast_pos.mpr hp.pos) r
        have hdiff_lt : b' - c < (p : ℤ) ^ r := by linarith
        have hdiff_gt : -((p : ℤ) ^ r) < b' - c := by linarith
        have ht0 : t = 0 := by
          rcases lt_trichotomy t 0 with hlt | rfl | hgt
          · have : (p : ℤ) ^ r * t ≤ -((p : ℤ) ^ r) := by nlinarith
            linarith
          · rfl
          · have : (p : ℤ) ^ r ≤ (p : ℤ) ^ r * t := by nlinarith
            linarith
        subst ht0
        simp only [mul_zero] at ht
        exact hne (sub_eq_zero.mp ht)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstop_opt, hstop_basic]
      · rw [hstop_basic, hbc_eq]
        exact hc_pow.symm
      · rw [hstop_basic, ← hn]
        have hpow_ge : 1 ≤ p ^ (k - r) := Nat.one_le_pow (k - r) p hp.pos
        nlinarith
      · rw [hstop_basic]

/-- Standalone equivalence between `liftLoopOpt` and `liftLoop` under the loop invariants. -/
theorem liftLoopOpt_eq_liftLoop {p k s z' : ℕ} {a b' g h : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k)
    (hb'_lo : 0 ≤ b') (hb'_hi : b' < (p : ℤ) ^ k)
    (c e : ℤ) (y r u : ℕ)
    (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hg : r < k → g * (h * b') ≡ 1 [ZMOD (p : ℤ)])
    (hc_lo : 0 ≤ c) (hc_hi : c < (p : ℤ) ^ k)
    (hc_pow : c ≡ a ^ (s * y + z') [ZMOD (p : ℤ) ^ k])
    (hbc : (p : ℤ) ^ r ∣ b' - c)
    (he_pow : e ≡ a ^ (s * u) [ZMOD (p : ℤ) ^ k])
    (he_step : ∀ j, r + j < k →
      e ^ (p ^ j) ≡ 1 + h * (p : ℤ) ^ (r + j) [ZMOD (p : ℤ) ^ (r + j + 1)])
    (hy_lt : y < u) :
    liftLoopOpt p k ((p : ℤ) ^ k) b' g c e ((p : ℤ) ^ r) y r u =
      liftLoop p k ((p : ℤ) ^ k) b' g c e ((p : ℤ) ^ r) y r u :=
  (liftLoop_spec hp hk hb'_lo hb'_hi c e y r u hr1 hrk hg hc_lo hc_hi hc_pow hbc he_pow he_step
    hy_lt).1

/-! ### Valuation invariance across prime-to-`p` multiples of `orderOf (a : ZMod p)` -/

/-- If `p` is prime, `orderOf (a : ZMod p) ∣ s`, and `¬ p ∣ s`, then `a ^ s - 1` and
`a ^ orderOf (a : ZMod p) - 1` have the same extended `p`-adic valuation. -/
theorem emultiplicity_pow_sub_one_eq {p s : ℕ} {a : ℤ}
    (hp : p.Prime) (hd_dvd : orderOf (a : ZMod p) ∣ s) (hps : ¬ p ∣ s) :
    emultiplicity (p : ℤ) (a ^ s - 1) =
      emultiplicity (p : ℤ) (a ^ orderOf (a : ZMod p) - 1) := by
  set d := orderOf (a : ZMod p)
  obtain ⟨q, hsq⟩ := hd_dvd
  have hpq : ¬ p ∣ q := fun h ↦ hps (hsq ▸ dvd_mul_of_dvd_right h d)
  have had_mod : a ^ d ≡ 1 [ZMOD (p : ℤ)] := (orderOf_intCast_dvd_iff_modEq a).mp dvd_rfl
  have had_dvd1 : (p : ℤ) ^ 1 ∣ a ^ d - 1 := by
    rw [pow_one]
    exact had_mod.symm.dvd
  have h1_le : ((1 : ℕ) : ℕ∞) ≤ emultiplicity (p : ℤ) (a ^ d - 1) :=
    pow_dvd_iff_le_emultiplicity.mp had_dvd1
  generalize hval : emultiplicity (p : ℤ) (a ^ d - 1) = e at h1_le ⊢
  cases e with
  | top =>
    have had_eq : a ^ d - 1 = 0 := by
      by_contra hne
      obtain ⟨n, hn⟩ : FiniteMultiplicity (p : ℤ) (a ^ d - 1) :=
        Int.finiteMultiplicity_iff.mpr ⟨by
          have hp2 := hp.two_le
          omega, hne⟩
      have htop_le : ((n + 1 : ℕ) : ℕ∞) ≤ emultiplicity (p : ℤ) (a ^ d - 1) := by
        rw [hval]
        exact le_top
      exact hn (pow_dvd_iff_le_emultiplicity.mpr htop_le)
    have had1 : a ^ d = 1 := sub_eq_zero.mp had_eq
    have has1 : a ^ s = 1 := by rw [hsq, pow_mul, had1, one_pow]
    rw [has1, sub_self, emultiplicity_zero_right]
  | coe r =>
    have hr1 : 1 ≤ r := Nat.cast_le.mp h1_le
    obtain ⟨hdvd_r, hndvd_r1⟩ := emultiplicity_eq_coe.mp hval
    have has_eq : a ^ s = (a ^ d) ^ q := by rw [hsq, pow_mul]
    have hbinom := pow_modEq_one_add_mul_of_two_mul_ge (k := r + 1) hdvd_r (by omega) q
    rw [← has_eq] at hbinom
    have hdvd_s : (p : ℤ) ^ r ∣ a ^ s - 1 := by
      have hsub : (p : ℤ) ^ r ∣ (a ^ d - 1) * (q : ℤ) := dvd_mul_of_dvd_left hdvd_r (q : ℤ)
      have hdiff : (p : ℤ) ^ r ∣ a ^ s - (1 + (a ^ d - 1) * (q : ℤ)) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ r)) hbinom.symm.dvd
      have hring : a ^ s - 1 = (a ^ s - (1 + (a ^ d - 1) * (q : ℤ))) + (a ^ d - 1) * (q : ℤ) := by
        ring
      rw [hring]
      exact dvd_add hdiff hsub
    have hndvd_s : ¬ (p : ℤ) ^ (r + 1) ∣ a ^ s - 1 := by
      intro hd
      have hd1 : a ^ s ≡ 1 [ZMOD (p : ℤ) ^ (r + 1)] := Int.modEq_iff_dvd.mpr (by
        obtain ⟨t, ht⟩ := hd
        exact ⟨-t, by linarith⟩)
      have hq_mul : (p : ℤ) ^ (r + 1) ∣ (a ^ d - 1) * (q : ℤ) := by
        simpa only [add_sub_cancel_left] using (hbinom.symm.trans hd1).symm.dvd
      obtain ⟨m, hm⟩ := hdvd_r
      have hp_dvd_mq : (p : ℤ) ∣ m * (q : ℤ) := by
        rw [hm, pow_succ, mul_assoc] at hq_mul
        exact Int.dvd_of_mul_dvd_mul_left
          (pow_ne_zero r (Int.natCast_ne_zero.mpr hp.ne_zero)) hq_mul
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_dvd_mq with hpm | hpq_int
      · apply hndvd_r1
        rw [hm, pow_succ]
        exact mul_dvd_mul_left ((p : ℤ) ^ r) hpm
      · exact hpq (Int.natCast_dvd_natCast.mp hpq_int)
    exact emultiplicity_eq_coe.mpr ⟨hdvd_s, hndvd_s⟩

end Papers.arxiv_2505_07434
