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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2505_07434.DualPow
public import Papers.arxiv_2505_07434.PrimePowerOrder

import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Positivity

/-!
# Bach's Lifting Homomorphism and Complexity Comparison

Formalization of Bach's discrete-logarithm lifting homomorphism $\theta$, the Chinese Remainder
Theorem reconstruction modulo $\varphi(p^k) = (p - 1) p^{k - 1}$, and the asymptotic and concrete
running-time comparisons between Bach's method and the optimized prime-power lifting algorithm
from Giovanni Viglietta and Yasuyuki Kachi, *Efficient Lifting of Discrete Logarithms Modulo Prime
Powers* (`arXiv:2505.07434v2`), formalized in Lean under standard Lean axioms.

## Main declarations

- **Bach's homomorphism $\theta$**:
  - `bachTheta`, `bachTheta_def`, `bachTheta_one`, `bachTheta_one_right`: Bach's map
    $\theta(x) = \lfloor (x^{(p - 1) p^{k - 1}} - 1) / p^k \rfloor \bmod p^{k - 1}$ and its base
    evaluations.
  - `bachTheta_num_dvd`: Euler-totient divisibility $p^k \mid x^{(p - 1) p^{k - 1}} - 1$ when $p$
    is prime, $1 \le k$, and $p \nmid x$.
  - `bachTheta_nonneg`, `bachTheta_lt`: canonical residue bounds $0 \le \theta(x) < p^{k - 1}$ for
    prime $p$.
  - `pow_totient_modEq_one_add_bachTheta`, `bachTheta_modEq_iff`: exact modulo-$p^{2k - 1}$
    characterization $x^{(p - 1) p^{k - 1}} \equiv 1 + p^k \theta(x) \pmod{p^{2k - 1}}$.
  - `bachTheta_eq_mod_two_mul_sub_one`, `bachTheta_eq_modPow`: computing $\theta(x)$ from a single
    modular exponentiation modulo $p^{2k - 1}$.
  - `bachTheta_eq_of_modEq`: congruence invariance of $\theta(x)$ modulo $p^k$.
  - `bachTheta_mul_modEq`, `bachTheta_pow_modEq`: multiplicative-to-additive homomorphism laws
    $\theta(x w) \equiv \theta(x) + \theta(w) \pmod{p^{k - 1}}$ and
    $\theta(a^n) \equiv n \theta(a) \pmod{p^{k - 1}}$.
  - `modEq_one_of_bachTheta_eq_zero`: kernel property showing that for an odd prime $p$,
    $w \equiv 1 \pmod p$ and $\theta(w) = 0$ imply $w \equiv 1 \pmod{p^k}$.
- **CRT exponent reconstruction and statement note**:
  - `bach_printed_modulus_counterexample`: concrete witness ($p = 3$, $k = 2$, $a = 2$, $b = 5$,
    $z = 1$, $y = 2$) showing that reducing $((z - y) p^{k - 1} + y)$ modulo the printed quantity
    $p^{(p - 1) p^{k - 1}}$ yields $728$ with $2^{728} \not\equiv 5 \pmod 9$.
  - `bachReconstruct`, `bachReconstruct_def`, `bachReconstruct_lt`,
    `bachReconstruct_modEq_sub_one`, `bachReconstruct_modEq_pow`: repaired CRT reconstruction
    modulo $(p - 1) p^{k - 1}$.
  - `bachReconstruct_pow_modEq`, `bach_repaired_lift_modEq`,
    `bachTheta_mul_modEq_of_pow_modEq`, `exists_bachTheta_mul_modEq_iff`, `bach_solvable_iff`:
    soundness and completeness of Bach's lifting method for odd primes.
- **Complexity bounds and factor-of-8 comparison**:
  - `opt_loop_mul_bound`, `four_mul_clog_isBigO_log`: arithmetic loop bound and asymptotic
    $O(\log p)$ bound for the preliminary $4 \lceil \log_2 p \rceil$ overhead.
  - `logb_prime_pow_natCast`, `logb_prime_pow_two_mul_sub_one`, `bach_complexity_eq`,
    `bach_exp_mulCount_le`: Bach's $4 k \log_2 p \cdot M(2k - 1)$ running-time identity and
    modular-multiplication bound.
  - `IsSuperlinearCost`, `isSuperlinearCost_def`, `isSuperlinearCost_iff`, `isSuperlinearCost_sq`,
    `isSuperlinearCost_mul_log`: super-linear digit multiplication cost predicate and canonical
    schoolbook $n^2$ and quasilinear $n \log(n + 1)$ instantiations.
  - `bach_to_opt_leading_ratio_ge`, `eventually_bach_to_opt_leading_ratio_ge`,
    `eventually_bach_to_opt_ratio_ge`, `bach_to_opt_sq_ratio_ge_nine`,
    `bach_to_opt_sq_ratio_gt_eight`: finite-$k$ ratio bound $8 - 4/k \le 4 M(2k - 1)/M(k)$,
    asymptotic $(8 - \varepsilon)$ improvement for arbitrary super-linear costs, and $\ge 9 > 8$
    ratio for schoolbook multiplication for all $k \ge 2$.

## Source correspondence

- Section 4 (`\label{s:4}`, `lines 351–358`):
  `bachTheta`, `bachTheta_num_dvd`, `pow_totient_modEq_one_add_bachTheta`,
  `bachTheta_eq_mod_two_mul_sub_one`, `bachTheta_eq_modPow`, `bachTheta_eq_of_modEq`,
  `bachTheta_mul_modEq`, `bachTheta_pow_modEq`, `modEq_one_of_bachTheta_eq_zero`,
  `bach_printed_modulus_counterexample`, `bachReconstruct`, `bachReconstruct_pow_modEq`,
  `bach_repaired_lift_modEq`, `exists_bachTheta_mul_modEq_iff`, `bach_solvable_iff`.
- Section 4 (`\label{e:bach}`, `lines 359–366`):
  `logb_prime_pow_natCast`, `logb_prime_pow_two_mul_sub_one`, `bach_complexity_eq`,
  `bach_exp_mulCount_le`.
- Abstract (`line 74`), Section 4 (`\label{e:new2}`, `lines 348, 445–448`), and Section 5
  (`line 461`):
  `opt_loop_mul_bound`, `four_mul_clog_isBigO_log`.
- Section 4 (`lines 344, 449–453`):
  `IsSuperlinearCost`, `isSuperlinearCost_sq`, `isSuperlinearCost_mul_log`,
  `bach_to_opt_leading_ratio_ge`, `eventually_bach_to_opt_leading_ratio_ge`,
  `eventually_bach_to_opt_ratio_ge`, `bach_to_opt_sq_ratio_ge_nine`,
  `bach_to_opt_sq_ratio_gt_eight`.

## Formalization Notes

- Section 4 (`line 356`): In the summary of Bach's reconstruction step, the final reduction is
  printed as $x = ((z - y) p^{k - 1} + y) \bmod p^{(p - 1) p^{k - 1}}$ instead of reducing modulo
  $\varphi(p^k) = (p - 1) p^{k - 1}$. Because $p^{(p - 1) p^{k - 1}} \equiv 1 \pmod{p - 1}$ for
  every odd prime $p$, Euclidean reduction modulo $p^{(p - 1) p^{k - 1}}$ alters the residue modulo
  $p - 1$ whenever $(z - y) p^{k - 1} + y < 0$ (witnessed for $p = 3$, $k = 2$, $a = 2$, $b = 5$,
  $z = 1$, $y = 2$ in `bach_printed_modulus_counterexample`). Reducing modulo $(p - 1) p^{k - 1}$
  (`bachReconstruct`) preserves both $x \equiv z \pmod{p - 1}$ and $x \equiv y \pmod{p^{k - 1}}$,
  yielding the repaired lifting theorems `bachReconstruct_pow_modEq`,
  `bach_repaired_lift_modEq`, `exists_bachTheta_mul_modEq_iff`, and `bach_solvable_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2505_07434

open ZMod

/-! ### Bach's homomorphism `bachTheta` -/

/-- Bach's prime-power lifting map
$\theta(x) = \lfloor (x^{(p - 1) p^{k - 1}} - 1) / p^k \rfloor \bmod p^{k - 1}$, mapping units
modulo $p^k$ into the additive residue range $\{0, \dots, p^{k - 1} - 1\}$. -/
def bachTheta (p k : ℕ) (x : ℤ) : ℤ :=
  ((x ^ ((p - 1) * p ^ (k - 1)) - 1) / (p : ℤ) ^ k) % (p : ℤ) ^ (k - 1)

/-- Unfolding equation for `bachTheta`. -/
theorem bachTheta_def (p k : ℕ) (x : ℤ) :
    bachTheta p k x =
      ((x ^ ((p - 1) * p ^ (k - 1)) - 1) / (p : ℤ) ^ k) % (p : ℤ) ^ (k - 1) :=
  rfl

@[simp, grind =]
theorem bachTheta_one (p k : ℕ) : bachTheta p k 1 = 0 := by
  rw [bachTheta_def, one_pow, sub_self, Int.zero_ediv, Int.zero_emod]

@[simp, grind =]
theorem bachTheta_one_right (p : ℕ) (x : ℤ) : bachTheta p 1 x = 0 := by
  simp only [bachTheta_def, Nat.sub_self, pow_zero, Int.emod_one]

/-- For a prime `p`, exponent `1 ≤ k`, and integer `x` not divisible by `p`, `(p : ℤ) ^ k` divides
`x ^ ((p - 1) * p ^ (k - 1)) - 1`. -/
theorem bachTheta_num_dvd {p k : ℕ} {x : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (hx : ¬ (p : ℤ) ∣ x) :
    (p : ℤ) ^ k ∣ x ^ ((p - 1) * p ^ (k - 1)) - 1 := by
  have hcop : IsCoprime x ((p ^ k : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hx).pow_left).symm
  have hpow : (x : ZMod (p ^ k)) ^ Nat.totient (p ^ k) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, coe_unitOfIsCoprime, Units.val_one] using
      congr_arg Units.val (ZMod.pow_totient (unitOfIsCoprime x hcop))
  have htot : Nat.totient (p ^ k) = (p - 1) * p ^ (k - 1) := by
    rw [Nat.totient_prime_pow hp (by omega), mul_comm]
  rw [htot, ← Int.cast_pow, ← Int.cast_one, intCast_eq_intCast_iff, Nat.cast_pow] at hpow
  exact hpow.symm.dvd

/-- For any prime `p`, `bachTheta p k x` is nonnegative. -/
theorem bachTheta_nonneg {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ℤ) :
    0 ≤ bachTheta p k x := by
  rw [bachTheta_def]
  exact Int.emod_nonneg _ (pow_ne_zero (k - 1) (Int.natCast_ne_zero.mpr hp.ne_zero))

/-- For any prime `p`, `bachTheta p k x` is strictly less than `(p : ℤ) ^ (k - 1)`. -/
theorem bachTheta_lt {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ℤ) :
    bachTheta p k x < (p : ℤ) ^ (k - 1) := by
  rw [bachTheta_def]
  exact Int.emod_lt_of_pos _ (pow_pos (Int.natCast_pos.mpr hp.pos) (k - 1))

/-- For a prime `p`, exponent `1 ≤ k`, and integer `x` not divisible by `p`, raising `x` to
`(p - 1) * p ^ (k - 1)` satisfies
`x ^ ((p - 1) * p ^ (k - 1)) ≡ 1 + (p : ℤ) ^ k * bachTheta p k x [ZMOD (p : ℤ) ^ (2 * k - 1)]`. -/
theorem pow_totient_modEq_one_add_bachTheta {p k : ℕ} {x : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (hx : ¬ (p : ℤ) ∣ x) :
    x ^ ((p - 1) * p ^ (k - 1)) ≡
      1 + (p : ℤ) ^ k * bachTheta p k x [ZMOD (p : ℤ) ^ (2 * k - 1)] := by
  set q : ℤ := (x ^ ((p - 1) * p ^ (k - 1)) - 1) / (p : ℤ) ^ k
  have hdvd : (p : ℤ) ^ k ∣ x ^ ((p - 1) * p ^ (k - 1)) - 1 := bachTheta_num_dvd hp hk hx
  have hmul : (p : ℤ) ^ k * q = x ^ ((p - 1) * p ^ (k - 1)) - 1 := Int.mul_ediv_cancel' hdvd
  have hdiv : bachTheta p k x + (p : ℤ) ^ (k - 1) * (q / (p : ℤ) ^ (k - 1)) = q :=
    Int.emod_add_mul_ediv q ((p : ℤ) ^ (k - 1))
  have hexp : k + (k - 1) = 2 * k - 1 := by omega
  rw [Int.modEq_iff_dvd]
  refine ⟨-(q / (p : ℤ) ^ (k - 1)), ?_⟩
  calc
    1 + (p : ℤ) ^ k * bachTheta p k x - x ^ ((p - 1) * p ^ (k - 1))
        = (p : ℤ) ^ k * (bachTheta p k x - q) := by linarith
    _ = (p : ℤ) ^ k * (-((p : ℤ) ^ (k - 1) * (q / (p : ℤ) ^ (k - 1)))) := by
      congr 1
      linarith
    _ = ((p : ℤ) ^ k * (p : ℤ) ^ (k - 1)) * (-(q / (p : ℤ) ^ (k - 1))) := by ring
    _ = (p : ℤ) ^ (2 * k - 1) * (-(q / (p : ℤ) ^ (k - 1))) := by rw [← pow_add, hexp]

/-- Characterization of `bachTheta` modulo `(p : ℤ) ^ (k - 1)` via congruence modulo
`(p : ℤ) ^ (2 * k - 1)`: for a prime `p`, `1 ≤ k`, and `¬ (p : ℤ) ∣ x`,
`bachTheta p k x ≡ t [ZMOD (p : ℤ) ^ (k - 1)]` if and only if
`x ^ ((p - 1) * p ^ (k - 1)) ≡ 1 + (p : ℤ) ^ k * t [ZMOD (p : ℤ) ^ (2 * k - 1)]`. -/
theorem bachTheta_modEq_iff {p k : ℕ} {x : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (hx : ¬ (p : ℤ) ∣ x) (t : ℤ) :
    bachTheta p k x ≡ t [ZMOD (p : ℤ) ^ (k - 1)] ↔
      x ^ ((p - 1) * p ^ (k - 1)) ≡ 1 + (p : ℤ) ^ k * t [ZMOD (p : ℤ) ^ (2 * k - 1)] := by
  have hbase := pow_totient_modEq_one_add_bachTheta hp hk hx
  have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hsplit : (p : ℤ) ^ (2 * k - 1) = (p : ℤ) ^ k * (p : ℤ) ^ (k - 1) := by
    rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
  constructor
  · intro hθ
    refine hbase.trans ?_
    rw [Int.modEq_iff_dvd, hsplit]
    obtain ⟨m, hm⟩ := hθ.dvd
    refine ⟨m, ?_⟩
    calc
      1 + (p : ℤ) ^ k * t - (1 + (p : ℤ) ^ k * bachTheta p k x)
          = (p : ℤ) ^ k * (t - bachTheta p k x) := by ring
      _ = (p : ℤ) ^ k * ((p : ℤ) ^ (k - 1) * m) := by rw [hm]
      _ = (p : ℤ) ^ k * (p : ℤ) ^ (k - 1) * m := by ring
  · intro ht
    have hcomb :
        1 + (p : ℤ) ^ k * bachTheta p k x ≡
          1 + (p : ℤ) ^ k * t [ZMOD (p : ℤ) ^ (2 * k - 1)] :=
      hbase.symm.trans ht
    rw [Int.modEq_iff_dvd]
    have hdvd : (p : ℤ) ^ k * (p : ℤ) ^ (k - 1) ∣ (p : ℤ) ^ k * (t - bachTheta p k x) := by
      rw [← hsplit]
      simpa only [add_sub_add_left_eq_sub, ← mul_sub] using hcomb.dvd
    exact (mul_dvd_mul_iff_left hpk_ne).mp hdvd

/-- Modulo-`p ^ (2 * k - 1)` computation formula for `bachTheta`: for a prime `p`, `1 ≤ k`,
and `¬ (p : ℤ) ∣ x`, reducing `x ^ ((p - 1) * p ^ (k - 1))` modulo `(p : ℤ) ^ (2 * k - 1)` before
subtracting `1` and dividing by `(p : ℤ) ^ k` yields `bachTheta p k x` directly. -/
theorem bachTheta_eq_mod_two_mul_sub_one {p k : ℕ} {x : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (hx : ¬ (p : ℤ) ∣ x) :
    bachTheta p k x =
      ((x ^ ((p - 1) * p ^ (k - 1)) % (p : ℤ) ^ (2 * k - 1)) - 1) / (p : ℤ) ^ k := by
  have hbase := pow_totient_modEq_one_add_bachTheta hp hk hx
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos hp_pos k
  have hpk_ge2 : (2 : ℤ) ≤ (p : ℤ) ^ k := by
    calc
      (2 : ℤ) ≤ (p : ℤ) ^ 1 := by
        rw [pow_one]
        exact_mod_cast hp.two_le
      _ ≤ (p : ℤ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hk
  have hθ_lo : 0 ≤ bachTheta p k x := bachTheta_nonneg hp k x
  have hθ_hi : bachTheta p k x ≤ (p : ℤ) ^ (k - 1) - 1 := by
    have hlt := bachTheta_lt hp k x
    omega
  have hsplit : (p : ℤ) ^ k * (p : ℤ) ^ (k - 1) = (p : ℤ) ^ (2 * k - 1) := by
    rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
  have hrhs_lo : 0 ≤ 1 + (p : ℤ) ^ k * bachTheta p k x := by positivity
  have hrhs_hi : 1 + (p : ℤ) ^ k * bachTheta p k x < (p : ℤ) ^ (2 * k - 1) := by
    have hmul_le :
        (p : ℤ) ^ k * bachTheta p k x ≤ (p : ℤ) ^ (2 * k - 1) - (p : ℤ) ^ k := by
      calc
        (p : ℤ) ^ k * bachTheta p k x ≤ (p : ℤ) ^ k * ((p : ℤ) ^ (k - 1) - 1) :=
          Int.mul_le_mul_of_nonneg_left hθ_hi hpk_pos.le
        _ = (p : ℤ) ^ k * (p : ℤ) ^ (k - 1) - (p : ℤ) ^ k := by ring
        _ = (p : ℤ) ^ (2 * k - 1) - (p : ℤ) ^ k := by rw [hsplit]
    omega
  have hrem :
      x ^ ((p - 1) * p ^ (k - 1)) % (p : ℤ) ^ (2 * k - 1) =
        1 + (p : ℤ) ^ k * bachTheta p k x := by
    rw [hbase, Int.emod_eq_of_lt hrhs_lo hrhs_hi]
  rw [hrem, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hpk_pos.ne']

/-- Expressing `bachTheta` via repeated-squaring modular exponentiation `modPow` modulo
`(p : ℤ) ^ (2 * k - 1)` when `p` is prime, `1 ≤ k`, and `¬ (p : ℤ) ∣ x`. -/
theorem bachTheta_eq_modPow {p k : ℕ} {x : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (hx : ¬ (p : ℤ) ∣ x) :
    bachTheta p k x =
      (modPow x ((p - 1) * p ^ (k - 1)) ((p : ℤ) ^ (2 * k - 1)) - 1) / (p : ℤ) ^ k := by
  have hm : (1 : ℤ) ≤ (p : ℤ) ^ (2 * k - 1) :=
    one_le_pow₀ (by exact_mod_cast hp.one_le)
  rw [modPow_eq_pow_emod x _ hm, bachTheta_eq_mod_two_mul_sub_one hp hk hx]

private lemma pow_prime_modEq_succ {p m : ℕ} {u v : ℤ}
    (hm : 1 ≤ m) (h : u ≡ v [ZMOD (p : ℤ) ^ m]) :
    u ^ p ≡ v ^ p [ZMOD (p : ℤ) ^ (m + 1)] := by
  have huv_p : u ≡ v [ZMOD (p : ℤ)] :=
    h.of_dvd (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) hm)
  have hsum_dvd : (p : ℤ) ∣ ∑ i ∈ Finset.range p, u ^ i * v ^ (p - 1 - i) := by
    have hdiff_dvd :
        (p : ℤ) ∣ ∑ i ∈ Finset.range p, (u ^ i * v ^ (p - 1 - i) - v ^ (p - 1)) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hi_lt : i < p := Finset.mem_range.mp hi
      have hterm : u ^ i * v ^ (p - 1 - i) ≡ v ^ (p - 1) [ZMOD (p : ℤ)] := by
        calc
          u ^ i * v ^ (p - 1 - i) ≡ v ^ i * v ^ (p - 1 - i) [ZMOD (p : ℤ)] :=
            (huv_p.pow i).mul_right _
          _ = v ^ (i + (p - 1 - i)) := by rw [← pow_add]
          _ = v ^ (p - 1) := by rw [show i + (p - 1 - i) = p - 1 by omega]
      exact hterm.symm.dvd
    have hconst_dvd : (p : ℤ) ∣ ∑ _i ∈ Finset.range p, v ^ (p - 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact dvd_mul_right (p : ℤ) _
    have hsplit_sum :
        (∑ i ∈ Finset.range p, u ^ i * v ^ (p - 1 - i)) =
          (∑ i ∈ Finset.range p, (u ^ i * v ^ (p - 1 - i) - v ^ (p - 1))) +
            ∑ _i ∈ Finset.range p, v ^ (p - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsplit_sum]
    exact dvd_add hdiff_dvd hconst_dvd
  rw [Int.modEq_iff_dvd, pow_succ]
  have hgeom : (∑ i ∈ Finset.range p, u ^ i * v ^ (p - 1 - i)) * (u - v) = u ^ p - v ^ p :=
    geom_sum₂_mul u v p
  have hgeom' : v ^ p - u ^ p = (v - u) * ∑ i ∈ Finset.range p, u ^ i * v ^ (p - 1 - i) := by
    linarith
  rw [hgeom']
  exact mul_dvd_mul h.dvd hsum_dvd

private lemma pow_prime_pow_modEq_add {p m : ℕ} {u v : ℤ}
    (hm : 1 ≤ m) (h : u ≡ v [ZMOD (p : ℤ) ^ m]) (j : ℕ) :
    u ^ (p ^ j) ≡ v ^ (p ^ j) [ZMOD (p : ℤ) ^ (m + j)] := by
  induction j with
  | zero =>
    simpa only [pow_zero, pow_one, add_zero] using h
  | succ j ih =>
    rw [pow_succ, pow_mul, pow_mul, show m + (j + 1) = (m + j) + 1 by omega]
    exact pow_prime_modEq_succ (by omega) ih

/-- Congruence invariance of `bachTheta` modulo `(p : ℤ) ^ k`: if `p` is prime, `1 ≤ k`,
`¬ (p : ℤ) ∣ x`, and `x ≡ w [ZMOD (p : ℤ) ^ k]`, then `bachTheta p k x = bachTheta p k w`. -/
theorem bachTheta_eq_of_modEq {p k : ℕ} {x w : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (hx : ¬ (p : ℤ) ∣ x) (hxw : x ≡ w [ZMOD (p : ℤ) ^ k]) :
    bachTheta p k x = bachTheta p k w := by
  have hw : ¬ (p : ℤ) ∣ w := by
    intro hpw
    have hmod_p : x ≡ w [ZMOD (p : ℤ)] :=
      hxw.of_dvd (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) hk)
    have hpx : (p : ℤ) ∣ x := by
      simpa only [sub_add_cancel] using dvd_add hmod_p.symm.dvd hpw
    exact hx hpx
  have hpow_lift :
      x ^ ((p - 1) * p ^ (k - 1)) ≡
        w ^ ((p - 1) * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (2 * k - 1)] := by
    have hstep := pow_prime_pow_modEq_add hk (hxw.pow (p - 1)) (k - 1)
    simpa only [← pow_mul, show k + (k - 1) = 2 * k - 1 by omega] using hstep
  rw [bachTheta_eq_mod_two_mul_sub_one hp hk hx, bachTheta_eq_mod_two_mul_sub_one hp hk hw,
    hpow_lift]

/-- Multiplicative-to-additive homomorphism property of `bachTheta`: for a prime `p`, `1 ≤ k`,
and integers `x, w` not divisible by `p`,
`bachTheta p k (x * w) ≡ bachTheta p k x + bachTheta p k w [ZMOD (p : ℤ) ^ (k - 1)]`. -/
theorem bachTheta_mul_modEq {p k : ℕ} {x w : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (hx : ¬ (p : ℤ) ∣ x) (hw : ¬ (p : ℤ) ∣ w) :
    bachTheta p k (x * w) ≡ bachTheta p k x + bachTheta p k w [ZMOD (p : ℤ) ^ (k - 1)] := by
  have hxw : ¬ (p : ℤ) ∣ x * w := by
    intro hdvd
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with hdx | hdw
    · exact hx hdx
    · exact hw hdw
  rw [bachTheta_modEq_iff hp hk hxw, mul_pow]
  have hx_mod := pow_totient_modEq_one_add_bachTheta hp hk hx
  have hw_mod := pow_totient_modEq_one_add_bachTheta hp hk hw
  refine (hx_mod.mul hw_mod).trans ?_
  rw [Int.modEq_iff_dvd]
  have h2k_dvd : (p : ℤ) ^ (2 * k - 1) ∣ (p : ℤ) ^ (2 * k) := pow_dvd_pow (p : ℤ) (by omega)
  obtain ⟨c, hc⟩ := h2k_dvd
  refine ⟨-(c * (bachTheta p k x * bachTheta p k w)), ?_⟩
  calc
    1 + (p : ℤ) ^ k * (bachTheta p k x + bachTheta p k w) -
        (1 + (p : ℤ) ^ k * bachTheta p k x) * (1 + (p : ℤ) ^ k * bachTheta p k w)
        = -(((p : ℤ) ^ k * (p : ℤ) ^ k) * (bachTheta p k x * bachTheta p k w)) := by ring
    _ = -((p : ℤ) ^ (2 * k) * (bachTheta p k x * bachTheta p k w)) := by
      rw [← pow_add, two_mul]
    _ = (p : ℤ) ^ (2 * k - 1) * (-(c * (bachTheta p k x * bachTheta p k w))) := by
      rw [hc]
      ring

private lemma prime_not_dvd_pow {p : ℕ} {a : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) : ¬ (p : ℤ) ∣ a ^ n :=
  fun hd ↦ ha ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd)

/-- Power-to-linear homomorphism property of `bachTheta`: for a prime `p`, `1 ≤ k`, integer
`a` not divisible by `p`, and exponent `n : ℕ`,
`bachTheta p k (a ^ n) ≡ (n : ℤ) * bachTheta p k a [ZMOD (p : ℤ) ^ (k - 1)]`. -/
theorem bachTheta_pow_modEq {p k : ℕ} {a : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) :
    bachTheta p k (a ^ n) ≡ (n : ℤ) * bachTheta p k a [ZMOD (p : ℤ) ^ (k - 1)] := by
  induction n with
  | zero =>
    simp only [pow_zero, bachTheta_one, Nat.cast_zero, zero_mul, Int.ModEq.refl]
  | succ n ih =>
    have han : ¬ (p : ℤ) ∣ a ^ n := prime_not_dvd_pow hp ha n
    rw [pow_succ]
    refine (bachTheta_mul_modEq hp hk han ha).trans ?_
    calc
      bachTheta p k (a ^ n) + bachTheta p k a
          ≡ (n : ℤ) * bachTheta p k a + bachTheta p k a [ZMOD (p : ℤ) ^ (k - 1)] := ih.add_right _
      _ = ((n + 1 : ℕ) : ℤ) * bachTheta p k a := by
        push_cast
        ring

/-- Kernel theorem for `bachTheta`: for an odd prime `p`, exponent `1 ≤ k`, and integer `w`
not divisible by `p`, if `w ≡ 1 [ZMOD (p : ℤ)]` and `bachTheta p k w = 0`, then
`w ≡ 1 [ZMOD (p : ℤ) ^ k]`. -/
theorem modEq_one_of_bachTheta_eq_zero {p k : ℕ} {w : ℤ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 1 ≤ k) (hw : ¬ (p : ℤ) ∣ w)
    (hw1 : w ≡ 1 [ZMOD (p : ℤ)]) (hθ : bachTheta p k w = 0) :
    w ≡ 1 [ZMOD (p : ℤ) ^ k] := by
  set u : ℤ := w ^ (p - 1)
  have hu_pow : u ^ (p ^ (k - 1)) ≡ 1 [ZMOD (p : ℤ) ^ (2 * k - 1)] := by
    have htot := pow_totient_modEq_one_add_bachTheta hp hk hw
    rw [hθ, mul_zero, add_zero, pow_mul] at htot
    exact htot
  have hu_mod_pk : u ≡ 1 [ZMOD (p : ℤ) ^ k] := by
    by_contra hnot
    have hndvd_k : ¬ (p : ℤ) ^ k ∣ u - 1 := fun hd ↦ hnot (Int.modEq_iff_dvd.mpr (by
      obtain ⟨m, hm⟩ := hd
      exact ⟨-m, by linarith⟩))
    have hlt_k : emultiplicity (p : ℤ) (u - 1) < (k : ℕ∞) := by
      rw [pow_dvd_iff_le_emultiplicity] at hndvd_k
      exact lt_of_not_ge hndvd_k
    have hp_dvd_u : (p : ℤ) ^ 1 ∣ u - 1 := by
      rw [pow_one]
      exact (pow_prime_sub_one_modEq_one hp hw).symm.dvd
    have h1_le : ((1 : ℕ) : ℕ∞) ≤ emultiplicity (p : ℤ) (u - 1) :=
      pow_dvd_iff_le_emultiplicity.mp hp_dvd_u
    generalize hval : emultiplicity (p : ℤ) (u - 1) = e at hlt_k h1_le
    cases e with
    | top =>
      exact absurd hlt_k (not_lt_of_ge le_top)
    | coe r =>
      have hrk : r < k := Nat.cast_lt.mp hlt_k
      have hr1 : 1 ≤ r := Nat.cast_le.mp h1_le
      have hrv : (r : ℕ∞) ≤ emultiplicity (p : ℤ) (u - 1) := by rw [hval]
      obtain ⟨-, hr_succ_ndvd⟩ := emultiplicity_eq_coe.mp hval
      have hbinom := pow_prime_pow_modEq_one_add_div hp hp_odd u hr1 hrv (k - 1)
      have hexp_le : r + (k - 1) + 1 ≤ 2 * k - 1 := by omega
      have hu_small : u ^ (p ^ (k - 1)) ≡ 1 [ZMOD (p : ℤ) ^ (r + (k - 1) + 1)] :=
        hu_pow.of_dvd (pow_dvd_pow (p : ℤ) hexp_le)
      have hq_zero :
          1 + ((u - 1) / (p : ℤ) ^ r) * (p : ℤ) ^ (r + (k - 1)) ≡
            1 [ZMOD (p : ℤ) ^ (r + (k - 1) + 1)] :=
        hbinom.symm.trans hu_small
      have hdvd_prod :
          (p : ℤ) ^ (r + (k - 1) + 1) ∣ ((u - 1) / (p : ℤ) ^ r) * (p : ℤ) ^ (r + (k - 1)) := by
        simpa only [add_sub_cancel_left] using hq_zero.symm.dvd
      have hp_dvd_q : (p : ℤ) ∣ (u - 1) / (p : ℤ) ^ r := by
        rw [pow_succ, mul_comm ((u - 1) / (p : ℤ) ^ r)] at hdvd_prod
        exact Int.dvd_of_mul_dvd_mul_left
          (pow_ne_zero (r + (k - 1)) (Int.natCast_ne_zero.mpr hp.ne_zero)) hdvd_prod
      apply hr_succ_ndvd
      rw [pow_succ]
      have hmul_q : (p : ℤ) ^ r * ((u - 1) / (p : ℤ) ^ r) = u - 1 :=
        Int.mul_ediv_cancel' (pow_dvd_iff_le_emultiplicity.mpr hrv)
      rw [← hmul_q]
      exact mul_dvd_mul_left ((p : ℤ) ^ r) hp_dvd_q
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hp_not_dvd_sub : ¬ p ∣ p - 1 := by
    intro hd
    exact absurd (Nat.le_of_dvd hp_sub_pos hd) (by omega)
  have hord_eq : orderOf (w : ZMod (p ^ k)) = orderOf (w : ZMod p) :=
    orderOf_intCast_prime_pow_eq_of_pow_modEq_one hp hk hw hp_sub_pos hp_not_dvd_sub hu_mod_pk
  have hord_p_one : orderOf (w : ZMod p) ∣ 1 :=
    (orderOf_intCast_dvd_iff_modEq w).mpr (by simpa only [pow_one] using hw1)
  have hord_pk_one : orderOf (w : ZMod (p ^ k)) ∣ 1 := hord_eq ▸ hord_p_one
  have hw_mod_pk := (orderOf_intCast_dvd_iff_modEq w).mp hord_pk_one
  simpa only [pow_one, Nat.cast_pow] using hw_mod_pk

/-! ### Discrepancy witness for printed modulus and repaired Bach CRT lifting -/

/-- Concrete counterexample demonstrating that for `p = 3`, `k = 2`, primitive root `a = 2` modulo
`9`, target `b = 5`, base solution `z = 1` (`2 ^ 1 ≡ 5 [ZMOD 3]`), and the unique linear solution
`y = 2` in `{0, 1, 2}` to `bachTheta 3 2 2 * y ≡ bachTheta 3 2 5 [ZMOD 3]`, reducing
`((z - y) * p ^ (k - 1) + y)` modulo `p ^ ((p - 1) * p ^ (k - 1)) = 729` produces `728`, which
fails `a ^ 728 ≡ b [ZMOD p ^ k]`. -/
theorem bach_printed_modulus_counterexample :
    Nat.Prime 3 ∧
      Odd 3 ∧
      (1 : ℕ) ≤ 2 ∧
      ¬ (3 : ℤ) ∣ 2 ∧
      orderOf (2 : ZMod (3 ^ 2)) = 6 ∧
      (1 : ℕ) < 3 - 1 ∧
      (2 : ℤ) ^ (1 : ℕ) ≡ 5 [ZMOD (3 : ℤ)] ∧
      (∀ y : ℤ, 0 ≤ y → y < (3 : ℤ) ^ (2 - 1) →
        (bachTheta 3 2 2 * y ≡ bachTheta 3 2 5 [ZMOD (3 : ℤ) ^ (2 - 1)] ↔ y = 2)) ∧
      let xPrinted : ℤ :=
        (((1 : ℤ) - 2) * (3 : ℤ) ^ (2 - 1) + 2) % (3 : ℤ) ^ ((3 - 1) * 3 ^ (2 - 1))
      xPrinted = 728 ∧ ¬ ((2 : ℤ) ^ xPrinted.toNat ≡ 5 [ZMOD (3 : ℤ) ^ 2]) := by
  have hord : orderOf (2 : ZMod (3 ^ 2)) = 6 := by
    have hcast : (2 : ZMod (3 ^ 2)) = ((2 : ℤ) : ZMod 9) := rfl
    rw [hcast]
    have hdiv2 : ¬ orderOf ((2 : ℤ) : ZMod 9) ∣ 2 := by
      rw [orderOf_intCast_dvd_iff_modEq]
      norm_num [Int.ModEq]
    have hdiv3 : ¬ orderOf ((2 : ℤ) : ZMod 9) ∣ 3 := by
      rw [orderOf_intCast_dvd_iff_modEq]
      norm_num [Int.ModEq]
    have hdvd6 : orderOf ((2 : ℤ) : ZMod 9) ∣ 6 := by
      rw [orderOf_intCast_dvd_iff_modEq]
      norm_num [Int.ModEq]
    have hpos : 0 < orderOf ((2 : ℤ) : ZMod 9) :=
      orderOf_intCast_pos (m := 9) (x := 2) (by decide) (by decide)
    generalize orderOf ((2 : ℤ) : ZMod 9) = d at hdiv2 hdiv3 hdvd6 hpos ⊢
    have hle6 : d ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    obtain rfl | rfl | rfl | rfl | rfl | rfl :
        d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    · exact absurd (one_dvd 2) hdiv2
    · exact absurd dvd_rfl hdiv2
    · exact absurd dvd_rfl hdiv3
    · exact absurd hdvd6 (by decide)
    · exact absurd hdvd6 (by decide)
    · rfl
  have hθ2 : bachTheta 3 2 2 = 1 := by
    rw [bachTheta_def]
    norm_num
  have hθ5 : bachTheta 3 2 5 = 2 := by
    rw [bachTheta_def]
    norm_num
  refine ⟨Nat.prime_three, ⟨1, by ring⟩, by decide, by norm_num, hord, by decide,
    by norm_num [Int.ModEq], ?_, ?_⟩
  · intro y hy0 hy3
    rw [hθ2, hθ5, one_mul]
    have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 := by
      norm_num at hy3
      omega
    rcases hy_cases with rfl | rfl | rfl <;> norm_num [Int.ModEq]
  · dsimp only
    have hx_eq :
        (((1 : ℤ) - 2) * (3 : ℤ) ^ (2 - 1) + 2) % (3 : ℤ) ^ ((3 - 1) * 3 ^ (2 - 1)) = 728 := by
      norm_num
    have h728 : (728 : ℤ).toNat = 728 := rfl
    rw [hx_eq, h728]
    refine ⟨rfl, ?_⟩
    intro hmod9
    have hmod3 : (2 : ℤ) ^ (728 : ℕ) ≡ 5 [ZMOD (3 : ℤ)] :=
      hmod9.of_dvd ⟨3, by ring⟩
    have h2_728 : (2 : ℤ) ^ (728 : ℕ) ≡ 1 [ZMOD (3 : ℤ)] := by
      have h4 : (2 : ℤ) ^ 2 ≡ 1 [ZMOD (3 : ℤ)] := by norm_num [Int.ModEq]
      simpa only [← pow_mul, one_pow] using h4.pow 364
    have h15 : (1 : ℤ) ≡ 5 [ZMOD (3 : ℤ)] := h2_728.symm.trans hmod3
    exact absurd h15 (by norm_num [Int.ModEq])

/-- Repaired Chinese Remainder Theorem reconstruction for Bach's discrete-logarithm lift: given a
residue `z` modulo `p - 1` and a residue `y` modulo `p ^ (k - 1)`, returns the unique natural
number in `{0, ..., (p - 1) * p ^ (k - 1) - 1}` congruent to `z` modulo `p - 1` and to `y` modulo
`p ^ (k - 1)`. -/
def bachReconstruct (p k : ℕ) (z y : ℤ) : ℕ :=
  (((z - y) * (p : ℤ) ^ (k - 1) + y) % (((p - 1) * p ^ (k - 1) : ℕ) : ℤ)).toNat

/-- Unfolding equation for `bachReconstruct`. -/
theorem bachReconstruct_def (p k : ℕ) (z y : ℤ) :
    bachReconstruct p k z y =
      (((z - y) * (p : ℤ) ^ (k - 1) + y) % (((p - 1) * p ^ (k - 1) : ℕ) : ℤ)).toNat :=
  rfl

private lemma bachReconstruct_coe_eq {p : ℕ} (hp : p.Prime) (k : ℕ) (z y : ℤ) :
    (bachReconstruct p k z y : ℤ) =
      ((z - y) * (p : ℤ) ^ (k - 1) + y) % (((p - 1) * p ^ (k - 1) : ℕ) : ℤ) := by
  have hm_pos : 0 < (p - 1) * p ^ (k - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.pow_pos hp.pos)
  rw [bachReconstruct_def, Int.toNat_of_nonneg]
  exact Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hm_pos.ne')

/-- For any prime `p`, `bachReconstruct p k z y` is strictly less than
`(p - 1) * p ^ (k - 1)`. -/
theorem bachReconstruct_lt {p : ℕ} (hp : p.Prime) (k : ℕ) (z y : ℤ) :
    bachReconstruct p k z y < (p - 1) * p ^ (k - 1) := by
  have hm_pos : 0 < (p - 1) * p ^ (k - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.pow_pos hp.pos)
  rw [← Nat.cast_lt (α := ℤ), bachReconstruct_coe_eq hp]
  exact Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hm_pos)

/-- For any prime `p`, `(bachReconstruct p k z y : ℤ)` is congruent to `z` modulo
`((p - 1 : ℕ) : ℤ)`. -/
theorem bachReconstruct_modEq_sub_one {p : ℕ} (hp : p.Prime) (k : ℕ) (z y : ℤ) :
    (bachReconstruct p k z y : ℤ) ≡ z [ZMOD ((p - 1 : ℕ) : ℤ)] := by
  rw [bachReconstruct_coe_eq hp]
  have hdvd_mod : ((p - 1 : ℕ) : ℤ) ∣ (((p - 1) * p ^ (k - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact dvd_mul_right _ _
  have hrem :
      ((z - y) * (p : ℤ) ^ (k - 1) + y) % (((p - 1) * p ^ (k - 1) : ℕ) : ℤ) ≡
        (z - y) * (p : ℤ) ^ (k - 1) + y [ZMOD ((p - 1 : ℕ) : ℤ)] :=
    (Int.mod_modEq _ _).of_dvd hdvd_mod
  have hp_one : (p : ℤ) ≡ 1 [ZMOD ((p - 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd, Nat.cast_sub hp.one_le, Nat.cast_one]
    exact ⟨-1, by ring⟩
  refine hrem.trans ?_
  calc
    (z - y) * (p : ℤ) ^ (k - 1) + y
        ≡ (z - y) * 1 ^ (k - 1) + y [ZMOD ((p - 1 : ℕ) : ℤ)] :=
      ((hp_one.pow (k - 1)).mul_left (z - y)).add_right y
    _ = z := by ring

/-- For any prime `p`, `(bachReconstruct p k z y : ℤ)` is congruent to `y` modulo
`(p : ℤ) ^ (k - 1)`. -/
theorem bachReconstruct_modEq_pow {p : ℕ} (hp : p.Prime) (k : ℕ) (z y : ℤ) :
    (bachReconstruct p k z y : ℤ) ≡ y [ZMOD (p : ℤ) ^ (k - 1)] := by
  rw [bachReconstruct_coe_eq hp]
  have hdvd_mod : (p : ℤ) ^ (k - 1) ∣ (((p - 1) * p ^ (k - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact dvd_mul_left _ _
  have hrem :
      ((z - y) * (p : ℤ) ^ (k - 1) + y) % (((p - 1) * p ^ (k - 1) : ℕ) : ℤ) ≡
        (z - y) * (p : ℤ) ^ (k - 1) + y [ZMOD (p : ℤ) ^ (k - 1)] :=
    (Int.mod_modEq _ _).of_dvd hdvd_mod
  refine hrem.trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-(z - y), by ring⟩

/-- Soundness of Bach's repaired CRT reconstruction: for an odd prime `p`, `1 ≤ k`, `¬ (p : ℤ) ∣ a`,
base discrete logarithm `a ^ z ≡ b [ZMOD (p : ℤ)]`, and integer `y` satisfying
`bachTheta p k a * y ≡ bachTheta p k b [ZMOD (p : ℤ) ^ (k - 1)]`, raising `a` to
`bachReconstruct p k (z : ℤ) y` yields `b` modulo `(p : ℤ) ^ k`. -/
theorem bachReconstruct_pow_modEq {p k : ℕ} {a b : ℤ} {z : ℕ} {y : ℤ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a)
    (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (hy : bachTheta p k a * y ≡ bachTheta p k b [ZMOD (p : ℤ) ^ (k - 1)]) :
    a ^ bachReconstruct p k (z : ℤ) y ≡ b [ZMOD (p : ℤ) ^ k] := by
  set x : ℕ := bachReconstruct p k (z : ℤ) y
  have hb : ¬ (p : ℤ) ∣ b := by
    intro hpb
    have haz : ¬ (p : ℤ) ∣ a ^ z := prime_not_dvd_pow hp ha z
    have hpaz : (p : ℤ) ∣ a ^ z := by
      simpa only [sub_add_cancel] using dvd_add hz.symm.dvd hpb
    exact haz hpaz
  have hcop_ax : IsCoprime (a ^ x) ((p : ℤ) ^ k) :=
    ((((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).pow_left).symm).pow_left
  obtain ⟨c, d, hcd⟩ := hcop_ax
  have hc_inv : c * a ^ x ≡ 1 [ZMOD (p : ℤ) ^ k] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨d, by linarith⟩
  have hc_not_dvd : ¬ (p : ℤ) ∣ c := by
    intro hpc
    have hc_mod_p : c * a ^ x ≡ 1 [ZMOD (p : ℤ)] :=
      hc_inv.of_dvd (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) hk)
    have hp1 : (p : ℤ) ∣ 1 := by
      simpa only [sub_add_cancel] using dvd_add hc_mod_p.dvd (dvd_mul_of_dvd_left hpc (a ^ x))
    exact absurd (Int.le_of_dvd zero_lt_one hp1) (by exact_mod_cast not_le_of_gt hp.one_lt)
  set w : ℤ := c * b
  have hw_not_dvd : ¬ (p : ℤ) ∣ w := by
    intro hpw
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpw with hpc | hpb
    · exact hc_not_dvd hpc
    · exact hb hpb
  have hx_mod_sub : x ≡ z [MOD p - 1] :=
    Int.natCast_modEq_iff.mp (bachReconstruct_modEq_sub_one hp k (z : ℤ) y)
  have hx_mod_ord : x ≡ z [MOD orderOf (a : ZMod p)] :=
    hx_mod_sub.of_dvd (orderOf_intCast_prime_dvd_sub_one hp ha)
  have hcop_ap : IsCoprime a (p : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).symm
  have hax_az : a ^ x ≡ a ^ z [ZMOD (p : ℤ)] :=
    (pow_modEq_pow_iff_modEq_orderOf hp.one_le hcop_ap x z).mpr hx_mod_ord
  have hw1 : w ≡ 1 [ZMOD (p : ℤ)] := by
    have hc_mod_p : c * a ^ x ≡ 1 [ZMOD (p : ℤ)] :=
      hc_inv.of_dvd (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) hk)
    exact ((hax_az.trans hz).symm.mul_left c).trans hc_mod_p
  have hax_not_dvd : ¬ (p : ℤ) ∣ a ^ x := prime_not_dvd_pow hp ha x
  have haxw_mod_b : a ^ x * w ≡ b [ZMOD (p : ℤ) ^ k] := by
    calc
      a ^ x * w = (c * a ^ x) * b := by ring
      _ ≡ 1 * b [ZMOD (p : ℤ) ^ k] := hc_inv.mul_right b
      _ = b := one_mul b
  have hθ_eq_b : bachTheta p k (a ^ x * w) = bachTheta p k b :=
    bachTheta_eq_of_modEq hp hk
      (fun hd ↦ by
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h1 | h2
        · exact hax_not_dvd h1
        · exact hw_not_dvd h2)
      haxw_mod_b
  have hx_mod_pow : (x : ℤ) ≡ y [ZMOD (p : ℤ) ^ (k - 1)] :=
    bachReconstruct_modEq_pow hp k (z : ℤ) y
  have hθ_sum :
      bachTheta p k b ≡ bachTheta p k b + bachTheta p k w [ZMOD (p : ℤ) ^ (k - 1)] := by
    calc
      bachTheta p k b = bachTheta p k (a ^ x * w) := hθ_eq_b.symm
      _ ≡ bachTheta p k (a ^ x) + bachTheta p k w [ZMOD (p : ℤ) ^ (k - 1)] :=
        bachTheta_mul_modEq hp hk hax_not_dvd hw_not_dvd
      _ ≡ (x : ℤ) * bachTheta p k a + bachTheta p k w [ZMOD (p : ℤ) ^ (k - 1)] :=
        (bachTheta_pow_modEq hp hk ha x).add_right _
      _ ≡ y * bachTheta p k a + bachTheta p k w [ZMOD (p : ℤ) ^ (k - 1)] :=
        (hx_mod_pow.mul_right _).add_right _
      _ = bachTheta p k a * y + bachTheta p k w := by ring
      _ ≡ bachTheta p k b + bachTheta p k w [ZMOD (p : ℤ) ^ (k - 1)] := hy.add_right _
  have hθw_mod : bachTheta p k w ≡ 0 [ZMOD (p : ℤ) ^ (k - 1)] := by
    rw [Int.modEq_iff_dvd]
    simpa only [add_sub_cancel_left, zero_sub, dvd_neg] using hθ_sum.dvd
  have hθw_zero : bachTheta p k w = 0 := by
    have heq := Int.emod_eq_of_lt (bachTheta_nonneg hp k w) (bachTheta_lt hp k w)
    rw [← heq, hθw_mod, Int.zero_emod]
  have hw_mod_pk : w ≡ 1 [ZMOD (p : ℤ) ^ k] :=
    modEq_one_of_bachTheta_eq_zero hp hp_odd hk hw_not_dvd hw1 hθw_zero
  calc
    a ^ x = a ^ x * 1 := (mul_one _).symm
    _ ≡ a ^ x * w [ZMOD (p : ℤ) ^ k] := hw_mod_pk.symm.mul_left (a ^ x)
    _ ≡ b [ZMOD (p : ℤ) ^ k] := haxw_mod_b

/-- Combined range and congruence soundness for Bach's repaired CRT reconstruction: under the
assumptions of `bachReconstruct_pow_modEq`, `bachReconstruct p k (z : ℤ) y` lies strictly
below `(p - 1) * p ^ (k - 1)` and satisfies `a ^ bachReconstruct p k (z : ℤ) y ≡ b [ZMOD p ^ k]`. -/
theorem bach_repaired_lift_modEq {p k : ℕ} {a b : ℤ} {z : ℕ} {y : ℤ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a)
    (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (hy : bachTheta p k a * y ≡ bachTheta p k b [ZMOD (p : ℤ) ^ (k - 1)]) :
    bachReconstruct p k (z : ℤ) y < (p - 1) * p ^ (k - 1) ∧
      a ^ bachReconstruct p k (z : ℤ) y ≡ b [ZMOD (p : ℤ) ^ k] :=
  ⟨bachReconstruct_lt hp k (z : ℤ) y, bachReconstruct_pow_modEq hp hp_odd hk ha hz hy⟩

/-- Necessity of Bach's linear equation: for any prime `p`, `1 ≤ k`, `¬ (p : ℤ) ∣ a`, and solution
`a ^ x ≡ b [ZMOD (p : ℤ) ^ k]`, `y = (x : ℤ)` satisfies
`bachTheta p k a * y ≡ bachTheta p k b [ZMOD (p : ℤ) ^ (k - 1)]`. -/
theorem bachTheta_mul_modEq_of_pow_modEq {p k x : ℕ} {a b : ℤ}
    (hp : p.Prime) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a)
    (hx : a ^ x ≡ b [ZMOD (p : ℤ) ^ k]) :
    bachTheta p k a * (x : ℤ) ≡ bachTheta p k b [ZMOD (p : ℤ) ^ (k - 1)] := by
  have hax : ¬ (p : ℤ) ∣ a ^ x := prime_not_dvd_pow hp ha x
  have hθ_eq : bachTheta p k (a ^ x) = bachTheta p k b :=
    bachTheta_eq_of_modEq hp hk hax hx
  calc
    bachTheta p k a * (x : ℤ) = (x : ℤ) * bachTheta p k a := mul_comm _ _
    _ ≡ bachTheta p k (a ^ x) [ZMOD (p : ℤ) ^ (k - 1)] := (bachTheta_pow_modEq hp hk ha x).symm
    _ = bachTheta p k b := hθ_eq

/-- Necessary and sufficient condition for prime-power discrete-logarithm solvability via Bach's
homomorphism: for an odd prime `p`, `1 ≤ k`, `¬ (p : ℤ) ∣ a`, and `a ^ z ≡ b [ZMOD (p : ℤ)]`,
there exists `x : ℕ` with `a ^ x ≡ b [ZMOD (p : ℤ) ^ k]` if and only if the linear congruence
`bachTheta p k a * y ≡ bachTheta p k b [ZMOD (p : ℤ) ^ (k - 1)]` has an integer solution `y`. -/
theorem exists_bachTheta_mul_modEq_iff {p k : ℕ} {a b : ℤ} {z : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a)
    (hz : a ^ z ≡ b [ZMOD (p : ℤ)]) :
    (∃ x : ℕ, a ^ x ≡ b [ZMOD (p : ℤ) ^ k]) ↔
      ∃ y : ℤ, bachTheta p k a * y ≡ bachTheta p k b [ZMOD (p : ℤ) ^ (k - 1)] := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x : ℤ), bachTheta_mul_modEq_of_pow_modEq hp hk ha hx⟩
  · rintro ⟨y, hy⟩
    exact ⟨bachReconstruct p k (z : ℤ) y, bachReconstruct_pow_modEq hp hp_odd hk ha hz hy⟩

/-- Canonical-range solvability equivalence for Bach's lifting method: under the hypotheses of
`exists_bachTheta_mul_modEq_iff`, a discrete logarithm `x < (p - 1) * p ^ (k - 1)` modulo
`p ^ k` exists if and only if a residue `y ∈ [0, p ^ (k - 1))` solves
`bachTheta p k a * y ≡ bachTheta p k b [ZMOD (p : ℤ) ^ (k - 1)]`. -/
theorem bach_solvable_iff {p k : ℕ} {a b : ℤ} {z : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 1 ≤ k) (ha : ¬ (p : ℤ) ∣ a)
    (hz : a ^ z ≡ b [ZMOD (p : ℤ)]) :
    (∃ x < (p - 1) * p ^ (k - 1), a ^ x ≡ b [ZMOD (p : ℤ) ^ k]) ↔
      ∃ y ∈ Set.Ico (0 : ℤ) ((p : ℤ) ^ (k - 1)),
        bachTheta p k a * y ≡ bachTheta p k b [ZMOD (p : ℤ) ^ (k - 1)] := by
  constructor
  · rintro ⟨x, -, hx⟩
    have hm_pos : (0 : ℤ) < (p : ℤ) ^ (k - 1) := pow_pos (Int.natCast_pos.mpr hp.pos) (k - 1)
    refine ⟨(x : ℤ) % (p : ℤ) ^ (k - 1),
      ⟨Int.emod_nonneg _ hm_pos.ne', Int.emod_lt_of_pos _ hm_pos⟩, ?_⟩
    exact ((Int.mod_modEq (x : ℤ) _).mul_left _).trans
      (bachTheta_mul_modEq_of_pow_modEq hp hk ha hx)
  · rintro ⟨y, -, hy⟩
    exact ⟨bachReconstruct p k (z : ℤ) y, bach_repaired_lift_modEq hp hp_odd hk ha hz hy⟩

/-! ### Complexity identities and factor-of-8 comparison -/

/-- Worst-case modular-multiplication loop bound for the optimized lifting loop: combining at most
`k / 3` dual exponentiations of cost `3 * Nat.clog 2 p`, `k / 6` quadratic binomial steps of cost
`2`, `k / 2` linear binomial steps of cost `1`, and `k` accumulator multiplications uses at most
`k * (Nat.clog 2 p + 2)` modular multiplications. -/
theorem opt_loop_mul_bound (p k : ℕ) :
    k + 3 * Nat.clog 2 p * (k / 3) + k / 2 + 2 * (k / 6) ≤ k * (Nat.clog 2 p + 2) := by
  have hdiv3 : 3 * (k / 3) ≤ k := Nat.mul_div_le k 3
  have hmul : 3 * Nat.clog 2 p * (k / 3) ≤ k * Nat.clog 2 p := by
    calc
      3 * Nat.clog 2 p * (k / 3) = Nat.clog 2 p * (3 * (k / 3)) := by ring
      _ ≤ Nat.clog 2 p * k := Nat.mul_le_mul_left _ hdiv3
      _ = k * Nat.clog 2 p := mul_comm _ _
  have hbin : k / 2 + 2 * (k / 6) ≤ k := by omega
  calc
    k + 3 * Nat.clog 2 p * (k / 3) + k / 2 + 2 * (k / 6)
        ≤ k + k * Nat.clog 2 p + k := by omega
    _ = k * (Nat.clog 2 p + 2) := by ring

/-- Asymptotic big-$O$ bound showing that the `4 * Nat.clog 2 p` preliminary modular-multiplication
overhead is `O(Real.log p)` as `p → ∞`. -/
theorem four_mul_clog_isBigO_log :
    (fun p : ℕ ↦ (4 * Nat.clog 2 p : ℝ)) =O[Filter.atTop] (fun p : ℕ ↦ Real.log (p : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (8 / Real.log 2) ?_
  rw [Filter.eventually_atTop]
  refine ⟨2, fun p hp2 ↦ ?_⟩
  have hp_ne : p ≠ 0 := by omega
  have hlog_pos : 1 ≤ Nat.log 2 p := by
    have hlog2 : Nat.log 2 2 ≤ Nat.log 2 p := Nat.log_mono_right hp2
    have h2 : Nat.log 2 2 = 1 := by decide
    omega
  have hclog_le : Nat.clog 2 p ≤ 2 * Nat.log 2 p := by
    have hlt_pow : p ≤ 2 ^ (Nat.log 2 p + 1) :=
      (Nat.lt_pow_succ_log_self Nat.one_lt_two p).le
    have hle_succ : Nat.clog 2 p ≤ Nat.log 2 p + 1 :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hlt_pow
    omega
  have hpow_le : (2 : ℝ) ^ Nat.log 2 p ≤ (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hp_ne
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 p := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_p_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hp2)
  have hnatlog_le : (Nat.log 2 p : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log h2_pos hpow_le
  have hclog_real : (Nat.clog 2 p : ℝ) ≤ 2 * (Real.log (p : ℝ) / Real.log 2) := by
    have hcast : (Nat.clog 2 p : ℝ) ≤ 2 * (Nat.log 2 p : ℝ) := by exact_mod_cast hclog_le
    have hdiv : (Nat.log 2 p : ℝ) ≤ Real.log (p : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hnatlog_le
    linarith
  have hnonneg : (0 : ℝ) ≤ 4 * (Nat.clog 2 p : ℝ) := by positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hlog_p_pos.le]
  calc
    4 * (Nat.clog 2 p : ℝ) ≤ 4 * (2 * (Real.log (p : ℝ) / Real.log 2)) := by linarith
    _ = 8 / Real.log 2 * Real.log (p : ℝ) := by ring

/-- Base-`p` real logarithm identity `Real.logb (p : ℝ) ((p : ℝ) ^ n) = (n : ℝ)` for any prime `p`
and natural-number exponent `n`. -/
theorem logb_prime_pow_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Real.logb (p : ℝ) ((p : ℝ) ^ n) = (n : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  rw [Real.logb_pow, Real.logb_self_eq_one hp1, mul_one]

/-- Base-`p` real logarithm identity for the modulus `(p : ℝ) ^ (2 * k - 1)` when `p` is prime and
`1 ≤ k`. -/
theorem logb_prime_pow_two_mul_sub_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Real.logb (p : ℝ) ((p : ℝ) ^ (2 * k - 1)) = 2 * (k : ℝ) - 1 := by
  rw [logb_prime_pow_natCast hp, Nat.cast_sub (by omega : 1 ≤ 2 * k),
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- Bach's complexity identity: for any prime `p`, exponent `k`, and digit-multiplication cost
function `M : ℕ → ℝ`, two exponentiations of `2 * k * log₂ p` multiplications on base-`p` numbers
of `Nat.log p (p ^ (2 * k - 1))` digits have cost `4 * k * log₂ p * M (2 * k - 1)`. -/
theorem bach_complexity_eq {p : ℕ} (hp : p.Prime) (k : ℕ) (M : ℕ → ℝ) :
    2 * (2 * (k : ℝ) * Real.logb 2 (p : ℝ)) * M (Nat.log p (p ^ (2 * k - 1))) =
      4 * (k : ℝ) * Real.logb 2 (p : ℝ) * M (2 * k - 1) := by
  rw [Nat.log_pow hp.one_lt]
  ring

/-- Upper bound on the total modular multiplications performed by the two repeated-squaring
exponentiations in Bach's algorithm (`powMulCount`): for any `p : ℕ` and `1 ≤ k`,
`2 * powMulCount ((p - 1) * p ^ (k - 1)) ≤ 4 * k * Nat.clog 2 p`. -/
theorem bach_exp_mulCount_le (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    2 * powMulCount ((p - 1) * p ^ (k - 1)) ≤ 4 * k * Nat.clog 2 p := by
  have hcount := powMulCount_le_two_mul_clog ((p - 1) * p ^ (k - 1))
  have hexp_le : (p - 1) * p ^ (k - 1) ≤ 2 ^ (k * Nat.clog 2 p) := by
    calc
      (p - 1) * p ^ (k - 1) ≤ p * p ^ (k - 1) := Nat.mul_le_mul_right _ (Nat.sub_le p 1)
      _ = p ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
      _ ≤ (2 ^ Nat.clog 2 p) ^ k := Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two p) k
      _ = 2 ^ (k * Nat.clog 2 p) := by rw [← pow_mul, mul_comm]
  have hclog_le : Nat.clog 2 ((p - 1) * p ^ (k - 1)) ≤ k * Nat.clog 2 p :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hexp_le
  calc
    2 * powMulCount ((p - 1) * p ^ (k - 1))
        ≤ 2 * (2 * Nat.clog 2 ((p - 1) * p ^ (k - 1))) := Nat.mul_le_mul_left 2 hcount
    _ ≤ 2 * (2 * (k * Nat.clog 2 p)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hclog_le)
    _ = 4 * k * Nat.clog 2 p := by ring

/-- A digit-multiplication cost function `M : ℕ → ℝ` is super-linear if `M n > 0` for all `n ≥ 1`
and the per-digit cost `M n / n` is nondecreasing on `{n : ℕ | 1 ≤ n}`. -/
def IsSuperlinearCost (M : ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ n → 0 < M n) ∧ ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → M m / (m : ℝ) ≤ M n / (n : ℝ)

/-- Unfolding equation for `IsSuperlinearCost`. -/
theorem isSuperlinearCost_def (M : ℕ → ℝ) :
    IsSuperlinearCost M =
      ((∀ n, 1 ≤ n → 0 < M n) ∧
        ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → M m / (m : ℝ) ≤ M n / (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem isSuperlinearCost_iff (M : ℕ → ℝ) :
    IsSuperlinearCost M ↔
      (∀ n, 1 ≤ n → 0 < M n) ∧
        ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → M m / (m : ℝ) ≤ M n / (n : ℝ) :=
  Iff.rfl

/-- Schoolbook quadratic digit-multiplication cost `n ↦ (n : ℝ) ^ 2` satisfies
`IsSuperlinearCost`. -/
theorem isSuperlinearCost_sq : IsSuperlinearCost (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [isSuperlinearCost_iff]
  refine ⟨fun n hn ↦ ?_, fun m n hm hmn ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  · have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [sq, mul_div_cancel_right₀ _ hm_ne, sq, mul_div_cancel_right₀ _ hn_ne]
    exact_mod_cast hmn

/-- Quasilinear Harvey–Hoeven-type digit-multiplication cost `n ↦ (n : ℝ) * Real.log (n + 1)`
satisfies `IsSuperlinearCost`. -/
theorem isSuperlinearCost_mul_log :
    IsSuperlinearCost (fun n : ℕ ↦ (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
  rw [isSuperlinearCost_iff]
  refine ⟨fun n hn ↦ ?_, fun m n hm hmn ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := by
      apply Real.log_pos
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact mul_pos hn_pos hlog_pos
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hm.trans hmn)
    rw [mul_div_cancel_left₀ _ hm_pos.ne', mul_div_cancel_left₀ _ hn_pos.ne']
    apply Real.log_le_log (by positivity)
    have hmn_cast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith

/-- Exact finite-`k` leading-cost ratio bound: for every super-linear multiplication cost `M` and
every `1 ≤ k`, `8 - 4 / (k : ℝ) ≤ 4 * M (2 * k - 1) / M k`. -/
theorem bach_to_opt_leading_ratio_ge {M : ℕ → ℝ} (hM : IsSuperlinearCost M)
    {k : ℕ} (hk : 1 ≤ k) :
    8 - 4 / (k : ℝ) ≤ 4 * M (2 * k - 1) / M k := by
  obtain ⟨hpos, hmono⟩ := hM
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k_pos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * k - 1)
  have hMk_pos : 0 < M k := hpos k hk
  have hle : M k / (k : ℝ) ≤ M (2 * k - 1) / ((2 * k - 1 : ℕ) : ℝ) :=
    hmono hk (by omega : k ≤ 2 * k - 1)
  have hcross : M k * ((2 * k - 1 : ℕ) : ℝ) ≤ M (2 * k - 1) * (k : ℝ) := by
    exact (div_le_div_iff₀ hk_pos h2k_pos).mp hle
  have hdiv : ((2 * k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ M (2 * k - 1) / M k := by
    rw [div_le_div_iff₀ hk_pos hMk_pos]
    linarith
  have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have halg : 8 - 4 / (k : ℝ) = 4 * (((2 * k - 1 : ℕ) : ℝ) / (k : ℝ)) := by
    rw [hcast]
    field_simp [hk_pos.ne']
    ring
  rw [halg, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hdiv (by norm_num)

/-- Asymptotic factor-of-8 ratio bound: for any super-linear multiplication cost `M` and `ε > 0`,
`8 - ε ≤ 4 * M (2 * k - 1) / M k` holds for all sufficiently large `k`. -/
theorem eventually_bach_to_opt_leading_ratio_ge {M : ℕ → ℝ} (hM : IsSuperlinearCost M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, 8 - ε ≤ 4 * M (2 * k - 1) / M k := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  rw [Filter.eventually_atTop]
  refine ⟨max 1 K, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 K).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hK_lt : 4 / ε < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast (le_max_right 1 K).trans hk)
  have h4k_lt : 4 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk_pos]
    have hmul := (div_lt_iff₀ hε).mp hK_lt
    linarith
  exact (by linarith : 8 - ε ≤ 8 - 4 / (k : ℝ)).trans (bach_to_opt_leading_ratio_ge hM hk1)

/-- Asymptotic factor-of-8 bound on leading complexity terms: for any prime `p`, super-linear
multiplication cost `M`, and `ε > 0`, Bach's leading term `4 * k * log₂ p * M (2 * k - 1)` is at
least `8 - ε` times the optimized algorithm's leading term `k * log₂ p * M k` for all sufficiently
large `k`. -/
theorem eventually_bach_to_opt_ratio_ge {p : ℕ} (hp : p.Prime)
    {M : ℕ → ℝ} (hM : IsSuperlinearCost M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (8 - ε) * ((k : ℝ) * Real.logb 2 (p : ℝ) * M k) ≤
        4 * (k : ℝ) * Real.logb 2 (p : ℝ) * M (2 * k - 1) := by
  have hlogb_pos : 0 < Real.logb 2 (p : ℝ) :=
    Real.logb_pos one_lt_two (Nat.one_lt_cast.mpr hp.one_lt)
  filter_upwards [eventually_bach_to_opt_leading_ratio_ge hM hε,
    Filter.eventually_ge_atTop 1] with k hratio hk1
  have hMk_pos : 0 < M k := hM.1 k hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hmul_M : (8 - ε) * M k ≤ 4 * M (2 * k - 1) := (le_div_iff₀ hMk_pos).mp hratio
  have hfac_nonneg : 0 ≤ (k : ℝ) * Real.logb 2 (p : ℝ) := mul_nonneg hk_pos.le hlogb_pos.le
  calc
    (8 - ε) * ((k : ℝ) * Real.logb 2 (p : ℝ) * M k)
        = ((k : ℝ) * Real.logb 2 (p : ℝ)) * ((8 - ε) * M k) := by ring
    _ ≤ ((k : ℝ) * Real.logb 2 (p : ℝ)) * (4 * M (2 * k - 1)) :=
      mul_le_mul_of_nonneg_left hmul_M hfac_nonneg
    _ = 4 * (k : ℝ) * Real.logb 2 (p : ℝ) * M (2 * k - 1) := by ring

/-- Under schoolbook multiplication `M n = (n : ℝ) ^ 2`, the finite-`k` leading-cost ratio
`4 * M (2 * k - 1) / M k` is at least `9` for every `k ≥ 2`. -/
theorem bach_to_opt_sq_ratio_ge_nine {k : ℕ} (hk : 2 ≤ k) :
    (9 : ℝ) ≤ 4 * ((2 * k - 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_sq_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hsub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [le_div_iff₀ hk_sq_pos, hsub]
  nlinarith

/-- Under schoolbook multiplication `M n = (n : ℝ) ^ 2`, the finite-`k` leading-cost ratio strictly
exceeds `8` for every `k ≥ 2`. -/
theorem bach_to_opt_sq_ratio_gt_eight {k : ℕ} (hk : 2 ≤ k) :
    (8 : ℝ) < 4 * ((2 * k - 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2 :=
  lt_of_lt_of_le (by norm_num) (bach_to_opt_sq_ratio_ge_nine hk)

end Papers.arxiv_2505_07434
