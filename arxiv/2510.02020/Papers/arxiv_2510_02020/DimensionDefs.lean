module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Nung-Sing Sze, Zejun Huang, "The
   dimension and Bose distance of some BCH codes of length $\frac{q^{m}-1}λ$", arXiv:2510.02020
   (v2), https://arxiv.org/abs/2510.02020. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2510_02020.CosetDecomposition

import Mathlib.Tactic

/-!
# Section 5 Parameter Definitions (`k_δ`, `s_δ`, `w_δ`, `μ`, `T_i`, `f`, `f̃`, `τ`, `g`)

Formalizes the base-$q$ offset, minimal positive digit index, weight/tail functions, candidate sets
$\mathcal{T}_i(\delta)$, and closed-form correction functions $f(\delta)$, $\widetilde{f}(\delta)$,
$\tau(\delta)$, $\phi(\delta)$, and $g(\delta)$ from Section 5 of Run Zheng, Nung-Sing Sze, and
Zejun Huang, *The dimension and Bose distance of some BCH codes of length
$\frac{q^m-1}{\lambda}$* (`arXiv:2510.02020v2`), under standard Lean axioms.

* **Main declarations**: `le_div_iff_mul_lt_pow`, `le_div_add_one_iff_mul_pred_lt_pow`,
  `logOffset`, `minPosShift`, `kDelta`, `sDelta`, `wDelta`, `muOdd`, `muEven`, `TiSet`,
  `fDelta`, `fTildeDelta`, `tauDelta`, `phiDelta`, `gDelta`.
* **Source correspondence**: Section 5 definitions and Eqs. `(ff)`, `(wf)`, `(tau)`, `(g)`.
* **Source notes**: None.
-/

public section

namespace Papers.arxiv_2510_02020

open Finset

/-! ### Divisibility-threshold equivalences and base-$q$ log offsets -/

section LogOffsetAndShift

/-- For `1 ≤ lam`, `lam ∣ q ^ K - 1`, and `2 ≤ q`, `δ ≤ (q ^ K - 1) / lam ↔ lam * δ < q ^ K`. -/
theorem le_div_iff_mul_lt_pow {q lam K δ : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q ^ K - 1) : δ ≤ (q ^ K - 1) / lam ↔ lam * δ < q ^ K := by
  have hqK : 1 ≤ q ^ K := Nat.one_le_pow K q (by omega)
  have hmul : lam * ((q ^ K - 1) / lam) = q ^ K - 1 := Nat.mul_div_cancel' hdvd
  constructor
  · intro h
    calc lam * δ ≤ lam * ((q ^ K - 1) / lam) := Nat.mul_le_mul_left lam h
      _ = q ^ K - 1 := hmul
      _ < q ^ K := by omega
  · intro h; by_contra hgt
    have h1 : (q ^ K - 1) / lam + 1 ≤ δ := by omega
    have h2 := Nat.mul_le_mul_left lam h1; rw [mul_add, mul_one, hmul] at h2; omega

/-- For `1 ≤ lam`, `lam ∣ q ^ K - 1`, `2 ≤ q`, and `1 ≤ δ`,
`δ ≤ (q ^ K - 1) / lam + 1 ↔ lam * (δ - 1) < q ^ K`. -/
theorem le_div_add_one_iff_mul_pred_lt_pow {q lam K δ : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q ^ K - 1) (hδ : 1 ≤ δ) :
    δ ≤ (q ^ K - 1) / lam + 1 ↔ lam * (δ - 1) < q ^ K := by
  rw [← le_div_iff_mul_lt_pow hq hlam hdvd]; omega

/-- For `1 ≤ lam`, `lam ∣ q - 1`, and `2 ≤ q`, `lam ∣ q ^ K - 1` for every `K : ℕ`. -/
theorem dvd_pow_sub_one_of_dvd {q lam : ℕ} (hdvd : lam ∣ q - 1) (K : ℕ) : lam ∣ q ^ K - 1 :=
  hdvd.trans (Nat.sub_one_dvd_pow_sub_one q K)

/-- `logOffset m q x = ⌊log_q x⌋ - m / 2`, measuring the block exponent `j` with
`q^(h+j) ≤ x < q^(h+j+1)` when `q^(m/2) ≤ x`. -/
def logOffset (m q x : ℕ) : ℕ := Nat.log q x - m / 2

/-- Definitional unfolding for `logOffset`. -/
theorem logOffset_def (m q x : ℕ) : logOffset m q x = Nat.log q x - m / 2 := by rfl

/-- When `2 ≤ q` and `q ^ (m / 2) ≤ x`, `q ^ (m / 2 + logOffset m q x) ≤ x` and
`x < q ^ (m / 2 + logOffset m q x + 1)`. -/
theorem pow_logOffset_bounds {m q x : ℕ} (hq : 2 ≤ q) (hx : q ^ (m / 2) ≤ x) :
    q ^ (m / 2 + logOffset m q x) ≤ x ∧ x < q ^ (m / 2 + logOffset m q x + 1) := by
  have hlog : m / 2 ≤ Nat.log q x := Nat.le_log_of_pow_le hq hx
  have hx0 : x ≠ 0 := (lt_of_lt_of_le (pow_pos (by omega) _) hx).ne'
  rw [logOffset_def, Nat.add_sub_cancel' hlog]
  exact ⟨Nat.pow_log_le_self q hx0, Nat.lt_pow_succ_log_self hq x⟩

/-- When `2 ≤ q` and `q ^ K ≤ x`, `K - m / 2 ≤ logOffset m q x`. -/
theorem sub_le_logOffset_of_pow_le {m q x K : ℕ} (hq : 2 ≤ q) (hx : q ^ K ≤ x) :
    K - m / 2 ≤ logOffset m q x := by
  rw [logOffset_def]; exact Nat.sub_le_sub_right (Nat.le_log_of_pow_le hq hx) _

/-- When `2 ≤ q`, `0 < x`, and `x < q ^ K`, `m / 2 + logOffset m q x < K` provided
`q ^ (m / 2) ≤ x`. -/
theorem add_logOffset_lt_of_lt_pow {m q x K : ℕ} (hq : 2 ≤ q) (hx_lo : q ^ (m / 2) ≤ x)
    (hx_hi : x < q ^ K) : m / 2 + logOffset m q x < K := by
  have hlog : m / 2 ≤ Nat.log q x := Nat.le_log_of_pow_le hq hx_lo
  have hx0 : x ≠ 0 := (lt_of_lt_of_le (pow_pos (by omega) _) hx_lo).ne'
  rw [logOffset_def, Nat.add_sub_cancel' hlog]; exact Nat.log_lt_of_lt_pow hx0 hx_hi

/-- When `2 ≤ q`, `q ^ (m / 2) ≤ x`, and `x < q ^ (m / 2 + 1)`, `logOffset m q x = 0`. -/
theorem logOffset_eq_zero {m q x : ℕ} (hq : 2 ≤ q) (hx_lo : q ^ (m / 2) ≤ x)
    (hx_hi : x < q ^ (m / 2 + 1)) : logOffset m q x = 0 := by
  have := add_logOffset_lt_of_lt_pow hq hx_lo hx_hi; omega

/-- Smallest integer `s ∈ [-(logOffset m q x : ℤ) + m % 2, logOffset m q x]` with
`0 < digit q x (m / 2 + s).toNat`. -/
def minPosShift (m q x : ℕ) : ℤ :=
  let h := m / 2
  let j := logOffset m q x
  let S := (Finset.Icc (-(j : ℤ) + m % 2) j).filter (fun s ↦ 0 < digit q x ((h : ℤ) + s).toNat)
  if hne : S.Nonempty then S.min' hne else (j : ℤ)

/-- Definitional unfolding for `minPosShift`. -/
theorem minPosShift_def (m q x : ℕ) :
    minPosShift m q x =
      let h := m / 2; let j := logOffset m q x
      let S := (Finset.Icc (-(j : ℤ) + m % 2) j).filter
        (fun s ↦ 0 < digit q x ((h : ℤ) + s).toNat)
      if hne : S.Nonempty then S.min' hne else (j : ℤ) := by rfl

/-- Under `m % 2 ≤ logOffset m q x` and `q ^ (m / 2) ≤ x`, `minPosShift m q x` is the minimal
index in `[-(j : ℤ) + m % 2, j]` with a positive base-`q` digit at `m / 2 + s`. -/
theorem minPosShift_spec {m q x : ℕ} (hq : 2 ≤ q) (hx : q ^ (m / 2) ≤ x)
    (hj_lo : m % 2 ≤ logOffset m q x) :
    let j := logOffset m q x; let s := minPosShift m q x;
    -(j : ℤ) + m % 2 ≤ s ∧ s ≤ j ∧ 0 < digit q x (((m / 2 : ℕ) : ℤ) + s).toNat ∧
      ∀ i : ℤ, -(j : ℤ) + m % 2 ≤ i → i < s → digit q x (((m / 2 : ℕ) : ℤ) + i).toNat = 0 := by
  dsimp only; rw [minPosShift_def]
  obtain ⟨hx_lo', hx_hi'⟩ := pow_logOffset_bounds hq hx
  have hj_pos : 0 < digit q x (((m / 2 : ℕ) : ℤ) + logOffset m q x).toNat := by
    rw [show (((m / 2 : ℕ) : ℤ) + (logOffset m q x : ℤ)).toNat = m / 2 + logOffset m q x by omega]
    exact digit_top_pos_of_mem_Ico hq hx_lo' hx_hi'
  dsimp only
  set S := (Finset.Icc (-(logOffset m q x : ℤ) + (m : ℤ) % 2) (logOffset m q x)).filter
    (fun s ↦ 0 < digit q x (((m / 2 : ℕ) : ℤ) + s).toNat)
  split_ifs with hne
  · have hmem := Finset.mem_filter.mp (Finset.min'_mem S hne)
    have hicc := Finset.mem_Icc.mp hmem.1
    refine ⟨hicc.1, hicc.2, hmem.2, fun i hi1 hi2 ↦ Nat.eq_zero_of_not_pos fun hpos ↦ ?_⟩
    have hle := Finset.min'_le S i (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hi1, le_trans hi2.le hicc.2⟩, hpos⟩)
    omega
  · exfalso; apply hne
    exact ⟨(logOffset m q x : ℤ), Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hj_pos⟩⟩

/-- When `logOffset m q x = 0` and `Even m`, `minPosShift m q x = 0`. -/
theorem minPosShift_eq_zero_of_logOffset_zero {m q x : ℕ} (hm : Even m) (hq : 2 ≤ q)
    (hx : q ^ (m / 2) ≤ x) (hj0 : logOffset m q x = 0) : minPosShift m q x = 0 := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm
  have hpz : (m : ℤ) % 2 = 0 := by exact_mod_cast hp
  have hsp := minPosShift_spec hq hx (by omega)
  dsimp only at hsp
  rw [hj0, hpz] at hsp; omega

/-- If `i ≥ -(j : ℤ) + m % 2` has `0 < digit q x (m / 2 + i)` and all earlier indices vanish,
then `minPosShift m q x = i`. -/
theorem minPosShift_eq_of_digits {m q x : ℕ} (hq : 2 ≤ q) (hx : q ^ (m / 2) ≤ x)
    (hj_lo : m % 2 ≤ logOffset m q x) {i : ℤ} (hi1 : -(logOffset m q x : ℤ) + m % 2 ≤ i)
    (hpos : 0 < digit q x (((m / 2 : ℕ) : ℤ) + i).toNat)
    (hmin : ∀ s : ℤ, -(logOffset m q x : ℤ) + m % 2 ≤ s → s < i →
      digit q x (((m / 2 : ℕ) : ℤ) + s).toNat = 0) : minPosShift m q x = i := by
  have hsp := minPosShift_spec hq hx hj_lo
  rcases lt_trichotomy (minPosShift m q x) i with hlt | heq | hgt
  · exact absurd hsp.2.2.1 (by rw [hmin _ hsp.1 hlt]; omega)
  · exact heq
  · exact absurd hpos (by rw [hsp.2.2.2 i hi1 hgt]; omega)

end LogOffsetAndShift

/-! ### Section 5 Definitions: `kDelta`, `sDelta`, `wDelta`, `muOdd`, `muEven`, `TiSet` -/

section Section5Params

/-- `kDelta m q lam δ` ($k_\delta = \lfloor \log_q(\lambda(\delta - 1)) \rfloor - h$). -/
def kDelta (m q lam delta : ℕ) : ℕ := logOffset m q (lam * (delta - 1))

/-- Definitional unfolding for `kDelta`. -/
theorem kDelta_def (m q lam delta : ℕ) :
    kDelta m q lam delta = logOffset m q (lam * (delta - 1)) := by rfl

/-- `sDelta m q lam δ` ($s_\delta$): smallest `s ∈ [m % 2 - k_δ, k_δ]` with `δ_{h+s} > 0`. -/
def sDelta (m q lam delta : ℕ) : ℤ := minPosShift m q (lam * (delta - 1))

/-- Definitional unfolding for `sDelta`. -/
theorem sDelta_def (m q lam delta : ℕ) :
    sDelta m q lam delta = minPosShift m q (lam * (delta - 1)) := by rfl

/-- `wDelta m q lam δ` ($w_\delta = \sum_{\ell = h + s_\delta}^{h + k_\delta} \delta_\ell q^\ell$).
-/
def wDelta (m q lam delta : ℕ) : ℕ :=
  let h := m / 2; let k := kDelta m q lam delta; let s := sDelta m q lam delta
  ∑ ℓ ∈ Finset.Ico ((h : ℤ) + s).toNat (h + k + 1), digit q (lam * (delta - 1)) ℓ * q ^ ℓ

/-- Definitional unfolding for `wDelta`. -/
theorem wDelta_def (m q lam delta : ℕ) :
    wDelta m q lam delta =
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) + sDelta m q lam delta).toNat
        (m / 2 + kDelta m q lam delta + 1), digit q (lam * (delta - 1)) ℓ * q ^ ℓ := by rfl

/-- `muOdd m q lam δ` ($\mu(\delta)$ for odd `m`). -/
def muOdd (m q lam delta : ℕ) : ℕ :=
  let h := m / 2; let k := kDelta m q lam delta; let s := sDelta m q lam delta
  let x := lam * (delta - 1)
  min (∑ ℓ ∈ Finset.range (h - k + 1), digit q x ℓ * q ^ ℓ)
    (∑ ℓ ∈ Finset.Ico ((h : ℤ) - s + 1).toNat (h + k + 1),
      digit q x ℓ * q ^ (ℓ - ((h : ℤ) - s + 1).toNat))

/-- Definitional unfolding for `muOdd`. -/
theorem muOdd_def (m q lam delta : ℕ) :
    muOdd m q lam delta =
      min (∑ ℓ ∈ Finset.range (m / 2 - kDelta m q lam delta + 1),
          digit q (lam * (delta - 1)) ℓ * q ^ ℓ)
        (∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - sDelta m q lam delta + 1).toNat
            (m / 2 + kDelta m q lam delta + 1),
          digit q (lam * (delta - 1)) ℓ *
            q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - sDelta m q lam delta + 1).toNat)) := by rfl

/-- `muEven m q lam δ` ($\widetilde{\mu}(\delta)$ for even `m`). -/
def muEven (m q lam delta : ℕ) : ℕ :=
  let h := m / 2; let k := kDelta m q lam delta; let s := sDelta m q lam delta
  let x := lam * (delta - 1)
  min (∑ ℓ ∈ Finset.range (h - k), digit q x ℓ * q ^ ℓ)
    (∑ ℓ ∈ Finset.Ico ((h : ℤ) - s).toNat (h + k + 1),
      digit q x ℓ * q ^ (ℓ - ((h : ℤ) - s).toNat))

/-- Definitional unfolding for `muEven`. -/
theorem muEven_def (m q lam delta : ℕ) :
    muEven m q lam delta =
      min (∑ ℓ ∈ Finset.range (m / 2 - kDelta m q lam delta),
          digit q (lam * (delta - 1)) ℓ * q ^ ℓ)
        (∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - sDelta m q lam delta).toNat
            (m / 2 + kDelta m q lam delta + 1),
          digit q (lam * (delta - 1)) ℓ *
            q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - sDelta m q lam delta).toNat)) := by rfl

/-- `TiSet m q lam δ i` ($\mathcal{T}_i(\delta)$):
integers `t` with `q^(k_δ - i) ≤ t < ∑_{ℓ = h + s_δ}^{h + k_δ} δ_ℓ q^{ℓ - h - i}` and `q ∤ t`. -/
def TiSet (m q lam delta : ℕ) (i : ℤ) : Finset ℕ :=
  let h := m / 2; let k := kDelta m q lam delta; let w := wDelta m q lam delta
  (Finset.Ico (q ^ ((k : ℤ) - i).toNat) (w / q ^ ((h : ℤ) + i).toNat + 1)).filter
    (fun t ↦ t * q ^ ((h : ℤ) + i).toNat < w ∧ ¬ q ∣ t)

/-- Definitional unfolding for `TiSet`. -/
theorem TiSet_def (m q lam delta : ℕ) (i : ℤ) :
    TiSet m q lam delta i =
      (Finset.Ico (q ^ ((kDelta m q lam delta : ℤ) - i).toNat)
          (wDelta m q lam delta / q ^ (((m / 2 : ℕ) : ℤ) + i).toNat + 1)).filter
        (fun t ↦ t * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat < wDelta m q lam delta ∧ ¬ q ∣ t) := by rfl

/-- Membership characterization for `TiSet m q lam δ i`. -/
@[simp] theorem mem_TiSet {m q lam delta t : ℕ} {i : ℤ} (hq : 0 < q) :
    t ∈ TiSet m q lam delta i ↔
      q ^ ((kDelta m q lam delta : ℤ) - i).toNat ≤ t ∧
      t * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat < wDelta m q lam delta ∧ ¬ q ∣ t := by
  rw [TiSet_def, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨fun ⟨⟨h1, _⟩, h3, h4⟩ ↦ ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ ↦ ⟨⟨h1, ?_⟩, h3, h4⟩⟩
  have := Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le (pow_pos hq _)).mpr h3.le); omega

/-- Rational upper-bound equivalence matching Eq. `(ff)` for `TiSet m q lam δ i`. -/
theorem mem_TiSet_iff_rat {m q lam delta t : ℕ} {i : ℤ} (hq : 2 ≤ q)
    (hhi : 0 ≤ (m / 2 : ℤ) + i) :
    t ∈ TiSet m q lam delta i ↔
      q ^ ((kDelta m q lam delta : ℤ) - i).toNat ≤ t ∧
      (t : ℚ) < ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) + sDelta m q lam delta).toNat
          (m / 2 + kDelta m q lam delta + 1),
        (digit q (lam * (delta - 1)) ℓ : ℚ) *
          (q : ℚ) ^ ((ℓ : ℤ) - (m / 2 : ℕ) - i) ∧
      ¬ q ∣ t := by
  rw [mem_TiSet (by omega)]
  have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  set E : ℕ := (((m / 2 : ℕ) : ℤ) + i).toNat
  have hE : (E : ℤ) = (m / 2 : ℕ) + i := Int.toNat_of_nonneg hhi
  have hsum : (∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) + sDelta m q lam delta).toNat
      (m / 2 + kDelta m q lam delta + 1),
      (digit q (lam * (delta - 1)) ℓ : ℚ) * (q : ℚ) ^ ((ℓ : ℤ) - (m / 2 : ℕ) - i)) =
      (wDelta m q lam delta : ℚ) / (q : ℚ) ^ E := by
    rw [wDelta_def, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_assoc, ← zpow_natCast (q : ℚ) ℓ,
      ← zpow_natCast (q : ℚ) E, ← zpow_sub₀ hq0.ne', hE, sub_sub]
  rw [hsum, lt_div_iff₀ (pow_pos hq0 E)]; norm_cast

/-- Basic bounds for `kDelta`, `sDelta`, and `wDelta` when `lam * (delta - 1) ≥ q ^ (m / 2)`. -/
theorem kDelta_sDelta_bounds {m q lam delta : ℕ} (hq : 2 ≤ q)
    (hx_lo : q ^ (m / 2) ≤ lam * (delta - 1)) (hk_lo : m % 2 ≤ kDelta m q lam delta) :
    q ^ (m / 2 + kDelta m q lam delta) ≤ lam * (delta - 1) ∧
      lam * (delta - 1) < q ^ (m / 2 + kDelta m q lam delta + 1) ∧
      -(kDelta m q lam delta : ℤ) + m % 2 ≤ sDelta m q lam delta ∧
      sDelta m q lam delta ≤ kDelta m q lam delta ∧
      0 < digit q (lam * (delta - 1)) (((m / 2 : ℕ) : ℤ) + sDelta m q lam delta).toNat ∧
      (∀ i : ℤ, -(kDelta m q lam delta : ℤ) + m % 2 ≤ i → i < sDelta m q lam delta →
        digit q (lam * (delta - 1)) (((m / 2 : ℕ) : ℤ) + i).toNat = 0) := by
  obtain ⟨hlo, hhi⟩ := pow_logOffset_bounds hq hx_lo
  obtain ⟨hs1, hs2, hs3, hs4⟩ := minPosShift_spec hq hx_lo hk_lo
  exact ⟨hlo, hhi, hs1, hs2, hs3, hs4⟩

/-- Upper bound `wDelta ≤ lam * (delta - 1)` when `lam * (delta - 1) < q ^ (m / 2 + kDelta + 1)`. -/
theorem wDelta_le_self {m q lam delta : ℕ} (hq : 2 ≤ q)
    (hx_hi : lam * (delta - 1) < q ^ (m / 2 + kDelta m q lam delta + 1)) :
    wDelta m q lam delta ≤ lam * (delta - 1) := by
  calc wDelta m q lam delta
      ≤ ∑ ℓ ∈ Finset.range (m / 2 + kDelta m q lam delta + 1),
          digit q (lam * (delta - 1)) ℓ * q ^ ℓ := by
        rw [wDelta_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp hℓ).2) (fun _ _ _ ↦ Nat.zero_le _)
    _ = lam * (delta - 1) := sum_digit_mul_pow_eq_self hq hx_hi

/-- Lower bound `q ^ (m / 2 + kDelta) ≤ wDelta` when `lam * (delta - 1) ≥ q ^ (m / 2)` and
`m % 2 ≤ kDelta`. -/
theorem pow_le_wDelta {m q lam delta : ℕ} (hq : 2 ≤ q) (hx_lo : q ^ (m / 2) ≤ lam * (delta - 1))
    (hk_lo : m % 2 ≤ kDelta m q lam delta) :
    q ^ (m / 2 + kDelta m q lam delta) ≤ wDelta m q lam delta := by
  obtain ⟨hlo, hhi, _, hs2, _, _⟩ := kDelta_sDelta_bounds hq hx_lo hk_lo
  have htop := digit_top_pos_of_mem_Ico hq hlo hhi
  rw [wDelta_def]
  exact le_trans (Nat.le_mul_of_pos_left _ htop) (Finset.single_le_sum
    (f := fun ℓ ↦ digit q (lam * (delta - 1)) ℓ * q ^ ℓ) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self _⟩))

/-- `lam * (delta - 1) = wDelta + ∑_{ℓ < h + s} δ_ℓ q^ℓ` under the standard `kDelta`/`sDelta`
bounds. -/
theorem mul_pred_eq_wDelta_add_low {m q lam delta : ℕ} (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hx_lo : q ^ (m / 2) ≤ lam * (delta - 1)) (hk_lo : m % 2 ≤ kDelta m q lam delta)
    (hk_hi : kDelta m q lam delta ≤ (2 * m - 1) / 3 - m / 2) :
    lam * (delta - 1) = wDelta m q lam delta +
      ∑ ℓ ∈ Finset.range (((m / 2 : ℕ) : ℤ) + sDelta m q lam delta).toNat,
        digit q (lam * (delta - 1)) ℓ * q ^ ℓ := by
  obtain ⟨_, hhi, hs1, hs2, _, _⟩ := kDelta_sDelta_bounds hq hx_lo hk_lo
  have h3k : 3 * kDelta m q lam delta ≤ m / 2 + 2 * (m % 2) - 1 := by omega
  have hle : (((m / 2 : ℕ) : ℤ) + sDelta m q lam delta).toNat ≤
      m / 2 + kDelta m q lam delta + 1 := by omega
  rw [wDelta_def, add_comm,
    Finset.sum_range_add_sum_Ico (fun ℓ ↦ digit q (lam * (delta - 1)) ℓ * q ^ ℓ) hle,
    sum_digit_mul_pow_eq_self hq hhi]

end Section5Params

/-! ### Section 5 Dimension Correction Functions `fDelta`, `fTildeDelta`, `tauDelta`, `gDelta` -/

section DimensionFunctions

/-- `fDelta m q lam δ` ($f(\delta)$, Eq. `(ff)` for odd `m`). -/
noncomputable def fDelta (m q lam delta : ℕ) : ℚ :=
  let h := m / 2
  if delta ≤ (q ^ (h + 1) - 1) / lam + 1 then 0
  else
    let k := kDelta m q lam delta
    let w := wDelta m q lam delta
    let mu := muOdd m q lam delta
    ((q : ℚ) - 1) ^ 2 / (lam : ℚ) * ((k : ℚ) - 1) * (q : ℚ) ^ (2 * (k : ℤ) - 3) +
      (((mu + w) / lam : ℕ) : ℚ) - (((mu / q + w) / lam : ℕ) : ℚ) +
      ∑ i ∈ Finset.Icc (-(k : ℤ) + 1) k, ∑ t ∈ TiSet m q lam delta i,
        ((((mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ) -
          (((mulPowFloor q t (2 * i - 2) + t) / lam : ℕ) : ℚ))

/-- Branch lemma for `fDelta` when `δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1`. -/
theorem fDelta_of_le {m q lam delta : ℕ} (h : delta ≤ (q ^ (m / 2 + 1) - 1) / lam + 1) :
    fDelta m q lam delta = 0 := by
  simp [fDelta, h]

/-- Branch lemma for `fDelta` when `(q ^ (m / 2 + 1) - 1) / lam + 1 < δ`. -/
theorem fDelta_of_gt {m q lam delta : ℕ} (h : (q ^ (m / 2 + 1) - 1) / lam + 1 < delta) :
    fDelta m q lam delta =
      let k := kDelta m q lam delta; let w := wDelta m q lam delta; let mu := muOdd m q lam delta
      ((q : ℚ) - 1) ^ 2 / (lam : ℚ) * ((k : ℚ) - 1) * (q : ℚ) ^ (2 * (k : ℤ) - 3) +
        (((mu + w) / lam : ℕ) : ℚ) - (((mu / q + w) / lam : ℕ) : ℚ) +
        ∑ i ∈ Finset.Icc (-(k : ℤ) + 1) k, ∑ t ∈ TiSet m q lam delta i,
          ((((mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ) -
            (((mulPowFloor q t (2 * i - 2) + t) / lam : ℕ) : ℚ)) := by
  simp [fDelta, not_le.mpr h]

/-- `fTildeDelta m q lam δ` ($\widetilde{f}(\delta)$, Eq. `(wf)` for even `m`). -/
noncomputable def fTildeDelta (m q lam delta : ℕ) : ℚ :=
  let h := m / 2
  if delta ≤ (q ^ h - 1) / lam + 1 then 0
  else if delta ≤ (q ^ (h + 1) - 1) / lam + 1 then
    let w := wDelta m q lam delta; let mu := muEven m q lam delta
    (((mu + w) / lam : ℕ) : ℚ) - (((mu / q + w) / lam : ℕ) : ℚ) +
      ∑ t ∈ Finset.Ico 1 (digit q (lam * (delta - 1)) h),
        ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ))
  else
    let k := kDelta m q lam delta; let w := wDelta m q lam delta; let mu := muEven m q lam delta
    (q : ℚ) ^ (2 * (k : ℤ) - 2) * ((k : ℚ) - 1 / 2) * (((q : ℚ) - 1) ^ 2 / (lam : ℚ)) +
      ((q : ℚ) - 1) / (2 * (lam : ℚ)) * ((q : ℚ) ^ ((k : ℤ) - 1) + (1 + (-1 : ℚ) ^ lam) / 2) +
      (((mu + w) / lam : ℕ) : ℚ) - (((mu / q + w) / lam : ℕ) : ℚ) +
      ∑ i ∈ Finset.Icc (-(k : ℤ)) k, ∑ t ∈ TiSet m q lam delta i,
        ((((mulPowFloor q t (2 * i) + t) / lam : ℕ) : ℚ) -
          (((mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ))

/-- First branch lemma for `fTildeDelta` when `δ ≤ (q ^ (m / 2) - 1) / lam + 1`. -/
theorem fTildeDelta_of_le {m q lam delta : ℕ} (h : delta ≤ (q ^ (m / 2) - 1) / lam + 1) :
    fTildeDelta m q lam delta = 0 := by
  simp [fTildeDelta, h]

/-- Middle branch lemma for `fTildeDelta` when
`(q ^ (m / 2) - 1) / lam + 1 < δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1`. -/
theorem fTildeDelta_of_Ioc {m q lam delta : ℕ} (h1 : (q ^ (m / 2) - 1) / lam + 1 < delta)
    (h2 : delta ≤ (q ^ (m / 2 + 1) - 1) / lam + 1) :
    fTildeDelta m q lam delta =
      let w := wDelta m q lam delta; let mu := muEven m q lam delta
      (((mu + w) / lam : ℕ) : ℚ) - (((mu / q + w) / lam : ℕ) : ℚ) +
        ∑ t ∈ Finset.Ico 1 (digit q (lam * (delta - 1)) (m / 2)),
          ((((2 * t) / lam : ℕ) : ℚ) - ((t / lam : ℕ) : ℚ)) := by
  simp [fTildeDelta, not_le.mpr h1, h2]

/-- Upper branch lemma for `fTildeDelta` when `(q ^ (m / 2 + 1) - 1) / lam + 1 < δ`. -/
theorem fTildeDelta_of_gt {m q lam delta : ℕ} (h1 : (q ^ (m / 2) - 1) / lam + 1 < delta)
    (h2 : (q ^ (m / 2 + 1) - 1) / lam + 1 < delta) :
    fTildeDelta m q lam delta =
      let k := kDelta m q lam delta; let w := wDelta m q lam delta; let mu := muEven m q lam delta
      (q : ℚ) ^ (2 * (k : ℤ) - 2) * ((k : ℚ) - 1 / 2) * (((q : ℚ) - 1) ^ 2 / (lam : ℚ)) +
        ((q : ℚ) - 1) / (2 * (lam : ℚ)) * ((q : ℚ) ^ ((k : ℤ) - 1) + (1 + (-1 : ℚ) ^ lam) / 2) +
        (((mu + w) / lam : ℕ) : ℚ) - (((mu / q + w) / lam : ℕ) : ℚ) +
        ∑ i ∈ Finset.Icc (-(k : ℤ)) k, ∑ t ∈ TiSet m q lam delta i,
          ((((mulPowFloor q t (2 * i) + t) / lam : ℕ) : ℚ) -
            (((mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ)) := by
  simp [fTildeDelta, not_le.mpr h1, not_le.mpr h2]

/-- `tauDelta m q lam δ` ($\tau(\delta)$, Eq. `(tau)` for even `m`). -/
def tauDelta (m q lam delta : ℕ) : ℕ :=
  let h := m / 2; let k := kDelta m q lam delta; let x := lam * (delta - 1)
  if (∑ ℓ ∈ Finset.Ico h (h + k + 1), digit q x ℓ * q ^ (ℓ - h) ≤
        ∑ ℓ ∈ Finset.range h, digit q x ℓ * q ^ ℓ) ∧
      0 < digit q x h ∧ lam ∣ 2 * ∑ ℓ ∈ Finset.Ico h (h + k + 1), digit q x ℓ
  then 1 else 0

/-- Definitional unfolding for `tauDelta`. -/
theorem tauDelta_def (m q lam delta : ℕ) :
    tauDelta m q lam delta =
      if (∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + kDelta m q lam delta + 1),
            digit q (lam * (delta - 1)) ℓ * q ^ (ℓ - m / 2) ≤
          ∑ ℓ ∈ Finset.range (m / 2), digit q (lam * (delta - 1)) ℓ * q ^ ℓ) ∧
        0 < digit q (lam * (delta - 1)) (m / 2) ∧
        lam ∣ 2 * ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + kDelta m q lam delta + 1),
          digit q (lam * (delta - 1)) ℓ
      then 1 else 0 := by rfl

/-- `phiDelta m q lam δ`
($\phi(\delta) = \sum_{\ell = h}^{h + k_\delta} \delta_\ell q^{\ell - h} - 1$). -/
def phiDelta (m q lam delta : ℕ) : ℕ :=
  let h := m / 2; let k := kDelta m q lam delta
  ∑ ℓ ∈ Finset.Ico h (h + k + 1), digit q (lam * (delta - 1)) ℓ * q ^ (ℓ - h) - 1

/-- Definitional unfolding for `phiDelta`. -/
theorem phiDelta_def (m q lam delta : ℕ) :
    phiDelta m q lam delta =
      ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + kDelta m q lam delta + 1),
        digit q (lam * (delta - 1)) ℓ * q ^ (ℓ - m / 2) - 1 := by rfl

/-- `gDelta m q lam δ` ($g(\delta)$, Eq. `(g)` for even `m`). -/
noncomputable def gDelta (m q lam delta : ℕ) : ℤ :=
  let h := m / 2
  if delta ≤ (q ^ h - 1) / lam + 1 then 0
  else if delta ≤ (q ^ (h + 1) - 1) / lam + 1 then
    ⌊(((digit q (lam * (delta - 1)) h : ℤ) - 1 : ℤ) : ℚ) *
        (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ + (tauDelta m q lam delta : ℤ)
  else
    let phi := phiDelta m q lam delta
    ⌊(phi : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ -
      ⌊((phi / q : ℕ) : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ +
      (tauDelta m q lam delta : ℤ)

/-- First branch lemma for `gDelta` when `δ ≤ (q ^ (m / 2) - 1) / lam + 1`. -/
theorem gDelta_of_le {m q lam delta : ℕ} (h : delta ≤ (q ^ (m / 2) - 1) / lam + 1) :
    gDelta m q lam delta = 0 := by
  simp [gDelta, h]

/-- Middle branch lemma for `gDelta` when
`(q ^ (m / 2) - 1) / lam + 1 < δ ≤ (q ^ (m / 2 + 1) - 1) / lam + 1`. -/
theorem gDelta_of_Ioc {m q lam delta : ℕ} (h1 : (q ^ (m / 2) - 1) / lam + 1 < delta)
    (h2 : delta ≤ (q ^ (m / 2 + 1) - 1) / lam + 1) :
    gDelta m q lam delta =
      ⌊(((digit q (lam * (delta - 1)) (m / 2) : ℤ) - 1 : ℤ) : ℚ) *
          (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ + (tauDelta m q lam delta : ℤ) := by
  simp [gDelta, not_le.mpr h1, h2]

/-- Upper branch lemma for `gDelta` when `(q ^ (m / 2 + 1) - 1) / lam + 1 < δ`. -/
theorem gDelta_of_gt {m q lam delta : ℕ} (h1 : (q ^ (m / 2) - 1) / lam + 1 < delta)
    (h2 : (q ^ (m / 2 + 1) - 1) / lam + 1 < delta) :
    gDelta m q lam delta =
      let phi := phiDelta m q lam delta
      ⌊(phi : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ -
        ⌊((phi / q : ℕ) : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ +
        (tauDelta m q lam delta : ℤ) := by
  simp [gDelta, not_le.mpr h1, not_le.mpr h2]

/-- For non-negative integer `a` and `d : ℕ`,
`⌊(a : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (d : ℚ))⌋` equals `((2 * a / d : ℕ) : ℤ)` for even `lam`,
and `((a / d : ℕ) : ℤ)` for odd `lam`. -/
theorem floor_mul_three_add_neg_one_pow (a d lam : ℕ) :
    ⌊(a : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (d : ℚ))⌋ =
      if Odd lam then ((a / d : ℕ) : ℤ) else (((2 * a) / d : ℕ) : ℤ) := by
  rcases Nat.even_or_odd lam with hE | hO
  · simp only [Nat.not_odd_iff_even.mpr hE, ↓reduceIte, hE.neg_one_pow]
    have h4 : ((a : ℚ) * (3 + 1)) / (2 * (d : ℚ)) = (((2 * a : ℕ) : ℚ) / (d : ℕ)) := by
      push_cast; ring
    rw [h4, Rat.floor_natCast_div_natCast]; rfl
  · simp only [hO, ↓reduceIte, hO.neg_one_pow]
    have h2 : ((a : ℚ) * (3 + -1)) / (2 * (d : ℚ)) = ((a : ℚ) / (d : ℕ)) := by
      ring
    rw [h2, Rat.floor_natCast_div_natCast]; rfl

end DimensionFunctions

end Papers.arxiv_2510_02020
