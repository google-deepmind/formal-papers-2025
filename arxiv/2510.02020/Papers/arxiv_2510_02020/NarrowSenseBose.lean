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

public import Papers.arxiv_2510_02020.DimensionDefs
public import Papers.arxiv_2510_02020.IntervalBridges

import Mathlib.Tactic

/-!
# Bose Distance of Narrow-Sense BCH Codes of Length $(q^m - 1) / \lambda$

Formalizes the closed-form Bose distance formulas for narrow-sense BCH codes
$\mathcal{C}_{(q, n, \delta)}$ of length $n = (q^m - 1) / \lambda$ with $\lambda \mid q - 1$ and
designed distance $2 \le \delta \le (q^{\lfloor (2m - 1)/3 \rfloor + 1} - 1) / \lambda$ from
Section 6 of Run Zheng, Nung-Sing Sze, and Zejun Huang, *The dimension and Bose distance of some
BCH codes of length $\frac{q^m-1}{\lambda}$* (`arXiv:2510.02020v2`), under standard Lean axioms.

In Theorem `bosth` (Eq. `(bose1)`), for odd $m = 2h + 1$ with $h = \lfloor m / 2 \rfloor$, the
shift exponent $m - h - r_\delta$ in the first case equals $h - r_\delta + 1$.

* **Main declarations**: `narrowSenseBCHCode_eq_succ_of_dvd`,
  `bchBoseDistance_narrowSense_eq_succ_of_dvd`, `bchBoseDistance_narrowSense_small`, `jBose`,
  `rBose`, `deltaHatOdd`, `deltaHatEven`, `deltaHatEven_of_rBose_eq_zero`,
  `jBose_rBose_bounds_odd`, `jBose_rBose_bounds_even`, `bchBoseDistance_narrowSense_odd` (with
  branch corollaries `_eq_self`, `_eq_div_add_one`, `_eq_div_add_two`),
  `bchBoseDistance_narrowSense_even_r_ne_zero` (with `_ne_eq_self`, `_ne_eq_div_add_one`,
  `_ne_eq_div_add_two`), `bchBoseDistance_narrowSense_even_r_eq_zero` (with `_zero_eq_self`,
  `_zero_eq_div`, `_zero_eq_div_add_one`, `_zero_eq_div_add_two`), and
  `bchBoseDistance_narrowSense_even`.
* **Source correspondence**: Section 6 opening divisibility reduction (`q ∣ δ`, L1233),
  Theorem `th5`, Theorem `bosth` (Eq. `(bose1)`), and Theorem `bosth2` (Eqs. `(64)` and `(65)`).
* **Source notes**: None.
-/

public section

namespace Papers.arxiv_2510_02020

open Finset

/-! ### Divisibility reduction (`q ∣ δ`) and small designed distance -/

section DivisibilityAndSmallDelta

private lemma isCosetLeader_pow_mul_iff {m q lam n a : ℕ} [NeZero n] [NeZero lam]
    (hmul : lam * n = q ^ m - 1) :
    IsCosetLeader (q ^ m - 1) q (lam * a) ↔ IsCosetLeader n q a :=
  hmul ▸ isCosetLeader_mul_iff

private lemma lt_n_of_dvd_of_coprime {q n δ : ℕ} (hq : 1 < q) (hcop : q.Coprime n)
    (hδn : δ ≤ n) (hdvd : q ∣ δ) : δ < n :=
  lt_of_le_of_ne hδn fun heq ↦ by
    have h1 : q ∣ q.gcd n := Nat.dvd_gcd dvd_rfl (heq ▸ hdvd)
    rw [hcop.gcd_eq_one] at h1
    exact Nat.not_lt.mpr (Nat.le_of_dvd Nat.one_pos h1) hq

/-- When `2 ≤ δ ≤ n`, `(Fintype.card F).Coprime n`, and `Fintype.card F ∣ δ`, the narrow-sense BCH
codes of designed distances `δ` and `δ + 1` coincide. -/
theorem narrowSenseBCHCode_eq_succ_of_dvd (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {β : E} (hβ : IsPrimitiveRoot β n) {δ : ℕ}
    (hδ2 : 2 ≤ δ) (hδn : δ ≤ n) (hdvd : Fintype.card F ∣ δ) :
    narrowSenseBCHCode F n β δ = narrowSenseBCHCode F n β (δ + 1) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hδ_lt : δ < n := lt_n_of_dvd_of_coprime hq hcop hδn hdvd
  have hno : ∀ a ∈ Finset.Ico δ (δ + 1), ¬ IsCosetLeader n (Fintype.card F) a := fun a ha ↦ by
    rw [Finset.mem_Ico] at ha
    exact (show a = δ by omega) ▸ not_isCosetLeader_of_dvd hq hcop (by omega) hdvd
  exact (bchCode_eq_iff_genCosetUnion_eq F hβ).mpr
    ((genCosetUnion_one_eq_iff_no_cosetLeader hcop (by omega) (Nat.le_succ δ) hδ_lt).mpr hno)

/-- When `2 ≤ δ ≤ n`, `(Fintype.card F).Coprime n`, and `Fintype.card F ∣ δ`, the narrow-sense BCH
codes at designed distances `δ` and `δ + 1` have equal Bose distance. -/
theorem bchBoseDistance_narrowSense_eq_succ_of_dvd (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {β : E} (hβ : IsPrimitiveRoot β n) {δ : ℕ}
    (hδ2 : 2 ≤ δ) (hδn : δ ≤ n) (hdvd : Fintype.card F ∣ δ) :
    bchBoseDistance F n β δ 1 = bchBoseDistance F n β (δ + 1) 1 := by
  have hδ_lt : δ < n := lt_n_of_dvd_of_coprime Fintype.one_lt_card hcop hδn hdvd
  have hcode : bchCode F n β δ 1 = bchCode F n β (δ + 1) 1 :=
    narrowSenseBCHCode_eq_succ_of_dvd F hcop hβ hδ2 hδn hdvd
  refine le_antisymm
    (bchBoseDistance_le_of_eq hδ2 hδn fun d' hd2 hdn heq ↦
      le_bchBoseDistance_of_eq hd2 hdn (hcode.symm.trans heq))
    (bchBoseDistance_le_of_eq (by omega) hδ_lt fun d' hd2 hdn heq ↦
      le_bchBoseDistance_of_eq hd2 hdn (hcode.trans heq))

/-- For `1 ≤ m`, `1 ≤ lam`, `lam ∣ q - 1`, `n = (q ^ m - 1) / lam`, and designed distance
`2 ≤ δ ≤ (q ^ (m - m / 2) - 1) / lam` with `q ∤ δ` (`q = Fintype.card F`), the Bose distance of
the narrow-sense BCH code `C_{(q, n, δ)}` equals `δ`. -/
theorem bchBoseDistance_narrowSense_small (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n]
    (hm : 1 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ2 : 2 ≤ δ) (hδ_hi : δ ≤ (Fintype.card F ^ (m - m / 2) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) :
    bchBoseDistance F n β δ 1 = δ := by
  let q := Fintype.card F; have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨hn_pos, hmul_n⟩ := pos_and_mul_eq_pow_sub_one hm hlam hdvd hq hn
  let _ : NeZero n := ⟨hn_pos.ne'⟩; let _ : NeZero lam := ⟨by omega⟩
  have hcop : q.Coprime n := (orderOf_of_eq_pow_sub_one_div hm hlam hdvd hq hn).1.symm
  have hnd_mul : ¬ q ∣ lam * δ := not_dvd_mul_of_dvd_sub_one hq hdvd hnd
  have hmul_lt : lam * δ < q ^ (m - m / 2) :=
    (le_div_iff_mul_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd (m - m / 2))).mp hδ_hi
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hδn : δ ≤ n := by simpa [hn] using hδ_hi
    rcases eq_or_lt_of_le hδn with rfl | hδ_lt
    · exact le_antisymm (bchBoseDistance_le_n F δ β δ 1) (le_bchBoseDistance hδ2 le_rfl)
    · have hq_zmod : (q : ZMod n) = 1 := by
        rw [show q = lam * n + 1 by simp only [pow_one] at hmul_n; omega, Nat.cast_add,
          Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, Nat.cast_one]
      have hlead : IsCosetLeader n q δ := isCosetLeader_iff_forall_mem.mpr ⟨hδ_lt, fun x hx ↦ by
        rcases ZMod.mem_cyclotomicCoset.mp hx with ⟨i, rfl⟩
        rw [hq_zmod, one_pow, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hδ_lt]⟩
      exact bchBoseDistance_narrowSense_eq_of_isCosetLeader F hcop hβ hδ2 hlead
  · let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
    have h_lt_qm : lam * δ < q ^ m - 1 := by
      have h1 : q ^ (m - m / 2) ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ q ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
      have h3 := Nat.mul_le_mul_left (q ^ (m - 1)) hq
      rw [← pow_succ, show m - 1 + 1 = m by omega] at h3; omega
    have hlead_mul : IsCosetLeader (q ^ m - 1) q (lam * δ) := by
      rcases Nat.even_or_odd m with hm_even | hm_odd
      · have hmh : m - m / 2 = m / 2 := by rcases hm_even with ⟨k, rfl⟩; omega
        exact (isCosetLeader_iff_not_dvd_even hm_even (by omega) hq (by nlinarith)
          (by rw [hmh] at hmul_lt; omega) h_lt_qm).mpr hnd_mul
      · have hmh : m - m / 2 = m / 2 + 1 := by rcases hm_odd with ⟨k, rfl⟩; omega
        exact (isCosetLeader_iff_not_dvd_odd hm_odd hq (by nlinarith)
          (by rw [hmh] at hmul_lt; omega) h_lt_qm).mpr hnd_mul
    exact bchBoseDistance_narrowSense_eq_of_isCosetLeader F hcop hβ hδ2
      ((isCosetLeader_pow_mul_iff hmul_n).mp hlead_mul)

end DivisibilityAndSmallDelta

/-! ### Bose-distance base-$q$ parameters (`jBose`, `rBose`, `deltaHatOdd`, `deltaHatEven`) -/

section BoseParameters

/-- Base-`q` block offset `jBose m q lam δ = ⌊log_q (lam * δ)⌋ - m / 2` for `lam * δ`. -/
def jBose (m q lam δ : ℕ) : ℕ := logOffset m q (lam * δ)

/-- Definitional unfolding for `jBose`. -/
theorem jBose_def (m q lam δ : ℕ) : jBose m q lam δ = logOffset m q (lam * δ) := by rfl

/-- Minimal index `r ∈ [-(jBose m q lam δ : ℤ) + m % 2, jBose m q lam δ]` at which `lam * δ` has
a positive base-`q` digit at position `m / 2 + r`. -/
def rBose (m q lam δ : ℕ) : ℤ := minPosShift m q (lam * δ)

/-- Definitional unfolding for `rBose`. -/
theorem rBose_def (m q lam δ : ℕ) : rBose m q lam δ = minPosShift m q (lam * δ) := by rfl

/-- Candidate threshold `deltaHatOdd m q lam δ` ($\hat{\delta}$) for odd degree `m`: sum of the
high base-`q` block of `lam * δ` from `h + r` to `h + j` and its shifted mirror from `h - r + 1`
to `h + j`, where `h = m / 2`, `j = jBose m q lam δ`, and `r = rBose m q lam δ`. -/
def deltaHatOdd (m q lam δ : ℕ) : ℕ :=
  let h := m / 2; let j := jBose m q lam δ; let r := rBose m q lam δ
  ∑ ℓ ∈ Finset.Ico ((h : ℤ) + r).toNat (h + j + 1), digit q (lam * δ) ℓ * q ^ ℓ +
    ∑ ℓ ∈ Finset.Ico ((h : ℤ) - r + 1).toNat (h + j + 1),
      digit q (lam * δ) ℓ * q ^ (ℓ - ((h : ℤ) - r + 1).toNat)

/-- Definitional unfolding for `deltaHatOdd`. -/
theorem deltaHatOdd_def (m q lam δ : ℕ) :
    deltaHatOdd m q lam δ =
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) + rBose m q lam δ).toNat
          (m / 2 + jBose m q lam δ + 1), digit q (lam * δ) ℓ * q ^ ℓ +
        ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - rBose m q lam δ + 1).toNat
            (m / 2 + jBose m q lam δ + 1),
          digit q (lam * δ) ℓ *
            q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - rBose m q lam δ + 1).toNat) := by rfl

/-- Candidate threshold `deltaHatEven m q lam δ` ($\hat{\delta}$) for even degree `m`: sum of the
high base-`q` block of `lam * δ` from `h + r` to `h + j` and its shifted mirror from `h - r` to
`h + j`, where `h = m / 2`, `j = jBose m q lam δ`, and `r = rBose m q lam δ`. -/
def deltaHatEven (m q lam δ : ℕ) : ℕ :=
  let h := m / 2; let j := jBose m q lam δ; let r := rBose m q lam δ
  ∑ ℓ ∈ Finset.Ico ((h : ℤ) + r).toNat (h + j + 1), digit q (lam * δ) ℓ * q ^ ℓ +
    ∑ ℓ ∈ Finset.Ico ((h : ℤ) - r).toNat (h + j + 1),
      digit q (lam * δ) ℓ * q ^ (ℓ - ((h : ℤ) - r).toNat)

/-- Definitional unfolding for `deltaHatEven`. -/
theorem deltaHatEven_def (m q lam δ : ℕ) :
    deltaHatEven m q lam δ =
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) + rBose m q lam δ).toNat
          (m / 2 + jBose m q lam δ + 1), digit q (lam * δ) ℓ * q ^ ℓ +
        ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - rBose m q lam δ).toNat
            (m / 2 + jBose m q lam δ + 1),
          digit q (lam * δ) ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - rBose m q lam δ).toNat) := by rfl

/-- Simplification of `deltaHatEven m q lam δ` when `rBose m q lam δ = 0`. -/
theorem deltaHatEven_of_rBose_eq_zero {m q lam δ : ℕ} (hr : rBose m q lam δ = 0) :
    deltaHatEven m q lam δ =
      ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + jBose m q lam δ + 1), digit q (lam * δ) ℓ * q ^ ℓ +
        ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + jBose m q lam δ + 1),
          digit q (lam * δ) ℓ * q ^ (ℓ - m / 2) := by
  rw [deltaHatEven_def, hr, add_zero, sub_zero, Int.toNat_natCast]

/-- Bounds and minimal-digit specification for `jBose` and `rBose` when `m` is odd and
`q ^ (m / 2 + 1) ≤ lam * δ < q ^ ((2 * m - 1) / 3 + 1)`. -/
theorem jBose_rBose_bounds_odd {m q lam δ : ℕ} (hm : Odd m) (hq : 2 ≤ q)
    (hx_lo : q ^ (m / 2 + 1) ≤ lam * δ) (hx_hi : lam * δ < q ^ ((2 * m - 1) / 3 + 1)) :
    1 ≤ jBose m q lam δ ∧ jBose m q lam δ ≤ (2 * m - 1) / 3 - m / 2 ∧
      q ^ (m / 2 + jBose m q lam δ) ≤ lam * δ ∧ lam * δ < q ^ (m / 2 + jBose m q lam δ + 1) ∧
      -(jBose m q lam δ : ℤ) + 1 ≤ rBose m q lam δ ∧ rBose m q lam δ ≤ jBose m q lam δ ∧
      0 < digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + rBose m q lam δ).toNat ∧
      ∀ s : ℤ, -(jBose m q lam δ : ℤ) + 1 ≤ s → s < rBose m q lam δ →
        digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + s).toNat = 0 := by
  have hx0 : q ^ (m / 2) ≤ lam * δ :=
    le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) hx_lo
  have hp : m % 2 = 1 := Nat.odd_iff.mp hm
  have hpz : (m : ℤ) % 2 = 1 := by exact_mod_cast hp
  have hj1 : 1 ≤ logOffset m q (lam * δ) := by
    have hsub := sub_le_logOffset_of_pow_le (m := m) hq hx_lo; omega
  have hj2 : logOffset m q (lam * δ) ≤ (2 * m - 1) / 3 - m / 2 := by
    have hlt := add_logOffset_lt_of_lt_pow hq hx0 hx_hi; omega
  obtain ⟨hlo, hhi⟩ := pow_logOffset_bounds hq hx0
  obtain ⟨hr1, hr2, hr_pos, hr_min⟩ := minPosShift_spec hq hx0 (by omega)
  rw [hpz] at hr1 hr_min; rw [jBose_def, rBose_def]
  exact ⟨hj1, hj2, hlo, hhi, hr1, hr2, hr_pos, hr_min⟩

/-- Bounds and minimal-digit specification for `jBose` and `rBose` when `m` is even and
`q ^ (m / 2) ≤ lam * δ < q ^ ((2 * m - 1) / 3 + 1)`. -/
theorem jBose_rBose_bounds_even {m q lam δ : ℕ} (hm : Even m) (hq : 2 ≤ q)
    (hx_lo : q ^ (m / 2) ≤ lam * δ) (hx_hi : lam * δ < q ^ ((2 * m - 1) / 3 + 1)) :
    jBose m q lam δ ≤ (2 * m - 1) / 3 - m / 2 ∧
      q ^ (m / 2 + jBose m q lam δ) ≤ lam * δ ∧ lam * δ < q ^ (m / 2 + jBose m q lam δ + 1) ∧
      -(jBose m q lam δ : ℤ) ≤ rBose m q lam δ ∧ rBose m q lam δ ≤ jBose m q lam δ ∧
      0 < digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + rBose m q lam δ).toNat ∧
      ∀ s : ℤ, -(jBose m q lam δ : ℤ) ≤ s → s < rBose m q lam δ →
        digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + s).toNat = 0 := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm
  have hpz : (m : ℤ) % 2 = 0 := by exact_mod_cast hp
  have hj2 : logOffset m q (lam * δ) ≤ (2 * m - 1) / 3 - m / 2 := by
    have hlt := add_logOffset_lt_of_lt_pow hq hx_lo hx_hi; omega
  obtain ⟨hlo, hhi⟩ := pow_logOffset_bounds hq hx_lo
  obtain ⟨hr1, hr2, hr_pos, hr_min⟩ := minPosShift_spec hq hx_lo (by omega)
  rw [hpz, add_zero] at hr1 hr_min; rw [jBose_def, rBose_def]
  exact ⟨hj2, hlo, hhi, hr1, hr2, hr_pos, hr_min⟩

end BoseParameters

/-! ### Narrow-sense Bose distance for odd $m \ge 5$ -/

section OddDegreeBose

private lemma bose_range_setup {m q lam n K δ : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hn : n = (q ^ m - 1) / lam) (hK : 1 ≤ K)
    (hδ_lo : (q ^ K - 1) / lam + 1 ≤ δ) (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ q ∣ δ) :
    0 < n ∧ lam * n = q ^ m - 1 ∧ q.Coprime n ∧ ¬ q ∣ lam * δ ∧
      q ^ K ≤ lam * δ ∧ lam * δ < q ^ ((2 * m - 1) / 3 + 1) ∧ 2 ≤ δ := by
  obtain ⟨hn_pos, hmul_n⟩ := pos_and_mul_eq_pow_sub_one hm hlam hdvd hq hn
  have hcop : q.Coprime n := (orderOf_of_eq_pow_sub_one_div hm hlam hdvd hq hn).1.symm
  have hx_lo : q ^ K ≤ lam * δ := not_lt.mp <|
    mt (le_div_iff_mul_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd K)).mpr (by omega)
  have hx_hi : lam * δ < q ^ ((2 * m - 1) / 3 + 1) :=
    (le_div_iff_mul_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd ((2 * m - 1) / 3 + 1))).mp hδ_hi
  have hδ2 : 2 ≤ δ := by
    have hlam_lt : lam < q := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hq_pow : q ≤ q ^ K := Nat.le_self_pow (by omega) q
    by_contra hlt; have : lam * δ ≤ lam := by nlinarith
    omega
  exact ⟨hn_pos, hmul_n, hcop, not_dvd_mul_of_dvd_sub_one hq hdvd hnd, hx_lo, hx_hi, hδ2⟩

private lemma bchBoseDistance_cand_step (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ dHat : ℕ}
    [NeZero n] [NeZero lam]
    (hcop : (Fintype.card F).Coprime n) (hmul_n : lam * n = Fintype.card F ^ m - 1)
    {β : E} (hβ : IsPrimitiveRoot β n) (hδ2 : 2 ≤ δ) (h_le_hat : lam * δ ≤ dHat)
    (hno_mul : ∀ b, lam * δ ≤ b → b ≤ lam * (dHat / lam) →
      ¬ IsCosetLeader (Fintype.card F ^ m - 1) (Fintype.card F) b)
    (hcand1 : ¬ Fintype.card F ∣ lam * (dHat / lam + 1) →
      IsCosetLeader (Fintype.card F ^ m - 1) (Fintype.card F) (lam * (dHat / lam + 1)))
    (hcand2 : Fintype.card F ∣ lam * (dHat / lam + 1) →
      ¬ IsCosetLeader (Fintype.card F ^ m - 1) (Fintype.card F) (lam * (dHat / lam + 1)) ∧
        IsCosetLeader (Fintype.card F ^ m - 1) (Fintype.card F) (lam * (dHat / lam + 1) + lam))
    {P : Prop} [Decidable P] (hdvd_iff : Fintype.card F ∣ lam * (dHat / lam + 1) ↔ P) :
    bchBoseDistance F n β δ 1 = if ¬ P then dHat / lam + 1 else dHat / lam + 2 := by
  have hlam : 0 < lam := NeZero.pos lam
  have hδ_le : δ ≤ dHat / lam := (Nat.le_div_iff_mul_le hlam).mpr (mul_comm δ lam ▸ h_le_hat)
  have hno_base : ∀ a ∈ Finset.Ico δ (dHat / lam + 1),
      ¬ IsCosetLeader n (Fintype.card F) a := fun a ha hlead ↦ by
    rw [Finset.mem_Ico] at ha
    exact hno_mul (lam * a) (Nat.mul_le_mul_left lam ha.1)
      (Nat.mul_le_mul_left lam (by omega)) ((isCosetLeader_pow_mul_iff hmul_n).mpr hlead)
  by_cases hP : P
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hP h]
    obtain ⟨hnot1_mul, hlead2_mul⟩ := hcand2 (hdvd_iff.mpr hP)
    rw [show lam * (dHat / lam + 1) + lam = lam * (dHat / lam + 2) by ring] at hlead2_mul
    have hnot1 : ¬ IsCosetLeader n (Fintype.card F) (dHat / lam + 1) :=
      fun h ↦ hnot1_mul ((isCosetLeader_pow_mul_iff hmul_n).mpr h)
    have hlead2 : IsCosetLeader n (Fintype.card F) (dHat / lam + 2) :=
      (isCosetLeader_pow_mul_iff hmul_n).mp hlead2_mul
    refine bchBoseDistance_narrowSense_eq F hcop hβ hδ2 (by omega) hlead2 fun a ha ↦ ?_
    rw [Finset.mem_Ico] at ha
    rcases eq_or_lt_of_le (show a ≤ dHat / lam + 1 by omega) with rfl | hlt
    · exact hnot1
    · exact hno_base a (Finset.mem_Ico.mpr ⟨ha.1, hlt⟩)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h (not_not.mpr hP)]
    have hlead1 : IsCosetLeader n (Fintype.card F) (dHat / lam + 1) :=
      (isCosetLeader_pow_mul_iff hmul_n).mp (hcand1 (mt hdvd_iff.mp hP))
    exact bchBoseDistance_narrowSense_eq F hcop hβ hδ2 (by omega) hlead1 hno_base

/-- Closed-form Bose distance of the narrow-sense BCH code `C_{(q, n, δ)}` of length
`n = (q ^ m - 1) / lam` for odd `m ≥ 5`, `1 ≤ lam`, `lam ∣ q - 1`, and designed distance
`(q ^ (m / 2 + 1) - 1) / lam + 1 ≤ δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam` with `q ∤ δ`
(`q = Fintype.card F`). -/
theorem bchBoseDistance_narrowSense_odd (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n]
    (hm : Odd m) (hm5 : 5 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_lo : (Fintype.card F ^ (m / 2 + 1) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) :
    bchBoseDistance F n β δ 1 =
      let q := Fintype.card F; let h := m / 2
      let j := jBose m q lam δ; let r := rBose m q lam δ; let dHat := deltaHatOdd m q lam δ
      if ∑ ℓ ∈ Finset.Ico ((h : ℤ) - r + 1).toNat (h + j + 1),
          digit q (lam * δ) ℓ * q ^ (ℓ - ((h : ℤ) - r + 1).toNat) <
        ∑ ℓ ∈ Finset.range (h - j + 1), digit q (lam * δ) ℓ * q ^ ℓ then δ
      else if (digit q (lam * δ) ((h : ℤ) - r + 1).toNat : ℤ) + lam - q ≠ (dHat : ℤ) % lam then
        dHat / lam + 1
      else dHat / lam + 2 := by
  dsimp only
  set q := Fintype.card F; have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨hn_pos, hmul_n, hcop, hnd_mul, hx_lo1, hx_hi1, hδ2⟩ :=
    bose_range_setup hm.pos hq hlam hdvd hn (by omega) hδ_lo hδ_hi hnd
  let _ : NeZero n := ⟨hn_pos.ne'⟩; let _ : NeZero lam := ⟨by omega⟩
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm.pos hq).ne'⟩
  obtain ⟨hj1, hj2, hx_lo, hx_hi, hr1, hr2, hr_pos, hr_min⟩ :=
    jBose_rBose_bounds_odd hm hq hx_lo1 hx_hi1
  by_cases hgt :
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - rBose m q lam δ + 1).toNat
          (m / 2 + jBose m q lam δ + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - rBose m q lam δ + 1).toNat) <
      ∑ ℓ ∈ Finset.range (m / 2 - jBose m q lam δ + 1), digit q (lam * δ) ℓ * q ^ ℓ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    have hlead := isCosetLeader_of_gt_odd hm hm5 hq hj1 hj2 hr1 hr2 hx_lo hx_hi hnd_mul
      hr_pos hr_min hgt
    exact bchBoseDistance_narrowSense_eq_of_isCosetLeader F hcop hβ hδ2
      ((isCosetLeader_pow_mul_iff hmul_n).mp hlead.1)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
    have hno_Icc := not_isCosetLeader_Icc_odd hm hm5 hq hj1 hj2 hr1 hr2 hx_lo hx_hi hr_pos hr_min
      (not_lt.mp hgt)
    dsimp only at hno_Icc; rw [← deltaHatOdd_def] at hno_Icc
    have hdvd_iff := dvd_q_cand_iff_odd hm hm5 hq hlam hdvd hj2 hr1 hr2 hx_lo hx_hi hr_min
    dsimp only at hdvd_iff; rw [← deltaHatOdd_def] at hdvd_iff
    have hcand := isCosetLeader_cand_odd hm hm5 hq hlam hdvd hj1 hj2 hr1 hr2 hx_lo hx_hi hr_pos
      hr_min
    dsimp only at hcand; rw [← deltaHatOdd_def] at hcand
    exact bchBoseDistance_cand_step F hcop hmul_n hβ hδ2 hno_Icc.1
      (fun b hb1 hb2 ↦ hno_Icc.2 b (Finset.mem_Icc.mpr ⟨hb1, hb2.trans (Nat.mul_div_le _ _)⟩))
      (fun h ↦ (hcand.1 h).1) (fun h ↦ ⟨(hcand.2 h).1, (hcand.2 h).2.1⟩) hdvd_iff

/-- First branch of the odd-degree narrow-sense Bose distance formula: when the low-digit sum
strictly exceeds the shifted upper-digit sum, the Bose distance equals `δ`. -/
theorem bchBoseDistance_narrowSense_odd_eq_self (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Odd m) (hm5 : 5 ≤ m)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1) (hn : n = (Fintype.card F ^ m - 1) / lam)
    {β : E} (hβ : IsPrimitiveRoot β n) (hδ_lo : (Fintype.card F ^ (m / 2 + 1) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ)
    (hgt : ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ + 1).toNat
          (m / 2 + jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^
          (ℓ - (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ + 1).toNat) <
      ∑ ℓ ∈ Finset.range (m / 2 - jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ ℓ) :
    bchBoseDistance F n β δ 1 = δ := by
  rw [bchBoseDistance_narrowSense_odd F hm hm5 hlam hdvd hn hβ hδ_lo hδ_hi hnd]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd hgt h

/-- Second branch for odd `m`: when the low-digit sum is at most the shifted upper-digit sum and
the boundary digit congruence fails, the Bose distance equals `deltaHatOdd / lam + 1`. -/
theorem bchBoseDistance_narrowSense_odd_eq_div_add_one (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Odd m)
    (hm5 : 5 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_lo : (Fintype.card F ^ (m / 2 + 1) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ)
    (hle : ∑ ℓ ∈ Finset.range (m / 2 - jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ ℓ ≤
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ + 1).toNat
          (m / 2 + jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^
          (ℓ - (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ + 1).toNat))
    (hne : (digit (Fintype.card F) (lam * δ)
        (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ + 1).toNat : ℤ) + lam -
        Fintype.card F ≠ (deltaHatOdd m (Fintype.card F) lam δ : ℤ) % lam) :
    bchBoseDistance F n β δ 1 = deltaHatOdd m (Fintype.card F) lam δ / lam + 1 := by
  rw [bchBoseDistance_narrowSense_odd F hm hm5 hlam hdvd hn hβ hδ_lo hδ_hi hnd]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle),
    ite_eq_left_iff.mpr fun h ↦ absurd hne h]

/-- Third branch for odd `m`: when the low-digit sum is at most the shifted upper-digit sum and
the boundary digit congruence holds, the Bose distance equals `deltaHatOdd / lam + 2`. -/
theorem bchBoseDistance_narrowSense_odd_eq_div_add_two (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Odd m)
    (hm5 : 5 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_lo : (Fintype.card F ^ (m / 2 + 1) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ)
    (hle : ∑ ℓ ∈ Finset.range (m / 2 - jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ ℓ ≤
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ + 1).toNat
          (m / 2 + jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^
          (ℓ - (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ + 1).toNat))
    (heq : (digit (Fintype.card F) (lam * δ)
        (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ + 1).toNat : ℤ) + lam -
        Fintype.card F = (deltaHatOdd m (Fintype.card F) lam δ : ℤ) % lam) :
    bchBoseDistance F n β δ 1 = deltaHatOdd m (Fintype.card F) lam δ / lam + 2 := by
  rw [bchBoseDistance_narrowSense_odd F hm hm5 hlam hdvd hn hβ hδ_lo hδ_hi hnd]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle),
    ite_eq_right_iff.mpr fun h ↦ absurd heq h]

end OddDegreeBose

/-! ### Narrow-sense Bose distance for even $m \ge 4$ (`rBose ≠ 0` and `rBose = 0`) -/

section EvenDegreeBose

/-- Closed-form Bose distance of the narrow-sense BCH code `C_{(q, n, δ)}` of length
`n = (q ^ m - 1) / lam` for even `m ≥ 4`, `1 ≤ lam`, `lam ∣ q - 1`, and designed distance
`(q ^ (m / 2) - 1) / lam + 1 ≤ δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam` with `q ∤ δ` and
`rBose m q lam δ ≠ 0` (`q = Fintype.card F`). -/
theorem bchBoseDistance_narrowSense_even_r_ne_zero (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n]
    (hm : Even m) (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_lo : (Fintype.card F ^ (m / 2) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) (hr : rBose m (Fintype.card F) lam δ ≠ 0) :
    bchBoseDistance F n β δ 1 =
      let q := Fintype.card F; let h := m / 2
      let j := jBose m q lam δ; let r := rBose m q lam δ; let dHat := deltaHatEven m q lam δ
      if ∑ ℓ ∈ Finset.Ico ((h : ℤ) - r).toNat (h + j + 1),
          digit q (lam * δ) ℓ * q ^ (ℓ - ((h : ℤ) - r).toNat) <
        ∑ ℓ ∈ Finset.range (h - j), digit q (lam * δ) ℓ * q ^ ℓ then δ
      else if (digit q (lam * δ) ((h : ℤ) - r).toNat : ℤ) + lam - q ≠ (dHat : ℤ) % lam then
        dHat / lam + 1
      else dHat / lam + 2 := by
  dsimp only
  set q := Fintype.card F; have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨hn_pos, hmul_n, hcop, hnd_mul, hx_lo0, hx_hi1, hδ2⟩ :=
    bose_range_setup (by omega) hq hlam hdvd hn (by omega) hδ_lo hδ_hi hnd
  let _ : NeZero n := ⟨hn_pos.ne'⟩; let _ : NeZero lam := ⟨by omega⟩
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  obtain ⟨hj2, hx_lo, hx_hi, hr1, hr2, hr_pos, hr_min⟩ :=
    jBose_rBose_bounds_even hm hq hx_lo0 hx_hi1
  by_cases hgt :
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - rBose m q lam δ).toNat
          (m / 2 + jBose m q lam δ + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - rBose m q lam δ).toNat) <
      ∑ ℓ ∈ Finset.range (m / 2 - jBose m q lam δ), digit q (lam * δ) ℓ * q ^ ℓ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    have hlead := isCosetLeader_of_gt_even hm hm4 hq hj2 hr1 hr2 hx_lo hx_hi hnd_mul
      hr_pos hr_min hgt
    exact bchBoseDistance_narrowSense_eq_of_isCosetLeader F hcop hβ hδ2
      ((isCosetLeader_pow_mul_iff hmul_n).mp hlead.1)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
    have hno_Icc := not_isCosetLeader_Icc_even_ne hm hm4 hq hj2 hr1 hr2 hr hx_lo hx_hi hr_pos
      hr_min (not_lt.mp hgt)
    dsimp only at hno_Icc; rw [← deltaHatEven_def] at hno_Icc
    have hdvd_iff := dvd_q_cand_iff_even hm hm4 hq hlam hdvd hj2 hr1 hr2 hx_lo hx_hi hr_min
    dsimp only at hdvd_iff; rw [← deltaHatEven_def] at hdvd_iff
    have hcand := isCosetLeader_cand_even_ne hm hm4 hq hlam hdvd hj2 hr1 hr2 hx_lo hx_hi hr_pos
      hr_min
    dsimp only at hcand; rw [← deltaHatEven_def] at hcand
    exact bchBoseDistance_cand_step F hcop hmul_n hβ hδ2 hno_Icc.1
      (fun b hb1 hb2 ↦ hno_Icc.2 b (Finset.mem_Icc.mpr ⟨hb1, hb2.trans (Nat.mul_div_le _ _)⟩))
      (fun h ↦ (hcand.1 h).1) (fun h ↦ ⟨(hcand.2 h).1, (hcand.2 h).2.1⟩) hdvd_iff

/-- First branch for even `m` and `rBose ≠ 0`: when the low-digit sum strictly exceeds the shifted
upper-digit sum, the Bose distance equals `δ`. -/
theorem bchBoseDistance_narrowSense_even_ne_eq_self (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Even m) (hm4 : 4 ≤ m)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1) (hn : n = (Fintype.card F ^ m - 1) / lam)
    {β : E} (hβ : IsPrimitiveRoot β n) (hδ_lo : (Fintype.card F ^ (m / 2) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) (hr : rBose m (Fintype.card F) lam δ ≠ 0)
    (hgt : ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ).toNat
          (m / 2 + jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^
          (ℓ - (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ).toNat) <
      ∑ ℓ ∈ Finset.range (m / 2 - jBose m (Fintype.card F) lam δ),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ ℓ) :
    bchBoseDistance F n β δ 1 = δ := by
  rw [bchBoseDistance_narrowSense_even_r_ne_zero F hm hm4 hlam hdvd hn hβ hδ_lo hδ_hi hnd hr]
  dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hgt h

/-- Second branch for even `m` and `rBose ≠ 0`: when the low-digit sum is at most the shifted
upper-digit sum and the digit congruence fails, the Bose distance is `deltaHatEven / lam + 1`. -/
theorem bchBoseDistance_narrowSense_even_ne_eq_div_add_one (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Even m)
    (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_lo : (Fintype.card F ^ (m / 2) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) (hr : rBose m (Fintype.card F) lam δ ≠ 0)
    (hle : ∑ ℓ ∈ Finset.range (m / 2 - jBose m (Fintype.card F) lam δ),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ ℓ ≤
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ).toNat
          (m / 2 + jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^
          (ℓ - (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ).toNat))
    (hne : (digit (Fintype.card F) (lam * δ)
        (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ).toNat : ℤ) + lam -
        Fintype.card F ≠ (deltaHatEven m (Fintype.card F) lam δ : ℤ) % lam) :
    bchBoseDistance F n β δ 1 = deltaHatEven m (Fintype.card F) lam δ / lam + 1 := by
  rw [bchBoseDistance_narrowSense_even_r_ne_zero F hm hm4 hlam hdvd hn hβ hδ_lo hδ_hi hnd hr]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle),
    ite_eq_left_iff.mpr fun h ↦ absurd hne h]

/-- Third branch for even `m` and `rBose ≠ 0`: when the low-digit sum is at most the shifted
upper-digit sum and the digit congruence holds, the Bose distance is `deltaHatEven / lam + 2`. -/
theorem bchBoseDistance_narrowSense_even_ne_eq_div_add_two (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Even m)
    (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_lo : (Fintype.card F ^ (m / 2) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) (hr : rBose m (Fintype.card F) lam δ ≠ 0)
    (hle : ∑ ℓ ∈ Finset.range (m / 2 - jBose m (Fintype.card F) lam δ),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ ℓ ≤
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ).toNat
          (m / 2 + jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^
          (ℓ - (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ).toNat))
    (heq : (digit (Fintype.card F) (lam * δ)
        (((m / 2 : ℕ) : ℤ) - rBose m (Fintype.card F) lam δ).toNat : ℤ) + lam -
        Fintype.card F = (deltaHatEven m (Fintype.card F) lam δ : ℤ) % lam) :
    bchBoseDistance F n β δ 1 = deltaHatEven m (Fintype.card F) lam δ / lam + 2 := by
  rw [bchBoseDistance_narrowSense_even_r_ne_zero F hm hm4 hlam hdvd hn hβ hδ_lo hδ_hi hnd hr]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle),
    ite_eq_right_iff.mpr fun h ↦ absurd heq h]

/-- Closed-form Bose distance of the narrow-sense BCH code `C_{(q, n, δ)}` of length
`n = (q ^ m - 1) / lam` for even `m ≥ 4`, `1 ≤ lam`, `lam ∣ q - 1`, and designed distance
`(q ^ (m / 2) - 1) / lam + 1 ≤ δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam` with `q ∤ δ` and
`rBose m q lam δ = 0` (`q = Fintype.card F`). -/
theorem bchBoseDistance_narrowSense_even_r_eq_zero (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n]
    (hm : Even m) (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_lo : (Fintype.card F ^ (m / 2) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) (hr : rBose m (Fintype.card F) lam δ = 0) :
    bchBoseDistance F n β δ 1 =
      let q := Fintype.card F; let h := m / 2
      let j := jBose m q lam δ; let dHat := deltaHatEven m q lam δ
      if ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q (lam * δ) ℓ * q ^ (ℓ - h) ≤
        ∑ ℓ ∈ Finset.range (h - j), digit q (lam * δ) ℓ * q ^ ℓ then δ
      else if lam ∣ dHat then dHat / lam
      else if (digit q (lam * δ) h : ℤ) + lam - q ≠ (dHat : ℤ) % lam then dHat / lam + 1
      else dHat / lam + 2 := by
  dsimp only
  set q := Fintype.card F; have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨hn_pos, hmul_n, hcop, hnd_mul, hx_lo0, hx_hi1, hδ2⟩ :=
    bose_range_setup (by omega) hq hlam hdvd hn (by omega) hδ_lo hδ_hi hnd
  let _ : NeZero n := ⟨hn_pos.ne'⟩; let _ : NeZero lam := ⟨by omega⟩
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  obtain ⟨hj2, hx_lo, hx_hi, _, _, hr_pos, hr_min⟩ :=
    jBose_rBose_bounds_even hm hq hx_lo0 hx_hi1
  have hr_pos0 : 0 < digit q (lam * δ) (m / 2) := by
    rw [hr, add_zero, Int.toNat_natCast] at hr_pos; exact hr_pos
  have hr_min0 : ∀ s : ℤ, -(jBose m q lam δ : ℤ) ≤ s → s < 0 →
      digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + s).toNat = 0 := by
    rw [hr] at hr_min; exact hr_min
  have hdHat_eq := deltaHatEven_of_rBose_eq_zero hr
  by_cases hge :
      ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + jBose m q lam δ + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - m / 2) ≤
      ∑ ℓ ∈ Finset.range (m / 2 - jBose m q lam δ), digit q (lam * δ) ℓ * q ^ ℓ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h]
    exact bchBoseDistance_narrowSense_eq_of_isCosetLeader F hcop hβ hδ2
      ((isCosetLeader_pow_mul_iff hmul_n).mp
        (isCosetLeader_of_ge_even hm hm4 hq hj2 hx_lo hx_hi hnd_mul hr_pos0 hr_min0 hge))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge]
    have hno_Ico := not_isCosetLeader_Ico_even_zero hm hm4 hq hj2 hx_lo hx_hi hr_pos0 hr_min0
      (not_le.mp hge)
    dsimp only at hno_Ico; rw [← hdHat_eq] at hno_Ico
    by_cases hdvd_hat : lam ∣ deltaHatEven m q lam δ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd_hat h]
      have hmul_div : lam * (deltaHatEven m q lam δ / lam) = deltaHatEven m q lam δ :=
        Nat.mul_div_cancel' hdvd_hat
      have hH := (mem_H_set_deltaHat_even_zero hm hm4 hq hj2 hx_lo hx_hi hr_pos0).2
      rw [← hdHat_eq, ← hmul_div] at hH
      have hlead_div : IsCosetLeader n q (deltaHatEven m q lam δ / lam) :=
        (isCosetLeader_pow_mul_iff hmul_n).mp hH
      have hδ_lt : δ < deltaHatEven m q lam δ / lam :=
        Nat.lt_of_mul_lt_mul_left (hmul_div.symm ▸ hno_Ico.1)
      refine bchBoseDistance_narrowSense_eq F hcop hβ hδ2 hδ_lt.le hlead_div fun a ha hl ↦ ?_
      rw [Finset.mem_Ico] at ha
      exact hno_Ico.2 (lam * a) (Finset.mem_Ico.mpr ⟨Nat.mul_le_mul_left lam ha.1,
        hmul_div ▸ (Nat.mul_lt_mul_left hlam).mpr ha.2⟩)
        ((isCosetLeader_pow_mul_iff hmul_n).mpr hl)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd_hat]
      have hmul_div_lt : lam * (deltaHatEven m q lam δ / lam) < deltaHatEven m q lam δ := by
        have h1 := Nat.div_add_mod (deltaHatEven m q lam δ) lam
        have h2 : deltaHatEven m q lam δ % lam ≠ 0 :=
          fun h0 ↦ hdvd_hat (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hdvd_iff := dvd_q_cand_iff_even hm hm4 hq hlam hdvd hj2
        (by omega : -(jBose m q lam δ : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ jBose m q lam δ)
        hx_lo hx_hi hr_min0
      dsimp only at hdvd_iff
      rw [add_zero, sub_zero, Int.toNat_natCast, ← hdHat_eq] at hdvd_iff
      have hcand := isCosetLeader_cand_even_zero hm hm4 hq hlam hdvd hj2 hx_lo hx_hi
        hr_pos0 hr_min0
      dsimp only at hcand; rw [← hdHat_eq] at hcand
      exact bchBoseDistance_cand_step F hcop hmul_n hβ hδ2 hno_Ico.1.le
        (fun b hb1 hb2 ↦ hno_Ico.2 b (Finset.mem_Ico.mpr ⟨hb1, lt_of_le_of_lt hb2 hmul_div_lt⟩))
        (fun h ↦ (hcand.1 h).1) (fun h ↦ ⟨(hcand.2 h).1, (hcand.2 h).2.1⟩) hdvd_iff

/-- First branch for even `m` and `rBose = 0`: when the low-digit sum is at least the shifted
upper-digit sum, the Bose distance equals `δ`. -/
theorem bchBoseDistance_narrowSense_even_zero_eq_self (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Even m)
    (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_lo : (Fintype.card F ^ (m / 2) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) (hr : rBose m (Fintype.card F) lam δ = 0)
    (hge : ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ (ℓ - m / 2) ≤
      ∑ ℓ ∈ Finset.range (m / 2 - jBose m (Fintype.card F) lam δ),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ ℓ) :
    bchBoseDistance F n β δ 1 = δ := by
  rw [bchBoseDistance_narrowSense_even_r_eq_zero F hm hm4 hlam hdvd hn hβ hδ_lo hδ_hi hnd hr]
  dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hge h

/-- Second branch for even `m` and `rBose = 0`: under strict upper dominance and
`lam ∣ deltaHatEven`, the Bose distance equals `deltaHatEven / lam`. -/
theorem bchBoseDistance_narrowSense_even_zero_eq_div (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Even m) (hm4 : 4 ≤ m)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1) (hn : n = (Fintype.card F ^ m - 1) / lam)
    {β : E} (hβ : IsPrimitiveRoot β n) (hδ_lo : (Fintype.card F ^ (m / 2) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) (hr : rBose m (Fintype.card F) lam δ = 0)
    (hlt : ∑ ℓ ∈ Finset.range (m / 2 - jBose m (Fintype.card F) lam δ),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ ℓ <
      ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ (ℓ - m / 2))
    (hdvd_hat : lam ∣ deltaHatEven m (Fintype.card F) lam δ) :
    bchBoseDistance F n β δ 1 = deltaHatEven m (Fintype.card F) lam δ / lam := by
  rw [bchBoseDistance_narrowSense_even_r_eq_zero F hm hm4 hlam hdvd hn hβ hδ_lo hδ_hi hnd hr]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt),
    ite_eq_left_iff.mpr fun h ↦ absurd hdvd_hat h]

/-- Third branch for even `m` and `rBose = 0`: under strict upper dominance, `lam ∤ deltaHatEven`,
and failing digit congruence, the Bose distance equals `deltaHatEven / lam + 1`. -/
theorem bchBoseDistance_narrowSense_even_zero_eq_div_add_one (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Even m)
    (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_lo : (Fintype.card F ^ (m / 2) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) (hr : rBose m (Fintype.card F) lam δ = 0)
    (hlt : ∑ ℓ ∈ Finset.range (m / 2 - jBose m (Fintype.card F) lam δ),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ ℓ <
      ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ (ℓ - m / 2))
    (hndvd_hat : ¬ lam ∣ deltaHatEven m (Fintype.card F) lam δ)
    (hne : (digit (Fintype.card F) (lam * δ) (m / 2) : ℤ) + lam - Fintype.card F ≠
      (deltaHatEven m (Fintype.card F) lam δ : ℤ) % lam) :
    bchBoseDistance F n β δ 1 = deltaHatEven m (Fintype.card F) lam δ / lam + 1 := by
  rw [bchBoseDistance_narrowSense_even_r_eq_zero F hm hm4 hlam hdvd hn hβ hδ_lo hδ_hi hnd hr]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt),
    ite_eq_right_iff.mpr fun h ↦ absurd h hndvd_hat, ite_eq_left_iff.mpr fun h ↦ absurd hne h]

/-- Fourth branch for even `m` and `rBose = 0`: under strict upper dominance,
`lam ∤ deltaHatEven`, and matching congruence, the Bose distance is `deltaHatEven / lam + 2`. -/
theorem bchBoseDistance_narrowSense_even_zero_eq_div_add_two (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n] (hm : Even m)
    (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_lo : (Fintype.card F ^ (m / 2) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) (hr : rBose m (Fintype.card F) lam δ = 0)
    (hlt : ∑ ℓ ∈ Finset.range (m / 2 - jBose m (Fintype.card F) lam δ),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ ℓ <
      ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + jBose m (Fintype.card F) lam δ + 1),
        digit (Fintype.card F) (lam * δ) ℓ * Fintype.card F ^ (ℓ - m / 2))
    (hndvd_hat : ¬ lam ∣ deltaHatEven m (Fintype.card F) lam δ)
    (heq : (digit (Fintype.card F) (lam * δ) (m / 2) : ℤ) + lam - Fintype.card F =
      (deltaHatEven m (Fintype.card F) lam δ : ℤ) % lam) :
    bchBoseDistance F n β δ 1 = deltaHatEven m (Fintype.card F) lam δ / lam + 2 := by
  rw [bchBoseDistance_narrowSense_even_r_eq_zero F hm hm4 hlam hdvd hn hβ hδ_lo hδ_hi hnd hr]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt),
    ite_eq_right_iff.mpr fun h ↦ absurd h hndvd_hat, ite_eq_right_iff.mpr fun h ↦ absurd heq h]

/-- Unified closed-form Bose distance of the narrow-sense BCH code `C_{(q, n, δ)}` of length
`n = (q ^ m - 1) / lam` for even `m ≥ 4`, `1 ≤ lam`, `lam ∣ q - 1`, and designed distance
`(q ^ (m / 2) - 1) / lam + 1 ≤ δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam` with `q ∤ δ`
(`q = Fintype.card F`), combining the `rBose ≠ 0` and `rBose = 0` regimes. -/
theorem bchBoseDistance_narrowSense_even (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n δ : ℕ} [NeZero n]
    (hm : Even m) (hm4 : 4 ≤ m) (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1)
    (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E} (hβ : IsPrimitiveRoot β n)
    (hδ_lo : (Fintype.card F ^ (m / 2) - 1) / lam + 1 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hnd : ¬ Fintype.card F ∣ δ) :
    bchBoseDistance F n β δ 1 =
      let q := Fintype.card F; let h := m / 2
      let j := jBose m q lam δ; let r := rBose m q lam δ; let dHat := deltaHatEven m q lam δ
      if r ≠ 0 then
        if ∑ ℓ ∈ Finset.Ico ((h : ℤ) - r).toNat (h + j + 1),
            digit q (lam * δ) ℓ * q ^ (ℓ - ((h : ℤ) - r).toNat) <
          ∑ ℓ ∈ Finset.range (h - j), digit q (lam * δ) ℓ * q ^ ℓ then δ
        else if (digit q (lam * δ) ((h : ℤ) - r).toNat : ℤ) + lam - q ≠ (dHat : ℤ) % lam then
          dHat / lam + 1
        else dHat / lam + 2
      else
        if ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q (lam * δ) ℓ * q ^ (ℓ - h) ≤
          ∑ ℓ ∈ Finset.range (h - j), digit q (lam * δ) ℓ * q ^ ℓ then δ
        else if lam ∣ dHat then dHat / lam
        else if (digit q (lam * δ) h : ℤ) + lam - q ≠ (dHat : ℤ) % lam then dHat / lam + 1
        else dHat / lam + 2 := by
  dsimp only
  by_cases hr : rBose m (Fintype.card F) lam δ = 0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hr h,
      bchBoseDistance_narrowSense_even_r_eq_zero F hm hm4 hlam hdvd hn hβ hδ_lo hδ_hi hnd hr]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h,
      bchBoseDistance_narrowSense_even_r_ne_zero F hm hm4 hlam hdvd hn hβ hδ_lo hδ_hi hnd hr]

end EvenDegreeBose

end Papers.arxiv_2510_02020
