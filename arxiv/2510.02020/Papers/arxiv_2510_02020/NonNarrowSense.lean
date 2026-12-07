module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Nung-Sing Sze, Zejun Huang, "The
   dimension and Bose distance of some BCH codes of length $\frac{q^{m}-1}λ$", arXiv:2510.02020
   (v2), https://arxiv.org/abs/2510.02020. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.InformationTheory.LocallyRepairableCode.CyclicBCH
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2510_02020.DimensionDefs
public import Papers.arxiv_2510_02020.IntervalBridges

import Mathlib.Tactic

/-!
# Non-Narrow-Sense BCH Codes and Linear-Code Distance Optimality

Formalizes the BCH minimum-distance bridge, linear-code optimality predicates and sphere-packing
distance-optimality criterion, and the dimension and Bose-distance formulas and code families for
non-narrow-sense BCH codes of length $n = (q^m - 1)/\lambda$ from Run Zheng, Nung-Sing Sze, and
Zejun Huang, *The dimension and Bose distance of some BCH codes of length $\frac{q^m-1}{\lambda}$*
(`arXiv:2510.02020v2`), under standard Lean axioms.

* **Main declarations**: `bch_le_hammingMinDist`, `bchBoseDistance_le_hammingMinDist`,
  `IsDistanceOptimalLinearCode`, `IsDimensionOptimalLinearCode`, `IsOptimalLinearCode`,
  `not_exists_linearCode_three_le_hammingMinDist`,
  `isDistanceOptimalLinearCode_of_hammingMinDist_eq_two`,
  `isOptimalLinearCode_repetitionCode_fin_three_zmod_two`, `jOffset`, `rOffset`, `lowSumOffset`,
  `qVal`, `stripQ`, `stripQ_isCosetLeader_and_card`, `finrank_bchCode_nonNarrowSense`,
  `bchBoseDistance_nonNarrowSense`, `bchBoseDistance_nonNarrowSense_of_dvd`,
  `counterexample_nonNarrowSense_boseDistance_floor`,
  `exists_counterexample_nonNarrowSense_boseDistance`, `example_nonNarrowSense_ternary_80`,
  `example_nonNarrowSense_quaternary_255`.
* **Source correspondence**: Section 6 optimality (L1349); Section 8 Theorem, Examples 1–2, and
  Hamming-bound optimality (L1769–1780).
* **Source notes**: Section 8 of `arXiv:2510.02020v2` bounds $a$ using $\lceil S/\lambda \rceil$
  (L1712, $S = \sum_{\ell < h - j_b} b_\ell q^\ell$) before writing $\lfloor S/\lambda \rfloor$
  (L1680, L1716). Equation `\label{baobao}` holds on the floor range
  (`finrank_bchCode_nonNarrowSense`), while `\label{baobao2}` fails at the floor endpoint for
  $(q, m, \lambda, n, b, \delta) = (4, 4, 3, 85, 6, 6)$ where $11 \equiv 6 \cdot 4^2 \pmod{85}$
  gives $d_B = 7 \ne 6$ (`counterexample_nonNarrowSense_boseDistance_floor`); ceiling restoration
  is proved in `bchBoseDistance_nonNarrowSense` (`bchBoseDistance_nonNarrowSense_of_dvd`). -/

public section

namespace Papers.arxiv_2510_02020

open Finset Polynomial

/-! ### BCH minimum-distance bridge and linear-code optimality -/

/-- Nonzero BCH codes have minimum Hamming distance at least their designed distance `δ`. -/
theorem bch_le_hammingMinDist {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {δ b : ℕ}
    (hne : bchCode F n β δ b ≠ ⊥) : δ ≤ (bchCode F n β δ b : Set (Fin n → F)).hammingMinDist :=
  Coding.bch_le_hammingMinDist_bchCode F hβ hne

/-- Nonzero BCH codes with `2 ≤ δ ≤ n` have minimum Hamming distance at least their Bose
distance. -/
theorem bchBoseDistance_le_hammingMinDist {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {δ b : ℕ}
    (hδ2 : 2 ≤ δ) (hδn : δ ≤ n) (hne : bchCode F n β δ b ≠ ⊥) :
    bchBoseDistance F n β δ b ≤ (bchCode F n β δ b : Set (Fin n → F)).hammingMinDist := by
  have heq := bchCode_bchBoseDistance F (β := β) (b := b) hδ2 hδn
  rw [heq]; exact bch_le_hammingMinDist hβ (heq ▸ hne)

/-- A nonzero linear code `C` of length `n` over `F` is distance-optimal if no linear code of the
same length and dimension over `F` has strictly larger minimum Hamming distance. -/
def IsDistanceOptimalLinearCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  C ≠ ⊥ ∧ ¬ ∃ C' : TauCeti.LinearCode F (Fin n), Module.finrank F C' = Module.finrank F C ∧
    (C : Set (Fin n → F)).hammingMinDist < (C' : Set (Fin n → F)).hammingMinDist
@[simp] theorem isDistanceOptimalLinearCode_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} : IsDistanceOptimalLinearCode C ↔
      C ≠ ⊥ ∧ ¬ ∃ C' : TauCeti.LinearCode F (Fin n), Module.finrank F C' = Module.finrank F C ∧
        (C : Set (Fin n → F)).hammingMinDist < (C' : Set (Fin n → F)).hammingMinDist := by rfl

/-- A nonzero linear code `C` of length `n` over `F` is dimension-optimal if no linear code of
the same length and minimum Hamming distance over `F` has strictly larger dimension. -/
def IsDimensionOptimalLinearCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  C ≠ ⊥ ∧ ¬ ∃ C' : TauCeti.LinearCode F (Fin n), Module.finrank F C < Module.finrank F C' ∧
    (C' : Set (Fin n → F)).hammingMinDist = (C : Set (Fin n → F)).hammingMinDist
@[simp] theorem isDimensionOptimalLinearCode_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} : IsDimensionOptimalLinearCode C ↔
      C ≠ ⊥ ∧ ¬ ∃ C' : TauCeti.LinearCode F (Fin n), Module.finrank F C < Module.finrank F C' ∧
        (C' : Set (Fin n → F)).hammingMinDist = (C : Set (Fin n → F)).hammingMinDist := by rfl

/-- A nonzero linear code `C` is optimal if it is both dimension-optimal and distance-optimal. -/
def IsOptimalLinearCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  IsDimensionOptimalLinearCode C ∧ IsDistanceOptimalLinearCode C
@[simp] theorem isOptimalLinearCode_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} : IsOptimalLinearCode C ↔
      IsDimensionOptimalLinearCode C ∧ IsDistanceOptimalLinearCode C := by rfl

private lemma natCard_linearCode_eq_pow {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    Nat.card (C : Set (Fin n → F)) = Fintype.card F ^ Module.finrank F C := by
  change Nat.card C = _; rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
private lemma ne_bot_of_pos_hammingMinDist {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (h : 0 < (C : Set (Fin n → F)).hammingMinDist) : C ≠ ⊥ :=
  fun hbot ↦ by
    rw [hbot, Set.hammingMinDist_eq_zero_of_subsingleton (by simp [Set.Subsingleton])] at h; omega

/-- If `q ^ (n - k) < 1 + n * (q - 1)` with `k ≤ n`, no linear code of length `n` over `F` and
dimension `≥ k` has minimum Hamming distance `≥ 3`. -/
theorem not_exists_linearCode_three_le_hammingMinDist {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n k : ℕ} (hkn : k ≤ n)
    (hsphere : Fintype.card F ^ (n - k) < 1 + n * (Fintype.card F - 1)) :
    ¬ ∃ C' : TauCeti.LinearCode F (Fin n),
      k ≤ Module.finrank F C' ∧ 3 ≤ (C' : Set (Fin n → F)).hammingMinDist := by
  rintro ⟨C', hk, hd3⟩
  have hsp := TauCeti.sphere_packing_bound (C := (C' : Set (Fin n → F))) (t := 1) (Or.inr hd3)
  rw [natCard_linearCode_eq_pow C', Fintype.card_fin, TauCeti.hammingBallVolume_succ,
    TauCeti.hammingBallVolume_zero_right, TauCeti.hammingSphereVolume_def, Nat.choose_one_right,
    pow_one] at hsp
  have hq0 : 0 < Fintype.card F := Fintype.card_pos
  have hpow : Fintype.card F ^ n = Fintype.card F ^ k * Fintype.card F ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hlt := hpow.trans_lt (((Nat.mul_lt_mul_left (pow_pos hq0 k)).mpr hsphere).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq0 hk)))
  omega
/-- Any linear code `C` of length `n` over `F` with minimum Hamming distance `2` satisfying
`q ^ (n - dim C) < 1 + n * (q - 1)` is distance-optimal. -/
theorem isDistanceOptimalLinearCode_of_hammingMinDist_eq_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} {C : TauCeti.LinearCode F (Fin n)}
    (hd : (C : Set (Fin n → F)).hammingMinDist = 2)
    (hsphere : Fintype.card F ^ (n - Module.finrank F C) < 1 + n * (Fintype.card F - 1)) :
    IsDistanceOptimalLinearCode C := by
  have hkn : Module.finrank F C ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  exact ⟨ne_bot_of_pos_hammingMinDist (by omega), fun ⟨C', hdim, hlt⟩ ↦
    not_exists_linearCode_three_le_hammingMinDist hkn hsphere ⟨C', hdim.symm.le, by omega⟩⟩
/-- The binary repetition code `TauCeti.repetitionCode (ZMod 2) (Fin 3)` is optimal. -/
theorem isOptimalLinearCode_repetitionCode_fin_three_zmod_two :
    IsOptimalLinearCode (TauCeti.repetitionCode (ZMod 2) (Fin 3)) := by
  set R := TauCeti.repetitionCode (ZMod 2) (Fin 3)
  have hdC : (R : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
    simp [R, TauCeti.hammingMinDist_repetitionCode]
  have hne := ne_bot_of_pos_hammingMinDist (C := R) (by omega)
  have hdimC : Module.finrank (ZMod 2) R = 1 := by
    have hc := natCard_linearCode_eq_pow R
    have hc2 : Nat.card (R : Set (Fin 3 → ZMod 2)) = 2 := by
      change Nat.card R = 2; simp [R, TauCeti.natCard_repetitionCode]
    have hle : Module.finrank (ZMod 2) R ≤ 3 := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le R
    rw [hc2, ZMod.card 2] at hc; interval_cases Module.finrank (ZMod 2) R <;> omega
  refine ⟨⟨hne, fun ⟨C', hk, hd'⟩ ↦ not_exists_linearCode_three_le_hammingMinDist (F := ZMod 2)
    (n := 3) (k := 2) (by omega) (by norm_num [ZMod.card 2])
    ⟨C', by omega, (hd'.trans hdC).symm.le⟩⟩, ⟨hne, fun ⟨C', _, hlt⟩ ↦ ?_⟩⟩
  have hle := Set.hammingMinDist_le_card (C := (C' : Set (Fin 3 → ZMod 2)))
  rw [hdC] at hlt; rw [Fintype.card_fin] at hle; omega

/-! ### Offset parameters `jOffset`, `rOffset`, `lowSumOffset`, and `q`-power stripping -/

/-- Block offset `jOffset m q lam b = ⌊log_q (lam * b)⌋ - m / 2` for `lam * b`. -/
def jOffset (m q lam b : ℕ) : ℕ := logOffset m q (lam * b)
theorem jOffset_def (m q lam b : ℕ) : jOffset m q lam b = logOffset m q (lam * b) := by rfl
/-- Minimal shift `rOffset m q lam b` with positive `(h + r)`-th base-`q` digit of `lam * b`. -/
def rOffset (m q lam b : ℕ) : ℤ := minPosShift m q (lam * b)
theorem rOffset_def (m q lam b : ℕ) : rOffset m q lam b = minPosShift m q (lam * b) := by rfl
/-- Lower base-`q` partial sum `∑_{ℓ = 0}^{m / 2 - jOffset - 1} digit q (lam * b) ℓ * q ^ ℓ`. -/
def lowSumOffset (m q lam b : ℕ) : ℕ :=
  ∑ ℓ ∈ range (m / 2 - jOffset m q lam b), digit q (lam * b) ℓ * q ^ ℓ
theorem lowSumOffset_def (m q lam b : ℕ) : lowSumOffset m q lam b =
    ∑ ℓ ∈ range (m / 2 - jOffset m q lam b), digit q (lam * b) ℓ * q ^ ℓ := by rfl
/-- Largest exponent `t` such that `q ^ t ∣ a` when `2 ≤ q` and `0 < a` (`0` otherwise). -/
def qVal (q a : ℕ) : ℕ :=
  if 2 ≤ q ∧ 0 < a then ((range (Nat.log q a + 1)).filter (q ^ · ∣ a)).max'
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), by simp⟩⟩ else 0
theorem qVal_def (q a : ℕ) :
    qVal q a = if 2 ≤ q ∧ 0 < a then ((range (Nat.log q a + 1)).filter (q ^ · ∣ a)).max'
      ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), by simp⟩⟩ else 0 := by rfl
/-- `q`-free quotient `stripQ q a = a / q ^ qVal q a`. -/
def stripQ (q a : ℕ) : ℕ := a / q ^ qVal q a
theorem stripQ_def (q a : ℕ) : stripQ q a = a / q ^ qVal q a := by rfl
private lemma pow_qVal_dvd {q a : ℕ} (hq : 2 ≤ q) (ha : 0 < a) : q ^ qVal q a ∣ a := by
  let S := (range (Nat.log q a + 1)).filter (q ^ · ∣ a)
  have hne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), by simp⟩⟩
  have hqVal : qVal q a = S.max' hne := by
    rw [qVal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq, ha⟩ h]
  rw [hqVal]; exact (mem_filter.mp (max'_mem S hne)).2
/-- Factorization `stripQ q a * q ^ qVal q a = a` for `2 ≤ q` and `0 < a`. -/
theorem stripQ_mul_pow {q a : ℕ} (hq : 2 ≤ q) (ha : 0 < a) : stripQ q a * q ^ qVal q a = a := by
  rw [stripQ_def]; exact Nat.div_mul_cancel (pow_qVal_dvd hq ha)
/-- For `2 ≤ q` and `0 < a`, `stripQ q a` is strictly positive. -/
theorem stripQ_pos {q a : ℕ} (hq : 2 ≤ q) (ha : 0 < a) : 0 < stripQ q a :=
  Nat.pos_of_ne_zero fun h0 ↦ by have h := stripQ_mul_pow hq ha; rw [h0, zero_mul] at h; omega
/-- For `2 ≤ q` and `0 < a`, `q` does not divide `stripQ q a`. -/
theorem not_dvd_stripQ {q a : ℕ} (hq : 2 ≤ q) (ha : 0 < a) : ¬ q ∣ stripQ q a := by
  rintro ⟨u, hu⟩
  have hdvd : q ^ (qVal q a + 1) ∣ a :=
    ⟨u, (stripQ_mul_pow hq ha).symm.trans (by rw [hu, pow_succ']; ring)⟩
  have hlog : qVal q a + 1 ≤ Nat.log q a := Nat.le_log_of_pow_le hq (Nat.le_of_dvd ha hdvd)
  have hle : qVal q a + 1 ≤ qVal q a := by
    conv_rhs => rw [qVal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq, ha⟩ h]
    exact le_max' _ (qVal q a + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), hdvd⟩)
  omega
private lemma stripQ_mul_of_dvd_sub_one {q lam a : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (ha : 0 < a) :
    stripQ q (lam * a) = lam * stripQ q a ∧ qVal q (lam * a) = qVal q a := by
  have hla : 0 < lam * a := Nat.mul_pos hlam ha; have hq0 : 0 < q := by omega
  have heq : stripQ q (lam * a) * q ^ qVal q (lam * a) = (lam * stripQ q a) * q ^ qVal q a := by
    rw [stripQ_mul_pow hq hla, mul_assoc, stripQ_mul_pow hq ha]
  have hnd₁ := not_dvd_stripQ hq hla
  have hnd₂ := not_dvd_mul_of_dvd_sub_one hq hdvd (not_dvd_stripQ hq ha)
  have hnot_lt : ∀ {u₁ u₂ v₁ v₂ : ℕ}, u₁ * q ^ v₁ = u₂ * q ^ v₂ → ¬ q ∣ u₁ → v₁ < v₂ → False := by
    rintro u₁ u₂ v₁ v₂ h hnd hlt; rcases Nat.exists_eq_add_of_le hlt with ⟨d, rfl⟩
    exact hnd ⟨u₂ * q ^ d, Nat.eq_of_mul_eq_mul_right (pow_pos hq0 v₁)
      (by rw [h, pow_add, pow_succ]; ring)⟩
  have ht : qVal q (lam * a) = qVal q a := le_antisymm (not_lt.mp (hnot_lt heq.symm hnd₂))
    (not_lt.mp (hnot_lt heq hnd₁))
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hq0 (qVal q a)) (ht ▸ heq), ht⟩

/-- If `q.Coprime n`, `a` and `stripQ q a` have the same `q`-cyclotomic coset modulo `n`. -/
theorem cyclotomicCoset_stripQ {n q a : ℕ} [NeZero n] (hq : 2 ≤ q) (hcop : q.Coprime n)
    (ha : 0 < a) :
    ZMod.cyclotomicCoset n q (a : ZMod n) = ZMod.cyclotomicCoset n q (stripQ q a : ZMod n) :=
  ZMod.cyclotomicCoset_eq_of_mem hcop <| ZMod.mem_cyclotomicCoset.mpr
    ⟨qVal q a, by rw [← Nat.cast_pow, ← Nat.cast_mul, stripQ_mul_pow hq ha]⟩

/-! ### Non-narrow-sense coset-leader theorem, dimension, and Bose distance -/

private lemma genCosetUnion_eq_biUnion (n q b δ : ℕ) : genCosetUnion n q b δ =
    (Ico b (b + (δ - 1))).biUnion (fun a ↦ ZMod.cyclotomicCoset n q (a : ZMod n)) := by
  ext x; simp only [mem_genCosetUnion, mem_biUnion]
private abbrev upperMirOffset (m q lam b : ℕ) : ℕ :=
  ∑ ℓ ∈ Ico (((m / 2 : ℕ) : ℤ) - rOffset m q lam b).toNat (m / 2 + jOffset m q lam b + 1),
    digit q (lam * b) ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - rOffset m q lam b).toNat)
private abbrev ceilEndOffset (m q lam b : ℕ) : ℕ :=
  b + (q ^ (m / 2 - jOffset m q lam b) - 1) / lam - (lowSumOffset m q lam b + lam - 1) / lam
private def nonNarrowBase (m q lam b : ℕ) : Prop := 4 ≤ m ∧ 2 ≤ q ∧ 1 ≤ lam ∧ (lam ∣ q - 1) ∧
  (q ^ (m - m / 2) - 1) / lam + 1 ≤ b ∧ b < (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam
private lemma ceil_lowSumOffset_le_div {m q lam b : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) :
    (lowSumOffset m q lam b + lam - 1) / lam ≤ (q ^ (m / 2 - jOffset m q lam b) - 1) / lam := by
  set K := m / 2 - jOffset m q lam b
  have hS_lt : lowSumOffset m q lam b < q ^ K := by
    rw [lowSumOffset_def, sum_digit_mul_pow hq K]; exact Nat.mod_lt _ (pow_pos (by omega) K)
  have hmulQ := Nat.mul_div_cancel' (dvd_pow_sub_one_of_dvd hdvd K)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hlam).mpr
    (by rw [Nat.succ_mul, mul_comm _ lam, hmulQ]; omega))
private lemma nonNarrow_param_bounds {m q lam b : ℕ} (hB : nonNarrowBase m q lam b) :
    let j := jOffset m q lam b; let r := rOffset m q lam b
    m % 2 ≤ j ∧ j ≤ (2 * m - 1) / 3 - m / 2 ∧ 1 ≤ m / 2 - j ∧ q ^ (m / 2 + j) ≤ lam * b ∧
      lam * b < q ^ (m / 2 + j + 1) ∧ -(j : ℤ) + ((m % 2 : ℕ) : ℤ) ≤ r ∧ r ≤ j ∧
      0 < digit q (lam * b) (((m / 2 : ℕ) : ℤ) + r).toNat ∧ ∀ s : ℤ,
        -(j : ℤ) + ((m % 2 : ℕ) : ℤ) ≤ s → s < r →
          digit q (lam * b) (((m / 2 : ℕ) : ℤ) + s).toNat = 0 := by
  rcases hB with ⟨hm4, hq, hlam, hdvd, hb_lo, hb_hi⟩; dsimp only
  have hmh_pos : 1 ≤ q ^ (m - m / 2) := Nat.one_le_pow _ q (by omega)
  have hmul_mh := Nat.mul_div_cancel' (dvd_pow_sub_one_of_dvd hdvd (m - m / 2))
  have hx_mh : q ^ (m - m / 2) ≤ lam * b := by
    have h1 := Nat.mul_le_mul_left lam hb_lo; rw [mul_add, mul_one, hmul_mh] at h1; omega
  have hx_hm2 : q ^ (m / 2) ≤ lam * b := (Nat.pow_le_pow_right (by omega) (by omega)).trans hx_mh
  have hj_lo : m % 2 ≤ jOffset m q lam b := by
    rw [jOffset_def, show m % 2 = (m - m / 2) - m / 2 by omega]
    exact sub_le_logOffset_of_pow_le hq hx_mh
  have hx_top := (le_div_iff_mul_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _)).mp hb_hi.le
  have hj_lt : m / 2 + jOffset m q lam b < (2 * m - 1) / 3 + 1 := by
    rw [jOffset_def]; exact add_logOffset_lt_of_lt_pow hq hx_hm2 hx_top
  obtain ⟨hlo, hhi⟩ := pow_logOffset_bounds hq hx_hm2
  obtain ⟨hr1, hr2, hrpos, hrmin⟩ := minPosShift_spec hq hx_hm2 (by rwa [← jOffset_def])
  rw [← jOffset_def] at hlo hhi hr1 hr2 hrmin; rw [← rOffset_def] at hr1 hr2 hrpos hrmin
  exact ⟨hj_lo, by omega, by omega, hlo, hhi, by omega, hr2, hrpos,
    fun s hs1 hs2 ↦ hrmin s (by omega) hs2⟩
private lemma nonNarrow_interval_digits {m q lam b a : ℕ} (hB : nonNarrowBase m q lam b)
    (ha : a ∈ Icc b (ceilEndOffset m q lam b)) : let j := jOffset m q lam b; let K := m / 2 - j
    q ^ (m / 2 + j) ≤ lam * a ∧ lam * a < q ^ (m / 2 + j + 1) ∧
      lowSumOffset m q lam b ≤ (lam * a) % q ^ K ∧
      ∀ ℓ, K ≤ ℓ → digit q (lam * a) ℓ = digit q (lam * b) ℓ := by
  obtain ⟨_, _, _, hx0_lo, hx0_hi, _, _, _, _⟩ := nonNarrow_param_bounds hB
  rcases hB with ⟨_, hq, hlam, hdvd, _, _⟩
  dsimp only [ceilEndOffset] at ha; rw [mem_Icc] at ha; dsimp only
  have hCS_le := ceil_lowSumOffset_le_div (m := m) (b := b) hq hlam hdvd
  set j := jOffset m q lam b; set K := m / 2 - j; set S := lowSumOffset m q lam b
  set Q := (q ^ K - 1) / lam; set CS := (S + lam - 1) / lam
  have hq0 : 0 < q := by omega
  have hS_mod : S = (lam * b) % q ^ K := by
    rw [show S = lowSumOffset m q lam b from rfl, lowSumOffset_def, sum_digit_mul_pow hq K]
  have hmulQ : lam * Q = q ^ K - 1 := Nat.mul_div_cancel' (dvd_pow_sub_one_of_dvd hdvd K)
  have hS_le_CS : S ≤ lam * CS := by
    have := Nat.div_add_mod (S + lam - 1) lam; have := Nat.mod_lt (S + lam - 1) hlam
    dsimp only [CS]; omega
  let u := S + lam * (a - b)
  have hu_lt : u < q ^ K := by
    have h1 : lam * (a - b) ≤ lam * (Q - CS) := Nat.mul_le_mul_left lam
      (Nat.sub_le_of_le_add (by rw [add_comm _ b, ← Nat.add_sub_assoc hCS_le]; exact ha.2))
    have h2 : lam * CS + lam * (Q - CS) = q ^ K - 1 := by
      rw [← mul_add, Nat.add_sub_of_le hCS_le, hmulQ]
    exact lt_of_le_of_lt ((Nat.add_le_add hS_le_CS h1).trans h2.le)
      (Nat.sub_lt (pow_pos hq0 K) zero_lt_one)
  have hxa_eq : lam * a = (lam * b / q ^ K) * q ^ K + u := calc
    lam * a = (q ^ K * (lam * b / q ^ K) + (lam * b) % q ^ K) + lam * (a - b) := by
      rw [Nat.div_add_mod, ← mul_add, Nat.add_sub_of_le ha.1]
    _ = (lam * b / q ^ K) * q ^ K + u := by rw [← hS_mod]; dsimp only [u]; ring
  have hdiv_hi : (lam * b / q ^ K + 1) * q ^ K ≤ q ^ (m / 2 + j + 1) := by
    rw [show m / 2 + j + 1 = (m / 2 + j + 1 - K) + K by omega, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul (pow_pos hq0 K)).mpr
      (by rwa [← pow_add, show m / 2 + j + 1 - K + K = m / 2 + j + 1 by omega]))
  refine ⟨hx0_lo.trans (Nat.mul_le_mul_left lam ha.1), ?_, ?_, fun ℓ hℓ ↦ ?_⟩
  · rw [hxa_eq]; exact lt_of_lt_of_le (by rw [add_one_mul]; exact Nat.add_lt_add_left hu_lt _)
      hdiv_hi
  · rw [hxa_eq, mul_comm (_ / _), Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt]
    exact Nat.le_add_right S _
  · rw [hxa_eq, digit_div_mul_pow_add hq0 hu_lt, ite_eq_right_iff.mpr (by omega)]
private lemma nonNarrow_case2_contradiction {m q lam b a c t u α : ℕ} {i : ℤ}
    (hB : nonNarrowBase m q lam b) (hgt : lowSumOffset m q lam b > upperMirOffset m q lam b)
    (ha : a ∈ Icc b (ceilEndOffset m q lam b)) (ht1 : 1 ≤ t)
    (ht_hi : t + m % 2 ≤ jOffset m q lam b) (hc_mul : c * q ^ t = lam * a)
    (hi1 : -((jOffset m q lam b - t : ℕ) : ℤ) + ((m % 2 : ℕ) : ℤ) ≤ i)
    (hi2 : i ≤ (jOffset m q lam b - t : ℕ))
    (heq_c : c = u * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat + α)
    (hu_hi : u < q ^ (((jOffset m q lam b - t : ℕ) : ℤ) - i + 1).toNat) (hnd_u : ¬ q ∣ u)
    (hα_le : α ≤ mulPowFloor q u (2 * i - ((m % 2 : ℕ) : ℤ)))
    (hc_sum : ∑ ℓ ∈ range (m / 2 - (jOffset m q lam b - t) + m % 2), digit q c ℓ * q ^ ℓ ≤
      ∑ ℓ ∈ Ico (((m / 2 : ℕ) : ℤ) - i + ((m % 2 : ℕ) : ℤ)).toNat
          (m / 2 + (jOffset m q lam b - t) + 1),
        digit q c ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - i + ((m % 2 : ℕ) : ℤ)).toNat)) : False := by
  obtain ⟨hj_lo, hj_hi, _, _, _, hr1, hr2, hr_pos, hr_min⟩ := nonNarrow_param_bounds hB
  obtain ⟨_, _, hS_le, hdig_hi⟩ := nonNarrow_interval_digits hB ha
  rcases hB with ⟨hm4, hq, _, _, _, _⟩; have hq0 : 0 < q := by omega
  let k' := jOffset m q lam b - t; let p : ℤ := ((m % 2 : ℕ) : ℤ)
  have hα_lt : α < q ^ ((k' : ℤ) + i + 1 - p).toNat := by
    rcases le_or_gt 0 (2 * i - p) with hnn | hneg
    · rw [mulPowFloor_of_nonneg q u hnn] at hα_le; refine lt_of_le_of_lt hα_le ?_
      rw [show ((k' : ℤ) + i + 1 - p).toNat = ((k' : ℤ) - i + 1).toNat + (2 * i - p).toNat by
        omega, pow_add]; exact (Nat.mul_lt_mul_right (pow_pos hq0 _)).mpr hu_hi
    · rw [mulPowFloor_of_neg q u hneg] at hα_le
      exact lt_of_le_of_lt hα_le ((Nat.div_lt_iff_lt_mul (pow_pos hq0 _)).mpr
        (by rwa [← pow_add, show ((k' : ℤ) + i + 1 - p).toNat + (-(2 * i - p)).toNat =
          ((k' : ℤ) - i + 1).toNat by omega]))
  have hα_hi : α < q ^ (((m / 2 : ℕ) : ℤ) + i).toNat :=
    lt_of_lt_of_le hα_lt (Nat.pow_le_pow_right hq0 (by dsimp only [k', p] at hi1 ⊢; omega))
  have hc_pos : 0 < digit q c (((m / 2 : ℕ) : ℤ) + i).toNat := by
    rw [heq_c, digit_add_mul_pow hq0 u α _ _ hα_hi, ite_eq_right_iff.mpr (by omega), Nat.sub_self]
    exact not_dvd_iff_digit_zero_pos.mp hnd_u
  have hc_dig : ∀ ℓ, digit q c ℓ = digit q (lam * a) (ℓ + t) := fun ℓ ↦ by
    rw [digit_def, digit_def, ← hc_mul, pow_add, mul_comm (q ^ ℓ), mul_comm c,
      Nat.mul_div_mul_left _ _ (pow_pos hq0 t)]
  have hit_pos : 0 < digit q (lam * b) (((m / 2 : ℕ) : ℤ) + (i + t)).toNat := by
    rw [show (((m / 2 : ℕ) : ℤ) + (i + t)).toNat = (((m / 2 : ℕ) : ℤ) + i).toNat + t by omega,
      ← hdig_hi _ (by omega), ← hc_dig]; exact hc_pos
  have hit_eq : i + t = rOffset m q lam b := by
    rcases lt_trichotomy (i + t) (rOffset m q lam b) with hlt | heq | hgt_r
    · exact absurd hit_pos (by rw [hr_min (i + t) (by omega) hlt]; omega)
    · exact heq
    · let ℓr := (((m / 2 : ℕ) : ℤ) + rOffset m q lam b).toNat - t
      have h0 : digit q c ℓr = 0 := by
        rw [heq_c, digit_add_mul_pow hq0 u α _ _ hα_hi, ite_eq_left_iff.mpr (by omega)]
        exact digit_eq_zero_of_lt (lt_of_lt_of_le hα_lt
          (Nat.pow_le_pow_right hq0 (by dsimp only [ℓr, k', p]; omega)))
      rw [hc_dig, show ℓr + t = (((m / 2 : ℕ) : ℤ) + rOffset m q lam b).toNat by omega,
        hdig_hi _ (by omega)] at h0; omega
  set K := m / 2 - jOffset m q lam b; have htK : t ≤ K := by omega
  have hlow_le : (lam * a) % q ^ K ≤
      (∑ ℓ ∈ range (m / 2 - (jOffset m q lam b - t) + m % 2), digit q c ℓ * q ^ ℓ) * q ^ t := by
    rw [← hc_mul, show q ^ K = q ^ (K - t) * q ^ t by rw [← pow_add, Nat.sub_add_cancel htK],
      Nat.mul_mod_mul_right, ← sum_digit_mul_pow hq (K - t) c]
    exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset (range_mono (by omega)))
  let ms0 := (((m / 2 : ℕ) : ℤ) - rOffset m q lam b).toNat
  let msc := (((m / 2 : ℕ) : ℤ) - i + ((m % 2 : ℕ) : ℤ)).toNat
  have hhi_le : (∑ ℓ ∈ Ico msc (m / 2 + (jOffset m q lam b - t) + 1),
      digit q c ℓ * q ^ (ℓ - msc)) * q ^ t ≤ upperMirOffset m q lam b := by
    rw [sum_mul]; refine (sum_le_sum (g := fun ℓ ↦ digit q (lam * b) (ℓ + t) * q ^ (ℓ + t - ms0))
      fun ℓ hℓ ↦ ?_).trans ?_
    · rw [mem_Ico] at hℓ; rw [hc_dig, hdig_hi _ (by omega), mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq0 (by omega))
    · rw [sum_Ico_add' (fun m' ↦ digit q (lam * b) m' * q ^ (m' - ms0)),
        show m / 2 + (jOffset m q lam b - t) + 1 + t = m / 2 + jOffset m q lam b + 1 by omega]
      exact sum_le_sum_of_subset (Ico_subset_Ico (by omega) le_rfl)
  exact absurd (hS_le.trans (hlow_le.trans ((Nat.mul_le_mul_right (q ^ t) hc_sum).trans hhi_le)))
    (not_le.mpr hgt)
private lemma leader_and_card_of_eq_mul {n M lam q m s c : ℕ} [NeZero n] [NeZero M] [NeZero lam]
    (hM : lam * n = M) (hc : lam * s = c)
    (h : IsCosetLeader M q c ∧ #(ZMod.cyclotomicCoset M q (c : ZMod M)) = m) :
    IsCosetLeader n q s ∧ #(ZMod.cyclotomicCoset n q (s : ZMod n)) = m := by
  subst hM; subst hc
  exact ⟨isCosetLeader_mul_iff.mp h.1, (card_cyclotomicCoset_mul n lam q s).symm.trans h.2⟩
private lemma nonNarrow_stripQ_leader_one {m q lam n b a : ℕ} [NeZero n]
    (hB : nonNarrowBase m q lam b) (hn : n = (q ^ m - 1) / lam)
    (hgt : lowSumOffset m q lam b > upperMirOffset m q lam b)
    (ha : a ∈ Icc b (ceilEndOffset m q lam b)) :
    IsCosetLeader n q (stripQ q a) ∧ #(ZMod.cyclotomicCoset n q (stripQ q a : ZMod n)) = m := by
  have hB' := hB
  obtain ⟨hj_lo, hj_hi, _, _, _, hr1, hr2, hr_pos, hr_min⟩ := nonNarrow_param_bounds hB
  obtain ⟨hxa_lo, hxa_hi, hS_le, hdig_hi⟩ := nonNarrow_interval_digits hB ha
  rcases hB with ⟨hm4, hq, hlam, hdvd, hb_lo, _⟩
  have ha_pos : 0 < a := lt_of_lt_of_le (lt_of_lt_of_le (Nat.succ_pos _) hb_lo) (mem_Icc.mp ha).1
  have hxa_pos : 0 < lam * a := Nat.mul_pos hlam ha_pos
  obtain ⟨_, hmul_n⟩ := pos_and_mul_eq_pow_sub_one (by omega : 1 ≤ m) hlam hdvd hq hn
  let _ : NeZero lam := ⟨by omega⟩
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  obtain ⟨hc_eq_lam, ht_eq⟩ := stripQ_mul_of_dvd_sub_one hq hlam hdvd ha_pos
  set t := qVal q a; set c := stripQ q (lam * a)
  have hq0 : 0 < q := by omega
  have hc_mul : c * q ^ t = lam * a := by
    simpa only [c, t, ← ht_eq] using stripQ_mul_pow hq hxa_pos
  have hc1 : 1 ≤ c := stripQ_pos hq hxa_pos; have hnd_c : ¬ q ∣ c := not_dvd_stripQ hq hxa_pos
  refine leader_and_card_of_eq_mul hmul_n hc_eq_lam.symm ?_
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · rw [show c = lam * a by simpa [ht0] using hc_mul] at hnd_c ⊢
    rcases Nat.even_or_odd m with hmE | hmO
    · have hp0 : m % 2 = 0 := Nat.even_iff.mp hmE
      refine isCosetLeader_of_gt_even hmE hm4 hq hj_hi (by omega) hr2 hxa_lo hxa_hi hnd_c
        (by rw [hdig_hi _ (by omega)]; exact hr_pos)
        (fun s hs1 hs2 ↦ by rw [hdig_hi _ (by omega)]; exact hr_min s (by omega) hs2) ?_
      rw [sum_digit_mul_pow hq (m / 2 - jOffset m q lam b) (lam * a),
        show ∑ ℓ ∈ Ico (((m / 2 : ℕ) : ℤ) - rOffset m q lam b).toNat
            (m / 2 + jOffset m q lam b + 1),
          digit q (lam * a) ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - rOffset m q lam b).toNat) =
          upperMirOffset m q lam b from sum_congr rfl fun ℓ hℓ ↦ by
            rw [mem_Ico] at hℓ; rw [hdig_hi ℓ (by omega)]]
      exact lt_of_lt_of_le hgt hS_le
    · have hp1 : m % 2 = 1 := Nat.odd_iff.mp hmO
      refine isCosetLeader_of_gt_odd hmO (by omega) hq (by omega) hj_hi (by omega) hr2 hxa_lo
        hxa_hi hnd_c (by rw [hdig_hi _ (by omega)]; exact hr_pos)
        (fun s hs1 hs2 ↦ by rw [hdig_hi _ (by omega)]; exact hr_min s (by omega) hs2) ?_
      have hlow_ge : (lam * a) % q ^ (m / 2 - jOffset m q lam b) ≤
          ∑ ℓ ∈ range (m / 2 - jOffset m q lam b + 1), digit q (lam * a) ℓ * q ^ ℓ := by
        rw [← sum_digit_mul_pow hq (m / 2 - jOffset m q lam b) (lam * a)]
        exact sum_le_sum_of_subset (range_mono (Nat.le_succ _))
      have hmir_le : ∑ ℓ ∈ Ico (((m / 2 : ℕ) : ℤ) - rOffset m q lam b + 1).toNat
            (m / 2 + jOffset m q lam b + 1),
          digit q (lam * a) ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - rOffset m q lam b + 1).toNat) ≤
          upperMirOffset m q lam b := (sum_le_sum fun ℓ hℓ ↦ by
            rw [mem_Ico] at hℓ; rw [hdig_hi ℓ (by omega)]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq0 (by omega))).trans
          (sum_le_sum_of_subset (Ico_subset_Ico (by omega) le_rfl))
      exact lt_of_le_of_lt hmir_le (lt_of_lt_of_le hgt (hS_le.trans hlow_ge))
  · by_cases ht_mid : t + m % 2 ≤ jOffset m q lam b
    · let k' := jOffset m q lam b - t
      have hk'_hi : k' ≤ (2 * m - 1) / 3 - m / 2 := by omega
      have hc_lo : q ^ (m / 2 + k') ≤ c := le_of_mul_le_mul_right
        (show q ^ (m / 2 + k') * q ^ t ≤ c * q ^ t by
          rw [← pow_add, show m / 2 + k' + t = m / 2 + jOffset m q lam b by omega, hc_mul]
          exact hxa_lo) (pow_pos hq0 t)
      have hc_hi : c < q ^ (m / 2 + k' + 1) := lt_of_mul_lt_mul_right
        (show c * q ^ t < q ^ (m / 2 + k' + 1) * q ^ t by
          rw [← pow_add, show m / 2 + k' + 1 + t = m / 2 + jOffset m q lam b + 1 by omega, hc_mul]
          exact hxa_hi) (Nat.zero_le _)
      have hc_lt3 := lt_of_lt_of_le hc_hi (Nat.pow_le_pow_right hq0 (by omega : _ ≤ m - m / 3))
      rcases Nat.even_or_odd m with hmE | hmO
      · have hp0 : m % 2 = 0 := Nat.even_iff.mp hmE
        refine isCosetLeader_and_card_of_not_mem_SH_even hmE hm4 hq hc1 hc_lt3 hnd_c fun hcSH ↦ ?_
        have hsh := mem_inter.mpr ⟨hcSH, mem_Ico.mpr ⟨hc_lo, hc_hi⟩⟩
        rw [SH_inter_Ico_eq_biUnion_BkSet hmE hm4 hq hk'_hi, mem_biUnion] at hsh
        rcases hsh with ⟨i, hi_mem, hcB⟩; rw [mem_Icc] at hi_mem
        have hc_sum := sum_low_le_high_of_mem_BkSet hmE hm4 hk'_hi hi_mem.1 hi_mem.2 hcB
        rcases (mem_BkSet_iff_t_alpha hmE hm4 hq hk'_hi hi_mem.1 hi_mem.2).mp hcB with
          ⟨u, α, heq_c, _, hu_hi, hnd_u, _, hα_le, _⟩
        dsimp only [k'] at hc_sum hu_hi
        exact nonNarrow_case2_contradiction hB' hgt ha ht_pos ht_mid hc_mul (by omega) hi_mem.2
          heq_c hu_hi hnd_u (by simpa [hp0] using hα_le)
          (by simpa only [hp0, Nat.cast_zero, add_zero] using hc_sum)
      · have hp1 : m % 2 = 1 := Nat.odd_iff.mp hmO
        refine isCosetLeader_and_card_of_not_mem_SH_odd hmO (by omega) hq hc1 hc_lt3 hnd_c
          fun hcS ↦ ?_
        have hs := mem_inter.mpr ⟨hcS, mem_Ico.mpr ⟨hc_lo, hc_hi⟩⟩
        rw [S_inter_Ico_eq_biUnion_AkSet hmO (by omega) hq (by omega) hk'_hi, mem_biUnion] at hs
        rcases hs with ⟨i, hi_mem, hcA⟩; rw [mem_Icc] at hi_mem
        have hc_sum := sum_low_le_high_of_mem_AkSet (by omega) (by omega) hk'_hi hi_mem.1
          hi_mem.2 hcA
        rcases (mem_AkSet_iff_t_alpha (by omega) hq hk'_hi hi_mem.1 hi_mem.2).mp hcA with
          ⟨u, α, heq_c, _, hu_hi, hnd_u, _, hα_le, _⟩
        dsimp only [k'] at hc_sum hu_hi
        exact nonNarrow_case2_contradiction hB' hgt ha ht_pos ht_mid hc_mul (by omega) hi_mem.2
          heq_c hu_hi hnd_u (by simpa [hp1] using hα_le)
          (by simpa only [hp1, Nat.cast_one] using hc_sum)
    · rcases Nat.even_or_odd m with hmE | hmO
      · have hp0 : m % 2 = 0 := Nat.even_iff.mp hmE
        have hc_lt_h : c < q ^ (m / 2) := lt_of_mul_lt_mul_right
          (show c * q ^ t < q ^ (m / 2) * q ^ t by
            rw [hc_mul, ← pow_add]; exact lt_of_lt_of_le hxa_hi
              (Nat.pow_le_pow_right hq0 (by omega))) (Nat.zero_le _)
        have hc_card := card_coset_even_lt_of_four_le hmE hm4 hq hc1
          (lt_of_lt_of_le hc_lt_h (Nat.pow_le_pow_right hq0 (by omega)))
        have hqh : 2 ≤ q ^ (m / 2) := hq.trans (Nat.le_self_pow (by omega : m / 2 ≠ 0) q)
        have hmul_lt : c * q ^ (m / 2) < q ^ m - 1 := by
          have h1 := Nat.mul_le_mul_right (q ^ (m / 2)) (by omega : c ≤ q ^ (m / 2) - 1)
          have h2 := Nat.mul_le_mul hqh hqh
          rw [Nat.sub_mul, one_mul, ← pow_add, show m / 2 + m / 2 = m by omega] at h1
          rw [← pow_add, show m / 2 + m / 2 = m by omega] at h2; omega
        refine ⟨(isCosetLeader_iff_not_dvd_even_of_four_le hmE hm4 hq hc1
          (hc_lt_h.le.trans (Nat.le_mul_of_pos_left _ (by omega)))).mpr hnd_c, ?_⟩
        rw [hc_card, Nat.mod_eq_of_lt hmul_lt]; split_ifs with hce
        · have := Nat.mul_le_mul_left c hqh; omega
        · rfl
      · have hp1 : m % 2 = 1 := Nat.odd_iff.mp hmO
        have hc_lt_h1 : c < q ^ (m / 2 + 1) := lt_of_mul_lt_mul_right
          (show c * q ^ t < q ^ (m / 2 + 1) * q ^ t by
            rw [hc_mul, ← pow_add]; exact lt_of_lt_of_le hxa_hi
              (Nat.pow_le_pow_right hq0 (by omega))) (Nat.zero_le _)
        exact ⟨(isCosetLeader_iff_not_dvd_odd_of_three_le hmO (by omega) hq hc1
            hc_lt_h1.le).mpr hnd_c, card_coset_odd_lt hmO hq hc1
            (lt_of_lt_of_le hc_lt_h1 (Nat.pow_le_pow_right hq0 (by omega)))⟩

/-- Under `m ≥ 4`, `2 ≤ q`, `lam ∣ q - 1`, `n = (q ^ m - 1) / lam`, and low-digit dominance,
`stripQ q` maps the ceiling interval injectively into coset leaders of coset size `m`. -/
theorem stripQ_isCosetLeader_and_card {m q lam n b : ℕ} [NeZero n] (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hn : n = (q ^ m - 1) / lam)
    (hb_lo : (q ^ (m - m / 2) - 1) / lam + 1 ≤ b)
    (hb_hi : b < (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam) (hgt : lowSumOffset m q lam b >
      ∑ ℓ ∈ Ico (((m / 2 : ℕ) : ℤ) - rOffset m q lam b).toNat (m / 2 + jOffset m q lam b + 1),
        digit q (lam * b) ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - rOffset m q lam b).toNat)) :
    let M_ceil := b + (q ^ (m / 2 - jOffset m q lam b) - 1) / lam -
      (lowSumOffset m q lam b + lam - 1) / lam
    (∀ a ∈ Icc b M_ceil, IsCosetLeader n q (stripQ q a) ∧
      #(ZMod.cyclotomicCoset n q (stripQ q a : ZMod n)) = m) ∧
      Set.InjOn (stripQ q) (Icc b M_ceil : Set ℕ) := by
  have hB : nonNarrowBase m q lam b := ⟨hm4, hq, hlam, hdvd, hb_lo, hb_hi⟩
  refine ⟨fun a ha ↦ nonNarrow_stripQ_leader_one hB hn hgt ha, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_⟩
  rw [mem_coe] at ha₁ ha₂; obtain ⟨hx1_lo, hx1_hi, _, _⟩ := nonNarrow_interval_digits hB ha₁
  obtain ⟨hx2_lo, hx2_hi, _, _⟩ := nonNarrow_interval_digits hB ha₂
  have hb_pos : 0 < b := (Nat.succ_pos _).trans_le hb_lo
  have ha1_pos := hb_pos.trans_le (mem_Icc.mp ha₁).1
  have ha2_pos := hb_pos.trans_le (mem_Icc.mp ha₂).1
  have hnot_lt : ∀ {u₁ u₂ : ℕ}, q ^ (m / 2 + jOffset m q lam b) ≤ lam * u₁ →
      lam * u₂ < q ^ (m / 2 + jOffset m q lam b + 1) → 0 < u₁ → 0 < u₂ →
      stripQ q u₁ = stripQ q u₂ → qVal q u₁ < qVal q u₂ → False := by
    intro u₁ u₂ hlo1 hhi2 hp1 hp2 hs hlt
    let s := stripQ q u₂; let t₁ := qVal q u₁; let t₂ := qVal q u₂
    have hm1 : s * q ^ t₁ = u₁ := by dsimp only [s, t₁]; rw [← hs]; exact stripQ_mul_pow hq hp1
    have hm2 : s * q ^ t₂ = u₂ := stripQ_mul_pow hq hp2
    have hge : q * u₁ ≤ u₂ := by
      rw [← hm1, ← hm2, mul_left_comm, ← pow_succ']
      exact Nat.mul_le_mul_left s (Nat.pow_le_pow_right (by omega) hlt)
    have hge_lam : q ^ (m / 2 + jOffset m q lam b + 1) ≤ lam * u₂ := by
      rw [pow_succ']; exact (Nat.mul_le_mul_left q hlo1).trans
        (by rw [mul_left_comm]; exact Nat.mul_le_mul_left lam hge)
    omega
  have ht_eq : qVal q a₁ = qVal q a₂ := le_antisymm
    (not_lt.mp (hnot_lt hx2_lo hx1_hi ha2_pos ha1_pos heq.symm))
    (not_lt.mp (hnot_lt hx1_lo hx2_hi ha1_pos ha2_pos heq))
  rw [← stripQ_mul_pow hq ha1_pos, ← stripQ_mul_pow hq ha2_pos, heq, ht_eq]
private lemma card_genCosetUnion_of_le_M_ceil {m q lam n b d : ℕ} [NeZero n]
    (hB : nonNarrowBase m q lam b) (hn : n = (q ^ m - 1) / lam)
    (hgt : lowSumOffset m q lam b > upperMirOffset m q lam b)
    (hsub : Ico b (b + (d - 1)) ⊆ Icc b (ceilEndOffset m q lam b)) :
    #(genCosetUnion n q b d) = m * (d - 1) := by
  rcases hB with ⟨hm4, hq, hlam, hdvd, hb_lo, hb_hi⟩; obtain ⟨hlead_card, hinj⟩ :=
    stripQ_isCosetLeader_and_card (n := n) hm4 hq hlam hdvd hn hb_lo hb_hi hgt
  have hcop := (orderOf_of_eq_pow_sub_one_div (by omega : 1 ≤ m) hlam hdvd hq hn).1.symm
  have hb_pos : 0 < b := (Nat.succ_pos _).trans_le hb_lo
  have hdisj : (Ico b (b + (d - 1)) : Set ℕ).PairwiseDisjoint
      (fun a ↦ ZMod.cyclotomicCoset n q (a : ZMod n)) := by
    intro a₁ ha₁ a₂ ha₂ hne; rw [mem_coe] at ha₁ ha₂
    have hl₁ := (hlead_card a₁ (hsub ha₁)).1; have hl₂ := (hlead_card a₂ (hsub ha₂)).1
    rw [Function.onFun,
      cyclotomicCoset_stripQ hq hcop (hb_pos.trans_le (mem_Icc.mp (hsub ha₁)).1),
      cyclotomicCoset_stripQ hq hcop (hb_pos.trans_le (mem_Icc.mp (hsub ha₂)).1)]
    exact pairwiseDisjoint_cyclotomicCoset_cosetLeaderSet (c := 0) (d := n - 1) hcop
      (mem_coe.mpr (mem_cosetLeaderSet.mpr ⟨Nat.zero_le _, by have := hl₁.lt; omega, hl₁⟩))
      (mem_coe.mpr (mem_cosetLeaderSet.mpr ⟨Nat.zero_le _, by have := hl₂.lt; omega, hl₂⟩))
      (fun hs ↦ hne (hinj (hsub ha₁) (hsub ha₂) hs))
  rw [genCosetUnion_eq_biUnion, card_biUnion hdisj, sum_congr rfl fun a ha ↦ (congrArg card
    (cyclotomicCoset_stripQ hq hcop (hb_pos.trans_le (mem_Icc.mp (hsub ha)).1))).trans
    (hlead_card a (hsub ha)).2, sum_const, Nat.card_Ico, smul_eq_mul, Nat.add_sub_cancel_left,
    mul_comm]
/-- **Non-narrow-sense BCH dimension formula**: on the floor range,
`dim(bchCode F n β δ b) = n - m * (δ - 1)`. -/
theorem finrank_bchCode_nonNarrowSense (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m lam n b δ : ℕ} [NeZero n] (hm4 : 4 ≤ m) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ Fintype.card F - 1) (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E}
    (hβ : IsPrimitiveRoot β n) (hb_lo : (Fintype.card F ^ (m - m / 2) - 1) / lam + 1 ≤ b)
    (hb_hi : b < (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hgt : lowSumOffset m (Fintype.card F) lam b >
      ∑ ℓ ∈ Ico (((m / 2 : ℕ) : ℤ) - rOffset m (Fintype.card F) lam b).toNat
          (m / 2 + jOffset m (Fintype.card F) lam b + 1), digit (Fintype.card F) (lam * b) ℓ *
        Fintype.card F ^ (ℓ - (((m / 2 : ℕ) : ℤ) - rOffset m (Fintype.card F) lam b).toNat))
    (hδ_lo : 2 ≤ δ) (hδ_hi : δ ≤
      (Fintype.card F ^ (m / 2 - jOffset m (Fintype.card F) lam b) - 1) / lam -
        lowSumOffset m (Fintype.card F) lam b / lam + 1) :
    Module.finrank F (bchCode F n β δ b) = n - m * (δ - 1) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨hn_pos, _⟩ := pos_and_mul_eq_pow_sub_one (by omega : 1 ≤ m) hlam hdvd hq hn
  let _ : NeZero n := ⟨hn_pos.ne'⟩; let S := lowSumOffset m (Fintype.card F) lam b
  have hCS_le := ceil_lowSumOffset_le_div (m := m) (b := b) hq hlam hdvd
  have hceil_le : (S + lam - 1) / lam ≤ S / lam + 1 :=
    (Nat.div_le_div_right (Nat.sub_le (S + lam) 1)).trans_eq (Nat.add_div_right S hlam)
  rw [finrank_bchCode F hβ δ b, card_genCosetUnion_of_le_M_ceil
    ⟨hm4, hq, hlam, hdvd, hb_lo, hb_hi⟩ hn hgt (fun a ha ↦ by
      rw [mem_Ico] at ha; rw [mem_Icc]
      dsimp only [ceilEndOffset, S] at hCS_le hceil_le hδ_hi ha ⊢; omega)]
/-- **Non-narrow-sense BCH Bose-distance formula (sharp ceiling bound)**: on the ceiling range,
`bchBoseDistance F n β δ b = δ`. -/
theorem bchBoseDistance_nonNarrowSense (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m lam n b δ : ℕ} [NeZero n] (hm4 : 4 ≤ m) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ Fintype.card F - 1) (hn : n = (Fintype.card F ^ m - 1) / lam) {β : E}
    (hβ : IsPrimitiveRoot β n) (hb_lo : (Fintype.card F ^ (m - m / 2) - 1) / lam + 1 ≤ b)
    (hb_hi : b < (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hgt : lowSumOffset m (Fintype.card F) lam b >
      ∑ ℓ ∈ Ico (((m / 2 : ℕ) : ℤ) - rOffset m (Fintype.card F) lam b).toNat
          (m / 2 + jOffset m (Fintype.card F) lam b + 1), digit (Fintype.card F) (lam * b) ℓ *
        Fintype.card F ^ (ℓ - (((m / 2 : ℕ) : ℤ) - rOffset m (Fintype.card F) lam b).toNat))
    (hδ_lo : 2 ≤ δ) (hδ_hi : δ ≤
      (Fintype.card F ^ (m / 2 - jOffset m (Fintype.card F) lam b) - 1) / lam -
        (lowSumOffset m (Fintype.card F) lam b + lam - 1) / lam + 1) :
    bchBoseDistance F n β δ b = δ := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨hn_pos, hmul_n⟩ := pos_and_mul_eq_pow_sub_one (by omega : 1 ≤ m) hlam hdvd hq hn
  let _ : NeZero n := ⟨hn_pos.ne'⟩; let q := Fintype.card F; let K := m / 2 - jOffset m q lam b
  have hB : nonNarrowBase m (Fintype.card F) lam b := ⟨hm4, hq, hlam, hdvd, hb_lo, hb_hi⟩
  have hCS_le := ceil_lowSumOffset_le_div (m := m) (b := b) hq hlam hdvd
  have hδn : δ < n := by
    have hK1 : 1 ≤ K := (nonNarrow_param_bounds hB).2.2.1
    have h1 := Nat.mul_le_mul_left lam (hδ_hi.trans (Nat.add_le_add_right (Nat.sub_le _ _) 1))
    rw [mul_add, mul_one, Nat.mul_div_cancel' (dvd_pow_sub_one_of_dvd hdvd K)] at h1
    have hqm : 4 * q ^ K ≤ q ^ m := (Nat.mul_le_mul_right _ (show 4 ≤ q ^ 2 by nlinarith)).trans
      ((pow_add q 2 K).symm ▸ Nat.pow_le_pow_right (by omega) (by omega))
    have hlam_qK : lam < q ^ K := (Nat.le_of_dvd (by omega) hdvd).trans_lt
      ((by omega : q - 1 < q).trans_le (Nat.le_self_pow (by omega) q))
    exact Nat.lt_of_mul_lt_mul_left (a := lam) (by dsimp only [q] at hqm h1 hlam_qK; omega)
  have hsub {d : ℕ} (hd : d ≤ δ + 1) : Ico b (b + (d - 1)) ⊆ Icc b (ceilEndOffset m q lam b) :=
    fun a ha ↦ by
      rw [mem_Ico] at ha; rw [mem_Icc]
      dsimp only [ceilEndOffset, q, K] at hCS_le hδ_hi ha ⊢; omega
  have hc1 := card_genCosetUnion_of_le_M_ceil (d := δ) hB hn hgt (hsub (Nat.le_succ δ))
  have hc2 := card_genCosetUnion_of_le_M_ceil (d := δ + 1) hB hn hgt (hsub le_rfl)
  refine bchBoseDistance_eq_self_of_ssubset F hβ hδ_lo hδn
    (Finset.ssubset_iff_subset_ne.mpr ⟨genCosetUnion_mono (Nat.le_succ δ), fun heq ↦ ?_⟩)
  have hce := congrArg card heq; rw [hc1, hc2, Nat.add_sub_cancel] at hce
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hce; omega
/-- When `lam ∣ lowSumOffset` (in particular for `lam = 1`), `bchBoseDistance F n β δ b = δ`
holds on the floor range `2 ≤ δ ≤ (q ^ (m / 2 - jOffset) - 1) / lam - lowSumOffset / lam + 1`. -/
theorem bchBoseDistance_nonNarrowSense_of_dvd (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m lam n b δ : ℕ} [NeZero n] (hm4 : 4 ≤ m)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ Fintype.card F - 1) (hn : n = (Fintype.card F ^ m - 1) / lam)
    {β : E} (hβ : IsPrimitiveRoot β n)
    (hb_lo : (Fintype.card F ^ (m - m / 2) - 1) / lam + 1 ≤ b)
    (hb_hi : b < (Fintype.card F ^ ((2 * m - 1) / 3 + 1) - 1) / lam)
    (hgt : lowSumOffset m (Fintype.card F) lam b >
      ∑ ℓ ∈ Ico (((m / 2 : ℕ) : ℤ) - rOffset m (Fintype.card F) lam b).toNat
          (m / 2 + jOffset m (Fintype.card F) lam b + 1), digit (Fintype.card F) (lam * b) ℓ *
        Fintype.card F ^ (ℓ - (((m / 2 : ℕ) : ℤ) - rOffset m (Fintype.card F) lam b).toNat))
    (hdvd_S : lam ∣ lowSumOffset m (Fintype.card F) lam b) (hδ_lo : 2 ≤ δ)
    (hδ_hi : δ ≤ (Fintype.card F ^ (m / 2 - jOffset m (Fintype.card F) lam b) - 1) / lam -
      lowSumOffset m (Fintype.card F) lam b / lam + 1) : bchBoseDistance F n β δ b = δ := by
  rcases hdvd_S with ⟨k, hk⟩
  have hceq : (lowSumOffset m (Fintype.card F) lam b + lam - 1) / lam =
      lowSumOffset m (Fintype.card F) lam b / lam := by
    rw [hk, Nat.mul_div_right k hlam, show lam * k + lam - 1 = (lam - 1) + lam * k by omega,
      Nat.add_mul_div_left _ _ hlam, Nat.div_eq_of_lt (by omega), zero_add]
  exact bchBoseDistance_nonNarrowSense F hm4 hlam hdvd hn hβ hb_lo hb_hi hgt hδ_lo (hceq ▸ hδ_hi)

/-! ### Counterexample to unrepaired floor-bound Bose distance and code examples -/

/-- Over `GaloisField 2 2` (`q = 4`), `m = 4`, `lam = 3`, `n = 85`, `b = 6`, and `δ = 6`, all
standing and low-digit dominance hypotheses hold on the floor range, yet `bchCode F 85 β 6 6` has
dimension `65` and Bose distance `7 ≠ 6`. -/
theorem counterexample_nonNarrowSense_boseDistance_floor :
    let F := GaloisField 2 2; let _ : Fintype F := Fintype.ofFinite F; let q := Nat.card F
    (q = 4 ∧ (3 ∣ q - 1) ∧ 85 = (q ^ 4 - 1) / 3 ∧
      (q ^ (4 - 4 / 2) - 1) / 3 + 1 ≤ 6 ∧ 6 < (q ^ ((2 * 4 - 1) / 3 + 1) - 1) / 3 ∧
      lowSumOffset 4 q 3 6 > ∑ ℓ ∈ Ico (((4 / 2 : ℕ) : ℤ) - rOffset 4 q 3 6).toNat
          (4 / 2 + jOffset 4 q 3 6 + 1),
        digit q (3 * 6) ℓ * q ^ (ℓ - (((4 / 2 : ℕ) : ℤ) - rOffset 4 q 3 6).toNat) ∧
      2 ≤ 6 ∧ 6 ≤ (q ^ (4 / 2 - jOffset 4 q 3 6) - 1) / 3 - lowSumOffset 4 q 3 6 / 3 + 1) ∧
    ∀ {E : Type*} [Field E] [Algebra F E] {β : E},
      IsPrimitiveRoot β 85 → Module.finrank F (bchCode F 85 β 6 6) = 65 ∧
        bchBoseDistance F 85 β 6 6 = 7 ∧ bchBoseDistance F 85 β 6 6 ≠ 6 := by
  dsimp only
  have hj : jOffset 4 4 3 6 = 0 := by
    rw [jOffset_def]; exact logOffset_eq_zero (by omega) (by norm_num) (by norm_num)
  have hr : rOffset 4 4 3 6 = 0 := by
    rw [rOffset_def]; exact minPosShift_eq_zero_of_logOffset_zero ⟨2, rfl⟩ (by omega)
      (by norm_num) (by simpa [jOffset_def] using hj)
  have hS : lowSumOffset 4 4 3 6 = 2 := by
    rw [lowSumOffset_def, hj, show 4 / 2 - 0 = 2 by rfl, sum_digit_mul_pow (by omega)]; norm_num
  have hnat4 : Nat.card (GaloisField 2 2) = 4 := by simpa using GaloisField.card 2 2 (by norm_num)
  have hgt4 : lowSumOffset 4 4 3 6 > ∑ ℓ ∈ Ico (((4 / 2 : ℕ) : ℤ) - rOffset 4 4 3 6).toNat
        (4 / 2 + jOffset 4 4 3 6 + 1),
      digit 4 (3 * 6) ℓ * 4 ^ (ℓ - (((4 / 2 : ℕ) : ℤ) - rOffset 4 4 3 6).toNat) := by
    rw [hj, hr, hS]; simp only [show (((4 / 2 : ℕ) : ℤ) - 0).toNat = 2 by rfl,
      show 4 / 2 + 0 + 1 = 3 by rfl, show Ico 2 3 = {2} by rfl, sum_singleton, Nat.sub_self,
      pow_zero, mul_one, digit_def]; norm_num
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  refine ⟨by rw [hnat4]; exact ⟨rfl, by norm_num, by norm_num, by norm_num, by norm_num, hgt4,
      by norm_num, by rw [hj, hS]; norm_num⟩, fun {E} _ _ {β} hβ ↦ ?_⟩
  have hq4 : Fintype.card (GaloisField 2 2) = 4 := Nat.card_eq_fintype_card.symm.trans hnat4
  have hdim : Module.finrank (GaloisField 2 2) (bchCode (GaloisField 2 2) 85 β 6 6) = 65 :=
    finrank_bchCode_nonNarrowSense (GaloisField 2 2) (m := 4) (lam := 3) (n := 85) (b := 6)
      (δ := 6) (by omega) (by omega) (by rw [hq4]) (by rw [hq4]; norm_num) hβ
      (by rw [hq4]; norm_num) (by rw [hq4]; norm_num) (by rwa [hq4]) (by omega)
      (by rw [hq4, hj, hS]; norm_num)
  have h11_mem : (11 : ZMod 85) ∈ ZMod.cyclotomicCoset 85 4 (6 : ZMod 85) :=
    ZMod.mem_cyclotomicCoset.mpr ⟨2, by decide⟩
  have hU67 : genCosetUnion 85 4 6 6 = genCosetUnion 85 4 6 7 := by
    refine le_antisymm (genCosetUnion_mono (by omega)) fun x hx ↦ ?_
    rcases mem_genCosetUnion.mp hx with ⟨a, ha, hxa⟩; rw [mem_Ico] at ha
    rcases eq_or_lt_of_le (show a ≤ 11 by omega) with rfl | hlt
    · exact mem_genCosetUnion.mpr ⟨6, mem_Ico.mpr ⟨by omega, by omega⟩,
        ZMod.cyclotomicCoset_subset_of_mem h11_mem hxa⟩
    · exact mem_genCosetUnion.mpr ⟨a, mem_Ico.mpr ⟨ha.1, hlt⟩, hxa⟩
  have hcode67 : bchCode (GaloisField 2 2) 85 β 6 6 = bchCode (GaloisField 2 2) 85 β 7 6 :=
    (bchCode_eq_iff_genCosetUnion_eq (GaloisField 2 2) hβ).mpr (by simpa only [hq4] using hU67)
  have h12_not : (12 : ZMod 85) ∉ genCosetUnion 85 4 6 7 := by
    rw [mem_genCosetUnion]; rintro ⟨a, ha, h12a⟩; rcases mem_Ico.mp ha with ⟨ha6, ha_hi⟩
    rcases ZMod.mem_cyclotomicCoset.mp h12a with ⟨i, hi⟩
    rw [← Nat.div_add_mod i 4, pow_add, pow_mul, show ((4 : ℕ) : ZMod 85) ^ 4 = 1 by decide,
      one_pow, one_mul] at hi
    set r := i % 4; have hr : r < 4 := Nat.mod_lt i (by omega)
    have ha12 : a < 12 := by omega
    interval_cases a <;> interval_cases r <;> revert hi <;> decide
  have hssub78 : genCosetUnion 85 (Fintype.card (GaloisField 2 2)) 6 7 ⊂
      genCosetUnion 85 (Fintype.card (GaloisField 2 2)) 6 8 := by
    rw [hq4, Finset.ssubset_iff_subset_ne]
    refine ⟨genCosetUnion_mono (by omega), fun heq ↦ h12_not (heq ▸ mem_genCosetUnion.mpr
      ⟨12, mem_Ico.mpr ⟨by omega, by omega⟩, ZMod.self_mem_cyclotomicCoset 85 4 _⟩)⟩
  have hbose7 := bchBoseDistance_eq_self_of_ssubset (GaloisField 2 2) hβ (by omega) (by omega)
    hssub78
  have hbose6 : bchBoseDistance (GaloisField 2 2) 85 β 6 6 = 7 := le_antisymm
    (bchBoseDistance_le_of_eq (by omega) (by omega) fun d' hd2 hdn heq ↦ by
      rw [← hbose7]; exact le_bchBoseDistance_of_eq hd2 hdn (hcode67.symm.trans heq))
    (le_bchBoseDistance_of_eq (d' := 7) (by omega) (by omega) hcode67)
  exact ⟨hdim, hbose6, by omega⟩
/-- Existence of a finite extension `E` of `GaloisField 2 2` and primitive `85`-th root `β : E`
witnessing `bchBoseDistance (GaloisField 2 2) 85 β 6 6 = 7`. -/
theorem exists_counterexample_nonNarrowSense_boseDistance :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (GaloisField 2 2) E) (β : E),
      IsPrimitiveRoot β 85 ∧
        Module.finrank (GaloisField 2 2) (bchCode (GaloisField 2 2) 85 β 6 6) = 65 ∧
        bchBoseDistance (GaloisField 2 2) 85 β 6 6 = 7 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hq4 : Fintype.card (GaloisField 2 2) = 4 :=
    Nat.card_eq_fintype_card.symm.trans (by simpa using GaloisField.card 2 2 (by norm_num))
  obtain ⟨E, fField, fFin, fAlg, _, β, _, _, hβ, _⟩ :=
    exists_primitiveElement_and_primitiveRoot (GaloisField 2 2) (m := 4) (lam := 3)
      (by omega) (by omega) (by rw [hq4])
  rw [hq4, show (4 ^ 4 - 1) / 3 = 85 by norm_num] at hβ
  let _ : Field E := fField; let _ : Fintype E := fFin; let _ : Algebra _ E := fAlg
  obtain ⟨hdim, hbose, _⟩ := counterexample_nonNarrowSense_boseDistance_floor.2 hβ
  exact ⟨E, fField, fFin, fAlg, β, hβ, hdim, hbose⟩
private lemma bchCode_two_params_of_card_coset {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] {n m b : ℕ} [NeZero n]
    (h2n : 2 ≤ n) (hmn : m < n) {β : E} (hβ : IsPrimitiveRoot β n)
    (hcard : #(ZMod.cyclotomicCoset n (Fintype.card F) (b : ZMod n)) = m)
    (hsphere : Fintype.card F ^ m < 1 + n * (Fintype.card F - 1)) :
    Module.finrank F (bchCode F n β 2 b) = n - m ∧ bchBoseDistance F n β 2 b = 2 ∧
      (bchCode F n β 2 b : Set (Fin n → F)).hammingMinDist = 2 ∧
      IsDistanceOptimalLinearCode (bchCode F n β 2 b) := by
  have hdim : Module.finrank F (bchCode F n β 2 b) = n - m := by
    rw [finrank_bchCode F hβ 2 b, genCosetUnion_eq_biUnion, show b + (2 - 1) = b + 1 by rfl,
      Nat.Ico_succ_singleton, singleton_biUnion, hcard]
  have hne : bchCode F n β 2 b ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hle_d := bchBoseDistance_le_hammingMinDist hβ (b := b) (by omega) h2n hne
  have h2_le := le_bchBoseDistance (F := F) (β := β) (b := b) (by omega) h2n
  have hsphere' : Fintype.card F ^ (n - (n - m)) < 1 + n * (Fintype.card F - 1) := by
    rwa [Nat.sub_sub_self hmn.le]
  have hd_lt3 : ¬ 3 ≤ (bchCode F n β 2 b : Set (Fin n → F)).hammingMinDist := fun hd3 ↦
    not_exists_linearCode_three_le_hammingMinDist (Nat.sub_le n m) hsphere'
      ⟨bchCode F n β 2 b, hdim.symm.le, hd3⟩
  have hd2 : (bchCode F n β 2 b : Set (Fin n → F)).hammingMinDist = 2 := by omega
  exact ⟨hdim, by omega, hd2,
    isDistanceOptimalLinearCode_of_hammingMinDist_eq_two hd2 (hdim ▸ hsphere')⟩
/-- For `Fintype.card F = 3` and `b ∈ [11, 17] ∪ [21, 25]`, `bchCode F 80 β 2 b` has parameters
`[80, 76, 2]` and is distance-optimal. -/
theorem example_nonNarrowSense_ternary_80 (F : Type*) {E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] (hq3 : Fintype.card F = 3)
    {β : E} (hβ : IsPrimitiveRoot β 80) {b : ℕ} (hb : b ∈ Icc 11 17 ∪ Icc 21 25) :
    Module.finrank F (bchCode F 80 β 2 b) = 76 ∧ bchBoseDistance F 80 β 2 b = 2 ∧
      (bchCode F 80 β 2 b : Set (Fin 80 → F)).hammingMinDist = 2 ∧
      IsDistanceOptimalLinearCode (bchCode F 80 β 2 b) := by
  simp only [mem_union, mem_Icc] at hb
  have hc := card_coset_even_lt_of_four_le (m := 4) (q := 3) (a := b) ⟨2, rfl⟩ (by omega)
    (by omega) (by omega) (by norm_num; omega)
  rw [show 3 ^ 4 - 1 = 80 by norm_num, show 4 / 2 = 2 by rfl,
    ite_eq_right_iff.mpr (by omega)] at hc
  exact bchCode_two_params_of_card_coset (m := 4) (by omega) (by omega) hβ (hq3 ▸ hc)
    (by rw [hq3]; norm_num)
/-- For `Fintype.card F = 4` and `b ∈ [18, 30] ∪ [35, 46] ∪ [52, 62]`, `bchCode F 255 β 2 b` has
parameters `[255, 251, 2]` and is distance-optimal. -/
theorem example_nonNarrowSense_quaternary_255 (F : Type*) {E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] (hq4 : Fintype.card F = 4)
    {β : E} (hβ : IsPrimitiveRoot β 255) {b : ℕ} (hb : b ∈ Icc 18 30 ∪ Icc 35 46 ∪ Icc 52 62) :
    Module.finrank F (bchCode F 255 β 2 b) = 251 ∧ bchBoseDistance F 255 β 2 b = 2 ∧
      (bchCode F 255 β 2 b : Set (Fin 255 → F)).hammingMinDist = 2 ∧
      IsDistanceOptimalLinearCode (bchCode F 255 β 2 b) := by
  simp only [mem_union, mem_Icc] at hb
  have hc := card_coset_even_lt_of_four_le (m := 4) (q := 4) (a := b) ⟨2, rfl⟩ (by omega)
    (by omega) (by omega) (by norm_num; omega)
  rw [show 4 ^ 4 - 1 = 255 by norm_num, show 4 / 2 = 2 by rfl,
    ite_eq_right_iff.mpr (by omega)] at hc
  exact bchCode_two_params_of_card_coset (m := 4) (by omega) (by omega) hβ (hq4 ▸ hc)
    (by rw [hq4]; norm_num)

end Papers.arxiv_2510_02020
