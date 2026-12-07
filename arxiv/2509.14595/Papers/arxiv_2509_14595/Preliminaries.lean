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

public import Papers.arxiv_2509_14595.MixedCompactness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel

/-!
# Structural Lemmas, Periodic Lifting, Period Obstruction, and CNF Equivalence

This module formalizes the structural reductions, lifting and period-obstruction theorems, and
conjunctive normal form (CNF) encoding equivalences for monochromatic `4`-AP avoidance on prime
and composite cycles, strictly inside `namespace Papers.arxiv_2509_14595`.

## Main declarations

- `card_fourAPSet_eq_four_iff_ne_zero`, `avoidsNondegFourAP_iff_avoidsNonzeroFourAP`,
  `card_nondegFourAPWindows`: prime-cycle non-degeneracy equivalence and `p * (p - 1)` window
  count.
- `fourAPTuple_neg_step`, `fourAPSet_neg_step`, `natCast_sub_eq_neg`, `fourAPSet_sub_step`,
  `setOf_fourAPSet_neg_step`, `setOf_fourAPSet_sub_step`, `avoidsNonzeroFourAP_iff_icc_half`,
  `card_icc_one_half_pred`, `card_image_natCast_icc_half`: step-reversal symmetry and half-step
  reduction.
- `rotWord_ne_self_of_not_zmodIsMonoFourAP_one`,
  `r_smul_ne_self_of_not_zmodIsMonoFourAP_one`,
  `r_notMem_stabilizer_of_not_zmodIsMonoFourAP_one`,
  `exists_r_smul_zero_eq_false_and_neg_one_eq_true`,
  `exists_smul_zero_eq_false_and_neg_one_eq_true`: rotational stabilizer triviality and cyclic
  boundary normalization.
- `hasCyclicRun_four_iff`, `not_hasCyclicRun_four_iff`,
  `not_hasCyclicRun_four_of_not_zmodIsMonoFourAP_one`,
  `not_zmodIsMonoFourAP_two_and_three_of_avoidsNondegFourAP`: run-length `4` exclusion and step
  `r ∈ {2, 3}` consistency check (Remark 2.1).
- `zmodIsMonoFourAP_periodicColoring_iff`, `not_isMonoFourAP_of_periodic`,
  `forall_not_isMonoFourAP_iff_of_periodic`, `avoidsMonoFourAPNondiv_periodicColoring_iff`,
  `avoidsMonoFourAPNondiv_iff_of_periodic`, `avoidsMonoFourAPNondiv_iff_mod_mul_of_periodic`:
  periodic lifting from `ZMod T` and `ZMod L` to `ℤ`.
- `modEq_and_isMonoFourAP_of_periodic_of_dvd`, `dvd_period_of_avoidsMonoFourAPNondiv`,
  `prime_le_period_of_avoidsMonoFourAPNondiv`, `isLeast_period_periodicColoring`:
  period-divides-step obstruction and minimal period `p`.
- `not_zmodIsMonoFourAP_bool_iff_clauses`, `avoidsNondegFourAP_iff_clauses`,
  `avoidsNonzeroFourAP_iff_clauses`, `avoidsNondegFourAP_prime_iff_nonzero_clauses`:
  soundness and completeness of the positive/negative `4`-clause CNF encoding.

## Source correspondence

- `\label{sec:setting}`, Remark 2.1, and
  `\label{sec:cnf}` (`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_14595

open scoped Papers.arxiv_2509_14595

/-- Scoped decidability of `MulAction.orbitRel` for any finite group acting on a subtype of
`ZMod M → Bool`. -/
scoped instance instDecidableRelOrbitRel {M : ℕ} [NeZero M] {G : Type*} [Group G]
    [Fintype G] {P : (ZMod M → Bool) → Prop} [MulAction G {w : ZMod M → Bool // P w}] :
    DecidableRel (MulAction.orbitRel G {w : ZMod M → Bool // P w}).r :=
  fun a b ↦ decidable_of_iff (∃ g : G, g • b = a) MulAction.mem_orbit_iff.symm

/-! ### 1. Non-degeneracy on prime cycles -/

section PrimeNondeg

variable {p : ℕ} [Fact p.Prime]

/-- On `ZMod p` for a prime `p ≥ 4` (equivalently `p ≥ 5`), a residue `4`-AP window `fourAPSet i d`
has `4` distinct residues if and only if its step `d` is nonzero. -/
theorem card_fourAPSet_eq_four_iff_ne_zero (hp : 4 ≤ p) {i d : ZMod p} :
    (fourAPSet i d).card = 4 ↔ d ≠ 0 := by
  refine ⟨ne_zero_of_card_fourAPSet_eq_four, fun hd ↦ card_fourAPSet_eq_four_iff.mpr ?_⟩
  intro u v huv
  simp only [fourAPTuple_apply, nsmul_eq_mul, add_right_inj] at huv
  have hcast : (u.1 : ZMod p) = (v.1 : ZMod p) := mul_right_cancel₀ hd huv
  have hu : ((u.1 : ZMod p)).val = u.1 := ZMod.val_natCast_of_lt (lt_of_lt_of_le u.2 hp)
  have hv : ((v.1 : ZMod p)).val = v.1 := ZMod.val_natCast_of_lt (lt_of_lt_of_le v.2 hp)
  exact Fin.ext (hu.symm.trans ((congrArg ZMod.val hcast).trans hv))

/-- On `ZMod p` for a prime `p ≥ 4` (equivalently `p ≥ 5`), avoiding monochromatic non-degenerate
`4`-APs is equivalent to avoiding monochromatic `4`-APs of every nonzero residue step. -/
theorem avoidsNondegFourAP_iff_avoidsNonzeroFourAP (hp : 4 ≤ p) {α : Type*} {w : ZMod p → α} :
    AvoidsNondegFourAP w ↔ AvoidsNonzeroFourAP w := by
  simp only [avoidsNondegFourAP_iff, avoidsNonzeroFourAP_iff,
    card_fourAPSet_eq_four_iff_ne_zero hp]

/-- On `ZMod p` for a prime `p ≥ 4` (equivalently `p ≥ 5`), there are exactly `p * (p - 1)`
ordered pairs `(i, d) : ZMod p × ZMod p` whose residue `4`-AP window is non-degenerate. -/
theorem card_nondegFourAPWindows (hp : 4 ≤ p) :
    Fintype.card {x : ZMod p × ZMod p // (fourAPSet x.1 x.2).card = 4} = p * (p - 1) := by
  let e : {x : ZMod p × ZMod p // (fourAPSet x.1 x.2).card = 4} ≃
      ZMod p × {d : ZMod p // d ≠ 0} :=
    { toFun := fun ⟨⟨i, d⟩, h⟩ ↦ ⟨i, ⟨d, (card_fourAPSet_eq_four_iff_ne_zero hp).mp h⟩⟩
      invFun := fun ⟨i, ⟨d, hd⟩⟩ ↦ ⟨⟨i, d⟩, (card_fourAPSet_eq_four_iff_ne_zero hp).mpr hd⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hne : Fintype.card {d : ZMod p // d ≠ 0} = p - 1 := by
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
  rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card, hne]

/-- Remark 2.1: for a prime `p ≥ 5` and a word `w` avoiding non-degenerate monochromatic `4`-APs,
neither step `r = 2` nor step `r = 3` produces a monochromatic `4`-AP in `ZMod p`. -/
theorem not_zmodIsMonoFourAP_two_and_three_of_avoidsNondegFourAP (hp : 5 ≤ p) {α : Type*}
    {w : ZMod p → α} (hw : AvoidsNondegFourAP w) (i : ZMod p) :
    ¬ ZModIsMonoFourAP w i 2 ∧ ¬ ZModIsMonoFourAP w i 3 := by
  have hnz := (avoidsNondegFourAP_iff_avoidsNonzeroFourAP (by omega)).mp hw
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  exact ⟨hnz i 2 h2, hnz i 3 h3⟩

end PrimeNondeg

/-! ### 2. Step-reversal symmetry and half-step reduction -/

section Reversal

variable {M : ℕ}

theorem fourAPTuple_neg_step (i d : ZMod M) :
    fourAPTuple (i + 3 • d) (-d) = fourAPTuple i d ∘ Fin.rev := by
  ext u
  fin_cases u <;> simp [fourAPTuple_apply] <;> ring

@[grind =]
theorem fourAPSet_neg_step (i d : ZMod M) :
    fourAPSet (i + 3 • d) (-d) = fourAPSet i d := by
  ext x
  rw [fourAPSet_def, fourAPSet_def, fourAPTuple_neg_step]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨Fin.rev u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨Fin.rev u, by simpa using hu⟩⟩

theorem natCast_sub_eq_neg {p r : ℕ} (hr : r ≤ p) :
    ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
  rw [Nat.cast_sub hr, ZMod.natCast_self, zero_sub]

theorem fourAPSet_sub_step {p r : ℕ} (hr : r ≤ p) (i : ZMod p) :
    fourAPSet (i + 3 • (r : ZMod p)) ((p - r : ℕ) : ZMod p) = fourAPSet i (r : ZMod p) := by
  rw [natCast_sub_eq_neg hr, fourAPSet_neg_step]

theorem setOf_fourAPSet_neg_step (d : ZMod M) :
    {S : Finset (ZMod M) | ∃ i : ZMod M, S = fourAPSet i d} =
      {S : Finset (ZMod M) | ∃ i : ZMod M, S = fourAPSet i (-d)} := by
  ext S
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i + 3 • d, (fourAPSet_neg_step i d).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i + 3 • (-d), by simpa using (fourAPSet_neg_step i (-d)).symm⟩

theorem setOf_fourAPSet_sub_step {p r : ℕ} (hr : r ≤ p) :
    {S : Finset (ZMod p) | ∃ i : ZMod p, S = fourAPSet i (r : ZMod p)} =
      {S : Finset (ZMod p) | ∃ i : ZMod p, S = fourAPSet i ((p - r : ℕ) : ZMod p)} := by
  rw [natCast_sub_eq_neg hr]
  exact setOf_fourAPSet_neg_step (r : ZMod p)

theorem avoidsNonzeroFourAP_iff_icc_half {p : ℕ} [NeZero p] (hp : Odd p) {α : Type*}
    {w : ZMod p → α} :
    AvoidsNonzeroFourAP w ↔
      ∀ r ∈ Finset.Icc 1 ((p - 1) / 2), ∀ i : ZMod p, ¬ ZModIsMonoFourAP w i (r : ZMod p) := by
  rw [avoidsNonzeroFourAP_iff]
  constructor
  · intro hw r hr i
    rw [Finset.mem_Icc] at hr
    have hp_pos : 0 < p := NeZero.pos p
    have hr_lt : r < p := by omega
    have hr_ne : (r : ZMod p) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hr_lt, ZMod.val_zero] at hval
      omega
    exact hw i (r : ZMod p) hr_ne
  · intro hhalf i d hd hmono
    obtain ⟨k, rfl⟩ := hp
    have hk_eq : (2 * k + 1 - 1) / 2 = k := by omega
    have hd_lt : d.val < 2 * k + 1 := d.val_lt
    have hd_pos : 0 < d.val := by
      rcases Nat.eq_zero_or_pos d.val with h0 | hpos
      · exfalso
        apply hd
        rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero]
      · exact hpos
    by_cases hle : d.val ≤ k
    · have hmem : d.val ∈ Finset.Icc 1 ((2 * k + 1 - 1) / 2) := by
        rw [hk_eq, Finset.mem_Icc]
        exact ⟨hd_pos, hle⟩
      rw [← ZMod.natCast_zmod_val d] at hmono
      exact hhalf d.val hmem i hmono
    · set r : ℕ := 2 * k + 1 - d.val
      have hmem : r ∈ Finset.Icc 1 ((2 * k + 1 - 1) / 2) := by
        rw [hk_eq, Finset.mem_Icc]
        exact ⟨by omega, by omega⟩
      have hr_cast : (r : ZMod (2 * k + 1)) = -d := by
        rw [natCast_sub_eq_neg (le_of_lt hd_lt), ZMod.natCast_zmod_val]
      have hrev : ZModIsMonoFourAP w (i + 3 • d) (r : ZMod (2 * k + 1)) := by
        rw [hr_cast]
        exact zmodIsMonoFourAP_neg_step.mpr hmono
      exact hhalf r hmem (i + 3 • d) hrev

theorem card_image_natCast_icc_half {p : ℕ} [NeZero p] :
    ((Finset.Icc 1 ((p - 1) / 2)).image (Nat.cast : ℕ → ZMod p)).card = (p - 1) / 2 := by
  have hp_pos : 0 < p := NeZero.pos p
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) ↑(Finset.Icc 1 ((p - 1) / 2)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have ha_lt : a < p := by omega
    have hb_lt : b < p := by omega
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  omega

theorem card_icc_one_half_pred (p : ℕ) : (Finset.Icc 1 ((p - 1) / 2)).card = (p - 1) / 2 := by
  rw [Nat.card_Icc]
  omega

end Reversal

/-! ### 3. Rotational stabilizer freeness and boundary normalization -/

section RotationsAndNormalization

theorem rotWord_ne_self_of_not_zmodIsMonoFourAP_one {p : ℕ} [Fact p.Prime] {α : Type*}
    {w : ZMod p → α} (hw : ∀ i : ZMod p, ¬ ZModIsMonoFourAP w i 1) {k : ZMod p} (hk : k ≠ 0) :
    rotWord k w ≠ w := by
  intro hfix
  have hstep (x : ZMod p) : w (x + k) = w x := by
    have hx := congrFun hfix (x + k)
    simpa [rotWord_apply] using hx.symm
  have hmul : ∀ n : ℕ, w ((n : ZMod p) * k) = w 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hadd : ((n + 1 : ℕ) : ZMod p) * k = (n : ZMod p) * k + k := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [hadd, hstep, ih]
  have hconst (i : ZMod p) : w i = w 0 := by
    have hi : (((i * k⁻¹).val : ZMod p) * k) = i := by
      rw [ZMod.natCast_zmod_val]
      exact inv_mul_cancel_right₀ hk i
    rw [← hi, hmul]
  exact hw 0 ⟨(hconst 0).trans (hconst _).symm, (hconst 0).trans (hconst _).symm,
    (hconst 0).trans (hconst _).symm⟩

theorem r_smul_ne_self_of_not_zmodIsMonoFourAP_one {p : ℕ} [Fact p.Prime] {w : ZMod p → Bool}
    (hw : ∀ i : ZMod p, ¬ ZModIsMonoFourAP w i 1) {k : ZMod p} (hk : k ≠ 0) :
    (DihedralGroup.r k : DihedralGroup p) • w ≠ w :=
  rotWord_ne_self_of_not_zmodIsMonoFourAP_one hw hk

theorem r_notMem_stabilizer_of_not_zmodIsMonoFourAP_one {p : ℕ} [Fact p.Prime] {w : ZMod p → Bool}
    (hw : ∀ i : ZMod p, ¬ ZModIsMonoFourAP w i 1) {k : ZMod p} (hk : k ≠ 0) :
    (DihedralGroup.r k : DihedralGroup p) ∉ MulAction.stabilizer (DihedralGroup p) w := by
  rw [MulAction.mem_stabilizer_iff]
  exact r_smul_ne_self_of_not_zmodIsMonoFourAP_one hw hk

private lemma exists_adj_true_false_of_step {M : ℕ} {w : ZMod M → Bool} {a : ZMod M}
    (ha : w a = true) :
    ∀ n : ℕ, w (a + (n : ZMod M)) = false →
      ∃ m : ℕ, w (a + (m : ZMod M)) = true ∧ w (a + ((m + 1 : ℕ) : ZMod M)) = false
  | 0, h0 => by
    simp only [Nat.cast_zero, add_zero] at h0
    exact absurd (h0.symm.trans ha) Bool.false_ne_true
  | n + 1, hn1 => by
    cases hwn : w (a + (n : ZMod M))
    · exact exists_adj_true_false_of_step ha n hwn
    · exact ⟨n, hwn, hn1⟩

theorem exists_r_smul_zero_eq_false_and_neg_one_eq_true {M : ℕ} [NeZero M] {w : ZMod M → Bool}
    (hw : ∃ i j : ZMod M, w i ≠ w j) :
    ∃ k : ZMod M,
      ((DihedralGroup.r k : DihedralGroup M) • w) 0 = false ∧
        ((DihedralGroup.r k : DihedralGroup M) • w) (-1) = true := by
  obtain ⟨i, j, hij⟩ := hw
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : ZMod M, w a = true ∧ w b = false := by
    cases hi : w i <;> cases hj : w j
    · exact absurd (hi.trans hj.symm) hij
    · exact ⟨j, i, hj, hi⟩
    · exact ⟨i, j, hi, hj⟩
    · exact absurd (hi.trans hj.symm) hij
  have hb_step : w (a + (((b - a).val : ℕ) : ZMod M)) = false := by
    rwa [ZMod.natCast_zmod_val, add_sub_cancel]
  obtain ⟨m, hm_true, hm_false⟩ := exists_adj_true_false_of_step ha (b - a).val hb_step
  refine ⟨-(a + ((m + 1 : ℕ) : ZMod M)), ?_, ?_⟩
  · simpa [r_smul_apply] using hm_false
  · have hidx : (-1 : ZMod M) - -(a + ((m + 1 : ℕ) : ZMod M)) = a + (m : ZMod M) := by
      rw [Nat.cast_add, Nat.cast_one]
      abel
    rw [r_smul_apply, hidx]
    exact hm_true

theorem exists_smul_zero_eq_false_and_neg_one_eq_true {M : ℕ} [NeZero M] {w : ZMod M → Bool}
    (hw : ∃ i j : ZMod M, w i ≠ w j) :
    ∃ g : DihedralGroup M × Equiv.Perm Bool, (g • w) 0 = false ∧ (g • w) (-1) = true := by
  obtain ⟨k, hk0, hk1⟩ := exists_r_smul_zero_eq_false_and_neg_one_eq_true hw
  exact ⟨(DihedralGroup.r k, 1), by simpa using hk0, by simpa using hk1⟩

end RotationsAndNormalization

/-! ### 4. Exclusion of cyclic runs of four equal colors -/

section CyclicRun

variable {M : ℕ} {α : Type*}

theorem hasCyclicRun_four_iff {w : ZMod M → α} :
    HasCyclicRun w 4 ↔ ∃ i : ZMod M, ZModIsMonoFourAP w i 1 := by
  rw [hasCyclicRun_iff]
  constructor
  · rintro ⟨i, b, hb⟩
    refine ⟨i, ?_⟩
    have h0 : w i = b := by simpa using hb 0
    have h1 : w (i + 1) = b := by simpa using hb 1
    have h2 : w (i + 2 • (1 : ZMod M)) = b := by simpa [two_nsmul, one_add_one_eq_two] using hb 2
    have h3 : w (i + 3 • (1 : ZMod M)) = b := by
      have hcast : ((3 : ℕ) : ZMod M) = 3 • (1 : ZMod M) := by simp
      simpa [hcast] using hb 3
    exact ⟨h0.trans h1.symm, h0.trans h2.symm, h0.trans h3.symm⟩
  · rintro ⟨i, h1, h2, h3⟩
    refine ⟨i, w i, fun u ↦ ?_⟩
    fin_cases u
    · simp
    · simpa using h1.symm
    · simpa [two_nsmul, one_add_one_eq_two] using h2.symm
    · have hcast : ((3 : ℕ) : ZMod M) = 3 • (1 : ZMod M) := by simp
      simpa [hcast] using h3.symm

theorem not_hasCyclicRun_four_iff {w : ZMod M → α} :
    ¬ HasCyclicRun w 4 ↔ ∀ i : ZMod M, ¬ ZModIsMonoFourAP w i 1 := by
  rw [hasCyclicRun_four_iff]
  push Not
  rfl

theorem not_hasCyclicRun_four_of_not_zmodIsMonoFourAP_one {w : ZMod M → α}
    (hw : ∀ i : ZMod M, ¬ ZModIsMonoFourAP w i 1) : ¬ HasCyclicRun w 4 :=
  not_hasCyclicRun_four_iff.mpr hw

end CyclicRun

/-! ### 5. Periodic lifting -/

section PeriodicLifting

variable {α : Type*}

@[grind =]
theorem zmodIsMonoFourAP_periodicColoring_iff {T : ℕ} {w : ZMod T → α} {a d : ℤ} :
    IsMonoFourAP (periodicColoring w) a d ↔ ZModIsMonoFourAP w (a : ZMod T) (d : ZMod T) := by
  simp [isMonoFourAP_iff, zmodIsMonoFourAP_iff, periodicColoring_apply, nsmul_eq_mul]

theorem forall_not_isMonoFourAP_periodicColoring_iff {T : ℕ} {w : ZMod T → α} {d : ℤ} :
    (∀ a : ℤ, ¬ IsMonoFourAP (periodicColoring w) a d) ↔
      ∀ i : ZMod T, ¬ ZModIsMonoFourAP w i (d : ZMod T) := by
  simp only [zmodIsMonoFourAP_periodicColoring_iff]
  exact ⟨fun h i ↦ let ⟨a, ha⟩ := ZMod.intCast_surjective i; ha ▸ h a, fun h a ↦ h (a : ZMod T)⟩

@[grind =]
theorem avoidsMonoFourAPNondiv_periodicColoring_iff {p : ℕ} (w : ZMod p → α) :
    AvoidsMonoFourAPNondiv p (periodicColoring w) ↔ AvoidsNonzeroFourAP w := by
  rw [avoidsMonoFourAPNondiv_iff, avoidsNonzeroFourAP_iff]
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, zmodIsMonoFourAP_periodicColoring_iff]
  constructor
  · intro h i r hr
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨d, rfl⟩ := ZMod.intCast_surjective r
    exact h a d hr
  · intro h a d hd
    exact h (a : ZMod p) (d : ZMod p) hd

theorem not_isMonoFourAP_of_periodic {T : ℕ} (hT : 1 ≤ T) {c : ℤ → α}
    (hper : Function.Periodic c (T : ℤ)) {d : ℤ}
    (hw : ∀ i : ZMod T, ¬ ZModIsMonoFourAP (fun j : ZMod T ↦ c j.val) i (d : ZMod T)) :
    ∀ a : ℤ, ¬ IsMonoFourAP c a d := by
  have : NeZero T := ⟨by omega⟩
  rw [periodic_eq_periodicColoring hper]
  exact forall_not_isMonoFourAP_periodicColoring_iff.mpr hw

theorem forall_not_isMonoFourAP_iff_of_periodic {T : ℕ} (hT : 1 ≤ T) {c : ℤ → α}
    (hper : Function.Periodic c (T : ℤ)) {d : ℤ} :
    (∀ a : ℤ, ¬ IsMonoFourAP c a d) ↔
      ∀ i : ZMod T, ¬ ZModIsMonoFourAP (fun j : ZMod T ↦ c j.val) i (d : ZMod T) := by
  have : NeZero T := ⟨by omega⟩
  conv_lhs => rw [periodic_eq_periodicColoring hper]
  exact forall_not_isMonoFourAP_periodicColoring_iff

theorem avoidsMonoFourAPNondiv_iff_of_periodic {p : ℕ} (hp : 1 ≤ p) {c : ℤ → α}
    (hper : Function.Periodic c (p : ℤ)) :
    AvoidsMonoFourAPNondiv p c ↔ AvoidsNonzeroFourAP (fun i : ZMod p ↦ c i.val) := by
  have : NeZero p := ⟨by omega⟩
  conv_lhs => rw [periodic_eq_periodicColoring hper]
  exact avoidsMonoFourAPNondiv_periodicColoring_iff _

theorem avoidsMonoFourAPNondiv_iff_mod_mul_of_periodic {p L : ℕ} (hL : 1 ≤ L) (hdvd : p ∣ L)
    {c : ℤ → α} (hper : Function.Periodic c (p : ℤ)) :
    AvoidsMonoFourAPNondiv p c ↔
      ∀ i r : ZMod L, ¬ p ∣ r.val → ¬ ZModIsMonoFourAP (fun j : ZMod L ↦ c j.val) i r := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨k, rfl⟩ := hdvd
  have hperL : Function.Periodic c ((p * k : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.mul_comm]
    exact hper.int_mul (k : ℤ)
  conv_lhs => rw [periodic_eq_periodicColoring hperL, avoidsMonoFourAPNondiv_iff]
  simp only [zmodIsMonoFourAP_periodicColoring_iff]
  constructor
  · intro h i r hndvd
    have hr_cast : ((r.val : ℤ) : ZMod (p * k)) = r := by simp
    have hi_cast : ((i.val : ℤ) : ZMod (p * k)) = i := by simp
    have hndvdZ : ¬ (p : ℤ) ∣ (r.val : ℤ) := by exact_mod_cast hndvd
    simpa only [hi_cast, hr_cast] using h (i.val : ℤ) (r.val : ℤ) hndvdZ
  · intro h a d hndvd
    apply h (a : ZMod (p * k)) (d : ZMod (p * k))
    intro hdvd_val
    apply hndvd
    have hmod : (((d : ZMod (p * k)).val : ℤ) : ZMod (p * k)) = (d : ZMod (p * k)) := by simp
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
    have hp_dvd_sub : (p : ℤ) ∣ d - ((d : ZMod (p * k)).val : ℤ) :=
      dvd_trans ⟨(k : ℤ), by push_cast; ring⟩ hmod
    have hp_dvd_val : (p : ℤ) ∣ ((d : ZMod (p * k)).val : ℤ) :=
      Int.natCast_dvd_natCast.mpr hdvd_val
    simpa using dvd_add hp_dvd_sub hp_dvd_val

end PeriodicLifting

/-! ### 6. Period-divides-step obstruction and minimal period -/

section PeriodObstruction

variable {α : Type*}

theorem modEq_and_isMonoFourAP_of_periodic_of_dvd {T : ℕ} {c : ℤ → α}
    (hper : Function.Periodic c (T : ℤ)) {d : ℤ} (hd : (T : ℤ) ∣ d) (i : ℤ) :
    (∀ u : Fin 4, i + (u.1 : ℤ) * d ≡ i [ZMOD (T : ℤ)]) ∧ IsMonoFourAP c i d := by
  have hmod (u : Fin 4) : i + (u.1 : ℤ) * d ≡ i [ZMOD (T : ℤ)] := by
    obtain ⟨m, rfl⟩ := hd
    rw [Int.modEq_iff_dvd]
    refine ⟨-(u.1 : ℤ) * m, ?_⟩
    ring
  refine ⟨hmod, isMonoFourAP_iff_forall_fin4.mpr fun u ↦ periodic_eq_of_modEq hper (hmod u)⟩

theorem dvd_period_of_avoidsMonoFourAPNondiv {p T : ℕ} {c : ℤ → α}
    (hper : Function.Periodic c (T : ℤ)) (havoid : AvoidsMonoFourAPNondiv p c) :
    p ∣ T := by
  by_contra hndvd
  have hndvdZ : ¬ (p : ℤ) ∣ (T : ℤ) := by exact_mod_cast hndvd
  have hmono : IsMonoFourAP c 0 (T : ℤ) :=
    (modEq_and_isMonoFourAP_of_periodic_of_dvd hper dvd_rfl 0).2
  exact havoid 0 (T : ℤ) hndvdZ hmono

theorem prime_le_period_of_avoidsMonoFourAPNondiv {p T : ℕ} (hp : p.Prime) (hT : 1 ≤ T)
    {c : ℤ → α} (hper : Function.Periodic c (T : ℤ)) (havoid : AvoidsMonoFourAPNondiv p c) :
    p ≤ T := by
  by_contra! hlt
  have hcop : p.Coprime T := Nat.coprime_of_lt_prime (by omega) hlt hp
  have hndvd : ¬ p ∣ T := hp.coprime_iff_not_dvd.mp hcop
  exact hndvd (dvd_period_of_avoidsMonoFourAPNondiv hper havoid)

theorem isLeast_period_periodicColoring {p : ℕ} (hp : p.Prime) {w : ZMod p → α}
    (hw : AvoidsNonzeroFourAP w) :
    IsLeast {T : ℕ | 1 ≤ T ∧ Function.Periodic (periodicColoring w) (T : ℤ)} p := by
  refine ⟨⟨hp.one_lt.le, periodic_periodicColoring w⟩, ?_⟩
  rintro T ⟨hT, hper⟩
  exact prime_le_period_of_avoidsMonoFourAPNondiv hp hT hper
    ((avoidsMonoFourAPNondiv_periodicColoring_iff w).mpr hw)

end PeriodObstruction

/-! ### 7. CNF encoding soundness and completeness -/

section CNF

variable {M : ℕ}

theorem not_zmodIsMonoFourAP_bool_iff_clauses (w : ZMod M → Bool) (i d : ZMod M) :
    ¬ ZModIsMonoFourAP w i d ↔
      (w i || w (i + d) || w (i + 2 • d) || w (i + 3 • d)) = true ∧
        (!w i || !w (i + d) || !w (i + 2 • d) || !w (i + 3 • d)) = true := by
  rw [zmodIsMonoFourAP_iff]
  cases h0 : w i <;> cases h1 : w (i + d) <;> cases h2 : w (i + 2 • d) <;>
    cases h3 : w (i + 3 • d) <;> simp

theorem avoidsNondegFourAP_iff_clauses (w : ZMod M → Bool) :
    AvoidsNondegFourAP w ↔
      ∀ i d : ZMod M, (fourAPSet i d).card = 4 →
        (w i || w (i + d) || w (i + 2 • d) || w (i + 3 • d)) = true ∧
          (!w i || !w (i + d) || !w (i + 2 • d) || !w (i + 3 • d)) = true := by
  simp only [avoidsNondegFourAP_iff, not_zmodIsMonoFourAP_bool_iff_clauses]

theorem avoidsNonzeroFourAP_iff_clauses (w : ZMod M → Bool) :
    AvoidsNonzeroFourAP w ↔
      ∀ i d : ZMod M, d ≠ 0 →
        (w i || w (i + d) || w (i + 2 • d) || w (i + 3 • d)) = true ∧
          (!w i || !w (i + d) || !w (i + 2 • d) || !w (i + 3 • d)) = true := by
  simp only [avoidsNonzeroFourAP_iff, not_zmodIsMonoFourAP_bool_iff_clauses]

theorem avoidsNondegFourAP_prime_iff_nonzero_clauses {p : ℕ} [Fact p.Prime] (hp : 4 ≤ p)
    (w : ZMod p → Bool) :
    AvoidsNondegFourAP w ↔
      ∀ i d : ZMod p, d ≠ 0 →
        (w i || w (i + d) || w (i + 2 • d) || w (i + 3 • d)) = true ∧
          (!w i || !w (i + d) || !w (i + 2 • d) || !w (i + 3 • d)) = true :=
  (avoidsNondegFourAP_iff_avoidsNonzeroFourAP hp).trans (avoidsNonzeroFourAP_iff_clauses w)

end CNF

/-! ### 8. Composite separation and non-vacuity sanity checks -/

theorem exists_avoidsNondegFourAP_and_not_avoidsNonzeroFourAP_four :
    ∃ w : ZMod 4 → Bool, AvoidsNondegFourAP w ∧ ¬ AvoidsNonzeroFourAP w :=
  ⟨wordOfList [false, true, false, true], by decide, by decide⟩

theorem avoidsNonzeroFourAP_wordOfList_five :
    AvoidsNonzeroFourAP (wordOfList [false, false, false, true, true] : ZMod 5 → Bool) := by
  decide

theorem exists_periodic_avoidsMonoFourAPNondiv_five :
    ∃ c : ℤ → Bool, AvoidsMonoFourAPNondiv 5 c ∧
      IsLeast {T : ℕ | 1 ≤ T ∧ Function.Periodic c (T : ℤ)} 5 := by
  let w₅ : ZMod 5 → Bool := wordOfList [false, false, false, true, true]
  have hw₅ : AvoidsNonzeroFourAP w₅ := avoidsNonzeroFourAP_wordOfList_five
  exact ⟨periodicColoring w₅,
    (avoidsMonoFourAPNondiv_periodicColoring_iff w₅).mpr hw₅,
    isLeast_period_periodicColoring (by decide) hw₅⟩

theorem mixedFourVanDerWaerden_nondiv_five_eq_top :
    mixedFourVanDerWaerden {d : ℕ | ¬ 5 ∣ d} {d : ℕ | ¬ 5 ∣ d} = ⊤ := by
  rw [mixedFourVanDerWaerden_eq_top_iff]
  obtain ⟨c, hc, _⟩ := exists_periodic_avoidsMonoFourAPNondiv_five
  exact ⟨c, hc.avoidsMixedFourAP (fun _ hd _ ↦ hd) (fun _ hd _ ↦ hd)⟩

end Papers.arxiv_2509_14595
