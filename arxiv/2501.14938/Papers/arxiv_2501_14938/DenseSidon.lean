/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "Nearly tight
   weighted 2-designs in complex projective spaces of every dimension", arXiv:2501.14938v1,
   https://arxiv.org/abs/2501.14938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2501_14938.Defs

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Coset.Card

/-!
# Known Dense Sidon Sets (`arXiv:2501.14938v1`)

Dense Sidon set constructions over finite fields: Erdős--Turán (`(q^2, q)` in odd
characteristic), Singer (`(q^2 + q + 1, q + 1)`), Bose (literal trace-`0` counterexample plus
sharp trace-`1` repair `(q^2 - 1, q)`), Spence (`(q(q - 1), q - 1)`), Hughes
(`((q - 1)^2, q - 2)`), and the Erdős--Turán versus Bose group-size comparison.

## Main declarations

* `exists_finiteField_of_isPrimePower`, `exists_finiteField_extension_of_isPrimePower`
* `erdosTuranSidon`, `isAddSidon_erdosTuranSidon`, `minSidonGroupSize_le_sq_of_odd_isPrimePower`,
  `minSidonGroupSize_le_sq_of_prime`
* `singerUnitSubgroup`, `singerGroup`, `singerSidon`, `card_singerGroup`, `card_singerSidon`,
  `isMulSidon_singerSidon`, `minSidonGroupSize_le_singer`
* `boseZeroTraceSet`, `boseZeroTraceSet_card_eq_sub_one`, `boseZeroTraceSet_card_ne`,
  `boseZeroTraceSet_not_isMulSidon`, `boseErratum_nonvacuity`
* `boseTraceOneSet`, `card_boseTraceOneSet`, `isMulSidon_boseTraceOneSet`,
  `minSidonGroupSize_le_bose`, `bose_card_lt_erdosTuran_card`,
  `bose_exists_smaller_group_than_erdosTuran`
* `spenceSidon`, `card_spenceSidon`, `isAddSidon_spenceSidon`, `minSidonGroupSize_le_spence`
* `hughesSidon`, `card_hughesSidon`, `isMulSidon_hughesSidon`, `minSidonGroupSize_le_hughes`
* `prop_knownDenseSidonSets`

## Source correspondence

* `main.tex` (`arXiv:2501.14938v1`):
  * Proposition 9 (`main.tex:252-283`):
    `erdosTuranSidon`, `singerUnitSubgroup`, `singerGroup`, `singerSidon`,
    `boseZeroTraceSet` (literal), `boseTraceOneSet` (sharp repair), `spenceSidon`, `hughesSidon`,
    `minSidonGroupSize_le_sq_of_prime`, `minSidonGroupSize_le_singer`, `minSidonGroupSize_le_bose`,
    `minSidonGroupSize_le_spence`, `minSidonGroupSize_le_hughes`, `prop_knownDenseSidonSets`.
  * `main.tex:313`: `bose_card_lt_erdosTuran_card`, `bose_exists_smaller_group_than_erdosTuran`.
  * Note on Proposition 9, part (c) Bose (`main.tex:268-271`): the paper states
    `S = \{x \in \mathbb{F}_{q^2}^\times : \mathrm{tr}\,x = 0\}` has size `q` and is a Sidon set
    in `\mathbb{F}_{q^2}^\times`. Because `0 \in \mathbb{F}_{q^2}` has trace `0`, the unit subset
    `boseZeroTraceSet` has cardinality `q - 1 ≠ q` for every prime power `q`
    (`boseZeroTraceSet_card_eq_sub_one`) and fails the Sidon property for every prime power `q ≥ 3`
    (`boseZeroTraceSet_not_isMulSidon`). Replacing `0` with `1` gives `boseTraceOneSet`, which
    has size `q` and is a multiplicative Sidon set in `\mathbb{F}_{q^2}^\times` for every prime
    power `q` (`card_boseTraceOneSet`, `isMulSidon_boseTraceOneSet`).
-/

public section

namespace Papers.arxiv_2501_14938

/-! ### 0. Shared Algebraic Helpers and Multiplicative Sidon Bound -/

section Helpers

private lemma minSidonGroupSize_le_card_of_isMulSidon {d : ℕ} (hd : 1 ≤ d)
    {G : Type*} [CommGroup G] [Fintype G] {S : Finset G} (hSd : d ≤ S.card)
    (hS : Set.IsMulSidon (S : Set G)) :
    minSidonGroupSize d ≤ Fintype.card G := by
  let SAdd : Finset (Additive G) := S.map ⟨Additive.ofMul, Additive.ofMul.injective⟩
  have hSAdd_coe : (SAdd : Set (Additive G)) = (fun x : G ↦ Additive.ofMul x) '' (S : Set G) := by
    ext y; simp [SAdd]
  have hSAdd_sidon : Set.IsAddSidon (SAdd : Set (Additive G)) := by
    rw [hSAdd_coe, isAddSidon_toAdd_iff_isMulSidon]; exact hS
  simpa using minSidonGroupSize_le_card_of_isAddSidon hd (by simpa [SAdd] using hSd) hSAdd_sidon

private lemma eq_or_eq_of_mul_eq_mul_of_add_eq_add {K : Type*} [CommRing K] [IsDomain K]
    {a b c d : K} (hmul : a * b = c * d) (hadd : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hprod : (a - c) * (a - d) = 0 := by linear_combination a * hadd - hmul
  rcases mul_eq_zero.mp hprod with hac | had
  · obtain rfl : a = c := sub_eq_zero.mp hac
    exact Or.inl ⟨rfl, add_left_cancel hadd⟩
  · obtain rfl : a = d := sub_eq_zero.mp had
    exact Or.inr ⟨rfl, add_left_cancel (hadd.trans (add_comm c a))⟩

private lemma two_lt_ringChar_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : 2 < ringChar F := by
  obtain ⟨p, hcharP, n, hp, hcard⟩ := FiniteField.card' F
  have hrc : ringChar F = p := ringChar.eq_iff.mpr hcharP
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hev : Even (Fintype.card F) :=
      hcard ▸ even_iff_two_dvd.mpr (dvd_pow_self 2 n.pos.ne')
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  rw [hrc]
  have := hp.two_le
  omega

end Helpers

/-! ### 1. Prime-Power Finite Field and Extension Constructors -/

section FiniteFieldConstructors

/-- Every prime power `q` is the cardinality of a finite field (`GaloisField p k`). -/
theorem exists_finiteField_of_isPrimePower {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q := by
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, k, hp, hk, hpk⟩
  have : Fact p.Prime := ⟨hp⟩
  let instF : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  refine ⟨GaloisField p k, inferInstance, instF, ?_⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]

/-- For every prime power `q` and degree `m ≥ 1`, there exist finite fields `F` and `K` with
`[Algebra F K]`, `|F| = q`, `[K : F] = m`, and `|K| = q ^ m`. -/
theorem exists_finiteField_extension_of_isPrimePower {q m : ℕ} (hq : IsPrimePow q)
    (hm : 1 ≤ m) :
    ∃ (F K : Type) (_ : Field F) (_ : Fintype F) (_ : Field K) (_ : Fintype K) (_ : Algebra F K),
      Fintype.card F = q ∧ Module.finrank F K = m ∧ Fintype.card K = q ^ m := by
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, k, hp, hk, hpk⟩
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let K := GaloisField p (m * k)
  have hmk : m * k ≠ 0 := (Nat.mul_pos hm hk).ne'
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) K := by
    rw [GaloisField.finrank p hk.ne', GaloisField.finrank p hmk]
    exact dvd_mul_left k m
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := K) hdvd
  let instFF : Fintype F := Fintype.ofFinite F
  let instFK : Fintype K := Fintype.ofFinite K
  let instAlg : Algebra F K := f.toRingHom.toAlgebra
  have hcardF : @Fintype.card F instFF = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]
  have hcardK : @Fintype.card K instFK = q ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (m * k) hmk, mul_comm, pow_mul, hpk]
  have hq_gt : 1 < q := hpk ▸ Nat.one_lt_pow hk.ne' hp.one_lt
  have hfin : @Module.finrank F K _ _ instAlg.toModule = m := by
    have hpow : @Fintype.card K instFK =
        (@Fintype.card F instFF) ^ (@Module.finrank F K _ _ instAlg.toModule) := by
      let _ := instFF; let _ := instFK; let _ := instAlg
      exact Module.card_eq_pow_finrank
    rw [hcardK, hcardF] at hpow
    exact (Nat.pow_right_injective hq_gt hpow).symm
  exact ⟨F, K, inferInstance, instFF, inferInstance, instFK, instAlg, hcardF, hfin, hcardK⟩

end FiniteFieldConstructors

/-! ### 2. Erdős--Turán Parabolic Sidon Set -/

section ErdosTuran

/-- The Erdős--Turán parabolic Sidon set `{(x, x^2) : x ∈ F}` in `(F, +)^2`. -/
def erdosTuranSidon (F : Type*) [CommRing F] [Fintype F] : Finset (F × F) :=
  Finset.parabolaSidonFinset F

/-- Definitional unfolding of `erdosTuranSidon`. -/
theorem erdosTuranSidon_def (F : Type*) [CommRing F] [Fintype F] :
    erdosTuranSidon F = Finset.parabolaSidonFinset F := by
  rfl

@[simp]
theorem mem_erdosTuranSidon_iff {F : Type*} [CommRing F] [Fintype F] {p : F × F} :
    p ∈ erdosTuranSidon F ↔ p.2 = p.1 ^ 2 := by
  exact Finset.mem_parabolaSidonFinset_iff

@[simp]
theorem coe_erdosTuranSidon {F : Type*} [CommRing F] [Fintype F] :
    (erdosTuranSidon F : Set (F × F)) = Set.parabolaSidon F := by
  exact Finset.coe_parabolaSidonFinset

@[simp]
theorem card_erdosTuranSidon {F : Type*} [CommRing F] [Fintype F] :
    (erdosTuranSidon F).card = Fintype.card F := by
  exact Finset.card_parabolaSidonFinset

private lemma card_erdosTuranGroup {F : Type*} [Fintype F] {q : ℕ} (hF : Fintype.card F = q) :
    Fintype.card (F × F) = q ^ 2 := by
  rw [Fintype.card_prod, hF, sq]

/-- Over a finite field `F` with `2 < ringChar F`, `erdosTuranSidon F` is an additive Sidon set
in `F × F`. -/
theorem isAddSidon_erdosTuranSidon {F : Type*} [Field F] [Fintype F] (hchar : 2 < ringChar F) :
    Set.IsAddSidon (erdosTuranSidon F : Set (F × F)) := by
  rw [coe_erdosTuranSidon]
  refine Set.isAddSidon_parabolaSidon fun h2 ↦ ?_
  have hdvd : ringChar F ∣ 2 := by
    simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h2
  have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For any odd prime power `q` and any `1 ≤ d ≤ q`, `m(d) ≤ q ^ 2` via the Erdős--Turán
construction. -/
theorem minSidonGroupSize_le_sq_of_odd_isPrimePower {q d : ℕ} (hq : IsPrimePow q) (hodd : Odd q)
    (hdq : d ≤ q) (hd : 1 ≤ d) :
    minSidonGroupSize d ≤ q ^ 2 := by
  obtain ⟨F, _, _, hF⟩ := exists_finiteField_of_isPrimePower hq
  have hgt : 2 < ringChar F := two_lt_ringChar_of_odd_card (hF.symm ▸ hodd)
  have hS_card : d ≤ (erdosTuranSidon F).card := by rw [card_erdosTuranSidon, hF]; exact hdq
  have hle := minSidonGroupSize_le_card_of_isAddSidon hd hS_card (isAddSidon_erdosTuranSidon hgt)
  rwa [card_erdosTuranGroup hF] at hle

/-- For any prime `p ≥ 3` and any `1 ≤ d ≤ p`, `m(d) ≤ p ^ 2` via the Erdős--Turán
construction. -/
theorem minSidonGroupSize_le_sq_of_prime {p d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hdp : d ≤ p)
    (hd : 1 ≤ d) :
    minSidonGroupSize d ≤ p ^ 2 :=
  minSidonGroupSize_le_sq_of_odd_isPrimePower hp.isPrimePow
    (Nat.Prime.odd_of_ne_two hp (by omega)) hdp hd

end ErdosTuran

/-! ### 3. Singer Difference Set -/

section Singer

/-- Image of `Fˣ` in `Kˣ` under `algebraMap F K`. -/
def singerUnitSubgroup (F K : Type*) [Field F] [Field K] [Algebra F K] : Subgroup Kˣ :=
  MonoidHom.range (Units.map (algebraMap F K).toMonoidHom)

/-- Definitional unfolding of `singerUnitSubgroup`. -/
theorem singerUnitSubgroup_def (F K : Type*) [Field F] [Field K] [Algebra F K] :
    singerUnitSubgroup F K = MonoidHom.range (Units.map (algebraMap F K).toMonoidHom) := by
  rfl

@[simp]
theorem mem_singerUnitSubgroup_iff {F K : Type*} [Field F] [Field K] [Algebra F K] {x : Kˣ} :
    x ∈ singerUnitSubgroup F K ↔ ∃ c : Fˣ, Units.map (algebraMap F K).toMonoidHom c = x := by
  exact MonoidHom.mem_range

/-- Equivalence between `x ∈ singerUnitSubgroup F K` and `(x : K) ∈ Set.range (algebraMap F K)`. -/
theorem mem_singerUnitSubgroup_iff_mem_range {F K : Type*} [Field F] [Field K] [Algebra F K]
    {x : Kˣ} :
    x ∈ singerUnitSubgroup F K ↔ (x : K) ∈ Set.range (algebraMap F K) := by
  rw [mem_singerUnitSubgroup_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, congrArg Units.val hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact x.ne_zero hc.symm
  exact ⟨Units.mk0 c hc0, Units.ext (by simpa using hc)⟩

/-- The Singer quotient group `Kˣ ⧸ Fˣ`. -/
abbrev singerGroup (F K : Type*) [Field F] [Field K] [Algebra F K] : Type _ :=
  Kˣ ⧸ singerUnitSubgroup F K

/-- Definitional unfolding of `singerGroup`. -/
theorem singerGroup_def (F K : Type*) [Field F] [Field K] [Algebra F K] :
    singerGroup F K = (Kˣ ⧸ singerUnitSubgroup F K) := by
  rfl

/-- Decidable membership in `singerUnitSubgroup F K` for finite `F` with decidable equality on
`F` and `K`. -/
scoped instance instDecidableMemSingerUnitSubgroup (F K : Type*) [Field F] [Fintype F]
    [DecidableEq F] [Field K] [DecidableEq K] [Algebra F K] :
    DecidablePred (· ∈ singerUnitSubgroup F K) := fun x ↦
  decidable_of_iff' (∃ c : Fˣ, Units.map (algebraMap F K).toMonoidHom c = x)
    (mem_singerUnitSubgroup_iff (F := F) (K := K))

/-- Decidable left-coset equivalence relation for `singerGroup F K`. -/
scoped instance instDecidableRelSingerGroup (F K : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Field K] [DecidableEq K] [Algebra F K] :
    DecidableRel (QuotientGroup.leftRel (singerUnitSubgroup F K)).r := fun a b ↦
  decidable_of_iff' (a⁻¹ * b ∈ singerUnitSubgroup F K) QuotientGroup.leftRel_apply

/-- The Singer Sidon set `{[x] : x ∈ Kˣ, Tr_{K/F}(x) = 0}` in `singerGroup F K`. -/
noncomputable def singerSidon (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Fintype K] [DecidableEq K] [Algebra F K] : Finset (singerGroup F K) :=
  (Finset.univ.filter fun x : Kˣ ↦ Algebra.trace F K (x : K) = 0).image QuotientGroup.mk

/-- Definitional unfolding of `singerSidon`. -/
theorem singerSidon_def (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] :
    singerSidon F K =
      (Finset.univ.filter fun x : Kˣ ↦ Algebra.trace F K (x : K) = 0).image
        QuotientGroup.mk := by
  rfl

@[simp]
theorem mem_singerSidon_iff {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Fintype K] [DecidableEq K] [Algebra F K] {g : singerGroup F K} :
    g ∈ singerSidon F K ↔ ∃ x : Kˣ, Algebra.trace F K (x : K) = 0 ∧ QuotientGroup.mk x = g := by
  simp [singerSidon]

/-- When `|F| = q` and `[K : F] = 3`, `|singerGroup F K| = q ^ 2 + q + 1`. -/
theorem card_singerGroup {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [Fintype (singerGroup F K)] {q : ℕ} (hF : Fintype.card F = q) (hK : Module.finrank F K = 3) :
    Fintype.card (singerGroup F K) = q ^ 2 + q + 1 := by
  have _ : Module.Finite F K := Module.finite_of_finrank_pos (by rw [hK]; decide)
  have _ : Finite K := Module.finite_of_finite F
  let _ : Fintype K := Fintype.ofFinite K
  rw [← Nat.card_eq_fintype_card]
  have hq_gt : 1 < q := hF ▸ Fintype.one_lt_card
  have hK_units : Nat.card Kˣ = q ^ 3 - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hF, hK]
  let φ : Fˣ →* Kˣ := Units.map (algebraMap F K).toMonoidHom
  have hinj : Function.Injective φ := fun u v huv ↦
    Units.ext ((algebraMap F K).injective (congrArg Units.val huv))
  let eSub : Fˣ ≃ singerUnitSubgroup F K :=
    Equiv.ofBijective (fun c ↦ ⟨φ c, ⟨c, rfl⟩⟩)
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩
  have hsub_card : Nat.card (singerUnitSubgroup F K) = q - 1 := by
    rw [Nat.card_congr eSub.symm, Nat.card_units, Nat.card_eq_fintype_card, hF]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (singerUnitSubgroup F K)
  change Nat.card Kˣ = Nat.card (singerGroup F K) * Nat.card (singerUnitSubgroup F K) at hlag
  rw [hK_units, hsub_card] at hlag
  have hmul : (q ^ 2 + q + 1) * (q - 1) = q ^ 3 - 1 := by
    zify [Nat.le_of_lt hq_gt, Nat.one_le_pow 3 q (by omega)]
    ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (hlag.symm.trans hmul.symm)

private lemma card_filter_units_trace_eq_zero {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K] :
    (Finset.univ.filter fun x : Kˣ ↦ Algebra.trace F K (x : K) = 0).card =
      Fintype.card F ^ (Module.finrank F K - 1) - 1 := by
  classical
  let s : Finset Kˣ := Finset.univ.filter fun x : Kˣ ↦ Algebra.trace F K (x : K) = 0
  let e : s ≃ {x : LinearMap.ker (Algebra.trace F K) // x ≠ 0} :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨⟨(x : K), LinearMap.mem_ker.mpr (Finset.mem_filter.mp hx).2⟩,
          fun h0 ↦ x.ne_zero (congrArg Subtype.val h0)⟩
      invFun := fun ⟨⟨v, hv⟩, hv0⟩ ↦
        ⟨Units.mk0 v fun hvz ↦ hv0 (Subtype.ext hvz),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mp hv⟩⟩
      left_inv := fun ⟨x, _⟩ ↦ by ext; rfl
      right_inv := fun ⟨⟨v, _⟩, _⟩ ↦ by ext; rfl }
  have hker := Fintype.card_subtype_compl (fun x : LinearMap.ker (Algebra.trace F K) ↦ x = 0)
  have heq : {x : LinearMap.ker (Algebra.trace F K) // x ≠ 0} ≃
      {x : LinearMap.ker (Algebra.trace F K) // ¬x = 0} := Equiv.refl _
  have hzero : Fintype.card {x : LinearMap.ker (Algebra.trace F K) // x = 0} = 1 :=
    Fintype.card_unique
  rw [← Fintype.card_coe s, Fintype.card_congr e, Fintype.card_congr heq, hker, hzero,
    ← Nat.card_eq_fintype_card, FiniteField.natCard_ker_trace, Nat.card_eq_fintype_card]

/-- When `|F| = q` and `[K : F] = 3`, `|singerSidon F K| = q + 1`. -/
theorem card_singerSidon {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Fintype K] [DecidableEq K] [Algebra F K] {q : ℕ} (hF : Fintype.card F = q)
    (hK : Module.finrank F K = 3) :
    (singerSidon F K).card = q + 1 := by
  let T₀ : Finset Kˣ := Finset.univ.filter fun x : Kˣ ↦ Algebra.trace F K (x : K) = 0
  have hT₀_card : T₀.card = q ^ 2 - 1 := by rw [card_filter_units_trace_eq_zero, hF, hK]
  have hfib : T₀.card = ∑ g ∈ singerSidon F K,
      (T₀.filter fun x ↦ QuotientGroup.mk x = g).card :=
    Finset.card_eq_sum_card_fiberwise fun x hx ↦ Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hfib_const : ∀ g ∈ singerSidon F K,
      (T₀.filter fun x ↦ QuotientGroup.mk x = g).card = q - 1 := by
    intro g hg
    obtain ⟨x₀, hx₀, rfl⟩ := mem_singerSidon_iff.mp hg
    let φ : Fˣ → Kˣ := fun c ↦ x₀ * Units.map (algebraMap F K).toMonoidHom c
    have hφ_inj : Function.Injective φ := fun c₁ c₂ hc ↦
      Units.ext ((algebraMap F K).injective (congrArg Units.val (mul_left_cancel hc)))
    have himg : (T₀.filter fun x ↦
        (QuotientGroup.mk x : singerGroup F K) = QuotientGroup.mk x₀) = Finset.univ.image φ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, T₀]
      refine ⟨fun ⟨_, hy_eq⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨?_, ?_⟩⟩
      · obtain ⟨c, hc⟩ := mem_singerUnitSubgroup_iff.mp (QuotientGroup.eq.mp hy_eq)
        refine ⟨c⁻¹, ?_⟩
        have hc' : Units.map (algebraMap F K).toMonoidHom c⁻¹ = x₀⁻¹ * y := by
          rw [map_inv, hc, mul_inv_rev, inv_inv]
        dsimp only [φ]
        rw [hc', mul_inv_cancel_left]
      · have htr : Algebra.trace F K ((φ c : Kˣ) : K) = (c : F) • Algebra.trace F K (x₀ : K) := by
          simp only [φ, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
            MonoidHom.coe_ofClass, mul_comm (x₀ : K), ← Algebra.smul_def, map_smul]
        rw [← hc, htr, hx₀, smul_zero]
      · rw [← hc]
        refine QuotientGroup.eq.mpr (mem_singerUnitSubgroup_iff.mpr ⟨c⁻¹, ?_⟩)
        simp only [φ, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, map_inv]
    rw [himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_units, hF]
  rw [Finset.sum_congr rfl hfib_const, Finset.sum_const, smul_eq_mul, hT₀_card] at hfib
  have hq_gt : 1 < q := hF ▸ Fintype.one_lt_card
  have hmul : (q + 1) * (q - 1) = q ^ 2 - 1 := by
    zify [Nat.le_of_lt hq_gt, Nat.one_le_pow 2 q (by omega)]
    ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (hfib.symm.trans hmul.symm)

/-- `singerSidon F K` is a multiplicative Sidon set in `singerGroup F K` whenever
`[K : F] = 3`. -/
theorem isMulSidon_singerSidon {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Fintype K] [DecidableEq K] [Algebra F K] (hK : Module.finrank F K = 3) :
    Set.IsMulSidon (singerSidon F K : Set (singerGroup F K)) := by
  intro g₁ hg₁ g₂ hg₂ g₃ hg₃ g₄ hg₄ hprod
  rw [Finset.mem_coe, mem_singerSidon_iff] at hg₁ hg₂ hg₃ hg₄
  rcases hg₁ with ⟨a, ha, rfl⟩
  rcases hg₂ with ⟨b₀, hb₀, rfl⟩
  rcases hg₃ with ⟨c, hc, rfl⟩
  rcases hg₄ with ⟨d, hd, rfl⟩
  have hmul_mk : (QuotientGroup.mk (a * b₀) : singerGroup F K) = QuotientGroup.mk (c * d) := by
    simpa only [QuotientGroup.mk_mul] using hprod
  obtain ⟨cLam, hcLam⟩ := mem_singerUnitSubgroup_iff.mp (QuotientGroup.eq.mp hmul_mk)
  let b : Kˣ := b₀ * ((a * b₀)⁻¹ * (c * d))
  have hb : Algebra.trace F K (b : K) = 0 := by
    have hu_eq : (a * b₀)⁻¹ * (c * d) = Units.map (algebraMap F K).toMonoidHom cLam := hcLam.symm
    have htr : Algebra.trace F K (b : K) = (cLam : F) • Algebra.trace F K (b₀ : K) := by
      simp only [b, hu_eq, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, mul_comm (b₀ : K), ← Algebra.smul_def, map_smul]
    rw [htr, hb₀, smul_zero]
  have hab_cd : a * b = c * d := by simp only [b]; group
  by_cases h13 : (QuotientGroup.mk a : singerGroup F K) = QuotientGroup.mk c
  · exact Or.inl ⟨h13, mul_left_cancel (h13 ▸ hprod)⟩
  · by_cases h14 : (QuotientGroup.mk a : singerGroup F K) = QuotientGroup.mk d
    · refine Or.inr ⟨h14, mul_left_cancel (a := (QuotientGroup.mk d : singerGroup F K)) ?_⟩
      exact (congrArg (· * (QuotientGroup.mk b₀ : singerGroup F K)) h14.symm).trans <|
        hprod.trans (mul_comm (QuotientGroup.mk c : singerGroup F K) (QuotientGroup.mk d))
    · exfalso
      let α : K := (c : K) * (a : K)⁻¹
      have hα_not : α ∉ Set.range (algebraMap F K) := fun hmem ↦ h13 <|
        QuotientGroup.eq.mpr <| mem_singerUnitSubgroup_iff_mem_range.mpr <| by
          simpa [α, mul_comm (a : K)⁻¹ (c : K)] using hmem
      have hα_a : α * (a : K) = (c : K) := by simp [α]
      have hα_d : α * (d : K) = (b : K) := by
        have hab_cd' : (a : K) * (b : K) = (c : K) * (d : K) := congrArg Units.val hab_cd
        calc
          α * (d : K) = (a : K)⁻¹ * ((c : K) * (d : K)) := by simp only [α]; ring
          _ = (a : K)⁻¹ * ((a : K) * (b : K)) := by rw [hab_cd']
          _ = (b : K) := by simp
      let kerTr : Submodule F K := LinearMap.ker (Algebra.trace F K)
      let W : Submodule F K := kerTr ⊓ kerTr.comap (Algebra.lmul F K α)
      have haW : (a : K) ∈ W := ⟨ha, by simpa [kerTr, hα_a] using hc⟩
      have hdW : (d : K) ∈ W := ⟨hd, by simpa [kerTr, hα_d] using hb⟩
      let v : Fin 2 → W := ![⟨(a : K), haW⟩, ⟨(d : K), hdW⟩]
      have hv_li : LinearIndependent F v := by
        rw [Fintype.linearIndependent_iff]
        intro f hf
        have hfK : f 0 • (a : K) + f 1 • (d : K) = 0 := by
          simpa [v, Fin.sum_univ_two] using congrArg Subtype.val hf
        have hf1 : f 1 = 0 := by
          by_contra hf1_ne
          have hstep : f 1 • (d : K) = (-f 0) • (a : K) := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hfK
          have hd_smul : (d : K) = (-(f 1)⁻¹ * f 0) • (a : K) := by
            calc
              (d : K) = (f 1)⁻¹ • (f 1 • (d : K)) := by
                rw [smul_smul, inv_mul_cancel₀ hf1_ne, one_smul]
              _ = (f 1)⁻¹ • ((-f 0) • (a : K)) := by rw [hstep]
              _ = (-(f 1)⁻¹ * f 0) • (a : K) := by rw [smul_smul]; ring_nf
          apply h14
          rw [QuotientGroup.eq, mem_singerUnitSubgroup_iff_mem_range]
          refine ⟨-(f 1)⁻¹ * f 0, ?_⟩
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          rw [hd_smul, Algebra.smul_def, mul_comm (algebraMap F K _), ← mul_assoc,
            inv_mul_cancel₀ a.ne_zero, one_mul]
        have hf0 : f 0 = 0 :=
          (smul_eq_zero.mp (by simpa [hf1] using hfK)).resolve_right a.ne_zero
        intro i; fin_cases i <;> assumption
      have hW_ge : 2 ≤ Module.finrank F W := by simpa using hv_li.fintype_card_le_finrank
      have hker_dim : Module.finrank F kerTr = 2 := by rw [FiniteField.finrank_ker_trace, hK]
      have hW_eq : W = kerTr :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left
          (le_antisymm (Submodule.finrank_mono inf_le_left) (by omega))
      have hα_stab : ∀ x ∈ kerTr, α * x ∈ kerTr := fun x hx ↦ (hW_eq ▸ hx).2
      let E : IntermediateField F K :=
        { carrier := {y : K | ∀ x ∈ kerTr, y * x ∈ kerTr}
          zero_mem' := fun x _ ↦ by rw [zero_mul]; exact kerTr.zero_mem
          one_mem' := fun x hx ↦ by rw [one_mul]; exact hx
          add_mem' := fun hy₁ hy₂ x hx ↦ by rw [add_mul]; exact kerTr.add_mem (hy₁ x hx) (hy₂ x hx)
          mul_mem' := fun hy₁ hy₂ x hx ↦ by rw [mul_assoc]; exact hy₁ _ (hy₂ x hx)
          algebraMap_mem' := fun r x hx ↦ by rw [← Algebra.smul_def]; exact kerTr.smul_mem r hx
          inv_mem' := fun {y} hy ↦ by
            by_cases hy0 : y = 0
            · subst hy0; intro x _; rw [inv_zero, zero_mul]; exact kerTr.zero_mem
            · have hpow := FiniteField.pow_card_sub_one_eq_one y hy0
              have hcard_ge : 2 ≤ Fintype.card K := Fintype.one_lt_card
              have hexp : Fintype.card K - 1 = (Fintype.card K - 2) + 1 := by omega
              rw [hexp, pow_succ'] at hpow
              have hy_inv : y⁻¹ = y ^ (Fintype.card K - 2) := inv_eq_of_mul_eq_one_right hpow
              have hpow_mem : ∀ n : ℕ, ∀ x ∈ kerTr, y ^ n * x ∈ kerTr := fun n ↦ by
                induction n with
                | zero => intro x hx; simpa using hx
                | succ n ih => intro x hx; rw [pow_succ', mul_assoc]; exact hy _ (ih x hx)
              rw [hy_inv]
              exact hpow_mem (Fintype.card K - 2) }
      have hαE : α ∈ E := hα_stab
      have hE_ne_bot : E ≠ ⊥ := by
        intro hbot
        rw [hbot, IntermediateField.mem_bot] at hαE
        exact hα_not hαE
      have hE_dvd : Module.finrank F E ∣ 3 :=
        ⟨Module.finrank E K, hK ▸ (Module.finrank_mul_finrank F E K).symm⟩
      have hE_ne_one : Module.finrank F E ≠ 1 := fun h1 ↦ hE_ne_bot <| by
        rw [IntermediateField.eq_iff_finrank_eq E ⊥, h1, IntermediateField.finrank_bot]
      have hE_eq_three : Module.finrank F E = 3 :=
        (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hE_dvd).resolve_left hE_ne_one
      have hE_top : E = ⊤ := by
        rw [IntermediateField.eq_iff_finrank_eq E ⊤, hE_eq_three,
          IntermediateField.finrank_top', hK]
      obtain ⟨z, hz⟩ := FiniteField.trace_surjective (K := F) (L := K) 1
      have hz_mem : z * (a : K)⁻¹ ∈ E := hE_top ▸ trivial
      have hz_ker : (z * (a : K)⁻¹) * (a : K) ∈ kerTr := hz_mem (a : K) ha
      rw [show (z * (a : K)⁻¹) * (a : K) = z by simp, LinearMap.mem_ker, hz] at hz_ker
      exact one_ne_zero hz_ker

/-- For every prime power `q`, `m(q + 1) ≤ q ^ 2 + q + 1` via the Singer construction. -/
theorem minSidonGroupSize_le_singer {q : ℕ} (hq : IsPrimePow q) :
    minSidonGroupSize (q + 1) ≤ q ^ 2 + q + 1 := by
  classical
  obtain ⟨F, K, _, _, _, _, _, hF, hK, _⟩ :=
    exists_finiteField_extension_of_isPrimePower hq (by decide : 1 ≤ 3)
  have hS_card : q + 1 ≤ (singerSidon F K).card := (card_singerSidon hF hK).ge
  have hle := minSidonGroupSize_le_card_of_isMulSidon (by omega : 1 ≤ q + 1) hS_card
    (isMulSidon_singerSidon hK)
  rwa [card_singerGroup hF hK] at hle

end Singer

/-! ### 4. Bose Sidon Set: Trace-Zero Counterexample, Non-Vacuity, and Trace-One Repair -/

section Bose

/-- The trace-zero unit subset `{x ∈ Kˣ : Tr_{K/F}(x) = 0}` in `Kˣ`. -/
noncomputable def boseZeroTraceSet (F K : Type*) [Field F] [DecidableEq F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] : Finset Kˣ :=
  Finset.univ.filter fun x : Kˣ ↦ Algebra.trace F K (x : K) = 0

/-- Definitional unfolding of `boseZeroTraceSet`. -/
theorem boseZeroTraceSet_def (F K : Type*) [Field F] [DecidableEq F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] :
    boseZeroTraceSet F K = Finset.univ.filter fun x : Kˣ ↦ Algebra.trace F K (x : K) = 0 := by
  rfl

@[simp]
theorem mem_boseZeroTraceSet_iff {F K : Type*} [Field F] [DecidableEq F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] {x : Kˣ} :
    x ∈ boseZeroTraceSet F K ↔ Algebra.trace F K (x : K) = 0 := by
  simp [boseZeroTraceSet]

/-- **Bose Erratum Disproof (Cardinality)**: for `[K : F] = 2` with `|F| = q`, the literal
trace-zero unit set `boseZeroTraceSet F K` has cardinality `q - 1` (not `q`). -/
theorem boseZeroTraceSet_card_eq_sub_one {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K] {q : ℕ} (hF : Fintype.card F = q)
    (hK : Module.finrank F K = 2) :
    (boseZeroTraceSet F K).card = q - 1 := by
  rw [boseZeroTraceSet_def, card_filter_units_trace_eq_zero, hF, hK]
  simp

/-- **Bose Erratum Disproof (Cardinality Neq)**: `(boseZeroTraceSet F K).card ≠ q` for every
quadratic finite-field extension `K / F` of base size `q`. -/
theorem boseZeroTraceSet_card_ne {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K] {q : ℕ} (hF : Fintype.card F = q)
    (hK : Module.finrank F K = 2) :
    (boseZeroTraceSet F K).card ≠ q := by
  have hq_pos : 0 < q := hF ▸ Fintype.card_pos
  rw [boseZeroTraceSet_card_eq_sub_one hF hK]
  omega

/-- **Bose Erratum Disproof (Non-Sidon)**: for every prime power `q ≥ 3` and quadratic
extension `K / F` with `|F| = q`, `boseZeroTraceSet F K` is NOT a multiplicative Sidon set in
`Kˣ`. -/
theorem boseZeroTraceSet_not_isMulSidon {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K] {q : ℕ} (hF : Fintype.card F = q)
    (hK : Module.finrank F K = 2) (hq3 : 3 ≤ q) :
    ¬ Set.IsMulSidon (boseZeroTraceSet F K : Set Kˣ) := by
  intro hSidon
  have hpos : 0 < (boseZeroTraceSet F K).card := by
    rw [boseZeroTraceSet_card_eq_sub_one hF hK]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  rw [mem_boseZeroTraceSet_iff] at hu
  have hu_mem : u ∈ (boseZeroTraceSet F K : Set Kˣ) :=
    Finset.mem_coe.mpr (mem_boseZeroTraceSet_iff.mpr hu)
  by_cases h2 : (2 : F) = 0
  · have hcard_units : 1 < Fintype.card Fˣ := by rw [Fintype.card_units, hF]; omega
    have _ : Nontrivial Fˣ := Fintype.one_lt_card_iff_nontrivial.mp hcard_units
    obtain ⟨c, hc⟩ := exists_ne (1 : Fˣ)
    let cu : Kˣ := Units.map (algebraMap F K).toMonoidHom c
    have hcu : cu ≠ 1 := fun h1 ↦ hc (Units.ext (by simpa [cu] using congrArg Units.val h1))
    let a : Kˣ := cu * u
    let b : Kˣ := cu⁻¹ * u
    have ha : a ∈ (boseZeroTraceSet F K : Set Kˣ) := by
      rw [Finset.mem_coe, mem_boseZeroTraceSet_iff]
      have htr : Algebra.trace F K (a : K) = (c : F) • Algebra.trace F K (u : K) := by
        simp [a, cu, ← Algebra.smul_def, map_smul]
      rw [htr, hu, smul_zero]
    have hb : b ∈ (boseZeroTraceSet F K : Set Kˣ) := by
      rw [Finset.mem_coe, mem_boseZeroTraceSet_iff]
      have htr : Algebra.trace F K (b : K) = ((c⁻¹ : Fˣ) : F) • Algebra.trace F K (u : K) := by
        simp only [b, cu, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map,
          RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← map_inv, ← Algebra.smul_def,
          map_smul]
      rw [htr, hu, smul_zero]
    have hmul : a * b = u * u := by
      calc a * b = (cu * u) * (cu⁻¹ * u) := rfl
        _ = (cu * cu⁻¹) * (u * u) := mul_mul_mul_comm cu u cu⁻¹ u
        _ = u * u := by rw [mul_inv_cancel, one_mul]
    have hau : a ≠ u := fun heq ↦ hcu (mul_right_cancel (b := u) (by simpa [a] using heq))
    rcases hSidon ha hb hu_mem hu_mem hmul with ⟨hac, _⟩ | ⟨had, _⟩
    · exact hau hac
    · exact hau had
  · have hneg : -u ∈ (boseZeroTraceSet F K : Set Kˣ) := by
      rw [Finset.mem_coe, mem_boseZeroTraceSet_iff, Units.val_neg, map_neg, hu, neg_zero]
    have hne : -u ≠ u := fun hneg_eq ↦ h2 <| by
      have hval : -(u : K) = (u : K) := congrArg Units.val hneg_eq
      have h2u : (2 : K) * (u : K) = 0 := by linear_combination -hval
      exact (algebraMap F K).injective <| by
        simpa only [map_ofNat, map_zero] using (mul_eq_zero.mp h2u).resolve_right u.ne_zero
    rcases hSidon hu_mem hu_mem hneg hneg (by simp : u * u = (-u) * (-u)) with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne h1.symm
    · exact hne h1.symm

/-- Public non-vacuity witness for the Bose erratum hypotheses at `q = 3` (`ZMod 3` and
`GaloisField 3 2`). -/
theorem boseErratum_nonvacuity :
    ∃ (F K : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra F K),
      Fintype.card F = 3 ∧ 3 ≤ Fintype.card F ∧ Module.finrank F K = 2 ∧
      (boseZeroTraceSet F K).card = 2 ∧ (boseZeroTraceSet F K).card ≠ 3 ∧
      ¬ Set.IsMulSidon (boseZeroTraceSet F K : Set Kˣ) := by
  classical
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hF : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hK : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 := GaloisField.finrank 3 two_ne_zero
  exact ⟨ZMod 3, GaloisField 3 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hF, le_of_eq hF.symm, hK,
    boseZeroTraceSet_card_eq_sub_one hF hK, boseZeroTraceSet_card_ne hF hK,
    boseZeroTraceSet_not_isMulSidon hF hK (by decide)⟩

/-- Trace-`1` Bose unit subset `{x ∈ Kˣ : Tr_{K/F}(x) = 1}` in `Kˣ`. -/
noncomputable def boseTraceOneSet (F K : Type*) [Field F] [DecidableEq F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] : Finset Kˣ :=
  Finset.univ.filter fun x : Kˣ ↦ Algebra.trace F K (x : K) = 1

/-- Definitional unfolding of `boseTraceOneSet`. -/
theorem boseTraceOneSet_def (F K : Type*) [Field F] [DecidableEq F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] :
    boseTraceOneSet F K = Finset.univ.filter fun x : Kˣ ↦ Algebra.trace F K (x : K) = 1 := by
  rfl

@[simp]
theorem mem_boseTraceOneSet_iff {F K : Type*} [Field F] [DecidableEq F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] {x : Kˣ} :
    x ∈ boseTraceOneSet F K ↔ Algebra.trace F K (x : K) = 1 := by
  simp [boseTraceOneSet]

private lemma card_boseGroup {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] {q : ℕ} (hF : Fintype.card F = q)
    (hK : Module.finrank F K = 2) :
    Fintype.card Kˣ = q ^ 2 - 1 := by
  rw [Fintype.card_units, Module.card_eq_pow_finrank (K := F), hF, hK]

/-- When `|F| = q` and `[K : F] = 2`, the sharp Bose set `boseTraceOneSet F K` has cardinality
`q`. -/
theorem card_boseTraceOneSet {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Fintype K] [DecidableEq K] [Algebra F K] {q : ℕ} (hF : Fintype.card F = q)
    (hK : Module.finrank F K = 2) :
    (boseTraceOneSet F K).card = q := by
  let e : boseTraceOneSet F K ≃ {x : K // Algebra.trace F K x = 1} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨(x : K), mem_boseTraceOneSet_iff.mp hx⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨Units.mk0 x (by rintro rfl; rw [map_zero] at hx; exact zero_ne_one hx),
          mem_boseTraceOneSet_iff.mpr hx⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext; rfl }
  rw [← Fintype.card_coe (boseTraceOneSet F K), Fintype.card_congr e, ← Nat.card_eq_fintype_card,
    FiniteField.natCard_trace_fiber (K := F) (L := K) 1, Nat.card_eq_fintype_card, hF, hK]
  simp

/-- For every quadratic finite-field extension `K / F`, `boseTraceOneSet F K` is a multiplicative
Sidon set in `Kˣ`. -/
theorem isMulSidon_boseTraceOneSet {F K : Type*} [Field F] [DecidableEq F] [Field K]
    [Fintype K] [DecidableEq K] [Algebra F K] (hK : Module.finrank F K = 2) :
    Set.IsMulSidon (boseTraceOneSet F K : Set Kˣ) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F K).injective
  let _ : Fintype F := Fintype.ofFinite F
  intro a ha b hb c hc d hd hmul
  rw [Finset.mem_coe, mem_boseTraceOneSet_iff] at ha hb hc hd
  have hpow_tr : ∀ x : K, Algebra.trace F K x = 1 → x ^ Fintype.card F = 1 - x := fun x hx ↦ by
    have hsum := FiniteField.algebraMap_trace_eq_sum_pow F K x
    rw [hx, map_one, hK, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      pow_one, Nat.card_eq_fintype_card] at hsum
    exact eq_sub_of_add_eq' hsum.symm
  have hmulK : (a : K) * (b : K) = (c : K) * (d : K) := congrArg Units.val hmul
  have heq_sub : (1 - (a : K)) * (1 - (b : K)) = (1 - (c : K)) * (1 - (d : K)) := by
    calc (1 - (a : K)) * (1 - (b : K))
        = (a : K) ^ Fintype.card F * (b : K) ^ Fintype.card F := by
          rw [hpow_tr (a : K) ha, hpow_tr (b : K) hb]
      _ = ((a : K) * (b : K)) ^ Fintype.card F := (mul_pow _ _ _).symm
      _ = ((c : K) * (d : K)) ^ Fintype.card F := by rw [hmulK]
      _ = (c : K) ^ Fintype.card F * (d : K) ^ Fintype.card F := mul_pow _ _ _
      _ = (1 - (c : K)) * (1 - (d : K)) := by rw [hpow_tr (c : K) hc, hpow_tr (d : K) hd]
  have haddK : (a : K) + (b : K) = (c : K) + (d : K) := by
    linear_combination -heq_sub + hmulK
  rcases eq_or_eq_of_mul_eq_mul_of_add_eq_add hmulK haddK with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Units.ext h1, Units.ext h2⟩
  · exact Or.inr ⟨Units.ext h1, Units.ext h2⟩

/-- For every prime power `q`, `m(q) ≤ q ^ 2 - 1` via the trace-`1` Bose construction. -/
theorem minSidonGroupSize_le_bose {q : ℕ} (hq : IsPrimePow q) :
    minSidonGroupSize q ≤ q ^ 2 - 1 := by
  classical
  obtain ⟨F, K, _, _, _, _, _, hF, hK, _⟩ :=
    exists_finiteField_extension_of_isPrimePower hq (by decide : 1 ≤ 2)
  have hS_card : q ≤ (boseTraceOneSet F K).card := (card_boseTraceOneSet hF hK).ge
  have hle := minSidonGroupSize_le_card_of_isMulSidon hq.one_lt.le hS_card
    (isMulSidon_boseTraceOneSet hK)
  rwa [card_boseGroup hF hK] at hle

/-- For every prime power `q`, the trace-`1` Bose Sidon set of size `q` lives in a group of
cardinality `q ^ 2 - 1 < q ^ 2`, giving `m(q) ≤ q ^ 2 - 1 < q ^ 2`. -/
theorem bose_card_lt_erdosTuran_card {q : ℕ} (hq : IsPrimePow q) :
    minSidonGroupSize q ≤ q ^ 2 - 1 ∧ q ^ 2 - 1 < q ^ 2 :=
  ⟨minSidonGroupSize_le_bose hq, Nat.sub_lt (pow_pos hq.pos 2) one_pos⟩

/-- For every prime power `q`, there exist a base field `F` of size `q` and a quadratic extension
`K / F` whose trace-`1` Bose Sidon set `boseTraceOneSet F K` has the same cardinality as
`erdosTuranSidon F` while living in a strictly smaller abelian group (`|Kˣ| < |F × F|`). -/
theorem bose_exists_smaller_group_than_erdosTuran {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F K : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra F K),
      Fintype.card F = q ∧ (boseTraceOneSet F K).card = (erdosTuranSidon F).card ∧
      Set.IsMulSidon (boseTraceOneSet F K : Set Kˣ) ∧
      Fintype.card Kˣ < Fintype.card (F × F) := by
  classical
  obtain ⟨F, K, _, _, _, _, _, hF, hK, _⟩ :=
    exists_finiteField_extension_of_isPrimePower hq (by decide : 1 ≤ 2)
  refine ⟨F, K, inferInstance, inferInstance, Classical.decEq F, inferInstance, inferInstance,
    Classical.decEq K, inferInstance, hF, ?_, isMulSidon_boseTraceOneSet hK, ?_⟩
  · rw [card_boseTraceOneSet hF hK, card_erdosTuranSidon, hF]
  · rw [card_boseGroup hF hK, card_erdosTuranGroup hF]
    exact Nat.sub_lt (pow_pos hq.pos 2) one_pos

end Bose

/-! ### 5. Spence Sidon Set -/

section Spence

/-- The Spence Sidon set `{(x, x) : x ∈ Fˣ}` in `Additive Fˣ × F`. -/
def spenceSidon (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (Additive Fˣ × F) :=
  Finset.univ.image fun x : Fˣ ↦ (Additive.ofMul x, (x : F))

/-- Definitional unfolding of `spenceSidon`. -/
theorem spenceSidon_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    spenceSidon F = Finset.univ.image fun x : Fˣ ↦ (Additive.ofMul x, (x : F)) := by
  rfl

@[simp]
theorem mem_spenceSidon_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : Additive Fˣ × F} :
    p ∈ spenceSidon F ↔ ∃ x : Fˣ, Additive.ofMul x = p.1 ∧ (x : F) = p.2 := by
  simp [spenceSidon, Prod.ext_iff]

private lemma card_spenceGroup {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hF : Fintype.card F = q) :
    Fintype.card (Additive Fˣ × F) = q * (q - 1) := by
  rw [Fintype.card_prod, Fintype.card_congr Additive.toMul, Fintype.card_units, hF, mul_comm]

/-- When `|F| = q`, `spenceSidon F` has cardinality `q - 1`. -/
theorem card_spenceSidon {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hF : Fintype.card F = q) :
    (spenceSidon F).card = q - 1 := by
  have hinj : Function.Injective (fun x : Fˣ ↦ (Additive.ofMul x, (x : F))) :=
    fun _ _ h ↦ Additive.ofMul.injective (Prod.mk.inj h).1
  rw [spenceSidon_def, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_units,
    hF]

/-- Over any finite field `F`, `spenceSidon F` is an additive Sidon set in `Additive Fˣ × F`. -/
theorem isAddSidon_spenceSidon {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Set.IsAddSidon (spenceSidon F : Set (Additive Fˣ × F)) := by
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ ⟨x₃, y₃⟩ hp₃ ⟨x₄, y₄⟩ hp₄ hsum
  rw [Finset.mem_coe, mem_spenceSidon_iff] at hp₁ hp₂ hp₃ hp₄
  rcases hp₁ with ⟨a, rfl, rfl⟩
  rcases hp₂ with ⟨b, rfl, rfl⟩
  rcases hp₃ with ⟨c, rfl, rfl⟩
  rcases hp₄ with ⟨d, rfl, rfl⟩
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hsum
  have hmul : (a : F) * (b : F) = (c : F) * (d : F) :=
    congrArg Units.val (Additive.ofMul.injective hsum.1)
  rcases eq_or_eq_of_mul_eq_mul_of_add_eq_add hmul hsum.2 with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · obtain rfl : a = c := Units.ext hac
    obtain rfl : b = d := Units.ext hbd
    exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl : a = d := Units.ext had
    obtain rfl : b = c := Units.ext hbc
    exact Or.inr ⟨rfl, rfl⟩

/-- For every prime power `q`, `m(q - 1) ≤ q * (q - 1)` via the Spence construction. -/
theorem minSidonGroupSize_le_spence {q : ℕ} (hq : IsPrimePow q) :
    minSidonGroupSize (q - 1) ≤ q * (q - 1) := by
  classical
  obtain ⟨F, _, _, hF⟩ := exists_finiteField_of_isPrimePower hq
  have hq2 : 2 ≤ q := hq.two_le
  have hS_card : q - 1 ≤ (spenceSidon F).card := (card_spenceSidon hF).ge
  have hle := minSidonGroupSize_le_card_of_isAddSidon (by omega : 1 ≤ q - 1) hS_card
    isAddSidon_spenceSidon
  rwa [card_spenceGroup hF] at hle

end Spence

/-! ### 6. Hughes Sidon Set -/

section Hughes

/-- The Hughes Sidon set `{(x, y) ∈ Fˣ × Fˣ : x + y = 1}` in `Fˣ × Fˣ`. -/
def hughesSidon (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (Fˣ × Fˣ) :=
  Finset.univ.filter fun p : Fˣ × Fˣ ↦ (p.1 : F) + (p.2 : F) = 1

/-- Definitional unfolding of `hughesSidon`. -/
theorem hughesSidon_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    hughesSidon F = Finset.univ.filter fun p : Fˣ × Fˣ ↦ (p.1 : F) + (p.2 : F) = 1 := by
  rfl

@[simp]
theorem mem_hughesSidon_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : Fˣ × Fˣ} :
    p ∈ hughesSidon F ↔ (p.1 : F) + (p.2 : F) = 1 := by
  simp [hughesSidon]

private lemma card_hughesGroup {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hF : Fintype.card F = q) :
    Fintype.card (Fˣ × Fˣ) = (q - 1) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_units, hF, sq]

/-- When `|F| = q`, `hughesSidon F` has cardinality `q - 2`. -/
theorem card_hughesSidon {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hF : Fintype.card F = q) :
    (hughesSidon F).card = q - 2 := by
  let S : Finset F := Finset.univ \ {(0 : F), 1}
  let e : hughesSidon F ≃ S :=
    { toFun := fun ⟨p, hp⟩ ↦
        ⟨(p.1 : F), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨p.1.ne_zero, fun h1 ↦ p.2.ne_zero ?_⟩
          have hsum := mem_hughesSidon_iff.mp hp
          rw [h1] at hsum
          exact add_left_cancel (hsum.trans (add_zero 1).symm)⟩⟩
      invFun := fun ⟨x, hx⟩ ↦
        have hne : x ≠ 0 ∧ x ≠ 1 := by
          simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
            (Finset.mem_sdiff.mp hx).2
        ⟨(Units.mk0 x hne.1, Units.mk0 (1 - x) (sub_ne_zero.mpr hne.2.symm)),
          mem_hughesSidon_iff.mpr (by simp)⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        ext
        · rfl
        · exact (eq_sub_of_add_eq' (mem_hughesSidon_iff.mp hp)).symm
      right_inv := fun ⟨_, _⟩ ↦ by ext; rfl }
  have hS_card : S.card = q - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF,
      Finset.card_pair zero_ne_one]
  rw [← Fintype.card_coe (hughesSidon F), Fintype.card_congr e, Fintype.card_coe, hS_card]

/-- Over any finite field `F`, `hughesSidon F` is a multiplicative Sidon set in `Fˣ × Fˣ`. -/
theorem isMulSidon_hughesSidon {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Set.IsMulSidon (hughesSidon F : Set (Fˣ × Fˣ)) := by
  intro a ha b hb c hc d hd hmul
  rw [Finset.mem_coe, mem_hughesSidon_iff] at ha hb hc hd
  have h1 : (a.1 : F) * (b.1 : F) = (c.1 : F) * (d.1 : F) := by
    simpa only [Prod.fst_mul, Units.val_mul] using
      congrArg (fun p : Fˣ × Fˣ ↦ (p.1 : F)) hmul
  have h2 : (a.2 : F) * (b.2 : F) = (c.2 : F) * (d.2 : F) := by
    simpa only [Prod.snd_mul, Units.val_mul] using
      congrArg (fun p : Fˣ × Fˣ ↦ (p.2 : F)) hmul
  have ha2 : (a.2 : F) = 1 - (a.1 : F) := eq_sub_of_add_eq' ha
  have hb2 : (b.2 : F) = 1 - (b.1 : F) := eq_sub_of_add_eq' hb
  have hc2 : (c.2 : F) = 1 - (c.1 : F) := eq_sub_of_add_eq' hc
  have hd2 : (d.2 : F) = 1 - (d.1 : F) := eq_sub_of_add_eq' hd
  rw [ha2, hb2, hc2, hd2] at h2
  have hadd : (a.1 : F) + (b.1 : F) = (c.1 : F) + (d.1 : F) := by
    linear_combination -h2 + h1
  rcases eq_or_eq_of_mul_eq_mul_of_add_eq_add h1 hadd with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · exact Or.inl ⟨Prod.ext (Units.ext hac) (Units.ext (by rw [ha2, hc2, hac])),
      Prod.ext (Units.ext hbd) (Units.ext (by rw [hb2, hd2, hbd]))⟩
  · exact Or.inr ⟨Prod.ext (Units.ext had) (Units.ext (by rw [ha2, hd2, had])),
      Prod.ext (Units.ext hbc) (Units.ext (by rw [hb2, hc2, hbc]))⟩

/-- For every prime power `q ≥ 3`, `m(q - 2) ≤ (q - 1) ^ 2` via the Hughes construction. -/
theorem minSidonGroupSize_le_hughes {q : ℕ} (hq : IsPrimePow q) (hq3 : 3 ≤ q) :
    minSidonGroupSize (q - 2) ≤ (q - 1) ^ 2 := by
  classical
  obtain ⟨F, _, _, hF⟩ := exists_finiteField_of_isPrimePower hq
  have hS_card : q - 2 ≤ (hughesSidon F).card := (card_hughesSidon hF).ge
  have hle := minSidonGroupSize_le_card_of_isMulSidon (by omega : 1 ≤ q - 2) hS_card
    isMulSidon_hughesSidon
  rwa [card_hughesGroup hF] at hle

end Hughes

/-! ### 7. Unified Summary of Known Dense Sidon Families -/

section Unified

/-- Unified construction summary for every prime power `q`, combining the Erdős--Turán, Singer,
trace-`1` Bose, Spence, and Hughes dense Sidon families. -/
theorem prop_knownDenseSidonSets {q : ℕ} (hq : IsPrimePow q) :
    (Odd q → ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = q ∧ 2 < ringChar F ∧
      Fintype.card (F × F) = q ^ 2 ∧ (erdosTuranSidon F).card = q ∧
      Set.IsAddSidon (erdosTuranSidon F : Set (F × F))) ∧
    (∃ (F K : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra F K),
      Fintype.card F = q ∧ Module.finrank F K = 3 ∧
      Fintype.card (singerGroup F K) = q ^ 2 + q + 1 ∧ (singerSidon F K).card = q + 1 ∧
      Set.IsMulSidon (singerSidon F K : Set (singerGroup F K))) ∧
    (∃ (F K : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra F K),
      Fintype.card F = q ∧ Module.finrank F K = 2 ∧
      Fintype.card Kˣ = q ^ 2 - 1 ∧ (boseTraceOneSet F K).card = q ∧
      Set.IsMulSidon (boseTraceOneSet F K : Set Kˣ)) ∧
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = q ∧ Fintype.card (Additive Fˣ × F) = q * (q - 1) ∧
      (spenceSidon F).card = q - 1 ∧
      Set.IsAddSidon (spenceSidon F : Set (Additive Fˣ × F))) ∧
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = q ∧ Fintype.card (Fˣ × Fˣ) = (q - 1) ^ 2 ∧
      (hughesSidon F).card = q - 2 ∧
      Set.IsMulSidon (hughesSidon F : Set (Fˣ × Fˣ))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hodd
    obtain ⟨F, _, _, hF⟩ := exists_finiteField_of_isPrimePower hq
    have hgt : 2 < ringChar F := two_lt_ringChar_of_odd_card (hF.symm ▸ hodd)
    exact ⟨F, inferInstance, inferInstance, hF, hgt, card_erdosTuranGroup hF,
      by rw [card_erdosTuranSidon, hF], isAddSidon_erdosTuranSidon hgt⟩
  · obtain ⟨F, K, _, _, _, _, _, hF, hK, _⟩ :=
      exists_finiteField_extension_of_isPrimePower hq (by decide : 1 ≤ 3)
    exact ⟨F, K, inferInstance, inferInstance, Classical.decEq F, inferInstance, inferInstance,
      Classical.decEq K, inferInstance, hF, hK, card_singerGroup hF hK,
      card_singerSidon hF hK, isMulSidon_singerSidon hK⟩
  · obtain ⟨F, K, _, _, _, _, _, hF, hK, _⟩ :=
      exists_finiteField_extension_of_isPrimePower hq (by decide : 1 ≤ 2)
    exact ⟨F, K, inferInstance, inferInstance, Classical.decEq F, inferInstance, inferInstance,
      Classical.decEq K, inferInstance, hF, hK, card_boseGroup hF hK,
      card_boseTraceOneSet hF hK, isMulSidon_boseTraceOneSet hK⟩
  · obtain ⟨F, _, _, hF⟩ := exists_finiteField_of_isPrimePower hq
    exact ⟨F, inferInstance, inferInstance, Classical.decEq F, hF, card_spenceGroup hF,
      card_spenceSidon hF, isAddSidon_spenceSidon⟩
  · obtain ⟨F, _, _, hF⟩ := exists_finiteField_of_isPrimePower hq
    exact ⟨F, inferInstance, inferInstance, Classical.decEq F, hF, card_hughesGroup hF,
      card_hughesSidon hF, isMulSidon_hughesSidon⟩

end Unified

end Papers.arxiv_2501_14938
