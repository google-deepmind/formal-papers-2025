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

public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import PaperLib.InformationTheory.Coding.BCHCode.Bounds

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# BCH Code Carriers, Coset Leaders, and Divisor Scaling

Foundational BCH-code, cyclotomic-coset-leader, and scaling results from Sections 1–2 of
Run Zheng, Nung-Sing Sze, and Zejun Huang, *The dimension and Bose distance of some BCH codes of
length $\frac{q^m-1}{\lambda}$* (`arXiv:2510.02020v2`), under standard Lean axioms.

* **Main declarations**: `genCosetUnion`, `bchGenPoly`, `bchCode`, `narrowSenseBCHCode`,
  `bchBoseDistance`, `finrank_bchCode`, `bchCode_eq_iff_genCosetUnion_eq`,
  `bchBoseDistance_eq_self_of_ssubset`, `cosetLeader`, `IsCosetLeader`, `cosetLeaderSet`,
  `cosetLeaderCardSet`, `finrank_narrowSenseBCHCode_eq_sub_sum`, `bchBoseDistance_narrowSense_eq`,
  `isCosetLeader_mul_iff`, `card_cyclotomicCoset_mul`, `card_cosetLeaderCardSet_eq_filter_dvd`,
  `NCount`, `orderOf_of_eq_pow_sub_one_div`, `exists_primitiveElement_and_primitiveRoot`.
* **Source correspondence**: Section 1 (`bchGenPoly`, `bchCode`, `narrowSenseBCHCode`,
  `bchBoseDistance`); Section 2 Eqs. `(ndimeq)`, `(boseeq)`, `(dimeq)`, Lemma `cos2`, Cor. `cor1`.
* **Source notes**: None.
-/

@[expose] public section

namespace Papers.arxiv_2510_02020

open Finset Polynomial

/-! ### BCH generator polynomials, codes, and Bose distance -/

section BCHCodes

/-- Union of `q`-cyclotomic cosets modulo `n` over exponents `b, b + 1, …, b + δ - 2`,
instantiating `Coding.bchDefiningSet`. -/
abbrev genCosetUnion (n q b δ : ℕ) : Finset (ZMod n) :=
  Coding.bchDefiningSet q n δ (b : ℤ)

/-- Membership characterization for `genCosetUnion`. -/
theorem mem_genCosetUnion {n q b δ : ℕ} {x : ZMod n} :
    x ∈ genCosetUnion n q b δ ↔
      ∃ a ∈ Finset.Ico b (b + (δ - 1)), x ∈ ZMod.cyclotomicCoset n q (a : ZMod n) := by
  rw [genCosetUnion, Coding.mem_bchDefiningSet]
  refine ⟨fun ⟨k, hk, hx⟩ ↦ ⟨b + k, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩,
      by simpa [Nat.cast_add] using hx⟩,
    fun ⟨a, ha, hx⟩ ↦ ?_⟩
  rw [Finset.mem_Ico] at ha
  exact ⟨a - b, by omega, by
    simpa [show ((b : ℤ) + ((a - b : ℕ) : ℤ) : ℤ) = (a : ℤ) by omega] using hx⟩

/-- For `δ = 0`, `genCosetUnion` is empty. -/
@[simp] theorem genCosetUnion_zero (n q b : ℕ) : genCosetUnion n q b 0 = ∅ := by
  rw [genCosetUnion, Coding.bchDefiningSet_def]; simp

/-- For `δ = 1`, `genCosetUnion` is empty. -/
@[simp] theorem genCosetUnion_one (n q b : ℕ) : genCosetUnion n q b 1 = ∅ := by
  rw [genCosetUnion, Coding.bchDefiningSet_def]; simp

/-- Monotonicity of `genCosetUnion` in `δ`. -/
theorem genCosetUnion_mono {n q b δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) :
    genCosetUnion n q b δ₁ ⊆ genCosetUnion n q b δ₂ := by
  intro x hx; rcases mem_genCosetUnion.mp hx with ⟨a, ha, hxa⟩
  rw [Finset.mem_Ico] at ha
  exact mem_genCosetUnion.mpr ⟨a, Finset.mem_Ico.mpr ⟨ha.1, by omega⟩, hxa⟩

/-- When `δ ≥ n + 1`, `genCosetUnion n q b δ` equals `Finset.univ`. -/
theorem genCosetUnion_eq_univ_of_lt {n q b δ : ℕ} [NeZero n] (h : n < δ) :
    genCosetUnion n q b δ = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun z ↦ mem_genCosetUnion.mpr ?_
  refine ⟨b + (z - (b : ZMod n)).val,
    Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by have := (z - (b : ZMod n)).val_lt; omega⟩, ?_⟩
  simpa [Nat.cast_add, ZMod.natCast_zmod_val] using ZMod.self_mem_cyclotomicCoset n q z

/-- BCH generator polynomial over `F` for `β : E`, designed distance `δ`, and offset `b`,
instantiating `Coding.bchGenPoly`. -/
noncomputable abbrev bchGenPoly (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (n : ℕ) [NeZero n] (β : E) (δ b : ℕ) : F[X] :=
  Coding.bchGenPoly F n β δ (b : ℤ)

/-- When `β` is a primitive `n`-th root of unity (`n ≠ 0`), `bchGenPoly F n β δ b` is monic. -/
theorem bchGenPoly_monic (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ b : ℕ) :
    (bchGenPoly F n β δ b).Monic :=
  Coding.bchGenPoly_monic F hβ δ (b : ℤ)

/-- When `β` is a primitive `n`-th root of unity (`n ≠ 0`), `bchGenPoly F n β δ b ≠ 0`. -/
theorem bchGenPoly_ne_zero (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ b : ℕ) :
    bchGenPoly F n β δ b ≠ 0 :=
  (bchGenPoly_monic F hβ δ b).ne_zero

/-- When `β` is a primitive `n`-th root of unity, `bchGenPoly F n β δ b ∣ X ^ n - 1`. -/
theorem bchGenPoly_dvd_X_pow_sub_one (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ b : ℕ) :
    bchGenPoly F n β δ b ∣ X ^ n - 1 :=
  Coding.bchGenPoly_dvd_X_pow_sub_one F hβ δ (b : ℤ)

/-- Splitting of `bchGenPoly F n β δ b` in `E[X]` over `genCosetUnion n (Fintype.card F) b δ`. -/
theorem map_bchGenPoly_eq_prod_genCosetUnion (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ b : ℕ) :
    (bchGenPoly F n β δ b).map (algebraMap F E) =
      ∏ i ∈ genCosetUnion n (Fintype.card F) b δ, (X - C (β ^ i.val)) :=
  Coding.map_bchGenPoly_eq_prod F hβ δ (b : ℤ)

/-- The degree of `bchGenPoly F n β δ b` equals `#(genCosetUnion n (Fintype.card F) b δ)`. -/
theorem natDegree_bchGenPoly_eq_card_genCosetUnion (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ b : ℕ) :
    (bchGenPoly F n β δ b).natDegree = #(genCosetUnion n (Fintype.card F) b δ) :=
  Coding.natDegree_bchGenPoly F hβ δ (b : ℤ)

/-- The BCH code `C_{(q, n, δ, b)}` of length `n` over `F`, instantiating `Coding.bchCode`. -/
noncomputable abbrev bchCode (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (n : ℕ) [NeZero n] (β : E) (δ b : ℕ) : TauCeti.LinearCode F (Fin n) :=
  Coding.bchCode F n β δ (b : ℤ)

/-- Membership characterization for `bchCode`. -/
theorem mem_bchCode_iff {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} {δ b : ℕ} {v : Fin n → F} :
    v ∈ bchCode F n β δ b ↔ bchGenPoly F n β δ b ∣ TauCeti.codewordToPoly v :=
  Coding.mem_bchCode_iff F

/-- Every `bchCode` associated to a primitive `n`-th root of unity (`n ≠ 0`) is cyclic. -/
theorem isCyclicCode_bchCode (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ b : ℕ) :
    TauCeti.IsCyclicCode (bchCode F n β δ b) :=
  Coding.isCyclicCode_bchCode F hβ δ (b : ℤ)

/-- The narrow-sense BCH code `C_{(q, n, δ)} = C_{(q, n, δ, 1)}`. -/
noncomputable abbrev narrowSenseBCHCode (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (n : ℕ) [NeZero n] (β : E) (δ : ℕ) : TauCeti.LinearCode F (Fin n) :=
  Coding.bchCode F n β δ 1

/-- Every `narrowSenseBCHCode` for a primitive `n`-th root of unity (`n ≠ 0`) is cyclic. -/
theorem isCyclicCode_narrowSenseBCHCode (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ : ℕ) :
    TauCeti.IsCyclicCode (narrowSenseBCHCode F n β δ) :=
  Coding.isCyclicCode_bchCode F hβ δ 1

/-- Dimension formula for BCH codes: `dim(C_{(q, n, δ, b)}) = n - |⋃_{a=b}^{b+δ-2} C_n(a)|`. -/
theorem finrank_bchCode (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (δ b : ℕ) :
    Module.finrank F (bchCode F n β δ b) = n - #(genCosetUnion n (Fintype.card F) b δ) :=
  Coding.finrank_bchCode F hβ δ (b : ℤ)

private lemma eq_of_monic_dvd_of_natDegree_eq {F : Type*} [Field F] {f g : F[X]}
    (hf : f.Monic) (hg : g.Monic) (hdvd : f ∣ g) (hdeg : f.natDegree = g.natDegree) : f = g := by
  obtain ⟨q, rfl⟩ := hdvd; have hq0 : q ≠ 0 := right_ne_zero_of_mul hg.ne_zero
  have hmul := Polynomial.natDegree_mul hf.ne_zero hq0
  have hqc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0)
  have hlc : q.coeff 0 = 1 := by
    have h := hg.leadingCoeff
    rwa [Polynomial.leadingCoeff_mul, hf.leadingCoeff, one_mul, hqc, Polynomial.leadingCoeff_C] at h
  rw [hqc, hlc, Polynomial.C_1, mul_one]

private lemma cyclicCodeOfGenPoly_eq_iff_of_monic_dvd {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g₁ g₂ : F[X]} (hm₁ : g₁.Monic) (hd₁ : g₁ ∣ X ^ n - 1) (hm₂ : g₂.Monic)
    (hd₂ : g₂ ∣ X ^ n - 1) :
    TauCeti.cyclicCodeOfGenPoly n g₁ = TauCeti.cyclicCodeOfGenPoly n g₂ ↔ g₁ = g₂ := by
  refine ⟨fun hcode ↦ ?_, fun h ↦ by rw [h]⟩
  have hdeg1 := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hd₁
  have hdeg2 := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hd₂
  have hfin : Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g₁) =
      Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g₂) := by rw [hcode]
  rw [TauCeti.finrank_cyclicCodeOfGenPoly hd₁, TauCeti.finrank_cyclicCodeOfGenPoly hd₂] at hfin
  by_cases hn : g₁.natDegree = n
  · have hXm : (X ^ n - 1 : F[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
    have hXd : (X ^ n - 1 : F[X]).natDegree = n := by
      rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
    exact (eq_of_monic_dvd_of_natDegree_eq hm₁ hXm hd₁ (by omega)).trans
      (eq_of_monic_dvd_of_natDegree_eq hm₂ hXm hd₂ (by omega)).symm
  · have hdvd : ∀ {a b : F[X]}, a.natDegree < n →
        TauCeti.cyclicCodeOfGenPoly n a = TauCeti.cyclicCodeOfGenPoly n b → b ∣ a := fun ha hc ↦ by
      have hlt := Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ha)
      have hm := TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hlt (dvd_refl _)
      rwa [hc, TauCeti.mem_cyclicCodeOfGenPoly,
        TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hlt] at hm
    exact Polynomial.eq_of_monic_of_associated hm₁ hm₂
      (associated_of_dvd_dvd (hdvd (by omega) hcode.symm) (hdvd (by omega) hcode))

/-- Equality of BCH codes is equivalent to equality of their defining coset unions. -/
theorem bchCode_eq_iff_genCosetUnion_eq (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) {δ δ' b b' : ℕ} :
    bchCode F n β δ b = bchCode F n β δ' b' ↔
      genCosetUnion n (Fintype.card F) b δ = genCosetUnion n (Fintype.card F) b' δ' := by
  classical
  rw [bchCode, Coding.bchCode_def, bchCode, Coding.bchCode_def,
    cyclicCodeOfGenPoly_eq_iff_of_monic_dvd
      (bchGenPoly_monic F hβ δ b) (bchGenPoly_dvd_X_pow_sub_one F hβ δ b)
      (bchGenPoly_monic F hβ δ' b') (bchGenPoly_dvd_X_pow_sub_one F hβ δ' b')]
  refine ⟨fun hg ↦ ?_, fun hU ↦ Polynomial.map_injective (algebraMap F E)
    (algebraMap F E).injective (by simp only [map_bchGenPoly_eq_prod_genCosetUnion F hβ, hU])⟩
  have hmap := congrArg (Polynomial.map (algebraMap F E)) hg
  simp only [map_bchGenPoly_eq_prod_genCosetUnion F hβ] at hmap
  ext j; have hj := congrArg (fun p : E[X] ↦ p.eval (β ^ j.val) = 0) hmap
  simpa [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero,
    (ZMod.pow_val_injective hβ).eq_iff] using hj

/-- Bose distance of `bchCode F n β δ b`: largest `d' ∈ [2, n]` giving the same BCH code. -/
noncomputable def bchBoseDistance (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (n : ℕ) [NeZero n] (β : E) (δ b : ℕ) : ℕ :=
  sSup {d' : ℕ | 2 ≤ d' ∧ d' ≤ n ∧ bchCode F n β δ b = bchCode F n β d' b}

/-- The Bose distance never exceeds the code length `n`. -/
theorem bchBoseDistance_le_n (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (n : ℕ) [NeZero n] (β : E) (δ b : ℕ) : bchBoseDistance F n β δ b ≤ n :=
  csSup_le' fun _ h ↦ h.2.1

/-- Any `d' ∈ [2, n]` yielding the same BCH code is at most the Bose distance. -/
theorem le_bchBoseDistance_of_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} {δ b d' : ℕ} (hd2 : 2 ≤ d') (hdn : d' ≤ n)
    (heq : bchCode F n β δ b = bchCode F n β d' b) : d' ≤ bchBoseDistance F n β δ b :=
  le_csSup ⟨n, fun _ h ↦ h.2.1⟩ ⟨hd2, hdn, heq⟩

/-- For `2 ≤ δ ≤ n`, `δ ≤ bchBoseDistance F n β δ b`. -/
theorem le_bchBoseDistance {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} {δ b : ℕ} (hδ2 : 2 ≤ δ) (hδn : δ ≤ n) :
    δ ≤ bchBoseDistance F n β δ b := le_bchBoseDistance_of_eq hδ2 hδn rfl

/-- For `2 ≤ δ ≤ n`, `bchCode F n β δ b = bchCode F n β (bchBoseDistance F n β δ b) b`. -/
theorem bchCode_bchBoseDistance (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} {δ b : ℕ} (hδ2 : 2 ≤ δ) (hδn : δ ≤ n) :
    bchCode F n β δ b = bchCode F n β (bchBoseDistance F n β δ b) b :=
  (Nat.sSup_mem (s := {d' : ℕ | 2 ≤ d' ∧ d' ≤ n ∧ bchCode F n β δ b = bchCode F n β d' b})
    ⟨δ, hδ2, hδn, rfl⟩ ⟨n, fun _ h ↦ h.2.1⟩).2.2

/-- Upper bound on `bchBoseDistance` from a uniform upper bound on matching `d' ∈ [2, n]`. -/
theorem bchBoseDistance_le_of_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} {δ b k : ℕ} (hδ2 : 2 ≤ δ) (hδn : δ ≤ n)
    (hk : ∀ d', 2 ≤ d' → d' ≤ n → bchCode F n β δ b = bchCode F n β d' b → d' ≤ k) :
    bchBoseDistance F n β δ b ≤ k :=
  csSup_le ⟨δ, hδ2, hδn, rfl⟩ fun d' hd' ↦ hk d' hd'.1 hd'.2.1 hd'.2.2

/-- When `bchCode F n β δ b ≠ ⊥`, the upper bound `d' ≤ n` in `bchBoseDistance` is automatic. -/
theorem bchBoseDistance_eq_sSup_unbounded (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) {δ b : ℕ} (hne : bchCode F n β δ b ≠ ⊥) :
    bchBoseDistance F n β δ b =
      sSup {d' : ℕ | 2 ≤ d' ∧ bchCode F n β δ b = bchCode F n β d' b} := by
  rw [bchBoseDistance]; congr 1; ext d'
  refine ⟨fun ⟨h2, _, heq⟩ ↦ ⟨h2, heq⟩, fun ⟨h2, heq⟩ ↦ ⟨h2, ?_, heq⟩⟩
  by_contra hn; exact hne (heq.trans (Submodule.finrank_eq_zero.mp <| by
    rw [finrank_bchCode F hβ d' b, genCosetUnion_eq_univ_of_lt (Nat.lt_of_not_ge hn),
      Finset.card_univ, ZMod.card, Nat.sub_self]))

/-- If `2 ≤ δ < n` and `genCosetUnion` strictly grows at `δ + 1`, then `bchBoseDistance = δ`. -/
theorem bchBoseDistance_eq_self_of_ssubset (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) {δ b : ℕ} (hδ2 : 2 ≤ δ) (hδn : δ < n)
    (hsub : genCosetUnion n (Fintype.card F) b δ ⊂ genCosetUnion n (Fintype.card F) b (δ + 1)) :
    bchBoseDistance F n β δ b = δ := by
  refine le_antisymm ?_ (le_bchBoseDistance hδ2 hδn.le); by_contra hlt
  have hcode : bchCode F n β δ b = bchCode F n β (bchBoseDistance F n β δ b) b :=
    bchCode_bchBoseDistance F hδ2 hδn.le
  rw [bchCode_eq_iff_genCosetUnion_eq F hβ] at hcode
  exact hsub.not_subset ((hcode ▸ genCosetUnion_mono (n := n) (q := Fintype.card F) (b := b)
    (Nat.lt_of_not_ge hlt)))

end BCHCodes

/-! ### Coset leaders and narrow-sense BCH formulas -/

section CosetLeaders

/-- The **coset leader** of the `q`-cyclotomic coset of `a` modulo `n`, instantiating
`ZMod.cosetLeader`. -/
abbrev cosetLeader (n q : ℕ) [NeZero n] (a : ℕ) : ℕ :=
  (ZMod.cosetLeader n q (a : ZMod n)).val

/-- Every coset leader modulo `n` is strictly less than `n`. -/
theorem cosetLeader_lt (n q : ℕ) [NeZero n] (a : ℕ) : cosetLeader n q a < n :=
  (ZMod.cosetLeader n q (a : ZMod n)).val_lt

/-- `(cosetLeader n q a : ZMod n)` belongs to `ZMod.cyclotomicCoset n q (a : ZMod n)`. -/
theorem cosetLeader_cast_mem (n q : ℕ) [NeZero n] (a : ℕ) :
    (cosetLeader n q a : ZMod n) ∈ ZMod.cyclotomicCoset n q (a : ZMod n) := by
  simpa [cosetLeader, ZMod.natCast_zmod_val] using ZMod.cosetLeader_mem_cyclotomicCoset n q _

/-- `cosetLeader n q a ≤ x.val` for every `x ∈ ZMod.cyclotomicCoset n q (a : ZMod n)`. -/
theorem cosetLeader_le_val {n q : ℕ} [NeZero n] {a : ℕ} {x : ZMod n}
    (hx : x ∈ ZMod.cyclotomicCoset n q (a : ZMod n)) : cosetLeader n q a ≤ x.val :=
  ZMod.val_cosetLeader_le hx

/-- `cosetLeader n q a ≤ (a * q ^ i) % n` for every `i : ℕ`. -/
theorem cosetLeader_le_mod (n q : ℕ) [NeZero n] (a i : ℕ) :
    cosetLeader n q a ≤ (a * q ^ i) % n := by
  simpa only [ZMod.val_natCast] using cosetLeader_le_val
    (ZMod.mem_cyclotomicCoset.mpr ⟨i, by simp [Nat.cast_mul, Nat.cast_pow]⟩ :
      ((a * q ^ i : ℕ) : ZMod n) ∈ ZMod.cyclotomicCoset n q (a : ZMod n))

/-- For `a < n`, `cosetLeader n q a ≤ a`. -/
theorem cosetLeader_le_self {n q : ℕ} [NeZero n] {a : ℕ} (ha : a < n) :
    cosetLeader n q a ≤ a := by
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha] using
    cosetLeader_le_val (ZMod.self_mem_cyclotomicCoset n q (a : ZMod n))

/-- The coset leader of `0` is `0`. -/
@[simp] theorem cosetLeader_zero (n q : ℕ) [NeZero n] : cosetLeader n q 0 = 0 := by
  simp [cosetLeader, ZMod.cosetLeader_zero]

/-- Under `q.Coprime n`, the coset of `cosetLeader n q a` equals the coset of `a`. -/
theorem cyclotomicCoset_cosetLeader {n q : ℕ} [NeZero n] (hcop : q.Coprime n) (a : ℕ) :
    ZMod.cyclotomicCoset n q (cosetLeader n q a : ZMod n) =
      ZMod.cyclotomicCoset n q (a : ZMod n) :=
  ZMod.cyclotomicCoset_eq_of_mem hcop (cosetLeader_cast_mem n q a)

/-- Under `q.Coprime n`, elements in the same coset have the same coset leader. -/
theorem cosetLeader_eq_of_mem {n q a b : ℕ} [NeZero n] (hcop : q.Coprime n)
    (hb : (b : ZMod n) ∈ ZMod.cyclotomicCoset n q (a : ZMod n)) :
    cosetLeader n q b = cosetLeader n q a := by
  simp only [cosetLeader, ZMod.cosetLeader_eq_of_mem hcop hb]

/-- Predicate expressing that `a ∈ [0, n - 1]` is the coset leader of its `q`-cyclotomic coset,
instantiating `ZMod.IsCosetLeader`. -/
abbrev IsCosetLeader (n q : ℕ) (a : ℕ) : Prop :=
  a < n ∧ ZMod.IsCosetLeader n q (a : ZMod n)

/-- Definitional unfolding of `IsCosetLeader` in terms of `cosetLeader`. -/
theorem isCosetLeader_iff {n q : ℕ} [NeZero n] {a : ℕ} :
    IsCosetLeader n q a ↔ a < n ∧ cosetLeader n q a = a := by
  refine and_congr_right fun ha ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [cosetLeader, ← h.eq_cosetLeader, ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  · rw [ZMod.isCosetLeader_iff]; intro x hx
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha, ← h]
    exact cosetLeader_le_val hx

/-- Decidability instance for `IsCosetLeader n q`. -/
instance instDecidablePredIsCosetLeader (n q : ℕ) :
    DecidablePred (IsCosetLeader n q) :=
  fun a ↦ inferInstanceAs (Decidable (a < n ∧ ZMod.IsCosetLeader n q (a : ZMod n)))

/-- An element satisfying `IsCosetLeader n q a` is strictly less than `n`. -/
theorem IsCosetLeader.lt {n q a : ℕ} (h : IsCosetLeader n q a) : a < n := h.1

/-- An element satisfying `IsCosetLeader n q a` equals `cosetLeader n q a`. -/
theorem IsCosetLeader.cosetLeader_eq {n q : ℕ} [NeZero n] {a : ℕ} (h : IsCosetLeader n q a) :
    cosetLeader n q a = a :=
  (isCosetLeader_iff.mp h).2

/-- Characterization of `IsCosetLeader n q a` via `a ≤ x.val` for all `x ∈ C_n(a)`. -/
theorem isCosetLeader_iff_forall_mem {n q a : ℕ} :
    IsCosetLeader n q a ↔ a < n ∧ ∀ x ∈ ZMod.cyclotomicCoset n q (a : ZMod n), a ≤ x.val :=
  and_congr_right fun ha ↦ by rw [ZMod.isCosetLeader_iff, ZMod.val_natCast, Nat.mod_eq_of_lt ha]

/-- Characterization of `IsCosetLeader n q a` via `a ≤ (a * q ^ i) % n` for all `i : ℕ`. -/
theorem isCosetLeader_iff_forall_le {n q : ℕ} [NeZero n] {a : ℕ} :
    IsCosetLeader n q a ↔ a < n ∧ ∀ i : ℕ, a ≤ (a * q ^ i) % n := by
  rw [isCosetLeader_iff_forall_mem]; refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h x hx ↦ ?_⟩
  · have hmem : ((a * q ^ i : ℕ) : ZMod n) ∈ ZMod.cyclotomicCoset n q (a : ZMod n) :=
      ZMod.mem_cyclotomicCoset.mpr ⟨i, by simp [Nat.cast_mul, Nat.cast_pow]⟩
    simpa only [ZMod.val_natCast] using h _ hmem
  · rcases ZMod.mem_cyclotomicCoset.mp hx with ⟨i, rfl⟩
    simpa only [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast] using h i

/-- `cosetLeader n q a` is always a coset leader. -/
theorem isCosetLeader_cosetLeader (n q : ℕ) [NeZero n] (a : ℕ) :
    IsCosetLeader n q (cosetLeader n q a) :=
  isCosetLeader_iff_forall_mem.mpr ⟨cosetLeader_lt n q a, fun _ hx ↦
    cosetLeader_le_val (ZMod.cyclotomicCoset_subset_of_mem (cosetLeader_cast_mem n q a) hx)⟩

/-- `0` is always a coset leader modulo `n`. -/
theorem isCosetLeader_zero (n q : ℕ) [NeZero n] : IsCosetLeader n q 0 :=
  isCosetLeader_iff.mpr ⟨NeZero.pos n, cosetLeader_zero n q⟩

/-- When `1 < n` and `q.Coprime n`, `1` is a coset leader modulo `n`. -/
theorem isCosetLeader_one {n q : ℕ} [NeZero n] (hn : 1 < n) (hcop : q.Coprime n) :
    IsCosetLeader n q 1 := by
  rw [isCosetLeader_iff_forall_le]; refine ⟨hn, fun i ↦ Nat.pos_of_ne_zero fun hmod ↦ ?_⟩
  have hgcd : n ∣ (q ^ i).gcd n :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by simpa using hmod)) dvd_rfl
  rw [hcop.pow_left i] at hgcd; have := Nat.eq_one_of_dvd_one hgcd; omega

/-- When `1 < q`, `q.Coprime n`, and `0 < a`, no multiple of `q` is a coset leader modulo `n`. -/
theorem not_isCosetLeader_of_dvd {n q : ℕ} [NeZero n] {a : ℕ} (hq : 1 < q) (hcop : q.Coprime n)
    (ha : 0 < a) (hdvd : q ∣ a) : ¬ IsCosetLeader n q a := by
  intro hlead; rcases hdvd with ⟨k, rfl⟩
  have hk_pos := Nat.pos_of_mul_pos_left ha; have hk_n : k < n := lt_trans (by nlinarith) hlead.lt
  have he_pos : 0 < orderOf (q : ZMod n) := by
    rw [← ZMod.coe_unitOfCoprime q hcop, orderOf_units]
    exact (isOfFinOrder_of_finite (ZMod.unitOfCoprime q hcop)).orderOf_pos
  have hle := (isCosetLeader_iff_forall_mem.mp hlead).2 (k : ZMod n)
    (ZMod.mem_cyclotomicCoset.mpr ⟨orderOf (q : ZMod n) - 1, by
      rw [Nat.cast_mul, mul_comm (q : ZMod n), mul_assoc, ← pow_succ',
        Nat.sub_add_cancel he_pos, pow_orderOf_eq_one, mul_one]⟩)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_n] at hle; nlinarith

/-- The set `L^n(c, d)` of coset leaders modulo `n` lying in `[c, d]`. -/
def cosetLeaderSet (n q c d : ℕ) : Finset ℕ :=
  (Finset.Icc c d).filter (IsCosetLeader n q)

/-- Membership characterization for `cosetLeaderSet`. -/
@[simp] theorem mem_cosetLeaderSet {n q c d a : ℕ} :
    a ∈ cosetLeaderSet n q c d ↔ c ≤ a ∧ a ≤ d ∧ IsCosetLeader n q a := by
  rw [cosetLeaderSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The set `L^n_l(c, d)` of coset leaders modulo `n` in `[c, d]` with coset cardinality `l`. -/
def cosetLeaderCardSet (n q l c d : ℕ) : Finset ℕ :=
  (cosetLeaderSet n q c d).filter (fun a : ℕ ↦ #(ZMod.cyclotomicCoset n q (a : ZMod n)) = l)

/-- Membership characterization for `cosetLeaderCardSet`. -/
@[simp] theorem mem_cosetLeaderCardSet {n q l c d a : ℕ} :
    a ∈ cosetLeaderCardSet n q l c d ↔ c ≤ a ∧ a ≤ d ∧ IsCosetLeader n q a ∧
      #(ZMod.cyclotomicCoset n q (a : ZMod n)) = l := by
  rw [cosetLeaderCardSet, Finset.mem_filter, mem_cosetLeaderSet, and_assoc, and_assoc]

/-- Distinct coset leaders in `cosetLeaderSet n q c d` yield pairwise disjoint cosets. -/
theorem pairwiseDisjoint_cyclotomicCoset_cosetLeaderSet {n q c d : ℕ} [NeZero n]
    (hcop : q.Coprime n) :
    ((cosetLeaderSet n q c d : Set ℕ)).PairwiseDisjoint
      (fun a ↦ ZMod.cyclotomicCoset n q (a : ZMod n)) := by
  intro a ha b hb hab; rw [Finset.mem_coe, mem_cosetLeaderSet] at ha hb
  rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop (a : ZMod n) (b : ZMod n) with heq | hdisj
  · exfalso
    have hlead : cosetLeader n q a = cosetLeader n q b := by
      dsimp only [cosetLeader]
      rw [ZMod.cosetLeader_eq_of_mem hcop (heq ▸ ZMod.self_mem_cyclotomicCoset n q (a : ZMod n))]
    exact hab (ha.2.2.cosetLeader_eq.symm.trans (hlead.trans hb.2.2.cosetLeader_eq))
  · exact hdisj

private lemma cosetLeader_pos_of_pos {n q a : ℕ} [NeZero n] (hcop : q.Coprime n)
    (ha1 : 1 ≤ a) (han : a < n) : 1 ≤ cosetLeader n q a := by
  by_contra h0
  have hamem := (ZMod.mem_cyclotomicCoset_comm hcop).mp
    (by simpa [show cosetLeader n q a = 0 by omega] using cosetLeader_cast_mem n q a)
  rw [ZMod.cyclotomicCoset_zero, Finset.mem_singleton, ZMod.natCast_eq_zero_iff] at hamem
  have := Nat.le_of_dvd ha1 hamem; omega

/-- Partition of `genCosetUnion n q 1 δ` into cosets of coset leaders in `[1, δ - 1]`. -/
theorem genCosetUnion_one_eq_biUnion_cosetLeaderSet {n q δ : ℕ} [NeZero n] (hcop : q.Coprime n)
    (hδ1 : 1 ≤ δ) (hδn : δ ≤ n) :
    genCosetUnion n q 1 δ =
      (cosetLeaderSet n q 1 (δ - 1)).biUnion (fun a ↦ ZMod.cyclotomicCoset n q (a : ZMod n)) := by
  ext x; rw [mem_genCosetUnion, Finset.mem_biUnion]
  refine ⟨fun ⟨a, ha, hx⟩ ↦ ?_, fun ⟨a, ha, hx⟩ ↦ ?_⟩
  · rw [Finset.mem_Ico] at ha; have han : a < n := by omega
    exact ⟨cosetLeader n q a, mem_cosetLeaderSet.mpr ⟨cosetLeader_pos_of_pos hcop ha.1 han,
      (cosetLeader_le_self han).trans (by omega), isCosetLeader_cosetLeader n q a⟩,
      by rwa [cyclotomicCoset_cosetLeader hcop a]⟩
  · rw [mem_cosetLeaderSet] at ha; exact ⟨a, Finset.mem_Ico.mpr ⟨ha.1, by omega⟩, hx⟩

/-- Cardinality of `genCosetUnion n q 1 δ` as a sum over `cosetLeaderSet n q 1 (δ - 1)`. -/
theorem card_genCosetUnion_one_eq_sum_cosetLeaderSet {n q δ : ℕ} [NeZero n]
    (hcop : q.Coprime n) (hδ1 : 1 ≤ δ) (hδn : δ ≤ n) :
    #(genCosetUnion n q 1 δ) =
      ∑ a ∈ cosetLeaderSet n q 1 (δ - 1), #(ZMod.cyclotomicCoset n q (a : ZMod n)) := by
  rw [genCosetUnion_one_eq_biUnion_cosetLeaderSet hcop hδ1 hδn,
    Finset.card_biUnion (pairwiseDisjoint_cyclotomicCoset_cosetLeaderSet hcop)]

/-- Dimension formula for narrow-sense BCH codes in terms of coset leaders in `[1, δ - 1]`. -/
theorem finrank_narrowSenseBCHCode_eq_sub_sum (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {β : E} (hβ : IsPrimitiveRoot β n) {δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδn : δ ≤ n) :
    Module.finrank F (narrowSenseBCHCode F n β δ) =
      n - ∑ a ∈ cosetLeaderSet n (Fintype.card F) 1 (δ - 1),
        #(ZMod.cyclotomicCoset n (Fintype.card F) (a : ZMod n)) := by
  rw [narrowSenseBCHCode, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, finrank_bchCode F hβ δ 1,
    card_genCosetUnion_one_eq_sum_cosetLeaderSet hcop hδ1 hδn]

/-- `genCosetUnion n q 1 δ = genCosetUnion n q 1 δ'` iff `[δ, δ' - 1]` has no coset leader. -/
theorem genCosetUnion_one_eq_iff_no_cosetLeader {n q δ δ' : ℕ} [NeZero n] (hcop : q.Coprime n)
    (hδ1 : 1 ≤ δ) (hδδ' : δ ≤ δ') (hδ'n : δ' ≤ n) :
    genCosetUnion n q 1 δ = genCosetUnion n q 1 δ' ↔
      ∀ a ∈ Finset.Ico δ δ', ¬ IsCosetLeader n q a := by
  constructor
  · intro heq a ha hlead; rw [Finset.mem_Ico] at ha
    have ha_mem : (a : ZMod n) ∈ genCosetUnion n q 1 δ := heq ▸ mem_genCosetUnion.mpr
      ⟨a, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ZMod.self_mem_cyclotomicCoset n q _⟩
    rcases mem_genCosetUnion.mp ha_mem with ⟨x, hx, hax⟩; rw [Finset.mem_Ico] at hx
    have hle := (isCosetLeader_iff_forall_mem.mp hlead).2 (x : ZMod n)
      ((ZMod.mem_cyclotomicCoset_comm hcop).mp hax)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : x < n)] at hle; omega
  · intro hno; refine le_antisymm (genCosetUnion_mono hδδ') fun z hz ↦ ?_
    rcases mem_genCosetUnion.mp hz with ⟨a, ha, hza⟩; rw [Finset.mem_Ico] at ha
    have hc_le := cosetLeader_le_self (q := q) (by omega : a < n)
    have hc_lt : cosetLeader n q a < δ := by_contra fun hge ↦ hno _
      (Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hge, by omega⟩) (isCosetLeader_cosetLeader n q a)
    exact mem_genCosetUnion.mpr ⟨cosetLeader n q a,
      Finset.mem_Ico.mpr ⟨cosetLeader_pos_of_pos hcop ha.1 (by omega), by omega⟩,
      by rwa [cyclotomicCoset_cosetLeader hcop a]⟩

/-- Narrow-sense Bose distance equals the smallest coset leader `d' ≥ δ`. -/
theorem bchBoseDistance_narrowSense_eq (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {β : E} (hβ : IsPrimitiveRoot β n) {δ d' : ℕ}
    (hδ2 : 2 ≤ δ) (hδd' : δ ≤ d') (hlead : IsCosetLeader n (Fintype.card F) d')
    (hno : ∀ a ∈ Finset.Ico δ d', ¬ IsCosetLeader n (Fintype.card F) a) :
    bchBoseDistance F n β δ 1 = d' := by
  have hd'n : d' < n := hlead.lt
  have heqU := (genCosetUnion_one_eq_iff_no_cosetLeader hcop (by omega) hδd' hd'n.le).mpr hno
  refine le_antisymm ?_ (le_bchBoseDistance_of_eq (by omega) hd'n.le
    ((bchCode_eq_iff_genCosetUnion_eq F hβ).mpr heqU))
  by_contra hlt
  have hcode : bchCode F n β δ 1 = bchCode F n β (bchBoseDistance F n β δ 1) 1 :=
    bchCode_bchBoseDistance F hδ2 (le_trans hδd' hd'n.le)
  rw [bchCode_eq_iff_genCosetUnion_eq F hβ] at hcode
  have hsub : genCosetUnion n (Fintype.card F) 1 (d' + 1) ⊆ genCosetUnion n (Fintype.card F) 1 d' :=
    (genCosetUnion_mono (Nat.lt_of_not_ge hlt)).trans (hcode.symm.trans heqU).subset
  exact (genCosetUnion_one_eq_iff_no_cosetLeader hcop (by omega) (Nat.le_succ d') hd'n).mp
    (le_antisymm (genCosetUnion_mono (Nat.le_succ d')) hsub) d'
    (Finset.left_mem_Ico.mpr (Nat.lt_succ_self d')) hlead

/-- When `δ ≥ 2` is a coset leader modulo `n`, the narrow-sense Bose distance is `δ`. -/
theorem bchBoseDistance_narrowSense_eq_of_isCosetLeader (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    (hcop : (Fintype.card F).Coprime n) {β : E} (hβ : IsPrimitiveRoot β n) {δ : ℕ}
    (hδ2 : 2 ≤ δ) (hlead : IsCosetLeader n (Fintype.card F) δ) :
    bchBoseDistance F n β δ 1 = δ :=
  bchBoseDistance_narrowSense_eq F hcop hβ hδ2 le_rfl hlead (by simp)

end CosetLeaders

/-! ### Scaling reduction (`cos2`, `cor1`), `NCount`, multiplicative order, and field existence -/

section ScalingAndOrder

private lemma mulScale_natCast (d m a : ℕ) :
    ZMod.mulScale d m (a : ZMod m) = ((d * a : ℕ) : ZMod (d * m)) := by
  rw [ZMod.mulScale_def, ZMod.val_natCast,
    show d * a = d * (a % m) + (d * m) * (a / m) by have := Nat.mod_add_div a m; nlinarith,
    Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _), add_zero]

/-- `cosetLeader (lam * n) q (lam * a) = lam * cosetLeader n q a`. -/
theorem cosetLeader_mul (n lam q a : ℕ) [NeZero n] [NeZero lam] :
    cosetLeader (lam * n) q (lam * a) = lam * cosetLeader n q a := by
  have hcos : ZMod.cyclotomicCoset (lam * n) q ((lam * a : ℕ) : ZMod (lam * n)) =
      (ZMod.cyclotomicCoset n q (a : ZMod n)).image (ZMod.mulScale lam n) := by
    rw [← mulScale_natCast lam n a, ZMod.cyclotomicCoset_mulScale]
  refine le_antisymm ?_ ?_
  · have hle := cosetLeader_le_val (hcos ▸ Finset.mem_image_of_mem _ (cosetLeader_cast_mem n q a))
    rwa [ZMod.val_mulScale, ZMod.val_natCast, Nat.mod_eq_of_lt (cosetLeader_lt n q a)] at hle
  · rcases Finset.mem_image.mp (hcos ▸ cosetLeader_cast_mem (lam * n) q (lam * a)) with ⟨x, hx, h⟩
    have hval := congrArg ZMod.val h
    rw [ZMod.val_mulScale, ZMod.val_natCast,
      Nat.mod_eq_of_lt (cosetLeader_lt (lam * n) q (lam * a))] at hval
    exact hval ▸ Nat.mul_le_mul_left lam (cosetLeader_le_val hx)

/-- `lam * a` is a coset leader modulo `lam * n` iff `a` is a coset leader modulo `n`. -/
theorem isCosetLeader_mul_iff {n lam q a : ℕ} [NeZero n] [NeZero lam] :
    IsCosetLeader (lam * n) q (lam * a) ↔ IsCosetLeader n q a := by
  have hlam := NeZero.pos lam; rw [isCosetLeader_iff, isCosetLeader_iff, cosetLeader_mul]
  exact and_congr (Nat.mul_lt_mul_left hlam) (Nat.mul_right_inj hlam.ne')

/-- Scaling invariance of cyclotomic coset cardinality: `|C_{lam * n}(lam * a)| = |C_n(a)|`. -/
theorem card_cyclotomicCoset_mul (n lam q a : ℕ) [NeZero n] [NeZero lam] :
    #(ZMod.cyclotomicCoset (lam * n) q ((lam * a : ℕ) : ZMod (lam * n))) =
      #(ZMod.cyclotomicCoset n q (a : ZMod n)) := by
  rw [← mulScale_natCast lam n a, ZMod.card_cyclotomicCoset_mulScale]

private lemma card_Icc_filter_mul {lam b c : ℕ} (hlam : 0 < lam) {P Q : ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x, P x ↔ Q (lam * x)) :
    #((Finset.Icc b c).filter P) =
      #((Finset.Icc (lam * b) (lam * c)).filter (fun a ↦ Q a ∧ lam ∣ a)) := by
  refine Finset.card_bij (fun x _ ↦ lam * x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hlam h) fun a ha ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨Nat.mul_le_mul_left lam hx.1.1, Nat.mul_le_mul_left lam hx.1.2⟩,
      (hPQ x).mp hx.2, dvd_mul_right lam x⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc] at ha; rcases ha.2.2 with ⟨x, rfl⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_of_mul_le_mul_left ha.1.1 hlam,
      Nat.le_of_mul_le_mul_left ha.1.2 hlam⟩, (hPQ x).mpr ha.2.1⟩, rfl⟩

/-- Bijection between `L^n(b, c)` and multiples of `lam` in `L^{lam * n}(lam * b, lam * c)`. -/
theorem card_cosetLeaderSet_eq_filter_dvd (n lam q b c : ℕ) [NeZero n] [NeZero lam] :
    #(cosetLeaderSet n q b c) =
      #((cosetLeaderSet (lam * n) q (lam * b) (lam * c)).filter (fun a ↦ lam ∣ a)) := by
  classical
  simpa [cosetLeaderSet, Finset.filter_filter] using
    card_Icc_filter_mul (b := b) (c := c) (NeZero.pos lam) fun _ ↦ isCosetLeader_mul_iff.symm

/-- Cardinality match between `L^n_l(b, c)` and `L^{lam * n}_l(lam * b, lam * c) ∩ D_lam`. -/
theorem card_cosetLeaderCardSet_eq_filter_dvd (n lam q l b c : ℕ) [NeZero n] [NeZero lam] :
    #(cosetLeaderCardSet n q l b c) =
      #((cosetLeaderCardSet (lam * n) q l (lam * b) (lam * c)).filter (fun a ↦ lam ∣ a)) := by
  classical
  simpa [cosetLeaderCardSet, cosetLeaderSet, Finset.filter_filter, and_assoc] using
    card_Icc_filter_mul (b := b) (c := c) (NeZero.pos lam)
      (P := fun a ↦ IsCosetLeader n q a ∧ #(ZMod.cyclotomicCoset n q (a : ZMod n)) = l)
      (Q := fun a ↦ IsCosetLeader (lam * n) q a ∧
        #(ZMod.cyclotomicCoset (lam * n) q (a : ZMod (lam * n))) = l)
      fun x ↦ and_congr isCosetLeader_mul_iff.symm (by rw [card_cyclotomicCoset_mul])

/-- Count of integers in `[1, a - 1]` not divisible by `q`: `(a - 1) - (a - 1) / q`. -/
def NCount (q a : ℕ) : ℕ := (a - 1) - (a - 1) / q

private lemma card_dvd_Icc (m q : ℕ) :
    #((Finset.Icc 1 m).filter (fun x ↦ q ∣ x)) = m / q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [Finset.filter_eq_empty_iff.mpr fun x hx h ↦ by
      rw [Finset.mem_Icc] at hx; rw [zero_dvd_iff.mp h] at hx; omega,
      Finset.card_empty, Nat.div_zero]
  · rw [← show #(Finset.Icc 1 (m / q)) = m / q by rw [Nat.card_Icc, Nat.add_sub_cancel]]
    refine (Finset.card_bij (fun k _ ↦ q * k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hq h) fun a ha ↦ ?_).symm
    · rw [Finset.mem_Icc] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq hk.1,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp hk.2⟩, ⟨k, rfl⟩⟩
    · rcases Finset.mem_filter.mp ha with ⟨ha1, k, rfl⟩; rw [Finset.mem_Icc] at ha1
      exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (by omega : 0 < q * k),
        (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact ha1.2)⟩, rfl⟩

/-- The number of integers in `[1, a - 1]` not divisible by `q` equals `NCount q a`. -/
theorem card_not_dvd_Icc (q a : ℕ) :
    #((Finset.Icc 1 (a - 1)).filter (fun x ↦ ¬ q ∣ x)) = NCount q a := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (a - 1)) (fun x ↦ q ∣ x)
  rw [card_dvd_Icc, Nat.card_Icc, Nat.add_sub_cancel, add_comm] at hpart
  exact Nat.eq_sub_of_add_eq hpart

/-- Multiples of `lam` in `[1, lam * (δ - 1)]` not divisible by `q` have count `NCount q δ`. -/
theorem card_not_dvd_and_mul_dvd {q lam δ : ℕ} (hlam : 0 < lam) (hcop : lam.Coprime q) :
    #((Finset.Icc 1 (lam * (δ - 1))).filter (fun a ↦ ¬ q ∣ a ∧ lam ∣ a)) = NCount q δ := by
  rw [← card_not_dvd_Icc q δ]
  refine (Finset.card_bij (fun x _ ↦ lam * x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hlam h) fun a ha ↦ ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨Nat.mul_pos hlam hx.1.1, Nat.mul_le_mul_left lam hx.1.2⟩,
      fun h ↦ hx.2 (hcop.symm.dvd_of_dvd_mul_left h), dvd_mul_right lam x⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc] at ha; rcases ha.2.2 with ⟨x, rfl⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left
      (by omega : 0 < lam * x), Nat.le_of_mul_le_mul_left ha.1.2 hlam⟩,
      fun h ↦ ha.2.1 (dvd_mul_of_dvd_right h lam)⟩, rfl⟩

/-- Variant of `card_not_dvd_and_mul_dvd` assuming `lam ∣ q - 1` and `1 ≤ q`. -/
theorem card_not_dvd_and_mul_dvd_of_dvd_sub_one {q lam δ : ℕ} (hlam : 0 < lam)
    (hdvd : lam ∣ q - 1) (hq : 1 ≤ q) :
    #((Finset.Icc 1 (lam * (δ - 1))).filter (fun a ↦ ¬ q ∣ a ∧ lam ∣ a)) = NCount q δ :=
  card_not_dvd_and_mul_dvd hlam <| Nat.coprime_of_dvd fun _ hp hpl hpq ↦ hp.not_dvd_one <|
    (Nat.dvd_add_right (hpl.trans hdvd)).mp (by rwa [Nat.sub_add_cancel hq])

/-- For `m ≥ 1`, `2 ≤ q`, `0 < lam`, `lam ∣ q - 1`, and `n = (q ^ m - 1) / lam`, we have `0 < n`
and `lam * n = q ^ m - 1`. -/
theorem pos_and_mul_eq_pow_sub_one {m lam q n : ℕ} (hm : 1 ≤ m) (hlam : 0 < lam)
    (hdvd : lam ∣ q - 1) (hq : 2 ≤ q) (hn : n = (q ^ m - 1) / lam) :
    0 < n ∧ lam * n = q ^ m - 1 := by
  have hpow : 2 ≤ q ^ m := hq.trans (Nat.le_self_pow (by omega) q)
  have hdvd_pow : lam ∣ q ^ m - 1 := hdvd.trans (Nat.sub_one_dvd_pow_sub_one q m)
  exact ⟨hn ▸ Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_pow) hlam,
    by rw [hn, Nat.mul_div_cancel' hdvd_pow]⟩

/-- For `m ≥ 1`, `2 ≤ q`, `0 < lam`, `lam ∣ q - 1`, and `n = (q ^ m - 1) / lam`, `n.Coprime q`
and `orderOf (q : ZMod n) = m`. -/
theorem orderOf_of_eq_pow_sub_one_div {m lam q n : ℕ} (hm : 1 ≤ m) (hlam : 0 < lam)
    (hdvd : lam ∣ q - 1) (hq : 2 ≤ q) (hn : n = (q ^ m - 1) / lam) :
    Nat.Coprime n q ∧ orderOf (q : ZMod n) = m := by
  obtain ⟨hn_pos, hmul⟩ := pos_and_mul_eq_pow_sub_one hm hlam hdvd hq hn
  have hpow_ge : 2 ≤ q ^ m := hq.trans (Nat.le_self_pow (by omega) q)
  refine ⟨Nat.coprime_of_dvd fun _ hp hpn hpq ↦ hp.not_dvd_one <|
      (Nat.dvd_add_right (hmul ▸ dvd_mul_of_dvd_right hpn lam)).mp
        (by rw [Nat.sub_add_cancel (by omega)]; exact dvd_pow hpq (by omega)),
    (orderOf_eq_iff (by omega : 0 < m)).mpr ⟨?_, fun d hdm hd_pos ↦ ?_⟩⟩
  · rw [← Nat.cast_pow, show q ^ m = lam * n + 1 by omega, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, zero_add, Nat.cast_one]
  · have hd_pow : 2 ≤ q ^ d := hq.trans (Nat.le_self_pow (by omega) q)
    have hqd_le : q ^ (d + 1) ≤ q ^ m := Nat.pow_le_pow_right (by omega) hdm
    have hlt_mul : lam * (q ^ d - 1) < lam * n := calc
      lam * (q ^ d - 1) ≤ (q - 1) * (q ^ d - 1) :=
        Nat.mul_le_mul_right _ (Nat.le_of_dvd (by omega) hdvd)
      _ < (q - 1) * q ^ d := (Nat.mul_lt_mul_left (by omega : 0 < q - 1)).mpr (by omega)
      _ = q ^ (d + 1) - q ^ d := by rw [Nat.sub_mul, one_mul, pow_succ']
      _ < q ^ m - 1 := by omega
      _ = lam * n := hmul.symm
    intro hpow1
    have hsub : ((q ^ d - 1 : ℕ) : ZMod n) + 1 = (q : ZMod n) ^ d := by
      rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_pow]
    have hdvd0 : n ∣ q ^ d - 1 := (ZMod.natCast_eq_zero_iff _ _).mp
      (add_right_cancel (hsub.trans (by rw [hpow1, zero_add])))
    exact absurd (Nat.le_of_dvd (by omega) hdvd0) (Nat.lt_of_mul_lt_mul_left hlt_mul).not_ge

universe u

/-- Degree-`m` extension `E` of `F` with primitive element `α` and `β = α ^ lam` of order `n`. -/
theorem exists_primitiveElement_and_primitiveRoot {m lam : ℕ} (F : Type u) [Field F] [Fintype F]
    (hm : 1 ≤ m) (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra F E) (α β : E),
      IsPrimitiveRoot α (Fintype.card F ^ m - 1) ∧ β = α ^ lam ∧
      IsPrimitiveRoot β ((Fintype.card F ^ m - 1) / lam) ∧
      Fintype.card E = Fintype.card F ^ m := by
  classical
  let q := Fintype.card F; let f : F[X] := X ^ q ^ m - X
  let E : Type u := f.SplittingField; let fE : Fintype E := Fintype.ofFinite E
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqm : 2 ≤ q ^ m := hq.trans (Nat.le_self_pow (by omega) q)
  obtain ⟨p, _, r, hp_prime, hq_eq⟩ := FiniteField.card' F; change q = p ^ (r : ℕ) at hq_eq
  have hsep : f.Separable := galois_poly_separable p (q ^ m) <|
    by rw [hq_eq, ← pow_mul]; exact dvd_pow_self p (mul_ne_zero r.prop.ne' (by omega))
  let S : Subalgebra F E :=
    { carrier := {x : E | x ^ q ^ m = x}
      mul_mem' := fun hx hy ↦ by rw [Set.mem_ofPred_eq] at hx hy ⊢; rw [mul_pow, hx, hy]
      one_mem' := by simp
      add_mem' := fun hx hy ↦ by
        rw [Set.mem_ofPred_eq] at hx hy ⊢
        have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
        have : ExpChar E p := .prime hp_prime
        rw [hq_eq, ← pow_mul, add_pow_expChar_pow, pow_mul, ← hq_eq, hx, hy]
      zero_mem' := by simp [zero_pow (pow_ne_zero m (by omega : q ≠ 0))]
      algebraMap_mem' := fun c ↦ by rw [Set.mem_ofPred_eq, ← map_pow, FiniteField.pow_card_pow] }
  have htop : ⊤ ≤ S := (Polynomial.SplittingField.adjoin_rootSet f).symm ▸
    Algebra.adjoin_le fun x hx ↦ by
      have ha := (Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_X_ne_zero hqm)).mp hx
      rwa [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at ha
  have huniv : f.rootSet E = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
    (Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_X_ne_zero hqm)).mpr <| by
      rw [map_sub, map_pow, Polynomial.aeval_X,
        show x ^ q ^ m = x from htop (Algebra.mem_top : x ∈ (⊤ : Subalgebra F E)), sub_self]
  have hcardE : @Fintype.card E fE = q ^ m := by
    rw [← Polynomial.natDegree_X_pow_sub_X (R := F) hqm,
      ← Polynomial.card_rootSet_eq_natDegree hsep (Polynomial.SplittingField.splits f)]
    exact @Fintype.card_congr E (f.rootSet E) fE _
      ((Equiv.Set.univ E).symm.trans (Set.equivOfEq huniv.symm))
  obtain ⟨α, hα⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := E)
    (d := q ^ m - 1) (by rw [Nat.card_eq_fintype_card, hcardE])
  exact ⟨E, inferInstance, fE, inferInstance, α, α ^ lam, hα, rfl,
    hα.pow_of_dvd hlam.ne' (hdvd.trans (Nat.sub_one_dvd_pow_sub_one q m)), hcardE⟩

end ScalingAndOrder

end Papers.arxiv_2510_02020
