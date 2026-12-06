module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hormazábal, Carlos
   Martínez-Ranero, "The Diophantine problem for addition and divisibility for rings of
   $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$", arXiv:2510.15758 (v1),
   https://arxiv.org/abs/2510.15758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.ShlapentokhSInteger
public import Papers.arxiv_2510_15758.Distinctness
public import Papers.arxiv_2510_15758.SquareCondition

import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Definability of Squaring and Multiplication, Undecidability, and Errata Witnesses

For an imaginary quadratic extension `K` of `ℚ` and a finite nonempty set `S` of height-one prime
ideals of `𝓞 K`, this module assembles the `Language.addDvd` positive-existential definability
proofs for distinctness, unit multiplication, infinite-order units, squaring, and multiplication,
derives the undecidability of the positive-existential, complete, and linear equation–divisibility
problems over `S.integer K` (using Shlapentokh's `S`-integer definability theorem), verifies all
hypotheses jointly on `ℚ(i)` at `S = {(1 + i)}`, and gives formal counterexamples on `ℚ(i)` for the
Section 5 literal-formula discrepancies.

## Main declarations

* `Papers.arxiv_2510_15758.posExistDefinable₁_ne_zero` and
  `Papers.arxiv_2510_15758.posExistDefinable₂_ne`: positive-existential `Language.addDvd`
  definability of `y ≠ 0` and `y₁ ≠ y₂` in `S.integer K`.
* `Papers.arxiv_2510_15758.posExistDefinable₃_unitMul`: positive-existential `Language.addDvd`
  definability of multiplication restricted to `(S.integer K)ˣ`.
* `Papers.arxiv_2510_15758.posExistDefinable₁_infiniteOrder_unit`: positive-existential
  `Language.addDvd` definability of infinite-order `S`-units.
* `Papers.arxiv_2510_15758.posExistDefinable₂_sq`: parameter-free positive-existential
  `Language.addDvd` definability of squaring `{(x, y) | y = x ^ 2}` in `S.integer K` (proved
  under standard Lean axioms).
* `Papers.arxiv_2510_15758.posExistDefinable₃_mul`: parameter-free positive-existential
  `Language.addDvd` definability of full multiplication `{(x, y, z) | z = x * y}` in
  `S.integer K` (proved under standard Lean axioms).
* `Papers.arxiv_2510_15758.not_computablePred_posExistTheory_addDvd`,
  `Papers.arxiv_2510_15758.isUndecidable_completeTheory_addDvd`,
  `Papers.arxiv_2510_15758.not_computablePred_linearDivTheory`, and
  `Papers.arxiv_2510_15758.not_computablePred_isSolvable_linearDivSystem`: undecidability of the
  positive-existential theory, complete theory, and linear equation–divisibility decision problem
  of `(S.integer K, Language.addDvd)` (via
  `NumberField.shlapentokh_posExistDefinable_int_sInteger`).
* `Papers.arxiv_2510_15758.gaussianDyadic_posExistDefinable₂_sq`,
  `Papers.arxiv_2510_15758.gaussianDyadic_isSolvable_linearDivSystem_undecidable`: concrete joint
  hypothesis verification on `ℚ(i)` at `S = {(1 + i)}`.
* `Papers.arxiv_2510_15758.not_phiZeroCond_gaussianI` and
  `Papers.arxiv_2510_15758.not_isKeyLemmaRepr_zero`: formal witnesses exhibiting the
  `(i, -1)` root-of-unity obstruction on `ℚ(i)` at `S = {(1 + i)}` and the `y = 0` Key Lemma
  failure in the unshifted Section 5 formula.

## Source correspondence

* Section 2, Lemma 2.5 (`main.tex` lines 179–194): `posExistDefinable₁_ne_zero`,
  `posExistDefinable₂_ne`.
* Section 3, Proposition 3.2 (`main.tex` lines 219–243):
  `posExistDefinable₃_unitMul`.
* Section 4, Remark 4.2 (`main.tex` lines 259–261): `posExistDefinable₁_infiniteOrder_unit`.
* Section 5, Theorem 5.1 (`main.tex` lines 337–520): `posExistDefinable₂_sq`.
* Section 1, Theorem 1.1 (`main.tex` lines 102–104), Equation (1)
  (`main.tex` lines 83–88), and Section 5, Corollary 5.2 (`main.tex` lines
  523–527): `posExistDefinable₃_mul`, `not_computablePred_posExistTheory_addDvd`,
  `isUndecidable_completeTheory_addDvd`, `not_computablePred_linearDivTheory`,
  `not_computablePred_isSolvable_linearDivSystem`.

## Formalization notes

In `arXiv:2510.15758v1`:
1. In Section 5 (`main.tex` lines 346–374), Equations (3)–(4) omit parentheses around the third
   disjunct, use `ε_2` in the parameter list of `ψ_4` while writing `ε_1 = ε^17` and `ε_1^2` in
   `ψ_5`, and reference multi-index set `I` (`{0..4}^k`) instead of `J` (`{0..6}^k`) on lines 375
   and 379. Even after repairing syntax, parenthesization, and `I → J`, the base formula
   `PhiZeroCond` fails on `K = ℚ(i)` at `S = {(1 + i)}` for the square `(x, y) = (i, -1)`
   (`not_phiZeroCond_gaussianI`), because at `α = 0` the divisibility `p^{2α} y + 1 ∣ ε - 1`
   reduces to `0 ∣ ε - 1`, forcing `ε = 1` of finite order. Disjoining with the affine shift
   `PhiZeroCond hS_fin q (x + 1) (y + 2 * x + 1)` (`PhiSqCond`) yields a universally valid
   parameter-free positive-existential definition for every imaginary quadratic field.
2. On `main.tex` line 379, the soundness proof assumes `x ≠ 0` and `x ≠ ±p^{-α}` without excluding
   `y = 0`, whereas Claim A (`main.tex` lines 385–393) assumes `x, y ∈ 𝒪^*_{K,S}` and
   `main.tex` line 396 applies Lemma 4.3 to `Y = p^{2α} y`
   (`not_isKeyLemmaRepr_zero`: `0` admits no `IsKeyLemmaRepr` representation). Including `y ≠ 0`
   inside the third disjunct resolves Claim A and Lemma 4.3 cleanly.
-/

public section

open FirstOrder FirstOrder.AddDvd FirstOrder.Language IsDedekindDomain NumberField
open scoped NumberField

namespace Papers.arxiv_2510_15758

section DefinabilityBlocks

variable {K : Type*} [Field K] [NumberField K]

/-- **Section 2, Lemma 2.5 (`y ≠ 0`)**: for any number field `K` and finite set `S` of height-one
primes of `𝓞 K`, `{y : S.integer K | y ≠ 0}` is parameter-free positive-existentially definable in
`Language.addDvd`. -/
theorem posExistDefinable₁_ne_zero {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) :
    (∅ : Set (S.integer K)).PosExistDefinable₁ Language.addDvd {y : S.integer K | y ≠ 0} := by
  obtain ⟨p, b, hp, hb0, hbp, hnotUnit⟩ := exists_prime_and_offset_not_isUnit_sInteger hS_fin
  let hs₁ : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 1 ⊕ Fin 3 → S.integer K |
        (∑ i : Fin 1 ⊕ Fin 3,
            Sum.elim ![(1 : ℤ)] ![0, 0, 0] i • u i + ((0 : ℤ) : S.integer K)) ∣
          (∑ i : Fin 1 ⊕ Fin 3,
            Sum.elim ![0] ![(1 : ℤ), 0, 0] i • u i + ((0 : ℤ) : S.integer K))} :=
    empty_posExistDefinable_intAffineDvd
      (Sum.elim ![1] ![0, 0, 0]) (Sum.elim ![0] ![1, 0, 0]) 0 0
  let hs₂ : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 1 ⊕ Fin 3 → S.integer K |
        (∑ i : Fin 1 ⊕ Fin 3,
            Sum.elim ![(0 : ℤ)] ![0, 0, (p : ℤ)] i • u i + ((b : ℤ) : S.integer K)) ∣
          (∑ i : Fin 1 ⊕ Fin 3,
            Sum.elim ![(0 : ℤ)] ![0, (1 : ℤ), 0] i • u i + ((0 : ℤ) : S.integer K))} :=
    empty_posExistDefinable_intAffineDvd
      (Sum.elim ![0] ![0, 0, (p : ℤ)]) (Sum.elim ![0] ![0, 1, 0]) (b : ℤ) 0
  let hs₃ : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 1 ⊕ Fin 3 → S.integer K |
        ∑ i : Fin 1 ⊕ Fin 3,
            Sum.elim ![(0 : ℤ)] ![(1 : ℤ), 1, 0] i • u i + ((-1 : ℤ) : S.integer K) = 0} :=
    empty_posExistDefinable_intAffineEq (Sum.elim ![0] ![1, 1, 0]) (-1)
  refine ((hs₁.inter hs₂ |>.inter hs₃).exists_of_finite).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fintype.sum_sum_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_three, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul,
    add_zero, zero_add, Int.cast_zero, Int.cast_natCast, Int.cast_neg, Int.cast_one,
    ne_zero_iff_exists_dvd_add_eq_one hp hb0 hbp hnotUnit]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, h3⟩
    refine ⟨w 0, w 1, w 2, h1, ?_, ?_⟩
    · simpa [zsmul_eq_mul] using h2
    · exact sub_eq_zero.mp (by linear_combination h3)
  · rintro ⟨A, B, t, h1, h2, h3⟩
    refine ⟨![A, B, t], ⟨h1, ?_⟩, ?_⟩
    · simpa [zsmul_eq_mul] using h2
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination h3

/-- **Section 2, Lemma 2.5 (`y₁ ≠ y₂`)**: distinctness `{p : S.integer K × S.integer K | p.1 ≠ p.2}`
is parameter-free positive-existentially definable in `Language.addDvd`. -/
theorem posExistDefinable₂_ne {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) :
    (∅ : Set (S.integer K)).PosExistDefinable₂ Language.addDvd
      {p : S.integer K × S.integer K | p.1 ≠ p.2} := by
  let hdiff : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 1 → S.integer K |
        ∑ i : Fin 2 ⊕ Fin 1, Sum.elim ![1, -1] ![-1] i • u i + ((0 : ℤ) : S.integer K) = 0} :=
    empty_posExistDefinable_intAffineEq _ 0
  let hne : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 1 → S.integer K | u (.inr 0) ≠ 0} :=
    ((posExistDefinable₁_ne_zero hS_fin).preimage_comp (![.inr 0] : Fin 1 → Fin 2 ⊕ Fin 1)).congr
      (by ext u; rfl)
  refine ((hdiff.inter hne).exists_of_finite).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fintype.sum_sum_type, Fin.sum_univ_two,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul, Int.cast_zero, add_zero]
  constructor
  · rintro ⟨w, hsub, hw⟩
    intro heq
    apply hw
    linear_combination -hsub + heq
  · intro hne_v
    refine ⟨![v 0 - v 1], ?_, sub_ne_zero.mpr hne_v⟩
    simp only [Matrix.cons_val_zero]
    abel

/-- **Section 3, Proposition 3.2**: for an imaginary quadratic field `K` and finite `S`, the
unit-multiplication relation `{t : S.integer K × S.integer K × S.integer K | IsUnit t.1 ∧
IsUnit t.2.1 ∧ t.2.2 = t.1 * t.2.1}` is parameter-free positive-existentially definable in
`Language.addDvd`. -/
theorem posExistDefinable₃_unitMul [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) :
    (∅ : Set (S.integer K)).PosExistDefinable₃ Language.addDvd
      {t : S.integer K × S.integer K × S.integer K |
        IsUnit t.1 ∧ IsUnit t.2.1 ∧ t.2.2 = t.1 * t.2.1} := by
  obtain ⟨q_vec, hq_inj, hq_prime, hq_ord⟩ :=
    exists_primes_avoiding_S hS_fin (Nat.card (𝓞 K)ˣ + 1)
  let hx1 : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {v : Fin 3 → S.integer K | v 0 ∣ 1} :=
    ((empty_posExistDefinable_intAffineDvd (R := S.integer K) ![1, 0, 0] ![0, 0, 0] 0 1).congr
      (by ext v; simp [Fin.sum_univ_three]))
  let hy1 : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {v : Fin 3 → S.integer K | v 1 ∣ 1} :=
    ((empty_posExistDefinable_intAffineDvd (R := S.integer K) ![0, 1, 0] ![0, 0, 0] 0 1).congr
      (by ext v; simp [Fin.sum_univ_three]))
  let hz1 : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {v : Fin 3 → S.integer K | v 2 ∣ 1} :=
    ((empty_posExistDefinable_intAffineDvd (R := S.integer K) ![0, 0, 1] ![0, 0, 0] 0 1).congr
      (by ext v; simp [Fin.sum_univ_three]))
  let pairSet :
      ((primesBelow hS_fin → Fin 5) × Fin (Nat.card (𝓞 K)ˣ + 1)) → Set (Fin 3 → S.integer K) :=
    fun ⟨α, i⟩ ↦ {v | IsAssociatePair
      ((primeMultiPow hS_fin (fun j ↦ (α j).1) : S.integer K) * v 0 + (q_vec i : S.integer K))
      ((primeMultiPow hS_fin (fun j ↦ (α j).1) : S.integer K) * v 2 +
        (q_vec i : S.integer K) * v 1)}
  have hpair : ∀ p, (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd (pairSet p) := by
    rintro ⟨α, i⟩
    let Pα : ℤ := (primeMultiPow hS_fin (fun j ↦ (α j).1) : ℤ)
    let qi : ℤ := (q_vec i : ℤ)
    let d₁ := empty_posExistDefinable_intAffineDvd (R := S.integer K)
      ![Pα, 0, 0] ![0, qi, Pα] qi 0
    let d₂ := empty_posExistDefinable_intAffineDvd (R := S.integer K)
      ![0, qi, Pα] ![Pα, 0, 0] 0 qi
    refine (d₁.inter d₂).congr ?_
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add, Int.cast_zero,
      zsmul_eq_mul, Int.cast_natCast, Pα, qi, pairSet, isAssociatePair_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [add_comm] using h1, by simpa [add_comm] using h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [add_comm] using h1, by simpa [add_comm] using h2⟩
  let hbig := Set.posExistDefinable_biInter_finset hpair Finset.univ
  refine ((hx1.inter hy1 |>.inter hz1 |>.inter hbig).congr ?_)
  ext v
  simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
    Set.mem_ofPred_eq, pairSet, Prod.forall, and_assoc]
  exact (unitMulCond_iff hK hS_fin hq_inj hq_prime hq_ord).symm

private lemma posExistDefinable₂_unit_pow_17 [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) :
    (∅ : Set (S.integer K)).PosExistDefinable₂ Language.addDvd
      {p : S.integer K × S.integer K | IsUnit p.1 ∧ p.2 = p.1 ^ 17} := by
  let hmul := posExistDefinable₃_unitMul hK hS_fin
  let h0 : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 17 → S.integer K |
        ∑ i : Fin 2 ⊕ Fin 17,
          Sum.elim ![-1, 0] (fun j : Fin 17 ↦ if j = 0 then (1 : ℤ) else 0) i • u i +
            ((0 : ℤ) : S.integer K) = 0} :=
    empty_posExistDefinable_intAffineEq _ 0
  let h16 : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 17 → S.integer K |
        ∑ i : Fin 2 ⊕ Fin 17,
          Sum.elim ![0, -1] (fun j : Fin 17 ↦ if j = Fin.last 16 then (1 : ℤ) else 0) i • u i +
            ((0 : ℤ) : S.integer K) = 0} :=
    empty_posExistDefinable_intAffineEq _ 0
  let stepSet : Fin 16 → Set (Fin 2 ⊕ Fin 17 → S.integer K) := fun j ↦
    {u | IsUnit (u (.inr j.castSucc)) ∧ IsUnit (u (.inl 0)) ∧
      u (.inr j.succ) = u (.inr j.castSucc) * u (.inl 0)}
  have hstep : ∀ j : Fin 16,
      (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd (stepSet j) := fun j ↦
    (hmul.preimage_comp (![.inr j.castSucc, .inl 0, .inr j.succ] : Fin 3 → Fin 2 ⊕ Fin 17)).congr
      (by ext u; rfl)
  let hchain := Set.posExistDefinable_biInter_finset hstep Finset.univ
  refine ((h0.inter h16 |>.inter hchain).exists_of_finite).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
    forall_true_left, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul, zero_smul, add_zero, zero_add,
    ite_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Int.cast_zero, stepSet]
  change (∃ w : Fin 17 → S.integer K,
      (-v 0 + w 0 = 0 ∧ -v 1 + w (Fin.last 16) = 0) ∧
      ∀ j : Fin 16, IsUnit (w j.castSucc) ∧ IsUnit (v 0) ∧ w j.succ = w j.castSucc * v 0) ↔
    (IsUnit (v 0) ∧ v 1 = v 0 ^ 17)
  rw [isUnit_and_eq_pow_iff_chain (by decide : 0 < 16) (v 0) (v 1)]
  constructor
  · rintro ⟨w, ⟨hw0, hw16⟩, hsteps⟩
    exact ⟨w, (eq_of_neg_add_eq_zero hw0).symm, (eq_of_neg_add_eq_zero hw16).symm, hsteps⟩
  · rintro ⟨w, hw0, hw16, hsteps⟩
    exact ⟨w, ⟨by rw [hw0]; ring, by rw [hw16]; ring⟩, hsteps⟩

/-- **Section 4, Remark 4.2**: over an imaginary quadratic field `K` and finite `S`, the set of
`S`-units of infinite multiplicative order is parameter-free positive-existentially definable in
`Language.addDvd`. -/
theorem posExistDefinable₁_infiniteOrder_unit [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) :
    (∅ : Set (S.integer K)).PosExistDefinable₁ Language.addDvd
      {u : S.integer K | ∃ hu : IsUnit u, ¬ IsOfFinOrder hu.unit} := by
  let m : ℕ := NumberField.Units.torsionOrder K - 1
  let hmul := posExistDefinable₃_unitMul hK hS_fin
  let h0 : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 1 ⊕ (Fin (m + 1) ⊕ Fin 1) → S.integer K |
        ∑ i : Fin 1 ⊕ (Fin (m + 1) ⊕ Fin 1),
          Sum.elim ![-1] (Sum.elim (fun j : Fin (m + 1) ↦ if j = 0 then (1 : ℤ) else 0) ![0])
            i • u i + ((0 : ℤ) : S.integer K) = 0} :=
    empty_posExistDefinable_intAffineEq _ 0
  let hlast : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 1 ⊕ (Fin (m + 1) ⊕ Fin 1) → S.integer K |
        ∑ i : Fin 1 ⊕ (Fin (m + 1) ⊕ Fin 1),
          Sum.elim ![0]
            (Sum.elim (fun j : Fin (m + 1) ↦ if j = Fin.last m then (1 : ℤ) else 0) ![-1])
            i • u i + ((-1 : ℤ) : S.integer K) = 0} :=
    empty_posExistDefinable_intAffineEq _ (-1)
  let hd : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 1 ⊕ (Fin (m + 1) ⊕ Fin 1) → S.integer K | u (.inr (.inr 0)) ≠ 0} :=
    ((posExistDefinable₁_ne_zero hS_fin).preimage_comp
      (![.inr (.inr 0)] : Fin 1 → Fin 1 ⊕ (Fin (m + 1) ⊕ Fin 1))).congr (by ext u; rfl)
  let stepSet : Fin m → Set (Fin 1 ⊕ (Fin (m + 1) ⊕ Fin 1) → S.integer K) := fun j ↦
    {u | IsUnit (u (.inr (.inl j.castSucc))) ∧ IsUnit (u (.inl 0)) ∧
      u (.inr (.inl j.succ)) = u (.inr (.inl j.castSucc)) * u (.inl 0)}
  have hstep : ∀ j : Fin m,
      (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd (stepSet j) := fun j ↦
    (hmul.preimage_comp (![.inr (.inl j.castSucc), .inl 0, .inr (.inl j.succ)] :
      Fin 3 → Fin 1 ⊕ (Fin (m + 1) ⊕ Fin 1))).congr (by ext u; rfl)
  let hchain := Set.posExistDefinable_biInter_finset hstep Finset.univ
  refine ((h0.inter hlast |>.inter hd |>.inter hchain).exists_of_finite).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
    forall_true_left, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, neg_smul, one_smul,
    zero_smul, add_zero, zero_add, ite_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Int.cast_zero, Int.cast_neg, Int.cast_one, stepSet]
  change (∃ p : Fin (m + 1) ⊕ Fin 1 → S.integer K,
      (((-v 0 + p (.inl 0) = 0 ∧ p (.inl (Fin.last m)) + -p (.inr 0) + -1 = 0) ∧
        p (.inr 0) ≠ 0) ∧
      ∀ j : Fin m, IsUnit (p (.inl j.castSucc)) ∧ IsUnit (v 0) ∧
        p (.inl j.succ) = p (.inl j.castSucc) * v 0)) ↔
    (∃ hu : IsUnit (v 0), ¬ IsOfFinOrder hu.unit)
  rw [exists_isUnit_not_isOfFinOrder_iff_chain (v 0)]
  change _ ↔ ∃ (w : Fin (m + 1) → S.integer K) (d : S.integer K),
    w 0 = v 0 ∧ w (Fin.last m) = d + 1 ∧ d ≠ 0 ∧
    ∀ j : Fin m, IsUnit (w j.castSucc) ∧ IsUnit (v 0) ∧ w j.succ = w j.castSucc * v 0
  constructor
  · rintro ⟨p, ⟨⟨hw0, hwlast⟩, hdne⟩, hsteps⟩
    refine ⟨fun i ↦ p (.inl i), p (.inr 0), (eq_of_neg_add_eq_zero hw0).symm, ?_, hdne, hsteps⟩
    linear_combination hwlast
  · rintro ⟨w, d, hw0, hwlast, hdne, hsteps⟩
    refine ⟨Sum.elim w ![d], ⟨⟨?_, ?_⟩, hdne⟩, hsteps⟩
    · simp [hw0]
    · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, hwlast]; ring

end DefinabilityBlocks

section SquaringAndMainTheorems

variable {K : Type*} [Field K] [NumberField K]

private lemma posExistDefinable₂_phiZeroCond [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (q : ℕ) :
    (∅ : Set (S.integer K)).PosExistDefinable₂ Language.addDvd
      {p : S.integer K × S.integer K | PhiZeroCond hS_fin q p.1 p.2} := by
  let hdisj1 : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {v : Fin 2 → S.integer K | v 0 = 0 ∧ v 1 = 0} :=
    ((empty_posExistDefinable_intAffineEq (R := S.integer K) ![1, 0] 0).inter
      (empty_posExistDefinable_intAffineEq (R := S.integer K) ![0, 1] 0)).congr (by
        ext v; simp [Fin.sum_univ_two])
  let disj2Arm : (primesBelow hS_fin → Fin 7) → Set (Fin 2 → S.integer K) := fun α ↦
    let pα : S.integer K := (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K)
    {v | (pα * v 0 = 1 ∨ pα * v 0 = -1) ∧ pα ^ 2 * v 1 = 1}
  have hdisj2Arm : ∀ α, (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd (disj2Arm α) := by
    intro α
    let pα : ℤ := (primeMultiPow hS_fin (fun i ↦ (α i).1) : ℤ)
    let e1 := empty_posExistDefinable_intAffineEq (R := S.integer K) ![pα, 0] (-1)
    let e2 := empty_posExistDefinable_intAffineEq (R := S.integer K) ![pα, 0] 1
    let e3 := empty_posExistDefinable_intAffineEq (R := S.integer K) ![0, pα ^ 2] (-1)
    refine (((e1.union e2).inter e3).congr ?_)
    ext v
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zsmul_eq_mul, Int.cast_zero, zero_mul, add_zero,
      zero_add, Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_natCast, pα, disj2Arm]
    constructor
    · rintro ⟨h12, h3⟩
      refine ⟨?_, sub_eq_zero.mp (by linear_combination h3)⟩
      rcases h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp (by linear_combination h1))
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    · rintro ⟨h12, h3⟩
      refine ⟨?_, by linear_combination h3⟩
      rcases h12 with h1 | h2
      · exact Or.inl (by linear_combination h1)
      · exact Or.inr (by linear_combination h2)
  let hdisj2 := Set.posExistDefinable_biUnion_finset hdisj2Arm Finset.univ
  let hxne : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 3 → S.integer K | u (.inl 0) ≠ 0} :=
    ((posExistDefinable₁_ne_zero hS_fin).preimage_comp (![.inl 0] : Fin 1 → Fin 2 ⊕ Fin 3)).congr
      (by ext u; rfl)
  let hyne : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 3 → S.integer K | u (.inl 1) ≠ 0} :=
    ((posExistDefinable₁_ne_zero hS_fin).preimage_comp (![.inl 1] : Fin 1 → Fin 2 ⊕ Fin 3)).congr
      (by ext u; rfl)
  let hinf : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 3 → S.integer K |
        ∃ hu : IsUnit (u (.inr 0)), ¬ IsOfFinOrder hu.unit} :=
    ((posExistDefinable₁_infiniteOrder_unit hK hS_fin).preimage_comp
      (![.inr 0] : Fin 1 → Fin 2 ⊕ Fin 3)).congr (by ext u; rfl)
  let hpow17 : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 3 → S.integer K | IsUnit (u (.inr 0)) ∧ u (.inr 1) = u (.inr 0) ^ 17} :=
    ((posExistDefinable₂_unit_pow_17 hK hS_fin).preimage_comp
      (![.inr 0, .inr 1] : Fin 2 → Fin 2 ⊕ Fin 3)).congr (by ext u; rfl)
  let hsq34 : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 3 → S.integer K |
        IsUnit (u (.inr 1)) ∧ IsUnit (u (.inr 1)) ∧ u (.inr 2) = u (.inr 1) * u (.inr 1)} :=
    ((posExistDefinable₃_unitMul hK hS_fin).preimage_comp
      (![.inr 1, .inr 1, .inr 2] : Fin 3 → Fin 2 ⊕ Fin 3)).congr (by ext u; rfl)
  let hqdvd : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 3 → S.integer K | (q : S.integer K) ∣ u (.inr 0) - 1} :=
    ((empty_posExistDefinable_intAffineDvd (R := S.integer K)
      (Sum.elim ![0, 0] ![0, 0, 0]) (Sum.elim ![0, 0] ![1, 0, 0]) (q : ℤ) (-1)).congr (by
        ext u
        simp [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, sub_eq_add_neg]))
  let αConj : (primesBelow hS_fin → Fin 7) → Set (Fin 2 ⊕ Fin 3 → S.integer K) := fun α ↦
    let pα : S.integer K := (primeMultiPow hS_fin (fun i ↦ (α i).1) : S.integer K)
    {u | (pα * u (.inl 0) + 1 ∣ u (.inr 0) - 1) ∧
      (pα * u (.inl 0) - 1 ∣ u (.inr 0) - 1) ∧
      (pα ^ 2 * u (.inl 1) + 1 ∣ u (.inr 0) - 1) ∧
      (pα ^ 2 * u (.inl 1) - 1 ∣ u (.inr 0) - 1) ∧
      (pα * u (.inl 0) + u (.inr 1) ∣ pα ^ 2 * u (.inl 1) - u (.inr 2)) ∧
      (pα * u (.inl 0) - u (.inr 1) ∣ pα ^ 2 * u (.inl 1) - u (.inr 2))}
  have hαConj : ∀ α, (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd (αConj α) := by
    intro α
    let pα : ℤ := (primeMultiPow hS_fin (fun i ↦ (α i).1) : ℤ)
    let c1 := empty_posExistDefinable_intAffineDvd (R := S.integer K)
      (Sum.elim ![pα, 0] ![0, 0, 0]) (Sum.elim ![0, 0] ![1, 0, 0]) 1 (-1)
    let c2 := empty_posExistDefinable_intAffineDvd (R := S.integer K)
      (Sum.elim ![pα, 0] ![0, 0, 0]) (Sum.elim ![0, 0] ![1, 0, 0]) (-1) (-1)
    let c3 := empty_posExistDefinable_intAffineDvd (R := S.integer K)
      (Sum.elim ![0, pα ^ 2] ![0, 0, 0]) (Sum.elim ![0, 0] ![1, 0, 0]) 1 (-1)
    let c4 := empty_posExistDefinable_intAffineDvd (R := S.integer K)
      (Sum.elim ![0, pα ^ 2] ![0, 0, 0]) (Sum.elim ![0, 0] ![1, 0, 0]) (-1) (-1)
    let c5 := empty_posExistDefinable_intAffineDvd (R := S.integer K)
      (Sum.elim ![pα, 0] ![0, 1, 0]) (Sum.elim ![0, pα ^ 2] ![0, 0, -1]) 0 0
    let c6 := empty_posExistDefinable_intAffineDvd (R := S.integer K)
      (Sum.elim ![pα, 0] ![0, -1, 0]) (Sum.elim ![0, pα ^ 2] ![0, 0, -1]) 0 0
    refine ((c1.inter c2 |>.inter c3 |>.inter c4 |>.inter c5 |>.inter c6).congr ?_)
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_three, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, one_mul, neg_mul, add_zero, zero_add, zero_sub, Int.cast_zero,
      Int.cast_one, Int.cast_neg, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, pα,
      ← sub_eq_add_neg, αConj, and_assoc]
  let hαAll := Set.posExistDefinable_biInter_finset hαConj Finset.univ
  let hdisj3 :=
    (hxne.inter hyne |>.inter hinf |>.inter hpow17 |>.inter hsq34 |>.inter hqdvd |>.inter
      hαAll).exists_of_finite
  refine ((hdisj1.union hdisj2 |>.union hdisj3).congr ?_)
  ext v
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop,
    true_and, Set.mem_inter_iff, Set.mem_iInter, forall_true_left, Sum.elim_inl, Sum.elim_inr,
    disj2Arm, αConj, phiZeroCond_def]
  constructor
  · rintro ((h1 | ⟨α, h2⟩) | ⟨w, ⟨⟨⟨⟨⟨⟨hx, hy⟩, hε, hinf'⟩, _, hε17⟩, _, _, hε34⟩, hqd⟩, hall⟩⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨α, h2⟩)
    · right; right
      refine ⟨hx, hy, w 0, w 1, hε, hinf', hε17, hqd, fun α ↦ ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hall α
      have hsq : w 2 = w 1 ^ 2 := by rw [hε34, sq]
      rw [hsq] at a5 a6
      exact ⟨a1, a2, a3, a4, a5, a6⟩
  · rintro (h1 | ⟨α, h2⟩ | ⟨hx, hy, ε, ε₁, hε, hinf', hε17, hqd, hall⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨α, h2⟩)
    · right
      refine ⟨![ε, ε₁, ε₁ ^ 2], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨⟨⟨⟨⟨⟨hx, hy⟩, ⟨hε, hinf'⟩⟩, ⟨hε, hε17⟩⟩,
        ⟨by rw [hε17]; exact hε.pow 17, by rw [hε17]; exact hε.pow 17, sq ε₁⟩⟩, hqd⟩,
        fun α ↦ hall α⟩

/-- **Theorem 5.1 (`main.tex` lines 337–520)**: for any imaginary quadratic field
`K` and any finite nonempty set `S` of height-one primes of `𝓞 K`, the squaring relation
`{(x, y) ∈ S.integer K × S.integer K | y = x ^ 2}` is parameter-free positive-existentially
definable in `(S.integer K, Language.addDvd)`, proved under standard Lean axioms. -/
theorem posExistDefinable₂_sq [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty) :
    (∅ : Set (S.integer K)).PosExistDefinable₂ Language.addDvd
      {p : S.integer K × S.integer K | p.2 = p.1 ^ 2} := by
  obtain ⟨q, hq_prime, hq_gt, hq_not_S⟩ :=
    exists_prime_gt_and_ord_eq_zero hS_fin (4 * (keyLemmaConst hS_fin)⁻¹ ^ 2)
  let h0 : (∅ : Set (S.integer K)).PosExistDefinable₂ Language.addDvd
      {p : S.integer K × S.integer K | PhiZeroCond hS_fin q p.1 p.2} :=
    posExistDefinable₂_phiZeroCond hK hS_fin q
  let hphi_shift : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 2 → S.integer K | PhiZeroCond hS_fin q (u (.inr 0)) (u (.inr 1))} :=
    (h0.preimage_comp (![.inr 0, .inr 1] : Fin 2 → Fin 2 ⊕ Fin 2)).congr (by ext u; rfl)
  let heq_x : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 2 → S.integer K |
        ∑ i : Fin 2 ⊕ Fin 2, Sum.elim ![-1, 0] ![1, 0] i • u i + ((-1 : ℤ) : S.integer K) = 0} :=
    empty_posExistDefinable_intAffineEq _ (-1)
  let heq_y : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {u : Fin 2 ⊕ Fin 2 → S.integer K |
        ∑ i : Fin 2 ⊕ Fin 2, Sum.elim ![-2, -1] ![0, 1] i • u i + ((-1 : ℤ) : S.integer K) = 0} :=
    empty_posExistDefinable_intAffineEq _ (-1)
  let hshift := (hphi_shift.inter heq_x |>.inter heq_y).exists_of_finite
  let h0' : (∅ : Set (S.integer K)).PosExistDefinable Language.addDvd
      {v : Fin 2 → S.integer K | PhiZeroCond hS_fin q (v 0) (v 1)} := h0
  refine ((h0'.union hshift).congr ?_)
  ext v
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff, Fintype.sum_sum_type,
    Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_smul, one_smul, zero_smul, add_zero, zero_add, Int.cast_neg, Int.cast_one]
  change (PhiZeroCond hS_fin q (v 0) (v 1) ∨
      ∃ w : Fin 2 → S.integer K,
        (PhiZeroCond hS_fin q (w 0) (w 1) ∧ -v 0 + w 0 + -1 = 0) ∧
        -((2 : ℤ) • v 0) + -v 1 + w 1 + -1 = 0) ↔ v 1 = v 0 ^ 2
  rw [← phiSqCond_iff_sq hK hS_fin hS_ne hq_prime hq_gt hq_not_S (v 0) (v 1), phiSqCond_def]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨w, ⟨hw, hwx⟩, hwy⟩
    have hw0 : w 0 = v 0 + 1 := by linear_combination hwx
    have hw1 : w 1 = v 1 + 2 * v 0 + 1 := by
      have hz2 : (2 : ℤ) • v 0 = 2 * v 0 := by rw [zsmul_eq_mul, Int.cast_ofNat]
      rw [hz2] at hwy
      linear_combination hwy
    rwa [← hw0, ← hw1]
  · intro h
    refine ⟨![v 0 + 1, v 1 + 2 * v 0 + 1], ⟨h, by simp⟩, ?_⟩
    have hz2 : (2 : ℤ) • v 0 = 2 * v 0 := by rw [zsmul_eq_mul, Int.cast_ofNat]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hz2]
    ring

/-- **Theorem 1.1, Part 1 (`main.tex` lines 102–104)**: multiplication
`{(x, y, z) ∈ S.integer K × S.integer K × S.integer K | z = x * y}` is parameter-free
positive-existentially definable in `(S.integer K, Language.addDvd)`, proved under standard Lean
axioms. -/
theorem posExistDefinable₃_mul [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty) :
    (∅ : Set (S.integer K)).PosExistDefinable₃ Language.addDvd
      {t : S.integer K × S.integer K × S.integer K | t.2.2 = t.1 * t.2.1} :=
  FirstOrder.AddDvd.empty_posExistDefinable₃_mul_of_sq_of_isAddTorsionFree
    (posExistDefinable₂_sq hK hS_fin hS_ne)

/-- **Theorem 1.1, Part 2 & Corollary 5.2 (`main.tex` lines 102–104,
523–527)**: the positive-existential `Language.addDvd`-theory of `S.integer K` is undecidable for
every imaginary quadratic field `K` and finite nonempty `S` (using
`NumberField.shlapentokh_posExistDefinable_int_sInteger`). -/
theorem not_computablePred_posExistTheory_addDvd [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty) :
    ¬ ComputablePred
        (theoryCodes Language.addDvd (Language.addDvd.posExistTheory (S.integer K))) :=
  NumberField.not_computablePred_posExistTheory_addDvd_sInteger_of_sq K
    (by rw [InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hK])
    hS_fin (posExistDefinable₂_sq hK hS_fin hS_ne)

/-- Complete `Language.addDvd`-theory undecidability companion to
`not_computablePred_posExistTheory_addDvd`. -/
theorem isUndecidable_completeTheory_addDvd [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty) :
    (Language.addDvd.completeTheory (S.integer K)).IsUndecidable :=
  NumberField.isUndecidable_completeTheory_addDvd_sInteger_of_sq K
    (by rw [InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hK])
    hS_fin (posExistDefinable₂_sq hK hS_fin hS_ne)

/-- **Introduction decision problem, Equation (1) (`main.tex` lines
83–88)**: there is no computable algorithm deciding solvability of arbitrary systems of linear
equations over `ℤ` together with divisibility conditions over `S.integer K`. -/
theorem not_computablePred_isSolvable_linearDivSystem [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty) :
    ¬ ComputablePred (LinearDivSystem.IsSolvable (S.integer K)) :=
  NumberField.not_computablePred_isSolvable_linearDivSystem_sInteger_of_sq K
    (by rw [InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hK])
    hS_fin (posExistDefinable₂_sq hK hS_fin hS_ne)

/-- Sentence-level companion to `not_computablePred_isSolvable_linearDivSystem` for the compiled
`FirstOrder.AddDvd.linearDivTheory (S.integer K)`. -/
theorem not_computablePred_linearDivTheory [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty) :
    ¬ ComputablePred
        (theoryCodes Language.addDvd (FirstOrder.AddDvd.linearDivTheory (S.integer K))) :=
  NumberField.not_computablePred_linearDivTheory_sInteger_of_sq K
    (by rw [InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hK])
    hS_fin (posExistDefinable₂_sq hK hS_fin hS_ne)

end SquaringAndMainTheorems

section GaussianBenchmarkAndErrata

private noncomputable def gaussianI_int : 𝓞 GaussianField :=
  integralSqrt (K := GaussianField)
    (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (-(1 : ℕ) : ℤ)))

/-- The imaginary unit `i` in `({gaussianDyadicPrime}).integer GaussianField`. -/
noncomputable def gaussianI :
    ({gaussianDyadicPrime} : Set (HeightOneSpectrum (𝓞 GaussianField))).integer
      GaussianField :=
  algebraMap (𝓞 GaussianField)
    (({gaussianDyadicPrime} : Set (HeightOneSpectrum (𝓞 GaussianField))).integer
      GaussianField)
    gaussianI_int

/-- `gaussianI ^ 2 = -1` in `({gaussianDyadicPrime}).integer GaussianField`. -/
theorem gaussianI_sq_eq_neg_one : gaussianI ^ 2 = -1 := by
  have hsq : gaussianI_int ^ 2 = algebraMap ℤ (𝓞 GaussianField) (-(1 : ℕ) : ℤ) :=
    integralSqrt_sq (K := GaussianField)
      (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (-(1 : ℕ) : ℤ)))
  have hmap := congrArg
    (algebraMap (𝓞 GaussianField)
      (({gaussianDyadicPrime} : Set (HeightOneSpectrum (𝓞 GaussianField))).integer
        GaussianField))
    hsq
  rw [map_pow] at hmap
  simpa [gaussianI] using hmap

/-- **Joint hypothesis benchmark on `ℚ(i)` at `S = {(1 + i)}`**: all standing hypotheses of
Theorem 5.1 hold jointly and unconditionally on `({gaussianDyadicPrime}).integer GaussianField`,
yielding parameter-free `Language.addDvd` definability of squaring under standard Lean axioms. -/
theorem gaussianDyadic_posExistDefinable₂_sq :
    let S : Set (HeightOneSpectrum (𝓞 GaussianField)) := {gaussianDyadicPrime}
    (∅ : Set (S.integer GaussianField)).PosExistDefinable₂ Language.addDvd
      {p : S.integer GaussianField × S.integer GaussianField | p.2 = p.1 ^ 2} :=
  have _ : IsTotallyComplex GaussianField := gaussianField_isTotallyComplex
  posExistDefinable₂_sq gaussianField_finrank_eq_two
    (Set.finite_singleton gaussianDyadicPrime) (Set.singleton_nonempty gaussianDyadicPrime)

/-- **Joint undecidability benchmark on `ℚ(i)` at `S = {(1 + i)}`**: solving systems of integer
linear equations and divisibility constraints over `({gaussianDyadicPrime}).integer GaussianField`
is not computable. -/
theorem gaussianDyadic_isSolvable_linearDivSystem_undecidable :
    let S : Set (HeightOneSpectrum (𝓞 GaussianField)) := {gaussianDyadicPrime}
    ¬ ComputablePred (LinearDivSystem.IsSolvable (S.integer GaussianField)) :=
  have _ : IsTotallyComplex GaussianField := gaussianField_isTotallyComplex
  not_computablePred_isSolvable_linearDivSystem gaussianField_finrank_eq_two
    (Set.finite_singleton gaussianDyadicPrime) (Set.singleton_nonempty gaussianDyadicPrime)

/-- **Counterexample to the unshifted Section 5 formula on `ℚ(i)` at `S = {(1 + i)}`**: the
genuine square pair `(x, y) = (i, -1)` satisfies `y = x ^ 2`, `x ≠ 0`, and
`p^α * x ≠ ±1` for every multi-index `α : primesBelow _ → Fin 7`, yet fails `PhiZeroCond` for
every parameter `q : ℕ`, because at `α = 0` the third disjunct requires
`((-1 : S.integer GaussianField) + 1) ∣ ε - 1`, forcing `ε = 1` of finite order. -/
theorem not_phiZeroCond_gaussianI (q : ℕ) :
    let S : Set (HeightOneSpectrum (𝓞 GaussianField)) := {gaussianDyadicPrime}
    have hS_fin : S.Finite := Set.finite_singleton gaussianDyadicPrime
    (-1 : S.integer GaussianField) = gaussianI ^ 2 ∧
    gaussianI ≠ 0 ∧
    (∀ α : primesBelow hS_fin → Fin 7,
      (primeMultiPow hS_fin (fun j ↦ (α j).1) : S.integer GaussianField) * gaussianI ≠ 1 ∧
      (primeMultiPow hS_fin (fun j ↦ (α j).1) : S.integer GaussianField) * gaussianI ≠ -1) ∧
    ¬ PhiZeroCond hS_fin q gaussianI (-1) := by
  intro S hS_fin
  have hsq : (-1 : S.integer GaussianField) = gaussianI ^ 2 := gaussianI_sq_eq_neg_one.symm
  have hne0 : gaussianI ≠ 0 := by
    intro h0
    have : (-1 : S.integer GaussianField) = 0 := by rw [hsq, h0, sq, zero_mul]
    norm_num at this
  have hpm : ∀ α : primesBelow hS_fin → Fin 7,
      (primeMultiPow hS_fin (fun j ↦ (α j).1) : S.integer GaussianField) * gaussianI ≠ 1 ∧
      (primeMultiPow hS_fin (fun j ↦ (α j).1) : S.integer GaussianField) * gaussianI ≠ -1 := by
    intro α
    let pα : S.integer GaussianField :=
      (primeMultiPow hS_fin (fun j ↦ (α j).1) : S.integer GaussianField)
    have hsq_pos : ((primeMultiPow hS_fin (fun j ↦ (α j).1) : S.integer GaussianField) ^ 2 + 1) ≠
        0 := by
      have hpos : 0 < primeMultiPow hS_fin (fun j ↦ (α j).1) ^ 2 + 1 := Nat.succ_pos _
      intro h0
      have hK0 : ((primeMultiPow hS_fin (fun j ↦ (α j).1) ^ 2 + 1 : ℕ) : GaussianField) = 0 := by
        simpa using congrArg Subtype.val h0
      exact hpos.ne' (Nat.cast_eq_zero.mp hK0)
    refine ⟨?_, ?_⟩
    · intro h1
      apply hsq_pos
      calc pα ^ 2 + 1 = pα ^ 2 * (1 : S.integer GaussianField) + 1 := by ring
        _ = pα ^ 2 * (-(gaussianI ^ 2)) + 1 := by rw [← hsq]; ring
        _ = -(pα * gaussianI) ^ 2 + 1 := by ring
        _ = 0 := by rw [h1]; ring
    · intro h1
      apply hsq_pos
      calc pα ^ 2 + 1 = pα ^ 2 * (-(gaussianI ^ 2)) + 1 := by rw [← hsq]; ring
        _ = -(pα * gaussianI) ^ 2 + 1 := by ring
        _ = 0 := by rw [h1]; ring
  refine ⟨hsq, hne0, hpm, ?_⟩
  rw [phiZeroCond_def]
  rintro (⟨h0, _⟩ | ⟨α, hα, _⟩ | ⟨_, _, ε, _, hε_unit, hε_inf, _, _, hα_all⟩)
  · exact hne0 h0
  · exact hα.elim (hpm α).1 (hpm α).2
  · let α0 : primesBelow hS_fin → Fin 7 := fun _ ↦ 0
    have hpow0 : primeMultiPow hS_fin (fun j ↦ (α0 j).1) = 1 := primeMultiPow_zero hS_fin
    obtain ⟨_, _, hψ₂, _, _, _⟩ := hα_all α0
    simp only [α0, hpow0, Nat.cast_one, one_pow, one_mul, neg_add_cancel] at hψ₂
    have hε1 : ε = 1 := sub_eq_zero.mp (zero_dvd_iff.mp hψ₂)
    have hunit1 : hε_unit.unit = 1 :=
      Units.ext (by rw [hε_unit.unit_spec, hε1, Units.val_one])
    exact hε_inf (hunit1 ▸ IsOfFinOrder.one)

/-- **Omission of `y ≠ 0` prior to Claim A and Lemma 4.3 (`main.tex` lines 379–396)**: when
`y = 0`, `Y = p^{2α} * y = 0` fails Claim A's nonzero hypothesis `y ∈ 𝒪_{K,S}^*` and admits no
`IsKeyLemmaRepr` denominator-clearing representation `Y = c / d` (since `d * 0 = c` forces
`c = 0`, contradicting `num_ne_zero`). -/
theorem not_isKeyLemmaRepr_zero {K : Type*} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) :
    ¬ ∃ (c : S.integer K) (d : 𝓞 K), IsKeyLemmaRepr hS_fin (0 : S.integer K) c d := by
  rintro ⟨c, d, h⟩
  have hc0 : (c : K) = 0 := by
    have hmul : (d : K) * (0 : K) = (c : K) := congrArg Subtype.val h.mul_eq
    simpa using hmul.symm
  exact h.num_ne_zero hc0

end GaussianBenchmarkAndErrata

end Papers.arxiv_2510_15758

end
