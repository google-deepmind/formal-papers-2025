module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnaswami Alladi, "Basis partitions and
   their signature", arXiv:2507.14734, https://arxiv.org/abs/2507.14734. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2507_14734.GeneratingSeries
public import Papers.arxiv_2507_14734.MinimalBasis
public import Papers.arxiv_2507_14734.SpecialPartitions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Series and Parity Theorem for Basis Partitions in $P_{o,d}$

Formalizes the formal power series generating functions for basis partitions in $P_{o,d}$
(unrefined and $(b, z)$-refined by number of odd parts and signature), proves their partial-theta
collapse at $z = -1$, and establishes the parity theorem for $B_e(n, b) - B_o(n, b)$.

## Main declarations

- `Papers.«arxiv-2507.14734».qEvenPochhammerInv`,
  `Papers.«arxiv-2507.14734».basis2ModCase2Series`,
  `Papers.«arxiv-2507.14734».basis2ModCase1Series`: Durfee summand formal power series in
  $R\llbracket X \rrbracket$ for basis partitions in $P_{o,d}$.
- `Papers.«arxiv-2507.14734».eq_9_5_case2_series`,
  `Papers.«arxiv-2507.14734».eq_9_6_case1_series`,
  `Papers.«arxiv-2507.14734».eq_9_7_basis2Mod_coeff`,
  `Papers.«arxiv-2507.14734».eq_9_8_basis2Mod_refined_coeff`: unrefined and $(b, z)$-refined
  generating series identities for basis partitions in $P_{o,d}$.
- `Papers.«arxiv-2507.14734».eq_9_11_parity_collapse`,
  `Papers.«arxiv-2507.14734».IsTwiceSquare`,
  `Papers.«arxiv-2507.14734».IsTwiceSquareSubOne`,
  `Papers.«arxiv-2507.14734».theorem_12`: series collapse at $z = -1$ and parity theorem for
  $B_e(n, b) - B_o(n, b)$.

## Source correspondence

Corresponds to Section 9 (`eq:9.5`–`eq:9.8`, `eq:9.11`–`eq:9.13`, `thm:12`) of K. Alladi,
*Basis partitions and their signature* (`arXiv:2507.14734v2`).
-/

public section

namespace Papers.arxiv_2507_14734

open Finset
open scoped PowerSeries

/-! ### Formal Power Series Factors and Durfee Summands for Basis Partitions in $P_{o,d}$ -/

/-- Formal inverse $(X^2; X^2)_k^{-1} = \prod_{j=1}^k (1 - X^{2j})^{-1}$ in
$R\llbracket X \rrbracket$. -/
noncomputable def qEvenPochhammerInv (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  ∏ j ∈ Finset.range k, qFactorInv R (2 * (j + 1))

theorem qEvenPochhammerInv_def (R : Type*) [CommRing R] (k : ℕ) :
    qEvenPochhammerInv R k = ∏ j ∈ Finset.range k, qFactorInv R (2 * (j + 1)) := by
  rfl

/-- $(X^2; X^2)_k \cdot (X^2; X^2)_k^{-1} = 1$ in $R\llbracket X \rrbracket$. -/
theorem qEvenPochhammer_mul_inv (R : Type*) [CommRing R] (k : ℕ) :
    QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 2) k *
      qEvenPochhammerInv R k = 1 := by
  rw [QAnalogue.qPochhammer_self_eq_prod_range, qEvenPochhammerInv_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hp : ((PowerSeries.X : R⟦X⟧) ^ 2) ^ (j + 1) = PowerSeries.X ^ (2 * (j + 1)) :=
    (pow_mul PowerSeries.X 2 (j + 1)).symm
  rw [hp]
  exact one_sub_X_pow_mul_qFactorInv (by omega)

/-- Case 2 Durfee summand (`durfee = k`, `durfeeOne = false`) for $(b, z)$-weighted basis
partitions in $P_{o,d}$:
$X^{2k^2} (-z X^2; X^2)_k (X^2; X^2)_k^{-1} (-b(1 + z) X; X^2)_k$. -/
noncomputable def basis2ModCase2Series (R : Type*) [CommRing R] (k : ℕ) (b z : R) : R⟦X⟧ :=
  (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2) *
    QAnalogue.qPochhammer (-PowerSeries.C z * PowerSeries.X ^ 2) (PowerSeries.X ^ 2) k *
    qEvenPochhammerInv R k *
    QAnalogue.qPochhammer (-PowerSeries.C (b * (1 + z)) * PowerSeries.X) (PowerSeries.X ^ 2) k

/-- Case 1 Durfee summand (`durfee = k ≥ 1`, `durfeeOne = true`) for $(b, z)$-weighted basis
partitions in $P_{o,d}$:
$b X^{2k^2 - 1} (-z X^2; X^2)_{k-1} (X^2; X^2)_{k-1}^{-1} (-b(1 + z) X; X^2)_{k-1}$. -/
noncomputable def basis2ModCase1Series (R : Type*) [CommRing R] (k : ℕ) (b z : R) : R⟦X⟧ :=
  PowerSeries.C b * (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - 1) *
    QAnalogue.qPochhammer (-PowerSeries.C z * PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (k - 1) *
    qEvenPochhammerInv R (k - 1) *
    QAnalogue.qPochhammer (-PowerSeries.C (b * (1 + z)) * PowerSeries.X)
      (PowerSeries.X ^ 2) (k - 1)

private noncomputable def basisLevelFactor (R : Type*) [CommRing R] (j : ℕ) (b z : R) : R⟦X⟧ :=
  (1 + PowerSeries.C z * (PowerSeries.X : R⟦X⟧) ^ (2 * j)) * qFactorInv R (2 * j) *
    (1 + PowerSeries.C (b * (1 + z)) * (PowerSeries.X : R⟦X⟧) ^ (2 * j - 1))

private theorem prod_basisLevelFactor_eq (R : Type*) [CommRing R] (m : ℕ) (b z : R) :
    QAnalogue.qPochhammer (-PowerSeries.C z * (PowerSeries.X : R⟦X⟧) ^ 2) (PowerSeries.X ^ 2) m *
      qEvenPochhammerInv R m *
      QAnalogue.qPochhammer (-PowerSeries.C (b * (1 + z)) * PowerSeries.X)
        (PowerSeries.X ^ 2) m =
      ∏ j ∈ Finset.range m, basisLevelFactor R (j + 1) b z := by
  rw [QAnalogue.qPochhammer_def, qEvenPochhammerInv_def, QAnalogue.qPochhammer_def,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  unfold basisLevelFactor
  have hp1 : ((PowerSeries.X : R⟦X⟧) ^ 2) * (PowerSeries.X ^ 2) ^ j =
      PowerSeries.X ^ (2 * (j + 1)) := by
    rw [← pow_succ', ← pow_mul]
  have hp2 : (PowerSeries.X : R⟦X⟧) * (PowerSeries.X ^ 2) ^ j =
      PowerSeries.X ^ (2 * (j + 1) - 1) := by
    rw [← pow_mul, ← pow_succ']
    have he : 2 * j + 1 = 2 * (j + 1) - 1 := by omega
    rw [he]
  calc (1 - -PowerSeries.C z * PowerSeries.X ^ 2 * (PowerSeries.X ^ 2) ^ j) *
        qFactorInv R (2 * (j + 1)) *
        (1 - -PowerSeries.C (b * (1 + z)) * PowerSeries.X * (PowerSeries.X ^ 2) ^ j)
      = (1 + PowerSeries.C z * (PowerSeries.X ^ 2 * (PowerSeries.X ^ 2) ^ j)) *
          qFactorInv R (2 * (j + 1)) *
          (1 + PowerSeries.C (b * (1 + z)) * (PowerSeries.X * (PowerSeries.X ^ 2) ^ j)) := by ring
    _ = _ := by rw [hp1, hp2]

private theorem coeff_basisLevelFactor {R : Type*} [CommRing R] {j : ℕ} (hj : 1 ≤ j)
    (b z : R) (s : ℕ) :
    (basisLevelFactor R j b z).coeff s =
      ∑ eo ∈ Finset.univ.filter (fun eo : Fin (s + 1) × Bool ↦
          2 * j * eo.1.1 + (2 * j - 1) * (if eo.2 then 1 else 0) = s),
        (if eo.1.1 = 0 then 1 else 1 + z) * (if eo.2 then b * (1 + z) else 1) := by
  unfold basisLevelFactor
  set A : R⟦X⟧ := (1 + PowerSeries.C z * (PowerSeries.X : R⟦X⟧) ^ (2 * j)) * qFactorInv R (2 * j)
  have hA : ∀ t : ℕ, A.coeff t = if 2 * j ∣ t then (if t = 0 then 1 else 1 + z) else 0 := by
    intro t
    dsimp only [A]
    rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      coeff_qFactorInv]
    by_cases ht0 : t = 0
    · subst ht0
      have hnot : ¬ 2 * j ≤ 0 := by omega
      simp [hnot]
    · by_cases hdvd : 2 * j ∣ t
      · have hle : 2 * j ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hdvd
        have hdvd' : 2 * j ∣ t - 2 * j := by
          obtain ⟨m, hm⟩ := hdvd
          cases m with
          | zero => omega
          | succ m => exact ⟨m, by rw [Nat.mul_succ] at hm; omega⟩
        simp only [hdvd, hle, ↓reduceIte, coeff_qFactorInv, hdvd', ht0, mul_one]
      · simp only [hdvd, ↓reduceIte, zero_add]
        split_ifs with hle
        · rw [coeff_qFactorInv]
          have hnot : ¬ 2 * j ∣ t - 2 * j := by
            rintro ⟨m, hm⟩; exact hdvd ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
          simp [hnot]
        · simp
  rw [mul_add, mul_one, map_add, mul_comm A, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ.filter (fun eo : Fin (s + 1) × Bool ↦
      2 * j * eo.1.1 + (2 * j - 1) * (if eo.2 then 1 else 0) = s))
    (p := fun eo : Fin (s + 1) × Bool ↦ eo.2 = false)
    (f := fun eo ↦ (if eo.1.1 = 0 then (1 : R) else 1 + z) * (if eo.2 then b * (1 + z) else 1))
  rw [← hsplit]
  congr 1
  · rw [hA s]
    by_cases hdvd : 2 * j ∣ s
    · simp only [hdvd, ↓reduceIte]
      obtain ⟨q, hq⟩ := hdvd
      have hqlt : q < s + 1 := by nlinarith
      let eo₀ : Fin (s + 1) × Bool := (⟨q, hqlt⟩, false)
      have hset : (Finset.univ.filter (fun eo : Fin (s + 1) × Bool ↦
          2 * j * eo.1.1 + (2 * j - 1) * (if eo.2 then 1 else 0) = s)).filter
          (fun eo ↦ eo.2 = false) = {eo₀} := by
        ext ⟨e, o⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, eo₀]
        constructor
        · rintro ⟨heq, rfl⟩
          simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at heq
          exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) (heq.trans hq)), rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by simp [hq.symm], rfl⟩
      rw [hset, Finset.sum_singleton]
      simp only [eo₀, Bool.false_eq_true, ↓reduceIte, mul_one]
      have h0 : q = 0 ↔ s = 0 := ⟨fun h ↦ by simp [hq, h],
        fun h ↦ (Nat.mul_eq_zero.mp (hq.symm.trans h)).resolve_left (by omega)⟩
      by_cases hs0 : s = 0
      · simp [hs0, h0.mpr hs0]
      · simp [hs0, mt h0.mp hs0]
    · simp only [hdvd, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      rintro ⟨e, o⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨heq, rfl⟩ := hmem
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at heq
      exact False.elim (hdvd ⟨e.1, heq.symm⟩)
  · by_cases hle : 2 * j - 1 ≤ s
    · simp only [hle, ↓reduceIte, hA (s - (2 * j - 1))]
      by_cases hdvd : 2 * j ∣ s - (2 * j - 1)
      · simp only [hdvd, ↓reduceIte]
        obtain ⟨q, hq⟩ := hdvd
        have hqlt : q < s + 1 := by
          have := Nat.le_mul_of_pos_left q (show 0 < 2 * j by omega)
          omega
        let eo₁ : Fin (s + 1) × Bool := (⟨q, hqlt⟩, true)
        have hset : (Finset.univ.filter (fun eo : Fin (s + 1) × Bool ↦
            2 * j * eo.1.1 + (2 * j - 1) * (if eo.2 then 1 else 0) = s)).filter
            (fun eo ↦ ¬ eo.2 = false) = {eo₁} := by
          ext ⟨e, o⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false,
            Finset.mem_singleton, Prod.mk.injEq, eo₁]
          constructor
          · rintro ⟨heq, rfl⟩
            simp only [↓reduceIte, mul_one] at heq
            have h2e : 2 * j * e.1 = s - (2 * j - 1) := by omega
            exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) (h2e.trans hq)), rfl⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨by simp; omega, rfl⟩
        rw [hset, Finset.sum_singleton]
        simp only [eo₁, ↓reduceIte]
        have h0 : q = 0 ↔ s - (2 * j - 1) = 0 := ⟨fun h ↦ by simp [hq, h],
          fun h ↦ (Nat.mul_eq_zero.mp (hq.symm.trans h)).resolve_left (by omega)⟩
        by_cases hs0 : s - (2 * j - 1) = 0
        · simp [hs0, h0.mpr hs0]
        · simp only [hs0, mt h0.mp hs0, ↓reduceIte]; ring
      · simp only [hdvd, ↓reduceIte, mul_zero]
        symm
        apply Finset.sum_eq_zero
        rintro ⟨e, o⟩ hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hmem
        obtain ⟨heq, rfl⟩ := hmem
        simp only [↓reduceIte, mul_one] at heq
        exact False.elim (hdvd ⟨e.1, by omega⟩)
    · simp only [hle, ↓reduceIte, mul_zero]
      symm
      apply Finset.sum_eq_zero
      rintro ⟨e, o⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hmem
      obtain ⟨heq, rfl⟩ := hmem
      simp only [↓reduceIte, mul_one] at heq
      omega

private theorem coeff_prod_basisLevelFactor {R : Type*} [CommRing R] (b z : R) (m r : ℕ) :
    (∏ j ∈ Finset.range m, basisLevelFactor R (j + 1) b z).coeff r =
      ∑ c ∈ Finset.univ.filter (fun c : Fin m → Fin (r + 1) × Bool ↦
          ∑ i : Fin m,
            (2 * (i.1 + 1) * (c i).1.1 +
              (2 * (i.1 + 1) - 1) * (if (c i).2 then 1 else 0)) = r),
        ∏ i : Fin m,
          ((if (c i).1.1 = 0 then 1 else 1 + z) * (if (c i).2 then b * (1 + z) else 1)) := by
  induction m generalizing r with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one, Finset.univ_eq_empty,
      Finset.sum_empty]
    by_cases hr : r = 0
    · subst hr; simp
    · have h0 : (0 : ℕ) ≠ r := Ne.symm hr
      simp [hr, h0]
  | succ m ih =>
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
    simp_rw [ih, coeff_basisLevelFactor (j := m + 1) (by omega) b z]
    let term (j : ℕ) (eo : ℕ × Bool) : ℕ :=
      2 * j * eo.1 + (2 * j - 1) * (if eo.2 then 1 else 0)
    let wt (eo : ℕ × Bool) : R :=
      (if eo.1 = 0 then 1 else 1 + z) * (if eo.2 then b * (1 + z) else 1)
    let S := Finset.univ.filter fun c : Fin (m + 1) → Fin (r + 1) × Bool ↦
      ∑ i : Fin (m + 1), term (i.1 + 1) ((c i).1.1, (c i).2) = r
    let φ : (Fin (m + 1) → Fin (r + 1) × Bool) → ℕ × ℕ := fun c ↦
      (∑ i : Fin m, term (i.1 + 1) ((c i.castSucc).1.1, (c i.castSucc).2),
        term (m + 1) ((c (Fin.last m)).1.1, (c (Fin.last m)).2))
    have hmaps : ∀ c ∈ S, φ c ∈ Finset.antidiagonal r := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_antidiagonal]
      simpa [φ, Fin.sum_univ_castSucc] using hc.2
    change (∑ ab ∈ Finset.antidiagonal r, _) =
      ∑ c ∈ S, ∏ i : Fin (m + 1), wt ((c i).1.1, (c i).2)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun p _ ↦
        Fin.snoc (fun j : Fin m ↦ (⟨(p.1 j).1.1, by have := (p.1 j).1.2; omega⟩, (p.1 j).2))
          (⟨p.2.1.1, by have := p.2.1.2; omega⟩, p.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨c₀, eo⟩ hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        exact (congrArg₂ (· + ·) hp.1.2 hp.2.2).trans hab
      · apply Prod.ext
        · simp only [φ, Fin.snoc_castSucc]; exact hp.1.2
        · simp only [φ, Fin.snoc_last]; exact hp.2.2
    · rintro ⟨c₁, eo₁⟩ _ ⟨c₂, eo₂⟩ _ heq
      apply Prod.ext
      · funext j
        have hj := congrFun heq j.castSucc
        simp only [Fin.snoc_castSucc, Prod.mk.injEq, Fin.ext_iff] at hj
        exact Prod.ext (Fin.ext hj.1) hj.2
      · have hl := congrFun heq (Fin.last m)
        simp only [Fin.snoc_last, Prod.mk.injEq, Fin.ext_iff] at hl
        exact Prod.ext (Fin.ext hl.1) hl.2
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_filter] at hc
      have h1 : ∑ i : Fin m, term (i.1 + 1) ((c i.castSucc).1.1, (c i.castSucc).2) = ab.1 :=
        congrArg Prod.fst hc.2
      have h2 : term (m + 1) ((c (Fin.last m)).1.1, (c (Fin.last m)).2) = ab.2 :=
        congrArg Prod.snd hc.2
      let c₀ : Fin m → Fin (ab.1 + 1) × Bool := fun j ↦
        (⟨(c j.castSucc).1.1, by
          have hle : term (j.1 + 1) ((c j.castSucc).1.1, (c j.castSucc).2) ≤ ab.1 := by
            rw [← h1]
            exact Finset.single_le_sum
              (f := fun i : Fin m ↦ term (i.1 + 1) ((c i.castSucc).1.1, (c i.castSucc).2))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          dsimp only [term] at hle
          have : (c j.castSucc).1.1 ≤ 2 * (j.1 + 1) * (c j.castSucc).1.1 :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega⟩, (c j.castSucc).2)
      let eo : Fin (ab.2 + 1) × Bool :=
        (⟨(c (Fin.last m)).1.1, by
          dsimp only [term] at h2
          have : (c (Fin.last m)).1.1 ≤ 2 * (m + 1) * (c (Fin.last m)).1.1 :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega⟩, (c (Fin.last m)).2)
      refine ⟨(c₀, eo), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩, ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [eo, Fin.snoc_last]
      · simp [c₀, Fin.snoc_castSucc]
    · rintro ⟨c₀, eo⟩ _
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rfl

/-! ### Proof of $(b, z)$-Refined and Unrefined Basis Generating Series in $P_{o,d}$ -/

private theorem primary_case_sum_eq_coeff {R : Type*} [CommRing R] (k : ℕ) (d1 : Bool)
    (hd1_k : d1 = true → 1 ≤ k) (b z : R) (n : ℕ) :
    (if d1 then basis2ModCase1Series R k b z else basis2ModCase2Series R k b z).coeff n =
      ∑ g ∈ (Finset.univ : Finset {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n}).filter
          (fun g ↦ g.1.durfee = k ∧ g.1.durfeeOne = d1),
        b ^ g.1.ones.card * (1 + z) ^ g.1.rightArmColSizes.card := by
  classical
  let m := if d1 then k - 1 else k
  let base := if d1 then 2 * k ^ 2 - 1 else 2 * k ^ 2
  have hser : (if d1 then basis2ModCase1Series R k b z else basis2ModCase2Series R k b z) =
      PowerSeries.C (if d1 then b else 1) * (PowerSeries.X : R⟦X⟧) ^ base *
        ∏ j ∈ Finset.range m, basisLevelFactor R (j + 1) b z := by
    cases hd1 : d1
    · simp only [hd1, Bool.false_eq_true, ↓reduceIte, m, base, map_one, one_mul]
      unfold basis2ModCase2Series
      rw [mul_assoc ((PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2)),
        mul_assoc ((PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2)), prod_basisLevelFactor_eq]
    · simp only [hd1, ↓reduceIte, m, base]
      unfold basis2ModCase1Series
      rw [mul_assoc (PowerSeries.C b * (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - 1)),
        mul_assoc (PowerSeries.C b * (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - 1)),
        prod_basisLevelFactor_eq]
  rw [hser, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hbn : base ≤ n
  · simp only [hbn, ↓reduceIte, coeff_prod_basisLevelFactor, Finset.mul_sum]
    let r := n - base
    symm
    refine Finset.sum_bij
      (fun g hg i ↦
        (⟨g.1.rightEvenMult (i.1 + 1), by
          have hsz := g.1.size_add_durfeeOne_eq_coords
          have hg' := Finset.mem_filter.mp hg
          rw [g.2.2, hg'.2.1, hg'.2.2] at hsz
          have him : i.1 + 1 ∈ Finset.Icc 1 k :=
            Finset.mem_Icc.mpr ⟨by omega, by
              have hi2 := i.2; dsimp only [m] at hi2; split_ifs at hi2 <;> omega⟩
          have hterm := Finset.single_le_sum
            (f := fun j ↦ 2 * j * (g.1.rightEvenMult j + g.1.bottomEvenMult j) +
              (2 * j - 1) * ((if g.1.rightOdd j then 1 else 0) +
                (if g.1.bottomOdd j then 1 else 0)))
            (fun _ _ ↦ Nat.zero_le _) him
          have hle1 : g.1.rightEvenMult (i.1 + 1) ≤
              2 * (i.1 + 1) * (g.1.rightEvenMult (i.1 + 1) + g.1.bottomEvenMult (i.1 + 1)) := by
            calc g.1.rightEvenMult (i.1 + 1)
                ≤ g.1.rightEvenMult (i.1 + 1) + g.1.bottomEvenMult (i.1 + 1) := Nat.le_add_right _ _
              _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
          cases hd1 : d1
          · simp only [hd1, Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
            dsimp only [r, base]; simp only [hd1, Bool.false_eq_true, ↓reduceIte]; omega
          · have hk1 := hd1_k hd1
            have : 1 ≤ 2 * k ^ 2 := by nlinarith
            simp only [hd1, ↓reduceIte] at hsz
            dsimp only [r, base]; simp only [hd1, ↓reduceIte]; omega⟩,
          g.1.rightOdd (i.1 + 1))) ?_ ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsz := g.1.size_add_durfeeOne_eq_coords
      rw [g.2.2, hg.2.1, hg.2.2] at hsz
      have hprim := (g.1.isPrimary2Mod_iff_coords).mp g.2.1
      rw [hg.2.1] at hprim
      have hsum_eq : (∑ i : Fin m,
          (2 * (i.1 + 1) * g.1.rightEvenMult (i.1 + 1) +
            (2 * (i.1 + 1) - 1) * (if g.1.rightOdd (i.1 + 1) then 1 else 0))) =
          ∑ j ∈ Finset.Icc 1 k,
            (2 * j * (g.1.rightEvenMult j + g.1.bottomEvenMult j) +
              (2 * j - 1) *
                ((if g.1.rightOdd j then 1 else 0) + (if g.1.bottomOdd j then 1 else 0))) := by
        cases hd1 : d1
        · have hm_eq : m = k := by simp [m, hd1]
          refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
            (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
            (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
              by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
            (fun i _ ↦ by
              obtain ⟨he0, ho0⟩ := hprim (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              simp [he0, ho0])
        · have hk1 := hd1_k hd1
          have hm_eq : m = k - 1 := by simp [m, hd1]
          have hlast := g.1.durfeeOne_implies_last_zero (hg.2.2.trans hd1)
          rw [hg.2.1] at hlast
          have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hk0 : 2 * k * (g.1.rightEvenMult k + g.1.bottomEvenMult k) +
              (2 * k - 1) * ((if g.1.rightOdd k then 1 else 0) +
                (if g.1.bottomOdd k then 1 else 0)) = 0 := by
            simp [hlast.2.1, hlast.2.2.1, hlast.2.2.2.1, hlast.2.2.2.2]
          rw [hk0, zero_add]
          refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
            (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
            (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
              by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
            (fun i _ ↦ by
              obtain ⟨he0, ho0⟩ := hprim (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              simp [he0, ho0])
      dsimp only
      rw [hsum_eq]
      cases hd1 : d1
      · simp only [hd1, Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
        dsimp only [r, base]; simp only [hd1, Bool.false_eq_true, ↓reduceIte]; omega
      · have hk1 := hd1_k hd1
        have : 1 ≤ 2 * k ^ 2 := by nlinarith
        simp only [hd1, ↓reduceIte] at hsz
        dsimp only [r, base]; simp only [hd1, ↓reduceIte]; omega
    · intro g₁ hg₁ g₂ hg₂ heq
      rw [Finset.mem_filter] at hg₁ hg₂
      apply Subtype.ext
      apply TwoModGraph.ext_coords (hg₁.2.1.trans hg₂.2.1.symm) (hg₁.2.2.trans hg₂.2.2.symm)
      · intro j hj
        rw [hg₁.2.1, Finset.mem_Icc] at hj
        by_cases hjm : j ≤ m
        · have hi := congrFun heq ⟨j - 1, by omega⟩
          have hv := congrArg (fun p : Fin (r + 1) × Bool ↦ p.1.1) hi
          dsimp only at hv
          have hsub : j - 1 + 1 = j := by omega
          rwa [hsub] at hv
        · have hd1_t : d1 = true := by by_contra hf; simp [m, hf] at hjm; omega
          have hjk : j = k := by simp [m, hd1_t] at hjm; omega
          subst hjk
          have hl1 := g₁.1.durfeeOne_implies_last_zero (hg₁.2.2.trans hd1_t)
          have hl2 := g₂.1.durfeeOne_implies_last_zero (hg₂.2.2.trans hd1_t)
          rw [hg₁.2.1] at hl1; rw [hg₂.2.1] at hl2
          exact hl1.2.1.trans hl2.2.1.symm
      · intro j hj
        have hp1 := (g₁.1.isPrimary2Mod_iff_coords).mp g₁.2.1 j hj
        have hp2 := (g₂.1.isPrimary2Mod_iff_coords).mp g₂.2.1 j
          (by rwa [hg₂.2.1, ← hg₁.2.1])
        exact hp1.1.trans hp2.1.symm
      · intro j hj
        rw [hg₁.2.1, Finset.mem_Icc] at hj
        by_cases hjm : j ≤ m
        · have hi := congrFun heq ⟨j - 1, by omega⟩
          have hv := congrArg Prod.snd hi
          dsimp only at hv
          have hsub : j - 1 + 1 = j := by omega
          rwa [hsub] at hv
        · have hd1_t : d1 = true := by by_contra hf; simp [m, hf] at hjm; omega
          have hjk : j = k := by simp [m, hd1_t] at hjm; omega
          subst hjk
          have hl1 := g₁.1.durfeeOne_implies_last_zero (hg₁.2.2.trans hd1_t)
          have hl2 := g₂.1.durfeeOne_implies_last_zero (hg₂.2.2.trans hd1_t)
          rw [hg₁.2.1] at hl1; rw [hg₂.2.1] at hl2
          exact hl1.2.2.2.1.trans hl2.2.2.2.1.symm
      · intro j hj
        have hp1 := (g₁.1.isPrimary2Mod_iff_coords).mp g₁.2.1 j hj
        have hp2 := (g₂.1.isPrimary2Mod_iff_coords).mp g₂.2.1 j
          (by rwa [hg₂.2.1, ← hg₁.2.1])
        exact hp1.2.trans hp2.2.symm
    · intro c hc
      rw [Finset.mem_filter] at hc
      let eR : ℕ → ℕ := fun j ↦ if h : 1 ≤ j ∧ j ≤ m then (c ⟨j - 1, by omega⟩).1.1 else 0
      let oR : ℕ → Bool := fun j ↦ if h : 1 ≤ j ∧ j ≤ m then (c ⟨j - 1, by omega⟩).2 else false
      have hvalid : TwoModGraph.ValidCoords k d1 eR (fun _ ↦ 0) oR (fun _ ↦ false) := by
        intro hd1_t
        have hk1 := hd1_k hd1_t
        have hnot : ¬ (1 ≤ k ∧ k ≤ m) := by simp [m, hd1_t]; omega
        exact ⟨by omega, by simp [eR, hnot], rfl, by simp [oR, hnot], rfl⟩
      let g := TwoModGraph.ofCoords k d1 eR (fun _ ↦ 0) oR (fun _ ↦ false) hvalid
      have hg_prim : g.IsPrimary2Mod := by
        rw [TwoModGraph.isPrimary2Mod_iff_coords, TwoModGraph.durfee_ofCoords]
        intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2,
          TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2⟩
      have hg_sz : g.size = n := by
        have hsz := g.size_add_durfeeOne_eq_coords
        rw [TwoModGraph.durfee_ofCoords, TwoModGraph.durfeeOne_ofCoords] at hsz
        have hsum_eq : ∑ j ∈ Finset.Icc 1 k,
            (2 * j * (g.rightEvenMult j + g.bottomEvenMult j) +
              (2 * j - 1) * ((if g.rightOdd j then 1 else 0) + (if g.bottomOdd j then 1 else 0))) =
            r := by
          dsimp only [r]
          rw [← hc.2]
          cases hd1 : d1
          · have hm_eq : m = k := by simp [m, hd1]
            refine Finset.sum_bij (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b' hb' h ↦ by
                rw [Finset.mem_Icc] at ha hb'
                have := congrArg Fin.val h; dsimp only at this; omega)
              (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                Fin.ext (by dsimp only; omega)⟩)
              (fun j hj ↦ by
                rw [Finset.mem_Icc] at hj
                have heR_j : g.rightEvenMult j = eR j :=
                  TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2
                have heB_j : g.bottomEvenMult j = 0 :=
                  TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 hj.2
                have hoR_j : g.rightOdd j = oR j :=
                  TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2
                have hoB_j : g.bottomOdd j = false :=
                  TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj.1 hj.2
                rw [heR_j, heB_j, hoR_j, hoB_j]
                have hjm : 1 ≤ j ∧ j ≤ m := ⟨hj.1, by omega⟩
                have hsub : j - 1 + 1 = j := by omega
                simp [eR, oR, hjm.1, hjm.2, hsub])
          · have hk1 := hd1_k hd1
            have hm_eq : m = k - 1 := by simp [m, hd1]
            have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            have hk0 : 2 * k * (g.rightEvenMult k + g.bottomEvenMult k) +
                (2 * k - 1) * ((if g.rightOdd k then 1 else 0) +
                  (if g.bottomOdd k then 1 else 0)) = 0 := by
              have heR_k : g.rightEvenMult k = eR k :=
                TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hk1 (le_refl k)
              have heB_k : g.bottomEvenMult k = 0 :=
                TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hk1 (le_refl k)
              have hoR_k : g.rightOdd k = oR k :=
                TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hk1 (le_refl k)
              have hoB_k : g.bottomOdd k = false :=
                TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hk1 (le_refl k)
              rw [heR_k, heB_k, hoR_k, hoB_k]
              have hnot : ¬ (1 ≤ k ∧ k ≤ m) := by omega
              simp [eR, oR, hnot]
            rw [hk0, zero_add]
            refine Finset.sum_bij (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b' hb' h ↦ by
                rw [Finset.mem_Icc] at ha hb'
                have := congrArg Fin.val h; dsimp only at this; omega)
              (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                Fin.ext (by dsimp only; omega)⟩)
              (fun j hj ↦ by
                rw [Finset.mem_Icc] at hj
                have heR_j : g.rightEvenMult j = eR j :=
                  TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 (by omega)
                have heB_j : g.bottomEvenMult j = 0 :=
                  TwoModGraph.bottomEvenMult_ofCoords _ _ _ _ _ _ _ hj.1 (by omega)
                have hoR_j : g.rightOdd j = oR j :=
                  TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ hj.1 (by omega)
                have hoB_j : g.bottomOdd j = false :=
                  TwoModGraph.bottomOdd_ofCoords _ _ _ _ _ _ _ hj.1 (by omega)
                rw [heR_j, heB_j, hoR_j, hoB_j]
                have hjm : 1 ≤ j ∧ j ≤ m := ⟨hj.1, by omega⟩
                have hsub : j - 1 + 1 = j := by omega
                simp [eR, oR, hjm.1, hjm.2, hsub])
        rw [hsum_eq] at hsz
        cases hd1 : d1
        · simp only [hd1, Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
          dsimp only [r, base] at hsz hbn
          simp only [hd1, Bool.false_eq_true, ↓reduceIte] at hsz hbn
          omega
        · have hk1 := hd1_k hd1
          have : 1 ≤ 2 * k ^ 2 := by nlinarith
          simp only [hd1, ↓reduceIte] at hsz
          dsimp only [r, base] at hsz hbn
          simp only [hd1, ↓reduceIte] at hsz hbn
          omega
      refine ⟨⟨g, hg_prim, hg_sz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        TwoModGraph.durfee_ofCoords _ _ _ _ _ _ _, TwoModGraph.durfeeOne_ofCoords _ _ _ _ _ _ _⟩,
        ?_⟩
      funext i
      apply Prod.ext
      · apply Fin.ext
        dsimp only [g]
        have hle_k : i.1 + 1 ≤ k := by
          have hi2 := i.2; dsimp only [m] at hi2; split_ifs at hi2 <;> omega
        rw [TwoModGraph.rightEvenMult_ofCoords _ _ _ _ _ _ _ (by omega) hle_k]
        have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ m := ⟨by omega, by omega⟩
        simp [eR, h1.1, h1.2]
      · dsimp only [g]
        have hle_k : i.1 + 1 ≤ k := by
          have hi2 := i.2; dsimp only [m] at hi2; split_ifs at hi2 <;> omega
        rw [TwoModGraph.rightOdd_ofCoords _ _ _ _ _ _ _ (by omega) hle_k]
        have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ m := ⟨by omega, by omega⟩
        simp [oR, h1.1, h1.2]
    · intro g hg
      rw [Finset.mem_filter] at hg
      have hprim := (g.1.isPrimary2Mod_iff_coords).mp g.2.1
      rw [hg.2.1] at hprim
      have hones : g.1.ones.card =
          (if d1 then 1 else 0) + ∑ i : Fin m, (if g.1.rightOdd (i.1 + 1) then 1 else 0) := by
        rw [g.1.ones_card_eq_coords, hg.2.1, hg.2.2]
        congr 1
        cases hd1 : d1
        · have hm_eq : m = k := by simp [m, hd1]
          symm
          refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
            (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
            (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
              by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
            (fun i _ ↦ by
              obtain ⟨_, ho0⟩ := hprim (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              simp [ho0])
        · have hk1 := hd1_k hd1
          have hm_eq : m = k - 1 := by simp [m, hd1]
          have hlast := g.1.durfeeOne_implies_last_zero (hg.2.2.trans hd1)
          rw [hg.2.1] at hlast
          have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          simp only [hlast.2.2.2.1, hlast.2.2.2.2, Bool.false_eq_true, ↓reduceIte, add_zero,
            zero_add]
          symm
          refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
            (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
            (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
              by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
            (fun i _ ↦ by
              obtain ⟨_, ho0⟩ := hprim (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              simp [ho0])
      have hrc : g.1.rightArmColSizes.card =
          (∑ i : Fin m, if g.1.rightEvenMult (i.1 + 1) = 0 then 0 else 1) +
            (∑ i : Fin m, if g.1.rightOdd (i.1 + 1) then 1 else 0) := by
        rw [g.1.rightArmColSizes_card_eq_coords, hg.2.1, add_comm]
        congr 1
        · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          cases hd1 : d1
          · have hm_eq : m = k := by simp [m, hd1]
            symm
            refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
              (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
              (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
                by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
              (fun i _ ↦ by by_cases h0 : g.1.rightEvenMult (i.1 + 1) = 0 <;> simp [h0])
          · have hk1 := hd1_k hd1
            have hm_eq : m = k - 1 := by simp [m, hd1]
            have hlast := g.1.durfeeOne_implies_last_zero (hg.2.2.trans hd1)
            rw [hg.2.1] at hlast
            have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            simp only [hlast.2.1, lt_irrefl, ↓reduceIte, zero_add]
            symm
            refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
              (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
              (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
                by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
              (fun i _ ↦ by by_cases h0 : g.1.rightEvenMult (i.1 + 1) = 0 <;> simp [h0])
        · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          cases hd1 : d1
          · have hm_eq : m = k := by simp [m, hd1]
            symm
            refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
              (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
              (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
                by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
              (fun _ _ ↦ rfl)
          · have hk1 := hd1_k hd1
            have hm_eq : m = k - 1 := by simp [m, hd1]
            have hlast := g.1.durfeeOne_implies_last_zero (hg.2.2.trans hd1)
            rw [hg.2.1] at hlast
            have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            simp only [hlast.2.2.2.1, Bool.false_eq_true, ↓reduceIte, zero_add]
            symm
            refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
              (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
              (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
                by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
              (fun _ _ ↦ rfl)
      rw [hones, hrc, pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
      have hd1_b : b ^ (if d1 then 1 else 0) = if d1 then b else 1 := by cases d1 <;> simp
      rw [hd1_b]
      calc (if d1 then b else 1) * (∏ i : Fin m, b ^ (if g.1.rightOdd (i.1 + 1) then 1 else 0)) *
            ((∏ i : Fin m, (1 + z) ^ (if g.1.rightEvenMult (i.1 + 1) = 0 then 0 else 1)) *
              ∏ i : Fin m, (1 + z) ^ (if g.1.rightOdd (i.1 + 1) then 1 else 0))
          = (if d1 then b else 1) *
              ((∏ i : Fin m, (1 + z) ^ (if g.1.rightEvenMult (i.1 + 1) = 0 then 0 else 1)) *
                ((∏ i : Fin m, b ^ (if g.1.rightOdd (i.1 + 1) then 1 else 0)) *
                  ∏ i : Fin m, (1 + z) ^ (if g.1.rightOdd (i.1 + 1) then 1 else 0))) := by ring
        _ = (if d1 then b else 1) *
              ∏ i : Fin m,
                ((if g.1.rightEvenMult (i.1 + 1) = 0 then 1 else 1 + z) *
                  (if g.1.rightOdd (i.1 + 1) then b * (1 + z) else 1)) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            by_cases he : g.1.rightEvenMult (i.1 + 1) = 0 <;>
              cases g.1.rightOdd (i.1 + 1) <;> simp [he]
  · simp only [hbn, ↓reduceIte, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro g hg
    rw [Finset.mem_filter] at hg
    exfalso
    have hsz := g.1.size_add_durfeeOne_eq_coords
    rw [g.2.2, hg.2.1, hg.2.2] at hsz
    cases hd1 : d1
    · simp only [hd1, Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
      dsimp only [base] at hbn; simp only [hd1, Bool.false_eq_true, ↓reduceIte] at hbn
      omega
    · have hk1 := hd1_k hd1
      have : 1 ≤ 2 * k ^ 2 := by nlinarith
      simp only [hd1, ↓reduceIte] at hsz
      dsimp only [base] at hbn; simp only [hd1, ↓reduceIte] at hbn
      omega

private theorem ones_card_slide2Mod_of_isPrimary2Mod {g : TwoModGraph} (hg : g.IsPrimary2Mod)
    (S : Finset ℕ) : (g.slide2Mod S).ones.card = g.ones.card := by
  rw [(g.slide2Mod S).ones_card_eq_coords, g.ones_card_eq_coords,
    TwoModGraph.durfee_slide2Mod, TwoModGraph.durfeeOne_slide2Mod]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨_, ho0⟩ := (g.isPrimary2Mod_iff_coords).mp hg j hj
  rw [Finset.mem_Icc] at hj
  rw [g.rightOdd_slide2Mod S hj.1 hj.2, g.bottomOdd_slide2Mod S hj.1 hj.2, ho0, Bool.or_false]
  by_cases h : 2 * j - 1 ∈ S <;> cases g.rightOdd j <;> simp [h]

private theorem card_filter_basis2Mod_durfee_case (n k : ℕ) (d1 : Bool) :
    ((Finset.univ : Finset (Nat.Partition n)).filter fun p ↦
        ∃ hp : IsOddDistinct p,
          (twoModOfOddDistinct p hp).IsBasis2Mod ∧
            (twoModOfOddDistinct p hp).durfee = k ∧
            (twoModOfOddDistinct p hp).durfeeOne = d1).card =
      ((Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
        fun h ↦ h.1.durfee = k ∧ h.1.durfeeOne = d1).card := by
  classical
  symm
  refine Finset.card_bij (fun h _ ↦ (basis2ModGraphEquiv n h).1) ?_ ?_ ?_
  · intro h hh
    rw [Finset.mem_filter] at hh ⊢
    let p := basis2ModGraphEquiv n h
    have heq : twoModOfOddDistinct p.1 p.2.choose = h.1 :=
      twoModOfOddDistinct_basis2ModGraphEquiv n h
    exact ⟨Finset.mem_univ _, p.2.choose, heq ▸ h.2.1, heq ▸ hh.2.1, heq ▸ hh.2.2⟩
  · intro h₁ _ h₂ _ heq
    exact (basis2ModGraphEquiv n).injective (Subtype.ext heq)
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hp_odd, hbas, hdk, hd1⟩ := hp.2
    refine ⟨⟨twoModOfOddDistinct p hp_odd, hbas, size_twoModOfOddDistinct p hp_odd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdk, hd1⟩, ?_⟩
    exact basis2ModGraphEquiv_of_oddDistinct n p hp_odd hbas

/-- Case 2 Durfee generating series ($b = z = 1$): counts basis 2-modular graphs with
`durfee = k` and `durfeeOne = false`. -/
theorem eq_9_5_case2_series (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦
      (((Finset.univ : Finset (Nat.Partition n)).filter fun p ↦
        ∃ hp : IsOddDistinct p,
          (twoModOfOddDistinct p hp).IsBasis2Mod ∧
            (twoModOfOddDistinct p hp).durfee = k ∧
            (twoModOfOddDistinct p hp).durfeeOne = false).card : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2) *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 2) (PowerSeries.X ^ 2) k *
        qEvenPochhammerInv R k *
        QAnalogue.qPochhammer (-PowerSeries.C (2 : R) * PowerSeries.X)
          (PowerSeries.X ^ 2) k := by
  classical
  ext n
  rw [PowerSeries.coeff_mk]
  have hRHS : (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2) *
      QAnalogue.qPochhammer (-PowerSeries.X ^ 2) (PowerSeries.X ^ 2) k *
      qEvenPochhammerInv R k *
      QAnalogue.qPochhammer (-PowerSeries.C (2 : R) * PowerSeries.X) (PowerSeries.X ^ 2) k =
      basis2ModCase2Series R k 1 1 := by
    unfold basis2ModCase2Series
    have h1 : (-PowerSeries.C (1 : R) * (PowerSeries.X : R⟦X⟧) ^ 2) = -PowerSeries.X ^ 2 := by
      simp
    have h2 : (1 : R) * (1 + 1) = 2 := by ring
    rw [h1, h2]
  rw [hRHS]
  have hprim := primary_case_sum_eq_coeff (R := R) k false (by simp) 1 1 n
  simp only [Bool.false_eq_true, ↓reduceIte, one_pow, one_mul, show (1 : R) + 1 = 2 by ring]
    at hprim
  rw [hprim, card_filter_basis2Mod_durfee_case n k false, Finset.card_eq_sum_ones,
    Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  change (∑ h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n},
      if h.1.durfee = k ∧ h.1.durfeeOne = false then (1 : R) else 0) = _
  rw [← Equiv.sum_comp (slidingEquivBasis2Mod n), Fintype.sum_sigma]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hd_eq : ∀ S : {S : Finset ℕ // S ∈ g.1.rightArmColSizes.powerset},
      (slidingEquivBasis2Mod n ⟨g, S⟩).1.durfee = g.1.durfee ∧
        (slidingEquivBasis2Mod n ⟨g, S⟩).1.durfeeOne = g.1.durfeeOne := fun _ ↦
    ⟨by rw [val_slidingEquivBasis2Mod, TwoModGraph.durfee_slide2Mod],
      by rw [val_slidingEquivBasis2Mod, TwoModGraph.durfeeOne_slide2Mod]⟩
  have hinner : ∀ S : {S : Finset ℕ // S ∈ g.1.rightArmColSizes.powerset},
      (if (slidingEquivBasis2Mod n ⟨g, S⟩).1.durfee = k ∧
          (slidingEquivBasis2Mod n ⟨g, S⟩).1.durfeeOne = false then (1 : R) else 0) =
      if g.1.durfee = k ∧ g.1.durfeeOne = false then (1 : R) else 0 := fun S ↦ by
    rw [(hd_eq S).1, (hd_eq S).2]
  simp_rw [hinner]
  by_cases hgk : g.1.durfee = k ∧ g.1.durfeeOne = false
  · simp only [hgk.1, hgk.2, and_self, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp [hgk]

/-- Case 1 Durfee generating series ($b = z = 1$, $k \ge 1$): counts basis 2-modular graphs with
`durfee = k` and `durfeeOne = true`. -/
theorem eq_9_6_case1_series (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.mk (fun n ↦
      (((Finset.univ : Finset (Nat.Partition n)).filter fun p ↦
        ∃ hp : IsOddDistinct p,
          (twoModOfOddDistinct p hp).IsBasis2Mod ∧
            (twoModOfOddDistinct p hp).durfee = k ∧
            (twoModOfOddDistinct p hp).durfeeOne = true).card : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - 1) *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (k - 1) *
        qEvenPochhammerInv R (k - 1) *
        QAnalogue.qPochhammer (-PowerSeries.C (2 : R) * PowerSeries.X)
          (PowerSeries.X ^ 2) (k - 1) := by
  classical
  ext n
  rw [PowerSeries.coeff_mk]
  have hRHS : (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - 1) *
      QAnalogue.qPochhammer (-PowerSeries.X ^ 2) (PowerSeries.X ^ 2) (k - 1) *
      qEvenPochhammerInv R (k - 1) *
      QAnalogue.qPochhammer (-PowerSeries.C (2 : R) * PowerSeries.X)
        (PowerSeries.X ^ 2) (k - 1) =
      basis2ModCase1Series R k 1 1 := by
    unfold basis2ModCase1Series
    have h2 : (1 : R) * (1 + 1) = 2 := by ring
    simp [h2]
  rw [hRHS]
  have hprim := primary_case_sum_eq_coeff (R := R) k true (fun _ ↦ hk) 1 1 n
  simp only [↓reduceIte, one_pow, one_mul, show (1 : R) + 1 = 2 by ring] at hprim
  rw [hprim, card_filter_basis2Mod_durfee_case n k true, Finset.card_eq_sum_ones,
    Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  change (∑ h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n},
      if h.1.durfee = k ∧ h.1.durfeeOne = true then (1 : R) else 0) = _
  rw [← Equiv.sum_comp (slidingEquivBasis2Mod n), Fintype.sum_sigma]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hinner : ∀ S : {S : Finset ℕ // S ∈ g.1.rightArmColSizes.powerset},
      (if (slidingEquivBasis2Mod n ⟨g, S⟩).1.durfee = k ∧
          (slidingEquivBasis2Mod n ⟨g, S⟩).1.durfeeOne = true then (1 : R) else 0) =
      if g.1.durfee = k ∧ g.1.durfeeOne = true then (1 : R) else 0 := fun _ ↦ by
    rw [val_slidingEquivBasis2Mod, TwoModGraph.durfee_slide2Mod, TwoModGraph.durfeeOne_slide2Mod]
  simp_rw [hinner]
  by_cases hgk : g.1.durfee = k ∧ g.1.durfeeOne = true
  · simp only [hgk.1, hgk.2, and_self, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp [hgk]

private theorem refined_sum_lhs_eq {R : Type*} [CommRing R] (n : ℕ) (b z : R) :
    (∑ j ∈ Finset.range (n + 1),
      ∑ i ∈ Finset.range (n + 1), (basis2ModSigOddCount n j i : R) * b ^ i * z ^ j) =
      ∑ h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n},
        b ^ h.1.ones.card * z ^ h.1.sig2Mod := by
  classical
  have hbij : ∀ j i : ℕ,
      basis2ModSigOddCount n j i =
        ((Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
          fun h ↦ h.1.sig2Mod = j ∧ h.1.ones.card = i).card := by
    intro j i
    rw [basis2ModSigOddCount_def]
    symm
    refine Finset.card_bij (fun h _ ↦ (basis2ModGraphEquiv n h).1) ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_filter] at hh ⊢
      let p := basis2ModGraphEquiv n h
      have heq : twoModOfOddDistinct p.1 p.2.choose = h.1 :=
        twoModOfOddDistinct_basis2ModGraphEquiv n h
      have hodd_c := oddPartCount_eq_ones_card p.1 p.2.choose
      rw [heq] at hodd_c
      exact ⟨Finset.mem_univ _, p.2.choose, heq ▸ h.2.1, heq ▸ hh.2.1, hodd_c.trans hh.2.2⟩
    · intro h₁ _ h₂ _ heq
      exact (basis2ModGraphEquiv n).injective (Subtype.ext heq)
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hp_odd, hbas, hsig, hodd_c⟩ := hp.2
      have hones : (twoModOfOddDistinct p hp_odd).ones.card = i :=
        (oddPartCount_eq_ones_card p hp_odd).symm.trans hodd_c
      refine ⟨⟨twoModOfOddDistinct p hp_odd, hbas, size_twoModOfOddDistinct p hp_odd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsig, hones⟩, ?_⟩
      exact basis2ModGraphEquiv_of_oddDistinct n p hp_odd hbas
  simp_rw [hbij]
  let φ : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n} → ℕ × ℕ :=
    fun h ↦ (h.1.sig2Mod, h.1.ones.card)
  have hmaps : ∀ h ∈ (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}),
      φ h ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
    intro h _
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have h1 : h.1.sig2Mod ≤ n := by
      have hsz := h.1.size_add_durfeeOne_eq_coords
      rw [h.2.2] at hsz
      rw [h.1.sig2Mod_eq_coords]
      have hE : ((Finset.Icc 1 h.1.durfee).filter fun j ↦ 0 < h.1.bottomEvenMult j).card ≤
          ∑ j ∈ Finset.Icc 1 h.1.durfee,
            2 * j * (h.1.rightEvenMult j + h.1.bottomEvenMult j) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        by_cases hp : 0 < h.1.bottomEvenMult j
        · simp only [hp, ↓reduceIte]; nlinarith
        · simp [hp]
      have hO : ((Finset.Icc 1 h.1.durfee).filter fun j ↦ h.1.bottomOdd j = true).card ≤
          ∑ j ∈ Finset.Icc 1 h.1.durfee,
            (2 * j - 1) * ((if h.1.rightOdd j then 1 else 0) +
              (if h.1.bottomOdd j then 1 else 0)) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        by_cases ho : h.1.bottomOdd j = true
        · simp only [ho, ↓reduceIte]; exact Nat.mul_pos (by omega) (by omega)
        · simp [ho]
      have hsum := Finset.sum_add_distrib (s := Finset.Icc 1 h.1.durfee)
        (f := fun j ↦ 2 * j * (h.1.rightEvenMult j + h.1.bottomEvenMult j))
        (g := fun j ↦ (2 * j - 1) * ((if h.1.rightOdd j then 1 else 0) +
          (if h.1.bottomOdd j then 1 else 0)))
      have hd_bd : (if h.1.durfeeOne then 1 else 0) ≤ 2 * h.1.durfee ^ 2 := by
        cases hd1 : h.1.durfeeOne
        · simp
        · have hk := ((h.1.durfeeOne_eq_true).mp hd1).1
          simp only [↓reduceIte]; nlinarith
      omega
    have h2 : h.1.ones.card ≤ n := by
      have hc := h.1.size_eq_two_mul_card_sub_ones
      have hle : h.1.ones.card ≤ h.1.diagram.card := Finset.card_le_card h.1.ones_subset_cells
      rw [h.2.2] at hc; omega
    dsimp only [φ]
    exact ⟨by omega, by omega⟩
  change _ =
    ∑ h ∈ (Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}),
      b ^ h.1.ones.card * z ^ h.1.sig2Mod
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : ∑ h ∈ Finset.univ.filter
      (fun h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n} ↦ φ h = (j, i)),
      b ^ h.1.ones.card * z ^ h.1.sig2Mod =
      ∑ _h ∈ Finset.univ.filter
        (fun h : {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n} ↦ φ h = (j, i)),
        (b ^ i * z ^ j) := by
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have he := (Finset.mem_filter.mp hh).2
    have he1 : h.1.sig2Mod = j := congrArg Prod.fst he
    have he2 : h.1.ones.card = i := congrArg Prod.snd he
    rw [he1, he2]
  have hset_eq :
      ((Finset.univ : Finset {h : TwoModGraph // h.IsBasis2Mod ∧ h.size = n}).filter
        fun h ↦ h.1.sig2Mod = j ∧ h.1.ones.card = i) =
      Finset.univ.filter (fun h ↦ φ h = (j, i)) := by
    ext h; simp [φ, Prod.ext_iff]
  rw [hc, Finset.sum_const, nsmul_eq_mul, hset_eq, mul_assoc]

private theorem slide_weight_sum_eq {R : Type*} [CommRing R] (n : ℕ) (b z : R)
    (g : {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n}) :
    (∑ S : {S : Finset ℕ // S ∈ g.1.rightArmColSizes.powerset},
      b ^ (slidingEquivBasis2Mod n ⟨g, S⟩).1.ones.card *
        z ^ (slidingEquivBasis2Mod n ⟨g, S⟩).1.sig2Mod) =
      b ^ g.1.ones.card * (1 + z) ^ g.1.rightArmColSizes.card := by
  classical
  have hon : ∀ S : {S : Finset ℕ // S ∈ g.1.rightArmColSizes.powerset},
      (slidingEquivBasis2Mod n ⟨g, S⟩).1.ones.card = g.1.ones.card := fun S ↦ by
    rw [val_slidingEquivBasis2Mod]
    exact ones_card_slide2Mod_of_isPrimary2Mod g.2.1 S.1
  simp_rw [hon, sig2Mod_slidingEquivBasis2Mod, ← Finset.mul_sum,
    Finset.sum_coe_sort g.1.rightArmColSizes.powerset (fun X ↦ z ^ X.card)]
  congr 1
  induction g.1.rightArmColSizes using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha,
      pow_succ, mul_add, mul_one, ih]
    · congr 1
      rw [Finset.sum_image]
      · rw [← ih, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hnot : a ∉ t := fun hmem ↦ ha (Finset.mem_powerset.mp ht hmem)
        rw [Finset.card_insert_of_notMem hnot, pow_succ]
      · intro x hx y hy hxy
        have hx' : a ∉ x := fun hmem ↦ ha (Finset.mem_powerset.mp hx hmem)
        have hy' : a ∉ y := fun hmem ↦ ha (Finset.mem_powerset.mp hy hmem)
        have := congrArg (fun u ↦ u.erase a) hxy
        simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using this
    · rw [Finset.disjoint_left]
      intro t ht hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨u, _, rfl⟩ := hmem
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))

/-- Coefficientwise form of the $(b, z)$-refined generating series for basis partitions in
$P_{o,d}$:
$\sum_{j, i} b_{o,d}(n; j, i) b^i z^j =
\sum_{k=0}^n [X^n] \mathrm{Case2}_k(b, z) + \sum_{k=1}^n [X^n] \mathrm{Case1}_k(b, z)$. -/
theorem eq_9_8_basis2Mod_refined_coeff {R : Type*} [CommRing R] (n : ℕ) (b z : R) :
    (∑ j ∈ Finset.range (n + 1),
      ∑ i ∈ Finset.range (n + 1), (basis2ModSigOddCount n j i : R) * b ^ i * z ^ j) =
      (∑ k ∈ Finset.range (n + 1), (basis2ModCase2Series R k b z).coeff n) +
        ∑ k ∈ Finset.Icc 1 n, (basis2ModCase1Series R k b z).coeff n := by
  classical
  rw [refined_sum_lhs_eq, ← Equiv.sum_comp (slidingEquivBasis2Mod n), Fintype.sum_sigma]
  simp_rw [slide_weight_sum_eq]
  have hc2 : ∀ k : ℕ,
      (basis2ModCase2Series R k b z).coeff n =
        ∑ g ∈ (Finset.univ : Finset {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n}).filter
            (fun g ↦ g.1.durfee = k ∧ g.1.durfeeOne = false),
          b ^ g.1.ones.card * (1 + z) ^ g.1.rightArmColSizes.card := fun k ↦
    primary_case_sum_eq_coeff k false (by simp) b z n
  have hc1 : ∀ k ∈ Finset.Icc 1 n,
      (basis2ModCase1Series R k b z).coeff n =
        ∑ g ∈ (Finset.univ : Finset {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n}).filter
            (fun g ↦ g.1.durfee = k ∧ g.1.durfeeOne = true),
          b ^ g.1.ones.card * (1 + z) ^ g.1.rightArmColSizes.card := fun k hk ↦
    primary_case_sum_eq_coeff k true (fun _ ↦ (Finset.mem_Icc.mp hk).1) b z n
  rw [Finset.sum_congr rfl (fun k _ ↦ hc2 k), Finset.sum_congr rfl hc1]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset {g : TwoModGraph // g.IsPrimary2Mod ∧ g.size = n}))
    (p := fun g ↦ g.1.durfeeOne = false)
    (f := fun g ↦ b ^ g.1.ones.card * (1 + z) ^ g.1.rightArmColSizes.card)
  rw [← hsplit]
  congr 1
  · rw [← Finset.sum_fiberwise_of_maps_to (g := fun g ↦ g.1.durfee) (t := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.filter_filter]
      congr 1; ext g; simp [and_comm]
    · intro g hg
      rw [Finset.mem_filter] at hg
      have hsz := g.1.size_add_durfeeOne_eq_coords
      rw [g.2.2, hg.2] at hsz
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsz
      have hle : g.1.durfee ≤ 2 * g.1.durfee ^ 2 := by nlinarith
      exact Finset.mem_range.mpr (by omega)
  · rw [← Finset.sum_fiberwise_of_maps_to (g := fun g ↦ g.1.durfee) (t := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.filter_filter]
      congr 1; ext g; simp [Bool.not_eq_false, and_comm]
    · intro g hg
      rw [Finset.mem_filter, Bool.not_eq_false] at hg
      have hk_pos := ((g.1.durfeeOne_eq_true).mp hg.2).1
      have hsz := g.1.size_add_durfeeOne_eq_coords
      rw [g.2.2, hg.2] at hsz
      simp only [↓reduceIte] at hsz
      have hle : g.1.durfee ≤ 2 * g.1.durfee ^ 2 - 1 := by
        have : g.1.durfee + 1 ≤ 2 * g.1.durfee ^ 2 := by nlinarith
        omega
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Coefficientwise form of the unrefined generating series ($b = z = 1$) for $b_{o,d}(n)$. -/
theorem eq_9_7_basis2Mod_coeff (n : ℕ) :
    (basis2ModCount n : ℤ) =
      (∑ k ∈ Finset.range (n + 1), (basis2ModCase2Series ℤ k 1 1).coeff n) +
        ∑ k ∈ Finset.Icc 1 n, (basis2ModCase1Series ℤ k 1 1).coeff n := by
  have h := eq_9_8_basis2Mod_refined_coeff (R := ℤ) n 1 1
  simp only [one_pow, mul_one] at h
  rw [← h]
  norm_cast
  rw [basis2ModCount_def]
  let φ : Nat.Partition n → ℕ × ℕ := fun p ↦
    if hp : IsOddDistinct p then ((twoModOfOddDistinct p hp).sig2Mod, oddPartCount p) else (0, 0)
  have hmaps : ∀ p ∈ (↑(Finset.univ.filter fun p : Nat.Partition n ↦
      ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsBasis2Mod) : Set (Nat.Partition n)),
      φ p ∈ (↑(Finset.range (n + 1) ×ˢ Finset.range (n + 1)) : Set (ℕ × ℕ)) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    obtain ⟨hp_odd, _⟩ := hp.2
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp only [φ]
    simp only [hp_odd, ↓reduceDIte]
    have hsz := (twoModOfOddDistinct p hp_odd).size_add_durfeeOne_eq_coords
    rw [size_twoModOfOddDistinct] at hsz
    have hE : ((Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee).filter
        fun j ↦ 0 < (twoModOfOddDistinct p hp_odd).bottomEvenMult j).card ≤
        ∑ j ∈ Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee,
          2 * j * ((twoModOfOddDistinct p hp_odd).rightEvenMult j +
            (twoModOfOddDistinct p hp_odd).bottomEvenMult j) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      by_cases hp' : 0 < (twoModOfOddDistinct p hp_odd).bottomEvenMult j
      · simp only [hp', ↓reduceIte]; nlinarith
      · simp [hp']
    have hO : ((Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee).filter
        fun j ↦ (twoModOfOddDistinct p hp_odd).bottomOdd j = true).card ≤
        ∑ j ∈ Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee,
          (2 * j - 1) * ((if (twoModOfOddDistinct p hp_odd).rightOdd j then 1 else 0) +
            (if (twoModOfOddDistinct p hp_odd).bottomOdd j then 1 else 0)) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      by_cases ho : (twoModOfOddDistinct p hp_odd).bottomOdd j = true
      · simp only [ho, ↓reduceIte]; exact Nat.mul_pos (by omega) (by omega)
      · simp [ho]
    have hsum := Finset.sum_add_distrib
      (s := Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee)
      (f := fun j ↦ 2 * j * ((twoModOfOddDistinct p hp_odd).rightEvenMult j +
        (twoModOfOddDistinct p hp_odd).bottomEvenMult j))
      (g := fun j ↦ (2 * j - 1) * ((if (twoModOfOddDistinct p hp_odd).rightOdd j then 1 else 0) +
        (if (twoModOfOddDistinct p hp_odd).bottomOdd j then 1 else 0)))
    have hd_bd : (if (twoModOfOddDistinct p hp_odd).durfeeOne then 1 else 0) ≤
        2 * (twoModOfOddDistinct p hp_odd).durfee ^ 2 := by
      cases hd1 : (twoModOfOddDistinct p hp_odd).durfeeOne
      · simp
      · have hk := (((twoModOfOddDistinct p hp_odd).durfeeOne_eq_true).mp hd1).1
        simp only [↓reduceIte]; nlinarith
    have hsig_le : (twoModOfOddDistinct p hp_odd).sig2Mod ≤ n := by
      rw [(twoModOfOddDistinct p hp_odd).sig2Mod_eq_coords]; omega
    have hodd_le : oddPartCount p ≤ n := by
      rw [oddPartCount_eq_ones_card p hp_odd]
      have hc := (twoModOfOddDistinct p hp_odd).size_eq_two_mul_card_sub_ones
      have hle : (twoModOfOddDistinct p hp_odd).ones.card ≤
          (twoModOfOddDistinct p hp_odd).diagram.card :=
        Finset.card_le_card (twoModOfOddDistinct p hp_odd).ones_subset_cells
      rw [size_twoModOfOddDistinct] at hc; omega
    exact ⟨by omega, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basis2ModSigOddCount_def]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
  constructor
  · rintro ⟨⟨hp_odd, hbas⟩, heq⟩
    simp only [hp_odd, ↓reduceDIte, Prod.mk.injEq] at heq
    exact ⟨hp_odd, hbas, heq.1, heq.2⟩
  · rintro ⟨hp_odd, hbas, hsig, hodd_c⟩
    refine ⟨⟨hp_odd, hbas⟩, ?_⟩
    simp [hp_odd, hsig, hodd_c]

/-! ### Partial-Theta Collapse at $z = -1$ and Parity Theorem 12 -/

private theorem qPochhammer_zero_left {A : Type*} [CommRing A] (q : A) (n : ℕ) :
    QAnalogue.qPochhammer 0 q n = 1 := by
  simp [QAnalogue.qPochhammer_def]

/-- Collapse of the Case 2 and Case 1 Durfee summands at $z = -1$:
$\mathrm{Case2}_k(b, -1) = X^{2k^2}$ and $\mathrm{Case1}_k(b, -1) = b X^{2k^2 - 1}$. -/
theorem eq_9_11_parity_collapse (R : Type*) [CommRing R] (k : ℕ) (b : R) :
    basis2ModCase2Series R k b (-1) = (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2) ∧
      basis2ModCase1Series R k b (-1) =
        PowerSeries.C b * (PowerSeries.X : R⟦X⟧) ^ (2 * k ^ 2 - 1) := by
  have h1 : (-PowerSeries.C (-1 : R) * (PowerSeries.X : R⟦X⟧) ^ 2) = PowerSeries.X ^ 2 := by simp
  have h2 : (-PowerSeries.C (b * (1 + (-1 : R))) * (PowerSeries.X : R⟦X⟧)) = 0 := by simp
  constructor
  · unfold basis2ModCase2Series
    rw [h1, h2, qPochhammer_zero_left, mul_one, mul_assoc,
      qEvenPochhammer_mul_inv R k, mul_one]
  · unfold basis2ModCase1Series
    rw [h1, h2, qPochhammer_zero_left, mul_one, mul_assoc,
      qEvenPochhammer_mul_inv R (k - 1), mul_one]

/-- `n` is twice a square: `∃ k : ℕ, n = 2 * k ^ 2`. -/
def IsTwiceSquare (n : ℕ) : Prop :=
  ∃ k : ℕ, n = 2 * k ^ 2

theorem isTwiceSquare_iff (n : ℕ) :
    IsTwiceSquare n ↔ ∃ k : ℕ, n = 2 * k ^ 2 := by
  rfl

/-- Decidability of `IsTwiceSquare`. -/
instance instDecidableIsTwiceSquare (n : ℕ) : Decidable (IsTwiceSquare n) :=
  decidable_of_iff (∃ k : Fin (n + 1), n = 2 * k.1 ^ 2) <| by
    rw [isTwiceSquare_iff]
    exact ⟨fun ⟨k, h⟩ ↦ ⟨k.1, h⟩,
      fun ⟨k, h⟩ ↦ ⟨⟨k, by nlinarith⟩, h⟩⟩

/-- `n` is of the form $2k^2 - 1$ over $\mathbb{Z}$ for some $k \in \mathbb{N}$:
`(n : ℤ) = 2 * (k : ℤ) ^ 2 - 1` (equivalently `1 ≤ k ∧ n = 2 * k ^ 2 - 1`). -/
def IsTwiceSquareSubOne (n : ℕ) : Prop :=
  ∃ k : ℕ, (n : ℤ) = 2 * (k : ℤ) ^ 2 - 1

theorem isTwiceSquareSubOne_iff (n : ℕ) :
    IsTwiceSquareSubOne n ↔ ∃ k : ℕ, (n : ℤ) = 2 * (k : ℤ) ^ 2 - 1 := by
  rfl

theorem isTwiceSquareSubOne_iff_nat (n : ℕ) :
    IsTwiceSquareSubOne n ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 * k ^ 2 - 1 := by
  rw [isTwiceSquareSubOne_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      cases k with
      | zero => simp at hk
      | succ m => omega
    have h2 : 1 ≤ 2 * k ^ 2 := by nlinarith
    have hk' : (n : ℤ) = ((2 * k ^ 2 - 1 : ℕ) : ℤ) := by
      push_cast [h2]
      exact hk
    exact ⟨k, hk1, Int.ofNat.inj hk'⟩
  · rintro ⟨k, hk1, rfl⟩
    have h2 : 1 ≤ 2 * k ^ 2 := by nlinarith
    exact ⟨k, by push_cast [h2]; rfl⟩

/-- Decidability of `IsTwiceSquareSubOne`. -/
instance instDecidableIsTwiceSquareSubOne (n : ℕ) : Decidable (IsTwiceSquareSubOne n) :=
  decidable_of_iff (∃ k : Fin (n + 1), 1 ≤ k.1 ∧ n = 2 * k.1 ^ 2 - 1) <| by
    rw [isTwiceSquareSubOne_iff_nat]
    refine ⟨fun ⟨k, hk1, h⟩ ↦ ⟨k.1, hk1, h⟩, fun ⟨k, hk1, h⟩ ↦ ?_⟩
    have : k + 1 ≤ 2 * k ^ 2 := by nlinarith
    exact ⟨⟨k, by omega⟩, hk1, h⟩

/-- Parity theorem for $(b, z)$-weighted basis partitions in $P_{o,d}$:
$B_e(n, b) - B_o(n, b) = 1$ if $n = 2k^2$, $b$ if $n = 2k^2 - 1$ ($k \ge 1$), and $0$ otherwise. -/
theorem theorem_12 {R : Type*} [CommRing R] (n : ℕ) (b : R) :
    basisEvenWeightPoly n b - basisOddWeightPoly n b =
      if IsTwiceSquare n then 1
      else if IsTwiceSquareSubOne n then b
      else 0 := by
  classical
  have hcol := eq_9_8_basis2Mod_refined_coeff (R := R) n b (-1)
  have hLHS : basisEvenWeightPoly n b - basisOddWeightPoly n b =
      ∑ j ∈ Finset.range (n + 1),
        ∑ i ∈ Finset.range (n + 1), (basis2ModSigOddCount n j i : R) * b ^ i * (-1) ^ j := by
    let S := (Finset.univ : Finset (Nat.Partition n)).filter fun p ↦
      ∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsBasis2Mod
    let sigP : Nat.Partition n → ℕ := fun p ↦
      if hp : IsOddDistinct p then (twoModOfOddDistinct p hp).sig2Mod else 0
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := S) (p := fun p ↦ Even (sigP p))
      (f := fun p ↦ b ^ oddPartCount p * (-1 : R) ^ sigP p)
    have hev : ∑ p ∈ S.filter (fun p ↦ Even (sigP p)),
        b ^ oddPartCount p * (-1 : R) ^ sigP p = basisEvenWeightPoly n b := by
      rw [basisEvenWeightPoly_def, Finset.filter_filter]
      have hset : (Finset.univ.filter fun p : Nat.Partition n ↦
          (∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsBasis2Mod) ∧ Even (sigP p)) =
          Finset.univ.filter fun p : Nat.Partition n ↦
            ∃ hp : IsOddDistinct p,
              (twoModOfOddDistinct p hp).IsBasis2Mod ∧
                Even (twoModOfOddDistinct p hp).sig2Mod := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sigP]
        exact ⟨fun ⟨⟨hp, hb⟩, he⟩ ↦ ⟨hp, hb, by simpa [hp] using he⟩,
          fun ⟨hp, hb, he⟩ ↦ ⟨⟨hp, hb⟩, by simpa [hp] using he⟩⟩
      rw [hset]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hp_odd, _, he⟩ := (Finset.mem_filter.mp hp).2
      have he' : Even (sigP p) := by simpa [sigP, hp_odd] using he
      rw [Even.neg_one_pow he', mul_one]
    have hod : ∑ p ∈ S.filter (fun p ↦ ¬ Even (sigP p)),
        b ^ oddPartCount p * (-1 : R) ^ sigP p = -basisOddWeightPoly n b := by
      rw [basisOddWeightPoly_def, Finset.filter_filter]
      have hset : (Finset.univ.filter fun p : Nat.Partition n ↦
          (∃ hp : IsOddDistinct p, (twoModOfOddDistinct p hp).IsBasis2Mod) ∧ ¬ Even (sigP p)) =
          Finset.univ.filter fun p : Nat.Partition n ↦
            ∃ hp : IsOddDistinct p,
              (twoModOfOddDistinct p hp).IsBasis2Mod ∧
                Odd (twoModOfOddDistinct p hp).sig2Mod := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_even_iff_odd, sigP]
        exact ⟨fun ⟨⟨hp, hb⟩, ho⟩ ↦ ⟨hp, hb, by simpa [hp] using ho⟩,
          fun ⟨hp, hb, ho⟩ ↦ ⟨⟨hp, hb⟩, by simpa [hp] using ho⟩⟩
      rw [hset, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hp_odd, _, ho⟩ := (Finset.mem_filter.mp hp).2
      have ho' : Odd (sigP p) := by simpa [sigP, hp_odd] using ho
      rw [Odd.neg_one_pow ho']; ring
    have htot : ∑ p ∈ S, b ^ oddPartCount p * (-1 : R) ^ sigP p =
        ∑ j ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.range (n + 1), (basis2ModSigOddCount n j i : R) * b ^ i * (-1) ^ j := by
      let φ : Nat.Partition n → ℕ × ℕ := fun p ↦ (sigP p, oddPartCount p)
      have hmaps : ∀ p ∈ S, φ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hp_odd, _⟩ := hp.2
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        dsimp only [φ, sigP]
        simp only [hp_odd, ↓reduceDIte]
        have hsz := (twoModOfOddDistinct p hp_odd).size_add_durfeeOne_eq_coords
        rw [size_twoModOfOddDistinct] at hsz
        have hE : ((Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee).filter
            fun j ↦ 0 < (twoModOfOddDistinct p hp_odd).bottomEvenMult j).card ≤
            ∑ j ∈ Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee,
              2 * j * ((twoModOfOddDistinct p hp_odd).rightEvenMult j +
                (twoModOfOddDistinct p hp_odd).bottomEvenMult j) := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          by_cases hp' : 0 < (twoModOfOddDistinct p hp_odd).bottomEvenMult j
          · simp only [hp', ↓reduceIte]; nlinarith
          · simp [hp']
        have hO : ((Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee).filter
            fun j ↦ (twoModOfOddDistinct p hp_odd).bottomOdd j = true).card ≤
            ∑ j ∈ Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee,
              (2 * j - 1) * ((if (twoModOfOddDistinct p hp_odd).rightOdd j then 1 else 0) +
                (if (twoModOfOddDistinct p hp_odd).bottomOdd j then 1 else 0)) := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          by_cases ho : (twoModOfOddDistinct p hp_odd).bottomOdd j = true
          · simp only [ho, ↓reduceIte]; exact Nat.mul_pos (by omega) (by omega)
          · simp [ho]
        have hsum := Finset.sum_add_distrib
          (s := Finset.Icc 1 (twoModOfOddDistinct p hp_odd).durfee)
          (f := fun j ↦ 2 * j * ((twoModOfOddDistinct p hp_odd).rightEvenMult j +
            (twoModOfOddDistinct p hp_odd).bottomEvenMult j))
          (g := fun j ↦ (2 * j - 1) *
            ((if (twoModOfOddDistinct p hp_odd).rightOdd j then 1 else 0) +
            (if (twoModOfOddDistinct p hp_odd).bottomOdd j then 1 else 0)))
        have hd_bd : (if (twoModOfOddDistinct p hp_odd).durfeeOne then 1 else 0) ≤
            2 * (twoModOfOddDistinct p hp_odd).durfee ^ 2 := by
          cases hd1 : (twoModOfOddDistinct p hp_odd).durfeeOne
          · simp
          · have hk := (((twoModOfOddDistinct p hp_odd).durfeeOne_eq_true).mp hd1).1
            simp only [↓reduceIte]; nlinarith
        have hsig_le : (twoModOfOddDistinct p hp_odd).sig2Mod ≤ n := by
          rw [(twoModOfOddDistinct p hp_odd).sig2Mod_eq_coords]; omega
        have hodd_le : oddPartCount p ≤ n := by
          rw [oddPartCount_eq_ones_card p hp_odd]
          have hc := (twoModOfOddDistinct p hp_odd).size_eq_two_mul_card_sub_ones
          have hle : (twoModOfOddDistinct p hp_odd).ones.card ≤
              (twoModOfOddDistinct p hp_odd).diagram.card :=
            Finset.card_le_card (twoModOfOddDistinct p hp_odd).ones_subset_cells
          rw [size_twoModOfOddDistinct] at hc; omega
        exact ⟨by omega, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : ∑ p ∈ S.filter (fun p ↦ φ p = (j, i)), b ^ oddPartCount p * (-1 : R) ^ sigP p =
          ∑ _p ∈ S.filter (fun p ↦ φ p = (j, i)), (b ^ i * (-1 : R) ^ j) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have he := (Finset.mem_filter.mp hp).2
        have he1 : sigP p = j := congrArg Prod.fst he
        have he2 : oddPartCount p = i := congrArg Prod.snd he
        rw [he1, he2]
      have hset_eq : S.filter (fun p ↦ φ p = (j, i)) =
          Finset.univ.filter (fun p : Nat.Partition n ↦
            ∃ hp : IsOddDistinct p,
              (twoModOfOddDistinct p hp).IsBasis2Mod ∧
                (twoModOfOddDistinct p hp).sig2Mod = j ∧
                oddPartCount p = i) := by
        ext p
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, φ, sigP, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hp_odd, hbas⟩, hsig, hodd_c⟩
          simp only [hp_odd, ↓reduceDIte] at hsig
          exact ⟨hp_odd, hbas, hsig, hodd_c⟩
        · rintro ⟨hp_odd, hbas, hsig, hodd_c⟩
          refine ⟨⟨hp_odd, hbas⟩, ?_, hodd_c⟩
          simp [hp_odd, hsig]
      rw [hc, Finset.sum_const, nsmul_eq_mul, hset_eq, ← mul_assoc, ← basis2ModSigOddCount_def]
    rw [hev, hod] at hsplit
    calc basisEvenWeightPoly n b - basisOddWeightPoly n b
        = basisEvenWeightPoly n b + -basisOddWeightPoly n b := sub_eq_add_neg _ _
      _ = ∑ p ∈ S, b ^ oddPartCount p * (-1 : R) ^ sigP p := hsplit
      _ = _ := htot
  rw [hLHS, hcol]
  have hc2 : ∀ k : ℕ, (basis2ModCase2Series R k b (-1)).coeff n =
      if n = 2 * k ^ 2 then 1 else 0 := fun k ↦ by
    rw [(eq_9_11_parity_collapse R k b).1, PowerSeries.coeff_X_pow]
  have hc1 : ∀ k : ℕ, (basis2ModCase1Series R k b (-1)).coeff n =
      if n = 2 * k ^ 2 - 1 then b else 0 := fun k ↦ by
    rw [(eq_9_11_parity_collapse R k b).2, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hc2, hc1]
  by_cases h2k : IsTwiceSquare n
  · simp only [h2k, ↓reduceIte]
    obtain ⟨k₀, rfl⟩ := (isTwiceSquare_iff n).mp h2k
    have hk₀_mem : k₀ ∈ Finset.range (2 * k₀ ^ 2 + 1) :=
      Finset.mem_range.mpr (by nlinarith)
    have hs1 : (∑ k ∈ Finset.range (2 * k₀ ^ 2 + 1),
        if 2 * k₀ ^ 2 = 2 * k ^ 2 then (1 : R) else 0) = 1 := by
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hne; have : 2 * k₀ ^ 2 ≠ 2 * k ^ 2 := fun h ↦ hne (by nlinarith)
        simp [this]
      · intro hnot; exact absurd hk₀_mem hnot
    have hs2 : (∑ k ∈ Finset.Icc 1 (2 * k₀ ^ 2),
        if 2 * k₀ ^ 2 = 2 * k ^ 2 - 1 then b else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      rw [Finset.mem_Icc] at hk
      have : 1 ≤ 2 * k ^ 2 := by nlinarith
      have hne : 2 * k₀ ^ 2 ≠ 2 * k ^ 2 - 1 := by omega
      simp [hne]
    rw [hs1, hs2, add_zero]
  · simp only [h2k, ↓reduceIte]
    have hs1 : (∑ k ∈ Finset.range (n + 1), if n = 2 * k ^ 2 then (1 : R) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      have hne : n ≠ 2 * k ^ 2 := fun h ↦ h2k ((isTwiceSquare_iff n).mpr ⟨k, h⟩)
      simp [hne]
    rw [hs1, zero_add]
    by_cases h2k1 : IsTwiceSquareSubOne n
    · simp only [h2k1, ↓reduceIte]
      obtain ⟨k₀, hk₀1, rfl⟩ := (isTwiceSquareSubOne_iff_nat n).mp h2k1
      have hk₀_mem : k₀ ∈ Finset.Icc 1 (2 * k₀ ^ 2 - 1) := by
        have : k₀ + 1 ≤ 2 * k₀ ^ 2 := by nlinarith
        exact Finset.mem_Icc.mpr ⟨hk₀1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k hk hne
        rw [Finset.mem_Icc] at hk
        have h1 : 1 ≤ 2 * k₀ ^ 2 := by nlinarith
        have h2 : 1 ≤ 2 * k ^ 2 := by nlinarith
        have hne' : 2 * k₀ ^ 2 - 1 ≠ 2 * k ^ 2 - 1 :=
          fun he ↦ hne (Nat.pow_left_injective (by decide : 2 ≠ 0) (by omega : k ^ 2 = k₀ ^ 2))
        simp [hne']
      · intro hnot; exact absurd hk₀_mem hnot
    · simp only [h2k1, ↓reduceIte]
      apply Finset.sum_eq_zero; intro k hk
      rw [Finset.mem_Icc] at hk
      have hne : n ≠ 2 * k ^ 2 - 1 :=
        fun h ↦ h2k1 ((isTwiceSquareSubOne_iff_nat n).mpr ⟨k, hk.1, h⟩)
      simp [hne]


end Papers.arxiv_2507_14734
