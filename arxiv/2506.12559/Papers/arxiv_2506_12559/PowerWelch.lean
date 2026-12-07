module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu, Qi Wang, "On the
   cross-correlation properties of large-size families of Costas arrays", arXiv:2506.12559,
   https://arxiv.org/abs/2506.12559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu and Qi Wang,
"On the cross-correlation properties of large-size families of Costas arrays",
arXiv:2506.12559 (v2), https://arxiv.org/abs/2506.12559.
Original paper copyright (c) 2025 Runfeng Liu and Qi Wang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12559.CharacterBounds

/-!
# Cross-Correlation Bounds for $\mathcal{P}_p$, $\mathcal{PW}_p$, and $\mathcal{PW}_p^l$

This module formalizes Section 4 (`\label{sec-pwp}`) of Runfeng Liu and Qi Wang, *On the
cross-correlation properties of large-size families of Costas arrays* (`arXiv:2506.12559v2`,
`fca-rev.tex`):
* Construction 7 & Lemma 5 (`powerExpWelchFamily`, `disjoint_expWelchFamily_powerPermFamily`,
  `card_powerExpWelchFamily`): the union family $\mathcal{PW}_p = \mathcal{W}_p \cup \mathcal{P}_p$,
  disjointness $\mathcal{W}_p \cap \mathcal{P}_p = \emptyset$, and cardinality $2\phi(p - 1) - 1$.
* Equation (6) & Theorem 2 (`crossCorr_powerPerm_zero_le`,
  `maxCrossCorr_powerPermFamily_zero_ne_zero_le`): upper bound $\frac{1}{2} + \sqrt{p - 1}$ on the
  cross-correlation of power permutations $\mathcal{P}_p$ at $u = 0, v \ne 0$.
* Equation (9) & Lemma 6 (`\label{lem_PWp}`, `crossCorr_powerPerm_expWelchPerm_zero_lt`): reduction
  of cross-correlation between a power permutation and an exponential Welch Costas array at $v = 0$
  to fixed points of a shifted exponential Welch Costas array, yielding the Cilleruelo bound
  $(p - 1)^{1/2} + (p - 1)^{1/4} + \frac{1}{2}$.
* Theorem 3 (`\label{thm_PWp}`, `maxCrossCorrAtV_powerExpWelchFamily_zero_le_of_isSafePrime`,
  `maxCrossCorrAtV_powerExpWelchFamily_zero_eq_of_not_isSafePrime`): maximal cross-correlation of
  $\mathcal{PW}_p$ at $v = 0$ for safe primes and non-safe primes.
* Construction 8 & Theorem 4 (`powerLogWelchFamily`, `powerLogWelchFamily_eq_image_inv`,
  `card_powerLogWelchFamily`, `maxCrossCorrAtU_powerLogWelchFamily_zero_le_of_isSafePrime`,
  `maxCrossCorrAtU_powerLogWelchFamily_zero_eq_of_not_isSafePrime`): the transpose union family
  $\mathcal{PW}_p^l = \mathcal{W}_p^l \cup \mathcal{P}_p$ of size $2\phi(p - 1) - 1$ and its maximal
  cross-correlation at $u = 0$.

## Main declarations

* `Papers.«arxiv-2506.12559».powerExpWelchFamily`
* `Papers.«arxiv-2506.12559».disjoint_expWelchFamily_powerPermFamily`
* `Papers.«arxiv-2506.12559».card_powerExpWelchFamily`
* `Papers.«arxiv-2506.12559».crossCorr_powerPerm_zero_le`
* `Papers.«arxiv-2506.12559».maxCrossCorr_powerPermFamily_zero_ne_zero_le`
* `Papers.«arxiv-2506.12559».crossCorr_powerPerm_expWelchPerm_zero_lt`
* `Papers.«arxiv-2506.12559».maxCrossCorrAtV_powerExpWelchFamily_zero_le_of_isSafePrime`
* `Papers.«arxiv-2506.12559».maxCrossCorrAtV_powerExpWelchFamily_zero_eq_of_not_isSafePrime`
* `Papers.«arxiv-2506.12559».powerLogWelchFamily`
* `Papers.«arxiv-2506.12559».card_powerLogWelchFamily`
* `Papers.«arxiv-2506.12559».maxCrossCorrAtU_powerLogWelchFamily_zero_le_of_isSafePrime`
* `Papers.«arxiv-2506.12559».maxCrossCorrAtU_powerLogWelchFamily_zero_eq_of_not_isSafePrime`

## Source correspondence

Section `\label{sec-pwp}` of `fca-rev.tex` (`arXiv:2506.12559v2`):
* Construction 7 (lines 537–543): `powerExpWelchFamily`, `card_powerExpWelchFamily`.
* Lemma 5 (lines 546–560): `expWelchPerm_zero_ne_powerPerm`,
  `disjoint_expWelchFamily_powerPermFamily`.
* Equation (6) & Theorem 2 (lines 606–635): `crossCorr_powerPerm_zero_le`,
  `maxCrossCorr_powerPermFamily_zero_ne_zero_le`.
* Equation (9) & Lemma 6 (`\label{lem_PWp}`, lines 641–682):
  `crossCorr_powerPerm_expWelchPerm_zero_lt`, `crossCorr_expWelchPerm_powerPerm_zero_lt`.
* Theorem 3 (`\label{thm_PWp}`, lines 685–740):
  `maxCrossCorrAtV_powerExpWelchFamily_zero_le_of_isSafePrime`,
  `maxCrossCorrAtV_powerExpWelchFamily_zero_eq_of_not_isSafePrime`.
* Construction 8 & Theorem 4 (lines 744–760): `powerLogWelchFamily`,
  `powerLogWelchFamily_eq_image_inv`, `card_powerLogWelchFamily`,
  `maxCrossCorrAtU_powerLogWelchFamily_zero_le_of_isSafePrime`,
  `maxCrossCorrAtU_powerLogWelchFamily_zero_eq_of_not_isSafePrime`.
-/

@[expose] public section

namespace Papers.arxiv_2506_12559

open Finset

attribute [local instance 10] Classical.decEq Classical.propDecidable

/-! ### 1. Construction 7 ($\mathcal{PW}_p$) and Lemma 5
($\mathcal{W}_p \cap \mathcal{P}_p = \emptyset$) -/

section Construction7AndLemma5

/-- For any prime `p ≥ 5`, no exponential Welch Costas permutation `expWelchPerm hα 0` coincides
with a power permutation `powerPerm d hdc`. -/
theorem expWelchPerm_zero_ne_powerPerm {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {α : ZMod p} (hα : IsPrimitiveElement α) {d : ℕ} (hdc : Nat.Coprime d (p - 1)) :
    expWelchPerm hα 0 ≠ powerPerm d hdc := by
  intro heq
  let j₁ : Fin (p - 1) := ⟨1, by omega⟩
  let j₂ : Fin (p - 1) := ⟨2, by omega⟩
  have h1 : (((expWelchPerm hα 0 j₁ : ℕ) + 1 : ℕ) : ZMod p) =
      (((powerPerm d hdc j₁ : ℕ) + 1 : ℕ) : ZMod p) := by
    rw [heq]
  have h2 : (((expWelchPerm hα 0 j₂ : ℕ) + 1 : ℕ) : ZMod p) =
      (((powerPerm d hdc j₂ : ℕ) + 1 : ℕ) : ZMod p) := by
    rw [heq]
  rw [natCast_val_expWelchPerm_add_one hα 0 j₁, natCast_val_powerPerm_add_one hdc j₁] at h1
  rw [natCast_val_expWelchPerm_add_one hα 0 j₂, natCast_val_powerPerm_add_one hdc j₂] at h2
  have h1' : α = (2 : ZMod p) ^ d := by
    simpa [j₁, show (1 : ZMod p) + 1 = 2 by ring] using h1
  have h2' : α ^ 2 = (3 : ZMod p) ^ d := by
    simpa [j₂, show (2 : ZMod p) + 1 = 3 by ring] using h2
  have h43 : (4 : ZMod p) ^ d = (3 : ZMod p) ^ d := by
    calc
      (4 : ZMod p) ^ d = ((2 : ZMod p) ^ 2) ^ d := by norm_num
      _ = ((2 : ZMod p) ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = α ^ 2 := by rw [← h1']
      _ = (3 : ZMod p) ^ d := h2'
  have h4_ne0 : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by exact_mod_cast h0)
    have : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3_ne0 : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h0)
    have : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hu_pow : (Units.mk0 (4 : ZMod p) h4_ne0) ^ d = (Units.mk0 (3 : ZMod p) h3_ne0) ^ d := by
    ext; simpa using h43
  have hu_eq := (pow_bijective_of_coprime hdc).1 hu_pow
  have hval : (4 : ZMod p) = (3 : ZMod p) := congrArg Units.val hu_eq
  have h10 : (1 : ZMod p) = 0 := by linear_combination hval
  exact one_ne_zero h10

/-- **Lemma 5**: for any prime `p ≥ 5`, the exponential Welch family $\mathcal{W}_p$ and the power
permutation family $\mathcal{P}_p$ are disjoint ($\mathcal{W}_p \cap \mathcal{P}_p = \emptyset$). -/
theorem disjoint_expWelchFamily_powerPermFamily {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    Disjoint (expWelchFamily p) (powerPermFamily p) := by
  rw [Finset.disjoint_left]
  intro f hf hg
  rcases mem_expWelchFamily_iff.mp hf with ⟨α, hα, rfl⟩
  rcases mem_powerPermFamily_iff.mp hg with ⟨d, hdc, _, _, hperm⟩
  exact expWelchPerm_zero_ne_powerPerm hp hα hdc hperm.symm

/-- **Construction 7**: the union family $\mathcal{PW}_p = \mathcal{W}_p \cup \mathcal{P}_p$ of
exponential Welch Costas arrays and nontrivial power permutations of order $p - 1$. -/
noncomputable def powerExpWelchFamily (p : ℕ) [Fact p.Prime] :
    Finset (Equiv.Perm (Fin (p - 1))) :=
  expWelchFamily p ∪ powerPermFamily p

/-- Definitional equality unfolding `powerExpWelchFamily`. -/
theorem powerExpWelchFamily_def (p : ℕ) [Fact p.Prime] :
    powerExpWelchFamily p = expWelchFamily p ∪ powerPermFamily p :=
  rfl

/-- For any prime `p ≥ 5`, the family $\mathcal{PW}_p$ has cardinality
`2 * Nat.totient (p - 1) - 1`. -/
theorem card_powerExpWelchFamily (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (powerExpWelchFamily p).card = 2 * Nat.totient (p - 1) - 1 := by
  rw [powerExpWelchFamily_def,
    Finset.card_union_of_disjoint (disjoint_expWelchFamily_powerPermFamily hp),
    card_expWelchFamily p (by omega), card_powerPermFamily p hp]
  have hpos : 0 < Nat.totient (p - 1) := Nat.totient_pos.mpr (by omega)
  omega

end Construction7AndLemma5

/-! ### 2. Equation (6) and Theorem 2 (Cross-correlation of $\mathcal{P}_p$ at $u = 0, v \ne 0$) -/

section Theorem2

/-- **Theorem 2 (pairwise form)**: for any prime `p`, exponents `d₁, d₂` coprime to `p - 1`, and
nonzero vertical shift `v ≠ 0`, the cross-correlation between `powerPerm d₁ hd₁` and
`powerPerm d₂ hd₂` at shift `(0, v)` is at most `1 / 2 + Real.sqrt (p - 1)`. -/
theorem crossCorr_powerPerm_zero_le {p : ℕ} [Fact p.Prime] {d₁ d₂ : ℕ}
    (hd₁ : Nat.Coprime d₁ (p - 1)) (hd₂ : Nat.Coprime d₂ (p - 1)) {v : ℤ} (hv : v ≠ 0) :
    (crossCorr (powerPerm d₁ hd₁) (powerPerm d₂ hd₂) 0 v : ℝ) ≤
      1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hp3 : p ≤ 2
  · have hle : crossCorr (powerPerm d₁ hd₁) (powerPerm d₂ hd₂) 0 v ≤ 1 := by
      have h := crossCorr_le (powerPerm d₁ hd₁) (powerPerm d₂ hd₂) 0 v
      omega
    have hle1 : (crossCorr (powerPerm d₁ hd₁) (powerPerm d₂ hd₂) 0 v : ℝ) ≤ 1 := by
      exact_mod_cast hle
    have hp1 : ((p - 1 : ℕ) : ℝ) = 1 := by
      have : p - 1 = 1 := by omega
      exact_mod_cast this
    rw [hp1]
    have h1 : (1 : ℝ) ≤ 1 / 2 + Real.sqrt 1 := by norm_num
    exact hle1.trans h1
  · push Not at hp3
    by_cases hv_abs : p - 1 ≤ v.natAbs
    · rw [crossCorr_eq_zero_of_le_natAbs_right _ _ 0 hv_abs, Nat.cast_zero]
      positivity
    · have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.coprime_zero_left] at hd₁; omega
      have hd₂_pos : 0 < d₂ := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.coprime_zero_left] at hd₂; omega
      have hgcd : Nat.gcd (Nat.gcd d₂ d₁) (p - 1) = 1 := by
        rw [Nat.gcd_assoc, hd₁.gcd_eq_one, Nat.gcd_one_right]
      have ha : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hv_zmod : (-(v : ZMod p)) ≠ 0 := by
        rw [neg_ne_zero]
        intro hv0
        have hdvd : (p : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv0
        have hdvd_nat : p ∣ v.natAbs := Int.natCast_dvd.mp hdvd
        have hle : p ≤ v.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) hdvd_nat
        omega
      rw [crossCorr_eq_card_filter]
      let S := (Finset.univ : Finset (Fin (p - 1))).filter fun i : Fin (p - 1) ↦
        ∃ j : Fin (p - 1), (j : ℤ) = (i : ℤ) + 0 ∧
          (powerPerm d₂ hd₂ j : ℤ) = (powerPerm d₁ hd₁ i : ℤ) + v
      let R := (Finset.univ : Finset (ZMod p)).filter fun x : ZMod p ↦
        x ^ d₂ + (-1 : ZMod p) * x ^ d₁ + (-(v : ZMod p)) = 0
      have hmaps : Set.MapsTo (fun i : Fin (p - 1) ↦ ((i : ℕ) + 1 : ZMod p))
          (S : Set (Fin (p - 1))) (R : Set (ZMod p)) := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj, hgf⟩
        have hji : j = i := Fin.ext (by omega)
        subst hji
        have hcast_eq : (((powerPerm d₂ hd₂ j : ℕ) + 1 : ℕ) : ZMod p) =
            (((powerPerm d₁ hd₁ j : ℕ) + 1 : ℕ) : ZMod p) + (v : ZMod p) := by
          have hZ : (((powerPerm d₂ hd₂ j : ℕ) + 1 : ℕ) : ℤ) =
              (((powerPerm d₁ hd₁ j : ℕ) + 1 : ℕ) : ℤ) + v := by
            push_cast; omega
          have h := congrArg (Int.cast : ℤ → ZMod p) hZ
          simpa only [Int.cast_add, Int.cast_natCast] using h
        rw [natCast_val_powerPerm_add_one hd₂ j, natCast_val_powerPerm_add_one hd₁ j] at hcast_eq
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        linear_combination hcast_eq
      have hinj : (S : Set (Fin (p - 1))).InjOn
          (fun i : Fin (p - 1) ↦ ((i : ℕ) + 1 : ZMod p)) := by
        intro i₁ _ i₂ _ h
        have hu : finEquivZModUnits p i₁ = finEquivZModUnits p i₂ := by
          ext; exact h
        exact (finEquivZModUnits p).injective hu
      have hle_R : S.card ≤ R.card := Finset.card_le_card_of_injOn _ hmaps hinj
      exact (Nat.cast_le.mpr hle_R).trans
        (card_roots_trinomial_le_of_gcd_eq_one p hd₂_pos hd₁_pos hgcd ha hv_zmod)

/-- **Theorem 2 (family maximum form)**: for any prime `p` and any nonzero vertical shift `v ≠ 0`,
the maximal cross-correlation of $\mathcal{P}_p$ at shift `(0, v)` is at most
`1 / 2 + Real.sqrt (p - 1)`. -/
theorem maxCrossCorr_powerPermFamily_zero_ne_zero_le (p : ℕ) [Fact p.Prime] :
    ((((Finset.Ioo (-(p - 1 : ℤ)) (p - 1 : ℤ)).erase 0).sup (fun v ↦
        (powerPermFamily p ×ˢ powerPermFamily p).sup fun fg ↦
          crossCorr fg.1 fg.2 0 v) : ℕ) : ℝ) ≤
      1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ) := by
  have hle_nat :
      ((Finset.Ioo (-(p - 1 : ℤ)) (p - 1 : ℤ)).erase 0).sup (fun v ↦
        (powerPermFamily p ×ˢ powerPermFamily p).sup fun fg ↦
          crossCorr fg.1 fg.2 0 v) ≤
      Nat.floor (1 / 2 + Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
    refine Finset.sup_le fun v hv ↦ Finset.sup_le fun fg hfg ↦ ?_
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    rcases mem_powerPermFamily_iff.mp (Finset.mem_product.mp hfg).1 with ⟨d₁, hd₁, _, _, hfg1⟩
    rcases mem_powerPermFamily_iff.mp (Finset.mem_product.mp hfg).2 with ⟨d₂, hd₂, _, _, hfg2⟩
    rw [← hfg1, ← hfg2]
    exact Nat.le_floor (crossCorr_powerPerm_zero_le hd₁ hd₂ hv0)
  exact (Nat.cast_le.mpr hle_nat).trans (Nat.floor_le (by positivity))

end Theorem2

/-! ### 3. Equation (9) and Lemma 6 (`\label{lem_PWp}`) -/

section Lemma6

/-- **Lemma 6 (`\label{lem_PWp}`)**: for any prime `p`, primitive element `α` of `ZMod p`,
exponent `d` coprime to `p - 1`, and horizontal shift `u : ℤ`, the cross-correlation between
`powerPerm d hd` and `expWelchPerm hα 0` at shift `(u, 0)` is strictly less than
`(p - 1) ^ (1 / 2) + (p - 1) ^ (1 / 4) + 1 / 2`. -/
theorem crossCorr_powerPerm_expWelchPerm_zero_lt {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) {d : ℕ} (hd : Nat.Coprime d (p - 1)) (u : ℤ) :
    (crossCorr (powerPerm d hd) (expWelchPerm hα 0) u 0 : ℝ) <
      ((p - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) + ((p - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_pos : 1 ≤ p - 1 := by omega
  have : NeZero (p - 1) := ⟨by omega⟩
  let u_inv : (ZMod (p - 1))ˣ := (ZMod.unitOfCoprime d hd)⁻¹
  let e : ℕ := (u_inv : ZMod (p - 1)).val
  have he : Nat.Coprime e (p - 1) := ZMod.val_coe_unit_coprime u_inv
  have hde : d * e ≡ 1 [MOD p - 1] := by
    have hmul : ((d : ZMod (p - 1)) * (e : ZMod (p - 1))) = 1 := by
      dsimp [e, u_inv]
      rw [ZMod.natCast_zmod_val]
      exact Units.mul_inv (ZMod.unitOfCoprime d hd)
    have hcast : (((d * e : ℕ) : ZMod (p - 1))) = ((1 : ℕ) : ZMod (p - 1)) := by
      simpa using hmul
    exact (ZMod.natCast_eq_natCast_iff (d * e) 1 (p - 1)).mp hcast
  let β : ZMod p := α ^ e
  have hβ : IsPrimitiveElement β := hα.pow he
  rw [crossCorr_eq_card_filter]
  let S := (Finset.univ : Finset (Fin (p - 1))).filter fun i : Fin (p - 1) ↦
    ∃ j : Fin (p - 1), (j : ℤ) = (i : ℤ) + u ∧
      (expWelchPerm hα 0 j : ℤ) = (powerPerm d hd i : ℤ) + 0
  have hmaps : Set.MapsTo (fun i : Fin (p - 1) ↦ ((i : ℕ) + 1 : ℤ))
      (S : Set (Fin (p - 1))) (fixedPoints (expWelchPerm hβ u) : Set ℤ) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj, hgf⟩
    have hval : (((expWelchPerm hα 0 j : ℕ) + 1 : ℕ) : ZMod p) =
        (((powerPerm d hd i : ℕ) + 1 : ℕ) : ZMod p) := by
      have hnat : (expWelchPerm hα 0 j : ℕ) + 1 = (powerPerm d hd i : ℕ) + 1 := by omega
      exact congrArg Nat.cast hnat
    rw [natCast_val_expWelchPerm_add_one hα 0 j, natCast_val_powerPerm_add_one hd i] at hval
    simp only [add_zero] at hval
    let ux : (ZMod p)ˣ := finEquivZModUnits p i
    have hux_ord : orderOf ux ∣ p - 1 := by
      rw [← ZMod.card_units p]; exact orderOf_dvd_card
    have hux_pow : ux ^ (d * e) = ux ^ 1 := by
      rw [pow_inj_mod]
      exact hde.of_dvd hux_ord
    have hx_de : (((i : ℕ) + 1 : ZMod p) ^ d) ^ e = ((i : ℕ) + 1 : ZMod p) := by
      rw [← pow_mul]
      simpa [ux] using congrArg (Units.val : (ZMod p)ˣ → ZMod p) hux_pow
    have hpow_e : (((i : ℕ) + 1 : ZMod p) ^ d) ^ e = (α ^ ((j : ℕ) : ℤ)) ^ e :=
      congrArg (fun z : ZMod p ↦ z ^ e) hval.symm
    rw [hx_de, ← zpow_natCast _ e, ← zpow_mul, mul_comm ((j : ℕ) : ℤ) (e : ℤ),
      zpow_mul, zpow_natCast α e, hj] at hpow_e
    have hfix : expWelchPerm hβ u i = i :=
      (expWelchPerm_eq_iff hβ u i i).mpr (by simpa [β] using hpow_e)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfix⟩, rfl⟩)
  have hinj : (S : Set (Fin (p - 1))).InjOn (fun i : Fin (p - 1) ↦ ((i : ℕ) + 1 : ℤ)) := by
    intro i₁ _ i₂ _ h
    dsimp only at h
    exact Fin.ext (by omega)
  have hle_fix : S.card ≤ (fixedPoints (expWelchPerm hβ u)).card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  exact (Nat.cast_le.mpr hle_fix).trans_lt
    ((isCostas_expWelchPerm hβ u).card_fixedPoints_lt hp1_pos)

/-- Symmetric form of Lemma 6 (`\label{lem_PWp}`) with `expWelchPerm hα 0` as the first argument
and `powerPerm d hd` as the second argument. -/
theorem crossCorr_expWelchPerm_powerPerm_zero_lt {p : ℕ} [Fact p.Prime] {α : ZMod p}
    (hα : IsPrimitiveElement α) {d : ℕ} (hd : Nat.Coprime d (p - 1)) (u : ℤ) :
    (crossCorr (expWelchPerm hα 0) (powerPerm d hd) u 0 : ℝ) <
      ((p - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) + ((p - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 := by
  rw [crossCorr_comm, neg_zero]
  exact crossCorr_powerPerm_expWelchPerm_zero_lt hα hd (-u)

end Lemma6

/-! ### 4. Case (ii) bounds for $\mathcal{P}_p$ at $v = 0$ and Theorem 3 (`\label{thm_PWp}`) -/

section Theorem3

/-- For any distinct `f, g ∈ powerPermFamily p` (`p ≥ 5`), their cross-correlation at `(0, 0)` is
at most `(p - 1) / minPrimeDivHalfPred p`. -/
theorem crossCorr_powerPermFamily_zero_zero_le {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {f g : Equiv.Perm (Fin (p - 1))} (hf : f ∈ powerPermFamily p) (hg : g ∈ powerPermFamily p)
    (hfg : f ≠ g) :
    crossCorr f g 0 0 ≤ (p - 1) / minPrimeDivHalfPred p := by
  rcases mem_powerPermFamily_iff.mp hf with ⟨d₁, hd₁, _, hd₁_lt, rfl⟩
  rcases mem_powerPermFamily_iff.mp hg with ⟨d₂, hd₂, _, hd₂_lt, rfl⟩
  have : NeZero (p - 1) := ⟨by omega⟩
  let u₂_inv : (ZMod (p - 1))ˣ := (ZMod.unitOfCoprime d₂ hd₂)⁻¹
  let u₁ : (ZMod (p - 1))ˣ := ZMod.unitOfCoprime d₁ hd₁
  let ur : (ZMod (p - 1))ˣ := u₁ * u₂_inv
  let r : ℕ := (ur : ZMod (p - 1)).val
  have hr_lt : r < p - 1 := ZMod.val_lt _
  have hrc : Nat.Coprime r (p - 1) := ZMod.val_coe_unit_coprime ur
  have hr_ne0 : r ≠ 0 := fun h0 ↦ by rw [h0, Nat.coprime_zero_left] at hrc; omega
  have hr_ne1 : r ≠ 1 := fun h1 ↦ by
    have hur1 : ur = 1 := by
      ext
      have : (r : ZMod (p - 1)) = (1 : ZMod (p - 1)) := by rw [h1, Nat.cast_one]
      rwa [ZMod.natCast_zmod_val] at this
    have hu12 : u₁ = ZMod.unitOfCoprime d₂ hd₂ := by
      calc
        u₁ = ur * ZMod.unitOfCoprime d₂ hd₂ := by
          dsimp [ur, u₂_inv]; rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = ZMod.unitOfCoprime d₂ hd₂ := by rw [hur1, one_mul]
    have hd_mod : (d₁ : ZMod (p - 1)) = (d₂ : ZMod (p - 1)) := congrArg Units.val hu12
    have hd_eq : d₁ = d₂ := by
      have h1 := congrArg ZMod.val hd_mod
      rwa [ZMod.val_natCast_of_lt hd₁_lt, ZMod.val_natCast_of_lt hd₂_lt] at h1
    subst hd_eq
    exact hfg rfl
  have hr1 : 1 < r := by omega
  have hr_d2 : d₂ * r ≡ d₁ [MOD p - 1] := by
    have hur_eq : ZMod.unitOfCoprime d₂ hd₂ * ur = u₁ := by
      dsimp [ur, u₂_inv]
      rw [mul_left_comm, mul_inv_cancel, mul_one]
    have hmul : ((d₂ : ZMod (p - 1)) * (r : ZMod (p - 1))) = (d₁ : ZMod (p - 1)) := by
      dsimp [r]
      rw [ZMod.natCast_zmod_val]
      exact congrArg Units.val hur_eq
    have hcast : (((d₂ * r : ℕ) : ZMod (p - 1))) = ((d₁ : ℕ) : ZMod (p - 1)) := by
      simpa using hmul
    exact (ZMod.natCast_eq_natCast_iff (d₂ * r) d₁ (p - 1)).mp hcast
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g₀ : orderOf g₀ = p - 1 := by
    rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card,
      ← orderOf_eq_card_of_forall_mem_zpowers hg₀]
  have hα_prim : IsPrimitiveElement (g₀ : ZMod p) := by
    rw [isPrimitiveElement_iff, orderOf_units]; exact hord_g₀
  let e : Fin (p - 1) ≃ (ZMod p)ˣ :=
    Equiv.ofBijective _ (isPrimitiveElement_pow_bijective hα_prim)
  let dlog : (ZMod p)ˣ ≃ Fin (p - 1) := e.symm
  have hdlog_spec : ∀ u : (ZMod p)ˣ, g₀ ^ (dlog u : ℕ) = u := fun u ↦ by
    have h : e (dlog u) = u := e.apply_symm_apply u
    have he_j : e (dlog u) = g₀ ^ (dlog u : ℕ) := by ext; rfl
    rw [← he_j, h]
  rw [crossCorr_eq_card_filter]
  let S := (Finset.univ : Finset (Fin (p - 1))).filter fun i : Fin (p - 1) ↦
    ∃ j : Fin (p - 1), (j : ℤ) = (i : ℤ) + 0 ∧
      (powerPerm d₂ hd₂ j : ℤ) = (powerPerm d₁ hd₁ i : ℤ) + 0
  have hmaps : Set.MapsTo (fun i : Fin (p - 1) ↦ (dlog (finEquivZModUnits p i) : ℕ))
      (S : Set (Fin (p - 1)))
      (((Finset.range (p - 1)).filter fun k ↦ (r - 1) * k ≡ 0 [MOD p - 1]) : Set ℕ) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj, hgf⟩
    have hji : j = i := Fin.ext (by omega)
    subst hji
    have hval : (((powerPerm d₂ hd₂ j : ℕ) + 1 : ℕ) : ZMod p) =
        (((powerPerm d₁ hd₁ j : ℕ) + 1 : ℕ) : ZMod p) := by
      have hnat : (powerPerm d₂ hd₂ j : ℕ) + 1 = (powerPerm d₁ hd₁ j : ℕ) + 1 := by omega
      exact congrArg Nat.cast hnat
    rw [natCast_val_powerPerm_add_one hd₂ j, natCast_val_powerPerm_add_one hd₁ j] at hval
    let ux := finEquivZModUnits p j
    have hux_eq : ux ^ d₂ = ux ^ d₁ := by ext; simpa [ux] using hval
    have hux_ord : orderOf ux ∣ p - 1 := by
      rw [← ZMod.card_units p]; exact orderOf_dvd_card
    have hux_r : (ux ^ d₂) ^ r = ux ^ d₂ := by
      rw [← pow_mul, (pow_inj_mod.mpr (hr_d2.of_dvd hux_ord)), hux_eq]
    have hbij_d2 := (pow_bijective_of_coprime hd₂).1
    have hux_pow_r : ux ^ r = ux ^ 1 := by
      apply hbij_d2
      dsimp only
      rw [← pow_mul, mul_comm r d₂, pow_mul, pow_one, hux_r]
    let k := (dlog ux : ℕ)
    have hgk : (g₀ ^ k) ^ r = (g₀ ^ k) ^ 1 := by
      simpa [k, hdlog_spec ux] using hux_pow_r
    rw [← pow_mul, ← pow_mul, pow_inj_mod, hord_g₀, mul_comm k r] at hgk
    have hsub : (r - 1) * k + 1 * k = r * k := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have hgk' : r * k ≡ 1 * k [MOD p - 1] := by
      rw [mul_comm 1 k]; exact hgk
    have hmod0 : (r - 1) * k + 1 * k ≡ 0 + 1 * k [MOD p - 1] := by
      rw [hsub, zero_add]; exact hgk'
    have hmod : (r - 1) * k ≡ 0 [MOD p - 1] := Nat.ModEq.add_right_cancel' (1 * k) hmod0
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (dlog ux).isLt, hmod⟩)
  have hinj : (S : Set (Fin (p - 1))).InjOn
      (fun i : Fin (p - 1) ↦ (dlog (finEquivZModUnits p i) : ℕ)) := by
    intro i₁ _ i₂ _ h
    exact (finEquivZModUnits p).injective (dlog.injective (Fin.ext h))
  have hle1 : S.card ≤
      ((Finset.range (p - 1)).filter fun k ↦ (r - 1) * k ≡ 0 [MOD p - 1]).card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  exact hle1.trans ((card_filter_mul_modEq_le (by omega) (r - 1) 0).trans
    (gcd_sub_one_le_div_minPrimeDivHalfPred hp hr1 hr_lt hrc))

/-- **Ardalani (2023, Theorem 5.9)**: for any distinct `f, g ∈ powerPermFamily p` (`p ≥ 5`) and
nonzero horizontal shift `u ≠ 0`,
`(crossCorr f g u 0 : ℝ) ≤ 1 + (1 - 2 / (p - 1)) * Real.sqrt p`, and hence
`(crossCorr f g u 0 : ℝ) ≤ ((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) * (1 + Real.sqrt p)`. -/
theorem crossCorr_powerPermFamily_ne_zero_zero_le {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {f g : Equiv.Perm (Fin (p - 1))} (hf : f ∈ powerPermFamily p) (hg : g ∈ powerPermFamily p)
    (hfg : f ≠ g) {u : ℤ} (hu : u ≠ 0) :
    (crossCorr f g u 0 : ℝ) ≤
      1 + (1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) := by
  by_cases hu_abs : p - 1 ≤ u.natAbs
  · rw [crossCorr_eq_zero_of_le_natAbs_left f g 0 hu_abs, Nat.cast_zero]
    have hp1 : (4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      have : 4 ≤ p - 1 := by omega
      exact_mod_cast this
    have h1 : 0 ≤ 1 - 2 / ((p - 1 : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    positivity
  · rcases mem_powerPermFamily_iff.mp hf with ⟨d₁, hd₁, _, hd₁_lt, rfl⟩
    rcases mem_powerPermFamily_iff.mp hg with ⟨d₂, hd₂, _, hd₂_lt, rfl⟩
    have : NeZero (p - 1) := ⟨by omega⟩
    let u₂_inv : (ZMod (p - 1))ˣ := (ZMod.unitOfCoprime d₂ hd₂)⁻¹
    let e₂ : ℕ := (u₂_inv : ZMod (p - 1)).val
    have hd₂_e₂ : d₂ * e₂ ≡ 1 [MOD p - 1] := by
      have hmul : ((d₂ : ZMod (p - 1)) * (e₂ : ZMod (p - 1))) = 1 := by
        dsimp [e₂, u₂_inv]
        rw [ZMod.natCast_zmod_val]
        exact Units.mul_inv (ZMod.unitOfCoprime d₂ hd₂)
      have hcast : (((d₂ * e₂ : ℕ) : ZMod (p - 1))) = ((1 : ℕ) : ZMod (p - 1)) := by
        simpa using hmul
      exact (ZMod.natCast_eq_natCast_iff (d₂ * e₂) 1 (p - 1)).mp hcast
    let ud : (ZMod (p - 1))ˣ := ZMod.unitOfCoprime d₁ hd₁ * u₂_inv
    let d : ℕ := (ud : ZMod (p - 1)).val
    have hd_lt : d < p - 1 := ZMod.val_lt _
    have hdc : Nat.Coprime d (p - 1) := ZMod.val_coe_unit_coprime ud
    have hd_ne0 : d ≠ 0 := fun h0 ↦ by rw [h0, Nat.coprime_zero_left] at hdc; omega
    have hd_ne1 : d ≠ 1 := fun h1 ↦ by
      have hud1 : ud = 1 := by
        ext
        have : (d : ZMod (p - 1)) = (1 : ZMod (p - 1)) := by rw [h1, Nat.cast_one]
        rwa [ZMod.natCast_zmod_val] at this
      have hu12 : ZMod.unitOfCoprime d₁ hd₁ = ZMod.unitOfCoprime d₂ hd₂ := by
        calc
          ZMod.unitOfCoprime d₁ hd₁ = ud * ZMod.unitOfCoprime d₂ hd₂ := by
            dsimp [ud, u₂_inv]; rw [mul_assoc, inv_mul_cancel, mul_one]
          _ = ZMod.unitOfCoprime d₂ hd₂ := by rw [hud1, one_mul]
      have hd_mod : (d₁ : ZMod (p - 1)) = (d₂ : ZMod (p - 1)) := congrArg Units.val hu12
      have hd_eq : d₁ = d₂ := by
        have h := congrArg ZMod.val hd_mod
        rwa [ZMod.val_natCast_of_lt hd₁_lt, ZMod.val_natCast_of_lt hd₂_lt] at h
      subst hd_eq
      exact hfg rfl
    have hd1 : 1 < d := by omega
    have hd_mod_eq : d₁ * e₂ ≡ d [MOD p - 1] := by
      have hmul : ((d₁ : ZMod (p - 1)) * (e₂ : ZMod (p - 1))) = (d : ZMod (p - 1)) := by
        dsimp [d, ud, e₂]
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hcast : (((d₁ * e₂ : ℕ) : ZMod (p - 1))) = ((d : ℕ) : ZMod (p - 1)) := by
        simpa using hmul
      exact (ZMod.natCast_eq_natCast_iff (d₁ * e₂) d (p - 1)).mp hcast
    have hu_zmod : (u : ZMod p) ≠ 0 := by
      intro hu0
      have hdvd : (p : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu0
      have hdvd_nat : p ∣ u.natAbs := Int.natCast_dvd.mp hdvd
      have hle : p ≤ u.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hu) hdvd_nat
      omega
    rw [crossCorr_eq_card_filter]
    let S := (Finset.univ : Finset (Fin (p - 1))).filter fun i : Fin (p - 1) ↦
      ∃ j : Fin (p - 1), (j : ℤ) = (i : ℤ) + u ∧
        (powerPerm d₂ hd₂ j : ℤ) = (powerPerm d₁ hd₁ i : ℤ) + 0
    let T := (Finset.univ : Finset (ZMod p)).filter fun x : ZMod p ↦
      x ≠ 0 ∧ x + (u : ZMod p) ≠ 0 ∧ (x + (u : ZMod p)) * x ^ (p - 1 - d) = 1
    have hmaps : Set.MapsTo (fun i : Fin (p - 1) ↦ ((i : ℕ) + 1 : ZMod p))
        (S : Set (Fin (p - 1))) (T : Set (ZMod p)) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj, hgf⟩
      let x : ZMod p := ((i : ℕ) + 1 : ZMod p)
      have hx0 : x ≠ 0 := (finEquivZModUnits p i).ne_zero
      have hxu : x + (u : ZMod p) = ((j : ℕ) + 1 : ZMod p) := by
        have hZ : ((j : ℕ) + 1 : ℤ) = ((i : ℕ) + 1 : ℤ) + u := by omega
        have hcast := congrArg (Int.cast : ℤ → ZMod p) hZ
        simpa [x] using hcast.symm
      have hxu0 : x + (u : ZMod p) ≠ 0 := by
        rw [hxu]; exact (finEquivZModUnits p j).ne_zero
      have hval : (((powerPerm d₂ hd₂ j : ℕ) + 1 : ℕ) : ZMod p) =
          (((powerPerm d₁ hd₁ i : ℕ) + 1 : ℕ) : ZMod p) := by
        have hnat : (powerPerm d₂ hd₂ j : ℕ) + 1 = (powerPerm d₁ hd₁ i : ℕ) + 1 := by omega
        exact congrArg Nat.cast hnat
      rw [natCast_val_powerPerm_add_one hd₂ j, natCast_val_powerPerm_add_one hd₁ i, ← hxu] at hval
      let ux := Units.mk0 x hx0
      let uxu := Units.mk0 (x + (u : ZMod p)) hxu0
      have hux_ord : orderOf ux ∣ p - 1 := by
        rw [← ZMod.card_units p]; exact orderOf_dvd_card
      have huxu_ord : orderOf uxu ∣ p - 1 := by
        rw [← ZMod.card_units p]; exact orderOf_dvd_card
      have huxu_pow : (uxu ^ d₂) ^ e₂ = uxu ^ 1 := by
        rw [← pow_mul, pow_inj_mod]
        exact hd₂_e₂.of_dvd huxu_ord
      have hux_pow : (ux ^ d₁) ^ e₂ = ux ^ d := by
        rw [← pow_mul, pow_inj_mod]
        exact hd_mod_eq.of_dvd hux_ord
      have hpow_e2 : ((x + (u : ZMod p)) ^ d₂) ^ e₂ = (x ^ d₁) ^ e₂ :=
        congrArg (fun z : ZMod p ↦ z ^ e₂) hval
      have h1 : ((x + (u : ZMod p)) ^ d₂) ^ e₂ = x + (u : ZMod p) := by
        simpa [uxu] using congrArg (Units.val : (ZMod p)ˣ → ZMod p) huxu_pow
      have h2 : (x ^ d₁) ^ e₂ = x ^ d := by
        simpa [ux] using congrArg (Units.val : (ZMod p)ˣ → ZMod p) hux_pow
      rw [h1, h2] at hpow_e2
      have hx_p1 : x ^ (p - 1) = 1 := by
        simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x hx0
      have hmul_eq : (x + (u : ZMod p)) * x ^ (p - 1 - d) = 1 := by
        rw [hpow_e2, ← pow_add, Nat.add_sub_of_le (by omega), hx_p1]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hxu0, hmul_eq⟩)
    have hinj : (S : Set (Fin (p - 1))).InjOn
        (fun i : Fin (p - 1) ↦ ((i : ℕ) + 1 : ZMod p)) := by
      intro i₁ _ i₂ _ h
      have hu_eq : finEquivZModUnits p i₁ = finEquivZModUnits p i₂ := by ext; exact h
      exact (finEquivZModUnits p).injective hu_eq
    have hle_T : S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
    exact (Nat.cast_le.mpr hle_T).trans
      (card_filter_add_mul_pow_eq_le p hp hd1 hd_lt hdc hu_zmod one_ne_zero)

/-- **Theorem 3 (`\label{thm_PWp}`, safe prime case)**: for any safe prime `p ≥ 5`, the maximal
cross-correlation of $\mathcal{PW}_p$ at vertical shift `v = 0` is at most
`(p - 1) ^ (1 / 2) + (p - 1) ^ (1 / 4) + 1 / 2`. -/
theorem maxCrossCorrAtV_powerExpWelchFamily_zero_le_of_isSafePrime {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hs : IsSafePrime p) :
    (maxCrossCorrAtV (powerExpWelchFamily p) 0 : ℝ) ≤
      ((p - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) + ((p - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 := by
  let B : ℝ := ((p - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) + ((p - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 1 / 2
  have hm4 : (4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    have : 4 ≤ p - 1 := by omega
    exact_mod_cast this
  have hm_sqrt_ge2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hm_rpow4_gt1 : (1 : ℝ) < ((p - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_lt_rpow (by linarith) (by norm_num)
  have hB_gt2 : (2 : ℝ) < B := by dsimp [B]; linarith
  have hle_fl : maxCrossCorrAtV (powerExpWelchFamily p) 0 ≤ Nat.floor B := by
    rw [maxCrossCorrAtV_le_iff]
    intro f hf g hg hfg u
    apply Nat.le_floor
    rw [powerExpWelchFamily_def, Finset.mem_union] at hf hg
    rcases hf with hfW | hfP
    · rcases hg with hgW | hgP
      · have hle := crossCorr_expWelchFamily_zero_le hp hfW hgW hfg u
        rw [div_minPrimeDivHalfPred_eq_two_of_isSafePrime hp hs] at hle
        have hle_real : (crossCorr f g u 0 : ℝ) ≤ 2 := by exact_mod_cast hle
        exact hle_real.trans hB_gt2.le
      · rcases mem_expWelchFamily_iff.mp hfW with ⟨α, hα, rfl⟩
        rcases mem_powerPermFamily_iff.mp hgP with ⟨d, hd, _, _, rfl⟩
        exact (crossCorr_expWelchPerm_powerPerm_zero_lt hα hd u).le
    · rcases hg with hgW | hgP
      · rcases mem_powerPermFamily_iff.mp hfP with ⟨d, hd, _, _, rfl⟩
        rcases mem_expWelchFamily_iff.mp hgW with ⟨α, hα, rfl⟩
        exact (crossCorr_powerPerm_expWelchPerm_zero_lt hα hd u).le
      · by_cases hu : u = 0
        · subst hu
          have hle := crossCorr_powerPermFamily_zero_zero_le hp hfP hgP hfg
          rw [div_minPrimeDivHalfPred_eq_two_of_isSafePrime hp hs] at hle
          have hle_real : (crossCorr f g 0 0 : ℝ) ≤ 2 := by exact_mod_cast hle
          exact hle_real.trans hB_gt2.le
        · refine (crossCorr_powerPermFamily_ne_zero_zero_le hp hfP hgP hfg hu).trans ?_
          have hp_eq : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, sub_add_cancel]
          have hsqrt_p : Real.sqrt (p : ℝ) < ((p - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) + 1 / 2 := by
            rw [← Real.sqrt_eq_rpow]
            have hsq_lt : (p : ℝ) < (Real.sqrt ((p - 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
              have h1 : (Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ 2 = ((p - 1 : ℕ) : ℝ) :=
                Real.sq_sqrt (by linarith)
              have h2 : (2 : ℝ) ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := by
                rwa [Real.sqrt_eq_rpow]
              nlinarith
            have hlt := Real.sqrt_lt_sqrt (Nat.cast_nonneg p) hsq_lt
            rwa [Real.sqrt_sq (by positivity)] at hlt
          have hcoef : 1 - 2 / ((p - 1 : ℕ) : ℝ) < 1 :=
            sub_lt_self 1 (div_pos (by norm_num) (by linarith))
          have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by positivity)
          dsimp [B]
          nlinarith
  exact (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le (by dsimp [B]; positivity))

/-- **Theorem 3 (`\label{thm_PWp}`, non-safe prime case)**: for any prime `p ≥ 5` that is not a
safe prime, the maximal cross-correlation of $\mathcal{PW}_p$ at vertical shift `v = 0` equals
`(p - 1) / minPrimeDivHalfPred p`. -/
theorem maxCrossCorrAtV_powerExpWelchFamily_zero_eq_of_not_isSafePrime {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hns : ¬ IsSafePrime p) :
    maxCrossCorrAtV (powerExpWelchFamily p) 0 = (p - 1) / minPrimeDivHalfPred p := by
  have hp13 : 13 ≤ p := thirteen_le_of_not_isSafePrime hp hns
  have hsq_div := two_mul_pred_le_sq_div_minPrimeDivHalfPred_of_not_isSafePrime hp hns
  have hcill_lt_div :
      ((p - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) + ((p - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 <
        (((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ) + 1 := by
    let w : ℝ := ((p - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
    let D : ℝ := (((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ)
    have hm0 : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hm12 : (12 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      have : 12 ≤ p - 1 := by omega
      exact_mod_cast this
    have hw2 : w ^ 2 = ((p - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp [w]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm0]; norm_num
    have hw4 : w ^ 4 = ((p - 1 : ℕ) : ℝ) := by
      dsimp [w]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hm0]; norm_num
    have hw_nonneg : 0 ≤ w := Real.rpow_nonneg hm0 _
    have hw_ge : (9 / 5 : ℝ) ≤ w := by
      by_contra! hlt
      have hpow4 : w ^ 4 < (9 / 5 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hlt hw_nonneg (by decide)
      rw [hw4] at hpow4
      linarith
    let δ : ℝ := w - 9 / 5
    have hδ : 0 ≤ δ := sub_nonneg.mpr hw_ge
    have hw_eq : w = 9 / 5 + δ := by dsimp [δ]; ring
    have hpoly : (w ^ 2 + w - 1 / 2) ^ 2 < 2 * w ^ 4 := by
      have hid : 2 * w ^ 4 - (w ^ 2 + w - 1 / 2) ^ 2 =
          959 / 2500 + 611 / 125 * δ + 216 / 25 * δ ^ 2 + 26 / 5 * δ ^ 3 + δ ^ 4 := by
        rw [hw_eq]; ring
      have hpos : 0 < 959 / 2500 + 611 / 125 * δ + 216 / 25 * δ ^ 2 +
          26 / 5 * δ ^ 3 + δ ^ 4 := by
        positivity
      linarith
    have hD2 : 2 * w ^ 4 ≤ D ^ 2 := by
      rw [hw4]
      have hcast : ((2 * (p - 1) : ℕ) : ℝ) ≤
          ((((p - 1) / minPrimeDivHalfPred p) ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hsq_div
      simpa [D] using hcast
    have hsq_lt : (w ^ 2 + w - 1 / 2) ^ 2 < D ^ 2 := hpoly.trans_le hD2
    have hD_nonneg : 0 ≤ D := Nat.cast_nonneg _
    have hlt_D : w ^ 2 + w - 1 / 2 < D := by
      by_contra! hge
      have hsq_ge : D ^ 2 ≤ (w ^ 2 + w - 1 / 2) ^ 2 :=
        pow_le_pow_left₀ hD_nonneg hge 2
      linarith
    rw [← hw2]
    linarith
  apply le_antisymm
  · rw [maxCrossCorrAtV_le_iff]
    intro f hf g hg hfg u
    rw [powerExpWelchFamily_def, Finset.mem_union] at hf hg
    rcases hf with hfW | hfP
    · rcases hg with hgW | hgP
      · exact crossCorr_expWelchFamily_zero_le hp hfW hgW hfg u
      · rcases mem_expWelchFamily_iff.mp hfW with ⟨α, hα, rfl⟩
        rcases mem_powerPermFamily_iff.mp hgP with ⟨d, hd, _, _, rfl⟩
        have hlt := (crossCorr_expWelchPerm_powerPerm_zero_lt hα hd u).trans hcill_lt_div
        have hlt_nat : crossCorr (expWelchPerm hα 0) (powerPerm d hd) u 0 <
            (p - 1) / minPrimeDivHalfPred p + 1 := by
          exact_mod_cast hlt
        omega
    · rcases hg with hgW | hgP
      · rcases mem_powerPermFamily_iff.mp hfP with ⟨d, hd, _, _, rfl⟩
        rcases mem_expWelchFamily_iff.mp hgW with ⟨α, hα, rfl⟩
        have hlt := (crossCorr_powerPerm_expWelchPerm_zero_lt hα hd u).trans hcill_lt_div
        have hlt_nat : crossCorr (powerPerm d hd) (expWelchPerm hα 0) u 0 <
            (p - 1) / minPrimeDivHalfPred p + 1 := by
          exact_mod_cast hlt
        omega
      · by_cases hu : u = 0
        · subst hu
          exact crossCorr_powerPermFamily_zero_zero_le hp hfP hgP hfg
        · have hle := crossCorr_powerPermFamily_ne_zero_zero_le hp hfP hgP hfg hu
          have hm4 : (4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
            have : 4 ≤ p - 1 := by omega
            exact_mod_cast this
          have hm_rpow4_gt1 : (1 : ℝ) < ((p - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
            Real.one_lt_rpow (by linarith) (by norm_num)
          have hsqrt_p : Real.sqrt (p : ℝ) < ((p - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) + 1 / 2 := by
            rw [← Real.sqrt_eq_rpow]
            have hp_eq : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, sub_add_cancel]
            have h1 : (Real.sqrt ((p - 1 : ℕ) : ℝ)) ^ 2 = ((p - 1 : ℕ) : ℝ) :=
              Real.sq_sqrt (by linarith)
            have h2 : (2 : ℝ) ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
              exact Real.sqrt_le_sqrt (by linarith)
            have hsq_lt : (p : ℝ) < (Real.sqrt ((p - 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := by nlinarith
            have hlt := Real.sqrt_lt_sqrt (Nat.cast_nonneg p) hsq_lt
            rwa [Real.sqrt_sq (by positivity)] at hlt
          have hcoef : 1 - 2 / ((p - 1 : ℕ) : ℝ) < 1 :=
            sub_lt_self 1 (div_pos (by norm_num) (by linarith))
          have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by positivity)
          have hlt_cill :
              1 + (1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) <
                ((p - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) + ((p - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 := by
            nlinarith
          have hlt := (hle.trans_lt hlt_cill).trans hcill_lt_div
          have hlt_nat : crossCorr f g u 0 < (p - 1) / minPrimeDivHalfPred p + 1 := by
            exact_mod_cast hlt
          omega
  · rw [← maxCrossCorrAtV_expWelchFamily_zero p hp, maxCrossCorrAtV_le_iff]
    intro f hf g hg hfg u
    exact crossCorr_le_maxCrossCorrAtV
      (Finset.mem_union_left _ hf) (Finset.mem_union_left _ hg) hfg u 0

end Theorem3

/-! ### 5. Construction 8 ($\mathcal{PW}_p^l$) and Theorem 4 -/

section Construction8AndTheorem4

/-- The power permutation family $\mathcal{P}_p$ (for prime `p ≥ 5`) is closed under permutation
inversion. -/
theorem powerPermFamily_image_inv (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (powerPermFamily p).image (·⁻¹) = powerPermFamily p := by
  have : NeZero (p - 1) := ⟨by omega⟩
  have hsub : ∀ f ∈ powerPermFamily p, f⁻¹ ∈ powerPermFamily p := by
    intro f hf
    rcases mem_powerPermFamily_iff.mp hf with ⟨d, hd, hd1, hd2, rfl⟩
    let u_inv : (ZMod (p - 1))ˣ := (ZMod.unitOfCoprime d hd)⁻¹
    let e : ℕ := (u_inv : ZMod (p - 1)).val
    have he_lt : e < p - 1 := ZMod.val_lt _
    have hec : Nat.Coprime e (p - 1) := ZMod.val_coe_unit_coprime u_inv
    have hde : d * e ≡ 1 [MOD p - 1] := by
      have hmul : ((d : ZMod (p - 1)) * (e : ZMod (p - 1))) = 1 := by
        dsimp [e, u_inv]
        rw [ZMod.natCast_zmod_val]
        exact Units.mul_inv (ZMod.unitOfCoprime d hd)
      have hcast : (((d * e : ℕ) : ZMod (p - 1))) = ((1 : ℕ) : ZMod (p - 1)) := by
        simpa using hmul
      exact (ZMod.natCast_eq_natCast_iff (d * e) 1 (p - 1)).mp hcast
    have he_ne0 : e ≠ 0 := fun h0 ↦ by rw [h0, Nat.coprime_zero_left] at hec; omega
    have he_ne1 : e ≠ 1 := fun h1 ↦ by
      rw [h1, mul_one] at hde
      rw [Nat.ModEq, Nat.mod_eq_of_lt hd2, Nat.mod_eq_of_lt (by omega : 1 < p - 1)] at hde
      omega
    rw [powerPerm_inv_eq_of_mul_modEq_one hd hec hde]
    exact mem_powerPermFamily_iff.mpr ⟨e, hec, by omega, he_lt, rfl⟩
  ext f
  rw [Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hsub g hg
  · intro hf
    exact ⟨f⁻¹, hsub f hf, inv_inv f⟩

/-- **Construction 8**: the union family $\mathcal{PW}_p^l = \mathcal{W}_p^l \cup \mathcal{P}_p$ of
logarithmic Welch Costas arrays and nontrivial power permutations of order $p - 1$. -/
noncomputable def powerLogWelchFamily (p : ℕ) [Fact p.Prime] :
    Finset (Equiv.Perm (Fin (p - 1))) :=
  logWelchFamily p ∪ powerPermFamily p

/-- Definitional equality unfolding `powerLogWelchFamily`. -/
theorem powerLogWelchFamily_def (p : ℕ) [Fact p.Prime] :
    powerLogWelchFamily p = logWelchFamily p ∪ powerPermFamily p :=
  rfl

/-- For any prime `p ≥ 5`, $\mathcal{PW}_p^l$ is the pointwise inverse (transpose) image of
$\mathcal{PW}_p$. -/
theorem powerLogWelchFamily_eq_image_inv (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    powerLogWelchFamily p = (powerExpWelchFamily p).image (·⁻¹) := by
  rw [powerLogWelchFamily_def, powerExpWelchFamily_def, Finset.image_union,
    ← logWelchFamily_eq_image_inv, powerPermFamily_image_inv p hp]

/-- For any prime `p ≥ 5`, the family $\mathcal{PW}_p^l$ has cardinality
`2 * Nat.totient (p - 1) - 1`. -/
theorem card_powerLogWelchFamily (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (powerLogWelchFamily p).card = 2 * Nat.totient (p - 1) - 1 := by
  rw [powerLogWelchFamily_eq_image_inv p hp, Finset.card_image_of_injective _ inv_injective,
    card_powerExpWelchFamily p hp]

/-- **Theorem 4 (safe prime case)**: for any safe prime `p ≥ 5`, the maximal cross-correlation of
$\mathcal{PW}_p^l$ at horizontal shift `u = 0` is at most
`(p - 1) ^ (1 / 2) + (p - 1) ^ (1 / 4) + 1 / 2`. -/
theorem maxCrossCorrAtU_powerLogWelchFamily_zero_le_of_isSafePrime {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hs : IsSafePrime p) :
    (maxCrossCorrAtU (powerLogWelchFamily p) 0 : ℝ) ≤
      ((p - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) + ((p - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 1 / 2 := by
  rw [powerLogWelchFamily_eq_image_inv p hp, maxCrossCorrAtU_image_inv]
  exact maxCrossCorrAtV_powerExpWelchFamily_zero_le_of_isSafePrime hp hs

/-- **Theorem 4 (non-safe prime case)**: for any prime `p ≥ 5` that is not a safe prime, the
maximal cross-correlation of $\mathcal{PW}_p^l$ at horizontal shift `u = 0` equals
`(p - 1) / minPrimeDivHalfPred p`. -/
theorem maxCrossCorrAtU_powerLogWelchFamily_zero_eq_of_not_isSafePrime {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hns : ¬ IsSafePrime p) :
    maxCrossCorrAtU (powerLogWelchFamily p) 0 = (p - 1) / minPrimeDivHalfPred p := by
  rw [powerLogWelchFamily_eq_image_inv p hp, maxCrossCorrAtU_image_inv]
  exact maxCrossCorrAtV_powerExpWelchFamily_zero_eq_of_not_isSafePrime hp hns

end Construction8AndTheorem4

end Papers.arxiv_2506_12559
