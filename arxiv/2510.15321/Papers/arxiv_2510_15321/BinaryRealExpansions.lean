module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi,
   "Cantor's Non-Equinumerosity Theorems, Inductively", arXiv:2510.15321
   (2026-08-25 source), https://arxiv.org/abs/2510.15321v3. Original paper
   copyright (c) 2026 Saeed Salehi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Analysis.Real.NonterminatingRadix
public import Mathlib.Data.Set.Countable

/-!
# Binary Expansions via Paired and Strong-Inductive Digits

This module formalizes Subsubsection 2.2.1 ("Binary Expansions") of Saeed Salehi,
*Cantor's Non-Equinumerosity Theorems, Inductively* (`arXiv:2510.15321`,
`Cantor-Induction-1.tex`, lines 188–215) on top of `PaperLib.Analysis.Real.NonterminatingRadix`
under standard Lean axioms.

Using `Real.nonterminatingDigits 2` on `(0, 1]` and paired binary blocks
`(d_{2k}, d_{2k+1}) ∈ {(0, 1), (1, 0)}`, every constructed digit sequence is neither terminating
nor improper, evaluates into `[1 / 3, 2 / 3] ⊆ (0, 1]`, and avoids `Set.range r` for any
sequence `r : ℕ → ℝ` in `(0, 1]`.

## Main declarations

* `hinzBinaryDiagDigits`, `hinzBinaryDiag`, `hinzBinaryDiag_mem_Icc`, `hinzBinaryDiag_mem_Ioc`,
  `hinzBinaryDiag_ne`, `hinzBinaryDiag_notMem_range`: Hinz's paired binary diagonal real.
* `pairAntiBinaryDiagDigits`, `pairAntiBinaryDiag`, `pairAntiBinaryDiag_mem_Icc`,
  `pairAntiBinaryDiag_mem_Ioc`, `pairAntiBinaryDiag_ne`, `pairAntiBinaryDiag_notMem_range`:
  pairwise anti-diagonal binary real (Alternative (i)).
* `inductiveBinaryRealDiagDigits`, `inductiveBinaryRealDiag`,
  `inductiveBinaryRealDiag_mem_Icc`, `inductiveBinaryRealDiag_mem_Ioc`,
  `nonterminatingTrunc_inductiveBinaryRealDiag_ne`, `inductiveBinaryRealDiag_ne`,
  `inductiveBinaryRealDiag_notMem_range`: Salehi's strong-inductive paired binary real
  (Alternative (ii)).
* `harmonicSeq_binaryDiag_witness`: concrete non-degenerate joint-hypothesis witness on
  `fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)`.

## Source correspondence

* `Cantor-Induction-1.tex` (Subsubsection 2.2.1, lines 188–215):
  Hinz's construction (`hinzBinaryDiag`, lines 193–198), Alternative (i) (`pairAntiBinaryDiag`,
  lines 201–205), and Alternative (ii) (`inductiveBinaryRealDiag`, lines 206–215).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15321

open Real

/-! ### Private block-pair helpers -/

private lemma ofDigitsTerm_eq {b : ℕ} (a : ℕ → Fin b) (i : ℕ) :
    ofDigitsTerm a i = (a i : ℝ) * ((b : ℝ) ^ (i + 1))⁻¹ :=
  rfl

private lemma not_isTerminatingDigits_of_pair_zero_one {a : ℕ → Fin 2}
    (hp : ∀ k : ℕ, (a (2 * k), a (2 * k + 1)) = (0, 1) ∨
      (a (2 * k), a (2 * k + 1)) = (1, 0)) :
    ¬ IsTerminatingDigits a := by
  rw [isTerminatingDigits_iff]
  rintro ⟨N, hN⟩
  have h0 := hN (2 * N) (by omega)
  have h1 := hN (2 * N + 1) (by omega)
  rcases hp N with heq | heq
  · have hval : (a (2 * N + 1) : ℕ) = 1 := congrArg (fun p ↦ (p.2 : ℕ)) heq
    omega
  · have hval : (a (2 * N) : ℕ) = 1 := congrArg (fun p ↦ (p.1 : ℕ)) heq
    omega

private lemma isProperDigits_of_pair_zero_one {a : ℕ → Fin 2}
    (hp : ∀ k : ℕ, (a (2 * k), a (2 * k + 1)) = (0, 1) ∨
      (a (2 * k), a (2 * k + 1)) = (1, 0)) :
    IsProperDigits a := by
  rw [isProperDigits_iff]
  intro N
  rcases hp N with heq | heq
  · refine ⟨2 * N, by omega, ?_⟩
    have hval : (a (2 * N) : ℕ) = 0 := congrArg (fun p ↦ (p.1 : ℕ)) heq
    omega
  · refine ⟨2 * N + 1, by omega, ?_⟩
    have hval : (a (2 * N + 1) : ℕ) = 0 := congrArg (fun p ↦ (p.2 : ℕ)) heq
    omega

private lemma one_third_le_ofDigits_of_pair_zero_one {a : ℕ → Fin 2}
    (hp : ∀ k : ℕ, (a (2 * k), a (2 * k + 1)) = (0, 1) ∨
      (a (2 * k), a (2 * k + 1)) = (1, 0)) :
    (1 / 3 : ℝ) ≤ ofDigits a := by
  rw [← ofDigits_thirdBinaryDigits]
  by_cases heq : thirdBinaryDigits = a
  · rw [heq]
  · classical
    have hne : ∃ i, thirdBinaryDigits i ≠ a i := Function.ne_iff.mp heq
    let n := Nat.find hne
    have hmin : ∀ i < n, thirdBinaryDigits i = a i :=
      fun i hi ↦ not_ne_iff.mp (Nat.find_min hne hi)
    have hn_ne : thirdBinaryDigits n ≠ a n := Nat.find_spec hne
    have hn_even : n % 2 = 0 := by
      by_contra hodd
      have hk1 : n = 2 * (n / 2) + 1 := by omega
      have hprev : a (2 * (n / 2)) = 0 := by
        have hmin0 := hmin (2 * (n / 2)) (by omega)
        rw [thirdBinaryDigits_apply] at hmin0
        have hmod0 : (2 * (n / 2)) % 2 ≠ 1 := by omega
        simp only [hmod0, ↓reduceIte] at hmin0
        exact hmin0.symm
      have ha_odd : a n = 1 := by
        rcases hp (n / 2) with hpair | hpair
        · rw [hk1]; exact (Prod.mk.inj hpair).2
        · exfalso
          exact Fin.zero_ne_one (hprev.symm.trans (Prod.mk.inj hpair).1)
      have ht_odd : thirdBinaryDigits n = 1 := by
        rw [thirdBinaryDigits_apply]
        have hmod1 : n % 2 = 1 := by omega
        simp only [hmod1, ↓reduceIte]
      exact hn_ne (ht_odd.trans ha_odd.symm)
    have ht_zero : thirdBinaryDigits n = 0 := by
      rw [thirdBinaryDigits_apply]
      have hmod0 : n % 2 ≠ 1 := by omega
      simp only [hmod0, ↓reduceIte]
    have hlt : thirdBinaryDigits n < a n := by
      rw [ht_zero]
      exact Fin.pos_iff_ne_zero.mpr fun hz ↦ hn_ne (ht_zero.trans hz.symm)
    exact ofDigits_le_ofDigits_of_lt hmin hlt

private lemma ofDigits_mem_Icc_of_pair_zero_one {a : ℕ → Fin 2}
    (hp : ∀ k : ℕ, (a (2 * k), a (2 * k + 1)) = (0, 1) ∨
      (a (2 * k), a (2 * k + 1)) = (1, 0)) :
    ofDigits a ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  have hlo : (1 / 3 : ℝ) ≤ ofDigits a := one_third_le_ofDigits_of_pair_zero_one hp
  have hp_rev : ∀ k : ℕ,
      (Fin.rev (a (2 * k)), Fin.rev (a (2 * k + 1))) = (0, 1) ∨
        (Fin.rev (a (2 * k)), Fin.rev (a (2 * k + 1))) = (1, 0) := fun k ↦ by
    rcases hp k with heq | heq
    · right; obtain ⟨h1, h2⟩ := Prod.mk.inj heq; rw [h1, h2]; decide
    · left; obtain ⟨h1, h2⟩ := Prod.mk.inj heq; rw [h1, h2]; decide
  have hlo_rev : (1 / 3 : ℝ) ≤ ofDigits (fun i ↦ Fin.rev (a i)) :=
    one_third_le_ofDigits_of_pair_zero_one hp_rev
  have hsum := ofDigits_rev_add_ofDigits one_lt_two a
  exact ⟨hlo, by linarith⟩

/-! ### Hinz's paired binary construction -/

/-- Hinz's paired binary digit sequence for `r : ℕ → ℝ`: at block `k`, `(h (2k), h (2k+1))` is
`(0, 1)` if `Real.nonterminatingDigits 2 (r k) (2k + 1) = 0`, and `(1, 0)` otherwise. -/
@[expose] noncomputable def hinzBinaryDiagDigits (r : ℕ → ℝ) (m : ℕ) : Fin 2 :=
  let k := m / 2
  if nonterminatingDigits 2 (r k) (2 * k + 1) = 0 then
    if m % 2 = 0 then 0 else 1
  else
    if m % 2 = 0 then 1 else 0

/-- Definitional expansion of `hinzBinaryDiagDigits`. -/
theorem hinzBinaryDiagDigits_def (r : ℕ → ℝ) (m : ℕ) :
    hinzBinaryDiagDigits r m =
      if nonterminatingDigits 2 (r (m / 2)) (2 * (m / 2) + 1) = 0 then
        if m % 2 = 0 then 0 else 1
      else
        if m % 2 = 0 then 1 else 0 :=
  rfl

/-- Even-index formula for `hinzBinaryDiagDigits`. -/
@[simp, grind =]
theorem hinzBinaryDiagDigits_even (r : ℕ → ℝ) (k : ℕ) :
    hinzBinaryDiagDigits r (2 * k) =
      if nonterminatingDigits 2 (r k) (2 * k + 1) = 0 then 0 else 1 := by
  rw [hinzBinaryDiagDigits_def]
  have hdiv : (2 * k) / 2 = k := by omega
  have hmod : (2 * k) % 2 = 0 := by omega
  simp only [hdiv, hmod, ↓reduceIte]

/-- Odd-index formula for `hinzBinaryDiagDigits`. -/
@[simp, grind =]
theorem hinzBinaryDiagDigits_odd (r : ℕ → ℝ) (k : ℕ) :
    hinzBinaryDiagDigits r (2 * k + 1) =
      if nonterminatingDigits 2 (r k) (2 * k + 1) = 0 then 1 else 0 := by
  rw [hinzBinaryDiagDigits_def]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [hdiv, hmod, ↓reduceIte]

/-- Block-pair characterization `(h_{2k}, h_{2k+1}) ∈ {(0, 1), (1, 0)}` for
`hinzBinaryDiagDigits`. -/
theorem hinzBinaryDiagDigits_pair (r : ℕ → ℝ) (k : ℕ) :
    (hinzBinaryDiagDigits r (2 * k), hinzBinaryDiagDigits r (2 * k + 1)) =
      if nonterminatingDigits 2 (r k) (2 * k + 1) = 0 then (0, 1) else (1, 0) := by
  rw [hinzBinaryDiagDigits_even, hinzBinaryDiagDigits_odd]
  split_ifs <;> rfl

/-- Hinz's paired binary diagonal real number `∑_{n ≥ 1} h_n 2^{-n}`. -/
@[expose] noncomputable def hinzBinaryDiag (r : ℕ → ℝ) : ℝ :=
  ofDigits (hinzBinaryDiagDigits r)

/-- Definitional expansion of `hinzBinaryDiag`. -/
theorem hinzBinaryDiag_def (r : ℕ → ℝ) :
    hinzBinaryDiag r = ofDigits (hinzBinaryDiagDigits r) :=
  rfl

private lemma hinzBinaryDiagDigits_pair_or (r : ℕ → ℝ) (k : ℕ) :
    (hinzBinaryDiagDigits r (2 * k), hinzBinaryDiagDigits r (2 * k + 1)) = (0, 1) ∨
      (hinzBinaryDiagDigits r (2 * k), hinzBinaryDiagDigits r (2 * k + 1)) = (1, 0) := by
  rw [hinzBinaryDiagDigits_pair]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `hinzBinaryDiagDigits r` is never ultimately `0`. -/
theorem not_isTerminatingDigits_hinzBinaryDiagDigits (r : ℕ → ℝ) :
    ¬ IsTerminatingDigits (hinzBinaryDiagDigits r) :=
  not_isTerminatingDigits_of_pair_zero_one (hinzBinaryDiagDigits_pair_or r)

/-- `hinzBinaryDiagDigits r` is proper (never ultimately `1`). -/
theorem isProperDigits_hinzBinaryDiagDigits (r : ℕ → ℝ) :
    IsProperDigits (hinzBinaryDiagDigits r) :=
  isProperDigits_of_pair_zero_one (hinzBinaryDiagDigits_pair_or r)

/-- Hinz's binary diagonal real `hinzBinaryDiag r` belongs to `[1 / 3, 2 / 3]`. -/
theorem hinzBinaryDiag_mem_Icc (r : ℕ → ℝ) :
    hinzBinaryDiag r ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  rw [hinzBinaryDiag_def]
  exact ofDigits_mem_Icc_of_pair_zero_one (hinzBinaryDiagDigits_pair_or r)

/-- Hinz's binary diagonal real `hinzBinaryDiag r` belongs to `(0, 1]`. -/
theorem hinzBinaryDiag_mem_Ioc (r : ℕ → ℝ) :
    hinzBinaryDiag r ∈ Set.Ioc (0 : ℝ) 1 := by
  have h := hinzBinaryDiag_mem_Icc r
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- For any sequence `r : ℕ → ℝ` in `(0, 1]`, `hinzBinaryDiag r` differs from every `r n`. -/
theorem hinzBinaryDiag_ne {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    hinzBinaryDiag r ≠ r n := by
  rw [hinzBinaryDiag_def]
  intro heq
  have hof : ofDigits (hinzBinaryDiagDigits r) = ofDigits (nonterminatingDigits 2 (r n)) :=
    heq.trans (ofDigits_nonterminatingDigits one_lt_two (hr n)).symm
  have hd_eq : hinzBinaryDiagDigits r = nonterminatingDigits 2 (r n) :=
    eq_of_ofDigits_eq_of_not_isTerminatingDigits one_lt_two
      (not_isTerminatingDigits_hinzBinaryDiagDigits r)
      (not_isTerminatingDigits_nonterminatingDigits one_lt_two (hr n)) hof
  have hodd := congrFun hd_eq (2 * n + 1)
  rw [hinzBinaryDiagDigits_odd] at hodd
  split_ifs at hodd with hz
  · rw [hz] at hodd
    exact Fin.zero_ne_one hodd.symm
  · exact hz hodd.symm

/-- For any sequence `r : ℕ → ℝ` in `(0, 1]`, `hinzBinaryDiag r` is not in `Set.range r`. -/
theorem hinzBinaryDiag_notMem_range {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1) :
    hinzBinaryDiag r ∉ Set.range r := by
  rintro ⟨n, hn⟩
  exact hinzBinaryDiag_ne hr n hn.symm

/-! ### Alternative (i): pairwise anti-diagonal binary construction -/

/-- Pairwise anti-diagonal binary digit sequence (`s` in Alternative (i)): at block `k`,
`(s (2k), s (2k+1))` is `(0, 1)` if the `(2k, 2k+1)` non-terminating digit pair of `r k` is not
`(0, 1)`, and `(1, 0)` otherwise. -/
@[expose] noncomputable def pairAntiBinaryDiagDigits (r : ℕ → ℝ) (m : ℕ) : Fin 2 :=
  let k := m / 2
  if (nonterminatingDigits 2 (r k) (2 * k), nonterminatingDigits 2 (r k) (2 * k + 1)) ≠
      (0, 1) then
    if m % 2 = 0 then 0 else 1
  else
    if m % 2 = 0 then 1 else 0

/-- Definitional expansion of `pairAntiBinaryDiagDigits`. -/
theorem pairAntiBinaryDiagDigits_def (r : ℕ → ℝ) (m : ℕ) :
    pairAntiBinaryDiagDigits r m =
      if (nonterminatingDigits 2 (r (m / 2)) (2 * (m / 2)),
            nonterminatingDigits 2 (r (m / 2)) (2 * (m / 2) + 1)) ≠ (0, 1) then
        if m % 2 = 0 then 0 else 1
      else
        if m % 2 = 0 then 1 else 0 :=
  rfl

/-- Even-index formula for `pairAntiBinaryDiagDigits`. -/
@[simp, grind =]
theorem pairAntiBinaryDiagDigits_even (r : ℕ → ℝ) (k : ℕ) :
    pairAntiBinaryDiagDigits r (2 * k) =
      if (nonterminatingDigits 2 (r k) (2 * k), nonterminatingDigits 2 (r k) (2 * k + 1)) ≠
          (0, 1) then 0 else 1 := by
  rw [pairAntiBinaryDiagDigits_def]
  have hdiv : (2 * k) / 2 = k := by omega
  have hmod : (2 * k) % 2 = 0 := by omega
  simp only [hdiv, hmod, ↓reduceIte]

/-- Odd-index formula for `pairAntiBinaryDiagDigits`. -/
@[simp, grind =]
theorem pairAntiBinaryDiagDigits_odd (r : ℕ → ℝ) (k : ℕ) :
    pairAntiBinaryDiagDigits r (2 * k + 1) =
      if (nonterminatingDigits 2 (r k) (2 * k), nonterminatingDigits 2 (r k) (2 * k + 1)) ≠
          (0, 1) then 1 else 0 := by
  rw [pairAntiBinaryDiagDigits_def]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [hdiv, hmod, ↓reduceIte]

/-- Block-pair characterization `(s_{2k}, s_{2k+1}) ∈ {(0, 1), (1, 0)}` for
`pairAntiBinaryDiagDigits`. -/
theorem pairAntiBinaryDiagDigits_pair (r : ℕ → ℝ) (k : ℕ) :
    (pairAntiBinaryDiagDigits r (2 * k), pairAntiBinaryDiagDigits r (2 * k + 1)) =
      if (nonterminatingDigits 2 (r k) (2 * k), nonterminatingDigits 2 (r k) (2 * k + 1)) ≠
          (0, 1) then (0, 1) else (1, 0) := by
  rw [pairAntiBinaryDiagDigits_even, pairAntiBinaryDiagDigits_odd]
  split_ifs <;> rfl

/-- Pairwise anti-diagonal binary real number `s = ∑_{n ≥ 1} s_n 2^{-n}` (Alternative (i)). -/
@[expose] noncomputable def pairAntiBinaryDiag (r : ℕ → ℝ) : ℝ :=
  ofDigits (pairAntiBinaryDiagDigits r)

/-- Definitional expansion of `pairAntiBinaryDiag`. -/
theorem pairAntiBinaryDiag_def (r : ℕ → ℝ) :
    pairAntiBinaryDiag r = ofDigits (pairAntiBinaryDiagDigits r) :=
  rfl

private lemma pairAntiBinaryDiagDigits_pair_or (r : ℕ → ℝ) (k : ℕ) :
    (pairAntiBinaryDiagDigits r (2 * k), pairAntiBinaryDiagDigits r (2 * k + 1)) = (0, 1) ∨
      (pairAntiBinaryDiagDigits r (2 * k), pairAntiBinaryDiagDigits r (2 * k + 1)) = (1, 0) := by
  rw [pairAntiBinaryDiagDigits_pair]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `pairAntiBinaryDiagDigits r` is never ultimately `0`. -/
theorem not_isTerminatingDigits_pairAntiBinaryDiagDigits (r : ℕ → ℝ) :
    ¬ IsTerminatingDigits (pairAntiBinaryDiagDigits r) :=
  not_isTerminatingDigits_of_pair_zero_one (pairAntiBinaryDiagDigits_pair_or r)

/-- `pairAntiBinaryDiagDigits r` is proper (never ultimately `1`). -/
theorem isProperDigits_pairAntiBinaryDiagDigits (r : ℕ → ℝ) :
    IsProperDigits (pairAntiBinaryDiagDigits r) :=
  isProperDigits_of_pair_zero_one (pairAntiBinaryDiagDigits_pair_or r)

/-- The pairwise anti-diagonal binary real `pairAntiBinaryDiag r` belongs to `[1 / 3, 2 / 3]`. -/
theorem pairAntiBinaryDiag_mem_Icc (r : ℕ → ℝ) :
    pairAntiBinaryDiag r ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  rw [pairAntiBinaryDiag_def]
  exact ofDigits_mem_Icc_of_pair_zero_one (pairAntiBinaryDiagDigits_pair_or r)

/-- The pairwise anti-diagonal binary real `pairAntiBinaryDiag r` belongs to `(0, 1]`. -/
theorem pairAntiBinaryDiag_mem_Ioc (r : ℕ → ℝ) :
    pairAntiBinaryDiag r ∈ Set.Ioc (0 : ℝ) 1 := by
  have h := pairAntiBinaryDiag_mem_Icc r
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- For any sequence `r : ℕ → ℝ` in `(0, 1]`, `pairAntiBinaryDiag r` differs from every `r n`. -/
theorem pairAntiBinaryDiag_ne {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    pairAntiBinaryDiag r ≠ r n := by
  rw [pairAntiBinaryDiag_def]
  intro heq
  have hof : ofDigits (pairAntiBinaryDiagDigits r) = ofDigits (nonterminatingDigits 2 (r n)) :=
    heq.trans (ofDigits_nonterminatingDigits one_lt_two (hr n)).symm
  have hd_eq : pairAntiBinaryDiagDigits r = nonterminatingDigits 2 (r n) :=
    eq_of_ofDigits_eq_of_not_isTerminatingDigits one_lt_two
      (not_isTerminatingDigits_pairAntiBinaryDiagDigits r)
      (not_isTerminatingDigits_nonterminatingDigits one_lt_two (hr n)) hof
  have hpair_eq : (pairAntiBinaryDiagDigits r (2 * n), pairAntiBinaryDiagDigits r (2 * n + 1)) =
      (nonterminatingDigits 2 (r n) (2 * n), nonterminatingDigits 2 (r n) (2 * n + 1)) := by
    rw [hd_eq]
  rw [pairAntiBinaryDiagDigits_pair] at hpair_eq
  split_ifs at hpair_eq with hne
  · exact hne hpair_eq.symm
  · push Not at hne
    rw [hne] at hpair_eq
    exact Fin.zero_ne_one (Prod.mk.inj hpair_eq).1.symm

/-- For any sequence `r : ℕ → ℝ` in `(0, 1]`, `pairAntiBinaryDiag r` is not in `Set.range r`. -/
theorem pairAntiBinaryDiag_notMem_range {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1) :
    pairAntiBinaryDiag r ∉ Set.range r := by
  rintro ⟨n, hn⟩
  exact pairAntiBinaryDiag_ne hr n hn.symm

/-! ### Alternative (ii): Salehi's strong-inductive paired binary construction -/

/-- Salehi's strong-inductive paired binary digit sequence (Alternative (ii)): at block `k`,
`(σ (2k), σ (2k+1))` is `(0, 1)` if extending the prior `2k`-digit sum by `2^{-(2k+2)}` differs
from the `(2k + 2)`-digit truncation of `r k`, and `(1, 0)` otherwise. -/
noncomputable def inductiveBinaryRealDiagDigits (r : ℕ → ℝ) (m : ℕ) : Fin 2 :=
  let k := m / 2
  if (∑ i ∈ (Finset.range (2 * k)).attach,
        (inductiveBinaryRealDiagDigits r i.1 : ℝ) * ((2 : ℝ) ^ (i.1 + 1))⁻¹) +
      ((2 : ℝ) ^ (2 * k + 2))⁻¹ ≠ nonterminatingTrunc 2 (r k) (2 * k + 2) then
    if m % 2 = 0 then 0 else 1
  else
    if m % 2 = 0 then 1 else 0
termination_by m
decreasing_by
  have hi : i.1 < 2 * (m / 2) := Finset.mem_range.mp i.2
  omega

private lemma sum_attach_eq_sum_ofDigitsTerm (r : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ (Finset.range m).attach,
        (inductiveBinaryRealDiagDigits r i.1 : ℝ) * ((2 : ℝ) ^ (i.1 + 1))⁻¹) =
      ∑ i ∈ Finset.range m, ofDigitsTerm (inductiveBinaryRealDiagDigits r) i :=
  Finset.sum_attach (Finset.range m)
    (fun i ↦ ofDigitsTerm (inductiveBinaryRealDiagDigits r) i)

/-- Even-index recurrence formula for `inductiveBinaryRealDiagDigits`. -/
@[simp, grind =]
theorem inductiveBinaryRealDiagDigits_even (r : ℕ → ℝ) (k : ℕ) :
    inductiveBinaryRealDiagDigits r (2 * k) =
      if (∑ i ∈ Finset.range (2 * k), ofDigitsTerm (inductiveBinaryRealDiagDigits r) i) +
          ((2 : ℝ) ^ (2 * k + 2))⁻¹ ≠ nonterminatingTrunc 2 (r k) (2 * k + 2) then
        0
      else
        1 := by
  conv_lhs => rw [inductiveBinaryRealDiagDigits]
  have hdiv : (2 * k) / 2 = k := by omega
  have hmod : (2 * k) % 2 = 0 := by omega
  rw [hdiv, sum_attach_eq_sum_ofDigitsTerm]
  simp only [hmod, ↓reduceIte]

/-- Odd-index recurrence formula for `inductiveBinaryRealDiagDigits`. -/
@[simp, grind =]
theorem inductiveBinaryRealDiagDigits_odd (r : ℕ → ℝ) (k : ℕ) :
    inductiveBinaryRealDiagDigits r (2 * k + 1) =
      if (∑ i ∈ Finset.range (2 * k), ofDigitsTerm (inductiveBinaryRealDiagDigits r) i) +
          ((2 : ℝ) ^ (2 * k + 2))⁻¹ ≠ nonterminatingTrunc 2 (r k) (2 * k + 2) then
        1
      else
        0 := by
  conv_lhs => rw [inductiveBinaryRealDiagDigits]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  rw [hdiv, sum_attach_eq_sum_ofDigitsTerm]
  simp only [hmod, ↓reduceIte]

/-- Block-pair recurrence `(σ_{2k}, σ_{2k+1}) ∈ {(0, 1), (1, 0)}` for
`inductiveBinaryRealDiagDigits`. -/
theorem inductiveBinaryRealDiagDigits_pair (r : ℕ → ℝ) (k : ℕ) :
    (inductiveBinaryRealDiagDigits r (2 * k), inductiveBinaryRealDiagDigits r (2 * k + 1)) =
      if (∑ i ∈ Finset.range (2 * k), ofDigitsTerm (inductiveBinaryRealDiagDigits r) i) +
          ((2 : ℝ) ^ (2 * k + 2))⁻¹ ≠ nonterminatingTrunc 2 (r k) (2 * k + 2) then
        (0, 1)
      else
        (1, 0) := by
  rw [inductiveBinaryRealDiagDigits_even, inductiveBinaryRealDiagDigits_odd]
  split_ifs <;> rfl

/-- Salehi's strong-inductive paired binary real `σ = ∑_{n ≥ 1} σ_n 2^{-n}` (Alternative (ii)). -/
@[expose] noncomputable def inductiveBinaryRealDiag (r : ℕ → ℝ) : ℝ :=
  ofDigits (inductiveBinaryRealDiagDigits r)

/-- Definitional expansion of `inductiveBinaryRealDiag`. -/
theorem inductiveBinaryRealDiag_def (r : ℕ → ℝ) :
    inductiveBinaryRealDiag r = ofDigits (inductiveBinaryRealDiagDigits r) :=
  rfl

private lemma inductiveBinaryRealDiagDigits_pair_or (r : ℕ → ℝ) (k : ℕ) :
    (inductiveBinaryRealDiagDigits r (2 * k), inductiveBinaryRealDiagDigits r (2 * k + 1)) =
        (0, 1) ∨
      (inductiveBinaryRealDiagDigits r (2 * k), inductiveBinaryRealDiagDigits r (2 * k + 1)) =
        (1, 0) := by
  rw [inductiveBinaryRealDiagDigits_pair]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `inductiveBinaryRealDiagDigits r` is never ultimately `0`. -/
theorem not_isTerminatingDigits_inductiveBinaryRealDiagDigits (r : ℕ → ℝ) :
    ¬ IsTerminatingDigits (inductiveBinaryRealDiagDigits r) :=
  not_isTerminatingDigits_of_pair_zero_one (inductiveBinaryRealDiagDigits_pair_or r)

/-- `inductiveBinaryRealDiagDigits r` is proper (never ultimately `1`). -/
theorem isProperDigits_inductiveBinaryRealDiagDigits (r : ℕ → ℝ) :
    IsProperDigits (inductiveBinaryRealDiagDigits r) :=
  isProperDigits_of_pair_zero_one (inductiveBinaryRealDiagDigits_pair_or r)

/-- Salehi's strong-inductive binary real `inductiveBinaryRealDiag r` lies in `[1 / 3, 2 / 3]`. -/
theorem inductiveBinaryRealDiag_mem_Icc (r : ℕ → ℝ) :
    inductiveBinaryRealDiag r ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  rw [inductiveBinaryRealDiag_def]
  exact ofDigits_mem_Icc_of_pair_zero_one (inductiveBinaryRealDiagDigits_pair_or r)

/-- Salehi's strong-inductive binary real `inductiveBinaryRealDiag r` lies in `(0, 1]`. -/
theorem inductiveBinaryRealDiag_mem_Ioc (r : ℕ → ℝ) :
    inductiveBinaryRealDiag r ∈ Set.Ioc (0 : ℝ) 1 := by
  have h := inductiveBinaryRealDiag_mem_Icc r
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- At every block `n`, the `(2n + 2)`-digit binary truncation of `inductiveBinaryRealDiag r`
differs from the `(2n + 2)`-digit binary truncation of `r n`. -/
theorem nonterminatingTrunc_inductiveBinaryRealDiag_ne (r : ℕ → ℝ) (n : ℕ) :
    nonterminatingTrunc 2 (inductiveBinaryRealDiag r) (2 * n + 2) ≠
      nonterminatingTrunc 2 (r n) (2 * n + 2) := by
  have hd : nonterminatingDigits 2 (inductiveBinaryRealDiag r) =
      inductiveBinaryRealDiagDigits r := by
    rw [inductiveBinaryRealDiag_def]
    exact nonterminatingDigits_ofDigits one_lt_two
      (not_isTerminatingDigits_inductiveBinaryRealDiagDigits r)
  rw [nonterminatingTrunc_apply, hd, Finset.sum_range_succ, Finset.sum_range_succ,
    ofDigitsTerm_eq, ofDigitsTerm_eq, inductiveBinaryRealDiagDigits_even,
    inductiveBinaryRealDiagDigits_odd]
  split_ifs with hne
  · simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Fin.val_one, Nat.cast_one,
      one_mul, Nat.cast_ofNat]
    exact hne
  · push Not at hne
    have hpow_pos : 0 < ((2 : ℝ) ^ (2 * n + 2))⁻¹ := by positivity
    have htwo : ((2 : ℝ) ^ (2 * n + 1))⁻¹ = 2 * ((2 : ℝ) ^ (2 * n + 2))⁻¹ := by
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ, mul_inv]
      ring
    simp only [Fin.val_one, Nat.cast_one, one_mul, Fin.val_zero, Nat.cast_zero, zero_mul,
      add_zero, Nat.cast_ofNat]
    rw [htwo]
    linarith

/-- For any sequence `r : ℕ → ℝ` in `(0, 1]`, Salehi's strong-inductive binary real
`inductiveBinaryRealDiag r` differs from every `r n`. -/
theorem inductiveBinaryRealDiag_ne {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    inductiveBinaryRealDiag r ≠ r n := by
  intro heq
  have hof : ofDigits (inductiveBinaryRealDiagDigits r) =
      ofDigits (nonterminatingDigits 2 (r n)) := by
    rw [← inductiveBinaryRealDiag_def]
    exact heq.trans (ofDigits_nonterminatingDigits one_lt_two (hr n)).symm
  have hd_eq : inductiveBinaryRealDiagDigits r = nonterminatingDigits 2 (r n) :=
    eq_of_ofDigits_eq_of_not_isTerminatingDigits one_lt_two
      (not_isTerminatingDigits_inductiveBinaryRealDiagDigits r)
      (not_isTerminatingDigits_nonterminatingDigits one_lt_two (hr n)) hof
  have htrunc_eq : nonterminatingTrunc 2 (inductiveBinaryRealDiag r) (2 * n + 2) =
      nonterminatingTrunc 2 (r n) (2 * n + 2) := by
    rw [nonterminatingTrunc_apply, nonterminatingTrunc_apply, inductiveBinaryRealDiag_def,
      nonterminatingDigits_ofDigits one_lt_two
        (not_isTerminatingDigits_inductiveBinaryRealDiagDigits r),
      hd_eq]
  exact nonterminatingTrunc_inductiveBinaryRealDiag_ne r n htrunc_eq

/-- For any sequence `r : ℕ → ℝ` in `(0, 1]`, `inductiveBinaryRealDiag r` does not belong to
`Set.range r`. -/
theorem inductiveBinaryRealDiag_notMem_range {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1) :
    inductiveBinaryRealDiag r ∉ Set.range r := by
  rintro ⟨n, hn⟩
  exact inductiveBinaryRealDiag_ne hr n hn.symm

/-! ### Non-degenerate joint-hypothesis witness -/

/-- Concrete non-degenerate joint-hypothesis witness on the non-constant sequence
`fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)`, verifying that every term belongs to `(0, 1]` and that
`hinzBinaryDiag`, `pairAntiBinaryDiag`, and `inductiveBinaryRealDiag` all avoid its range. -/
theorem harmonicSeq_binaryDiag_witness :
    (∀ i : ℕ, (1 : ℝ) / ((i : ℝ) + 1) ∈ Set.Ioc (0 : ℝ) 1) ∧
      hinzBinaryDiag (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∉
        Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∧
      pairAntiBinaryDiag (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∉
        Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∧
      inductiveBinaryRealDiag (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∉
        Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  let r : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hr : ∀ i : ℕ, r i ∈ Set.Ioc (0 : ℝ) 1 := fun i ↦ by
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hle1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact ⟨div_pos zero_lt_one hpos, (div_le_one hpos).mpr hle1⟩
  exact ⟨hr, hinzBinaryDiag_notMem_range hr, pairAntiBinaryDiag_notMem_range hr,
    inductiveBinaryRealDiag_notMem_range hr⟩

end Papers.arxiv_2510_15321
