module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15923.PLRSMinimality

import Mathlib.Data.Finsupp.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PLRS Summand Minimality Counterexample and Sharpness Witness

This module formalizes a genuine Positive Linear Recurrence Sequence (PLRS) counterexample to the
converse ("only if") direction of Theorem 3.14 (`arXiv:2510.15923v2`, lines 914–916), together
with a sharpness witness showing that dropping weak decrease can violate summand minimality.

## Main declarations

* `Papers.«arxiv-2510.15923».binaryPLRSSignature`: the PLRS signature `σ = (1, 2)`, whose
  sequence satisfies `H_n = 2^{n-1}` (`plrsSeq_binaryPLRSSignature`).
* `Papers.«arxiv-2510.15923».isSummandMinimalPLRS_binaryPLRSSignature`,
  `Papers.«arxiv-2510.15923».not_antitone_binaryPLRSSignature`,
  `Papers.«arxiv-2510.15923».not_antitone_of_isSummandMinimalPLRS_counterexample`: proof that
  `σ = (1, 2)` is summand minimal despite `c₁ = 1 < 2 = c₂`.
* `Papers.«arxiv-2510.15923».oneThreePLRSSignature`,
  `Papers.«arxiv-2510.15923».not_isSummandMinimalPLRS_oneThreePLRSSignature`: sharpness witness
  `σ = (1, 3)` (`H₁ = 1, H₂ = 2, H₃ = 5`), which fails summand minimality at `N = 4`.

## Source correspondence

* Theorem 3.14 (`arXiv:2510.15923v2`, lines 914–916):
  `not_antitone_of_isSummandMinimalPLRS_counterexample` refutes the necessity ("only if")
  direction quoted in Theorem 3.14; `not_isSummandMinimalPLRS_oneThreePLRSSignature` shows that
  arbitrary non-antitone signatures need not be summand minimal.
-/

public section

namespace Papers.arxiv_2510_15923

/-! ### Section 1: Concrete PLRS Signatures `(1, 2)` and `(1, 3)` -/

/-- The binary PLRS signature `σ = (1, 2)`, whose sequence `H_n = 2^{n-1}` is summand minimal
despite `c₁ = 1 < 2 = c₂`. -/
def binaryPLRSSignature : PLRSSignature where
  length := 2
  coeffs := fun i ↦ if i.1 = 0 then 1 else 2
  length_pos := by decide
  head_pos := by decide
  last_pos := by decide

@[simp, grind =]
theorem binaryPLRSSignature_length : binaryPLRSSignature.length = 2 := by rfl

@[simp, grind =]
theorem binaryPLRSSignature_coeffs (i : Fin binaryPLRSSignature.length) :
    binaryPLRSSignature.coeffs i = if i.1 = 0 then 1 else 2 := by rfl

/-- The PLRS signature `σ = (1, 3)`, which fails summand minimality at `N = 4`. -/
def oneThreePLRSSignature : PLRSSignature where
  length := 2
  coeffs := fun i ↦ if i.1 = 0 then 1 else 3
  length_pos := by decide
  head_pos := by decide
  last_pos := by decide

@[simp, grind =]
theorem oneThreePLRSSignature_length : oneThreePLRSSignature.length = 2 := by rfl

@[simp, grind =]
theorem oneThreePLRSSignature_coeffs (i : Fin oneThreePLRSSignature.length) :
    oneThreePLRSSignature.coeffs i = if i.1 = 0 then 1 else 3 := by rfl

/-! ### Section 2: Counterexample to the Converse Direction of Theorem 3.14 -/

/-- For `σ = (1, 2)`, the PLRS sequence equals the powers of two `H_n = 2^{n-1}` for all
`1 ≤ n`. -/
theorem plrsSeq_binaryPLRSSignature {n : ℕ} (hn : 1 ≤ n) :
    plrsSeq binaryPLRSSignature n = 2 ^ (n - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · omega
    · simp
    · rw [plrsSeq_succ_range_of_lt binaryPLRSSignature le_rfl (by decide : 1 < 2),
        Finset.sum_range_one, coeffAt_of_lt binaryPLRSSignature (by decide : 0 < 2)]
      simp
    · rw [plrsSeq_succ_range_of_le binaryPLRSSignature (by omega : 2 ≤ m + 2),
        binaryPLRSSignature_length, Finset.sum_range_succ, Finset.sum_range_one,
        coeffAt_of_lt binaryPLRSSignature (by decide : 0 < 2),
        coeffAt_of_lt binaryPLRSSignature (by decide : 1 < 2)]
      have h1 := ih (m + 2) (by omega) (by omega)
      have h2 := ih (m + 1) (by omega) (by omega)
      simp only [binaryPLRSSignature_coeffs, ↓reduceIte, one_mul, one_ne_zero]
      have hs1 : m + 2 - 0 = m + 2 := rfl
      have hs2 : m + 2 - 1 = m + 1 := by omega
      rw [hs1, hs2, h1, h2]
      have hp1 : m + 2 - 1 = m + 1 := by omega
      have hp2 : m + 1 - 1 = m := by omega
      have hp3 : m + 3 - 1 = m + 2 := by omega
      rw [hp1, hp2, hp3]
      ring

private def binPopcount : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let m := n + 1
    m % 2 + binPopcount (m / 2)

private theorem binPopcount_eq (n : ℕ) :
    binPopcount n = if n = 0 then 0 else n % 2 + binPopcount (n / 2) := by
  rcases n with _ | n
  · simp [binPopcount]
  · simp [binPopcount]

private theorem binPopcount_add_le (x y : ℕ) :
    binPopcount (x + y) ≤ binPopcount x + binPopcount y := by
  suffices h : ∀ (s x y : ℕ), x + y = s → binPopcount (x + y) ≤ binPopcount x + binPopcount y from
    h (x + y) x y rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x y hxy
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hx0 hy0
      simp [binPopcount]
    · by_cases hcarry : x % 2 + y % 2 < 2
      · have hmod : (x + y) % 2 = x % 2 + y % 2 := by omega
        have hdiv : (x + y) / 2 = x / 2 + y / 2 := by omega
        have hlt : x / 2 + y / 2 < s := by omega
        have ih_xy := ih (x / 2 + y / 2) hlt (x / 2) (y / 2) rfl
        rw [binPopcount_eq (x + y), ite_eq_right (by omega), hmod, hdiv]
        have hx_eq : binPopcount x = x % 2 + binPopcount (x / 2) := by
          rcases Nat.eq_zero_or_pos x with rfl | hx
          · simp [binPopcount]
          · rw [binPopcount_eq x, ite_eq_right (by omega)]
        have hy_eq : binPopcount y = y % 2 + binPopcount (y / 2) := by
          rcases Nat.eq_zero_or_pos y with rfl | hy
          · simp [binPopcount]
          · rw [binPopcount_eq y, ite_eq_right (by omega)]
        omega
      · have h2 : x % 2 = 1 ∧ y % 2 = 1 := by omega
        have hmod : (x + y) % 2 = 0 := by omega
        have hdiv : (x + y) / 2 = x / 2 + 1 + y / 2 := by omega
        have hlt1 : x / 2 + 1 + y / 2 < s := by omega
        have hlt2 : x / 2 + 1 < s := by omega
        have ih1 := ih (x / 2 + 1 + y / 2) hlt1 (x / 2 + 1) (y / 2) rfl
        have ih2 := ih (x / 2 + 1) hlt2 (x / 2) 1 rfl
        have hpop1 : binPopcount 1 = 1 := by simp [binPopcount]
        have hx_eq : binPopcount x = 1 + binPopcount (x / 2) := by
          rw [binPopcount_eq x, ite_eq_right (by omega), h2.1]
        have hy_eq : binPopcount y = 1 + binPopcount (y / 2) := by
          rw [binPopcount_eq y, ite_eq_right (by omega), h2.2]
        rw [binPopcount_eq (x + y), ite_eq_right (by omega), hmod, hdiv]
        omega

private theorem binPopcount_two_pow (k : ℕ) : binPopcount (2 ^ k) = 1 := by
  induction k with
  | zero => rw [pow_zero, binPopcount_eq]; simp [binPopcount]
  | succ k ih =>
    have hpos : 2 ^ (k + 1) ≠ 0 := by positivity
    rw [binPopcount_eq, ite_eq_right hpos]
    have hmod : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
    rw [hmod, hdiv, zero_add, ih]

private theorem binPopcount_mul_le (c x : ℕ) :
    binPopcount (c * x) ≤ c * binPopcount x := by
  induction c with
  | zero => simp [binPopcount]
  | succ c ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact le_trans (binPopcount_add_le (c * x) x) (Nat.add_le_add_right ih _)

private theorem isLegalPLRSWord_binary_le_one {a : List ℕ}
    (ha : IsLegalPLRSWord binaryPLRSSignature a) : ∀ x ∈ a, x ≤ 1 := by
  induction ha with
  | nil => simp
  | full m hm_pos hm_lt =>
    have hm1 : m = 1 := by simp at hm_lt; omega
    subst hm1
    simp
  | block s hs q hq_lt hq_pos ℓ hb ih =>
    simp only [binaryPLRSSignature_length] at hs
    intro x hx
    simp only [List.mem_append, List.mem_ofFn, List.mem_singleton, List.mem_replicate] at hx
    rcases hx with ((⟨i, rfl⟩ | rfl) | ⟨_, rfl⟩) | hxb
    · have hi0 : i.1 = 0 := by omega
      simp [hi0]
    · rcases s with _ | s'
      · have hx1 : x < 1 := by simpa using hq_lt
        omega
      · have hs1 : s' = 0 := by omega
        subst hs1
        have hx2 : x < 2 := by simpa using hq_lt
        omega
    · exact Nat.zero_le 1
    · exact ih x hxb

private theorem binary_word_snoc_val (u : List ℕ) (x : ℕ) :
    plrsWordVal binaryPLRSSignature (u ++ [x]) =
      2 * plrsWordVal binaryPLRSSignature u + x := by
  induction u with
  | nil => simp
  | cons y ys ih =>
    simp only [List.cons_append, plrsWordVal_cons, List.length_append, List.length_singleton]
    rw [ih]
    have h1 := plrsSeq_binaryPLRSSignature (n := ys.length + 1 + 1) (by omega)
    have h2 := plrsSeq_binaryPLRSSignature (n := ys.length + 1) (by omega)
    rw [h1, h2]
    have hp1 : ys.length + 1 + 1 - 1 = ys.length + 1 := by omega
    have hp2 : ys.length + 1 - 1 = ys.length := by omega
    rw [hp1, hp2, pow_succ]
    ring

private theorem sum_eq_binPopcount_of_le_one (a : List ℕ) (hle : ∀ x ∈ a, x ≤ 1) :
    a.sum = binPopcount (plrsWordVal binaryPLRSSignature a) := by
  induction a using List.reverseRecOn with
  | nil => simp [binPopcount]
  | append_singleton u x ih =>
    have hu_le : ∀ y ∈ u, y ≤ 1 := fun y hy ↦ hle y (by simp [hy])
    have hx_le : x ≤ 1 := hle x (by simp)
    rw [List.sum_append, List.sum_singleton, ih hu_le, binary_word_snoc_val]
    set V := plrsWordVal binaryPLRSSignature u
    rcases Nat.eq_zero_or_pos V with hV0 | hVpos
    · rw [hV0]
      rcases x with _ | _ | x'
      · simp [binPopcount]
      · simp [binPopcount]
      · omega
    · have hne : 2 * V + x ≠ 0 := by omega
      rw [binPopcount_eq (2 * V + x), ite_eq_right hne]
      have hmod : (2 * V + x) % 2 = x := by omega
      have hdiv : (2 * V + x) / 2 = V := by omega
      rw [hmod, hdiv]
      omega

/-- The binary PLRS `σ = (1, 2)` is summand minimal for all positive integers `N`. -/
theorem isSummandMinimalPLRS_binaryPLRSSignature :
    IsSummandMinimalPLRS binaryPLRSSignature := by
  rw [isSummandMinimalPLRS_iff]
  have hnd : binaryPLRSSignature.IsNonDegenerate :=
    PLRSSignature.isNonDegenerate_of_two_le_length (by decide)
  refine ⟨hnd, fun N hN d hd_pos hd_val ↦ ?_⟩
  have hleg := isLegalPLRSWord_plrsGreedy hnd N
  have hval := plrsWordVal_plrsGreedy hnd N
  have hsum_pop : (plrsGreedy binaryPLRSSignature N).sum = binPopcount N := by
    conv_rhs => rw [← hval]
    exact sum_eq_binPopcount_of_le_one _ (isLegalPLRSWord_binary_le_one hleg)
  rw [hsum_pop, ← hd_val]
  have hsub : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) →
      binPopcount (∑ i ∈ s, d i * plrsSeq binaryPLRSSignature i) ≤ ∑ i ∈ s, d i := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp [binPopcount]
    | cons a t hat ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have ha1 : 1 ≤ a := hs a (Finset.mem_cons_self a t)
      have ht1 : ∀ i ∈ t, 1 ≤ i := fun i hi ↦ hs i (Finset.mem_cons.mpr (Or.inr hi))
      calc
        binPopcount (d a * plrsSeq binaryPLRSSignature a +
            ∑ i ∈ t, d i * plrsSeq binaryPLRSSignature i)
          ≤ binPopcount (d a * plrsSeq binaryPLRSSignature a) +
              binPopcount (∑ i ∈ t, d i * plrsSeq binaryPLRSSignature i) :=
            binPopcount_add_le _ _
        _ ≤ d a * binPopcount (plrsSeq binaryPLRSSignature a) + ∑ i ∈ t, d i :=
            Nat.add_le_add (binPopcount_mul_le _ _) (ih ht1)
        _ = d a + ∑ i ∈ t, d i := by
            rw [plrsSeq_binaryPLRSSignature ha1, binPopcount_two_pow, mul_one]
  exact hsub d.support hd_pos

/-- `binaryPLRSSignature` (`σ = (1, 2)`) is not weakly decreasing (`c₁ = 1 < 2 = c₂`). -/
theorem not_antitone_binaryPLRSSignature : ¬ Antitone binaryPLRSSignature.coeffs := by
  intro hanti
  have h := hanti (a := (⟨0, by decide⟩ : Fin 2)) (b := (⟨1, by decide⟩ : Fin 2)) (by decide)
  change binaryPLRSSignature.coeffs ⟨1, by decide⟩ ≤ binaryPLRSSignature.coeffs ⟨0, by decide⟩ at h
  simp at h

/-- Counterexample to the necessity of weak decrease for PLRS summand minimality: there exists a
genuine PLRS signature (`σ = (1, 2)`, generating `H_n = 2^{n-1}`) that is summand minimal yet
violates `c₁ ≥ c₂ ≥ ⋯ ≥ c_L`. -/
theorem not_antitone_of_isSummandMinimalPLRS_counterexample :
    ∃ σ : PLRSSignature, IsSummandMinimalPLRS σ ∧ ¬ Antitone σ.coeffs :=
  ⟨binaryPLRSSignature, isSummandMinimalPLRS_binaryPLRSSignature,
    not_antitone_binaryPLRSSignature⟩

/-! ### Section 3: Sharpness Witness `(1, 3)` Failing Summand Minimality -/

/-- Sharpness witness: the non-antitone PLRS signature `σ = (1, 3)` (`H₁ = 1, H₂ = 2, H₃ = 5`)
fails summand minimality at `N = 4` (`4 = 2 * H₂` uses `2` summands, whereas its unique legal
decomposition `[1, 2]` corresponding to `1 * H₂ + 2 * H₁` uses `3` summands). -/
theorem not_isSummandMinimalPLRS_oneThreePLRSSignature :
    ¬ IsSummandMinimalPLRS oneThreePLRSSignature := by
  rw [isSummandMinimalPLRS_iff]
  rintro ⟨hnd, hmin⟩
  have hH2 : plrsSeq oneThreePLRSSignature 2 = 2 := by
    rw [plrsSeq_succ_range_of_lt oneThreePLRSSignature le_rfl (by decide : 1 < 2),
      Finset.sum_range_one, coeffAt_of_lt oneThreePLRSSignature (by decide : 0 < 2)]
    simp
  have hleg_12 : IsLegalPLRSWord oneThreePLRSSignature [1, 2] := by
    have hb : IsLegalPLRSWord oneThreePLRSSignature
        ((List.ofFn fun i : Fin 1 ↦
          oneThreePLRSSignature.coeffs ⟨i.1, Nat.lt_trans i.2 (by decide : 1 < 2)⟩) ++
          [2] ++ List.replicate 0 0 ++ []) :=
      IsLegalPLRSWord.block 1 (by decide) 2 (by decide) (by omega) 0 IsLegalPLRSWord.nil
    have heq : (List.ofFn fun i : Fin 1 ↦
        oneThreePLRSSignature.coeffs ⟨i.1, Nat.lt_trans i.2 (by decide : 1 < 2)⟩) ++
        [2] ++ List.replicate 0 0 ++ [] = [1, 2] := by
      simp
    exact heq ▸ hb
  have hval_12 : plrsWordVal oneThreePLRSSignature [1, 2] = 4 := by
    simp [hH2]
  have hgreedy : plrsGreedy oneThreePLRSSignature 4 = [1, 2] :=
    ((isLegalPLRSWord_and_plrsWordVal_eq_iff hnd).mp ⟨hleg_12, hval_12⟩).symm
  let d : ℕ →₀ ℕ := Finsupp.single 2 2
  have hsupp : d.support = {2} := Finsupp.support_single 2 (by decide : (2 : ℕ) ≠ 0)
  have hd_pos : ∀ i ∈ d.support, 1 ≤ i := by
    intro i hi
    rw [hsupp, Finset.mem_singleton] at hi
    omega
  have hd_val : ∑ i ∈ d.support, d i * plrsSeq oneThreePLRSSignature i = 4 := by
    rw [hsupp, Finset.sum_singleton]
    simp [d, hH2]
  have hle := hmin 4 (by omega) d hd_pos hd_val
  rw [hgreedy, hsupp, Finset.sum_singleton] at hle
  simp [d] at hle

end Papers.arxiv_2510_15923
