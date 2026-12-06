module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhan Habib, "Simple Quantum Algorithm for
   Approximate $k$-Mismatch Problem", arXiv:2510.02399 (v1), https://arxiv.org/abs/2510.02399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic Definitions for Approximate $k$-Mismatch

This module formalizes the foundational definitions from Sections 2 and 3 of Ruhan Habib,
*"Simple Quantum Algorithm for Approximate $k$-Mismatch Problem"* (`arXiv:2510.02399v1`):

- Integer and real intervals (`main.tex:282-298`).
- Strings, $0$-based substrings, and extended-natural Hamming distance $\delta_H(A, B)$
  (`main.tex:324-340`), wired directly to Mathlib's `hammingDist`.
- $r$-mismatch and the $k$-mismatch matching problem (`main.tex:350-362`).
- Least power of two at least $m$, used in Algorithms 4 and 5 (`main.tex:692`, `main.tex:832`).
- The explicit elementary quantum gate set (1-, 2-, and 3-qubit gates) on `Cslib.Quantum.Circuit`
  used to certify exact circuit-size and oracle-query bounds.

## Main definitions

- `Papers.arxiv_2510_02399.hammingDistance`: Hamming distance $\delta_H(A, B)$ in
  $\mathbb{N}_\infty$.
- `Papers.arxiv_2510_02399.substring`: $0$-based half-open substring $S[i..j)$.
- `Papers.arxiv_2510_02399.IsRMismatch`, `Papers.arxiv_2510_02399.HasKMismatch`: $r$-mismatch
  and $k$-mismatch decision predicates.
- `Papers.arxiv_2510_02399.nextPow2`: smallest power of $2$ at least $m$.
- `Papers.arxiv_2510_02399.ElementaryGateSet`: explicit elementary quantum gate basis of arity
  $\le 3$ over `Cslib.Quantum.Gate`.
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib.Quantum Finset

/-! ### Integer and real intervals (`main.tex:282-298`) -/

/-- Closed integer interval `[L..R] = {x ∈ ℤ : L ≤ x ≤ R}` (`main.tex:284`). -/
abbrev intIcc (L R : ℤ) : Set ℤ := Set.Icc L R

/-- Half-open integer interval `[L..R) = [L..R] \ {R}` (`main.tex:285`). -/
abbrev intIco (L R : ℤ) : Set ℤ := Set.Ico L R

/-- Half-open integer interval `(L..R] = [L..R] \ {L}` (`main.tex:286`). -/
abbrev intIoc (L R : ℤ) : Set ℤ := Set.Ioc L R

/-- Open integer interval `(L..R) = [L..R] \ {L, R}` (`main.tex:287`). -/
abbrev intIoo (L R : ℤ) : Set ℤ := Set.Ioo L R

/-- Closed real interval `[L, R]` (`main.tex:289`). -/
abbrev realIcc (L R : ℝ) : Set ℝ := Set.Icc L R

/-- Half-open real interval `[L, R)` (`main.tex:290`). -/
abbrev realIco (L R : ℝ) : Set ℝ := Set.Ico L R

/-- Half-open real interval `(L, R]` (`main.tex:291`). -/
abbrev realIoc (L R : ℝ) : Set ℝ := Set.Ioc L R

/-- Open real interval `(L, R)` (`main.tex:292`). -/
abbrev realIoo (L R : ℝ) : Set ℝ := Set.Ioo L R

/-- `[L..R) = [L..R] \ {R}` for integers `L, R` (`main.tex:285`). -/
theorem intIco_eq_diff (L R : ℤ) : intIco L R = intIcc L R \ {R} := by
  ext x
  simp only [intIco, intIcc, Set.mem_Ico, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
  omega

/-- `(L..R] = [L..R] \ {L}` for integers `L, R` (`main.tex:286`). -/
theorem intIoc_eq_diff (L R : ℤ) : intIoc L R = intIcc L R \ {L} := by
  ext x
  simp only [intIoc, intIcc, Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
  omega

/-- `(L..R) = [L..R] \ {L, R}` for integers `L, R` (`main.tex:287`). -/
theorem intIoo_eq_diff (L R : ℤ) : intIoo L R = intIcc L R \ {L, R} := by
  ext x
  simp only [intIoo, intIcc, Set.mem_Ioo, Set.mem_sdiff, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  omega

/-- `[L, R) = [L, R] \ {R}` for reals `L, R` (`main.tex:290`). -/
theorem realIco_eq_diff (L R : ℝ) : realIco L R = realIcc L R \ {R} := by
  ext x
  simp only [realIco, realIcc, Set.mem_Ico, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, lt_of_le_of_ne h2 h3⟩⟩

/-- `(L, R] = [L, R] \ {L}` for reals `L, R` (`main.tex:291`). -/
theorem realIoc_eq_diff (L R : ℝ) : realIoc L R = realIcc L R \ {L} :=
  Set.Icc_sdiff_left.symm

/-- `(L, R) = [L, R] \ {L, R}` for reals `L, R` (`main.tex:292`). -/
theorem realIoo_eq_diff (L R : ℝ) : realIoo L R = realIcc L R \ {L, R} :=
  Set.Icc_sdiff_both.symm

/-! ### Strings, substrings, and Hamming distance (`main.tex:324-340`) -/

/-- The $0$-based half-open substring `S[i..j)` of `S` (`main.tex:326`). -/
@[expose] def substring {α : Type*} (S : List α) (i j : ℕ) : List α :=
  (S.drop i).take (j - i)

/-- Length of `substring S i j` when `i ≤ j ≤ S.length`. -/
@[simp] theorem length_substring {α : Type*} (S : List α) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ S.length) : (substring S i j).length = j - i := by
  simp only [substring, List.length_take, List.length_drop]
  omega

/-- Element access on `substring S i j` when `k < j - i` and `j ≤ S.length`. -/
theorem getElem_substring {α : Type*} (S : List α) {i j k : ℕ}
    (hk : k < (substring S i j).length) :
    (substring S i j)[k] = S[i + k]'(by
      simp only [substring, List.length_take, List.length_drop] at hk
      omega) := by
  simp [substring]

/-- The extended-natural Hamming distance `δ_H(A, B)` between two strings `A, B : List α`
(`main.tex:330-340`): returns `|{i ∈ [0..|A|) : A[i] ≠ B[i]}|` (via Mathlib's `hammingDist`)
when `|A| = |B|`, and `⊤` (`∞`) when `|A| ≠ |B|`. -/
def hammingDistance {α : Type*} [DecidableEq α] (A B : List α) : ℕ∞ :=
  if h : A.length = B.length then
    (hammingDist (fun i : Fin A.length ↦ A[i]) (fun i : Fin A.length ↦ B[i.cast h]) : ℕ∞)
  else ⊤

/-- When `A` and `B` have equal length, `hammingDistance A B` equals Mathlib's `hammingDist`. -/
theorem hammingDistance_of_length_eq {α : Type*} [DecidableEq α] {A B : List α}
    (h : A.length = B.length) :
    hammingDistance A B =
      (hammingDist (fun i : Fin A.length ↦ A[i]) (fun i : Fin A.length ↦ B[i.cast h]) : ℕ∞) := by
  simp [hammingDistance, h]

/-- When `A` and `B` have different lengths, `hammingDistance A B = ⊤` (`∞`). -/
theorem hammingDistance_of_length_ne {α : Type*} [DecidableEq α] {A B : List α}
    (h : A.length ≠ B.length) : hammingDistance A B = ⊤ := by
  simp [hammingDistance, h]

/-- Explicit mismatch-count formula `δ_H(A, B) = |{i ∈ [0..|A|) : A[i] ≠ B[i]}|` when
`|A| = |B|` (`main.tex:336`). -/
theorem hammingDistance_eq_card_filter {α : Type*} [DecidableEq α] {A B : List α}
    (h : A.length = B.length) :
    hammingDistance A B =
      ((univ.filter fun i : Fin A.length ↦ A[i] ≠ B[i.cast h]).card : ℕ∞) := by
  rw [hammingDistance_of_length_eq h, hammingDist]

/-- Symmetry of `hammingDistance`. -/
theorem hammingDistance_symm {α : Type*} [DecidableEq α] (A B : List α) :
    hammingDistance A B = hammingDistance B A := by
  by_cases h : A.length = B.length
  · rw [hammingDistance_eq_card_filter h, hammingDistance_eq_card_filter h.symm]
    congr 1
    refine Finset.card_bij (fun i _ ↦ i.cast h) (fun i hi ↦ ?_) (fun _ _ _ _ hij ↦ ?_)
      (fun j hj ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact Ne.symm hi
    · exact Fin.ext (by simpa using congrArg Fin.val hij)
    · refine ⟨j.cast h.symm, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact Ne.symm hj
  · rw [hammingDistance_of_length_ne h, hammingDistance_of_length_ne (Ne.symm h)]

/-- Every string has Hamming distance `0` from itself. -/
@[simp] theorem hammingDistance_self {α : Type*} [DecidableEq α] (A : List α) :
    hammingDistance A A = 0 := by
  rw [hammingDistance_of_length_eq rfl]
  simp

/-- Equal-length strings have Hamming distance at most their common length. -/
theorem hammingDistance_le_length {α : Type*} [DecidableEq α] {A B : List α}
    (h : A.length = B.length) : hammingDistance A B ≤ A.length := by
  rw [hammingDistance_of_length_eq h]
  exact_mod_cast (hammingDist_le_card_fintype (x := fun i : Fin A.length ↦ A[i])
    (y := fun i : Fin A.length ↦ B[i.cast h])).trans (by simp)

/-! ### The $k$-mismatch and approximate $k$-mismatch predicates (`main.tex:350-362`) -/

/-- A string `T'` is an `r`-mismatch of `P` if `δ_H(T', P) ≤ r` (in particular `|T'| = |P|`)
(`main.tex:358-359`). -/
def IsRMismatch {α : Type*} [DecidableEq α] (T' P : List α) (r : ℝ) : Prop :=
  ∃ d : ℕ, hammingDistance T' P = d ∧ (d : ℝ) ≤ r

/-- Characterization of `IsRMismatch` for equal-length strings. -/
theorem isRMismatch_iff_of_length_eq {α : Type*} [DecidableEq α] {T' P : List α}
    (h : T'.length = P.length) (r : ℝ) :
    IsRMismatch T' P r ↔
      (hammingDist (fun i : Fin T'.length ↦ T'[i])
        (fun i : Fin T'.length ↦ P[i.cast h]) : ℝ) ≤ r := by
  constructor
  · rintro ⟨d, hd, hdr⟩
    rw [hammingDistance_of_length_eq h, Nat.cast_inj] at hd
    rwa [hd]
  · intro hdr
    exact ⟨hammingDist (fun i : Fin T'.length ↦ T'[i])
      (fun i : Fin T'.length ↦ P[i.cast h]), hammingDistance_of_length_eq h, hdr⟩

/-- Existence of a `k`-mismatch substring `T[i..i+m)` of `T` against `P` (`main.tex:350-357`). -/
def HasKMismatch {α : Type*} [DecidableEq α] (T P : List α) (k : ℕ) : Prop :=
  ∃ i : ℕ, i + P.length ≤ T.length ∧
    hammingDistance (substring T i (i + P.length)) P ≤ k

/-- Characterization of `HasKMismatch T P k` as existence of an in-bounds `k`-mismatch alignment. -/
theorem hasKMismatch_iff {α : Type*} [DecidableEq α] (T P : List α) (k : ℕ) :
    HasKMismatch T P k ↔
      ∃ i : ℕ, i + P.length ≤ T.length ∧
        hammingDistance (substring T i (i + P.length)) P ≤ k :=
  Iff.rfl

/-- Existence of an `r`-mismatch substring `T[i..i+m)` of `T` against `P`. -/
def HasRMismatch {α : Type*} [DecidableEq α] (T P : List α) (r : ℝ) : Prop :=
  ∃ i : ℕ, i + P.length ≤ T.length ∧
    IsRMismatch (substring T i (i + P.length)) P r

/-- Characterization of `HasRMismatch T P r` as existence of an in-bounds `r`-mismatch alignment. -/
theorem hasRMismatch_iff {α : Type*} [DecidableEq α] (T P : List α) (r : ℝ) :
    HasRMismatch T P r ↔
      ∃ i : ℕ, i + P.length ≤ T.length ∧
        IsRMismatch (substring T i (i + P.length)) P r :=
  Iff.rfl

/-! ### Least power of two at least `m` (`main.tex:692`, `main.tex:832`) -/

/-- Binary ceiling exponent `⌈log₂ m⌉ = Nat.clog 2 m`. -/
@[expose] def nextPow2Exp (m : ℕ) : ℕ := Nat.clog 2 m

/-- Least power of two `2^j ≥ m` (`main.tex:692`, `main.tex:832`). -/
@[expose] def nextPow2 (m : ℕ) : ℕ := 2 ^ nextPow2Exp m

/-- `nextPow2 m = 2 ^ nextPow2Exp m`. -/
theorem nextPow2_eq_two_pow (m : ℕ) : nextPow2 m = 2 ^ nextPow2Exp m := rfl

/-- If `m ≤ 2 ^ k`, then `nextPow2Exp m ≤ k`. -/
theorem nextPow2Exp_le_of_le_pow {m k : ℕ} (h : m ≤ 2 ^ k) : nextPow2Exp m ≤ k :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr h

/-- `nextPow2 m` is always positive. -/
theorem nextPow2_pos (m : ℕ) : 0 < nextPow2 m :=
  Nat.pow_pos (by decide)

/-- `m ≤ nextPow2 m` for every `m`. -/
theorem le_nextPow2 (m : ℕ) : m ≤ nextPow2 m :=
  Nat.le_pow_clog (by decide) m

/-- `nextPow2 m` is the least power of two `≥ m`: any `2^j ≥ m` satisfies `nextPow2 m ≤ 2^j`. -/
theorem nextPow2_le_pow {m j : ℕ} (h : m ≤ 2 ^ j) : nextPow2 m ≤ 2 ^ j :=
  Nat.pow_le_pow_right (by decide) (Nat.clog_le_iff_le_pow (by decide) |>.mpr h)

/-- For `1 ≤ m`, `nextPow2 m ≤ 2 * m`. -/
theorem nextPow2_le_two_mul {m : ℕ} (hm : 1 ≤ m) : nextPow2 m ≤ 2 * m := by
  unfold nextPow2 nextPow2Exp
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hgt
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hle
      have hle' : m ≤ 2 ^ (Nat.clog 2 m - 1) := le_of_not_gt hle
      have hc : Nat.clog 2 m ≤ Nat.clog 2 m - 1 :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr hle'
      omega
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hpos]
    omega

/-- For `2 ≤ m`, `1 ≤ nextPow2Exp m`. -/
theorem one_le_nextPow2Exp {m : ℕ} (hm : 2 ≤ m) : 1 ≤ nextPow2Exp m :=
  Nat.clog_pos (by decide) (by omega)

/-! ### Explicit elementary quantum gate set (`Cslib.Quantum.Gate`) -/

/-- Single-qubit phase gate `P(θ) = diag(1, e^{iθ})`. -/
noncomputable def phaseGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0, by
    have hnorm : Complex.exp (Complex.I * θ) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * θ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then Complex.exp (Complex.I * θ) else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then Complex.exp (Complex.I * θ) else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then Complex.exp (Complex.I * θ) else 1) else 0) *
            star (if x 0 = b then (if b then Complex.exp (Complex.I * θ) else 1) else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [hnorm]⟩

/-- Matrix entries of `phaseGate θ`. -/
@[simp] theorem phaseGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0 := by
  unfold phaseGate
  rfl

/-- Two-qubit SWAP gate `|a, b⟩ ↦ |b, a⟩`. -/
@[expose] noncomputable def swapGate : Gate 2 :=
  Gate.ofPerm
    { toFun := fun x i ↦ x (Fin.rev i)
      invFun := fun x i ↦ x (Fin.rev i)
      left_inv := fun x ↦ funext fun i ↦ by simp
      right_inv := fun x ↦ funext fun i ↦ by simp }

/-- Explicit permutation representation of `swapGate`. -/
theorem swapGate_eq_ofPerm :
    swapGate = Gate.ofPerm
      { toFun := fun x i ↦ x (Fin.rev i)
        invFun := fun x i ↦ x (Fin.rev i)
        left_inv := fun x ↦ funext fun i ↦ by simp
        right_inv := fun x ↦ funext fun i ↦ by simp } := rfl

/-- Two-qubit controlled-`Z` gate `diag(1, 1, 1, -1)`. -/
@[expose] noncomputable def ctrlZGate : Gate 2 :=
  Gate.controlled Gate.pauliZ

/-- `ctrlZGate` equals `Gate.controlled Gate.pauliZ`. -/
theorem ctrlZGate_eq_controlled : ctrlZGate = Gate.controlled Gate.pauliZ := rfl

/-- Two-qubit controlled phase gate `diag(1, 1, 1, e^{iθ})`. -/
@[expose] noncomputable def ctrlPhaseGate (θ : ℝ) : Gate 2 :=
  Gate.controlled (phaseGate θ)

/-- `ctrlPhaseGate θ` equals `Gate.controlled (phaseGate θ)`. -/
theorem ctrlPhaseGate_eq_controlled (θ : ℝ) :
    ctrlPhaseGate θ = Gate.controlled (phaseGate θ) := rfl

/-- Explicit elementary quantum gate set of arity `≤ 3`: Hadamard, NOT, Pauli-Z, arbitrary
single-qubit phase gates `P(θ)`, CNOT, CZ, controlled phase `CP(θ)`, SWAP, and Toffoli. -/
inductive IsElementaryGate : (Σ k, Gate k) → Prop where
  | hadamard : IsElementaryGate ⟨1, Gate.hadamard⟩
  | not : IsElementaryGate ⟨1, Gate.not⟩
  | pauliZ : IsElementaryGate ⟨1, Gate.pauliZ⟩
  | phase (θ : ℝ) : IsElementaryGate ⟨1, phaseGate θ⟩
  | cnot : IsElementaryGate ⟨2, Gate.cnot⟩
  | ctrlZ : IsElementaryGate ⟨2, ctrlZGate⟩
  | ctrlPhase (θ : ℝ) : IsElementaryGate ⟨2, ctrlPhaseGate θ⟩
  | swap : IsElementaryGate ⟨2, swapGate⟩
  | toffoli : IsElementaryGate ⟨3, Gate.toffoli⟩

/-- The set of elementary quantum gates of arity `≤ 3`. -/
@[expose] def ElementaryGateSet : Set (Σ k, Gate k) :=
  {g | IsElementaryGate g}

/-- Every gate in `ElementaryGateSet` has arity at most `3`. -/
theorem arity_le_three_of_mem_elementaryGateSet {g : Σ k, Gate k}
    (hg : g ∈ ElementaryGateSet) : g.1 ≤ 3 := by
  cases hg <;> simp

end Papers.arxiv_2510_02399
