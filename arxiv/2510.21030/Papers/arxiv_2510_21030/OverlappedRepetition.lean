module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Overlapped-repetition Shor
   codes achieving fourfold asymptotic rate", arXiv:2510.21030 (v2),
   https://arxiv.org/abs/2510.21030v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Overlapped Repetition Codes

This module formalizes the classical $[k(d - \ell) + \ell, k, d]_2$ overlapped repetition code,
its explicit generator and parity-check matrix presentations, exact codeword Hamming weight
formulas, minimum distance theorem and overlap-bound sharpness, special cases ($k = 1$ repetition
code and the $[5, 2, 3]$ lexicode), asymptotic rate limit, $(k + 2)$-group stabilizer
decomposition, biased quantum `CSSCode` interpretation, and grouped syndrome decoding complexity
bound under standard Lean axioms.

Starting from $k$ independent $[d, 1, d]$ binary repetition codes, merging $k\ell$ physical bits
into $\ell$ shared bits whose value is the modulo-$2$ sum of the $k$ logical bits reduces the block
length from $kd$ to $k(d - \ell) + \ell$. When $\ell \le \lfloor d / 2 \rfloor$, every single
logical bit flip has Hamming weight $d$, every simultaneous flip of two logical bits has weight
$2(d - \ell) \ge d$, and every nonzero codeword has weight at least $d$, preserving the minimum
Hamming distance $d$ while increasing the asymptotic code rate as $k \to \infty$ from $1/d$ to
$1/(d - \ell)$.

## Main declarations

* `Papers.arxiv_2510_21030.OverlapCoord`: coordinate type `(Fin k × Fin (d - ℓ)) ⊕ Fin ℓ`
  partitioning the $k(d - \ell) + \ell$ physical bits into $k$ unshared blocks of size $d - \ell$
  and one shared block of size $\ell$.
* `Papers.arxiv_2510_21030.overlapEncodeLinearMap`: linear encoding map
  `(Fin k → ZMod 2) →ₗ[ZMod 2] (OverlapCoord k d ℓ → ZMod 2)` repeating logical bit $u_i$ across
  unshared block $i$ and placing $\sum_i u_i$ across the shared block.
* `Papers.arxiv_2510_21030.overlappedRepetitionCode`: the classical overlapped repetition code
  as a `TauCeti.LinearCode (ZMod 2) (OverlapCoord k d ℓ)`.
* `Papers.arxiv_2510_21030.overlapGeneratorMatrix`: explicit $k \times (k(d - \ell) + \ell)$
  generator matrix of `overlappedRepetitionCode k d ℓ`.
* `Papers.arxiv_2510_21030.hammingNorm_overlapEncodeLinearMap`: exact Hamming weight formula
  for encoded codewords, with odd-weight (`hammingNorm_overlapEncodeLinearMap_of_odd`) and
  even-weight (`hammingNorm_overlapEncodeLinearMap_of_even`) specializations.
* `Papers.arxiv_2510_21030.finrank_overlappedRepetitionCode`: dimension $k$ for $\ell < d$.
* `Papers.arxiv_2510_21030.hammingMinDist_overlappedRepetitionCode`: exact minimum distance $d$
  for $k > 0$, $d > 0$, and $\ell \le d / 2$, together with sharpness
  `hammingMinDist_overlappedRepetitionCode_of_half_lt` for $d / 2 < \ell < d$ and $k \ge 2$.
* `Papers.arxiv_2510_21030.overlappedRepetitionCode_one`,
  `Papers.arxiv_2510_21030.hammingMinDist_overlappedRepetitionCode_lexicode523`,
  `Papers.arxiv_2510_21030.tendsto_overlappedRepetitionRate`,
  `Papers.arxiv_2510_21030.tendsto_overlappedRepetitionRate_half_of_even`,
  `Papers.arxiv_2510_21030.tendsto_overlappedRepetitionRate_half_of_odd`: $k = 1$ reduction to the
  repetition code, the $[5, 2, 3]$ lexicode parameters, and the asymptotic rate limits $1/(d-\ell)$,
  $2/d$ (even $d$), and $2/(d+1)$ (odd $d$).
* `Papers.arxiv_2510_21030.OverlapCheckIdx` and
  `Papers.arxiv_2510_21030.overlapParityCheckMatrix`: the $(k + 2)$-group parity-check matrix
  with $k(d - \ell - 1)$ unshared weight-$2$ checks, $\ell - 1$ shared weight-$2$ checks, and
  $1$ weight-$(k + 1)$ crossing check, together with its kernel/dual identification, row linear
  independence, biased quantum CSS interpretation `overlappedBiasedZCSS`, and grouped syndrome
  decoding rule bound `overlapGroupedDecodingRules_lt_overlapFullSyndromeTableSize`.

## Source correspondence

* Section I, lines 183–184: $[5, 2, 3]$ lexicode example, general $[k(d - \ell) + \ell, k, d]$
  family for $\ell \le \lfloor d / 2 \rfloor$, $k = 1$ limiting case, and asymptotic rate
  $1 / (d - \ell)$ (reaching $2 / d$ at $\ell = d / 2$ for even $d$, a twofold enhancement over
  $1 / d$).
* Section II.B (, lines 274–287, Eq. (2)): construction of the
  $[k(d - \ell) + \ell, k, d]$ overlapped repetition code, weights of single, double, and higher
  logical bit flips, $(k + 2)$-group decomposition of the $k(d - \ell - 1) + \ell$ stabilizers into
  weight-$2$ and weight-$(k + 1)$ checks (formalized both as `overlapParityCheckMatrix` and as the
  biased CSS code `overlappedBiasedZCSS`), and grouped syndrome decoding complexity
  $k 2^{d - \ell - 1} + 2^{\ell - 1} + 2$ versus $2^{k(d - \ell - 1) + \ell}$.
-/

public section

namespace Papers.arxiv_2510_21030

open Matrix Finset QuantumCoding

/-! ### Coordinate carrier, encoding linear map, and generator matrix -/

/-- Coordinate index type for the $[k(d - \ell) + \ell, k, d]_2$ overlapped repetition code,
partitioned into $k$ unshared blocks of size $d - \ell$ (`Sum.inl (i, j)`) and one shared block of
size $\ell$ (`Sum.inr s`). -/
abbrev OverlapCoord (k d ℓ : ℕ) : Type :=
  (Fin k × Fin (d - ℓ)) ⊕ Fin ℓ

/-- The overlapped repetition coordinate carrier has $k(d - \ell) + \ell$ physical bits. -/
theorem card_overlapCoord (k d ℓ : ℕ) :
    Fintype.card (OverlapCoord k d ℓ) = k * (d - ℓ) + ℓ := by
  simp [OverlapCoord]

/-- Linear encoding map of the overlapped repetition code over $\mathbb{F}_2$: a logical message
$u : \mathrm{Fin}\,k \to \mathbb{F}_2$ takes value $u_i$ on the $i$-th unshared block of size
$d - \ell$ and value $\sum_{i=0}^{k-1} u_i$ on the shared block of size $\ell$. -/
def overlapEncodeLinearMap (k d ℓ : ℕ) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (OverlapCoord k d ℓ → ZMod 2) where
  toFun u c :=
    match c with
    | .inl p => u p.1
    | .inr _ => ∑ i : Fin k, u i
  map_add' u v := by
    ext (p | s)
    · rfl
    · simp [Finset.sum_add_distrib]
  map_smul' a u := by
    ext (p | s)
    · rfl
    · simp [Finset.mul_sum]

/-- On an unshared coordinate `(i, j)`, `overlapEncodeLinearMap` evaluates to the $i$-th logical
bit. -/
@[simp]
theorem overlapEncodeLinearMap_apply_inl (k d ℓ : ℕ) (u : Fin k → ZMod 2)
    (p : Fin k × Fin (d - ℓ)) :
    overlapEncodeLinearMap k d ℓ u (.inl p) = u p.1 := by
  rfl

/-- On a shared coordinate `s`, `overlapEncodeLinearMap` evaluates to the sum of all $k$ logical
bits. -/
@[simp]
theorem overlapEncodeLinearMap_apply_inr (k d ℓ : ℕ) (u : Fin k → ZMod 2) (s : Fin ℓ) :
    overlapEncodeLinearMap k d ℓ u (.inr s) = ∑ i : Fin k, u i := by
  rfl

/-- The $[k(d - \ell) + \ell, k, d]_2$ classical overlapped repetition code, defined as the range
of `overlapEncodeLinearMap k d ℓ`. -/
def overlappedRepetitionCode (k d ℓ : ℕ) :
    TauCeti.LinearCode (ZMod 2) (OverlapCoord k d ℓ) :=
  LinearMap.range (overlapEncodeLinearMap k d ℓ)

/-- Defining equation for `overlappedRepetitionCode`. -/
theorem overlappedRepetitionCode_def (k d ℓ : ℕ) :
    overlappedRepetitionCode k d ℓ = LinearMap.range (overlapEncodeLinearMap k d ℓ) := by
  rfl

/-- A word belongs to `overlappedRepetitionCode k d ℓ` if and only if it is the encoding of a
$k$-bit logical message. -/
@[simp]
theorem mem_overlappedRepetitionCode_iff {k d ℓ : ℕ} {x : OverlapCoord k d ℓ → ZMod 2} :
    x ∈ overlappedRepetitionCode k d ℓ ↔ ∃ u : Fin k → ZMod 2, overlapEncodeLinearMap k d ℓ u = x :=
  LinearMap.mem_range

/-- Explicit $k \times (k(d - \ell) + \ell)$ generator matrix for the overlapped repetition code:
row $i$ is $1$ on the $i$-th unshared block `Sum.inl (i, j)` and on the shared block `Sum.inr s`,
and $0$ on all other unshared blocks. -/
def overlapGeneratorMatrix (k d ℓ : ℕ) :
    Matrix (Fin k) (OverlapCoord k d ℓ) (ZMod 2) :=
  Matrix.of fun i c ↦
    match c with
    | .inl p => if p.1 = i then 1 else 0
    | .inr _ => 1

/-- Entry of `overlapGeneratorMatrix` at row `i` and unshared column `Sum.inl p`. -/
@[simp]
theorem overlapGeneratorMatrix_apply_inl (k d ℓ : ℕ) (i : Fin k) (p : Fin k × Fin (d - ℓ)) :
    overlapGeneratorMatrix k d ℓ i (.inl p) = if p.1 = i then 1 else 0 := by
  rfl

/-- Entry of `overlapGeneratorMatrix` at row `i` and shared column `Sum.inr s`. -/
@[simp]
theorem overlapGeneratorMatrix_apply_inr (k d ℓ : ℕ) (i : Fin k) (s : Fin ℓ) :
    overlapGeneratorMatrix k d ℓ i (.inr s) = 1 := by
  rfl

/-- Vector-matrix multiplication by `overlapGeneratorMatrix` coincides with
`overlapEncodeLinearMap`. -/
@[simp]
theorem vecMul_overlapGeneratorMatrix (k d ℓ : ℕ) (u : Fin k → ZMod 2) :
    u ᵥ* overlapGeneratorMatrix k d ℓ = overlapEncodeLinearMap k d ℓ u := by
  ext (p | s)
  · simp [vecMul, dotProduct]
  · simp [vecMul, dotProduct]

/-- The linear map `vecMulLinear` of `overlapGeneratorMatrix` is `overlapEncodeLinearMap`. -/
@[simp]
theorem vecMulLinear_overlapGeneratorMatrix (k d ℓ : ℕ) :
    (overlapGeneratorMatrix k d ℓ).vecMulLinear = overlapEncodeLinearMap k d ℓ :=
  LinearMap.ext fun u ↦ vecMul_overlapGeneratorMatrix k d ℓ u

/-- Row `i` of `overlapGeneratorMatrix` is the encoding of the $i$-th standard basis message
`Pi.single i 1`. -/
theorem row_overlapGeneratorMatrix (k d ℓ : ℕ) (i : Fin k) :
    (overlapGeneratorMatrix k d ℓ).row i = overlapEncodeLinearMap k d ℓ (Pi.single i 1) := by
  ext (⟨i', j'⟩ | s)
  · simp [Matrix.row_apply, Pi.single_apply, eq_comm]
  · simp [Matrix.row_apply]

/-- The row space of `overlapGeneratorMatrix` is `overlappedRepetitionCode`. -/
@[simp]
theorem generatedBy_overlapGeneratorMatrix (k d ℓ : ℕ) :
    (overlapGeneratorMatrix k d ℓ).generatedBy = overlappedRepetitionCode k d ℓ := by
  rw [Matrix.generatedBy_def, vecMulLinear_overlapGeneratorMatrix, overlappedRepetitionCode_def]

/-- `overlapGeneratorMatrix k d ℓ` is a generator matrix for `overlappedRepetitionCode k d ℓ`. -/
theorem isGeneratorMatrix_overlapGeneratorMatrix (k d ℓ : ℕ) :
    (overlappedRepetitionCode k d ℓ).IsGeneratorMatrix (overlapGeneratorMatrix k d ℓ) :=
  (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr (generatedBy_overlapGeneratorMatrix k d ℓ)

/-- When each unshared block has positive size $0 < d - \ell$, a word lies in
`overlappedRepetitionCode k d ℓ` if and only if it is constant on each of the $k$ unshared blocks
and constant on the shared block with value equal to the sum of the unshared block values. -/
theorem mem_overlappedRepetitionCode_iff_const {k d ℓ : ℕ} (hdℓ : 0 < d - ℓ)
    (x : OverlapCoord k d ℓ → ZMod 2) :
    x ∈ overlappedRepetitionCode k d ℓ ↔
      (∀ (i : Fin k) (j : Fin (d - ℓ)), x (.inl (i, j)) = x (.inl (i, ⟨0, hdℓ⟩))) ∧
        (∀ s : Fin ℓ, x (.inr s) = ∑ i : Fin k, x (.inl (i, ⟨0, hdℓ⟩))) := by
  rw [mem_overlappedRepetitionCode_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  · rintro ⟨hunshared, hshared⟩
    refine ⟨fun i ↦ x (.inl (i, ⟨0, hdℓ⟩)), ?_⟩
    ext (⟨i, j⟩ | s)
    · exact (hunshared i j).symm
    · exact (hshared s).symm

/-! ### Exact Hamming weight formulas -/

/-- Over $\mathbb{F}_2$, the coordinate sum of a word equals its Hamming weight cast to
`ZMod 2`. -/
private theorem sum_eq_natCast_hammingNorm {ι : Type*} [Fintype ι] (u : ι → ZMod 2) :
    ∑ i : ι, u i = (hammingNorm u : ZMod 2) := by
  simpa [dotProduct] using TauCeti.dotProduct_one_eq_hammingNorm u

/-- Exact Hamming weight formula for any encoded word of the overlapped repetition code:
each of the `hammingNorm u` active logical bits contributes $d - \ell$ from its unshared block,
and the shared block of size $\ell$ is active if and only if $\sum_i u_i \ne 0$. -/
theorem hammingNorm_overlapEncodeLinearMap (k d ℓ : ℕ) (u : Fin k → ZMod 2) :
    hammingNorm (overlapEncodeLinearMap k d ℓ u) =
      hammingNorm u * (d - ℓ) + (if (∑ i : Fin k, u i) ≠ 0 then ℓ else 0) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ x : Fin k, ∑ _y : Fin (d - ℓ), if u x ≠ 0 then 1 else 0) +
      (∑ _s : Fin ℓ, if (∑ i : Fin k, u i) ≠ 0 then 1 else 0) =
    (∑ i : Fin k, if u i ≠ 0 then 1 else 0) * (d - ℓ) +
      (if (∑ i : Fin k, u i) ≠ 0 then ℓ else 0)
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  · split_ifs <;> simp

/-- When a message $u$ has odd Hamming weight, its coordinate sum over $\mathbb{F}_2$ is $1$, so the
shared block contributes $\ell$ to the codeword Hamming weight. -/
theorem hammingNorm_overlapEncodeLinearMap_of_odd {k d ℓ : ℕ} {u : Fin k → ZMod 2}
    (hu : Odd (hammingNorm u)) :
    hammingNorm (overlapEncodeLinearMap k d ℓ u) = hammingNorm u * (d - ℓ) + ℓ := by
  rw [hammingNorm_overlapEncodeLinearMap, sum_eq_natCast_hammingNorm]
  have hne : (hammingNorm u : ZMod 2) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff_even]
    exact Nat.not_even_iff_odd.mpr hu
  simp [hne]

/-- When a message $u$ has even Hamming weight, its coordinate sum over $\mathbb{F}_2$ vanishes, so
the shared block cancels and the codeword Hamming weight is `hammingNorm u * (d - ℓ)`. -/
theorem hammingNorm_overlapEncodeLinearMap_of_even {k d ℓ : ℕ} {u : Fin k → ZMod 2}
    (hu : Even (hammingNorm u)) :
    hammingNorm (overlapEncodeLinearMap k d ℓ u) = hammingNorm u * (d - ℓ) := by
  rw [hammingNorm_overlapEncodeLinearMap, sum_eq_natCast_hammingNorm]
  have heq : (hammingNorm u : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr hu
  simp [heq]

/-- Any single logical bit flip (`hammingNorm u = 1`) produces a codeword of weight $d$ whenever
$\ell \le d$. -/
theorem hammingNorm_overlapEncodeLinearMap_of_hammingNorm_eq_one {k d ℓ : ℕ} {u : Fin k → ZMod 2}
    (hu : hammingNorm u = 1) (hℓ : ℓ ≤ d) :
    hammingNorm (overlapEncodeLinearMap k d ℓ u) = d := by
  have hodd : Odd (hammingNorm u) := by
    rw [hu]
    exact odd_one
  rw [hammingNorm_overlapEncodeLinearMap_of_odd hodd, hu, one_mul, Nat.sub_add_cancel hℓ]

/-- A standard basis vector `Pi.single i 1` in `Fin k → ZMod 2` has Hamming weight $1$. -/
private theorem hammingNorm_pi_single_one {k : ℕ} (i : Fin k) :
    hammingNorm (Pi.single i 1 : Fin k → ZMod 2) = 1 := by
  simp only [hammingNorm]
  have h :
      (Finset.univ.filter fun j : Fin k ↦ (Pi.single i 1 : Fin k → ZMod 2) j ≠ 0) = {i} := by
    ext j
    simp [Pi.single_apply]
  rw [h, Finset.card_singleton]

/-- Encoding a standard basis message `Pi.single i 1` produces a codeword of weight $d$ whenever
$\ell \le d$. -/
@[simp]
theorem hammingNorm_overlapEncodeLinearMap_single (k : ℕ) {d ℓ : ℕ} (hℓ : ℓ ≤ d) (i : Fin k) :
    hammingNorm (overlapEncodeLinearMap k d ℓ (Pi.single i 1)) = d :=
  hammingNorm_overlapEncodeLinearMap_of_hammingNorm_eq_one (hammingNorm_pi_single_one i) hℓ

/-- Every row of `overlapGeneratorMatrix k d ℓ` has Hamming weight $d$ whenever $\ell \le d$. -/
@[simp]
theorem hammingNorm_row_overlapGeneratorMatrix (k : ℕ) {d ℓ : ℕ} (hℓ : ℓ ≤ d) (i : Fin k) :
    hammingNorm ((overlapGeneratorMatrix k d ℓ).row i) = d := by
  rw [row_overlapGeneratorMatrix, hammingNorm_overlapEncodeLinearMap_single k hℓ i]

/-- Any simultaneous flip of two logical bits (`hammingNorm u = 2`) produces a codeword of weight
$2(d - \ell)$. -/
theorem hammingNorm_overlapEncodeLinearMap_of_hammingNorm_eq_two {k d ℓ : ℕ} {u : Fin k → ZMod 2}
    (hu : hammingNorm u = 2) :
    hammingNorm (overlapEncodeLinearMap k d ℓ u) = 2 * (d - ℓ) := by
  have heven : Even (hammingNorm u) := by
    rw [hu]
    exact even_two
  rw [hammingNorm_overlapEncodeLinearMap_of_even heven, hu]

/-- When $\ell \le d / 2$, any simultaneous flip of two logical bits (`hammingNorm u = 2`) has
codeword weight at least $d$. -/
theorem le_hammingNorm_overlapEncodeLinearMap_of_hammingNorm_eq_two {k d ℓ : ℕ}
    {u : Fin k → ZMod 2} (hu : hammingNorm u = 2) (hℓ : ℓ ≤ d / 2) :
    d ≤ hammingNorm (overlapEncodeLinearMap k d ℓ u) := by
  rw [hammingNorm_overlapEncodeLinearMap_of_hammingNorm_eq_two hu]
  omega

/-- The sum of two distinct standard basis messages `Pi.single i 1 + Pi.single j 1` ($i \ne j$)
has Hamming weight $2$. -/
private theorem hammingNorm_single_add_single {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    hammingNorm ((Pi.single i 1 : Fin k → ZMod 2) + Pi.single j 1) = 2 := by
  have h := TauCeti.hammingNorm_add_add_two_mul_card_support_inter
    (Pi.single i 1 : Fin k → ZMod 2) (Pi.single j 1 : Fin k → ZMod 2)
  have hinter :
      (Finset.univ.filter (fun r : Fin k ↦
        (Pi.single i 1 : Fin k → ZMod 2) r ≠ 0 ∧
          (Pi.single j 1 : Fin k → ZMod 2) r ≠ 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _
    rw [not_and_or]
    by_cases hri : r = i
    · right
      subst hri
      simp [Pi.single_eq_of_ne hij]
    · left
      simp [Pi.single_eq_of_ne hri]
  rw [hinter, mul_zero, add_zero, hammingNorm_pi_single_one i,
    hammingNorm_pi_single_one j] at h
  exact h

/-- Flipping two distinct logical bits `i ≠ j` produces a codeword of weight $2(d - \ell)$. -/
theorem hammingNorm_overlapEncodeLinearMap_pair_add {k d ℓ : ℕ} {i j : Fin k} (hij : i ≠ j) :
    hammingNorm (overlapEncodeLinearMap k d ℓ
      ((Pi.single i 1 : Fin k → ZMod 2) + Pi.single j 1)) = 2 * (d - ℓ) :=
  hammingNorm_overlapEncodeLinearMap_of_hammingNorm_eq_two (hammingNorm_single_add_single hij)

/-- When $\ell \le d / 2$, every nonzero message $u \ne 0$ encodes to a codeword of Hamming weight
at least $d$. -/
theorem le_hammingNorm_overlapEncodeLinearMap {k d ℓ : ℕ} {u : Fin k → ZMod 2}
    (hu : u ≠ 0) (hℓ : ℓ ≤ d / 2) :
    d ≤ hammingNorm (overlapEncodeLinearMap k d ℓ u) := by
  have hpos : 0 < hammingNorm u := hammingNorm_pos_iff.mpr hu
  rcases Nat.even_or_odd (hammingNorm u) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have heven : Even (hammingNorm u) := ⟨m, hm⟩
    rw [hammingNorm_overlapEncodeLinearMap_of_even heven]
    have h2 : 2 ≤ hammingNorm u := by omega
    have hd : d ≤ 2 * (d - ℓ) := by omega
    exact hd.trans (Nat.mul_le_mul_right (d - ℓ) h2)
  · have hodd : Odd (hammingNorm u) := ⟨m, hm⟩
    rw [hammingNorm_overlapEncodeLinearMap_of_odd hodd]
    have h1 : 1 * (d - ℓ) ≤ hammingNorm u * (d - ℓ) := Nat.mul_le_mul_right (d - ℓ) hpos
    omega

/-! ### Injectivity, dimension, and minimum Hamming distance -/

/-- When $\ell < d$, each unshared block has at least one coordinate, so `overlapEncodeLinearMap`
is injective. -/
theorem overlapEncodeLinearMap_injective {k d ℓ : ℕ} (h : ℓ < d) :
    Function.Injective (overlapEncodeLinearMap k d ℓ) := by
  intro u v huv
  ext i
  have h0 : 0 < d - ℓ := Nat.sub_pos_of_lt h
  exact congrFun huv (.inl (i, ⟨0, h0⟩))

/-- When $\ell < d$, the rows of `overlapGeneratorMatrix k d ℓ` are linearly independent over
$\mathbb{F}_2$. -/
theorem linearIndependent_row_overlapGeneratorMatrix {k d ℓ : ℕ} (h : ℓ < d) :
    LinearIndependent (ZMod 2) (overlapGeneratorMatrix k d ℓ).row := by
  rw [Fintype.linearIndependent_iff]
  intro u hu
  have hvec : u ᵥ* overlapGeneratorMatrix k d ℓ = 0 := by
    ext c
    simpa [vecMul, dotProduct, Matrix.row_apply] using congrFun hu c
  rw [vecMul_overlapGeneratorMatrix] at hvec
  have hu0 : u = 0 := overlapEncodeLinearMap_injective h
    (hvec.trans (overlapEncodeLinearMap k d ℓ).map_zero.symm)
  intro i
  simp [hu0]

/-- When $\ell < d$, the overlapped repetition code has dimension $k$. -/
@[simp]
theorem finrank_overlappedRepetitionCode {k d ℓ : ℕ} (h : ℓ < d) :
    Module.finrank (ZMod 2) (overlappedRepetitionCode k d ℓ) = k := by
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (isGeneratorMatrix_overlapGeneratorMatrix k d ℓ)
    (linearIndependent_row_overlapGeneratorMatrix h)
  simpa using hcard.symm

/-- When $0 < k$ and $\ell < d$, `overlappedRepetitionCode k d ℓ` is nonzero. -/
theorem overlappedRepetitionCode_ne_bot {k d ℓ : ℕ} (hk : 0 < k) (h : ℓ < d) :
    overlappedRepetitionCode k d ℓ ≠ ⊥ := by
  intro hbot
  have hfin := finrank_overlappedRepetitionCode (k := k) h
  rw [hbot, finrank_bot] at hfin
  omega

/-- For $0 < k$, $0 < d$, and $\ell \le d / 2$, the overlapped repetition code has exact minimum
Hamming distance $d$. -/
@[simp]
theorem hammingMinDist_overlappedRepetitionCode {k d ℓ : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hℓ : ℓ ≤ d / 2) :
    Set.hammingMinDist (overlappedRepetitionCode k d ℓ : Set (OverlapCoord k d ℓ → ZMod 2)) =
      d := by
  have hlt : ℓ < d := by omega
  have hle : ℓ ≤ d := hlt.le
  let i₀ : Fin k := ⟨0, hk⟩
  let x₀ : OverlapCoord k d ℓ → ZMod 2 := overlapEncodeLinearMap k d ℓ (Pi.single i₀ 1)
  have hx₀_mem : x₀ ∈ overlappedRepetitionCode k d ℓ := ⟨Pi.single i₀ 1, rfl⟩
  have hx₀_norm : hammingNorm x₀ = d := hammingNorm_overlapEncodeLinearMap_single k hle i₀
  have hx₀_ne : x₀ ≠ 0 := by rw [← hammingNorm_ne_zero_iff, hx₀_norm]; omega
  apply le_antisymm
  · exact (Set.hammingMinDist_le_hammingNorm (overlappedRepetitionCode k d ℓ).zero_mem
      hx₀_mem hx₀_ne).trans_eq hx₀_norm
  · have hE : (overlappedRepetitionCode k d ℓ).toAddSubgroup ≠ ⊥ := fun hbot ↦
      hx₀_ne (hbot ▸ hx₀_mem : x₀ ∈ (⊥ : AddSubgroup (OverlapCoord k d ℓ → ZMod 2)))
    refine (Set.le_hammingMinDist_iff_hammingNorm
      (E := (overlappedRepetitionCode k d ℓ).toAddSubgroup) hE).mpr fun x hx hx0 ↦ ?_
    obtain ⟨u, rfl⟩ := mem_overlappedRepetitionCode_iff.mp hx
    have hu : u ≠ 0 := fun h ↦ hx0 (h ▸ (overlapEncodeLinearMap k d ℓ).map_zero)
    exact le_hammingNorm_overlapEncodeLinearMap hu hℓ

/-- Sharpness of the overlap bound $\ell \le \lfloor d / 2 \rfloor$: when $k \ge 2$ and
$d / 2 < \ell < d$, simultaneous flips of two logical bits have weight $2(d - \ell) < d$ while odd
flips have weight at least $d$, so the minimum Hamming distance drops to $2(d - \ell)$. -/
theorem hammingMinDist_overlappedRepetitionCode_of_half_lt {k d ℓ : ℕ} (hk : 2 ≤ k)
    (hℓ1 : d / 2 < ℓ) (hℓ2 : ℓ < d) :
    Set.hammingMinDist (overlappedRepetitionCode k d ℓ : Set (OverlapCoord k d ℓ → ZMod 2)) =
      2 * (d - ℓ) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  let u₂ : Fin k → ZMod 2 := Pi.single i₀ 1 + Pi.single i₁ 1
  let x₂ : OverlapCoord k d ℓ → ZMod 2 := overlapEncodeLinearMap k d ℓ u₂
  have hx₂_mem : x₂ ∈ overlappedRepetitionCode k d ℓ := ⟨u₂, rfl⟩
  have hx₂_norm : hammingNorm x₂ = 2 * (d - ℓ) := hammingNorm_overlapEncodeLinearMap_pair_add hij
  have hx₂_ne : x₂ ≠ 0 := by rw [← hammingNorm_ne_zero_iff, hx₂_norm]; omega
  apply le_antisymm
  · exact (Set.hammingMinDist_le_hammingNorm (overlappedRepetitionCode k d ℓ).zero_mem
      hx₂_mem hx₂_ne).trans_eq hx₂_norm
  · have hE : (overlappedRepetitionCode k d ℓ).toAddSubgroup ≠ ⊥ := fun hbot ↦
      hx₂_ne (hbot ▸ hx₂_mem : x₂ ∈ (⊥ : AddSubgroup (OverlapCoord k d ℓ → ZMod 2)))
    refine (Set.le_hammingMinDist_iff_hammingNorm
      (E := (overlappedRepetitionCode k d ℓ).toAddSubgroup) hE).mpr fun x hx hx0 ↦ ?_
    obtain ⟨u, rfl⟩ := mem_overlappedRepetitionCode_iff.mp hx
    have hu : u ≠ 0 := fun h ↦ hx0 (h ▸ (overlapEncodeLinearMap k d ℓ).map_zero)
    have hpos : 0 < hammingNorm u := hammingNorm_pos_iff.mpr hu
    rcases Nat.even_or_odd (hammingNorm u) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hammingNorm_overlapEncodeLinearMap_of_even ⟨m, hm⟩]
      exact Nat.mul_le_mul_right (d - ℓ) (by omega)
    · rw [hammingNorm_overlapEncodeLinearMap_of_odd ⟨m, hm⟩]
      have h1 : 1 * (d - ℓ) ≤ hammingNorm u * (d - ℓ) := Nat.mul_le_mul_right (d - ℓ) hpos
      omega

/-- When $k \ge 2$ and $d / 2 < \ell < d$, exceeding the overlap threshold strictly degrades the
minimum Hamming distance below $d$. -/
theorem hammingMinDist_overlappedRepetitionCode_lt_of_half_lt {k d ℓ : ℕ} (hk : 2 ≤ k)
    (hℓ1 : d / 2 < ℓ) (hℓ2 : ℓ < d) :
    Set.hammingMinDist
      (overlappedRepetitionCode k d ℓ : Set (OverlapCoord k d ℓ → ZMod 2)) < d := by
  rw [hammingMinDist_overlappedRepetitionCode_of_half_lt hk hℓ1 hℓ2]; omega

/-! ### Special cases and asymptotic rate -/

/-- In the limiting case $k = 1$, the overlapped repetition code reduces to the standard binary
repetition code on `OverlapCoord 1 d ℓ`. -/
@[simp]
theorem overlappedRepetitionCode_one (d ℓ : ℕ) :
    overlappedRepetitionCode 1 d ℓ =
      TauCeti.repetitionCode (ZMod 2) (OverlapCoord 1 d ℓ) := by
  ext x
  rw [mem_overlappedRepetitionCode_iff, TauCeti.mem_repetitionCode]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u 0, ?_⟩
    ext (⟨i, j⟩ | s)
    · simp [Fin.eq_zero i]
    · simp
  · rintro ⟨a, rfl⟩
    refine ⟨fun _ ↦ a, ?_⟩
    ext (⟨i, j⟩ | s) <;> simp

/-- The $[5, 2, 3]$ lexicode example ($k = 2, d = 3, \ell = 1$) has block length $5$. -/
theorem card_overlapCoord_lexicode523 :
    Fintype.card (OverlapCoord 2 3 1) = 5 := by
  simp

/-- The $[5, 2, 3]$ lexicode example ($k = 2, d = 3, \ell = 1$) has dimension $2$. -/
theorem finrank_overlappedRepetitionCode_lexicode523 :
    Module.finrank (ZMod 2) (overlappedRepetitionCode 2 3 1) = 2 :=
  finrank_overlappedRepetitionCode (by decide)

/-- The $[5, 2, 3]$ lexicode example ($k = 2, d = 3, \ell = 1$) has minimum Hamming distance $3$. -/
theorem hammingMinDist_overlappedRepetitionCode_lexicode523 :
    Set.hammingMinDist (overlappedRepetitionCode 2 3 1 : Set (OverlapCoord 2 3 1 → ZMod 2)) = 3 :=
  hammingMinDist_overlappedRepetitionCode (by decide) (by decide) (by decide)

/-- Code rate $k / (k(d - \ell) + \ell)$ of the $[k(d - \ell) + \ell, k, d]_2$ overlapped
repetition code. -/
noncomputable def overlappedRepetitionRate (k d ℓ : ℕ) : ℝ :=
  (k : ℝ) / ((k * (d - ℓ) + ℓ : ℕ) : ℝ)

/-- Unfolding lemma for `overlappedRepetitionRate`. -/
theorem overlappedRepetitionRate_def (k d ℓ : ℕ) :
    overlappedRepetitionRate k d ℓ = (k : ℝ) / ((k * (d - ℓ) + ℓ : ℕ) : ℝ) := by
  rfl

/-- As the number of logical bits $k \to \infty$, the code rate of the $[k(d - \ell) + \ell, k, d]$
overlapped repetition code (for $\ell < d$) converges to $1 / (d - \ell)$. -/
theorem tendsto_overlappedRepetitionRate {d ℓ : ℕ} (h : ℓ < d) :
    Filter.Tendsto (fun k : ℕ ↦ overlappedRepetitionRate k d ℓ)
      Filter.atTop (nhds (1 / ((d - ℓ : ℕ) : ℝ))) := by
  have hdℓ_pos : (0 : ℝ) < ((d - ℓ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)
  have hdℓ_ne : ((d - ℓ : ℕ) : ℝ) ≠ 0 := hdℓ_pos.ne'
  have hdiv : Filter.Tendsto (fun k : ℕ ↦ (ℓ : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hdenom :
      Filter.Tendsto (fun k : ℕ ↦ ((d - ℓ : ℕ) : ℝ) + (ℓ : ℝ) / (k : ℝ))
        Filter.atTop (nhds (((d - ℓ : ℕ) : ℝ))) := by
    simpa using tendsto_const_nhds.add hdiv
  have hinv :
      Filter.Tendsto (fun k : ℕ ↦ 1 / (((d - ℓ : ℕ) : ℝ) + (ℓ : ℝ) / (k : ℝ)))
        Filter.atTop (nhds (1 / ((d - ℓ : ℕ) : ℝ))) :=
    tendsto_const_nhds.div hdenom hdℓ_ne
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hden_pos : (0 : ℝ) < (k : ℝ) * ((d - ℓ : ℕ) : ℝ) + (ℓ : ℝ) := by positivity
  rw [overlappedRepetitionRate_def, Nat.cast_add, Nat.cast_mul]
  field_simp

/-- For even $d > 0$ at maximum overlap $\ell = d / 2$, the asymptotic rate limit
$1 / (d - d / 2)$ equals twice the $[d, 1, d]$ repetition-code rate $1 / d$. -/
theorem overlappedRepetitionRate_limit_half_eq_two_mul_of_even {d : ℕ} (hd : 0 < d)
    (heven : Even d) :
    (1 / ((d - d / 2 : ℕ) : ℝ)) = 2 * (1 / (d : ℝ)) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 0 < m := by omega
  have hsub : m + m - (m + m) / 2 = m := by omega
  rw [hsub]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  push_cast
  field_simp
  ring

/-- For even $d > 0$ at maximum overlap $\ell = d / 2$, the asymptotic rate limit as $k \to \infty$
is $2 / d$, achieving a twofold rate enhancement over the $1 / d$ rate of a standard $[d, 1, d]$
repetition code. -/
theorem tendsto_overlappedRepetitionRate_half_of_even {d : ℕ} (hd : 0 < d) (heven : Even d) :
    Filter.Tendsto (fun k : ℕ ↦ overlappedRepetitionRate k d (d / 2))
      Filter.atTop (nhds (2 / (d : ℝ))) := by
  have hlt : d / 2 < d := Nat.div_lt_self hd (by decide)
  have hlim := tendsto_overlappedRepetitionRate hlt
  have heq : (1 / ((d - d / 2 : ℕ) : ℝ)) = 2 / (d : ℝ) := by
    rw [overlappedRepetitionRate_limit_half_eq_two_mul_of_even hd heven, mul_one_div]
  rwa [heq] at hlim

/-- For odd $d \ge 1$ at maximum overlap $\ell = \lfloor d / 2 \rfloor$, the asymptotic rate limit
as $k \to \infty$ is $2 / (d + 1)$. -/
theorem tendsto_overlappedRepetitionRate_half_of_odd {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) :
    Filter.Tendsto (fun k : ℕ ↦ overlappedRepetitionRate k d (d / 2))
      Filter.atTop (nhds (2 / ((d : ℝ) + 1))) := by
  have hlt : d / 2 < d := Nat.div_lt_self hd (by decide)
  have hlim := tendsto_overlappedRepetitionRate hlt
  obtain ⟨m, rfl⟩ := hodd
  have hsub : 2 * m + 1 - (2 * m + 1) / 2 = m + 1 := by omega
  have heq : (1 / ((2 * m + 1 - (2 * m + 1) / 2 : ℕ) : ℝ)) = 2 / (((2 * m + 1 : ℕ) : ℝ) + 1) := by
    rw [hsub]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rwa [heq] at hlim

/-! ### Explicit $(k + 2)$-group parity-check / stabilizer decomposition -/

/-- Row index type for the $(k + 2)$-group parity-check matrix of the overlapped repetition code:
* `Sum.inl (i, j)` (`i : Fin k`, `j : Fin (d - ℓ - 1)`): the first $k$ groups, each containing
  $d - \ell - 1$ weight-$2$ checks on the $i$-th unshared block;
* `Sum.inr (Sum.inl s)` (`s : Fin (ℓ - 1)`): the $(k + 1)$-st group, containing $\ell - 1$
  weight-$2$ checks on the shared block;
* `Sum.inr (Sum.inr ())`: the $(k + 2)$-nd group, containing the single weight-$(k + 1)$ crossing
  check connecting the $k$ unshared blocks with the shared block. -/
abbrev OverlapCheckIdx (k d ℓ : ℕ) : Type :=
  (Fin k × Fin (d - ℓ - 1)) ⊕ Fin (ℓ - 1) ⊕ Unit

/-- When $1 \le \ell$, the $(k + 2)$-group parity-check index type has
$k(d - \ell - 1) + \ell$ checks in total. -/
theorem card_overlapCheckIdx {k d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (OverlapCheckIdx k d ℓ) = k * (d - ℓ - 1) + ℓ := by
  simp only [OverlapCheckIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  omega

/-- When $1 \le d - \ell$ and $1 \le \ell$, the number of parity checks equals the codimension
$(k(d - \ell) + \ell) - k$ of the overlapped repetition code. -/
theorem card_overlapCheckIdx_eq_sub {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    Fintype.card (OverlapCheckIdx k d ℓ) = k * (d - ℓ) + ℓ - k := by
  rw [card_overlapCheckIdx hℓ, Nat.mul_sub_left_distrib, mul_one]
  have : k ≤ k * (d - ℓ) := Nat.le_mul_of_pos_right k hdℓ
  omega

/-- Explicit $(k + 2)$-group parity-check matrix of the overlapped repetition code:
* row `Sum.inl (i, j)` has $1$ at `Sum.inl (i, j)` and `Sum.inl (i, j + 1)`;
* row `Sum.inr (Sum.inl s)` has $1$ at `Sum.inr s` and `Sum.inr (s + 1)`;
* row `Sum.inr (Sum.inr ())` has $1$ at `Sum.inl (i, 0)` for all $i \in \mathrm{Fin}\,k$ and at
  `Sum.inr 0`. -/
def overlapParityCheckMatrix (k d ℓ : ℕ) :
    Matrix (OverlapCheckIdx k d ℓ) (OverlapCoord k d ℓ) (ZMod 2) :=
  Matrix.of fun r c ↦
    match r, c with
    | .inl (i, j), .inl (i', j') =>
        if i' = i ∧ (j'.val = j.val ∨ j'.val = j.val + 1) then 1 else 0
    | .inl _, .inr _ => 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl s), .inr s' =>
        if s'.val = s.val ∨ s'.val = s.val + 1 then 1 else 0
    | .inr (.inr ()), .inl (_, j') =>
        if j'.val = 0 then 1 else 0
    | .inr (.inr ()), .inr s' =>
        if s'.val = 0 then 1 else 0

/-- Entry of `overlapParityCheckMatrix` at an unshared check row and unshared column. -/
@[simp]
theorem overlapParityCheckMatrix_apply_inl_inl (k d ℓ : ℕ) (i : Fin k)
    (j : Fin (d - ℓ - 1)) (i' : Fin k) (j' : Fin (d - ℓ)) :
    overlapParityCheckMatrix k d ℓ (.inl (i, j)) (.inl (i', j')) =
      if i' = i ∧ (j'.val = j.val ∨ j'.val = j.val + 1) then 1 else 0 := by
  rfl

/-- Entry of `overlapParityCheckMatrix` at an unshared check row and shared column. -/
@[simp]
theorem overlapParityCheckMatrix_apply_inl_inr (k d ℓ : ℕ)
    (p : Fin k × Fin (d - ℓ - 1)) (s : Fin ℓ) :
    overlapParityCheckMatrix k d ℓ (.inl p) (.inr s) = 0 := by
  rfl

/-- Entry of `overlapParityCheckMatrix` at a shared check row and unshared column. -/
@[simp]
theorem overlapParityCheckMatrix_apply_inr_inl_inl (k d ℓ : ℕ)
    (s : Fin (ℓ - 1)) (p : Fin k × Fin (d - ℓ)) :
    overlapParityCheckMatrix k d ℓ (.inr (.inl s)) (.inl p) = 0 := by
  rfl

/-- Entry of `overlapParityCheckMatrix` at a shared check row and shared column. -/
@[simp]
theorem overlapParityCheckMatrix_apply_inr_inl_inr (k d ℓ : ℕ)
    (s : Fin (ℓ - 1)) (s' : Fin ℓ) :
    overlapParityCheckMatrix k d ℓ (.inr (.inl s)) (.inr s') =
      if s'.val = s.val ∨ s'.val = s.val + 1 then 1 else 0 := by
  rfl

/-- Entry of `overlapParityCheckMatrix` at the crossing check row and unshared column. -/
@[simp]
theorem overlapParityCheckMatrix_apply_inr_inr_inl (k d ℓ : ℕ)
    (i' : Fin k) (j' : Fin (d - ℓ)) :
    overlapParityCheckMatrix k d ℓ (.inr (.inr ())) (.inl (i', j')) =
      if j'.val = 0 then 1 else 0 := by
  rfl

/-- Entry of `overlapParityCheckMatrix` at the crossing check row and shared column. -/
@[simp]
theorem overlapParityCheckMatrix_apply_inr_inr_inr (k d ℓ : ℕ) (s' : Fin ℓ) :
    overlapParityCheckMatrix k d ℓ (.inr (.inr ())) (.inr s') =
      if s'.val = 0 then 1 else 0 := by
  rfl

/-- Simplification helper for the support indicator of a `0`/`1` entry in `ZMod 2`. -/
private theorem ite_zmod2_ne_zero (P : Prop) [Decidable P] :
    (if (if P then (1 : ZMod 2) else 0) ≠ 0 then (1 : ℕ) else 0) = if P then 1 else 0 := by
  split_ifs <;> simp_all

/-- Helper computing the sum of a two-point indicator `j'.val = a ∨ j'.val = a + 1` over `Fin n`
when `a + 1 < n`. -/
private theorem sum_fin_indicator_pair {n a : ℕ} (ha : a + 1 < n) :
    (∑ j' : Fin n, if j'.val = a ∨ j'.val = a + 1 then (1 : ℕ) else 0) = 2 := by
  let j₀ : Fin n := ⟨a, by omega⟩
  let j₁ : Fin n := ⟨a + 1, ha⟩
  have hne : j₀ ≠ j₁ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp [j₀, j₁] at hval; omega
  have hrew : (fun j' : Fin n ↦ if j'.val = a ∨ j'.val = a + 1 then (1 : ℕ) else 0) =
      fun j' : Fin n ↦ if j' = j₀ ∨ j' = j₁ then 1 else 0 := by
    ext j'; simp [j₀, j₁, Fin.ext_iff]
  have hset : Finset.univ.filter (fun j' : Fin n ↦ j' = j₀ ∨ j' = j₁) = {j₀, j₁} := by
    ext j'; simp
  rw [hrew, ← Finset.card_filter, hset, Finset.card_pair hne]

/-- Helper computing the sum of a single-point indicator `j'.val = 0` over `Fin n` when `1 ≤ n`. -/
private theorem sum_fin_indicator_zero {n : ℕ} (hn : 1 ≤ n) :
    (∑ j' : Fin n, if j'.val = 0 then (1 : ℕ) else 0) = 1 := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hrew : (fun j' : Fin n ↦ if j'.val = 0 then (1 : ℕ) else 0) =
      fun j' : Fin n ↦ if j' = j₀ then 1 else 0 := by
    ext j'; simp [j₀, Fin.ext_iff]
  rw [hrew]; simp

/-- Every check row `Sum.inl (i, j)` in the first $k$ unshared groups of
`overlapParityCheckMatrix k d ℓ` has Hamming weight $2$. -/
@[simp]
theorem hammingNorm_row_overlapParityCheckMatrix_inl (k d ℓ : ℕ)
    (p : Fin k × Fin (d - ℓ - 1)) :
    hammingNorm ((overlapParityCheckMatrix k d ℓ).row (.inl p)) = 2 := by
  rcases p with ⟨i, j⟩
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinr : (∑ s : Fin ℓ,
      if (overlapParityCheckMatrix k d ℓ).row (.inl (i, j)) (.inr s) ≠ 0 then 1 else 0) = 0 := by
    simp [overlapParityCheckMatrix, Matrix.row_apply]
  have hinl : (∑ i' : Fin k, ∑ j' : Fin (d - ℓ),
      if (overlapParityCheckMatrix k d ℓ).row (.inl (i, j)) (.inl (i', j')) ≠ 0
        then (1 : ℕ) else 0) =
      ∑ i' : Fin k, if i' = i then
        (∑ j' : Fin (d - ℓ), if j'.val = j.val ∨ j'.val = j.val + 1 then 1 else 0) else 0 := by
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    by_cases hi : i' = i
    · subst hi; simp only [ite_true]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      change (if (if i' = i' ∧ (j'.val = j.val ∨ j'.val = j.val + 1) then (1 : ZMod 2) else 0) ≠ 0
          then (1 : ℕ) else 0) = _
      rw [ite_zmod2_ne_zero]; simp
    · simp [overlapParityCheckMatrix, Matrix.row_apply, hi]
  rw [hinr, add_zero, hinl, Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact sum_fin_indicator_pair (by omega)

/-- Every check row `Sum.inr (Sum.inl s)` in the $(k + 1)$-st shared group of
`overlapParityCheckMatrix k d ℓ` has Hamming weight $2$. -/
@[simp]
theorem hammingNorm_row_overlapParityCheckMatrix_inr_inl (k d ℓ : ℕ)
    (s : Fin (ℓ - 1)) :
    hammingNorm ((overlapParityCheckMatrix k d ℓ).row (.inr (.inl s))) = 2 := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_sum_type]
  have hinl : (∑ p : Fin k × Fin (d - ℓ),
      if (overlapParityCheckMatrix k d ℓ).row (.inr (.inl s)) (.inl p) ≠ 0 then 1 else 0) = 0 := by
    simp [overlapParityCheckMatrix, Matrix.row_apply]
  have hinr : (∑ s' : Fin ℓ,
      if (overlapParityCheckMatrix k d ℓ).row (.inr (.inl s)) (.inr s') ≠ 0
        then (1 : ℕ) else 0) =
      ∑ s' : Fin ℓ, if s'.val = s.val ∨ s'.val = s.val + 1 then 1 else 0 := by
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    change (if (if s'.val = s.val ∨ s'.val = s.val + 1 then (1 : ZMod 2) else 0) ≠ 0
        then (1 : ℕ) else 0) = _
    exact ite_zmod2_ne_zero _
  rw [hinl, zero_add, hinr]
  exact sum_fin_indicator_pair (by omega)

/-- When $1 \le d - \ell$ and $1 \le \ell$, the single crossing check row `Sum.inr (Sum.inr ())` in
the $(k + 2)$-nd group of `overlapParityCheckMatrix k d ℓ` has Hamming weight $k + 1$. -/
@[simp]
theorem hammingNorm_row_overlapParityCheckMatrix_inr_inr {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    hammingNorm ((overlapParityCheckMatrix k d ℓ).row (.inr (.inr ()))) = k + 1 := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinl : (∑ i' : Fin k, ∑ j' : Fin (d - ℓ),
      if (overlapParityCheckMatrix k d ℓ).row (.inr (.inr ())) (.inl (i', j')) ≠ 0
        then (1 : ℕ) else 0) = k := by
    have hinner : ∀ i' : Fin k, (∑ j' : Fin (d - ℓ),
        if (overlapParityCheckMatrix k d ℓ).row (.inr (.inr ())) (.inl (i', j')) ≠ 0
          then (1 : ℕ) else 0) = 1 := fun i' ↦ by
      have hrew : (∑ j' : Fin (d - ℓ),
          if (overlapParityCheckMatrix k d ℓ).row (.inr (.inr ())) (.inl (i', j')) ≠ 0
            then (1 : ℕ) else 0) = ∑ j' : Fin (d - ℓ), if j'.val = 0 then 1 else 0 :=
        Finset.sum_congr rfl fun j' _ ↦ ite_zmod2_ne_zero (j'.val = 0)
      rw [hrew, sum_fin_indicator_zero hdℓ]
    simp_rw [hinner]; simp
  have hinr : (∑ s' : Fin ℓ,
      if (overlapParityCheckMatrix k d ℓ).row (.inr (.inr ())) (.inr s') ≠ 0
        then (1 : ℕ) else 0) = 1 := by
    have hrew : (∑ s' : Fin ℓ,
        if (overlapParityCheckMatrix k d ℓ).row (.inr (.inr ())) (.inr s') ≠ 0
          then (1 : ℕ) else 0) = ∑ s' : Fin ℓ, if s'.val = 0 then 1 else 0 :=
      Finset.sum_congr rfl fun s' _ ↦ ite_zmod2_ne_zero (s'.val = 0)
    rw [hrew, sum_fin_indicator_zero hℓ]
  rw [hinl, hinr]

/-- When $1 \le d - \ell$ and $1 \le \ell$, the total Hamming weight across all
$k(d - \ell - 1) + \ell$ rows of `overlapParityCheckMatrix k d ℓ` is
$2(k(d - \ell - 1) + \ell - 1) + (k + 1)$. -/
theorem sum_hammingNorm_row_overlapParityCheckMatrix {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (∑ r : OverlapCheckIdx k d ℓ, hammingNorm ((overlapParityCheckMatrix k d ℓ).row r)) =
      2 * (k * (d - ℓ - 1) + (ℓ - 1)) + (k + 1) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hammingNorm_row_overlapParityCheckMatrix_inl,
    hammingNorm_row_overlapParityCheckMatrix_inr_inl,
    hammingNorm_row_overlapParityCheckMatrix_inr_inr hdℓ hℓ,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    smul_eq_mul]
  ring

/-! ### Syndrome evaluation and parity-check characterization -/

/-- Helper computing the dot product of a two-point indicator `j'.val = a ∨ j'.val = a + 1` with a
word `y : Fin n → ZMod 2` when `a + 1 < n`. -/
private theorem sum_fin_pair_zmod2 {n a : ℕ} (ha : a + 1 < n) (y : Fin n → ZMod 2) :
    (∑ j' : Fin n, (if j'.val = a ∨ j'.val = a + 1 then (1 : ZMod 2) else 0) * y j') =
      y ⟨a, by omega⟩ + y ⟨a + 1, ha⟩ := by
  let j₀ : Fin n := ⟨a, by omega⟩
  let j₁ : Fin n := ⟨a + 1, ha⟩
  have hne : j₀ ≠ j₁ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp [j₀, j₁] at hval; omega
  have hrew : (fun j' : Fin n ↦ (if j'.val = a ∨ j'.val = a + 1 then (1 : ZMod 2) else 0) * y j') =
      fun j' : Fin n ↦ if j' ∈ ({j₀, j₁} : Finset (Fin n)) then y j' else 0 := by
    ext j'
    simp only [Finset.mem_insert, Finset.mem_singleton, j₀, j₁, Fin.ext_iff]
    split_ifs <;> simp
  rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_pair hne]

/-- Helper computing the dot product of a single-point indicator `j'.val = 0` with a word
`y : Fin n → ZMod 2` when `1 ≤ n`. -/
private theorem sum_fin_zero_zmod2 {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ZMod 2) :
    (∑ j' : Fin n, (if j'.val = 0 then (1 : ZMod 2) else 0) * y j') = y ⟨0, hn⟩ := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hrew : (fun j' : Fin n ↦ (if j'.val = 0 then (1 : ZMod 2) else 0) * y j') =
      fun j' : Fin n ↦ if j' = j₀ then y j' else 0 := by
    ext j'; simp only [j₀, Fin.ext_iff]; split_ifs <;> simp
  rw [hrew]; simp [j₀]

/-- Syndrome component of `overlapParityCheckMatrix k d ℓ *ᵥ x` at an unshared check
`Sum.inl (i, j)`. -/
theorem mulVec_overlapParityCheckMatrix_inl (k d ℓ : ℕ) (x : OverlapCoord k d ℓ → ZMod 2)
    (i : Fin k) (j : Fin (d - ℓ - 1)) :
    (overlapParityCheckMatrix k d ℓ *ᵥ x) (.inl (i, j)) =
      x (.inl (i, ⟨j.val, by omega⟩)) + x (.inl (i, ⟨j.val + 1, by omega⟩)) := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinr :
      (∑ s : Fin ℓ, overlapParityCheckMatrix k d ℓ (.inl (i, j)) (.inr s) * x (.inr s)) = 0 := by
    simp [overlapParityCheckMatrix]
  have hinl : (∑ i' : Fin k, ∑ j' : Fin (d - ℓ),
      overlapParityCheckMatrix k d ℓ (.inl (i, j)) (.inl (i', j')) * x (.inl (i', j'))) =
      ∑ i' : Fin k, if i' = i then (∑ j' : Fin (d - ℓ),
        (if j'.val = j.val ∨ j'.val = j.val + 1 then (1 : ZMod 2) else 0) * x (.inl (i, j')))
      else 0 := by
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    by_cases hi : i' = i
    · subst hi; simp [overlapParityCheckMatrix]
    · simp [overlapParityCheckMatrix, hi]
  rw [hinr, add_zero, hinl, Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact sum_fin_pair_zmod2 (by omega) (fun j' ↦ x (.inl (i, j')))

/-- Syndrome component of `overlapParityCheckMatrix k d ℓ *ᵥ x` at a shared check
`Sum.inr (Sum.inl s)`. -/
theorem mulVec_overlapParityCheckMatrix_inr_inl (k d ℓ : ℕ) (x : OverlapCoord k d ℓ → ZMod 2)
    (s : Fin (ℓ - 1)) :
    (overlapParityCheckMatrix k d ℓ *ᵥ x) (.inr (.inl s)) =
      x (.inr ⟨s.val, by omega⟩) + x (.inr ⟨s.val + 1, by omega⟩) := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_sum_type]
  have hinl : (∑ p : Fin k × Fin (d - ℓ),
      overlapParityCheckMatrix k d ℓ (.inr (.inl s)) (.inl p) * x (.inl p)) = 0 := by
    simp [overlapParityCheckMatrix]
  rw [hinl, zero_add]
  exact sum_fin_pair_zmod2 (by omega) (fun s' ↦ x (.inr s'))

/-- Syndrome component of `overlapParityCheckMatrix k d ℓ *ᵥ x` at the crossing check
`Sum.inr (Sum.inr ())` when $1 \le d - \ell$ and $1 \le \ell$. -/
theorem mulVec_overlapParityCheckMatrix_inr_inr {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ)
    (x : OverlapCoord k d ℓ → ZMod 2) :
    (overlapParityCheckMatrix k d ℓ *ᵥ x) (.inr (.inr ())) =
      (∑ i : Fin k, x (.inl (i, ⟨0, hdℓ⟩))) + x (.inr ⟨0, hℓ⟩) := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ sum_fin_zero_zmod2 hdℓ (fun j' ↦ x (.inl (i, j')))
  · exact sum_fin_zero_zmod2 hℓ (fun s' ↦ x (.inr s'))

/-- Over `ZMod 2`, two elements sum to zero if and only if they are equal. -/
private theorem zmod2_add_eq_zero_iff {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  have h : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
  exact h a b

/-- A word `y : Fin n → ZMod 2` (with $1 \le n$) satisfies `y j + y (j + 1) = 0` for all
`j : Fin (n - 1)` if and only if `y j = y 0` for all `j : Fin n`. -/
private theorem fin_const_iff_adjacent_add_eq_zero {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ZMod 2) :
    (∀ j : Fin (n - 1), y ⟨j.val, by omega⟩ + y ⟨j.val + 1, by omega⟩ = 0) ↔
      ∀ j : Fin n, y j = y ⟨0, hn⟩ := by
  constructor
  · intro hadj ⟨m, hm⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      exact (zmod2_add_eq_zero_iff.mp (hadj ⟨m, by omega⟩)).symm.trans (ih (by omega))
  · intro hconst j
    rw [hconst ⟨j.val, by omega⟩, hconst ⟨j.val + 1, by omega⟩]
    exact CharTwo.add_self_eq_zero _

/-- When $1 \le d - \ell$ and $1 \le \ell$, the kernel of `overlapParityCheckMatrix k d ℓ` is
`overlappedRepetitionCode k d ℓ`. -/
theorem checkedBy_overlapParityCheckMatrix {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (overlapParityCheckMatrix k d ℓ).checkedBy = overlappedRepetitionCode k d ℓ := by
  ext x
  rw [Matrix.mem_checkedBy_iff, mem_overlappedRepetitionCode_iff_const hdℓ]
  constructor
  · intro hx
    have hunshared :
        ∀ (i : Fin k) (j : Fin (d - ℓ)), x (.inl (i, j)) = x (.inl (i, ⟨0, hdℓ⟩)) := by
      intro i
      rw [← fin_const_iff_adjacent_add_eq_zero hdℓ (fun j ↦ x (.inl (i, j)))]
      intro j
      have hrow := congrFun hx (.inl (i, j))
      rwa [mulVec_overlapParityCheckMatrix_inl] at hrow
    have hshared_const : ∀ s : Fin ℓ, x (.inr s) = x (.inr ⟨0, hℓ⟩) := by
      rw [← fin_const_iff_adjacent_add_eq_zero hℓ (fun s ↦ x (.inr s))]
      intro s
      have hrow := congrFun hx (.inr (.inl s))
      rwa [mulVec_overlapParityCheckMatrix_inr_inl] at hrow
    have hcross : x (.inr ⟨0, hℓ⟩) = ∑ i : Fin k, x (.inl (i, ⟨0, hdℓ⟩)) := by
      have hrow := congrFun hx (.inr (.inr ()))
      rw [mulVec_overlapParityCheckMatrix_inr_inr hdℓ hℓ, Pi.zero_apply,
        zmod2_add_eq_zero_iff] at hrow
      exact hrow.symm
    exact ⟨hunshared, fun s ↦ (hshared_const s).trans hcross⟩
  · rintro ⟨hunshared, hshared⟩
    ext (⟨i, j⟩ | (s | ⟨⟩))
    · rw [mulVec_overlapParityCheckMatrix_inl, Pi.zero_apply]
      exact (fin_const_iff_adjacent_add_eq_zero hdℓ (fun j' ↦ x (.inl (i, j')))).mpr
        (hunshared i) j
    · rw [mulVec_overlapParityCheckMatrix_inr_inl, Pi.zero_apply]
      have hconst : ∀ s' : Fin ℓ, x (.inr s') = x (.inr ⟨0, hℓ⟩) :=
        fun s' ↦ (hshared s').trans (hshared ⟨0, hℓ⟩).symm
      exact (fin_const_iff_adjacent_add_eq_zero hℓ (fun s' ↦ x (.inr s'))).mpr hconst s
    · rw [mulVec_overlapParityCheckMatrix_inr_inr hdℓ hℓ, Pi.zero_apply, zmod2_add_eq_zero_iff]
      exact (hshared ⟨0, hℓ⟩).symm

/-- When $1 \le d - \ell$ and $1 \le \ell$, `overlapParityCheckMatrix k d ℓ` is a parity-check
matrix for `overlappedRepetitionCode k d ℓ`. -/
theorem isParityCheckMatrix_overlapParityCheckMatrix {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (overlappedRepetitionCode k d ℓ).IsParityCheckMatrix (overlapParityCheckMatrix k d ℓ) :=
  (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mpr (checkedBy_overlapParityCheckMatrix hdℓ hℓ)

/-- When $1 \le d - \ell$ and $1 \le \ell$, the rows of `overlapParityCheckMatrix k d ℓ` generate
the Euclidean dual of `overlappedRepetitionCode k d ℓ`. -/
@[simp]
theorem generatedBy_overlapParityCheckMatrix {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (overlapParityCheckMatrix k d ℓ).generatedBy =
      (overlappedRepetitionCode k d ℓ).euclideanDual :=
  (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp
    (TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp
      (isParityCheckMatrix_overlapParityCheckMatrix hdℓ hℓ))

/-- When $1 \le d - \ell$ and $1 \le \ell$, the product
`overlapParityCheckMatrix k d ℓ * (overlapGeneratorMatrix k d ℓ)ᵀ` vanishes. -/
@[simp]
theorem overlapParityCheckMatrix_mul_transpose_overlapGeneratorMatrix {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    overlapParityCheckMatrix k d ℓ * (overlapGeneratorMatrix k d ℓ).transpose = 0 :=
  (isGeneratorMatrix_overlapGeneratorMatrix k d ℓ).mul_transpose_eq_zero
    (isParityCheckMatrix_overlapParityCheckMatrix hdℓ hℓ)

/-- When $1 \le d - \ell$ and $1 \le \ell$, the $k(d - \ell - 1) + \ell$ rows of
`overlapParityCheckMatrix k d ℓ` are linearly independent over $\mathbb{F}_2$. -/
theorem linearIndependent_row_overlapParityCheckMatrix {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    LinearIndependent (ZMod 2) (overlapParityCheckMatrix k d ℓ).row := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card (OverlapCheckIdx k d ℓ) =
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (overlapParityCheckMatrix k d ℓ).row))
  rw [← Matrix.generatedBy_eq_span_rows, generatedBy_overlapParityCheckMatrix hdℓ hℓ]
  have hsum := Submodule.finrank_add_finrank_euclideanDual (overlappedRepetitionCode k d ℓ)
  have hlt : ℓ < d := by omega
  rw [finrank_overlappedRepetitionCode hlt, card_overlapCoord] at hsum
  rw [card_overlapCheckIdx_eq_sub hdℓ hℓ]
  omega

/-! ### Biased quantum CSS code interpretation -/

/-- Interpretation of the $[k(d - \ell) + \ell, k, d]_2$ classical overlapped repetition code as
a biased quantum CSS code with $0$ $X$-stabilizers and $k(d - \ell - 1) + \ell$ $Z$-stabilizers
grouped into $k + 2$ sets (`OverlapCheckIdx k d ℓ`) via `overlapParityCheckMatrix k d ℓ`. -/
def overlappedBiasedZCSS (k d ℓ : ℕ) :
    QuantumCoding.CSSCode (OverlapCoord k d ℓ) (Fin 0) (OverlapCheckIdx k d ℓ) :=
  ⟨0, overlapParityCheckMatrix k d ℓ⟩

/-- Definitional expansion of `overlappedBiasedZCSS`. -/
theorem overlappedBiasedZCSS_def (k d ℓ : ℕ) :
    overlappedBiasedZCSS k d ℓ = ⟨0, overlapParityCheckMatrix k d ℓ⟩ := by
  rfl

/-- The $X$-check matrix of `overlappedBiasedZCSS k d ℓ` is `0`. -/
@[simp]
theorem overlappedBiasedZCSS_hX (k d ℓ : ℕ) :
    (overlappedBiasedZCSS k d ℓ).hX = 0 := by
  rfl

/-- The $Z$-check matrix of `overlappedBiasedZCSS k d ℓ` is `overlapParityCheckMatrix k d ℓ`. -/
@[simp]
theorem overlappedBiasedZCSS_hZ (k d ℓ : ℕ) :
    (overlappedBiasedZCSS k d ℓ).hZ = overlapParityCheckMatrix k d ℓ := by
  rfl

/-- `overlappedBiasedZCSS k d ℓ` trivially satisfies CSS commutativity ($H_X H_Z^{\mathsf{T}} = 0$).
-/
theorem overlappedBiasedZCSS_commutes (k d ℓ : ℕ) :
    (overlappedBiasedZCSS k d ℓ).Commutes := by
  rw [CSSCode.commutes_iff, overlappedBiasedZCSS_hX, Matrix.zero_mul]

/-- The $X$-stabilizer code of `overlappedBiasedZCSS k d ℓ` is trivial (`⊥`). -/
@[simp]
theorem overlappedBiasedZCSS_xStabilizerCode (k d ℓ : ℕ) :
    (overlappedBiasedZCSS k d ℓ).xStabilizerCode = ⊥ := by
  rw [CSSCode.xStabilizerCode_def, overlappedBiasedZCSS_hX, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  exact Matrix.vecMul_zero a

/-- When $1 \le d - \ell$ and $1 \le \ell$, the $X$-normalizer code of
`overlappedBiasedZCSS k d ℓ` equals `overlappedRepetitionCode k d ℓ`. -/
@[simp]
theorem overlappedBiasedZCSS_xNormalizerCode {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (overlappedBiasedZCSS k d ℓ).xNormalizerCode = overlappedRepetitionCode k d ℓ := by
  rw [CSSCode.xNormalizerCode_def, overlappedBiasedZCSS_hZ,
    checkedBy_overlapParityCheckMatrix hdℓ hℓ]

/-- When $1 \le d - \ell$ and $1 \le \ell$, `overlappedBiasedZCSS k d ℓ` has
$k(d - \ell - 1) + \ell$ total $Z$-stabilizer generators. -/
theorem overlappedBiasedZCSS_numZChecks {k d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (OverlapCheckIdx k d ℓ) = k * (d - ℓ - 1) + ℓ :=
  card_overlapCheckIdx hℓ

/-- Every $Z$-stabilizer in the first $k$ unshared groups of `overlappedBiasedZCSS k d ℓ` has
weight $2$. -/
@[simp]
theorem overlappedBiasedZCSS_zCheckWeight_inl (k d ℓ : ℕ) (p : Fin k × Fin (d - ℓ - 1)) :
    (overlappedBiasedZCSS k d ℓ).zCheckWeight (.inl p) = 2 := by
  rw [CSSCode.zCheckWeight_eq_hammingNorm, overlappedBiasedZCSS_hZ]
  exact hammingNorm_row_overlapParityCheckMatrix_inl k d ℓ p

/-- Every $Z$-stabilizer in the $(k + 1)$-st shared group of `overlappedBiasedZCSS k d ℓ` has
weight $2$. -/
@[simp]
theorem overlappedBiasedZCSS_zCheckWeight_inr_inl (k d ℓ : ℕ) (s : Fin (ℓ - 1)) :
    (overlappedBiasedZCSS k d ℓ).zCheckWeight (.inr (.inl s)) = 2 := by
  rw [CSSCode.zCheckWeight_eq_hammingNorm, overlappedBiasedZCSS_hZ]
  exact hammingNorm_row_overlapParityCheckMatrix_inr_inl k d ℓ s

/-- When $1 \le d - \ell$ and $1 \le \ell$, the single crossing $Z$-stabilizer in the $(k + 2)$-nd
group of `overlappedBiasedZCSS k d ℓ` has weight $k + 1$. -/
@[simp]
theorem overlappedBiasedZCSS_zCheckWeight_inr_inr {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (overlappedBiasedZCSS k d ℓ).zCheckWeight (.inr (.inr ())) = k + 1 := by
  rw [CSSCode.zCheckWeight_eq_hammingNorm, overlappedBiasedZCSS_hZ]
  exact hammingNorm_row_overlapParityCheckMatrix_inr_inr hdℓ hℓ

/-- When $1 \le d - \ell$ and $1 \le \ell$, `overlappedBiasedZCSS k d ℓ` encodes $k$ logical
qubits. -/
@[simp]
theorem overlappedBiasedZCSS_logicalDim {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (overlappedBiasedZCSS k d ℓ).logicalDim = k := by
  rw [CSSCode.logicalDim_def, overlappedBiasedZCSS_hX, overlappedBiasedZCSS_hZ, Matrix.rank_zero,
    Nat.sub_zero, ← Matrix.finrank_generatedBy, generatedBy_overlapParityCheckMatrix hdℓ hℓ]
  have hsum := Submodule.finrank_add_finrank_euclideanDual (overlappedRepetitionCode k d ℓ)
  have hlt : ℓ < d := by omega
  rw [finrank_overlappedRepetitionCode hlt] at hsum
  omega

/-- When $0 < k$, $0 < d$, $1 \le \ell$, and $\ell \le d / 2$, the $X$-distance of
`overlappedBiasedZCSS k d ℓ` is $d$. -/
@[simp]
theorem overlappedBiasedZCSS_xDist {k d ℓ : ℕ} (hk : 0 < k) (hd : 0 < d) (hℓ1 : 1 ≤ ℓ)
    (hℓ2 : ℓ ≤ d / 2) :
    (overlappedBiasedZCSS k d ℓ).xDist = d := by
  have hdℓ : 1 ≤ d - ℓ := by omega
  have hle : ℓ ≤ d := by omega
  have hENat : (overlappedBiasedZCSS k d ℓ).xDistENat = (d : ℕ∞) := by
    apply le_antisymm
    · let i₀ : Fin k := ⟨0, hk⟩
      let v₀ : OverlapCoord k d ℓ → ZMod 2 := overlapEncodeLinearMap k d ℓ (Pi.single i₀ 1)
      have hv₀_norm : hammingNorm v₀ = d :=
        hammingNorm_overlapEncodeLinearMap_single k hle i₀
      have hv₀_ne : v₀ ≠ 0 := by
        rw [← hammingNorm_ne_zero_iff, hv₀_norm]
        exact hd.ne'
      have hv₀_mem : v₀ ∈ (overlappedBiasedZCSS k d ℓ).xNormalizerCode := by
        rw [overlappedBiasedZCSS_xNormalizerCode hdℓ hℓ1, mem_overlappedRepetitionCode_iff]
        exact ⟨Pi.single i₀ 1, rfl⟩
      have hv₀_not : v₀ ∉ (overlappedBiasedZCSS k d ℓ).xStabilizerCode := by
        rw [overlappedBiasedZCSS_xStabilizerCode, Submodule.mem_bot]
        exact hv₀_ne
      simpa [hv₀_norm] using CSSCode.xDistENat_le_hammingNorm hv₀_mem hv₀_not
    · rw [CSSCode.le_xDistENat_iff]
      intro v hv_mem hv_not
      rw [overlappedBiasedZCSS_xNormalizerCode hdℓ hℓ1, mem_overlappedRepetitionCode_iff] at hv_mem
      rw [overlappedBiasedZCSS_xStabilizerCode, Submodule.mem_bot] at hv_not
      obtain ⟨u, rfl⟩ := hv_mem
      have hu_ne : u ≠ 0 := fun h ↦ hv_not (h ▸ (overlapEncodeLinearMap k d ℓ).map_zero)
      exact Nat.cast_le.mpr (le_hammingNorm_overlapEncodeLinearMap hu_ne hℓ2)
  have hnot : (overlappedBiasedZCSS k d ℓ).xDistENat ≠ ⊤ := by
    rw [hENat]
    exact ENat.natCast_ne_top d
  have hcoe := CSSCode.xDistENat_eq_coe_xDist hnot
  rw [hENat] at hcoe
  exact Nat.cast_injective hcoe.symm

/-! ### Grouped syndrome decoding complexity -/

/-- Number of grouped decoding rules $k 2^{d - \ell - 1} + 2^{\ell - 1} + 2$ required by the
$(k + 2)$-group stabilizer decomposition of the $[k(d - \ell) + \ell, k, d]$ overlapped repetition
code. -/
def overlapGroupedDecodingRules (k d ℓ : ℕ) : ℕ :=
  k * 2 ^ (d - ℓ - 1) + 2 ^ (ℓ - 1) + 2

/-- Unfolding lemma for `overlapGroupedDecodingRules`. -/
theorem overlapGroupedDecodingRules_def (k d ℓ : ℕ) :
    overlapGroupedDecodingRules k d ℓ = k * 2 ^ (d - ℓ - 1) + 2 ^ (ℓ - 1) + 2 := by
  rfl

/-- Size $2^{k(d - \ell - 1) + \ell}$ of the full unstructured syndrome table for the
$[k(d - \ell) + \ell, k, d]$ overlapped repetition code. -/
def overlapFullSyndromeTableSize (k d ℓ : ℕ) : ℕ :=
  2 ^ (k * (d - ℓ - 1) + ℓ)

/-- Unfolding lemma for `overlapFullSyndromeTableSize`. -/
theorem overlapFullSyndromeTableSize_def (k d ℓ : ℕ) :
    overlapFullSyndromeTableSize k d ℓ = 2 ^ (k * (d - ℓ - 1) + ℓ) := by
  rfl

/-- By induction on $n$, $(n + 2) \cdot 2^a \le 2^{(n + 2) \cdot a}$ for all $a \ge 1$. -/
private theorem add_two_mul_two_pow_le_two_pow_mul (n : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (n + 2) * 2 ^ a ≤ 2 ^ ((n + 2) * a) := by
  have h2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  induction n with
  | zero =>
    calc (0 + 2) * 2 ^ a = 2 * 2 ^ a := by ring
      _ ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul_right (2 ^ a) h2
      _ = 2 ^ ((0 + 2) * a) := by rw [zero_add, two_mul, Nat.pow_add]
  | succ n ih =>
    have h1 : 2 ^ a ≤ 2 ^ ((n + 2) * a) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    calc (n + 1 + 2) * 2 ^ a = (n + 2) * 2 ^ a + 2 ^ a := by ring
      _ ≤ 2 ^ ((n + 2) * a) + 2 ^ ((n + 2) * a) := Nat.add_le_add ih h1
      _ = 2 ^ ((n + 2) * a) * 2 := by ring
      _ ≤ 2 ^ ((n + 2) * a) * 2 ^ a := Nat.mul_le_mul_left _ h2
      _ = 2 ^ ((n + 1 + 2) * a) := by
        rw [show (n + 1 + 2) * a = (n + 2) * a + a by ring, Nat.pow_add]

/-- For $k \ge 2$, $d - \ell \ge 2$, and $\ell \ge 1$, the number of grouped syndrome decoding
rules $k 2^{d - \ell - 1} + 2^{\ell - 1} + 2$ is strictly smaller than the full syndrome lookup
table size $2^{k(d - \ell - 1) + \ell}$. -/
theorem overlapGroupedDecodingRules_lt_overlapFullSyndromeTableSize {k d ℓ : ℕ}
    (hk : 2 ≤ k) (hdℓ : 2 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    overlapGroupedDecodingRules k d ℓ < overlapFullSyndromeTableSize k d ℓ := by
  rw [overlapGroupedDecodingRules_def, overlapFullSyndromeTableSize_def]
  set a := d - ℓ - 1
  have ha : 1 ≤ a := by omega
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hmain : (n + 2) * 2 ^ a ≤ 2 ^ ((n + 2) * a) :=
    add_two_mul_two_pow_le_two_pow_mul n ha
  have h4 : 4 ≤ 2 ^ ((n + 2) * a) := by
    calc 4 = 2 ^ 2 := by ring
      _ ≤ 2 ^ ((n + 2) * a) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have h1 : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_two_pow
  have hpart1 : (n + 2) * 2 ^ a ≤ 2 ^ ((n + 2) * a) * 2 ^ (ℓ - 1) := by
    calc (n + 2) * 2 ^ a ≤ 2 ^ ((n + 2) * a) * 1 := by linarith
      _ ≤ 2 ^ ((n + 2) * a) * 2 ^ (ℓ - 1) := Nat.mul_le_mul_left _ h1
  have hpart2 : 2 ^ (ℓ - 1) + 2 < 2 ^ ((n + 2) * a) * 2 ^ (ℓ - 1) := by
    calc 2 ^ (ℓ - 1) + 2 < 4 * 2 ^ (ℓ - 1) := by linarith
      _ ≤ 2 ^ ((n + 2) * a) * 2 ^ (ℓ - 1) := Nat.mul_le_mul_right _ h4
  have hℓ_split : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega, Nat.pow_add, pow_one]
  rw [Nat.pow_add, hℓ_split]
  linarith

end Papers.arxiv_2510_21030
