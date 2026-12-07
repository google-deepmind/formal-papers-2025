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

public import Papers.arxiv_2510_21030.CSSPrelims
public import Papers.arxiv_2510_21030.OverlappedRepetition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constant-Excitation Collective Coherent Error Design and Bosonic Overlapped-Repetition Codes

This module formalizes Sections IV.B and IV.C of En-Jui Chang, *"Overlapped-repetition Shor codes
achieving fourfold asymptotic rate"* (`arXiv:2510.21030v2`), under standard Lean axioms, built on
the canonical `QuantumCoding.CSSCode`, `QuantumInformation.QubitSpace`, and `TauCeti.LinearCode`
carriers:

1. **Collective Coherent Error Adapted Constant-Excitation Design (Section IV.B)**:
   - The complement dual-rail map $(\overline{|0\rangle}, \overline{|1\rangle}) \mapsto
     (|01\cdots 01\rangle, |10\cdots 10\rangle)$ on an even-length repetition block of length $2m$
     (`dualRailMask`, `dualRailZero`, `dualRailOne`), maintaining constant excitation weight $m$
     and Hamming distance $2m$.
   - The constant-excitation overlapped-repetition coset code `constantExcitationOverlapCode k d ℓ`
     (for even $d - \ell$ and even $\ell$) and the outer-code constant-excitation encoding
     (`outerShorDualRailMask`, valid whenever $d$ is even, even if $d - \ell$ or $\ell$ is odd),
     preserving code cardinality and minimum Hamming distance $d$ with zero qubit overhead.
   - The collective coherent Pauli-$Z$ Hamiltonian
     `collectiveCoherentZHamiltonian n = ∑ j : Fin n, pauliZOp j` on
     `QuantumInformation.QubitSpace n`, its exact eigenvalue $(n - 2w)$ on any weight-$w$
     computational basis ket $|x\rangle$, its decoherence-free annihilation on every
     constant-excitation basis state of weight $M$ on $2M$ qubits, and the full quantum CSS
     codespace bridge `collectiveCoherentZHamiltonian_pauliXProd_eq_zero_of_mem_cssCodespace`
     showing that transversal Pauli-$X$ masking maps `C.cssCodespace` into the zero-eigenspace
     of `collectiveCoherentZHamiltonian (2 * M)` whenever every $X$-normalizer word shifted by the
     mask has Hamming weight $M$.
2. **Bosonic Overlapped-Repetition Codes (Section IV.C)**:
   - The single-mode bosonic excitation map `singleModeBosonExcitation` and the $(k + 1)$-mode Fock
     occupation map `bosonizeOverlapWord` merging indistinguishable excitations within each of the
     $k$ unshared blocks and the $1$ shared block of `overlappedRepetitionCode k d ℓ` into $k + 1$
     bosonic oscillator modes, establishing total photon number conservation, injectivity for
     $\ell < d$, and exact $\ell_1$ Fock-mode excitation distance
     $\sum_m |n_m(x) - n_m(y)| = d_{\mathrm{H}}(x, y) \ge d$.

## Main declarations

* `Papers.arxiv_2510_21030.dualRailMask`, `dualRailZero`, `dualRailOne`,
  `hammingNorm_const_add_dualRailMask`, `hammingDist_dualRailZero_dualRailOne`.
* `Papers.arxiv_2510_21030.overlapDualRailMask`, `constantExcitationOverlapCode`,
  `hammingNorm_mem_constantExcitationOverlapCode`, `outerShorDualRailMask`,
  `hammingNorm_outerShorConstantExcitation`, `card_constantExcitationOverlapCode`,
  `hammingMinDist_constantExcitationOverlapCode_eq`.
* `Papers.arxiv_2510_21030.collectiveCoherentZHamiltonian`,
  `collectiveCoherentZHamiltonian_ket`,
  `collectiveCoherentZHamiltonian_ket_of_constant_excitation`,
  `mem_xNormalizerCode_of_mem_cssCodespace_of_ne_zero`,
  `collectiveCoherentZHamiltonian_pauliXProd_eq_zero_of_mem_cssCodespace`.
* `Papers.arxiv_2510_21030.singleModeBosonExcitation`, `bosonizeOverlapWord`,
  `sum_bosonizeOverlapWord`, `bosonizeOverlapWord_injOn_overlappedRepetitionCode`,
  `l1Dist_bosonizeOverlapWord_eq_hammingDist`, `le_l1Dist_bosonizeOverlapWord`.
-/

public section

namespace Papers.arxiv_2510_21030

open Finset QuantumCoding QuantumInformation TauCeti

/-! ## Section IV.B: Collective Coherent Error Adapted Constant-Excitation Design -/

section ConstantExcitation

/-- Alternating bit-flip mask $0101\cdots 01 \in \mathbb{F}_2^{2m}$ implementing the complement
dual-rail map $(\overline{|0\rangle}, \overline{|1\rangle}) \mapsto
(|01\cdots 01\rangle, |10\cdots 10\rangle)$ on an even-length repetition block of length $2m$. -/
def dualRailMask (m : ℕ) : Fin (2 * m) → ZMod 2 :=
  fun j ↦ if j.val % 2 = 1 then 1 else 0

/-- Definitional expansion of `dualRailMask`. -/
theorem dualRailMask_def (m : ℕ) :
    dualRailMask m = fun j : Fin (2 * m) ↦ if j.val % 2 = 1 then 1 else 0 := by
  rfl

/-- Coordinate evaluation of `dualRailMask`. -/
@[simp]
theorem dualRailMask_apply (m : ℕ) (j : Fin (2 * m)) :
    dualRailMask m j = if j.val % 2 = 1 then 1 else 0 := by
  rfl

/-- The constant-excitation dual-rail encoded $|0\rangle$ codeword
$|0101\cdots 01\rangle \in \mathbb{F}_2^{2m}$. -/
def dualRailZero (m : ℕ) : Fin (2 * m) → ZMod 2 :=
  Function.const (Fin (2 * m)) 0 + dualRailMask m

/-- Definitional expansion of `dualRailZero`. -/
theorem dualRailZero_def (m : ℕ) :
    dualRailZero m = Function.const (Fin (2 * m)) 0 + dualRailMask m := by
  rfl

/-- Coordinate evaluation of `dualRailZero`. -/
@[simp]
theorem dualRailZero_apply (m : ℕ) (j : Fin (2 * m)) :
    dualRailZero m j = if j.val % 2 = 1 then 1 else 0 := by
  simp [dualRailZero_def]

/-- The constant-excitation dual-rail encoded $|1\rangle$ codeword
$|1010\cdots 10\rangle \in \mathbb{F}_2^{2m}$. -/
def dualRailOne (m : ℕ) : Fin (2 * m) → ZMod 2 :=
  Function.const (Fin (2 * m)) 1 + dualRailMask m

/-- Definitional expansion of `dualRailOne`. -/
theorem dualRailOne_def (m : ℕ) :
    dualRailOne m = Function.const (Fin (2 * m)) 1 + dualRailMask m := by
  rfl

/-- Coordinate evaluation of `dualRailOne`. -/
@[simp]
theorem dualRailOne_apply (m : ℕ) (j : Fin (2 * m)) :
    dualRailOne m j = if j.val % 2 = 1 then 0 else 1 := by
  simp only [dualRailOne_def, Pi.add_apply, Function.const_apply, dualRailMask_apply]
  split_ifs <;> decide

private theorem sum_fin_const_add_parity_mask {n : ℕ} (hn : Even n) (b : ZMod 2) :
    (∑ j : Fin n,
      if (b + if j.val % 2 = 1 then (1 : ZMod 2) else 0) ≠ 0 then (1 : ℕ) else 0) =
      n / 2 := by
  obtain ⟨m, rfl⟩ := hn
  rw [show m + m = 2 * m by ring, Fin.sum_univ_eq_sum_range
    (fun k ↦ if (b + if k % 2 = 1 then (1 : ZMod 2) else 0) ≠ 0 then (1 : ℕ) else 0),
    Nat.mul_div_right m (by decide)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
    have h0 : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    rw [h0, h1]
    have hpair :
        (if (b + if (0 : ℕ) = 1 then (1 : ZMod 2) else 0) ≠ 0 then (1 : ℕ) else 0) +
          (if (b + if (1 : ℕ) = 1 then (1 : ZMod 2) else 0) ≠ 0 then (1 : ℕ) else 0) = 1 := by
      fin_cases b <;> decide
    rw [hpair]

/-- For any logical bit $b \in \mathbb{F}_2$, shifting the constant repetition word
$\mathrm{const}(2m, b)$ by `dualRailMask m` produces a word of exact Hamming weight $m$. -/
@[simp]
theorem hammingNorm_const_add_dualRailMask (m : ℕ) (b : ZMod 2) :
    hammingNorm (Function.const (Fin (2 * m)) b + dualRailMask m) = m := by
  rw [hammingNorm, Finset.card_filter]
  exact (sum_fin_const_add_parity_mask (even_two_mul m) b).trans
    (Nat.mul_div_right m (by decide))

/-- The alternating mask `dualRailMask m` has Hamming weight $m$. -/
@[simp]
theorem hammingNorm_dualRailMask (m : ℕ) : hammingNorm (dualRailMask m) = m := by
  simpa using hammingNorm_const_add_dualRailMask m 0

/-- The dual-rail encoded zero word `dualRailZero m` has constant excitation weight $m$. -/
@[simp]
theorem hammingNorm_dualRailZero (m : ℕ) : hammingNorm (dualRailZero m) = m :=
  hammingNorm_const_add_dualRailMask m 0

/-- The dual-rail encoded one word `dualRailOne m` has constant excitation weight $m$. -/
@[simp]
theorem hammingNorm_dualRailOne (m : ℕ) : hammingNorm (dualRailOne m) = m :=
  hammingNorm_const_add_dualRailMask m 1

/-- The two complement dual-rail codewords `dualRailZero m` and `dualRailOne m` differ in all $2m$
coordinates, maintaining Hamming distance $2m$. -/
@[simp]
theorem hammingDist_dualRailZero_dualRailOne (m : ℕ) :
    hammingDist (dualRailZero m) (dualRailOne m) = 2 * m := by
  have hne : ∀ j : Fin (2 * m), dualRailZero m j ≠ dualRailOne m j := fun j ↦ by
    simp only [dualRailZero_apply, dualRailOne_apply]
    split_ifs <;> decide
  have hfilt : (Finset.univ.filter fun j : Fin (2 * m) ↦ dualRailZero m j ≠ dualRailOne m j) =
      Finset.univ := Finset.filter_true_of_mem fun j _ ↦ hne j
  rw [hammingDist, hfilt, Finset.card_univ, Fintype.card_fin]

/-- Blockwise alternating dual-rail mask on `OverlapCoord k d ℓ`, applying the complement
dual-rail bit-flip pattern independently within each of the $k$ unshared blocks of length $d - \ell$
and within the shared block of length $\ell$. -/
def overlapDualRailMask (k d ℓ : ℕ) : OverlapCoord k d ℓ → ZMod 2
  | .inl (_, j) => if j.val % 2 = 1 then 1 else 0
  | .inr s => if s.val % 2 = 1 then 1 else 0

/-- Evaluation of `overlapDualRailMask` on an unshared coordinate `.inl p`. -/
@[simp]
theorem overlapDualRailMask_apply_inl (k d ℓ : ℕ) (p : Fin k × Fin (d - ℓ)) :
    overlapDualRailMask k d ℓ (.inl p) = if p.2.val % 2 = 1 then 1 else 0 := by
  rfl

/-- Evaluation of `overlapDualRailMask` on a shared coordinate `.inr s`. -/
@[simp]
theorem overlapDualRailMask_apply_inr (k d ℓ : ℕ) (s : Fin ℓ) :
    overlapDualRailMask k d ℓ (.inr s) = if s.val % 2 = 1 then 1 else 0 := by
  rfl

/-- The constant-excitation overlapped-repetition code obtained by shifting
`overlappedRepetitionCode k d ℓ` by `overlapDualRailMask k d ℓ`. -/
def constantExcitationOverlapCode (k d ℓ : ℕ) : Set (OverlapCoord k d ℓ → ZMod 2) :=
  (fun x ↦ x + overlapDualRailMask k d ℓ) ''
    (overlappedRepetitionCode k d ℓ : Set (OverlapCoord k d ℓ → ZMod 2))

/-- Definitional expansion of `constantExcitationOverlapCode`. -/
theorem constantExcitationOverlapCode_def (k d ℓ : ℕ) :
    constantExcitationOverlapCode k d ℓ =
      (fun x ↦ x + overlapDualRailMask k d ℓ) ''
        (overlappedRepetitionCode k d ℓ : Set (OverlapCoord k d ℓ → ZMod 2)) := by
  rfl

/-- Membership characterization for `constantExcitationOverlapCode k d ℓ`. -/
@[simp]
theorem mem_constantExcitationOverlapCode_iff {k d ℓ : ℕ} {y : OverlapCoord k d ℓ → ZMod 2} :
    y ∈ constantExcitationOverlapCode k d ℓ ↔
      ∃ u : Fin k → ZMod 2, overlapEncodeLinearMap k d ℓ u + overlapDualRailMask k d ℓ = y := by
  simp only [constantExcitationOverlapCode_def, Set.mem_image, SetLike.mem_coe,
    mem_overlappedRepetitionCode_iff]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, rfl⟩

/-- When both $d - \ell$ and $\ell$ are even, every encoded word
`overlapEncodeLinearMap k d ℓ u + overlapDualRailMask k d ℓ` has fixed total excitation weight
$(k(d - \ell) + \ell) / 2$. -/
theorem hammingNorm_overlapEncodeLinearMap_add_overlapDualRailMask {k d ℓ : ℕ}
    (hdℓ : Even (d - ℓ)) (hℓ : Even ℓ) (u : Fin k → ZMod 2) :
    hammingNorm (overlapEncodeLinearMap k d ℓ u + overlapDualRailMask k d ℓ) =
      (k * (d - ℓ) + ℓ) / 2 := by
  rw [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinl :
      (∑ i : Fin k, ∑ j : Fin (d - ℓ),
        if (overlapEncodeLinearMap k d ℓ u + overlapDualRailMask k d ℓ) (.inl (i, j)) ≠ 0
          then (1 : ℕ) else 0) = k * ((d - ℓ) / 2) := by
    have hinner : ∀ i : Fin k,
        (∑ j : Fin (d - ℓ),
          if (overlapEncodeLinearMap k d ℓ u + overlapDualRailMask k d ℓ) (.inl (i, j)) ≠ 0
            then (1 : ℕ) else 0) = (d - ℓ) / 2 := fun i ↦ by
      simpa only [Pi.add_apply, overlapEncodeLinearMap_apply_inl,
        overlapDualRailMask_apply_inl] using sum_fin_const_add_parity_mask hdℓ (u i)
    simp_rw [hinner]
    simp
  have hinr :
      (∑ s : Fin ℓ,
        if (overlapEncodeLinearMap k d ℓ u + overlapDualRailMask k d ℓ) (.inr s) ≠ 0
          then (1 : ℕ) else 0) = ℓ / 2 := by
    simpa only [Pi.add_apply, overlapEncodeLinearMap_apply_inr,
      overlapDualRailMask_apply_inr] using sum_fin_const_add_parity_mask hℓ (∑ i : Fin k, u i)
  rw [hinl, hinr]
  obtain ⟨m₁, hm₁⟩ := hdℓ
  obtain ⟨m₂, hm₂⟩ := hℓ
  rw [hm₁, hm₂, show m₁ + m₁ = 2 * m₁ by ring, show m₂ + m₂ = 2 * m₂ by ring,
    Nat.mul_div_right m₁ (by decide), Nat.mul_div_right m₂ (by decide),
    show k * (2 * m₁) + 2 * m₂ = 2 * (k * m₁ + m₂) by ring,
    Nat.mul_div_right (k * m₁ + m₂) (by decide)]

/-- **Constant-Excitation Property of `constantExcitationOverlapCode`**: when $d - \ell$ and $\ell$
are both even, every codeword $y \in \mathrm{constantExcitationOverlapCode}\,k\,d\,\ell$ has fixed
Hamming weight $(k(d - \ell) + \ell) / 2$. -/
theorem hammingNorm_mem_constantExcitationOverlapCode {k d ℓ : ℕ}
    (hdℓ : Even (d - ℓ)) (hℓ : Even ℓ) {y : OverlapCoord k d ℓ → ZMod 2}
    (hy : y ∈ constantExcitationOverlapCode k d ℓ) :
    hammingNorm y = (k * (d - ℓ) + ℓ) / 2 := by
  rcases mem_constantExcitationOverlapCode_iff.mp hy with ⟨u, rfl⟩
  exact hammingNorm_overlapEncodeLinearMap_add_overlapDualRailMask hdℓ hℓ u

/-- Alternating dual-rail mask on the outer-code product coordinate type
`OverlapCoord k d ℓ × Fin d`, applying the complement dual-rail mask along each inner repetition
block of length $d$. -/
def outerShorDualRailMask (k d ℓ : ℕ) : OverlapCoord k d ℓ × Fin d → ZMod 2 :=
  fun (_, j) ↦ if j.val % 2 = 1 then 1 else 0

/-- Definitional expansion of `outerShorDualRailMask`. -/
theorem outerShorDualRailMask_def (k d ℓ : ℕ) :
    outerShorDualRailMask k d ℓ =
      fun p : OverlapCoord k d ℓ × Fin d ↦ if p.2.val % 2 = 1 then 1 else 0 := by
  rfl

/-- Coordinate evaluation of `outerShorDualRailMask`. -/
@[simp]
theorem outerShorDualRailMask_apply (k d ℓ : ℕ) (p : OverlapCoord k d ℓ × Fin d) :
    outerShorDualRailMask k d ℓ p = if p.2.val % 2 = 1 then 1 else 0 := by
  rfl

/-- For the outer-overlapped Shor construction, whenever $d$ is even (even if $d - \ell$ or $\ell$
is odd), shifting any inner-block-constant word `(c, j) ↦ x c` by `outerShorDualRailMask` yields
fixed total excitation number $d(k(d - \ell) + \ell) / 2$. -/
theorem hammingNorm_outerShorConstantExcitation {k d ℓ : ℕ} (hd : Even d)
    (x : OverlapCoord k d ℓ → ZMod 2) :
    hammingNorm ((fun p : OverlapCoord k d ℓ × Fin d ↦ x p.1) + outerShorDualRailMask k d ℓ) =
      (d * (k * (d - ℓ) + ℓ)) / 2 := by
  rw [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ c : OverlapCoord k d ℓ,
      (∑ j : Fin d,
        if ((fun p : OverlapCoord k d ℓ × Fin d ↦ x p.1) + outerShorDualRailMask k d ℓ) (c, j) ≠ 0
          then (1 : ℕ) else 0) = d / 2 := fun c ↦ by
    simpa only [Pi.add_apply, outerShorDualRailMask_apply] using
      sum_fin_const_add_parity_mask hd (x c)
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, card_overlapCoord, smul_eq_mul]
  obtain ⟨m, rfl⟩ := hd
  rw [show m + m = 2 * m by ring, Nat.mul_div_right m (by decide),
    show 2 * m * (k * (2 * m - ℓ) + ℓ) = 2 * ((k * (2 * m - ℓ) + ℓ) * m) by ring,
    Nat.mul_div_right _ (by decide)]

/-- The constant-excitation dual-rail modification introduces zero cardinality overhead:
`constantExcitationOverlapCode k d ℓ` has the same number of codewords as
`overlappedRepetitionCode k d ℓ`. -/
theorem card_constantExcitationOverlapCode (k d ℓ : ℕ) :
    Nat.card (constantExcitationOverlapCode k d ℓ) =
      Nat.card (overlappedRepetitionCode k d ℓ) :=
  Nat.card_image_of_injective (add_left_injective (overlapDualRailMask k d ℓ)) _

/-- The constant-excitation dual-rail modification preserves the minimum Hamming distance of
`overlappedRepetitionCode k d ℓ` without overhead. -/
@[simp]
theorem hammingMinDist_constantExcitationOverlapCode (k d ℓ : ℕ) :
    Set.hammingMinDist (constantExcitationOverlapCode k d ℓ) =
      Set.hammingMinDist (overlappedRepetitionCode k d ℓ : Set (OverlapCoord k d ℓ → ZMod 2)) := by
  refine Set.hammingMinDist_image (fun x ↦ x + overlapDualRailMask k d ℓ) ?_
  intro x _ y _ _
  simp [hammingDist]

/-- For $0 < k$, $0 < d$, and $\ell \le d / 2$, the constant-excitation overlapped-repetition code
has exact minimum Hamming distance $d$. -/
theorem hammingMinDist_constantExcitationOverlapCode_eq {k d ℓ : ℕ}
    (hk : 0 < k) (hd : 0 < d) (hℓ : ℓ ≤ d / 2) :
    Set.hammingMinDist (constantExcitationOverlapCode k d ℓ) = d := by
  rw [hammingMinDist_constantExcitationOverlapCode,
    hammingMinDist_overlappedRepetitionCode hk hd hℓ]

/-- The collective coherent Pauli-$Z$ Hamiltonian generator $H_{\mathrm{CC}} = \sum_{j=0}^{n-1} Z_j$
acting on the $n$-qubit Hilbert space `QuantumInformation.QubitSpace n`. -/
noncomputable def collectiveCoherentZHamiltonian (n : ℕ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ∑ j : Fin n, pauliZOp j

/-- Definitional expansion of `collectiveCoherentZHamiltonian`. -/
theorem collectiveCoherentZHamiltonian_def (n : ℕ) :
    collectiveCoherentZHamiltonian n = ∑ j : Fin n, pauliZOp j := by
  rfl

/-- Coordinatewise action of `collectiveCoherentZHamiltonian n` in the computational basis. -/
@[simp]
theorem collectiveCoherentZHamiltonian_apply (n : ℕ) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (collectiveCoherentZHamiltonian n ψ).ofLp x =
      (∑ j : Fin n, (bitSpin (x j) : ℂ)) * ψ.ofLp x := by
  rw [collectiveCoherentZHamiltonian_def, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [pauliZOp_apply]
  rw [Finset.sum_mul]

private theorem sum_bitSpin_complex (n : ℕ) (x : Fin n → Bool) :
    (∑ j : Fin n, (bitSpin (x j) : ℂ)) =
      (n : ℂ) - 2 * ((Finset.univ.filter fun j : Fin n ↦ x j = true).card : ℂ) := by
  have hspin : ∀ j : Fin n, (bitSpin (x j) : ℂ) = 1 - 2 * (if x j = true then (1 : ℂ) else 0) :=
    fun j ↦ by cases x j <;> norm_num
  simp_rw [hspin]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Every computational basis state $|x\rangle \in \mathrm{QubitSpace}(n)$ is an eigenstate of the
collective coherent Hamiltonian $\sum_j Z_j$ with eigenvalue $n - 2 w(x)$, where
$w(x) = |\{j \mid x_j = \mathrm{true}\}|$ is the excitation number of $x$. -/
theorem collectiveCoherentZHamiltonian_ket (n : ℕ) (x : Fin n → Bool) :
    collectiveCoherentZHamiltonian n (ket x) =
      ((n : ℂ) - 2 * ((Finset.univ.filter fun j : Fin n ↦ x j = true).card : ℂ)) • ket x := by
  rw [collectiveCoherentZHamiltonian_def, LinearMap.sum_apply]
  simp_rw [pauliZOp_ket, ← Finset.sum_smul]
  rw [sum_bitSpin_complex]

/-- **Collective Coherent Error Immunity of Constant-Excitation Basis States**: on $2M$ physical
qubits, every computational basis state $|x\rangle \in \mathrm{QubitSpace}(2M)$ of constant
excitation number $M$ lies in the zero-eigenspace (kernel / decoherence-free subspace) of the
collective coherent Hamiltonian $\sum_{j=0}^{2M-1} Z_j$. -/
theorem collectiveCoherentZHamiltonian_ket_of_constant_excitation (M : ℕ)
    (x : Fin (2 * M) → Bool)
    (hx : (Finset.univ.filter fun j : Fin (2 * M) ↦ x j = true).card = M) :
    collectiveCoherentZHamiltonian (2 * M) (ket x) = 0 := by
  rw [collectiveCoherentZHamiltonian_ket, hx]
  have hzero : ((2 * M : ℕ) : ℂ) - 2 * (M : ℂ) = 0 := by push_cast; ring
  rw [hzero, zero_smul]

/-- For any state $\psi$ in the CSS codespace `C.cssCodespace`, every computational basis string
$x : \mathrm{Fin}\,n \to \mathrm{Bool}$ with nonzero amplitude $\psi(x) \ne 0$ corresponds to a
binary codeword in `C.xNormalizerCode`. -/
theorem mem_xNormalizerCode_of_mem_cssCodespace_of_ne_zero {n : ℕ} {C_X C_Z : Type*}
    {C : QuantumCoding.CSSCode (Fin n) C_X C_Z} {ψ : QubitSpace n}
    (hψ : ψ ∈ C.cssCodespace) {x : Fin n → Bool} (hx : ψ.ofLp x ≠ 0) :
    (fun i : Fin n ↦ if x i then (1 : ZMod 2) else 0) ∈ C.xNormalizerCode := by
  classical
  let c : Fin n → ZMod 2 := fun i ↦ if x i then 1 else 0
  rw [C.mem_xNormalizerCode_iff]
  ext k
  simp only [Matrix.mulVec, Pi.zero_apply]
  change C.hZ.row k ⬝ᵥ c = 0
  have hzk : pauliZProd (C.hZ.row k) ψ = ψ := ((C.mem_cssCodespace_iff ψ).mp hψ).2 k
  have hval : (pauliZProd (C.hZ.row k) ψ).ofLp x = ψ.ofLp x := congrArg (fun v ↦ v.ofLp x) hzk
  rw [pauliZProd_apply] at hval
  have hprodC :
      ((∏ i : Fin n, if C.hZ.row k i ≠ 0 then bitSpin (x i) else (1 : ℝ) : ℝ) : ℂ) = 1 :=
    mul_right_cancel₀ hx (by simpa only [one_mul] using hval)
  have hprodR :
      (∏ i : Fin n, if C.hZ.row k i ≠ 0 then bitSpin (x i) else (1 : ℝ)) = 1 :=
    Complex.ofReal_injective hprodC
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ C.hZ.row k i ≠ 0 ∧ c i ≠ 0) =
      CSSCode.support (C.hZ.row k) ∩ CSSCode.support c := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      CSSCode.mem_support_iff]
  have hcongr : (∏ i : Fin n, if C.hZ.row k i ≠ 0 then bitSpin (x i) else (1 : ℝ)) =
      ∏ i : Fin n, if C.hZ.row k i ≠ 0 ∧ c i ≠ 0 then (-1 : ℝ) else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hw : C.hZ k i = 0 <;> cases hxi : x i <;> simp [c, hw, hxi]
  rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hfilt] at hprodR
  rw [CSSCode.dotProduct_eq_zero_iff_even_card_inter]
  by_contra hodd
  have hneg : (-1 : ℝ) ^ (CSSCode.support (C.hZ.row k) ∩ CSSCode.support c).card = -1 :=
    (Nat.not_even_iff_odd.mp hodd).neg_one_pow
  rw [hneg] at hprodR
  norm_num at hprodR

/-- **Quantum Codespace Collective Coherent Error Immunity**: for any CSS code `C` on $2M$ physical
qubits and any bit-flip mask `mask : Fin (2 * M) → ZMod 2` such that every $X$-normalizer word
$c \in C.\mathrm{xNormalizerCode}$ satisfies $\mathrm{hammingNorm}(c + \mathrm{mask}) = M$,
applying the transversal Pauli-$X$ mask `pauliXProd mask` maps the entire quantum codespace
`C.cssCodespace` into the zero-eigenspace (decoherence-free subspace) of the collective coherent
Hamiltonian $\sum_{j=0}^{2M-1} Z_j$. -/
theorem collectiveCoherentZHamiltonian_pauliXProd_eq_zero_of_mem_cssCodespace
    {M : ℕ} {C_X C_Z : Type*} {C : QuantumCoding.CSSCode (Fin (2 * M)) C_X C_Z}
    {mask : Fin (2 * M) → ZMod 2}
    (hmask : ∀ c ∈ C.xNormalizerCode, hammingNorm (c + mask) = M)
    {ψ : QubitSpace (2 * M)} (hψ : ψ ∈ C.cssCodespace) :
    collectiveCoherentZHamiltonian (2 * M) (pauliXProd mask ψ) = 0 := by
  ext y
  rw [collectiveCoherentZHamiltonian_apply, PiLp.zero_apply]
  by_cases hφ : (pauliXProd mask ψ).ofLp y = 0
  · rw [hφ, mul_zero]
  · let x : Fin (2 * M) → Bool := fun i ↦ if mask i ≠ 0 then !y i else y i
    have hx : ψ.ofLp x ≠ 0 := by
      simpa only [pauliXProd_apply] using hφ
    let c : Fin (2 * M) → ZMod 2 := fun i ↦ if x i then 1 else 0
    have hc : c ∈ C.xNormalizerCode :=
      mem_xNormalizerCode_of_mem_cssCodespace_of_ne_zero hψ hx
    have hcm : (fun i : Fin (2 * M) ↦ if y i then (1 : ZMod 2) else 0) = c + mask := by
      ext i
      simp only [c, x, Pi.add_apply]
      have hbit : ∀ (b : Bool) (m : ZMod 2),
          (if b then (1 : ZMod 2) else 0) =
            (if (if m ≠ 0 then !b else b) then (1 : ZMod 2) else 0) + m := by
        decide
      exact hbit (y i) (mask i)
    have hwt : (Finset.univ.filter fun j : Fin (2 * M) ↦ y j = true).card = M := by
      have hfilt : (Finset.univ.filter fun j : Fin (2 * M) ↦ y j = true) =
          Finset.univ.filter fun j : Fin (2 * M) ↦ (c + mask) j ≠ 0 := by
        ext j
        have hj := congrFun hcm j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hj]
        cases y j <;> simp
      rw [hfilt]
      exact hmask c hc
    rw [sum_bitSpin_complex, hwt]
    have hzero : ((2 * M : ℕ) : ℂ) - 2 * (M : ℂ) = 0 := by push_cast; ring
    rw [hzero, zero_mul]

end ConstantExcitation

/-! ## Section IV.C: Bosonic Overlapped-Repetition Codes -/

section BosonicCodes

/-- Single-mode bosonic Fock excitation number of a length-$d$ repetition block word
$x : \mathrm{Fin}\,d \to \mathbb{F}_2$, counting the total number of indistinguishable excitations
in the oscillator mode. -/
def singleModeBosonExcitation (d : ℕ) (x : Fin d → ZMod 2) : ℕ := hammingNorm x

/-- Definitional expansion of `singleModeBosonExcitation`. -/
theorem singleModeBosonExcitation_def (d : ℕ) (x : Fin d → ZMod 2) :
    singleModeBosonExcitation d x = hammingNorm x := by
  rfl

/-- The all-zero repetition codeword maps to the vacuum Fock occupation number $0$. -/
theorem singleModeBosonExcitation_const_zero (d : ℕ) :
    singleModeBosonExcitation d (Function.const (Fin d) 0) = 0 := by
  simp [singleModeBosonExcitation_def, hammingNorm]

/-- The all-one repetition codeword maps to the $d$-photon Fock occupation number $d$. -/
theorem singleModeBosonExcitation_const_one (d : ℕ) :
    singleModeBosonExcitation d (Function.const (Fin d) 1) = d := by
  simp [singleModeBosonExcitation_def, hammingNorm]

/-- Multi-mode Fock occupation map for the $(k + 1)$-block overlapped-repetition code:
merging all indistinguishable qubit excitations within each of the $k$ unshared blocks of size
$d - \ell$ and within the $1$ shared block of size $\ell$ yields a $(k + 1)$-mode bosonic Fock
occupation vector indexed by `Fin k ⊕ Unit`. -/
def bosonizeOverlapWord {k d ℓ : ℕ} (x : OverlapCoord k d ℓ → ZMod 2) : Fin k ⊕ Unit → ℕ
  | .inl i => ∑ j : Fin (d - ℓ), (x (.inl (i, j))).val
  | .inr () => ∑ s : Fin ℓ, (x (.inr s)).val

/-- Evaluation of `bosonizeOverlapWord` on the $i$-th unshared bosonic mode `.inl i`. -/
@[simp]
theorem bosonizeOverlapWord_apply_inl {k d ℓ : ℕ} (x : OverlapCoord k d ℓ → ZMod 2) (i : Fin k) :
    bosonizeOverlapWord x (.inl i) = ∑ j : Fin (d - ℓ), (x (.inl (i, j))).val := by
  rfl

/-- Evaluation of `bosonizeOverlapWord` on the shared bosonic mode `.inr ()`. -/
@[simp]
theorem bosonizeOverlapWord_apply_inr {k d ℓ : ℕ} (x : OverlapCoord k d ℓ → ZMod 2) :
    bosonizeOverlapWord x (.inr ()) = ∑ s : Fin ℓ, (x (.inr s)).val := by
  rfl

private theorem zmod2_val_eq_ite (a : ZMod 2) :
    a.val = if a ≠ 0 then 1 else 0 := by
  fin_cases a <;> rfl

private theorem zmod2_val_zero_or_one (a : ZMod 2) :
    a.val = 0 ∨ a.val = 1 := by
  revert a
  decide

private theorem sum_unit_nat (f : Unit → ℕ) : (∑ u : Unit, f u) = f () :=
  Fintype.sum_unique f

/-- Total photon/excitation number across all $k + 1$ bosonic oscillator modes equals the qubit
Hamming weight of $x$. -/
theorem sum_bosonizeOverlapWord {k d ℓ : ℕ} (x : OverlapCoord k d ℓ → ZMod 2) :
    (∑ m : Fin k ⊕ Unit, bosonizeOverlapWord x m) = hammingNorm x := by
  rw [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, sum_unit_nat,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [bosonizeOverlapWord_apply_inl, bosonizeOverlapWord_apply_inr, zmod2_val_eq_ite]

/-- On an encoded codeword `overlapEncodeLinearMap k d ℓ u`, the $i$-th unshared oscillator mode has
Fock occupation number $(u_i).\mathrm{val} \cdot (d - \ell)$. -/
theorem bosonizeOverlapWord_overlapEncodeLinearMap_inl (k d ℓ : ℕ) (u : Fin k → ZMod 2)
    (i : Fin k) :
    bosonizeOverlapWord (overlapEncodeLinearMap k d ℓ u) (.inl i) = (u i).val * (d - ℓ) := by
  simp [mul_comm]

/-- On an encoded codeword `overlapEncodeLinearMap k d ℓ u`, the $i$-th unshared oscillator mode
occupation belongs to $\{0, d - \ell\}$. -/
theorem bosonizeOverlapWord_overlapEncodeLinearMap_inl_eq_zero_or (k d ℓ : ℕ)
    (u : Fin k → ZMod 2) (i : Fin k) :
    bosonizeOverlapWord (overlapEncodeLinearMap k d ℓ u) (.inl i) = 0 ∨
      bosonizeOverlapWord (overlapEncodeLinearMap k d ℓ u) (.inl i) = d - ℓ := by
  rw [bosonizeOverlapWord_overlapEncodeLinearMap_inl]
  rcases zmod2_val_zero_or_one (u i) with h | h <;> simp [h]

/-- On an encoded codeword `overlapEncodeLinearMap k d ℓ u`, the shared oscillator mode has Fock
occupation number $(\sum_i u_i).\mathrm{val} \cdot \ell$. -/
theorem bosonizeOverlapWord_overlapEncodeLinearMap_inr (k d ℓ : ℕ) (u : Fin k → ZMod 2) :
    bosonizeOverlapWord (overlapEncodeLinearMap k d ℓ u) (.inr ()) =
      (∑ i : Fin k, u i).val * ℓ := by
  simp [mul_comm]

/-- On an encoded codeword `overlapEncodeLinearMap k d ℓ u`, the shared oscillator mode occupation
belongs to $\{0, \ell\}$. -/
theorem bosonizeOverlapWord_overlapEncodeLinearMap_inr_eq_zero_or (k d ℓ : ℕ)
    (u : Fin k → ZMod 2) :
    bosonizeOverlapWord (overlapEncodeLinearMap k d ℓ u) (.inr ()) = 0 ∨
      bosonizeOverlapWord (overlapEncodeLinearMap k d ℓ u) (.inr ()) = ℓ := by
  rw [bosonizeOverlapWord_overlapEncodeLinearMap_inr]
  rcases zmod2_val_zero_or_one (∑ i : Fin k, u i) with h | h <;> simp [h]

/-- When $\ell < d$, the $(k + 1)$-mode bosonic occupation map `bosonizeOverlapWord` is injective on
`overlappedRepetitionCode k d ℓ`, so the bosonic code encodes $2^k$ distinct $(k + 1)$-mode Fock
basis states. -/
theorem bosonizeOverlapWord_injOn_overlappedRepetitionCode {k d ℓ : ℕ} (h : ℓ < d) :
    Set.InjOn (bosonizeOverlapWord (k := k) (d := d) (ℓ := ℓ))
      (overlappedRepetitionCode k d ℓ : Set (OverlapCoord k d ℓ → ZMod 2)) := by
  intro x hx y hy hEq
  rcases mem_overlappedRepetitionCode_iff.mp hx with ⟨u, rfl⟩
  rcases mem_overlappedRepetitionCode_iff.mp hy with ⟨v, rfl⟩
  congr 1
  ext i
  have hi := congrFun hEq (.inl i)
  simp only [bosonizeOverlapWord_overlapEncodeLinearMap_inl] at hi
  have hpos : 0 < d - ℓ := Nat.sub_pos_of_lt h
  exact ZMod.val_injective 2 (Nat.eq_of_mul_eq_mul_right hpos hi)

private theorem natAbs_zmod2_val_mul_sub (a b : ZMod 2) (m : ℕ) :
    Int.natAbs (((a.val * m : ℕ) : ℤ) - ((b.val * m : ℕ) : ℤ)) =
      (if a ≠ b then 1 else 0) * m := by
  have h : ∀ x y : ZMod 2,
      ((x.val : ℤ) - (y.val : ℤ)).natAbs = if x ≠ y then 1 else 0 := by decide
  have hmul : (((a.val * m : ℕ) : ℤ) - ((b.val * m : ℕ) : ℤ)) =
      ((a.val : ℤ) - (b.val : ℤ)) * (m : ℤ) := by push_cast; ring
  rw [hmul, Int.natAbs_mul, h a b, Int.natAbs_natCast]

/-- For any two codewords $x, y \in \mathrm{overlappedRepetitionCode}\,k\,d\,\ell$, their $\ell_1$
Fock-mode excitation distance $\sum_{m} |n_m(x) - n_m(y)|$ across the $k + 1$ oscillator modes
equals their qubit Hamming distance $d_{\mathrm{H}}(x, y)$. -/
theorem l1Dist_bosonizeOverlapWord_eq_hammingDist {k d ℓ : ℕ}
    {x y : OverlapCoord k d ℓ → ZMod 2}
    (hx : x ∈ overlappedRepetitionCode k d ℓ) (hy : y ∈ overlappedRepetitionCode k d ℓ) :
    (∑ m : Fin k ⊕ Unit,
      Int.natAbs ((bosonizeOverlapWord x m : ℤ) - (bosonizeOverlapWord y m : ℤ))) =
      hammingDist x y := by
  rcases mem_overlappedRepetitionCode_iff.mp hx with ⟨u, rfl⟩
  rcases mem_overlappedRepetitionCode_iff.mp hy with ⟨v, rfl⟩
  rw [hammingDist, Finset.card_filter, Fintype.sum_sum_type, sum_unit_nat,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bosonizeOverlapWord_overlapEncodeLinearMap_inl,
      bosonizeOverlapWord_overlapEncodeLinearMap_inl, natAbs_zmod2_val_mul_sub]
    simp only [overlapEncodeLinearMap_apply_inl]
    by_cases h : u i ≠ v i <;> simp [h]
  · rw [bosonizeOverlapWord_overlapEncodeLinearMap_inr,
      bosonizeOverlapWord_overlapEncodeLinearMap_inr, natAbs_zmod2_val_mul_sub]
    simp only [overlapEncodeLinearMap_apply_inr]
    by_cases h : (∑ i : Fin k, u i) ≠ (∑ i : Fin k, v i) <;> simp [h]

/-- For $0 < k$, $0 < d$, and $\ell \le d / 2$, any two distinct codewords
$x, y \in \mathrm{overlappedRepetitionCode}\,k\,d\,\ell$ ($x \ne y$) have $\ell_1$ Fock-mode
excitation distance at least $d$. -/
theorem le_l1Dist_bosonizeOverlapWord {k d ℓ : ℕ} (hk : 0 < k) (hd : 0 < d) (hℓ : ℓ ≤ d / 2)
    {x y : OverlapCoord k d ℓ → ZMod 2}
    (hx : x ∈ overlappedRepetitionCode k d ℓ) (hy : y ∈ overlappedRepetitionCode k d ℓ)
    (hxy : x ≠ y) :
    d ≤ ∑ m : Fin k ⊕ Unit,
      Int.natAbs ((bosonizeOverlapWord x m : ℤ) - (bosonizeOverlapWord y m : ℤ)) := by
  rw [l1Dist_bosonizeOverlapWord_eq_hammingDist hx hy]
  have hle := Set.hammingMinDist_le (C := (overlappedRepetitionCode k d ℓ : Set _)) hx hy hxy
  rwa [hammingMinDist_overlappedRepetitionCode hk hd hℓ] at hle

end BosonicCodes

end Papers.arxiv_2510_21030
