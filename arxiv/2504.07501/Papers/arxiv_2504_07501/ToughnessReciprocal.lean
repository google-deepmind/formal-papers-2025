module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Xiangge Liu, Yong Lu, Caili Jia, Qiannan
  Zhou, Yue Cui, "Distance signless Laplacian spectral radius and tough graphs involving
  minimun degree", arXiv:2504.07501, https://arxiv.org/abs/2504.07501v2. Public domain dedication
  under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
  warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
  formalized in Lean 4; no endorsement by the original authors is implied. See
  README.md.
-/

public import Papers.arxiv_2504_07501.CliqueJoinShift
public import Papers.arxiv_2504_07501.SpectralLemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal-Integer Toughness Spectral Radius Criterion for `arXiv:2504.07501`

Establishes the sufficient condition in terms of the distance signless Laplacian spectral radius
for a connected finite simple graph to be `t`-tough when `1 / t` is a positive integer, proved
under standard Lean axioms:
1. Characteristic-polynomial root comparison between `extremalJoinClique 1 (n - k - 1) k 1` and
   `extremalJoinClique s (n - s - k * s) (k * s) 1` for `s ≥ 2`, `k ≥ 1`, `s + k * s + 1 ≤ n`,
   and `2 * k ^ 2 + 3 * k + 3 / k + 4 ≤ n`.
2. The main reciprocal-integer toughness criterion (`isTough_or_iso_of_reciprocal_nat`), its
   mutual-exclusivity equivalence (`isTough_iff_not_iso_of_reciprocal_nat`), and its specialized
   `1 / k` corollary (`isTough_one_div_or_iso`).
3. Strict spectral decrease when promoting a clique vertex into the join apex of
   `extremalJoinClique`, together with non-complete intended-domain witnesses realizing both the
   `t`-tough branch (for `t = 1` and fractional `t = 1 / 2`) and the exceptional isomorphism
   branch.

## Main declarations
- `Papers.arxiv_2504_07501.distSignlessLapSpectralRadius_extremalJoinClique_one_lt_of_two_le`:
  strict distance signless Laplacian spectral radius inequality between the `s = 1` and `s ≥ 2`
  extremal clique-join candidates when `1 / t = k ≥ 1`.
- `Papers.arxiv_2504_07501.not_isTough_extremalJoinClique_reciprocal`: non-`t`-toughness of the
  exceptional graph `extremalJoinClique 1 (n - k - 1) k 1` when `1 / t = k`.
- `Papers.arxiv_2504_07501.isTough_or_iso_of_reciprocal_nat`,
  `isTough_iff_not_iso_of_reciprocal_nat`, `isTough_one_div_or_iso`: spectral radius sufficient
  condition and rigidity characterization for `t`-toughness when `1 / t` is a positive integer.
- `Papers.arxiv_2504_07501.distSignlessLapSpectralRadius_extremalJoinClique_succ_lt`,
  `extremalJoinClique_ne_top`, `isTough_extremalJoinClique_two_witness`,
  `not_isTough_extremalJoinClique_one_witness`, `isTough_extremalJoinClique_half_witness`:
  vertex-promotion spectral monotonicity and concrete non-complete witnesses for both disjuncts.

## Source correspondence
- `arXiv:2504.07501v2` (`lu.tex`, Theorem 1.2 lines 134–137 and
  Section 3 proof lines 875–972).

## Formalization Notes
- None on the statement of Theorem 1.2. In the intermediate display for `h(2n - 2)` in Case 2 of
  Section 3 (`lu.tex` line 952), the trailing term `+ 2n^2` is a typographical slip for
  `+ (4 / t) n^2` (`= 4 k n^2`), which equals `2 n^2` only at `1 / t = 1 / 2` and is strictly
  larger (`≥ 4 n^2`) for every positive integer `1 / t ≥ 1`, strengthening positivity of `h`.
-/

public section

namespace Papers.arxiv_2504_07501

open SimpleGraph

/-! ### 1. Characteristic-Polynomial Comparison for `s ≥ 2` -/

section SpectralComparison

/-- Quadratic factor `h(x)` in the quotient characteristic-polynomial difference
`P(B_t, x) - P(\widetilde{B}, x) = (s - 1) * h(x)` for `1 / t = k`. -/
private def reciprocalDiffPoly (k s n x : ℝ) : ℝ :=
  (2 * k - 1) * x ^ 2 -
    (4 * k ^ 2 * (s + 1) + 2 * k * (n + 2 * s - 2) - 3 * n + 4) * x +
    2 * k ^ 2 * (s ^ 2 + (2 * n - 3) * (s + 1)) +
    2 * k * ((2 * n - 5) * s - 1) - 2 * n ^ 2 + 6 * n - 4

private lemma eval_charpoly_extremalQuotientMatrix_one_sub {k s n : ℕ}
    (hkn : k + 1 ≤ n) (hsn : s + k * s ≤ n) (x : ℝ) :
    ((extremalQuotientMatrix 1 (n - k - 1) k 1).charpoly).eval x -
        ((extremalQuotientMatrix s (n - s - k * s) (k * s) 1).charpoly).eval x =
      ((s : ℝ) - 1) * reciprocalDiffPoly (k : ℝ) (s : ℝ) (n : ℝ) x := by
  rw [eval_charpoly_extremalQuotientMatrix, eval_charpoly_extremalQuotientMatrix]
  have ha1 : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  have has : ((n - s - k * s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) - (k : ℝ) * (s : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hsn, Nat.cast_add, Nat.cast_mul]
    ring
  dsimp only [reciprocalDiffPoly]
  rw [ha1, has, Nat.cast_mul, Nat.cast_one]
  ring

private lemma reciprocalDiffPoly_shift (k s n u : ℝ) :
    reciprocalDiffPoly k s n (2 * n - 2 + u) =
      reciprocalDiffPoly k s n (2 * n - 2) +
        (6 * k * n - n - 4 * k ^ 2 * s - 4 * k * s - 4 * k ^ 2 - 4 * k) * u +
        (2 * k - 1) * u ^ 2 := by
  dsimp only [reciprocalDiffPoly]
  ring

private lemma reciprocalDiffPoly_linear_coeff_pos {k s n : ℝ}
    (hk : 1 ≤ k) (hs : 2 ≤ s) (hsn : (k + 1) * s ≤ n - 1) :
    0 < 6 * k * n - n - 4 * k ^ 2 * s - 4 * k * s - 4 * k ^ 2 - 4 * k := by
  have hn_low : 2 * k + 3 ≤ n := by nlinarith
  have hdecomp :
      6 * k * n - n - 4 * k ^ 2 * s - 4 * k * s - 4 * k ^ 2 - 4 * k =
        4 * k * (n - 1 - (k + 1) * s) + (2 * k - 1) * (n - (2 * k + 3)) + (4 * k - 3) := by
    ring
  rw [hdecomp]
  have h1 : 0 ≤ 4 * k * (n - 1 - (k + 1) * s) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (2 * k - 1) * (n - (2 * k + 3)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma reciprocalDiffPoly_mono_on {k s n x : ℝ}
    (hk : 1 ≤ k) (hs : 2 ≤ s) (hsn : (k + 1) * s ≤ n - 1) (hx : 2 * n - 2 ≤ x) :
    reciprocalDiffPoly k s n (2 * n - 2) ≤ reciprocalDiffPoly k s n x := by
  let u : ℝ := x - (2 * n - 2)
  have hu : 0 ≤ u := sub_nonneg.mpr hx
  have hlin : 0 < 6 * k * n - n - 4 * k ^ 2 * s - 4 * k * s - 4 * k ^ 2 - 4 * k :=
    reciprocalDiffPoly_linear_coeff_pos hk hs hsn
  rw [show x = 2 * n - 2 + u by dsimp [u]; ring, reciprocalDiffPoly_shift]
  have hterm1 : 0 ≤ (6 * k * n - n - 4 * k ^ 2 * s - 4 * k * s - 4 * k ^ 2 - 4 * k) * u :=
    mul_nonneg hlin.le hu
  have hterm2 : 0 ≤ (2 * k - 1) * u ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg u)
  linarith

private lemma reciprocalDiffPoly_at_two_mul_sub_two_pos {k s n : ℝ}
    (hk : 1 ≤ k) (hsn : (k + 1) * s ≤ n - 1)
    (hn : 2 * k ^ 2 + 3 * k + 3 / k + 4 ≤ n) :
    0 < reciprocalDiffPoly k s n (2 * n - 2) := by
  have hk0 : 0 < k := by linarith
  let D : ℝ := n - 1 - (k + 1) * s
  have hD : 0 ≤ D := by dsimp [D]; linarith
  let M : ℝ := k * n - (2 * k ^ 3 + 3 * k ^ 2 + 4 * k + 3)
  have hM : 0 ≤ M := by
    have hmul : k * (2 * k ^ 2 + 3 * k + 3 / k + 4) ≤ k * n :=
      mul_le_mul_of_nonneg_left hn hk0.le
    have hsimp : k * (2 * k ^ 2 + 3 * k + 3 / k + 4) =
        2 * k ^ 3 + 3 * k ^ 2 + 4 * k + 3 := by
      have hk_ne : k ≠ 0 := hk0.ne'
      field_simp [hk_ne]; ring
    dsimp [M]; linarith
  have hscale : (k + 1) ^ 2 * reciprocalDiffPoly k s n (2 * n - 2) =
      2 * D ^ 2 * k ^ 2 + 4 * D * M * (k ^ 2 + k + 1) +
        D * (8 * k ^ 5 + 20 * k ^ 4 + 34 * k ^ 3 + 44 * k ^ 2 + 30 * k + 12) +
        2 * M ^ 2 + M * (4 * k ^ 3 + 6 * k ^ 2 + 8 * k + 10) +
        (2 * k ^ 4 + 8 * k ^ 3 + 12 * k ^ 2 + 16 * k + 12) := by
    dsimp only [reciprocalDiffPoly, D, M]; ring
  have hprod : 0 < (k + 1) ^ 2 * reciprocalDiffPoly k s n (2 * n - 2) := by
    rw [hscale]; positivity
  exact pos_of_mul_pos_right hprod (sq_nonneg (k + 1))

private lemma reciprocalDiffPoly_pos_of_ge {k s n x : ℝ}
    (hk : 1 ≤ k) (hs : 2 ≤ s) (hsn : (k + 1) * s ≤ n - 1)
    (hn : 2 * k ^ 2 + 3 * k + 3 / k + 4 ≤ n) (hx : 2 * n - 2 ≤ x) :
    0 < reciprocalDiffPoly k s n x :=
  lt_of_lt_of_le (reciprocalDiffPoly_at_two_mul_sub_two_pos hk hsn hn)
    (reciprocalDiffPoly_mono_on hk hs hsn hx)

/-- When `1 ≤ k`, `2 ≤ s`, `s + k * s + 1 ≤ n`, and `2 * k ^ 2 + 3 * k + 3 / k + 4 ≤ n`, the
extremal clique join `extremalJoinClique 1 (n - k - 1) k 1` has strictly smaller distance signless
Laplacian spectral radius than `extremalJoinClique s (n - s - k * s) (k * s) 1`. -/
theorem distSignlessLapSpectralRadius_extremalJoinClique_one_lt_of_two_le
    {k s n : ℕ} (hk : 1 ≤ k) (hs : 2 ≤ s) (hsn : s + k * s + 1 ≤ n)
    (hn : 2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 3 / (k : ℝ) + 4 ≤ (n : ℝ)) :
    (extremalJoinClique 1 (n - k - 1) k 1).distSignlessLapSpectralRadius <
      (extremalJoinClique s (n - s - k * s) (k * s) 1).distSignlessLapSpectralRadius := by
  have hkn2 : k + 2 ≤ n := by
    have hks : k + 2 ≤ s + k * s + 1 := by nlinarith
    omega
  let rStar : ℝ := (extremalJoinClique 1 (n - k - 1) k 1).distSignlessLapSpectralRadius
  have hcard_star : Fintype.card (Fin 1 ⊕ (Fin (n - k - 1) ⊕ Σ _ : Fin k, Fin 1)) = n := by
    rw [card_extremalJoinClique_verts]; omega
  have hrStar_ge : 2 * (n : ℝ) - 2 ≤ rStar := by
    have hle := (two_mul_card_sub_two_le_distSignlessLapSpectralRadius
      (connected_extremalJoinClique (le_refl 1) (n - k - 1) k 1) (by rw [hcard_star]; omega)).2
    rwa [hcard_star] at hle
  have heval_star : ((extremalQuotientMatrix 1 (n - k - 1) k 1).charpoly).eval rStar = 0 :=
    eval_charpoly_extremalQuotientMatrix_spectralRadius (le_refl 1) (by omega) hk (le_refl 1)
  have hdiff : ((extremalQuotientMatrix 1 (n - k - 1) k 1).charpoly).eval rStar -
      ((extremalQuotientMatrix s (n - s - k * s) (k * s) 1).charpoly).eval rStar =
      ((s : ℝ) - 1) * reciprocalDiffPoly (k : ℝ) (s : ℝ) (n : ℝ) rStar :=
    eval_charpoly_extremalQuotientMatrix_one_sub (by omega) (by omega) rStar
  have hsn_real : ((k : ℝ) + 1) * (s : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : ((s + k * s + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
    push_cast at hcast; linarith
  have hpoly_pos : 0 < reciprocalDiffPoly (k : ℝ) (s : ℝ) (n : ℝ) rStar :=
    reciprocalDiffPoly_pos_of_ge (by exact_mod_cast hk) (by exact_mod_cast hs)
      hsn_real hn hrStar_ge
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have heval_tilde_neg :
      ((extremalQuotientMatrix s (n - s - k * s) (k * s) 1).charpoly).eval rStar < 0 := by
    have hprod_pos := mul_pos hs1_pos hpoly_pos
    linarith [heval_star, hdiff]
  have : Nonempty (Fin s ⊕ (Fin (n - s - k * s) ⊕ Σ _ : Fin (k * s), Fin 1)) :=
    ⟨.inl ⟨0, by omega⟩⟩
  exact lt_distSignlessLapSpectralRadius_of_charpoly_eval_lt_zero
    (surjective_extremalBlockMap (by omega) (by omega) (by nlinarith) (le_refl 1))
    (isEquitablePartition_extremalJoinClique (by omega)) heval_tilde_neg

end SpectralComparison

/-! ### 2. Reciprocal-Integer Toughness Criterion and Characterization -/

section ToughnessCriterion

/-- For `1 ≤ k`, `1 / t = k`, and `k + 2 ≤ n`, the extremal clique join
`extremalJoinClique 1 (n - k - 1) k 1` is not `t`-tough. -/
theorem not_isTough_extremalJoinClique_reciprocal {k n : ℕ} {t : ℝ}
    (hk : 1 ≤ k) (ht : 1 / t = (k : ℝ)) (hkn : k + 2 ≤ n) :
    ¬ IsTough (extremalJoinClique 1 (n - k - 1) k 1) t := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_pos : 0 < t := by
    by_contra hle
    have hdiv : 1 / t ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hle)
    linarith
  have htk : t * (k : ℝ) = 1 := by rw [← ht]; exact mul_one_div_cancel ht_pos.ne'
  refine not_isTough_extremalJoinClique (by omega) hk (le_refl 1) ?_
  rw [Nat.cast_one, Nat.cast_add, Nat.cast_one]; linarith

/-- Sufficient distance signless Laplacian spectral radius condition for `t`-toughness when
`1 / t` is a positive integer `k`: every connected graph `G` on
`n ≥ 2 / t ^ 2 + 3 / t + 3 * t + 4` vertices satisfying `η₁(G) ≤ η₁(K₁ ∨ (K_{n - k - 1} + k K₁))`
is either `t`-tough or isomorphic to `K₁ ∨ (K_{n - k - 1} + k K₁)`. -/
theorem isTough_or_iso_of_reciprocal_nat {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {t : ℝ} {k : ℕ} (hk : 1 ≤ k) (ht : 1 / t = (k : ℝ))
    (hn : 2 / t ^ 2 + 3 / t + 3 * t + 4 ≤ (Fintype.card V : ℝ))
    (hη : G.distSignlessLapSpectralRadius ≤
      (extremalJoinClique 1 (Fintype.card V - k - 1) k 1).distSignlessLapSpectralRadius) :
    IsTough G t ∨
      Nonempty (G ≃g extremalJoinClique 1 (Fintype.card V - k - 1) k 1) := by
  classical
  by_cases hT : IsTough G t
  · exact Or.inl hT
  · right
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have ht_eq : t = 1 / (k : ℝ) := by rw [← ht, one_div_one_div]
    have hn_k : 2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 3 / (k : ℝ) + 4 ≤ (Fintype.card V : ℝ) := by
      have hrewrite : 2 / t ^ 2 + 3 / t + 3 * t + 4 =
          2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 3 / (k : ℝ) + 4 := by
        rw [show 2 / t ^ 2 = 2 * (1 / t) ^ 2 by ring, show 3 / t = 3 * (1 / t) by ring, ht, ht_eq]
        ring
      linarith
    obtain ⟨S, hcomp2, hcut⟩ := (not_isTough_iff_of_connected hG).mp hT
    let s : ℕ := S.card
    let c : ℕ := G.componentsCard (S : Set V)
    let n : ℕ := Fintype.card V
    have hs1 : 1 ≤ s := Finset.one_le_card.mpr (nonempty_of_two_le_componentsCard hG hcomp2)
    have hksc : k * s + 1 ≤ c := by
      have hcut_mul : (k : ℝ) * (s : ℝ) < (c : ℝ) := by
        rw [ht_eq] at hcut
        have hmul := mul_lt_mul_of_pos_left hcut hk_pos
        have hcancel : (k : ℝ) * (1 / (k : ℝ) * (c : ℝ)) = (c : ℝ) := by field_simp [hk_pos.ne']
        rwa [hcancel] at hmul
      have hlt_nat : k * s < c := by exact_mod_cast hcut_mul
      omega
    let r : ℕ := k * s + 1
    have hr_pos : 1 ≤ r := by omega
    have : NeZero r := ⟨by omega⟩
    obtain ⟨P, hP, hanti, hpos⟩ := exists_antitone_isSeparatedComplementPartition hksc
    have hsum : s + ∑ i : Fin r, (P i).card = n := hP.card_add_sum_eq
    have hsn : s + k * s + 1 ≤ n := by
      have hr_le_sum : r ≤ ∑ i : Fin r, (P i).card := by
        calc
          r = ∑ _ : Fin r, 1 := by simp
          _ ≤ ∑ i : Fin r, (P i).card := Finset.sum_le_sum fun i _ ↦ hpos i
      dsimp only [r] at hr_le_sum
      linarith [hsum, hr_le_sum]
    have hη_part :
        (joinCliqueUnion s (fun i ↦ (P i).card)).distSignlessLapSpectralRadius ≤
          G.distSignlessLapSpectralRadius :=
      distSignlessLapSpectralRadius_joinCliqueUnion_le_of_isSeparatedComplementPartition hP hG
    have hη_shift :
        (extremalJoinClique s (n - s - (r - 1)) (r - 1) 1).distSignlessLapSpectralRadius ≤
          (joinCliqueUnion s (fun i ↦ (P i).card)).distSignlessLapSpectralRadius :=
      distSignlessLapSpectralRadius_extremalJoinClique_one_le_joinCliqueUnion
        hr_pos hs1 hanti hpos hsum
    have hr_sub : r - 1 = k * s := rfl
    rcases eq_or_lt_of_le hs1 with hs_eq | hs_gt
    · have hs_one : s = 1 := hs_eq.symm
      have hb_eq : r - 1 = k := by rw [hr_sub, hs_one, mul_one]
      have ha_eq : n - 1 - k = n - k - 1 := by omega
      have hη_ext_eq :
          (extremalJoinClique s (n - s - (r - 1)) (r - 1) 1).distSignlessLapSpectralRadius =
            (extremalJoinClique 1 (n - k - 1) k 1).distSignlessLapSpectralRadius := by
        rw [hs_one, hb_eq, ha_eq]
      have heq_part :
          (joinCliqueUnion s (fun i ↦ (P i).card)).distSignlessLapSpectralRadius =
            G.distSignlessLapSpectralRadius :=
        le_antisymm hη_part (by linarith [hη_shift, hη_ext_eq, hη])
      have heq_shift :
          (joinCliqueUnion s (fun i ↦ (P i).card)).distSignlessLapSpectralRadius =
            (extremalJoinClique s (n - s - (r - 1)) (r - 1) 1).distSignlessLapSpectralRadius :=
        le_antisymm (by linarith [hη_part, hη_ext_eq, hη]) hη_shift
      obtain ⟨e₁⟩ :=
        (distSignlessLapSpectralRadius_eq_joinCliqueUnion_iff_of_isSeparatedComplementPartition
          hP hG).mp heq_part
      obtain ⟨e₂⟩ :=
        (distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_one_iff
          hr_pos hs1 hanti hpos hsum).mp heq_shift
      have hiso : Nonempty (G ≃g extremalJoinClique s (n - s - (r - 1)) (r - 1) 1) :=
        ⟨e₁.trans e₂⟩
      rw [hs_one, hb_eq, ha_eq] at hiso
      exact hiso
    · have hlt_case2 :=
        distSignlessLapSpectralRadius_extremalJoinClique_one_lt_of_two_le hk hs_gt hsn hn_k
      rw [hr_sub] at hη_shift
      linarith [hlt_case2, hη_shift, hη_part, hη]

/-- Equivalence refinement of `isTough_or_iso_of_reciprocal_nat`: under the same spectral and
order hypotheses, `G` is `t`-tough if and only if `G` is not isomorphic to
`extremalJoinClique 1 (Fintype.card V - k - 1) k 1`. -/
theorem isTough_iff_not_iso_of_reciprocal_nat {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {t : ℝ} {k : ℕ} (hk : 1 ≤ k) (ht : 1 / t = (k : ℝ))
    (hn : 2 / t ^ 2 + 3 / t + 3 * t + 4 ≤ (Fintype.card V : ℝ))
    (hη : G.distSignlessLapSpectralRadius ≤
      (extremalJoinClique 1 (Fintype.card V - k - 1) k 1).distSignlessLapSpectralRadius) :
    IsTough G t ↔
      ¬ Nonempty (G ≃g extremalJoinClique 1 (Fintype.card V - k - 1) k 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_pos : 0 < t := by
    by_contra hle
    have hdiv : 1 / t ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hle)
    linarith
  have hkn : k + 2 ≤ Fintype.card V := by
    have h1 : ((k + 2 : ℕ) : ℝ) ≤ 2 / t ^ 2 + 3 / t + 3 * t + 4 := by
      rw [show 2 / t ^ 2 = 2 * (1 / t) ^ 2 by ring, show 3 / t = 3 * (1 / t) by ring,
        ht, Nat.cast_add, Nat.cast_ofNat]
      nlinarith
    exact_mod_cast h1.trans hn
  refine ⟨fun hT ⟨e⟩ ↦ not_isTough_extremalJoinClique_reciprocal hk ht hkn
      ((iso_isTough_iff e).mp hT),
    fun hnotIso ↦ (isTough_or_iso_of_reciprocal_nat hG hk ht hn hη).resolve_right hnotIso⟩

/-- Direct `1 / k` specialization of `isTough_or_iso_of_reciprocal_nat` for a positive integer
`k`. -/
theorem isTough_one_div_or_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 3 / (k : ℝ) + 4 ≤ (Fintype.card V : ℝ))
    (hη : G.distSignlessLapSpectralRadius ≤
      (extremalJoinClique 1 (Fintype.card V - k - 1) k 1).distSignlessLapSpectralRadius) :
    IsTough G (1 / (k : ℝ)) ∨
      Nonempty (G ≃g extremalJoinClique 1 (Fintype.card V - k - 1) k 1) := by
  refine isTough_or_iso_of_reciprocal_nat hG hk (one_div_one_div (k : ℝ)) ?_ hη
  have hrewrite :
      2 / (1 / (k : ℝ)) ^ 2 + 3 / (1 / (k : ℝ)) + 3 * (1 / (k : ℝ)) + 4 =
        2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 3 / (k : ℝ) + 4 := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne]
  rwa [hrewrite]

end ToughnessCriterion

/-! ### 3. Vertex-Promotion Monotonicity and Intended-Domain Sharpness Witnesses -/

section Witnesses

private def promoteApexEquiv (s a b p : ℕ) :
    (Fin (s + 1) ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) ≃
      (Fin s ⊕ (Fin (a + 1) ⊕ Σ _ : Fin b, Fin p)) where
  toFun
    | .inl u => if h : u.1 < s then .inl ⟨u.1, h⟩ else .inr (.inl 0)
    | .inr (.inl v) => .inr (.inl v.succ)
    | .inr (.inr w) => .inr (.inr w)
  invFun
    | .inl u => .inl (Fin.castSucc u)
    | .inr (.inl x) => Fin.cases (.inl (Fin.last s)) (fun v ↦ .inr (.inl v)) x
    | .inr (.inr w) => .inr (.inr w)
  left_inv := by
    rintro (u | (v | w))
    · by_cases h : u.1 < s
      · simp [h]
      · have hu : u = Fin.last s := Fin.ext (by have := u.isLt; simp; omega)
        subst hu; simp
    · simp
    · rfl
  right_inv := by
    rintro (u | (x | w))
    · simp [u.isLt]
    · exact Fin.cases (by simp) (fun v ↦ by simp) x
    · rfl

/-- Promoting one vertex from the large clique `Fin (a + 1)` into the join apex `Fin (s + 1)`
strictly decreases the distance signless Laplacian spectral radius whenever `1 ≤ s`, `1 ≤ b`, and
`1 ≤ p`. -/
theorem distSignlessLapSpectralRadius_extremalJoinClique_succ_lt
    {s a b p : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b) (hp : 1 ≤ p) :
    (extremalJoinClique (s + 1) a b p).distSignlessLapSpectralRadius <
      (extremalJoinClique s (a + 1) b p).distSignlessLapSpectralRadius := by
  let φ := promoteApexEquiv s a b p
  let G := extremalJoinClique (s + 1) a b p
  let G₀ := extremalJoinClique s (a + 1) b p
  let H := G₀.comap φ
  let eH : H ≃g G₀ := SimpleGraph.Iso.comap φ G₀
  rw [← eH.distSignlessLapSpectralRadius_eq]
  have hH_conn : H.Connected := eH.connected_iff.mpr (connected_extremalJoinClique hs (a + 1) b p)
  have hle : H ≤ G := by
    intro x y hxy
    have hne : x ≠ y := hxy.ne
    rcases x with u₁ | (v₁ | w₁) <;> rcases y with u₂ | (v₂ | w₂)
    · exact extremalJoinClique_adj_inl.mpr fun h ↦ hne (congrArg Sum.inl h)
    · exact extremalJoinClique_adj_inl_inr u₁ (.inl v₂)
    · exact extremalJoinClique_adj_inl_inr u₁ (.inr w₂)
    · exact extremalJoinClique_adj_inr_inl (.inl v₁) u₂
    · exact extremalJoinClique_adj_inr_inl_inr_inl.mpr fun h ↦ hne (by subst h; rfl)
    · change G₀.Adj (.inr (.inl v₁.succ)) (.inr (.inr w₂)) at hxy
      exact (not_extremalJoinClique_adj_inr_inl_inr_inr v₁.succ w₂ hxy).elim
    · exact extremalJoinClique_adj_inr_inl (.inr w₁) u₂
    · change G₀.Adj (.inr (.inr w₁)) (.inr (.inl v₂.succ)) at hxy
      exact (not_extremalJoinClique_adj_inr_inr_inr_inl w₁ v₂.succ hxy).elim
    · change G₀.Adj (.inr (.inr w₁)) (.inr (.inr w₂)) at hxy
      exact extremalJoinClique_adj_inr_inr_inr_inr.mpr
        (extremalJoinClique_adj_inr_inr_inr_inr.mp hxy)
  have hlt : H < G := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    let x₀ : Fin (s + 1) ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p) := .inl (Fin.last s)
    let y₀ : Fin (s + 1) ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p) := .inr (.inr ⟨⟨0, hb⟩, ⟨0, hp⟩⟩)
    have hadjH : H.Adj x₀ y₀ := heq ▸ extremalJoinClique_adj_inl_inr (Fin.last s) _
    change G₀.Adj (φ x₀) (φ y₀) at hadjH
    have hφx : φ x₀ = .inr (.inl 0) := by simp [φ, x₀, promoteApexEquiv]
    have hφy : φ y₀ = .inr (.inr ⟨⟨0, hb⟩, ⟨0, hp⟩⟩) := rfl
    rw [hφx, hφy] at hadjH
    exact not_extremalJoinClique_adj_inr_inl_inr_inr 0 ⟨⟨0, hb⟩, ⟨0, hp⟩⟩ hadjH
  exact distSignlessLapSpectralRadius_lt_of_lt hlt hH_conn

/-- Whenever `1 ≤ a`, `1 ≤ b`, and `1 ≤ p`, `extremalJoinClique s a b p` is not a complete graph.
-/
theorem extremalJoinClique_ne_top {s a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : 1 ≤ p) :
    extremalJoinClique s a b p ≠ ⊤ := by
  intro htop
  let u : Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p) := .inr (.inl ⟨0, ha⟩)
  let v : Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p) := .inr (.inr ⟨⟨0, hb⟩, ⟨0, hp⟩⟩)
  have hadj : (extremalJoinClique s a b p).Adj u v := by rw [htop]; simp [u, v]
  exact not_extremalJoinClique_adj_inr_inl_inr_inr ⟨0, ha⟩ ⟨⟨0, hb⟩, ⟨0, hp⟩⟩ hadj

/-- Non-complete intended-domain witness for `k = 1`, `t = 1`, `n = 12`:
`G = extremalJoinClique 2 9 1 1` satisfies every hypothesis of `isTough_or_iso_of_reciprocal_nat`
and realizes the `1`-tough, non-isomorphic branch. -/
theorem isTough_extremalJoinClique_two_witness :
    let G := extremalJoinClique 2 9 1 1
    let n := Fintype.card (Fin 2 ⊕ (Fin 9 ⊕ Σ _ : Fin 1, Fin 1))
    G.Connected ∧ G ≠ ⊤ ∧
      2 / (1 : ℝ) ^ 2 + 3 / (1 : ℝ) + 3 * (1 : ℝ) + 4 ≤ (n : ℝ) ∧
      G.distSignlessLapSpectralRadius <
        (extremalJoinClique 1 (n - 1 - 1) 1 1).distSignlessLapSpectralRadius ∧
      IsTough G 1 ∧
      ¬ Nonempty (G ≃g extremalJoinClique 1 (n - 1 - 1) 1 1) := by
  dsimp only
  let W := Fin 2 ⊕ (Fin 9 ⊕ Σ _ : Fin 1, Fin 1)
  have hcard : Fintype.card W = 12 := card_extremalJoinClique_verts 2 9 1 1
  have hconn : (extremalJoinClique 2 9 1 1).Connected :=
    connected_extremalJoinClique (by omega) 9 1 1
  have hne_top : extremalJoinClique 2 9 1 1 ≠ ⊤ :=
    extremalJoinClique_ne_top (by omega) (le_refl 1) (le_refl 1)
  have hn : 2 / (1 : ℝ) ^ 2 + 3 / (1 : ℝ) + 3 * (1 : ℝ) + 4 ≤ (Fintype.card W : ℝ) := by
    rw [hcard]; norm_num
  have hlt : (extremalJoinClique 2 9 1 1).distSignlessLapSpectralRadius <
      (extremalJoinClique 1 (Fintype.card W - 1 - 1) 1 1).distSignlessLapSpectralRadius := by
    rw [hcard]
    exact distSignlessLapSpectralRadius_extremalJoinClique_succ_lt
      (le_refl 1) (le_refl 1) (le_refl 1)
  have hnotIso :
      ¬ Nonempty (extremalJoinClique 2 9 1 1 ≃g
          extremalJoinClique 1 (Fintype.card W - 1 - 1) 1 1) :=
    fun ⟨e⟩ ↦ hlt.ne e.distSignlessLapSpectralRadius_eq
  have htough : IsTough (extremalJoinClique 2 9 1 1) 1 :=
    (isTough_or_iso_of_reciprocal_nat hconn (le_refl 1) (by norm_num) hn hlt.le).resolve_right
      hnotIso
  exact ⟨hconn, hne_top, hn, hlt, htough, hnotIso⟩

/-- Non-complete intended-domain witness for `k = 1`, `t = 1`, `n = 12`:
`G = extremalJoinClique 1 10 1 1` satisfies every hypothesis of `isTough_or_iso_of_reciprocal_nat`
and realizes the non-`1`-tough exceptional isomorphism branch. -/
theorem not_isTough_extremalJoinClique_one_witness :
    let G := extremalJoinClique 1 10 1 1
    let n := Fintype.card (Fin 1 ⊕ (Fin 10 ⊕ Σ _ : Fin 1, Fin 1))
    G.Connected ∧ G ≠ ⊤ ∧
      2 / (1 : ℝ) ^ 2 + 3 / (1 : ℝ) + 3 * (1 : ℝ) + 4 ≤ (n : ℝ) ∧
      G.distSignlessLapSpectralRadius ≤
        (extremalJoinClique 1 (n - 1 - 1) 1 1).distSignlessLapSpectralRadius ∧
      ¬ IsTough G 1 ∧
      Nonempty (G ≃g extremalJoinClique 1 (n - 1 - 1) 1 1) := by
  dsimp only
  have hcard : Fintype.card (Fin 1 ⊕ (Fin 10 ⊕ Σ _ : Fin 1, Fin 1)) = 12 :=
    card_extremalJoinClique_verts 1 10 1 1
  have hnotT : ¬ IsTough (extremalJoinClique 1 10 1 1) 1 :=
    not_isTough_extremalJoinClique_reciprocal (k := 1) (n := 12) (t := 1)
      (le_refl 1) (by norm_num) (by omega)
  refine ⟨connected_extremalJoinClique (le_refl 1) 10 1 1,
    extremalJoinClique_ne_top (by omega) (le_refl 1) (le_refl 1),
    by rw [hcard]; norm_num, by rw [hcard], hnotT, by rw [hcard]; exact ⟨SimpleGraph.Iso.refl⟩⟩

/-- Non-complete fractional-toughness witness for `k = 2`, `t = 1 / 2`, `n = 20`:
`G = extremalJoinClique 2 16 2 1` satisfies every hypothesis of `isTough_or_iso_of_reciprocal_nat`
and realizes the `(1 / 2)`-tough, non-isomorphic branch. -/
theorem isTough_extremalJoinClique_half_witness :
    let G := extremalJoinClique 2 16 2 1
    let n := Fintype.card (Fin 2 ⊕ (Fin 16 ⊕ Σ _ : Fin 2, Fin 1))
    G.Connected ∧ G ≠ ⊤ ∧
      2 / (1 / 2 : ℝ) ^ 2 + 3 / (1 / 2 : ℝ) + 3 * (1 / 2 : ℝ) + 4 ≤ (n : ℝ) ∧
      G.distSignlessLapSpectralRadius <
        (extremalJoinClique 1 (n - 2 - 1) 2 1).distSignlessLapSpectralRadius ∧
      IsTough G (1 / 2) ∧
      ¬ Nonempty (G ≃g extremalJoinClique 1 (n - 2 - 1) 2 1) := by
  dsimp only
  let W := Fin 2 ⊕ (Fin 16 ⊕ Σ _ : Fin 2, Fin 1)
  have hcard : Fintype.card W = 20 := card_extremalJoinClique_verts 2 16 2 1
  have hconn : (extremalJoinClique 2 16 2 1).Connected :=
    connected_extremalJoinClique (by omega) 16 2 1
  have hne_top : extremalJoinClique 2 16 2 1 ≠ ⊤ :=
    extremalJoinClique_ne_top (by omega) (by omega) (le_refl 1)
  have hn : 2 / (1 / 2 : ℝ) ^ 2 + 3 / (1 / 2 : ℝ) + 3 * (1 / 2 : ℝ) + 4 ≤
      (Fintype.card W : ℝ) := by
    rw [hcard]; norm_num
  have hlt : (extremalJoinClique 2 16 2 1).distSignlessLapSpectralRadius <
      (extremalJoinClique 1 (Fintype.card W - 2 - 1) 2 1).distSignlessLapSpectralRadius := by
    rw [hcard]
    exact distSignlessLapSpectralRadius_extremalJoinClique_succ_lt
      (le_refl 1) (by omega) (le_refl 1)
  have hnotIso :
      ¬ Nonempty (extremalJoinClique 2 16 2 1 ≃g
          extremalJoinClique 1 (Fintype.card W - 2 - 1) 2 1) :=
    fun ⟨e⟩ ↦ hlt.ne e.distSignlessLapSpectralRadius_eq
  have htough : IsTough (extremalJoinClique 2 16 2 1) (1 / 2) :=
    (isTough_iff_not_iso_of_reciprocal_nat hconn (k := 2) (by omega) (by norm_num) hn hlt.le).mpr
      hnotIso
  exact ⟨hconn, hne_top, hn, hlt, htough, hnotIso⟩

end Witnesses

end Papers.arxiv_2504_07501
