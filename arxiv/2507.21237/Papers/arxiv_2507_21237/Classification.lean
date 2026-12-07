module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "(2,2)-GB Codes: Classification and Comparison With Weight-4 Surface Codes",
   arXiv:2507.21237, https://arxiv.org/abs/2507.21237v1, DOI:
   https://doi.org/10.1109/tit.2026.3691161. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2507_21237.Connectivity
public import Papers.arxiv_2507_21237.OptimalFamilies
public import TauCeti.Combinatorics.Graph.Isomorphism

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of `(2,2)`-GB Codes, Summary Tables, and Concrete Verification

This module formalizes Section 6 (`L2344–2712`) and Section 7 (`L2713–3051`) of Arnault, Gaborit,
and Saussay, *"(2,2)-GB Codes: Classification and Comparison With Weight-4 Surface Codes"*
(`arXiv:2507.21237v1`):

1. **Direct-sum coset decomposition (`L2350`)**: every `(2,2)`-GB code $GB(1 + X^a, 1 + X^b, n)$
   has exact logical dimension $k = 2 \gcd(a, b, n)$ (`cssDim_gbTwoTerm_eq_two_mul_gcd`),
   reindexes via `cosetRowEquiv` and `cosetColEquiv` into $d = \gcd(a, b, n)$ decoupled diagonal
   blocks isomorphic to the canonical coprime code $GB(1 + X^{a/d}, 1 + X^{b/d}, n/d)$
   (`gbTwoTerm_block_decomp`), and has the exact same minimum distance as a single canonical
   component (`cssMinDist_gbTwoTerm_mul_left`, `gbTwoTerm_canonical_reduction`).
2. **Section 6.1 classification method (`L2358–2361`)**: exact repaired $3$-connectivity criterion
   $(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b}).\mathrm{IsLooplessThreeConn} \iff a + b \ne n$ on
   $1 \le a < b \le n - 2$ with $\gcd(a, b, n) = 1$ (`classification_threeConn_iff`), the concrete
   $(n, a, b) = (5, 2, 3)$ counterexample (`errata_L2358_counterexample`), and Whitney's
   non-isomorphism $\implies$ non-permutation-equivalence filter for vertex-edge incidence row
   spaces (`cayley_iso_of_permEquiv_cayleyHX`, `gbTwoTerm_not_permEquiv_of_not_iso`).
3. **Section 6.2 & Section 7 tables and concrete discrepancies (`L2390–3051`)**: exact small-length
   verifications (`table1_small_exact_params`) and complete proofs of the three Table 1 / Table 2
   discrepancies at $N = 80$ (`errata_table1_N80_four_five_dist_le_nine`), $N = 100$
   (`errata_table1_N100_five_68_72_equiv`), and $N = 98$ (`errata_table1_N98_missing_r7_family`).
4. **Joint non-vacuity witnesses**: concrete simultaneous instantiations of the main theorems
   (`nonvacuous_main_thm_and_optimal_families`, `nonvacuous_classification_and_decomposition`).

## Source correspondence

- `one-column.tex` `L2350`: `cssDim_gbTwoTerm_eq_two_mul_gcd`, `gbTwoTerm_block_decomp`,
  `cssMinDist_gbTwoTerm_mul_left`, `gbTwoTerm_canonical_reduction`.
- `one-column.tex` `L2358–2361`: `classification_threeConn_iff`, `errata_L2358_counterexample`,
  `cayley_iso_of_permEquiv_cayleyHX`, `cayleyHX_not_permEquiv_of_not_iso`,
  `gbTwoTerm_not_permEquiv_of_not_iso`.
- `one-column.tex` `L2391–2442`, `L2638–2705`, `L2739–3051`: `table1_small_exact_params`,
  `errata_table1_N80_four_five_dist_le_nine`, `errata_table1_N100_five_68_72_equiv`,
  `errata_table1_N98_missing_r7_family`.

## Formalization Notes

1. `L2358` ($3$-connectivity on $1 \le a < b \le n - 2$): requires $a + b \ne n$
   (`classification_threeConn_iff`, `errata_L2358_counterexample`).
2. Table 1 `L2638–2639` vs Table 2 `L2988` ($N = 80$): $GB(1 + X^4, 1 + X^5, 80)$ has $d_{\min} \le
   9 < 12$ (`errata_table1_N80_four_five_dist_le_nine`).
3. Table 1 `L2703–2704` vs Table 2 `L3050` ($N = 100$): $GB(1 + X^5, 1 + X^{68}, 100)$ and
   $GB(1 + X^5, 1 + X^{72}, 100)$ have isomorphic Cayley multigraphs and simultaneously
   column-permutation-equivalent check spaces (`errata_table1_N100_five_68_72_equiv`).
4. Table 1 `L2697` vs Table 2 `L3043` ($N = 98$): $GB(1 + X, 1 + X^{13}, 98)$ ($r = 7$ in Section
   4's even-distance family) achieves $[[196, 2, 14]]$ and is non-isomorphic and not
   permutation-equivalent to the two representatives $1 + X^{41}$ and $1 + X^{69}$ listed in
   Table 1 (`errata_table1_N98_missing_r7_family`).
-/

namespace Papers.arxiv_2507_21237

public section

open Polynomial Matrix
open scoped Graph

/-! ### 1. Coset / Block-Diagonal Decomposition of `(2,2)`-GB Codes (`L2350`) -/

private lemma zmod2_poly_add_self_cls (P : (ZMod 2)[X]) : P + P = 0 := by
  ext k; simp [zmod2_add_self]

private lemma zmod2_poly_neg_eq_self_cls (P : (ZMod 2)[X]) : -P = P := by
  ext k
  simp only [Polynomial.coeff_neg]
  rcases zmod2_cases (P.coeff k) with h | h <;> simp [h]

private lemma X_pow_sub_one_eq_one_add_cls (N : ℕ) : (X ^ N - 1 : (ZMod 2)[X]) = 1 + X ^ N := by
  rw [sub_eq_add_neg, zmod2_poly_neg_eq_self_cls, add_comm]

private lemma one_add_mul_geom_sum_cls (P : (ZMod 2)[X]) (q : ℕ) :
    (1 + P) * (∑ k ∈ Finset.range q, P ^ k) = 1 + P ^ q := by
  induction q with
  | zero => simp [zmod2_poly_add_self_cls]
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have hexp : (1 + P ^ q) + (1 + P) * P ^ q = 1 + (P ^ q + P ^ q) + P ^ q * P := by ring
    rw [hexp, zmod2_poly_add_self_cls, add_zero]

private lemma one_add_X_pow_dvd_of_dvd {d m : ℕ} (h : d ∣ m) :
    (1 + X ^ d : (ZMod 2)[X]) ∣ (1 + X ^ m) := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨∑ k ∈ Finset.range q, (X ^ d) ^ k, ?_⟩
  rw [pow_mul]
  exact (one_add_mul_geom_sum_cls (X ^ d) q).symm

private lemma dvd_one_add_X_pow_gcd :
    ∀ (u v : ℕ) {D : (ZMod 2)[X]}, D ∣ (1 + X ^ u) → D ∣ (1 + X ^ v) →
      D ∣ (1 + X ^ Nat.gcd u v) := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro v D hu hv
    rcases Nat.eq_zero_or_pos u with rfl | hu_pos
    · simpa using hv
    · rw [Nat.gcd_rec u v]
      refine ih (v % u) (Nat.mod_lt v hu_pos) u ?_ hu
      have hdvd_mult : D ∣ X ^ (v % u) * (1 + X ^ (u * (v / u))) :=
        dvd_mul_of_dvd_right (dvd_trans hu (one_add_X_pow_dvd_of_dvd ⟨v / u, rfl⟩)) (X ^ (v % u))
      have hsum := dvd_add hv hdvd_mult
      have hid : (1 + X ^ v : (ZMod 2)[X]) + X ^ (v % u) * (1 + X ^ (u * (v / u))) =
          1 + X ^ (v % u) := by
        have hv_eq : v % u + u * (v / u) = v := Nat.mod_add_div v u
        calc
          (1 + X ^ v : (ZMod 2)[X]) + X ^ (v % u) * (1 + X ^ (u * (v / u)))
            = 1 + X ^ (v % u) + (X ^ v + X ^ (v % u + u * (v / u))) := by
              rw [pow_add]; ring
          _ = 1 + X ^ (v % u) := by rw [hv_eq, zmod2_poly_add_self_cls, add_zero]
      rwa [hid] at hsum

private lemma zmod2_poly_eq_of_dvd_of_dvd {P Q : (ZMod 2)[X]} (hPQ : P ∣ Q) (hQP : Q ∣ P) :
    P = Q := by
  rcases eq_or_ne P 0 with rfl | hP0
  · exact (zero_dvd_iff.mp hPQ).symm
  · obtain ⟨U, hU⟩ := hPQ
    obtain ⟨V, hV⟩ := hQP
    have hmul : P * 1 = P * (U * V) := by rw [mul_one, ← mul_assoc, ← hU, ← hV]
    have hUV : U * V = 1 := (mul_left_cancel₀ hP0 hmul).symm
    have hU0 : U ≠ 0 := left_ne_zero_of_mul_eq_one hUV
    have hV0 : V ≠ 0 := right_ne_zero_of_mul_eq_one hUV
    have hdeg0 : U.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hUV
      rw [Polynomial.natDegree_mul hU0 hV0, Polynomial.natDegree_one] at hd
      omega
    have hUC : U = C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rcases zmod2_cases (U.coeff 0) with hc0 | hc1
    · rw [hc0, map_zero] at hUC
      exact absurd hUC hU0
    · rw [hc1, map_one] at hUC
      rw [hU, hUC, mul_one]

private lemma gcd_one_add_X_pow_eq (u v : ℕ) :
    EuclideanDomain.gcd (1 + X ^ u : (ZMod 2)[X]) (1 + X ^ v) = 1 + X ^ Nat.gcd u v := by
  apply zmod2_poly_eq_of_dvd_of_dvd
  · exact dvd_one_add_X_pow_gcd u v (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_right _ _)
  · exact EuclideanDomain.dvd_gcd (one_add_X_pow_dvd_of_dvd (Nat.gcd_dvd_left u v))
      (one_add_X_pow_dvd_of_dvd (Nat.gcd_dvd_right u v))

/-- Unconditional dimension formula for `(2,2)`-Generalized Bicycle codes (`L421`, `L2350`):
for every $n \ge 1$ and every $a, b \in \mathbb{N}$, the logical dimension of
$GB(1 + X^a, 1 + X^b, n)$ equals $2 \gcd(a, b, n)$. -/
theorem cssDim_gbTwoTerm_eq_two_mul_gcd (n : ℕ) [NeZero n] (a b : ℕ) :
    (gbCSSCode n (1 + X ^ a) (1 + X ^ b)).logicalDim =
      2 * Nat.gcd (Nat.gcd a b) n := by
  rw [gbCSSCode_logicalDim_eq_two_mul_natDegree_gcd, X_pow_sub_one_eq_one_add_cls,
    gcd_one_add_X_pow_eq, gcd_one_add_X_pow_eq]
  set d := Nat.gcd (Nat.gcd a b) n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos n)
  have hdeg : (1 + X ^ d : (ZMod 2)[X]).natDegree = d := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · simpa using hd_pos
  rw [hdeg]

/-- Coset row equivalence `(q, r) ↦ r + d * q` identifying $d$ decoupled length-$m$ blocks inside
`Fin (d * m)` (`L2350`). -/
def cosetRowEquiv (d m : ℕ) : Fin m × Fin d ≃ Fin (d * m) where
  toFun qr := ⟨qr.2.1 + d * qr.1.1, by
    have hq : qr.1.1 + 1 ≤ m := qr.1.2
    have hr : qr.2.1 < d := qr.2.2
    nlinarith⟩
  invFun i :=
    have hd : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦
      Nat.not_lt_zero i.1 (by simpa [hd0] using i.2)
    (⟨i.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr (mul_comm d m ▸ i.2)⟩,
      ⟨i.1 % d, Nat.mod_lt i.1 hd⟩)
  left_inv := fun ⟨q, r⟩ ↦ by
    have hd : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦
      Nat.not_lt_zero r.1 (hd0 ▸ r.2)
    ext
    · dsimp only
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt r.2, zero_add]
    · dsimp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  right_inv i := by
    ext
    dsimp only
    exact Nat.mod_add_div i.1 d

/-- Coordinate formula `(cosetRowEquiv d m (q, r)).val = r + d * q`. -/
lemma cosetRowEquiv_apply_val (d m : ℕ) (q : Fin m) (r : Fin d) :
    (cosetRowEquiv d m (q, r) : ℕ) = (r : ℕ) + d * (q : ℕ) := by
  rfl

/-- Coset column equivalence distributing left/right circulant halves across the $d$ cosets of
`Fin (d * m) ⊕ Fin (d * m)` (`L2350`). -/
def cosetColEquiv (d m : ℕ) : (Fin m ⊕ Fin m) × Fin d ≃ Fin (d * m) ⊕ Fin (d * m) where
  toFun x := match x.1 with
    | Sum.inl q => Sum.inl (cosetRowEquiv d m (q, x.2))
    | Sum.inr q => Sum.inr (cosetRowEquiv d m (q, x.2))
  invFun y := match y with
    | Sum.inl i => ((Sum.inl ((cosetRowEquiv d m).symm i).1), ((cosetRowEquiv d m).symm i).2)
    | Sum.inr i => ((Sum.inr ((cosetRowEquiv d m).symm i).1), ((cosetRowEquiv d m).symm i).2)
  left_inv := by
    rintro ⟨q | q, r⟩ <;> simp
  right_inv := by
    rintro (i | i) <;> simp

/-- Action of `cosetColEquiv` on left-block indices. -/
@[simp]
lemma cosetColEquiv_apply_inl (d m : ℕ) (q : Fin m) (r : Fin d) :
    cosetColEquiv d m (Sum.inl q, r) = Sum.inl (cosetRowEquiv d m (q, r)) := by
  rfl

/-- Action of `cosetColEquiv` on right-block indices. -/
@[simp]
lemma cosetColEquiv_apply_inr (d m : ℕ) (q : Fin m) (r : Fin d) :
    cosetColEquiv d m (Sum.inr q, r) = Sum.inr (cosetRowEquiv d m (q, r)) := by
  rfl

private lemma finEquiv_eq_natCast {N : ℕ} [NeZero N] (x : Fin N) :
    ZMod.finEquiv N x = ((x : ℕ) : ZMod N) := by
  rcases N with _ | N'
  · exact absurd rfl (NeZero.ne 0)
  · exact (ZMod.natCast_zmod_val (ZMod.finEquiv (N' + 1) x)).symm

private lemma circulantShift_pow_apply_zmod {N : ℕ} [NeZero N] (s : ℕ) (i j : Fin N) :
    (circulantShift N ^ s) i j =
      if ((i : ℕ) : ZMod N) - ((j : ℕ) : ZMod N) = (s : ZMod N) then 1 else 0 := by
  induction s generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.cast_zero]
    have hij : i = j ↔ ((i : ℕ) : ZMod N) - ((j : ℕ) : ZMod N) = 0 := by
      rw [sub_eq_zero, ← finEquiv_eq_natCast i, ← finEquiv_eq_natCast j]
      exact (ZMod.finEquiv N).injective.eq_iff.symm
    by_cases h : i = j
    · simp [h]
    · simp [h, hij.not.mp h]
  | succ s ih =>
    rw [pow_succ, Matrix.mul_apply]
    let x₀ : Fin N := (ZMod.finEquiv N).symm (((j : ℕ) : ZMod N) + 1)
    have hx₀ : ((x₀ : ℕ) : ZMod N) = ((j : ℕ) : ZMod N) + 1 := by
      rw [← finEquiv_eq_natCast x₀]; exact (ZMod.finEquiv N).apply_symm_apply _
    have hstep1 : ∀ x : Fin N, x - j = (1 : Fin N) ↔ x = x₀ := fun x ↦ by
      rw [← (ZMod.finEquiv N).injective.eq_iff, map_sub, finEquiv_eq_natCast, finEquiv_eq_natCast,
        map_one (ZMod.finEquiv N), ← (ZMod.finEquiv N).injective.eq_iff, finEquiv_eq_natCast x,
        (ZMod.finEquiv N).apply_symm_apply, sub_eq_iff_eq_add', add_comm]
    rw [Finset.sum_eq_single x₀]
    · simp only [circulantShift_apply, (hstep1 x₀).mpr rfl, ↓reduceIte, mul_one, ih, hx₀,
        Nat.cast_add, Nat.cast_one]
      have hsub : ((i : ℕ) : ZMod N) - (((j : ℕ) : ZMod N) + 1) = (s : ZMod N) ↔
          ((i : ℕ) : ZMod N) - ((j : ℕ) : ZMod N) = (s : ZMod N) + 1 := by
        rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]
        constructor <;> intro h <;> rw [h] <;> abel
      by_cases hc : ((i : ℕ) : ZMod N) - (((j : ℕ) : ZMod N) + 1) = (s : ZMod N)
      · simp [hc, hsub.mp hc]
      · simp [hc, hsub.not.mp hc]
    · exact fun x _ hx ↦ by simp [circulantShift_apply, (hstep1 x).not.mpr hx]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ x₀))

private lemma circulantShift_pow_coset_submatrix {d m : ℕ} [NeZero d] [NeZero m] :
    (circulantShift (d * m) ^ d).submatrix (cosetRowEquiv d m) (cosetRowEquiv d m) =
      Matrix.blockDiagonal (fun _ : Fin d ↦ circulantShift m) := by
  have : NeZero (d * m) := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne m)⟩
  ext ⟨q₁, r₁⟩ ⟨q₂, r₂⟩
  have hm1 : circulantShift m q₁ q₂ = (circulantShift m ^ 1) q₁ q₂ := by rw [pow_one]
  simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, hm1,
    circulantShift_pow_apply_zmod, Nat.cast_one]
  have hiff : (((cosetRowEquiv d m (q₁, r₁) : ℕ) : ZMod (d * m)) -
      ((cosetRowEquiv d m (q₂, r₂) : ℕ) : ZMod (d * m)) = (d : ZMod (d * m))) ↔
      (r₁ = r₂ ∧ ((q₁ : ℕ) : ZMod m) - ((q₂ : ℕ) : ZMod m) = 1) := by
    have hL : (((cosetRowEquiv d m (q₁, r₁) : ℕ) : ZMod (d * m)) -
        ((cosetRowEquiv d m (q₂, r₂) : ℕ) : ZMod (d * m)) = (d : ZMod (d * m))) ↔
        ((d * m : ℕ) : ℤ) ∣
          (((r₁.1 + d * q₁.1 : ℕ) : ℤ) - ((r₂.1 + d * q₂.1 : ℕ) : ℤ) - (d : ℤ)) := by
      rw [← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [cosetRowEquiv]
    have hR : (((q₁ : ℕ) : ZMod m) - ((q₂ : ℕ) : ZMod m) = 1) ↔
        (m : ℤ) ∣ (((q₁ : ℕ) : ℤ) - ((q₂ : ℕ) : ℤ) - 1) := by
      rw [← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    rw [hL, hR]
    constructor
    · rintro ⟨t, ht⟩
      have hrem : (r₁.1 : ℤ) - (r₂.1 : ℤ) =
          (d : ℤ) * ((m : ℤ) * t - ((q₁.1 : ℤ) - (q₂.1 : ℤ) - 1)) := by
        have ht' : ((r₁.1 : ℤ) + (d : ℤ) * (q₁.1 : ℤ)) -
            ((r₂.1 : ℤ) + (d : ℤ) * (q₂.1 : ℤ)) - (d : ℤ) = ((d : ℤ) * (m : ℤ)) * t := by
          exact_mod_cast ht
        linarith
      have hr1 : (r₁.1 : ℤ) < (d : ℤ) := by exact_mod_cast r₁.2
      have hr2 : (r₂.1 : ℤ) < (d : ℤ) := by exact_mod_cast r₂.2
      have hquot0 : (m : ℤ) * t - ((q₁.1 : ℤ) - (q₂.1 : ℤ) - 1) = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m : ℤ) * t - ((q₁.1 : ℤ) - (q₂.1 : ℤ) - 1) ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ (m : ℤ) * t - ((q₁.1 : ℤ) - (q₂.1 : ℤ) - 1) := by omega
          nlinarith
      have hr_eq : r₁ = r₂ := by
        apply Fin.ext
        rw [hquot0, mul_zero] at hrem
        omega
      exact ⟨hr_eq, ⟨t, by linarith⟩⟩
    · rintro ⟨rfl, ⟨t, ht⟩⟩
      refine ⟨t, ?_⟩
      push_cast
      calc
        (r₁.1 : ℤ) + (d : ℤ) * (q₁.1 : ℤ) - ((r₁.1 : ℤ) + (d : ℤ) * (q₂.1 : ℤ)) - (d : ℤ)
          = (d : ℤ) * ((q₁.1 : ℤ) - (q₂.1 : ℤ) - 1) := by ring
        _ = (d : ℤ) * ((m : ℤ) * t) := by rw [ht]
        _ = (d : ℤ) * (m : ℤ) * t := by ring
  by_cases hr : r₁ = r₂
  · subst hr
    by_cases hq : ((q₁ : ℕ) : ZMod m) - ((q₂ : ℕ) : ZMod m) = 1
    · have hl : ((cosetRowEquiv d m (q₁, r₁) : ℕ) : ZMod (d * m)) -
          ((cosetRowEquiv d m (q₂, r₁) : ℕ) : ZMod (d * m)) = (d : ZMod (d * m)) :=
        hiff.mpr ⟨rfl, hq⟩
      simp [hl, hq]
    · have hl : ((cosetRowEquiv d m (q₁, r₁) : ℕ) : ZMod (d * m)) -
          ((cosetRowEquiv d m (q₂, r₁) : ℕ) : ZMod (d * m)) ≠ (d : ZMod (d * m)) :=
        fun h ↦ hq (hiff.mp h).2
      simp [hl, hq]
  · have hl : ((cosetRowEquiv d m (q₁, r₁) : ℕ) : ZMod (d * m)) -
        ((cosetRowEquiv d m (q₂, r₂) : ℕ) : ZMod (d * m)) ≠ (d : ZMod (d * m)) :=
      fun h ↦ hr (hiff.mp h).1
    simp [hl, hr]

private lemma submatrix_pow_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (M : Matrix β β (ZMod 2)) (e : α ≃ β) (k : ℕ) :
    (M ^ k).submatrix e e = (M.submatrix e e) ^ k := by
  induction k with
  | zero => exact Matrix.submatrix_one_equiv e
  | succ k ih =>
    rw [pow_succ, ← Matrix.submatrix_mul_equiv (M ^ k) M e e e, ih, ← pow_succ]

private lemma circulantPoly_comp_X_pow_submatrix_coset {d m : ℕ} [NeZero d] [NeZero m]
    (P : (ZMod 2)[X]) :
    (circulantPoly (d * m) (P.comp (X ^ d))).submatrix (cosetRowEquiv d m) (cosetRowEquiv d m) =
      Matrix.blockDiagonal (fun _ : Fin d ↦ circulantPoly m P) := by
  induction P using Polynomial.induction_on' with
  | add Q R ihQ ihR =>
    rw [Polynomial.add_comp, circulantPoly_add]
    ext x y
    simpa [circulantPoly_add, Matrix.blockDiagonal_apply, ite_add_zero] using
      congrArg₂ (· + ·) (congrFun (congrFun ihQ x) y) (congrFun (congrFun ihR x) y)
  | monomial k a =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial, circulantPoly_mul,
      circulantPoly_mul, circulantPoly_pow, circulantPoly_pow, circulantPoly_pow,
      circulantPoly_X, circulantPoly_X]
    have hC : ∀ N : ℕ, circulantPoly N (C a) = a • (1 : Matrix (Fin N) (Fin N) (ZMod 2)) :=
      fun N ↦ by rw [circulantPoly_def, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    have hpow : ((circulantShift (d * m) ^ d) ^ k).submatrix
        (cosetRowEquiv d m) (cosetRowEquiv d m) =
        Matrix.blockDiagonal (fun _ : Fin d ↦ circulantShift m ^ k) := by
      rw [submatrix_pow_equiv, circulantShift_pow_coset_submatrix, ← Matrix.blockDiagonal_pow]
      rfl
    rw [hC (d * m), hC m, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]
    ext x y
    simpa [Matrix.blockDiagonal_apply, mul_ite, mul_zero] using
      congrArg (a * ·) (congrFun (congrFun hpow x) y)

/-- **Section 6 Direct-Sum Block Decomposition** (`L2350`): for $d, m \ge 1$ and $a', b' \in
\mathbb{N}$, reindexing rows by `cosetRowEquiv d m` and columns by `cosetColEquiv d m` decomposes
the check matrices of $GB(1 + X^{d a'}, 1 + X^{d b'}, d m)$ into the $d$-fold block-diagonal
direct sum of $GB(1 + X^{a'}, 1 + X^{b'}, m)$. -/
theorem gbTwoTerm_block_decomp {d m : ℕ} [NeZero d] [NeZero m] (a' b' : ℕ) :
    (gbHX (d * m) (1 + X ^ (d * a')) (1 + X ^ (d * b'))).submatrix
        (cosetRowEquiv d m) (cosetColEquiv d m) =
      Matrix.blockDiagonal (fun _ : Fin d ↦ gbHX m (1 + X ^ a') (1 + X ^ b')) ∧
    (gbHZ (d * m) (1 + X ^ (d * a')) (1 + X ^ (d * b'))).submatrix
        (cosetRowEquiv d m) (cosetColEquiv d m) =
      Matrix.blockDiagonal (fun _ : Fin d ↦ gbHZ m (1 + X ^ a') (1 + X ^ b')) := by
  have hcomp : ∀ u : ℕ, (1 + X ^ (d * u) : (ZMod 2)[X]) = (1 + X ^ u).comp (X ^ d) := by
    intro u
    rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_pow_comp, ← pow_mul]
  have hA := circulantPoly_comp_X_pow_submatrix_coset (d := d) (m := m) (1 + X ^ a')
  have hB := circulantPoly_comp_X_pow_submatrix_coset (d := d) (m := m) (1 + X ^ b')
  rw [← hcomp a'] at hA
  rw [← hcomp b'] at hB
  refine ⟨?_, ?_⟩
  · ext ⟨q₁, r₁⟩ ⟨x₂, r₂⟩
    cases x₂ with
    | inl q₂ =>
      simpa [cosetColEquiv, Matrix.blockDiagonal_apply] using
        congrFun (congrFun hA (q₁, r₁)) (q₂, r₂)
    | inr q₂ =>
      simpa [cosetColEquiv, Matrix.blockDiagonal_apply] using
        congrFun (congrFun hB (q₁, r₁)) (q₂, r₂)
  · ext ⟨q₁, r₁⟩ ⟨x₂, r₂⟩
    cases x₂ with
    | inl q₂ =>
      have h := congrFun (congrFun hB (q₂, r₂)) (q₁, r₁)
      simpa [cosetColEquiv, Matrix.blockDiagonal_apply, eq_comm] using h
    | inr q₂ =>
      have h := congrFun (congrFun hA (q₂, r₂)) (q₁, r₁)
      simpa [cosetColEquiv, Matrix.blockDiagonal_apply, eq_comm] using h

private lemma mem_checkedBy_blockDiagonal_const_iff {m₁ ι : Type*} [Fintype ι] {d : ℕ}
    (H : Matrix m₁ ι (ZMod 2)) (c : ι × Fin d → ZMod 2) :
    c ∈ (Matrix.blockDiagonal fun _ : Fin d ↦ H).checkedBy ↔
      ∀ r : Fin d, (fun j ↦ c (j, r)) ∈ H.checkedBy := by
  simp only [Matrix.mem_checkedBy_iff]
  constructor
  · intro hc r
    ext i
    have hi := congrFun hc (i, r)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
      Pi.zero_apply] at hi ⊢
    rw [← hi, Finset.sum_comm]
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ r))
  · intro hc
    ext ⟨i, r⟩
    have hi := congrFun (hc r) i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
      Pi.zero_apply] at hi ⊢
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · simpa using hi
    · intro r' _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ r))

private lemma mem_generatedBy_blockDiagonal_const_iff {m₂ ι : Type*} [Fintype m₂] {d : ℕ}
    (H : Matrix m₂ ι (ZMod 2)) (c : ι × Fin d → ZMod 2) :
    c ∈ (Matrix.blockDiagonal fun _ : Fin d ↦ H).generatedBy ↔
      ∀ r : Fin d, (fun j ↦ c (j, r)) ∈ H.generatedBy := by
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨v, rfl⟩ r
    refine ⟨fun i ↦ v (i, r), ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · simp
    · intro r' _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ r))
  · intro hc
    choose f hf using hc
    refine ⟨fun ir ↦ f ir.2 ir.1, ?_⟩
    ext ⟨j, r⟩
    have hj := congrFun (hf r) j
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
      Matrix.blockDiagonal_apply] at hj ⊢
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · simpa using hj
    · intro r' _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ r))

private lemma hammingNorm_prod_fin {ι : Type*} [Fintype ι] {d : ℕ} (c : ι × Fin d → ZMod 2) :
    hammingNorm c = ∑ r : Fin d, hammingNorm (fun j ↦ c (j, r)) := by
  classical
  have h1 : ∀ w : ι × Fin d → ZMod 2,
      hammingNorm w = ∑ x : ι × Fin d, if w x ≠ 0 then 1 else 0 := by
    intro w
    change (Finset.univ.filter (fun x ↦ w x ≠ 0)).card = _
    rw [Finset.card_filter]
  have h2 : ∀ u : ι → ZMod 2, hammingNorm u = ∑ j : ι, if u j ≠ 0 then 1 else 0 := by
    intro u
    change (Finset.univ.filter (fun j ↦ u j ≠ 0)).card = _
    rw [Finset.card_filter]
  rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ (h2 _).symm

private lemma zDist_blockDiagonal_const {m₁ m₂ ι : Type*} [Fintype m₂] [Fintype ι]
    {d : ℕ} [NeZero d] (H₁ : Matrix m₁ ι (ZMod 2)) (H₂ : Matrix m₂ ι (ZMod 2)) :
    (cssCode (Matrix.blockDiagonal fun _ : Fin d ↦ H₁)
        (Matrix.blockDiagonal fun _ : Fin d ↦ H₂)).zDist =
      (cssCode H₁ H₂).zDist := by
  classical
  set B₁ := Matrix.blockDiagonal fun _ : Fin d ↦ H₁
  set B₂ := Matrix.blockDiagonal fun _ : Fin d ↦ H₂
  by_cases hne : ∃ w : ι → ZMod 2,
      w ∈ (cssCode H₁ H₂).zNormalizerCode ∧ w ∉ (cssCode H₁ H₂).zStabilizerCode
  · obtain ⟨w, hw1, hw2, hwwt⟩ :=
      exists_mem_zNormalizerCode_notMem_zStabilizerCode_hammingNorm_eq_zDist hne
    rw [QuantumCoding.CSSCode.zNormalizerCode_def, cssCode_hX] at hw1
    rw [QuantumCoding.CSSCode.zStabilizerCode_def, cssCode_hZ] at hw2
    let r₀ : Fin d := ⟨0, NeZero.pos d⟩
    let c₀ : ι × Fin d → ZMod 2 := fun jr ↦ if jr.2 = r₀ then w jr.1 else 0
    have hc₀1 : c₀ ∈ (cssCode B₁ B₂).zNormalizerCode := by
      rw [QuantumCoding.CSSCode.zNormalizerCode_def, cssCode_hX,
        mem_checkedBy_blockDiagonal_const_iff]
      intro r
      by_cases hr : r = r₀
      · simpa [c₀, hr] using hw1
      · have h0 : (fun j : ι ↦ c₀ (j, r)) = 0 := by ext j; simp [c₀, hr]
        rw [h0]
        exact Submodule.zero_mem _
    have hc₀2 : c₀ ∉ (cssCode B₁ B₂).zStabilizerCode := by
      rw [QuantumCoding.CSSCode.zStabilizerCode_def, cssCode_hZ,
        mem_generatedBy_blockDiagonal_const_iff]
      intro hall
      exact hw2 (by simpa [c₀] using hall r₀)
    have hc₀wt : hammingNorm c₀ = hammingNorm w := by
      rw [hammingNorm_prod_fin, Finset.sum_eq_single r₀]
      · simp [c₀]
      · intro r _ hr
        have h0 : (fun j : ι ↦ c₀ (j, r)) = 0 := by ext j; simp [c₀, hr]
        rw [h0]
        exact hammingNorm_zero
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ r₀))
    refine le_antisymm ((zDist_le_hammingNorm hc₀1 hc₀2).trans (by rw [hc₀wt, hwwt])) ?_
    obtain ⟨c, hc1, hc2, hcwt⟩ :=
      exists_mem_zNormalizerCode_notMem_zStabilizerCode_hammingNorm_eq_zDist ⟨c₀, hc₀1, hc₀2⟩
    rw [QuantumCoding.CSSCode.zNormalizerCode_def, cssCode_hX,
      mem_checkedBy_blockDiagonal_const_iff] at hc1
    rw [QuantumCoding.CSSCode.zStabilizerCode_def, cssCode_hZ,
      mem_generatedBy_blockDiagonal_const_iff] at hc2
    push Not at hc2
    obtain ⟨r₁, hr₁⟩ := hc2
    have hr1_mem : (fun j ↦ c (j, r₁)) ∈ (cssCode H₁ H₂).zNormalizerCode := by
      rw [QuantumCoding.CSSCode.zNormalizerCode_def, cssCode_hX]
      exact hc1 r₁
    have hr1_not : (fun j ↦ c (j, r₁)) ∉ (cssCode H₁ H₂).zStabilizerCode := by
      rw [QuantumCoding.CSSCode.zStabilizerCode_def, cssCode_hZ]
      exact hr₁
    calc
      (cssCode H₁ H₂).zDist ≤ hammingNorm (fun j ↦ c (j, r₁)) :=
        zDist_le_hammingNorm hr1_mem hr1_not
      _ ≤ ∑ r : Fin d, hammingNorm (fun j ↦ c (j, r)) :=
        Finset.single_le_sum (f := fun r : Fin d ↦ hammingNorm (fun j ↦ c (j, r)))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₁)
      _ = hammingNorm c := (hammingNorm_prod_fin c).symm
      _ = (cssCode B₁ B₂).zDist := hcwt
  · push Not at hne
    have hle : (cssCode H₁ H₂).zNormalizerCode ≤ (cssCode H₁ H₂).zStabilizerCode :=
      fun w hw ↦ hne w hw
    have hleB : (cssCode B₁ B₂).zNormalizerCode ≤ (cssCode B₁ B₂).zStabilizerCode := by
      intro c hc
      rw [QuantumCoding.CSSCode.zNormalizerCode_def, cssCode_hX,
        mem_checkedBy_blockDiagonal_const_iff] at hc
      rw [QuantumCoding.CSSCode.zStabilizerCode_def, cssCode_hZ,
        mem_generatedBy_blockDiagonal_const_iff]
      intro r
      have hr : (fun j ↦ c (j, r)) ∈ (cssCode H₁ H₂).zNormalizerCode := by
        rw [QuantumCoding.CSSCode.zNormalizerCode_def, cssCode_hX]
        exact hc r
      have hr2 := hle hr
      rwa [QuantumCoding.CSSCode.zStabilizerCode_def, cssCode_hZ] at hr2
    rw [zDist_eq_zero_of_le hleB, zDist_eq_zero_of_le hle]

/-- **Section 6 Minimum-Distance Invariance Under $d$-Fold GB Scaling** (`L2350`): for $d, m \ge 1$
and $a', b' \in \mathbb{N}$, the minimum distance of $GB(1 + X^{d a'}, 1 + X^{d b'}, d m)$ equals
the minimum distance of a single canonical component $GB(1 + X^{a'}, 1 + X^{b'}, m)$. -/
theorem cssMinDist_gbTwoTerm_mul_left {d m : ℕ} [NeZero d] [NeZero m] (a' b' : ℕ) :
    (gbCSSCode (d * m) (1 + X ^ (d * a')) (1 + X ^ (d * b'))).dist =
      (gbCSSCode m (1 + X ^ a') (1 + X ^ b')).dist := by
  rcases gbTwoTerm_block_decomp (d := d) (m := m) a' b' with ⟨hX, hZ⟩
  rw [gbCSSCode_def, gbCSSCode_def,
    ← cssCode_submatrix_dist _ _ (cosetRowEquiv d m) (cosetRowEquiv d m) (cosetColEquiv d m),
    hX, hZ, cssCode_dist, cssCode_dist,
    cssCode_xDist_eq_zDist_swap, cssCode_xDist_eq_zDist_swap,
    zDist_blockDiagonal_const, zDist_blockDiagonal_const]

/-- **Canonical Coprime Reduction of `(2,2)`-GB Codes** (`L2350`): for every $n \ge 1$ and
$a, b \in \mathbb{N}$, setting $d = \gcd(a, b, n)$ yields $\gcd(a/d, b/d, n/d) = 1$,
$\dim = 2d$, and $d_{\min}(GB(1 + X^a, 1 + X^b, n)) = d_{\min}(GB(1 + X^{a/d}, 1 + X^{b/d}, n/d))$.
-/
theorem gbTwoTerm_canonical_reduction (n : ℕ) [NeZero n] (a b : ℕ) :
    let d := Nat.gcd (Nat.gcd a b) n
    1 ≤ d ∧ d ∣ n ∧ Nat.gcd (Nat.gcd (a / d) (b / d)) (n / d) = 1 ∧
      (gbCSSCode n (1 + X ^ a) (1 + X ^ b)).logicalDim = 2 * d ∧
      (gbCSSCode n (1 + X ^ a) (1 + X ^ b)).dist =
        (gbCSSCode (n / d) (1 + X ^ (a / d)) (1 + X ^ (b / d))).dist := by
  dsimp only
  set d := Nat.gcd (Nat.gcd a b) n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos n)
  have hd_n : d ∣ n := Nat.gcd_dvd_right (Nat.gcd a b) n
  have hd_ab : d ∣ Nat.gcd a b := Nat.gcd_dvd_left (Nat.gcd a b) n
  have hd_a : d ∣ a := dvd_trans hd_ab (Nat.gcd_dvd_left a b)
  have hd_b : d ∣ b := dvd_trans hd_ab (Nat.gcd_dvd_right a b)
  have hmul_n : d * (n / d) = n := Nat.mul_div_cancel' hd_n
  have hmul_a : d * (a / d) = a := Nat.mul_div_cancel' hd_a
  have hmul_b : d * (b / d) = b := Nat.mul_div_cancel' hd_b
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd_n) hd_pos
  have : NeZero (n / d) := ⟨Nat.ne_of_gt hm_pos⟩
  have hcop : Nat.gcd (Nat.gcd (a / d) (b / d)) (n / d) = 1 := by
    rw [Nat.gcd_div hd_a hd_b, Nat.gcd_div hd_ab hd_n]
    exact Nat.div_self hd_pos
  refine ⟨hd_pos, hd_n, hcop, cssDim_gbTwoTerm_eq_two_mul_gcd n a b, ?_⟩
  conv_lhs => rw [← hmul_n, ← hmul_a, ← hmul_b]
  exact cssMinDist_gbTwoTerm_mul_left (a / d) (b / d)

/-! ### 2. Repaired $3$-Connectivity Criterion and Whitney Distinctness (`L2358–2361`) -/

/-- **Repaired Section 6.1 $3$-Connectivity Criterion** (`L2358`): for $n \ge 4$ and
$1 \le a < b \le n - 2$ with $\gcd(a, b, n) = 1$, the cyclic Cayley multigraph
$(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ is loopless and $3$-vertex-connected if and only if
$a + b \ne n$. -/
theorem classification_threeConn_iff {n a b : ℕ} [NeZero n] (hn : 4 ≤ n)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n - 2)
    (hgcd : Nat.gcd (Nat.gcd a b) n = 1) :
    (cayleyMultigraph (ZMod n) (a : ZMod n) (b : ZMod n)).IsLooplessThreeConn ↔
      a + b ≠ n := by
  constructor
  · intro h3 hsum
    have hneg : (a : ZMod n) = -(b : ZMod n) := by
      apply eq_neg_of_add_eq_zero_left
      calc
        (a : ZMod n) + (b : ZMod n) = ((a + b : ℕ) : ZMod n) := (Nat.cast_add a b).symm
        _ = (n : ZMod n) := by rw [hsum]
        _ = 0 := ZMod.natCast_self n
    exact cayley_ZMod_not_isLooplessThreeConn_of_add_eq_zero hneg h3
  · intro hne
    have ha_lt : a < n := by omega
    have hb_lt : b < n := by omega
    have ha0 : (a : ZMod n) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_zero] at hv
      omega
    have hb0 : (b : ZMod n) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hb_lt, ZMod.val_zero] at hv
      omega
    have hab_ne : (a : ZMod n) ≠ (b : ZMod n) := by
      intro heq
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
      omega
    have hab_sum : (a : ZMod n) ≠ -(b : ZMod n) := by
      intro hneg
      have h0 : ((a + b : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_add, hneg, neg_add_cancel]
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (a + b) n).mp h0
      have hk1 : k = 1 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · omega
        · by_contra hk_ne1
          have : 2 ≤ k := by omega
          nlinarith
      rw [hk1, mul_one] at hk
      exact hne hk
    exact cayley_ZMod_isLooplessThreeConn_general hn hgcd ha0 hb0 hab_ne hab_sum

/-- **Concrete Counterexample to Unamended `L2358`**: $(n, a, b) = (5, 2, 3)$ satisfies
$4 \le n \le 100$, $1 \le a < b \le n - 2$, and $\gcd(a, b, n) = 1$, yet
$(\mathbb{Z}/5\mathbb{Z}, \bar{2}, \bar{3})$ is not loopless $3$-vertex-connected. -/
theorem errata_L2358_counterexample :
    4 ≤ 5 ∧ 5 ≤ 100 ∧ 1 ≤ 2 ∧ 2 < 3 ∧ 3 ≤ 5 - 2 ∧
    Nat.gcd (Nat.gcd 2 3) 5 = 1 ∧
    ¬ (cayleyMultigraph (ZMod 5) (2 : ZMod 5) (3 : ZMod 5)).IsLooplessThreeConn := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact not_isLooplessThreeConn_cayley_ZMod5_2_3

private def cayleyVertEquiv (G : Type*) [AddCommGroup G] (g₁ g₂ : G) :
    V(cayleyMultigraph G g₁ g₂) ≃ G where
  toFun v := v.1
  invFun x := ⟨x, by simp⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := rfl

private def cayleyEdgeEquiv (G : Type*) [AddCommGroup G] (g₁ g₂ : G) :
    E(cayleyMultigraph G g₁ g₂) ≃ G ⊕ G where
  toFun e := e.1
  invFun x := ⟨x, by simp⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := rfl

private def reindexCayleyGraph {G₂ β : Type*} [AddCommGroup G₂] (h₁ h₂ : G₂)
    (σ : β ≃ G₂ ⊕ G₂) : Graph G₂ β where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (cayleyMultigraph G₂ h₁ h₂).IsLink (σ e) x y
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ hxy hvw :=
    (cayleyMultigraph G₂ h₁ h₂).eq_or_eq_of_isLink_of_isLink hxy hvw
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ((cayleyMultigraph G₂ h₁ h₂).edge_mem_iff_exists_isLink (σ e)).mp (by simp),
      fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private lemma mem_checkedBy_iff_forall_generatedBy_dotProduct_zero {α β : Type*}
    [Fintype α] [Fintype β] (M : Matrix α β (ZMod 2)) (x : β → ZMod 2) :
    x ∈ M.checkedBy ↔ ∀ y ∈ M.generatedBy, y ⬝ᵥ x = 0 := by
  rw [Matrix.mem_checkedBy_iff]
  constructor
  · intro hx y hy
    obtain ⟨v, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    rw [(Matrix.dotProduct_mulVec v M x).symm, hx, dotProduct_zero]
  · intro horth
    ext r
    simpa [Matrix.mulVec, Matrix.row] using horth (M.row r) (Matrix.row_mem_generatedBy M r)

private lemma checkedBy_comp_iff_of_map_generatedBy {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {M₁ : Matrix α₁ β₁ (ZMod 2)} {M₂ : Matrix α₂ β₂ (ZMod 2)} {σ : β₁ ≃ β₂}
    (hmap : M₁.generatedBy.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm).toLinearMap =
      M₂.generatedBy)
    (w : β₁ → ZMod 2) :
    w ∈ M₁.checkedBy ↔ (w ∘ σ.symm) ∈ M₂.checkedBy := by
  rw [mem_checkedBy_iff_forall_generatedBy_dotProduct_zero,
    mem_checkedBy_iff_forall_generatedBy_dotProduct_zero, ← hmap]
  constructor
  · intro hw y₂ hy₂
    rcases Submodule.mem_map.mp hy₂ with ⟨y₁, hy₁, rfl⟩
    change (y₁ ∘ σ.symm) ⬝ᵥ (w ∘ σ.symm) = 0
    have hdot : (y₁ ∘ σ.symm) ⬝ᵥ (w ∘ σ.symm) = y₁ ⬝ᵥ w := by
      simp only [dotProduct, Function.comp_apply]
      exact Equiv.sum_comp σ.symm (fun e ↦ y₁ e * w e)
    rw [hdot]
    exact hw y₁ hy₁
  · intro hw y₁ hy₁
    have hy₂ : (y₁ ∘ σ.symm) ∈
        M₁.generatedBy.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm).toLinearMap :=
      Submodule.mem_map_of_mem hy₁
    have h0 := hw (y₁ ∘ σ.symm) hy₂
    have hdot : (y₁ ∘ σ.symm) ⬝ᵥ (w ∘ σ.symm) = y₁ ⬝ᵥ w := by
      simp only [dotProduct, Function.comp_apply]
      exact Equiv.sum_comp σ.symm (fun e ↦ y₁ e * w e)
    rwa [hdot] at h0

/-- **Whitney's Theorem for Cayley Vertex-Edge Incidence Codes** (`L2358–2361`): if two finite
Cayley multigraphs `(G₁, g₁, g₂)` and `(G₂, h₁, h₂)` are loopless (`(G₁, g₁, g₂)` being
$3$-vertex-connected) and their binary vertex-edge incidence row spaces are permutation-equivalent,
then the multigraphs are isomorphic. -/
theorem cayley_iso_of_permEquiv_cayleyHX {G₁ G₂ : Type*}
    [AddCommGroup G₁] [DecidableEq G₁] [Fintype G₁]
    [AddCommGroup G₂] [DecidableEq G₂] [Fintype G₂]
    {g₁ g₂ : G₁} {h₁ h₂ : G₂}
    (hconn₁ : (cayleyMultigraph G₁ g₁ g₂).IsLooplessThreeConn)
    (hl₂ : (cayleyMultigraph G₂ h₁ h₂).Loopless)
    (hperm : TauCeti.IsPermutationEquivalent
      (cayleyHX G₁ g₁ g₂).generatedBy (cayleyHX G₂ h₁ h₂).generatedBy) :
    Nonempty (Graph.Iso (cayleyMultigraph G₁ g₁ g₂) (cayleyMultigraph G₂ h₁ h₂)) := by
  classical
  obtain ⟨σ, hmap⟩ := TauCeti.isPermutationEquivalent_iff.mp hperm
  let Γ₁ := cayleyMultigraph G₁ g₁ g₂
  let Γ₂ := cayleyMultigraph G₂ h₁ h₂
  let Γ₂' := reindexCayleyGraph h₁ h₂ σ
  have hl₂' : Γ₂'.Loopless := by
    rw [Γ₂'.loopless_iff]
    rw [Γ₂.loopless_iff] at hl₂
    intro e x hlink
    exact hl₂ (σ e) x hlink
  have hnoiso₂' : ∀ v ∈ V(Γ₂'), (Γ₂'.incidenceSet v).Nonempty := by
    intro v _
    refine ⟨σ.symm (Sum.inl v), (Γ₂'.mem_incidenceSet v _).mpr ?_⟩
    have hlink : Γ₂'.IsLink (σ.symm (Sum.inl v)) v (v + h₁) := by
      change Γ₂.IsLink (σ (σ.symm (Sum.inl v))) v (v + h₁)
      simp [Γ₂]
    exact hlink.inc_left
  have hinc₂' : ∀ (e : G₁ ⊕ G₁) (v : G₂),
      Matroid.graphIncVec Γ₂' e v = cayleyHX G₂ h₁ h₂ v (σ e) := by
    intro e v
    obtain ⟨x, y, hxy⟩ := (Γ₂.edge_mem_iff_exists_isLink (σ e)).mp (by simp [Γ₂])
    have hxy' : Γ₂'.IsLink e x y := hxy
    rw [cayleyHX_eq_graphIncVec, Matroid.graphIncVec_of_isLink hxy' v,
      Matroid.graphIncVec_of_isLink hxy v]
  have hsum_iff : ∀ {I : Set (G₁ ⊕ G₁)} (c : I → ZMod 2),
      (∑ x : I, c x • Matroid.graphIncVec Γ₁ x.1 = 0) ↔
        (∑ x : I, c x • Matroid.graphIncVec Γ₂' x.1 = 0) := by
    intro I c
    let w : G₁ ⊕ G₁ → ZMod 2 := fun e ↦ if h : e ∈ I then c ⟨e, h⟩ else 0
    have hL : (∑ x : I, c x • Matroid.graphIncVec Γ₁ x.1 = 0) ↔
        w ∈ (cayleyHX G₁ g₁ g₂).checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.mulVec, dotProduct]
      refine forall_congr' fun v ↦ ?_
      have heq : (∑ x : I, c x * Matroid.graphIncVec Γ₁ x.1 v) =
          ∑ e : G₁ ⊕ G₁, cayleyHX G₁ g₁ g₂ v e * w e := by
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ I) (fun e ↦ cayleyHX G₁ g₁ g₂ v e * w e)]
        have h2 : (∑ x : {e // e ∉ I}, cayleyHX G₁ g₁ g₂ v x.1 * w x.1) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [w, x.2]
        rw [h2, add_zero]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [Γ₁, w, x.2, cayleyHX_eq_graphIncVec, mul_comm]
      rw [heq]
    have hR : (∑ x : I, c x • Matroid.graphIncVec Γ₂' x.1 = 0) ↔
        (w ∘ σ.symm) ∈ (cayleyHX G₂ h₁ h₂).checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.mulVec, dotProduct]
      refine forall_congr' fun v ↦ ?_
      have heq : (∑ x : I, c x * Matroid.graphIncVec Γ₂' x.1 v) =
          ∑ e₂ : G₂ ⊕ G₂, cayleyHX G₂ h₁ h₂ v e₂ * (w ∘ σ.symm) e₂ := by
        rw [← Equiv.sum_comp σ (fun e₂ ↦ cayleyHX G₂ h₁ h₂ v e₂ * (w ∘ σ.symm) e₂)]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ I)
          (fun e ↦ cayleyHX G₂ h₁ h₂ v (σ e) * w e)]
        have h2 : (∑ x : {e // e ∉ I}, cayleyHX G₂ h₁ h₂ v (σ x.1) * w x.1) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [w, x.2]
        rw [h2, add_zero]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [w, x.2, hinc₂', mul_comm]
      rw [heq]
    rw [hL, hR]
    exact checkedBy_comp_iff_of_map_generatedBy hmap w
  have hV₁ : V(Γ₁) = Set.univ := vertexSet_cayleyMultigraph G₁ g₁ g₂
  have hE₁ : E(Γ₁) = Set.univ := edgeSet_cayleyMultigraph G₁ g₁ g₂
  have hE₂ : E(Γ₂') = Set.univ := rfl
  have : Finite V(Γ₁) := by rw [hV₁]; infer_instance
  have : Finite V(Γ₂') := by change Finite (Set.univ : Set G₂); infer_instance
  have : Finite E(Γ₁) := by rw [hE₁]; infer_instance
  have : Finite E(Γ₂') := by rw [hE₂]; infer_instance
  have hM : Γ₁.cycleMatroid = Γ₂'.cycleMatroid := by
    refine Matroid.ext_indep (by simp [hE₁, hE₂]) fun I _ ↦ ?_
    rw [Matroid.cycleMatroid_eq_vectorMatroid_zmod_two Γ₁,
      Matroid.cycleMatroid_eq_vectorMatroid_zmod_two Γ₂',
      Matroid.vectorMatroid_indep_iff, Matroid.vectorMatroid_indep_iff]
    simp only [hE₁, hE₂, Set.subset_univ, true_and, Fintype.linearIndependent_iff]
    exact forall_congr' fun c ↦ imp_congr_left (hsum_iff c)
  obtain ⟨φ, hφ⟩ := hconn₁.graph_iso_of_cycleMatroid_eq hl₂' hnoiso₂' hM
  let vEq : V(Γ₁) ≃ V(Γ₂) :=
    φ.trans ((Equiv.Set.univ G₂).trans (cayleyVertEquiv G₂ h₁ h₂).symm)
  let eEq : E(Γ₁) ≃ E(Γ₂) :=
    (cayleyEdgeEquiv G₁ g₁ g₂).trans (σ.trans (cayleyEdgeEquiv G₂ h₁ h₂).symm)
  refine ⟨{
    vertexEquiv := vEq
    edgeEquiv := eEq
    map_isLink_iff := fun e x y ↦ (hφ e.1 x y).symm
  }⟩

/-- Contrapositive Section 6.1 filter (`L2358–2361`): non-isomorphic loopless $3$-connected Cayley
multigraphs cannot have permutation-equivalent vertex-edge incidence row spaces. -/
theorem cayleyHX_not_permEquiv_of_not_iso {G₁ G₂ : Type*}
    [AddCommGroup G₁] [DecidableEq G₁] [Fintype G₁]
    [AddCommGroup G₂] [DecidableEq G₂] [Fintype G₂]
    {g₁ g₂ : G₁} {h₁ h₂ : G₂}
    (hconn₁ : (cayleyMultigraph G₁ g₁ g₂).IsLooplessThreeConn)
    (hl₂ : (cayleyMultigraph G₂ h₁ h₂).Loopless)
    (hniso : ¬ Nonempty (Graph.Iso (cayleyMultigraph G₁ g₁ g₂) (cayleyMultigraph G₂ h₁ h₂))) :
    ¬ TauCeti.IsPermutationEquivalent
      (cayleyHX G₁ g₁ g₂).generatedBy (cayleyHX G₂ h₁ h₂).generatedBy :=
  fun hperm ↦ hniso (cayley_iso_of_permEquiv_cayleyHX hconn₁ hl₂ hperm)

private lemma isPermEquiv_submatrix {m m' ι ι' : Type*} [Fintype m] [Fintype m']
    (M : Matrix m ι (ZMod 2)) (eR : m' ≃ m) (eC : ι' ≃ ι) :
    TauCeti.IsPermutationEquivalent (M.submatrix eR eC).generatedBy M.generatedBy :=
  TauCeti.isPermutationEquivalent_iff.mpr ⟨eC, map_generatedBy_submatrix M eR eC⟩

/-- Specialization of the Whitney–incidence filter (`L2358–2361`) directly to `(2,2)`-GB
$X$-parity-check matrices `gbHX`: if $(\mathbb{Z}/n\mathbb{Z}, \bar{a}_1, \bar{b}_1)$ is loopless
$3$-connected, $(\mathbb{Z}/n\mathbb{Z}, \bar{a}_2, \bar{b}_2)$ is loopless, and the two Cayley
multigraphs are non-isomorphic, then the row spaces of `gbHX n (1 + X ^ a₁) (1 + X ^ b₁)` and
`gbHX n (1 + X ^ a₂) (1 + X ^ b₂)` are not permutation-equivalent. -/
theorem gbTwoTerm_not_permEquiv_of_not_iso {n a₁ b₁ a₂ b₂ : ℕ} [NeZero n]
    (hconn₁ : (cayleyMultigraph (ZMod n) (a₁ : ZMod n) (b₁ : ZMod n)).IsLooplessThreeConn)
    (hl₂ : (cayleyMultigraph (ZMod n) (a₂ : ZMod n) (b₂ : ZMod n)).Loopless)
    (hniso : ¬ Nonempty (Graph.Iso
      (cayleyMultigraph (ZMod n) (a₁ : ZMod n) (b₁ : ZMod n))
      (cayleyMultigraph (ZMod n) (a₂ : ZMod n) (b₂ : ZMod n)))) :
    ¬ TauCeti.IsPermutationEquivalent
      (gbHX n (1 + X ^ a₁) (1 + X ^ b₁)).generatedBy
      (gbHX n (1 + X ^ a₂) (1 + X ^ b₂)).generatedBy := by
  intro hperm
  have h1 : TauCeti.IsPermutationEquivalent
      (cayleyHX (ZMod n) (a₁ : ZMod n) (b₁ : ZMod n)).generatedBy
      (gbHX n (1 + X ^ a₁) (1 + X ^ b₁)).generatedBy := by
    rw [(gbTwoTerm_eq_cayley_submatrix n a₁ b₁).1]
    exact (isPermEquiv_submatrix _ _ _).symm
  have h2 : TauCeti.IsPermutationEquivalent
      (gbHX n (1 + X ^ a₂) (1 + X ^ b₂)).generatedBy
      (cayleyHX (ZMod n) (a₂ : ZMod n) (b₂ : ZMod n)).generatedBy := by
    rw [(gbTwoTerm_eq_cayley_submatrix n a₂ b₂).1]
    exact isPermEquiv_submatrix _ _ _
  exact cayleyHX_not_permEquiv_of_not_iso hconn₁ hl₂ hniso (h1.trans (hperm.trans h2))

/-! ### 3. Verified Table 1 & Table 2 Entries and Concrete Discrepancies (`L2390–3051`) -/

/-- Exact $(k, d)$ verification of the small-length entries $N \in \{2, 4, 5, 8, 9, 13, 18\}$ in
Table 1 (`L2391–2442`) and Table 2 (`L2739–2765`):
- $N = 2$: $GB(1 + X, 1 + X, 2)$ achieves $[[4, 2, 2]]$;
- $N = 4$: $GB(1 + X, 1 + X^2, 4)$ achieves $[[8, 2, 2]]$;
- $N = 5$: $GB(1 + X, 1 + X^3, 5)$ achieves $[[10, 2, 3]]$;
- $N = 8$: $GB(1 + X, 1 + X^3, 8)$ achieves $[[16, 2, 4]]$;
- $N = 9$: $GB(1 + X, 1 + X^3, 9)$ achieves $[[18, 2, 3]]$;
- $N = 13$: $GB(1 + X, 1 + X^5, 13)$ achieves $[[26, 2, 5]]$;
- $N = 18$: $GB(1 + X, 1 + X^5, 18)$ achieves $[[36, 2, 6]]$. -/
theorem table1_small_exact_params :
    ((gbCSSCode 2 (1 + X) (1 + X)).logicalDim = 2 ∧
      (gbCSSCode 2 (1 + X) (1 + X)).dist = 2) ∧
    ((gbCSSCode 4 (1 + X) (1 + X ^ 2)).logicalDim = 2 ∧
      (gbCSSCode 4 (1 + X) (1 + X ^ 2)).dist = 2) ∧
    ((gbCSSCode 5 (1 + X) (1 + X ^ 3)).logicalDim = 2 ∧
      (gbCSSCode 5 (1 + X) (1 + X ^ 3)).dist = 3) ∧
    ((gbCSSCode 8 (1 + X) (1 + X ^ 3)).logicalDim = 2 ∧
      (gbCSSCode 8 (1 + X) (1 + X ^ 3)).dist = 4) ∧
    ((gbCSSCode 9 (1 + X) (1 + X ^ 3)).logicalDim = 2 ∧
      (gbCSSCode 9 (1 + X) (1 + X ^ 3)).dist = 3) ∧
    ((gbCSSCode 13 (1 + X) (1 + X ^ 5)).logicalDim = 2 ∧
      (gbCSSCode 13 (1 + X) (1 + X ^ 5)).dist = 5) ∧
    ((gbCSSCode 18 (1 + X) (1 + X ^ 5)).logicalDim = 2 ∧
      (gbCSSCode 18 (1 + X) (1 + X ^ 5)).dist = 6) := by
  have hdim1 : ∀ (N m : ℕ) [NeZero N],
      (gbCSSCode N (1 + X) (1 + X ^ m)).logicalDim = 2 := by
    intro N m _
    have hX1 : (1 + X : (ZMod 2)[X]) = 1 + X ^ 1 := by rw [pow_one]
    rw [hX1, cssDim_gbTwoTerm_eq_two_mul_gcd]
    have h1 : Nat.gcd 1 m = 1 := Nat.gcd_one_left m
    rw [h1, Nat.gcd_one_left]
  refine ⟨⟨by simpa [pow_one] using hdim1 2 1,
      by simpa [pow_one] using lemma_borne_inf_d_min_paire (r := 1) (by decide)⟩,
    ⟨hdim1 4 2, by simpa using lemma_borne_inf_d_min_kitaev (n := 2) (by decide)⟩,
    ⟨hdim1 5 3, by simpa using lemma_borne_inf_d_impaire (t := 1) (by decide)⟩,
    ⟨hdim1 8 3, by simpa using lemma_borne_inf_d_min_paire (r := 2) (by decide)⟩,
    ⟨hdim1 9 3, by simpa using lemma_borne_inf_d_min_kitaev (n := 3) (by decide)⟩,
    ⟨hdim1 13 5, by simpa using lemma_borne_inf_d_impaire (t := 2) (by decide)⟩,
    ⟨hdim1 18 5, by simpa using lemma_borne_inf_d_min_paire (r := 3) (by decide)⟩⟩

private lemma coeff_sum_X_pow_cls (S : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (∑ a ∈ S, (X ^ f a : (ZMod 2)[X])).coeff k = ∑ a ∈ S, if k = f a then (1 : ZMod 2) else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b T hb _ => simp [Finset.sum_insert hb]

private lemma degree_sum_X_pow_lt_cls {N : ℕ} (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ a ∈ S, f a < N) :
    (∑ a ∈ S, (X ^ f a : (ZMod 2)[X])).degree < (N : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le S (fun a ↦ (X ^ f a : (ZMod 2)[X]))) ?_
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr
    (fun a ha ↦ Polynomial.degree_X_pow (R := ZMod 2) (f a) ▸ WithBot.coe_lt_coe.mpr (hf a ha))

private lemma hammingNorm_polyToCodeword_sum_X_pow_cls {N : ℕ}
    (S : Finset ℕ) (f : ℕ → ℕ) (hf_lt : ∀ a ∈ S, f a < N) (hf_inj : Set.InjOn f S) :
    hammingNorm (TauCeti.polyToCodeword N (∑ a ∈ S, (X ^ f a : (ZMod 2)[X]))) = S.card := by
  classical
  let w : Fin N → ZMod 2 := TauCeti.polyToCodeword N (∑ a ∈ S, (X ^ f a : (ZMod 2)[X]))
  change (Finset.univ.filter (fun j : Fin N ↦ w j ≠ 0)).card = S.card
  symm
  refine Finset.card_bij (fun a ha ↦ (⟨f a, hf_lt a ha⟩ : Fin N)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hw : w ⟨f a, hf_lt a ha⟩ = 1 := by
      simp only [w, TauCeti.polyToCodeword_apply, coeff_sum_X_pow_cls]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b hb hba
        have hne : f a ≠ f b := fun heq ↦ hba (hf_inj ha hb heq).symm
        simp [hne]
      · intro hnot
        exact False.elim (hnot ha)
    rw [hw]
    exact one_ne_zero
  · intro a₁ ha₁ a₂ ha₂ heq
    exact hf_inj ha₁ ha₂ (congrArg Fin.val heq)
  · intro j hj
    rw [Finset.mem_filter] at hj
    have hj_ne : w j ≠ 0 := hj.2
    simp only [w, TauCeti.polyToCodeword_apply, coeff_sum_X_pow_cls] at hj_ne
    by_contra hnone
    push Not at hnone
    refine hj_ne (Finset.sum_eq_zero fun a ha ↦ ?_)
    have hne : (j : ℕ) ≠ f a := fun heq ↦ hnone a ha (Fin.ext heq.symm)
    simp [hne]

/-- **Table 1 Discrepancy at $N = 80$** (`L2638–2639` vs Table 2 `L2988`): although Table 1 lists
$GB(1 + X^4, 1 + X^5, 80)$ under parameters $[[160, 2, 12]]$, the polynomial codeword
$(U(X), V(X)) = (\sum_{k=0}^4 X^{4k}, \sum_{k=0}^3 X^{5k})$ satisfies
$(1 + X^4) U(X) + (1 + X^5) V(X) = 0$ in $\mathbb{F}_2[X]$, has odd Hamming weight $5 + 4 = 9$,
and therefore lies in $\ker(\mathbf{H}_X) \setminus \mathrm{rs}(\mathbf{H}_Z)$, proving
$d_{\min} \le 9 < 12$. -/
theorem errata_table1_N80_four_five_dist_le_nine :
    (gbCSSCode 80 (1 + X ^ 4) (1 + X ^ 5)).logicalDim = 2 ∧
    (gbCSSCode 80 (1 + X ^ 4) (1 + X ^ 5)).dist ≤ 9 := by
  have hdim : (gbCSSCode 80 (1 + X ^ 4) (1 + X ^ 5)).logicalDim = 2 := by
    rw [cssDim_gbTwoTerm_eq_two_mul_gcd]
    decide
  refine ⟨hdim, ?_⟩
  set U : (ZMod 2)[X] := ∑ k ∈ Finset.range 5, X ^ (4 * k)
  set V : (ZMod 2)[X] := ∑ k ∈ Finset.range 4, X ^ (5 * k)
  let u : Fin 80 → ZMod 2 := TauCeti.polyToCodeword 80 U
  let v : Fin 80 → ZMod 2 := TauCeti.polyToCodeword 80 V
  let c : Fin 80 ⊕ Fin 80 → ZMod 2 := Sum.elim u v
  have hU_lt : ∀ k ∈ Finset.range 5, 4 * k < 80 := by
    intro k hk; have hk' : k < 5 := Finset.mem_range.mp hk; omega
  have hV_lt : ∀ k ∈ Finset.range 4, 5 * k < 80 := by
    intro k hk; have hk' : k < 4 := Finset.mem_range.mp hk; omega
  have hU_deg : U.degree < (80 : WithBot ℕ) :=
    degree_sum_X_pow_lt_cls (Finset.range 5) (4 * ·) hU_lt
  have hV_deg : V.degree < (80 : WithBot ℕ) :=
    degree_sum_X_pow_lt_cls (Finset.range 4) (5 * ·) hV_lt
  have hc_inl : TauCeti.codewordToPoly (c ∘ Sum.inl) = U :=
    TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hU_deg
  have hc_inr : TauCeti.codewordToPoly (c ∘ Sum.inr) = V :=
    TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hV_deg
  have hc_ker : c ∈ (gbCSSCode 80 (1 + X ^ 4) (1 + X ^ 5)).zNormalizerCode := by
    rw [mem_zNormalizerCode_gbCSSCode_iff, hc_inl, hc_inr]
    have hU_mul : (1 + X ^ 4) * U = 1 + X ^ 20 := by
      have h1 := one_add_mul_geom_sum_cls (X ^ 4 : (ZMod 2)[X]) 5
      have hsum : (∑ k ∈ Finset.range 5, (X ^ 4 : (ZMod 2)[X]) ^ k) = U :=
        Finset.sum_congr rfl fun k _ ↦ (pow_mul X 4 k).symm
      rwa [hsum, ← pow_mul] at h1
    have hV_mul : (1 + X ^ 5) * V = 1 + X ^ 20 := by
      have h1 := one_add_mul_geom_sum_cls (X ^ 5 : (ZMod 2)[X]) 4
      have hsum : (∑ k ∈ Finset.range 4, (X ^ 5 : (ZMod 2)[X]) ^ k) = V :=
        Finset.sum_congr rfl fun k _ ↦ (pow_mul X 5 k).symm
      rwa [hsum, ← pow_mul] at h1
    rw [hU_mul, hV_mul, zmod2_poly_add_self_cls]
    exact dvd_zero _
  have hc_not_rs : c ∉ (gbCSSCode 80 (1 + X ^ 4) (1 + X ^ 5)).zStabilizerCode := by
    rw [mem_zStabilizerCode_gbCSSCode_iff, hc_inl]
    rintro ⟨H, ⟨K, hK⟩, _⟩
    have hev := congrArg (Polynomial.eval (1 : ZMod 2)) hK
    have hU_ev : U.eval (1 : ZMod 2) = 1 := by
      simp only [U, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
      decide
    have hrhs_ev : ((X ^ 80 - 1 : (ZMod 2)[X]) * K).eval 1 = 0 := by simp
    have hlhs_ev : (U - (1 + X ^ 5) * H).eval 1 = 1 := by
      simp [hU_ev, zmod2_add_self]
    rw [hlhs_ev, hrhs_ev] at hev
    exact one_ne_zero hev
  have hwt_u : hammingNorm u = 5 := by
    simpa [u, U] using hammingNorm_polyToCodeword_sum_X_pow_cls (N := 80) (Finset.range 5) (4 * ·)
      hU_lt (fun _ _ _ _ h ↦ by dsimp at h; omega)
  have hwt_v : hammingNorm v = 4 := by
    simpa [v, V] using hammingNorm_polyToCodeword_sum_X_pow_cls (N := 80) (Finset.range 4) (5 * ·)
      hV_lt (fun _ _ _ _ h ↦ by dsimp at h; omega)
  calc
    (gbCSSCode 80 (1 + X ^ 4) (1 + X ^ 5)).dist
      = (gbCSSCode 80 (1 + X ^ 4) (1 + X ^ 5)).zDist := gbCSSCode_dist_eq_zDist _ _ _
    _ ≤ hammingNorm c := zDist_le_hammingNorm hc_ker hc_not_rs
    _ = 9 := by rw [TauCeti.hammingNorm_sumElim, hwt_u, hwt_v]

private def cayleyNegRightEdgeEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G ≃+ H) (h₂ : H) : G ⊕ G ≃ H ⊕ H where
  toFun
    | Sum.inl x => Sum.inl (φ x)
    | Sum.inr x => Sum.inr (φ x - h₂)
  invFun
    | Sum.inl y => Sum.inl (φ.symm y)
    | Sum.inr y => Sum.inr (φ.symm (y + h₂))
  left_inv := by
    rintro (x | x) <;> simp
  right_inv := by
    rintro (y | y) <;> simp

private lemma cayley_iso_and_submatrix_of_addEquiv_neg {G H : Type*}
    [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H]
    {g₁ g₂ : G} {h₁ h₂ : H} (φ : G ≃+ H) (hφ1 : φ g₁ = h₁) (hφ2 : φ g₂ = -h₂) :
    Nonempty (Graph.Iso (cayleyMultigraph G g₁ g₂) (cayleyMultigraph H h₁ h₂)) ∧
    cayleyHX G g₁ g₂ =
      (cayleyHX H h₁ h₂).submatrix φ.toEquiv (cayleyNegRightEdgeEquiv φ h₂) ∧
    cayleyHZ G g₁ g₂ =
      (cayleyHZ H h₁ h₂).submatrix
        (φ.toEquiv.trans (Equiv.subRight h₂)) (cayleyNegRightEdgeEquiv φ h₂) := by
  let eE := cayleyNegRightEdgeEquiv φ h₂
  have hv1 : ∀ u z : G, φ u = φ z + h₁ ↔ u = z + g₁ := fun u z ↦ by
    rw [← hφ1, ← map_add, φ.injective.eq_iff]
  have hv2 : ∀ u z : G, φ u = φ z - h₂ ↔ u = z + g₂ := fun u z ↦ by
    rw [sub_eq_add_neg, ← hφ2, ← map_add, φ.injective.eq_iff]
  have hiso : Nonempty (Graph.Iso (cayleyMultigraph G g₁ g₂) (cayleyMultigraph H h₁ h₂)) := by
    refine ⟨{
      vertexEquiv :=
        (cayleyVertEquiv G g₁ g₂).trans (φ.toEquiv.trans (cayleyVertEquiv H h₁ h₂).symm)
      edgeEquiv := (cayleyEdgeEquiv G g₁ g₂).trans (eE.trans (cayleyEdgeEquiv H h₁ h₂).symm)
      map_isLink_iff := fun ⟨e, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
        cases e with
        | inl z =>
          change (cayleyMultigraph H h₁ h₂).IsLink (Sum.inl (φ z)) (φ x) (φ y) ↔
            (cayleyMultigraph G g₁ g₂).IsLink (Sum.inl z) x y
          rw [cayleyMultigraph_isLink_inl, cayleyMultigraph_isLink_inl, Sym2.eq_iff, Sym2.eq_iff]
          simp [hv1, φ.injective.eq_iff]
        | inr z =>
          change (cayleyMultigraph H h₁ h₂).IsLink (Sum.inr (φ z - h₂)) (φ x) (φ y) ↔
            (cayleyMultigraph G g₁ g₂).IsLink (Sum.inr z) x y
          rw [cayleyMultigraph_isLink_inr, cayleyMultigraph_isLink_inr, Sym2.eq_iff, Sym2.eq_iff,
            sub_add_cancel]
          simp [hv2, φ.injective.eq_iff, and_comm, or_comm]
    }⟩
  refine ⟨hiso, ?_, ?_⟩
  · ext v e
    cases e with
    | inl z =>
      change cayleyHX G g₁ g₂ v (Sum.inl z) = cayleyHX H h₁ h₂ (φ v) (Sum.inl (φ z))
      simp [hv1, φ.injective.eq_iff]
    | inr z =>
      change cayleyHX G g₁ g₂ v (Sum.inr z) = cayleyHX H h₁ h₂ (φ v) (Sum.inr (φ z - h₂))
      rw [cayleyHX_apply_inr, cayleyHX_apply_inr, sub_add_cancel]
      simp only [hv2, φ.injective.eq_iff]
      exact add_comm _ _
  · ext p e
    cases e with
    | inl z =>
      change cayleyHZ G g₁ g₂ p (Sum.inl z) = cayleyHZ H h₁ h₂ (φ p - h₂) (Sum.inl (φ z))
      rw [cayleyHZ_apply_inl, cayleyHZ_apply_inl, sub_add_cancel]
      simp only [hv2, φ.injective.eq_iff]
      exact add_comm _ _
    | inr z =>
      change cayleyHZ G g₁ g₂ p (Sum.inr z) = cayleyHZ H h₁ h₂ (φ p - h₂) (Sum.inr (φ z - h₂))
      have h1 : φ z - h₂ = φ p - h₂ ↔ z = p := by
        rw [sub_left_inj, φ.injective.eq_iff]
      have h2 : φ z - h₂ = φ p - h₂ + h₁ ↔ z = p + g₁ := by
        have hsub : φ p - h₂ + h₁ = φ (p + g₁) - h₂ := by
          rw [map_add, hφ1]
          abel
        rw [hsub, sub_left_inj, φ.injective.eq_iff]
      rw [cayleyHZ_apply_inr, cayleyHZ_apply_inr]
      simp [h1, h2]

/-- **Table 1 Discrepancy at $N = 100$** (`L2703–2704` vs Table 2 `L3050`): multiplication by the
unit $21 \in (\mathbb{Z}/100\mathbb{Z})^\times$ satisfies $21 \cdot 5 \equiv 5$ and
$21 \cdot 68 \equiv 28 \equiv -72 \pmod{100}$, inducing both a multigraph isomorphism between
$(\mathbb{Z}/100\mathbb{Z}, \bar{5}, \overline{68})$ and
$(\mathbb{Z}/100\mathbb{Z}, \bar{5}, \overline{72})$ and a single column permutation
$\sigma : \mathrm{Fin}\,100 \oplus \mathrm{Fin}\,100 \simeq
\mathrm{Fin}\,100 \oplus \mathrm{Fin}\,100$
simultaneously mapping the $X$- and $Z$-check row spaces of $GB(1 + X^5, 1 + X^{68}, 100)$ onto
those of $GB(1 + X^5, 1 + X^{72}, 100)$. -/
theorem errata_table1_N100_five_68_72_equiv :
    Nonempty (Graph.Iso
      (cayleyMultigraph (ZMod 100) (5 : ZMod 100) (68 : ZMod 100))
      (cayleyMultigraph (ZMod 100) (5 : ZMod 100) (72 : ZMod 100))) ∧
    (∃ σ : Fin 100 ⊕ Fin 100 ≃ Fin 100 ⊕ Fin 100,
      (gbHX 100 (1 + X ^ 5) (1 + X ^ 68)).generatedBy.map
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm).toLinearMap =
        (gbHX 100 (1 + X ^ 5) (1 + X ^ 72)).generatedBy ∧
      (gbHZ 100 (1 + X ^ 5) (1 + X ^ 68)).generatedBy.map
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm).toLinearMap =
        (gbHZ 100 (1 + X ^ 5) (1 + X ^ 72)).generatedBy) ∧
    TauCeti.IsPermutationEquivalent
      (gbHX 100 (1 + X ^ 5) (1 + X ^ 68)).generatedBy
      (gbHX 100 (1 + X ^ 5) (1 + X ^ 72)).generatedBy ∧
    TauCeti.IsPermutationEquivalent
      (gbHZ 100 (1 + X ^ 5) (1 + X ^ 68)).generatedBy
      (gbHZ 100 (1 + X ^ 5) (1 + X ^ 72)).generatedBy := by
  let φ : ZMod 100 ≃+ ZMod 100 :=
    { toFun := fun x ↦ (21 : ZMod 100) * x
      invFun := fun y ↦ (81 : ZMod 100) * y
      left_inv := fun x ↦ by
        dsimp only
        have h : (81 : ZMod 100) * 21 = 1 := by decide
        rw [← mul_assoc, h, one_mul]
      right_inv := fun y ↦ by
        dsimp only
        have h : (21 : ZMod 100) * 81 = 1 := by decide
        rw [← mul_assoc, h, one_mul]
      map_add' := fun x y ↦ mul_add (21 : ZMod 100) x y }
  have hφ1 : φ ((5 : ℕ) : ZMod 100) = ((5 : ℕ) : ZMod 100) := by decide
  have hφ2 : φ ((68 : ℕ) : ZMod 100) = -((72 : ℕ) : ZMod 100) := by decide
  obtain ⟨hiso, hHX_c, hHZ_c⟩ := cayley_iso_and_submatrix_of_addEquiv_neg φ hφ1 hφ2
  rcases gbTwoTerm_eq_cayley_submatrix 100 5 68 with ⟨hX68, hZ68⟩
  rcases gbTwoTerm_eq_cayley_submatrix 100 5 72 with ⟨hX72, hZ72⟩
  let eZ := finEquivZMod 100
  let eZS := Equiv.sumCongr eZ eZ
  let eE := cayleyNegRightEdgeEquiv φ ((72 : ℕ) : ZMod 100)
  let σ : Fin 100 ⊕ Fin 100 ≃ Fin 100 ⊕ Fin 100 :=
    eZS.trans (eE.trans eZS.symm)
  let eRX : Fin 100 ≃ Fin 100 := eZ.trans (φ.toEquiv.trans eZ.symm)
  let eRZ : Fin 100 ≃ Fin 100 :=
    eZ.trans ((φ.toEquiv.trans (Equiv.subRight ((72 : ℕ) : ZMod 100))).trans eZ.symm)
  have hHX_sub : gbHX 100 (1 + X ^ 5) (1 + X ^ 68) =
      (gbHX 100 (1 + X ^ 5) (1 + X ^ 72)).submatrix eRX σ := by
    rw [hX68, hX72, hHX_c, Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
    ext i j
    cases j <;> simp [eZ, eRX, σ, eZS, eE]
  have hHZ_sub : gbHZ 100 (1 + X ^ 5) (1 + X ^ 68) =
      (gbHZ 100 (1 + X ^ 5) (1 + X ^ 72)).submatrix eRZ σ := by
    rw [hZ68, hZ72, hHZ_c, Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
    ext i j
    cases j <;> simp [eZ, eRZ, σ, eZS, eE]
  have hmapX : (gbHX 100 (1 + X ^ 5) (1 + X ^ 68)).generatedBy.map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm).toLinearMap =
      (gbHX 100 (1 + X ^ 5) (1 + X ^ 72)).generatedBy := by
    rw [hHX_sub]
    exact map_generatedBy_submatrix _ eRX σ
  have hmapZ : (gbHZ 100 (1 + X ^ 5) (1 + X ^ 68)).generatedBy.map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm).toLinearMap =
      (gbHZ 100 (1 + X ^ 5) (1 + X ^ 72)).generatedBy := by
    rw [hHZ_sub]
    exact map_generatedBy_submatrix _ eRZ σ
  exact ⟨by simpa using hiso, ⟨σ, hmapX, hmapZ⟩,
    TauCeti.isPermutationEquivalent_iff.mpr ⟨σ, hmapX⟩,
    TauCeti.isPermutationEquivalent_iff.mpr ⟨σ, hmapZ⟩⟩

/-! #### Local Antipodal Rigidity for Cyclic Torus Graphs at $N = 98$ -/

private def isLocalAntipodal {V E : Type*} (G : Graph V E) (x y z : V) : Prop :=
  G.Adj x y ∧ G.Adj x z ∧ y ≠ z ∧ ¬ ∃ w : V, w ≠ x ∧ G.Adj y w ∧ G.Adj z w

private lemma graphIso_adj_iff {V₁ E₁ V₂ E₂ : Type*} {G₁ : Graph V₁ E₁} {G₂ : Graph V₂ E₂}
    (f : Graph.Iso G₁ G₂) (x y : V(G₁)) :
    G₁.Adj x.1 y.1 ↔ G₂.Adj (f.vertexEquiv x).1 (f.vertexEquiv y).1 := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨(f.edgeEquiv ⟨e, he.edge_mem⟩).1, f.map_isLink he⟩
  · rintro ⟨e', he'⟩
    let ex := f.edgeEquiv.symm ⟨e', he'.edge_mem⟩
    refine ⟨ex.1, (f.map_isLink_iff ex x y).mp ?_⟩
    simpa [ex] using he'

private def stepList98 (α : ℕ) : List (ZMod 98) :=
  [1, -1, (α : ZMod 98), -(α : ZMod 98)]

private lemma cayley98_adj_iff_sub_mem (α : ℕ) (x y : ZMod 98) :
    (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (α : ZMod 98)).Adj x y ↔
      y - x ∈ stepList98 α := by
  rw [cayleyMultigraph_adj_iff]
  simp only [stepList98, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · left; abel
    · right; left; abel
    · right; right; left; abel
    · right; right; right; abel
  · rintro (h | h | h | h)
    · left; rw [sub_eq_iff_eq_add.mp h]; abel
    · right; left; rw [sub_eq_iff_eq_add.mp h]; abel
    · right; right; left; rw [sub_eq_iff_eq_add.mp h]; abel
    · right; right; right; rw [sub_eq_iff_eq_add.mp h]; abel

private lemma isLocalAntipodal_cayley98_iff (α : ℕ) (x y z : ZMod 98) :
    isLocalAntipodal (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (α : ZMod 98)) x y z ↔
      y - x ∈ stepList98 α ∧ z - x ∈ stepList98 α ∧ y - x ≠ z - x ∧
        ¬ ∃ t ∈ stepList98 α, (y - x) + t ≠ 0 ∧ (y - x) + t - (z - x) ∈ stepList98 α := by
  simp only [isLocalAntipodal, cayley98_adj_iff_sub_mem]
  have hneq : y ≠ z ↔ y - x ≠ z - x := (sub_left_inj (a := x)).not.symm
  rw [hneq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ not_congr ?_
  constructor
  · rintro ⟨w, hwx, hwy, hwz⟩
    refine ⟨w - y, hwy, ?_, ?_⟩
    · have hw : (y - x) + (w - y) = w - x := by abel
      rw [hw]
      exact sub_ne_zero.mpr hwx
    · have hw : (y - x) + (w - y) - (z - x) = w - z := by abel
      rwa [hw]
  · rintro ⟨t, ht, hne0, htz⟩
    refine ⟨y + t, ?_, ?_, ?_⟩
    · intro heq
      apply hne0
      have hw : y - x + t = (y + t) - x := by abel
      rw [hw, heq, sub_self]
    · simpa using ht
    · have hw : y + t - z = (y - x) + t - (z - x) := by abel
      rwa [hw]

private lemma eq_add_of_isLocalAntipodal_cayley98 {β : ℕ} {x u w : ZMod 98}
    (h : isLocalAntipodal (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (β : ZMod 98)) x (x - u) w) :
    w = x + u := by
  rcases (isLocalAntipodal_cayley98_iff β x (x - u) w).mp h with ⟨hu_mem, hw_mem, _, hno⟩
  by_contra hne
  apply hno
  refine ⟨w - x, hw_mem, ?_, ?_⟩
  · intro h0
    apply hne
    have h1 : w - (x + u) = (x - u - x) + (w - x) := by abel
    exact sub_eq_zero.mp (h1.trans h0)
  · have h2 : (x - u - x) + (w - x) - (w - x) = x - u - x := by abel
    rwa [h2]

private lemma isLocalAntipodal_cayley98_one {α : ℕ}
    (hno : ∀ t ∈ stepList98 α, (-1 : ZMod 98) + t ≠ 0 → (-1 : ZMod 98) + t - 1 ∉ stepList98 α)
    (x : ZMod 98) :
    isLocalAntipodal
      (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (α : ZMod 98)) x (x - 1) (x + 1) := by
  rw [isLocalAntipodal_cayley98_iff]
  have h1 : x - 1 - x = (-1 : ZMod 98) := by abel
  have h2 : x + 1 - x = (1 : ZMod 98) := by abel
  rw [h1, h2]
  refine ⟨by simp [stepList98], by simp [stepList98], by decide, ?_⟩
  rintro ⟨t, ht, hne0, hmem⟩
  exact hno t ht hne0 hmem

private lemma not_iso_cayley98_of_checks {α β : ℕ}
    (hno1 : ∀ t ∈ stepList98 α, (-1 : ZMod 98) + t ≠ 0 → (-1 : ZMod 98) + t - 1 ∉ stepList98 α)
    (hno_unit : ∀ u ∈ stepList98 β, (α : ZMod 98) * u ∉ stepList98 β) :
    ¬ Nonempty (Graph.Iso
      (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (α : ZMod 98))
      (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (β : ZMod 98))) := by
  rintro ⟨f⟩
  let Gα := cayleyMultigraph (ZMod 98) (1 : ZMod 98) (α : ZMod 98)
  let Gβ := cayleyMultigraph (ZMod 98) (1 : ZMod 98) (β : ZMod 98)
  let vα : ZMod 98 ≃ V(Gα) := (cayleyVertEquiv (ZMod 98) 1 (α : ZMod 98)).symm
  let vβ : V(Gβ) ≃ ZMod 98 := cayleyVertEquiv (ZMod 98) 1 (β : ZMod 98)
  let f₀ : ZMod 98 ≃ ZMod 98 := vα.trans (f.vertexEquiv.trans vβ)
  let ψ : ZMod 98 → ZMod 98 := fun x ↦ f₀ x - f₀ 0
  have hψ_bij : Function.Bijective ψ :=
    (Equiv.subRight (f₀ 0)).bijective.comp f₀.bijective
  have hψ_adj : ∀ x y : ZMod 98, Gα.Adj x y ↔ Gβ.Adj (ψ x) (ψ y) := by
    intro x y
    have hadj := graphIso_adj_iff f (vα x) (vα y)
    change Gα.Adj x y ↔ Gβ.Adj (f₀ x) (f₀ y) at hadj
    rw [hadj, cayley98_adj_iff_sub_mem β, cayley98_adj_iff_sub_mem β]
    have hdiff : ψ y - ψ x = f₀ y - f₀ x := by dsimp only [ψ]; abel
    rw [hdiff]
  have hψ_antipodal : ∀ x y z : ZMod 98,
      isLocalAntipodal Gα x y z ↔ isLocalAntipodal Gβ (ψ x) (ψ y) (ψ z) := by
    intro x y z
    simp only [isLocalAntipodal, hψ_adj]
    rw [← hψ_bij.1.ne_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ not_congr ?_
    constructor
    · rintro ⟨w, hwx, hwy, hwz⟩
      exact ⟨ψ w, hψ_bij.1.ne hwx, hwy, hwz⟩
    · rintro ⟨w', hw'x, hwy', hwz'⟩
      obtain ⟨w, rfl⟩ := hψ_bij.2 w'
      exact ⟨w, fun h ↦ hw'x (congrArg ψ h), hwy', hwz'⟩
  have hψ0 : ψ 0 = 0 := sub_self (f₀ 0)
  let u : ZMod 98 := ψ 1
  have hu_mem : u ∈ stepList98 β := by
    have hadj01 : Gα.Adj 0 1 := by
      rw [cayley98_adj_iff_sub_mem]; simp [stepList98]
    have hadjβ := (hψ_adj 0 1).mp hadj01
    rw [cayley98_adj_iff_sub_mem, hψ0, sub_zero] at hadjβ
    exact hadjβ
  have hind : ∀ k : ℕ,
      ψ (k : ZMod 98) = (k : ZMod 98) * u ∧
        ψ ((k + 1 : ℕ) : ZMod 98) = ((k + 1 : ℕ) : ZMod 98) * u := by
    intro k
    induction k with
    | zero => simp [hψ0, u]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      set x : ZMod 98 := ((k + 1 : ℕ) : ZMod 98)
      have hx_sub : x - 1 = (k : ZMod 98) := by dsimp only [x]; push_cast; ring
      have hx_add : x + 1 = ((k + 2 : ℕ) : ZMod 98) := by dsimp only [x]; push_cast; ring
      have hantα : isLocalAntipodal Gα x (x - 1) (x + 1) :=
        isLocalAntipodal_cayley98_one hno1 x
      have hantβ := (hψ_antipodal x (x - 1) (x + 1)).mp hantα
      have hψ_prev : ψ (x - 1) = ψ x - u := by
        rw [hx_sub, ih.1, ih.2]
        dsimp only [x]
        push_cast
        ring
      rw [hψ_prev] at hantβ
      have hnext := eq_add_of_isLocalAntipodal_cayley98 hantβ
      rw [hx_add] at hnext
      rw [hnext, ih.2]
      dsimp only [x]
      push_cast
      ring
  have hψα : ψ (α : ZMod 98) = (α : ZMod 98) * u := (hind α).1
  have hadj0α : Gα.Adj 0 (α : ZMod 98) := by
    rw [cayley98_adj_iff_sub_mem]; simp [stepList98]
  have hadjβα := (hψ_adj 0 (α : ZMod 98)).mp hadj0α
  rw [cayley98_adj_iff_sub_mem, hψ0, sub_zero, hψα] at hadjβα
  exact hno_unit u hu_mem hadjβα

/-- **Table 1 Discrepancy at $N = 98$** (`L2697` vs Table 2 `L3043` and Section 4 even-distance
family at $r = 7$): $GB(1 + X, 1 + X^{13}, 98)$ ($2 \cdot 7^2 = 98$, $2 \cdot 7 - 1 = 13$) achieves
exact parameters $[[196, 2, 14]]$, and its underlying Cayley multigraph
$(\mathbb{Z}/98\mathbb{Z}, \bar{1}, \overline{13})$ is neither isomorphic nor $X$-check
permutation-equivalent to either of the two representatives $GB(1 + X, 1 + X^{41}, 98)$ and
$GB(1 + X, 1 + X^{69}, 98)$ listed in Table 1. -/
theorem errata_table1_N98_missing_r7_family :
    (gbCSSCode 98 (1 + X) (1 + X ^ 13)).logicalDim = 2 ∧
    (gbCSSCode 98 (1 + X) (1 + X ^ 13)).dist = 14 ∧
    ¬ Nonempty (Graph.Iso
      (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (13 : ZMod 98))
      (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (41 : ZMod 98))) ∧
    ¬ Nonempty (Graph.Iso
      (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (13 : ZMod 98))
      (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (69 : ZMod 98))) ∧
    ¬ TauCeti.IsPermutationEquivalent
      (gbHX 98 (1 + X) (1 + X ^ 13)).generatedBy
      (gbHX 98 (1 + X) (1 + X ^ 41)).generatedBy ∧
    ¬ TauCeti.IsPermutationEquivalent
      (gbHX 98 (1 + X) (1 + X ^ 13)).generatedBy
      (gbHX 98 (1 + X) (1 + X ^ 69)).generatedBy := by
  have hdim13 : (gbCSSCode 98 (1 + X) (1 + X ^ 13)).logicalDim = 2 := by
    have hX1 : (1 + X : (ZMod 2)[X]) = 1 + X ^ 1 := by rw [pow_one]
    rw [hX1, cssDim_gbTwoTerm_eq_two_mul_gcd]
    decide
  have hdist13 :
      (gbCSSCode 98 (1 + X) (1 + X ^ 13)).dist = 14 := by
    simpa using lemma_borne_inf_d_min_paire (r := 7) (by decide)
  have hniso41 : ¬ Nonempty (Graph.Iso
      (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (13 : ZMod 98))
      (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (41 : ZMod 98))) :=
    not_iso_cayley98_of_checks (by decide) (by decide)
  have hniso69 : ¬ Nonempty (Graph.Iso
      (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (13 : ZMod 98))
      (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (69 : ZMod 98))) :=
    not_iso_cayley98_of_checks (by decide) (by decide)
  have hconn13 : (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (13 : ZMod 98)).IsLooplessThreeConn :=
    cayley_ZMod_isLooplessThreeConn_one (N := 98) (α := 13) (by decide) (by decide)
  have hl41 : (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (41 : ZMod 98)).Loopless :=
    (cayleyMultigraph_loopless_iff _ _).mpr ⟨by decide, by decide⟩
  have hl69 : (cayleyMultigraph (ZMod 98) (1 : ZMod 98) (69 : ZMod 98)).Loopless :=
    (cayleyMultigraph_loopless_iff _ _).mpr ⟨by decide, by decide⟩
  have hnperm41 : ¬ TauCeti.IsPermutationEquivalent
      (gbHX 98 (1 + X) (1 + X ^ 13)).generatedBy
      (gbHX 98 (1 + X) (1 + X ^ 41)).generatedBy := by
    simpa only [pow_one] using
      gbTwoTerm_not_permEquiv_of_not_iso (n := 98) (a₁ := 1) (b₁ := 13) (a₂ := 1) (b₂ := 41)
        hconn13 hl41 hniso41
  have hnperm69 : ¬ TauCeti.IsPermutationEquivalent
      (gbHX 98 (1 + X) (1 + X ^ 13)).generatedBy
      (gbHX 98 (1 + X) (1 + X ^ 69)).generatedBy := by
    simpa only [pow_one] using
      gbTwoTerm_not_permEquiv_of_not_iso (n := 98) (a₁ := 1) (b₁ := 13) (a₂ := 1) (b₂ := 69)
        hconn13 hl69 hniso69
  exact ⟨hdim13, hdist13, hniso41, hniso69, hnperm41, hnperm69⟩

/-! ### 4. Joint Non-Vacuity Witnesses -/

/-- Joint concrete instantiation of `main_thm_minDist_ge`, `prop_GB_optimaux`,
`lemma_ZMod_2r2_three_connected`, `lemma_2D_surface_pair_three_connected`,
`lemma_ZMod_n2_three_connected`, and `lemma_kita_standard_three_connected` at
$(n, r, t) = (3, 3, 2)$. -/
theorem nonvacuous_main_thm_and_optimal_families :
    minManhattanNorm (latticeSpan (vec2 18 0) (vec2 5 (-1))) ≤
      (gbCSSCode 18 (1 + X) (1 + X ^ 5)).dist ∧
    (gbCSSCode 9 (1 + X) (1 + X ^ 3)).dist = 3 ∧
    (gbCSSCode 18 (1 + X) (1 + X ^ 5)).dist = 6 ∧
    (gbCSSCode 13 (1 + X) (1 + X ^ 5)).dist = 5 ∧
    (cayleyMultigraph (ZMod 18) (1 : ZMod 18) (5 : ZMod 18)).IsLooplessThreeConn ∧
    (torusCayleyGraph (bd07EvenLattice 3)).IsLooplessThreeConn ∧
    ((cayleyMultigraph (ZMod 9) (1 : ZMod 9) (3 : ZMod 9)).IsLooplessThreeConn ∧
      (torusCayleyGraph (kitaevLattice 3)).IsLooplessThreeConn) := by
  exact ⟨main_thm_minDist_ge (n := 18) (α := 5) (by decide) (by decide) (by decide),
    by simpa using lemma_borne_inf_d_min_kitaev (n := 3) (by decide),
    by simpa using lemma_borne_inf_d_min_paire (r := 3) (by decide),
    by simpa using lemma_borne_inf_d_impaire (t := 2) (by decide),
    by simpa using lemma_ZMod_2r2_three_connected (r := 3) (by decide),
    lemma_2D_surface_pair_three_connected (r := 3) (by decide),
    ⟨by simpa using lemma_ZMod_n2_three_connected (n := 3) (by decide),
      lemma_kita_standard_three_connected (n := 3) (by decide)⟩⟩

/-- Joint concrete instantiation of the Section 6 coset decomposition and classification criteria:
for $(d, m, a', b') = (2, 5, 1, 3)$, the reducible code $GB(1 + X^2, 1 + X^6, 10)$ has exact
parameters $[[20, 4, 3]]$ via $2$-fold decomposition into $GB(1 + X, 1 + X^3, 5)$, while
$(\mathbb{Z}/10\mathbb{Z}, \bar{3}, \bar{4})$ satisfies `classification_threeConn_iff`. -/
theorem nonvacuous_classification_and_decomposition :
    (gbCSSCode 10 (1 + X ^ 2) (1 + X ^ 6)).logicalDim = 4 ∧
    (gbCSSCode 10 (1 + X ^ 2) (1 + X ^ 6)).dist = 3 ∧
    (gbHX 10 (1 + X ^ 2) (1 + X ^ 6)).submatrix (cosetRowEquiv 2 5) (cosetColEquiv 2 5) =
      Matrix.blockDiagonal (fun _ : Fin 2 ↦ gbHX 5 (1 + X) (1 + X ^ 3)) ∧
    (cayleyMultigraph (ZMod 10) (3 : ZMod 10) (4 : ZMod 10)).IsLooplessThreeConn := by
  have hdim : (gbCSSCode 10 (1 + X ^ 2) (1 + X ^ 6)).logicalDim = 4 := by
    rw [cssDim_gbTwoTerm_eq_two_mul_gcd]
    decide
  have hdist :
      (gbCSSCode 10 (1 + X ^ 2) (1 + X ^ 6)).dist = 3 := by
    have hm := cssMinDist_gbTwoTerm_mul_left (d := 2) (m := 5) 1 3
    have h5 := lemma_borne_inf_d_impaire (t := 1) (by decide)
    norm_num [pow_one] at hm h5 ⊢
    exact hm.trans h5
  have hblk :
      (gbHX 10 (1 + X ^ 2) (1 + X ^ 6)).submatrix (cosetRowEquiv 2 5) (cosetColEquiv 2 5) =
        Matrix.blockDiagonal (fun _ : Fin 2 ↦ gbHX 5 (1 + X) (1 + X ^ 3)) := by
    simpa [pow_one] using (gbTwoTerm_block_decomp (d := 2) (m := 5) 1 3).1
  have h3c : (cayleyMultigraph (ZMod 10) (3 : ZMod 10) (4 : ZMod 10)).IsLooplessThreeConn :=
    (classification_threeConn_iff (n := 10) (a := 3) (b := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (by decide)
  exact ⟨hdim, hdist, hblk, h3c⟩

end

end Papers.arxiv_2507_21237
