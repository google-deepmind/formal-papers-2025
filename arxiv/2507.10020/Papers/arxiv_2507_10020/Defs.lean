module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabi Biswas, Nipen Saikia, "Some New
   Congruences and Partition-Theoretic Interpretations for the Coefficients of Some
   Rogers-Ramanujan Type Identities", arXiv:2507.10020v1, https://arxiv.org/abs/2507.10020v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Data.Int.ModEq

/-!
# Generating Functions, $q$-Products, and Congruence Relations for `arXiv:2507.10020`

Core definitions and algebraic identities for Sabi Biswas and Nipen Saikia, *Some New Congruences
and Partition-Theoretic Interpretations for the Coefficients of Some Rogers-Ramanujan Type
Identities* (`arXiv:2507.10020`):

* Ramanujan's general theta function $f(c, d)$ (`thetaF`), $q$-Pochhammer products
  $\ell_m = (q^m; q^m)_\infty$ (`ell`), and their specializations (`thetaF_eq_tprod`,
  `ramanujanPhi_eq_ell_quot`, `ramanujanPsi_eq_ell_quot`,
  `rescale_neg_one_ramanujanPhi_eq_ell_quot`).
* The six Rogers–Ramanujan type generating series $G_k(q)$, $H(q)$, $T(q)$, $M(q)$, $R(q)$, $S(q)$
  and their integer coefficient sequences `gCoeff`, `hCoeff`, `tCoeff`, `mCoeff`, `rCoeff`,
  `sCoeff`, together with their simplified $\ell_m$-product formulas.
* Coefficientwise power series congruences modulo an integer $M$ (`SeriesCongMod`) closed under
  ring operations, `expand`, and `dissect`.

## Main declarations

* `Papers.arxiv_2507_10020.ell`, `Papers.arxiv_2507_10020.thetaF`,
  `Papers.arxiv_2507_10020.thetaF_eq_tprod`.
* `Papers.arxiv_2507_10020.gSeries`, `Papers.arxiv_2507_10020.gCoeff`,
  `Papers.arxiv_2507_10020.hSeries`, `Papers.arxiv_2507_10020.hCoeff`,
  `Papers.arxiv_2507_10020.tSeries`, `Papers.arxiv_2507_10020.tCoeff`,
  `Papers.arxiv_2507_10020.mSeries`, `Papers.arxiv_2507_10020.mCoeff`,
  `Papers.arxiv_2507_10020.rSeries`, `Papers.arxiv_2507_10020.rCoeff`,
  `Papers.arxiv_2507_10020.sSeries`, `Papers.arxiv_2507_10020.sCoeff`.
* `Papers.arxiv_2507_10020.SeriesCongMod`.

## Source correspondence

Section 1 (`\label{eq3}`-`\label{c14}`) and Section 3 (`\label{e14}`), Section 4 (`\label{c2}`,
`\label{10}`) of `Rogers-Ramanujan-identities.tex`
(`arXiv:2507.10020`).
-/

@[expose] public section

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_10020

/-! ### Shorthand $q$-Pochhammer Products $\ell_m = (q^m; q^m)_\infty$ and Theta Series $f(c, d)$ -/

section BasicSeries

/-- The infinite $q$-Pochhammer product $\ell_m = (q^m; q^m)_\infty = \prod_{k \ge 1} (1 - X^{m k})$
in `R⟦X⟧` for `m ≠ 0`. -/
noncomputable def ell (m : ℕ) (hm : m ≠ 0) (R : Type*) [CommRing R] : R⟦X⟧ :=
  expand m hm (pentagonalSeries R)

lemma ell_def (m : ℕ) (hm : m ≠ 0) (R : Type*) [CommRing R] :
    ell m hm R = expand m hm (pentagonalSeries R) := rfl

@[simp, grind =] lemma ell_one (R : Type*) [CommRing R] :
    ell 1 one_ne_zero R = pentagonalSeries R := by
  rw [ell_def]; ext n; simp

@[simp, grind =] lemma constantCoeff_ell (m : ℕ) (hm : m ≠ 0) (R : Type*) [CommRing R] :
    constantCoeff (ell m hm R) = 1 := by
  rw [ell_def, constantCoeff_expand, constantCoeff_pentagonalSeries]

/-- Every $\ell_m$ (`m ≠ 0`) is a unit in `R⟦X⟧`. -/
theorem isUnit_ell (m : ℕ) (hm : m ≠ 0) (R : Type*) [CommRing R] : IsUnit (ell m hm R) :=
  isUnit_expand_pentagonalSeries R hm

/-- Expansion of $\ell_m$ along $X \mapsto X^k$ equals $\ell_{k m}$. -/
theorem expand_ell {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (R : Type*) [CommRing R] :
    expand k hk (ell m hm R) = ell (k * m) (mul_ne_zero hk hm) R := by
  rw [ell_def, ell_def]; ext n
  by_cases hkm : k * m ∣ n
  · obtain ⟨r, rfl⟩ := hkm; rw [coeff_expand_mul, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ hkm]
    by_cases hk' : k ∣ n
    · obtain ⟨r, rfl⟩ := hk'; rw [coeff_expand_mul]
      exact coeff_expand_of_not_dvd m hm _ fun ⟨s, hs⟩ ↦ hkm ⟨s, by rw [hs, mul_assoc]⟩
    · exact coeff_expand_of_not_dvd k hk _ hk'

/-- Congruence of $\ell_a = \ell_b$ when $a = b$. -/
lemma ell_congr {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a = b) (R : Type*) [CommRing R] :
    ell a ha R = ell b hb R := by subst hab; rfl

/-- Infinite product form $\ell_m = \prod'_{n \ge 0} (1 - X^{m(n+1)})$ in `R⟦X⟧`. -/
theorem ell_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (m : ℕ) (hm : m ≠ 0) :
    ell m hm R = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (m * (n + 1))) :=
  expand_pentagonalSeries_eq_tprod hm

/-- Ramanujan's general bilateral theta series
$f(c, d) = \sum_{m = -\infty}^{\infty} c^{m(m+1)/2} d^{m(m-1)/2}$ in `R⟦X⟧`. -/
noncomputable def thetaF {R : Type*} [CommRing R] [TopologicalSpace R] (c d : R⟦X⟧) : R⟦X⟧ :=
  ∑' m : ℤ, jacobiTerm c d m

lemma thetaF_def {R : Type*} [CommRing R] [TopologicalSpace R] (c d : R⟦X⟧) :
    thetaF c d = ∑' m : ℤ, jacobiTerm c d m := rfl

/-- Jacobi's triple product identity (`\eqref{jaco}`):
$f(c, d) = (-c; cd)_\infty (-d; cd)_\infty (cd; cd)_\infty$. -/
theorem thetaF_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {c d : R⟦X⟧} (hc : constantCoeff c = 0) (hd : constantCoeff d = 0) :
    thetaF c d = (∏' n : ℕ, (1 - (c * d) ^ (n + 1))) *
      (∏' n : ℕ, (1 + c * (c * d) ^ n)) * (∏' n : ℕ, (1 + d * (c * d) ^ n)) := by
  rw [thetaF_def, jacobi_triple_product hc hd]

/-- Special case $\varphi(X) = f(X, X)$ (`\eqref{eq4}`). -/
theorem thetaF_self_eq_ramanujanPhi {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    thetaF (X : R⟦X⟧) X = ramanujanPhi R := by
  rw [thetaF_eq_tprod (constantCoeff_X (R := R)) (constantCoeff_X (R := R)),
    ramanujanPhi_eq_tprod, ← sq]
  have h1 : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 2) ^ (n + 1))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
    rw [← ell_def 2, ell_eq_tprod 2 (NeZero.ne 2)]; congr 1; funext n; rw [← pow_mul]
  have h2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ n)) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1)) := by
    congr 1; funext n; rw [← pow_mul, ← pow_succ', mul_comm 2 n]
  rw [h1, h2]; ring

/-- Special case $\psi(X) = f(X, X^3)$ (`\eqref{eq5}`). -/
theorem thetaF_X_X_cube_eq_ramanujanPsi {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    thetaF (X : R⟦X⟧) (X ^ 3) = ramanujanPsi R := by
  rw [thetaF_eq_tprod (constantCoeff_X (R := R)) (by simp), ramanujanPsi_eq_tprod,
    show (X : R⟦X⟧) * X ^ 3 = X ^ 4 by ring]
  have h1 : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 4) ^ (n + 1))) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
    rw [← ell_def 4, ell_eq_tprod 4 (NeZero.ne 4)]; congr 1; funext n; rw [← pow_mul]
  have h2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 4) ^ n)) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (4 * n + 1)) := by
    congr 1; funext n; rw [← pow_mul, ← pow_succ']
  have h3 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 4) ^ n)) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (4 * n + 3)) := by
    congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 3]
  rw [h1, h2, h3]; ring

end BasicSeries

/-! ### Multiplicative Quotient Relations for $\varphi$, $\psi$, and $\ell_m$ -/

section EllQuotients
variable {R : Type*} [CommRing R]

private lemma ringInverse_pow {a : R⟦X⟧} (ha : IsUnit a) (k : ℕ) :
    Ring.inverse (a ^ k) = Ring.inverse a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    have hmul : (a ^ k * a) * (Ring.inverse (a ^ k) * Ring.inverse a) = 1 := by
      calc (a ^ k * a) * (Ring.inverse (a ^ k) * Ring.inverse a)
          = (a ^ k * Ring.inverse (a ^ k)) * (a * Ring.inverse a) := by ring
        _ = 1 := by
          rw [Ring.mul_inverse_cancel _ (ha.pow k), Ring.mul_inverse_cancel _ ha, mul_one]
    calc Ring.inverse (a ^ k * a)
        = Ring.inverse (a ^ k * a) *
            ((a ^ k * a) * (Ring.inverse (a ^ k) * Ring.inverse a)) := by rw [hmul, mul_one]
      _ = (Ring.inverse (a ^ k * a) * (a ^ k * a)) *
            (Ring.inverse (a ^ k) * Ring.inverse a) := by ring
      _ = Ring.inverse (a ^ k) * Ring.inverse a := by
          rw [Ring.inverse_mul_cancel _ ((ha.pow k).mul ha), one_mul]

private lemma mul_ringInverse_sq {a : R⟦X⟧} (ha : IsUnit a) :
    a * Ring.inverse (a ^ 2) = Ring.inverse a := by
  calc a * Ring.inverse (a ^ 2)
      = Ring.inverse a * (a ^ 2 * Ring.inverse (a ^ 2)) := by
          rw [sq, ← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ ha, one_mul]
    _ = Ring.inverse a := by rw [Ring.mul_inverse_cancel _ (ha.pow 2), mul_one]

private lemma ringInverse_sq_mul {a : R⟦X⟧} (ha : IsUnit a) :
    Ring.inverse (a ^ 2) * a = Ring.inverse a := by
  rw [mul_comm, mul_ringInverse_sq ha]

private lemma expand_ringInverse {k : ℕ} (hk : k ≠ 0) {a : R⟦X⟧} (ha : IsUnit a) :
    expand k hk (Ring.inverse a) = Ring.inverse (expand k hk a) := by
  have he : IsUnit (expand k hk a) := (expand k hk).isUnit_map ha
  calc expand k hk (Ring.inverse a)
      = expand k hk (Ring.inverse a) * (expand k hk a * Ring.inverse (expand k hk a)) := by
          rw [Ring.mul_inverse_cancel _ he, mul_one]
    _ = expand k hk (Ring.inverse a * a) * Ring.inverse (expand k hk a) := by
          rw [map_mul, mul_assoc]
    _ = Ring.inverse (expand k hk a) := by
          rw [Ring.inverse_mul_cancel _ ha, map_one, one_mul]

/-- Denominator-free identity $\varphi(X) \ell_1^2 \ell_4^2 = \ell_2^5$ (`\eqref{eq4}`). -/
theorem ramanujanPhi_mul_ell_sq :
    ramanujanPhi R * ell 1 one_ne_zero R ^ 2 * ell 4 (NeZero.ne 4) R ^ 2 =
      ell 2 (NeZero.ne 2) R ^ 5 := by
  rw [ell_one, ell_def 4, ell_def 2]
  exact ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)

/-- Quotient representation $\varphi(X) = \ell_2^5 \ell_1^{-2} \ell_4^{-2}$ (`\eqref{eq4}`). -/
theorem ramanujanPhi_eq_ell_quot :
    ramanujanPhi R = ell 2 (NeZero.ne 2) R ^ 5 *
      Ring.inverse (ell 1 one_ne_zero R ^ 2) * Ring.inverse (ell 4 (NeZero.ne 4) R ^ 2) := by
  have hu1 : IsUnit (ell 1 one_ne_zero R ^ 2) := (isUnit_ell 1 one_ne_zero R).pow 2
  have hu4 : IsUnit (ell 4 (NeZero.ne 4) R ^ 2) := (isUnit_ell 4 (NeZero.ne 4) R).pow 2
  calc ramanujanPhi R
      = ramanujanPhi R * (ell 1 one_ne_zero R ^ 2 * Ring.inverse (ell 1 one_ne_zero R ^ 2)) *
          (ell 4 (NeZero.ne 4) R ^ 2 * Ring.inverse (ell 4 (NeZero.ne 4) R ^ 2)) := by
          rw [Ring.mul_inverse_cancel _ hu1, Ring.mul_inverse_cancel _ hu4, mul_one, mul_one]
    _ = (ramanujanPhi R * ell 1 one_ne_zero R ^ 2 * ell 4 (NeZero.ne 4) R ^ 2) *
          Ring.inverse (ell 1 one_ne_zero R ^ 2) * Ring.inverse (ell 4 (NeZero.ne 4) R ^ 2) := by
          ring
    _ = ell 2 (NeZero.ne 2) R ^ 5 *
          Ring.inverse (ell 1 one_ne_zero R ^ 2) * Ring.inverse (ell 4 (NeZero.ne 4) R ^ 2) := by
          rw [ramanujanPhi_mul_ell_sq]

/-- Denominator-free identity $\ell_1 \psi(X) = \ell_2^2$ (`\eqref{eq5}`). -/
theorem ell_mul_ramanujanPsi :
    ell 1 one_ne_zero R * ramanujanPsi R = ell 2 (NeZero.ne 2) R ^ 2 := by
  rw [ell_one, ell_def 2]; exact pentagonalSeries_mul_ramanujanPsi (R := R)

/-- Quotient representation $\psi(X) = \ell_2^2 \ell_1^{-1}$ (`\eqref{eq5}`). -/
theorem ramanujanPsi_eq_ell_quot :
    ramanujanPsi R = ell 2 (NeZero.ne 2) R ^ 2 * Ring.inverse (ell 1 one_ne_zero R) := by
  have hu1 := isUnit_ell 1 one_ne_zero R
  calc ramanujanPsi R
      = (ell 1 one_ne_zero R * Ring.inverse (ell 1 one_ne_zero R)) * ramanujanPsi R := by
          rw [Ring.mul_inverse_cancel _ hu1, one_mul]
    _ = (ell 1 one_ne_zero R * ramanujanPsi R) * Ring.inverse (ell 1 one_ne_zero R) := by ring
    _ = ell 2 (NeZero.ne 2) R ^ 2 * Ring.inverse (ell 1 one_ne_zero R) := by
          rw [ell_mul_ramanujanPsi]

/-- Alternating product $\ell_1(-X) = \mathrm{rescale}(-1)(\ell_1) =
\ell_2^3 \ell_1^{-1} \ell_4^{-1}$. -/
theorem rescale_neg_one_ell_one :
    rescale (-1) (ell 1 one_ne_zero R) =
      ell 2 (NeZero.ne 2) R ^ 3 *
        Ring.inverse (ell 1 one_ne_zero R) * Ring.inverse (ell 4 (NeZero.ne 4) R) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have h1 : rescale (-1) (ell 1 one_ne_zero R) =
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) * ell 2 (NeZero.ne 2) R := by
    rw [ell_one, ell_def 2]; exact (tprod_one_add_odd_mul_expand_two (R := R)).symm
  have h2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * ell 4 (NeZero.ne 4) R =
      ell 2 (NeZero.ne 2) R := by
    rw [ell_def 4, ell_def 2, tprod_one_add_odd_mul_tprod_one_sub_odd]
    exact tprod_one_sub_four_add_two_mul_expand_four
  have h3 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * ell 2 (NeZero.ne 2) R =
      ell 1 one_ne_zero R := by
    rw [ell_one, ell_def 2]; exact tprod_one_sub_odd_mul_expand_two
  have hprod : rescale (-1) (ell 1 one_ne_zero R) * ell 1 one_ne_zero R * ell 4 (NeZero.ne 4) R =
      ell 2 (NeZero.ne 2) R ^ 3 := by
    calc rescale (-1) (ell 1 one_ne_zero R) * ell 1 one_ne_zero R * ell 4 (NeZero.ne 4) R
        = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) * ell 2 (NeZero.ne 2) R) *
            ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * ell 2 (NeZero.ne 2) R) *
            ell 4 (NeZero.ne 4) R := by rw [h1, h3]
      _ = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
            (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * ell 4 (NeZero.ne 4) R) *
            ell 2 (NeZero.ne 2) R ^ 2 := by ring
      _ = ell 2 (NeZero.ne 2) R ^ 3 := by rw [h2]; ring
  have hu1 := isUnit_ell 1 one_ne_zero R
  have hu4 := isUnit_ell 4 (NeZero.ne 4) R
  calc rescale (-1) (ell 1 one_ne_zero R)
      = rescale (-1) (ell 1 one_ne_zero R) *
          (ell 1 one_ne_zero R * Ring.inverse (ell 1 one_ne_zero R)) *
          (ell 4 (NeZero.ne 4) R * Ring.inverse (ell 4 (NeZero.ne 4) R)) := by
          rw [Ring.mul_inverse_cancel _ hu1, Ring.mul_inverse_cancel _ hu4, mul_one, mul_one]
    _ = (rescale (-1) (ell 1 one_ne_zero R) * ell 1 one_ne_zero R * ell 4 (NeZero.ne 4) R) *
          Ring.inverse (ell 1 one_ne_zero R) * Ring.inverse (ell 4 (NeZero.ne 4) R) := by ring
    _ = ell 2 (NeZero.ne 2) R ^ 3 *
          Ring.inverse (ell 1 one_ne_zero R) * Ring.inverse (ell 4 (NeZero.ne 4) R) := by
          rw [hprod]

/-- Gauss's product identity $\varphi(-X) = \ell_1^2 \ell_2^{-1}$ (`\eqref{eq6}`). -/
theorem rescale_neg_one_ramanujanPhi_eq_ell_quot :
    rescale (-1) (ramanujanPhi R) =
      ell 1 one_ne_zero R ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) R) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have h1 := rescale_neg_one_ramanujanPhi_eq_tprod (R := R)
  have h2 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * ell 2 (NeZero.ne 2) R =
      ell 1 one_ne_zero R := by
    rw [ell_one, ell_def 2]; exact tprod_one_sub_odd_mul_expand_two
  have hmul : rescale (-1) (ramanujanPhi R) * ell 2 (NeZero.ne 2) R =
      ell 1 one_ne_zero R ^ 2 := by
    rw [h1, ell_def 2, ← h2, ell_def 2]; ring
  have hu2 := isUnit_ell 2 (NeZero.ne 2) R
  calc rescale (-1) (ramanujanPhi R)
      = rescale (-1) (ramanujanPhi R) *
          (ell 2 (NeZero.ne 2) R * Ring.inverse (ell 2 (NeZero.ne 2) R)) := by
          rw [Ring.mul_inverse_cancel _ hu2, mul_one]
    _ = (rescale (-1) (ramanujanPhi R) * ell 2 (NeZero.ne 2) R) *
          Ring.inverse (ell 2 (NeZero.ne 2) R) := by ring
    _ = ell 1 one_ne_zero R ^ 2 * Ring.inverse (ell 2 (NeZero.ne 2) R) := by rw [hmul]

/-- Quotient representation of the overpartition generating function
$\frac{(-X; X)_\infty}{(X; X)_\infty} = \ell_2 \ell_1^{-2}$. -/
theorem overpartitionQuot_eq_ell_quot [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero R) =
      ell 2 (NeZero.ne 2) R * Ring.inverse (ell 1 one_ne_zero R ^ 2) := by
  have hu1 := isUnit_ell 1 one_ne_zero R
  have hu1sq := (isUnit_ell 1 one_ne_zero R).pow 2
  have hadd : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * ell 1 one_ne_zero R =
      ell 2 (NeZero.ne 2) R := by
    rw [ell_one, ell_def 2]; exact tprod_one_add_succ_mul_pentagonalSeries
  have hmul : ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero R)) *
      ell 1 one_ne_zero R ^ 2 = ell 2 (NeZero.ne 2) R := by
    calc ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero R)) *
            ell 1 one_ne_zero R ^ 2
        = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * ell 1 one_ne_zero R) *
            (Ring.inverse (ell 1 one_ne_zero R) * ell 1 one_ne_zero R) := by ring
      _ = ell 2 (NeZero.ne 2) R := by rw [hadd, Ring.inverse_mul_cancel _ hu1, mul_one]
  calc (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero R)
      = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero R)) *
          (ell 1 one_ne_zero R ^ 2 * Ring.inverse (ell 1 one_ne_zero R ^ 2)) := by
          rw [Ring.mul_inverse_cancel _ hu1sq, mul_one]
    _ = (((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero R)) *
          ell 1 one_ne_zero R ^ 2) * Ring.inverse (ell 1 one_ne_zero R ^ 2) := by ring
    _ = ell 2 (NeZero.ne 2) R * Ring.inverse (ell 1 one_ne_zero R ^ 2) := by rw [hmul]

/-- Odd $q$-Pochhammer product $(X; X^2)_\infty = \ell_1 \ell_2^{-1}$. -/
theorem tprod_one_sub_odd_eq_ell_quot [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) =
      ell 1 one_ne_zero R * Ring.inverse (ell 2 (NeZero.ne 2) R) := by
  have hu2 := isUnit_ell 2 (NeZero.ne 2) R
  have h : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * ell 2 (NeZero.ne 2) R =
      ell 1 one_ne_zero R := by
    rw [ell_one, ell_def 2]; exact tprod_one_sub_odd_mul_expand_two
  calc (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)))
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * ell 2 (NeZero.ne 2) R) *
          Ring.inverse (ell 2 (NeZero.ne 2) R) := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hu2, mul_one]
    _ = ell 1 one_ne_zero R * Ring.inverse (ell 2 (NeZero.ne 2) R) := by rw [h]

/-- Odd positive $q$-Pochhammer product $(-X; X^2)_\infty = \ell_2^2 \ell_1^{-1} \ell_4^{-1}$. -/
theorem tprod_one_add_odd_eq_ell_quot [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) =
      ell 2 (NeZero.ne 2) R ^ 2 *
        Ring.inverse (ell 1 one_ne_zero R) * Ring.inverse (ell 4 (NeZero.ne 4) R) := by
  have hu1 := isUnit_ell 1 one_ne_zero R
  have hu4 := isUnit_ell 4 (NeZero.ne 4) R
  have h1 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * ell 4 (NeZero.ne 4) R =
      ell 2 (NeZero.ne 2) R := by
    rw [ell_def 4, ell_def 2, tprod_one_add_odd_mul_tprod_one_sub_odd]
    exact tprod_one_sub_four_add_two_mul_expand_four
  have h2 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * ell 2 (NeZero.ne 2) R =
      ell 1 one_ne_zero R := by
    rw [ell_one, ell_def 2]; exact tprod_one_sub_odd_mul_expand_two
  have hmul : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
      ell 1 one_ne_zero R * ell 4 (NeZero.ne 4) R = ell 2 (NeZero.ne 2) R ^ 2 := by
    calc (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
            ell 1 one_ne_zero R * ell 4 (NeZero.ne 4) R
        = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
            (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * ell 4 (NeZero.ne 4) R) *
            ell 2 (NeZero.ne 2) R := by rw [← h2]; ring
      _ = ell 2 (NeZero.ne 2) R ^ 2 := by rw [h1, sq]
  calc (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1)))
      = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          (ell 1 one_ne_zero R * Ring.inverse (ell 1 one_ne_zero R)) *
          (ell 4 (NeZero.ne 4) R * Ring.inverse (ell 4 (NeZero.ne 4) R)) := by
          rw [Ring.mul_inverse_cancel _ hu1, Ring.mul_inverse_cancel _ hu4, mul_one, mul_one]
    _ = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          ell 1 one_ne_zero R * ell 4 (NeZero.ne 4) R) *
          Ring.inverse (ell 1 one_ne_zero R) * Ring.inverse (ell 4 (NeZero.ne 4) R) := by ring
    _ = ell 2 (NeZero.ne 2) R ^ 2 *
          Ring.inverse (ell 1 one_ne_zero R) * Ring.inverse (ell 4 (NeZero.ne 4) R) := by rw [hmul]

end EllQuotients

/-! ### The Six Rogers–Ramanujan Type Generating Series (`gk`, `c1`, `c7`, `c10`, `c12`, `c14`) -/

section RRTISeries

/-- Generating series $G_k(q) = \frac{(-q; q)_\infty}{(q; q)_\infty} \varphi(q^k)$ (`\eqref{gk}`)
over `ℤ`. -/
noncomputable def gSeries (k : ℕ) (hk : k ≠ 0) : ℤ⟦X⟧ :=
  (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) *
    expand k hk (ramanujanPhi ℤ)

/-- Coefficient $g_k(n) = [q^n] G_k(q)$ (`\eqref{gk}`). -/
noncomputable def gCoeff (k : ℕ) (hk : k ≠ 0) (n : ℕ) : ℤ := (gSeries k hk).coeff n

lemma gCoeff_def (k : ℕ) (hk : k ≠ 0) (n : ℕ) : gCoeff k hk n = (gSeries k hk).coeff n := rfl

/-- Generating series $H(q) = \frac{(-q; q)_\infty}{(q; q)_\infty} (q^4, -q^4, -q^4; q^4)_\infty$
(`\eqref{c1}`) over `ℤ`. -/
noncomputable def hSeries : ℤ⟦X⟧ :=
  (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) *
    (ell 4 (NeZero.ne 4) ℤ * (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (4 * (n + 1)))) ^ 2)

/-- Coefficient $h(n) = [q^n] H(q)$ (`\eqref{c1}`). -/
noncomputable def hCoeff (n : ℕ) : ℤ := hSeries.coeff n

lemma hCoeff_def (n : ℕ) : hCoeff n = hSeries.coeff n := rfl

/-- Generating series $T(q) = \frac{(-q; q)_\infty}{(q; q)_\infty}
(q^{12}, q^3, q^9; q^{12})_\infty$ (`\eqref{c7}`) over `ℤ`. -/
noncomputable def tSeries : ℤ⟦X⟧ :=
  (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) *
    (ell 12 (NeZero.ne 12) ℤ *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 3))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 9))))

/-- Coefficient $t(n) = [q^n] T(q)$ (`\eqref{c7}`). -/
noncomputable def tCoeff (n : ℕ) : ℤ := tSeries.coeff n

lemma tCoeff_def (n : ℕ) : tCoeff n = tSeries.coeff n := rfl

/-- Generating series $M(q) = \frac{(-q; q)_\infty}{(q; q)_\infty} (q^6, q, q^5; q^6)_\infty$
(`\eqref{c10}`) over `ℤ`. -/
noncomputable def mSeries : ℤ⟦X⟧ :=
  (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (n + 1))) * Ring.inverse (ell 1 one_ne_zero ℤ) *
    (ell 6 (NeZero.ne 6) ℤ *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 1))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 5))))

/-- Coefficient $m(n) = [q^n] M(q)$ (`\eqref{c10}`). -/
noncomputable def mCoeff (n : ℕ) : ℤ := mSeries.coeff n

lemma mCoeff_def (n : ℕ) : mCoeff n = mSeries.coeff n := rfl

/-- Generating series $R(q) = \frac{(-q^2; q^2)_\infty}{(q^2; q^2)_\infty}
(q^6, -q, -q^5; q^6)_\infty$ (`\eqref{c12}`) over `ℤ`. -/
noncomputable def rSeries : ℤ⟦X⟧ :=
  (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
    (ell 6 (NeZero.ne 6) ℤ *
      (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 1))) *
      (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 5))))

/-- Coefficient $r(n) = [q^n] R(q)$ (`\eqref{c12}`). -/
noncomputable def rCoeff (n : ℕ) : ℤ := rSeries.coeff n

lemma rCoeff_def (n : ℕ) : rCoeff n = rSeries.coeff n := rfl

/-- Generating series $S(q) = \frac{(-q^2; q^2)_\infty}{(q^2; q^2)_\infty}
(q^6, -q^3, -q^3; q^6)_\infty$ (`\eqref{c14}`) over `ℤ`. -/
noncomputable def sSeries : ℤ⟦X⟧ :=
  (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
    (ell 6 (NeZero.ne 6) ℤ * (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) ^ 2)

/-- Coefficient $s(n) = [q^n] S(q)$ (`\eqref{c14}`). -/
noncomputable def sCoeff (n : ℕ) : ℤ := sSeries.coeff n

lemma sCoeff_def (n : ℕ) : sCoeff n = sSeries.coeff n := rfl

private lemma expand_ell_eq {k m r : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hkm : k * m = r)
    (R : Type*) [CommRing R] :
    expand k hk (ell m hm R) = ell r hr R := by
  rw [expand_ell hk hm R]; exact ell_congr (mul_ne_zero hk hm) hr hkm R

private lemma tprod_one_sub_six_add_three_eq :
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3))) =
      ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by
  have h := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_sub_odd_eq_ell_quot (R := ℤ))
  have hm : Multipliable fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * n + 1) := by
    refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
      fun _ i hi ↦ ?_).multipliable
    rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) ?_)
    have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega
  rw [expand_tprod hm, map_mul, expand_ringInverse (NeZero.ne 3) (isUnit_ell 2 (NeZero.ne 2) ℤ),
    expand_ell_eq (NeZero.ne 3) one_ne_zero (NeZero.ne 3) (by decide) ℤ,
    expand_ell_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) (by decide) ℤ] at h
  have h1 : (∏' n : ℕ, expand 3 (NeZero.ne 3) (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3)) := by
    congr 1; funext n; rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
  rwa [h1] at h

private lemma tprod_one_add_six_add_three_eq :
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) =
      ell 6 (NeZero.ne 6) ℤ ^ 2 *
        Ring.inverse (ell 3 (NeZero.ne 3) ℤ) * Ring.inverse (ell 12 (NeZero.ne 12) ℤ) := by
  have h := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_add_odd_eq_ell_quot (R := ℤ))
  have hm : Multipliable fun n : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (2 * n + 1) := by
    refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
      fun _ i hi ↦ ?_).multipliable
    rw [add_sub_cancel_left]; refine pow_dvd_pow (X : ℤ⟦X⟧) ?_
    have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega
  rw [expand_tprod hm, map_mul, map_mul, map_pow,
    expand_ringInverse (NeZero.ne 3) (isUnit_ell 1 one_ne_zero ℤ),
    expand_ringInverse (NeZero.ne 3) (isUnit_ell 4 (NeZero.ne 4) ℤ),
    expand_ell_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) (by decide) ℤ,
    expand_ell_eq (NeZero.ne 3) one_ne_zero (NeZero.ne 3) (by decide) ℤ,
    expand_ell_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) (by decide) ℤ] at h
  have h1 : (∏' n : ℕ, expand 3 (NeZero.ne 3) (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3)) := by
    congr 1; funext n; rw [map_add, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
  rwa [h1] at h

private lemma expand_two_overpartitionQuot_eq :
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) =
      ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) := by
  have h := congrArg (expand 2 (NeZero.ne 2)) (overpartitionQuot_eq_ell_quot (R := ℤ))
  have hm : Multipliable fun n : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (n + 1) := by
    refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
      fun _ i hi ↦ ?_).multipliable
    rw [add_sub_cancel_left]; refine pow_dvd_pow (X : ℤ⟦X⟧) ?_
    have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega
  rw [map_mul, map_mul, expand_tprod hm,
    expand_ringInverse (NeZero.ne 2) (isUnit_ell 1 one_ne_zero ℤ),
    expand_ringInverse (NeZero.ne 2) ((isUnit_ell 1 one_ne_zero ℤ).pow 2),
    map_pow,
    expand_ell_eq (NeZero.ne 2) one_ne_zero (NeZero.ne 2) (by decide) ℤ,
    expand_ell_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) (by decide) ℤ] at h
  have h1 : (∏' n : ℕ, expand 2 (NeZero.ne 2) (1 + (X : ℤ⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (n + 1))) := by
    congr 1; funext n; rw [map_add, map_one, map_pow, expand_X, ← pow_mul]
  rwa [h1] at h

/-- Simplified $\ell_m$-quotient form of $G_2(q)$ (`\eqref{e14}`):
$G_2(q) = \frac{\ell_4^5}{\ell_1^2 \ell_2 \ell_8^2}$. -/
theorem gSeries_two_eq_ell :
    gSeries 2 (NeZero.ne 2) = ell 4 (NeZero.ne 4) ℤ ^ 5 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
      Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) := by
  rw [gSeries, overpartitionQuot_eq_ell_quot, ramanujanPhi_eq_ell_quot,
    map_mul, map_mul, map_pow,
    expand_ringInverse (NeZero.ne 2) ((isUnit_ell 1 one_ne_zero ℤ).pow 2),
    expand_ringInverse (NeZero.ne 2) ((isUnit_ell 4 (NeZero.ne 4) ℤ).pow 2),
    map_pow, map_pow,
    expand_ell_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) (by decide) ℤ,
    expand_ell_eq (NeZero.ne 2) one_ne_zero (NeZero.ne 2) (by decide) ℤ,
    expand_ell_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) (by decide) ℤ]
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  calc ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
        (ell 4 (NeZero.ne 4) ℤ ^ 5 * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
          Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2))
      = ell 4 (NeZero.ne 4) ℤ ^ 5 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
          (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2)) *
          Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) := by ring
    _ = ell 4 (NeZero.ne 4) ℤ ^ 5 * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ) *
          Ring.inverse (ell 8 (NeZero.ne 8) ℤ ^ 2) := by rw [mul_ringInverse_sq hu2]

/-- Simplified $\ell_m$-quotient form of $H(q)$ (`\eqref{c2}`):
$H(q) = \frac{\ell_2 \ell_8^2}{\ell_1^2 \ell_4}$. -/
theorem hSeries_eq_ell :
    hSeries = ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ ^ 2 *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) := by
  have h4 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (4 * (n + 1)))) * ell 4 (NeZero.ne 4) ℤ =
      ell 8 (NeZero.ne 8) ℤ := by
    have h := congrArg (expand 4 (NeZero.ne 4))
      (tprod_one_add_succ_mul_pentagonalSeries (R := ℤ))
    have hm : Multipliable fun n : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (n + 1) := by
      refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun _ i hi ↦ ?_).multipliable
      rw [add_sub_cancel_left]; refine pow_dvd_pow (X : ℤ⟦X⟧) ?_
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega
    rw [map_mul, expand_tprod hm, ← ell_one ℤ,
      expand_ell_eq (NeZero.ne 4) one_ne_zero (NeZero.ne 4) (by decide) ℤ,
      expand_ell_eq (NeZero.ne 2) one_ne_zero (NeZero.ne 2) (by decide) ℤ,
      expand_ell_eq (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) (by decide) ℤ] at h
    have h1 : (∏' n : ℕ, expand 4 (NeZero.ne 4) (1 + (X : ℤ⟦X⟧) ^ (n + 1))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (4 * (n + 1))) := by
      congr 1; funext n; rw [map_add, map_one, map_pow, expand_X, ← pow_mul]
    rwa [h1] at h
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have h4' : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (4 * (n + 1)))) =
      ell 8 (NeZero.ne 8) ℤ * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) := by
    calc (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (4 * (n + 1))))
        = ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (4 * (n + 1)))) * ell 4 (NeZero.ne 4) ℤ) *
            Ring.inverse (ell 4 (NeZero.ne 4) ℤ) := by
            rw [mul_assoc, Ring.mul_inverse_cancel _ hu4, mul_one]
      _ = ell 8 (NeZero.ne 8) ℤ * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) := by rw [h4]
  rw [hSeries, overpartitionQuot_eq_ell_quot, h4']
  calc ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
        (ell 4 (NeZero.ne 4) ℤ *
          (ell 8 (NeZero.ne 8) ℤ * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) ^ 2)
      = ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
          (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ) := by ring
    _ = ell 2 (NeZero.ne 2) ℤ * ell 8 (NeZero.ne 8) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) := by
          rw [Ring.mul_inverse_cancel _ hu4, mul_one]

/-- Simplified $\ell_m$-quotient form of $T(q)$ (`\eqref{10}`):
$T(q) = \frac{\ell_2 \ell_3 \ell_{12}}{\ell_1^2 \ell_6}$. -/
theorem tSeries_eq_ell :
    tSeries = ell 2 (NeZero.ne 2) ℤ * ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
      Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by
  have hsplit : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 3))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 9))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3)) := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_sub_four_add_one_mul_three (R := ℤ))
    have hm1 : Multipliable fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (4 * n + 1) := by
      refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun _ i hi ↦ ?_).multipliable
      rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) ?_)
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega
    have hm3 : Multipliable fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (4 * n + 3) := by
      refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun _ i hi ↦ ?_).multipliable
      rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) ?_)
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega
    have hm : Multipliable fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * n + 1) := by
      refine (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
        fun _ i hi ↦ ?_).multipliable
      rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) ?_)
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega
    rw [map_mul, expand_tprod hm1, expand_tprod hm3, expand_tprod hm] at h
    have ha : (∏' n : ℕ, expand 3 (NeZero.ne 3) (1 - (X : ℤ⟦X⟧) ^ (4 * n + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 3)) := by
      congr 1; funext n; rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
    have hb : (∏' n : ℕ, expand 3 (NeZero.ne 3) (1 - (X : ℤ⟦X⟧) ^ (4 * n + 3))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 9)) := by
      congr 1; funext n; rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
    have hc : (∏' n : ℕ, expand 3 (NeZero.ne 3) (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3)) := by
      congr 1; funext n; rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
    rwa [ha, hb, hc] at h
  rw [tSeries, overpartitionQuot_eq_ell_quot, mul_assoc (ell 12 (NeZero.ne 12) ℤ),
    hsplit, tprod_one_sub_six_add_three_eq]
  ring

/-- Simplified $\ell_m$-quotient form of $M(q)$:
$M(q) = \frac{\ell_6^2}{\ell_1 \ell_3}$. -/
theorem mSeries_eq_ell :
    mSeries = ell 6 (NeZero.ne 6) ℤ ^ 2 *
      Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ) := by
  set P := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 1))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 5)))
  have hmod3 : P * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) := by
    have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
      (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * i + 1))
      (fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
    have ha : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (3 * n + 0) + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 1)) := by congr 1; funext n; congr 2; omega
    have hb : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (3 * n + 1) + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3)) := by congr 1; funext n; congr 2; omega
    have hc : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (3 * n + 2) + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 5)) := by congr 1; funext n; congr 2; omega
    rw [ha, hb, hc] at h
    calc P * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3)))
        = (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 1))) *
            (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3))) *
            (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 5))) := by dsimp [P]; ring
      _ = ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) := h.symm
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hu1 := isUnit_ell 1 one_ne_zero ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hprod : P = ell 1 one_ne_zero ℤ * ell 6 (NeZero.ne 6) ℤ *
      Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ) := by
    have hsub : P * ell 3 (NeZero.ne 3) ℤ =
        (P * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3)))) * ell 6 (NeZero.ne 6) ℤ := by
      rw [tprod_one_sub_six_add_three_eq]
      calc P * ell 3 (NeZero.ne 3) ℤ
          = P * ell 3 (NeZero.ne 3) ℤ *
              (Ring.inverse (ell 6 (NeZero.ne 6) ℤ) * ell 6 (NeZero.ne 6) ℤ) := by
              rw [Ring.inverse_mul_cancel _ hu6, mul_one]
        _ = (P * (ell 3 (NeZero.ne 3) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ))) *
              ell 6 (NeZero.ne 6) ℤ := by ring
    have hmul : P * ell 3 (NeZero.ne 3) ℤ =
        ell 1 one_ne_zero ℤ * ell 6 (NeZero.ne 6) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ) := by
      rw [hsub, hmod3, tprod_one_sub_odd_eq_ell_quot]; ring
    calc P = (P * ell 3 (NeZero.ne 3) ℤ) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ) := by
            rw [mul_assoc, Ring.mul_inverse_cancel _ hu3, mul_one]
      _ = ell 1 one_ne_zero ℤ * ell 6 (NeZero.ne 6) ℤ *
            Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ) := by
            rw [hmul]
  rw [mSeries, overpartitionQuot_eq_ell_quot, mul_assoc (ell 6 (NeZero.ne 6) ℤ)]
  change ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
      (ell 6 (NeZero.ne 6) ℤ * P) = _
  rw [hprod]
  calc ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) *
        (ell 6 (NeZero.ne 6) ℤ * (ell 1 one_ne_zero ℤ * ell 6 (NeZero.ne 6) ℤ *
          Ring.inverse (ell 2 (NeZero.ne 2) ℤ) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ)))
      = ell 6 (NeZero.ne 6) ℤ ^ 2 *
          (Ring.inverse (ell 1 one_ne_zero ℤ ^ 2) * ell 1 one_ne_zero ℤ) *
          (ell 2 (NeZero.ne 2) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ)) *
          Ring.inverse (ell 3 (NeZero.ne 3) ℤ) := by ring
    _ = ell 6 (NeZero.ne 6) ℤ ^ 2 *
          Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ) := by
          rw [ringInverse_sq_mul hu1, Ring.mul_inverse_cancel _ hu2, mul_one]

/-- Simplified $\ell_m$-quotient form of $R(q)$:
$R(q) = \frac{\ell_3 \ell_{12}}{\ell_1 \ell_6}$. -/
theorem rSeries_eq_ell :
    rSeries = ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
      Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by
  set P := (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 1))) *
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 5)))
  have hmod3 : P * (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1)) := by
    have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
      (g := fun i : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (2 * i + 1))
      (fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [add_sub_cancel_left]; exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)⟩)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
    have ha : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 0) + 1))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 1)) := by congr 1; funext n; congr 2; omega
    have hb : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 1) + 1))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3)) := by congr 1; funext n; congr 2; omega
    have hc : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 2) + 1))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 5)) := by congr 1; funext n; congr 2; omega
    rw [ha, hb, hc] at h
    calc P * (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3)))
        = (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 1))) *
            (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) *
            (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 5))) := by dsimp [P]; ring
      _ = ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1)) := h.symm
  have hu2 := isUnit_ell 2 (NeZero.ne 2) ℤ
  have hu4 := isUnit_ell 4 (NeZero.ne 4) ℤ
  have hu6 := isUnit_ell 6 (NeZero.ne 6) ℤ
  have hu3 := isUnit_ell 3 (NeZero.ne 3) ℤ
  have hu12 := isUnit_ell 12 (NeZero.ne 12) ℤ
  have hprod : P = ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
      Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
      Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2) := by
    have hadd : P * ell 6 (NeZero.ne 6) ℤ ^ 2 =
        (P * (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3)))) *
          ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ := by
      rw [tprod_one_add_six_add_three_eq]
      calc P * ell 6 (NeZero.ne 6) ℤ ^ 2
          = P * ell 6 (NeZero.ne 6) ℤ ^ 2 *
              (Ring.inverse (ell 3 (NeZero.ne 3) ℤ) * ell 3 (NeZero.ne 3) ℤ) *
              (Ring.inverse (ell 12 (NeZero.ne 12) ℤ) * ell 12 (NeZero.ne 12) ℤ) := by
              rw [Ring.inverse_mul_cancel _ hu3, Ring.inverse_mul_cancel _ hu12, mul_one, mul_one]
        _ = (P * (ell 6 (NeZero.ne 6) ℤ ^ 2 * Ring.inverse (ell 3 (NeZero.ne 3) ℤ) *
              Ring.inverse (ell 12 (NeZero.ne 12) ℤ))) *
              ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ := by ring
    have hmul : P * ell 6 (NeZero.ne 6) ℤ ^ 2 =
        ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
          Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) := by
      rw [hadd, hmod3, tprod_one_add_odd_eq_ell_quot]; ring
    calc P = (P * ell 6 (NeZero.ne 6) ℤ ^ 2) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2) := by
            rw [mul_assoc, Ring.mul_inverse_cancel _ (hu6.pow 2), mul_one]
      _ = ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
            Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
            Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2) := by rw [hmul]
  rw [rSeries, expand_two_overpartitionQuot_eq, mul_assoc (ell 6 (NeZero.ne 6) ℤ)]
  change ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
      (ell 6 (NeZero.ne 6) ℤ * P) = _
  rw [hprod]
  calc ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) *
        (ell 6 (NeZero.ne 6) ℤ * (ell 2 (NeZero.ne 2) ℤ ^ 2 * ell 3 (NeZero.ne 3) ℤ *
          ell 12 (NeZero.ne 12) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ) *
          Ring.inverse (ell 4 (NeZero.ne 4) ℤ) *
          Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2)))
      = ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ * Ring.inverse (ell 1 one_ne_zero ℤ) *
          (ell 6 (NeZero.ne 6) ℤ * Ring.inverse (ell 6 (NeZero.ne 6) ℤ ^ 2)) *
          (ell 4 (NeZero.ne 4) ℤ * Ring.inverse (ell 4 (NeZero.ne 4) ℤ)) *
          (Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * ell 2 (NeZero.ne 2) ℤ ^ 2) := by ring
    _ = ell 3 (NeZero.ne 3) ℤ * ell 12 (NeZero.ne 12) ℤ *
          Ring.inverse (ell 1 one_ne_zero ℤ) * Ring.inverse (ell 6 (NeZero.ne 6) ℤ) := by
          rw [mul_ringInverse_sq hu6, Ring.mul_inverse_cancel _ hu4,
            Ring.inverse_mul_cancel _ (hu2.pow 2), mul_one, mul_one]

/-- Simplified $\ell_m$-quotient form of $S(q)$:
$S(q) = \frac{\ell_4 \ell_6^5}{\ell_2^2 \ell_3^2 \ell_{12}^2}$. -/
theorem sSeries_eq_ell :
    sSeries = ell 4 (NeZero.ne 4) ℤ * ell 6 (NeZero.ne 6) ℤ ^ 5 *
      Ring.inverse (ell 2 (NeZero.ne 2) ℤ ^ 2) * Ring.inverse (ell 3 (NeZero.ne 3) ℤ ^ 2) *
      Ring.inverse (ell 12 (NeZero.ne 12) ℤ ^ 2) := by
  rw [sSeries, expand_two_overpartitionQuot_eq, tprod_one_add_six_add_three_eq,
    mul_pow, mul_pow, ← pow_mul,
    ← ringInverse_pow (isUnit_ell 3 (NeZero.ne 3) ℤ) 2,
    ← ringInverse_pow (isUnit_ell 12 (NeZero.ne 12) ℤ) 2]
  ring

end RRTISeries

/-! ### Coefficientwise Power Series Congruences Modulo $M$ -/

section SeriesCongMod

/-- Coefficientwise congruence $f \equiv g \pmod{M}$ in `ℤ⟦X⟧`. -/
def SeriesCongMod (M : ℤ) (f g : ℤ⟦X⟧) : Prop :=
  ∀ n : ℕ, f.coeff n ≡ g.coeff n [ZMOD M]

lemma seriesCongMod_def (M : ℤ) (f g : ℤ⟦X⟧) :
    SeriesCongMod M f g ↔ ∀ n : ℕ, f.coeff n ≡ g.coeff n [ZMOD M] := Iff.rfl

@[refl] theorem SeriesCongMod.refl (M : ℤ) (f : ℤ⟦X⟧) : SeriesCongMod M f f :=
  fun _ ↦ Int.ModEq.rfl

@[symm] theorem SeriesCongMod.symm {M : ℤ} {f g : ℤ⟦X⟧} (h : SeriesCongMod M f g) :
    SeriesCongMod M g f := fun n ↦ (h n).symm

@[trans] theorem SeriesCongMod.trans {M : ℤ} {f g h : ℤ⟦X⟧}
    (h1 : SeriesCongMod M f g) (h2 : SeriesCongMod M g h) : SeriesCongMod M f h :=
  fun n ↦ (h1 n).trans (h2 n)

theorem SeriesCongMod.of_dvd_sub {M : ℤ} {f g : ℤ⟦X⟧} (h : ∀ n, M ∣ f.coeff n - g.coeff n) :
    SeriesCongMod M f g := fun n ↦ (Int.modEq_iff_dvd.mpr (h n)).symm

theorem SeriesCongMod.of_series_dvd {M : ℤ} {f g : ℤ⟦X⟧} (h : C M ∣ f - g) :
    SeriesCongMod M f g := by
  rcases h with ⟨q, hq⟩; intro n; rw [Int.modEq_iff_dvd]
  have hn := congrArg (coeff n) hq; simp only [map_sub, coeff_C_mul] at hn
  exact ⟨-q.coeff n, by linarith⟩

theorem SeriesCongMod.add {M : ℤ} {f₁ f₂ g₁ g₂ : ℤ⟦X⟧}
    (h1 : SeriesCongMod M f₁ g₁) (h2 : SeriesCongMod M f₂ g₂) :
    SeriesCongMod M (f₁ + f₂) (g₁ + g₂) := fun n ↦ by simp only [map_add]; exact (h1 n).add (h2 n)

theorem SeriesCongMod.sub {M : ℤ} {f₁ f₂ g₁ g₂ : ℤ⟦X⟧}
    (h1 : SeriesCongMod M f₁ g₁) (h2 : SeriesCongMod M f₂ g₂) :
    SeriesCongMod M (f₁ - f₂) (g₁ - g₂) := fun n ↦ by simp only [map_sub]; exact (h1 n).sub (h2 n)

theorem SeriesCongMod.neg {M : ℤ} {f g : ℤ⟦X⟧} (h : SeriesCongMod M f g) :
    SeriesCongMod M (-f) (-g) := fun n ↦ by simp only [map_neg]; exact (h n).neg

theorem SeriesCongMod.C_mul {M : ℤ} (c : ℤ) {f g : ℤ⟦X⟧} (h : SeriesCongMod M f g) :
    SeriesCongMod M (C c * f) (C c * g) := fun n ↦ by
  simp only [coeff_C_mul]; exact Int.ModEq.mul_left c (h n)

theorem SeriesCongMod.smul {M : ℤ} (c : ℤ) {f g : ℤ⟦X⟧} (h : SeriesCongMod M f g) :
    SeriesCongMod M (c • f) (c • g) := fun n ↦ by
  change (c • f.coeff n) ≡ (c • g.coeff n) [ZMOD M]
  rw [zsmul_eq_mul, zsmul_eq_mul]
  exact Int.ModEq.mul_left c (h n)

theorem SeriesCongMod.mul {M : ℤ} {f₁ f₂ g₁ g₂ : ℤ⟦X⟧}
    (h1 : SeriesCongMod M f₁ g₁) (h2 : SeriesCongMod M f₂ g₂) :
    SeriesCongMod M (f₁ * f₂) (g₁ * g₂) := fun n ↦ by
  rw [Int.modEq_iff_dvd, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ ↦ ?_
  have hd1 := Int.modEq_iff_dvd.mp (h1 x.1)
  have hd2 := Int.modEq_iff_dvd.mp (h2 x.2)
  rw [show g₁.coeff x.1 * g₂.coeff x.2 - f₁.coeff x.1 * f₂.coeff x.2 =
      (g₁.coeff x.1 - f₁.coeff x.1) * g₂.coeff x.2 +
        f₁.coeff x.1 * (g₂.coeff x.2 - f₂.coeff x.2) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)

theorem SeriesCongMod.pow {M : ℤ} {f g : ℤ⟦X⟧} (h : SeriesCongMod M f g) (k : ℕ) :
    SeriesCongMod M (f ^ k) (g ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact SeriesCongMod.refl M 1
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem SeriesCongMod.X_pow_mul {M : ℤ} (k : ℕ) {f g : ℤ⟦X⟧} (h : SeriesCongMod M f g) :
    SeriesCongMod M (X ^ k * f) (X ^ k * g) :=
  (SeriesCongMod.refl M (X ^ k)).mul h

theorem SeriesCongMod.expand {M : ℤ} (k : ℕ) (hk : k ≠ 0) {f g : ℤ⟦X⟧}
    (h : SeriesCongMod M f g) : SeriesCongMod M (PowerSeries.expand k hk f)
      (PowerSeries.expand k hk g) := fun n ↦ by
  by_cases hkn : k ∣ n
  · obtain ⟨r, rfl⟩ := hkn; rw [coeff_expand_mul, coeff_expand_mul]; exact h r
  · rw [coeff_expand_of_not_dvd k hk _ hkn, coeff_expand_of_not_dvd k hk _ hkn]

theorem SeriesCongMod.dissect {M : ℤ} (m r : ℕ) {f g : ℤ⟦X⟧} (h : SeriesCongMod M f g) :
    SeriesCongMod M (PowerSeries.dissect m r f) (PowerSeries.dissect m r g) := fun n ↦ by
  rw [coeff_dissect, coeff_dissect]; exact h (m * n + r)

theorem SeriesCongMod.of_dvd_mod {M N : ℤ} (hMN : N ∣ M) {f g : ℤ⟦X⟧} (h : SeriesCongMod M f g) :
    SeriesCongMod N f g := fun n ↦ (h n).of_dvd hMN

theorem SeriesCongMod.mul_const_left {M c : ℤ} {f g : ℤ⟦X⟧}
    (h : SeriesCongMod M f g) : SeriesCongMod (c * M) (C c * f) (C c * g) := fun n ↦ by
  simp only [coeff_C_mul]; rw [Int.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h n); exact ⟨k, by linear_combination c * hk⟩

theorem SeriesCongMod.dissect_eq_zero_iff {M : ℤ} (m r : ℕ) (f : ℤ⟦X⟧) :
    SeriesCongMod M (PowerSeries.dissect m r f) 0 ↔ ∀ n : ℕ, f.coeff (m * n + r) ≡ 0 [ZMOD M] := by
  simp only [SeriesCongMod, coeff_dissect, map_zero]

end SeriesCongMod

end Papers.arxiv_2507_10020
