module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Xi Wang, "$p$-adic alternated Julia
   sets", arXiv:2507.02133, https://arxiv.org/abs/2507.02133v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Polynomial.PostcriticallyFinite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# $p$-adic Mandelbrot Sets and $p$-adic Filled Julia Sets

This module formalizes the $p$-adic polynomial parameter-space and dynamical-plane constructions
over the field $\mathbb{C}_p$ (`PadicComplex p`) of $p$-adic complex numbers, proved under
standard Lean axioms:

- The quadratic $p$-adic family $F_c(z) = z^2 + c$ (`padicQuadraticPoly`, `padicQuadraticMap`), its
  parameter locus $\mathcal{M}_p^2$ (`padicQuadraticMandelbrotSet`), the exact double-exponential
  escape norm $\|F_c^n(0)\|_p = \|c\|_p^{2^{n-1}}$ outside the closed unit disk, and the identity
  $\mathcal{M}_p^2 = \overline{B}(0, 1)$.
- The degree-$d$ depressed monic polynomial family
  $F_v(z) = z^d + c_1 z^{d-2} + c_2 z^{d-3} + \dots + c_{d-2} z + c_{d-1}$ (`depressedMonicPoly`)
  and the higher-degree $p$-adic Mandelbrot set $\mathcal{M}_p^d$ (`padicMandelbrotSet`) defined by
  boundedness of all critical orbits in $\mathbb{C}_p$.
- Silverman's polydisk theorem (`padicMandelbrotSet_eq_polydisk_of_lt`) establishing that for
  $2 \le n < p$, $\mathcal{M}_p^n$ equals the closed unit polydisk
  $\{v \in \mathbb{C}_p^{n-1} \mid \forall i,\, \|v_i\|_p \le 1\}$, together with the boundary
  counterexamples at $n = p$ for all odd primes $p \ge 3$ and the sharp characterization in the
  range $2 \le n \le p$ (`padicMandelbrotSet_eq_polydisk_iff_of_le`).
- Silverman's $2$-adic cubic example $F(z) = z^3 - \frac{3}{4}z - \frac{3}{4}$ (`exampleCubicParam`,
  `exampleCubicPoly`), verifying its critical points $\{\frac{1}{2}, -\frac{1}{2}\}$, bounded
  critical orbits, membership in $\mathcal{M}_2^3$, and $\|-3/4\|_2 = 4 > 1$, witnessing that
  $\mathcal{M}_2^3$ is not the closed unit polydisk.
- The $p$-adic filled Julia set $Q_p(F)$ (`padicFilledJuliaSet`) for $F : \mathbb{C}_p \to
  \mathbb{C}_p$, its complete invariance and iterate invariance for polynomial maps, and the closed
  unit disk characterization $Q_p(P) = \overline{B}(0, 1)$ for monic polynomials in
  $\mathcal{O}_{\mathbb{C}_p}[X]$ of degree at least $2$.

## Main declarations

- `Papers.arxiv_2507_02133.padicQuadraticPoly`, `Papers.arxiv_2507_02133.padicQuadraticMap`,
  `Papers.arxiv_2507_02133.padicQuadraticMandelbrotSet`,
  `Papers.arxiv_2507_02133.norm_iterate_padicQuadraticPoly_zero_of_one_lt`,
  `Papers.arxiv_2507_02133.padicQuadraticMandelbrotSet_eq_closedBall`.
- `Papers.arxiv_2507_02133.depressedMonicPoly`, `Papers.arxiv_2507_02133.padicMandelbrotSet`,
  `Papers.arxiv_2507_02133.padicMandelbrotSet_eq_polydisk_of_lt`,
  `Papers.arxiv_2507_02133.not_padicMandelbrotSet_eq_polydisk_three`,
  `Papers.arxiv_2507_02133.not_padicMandelbrotSet_eq_polydisk_self_of_three_le`,
  `Papers.arxiv_2507_02133.padicMandelbrotSet_eq_polydisk_iff_of_le`.
- `Papers.arxiv_2507_02133.exampleCubicParam`, `Papers.arxiv_2507_02133.exampleCubicPoly`,
  `Papers.arxiv_2507_02133.criticalPoints_exampleCubicPoly`,
  `Papers.arxiv_2507_02133.exampleCubicParam_mem_padicMandelbrotSet`,
  `Papers.arxiv_2507_02133.not_padicMandelbrotSet_eq_polydisk_two_three`.
- `Papers.arxiv_2507_02133.padicFilledJuliaSet`,
  `Papers.arxiv_2507_02133.preimage_padicFilledJuliaSet`,
  `Papers.arxiv_2507_02133.padicFilledJuliaSet_iterate_eval`,
  `Papers.arxiv_2507_02133.padicFilledJuliaSet_eval_eq_closedBall_of_monic_of_norm_coeff_le_one`,
  `Papers.arxiv_2507_02133.padicFilledJuliaSet_X_pow`.

## Source correspondence

Corresponds to Section 4 (`$p$-adic Mandelbrot sets and $p$-adic Julia sets`, lines 480–532) of
Rui-Xi Wang, *$p$-adic alternated Julia sets*, `arXiv:2507.02133v2` (`Review.tex`):

- Definition 4.1 ($\mathbb{C}_p = \widehat{\overline{\mathbb{Q}_p}}$): modeled directly via
  Mathlib's canonical `ℂ_[p]` (`PadicComplex p = UniformSpace.Completion (PadicAlgCl p)`).
- Definition 4.2: `padicQuadraticPoly`, `padicQuadraticMap`,
  `padicQuadraticMandelbrotSet`.
- Theorem 4.3 ($\mathcal{M}_p^2$ is the closed unit disk):
  `norm_iterate_padicQuadraticPoly_zero_of_one_lt`,
  `mem_padicQuadraticMandelbrotSet_iff_norm_le_one`,
  `padicQuadraticMandelbrotSet_eq_closedBall`.
- Definition 4.4 ($\mathcal{M}_p^d$ for depressed monic degree-$d$ polynomials):
  `depressedMonicPoly`, `padicMandelbrotSet`.
- Theorem 4.5 (`\label{thm:disk}`, Silverman's polydisk theorem):
  `padicMandelbrotSet_eq_polydisk_of_lt`, `not_padicMandelbrotSet_eq_polydisk_three`,
  `not_padicMandelbrotSet_eq_polydisk_self_of_three_le`,
  `padicMandelbrotSet_eq_polydisk_iff_of_le`.
- Subsection 4.1 Example ($F(z) = z^3 - \frac{3}{4}z - \frac{3}{4}$ over $\mathbb{C}_2$):
  `exampleCubicParam`, `exampleCubicPoly`, `criticalPoints_exampleCubicPoly`,
  `exampleCubicParam_mem_padicMandelbrotSet`, `norm_neg_three_div_four_two`,
  `not_padicMandelbrotSet_eq_polydisk_two_three`.
- Definition 4.6 ($p$-adic filled Julia set $Q_p(F)$): `padicFilledJuliaSet`,
  `preimage_padicFilledJuliaSet`, `padicFilledJuliaSet_iterate_eval`,
  `padicFilledJuliaSet_X_pow`.

## Formalization Notes

In `arXiv:2507.02133v2` (`Review.tex`, Theorem 4.5, line 512), the condition
for $\mathcal{M}_p^n$ to coincide with the closed unit polydisk
$\{(c_1, \dots, c_{n-1}) \in \mathbb{C}_p^{n-1} \mid |c_k|_p \le 1\}$ is stated as $p \ge n$,
whereas the cited theorem of Silverman (`[MR3113229, Theorem 1]`) requires strict inequality
$p > n$ (with $p = n = 2$ holding separately because quadratic depressed polynomials have no linear
term). At the boundary $n = p$ for every odd prime $p \ge 3$, the parameter vector corresponding to
$F_v(z) = z^p + z$ lies in the closed unit polydisk, yet $F_v'(z) = p z^{p-1} + 1$ has roots
$\gamma \in \mathbb{C}_p$ of norm $\|\gamma\|_p = p^{1/(p-1)} > 1$ whose orbits escape at rate
$\|\gamma\|_p^{p^m} \to \infty$ (`not_padicMandelbrotSet_eq_polydisk_three` for $p = n = 3$, and
`not_padicMandelbrotSet_eq_polydisk_self_of_three_le` for all primes $p \ge 3$). The repaired
statement for $2 \le n < p$ is proved in `padicMandelbrotSet_eq_polydisk_of_lt`, and the exact
characterization under $2 \le n \le p$ ($n < p \lor n = 2$) is proved in
`padicMandelbrotSet_eq_polydisk_iff_of_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_02133

open Polynomial

/-! ### Ultrametric, valuation, and algebraic-closure helpers on `ℂ_[p]` -/

section PadicHelpers

private lemma norm_p_padicComplex (p : ℕ) [Fact p.Prime] :
    ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have hcoe : ((p : ℚ_[p]) : ℂ_[p]) = (p : ℂ_[p]) := map_natCast (algebraMap ℚ_[p] ℂ_[p]) p
  rw [← hcoe, PadicComplex.norm_extends', Padic.norm_p]

private lemma norm_natCast_le_one_padicComplex (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ‖(k : ℂ_[p])‖ ≤ 1 := by
  have hcoe : (((k : ℤ) : ℚ_[p]) : ℂ_[p]) = (k : ℂ_[p]) := by simp
  rw [← hcoe, PadicComplex.norm_extends']
  exact Padic.norm_int_le_one (k : ℤ)

private lemma norm_natCast_lt_one_iff_dvd_padicComplex (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ‖(k : ℂ_[p])‖ < 1 ↔ p ∣ k := by
  have hcoe : ((k : ℚ_[p]) : ℂ_[p]) = (k : ℂ_[p]) := map_natCast (algebraMap ℚ_[p] ℂ_[p]) k
  rw [← hcoe, PadicComplex.norm_extends', Padic.norm_natCast_lt_one_iff]

private lemma norm_natCast_eq_one_of_not_dvd (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : ¬ p ∣ k) :
    ‖(k : ℂ_[p])‖ = 1 := by
  have hcoe : ((k : ℚ_[p]) : ℂ_[p]) = (k : ℂ_[p]) := map_natCast (algebraMap ℚ_[p] ℂ_[p]) k
  rw [← hcoe, PadicComplex.norm_extends', Padic.norm_natCast_eq_one_iff]
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hk

private lemma norm_add_eq_left_of_norm_lt {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]}
    (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left (le_of_lt h)]

private lemma not_isBounded_range_of_norm_ge_pow {p : ℕ} [Fact p.Prime] {f : ℕ → ℂ_[p]} {r : ℝ}
    (hr : 1 < r) (hf : ∀ m : ℕ, r ^ m ≤ ‖f m‖) :
    ¬ Bornology.IsBounded (Set.range f) := by
  intro hB
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ_[p])] at hB
  obtain ⟨C, hC⟩ := hB
  have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (r - 1) ≤ r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hrm : 1 ≤ r ^ m := one_le_pow₀ hr.le
      calc 1 + ((m + 1 : ℕ) : ℝ) * (r - 1)
          = (1 + (m : ℝ) * (r - 1)) + (r - 1) := by push_cast; ring
        _ ≤ r ^ m + (r - 1) * r ^ m := by nlinarith
        _ = r ^ (m + 1) := by rw [pow_succ]; ring
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (r - 1))
  have hgtC : C < r ^ m := by
    have hpos : 0 < r - 1 := sub_pos.mpr hr
    have hm' : C < (m : ℝ) * (r - 1) := (div_lt_iff₀ hpos).mp hm
    linarith [hbern m]
  have hfm : ‖f m‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self m)
  linarith [hf m]

private lemma exists_pow_eq_padicComplex (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m)
    (w : ℂ_[p]) : ∃ r : ℂ_[p], r ^ m = w := by
  have hdeg : (X ^ m - C w : (ℂ_[p])[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by omega : 0 < m)]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ m - C w : (ℂ_[p])[X]) hdeg
  refine ⟨r, sub_eq_zero.mp ?_⟩
  simpa [IsRoot.def] using hr

private lemma norm_eq_coe_val (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) :
    ‖x‖ = ((PadicComplex.valued p).v x : ℝ) := by
  rw [PadicComplex.norm_eq_norm p x, Valuation.norm_def]
  exact congrArg NNReal.toReal (Valuation.embedding_restrict (PadicComplex.valued p).v x)

private lemma norm_le_one_iff_val_le_one (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) :
    ‖x‖ ≤ 1 ↔ (PadicComplex.valued p).v x ≤ 1 := by
  rw [norm_eq_coe_val, NNReal.coe_le_one]

private lemma norm_lt_one_iff_val_lt_one (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) :
    ‖x‖ < 1 ↔ (PadicComplex.valued p).v x < 1 := by
  rw [norm_eq_coe_val, NNReal.coe_lt_one]

private lemma mem_padicComplexInt_iff_norm_le_one (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) :
    x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  change (PadicComplex.valued p).v x ≤ 1 ↔ ‖x‖ ≤ 1
  exact (norm_le_one_iff_val_le_one p x).symm

private lemma residue_padicComplexInt_eq_zero_iff_norm_lt_one (p : ℕ) [Fact p.Prime]
    (x : 𝓞_ℂ_[p]) : IsLocalRing.residue 𝓞_ℂ_[p] x = 0 ↔ ‖(x : ℂ_[p])‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    ValuationSubring.valuation_eq_one_iff]
  have hle : 𝓞_ℂ_[p].valuation x ≤ 1 := 𝓞_ℂ_[p].valuation_le_one x
  have hne : (¬ 𝓞_ℂ_[p].valuation x = 1) ↔ 𝓞_ℂ_[p].valuation x < 1 := hle.lt_iff_ne.symm
  rw [hne]
  have heq : (PadicComplex.valued p).v.IsEquiv 𝓞_ℂ_[p].valuation :=
    Valuation.isEquiv_valuation_valuationSubring _
  have hlt_iff : 𝓞_ℂ_[p].valuation x < 1 ↔ (PadicComplex.valued p).v (x : ℂ_[p]) < 1 := by
    rw [← not_le, ← not_le, ← map_one 𝓞_ℂ_[p].valuation, ← map_one (PadicComplex.valued p).v]
    exact not_congr (heq 1 (x : ℂ_[p])).symm
  rw [hlt_iff, ← norm_lt_one_iff_val_lt_one p (x : ℂ_[p])]

private lemma residue_natCast_ne_zero_of_lt (p : ℕ) [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k)
    (hkp : k < p) : (k : IsLocalRing.ResidueField 𝓞_ℂ_[p]) ≠ 0 := by
  rw [← map_natCast (IsLocalRing.residue 𝓞_ℂ_[p]) k, ne_eq,
    residue_padicComplexInt_eq_zero_iff_norm_lt_one]
  have hcoe : (((k : 𝓞_ℂ_[p]) : ℂ_[p])) = (k : ℂ_[p]) := Subring.coe_natCast _ k
  rw [hcoe, norm_natCast_lt_one_iff_dvd_padicComplex]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hkp

end PadicHelpers

/-! ### Quadratic $p$-adic family and the quadratic $p$-adic Mandelbrot set $\mathcal{M}_p^2$ -/

section QuadraticMandelbrot

/-- The quadratic polynomial $F_c(X) = X^2 + c \in \mathbb{C}_p[X]$ over $\mathbb{C}_p$. -/
def padicQuadraticPoly (p : ℕ) [Fact p.Prime] (c : ℂ_[p]) : (ℂ_[p])[X] :=
  X ^ 2 + C c

lemma padicQuadraticPoly_def (p : ℕ) [Fact p.Prime] (c : ℂ_[p]) :
    padicQuadraticPoly p c = X ^ 2 + C c := by rfl

@[simp, grind =]
lemma eval_padicQuadraticPoly (p : ℕ) [Fact p.Prime] (c z : ℂ_[p]) :
    (padicQuadraticPoly p c).eval z = z ^ 2 + c := by
  simp [padicQuadraticPoly]

/-- Every polynomial in the quadratic $p$-adic family $X^2 + c$ is monic. -/
lemma monic_padicQuadraticPoly (p : ℕ) [Fact p.Prime] (c : ℂ_[p]) :
    (padicQuadraticPoly p c).Monic :=
  monic_X_pow_add_C c (by decide)

@[simp]
lemma natDegree_padicQuadraticPoly (p : ℕ) [Fact p.Prime] (c : ℂ_[p]) :
    (padicQuadraticPoly p c).natDegree = 2 :=
  natDegree_X_pow_add_C (n := 2) (r := c)

/-- Over $\mathbb{C}_p$, the unique critical point of $X^2 + c$ is $0$. -/
@[simp]
lemma criticalPoints_padicQuadraticPoly (p : ℕ) [Fact p.Prime] (c : ℂ_[p]) :
    (padicQuadraticPoly p c).criticalPoints = {0} :=
  Polynomial.criticalPoints_X_sq_add_C c

/-- The quadratic $p$-adic map $F_c : \mathbb{C}_p \to \mathbb{C}_p$ given by $F_c(z) = z^2 + c$. -/
def padicQuadraticMap (p : ℕ) [Fact p.Prime] (c z : ℂ_[p]) : ℂ_[p] :=
  z ^ 2 + c

lemma padicQuadraticMap_def (p : ℕ) [Fact p.Prime] (c z : ℂ_[p]) :
    padicQuadraticMap p c z = z ^ 2 + c := by rfl

@[simp, grind =]
lemma padicQuadraticMap_apply (p : ℕ) [Fact p.Prime] (c z : ℂ_[p]) :
    padicQuadraticMap p c z = z ^ 2 + c := by rfl

/-- Evaluation of `padicQuadraticPoly p c` agrees with `padicQuadraticMap p c`. -/
lemma eval_padicQuadraticPoly_eq_padicQuadraticMap (p : ℕ) [Fact p.Prime] (c : ℂ_[p]) :
    (padicQuadraticPoly p c).eval = padicQuadraticMap p c := by
  ext z
  simp [padicQuadraticPoly, padicQuadraticMap]

/-- The quadratic $p$-adic Mandelbrot set $\mathcal{M}_p^2 \subseteq \mathbb{C}_p$, consisting of
parameters $c \in \mathbb{C}_p$ for which the forward orbit $\{F_c^n(0)\}_{n \in \mathbb{N}}$ of the
origin under $F_c(z) = z^2 + c$ is bounded in $\mathbb{C}_p$. -/
def padicQuadraticMandelbrotSet (p : ℕ) [Fact p.Prime] : Set ℂ_[p] :=
  {c : ℂ_[p] | Bornology.IsBounded (Set.range fun n : ℕ ↦ (padicQuadraticPoly p c).eval^[n] 0)}

lemma padicQuadraticMandelbrotSet_def (p : ℕ) [Fact p.Prime] :
    padicQuadraticMandelbrotSet p =
      {c : ℂ_[p] |
        Bornology.IsBounded (Set.range fun n : ℕ ↦ (padicQuadraticPoly p c).eval^[n] 0)} := by rfl

@[simp, grind =]
lemma mem_padicQuadraticMandelbrotSet_iff {p : ℕ} [Fact p.Prime] {c : ℂ_[p]} :
    c ∈ padicQuadraticMandelbrotSet p ↔
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (padicQuadraticPoly p c).eval^[n] 0) := by rfl

/-- If $\|c\|_p \le 1$ and $\|z\|_p \le 1$ in $\mathbb{C}_p$, every iterate of $z$ under
$F_c(w) = w^2 + c$ satisfies $\|F_c^n(z)\|_p \le 1$. -/
lemma norm_iterate_padicQuadraticPoly_le_one {p : ℕ} [Fact p.Prime] {c z : ℂ_[p]} (hc : ‖c‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖(padicQuadraticPoly p c).eval^[n] z‖ ≤ 1 := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [Function.iterate_succ_apply', eval_padicQuadraticPoly]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hc)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ih

/-- Double-exponential escape formula for the quadratic $p$-adic family: if $\|c\|_p > 1$ in
$\mathbb{C}_p$, then $\|F_c^n(0)\|_p = \|c\|_p^{2^{n-1}}$ for every $n \ge 1$. -/
theorem norm_iterate_padicQuadraticPoly_zero_of_one_lt {p : ℕ} [Fact p.Prime] {c : ℂ_[p]}
    (hc : 1 < ‖c‖) {n : ℕ} (hn : 1 ≤ n) :
    ‖(padicQuadraticPoly p c).eval^[n] 0‖ = ‖c‖ ^ (2 ^ (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hprev : ‖(padicQuadraticPoly p c).eval^[k + 1] 0‖ = ‖c‖ ^ (2 ^ k) := by
      simpa using ih hk1
    rw [Function.iterate_succ_apply', eval_padicQuadraticPoly]
    have hsq : ‖((padicQuadraticPoly p c).eval^[k + 1] 0) ^ 2‖ = ‖c‖ ^ (2 ^ (k + 1)) := by
      rw [norm_pow, hprev, ← pow_mul, pow_succ]
    have hlt : ‖c‖ < ‖((padicQuadraticPoly p c).eval^[k + 1] 0) ^ 2‖ := by
      rw [hsq]
      have hpow : 1 < 2 ^ (k + 1) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) hk1
      simpa using pow_lt_pow_right₀ hc hpow
    rw [norm_add_eq_left_of_norm_lt hlt, hsq]
    simp

/-- A parameter $c \in \mathbb{C}_p$ belongs to the quadratic $p$-adic Mandelbrot set
$\mathcal{M}_p^2$ if and only if $\|c\|_p \le 1$. -/
theorem mem_padicQuadraticMandelbrotSet_iff_norm_le_one {p : ℕ} [Fact p.Prime] {c : ℂ_[p]} :
    c ∈ padicQuadraticMandelbrotSet p ↔ ‖c‖ ≤ 1 := by
  constructor
  · intro hc
    rw [mem_padicQuadraticMandelbrotSet_iff] at hc
    by_contra! hgt
    have hunb : ¬ Bornology.IsBounded
        (Set.range fun k : ℕ ↦ (padicQuadraticPoly p c).eval^[k + 1] 0) := by
      refine not_isBounded_range_of_norm_ge_pow hgt fun k ↦ ?_
      rw [norm_iterate_padicQuadraticPoly_zero_of_one_lt hgt (by omega)]
      simp only [Nat.add_sub_cancel]
      exact pow_le_pow_right₀ hgt.le (Nat.lt_pow_self (by decide : 1 < 2)).le
    refine hunb (hc.subset ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨k + 1, rfl⟩
  · intro hc
    refine (Metric.isBounded_closedBall (x := (0 : ℂ_[p])) (r := 1)).subset ?_
    rintro _ ⟨n, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using
      norm_iterate_padicQuadraticPoly_le_one hc (by simp) n

/-- For every prime $p$, the quadratic $p$-adic Mandelbrot set $\mathcal{M}_p^2$ equals the closed
unit disk $\overline{B}(0, 1) \subseteq \mathbb{C}_p$. -/
theorem padicQuadraticMandelbrotSet_eq_closedBall (p : ℕ) [Fact p.Prime] :
    padicQuadraticMandelbrotSet p = Metric.closedBall (0 : ℂ_[p]) 1 := by
  ext c
  rw [mem_padicQuadraticMandelbrotSet_iff_norm_le_one, Metric.mem_closedBall, dist_zero_right]

end QuadraticMandelbrot

/-! ### Higher-degree depressed monic polynomials and $\mathcal{M}_p^d$ -/

section HigherDegreeMandelbrot

/-- The degree-$d$ depressed monic polynomial
$F_v(X) = X^d + \sum_{i=0}^{d-2} v_i X^{d - 2 - i} \in \mathbb{C}_p[X]$ associated to a parameter
vector $v \in \mathbb{C}_p^{d-1}$. -/
def depressedMonicPoly (p : ℕ) [Fact p.Prime] (d : ℕ)
    (v : Fin (d - 1) → ℂ_[p]) : (ℂ_[p])[X] :=
  X ^ d + ∑ i : Fin (d - 1), C (v i) * X ^ (d - 2 - i.1)

lemma depressedMonicPoly_def (p : ℕ) [Fact p.Prime] (d : ℕ) (v : Fin (d - 1) → ℂ_[p]) :
    depressedMonicPoly p d v = X ^ d + ∑ i : Fin (d - 1), C (v i) * X ^ (d - 2 - i.1) := by rfl

@[simp, grind =]
lemma eval_depressedMonicPoly (p : ℕ) [Fact p.Prime] (d : ℕ) (v : Fin (d - 1) → ℂ_[p])
    (z : ℂ_[p]) :
    (depressedMonicPoly p d v).eval z = z ^ d + ∑ i : Fin (d - 1), v i * z ^ (d - 2 - i.1) := by
  simp [depressedMonicPoly, eval_finsetSum]

/-- In degree $2$, `depressedMonicPoly p 2 v` coincides with `padicQuadraticPoly p (v 0)`. -/
lemma depressedMonicPoly_two (p : ℕ) [Fact p.Prime] (v : Fin 1 → ℂ_[p]) :
    depressedMonicPoly p 2 v = padicQuadraticPoly p (v 0) := by
  simp [depressedMonicPoly, padicQuadraticPoly]

/-- In degree $3$, `depressedMonicPoly p 3 v` equals $X^3 + v_0 X + v_1$. -/
lemma depressedMonicPoly_three (p : ℕ) [Fact p.Prime] (v : Fin 2 → ℂ_[p]) :
    depressedMonicPoly p 3 v = X ^ 3 + C (v 0) * X + C (v 1) := by
  rw [depressedMonicPoly, Fin.sum_univ_two]
  simp [add_assoc]

/-- For $k > d$, the $k$-th coefficient of `depressedMonicPoly p d v` vanishes. -/
lemma coeff_depressedMonicPoly_of_gt (p : ℕ) [Fact p.Prime] {d k : ℕ} (hk : d < k)
    (v : Fin (d - 1) → ℂ_[p]) : (depressedMonicPoly p d v).coeff k = 0 := by
  rw [depressedMonicPoly, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add,
    finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- For $d \ge 2$, the degree-$d$ coefficient of `depressedMonicPoly p d v` is $1$. -/
lemma coeff_depressedMonicPoly_self (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d - 1) → ℂ_[p]) : (depressedMonicPoly p d v).coeff d = 1 := by
  rw [depressedMonicPoly, coeff_add, coeff_X_pow_self, finsetSum_coeff]
  suffices ∑ i : Fin (d - 1), (C (v i) * X ^ (d - 2 - i.1)).coeff d = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- For $d \ge 2$, the $(d - 1)$-st coefficient of `depressedMonicPoly p d v` vanishes. -/
lemma coeff_depressedMonicPoly_sub_one (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d - 1) → ℂ_[p]) : (depressedMonicPoly p d v).coeff (d - 1) = 0 := by
  rw [depressedMonicPoly, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add,
    finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- For $d \ge 2$ and $k \le d - 2$, the $k$-th coefficient of `depressedMonicPoly p d v` is
$v_{d - 2 - k}$. -/
lemma coeff_depressedMonicPoly_of_le (p : ℕ) [Fact p.Prime] {d k : ℕ} (hd : 2 ≤ d)
    (hk : k ≤ d - 2) (v : Fin (d - 1) → ℂ_[p]) :
    (depressedMonicPoly p d v).coeff k = v ⟨d - 2 - k, by omega⟩ := by
  rw [depressedMonicPoly, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add,
    finsetSum_coeff, Finset.sum_eq_single ⟨d - 2 - k, by omega⟩]
  · simp only [coeff_C_mul, coeff_X_pow]
    rw [ite_eq_left (by omega), mul_one]
  · intro i _ hi
    have hne : k ≠ d - 2 - i.1 := by
      intro heq
      apply hi
      ext
      dsimp
      omega
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- For $d \ge 2$ and $i : \mathrm{Fin}(d - 1)$, the $(d - 2 - i)$-th coefficient of
`depressedMonicPoly p d v` equals $v_i$. -/
@[simp]
lemma coeff_depressedMonicPoly_sub_two_sub (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d - 1) → ℂ_[p]) (i : Fin (d - 1)) :
    (depressedMonicPoly p d v).coeff (d - 2 - i.1) = v i := by
  rw [coeff_depressedMonicPoly_of_le p hd (by omega) v]
  congr 1
  ext
  dsimp
  omega

/-- For $d \ge 2$, `depressedMonicPoly p d v` has natural degree $d$. -/
@[simp]
lemma natDegree_depressedMonicPoly (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d - 1) → ℂ_[p]) : (depressedMonicPoly p d v).natDegree = d := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
    coeff_depressedMonicPoly_of_gt p hk v) ?_
  exact le_natDegree_of_ne_zero (by rw [coeff_depressedMonicPoly_self p hd v]; exact one_ne_zero)

/-- For $d \ge 2$, `depressedMonicPoly p d v` is monic. -/
lemma monic_depressedMonicPoly (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d - 1) → ℂ_[p]) : (depressedMonicPoly p d v).Monic := by
  rw [Monic, leadingCoeff, natDegree_depressedMonicPoly p hd v,
    coeff_depressedMonicPoly_self p hd v]

/-- The degree-$d$ $p$-adic Mandelbrot set $\mathcal{M}_p^d \subseteq \mathbb{C}_p^{d-1}$, defined
as the set of parameter vectors $v \in \mathbb{C}_p^{d-1}$ for which every critical point
$\gamma \in \mathrm{Crit}(F_v)$ has a bounded forward orbit under $F_v$ in $\mathbb{C}_p$. -/
def padicMandelbrotSet (p : ℕ) [Fact p.Prime] (d : ℕ) : Set (Fin (d - 1) → ℂ_[p]) :=
  {v : Fin (d - 1) → ℂ_[p] |
    ∀ γ ∈ (depressedMonicPoly p d v).criticalPoints,
      Bornology.IsBounded (Set.range fun m : ℕ ↦ (depressedMonicPoly p d v).eval^[m] γ)}

lemma padicMandelbrotSet_def (p : ℕ) [Fact p.Prime] (d : ℕ) :
    padicMandelbrotSet p d =
      {v : Fin (d - 1) → ℂ_[p] |
        ∀ γ ∈ (depressedMonicPoly p d v).criticalPoints,
          Bornology.IsBounded
            (Set.range fun m : ℕ ↦ (depressedMonicPoly p d v).eval^[m] γ)} := by rfl

@[simp, grind =]
lemma mem_padicMandelbrotSet_iff {p : ℕ} [Fact p.Prime] {d : ℕ} {v : Fin (d - 1) → ℂ_[p]} :
    v ∈ padicMandelbrotSet p d ↔
      ∀ γ ∈ (depressedMonicPoly p d v).criticalPoints,
        Bornology.IsBounded (Set.range fun m : ℕ ↦ (depressedMonicPoly p d v).eval^[m] γ) := by
  rfl

/-- In degree $2$, a parameter vector $v : \mathrm{Fin}\,1 \to \mathbb{C}_p$ belongs to
$\mathcal{M}_p^2$ (`padicMandelbrotSet p 2`) if and only if $v_0 \in \mathcal{M}_p^2$
(`padicQuadraticMandelbrotSet p`). -/
lemma mem_padicMandelbrotSet_two_iff {p : ℕ} [Fact p.Prime] {v : Fin 1 → ℂ_[p]} :
    v ∈ padicMandelbrotSet p 2 ↔ v 0 ∈ padicQuadraticMandelbrotSet p := by
  simp [padicMandelbrotSet, depressedMonicPoly_two]

/-- For every prime $p$, the degree-$2$ $p$-adic Mandelbrot set `padicMandelbrotSet p 2` equals the
closed unit polydisk $\{v : \mathrm{Fin}\,1 \to \mathbb{C}_p \mid \forall i,\, \|v_i\|_p \le
1\}$. -/
theorem padicMandelbrotSet_two_eq_polydisk (p : ℕ) [Fact p.Prime] :
    padicMandelbrotSet p 2 = {v : Fin 1 → ℂ_[p] | ∀ i, ‖v i‖ ≤ 1} := by
  ext v
  rw [mem_padicMandelbrotSet_two_iff, mem_padicQuadraticMandelbrotSet_iff_norm_le_one]
  simp [Fin.forall_fin_one]

end HigherDegreeMandelbrot

/-! ### Escape estimates, Silverman's polydisk theorem, and boundary counterexamples -/

section PolydiskTheorem

/-- Single-step ultrametric escape identity for depressed monic polynomials: if $d \ge 2$,
$M \ge 1$, $\|v_i\|_p \le M^{i+2}$ for all $i$, and $\|z\|_p > M$, then
$\|F_v(z)\|_p = \|z\|_p^d$. -/
lemma norm_eval_depressedMonicPoly_eq_pow_of_lt {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    {v : Fin (d - 1) → ℂ_[p]} {M : ℝ} (hM : 1 ≤ M)
    (hv : ∀ i : Fin (d - 1), ‖v i‖ ≤ M ^ (i.1 + 2)) {z : ℂ_[p]} (hz : M < ‖z‖) :
    ‖(depressedMonicPoly p d v).eval z‖ = ‖z‖ ^ d := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hM_nonneg : 0 ≤ M := by linarith
  rw [eval_depressedMonicPoly]
  have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    fun j : Fin (d - 1) ↦ v j * z ^ (d - 2 - j.1)
  have hterm : ‖v i * z ^ (d - 2 - i.1)‖ < ‖z ^ d‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    have hpow_lt : M ^ (i.1 + 2) < ‖z‖ ^ (i.1 + 2) :=
      pow_lt_pow_left₀ hz hM_nonneg (by omega)
    have hz_pow_pos : 0 < ‖z‖ ^ (d - 2 - i.1) := pow_pos hz_pos _
    calc ‖v i‖ * ‖z‖ ^ (d - 2 - i.1)
        ≤ M ^ (i.1 + 2) * ‖z‖ ^ (d - 2 - i.1) :=
          mul_le_mul_of_nonneg_right (hv i) hz_pow_pos.le
      _ < ‖z‖ ^ (i.1 + 2) * ‖z‖ ^ (d - 2 - i.1) :=
          mul_lt_mul_of_pos_right hpow_lt hz_pow_pos
      _ = ‖z‖ ^ d := by
          rw [← pow_add]
          congr 1
          omega
  rw [norm_add_eq_left_of_norm_lt (hi.trans_lt hterm), norm_pow]

/-- Iterated ultrametric escape identity for depressed monic polynomials: if $d \ge 2$, $M \ge 1$,
$\|v_i\|_p \le M^{i+2}$ for all $i$, and $\|z\|_p > M$, then $\|F_v^m(z)\|_p = \|z\|_p^{d^m}$ for
every $m \in \mathbb{N}$. -/
theorem norm_iterate_depressedMonicPoly_eq_pow_of_lt {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    {v : Fin (d - 1) → ℂ_[p]} {M : ℝ} (hM : 1 ≤ M)
    (hv : ∀ i : Fin (d - 1), ‖v i‖ ≤ M ^ (i.1 + 2)) {z : ℂ_[p]} (hz : M < ‖z‖) (m : ℕ) :
    ‖(depressedMonicPoly p d v).eval^[m] z‖ = ‖z‖ ^ (d ^ m) := by
  have hz1 : 1 < ‖z‖ := lt_of_le_of_lt hM hz
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hgt : M < ‖(depressedMonicPoly p d v).eval^[m] z‖ := by
      rw [ih]
      have hdm : 1 ≤ d ^ m := Nat.one_le_pow m d (by omega)
      calc M < ‖z‖ ^ 1 := by simpa using hz
        _ ≤ ‖z‖ ^ (d ^ m) := pow_le_pow_right₀ hz1.le hdm
    rw [norm_eval_depressedMonicPoly_eq_pow_of_lt hd hM hv hgt, ih, ← pow_mul, pow_succ]

/-- Under the weighted coefficient bound $\|v_i\|_p \le M^{i+2}$ ($d \ge 2$, $M \ge 1$), every
point $z \in \mathbb{C}_p$ with $\|z\|_p > M$ has an unbounded forward orbit under $F_v$. -/
lemma not_isBounded_orbit_depressedMonicPoly_of_lt {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    {v : Fin (d - 1) → ℂ_[p]} {M : ℝ} (hM : 1 ≤ M)
    (hv : ∀ i : Fin (d - 1), ‖v i‖ ≤ M ^ (i.1 + 2)) {z : ℂ_[p]} (hz : M < ‖z‖) :
    ¬ Bornology.IsBounded (Set.range fun m : ℕ ↦ (depressedMonicPoly p d v).eval^[m] z) := by
  have hz1 : 1 < ‖z‖ := lt_of_le_of_lt hM hz
  refine not_isBounded_range_of_norm_ge_pow hz1 fun m ↦ ?_
  rw [norm_iterate_depressedMonicPoly_eq_pow_of_lt hd hM hv hz m]
  exact pow_le_pow_right₀ hz1.le (Nat.lt_pow_self (by omega : 1 < d)).le

private lemma coeff_X_sub_C_pow_pred {K : Type*} [Field K] (α : K) :
    ∀ m : ℕ, 1 ≤ m → ((X - C α) ^ m).coeff (m - 1) = -(m : K) * α := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have ihk : ((X - C α) ^ (k + 1)).coeff k = -((k + 1 : ℕ) : K) * α := by
      simpa using ih hk1
    have hpow : (X - C α) ^ (k + 2) = (X - C α) ^ (k + 1) * X - (X - C α) ^ (k + 1) * C α := by
      rw [pow_succ, mul_sub]
    have hmonic : ((X - C α) ^ (k + 1)).coeff (k + 1) = 1 := by
      have hm_monic : ((X - C α) ^ (k + 1)).Monic := (monic_X_sub_C α).pow (k + 1)
      have hdeg : ((X - C α) ^ (k + 1)).natDegree = k + 1 := by
        rw [(monic_X_sub_C α).natDegree_pow, natDegree_X_sub_C, mul_one]
      have hlc := hm_monic.leadingCoeff
      rwa [leadingCoeff, hdeg] at hlc
    simp only [Nat.add_sub_cancel]
    rw [hpow, coeff_sub, coeff_mul_X, coeff_mul_C, ihk, hmonic]
    push_cast
    ring

private lemma eq_X_sub_C_pow_of_derivative_splits_roots {K : Type*} [Field K] {n : ℕ}
    (hn : 2 ≤ n) (hchar : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : K) ≠ 0) {P : K[X]} (hmonic : P.Monic)
    (hdeg : P.natDegree = n) {L : Multiset K} (hcard : L.card = n - 1)
    (hderiv : P.derivative = C (n : K) * (L.map fun α ↦ X - C α).prod)
    (hroots : ∀ α ∈ L, P.eval α = 0) : ∃ α₀ : K, P = (X - C α₀) ^ n := by
  classical
  have hP_ne : P ≠ 0 := hmonic.ne_zero
  have hn_ne : (n : K) ≠ 0 := hchar n (by omega) le_rfl
  have hd_roots : P.derivative.roots = L := by
    rw [hderiv, roots_C_mul _ hn_ne, roots_multiset_prod_X_sub_C]
  let S : Finset K := L.toFinset
  have hS_nonempty : S.Nonempty := by
    have hL_ne : L ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard
      omega
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hL_ne
    exact ⟨α, Multiset.mem_toFinset.mpr hα⟩
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro α hαS
    rw [Multiset.mem_toFinset, mem_roots hP_ne]
    exact hroots α (Multiset.mem_toFinset.mp hαS)
  have hsum_le : ∑ α ∈ S, P.rootMultiplicity α ≤ n := by
    calc ∑ α ∈ S, P.rootMultiplicity α
        = ∑ α ∈ S, P.roots.count α := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [count_roots]
      _ ≤ ∑ α ∈ P.roots.toFinset, P.roots.count α :=
          Finset.sum_le_sum_of_subset hS_sub
      _ = P.roots.card := Multiset.toFinset_sum_count_eq P.roots
      _ ≤ P.natDegree := card_roots' P
      _ = n := hdeg
  have hmult : ∀ α ∈ S, P.rootMultiplicity α = L.count α + 1 := by
    intro α hαS
    have hαL : α ∈ L := Multiset.mem_toFinset.mp hαS
    have hroot : P.IsRoot α := hroots α hαL
    have hrm_pos : 1 ≤ P.rootMultiplicity α := (rootMultiplicity_pos hP_ne).mpr hroot
    have hrm_le : P.rootMultiplicity α ≤ n :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hαS).trans hsum_le
    have hrm_ne : (P.rootMultiplicity α : K) ≠ 0 :=
      hchar (P.rootMultiplicity α) hrm_pos hrm_le
    have hderiv_rm := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hroot
      (mem_nonZeroDivisors_of_ne_zero hrm_ne)
    have hcount : P.derivative.rootMultiplicity α = L.count α := by
      rw [← count_roots, hd_roots]
    omega
  have hsum_eq : ∑ α ∈ S, P.rootMultiplicity α = (n - 1) + S.card := by
    calc ∑ α ∈ S, P.rootMultiplicity α
        = ∑ α ∈ S, (L.count α + 1) := Finset.sum_congr rfl hmult
      _ = (∑ α ∈ S, L.count α) + S.card := by simp [Finset.sum_add_distrib]
      _ = L.card + S.card := by rw [Multiset.toFinset_sum_count_eq L]
      _ = (n - 1) + S.card := by rw [hcard]
  have hScard : S.card = 1 := by
    have hpos : 1 ≤ S.card := Finset.Nonempty.card_pos hS_nonempty
    omega
  obtain ⟨α₀, hS_eq⟩ := Finset.card_eq_one.mp hScard
  have hα₀_mem : α₀ ∈ S := by simp [hS_eq]
  have hcount_α₀ : L.count α₀ = n - 1 := by
    have hsumL : ∑ α ∈ S, L.count α = L.card := Multiset.toFinset_sum_count_eq L
    rw [hS_eq, Finset.sum_singleton, hcard] at hsumL
    exact hsumL
  have hrm_α₀ : P.rootMultiplicity α₀ = n := by
    have hm := hmult α₀ hα₀_mem
    omega
  obtain ⟨Q, hPQ⟩ := pow_rootMultiplicity_dvd P α₀
  rw [hrm_α₀] at hPQ
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, mul_zero] at hPQ
    exact hP_ne hPQ
  have hpow_ne : ((X - C α₀) ^ n : K[X]) ≠ 0 := ((monic_X_sub_C α₀).pow n).ne_zero
  have hpow_deg : ((X - C α₀) ^ n : K[X]).natDegree = n := by
    rw [(monic_X_sub_C α₀).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congr_arg natDegree hPQ
    rw [hdeg, natDegree_mul hpow_ne hQ_ne, hpow_deg] at hd
    omega
  have hQ_eq : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hQ_deg
  have hQ_one : Q = 1 := by
    have hlc := congr_arg leadingCoeff hPQ
    rw [hmonic.leadingCoeff, leadingCoeff_mul, ((monic_X_sub_C α₀).pow n).leadingCoeff, one_mul,
      hQ_eq, leadingCoeff_C] at hlc
    rw [hQ_eq, ← hlc, C_1]
  refine ⟨α₀, ?_⟩
  rw [hPQ, hQ_one, mul_one]

/-- Silverman's $p$-adic polydisk theorem: for every prime $p$ and degree $n$ satisfying
$2 \le n < p$, the $p$-adic Mandelbrot set $\mathcal{M}_p^n$ (`padicMandelbrotSet p n`) equals the
closed unit polydisk $\{v : \mathrm{Fin}(n - 1) \to \mathbb{C}_p \mid \forall i,\, \|v_i\|_p \le
1\}$. -/
theorem padicMandelbrotSet_eq_polydisk_of_lt {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hpn : n < p) :
    padicMandelbrotSet p n = {v : Fin (n - 1) → ℂ_[p] | ∀ i, ‖v i‖ ≤ 1} := by
  ext v
  simp only [mem_padicMandelbrotSet_iff, Set.mem_ofPred_eq]
  constructor
  · intro hv_mem
    by_contra! hex
    obtain ⟨j₀, hj₀⟩ := hex
    choose root hroot using fun i : Fin (n - 1) ↦
      exists_pow_eq_padicComplex p (by omega : 1 ≤ i.1 + 2) (v i)
    have huniv_ne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖root i‖) huniv_ne
    let a : ℂ_[p] := root i₀
    let M : ℝ := ‖a‖
    have hj₀_gt : 1 < ‖root j₀‖ := by
      by_contra! hle
      have hpow : ‖v j₀‖ ≤ 1 := by
        rw [← hroot j₀, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hle
      linarith
    have hM_gt : 1 < M := lt_of_lt_of_le hj₀_gt (hi₀ j₀ (Finset.mem_univ _))
    have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hv_bound : ∀ i : Fin (n - 1), ‖v i‖ ≤ M ^ (i.1 + 2) := by
      intro i
      rw [← hroot i, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hi₀ i (Finset.mem_univ _)) _
    have hcrit_le : ∀ γ ∈ (depressedMonicPoly p n v).criticalPoints,
        ‖γ‖ ≤ M ∧ ‖(depressedMonicPoly p n v).eval γ‖ ≤ M := by
      intro γ hγ
      have horb := hv_mem γ hγ
      refine ⟨?_, ?_⟩
      · by_contra! hgt
        exact not_isBounded_orbit_depressedMonicPoly_of_lt hn hM_gt.le hv_bound hgt horb
      · by_contra! hgt
        refine not_isBounded_orbit_depressedMonicPoly_of_lt hn hM_gt.le hv_bound hgt
          (horb.subset ?_)
        rintro _ ⟨m, rfl⟩
        exact ⟨m + 1, (Function.iterate_succ_apply _ m γ).symm⟩
    let b : Fin (n - 1) → ℂ_[p] := fun i ↦ v i / a ^ (i.1 + 2)
    let G : (ℂ_[p])[X] := depressedMonicPoly p n b
    have hb_norm : ∀ i : Fin (n - 1), ‖b i‖ ≤ 1 := by
      intro i
      have hpow_pos : 0 < M ^ (i.1 + 2) := pow_pos (by linarith) _
      rw [norm_div, norm_pow]
      exact (div_le_one hpow_pos).mpr (hv_bound i)
    have hb_i₀ : b i₀ = 1 := by
      dsimp only [b]
      rw [← hroot i₀]
      exact div_self (pow_ne_zero _ ha_ne)
    have hcomp : (depressedMonicPoly p n v).comp (C a * X) = C (a ^ n) * G := by
      dsimp only [G]
      rw [depressedMonicPoly, depressedMonicPoly, add_comp, X_pow_comp, sum_comp, mul_add,
        mul_pow, ← C_pow, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← mul_assoc, ← C_mul,
        ← C_mul]
      congr 2
      dsimp only [b]
      have hexp : n = (i.1 + 2) + (n - 2 - i.1) := by omega
      have hpow_ne : a ^ (i.1 + 2) ≠ 0 := pow_ne_zero _ ha_ne
      have hpow_n : a ^ n = a ^ (i.1 + 2) * a ^ (n - 2 - i.1) := by
        rw [← pow_add, ← hexp]
      rw [hpow_n]
      field_simp [hpow_ne]
    have hderiv_comp : ((depressedMonicPoly p n v).derivative.comp (C a * X)) * C a =
        C (a ^ n) * G.derivative := by
      have hd := congr_arg Polynomial.derivative hcomp
      rw [derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one,
        derivative_C_mul, mul_comm (C a)] at hd
      exact hd
    have hG_crit : ∀ β : ℂ_[p], G.derivative.eval β = 0 →
        ‖β‖ ≤ 1 ∧ ‖G.eval β‖ < 1 := by
      intro β hβ
      have heval_d := congr_arg (Polynomial.eval β) hderiv_comp
      simp only [eval_mul, eval_comp, eval_C, eval_X, hβ, mul_zero] at heval_d
      have hγ_crit : a * β ∈ (depressedMonicPoly p n v).criticalPoints := by
        rw [mem_criticalPoints]
        exact (mul_eq_zero.mp heval_d).resolve_right ha_ne
      obtain ⟨hγ1, hγ2⟩ := hcrit_le (a * β) hγ_crit
      have heval_G := congr_arg (Polynomial.eval β) hcomp
      simp only [eval_comp, eval_mul, eval_C, eval_X] at heval_G
      refine ⟨?_, ?_⟩
      · rw [norm_mul] at hγ1
        exact le_of_mul_le_mul_left (by simpa [M] using hγ1) (by linarith : 0 < M)
      · have hprod : M ^ n * ‖G.eval β‖ ≤ M := by
          have hn_eq : ‖a ^ n * G.eval β‖ = M ^ n * ‖G.eval β‖ := by rw [norm_mul, norm_pow]
          linarith [heval_G ▸ hγ2]
        have hMn : M < M ^ n := by simpa using pow_lt_pow_right₀ hM_gt (by omega : 1 < n)
        have hMn_pos : 0 < M ^ n := pow_pos (by linarith) _
        have hlt_mul : M ^ n * ‖G.eval β‖ < M ^ n * 1 := by linarith
        exact lt_of_mul_lt_mul_left hlt_mul hMn_pos.le
    have hG_deriv_deg : G.derivative.natDegree = n - 1 := by
      have hcoeff_top : G.derivative.coeff (n - 1) = (n : ℂ_[p]) := by
        have hn1 : n - 1 + 1 = n := by omega
        rw [coeff_derivative, hn1, coeff_depressedMonicPoly_self p hn b, one_mul]
        exact_mod_cast congrArg Nat.cast hn1
      refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
      · rw [coeff_derivative, coeff_depressedMonicPoly_of_gt p (by omega) b, zero_mul]
      · refine le_natDegree_of_ne_zero ?_
        rw [hcoeff_top]
        exact Nat.cast_ne_zero.mpr (by omega)
    have hG_deriv_lc : G.derivative.leadingCoeff = (n : ℂ_[p]) := by
      rw [leadingCoeff, hG_deriv_deg, coeff_derivative]
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1, coeff_depressedMonicPoly_self p hn b, one_mul]
      exact_mod_cast congrArg Nat.cast hn1
    have hG_splits : G.derivative.Splits := IsAlgClosed.splits G.derivative
    let M_roots : Multiset ℂ_[p] := G.derivative.roots
    have hG_deriv_ne : G.derivative ≠ 0 := by
      rw [← leadingCoeff_ne_zero, hG_deriv_lc]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hM_mem_int : ∀ β ∈ M_roots, β ∈ 𝓞_ℂ_[p] := by
      intro β hβ
      rw [mem_padicComplexInt_iff_norm_le_one]
      exact (hG_crit β ((mem_roots hG_deriv_ne).mp hβ)).1
    let b_int : Fin (n - 1) → 𝓞_ℂ_[p] := fun i ↦
      ⟨b i, (mem_padicComplexInt_iff_norm_le_one p (b i)).mpr (hb_norm i)⟩
    let G_int : (𝓞_ℂ_[p])[X] := X ^ n + ∑ i : Fin (n - 1), C (b_int i) * X ^ (n - 2 - i.1)
    let ι : 𝓞_ℂ_[p] →+* ℂ_[p] := (𝓞_ℂ_[p]).subtype
    have hG_map : G_int.map ι = G := by
      simp [G_int, G, depressedMonicPoly, Polynomial.map_sum, ι, b_int]
    let M_int : Multiset 𝓞_ℂ_[p] := M_roots.pmap (fun β hβ ↦ ⟨β, hβ⟩) hM_mem_int
    have hM_int_map : M_int.map ι = M_roots := by
      simp [M_int, Multiset.map_pmap, Multiset.pmap_eq_map, ι]
    have hG_int_deriv : G_int.derivative = C (n : 𝓞_ℂ_[p]) * (M_int.map fun y ↦ X - C y).prod := by
      refine Polynomial.map_injective ι Subtype.val_injective ?_
      rw [← derivative_map, hG_map, Polynomial.map_mul, Polynomial.map_C, map_natCast,
        Polynomial.map_multiset_prod, Multiset.map_map]
      have hlin : M_int.map (Polynomial.map ι ∘ fun y ↦ X - C y) = M_roots.map (X - C ·) := by
        rw [← hM_int_map, Multiset.map_map]
        congr 1
        ext y
        simp
      rw [hlin, ← hG_deriv_lc, ← hG_splits.eq_prod_roots]
    let ρ := IsLocalRing.residue 𝓞_ℂ_[p]
    let P_bar : (IsLocalRing.ResidueField 𝓞_ℂ_[p])[X] := G_int.map ρ
    let L_bar : Multiset (IsLocalRing.ResidueField 𝓞_ℂ_[p]) := M_int.map ρ
    have hP_bar_eq : P_bar =
        X ^ n + ∑ i : Fin (n - 1), C (ρ (b_int i)) * X ^ (n - 2 - i.1) := by
      simp [P_bar, G_int, Polynomial.map_sum]
    have hP_bar_gt : ∀ k : ℕ, n < k → P_bar.coeff k = 0 := by
      intro k hk
      rw [hP_bar_eq, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
    have hP_bar_self : P_bar.coeff n = 1 := by
      rw [hP_bar_eq, coeff_add, coeff_X_pow_self, finsetSum_coeff]
      suffices ∑ i : Fin (n - 1), (C (ρ (b_int i)) * X ^ (n - 2 - i.1)).coeff n = 0 by
        rw [this, add_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
    have hP_bar_deg : P_bar.natDegree = n := by
      refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hP_bar_gt) ?_
      exact le_natDegree_of_ne_zero (by rw [hP_bar_self]; exact one_ne_zero)
    have hP_bar_monic : P_bar.Monic := by
      rw [Monic, leadingCoeff, hP_bar_deg, hP_bar_self]
    have hL_bar_card : L_bar.card = n - 1 := by
      simp only [L_bar, M_int, Multiset.card_map, Multiset.card_pmap]
      rw [← hG_splits.natDegree_eq_card_roots, hG_deriv_deg]
    have hP_bar_deriv : P_bar.derivative = C (n : IsLocalRing.ResidueField 𝓞_ℂ_[p]) *
        (L_bar.map fun α ↦ X - C α).prod := by
      change (G_int.map ρ).derivative = _
      rw [derivative_map, hG_int_deriv, Polynomial.map_mul, Polynomial.map_C, map_natCast,
        Polynomial.map_multiset_prod, Multiset.map_map]
      congr 2
      dsimp only [L_bar]
      rw [Multiset.map_map]
      congr 1
      ext y
      simp
    have hP_bar_roots : ∀ α ∈ L_bar, P_bar.eval α = 0 := by
      intro α hα
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hα
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_pmap.mp hy
      change (G_int.map ρ).eval (ρ ⟨β, hM_mem_int β hβ⟩) = 0
      rw [eval_map, eval₂_hom, residue_padicComplexInt_eq_zero_iff_norm_lt_one]
      have hcoe_eval : ((G_int.eval ⟨β, hM_mem_int β hβ⟩ : 𝓞_ℂ_[p]) : ℂ_[p]) = G.eval β := by
        change ι (G_int.eval ⟨β, hM_mem_int β hβ⟩) = G.eval β
        rw [← eval₂_hom, eval₂_eq_eval_map, hG_map]
        rfl
      rw [hcoe_eval]
      exact (hG_crit β ((mem_roots hG_deriv_ne).mp hβ)).2
    have hchar : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : IsLocalRing.ResidueField 𝓞_ℂ_[p]) ≠ 0 :=
      fun k hk1 hkn ↦ residue_natCast_ne_zero_of_lt p hk1 (lt_of_le_of_lt hkn hpn)
    obtain ⟨α₀, hP_pow⟩ := eq_X_sub_C_pow_of_derivative_splits_roots hn hchar hP_bar_monic
      hP_bar_deg hL_bar_card hP_bar_deriv hP_bar_roots
    have hcoeff_sub1 : P_bar.coeff (n - 1) = 0 := by
      rw [hP_bar_eq, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
    have hα₀_zero : α₀ = 0 := by
      have hc := hcoeff_sub1
      rw [hP_pow, coeff_X_sub_C_pow_pred α₀ n (by omega), neg_mul, neg_eq_zero, mul_eq_zero] at hc
      exact hc.resolve_left (hchar n (by omega) le_rfl)
    rw [hα₀_zero, C_0, sub_zero] at hP_pow
    have hcoeff_i₀ : P_bar.coeff (n - 2 - i₀.1) = 1 := by
      rw [hP_bar_eq, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, finsetSum_coeff,
        Finset.sum_eq_single i₀]
      · have hb1 : b_int i₀ = 1 := Subtype.ext hb_i₀
        simp [hb1]
      · intro i _ hi
        have hne : n - 2 - i₀.1 ≠ n - 2 - i.1 := by
          intro heq
          apply hi
          ext
          omega
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hP_pow, coeff_X_pow, ite_eq_right (by omega)] at hcoeff_i₀
    exact zero_ne_one hcoeff_i₀
  · intro hv γ hγ
    have hnorm_eval : ∀ z : ℂ_[p], ‖z‖ ≤ 1 → ‖(depressedMonicPoly p n v).eval z‖ ≤ 1 := by
      intro z hz
      rw [eval_depressedMonicPoly]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hz
      · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
        rw [norm_mul, norm_pow]
        calc ‖v i‖ * ‖z‖ ^ (n - 2 - i.1)
            ≤ 1 * 1 := mul_le_mul (hv i) (pow_le_one₀ (norm_nonneg _) hz)
              (pow_nonneg (norm_nonneg _) _) zero_le_one
          _ = 1 := mul_one 1
    have hγ_norm : ‖γ‖ ≤ 1 := by
      by_contra! hgt
      have hγ_pos : 0 < ‖γ‖ := by linarith
      have hd_eq : (depressedMonicPoly p n v).derivative.eval γ =
          (n : ℂ_[p]) * γ ^ (n - 1) +
            ∑ i : Fin (n - 1), ((C (v i) * X ^ (n - 2 - i.1)).derivative).eval γ := by
        rw [depressedMonicPoly, map_add, derivative_X_pow, map_sum, eval_add, eval_mul, eval_C,
          eval_pow, eval_X, eval_finsetSum]
      have hlead_norm : ‖(n : ℂ_[p]) * γ ^ (n - 1)‖ = ‖γ‖ ^ (n - 1) := by
        rw [norm_mul, norm_natCast_eq_one_of_not_dvd p (Nat.not_dvd_of_pos_of_lt (by omega) hpn),
          one_mul, norm_pow]
      have huniv_ne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty huniv_ne
        fun j : Fin (n - 1) ↦ ((C (v j) * X ^ (n - 2 - j.1)).derivative).eval γ
      have hterm_lt : ‖((C (v i) * X ^ (n - 2 - i.1)).derivative).eval γ‖ <
          ‖(n : ℂ_[p]) * γ ^ (n - 1)‖ := by
        rw [hlead_norm]
        rcases Nat.eq_zero_or_pos (n - 2 - i.1) with hk0 | hk_pos
        · rw [hk0]
          simp only [pow_zero, mul_one, derivative_C, eval_zero, norm_zero]
          exact pow_pos hγ_pos _
        · rw [derivative_C_mul, derivative_X_pow, eval_mul, eval_mul, eval_C, eval_C,
            eval_pow, eval_X, norm_mul, norm_mul, norm_pow]
          have h1 : ‖v i‖ * ‖((n - 2 - i.1 : ℕ) : ℂ_[p])‖ ≤ 1 := by
            calc ‖v i‖ * ‖((n - 2 - i.1 : ℕ) : ℂ_[p])‖
                ≤ 1 * 1 := mul_le_mul (hv i) (norm_natCast_le_one_padicComplex p (n - 2 - i.1))
                  (norm_nonneg _) zero_le_one
              _ = 1 := mul_one 1
          calc ‖v i‖ * (‖((n - 2 - i.1 : ℕ) : ℂ_[p])‖ * ‖γ‖ ^ (n - 2 - i.1 - 1))
              = (‖v i‖ * ‖((n - 2 - i.1 : ℕ) : ℂ_[p])‖) * ‖γ‖ ^ (n - 2 - i.1 - 1) := by ring
            _ ≤ 1 * ‖γ‖ ^ (n - 2 - i.1 - 1) :=
                mul_le_mul_of_nonneg_right h1 (pow_nonneg hγ_pos.le _)
            _ = ‖γ‖ ^ (n - 2 - i.1 - 1) := one_mul _
            _ < ‖γ‖ ^ (n - 1) := pow_lt_pow_right₀ hgt (by omega)
      have hderiv_norm : ‖(depressedMonicPoly p n v).derivative.eval γ‖ = ‖γ‖ ^ (n - 1) := by
        rw [hd_eq, norm_add_eq_left_of_norm_lt (hi.trans_lt hterm_lt), hlead_norm]
      rw [mem_criticalPoints] at hγ
      rw [hγ, norm_zero] at hderiv_norm
      exact (pow_pos hγ_pos (n - 1)).ne hderiv_norm
    refine (Metric.isBounded_closedBall (x := (0 : ℂ_[p])) (r := 1)).subset ?_
    rintro _ ⟨m, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    induction m with
    | zero => simpa using hγ_norm
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hnorm_eval _ ih

/-- For every odd prime $p \ge 3$, the depressed degree-$p$ parameter vector corresponding to
$F_v(z) = z^p + z$ lies in the closed unit polydisk of $\mathbb{C}_p^{p-1}$ yet does not belong to
the $p$-adic Mandelbrot set $\mathcal{M}_p^p$. -/
theorem exists_mem_polydisk_and_notMem_padicMandelbrotSet_self {p : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) :
    ∃ v : Fin (p - 1) → ℂ_[p], (∀ i, ‖v i‖ ≤ 1) ∧ v ∉ padicMandelbrotSet p p := by
  let v : Fin (p - 1) → ℂ_[p] := fun i ↦ if i.1 = p - 3 then 1 else 0
  have hv_norm : ∀ i : Fin (p - 1), ‖v i‖ ≤ 1 := by
    intro i
    dsimp only [v]
    split_ifs <;> simp
  have hpoly : depressedMonicPoly p p v = X ^ p + X := by
    rw [depressedMonicPoly]
    congr 1
    rw [Finset.sum_eq_single ⟨p - 3, by omega⟩]
    · dsimp only [v]
      have hexp : p - 2 - (p - 3) = 1 := by omega
      simp [hexp]
    · intro i _ hi
      have hne : i.1 ≠ p - 3 := fun heq ↦ hi (Fin.ext heq)
      simp [v, hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  obtain ⟨γ, hγ_pow⟩ := exists_pow_eq_padicComplex p (by omega : 1 ≤ p - 1) (-(p : ℂ_[p])⁻¹)
  have hγ_crit : γ ∈ (depressedMonicPoly p p v).criticalPoints := by
    rw [mem_criticalPoints, hpoly, derivative_add, derivative_X_pow, derivative_X, eval_add,
      eval_mul, eval_C, eval_pow, eval_X, eval_one, hγ_pow]
    have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hp_ne]
  have hγ_gt : 1 < ‖γ‖ := by
    have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hpow_eq : ‖γ‖ ^ (p - 1) = (p : ℝ) := by
      rw [← norm_pow, hγ_pow, norm_neg, norm_inv, norm_p_padicComplex, inv_inv]
    by_contra! hle
    have hpow_le : ‖γ‖ ^ (p - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hle
    linarith
  refine ⟨v, hv_norm, fun hv_mem ↦ ?_⟩
  have hv_bound : ∀ i : Fin (p - 1), ‖v i‖ ≤ (1 : ℝ) ^ (i.1 + 2) := by
    intro i
    simpa using hv_norm i
  exact not_isBounded_orbit_depressedMonicPoly_of_lt (by omega : 2 ≤ p) le_rfl hv_bound hγ_gt
    (hv_mem γ hγ_crit)

/-- For every odd prime $p \ge 3$, the degree-$p$ $p$-adic Mandelbrot set $\mathcal{M}_p^p$ is not
equal to the closed unit polydisk $\{v : \mathrm{Fin}(p - 1) \to \mathbb{C}_p \mid \forall i,\,
\|v_i\|_p \le 1\}$. -/
theorem not_padicMandelbrotSet_eq_polydisk_self_of_three_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    padicMandelbrotSet p p ≠ {v : Fin (p - 1) → ℂ_[p] | ∀ i, ‖v i‖ ≤ 1} := by
  obtain ⟨v, hv_poly, hv_not⟩ := exists_mem_polydisk_and_notMem_padicMandelbrotSet_self hp3
  intro heq
  exact hv_not (heq ▸ hv_poly)

/-- The concrete $3$-adic cubic parameter vector $v = (1, 0) \in \mathbb{C}_3^2$, corresponding to
$F_v(z) = z^3 + z$, lies in the closed unit polydisk but outside $\mathcal{M}_3^3$. -/
def threeCounterexampleParam : Fin 2 → ℂ_[3] :=
  ![1, 0]

lemma threeCounterexampleParam_def : threeCounterexampleParam = ![1, 0] := by rfl

/-- Every coordinate of `threeCounterexampleParam` has $3$-adic norm at most $1$. -/
lemma threeCounterexampleParam_mem_polydisk :
    threeCounterexampleParam ∈ {v : Fin 2 → ℂ_[3] | ∀ i, ‖v i‖ ≤ 1} := by
  simp [threeCounterexampleParam, Fin.forall_fin_two]

/-- The parameter vector `threeCounterexampleParam` (`![1, 0]`) does not belong to
`padicMandelbrotSet 3 3`. -/
theorem threeCounterexampleParam_notMem_padicMandelbrotSet :
    threeCounterexampleParam ∉ padicMandelbrotSet 3 3 := by
  obtain ⟨γ, hγ_pow⟩ := exists_pow_eq_padicComplex 3 (by decide : 1 ≤ 2) (-(3 : ℂ_[3])⁻¹)
  have hpoly : depressedMonicPoly 3 3 threeCounterexampleParam = X ^ 3 + X := by
    rw [depressedMonicPoly_three, threeCounterexampleParam]
    simp
  have hγ_crit : γ ∈ (depressedMonicPoly 3 3 threeCounterexampleParam).criticalPoints := by
    rw [mem_criticalPoints, hpoly]
    simp only [derivative_add, derivative_X_pow, derivative_X, eval_add, eval_mul, eval_C,
      eval_pow, eval_X, eval_one]
    have hval : ((3 : ℕ) : ℂ_[3]) * γ ^ (3 - 1) + 1 = 0 := by
      change (3 : ℂ_[3]) * γ ^ 2 + 1 = 0
      rw [hγ_pow]
      norm_num
    exact hval
  have hγ_gt : (1 : ℝ) < ‖γ‖ := by
    have hsq : ‖γ‖ ^ 2 = 3 := by
      have h3 : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := norm_p_padicComplex 3
      rw [← norm_pow, hγ_pow, norm_neg, norm_inv, h3]
      norm_num
    by_contra! hle
    have h1 : ‖γ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hle
    linarith
  intro hv_mem
  have hv_bound : ∀ i : Fin 2, ‖threeCounterexampleParam i‖ ≤ (1 : ℝ) ^ (i.1 + 2) := by
    intro i
    simpa using threeCounterexampleParam_mem_polydisk i
  exact not_isBounded_orbit_depressedMonicPoly_of_lt (by decide : 2 ≤ 3) le_rfl hv_bound hγ_gt
    (hv_mem γ hγ_crit)

/-- At $p = n = 3$, the $3$-adic cubic Mandelbrot set `padicMandelbrotSet 3 3` does not equal the
closed unit polydisk in $\mathbb{C}_3^2$. -/
theorem not_padicMandelbrotSet_eq_polydisk_three :
    padicMandelbrotSet 3 3 ≠ {v : Fin 2 → ℂ_[3] | ∀ i, ‖v i‖ ≤ 1} := by
  intro heq
  exact threeCounterexampleParam_notMem_padicMandelbrotSet
    (heq ▸ threeCounterexampleParam_mem_polydisk)

/-- Non-vacuity witness for the hypothesis `Nat.Prime p ∧ 2 ≤ n ∧ n ≤ p`. -/
theorem exists_prime_and_two_le_le :
    ∃ (p n : ℕ), Nat.Prime p ∧ 2 ≤ n ∧ n ≤ p :=
  ⟨3, 3, by decide, by decide, by decide⟩

/-- The universally quantified statement claiming $\mathcal{M}_p^n$ equals the closed unit
polydisk for all primes $p$ and integers $2 \le n \le p$ is false. -/
theorem not_forall_le_padicMandelbrotSet_eq_polydisk :
    ¬ (∀ (p n : ℕ) [Fact p.Prime], 2 ≤ n → n ≤ p →
        padicMandelbrotSet p n = {v : Fin (n - 1) → ℂ_[p] | ∀ i, ‖v i‖ ≤ 1}) := by
  intro hall
  exact not_padicMandelbrotSet_eq_polydisk_three (hall 3 3 (by decide) (by decide))

/-- Sharp characterization in the range $2 \le n \le p$: for any prime $p$ and integer $n$ with
$2 \le n \le p$, the $p$-adic Mandelbrot set $\mathcal{M}_p^n$ equals the closed unit polydisk if
and only if $n < p$ or $n = 2$. -/
theorem padicMandelbrotSet_eq_polydisk_iff_of_le {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    (hnp : n ≤ p) :
    padicMandelbrotSet p n = {v : Fin (n - 1) → ℂ_[p] | ∀ i, ‖v i‖ ≤ 1} ↔ n < p ∨ n = 2 := by
  constructor
  · intro heq
    by_contra! hnot
    obtain ⟨hge, hne2⟩ := hnot
    have hnp_eq : n = p := by omega
    subst hnp_eq
    exact not_padicMandelbrotSet_eq_polydisk_self_of_three_le (by omega) heq
  · rintro (hlt | rfl)
    · exact padicMandelbrotSet_eq_polydisk_of_lt hn hlt
    · exact padicMandelbrotSet_two_eq_polydisk p

end PolydiskTheorem

/-! ### Cubic $2$-adic example $F(z) = z^3 - \frac{3}{4}z - \frac{3}{4}$ over $\mathbb{C}_2$ -/

section CubicTwoAdicExample

/-- The $2$-adic cubic parameter vector $v = (-3/4, -3/4) \in \mathbb{C}_2^2$. -/
def exampleCubicParam : Fin 2 → ℂ_[2] :=
  ![-3 / 4, -3 / 4]

lemma exampleCubicParam_def : exampleCubicParam = ![-3 / 4, -3 / 4] := by rfl

@[simp]
lemma exampleCubicParam_zero : exampleCubicParam 0 = -3 / 4 := by rfl

@[simp]
lemma exampleCubicParam_one : exampleCubicParam 1 = -3 / 4 := by rfl

/-- The $2$-adic depressed cubic polynomial $F(X) = X^3 - \frac{3}{4}X - \frac{3}{4} \in
\mathbb{C}_2[X]$. -/
def exampleCubicPoly : (ℂ_[2])[X] :=
  depressedMonicPoly 2 3 exampleCubicParam

lemma exampleCubicPoly_def : exampleCubicPoly = depressedMonicPoly 2 3 exampleCubicParam := by rfl

/-- Explicit polynomial expansion of `exampleCubicPoly`. -/
lemma exampleCubicPoly_eq :
    exampleCubicPoly = X ^ 3 - C (3 / 4 : ℂ_[2]) * X - C (3 / 4 : ℂ_[2]) := by
  rw [exampleCubicPoly, depressedMonicPoly_three, exampleCubicParam_zero, exampleCubicParam_one]
  have hneg : (-3 / 4 : ℂ_[2]) = -(3 / 4 : ℂ_[2]) := by ring
  rw [hneg, map_neg]
  ring

@[simp, grind =]
lemma eval_exampleCubicPoly (z : ℂ_[2]) :
    exampleCubicPoly.eval z = z ^ 3 - 3 / 4 * z - 3 / 4 := by
  rw [exampleCubicPoly_eq]
  simp

/-- The critical points of $F(z) = z^3 - \frac{3}{4}z - \frac{3}{4}$ in $\mathbb{C}_2$ are
$\frac{1}{2}$ and $-\frac{1}{2}$. -/
theorem criticalPoints_exampleCubicPoly :
    exampleCubicPoly.criticalPoints = {1 / 2, -1 / 2} := by
  ext z
  rw [mem_criticalPoints, exampleCubicPoly_eq]
  simp only [derivative_sub, derivative_X_pow, derivative_C_mul, derivative_X, mul_one,
    derivative_C, sub_zero, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hfac : ((3 : ℕ) : ℂ_[2]) * z ^ (3 - 1) - 3 / 4 = 3 * (z - 1 / 2) * (z + 1 / 2) := by
    push_cast
    ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  have h3 : (3 : ℂ_[2]) ≠ 0 := by norm_num
  simp only [h3, false_or, sub_eq_zero]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · refine Or.inr ?_
      linear_combination h
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      ring

/-- Evaluating $F(z) = z^3 - \frac{3}{4}z - \frac{3}{4}$ at $\frac{1}{2}$ gives $-1$. -/
lemma eval_exampleCubicPoly_half : exampleCubicPoly.eval (1 / 2) = -1 := by
  rw [eval_exampleCubicPoly]
  norm_num

/-- $-1$ is a fixed point of $F(z) = z^3 - \frac{3}{4}z - \frac{3}{4}$. -/
lemma eval_exampleCubicPoly_neg_one : exampleCubicPoly.eval (-1) = -1 := by
  rw [eval_exampleCubicPoly]
  norm_num

/-- Every iterate of $\frac{1}{2}$ under $F(z) = z^3 - \frac{3}{4}z - \frac{3}{4}$ equals
$\frac{1}{2}$ at $m = 0$ and $-1$ for $m \ge 1$. -/
lemma iterate_eval_exampleCubicPoly_half (m : ℕ) :
    exampleCubicPoly.eval^[m] (1 / 2) = if m = 0 then 1 / 2 else -1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases eq_or_ne m 0 with rfl | hm
    · rw [ite_eq_left rfl, eval_exampleCubicPoly_half, ite_eq_right (Nat.succ_ne_zero 0)]
    · rw [ite_eq_right hm, eval_exampleCubicPoly_neg_one, ite_eq_right (Nat.succ_ne_zero m)]

/-- $-\frac{1}{2}$ is a fixed point of $F(z) = z^3 - \frac{3}{4}z - \frac{3}{4}$. -/
lemma eval_exampleCubicPoly_neg_half : exampleCubicPoly.eval (-1 / 2) = -1 / 2 := by
  rw [eval_exampleCubicPoly]
  norm_num

/-- $-\frac{1}{2}$ is a fixed point of $F(z) = z^3 - \frac{3}{4}z - \frac{3}{4}$, so all of its
iterates equal $-\frac{1}{2}$. -/
lemma iterate_eval_exampleCubicPoly_neg_half (m : ℕ) :
    exampleCubicPoly.eval^[m] (-1 / 2) = -1 / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, eval_exampleCubicPoly_neg_half]

/-- The cubic parameter $(-3/4, -3/4)$ belongs to the $2$-adic Mandelbrot set $\mathcal{M}_2^3$. -/
theorem exampleCubicParam_mem_padicMandelbrotSet :
    exampleCubicParam ∈ padicMandelbrotSet 2 3 := by
  rw [mem_padicMandelbrotSet_iff, ← exampleCubicPoly_def, criticalPoints_exampleCubicPoly]
  intro γ hγ
  rcases hγ with rfl | rfl
  · refine (({1 / 2, -1} : Set ℂ_[2]).toFinite.isBounded).subset ?_
    rintro _ ⟨m, rfl⟩
    dsimp only
    rw [iterate_eval_exampleCubicPoly_half]
    split_ifs <;> simp
  · refine (({-1 / 2} : Set ℂ_[2]).toFinite.isBounded).subset ?_
    rintro _ ⟨m, rfl⟩
    dsimp only
    rw [iterate_eval_exampleCubicPoly_neg_half]
    exact Set.mem_singleton _

/-- In $\mathbb{C}_2$, the $2$-adic norm of $\frac{3}{4}$ equals $4$. -/
lemma norm_three_div_four_two : ‖(3 / 4 : ℂ_[2])‖ = 4 := by
  have h3 : ‖(3 : ℂ_[2])‖ = 1 := by
    simpa using norm_natCast_eq_one_of_not_dvd 2 (k := 3) (by decide)
  have h4 : (4 : ℂ_[2]) = (2 : ℂ_[2]) ^ 2 := by norm_num
  have h2 : ‖(2 : ℂ_[2])‖ = (2 : ℝ)⁻¹ := norm_p_padicComplex 2
  rw [norm_div, h3, h4, norm_pow, h2]
  norm_num

/-- In $\mathbb{C}_2$, the $2$-adic norm of $-\frac{3}{4}$ equals $4$. -/
lemma norm_neg_three_div_four_two : ‖(-3 / 4 : ℂ_[2])‖ = 4 := by
  have hneg : (-3 / 4 : ℂ_[2]) = -(3 / 4 : ℂ_[2]) := by ring
  rw [hneg, norm_neg, norm_three_div_four_two]

/-- The cubic parameter $(-3/4, -3/4)$ lies outside the closed unit polydisk in $\mathbb{C}_2^2$. -/
lemma exampleCubicParam_notMem_polydisk :
    exampleCubicParam ∉ {v : Fin 2 → ℂ_[2] | ∀ i, ‖v i‖ ≤ 1} := by
  intro hv
  have h0 := hv 0
  rw [exampleCubicParam_zero, norm_neg_three_div_four_two] at h0
  linarith

/-- For $p = 2 < 3 = d$, the $2$-adic cubic Mandelbrot set $\mathcal{M}_2^3$ does not equal the
closed unit polydisk in $\mathbb{C}_2^2$. -/
theorem not_padicMandelbrotSet_eq_polydisk_two_three :
    padicMandelbrotSet 2 3 ≠ {v : Fin 2 → ℂ_[2] | ∀ i, ‖v i‖ ≤ 1} := by
  intro heq
  exact exampleCubicParam_notMem_polydisk (heq ▸ exampleCubicParam_mem_padicMandelbrotSet)

end CubicTwoAdicExample

/-! ### $p$-adic filled Julia sets $Q_p(F)$ -/

section PadicFilledJuliaSet

/-- The $p$-adic filled Julia set $Q_p(F) \subseteq \mathbb{C}_p$ of a map $F : \mathbb{C}_p \to
\mathbb{C}_p$, consisting of all starting points $z \in \mathbb{C}_p$ whose forward orbit
$\{F^n(z)\}_{n \in \mathbb{N}}$ is bounded in $\mathbb{C}_p$. -/
def padicFilledJuliaSet (p : ℕ) [Fact p.Prime] (F : ℂ_[p] → ℂ_[p]) : Set ℂ_[p] :=
  {z : ℂ_[p] | Bornology.IsBounded (Set.range fun n : ℕ ↦ F^[n] z)}

lemma padicFilledJuliaSet_def (p : ℕ) [Fact p.Prime] (F : ℂ_[p] → ℂ_[p]) :
    padicFilledJuliaSet p F =
      {z : ℂ_[p] | Bornology.IsBounded (Set.range fun n : ℕ ↦ F^[n] z)} := by rfl

@[simp, grind =]
lemma mem_padicFilledJuliaSet_iff {p : ℕ} [Fact p.Prime] {F : ℂ_[p] → ℂ_[p]} {z : ℂ_[p]} :
    z ∈ padicFilledJuliaSet p F ↔ Bornology.IsBounded (Set.range fun n : ℕ ↦ F^[n] z) := by rfl

/-- A parameter $c \in \mathbb{C}_p$ belongs to $\mathcal{M}_p^2$ if and only if $0$ belongs to the
$p$-adic filled Julia set $Q_p(F_c)$. -/
lemma mem_padicQuadraticMandelbrotSet_iff_zero_mem_padicFilledJuliaSet {p : ℕ} [Fact p.Prime]
    {c : ℂ_[p]} :
    c ∈ padicQuadraticMandelbrotSet p ↔
      (0 : ℂ_[p]) ∈ padicFilledJuliaSet p (padicQuadraticPoly p c).eval := by rfl

/-- A parameter vector $v \in \mathbb{C}_p^{d-1}$ belongs to $\mathcal{M}_p^d$ if and only if all
critical points of $F_v$ lie in the $p$-adic filled Julia set $Q_p(F_v)$. -/
lemma mem_padicMandelbrotSet_iff_criticalPoints_subset_padicFilledJuliaSet {p d : ℕ} [Fact p.Prime]
    {v : Fin (d - 1) → ℂ_[p]} :
    v ∈ padicMandelbrotSet p d ↔
      (depressedMonicPoly p d v).criticalPoints ⊆
        padicFilledJuliaSet p (depressedMonicPoly p d v).eval := by rfl

/-- Complete invariance of the $p$-adic filled Julia set: $F^{-1}(Q_p(F)) = Q_p(F)$ for every map
$F : \mathbb{C}_p \to \mathbb{C}_p$. -/
@[simp]
theorem preimage_padicFilledJuliaSet (p : ℕ) [Fact p.Prime] (F : ℂ_[p] → ℂ_[p]) :
    F ⁻¹' padicFilledJuliaSet p F = padicFilledJuliaSet p F := by
  ext z
  simp only [Set.mem_preimage, mem_padicFilledJuliaSet_iff]
  have hunion : (Set.range fun n : ℕ ↦ F^[n] z) =
      {z} ∪ Set.range fun n : ℕ ↦ F^[n] (F z) := by
    ext w
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      rcases n with _ | n
      · exact Or.inl rfl
      · exact Or.inr ⟨n, (Function.iterate_succ_apply F n z).symm⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨n + 1, Function.iterate_succ_apply F n z⟩
  rw [hunion, Bornology.isBounded_union]
  simp [Bornology.isBounded_singleton]

/-- Forward invariance of the $p$-adic filled Julia set $Q_p(F)$ under $F$. -/
lemma mapsTo_padicFilledJuliaSet (p : ℕ) [Fact p.Prime] (F : ℂ_[p] → ℂ_[p]) :
    Set.MapsTo F (padicFilledJuliaSet p F) (padicFilledJuliaSet p F) := by
  intro z hz
  rw [← Set.mem_preimage, preimage_padicFilledJuliaSet]
  exact hz

/-- Polynomial evaluation over $\mathbb{C}_p$ maps bounded subsets to bounded subsets. -/
lemma isBounded_image_eval (p : ℕ) [Fact p.Prime] (P : (ℂ_[p])[X]) {S : Set ℂ_[p]}
    (hS : Bornology.IsBounded S) : Bornology.IsBounded (P.eval '' S) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ_[p])] at hS ⊢
  obtain ⟨R₀, hR₀⟩ := hS
  let R : ℝ := max R₀ 1
  have hR_ge1 : 1 ≤ R := le_max_right R₀ 1
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * R ^ i, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hzR : ‖z‖ ≤ R := (le_trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz) (le_max_left R₀ 1))
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzR i) (norm_nonneg _)

/-- Iterate invariance of the $p$-adic filled Julia set: if $F : \mathbb{C}_p \to \mathbb{C}_p$
maps bounded sets to bounded sets and $m \ge 1$, then $Q_p(F^m) = Q_p(F)$. -/
theorem padicFilledJuliaSet_iterate_of_mapsBounded (p : ℕ) [Fact p.Prime] {F : ℂ_[p] → ℂ_[p]}
    (hF : ∀ S : Set ℂ_[p], Bornology.IsBounded S → Bornology.IsBounded (F '' S)) {m : ℕ}
    (hm : 1 ≤ m) : padicFilledJuliaSet p (F^[m]) = padicFilledJuliaSet p F := by
  ext z
  simp only [mem_padicFilledJuliaSet_iff]
  constructor
  · intro hsub
    have hiter_bdd : ∀ r : ℕ,
        Bornology.IsBounded (F^[r] '' Set.range fun k : ℕ ↦ (F^[m])^[k] z) := by
      intro r
      induction r with
      | zero => simpa using hsub
      | succ r ih =>
        rw [Function.iterate_succ', Set.image_comp]
        exact hF _ ih
    have hbiUnion : Bornology.IsBounded
        (⋃ r ∈ Finset.range m, F^[r] '' Set.range fun k : ℕ ↦ (F^[m])^[k] z) :=
      (Bornology.isBounded_biUnion_finset (Finset.range m)).mpr fun r _ ↦ hiter_bdd r
    refine hbiUnion.subset ?_
    rintro _ ⟨n, rfl⟩
    rw [Set.mem_iUnion₂]
    refine ⟨n % m, Finset.mem_range.mpr (Nat.mod_lt n (by omega)), (F^[m])^[n / m] z,
      ⟨n / m, rfl⟩, ?_⟩
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, add_comm, Nat.div_add_mod]
  · intro hfull
    refine hfull.subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨m * k, (congr_fun (Function.iterate_mul F m k) z)⟩

/-- For any polynomial $P \in \mathbb{C}_p[X]$ and integer $m \ge 1$, the $p$-adic filled Julia set
of the $m$-th iterate satisfies $Q_p(P^m) = Q_p(P)$. -/
@[simp]
theorem padicFilledJuliaSet_iterate_eval (p : ℕ) [Fact p.Prime] (P : (ℂ_[p])[X]) {m : ℕ}
    (hm : 1 ≤ m) : padicFilledJuliaSet p (P.eval^[m]) = padicFilledJuliaSet p P.eval :=
  padicFilledJuliaSet_iterate_of_mapsBounded p (fun _ hS ↦ isBounded_image_eval p P hS) hm

/-- For every monic polynomial $P \in \mathbb{C}_p[X]$ of degree $d \ge 2$ whose coefficients
satisfy $\|a_k\|_p \le 1$ for all $k \in \mathbb{N}$, the $p$-adic filled Julia set $Q_p(P)$ equals
the closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{C}_p$. -/
theorem padicFilledJuliaSet_eval_eq_closedBall_of_monic_of_norm_coeff_le_one (p : ℕ) [Fact p.Prime]
    {P : (ℂ_[p])[X]} (hmonic : P.Monic) (hdeg : 2 ≤ P.natDegree)
    (hcoeff : ∀ k : ℕ, ‖P.coeff k‖ ≤ 1) :
    padicFilledJuliaSet p P.eval = Metric.closedBall (0 : ℂ_[p]) 1 := by
  let d := P.natDegree
  have hd : 2 ≤ d := hdeg
  ext z
  simp only [mem_padicFilledJuliaSet_iff, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hz_bdd
    by_contra! hgt
    have hescape : ∀ w : ℂ_[p], 1 < ‖w‖ → ‖P.eval w‖ = ‖w‖ ^ d := by
      intro w hw
      have hw_pos : 0 < ‖w‖ := by linarith
      have hexp : P.eval w = w ^ d + ∑ k ∈ Finset.range d, P.coeff k * w ^ k := by
        rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]
        congr 1
        have hlc : P.coeff d = 1 := hmonic.leadingCoeff
        rw [hlc, one_mul]
      rw [hexp]
      have hne : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      obtain ⟨k, hk, hsum⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        fun j : ℕ ↦ P.coeff j * w ^ j
      have hk_lt : k < d := Finset.mem_range.mp hk
      have hterm : ‖P.coeff k * w ^ k‖ < ‖w ^ d‖ := by
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖P.coeff k‖ * ‖w‖ ^ k
            ≤ 1 * ‖w‖ ^ k := mul_le_mul_of_nonneg_right (hcoeff k) (pow_nonneg hw_pos.le k)
          _ = ‖w‖ ^ k := one_mul _
          _ < ‖w‖ ^ d := pow_lt_pow_right₀ hw hk_lt
      rw [norm_add_eq_left_of_norm_lt (hsum.trans_lt hterm), norm_pow]
    have hiter : ∀ m : ℕ, ‖P.eval^[m] z‖ = ‖z‖ ^ (d ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have hw_gt : 1 < ‖P.eval^[m] z‖ := by
          rw [ih]
          calc (1 : ℝ) < ‖z‖ ^ 1 := by simpa using hgt
            _ ≤ ‖z‖ ^ (d ^ m) := pow_le_pow_right₀ hgt.le (Nat.one_le_pow m d (by omega))
        rw [hescape _ hw_gt, ih, ← pow_mul, pow_succ]
    refine not_isBounded_range_of_norm_ge_pow hgt (fun m ↦ ?_) hz_bdd
    rw [hiter m]
    exact pow_le_pow_right₀ hgt.le (Nat.lt_pow_self (by omega : 1 < d)).le
  · intro hz
    have hstep : ∀ w : ℂ_[p], ‖w‖ ≤ 1 → ‖P.eval w‖ ≤ 1 := by
      intro w hw
      rw [eval_eq_sum_range]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ ?_
      rw [norm_mul, norm_pow]
      calc ‖P.coeff k‖ * ‖w‖ ^ k
          ≤ 1 * 1 := mul_le_mul (hcoeff k) (pow_le_one₀ (norm_nonneg _) hw)
            (pow_nonneg (norm_nonneg _) k) zero_le_one
        _ = 1 := mul_one 1
    refine (Metric.isBounded_closedBall (x := (0 : ℂ_[p])) (r := 1)).subset ?_
    rintro _ ⟨m, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih

/-- For every prime $p$ and exponent $d \ge 2$, the $p$-adic filled Julia set of the monomial map
$z \mapsto z^d$ equals the closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{C}_p$. -/
theorem padicFilledJuliaSet_X_pow (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) :
    padicFilledJuliaSet p (X ^ d : (ℂ_[p])[X]).eval = Metric.closedBall (0 : ℂ_[p]) 1 := by
  refine padicFilledJuliaSet_eval_eq_closedBall_of_monic_of_norm_coeff_le_one p (monic_X_pow d)
    (by simpa using hd) fun k ↦ ?_
  rw [coeff_X_pow]
  split_ifs <;> simp

/-- For $d \ge 2$ and any parameter vector $v \in \mathbb{C}_p^{d-1}$ in the closed unit polydisk,
the $p$-adic filled Julia set $Q_p(F_v)$ equals $\overline{B}(0, 1)$. -/
theorem padicFilledJuliaSet_depressedMonicPoly_of_norm_le_one (p : ℕ) [Fact p.Prime] {d : ℕ}
    (hd : 2 ≤ d) {v : Fin (d - 1) → ℂ_[p]} (hv : ∀ i, ‖v i‖ ≤ 1) :
    padicFilledJuliaSet p (depressedMonicPoly p d v).eval = Metric.closedBall (0 : ℂ_[p]) 1 := by
  refine padicFilledJuliaSet_eval_eq_closedBall_of_monic_of_norm_coeff_le_one p
    (monic_depressedMonicPoly p hd v) (by simpa [natDegree_depressedMonicPoly p hd v] using hd)
    fun k ↦ ?_
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt) with rfl | hlt'
    · simp [coeff_depressedMonicPoly_sub_one p hd v]
    · rw [coeff_depressedMonicPoly_of_le p hd (by omega) v]
      exact hv _
  · simp [coeff_depressedMonicPoly_self p hd v]
  · simp [coeff_depressedMonicPoly_of_gt p hgt v]

/-- For any quadratic parameter $c \in \mathbb{C}_p$ with $\|c\|_p \le 1$, the $p$-adic filled Julia
set $Q_p(z^2 + c)$ equals $\overline{B}(0, 1)$. -/
theorem padicFilledJuliaSet_padicQuadraticPoly_of_norm_le_one (p : ℕ) [Fact p.Prime] {c : ℂ_[p]}
    (hc : ‖c‖ ≤ 1) :
    padicFilledJuliaSet p (padicQuadraticPoly p c).eval = Metric.closedBall (0 : ℂ_[p]) 1 := by
  have heq : padicQuadraticPoly p c = depressedMonicPoly p 2 ![c] := by
    simp [depressedMonicPoly_two]
  rw [heq]
  exact padicFilledJuliaSet_depressedMonicPoly_of_norm_le_one p (by decide) (by simp [hc])

end PadicFilledJuliaSet

end Papers.arxiv_2507_02133
