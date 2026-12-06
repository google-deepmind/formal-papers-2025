module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Boris Zilber (B. Zilber), "Dirac - von Neumann axioms in the setting of Continuous
Model Theory", arXiv:2511.01900, https://arxiv.org/abs/2511.01900. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumberTheory.GaussSum.LandsbergSchaar
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Papers.arxiv_2511_01900.Universe

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Filter.Cofinite

/-!
# Gaussian Predicates, `d`-Dense Subsets, and Gauss Summation (`arXiv:2511.01900`)

Formalizes split Gaussian predicates, periods, highly divisible sequences, `UltraZMod`, `d`-dense
subsets, standard-part approximation, Gauss summation, and counterexamples under standard Lean
axioms, following Section 5.1–5.3 (`\label{Gstates}`, lines
786–881) of Boris Zilber, *Dirac - von Neumann axioms in the setting of Continuous Model Theory*
(`arXiv:2511.01900`, `afterDaxioms.tex`).

## Source correspondence and errata

* Section 5.1 (`\label{Gstates}`, lines 787–825): `ratLinearForm`, `realLinearForm`,
  `ratQuadForm`, `realQuadForm`, `discGaussianPred`, `contGaussianPred`,
  `discGaussianPred_eq_contGaussianPred`, `gaussianPeriod`, `IsHighlyDivisible`,
  `evenSqFactorialSeq`, `UltraZMod`, `IsDDense`.
* Section 5.2–5.3 (`\label{GLemma}`, lines 827–881): `zmodToCenteredInt`,
  `quadDivLocus`, `isDDense_quadDivLocus`, `exists_mem_dDense_tendsto_latticeCoord`,
  `singlePeriodGaussSum_Ico_eq_of_dvd`, `singlePeriodGaussSum_Ioc_eq_of_dvd`,
  `fullLatticeGaussSum_eq_zero_of_not_dvd`, `linearPeriodSum_eq_delta`,
  `linearPeriodSum_Ioc_eq_delta`.
* Errata: lines 832/862 flip signs in $e^{-\pi i/4}$ (`singlePeriodGaussSum_ne_pos_phase`) and
  $e^{+\pi i b^2/(an)}$ (`singlePeriodGaussSum_ne_neg_b_sq_phase`); lines 833/866 conflate
  full-lattice vanishing outside $X_a$ with single-period sums
  (`exists_not_mem_quadDivLocus_norm_ge`); `\label{21}` (line 836) needs $|p| < n/b$
  (`linearPeriodSum_ne_zero_at_neg_half`).
-/
public section

namespace Papers.arxiv_2511_01900
open Complex Finset Filter
open scoped ComplexConjugate Real Topology

/-! ### 1. Split Rational and Real Gaussian Predicates and Period -/

/-- Rational linear form $\sum_i b_i p_i$ on an integer tuple $p \in \mathbb{Z}^r$. -/
def ratLinearForm {r : ℕ} (bCoeff : Fin r → ℚ) (p : Fin r → ℤ) : ℚ := ∑ i, bCoeff i * (p i : ℚ)
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.ratLinearForm`. -/
theorem ratLinearForm_def {r : ℕ} (bCoeff : Fin r → ℚ) :
    ratLinearForm bCoeff = fun p ↦ ∑ i, bCoeff i * (p i : ℚ) := Eq.symm rfl
/-- Pointwise evaluation of `Papers.arxiv_2511_01900.ratLinearForm`. -/
@[simp, grind =] theorem ratLinearForm_apply {r : ℕ} (bCoeff : Fin r → ℚ) (p : Fin r → ℤ) :
    ratLinearForm bCoeff p = ∑ i, bCoeff i * (p i : ℚ) := Eq.symm rfl
/-- Real linear form $\sum_i b_i y_i$ with rational coefficients on $y \in \mathbb{R}^r$. -/
def realLinearForm {r : ℕ} (bCoeff : Fin r → ℚ) (y : Fin r → ℝ) : ℝ := ∑ i, (bCoeff i : ℝ) * y i
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.realLinearForm`. -/
theorem realLinearForm_def {r : ℕ} (bCoeff : Fin r → ℚ) :
    realLinearForm bCoeff = fun y ↦ ∑ i, (bCoeff i : ℝ) * y i := Eq.symm rfl
/-- Pointwise evaluation of `Papers.arxiv_2511_01900.realLinearForm`. -/
@[simp, grind =] theorem realLinearForm_apply {r : ℕ} (bCoeff : Fin r → ℚ) (y : Fin r → ℝ) :
    realLinearForm bCoeff y = ∑ i, (bCoeff i : ℝ) * y i := Eq.symm rfl
/-- Rational quadratic form $\sum_{i, j} c_{ij} p_i p_j$ on $p \in \mathbb{Z}^r$. -/
def ratQuadForm {r : ℕ} (cMat : Fin r → Fin r → ℚ) (p : Fin r → ℤ) : ℚ :=
  ∑ i, ∑ j, cMat i j * (p i : ℚ) * (p j : ℚ)
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.ratQuadForm`. -/
theorem ratQuadForm_def {r : ℕ} (cMat : Fin r → Fin r → ℚ) :
    ratQuadForm cMat = fun p ↦ ∑ i, ∑ j, cMat i j * (p i : ℚ) * (p j : ℚ) := Eq.symm rfl
/-- Pointwise evaluation of `Papers.arxiv_2511_01900.ratQuadForm`. -/
@[simp, grind =] theorem ratQuadForm_apply {r : ℕ} (cMat : Fin r → Fin r → ℚ) (p : Fin r → ℤ) :
    ratQuadForm cMat p = ∑ i, ∑ j, cMat i j * (p i : ℚ) * (p j : ℚ) := Eq.symm rfl
/-- Real quadratic form $\sum_{i, j} c_{ij} y_i y_j$ with rational entries on $\mathbb{R}^r$. -/
def realQuadForm {r : ℕ} (cMat : Fin r → Fin r → ℚ) (y : Fin r → ℝ) : ℝ :=
  ∑ i, ∑ j, (cMat i j : ℝ) * y i * y j
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.realQuadForm`. -/
theorem realQuadForm_def {r : ℕ} (cMat : Fin r → Fin r → ℚ) :
    realQuadForm cMat = fun y ↦ ∑ i, ∑ j, (cMat i j : ℝ) * y i * y j := Eq.symm rfl
/-- Pointwise evaluation of `Papers.arxiv_2511_01900.realQuadForm`. -/
@[simp, grind =] theorem realQuadForm_apply {r : ℕ} (cMat : Fin r → Fin r → ℚ) (y : Fin r → ℝ) :
    realQuadForm cMat y = ∑ i, ∑ j, (cMat i j : ℝ) * y i * y j := Eq.symm rfl
/-- Discrete split Gaussian predicate on lattice integers $(k, \bar{p})$ at scale $n$. -/
noncomputable def discGaussianPred {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) (n : ℕ) (k : ℤ) (p : Fin r → ℤ) : ℂ :=
  η * exp (-π * I * ((ratQuadForm cMat p : ℚ) : ℂ) / (n : ℂ)) * exp (-π * I *
    ((a : ℂ) * (k : ℂ) ^ 2 + 2 * (k : ℂ) * ((ratLinearForm bCoeff p : ℚ) : ℂ)) / (n : ℂ))
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.discGaussianPred`. -/
theorem discGaussianPred_def {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) (n : ℕ) : discGaussianPred η a bCoeff cMat n = fun (k : ℤ) p ↦
      η * exp (-π * I * ((ratQuadForm cMat p : ℚ) : ℂ) / (n : ℂ)) * exp (-π * I * ((a : ℂ) *
        (k : ℂ) ^ 2 + 2 * (k : ℂ) * ((ratLinearForm bCoeff p : ℚ) : ℂ)) / (n : ℂ)) := Eq.symm rfl
/-- Pointwise evaluation of `Papers.arxiv_2511_01900.discGaussianPred`. -/
@[simp, grind =] theorem discGaussianPred_apply {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) (n : ℕ) (k : ℤ) (p : Fin r → ℤ) :
    discGaussianPred η a bCoeff cMat n k p =
      η * exp (-π * I * ((ratQuadForm cMat p : ℚ) : ℂ) / (n : ℂ)) * exp (-π * I * ((a : ℂ) *
        (k : ℂ) ^ 2 + 2 * (k : ℂ) * ((ratLinearForm bCoeff p : ℚ) : ℂ)) / (n : ℂ)) := Eq.symm rfl
/-- Continuous split Gaussian predicate $\eta e^{-i c(\bar{y})/2} e^{-i(ax^2+2xb(\bar{y}))/2}$. -/
noncomputable def contGaussianPred {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) (x : ℝ) (y : Fin r → ℝ) : ℂ :=
  η * exp (-I * (realQuadForm cMat y : ℂ) / 2) *
    exp (-I * ((a : ℂ) * (x : ℂ) ^ 2 + 2 * (x : ℂ) * (realLinearForm bCoeff y : ℂ)) / 2)
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.contGaussianPred`. -/
theorem contGaussianPred_def {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) : contGaussianPred η a bCoeff cMat = fun (x : ℝ) (y : Fin r → ℝ) ↦
      η * exp (-I * (realQuadForm cMat y : ℂ) / 2) * exp (-I * ((a : ℂ) * (x : ℂ) ^ 2 +
        2 * (x : ℂ) * (realLinearForm bCoeff y : ℂ)) / 2) := Eq.symm rfl
/-- Pointwise evaluation of `Papers.arxiv_2511_01900.contGaussianPred`. -/
@[simp, grind =] theorem contGaussianPred_apply {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) (x : ℝ) (y : Fin r → ℝ) :
    contGaussianPred η a bCoeff cMat x y = η * exp (-I * (realQuadForm cMat y : ℂ) / 2) * exp
      (-I * ((a : ℂ) * (x : ℂ) ^ 2 + 2 * (x : ℂ) * (realLinearForm bCoeff y : ℂ)) / 2) :=
  Eq.symm rfl
/-- Rescaling identity relating `discGaussianPred` on `FiniteLattice n` to `contGaussianPred`. -/
theorem discGaussianPred_eq_contGaussianPred {r : ℕ} (η : ℂ) (a : ℚ) (bCoeff : Fin r → ℚ)
    (cMat : Fin r → Fin r → ℚ) {n : ℕ} (hn : 0 < n) (k : FiniteLattice n)
    (p : Fin r → FiniteLattice n) :
    discGaussianPred η a bCoeff cMat n k.val (fun i ↦ (p i).val) =
      contGaussianPred η a bCoeff cMat (latticeCoord n k) (fun i ↦ latticeCoord n (p i)) := by
  have hnC : (n : ℂ) ≠ 0 := mod_cast hn.ne'
  have hsq : (latticeStep n : ℂ) ^ 2 = 2 * π / (n : ℂ) := mod_cast latticeStep_sq (n := n)
  have hquad : (realQuadForm cMat (fun i ↦ latticeCoord n (p i)) : ℂ) =
      (latticeStep n : ℂ) ^ 2 * ((ratQuadForm cMat (fun i ↦ (p i).val) : ℚ) : ℂ) := by
    simp only [realQuadForm_apply, ratQuadForm_apply, latticeCoord_def]; push_cast; rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  have hlin : (realLinearForm bCoeff (fun i ↦ latticeCoord n (p i)) : ℂ) =
      (latticeStep n : ℂ) * ((ratLinearForm bCoeff (fun i ↦ (p i).val) : ℚ) : ℂ) := by
    simp only [realLinearForm_apply, ratLinearForm_apply, latticeCoord_def]; push_cast
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  simp only [discGaussianPred_apply, contGaussianPred_apply]; rw [hquad, hlin, latticeCoord_def]
  refine congrArg₂ (· * ·) (congrArg (η * ·) (congrArg exp (by rw [hsq]; field_simp)))
    (congrArg exp ?_); push_cast
  rw [show (a : ℂ) * ((latticeStep n : ℂ) * (k.val : ℂ)) ^ 2 + 2 * ((latticeStep n : ℂ) *
        (k.val : ℂ)) * ((latticeStep n : ℂ) * (ratLinearForm bCoeff (fun i ↦ (p i).val) : ℂ)) =
      (latticeStep n : ℂ) ^ 2 * ((a : ℂ) * (k.val : ℂ) ^ 2 + 2 * (k.val : ℂ) *
        (ratLinearForm bCoeff (fun i ↦ (p i).val) : ℂ)) by ring, hsq]; field_simp
/-- Period of a discrete Gaussian predicate: $a$ when $a \ne 0$, and $b$ when $a = 0$. -/
def gaussianPeriod (a b : ℚ) : ℚ := if a ≠ 0 then a else b
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.gaussianPeriod`. -/
theorem gaussianPeriod_def : gaussianPeriod = fun a b ↦ if a ≠ 0 then a else b := Eq.symm rfl
/-- Evaluation of `Papers.arxiv_2511_01900.gaussianPeriod` when $a \ne 0$. -/
@[simp, grind =] theorem gaussianPeriod_of_ne_zero {a : ℚ} (ha : a ≠ 0) (b : ℚ) :
    gaussianPeriod a b = a := by simp [gaussianPeriod, ha]
/-- Evaluation of `Papers.arxiv_2511_01900.gaussianPeriod` when $a = 0$. -/
@[simp, grind =] theorem gaussianPeriod_zero_left (b : ℚ) : gaussianPeriod 0 b = b := Eq.symm rfl

/-! ### 2. Highly Divisible Sequences, `UltraZMod`, and `d`-Dense Subsets -/

/-- A sequence `nSeq` is highly divisible along `𝒟` if `{j | d ∣ nSeq j} ∈ 𝒟` for all `d > 0`. -/
def IsHighlyDivisible (𝒟 : Filter ℕ) (nSeq : ℕ → ℕ) : Prop := ∀ d, 0 < d → {j | d ∣ nSeq j} ∈ 𝒟
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.IsHighlyDivisible`. -/
theorem isHighlyDivisible_def : IsHighlyDivisible = fun (𝒟 : Filter ℕ) (nSeq : ℕ → ℕ) ↦
    ∀ d : ℕ, 0 < d → { j : ℕ | d ∣ nSeq j } ∈ 𝒟 := Eq.symm rfl
/-- Membership characterization of `Papers.arxiv_2511_01900.IsHighlyDivisible`. -/
@[simp, grind =] theorem isHighlyDivisible_iff {𝒟 : Filter ℕ} {nSeq : ℕ → ℕ} :
    IsHighlyDivisible 𝒟 nSeq ↔ ∀ d : ℕ, 0 < d → { j : ℕ | d ∣ nSeq j } ∈ 𝒟 := Iff.rfl
/-- Every eventually positive sequence that is highly divisible along `𝒟` diverges to `atTop`. -/
theorem IsHighlyDivisible.tendsto_atTop_of_eventually_pos {𝒟 : Filter ℕ} {nSeq : ℕ → ℕ}
    (hdiv : IsHighlyDivisible 𝒟 nSeq) (hpos : ∀ᶠ j in 𝒟, 0 < nSeq j) :
    Tendsto nSeq 𝒟 atTop := tendsto_atTop.mpr fun b ↦
  (Nat.eq_zero_or_pos b).elim (fun h ↦ h ▸ Filter.Eventually.of_forall fun _ ↦ Nat.zero_le _)
    fun hb ↦ by filter_upwards [hdiv b hb, hpos] with j hdj hjpos using Nat.le_of_dvd hjpos hdj
/-- Concrete even-square lattice sequence $n_j = (2 (j + 1)!)^2$. -/
def evenSqFactorialSeq (j : ℕ) : ℕ := (2 * (j + 1).factorial) ^ 2
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.evenSqFactorialSeq`. -/
theorem evenSqFactorialSeq_def :
    evenSqFactorialSeq = fun j : ℕ ↦ (2 * (j + 1).factorial) ^ 2 := Eq.symm rfl
/-- Pointwise formula for `Papers.arxiv_2511_01900.evenSqFactorialSeq`. -/
@[simp, grind =] theorem evenSqFactorialSeq_apply (j : ℕ) :
    evenSqFactorialSeq j = (2 * (j + 1).factorial) ^ 2 := Eq.symm rfl
/-- Strict positivity of `Papers.arxiv_2511_01900.evenSqFactorialSeq`. -/
theorem evenSqFactorialSeq_pos (j : ℕ) : 0 < evenSqFactorialSeq j := by
  rw [evenSqFactorialSeq_apply]; exact pow_pos (Nat.mul_pos two_pos (Nat.factorial_pos (j + 1))) 2
/-- `NeZero` instance for `Papers.arxiv_2511_01900.evenSqFactorialSeq`. -/
instance instNeZeroEvenSqFactorialSeq (j : ℕ) : NeZero (evenSqFactorialSeq j) :=
  ⟨(evenSqFactorialSeq_pos j).ne'⟩
/-- Every term of `Papers.arxiv_2511_01900.evenSqFactorialSeq` is even. -/
theorem even_evenSqFactorialSeq (j : ℕ) : Even (evenSqFactorialSeq j) := by
  rw [evenSqFactorialSeq_apply]; exact ⟨2 * (j + 1).factorial ^ 2, by ring⟩
/-- Every term of `Papers.arxiv_2511_01900.evenSqFactorialSeq` is a perfect square. -/
theorem isSquare_evenSqFactorialSeq (j : ℕ) : IsSquare (evenSqFactorialSeq j) :=
  ⟨2 * (j + 1).factorial, by rw [evenSqFactorialSeq_apply, sq]⟩
/-- `Papers.arxiv_2511_01900.evenSqFactorialSeq` diverges to `atTop` as $j \to \infty$. -/
theorem tendsto_evenSqFactorialSeq_atTop : Tendsto evenSqFactorialSeq atTop atTop :=
  tendsto_atTop_mono (fun j ↦ by
    have := Nat.self_le_factorial (j + 1); rw [id_eq, evenSqFactorialSeq_apply]
    exact ((Nat.le_succ j).trans (Nat.le_self_pow two_ne_zero (j + 1))).trans
      (Nat.pow_le_pow_left (by omega) 2)) tendsto_id
/-- `evenSqFactorialSeq` is highly divisible along every filter finer than `Filter.cofinite`. -/
theorem isHighlyDivisible_evenSqFactorialSeq {𝒟 : Filter ℕ} (h𝒟 : 𝒟 ≤ Filter.cofinite) :
    IsHighlyDivisible 𝒟 evenSqFactorialSeq := fun d hd ↦ h𝒟 <| mem_cofinite.mpr <|
  ((range d).finite_toSet).subset fun j hj ↦ by
    rw [mem_coe, mem_range]; by_contra hge; apply hj; dsimp; rw [evenSqFactorialSeq_apply, sq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial hd (by omega)) 2) _
/-- Coordinatewise equality modulo an ultrafilter `𝒟` on `(j : ℕ) → Fin r → ZMod (nSeq j)`. -/
@[expose] def ultraZModSetoid (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) (r : ℕ) :
    Setoid ((j : ℕ) → Fin r → ZMod (nSeq j)) where
  r u v := { j : ℕ | u j = v j } ∈ (𝒟 : Filter ℕ)
  iseqv := { refl := fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl
             symm := fun h ↦ mem_of_superset h fun _ hj ↦ hj.symm
             trans := fun h₁ h₂ ↦ mem_of_superset (inter_mem h₁ h₂) fun _ ⟨e₁, e₂⟩ ↦ e₁.trans e₂ }
/-- Ultraproduct additive group $\prod_{\mathcal{D}} (\mathbb{Z} / n_j \mathbb{Z})^r$. -/
abbrev UltraZMod (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) (r : ℕ) : Type :=
  Quotient (ultraZModSetoid 𝒟 nSeq r)
/-- Pointwise additive commutative group structure on `Papers.arxiv_2511_01900.UltraZMod`. -/
instance instAddCommGroupUltraZMod (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) (r : ℕ) :
    AddCommGroup (UltraZMod 𝒟 nSeq r) where
  zero := Quotient.mk (ultraZModSetoid 𝒟 nSeq r) 0
  add := Quotient.map₂ (· + ·) fun _ _ h₁ _ _ h₂ ↦
    mem_of_superset (inter_mem h₁ h₂) fun _ ⟨e₁, e₂⟩ ↦ congrArg₂ (· + ·) e₁ e₂
  neg := Quotient.map (- ·) fun _ _ h ↦ mem_of_superset h fun _ hj ↦ congrArg (- ·) hj
  sub := Quotient.map₂ (· - ·) fun _ _ h₁ _ _ h₂ ↦
    mem_of_superset (inter_mem h₁ h₂) fun _ ⟨e₁, e₂⟩ ↦ congrArg₂ (· - ·) e₁ e₂
  nsmul m := Quotient.map (m • ·) fun _ _ h ↦ mem_of_superset h fun _ e ↦ congrArg (m • ·) e
  zsmul z := Quotient.map (z • ·) fun _ _ h ↦ mem_of_superset h fun _ e ↦ congrArg (z • ·) e
  add_assoc := Quotient.ind fun a ↦ Quotient.ind₂ fun b c ↦ congrArg _ (add_assoc a b c)
  zero_add := Quotient.ind fun a ↦ congrArg _ (zero_add a)
  add_zero := Quotient.ind fun a ↦ congrArg _ (add_zero a)
  neg_add_cancel := Quotient.ind fun a ↦ congrArg _ (neg_add_cancel a)
  add_comm := Quotient.ind₂ fun a b ↦ congrArg _ (add_comm a b)
  sub_eq_add_neg := Quotient.ind₂ fun a b ↦ congrArg _ (sub_eq_add_neg a b)
  nsmul_zero := Quotient.ind fun a ↦ congrArg _ (zero_nsmul a)
  nsmul_succ m := Quotient.ind fun a ↦ congrArg _ (succ_nsmul a m)
  zsmul_zero' := Quotient.ind fun a ↦ congrArg _ (zero_zsmul a)
  zsmul_succ' m := Quotient.ind fun a ↦ congrArg _ (SubNegMonoid.zsmul_succ' m a)
  zsmul_neg' m := Quotient.ind fun a ↦ congrArg _ (SubNegMonoid.zsmul_neg' m a)
private def ultraZModMkHom (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) (r : ℕ) :
    ((j : ℕ) → Fin r → ZMod (nSeq j)) →+ UltraZMod 𝒟 nSeq r :=
  ⟨⟨Quotient.mk _, rfl⟩, fun _ _ ↦ rfl⟩
/-- A subset `X` of `UltraZMod 𝒟 nSeq r` is `d`-dense if it contains a finite-index subgroup. -/
def IsDDense {𝒟 : Ultrafilter ℕ} {nSeq : ℕ → ℕ} {r : ℕ} (X : Set (UltraZMod 𝒟 nSeq r)) : Prop :=
  ∃ W : AddSubgroup (UltraZMod 𝒟 nSeq r),
    Finite (UltraZMod 𝒟 nSeq r ⧸ W) ∧ (W : Set (UltraZMod 𝒟 nSeq r)) ⊆ X
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.IsDDense`. -/
theorem isDDense_def {𝒟 : Ultrafilter ℕ} {nSeq : ℕ → ℕ} {r : ℕ} :
    IsDDense (𝒟 := 𝒟) (nSeq := nSeq) (r := r) = fun X ↦ ∃ W : AddSubgroup (UltraZMod 𝒟 nSeq r),
      Finite (UltraZMod 𝒟 nSeq r ⧸ W) ∧ (W : Set (UltraZMod 𝒟 nSeq r)) ⊆ X := Eq.symm rfl
/-- Characterization of `Papers.arxiv_2511_01900.IsDDense`. -/
@[simp, grind =] theorem isDDense_iff {𝒟 : Ultrafilter ℕ} {nSeq : ℕ → ℕ} {r : ℕ}
    {X : Set (UltraZMod 𝒟 nSeq r)} : IsDDense X ↔ ∃ W : AddSubgroup (UltraZMod 𝒟 nSeq r),
      Finite (UltraZMod 𝒟 nSeq r ⧸ W) ∧ (W : Set (UltraZMod 𝒟 nSeq r)) ⊆ X := Iff.rfl
/-- Centered integer representative in `[-(n/2), (n+1)/2)` of `z : ZMod n` when `n ≠ 0`. -/
def zmodToCenteredInt (n : ℕ) (z : ZMod n) : ℤ :=
  if h : n = 0 then ZMod.cast z else ((@finiteLatticeEquivZMod n ⟨h⟩).symm z).val
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.zmodToCenteredInt`. -/
theorem zmodToCenteredInt_def (n : ℕ) : zmodToCenteredInt n = fun z ↦
    if h : n = 0 then ZMod.cast z else ((@finiteLatticeEquivZMod n ⟨h⟩).symm z).val := Eq.symm rfl
/-- For `n ≠ 0`, `zmodToCenteredInt n z` equals `((finiteLatticeEquivZMod n).symm z).val`. -/
@[simp] theorem zmodToCenteredInt_eq_of_neZero (n : ℕ) [NeZero n] (z : ZMod n) :
    zmodToCenteredInt n z = ((finiteLatticeEquivZMod n).symm z).val := by
  simp [zmodToCenteredInt, NeZero.ne n]
/-- Casting `zmodToCenteredInt n z` back to `ZMod n` recovers `z` for every `n : ℕ`. -/
@[simp, grind =] theorem intCast_zmodToCenteredInt (n : ℕ) (z : ZMod n) :
    (zmodToCenteredInt n z : ZMod n) = z := by
  rw [zmodToCenteredInt_def]; split_ifs with h
  · subst h; exact ZMod.intCast_cast z
  · let _ : NeZero n := ⟨h⟩; exact (finiteLatticeEquivZMod n).apply_symm_apply z
/-- An integer `k` in `[-(n/2), (n+1)/2)` (`0 < n`) is fixed by `zmodToCenteredInt n`. -/
theorem zmodToCenteredInt_intCast_of_mem {n : ℕ} (hn : 0 < n) {k : ℤ}
    (hlo : -((n : ℤ) / 2) ≤ k) (hhi : k < ((n : ℤ) + 1) / 2) :
    zmodToCenteredInt n (k : ZMod n) = k := by
  let _ : NeZero n := ⟨hn.ne'⟩; rw [zmodToCenteredInt_eq_of_neZero]
  exact congrArg FiniteLattice.val ((finiteLatticeEquivZMod n).symm_apply_apply ⟨k, hlo, hhi⟩)
/-- Divisibility locus $X_a$ where $A \mid \sum_i d_i p_{j, i}$ holds along `𝒟`. -/
def quadDivLocus {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) (A : ℕ)
    (dCoeff : Fin r → ℤ) : Set (UltraZMod 𝒟 nSeq r) :=
  { x | ∃ u : (j : ℕ) → Fin r → ZMod (nSeq j), Quotient.mk (ultraZModSetoid 𝒟 nSeq r) u = x ∧
    { j : ℕ | (A : ℤ) ∣ ∑ i, dCoeff i * zmodToCenteredInt (nSeq j) (u j i) } ∈ (𝒟 : Filter ℕ) }
/-- Unapplied defining equation for `Papers.arxiv_2511_01900.quadDivLocus`. -/
theorem quadDivLocus_def {r : ℕ} (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) (A : ℕ) (dCoeff : Fin r → ℤ) :
    quadDivLocus 𝒟 nSeq A dCoeff = { x | ∃ u : (j : ℕ) → Fin r → ZMod (nSeq j),
      Quotient.mk (ultraZModSetoid 𝒟 nSeq r) u = x ∧
      { j : ℕ | (A : ℤ) ∣ ∑ i, dCoeff i * zmodToCenteredInt (nSeq j) (u j i) } ∈
        (𝒟 : Filter ℕ) } := Eq.symm rfl
/-- Representative-independent membership characterization for `quadDivLocus`. -/
@[simp, grind =] theorem mk_mem_quadDivLocus_iff {r : ℕ} {𝒟 : Ultrafilter ℕ} {nSeq : ℕ → ℕ}
    {A : ℕ} {dCoeff : Fin r → ℤ} {u : (j : ℕ) → Fin r → ZMod (nSeq j)} :
    Quotient.mk (ultraZModSetoid 𝒟 nSeq r) u ∈ quadDivLocus 𝒟 nSeq A dCoeff ↔
      { j : ℕ | (A : ℤ) ∣ ∑ i, dCoeff i * zmodToCenteredInt (nSeq j) (u j i) } ∈
        (𝒟 : Filter ℕ) := by
  rw [quadDivLocus_def]; refine ⟨fun ⟨v, hv, hmem⟩ ↦ ?_, fun hmem ↦ ⟨u, rfl, hmem⟩⟩
  filter_upwards [Quotient.exact (s := ultraZModSetoid 𝒟 nSeq r) hv, hmem] with _ hj hd
    using hj ▸ hd
private lemma exists_ultrafilter_const {α : Type*} [Finite α]
    (𝒟 : Ultrafilter ℕ) (f : ℕ → α) : ∃ a : α, { j : ℕ | f j = a } ∈ (𝒟 : Filter ℕ) := by
  classical
  let _ := Fintype.ofFinite α
  have hmem : ∀ s : Finset α, (∀ᶠ j in (𝒟 : Filter ℕ), f j ∈ s) →
      ∃ a ∈ s, { j : ℕ | f j = a } ∈ (𝒟 : Filter ℕ) := fun s ↦
    Finset.induction_on s (fun h ↦ False.elim (by simpa using h.exists)) fun a s _ ih h ↦
      (𝒟.eventually_or.mp (by simpa using h)).elim (fun ha ↦ ⟨a, mem_insert_self a s, ha⟩)
        fun hs ↦ let ⟨b, hb, hpb⟩ := ih hs; ⟨b, mem_insert_of_mem hb, hpb⟩
  exact let ⟨a, _, ha⟩ := hmem univ (Filter.Eventually.of_forall fun j ↦ mem_univ (f j)); ⟨a, ha⟩
private lemma ultrafilter_const_unique {α : Type*} {𝒟 : Ultrafilter ℕ} {f : ℕ → α} {a b : α}
    (ha : { j : ℕ | f j = a } ∈ (𝒟 : Filter ℕ)) (hb : { j : ℕ | f j = b } ∈ (𝒟 : Filter ℕ)) :
    a = b := let ⟨_, hja, hjb⟩ := nonempty_of_mem (inter_mem ha hb); hja.symm.trans hjb
/-- When `{j | A ∣ nSeq j} ∈ 𝒟` (`0 < A`), `quadDivLocus 𝒟 nSeq A dCoeff` is `d`-dense. -/
theorem isDDense_quadDivLocus {r : ℕ} {𝒟 : Ultrafilter ℕ} {nSeq : ℕ → ℕ} {A : ℕ}
    (hA_pos : 0 < A) (dCoeff : Fin r → ℤ) (hA : { j : ℕ | A ∣ nSeq j } ∈ (𝒟 : Filter ℕ)) :
    IsDDense (quadDivLocus 𝒟 nSeq A dCoeff) := by
  classical
  let _ : NeZero A := ⟨hA_pos.ne'⟩
  let proj (j : ℕ) (w : Fin r → ZMod (nSeq j)) : Fin r → ZMod A := fun i ↦
    if h : A ∣ nSeq j then ZMod.castHom h (ZMod A) (w i) else 0
  let seqLim (u : (j : ℕ) → Fin r → ZMod (nSeq j)) : Fin r → ZMod A :=
    (exists_ultrafilter_const 𝒟 fun j ↦ proj j (u j)).choose
  have hseqLim (u) : { j : ℕ | proj j (u j) = seqLim u } ∈ (𝒟 : Filter ℕ) :=
    (exists_ultrafilter_const 𝒟 fun j ↦ proj j (u j)).choose_spec
  let modAHom : UltraZMod 𝒟 nSeq r →+ (Fin r → ZMod A) :=
    { toFun := Quotient.lift seqLim fun u v huv ↦ ultrafilter_const_unique (hseqLim u)
        (by filter_upwards [huv, hseqLim v] with _ hj hvj using hj ▸ hvj)
      map_zero' := ultrafilter_const_unique (hseqLim 0)
        (by filter_upwards [hA] with j hj; ext i; simp [proj, hj])
      map_add' := Quotient.ind₂ fun u v ↦ by
        change seqLim (u + v) = seqLim u + seqLim v
        refine ultrafilter_const_unique (hseqLim (u + v)) ?_
        filter_upwards [hA, hseqLim u, hseqLim v] with j hj hu hv; ext i
        rw [show proj j ((u + v) j) i = proj j (u j) i + proj j (v j) i by simp [proj, hj],
          hu, hv, Pi.add_apply] }
  refine ⟨modAHom.ker, Finite.of_injective _ (QuotientAddGroup.kerLift_injective modAHom), ?_⟩
  rintro x hx; rcases Quotient.exists_rep x with ⟨u, rfl⟩; rw [SetLike.mem_coe,
    AddMonoidHom.mem_ker] at hx
  have hzero : { j : ℕ | proj j (u j) = 0 } ∈ (𝒟 : Filter ℕ) := by
    have hlim : seqLim u = 0 := hx; simpa only [hlim] using hseqLim u
  rw [mk_mem_quadDivLocus_iff]; filter_upwards [hA, hzero] with j hj hzj
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  have hcoord (i : Fin r) : (zmodToCenteredInt (nSeq j) (u j i) : ZMod A) = 0 := by
    have hi : proj j (u j) i = 0 := congr_fun hzj i; simp only [proj, hj, ↓reduceDIte] at hi
    have hc := map_intCast (ZMod.castHom hj (ZMod A)) (zmodToCenteredInt (nSeq j) (u j i))
    rw [intCast_zmodToCenteredInt] at hc; exact hc.symm.trans hi
  simp [hcoord]
/-- Standard-part density of `d`-dense subsets: if `nSeq` tends to `atTop` along `𝒟` and `X` is
`d`-dense, every `y : Fin r → ℝ` is the `𝒟`-limit of scaled lattice coordinates in `X`. -/
theorem exists_mem_dDense_tendsto_latticeCoord {r : ℕ} (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ}
    (htend : Tendsto nSeq (𝒟 : Filter ℕ) atTop) {X : Set (UltraZMod 𝒟 nSeq r)}
    (hX : IsDDense X) (y : Fin r → ℝ) :
    ∃ u : (j : ℕ) → Fin r → ZMod (nSeq j), Quotient.mk (ultraZModSetoid 𝒟 nSeq r) u ∈ X ∧
      Tendsto (fun j i ↦ latticeStep (nSeq j) * (zmodToCenteredInt (nSeq j) (u j i) : ℝ))
        (𝒟 : Filter ℕ) (𝓝 y) := by
  rcases hX with ⟨W, hFin, hWX⟩; let _ : Fintype (UltraZMod 𝒟 nSeq r ⧸ W) := Fintype.ofFinite _
  let N : ℕ := Fintype.card (UltraZMod 𝒟 nSeq r ⧸ W)
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  let δ (j : ℕ) : ℝ := latticeStep (nSeq j); let mSeq (j : ℕ) (i : Fin r) : ℤ := ⌊y i / N / δ j⌋
  let qSeq : (j : ℕ) → Fin r → ZMod (nSeq j) := fun j i ↦ (mSeq j i : ZMod (nSeq j))
  let u : (j : ℕ) → Fin r → ZMod (nSeq j) := N • qSeq
  have hu_mem : Quotient.mk (ultraZModSetoid 𝒟 nSeq r) u ∈ X := by
    apply hWX; have hmk := map_nsmul (ultraZModMkHom 𝒟 nSeq r) N qSeq
    change Quotient.mk _ u = N • Quotient.mk _ qSeq at hmk
    rw [SetLike.mem_coe, hmk, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact card_nsmul_eq_zero
  refine ⟨u, hu_mem, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  have hcast : Tendsto (fun j ↦ (nSeq j : ℝ)) (𝒟 : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.comp htend
  have hdx0 : Tendsto δ (𝒟 : Filter ℕ) (𝓝 0) := by
    rw [show δ = fun j ↦ Real.sqrt (2 * π / (nSeq j : ℝ)) from
      funext fun j ↦ latticeStep_def (nSeq j), ← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop hcast)
  have hrad : Tendsto (fun j ↦ δ j * ((nSeq j : ℝ) / 3)) (𝒟 : Filter ℕ) atTop := by
    refine ((Real.tendsto_sqrt_atTop.comp (hcast.const_mul_atTop Real.two_pi_pos)).atTop_div_const
      (by positivity : (0 : ℝ) < 3)).congr' ?_
    filter_upwards [htend (mem_atTop 1)] with j hj
    have hn0 : (0 : ℝ) < nSeq j := Nat.cast_pos.mpr hj; dsimp only [Function.comp_apply, δ]
    rw [latticeStep_def, show 2 * π * (nSeq j : ℝ) = (2 * π / (nSeq j : ℝ)) * (nSeq j : ℝ) ^ 2 by
      field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le]; ring
  have hbounds : ∀ᶠ j in (𝒟 : Filter ℕ),
      y i - (N : ℝ) * δ j ≤ δ j * (((N : ℤ) * mSeq j i : ℤ) : ℝ) ∧
      δ j * (((N : ℤ) * mSeq j i : ℤ) : ℝ) ≤ y i ∧
      zmodToCenteredInt (nSeq j) (u j i) = (N : ℤ) * mSeq j i := by
    filter_upwards [htend (mem_atTop 8), hdx0.eventually (gt_mem_nhds zero_lt_one),
      hrad.eventually (mem_atTop (|y i| + (N : ℝ) + 1))] with j hj8 hdx1 hradj
    change 8 ≤ nSeq j at hj8; have hn_pos : 0 < nSeq j := by omega
    have hdx_pos : 0 < δ j := latticeStep_pos hn_pos; have hc := mul_pos hdx_pos hNR_pos
    have h1 := (mul_lt_mul_of_pos_left (Int.sub_one_lt_floor ((y i / (N : ℝ)) / δ j)) hc).le
    have h2 := mul_le_mul_of_nonneg_left (Int.floor_le ((y i / (N : ℝ)) / δ j)) hc.le
    have hc1 : δ j * (N : ℝ) * ((y i / (N : ℝ)) / δ j - 1) = y i - (N : ℝ) * δ j := by
      field_simp [hdx_pos.ne', hNR_pos.ne']
    have hc2 : δ j * (N : ℝ) * ((y i / (N : ℝ)) / δ j) = y i := by
      field_simp [hdx_pos.ne', hNR_pos.ne']
    have hlb : y i - (N : ℝ) * δ j ≤ δ j * ((N * mSeq j i : ℤ) : ℝ) := by push_cast; linarith
    have hub : δ j * (((N : ℤ) * mSeq j i : ℤ) : ℝ) ≤ y i := by push_cast; linarith
    have habs_dx : δ j * |(((N : ℤ) * mSeq j i : ℤ) : ℝ)| < δ j * ((nSeq j : ℝ) / 3) := by
      have hNdx : (N : ℝ) * δ j ≤ N := mul_le_of_le_one_right hNR_pos.le hdx1.le
      have habs1 : |δ j * (((N : ℤ) * mSeq j i : ℤ) : ℝ)| ≤ |y i| + N :=
        abs_le.mpr ⟨by linarith [neg_abs_le (y i)], by linarith [le_abs_self (y i)]⟩
      rw [abs_mul, abs_of_pos hdx_pos] at habs1; linarith
    have habs_m := abs_lt.mp (lt_of_mul_lt_mul_left habs_dx hdx_pos.le)
    have hloZ : -(nSeq j : ℤ) < 3 * ((N : ℤ) * mSeq j i) := (Int.cast_lt (R := ℝ)).mp
      (by push_cast at habs_m ⊢; linarith)
    have hhiZ : 3 * ((N : ℤ) * mSeq j i) < (nSeq j : ℤ) := (Int.cast_lt (R := ℝ)).mp
      (by push_cast at habs_m ⊢; linarith)
    have hu_cast : u j i = (((N : ℤ) * mSeq j i : ℤ) : ZMod (nSeq j)) := by
      change N • (mSeq j i : ZMod (nSeq j)) = _; rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact ⟨hlb, hub, hu_cast ▸ zmodToCenteredInt_intCast_of_mem hn_pos (by omega) (by omega)⟩
  have heq : (fun j ↦ δ j * (zmodToCenteredInt (nSeq j) (u j i) : ℝ)) =ᶠ[𝒟]
      fun j ↦ δ j * (((N : ℤ) * mSeq j i : ℤ) : ℝ) := by
    filter_upwards [hbounds] with _ h using by rw [h.2.2]
  exact Tendsto.congr' heq.symm (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (hdx0.const_mul (N : ℝ))) tendsto_const_nhds
    (by filter_upwards [hbounds] with _ hj using hj.1)
    (by filter_upwards [hbounds] with _ hj using hj.2.1))

/-! ### 3. Finitary Gauss Summation Lemma -/

private lemma exp_eq_of_sub_eq_int_mul_two_pi_I {w z : ℂ} (m : ℤ)
    (h : w - z = (m : ℂ) * (2 * π * I)) : exp w = exp z := by
  rw [sub_eq_iff_eq_add'.mp h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
private lemma sum_Ico_add_eq_range_of_periodic {P : ℕ} (hP : 0 < P) (a : ℤ) {f : ℤ → ℂ}
    (hper : ∀ k : ℤ, f (k + (P : ℤ)) = f k) :
    ∑ k ∈ Ico a (a + (P : ℤ)), f k = ∑ j ∈ range P, f (j : ℤ) := by
  have step (b : ℤ) :
      ∑ k ∈ Ico (b + 1) (b + 1 + (P : ℤ)), f k = ∑ k ∈ Ico b (b + (P : ℤ)), f k := by
    have h1 : Ico b (b + (P : ℤ) + 1) = insert (b + (P : ℤ)) (Ico b (b + (P : ℤ))) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have h2 : Ico b (b + (P : ℤ) + 1) = insert b (Ico (b + 1) (b + 1 + (P : ℤ))) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have hs := (congrArg (∑ k ∈ ·, f k) h2).symm.trans (congrArg (∑ k ∈ ·, f k) h1)
    rw [sum_insert (fun h ↦ by rw [mem_Ico] at h; omega),
      sum_insert (fun h ↦ by rw [mem_Ico] at h; omega), hper b] at hs; exact add_left_cancel hs
  induction a using Int.induction_on with
  | zero =>
    rw [zero_add]; refine sum_bij (fun k _ ↦ k.toNat)
      (fun k hk ↦ by rw [mem_Ico] at hk; rw [mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [mem_Ico] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨(j : ℤ), mem_Ico.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩,
        Int.toNat_natCast j⟩) (fun k hk ↦ by rw [mem_Ico] at hk; rw [Int.toNat_of_nonneg hk.1])
  | succ m ih => exact (step m).trans ih
  | pred m ih => have hs := (step (-(m : ℤ) - 1)).symm; rwa [sub_add_cancel, ih] at hs
private lemma sum_Ioc_eq_sum_Ico_of_two_mul_periodic {M : ℕ} (hM : 0 < M) {f : ℤ → ℂ}
    (hper : ∀ k : ℤ, f (k + ((2 * M : ℕ) : ℤ)) = f k) :
    ∑ k ∈ Ioc (-(M : ℤ)) (M : ℤ), f k = ∑ k ∈ Ico (-(M : ℤ)) (M : ℤ), f k := by
  have hP : 0 < 2 * M := Nat.mul_pos two_pos hM
  rw [show Ioc (-(M : ℤ)) (M : ℤ) = Ico (-(M : ℤ) + 1) (-(M : ℤ) + 1 + ((2 * M : ℕ) : ℤ)) by
      ext; simp only [mem_Ioc, mem_Ico]; push_cast; omega,
    show Ico (-(M : ℤ)) (M : ℤ) = Ico (-(M : ℤ)) (-(M : ℤ) + ((2 * M : ℕ) : ℤ)) by
      congr 1; push_cast; ring,
    sum_Ico_add_eq_range_of_periodic hP _ hper, sum_Ico_add_eq_range_of_periodic hP _ hper]
private lemma sum_range_exp_two_pi_I_div {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ j ∈ range N, exp (2 * π * I * (m : ℂ) * (j : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hNC : (N : ℂ) ≠ 0 := mod_cast hN.ne'; let ζ : ℂ := exp (2 * π * I * (m : ℂ) / (N : ℂ))
  have hpow (j : ℕ) : exp (2 * π * I * (m : ℂ) * (j : ℂ) / (N : ℂ)) = ζ ^ j := by
    dsimp only [ζ]; rw [← exp_nat_mul]; congr 1; ring
  simp_rw [hpow]; split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    rw [show ζ = 1 by dsimp only [ζ]; rw [show 2 * π * I * (((N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
      (q : ℂ) * (2 * π * I) by push_cast; field_simp]; exact exp_int_mul_two_pi_mul_I q]; simp
  · have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rcases exp_eq_one_iff.mp h1 with ⟨q, hq⟩
      have h2pi : (2 * π * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hmC : (m : ℂ) = (((N : ℤ) * q : ℤ) : ℂ) := by
        push_cast; exact mul_left_cancel₀ h2pi (by linear_combination (div_eq_iff hNC).mp hq)
      exact hdvd ⟨q, Int.cast_injective hmC⟩
    have hζN : ζ ^ N = 1 := by
      dsimp only [ζ]; rw [← exp_nat_mul, show (N : ℂ) * (2 * π * I * (m : ℂ) / (N : ℂ)) =
        (m : ℂ) * (2 * π * I) by field_simp]; exact exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hζ_ne, hζN, sub_self, zero_div]
/-- Evaluation of the single-period Gauss sum over `Finset.Ico (-M) M` when `(A : ℤ) ∣ B`. -/
theorem singlePeriodGaussSum_Ico_eq_of_dvd {A D n M : ℕ} (hA : 0 < A) (hD : 0 < D)
    (hM : 0 < M) (hn_eq : D * n = 2 * A * M) {B : ℤ} (hdiv : (A : ℤ) ∣ B) :
    (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), exp (-π * I *
      ((((A : ℝ) / D) : ℂ) * (k : ℂ) ^ 2 + 2 * (k : ℂ) * (((B : ℝ) / D) : ℂ)) / (n : ℂ)) =
    (Real.sqrt ((D : ℝ) / A) : ℂ) * exp (-π * I / 4) *
      exp (π * I * (((B : ℝ) / D) : ℂ) ^ 2 / ((((A : ℝ) / D) : ℂ) * (n : ℂ))) := by
  rcases hdiv with ⟨q, rfl⟩
  have hn_pos : 0 < n := Nat.pos_of_mul_pos_left (by rw [hn_eq]; positivity)
  have hAC : (A : ℂ) ≠ 0 := mod_cast hA.ne'; have hDC : (D : ℂ) ≠ 0 := mod_cast hD.ne'
  have hMC : (M : ℂ) ≠ 0 := mod_cast hM.ne'
  have hn_div : (n : ℂ) = 2 * (A : ℂ) * (M : ℂ) / (D : ℂ) :=
    (eq_div_iff hDC).mpr (mod_cast (mul_comm n D).trans hn_eq)
  let g (m : ℤ) : ℂ := exp (π * I * ((-1 * m ^ 2 + 0 * m : ℤ) : ℂ) / ((2 * M : ℕ) : ℂ))
  have hper_g (m : ℤ) : g (m + ((2 * M : ℕ) : ℤ)) = g m :=
    exp_eq_of_sub_eq_int_mul_two_pi_I (-(m + (M : ℤ))) (by push_cast; field_simp; ring)
  have hterm (k : ℤ) : exp (-π * I * ((((A : ℝ) / D) : ℂ) * (k : ℂ) ^ 2 +
      2 * (k : ℂ) * (((((A : ℤ) * q : ℤ) : ℝ) / D) : ℂ)) / (n : ℂ)) =
      g (k + q) * exp (π * I * (q : ℂ) ^ 2 / ((2 * M : ℕ) : ℂ)) := by
    dsimp only [g]; rw [← exp_add]; congr 1; rw [hn_div]; push_cast; field_simp; ring
  have hshift : ∑ k ∈ Ico (-(M : ℤ)) (M : ℤ), g (k + q) =
      GaussSum.halfPeriodGaussSum (-1) 0 (2 * M) := by
    rw [sum_bij (s := Ico (-(M : ℤ)) (M : ℤ))
      (t := Ico (-(M : ℤ) + q) ((-(M : ℤ) + q) + ((2 * M : ℕ) : ℤ))) (fun k _ ↦ k + q)
      (fun k hk ↦ by rw [mem_Ico] at hk ⊢; push_cast; omega) (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - q, mem_Ico.mpr ⟨by rw [mem_Ico] at hm; omega,
        by rw [mem_Ico] at hm; push_cast at hm; omega⟩, by ring⟩) (fun _ _ ↦ rfl),
      sum_Ico_add_eq_range_of_periodic (Nat.mul_pos two_pos hM) _ hper_g]; rfl
  have hls := GaussSum.halfPeriodGaussSum_landsberg_schaar (A := 1) (C := 2 * M)
    one_pos (Nat.mul_pos two_pos hM) (B := 0) ⟨(M : ℤ), by push_cast; ring⟩
  simp only [Nat.cast_one, Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_div, neg_zero,
    exp_zero, mul_one, div_one, GaussSum.halfPeriodGaussSum_one_right] at hls
  have hconj := GaussSum.conj_halfPeriodGaussSum 1 0 (2 * M); rw [neg_zero] at hconj
  have hhalf : GaussSum.halfPeriodGaussSum (-1) 0 (2 * M) =
      (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ) * exp (-π * I / 4) := by
    rw [← hconj, hls, map_mul, conj_ofReal, ← exp_conj, show (starRingEnd ℂ) (π * I / 4) =
      -π * I / 4 by simp only [map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat]; ring]
  have hratio : (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt ((2 * M : ℕ) : ℝ) = Real.sqrt (D / A) := by
    rw [inv_mul_eq_div, ← Real.sqrt_div (Nat.cast_nonneg _)]; congr 1
    have hAR : (A : ℝ) ≠ 0 := mod_cast hA.ne'; have hnR : (n : ℝ) ≠ 0 := mod_cast hn_pos.ne'
    have hn_eqR : (D : ℝ) * (n : ℝ) = 2 * (A : ℝ) * (M : ℝ) := mod_cast hn_eq
    push_cast; field_simp; linarith
  have hphase : π * I * (q : ℂ) ^ 2 / ((2 * M : ℕ) : ℂ) =
      π * I * (((((A : ℤ) * q : ℤ) : ℝ) / D) : ℂ) ^ 2 / ((((A : ℝ) / D) : ℂ) * (n : ℂ)) := by
    rw [hn_div]; push_cast; field_simp
  simp_rw [hterm, ← sum_mul, hshift, hhalf, ← mul_assoc (Real.sqrt (n : ℝ) : ℂ)⁻¹, ← ofReal_inv,
    ← ofReal_mul, hratio, hphase]
/-- Evaluation of the single-period Gauss sum over `Finset.Ioc (-M) M` when `(A : ℤ) ∣ B`. -/
theorem singlePeriodGaussSum_Ioc_eq_of_dvd {A D n M : ℕ} (hA : 0 < A) (hD : 0 < D)
    (hM : 0 < M) (hn_eq : D * n = 2 * A * M) {B : ℤ} (hdiv : (A : ℤ) ∣ B) :
    (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Ioc (-(M : ℤ)) (M : ℤ), exp (-π * I *
      ((((A : ℝ) / D) : ℂ) * (k : ℂ) ^ 2 + 2 * (k : ℂ) * (((B : ℝ) / D) : ℂ)) / (n : ℂ)) =
    (Real.sqrt ((D : ℝ) / A) : ℂ) * exp (-π * I / 4) *
      exp (π * I * (((B : ℝ) / D) : ℂ) ^ 2 / ((((A : ℝ) / D) : ℂ) * (n : ℂ))) := by
  rcases hdiv with ⟨q, rfl⟩; have hMC : (M : ℂ) ≠ 0 := mod_cast hM.ne'
  have hAC : (A : ℂ) ≠ 0 := mod_cast hA.ne'; have hDC : (D : ℂ) ≠ 0 := mod_cast hD.ne'
  have hn_div : (n : ℂ) = 2 * (A : ℂ) * (M : ℂ) / (D : ℂ) :=
    (eq_div_iff hDC).mpr (mod_cast (mul_comm n D).trans hn_eq)
  rw [sum_Ioc_eq_sum_Ico_of_two_mul_periodic hM fun k ↦
    exp_eq_of_sub_eq_int_mul_two_pi_I (-(k + (M : ℤ) + q))
      (by rw [hn_div]; push_cast; field_simp; ring)]
  exact singlePeriodGaussSum_Ico_eq_of_dvd hA hD hM hn_eq ⟨q, rfl⟩
/-- Full-lattice quadratic Gauss sum over `[-A * M, A * M)` vanishes when $A \nmid B$. -/
theorem fullLatticeGaussSum_eq_zero_of_not_dvd {A M n : ℕ} (hA : 0 < A) (hM : 0 < M)
    (hn : n = 2 * A * M) {B : ℤ} (hndvd : ¬ ((A : ℤ) ∣ B)) :
    ∑ k ∈ Finset.Ico (-((A * M : ℕ) : ℤ)) ((A * M : ℕ) : ℤ),
      exp (-π * I * ((A : ℂ) * (k : ℂ) ^ 2 + 2 * (k : ℂ) * (B : ℂ)) / (n : ℂ)) = 0 := by
  have hAC : (A : ℂ) ≠ 0 := mod_cast hA.ne'; have hMC : (M : ℂ) ≠ 0 := mod_cast hM.ne'
  let f (k : ℤ) : ℂ :=
    exp (-π * I * ((A : ℂ) * (k : ℂ) ^ 2 + 2 * (k : ℂ) * (B : ℂ)) / ((2 * A * M : ℕ) : ℂ))
  have hper (k : ℤ) : f (k + ((2 * A * M : ℕ) : ℤ)) = f k :=
    exp_eq_of_sub_eq_int_mul_two_pi_I (-((A : ℤ) * k + (A : ℤ) ^ 2 * (M : ℤ) + B))
      (by push_cast; field_simp; ring)
  subst hn; change ∑ k ∈ Ico (-((A * M : ℕ) : ℤ)) ((A * M : ℕ) : ℤ), f k = 0
  have hIco : Ico (-((A * M : ℕ) : ℤ)) ((A * M : ℕ) : ℤ) =
      Ico (-((A * M : ℕ) : ℤ)) (-((A * M : ℕ) : ℤ) + ((2 * A * M : ℕ) : ℤ)) := by
    congr 1; push_cast; ring
  rw [hIco, sum_Ico_add_eq_range_of_periodic (by positivity) _ hper,
    (sum_bij (s := range (2 * M) ×ˢ range A) (t := range (2 * A * M))
      (fun p _ ↦ p.1 + 2 * M * p.2)
      (fun ⟨j, r⟩ hp ↦ by simp only [mem_product, mem_range] at hp ⊢; nlinarith)
      (fun ⟨j₁, r₁⟩ hp₁ ⟨j₂, r₂⟩ hp₂ heq ↦ by
        simp only [mem_product, mem_range] at hp₁ hp₂; dsimp at heq
        obtain rfl : r₁ = r₂ := le_antisymm (by nlinarith) (by nlinarith)
        exact Prod.ext (by linarith) rfl)
      (fun k hk ↦ ⟨(k % (2 * M), k / (2 * M)), mem_product.mpr ⟨mem_range.mpr
        (Nat.mod_lt k (by positivity)), mem_range.mpr (Nat.div_lt_of_lt_mul
          (by rw [mem_range] at hk; linarith))⟩, Nat.mod_add_div k (2 * M)⟩)
      (fun _ _ ↦ rfl)).symm, sum_product]; refine sum_eq_zero fun j _ ↦ ?_
  have hsplit (r : ℕ) : f ((j + 2 * M * r : ℕ) : ℤ) =
      f (j : ℤ) * exp (2 * π * I * ((-B : ℤ) : ℂ) * (r : ℂ) / (A : ℂ)) := by
    dsimp only [f]; rw [← exp_add]; exact exp_eq_of_sub_eq_int_mul_two_pi_I
      (-((j : ℤ) * (r : ℤ) + (M : ℤ) * (r : ℤ) ^ 2)) (by push_cast; field_simp; ring)
  simp_rw [hsplit, ← mul_sum, sum_range_exp_two_pi_I_div hA (-B)]
  simp [show ¬ ((A : ℤ) ∣ -B) from fun h ↦ hndvd (dvd_neg.mp h)]
private lemma linearPeriodSum_Ico_dvd_eq {B D n M : ℕ} (hB : 0 < B) (hD : 0 < D) (hM : 0 < M)
    (hn_eq : D * n = 2 * B * M) (p : ℤ) :
    (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Ico (-(M : ℤ)) (M : ℤ),
      exp (π * I * (2 * (((B : ℝ) / D) : ℂ) * (k : ℂ) * (p : ℂ)) / (n : ℂ)) =
    if (((2 * M : ℕ) : ℤ) ∣ p) then (((D : ℝ) / B) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) else 0 := by
  have hn_pos : 0 < n := Nat.pos_of_mul_pos_left (by rw [hn_eq]; positivity)
  have hBC : (B : ℂ) ≠ 0 := mod_cast hB.ne'; have hDC : (D : ℂ) ≠ 0 := mod_cast hD.ne'
  have hMC : (M : ℂ) ≠ 0 := mod_cast hM.ne'
  have hn_div : (n : ℂ) = 2 * (B : ℂ) * (M : ℂ) / (D : ℂ) :=
    (eq_div_iff hDC).mpr (mod_cast (mul_comm n D).trans hn_eq)
  let g (k : ℤ) : ℂ := exp (2 * π * I * (p : ℂ) * (k : ℂ) / ((2 * M : ℕ) : ℂ))
  have hterm (k : ℤ) :
      exp (π * I * (2 * (((B : ℝ) / D) : ℂ) * (k : ℂ) * (p : ℂ)) / (n : ℂ)) = g k := by
    dsimp only [g]; congr 1; rw [hn_div]; push_cast; field_simp
  have hper (k : ℤ) : g (k + ((2 * M : ℕ) : ℤ)) = g k :=
    exp_eq_of_sub_eq_int_mul_two_pi_I p (by push_cast; field_simp; ring)
  simp_rw [hterm]; rw [show Ico (-(M : ℤ)) (M : ℤ) = Ico (-(M : ℤ)) (-(M : ℤ) + ((2 * M : ℕ) : ℤ))
    by congr 1; push_cast; ring, sum_Ico_add_eq_range_of_periodic (Nat.mul_pos two_pos hM) _ hper]
  dsimp only [g]; simp_rw [Int.cast_natCast]
  rw [sum_range_exp_two_pi_I_div (Nat.mul_pos two_pos hM) p]; split_ifs with hdvd
  · have hBR : (B : ℝ) ≠ 0 := mod_cast hB.ne'
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn_pos)
    have hn_eqR : (D : ℝ) * (n : ℝ) = 2 * (B : ℝ) * (M : ℝ) := mod_cast hn_eq
    exact_mod_cast (show (Real.sqrt (n : ℝ))⁻¹ * ((2 * M : ℕ) : ℝ) = ((D : ℝ) / B) *
      Real.sqrt (n : ℝ) by push_cast; field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg n)]; linarith)
  · simp
/-- Linear Kronecker delta evaluation over `Finset.Ico (-M) M` when `|p| < 2 * M`. -/
theorem linearPeriodSum_eq_delta {B D n M : ℕ} (hB : 0 < B) (hD : 0 < D) (hM : 0 < M)
    (hn_eq : D * n = 2 * B * M) {p : ℤ} (hp : |p| < 2 * (M : ℤ)) :
    (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      exp (π * I * (2 * (((B : ℝ) / D) : ℂ) * (k : ℂ) * (p : ℂ)) / (n : ℂ)) =
    if p = 0 then (((D : ℝ) / B) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) else 0 := by
  rw [linearPeriodSum_Ico_dvd_eq hB hD hM hn_eq p]
  have hdvd_iff : (((2 * M : ℕ) : ℤ) ∣ p) ↔ p = 0 := ⟨fun ⟨c, hc⟩ ↦ by
    by_contra hp0; have hc1 : (1 : ℤ) ≤ |c| := Int.one_le_abs fun h ↦ hp0 (by simp [hc, h])
    have habs : 2 * (M : ℤ) ≤ |p| := by
      rw [hc, abs_mul, abs_of_nonneg (by positivity)]; push_cast; nlinarith
    omega, fun h0 ↦ h0 ▸ dvd_zero _⟩
  simp only [hdvd_iff]
/-- Linear Kronecker delta evaluation over `Finset.Ioc (-M) M` when `|p| < 2 * M`. -/
theorem linearPeriodSum_Ioc_eq_delta {B D n M : ℕ} (hB : 0 < B) (hD : 0 < D) (hM : 0 < M)
    (hn_eq : D * n = 2 * B * M) {p : ℤ} (hp : |p| < 2 * (M : ℤ)) :
    (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Ioc (-(M : ℤ)) (M : ℤ),
      exp (π * I * (2 * (((B : ℝ) / D) : ℂ) * (k : ℂ) * (p : ℂ)) / (n : ℂ)) =
    if p = 0 then (((D : ℝ) / B) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) else 0 := by
  have hBC : (B : ℂ) ≠ 0 := mod_cast hB.ne'; have hDC : (D : ℂ) ≠ 0 := mod_cast hD.ne'
  have hMC : (M : ℂ) ≠ 0 := mod_cast hM.ne'
  have hn_div : (n : ℂ) = 2 * (B : ℂ) * (M : ℂ) / (D : ℂ) :=
    (eq_div_iff hDC).mpr (mod_cast (mul_comm n D).trans hn_eq)
  rw [sum_Ioc_eq_sum_Ico_of_two_mul_periodic hM fun k ↦
    exp_eq_of_sub_eq_int_mul_two_pi_I p (by rw [hn_div]; push_cast; field_simp; ring)]
  exact linearPeriodSum_eq_delta hB hD hM hn_eq hp

/-! ### 4. Sign, Nonvanishing, and Boundary Counterexamples -/

/-- Counterexample refuting the positive phase factor $e^{+\pi i / 4}$ at $B = 0$. -/
theorem singlePeriodGaussSum_ne_pos_phase {A D n M : ℕ} (hA : 0 < A) (hD : 0 < D)
    (hM : 0 < M) (hn_eq : D * n = 2 * A * M) :
    (Real.sqrt (n : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), exp (-π * I *
      ((((A : ℝ) / D) : ℂ) * (k : ℂ) ^ 2 + 2 * (k : ℂ) * (((0 : ℝ) / D) : ℂ)) / (n : ℂ)) ≠
    (Real.sqrt ((D : ℝ) / A) : ℂ) * exp (π * I / 4) := by
  intro heq; have hval := singlePeriodGaussSum_Ico_eq_of_dvd hA hD hM hn_eq (dvd_zero (A : ℤ))
  simp only [Int.cast_zero, ofReal_zero, zero_div, zero_pow two_ne_zero, mul_zero, exp_zero,
    mul_one] at hval heq
  have hsqrt_ne : (Real.sqrt ((D : ℝ) / A) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (div_pos (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr hA)))
  have him := congrArg Complex.im (mul_left_cancel₀ hsqrt_ne (hval.symm.trans heq))
  rw [show -π * I / 4 = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
    show π * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four] at him
  linarith [Real.sqrt_pos.mpr two_pos]
/-- Counterexample refuting $e^{-\pi i b^2 / (a n)}$ at $A = 1, D = 1, n = 4, M = 2, B = 1$. -/
theorem singlePeriodGaussSum_ne_neg_b_sq_phase :
    (Real.sqrt (4 : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Ico (-2 : ℤ) 2, exp (-π * I *
      ((((1 : ℝ) / 1) : ℂ) * (k : ℂ) ^ 2 + 2 * (k : ℂ) * (((1 : ℝ) / 1) : ℂ)) / (4 : ℂ)) ≠
    (Real.sqrt ((1 : ℝ) / 1) : ℂ) * exp (-π * I / 4) *
      exp (-π * I * (((1 : ℝ) / 1) : ℂ) ^ 2 / ((((1 : ℝ) / 1) : ℂ) * (4 : ℂ))) := by
  have hval := singlePeriodGaussSum_Ico_eq_of_dvd (A := 1) (D := 1) (n := 4) (M := 2)
    one_pos one_pos two_pos (by norm_num) (one_dvd (1 : ℤ))
  push_cast at hval; intro heq
  have h1 : exp (-π * I / 4 + π * I / 4) = exp (-π * I / 4 + -π * I / 4) := by
    rw [exp_add, exp_add]; simpa [div_one, Real.sqrt_one] using hval.symm.trans heq
  rw [show -π * I / 4 + π * I / 4 = (0 : ℂ) by ring, exp_zero,
    show -π * I / 4 + -π * I / 4 = -(π / 2 * I) by ring, exp_neg, exp_pi_div_two_mul_I,
    inv_I] at h1; have him := congrArg Complex.im h1; simp at him
/-- Parseval nonvanishing outside $X_a$: for every $M > 0$ ($n = 4 M, A = 2, D = 1$), some odd
$p \in \mathrm{FiniteLattice}(4 M)$ has single-period Gauss sum norm at least $1 / \sqrt{2}$. -/
theorem exists_odd_lattice_norm_singlePeriodGaussSum_ge {M : ℕ} (hM : 0 < M) :
    ∃ p : FiniteLattice (4 * M), ¬ ((2 : ℤ) ∣ p.val) ∧
      1 / Real.sqrt 2 ≤ ‖(Real.sqrt ((4 * M : ℕ) : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
          exp (-π * I * (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) * (p.val : ℂ)) / ((4 * M : ℕ) : ℂ))‖ := by
  have h2M_pos : 0 < 2 * M := Nat.mul_pos two_pos hM; have hMC : (M : ℂ) ≠ 0 := mod_cast hM.ne'
  let M2 : ℂ := ((2 * M : ℕ) : ℂ); let qAt (j : ℕ) : ℤ := 2 * (j : ℤ) + 1 - 2 * (M : ℤ)
  let c (k : ℤ) : ℂ := exp (-π * I * (k : ℂ) ^ 2 / M2)
  let T (q : ℤ) : ℂ := ∑ k ∈ Ico (-(M : ℤ)) (M : ℤ), c k * exp (-π * I * (k : ℂ) * q / M2)
  have hc_conj (k : ℤ) : c k * conj (c k) = 1 := by
    rw [Complex.mul_conj', ← ofReal_pow]; dsimp only [c, M2]
    rw [show -π * I * (k : ℂ) ^ 2 / ((2 * M : ℕ) : ℂ) =
      ((-(π * (k : ℝ) ^ 2 / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_pow, ofReal_one]
  have hparsevalC : (∑ j ∈ range (2 * M), ((‖T (qAt j)‖ ^ 2 : ℝ) : ℂ)) =
      (((4 * M ^ 2 : ℕ) : ℝ) : ℂ) := by
    have hsq (j : ℕ) : ((‖T (qAt j)‖ ^ 2 : ℝ) : ℂ) = ∑ k₁ ∈ Ico (-(M : ℤ)) (M : ℤ),
        ∑ k₂ ∈ Ico (-(M : ℤ)) (M : ℤ),
          c k₁ * conj (c k₂) * exp (-π * I * ((k₁ - k₂ : ℤ) : ℂ) * (qAt j : ℂ) / M2) := by
      rw [ofReal_pow, ← Complex.mul_conj']; dsimp only [T]; rw [map_sum, sum_mul]
      refine sum_congr rfl fun k₁ _ ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun k₂ _ ↦ ?_
      have hcexp : (starRingEnd ℂ) (exp (-π * I * (k₂ : ℂ) * (qAt j : ℂ) / M2)) =
          exp (π * I * (k₂ : ℂ) * (qAt j : ℂ) / M2) := by
        dsimp only [M2]; rw [← exp_conj]; congr 1
        simp only [map_div₀, map_mul, map_neg, conj_ofReal, conj_I, map_intCast, map_natCast]
        ring
      rw [map_mul, hcexp, mul_mul_mul_comm, ← exp_add]; dsimp only [M2]; congr 2; push_cast; ring
    simp_rw [hsq]; rw [sum_comm]
    have hinner : ∀ k₁ ∈ Ico (-(M : ℤ)) (M : ℤ), ∑ j ∈ range (2 * M),
        ∑ k₂ ∈ Ico (-(M : ℤ)) (M : ℤ),
          c k₁ * conj (c k₂) * exp (-π * I * ((k₁ - k₂ : ℤ) : ℂ) * (qAt j : ℂ) / M2) = M2 :=
      fun k₁ hk₁ ↦ by
        rw [sum_comm]
        have hk₂_sum : ∀ k₂ ∈ Ico (-(M : ℤ)) (M : ℤ), ∑ j ∈ range (2 * M), c k₁ * conj (c k₂) *
            exp (-π * I * ((k₁ - k₂ : ℤ) : ℂ) * (qAt j : ℂ) / M2) = if k₂ = k₁ then M2 else 0 :=
          fun k₂ hk₂ ↦ by
            have hexp_j (j : ℕ) : exp (-π * I * ((k₁ - k₂ : ℤ) : ℂ) * (qAt j : ℂ) / M2) =
                exp (-π * I * ((k₁ - k₂ : ℤ) : ℂ) * (1 - 2 * (M : ℂ)) / M2) *
                  exp (2 * π * I * ((-(k₁ - k₂) : ℤ) : ℂ) * (j : ℂ) / M2) := by
              dsimp only [qAt, M2]; rw [← exp_add]; congr 1; push_cast; field_simp; ring
            simp_rw [hexp_j, ← mul_assoc, ← mul_sum]; dsimp only [M2]
            rw [sum_range_exp_two_pi_I_div h2M_pos (-(k₁ - k₂))]; rw [mem_Ico] at hk₁ hk₂
            split_ifs with hdvd hkeq hkeq
            · subst hkeq; simp [hc_conj]
            · rcases hdvd with ⟨r, hr⟩
              have hr1 : (1 : ℤ) ≤ |r| :=
                Int.one_le_abs fun h ↦ by rw [h, mul_zero] at hr; exact hkeq (by omega)
              have hle : 2 * (M : ℤ) ≤ |k₁ - k₂| := by
                rw [← abs_neg, hr, abs_mul, abs_of_nonneg (by positivity)]; push_cast; nlinarith
              have hlt : |k₁ - k₂| < 2 * (M : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩; omega
            · exact False.elim (hdvd (by subst hkeq; simp))
            · simp
        rw [sum_congr rfl hk₂_sum, sum_ite_eq' _ k₁ (fun _ ↦ M2),
          ite_eq_left_iff.mpr fun h ↦ (h hk₁).elim]
    rw [sum_congr rfl hinner, sum_const, Int.card_Ico,
      show ((M : ℤ) - -(M : ℤ)).toNat = 2 * M by omega, nsmul_eq_mul]; dsimp only [M2]
    push_cast; ring
  have hparseval : ∑ j ∈ range (2 * M), ‖T (qAt j)‖ ^ 2 = 4 * (M : ℝ) ^ 2 := by
    have hre := congrArg Complex.re hparsevalC
    rw [← ofReal_sum, ofReal_re, ofReal_re] at hre; simpa using hre
  have hexists_j : ∃ j ∈ range (2 * M), 2 * (M : ℝ) ≤ ‖T (qAt j)‖ ^ 2 := by
    by_contra! hlt
    have hsum_lt := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr h2M_pos.ne') hlt
    rw [hparseval, sum_const, card_range, nsmul_eq_mul] at hsum_lt
    push_cast at hsum_lt; nlinarith
  rcases hexists_j with ⟨j, hj, hTnorm⟩; rw [mem_range] at hj
  let p : FiniteLattice (4 * M) := ⟨qAt j, by dsimp [qAt]; omega, by dsimp [qAt]; omega⟩
  refine ⟨p, by dsimp [p, qAt]; omega, ?_⟩
  have hS_eq : ∑ k ∈ Ico (-(M : ℤ)) (M : ℤ),
      exp (-π * I * (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) * (p.val : ℂ)) / ((4 * M : ℕ) : ℂ)) =
      T (qAt j) := sum_congr rfl fun k _ ↦ by
    dsimp only [c, p, M2]; rw [← exp_add]; congr 1; push_cast; field_simp; ring
  rw [hS_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq_le : (1 / Real.sqrt 2) ^ 2 ≤ ((Real.sqrt ((4 * M : ℕ) : ℝ))⁻¹ * ‖T (qAt j)‖) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM; push_cast; field_simp; linarith
  exact le_of_sq_le_sq hsq_le (by positivity)
/-- Ultraproduct Parseval nonvanishing: for eventually positive highly divisible `(𝒟, nSeq)`,
some class outside `quadDivLocus` has single-period Gauss sum norm at least $1 / \sqrt{2}$. -/
theorem exists_not_mem_quadDivLocus_norm_ge (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ}
    (hpos : ∀ᶠ j in (𝒟 : Filter ℕ), 0 < nSeq j) (hdiv : IsHighlyDivisible (𝒟 : Filter ℕ) nSeq) :
    ∃ u : (j : ℕ) → Fin 1 → ZMod (nSeq j),
      Quotient.mk (ultraZModSetoid 𝒟 nSeq 1) u ∉ quadDivLocus 𝒟 nSeq 2 (fun _ ↦ 1) ∧
      { j : ℕ | 1 / Real.sqrt 2 ≤ ‖(Real.sqrt (nSeq j : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.Ico (-((nSeq j : ℤ) / 4)) ((nSeq j : ℤ) / 4), exp (-π * I *
          (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) * (zmodToCenteredInt (nSeq j) (u j 0) : ℂ)) /
            (nSeq j : ℂ))‖ } ∈ (𝒟 : Filter ℕ) := by
  classical
  have h4 : { j : ℕ | 4 ∣ nSeq j ∧ 0 < nSeq j } ∈ (𝒟 : Filter ℕ) :=
    inter_mem (hdiv 4 (by norm_num)) hpos
  have hMpos (j) (hj : 4 ∣ nSeq j ∧ 0 < nSeq j) : 0 < nSeq j / 4 :=
    Nat.div_pos (Nat.le_of_dvd hj.2 hj.1) (by norm_num)
  let pSel (j : ℕ) (hj : 4 ∣ nSeq j ∧ 0 < nSeq j) : FiniteLattice (4 * (nSeq j / 4)) :=
    (exists_odd_lattice_norm_singlePeriodGaussSum_ge (hMpos j hj)).choose
  let qSel (j : ℕ) : ℤ := if h : 4 ∣ nSeq j ∧ 0 < nSeq j then (pSel j h).val else 0
  let u : (j : ℕ) → Fin 1 → ZMod (nSeq j) := fun j _ ↦ (qSel j : ZMod (nSeq j))
  have hz_at (j) (hj : 4 ∣ nSeq j ∧ 0 < nSeq j) :
      zmodToCenteredInt (nSeq j) (u j 0) = (pSel j hj).val := by
    have h4eqZ := congrArg (Nat.cast (R := ℤ)) (Nat.mul_div_cancel' hj.1)
    have hlo := (pSel j hj).lower_le; have hhi := (pSel j hj).lt_upper
    dsimp [u]; rw [show qSel j = (pSel j hj).val by simp [qSel, hj]]
    exact zmodToCenteredInt_intCast_of_mem hj.2 (by omega) (by omega)
  refine ⟨u, fun hmem ↦ ?_, ?_⟩
  · obtain ⟨j, hj4, hjdiv⟩ := nonempty_of_mem (inter_mem h4 (mk_mem_quadDivLocus_iff.mp hmem))
    dsimp at hjdiv; simp only [univ_unique, Fin.default_eq_zero, sum_singleton, one_mul,
      hz_at j hj4] at hjdiv
    exact (exists_odd_lattice_norm_singlePeriodGaussSum_ge (hMpos j hj4)).choose_spec.1 hjdiv
  · filter_upwards [h4] with j hj4; have h4eq := Nat.mul_div_cancel' hj4.1
    have hdivZ : (nSeq j : ℤ) / 4 = ((nSeq j / 4 : ℕ) : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) h4eq; push_cast at this; omega
    have hspec := (exists_odd_lattice_norm_singlePeriodGaussSum_ge (hMpos j hj4)).choose_spec.2
    change 1 / Real.sqrt 2 ≤ ‖(Real.sqrt ((4 * (nSeq j / 4) : ℕ) : ℝ) : ℂ)⁻¹ *
      ∑ k ∈ Ico (-((nSeq j / 4 : ℕ) : ℤ)) ((nSeq j / 4 : ℕ) : ℤ), exp (-π * I *
        (2 * (k : ℂ) ^ 2 + 2 * (k : ℂ) * ((pSel j hj4).val : ℂ)) /
          ((4 * (nSeq j / 4) : ℕ) : ℂ))‖ at hspec
    rw [hz_at j hj4, hdivZ]; simpa only [h4eq] using hspec
/-- Linear boundary counterexample ($B = 2, D = 1, n = 4, M = 1$) at $p = -2 \ne 0$. -/
theorem linearPeriodSum_ne_zero_at_neg_half :
    ∃ p : FiniteLattice 4, p.val ≠ 0 ∧ (Real.sqrt (4 : ℝ) : ℂ)⁻¹ * ∑ k ∈ Finset.Ico (-1 : ℤ) 1,
      exp (π * I * (2 * (((2 : ℝ) / 1) : ℂ) * (k : ℂ) * (p.val : ℂ)) / (4 : ℂ)) = 1 := by
  refine ⟨⟨-2, by decide, by decide⟩, by decide, ?_⟩; dsimp only
  have hval := linearPeriodSum_Ico_dvd_eq (B := 2) (D := 1) (n := 4) (M := 1)
    two_pos one_pos one_pos (by norm_num) (-2)
  rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨-1, by norm_num⟩).elim] at hval; push_cast at hval ⊢
  rw [hval, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num

end Papers.arxiv_2511_01900
