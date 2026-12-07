module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable
   multicomponent spinless fermions", arXiv:2502.05455 (v2), https://arxiv.org/abs/2502.05455v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05455.AomotoGelfand
public import Papers.arxiv_2502_05455.RankOneSecular
public import TauCeti.Probability.Distributions.NegativeMultinomial.Basic
import TauCeti.Analysis.Analytic.Binomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Multivariate Meixner Polynomials, Dual Weights, and Orthogonality

Formalizes the first half of Section 3.1 of `arXiv:2502.05455v2` (`main.tex` lines 380–455,
equations `(3.1)`–`(3.10)` and `(I.4.14)`): negative multinomial weights, rank-one secular matrix
`F(c)`, linear energy spectrum `E(m)`, multivariate Meixner polynomials, dual parameters `c̄`,
dual weights `W̄`, and orthogonality.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2502_05455

open scoped Matrix

public section

noncomputable section

section LatticeAndWeights

private lemma prod_factorial_ne_zero {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    (∏ i, ((f i).factorial : ℝ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)

theorem ascPochhammer_eval_neg_nat_ne_zero {r N : ℕ} (hr : r ≤ N) :
    (ascPochhammer ℝ r).eval (-(N : ℝ)) ≠ 0 := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hr).ne')

/-- Forward lattice step `x + e_j` on `Fin n → ℕ`. -/
def latticeStepUp {n : ℕ} (x : Fin n → ℕ) (j : Fin n) : Fin n → ℕ :=
  Function.update x j (x j + 1)

theorem latticeStepUp_def {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    latticeStepUp x j = Function.update x j (x j + 1) := (rfl)

@[simp]
theorem latticeStepUp_apply {n : ℕ} (x : Fin n → ℕ) (j i : Fin n) :
    latticeStepUp x j i = if i = j then x j + 1 else x i := by
  simp [latticeStepUp_def, Function.update_apply]

theorem latticeStepUp_self {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    latticeStepUp x j j = x j + 1 := by simp

theorem latticeStepUp_of_ne {n : ℕ} (x : Fin n → ℕ) {i j : Fin n} (h : i ≠ j) :
    latticeStepUp x j i = x i := by simp [h]

theorem sum_latticeStepUp {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    ∑ i, latticeStepUp x j i = (∑ i, x i) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), latticeStepUp_self,
    Finset.sum_congr rfl fun i hi ↦ latticeStepUp_of_ne x (Finset.ne_of_mem_erase hi),
    add_right_comm, Finset.add_sum_erase _ _ (Finset.mem_univ j)]

/-- Backward lattice step `x - e_j` on `Fin n → ℕ` (used under `0 < x j`). -/
def latticeStepDown {n : ℕ} (x : Fin n → ℕ) (j : Fin n) : Fin n → ℕ :=
  Function.update x j (x j - 1)

theorem latticeStepDown_def {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    latticeStepDown x j = Function.update x j (x j - 1) := (rfl)

@[simp]
theorem latticeStepDown_apply {n : ℕ} (x : Fin n → ℕ) (j i : Fin n) :
    latticeStepDown x j i = if i = j then x j - 1 else x i := by
  simp [latticeStepDown_def, Function.update_apply]

theorem latticeStepDown_self {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    latticeStepDown x j j = x j - 1 := by simp

theorem latticeStepDown_of_ne {n : ℕ} (x : Fin n → ℕ) {i j : Fin n} (h : i ≠ j) :
    latticeStepDown x j i = x i := by simp [h]

theorem sum_latticeStepDown {n : ℕ} (x : Fin n → ℕ) (j : Fin n) (h : 0 < x j) :
    ∑ i, latticeStepDown x j i + 1 = ∑ i, x i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), latticeStepDown_self,
    Finset.sum_congr rfl fun i hi ↦ latticeStepDown_of_ne x (Finset.ne_of_mem_erase hi),
    add_assoc, add_comm (∑ i ∈ Finset.univ.erase j, x i) 1, ← add_assoc,
    Nat.sub_add_cancel h, Finset.add_sum_erase _ _ (Finset.mem_univ j)]

theorem latticeStepDown_latticeStepUp {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    latticeStepDown (latticeStepUp x j) j = x := by
  ext i; by_cases hi : i = j <;> simp [hi]

theorem latticeStepUp_latticeStepDown {n : ℕ} (x : Fin n → ℕ) (j : Fin n) (h : 0 < x j) :
    latticeStepUp (latticeStepDown x j) j = x := by
  ext i; by_cases hi : i = j
  · subst hi; simp [Nat.sub_add_cancel h]
  · simp [hi]

theorem latticeStepUp_eq_iff {n : ℕ} (x y : Fin n → ℕ) (j : Fin n) :
    latticeStepUp x j = y ↔ (0 < y j ∧ x = latticeStepDown y j) :=
  ⟨fun h ↦ h ▸ ⟨by simp, (latticeStepDown_latticeStepUp x j).symm⟩,
    fun ⟨hy, hxy⟩ ↦ by rw [hxy, latticeStepUp_latticeStepDown y j hy]⟩

theorem latticeStepDown_eq_iff {n : ℕ} (x y : Fin n → ℕ) (j : Fin n) (h : 0 < x j) :
    latticeStepDown x j = y ↔ x = latticeStepUp y j :=
  ⟨fun hxy ↦ hxy ▸ (latticeStepUp_latticeStepDown x j h).symm,
    fun hxy ↦ by rw [hxy, latticeStepDown_latticeStepUp]⟩

/-- Finite nearest-neighbor stencil around `y : Fin n → ℕ`. -/
def meixnerNeighbors {n : ℕ} (y : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  insert y ((Finset.univ.image (latticeStepUp y)) ∪ (Finset.univ.image (latticeStepDown y)))

theorem meixnerNeighbors_def {n : ℕ} (y : Fin n → ℕ) :
    meixnerNeighbors y =
      insert y ((Finset.univ.image (latticeStepUp y)) ∪
        (Finset.univ.image (latticeStepDown y))) := (rfl)

theorem mem_meixnerNeighbors_self {n : ℕ} (y : Fin n → ℕ) : y ∈ meixnerNeighbors y :=
  Finset.mem_insert_self y _

theorem latticeStepUp_mem_meixnerNeighbors {n : ℕ} (y : Fin n → ℕ) (j : Fin n) :
    latticeStepUp y j ∈ meixnerNeighbors y :=
  Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

theorem latticeStepDown_mem_meixnerNeighbors {n : ℕ} (y : Fin n → ℕ) (j : Fin n) :
    latticeStepDown y j ∈ meixnerNeighbors y :=
  Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- Negative multinomial distribution weight `W(x, β, c)` on `Fin n → ℕ`. -/
def meixnerWeight {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (x : Fin n → ℕ) : ℝ :=
  ((ascPochhammer ℝ (∑ i, x i)).eval β * (∏ i, c i ^ x i) /
    (∏ i, ((x i).factorial : ℝ))) * (1 - ∑ i, c i) ^ β

theorem meixnerWeight_def {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (x : Fin n → ℕ) :
    meixnerWeight β c x =
      ((ascPochhammer ℝ (∑ i, x i)).eval β * (∏ i, c i ^ x i) /
        (∏ i, ((x i).factorial : ℝ))) * (1 - ∑ i, c i) ^ β := (rfl)

private lemma ascPochhammer_eval_eq_gamma_div {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (ascPochhammer ℝ k).eval β = Real.Gamma (β + k) / Real.Gamma β := by
  apply (eq_div_iff (Real.Gamma_pos_of_pos hβ).ne').2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity), mul_comm]

theorem meixnerWeight_eq_negativeMultinomialWeightReal {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (x : Fin n → ℕ) :
    meixnerWeight β c x =
      TauCeti.Probability.negativeMultinomialWeightReal β (1 - ∑ i, c i)
        (fun i ↦ Real.toNNReal (c i)) x := by
  rw [meixnerWeight_def, TauCeti.Probability.negativeMultinomialWeightReal_of_ne_zero hβ.ne',
    ascPochhammer_eval_eq_gamma_div hβ]
  have hsum : ((∑ i, x i : ℕ) : ℝ) = ∑ i, (x i : ℝ) := by push_cast; rfl
  have hprod : (∏ i, ((Real.toNNReal (c i) : ℝ) ^ x i)) = ∏ i, c i ^ x i :=
    Finset.prod_congr rfl fun i _ ↦ by rw [Real.coe_toNNReal (c i) (hc i)]
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hfac := prod_factorial_ne_zero x
  rw [hsum, hprod]; field_simp

theorem meixnerWeight_pos {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_sum : ∑ i, c i < 1) (x : Fin n → ℕ) :
    0 < meixnerWeight β c x := by
  rw [meixnerWeight_def]
  have := ascPochhammer_pos (∑ i, x i) β hβ
  have : 0 < ∏ i, c i ^ x i := Finset.prod_pos fun i _ ↦ pow_pos (hc i) _
  have : 0 < ∏ i, ((x i).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.2 (Nat.factorial_pos _)
  have : 0 < (1 - ∑ i, c i) ^ β := Real.rpow_pos_of_pos (sub_pos.2 hc_sum) β
  positivity

theorem meixnerWeight_nonneg {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i < 1) (x : Fin n → ℕ) :
    0 ≤ meixnerWeight β c x := by
  rw [meixnerWeight_def]
  have := ascPochhammer_pos (∑ i, x i) β hβ
  have : 0 ≤ ∏ i, c i ^ x i := Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc i) _
  have : 0 ≤ ∏ i, ((x i).factorial : ℝ) :=
    Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
  have : 0 ≤ (1 - ∑ i, c i) ^ β := Real.rpow_nonneg (sub_pos.2 hc_sum).le β
  positivity

theorem hasSum_meixnerWeight {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i < 1) : HasSum (meixnerWeight β c) 1 := by
  let p₀ : ℝ := 1 - ∑ i, c i
  let p : Fin n → NNReal := fun i ↦ Real.toNNReal (c i)
  have hp₀ : 0 < p₀ := sub_pos.2 hc_sum
  have hs : ∑ i, (p i : ℝ) = ∑ i, c i :=
    Finset.sum_congr rfl fun i _ ↦ Real.coe_toNNReal (c i) (hc i)
  have hp : p₀ + ∑ i, (p i : ℝ) = 1 := by simp only [p₀, hs, sub_add_cancel]
  have _ := TauCeti.Probability.isProbabilityMeasure_negativeMultinomialMeasure hβ.le hp₀ hp
  have huniv : TauCeti.Probability.negativeMultinomialMeasure β p₀ p Set.univ = 1 :=
    MeasureTheory.measure_univ
  rw [TauCeti.Probability.negativeMultinomialMeasure_eq_sum_dirac hβ.le hp₀ hp,
    MeasureTheory.Measure.sum_apply _ MeasurableSet.univ] at huniv
  have htsum : (∑' x : Fin n → ℕ,
      TauCeti.Probability.negativeMultinomialWeight β p₀ p x) = 1 := by simpa using huniv
  have hne : (∑' x : Fin n → ℕ,
      TauCeti.Probability.negativeMultinomialWeight β p₀ p x) ≠ ⊤ :=
    htsum ▸ ENNReal.one_ne_top
  have hreal := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq (fun x ↦ ne_top_of_tsum_ne_top hne x), htsum,
    ENNReal.toReal_one] at hreal
  refine hreal.congr_fun fun x ↦ ?_
  rw [TauCeti.Probability.negativeMultinomialWeight_toReal hβ.le hp₀.le,
    meixnerWeight_eq_negativeMultinomialWeightReal hβ hc]

theorem summable_meixnerWeight {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i < 1) : Summable (meixnerWeight β c) :=
  (hasSum_meixnerWeight hβ hc hc_sum).summable

theorem tsum_meixnerWeight_eq_one {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i < 1) : ∑' x, meixnerWeight β c x = 1 :=
  (hasSum_meixnerWeight hβ hc hc_sum).tsum_eq

private lemma prod_factorial_latticeStepUp {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    (∏ i, ((latticeStepUp x j i).factorial : ℝ)) =
      (∏ i, ((x i).factorial : ℝ)) * ((x j : ℝ) + 1) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i ↦ ((x i).factorial : ℝ)) (Finset.mem_univ j),
    latticeStepUp_self, Finset.prod_congr rfl fun i hi ↦
      by rw [latticeStepUp_of_ne x (Finset.ne_of_mem_erase hi)], Nat.factorial_succ]
  push_cast; ring

private lemma prod_pow_latticeStepUp {n : ℕ} (c : Fin n → ℝ) (x : Fin n → ℕ) (j : Fin n) :
    (∏ i, c i ^ latticeStepUp x j i) = (∏ i, c i ^ x i) * c j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i ↦ c i ^ x i) (Finset.mem_univ j), latticeStepUp_self,
    Finset.prod_congr rfl fun i hi ↦
      by rw [latticeStepUp_of_ne x (Finset.ne_of_mem_erase hi)], pow_succ']
  ring

theorem meixnerWeight_latticeStepUp {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℕ) (j : Fin n) :
    meixnerWeight β c (latticeStepUp x j) * ((x j : ℝ) + 1) =
      meixnerWeight β c x * ((β + ∑ i, (x i : ℝ)) * c j) := by
  rw [meixnerWeight_def, meixnerWeight_def, sum_latticeStepUp, ascPochhammer_succ_eval,
    prod_pow_latticeStepUp, prod_factorial_latticeStepUp]
  have hsum : ((∑ i, x i : ℕ) : ℝ) = ∑ i, (x i : ℝ) := by push_cast; rfl
  have hfac := prod_factorial_ne_zero x
  have hx1 : (x j : ℝ) + 1 ≠ 0 := by positivity
  rw [hsum]; field_simp

theorem meixnerWeight_latticeStepDown {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℕ) (j : Fin n) (h : 0 < x j) :
    meixnerWeight β c (latticeStepDown x j) *
        ((β + ∑ i, (latticeStepDown x j i : ℝ)) * c j) =
      meixnerWeight β c x * (x j : ℝ) := by
  have hup := meixnerWeight_latticeStepUp β c (latticeStepDown x j) j
  rw [latticeStepUp_latticeStepDown x j h, latticeStepDown_self] at hup
  have hcast : ((x j - 1 : ℕ) : ℝ) + 1 = (x j : ℝ) := by exact_mod_cast Nat.sub_add_cancel h
  rwa [hcast, eq_comm] at hup

end LatticeAndWeights

section MatrixAndPolynomials

/-- Rank-one subtractive secular matrix `F(c)_{ij} = -1 + cᵢ⁻¹ δ_{ij}`. -/
def meixnerF {n : ℕ} (c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (c i)⁻¹) - Matrix.vecMulVec 1 1

theorem meixnerF_def {n : ℕ} (c : Fin n → ℝ) :
    meixnerF c = Matrix.diagonal (fun i ↦ (c i)⁻¹) - Matrix.vecMulVec 1 1 := (rfl)

theorem meixnerF_apply {n : ℕ} (c : Fin n → ℝ) (i j : Fin n) :
    meixnerF c i j = if i = j then (c i)⁻¹ - 1 else -1 := by
  simp only [meixnerF_def, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, mul_one]
  split_ifs <;> ring

/-- Canonical strictly increasing eigenvalues `λ_j` of `F(c)`. -/
def meixnerLam {n : ℕ} {c : Fin n → ℝ} (_hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (j : Fin n) : ℝ :=
  rankOneSubSortedEig (fun _ _ h ↦ hc_inj (inv_inj.mp h)) (fun _ ↦ zero_lt_one) j

theorem meixnerLam_def {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (j : Fin n) :
    meixnerLam hc hc_inj j =
      rankOneSubSortedEig (fun _ _ h ↦ hc_inj (inv_inj.mp h)) (fun _ ↦ zero_lt_one) j := (rfl)

theorem meixnerLam_strictMono {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) : StrictMono (meixnerLam hc hc_inj) :=
  rankOneSubSortedEig_strictMono (fun _ _ h ↦ hc_inj (inv_inj.mp h)) (fun _ ↦ zero_lt_one)

theorem meixnerLam_pos {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1) (j : Fin n) :
    0 < meixnerLam hc hc_inj j :=
  rankOneSubSortedEig_pos_of_pos_of_lt_one (fun _ _ h ↦ hc_inj (inv_inj.mp h))
    (fun _ ↦ zero_lt_one) (fun k ↦ inv_pos.2 (hc k)) (by simpa using hc_sum) j

theorem meixnerLam_ne_pole {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (i j : Fin n) :
    (c i)⁻¹ ≠ meixnerLam hc hc_inj j :=
  rankOneSubSortedEig_ne_pole (fun _ _ h ↦ hc_inj (inv_inj.mp h)) (fun _ ↦ zero_lt_one) j i

theorem meixnerLam_charDet_iff {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (μ : ℝ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - meixnerF c).det = 0 ↔
      ∃ j, μ = meixnerLam hc hc_inj j := by
  simpa [meixnerF_def, meixnerLam_def] using
    rankOneSubSortedEig_charDet_iff (fun _ _ h ↦ hc_inj (inv_inj.mp h))
      (fun _ ↦ zero_lt_one) (a := 1) (b := 1) (fun _ ↦ mul_one 1) μ

theorem meixnerLam_secular {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (j : Fin n) :
    ∑ i, 1 / ((c i)⁻¹ - meixnerLam hc hc_inj j) = 1 := by
  simpa [Matrix.rationalSecular_def, meixnerLam_def] using
    rankOneSubSortedEig_secular (fun _ _ h ↦ hc_inj (inv_inj.mp h)) (fun _ ↦ zero_lt_one) j

/-- Linear energy spectrum `E(m) = ∑ j, m_j λ_j`. -/
def meixnerEnergy {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (m : Fin n → ℕ) : ℝ :=
  ∑ j, (m j : ℝ) * meixnerLam hc hc_inj j

theorem meixnerEnergy_def {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (m : Fin n → ℕ) :
    meixnerEnergy hc hc_inj m = ∑ j, (m j : ℝ) * meixnerLam hc hc_inj j := (rfl)

theorem meixnerEnergy_nonneg {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1) (m : Fin n → ℕ) :
    0 ≤ meixnerEnergy hc hc_inj m :=
  Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Nat.cast_nonneg _) (meixnerLam_pos hc hc_inj hc_sum j).le

/-- Parameter matrix `u_{ij} = λ_j / (λ_j - c_i⁻¹)`. -/
def meixnerU {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ meixnerLam hc hc_inj j / (meixnerLam hc hc_inj j - (c i)⁻¹)

theorem meixnerU_def {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (i j : Fin n) :
    meixnerU c hc hc_inj i j =
      meixnerLam hc hc_inj j / (meixnerLam hc hc_inj j - (c i)⁻¹) := (rfl)

/-- Multivariate Meixner polynomial `P_m(x; β, u)`. -/
def meixnerPoly {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (x m : Fin n → ℕ) : ℝ :=
  aomotoPolyGeneral β (meixnerU c hc hc_inj) x m

theorem meixnerPoly_def {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (x m : Fin n → ℕ) :
    meixnerPoly β c hc hc_inj x m = aomotoPolyGeneral β (meixnerU c hc hc_inj) x m := (rfl)

end MatrixAndPolynomials

section DualParametersAndGeneralOrthogonality

/-- Dual parameter `c̄_j = (1 - |c|) / (1 - |c| + ∑ i, c_i u_{ij}^2)`. -/
def meixnerCBar {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (j : Fin n) : ℝ :=
  (1 - ∑ i, c i) / (1 - ∑ i, c i + ∑ i, c i * meixnerU c hc hc_inj i j ^ 2)

theorem meixnerCBar_def {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (j : Fin n) :
    meixnerCBar c hc hc_inj j =
      (1 - ∑ i, c i) / (1 - ∑ i, c i + ∑ i, c i * meixnerU c hc hc_inj i j ^ 2) := (rfl)

private lemma meixner_normSq_pos {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (j : Fin n) :
    0 < ∑ l, 1 / ((c l)⁻¹ - meixnerLam hc hc_inj j) ^ 2 := by
  refine Finset.sum_pos' (fun _ _ ↦ div_nonneg zero_le_one (sq_nonneg _))
    ⟨j, Finset.mem_univ j, ?_⟩
  have hne : (c j)⁻¹ - meixnerLam hc hc_inj j ≠ 0 :=
    sub_ne_zero.2 (meixnerLam_ne_pole hc hc_inj j j)
  positivity

theorem sum_mul_meixnerU {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (j : Fin n) :
    ∑ i, c i * meixnerU c hc hc_inj i j = ∑ i, c i - 1 := by
  have hterm : ∀ i, c i * meixnerU c hc hc_inj i j =
      c i - 1 / ((c i)⁻¹ - meixnerLam hc hc_inj j) := fun i ↦ by
    have hne : (c i)⁻¹ - meixnerLam hc hc_inj j ≠ 0 :=
      sub_ne_zero.2 (meixnerLam_ne_pole hc hc_inj i j)
    have hsw : meixnerLam hc hc_inj j - (c i)⁻¹ = -((c i)⁻¹ - meixnerLam hc hc_inj j) := by ring
    have hci : c i ≠ 0 := (hc i).ne'
    have h1m : 1 - c i * meixnerLam hc hc_inj j ≠ 0 := by
      have hmul : 1 - c i * meixnerLam hc hc_inj j =
          c i * ((c i)⁻¹ - meixnerLam hc hc_inj j) := by
        rw [mul_sub, mul_inv_cancel₀ hci]
      rw [hmul]
      exact mul_ne_zero hci hne
    rw [meixnerU_def, hsw, div_neg]
    field_simp [hne, hci, h1m]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, meixnerLam_secular]

theorem sum_mul_meixnerU_mul {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (j k : Fin n) :
    ∑ i, c i * meixnerU c hc hc_inj i j * meixnerU c hc hc_inj i k =
      (∑ i, c i - 1) + if j = k then
        meixnerLam hc hc_inj j * ∑ l, 1 / ((c l)⁻¹ - meixnerLam hc hc_inj j) ^ 2 else 0 := by
  let d : Fin n → ℝ := fun i ↦ (c i)⁻¹
  let lam : Fin n → ℝ := meixnerLam hc hc_inj
  have h1sub : ∀ i r, 1 - meixnerU c hc hc_inj i r = d i / (d i - lam r) := fun i r ↦ by
    have hne : d i - lam r ≠ 0 := sub_ne_zero.2 (meixnerLam_ne_pole hc hc_inj i r)
    have hsw : lam r - d i = -(d i - lam r) := by ring
    rw [meixnerU_def]; dsimp [d, lam] at hne hsw ⊢; rw [hsw, div_neg]; field_simp [hne]; ring
  have hprod : ∑ i, c i * (1 - meixnerU c hc hc_inj i j) * (1 - meixnerU c hc hc_inj i k) =
      1 + if j = k then lam j * ∑ l, 1 / (d l - lam j) ^ 2 else 0 := by
    have hsplit : ∀ i, c i * (1 - meixnerU c hc hc_inj i j) * (1 - meixnerU c hc hc_inj i k) =
        1 / (d i - lam k) + lam j * (1 / ((d i - lam j) * (d i - lam k))) := fun i ↦ by
      have hnj : d i - lam j ≠ 0 := sub_ne_zero.2 (meixnerLam_ne_pole hc hc_inj i j)
      have hnk : d i - lam k ≠ 0 := sub_ne_zero.2 (meixnerLam_ne_pole hc hc_inj i k)
      rw [h1sub i j, h1sub i k]; field_simp [hnj, hnk]
      rw [show c i * d i ^ 2 = d i by rw [sq, ← mul_assoc, mul_inv_cancel₀ (hc i).ne', one_mul]]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hNj := meixner_normSq_pos hc hc_inj j
    have hNk := meixner_normSq_pos hc hc_inj k
    have horth := rankOneSub_orth_cols (fun _ _ h ↦ hc_inj (inv_inj.mp h))
      (fun _ ↦ zero_lt_one) j k
    have hq : ∑ i, 1 / ((d i - lam j) * (d i - lam k)) =
        Real.sqrt (∑ l, 1 / (d l - lam j) ^ 2) * Real.sqrt (∑ l, 1 / (d l - lam k) ^ 2) *
          (if j = k then 1 else 0) := by
      rw [← horth, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [rankOneSubOrthVec_def, Real.sqrt_one]
      have hnj : d i - lam j ≠ 0 := sub_ne_zero.2 (meixnerLam_ne_pole hc hc_inj i j)
      have hnk : d i - lam k ≠ 0 := sub_ne_zero.2 (meixnerLam_ne_pole hc hc_inj i k)
      have hs1 : Real.sqrt (∑ l, 1 / (d l - lam j) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hNj).ne'
      have hs2 : Real.sqrt (∑ l, 1 / (d l - lam k) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hNk).ne'
      change 1 / ((d i - lam j) * (d i - lam k)) =
        Real.sqrt (∑ l, 1 / (d l - lam j) ^ 2) * Real.sqrt (∑ l, 1 / (d l - lam k) ^ 2) *
          ((1 / (d i - lam j)) / Real.sqrt (∑ l, 1 / (d l - lam j) ^ 2) *
            ((1 / (d i - lam k)) / Real.sqrt (∑ l, 1 / (d l - lam k) ^ 2)))
      field_simp [hnj, hnk]
    rw [meixnerLam_secular hc hc_inj k, hq]
    split_ifs with hjk
    · subst hjk; rw [mul_one, Real.mul_self_sqrt hNj.le]
    · simp
  have hexp : ∀ i, c i * (1 - meixnerU c hc hc_inj i j) * (1 - meixnerU c hc hc_inj i k) =
      c i - c i * meixnerU c hc hc_inj i j - c i * meixnerU c hc hc_inj i k +
        c i * meixnerU c hc hc_inj i j * meixnerU c hc hc_inj i k := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_mul_meixnerU] at hprod
  linarith

theorem meixnerCBar_eq_div {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (j : Fin n) :
    meixnerCBar c hc hc_inj j =
      (1 - ∑ i, c i) /
        (meixnerLam hc hc_inj j * ∑ l, 1 / ((c l)⁻¹ - meixnerLam hc hc_inj j) ^ 2) := by
  have h := sum_mul_meixnerU_mul c hc hc_inj j j
  simp only [ite_true] at h
  have hsq : ∑ i, c i * meixnerU c hc hc_inj i j ^ 2 = (∑ i, c i - 1) +
      meixnerLam hc hc_inj j * ∑ l, 1 / ((c l)⁻¹ - meixnerLam hc hc_inj j) ^ 2 := by
    simpa only [sq, mul_assoc] using h
  rw [meixnerCBar_def, hsq]; ring_nf

theorem meixnerCBar_pos {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1) (j : Fin n) :
    0 < meixnerCBar c hc hc_inj j := by
  rw [meixnerCBar_eq_div]
  exact div_pos (sub_pos.2 hc_sum)
    (mul_pos (meixnerLam_pos hc hc_inj hc_sum j) (meixner_normSq_pos hc hc_inj j))

theorem sum_meixnerCBar {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1) :
    ∑ j, meixnerCBar c hc hc_inj j = ∑ i, c i := by
  simp_rw [meixnerCBar_eq_div, div_eq_mul_inv, one_mul, ← Finset.mul_sum]
  have htr := rankOneSub_sum_inv_eig_normSq (fun _ _ h ↦ hc_inj (inv_inj.mp h))
    (fun _ ↦ zero_lt_one) (fun k ↦ inv_ne_zero (hc k).ne')
    (fun j ↦ (meixnerLam_pos hc hc_inj hc_sum j).ne')
    (by simpa using (sub_pos.2 hc_sum).ne')
  simp only [one_div, inv_inv] at htr
  have htr' : (∑ j, (meixnerLam hc hc_inj j *
      ∑ l, (((c l)⁻¹ - meixnerLam hc hc_inj j) ^ 2)⁻¹)⁻¹) = (∑ i, c i) / (1 - ∑ i, c i) := htr
  rw [htr']; exact mul_div_cancel₀ _ (sub_pos.2 hc_sum).ne'

theorem sum_meixnerCBar_lt_one {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1) :
    ∑ j, meixnerCBar c hc hc_inj j < 1 := by rwa [sum_meixnerCBar hc hc_inj hc_sum]

theorem sum_meixnerCBar_mul_meixnerU_mul {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1) (i i' : Fin n) :
    ∑ j, meixnerCBar c hc hc_inj j * meixnerU c hc hc_inj i j * meixnerU c hc hc_inj i' j =
      (∑ j, meixnerCBar c hc hc_inj j - 1) +
        if i = i' then (1 - ∑ k, meixnerCBar c hc hc_inj k) / c i else 0 := by
  have hspec := rankOneSub_spectral_entry (fun _ _ h ↦ hc_inj (inv_inj.mp h))
    (fun _ ↦ zero_lt_one) i i'
  change ∑ j, meixnerLam hc hc_inj j *
      rankOneSubOrthVec (fun l ↦ (c l)⁻¹) 1 (meixnerLam hc hc_inj j) i *
      rankOneSubOrthVec (fun l ↦ (c l)⁻¹) 1 (meixnerLam hc hc_inj j) i' =
    (if i = i' then (c i)⁻¹ else 0) - Real.sqrt 1 * Real.sqrt 1 at hspec
  have hsum_eq : ∑ j, meixnerCBar c hc hc_inj j * meixnerU c hc hc_inj i j *
      meixnerU c hc hc_inj i' j = (1 - ∑ l, c l) * ∑ j, meixnerLam hc hc_inj j *
        rankOneSubOrthVec (fun l ↦ (c l)⁻¹) 1 (meixnerLam hc hc_inj j) i *
        rankOneSubOrthVec (fun l ↦ (c l)⁻¹) 1 (meixnerLam hc hc_inj j) i' := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [meixnerCBar_eq_div, meixnerU_def, meixnerU_def, rankOneSubOrthVec_def,
      rankOneSubOrthVec_def]
    simp only [Real.sqrt_one, Pi.one_apply]
    have hNj := meixner_normSq_pos hc hc_inj j
    have hlam : meixnerLam hc hc_inj j ≠ 0 := (meixnerLam_pos hc hc_inj hc_sum j).ne'
    have hdi : (c i)⁻¹ - meixnerLam hc hc_inj j ≠ 0 :=
      sub_ne_zero.2 (meixnerLam_ne_pole hc hc_inj i j)
    have hdi' : (c i')⁻¹ - meixnerLam hc hc_inj j ≠ 0 :=
      sub_ne_zero.2 (meixnerLam_ne_pole hc hc_inj i' j)
    have hsw1 : meixnerLam hc hc_inj j - (c i)⁻¹ = -((c i)⁻¹ - meixnerLam hc hc_inj j) := by ring
    have hsw2 : meixnerLam hc hc_inj j - (c i')⁻¹ = -((c i')⁻¹ - meixnerLam hc hc_inj j) := by
      ring
    have hsne : Real.sqrt (∑ l, 1 / ((c l)⁻¹ - meixnerLam hc hc_inj j) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.2 hNj).ne'
    rw [hsw1, hsw2]; nth_rw 1 [← Real.mul_self_sqrt hNj.le]; field_simp [hlam, hsne, hdi, hdi']
  rw [hsum_eq, hspec, sum_meixnerCBar hc hc_inj hc_sum]
  simp only [Real.sqrt_one, mul_one]
  split_ifs with hii'
  · subst hii'; rw [div_eq_mul_inv]; ring
  · ring

theorem sum_meixnerCBar_mul_meixnerU {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1) (i : Fin n) :
    ∑ j, meixnerCBar c hc hc_inj j * meixnerU c hc hc_inj i j =
      ∑ j, meixnerCBar c hc hc_inj j - 1 := by
  have h1 : (∑ i', c i' - 1) * ∑ j, meixnerCBar c hc hc_inj j * meixnerU c hc hc_inj i j =
      (∑ i', c i' - 1) * (∑ j, meixnerCBar c hc hc_inj j - 1) := by
    calc _ = ∑ j, (meixnerCBar c hc hc_inj j * meixnerU c hc hc_inj i j) *
            ∑ i', c i' * meixnerU c hc hc_inj i' j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sum_mul_meixnerU c hc hc_inj j, mul_comm]
      _ = ∑ i', c i' * ∑ j,
            meixnerCBar c hc hc_inj j * meixnerU c hc hc_inj i j * meixnerU c hc hc_inj i' j := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i', c i' * ((∑ j, meixnerCBar c hc hc_inj j - 1) +
            if i = i' then (1 - ∑ k, meixnerCBar c hc hc_inj k) / c i else 0) :=
          Finset.sum_congr rfl fun i' _ ↦
            by rw [sum_meixnerCBar_mul_meixnerU_mul hc hc_inj hc_sum i i']
      _ = (∑ i', c i') * (∑ j, meixnerCBar c hc hc_inj j - 1) +
            c i * ((1 - ∑ k, meixnerCBar c hc hc_inj k) / c i) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
          rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [eq_comm]
      _ = _ := by rw [mul_div_cancel₀ _ (hc i).ne', sum_meixnerCBar hc hc_inj hc_sum]; ring
  exact mul_left_cancel₀ (sub_ne_zero.2 hc_sum.ne) h1

/-- Dual negative multinomial weight `W̄(m, β, c̄)`. -/
def meixnerDualWeight {n : ℕ} (β : ℝ) (cBar : Fin n → ℝ) (m : Fin n → ℕ) : ℝ :=
  ((ascPochhammer ℝ (∑ j, m j)).eval β * ∏ j, cBar j ^ m j) / (∏ j, ((m j).factorial : ℝ))

theorem meixnerDualWeight_def {n : ℕ} (β : ℝ) (cBar : Fin n → ℝ) (m : Fin n → ℕ) :
    meixnerDualWeight β cBar m =
      ((ascPochhammer ℝ (∑ j, m j)).eval β * ∏ j, cBar j ^ m j) /
        (∏ j, ((m j).factorial : ℝ)) := (rfl)

theorem meixnerDualWeight_pos {n : ℕ} {β : ℝ} (hβ : 0 < β) {cBar : Fin n → ℝ}
    (hc : ∀ j, 0 < cBar j) (m : Fin n → ℕ) : 0 < meixnerDualWeight β cBar m := by
  rw [meixnerDualWeight_def]
  have := ascPochhammer_pos (∑ j, m j) β hβ
  have : 0 < ∏ j, cBar j ^ m j := Finset.prod_pos fun j _ ↦ pow_pos (hc j) _
  have : 0 < ∏ j, ((m j).factorial : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.2 (Nat.factorial_pos _)
  positivity

theorem meixnerDualWeight_eq_meixnerWeight_div {n : ℕ} (β : ℝ) (cBar : Fin n → ℝ)
    (hsum : ∑ j, cBar j < 1) (m : Fin n → ℕ) :
    meixnerDualWeight β cBar m = meixnerWeight β cBar m / (1 - ∑ j, cBar j) ^ β := by
  rw [meixnerDualWeight_def, meixnerWeight_def]
  have hpos : (1 - ∑ j, cBar j) ^ β ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.2 hsum) β).ne'
  field_simp

theorem hasSum_meixnerDualWeight {n : ℕ} {β : ℝ} (hβ : 0 < β) {cBar : Fin n → ℝ}
    (hc : ∀ j, 0 ≤ cBar j) (hc_sum : ∑ j, cBar j < 1) :
    HasSum (meixnerDualWeight β cBar) ((1 - ∑ j, cBar j) ^ (-β)) := by
  rw [Real.rpow_neg (sub_pos.2 hc_sum).le, ← one_div]
  exact ((hasSum_meixnerWeight hβ hc hc_sum).div_const
    ((1 - ∑ j, cBar j) ^ β)).congr_fun fun m ↦ meixnerDualWeight_eq_meixnerWeight_div _ _ hc_sum m

theorem tsum_meixnerDualWeight {n : ℕ} {β : ℝ} (hβ : 0 < β) {cBar : Fin n → ℝ}
    (hc : ∀ j, 0 ≤ cBar j) (hc_sum : ∑ j, cBar j < 1) :
    ∑' m, meixnerDualWeight β cBar m = (1 - ∑ j, cBar j) ^ (-β) :=
  (hasSum_meixnerDualWeight hβ hc hc_sum).tsum_eq

private lemma ascPochhammer_mul_ascPochhammer_span (a b : ℕ) :
    ∃ f : ℕ → ℝ, ascPochhammer ℝ a * ascPochhammer ℝ b =
      ∑ k ∈ Finset.range (a + b + 1), Polynomial.C (f k) * ascPochhammer ℝ k := by
  induction b with
  | zero =>
    refine ⟨fun k ↦ if k = a then 1 else 0, ?_⟩
    rw [ascPochhammer_zero, mul_one, Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [hka]
    · intro ha; exact absurd (Finset.mem_range.2 (by omega)) ha
  | succ b ih =>
    rcases ih with ⟨f, hf⟩
    have hstep : ∀ k : ℕ, ascPochhammer ℝ k * (Polynomial.X + (b : Polynomial ℝ)) =
        ascPochhammer ℝ (k + 1) + Polynomial.C ((b : ℝ) - k) * ascPochhammer ℝ k := fun k ↦ by
      rw [ascPochhammer_succ_right, map_sub, map_natCast, map_natCast]; ring
    rw [ascPochhammer_succ_right, ← mul_assoc, hf, Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range (a + b + 1),
        Polynomial.C (f k) * ascPochhammer ℝ k * (Polynomial.X + (b : Polynomial ℝ)) =
          Polynomial.C (f k) * ascPochhammer ℝ (k + 1) +
            Polynomial.C (f k * ((b : ℝ) - k)) * ascPochhammer ℝ k := fun k _ ↦ by
      rw [mul_assoc, hstep k, mul_add, ← mul_assoc, ← map_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    refine ⟨fun k ↦ (if k < a + b + 1 then f k * ((b : ℝ) - k) else 0) +
      (if 0 < k ∧ k - 1 < a + b + 1 then f (k - 1) else 0), ?_⟩
    have hshift : (∑ k ∈ Finset.range (a + b + 1),
          Polynomial.C (f k) * ascPochhammer ℝ (k + 1)) =
        ∑ k ∈ Finset.range (a + (b + 1) + 1),
          Polynomial.C (if 0 < k ∧ k - 1 < a + b + 1 then f (k - 1) else 0) *
            ascPochhammer ℝ k := by
      rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega]
      nth_rw 2 [Finset.sum_range_succ']
      simp only [lt_self_iff_false, false_and, ite_false, map_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_range.1 hk
        simp only [Nat.succ_pos k, hk', true_and, ite_true, Nat.add_sub_cancel]
    have hkeep : (∑ k ∈ Finset.range (a + b + 1),
          Polynomial.C (f k * ((b : ℝ) - k)) * ascPochhammer ℝ k) =
        ∑ k ∈ Finset.range (a + (b + 1) + 1),
          Polynomial.C (if k < a + b + 1 then f k * ((b : ℝ) - k) else 0) *
            ascPochhammer ℝ k := by
      rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega]
      nth_rw 2 [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ite_false, map_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by simp only [Finset.mem_range.1 hk, ite_true]
    rw [hshift, hkeep, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_add, add_mul, add_comm]

private lemma prod_sum_piFinset_meixner {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (s : ι → Finset α) (f : ι → α → R) :
    (∏ i : ι, ∑ a ∈ s i, f i a) = ∑ g ∈ Fintype.piFinset s, ∏ i : ι, f i (g i) := by
  have hcoe : ∀ i : ι, (∑ a ∈ s i, f i a) = ∑ a : ↥(s i), f i a.1 :=
    fun i ↦ (Finset.sum_coe_sort (s i) (f i)).symm
  simp_rw [hcoe]; rw [Fintype.prod_sum]
  let e : ((i : ι) → ↥(s i)) ≃ ↥(Fintype.piFinset s) :=
    { toFun := fun g ↦ ⟨fun i ↦ (g i).1, Fintype.mem_piFinset.2 fun i ↦ (g i).2⟩
      invFun := fun g i ↦ ⟨g.1 i, (Fintype.mem_piFinset.1 g.2) i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.sum_equiv e _ (fun g ↦ ∏ i : ι, f i (g.1 i)) fun _ ↦ rfl).trans
    (Finset.sum_attach (Fintype.piFinset s) fun g ↦ ∏ i : ι, f i (g i))

private lemma prod_neg_pow {n : ℕ} (f : Fin n → ℝ) (t : Fin n → ℕ) :
    (∏ i, (-f i) ^ t i) = (-1 : ℝ) ^ (∑ i, t i) * ∏ i, f i ^ t i := by
  calc (∏ i, (-f i) ^ t i) = ∏ i, (-1 : ℝ) ^ t i * f i ^ t i :=
        Finset.prod_congr rfl fun i _ ↦ neg_pow _ _
    _ = (-1 : ℝ) ^ (∑ i, t i) * ∏ i, f i ^ t i := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma prod_descFactorial_div_prod_factorial {n : ℕ} (y t : Fin n → ℕ) :
    (∏ i, ((y i + t i).descFactorial (t i) : ℝ)) / (∏ i, ((y i + t i).factorial : ℝ)) =
      (∏ i, ((y i).factorial : ℝ))⁻¹ := by
  rw [← Finset.prod_div_distrib, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmul : ((y i).factorial : ℝ) * ((y i + t i).descFactorial (t i) : ℝ) =
      ((y i + t i).factorial : ℝ) := by
    exact_mod_cast (by simpa [Nat.add_sub_cancel] using
      Nat.factorial_mul_descFactorial (Nat.le_add_left (t i) (y i)))
  have hd1 : ((y i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hd2 : ((y i + t i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← hmul]; field_simp

private lemma hasSum_meixnerWeight_mul_prod_pochhammer {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hc_sum : ∑ i, c i < 1) (t : Fin n → ℕ) :
    HasSum (fun x : Fin n → ℕ ↦
        meixnerWeight β c x * ∏ i, (ascPochhammer ℝ (t i)).eval (-(x i : ℝ)))
      ((ascPochhammer ℝ (∑ i, t i)).eval β * (-1 : ℝ) ^ (∑ i, t i) *
        (∏ i, c i ^ t i) / (1 - ∑ i, c i) ^ (∑ i, t i)) := by
  let S : ℕ := ∑ i, t i
  have hsum_shift := (hasSum_meixnerWeight (by positivity : 0 < β + S)
    (fun i ↦ (hc i).le) hc_sum).mul_left
    ((ascPochhammer ℝ S).eval β * (-1 : ℝ) ^ S * (∏ i, c i ^ t i) / (1 - ∑ i, c i) ^ S)
  rw [mul_one] at hsum_shift
  let emb : (Fin n → ℕ) → (Fin n → ℕ) := fun y i ↦ y i + t i
  have hemb_inj : Function.Injective emb := fun y₁ y₂ h ↦ by
    ext i; have hi := congrFun h i; dsimp [emb] at hi; omega
  rw [← hemb_inj.hasSum_iff (f := fun x : Fin n → ℕ ↦
      meixnerWeight β c x * ∏ i, (ascPochhammer ℝ (t i)).eval (-(x i : ℝ)))]
  · refine hsum_shift.congr_fun fun y ↦ ?_
    simp only [Function.comp_apply, emb, meixnerWeight_def]
    have hpoch_sum : (ascPochhammer ℝ (∑ i, (y i + t i))).eval β =
        (ascPochhammer ℝ S).eval β * (ascPochhammer ℝ (∑ i, y i)).eval (β + S) := by
      rw [show ∑ i, (y i + t i) = S + ∑ i, y i by simp [S, Finset.sum_add_distrib, add_comm],
        ← ascPochhammer_mul]
      simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast]
    have hpow_c : (∏ i, c i ^ (y i + t i)) = (∏ i, c i ^ y i) * (∏ i, c i ^ t i) := by
      simp_rw [pow_add, Finset.prod_mul_distrib]
    have hpoch_x : (∏ i, (ascPochhammer ℝ (t i)).eval (-((y i + t i : ℕ) : ℝ))) =
        (-1 : ℝ) ^ S * ∏ i, ((y i + t i).descFactorial (t i) : ℝ) := by
      simp_rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, S]
    have hrpow : (1 - ∑ i, c i) ^ (β + S) = (1 - ∑ i, c i) ^ β * (1 - ∑ i, c i) ^ S := by
      rw [Real.rpow_add (sub_pos.2 hc_sum), Real.rpow_natCast]
    have h1c_ne : (1 - ∑ i, c i) ^ S ≠ 0 := pow_ne_zero _ (sub_pos.2 hc_sum).ne'
    have hy_fac := prod_factorial_ne_zero y
    have hyt_fac := prod_factorial_ne_zero (fun i ↦ y i + t i)
    rw [hpoch_sum, hpow_c, hpoch_x, hrpow]
    calc _ = (ascPochhammer ℝ S).eval β * (-1 : ℝ) ^ S * (∏ i, c i ^ t i) *
            ((ascPochhammer ℝ (∑ i, y i)).eval (β + ↑S) * (∏ i, c i ^ y i)) *
            (1 - ∑ i, c i) ^ β * ((∏ i, ((y i + t i).descFactorial (t i) : ℝ)) /
              (∏ i, ((y i + t i).factorial : ℝ))) := by ring
      _ = _ := by rw [prod_descFactorial_div_prod_factorial]; field_simp
  · intro x hx
    have hlt : ∃ i, x i < t i := by
      by_contra hall; push Not at hall
      exact hx ⟨fun i ↦ x i - t i, by ext i; exact Nat.sub_add_cancel (hall i)⟩
    rcases hlt with ⟨i, hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ascPochhammer_eval_neg_natCast_of_lt hi),
      mul_zero]

private lemma sum_multinomialDist_mul_prod_pochhammer {n N : ℕ} {c : Fin n → ℝ}
    (hc_sum : ∑ i, c i < 1) (t : Fin n → ℕ) (ht : ∑ i, t i ≤ N) :
    ∑ x : Site n N, multinomialDist (fun i ↦ -c i / (1 - ∑ l, c l)) x *
        ∏ i, (ascPochhammer ℝ (t i)).eval (-(x.val i : ℝ)) =
      (ascPochhammer ℝ (∑ i, t i)).eval (-(N : ℝ)) * (-1 : ℝ) ^ (∑ i, t i) *
        (∏ i, c i ^ t i) / (1 - ∑ i, c i) ^ (∑ i, t i) := by
  let S : ℕ := ∑ i, t i
  let η : Fin n → ℝ := fun i ↦ -c i / (1 - ∑ l, c l)
  have h1c_ne : 1 - ∑ l, c l ≠ 0 := (sub_pos.2 hc_sum).ne'
  have h1η : 1 - ∑ i, η i = (1 - ∑ l, c l)⁻¹ := by
    have hs : ∑ i, η i = -(∑ i, c i) / (1 - ∑ l, c l) := by
      simp only [η, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hs]; field_simp; ring
  let inc : Site n (N - S) → Site n N := fun y ↦ ⟨fun i ↦ y.val i + t i, by
    have hy := y.sum_le; rw [Finset.sum_add_distrib]; change ∑ i, y.val i + S ≤ N; omega⟩
  have hinc_inj : Function.Injective inc := fun y₁ y₂ h ↦ by
    ext i; have hi := congrFun (congrArg Site.val h) i; dsimp [inc] at hi; omega
  have hzero : ∀ x : Site n N, x ∉ Set.range inc →
      multinomialDist η x * ∏ i, (ascPochhammer ℝ (t i)).eval (-(x.val i : ℝ)) = 0 := by
    intro x hx
    have hlt : ∃ i, x.val i < t i := by
      by_contra hall; push Not at hall
      refine hx ⟨⟨fun i ↦ x.val i - t i, ?_⟩, by ext i; exact Nat.sub_add_cancel (hall i)⟩
      rw [Finset.sum_tsub_distrib _ fun i _ ↦ hall i]; have := x.sum_le; change _ - S ≤ _; omega
    rcases hlt with ⟨i, hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ascPochhammer_eval_neg_natCast_of_lt hi),
      mul_zero]
  rw [(Finset.sum_of_injOn inc (fun _ _ _ _ h ↦ hinc_inj h) (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ hx ↦ hzero x fun ⟨y, hy⟩ ↦ hx ⟨y, Finset.mem_coe.2 (Finset.mem_univ y), hy⟩)
      fun _ _ ↦ rfl).symm]
  have hterm : ∀ y : Site n (N - S),
      multinomialDist η (inc y) * ∏ i, (ascPochhammer ℝ (t i)).eval (-((inc y).val i : ℝ)) =
        ((ascPochhammer ℝ S).eval (-(N : ℝ)) * (-1 : ℝ) ^ S * (∏ i, c i ^ t i) /
          (1 - ∑ l, c l) ^ S) * multinomialDist η y := fun y ↦ by
    rw [multinomialDist_def, multinomialDist_def, siteMultiChoose_eq_div, siteMultiChoose_eq_div]
    have hrem : N - ∑ i, (inc y).val i = (N - S) - ∑ i, y.val i := by
      have : ∑ i, (inc y).val i = ∑ i, y.val i + S := by
        dsimp [inc]; simp [Finset.sum_add_distrib, S]
      omega
    have hpoch_y : (∏ i, (ascPochhammer ℝ (t i)).eval (-((inc y).val i : ℝ))) =
        (-1 : ℝ) ^ S * ∏ i, ((y.val i + t i).descFactorial (t i) : ℝ) := by
      dsimp [inc]
      simp_rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, S]
    have hpoch_N : (ascPochhammer ℝ S).eval (-(N : ℝ)) =
        (-1 : ℝ) ^ S * ((N.factorial : ℝ) / ((N - S).factorial : ℝ)) := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
      have hmulR : ((N - S).factorial : ℝ) * (N.descFactorial S : ℝ) = (N.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_mul_descFactorial ht
      have hd : ((N - S).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      congr 1; exact (eq_div_iff hd).2 (by linarith)
    have hpow_eta : (∏ i, η i ^ (inc y).val i) = (∏ i, η i ^ y.val i) *
        ((-1 : ℝ) ^ S * (∏ i, c i ^ t i) / (1 - ∑ l, c l) ^ S) := by
      dsimp [inc, η]
      simp only [pow_add, div_pow, Finset.prod_mul_distrib, Finset.prod_div_distrib,
        prod_neg_pow, Finset.prod_pow_eq_pow_sum, S]
    have hd1 := prod_factorial_ne_zero y.val
    have hd2 := prod_factorial_ne_zero (fun i ↦ y.val i + t i)
    have hd3 : ((N - S).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hd4 : ((N - S - ∑ i, y.val i).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h1c_pow : (1 - ∑ l, c l) ^ S ≠ 0 := pow_ne_zero _ h1c_ne
    have hneg_sq : (-1 : ℝ) ^ S * (-1 : ℝ) ^ S = 1 := by rw [← mul_pow]; norm_num
    rw [hrem, hpoch_y, hpoch_N, hpow_eta]
    dsimp only [inc]
    calc _ = (N.factorial : ℝ) * ((-1 : ℝ) ^ S * (-1 : ℝ) ^ S) * (∏ i, c i ^ t i) /
            (1 - ∑ l, c l) ^ S *
            ((1 - ∑ i, η i) ^ (N - S - ∑ i, y.val i) * (∏ i, η i ^ y.val i)) /
            ((N - S - ∑ i, y.val i).factorial : ℝ) *
            ((∏ i, ((y.val i + t i).descFactorial (t i) : ℝ)) /
              (∏ i, ((y.val i + t i).factorial : ℝ))) := by ring
      _ = _ := by
          rw [hneg_sq, prod_descFactorial_div_prod_factorial,
            mul_right_comm ((-1 : ℝ) ^ S) ((N.factorial : ℝ) / ((N - S).factorial : ℝ))
              ((-1 : ℝ) ^ S),
            hneg_sq, one_mul]
          field_simp
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.mul_sum, sum_multinomialDist_eq_one η,
    mul_one]

theorem ascPochhammer_eval_mul_aomotoPolyGeneral {n : ℕ} (β : ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (x m : Fin n → ℕ)
    (hβ : ∀ k ≤ ∑ j, m j, (ascPochhammer ℝ k).eval β ≠ 0) :
    (ascPochhammer ℝ (∑ j, m j)).eval β * aomotoPolyGeneral β u x m =
      ∑ c ∈ cMatFinset n (∑ j, m j),
        (∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(x i : ℝ))) *
          (∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ))) *
          (ascPochhammer ℝ (∑ j, m j - ∑ i, ∑ j, c i j)).eval
            (β + ((∑ i, ∑ j, c i j : ℕ) : ℝ)) *
          ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ))) := by
  rw [aomotoPolyGeneral_eq_sum_of_le (B := ∑ j, m j) β u x m (min_le_right _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcM : ∑ i, ∑ j, c i j ≤ ∑ j, m j := (mem_cMatFinset c).1 hc
  have hsplit : (ascPochhammer ℝ (∑ j, m j)).eval β =
      (ascPochhammer ℝ (∑ i, ∑ j, c i j)).eval β *
        (ascPochhammer ℝ (∑ j, m j - ∑ i, ∑ j, c i j)).eval
          (β + ((∑ i, ∑ j, c i j : ℕ) : ℝ)) := by
    nth_rw 1 [← Nat.add_sub_cancel' hcM, ← ascPochhammer_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
  have hden : (ascPochhammer ℝ (∑ i, ∑ j, c i j)).eval β ≠ 0 := hβ _ hcM
  rw [aomotoTerm_def, hsplit]
  change (ascPochhammer ℝ (∑ i, ∑ j, c i j)).eval β *
      (ascPochhammer ℝ (∑ j, m j - ∑ i, ∑ j, c i j)).eval
        (β + ((∑ i, ∑ j, c i j : ℕ) : ℝ)) * _ = _
  field_simp

/-- General orthogonality theorem for Aomoto–Gelfand polynomials under negative multinomial
weights. -/
theorem meixnerOrth_general {n : ℕ} {β : ℝ} (hβ : 0 < β) {c cDual : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_sum : ∑ i, c i < 1) (hcDual : ∀ j, 0 < cDual j)
    (_hcDual_sum : ∑ j, cDual j < 1) (u : Matrix (Fin n) (Fin n) ℝ)
    (hRowSum : ∀ j, ∑ i, c i * u i j = ∑ i, c i - 1)
    (hOrthCol : ∀ j k, ∑ i, c i * u i j * u i k =
      (∑ i, c i - 1) + if j = k then (1 - ∑ i, c i) / cDual j else 0)
    (m m' : Fin n → ℕ) :
    HasSum (fun x : Fin n → ℕ ↦
        meixnerWeight β c x * aomotoPolyGeneral β u x m * aomotoPolyGeneral β u x m')
      (if m = m' then (meixnerDualWeight β cDual m)⁻¹ else 0) := by
  classical
  let M : ℕ := ∑ j, m j
  let M' : ℕ := ∑ j, m' j
  let fExp : (Fin n → Fin n → ℕ) → (Fin n → Fin n → ℕ) → Fin n → ℕ → ℝ := fun c₀ c₁ i ↦
    (ascPochhammer_mul_ascPochhammer_span (∑ j, c₀ i j) (∑ j, c₁ i j)).choose
  have hfExp : ∀ c₀ c₁ i,
      ascPochhammer ℝ (∑ j, c₀ i j) * ascPochhammer ℝ (∑ j, c₁ i j) =
        ∑ k ∈ Finset.range (∑ j, c₀ i j + ∑ j, c₁ i j + 1),
          Polynomial.C (fExp c₀ c₁ i k) * ascPochhammer ℝ k := fun c₀ c₁ i ↦
    (ascPochhammer_mul_ascPochhammer_span (∑ j, c₀ i j) (∑ j, c₁ i j)).choose_spec
  let piRange : (Fin n → Fin n → ℕ) → (Fin n → Fin n → ℕ) → Finset (Fin n → ℕ) :=
    fun c₀ c₁ ↦ Fintype.piFinset fun i ↦ Finset.range (∑ j, c₀ i j + ∑ j, c₁ i j + 1)
  let polyBeta : (Fin n → Fin n → ℕ) → (Fin n → Fin n → ℕ) → Polynomial ℝ := fun c₀ c₁ ↦
    (ascPochhammer ℝ (M - ∑ i, ∑ j, c₀ i j)).comp
        (Polynomial.X + Polynomial.C ((∑ i, ∑ j, c₀ i j : ℕ) : ℝ)) *
      (ascPochhammer ℝ (M' - ∑ i, ∑ j, c₁ i j)).comp
        (Polynomial.X + Polynomial.C ((∑ i, ∑ j, c₁ i j : ℕ) : ℝ))
  let constCoeff : (Fin n → Fin n → ℕ) → (Fin n → Fin n → ℕ) → (Fin n → ℕ) → ℝ :=
    fun c₀ c₁ t ↦
      (∏ j, (ascPochhammer ℝ (∑ i, c₀ i j)).eval (-(m j : ℝ))) *
        (∏ j, (ascPochhammer ℝ (∑ i, c₁ i j)).eval (-(m' j : ℝ))) *
        ((∏ i, ∏ j, u i j ^ c₀ i j) / (∏ i, ∏ j, ((c₀ i j).factorial : ℝ))) *
        ((∏ i, ∏ j, u i j ^ c₁ i j) / (∏ i, ∏ j, ((c₁ i j).factorial : ℝ))) *
        (∏ i, fExp c₀ c₁ i (t i))
  let P_LHS : Polynomial ℝ :=
    ∑ c₀ ∈ cMatFinset n M, ∑ c₁ ∈ cMatFinset n M', ∑ t ∈ piRange c₀ c₁,
      polyBeta c₀ c₁ * Polynomial.C (constCoeff c₀ c₁ t) * (ascPochhammer ℝ (∑ i, t i) *
        Polynomial.C ((-1 : ℝ) ^ (∑ i, t i) * (∏ i, c i ^ t i) / (1 - ∑ i, c i) ^ (∑ i, t i)))
  let P_RHS : Polynomial ℝ := if m = m' then
    Polynomial.C ((∏ j, ((m j).factorial : ℝ)) / ∏ j, cDual j ^ m j) * ascPochhammer ℝ M else 0
  have hRHS_eval : ∀ (b : ℝ), (∀ k ≤ M, (ascPochhammer ℝ k).eval b ≠ 0) →
      (∀ k ≤ M', (ascPochhammer ℝ k).eval b ≠ 0) →
      P_RHS.eval b = (ascPochhammer ℝ M).eval b * (ascPochhammer ℝ M').eval b *
        if m = m' then (meixnerDualWeight b cDual m)⁻¹ else 0 := by
    intro b hbM _
    by_cases hmm' : m = m'
    · subst hmm'
      simp only [P_RHS, ite_true, Polynomial.eval_mul, Polynomial.eval_C, meixnerDualWeight_def,
        inv_div, show M' = M from rfl]
      have := hbM M (le_refl M)
      have : (∏ j, cDual j ^ m j) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (hcDual j).ne'
      change (∏ j, ((m j).factorial : ℝ)) / (∏ j, cDual j ^ m j) *
          (ascPochhammer ℝ M).eval b = (ascPochhammer ℝ M).eval b * (ascPochhammer ℝ M).eval b *
          ((∏ j, ((m j).factorial : ℝ)) / ((ascPochhammer ℝ M).eval b * ∏ j, cDual j ^ m j))
      field_simp
    · simp [P_RHS, hmm']
  have hprod_expand : ∀ (b : ℝ) (x : Fin n → ℕ),
      (∀ k ≤ M, (ascPochhammer ℝ k).eval b ≠ 0) →
      (∀ k ≤ M', (ascPochhammer ℝ k).eval b ≠ 0) →
      ((ascPochhammer ℝ M).eval b * aomotoPolyGeneral b u x m) *
        ((ascPochhammer ℝ M').eval b * aomotoPolyGeneral b u x m') =
        ∑ c₀ ∈ cMatFinset n M, ∑ c₁ ∈ cMatFinset n M', ∑ t ∈ piRange c₀ c₁,
          ((polyBeta c₀ c₁).eval b * constCoeff c₀ c₁ t) *
            ∏ i, (ascPochhammer ℝ (t i)).eval (-(x i : ℝ)) := by
    intro b x hbM hbM'
    rw [ascPochhammer_eval_mul_aomotoPolyGeneral b u x m hbM,
      ascPochhammer_eval_mul_aomotoPolyGeneral b u x m' hbM', Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₀ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    have hx_prod : (∏ i, (ascPochhammer ℝ (∑ j, c₀ i j)).eval (-(x i : ℝ))) *
          (∏ i, (ascPochhammer ℝ (∑ j, c₁ i j)).eval (-(x i : ℝ))) =
        ∑ t ∈ piRange c₀ c₁, (∏ i, fExp c₀ c₁ i (t i)) *
          ∏ i, (ascPochhammer ℝ (t i)).eval (-(x i : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      have hi_eq : ∀ i, (ascPochhammer ℝ (∑ j, c₀ i j)).eval (-(x i : ℝ)) *
            (ascPochhammer ℝ (∑ j, c₁ i j)).eval (-(x i : ℝ)) =
          ∑ k ∈ Finset.range (∑ j, c₀ i j + ∑ j, c₁ i j + 1),
            fExp c₀ c₁ i k * (ascPochhammer ℝ k).eval (-(x i : ℝ)) := fun i ↦ by
        simpa only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C] using
          congrArg (fun p : Polynomial ℝ ↦ p.eval (-(x i : ℝ))) (hfExp c₀ c₁ i)
      simp_rw [hi_eq]; rw [prod_sum_piFinset_meixner]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.prod_mul_distrib
    have hbe : (ascPochhammer ℝ (M - ∑ i, ∑ j, c₀ i j)).eval (b + ((∑ i, ∑ j, c₀ i j : ℕ) : ℝ)) *
          (ascPochhammer ℝ (M' - ∑ i, ∑ j, c₁ i j)).eval (b + ((∑ i, ∑ j, c₁ i j : ℕ) : ℝ)) =
        (polyBeta c₀ c₁).eval b := by
      simp only [polyBeta, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
    calc _ = (polyBeta c₀ c₁).eval b *
            ((∏ j, (ascPochhammer ℝ (∑ i, c₀ i j)).eval (-(m j : ℝ))) *
              (∏ j, (ascPochhammer ℝ (∑ i, c₁ i j)).eval (-(m' j : ℝ))) *
              ((∏ i, ∏ j, u i j ^ c₀ i j) / (∏ i, ∏ j, ((c₀ i j).factorial : ℝ))) *
              ((∏ i, ∏ j, u i j ^ c₁ i j) / (∏ i, ∏ j, ((c₁ i j).factorial : ℝ)))) *
            ((∏ i, (ascPochhammer ℝ (∑ j, c₀ i j)).eval (-(x i : ℝ))) *
              (∏ i, (ascPochhammer ℝ (∑ j, c₁ i j)).eval (-(x i : ℝ)))) := by
          rw [← hbe]; ring
      _ = _ := by
          rw [hx_prod, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by dsimp [constCoeff]; ring
  have hLHS_hasSum : HasSum (fun x : Fin n → ℕ ↦ meixnerWeight β c x *
        ((ascPochhammer ℝ M).eval β * aomotoPolyGeneral β u x m) *
        ((ascPochhammer ℝ M').eval β * aomotoPolyGeneral β u x m')) (P_LHS.eval β) := by
    have hβne : ∀ k : ℕ, (ascPochhammer ℝ k).eval β ≠ 0 := fun k ↦ (ascPochhammer_pos k β hβ).ne'
    have hfun : (fun x : Fin n → ℕ ↦ meixnerWeight β c x *
          ((ascPochhammer ℝ M).eval β * aomotoPolyGeneral β u x m) *
          ((ascPochhammer ℝ M').eval β * aomotoPolyGeneral β u x m')) =
        fun x ↦ ∑ c₀ ∈ cMatFinset n M, ∑ c₁ ∈ cMatFinset n M', ∑ t ∈ piRange c₀ c₁,
          ((polyBeta c₀ c₁).eval β * constCoeff c₀ c₁ t) *
            (meixnerWeight β c x * ∏ i, (ascPochhammer ℝ (t i)).eval (-(x i : ℝ))) := by
      ext x; rw [mul_assoc, hprod_expand β x (fun k _ ↦ hβne k) (fun k _ ↦ hβne k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₀ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hfun]; simp only [P_LHS, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine hasSum_sum fun c₀ _ ↦ hasSum_sum fun c₁ _ ↦ hasSum_sum fun t _ ↦ ?_
    convert (hasSum_meixnerWeight_mul_prod_pochhammer hβ hc hc_sum t).mul_left
      ((polyBeta c₀ c₁).eval β * constCoeff c₀ c₁ t) using 1
    ring
  have hpeq : P_LHS = P_RHS := by
    refine Polynomial.eq_of_infinite_eval_eq P_LHS P_RHS ?_
    have hsubset : Set.range (fun k : ℕ ↦ -(((k + (M + M') : ℕ) : ℝ))) ⊆
        { x : ℝ | P_LHS.eval x = P_RHS.eval x } := by
      rintro _ ⟨k, rfl⟩
      let N : ℕ := k + (M + M')
      have hNM : M ≤ N := by dsimp [N]; omega
      have hNM' : M' ≤ N := by dsimp [N]; omega
      let η : Fin n → ℝ := fun i ↦ -c i / (1 - ∑ l, c l)
      let pBar : Fin n → ℝ := fun j ↦ -cDual j
      have h1c_ne : 1 - ∑ l, c l ≠ 0 := (sub_pos.2 hc_sum).ne'
      have hEtaRow : ∀ j, ∑ i, η i * u i j = 1 := fun j ↦ by
        have hs : ∑ i, η i * u i j = -(∑ i, c i * u i j) / (1 - ∑ l, c l) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp [η]; ring
        rw [hs, hRowSum j]; field_simp; ring
      have hEtaOrth : ∀ j k, ∑ i, η i * u i j * u i k =
          if j = k then 1 + (pBar j)⁻¹ else 1 := fun j k ↦ by
        have hs : ∑ i, η i * u i j * u i k = -(∑ i, c i * u i j * u i k) / (1 - ∑ l, c l) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp [η]; ring
        rw [hs, hOrthCol j k]
        split_ifs with hjk
        · subst hjk; have := (hcDual j).ne'; dsimp [pBar]; field_simp; ring
        · field_simp; ring
      have horth := finiteGenPoly_orthogonality (N := N) η u pBar hEtaRow hEtaOrth
        (fun j ↦ neg_ne_zero.2 (hcDual j).ne') ⟨m, hNM⟩ ⟨m', hNM'⟩
      have horth' :
          (∑ x : Site n N, multinomialDist η x *
            ((ascPochhammer ℝ M).eval (-(N : ℝ)) * aomotoPolyGeneral (-(N : ℝ)) u x.val m) *
            ((ascPochhammer ℝ M').eval (-(N : ℝ)) * aomotoPolyGeneral (-(N : ℝ)) u x.val m')) =
            P_RHS.eval (-(N : ℝ)) := by
        have hLHS_eq :
            (∑ x : Site n N, multinomialDist η x *
              ((ascPochhammer ℝ M).eval (-(N : ℝ)) * aomotoPolyGeneral (-(N : ℝ)) u x.val m) *
              ((ascPochhammer ℝ M').eval (-(N : ℝ)) *
                aomotoPolyGeneral (-(N : ℝ)) u x.val m')) =
              ((ascPochhammer ℝ M).eval (-(N : ℝ)) * (ascPochhammer ℝ M').eval (-(N : ℝ))) *
                ∑ x : Site n N, multinomialDist η x *
                  aomotoPolyFinite N u x.val m * aomotoPolyFinite N u x.val m' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
            rw [aomotoPolyFinite_eq_aomotoPolyGeneral N u (min_le_right _ _ |>.trans hNM),
              aomotoPolyFinite_eq_aomotoPolyGeneral N u (min_le_right _ _ |>.trans hNM')]; ring
        rw [hLHS_eq, horth, hRHS_eval (-(N : ℝ))
          (fun _ hr ↦ ascPochhammer_eval_neg_nat_ne_zero (hr.trans hNM))
          (fun _ hr ↦ ascPochhammer_eval_neg_nat_ne_zero (hr.trans hNM'))]
        by_cases hmm' : m = m'
        · subst hmm'
          simp only [ite_true, show M' = M from rfl]; congr 1
          rw [multiChooseWeight_def, siteMultiChoose_eq_div, meixnerDualWeight_def,
            ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
          have hmulR : ((N - ∑ j, m j).factorial : ℝ) * (N.descFactorial (∑ j, m j) : ℝ) =
              (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_mul_descFactorial hNM
          have hd1 := prod_factorial_ne_zero m
          have hd2 : ((N - ∑ j, m j).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
          have hd3 : (N.descFactorial (∑ j, m j) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hNM).ne'
          have hcD : (∏ j, cDual j ^ m j) ≠ 0 :=
            Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (hcDual j).ne'
          change ((N.factorial : ℝ) / ((∏ j, ((m j).factorial : ℝ)) *
              ((N - ∑ j, m j).factorial : ℝ)) * ∏ j, pBar j ^ m j)⁻¹ = _
          dsimp only [pBar, M]; rw [prod_neg_pow, ← hmulR]; field_simp
        · have hne : (⟨m, hNM⟩ : Site n N) ≠ ⟨m', hNM'⟩ := fun h ↦ hmm' (congrArg Site.val h)
          simp [hmm', hne]
      have hLHS_eval :
          (∑ x : Site n N, multinomialDist η x *
            ((ascPochhammer ℝ M).eval (-(N : ℝ)) * aomotoPolyGeneral (-(N : ℝ)) u x.val m) *
            ((ascPochhammer ℝ M').eval (-(N : ℝ)) * aomotoPolyGeneral (-(N : ℝ)) u x.val m')) =
            P_LHS.eval (-(N : ℝ)) := by
        have hterm : ∀ x : Site n N, multinomialDist η x *
              ((ascPochhammer ℝ M).eval (-(N : ℝ)) * aomotoPolyGeneral (-(N : ℝ)) u x.val m) *
              ((ascPochhammer ℝ M').eval (-(N : ℝ)) *
                aomotoPolyGeneral (-(N : ℝ)) u x.val m') =
              ∑ c₀ ∈ cMatFinset n M, ∑ c₁ ∈ cMatFinset n M', ∑ t ∈ piRange c₀ c₁,
                ((polyBeta c₀ c₁).eval (-(N : ℝ)) * constCoeff c₀ c₁ t) *
                  (multinomialDist η x * ∏ i, (ascPochhammer ℝ (t i)).eval (-(x.val i : ℝ))) := by
          intro x
          rw [mul_assoc, hprod_expand (-(N : ℝ)) x.val
            (fun _ hr ↦ ascPochhammer_eval_neg_nat_ne_zero (hr.trans hNM))
            (fun _ hr ↦ ascPochhammer_eval_neg_nat_ne_zero (hr.trans hNM')), Finset.mul_sum]
          refine Finset.sum_congr rfl fun c₀ _ ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c₁ _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by ring
        rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_comm]
        simp only [P_LHS, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        refine Finset.sum_congr rfl fun c₀ hc₀ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ hc₁ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [← Finset.mul_sum]
        have ht_le : ∑ i, t i ≤ N := by
          have ht_i : ∀ i, t i ≤ ∑ j, c₀ i j + ∑ j, c₁ i j := fun i ↦
            Nat.lt_succ_iff.1 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) i))
          have := (mem_cMatFinset c₀).1 hc₀; have := (mem_cMatFinset c₁).1 hc₁
          have hsum_t : ∑ i, t i ≤ ∑ i, (∑ j, c₀ i j + ∑ j, c₁ i j) :=
            Finset.sum_le_sum fun i _ ↦ ht_i i
          rw [Finset.sum_add_distrib] at hsum_t; dsimp [N]; omega
        rw [sum_multinomialDist_mul_prod_pochhammer hc_sum t ht_le]; ring
      exact hLHS_eval.symm.trans horth'
    refine (Set.infinite_range_of_injective fun k₁ k₂ h ↦ ?_).mono hsubset
    exact_mod_cast add_right_cancel
      (by exact_mod_cast neg_inj.1 h : (k₁ : ℝ) + ((M + M' : ℕ) : ℝ) = k₂ + ((M + M' : ℕ) : ℝ))
  have h1 : (ascPochhammer ℝ M).eval β ≠ 0 := (ascPochhammer_pos _ β hβ).ne'
  have h2 : (ascPochhammer ℝ M').eval β ≠ 0 := (ascPochhammer_pos _ β hβ).ne'
  have hs := hLHS_hasSum.div_const ((ascPochhammer ℝ M).eval β * (ascPochhammer ℝ M').eval β)
  rw [hpeq, hRHS_eval β (fun k _ ↦ (ascPochhammer_pos k β hβ).ne')
    (fun k _ ↦ (ascPochhammer_pos k β hβ).ne'), mul_div_cancel_left₀ _ (mul_ne_zero h1 h2)] at hs
  refine hs.congr_fun fun x ↦ ?_; field_simp

theorem meixnerPoly_orthogonality {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    (m m' : Fin n → ℕ) :
    HasSum (fun x : Fin n → ℕ ↦
        meixnerWeight β c x * meixnerPoly β c hc hc_inj x m * meixnerPoly β c hc hc_inj x m')
      (if m = m' then (meixnerDualWeight β (meixnerCBar c hc hc_inj) m)⁻¹ else 0) := by
  refine (meixnerOrth_general hβ hc hc_sum (meixnerCBar_pos hc hc_inj hc_sum)
    (sum_meixnerCBar_lt_one hc hc_inj hc_sum) (meixnerU c hc hc_inj)
    (sum_mul_meixnerU c hc hc_inj) ?_ m m').congr_fun fun _ ↦ rfl
  intro j k; rw [sum_mul_meixnerU_mul c hc hc_inj j k, meixnerCBar_eq_div]
  split_ifs with hjk
  · subst hjk
    have := (meixnerLam_pos hc hc_inj hc_sum j).ne'
    have := (meixner_normSq_pos hc hc_inj j).ne'
    have := (sub_pos.2 hc_sum).ne'
    field_simp
  · rfl

end DualParametersAndGeneralOrthogonality

end

end

end Papers.arxiv_2502_05455
