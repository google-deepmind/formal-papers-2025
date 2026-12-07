module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cassia, Kiril Hristov, "Constant maps
   in equivariant topological strings and geometric modeling of fluxes", arXiv:2502.20444 (v4),
   https://arxiv.org/abs/2502.20444v4, DOI: https://doi.org/10.1088/1751-8121/ae22ac. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20444.ConstantMaps

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Block-Triangular Spindle Fibrations and Jeffrey–Kirwan Factorization

Formalizes the general toric spindle-fibration framework of Section 5.2 of Luca Cassia and
Kiril Hristov, *Constant maps in equivariant topological strings and geometric modeling of fluxes*
(`arXiv:2502.20444v4`): the block-triangular $(r + 1) \times (2 + n)$ charge matrix $Q_Y$ of a
toric fiber $X$ over the weighted projective spindle $\mathbb{WP}^1_{a,b}$, its Calabi–Yau flux
sum condition $\sum_{i=1}^n n_i = a + b$, the north- and south-pole shifted equivariant and Kähler
parameters, elementary symmetric Chern-class recursions for spindle-extended root tuples, the
characterization of positive-chamber Jeffrey–Kirwan poles of $Q_Y$, and the two-pole
factorization of the equivariant volume and intersection generating function.

## Main declarations

- `Papers.arxiv_2502_20444.spindleFibrationCharge`,
  `Papers.arxiv_2502_20444.isCalabiYauCharge_spindleFibrationCharge`
- `Papers.arxiv_2502_20444.fibrationShiftedEpsPlus`,
  `Papers.arxiv_2502_20444.fibrationShiftedEpsMinus`,
  `Papers.arxiv_2502_20444.fibrationShiftedLamPlus`,
  `Papers.arxiv_2502_20444.fibrationShiftedLamMinus`
- `Papers.arxiv_2502_20444.sum_fibrationShiftedEpsPlus_mul_lamPlus`,
  `Papers.arxiv_2502_20444.sum_fibrationShiftedEpsMinus_mul_lamMinus`
- `Papers.arxiv_2502_20444.chernClass_addCases_spindle_right`,
  `Papers.arxiv_2502_20444.chernClass_addCases_spindle_left`,
  `Papers.arxiv_2502_20444.equivChernRoot_spindleFibrationCharge`
- `Papers.arxiv_2502_20444.not_mem_jkPoles_spindleFibrationCharge_both`,
  `Papers.arxiv_2502_20444.mem_or_mem_of_mem_jkPoles_spindleFibrationCharge`,
  `Papers.arxiv_2502_20444.insert_mem_jkPoles_spindleFibrationCharge_iff`,
  `Papers.arxiv_2502_20444.jkPoles_spindleFibrationCharge`,
  `Papers.arxiv_2502_20444.polePoint_spindleFibrationCharge`,
  `Papers.arxiv_2502_20444.jkResidue_spindleFibrationCharge`
- `Papers.arxiv_2502_20444.equivariantVolume_spindleFibration`,
  `Papers.arxiv_2502_20444.equivariantIntersectionGenFun_spindleFibration`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Section 5.2):
  `main.tex` line 1770 (`spindleFibrationCharge`),
  `main.tex` lines 1685–1688 (shifted $(\lambda_\pm, \epsilon^\pm)$ identities), and
  `\label{eq:VYfromVX}`.

## Formalization Notes

None in this module.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2502_20444

open AlgebraicTopology Finset Matrix Polynomial

/-! ### 1. Block-Triangular Spindle Fibration Charge and Shifted Parameters -/

/-- Block-triangular $(r+1)\times(2+n)$ charge matrix $Q_Y$ of a toric fiber `QX` over
$\mathbb{WP}^1_{a,b}$ with fluxes `nFlux` (`main.tex` line 1770). -/
def spindleFibrationCharge {r n : ℕ} (a b : ℝ) (nFlux : Fin n → ℝ)
    (QX : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin (r + 1)) (Fin (2 + n)) ℝ :=
  Matrix.of (Fin.cons (α := fun _ ↦ Fin (2 + n) → ℝ) (Fin.addCases ![a, b] (fun i ↦ -nFlux i))
    (fun c ↦ Fin.addCases ![0, 0] (fun i ↦ QX c i)))

/-- Matrix-level unfolding of `spindleFibrationCharge`. -/
theorem spindleFibrationCharge_def {r n : ℕ} (a b : ℝ) (nFlux : Fin n → ℝ)
    (QX : Matrix (Fin r) (Fin n) ℝ) :
    spindleFibrationCharge a b nFlux QX =
      Matrix.of (Fin.cons (α := fun _ ↦ Fin (2 + n) → ℝ) (Fin.addCases ![a, b] (fun i ↦ -nFlux i))
        (fun c ↦ Fin.addCases ![0, 0] (fun i ↦ QX c i))) := rfl

/-- Top row (`0`) of `spindleFibrationCharge`, encoding the spindle weights `(a, b)` and negated
fiber fluxes `-nFlux`. -/
@[simp, grind =]
theorem spindleFibrationCharge_zero {r n : ℕ} (a b : ℝ) (nFlux : Fin n → ℝ)
    (QX : Matrix (Fin r) (Fin n) ℝ) (j : Fin (2 + n)) :
    spindleFibrationCharge a b nFlux QX 0 j = Fin.addCases ![a, b] (fun i ↦ -nFlux i) j := rfl

/-- Fiber row (`c.succ`) of `spindleFibrationCharge`, vanishing on the two spindle columns and
matching `QX c` on the fiber columns. -/
@[simp, grind =]
theorem spindleFibrationCharge_succ {r n : ℕ} (a b : ℝ) (nFlux : Fin n → ℝ)
    (QX : Matrix (Fin r) (Fin n) ℝ) (c : Fin r) (j : Fin (2 + n)) :
    spindleFibrationCharge a b nFlux QX c.succ j = Fin.addCases ![0, 0] (fun i ↦ QX c i) j := rfl

/-- Under `IsCalabiYauCharge QX`, `IsCalabiYauCharge (spindleFibrationCharge a b nFlux QX)`
holds iff $\sum_i n_i = a + b$. -/
theorem isCalabiYauCharge_spindleFibrationCharge {r n : ℕ} (a b : ℝ) (nFlux : Fin n → ℝ)
    {QX : Matrix (Fin r) (Fin n) ℝ} (hCY : IsCalabiYauCharge QX) :
    IsCalabiYauCharge (spindleFibrationCharge a b nFlux QX) ↔ ∑ i : Fin n, nFlux i = a + b := by
  rw [isCalabiYauCharge_iff, Fin.forall_fin_succ]
  have hs (c : Fin r) : ∑ j : Fin (2 + n), spindleFibrationCharge a b nFlux QX c.succ j = 0 := by
    simp [Fin.sum_univ_add, Fin.sum_univ_two, (isCalabiYauCharge_iff QX).mp hCY c]
  simp only [hs, implies_true, and_true, spindleFibrationCharge_zero, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, sum_neg_distrib]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- North-pole shifted parameter $\epsilon_i^+ = \epsilon_i + \frac{n_i}{a}\epsilon_+$. -/
def fibrationShiftedEpsPlus {k : ℕ} (nFlux : Fin k → ℝ) (a : ℝ) (ε : Fin k → ℝ) (εPlus : ℝ)
    (i : Fin k) : ℝ := ε i + nFlux i / a * εPlus

/-- Function-level unfolding of `fibrationShiftedEpsPlus`. -/
theorem fibrationShiftedEpsPlus_def {k : ℕ} (nFlux : Fin k → ℝ) (a : ℝ) (ε : Fin k → ℝ)
    (εPlus : ℝ) :
    fibrationShiftedEpsPlus nFlux a ε εPlus = fun i ↦ ε i + nFlux i / a * εPlus := rfl

/-- Coordinate evaluation of `fibrationShiftedEpsPlus`. -/
@[simp, grind =]
theorem fibrationShiftedEpsPlus_apply {k : ℕ} (nFlux : Fin k → ℝ) (a : ℝ) (ε : Fin k → ℝ)
    (εPlus : ℝ) (i : Fin k) :
    fibrationShiftedEpsPlus nFlux a ε εPlus i = ε i + nFlux i / a * εPlus := rfl

/-- South-pole shifted parameter $\epsilon_i^- = \epsilon_i + \frac{n_i}{b}\epsilon_-$. -/
def fibrationShiftedEpsMinus {k : ℕ} (nFlux : Fin k → ℝ) (b : ℝ) (ε : Fin k → ℝ) (εMinus : ℝ)
    (i : Fin k) : ℝ := ε i + nFlux i / b * εMinus

/-- Function-level unfolding of `fibrationShiftedEpsMinus`. -/
theorem fibrationShiftedEpsMinus_def {k : ℕ} (nFlux : Fin k → ℝ) (b : ℝ) (ε : Fin k → ℝ)
    (εMinus : ℝ) :
    fibrationShiftedEpsMinus nFlux b ε εMinus = fun i ↦ ε i + nFlux i / b * εMinus := rfl

/-- Coordinate evaluation of `fibrationShiftedEpsMinus`. -/
@[simp, grind =]
theorem fibrationShiftedEpsMinus_apply {k : ℕ} (nFlux : Fin k → ℝ) (b : ℝ) (ε : Fin k → ℝ)
    (εMinus : ℝ) (i : Fin k) :
    fibrationShiftedEpsMinus nFlux b ε εMinus i = ε i + nFlux i / b * εMinus := rfl

/-- North-pole shifted Kähler parameter
$\lambda_+^i = \lambda^i + \frac{a\epsilon_- - b\epsilon_+}{a k \epsilon_i^+}\lambda^-$. -/
def fibrationShiftedLamPlus {k : ℕ} (nFlux : Fin k → ℝ) (a b : ℝ) (lam : Fin k → ℝ)
    (lamMinus : ℝ) (ε : Fin k → ℝ) (εPlus εMinus : ℝ) (i : Fin k) : ℝ :=
  lam i + (a * εMinus - b * εPlus) / (a * (k : ℝ) * fibrationShiftedEpsPlus nFlux a ε εPlus i) *
    lamMinus

/-- Function-level unfolding of `fibrationShiftedLamPlus`. -/
theorem fibrationShiftedLamPlus_def {k : ℕ} (nFlux : Fin k → ℝ) (a b : ℝ) (lam : Fin k → ℝ)
    (lamMinus : ℝ) (ε : Fin k → ℝ) (εPlus εMinus : ℝ) :
    fibrationShiftedLamPlus nFlux a b lam lamMinus ε εPlus εMinus = fun i ↦
      lam i + (a * εMinus - b * εPlus) /
        (a * (k : ℝ) * fibrationShiftedEpsPlus nFlux a ε εPlus i) * lamMinus := rfl

/-- Coordinate evaluation of `fibrationShiftedLamPlus`. -/
@[simp, grind =]
theorem fibrationShiftedLamPlus_apply {k : ℕ} (nFlux : Fin k → ℝ) (a b : ℝ) (lam : Fin k → ℝ)
    (lamMinus : ℝ) (ε : Fin k → ℝ) (εPlus εMinus : ℝ) (i : Fin k) :
    fibrationShiftedLamPlus nFlux a b lam lamMinus ε εPlus εMinus i =
      lam i + (a * εMinus - b * εPlus) /
        (a * (k : ℝ) * fibrationShiftedEpsPlus nFlux a ε εPlus i) * lamMinus := rfl

/-- South-pole shifted Kähler parameter
$\lambda_-^i = \lambda^i - \frac{a\epsilon_- - b\epsilon_+}{b k \epsilon_i^-}\lambda^+$. -/
def fibrationShiftedLamMinus {k : ℕ} (nFlux : Fin k → ℝ) (a b : ℝ) (lam : Fin k → ℝ)
    (lamPlus : ℝ) (ε : Fin k → ℝ) (εPlus εMinus : ℝ) (i : Fin k) : ℝ :=
  lam i - (a * εMinus - b * εPlus) / (b * (k : ℝ) * fibrationShiftedEpsMinus nFlux b ε εMinus i) *
    lamPlus

/-- Function-level unfolding of `fibrationShiftedLamMinus`. -/
theorem fibrationShiftedLamMinus_def {k : ℕ} (nFlux : Fin k → ℝ) (a b : ℝ) (lam : Fin k → ℝ)
    (lamPlus : ℝ) (ε : Fin k → ℝ) (εPlus εMinus : ℝ) :
    fibrationShiftedLamMinus nFlux a b lam lamPlus ε εPlus εMinus = fun i ↦
      lam i - (a * εMinus - b * εPlus) /
        (b * (k : ℝ) * fibrationShiftedEpsMinus nFlux b ε εMinus i) * lamPlus := rfl

/-- Coordinate evaluation of `fibrationShiftedLamMinus`. -/
@[simp, grind =]
theorem fibrationShiftedLamMinus_apply {k : ℕ} (nFlux : Fin k → ℝ) (a b : ℝ) (lam : Fin k → ℝ)
    (lamPlus : ℝ) (ε : Fin k → ℝ) (εPlus εMinus : ℝ) (i : Fin k) :
    fibrationShiftedLamMinus nFlux a b lam lamPlus ε εPlus εMinus i =
      lam i - (a * εMinus - b * εPlus) /
        (b * (k : ℝ) * fibrationShiftedEpsMinus nFlux b ε εMinus i) * lamPlus := rfl

private lemma sum_e_shift {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : c ≠ 0) (num : ℝ) (e lam : Fin k → ℝ)
    (he : ∀ i, e i ≠ 0) :
    ∑ i, e i * (lam i + num / (c * (k : ℝ) * e i)) = (∑ i, e i * lam i) + num / c := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp_rw [mul_add, sum_add_distrib]; congr 1
  rw [sum_congr rfl fun i _ ↦ (by have := he i; field_simp [hc, hk0, this] :
    e i * (num / (c * (k : ℝ) * e i)) = num / (c * (k : ℝ)))]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hc, hk0]

/-- North-pole shifted pairing identity
$\sum_{i=1}^k \epsilon_i^+ \lambda_+^i = \sum_{i=1}^k \epsilon_i^+ \lambda^i
  + \frac{a\epsilon_- - b\epsilon_+}{a}\lambda^-$ (`main.tex` lines 1685–1688). -/
theorem sum_fibrationShiftedEpsPlus_mul_lamPlus {k : ℕ} (hk : 0 < k) (nFlux : Fin k → ℝ) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) (lam : Fin k → ℝ) (lamMinus : ℝ) (ε : Fin k → ℝ) (εPlus εMinus : ℝ)
    (hε : ∀ i, fibrationShiftedEpsPlus nFlux a ε εPlus i ≠ 0) :
    ∑ i, fibrationShiftedEpsPlus nFlux a ε εPlus i *
        fibrationShiftedLamPlus nFlux a b lam lamMinus ε εPlus εMinus i =
      (∑ i, fibrationShiftedEpsPlus nFlux a ε εPlus i * lam i) +
        (a * εMinus - b * εPlus) / a * lamMinus := by
  rw [show (∑ i, fibrationShiftedEpsPlus nFlux a ε εPlus i *
      fibrationShiftedLamPlus nFlux a b lam lamMinus ε εPlus εMinus i) =
      ∑ i, fibrationShiftedEpsPlus nFlux a ε εPlus i *
        (lam i + ((a * εMinus - b * εPlus) * lamMinus) /
          (a * (k : ℝ) * fibrationShiftedEpsPlus nFlux a ε εPlus i)) from
      sum_congr rfl fun _ _ ↦ by rw [fibrationShiftedLamPlus_apply]; ring,
    sum_e_shift hk ha _ _ lam hε]; ring

/-- South-pole shifted pairing identity
$\sum_{i=1}^k \epsilon_i^- \lambda_-^i = \sum_{i=1}^k \epsilon_i^- \lambda^i
  - \frac{a\epsilon_- - b\epsilon_+}{b}\lambda^+$ (`main.tex` lines 1685–1688). -/
theorem sum_fibrationShiftedEpsMinus_mul_lamMinus {k : ℕ} (hk : 0 < k) (nFlux : Fin k → ℝ)
    (a : ℝ) {b : ℝ} (hb : b ≠ 0) (lam : Fin k → ℝ) (lamPlus : ℝ) (ε : Fin k → ℝ)
    (εPlus εMinus : ℝ) (hε : ∀ i, fibrationShiftedEpsMinus nFlux b ε εMinus i ≠ 0) :
    ∑ i, fibrationShiftedEpsMinus nFlux b ε εMinus i *
        fibrationShiftedLamMinus nFlux a b lam lamPlus ε εPlus εMinus i =
      (∑ i, fibrationShiftedEpsMinus nFlux b ε εMinus i * lam i) -
        (a * εMinus - b * εPlus) / b * lamPlus := by
  rw [show (∑ i, fibrationShiftedEpsMinus nFlux b ε εMinus i *
      fibrationShiftedLamMinus nFlux a b lam lamPlus ε εPlus εMinus i) =
      ∑ i, fibrationShiftedEpsMinus nFlux b ε εMinus i *
        (lam i + (-((a * εMinus - b * εPlus) * lamPlus)) /
          (b * (k : ℝ) * fibrationShiftedEpsMinus nFlux b ε εMinus i)) from
      sum_congr rfl fun _ _ ↦ by rw [fibrationShiftedLamMinus_apply]; ring,
    sum_e_shift hk hb _ _ lam hε]; ring

/-- Elementary symmetric Chern-class recursion
$c_{k+1}(x \mathbin{\Vert} u) = c_{k+1}(x) + (u_0 + u_1)\,c_k(x)$ when one of the two appended
spindle roots vanishes (`u 0 * u 1 = 0`). -/
theorem chernClass_addCases_spindle_right {d : ℕ} (x : Fin d → ℝ) (u : Fin 2 → ℝ)
    (hu : u 0 * u 1 = 0) (k : ℕ) :
    chernClass (Fin.addCases x u) (k + 1) =
      chernClass x (k + 1) + (u 0 + u 1) * chernClass x k := by
  have heq : (Fin.addCases (motive := fun _ ↦ ℝ) x u) = Sum.elim x u ∘ finSumFinEquiv.symm := by
    ext j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with i | p <;> simp
  have hpoly : totalChernPoly u = 1 + C (u 0 + u 1) * X := by
    rw [totalChernPoly_def, Fin.prod_univ_two]
    calc (1 + C (u 0) * X) * (1 + C (u 1) * X)
        = 1 + (C (u 0) + C (u 1)) * X + C (u 0) * C (u 1) * X ^ 2 := by ring
      _ = 1 + C (u 0 + u 1) * X := by rw [← map_add, ← map_mul, hu, map_zero, zero_mul, add_zero]
  rw [heq, chernClass_comp_equiv, chernClass_def, totalChernPoly_sumElim, hpoly, mul_add, mul_one,
    coeff_add, ← chernClass_def, show totalChernPoly x * (C (u 0 + u 1) * X) =
      C (u 0 + u 1) * (X * totalChernPoly x) from by ring, coeff_C_mul, coeff_X_mul,
    ← chernClass_def]

/-- Elementary symmetric Chern-class recursion
$c_{k+1}(u \mathbin{\Vert} x) = c_{k+1}(x) + (u_0 + u_1)\,c_k(x)$ when one of the two prepended
spindle roots vanishes (`u 0 * u 1 = 0`). -/
theorem chernClass_addCases_spindle_left {n : ℕ} (u : Fin 2 → ℝ) (x : Fin n → ℝ)
    (hu : u 0 * u 1 = 0) (k : ℕ) :
    chernClass (Fin.addCases u x) (k + 1) =
      chernClass x (k + 1) + (u 0 + u 1) * chernClass x k := by
  have heq : (Fin.addCases (motive := fun _ ↦ ℝ) u x) = Fin.addCases x u ∘
      (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin 2) (Fin n)).trans finSumFinEquiv)) := by
    ext j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with p | i <;> simp
  rw [heq, chernClass_comp_equiv]; exact chernClass_addCases_spindle_right x u hu k

/-- Equivariant Chern roots of `spindleFibrationCharge a b nFlux QX` evaluated on the north-pole
(`-εPlus / a`) and south-pole (`-εMinus / b`) gauge slices in terms of shifted fiber roots. -/
theorem equivChernRoot_spindleFibrationCharge {r n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (nFlux : Fin n → ℝ) (QX : Matrix (Fin r) (Fin n) ℝ) (εPlus εMinus : ℝ) (ε : Fin n → ℝ)
    (φX : Fin r → ℝ) :
    equivChernRoot (spindleFibrationCharge a b nFlux QX) (Fin.addCases ![εPlus, εMinus] ε)
        (Fin.cons (-εPlus / a) φX) =
      Fin.addCases ![0, (a * εMinus - b * εPlus) / a]
        (equivChernRoot QX (fibrationShiftedEpsPlus nFlux a ε εPlus) φX) ∧
    equivChernRoot (spindleFibrationCharge a b nFlux QX) (Fin.addCases ![εPlus, εMinus] ε)
        (Fin.cons (-εMinus / b) φX) =
      Fin.addCases ![-(a * εMinus - b * εPlus) / b, 0]
        (equivChernRoot QX (fibrationShiftedEpsMinus nFlux b ε εMinus) φX) := by
  constructor <;>
  · ext j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with p | i
    · fin_cases p <;>
      · simp only [finSumFinEquiv_apply_left, equivChernRoot_def, Fin.sum_univ_succ,
          Fin.addCases_left, spindleFibrationCharge_zero, spindleFibrationCharge_succ,
          Fin.cons_zero, Fin.cons_succ, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, sum_const_zero, add_zero]; field_simp [ha, hb]; ring
    · simp only [finSumFinEquiv_apply_right, equivChernRoot_def, Fin.sum_univ_succ,
        Fin.addCases_right, spindleFibrationCharge_zero, spindleFibrationCharge_succ,
        Fin.cons_zero, Fin.cons_succ, fibrationShiftedEpsPlus_apply,
        fibrationShiftedEpsMinus_apply]; ring

/-! ### 2. Positive-Chamber Poles and Jeffrey–Kirwan Factorization -/

private def fEmb (n : ℕ) : Fin n ↪ Fin (2 + n) := ⟨Fin.natAdd 2, Fin.natAdd_injective _ _⟩

private lemma natAdd2_ne_cA {n : ℕ} (i : Fin n) (p : Fin 2) : Fin.natAdd 2 i ≠ Fin.castAdd n p :=
  fun h ↦ by have := Fin.ext_iff.mp h; simp at this; omega

private def bEmb {n : ℕ} (p : Fin 2) : Finset (Fin n) ↪ Finset (Fin (2 + n)) :=
  ⟨fun I ↦ insert (Fin.castAdd n p) (I.map (fEmb n)), fun I₁ I₂ h ↦ by
    ext i; simpa [natAdd2_ne_cA i p, fEmb] using Finset.ext_iff.mp h (Fin.natAdd 2 i)⟩

section SpindleFibrationJK
variable {r n : ℕ} {a b : ℝ} {nFlux : Fin n → ℝ} (QX : Matrix (Fin r) (Fin n) ℝ)

/-- No Jeffrey–Kirwan pole of `spindleFibrationCharge` contains both spindle columns. -/
theorem not_mem_jkPoles_spindleFibrationCharge_both (hb : 0 < b) (nFlux : Fin n → ℝ)
    (ηY : Fin (r + 1) → ℝ) {J : Finset (Fin (2 + n))}
    (hJmem : J ∈ jkPoles (spindleFibrationCharge a b nFlux QX) ηY) :
    ¬(Fin.castAdd n 0 ∈ J ∧ Fin.castAdd n 1 ∈ J) := by
  rintro ⟨h0, h1⟩; obtain ⟨hJ, hdet, _⟩ := mem_jkPoles_iff.mp hJmem
  let M := poleSubmatrix (spindleFibrationCharge a b nFlux QX) J hJ; let e := J.orderIsoOfFin hJ
  let k₀ := e.symm ⟨Fin.castAdd n 0, h0⟩; let k₁ := e.symm ⟨Fin.castAdd n 1, h1⟩
  have hk₀ : (J.orderIsoOfFin hJ k₀).1 = Fin.castAdd n 0 :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hk₁ : (J.orderIsoOfFin hJ k₁).1 = Fin.castAdd n 1 :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hne : k₀ ≠ k₁ := fun h ↦ absurd (Fin.ext_iff.mp (hk₀.symm.trans
    ((congrArg (fun k ↦ (J.orderIsoOfFin hJ k).1) h).trans hk₁))) (by simp)
  let w : Fin (r + 1) → ℝ := b • Pi.single k₀ 1 - a • Pi.single k₁ 1
  have hMw : M.mulVec w = 0 := by
    ext row; rw [Matrix.mulVec, dotProduct]
    simp only [M, poleSubmatrix_apply, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [hk₀, hk₁]
    exact Fin.cases (by simp; ring) (fun _ ↦ by simp) row
  have hw0 : w = 0 := by rw [← Matrix.one_mulVec w,
    ← Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), ← Matrix.mulVec_mulVec, hMw,
    Matrix.mulVec_zero]
  have := congrFun hw0 k₀; simp [w, hne] at this; linarith

/-- Every positive-chamber Jeffrey–Kirwan pole of `spindleFibrationCharge` with `0 ≤ nFlux`
contains at least one spindle column. -/
theorem mem_or_mem_of_mem_jkPoles_spindleFibrationCharge (a b : ℝ) (hn : ∀ i : Fin n, 0 ≤ nFlux i)
    {η0 : ℝ} (hη0 : 0 < η0) (ηX : Fin r → ℝ) {J : Finset (Fin (2 + n))}
    (hJmem : J ∈ jkPoles (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX)) :
    Fin.castAdd n 0 ∈ J ∨ Fin.castAdd n 1 ∈ J := by
  by_contra hnot; push Not at hnot; obtain ⟨hJ, hdet, hpos⟩ := mem_jkPoles_iff.mp hJmem
  let M := poleSubmatrix (spindleFibrationCharge a b nFlux QX) J hJ
  have hMu : M.mulVec (M⁻¹.mulVec (Fin.cons η0 ηX)) = Fin.cons η0 ηX := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hrow0 (k : Fin (r + 1)) : M 0 k ≤ 0 := by
    obtain ⟨s, hs⟩ := finSumFinEquiv.surjective (J.orderIsoOfFin hJ k).1; rcases s with p | i
    · fin_cases p <;> exact absurd (by simpa [← hs] using (J.orderIsoOfFin hJ k).2) (by tauto)
    · rw [show M 0 k = spindleFibrationCharge a b nFlux QX 0 (J.orderIsoOfFin hJ k).1 from
        poleSubmatrix_apply _ _ _ _ _, ← hs, finSumFinEquiv_apply_right,
        spindleFibrationCharge_zero, Fin.addCases_right]; linarith [hn i]
  have hle : (M.mulVec (M⁻¹.mulVec (Fin.cons η0 ηX))) 0 ≤ 0 := by
    rw [Matrix.mulVec, dotProduct]
    exact sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (hrow0 k) (hpos k).le
  rw [hMu, Fin.cons_zero] at hle; linarith

private lemma orderIso_ins (p : Fin 2) {I : Finset (Fin n)} (hI : I.card = r)
    (hJ : (insert (Fin.castAdd n p) (I.map (fEmb n))).card = r + 1) :
    ((insert (Fin.castAdd n p) (I.map (fEmb n))).orderIsoOfFin hJ 0).1 = Fin.castAdd n p ∧
      ∀ c : Fin r, ((insert (Fin.castAdd n p) (I.map (fEmb n))).orderIsoOfFin hJ c.succ).1 =
        Fin.natAdd 2 (I.orderIsoOfFin hI c).1 := by
  let J := insert (Fin.castAdd n p) (I.map (fEmb n))
  let g : Fin (r + 1) → J := Fin.cons (α := fun _ ↦ J) ⟨Fin.castAdd n p, mem_insert_self _ _⟩
    (fun c ↦ ⟨Fin.natAdd 2 (I.orderIsoOfFin hI c).1,
      mem_insert_of_mem (mem_map.mpr ⟨_, (I.orderIsoOfFin hI c).2, rfl⟩)⟩)
  have hg : StrictMono g := fun u v huv ↦ by
    induction u using Fin.cases <;> induction v using Fin.cases
    · exact absurd huv (lt_irrefl _)
    · simp only [Subtype.mk_lt_mk, g, Fin.cons_zero, Fin.cons_succ, Fin.lt_def, Fin.val_castAdd,
        Fin.val_natAdd]; omega
    · exact absurd huv (not_lt_of_gt (Fin.succ_pos _))
    · simp only [Subtype.mk_lt_mk, g, Fin.cons_succ, Fin.lt_def, Fin.val_natAdd]
      have : (I.orderIsoOfFin hI _).1.val < (I.orderIsoOfFin hI _).1.val :=
        (I.orderIsoOfFin hI).strictMono (Fin.succ_lt_succ_iff.mp huv)
      omega
  have hbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg.injective, by rw [Fintype.card_fin, Fintype.card_coe, hJ]⟩
  let e : Fin (r + 1) ≃o J := OrderIso.ofCmpEqCmp g (Equiv.ofBijective g hbij).symm fun a x ↦ by
    obtain ⟨b, rfl⟩ := hbij.2 x; simpa using (hg.cmp_map_eq a b).symm
  have hv (k : Fin (r + 1)) : (J.orderIsoOfFin hJ k).1 = (g k).1 :=
    congrArg (fun iso : Fin (r + 1) ≃o J ↦ (iso k).1) (Subsingleton.elim (J.orderIsoOfFin hJ) e)
  exact ⟨hv 0, fun c ↦ hv c.succ⟩

private lemma poleSub_ins (a b : ℝ) (nFlux : Fin n → ℝ) (p : Fin 2) {I : Finset (Fin n)}
    (hI : I.card = r) (hJ : (insert (Fin.castAdd n p) (I.map (fEmb n))).card = r + 1) :
    let M := poleSubmatrix (spindleFibrationCharge a b nFlux QX) _ hJ
    M 0 0 = ![a, b] p ∧ (∀ d : Fin r, M 0 d.succ = -nFlux (I.orderIsoOfFin hI d).1) ∧
      (∀ c : Fin r, M c.succ 0 = 0) ∧ (∀ c d : Fin r, M c.succ d.succ = poleSubmatrix QX I hI c d) ∧
      M.det = (![a, b] p) * (poleSubmatrix QX I hI).det := by
  obtain ⟨h0, hs⟩ := orderIso_ins p hI hJ
  have h00 : poleSubmatrix (spindleFibrationCharge a b nFlux QX) _ hJ 0 0 = ![a, b] p := by
    rw [poleSubmatrix_apply, h0, spindleFibrationCharge_zero, Fin.addCases_left]
  have h0s (d) : poleSubmatrix (spindleFibrationCharge a b nFlux QX) _ hJ 0 d.succ =
      -nFlux (I.orderIsoOfFin hI d).1 := by
    rw [poleSubmatrix_apply, hs d, spindleFibrationCharge_zero, Fin.addCases_right]
  have hc0 (c : Fin r) : poleSubmatrix (spindleFibrationCharge a b nFlux QX) _ hJ c.succ 0 = 0 := by
    rw [poleSubmatrix_apply, h0, spindleFibrationCharge_succ, Fin.addCases_left]
    fin_cases p <;> rfl
  have hcd (c d) : poleSubmatrix (spindleFibrationCharge a b nFlux QX) _ hJ c.succ d.succ =
      poleSubmatrix QX I hI c d := by
    rw [poleSubmatrix_apply, hs d, spindleFibrationCharge_succ, Fin.addCases_right,
      poleSubmatrix_apply]
  refine ⟨h00, h0s, hc0, hcd, ?_⟩
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, sum_eq_zero fun c _ ↦ by
      rw [hc0 c, mul_zero, zero_mul], add_zero, Fin.val_zero, pow_zero, one_mul, h00]
  congr 1; exact congrArg Matrix.det (Matrix.ext hcd)

/-- Characterization of the north (`p = 0`) and south (`p = 1`) Jeffrey–Kirwan poles of
`spindleFibrationCharge a b nFlux QX` in terms of `jkPoles QX ηX`. -/
theorem insert_mem_jkPoles_spindleFibrationCharge_iff (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin n, 0 ≤ nFlux i) {η0 : ℝ} (hη0 : 0 < η0) (ηX : Fin r → ℝ) (p : Fin 2)
    (I : Finset (Fin n)) :
    insert (Fin.castAdd n p) (I.map ⟨Fin.natAdd 2, Fin.natAdd_injective _ _⟩) ∈
      jkPoles (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX) ↔ I ∈ jkPoles QX ηX := by
  have hnm : Fin.castAdd n p ∉ I.map (fEmb n) := by simp [fEmb, fun i ↦ natAdd2_ne_cA i p]
  have hp : 0 < (![a, b] p) := by fin_cases p <;> simpa
  let ηY : Fin (r + 1) → ℝ := Fin.cons η0 ηX
  change insert (Fin.castAdd n p) (I.map (fEmb n)) ∈ jkPoles _ ηY ↔ I ∈ jkPoles QX ηX
  rw [mem_jkPoles_iff, mem_jkPoles_iff, isJKPole_iff, isJKPole_iff]
  have hcore (hI : I.card = r) (hdetX : (poleSubmatrix QX I hI).det ≠ 0)
      (hJ : (insert (Fin.castAdd n p) (I.map (fEmb n))).card = r + 1)
      (hdet : (poleSubmatrix (spindleFibrationCharge a b nFlux QX) _ hJ).det ≠ 0) :
      let u := (poleSubmatrix (spindleFibrationCharge a b nFlux QX) _ hJ)⁻¹.mulVec ηY
      (∀ d : Fin r, u d.succ = ((poleSubmatrix QX I hI)⁻¹.mulVec ηX) d) ∧
        (![a, b] p) * u 0 = η0 + ∑ d : Fin r, nFlux (I.orderIsoOfFin hI d).1 * u d.succ := by
    obtain ⟨hm00, hm0s, hmc0, hmcd, _⟩ := poleSub_ins QX a b nFlux p hI hJ
    let u := (poleSubmatrix (spindleFibrationCharge a b nFlux QX) _ hJ)⁻¹.mulVec ηY
    have hMu : (poleSubmatrix (spindleFibrationCharge a b nFlux QX) _ hJ).mulVec u = ηY := by
      dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    have htail : (poleSubmatrix QX I hI).mulVec (fun d ↦ u d.succ) = ηX := by
      ext c; have hc := congrFun hMu c.succ
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hmc0 c, zero_mul, zero_add] at hc
      rw [Matrix.mulVec, dotProduct]; rwa [sum_congr rfl fun d _ ↦ by rw [hmcd c d]] at hc
    have hus (d : Fin r) : u d.succ = ((poleSubmatrix QX I hI)⁻¹.mulVec ηX) d :=
      (congrFun (by rw [← htail, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetX), Matrix.one_mulVec] :
          (poleSubmatrix QX I hI)⁻¹.mulVec ηX = fun d ↦ u d.succ) d).symm
    have h0 := congrFun hMu 0; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hm00] at h0
    simp only [hm0s, neg_mul, sum_neg_distrib, ηY, Fin.cons_zero] at h0; exact ⟨hus, by linarith⟩
  constructor
  · rintro ⟨hJ, hdet, hpos⟩
    have hI : I.card = r := by rw [card_insert_of_notMem hnm, card_map] at hJ; omega
    have hdetX := right_ne_zero_of_mul ((poleSub_ins QX a b nFlux p hI hJ).2.2.2.2 ▸ hdet)
    exact ⟨hI, hdetX, fun d ↦ (hcore hI hdetX hJ hdet).1 d ▸ hpos d.succ⟩
  · rintro ⟨hI, hdetX, hposX⟩
    have hJ : (insert (Fin.castAdd n p) (I.map (fEmb n))).card = r + 1 := by
      rw [card_insert_of_notMem hnm, card_map, hI]
    have hdet := (poleSub_ins QX a b nFlux p hI hJ).2.2.2.2 ▸ mul_ne_zero hp.ne' hdetX
    obtain ⟨hus, h0⟩ := hcore hI hdetX hJ hdet
    refine ⟨hJ, hdet, Fin.cases ?_ (fun d ↦ hus d ▸ hposX d)⟩
    have hs : 0 ≤ ∑ d : Fin r, nFlux (I.orderIsoOfFin hI d).1 *
        ((poleSubmatrix (spindleFibrationCharge a b nFlux QX) _ hJ)⁻¹.mulVec ηY) d.succ :=
      sum_nonneg fun d _ ↦ mul_nonneg (hn _) (hus d ▸ (hposX d).le)
    exact pos_of_mul_pos_right (by linarith) hp.le

private lemma jkPoles_spindleFib_bEmb (ha : 0 < a) (hb : 0 < b) (hn : ∀ i : Fin n, 0 ≤ nFlux i)
    {η0 : ℝ} (hη0 : 0 < η0) (ηX : Fin r → ℝ) :
    jkPoles (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX) =
      (jkPoles QX ηX).map (bEmb 0) ∪ (jkPoles QX ηX).map (bEmb 1) := by
  have hJI {J : Finset (Fin (2 + n))} (p : Fin 2) (hp : Fin.castAdd n p ∈ J)
      (hq : Fin.castAdd n (![1, 0] p) ∉ J) :
      J = bEmb p (univ.filter fun i ↦ Fin.natAdd 2 i ∈ J) := by
    ext j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with p' | i
    · fin_cases p <;> fin_cases p' <;>
        simp [bEmb, fEmb, Fin.ext_iff, fun i ↦ natAdd2_ne_cA i 0,
          fun i ↦ natAdd2_ne_cA i 1] at hp hq ⊢ <;> tauto
    · simp [bEmb, fEmb, natAdd2_ne_cA i p]
  ext J; simp only [mem_union, mem_map]; constructor
  · intro hJ; have hboth := not_mem_jkPoles_spindleFibrationCharge_both QX hb nFlux _ hJ
    rcases mem_or_mem_of_mem_jkPoles_spindleFibrationCharge QX a b hn hη0 ηX hJ with h0 | h1
    · have heq := hJI 0 h0 (fun h1 ↦ hboth ⟨h0, h1⟩); rw [heq] at hJ
      exact Or.inl ⟨_, (insert_mem_jkPoles_spindleFibrationCharge_iff QX ha hb hn hη0 ηX 0 _).mp
        hJ, heq.symm⟩
    · have heq := hJI 1 h1 (fun h0 ↦ hboth ⟨h0, h1⟩); rw [heq] at hJ
      exact Or.inr ⟨_, (insert_mem_jkPoles_spindleFibrationCharge_iff QX ha hb hn hη0 ηX 1 _).mp
        hJ, heq.symm⟩
  · rintro (⟨I, hI, rfl⟩ | ⟨I, hI, rfl⟩) <;>
      exact (insert_mem_jkPoles_spindleFibrationCharge_iff QX ha hb hn hη0 ηX _ I).mpr hI

/-- Decomposition of `jkPoles (spindleFibrationCharge a b nFlux QX)` into north-pole (`0`) and
south-pole (`1`) lifts of `jkPoles QX ηX`. -/
theorem jkPoles_spindleFibrationCharge (ha : 0 < a) (hb : 0 < b) (hn : ∀ i : Fin n, 0 ≤ nFlux i)
    {η0 : ℝ} (hη0 : 0 < η0) (ηX : Fin r → ℝ) :
    jkPoles (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX) =
      (jkPoles QX ηX).image (fun I ↦
        insert (Fin.castAdd n 0) (I.map ⟨Fin.natAdd 2, Fin.natAdd_injective _ _⟩)) ∪
      (jkPoles QX ηX).image (fun I ↦
        insert (Fin.castAdd n 1) (I.map ⟨Fin.natAdd 2, Fin.natAdd_injective _ _⟩)) := by
  rw [jkPoles_spindleFib_bEmb QX ha hb hn hη0 ηX, Finset.map_eq_image, Finset.map_eq_image]; rfl

private lemma polePoint_spindleFib (ha : 0 < a) (hb : 0 < b) (nFlux : Fin n → ℝ) (p : Fin 2)
    {I : Finset (Fin n)} (hI : I.card = r) (hdetX : (poleSubmatrix QX I hI).det ≠ 0)
    (hJ : (insert (Fin.castAdd n p) (I.map (fEmb n))).card = r + 1)
    (εPlus εMinus : ℝ) (ε : Fin n → ℝ) :
    polePoint (spindleFibrationCharge a b nFlux QX) _ hJ (Fin.addCases ![εPlus, εMinus] ε) =
      Fin.cons (-(![εPlus, εMinus] p) / (![a, b] p))
        (polePoint QX I hI
          (fun i ↦ ε i + nFlux i / (![a, b] p) * (![εPlus, εMinus] p))) := by
  have hp : (![a, b] p) ≠ 0 := by fin_cases p <;> exact ne_of_gt ‹_›
  obtain ⟨h0, hs⟩ := orderIso_ins p hI hJ
  obtain ⟨hm00, hm0s, hmc0, hmcd, hdetEq⟩ := poleSub_ins QX a b nFlux p hI hJ
  let εS : Fin n → ℝ := fun i ↦ ε i + nFlux i / (![a, b] p) * (![εPlus, εMinus] p)
  have hcand : (poleSubmatrix (spindleFibrationCharge a b nFlux QX) _ hJ)ᵀ.mulVec
      (Fin.cons (-(![εPlus, εMinus] p) / (![a, b] p)) (polePoint QX I hI εS)) =
      -(fun k ↦ Fin.addCases ![εPlus, εMinus] ε
        (((insert (Fin.castAdd n p) (I.map (fEmb n))).orderIsoOfFin hJ) k).1) := by
    ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.neg_apply]
    refine Fin.cases ?_ (fun d ↦ ?_) k
    · simp only [transpose_apply, Fin.cons_zero, Fin.cons_succ]
      rw [hm00, h0, sum_eq_zero fun c _ ↦ by rw [hmc0 c, zero_mul], add_zero, Fin.addCases_left]
      field_simp [hp]
    · simp only [transpose_apply, Fin.cons_zero, Fin.cons_succ]
      rw [hm0s d, hs d, sum_congr rfl fun c _ ↦ by rw [hmcd c d], Fin.addCases_right]
      have hr := equivChernRoot_polePoint_eq_zero QX I hI hdetX εS (I.orderIsoOfFin hI d).2
      rw [equivChernRoot_def] at hr
      have hsum : ∑ c : Fin r, poleSubmatrix QX I hI c d * polePoint QX I hI εS c =
          -εS (I.orderIsoOfFin hI d).1 := by
        simp only [poleSubmatrix_apply, mul_comm (QX _ _)]; linarith
      rw [hsum]; dsimp [εS]; field_simp [hp]; ring
  rw [polePoint_def, ← Matrix.mulVec_neg, ← hcand, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (by simpa [Matrix.det_transpose] using hdetEq ▸ mul_ne_zero hp hdetX)),
    Matrix.one_mulVec]

/-- Pole location `polePoint (spindleFibrationCharge a b nFlux QX)` at a north (`p = 0`) or south
(`p = 1`) spindle-lifted fiber pole `I`. -/
theorem polePoint_spindleFibrationCharge (ha : 0 < a) (hb : 0 < b) (nFlux : Fin n → ℝ) (p : Fin 2)
    {I : Finset (Fin n)} (hI : I.card = r) (hdetX : (poleSubmatrix QX I hI).det ≠ 0)
    (hJ : (insert (Fin.castAdd n p)
      (I.map ⟨Fin.natAdd 2, Fin.natAdd_injective _ _⟩)).card = r + 1)
    (εPlus εMinus : ℝ) (ε : Fin n → ℝ) :
    polePoint (spindleFibrationCharge a b nFlux QX) _ hJ (Fin.addCases ![εPlus, εMinus] ε) =
      Fin.cons (-(![εPlus, εMinus] p) / (![a, b] p))
        (polePoint QX I hI
          (fun i ↦ ε i + nFlux i / (![a, b] p) * (![εPlus, εMinus] p))) :=
  polePoint_spindleFib QX ha hb nFlux p hI hdetX hJ εPlus εMinus ε

/-- Two-pole decomposition of `jkResidue (spindleFibrationCharge a b nFlux QX)` into north- and
south-pole shifted fiber Jeffrey–Kirwan residues. -/
theorem jkResidue_spindleFibrationCharge (ha : 0 < a) (hb : 0 < b) (hn : ∀ i : Fin n, 0 ≤ nFlux i)
    {η0 : ℝ} (hη0 : 0 < η0) (ηX : Fin r → ℝ) (f : (Fin (r + 1) → ℝ) → ℝ) (εPlus εMinus : ℝ)
    (ε : Fin n → ℝ) :
    jkResidue (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX) f
        (Fin.addCases ![εPlus, εMinus] ε) =
      jkResidue QX ηX (fun φ ↦ f (Fin.cons (-εPlus / a) φ))
          (fibrationShiftedEpsPlus nFlux a ε εPlus) / (a * εMinus - b * εPlus) -
      jkResidue QX ηX (fun φ ↦ f (Fin.cons (-εMinus / b) φ))
          (fibrationShiftedEpsMinus nFlux b ε εMinus) / (a * εMinus - b * εPlus) := by
  have hdisj : Disjoint ((jkPoles QX ηX).map (bEmb 0)) ((jkPoles QX ηX).map (bEmb 1)) := by
    rw [disjoint_left]; intro J h0 h1; obtain ⟨_, _, rfl⟩ := mem_map.mp h0
    obtain ⟨I₁, _, heq⟩ := mem_map.mp h1
    have hm : Fin.castAdd n 0 ∈ bEmb 1 I₁ := heq ▸ mem_insert_self _ _
    simp [bEmb, fEmb, fun i ↦ natAdd2_ne_cA i 0, Fin.ext_iff] at hm
  have hterm (p : Fin 2) {I : Finset (Fin n)} (hI : I.card = r)
      (hdetX : (poleSubmatrix QX I hI).det ≠ 0) :
      poleResidueTerm (spindleFibrationCharge a b nFlux QX) (bEmb p I) f
        (Fin.addCases ![εPlus, εMinus] ε) = (-1 : ℝ) ^ (p : ℕ) *
        (poleResidueTerm QX I (fun φ ↦ f (Fin.cons (-(![εPlus, εMinus] p) / (![a, b] p)) φ))
          (fun i ↦ ε i + nFlux i / (![a, b] p) * (![εPlus, εMinus] p)) /
            (a * εMinus - b * εPlus)) := by
    have hp : 0 < (![a, b] p) := by fin_cases p <;> simpa
    have hnm : Fin.castAdd n p ∉ I.map (fEmb n) := by simp [fEmb, fun i ↦ natAdd2_ne_cA i p]
    have hJ : (insert (Fin.castAdd n p) (I.map (fEmb n))).card = r + 1 := by
      rw [card_insert_of_notMem hnm, card_map, hI]
    let q : Fin 2 := ![1, 0] p
    have hsdiff : univ \ insert (Fin.castAdd n p) (I.map (fEmb n)) =
        insert (Fin.castAdd n q) ((univ \ I).map (fEmb n)) := by
      ext j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with p' | i
      · fin_cases p <;> fin_cases p' <;>
          simp [q, fEmb, fun i ↦ natAdd2_ne_cA i 0, fun i ↦ natAdd2_ne_cA i 1, Fin.ext_iff]
      · simp [fEmb, natAdd2_ne_cA i p, natAdd2_ne_cA i q]
    have hnmq : Fin.castAdd n q ∉ (univ \ I).map (fEmb n) := by
      simp [fEmb, fun i ↦ natAdd2_ne_cA i q]
    change poleResidueTerm _ (insert (Fin.castAdd n p) (I.map (fEmb n))) f _ = _
    rw [poleResidueTerm_of_card_eq _ hJ, poleResidueTerm_of_card_eq QX hI,
      polePoint_spindleFib QX ha hb nFlux p hI hdetX hJ εPlus εMinus ε,
      (poleSub_ins QX a b nFlux p hI hJ).2.2.2.2, hsdiff, prod_insert hnmq, prod_map, abs_mul,
      abs_of_pos hp]
    let εS : Fin n → ℝ := fun i ↦ ε i + nFlux i / (![a, b] p) * (![εPlus, εMinus] p)
    have hfib : ∀ j ∈ univ \ I, equivChernRoot (spindleFibrationCharge a b nFlux QX)
        (Fin.addCases ![εPlus, εMinus] ε)
        (Fin.cons (-(![εPlus, εMinus] p) / (![a, b] p)) (polePoint QX I hI εS))
        (fEmb n j) = equivChernRoot QX εS (polePoint QX I hI εS) j := fun j _ ↦ by
      rw [equivChernRoot_def, equivChernRoot_def, Fin.sum_univ_succ]
      simp only [fEmb, Function.Embedding.coeFn_mk, Fin.addCases_right, spindleFibrationCharge_zero,
        spindleFibrationCharge_succ, Fin.cons_zero, Fin.cons_succ, εS]; ring
    have hbase : (![a, b] p) * equivChernRoot (spindleFibrationCharge a b nFlux QX)
        (Fin.addCases ![εPlus, εMinus] ε)
        (Fin.cons (-(![εPlus, εMinus] p) / (![a, b] p)) (polePoint QX I hI εS))
        (Fin.castAdd n q) = (-1 : ℝ) ^ (p : ℕ) * (a * εMinus - b * εPlus) := by
      rw [equivChernRoot_def, Fin.sum_univ_succ]; fin_cases p <;>
      · simp only [q, Fin.addCases_left, spindleFibrationCharge_zero, spindleFibrationCharge_succ,
          Fin.cons_zero, Fin.cons_succ]; norm_num; field_simp [ha.ne', hb.ne']; ring
    rw [prod_congr rfl hfib, show (![a, b] p) * |(poleSubmatrix QX I hI).det| *
        (equivChernRoot _ _ _ (Fin.castAdd n q) * ∏ j ∈ univ \ I,
          equivChernRoot QX εS (polePoint QX I hI εS) j) =
        ((![a, b] p) * equivChernRoot _ _ _ (Fin.castAdd n q)) * (|(poleSubmatrix QX I hI).det| *
          ∏ j ∈ univ \ I, equivChernRoot QX εS (polePoint QX I hI εS) j) from by ring, hbase]
    fin_cases p <;>
    · simp only [pow_zero, pow_one, one_mul, neg_mul, div_neg, div_mul_eq_div_div, div_right_comm]
      rfl
  rw [jkResidue_def, jkPoles_spindleFib_bEmb QX ha hb hn hη0 ηX, sum_union hdisj, sum_map, sum_map,
    jkResidue_def, jkResidue_def, sum_div, sum_div, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun I hImem ↦ ?_
  · obtain ⟨hI, hdetX, _⟩ := mem_jkPoles_iff.mp hImem
    have h := hterm 0 hI hdetX; simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero]
      at h; exact h
  · obtain ⟨hI, hdetX, _⟩ := mem_jkPoles_iff.mp hImem
    have h := hterm 1 hI hdetX
    simp only [Fin.val_one, pow_one, neg_one_mul, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    exact h

/-- General spindle-fibration factorization of `equivariantVolume` (`main.tex` Section 5.2). -/
theorem equivariantVolume_spindleFibration (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin n, 0 ≤ nFlux i) {η0 : ℝ} (hη0 : 0 < η0) (ηX : Fin r → ℝ) (t0 : ℝ)
    (tX : Fin r → ℝ) (εPlus εMinus : ℝ) (ε : Fin n → ℝ) :
    equivariantVolume (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX) (Fin.cons t0 tX)
        (Fin.addCases ![εPlus, εMinus] ε) =
      Real.exp (-εPlus * t0 / a) / (a * εMinus - b * εPlus) *
        equivariantVolume QX ηX tX (fun i ↦ ε i + nFlux i / a * εPlus) -
      Real.exp (-εMinus * t0 / b) / (a * εMinus - b * εPlus) *
        equivariantVolume QX ηX tX (fun i ↦ ε i + nFlux i / b * εMinus) := by
  rw [equivariantVolume_def, jkResidue_spindleFibrationCharge QX ha hb hn hη0 ηX _ εPlus εMinus ε,
    equivariantVolume_def, equivariantVolume_def]
  have hexp (c0 : ℝ) (ε' : Fin n → ℝ) : jkResidue QX ηX (fun φ ↦ Real.exp (∑ c : Fin (r + 1),
      Fin.cons (α := fun _ ↦ ℝ) c0 φ c * Fin.cons (α := fun _ ↦ ℝ) t0 tX c)) ε' =
      Real.exp (c0 * t0) * jkResidue QX ηX (fun φ ↦ Real.exp (∑ c : Fin r, φ c * tX c)) ε' := by
    rw [← jkResidue_smul]; exact jkResidue_congr fun φ ↦ by
      rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero, Real.exp_add]; rfl
  rw [hexp (-εPlus / a), hexp (-εMinus / b), mul_div_right_comm, mul_div_right_comm,
    div_mul_eq_mul_div (-εPlus), div_mul_eq_mul_div (-εMinus)]; rfl

/-- General spindle-fibration factorization of `equivariantIntersectionGenFun`. -/
theorem equivariantIntersectionGenFun_spindleFibration (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin n, 0 ≤ nFlux i) {η0 : ℝ} (hη0 : 0 < η0) (ηX : Fin r → ℝ)
    (lamPlus lamMinus : ℝ) (lam ε : Fin n → ℝ) (εPlus εMinus : ℝ) :
    equivariantIntersectionGenFun (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX)
        (Fin.addCases ![lamPlus, lamMinus] lam) (Fin.addCases ![εPlus, εMinus] ε) =
      Real.exp ((a * εMinus - b * εPlus) / a * lamMinus) / (a * εMinus - b * εPlus) *
        equivariantIntersectionGenFun QX ηX lam (fun i ↦ ε i + nFlux i / a * εPlus) -
      Real.exp (-(a * εMinus - b * εPlus) / b * lamPlus) / (a * εMinus - b * εPlus) *
        equivariantIntersectionGenFun QX ηX lam (fun i ↦ ε i + nFlux i / b * εMinus) := by
  let QY := spindleFibrationCharge a b nFlux QX
  let lamY : Fin (2 + n) → ℝ := Fin.addCases ![lamPlus, lamMinus] lam
  let εY : Fin (2 + n) → ℝ := Fin.addCases ![εPlus, εMinus] ε
  let t0 := a * lamPlus + b * lamMinus - ∑ i : Fin n, nFlux i * lam i
  let tX (c : Fin r) := ∑ i : Fin n, QX c i * lam i
  have htY : (fun row : Fin (r + 1) ↦ ∑ j : Fin (2 + n), QY row j * lamY j) = Fin.cons t0 tX := by
    ext row; refine Fin.cases ?_ (fun c ↦ by
      simp [QY, lamY, Fin.sum_univ_add, Fin.sum_univ_two, tX]) row
    simp only [QY, lamY, spindleFibrationCharge_zero, Fin.sum_univ_add, Fin.addCases_left,
      Fin.addCases_right, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.cons_zero, neg_mul, sum_neg_distrib, t0]; ring
  change equivariantIntersectionGenFun QY (Fin.cons η0 ηX) lamY εY = _
  rw [← exp_dot_equivariantVolume_eq_genFun, htY,
    equivariantVolume_spindleFibration QX ha hb hn hη0 ηX t0 tX εPlus εMinus ε, mul_sub]
  have hdotY : ∑ j : Fin (2 + n), εY j * lamY j =
      εPlus * lamPlus + εMinus * lamMinus + ∑ i : Fin n, ε i * lam i := by
    simp [εY, lamY, Fin.sum_univ_add, Fin.sum_univ_two, add_assoc]
  have hcomb (E₁ E₂ d V : ℝ) : Real.exp E₁ * (Real.exp E₂ / d * V) = Real.exp (E₁ + E₂) / d * V :=
    by rw [Real.exp_add]; ring
  rw [hcomb, hcomb, show (∑ j, εY j * lamY j) + (-εPlus * t0 / a) =
      (a * εMinus - b * εPlus) / a * lamMinus + ∑ i, (ε i + nFlux i / a * εPlus) * lam i from by
      rw [hdotY]; dsimp [t0]; simp only [add_mul, sum_add_distrib, show ∀ i,
        nFlux i / a * εPlus * lam i = εPlus / a * (nFlux i * lam i) from fun _ ↦ by ring,
        ← mul_sum]; field_simp [ha.ne']; ring,
    show (∑ j, εY j * lamY j) + (-εMinus * t0 / b) =
      -(a * εMinus - b * εPlus) / b * lamPlus + ∑ i, (ε i + nFlux i / b * εMinus) * lam i from by
      rw [hdotY]; dsimp [t0]; simp only [add_mul, sum_add_distrib, show ∀ i,
        nFlux i / b * εMinus * lam i = εMinus / b * (nFlux i * lam i) from fun _ ↦ by ring,
        ← mul_sum]; field_simp [hb.ne']; ring, Real.exp_add, Real.exp_add]
  congr 1 <;> · rw [← exp_dot_equivariantVolume_eq_genFun]; dsimp [tX]; ring

end SpindleFibrationJK

end Papers.arxiv_2502_20444
