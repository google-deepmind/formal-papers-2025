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

public import Papers.arxiv_2502_20444.SpindleFibrations

/-!
# $\mathbb{C}^d$ Fibrations over the Spindle and the Lens-Cone Fibration

Formalizes Section 5.1 of Luca Cassia and Kiril Hristov, *Constant maps in equivariant topological
strings and geometric modeling of fluxes* (`arXiv:2502.20444v4`): rank-one $\mathbb{C}^d$ vector
bundles over $\mathbb{WP}^1_{a,b}$ with toric charge matrix $Q = (-n_1, \dots, -n_d, a, b)$, their
equivariant volume and intersection generating function decompositions in unshifted and shifted
variables, equivariant constant-map contributions in all genera ($N_{0,0}$, $N_{1,0}$, and
$N_{\mathfrak{g} \ge 2, 0}$), the total-space mesonic twist and rational mesonic constraint, and
the $d = 1, a = b = 1, n = (2)$ lens-cone specialization matching $\mathbb{C}^2 / \mathbb{Z}_2$.

## Main declarations

- `Papers.arxiv_2502_20444.equivariantVolume_fibrationChargeMatrix`,
  `Papers.arxiv_2502_20444.equivariantVolume_cdSpindleFibration`,
  `Papers.arxiv_2502_20444.equivariantIntersectionGenFun_cdSpindleFibration`,
  `Papers.arxiv_2502_20444.equivariantIntersectionGenFun_cdSpindleFibration_shifted`
- `Papers.arxiv_2502_20444.equivConstMapZero_cdSpindleFibration`,
  `Papers.arxiv_2502_20444.equivConstMapOne_cdSpindleFibration`,
  `Papers.arxiv_2502_20444.equivConstMapHigher_cdSpindleFibration`
- `Papers.arxiv_2502_20444.isMesonicTwist_fibrationChargeMatrix_iff`,
  `Papers.arxiv_2502_20444.genFun_cdSpindleFibration_of_isMesonicTwist`,
  `Papers.arxiv_2502_20444.isMesonicEquivConstraint_fibrationChargeMatrix_iff`
- `Papers.arxiv_2502_20444.isMesonicEquivConstraint_lensConeFibration_iff`,
  `Papers.arxiv_2502_20444.genFun_lensConeFibration_of_isMesonicTwist`,
  `Papers.arxiv_2502_20444.equivConstMapZero_lensConeFibration_eq_half_complexPlane`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Section 5.1):
  `main.tex` lines 1644–1656, `main.tex` lines 1689–1690, `main.tex` lines 1719–1725, and
  `main.tex` lines 1754–1760 (lens-cone fibration).

## Formalization Notes

None in Section 5.1.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2502_20444

open AlgebraicTopology Finset Matrix

/-! ### 1. $\mathbb{C}^d$ Fiber over $\mathbb{WP}^1_{a,b}$: Volumes and Constant Maps -/

private lemma spindle_split {ν a b : ℝ} (hν : ν ≠ 0) (A0 B0 P0 A1 B1 P1 : ℝ) :
    (A0 + ν / a * B0) / (ν * P0) - (A1 + -ν / b * B1) / (ν * P1) =
      (A0 / P0 - A1 / P1) / ν + (B0 / (a * P0) + B1 / (b * P1)) := by
  rw [add_div, add_div, show ν / a * B0 / (ν * P0) = B0 / (a * P0) from by
      rw [show ν / a * B0 / (ν * P0) = (ν * ν⁻¹) * (B0 / (a * P0)) from by
        simp only [div_eq_mul_inv, mul_inv]; ring, mul_inv_cancel₀ hν, one_mul],
    show -ν / b * B1 / (ν * P1) = -(B1 / (b * P1)) from by
      rw [show -ν / b * B1 / (ν * P1) = -(ν * ν⁻¹) * (B1 / (b * P1)) from by
        simp only [div_eq_mul_inv, mul_inv]; ring, mul_inv_cancel₀ hν, neg_one_mul]]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma jkResidue_fibMat {d : ℕ} {n : Fin d → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin d, 0 ≤ n i) {η : Fin 1 → ℝ} (hη : 0 < η 0) (f : (Fin 1 → ℝ) → ℝ)
    (ε : Fin d → ℝ) (eP eM : ℝ) :
    jkResidue (fibrationChargeMatrix n a b) η f (Fin.addCases ε ![eP, eM]) =
      f (fun _ ↦ -eP / a) / ((a * eM - b * eP) * ∏ i : Fin d, fibrationShiftedEpsPlus n a ε eP i) -
      f (fun _ ↦ -eM / b) /
        ((a * eM - b * eP) * ∏ i : Fin d, fibrationShiftedEpsMinus n b ε eM i) := by
  let Q := fibrationChargeMatrix n a b; let j₀ := Fin.natAdd d (0 : Fin 2)
  let j₁ := Fin.natAdd d (1 : Fin 2)
  have hj01 : j₀ ≠ j₁ := fun h ↦ absurd (Fin.natAdd_injective 2 d h) (by decide)
  have hpoles : jkPoles Q η = {{j₀}, {j₁}} := by
    ext I; rw [mem_jkPoles_rank_one_pos Q hη, mem_insert, mem_singleton]; constructor
    · rintro ⟨j, hqj, rfl⟩; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with i | p
      · simp only [finSumFinEquiv_apply_left, Q, fibrationChargeMatrix_def, Matrix.of_apply,
          Fin.addCases_left] at hqj; linarith [hn i]
      · fin_cases p <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl)
      · exact ⟨j₀, by simpa [Q, j₀, fibrationChargeMatrix_def] using ha, rfl⟩
      · exact ⟨j₁, by simpa [Q, j₁, fibrationChargeMatrix_def] using hb, rfl⟩
  let fE : Fin d ↪ Fin (d + 2) := ⟨Fin.castAdd 2, Fin.castAdd_injective _ _⟩
  have hne (i : Fin d) (p : Fin 2) : Fin.castAdd 2 i ≠ Fin.natAdd d p := fun h ↦ by
    have := Fin.ext_iff.mp h; simp at this; omega
  have he0 : univ.erase j₀ = insert j₁ (univ.map fE) := by
    ext j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with i | p'
    · simp [j₀, j₁, fE, hne i 0, hne i 1]
    · fin_cases p' <;> simp [j₀, j₁, fE, fun x ↦ hne x 0, Fin.ext_iff]
  have he1 : univ.erase j₁ = insert j₀ (univ.map fE) := by
    ext j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with i | p'
    · simp [j₀, j₁, fE, hne i 0, hne i 1]
    · fin_cases p' <;> simp [j₀, j₁, fE, fun x ↦ hne x 1, Fin.ext_iff]
  have hnot (p : Fin 2) : Fin.natAdd d p ∉ univ.map fE := by simp [fE, fun i ↦ hne i p]
  have hq0 : Q 0 j₀ = a := by simp [Q, j₀, fibrationChargeMatrix_def]
  have hq1 : Q 0 j₁ = b := by simp [Q, j₁, fibrationChargeMatrix_def]
  rw [jkResidue_def, hpoles, sum_pair (fun h ↦ hj01 (singleton_injective h)),
    poleResidueTerm_rank_one Q j₀ (hq0 ▸ ha.ne'), poleResidueTerm_rank_one Q j₁ (hq1 ▸ hb.ne'),
    hq0, hq1, abs_of_pos ha, abs_of_pos hb, he0, he1, prod_insert (hnot 1), prod_insert (hnot 0),
    prod_map, prod_map]
  simp only [j₀, j₁, fE, Function.Embedding.coeFn_mk, Q, fibrationChargeMatrix_def, Matrix.of_apply,
    Fin.addCases_left, Fin.addCases_right, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [prod_congr rfl (fun i _ ↦ (by rw [fibrationShiftedEpsPlus_apply]; ring :
      ε i - eP * -n i / a = fibrationShiftedEpsPlus n a ε eP i)),
    prod_congr rfl (fun i _ ↦ (by rw [fibrationShiftedEpsMinus_apply]; ring :
      ε i - eM * -n i / b = fibrationShiftedEpsMinus n b ε eM i)),
    ← mul_assoc a, show a * (eM - eP * b / a) = a * eM - b * eP by field_simp [ha.ne'],
    ← mul_assoc b, show b * (eP - eM * a / b) = -(a * eM - b * eP) by field_simp [hb.ne']; ring,
    neg_mul, div_neg, ← sub_eq_add_neg]

private lemma roots_fibMat {d : ℕ} (n : Fin d → ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ε : Fin d → ℝ) (eP eM : ℝ) :
    equivChernRoot (fibrationChargeMatrix n a b) (Fin.addCases ε ![eP, eM]) (fun _ ↦ -eP / a) =
      Fin.addCases (fibrationShiftedEpsPlus n a ε eP) ![0, (a * eM - b * eP) / a] ∧
    equivChernRoot (fibrationChargeMatrix n a b) (Fin.addCases ε ![eP, eM]) (fun _ ↦ -eM / b) =
      Fin.addCases (fibrationShiftedEpsMinus n b ε eM) ![-(a * eM - b * eP) / b, 0] := by
  constructor <;>
  · ext j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with i | p
    · simp only [finSumFinEquiv_apply_left, equivChernRoot_def, Fin.sum_univ_one,
        fibrationChargeMatrix_def, Matrix.of_apply, Fin.addCases_left,
        fibrationShiftedEpsPlus_apply, fibrationShiftedEpsMinus_apply]; ring
    · fin_cases p <;>
      · simp only [finSumFinEquiv_apply_right, equivChernRoot_def, Fin.sum_univ_one,
          fibrationChargeMatrix_def, Matrix.of_apply, Fin.addCases_right, Fin.zero_eta,
          Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [ha, hb]; ring

section CdSpindleFibration
variable {d : ℕ} {n : Fin d → ℝ} {a b : ℝ} {η : Fin 1 → ℝ}

/-- Explicit rational formula for `equivariantVolume (fibrationChargeMatrix n a b)`
(`main.tex` lines 1644–1647). -/
theorem equivariantVolume_fibrationChargeMatrix (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin d, 0 ≤ n i) (hη : 0 < η 0) (t : Fin 1 → ℝ) (ε : Fin d → ℝ)
    (εPlus εMinus : ℝ) :
    equivariantVolume (fibrationChargeMatrix n a b) η t (Fin.addCases ε ![εPlus, εMinus]) =
      a ^ d * Real.exp (-εPlus * t 0 / a) /
        ((a * εMinus - b * εPlus) * ∏ i : Fin d, (a * ε i + n i * εPlus)) -
      b ^ d * Real.exp (-εMinus * t 0 / b) /
        ((a * εMinus - b * εPlus) * ∏ i : Fin d, (b * ε i + n i * εMinus)) := by
  rw [equivariantVolume_def, jkResidue_fibMat ha hb hn hη]; simp only [Fin.sum_univ_one]
  have hp (c x : ℝ) (hc : c ≠ 0) : (∏ i : Fin d, (c * ε i + n i * x)) =
      c ^ d * ∏ i : Fin d, (ε i + n i / c * x) := by
    rw [show c ^ d = ∏ _ : Fin d, c from by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by field_simp [hc]
  rw [hp a εPlus ha.ne', hp b εMinus hb.ne']; congr 1
  · rw [mul_left_comm _ (a ^ d), mul_div_mul_left _ _ (pow_ne_zero d ha.ne'),
      div_mul_eq_mul_div, neg_mul, ← fibrationShiftedEpsPlus_def]
  · rw [mul_left_comm _ (b ^ d), mul_div_mul_left _ _ (pow_ne_zero d hb.ne'),
      div_mul_eq_mul_div, neg_mul, ← fibrationShiftedEpsMinus_def]

/-- Decomposition of `equivariantVolume (fibrationChargeMatrix n a b)` in terms of
`equivariantVolume (complexSpaceCharge d)` (`main.tex` lines 1652–1656). -/
theorem equivariantVolume_cdSpindleFibration (ha : 0 < a) (hb : 0 < b) (hn : ∀ i : Fin d, 0 ≤ n i)
    (hη : 0 < η 0) (η₀ t₀ : Fin 0 → ℝ) (t : Fin 1 → ℝ) (ε : Fin d → ℝ) (εPlus εMinus : ℝ) :
    equivariantVolume (fibrationChargeMatrix n a b) η t (Fin.addCases ε ![εPlus, εMinus]) =
      Real.exp (-εPlus * t 0 / a) / (a * εMinus - b * εPlus) *
        equivariantVolume (complexSpaceCharge d) η₀ t₀ (fibrationShiftedEpsPlus n a ε εPlus) -
      Real.exp (-εMinus * t 0 / b) / (a * εMinus - b * εPlus) *
        equivariantVolume (complexSpaceCharge d) η₀ t₀ (fibrationShiftedEpsMinus n b ε εMinus) := by
  rw [equivariantVolume_def, jkResidue_fibMat ha hb hn hη, equivariantVolume_def,
    equivariantVolume_def, jkResidue_rank_zero, jkResidue_rank_zero]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Decomposition of `equivariantIntersectionGenFun (fibrationChargeMatrix n a b)` in terms of
`equivariantIntersectionGenFun (complexSpaceCharge d)`. -/
theorem equivariantIntersectionGenFun_cdSpindleFibration (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin d, 0 ≤ n i) (hη : 0 < η 0) (η₀ : Fin 0 → ℝ) (lam ε : Fin d → ℝ)
    (lamPlus lamMinus εPlus εMinus : ℝ) :
    equivariantIntersectionGenFun (fibrationChargeMatrix n a b) η
        (Fin.addCases lam ![lamPlus, lamMinus]) (Fin.addCases ε ![εPlus, εMinus]) =
      Real.exp ((a * εMinus - b * εPlus) / a * lamMinus) / (a * εMinus - b * εPlus) *
        equivariantIntersectionGenFun (complexSpaceCharge d) η₀ lam
          (fibrationShiftedEpsPlus n a ε εPlus) -
      Real.exp (-(a * εMinus - b * εPlus) / b * lamPlus) / (a * εMinus - b * εPlus) *
        equivariantIntersectionGenFun (complexSpaceCharge d) η₀ lam
          (fibrationShiftedEpsMinus n b ε εMinus) := by
  obtain ⟨hN, hS⟩ := roots_fibMat n ha.ne' hb.ne' ε εPlus εMinus
  rw [equivariantIntersectionGenFun_def, jkResidue_fibMat ha hb hn hη,
    equivariantIntersectionGenFun_def, equivariantIntersectionGenFun_def, jkResidue_rank_zero,
    jkResidue_rank_zero, hN, hS]
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero,
    equivChernRoot_zero_phi, Real.exp_add, div_eq_mul_inv, mul_inv]; ring

/-- Shifted-parameter form of `equivariantIntersectionGenFun (fibrationChargeMatrix n a b)` for
$d > 0$ (`main.tex` lines 1689–1690). -/
theorem equivariantIntersectionGenFun_cdSpindleFibration_shifted (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) (hn : ∀ i : Fin d, 0 ≤ n i) (hη : 0 < η 0) (η₀ : Fin 0 → ℝ) (lam ε : Fin d → ℝ)
    (lamPlus lamMinus εPlus εMinus : ℝ)
    (hεPlus : ∀ i : Fin d, fibrationShiftedEpsPlus n a ε εPlus i ≠ 0)
    (hεMinus : ∀ i : Fin d, fibrationShiftedEpsMinus n b ε εMinus i ≠ 0) :
    equivariantIntersectionGenFun (fibrationChargeMatrix n a b) η
        (Fin.addCases lam ![lamPlus, lamMinus]) (Fin.addCases ε ![εPlus, εMinus]) =
      (equivariantIntersectionGenFun (complexSpaceCharge d) η₀
          (fibrationShiftedLamPlus n a b lam lamMinus ε εPlus εMinus)
          (fibrationShiftedEpsPlus n a ε εPlus) -
        equivariantIntersectionGenFun (complexSpaceCharge d) η₀
          (fibrationShiftedLamMinus n a b lam lamPlus ε εPlus εMinus)
          (fibrationShiftedEpsMinus n b ε εMinus)) /
        (a * εMinus - b * εPlus) := by
  rw [equivariantIntersectionGenFun_cdSpindleFibration ha hb hn hη η₀]
  simp only [equivariantIntersectionGenFun_def, jkResidue_rank_zero, equivChernRoot_zero_phi]
  rw [sum_fibrationShiftedEpsPlus_mul_lamPlus hd n ha.ne' b lam lamMinus ε εPlus εMinus hεPlus,
    sum_fibrationShiftedEpsMinus_mul_lamMinus hd n a hb.ne' lam lamPlus ε εPlus εMinus hεMinus,
    Real.exp_add,
    show (∑ i : Fin d, fibrationShiftedEpsMinus n b ε εMinus i * lam i) -
      (a * εMinus - b * εPlus) / b * lamPlus = -(a * εMinus - b * εPlus) / b * lamPlus +
        ∑ i : Fin d, fibrationShiftedEpsMinus n b ε εMinus i * lam i from by ring, Real.exp_add]
  ring

/-- Genus-zero equivariant constant-map formula for the $\mathbb{C}^d$ fibration over
$\mathbb{WP}^1_{a,b}$. -/
theorem equivConstMapZero_cdSpindleFibration (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin d, 0 ≤ n i) (hη : 0 < η 0) (η₀ : Fin 0 → ℝ) (lam ε : Fin d → ℝ)
    (lamPlus lamMinus εPlus εMinus : ℝ)
    (hεPlus : ∀ i : Fin d, fibrationShiftedEpsPlus n a ε εPlus i ≠ 0)
    (hεMinus : ∀ i : Fin d, fibrationShiftedEpsMinus n b ε εMinus i ≠ 0) :
    equivConstMapZero (fibrationChargeMatrix n a b) η
        (Fin.addCases lam ![lamPlus, lamMinus]) (Fin.addCases ε ![εPlus, εMinus]) =
      (equivConstMapZero (complexSpaceCharge d) η₀
          (fibrationShiftedLamPlus n a b lam lamMinus ε εPlus εMinus)
          (fibrationShiftedEpsPlus n a ε εPlus) -
        equivConstMapZero (complexSpaceCharge d) η₀
          (fibrationShiftedLamMinus n a b lam lamPlus ε εPlus εMinus)
          (fibrationShiftedEpsMinus n b ε εMinus)) /
        (a * εMinus - b * εPlus) := by
  obtain ⟨hN, hS⟩ := roots_fibMat n ha.ne' hb.ne' ε εPlus εMinus
  rw [equivConstMapZero_eq_jkResidue, jkResidue_fibMat ha hb hn hη, equivConstMapZero_eq_jkResidue,
    equivConstMapZero_eq_jkResidue, jkResidue_rank_zero, jkResidue_rank_zero, hN, hS]
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero,
    equivChernRoot_zero_phi]
  rw [sum_fibrationShiftedEpsPlus_mul_lamPlus hd n ha.ne' b lam lamMinus ε εPlus εMinus hεPlus,
    sum_fibrationShiftedEpsMinus_mul_lamMinus hd n a hb.ne' lam lamPlus ε εPlus εMinus hεMinus]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Genus-one equivariant constant-map formula for the $\mathbb{C}^d$ fibration over
$\mathbb{WP}^1_{a,b}$. -/
theorem equivConstMapOne_cdSpindleFibration (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin d, 0 ≤ n i) (hη : 0 < η 0) (η₀ : Fin 0 → ℝ) (lam ε : Fin d → ℝ)
    (lamPlus lamMinus εPlus εMinus : ℝ) (hν : a * εMinus - b * εPlus ≠ 0)
    (hεPlus : ∀ i : Fin d, fibrationShiftedEpsPlus n a ε εPlus i ≠ 0)
    (hεMinus : ∀ i : Fin d, fibrationShiftedEpsMinus n b ε εMinus i ≠ 0) :
    equivConstMapOne (fibrationChargeMatrix n a b) η
        (Fin.addCases lam ![lamPlus, lamMinus]) (Fin.addCases ε ![εPlus, εMinus]) =
      (equivConstMapOne (complexSpaceCharge d) η₀
          (fibrationShiftedLamPlus n a b lam lamMinus ε εPlus εMinus)
          (fibrationShiftedEpsPlus n a ε εPlus) -
        equivConstMapOne (complexSpaceCharge d) η₀
          (fibrationShiftedLamMinus n a b lam lamPlus ε εPlus εMinus)
          (fibrationShiftedEpsMinus n b ε εMinus)) / (a * εMinus - b * εPlus) +
      (1 / 24 : ℝ) * ((∑ i, fibrationShiftedEpsPlus n a ε εPlus i *
            fibrationShiftedLamPlus n a b lam lamMinus ε εPlus εMinus i) *
          (∑ i, fibrationShiftedEpsPlus n a ε εPlus i) /
          (a * ∏ i, fibrationShiftedEpsPlus n a ε εPlus i) +
        (∑ i, fibrationShiftedEpsMinus n b ε εMinus i *
            fibrationShiftedLamMinus n a b lam lamPlus ε εPlus εMinus i) *
          (∑ i, fibrationShiftedEpsMinus n b ε εMinus i) /
          (b * ∏ i, fibrationShiftedEpsMinus n b ε εMinus i)) := by
  let eP := fibrationShiftedEpsPlus n a ε εPlus; let eM := fibrationShiftedEpsMinus n b ε εMinus
  let lP := fibrationShiftedLamPlus n a b lam lamMinus ε εPlus εMinus
  let lM := fibrationShiftedLamMinus n a b lam lamPlus ε εPlus εMinus
  let ν := a * εMinus - b * εPlus
  obtain ⟨hN, hS⟩ := roots_fibMat n ha.ne' hb.ne' ε εPlus εMinus
  rw [equivConstMapOne_eq_jkResidue_chernClass, jkResidue_fibMat ha hb hn hη,
    equivConstMapOne_eq_jkResidue_chernClass, equivConstMapOne_eq_jkResidue_chernClass,
    jkResidue_rank_zero, jkResidue_rank_zero, hN, hS,
    chernClass_addCases_spindle_right eP ![0, ν / a] (by simp) 1,
    chernClass_addCases_spindle_right eM ![-ν / b, 0] (by simp) 1,
    chernClass_one_eq_sum, chernClass_one_eq_sum]
  have hd0 : ∑ k : Fin (d + 2), Fin.addCases eP ![0, ν / a] k *
      Fin.addCases lam ![lamPlus, lamMinus] k = ∑ i : Fin d, eP i * lP i := by
    rw [show ∑ i, eP i * lP i = (∑ i, eP i * lam i) + ν / a * lamMinus from
      sum_fibrationShiftedEpsPlus_mul_lamPlus hd n ha.ne' b lam lamMinus ε εPlus εMinus hεPlus]
    simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
  have hd1 : ∑ k : Fin (d + 2), Fin.addCases eM ![-ν / b, 0] k *
      Fin.addCases lam ![lamPlus, lamMinus] k = ∑ i : Fin d, eM i * lM i := by
    rw [show ∑ i, eM i * lM i = (∑ i, eM i * lam i) - ν / b * lamPlus from
      sum_fibrationShiftedEpsMinus_mul_lamMinus hd n a hb.ne' lam lamPlus ε εPlus εMinus hεMinus]
    simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]; ring
  rw [hd0, hd1, show equivChernRoot (complexSpaceCharge d) eP 0 = eP from
    funext (equivChernRoot_zero_phi _ _), show equivChernRoot (complexSpaceCharge d) eM 0 = eM from
    funext (equivChernRoot_zero_phi _ _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_zero, add_mul]
  change (1 / 24 : ℝ) * (((chernClass eP 2 * ∑ i, eP i * lP i +
      ν / a * (∑ i, eP i) * ∑ i, eP i * lP i) / (ν * ∏ i, eP i)) -
      ((chernClass eM 2 * ∑ i, eM i * lM i + -ν / b * (∑ i, eM i) * ∑ i, eM i * lM i) /
        (ν * ∏ i, eM i))) = _
  rw [mul_assoc (ν / a), mul_assoc (-ν / b), spindle_split hν]; ring

/-- Higher-genus ($\mathfrak{g} \ge 2$) equivariant constant-map formula for the $\mathbb{C}^d$
fibration over $\mathbb{WP}^1_{a,b}$. -/
theorem equivConstMapHigher_cdSpindleFibration {g : ℕ} (hg : 2 ≤ g) (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin d, 0 ≤ n i) (hη : 0 < η 0) (η₀ : Fin 0 → ℝ) (ε : Fin d → ℝ)
    (εPlus εMinus : ℝ) (hν : a * εMinus - b * εPlus ≠ 0) :
    equivConstMapHigher (fibrationChargeMatrix n a b) η g (Fin.addCases ε ![εPlus, εMinus]) =
      (equivConstMapHigher (complexSpaceCharge d) η₀ g (fibrationShiftedEpsPlus n a ε εPlus) -
        equivConstMapHigher (complexSpaceCharge d) η₀ g
          (fibrationShiftedEpsMinus n b ε εMinus)) / (a * εMinus - b * εPlus) +
      (|(bernoulli (2 * g) : ℝ)| / (4 * (g : ℝ))) *
        (|(bernoulli (2 * g - 2) : ℝ)| / ((2 * g - 2 : ℕ) : ℝ)) *
        ((-1 : ℝ) ^ g / ((2 * g - 2).factorial : ℝ)) *
        ((∑ i, ∑ j ∈ univ.filter (i < ·),
            fibrationShiftedEpsPlus n a ε εPlus i * fibrationShiftedEpsPlus n a ε εPlus j) /
          (a * ∏ i, fibrationShiftedEpsPlus n a ε εPlus i) +
        (∑ i, ∑ j ∈ univ.filter (i < ·),
            fibrationShiftedEpsMinus n b ε εMinus i * fibrationShiftedEpsMinus n b ε εMinus j) /
          (b * ∏ i, fibrationShiftedEpsMinus n b ε εMinus i)) := by
  let eP := fibrationShiftedEpsPlus n a ε εPlus; let eM := fibrationShiftedEpsMinus n b ε εMinus
  let ν := a * εMinus - b * εPlus
  obtain ⟨hN, hS⟩ := roots_fibMat n ha.ne' hb.ne' ε εPlus εMinus
  rw [equivConstMapHigher_eq_jkResidue_chernClass, jkResidue_fibMat ha hb hn hη,
    equivConstMapHigher_eq_jkResidue_chernClass, equivConstMapHigher_eq_jkResidue_chernClass,
    jkResidue_rank_zero, jkResidue_rank_zero, hN, hS,
    chernClass_addCases_spindle_right eP ![0, ν / a] (by simp) 2,
    chernClass_addCases_spindle_right eM ![-ν / b, 0] (by simp) 2,
    chernClass_two_eq_sum_filter eP, chernClass_two_eq_sum_filter eM,
    show equivChernRoot (complexSpaceCharge d) eP 0 = eP from funext (equivChernRoot_zero_phi _ _),
    show equivChernRoot (complexSpaceCharge d) eM 0 = eM from funext (equivChernRoot_zero_phi _ _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_zero]
  have hsub : ((2 * g - 2 : ℕ) : ℝ) = 2 * (g : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hh : ((-1 : ℝ) ^ g / 2) * hodgeIntegralCube g = (|(bernoulli (2 * g) : ℝ)| / (4 * (g : ℝ))) *
      (|(bernoulli (2 * g - 2) : ℝ)| / ((2 * g - 2 : ℕ) : ℝ)) *
      ((-1 : ℝ) ^ g / ((2 * g - 2).factorial : ℝ)) := by rw [hodgeIntegralCube_def, hsub]; ring
  change (-1 : ℝ) ^ g / 2 * ((chernClass eP 3 + ν / a * _) / (ν * _) -
      (chernClass eM 3 + -ν / b * _) / (ν * _)) * hodgeIntegralCube g = _
  rw [spindle_split hν, ← hh]; dsimp only [eP, eM, ν]; ring

/-! ### 2. Total-Space Mesonic Twist, Mesonic Constraint, and Lens-Cone Fibration -/

/-- Characterization of `IsMesonicTwist` on `fibrationChargeMatrix n a b` (`main.tex` line 1719). -/
theorem isMesonicTwist_fibrationChargeMatrix_iff (n : Fin d → ℝ) (a b : ℝ) (lam : Fin d → ℝ)
    (lamPlus lamMinus : ℝ) :
    IsMesonicTwist (fibrationChargeMatrix n a b) (Fin.addCases lam ![lamPlus, lamMinus]) ↔
      a * lamPlus + b * lamMinus = ∑ i : Fin d, n i * lam i := by
  rw [isMesonicTwist_iff, Unique.forall_iff, fibrationChargeMatrix_def]
  simp only [Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, sum_neg_distrib]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Generating function of the $\mathbb{C}^d$ fibration at a total-space mesonic twist point
(`main.tex` lines 1723–1725). -/
theorem genFun_cdSpindleFibration_of_isMesonicTwist (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin d, 0 ≤ n i) (hη : 0 < η 0) {lamMes : Fin d → ℝ} {lamPlus lamMinus : ℝ}
    (hlam : IsMesonicTwist (fibrationChargeMatrix n a b)
      (Fin.addCases lamMes ![lamPlus, lamMinus])) (ε : Fin d → ℝ) (εPlus εMinus : ℝ) :
    equivariantIntersectionGenFun (fibrationChargeMatrix n a b) η
        (Fin.addCases lamMes ![lamPlus, lamMinus]) (Fin.addCases ε ![εPlus, εMinus]) =
      Real.exp (εPlus * lamPlus + εMinus * lamMinus + ∑ i : Fin d, ε i * lamMes i) /
        (a * εMinus - b * εPlus) *
        ((∏ i : Fin d, fibrationShiftedEpsPlus n a ε εPlus i)⁻¹ -
          (∏ i : Fin d, fibrationShiftedEpsMinus n b ε εMinus i)⁻¹) := by
  rw [genFun_of_isMesonicTwist η hlam, mesonicEquivVolume_def, equivariantVolume_def,
    jkResidue_fibMat ha hb hn hη]
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_one, Pi.zero_apply, mul_zero,
    Real.exp_zero]
  rw [show (∑ i, ε i * lamMes i) + (εPlus * lamPlus + εMinus * lamMinus) =
    εPlus * lamPlus + εMinus * lamMinus + ∑ i, ε i * lamMes i from by ring]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Rational characterization of `IsMesonicEquivConstraint` on the $\mathbb{C}^d$ fibration over
$\mathbb{WP}^1_{a,b}$. -/
theorem isMesonicEquivConstraint_fibrationChargeMatrix_iff (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin d, 0 ≤ n i) (hη : 0 < η 0) {lamMes : Fin d → ℝ} {lamPlus lamMinus : ℝ}
    (hlam : IsMesonicTwist (fibrationChargeMatrix n a b) (Fin.addCases lamMes ![lamPlus, lamMinus]))
    {ε : Fin d → ℝ} {εPlus εMinus : ℝ} (hν : a * εMinus - b * εPlus ≠ 0)
    (hεPlus : ∀ i : Fin d, fibrationShiftedEpsPlus n a ε εPlus i ≠ 0)
    (hεMinus : ∀ i : Fin d, fibrationShiftedEpsMinus n b ε εMinus i ≠ 0)
    (hdiff : (∏ j, fibrationShiftedEpsMinus n b ε εMinus j) -
      (∏ k, fibrationShiftedEpsPlus n a ε εPlus k) ≠ 0) :
    IsMesonicEquivConstraint (fibrationChargeMatrix n a b) η
        (Fin.addCases lamMes ![lamPlus, lamMinus]) (Fin.addCases ε ![εPlus, εMinus]) ↔
      a * εMinus = (a * εMinus - b * εPlus) * (∏ j, fibrationShiftedEpsMinus n b ε εMinus j) /
          ((∏ j, fibrationShiftedEpsMinus n b ε εMinus j) -
            (∏ k, fibrationShiftedEpsPlus n a ε εPlus k)) ∧
        b * εPlus = (a * εMinus - b * εPlus) * (∏ k, fibrationShiftedEpsPlus n a ε εPlus k) /
          ((∏ j, fibrationShiftedEpsMinus n b ε εMinus j) -
            (∏ k, fibrationShiftedEpsPlus n a ε εPlus k)) ∧
        ∀ i : Fin d, ε i = (fibrationShiftedEpsPlus n a ε εPlus i *
              (∏ j, fibrationShiftedEpsMinus n b ε εMinus j) -
            fibrationShiftedEpsMinus n b ε εMinus i *
              (∏ k, fibrationShiftedEpsPlus n a ε εPlus k)) /
          ((∏ j, fibrationShiftedEpsMinus n b ε εMinus j) -
            (∏ k, fibrationShiftedEpsPlus n a ε εPlus k)) := by
  let Pp := ∏ k, fibrationShiftedEpsPlus n a ε εPlus k
  let Pm := ∏ j, fibrationShiftedEpsMinus n b ε εMinus j; let ν := a * εMinus - b * εPlus
  have hPp : Pp ≠ 0 := prod_ne_zero_iff.mpr fun k _ ↦ hεPlus k
  have hPm : Pm ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ hεMinus j
  have hmes : mesonicEquivVolume (fibrationChargeMatrix n a b) η (Fin.addCases ε ![εPlus, εMinus]) =
      (Pm - Pp) / (ν * Pp * Pm) := by
    rw [mesonicEquivVolume_def, equivariantVolume_def, jkResidue_fibMat ha hb hn hη]
    simp only [Fin.sum_univ_one, Pi.zero_apply, mul_zero, Real.exp_zero]
    change 1 / (ν * Pp) - 1 / (ν * Pm) = _; field_simp [hν, hPp, hPm]
  have hne : equivariantIntersectionGenFun (fibrationChargeMatrix n a b) η
      (Fin.addCases lamMes ![lamPlus, lamMinus]) (Fin.addCases ε ![εPlus, εMinus]) ≠ 0 := by
    rw [genFun_of_isMesonicTwist η hlam, hmes]
    exact mul_ne_zero (Real.exp_pos _).ne'
      (div_ne_zero hdiff (mul_ne_zero (mul_ne_zero hν hPp) hPm))
  obtain ⟨hN, hS⟩ := roots_fibMat n ha.ne' hb.ne' ε εPlus εMinus
  have hrat (u v : ℝ) : (u / (ν * Pp) - v / (ν * Pm)) / ((Pm - Pp) / (ν * Pp * Pm)) =
      (u * Pm - v * Pp) / (Pm - Pp) := by
    rw [show u / (ν * Pp) - v / (ν * Pm) = (u * Pm - v * Pp) / (ν * Pp * Pm) by
      field_simp [hν, hPp, hPm], div_div_div_cancel_right₀ (mul_ne_zero (mul_ne_zero hν hPp) hPm)]
  rw [isMesonicEquivConstraint_iff_jkResidue η hlam hne, hmes]
  have hv (j : Fin (d + 2)) :
      (Fin.addCases (motive := fun _ ↦ ℝ) ε ![εPlus, εMinus] j =
        jkResidue (fibrationChargeMatrix n a b) η
          (fun φ ↦ equivChernRoot (fibrationChargeMatrix n a b)
            (Fin.addCases ε ![εPlus, εMinus]) φ j)
          (Fin.addCases ε ![εPlus, εMinus]) / ((Pm - Pp) / (ν * Pp * Pm))) ↔
      (Fin.addCases (motive := fun _ ↦ ℝ) ε ![εPlus, εMinus] j =
        (Fin.addCases (fibrationShiftedEpsPlus n a ε εPlus) ![0, ν / a] j * Pm -
          Fin.addCases (fibrationShiftedEpsMinus n b ε εMinus) ![-ν / b, 0] j * Pp) /
            (Pm - Pp)) := by
    rw [jkResidue_fibMat ha hb hn hη, hN, hS]; exact Iff.of_eq (congrArg _ (hrat _ _))
  simp_rw [hv]; constructor
  · intro h; have h0 := h (Fin.natAdd d 0); have h1 := h (Fin.natAdd d 1)
    simp only [Fin.addCases_right, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_sub,
      sub_zero] at h0 h1
    refine ⟨?_, ?_, fun i ↦ by simpa only [Fin.addCases_left] using h (Fin.castAdd 2 i)⟩
    · change a * εMinus = ν * Pm / (Pm - Pp)
      rw [congrArg (a * ·) h1]; field_simp [ha.ne', hdiff]
    · change b * εPlus = ν * Pp / (Pm - Pp)
      rw [congrArg (b * ·) h0]; field_simp [hb.ne', hdiff]
  · rintro ⟨h1, h0, hf⟩ j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with i | p
    · simpa only [finSumFinEquiv_apply_left, Fin.addCases_left] using hf i
    · fin_cases p
      · simp only [finSumFinEquiv_apply_right, Fin.zero_eta, Fin.addCases_right,
          Matrix.cons_val_zero, zero_mul, zero_sub]
        have h0' : b * εPlus = ν * Pp / (Pm - Pp) := h0
        exact mul_left_cancel₀ hb.ne' (by rw [h0']; field_simp [hb.ne', hdiff])
      · simp only [finSumFinEquiv_apply_right, Fin.mk_one, Fin.addCases_right, Matrix.cons_val_one,
          Matrix.cons_val_zero, zero_mul, sub_zero]
        have h1' : a * εMinus = ν * Pm / (Pm - Pp) := h1
        exact mul_left_cancel₀ ha.ne' (by rw [h1']; field_simp [ha.ne', hdiff])

end CdSpindleFibration

/-- On the $d = 1, a = b = 1, n = (2)$ lens-cone fibration over $\mathbb{P}^1$, the total-space
mesonic constraint reduces to $\epsilon_1 = 0$ (`main.tex` line 1754). -/
theorem isMesonicEquivConstraint_lensConeFibration_iff {η : Fin 1 → ℝ} (hη : 0 < η 0)
    {lamMes : Fin 1 → ℝ} {lamPlus lamMinus : ℝ}
    (hlam : IsMesonicTwist (fibrationChargeMatrix ![2] 1 1)
      (Fin.addCases lamMes ![lamPlus, lamMinus]))
    {ε : Fin 1 → ℝ} {εPlus εMinus : ℝ} (hν : εMinus ≠ εPlus) (hεPlus : ε 0 + 2 * εPlus ≠ 0)
    (hεMinus : ε 0 + 2 * εMinus ≠ 0) :
    IsMesonicEquivConstraint (fibrationChargeMatrix ![2] 1 1) η
        (Fin.addCases lamMes ![lamPlus, lamMinus]) (Fin.addCases ε ![εPlus, εMinus]) ↔ ε 0 = 0 := by
  have hPdiff : (∏ j : Fin 1, fibrationShiftedEpsMinus ![2] 1 ε εMinus j) -
      (∏ k : Fin 1, fibrationShiftedEpsPlus ![2] 1 ε εPlus k) ≠ 0 := by
    simp only [Fin.prod_univ_one, fibrationShiftedEpsMinus_apply, fibrationShiftedEpsPlus_apply,
      Matrix.cons_val_zero]; intro h; apply hν; linarith
  rw [isMesonicEquivConstraint_fibrationChargeMatrix_iff zero_lt_one zero_lt_one
    (fun i ↦ by fin_cases i; norm_num) hη hlam (sub_ne_zero.mpr (by simpa using hν))
    (fun i ↦ by fin_cases i; simpa [fibrationShiftedEpsPlus_apply] using hεPlus)
    (fun i ↦ by fin_cases i; simpa [fibrationShiftedEpsMinus_apply] using hεMinus) hPdiff]
  simp only [Fin.prod_univ_one, Fin.forall_fin_one, fibrationShiftedEpsMinus_apply,
    fibrationShiftedEpsPlus_apply, Matrix.cons_val_zero, one_mul, div_one]
  rw [show ε 0 + 2 * εMinus - (ε 0 + 2 * εPlus) = 2 * (εMinus - εPlus) by ring]; constructor
  · rintro ⟨h1, _, _⟩
    exact (mul_eq_zero.mp (by
      linarith [(eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hν))).mp h1] :
        (εMinus - εPlus) * ε 0 = 0)).resolve_left (sub_ne_zero.mpr hν)
  · intro h0; rw [h0]; refine ⟨?_, ?_, by ring⟩ <;> · field_simp [sub_ne_zero.mpr hν]; ring

/-- At $\epsilon_1 = 0$, the mesonic generating function of the $d = 1, a = b = 1, n = (2)$
fibration equals $(2 \epsilon_+ \epsilon_-)^{-1} \mathrm{e}^{\epsilon_+ \lambda^+ +
\epsilon_- \lambda^-}$, matching $\mathbb{C}^2 / \mathbb{Z}_2$ (`main.tex` line 1758). -/
theorem genFun_lensConeFibration_of_isMesonicTwist {η : Fin 1 → ℝ} (hη : 0 < η 0)
    {lamMes : Fin 1 → ℝ} {lamPlus lamMinus : ℝ}
    (hlam : IsMesonicTwist (fibrationChargeMatrix ![2] 1 1)
      (Fin.addCases lamMes ![lamPlus, lamMinus]))
    {εPlus εMinus : ℝ} (hν : εMinus ≠ εPlus) (hεPlus : εPlus ≠ 0) (hεMinus : εMinus ≠ 0) :
    equivariantIntersectionGenFun (fibrationChargeMatrix ![2] 1 1) η
        (Fin.addCases lamMes ![lamPlus, lamMinus]) (Fin.addCases 0 ![εPlus, εMinus]) =
      (2 * εPlus * εMinus)⁻¹ * Real.exp (εPlus * lamPlus + εMinus * lamMinus) := by
  rw [genFun_cdSpindleFibration_of_isMesonicTwist zero_lt_one zero_lt_one
    (fun i ↦ by fin_cases i; norm_num) hη hlam 0 εPlus εMinus]
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, Pi.zero_apply, zero_mul, add_zero, one_mul,
    fibrationShiftedEpsPlus_apply, fibrationShiftedEpsMinus_apply, Matrix.cons_val_zero,
    zero_add, div_one]
  field_simp [sub_ne_zero.mpr hν, hεPlus, hεMinus]

/-- At $\epsilon_1 = 0$, the genus-zero constant-map term of the $d = 1, a = b = 1, n = (2)$
fibration equals $\frac{1}{2} N_{0,0}^{\mathbb{C}^2}$ (`main.tex` line 1760). -/
theorem equivConstMapZero_lensConeFibration_eq_half_complexPlane {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (η₀ : Fin 0 → ℝ) {lamMes : Fin 1 → ℝ} {lamPlus lamMinus : ℝ}
    (hlam : IsMesonicTwist (fibrationChargeMatrix ![2] 1 1)
      (Fin.addCases lamMes ![lamPlus, lamMinus]))
    {εPlus εMinus : ℝ} (hν : εMinus ≠ εPlus) (hεPlus : εPlus ≠ 0) (hεMinus : εMinus ≠ 0) :
    equivConstMapZero (fibrationChargeMatrix ![2] 1 1) η
        (Fin.addCases lamMes ![lamPlus, lamMinus]) (Fin.addCases 0 ![εPlus, εMinus]) =
      (1 / 2 : ℝ) * equivConstMapZero (complexSpaceCharge 2) η₀
        ![lamPlus, lamMinus] ![εPlus, εMinus] := by
  rw [equivConstMapZero_of_isMesonicTwist η hlam, equivConstMapZero_eq_jkResidue,
    jkResidue_rank_zero]
  have h0t : IsMesonicTwist (fibrationChargeMatrix ![2] 1 1)
      (Fin.addCases (0 : Fin 1 → ℝ) ![0, 0]) :=
    (isMesonicTwist_fibrationChargeMatrix_iff ![2] 1 1 0 0 0).mpr (by simp)
  have hmes : mesonicEquivVolume (fibrationChargeMatrix ![2] 1 1) η
      (Fin.addCases 0 ![εPlus, εMinus]) = (2 * εPlus * εMinus)⁻¹ := by
    have h0 := genFun_lensConeFibration_of_isMesonicTwist hη h0t hν hεPlus hεMinus
    rw [genFun_of_isMesonicTwist η h0t] at h0
    have hd : ∑ i : Fin (1 + 2), Fin.addCases (motive := fun _ ↦ ℝ) 0 ![εPlus, εMinus] i *
        Fin.addCases (motive := fun _ ↦ ℝ) 0 ![0, 0] i = 0 := by
      rw [Fin.sum_univ_add]; simp [Fin.sum_univ_two]
    simpa [hd] using h0
  rw [hmes]; simp only [Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_two, Fin.prod_univ_two,
    Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, zero_mul, zero_add,
    equivChernRoot_zero_phi, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end Papers.arxiv_2502_20444
