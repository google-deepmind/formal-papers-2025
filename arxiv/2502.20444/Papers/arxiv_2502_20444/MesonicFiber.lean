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
# Mesonic Spindle Fibers, Fiber-Mesonic Constant Maps, and Wrapped-Brane Extremization

Formalizes the reduced mesonic-fiber identities and fiber-mesonic constant-map formulas of
Section 5.2 together with the wrapped-brane $\mathcal{I}$-extremization relations of Section 6.2 of
Luca Cassia and Kiril Hristov, *Constant maps in equivariant topological strings and geometric
modeling of fluxes* (`arXiv:2502.20444v4`): reduced fibration fluxes
$p_\alpha = \sum_i v_\alpha^i n_i$, shift compatibility of effective equivariant parameters
$\nu_\alpha$, reduced generating function factorization in shifted $(\mu_\pm, \nu^\pm)$ variables,
genus-zero and genus-one constant maps under a fiber-mesonic twist (and Calabi–Yau simplification),
and the fan-cokernel contraction of $\partial_{\lambda^i} N_{0,0}^Y$ at wrapped-brane extremization
points with an explicit Calabi–Yau fourfold non-vacuity witness.

## Main declarations

- `Papers.arxiv_2502_20444.reducedFibrationCharge`,
  `Papers.arxiv_2502_20444.reducedFibrationCharge_zero_eq_add`,
  `Papers.arxiv_2502_20444.effectiveEquivParam_fibrationShifted`,
  `Papers.arxiv_2502_20444.genFun_spindleFibration_mesonicReduced`
- `Papers.arxiv_2502_20444.equivConstMapZero_spindleFibration_of_isMesonicTwist`,
  `Papers.arxiv_2502_20444.equivConstMapOne_spindleFibration_of_isMesonicTwist`,
  `Papers.arxiv_2502_20444.equivConstMapOne_spindleFibration_of_isCalabiYau`
- `Papers.arxiv_2502_20444.sum_fan_mul_partialDeriv_fiber_equivConstMapZero`,
  `Papers.arxiv_2502_20444.sum_partialDeriv_equivConstMapZero_eq_zero_of_wrappedBrane`,
  `Papers.arxiv_2502_20444.wrappedBrane_nonvacuity_witness`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Sections 5.2 & 6.2):
  `\label{eq:reducedintermsoforiginalcharges}`, `main.tex` lines 1836–1847,
  `main.tex` lines 1942–1949, and
  `\label{eq:importantrelationfibered2}`.

## Formalization Notes

None in this module.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2502_20444

open AlgebraicTopology Finset Matrix

/-! ### 1. Reduced Fibration Charges and Mesonic-Fiber Generating Function (Section 5.2) -/

private lemma jkResidue_const {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ) (c : ℝ)
    (e : Fin n → ℝ) : jkResidue Q η (fun _ ↦ c) e = c * mesonicEquivVolume Q η e := by
  rw [mesonicEquivVolume_def, equivariantVolume_def, ← jkResidue_smul]
  exact jkResidue_congr fun _ ↦ by simp

/-- Reduced fibration charges $p_\alpha = \sum_i v_\alpha^i n_i$. -/
def reducedFibrationCharge {n d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ) (nFlux : Fin n → ℝ)
    (α : Fin d) : ℝ := ∑ i : Fin n, v i α * nFlux i

/-- Function-level unfolding of `reducedFibrationCharge`. -/
theorem reducedFibrationCharge_def {n d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ)
    (nFlux : Fin n → ℝ) :
    reducedFibrationCharge v nFlux = fun α ↦ ∑ i : Fin n, v i α * nFlux i := rfl

/-- Coordinate evaluation of `reducedFibrationCharge`. -/
@[simp, grind =]
theorem reducedFibrationCharge_apply {n d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ)
    (nFlux : Fin n → ℝ) (α : Fin d) :
    reducedFibrationCharge v nFlux α = ∑ i : Fin n, v i α * nFlux i := rfl

/-- When $v_0^i = 1$ for all $i$ and $\sum_i n_i = a + b$, $p_0 = a + b$ (`main.tex` line 1836). -/
theorem reducedFibrationCharge_zero_eq_add {n d : ℕ} (hd : 0 < d) (v : Matrix (Fin n) (Fin d) ℝ)
    (nFlux : Fin n → ℝ) {a b : ℝ} (hv0 : ∀ i : Fin n, v i ⟨0, hd⟩ = 1)
    (hCY : ∑ i : Fin n, nFlux i = a + b) : reducedFibrationCharge v nFlux ⟨0, hd⟩ = a + b := by
  simp [hv0, hCY]

/-- Effective equivariant parameters commute with the north- and south-pole fibration shifts, and
$\nu_\alpha^- - \nu_\alpha^+ = \frac{p_\alpha}{a b}\bar\nu$ (`main.tex` lines 1841–1847). -/
theorem effectiveEquivParam_fibrationShifted {n d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ)
    (nFlux : Fin n → ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ε : Fin n → ℝ) (εPlus εMinus : ℝ) :
    effectiveEquivParam v (fibrationShiftedEpsPlus nFlux a ε εPlus) =
        fibrationShiftedEpsPlus (reducedFibrationCharge v nFlux) a (effectiveEquivParam v ε)
          εPlus ∧
      effectiveEquivParam v (fibrationShiftedEpsMinus nFlux b ε εMinus) =
        fibrationShiftedEpsMinus (reducedFibrationCharge v nFlux) b (effectiveEquivParam v ε)
          εMinus ∧
      ∀ α : Fin d, effectiveEquivParam v (fibrationShiftedEpsMinus nFlux b ε εMinus) α -
          effectiveEquivParam v (fibrationShiftedEpsPlus nFlux a ε εPlus) α =
        reducedFibrationCharge v nFlux α / (a * b) * (a * εMinus - b * εPlus) := by
  have hS (c x : ℝ) : effectiveEquivParam v (fun i ↦ ε i + nFlux i / c * x) =
      fun α ↦ effectiveEquivParam v ε α + reducedFibrationCharge v nFlux α / c * x :=
    funext fun α ↦ by
      simp only [effectiveEquivParam_apply, reducedFibrationCharge_apply, mul_add, sum_add_distrib,
        Finset.sum_div, Finset.sum_mul]; congr 1; exact sum_congr rfl fun _ _ ↦ by ring
  refine ⟨by rw [fibrationShiftedEpsPlus_def, fibrationShiftedEpsPlus_def, hS],
    by rw [fibrationShiftedEpsMinus_def, fibrationShiftedEpsMinus_def, hS], fun α ↦ ?_⟩
  rw [fibrationShiftedEpsPlus_def, fibrationShiftedEpsMinus_def, hS a εPlus, hS b εMinus]
  field_simp [ha, hb]; ring

/-- Reduced mesonic-fiber generating function factorization in shifted $(\mu_\pm, \nu^\pm)$
variables (`\label{eq:MZequivolmesonicoverspindle}`, `main.tex` lines 1851–1858). -/
theorem genFun_spindleFibration_mesonicReduced {r n d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {nFlux : Fin n → ℝ} (hn : ∀ i : Fin n, 0 ≤ nFlux i)
    {QX : Matrix (Fin r) (Fin n) ℝ} {v : Matrix (Fin n) (Fin d) ℝ} (hv : IsFanCokernel QX v)
    {η0 : ℝ} (hη0 : 0 < η0) (ηX : Fin r → ℝ) (lamPlus lamMinus : ℝ) (μ : Fin d → ℝ)
    (ε : Fin n → ℝ) (εPlus εMinus : ℝ)
    (hνP : ∀ α : Fin d, effectiveEquivParam v (fibrationShiftedEpsPlus nFlux a ε εPlus) α ≠ 0)
    (hνM : ∀ α : Fin d, effectiveEquivParam v (fibrationShiftedEpsMinus nFlux b ε εMinus) α ≠ 0) :
    equivariantIntersectionGenFun (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX)
        (Fin.addCases ![lamPlus, lamMinus] (mesonicLambda v μ))
        (Fin.addCases ![εPlus, εMinus] ε) =
      (Real.exp (∑ α, fibrationShiftedEpsPlus (reducedFibrationCharge v nFlux) a
            (effectiveEquivParam v ε) εPlus α *
          fibrationShiftedLamPlus (reducedFibrationCharge v nFlux) a b μ lamMinus
            (effectiveEquivParam v ε) εPlus εMinus α) *
          mesonicEquivVolume QX ηX (fibrationShiftedEpsPlus nFlux a ε εPlus) -
        Real.exp (∑ α, fibrationShiftedEpsMinus (reducedFibrationCharge v nFlux) b
            (effectiveEquivParam v ε) εMinus α *
          fibrationShiftedLamMinus (reducedFibrationCharge v nFlux) a b μ lamPlus
            (effectiveEquivParam v ε) εPlus εMinus α) *
          mesonicEquivVolume QX ηX (fibrationShiftedEpsMinus nFlux b ε εMinus)) /
        (a * εMinus - b * εPlus) := by
  have hlam := isMesonicTwist_mesonicLambda hv μ
  obtain ⟨hP, hM, _⟩ := effectiveEquivParam_fibrationShifted v nFlux ha.ne' hb.ne' ε εPlus εMinus
  rw [equivariantIntersectionGenFun_spindleFibration QX ha hb hn hη0 ηX,
    genFun_of_isMesonicTwist ηX hlam, genFun_of_isMesonicTwist ηX hlam, sum_eps_mul_mesonicLambda,
    sum_eps_mul_mesonicLambda,
    sum_fibrationShiftedEpsPlus_mul_lamPlus hd _ ha.ne' b μ lamMinus _ εPlus εMinus
      (fun α ↦ hP ▸ hνP α),
    sum_fibrationShiftedEpsMinus_mul_lamMinus hd _ a hb.ne' μ lamPlus _ εPlus εMinus
      (fun α ↦ hM ▸ hνM α),
    Real.exp_add,
    show (∑ α, fibrationShiftedEpsMinus (reducedFibrationCharge v nFlux) b
        (effectiveEquivParam v ε) εMinus α * μ α) - (a * εMinus - b * εPlus) / b * lamPlus =
      -(a * εMinus - b * εPlus) / b * lamPlus + ∑ α, fibrationShiftedEpsMinus
        (reducedFibrationCharge v nFlux) b (effectiveEquivParam v ε) εMinus α * μ α from by ring,
    Real.exp_add, ← fibrationShiftedEpsPlus_def, ← fibrationShiftedEpsMinus_def, hP, hM]
  ring

/-! ### 2. Fiber-Mesonic Constant Maps in Genera 0 and 1 (Section 5.2) -/

private lemma spindle_dot_mes {r n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (nFlux : Fin n → ℝ)
    {QX : Matrix (Fin r) (Fin n) ℝ} (lP lM : ℝ) {lamMes : Fin n → ℝ}
    (hlam : IsMesonicTwist QX lamMes) (ε : Fin n → ℝ) (eP eM : ℝ) (φX : Fin r → ℝ) :
    (∑ j, equivChernRoot (spindleFibrationCharge a b nFlux QX) (Fin.addCases ![eP, eM] ε)
        (Fin.cons (-eP / a) φX) j * Fin.addCases ![lP, lM] lamMes j =
      (a * eM - b * eP) / a * lM + ∑ i, fibrationShiftedEpsPlus nFlux a ε eP i * lamMes i) ∧
    (∑ j, equivChernRoot (spindleFibrationCharge a b nFlux QX) (Fin.addCases ![eP, eM] ε)
        (Fin.cons (-eM / b) φX) j * Fin.addCases ![lP, lM] lamMes j =
      -((a * eM - b * eP) / b) * lP + ∑ i, fibrationShiftedEpsMinus nFlux b ε eM i * lamMes i) := by
  obtain ⟨hP, hM⟩ := equivChernRoot_spindleFibrationCharge ha hb nFlux QX eP eM ε φX
  constructor
  · rw [hP]
    simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
    rw [sum_equivChernRoot_mul_of_isMesonicTwist hlam]
  · rw [hM]
    simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
    rw [sum_equivChernRoot_mul_of_isMesonicTwist hlam]; ring

section FiberMesonicConstMaps
variable {r n : ℕ} {a b : ℝ} {nFlux : Fin n → ℝ} {QX : Matrix (Fin r) (Fin n) ℝ}
  {η0 : ℝ} (ηX : Fin r → ℝ) (lamPlus lamMinus : ℝ) {lamMes : Fin n → ℝ}
  (ε : Fin n → ℝ) (εPlus εMinus : ℝ)

/-- Genus-zero constant-map formula for a spindle fibration with fiber-mesonic twist. -/
theorem equivConstMapZero_spindleFibration_of_isMesonicTwist (hn0 : 0 < n) (ha : 0 < a)
    (hb : 0 < b) (hn : ∀ i : Fin n, 0 ≤ nFlux i) (hη0 : 0 < η0) (hlam : IsMesonicTwist QX lamMes)
    (hεPlus : ∀ i : Fin n, fibrationShiftedEpsPlus nFlux a ε εPlus i ≠ 0)
    (hεMinus : ∀ i : Fin n, fibrationShiftedEpsMinus nFlux b ε εMinus i ≠ 0) :
    equivConstMapZero (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX)
        (Fin.addCases ![lamPlus, lamMinus] lamMes) (Fin.addCases ![εPlus, εMinus] ε) =
      ((1 / 6 : ℝ) * (∑ i, fibrationShiftedEpsPlus nFlux a ε εPlus i *
            fibrationShiftedLamPlus nFlux a b lamMes lamMinus ε εPlus εMinus i) ^ 3 *
          mesonicEquivVolume QX ηX (fibrationShiftedEpsPlus nFlux a ε εPlus) -
        (1 / 6 : ℝ) * (∑ i, fibrationShiftedEpsMinus nFlux b ε εMinus i *
            fibrationShiftedLamMinus nFlux a b lamMes lamPlus ε εPlus εMinus i) ^ 3 *
          mesonicEquivVolume QX ηX (fibrationShiftedEpsMinus nFlux b ε εMinus)) /
        (a * εMinus - b * εPlus) := by
  rw [equivConstMapZero_eq_jkResidue, jkResidue_spindleFibrationCharge QX ha hb hn hη0 ηX]
  simp_rw [(spindle_dot_mes ha.ne' hb.ne' nFlux lamPlus lamMinus hlam ε εPlus εMinus _).1,
    (spindle_dot_mes ha.ne' hb.ne' nFlux lamPlus lamMinus hlam ε εPlus εMinus _).2, jkResidue_const,
    sum_fibrationShiftedEpsPlus_mul_lamPlus hn0 nFlux ha.ne' b lamMes lamMinus ε εPlus εMinus
      hεPlus,
    sum_fibrationShiftedEpsMinus_mul_lamMinus hn0 nFlux a hb.ne' lamMes lamPlus ε εPlus εMinus
      hεMinus]; ring

/-- Genus-one constant-map formula for a spindle fibration with fiber-mesonic twist. -/
theorem equivConstMapOne_spindleFibration_of_isMesonicTwist (hn0 : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin n, 0 ≤ nFlux i) (hη0 : 0 < η0) (hlam : IsMesonicTwist QX lamMes)
    (hν : a * εMinus - b * εPlus ≠ 0)
    (hεPlus : ∀ i : Fin n, fibrationShiftedEpsPlus nFlux a ε εPlus i ≠ 0)
    (hεMinus : ∀ i : Fin n, fibrationShiftedEpsMinus nFlux b ε εMinus i ≠ 0) :
    equivConstMapOne (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX)
        (Fin.addCases ![lamPlus, lamMinus] lamMes) (Fin.addCases ![εPlus, εMinus] ε) =
      ((1 / 24 : ℝ) * (∑ i, fibrationShiftedEpsPlus nFlux a ε εPlus i *
            fibrationShiftedLamPlus nFlux a b lamMes lamMinus ε εPlus εMinus i) *
          (∑ i, ∑ j ∈ univ.filter (i < ·), iteratedPartialDeriv ![i, j]
            (fun l ↦ equivariantIntersectionGenFun QX ηX l
              (fibrationShiftedEpsPlus nFlux a ε εPlus)) 0) -
        (1 / 24 : ℝ) * (∑ i, fibrationShiftedEpsMinus nFlux b ε εMinus i *
            fibrationShiftedLamMinus nFlux a b lamMes lamPlus ε εPlus εMinus i) *
          (∑ i, ∑ j ∈ univ.filter (i < ·), iteratedPartialDeriv ![i, j]
            (fun l ↦ equivariantIntersectionGenFun QX ηX l
              (fibrationShiftedEpsMinus nFlux b ε εMinus)) 0)) /
        (a * εMinus - b * εPlus) +
      (1 / (24 * a * b) : ℝ) *
        (b * (∑ i, partialDeriv i (fun l ↦ equivariantIntersectionGenFun QX ηX l
            (fibrationShiftedEpsPlus nFlux a ε εPlus)) 0) *
          (∑ i, fibrationShiftedEpsPlus nFlux a ε εPlus i *
            fibrationShiftedLamPlus nFlux a b lamMes lamMinus ε εPlus εMinus i) +
          a * (∑ i, partialDeriv i (fun l ↦ equivariantIntersectionGenFun QX ηX l
            (fibrationShiftedEpsMinus nFlux b ε εMinus)) 0) *
          (∑ i, fibrationShiftedEpsMinus nFlux b ε εMinus i *
            fibrationShiftedLamMinus nFlux a b lamMes lamPlus ε εPlus εMinus i)) := by
  let QY := spindleFibrationCharge a b nFlux QX; let ν := a * εMinus - b * εPlus
  let eP := fibrationShiftedEpsPlus nFlux a ε εPlus
  let eM := fibrationShiftedEpsMinus nFlux b ε εMinus
  let lP := fibrationShiftedLamPlus nFlux a b lamMes lamMinus ε εPlus εMinus
  let lM := fibrationShiftedLamMinus nFlux a b lamMes lamPlus ε εPlus εMinus
  have h1s (e : Fin n → ℝ) : ∑ i, partialDeriv i (fun l ↦ equivariantIntersectionGenFun QX ηX l e)
      0 = jkResidue QX ηX (fun φ ↦ ∑ i, equivChernRoot QX e φ i) e := by
    simp_rw [show ∀ i, partialDeriv i (fun l ↦ equivariantIntersectionGenFun QX ηX l e) 0 =
      jkResidue QX ηX (fun φ ↦ equivChernRoot QX e φ i) e from fun i ↦ by
        simpa [iteratedPartialDeriv_succ, iteratedPartialDeriv_zero] using
          iteratedPartialDeriv_genFun QX ηX ![i] 0 e, ← jkResidue_sum]
  have h2s (e : Fin n → ℝ) : (∑ i, ∑ j ∈ univ.filter (i < ·), iteratedPartialDeriv ![i, j]
      (fun l ↦ equivariantIntersectionGenFun QX ηX l e) 0) =
      jkResidue QX ηX (fun φ ↦ chernClass (equivChernRoot QX e φ) 2) e := by
    have hij (i j : Fin n) : iteratedPartialDeriv ![i, j]
        (fun l ↦ equivariantIntersectionGenFun QX ηX l e) 0 =
        jkResidue QX ηX (fun φ ↦ equivChernRoot QX e φ i * equivChernRoot QX e φ j) e := by
      have h := equivariantIntersectionNumber_eq_jkResidue QX ηX ![i, j] e
      rw [equivariantIntersectionNumber_def] at h
      exact h.trans (jkResidue_congr fun φ ↦ by simp [Fin.prod_univ_two])
    simp_rw [hij, ← jkResidue_sum]
    exact jkResidue_congr fun φ ↦ (chernClass_two_eq_sum_filter _).symm
  rw [equivConstMapOne_eq_jkResidue_chernClass, jkResidue_spindleFibrationCharge QX ha hb hn hη0 ηX]
  have hP (φX : Fin r → ℝ) : chernClass (equivChernRoot QY (Fin.addCases ![εPlus, εMinus] ε)
        (Fin.cons (-εPlus / a) φX)) 2 * (∑ j, equivChernRoot QY (Fin.addCases ![εPlus, εMinus] ε)
          (Fin.cons (-εPlus / a) φX) j * Fin.addCases ![lamPlus, lamMinus] lamMes j) =
      (∑ i, eP i * lP i) * chernClass (equivChernRoot QX eP φX) 2 +
        (ν / a * ∑ i, eP i * lP i) * (∑ i, equivChernRoot QX eP φX i) := by
    rw [(spindle_dot_mes ha.ne' hb.ne' nFlux lamPlus lamMinus hlam ε εPlus εMinus φX).1,
      (equivChernRoot_spindleFibrationCharge ha.ne' hb.ne' nFlux QX εPlus εMinus ε φX).1,
      chernClass_addCases_spindle_left ![0, ν / a] _ (by simp) 1, chernClass_one_eq_sum,
      show ∑ i, eP i * lP i = (∑ i, eP i * lamMes i) + ν / a * lamMinus from
        sum_fibrationShiftedEpsPlus_mul_lamPlus hn0 nFlux ha.ne' b lamMes lamMinus ε εPlus εMinus
          hεPlus]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]; ring
  have hM (φX : Fin r → ℝ) : chernClass (equivChernRoot QY (Fin.addCases ![εPlus, εMinus] ε)
        (Fin.cons (-εMinus / b) φX)) 2 * (∑ j, equivChernRoot QY (Fin.addCases ![εPlus, εMinus] ε)
          (Fin.cons (-εMinus / b) φX) j * Fin.addCases ![lamPlus, lamMinus] lamMes j) =
      (∑ i, eM i * lM i) * chernClass (equivChernRoot QX eM φX) 2 +
        (-ν / b * ∑ i, eM i * lM i) * (∑ i, equivChernRoot QX eM φX i) := by
    rw [(spindle_dot_mes ha.ne' hb.ne' nFlux lamPlus lamMinus hlam ε εPlus εMinus φX).2,
      (equivChernRoot_spindleFibrationCharge ha.ne' hb.ne' nFlux QX εPlus εMinus ε φX).2,
      chernClass_addCases_spindle_left ![-ν / b, 0] _ (by simp) 1, chernClass_one_eq_sum,
      show ∑ i, eM i * lM i = (∑ i, eM i * lamMes i) - ν / b * lamPlus from
        sum_fibrationShiftedEpsMinus_mul_lamMinus hn0 nFlux a hb.ne' lamMes lamPlus ε εPlus εMinus
          hεMinus]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]; ring
  rw [jkResidue_congr hP, jkResidue_congr hM, jkResidue_add, jkResidue_add, jkResidue_smul,
    jkResidue_smul, jkResidue_smul, jkResidue_smul, h1s eP, h1s eM, h2s eP, h2s eM]
  have halg (SP SM C2P C2M C1P C1M : ℝ) : (1 / 24 : ℝ) * ((SP * C2P + ν / a * SP * C1P) / ν -
      (SM * C2M + -ν / b * SM * C1M) / ν) = ((1 / 24 : ℝ) * SP * C2P - (1 / 24 : ℝ) * SM * C2M) / ν
      + (1 / (24 * a * b) : ℝ) * (b * C1P * SP + a * C1M * SM) := by
    have hν' : ν ≠ 0 := hν; field_simp [hν', ha.ne', hb.ne']; ring
  exact halg _ _ _ _ _ _

/-- Calabi–Yau simplification of the genus-one fiber-mesonic constant-map formula (`main.tex` lines
1942–1949). -/
theorem equivConstMapOne_spindleFibration_of_isCalabiYau (hn0 : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ i : Fin n, 0 ≤ nFlux i) (hCY : IsCalabiYauCharge QX) (hη0 : 0 < η0)
    (hlam : IsMesonicTwist QX lamMes) (hν : a * εMinus - b * εPlus ≠ 0)
    (hεPlus : ∀ i : Fin n, fibrationShiftedEpsPlus nFlux a ε εPlus i ≠ 0)
    (hεMinus : ∀ i : Fin n, fibrationShiftedEpsMinus nFlux b ε εMinus i ≠ 0) :
    equivConstMapOne (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX)
        (Fin.addCases ![lamPlus, lamMinus] lamMes) (Fin.addCases ![εPlus, εMinus] ε) =
      ((1 / 24 : ℝ) * (∑ i, fibrationShiftedEpsPlus nFlux a ε εPlus i *
            fibrationShiftedLamPlus nFlux a b lamMes lamMinus ε εPlus εMinus i) *
          (∑ i, ∑ j ∈ univ.filter (i < ·), iteratedPartialDeriv ![i, j]
            (fun l ↦ equivariantIntersectionGenFun QX ηX l
              (fibrationShiftedEpsPlus nFlux a ε εPlus)) 0) -
        (1 / 24 : ℝ) * (∑ i, fibrationShiftedEpsMinus nFlux b ε εMinus i *
            fibrationShiftedLamMinus nFlux a b lamMes lamPlus ε εPlus εMinus i) *
          (∑ i, ∑ j ∈ univ.filter (i < ·), iteratedPartialDeriv ![i, j]
            (fun l ↦ equivariantIntersectionGenFun QX ηX l
              (fibrationShiftedEpsMinus nFlux b ε εMinus)) 0)) /
        (a * εMinus - b * εPlus) +
      (1 / 24 : ℝ) * ((∑ i, fibrationShiftedEpsPlus nFlux a ε εPlus i *
            fibrationShiftedLamPlus nFlux a b lamMes lamMinus ε εPlus εMinus i) / a *
          mesonicEquivVolume QX ηX (fibrationShiftedEpsPlus nFlux a ε εPlus) *
          (∑ i, fibrationShiftedEpsPlus nFlux a ε εPlus i) +
        (∑ i, fibrationShiftedEpsMinus nFlux b ε εMinus i *
            fibrationShiftedLamMinus nFlux a b lamMes lamPlus ε εPlus εMinus i) / b *
          mesonicEquivVolume QX ηX (fibrationShiftedEpsMinus nFlux b ε εMinus) *
          (∑ i, fibrationShiftedEpsMinus nFlux b ε εMinus i)) := by
  rw [equivConstMapOne_spindleFibration_of_isMesonicTwist ηX lamPlus lamMinus ε εPlus εMinus hn0
    ha hb hn hη0 hlam hν hεPlus hεMinus, sum_partialDeriv_genFun_zero_of_isCalabiYauCharge hCY ηX,
    sum_partialDeriv_genFun_zero_of_isCalabiYauCharge hCY ηX]; field_simp [ha.ne', hb.ne']

end FiberMesonicConstMaps

/-! ### 3. Wrapped-Brane Extremization Relations (Section 6.2) -/

private lemma partialDeriv_N0_spindleBase {r n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {nFlux : Fin n → ℝ} (hn : ∀ i : Fin n, 0 ≤ nFlux i) {QX : Matrix (Fin r) (Fin n) ℝ}
    {η0 : ℝ} (hη0 : 0 < η0) (ηX : Fin r → ℝ) (lamPlus lamMinus : ℝ) {lamMes : Fin n → ℝ}
    (hlam : IsMesonicTwist QX lamMes) (ε : Fin n → ℝ) (εPlus εMinus : ℝ)
    (hν : a * εMinus - b * εPlus ≠ 0) :
    let QY := spindleFibrationCharge a b nFlux QX; let ηY : Fin (r + 1) → ℝ := Fin.cons η0 ηX
    let lamY : Fin (2 + n) → ℝ := Fin.addCases ![lamPlus, lamMinus] lamMes
    let εY : Fin (2 + n) → ℝ := Fin.addCases ![εPlus, εMinus] ε
    let eP := fibrationShiftedEpsPlus nFlux a ε εPlus
    let eM := fibrationShiftedEpsMinus nFlux b ε εMinus; let ν := a * εMinus - b * εPlus
    let Sp := ν / a * lamMinus + ∑ j, eP j * lamMes j
    let Sm := -(ν / b) * lamPlus + ∑ j, eM j * lamMes j
    partialDeriv (Fin.castAdd n 0) (fun l ↦ equivConstMapZero QY ηY l εY) lamY =
        (1 / (2 * b)) * Sm ^ 2 * mesonicEquivVolume QX ηX eM ∧
      partialDeriv (Fin.castAdd n 1) (fun l ↦ equivConstMapZero QY ηY l εY) lamY =
        (1 / (2 * a)) * Sp ^ 2 * mesonicEquivVolume QX ηX eP ∧
      ∀ i : Fin n, partialDeriv (Fin.natAdd 2 i) (fun l ↦ equivConstMapZero QY ηY l εY) lamY =
        (1 / (2 * ν)) * (Sp ^ 2 * jkResidue QX ηX (fun φ ↦ equivChernRoot QX eP φ i) eP -
          Sm ^ 2 * jkResidue QX ηX (fun φ ↦ equivChernRoot QX eM φ i) eM) := by
  let QY := spindleFibrationCharge a b nFlux QX; let ηY : Fin (r + 1) → ℝ := Fin.cons η0 ηX
  let lamY : Fin (2 + n) → ℝ := Fin.addCases ![lamPlus, lamMinus] lamMes
  let εY : Fin (2 + n) → ℝ := Fin.addCases ![εPlus, εMinus] ε
  let eP := fibrationShiftedEpsPlus nFlux a ε εPlus
  let eM := fibrationShiftedEpsMinus nFlux b ε εMinus; let ν := a * εMinus - b * εPlus
  let Sp := ν / a * lamMinus + ∑ j, eP j * lamMes j
  let Sm := -(ν / b) * lamPlus + ∑ j, eM j * lamMes j
  have hder (k : Fin (2 + n)) : partialDeriv k (fun l ↦ equivConstMapZero QY ηY l εY) lamY =
      (1 / 2 : ℝ) * jkResidue QY ηY (fun φ ↦ (∑ j, equivChernRoot QY εY φ j * lamY j) ^ 2 *
        equivChernRoot QY εY φ k) εY := by
    have hfun : (fun l ↦ equivConstMapZero QY ηY l εY) = fun l ↦ (1 / 6 : ℝ) * jkResidue QY ηY
        (fun φ ↦ (1 : ℝ) * (∑ j, equivChernRoot QY εY φ j * l j) ^ 3) εY :=
      funext fun l ↦ by rw [equivConstMapZero_eq_jkResidue]; simp_rw [one_mul]
    let F' (φ : Fin (r + 1) → ℝ) : (Fin (2 + n) → ℝ) →L[ℝ] ℝ :=
      ((3 : ℝ) * (∑ j, equivChernRoot QY εY φ j * lamY j) ^ 2) •
        ∑ j, equivChernRoot QY εY φ j • ContinuousLinearMap.proj (R := ℝ) j
    have hF (φ : Fin (r + 1) → ℝ) : HasFDerivAt
        (fun l ↦ (∑ j, equivChernRoot QY εY φ j * l j) ^ 3) (F' φ) lamY := by
      have hlin : HasFDerivAt (fun l : Fin (2 + n) → ℝ ↦ ∑ j, equivChernRoot QY εY φ j * l j)
          (∑ j, equivChernRoot QY εY φ j • ContinuousLinearMap.proj (R := ℝ) j) lamY :=
        HasFDerivAt.fun_sum fun j _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 + n) ↦ ℝ)
            j).hasFDerivAt).const_mul _
      convert (hasDerivAt_pow 3 (∑ j, equivChernRoot QY εY φ j * lamY j)).comp_hasFDerivAt lamY
        hlin using 1; ext v; simp
    have hres := hasFDerivAt_jkResidue_comp QY ηY (fun _ ↦ 1) _ F' εY lamY hF
    rw [hfun, partialDeriv_const_mul k _ hres.differentiableAt,
      partialDeriv_jkResidue_comp QY ηY (fun _ ↦ 1) _ F' εY k lamY hF]
    simp only [F', one_mul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte, mul_assoc]
    rw [jkResidue_smul]; ring
  have hSP (φX : Fin r → ℝ) := (spindle_dot_mes ha.ne' hb.ne' nFlux lamPlus lamMinus hlam ε εPlus
    εMinus φX).1
  have hSM (φX : Fin r → ℝ) := (spindle_dot_mes ha.ne' hb.ne' nFlux lamPlus lamMinus hlam ε εPlus
    εMinus φX).2
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [hder, jkResidue_spindleFibrationCharge QX ha hb hn hη0 ηX]
    have hP (φX : Fin r → ℝ) : (∑ j, equivChernRoot QY εY (Fin.cons (-εPlus / a) φX) j * lamY j)
        ^ 2 * equivChernRoot QY εY (Fin.cons (-εPlus / a) φX) (Fin.castAdd n 0) = 0 := by
      rw [(equivChernRoot_spindleFibrationCharge ha.ne' hb.ne' nFlux QX εPlus εMinus ε φX).1]; simp
    have hM (φX : Fin r → ℝ) : (∑ j, equivChernRoot QY εY (Fin.cons (-εMinus / b) φX) j * lamY j)
        ^ 2 * equivChernRoot QY εY (Fin.cons (-εMinus / b) φX) (Fin.castAdd n 0) =
        Sm ^ 2 * (-ν / b) := by
      rw [hSM φX, (equivChernRoot_spindleFibrationCharge ha.ne' hb.ne' nFlux QX εPlus εMinus ε
        φX).2]; simp [Sm, ν, eM]
    rw [jkResidue_congr hP, jkResidue_congr hM, jkResidue_const, jkResidue_const]
    have halg (v : ℝ) : (1 / 2 : ℝ) * (0 * v / ν - Sm ^ 2 * (-ν / b) *
        mesonicEquivVolume QX ηX eM / ν) = 1 / (2 * b) * Sm ^ 2 * mesonicEquivVolume QX ηX eM := by
      have hν' : ν ≠ 0 := hν; field_simp [hν', hb.ne']; ring
    exact halg _
  · rw [hder, jkResidue_spindleFibrationCharge QX ha hb hn hη0 ηX]
    have hP (φX : Fin r → ℝ) : (∑ j, equivChernRoot QY εY (Fin.cons (-εPlus / a) φX) j * lamY j)
        ^ 2 * equivChernRoot QY εY (Fin.cons (-εPlus / a) φX) (Fin.castAdd n 1) =
        Sp ^ 2 * (ν / a) := by
      rw [hSP φX, (equivChernRoot_spindleFibrationCharge ha.ne' hb.ne' nFlux QX εPlus εMinus ε
        φX).1]
      simp [Sp, ν, eP, Fin.addCases_left]
    have hM (φX : Fin r → ℝ) : (∑ j, equivChernRoot QY εY (Fin.cons (-εMinus / b) φX) j * lamY j)
        ^ 2 * equivChernRoot QY εY (Fin.cons (-εMinus / b) φX) (Fin.castAdd n 1) = 0 := by
      rw [(equivChernRoot_spindleFibrationCharge ha.ne' hb.ne' nFlux QX εPlus εMinus ε φX).2]
      simp [Fin.addCases_left]
    rw [jkResidue_congr hP, jkResidue_congr hM, jkResidue_const, jkResidue_const]
    have halg (v : ℝ) : (1 / 2 : ℝ) * (Sp ^ 2 * (ν / a) * mesonicEquivVolume QX ηX eP / ν -
        0 * v / ν) = 1 / (2 * a) * Sp ^ 2 * mesonicEquivVolume QX ηX eP := by
      have hν' : ν ≠ 0 := hν; field_simp [hν', ha.ne']; ring
    exact halg _
  · rw [hder, jkResidue_spindleFibrationCharge QX ha hb hn hη0 ηX]
    have hP (φX : Fin r → ℝ) : (∑ j, equivChernRoot QY εY (Fin.cons (-εPlus / a) φX) j * lamY j)
        ^ 2 * equivChernRoot QY εY (Fin.cons (-εPlus / a) φX) (Fin.natAdd 2 i) =
        Sp ^ 2 * equivChernRoot QX eP φX i := by
      have hr := congrFun (equivChernRoot_spindleFibrationCharge ha.ne' hb.ne' nFlux QX
        εPlus εMinus ε φX).1 (Fin.natAdd 2 i)
      rw [Fin.addCases_right] at hr
      dsimp only [QY, εY, lamY, Sp, ν, eP]; rw [hSP φX, hr]
    have hM (φX : Fin r → ℝ) : (∑ j, equivChernRoot QY εY (Fin.cons (-εMinus / b) φX) j * lamY j)
        ^ 2 * equivChernRoot QY εY (Fin.cons (-εMinus / b) φX) (Fin.natAdd 2 i) =
        Sm ^ 2 * equivChernRoot QX eM φX i := by
      have hr := congrFun (equivChernRoot_spindleFibrationCharge ha.ne' hb.ne' nFlux QX
        εPlus εMinus ε φX).2 (Fin.natAdd 2 i)
      rw [Fin.addCases_right] at hr
      dsimp only [QY, εY, lamY, Sm, ν, eM]; rw [hSM φX, hr]
    rw [jkResidue_congr hP, jkResidue_congr hM, jkResidue_smul, jkResidue_smul]
    dsimp only [Sp, Sm, eP, eM, ν]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Wrapped-brane $\mathcal{I}$-extremization consistency relation: when the base
derivatives satisfy $\partial_{\lambda^+} N_{0,0}^Y = -c a N$ and
$\partial_{\lambda^-} N_{0,0}^Y = -c b N$ at a fiber-mesonic twist point, contracting the fiber
derivatives with any fan cokernel matrix `v` yields
$\sum_i v_\alpha^i \partial_{\lambda^i} N_{0,0}^Y = c \, p_\alpha N$. -/
theorem sum_fan_mul_partialDeriv_fiber_equivConstMapZero {r n d : ℕ} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {nFlux : Fin n → ℝ} (hn : ∀ i : Fin n, 0 ≤ nFlux i)
    {QX : Matrix (Fin r) (Fin n) ℝ} {v : Matrix (Fin n) (Fin d) ℝ} (hv : IsFanCokernel QX v)
    {η0 : ℝ} (hη0 : 0 < η0) (ηX : Fin r → ℝ) (lamPlus lamMinus : ℝ) {lamMes : Fin n → ℝ}
    (hlam : IsMesonicTwist QX lamMes) (ε : Fin n → ℝ) (εPlus εMinus : ℝ)
    (hν : a * εMinus - b * εPlus ≠ 0) {c N : ℝ}
    (hbaseP : partialDeriv (Fin.castAdd n 0) (fun l ↦ equivConstMapZero
      (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX) l (Fin.addCases ![εPlus, εMinus] ε))
      (Fin.addCases ![lamPlus, lamMinus] lamMes) = -c * a * N)
    (hbaseM : partialDeriv (Fin.castAdd n 1) (fun l ↦ equivConstMapZero
      (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX) l (Fin.addCases ![εPlus, εMinus] ε))
      (Fin.addCases ![lamPlus, lamMinus] lamMes) = -c * b * N) (α : Fin d) :
    ∑ i : Fin n, v i α * partialDeriv (Fin.natAdd 2 i) (fun l ↦ equivConstMapZero
        (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX) l (Fin.addCases ![εPlus, εMinus] ε))
        (Fin.addCases ![lamPlus, lamMinus] lamMes) =
      c * reducedFibrationCharge v nFlux α * N := by
  obtain ⟨h0, h1, hfib⟩ := partialDeriv_N0_spindleBase ha hb hn hη0 ηX lamPlus lamMinus hlam ε
    εPlus εMinus hν
  let eP := fibrationShiftedEpsPlus nFlux a ε εPlus
  let eM := fibrationShiftedEpsMinus nFlux b ε εMinus; let ν := a * εMinus - b * εPlus
  let Sp := ν / a * lamMinus + ∑ j, eP j * lamMes j
  let Sm := -(ν / b) * lamPlus + ∑ j, eM j * lamMes j
  have hSP : Sp ^ 2 * mesonicEquivVolume QX ηX eP = -2 * a * b * c * N := by
    have hm : 1 / (2 * a) * (Sp ^ 2 * mesonicEquivVolume QX ηX eP) = -c * b * N := by
      rw [← mul_assoc]; exact h1.symm.trans hbaseM
    have := congrArg (2 * a * ·) hm
    rw [← mul_assoc, mul_one_div_cancel (mul_ne_zero two_ne_zero ha.ne'), one_mul] at this; linarith
  have hSM : Sm ^ 2 * mesonicEquivVolume QX ηX eM = -2 * a * b * c * N := by
    have hm : 1 / (2 * b) * (Sm ^ 2 * mesonicEquivVolume QX ηX eM) = -c * a * N := by
      rw [← mul_assoc]; exact h0.symm.trans hbaseP
    have := congrArg (2 * b * ·) hm
    rw [← mul_assoc, mul_one_div_cancel (mul_ne_zero two_ne_zero hb.ne'), one_mul] at this; linarith
  have hrs (e : Fin n → ℝ) : ∑ i, v i α * jkResidue QX ηX (fun φ ↦ equivChernRoot QX e φ i) e =
      effectiveEquivParam v e α * mesonicEquivVolume QX ηX e := by
    simp_rw [← jkResidue_smul]; rw [← jkResidue_sum, mesonicEquivVolume_def, equivariantVolume_def,
      ← jkResidue_smul]; refine jkResidue_congr fun φ ↦ ?_
    simp only [equivChernRoot_def, mul_add, sum_add_distrib, effectiveEquivParam_apply,
      Finset.mul_sum, Pi.zero_apply, mul_zero, sum_const_zero, Real.exp_zero, mul_one]
    rw [add_eq_left, Finset.sum_comm]; refine sum_eq_zero fun row _ ↦ ?_
    rw [show (∑ i, v i α * (φ row * QX row i)) = φ row * ∑ i, QX row i * v i α from by
      rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hv row α, mul_zero]
  have hL (S : ℝ) (e : Fin n → ℝ) : ∑ i, v i α * (1 / (2 * ν) * (S ^ 2 *
      jkResidue QX ηX (fun φ ↦ equivChernRoot QX e φ i) e)) =
      1 / (2 * ν) * (S ^ 2 * (effectiveEquivParam v e α * mesonicEquivVolume QX ηX e)) := by
    rw [← hrs e, Finset.mul_sum, Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hfib]
  rw [show (∑ i, v i α * (1 / (2 * ν) * (Sp ^ 2 * jkResidue QX ηX (fun φ ↦ equivChernRoot QX eP φ i)
      eP - Sm ^ 2 * jkResidue QX ηX (fun φ ↦ equivChernRoot QX eM φ i) eM))) =
    (∑ i, v i α * (1 / (2 * ν) * (Sp ^ 2 * jkResidue QX ηX (fun φ ↦ equivChernRoot QX eP φ i) eP)))
    - (∑ i, v i α * (1 / (2 * ν) * (Sm ^ 2 * jkResidue QX ηX (fun φ ↦ equivChernRoot QX eM φ i)
      eM))) from by rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring, hL Sp eP,
    hL Sm eM]
  have hdiff := (effectiveEquivParam_fibrationShifted v nFlux ha.ne' hb.ne' ε εPlus εMinus).2.2 α
  calc _ = (effectiveEquivParam v eP α * (Sp ^ 2 * mesonicEquivVolume QX ηX eP) -
            effectiveEquivParam v eM α * (Sm ^ 2 * mesonicEquivVolume QX ηX eM)) / (2 * ν) := by
          ring
    _ = -((effectiveEquivParam v eM α - effectiveEquivParam v eP α) * (-2 * a * b * c * N)) /
          (2 * ν) := by rw [hSP, hSM]; ring
    _ = c * reducedFibrationCharge v nFlux α * N := by
          have hν' : ν ≠ 0 := hν
          rw [show effectiveEquivParam v eM α - effectiveEquivParam v eP α =
            reducedFibrationCharge v nFlux α / (a * b) * ν from hdiff]
          field_simp [ha.ne', hb.ne', hν']

/-- Under the Calabi–Yau conditions on `QX` and `nFlux`, the total sum of base and fiber
derivatives of $N_{0,0}^Y$ vanishes at a wrapped-brane extremization point. -/
theorem sum_partialDeriv_equivConstMapZero_eq_zero_of_wrappedBrane {r n : ℕ} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {nFlux : Fin n → ℝ} (hn : ∀ i : Fin n, 0 ≤ nFlux i)
    {QX : Matrix (Fin r) (Fin n) ℝ} (hCYX : IsCalabiYauCharge QX)
    (hCYn : ∑ i : Fin n, nFlux i = a + b) {η0 : ℝ} (hη0 : 0 < η0) (ηX : Fin r → ℝ)
    (lamPlus lamMinus : ℝ) {lamMes : Fin n → ℝ} (hlam : IsMesonicTwist QX lamMes)
    (ε : Fin n → ℝ) (εPlus εMinus : ℝ) (hν : a * εMinus - b * εPlus ≠ 0) {c N : ℝ}
    (hbaseP : partialDeriv (Fin.castAdd n 0) (fun l ↦ equivConstMapZero
      (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX) l (Fin.addCases ![εPlus, εMinus] ε))
      (Fin.addCases ![lamPlus, lamMinus] lamMes) = -c * a * N)
    (hbaseM : partialDeriv (Fin.castAdd n 1) (fun l ↦ equivConstMapZero
      (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX) l (Fin.addCases ![εPlus, εMinus] ε))
      (Fin.addCases ![lamPlus, lamMinus] lamMes) = -c * b * N) :
    ∑ A : Fin (2 + n), partialDeriv A (fun l ↦ equivConstMapZero
        (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX) l (Fin.addCases ![εPlus, εMinus] ε))
        (Fin.addCases ![lamPlus, lamMinus] lamMes) = 0 := by
  let v : Matrix (Fin n) (Fin 1) ℝ := fun _ _ ↦ 1
  have hfib := sum_fan_mul_partialDeriv_fiber_equivConstMapZero ha hb hn (v := v)
    (fun row _ ↦ by simpa [v] using hCYX row) hη0 ηX lamPlus lamMinus hlam ε εPlus εMinus hν
    hbaseP hbaseM 0
  have hred : reducedFibrationCharge v nFlux 0 = a + b := by
    rw [reducedFibrationCharge_apply]; simpa [v] using hCYn
  simp only [v, one_mul, hred] at hfib
  rw [Fin.sum_univ_add, Fin.sum_univ_two, hbaseP, hbaseM, hfib]; ring

/-- Non-vacuity witness for the wrapped-brane extremization hypotheses on a Calabi–Yau fourfold
($\mathbb{C}^3$ fibered over $\mathbb{P}^1$ with fluxes $n = (1, 1, 0)$): $c = -1/2 \ne 0$,
$N = 1 \ne 0$, and every fiber and base derivative satisfies
`\label{eq:importantrelationfibered1}`–`\label{eq:importantrelationfibered2}`. -/
theorem wrappedBrane_nonvacuity_witness :
    let QX := complexSpaceCharge 3; let nFlux : Fin 3 → ℝ := ![1, 1, 0]
    let QY := spindleFibrationCharge 1 1 nFlux QX; let ηY : Fin 1 → ℝ := Fin.cons 1 (0 : Fin 0 → ℝ)
    let εY : Fin (2 + 3) → ℝ := Fin.addCases ![1, 3] ![1, 1, 1]
    let lamY : Fin (2 + 3) → ℝ := Fin.addCases ![(-2 : ℝ), 1] 0
    IsCalabiYauCharge QY ∧
      partialDeriv (Fin.castAdd 3 0) (fun l ↦ equivConstMapZero QY ηY l εY) lamY =
        -(-1 / 2 : ℝ) * 1 * 1 ∧
      partialDeriv (Fin.castAdd 3 1) (fun l ↦ equivConstMapZero QY ηY l εY) lamY =
        -(-1 / 2 : ℝ) * 1 * 1 ∧
      (∀ i : Fin 3, partialDeriv (Fin.natAdd 2 i) (fun l ↦ equivConstMapZero QY ηY l εY) lamY =
        (-1 / 2 : ℝ) * nFlux i * 1) ∧
      equivConstMapZero QY ηY lamY εY ≠ 0 := by
  let QX := complexSpaceCharge 3; let nFlux : Fin 3 → ℝ := ![1, 1, 0]
  let QY := spindleFibrationCharge 1 1 nFlux QX; let ηY : Fin 1 → ℝ := Fin.cons 1 (0 : Fin 0 → ℝ)
  have hn : ∀ i : Fin 3, 0 ≤ nFlux i := fun i ↦ by fin_cases i <;> norm_num [nFlux]
  have hCY : IsCalabiYauCharge QY :=
    (isCalabiYauCharge_spindleFibrationCharge 1 1 nFlux (fun c ↦ Fin.elim0 c)).mpr
      (by simp [nFlux, Fin.sum_univ_three])
  obtain ⟨h0, h1, hfib⟩ := partialDeriv_N0_spindleBase zero_lt_one zero_lt_one hn zero_lt_one
    (0 : Fin 0 → ℝ) (-2) 1 (QX := QX) (fun c ↦ Fin.elim0 c) ![1, 1, 1] 1 3 (by norm_num)
  have hVP : mesonicEquivVolume QX 0 (fibrationShiftedEpsPlus nFlux 1 ![1, 1, 1] 1) = 1 / 4 := by
    rw [mesonicEquivVolume_def, equivariantVolume_def, jkResidue_rank_zero]
    simp [Fin.prod_univ_three, fibrationShiftedEpsPlus_apply, nFlux]; norm_num
  have hVM : mesonicEquivVolume QX 0 (fibrationShiftedEpsMinus nFlux 1 ![1, 1, 1] 3) = 1 / 16 := by
    rw [mesonicEquivVolume_def, equivariantVolume_def, jkResidue_rank_zero]
    simp [Fin.prod_univ_three, fibrationShiftedEpsMinus_apply, nFlux]; norm_num
  refine ⟨hCY, ?_, ?_, fun i ↦ ?_, ?_⟩
  · rw [h0, hVM]; norm_num
  · rw [h1, hVP]; norm_num
  · rw [hfib i, jkResidue_rank_zero, jkResidue_rank_zero]
    simp only [equivChernRoot_zero_phi]; fin_cases i <;>
    · simp [Fin.prod_univ_three, fibrationShiftedEpsPlus_apply, fibrationShiftedEpsMinus_apply,
        nFlux]
      norm_num
  · rw [equivConstMapZero_spindleFibration_of_isMesonicTwist (0 : Fin 0 → ℝ) (-2) 1 ![1, 1, 1] 1 3
      (by norm_num) zero_lt_one zero_lt_one hn zero_lt_one (fun c ↦ Fin.elim0 c)
      (fun i ↦ by fin_cases i <;> norm_num [fibrationShiftedEpsPlus_apply, nFlux])
      (fun i ↦ by fin_cases i <;> norm_num [fibrationShiftedEpsMinus_apply, nFlux]), hVP, hVM]
    simp [Fin.sum_univ_three, fibrationShiftedEpsPlus_apply, fibrationShiftedEpsMinus_apply,
      fibrationShiftedLamPlus_apply, fibrationShiftedLamMinus_apply, nFlux]; norm_num

end Papers.arxiv_2502_20444
