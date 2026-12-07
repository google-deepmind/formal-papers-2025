/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13742.TridiscModelBase
public import Papers.arxiv_2508_13742.TridiscModelInner
public import Papers.arxiv_2508_13742.TridiscModelPath

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Section 11 Unitary Realization and Printed-Matrix Disproof for Knese's `φ₃`

Formalizes the Section 11 unitary colligation construction and printed-matrix disproof from
`model.tex` of Agler--Evans--Lykova--Young, *Boundary behavior of
functions in the Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`), and re-exports
`TridiscModelBase`, `TridiscModelInner`, and `TridiscModelPath`.

## Source correspondence

Corresponds to `model.tex` (`arXiv:2508.13742v2`):
* `\label{varphiinknese}`, `\label{formphi-3}`:
  `phi3Beta`, `phi3Gamma`, `phi3_eq_inner_beta`, `one_eq_inner_gamma`, `phi3DPrinted`,
  `phi3DPrinted_state_eq`, `not_isometry_phi3ColligationPrinted`,
  `not_contractive_phi3ColligationPrinted`, `phi3DUnitary`, `phi3DUnitary_state_eq`,
  `phi3UnitaryRealization`, `phi3_transfer_eq`.

## Source notes

In `model.tex:303-319` (`\label{D}`, equation `(11.14)`), the printed `9 × 9` matrix `D` satisfies
the state equation `v(λ) - γ = D λ_P v(λ)` (`phi3DPrinted_state_eq`), because
`span {λ_P v(λ) : λ ∈ 𝔻³} ⊂ ℂ⁹` has dimension `6 < 9` (leaving a `3`-dimensional kernel freedom
per row of `D`, while `span {(1, λ_P v(λ)) : λ ∈ 𝔻³} ⊂ ℂ ⊕ ℂ⁹` has dimension `7 < 10`, still
leaving a `3`-dimensional orthogonal complement). However, the resulting block colligation
`L = colligationCLM 0 β γ D` on `ℂ ⊕ ℂ⁹` is neither unitary nor even a contraction
(`not_isometry_phi3ColligationPrinted`, `not_contractive_phi3ColligationPrinted`). We pair this
disproof with the explicit `S₃`-symmetric unitary matrix `phi3DUnitary` using the exact same
`(a, β, γ) = (0, phi3Beta, phi3Gamma)` (`phi3UnitaryRealization`).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate InnerProduct InnerProductSpace Matrix

namespace Papers.arxiv_2508_13742

/-! ### Section 4: Section 11 Colligation, Printed-Matrix Disproof, and Unitary Realization -/

/-- Output functional vector `β = (1 / √3) [e₁; e₁; e₁]` (`\label{beta}`, `model.tex:165-180`). -/
def phi3Beta : TridiscModelSpace :=
  ((Real.sqrt 3)⁻¹ : ℂ) •
    WithLp.toLp 2 ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1]

/-- Input state vector `γ = (1 / √3) [e₂; e₂; e₂]` (`\label{gamma}`, `model.tex:254-269`). -/
def phi3Gamma : TridiscModelSpace :=
  ((Real.sqrt 3)⁻¹ : ℂ) •
    WithLp.toLp 2 ![EuclideanSpace.single 1 1, EuclideanSpace.single 1 1, EuclideanSpace.single 1 1]

private lemma inner_single_fin3 (k : Fin 3) (w : EuclideanSpace ℂ (Fin 3)) :
    ⟪EuclideanSpace.single k (1 : ℂ), w⟫_ℂ = w k := by
  rw [PiLp.inner_apply, Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
    (fun h ↦ absurd (Finset.mem_univ k) h)]; simp

/-- Equation `(11.8)` (`\label{varphiinknese}`, `model.tex:123`): for all `z ∈ polydisc 3`,
`phi3 z = ⟪phi3Beta, aglerTupleOp phi3AglerDecomp.decomp.P z (phi3ModelVec z)⟫_ℂ`
(recalling `⟪β, x⟫_ℂ` = source `⟨x, β⟩`). -/
theorem phi3_eq_inner_beta {z : Fin 3 → ℂ} (hz : z ∈ polydisc 3) :
    phi3 z = ⟪phi3Beta, aglerTupleOp phi3AglerDecomp.decomp.P z (phi3ModelVec z)⟫_ℂ := by
  have hq : MvPolynomial.eval z phi3DenPoly ≠ 0 := phi3Den_ne_zero hz
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [phi3AglerDecomp_decomp, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [phi3Beta, aglerTupleOp_apply, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
    OrthogonalDecomp.piLp_P_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, smul_zero, add_zero,
    zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_smul_left,
    inner_smul_right, inner_single_fin3, phi3ModelVec_apply, phi3ModelNum_zero, phi3ModelNum_one,
    phi3ModelNum_two, kneseW_apply_zero, kneseS1_eq, map_inv₀, Complex.conj_ofReal]
  rw [phi3_def, eval_phi3NumPoly]; field_simp [hq, hs3_ne]; ring

/-- Equation `(11.12)` (`\label{findinggammeeq}`, `model.tex:213`): for all `z ∈ polydisc 3`,
`1 = ⟪phi3Gamma, phi3ModelVec z⟫_ℂ` (recalling `⟪γ, v(z)⟫_ℂ` = source `⟨v(z), γ⟩`). -/
theorem one_eq_inner_gamma {z : Fin 3 → ℂ} (hz : z ∈ polydisc 3) :
    (1 : ℂ) = ⟪phi3Gamma, phi3ModelVec z⟫_ℂ := by
  have hq : MvPolynomial.eval z phi3DenPoly ≠ 0 := phi3Den_ne_zero hz
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [phi3Gamma, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inner_smul_left, inner_smul_right, inner_single_fin3, phi3ModelVec_apply,
    phi3ModelNum_zero, phi3ModelNum_one, phi3ModelNum_two, kneseW_apply_one, kneseS2_eq,
    map_inv₀, Complex.conj_ofReal]
  have hden := eval_phi3DenPoly z; field_simp [hq, hs3_ne]; rw [hden]; ring

private lemma sum_fin9 {R : Type*} [AddCommMonoid R] (f : Fin 9 → R) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ, add_assoc]

private def tridiscEquiv9 : TridiscModelSpace ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 9) where
  toFun x := WithLp.toLp 2 fun i : Fin 9 ↦ x ⟨i.1 / 3, by omega⟩ ⟨i.1 % 3, by omega⟩
  invFun y := WithLp.toLp 2 fun j : Fin 3 ↦
    WithLp.toLp 2 fun k : Fin 3 ↦ y ⟨3 * j.1 + k.1, by omega⟩
  left_inv x := by
    ext j k; change x ⟨(3 * j.1 + k.1) / 3, _⟩ ⟨(3 * j.1 + k.1) % 3, _⟩ = x j k
    rw [show (⟨(3 * j.1 + k.1) / 3, by omega⟩ : Fin 3) = j from Fin.ext (by dsimp; omega),
      show (⟨(3 * j.1 + k.1) % 3, by omega⟩ : Fin 3) = k from Fin.ext (by dsimp; omega)]
  right_inv y := by
    ext i; change y ⟨3 * (i.1 / 3) + i.1 % 3, _⟩ = y i
    rw [show (⟨3 * (i.1 / 3) + i.1 % 3, by omega⟩ : Fin 9) = i from Fin.ext (by dsimp; omega)]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp_rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ∑ i : Fin 9, ‖x ⟨i.1 / 3, by omega⟩ ⟨i.1 % 3, by omega⟩‖ ^ 2 = _
    rw [sum_fin9]
    have hidx (q : Fin 9) (j k : Fin 3) (hj : q.1 / 3 = j.1) (hk : q.1 % 3 = k.1) :
        x ⟨q.1 / 3, by omega⟩ ⟨q.1 % 3, by omega⟩ = x j k := by
      rw [show (⟨q.1 / 3, by omega⟩ : Fin 3) = j from Fin.ext hj,
        show (⟨q.1 % 3, by omega⟩ : Fin 3) = k from Fin.ext hk]
    rw [hidx 0 0 0 rfl rfl, hidx 1 0 1 rfl rfl, hidx 2 0 2 rfl rfl, hidx 3 1 0 rfl rfl,
      hidx 4 1 1 rfl rfl, hidx 5 1 2 rfl rfl, hidx 6 2 0 rfl rfl, hidx 7 2 1 rfl rfl,
      hidx 8 2 2 rfl rfl]; ring

private lemma tridiscEquiv9_apply (x : TridiscModelSpace) (i : Fin 9) :
    (tridiscEquiv9 x) i = x ⟨i.1 / 3, by omega⟩ ⟨i.1 % 3, by omega⟩ := rfl

private def mkTridiscCLM (M : Matrix (Fin 9) (Fin 9) ℂ) :
    TridiscModelSpace →L[ℂ] TridiscModelSpace :=
  tridiscEquiv9.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) ∘L
    tridiscEquiv9.toContinuousLinearEquiv.toContinuousLinearMap

private lemma mkTridiscCLM_apply_coord (M : Matrix (Fin 9) (Fin 9) ℂ)
    (x : TridiscModelSpace) (j k : Fin 3) :
    mkTridiscCLM M x j k =
      ∑ p : Fin 9, M ⟨3 * j.1 + k.1, by omega⟩ p * (tridiscEquiv9 x) p := by
  change (Matrix.mulVec M (tridiscEquiv9 x).ofLp) ⟨3 * j.1 + k.1, by omega⟩ = _
  rw [Matrix.mulVec, dotProduct]

private lemma sqrt6_eq_mul : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma state_eq_of_mat (M : Matrix (Fin 9) (Fin 9) ℂ)
    (hmat : ∀ (z : Fin 3 → ℂ) (j k : Fin 3),
      phi3ModelNum z j k - MvPolynomial.eval z phi3DenPoly * phi3Gamma j k =
        ∑ p : Fin 9, M ⟨3 * j.1 + k.1, by omega⟩ p *
          (z ⟨p.1 / 3, by omega⟩ * phi3ModelNum z ⟨p.1 / 3, by omega⟩ ⟨p.1 % 3, by omega⟩))
    {z : Fin 3 → ℂ} (hz : z ∈ polydisc 3) :
    phi3ModelVec z - phi3Gamma =
      mkTridiscCLM M (aglerTupleOp phi3AglerDecomp.decomp.P z (phi3ModelVec z)) := by
  have hq : MvPolynomial.eval z phi3DenPoly ≠ 0 := phi3Den_ne_zero hz
  rw [phi3AglerDecomp_decomp]; ext j k; rw [mkTridiscCLM_apply_coord]
  have hZ (p : Fin 9) :
      tridiscEquiv9 (aglerTupleOp
        (OrthogonalDecomp.piLp (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 3))).P z
        (phi3ModelVec z)) p =
      (MvPolynomial.eval z phi3DenPoly)⁻¹ *
        (z ⟨p.1 / 3, by omega⟩ * phi3ModelNum z ⟨p.1 / 3, by omega⟩ ⟨p.1 % 3, by omega⟩) := by
    rw [tridiscEquiv9_apply]
    simp only [aglerTupleOp_apply, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
      OrthogonalDecomp.piLp_P_apply]
    fin_cases p <;> simp [phi3ModelVec_apply] <;> ring
  have hsum :
      ∑ p : Fin 9, M ⟨3 * j.1 + k.1, by omega⟩ p *
        tridiscEquiv9 (aglerTupleOp
          (OrthogonalDecomp.piLp (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 3))).P z
          (phi3ModelVec z)) p =
      (MvPolynomial.eval z phi3DenPoly)⁻¹ *
        ∑ p : Fin 9, M ⟨3 * j.1 + k.1, by omega⟩ p *
          (z ⟨p.1 / 3, by omega⟩ * phi3ModelNum z ⟨p.1 / 3, by omega⟩ ⟨p.1 % 3, by omega⟩) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by rw [hZ p]; ring
  rw [hsum, ← hmat z j k]
  simp only [PiLp.sub_apply, phi3ModelVec_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hq]

private def phi3DPrintedMat : Matrix (Fin 9) (Fin 9) ℂ :=
  let s6 : ℂ := ((Real.sqrt 6)⁻¹ : ℂ)
  Matrix.of ![
    ![1 / 3, 0, 0, -1 / 6, -1 / 2, -s6, -1 / 6, -1 / 2, -s6],
    ![0, 1 / 3, s6 / 3, 1 / 6, -1 / 6, 2 * s6 / 3, -1 / 6, -1 / 6, s6 / 3],
    ![0, 0, 2 / 9, -s6 / 3, s6, 1 / 9, s6 / 3, -s6, -1 / 9],
    ![-1 / 6, -1 / 2, -s6, 1 / 3, 0, 0, -1 / 6, -1 / 2, s6],
    ![1 / 18, -1 / 6, s6 / 3, -1 / 9, 1 / 3, 0, 1 / 18, -1 / 6, -s6 / 3],
    ![-3 * s6 / 5, s6, 1 / 5, 0, 0, 0, 3 * s6 / 5, -s6, 1 / 5],
    ![-1 / 6, -1 / 2, s6, -1 / 6, -1 / 2, s6, 1 / 3, 0, 0],
    ![1 / 18, -1 / 6, -s6 / 3, 1 / 18, -1 / 6, -s6 / 3, -1 / 9, 1 / 3, 0],
    ![-s6 / 3, s6, -1 / 9, s6 / 3, -s6, 1 / 9, 0, 0, 2 / 9]]

private lemma sqrt6_inv_eq_mul :
    ((Real.sqrt 6)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 3)⁻¹ : ℂ) := by
  rw [sqrt6_eq_mul, Complex.ofReal_mul, mul_inv]

private lemma state_eq_of_sqrt_mat (M : Matrix (Fin 9) (Fin 9) ℂ)
    (hmat : ∀ (w : Fin 3 → ℂ) (i : Fin 9),
      (Real.sqrt 2 : ℂ) ≠ 0 → (Real.sqrt 3 : ℂ) ≠ 0 →
      (Real.sqrt 2 : ℂ) ^ 2 = 2 → (Real.sqrt 3 : ℂ) ^ 2 = 3 →
      ((Real.sqrt 6)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 3)⁻¹ : ℂ) →
      (![kneseS1 (w 1) (w 2), kneseS2 (w 1) (w 2) - (3 - w 0 - w 1 - w 2) * ((Real.sqrt 3)⁻¹ : ℂ),
        kneseS3 (w 1) (w 2),
        kneseS1 (w 0) (w 2), kneseS2 (w 0) (w 2) - (3 - w 0 - w 1 - w 2) * ((Real.sqrt 3)⁻¹ : ℂ),
        kneseS3 (w 0) (w 2),
        kneseS1 (w 0) (w 1), kneseS2 (w 0) (w 1) - (3 - w 0 - w 1 - w 2) * ((Real.sqrt 3)⁻¹ : ℂ),
        kneseS3 (w 0) (w 1)] : Fin 9 → ℂ) i =
        M i 0 * (w 0 * kneseS1 (w 1) (w 2)) + M i 1 * (w 0 * kneseS2 (w 1) (w 2)) +
        M i 2 * (w 0 * kneseS3 (w 1) (w 2)) + M i 3 * (w 1 * kneseS1 (w 0) (w 2)) +
        M i 4 * (w 1 * kneseS2 (w 0) (w 2)) + M i 5 * (w 1 * kneseS3 (w 0) (w 2)) +
        M i 6 * (w 2 * kneseS1 (w 0) (w 1)) + M i 7 * (w 2 * kneseS2 (w 0) (w 1)) +
        M i 8 * (w 2 * kneseS3 (w 0) (w 1)))
    {z : Fin 3 → ℂ} (hz : z ∈ polydisc 3) :
    phi3ModelVec z - phi3Gamma =
      mkTridiscCLM M (aglerTupleOp phi3AglerDecomp.decomp.P z (phi3ModelVec z)) :=
  state_eq_of_mat M (fun w j k ↦ by
    have h := hmat w ⟨3 * j.1 + k.1, by omega⟩ (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr (by positivity)) (by exact_mod_cast Real.sq_sqrt (by norm_num))
      (by exact_mod_cast Real.sq_sqrt (by norm_num)) sqrt6_inv_eq_mul
    rw [sum_fin9]; fin_cases j <;> fin_cases k <;> simpa [phi3Gamma] using h) hz

/-- The printed `9 × 9` operator `D` from equation `(11.14)` (`\label{D}`, `model.tex:304-314`). -/
def phi3DPrinted : TridiscModelSpace →L[ℂ] TridiscModelSpace := mkTridiscCLM phi3DPrintedMat

/-- The printed matrix `phi3DPrinted` satisfies the state equation `(11.9)`
(`v(z) - γ = D λ_P v(z)`) on `polydisc 3` (`model.tex:274-301`). -/
theorem phi3DPrinted_state_eq {z : Fin 3 → ℂ} (hz : z ∈ polydisc 3) :
    phi3ModelVec z - phi3Gamma =
      phi3DPrinted (aglerTupleOp phi3AglerDecomp.decomp.P z (phi3ModelVec z)) :=
  state_eq_of_sqrt_mat phi3DPrintedMat (fun _ i hs2_ne hs3_ne hs2_sq hs3_sq hs6 ↦ by
    fin_cases i <;>
      (simp only [phi3DPrintedMat, kneseS1_eq, kneseS2_eq, kneseS3_eq, hs6, Matrix.of_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
       field_simp [hs2_ne, hs3_ne]
       first | ring1 | (ring_nf; simp only [hs2_sq, hs3_sq]; ring))) hz

private def firstBasisVec9 : TridiscModelSpace := tridiscEquiv9.symm (EuclideanSpace.single 0 1)

private lemma norm_firstBasisVec9 : ‖firstBasisVec9‖ = 1 := by
  rw [firstBasisVec9, LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one]

private lemma norm_sq_colligationPrinted_apply (c : ℝ) :
    let p : WithLp 2 (ℂ × TridiscModelSpace) := WithLp.toLp 2 ((c : ℂ), firstBasisVec9)
    ‖colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted p‖ ^ 2 =
      c ^ 2 + 2 * c / (9 * Real.sqrt 3) + 1184 / 2025 := by
  intro p
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hfst : (colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted p).fst = ((Real.sqrt 3)⁻¹ : ℂ) := by
    rw [colligationCLM_apply_fst, zero_mul, zero_add, ← tridiscEquiv9.inner_map_map]
    change ⟪tridiscEquiv9 phi3Beta, tridiscEquiv9 firstBasisVec9⟫_ℂ = _
    rw [firstBasisVec9, tridiscEquiv9.apply_symm_apply, PiLp.inner_apply, sum_fin9,
      tridiscEquiv9_apply]; simp [phi3Beta]
  have hsnd (q : Fin 9) :
      (tridiscEquiv9 (colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted p).snd) q =
        (c : ℂ) * (tridiscEquiv9 phi3Gamma) q + phi3DPrintedMat q 0 := by
    rw [colligationCLM_apply_snd, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1; dsimp [phi3DPrinted, mkTridiscCLM]; rw [LinearIsometryEquiv.apply_symm_apply]
    change (Matrix.mulVec phi3DPrintedMat (tridiscEquiv9 firstBasisVec9).ofLp) q = _
    rw [firstBasisVec9, tridiscEquiv9.apply_symm_apply, Matrix.mulVec, dotProduct, sum_fin9]; simp
  have hγ (q : Fin 9) : (tridiscEquiv9 phi3Gamma) q =
      if q = 1 ∨ q = 4 ∨ q = 7 then ((Real.sqrt 3)⁻¹ : ℂ) else 0 := by
    rw [tridiscEquiv9_apply]; fin_cases q <;> simp [phi3Gamma]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted p).fst‖ ^ 2 +
    ‖(colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted p).snd‖ ^ 2 = _
  rw [hfst, ← tridiscEquiv9.norm_map, EuclideanSpace.norm_sq_eq, sum_fin9]; simp_rw [hsnd, hγ]
  simp only [phi3DPrintedMat, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte,
    mul_zero, zero_add, add_zero, norm_zero, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
    ← Complex.ofReal_neg, ← Complex.ofReal_inv, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp [hs3_ne, hs6_ne]; ring_nf; simp only [hs3_sq, hs6_sq]; ring

/-- **Printed-matrix disproof (non-unitarity of printed `D`, `model.tex:304-315`)**: the block
colligation `colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted` is **not** an isometry on
`WithLp 2 (ℂ × TridiscModelSpace)` (at `(0, e₁)`, its norm squared is `1184 / 2025 ≠ 1`). -/
theorem not_isometry_phi3ColligationPrinted :
    ¬ Isometry (colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted) := by
  intro hiso
  let p : WithLp 2 (ℂ × TridiscModelSpace) := WithLp.toLp 2 (0, firstBasisVec9)
  have hp_norm : ‖p‖ ^ 2 = 1 := by
    have h := WithLp.prod_norm_sq_eq_of_L2 p
    change ‖p‖ ^ 2 = ‖(0 : ℂ)‖ ^ 2 + ‖firstBasisVec9‖ ^ 2 at h
    rw [norm_zero, norm_firstBasisVec9] at h; linarith
  have hsq : ‖colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted p‖ ^ 2 = 1 := by
    rw [hiso.norm_map_of_map_zero (map_zero _) p, hp_norm]
  have hval := norm_sq_colligationPrinted_apply 0
  change ‖colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted p‖ ^ 2 = _ at hval
  norm_num at hval; linarith

/-- **Printed-matrix disproof (non-contractivity of printed `D`, `model.tex:304-315`)**: the block
colligation `colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted` is not even a contraction on
`WithLp 2 (ℂ × TridiscModelSpace)` (at `p = (2 √3, e₁)`, `‖p‖² = 13` whereas
`‖L p‖² = 13 + 59 / 2025 > 13`). -/
theorem not_contractive_phi3ColligationPrinted :
    ¬ ‖colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted‖ ≤ 1 := by
  intro hle
  let c : ℝ := 2 * Real.sqrt 3
  let p : WithLp 2 (ℂ × TridiscModelSpace) := WithLp.toLp 2 ((c : ℂ), firstBasisVec9)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hp_sq : ‖p‖ ^ 2 = 13 := by
    have h := WithLp.prod_norm_sq_eq_of_L2 p
    change ‖p‖ ^ 2 = ‖(c : ℂ)‖ ^ 2 + ‖firstBasisVec9‖ ^ 2 at h
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_firstBasisVec9] at h
    dsimp [c] at h; linear_combination h + 4 * hs3_sq
  have hsq_le : ‖colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted p‖ ^ 2 ≤ 13 := by
    have hLp := (le_opNorm _ p).trans (mul_le_of_le_one_left (norm_nonneg p) hle)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hLp 2; linarith [hp_sq]
  have hval := norm_sq_colligationPrinted_apply c
  change ‖colligationCLM 0 phi3Beta phi3Gamma phi3DPrinted p‖ ^ 2 = _ at hval
  have hgt : c ^ 2 + 2 * c / (9 * Real.sqrt 3) + 1184 / 2025 = 13 + 59 / 2025 := by
    dsimp [c]; field_simp [hs3_ne]; ring_nf; simp only [hs3_sq]; ring
  linarith

private def phi3DUnitaryMat : Matrix (Fin 9) (Fin 9) ℂ :=
  let s6 : ℂ := ((Real.sqrt 6)⁻¹ : ℂ)
  Matrix.of ![
    ![ 1 / 3,  0,      0,     -1 / 6, -1 / 2, -s6,    -1 / 6, -1 / 2, -s6   ],
    ![ 1 / 3,  1 / 3,  0,     -1 / 6, -1 / 6,  s6,    -1 / 6, -1 / 6,  s6   ],
    ![ 0,      0,      1 / 3, -s6,     s6,    -1 / 3,  s6,    -s6,     1 / 3],
    ![-1 / 6, -1 / 2, -s6,     1 / 3,  0,      0,     -1 / 6, -1 / 2,  s6   ],
    ![-1 / 6, -1 / 6,  s6,     1 / 3,  1 / 3,  0,     -1 / 6, -1 / 6, -s6   ],
    ![-s6,     s6,    -1 / 3,  0,      0,      1 / 3,  s6,    -s6,    -1 / 3],
    ![-1 / 6, -1 / 2,  s6,    -1 / 6, -1 / 2,  s6,     1 / 3,  0,      0    ],
    ![-1 / 6, -1 / 6, -s6,    -1 / 6, -1 / 6, -s6,     1 / 3,  1 / 3,  0    ],
    ![-s6,     s6,     1 / 3,  s6,    -s6,    -1 / 3,  0,      0,      1 / 3]]

/-- Repaired `S₃`-symmetric `9 × 9` state-feedback operator `D_unit` on `TridiscModelSpace` making
`colligationCLM 0 phi3Beta phi3Gamma phi3DUnitary` unitary on `WithLp 2 (ℂ × TridiscModelSpace)`. -/
def phi3DUnitary : TridiscModelSpace →L[ℂ] TridiscModelSpace := mkTridiscCLM phi3DUnitaryMat

/-- The `S₃`-symmetric operator `phi3DUnitary` satisfies the state equation `(11.9)`
(`v(z) - γ = D_unit λ_P v(z)`) on `polydisc 3`. -/
theorem phi3DUnitary_state_eq {z : Fin 3 → ℂ} (hz : z ∈ polydisc 3) :
    phi3ModelVec z - phi3Gamma =
      phi3DUnitary (aglerTupleOp phi3AglerDecomp.decomp.P z (phi3ModelVec z)) :=
  state_eq_of_sqrt_mat phi3DUnitaryMat (fun _ i hs2_ne hs3_ne hs2_sq hs3_sq hs6 ↦ by
    fin_cases i <;>
      (simp only [phi3DUnitaryMat, kneseS1_eq, kneseS2_eq, kneseS3_eq, hs6, Matrix.of_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
       field_simp [hs2_ne, hs3_ne]
       first | ring1 | (ring_nf; simp only [hs2_sq, hs3_sq]; ring))) hz

private def colligationEquiv10 :
    WithLp 2 (ℂ × TridiscModelSpace) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 10) where
  toFun p := WithLp.toLp 2 <| Fin.cons p.fst (tridiscEquiv9 p.snd).ofLp
  invFun y := WithLp.toLp 2 (y 0, tridiscEquiv9.symm (WithLp.toLp 2 (Fin.tail y.ofLp)))
  left_inv p := WithLp.ofLp_injective 2 <| Prod.ext rfl <| tridiscEquiv9.symm_apply_apply p.snd
  right_inv y := by
    ext i; refine Fin.cases rfl (fun j ↦ ?_) i
    change (tridiscEquiv9 (tridiscEquiv9.symm (WithLp.toLp 2 (Fin.tail y.ofLp)))).ofLp j = y j.succ
    rw [tridiscEquiv9.apply_symm_apply]; rfl
  map_add' _ _ := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  map_smul' _ _ := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have hp := WithLp.prod_norm_sq_eq_of_L2 p
    change ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 at hp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hp, ← tridiscEquiv9.norm_map p.snd,
      EuclideanSpace.norm_sq_eq]; rfl

private def phi3LIntA : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![0,  0,  0,  0,  0,  0,  0,  0,  0,  0], ![0,  2,  0,  0, -1, -3,  0, -1, -3,  0],
  ![0,  2,  2,  0, -1, -1,  0, -1, -1,  0], ![0,  0,  0,  2,  0,  0, -2,  0,  0,  2],
  ![0, -1, -3,  0,  2,  0,  0, -1, -3,  0], ![0, -1, -1,  0,  2,  2,  0, -1, -1,  0],
  ![0,  0,  0, -2,  0,  0,  2,  0,  0, -2], ![0, -1, -3,  0, -1, -3,  0,  2,  0,  0],
  ![0, -1, -1,  0, -1, -1,  0,  2,  2,  0], ![0,  0,  0,  2,  0,  0, -2,  0,  0,  2]]
private def phi3LIntB : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j ↦
  if i = 0 ∧ (j = 1 ∨ j = 4 ∨ j = 7) ∨ j = 0 ∧ (i = 2 ∨ i = 5 ∨ i = 8) then 2 else 0
private def phi3LIntC : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of ![
  ![0,  0,  0,  0,  0,  0,  0,  0,  0,  0], ![0,  0,  0,  0,  0,  0, -1,  0,  0, -1],
  ![0,  0,  0,  0,  0,  0,  1,  0,  0,  1], ![0,  0,  0,  0, -1,  1,  0,  1, -1,  0],
  ![0,  0,  0, -1,  0,  0,  0,  0,  0,  1], ![0,  0,  0,  1,  0,  0,  0,  0,  0, -1],
  ![0, -1,  1,  0,  0,  0,  0,  1, -1,  0], ![0,  0,  0,  1,  0,  0,  1,  0,  0,  0],
  ![0,  0,  0, -1,  0,  0, -1,  0,  0,  0], ![0, -1,  1,  0,  1, -1,  0,  0,  0,  0]]
private def phi3Colligation10Mat : Matrix (Fin 10) (Fin 10) ℂ :=
  ((6 : ℂ)⁻¹) • (phi3LIntA.map Int.cast +
    (Real.sqrt 3 : ℂ) • phi3LIntB.map Int.cast + (Real.sqrt 6 : ℂ) • phi3LIntC.map Int.cast)

private lemma phi3Colligation10Mat_blocks :
    (∀ q : Fin 9, phi3Colligation10Mat 0 q.succ = (tridiscEquiv9 phi3Beta) q) ∧
    (∀ r : Fin 9, phi3Colligation10Mat r.succ 0 = (tridiscEquiv9 phi3Gamma) r) ∧
    (∀ r q : Fin 9, phi3Colligation10Mat r.succ q.succ = phi3DUnitaryMat r q) := by
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs6_ne : (Real.sqrt 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs6_sq : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs3_inv : (6 : ℂ)⁻¹ * ((Real.sqrt 3 : ℂ) * 2) = ((Real.sqrt 3)⁻¹ : ℂ) := by
    field_simp [hs3_ne]; linear_combination 2 * hs3_sq
  have hs6_inv : (6 : ℂ)⁻¹ * (Real.sqrt 6 : ℂ) = ((Real.sqrt 6)⁻¹ : ℂ) := by
    field_simp [hs6_ne]; linear_combination hs6_sq
  refine ⟨fun q ↦ ?_, fun r ↦ ?_, fun r q ↦ ?_⟩
  · rw [tridiscEquiv9_apply]; fin_cases q <;>
      simp [phi3Colligation10Mat, phi3LIntA, phi3LIntB, phi3LIntC, phi3Beta, hs3_inv]
  · rw [tridiscEquiv9_apply]; fin_cases r <;>
      simp [phi3Colligation10Mat, phi3LIntA, phi3LIntB, phi3LIntC, phi3Gamma, hs3_inv]
  · fin_cases r <;> fin_cases q <;>
      simp [phi3Colligation10Mat, phi3LIntA, phi3LIntB, phi3LIntC, phi3DUnitaryMat, hs6_inv] <;>
      norm_num

private lemma phi3ColligationUnitary_eq_mat (p : WithLp 2 (ℂ × TridiscModelSpace)) :
    colligationEquiv10 (colligationCLM 0 phi3Beta phi3Gamma phi3DUnitary p) =
      Matrix.toEuclideanLin phi3Colligation10Mat (colligationEquiv10 p) := by
  ext i
  change (colligationEquiv10 (colligationCLM 0 phi3Beta phi3Gamma phi3DUnitary p)).ofLp i =
    (Matrix.mulVec phi3Colligation10Mat (colligationEquiv10 p).ofLp) i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hcons0 : (colligationEquiv10 p).ofLp 0 = p.fst := rfl
  have hconss (q : Fin 9) : (colligationEquiv10 p).ofLp q.succ = (tridiscEquiv9 p.snd) q := rfl
  simp_rw [hcons0, hconss]
  refine Fin.cases ?_ (fun r ↦ ?_) i
  · change (colligationCLM 0 phi3Beta phi3Gamma phi3DUnitary p).fst = _
    have h00 : phi3Colligation10Mat 0 0 = 0 := by
      simp [phi3Colligation10Mat, phi3LIntA, phi3LIntB, phi3LIntC]
    rw [h00, zero_mul, zero_add, colligationCLM_apply_fst, zero_mul, zero_add,
      ← tridiscEquiv9.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [phi3Colligation10Mat_blocks.1, RCLike.inner_apply, mul_comm, tridiscEquiv9_apply]
    congr 1; fin_cases q <;> simp [phi3Beta]
  · change (tridiscEquiv9 (colligationCLM 0 phi3Beta phi3Gamma phi3DUnitary p).snd) r = _
    rw [colligationCLM_apply_snd, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, phi3Colligation10Mat_blocks.2.1, mul_comm p.fst]
    congr 1; dsimp [phi3DUnitary, mkTridiscCLM]; rw [LinearIsometryEquiv.apply_symm_apply]
    change (Matrix.mulVec phi3DUnitaryMat (tridiscEquiv9 p.snd).ofLp) r = _
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [phi3Colligation10Mat_blocks.2.2]

private lemma phi3Colligation10Mat_conjTranspose_mul_self :
    phi3Colligation10Matᴴ * phi3Colligation10Mat = 1 := by
  have hAA : phi3LIntAᵀ * phi3LIntA + 3 • (phi3LIntBᵀ * phi3LIntB) +
      6 • (phi3LIntCᵀ * phi3LIntC) = 36 • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by decide
  have hAB : phi3LIntAᵀ * phi3LIntB + phi3LIntBᵀ * phi3LIntA = 0 := by decide
  have hAC : phi3LIntAᵀ * phi3LIntC + phi3LIntCᵀ * phi3LIntA = 0 := by decide
  have hBC : phi3LIntBᵀ * phi3LIntC + phi3LIntCᵀ * phi3LIntB = 0 := by decide
  let Ac : Matrix (Fin 10) (Fin 10) ℂ := phi3LIntA.map Int.cast
  let Bc : Matrix (Fin 10) (Fin 10) ℂ := phi3LIntB.map Int.cast
  let Cc : Matrix (Fin 10) (Fin 10) ℂ := phi3LIntC.map Int.cast
  have hct (M : Matrix (Fin 10) (Fin 10) ℤ) : (M.map (Int.cast : ℤ → ℂ))ᴴ = Mᵀ.map Int.cast := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hmul (M N : Matrix (Fin 10) (Fin 10) ℤ) :
      (M.map (Int.cast : ℤ → ℂ)) * (N.map Int.cast) = (M * N).map Int.cast := by
    ext i j; simp [Matrix.mul_apply]
  have hadd (M N : Matrix (Fin 10) (Fin 10) ℤ) :
      (M + N).map (Int.cast : ℤ → ℂ) = M.map Int.cast + N.map Int.cast := by ext i j; simp
  have hnsm (n : ℕ) (M : Matrix (Fin 10) (Fin 10) ℤ) :
      (n • M).map (Int.cast : ℤ → ℂ) = (n : ℂ) • M.map Int.cast := by
    ext i j; change (((n • M i j : ℤ) : ℂ)) = (n : ℂ) * (M i j : ℂ)
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have hone : (1 : Matrix (Fin 10) (Fin 10) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hzero : (0 : Matrix (Fin 10) (Fin 10) ℤ).map (Int.cast : ℤ → ℂ) = 0 := by ext i j; simp
  have hs3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← sq]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs6 : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
    rw [← sq]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h1 : Acᴴ * Ac + (3 : ℂ) • (Bcᴴ * Bc) + (6 : ℂ) • (Ccᴴ * Cc) =
      (36 : ℂ) • (1 : Matrix (Fin 10) (Fin 10) ℂ) := by
    simpa only [Ac, Bc, Cc, hct, hmul, hadd, hnsm, hone, Nat.cast_ofNat] using
      congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) hAA
  have h2 : Acᴴ * Bc + Bcᴴ * Ac = 0 := by
    simpa only [Ac, Bc, hct, hmul, hadd, hzero] using congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) hAB
  have h3 : Acᴴ * Cc + Ccᴴ * Ac = 0 := by
    simpa only [Ac, Cc, hct, hmul, hadd, hzero] using congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) hAC
  have h4 : Bcᴴ * Cc + Ccᴴ * Bc = 0 := by
    simpa only [Bc, Cc, hct, hmul, hadd, hzero] using congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) hBC
  have hM : (Ac + (Real.sqrt 3 : ℂ) • Bc + (Real.sqrt 6 : ℂ) • Cc)ᴴ *
      (Ac + (Real.sqrt 3 : ℂ) • Bc + (Real.sqrt 6 : ℂ) • Cc) =
      (36 : ℂ) • (1 : Matrix (Fin 10) (Fin 10) ℂ) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul, hs3, hs6]
    calc Acᴴ * Ac + (Real.sqrt 3 : ℂ) • (Bcᴴ * Ac) + (Real.sqrt 6 : ℂ) • (Ccᴴ * Ac) +
          ((Real.sqrt 3 : ℂ) • (Acᴴ * Bc) + (3 : ℂ) • (Bcᴴ * Bc) +
            ((Real.sqrt 3 : ℂ) * (Real.sqrt 6 : ℂ)) • (Ccᴴ * Bc)) +
          ((Real.sqrt 6 : ℂ) • (Acᴴ * Cc) +
            ((Real.sqrt 6 : ℂ) * (Real.sqrt 3 : ℂ)) • (Bcᴴ * Cc) + (6 : ℂ) • (Ccᴴ * Cc))
        = (Acᴴ * Ac + (3 : ℂ) • (Bcᴴ * Bc) + (6 : ℂ) • (Ccᴴ * Cc)) +
          (Real.sqrt 3 : ℂ) • (Acᴴ * Bc + Bcᴴ * Ac) +
          (Real.sqrt 6 : ℂ) • (Acᴴ * Cc + Ccᴴ * Ac) +
          ((Real.sqrt 3 : ℂ) * (Real.sqrt 6 : ℂ)) • (Bcᴴ * Cc + Ccᴴ * Bc) := by
            rw [mul_comm (Real.sqrt 6 : ℂ) (Real.sqrt 3 : ℂ), smul_add, smul_add, smul_add]; abel
      _ = (36 : ℂ) • 1 := by simp only [h1, h2, h3, h4, smul_zero, add_zero]
  rw [phi3Colligation10Mat, Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, conj_ofNat,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  change ((6 : ℂ)⁻¹ * (6 : ℂ)⁻¹) • ((Ac + (Real.sqrt 3 : ℂ) • Bc + (Real.sqrt 6 : ℂ) • Cc)ᴴ *
    (Ac + (Real.sqrt 3 : ℂ) • Bc + (Real.sqrt 6 : ℂ) • Cc)) = 1
  rw [hM, smul_smul]; norm_num

private lemma isometry_phi3ColligationUnitary :
    Isometry (colligationCLM 0 phi3Beta phi3Gamma phi3DUnitary) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun p ↦ ?_
  let y : EuclideanSpace ℂ (Fin 10) := colligationEquiv10 p
  rw [← colligationEquiv10.norm_map (colligationCLM 0 phi3Beta phi3Gamma phi3DUnitary p),
    phi3ColligationUnitary_eq_mat p, ← colligationEquiv10.norm_map p]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hone (v : EuclideanSpace ℂ (Fin 10)) :
      Matrix.toEuclideanLin (1 : Matrix (Fin 10) (Fin 10) ℂ) v = v := by
    ext i; change (Matrix.mulVec (1 : Matrix (Fin 10) (Fin 10) ℂ) v.ofLp) i = v i; simp
  have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin phi3Colligation10Mat
    (1 : Matrix (Fin 10) (Fin 10) ℂ) y
  simp only [Matrix.mul_one, phi3Colligation10Mat_conjTranspose_mul_self, hone] at hinner
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hinner]

/-- **Explicit `10`-dimensional `S₃`-symmetric unitary realization of `phi3AglerDecomp`** on
`ℂ ⊕ ℂ⁹` with `(a, β, γ, D) = (0, phi3Beta, phi3Gamma, phi3DUnitary)`. -/
def phi3UnitaryRealization : PolydiscUnitaryRealization phi3AglerDecomp where
  a := 0; β := phi3Beta; γ := phi3Gamma; D := phi3DUnitary
  isometry_colligationCLM := isometry_phi3ColligationUnitary
  surjective_colligationCLM := by
    have : FiniteDimensional ℂ (WithLp 2 (ℂ × TridiscModelSpace)) :=
      colligationEquiv10.symm.toLinearEquiv.finiteDimensional
    exact (LinearMap.injective_iff_surjective (f :=
      (colligationCLM 0 phi3Beta phi3Gamma phi3DUnitary).toLinearMap)).mp
        isometry_phi3ColligationUnitary.injective
  apply_model z hz := WithLp.ofLp_injective 2 <| Prod.ext
    (by change (colligationCLM 0 phi3Beta phi3Gamma phi3DUnitary _).fst = phi3 z
        rw [colligationCLM_apply_fst, zero_mul, zero_add, phi3AglerDecomp_v]
        exact (phi3_eq_inner_beta hz).symm)
    (by change (colligationCLM 0 phi3Beta phi3Gamma phi3DUnitary _).snd = phi3AglerDecomp.v z
        rw [colligationCLM_apply_snd]
        change (1 : ℂ) • phi3Gamma +
          phi3DUnitary (aglerTupleOp phi3AglerDecomp.decomp.P z (phi3AglerDecomp.v z)) = _
        rw [one_smul, phi3AglerDecomp_v, ← phi3DUnitary_state_eq hz]; abel)

/-- **Transfer-function formula `(11.7)` (`\label{formphi-3}`, `model.tex:117, 317`)** for the
repaired unitary realization `(0, phi3Beta, phi3Gamma, phi3DUnitary)` on `polydisc 3`. -/
theorem phi3_transfer_eq {z : Fin 3 → ℂ} (hz : z ∈ polydisc 3) :
    phi3 z = ⟪phi3Beta, aglerTupleOp phi3AglerDecomp.decomp.P z
      (Ring.inverse ((1 : TridiscModelSpace →L[ℂ] TridiscModelSpace) -
        phi3DUnitary ∘L aglerTupleOp phi3AglerDecomp.decomp.P z) phi3Gamma)⟫_ℂ := by
  have h := phi3UnitaryRealization.toPolydiscRealization.transfer_eq hz
  change phi3 z = (0 : ℂ) + ⟪phi3Beta, aglerTupleOp phi3AglerDecomp.decomp.P z
    (Ring.inverse ((1 : TridiscModelSpace →L[ℂ] TridiscModelSpace) -
      phi3DUnitary ∘L aglerTupleOp phi3AglerDecomp.decomp.P z) phi3Gamma)⟫_ℂ at h
  simpa only [zero_add] using h

end Papers.arxiv_2508_13742
