module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23257.ContinuousKernelZeros
public import Papers.arxiv_2511_23257.FiniteEven
public import Papers.arxiv_2511_23257.SpectralGapApprox

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Infinite-Dimensional Spectral Real-Zeros Theorem (Section 6)

Formalizes Section 6 (Theorem 6.1, lines 1365–1392) and Introduction Theorem 1.2
(lines 811–815) of Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and
Echoes of the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`), building on
`Papers.arxiv_2511_23257.SpectralGapApprox`.

## Main declarations

- **Cutoff quadratic form**: `quadFormMatrixCutoff`, `quadFormTrigCutoff`,
  `quadFormTrigCutoff_intervalCutoff`, `quadFormTrigCutoff_eq_quadFormTrig`.
- **Finite-dimensional compression**: `finite_approx_real_zeros`.
- **Main real-zeros theorems**: `thm_main`, `thm_main_fSigma`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate Distributions ENNReal InnerProductSpace Matrix Real

namespace Papers.arxiv_2511_23257

/-! ### Step 3: Finite-Dimensional Truncation, Spectral Gap, and Theorem 5.6 (ii) -/

section FiniteTruncation

private noncomputable def truncQuadMatrix (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (N : ℕ) :
    Matrix (IccInt N) (IccInt N) ℝ :=
  Matrix.of fun i j ↦ quadFormMatrix T L i.1 j.1

private lemma isHermitian_truncQuadMatrix (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (N : ℕ) :
    (truncQuadMatrix T L N).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; simp [truncQuadMatrix, quadFormMatrix_symm]

private noncomputable def truncMap {L : ℝ} (hL : 0 < L) (N : ℕ) :
    EuclideanSpace ℂ (IccInt N) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) :=
  LinearMap.isometryOfInner
    { toFun := fun c ↦ ∑ j : IccInt N, c j • basisULp L j.1
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    fun c₁ c₂ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, Finset.mul_sum]
      have hterm (j i : IccInt N) :
          c₂ j * ((starRingEnd ℂ) (c₁ i) * ⟪basisULp L i.1, basisULp L j.1⟫_ℂ) =
            if i = j then (starRingEnd ℂ) (c₁ j) * c₂ j else 0 := by
        have horth := orthonormal_iff_ite.mp (orthonormal_basisULp hL) i.1 j.1
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at horth ⊢; rw [horth, mul_one, mul_comm]
        · have hne : (i.1 : ℤ) ≠ j.1 := fun h ↦ hij (Subtype.ext h)
          simp only [hne, ↓reduceIte, hij] at horth ⊢; rw [horth, mul_zero, mul_zero]
      simp_rw [hterm, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma truncMap_mem_trigSubmodule {L : ℝ} (hL : 0 < L) (N : ℕ)
    (c : EuclideanSpace ℂ (IccInt N)) :
    truncMap hL N c ∈ trigSubmodule L := by
  change (∑ j : IccInt N, c j • basisULp L j.1) ∈ trigSubmodule L
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, rfl⟩)

private lemma quadFormTrig_truncMap (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L) (N : ℕ)
    (c₁ c₂ : EuclideanSpace ℂ (IccInt N)) :
    quadFormTrig T hL ⟨truncMap hL N c₁, truncMap_mem_trigSubmodule hL N c₁⟩
        ⟨truncMap hL N c₂, truncMap_mem_trigSubmodule hL N c₂⟩ =
      ⟪c₁, ((truncQuadMatrix T L N).map Complex.ofReal).toEuclideanLin c₂⟫_ℂ := by
  have hcoe (c : EuclideanSpace ℂ (IccInt N)) :
      (⟨truncMap hL N c, truncMap_mem_trigSubmodule hL N c⟩ : trigSubmodule L) =
        ∑ j : IccInt N, c j • trigBasis hL j.1 := by
    ext1; simp only [Submodule.coe_sum, SetLike.val_smul]
    change ∑ j : IccInt N, c j • basisULp L j.1 =
      ∑ j : IccInt N, c j • ((trigBasis hL j.1 : trigSubmodule L) : Lp ℂ 2 _)
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (c j • ·) ?_
    exact congrArg Subtype.val
      (Module.Basis.span_apply (orthonormal_basisULp hL).linearIndependent j.1).symm
  rw [hcoe c₁, hcoe c₂]
  rw [map_sum (quadFormTrig T hL), LinearMap.sum_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_sum, Finset.smul_sum]
  simp only [RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, quadFormTrig_basis, Matrix.map_apply]
  simp only [truncQuadMatrix, Matrix.of_apply, smul_eq_mul]
  ring

private noncomputable def ofRealVec {n : Type*} (x : EuclideanSpace ℝ n) :
    EuclideanSpace ℂ n :=
  WithLp.toLp 2 fun i ↦ (x i : ℂ)

private lemma norm_ofRealVec {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖ofRealVec x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ofRealVec, Real.norm_eq_abs]

private lemma inner_ofRealVec_ofRealVec {n : Type*} [Fintype n] (x y : EuclideanSpace ℝ n) :
    ⟪ofRealVec x, ofRealVec y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ofRealVec,
    Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.conj_ofReal, conj_trivial]

private lemma inner_toEuclideanLin_ofRealVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪ofRealVec x, (M.map Complex.ofReal).toEuclideanLin (ofRealVec y)⟫_ℂ =
      (⟪x, M.toEuclideanLin y⟫_ℝ : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, ofRealVec, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.conj_ofReal, conj_trivial]

private lemma re_inner_toEuclideanLin_split {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (c : EuclideanSpace ℂ n) :
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (c i).re
    let y : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (c i).im
    (⟪c, (M.map Complex.ofReal).toEuclideanLin c⟫_ℂ).re =
      ⟪x, M.toEuclideanLin x⟫_ℝ + ⟪y, M.toEuclideanLin y⟫_ℝ := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.map_apply, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.conj_to_real]
  rw [Finset.sum_mul, Complex.re_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [x, y, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_sq_split_re_im {n : Type*} [Fintype n] (c : EuclideanSpace ℂ n) :
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (c i).re
    let y : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (c i).im
    ‖c‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  intro x y
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [x, y]
  simp only [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  ring

private lemma inner_ofRealVec_split {n : Type*} [Fintype n] (u : EuclideanSpace ℝ n)
    (c : EuclideanSpace ℂ n) :
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (c i).re
    let y : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ (c i).im
    ⟪ofRealVec u, c⟫_ℂ = (⟪u, x⟫_ℝ : ℂ) + Complex.I * (⟪u, y⟫_ℝ : ℂ) := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, ofRealVec, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [x, y, Complex.conj_ofReal]
  apply Complex.ext <;> simp

private lemma eigenbasis_lb_of_ge {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.IsHermitian) {k₀ : n} {c : ℝ} (hc : ∀ k : n, k ≠ k₀ → c ≤ hM.eigenvalues k)
    {x : EuclideanSpace ℝ n} (hx : ⟪hM.eigenvectorBasis k₀, x⟫_ℝ = 0) :
    c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  let b := hM.eigenvectorBasis
  have hQx : ⟪x, M.toEuclideanLin x⟫_ℝ = ∑ k : n, hM.eigenvalues k * ⟪b k, x⟫_ℝ ^ 2 := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [hM.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hx_norm : ‖x‖ ^ 2 = ∑ k : n, ⟪b k, x⟫_ℝ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right x).symm
  rw [hQx, hx_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hkk₀ : k = k₀
  · subst hkk₀; simp [b, hx]
  · exact mul_le_mul_of_nonneg_right (hc k hkk₀) (sq_nonneg _)

private lemma eigenbasis_lb_all {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hc : ∀ k : n, c ≤ hM.eigenvalues k)
    (x : EuclideanSpace ℝ n) : c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  let b := hM.eigenvectorBasis
  have hQx : ⟪x, M.toEuclideanLin x⟫_ℝ = ∑ k : n, hM.eigenvalues k * ⟪b k, x⟫_ℝ ^ 2 := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [hM.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hx_norm : ‖x‖ ^ 2 = ∑ k : n, ⟪b k, x⟫_ℝ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right x).symm
  rw [hQx, hx_norm, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hc k) (sq_nonneg _)

private lemma truncQuadMatrix_comm_grading (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ) (N : ℕ) :
    truncQuadMatrix T L N * gradingMap N = gradingMap N * truncQuadMatrix T L N := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ k, truncQuadMatrix T L N i k * gradingMap N k j =
      truncQuadMatrix T L N i (negIccInt j) := by
    rw [Finset.sum_eq_single (negIccInt j)]
    · simp
    · intro k _ hk; simp [gradingMap_apply, hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hR : ∑ k, gradingMap N i k * truncQuadMatrix T L N k j =
      truncQuadMatrix T L N (negIccInt i) j := by
    rw [Finset.sum_eq_single (negIccInt i)]
    · simp
    · intro k _ hk
      simp [gradingMap_apply, show i ≠ negIccInt k from fun h ↦ hk ((eq_negIccInt_iff i k).mp h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hL, hR]; simp only [truncQuadMatrix, Matrix.of_apply, negIccInt_val]
  conv_rhs => rw [← quadFormMatrix_neg_neg T L (-i.1) j.1, neg_neg]

/-- **Step 3 (`finite_approx_real_zeros`)**: compressing `Q` to `E_N` around an even
approximation `η` produces a finite-mode real eigenvector `ξ_N` within `ε + √(ε / δ)` of `ξ`
whose Fourier transform has only real zeros. -/
theorem finite_approx_real_zeros {T : 𝓓'((⊤ : Opens ℝ), ℝ)} {L : ℝ} (hL : 0 < L)
    {A : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) →ₗ.[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc 0 L))}
    (hA_dom : A.domain = trigSubmodule L)
    (hA_eq : ∀ α β : A.domain,
      ⟪(α : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))), A β⟫_ℂ =
        quadFormTrig T hL ⟨α, hA_dom ▸ α.2⟩ ⟨β, hA_dom ▸ β.2⟩)
    (hA_ess : A.IsEssentiallySelfAdjoint)
    {lam δ : ℝ} (hδ : 0 < δ)
    (hlam_min : ∀ μ ∈ A.closure.spectrum, lam ≤ μ.re)
    (hlam_iso : ∀ μ ∈ A.closure.spectrum, μ ≠ (lam : ℂ) → lam + δ ≤ μ.re)
    (hsimple : Module.finrank ℂ (eigenspaceLinearPMap A.closure (lam : ℂ)) = 1)
    {ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hξ_ne : ξ ≠ 0)
    (hξ_eig : ∃ hξ : ξ ∈ A.closure.domain, A.closure ⟨ξ, hξ⟩ = (lam : ℂ) • ξ)
    {ε : ℝ} (hεδ : ε < δ / 4)
    {η : trigSubmodule L}
    (hη_even : IsEvenOnInterval L (η : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))))
    (hη_norm : ‖(η : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))‖ = 1)
    (hη_dist : ‖ξ - (η : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))‖ < ε)
    (hη_Q : (quadFormTrig T hL η η).re < lam + ε) :
    ∃ ξN : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)),
      ‖ξ - ξN‖ < ε + Real.sqrt (ε / δ) ∧
        ∀ s : ℂ, fourierIcc L ξN s = 0 → s.im = 0 := by
  let H := Lp ℂ 2 (volume.restrict (Set.Icc 0 L))
  let N : ℕ := ((trigBasis hL).repr η).support.sup Int.natAbs + 1
  have hsupp_sub : ∀ k ∈ ((trigBasis hL).repr η).support, k ∈ Finset.Icc (-(N : ℤ)) N := by
    intro k hk; have hle := Finset.le_sup (f := Int.natAbs) hk; rw [Finset.mem_Icc]; omega
  let w : IccInt N → ℂ := fun j ↦ (trigBasis hL).repr η j.1
  let wVec : EuclideanSpace ℂ (IccInt N) := WithLp.toLp 2 w
  have hwVec_eq : truncMap hL N wVec = (η : H) := by
    change ∑ j : IccInt N, w j • basisULp L j.1 = (η : H)
    conv_rhs => rw [coe_trigSubmodule_eq_sum hL η]
    symm
    rw [Finset.sum_subset hsupp_sub (fun k _ hk_not ↦ by
        rw [Finsupp.notMem_support_iff.mp hk_not, zero_smul])]
    exact Finset.sum_subtype (Finset.Icc (-(N : ℤ)) N) (fun _ ↦ Iff.rfl)
      (fun k ↦ (trigBasis hL).repr η k • basisULp L k)
  have hwVec_norm : ‖wVec‖ = 1 := by
    rw [← (truncMap hL N).norm_map wVec, hwVec_eq, hη_norm]
  have hw_even : ∀ j : IccInt N, w (negIccInt j) = w j := fun j ↦ by
    dsimp only [w]
    rw [repr_trigBasis_eq_inner hL η (negIccInt j).1, repr_trigBasis_eq_inner hL η j.1,
      negIccInt_val, ← evenReflectLp_basisULp hL j.1, inner_evenReflectLp_left,
      (isEvenOnInterval_iff L (η : H)).mp hη_even]
  let QN := truncQuadMatrix T L N
  have hQN_herm : QN.IsHermitian := isHermitian_truncQuadMatrix T L N
  let d : ℕ := Fintype.card (IccInt N)
  have hd_eq : d = 2 * N + 1 := by dsimp only [d]; rw [Fintype.card_coe, Int.card_Icc]; omega
  have hd0 : 0 < d := by omega
  let e : Fin d ≃ IccInt N := Fintype.equivOfCardEq (Fintype.card_fin d)
  let i₀ : Fin d := ⟨0, hd0⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let k₀ : IccInt N := e i₀.rev
  let k₁ : IccInt N := e i₁.rev
  have hk_ne : k₀ ≠ k₁ := fun h ↦ by
    have hval := congrArg Fin.val (Fin.rev_inj.mp (e.injective h))
    simp [i₀, i₁] at hval
  let lamN : ℝ := hQN_herm.eigenvaluesInc i₀
  let μN : ℝ := hQN_herm.eigenvaluesInc i₁
  let u₀ : EuclideanSpace ℝ (IccInt N) := hQN_herm.eigenvectorBasis k₀
  let u₁ : EuclideanSpace ℝ (IccInt N) := hQN_herm.eigenvectorBasis k₁
  have hlamN_eq : hQN_herm.eigenvalues k₀ = lamN := by
    dsimp only [k₀, lamN]
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    exact hQN_herm.eigenvalues_apply_equivOfCardEq i₀.rev
  have hμN_eq : hQN_herm.eigenvalues k₁ = μN := by
    dsimp only [k₁, μN]
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    exact hQN_herm.eigenvalues_apply_equivOfCardEq i₁.rev
  have hu₀_norm : ‖u₀‖ = 1 := hQN_herm.eigenvectorBasis.norm_eq_one k₀
  have hu₁_norm : ‖u₁‖ = 1 := hQN_herm.eigenvectorBasis.norm_eq_one k₁
  have hu₀₁_orth : ⟪u₀, u₁⟫_ℝ = 0 :=
    (orthonormal_iff_ite.mp hQN_herm.eigenvectorBasis.orthonormal k₀ k₁).trans
      (ite_eq_right hk_ne)
  have hu₀_eig : QN.toEuclideanLin u₀ = lamN • u₀ := by
    simp [u₀, hlamN_eq]
  have hu₁_eig : QN.toEuclideanLin u₁ = μN • u₁ := by
    simp [u₁, hμN_eq]
  have hlam_le_μ : lamN ≤ μN := hQN_herm.eigenvaluesInc_mono (by simp [i₀, i₁])
  let v₀ : A.domain := ⟨truncMap hL N (ofRealVec u₀),
    (le_of_eq hA_dom.symm) (truncMap_mem_trigSubmodule hL N (ofRealVec u₀))⟩
  let v₁ : A.domain := ⟨truncMap hL N (ofRealVec u₁),
    (le_of_eq hA_dom.symm) (truncMap_mem_trigSubmodule hL N (ofRealVec u₁))⟩
  have hv₀_norm : ‖(v₀ : H)‖ = 1 := by
    change ‖truncMap hL N (ofRealVec u₀)‖ = 1
    rw [(truncMap hL N).norm_map, norm_ofRealVec, hu₀_norm]
  have hv₁_norm : ‖(v₁ : H)‖ = 1 := by
    change ‖truncMap hL N (ofRealVec u₁)‖ = 1
    rw [(truncMap hL N).norm_map, norm_ofRealVec, hu₁_norm]
  have hv₀₁_orth : ⟪(v₀ : H), (v₁ : H)⟫_ℂ = 0 := by
    change ⟪truncMap hL N (ofRealVec u₀), truncMap hL N (ofRealVec u₁)⟫_ℂ = 0
    rw [(truncMap hL N).inner_map_map, inner_ofRealVec_ofRealVec, hu₀₁_orth, Complex.ofReal_zero]
  have hAv_inner (x y : EuclideanSpace ℝ (IccInt N))
      (hx : (truncMap hL N (ofRealVec x) : H) ∈ A.domain)
      (hy : (truncMap hL N (ofRealVec y) : H) ∈ A.domain) :
      ⟪truncMap hL N (ofRealVec x), A ⟨truncMap hL N (ofRealVec y), hy⟩⟫_ℂ =
        (⟪x, QN.toEuclideanLin y⟫_ℝ : ℂ) := by
    rw [hA_eq ⟨_, hx⟩ ⟨_, hy⟩, quadFormTrig_truncMap T hL N, inner_toEuclideanLin_ofRealVec]
  have h_eig_ge_lamN : ∀ k : IccInt N, lamN ≤ hQN_herm.eigenvalues k := fun k ↦ by
    have hk_eq : hQN_herm.eigenvalues k = hQN_herm.eigenvaluesInc (e.symm k).rev := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev,
        ← hQN_herm.eigenvalues_apply_equivOfCardEq (e.symm k), Equiv.apply_symm_apply]
    exact hk_eq ▸ hQN_herm.eigenvaluesInc_mono (show i₀ ≤ (e.symm k).rev from Nat.zero_le _)
  have h_eig_ge_μN : ∀ k : IccInt N, k ≠ k₀ → μN ≤ hQN_herm.eigenvalues k := fun k hne ↦ by
    have hk_eq : hQN_herm.eigenvalues k = hQN_herm.eigenvaluesInc (e.symm k).rev := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev,
        ← hQN_herm.eigenvalues_apply_equivOfCardEq (e.symm k), Equiv.apply_symm_apply]
    have hrev_ne : (e.symm k).rev ≠ i₀ := fun heq ↦ hne <|
      (e.apply_symm_apply k).symm.trans (by rw [← Fin.rev_rev (e.symm k), heq])
    have hge1 : 1 ≤ ((e.symm k).rev : ℕ) := by
      have hne0 : ((e.symm k).rev : ℕ) ≠ 0 := fun h0 ↦ hrev_ne (Fin.ext h0)
      omega
    exact hk_eq ▸ hQN_herm.eigenvaluesInc_mono (by simpa [Fin.le_def, i₁] using hge1)
  have hcplx_lb_lamN : ∀ c : EuclideanSpace ℂ (IccInt N),
      lamN * ‖c‖ ^ 2 ≤ (⟪c, (QN.map Complex.ofReal).toEuclideanLin c⟫_ℂ).re := fun c ↦ by
    rw [re_inner_toEuclideanLin_split, norm_sq_split_re_im, mul_add]
    exact add_le_add (eigenbasis_lb_all hQN_herm h_eig_ge_lamN _)
      (eigenbasis_lb_all hQN_herm h_eig_ge_lamN _)
  have hcplx_lb_μN : ∀ c : EuclideanSpace ℂ (IccInt N), ⟪ofRealVec u₀, c⟫_ℂ = 0 →
      μN * ‖c‖ ^ 2 ≤ (⟪c, (QN.map Complex.ofReal).toEuclideanLin c⟫_ℂ).re := fun c huc ↦ by
    rw [inner_ofRealVec_split] at huc
    have hre0 : ⟪u₀, WithLp.toLp 2 fun i ↦ (c i).re⟫_ℝ = 0 := by
      have := congrArg Complex.re huc; simpa using this
    have him0 : ⟪u₀, WithLp.toLp 2 fun i ↦ (c i).im⟫_ℝ = 0 := by
      have := congrArg Complex.im huc; simpa using this
    rw [re_inner_toEuclideanLin_split, norm_sq_split_re_im, mul_add]
    exact add_le_add (eigenbasis_lb_of_ge hQN_herm h_eig_ge_μN hre0)
      (eigenbasis_lb_of_ge hQN_herm h_eig_ge_μN him0)
  have hlam_le_lamN : lam ≤ lamN := by
    have hre := lower_bound_of_spectrum_ge hA_ess.isSelfAdjoint_closure hlam_min
      ⟨(v₀ : H), A.le_closure.1 v₀.2⟩
    have hcl : A.closure ⟨(v₀ : H), A.le_closure.1 v₀.2⟩ = A v₀ :=
      (A.le_closure.2 (y := ⟨(v₀ : H), A.le_closure.1 v₀.2⟩) rfl).symm
    rw [hcl, show ⟪(v₀ : H), A v₀⟫_ℂ = (⟪u₀, QN.toEuclideanLin u₀⟫_ℝ : ℂ) from
      hAv_inner u₀ u₀ v₀.2 v₀.2, hu₀_eig, inner_smul_right, real_inner_self_eq_norm_sq,
      hu₀_norm, one_pow, mul_one, Complex.ofReal_re, hv₀_norm, one_pow, mul_one] at hre
    exact hre
  have hμN_ge : lam + δ ≤ μN := by
    let a : ℂ := if ⟪(v₀ : H), ξ⟫_ℂ = 0 then 1 else star ⟪(v₁ : H), ξ⟫_ℂ
    let b : ℂ := if ⟪(v₀ : H), ξ⟫_ℂ = 0 then 0 else -star ⟪(v₀ : H), ξ⟫_ℂ
    let wComb : A.domain := a • v₀ + b • v₁
    have hw_orth : ⟪ξ, (wComb : H)⟫_ℂ = 0 := by
      rw [inner_eq_zero_symm]
      change ⟪a • (v₀ : H) + b • (v₁ : H), ξ⟫_ℂ = 0
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      by_cases h0 : ⟪(v₀ : H), ξ⟫_ℂ = 0
      · simp [a, b, h0]
      · simp only [a, b, h0, ↓reduceIte, Complex.star_def, map_neg, starRingEnd_self_apply]; ring
    have hw_norm_sq : ‖(wComb : H)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      have h1 : ⟪a • (v₀ : H), b • (v₁ : H)⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, hv₀₁_orth, mul_zero, mul_zero]
      change ‖a • (v₀ : H) + b • (v₁ : H)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2
      have hpy :=
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • (v₀ : H)) (b • (v₁ : H)) h1
      simp only [← sq, norm_smul, hv₀_norm, hv₁_norm, mul_one] at hpy
      exact hpy
    have hw_pos : 0 < ‖(wComb : H)‖ ^ 2 := by
      rw [hw_norm_sq]
      by_cases h0 : ⟪(v₀ : H), ξ⟫_ℂ = 0
      · simp [a, b, h0]
      · have hb_pos : 0 < ‖b‖ ^ 2 := by
          simp only [b, h0, ↓reduceIte, norm_neg, norm_star]
          exact sq_pos_of_pos (norm_pos_iff.mpr h0)
        linarith only [hb_pos, sq_nonneg ‖a‖]
    have hlow := orthogonal_energy_ge hA_ess.isSelfAdjoint_closure hδ hlam_iso hsimple
      hξ_ne hξ_eig ⟨(wComb : H), A.le_closure.1 wComb.2⟩ hw_orth
    have hcl : A.closure ⟨(wComb : H), A.le_closure.1 wComb.2⟩ = A wComb :=
      (A.le_closure.2 (y := ⟨(wComb : H), A.le_closure.1 wComb.2⟩) rfl).symm
    rw [hcl] at hlow
    have hAv₀v₁ : ⟪(v₀ : H), A v₁⟫_ℂ = 0 := by
      rw [hAv_inner u₀ u₁ v₀.2 v₁.2, hu₁_eig, inner_smul_right, hu₀₁_orth, mul_zero,
        Complex.ofReal_zero]
    have hAv₁v₀ : ⟪(v₁ : H), A v₀⟫_ℂ = 0 := by
      rw [hAv_inner u₁ u₀ v₁.2 v₀.2, hu₀_eig, inner_smul_right, real_inner_comm, hu₀₁_orth,
        mul_zero, Complex.ofReal_zero]
    have hAv₀v₀ : ⟪(v₀ : H), A v₀⟫_ℂ = (lamN : ℂ) := by
      rw [hAv_inner u₀ u₀ v₀.2 v₀.2, hu₀_eig, inner_smul_right, real_inner_self_eq_norm_sq,
        hu₀_norm, one_pow, mul_one]
    have hAv₁v₁ : ⟪(v₁ : H), A v₁⟫_ℂ = (μN : ℂ) := by
      rw [hAv_inner u₁ u₁ v₁.2 v₁.2, hu₁_eig, inner_smul_right, real_inner_self_eq_norm_sq,
        hu₁_norm, one_pow, mul_one]
    have hexp : (⟪(wComb : H), A wComb⟫_ℂ).re = ‖a‖ ^ 2 * lamN + ‖b‖ ^ 2 * μN := by
      have hcmplx : ⟪(wComb : H), A wComb⟫_ℂ =
          ((‖a‖ ^ 2 * lamN + ‖b‖ ^ 2 * μN : ℝ) : ℂ) := by
        change ⟪a • (v₀ : H) + b • (v₁ : H), A (a • v₀ + b • v₁)⟫_ℂ = _
        rw [LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul, inner_add_left,
          inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          hAv₀v₀, hAv₀v₁, hAv₁v₀, hAv₁v₁]
        simp only [mul_zero, add_zero, zero_add]
        rw [← mul_assoc, ← mul_assoc, Complex.conj_mul', Complex.conj_mul']
        push_cast; ring
      rw [hcmplx, Complex.ofReal_re]
    have hupper : (⟪(wComb : H), A wComb⟫_ℂ).re ≤ μN * ‖(wComb : H)‖ ^ 2 := by
      rw [hexp, hw_norm_sq]; nlinarith only [sq_nonneg ‖a‖, hlam_le_μ]
    exact le_of_mul_le_mul_right (hlow.trans hupper) hw_pos
  have hgap_pos : 0 < μN - lamN := by
    have h1 := hcplx_lb_lamN wVec
    rw [hwVec_norm, one_pow, mul_one, ← quadFormTrig_truncMap T hL N wVec wVec,
      show (⟨truncMap hL N wVec, truncMap_mem_trigSubmodule hL N wVec⟩ : trigSubmodule L) = η
        from Subtype.ext hwVec_eq] at h1
    linarith only [h1, hη_Q, hμN_ge, hεδ, hδ]
  let z : ℂ := ⟪ofRealVec u₀, wVec⟫_ℂ
  let wPerp : EuclideanSpace ℂ (IccInt N) := wVec - z • ofRealVec u₀
  have hwPerp_orth : ⟪ofRealVec u₀, wPerp⟫_ℂ = 0 := by
    dsimp only [wPerp, z]
    rw [inner_sub_right, inner_smul_right, inner_ofRealVec_ofRealVec, real_inner_self_eq_norm_sq,
      hu₀_norm, one_pow, Complex.ofReal_one, mul_one, sub_self]
  have hwVec_pyth : ‖wVec‖ ^ 2 = ‖z‖ ^ 2 + ‖wPerp‖ ^ 2 := by
    have horth : ⟪z • ofRealVec u₀, wPerp⟫_ℂ = 0 := by
      rw [inner_smul_left, hwPerp_orth, mul_zero]
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (z • ofRealVec u₀) wPerp horth
    simp only [← sq, norm_smul, norm_ofRealVec, hu₀_norm, mul_one] at hpy
    rwa [add_sub_cancel] at hpy
  have hwPerp_sq : ‖wPerp‖ ^ 2 < ε / δ := by
    have hQu₀ : (QN.map Complex.ofReal).toEuclideanLin (ofRealVec u₀) =
        (lamN : ℂ) • ofRealVec u₀ := by
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, ofRealVec,
        WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul]
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
        congrArg (fun x : EuclideanSpace ℝ (IccInt N) ↦ (x i : ℂ)) hu₀_eig
    have hsym : ∀ x y : EuclideanSpace ℂ (IccInt N),
        ⟪(QN.map Complex.ofReal).toEuclideanLin x, y⟫_ℂ =
          ⟪x, (QN.map Complex.ofReal).toEuclideanLin y⟫_ℂ := fun x y ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.map_apply, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : QN j i = QN i j := by simpa using hQN_herm.apply i j
      rw [hij]; ring
    have hc1 : ⟪wPerp, (QN.map Complex.ofReal).toEuclideanLin (z • ofRealVec u₀)⟫_ℂ = 0 := by
      rw [map_smul, hQu₀, smul_smul, inner_smul_right,
        inner_eq_zero_symm.mp hwPerp_orth, mul_zero]
    have hc2 : ⟪z • ofRealVec u₀, (QN.map Complex.ofReal).toEuclideanLin wPerp⟫_ℂ = 0 := by
      rw [← hsym, map_smul, hQu₀, smul_smul, inner_smul_left, hwPerp_orth, mul_zero]
    have hzz : ⟪z • ofRealVec u₀, (QN.map Complex.ofReal).toEuclideanLin (z • ofRealVec u₀)⟫_ℂ =
        ((‖z‖ ^ 2 * lamN : ℝ) : ℂ) := by
      rw [map_smul, hQu₀, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_ofRealVec_ofRealVec, real_inner_self_eq_norm_sq, hu₀_norm, one_pow,
        Complex.ofReal_one, mul_one, ← mul_assoc, Complex.conj_mul']
      push_cast; ring
    have hQ_decomp : (⟪wVec, (QN.map Complex.ofReal).toEuclideanLin wVec⟫_ℂ).re =
        ‖z‖ ^ 2 * lamN + (⟪wPerp, (QN.map Complex.ofReal).toEuclideanLin wPerp⟫_ℂ).re := by
      conv_lhs => rw [show wVec = z • ofRealVec u₀ + wPerp by simp [wPerp]]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]
      simp only [hc1, hc2, hzz, add_zero, zero_add, Complex.add_re, Complex.ofReal_re]
    have hQ_wVec : (⟪wVec, (QN.map Complex.ofReal).toEuclideanLin wVec⟫_ℂ).re < lam + ε := by
      rw [← quadFormTrig_truncMap T hL N wVec wVec,
        show (⟨truncMap hL N wVec, truncMap_mem_trigSubmodule hL N wVec⟩ : trigSubmodule L) = η
          from Subtype.ext hwVec_eq]
      exact hη_Q
    have hμ := hcplx_lb_μN wPerp hwPerp_orth
    have h1 : ‖z‖ ^ 2 + ‖wPerp‖ ^ 2 = 1 := by rw [← hwVec_pyth, hwVec_norm, one_pow]
    have hlow_Q : lam + δ * ‖wPerp‖ ^ 2 ≤
        (⟪wVec, (QN.map Complex.ofReal).toEuclideanLin wVec⟫_ℂ).re := by
      calc lam + δ * ‖wPerp‖ ^ 2
          = (‖z‖ ^ 2 + ‖wPerp‖ ^ 2) * lam + δ * ‖wPerp‖ ^ 2 := by rw [h1, one_mul]
        _ = ‖z‖ ^ 2 * lam + (lam + δ) * ‖wPerp‖ ^ 2 := by ring
        _ ≤ ‖z‖ ^ 2 * lamN + μN * ‖wPerp‖ ^ 2 := by gcongr
        _ ≤ ‖z‖ ^ 2 * lamN + (⟪wPerp, (QN.map Complex.ofReal).toEuclideanLin wPerp⟫_ℂ).re :=
          add_le_add le_rfl hμ
        _ = (⟪wVec, (QN.map Complex.ofReal).toEuclideanLin wVec⟫_ℂ).re := hQ_decomp.symm
    have hlt : lam + δ * ‖wPerp‖ ^ 2 < lam + ε := hlow_Q.trans_lt hQ_wVec
    exact (lt_div_iff₀ hδ).mpr (by linarith only [hlt])
  have hwPerp_norm : ‖wPerp‖ < Real.sqrt (ε / δ) := (Real.lt_sqrt (norm_nonneg _)).mpr hwPerp_sq
  have hz_ne : z ≠ 0 := by
    have hsq1 : ‖z‖ ^ 2 + ‖wPerp‖ ^ 2 = 1 := by rw [← hwVec_pyth, hwVec_norm, one_pow]
    have hw_lt : ‖wPerp‖ ^ 2 < 1 / 4 :=
      hwPerp_sq.trans ((div_lt_iff₀ hδ).mpr (by linarith only [hεδ]))
    exact norm_ne_zero_iff.mp (by nlinarith only [norm_nonneg z, hsq1, hw_lt])
  let Q' : Matrix (IccInt N) (IccInt N) ℝ := QN - lamN • 1
  have hQ'_psd : Q'.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hQN_herm.sub
      (Matrix.isHermitian_one.smul (by rw [isSelfAdjoint_iff, star_trivial])), fun x ↦ ?_⟩
    have hx := eigenbasis_lb_all hQN_herm h_eig_ge_lamN (WithLp.toLp 2 x)
    have hinner_x : ⟪WithLp.toLp 2 x, QN.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ =
        star x ⬝ᵥ QN *ᵥ x := by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
    have hnorm_x : ‖WithLp.toLp 2 x‖ ^ 2 = star x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [hinner_x, hnorm_x] at hx
    simp only [Q', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]; linarith only [hx]
  have hker_eq : LinearMap.ker Q'.mulVecLin = Submodule.span ℝ {u₀.ofLp} := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have hQx : QN.toEuclideanLin (WithLp.toLp 2 x) = lamN • WithLp.toLp 2 x := by
        ext i; have hi := congrFun hx i
        simp only [Q', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul] at hi
        simpa [Matrix.toLpLin_apply] using sub_eq_zero.mp hi
      let xLp : EuclideanSpace ℝ (IccInt N) := WithLp.toLp 2 x
      let xPerp : EuclideanSpace ℝ (IccInt N) := xLp - ⟪u₀, xLp⟫_ℝ • u₀
      have hxPerp_orth : ⟪u₀, xPerp⟫_ℝ = 0 := by
        dsimp only [xPerp]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          hu₀_norm, one_pow, mul_one, sub_self]
      have hxPerp_eig : QN.toEuclideanLin xPerp = lamN • xPerp := by
        dsimp only [xPerp]; rw [map_sub, map_smul, hQx, hu₀_eig, smul_sub, smul_comm]
      have h1 := eigenbasis_lb_of_ge hQN_herm h_eig_ge_μN hxPerp_orth
      rw [hxPerp_eig, inner_smul_right, real_inner_self_eq_norm_sq] at h1
      have hxPerp_zero : xPerp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by nlinarith only [h1, hgap_pos, sq_nonneg ‖xPerp‖]))
      exact Submodule.mem_span_singleton.mpr
        ⟨⟪u₀, xLp⟫_ℝ, (congrArg WithLp.ofLp (sub_eq_zero.mp hxPerp_zero)).symm⟩
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (IccInt N) ↦ v i) hu₀_eig
      simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul] at hi
      simp only [Q', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact sub_eq_zero.mpr hi
  have hu₀_lp_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
    have : u₀ = 0 := WithLp.ofLp_injective 2 h0
    rw [this, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hker_dim : Module.finrank ℝ (LinearMap.ker Q'.mulVecLin) = 1 := by
    rw [hker_eq, finrank_span_singleton hu₀_lp_ne]
  have hu₀_even : gradingMap N *ᵥ u₀.ofLp = u₀.ofLp := by
    have hcomm' : Q' * gradingMap N = gradingMap N * Q' := by
      dsimp only [Q']; rw [sub_mul, mul_sub, truncQuadMatrix_comm_grading, Matrix.smul_mul,
        Matrix.mul_smul, one_mul, mul_one]
    have hmem_ker : gradingMap N *ᵥ u₀.ofLp ∈ LinearMap.ker Q'.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hcomm',
        ← Matrix.mulVec_mulVec, show Q' *ᵥ u₀.ofLp = 0 from by
          change Q'.mulVecLin u₀.ofLp = 0
          rw [← LinearMap.mem_ker, hker_eq]
          exact Submodule.subset_span (Set.mem_singleton _), Matrix.mulVec_zero]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hker_eq ▸ hmem_ker)
    have hr2 : r ^ 2 = 1 := by
      have hsq := congrArg (fun v ↦ gradingMap N *ᵥ v) hr
      rw [Matrix.mulVec_mulVec, ← sq, basicsGeneral_grading_sq, Matrix.one_mulVec,
        Matrix.mulVec_smul, ← hr, smul_smul, ← sq] at hsq
      by_contra hne
      have h0 : (r ^ 2 - 1) • u₀.ofLp = 0 := by
        rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hsq
      exact hu₀_lp_ne ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne))
    rcases sq_eq_one_iff.mp hr2 with rfl | rfl
    · simpa using hr.symm
    · exfalso
      have hu_neg : ∀ j : IccInt N, u₀ (negIccInt j) = -u₀ j := fun j ↦ by
        simpa [gradingMap_mulVec_apply] using congrFun hr.symm j
      have hz_neg : z = -z := by
        dsimp only [z]
        simp only [PiLp.inner_apply, RCLike.inner_apply, ofRealVec, Complex.conj_ofReal]
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.mk negIccInt negIccInt negIccInt_negIccInt
          negIccInt_negIccInt) _ _ fun j ↦ ?_
        dsimp only [Equiv.coe_fn_mk, wVec, WithLp.ofLp_toLp]
        rw [hu_neg j, hw_even j]
        push_cast; ring
      exact hz_ne
        ((mul_eq_zero.mp
          (by linear_combination hz_neg : (2 : ℂ) * z = 0)).resolve_left two_ne_zero)
  obtain ⟨a, b, -, hb_odd, hQ_eq⟩ := isFreedomMatrix_quadFormSubmatrix T L N
  let a' : IccInt N → ℝ := fun i ↦ a i.1 - lamN
  let b' : IccInt N → ℝ := fun i ↦ b i.1
  have hQ'_spec : Q' = specActionMatrix (diracSpec N) a' b' := by
    ext i j
    have hij := hQ_eq ⟨i.1, Finset.mem_Icc.mp i.2⟩ ⟨j.1, Finset.mem_Icc.mp j.2⟩
    simp only [quadFormSubmatrix_apply] at hij
    by_cases h : i = j
    · subst h
      simp only [Q', Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, QN, truncQuadMatrix, Matrix.of_apply, specActionMatrix_apply, ↓reduceIte, a']
      simp only [hij, ↓reduceIte]
    · have hval : i.1 ≠ j.1 := fun heq ↦ h (Subtype.ext heq)
      simp only [Q', Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul,
        mul_zero, sub_zero, QN, truncQuadMatrix, Matrix.of_apply, specActionMatrix_apply, h,
        ↓reduceIte, diracSpec_apply, b']
      simp only [hij, hval, ↓reduceIte]
  have hb'_odd : ∀ i : IccInt N, b' (negIccInt i) = -b' i := fun i ↦ by
    dsimp only [b']; rw [negIccInt_val, hb_odd i.1]
  have hu₀_ker : specActionMatrix (diracSpec N) a' b' *ᵥ u₀.ofLp = 0 := by
    rw [← hQ'_spec, ← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, hker_eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hfin_real := finmain_ii hL hb'_odd (hQ'_spec ▸ hQ'_psd) (hQ'_spec ▸ hker_dim) hu₀_lp_ne
    hu₀_ker hu₀_even
  let ξN : H := truncMap hL N (z • ofRealVec u₀)
  refine ⟨ξN, ?_, fun s hs ↦ ?_⟩
  · have hdiff : (η : H) - ξN = truncMap hL N wPerp := by rw [← hwVec_eq, ← map_sub]
    calc ‖ξ - ξN‖
        ≤ ‖ξ - (η : H)‖ + ‖(η : H) - ξN‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖ξ - (η : H)‖ + ‖wPerp‖ := by rw [hdiff, (truncMap hL N).norm_map]
      _ < ε + Real.sqrt (ε / δ) := add_lt_add hη_dist hwPerp_norm
  · have hfour : fourierIcc L ξN s =
        z * ((Real.sqrt L)⁻¹ : ℂ) * fourierReal (trigIndicator L u₀.ofLp) s := by
      let g : ℝ → ℂ := fun x ↦ z * ((Real.sqrt L)⁻¹ : ℂ) * trigIndicator L u₀.ofLp x
      have hg_ae : g =ᵐ[volume.restrict (Set.Icc 0 L)] (ξN : ℝ → ℂ) := by
        have hsum_ae : (ξN : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 L)]
            fun x ↦ ∑ j : IccInt N, (z * (u₀ j : ℂ)) * basisU L j.1 x := by
          have hξN_eq : ξN = ∑ j : IccInt N, (z * (u₀ j : ℂ)) • basisULp L j.1 := rfl
          rw [hξN_eq]
          induction (Finset.univ : Finset (IccInt N)) using Finset.induction with
          | empty =>
            simpa [Pi.zero_def] using Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc 0 L))
          | insert j s hj ih =>
            rw [Finset.sum_insert hj]
            have hadd := Lp.coeFn_add ((z * (u₀ j : ℂ)) • basisULp L j.1)
              (∑ k ∈ s, (z * (u₀ k : ℂ)) • basisULp L k.1)
            have hsmul := Lp.coeFn_smul (z * (u₀ j : ℂ)) (basisULp L j.1)
            filter_upwards [hadd, hsmul, coeFn_basisULp L j.1, ih] with x hx1 hx2 hx3 hx4
            rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4,
              Finset.sum_insert hj]
        filter_upwards [hsum_ae, ae_restrict_mem measurableSet_Icc] with x hx hxm
        rw [hx]
        simp only [g, trigIndicator_apply, hxm, ↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [basisU_eq_sqrt_of_mem hL j.1 hxm]; ring
      rw [fourierIcc_eq_fourierReal hL.le ξN hg_ae
          (fun x hx ↦ by simp only [g, trigIndicator_apply, hx, ↓reduceIte, mul_zero]) s,
        fourierReal_def, fourierReal_def, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by simp only [g]; ring)
    rw [hfour, mul_eq_zero] at hs
    have hpref : z * ((Real.sqrt L)⁻¹ : ℂ) ≠ 0 :=
      mul_ne_zero hz_ne (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'))
    exact hfin_real s (hs.resolve_left hpref)

end FiniteTruncation

/-! ### Step 4: Infinite-Dimensional Main Theorems (Theorem 6.1, Theorem 1.2) -/

section MainTheorem

/-- Matrix entry `T(χ · kernelMN L m n)` of the quadratic form on `[0, L]` using a cutoff test
function `χ : 𝓓((⊤ : Opens ℝ), ℝ)` equal to `1` near `[0, L]`. -/
@[expose] def quadFormMatrixCutoff (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (m n : ℤ) : ℝ :=
  T (TestFunction.smulLeftCLM (contDiff_kernelMN L m n) χ)

theorem quadFormMatrixCutoff_def (T : 𝓓'((⊤ : Opens ℝ), ℝ)) (L : ℝ)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (m n : ℤ) :
    quadFormMatrixCutoff T L χ m n =
      T (TestFunction.smulLeftCLM (contDiff_kernelMN L m n) χ) := rfl

/-- When `T` is supported in `[0, L]` and `χ = 1` near `[0, L]`, `quadFormMatrixCutoff T L χ m n`
agrees with the canonical matrix entry `quadFormMatrix T L m n`. -/
theorem quadFormMatrixCutoff_eq_quadFormMatrix {T : 𝓓'((⊤ : Opens ℝ), ℝ)} {L : ℝ}
    (hT_supp : Distribution.dsupport T ⊆ Set.Icc 0 L) {χ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 L), χ x = 1) (m n : ℤ) :
    quadFormMatrixCutoff T L χ m n = quadFormMatrix T L m n := by
  rw [quadFormMatrixCutoff_def, quadFormMatrix_def,
    pairInterval_eq_of_cutoff hT_supp (contDiff_kernelMN L m n) hχ]

private def quadFormTrigCutoffFun (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (f g : trigSubmodule L) : ℂ :=
  ((trigBasis hL).repr f).sum fun m a ↦
    ((trigBasis hL).repr g).sum fun n c ↦
      star a * c * (quadFormMatrixCutoff T L χ m n : ℂ)

private theorem quadFormTrigCutoffFun_add_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (f g₁ g₂ : trigSubmodule L) :
    quadFormTrigCutoffFun T hL χ f (g₁ + g₂) =
      quadFormTrigCutoffFun T hL χ f g₁ + quadFormTrigCutoffFun T hL χ f g₂ := by
  simp only [quadFormTrigCutoffFun, map_add]
  have hinner (m : ℤ) (a : ℂ) :
      (((trigBasis hL).repr g₁ + (trigBasis hL).repr g₂).sum fun n c ↦
        star a * c * (quadFormMatrixCutoff T L χ m n : ℂ)) =
      (((trigBasis hL).repr g₁).sum fun n c ↦
          star a * c * (quadFormMatrixCutoff T L χ m n : ℂ)) +
      (((trigBasis hL).repr g₂).sum fun n c ↦
          star a * c * (quadFormMatrixCutoff T L χ m n : ℂ)) :=
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)
  simp_rw [hinner]; exact Finsupp.sum_add

private theorem quadFormTrigCutoffFun_smul_right (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (f : trigSubmodule L) (r : ℂ) (g : trigSubmodule L) :
    quadFormTrigCutoffFun T hL χ f (r • g) = r * quadFormTrigCutoffFun T hL χ f g := by
  simp only [quadFormTrigCutoffFun, map_smul]
  have hinner (m : ℤ) (a : ℂ) :
      ((r • (trigBasis hL).repr g).sum fun n c ↦
        star a * c * (quadFormMatrixCutoff T L χ m n : ℂ)) =
      r * (((trigBasis hL).repr g).sum fun n c ↦
        star a * c * (quadFormMatrixCutoff T L χ m n : ℂ)) := by
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [smul_eq_mul]; ring
  simp_rw [hinner, ← Finsupp.mul_sum]

private theorem quadFormTrigCutoffFun_add_left (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (f₁ f₂ g : trigSubmodule L) :
    quadFormTrigCutoffFun T hL χ (f₁ + f₂) g =
      quadFormTrigCutoffFun T hL χ f₁ g + quadFormTrigCutoffFun T hL χ f₂ g := by
  simp only [quadFormTrigCutoffFun, map_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun m _ _ ↦ by
    rw [← Finsupp.sum_add]; exact Finset.sum_congr rfl fun n _ ↦ by simp only [star_add]; ring

private theorem quadFormTrigCutoffFun_smul_left (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (r : ℂ) (f g : trigSubmodule L) :
    quadFormTrigCutoffFun T hL χ (r • f) g = star r * quadFormTrigCutoffFun T hL χ f g := by
  simp only [quadFormTrigCutoffFun, map_smul]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  have hrow (m : ℤ) (c : ℂ) :
      (((trigBasis hL).repr g).sum fun n c₁ ↦
        star (r • c) * c₁ * (quadFormMatrixCutoff T L χ m n : ℂ)) =
      star r * (((trigBasis hL).repr g).sum fun n c₁ ↦
        star c * c₁ * (quadFormMatrixCutoff T L χ m n : ℂ)) := by
    rw [Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [smul_eq_mul, star_mul']; ring
  simp_rw [hrow, ← Finsupp.mul_sum]

/-- Sesquilinear quadratic form `⟨f | g⟩_Q` on `trigSubmodule L` defined using an explicit
smooth compactly supported cutoff `χ : 𝓓((⊤ : Opens ℝ), ℝ)` equal to `1` near `[0, L]`. -/
def quadFormTrigCutoff (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) : trigSubmodule L →ₗ⋆[ℂ] trigSubmodule L →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (quadFormTrigCutoffFun T hL χ)
    (quadFormTrigCutoffFun_add_left T hL χ) (quadFormTrigCutoffFun_smul_left T hL χ)
    (quadFormTrigCutoffFun_add_right T hL χ) (fun c f g ↦ by
      simpa using quadFormTrigCutoffFun_smul_right T hL χ f c g)

@[simp]
theorem quadFormTrigCutoff_basis (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (m n : ℤ) :
    quadFormTrigCutoff T hL χ (trigBasis hL m) (trigBasis hL n) =
      (quadFormMatrixCutoff T L χ m n : ℂ) := by
  change quadFormTrigCutoffFun T hL χ _ _ = _; simp [quadFormTrigCutoffFun]

/-- Finite-sum expansion of `quadFormTrigCutoff T hL χ f g` in the basis `trigBasis hL`. -/
theorem quadFormTrigCutoff_eq_sum (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (f g : trigSubmodule L) :
    quadFormTrigCutoff T hL χ f g =
      ((trigBasis hL).repr f).sum fun m a ↦
        ((trigBasis hL).repr g).sum fun n c ↦
          star a * c * (quadFormMatrixCutoff T L χ m n : ℂ) := by
  conv_lhs =>
    rw [← (trigBasis hL).linearCombination_repr f, ← (trigBasis hL).linearCombination_repr g]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [map_sum (quadFormTrigCutoff T hL χ), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, quadFormTrigCutoff_basis]
  simp only [smul_eq_mul, starRingEnd_apply]
  ring

/-- Specializing `quadFormTrigCutoff` to `intervalCutoff L` recovers `quadFormTrig T hL`. -/
theorem quadFormTrigCutoff_intervalCutoff (T : 𝓓'((⊤ : Opens ℝ), ℝ)) {L : ℝ} (hL : 0 < L)
    (f g : trigSubmodule L) :
    quadFormTrigCutoff T hL (intervalCutoff L) f g = quadFormTrig T hL f g := by
  rw [quadFormTrigCutoff_eq_sum, quadFormTrig_eq_sum]
  refine Finsupp.sum_congr fun m _ ↦ Finsupp.sum_congr fun n _ ↦ ?_
  rw [quadFormMatrixCutoff_def, quadFormMatrix_def,
    pairInterval_apply T L (contDiff_kernelMN L m n)]

/-- When `T` is supported in `[0, L]` and `χ = 1` near `[0, L]`, `quadFormTrigCutoff T hL χ`
coincides with `quadFormTrig T hL`. -/
theorem quadFormTrigCutoff_eq_quadFormTrig {T : 𝓓'((⊤ : Opens ℝ), ℝ)} {L : ℝ} (hL : 0 < L)
    (hT_supp : Distribution.dsupport T ⊆ Set.Icc 0 L) {χ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 L), χ x = 1) (f g : trigSubmodule L) :
    quadFormTrigCutoff T hL χ f g = quadFormTrig T hL f g := by
  rw [quadFormTrigCutoff_eq_sum, quadFormTrig_eq_sum]
  refine Finsupp.sum_congr fun m _ ↦ Finsupp.sum_congr fun n _ ↦ ?_
  rw [quadFormMatrixCutoff_eq_quadFormMatrix hT_supp hχ m n]

/-- **Theorem 6.1** (`Araki-final-oct25.tex`, lines 1365–1367):
let `L > 0` and let `T` be a real distribution supported in `[0, L]`. Suppose the quadratic form
`quadFormTrigCutoff T hL χ` on `trigSubmodule L` (for any smooth compactly supported cutoff `χ`
equal to `1` near `[0, L]`) defines an essentially self-adjoint operator `A` on `L²([0, L]; ℂ)`
whose spectral minimum `lam` is a simple, isolated eigenvalue with nonzero even eigenfunction `ξ`.
Then every complex zero of `s ↦ ∫_0^L ξ(x) exp(-i s x) dx` is real. -/
theorem thm_main {L : ℝ} (hL : 0 < L)
    {T : 𝓓'((⊤ : Opens ℝ), ℝ)} (hT_supp : Distribution.dsupport T ⊆ Set.Icc 0 L)
    {χ : 𝓓((⊤ : Opens ℝ), ℝ)} (hχ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 L), χ x = 1)
    {A : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) →ₗ.[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc 0 L))}
    (hA_dom : A.domain = trigSubmodule L)
    (hA_eq : ∀ α β : A.domain,
      ⟪(α : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))), A β⟫_ℂ =
        quadFormTrigCutoff T hL χ ⟨α, hA_dom ▸ α.2⟩ ⟨β, hA_dom ▸ β.2⟩)
    (hA_ess : A.IsEssentiallySelfAdjoint)
    {lam : ℝ}
    (hlam_min : ∀ μ ∈ A.closure.spectrum, lam ≤ μ.re)
    (hlam_iso : ∃ δ > 0, ∀ μ ∈ A.closure.spectrum, μ ≠ (lam : ℂ) → lam + δ ≤ μ.re)
    (hsimple : Module.finrank ℂ (eigenspaceLinearPMap A.closure (lam : ℂ)) = 1)
    {ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hξ_ne : ξ ≠ 0)
    (hξ_eig : ∃ hξ : ξ ∈ A.closure.domain, A.closure ⟨ξ, hξ⟩ = (lam : ℂ) • ξ)
    (hξ_even : IsEvenOnInterval L ξ) :
    ∀ z : ℂ, fourierIcc L ξ z = 0 → z.im = 0 := by
  let H := Lp ℂ 2 (volume.restrict (Set.Icc 0 L))
  have hA_eq' : ∀ α β : A.domain,
      ⟪(α : H), A β⟫_ℂ = quadFormTrig T hL ⟨α, hA_dom ▸ α.2⟩ ⟨β, hA_dom ▸ β.2⟩ := fun α β ↦
    (hA_eq α β).trans (quadFormTrigCutoff_eq_quadFormTrig hL hT_supp hχ _ _)
  obtain ⟨δ, hδ, hlam_iso'⟩ := hlam_iso
  obtain ⟨hξ_dom, hξ_eq⟩ := hξ_eig
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
  let c : ℂ := ((‖ξ‖⁻¹ : ℝ) : ℂ)
  let ξ₀ : H := c • ξ
  have hξ₀_norm : ‖ξ₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le),
      inv_mul_cancel₀ hξ_pos.ne']
  have hξ₀_ne : ξ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ₀_norm]; exact one_ne_zero)
  have hξ₀_eig : ∃ hξ₀ : ξ₀ ∈ A.closure.domain, A.closure ⟨ξ₀, hξ₀⟩ = (lam : ℂ) • ξ₀ := by
    refine ⟨A.closure.domain.smul_mem c hξ_dom, ?_⟩
    change A.closure (c • ⟨ξ, hξ_dom⟩) = (lam : ℂ) • (c • ξ)
    rw [LinearPMap.map_smul, hξ_eq, smul_comm]
  have hξ₀_even : IsEvenOnInterval L ξ₀ := by
    rw [isEvenOnInterval_iff]
    change evenReflectLp L (c • ξ) = c • ξ
    rw [map_smul, (isEvenOnInterval_iff L ξ).mp hξ_even]
  let εSeq : ℕ → ℝ := fun n ↦ (δ / 5) / ((n : ℝ) + 1)
  have hstep : ∀ n : ℕ, ∃ ξN : H,
      ‖ξ₀ - ξN‖ < εSeq n + Real.sqrt (εSeq n / δ) ∧
        ∀ s : ℂ, fourierIcc L ξN s = 0 → s.im = 0 := fun n ↦ by
    have hε_pos : 0 < εSeq n := div_pos (by positivity) (by positivity)
    have hε_lt : εSeq n < δ / 4 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc εSeq n ≤ (δ / 5) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hn1
        _ < δ / 4 := by linarith
    obtain ⟨η, hη_even, hη_norm, hη_dist, hη_Q⟩ :=
      exists_even_trig_approx hL hA_dom hA_eq' hA_ess hξ₀_norm hξ₀_eig hξ₀_even hε_pos
    exact finite_approx_real_zeros hL hA_dom hA_eq' hA_ess hδ hlam_min hlam_iso' hsimple
      hξ₀_ne hξ₀_eig hε_lt hη_even hη_norm hη_dist hη_Q
  choose ξN hξN_dist hξN_zeros using hstep
  have hε_tendsto : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrad_tendsto : Tendsto (fun n ↦ εSeq n + Real.sqrt (εSeq n / δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (εSeq n / δ)) atTop (𝓝 (Real.sqrt (0 / δ))) :=
      (Real.continuous_sqrt.tendsto _).comp (hε_tendsto.div_const δ)
    simpa using hε_tendsto.add h1
  have hξN_tendsto : Tendsto ξN atTop (𝓝 ξ₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hrad_tendsto
    rw [norm_sub_rev]; exact (hξN_dist n).le
  have hnot_zero_entire : ¬ ∀ z : ℂ, fourierIcc L ξ₀ z = 0 := by
    push Not; exact fourierIcc_ne_zero_of_ne_zero hL hξ₀_ne
  have hana : AnalyticOnNhd ℂ (fourierIcc L ξ₀) Set.univ :=
    fun w _ ↦ (differentiable_fourierIcc hL.le ξ₀).analyticAt w
  have hhalf_plane (S : Set ℂ) (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
      (z₀ : ℂ) (hz₀ : z₀ ∈ S) (hS_im : ∀ z ∈ S, z.im ≠ 0) :
      ∀ z ∈ S, fourierIcc L ξ₀ z ≠ 0 := by
    have hres := TauCeti.hurwitz hS_open hS_conn
      (.of_forall fun n ↦ (differentiable_fourierIcc hL.le (ξN n)).differentiableOn)
      ((tendstoLocallyUniformly_fourierIcc hL.le hξN_tendsto).tendstoLocallyUniformlyOn)
      (Filter.Frequently.of_forall fun n z hz h0 ↦ hS_im z hz (hξN_zeros n z h0))
    refine hres.resolve_right fun hall ↦ hnot_zero_entire fun z ↦ ?_
    have hev : ∀ᶠ w in 𝓝 z₀, fourierIcc L ξ₀ w = 0 :=
      Filter.eventually_of_mem (hS_open.mem_nhds hz₀) hall
    exact hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ _) (hev.filter_mono nhdsWithin_le_nhds).frequently (Set.mem_univ z)
  have hupper := hhalf_plane {z : ℂ | 0 < z.im} (isOpen_lt continuous_const Complex.continuous_im)
    (Complex.isConnected_of_upperHalfPlane subset_rfl
      (fun z (hz : 0 < z.im) ↦ hz.le)).isPreconnected
    Complex.I (by simp) (fun _ (hz : 0 < _) ↦ hz.ne')
  have hlower := hhalf_plane {z : ℂ | z.im < 0} (isOpen_lt Complex.continuous_im continuous_const)
    (Complex.isConnected_of_lowerHalfPlane subset_rfl
      (fun z (hz : z.im < 0) ↦ hz.le)).isPreconnected
    (-Complex.I) (by simp) (fun _ (hz : _ < 0) ↦ hz.ne)
  intro z hz
  have hz₀ : fourierIcc L ξ₀ z = 0 := by
    have hsmul : fourierIcc L ξ₀ z = c * fourierIcc L ξ z := by
      rw [fourierIcc_def, fourierIcc_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c ξ] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hsmul, hz, mul_zero]
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · exact absurd hz₀ (hlower z hlt)
  · exact heq
  · exact absurd hz₀ (hupper z hgt)

/-- Centered `[-L/2, L/2]` version of **Theorem 1.2** (`Araki-final-oct25.tex`,
lines 811–815): extending `ξ ∈ L²([0, L])` by `0` outside `[0, L]` and translating via `fSigma`,
every complex zero of `fourierReal (fSigma L g)` is real. As noted in Remark 4.3
(line 815), the quadratic form is defined directly from `T` on `[0, L]` rather than its even
symmetrization. -/
theorem thm_main_fSigma {L : ℝ} (hL : 0 < L)
    {T : 𝓓'((⊤ : Opens ℝ), ℝ)} (hT_supp : Distribution.dsupport T ⊆ Set.Icc 0 L)
    {χ : 𝓓((⊤ : Opens ℝ), ℝ)} (hχ : ∀ᶠ x in 𝓝ˢ (Set.Icc 0 L), χ x = 1)
    {A : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) →ₗ.[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc 0 L))}
    (hA_dom : A.domain = trigSubmodule L)
    (hA_eq : ∀ α β : A.domain,
      ⟪(α : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))), A β⟫_ℂ =
        quadFormTrigCutoff T hL χ ⟨α, hA_dom ▸ α.2⟩ ⟨β, hA_dom ▸ β.2⟩)
    (hA_ess : A.IsEssentiallySelfAdjoint)
    {lam : ℝ}
    (hlam_min : ∀ μ ∈ A.closure.spectrum, lam ≤ μ.re)
    (hlam_iso : ∃ δ > 0, ∀ μ ∈ A.closure.spectrum, μ ≠ (lam : ℂ) → lam + δ ≤ μ.re)
    (hsimple : Module.finrank ℂ (eigenspaceLinearPMap A.closure (lam : ℂ)) = 1)
    {ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hξ_ne : ξ ≠ 0)
    (hξ_eig : ∃ hξ : ξ ∈ A.closure.domain, A.closure ⟨ξ, hξ⟩ = (lam : ℂ) • ξ)
    (hξ_even : IsEvenOnInterval L ξ)
    {g : ℝ → ℂ} (hg : g =ᵐ[volume.restrict (Set.Icc 0 L)] (ξ : ℝ → ℂ)) :
    ∀ z : ℂ, fourierReal (fSigma L g) z = 0 → z.im = 0 := by
  intro z hz
  rw [fourierReal_fSigma_eq_intervalIntegral hL g z, intervalIntegral.integral_of_le hL.le,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hz
  have hcongr :
      ∫ x in Set.Icc 0 L, g x * Complex.exp (-Complex.I * z * x) = fourierIcc L ξ z := by
    rw [fourierIcc_def]; refine integral_congr_ae ?_; filter_upwards [hg] with x hx; rw [hx]
  rw [hcongr, mul_eq_zero] at hz
  exact thm_main hL hT_supp hχ hA_dom hA_eq hA_ess hlam_min hlam_iso hsimple
    hξ_ne hξ_eig hξ_even z (hz.resolve_left (Complex.exp_ne_zero _))

end MainTheorem

end Papers.arxiv_2511_23257
