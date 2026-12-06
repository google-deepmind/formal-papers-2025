module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2509_20350.CHSH
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Magic Square Game Under Noise: Optimal Value (`arXiv:2509.20350`, §4.1)

This module formalizes the noisy Magic Square game value upper bound and faulty-parity error bound
of Section 4.1 and Appendix D of Fu, Qin, Xu, and Yao (`arXiv:2509.20350`):

* `trace_kronecker_depolarizedTwoEpr_eq_noisyObs`: two-qubit depolarizing noisy-observable
  transfer (`pre-noise-to-obs-mgs`).
* `thm_mgs_winning_rate_upper_bound`: tight upper bound `(1 + ρ) / 2 + ε_tr² / (4 ρ)` on both
  the consistency pass probability and the full winning probability, with quantitative parity
  slack (`mgs-upper-bound-winning-rate`).
* `lem_mgs_faulty_bounded_error` (`prop:faultyboundederror`): bounded Frobenius norm of
  wrong-parity POVM effects.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Two-qubit depolarizing noisy-observable bridge -/

section TwoEprBridge

/-- Depolarizing eigenvalue weights for `Δ_ρ^{(16)}(Φ^{⊗ 2})` in the two-qubit Pauli basis:
`1` on the identity index `0`, and `ρ` on all 15 non-identity two-qubit Pauli operators. -/
noncomputable def msDepolWeights (ρ : ℝ) : Fin (Fintype.card (Fin 2 × Fin 2) ^ 2) → ℝ :=
  fun i => if i = StandardONB.zeroIdx then 1 else ρ

@[simp] theorem msDepolWeights_zero (ρ : ℝ) : msDepolWeights ρ StandardONB.zeroIdx = 1 := by
  simp [msDepolWeights]

theorem msDepolWeights_ne (ρ : ℝ) {i : Fin (Fintype.card (Fin 2 × Fin 2) ^ 2)}
    (hi : i ≠ StandardONB.zeroIdx) : msDepolWeights ρ i = ρ := by
  simp [msDepolWeights, hi]

/-- Each two-qubit conjugate Pauli basis element is the entrywise complex conjugate of the
corresponding two-qubit Pauli basis element. -/
theorem twoQubitPauliConjBasis_elem_eq_map_star (i : Fin (Fintype.card (Fin 2 × Fin 2) ^ 2)) :
    twoQubitPauliConjBasis.elem i = (twoQubitPauliBasis.elem i).map star := by
  have hi : i.val < 16 := by simpa [Fintype.card_prod, Fintype.card_fin] using i.isLt
  let q : Fin (Fintype.card (Fin 2) ^ 2) := ⟨i.val / 4, by simp [Fintype.card_fin]; omega⟩
  let r : Fin (Fintype.card (Fin 2) ^ 2) := ⟨i.val % 4, by simp [Fintype.card_fin]; omega⟩
  let q4 : Fin 4 := ⟨i.val / 4, by omega⟩
  let r4 : Fin 4 := ⟨i.val % 4, by omega⟩
  have hidx : i.val = q.val * Fintype.card (Fin 2) ^ 2 + r.val := by
    simp [q, r, Fintype.card_fin]; omega
  rw [twoQubitPauliConjBasis_eq, twoQubitPauliBasis_eq,
    StandardONB.kronecker_elem pauliConjBasis pauliConjBasis q r i hidx,
    StandardONB.kronecker_elem pauliBasis pauliBasis q r i hidx]
  have hq : pauliConjBasis.elem q = (pauliBasis.elem q).map star := by
    change pauliConjBasis.elem q4 = (pauliBasis.elem q4).map star
    rw [pauliConjBasis_elem, pauliBasis_elem]
  have hr : pauliConjBasis.elem r = (pauliBasis.elem r).map star := by
    change pauliConjBasis.elem r4 = (pauliBasis.elem r4).map star
    rw [pauliConjBasis_elem, pauliBasis_elem]
  rw [hq, hr]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp [kroneckerMap_apply]

/-- For Hermitian `Q` on `Fin n → Fin 2 × Fin 2`, the `twoQubitPauliConjBasis` Pauli coefficients
of `Q` equal the `twoQubitPauliBasis` Pauli coefficients of `Qᵀ`. -/
theorem twoQubitPauliConjBasis_pauliCoeff_eq_transpose {n : ℕ}
    {Q : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ}
    (x : Fin n → Fin (Fintype.card (Fin 2 × Fin 2) ^ 2)) :
    twoQubitPauliConjBasis.pauliCoeff Q x = twoQubitPauliBasis.pauliCoeff Qᵀ x := by
  rw [StandardONB.pauliCoeff_eq, StandardONB.pauliCoeff_eq]
  have hte : twoQubitPauliConjBasis.tensorElem x = (twoQubitPauliBasis.tensorElem x)ᵀ := by
    have hmap : twoQubitPauliConjBasis.tensorElem x =
        (twoQubitPauliBasis.tensorElem x).map star := by
      ext f g
      simp only [StandardONB.tensorElem_eq, tensorProd_apply, Matrix.map_apply,
        twoQubitPauliConjBasis_elem_eq_map_star, star_prod]
    rw [hmap]
    ext f g
    have hh := congrFun (congrFun (twoQubitPauliBasis.tensorElem_isHermitian x).eq g) f
    simpa [conjTranspose_apply, transpose_apply] using hh
  rw [hte]
  have htr : normTrace ((twoQubitPauliBasis.tensorElem x)ᵀ * Q) =
      normTrace (twoQubitPauliBasis.tensorElem x * Qᵀ) := by
    calc normTrace ((twoQubitPauliBasis.tensorElem x)ᵀ * Q)
        = normTrace (((twoQubitPauliBasis.tensorElem x)ᵀ * Q)ᵀ) := (normTrace_transpose _).symm
      _ = normTrace (Qᵀ * twoQubitPauliBasis.tensorElem x) := by
          rw [transpose_mul, transpose_transpose]
      _ = normTrace (twoQubitPauliBasis.tensorElem x * Qᵀ) := normTrace_mul_comm _ _
  rw [htr]

/-- Every two-qubit Pauli matrix is symmetric up to a `±1` sign, so `noisyObs` with uniform
depolarizing weights `msDepolWeights ρ` commutes with matrix transposition. -/
theorem twoQubitPauliBasis_noisyObs_transpose {n : ℕ} (ρ : ℝ)
    (Q : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ) :
    twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Qᵀ =
      (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Q)ᵀ := by
  have hpauli_tr (k : Fin 4) : ∃ s : ℝ, s ^ 2 = 1 ∧ (pauliMat k)ᵀ = (s : ℂ) • pauliMat k := by
    fin_cases k
    · exact ⟨1, by norm_num, by simp⟩
    · refine ⟨1, by norm_num, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_one, TauCeti.pauli_apply]
    · refine ⟨-1, by norm_num, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_two, TauCeti.pauli_apply]
    · refine ⟨1, by norm_num, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_three, TauCeti.pauli_apply]
  have helem_tr (i : Fin (Fintype.card (Fin 2 × Fin 2) ^ 2)) :
      ∃ s : ℝ, s ^ 2 = 1 ∧
        (twoQubitPauliBasis.elem i)ᵀ = (s : ℂ) • twoQubitPauliBasis.elem i := by
    have hi : i.val < 16 := by simpa [Fintype.card_prod, Fintype.card_fin] using i.isLt
    let q : Fin (Fintype.card (Fin 2) ^ 2) := ⟨i.val / 4, by simp [Fintype.card_fin]; omega⟩
    let r : Fin (Fintype.card (Fin 2) ^ 2) := ⟨i.val % 4, by simp [Fintype.card_fin]; omega⟩
    let q4 : Fin 4 := ⟨i.val / 4, by omega⟩
    let r4 : Fin 4 := ⟨i.val % 4, by omega⟩
    have hidx : i.val = q.val * Fintype.card (Fin 2) ^ 2 + r.val := by
      simp [q, r, Fintype.card_fin]; omega
    obtain ⟨s₁, hs₁, h1⟩ := hpauli_tr q4
    obtain ⟨s₂, hs₂, h2⟩ := hpauli_tr r4
    refine ⟨s₁ * s₂, by rw [mul_pow, hs₁, hs₂, one_mul], ?_⟩
    have he : twoQubitPauliBasis.elem i = pauliMat q4 ⊗ₖ pauliMat r4 := by
      rw [twoQubitPauliBasis_eq, StandardONB.kronecker_elem pauliBasis pauliBasis q r i hidx]
      change pauliBasis.elem q4 ⊗ₖ pauliBasis.elem r4 = pauliMat q4 ⊗ₖ pauliMat r4
      rw [pauliBasis_elem, pauliBasis_elem]
    rw [he]
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    have h1' := congrFun (congrFun h1 a₁) b₁
    have h2' := congrFun (congrFun h2 a₂) b₂
    simp only [transpose_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul] at h1' h2' ⊢
    rw [h1', h2']; push_cast; ring
  choose sElem hsElem_sq hsElem_eq using helem_tr
  rw [StandardONB.noisyObs_eq, StandardONB.noisyObs_eq, transpose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hte_tr : (twoQubitPauliBasis.tensorElem x)ᵀ =
      ((∏ t : Fin n, sElem (x t) : ℝ) : ℂ) • twoQubitPauliBasis.tensorElem x := by
    ext f g
    simp only [transpose_apply, StandardONB.tensorElem_eq, tensorProd_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    have := congrFun (congrFun (hsElem_eq (x t)) (f t)) (g t)
    simpa only [transpose_apply, Matrix.smul_apply, smul_eq_mul] using this
  have hprod_sq : (∏ t : Fin n, sElem (x t)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun t _ => hsElem_sq (x t)
  have hcoeff : twoQubitPauliBasis.pauliCoeff Qᵀ x =
      (∏ t : Fin n, sElem (x t)) * twoQubitPauliBasis.pauliCoeff Q x := by
    rw [StandardONB.pauliCoeff_eq, StandardONB.pauliCoeff_eq]
    have h1 : normTrace (twoQubitPauliBasis.tensorElem x * Qᵀ) =
        normTrace ((twoQubitPauliBasis.tensorElem x)ᵀ * Q) := by
      calc normTrace (twoQubitPauliBasis.tensorElem x * Qᵀ)
          = normTrace ((twoQubitPauliBasis.tensorElem x * Qᵀ)ᵀ) := (normTrace_transpose _).symm
        _ = normTrace (Q * (twoQubitPauliBasis.tensorElem x)ᵀ) := by
            rw [transpose_mul, transpose_transpose]
        _ = normTrace ((twoQubitPauliBasis.tensorElem x)ᵀ * Q) := normTrace_mul_comm _ _
    rw [h1, hte_tr, Matrix.smul_mul, normTrace_smul, Complex.re_ofReal_mul]
  rw [transpose_smul, hte_tr, hcoeff, smul_smul]
  congr 1
  push_cast
  have h1 : (((∏ t : Fin n, sElem (x t) : ℝ) : ℂ) ^ 2) = 1 := by
    rw [← Complex.ofReal_pow, hprod_sq, Complex.ofReal_one]
  ring_nf

/-- `depolarizedTwoEpr ρ` is Hermitian for every real `ρ`. -/
theorem depolarizedTwoEpr_isHermitian (ρ : ℝ) : (depolarizedTwoEpr ρ).IsHermitian := by
  rw [depolarizedTwoEpr_eq, depolarizingChannel_eq]
  have htwo_herm : twoEprState.IsHermitian := by
    rw [twoEprState_eq]
    exact (posSemidef_pureState _).isHermitian
  have htr_two : normTrace twoEprState = (16 : ℂ)⁻¹ := by
    rw [normTrace_eq, twoEprState_eq, trace_pureState, norm_maxEntangled, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin]
    norm_num
  rw [htr_two]
  change ((ρ : ℂ) • twoEprState + ((1 - ρ : ℝ) : ℂ) • ((16 : ℂ)⁻¹ • (1 : Matrix _ _ ℂ)))ᴴ = _
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_one, htwo_herm.eq, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    map_inv₀, map_ofNat]

/-- `depolarizedTwoEpr ρ` has trace `1` for every real `ρ`. -/
theorem trace_depolarizedTwoEpr (ρ : ℝ) : (depolarizedTwoEpr ρ).trace = 1 := by
  rw [depolarizedTwoEpr_eq, depolarizingChannel_eq, trace_add, trace_smul, trace_smul, trace_smul,
    trace_one, normTrace_eq, twoEprState_eq, trace_pureState, norm_maxEntangled, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  norm_num

/-- `depolarizedTwoEpr ρ` is a valid density matrix whenever `0 ≤ ρ ≤ 1`. -/
theorem isDensityMatrix_depolarizedTwoEpr {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsDensityMatrix (depolarizedTwoEpr ρ) := by
  refine ⟨?_, trace_depolarizedTwoEpr ρ⟩
  rw [depolarizedTwoEpr_eq, depolarizingChannel_eq]
  have htr_two : normTrace twoEprState = (16 : ℂ)⁻¹ := by
    rw [normTrace_eq, twoEprState_eq, trace_pureState, norm_maxEntangled, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hpsd_two : twoEprState.PosSemidef := by
    rw [twoEprState_eq]; exact posSemidef_pureState _
  rw [htr_two, smul_smul]
  refine (hpsd_two.smul ?_).add (PosSemidef.one.smul ?_)
  · rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨hρ0, rfl⟩
  · have h1 : (((1 - ρ : ℝ) : ℂ) * (16 : ℂ)⁻¹) = (((1 - ρ) / 16 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith, rfl⟩

/-- **Two-qubit noisy-observable transfer** (`pre-noise-to-obs-mgs`):
for Hermitian `P, Q` on `Fin n → Fin 2 × Fin 2` and `φ = (Δ_ρ^{(16)}(Φ^{⊗ 2}))^{⊗ n}`,
`Re(Tr((P ⊗ Q) φ)) = Re(Tr̄(P · Q'^T)) = Re(Tr̄(P' · Q^T))`. -/
theorem trace_kronecker_depolarizedTwoEpr_eq_noisyObs {n : ℕ} (ρ : ℝ)
    {P Q : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (((P ⊗ₖ Q) * bipartiteTensorPower n (depolarizedTwoEpr ρ)).trace).re =
      (normTrace (P * twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Qᵀ)).re ∧
    (((P ⊗ₖ Q) * bipartiteTensorPower n (depolarizedTwoEpr ρ)).trace).re =
      (normTrace (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) P * Qᵀ)).re := by
  have hQ_tr_herm : Qᵀ.IsHermitian := by
    change Qᵀᴴ = Qᵀ; ext i j
    have := congrFun (congrFun hQ.eq j) i
    simpa [conjTranspose_apply, transpose_apply] using this
  have hdiag : ∀ i j : Fin (Fintype.card (Fin 2 × Fin 2) ^ 2),
      corrMatrix (depolarizedTwoEpr ρ) twoQubitPauliBasis twoQubitPauliConjBasis i j =
        if i = j then msDepolWeights ρ i else 0 := by
    intro i j
    have hi : i.val < 16 := by simpa [Fintype.card_prod, Fintype.card_fin] using i.isLt
    have hj : j.val < 16 := by simpa [Fintype.card_prod, Fintype.card_fin] using j.isLt
    have h1 := corrMatrix_depolarizedTwoEpr ρ ⟨i.val, hi⟩ ⟨j.val, hj⟩
    refine h1.trans ?_
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      by_cases hi0 : i = StandardONB.zeroIdx
      · subst hi0
        have h0 : (⟨(StandardONB.zeroIdx (ι := Fin 2 × Fin 2)).val, hi⟩ : Fin 16) = 0 :=
          Fin.ext StandardONB.zeroIdx_val
        simp [h0, msDepolWeights]
      · have hne0 : (⟨i.val, hi⟩ : Fin 16) ≠ 0 := fun h =>
          hi0 (Fin.ext (by simpa [StandardONB.zeroIdx_val] using congrArg Fin.val h))
        simp [hne0, msDepolWeights, hi0]
    · have hne : (⟨i.val, hi⟩ : Fin 16) ≠ ⟨j.val, hj⟩ :=
        fun h => hij (Fin.ext (congrArg Fin.val h))
      simp [hij, hne]
  have htr_sum := bipartiteTensorPower_trace_eq_sum (n := n) (depolarizedTwoEpr_isHermitian ρ)
    twoQubitPauliBasis twoQubitPauliConjBasis (msDepolWeights ρ) hdiag hP hQ
  rw [htr_sum]
  constructor
  · rw [twoQubitPauliBasis.normTrace_mul_eq_sum_pauliCoeff hP
      (twoQubitPauliBasis.noisyObs_isHermitian (msDepolWeights ρ) Qᵀ)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [twoQubitPauliBasis.pauliCoeff_noisyObs, twoQubitPauliConjBasis_pauliCoeff_eq_transpose]
    ring
  · rw [twoQubitPauliBasis.normTrace_mul_eq_sum_pauliCoeff
      (twoQubitPauliBasis.noisyObs_isHermitian (msDepolWeights ρ) P) hQ_tr_herm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [twoQubitPauliBasis.pauliCoeff_noisyObs, twoQubitPauliConjBasis_pauliCoeff_eq_transpose]

/-- Marginal expectation of `M ⊗ 1` on `(Δ_ρ^{(16)}(Φ^{⊗ 2}))^{⊗ n}` equals `Re(Tr̄(M))`. -/
theorem trace_kronecker_one_depolarizedTwoEpr {n : ℕ} (ρ : ℝ)
    {M : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ} (hM : M.IsHermitian) :
    (((M ⊗ₖ (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ)) *
      bipartiteTensorPower n (depolarizedTwoEpr ρ)).trace).re = (normTrace M).re := by
  have h1 := (trace_kronecker_depolarizedTwoEpr_eq_noisyObs (n := n) ρ hM isHermitian_one).1
  rw [h1, transpose_one]
  have hnoisy1 : twoQubitPauliBasis.noisyObs (msDepolWeights ρ)
      (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ) = 1 := by
    rw [StandardONB.noisyObs_eq]
    let z0 : Fin n → Fin (Fintype.card (Fin 2 × Fin 2) ^ 2) := fun _ => StandardONB.zeroIdx
    rw [Finset.sum_eq_single z0]
    · have hwt : (∏ j, msDepolWeights ρ j ^ StandardONB.coordCount z0 j) = 1 := by
        rw [← prod_eq_prod_pow_coordCount]
        exact Finset.prod_eq_one fun _ _ => msDepolWeights_zero ρ
      have hc : twoQubitPauliBasis.pauliCoeff
          (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ) z0 = 1 := by
        rw [StandardONB.pauliCoeff_eq, twoQubitPauliBasis.tensorElem_zero, Matrix.one_mul,
          normTrace_one, Complex.one_re]
      rw [hwt, hc, one_mul, Complex.ofReal_one, one_smul, twoQubitPauliBasis.tensorElem_zero]
    · intro x _ hx
      have hc : twoQubitPauliBasis.pauliCoeff
          (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ) x = 0 := by
        rw [StandardONB.pauliCoeff_eq, ← twoQubitPauliBasis.tensorElem_zero,
          twoQubitPauliBasis.tensorElem_orthonormal x z0]
        simp [hx]
      simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hnoisy1, Matrix.mul_one]

/-- Marginal expectation of `1 ⊗ M` on `(Δ_ρ^{(16)}(Φ^{⊗ 2}))^{⊗ n}` equals `Re(Tr̄(M))`. -/
theorem trace_one_kronecker_depolarizedTwoEpr {n : ℕ} (ρ : ℝ)
    {M : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ} (hM : M.IsHermitian) :
    ((((1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ) ⊗ₖ M) *
      bipartiteTensorPower n (depolarizedTwoEpr ρ)).trace).re = (normTrace M).re := by
  have h1 := (trace_kronecker_depolarizedTwoEpr_eq_noisyObs (n := n) ρ isHermitian_one hM).2
  rw [h1]
  have hnoisy1 : twoQubitPauliBasis.noisyObs (msDepolWeights ρ)
      (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ) = 1 := by
    rw [StandardONB.noisyObs_eq]
    let z0 : Fin n → Fin (Fintype.card (Fin 2 × Fin 2) ^ 2) := fun _ => StandardONB.zeroIdx
    rw [Finset.sum_eq_single z0]
    · have hwt : (∏ j, msDepolWeights ρ j ^ StandardONB.coordCount z0 j) = 1 := by
        rw [← prod_eq_prod_pow_coordCount]
        exact Finset.prod_eq_one fun _ _ => msDepolWeights_zero ρ
      have hc : twoQubitPauliBasis.pauliCoeff
          (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ) z0 = 1 := by
        rw [StandardONB.pauliCoeff_eq, twoQubitPauliBasis.tensorElem_zero, Matrix.one_mul,
          normTrace_one, Complex.one_re]
      rw [hwt, hc, one_mul, Complex.ofReal_one, one_smul, twoQubitPauliBasis.tensorElem_zero]
    · intro x _ hx
      have hc : twoQubitPauliBasis.pauliCoeff
          (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ) x = 0 := by
        rw [StandardONB.pauliCoeff_eq, ← twoQubitPauliBasis.tensorElem_zero,
          twoQubitPauliBasis.tensorElem_orthonormal x z0]
        simp [hx]
      simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hnoisy1, Matrix.one_mul, normTrace_transpose]

end TwoEprBridge

/-! ### Magic Square observable definitions, SoS upper bound, and faulty-parity bound -/

section MagicSquareValue

variable {ι : Type*}

/-- Alice's line marginal observable `P_{x, pos}` on line `x` at position `pos`. -/
noncomputable def msLineObs [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) (pos : Fin 3) : Matrix ι ι ℂ :=
  ∑ a : Fin 3 → Bool, (boolSign (a pos) : ℂ) • (alice x).effect a

theorem msLineObs_eq [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) (pos : Fin 3) :
    msLineObs alice x pos =
      ∑ a : Fin 3 → Bool, (boolSign (a pos) : ℂ) • (alice x).effect a := by rfl

@[simp] theorem msLineObs_inl [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (i j : Fin 3) :
    msLineObs alice (Sum.inl i) j = msRowObs alice i j := by
  rw [msLineObs, msRowObs_eq]

@[simp] theorem msLineObs_inr [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (j i : Fin 3) :
    msLineObs alice (Sum.inr j) i = msColObs alice i j := by
  rw [msLineObs, msColObs_eq]

/-- Sum of Alice's valid-parity POVM effects on line `x`. -/
noncomputable def msGoodSum [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) : Matrix ι ι ℂ :=
  ∑ a : Fin 3 → Bool, if msTripleXor a = msParityTarget x then (alice x).effect a else 0

theorem msGoodSum_eq [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) :
    msGoodSum alice x =
      ∑ a : Fin 3 → Bool, if msTripleXor a = msParityTarget x then (alice x).effect a else 0 := by
  rfl

/-- Sum of Alice's invalid-parity POVM effects on line `x`. -/
noncomputable def msBadSum [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) : Matrix ι ι ℂ :=
  ∑ a : Fin 3 → Bool, if msTripleXor a = msParityTarget x then 0 else (alice x).effect a

theorem msBadSum_eq [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) :
    msBadSum alice x =
      ∑ a : Fin 3 → Bool, if msTripleXor a = msParityTarget x then 0 else (alice x).effect a := by
  rfl

/-- Alice's valid-parity restricted observable `∑_{a good} boolSign(a pos) E_a^x`. -/
noncomputable def msGoodObs [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) (pos : Fin 3) : Matrix ι ι ℂ :=
  ∑ a : Fin 3 → Bool,
    if msTripleXor a = msParityTarget x then (boolSign (a pos) : ℂ) • (alice x).effect a else 0

theorem msGoodObs_eq [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) (pos : Fin 3) :
    msGoodObs alice x pos =
      ∑ a : Fin 3 → Bool,
        if msTripleXor a = msParityTarget x then (boolSign (a pos) : ℂ) • (alice x).effect a
        else 0 := by rfl

theorem msGoodSum_add_msBadSum [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) :
    msGoodSum alice x + msBadSum alice x = 1 := by
  rw [msGoodSum, msBadSum, ← Finset.sum_add_distrib]
  calc ∑ a : Fin 3 → Bool, ((if msTripleXor a = msParityTarget x then (alice x).effect a else 0) +
          (if msTripleXor a = msParityTarget x then 0 else (alice x).effect a))
      = ∑ a : Fin 3 → Bool, (alice x).effect a :=
        Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    _ = 1 := (alice x).sum_effect

theorem msGoodSum_posSemidef [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) :
    (msGoodSum alice x).PosSemidef :=
  posSemidef_sum Finset.univ fun a _ => by
    split_ifs
    · exact (alice x).posSemidef a
    · exact PosSemidef.zero

theorem msBadSum_posSemidef [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) :
    (msBadSum alice x).PosSemidef :=
  posSemidef_sum Finset.univ fun a _ => by
    split_ifs
    · exact PosSemidef.zero
    · exact (alice x).posSemidef a

/-- Marginal 2-outcome POVM induced by a line POVM at position `pos`. -/
noncomputable def msLineMargPOVM [Fintype ι] [DecidableEq ι]
    (M : POVM (Fin 3 → Bool) ι) (pos : Fin 3) : POVM Bool ι where
  effect b := ∑ a : Fin 3 → Bool, if a pos = b then M.effect a else 0
  posSemidef b := posSemidef_sum Finset.univ fun a _ => by
    split_ifs
    · exact M.posSemidef a
    · exact PosSemidef.zero
  sum_effect := by
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
    calc ∑ a : Fin 3 → Bool, ((if a pos = true then M.effect a else 0) +
            (if a pos = false then M.effect a else 0))
        = ∑ a : Fin 3 → Bool, M.effect a :=
          Finset.sum_congr rfl fun a _ => by cases a pos <;> simp
      _ = 1 := M.sum_effect

theorem msLineObs_eq_marg_observable [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) (pos : Fin 3) :
    msLineObs alice x pos = (msLineMargPOVM (alice x) pos).observable := by
  rw [msLineObs, POVM.observable]
  change ∑ a : Fin 3 → Bool, (boolSign (a pos) : ℂ) • (alice x).effect a =
    (∑ a : Fin 3 → Bool, if a pos = false then (alice x).effect a else 0) -
    (∑ a : Fin 3 → Bool, if a pos = true then (alice x).effect a else 0)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases a pos <;> simp

theorem isObservable_msLineObs [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) (pos : Fin 3) :
    IsObservable (msLineObs alice x pos) := by
  rw [msLineObs_eq_marg_observable]
  exact POVM.isObservable_observable (msLineMargPOVM (alice x) pos)

theorem isObservable_msRowObs [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (i j : Fin 3) :
    IsObservable (msRowObs alice i j) := by
  rw [← msLineObs_inl]
  exact isObservable_msLineObs alice (Sum.inl i) j

theorem isObservable_msColObs [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (i j : Fin 3) :
    IsObservable (msColObs alice i j) := by
  rw [← msLineObs_inr]
  exact isObservable_msLineObs alice (Sum.inr j) i

theorem msGoodObs_isHermitian [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) (pos : Fin 3) :
    (msGoodObs alice x pos).IsHermitian := by
  change (∑ a : Fin 3 → Bool,
    if msTripleXor a = msParityTarget x then (boolSign (a pos) : ℂ) • (alice x).effect a else 0)ᴴ =
      _
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      ((alice x).posSemidef a).isHermitian.eq]
  · simp

/-- Helper: `0 ≤ Re(Tr̄(A B))` for any two PSD matrices `A, B`. -/
theorem normTrace_mul_nonneg_of_posSemidef [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (normTrace (A * B)).re := by
  classical
  set R := CFC.sqrt A
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR2 : R * R = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have heq : normTrace (A * B) = normTrace (R * B * R) := by
    rw [← hR2, Matrix.mul_assoc, normTrace_mul_comm R]
  rw [heq]
  have hpsd : (R * B * R).PosSemidef := by
    simpa only [hR_psd.isHermitian.eq] using hB.mul_mul_conjTranspose_same R
  exact normTrace_re_nonneg_of_posSemidef hpsd

/-- Helper: if `0 ≤ M ≤ 1`, then `‖M‖_2² = Re(Tr̄(M²)) ≤ Re(Tr̄(M))`. -/
theorem normFrob_sq_le_normTrace_of_posSemidef_le_one [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    normFrob M ^ 2 ≤ (normTrace M).re := by
  rw [normFrob_sq, hsInner_eq, hM0.isHermitian.eq]
  have hnn := normTrace_mul_nonneg_of_posSemidef hM0 hM1
  rw [mul_sub, Matrix.mul_one, normTrace_sub, Complex.sub_re] at hnn
  linarith

/-- Key PSD bound: `‖msGoodObs alice x pos‖_2² ≤ Re(Tr̄(msGoodSum alice x))`. -/
theorem msGoodObs_normFrob_sq_le [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (x : MSLine) (pos : Fin 3) :
    normFrob (msGoodObs alice x pos) ^ 2 ≤ (normTrace (msGoodSum alice x)).re := by
  set E_p : Matrix ι ι ℂ := ∑ a : Fin 3 → Bool,
    if msTripleXor a = msParityTarget x ∧ a pos = false then (alice x).effect a else 0
  set E_m : Matrix ι ι ℂ := ∑ a : Fin 3 → Bool,
    if msTripleXor a = msParityTarget x ∧ a pos = true then (alice x).effect a else 0
  have hEp0 : E_p.PosSemidef := posSemidef_sum Finset.univ fun a _ => by
    split_ifs
    · exact (alice x).posSemidef a
    · exact PosSemidef.zero
  have hEm0 : E_m.PosSemidef := posSemidef_sum Finset.univ fun a _ => by
    split_ifs
    · exact (alice x).posSemidef a
    · exact PosSemidef.zero
  have hsum_good : E_p + E_m = msGoodSum alice x := by
    rw [msGoodSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp : msTripleXor a = msParityTarget x
    · cases a pos <;> simp [hp]
    · simp [hp]
  have hdiff_good : E_p - E_m = msGoodObs alice x pos := by
    rw [msGoodObs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp : msTripleXor a = msParityTarget x
    · cases a pos <;> simp [hp]
    · simp [hp]
  have hEp1 : (1 - E_p).PosSemidef := by
    have : 1 - E_p = E_m + msBadSum alice x := by
      have := msGoodSum_add_msBadSum alice x
      rw [← hsum_good] at this; rw [← this]; abel
    rw [this]; exact hEm0.add (msBadSum_posSemidef alice x)
  have hEm1 : (1 - E_m).PosSemidef := by
    have : 1 - E_m = E_p + msBadSum alice x := by
      have := msGoodSum_add_msBadSum alice x
      rw [← hsum_good] at this; rw [← this]; abel
    rw [this]; exact hEp0.add (msBadSum_posSemidef alice x)
  have hp_sq := normFrob_sq_le_normTrace_of_posSemidef_le_one hEp0 hEp1
  have hm_sq := normFrob_sq_le_normTrace_of_posSemidef_le_one hEm0 hEm1
  have hcross := normTrace_mul_nonneg_of_posSemidef hEp0 hEm0
  rw [← hdiff_good, ← hsum_good, normTrace_add, Complex.add_re, normFrob_sub_sq, hsInner_eq,
    hEp0.isHermitian.eq]
  linarith

/-- Core SoS identity for a single Magic Square cell correlation. -/
theorem ms_sos_identity [Fintype ι] {ρ : ℝ} (hρ : 0 < ρ)
    {P X : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    ρ - (normTrace (P * X)).re =
      (ρ / 2) * normFrob (P - ((ρ⁻¹ : ℝ) : ℂ) • X) ^ 2 +
      (ρ / 2) * (1 - normFrob P ^ 2) +
      (1 / (2 * ρ)) * (ρ ^ 2 - normFrob X ^ 2) := by
  classical
  have hPX : (hsInner P (((ρ⁻¹ : ℝ) : ℂ) • X)).re = ρ⁻¹ * (normTrace (P * X)).re := by
    rw [hsInner_eq, hP.eq, Matrix.mul_smul, normTrace_smul, Complex.re_ofReal_mul]
  rw [normFrob_sub_sq, normFrob_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hρ), mul_pow, hPX]
  field_simp [hρ.ne']
  ring

/-- Per-cell consistency pass probability in terms of `Re(Tr((P ⊗ Q) φ))`. -/
theorem ms_cell_cons_prob_eq {n : ℕ}
    (φ : Matrix ((Fin n → Fin 2 × Fin 2) × (Fin n → Fin 2 × Fin 2))
      ((Fin n → Fin 2 × Fin 2) × (Fin n → Fin 2 × Fin 2)) ℂ)
    (hφ_tr : φ.trace = 1)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (bob : MSCell → POVM Bool (Fin n → Fin 2 × Fin 2)) (x : MSLine) (pos : Fin 3) :
    (∑ a : Fin 3 → Bool, ∑ b : Bool,
      if a pos = b then
        (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re
      else 0) =
      (1 + (((msLineObs alice x pos ⊗ₖ
        (bob (msLineCell x pos)).observable) * φ).trace).re) / 2 := by
  set F0 := (bob (msLineCell x pos)).effect false
  set F1 := (bob (msLineCell x pos)).effect true
  have hFsum : F0 + F1 = 1 := by
    simpa [F0, F1, Fintype.sum_bool, add_comm] using (bob (msLineCell x pos)).sum_effect
  have hF0 : F0 = ((2 : ℂ)⁻¹) • (1 + (bob (msLineCell x pos)).observable) := by
    rw [POVM.observable]; change F0 = ((2 : ℂ)⁻¹) • (1 + (F0 - F1))
    rw [← hFsum]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hF1 : F1 = ((2 : ℂ)⁻¹) • (1 - (bob (msLineCell x pos)).observable) := by
    rw [POVM.observable]; change F1 = ((2 : ℂ)⁻¹) • (1 - (F0 - F1))
    rw [← hFsum]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hterm (a : Fin 3 → Bool) :
      (∑ b : Bool, if a pos = b then
        (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re else 0) =
      ((((alice x).effect a ⊗ₖ (1 : Matrix _ _ ℂ)) * φ).trace.re +
        ((((boolSign (a pos) : ℂ) • (alice x).effect a) ⊗ₖ
          (bob (msLineCell x pos)).observable) * φ).trace.re) / 2 := by
    rw [Fintype.sum_bool]
    cases h : a pos
    · simp only [Bool.false_eq_true, ite_false, ite_true, zero_add, boolSign_false,
        Complex.ofReal_one, one_smul]
      have hmat : (alice x).effect a ⊗ₖ F0 = ((2 : ℂ)⁻¹) •
          ((alice x).effect a ⊗ₖ 1 +
            (alice x).effect a ⊗ₖ (bob (msLineCell x pos)).observable) := by
        rw [hF0]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]; ring
      change (((alice x).effect a ⊗ₖ F0) * φ).trace.re = _
      rw [hmat, Matrix.smul_mul, add_mul, trace_smul, trace_add, smul_eq_mul,
        show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re]
      ring
    · simp only [ite_true, Bool.true_eq_false, ite_false, add_zero, boolSign_true,
        Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
      have hmat : (alice x).effect a ⊗ₖ F1 = ((2 : ℂ)⁻¹) •
          ((alice x).effect a ⊗ₖ 1 +
            (-(alice x).effect a) ⊗ₖ (bob (msLineCell x pos)).observable) := by
        rw [hF1]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]; ring
      change (((alice x).effect a ⊗ₖ F1) * φ).trace.re = _
      rw [hmat, Matrix.smul_mul, add_mul, trace_smul, trace_add, smul_eq_mul,
        show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re]
      ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  congr 1; congr 1
  · have hsum : ∑ a : Fin 3 → Bool,
        ((alice x).effect a ⊗ₖ
          (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ)) =
        (∑ a : Fin 3 → Bool, (alice x).effect a) ⊗ₖ
          (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ) := by
      ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply, Finset.sum_mul]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hsum, (alice x).sum_effect,
      one_kronecker_one, Matrix.one_mul, hφ_tr, Complex.one_re]
  · have hsum : ∑ a : Fin 3 → Bool,
        (((boolSign (a pos) : ℂ) • (alice x).effect a) ⊗ₖ (bob (msLineCell x pos)).observable) =
        msLineObs alice x pos ⊗ₖ (bob (msLineCell x pos)).observable := by
      rw [msLineObs]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply, Finset.sum_mul]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hsum]

/-- Helper: per-cell full win probability in terms of `msGoodSum` and `msGoodObs`. -/
private theorem ms_cell_win_prob_eq {n : ℕ} (ρ : ℝ)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (bob : MSCell → POVM Bool (Fin n → Fin 2 × Fin 2)) (x : MSLine) (pos : Fin 3) :
    let φ := bipartiteTensorPower n (depolarizedTwoEpr ρ)
    (∑ a : Fin 3 → Bool, ∑ b : Bool,
      if msTripleXor a = msParityTarget x ∧ a pos = b then
        (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re
      else 0) =
      ((normTrace (msGoodSum alice x)).re +
        (((msGoodObs alice x pos ⊗ₖ (bob (msLineCell x pos)).observable) * φ).trace).re) / 2 := by
  intro φ
  set F0 := (bob (msLineCell x pos)).effect false
  set F1 := (bob (msLineCell x pos)).effect true
  have hFsum : F0 + F1 = 1 := by
    simpa [F0, F1, Fintype.sum_bool, add_comm] using (bob (msLineCell x pos)).sum_effect
  have hF0 : F0 = ((2 : ℂ)⁻¹) • (1 + (bob (msLineCell x pos)).observable) := by
    rw [POVM.observable]; change F0 = ((2 : ℂ)⁻¹) • (1 + (F0 - F1))
    rw [← hFsum]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hF1 : F1 = ((2 : ℂ)⁻¹) • (1 - (bob (msLineCell x pos)).observable) := by
    rw [POVM.observable]; change F1 = ((2 : ℂ)⁻¹) • (1 - (F0 - F1))
    rw [← hFsum]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hterm (a : Fin 3 → Bool) :
      (∑ b : Bool, if msTripleXor a = msParityTarget x ∧ a pos = b then
        (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re else 0) =
      (if msTripleXor a = msParityTarget x then
        ((((alice x).effect a ⊗ₖ (1 : Matrix _ _ ℂ)) * φ).trace.re +
          ((((boolSign (a pos) : ℂ) • (alice x).effect a) ⊗ₖ
            (bob (msLineCell x pos)).observable) * φ).trace.re) / 2
      else 0) := by
    by_cases hp : msTripleXor a = msParityTarget x
    · simp only [hp, true_and, ite_true, Fintype.sum_bool]
      cases h : a pos
      · simp only [Bool.false_eq_true, ite_false, ite_true, zero_add, boolSign_false,
          Complex.ofReal_one, one_smul]
        have hmat : (alice x).effect a ⊗ₖ F0 = ((2 : ℂ)⁻¹) •
            ((alice x).effect a ⊗ₖ 1 +
              (alice x).effect a ⊗ₖ (bob (msLineCell x pos)).observable) := by
          rw [hF0]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]; ring
        change (((alice x).effect a ⊗ₖ F0) * φ).trace.re = _
        rw [hmat, Matrix.smul_mul, add_mul, trace_smul, trace_add, smul_eq_mul,
          show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re]
        ring
      · simp only [ite_true, Bool.true_eq_false, ite_false, add_zero, boolSign_true,
          Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
        have hmat : (alice x).effect a ⊗ₖ F1 = ((2 : ℂ)⁻¹) •
            ((alice x).effect a ⊗ₖ 1 +
              (-(alice x).effect a) ⊗ₖ (bob (msLineCell x pos)).observable) := by
          rw [hF1]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]; ring
        change (((alice x).effect a ⊗ₖ F1) * φ).trace.re = _
        rw [hmat, Matrix.smul_mul, add_mul, trace_smul, trace_add, smul_eq_mul,
          show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re]
        ring
    · simp [hp]
  simp_rw [hterm]
  have hsplit : (∑ a : Fin 3 → Bool,
      if msTripleXor a = msParityTarget x then
        ((((alice x).effect a ⊗ₖ (1 : Matrix _ _ ℂ)) * φ).trace.re +
          ((((boolSign (a pos) : ℂ) • (alice x).effect a) ⊗ₖ
            (bob (msLineCell x pos)).observable) * φ).trace.re) / 2
      else 0) =
      ((∑ a : Fin 3 → Bool,
        (((if msTripleXor a = msParityTarget x then (alice x).effect a else 0) ⊗ₖ
          (1 : Matrix _ _ ℂ)) * φ).trace.re) +
       (∑ a : Fin 3 → Bool,
        (((if msTripleXor a = msParityTarget x then
            (boolSign (a pos) : ℂ) • (alice x).effect a else 0) ⊗ₖ
          (bob (msLineCell x pos)).observable) * φ).trace.re)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rfl
    · simp
  rw [hsplit]
  congr 1; congr 1
  · have hsum : ∑ a : Fin 3 → Bool,
        ((if msTripleXor a = msParityTarget x then (alice x).effect a else 0) ⊗ₖ
          (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ)) =
        msGoodSum alice x ⊗ₖ (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ) := by
      rw [msGoodSum]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply, Finset.sum_mul]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hsum]
    exact trace_kronecker_one_depolarizedTwoEpr ρ (msGoodSum_posSemidef alice x).isHermitian
  · have hsum : ∑ a : Fin 3 → Bool,
        ((if msTripleXor a = msParityTarget x then
            (boolSign (a pos) : ℂ) • (alice x).effect a else 0) ⊗ₖ
          (bob (msLineCell x pos)).observable) =
        msGoodObs alice x pos ⊗ₖ (bob (msLineCell x pos)).observable := by
      rw [msGoodObs]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply, Finset.sum_mul]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hsum]

/-- Trace of `bipartiteTensorPower n (depolarizedTwoEpr ρ)` is `1`. -/
theorem trace_bipartiteTensorPower_depolarizedTwoEpr (n : ℕ) (ρ : ℝ) :
    (bipartiteTensorPower n (depolarizedTwoEpr ρ)).trace = 1 := by
  have h1 := trace_kronecker_tensorProd_bipartiteTensorPower
    (fun _ : Fin n => (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (fun _ : Fin n => (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (depolarizedTwoEpr ρ)
  simp only [tensorProd_one, one_kronecker_one, Matrix.one_mul, trace_depolarizedTwoEpr,
    Finset.prod_const_one] at h1
  exact h1

/-- Per-cell consistency upper bound `(1 + ρ)/2 + ε_tr² / (4 ρ)`. -/
theorem ms_cell_cons_le {n : ℕ} {ρ ε_tr : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (bob : MSCell → POVM Bool (Fin n → Fin 2 × Fin 2))
    (htr : msTraceError alice bob ≤ ε_tr) (x : MSLine) (pos : Fin 3) :
    let φ := bipartiteTensorPower n (depolarizedTwoEpr ρ)
    (∑ a : Fin 3 → Bool, ∑ b : Bool,
      if a pos = b then
        (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re
      else 0) ≤ (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) := by
  intro φ
  rw [ms_cell_cons_prob_eq φ (trace_bipartiteTensorPower_depolarizedTwoEpr n ρ)]
  set P := msLineObs alice x pos
  set Q := (bob (msLineCell x pos)).observable
  have hP : IsObservable P := isObservable_msLineObs alice x pos
  have hQ : IsObservable Q := POVM.isObservable_observable (bob (msLineCell x pos))
  have hbr := (trace_kronecker_depolarizedTwoEpr_eq_noisyObs (n := n) ρ hP.isHermitian
    hQ.isHermitian).1
  rw [hbr]
  set Q' := twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Qᵀ
  have htrQ : |(normTrace Qᵀ).re| ≤ ε_tr := by
    rw [normTrace_transpose]
    have hle := (msTraceError_le_iff alice bob ε_tr).mp htr
    exact (hle (msLineCell x pos).1 (msLineCell x pos).2).2
  have hQ'_sq : normFrob Q' ^ 2 ≤ ρ ^ 2 + ε_tr ^ 2 :=
    normFrob_noisyObs_sq_le twoQubitPauliBasis (msDepolWeights ρ) hρ.le hρ1.le
      (msDepolWeights_zero ρ)
      (fun i hi => by rw [msDepolWeights_ne ρ hi, abs_of_pos hρ]) hQ.transpose htrQ
  have hP_sq : normFrob P ^ 2 ≤ 1 := by
    have := hP.normFrob_le_one; nlinarith [normFrob_nonneg P]
  have hsos := ms_sos_identity hρ hP.isHermitian (X := Q')
  have h1 : 0 ≤ (ρ / 2) * normFrob (P - ((ρ⁻¹ : ℝ) : ℂ) • Q') ^ 2 := by positivity
  have h2 : 0 ≤ (ρ / 2) * (1 - normFrob P ^ 2) := mul_nonneg (by positivity) (by linarith)
  have h3 : -(ε_tr ^ 2 / (2 * ρ)) ≤ (1 / (2 * ρ)) * (ρ ^ 2 - normFrob Q' ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left (by linarith : -(ε_tr ^ 2) ≤ ρ ^ 2 - normFrob Q' ^ 2)
      (by positivity : 0 ≤ 1 / (2 * ρ))
    have hl : (1 / (2 * ρ)) * (-(ε_tr ^ 2)) = -(ε_tr ^ 2 / (2 * ρ)) := by ring
    linarith
  have h4 : (normTrace (P * Q')).re ≤ ρ + ε_tr ^ 2 / (2 * ρ) := by linarith
  have h5 : (1 + (ρ + ε_tr ^ 2 / (2 * ρ))) / 2 = (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) := by ring
  linarith

/-- Helper: per-cell full win upper bound with explicit parity deficit
`(1 + ρ)/2 + ε_tr² / (4 ρ) - ((2 + ρ)/4) * (1 - Re(Tr̄(msGoodSum)))`. -/
private theorem ms_cell_win_le {n : ℕ} {ρ ε_tr : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (bob : MSCell → POVM Bool (Fin n → Fin 2 × Fin 2))
    (htr : msTraceError alice bob ≤ ε_tr) (x : MSLine) (pos : Fin 3) :
    let φ := bipartiteTensorPower n (depolarizedTwoEpr ρ)
    (∑ a : Fin 3 → Bool, ∑ b : Bool,
      if msTripleXor a = msParityTarget x ∧ a pos = b then
        (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re
      else 0) ≤
      (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) -
        ((2 + ρ) / 4) * (1 - (normTrace (msGoodSum alice x)).re) := by
  intro φ
  rw [ms_cell_win_prob_eq ρ alice bob x pos]
  set Pg := msGoodObs alice x pos
  set Q := (bob (msLineCell x pos)).observable
  have hPg_herm : Pg.IsHermitian := msGoodObs_isHermitian alice x pos
  have hQ : IsObservable Q := POVM.isObservable_observable (bob (msLineCell x pos))
  have hbr := (trace_kronecker_depolarizedTwoEpr_eq_noisyObs (n := n) ρ hPg_herm hQ.isHermitian).1
  rw [hbr]
  set Q' := twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Qᵀ
  have htrQ : |(normTrace Qᵀ).re| ≤ ε_tr := by
    rw [normTrace_transpose]
    have hle := (msTraceError_le_iff alice bob ε_tr).mp htr
    exact (hle (msLineCell x pos).1 (msLineCell x pos).2).2
  have hQ'_sq : normFrob Q' ^ 2 ≤ ρ ^ 2 + ε_tr ^ 2 :=
    normFrob_noisyObs_sq_le twoQubitPauliBasis (msDepolWeights ρ) hρ.le hρ1.le
      (msDepolWeights_zero ρ)
      (fun i hi => by rw [msDepolWeights_ne ρ hi, abs_of_pos hρ]) hQ.transpose htrQ
  have hPg_sq : normFrob Pg ^ 2 ≤ (normTrace (msGoodSum alice x)).re :=
    msGoodObs_normFrob_sq_le alice x pos
  have hsos := ms_sos_identity hρ hPg_herm (X := Q')
  have h1 : 0 ≤ (ρ / 2) * normFrob (Pg - ((ρ⁻¹ : ℝ) : ℂ) • Q') ^ 2 := by positivity
  have h2 : (ρ / 2) * (1 - (normTrace (msGoodSum alice x)).re) ≤
      (ρ / 2) * (1 - normFrob Pg ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : -(ε_tr ^ 2 / (2 * ρ)) ≤ (1 / (2 * ρ)) * (ρ ^ 2 - normFrob Q' ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left (by linarith : -(ε_tr ^ 2) ≤ ρ ^ 2 - normFrob Q' ^ 2)
      (by positivity : 0 ≤ 1 / (2 * ρ))
    have hl : (1 / (2 * ρ)) * (-(ε_tr ^ 2)) = -(ε_tr ^ 2 / (2 * ρ)) := by ring
    linarith
  have h4 : (normTrace (Pg * Q')).re ≤
      ρ + ε_tr ^ 2 / (2 * ρ) - (ρ / 2) * (1 - (normTrace (msGoodSum alice x)).re) := by linarith
  have h5 : ((normTrace (msGoodSum alice x)).re +
      (ρ + ε_tr ^ 2 / (2 * ρ) - (ρ / 2) * (1 - (normTrace (msGoodSum alice x)).re))) / 2 =
      (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) -
        ((2 + ρ) / 4) * (1 - (normTrace (msGoodSum alice x)).re) := by ring
  linarith

/-- Parity pass probability on `(Δ_ρ^{(16)}(Φ^{⊗ 2}))^{⊗ n}` equals the average normalized trace
of `msGoodSum alice x` over all six lines `x`. -/
theorem msParityPassProb_depolarizedTwoEpr_eq {n : ℕ} (ρ : ℝ)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2)) :
    msParityPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice =
      (1 / 6 : ℝ) * ∑ x : MSLine, (normTrace (msGoodSum alice x)).re := by
  rw [msParityPassProb_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : (∑ a : Fin 3 → Bool,
      if msTripleXor a = msParityTarget x then
        (((alice x).effect a ⊗ₖ (1 : Matrix _ _ ℂ)) *
          bipartiteTensorPower n (depolarizedTwoEpr ρ)).trace.re else 0) =
      ∑ a : Fin 3 → Bool,
        (((if msTripleXor a = msParityTarget x then (alice x).effect a else 0) ⊗ₖ
          (1 : Matrix _ _ ℂ)) * bipartiteTensorPower n (depolarizedTwoEpr ρ)).trace.re :=
    Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [h1]
  have hsum : ∑ a : Fin 3 → Bool,
      ((if msTripleXor a = msParityTarget x then (alice x).effect a else 0) ⊗ₖ
        (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ)) =
      msGoodSum alice x ⊗ₖ (1 : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ) := by
    rw [msGoodSum]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply, Finset.sum_mul]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hsum]
  exact trace_kronecker_one_depolarizedTwoEpr ρ (msGoodSum_posSemidef alice x).isHermitian

/-- **Magic Square winning rate upper bound** (`mgs-upper-bound-winning-rate`, Theorem IV.1):
on `(Δ_ρ^{(16)}(Φ^{⊗ 2}))^{⊗ n}` with `0 < ρ < 1` and `msTraceError alice bob ≤ ε_tr`,
1. `msConsistencyPassProb ≤ (1 + ρ) / 2 + ε_tr² / (4 ρ)`;
2. `msWinProb ≤ (1 + ρ) / 2 + ε_tr² / (4 ρ) - ((2 + ρ) / 4) (1 - msParityPassProb)`;
3. `msWinProb ≤ (1 + ρ) / 2 + ε_tr² / (4 ρ)`;
4. `msWinProb ≤ msConsistencyPassProb`. -/
theorem thm_mgs_winning_rate_upper_bound {n : ℕ} {ρ ε_tr : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (bob : MSCell → POVM Bool (Fin n → Fin 2 × Fin 2))
    (htr : msTraceError alice bob ≤ ε_tr) :
    let φ := bipartiteTensorPower n (depolarizedTwoEpr ρ)
    msConsistencyPassProb φ alice bob ≤ (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) ∧
    msWinProb φ alice bob ≤
      (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) - ((2 + ρ) / 4) * (1 - msParityPassProb φ alice) ∧
    msWinProb φ alice bob ≤ (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) ∧
    msWinProb φ alice bob ≤ msConsistencyPassProb φ alice bob := by
  intro φ
  have hcons : msConsistencyPassProb φ alice bob ≤ (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) := by
    rw [msConsistencyPassProb_eq]
    have hsum : ∑ x : MSLine, ∑ pos : Fin 3, ∑ a : Fin 3 → Bool, ∑ b : Bool,
        (if a pos = b then
          (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re else 0) ≤
        ∑ _x : MSLine, ∑ _pos : Fin 3, ((1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ)) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun pos _ =>
        ms_cell_cons_le hρ hρ1 alice bob htr x pos
    have hc : (∑ _x : MSLine, ∑ _pos : Fin 3, ((1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ))) =
        18 * ((1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ)) := by
      simp [Finset.sum_const, Fintype.card_sum, Fintype.card_fin]; ring
    linarith
  have hwin_par : msWinProb φ alice bob ≤
      (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) - ((2 + ρ) / 4) * (1 - msParityPassProb φ alice) := by
    rw [msWinProb_eq, msParityPassProb_depolarizedTwoEpr_eq]
    have hsum : ∑ x : MSLine, ∑ pos : Fin 3, ∑ a : Fin 3 → Bool, ∑ b : Bool,
        (if msTripleXor a = msParityTarget x ∧ a pos = b then
          (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re else 0) ≤
        ∑ x : MSLine, ∑ _pos : Fin 3,
          ((1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) -
            ((2 + ρ) / 4) * (1 - (normTrace (msGoodSum alice x)).re)) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun pos _ =>
        ms_cell_win_le hρ hρ1 alice bob htr x pos
    have hrhs : ∑ x : MSLine, ∑ _pos : Fin 3,
        ((1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) -
          ((2 + ρ) / 4) * (1 - (normTrace (msGoodSum alice x)).re)) =
        18 * ((1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) -
          ((2 + ρ) / 4) * (1 -
            (1 / 6 : ℝ) * ∑ x : MSLine, (normTrace (msGoodSum alice x)).re)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Fintype.card_sum]
      push_cast; ring
    linarith
  have hpar_le1 : msParityPassProb φ alice ≤ 1 := by
    rw [msParityPassProb_depolarizedTwoEpr_eq]
    have hle1 : ∀ x : MSLine, (normTrace (msGoodSum alice x)).re ≤ 1 := fun x => by
      have hnn := normTrace_re_nonneg_of_posSemidef (msBadSum_posSemidef alice x)
      have hsum := congrArg (fun M => (normTrace M).re) (msGoodSum_add_msBadSum alice x)
      rw [normTrace_add, Complex.add_re, normTrace_one, Complex.one_re] at hsum
      linarith
    have hsum : ∑ x : MSLine, (normTrace (msGoodSum alice x)).re ≤ ∑ _x : MSLine, (1 : ℝ) :=
      Finset.sum_le_sum fun x _ => hle1 x
    have hc : ∑ _x : MSLine, (1 : ℝ) = 6 := by simp [Fintype.card_sum, Fintype.card_fin]
    linarith
  have hwin_le : msWinProb φ alice bob ≤ (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) := by
    have : 0 ≤ ((2 + ρ) / 4) * (1 - msParityPassProb φ alice) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hwin_le_cons : msWinProb φ alice bob ≤ msConsistencyPassProb φ alice bob := by
    rw [msWinProb_eq, msConsistencyPassProb_eq]
    have hφ_psd : φ.PosSemidef :=
      (isDensityMatrix_bipartiteTensorPower
        (isDensityMatrix_depolarizedTwoEpr hρ.le hρ1.le)).posSemidef
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun pos _ =>
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_) (by norm_num)
    by_cases hab : a pos = b
    · by_cases hp : msTripleXor a = msParityTarget x
      · simp [hab, hp]
      · simp only [hp, false_and, ite_false, hab, ite_true]
        have hkron : ((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b).PosSemidef :=
          ((alice x).posSemidef a).kronecker ((bob (msLineCell x pos)).posSemidef b)
        have hnn := normTrace_mul_nonneg_of_posSemidef hkron hφ_psd
        rw [normTrace_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          Complex.re_ofReal_mul] at hnn
        have hcard : (0 : ℝ) < (Fintype.card
            ((Fin n → Fin 2 × Fin 2) × (Fin n → Fin 2 × Fin 2)) : ℝ)⁻¹ :=
          inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
        exact nonneg_of_mul_nonneg_right hnn hcard
    · simp [hab]
  exact ⟨hcons, hwin_par, hwin_le, hwin_le_cons⟩

/-- **Faulty-parity bounded error** (`prop:faultyboundederror`, Appendix D):
if `msParityPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice ≥ 1 - δ` (`0 ≤ δ`),
then for every line `x`, `‖msBadSum alice x‖_2 ≤ √(6 δ)`, `‖msGoodSum alice x - 1‖_2 ≤ √(6 δ)`,
and every wrong-parity effect `E_a^x` has `‖E_a^x‖_2 ≤ √(6 δ)`. -/
theorem lem_mgs_faulty_bounded_error {n : ℕ} {ρ δ : ℝ}
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (hpar : 1 - δ ≤ msParityPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice)
    (x : MSLine) :
    normFrob (msBadSum alice x) ≤ Real.sqrt (6 * δ) ∧
    normFrob (msGoodSum alice x - 1) ≤ Real.sqrt (6 * δ) ∧
    (∀ a : Fin 3 → Bool, msTripleXor a ≠ msParityTarget x →
      normFrob ((alice x).effect a) ≤ Real.sqrt (6 * δ)) := by
  rw [msParityPassProb_depolarizedTwoEpr_eq] at hpar
  have hbad_tr (y : MSLine) :
      (normTrace (msBadSum alice y)).re = 1 - (normTrace (msGoodSum alice y)).re := by
    have h := congrArg (fun M => (normTrace M).re) (msGoodSum_add_msBadSum alice y)
    rw [normTrace_add, Complex.add_re, normTrace_one, Complex.one_re] at h
    linarith
  have hsum_bad : ∑ y : MSLine, (normTrace (msBadSum alice y)).re ≤ 6 * δ := by
    simp_rw [hbad_tr, Finset.sum_sub_distrib]
    have hc : ∑ _y : MSLine, (1 : ℝ) = 6 := by simp [Fintype.card_sum, Fintype.card_fin]
    linarith
  have hx_tr : (normTrace (msBadSum alice x)).re ≤ 6 * δ :=
    (Finset.single_le_sum (f := fun y => (normTrace (msBadSum alice y)).re)
      (fun y _ => normTrace_re_nonneg_of_posSemidef (msBadSum_posSemidef alice y))
      (Finset.mem_univ x)).trans hsum_bad
  have hbad1 : (1 - msBadSum alice x).PosSemidef := by
    have : 1 - msBadSum alice x = msGoodSum alice x := by
      rw [← msGoodSum_add_msBadSum alice x]; abel
    rw [this]; exact msGoodSum_posSemidef alice x
  have hbad_sq : normFrob (msBadSum alice x) ^ 2 ≤ 6 * δ :=
    (normFrob_sq_le_normTrace_of_posSemidef_le_one (msBadSum_posSemidef alice x) hbad1).trans hx_tr
  have hbad_le : normFrob (msBadSum alice x) ≤ Real.sqrt (6 * δ) :=
    Real.le_sqrt_of_sq_le hbad_sq
  have hgood_sub : msGoodSum alice x - 1 = -(msBadSum alice x) := by
    rw [← msGoodSum_add_msBadSum alice x]; abel
  refine ⟨hbad_le, by rw [hgood_sub, normFrob_neg]; exact hbad_le, fun a ha => ?_⟩
  have ha_sub : (msBadSum alice x - (alice x).effect a).PosSemidef := by
    have heq : msBadSum alice x - (alice x).effect a =
        ∑ b ∈ Finset.univ.erase a,
          if msTripleXor b = msParityTarget x then 0 else (alice x).effect b := by
      rw [msBadSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp [ha]
    rw [heq]
    exact posSemidef_sum _ fun b _ => by
      split_ifs
      · exact PosSemidef.zero
      · exact (alice x).posSemidef b
  have hle : normFrob ((alice x).effect a) ≤ normFrob (msBadSum alice x) := by
    have heq : msBadSum alice x = (alice x).effect a + (msBadSum alice x - (alice x).effect a) := by
      abel
    rw [heq]
    exact normFrob_le_normFrob_add_of_posSemidef ((alice x).posSemidef a) ha_sub
  exact hle.trans hbad_le

end MagicSquareValue

end Papers.arxiv_2509_20350
