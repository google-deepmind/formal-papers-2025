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

public import Papers.arxiv_2509_20350.CHSHSelfTest
public import Papers.arxiv_2509_20350.MagicSquareAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Magic Square Observable Localization (`arXiv:2509.20350`, §4.1)

This module proves canonical-table properties, single-observable localization
(`lem_mgs_single_observable_localization`, `lem:ms-single-observable-localization`), and
common-register concentration (`lem_mgs_common_register`, `lem:ms-common-register`) for noisy
Magic Square strategies in Section 4.1 of Fu, Qin, Xu, and Yao (`arXiv:2509.20350`).
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Canonical table properties and spectral trace rounding -/

section MagicSquareLocalizationHelpers


/-- Every entry of `msCanonicalTable` is symmetric (`(P⋆_{i,j})ᵀ = P⋆_{i,j}`). -/
theorem msCanonicalTable_transpose (i j : Fin 3) :
    (msCanonicalTable i j)ᵀ = msCanonicalTable i j := by
  have hX : pauliX₂ᵀ = pauliX₂ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX₂_eq, TauCeti.pauli_apply]
  have hY : pauliY₂ᵀ = -pauliY₂ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY₂_eq, TauCeti.pauli_apply]
  have hZ : pauliZ₂ᵀ = pauliZ₂ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ₂_eq, TauCeti.pauli_apply]
  have hkt (A B : Matrix (Fin 2) (Fin 2) ℂ) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; rfl
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, msCanonicalTable_00, msCanonicalTable_01,
      msCanonicalTable_02, msCanonicalTable_10, msCanonicalTable_11, msCanonicalTable_12,
      msCanonicalTable_20, msCanonicalTable_21, msCanonicalTable_22, hkt, transpose_one, hX, hY, hZ]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp [kroneckerMap_apply]

/-- Every entry of `msCanonicalTable` is a `4 × 4` traceless binary observable. -/
theorem msCanonicalTable_isTracelessBinary (i j : Fin 3) :
    IsTracelessBinary (msCanonicalTable i j) := by
  have hX_h : pauliX₂.IsHermitian := by rw [pauliX₂_eq]; exact TauCeti.isHermitian_pauli _
  have hY_h : pauliY₂.IsHermitian := by rw [pauliY₂_eq]; exact TauCeti.isHermitian_pauli _
  have hZ_h : pauliZ₂.IsHermitian := by rw [pauliZ₂_eq]; exact TauCeti.isHermitian_pauli _
  have hX_sq : pauliX₂ * pauliX₂ = 1 := by
    rw [pauliX₂_eq, TauCeti.pauli_mul_self]
    have h : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
      norm_num [dotProduct, Fin.sum_univ_three]
    rw [h, Complex.ofReal_one, one_smul]
  have hY_sq : pauliY₂ * pauliY₂ = 1 := by
    rw [pauliY₂_eq, TauCeti.pauli_mul_self]
    have h : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by
      norm_num [dotProduct, Fin.sum_univ_three]
    rw [h, Complex.ofReal_one, one_smul]
  have hZ_sq : pauliZ₂ * pauliZ₂ = 1 := by
    rw [pauliZ₂_eq, TauCeti.pauli_mul_self]
    have h : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
      norm_num [dotProduct, Fin.sum_univ_three]
    rw [h, Complex.ofReal_one, one_smul]
  have hX_tr : pauliX₂.trace = 0 := by rw [pauliX₂_eq]; exact TauCeti.trace_pauli _
  have hY_tr : pauliY₂.trace = 0 := by rw [pauliY₂_eq]; exact TauCeti.trace_pauli _
  have hZ_tr : pauliZ₂.trace = 0 := by rw [pauliZ₂_eq]; exact TauCeti.trace_pauli _
  have hmk (A B : Matrix (Fin 2) (Fin 2) ℂ) (hAh : A.IsHermitian) (hBh : B.IsHermitian)
      (hAsq : A * A = 1) (hBsq : B * B = 1) (htr : A.trace = 0 ∨ B.trace = 0) :
      IsTracelessBinary (A ⊗ₖ B) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (A ⊗ₖ B)ᴴ = A ⊗ₖ B
      rw [conjTranspose_kronecker, hAh.eq, hBh.eq]
    · rw [← mul_kronecker_mul, hAsq, hBsq, one_kronecker_one]
    · rw [trace_kronecker]
      rcases htr with h | h <;> simp [h]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, msCanonicalTable_00, msCanonicalTable_01,
      msCanonicalTable_02, msCanonicalTable_10, msCanonicalTable_11, msCanonicalTable_12,
      msCanonicalTable_20, msCanonicalTable_21, msCanonicalTable_22]
  · exact hmk _ _ hX_h isHermitian_one hX_sq (Matrix.one_mul 1) (Or.inl hX_tr)
  · exact hmk _ _ isHermitian_one hX_h (Matrix.one_mul 1) hX_sq (Or.inr hX_tr)
  · exact hmk _ _ hX_h hX_h hX_sq hX_sq (Or.inl hX_tr)
  · exact hmk _ _ isHermitian_one hZ_h (Matrix.one_mul 1) hZ_sq (Or.inr hZ_tr)
  · exact hmk _ _ hZ_h isHermitian_one hZ_sq (Matrix.one_mul 1) (Or.inl hZ_tr)
  · exact hmk _ _ hZ_h hZ_h hZ_sq hZ_sq (Or.inl hZ_tr)
  · exact hmk _ _ hX_h hZ_h hX_sq hZ_sq (Or.inl hX_tr)
  · exact hmk _ _ hZ_h hX_h hZ_sq hX_sq (Or.inl hZ_tr)
  · exact hmk _ _ hY_h hY_h hY_sq hY_sq (Or.inl hY_tr)

/-- Any `4 × 4` binary observable with `|Re(Tr̄(B))| < 1/2` has `Tr(B) = 0`. -/
private theorem four_dim_binary_trace_zero_of_abs_normTrace_lt_half
    {B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hB : IsBinaryObservable B)
    (hlt : |(normTrace B).re| < 1 / 2) : B.trace = 0 := by
  set V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ↑hB.isHermitian.eigenvectorUnitary
  have hV : V ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := hB.isHermitian.eigenvectorUnitary.property
  have hVHV : Vᴴ * V = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hV
  set lam : Fin 2 × Fin 2 → ℝ := hB.isHermitian.eigenvalues
  have hspec : B = V * diagonal (fun p => (lam p : ℂ)) * Vᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      star_eq_conjTranspose] using hB.isHermitian.spectral_theorem
  have hlam_sq (p : Fin 2 × Fin 2) : lam p = 1 ∨ lam p = -1 := by
    have h1 : diagonal (fun q => (lam q : ℂ)) * diagonal (fun q => (lam q : ℂ)) = 1 := by
      have h2 := congrArg (fun M => Vᴴ * M * V) hB.mul_self
      rw [hspec, Matrix.mul_one, hVHV] at h2
      have h3 : Vᴴ * (V * diagonal (fun q => (lam q : ℂ)) * Vᴴ *
          (V * diagonal (fun q => (lam q : ℂ)) * Vᴴ)) * V =
          diagonal (fun q => (lam q : ℂ)) * diagonal (fun q => (lam q : ℂ)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, hVHV, Matrix.one_mul,
          ← Matrix.mul_assoc Vᴴ V, hVHV, Matrix.one_mul, Matrix.mul_one]
      rwa [h3] at h2
    have hp := congrFun (congrFun h1 p) p
    simp only [diagonal_mul_diagonal, diagonal_apply_eq, Matrix.one_apply_eq] at hp
    have hre : lam p ^ 2 = 1 := by
      have := congrArg Complex.re hp
      simpa [sq] using this
    exact sq_eq_one_iff.mp hre
  have htr : B.trace = ∑ p : Fin 2 × Fin 2, (lam p : ℂ) := by
    rw [hspec, trace_mul_cycle, hVHV, Matrix.one_mul, trace_diagonal]
  set Spos := Finset.univ.filter fun p : Fin 2 × Fin 2 => lam p = 1
  set Sneg := Finset.univ.filter fun p : Fin 2 × Fin 2 => lam p = -1
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    linarith
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Spos, Sneg]
    exact hlam_sq p
  have hcard_sum : Spos.card + Sneg.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hsum_real : ∑ p : Fin 2 × Fin 2, lam p = (Spos.card : ℝ) - (Sneg.card : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ p ∈ Spos, lam p = Spos.card := by
      calc ∑ p ∈ Spos, lam p = ∑ _ ∈ Spos, (1 : ℝ) :=
            Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
        _ = Spos.card := by simp
    have h2 : ∑ p ∈ Sneg, lam p = -(Sneg.card : ℝ) := by
      calc ∑ p ∈ Sneg, lam p = ∑ _ ∈ Sneg, (-1 : ℝ) :=
            Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
        _ = -(Sneg.card : ℝ) := by simp
    linarith
  have htr_re : (normTrace B).re = ((2 * (Spos.card : ℝ) - 4) / 4) := by
    rw [normTrace_eq, htr, ← Complex.ofReal_sum, hsum_real, Fintype.card_prod, Fintype.card_fin]
    have h4 : (Spos.card : ℝ) + (Sneg.card : ℝ) = 4 := by exact_mod_cast hcard_sum
    have hinv : (((2 * 2 : ℕ) : ℂ)⁻¹) = ((4⁻¹ : ℝ) : ℂ) := by norm_num
    rw [hinv, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  rw [htr_re, abs_lt] at hlt
  have hc_eq : Spos.card = 2 := by
    have hlt1 : (1 : ℝ) < (Spos.card : ℝ) := by linarith
    have hlt3 : (Spos.card : ℝ) < 3 := by linarith
    have h1 : 1 < Spos.card := by exact_mod_cast hlt1
    have h3 : Spos.card < 3 := by exact_mod_cast hlt3
    omega
  rw [htr, ← Complex.ofReal_sum, hsum_real]
  have h4 : (Spos.card : ℝ) + (Sneg.card : ℝ) = 4 := by exact_mod_cast hcard_sum
  have hc2 : (Spos.card : ℝ) = 2 := by exact_mod_cast hc_eq
  have h0 : (Spos.card : ℝ) - (Sneg.card : ℝ) = 0 := by linarith
  rw [h0, Complex.ofReal_zero]

private theorem normTrace_embedAt_pair {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) (M N : Matrix ι ι ℂ) :
    normTrace (embedAt i M * embedAt j N) = normTrace M * normTrace N := by
  rw [embedAt_eq, embedAt_eq, tensorProd_mul, normTrace_tensorProd]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hj_mem]
  simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm,
    Matrix.mul_one, Matrix.one_mul]
  have hrest : ∏ t ∈ (Finset.univ.erase i).erase j,
      normTrace (Function.update (fun _ : Fin n => (1 : Matrix ι ι ℂ)) i M t *
        Function.update (fun _ : Fin n => (1 : Matrix ι ι ℂ)) j N t) = 1 :=
    Finset.prod_eq_one fun t ht => by
      have htj : t ≠ j := (Finset.mem_erase.mp ht).1
      have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      simp [hti, htj, normTrace_one]
  rw [hrest, mul_one]


end MagicSquareLocalizationHelpers

/-! ### Single-observable localization and common register -/

section MagicSquareLocalization

/-- **Single-observable localization for Magic Square** (`lem:ms-single-observable-localization`,
Lemma IV.7): any two-qubit observable `M` on `n ≥ 1` registers satisfying the trace, scaling, and
near-binary bounds from `lem_mgs_consist_row_col` is `8842 √ε γ`-close (`γ = (1 - ρ)⁻¹`) to a
single-register traceless binary observable `embedAt ℓ B` whenever `√ε · γ ≤ 1 / 24000`. -/
theorem lem_mgs_single_observable_localization {n : ℕ} [NeZero n] {ρ ε ε_tr : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε)
    {M : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ} (hM : IsObservable M)
    (htr : |(normTrace M).re| ≤ ε_tr) (hε_tr : ε_tr ^ 2 ≤ ρ ^ 2 * ε)
    (hscale : normFrob (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) M - (ρ : ℂ) • M) ≤
      9 * ρ * Real.sqrt ε)
    (hbin : normFrob (M * M - 1) ≤ 12 * Real.sqrt ε)
    (hsmall : Real.sqrt ε * (1 - ρ)⁻¹ ≤ 1 / 24000) :
    let γ : ℝ := (1 - ρ)⁻¹
    ∃ (ℓ : Fin n) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsTracelessBinary B ∧
      normFrob (M - embedAt ℓ B) ≤ 8842 * Real.sqrt ε * γ := by
  intro γ
  have h1mρ : 0 < 1 - ρ := by linarith
  have hγ_pos : 0 < γ := inv_pos.mpr h1mρ
  have hγ_ge1 : 1 ≤ γ := (one_le_inv₀ h1mρ).mpr (by linarith)
  set Mbar := twoQubitPauliBasis.degOneTrunc M
  have hMbar_herm : Mbar.IsHermitian := twoQubitPauliBasis.degOneTrunc_isHermitian M
  -- Step 1: `‖M - Mbar‖_2 ≤ 10 √ε γ`.
  have hdiff_trunc : normFrob (M - Mbar) ≤ 10 * Real.sqrt ε * γ := by
    rw [← sq_le_sq₀ (normFrob_nonneg _) (by positivity)]
    have hdiff_herm : (M - Mbar).IsHermitian := hM.isHermitian.sub hMbar_herm
    rw [twoQubitPauliBasis.normFrob_sq_eq_sum_pauliCoeff hdiff_herm]
    have hcoeff (x : Fin n → Fin (Fintype.card (Fin 2 × Fin 2) ^ 2)) :
        twoQubitPauliBasis.pauliCoeff (M - Mbar) x =
          if StandardONB.pauliDeg x = 1 then 0 else twoQubitPauliBasis.pauliCoeff M x := by
      rw [twoQubitPauliBasis.pauliCoeff_sub, twoQubitPauliBasis.pauliCoeff_degOneTrunc]
      split_ifs <;> ring
    simp_rw [hcoeff]
    let z0 : Fin n → Fin (Fintype.card (Fin 2 × Fin 2) ^ 2) := fun _ => StandardONB.zeroIdx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz0_deg : StandardONB.pauliDeg z0 = 0 := by
      rw [StandardONB.pauliDeg_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _; simp [z0, StandardONB.zeroIdx_val]
    have hdeg0 :
        (if StandardONB.pauliDeg z0 = 1 then (0 : ℝ) else twoQubitPauliBasis.pauliCoeff M z0) ^ 2 ≤
          ε * γ ^ 2 := by
      rw [hz0_deg]; simp only [zero_ne_one, ite_false]
      have h0eq : twoQubitPauliBasis.pauliCoeff M z0 = (normTrace M).re := by
        rw [StandardONB.pauliCoeff_eq, twoQubitPauliBasis.tensorElem_zero, Matrix.one_mul]
      rw [h0eq, ← sq_abs]
      have hsq : |(normTrace M).re| ^ 2 ≤ ε_tr ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (le_trans (abs_nonneg _) htr)).mpr htr
      have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
      have h1 : ε_tr ^ 2 ≤ ε := by nlinarith
      have hγ2 : 1 ≤ γ ^ 2 := by nlinarith
      nlinarith
    have hge2 : ∑ x ∈ Finset.univ.erase z0,
        (if StandardONB.pauliDeg x = 1 then (0 : ℝ) else twoQubitPauliBasis.pauliCoeff M x) ^ 2 ≤
        81 * ε * γ ^ 2 := by
      have hsc_sq : ∑ x : Fin n → Fin (Fintype.card (Fin 2 × Fin 2) ^ 2),
          ((∏ t, msDepolWeights ρ (x t)) - ρ) ^ 2 * twoQubitPauliBasis.pauliCoeff M x ^ 2 ≤
          81 * ρ ^ 2 * ε := by
        have h1 : (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) M - (ρ : ℂ) • M).IsHermitian := by
          refine (twoQubitPauliBasis.noisyObs_isHermitian (msDepolWeights ρ) M).sub ?_
          change ((ρ : ℂ) • M)ᴴ = (ρ : ℂ) • M
          rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.isHermitian.eq]
        have h2 := (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mpr hscale
        rw [twoQubitPauliBasis.normFrob_sq_eq_sum_pauliCoeff h1, mul_pow, mul_pow,
          Real.sq_sqrt hε] at h2
        have hsum_eq : ∑ x, twoQubitPauliBasis.pauliCoeff
              (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) M - (ρ : ℂ) • M) x ^ 2 =
            ∑ x, ((∏ t, msDepolWeights ρ (x t)) - ρ) ^ 2 *
              twoQubitPauliBasis.pauliCoeff M x ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [twoQubitPauliBasis.pauliCoeff_sub, twoQubitPauliBasis.pauliCoeff_noisyObs,
            twoQubitPauliBasis.pauliCoeff_real_smul, ← prod_eq_prod_pow_coordCount]
          ring
        linarith
      have hterm_le (x : Fin n → Fin (Fintype.card (Fin 2 × Fin 2) ^ 2))
          (hx : x ∈ Finset.univ.erase z0) :
          (ρ * (1 - ρ)) ^ 2 *
            (if StandardONB.pauliDeg x = 1 then (0 : ℝ)
              else twoQubitPauliBasis.pauliCoeff M x) ^ 2 ≤
          ((∏ t, msDepolWeights ρ (x t)) - ρ) ^ 2 * twoQubitPauliBasis.pauliCoeff M x ^ 2 := by
        by_cases hd1 : StandardONB.pauliDeg x = 1
        · simp only [hd1, ite_true, zero_pow two_ne_zero, mul_zero]; positivity
        · simp only [hd1, ite_false]
          have hxne : x ≠ z0 := (Finset.mem_erase.mp hx).1
          have hcard_ge2 : 2 ≤ (Finset.univ.filter fun t : Fin n => (x t).val ≠ 0).card := by
            have hne0 : (Finset.univ.filter fun t : Fin n => (x t).val ≠ 0).card ≠ 0 := by
              intro h0
              apply hxne; funext t
              have hmem := (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0))
                (Finset.mem_univ t)
              push Not at hmem
              exact Fin.ext (by rw [hmem, StandardONB.zeroIdx_val])
            have hne1 : (Finset.univ.filter fun t : Fin n => (x t).val ≠ 0).card ≠ 1 := by
              simpa [StandardONB.pauliDeg_eq] using hd1
            omega
          obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := Finset.one_lt_card.mp
            (show 1 < (Finset.univ.filter fun t : Fin n => (x t).val ≠ 0).card by omega)
          have ht₁_ne : x t₁ ≠ StandardONB.zeroIdx := fun h =>
            (Finset.mem_filter.mp ht₁).2 (by rw [h, StandardONB.zeroIdx_val])
          have ht₂_ne : x t₂ ≠ StandardONB.zeroIdx := fun h =>
            (Finset.mem_filter.mp ht₂).2 (by rw [h, StandardONB.zeroIdx_val])
          have hwt_nn (i : Fin (Fintype.card (Fin 2 × Fin 2) ^ 2)) : 0 ≤ msDepolWeights ρ i := by
            by_cases h0 : i = StandardONB.zeroIdx
            · rw [h0, msDepolWeights_zero]; exact zero_le_one
            · rw [msDepolWeights_ne ρ h0]; exact hρ.le
          have hprod_le : ∏ t : Fin n, msDepolWeights ρ (x t) ≤ ρ ^ 2 := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁)]
            have ht2_mem : t₂ ∈ Finset.univ.erase t₁ :=
              Finset.mem_erase.mpr ⟨ht12.symm, Finset.mem_univ t₂⟩
            rw [← Finset.mul_prod_erase _ _ ht2_mem]
            have hrest : ∏ t ∈ (Finset.univ.erase t₁).erase t₂, msDepolWeights ρ (x t) ≤ 1 :=
              Finset.prod_le_one₀ (fun t _ => hwt_nn _) fun t _ => by
                by_cases h0 : x t = StandardONB.zeroIdx
                · rw [h0, msDepolWeights_zero]
                · rw [msDepolWeights_ne ρ h0]; exact hρ1.le
            have hnn_rest : 0 ≤ ∏ t ∈ (Finset.univ.erase t₁).erase t₂, msDepolWeights ρ (x t) :=
              Finset.prod_nonneg fun t _ => hwt_nn _
            rw [msDepolWeights_ne ρ ht₁_ne, msDepolWeights_ne ρ ht₂_ne]
            calc ρ * (ρ * ∏ t ∈ (Finset.univ.erase t₁).erase t₂, msDepolWeights ρ (x t))
                ≤ ρ * (ρ * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrest hρ.le) hρ.le
              _ = ρ ^ 2 := by ring
          have hgap : ρ * (1 - ρ) ≤ ρ - ∏ t : Fin n, msDepolWeights ρ (x t) := by nlinarith
          have hsq_gap : (ρ * (1 - ρ)) ^ 2 ≤ ((∏ t, msDepolWeights ρ (x t)) - ρ) ^ 2 := by
            have h1 : (ρ - ∏ t : Fin n, msDepolWeights ρ (x t)) ^ 2 =
                ((∏ t, msDepolWeights ρ (x t)) - ρ) ^ 2 := by ring
            rw [← h1]
            exact (sq_le_sq₀ (mul_nonneg hρ.le h1mρ.le)
              (by linarith [mul_pos hρ h1mρ])).mpr hgap
          exact mul_le_mul_of_nonneg_right hsq_gap (sq_nonneg _)
      have hsum_scaled : (ρ * (1 - ρ)) ^ 2 * ∑ x ∈ Finset.univ.erase z0,
          (if StandardONB.pauliDeg x = 1 then (0 : ℝ) else twoQubitPauliBasis.pauliCoeff M x) ^ 2 ≤
          81 * ρ ^ 2 * ε := by
        rw [Finset.mul_sum]
        calc ∑ x ∈ Finset.univ.erase z0, (ρ * (1 - ρ)) ^ 2 *
              (if StandardONB.pauliDeg x = 1 then (0 : ℝ)
                else twoQubitPauliBasis.pauliCoeff M x) ^ 2
            ≤ ∑ x ∈ Finset.univ.erase z0,
              ((∏ t, msDepolWeights ρ (x t)) - ρ) ^ 2 * twoQubitPauliBasis.pauliCoeff M x ^ 2 :=
              Finset.sum_le_sum hterm_le
          _ ≤ ∑ x : Fin n → Fin (Fintype.card (Fin 2 × Fin 2) ^ 2),
              ((∏ t, msDepolWeights ρ (x t)) - ρ) ^ 2 * twoQubitPauliBasis.pauliCoeff M x ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
          _ ≤ 81 * ρ ^ 2 * ε := hsc_sq
      have hpos : 0 < (ρ * (1 - ρ)) ^ 2 := sq_pos_of_pos (mul_pos hρ h1mρ)
      have hdiv := mul_le_mul_of_nonneg_left hsum_scaled (inv_nonneg.mpr hpos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hdiv
      have hrhs : ((ρ * (1 - ρ)) ^ 2)⁻¹ * (81 * ρ ^ 2 * ε) = 81 * ε * γ ^ 2 := by
        simp only [γ]; field_simp [hρ.ne', h1mρ.ne']
      linarith
    have h100 : (10 * Real.sqrt ε * γ) ^ 2 = 100 * ε * γ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε]; ring
    nlinarith [sq_nonneg γ]
  -- Step 2: `‖Mbar² - 1‖_2 ≤ 1472 √ε γ`.
  obtain ⟨L, hL_props, hMbar_sum⟩ := twoQubitPauliBasis.degOneTrunc_eq_sum_embedAt M
  have hMbar_norm : normFrob Mbar ≤ 1 :=
    (twoQubitPauliBasis.normFrob_degOneTrunc_le hM.isHermitian).trans hM.normFrob_le_one
  have hMbar_sq : normFrob (Mbar * Mbar - 1) ≤ 1472 * Real.sqrt ε * γ := by
    have hdeg := degOne_sq_approx_one hM L (fun k => (hL_props k).1) (hMbar_sum ▸ hMbar_norm)
    rw [← hMbar_sum] at hdeg
    have hcard : (Fintype.card (Fin 2 × Fin 2) : ℝ) + 4 = 8 := by norm_num
    rw [hcard] at hdeg
    have hbinγ : 12 * Real.sqrt ε ≤ 12 * Real.sqrt ε * γ := by nlinarith [Real.sqrt_nonneg ε]
    nlinarith
  -- Step 3: Normalize each `L k` to traceless unit-Frobenius Hermitian `O k` and apply
  -- `mgs-one-reg`.
  let a : Fin n → ℝ := fun k => normFrob (L k)
  let O : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun k =>
    if a k = 0 then pauliZ₂ ⊗ₖ 1 else (((a k)⁻¹ : ℝ) : ℂ) • L k
  have hZI_tb : IsTracelessBinary (pauliZ₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← msCanonicalTable_11]
    exact msCanonicalTable_isTracelessBinary 1 1
  have hO_herm (k : Fin n) : (O k).IsHermitian := by
    simp only [O]
    split_ifs
    · exact hZI_tb.isBinary.isHermitian
    · change ((((a k)⁻¹ : ℝ) : ℂ) • L k)ᴴ = _
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hL_props k).1.eq]
  have hO_tr (k : Fin n) : (O k).trace = 0 := by
    simp only [O]
    split_ifs
    · exact hZI_tb.trace_eq_zero
    · rw [trace_smul, (hL_props k).2, smul_zero]
  have hO_nt0 (k : Fin n) : normTrace (O k) = 0 := by rw [normTrace_eq, hO_tr k, mul_zero]
  have hO_norm (k : Fin n) : (normTrace (O k * O k)).re = 1 := by
    simp only [O]
    split_ifs with h0
    · rw [hZI_tb.isBinary.mul_self, normTrace_one, Complex.one_re]
    · have ha_pos : 0 < a k := lt_of_le_of_ne (normFrob_nonneg _) (Ne.symm h0)
      have hnf : normFrob ((((a k)⁻¹ : ℝ) : ℂ) • L k) = 1 := by
        rw [normFrob_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
        exact inv_mul_cancel₀ ha_pos.ne'
      have hsq : normFrob ((((a k)⁻¹ : ℝ) : ℂ) • L k) ^ 2 =
          (normTrace (((((a k)⁻¹ : ℝ) : ℂ) • L k) * ((((a k)⁻¹ : ℝ) : ℂ) • L k))).re := by
        rw [normFrob_sq, hsInner_eq]
        have hh : ((((a k)⁻¹ : ℝ) : ℂ) • L k)ᴴ = (((a k)⁻¹ : ℝ) : ℂ) • L k := by
          rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hL_props k).1.eq]
        rw [hh]
      rw [← hsq, hnf, one_pow]
  have hO_nt2 (k : Fin n) : normTrace (O k * O k) = 1 := by
    have h1 := ofReal_normTrace_re_of_isHermitian (show (O k * O k).IsHermitian by
      change (O k * O k)ᴴ = O k * O k; rw [conjTranspose_mul, (hO_herm k).eq])
    rw [← h1, hO_norm k, Complex.ofReal_one]
  have hMbar_aO : Mbar = ∑ k : Fin n, (a k : ℂ) • embedAt k (O k) := by
    rw [show Mbar = twoQubitPauliBasis.degOneTrunc M from rfl, hMbar_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← embedAt_smul]
    congr 1
    simp only [O]
    split_ifs with h0
    · have hL0 : L k = 0 := (normFrob_eq_zero_iff (L k)).mp h0
      rw [h0, hL0, Complex.ofReal_zero, zero_smul]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
  rw [hMbar_aO] at hMbar_sq
  obtain ⟨ℓ, hℓ_cl⟩ := lemma_mgs_one_reg a (fun k => normFrob_nonneg _) O hO_herm hO_tr hO_norm
    (by positivity) hMbar_sq
  rw [← hMbar_aO] at hℓ_cl hMbar_sq
  -- Step 4: Bound `|a ℓ - 1|` and project `Mbar² - 1` onto `embedAt ℓ (O ℓ * O ℓ - 1)`.
  have haℓ_ge : (3 / 4 : ℝ) ≤ a ℓ := by
    have hinner : hsInner (embedAt ℓ (O ℓ)) (Mbar - embedAt ℓ (O ℓ)) = ((a ℓ - 1 : ℝ) : ℂ) := by
      rw [hsInner_eq, embedAt_conjTranspose, (hO_herm ℓ).eq, mul_sub, normTrace_sub,
        embedAt_mul_same, normTrace_embedAt, hO_nt2 ℓ, hMbar_aO, Finset.mul_sum, normTrace_sum]
      rw [Finset.sum_eq_single ℓ]
      · rw [Matrix.mul_smul, normTrace_smul, embedAt_mul_same, normTrace_embedAt, hO_nt2 ℓ,
          mul_one, Complex.ofReal_sub, Complex.ofReal_one]
      · intro k _ hk
        rw [Matrix.mul_smul, normTrace_smul, normTrace_embedAt_pair hk.symm, hO_nt0 ℓ, zero_mul,
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    have hcs := re_hsInner_le (embedAt ℓ (O ℓ)) (Mbar - embedAt ℓ (O ℓ))
    have hO_nf : normFrob (embedAt ℓ (O ℓ)) = 1 := by
      rw [normFrob_embedAt, ← sq_eq_sq₀ (normFrob_nonneg _) zero_le_one, normFrob_sq, hsInner_eq,
        (hO_herm ℓ).eq, hO_norm ℓ, one_pow]
    rw [hinner, Complex.ofReal_re, hO_nf, one_mul] at hcs
    have h1 : |a ℓ - 1| ≤ 5888 * Real.sqrt ε * γ := hcs.trans (by linarith)
    have h2 : 5888 * Real.sqrt ε * γ ≤ 1 / 4 := by linarith
    linarith [(abs_le.mp h1).1]
  have hOℓ_sq : normFrob (O ℓ * O ℓ - 1) ≤ 2944 * Real.sqrt ε * γ := by
    set D0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := O ℓ * O ℓ - 1
    set D : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ := embedAt ℓ D0
    have hD0_herm : D0.IsHermitian := by
      refine IsHermitian.sub ?_ isHermitian_one
      change (O ℓ * O ℓ)ᴴ = O ℓ * O ℓ; rw [conjTranspose_mul, (hO_herm ℓ).eq]
    have hD0_nt0 : normTrace D0 = 0 := by
      simp only [D0, normTrace_sub, hO_nt2 ℓ, normTrace_one, sub_self]
    have hD_inner : (hsInner D (Mbar * Mbar - 1)).re = a ℓ ^ 2 * normFrob D0 ^ 2 := by
      rw [hsInner_eq, (embedAt_isHermitian ℓ hD0_herm).eq, mul_sub, Matrix.mul_one, normTrace_sub,
        normTrace_embedAt, hD0_nt0, sub_zero]
      rw [hMbar_aO]
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, normTrace_sum,
        normTrace_smul, Complex.re_sum]
      rw [Finset.sum_eq_single ℓ]
      · rw [Finset.sum_eq_single ℓ]
        · rw [embedAt_mul_same, embedAt_mul_same, normTrace_embedAt]
          have hntD : normTrace (D0 * (O ℓ * O ℓ)) = ((normFrob D0 ^ 2 : ℝ) : ℂ) := by
            have heq : D0 * (O ℓ * O ℓ) = D0 * D0 + D0 := by
              simp only [D0, mul_sub, Matrix.mul_one]; abel
            rw [heq, normTrace_add, hD0_nt0, add_zero]
            have h1 := ofReal_normTrace_re_of_isHermitian (show (D0 * D0).IsHermitian by
              change (D0 * D0)ᴴ = D0 * D0; rw [conjTranspose_mul, hD0_herm.eq])
            have h2 : normFrob D0 ^ 2 = (normTrace (D0 * D0)).re := by
              rw [normFrob_sq, hsInner_eq, hD0_herm.eq]
            rw [← h1, ← h2]
          rw [hntD, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        · intro j _ hj
          have h0 : normTrace (embedAt ℓ D0 * (embedAt j (O j) * embedAt ℓ (O ℓ))) = 0 := by
            rw [embedAt_eq, embedAt_eq, embedAt_eq, tensorProd_mul, tensorProd_mul,
              normTrace_tensorProd]
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            simp [hj, hO_nt0 j]
          rw [h0, mul_zero, mul_zero, Complex.zero_re]
        · intro h; exact absurd (Finset.mem_univ ℓ) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : normTrace (embedAt ℓ D0 * (embedAt j (O j) * embedAt i (O i))) = 0 := by
          by_cases hij : i = j
          · subst hij
            rw [embedAt_mul_same, normTrace_embedAt_pair hi.symm, hD0_nt0, zero_mul]
          · rw [embedAt_eq, embedAt_eq, embedAt_eq, tensorProd_mul, tensorProd_mul,
              normTrace_tensorProd]
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [hi, hij, hO_nt0 i]
        rw [h0, mul_zero, mul_zero, Complex.zero_re]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    have hcs := (le_abs_self _).trans (re_hsInner_le D (Mbar * Mbar - 1))
    rw [hD_inner, normFrob_embedAt] at hcs
    have hle : a ℓ ^ 2 * normFrob D0 ^ 2 ≤ normFrob D0 * (1472 * Real.sqrt ε * γ) :=
      hcs.trans (mul_le_mul_of_nonneg_left hMbar_sq (normFrob_nonneg D0))
    have haℓ_sq : (1 / 2 : ℝ) ≤ a ℓ ^ 2 := by nlinarith
    by_cases hD0_zero : normFrob D0 = 0
    · rw [hD0_zero]; positivity
    · have hD0_pos : 0 < normFrob D0 := lt_of_le_of_ne (normFrob_nonneg _) (Ne.symm hD0_zero)
      nlinarith
  -- Step 5: Spectral rounding to a `4 × 4` traceless binary observable `B`.
  obtain ⟨T, T', _, _, _, _, hB_bin, hB_cl⟩ := fact_sqrt_approx_project (hO_herm ℓ)
  set B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := T - T'
  have hOB_le : normFrob (O ℓ - B) ≤ 2944 * Real.sqrt ε * γ := hB_cl.trans hOℓ_sq
  have hB_tr0 : B.trace = 0 := by
    apply four_dim_binary_trace_zero_of_abs_normTrace_lt_half hB_bin
    have h1 : (normTrace B).re = (hsInner 1 (B - O ℓ)).re := by
      rw [hsInner_eq, conjTranspose_one, Matrix.one_mul, normTrace_sub B (O ℓ), hO_nt0 ℓ, sub_zero]
    have h2 : |(normTrace B).re| ≤ normFrob (O ℓ - B) := by
      rw [h1]
      have hcs := re_hsInner_le (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (B - O ℓ)
      rw [normFrob_one, one_mul, normFrob_sub_comm] at hcs
      exact hcs
    linarith
  refine ⟨ℓ, B, ⟨hB_bin, hB_tr0⟩, ?_⟩
  calc normFrob (M - embedAt ℓ B)
      ≤ normFrob (M - Mbar) + normFrob (Mbar - embedAt ℓ B) := normFrob_sub_le M Mbar _
    _ ≤ normFrob (M - Mbar) +
        (normFrob (Mbar - embedAt ℓ (O ℓ)) + normFrob (embedAt ℓ (O ℓ) - embedAt ℓ B)) :=
        add_le_add le_rfl (normFrob_sub_le Mbar (embedAt ℓ (O ℓ)) _)
    _ = normFrob (M - Mbar) + normFrob (Mbar - embedAt ℓ (O ℓ)) + normFrob (O ℓ - B) := by
        rw [← embedAt_sub, normFrob_embedAt]; ring
    _ ≤ 10 * Real.sqrt ε * γ + 4 * (1472 * Real.sqrt ε * γ) + 2944 * Real.sqrt ε * γ := by
        linarith
    _ = 8842 * Real.sqrt ε * γ := by ring

/-- **Common-register localization for Magic Square** (`lem:ms-common-register`, Lemma IV.8):
under a near-optimal noisy Magic Square strategy (`(1 + ρ) / 2 - ε_win ≤ msWinProb`,
`msTraceError alice bob ≤ ε_tr`, `0 < ρ < 1`, `0 ≤ ε_win`), letting `γ = (1 - ρ)⁻¹` and
`ε = ε_win / ρ + ε_tr² / ρ²`, whenever `√ε · γ ≤ 1 / 60000`, there exist a single register
`ℓ : Fin n` and `4 × 4` traceless binary observables `P_loc, Q_loc` for every cell `(i, j)` such
that:
* `‖P^{row}_{i,j} - P_loc(i,j)^{(ℓ)}‖_2 ≤ 8842 √ε γ`,
* `‖P^{col}_{i,j} - P_loc(i,j)^{(ℓ)}‖_2 ≤ 8878 √ε γ`,
* `‖Q_{i,j} - Q_loc(i,j)^{(ℓ)}‖_2 ≤ 8842 √ε γ`. -/
theorem lem_mgs_common_register {n : ℕ} [NeZero n] {ρ ε_win ε_tr : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hε_win : 0 ≤ ε_win)
    (alice : MSLine → POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2))
    (bob : MSCell → POVM Bool (Fin n → Fin 2 × Fin 2))
    (htr : msTraceError alice bob ≤ ε_tr)
    (hwin : (1 + ρ) / 2 - ε_win ≤
      msWinProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice bob)
    (hsmall : Real.sqrt (ε_win / ρ + ε_tr ^ 2 / ρ ^ 2) * (1 - ρ)⁻¹ ≤ 1 / 60000) :
    let γ : ℝ := (1 - ρ)⁻¹
    let ε : ℝ := ε_win / ρ + ε_tr ^ 2 / ρ ^ 2
    ∃ (ℓ : Fin n) (P_loc Q_loc : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      (∀ i j, IsTracelessBinary (P_loc i j)) ∧
      (∀ i j, IsTracelessBinary (Q_loc i j)) ∧
      (∀ i j, normFrob (msRowObs alice i j - embedAt ℓ (P_loc i j)) ≤ 8842 * Real.sqrt ε * γ) ∧
      (∀ i j, normFrob (msColObs alice i j - embedAt ℓ (P_loc i j)) ≤ 8878 * Real.sqrt ε * γ) ∧
      (∀ i j, normFrob ((bob (i, j)).observable - embedAt ℓ (Q_loc i j)) ≤
        8842 * Real.sqrt ε * γ) := by
  intro γ ε
  have h1mρ : 0 < 1 - ρ := by linarith
  have hγ_ge1 : 1 ≤ γ := (one_le_inv₀ h1mρ).mpr (by linarith)
  obtain ⟨_, _, _, hwin_le_cons⟩ := thm_mgs_winning_rate_upper_bound hρ hρ1 alice bob htr
  have hcons : (1 + ρ) / 2 - ε_win ≤
      msConsistencyPassProb (bipartiteTensorPower n (depolarizedTwoEpr ρ)) alice bob :=
    hwin.trans hwin_le_cons
  obtain ⟨hε_nn, hline, hrc⟩ := lem_mgs_consist_row_col hρ hρ1 hε_win alice bob htr hcons
  have hε_tr_le : ε_tr ^ 2 ≤ ρ ^ 2 * ε := by
    have h1 : ρ ^ 2 * ε = ρ * ε_win + ε_tr ^ 2 := by simp only [ε]; field_simp [hρ.ne']
    have h2 : 0 ≤ ρ * ε_win := mul_nonneg hρ.le hε_win
    linarith
  have htr_all := (msTraceError_le_iff alice bob ε_tr).mp htr
  have hsmall_loc : Real.sqrt ε * (1 - ρ)⁻¹ ≤ 1 / 24000 := by linarith
  have hlocP (i j : Fin 3) :
      ∃ (ℓP : Fin n) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        IsTracelessBinary B ∧
        normFrob (msRowObs alice i j - embedAt ℓP B) ≤ 8842 * Real.sqrt ε * γ :=
    lem_mgs_single_observable_localization hρ hρ1 hε_nn
      (isObservable_msRowObs alice i j) (htr_all i j).1.1 hε_tr_le
      (by simpa only [msLineObs_inl] using (hline (Sum.inl i) j).2.2.2.1)
      (by simpa only [msLineObs_inl] using (hline (Sum.inl i) j).2.1) hsmall_loc
  have hlocQ (i j : Fin 3) :
      ∃ (ℓQ : Fin n) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        IsTracelessBinary B ∧
        normFrob ((bob (i, j)).observable - embedAt ℓQ B) ≤ 8842 * Real.sqrt ε * γ :=
    lem_mgs_single_observable_localization hρ hρ1 hε_nn
      (POVM.isObservable_observable (bob (i, j))) (htr_all i j).2 hε_tr_le
      (by simpa only [msLineCell_inl] using (hline (Sum.inl i) j).2.2.2.2)
      (by simpa only [msLineCell_inl] using (hline (Sum.inl i) j).2.2.1) hsmall_loc
  choose ℓP P_loc hP_tb hP_cl using hlocP
  choose ℓQ Q_loc hQ_tb hQ_cl using hlocQ
  have hsq_le_γ : Real.sqrt ε ≤ Real.sqrt ε * γ := by nlinarith [Real.sqrt_nonneg ε]
  have hsameP {i i' j j' : Fin 3} (hi : i ≠ i') (hj : j ≠ j') : ℓP i j = ℓP i' j' :=
    lem_chsh_same_register (isObservable_msRowObs alice i j)
      (isObservable_msRowObs alice i' j')
      (hP_tb i j).isBinary (hP_tb i' j').isBinary (hP_cl i j) (hP_cl i' j')
      (lem_mgs_anti_commute hρ hρ1 hε_win alice bob htr hwin hi hj).1
      (by linarith)
  set ℓ := ℓP 0 0
  have hℓP_eq (i j : Fin 3) : ℓP i j = ℓ := by
    have h11 : ℓP 1 1 = ℓ :=
      (hsameP (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)).symm
    have h22 : ℓP 2 2 = ℓ :=
      (hsameP (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)).symm
    fin_cases i <;> fin_cases j <;> dsimp only
    · rfl
    · exact (hsameP (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).trans h22
    · exact (hsameP (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)).trans h11
    · exact (hsameP (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)).trans h22
    · exact h11
    · exact (hsameP (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0))
    · exact (hsameP (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)).trans h11
    · exact (hsameP (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0))
    · exact h22
  have hℓQ_eq (i j : Fin 3) : ℓQ i j = ℓ := by
    by_contra hne
    have hPQ_close : normFrob (embedAt ℓ (P_loc i j) - embedAt (ℓQ i j) (Q_loc i j)ᵀ) ≤
        17702 * Real.sqrt ε * γ := by
      have hQtr : normFrob ((bob (i, j)).observableᵀ - embedAt (ℓQ i j) (Q_loc i j)ᵀ) ≤
          8842 * Real.sqrt ε * γ := by
        rw [← embedAt_transpose, ← transpose_sub, normFrob_transpose]
        exact hQ_cl i j
      have hP1 : normFrob (embedAt ℓ (P_loc i j) - msRowObs alice i j) ≤
        8842 * Real.sqrt ε * γ := by
        rw [normFrob_sub_comm, ← hℓP_eq i j]; exact hP_cl i j
      have htri1 := normFrob_sub_le (embedAt ℓ (P_loc i j)) (msRowObs alice i j)
        (embedAt (ℓQ i j) (Q_loc i j)ᵀ)
      have htri2 := normFrob_sub_le (msRowObs alice i j) (bob (i, j)).observableᵀ
        (embedAt (ℓQ i j) (Q_loc i j)ᵀ)
      have hPQ := (hrc i j).1
      linarith
    have horth : hsInner (embedAt ℓ (P_loc i j)) (embedAt (ℓQ i j) (Q_loc i j)ᵀ) = 0 := by
      rw [hsInner_eq, embedAt_conjTranspose, (hP_tb i j).isBinary.isHermitian.eq,
        normTrace_embedAt_pair (Ne.symm hne), normTrace_eq, (hP_tb i j).trace_eq_zero, mul_zero,
        zero_mul]
    have hge1 : 1 ≤ normFrob (embedAt ℓ (P_loc i j) - embedAt (ℓQ i j) (Q_loc i j)ᵀ) := by
      rw [← sq_le_sq₀ zero_le_one (normFrob_nonneg _), normFrob_sub_sq, horth, Complex.zero_re,
        mul_zero, sub_zero, normFrob_embedAt]
      have hP1 : normFrob (P_loc i j) ^ 2 = 1 := by
        rw [normFrob_sq, hsInner_eq, (hP_tb i j).isBinary.isHermitian.eq,
          (hP_tb i j).isBinary.mul_self, normTrace_one, Complex.one_re]
      nlinarith [sq_nonneg (normFrob (embedAt (ℓQ i j) (Q_loc i j)ᵀ))]
    linarith
  refine ⟨ℓ, P_loc, Q_loc, hP_tb, hQ_tb, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [← hℓP_eq i j]; exact hP_cl i j
  · have htri := normFrob_sub_le (msColObs alice i j) (msRowObs alice i j) (embedAt ℓ (P_loc i j))
    have h1 : normFrob (msColObs alice i j - msRowObs alice i j) ≤ 36 * Real.sqrt ε := by
      rw [normFrob_sub_comm]; exact (hrc i j).2.2
    have h2 : normFrob (msRowObs alice i j - embedAt ℓ (P_loc i j)) ≤ 8842 * Real.sqrt ε * γ := by
      rw [← hℓP_eq i j]; exact hP_cl i j
    linarith
  · rw [← hℓQ_eq i j]; exact hQ_cl i j


end MagicSquareLocalization

end Papers.arxiv_2509_20350
