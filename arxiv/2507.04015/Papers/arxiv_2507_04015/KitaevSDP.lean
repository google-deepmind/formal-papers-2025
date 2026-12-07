module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.Defs
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order

/-!
# Kitaev's Semidefinite Programming Duals, Weak Duality, and Coherent Naimark Dilations

Defines Kitaev dual SDP certificates (`KitaevDualAlice`, `KitaevDualBob`) for arbitrary two-party
quantum protocols, establishes weak duality and Kitaev's product inequality on duals, constructs
coherent Naimark POVM dilation unitaries (`povmDilationUnitary`), and provides matrix PSD, trace,
Riesz representation, and Uhlmann purification equivalence lemmas used for strong duality in
`KitaevSDPStrong.lean`.

## Main definitions

* `povmDilationUnitary`: coherent Naimark dilation unitary for an arbitrary finite-outcome POVM.
* `KitaevDualAlice`: dual SDP certificate bounding cheating Alice against a target Bob effect.
* `KitaevDualBob`: dual SDP certificate bounding cheating Bob against a target Alice effect.

## Main results

* `aliceCheat_effect_le_dualObj`, `aliceCheatBobMarg_le_dualObj`: weak duality for cheating Alice.
* `bobCheat_effect_le_dualObj`, `bobCheatAliceMarg_le_dualObj`: weak duality for cheating Bob.
* `honestProb_le_dualObj_mul`: Kitaev's product inequality `P.honestProb a b ≤ D_A.obj * D_B.obj`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Matrix PSD, Trace, Riesz, and Purification Helpers -/

theorem trace_mul_pureState_sdp {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    (M * pureState ψ).trace = star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, dotProduct,
    mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pureState_applyMat_sdp {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    pureState (applyMat U ψ) = U * pureState ψ * Uᴴ := by
  ext i j
  simp only [pureState_apply, applyMat_apply, Matrix.mul_apply, conjTranspose_apply, mulVec,
    dotProduct,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem trace_kronecker_one_mul_sdp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (E : Matrix ι ι ℂ) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    ((E ⊗ₖ (1 : Matrix κ κ ℂ)) * X).trace = (E * partialTraceRight X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, partialTraceRight_apply, Finset.mul_sum]
  have h1 : ∀ a₁ : ι, ∀ k₁ : κ, ∀ a₂ : ι,
      (∑ k₂ : κ, E a₁ a₂ * (if k₁ = k₂ then (1 : ℂ) else 0) * X (a₂, k₂) (a₁, k₁)) =
      E a₁ a₂ * X (a₂, k₁) (a₁, k₁) := by
    intro a₁ k₁ a₂
    rw [Finset.sum_eq_single k₁]
    · simp
    · intro k₂ _ hk₂; simp [Ne.symm hk₂]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [h1]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]

theorem runRounds_cast {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [Fintype B] [DecidableEq B] {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (uA : Fin r₁ → Matrix (A × M) (A × M) ℂ) (uB : Fin r₁ → Matrix (M × B) (M × B) ℂ)
    (ψ : EuclideanSpace ℂ (A × (M × B))) :
    runRounds r₁ uA uB ψ =
      runRounds r₂ (fun i => uA (i.cast hr.symm)) (fun i => uB (i.cast hr.symm)) ψ := by
  subst hr; rfl

theorem trace_mul_posSemidef_re_nonneg_sdp {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  have h := hA.trace_mul_nonneg hB
  rw [Complex.nonneg_iff] at h
  exact h.1

theorem posSemidef_of_forall_trace_mul_re_nonneg {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (h : ∀ X : Matrix ι ι ℂ, X.PosSemidef → 0 ≤ (H * X).trace.re) :
    H.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have hre := h (pureState (WithLp.toLp 2 v)) (posSemidef_pureState _)
  rw [trace_mul_pureState_sdp] at hre
  have him : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
    have hconj : starRingEnd ℂ (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
      simp only [dotProduct, mulVec, Pi.star_apply, map_sum, map_mul, Complex.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : starRingEnd ℂ (H j i) = H i j := by
        have := congrFun (congrFun hH.eq i) j
        simpa [conjTranspose_apply, Complex.star_def] using this
      rw [hij]; ring
    exact Complex.conj_eq_iff_im.mp hconj
  rw [Complex.nonneg_iff]
  exact ⟨hre, him.symm⟩

theorem posSemidef_entry_norm_le_trace_re {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (i j : ι) :
    ‖X i j‖ ≤ X.trace.re := by
  classical
  have hdiag_nonneg : ∀ k : ι, 0 ≤ (X k k).re ∧ (X k k).im = 0 := by
    intro k
    have hk := hX.dotProduct_mulVec_nonneg (Pi.single k 1)
    have heq : star (Pi.single k (1 : ℂ)) ⬝ᵥ (X *ᵥ Pi.single k 1) = X k k := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [heq, Complex.nonneg_iff] at hk
    exact ⟨hk.1, hk.2.symm⟩
  have hdiag_le : ∀ k : ι, (X k k).re ≤ X.trace.re := by
    intro k
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.single_le_sum (fun m _ => (hdiag_nonneg m).1) (Finset.mem_univ k)
  by_cases hij : i = j
  · subst hij
    have hre := (hdiag_nonneg i).1
    have him := (hdiag_nonneg i).2
    have hnorm : ‖X i i‖ = (X i i).re := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, him]; simp [Real.sqrt_sq hre]
    rw [hnorm]; exact hdiag_le i
  · by_cases h0 : X i j = 0
    · rw [h0, norm_zero]
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun m _ => (hdiag_nonneg m).1
    · let u : ℂ := - (star (X i j)) / ((‖X i j‖ : ℝ) : ℂ)
      have hpos : (0 : ℝ) < ‖X i j‖ := norm_pos_iff.mpr h0
      have hne : ((‖X i j‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
      have hmul_conj : X i j * star (X i j) = ((‖X i j‖ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hu_norm : star u * u = 1 := by
        dsimp only [u]
        rw [star_div₀, star_neg, star_star, Complex.star_def, Complex.conj_ofReal]
        field_simp
        rw [← Complex.star_def, hmul_conj]
      have hu_mul : X i j * u = -((‖X i j‖ : ℝ) : ℂ) := by
        dsimp only [u]
        field_simp
        rw [hmul_conj]
      have hji : X j i = star (X i j) := by
        have := congrFun (congrFun hX.1.eq j) i
        simpa [conjTranspose_apply] using this.symm
      let v : ι → ℂ := Pi.single i 1 + Pi.single j u
      have hv := hX.dotProduct_mulVec_nonneg v
      have hval : star v ⬝ᵥ (X *ᵥ v) = X i i + X j j - 2 * ((‖X i j‖ : ℝ) : ℂ) := by
        have hmulv : ∀ k, (X *ᵥ v) k = X k i + X k j * u := by
          intro k
          simp only [mulVec, dotProduct, v, Pi.add_apply, mul_add, Finset.sum_add_distrib,
            Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        simp only [dotProduct, Pi.star_apply, hmulv, v, Pi.add_apply, star_add, add_mul,
          Finset.sum_add_distrib, Pi.single_apply, apply_ite star, star_one, star_zero,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hterm1 : star u * (X j i + X j j * u) =
            star u * X j i + (star u * u) * X j j := by ring
        have hterm2 : star u * X j i = -((‖X i j‖ : ℝ) : ℂ) := by
          rw [hji, ← star_mul, hu_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
        rw [hterm1, hterm2, hu_norm, one_mul, hu_mul]; ring
      rw [hval, Complex.nonneg_iff] at hv
      have hre := hv.1
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero] at hre
      have hsum : (X i i).re + (X j j).re ≤ X.trace.re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
        have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun m _ _ => (hdiag_nonneg m).1)
        rwa [Finset.sum_pair hij] at hle
      linarith

theorem isClosed_posSemidef_sdp {ι : Type*} [Finite ι] :
    IsClosed { X : Matrix ι ι ℂ | X.PosSemidef } := by
  have : Fintype ι := Fintype.ofFinite ι
  have heq : { X : Matrix ι ι ℂ | X.PosSemidef } =
      (⋂ i : ι, ⋂ j : ι, { X : Matrix ι ι ℂ | star (X j i) = X i j }) ∩
      (⋂ v : ι → ℂ, { X : Matrix ι ι ℂ | 0 ≤ (star v ⬝ᵥ (X *ᵥ v)).re }) := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hX
      refine ⟨fun i j => ?_, fun v =>
        (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg v)).1⟩
      have := congrFun (congrFun hX.1.eq i) j
      simpa [conjTranspose_apply] using this
    · rintro ⟨hherm, hre⟩
      have hH : X.IsHermitian := by
        ext i j; simp only [conjTranspose_apply]; exact hherm i j
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
      rw [Complex.nonneg_iff]
      refine ⟨hre v, ?_⟩
      have hconj : starRingEnd ℂ (star v ⬝ᵥ (X *ᵥ v)) = star v ⬝ᵥ (X *ᵥ v) := by
        simp only [dotProduct, mulVec, Pi.star_apply, map_sum, map_mul, Complex.star_def,
          RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : starRingEnd ℂ (X j i) = X i j := by
          simpa [Complex.star_def] using hherm i j
        rw [hij]; ring
      exact (Complex.conj_eq_iff_im.mp hconj).symm
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_eq (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
      ((continuous_apply j).comp (continuous_apply i))
  · refine isClosed_iInter fun v => ?_
    have hcont : Continuous (fun X : Matrix ι ι ℂ => (star v ⬝ᵥ (X *ᵥ v)).re) := by
      simp only [dotProduct, mulVec]
      fun_prop
    exact isClosed_le continuous_const hcont

theorem exists_matrix_re_trace_eq {ι : Type*} [Fintype ι]
    (L : (Matrix ι ι ℂ) →ₗ[ℝ] ℝ) :
    ∃ M : Matrix ι ι ℂ, ∀ X : Matrix ι ι ℂ, L X = (M * X).trace.re := by
  classical
  let M : Matrix ι ι ℂ := Matrix.of fun j i =>
    Complex.ofReal (L (Matrix.single i j 1)) -
      Complex.I * Complex.ofReal (L (Matrix.single i j Complex.I))
  refine ⟨M, fun X => ?_⟩
  have hX : X = ∑ i : ι, ∑ j : ι,
      ((X i j).re • Matrix.single i j (1 : ℂ) + (X i j).im • Matrix.single i j Complex.I) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      Complex.real_smul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Complex.re_add_im]
      · intro j _ hjb; simp [hjb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => by simp [hia]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  conv_lhs => rw [hX]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [M, Matrix.of_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem hermitian_re_trace_symmetrize {ι : Type*} [Fintype ι]
    (M X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (M * X).trace.re = (((2⁻¹ : ℂ) • (M + Mᴴ)) * X).trace.re := by
  have h1 : (Mᴴ * X).trace.re = (M * X).trace.re := by
    have hconj : (Mᴴ * X).trace = star (M * X).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hX.eq, trace_mul_comm]
    rw [hconj, Complex.star_def, Complex.conj_re]
  rw [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, smul_eq_mul,
    show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re, h1]
  ring

theorem posSemidef_of_one_kronecker {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [Finite κ] [Nonempty ι] {A : Matrix κ κ ℂ}
    (h : ((1 : Matrix ι ι ℂ) ⊗ₖ A).PosSemidef) :
    A.PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hH : A.IsHermitian := by
    ext j k
    have := congrFun (congrFun h.1.eq (i₀, j)) (i₀, k)
    simpa [conjTranspose_apply, kroneckerMap_apply] using this
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  let w : ι × κ → ℂ := fun p => if p.1 = i₀ then v p.2 else 0
  have hw := h.dotProduct_mulVec_nonneg w
  have heq : star w ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ A) *ᵥ w) = star v ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Pi.star_apply, w]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi; simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rwa [heq] at hw

theorem posSemidef_of_kronecker_one {ι κ : Type*} [Finite ι]
    [Finite κ] [DecidableEq κ] [Nonempty κ] {A : Matrix ι ι ℂ}
    (h : (A ⊗ₖ (1 : Matrix κ κ ℂ)).PosSemidef) :
    A.PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hH : A.IsHermitian := by
    ext i j
    have := congrFun (congrFun h.1.eq (i, k₀)) (j, k₀)
    simpa [conjTranspose_apply, kroneckerMap_apply] using this
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  let w : ι × κ → ℂ := fun p => if p.2 = k₀ then v p.1 else 0
  have hw := h.dotProduct_mulVec_nonneg w
  have heq : star w ⬝ᵥ ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ w) = star v ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Pi.star_apply, w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k₀]
    · simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rwa [heq] at hw

theorem posSemidef_sub_ge_zero {ι : Type*}
    {A B : Matrix ι ι ℂ} (hsub : (A - B).PosSemidef) (hB : B.PosSemidef) :
    A.PosSemidef := by
  have heq : A = (A - B) + B := by abel
  rw [heq]; exact hsub.add hB

private theorem liftA_apply' {A M B : Type} [DecidableEq B] (U : Matrix (A × M) (A × M) ℂ)
    (x y : A × (M × B)) :
    liftA U x y = if x.2.2 = y.2.2 then U (x.1, x.2.1) (y.1, y.2.1) else 0 :=
  liftA_apply U x y

theorem partialTraceLeft_applyMat_liftA {A M B : Type} [Fintype A] [DecidableEq A]
    [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    (U : Matrix (A × M) (A × M) ℂ) (hU : U ∈ unitaryGroup (A × M) ℂ)
    (ψ : EuclideanSpace ℂ (A × (M × B))) :
    partialTraceLeft (partialTraceLeft (pureState (applyMat (liftA U) ψ))) =
      partialTraceLeft (partialTraceLeft (pureState ψ)) := by
  ext b₁ b₂
  simp only [partialTraceLeft_apply, pureState_apply, applyMat_apply, mulVec, dotProduct,
    Fintype.sum_prod_type, liftA_apply']
  have h1 : ∀ a : A, ∀ m : M,
      (∑ a' : A, ∑ m' : M, ∑ b' : B,
        (if b₁ = b' then U (a, m) (a', m') else 0) * ψ.ofLp (a', m', b')) =
      ∑ a' : A, ∑ m' : M, U (a, m) (a', m') * ψ.ofLp (a', m', b₁) := by
    intro a m
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : ∀ a : A, ∀ m : M,
      (∑ a' : A, ∑ m' : M, ∑ b' : B,
        (if b₂ = b' then U (a, m) (a', m') else 0) * ψ.ofLp (a', m', b')) =
      ∑ a' : A, ∑ m' : M, U (a, m) (a', m') * ψ.ofLp (a', m', b₂) := by
    intro a m
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_eq_single b₂]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [h1, h2]
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  let f₁ : A × M → ℂ := fun p => ψ.ofLp (p.1, p.2, b₁)
  let f₂ : A × M → ℂ := fun p => ψ.ofLp (p.1, p.2, b₂)
  have hL : (∑ m : M, ∑ a : A,
        (∑ a' : A, ∑ m' : M, U (a, m) (a', m') * ψ.ofLp (a', m', b₁)) *
        star (∑ a' : A, ∑ m' : M, U (a, m) (a', m') * ψ.ofLp (a', m', b₂))) =
      star (U *ᵥ f₂) ⬝ᵥ (U *ᵥ f₁) := by
    rw [Finset.sum_comm]
    simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, f₁, f₂]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hR : (∑ m : M, ∑ a : A, ψ.ofLp (a, m, b₁) * star (ψ.ofLp (a, m, b₂))) =
      star f₂ ⬝ᵥ f₁ := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    simp only [dotProduct, Pi.star_apply, f₁, f₂]
    refine Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [hL, hR, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU', Matrix.vecMul_one]

theorem partialTraceLeft_applyMat_liftB {A M B : Type} [Fintype A] [DecidableEq A]
    [Fintype M] [Fintype B]
    (U : Matrix (M × B) (M × B) ℂ) (ψ : EuclideanSpace ℂ (A × (M × B))) :
    partialTraceLeft (pureState (applyMat (liftB U) ψ)) =
      U * partialTraceLeft (pureState ψ) * Uᴴ := by
  ext mb₁ mb₂
  simp only [partialTraceLeft_apply, pureState_apply, applyMat_apply, liftB_apply, Matrix.mul_apply,
    conjTranspose_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  have h1 : ∀ a : A, ∀ mb : M × B,
      (∑ a' : A, ∑ m' : M, ∑ b' : B,
        (if a = a' then U mb (m', b') else 0) * ψ.ofLp (a', m', b')) =
      ∑ m' : M, ∑ b' : B, U mb (m', b') * ψ.ofLp (a, m', b') := by
    intro a mb
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [Ne.symm ha']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [h1]
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m'' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b'' _ => ?_
  refine Finset.sum_congr rfl fun a _ => by ring

theorem partialTraceRight_applyMat_liftB {A M B : Type} [Fintype A] [DecidableEq A]
    [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    (U : Matrix (M × B) (M × B) ℂ) (hU : U ∈ unitaryGroup (M × B) ℂ)
    (ψ : EuclideanSpace ℂ (A × (M × B))) :
    partialTraceRight (pureState (applyMat (liftB U) ψ)) =
      partialTraceRight (pureState ψ) := by
  ext a₁ a₂
  simp only [partialTraceRight_apply, pureState_apply, applyMat_apply, liftB_apply, mulVec,
    dotProduct, Fintype.sum_prod_type]
  have h1 : ∀ a : A, ∀ mb : M × B,
      (∑ a' : A, ∑ m' : M, ∑ b' : B,
        (if a = a' then U mb (m', b') else 0) * ψ.ofLp (a', m', b')) =
      ∑ m' : M, ∑ b' : B, U mb (m', b') * ψ.ofLp (a, m', b') := by
    intro a mb
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [Ne.symm ha']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [h1]
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  let f₁ : M × B → ℂ := fun p => ψ.ofLp (a₁, p)
  let f₂ : M × B → ℂ := fun p => ψ.ofLp (a₂, p)
  have hL : (∑ m : M, ∑ b : B,
        (∑ m' : M, ∑ b' : B, U (m, b) (m', b') * ψ.ofLp (a₁, m', b')) *
        star (∑ m' : M, ∑ b' : B, U (m, b) (m', b') * ψ.ofLp (a₂, m', b'))) =
      star (U *ᵥ f₂) ⬝ᵥ (U *ᵥ f₁) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, f₁, f₂]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hR : (∑ m : M, ∑ b : B, ψ.ofLp (a₁, m, b) * star (ψ.ofLp (a₂, m, b))) =
      star f₂ ⬝ᵥ f₁ := by
    rw [← Fintype.sum_prod_type']
    simp only [dotProduct, Pi.star_apply, f₁, f₂]
    refine Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [hL, hR, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU', Matrix.vecMul_one]

/-- Re-associate `(A × (M × B))` to `((A × M) × B)` as a state vector. -/
noncomputable def assocState {A M B : Type}
    (ψ : EuclideanSpace ℂ (A × (M × B))) : EuclideanSpace ℂ ((A × M) × B) :=
  WithLp.toLp 2 fun p => ψ.ofLp (p.1.1, p.1.2, p.2)

theorem assocState_apply {A M B : Type}
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : A) (m : M) (b : B) :
    (assocState ψ).ofLp ((a, m), b) = ψ.ofLp (a, m, b) := by
  rfl

theorem partialTraceRight_assocState_applyMat_liftA {A M B : Type} [Fintype A]
    [Fintype M] [Fintype B] [DecidableEq B]
    (U : Matrix (A × M) (A × M) ℂ) (ψ : EuclideanSpace ℂ (A × (M × B))) :
    partialTraceRight (pureState (assocState (applyMat (liftA U) ψ))) =
      U * partialTraceRight (pureState (assocState ψ)) * Uᴴ := by
  ext am₁ am₂
  simp only [partialTraceRight_apply, pureState_apply, assocState, applyMat_apply, Matrix.mul_apply,
    conjTranspose_apply, mulVec, dotProduct, Fintype.sum_prod_type, liftA_apply']
  have h1 : ∀ am : A × M, ∀ b : B,
      (∑ a' : A, ∑ m' : M, ∑ b' : B,
        (if b = b' then U am (a', m') else 0) * ψ.ofLp (a', m', b')) =
      ∑ a' : A, ∑ m' : M, U am (a', m') * ψ.ofLp (a', m', b) := by
    intro am b
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [h1]
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a'' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m'' _ => ?_
  refine Finset.sum_congr rfl fun b _ => by ring

theorem partialTraceRight_partialTraceRight_assoc {A M B : Type} [Fintype M]
    [Fintype B] (ψ : EuclideanSpace ℂ (A × (M × B))) :
    partialTraceRight (partialTraceRight (pureState (assocState ψ))) =
      partialTraceRight (pureState ψ) := by
  ext a₁ a₂
  simp only [partialTraceRight_apply, pureState_apply, assocState, Fintype.sum_prod_type]

theorem partialTraceLeft_pureState_prodState {ι κ : Type*} [Fintype ι]
    (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) (v : EuclideanSpace ℂ κ) :
    partialTraceLeft (pureState (prodState u v)) = pureState v := by
  ext k₁ k₂
  simp only [partialTraceLeft_apply, pureState_apply, prodState_apply, star_mul]
  have h1 : (∑ i : ι, u.ofLp i * v.ofLp k₁ * (star (v.ofLp k₂) * star (u.ofLp i))) =
      (∑ i : ι, u.ofLp i * star (u.ofLp i)) * (v.ofLp k₁ * star (v.ofLp k₂)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  have hsum : (∑ i : ι, u.ofLp i * star (u.ofLp i)) = 1 := by
    have hsq : (∑ i : ι, ‖u.ofLp i‖ ^ 2) = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
    have hC := congrArg Complex.ofReal hsq
    push_cast at hC
    rw [← hC]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hsum, one_mul]

theorem partialTraceRight_pureState_prodState {ι κ : Type*} [Fintype κ]
    (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) (hv : ‖v‖ = 1) :
    partialTraceRight (pureState (prodState u v)) = pureState u := by
  ext i₁ i₂
  simp only [partialTraceRight_apply, pureState_apply, prodState_apply, star_mul]
  have h1 : (∑ k : κ, u.ofLp i₁ * v.ofLp k * (star (v.ofLp k) * star (u.ofLp i₂))) =
      (∑ k : κ, v.ofLp k * star (v.ofLp k)) * (u.ofLp i₁ * star (u.ofLp i₂)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  have hsum : (∑ k : κ, v.ofLp k * star (v.ofLp k)) = 1 := by
    have hsq : (∑ k : κ, ‖v.ofLp k‖ ^ 2) = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
    have hC := congrArg Complex.ofReal hsq
    push_cast at hC
    rw [← hC]
    refine Finset.sum_congr rfl fun k _ => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hsum, one_mul]

/-- Canonical purification `|φ⟩ ∈ ℂ^(κ × κ)` of a PSD matrix `ρ : Matrix κ κ ℂ` with
`partialTraceLeft (pureState φ) = ρ`. -/
noncomputable def psdPurificationLeft {κ : Type} [Fintype κ] [DecidableEq κ]
    (ρ : Matrix κ κ ℂ) : EuclideanSpace ℂ (κ × κ) :=
  WithLp.toLp 2 fun ab => (CFC.sqrt ρ) ab.2 ab.1

theorem partialTraceLeft_psdPurificationLeft {κ : Type} [Fintype κ] [DecidableEq κ]
    {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) :
    partialTraceLeft (pureState (psdPurificationLeft ρ)) = ρ := by
  have hsq : CFC.sqrt ρ * (CFC.sqrt ρ)ᴴ = ρ := by
    have hh : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1.eq
    rw [hh]
    exact CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)
  ext b₁ b₂
  conv_rhs => rw [← hsq]
  simp only [partialTraceLeft_apply, pureState_apply, psdPurificationLeft, Matrix.mul_apply,
    conjTranspose_apply]

/-- Canonical purification `|φ⟩ ∈ ℂ^(κ × κ)` of a PSD matrix `ρ : Matrix κ κ ℂ` with
`partialTraceRight (pureState φ) = ρ`. -/
noncomputable def psdPurificationRight {κ : Type} [Fintype κ] [DecidableEq κ]
    (ρ : Matrix κ κ ℂ) : EuclideanSpace ℂ (κ × κ) :=
  WithLp.toLp 2 fun ab => (CFC.sqrt ρ) ab.1 ab.2

theorem partialTraceRight_psdPurificationRight {κ : Type} [Fintype κ] [DecidableEq κ]
    {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) :
    partialTraceRight (pureState (psdPurificationRight ρ)) = ρ := by
  have hsq : CFC.sqrt ρ * (CFC.sqrt ρ)ᴴ = ρ := by
    have hh : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1.eq
    rw [hh]
    exact CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)
  ext a₁ a₂
  conv_rhs => rw [← hsq]
  simp only [partialTraceRight_apply, pureState_apply, psdPurificationRight, Matrix.mul_apply,
    conjTranspose_apply]

/-- Local unitary equivalence on `(A × M)` given equal reduced density matrices on `B`. -/
theorem exists_liftA_unitary_of_partialTraceLeft_eq {A M B : Type} [Fintype A]
    [DecidableEq A] [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    (ψ φ : EuclideanSpace ℂ (A × (M × B)))
    (h : partialTraceLeft (partialTraceLeft (pureState ψ)) =
      partialTraceLeft (partialTraceLeft (pureState φ))) :
    ∃ U ∈ unitaryGroup (A × M) ℂ, applyMat (liftA U) ψ = φ := by
  let ψs : EuclideanSpace ℂ (B × (A × M)) := WithLp.toLp 2 fun p => ψ.ofLp (p.2.1, p.2.2, p.1)
  let φs : EuclideanSpace ℂ (B × (A × M)) := WithLp.toLp 2 fun p => φ.ofLp (p.2.1, p.2.2, p.1)
  have hpt : partialTraceRight (pureState ψs) = partialTraceRight (pureState φs) := by
    ext b₁ b₂
    have h' := congrFun (congrFun h b₁) b₂
    simp only [partialTraceRight_apply, partialTraceLeft_apply, pureState_apply, ψs, φs,
      Fintype.sum_prod_type] at h' ⊢
    rw [Finset.sum_comm]; exact h'.trans Finset.sum_comm
  rcases Cslib.Quantum.exists_localUnitary_of_partialTraceRight_eq ψs φs hpt with ⟨U, hU, hUeq⟩
  refine ⟨U, hU, ?_⟩
  ext ⟨a, m, b⟩
  have h1 := congrFun (congrArg WithLp.ofLp hUeq) (b, a, m)
  simp only [φs, ψs, applyMat_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, liftA_apply'] at h1 ⊢
  rw [← h1]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro b' _ hb'; simp [Ne.symm hb']
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Local unitary equivalence on `(M × B)` given equal reduced density matrices on `A`. -/
theorem exists_liftB_unitary_of_partialTraceRight_eq {A M B : Type} [Fintype A]
    [DecidableEq A] [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    (ψ φ : EuclideanSpace ℂ (A × (M × B)))
    (h : partialTraceRight (pureState ψ) = partialTraceRight (pureState φ)) :
    ∃ U ∈ unitaryGroup (M × B) ℂ, applyMat (liftB U) ψ = φ :=
  Cslib.Quantum.exists_localUnitary_of_partialTraceRight_eq ψ φ h

/-! ### Coherent Naimark POVM Dilation Unitary -/

private theorem povmDilation_exists_basis {Out H : Type} [Fintype Out]
    [Fintype H] [DecidableEq H] (M : POVM Out H) (o₀ : Out) :
    ∃ b : OrthonormalBasis (H × Out) ℂ (EuclideanSpace ℂ (H × Out)),
      ∀ a : H, b (a, o₀) = WithLp.toLp 2 fun ho => (CFC.sqrt (M.effect ho.2)) ho.1 a := by
  classical
  let K : Out → Matrix H H ℂ := fun o => CFC.sqrt (M.effect o)
  let v : H × Out → EuclideanSpace ℂ (H × Out) := fun p =>
    WithLp.toLp 2 fun ho => K ho.2 ho.1 p.1
  let s : Set (H × Out) := { p | p.2 = o₀ }
  have hv_ortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨⟨a₁, o₁⟩, ho₁⟩ ⟨⟨a₂, o₂⟩, ho₂⟩
    simp only [Set.domRestrict_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.star_apply, v, Fintype.sum_prod_type]
    have hK_herm : ∀ o : Out, (K o)ᴴ = K o := fun o =>
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M.effect o))).1.eq
    have hK_sq : ∀ o : Out, (K o)ᴴ * K o = M.effect o := fun o => by
      rw [hK_herm o]
      exact CFC.sqrt_mul_sqrt_self (M.effect o)
        (Matrix.nonneg_iff_posSemidef.mpr (M.posSemidef o))
    have hsum : (∑ h : H, ∑ o : Out, K o h a₂ * star (K o h a₁)) =
        (∑ o : Out, M.effect o) a₁ a₂ := by
      rw [Finset.sum_comm, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [← hK_sq o, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [conjTranspose_apply]; ring
    rw [hsum, M.sum_effect, Matrix.one_apply]
    have ho : o₁ = o₂ := ho₁.trans ho₂.symm
    by_cases ha : a₁ = a₂
    · subst ha ho; simp
    · have hne : (⟨(a₁, o₁), ho₁⟩ : s) ≠ ⟨(a₂, o₂), ho₂⟩ := fun heq =>
        ha (Prod.mk.inj (congrArg Subtype.val heq)).1
      simp [ha, hne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (H × Out)) = Fintype.card (H × Out) :=
    finrank_euclideanSpace
  rcases hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard with ⟨b, hb⟩
  exact ⟨b, fun a => hb (a, o₀) rfl⟩

/-- Coherent Naimark dilation unitary on `H × Out` for any finite-outcome POVM `M : POVM Out H`,
mapping `|ψ⟩ ⊗ |o₀⟩` to `∑ o, (√(M.effect o) |ψ⟩) ⊗ |o⟩`. -/
noncomputable def povmDilationUnitary {Out H : Type} [Fintype Out]
    [Fintype H] [DecidableEq H] (M : POVM Out H) (o₀ : Out) :
    Matrix (H × Out) (H × Out) ℂ :=
  Matrix.of fun row col => (Classical.choose (povmDilation_exists_basis M o₀) col).ofLp row

theorem povmDilationUnitary_mem_unitaryGroup {Out H : Type} [Fintype Out] [DecidableEq Out]
    [Fintype H] [DecidableEq H] (M : POVM Out H) (o₀ : Out) :
    povmDilationUnitary M o₀ ∈ unitaryGroup (H × Out) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  let b := Classical.choose (povmDilation_exists_basis M o₀)
  ext p₁ p₂
  simp only [povmDilationUnitary, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hin := (orthonormal_iff_ite.mp b.orthonormal) p₁ p₂
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hin
  have hflip : (∑ x : H × Out, star ((b p₁).ofLp x) * (b p₂).ofLp x) =
      ∑ x : H × Out, (b p₂).ofLp x * star ((b p₁).ofLp x) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  change (∑ x : H × Out, star ((b p₁).ofLp x) * (b p₂).ofLp x) = if p₁ = p₂ then 1 else 0
  rw [hflip]
  simpa [Pi.star_apply] using hin

theorem povmDilationUnitary_apply_default {Out H : Type} [Fintype Out]
    [Fintype H] [DecidableEq H] (M : POVM Out H) (o₀ : Out) (h : H) (o : Out) (a : H) :
    povmDilationUnitary M o₀ (h, o) (a, o₀) = (CFC.sqrt (M.effect o)) h a := by
  simp only [povmDilationUnitary, Matrix.of_apply,
    Classical.choose_spec (povmDilation_exists_basis M o₀) a]

/-! ### Kitaev Dual SDP Certificates and Weak Duality -/

/-- Kitaev dual SDP certificate bounding cheating Alice against a target PSD effect `E_B` on Bob's
final register `P.B`. -/
structure KitaevDualAlice {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    (P : TwoPartyProtocol OutA OutB) (E_B : Matrix P.B P.B ℂ) where
  /-- Dual positive semidefinite operators `Z_0, ..., Z_R` on Bob's space `P.B`. -/
  Z : Fin (P.rounds + 1) → Matrix P.B P.B ℂ
  /-- Every dual operator is positive semidefinite. -/
  posSemidef : ∀ k, (Z k).PosSemidef
  /-- Terminal bound `E_B ≤ Z_R`. -/
  final_ge : (Z (Fin.last P.rounds) - E_B).PosSemidef
  /-- Inductive step bound `1_M ⊗ Z_i ≥ U_{B,i}ᴴ (1_M ⊗ Z_{i+1}) U_{B,i}`. -/
  step_ge : ∀ i : Fin P.rounds,
    (((1 : Matrix P.M P.M ℂ) ⊗ₖ Z i.castSucc) -
      (P.unitaryB i)ᴴ * ((1 : Matrix P.M P.M ℂ) ⊗ₖ Z i.succ) * P.unitaryB i).PosSemidef

/-- Objective value `⟨initB | Z_0 | initB⟩` of a Kitaev dual certificate for cheating Alice. -/
@[expose] noncomputable def KitaevDualAlice.obj {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    {P : TwoPartyProtocol OutA OutB} {E_B : Matrix P.B P.B ℂ}
    (D : KitaevDualAlice P E_B) : ℝ :=
  (D.Z 0 * pureState P.initB).trace.re

theorem KitaevDualAlice.obj_eq {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    {P : TwoPartyProtocol OutA OutB} {E_B : Matrix P.B P.B ℂ}
    (D : KitaevDualAlice P E_B) :
    D.obj = (D.Z 0 * pureState P.initB).trace.re :=
  rfl

/-- Kitaev dual SDP certificate bounding cheating Bob against a target PSD effect `E_A` on Alice's
final register `P.A`. -/
structure KitaevDualBob {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    (P : TwoPartyProtocol OutA OutB) (E_A : Matrix P.A P.A ℂ) where
  /-- Dual positive semidefinite operators `W_0, ..., W_{R-1}` on Alice's space `P.A`. -/
  W : Fin P.rounds → Matrix P.A P.A ℂ
  /-- Every dual operator is positive semidefinite. -/
  posSemidef : ∀ k, (W k).PosSemidef
  /-- Terminal bound `E_A ≤ W_{R-1}` when `P.rounds > 0`. -/
  final_ge : ∀ (h : 0 < P.rounds),
    (W ⟨P.rounds - 1, Nat.sub_lt h Nat.one_pos⟩ - E_A).PosSemidef
  /-- Inductive step bound `W_i ⊗ 1_M ≥ U_{A,i+1}ᴴ (W_{i+1} ⊗ 1_M) U_{A,i+1}`. -/
  step_ge : ∀ (i : ℕ) (hi : i + 1 < P.rounds),
    ((W ⟨i, Nat.lt_of_succ_lt hi⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) -
      (P.unitaryA ⟨i + 1, hi⟩)ᴴ *
        (W ⟨i + 1, hi⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
        P.unitaryA ⟨i + 1, hi⟩).PosSemidef

/-- Objective value of a Kitaev dual certificate for cheating Bob. -/
@[expose] noncomputable def KitaevDualBob.obj {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    {P : TwoPartyProtocol OutA OutB} {E_A : Matrix P.A P.A ℂ}
    (D : KitaevDualBob P E_A) : ℝ :=
  if h : 0 < P.rounds then
    ((D.W ⟨0, h⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
      pureState (applyMat (P.unitaryA ⟨0, h⟩) (prodState P.initA P.initM))).trace.re
  else
    (E_A * pureState P.initA).trace.re

theorem KitaevDualBob.obj_eq {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    {P : TwoPartyProtocol OutA OutB} {E_A : Matrix P.A P.A ℂ}
    (D : KitaevDualBob P E_A) :
    D.obj = if h : 0 < P.rounds then
      ((D.W ⟨0, h⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
        pureState (applyMat (P.unitaryA ⟨0, h⟩) (prodState P.initA P.initM))).trace.re
    else
      (E_A * pureState P.initA).trace.re :=
  rfl

theorem KitaevDualBob.obj_pos {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    {P : TwoPartyProtocol OutA OutB} {E_A : Matrix P.A P.A ℂ}
    (D : KitaevDualBob P E_A) (h : 0 < P.rounds) :
    D.obj = ((D.W ⟨0, h⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
      pureState (applyMat (P.unitaryA ⟨0, h⟩) (prodState P.initA P.initM))).trace.re := by
  rw [D.obj_eq]
  simp only [h, ↓reduceDIte]

/-- Weak duality for cheating Alice: any Kitaev dual certificate `D` upper-bounds the marginal
probability of Bob's effect `E_B` under every cheating Alice strategy `S`. -/
theorem aliceCheat_effect_le_dualObj {OutA OutB OutA' : Type} [Fintype OutA] [Fintype OutB]
    [Fintype OutA'] {P : TwoPartyProtocol OutA OutB} {E_B : Matrix P.B P.B ℂ}
    (D : KitaevDualAlice P E_B) (S : CheatingAlice P OutA') :
    (((1 : Matrix P.M P.M ℂ) ⊗ₖ E_B) *
      partialTraceLeft (pureState (P.aliceCheatState S))).trace.re ≤ D.obj := by
  let ψ : ∀ k : ℕ, k ≤ P.rounds → EuclideanSpace ℂ (Fin (S.ancDim + 1) × (P.M × P.B)) :=
    fun k hk =>
      runRounds k (fun i => S.unitaryA ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
        (fun i => P.unitaryB ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
        (prodState S.initA (prodState P.initM P.initB))
  have hstep : ∀ (k : ℕ) (hk : k ≤ P.rounds),
      (D.Z ⟨k, Nat.lt_succ_of_le hk⟩ *
        partialTraceLeft (partialTraceLeft (pureState (ψ k hk)))).trace.re ≤ D.obj := by
    intro k
    induction k with
    | zero =>
      intro hk
      dsimp only [ψ, KitaevDualAlice.obj]
      rw [runRounds_zero, partialTraceLeft_pureState_prodState S.initA S.initA_norm,
        partialTraceLeft_pureState_prodState P.initM P.initM_norm]
      rfl
    | succ k ih =>
      intro hk
      have hk' : k ≤ P.rounds := Nat.le_of_succ_le hk
      have hψsucc : ψ (k + 1) hk =
          applyMat (liftB (P.unitaryB ⟨k, hk⟩))
            (applyMat (liftA (S.unitaryA ⟨k, hk⟩)) (ψ k hk')) := by
        dsimp only [ψ]; rw [runRounds_succ]; rfl
      set ψ' := applyMat (liftA (S.unitaryA ⟨k, hk⟩)) (ψ k hk')
      have hτ_psd : (partialTraceLeft (pureState ψ')).PosSemidef :=
        posSemidef_partialTraceLeft (posSemidef_pureState ψ')
      have hdom := trace_mul_posSemidef_re_nonneg_sdp (D.step_ge ⟨k, hk⟩) hτ_psd
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hdom
      rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at hdom
      have hcyc : (((P.unitaryB ⟨k, hk⟩)ᴴ *
            ((1 : Matrix P.M P.M ℂ) ⊗ₖ D.Z ⟨k + 1, Nat.lt_succ_of_le hk⟩) *
            P.unitaryB ⟨k, hk⟩) * partialTraceLeft (pureState ψ')).trace =
          (((1 : Matrix P.M P.M ℂ) ⊗ₖ D.Z ⟨k + 1, Nat.lt_succ_of_le hk⟩) *
            partialTraceLeft (pureState (ψ (k + 1) hk))).trace := by
        rw [hψsucc, partialTraceLeft_applyMat_liftB, Matrix.mul_assoc, Matrix.mul_assoc,
          trace_mul_comm]
        simp only [Matrix.mul_assoc]
      have hlhs : (D.Z ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
            partialTraceLeft (partialTraceLeft (pureState (ψ (k + 1) hk)))).trace.re =
          (((1 : Matrix P.M P.M ℂ) ⊗ₖ D.Z ⟨k + 1, Nat.lt_succ_of_le hk⟩) *
            partialTraceLeft (pureState (ψ (k + 1) hk))).trace.re := by
        rw [trace_one_kronecker_mul]
      have hrhs : (((1 : Matrix P.M P.M ℂ) ⊗ₖ D.Z ⟨k, Nat.lt_succ_of_le hk'⟩) *
            partialTraceLeft (pureState ψ')).trace.re =
          (D.Z ⟨k, Nat.lt_succ_of_le hk'⟩ *
            partialTraceLeft (partialTraceLeft (pureState (ψ k hk')))).trace.re := by
        rw [trace_one_kronecker_mul, partialTraceLeft_applyMat_liftA _ (S.unitaryA_mem ⟨k, hk⟩)]
      have hle_step : (D.Z ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
            partialTraceLeft (partialTraceLeft (pureState (ψ (k + 1) hk)))).trace.re ≤
          (D.Z ⟨k, Nat.lt_succ_of_le hk'⟩ *
            partialTraceLeft (partialTraceLeft (pureState (ψ k hk')))).trace.re := by
        rw [hlhs, ← hrhs, ← hcyc]
        linarith
      exact hle_step.trans (ih hk')
  have hfin := hstep P.rounds le_rfl
  have hstate : ψ P.rounds le_rfl = P.aliceCheatState S := by
    rw [P.aliceCheatState_eq]
  rw [hstate] at hfin
  have hlast := trace_mul_posSemidef_re_nonneg_sdp D.final_ge
    (posSemidef_partialTraceLeft (posSemidef_partialTraceLeft
      (posSemidef_pureState (P.aliceCheatState S))))
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at hlast
  rw [trace_one_kronecker_mul]
  have hlast_eq : (⟨P.rounds, Nat.lt_succ_self P.rounds⟩ : Fin (P.rounds + 1)) =
      Fin.last P.rounds := rfl
  rw [hlast_eq] at hfin
  linarith

/-- Weak duality for cheating Alice on Bob's marginal outcome `b`. -/
theorem aliceCheatBobMarg_le_dualObj {OutA OutB OutA' : Type} [Fintype OutA] [Fintype OutB]
    [Fintype OutA'] {P : TwoPartyProtocol OutA OutB} {b : OutB}
    (D : KitaevDualAlice P (P.measB.effect b)) (S : CheatingAlice P OutA') :
    P.aliceCheatBobMarg S b ≤ D.obj := by
  have hmarg : P.aliceCheatBobMarg S b =
      (((1 : Matrix P.M P.M ℂ) ⊗ₖ P.measB.effect b) *
        partialTraceLeft (pureState (P.aliceCheatState S))).trace.re := by
    rw [P.aliceCheatBobMarg_eq]
    simp_rw [P.aliceCheatProb_eq]
    exact sum_jointProb_left S.measA P.measB (P.aliceCheatState S) b
  rw [hmarg]
  exact aliceCheat_effect_le_dualObj D S

/-- Weak duality for cheating Bob: any Kitaev dual certificate `D` upper-bounds the marginal
probability of Alice's effect `E_A` under every cheating Bob strategy `S`. -/
theorem bobCheat_effect_le_dualObj {OutA OutB OutB' : Type} [Fintype OutA] [Fintype OutB]
    [Fintype OutB'] {P : TwoPartyProtocol OutA OutB} {E_A : Matrix P.A P.A ℂ}
    (D : KitaevDualBob P E_A) (S : CheatingBob P OutB') :
    (E_A * partialTraceRight (pureState (P.bobCheatState S))).trace.re ≤ D.obj := by
  by_cases hR : 0 < P.rounds
  · let ψ : ∀ k : ℕ, k ≤ P.rounds → EuclideanSpace ℂ (P.A × (P.M × Fin (S.ancDim + 1))) :=
      fun k hk =>
        runRounds k (fun i => P.unitaryA ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
          (fun i => S.unitaryB ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
          (prodState P.initA (prodState P.initM S.initB))
    let ψ' : ∀ k : ℕ, k < P.rounds → EuclideanSpace ℂ (P.A × (P.M × Fin (S.ancDim + 1))) :=
      fun k hk => applyMat (liftA (P.unitaryA ⟨k, hk⟩)) (ψ k (Nat.le_of_lt hk))
    have hstep : ∀ (k : ℕ) (hk : k < P.rounds),
        ((D.W ⟨k, hk⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
          partialTraceRight (pureState (assocState (ψ' k hk)))).trace.re ≤ D.obj := by
      intro k
      induction k with
      | zero =>
        intro hk
        dsimp only [ψ', ψ, KitaevDualBob.obj]
        simp only [hR, ↓reduceDIte]
        rw [runRounds_zero]
        have hassoc : assocState (applyMat (liftA (P.unitaryA ⟨0, hk⟩))
            (prodState P.initA (prodState P.initM S.initB))) =
            prodState (applyMat (P.unitaryA ⟨0, hk⟩) (prodState P.initA P.initM)) S.initB := by
          ext ⟨⟨a, m⟩, b⟩
          simp only [assocState, applyMat_apply, prodState_apply, mulVec, dotProduct,
            Fintype.sum_prod_type, liftA_apply']
          have hinner : ∀ a' : P.A, ∀ m' : P.M,
              (∑ b' : Fin (S.ancDim + 1),
                (if b = b' then P.unitaryA ⟨0, hk⟩ (a, m) (a', m') else 0) *
                  (P.initA.ofLp a' * (P.initM.ofLp m' * S.initB.ofLp b'))) =
              P.unitaryA ⟨0, hk⟩ (a, m) (a', m') * (P.initA.ofLp a' * P.initM.ofLp m') *
                S.initB.ofLp b := by
            intro a' m'
            rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte]; ring
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [hinner, ← Finset.sum_mul]
        rw [hassoc, partialTraceRight_pureState_prodState _ S.initB S.initB_norm]
      | succ k ih =>
        intro hk
        have hk0 : k < P.rounds := Nat.lt_of_succ_lt hk
        have hψk1 : ψ (k + 1) (Nat.le_of_lt hk) =
            applyMat (liftB (S.unitaryB ⟨k, hk0⟩)) (ψ' k hk0) := by
          dsimp only [ψ, ψ']; rw [runRounds_succ]; rfl
        have hτ_psd : (partialTraceRight (pureState (assocState (ψ (k + 1)
            (Nat.le_of_lt hk))))).PosSemidef :=
          posSemidef_partialTraceRight (posSemidef_pureState _)
        have hdom := trace_mul_posSemidef_re_nonneg_sdp (D.step_ge k hk) hτ_psd
        rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at hdom
        have hcyc : (((P.unitaryA ⟨k + 1, hk⟩)ᴴ *
              (D.W ⟨k + 1, hk⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
              P.unitaryA ⟨k + 1, hk⟩) *
            partialTraceRight (pureState (assocState (ψ (k + 1) (Nat.le_of_lt hk))))).trace =
            ((D.W ⟨k + 1, hk⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
              partialTraceRight (pureState (assocState (ψ' (k + 1) hk)))).trace := by
          dsimp only [ψ']
          rw [partialTraceRight_assocState_applyMat_liftA, Matrix.mul_assoc, Matrix.mul_assoc,
            trace_mul_comm]
          simp only [Matrix.mul_assoc]
        have hrhs : ((D.W ⟨k, hk0⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
              partialTraceRight (pureState (assocState (ψ (k + 1) (Nat.le_of_lt hk))))).trace =
            ((D.W ⟨k, hk0⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
              partialTraceRight (pureState (assocState (ψ' k hk0)))).trace := by
          rw [trace_kronecker_one_mul_sdp, trace_kronecker_one_mul_sdp,
            partialTraceRight_partialTraceRight_assoc, partialTraceRight_partialTraceRight_assoc,
            hψk1, partialTraceRight_applyMat_liftB _ (S.unitaryB_mem ⟨k, hk0⟩)]
        have hle_step : ((D.W ⟨k + 1, hk⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
              partialTraceRight (pureState (assocState (ψ' (k + 1) hk)))).trace.re ≤
            ((D.W ⟨k, hk0⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) *
              partialTraceRight (pureState (assocState (ψ' k hk0)))).trace.re := by
          rw [← hcyc, ← hrhs]; linarith
        exact hle_step.trans (ih hk0)
    have hfin := hstep (P.rounds - 1) (Nat.sub_lt hR Nat.one_pos)
    have hstate : P.bobCheatState S =
        applyMat (liftB (S.unitaryB ⟨P.rounds - 1, Nat.sub_lt hR Nat.one_pos⟩))
          (ψ' (P.rounds - 1) (Nat.sub_lt hR Nat.one_pos)) := by
      have hsucc : P.rounds = (P.rounds - 1) + 1 := (Nat.sub_add_cancel hR).symm
      rw [P.bobCheatState_eq, runRounds_cast hsucc, runRounds_succ]
      rfl
    have hpt : partialTraceRight (pureState (P.bobCheatState S)) =
        partialTraceRight (partialTraceRight
          (pureState (assocState (ψ' (P.rounds - 1) (Nat.sub_lt hR Nat.one_pos))))) := by
      rw [hstate, partialTraceRight_applyMat_liftB _ (S.unitaryB_mem _),
        partialTraceRight_partialTraceRight_assoc]
    have hlast := trace_mul_posSemidef_re_nonneg_sdp (D.final_ge hR)
      (posSemidef_partialTraceRight (posSemidef_pureState (P.bobCheatState S)))
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at hlast
    rw [trace_kronecker_one_mul_sdp, ← hpt] at hfin
    linarith
  · have hR0 : P.rounds = 0 := Nat.eq_zero_of_not_pos hR
    dsimp only [KitaevDualBob.obj]
    simp only [hR, ↓reduceDIte]
    have hst : P.bobCheatState S = prodState P.initA (prodState P.initM S.initB) := by
      rw [P.bobCheatState_eq, runRounds_cast hR0, runRounds_zero]
    rw [hst, partialTraceRight_pureState_prodState P.initA (prodState P.initM S.initB)
      (by rw [norm_prodState, P.initM_norm, S.initB_norm, mul_one])]

/-- Weak duality for cheating Bob on Alice's marginal outcome `a`. -/
theorem bobCheatAliceMarg_le_dualObj {OutA OutB OutB' : Type} [Fintype OutA] [Fintype OutB]
    [Fintype OutB'] {P : TwoPartyProtocol OutA OutB} {a : OutA}
    (D : KitaevDualBob P (P.measA.effect a)) (S : CheatingBob P OutB') :
    P.bobCheatAliceMarg S a ≤ D.obj := by
  have hmarg : P.bobCheatAliceMarg S a =
      (P.measA.effect a * partialTraceRight (pureState (P.bobCheatState S))).trace.re := by
    rw [P.bobCheatAliceMarg_eq]
    simp_rw [P.bobCheatProb_eq]
    exact sum_jointProb_right P.measA S.measB (P.bobCheatState S) a
  rw [hmarg]
  exact bobCheat_effect_le_dualObj D S

/-! ### Kitaev Product Inequality on Duals -/

/-- For any Kitaev duals `(D_A, D_B)` for outcomes `b` and `a`, the honest joint probability
`P.honestProb a b` is at most `D_A.obj * D_B.obj`. -/
theorem honestProb_le_dualObj_mul {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    (P : TwoPartyProtocol OutA OutB) (a : OutA) (b : OutB)
    (D_A : KitaevDualAlice P (P.measB.effect b))
    (D_B : KitaevDualBob P (P.measA.effect a)) :
    P.honestProb a b ≤ D_A.obj * D_B.obj := by
  by_cases hR : 0 < P.rounds
  · let ψ : ∀ k : ℕ, k ≤ P.rounds → EuclideanSpace ℂ (P.A × (P.M × P.B)) := fun k hk =>
      runRounds k (fun i => P.unitaryA ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
        (fun i => P.unitaryB ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
        (prodState P.initA (prodState P.initM P.initB))
    let ψ' : ∀ k : ℕ, k < P.rounds → EuclideanSpace ℂ (P.A × (P.M × P.B)) := fun k hk =>
      applyMat (liftA (P.unitaryA ⟨k, hk⟩)) (ψ k (Nat.le_of_lt hk))
    have hstepB : ∀ (k : ℕ) (hk : k < P.rounds),
        ((D_B.W ⟨k, hk⟩ ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k + 1, Nat.succ_lt_succ hk⟩)) *
          pureState (ψ (k + 1) (Nat.succ_le_of_lt hk))).trace.re ≤
        ((D_B.W ⟨k, hk⟩ ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k, Nat.lt_succ_of_lt hk⟩)) *
          pureState (ψ' k hk)).trace.re := by
      intro k hk
      have hdiff : ((D_B.W ⟨k, hk⟩ ⊗ₖ
            ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k, Nat.lt_succ_of_lt hk⟩)) -
          (liftB (P.unitaryB ⟨k, hk⟩))ᴴ *
            (D_B.W ⟨k, hk⟩ ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k + 1, Nat.succ_lt_succ hk⟩)) *
            liftB (P.unitaryB ⟨k, hk⟩)).PosSemidef := by
        have hkron := (D_B.posSemidef ⟨k, hk⟩).kronecker (D_A.step_ge ⟨k, hk⟩)
        convert hkron using 1
        ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
        simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.mul_apply,
          conjTranspose_apply, liftB_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_sub]
        congr 1
        have hinner : ∀ x : P.A, ∀ y : P.M, ∀ z : P.B,
            (∑ x' : P.A, ∑ y' : P.M, ∑ z' : P.B,
              star (if x' = a₁ then P.unitaryB ⟨k, hk⟩ (y', z') (m₁, b₁) else 0) *
                (D_B.W ⟨k, hk⟩ x' x * ((if y' = y then 1 else 0) *
                  D_A.Z ⟨k + 1, Nat.succ_lt_succ hk⟩ z' z))) *
              (if x = a₂ then P.unitaryB ⟨k, hk⟩ (y, z) (m₂, b₂) else 0) =
            if x = a₂ then
              D_B.W ⟨k, hk⟩ a₁ a₂ *
                ((∑ z' : P.B, star (P.unitaryB ⟨k, hk⟩ (y, z') (m₁, b₁)) *
                  D_A.Z ⟨k + 1, Nat.succ_lt_succ hk⟩ z' z) *
                  P.unitaryB ⟨k, hk⟩ (y, z) (m₂, b₂))
            else 0 := by
          intro x y z
          by_cases hx : x = a₂
          · subst hx; simp only [↓reduceIte]
            rw [Finset.sum_eq_single a₁]
            · simp only [↓reduceIte]
              rw [Finset.sum_eq_single y]
              · simp only [↓reduceIte, one_mul, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z' _ => by ring
              · intro y' _ hy'; simp [hy']
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro x' _ hx'; simp [hx']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp [hx]
        simp_rw [hinner]
        rw [Finset.sum_eq_single a₂]
        · simp only [↓reduceIte, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          congr 1
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; simp [hy']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hx; simp [hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hnn := trace_mul_posSemidef_re_nonneg_sdp hdiff (posSemidef_pureState (ψ' k hk))
      rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at hnn
      have hcyc : ((liftB (P.unitaryB ⟨k, hk⟩))ᴴ *
            (D_B.W ⟨k, hk⟩ ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k + 1, Nat.succ_lt_succ hk⟩)) *
            liftB (P.unitaryB ⟨k, hk⟩) * pureState (ψ' k hk)).trace =
          ((D_B.W ⟨k, hk⟩ ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k + 1, Nat.succ_lt_succ hk⟩)) *
            pureState (ψ (k + 1) (Nat.succ_le_of_lt hk))).trace := by
        have hst : pureState (ψ (k + 1) (Nat.succ_le_of_lt hk)) =
            liftB (P.unitaryB ⟨k, hk⟩) * pureState (ψ' k hk) * (liftB (P.unitaryB ⟨k, hk⟩))ᴴ := by
          have h1 : ψ (k + 1) (Nat.succ_le_of_lt hk) =
              applyMat (liftB (P.unitaryB ⟨k, hk⟩)) (ψ' k hk) := by
            dsimp only [ψ, ψ']; rw [runRounds_succ]; rfl
          rw [h1]; exact pureState_applyMat_sdp (liftB (P.unitaryB ⟨k, hk⟩)) (ψ' k hk)
        rw [hst, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [hcyc] at hnn; linarith
    have hstepA : ∀ (k : ℕ) (hk : k + 1 < P.rounds),
        ((D_B.W ⟨k + 1, hk⟩ ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) *
          pureState (ψ' (k + 1) hk)).trace.re ≤
        ((D_B.W ⟨k, Nat.lt_of_succ_lt hk⟩ ⊗ₖ
          ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) *
          pureState (ψ (k + 1) (Nat.le_of_lt hk))).trace.re := by
      intro k hk
      let e : (P.A × (P.M × P.B)) ≃ ((P.A × P.M) × P.B) := (Equiv.prodAssoc P.A P.M P.B).symm
      have hdiff : ((D_B.W ⟨k, Nat.lt_of_succ_lt hk⟩ ⊗ₖ
            ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) -
          (liftA (P.unitaryA ⟨k + 1, hk⟩))ᴴ *
            (D_B.W ⟨k + 1, hk⟩ ⊗ₖ
              ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) *
            liftA (P.unitaryA ⟨k + 1, hk⟩)).PosSemidef := by
        have hkron := ((D_B.step_ge k hk).kronecker
          (D_A.posSemidef ⟨k + 1, Nat.lt_succ_of_lt hk⟩)).submatrix e
        convert hkron using 1
        ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
        simp only [Matrix.sub_apply, submatrix_apply, kroneckerMap_apply, e,
          Equiv.prodAssoc_symm_apply, Matrix.mul_apply, conjTranspose_apply,
          Fintype.sum_prod_type, Matrix.one_apply, sub_mul, liftA_apply']
        congr 1
        · ring
        · have h1 : ∀ x : P.A, ∀ y : P.M, ∀ z : P.B,
              (∑ x' : P.A, ∑ y' : P.M, ∑ z' : P.B,
                star (if z' = b₁ then P.unitaryA ⟨k + 1, hk⟩ (x', y') (a₁, m₁) else 0) *
                  (D_B.W ⟨k + 1, hk⟩ x' x * ((if y' = y then 1 else 0) *
                    D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩ z' z))) *
                (if z = b₂ then P.unitaryA ⟨k + 1, hk⟩ (x, y) (a₂, m₂) else 0) =
              if z = b₂ then
                (∑ x' : P.A, star (P.unitaryA ⟨k + 1, hk⟩ (x', y) (a₁, m₁)) *
                  D_B.W ⟨k + 1, hk⟩ x' x) *
                  P.unitaryA ⟨k + 1, hk⟩ (x, y) (a₂, m₂) *
                  D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩ b₁ b₂
              else 0 := by
            intro x y z
            by_cases hz : z = b₂
            · subst z; simp only [↓reduceIte]
              have hinner : ∀ x' : P.A,
                  (∑ y' : P.M, ∑ z' : P.B,
                    star (if z' = b₁ then P.unitaryA ⟨k + 1, hk⟩ (x', y') (a₁, m₁) else 0) *
                      (D_B.W ⟨k + 1, hk⟩ x' x * ((if y' = y then 1 else 0) *
                        D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩ z' b₂))) =
                  star (P.unitaryA ⟨k + 1, hk⟩ (x', y) (a₁, m₁)) * D_B.W ⟨k + 1, hk⟩ x' x *
                    D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩ b₁ b₂ := by
                intro x'
                rw [Finset.sum_eq_single y]
                · rw [Finset.sum_eq_single b₁]
                  · simp only [↓reduceIte, one_mul]; ring
                  · intro z' _ hz'; simp only [hz', ↓reduceIte, star_zero, zero_mul]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro y' _ hy'
                  refine Finset.sum_eq_zero fun z' _ => by
                    simp only [hy', ↓reduceIte, zero_mul, mul_zero]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              simp_rw [hinner, ← Finset.sum_mul]; ring
            · simp only [hz, ↓reduceIte, mul_zero]
          simp_rw [h1]
          have h2 : ∀ x : P.A, ∀ y : P.M,
              (∑ z : P.B, if z = b₂ then
                (∑ x' : P.A, star (P.unitaryA ⟨k + 1, hk⟩ (x', y) (a₁, m₁)) *
                  D_B.W ⟨k + 1, hk⟩ x' x) *
                  P.unitaryA ⟨k + 1, hk⟩ (x, y) (a₂, m₂) *
                  D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩ b₁ b₂
              else 0) =
              ((∑ x' : P.A, star (P.unitaryA ⟨k + 1, hk⟩ (x', y) (a₁, m₁)) *
                D_B.W ⟨k + 1, hk⟩ x' x) *
                P.unitaryA ⟨k + 1, hk⟩ (x, y) (a₂, m₂)) *
                D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩ b₁ b₂ := by
            intro x y; rw [Finset.sum_eq_single b₂]
            · simp only [↓reduceIte]
            · intro z _ hz; simp only [hz, ↓reduceIte]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [h2, ← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_eq_single y]
          · simp only [↓reduceIte, mul_one]
          · intro y' _ hy'; simp only [hy', ↓reduceIte, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      have hnn := trace_mul_posSemidef_re_nonneg_sdp hdiff
        (posSemidef_pureState (ψ (k + 1) (Nat.le_of_lt hk)))
      rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at hnn
      have hcyc : ((liftA (P.unitaryA ⟨k + 1, hk⟩))ᴴ *
            (D_B.W ⟨k + 1, hk⟩ ⊗ₖ
              ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) *
            liftA (P.unitaryA ⟨k + 1, hk⟩) *
            pureState (ψ (k + 1) (Nat.le_of_lt hk))).trace =
          ((D_B.W ⟨k + 1, hk⟩ ⊗ₖ
            ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩)) *
            pureState (ψ' (k + 1) hk)).trace := by
        have hst : pureState (ψ' (k + 1) hk) =
            liftA (P.unitaryA ⟨k + 1, hk⟩) * pureState (ψ (k + 1) (Nat.le_of_lt hk)) *
              (liftA (P.unitaryA ⟨k + 1, hk⟩))ᴴ :=
          pureState_applyMat_sdp (liftA (P.unitaryA ⟨k + 1, hk⟩)) _
        rw [hst, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [hcyc] at hnn; linarith
    have hind : ∀ (k : ℕ) (hk : k < P.rounds),
        ((D_B.W ⟨k, hk⟩ ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z ⟨k + 1, Nat.succ_lt_succ hk⟩)) *
          pureState (ψ (k + 1) (Nat.succ_le_of_lt hk))).trace.re ≤ D_A.obj * D_B.obj := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine (hstepB 0 hk).trans ?_
        let v₀ := applyMat (P.unitaryA ⟨0, hk⟩) (prodState P.initA P.initM)
        have hψ0 : ∀ a m b', (ψ' 0 hk).ofLp (a, m, b') = v₀.ofLp (a, m) * P.initB.ofLp b' := by
          intro a m b'
          dsimp only [ψ', ψ, v₀]
          rw [runRounds_zero]
          simp only [applyMat_apply, prodState_apply, mulVec, dotProduct, Fintype.sum_prod_type,
            liftA_apply']
          have h1 : ∀ a' : P.A, ∀ m' : P.M,
              (∑ b'' : P.B, (if b' = b'' then P.unitaryA ⟨0, hk⟩ (a, m) (a', m') else 0) *
                (P.initA.ofLp a' * (P.initM.ofLp m' * P.initB.ofLp b''))) =
              P.unitaryA ⟨0, hk⟩ (a, m) (a', m') * (P.initA.ofLp a' * P.initM.ofLp m') *
                P.initB.ofLp b' := by
            intro a' m'; rw [Finset.sum_eq_single b']
            · simp only [↓reduceIte]; ring
            · intro b'' _ hb''; simp [Ne.symm hb'']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [h1, ← Finset.sum_mul]
        have hfac : ((D_B.W ⟨0, hk⟩ ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z 0)) *
              pureState (ψ' 0 hk)).trace =
            (D_A.Z 0 * pureState P.initB).trace *
              ((D_B.W ⟨0, hk⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) * pureState v₀).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
            kroneckerMap_apply, pureState_apply, hψ0, star_mul]
          have h1 : ∀ (a₁ a₂ : P.A) (m₁ m₂ : P.M) (b₁ b₂ : P.B),
              D_B.W ⟨0, hk⟩ a₁ a₂ * ((1 : Matrix P.M P.M ℂ) m₁ m₂ * D_A.Z 0 b₁ b₂) *
                (v₀.ofLp (a₂, m₂) * P.initB.ofLp b₂ *
                  (star (P.initB.ofLp b₁) * star (v₀.ofLp (a₁, m₁)))) =
              (D_A.Z 0 b₁ b₂ * (P.initB.ofLp b₂ * star (P.initB.ofLp b₁))) *
              (D_B.W ⟨0, hk⟩ a₁ a₂ * (1 : Matrix P.M P.M ℂ) m₁ m₂ *
                (v₀.ofLp (a₂, m₂) * star (v₀.ofLp (a₁, m₁)))) := fun _ _ _ _ _ _ => by ring
          simp_rw [h1]
          have hpull : ∀ (f : P.B → P.B → ℂ) (g : P.A → P.M → P.A → P.M → ℂ),
              (∑ a₁ : P.A, ∑ m₁ : P.M, ∑ b₁ : P.B, ∑ a₂ : P.A, ∑ m₂ : P.M, ∑ b₂ : P.B,
                f b₁ b₂ * g a₁ m₁ a₂ m₂) =
              (∑ b₁ : P.B, ∑ b₂ : P.B, f b₁ b₂) *
              (∑ a₁ : P.A, ∑ m₁ : P.M, ∑ a₂ : P.A, ∑ m₂ : P.M, g a₁ m₁ a₂ m₂) := by
            intro f g
            have hinner : ∀ a₁ m₁ b₁,
                (∑ a₂ : P.A, ∑ m₂ : P.M, ∑ b₂ : P.B, f b₁ b₂ * g a₁ m₁ a₂ m₂) =
                (∑ b₂ : P.B, f b₁ b₂) * (∑ a₂ : P.A, ∑ m₂ : P.M, g a₁ m₁ a₂ m₂) := by
              intro a₁ m₁ b₁
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
          exact hpull
            (fun b₁ b₂ => D_A.Z 0 b₁ b₂ * (P.initB.ofLp b₂ * star (P.initB.ofLp b₁)))
            (fun a₁ m₁ a₂ m₂ => D_B.W ⟨0, hk⟩ a₁ a₂ * (1 : Matrix P.M P.M ℂ) m₁ m₂ *
              (v₀.ofLp (a₂, m₂) * star (v₀.ofLp (a₁, m₁))))
        have hre1 : (D_A.Z 0 * pureState P.initB).trace.im = 0 :=
          ((Complex.nonneg_iff.mp ((D_A.posSemidef 0).trace_mul_nonneg
            (posSemidef_pureState P.initB))).2).symm
        have hre2 : ((D_B.W ⟨0, hk⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) * pureState v₀).trace.im = 0 :=
          ((Complex.nonneg_iff.mp (((D_B.posSemidef ⟨0, hk⟩).kronecker
            PosSemidef.one).trace_mul_nonneg (posSemidef_pureState v₀))).2).symm
        have hmul_re : ((D_B.W ⟨0, hk⟩ ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z 0)) *
              pureState (ψ' 0 hk)).trace.re =
            (D_A.Z 0 * pureState P.initB).trace.re *
              ((D_B.W ⟨0, hk⟩ ⊗ₖ (1 : Matrix P.M P.M ℂ)) * pureState v₀).trace.re := by
          rw [hfac, Complex.mul_re, hre1, hre2]; ring
        have hZ0 : D_A.Z ⟨0, Nat.lt_succ_of_lt hk⟩ = D_A.Z 0 := rfl
        rw [hZ0, hmul_re]
        dsimp only [KitaevDualAlice.obj, KitaevDualBob.obj, v₀]
        simp only [hR, ↓reduceDIte]
        exact le_rfl
      | succ k ih =>
        intro hk
        exact ((hstepB (k + 1) hk).trans (hstepA k hk)).trans (ih (Nat.lt_of_succ_lt hk))
    have hfin := hind (P.rounds - 1) (Nat.sub_lt hR Nat.one_pos)
    have hsucc : P.rounds - 1 + 1 = P.rounds := Nat.sub_add_cancel hR
    have hfinal : ψ (P.rounds - 1 + 1) (Nat.succ_le_of_lt (Nat.sub_lt hR Nat.one_pos)) =
        P.finalState := by
      rw [P.finalState_eq, P.initState_eq]
      dsimp only [ψ]
      rw [runRounds_cast hsucc]
      rfl
    have htop : ((D_B.W ⟨P.rounds - 1, Nat.sub_lt hR Nat.one_pos⟩ ⊗ₖ
          ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z (Fin.last P.rounds))) -
        (P.measA.effect a ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ P.measB.effect b))).PosSemidef := by
      have h1 : ((D_B.W ⟨P.rounds - 1, Nat.sub_lt hR Nat.one_pos⟩ - P.measA.effect a) ⊗ₖ
          ((1 : Matrix P.M P.M ℂ) ⊗ₖ D_A.Z (Fin.last P.rounds))).PosSemidef :=
        (D_B.final_ge hR).kronecker (PosSemidef.one.kronecker (D_A.posSemidef _))
      have h2 : (P.measA.effect a ⊗ₖ
          ((1 : Matrix P.M P.M ℂ) ⊗ₖ
            (D_A.Z (Fin.last P.rounds) - P.measB.effect b))).PosSemidef :=
        (P.measA.posSemidef a).kronecker (PosSemidef.one.kronecker D_A.final_ge)
      convert h1.add h2 using 1
      ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]; ring
    have hnn := trace_mul_posSemidef_re_nonneg_sdp htop (posSemidef_pureState P.finalState)
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at hnn
    have hprob : P.honestProb a b =
        ((P.measA.effect a ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ P.measB.effect b)) *
          pureState P.finalState).trace.re := by
      rw [P.honestProb_eq, jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
    have hZeq : D_A.Z ⟨P.rounds - 1 + 1, Nat.succ_lt_succ (Nat.sub_lt hR Nat.one_pos)⟩ =
        D_A.Z (Fin.last P.rounds) := by
      congr 1; apply Fin.ext; exact hsucc
    rw [hfinal, hZeq] at hfin
    linarith
  · have hR0 : P.rounds = 0 := Nat.eq_zero_of_not_pos hR
    have hst : P.finalState = prodState P.initA (prodState P.initM P.initB) := by
      rw [P.finalState_eq, P.initState_eq, runRounds_cast hR0, runRounds_zero]
    have hprob : P.honestProb a b =
        (P.measA.effect a * pureState P.initA).trace.re *
        (P.measB.effect b * pureState P.initB).trace.re := by
      rw [P.honestProb_eq, jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect, hst]
      have hfac : ((P.measA.effect a ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ P.measB.effect b)) *
            pureState (prodState P.initA (prodState P.initM P.initB))).trace =
          (P.measA.effect a * pureState P.initA).trace *
          ((1 : Matrix P.M P.M ℂ) * pureState P.initM).trace *
          (P.measB.effect b * pureState P.initB).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          kroneckerMap_apply, pureState_apply, prodState_apply, star_mul]
        have h1 : ∀ (a₁ a₂ : P.A) (m₁ m₂ : P.M) (b₁ b₂ : P.B),
            P.measA.effect a a₁ a₂ * ((1 : Matrix P.M P.M ℂ) m₁ m₂ * P.measB.effect b b₁ b₂) *
              (P.initA.ofLp a₂ * (P.initM.ofLp m₂ * P.initB.ofLp b₂) *
                (star (P.initB.ofLp b₁) * star (P.initM.ofLp m₁) * star (P.initA.ofLp a₁))) =
            (P.measA.effect a a₁ a₂ * (P.initA.ofLp a₂ * star (P.initA.ofLp a₁))) *
            ((1 : Matrix P.M P.M ℂ) m₁ m₂ * (P.initM.ofLp m₂ * star (P.initM.ofLp m₁))) *
            (P.measB.effect b b₁ b₂ * (P.initB.ofLp b₂ * star (P.initB.ofLp b₁))) :=
          fun _ _ _ _ _ _ => by ring
        simp_rw [h1]
        have hpull3 : ∀ (fA : P.A → P.A → ℂ) (fM : P.M → P.M → ℂ) (fB : P.B → P.B → ℂ),
            (∑ a₁ : P.A, ∑ m₁ : P.M, ∑ b₁ : P.B, ∑ a₂ : P.A, ∑ m₂ : P.M, ∑ b₂ : P.B,
              fA a₁ a₂ * fM m₁ m₂ * fB b₁ b₂) =
            (∑ a₁ : P.A, ∑ a₂ : P.A, fA a₁ a₂) *
            (∑ m₁ : P.M, ∑ m₂ : P.M, fM m₁ m₂) *
            (∑ b₁ : P.B, ∑ b₂ : P.B, fB b₁ b₂) := by
          intro fA fM fB
          have hinner : ∀ a₁ m₁ b₁,
              (∑ a₂ : P.A, ∑ m₂ : P.M, ∑ b₂ : P.B, fA a₁ a₂ * fM m₁ m₂ * fB b₁ b₂) =
              (∑ a₂ : P.A, fA a₁ a₂) * (∑ m₂ : P.M, fM m₁ m₂) * (∑ b₂ : P.B, fB b₁ b₂) := by
            intro a₁ m₁ b₁
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        exact hpull3
          (fun a₁ a₂ => P.measA.effect a a₁ a₂ * (P.initA.ofLp a₂ * star (P.initA.ofLp a₁)))
          (fun m₁ m₂ => (1 : Matrix P.M P.M ℂ) m₁ m₂ * (P.initM.ofLp m₂ * star (P.initM.ofLp m₁)))
          (fun b₁ b₂ => P.measB.effect b b₁ b₂ * (P.initB.ofLp b₂ * star (P.initB.ofLp b₁)))
      have hM : ((1 : Matrix P.M P.M ℂ) * pureState P.initM).trace = 1 := by
        rw [Matrix.one_mul, trace_pureState, P.initM_norm]; norm_num
      have hA_im : (P.measA.effect a * pureState P.initA).trace.im = 0 :=
        ((Complex.nonneg_iff.mp ((P.measA.posSemidef a).trace_mul_nonneg
          (posSemidef_pureState P.initA))).2).symm
      have hB_im : (P.measB.effect b * pureState P.initB).trace.im = 0 :=
        ((Complex.nonneg_iff.mp ((P.measB.posSemidef b).trace_mul_nonneg
          (posSemidef_pureState P.initB))).2).symm
      rw [hfac, hM, mul_one, Complex.mul_re, hA_im, hB_im]; ring
    have hB_le : (P.measB.effect b * pureState P.initB).trace.re ≤ D_A.obj := by
      have hZ0 : D_A.Z (Fin.last P.rounds) = D_A.Z 0 := by
        congr 1; apply Fin.ext; simp [hR0]
      have hnn := trace_mul_posSemidef_re_nonneg_sdp (hZ0 ▸ D_A.final_ge)
        (posSemidef_pureState P.initB)
      rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at hnn
      dsimp only [KitaevDualAlice.obj]; linarith
    have hA_nn : 0 ≤ (P.measA.effect a * pureState P.initA).trace.re :=
      trace_mul_posSemidef_re_nonneg_sdp (P.measA.posSemidef a) (posSemidef_pureState P.initA)
    dsimp only [KitaevDualBob.obj]
    simp only [hR, ↓reduceDIte]
    rw [hprob, mul_comm]
    exact mul_le_mul_of_nonneg_right hB_le hA_nn

end Papers.arxiv_2507_04015
