module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.QSKEToEFIPOVM
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Spectral Distinguishability and Circuit Loop Helpers for `QSKE → EFIPair`

This module proves the trace-distance lower bound and exact circuit-semantics loop lemmas used to
construct an `EFIPair` from any `QSKE` scheme (`cor:QQQ_OWSG_EFI`, `TQC:MorYam24`, Section 5 of
`arXiv:2506.19542`).

## Main results

* `Papers.arxiv_2506_19542.efi_traceDistance_ge`: trace-distance lower bound for EFI mixtures.
* `Papers.arxiv_2506_19542.traceSuffix_swap_zero_slot`: partial trace of a disjoint-scratch
  encryption swap into an initially zero output slot.
* `Papers.arxiv_2506_19542.efi_rearrange_loop_density`: closed-form density of the hybrid
  adversary's rearrangement loop.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-- Entrywise formula for `QuantumState.mixDensity`. -/
private theorem mixDensity_entry {q : ℕ} (μ : PMF (QuantumState q)) (u v : Fin q → Bool) :
    QuantumState.mixDensity μ u v =
      ∑' ρ : QuantumState q, ((μ ρ).toReal : ℂ) * ρ.density u v := by
  have htr_single (A : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
      (Matrix.single v u (1 : ℂ) * A).trace = A u v := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
    · simp
  have h1 := trace_mul_mixDensity μ (Matrix.single v u (1 : ℂ))
  rw [htr_single] at h1
  simpa only [htr_single] using h1

/-- Trace of `E0 * mixDensity (ν.bind g)` commutes with `PMF.bind`. -/
private theorem trace_mul_mixDensity_bind {q : ℕ} {α : Type*} (ν : PMF α)
    (g : α → PMF (QuantumState q))
    (E0 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    (E0 * QuantumState.mixDensity (ν.bind g)).trace =
      ∑' a : α, ((ν a).toReal : ℂ) * (E0 * QuantumState.mixDensity (g a)).trace := by
  rw [trace_mul_mixDensity]
  simp_rw [trace_mul_mixDensity, PMF.bind_apply]
  let F (ρ : QuantumState q) (a : α) : ℂ :=
    ((ν a).toReal : ℂ) * (((g a ρ).toReal : ℂ) * (E0 * ρ.density).trace)
  have hterm (ρ : QuantumState q) :
      (((∑' a, ν a * g a ρ).toReal : ℂ) * (E0 * ρ.density).trace) = ∑' a, F ρ a := by
    have hne : ∀ a, ν a * g a ρ ≠ ⊤ := fun a =>
      ENNReal.mul_ne_top (ν.apply_ne_top a) ((g a).apply_ne_top ρ)
    rw [ENNReal.tsum_toReal_eq hne, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun a => by dsimp only [F]; rw [ENNReal.toReal_mul, Complex.ofReal_mul]; ring
  simp_rw [hterm]
  let C : ℝ := ∑ u : Fin q → Bool, ∑ v : Fin q → Bool, ‖E0 u v‖
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC (ρ : QuantumState q) : ‖(E0 * ρ.density).trace‖ ≤ C := by
    calc ‖(E0 * ρ.density).trace‖
        = ‖∑ u, ∑ v, E0 u v * ρ.density v u‖ := by simp [Matrix.trace, Matrix.mul_apply]
      _ ≤ ∑ u, ∑ v, ‖E0 u v * ρ.density v u‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ u, ∑ v, ‖E0 u v‖ := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (norm_density_entry_le_one ρ.isDensityMatrix v u)
  have hF_norm (ρ : QuantumState q) (a : α) :
      ‖F ρ a‖ ≤ (ν a).toReal * ((g a ρ).toReal * C) := by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC ρ) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  have hs_prod : Summable fun p : α × QuantumState q =>
      (ν p.1).toReal * ((g p.1 p.2).toReal * C) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg ENNReal.toReal_nonneg hC0))]
    refine ⟨fun a => Summable.mul_left (ν a).toReal ((summable_pmf_toReal (g a)).mul_right C), ?_⟩
    have hrow (a : α) : ∑' ρ, (ν a).toReal * ((g a ρ).toReal * C) = (ν a).toReal * C := by
      rw [tsum_mul_left, tsum_mul_right, tsum_pmf_toReal, one_mul]
    simp_rw [hrow]
    exact (summable_pmf_toReal ν).mul_right C
  have hsumm : Summable (Function.uncurry F) :=
    Summable.of_norm_bounded ((Equiv.prodComm (QuantumState q) α).summable_iff.mpr hs_prod)
      fun p => hF_norm p.1 p.2
  have hrow (ρ : QuantumState q) : Summable (F ρ) :=
    Summable.of_norm_bounded ((summable_pmf_toReal ν).mul_right C) fun a =>
      (hF_norm ρ a).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hC0 (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using (g a).coe_le_one ρ))) ENNReal.toReal_nonneg)
  have hcol (a : α) : Summable (fun ρ => F ρ a) :=
    Summable.of_norm_bounded (Summable.mul_left (ν a).toReal
      ((summable_pmf_toReal (g a)).mul_right C)) fun ρ => hF_norm ρ a
  rw [← hsumm.tsum_comm' hrow hcol]
  refine tsum_congr fun a => by dsimp only [F]; rw [tsum_mul_left]

/-- Expectation of a POVM outcome probability over a mapped `PMF` of quantum states. -/
theorem densityProb_mixDensity_map {α : Type*} {Q : ℕ} {B : Type*} [Fintype B]
    (E : POVM B (Fin Q → Bool)) (μ : PMF α) (f : α → QuantumState Q) (b : B) :
    E.densityProb (QuantumState.mixDensity (μ.map f)) b =
      ∑' a, (μ a).toReal * E.densityProb (f a).density b := by
  rw [POVM.densityProb, show μ.map f = μ.bind fun a => PMF.pure (f a) from rfl,
    trace_mul_mixDensity_bind]
  have hpt (a : α) :
      (E.effect b * QuantumState.mixDensity (PMF.pure (f a))).trace =
        (E.effect b * (f a).density).trace := by
    rw [trace_mul_mixDensity, tsum_eq_single (f a)]
    · simp
    · intro ρ hρ; simp [PMF.pure_apply, hρ]
  simp_rw [hpt]
  have hsumm : Summable fun a => ((μ a).toReal : ℂ) * (E.effect b * (f a).density).trace := by
    refine Summable.of_norm_bounded (g := fun a => (μ a).toReal) (summable_pmf_toReal μ) fun a => ?_
    have hnn := Matrix.PosSemidef.trace_mul_nonneg (E.posSemidef b) (f a).isDensityMatrix.posSemidef
    rw [Complex.nonneg_iff] at hnn
    have hre : ((E.effect b * (f a).density).trace.re : ℂ) = (E.effect b * (f a).density).trace :=
      Complex.ext rfl hnn.2
    have hle1 : (E.effect b * (f a).density).trace.re ≤ 1 := by
      have hsum := E.sum_densityProb (f a).density
      rw [(f a).isDensityMatrix.trace_eq_one, Complex.one_re] at hsum
      rw [← hsum]
      exact Finset.single_le_sum
        (fun o _ => E.densityProb_nonneg (f a).isDensityMatrix.posSemidef o) (Finset.mem_univ b)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← hre,
      Complex.norm_real, Real.norm_of_nonneg hnn.1]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle1
  rw [Complex.re_tsum hsumm]
  refine tsum_congr fun a => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    POVM.densityProb]

/-- Exact trace-distance lower bound for the EFI pair built from a `QSKE` scheme:
given `K = L + 10`, a key distribution `μ` supported on keys of length `≤ L`, per-key per-bit
quantum ciphertext distributions `encD sk b` on `Q` qubits, and decoding POVMs `E sk` on `Q`
qubits whose average decryption failure `err_false + err_true` satisfies
`K * (err_false + err_true) ≤ 1/8`, the real mixture `ρ₀` and fake mixture `ρ₁` have
`traceDistance ρ₀ ρ₁ ≥ 1/2`. -/
theorem efi_traceDistance_ge {L Q : ℕ}
    (μ : PMF (List Bool)) (hμ : ∀ sk ∈ μ.support, sk.length ≤ L)
    (encD : List Bool → Bool → PMF (QuantumState Q))
    (E : List Bool → POVM (Option Bool) (Fin Q → Bool))
    (errF errT : ℝ)
    (herrF : errF = ∑' sk, (μ sk).toReal *
      (1 - (E sk).densityProb (QuantumState.mixDensity (encD sk false)) (some false)))
    (herrT : errT = ∑' sk, (μ sk).toReal *
      (1 - (E sk).densityProb (QuantumState.mixDensity (encD sk true)) (some true)))
    (herr_small : ((L + 10 : ℕ) : ℝ) * (errF + errT) ≤ 1 / 8) :
    let K := L + 10
    let ρ₀ := QuantumState.mixDensity (μ.bind fun sk =>
      (PMF.uniformOfFintype (BitString K)).bind fun m =>
        (pmfPi fun i : Fin K => encD sk (m i)).map fun cts => efiState m cts)
    let ρ₁ := QuantumState.mixDensity (μ.bind fun sk =>
      (PMF.uniformOfFintype (BitString K)).bind fun m =>
        (pmfPi fun _ : Fin K => encD sk false).map fun cts => efiState m cts)
    (1 / 2 : ℝ) ≤ traceDistance ρ₀ ρ₁ := by
  intro K ρ₀ ρ₁
  let eOut : (Fin (K + K * Q) → Bool) ≃ BitString K × (Fin K → Fin Q → Bool) :=
    (QuantumState.splitAdd K (K * Q)).trans (Equiv.prodCongr (Equiv.refl _) (reindexTupleEquiv K Q))
  -- Define `H m` and its spectral projector `P m` on `Fin K → Fin Q → Bool`.
  let M_sk (sk : List Bool) (m : BitString K) :
      Matrix (Fin K → Fin Q → Bool) (Fin K → Fin Q → Bool) ℂ :=
    tensorMatrixTuple (fun i : Fin K => (E sk).effect (some (m i)))
  let H (m : BitString K) : Matrix (Fin K → Fin Q → Bool) (Fin K → Fin Q → Bool) ℂ :=
    ∑ sk ∈ efiBitStringsLe L, M_sk sk m
  have hM_psd (sk : List Bool) (m : BitString K) : (M_sk sk m).PosSemidef :=
    tensorMatrixTuple_posSemidef _ fun i => (E sk).posSemidef _
  have hH_psd (m : BitString K) : (H m).PosSemidef :=
    Matrix.posSemidef_sum _ fun sk _ => hM_psd sk m
  let P (m : BitString K) : Matrix (Fin K → Fin Q → Bool) (Fin K → Fin Q → Bool) ℂ :=
    spectralProjGe (hH_psd m).isHermitian (1 / 64 : ℝ)
  -- Block-diagonal projector `projBlk` on `Fin (K + K * Q) → Bool` reindexed via `eOut`.
  let projProd : Matrix (BitString K × (Fin K → Fin Q → Bool))
      (BitString K × (Fin K → Fin Q → Bool)) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then P p.1 p.2 q.2 else 0
  let projBlk : Matrix (Fin (K + K * Q) → Bool) (Fin (K + K * Q) → Bool) ℂ :=
    projProd.submatrix eOut eOut
  have hproj_psd : projBlk.PosSemidef := by
    have hprod : projProd = ∑ m : BitString K, (Matrix.single m m (1 : ℂ)) ⊗ₖ P m := by
      ext ⟨m1, x1⟩ ⟨m2, x2⟩
      simp only [projProd, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
        Matrix.single_apply]
      by_cases hm : m1 = m2
      · subst hm
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single m1]
        · simp
        · intro m _ hne; simp [hne]
        · simp
      · simp only [hm, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases h1 : m = m1
        · subst h1; simp [hm]
        · simp [h1]
    rw [show projBlk = projProd.submatrix eOut eOut from rfl, hprod]
    have hsum_psd : (∑ m : BitString K, (Matrix.single m m (1 : ℂ)) ⊗ₖ P m).PosSemidef := by
      refine Matrix.posSemidef_sum _ fun m _ => ?_
      have hsing : (Matrix.single m m (1 : ℂ)).PosSemidef := by
        have : Matrix.single m m (1 : ℂ) = (Matrix.single m m 1)ᴴ * Matrix.single m m 1 := by
          rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
        rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _
      exact hsing.kronecker (posSemidef_spectralProjGe _ _)
    exact hsum_psd.submatrix eOut
  have h1proj_psd : (1 - projBlk).PosSemidef := by
    have hprod : (1 - projProd) = ∑ m : BitString K, (Matrix.single m m (1 : ℂ)) ⊗ₖ (1 - P m) := by
      ext ⟨m1, x1⟩ ⟨m2, x2⟩
      simp only [Matrix.sub_apply, Matrix.one_apply, projProd, Matrix.of_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, Matrix.single_apply, Prod.mk.injEq]
      by_cases hm : m1 = m2
      · subst hm
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single m1]
        · simp
        · intro m _ hne; simp [hne]
        · simp
      · simp only [hm, false_and, ↓reduceIte, sub_zero]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases h1 : m = m1
        · subst h1; simp [hm]
        · simp [h1]
    have hsub : 1 - projBlk = (1 - projProd).submatrix eOut eOut := by
      ext u v
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply, projBlk]
      simp [eOut.injective.eq_iff]
    rw [hsub, hprod]
    have hsum_psd : (∑ m : BitString K, (Matrix.single m m (1 : ℂ)) ⊗ₖ (1 - P m)).PosSemidef := by
      refine Matrix.posSemidef_sum _ fun m _ => ?_
      have hsing : (Matrix.single m m (1 : ℂ)).PosSemidef := by
        have : Matrix.single m m (1 : ℂ) = (Matrix.single m m 1)ᴴ * Matrix.single m m 1 := by
          rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
        rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _
      exact hsing.kronecker (posSemidef_one_sub_spectralProjGe _ _)
    exact hsum_psd.submatrix eOut
  let M_povm : POVM Bool (Fin (K + K * Q) → Bool) :=
    { effect := fun b => if b then 1 - projBlk else projBlk
      posSemidef := fun b => by cases b <;> simpa using ‹_›
      sum_effect := by rw [Fintype.sum_bool]; simp }
  -- Helper: trace of `projBlk * (efiState m cts).density` equals `Tr(P m * ⨂ (cts i).density)`.
  have htr_efi (m : BitString K) (cts : Fin K → QuantumState Q) :
      (projBlk * (efiState m cts).density).trace =
        (P m * tensorMatrixTuple (fun i => (cts i).density)).trace := by
    have hefi_sub : (efiState m cts).density =
        ((Matrix.single m m (1 : ℂ)) ⊗ₖ tensorMatrixTuple (fun i => (cts i).density)).submatrix
          eOut eOut := by
      ext u v
      simp only [efiState_eq_tensor, QuantumState.tensor_density, QuantumState.basis_density,
        Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        tensorTuple_density, pureState_apply, ket_apply, Matrix.single_apply, eOut,
        Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
        tensorMatrixTuple_apply]
      by_cases hu : (QuantumState.splitAdd K (K * Q) u).1 = m <;>
        by_cases hv : (QuantumState.splitAdd K (K * Q) v).1 = m
      · simp only [hu, hv, ↓reduceIte, star_one, one_mul, and_self]; rfl
      · simp [hu, hv, Ne.symm hv]
      · simp [hu, hv, Ne.symm hu]
      · simp [hu, hv, Ne.symm hu]
    rw [hefi_sub]
    simp only [projBlk, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp eOut.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    have hinner (m1 : BitString K) (x1 : Fin K → Fin Q → Bool) :
        (∑ w, projProd (m1, x1) (eOut w) *
          ((Matrix.single m m (1 : ℂ)) ⊗ₖ tensorMatrixTuple (fun i => (cts i).density))
            (eOut w) (m1, x1)) =
        if m1 = m then ∑ y, P m x1 y * tensorMatrixTuple (fun i => (cts i).density) y x1
        else 0 := by
      rw [← Equiv.sum_comp eOut.symm]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, projProd, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Matrix.single_apply]
      by_cases hm1 : m1 = m
      · subst hm1
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single m1]
        · simp
        · intro m2 _ hm2; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hm2]
        · simp
      · simp only [hm1, ↓reduceIte]
        refine Finset.sum_eq_zero fun m2 _ => Finset.sum_eq_zero fun y _ => ?_
        simp [Ne.symm hm1]
    simp_rw [hinner]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m1 _ hm1; simp [hm1]
    · simp
  -- Helper: expectation of `tensorMatrixTuple` over `pmfPi` factors as product of `mixDensity`.
  have hmix_pi (f : Fin K → PMF (QuantumState Q)) :
      (∑' cts : Fin K → QuantumState Q,
        ((pmfPi f) cts).toReal • tensorMatrixTuple (fun i => (cts i).density)) =
      tensorMatrixTuple (fun i => QuantumState.mixDensity (f i)) := by
    ext u v
    have hentry : ∀ {K' : ℕ} (f' : Fin K' → PMF (QuantumState Q))
        (u' v' : Fin K' → Fin Q → Bool),
        (∑' cts : Fin K' → QuantumState Q,
          (((pmfPi f') cts).toReal : ℂ) * ∏ i : Fin K', (cts i).density (u' i) (v' i)) =
        ∏ i : Fin K', QuantumState.mixDensity (f' i) (u' i) (v' i) := by
      intro K'
      induction K' with
      | zero =>
        intro f' u' v'
        rw [tsum_eq_single Fin.elim0]
        · simp [pmfPi_apply]
        · intro g hg; exact absurd (funext fun i => Fin.elim0 i) hg
      | succ K' ih =>
        intro f' u' v'
        let ePi : (Fin (K' + 1) → QuantumState Q) ≃
            QuantumState Q × (Fin K' → QuantumState Q) :=
          { toFun := fun g => (g 0, fun i => g i.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun g => by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
            right_inv := fun p => by ext <;> simp }
        rw [← Equiv.tsum_eq ePi.symm]
        have hterm (p : QuantumState Q × (Fin K' → QuantumState Q)) :
            (((pmfPi f') (ePi.symm p)).toReal : ℂ) *
              ∏ i : Fin (K' + 1), (ePi.symm p i).density (u' i) (v' i) =
            ((((f' 0 p.1).toReal : ℂ) * p.1.density (u' 0) (v' 0))) *
              ((((pmfPi fun i : Fin K' => f' i.succ) p.2).toReal : ℂ) *
                ∏ i : Fin K', (p.2 i).density (u' i.succ) (v' i.succ)) := by
          simp only [ePi, Equiv.coe_fn_symm_mk, pmfPi_apply, Fin.prod_univ_succ, Fin.cons_zero,
            Fin.cons_succ, ENNReal.toReal_mul, Complex.ofReal_mul]
          ring
        simp_rw [hterm]
        have hs1 : Summable fun a : QuantumState Q =>
            ((f' 0 a).toReal : ℂ) * a.density (u' 0) (v' 0) :=
          Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun a => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_of_le_one_right ENNReal.toReal_nonneg
                (norm_density_entry_le_one a.isDensityMatrix _ _))
            (summable_pmf_toReal (f' 0))
        have hs2 : Summable fun b : Fin K' → QuantumState Q =>
            (((pmfPi fun i : Fin K' => f' i.succ) b).toReal : ℂ) *
              ∏ i : Fin K', (b i).density (u' i.succ) (v' i.succ) :=
          Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun b => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_prod]
              exact mul_le_of_le_one_right ENNReal.toReal_nonneg
                (prod_le_one_of_bounds _ _ (fun _ _ => norm_nonneg _)
                  (fun i _ => norm_density_entry_le_one (b i).isDensityMatrix _ _)))
            (summable_pmf_toReal (pmfPi fun i : Fin K' => f' i.succ))
        rw [← tsum_mul_tsum_of_summable_norm hs1.norm hs2.norm, ih, Fin.prod_univ_succ,
          mixDensity_entry]
    have hsum_mat :
        (∑' cts : Fin K → QuantumState Q,
          ((pmfPi f) cts).toReal • tensorMatrixTuple (fun i => (cts i).density)) u v =
        ∑' cts : Fin K → QuantumState Q,
          (((pmfPi f) cts).toReal : ℂ) * ∏ i : Fin K, (cts i).density (u i) (v i) := by
      have hsummable : Summable fun cts : Fin K → QuantumState Q =>
          ((pmfPi f) cts).toReal • tensorMatrixTuple (fun i => (cts i).density) := by
        change Summable fun cts : Fin K → QuantumState Q =>
          fun x y => (((pmfPi f) cts).toReal : ℂ) *
            (tensorMatrixTuple (fun i => (cts i).density) x y)
        rw [Pi.summable]; intro x; rw [Pi.summable]; intro y
        refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun cts => by
            simp only [tensorMatrixTuple_apply, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_prod]
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg
              (prod_le_one_of_bounds _ _ (fun _ _ => norm_nonneg _)
                (fun i _ => norm_density_entry_le_one (cts i).isDensityMatrix _ _)))
          (summable_pmf_toReal (pmfPi f))
      let Luv : Matrix (Fin K → Fin Q → Bool) (Fin K → Fin Q → Bool) ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X u v
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      have h1 := Luv.map_tsum hsummable
      change (∑' cts : Fin K → QuantumState Q,
          ((pmfPi f) cts).toReal • tensorMatrixTuple (fun i => (cts i).density)) u v =
        ∑' cts : Fin K → QuantumState Q,
          (((pmfPi f) cts).toReal • tensorMatrixTuple (fun i => (cts i).density)) u v at h1
      simpa only [Matrix.smul_apply, Complex.real_smul, tensorMatrixTuple_apply,
        Matrix.of_apply] using h1
    rw [hsum_mat, hentry]
    rfl
  -- Helper: trace of `projBlk` against a nested mixture `μ >>= unif >>= pmfPi f >>= efiState`.
  have htr_nest (F : List Bool → BitString K → Fin K → PMF (QuantumState Q)) :
      (projBlk * QuantumState.mixDensity (μ.bind fun sk =>
        (PMF.uniformOfFintype (BitString K)).bind fun m =>
          (pmfPi (F sk m)).map fun cts => efiState m cts)).trace.re =
      ∑' sk, (μ sk).toReal *
        ((2 : ℝ)⁻¹ ^ K * ∑ m : BitString K,
          (P m * tensorMatrixTuple (fun i => QuantumState.mixDensity (F sk m i))).trace.re) := by
    have htr_map (sk : List Bool) (m : BitString K) :
        (projBlk * QuantumState.mixDensity ((pmfPi (F sk m)).map fun cts => efiState m cts)).trace =
          (P m * tensorMatrixTuple (fun i => QuantumState.mixDensity (F sk m i))).trace := by
      have heq : (pmfPi (F sk m)).map (fun cts => efiState m cts) =
          (pmfPi (F sk m)).bind (fun cts => PMF.pure (efiState m cts)) := rfl
      rw [heq, trace_mul_mixDensity_bind]
      have hpt (cts : Fin K → QuantumState Q) :
          (projBlk * QuantumState.mixDensity (PMF.pure (efiState m cts))).trace =
            (P m * tensorMatrixTuple (fun i => (cts i).density)).trace := by
        rw [trace_mul_mixDensity, tsum_eq_single (efiState m cts)]
        · simp [htr_efi]
        · intro ρ hρ; simp [PMF.pure_apply, hρ]
      simp_rw [hpt, ← hmix_pi (F sk m)]
      have hlin : (P m * ∑' cts : Fin K → QuantumState Q,
            ((pmfPi (F sk m)) cts).toReal • tensorMatrixTuple (fun i => (cts i).density)).trace =
          ∑' cts : Fin K → QuantumState Q,
            (((pmfPi (F sk m)) cts).toReal : ℂ) *
              (P m * tensorMatrixTuple (fun i => (cts i).density)).trace := by
        have hsum_mat : Summable fun cts : Fin K → QuantumState Q =>
            ((pmfPi (F sk m)) cts).toReal • tensorMatrixTuple (fun i => (cts i).density) := by
          change Summable fun cts : Fin K → QuantumState Q =>
            fun x y => (((pmfPi (F sk m)) cts).toReal : ℂ) *
              (tensorMatrixTuple (fun i => (cts i).density) x y)
          rw [Pi.summable]; intro x; rw [Pi.summable]; intro y
          refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun cts => by
              simp only [tensorMatrixTuple_apply, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_prod]
              exact mul_le_of_le_one_right ENNReal.toReal_nonneg
                (prod_le_one_of_bounds _ _ (fun _ _ => norm_nonneg _)
                  (fun i _ => norm_density_entry_le_one (cts i).isDensityMatrix _ _)))
            (summable_pmf_toReal (pmfPi (F sk m)))
        let Ltr : Matrix (Fin K → Fin Q → Bool) (Fin K → Fin Q → Bool) ℂ →L[ℂ] ℂ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun X => (P m * X).trace
              map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.trace_add]
              map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
        have h := Ltr.map_tsum hsum_mat
        simpa only [Ltr, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, smul_eq_mul] using h
      exact hlin.symm
    rw [trace_mul_mixDensity_bind]
    have hinner (sk : List Bool) :
        (projBlk * QuantumState.mixDensity ((PMF.uniformOfFintype (BitString K)).bind fun m =>
          (pmfPi (F sk m)).map fun cts => efiState m cts)).trace =
        (((2 : ℝ)⁻¹ ^ K : ℝ) : ℂ) * ∑ m : BitString K,
          (P m * tensorMatrixTuple (fun i => QuantumState.mixDensity (F sk m i))).trace := by
      rw [trace_mul_mixDensity_bind, tsum_fintype]
      dsimp only [BitString]
      simp_rw [htr_map, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
        inv_pow, ← Finset.mul_sum]
    simp_rw [hinner]
    have hsumm_sk : Summable fun sk : List Bool =>
        ((μ sk).toReal : ℂ) * ((((2 : ℝ)⁻¹ ^ K : ℝ) : ℂ) * ∑ m : BitString K,
          (P m * tensorMatrixTuple (fun i => QuantumState.mixDensity (F sk m i))).trace) := by
      have hbd (sk : List Bool) (m : BitString K) :
          ‖(P m * tensorMatrixTuple (fun i => QuantumState.mixDensity (F sk m i))).trace‖ ≤ 1 := by
        let τ := tensorMatrixTuple (fun i => QuantumState.mixDensity (F sk m i))
        have hτ_dm : IsDensityMatrix τ := by
          refine ⟨tensorMatrixTuple_posSemidef _ fun i =>
            (isDensityMatrix_mixDensity _).posSemidef, ?_⟩
          have : τ = τ * tensorMatrixTuple (fun _ : Fin K =>
              (1 : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)) := by
            rw [tensorMatrixTuple_one, Matrix.mul_one]
          rw [this, trace_mul_tensorMatrixTuple]
          simp [fun i => (isDensityMatrix_mixDensity (F sk m i)).trace_eq_one]
        have hnn := Matrix.PosSemidef.trace_mul_nonneg
          (posSemidef_spectralProjGe (hH_psd m).isHermitian (1 / 64)) hτ_dm.posSemidef
        have h1nn := Matrix.PosSemidef.trace_mul_nonneg
          (posSemidef_one_sub_spectralProjGe (hH_psd m).isHermitian (1 / 64)) hτ_dm.posSemidef
        rw [Complex.nonneg_iff] at hnn h1nn
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hτ_dm.trace_eq_one,
          Complex.sub_re, Complex.one_re] at h1nn
        have hre : ((P m * τ).trace.re : ℂ) = (P m * τ).trace := Complex.ext rfl hnn.2
        rw [← hre, Complex.norm_real, Real.norm_of_nonneg hnn.1]
        linarith
      refine Summable.of_norm_bounded (g := fun sk => (μ sk).toReal) (summable_pmf_toReal μ)
        fun sk => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      calc (2 : ℝ)⁻¹ ^ K * ‖∑ m : BitString K,
            (P m * tensorMatrixTuple (fun i => QuantumState.mixDensity (F sk m i))).trace‖
          ≤ (2 : ℝ)⁻¹ ^ K * ∑ m : BitString K, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ =>
              hbd sk m)) (by positivity)
        _ = 1 := by
            dsimp only [BitString]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_pow,
              Nat.cast_pow, Nat.cast_ofNat]
            exact inv_mul_cancel₀ (by positivity)
    rw [Complex.re_tsum hsumm_sk]
    refine tsum_congr fun sk => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
  -- Helper: `tensorMatrixTuple` of density matrices is a density matrix.
  have htensor_dm (f : Fin K → PMF (QuantumState Q)) :
      IsDensityMatrix (tensorMatrixTuple (fun i => QuantumState.mixDensity (f i))) := by
    refine ⟨tensorMatrixTuple_posSemidef _ fun i => (isDensityMatrix_mixDensity _).posSemidef, ?_⟩
    have : tensorMatrixTuple (fun i => QuantumState.mixDensity (f i)) =
        tensorMatrixTuple (fun i => QuantumState.mixDensity (f i)) *
          tensorMatrixTuple (fun _ : Fin K => (1 : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)) := by
      rw [tensorMatrixTuple_one, Matrix.mul_one]
    rw [this, trace_mul_tensorMatrixTuple]
    simp [fun i => (isDensityMatrix_mixDensity (f i)).trace_eq_one]
  -- 1. Upper bound on `M_povm.densityProb ρ₁ false = (projBlk * ρ₁).trace.re ≤ 1 / 8`.
  have hρ₁_le : M_povm.densityProb ρ₁ false ≤ 1 / 8 := by
    change (projBlk * ρ₁).trace.re ≤ 1 / 8
    rw [htr_nest (fun sk _ _ => encD sk false)]
    have hsk_le (sk : List Bool) :
        (2 : ℝ)⁻¹ ^ K * ∑ m : BitString K,
          (P m * tensorMatrixTuple (fun _ : Fin K =>
            QuantumState.mixDensity (encD sk false))).trace.re ≤ 1 / 8 := by
      let σ := tensorMatrixTuple (fun _ : Fin K => QuantumState.mixDensity (encD sk false))
      have hσ : IsDensityMatrix σ := htensor_dm (fun _ => encD sk false)
      have hstep1 : ∑ m : BitString K, (P m * σ).trace.re ≤
          ∑ m : BitString K, 64 * (H m * σ).trace.re := by
        refine Finset.sum_le_sum fun m _ => ?_
        have h := spectralProjGe_trace_le (hH_psd m) hσ (by norm_num : (0 : ℝ) < 1 / 64)
        simpa only [one_div_div, div_one, P] using h
      have hstep2 : ∑ m : BitString K, (H m * σ).trace.re ≤ (efiBitStringsLe L).card := by
        simp_rw [H, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        rw [Finset.sum_comm]
        calc ∑ sk' ∈ efiBitStringsLe L, ∑ m : BitString K, (M_sk sk' m * σ).trace.re
            = ∑ sk' ∈ efiBitStringsLe L,
                ((∑ m : BitString K, M_sk sk' m) * σ).trace.re := by
              refine Finset.sum_congr rfl fun sk' _ => ?_
              rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
          _ ≤ ∑ _sk' ∈ efiBitStringsLe L, (1 : ℝ) := by
              refine Finset.sum_le_sum fun sk' _ => ?_
              rw [show (∑ m : BitString K, M_sk sk' m) =
                  tensorMatrixTuple (fun _ : Fin K =>
                    (E sk').effect (some false) + (E sk').effect (some true)) from
                sum_tensorMatrixTuple_bool (fun b => (E sk').effect (some b))]
              have hsub_psd : (1 - tensorMatrixTuple (fun _ : Fin K =>
                  (E sk').effect (some false) + (E sk').effect (some true))).PosSemidef := by
                rw [← tensorMatrixTuple_one K Q]
                refine tensorMatrixTuple_sub_posSemidef _ _
                  (fun _ => ((E sk').posSemidef (some false)).add ((E sk').posSemidef (some true)))
                  (fun _ => Matrix.PosSemidef.one) fun _ => ?_
                have hsumE := (E sk').sum_effect
                rw [Fintype.sum_option, Fintype.sum_bool] at hsumE
                have heq : (1 : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) -
                    ((E sk').effect (some false) + (E sk').effect (some true)) =
                    (E sk').effect none := by
                  rw [← hsumE]; abel
                rw [heq]; exact (E sk').posSemidef none
              have hnn := (Complex.nonneg_iff.mp
                (Matrix.PosSemidef.trace_mul_nonneg hsub_psd hσ.posSemidef)).1
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ.trace_eq_one,
                Complex.sub_re, Complex.one_re] at hnn
              linarith
          _ = (efiBitStringsLe L).card := by simp
      have hcard : ((efiBitStringsLe L).card : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
        exact_mod_cast card_efiBitStringsLe L
      calc (2 : ℝ)⁻¹ ^ K * ∑ m : BitString K, (P m * σ).trace.re
          ≤ (2 : ℝ)⁻¹ ^ K * (64 * ∑ m : BitString K, (H m * σ).trace.re) := by
            have hstep1' : ∑ m : BitString K, (P m * σ).trace.re ≤
                64 * ∑ m : BitString K, (H m * σ).trace.re := by
              rw [Finset.mul_sum]; exact hstep1
            exact mul_le_mul_of_nonneg_left hstep1' (by positivity)
        _ ≤ (2 : ℝ)⁻¹ ^ K * (64 * (2 : ℝ) ^ (L + 1)) := by
            gcongr; exact hstep2.trans hcard
        _ = 1 / 8 := by
            have hK : K = (L + 1) + 9 := rfl
            rw [hK, inv_pow, pow_add]
            have h2pos : (2 : ℝ) ^ (L + 1) ≠ 0 := by positivity
            field_simp; norm_num
    have hsumm_lhs : Summable fun sk => (μ sk).toReal * ((2 : ℝ)⁻¹ ^ K * ∑ m : BitString K,
        (P m * tensorMatrixTuple (fun _ : Fin K =>
          QuantumState.mixDensity (encD sk false))).trace.re) := by
      refine Summable.of_nonneg_of_le (fun sk => mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
          (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg
            (posSemidef_spectralProjGe _ _) (htensor_dm _).posSemidef)).1)))
        (fun sk => mul_le_mul_of_nonneg_left (hsk_le sk) ENNReal.toReal_nonneg)
        ((summable_pmf_toReal μ).mul_right (1 / 8))
    calc ∑' sk, (μ sk).toReal * ((2 : ℝ)⁻¹ ^ K * ∑ m : BitString K,
          (P m * tensorMatrixTuple (fun _ : Fin K =>
            QuantumState.mixDensity (encD sk false))).trace.re)
        ≤ ∑' sk, (μ sk).toReal * (1 / 8 : ℝ) :=
          Summable.tsum_le_tsum (fun sk => mul_le_mul_of_nonneg_left (hsk_le sk)
            ENNReal.toReal_nonneg) hsumm_lhs ((summable_pmf_toReal μ).mul_right (1 / 8))
      _ = 1 / 8 := by rw [tsum_mul_right, tsum_pmf_toReal, one_mul]
  -- 2. Lower bound on `M_povm.densityProb ρ₀ false ≥ 5 / 8`.
  have hρ₀_ge : 5 / 8 ≤ M_povm.densityProb ρ₀ false := by
    change 5 / 8 ≤ (projBlk * ρ₀).trace.re
    rw [htr_nest (fun sk m i => encD sk (m i))]
    let e (sk : List Bool) (b : Bool) : ℝ :=
      1 - (E sk).densityProb (QuantumState.mixDensity (encD sk b)) (some b)
    have he_bounds (sk : List Bool) (b : Bool) : 0 ≤ e sk b ∧ e sk b ≤ 1 := by
      have hdm := isDensityMatrix_mixDensity (encD sk b)
      have hp0 := (E sk).densityProb_nonneg hdm.posSemidef (some b)
      have hp1 : (E sk).densityProb (QuantumState.mixDensity (encD sk b)) (some b) ≤ 1 := by
        have hsum := (E sk).sum_densityProb (QuantumState.mixDensity (encD sk b))
        rw [hdm.trace_eq_one, Complex.one_re] at hsum
        rw [← hsum]
        exact Finset.single_le_sum (fun a _ => (E sk).densityProb_nonneg hdm.posSemidef a)
          (Finset.mem_univ (some b))
      exact ⟨by dsimp [e]; linarith, by dsimp [e]; linarith⟩
    have hsk_ge (sk : List Bool) (hsk : sk ∈ μ.support) :
        1 - (1 / 4 + (K : ℝ) * (e sk false + e sk true) / 2 * 2) ≤
        (2 : ℝ)⁻¹ ^ K * ∑ m : BitString K,
          (P m *
            tensorMatrixTuple (fun i => QuantumState.mixDensity (encD sk (m i)))).trace.re := by
      have hmem : sk ∈ efiBitStringsLe L := mem_efiBitStringsLe (hμ sk hsk)
      have hpt (m : BitString K) :
          1 - (1 / 4 + 2 * ∑ i : Fin K, e sk (m i)) ≤
            (P m *
              tensorMatrixTuple (fun i => QuantumState.mixDensity (encD sk (m i)))).trace.re := by
        let τ := tensorMatrixTuple (fun i => QuantumState.mixDensity (encD sk (m i)))
        have hτ : IsDensityMatrix τ := htensor_dm (fun i => encD sk (m i))
        have h1M : (1 - M_sk sk m).PosSemidef := by
          rw [← tensorMatrixTuple_one K Q]
          refine tensorMatrixTuple_sub_posSemidef _ _ (fun i => (E sk).posSemidef _)
            (fun _ => Matrix.PosSemidef.one) fun i => ?_
          have hsumE := (E sk).sum_effect
          have heq : (1 : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) - (E sk).effect (some (m i)) =
              ∑ a ∈ Finset.univ.erase (some (m i)), (E sk).effect a := by
            rw [← hsumE, sub_eq_iff_eq_add, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
          rw [heq]
          exact Matrix.posSemidef_sum _ fun a _ => (E sk).posSemidef a
        have hMH : (H m - M_sk sk m).PosSemidef := by
          have heq : H m - M_sk sk m = ∑ sk' ∈ (efiBitStringsLe L).erase sk, M_sk sk' m := by
            dsimp only [H]
            rw [sub_eq_iff_eq_add, Finset.sum_erase_add _ _ hmem]
          rw [heq]
          exact Matrix.posSemidef_sum _ fun sk' _ => hM_psd sk' m
        have hspec := one_sub_spectralProjGe_trace_le (hH_psd m) (hM_psd sk m) h1M hMH hτ
          (by norm_num : (0 : ℝ) < 1 / 64)
        have hsqrt64 : Real.sqrt (1 / 64 : ℝ) = 1 / 8 := by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
        rw [hsqrt64] at hspec
        have htrM : (M_sk sk m * τ).trace.re = ∏ i : Fin K, (1 - e sk (m i)) := by
          rw [trace_mul_tensorMatrixTuple]
          have hfac (i : Fin K) :
              ((E sk).effect (some (m i)) * QuantumState.mixDensity (encD sk (m i))).trace =
                ((1 - e sk (m i) : ℝ) : ℂ) := by
            have hnn := Matrix.PosSemidef.trace_mul_nonneg ((E sk).posSemidef (some (m i)))
              (isDensityMatrix_mixDensity (encD sk (m i))).posSemidef
            rw [Complex.nonneg_iff] at hnn
            apply Complex.ext
            · simp [e, POVM.densityProb]
            · simp [hnn.2]
          simp_rw [hfac, ← Complex.ofReal_prod, Complex.ofReal_re]
        rw [htrM] at hspec
        have hbern : 1 - ∏ i : Fin K, (1 - e sk (m i)) ≤ ∑ i : Fin K, e sk (m i) :=
          one_sub_prod_one_sub_le_sum (fun i => e sk (m i))
            (fun i => (he_bounds sk (m i)).1) (fun i => (he_bounds sk (m i)).2)
        have hsq : Real.sqrt (1 - ∏ i : Fin K, (1 - e sk (m i))) ≤
            1 / 8 + 2 * ∑ i : Fin K, e sk (m i) :=
          (Real.sqrt_le_sqrt hbern).trans
            (sqrt_le_eighth_add_two_mul (Finset.sum_nonneg fun i _ => (he_bounds sk (m i)).1))
        have h1P : ((1 - P m) * τ).trace.re = 1 - (P m * τ).trace.re := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hτ.trace_eq_one,
            Complex.sub_re, Complex.one_re]
        linarith
      have havg_bit (i : Fin K) :
          (2 : ℝ)⁻¹ ^ K * ∑ m : BitString K, e sk (m i) = (e sk false + e sk true) / 2 := by
        let flip : BitString K ≃ BitString K :=
          { toFun := fun m j => if j = i then !m j else m j
            invFun := fun m j => if j = i then !m j else m j
            left_inv := fun m => by funext j; by_cases h : j = i <;> simp [h]
            right_inv := fun m => by funext j; by_cases h : j = i <;> simp [h] }
        have h2 : 2 * ∑ m : BitString K, e sk (m i) =
            ∑ m : BitString K, (e sk (m i) + e sk (flip m i)) := by
          rw [Finset.sum_add_distrib, Equiv.sum_comp flip (fun m => e sk (m i))]; ring
        have hpair (m : BitString K) : e sk (m i) + e sk (flip m i) = e sk false + e sk true := by
          simp only [flip, Equiv.coe_fn_mk, ↓reduceIte]
          cases m i <;> simp [add_comm]
        simp_rw [hpair] at h2
        dsimp only [BitString] at h2
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul] at h2
        have hsum_eq : ∑ m : BitString K, e sk (m i) =
            ((2 : ℝ) ^ K) * ((e sk false + e sk true) / 2) := by
          push_cast at h2; linarith
        rw [hsum_eq, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      have hsum_ge := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hpt m
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ K)
      have hcardK : (2 : ℝ)⁻¹ ^ K * ∑ _m : BitString K, (1 : ℝ) = 1 := by
        dsimp only [BitString]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_pow,
          Nat.cast_pow, Nat.cast_ofNat]
        exact inv_mul_cancel₀ (by positivity)
      have hsum_e : (2 : ℝ)⁻¹ ^ K * ∑ m : BitString K, ∑ i : Fin K, e sk (m i) =
          (K : ℝ) * ((e sk false + e sk true) / 2) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        simp_rw [havg_bit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hlhs : (2 : ℝ)⁻¹ ^ K * ∑ m : BitString K, (1 - (1 / 4 + 2 * ∑ i : Fin K, e sk (m i))) =
          1 - (1 / 4 + (K : ℝ) * (e sk false + e sk true) / 2 * 2) := by
        have hcardQ : (2 : ℝ)⁻¹ ^ K * ∑ _m : BitString K, (1 / 4 : ℝ) = 1 / 4 := by
          have : ∑ _m : BitString K, (1 / 4 : ℝ) = (∑ _m : BitString K, (1 : ℝ)) * (1 / 4) := by
            simp [Finset.sum_const]
          rw [this, ← mul_assoc, hcardK, one_mul]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          mul_sub, mul_add, hcardK, hcardQ, ← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ K) 2, mul_assoc,
          hsum_e]
        ring
      linarith
    have hsumm_rhs : Summable fun sk => (μ sk).toReal * ((2 : ℝ)⁻¹ ^ K * ∑ m : BitString K,
        (P m * tensorMatrixTuple (fun i => QuantumState.mixDensity (encD sk (m i)))).trace.re) := by
      refine Summable.of_nonneg_of_le (fun sk => mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
          (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg
            (posSemidef_spectralProjGe (hH_psd m).isHermitian (1 / 64))
            (htensor_dm (fun i => encD sk (m i))).posSemidef)).1)))
        (fun sk => mul_le_of_le_one_right ENNReal.toReal_nonneg ?_) (summable_pmf_toReal μ)
      have hle1 (m : BitString K) :
          (P m * tensorMatrixTuple (fun i => QuantumState.mixDensity (encD sk (m i)))).trace.re ≤
            1 := by
        have hτ := htensor_dm (fun i => encD sk (m i))
        have h1nn :=
          (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg
            (posSemidef_one_sub_spectralProjGe (hH_psd m).isHermitian (1 / 64)) hτ.posSemidef)).1
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hτ.trace_eq_one,
          Complex.sub_re, Complex.one_re] at h1nn
        linarith
      calc (2 : ℝ)⁻¹ ^ K * ∑ m : BitString K,
            (P m * tensorMatrixTuple (fun i => QuantumState.mixDensity (encD sk (m i)))).trace.re
          ≤ (2 : ℝ)⁻¹ ^ K * ∑ _m : BitString K, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hle1 m) (by positivity)
        _ = 1 := by
            dsimp only [BitString]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_pow,
              Nat.cast_pow, Nat.cast_ofNat]
            exact inv_mul_cancel₀ (by positivity)
    have hsumm_eF : Summable fun sk => (μ sk).toReal * e sk false :=
      Summable.of_nonneg_of_le (fun sk => mul_nonneg ENNReal.toReal_nonneg (he_bounds sk false).1)
        (fun sk => mul_le_of_le_one_right ENNReal.toReal_nonneg (he_bounds sk false).2)
        (summable_pmf_toReal μ)
    have hsumm_eT : Summable fun sk => (μ sk).toReal * e sk true :=
      Summable.of_nonneg_of_le (fun sk => mul_nonneg ENNReal.toReal_nonneg (he_bounds sk true).1)
        (fun sk => mul_le_of_le_one_right ENNReal.toReal_nonneg (he_bounds sk true).2)
        (summable_pmf_toReal μ)
    have hsumm_lhs : Summable fun sk =>
        (μ sk).toReal * (1 - (1 / 4 + (K : ℝ) * (e sk false + e sk true))) := by
      have heq (sk : List Bool) :
          (μ sk).toReal * (1 - (1 / 4 + (K : ℝ) * (e sk false + e sk true))) =
            (3 / 4 : ℝ) * (μ sk).toReal - (K : ℝ) * ((μ sk).toReal * e sk false) -
              (K : ℝ) * ((μ sk).toReal * e sk true) := by ring
      simp_rw [heq]
      exact (((summable_pmf_toReal μ).mul_left _).sub (hsumm_eF.mul_left _)).sub
        (hsumm_eT.mul_left _)
    have hle_tsum :
        ∑' sk, (μ sk).toReal * (1 - (1 / 4 + (K : ℝ) * (e sk false + e sk true))) ≤
        ∑' sk, (μ sk).toReal * ((2 : ℝ)⁻¹ ^ K * ∑ m : BitString K,
          (P m * tensorMatrixTuple (fun i => QuantumState.mixDensity (encD sk (m i)))).trace.re)
            := by
      refine Summable.tsum_le_tsum (fun sk => ?_) hsumm_lhs hsumm_rhs
      by_cases hsk : sk ∈ μ.support
      · have h := hsk_ge sk hsk
        have hring : (K : ℝ) * (e sk false + e sk true) / 2 * 2 =
            (K : ℝ) * (e sk false + e sk true) := by ring
        rw [hring] at h
        exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
      · have h0 : μ sk = 0 := (PMF.apply_eq_zero_iff μ sk).mpr hsk
        simp [h0]
    have hlhs_eval :
        ∑' sk, (μ sk).toReal * (1 - (1 / 4 + (K : ℝ) * (e sk false + e sk true))) =
        3 / 4 - (K : ℝ) * (errF + errT) := by
      have heq (sk : List Bool) :
          (μ sk).toReal * (1 - (1 / 4 + (K : ℝ) * (e sk false + e sk true))) =
            (3 / 4 : ℝ) * (μ sk).toReal - (K : ℝ) * ((μ sk).toReal * e sk false) -
              (K : ℝ) * ((μ sk).toReal * e sk true) := by ring
      simp_rw [heq]
      rw [Summable.tsum_sub (((summable_pmf_toReal μ).mul_left _).sub (hsumm_eF.mul_left _))
            (hsumm_eT.mul_left _),
          Summable.tsum_sub ((summable_pmf_toReal μ).mul_left _) (hsumm_eF.mul_left _),
          tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_pmf_toReal, ← herrF, ← herrT]
      ring
    linarith
  have htd := M_povm.abs_sum_densityProb_sub_le_traceDistance {false}
    (ρ := ρ₀) (σ := ρ₁) (isDensityMatrix_mixDensity _) (isDensityMatrix_mixDensity _)
  simp only [Finset.sum_singleton] at htd
  have hgap : (1 / 2 : ℝ) ≤ M_povm.densityProb ρ₀ false - M_povm.densityProb ρ₁ false := by linarith
  exact hgap.trans ((le_abs_self _).trans htd)

/-! ### Disjoint-Scratch Encryption Swap and Hybrid Rearrangement Helpers -/

/-- Swapping a `q_ct`-qubit ciphertext produced by `s_e` on disjoint scratch `[off, off + w_e)`
into an initially zero output slot `[slot, slot + q_ct)` inside `[0, outW)` replaces that slot in
the `outW`-qubit reduced state by `(deviceToQuantumState s_e).traceSuffix hq_w` while leaving all
other wires of `[0, outW)` unchanged. -/
theorem traceSuffix_swap_zero_slot {outW off w_e slot q_ct M : ℕ}
    (hout_off : outW ≤ off) (hoff_we : off + w_e ≤ M)
    (hslot : slot + q_ct ≤ outW) (hq_w : q_ct ≤ w_e)
    (s_pre : DeviceState off Unit Unit) (s_e : DeviceState w_e Unit Unit)
    (hzero_slot : ∀ p q : (Fin off → Bool) × Unit,
      (∃ j : Fin q_ct, p.1 ⟨slot + j.val, by omega⟩ = true ∨
        q.1 ⟨slot + j.val, by omega⟩ = true) → s_pre.density p q = 0) :
    let hpre_fit : 0 + off ≤ M := by omega
    let h_e_fit : off + w_e ≤ M := hoff_we
    let hdisj : slot + q_ct ≤ off ∨ off + q_ct ≤ slot := Or.inl (by omega)
    let sw := blockSwapEquiv (m := M) slot off q_ct (by omega) (by omega) hdisj
    let ρ_pre := (deviceToQuantumState s_pre).traceSuffix hout_off
    let ct := (deviceToQuantumState s_e).traceSuffix hq_w
    let s_prod : DeviceState M Unit Unit :=
      productDevice (off := off) h_e_fit s_e
        ((deviceToQuantumState s_pre).embedPrefix (by omega : off ≤ M - w_e))
    ∀ u v : Fin outW → Bool,
      ((deviceToQuantumState (permDevice sw s_prod)).traceSuffix (by omega : outW ≤ M)).density
          u v =
        ρ_pre.density
          (fun a : Fin outW => if slot ≤ a.val ∧ a.val < slot + q_ct then false else u a)
          (fun a : Fin outW => if slot ≤ a.val ∧ a.val < slot + q_ct then false else v a) *
        ct.density
          (fun j : Fin q_ct => u ⟨slot + j.val, by omega⟩)
          (fun j : Fin q_ct => v ⟨slot + j.val, by omega⟩) := by
  intro hpre_fit h_e_fit hdisj sw ρ_pre ct s_prod u v
  simp only [ρ_pre, ct, QuantumState.traceSuffix_density, partialTraceRight_apply,
    Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, deviceToQuantumState_density,
    permDevice_density, s_prod, productDevice_density, QuantumState.embedPrefix_density,
    Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
  have hM_out : M - outW = (off - outW) + (q_ct + (w_e - q_ct) + (M - (off + w_e))) := by omega
  let ez : (Fin (M - outW) → Bool) ≃
      (Fin (off - outW) → Bool) × (Fin q_ct → Bool) ×
        (Fin (w_e - q_ct) → Bool) × (Fin (M - (off + w_e)) → Bool) :=
    { toFun := fun z =>
        (fun j => z ⟨j.val, by omega⟩,
         fun j => z ⟨(off - outW) + j.val, by omega⟩,
         fun j => z ⟨(off - outW) + q_ct + j.val, by omega⟩,
         fun j => z ⟨(off - outW) + w_e + j.val, by omega⟩)
      invFun := fun t j =>
        if h1 : j.val < off - outW then t.1 ⟨j.val, h1⟩
        else if h2 : j.val < (off - outW) + q_ct then t.2.1 ⟨j.val - (off - outW), by omega⟩
        else if h3 : j.val < (off - outW) + w_e then t.2.2.1 ⟨j.val - ((off - outW) +
          q_ct), by omega⟩
        else t.2.2.2 ⟨j.val - ((off - outW) + w_e), by omega⟩
      left_inv := fun z => by
        funext j
        by_cases h1 : j.val < off - outW
        · simp [h1]
        · by_cases h2 : j.val < (off - outW) + q_ct
          · simp only [h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
          · by_cases h3 : j.val < (off - outW) + w_e
            · simp only [h1, h2, h3, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
            · simp only [h1, h2, h3, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨t1, t2, t3, t4⟩ => by
        ext j
        · simp [j.isLt]
        · have h1 : ¬ ((off - outW) + j.val < off - outW) := by omega
          have h2 : (off - outW) + j.val < (off - outW) + q_ct := by omega
          simp only [h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
        · have h1 : ¬ ((off - outW) + q_ct + j.val < off - outW) := by omega
          have h2 : ¬ ((off - outW) + q_ct + j.val < (off - outW) + q_ct) := by omega
          have h3 : (off - outW) + q_ct + j.val < (off - outW) + w_e := by omega
          simp only [h1, h2, h3, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
        · have h1 : ¬ ((off - outW) + w_e + j.val < off - outW) := by omega
          have h2 : ¬ ((off - outW) + w_e + j.val < (off - outW) + q_ct) := by omega
          have h3 : ¬ ((off - outW) + w_e + j.val < (off - outW) + w_e) := by omega
          simp only [h1, h2, h3, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega) }
  have he_arg (x : Fin outW → Bool) (z : Fin (M - outW) → Bool) :
      (splitBlock h_e_fit ((QuantumState.splitPrefix (by omega : outW ≤ M)).symm (x, z) ∘ sw)).1 =
      (QuantumState.splitPrefix hq_w).symm
        (fun j : Fin q_ct => x ⟨slot + j.val, by omega⟩, (ez z).2.2.1) := by
    funext i
    simp only [splitBlock_apply, QuantumState.splitPrefix_symm_apply, Equiv.coe_fn_mk,
      Function.comp_apply, ez]
    by_cases hi : i.val < q_ct
    · have hsw : sw ⟨off + i.val, by omega⟩ = ⟨slot + i.val, by omega⟩ := by
        have hn1 : ¬ (slot ≤ off + i.val ∧ off + i.val < slot + q_ct) := by omega
        have hb2 : off ≤ off + i.val ∧ off + i.val < off + q_ct := by omega
        simp only [sw, blockSwapEquiv_apply, hn1, hb2, and_self, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
      simp only [hsw, show slot + i.val < outW by omega, hi, ↓reduceDIte]
    · have hsw : sw ⟨off + i.val, by omega⟩ = ⟨off + i.val, by omega⟩ := by
        have hn1 : ¬ (slot ≤ off + i.val ∧ off + i.val < slot + q_ct) := by omega
        have hn2 : ¬ (off ≤ off + i.val ∧ off + i.val < off + q_ct) := by omega
        simp only [sw, blockSwapEquiv_apply, hn1, hn2, ↓reduceDIte]
      simp only [hsw, show ¬ (off + i.val < outW) by omega, hi, ↓reduceDIte]
      exact congrArg z (Fin.ext (by dsimp; omega))
  have hpre_arg (x : Fin outW → Bool) (z : Fin (M - outW) → Bool) :
      (QuantumState.splitPrefix (by omega : off ≤ M - w_e)
        (splitBlock h_e_fit ((QuantumState.splitPrefix (by omega : outW ≤
          M)).symm (x, z) ∘ sw)).2).1 =
      (QuantumState.splitPrefix hout_off).symm
        (fun a : Fin outW =>
          if h : slot ≤ a.val ∧ a.val < slot + q_ct then (ez z).2.1 ⟨a.val - slot, by omega⟩
          else x a,
         (ez z).1) := by
    funext i
    simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
      splitBlock_apply, Equiv.coe_fn_mk,
      Function.comp_apply, ez, Fin.val_castLE, show i.val < off from i.isLt, ↓reduceIte]
    by_cases hi_out : i.val < outW
    · simp only [hi_out, ↓reduceDIte]
      by_cases hslot_i : slot ≤ i.val ∧ i.val < slot + q_ct
      · have hsw : sw ⟨i.val, by omega⟩ = ⟨off + (i.val - slot), by omega⟩ := by
          simp only [sw, blockSwapEquiv_apply, hslot_i, and_self, ↓reduceDIte]
        simp only [hsw, hslot_i, show ¬ (off + (i.val - slot) < outW) by omega, ↓reduceDIte]
        exact congrArg z (Fin.ext (by dsimp; omega))
      · have hsw : sw ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
          have hn2 : ¬ (off ≤ i.val ∧ i.val < off + q_ct) := by omega
          simp only [sw, blockSwapEquiv_apply, hslot_i, hn2, ↓reduceDIte]
        simp only [hsw, hslot_i, hi_out, ↓reduceDIte]
    · have hsw : sw ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        have hn1 : ¬ (slot ≤ i.val ∧ i.val < slot + q_ct) := by omega
        have hn2 : ¬ (off ≤ i.val ∧ i.val < off + q_ct) := by omega
        simp only [sw, blockSwapEquiv_apply, hn1, hn2, ↓reduceDIte]
      simp only [hsw, hi_out, ↓reduceDIte]
  have htail_iff (x : Fin outW → Bool) (z : Fin (M - outW) → Bool) :
      ((QuantumState.splitPrefix (by omega : off ≤ M - w_e)
        (splitBlock h_e_fit ((QuantumState.splitPrefix (by omega : outW ≤
          M)).symm (x, z) ∘ sw)).2).2 =
        fun _ => false) ↔ ((ez z).2.2.2 = fun _ => false) := by
    constructor <;> intro h <;> funext j
    · have hj := congrFun h ⟨j.val, by omega⟩
      simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
        splitBlock_apply,
        Function.comp_apply, show ¬ (off + j.val < off) by omega, ↓reduceIte] at hj
      have hsw : sw ⟨off + j.val + w_e, by omega⟩ = ⟨off + j.val + w_e, by omega⟩ := by
        have hn1 : ¬ (slot ≤ off + j.val + w_e ∧ off + j.val + w_e < slot + q_ct) := by omega
        have hn2 : ¬ (off ≤ off + j.val + w_e ∧ off + j.val + w_e < off + q_ct) := by omega
        simp only [sw, blockSwapEquiv_apply, hn1, hn2, ↓reduceDIte]
      simp only [hsw, show ¬ (off + j.val + w_e < outW) by omega, ↓reduceDIte] at hj
      simp only [ez, Equiv.coe_fn_mk]
      convert hj using 2; exact Fin.ext (by dsimp; omega)
    · simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
      splitBlock_apply, Function.comp_apply, show ¬ (off + j.val < off) by omega, ↓reduceIte]
      have hsw : sw ⟨off + j.val + w_e, by omega⟩ = ⟨off + j.val + w_e, by omega⟩ := by
        have hn1 : ¬ (slot ≤ off + j.val + w_e ∧ off + j.val + w_e < slot + q_ct) := by omega
        have hn2 : ¬ (off ≤ off + j.val + w_e ∧ off + j.val + w_e < off + q_ct) := by omega
        simp only [sw, blockSwapEquiv_apply, hn1, hn2, ↓reduceDIte]
      simp only [hsw, show ¬ (off + j.val + w_e < outW) by omega, ↓reduceDIte]
      have hj := congrFun h ⟨j.val, by omega⟩
      simp only [ez, Equiv.coe_fn_mk] at hj
      convert hj using 2; exact Fin.ext (by dsimp; omega)
  rw [← Equiv.sum_comp ez.symm]
  simp_rw [he_arg, hpre_arg, htail_iff, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Collapse `z4 = fun _ => false` and `z2 = fun _ => false` (by `hzero_slot`)!
  have hz2_zero (z1 : Fin (off - outW) → Bool) (z2 : Fin q_ct → Bool)
      (hz2 : z2 ≠ fun _ => false) :
      s_pre.density
        ((QuantumState.splitPrefix hout_off).symm
          (fun a => if h : slot ≤ a.val ∧ a.val < slot + q_ct then z2 ⟨a.val - slot, by omega⟩
            else u a, z1), ())
        ((QuantumState.splitPrefix hout_off).symm
          (fun a => if h : slot ≤ a.val ∧ a.val < slot + q_ct then z2 ⟨a.val - slot, by omega⟩
            else v a, z1), ()) = 0 := by
    have ⟨j, hj⟩ : ∃ j : Fin q_ct, z2 j = true := by
      by_contra h; push Not at h
      exact hz2 (funext fun j => by cases h' : z2 j <;> [rfl; exact absurd h' (h j)])
    apply hzero_slot
    refine ⟨j, Or.inl ?_⟩
    simp only [QuantumState.splitPrefix_symm_apply,
      show slot + j.val < outW by omega, show slot ≤ slot + j.val ∧ slot + j.val < slot + q_ct by
        omega, and_self, ↓reduceDIte]
    convert hj using 2; exact Fin.ext (by dsimp; omega)
  have hcol (z1 : Fin (off - outW) → Bool) :
      (∑ z2 : Fin q_ct → Bool, ∑ z3 : Fin (w_e - q_ct) → Bool,
        ∑ z4 : Fin (M - (off + w_e)) → Bool,
          s_e.density
            ((QuantumState.splitPrefix hq_w).symm (fun j => u ⟨slot + j.val, by omega⟩, z3), ())
            ((QuantumState.splitPrefix hq_w).symm (fun j => v ⟨slot + j.val, by omega⟩, z3), ()) *
          (s_pre.density
            ((QuantumState.splitPrefix hout_off).symm
              (fun a => if h : slot ≤ a.val ∧ a.val < slot + q_ct then z2 ⟨a.val - slot, by omega⟩
                else u a, z1), ())
            ((QuantumState.splitPrefix hout_off).symm
              (fun a => if h : slot ≤ a.val ∧ a.val < slot + q_ct then z2 ⟨a.val - slot, by omega⟩
                else v a, z1), ()) *
           ((if z4 = fun _ => false then (1 : ℂ) else 0) *
            star (if z4 = fun _ => false then (1 : ℂ) else 0)))) =
      s_pre.density
        ((QuantumState.splitPrefix hout_off).symm
          (fun a => if slot ≤ a.val ∧ a.val < slot + q_ct then false else u a, z1), ())
        ((QuantumState.splitPrefix hout_off).symm
          (fun a => if slot ≤ a.val ∧ a.val < slot + q_ct then false else v a, z1), ()) *
      ∑ z3 : Fin (w_e - q_ct) → Bool,
        s_e.density
          ((QuantumState.splitPrefix hq_w).symm (fun j => u ⟨slot + j.val, by omega⟩, z3), ())
          ((QuantumState.splitPrefix hq_w).symm (fun j => v ⟨slot + j.val, by omega⟩, z3), ()) := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · have hz4 (z3 : Fin (w_e - q_ct) → Bool) :
          (∑ z4 : Fin (M - (off + w_e)) → Bool,
            s_e.density
              ((QuantumState.splitPrefix hq_w).symm (fun j => u ⟨slot + j.val, by omega⟩, z3), ())
              ((QuantumState.splitPrefix hq_w).symm (fun j => v ⟨slot + j.val, by omega⟩, z3), ()) *
            (s_pre.density
              ((QuantumState.splitPrefix hout_off).symm
                (fun a => if _ : slot ≤ a.val ∧ a.val < slot + q_ct then false else u a, z1), ())
              ((QuantumState.splitPrefix hout_off).symm
                (fun a => if _ : slot ≤ a.val ∧ a.val < slot + q_ct then false else v a, z1), ()) *
             ((if z4 = fun _ => false then (1 : ℂ) else 0) *
              star (if z4 = fun _ => false then (1 : ℂ) else 0)))) =
          s_pre.density
            ((QuantumState.splitPrefix hout_off).symm
              (fun a => if slot ≤ a.val ∧ a.val < slot + q_ct then false else u a, z1), ())
            ((QuantumState.splitPrefix hout_off).symm
              (fun a => if slot ≤ a.val ∧ a.val < slot + q_ct then false else v a, z1), ()) *
          s_e.density
            ((QuantumState.splitPrefix hq_w).symm (fun j => u ⟨slot + j.val, by omega⟩, z3), ())
            ((QuantumState.splitPrefix hq_w).symm (fun j => v ⟨slot +
              j.val, by omega⟩, z3), ()) := by
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp [mul_comm]
        · intro z4 _ hz4'; simp [hz4']
        · simp
      simp_rw [hz4, ← Finset.mul_sum]
    · intro z2 _ hz2
      refine Finset.sum_eq_zero fun z3 _ => Finset.sum_eq_zero fun z4 _ => ?_
      rw [hz2_zero z1 z2 hz2]; simp
    · simp
  simp_rw [hcol, ← Finset.sum_mul]

/-- Rearrangement loop for the single-adversary hybrid reduction of `QSKE → EFIPair`:
starting from `ct_0 ⊗ … ⊗ ct_{K-2} ⊗ ct*` on `[0, K * q_ct)` with `|m⟩` already written on
`[q_fin, q_fin + K)` (`q_fin = K * q_ct`), moving each slot `idx < K` from its source position
`src(r, idx) = if idx < r then idx else if idx = r then K - 1 else idx - 1` into
`[q_fin + K + idx * Q_cap, q_fin + K + idx * Q_cap + q_ct)` produces the exact `efiState` in
`[q_fin, q_fin + K + K * Q_cap)` tensored with `|0⟩` everywhere else! -/
theorem efi_rearrange_loop_density {K q_ct Q_cap q_fin M : ℕ}
    (hK : 1 ≤ K) (hq_fin : K * q_ct = q_fin) (hq_cap : q_ct ≤ Q_cap)
    (hM : q_fin + (K + K * Q_cap) ≤ M) (rStar : Fin K)
    (m : BitString K) (cts_all : Fin K → QuantumState q_ct) :
    let srcIdx (i : Fin K) : Fin K :=
      if i.val < rStar.val then ⟨i.val, i.isLt⟩
      else if i.val = rStar.val then ⟨K - 1, by omega⟩
      else ⟨i.val - 1, by omega⟩
    let initCts : Fin K → QuantumState q_ct := fun j =>
      if j.val < rStar.val then cts_all ⟨j.val, j.isLt⟩
      else if h2 : j.val + 1 < K then cts_all ⟨j.val + 1, h2⟩
      else cts_all rStar
    let initDev : DeviceState M Unit Unit :=
      xorRangeDevice q_fin (List.ofFn m)
        ((QuantumState.tensorTuple initCts).toDevice (by omega))
    ∀ step (_hstep : step ≤ K),
      ∃ s_st : DeviceState M Unit Unit,
        ProbOracleComp.runWith (qHandler M)
          (OracleComp.iterate step
            (fun idx => do
              let s := if idx < rStar.val then idx else if idx = rStar.val then K - 1 else idx - 1
              swapBlock (s * q_ct) (q_fin + K + idx * Q_cap) q_ct
              pure (idx + 1)) 0) initDev = PMF.pure (step, s_st) ∧
        ∀ p q : (Fin M → Bool) × Unit,
          s_st.density p q =
            (∏ i : Fin K, (cts_all i).density
              (fun j : Fin q_ct =>
                p.1 ⟨(if i.val < step then q_fin + K + i.val * Q_cap
                      else (srcIdx i).val * q_ct) + j.val,
                  by
                    split_ifs
                    · have : i.val * Q_cap + j.val < K * Q_cap := by
                        calc i.val * Q_cap + j.val < i.val * Q_cap + Q_cap :=
                              Nat.add_lt_add_left (by omega) _
                          _ = (i.val + 1) * Q_cap := by ring
                          _ ≤ K * Q_cap := Nat.mul_le_mul_right Q_cap i.isLt
                      omega
                    · have : (srcIdx i).val * q_ct + j.val < K * q_ct := by
                        calc (srcIdx i).val * q_ct + j.val < (srcIdx i).val * q_ct + q_ct :=
                              Nat.add_lt_add_left j.isLt _
                          _ = ((srcIdx i).val + 1) * q_ct := by ring
                          _ ≤ K * q_ct := Nat.mul_le_mul_right q_ct (srcIdx i).isLt
                      omega⟩)
              (fun j : Fin q_ct =>
                q.1 ⟨(if i.val < step then q_fin + K + i.val * Q_cap
                      else (srcIdx i).val * q_ct) + j.val,
                  by
                    split_ifs
                    · have : i.val * Q_cap + j.val < K * Q_cap := by
                        calc i.val * Q_cap + j.val < i.val * Q_cap + Q_cap :=
                              Nat.add_lt_add_left (by omega) _
                          _ = (i.val + 1) * Q_cap := by ring
                          _ ≤ K * Q_cap := Nat.mul_le_mul_right Q_cap i.isLt
                      omega
                    · have : (srcIdx i).val * q_ct + j.val < K * q_ct := by
                        calc (srcIdx i).val * q_ct + j.val < (srcIdx i).val * q_ct + q_ct :=
                              Nat.add_lt_add_left j.isLt _
                          _ = ((srcIdx i).val + 1) * q_ct := by ring
                          _ ≤ K * q_ct := Nat.mul_le_mul_right q_ct (srcIdx i).isLt
                      omega⟩)) *
            ((if (∀ a : Fin M,
                (∀ i : Fin K, i.val < step →
                  ((srcIdx i).val * q_ct ≤ a.val → a.val < (srcIdx i).val * q_ct + q_ct →
                    p.1 a = false) ∧
                  (q_fin + K + i.val * Q_cap + q_ct ≤ a.val →
                    a.val < q_fin + K + (i.val + 1) * Q_cap → p.1 a = false)) ∧
                (∀ (_h1 : q_fin ≤ a.val) (_h2 : a.val < q_fin + K),
                  p.1 a = m ⟨a.val - q_fin, by omega⟩) ∧
                (q_fin + K + step * Q_cap ≤ a.val → p.1 a = false))
              then (1 : ℂ) else 0) *
             star (if (∀ a : Fin M,
                (∀ i : Fin K, i.val < step →
                  ((srcIdx i).val * q_ct ≤ a.val → a.val < (srcIdx i).val * q_ct + q_ct →
                    q.1 a = false) ∧
                  (q_fin + K + i.val * Q_cap + q_ct ≤ a.val →
                    a.val < q_fin + K + (i.val + 1) * Q_cap → q.1 a = false)) ∧
                (∀ (_h1 : q_fin ≤ a.val) (_h2 : a.val < q_fin + K),
                  q.1 a = m ⟨a.val - q_fin, by omega⟩) ∧
                (q_fin + K + step * Q_cap ≤ a.val → q.1 a = false))
              then (1 : ℂ) else 0)) := by
  intro srcIdx initCts initDev step
  have hsrc_inj : Function.Injective srcIdx := by
    intro a b hab
    have hval := congrArg Fin.val hab
    have ha := a.isLt; have hb := b.isLt; have hr := rStar.isLt
    dsimp only [srcIdx] at hval
    split_ifs at hval <;> dsimp only at hval <;> apply Fin.ext <;> omega
  have hsrc_bij : Function.Bijective srcIdx :=
    (Finite.injective_iff_bijective).mp hsrc_inj
  let srcEquiv : Fin K ≃ Fin K := Equiv.ofBijective srcIdx hsrc_bij
  have hinit_src (i : Fin K) : initCts (srcIdx i) = cts_all i := by
    have hi := i.isLt; have hr := rStar.isLt
    by_cases h1 : i.val < rStar.val
    · have hs : srcIdx i = ⟨i.val, hi⟩ := by simp only [srcIdx, h1, ↓reduceIte]
      rw [hs]; simp only [initCts, h1, ↓reduceIte]
    · by_cases h2 : i.val = rStar.val
      · have hs : srcIdx i = ⟨K - 1, by omega⟩ := by
          dsimp only [srcIdx]; rw [ite_eq_right h1, ite_eq_left h2]
        rw [hs]
        have hlt1 : ¬ (K - 1 < rStar.val) := by omega
        have hlt2 : ¬ (K - 1 + 1 < K) := by omega
        simp only [initCts, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]
        exact congrArg cts_all (Fin.ext h2.symm)
      · have hs : srcIdx i = ⟨i.val - 1, by omega⟩ := by
          dsimp only [srcIdx]; rw [ite_eq_right h1, ite_eq_right h2]
        rw [hs]
        have hlt1 : ¬ (i.val - 1 < rStar.val) := by omega
        have hlt2 : i.val - 1 + 1 < K := by omega
        simp only [initCts, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]
        exact congrArg cts_all (Fin.ext (by dsimp; omega))
  induction step with
  | zero =>
    intro _
    refine ⟨initDev, by simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure], fun p q => ?_⟩
    simp only [initDev, xorRangeDevice_density, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensorTuple_density,
      QuantumState.zero_density, pureState_apply, ket_apply, Nat.not_lt_zero, ↓reduceIte,
      IsEmpty.forall_iff, implies_true, true_and, zero_mul, add_zero]
    have hq_le : K * q_ct ≤ M := by omega
    have hx_lt (u : Fin M → Bool) (a : Fin M) (ha : a.val < q_fin) :
        xorRangeBits q_fin (List.ofFn m) u a = u a := by
      simp only [xorRangeBits_apply,
        show ¬ (q_fin ≤ a.val ∧ a.val < q_fin + (List.ofFn m).length) by
        omega, ↓reduceIte]
    have hprod_eq :
        (∏ j : Fin K, (initCts j).density
          (fun t : Fin q_ct => (QuantumState.splitPrefix hq_le
            (xorRangeBits q_fin (List.ofFn m) p.1)).1 ⟨j.val * q_ct + t.val, by
              calc j.val * q_ct + t.val < j.val * q_ct + q_ct := Nat.add_lt_add_left t.isLt _
                _ = (j.val + 1) * q_ct := by ring
                _ ≤ K * q_ct := Nat.mul_le_mul_right q_ct j.isLt⟩)
          (fun t : Fin q_ct => (QuantumState.splitPrefix hq_le
            (xorRangeBits q_fin (List.ofFn m) q.1)).1 ⟨j.val * q_ct + t.val, by
              calc j.val * q_ct + t.val < j.val * q_ct + q_ct := Nat.add_lt_add_left t.isLt _
                _ = (j.val + 1) * q_ct := by ring
                _ ≤ K * q_ct := Nat.mul_le_mul_right q_ct j.isLt⟩)) =
        ∏ i : Fin K, (cts_all i).density
          (fun t : Fin q_ct => p.1 ⟨(srcIdx i).val * q_ct + t.val, by
            have : (srcIdx i).val * q_ct + t.val < K * q_ct := by
              calc (srcIdx i).val * q_ct + t.val < (srcIdx i).val * q_ct + q_ct :=
                    Nat.add_lt_add_left t.isLt _
                _ = ((srcIdx i).val + 1) * q_ct := by ring
                _ ≤ K * q_ct := Nat.mul_le_mul_right q_ct (srcIdx i).isLt
            omega⟩)
          (fun t : Fin q_ct => q.1 ⟨(srcIdx i).val * q_ct + t.val, by
            have : (srcIdx i).val * q_ct + t.val < K * q_ct := by
              calc (srcIdx i).val * q_ct + t.val < (srcIdx i).val * q_ct + q_ct :=
                    Nat.add_lt_add_left t.isLt _
                _ = ((srcIdx i).val + 1) * q_ct := by ring
                _ ≤ K * q_ct := Nat.mul_le_mul_right q_ct (srcIdx i).isLt
            omega⟩) := by
      rw [← Equiv.prod_comp srcEquiv]
      refine Finset.prod_congr rfl fun i _ => ?_
      change (initCts (srcIdx i)).density _ _ = _
      rw [hinit_src i]
      congr 1 <;> funext t <;> simp only [QuantumState.splitPrefix_apply] <;>
        exact hx_lt _ _ (by
          change (srcIdx i).val * q_ct + t.val < q_fin
          have : (srcIdx i).val * q_ct + t.val < K * q_ct := by
            calc (srcIdx i).val * q_ct + t.val < (srcIdx i).val * q_ct + q_ct :=
                  Nat.add_lt_add_left t.isLt _
              _ = ((srcIdx i).val + 1) * q_ct := by ring
              _ ≤ K * q_ct := Nat.mul_le_mul_right q_ct (srcIdx i).isLt
          omega)
    have htail_iff (u : Fin M → Bool) :
        ((QuantumState.splitPrefix hq_le (xorRangeBits q_fin (List.ofFn m) u)).2 =
          fun _ => false) ↔
        (∀ a : Fin M,
          (∀ (_h1 : q_fin ≤ a.val) (_h2 : a.val < q_fin + K), u a = m ⟨a.val - q_fin, by omega⟩) ∧
          (q_fin + K ≤ a.val → u a = false)) := by
      constructor
      · intro h a
        constructor
        · intro h1 h2
          have hj := congrFun h ⟨a.val - q_fin, by omega⟩
          simp only [QuantumState.splitPrefix_apply, xorRangeBits_apply, List.length_ofFn,
            show q_fin ≤ K * q_ct + (a.val - q_fin) ∧ K * q_ct + (a.val - q_fin) < q_fin + K by
              omega, and_self, ↓reduceIte] at hj
          have hget : (List.ofFn m).getD (K * q_ct + (a.val - q_fin) - q_fin) false =
              m ⟨a.val - q_fin, by omega⟩ := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
            exact congrArg m (Fin.ext (by dsimp; omega))
          rw [hget] at hj
          have hxb : u ⟨K * q_ct + (a.val - q_fin), by omega⟩ = m ⟨a.val - q_fin, by omega⟩ := by
            cases h' : u ⟨K * q_ct + (a.val - q_fin), by omega⟩ <;>
              cases h'' : m ⟨a.val - q_fin, by omega⟩ <;> simp_all
          convert hxb using 2; exact Fin.ext (by dsimp; omega)
        · intro ha
          have hj := congrFun h ⟨a.val - q_fin, by omega⟩
          simp only [QuantumState.splitPrefix_apply, xorRangeBits_apply, List.length_ofFn,
            show ¬ (q_fin ≤ K * q_ct + (a.val - q_fin) ∧ K * q_ct + (a.val - q_fin) < q_fin + K) by
              omega, ↓reduceIte] at hj
          convert hj using 2; exact Fin.ext (by dsimp; omega)
      · intro h; funext j
        simp only [QuantumState.splitPrefix_apply, xorRangeBits_apply, List.length_ofFn]
        by_cases hj : j.val < K
        · have hb : q_fin ≤ K * q_ct + j.val ∧ K * q_ct + j.val < q_fin + K := by omega
          simp only [hb, and_self, ↓reduceIte]
          have hget : (List.ofFn m).getD (K * q_ct + j.val - q_fin) false = m ⟨j.val, hj⟩ := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
            exact congrArg m (Fin.ext (by dsimp; omega))
          rw [hget]
          have hu := (h ⟨K * q_ct + j.val, by have := j.isLt; omega⟩).1 (by dsimp; omega)
            (by dsimp; omega)
          have hu' : u ⟨K * q_ct + j.val, by have := j.isLt; omega⟩ = m ⟨j.val, hj⟩ := by
            convert hu using 2; exact Fin.ext (by dsimp; omega)
          rw [hu', Bool.xor_self]
        · have hb : ¬ (q_fin ≤ K * q_ct + j.val ∧ K * q_ct + j.val < q_fin + K) := by omega
          simp only [hb, ↓reduceIte]
          exact (h ⟨K * q_ct + j.val, by have := j.isLt; omega⟩).2 (by dsimp; omega)
    simp only [hprod_eq, htail_iff]
  | succ step ih =>
    intro hstep
    obtain ⟨s_st, hrun_st, hdens_st⟩ := ih (by omega)
    have hstk : step < K := by omega
    let cur : Fin K := ⟨step, hstk⟩
    have hsrc_val : (srcIdx cur).val =
        if step < rStar.val then step else if step = rStar.val then K - 1 else step - 1 := by
      dsimp only [srcIdx, cur]; split_ifs <;> rfl
    have hsrc_mul : (srcIdx cur).val * q_ct + q_ct ≤ q_fin := by
      have : ((srcIdx cur).val + 1) * q_ct ≤ K * q_ct := Nat.mul_le_mul_right q_ct (srcIdx cur).isLt
      linarith
    have hdst_mul : step * Q_cap + Q_cap ≤ K * Q_cap := by
      have : (step + 1) * Q_cap ≤ K * Q_cap := Nat.mul_le_mul_right Q_cap hstep
      linarith
    have hsw1 : (srcIdx cur).val * q_ct + q_ct ≤ M := by omega
    have hsw2 : q_fin + K + step * Q_cap + q_ct ≤ M := by omega
    have hdisj : (srcIdx cur).val * q_ct + q_ct ≤ q_fin + K + step * Q_cap ∨
        q_fin + K + step * Q_cap + q_ct ≤ (srcIdx cur).val * q_ct := Or.inl (by omega)
    let sw := blockSwapEquiv (m := M) ((srcIdx cur).val * q_ct) (q_fin + K + step * Q_cap) q_ct
      hsw1 hsw2 hdisj
    refine ⟨permDevice sw s_st, ?_, fun p q => ?_⟩
    · rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, hrun_st, PMF.pure_bind,
        ProbOracleComp.runWith_bind]
      simp only [← hsrc_val]
      rw [runWith_swapBlock _ _ _ hsw1 hsw2 hdisj, PMF.pure_bind, ProbOracleComp.runWith_pure]
    · rw [permDevice_density, hdens_st]
      have hsw_id (a : Fin M)
          (h1 : ¬ ((srcIdx cur).val * q_ct ≤ a.val ∧ a.val < (srcIdx cur).val * q_ct + q_ct))
          (h2 : ¬ (q_fin + K + step * Q_cap ≤ a.val ∧ a.val < q_fin + K + step * Q_cap + q_ct)) :
          sw a = a := by
        simp only [sw, blockSwapEquiv_apply, h1, h2, ↓reduceDIte]
      have hct_i (u : Fin M → Bool) (i : Fin K) (j : Fin q_ct) :
          u (sw ⟨(if i.val < step then q_fin + K + i.val * Q_cap
                else (srcIdx i).val * q_ct) + j.val,
            by
              split_ifs
              · have : i.val * Q_cap + j.val < K * Q_cap := by
                  calc i.val * Q_cap + j.val < i.val * Q_cap + Q_cap :=
                        Nat.add_lt_add_left (by omega) _
                    _ = (i.val + 1) * Q_cap := by ring
                    _ ≤ K * Q_cap := Nat.mul_le_mul_right Q_cap i.isLt
                omega
              · have : (srcIdx i).val * q_ct + j.val < K * q_ct := by
                  calc (srcIdx i).val * q_ct + j.val < (srcIdx i).val * q_ct + q_ct :=
                        Nat.add_lt_add_left j.isLt _
                    _ = ((srcIdx i).val + 1) * q_ct := by ring
                    _ ≤ K * q_ct := Nat.mul_le_mul_right q_ct (srcIdx i).isLt
                omega⟩) =
          u ⟨(if i.val < step + 1 then q_fin + K + i.val * Q_cap
              else (srcIdx i).val * q_ct) + j.val,
            by
              split_ifs
              · have : i.val * Q_cap + j.val < K * Q_cap := by
                  calc i.val * Q_cap + j.val < i.val * Q_cap + Q_cap :=
                        Nat.add_lt_add_left (by omega) _
                    _ = (i.val + 1) * Q_cap := by ring
                    _ ≤ K * Q_cap := Nat.mul_le_mul_right Q_cap i.isLt
                omega
              · have : (srcIdx i).val * q_ct + j.val < K * q_ct := by
                  calc (srcIdx i).val * q_ct + j.val < (srcIdx i).val * q_ct + q_ct :=
                        Nat.add_lt_add_left j.isLt _
                    _ = ((srcIdx i).val + 1) * q_ct := by ring
                    _ ≤ K * q_ct := Nat.mul_le_mul_right q_ct (srcIdx i).isLt
                omega⟩ := by
        by_cases hist : i.val = step
        · have hi_eq : i = cur := Fin.ext hist
          subst hi_eq
          have hidxL : (⟨(if cur.val < step then q_fin + K + cur.val * Q_cap
                else (srcIdx cur).val * q_ct) + j.val, by
                split_ifs
                · have : cur.val * Q_cap + j.val < K * Q_cap := by
                    calc cur.val * Q_cap + j.val < cur.val * Q_cap + Q_cap :=
                          Nat.add_lt_add_left (by omega) _
                      _ = (cur.val + 1) * Q_cap := by ring
                      _ ≤ K * Q_cap := Nat.mul_le_mul_right Q_cap cur.isLt
                  omega
                · have : (srcIdx cur).val * q_ct + j.val < K * q_ct := by
                    calc (srcIdx cur).val * q_ct + j.val < (srcIdx cur).val * q_ct + q_ct :=
                          Nat.add_lt_add_left j.isLt _
                      _ = ((srcIdx cur).val + 1) * q_ct := by ring
                      _ ≤ K * q_ct := Nat.mul_le_mul_right q_ct (srcIdx cur).isLt
                  omega⟩ : Fin M) = ⟨(srcIdx cur).val * q_ct + j.val, by
                    have := j.isLt; omega⟩ := Fin.ext (by dsimp [cur]; simp)
          have hidxR : (⟨(if cur.val < step + 1 then q_fin + K + cur.val * Q_cap
                else (srcIdx cur).val * q_ct) + j.val, by
                split_ifs
                · have : cur.val * Q_cap + j.val < K * Q_cap := by
                    calc cur.val * Q_cap + j.val < cur.val * Q_cap + Q_cap :=
                          Nat.add_lt_add_left (by omega) _
                      _ = (cur.val + 1) * Q_cap := by ring
                      _ ≤ K * Q_cap := Nat.mul_le_mul_right Q_cap cur.isLt
                  omega
                · have : (srcIdx cur).val * q_ct + j.val < K * q_ct := by
                    calc (srcIdx cur).val * q_ct + j.val < (srcIdx cur).val * q_ct + q_ct :=
                          Nat.add_lt_add_left j.isLt _
                      _ = ((srcIdx cur).val + 1) * q_ct := by ring
                      _ ≤ K * q_ct := Nat.mul_le_mul_right q_ct (srcIdx cur).isLt
                  omega⟩ : Fin M) = ⟨q_fin + K + step * Q_cap + j.val, by
                    have := j.isLt; omega⟩ := Fin.ext (by dsimp [cur]; simp)
          rw [hidxL, hidxR]
          have hb1 : (srcIdx cur).val * q_ct ≤ (srcIdx cur).val * q_ct + j.val ∧
              (srcIdx cur).val * q_ct + j.val < (srcIdx cur).val * q_ct + q_ct := by
            have := j.isLt; omega
          have hsw_val : sw ⟨(srcIdx cur).val * q_ct + j.val, by have := j.isLt; omega⟩ =
              ⟨q_fin + K + step * Q_cap + j.val, by have := j.isLt; omega⟩ := by
            simp only [sw, blockSwapEquiv_apply, hb1, and_self, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          rw [hsw_val]
        · have hiff : (i.val < step) ↔ (i.val < step + 1) := by omega
          simp only [hiff]
          congr 1
          apply hsw_id
          · dsimp only
            split_ifs with hlt
            · omega
            · have hne : srcIdx i ≠ srcIdx cur := fun h => hist (congrArg Fin.val (hsrc_inj h))
              have hne_v : (srcIdx i).val ≠ (srcIdx cur).val := fun h => hne (Fin.ext h)
              rcases lt_or_gt_of_ne hne_v with hlt' | hgt'
              · have : (srcIdx i).val * q_ct + q_ct ≤ (srcIdx cur).val * q_ct := by
                  have := Nat.mul_le_mul_right q_ct hlt'; linarith
                have := j.isLt; omega
              · have : (srcIdx cur).val * q_ct + q_ct ≤ (srcIdx i).val * q_ct := by
                  have := Nat.mul_le_mul_right q_ct hgt'; linarith
                have := j.isLt; omega
          · dsimp only
            split_ifs with hlt
            · have : i.val * Q_cap + Q_cap ≤ step * Q_cap := by
                have := Nat.mul_le_mul_right Q_cap (by omega : i.val + 1 ≤ step); linarith
              have := j.isLt; omega
            · have : (srcIdx i).val * q_ct + j.val < q_fin := by
                have : ((srcIdx i).val + 1) * q_ct ≤ K * q_ct :=
                  Nat.mul_le_mul_right q_ct (srcIdx i).isLt
                have := j.isLt; linarith
              omega
      have hpred (u : Fin M → Bool) :
          (∀ a : Fin M,
            (∀ i : Fin K, i.val < step →
              ((srcIdx i).val * q_ct ≤ a.val → a.val < (srcIdx i).val * q_ct + q_ct →
                u (sw a) = false) ∧
              (q_fin + K + i.val * Q_cap + q_ct ≤ a.val →
                a.val < q_fin + K + (i.val + 1) * Q_cap → u (sw a) = false)) ∧
            (∀ (_h1 : q_fin ≤ a.val) (_h2 : a.val < q_fin + K),
              u (sw a) = m ⟨a.val - q_fin, by omega⟩) ∧
            (q_fin + K + step * Q_cap ≤ a.val → u (sw a) = false)) ↔
          (∀ a : Fin M,
            (∀ i : Fin K, i.val < step + 1 →
              ((srcIdx i).val * q_ct ≤ a.val → a.val < (srcIdx i).val * q_ct + q_ct →
                u a = false) ∧
              (q_fin + K + i.val * Q_cap + q_ct ≤ a.val →
                a.val < q_fin + K + (i.val + 1) * Q_cap → u a = false)) ∧
            (∀ (_h1 : q_fin ≤ a.val) (_h2 : a.val < q_fin + K),
              u a = m ⟨a.val - q_fin, by omega⟩) ∧
            (q_fin + K + (step + 1) * Q_cap ≤ a.val → u a = false)) := by
        have hstQ : (step + 1) * Q_cap = step * Q_cap + Q_cap := by ring
        constructor
        · intro h a
          refine ⟨fun i hi => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩, fun h1 h2 => ?_, fun ha => ?_⟩
          · by_cases hist : i.val < step
            · have hne : (srcIdx i).val ≠ (srcIdx cur).val := fun hv =>
                (by omega : i.val ≠ step) (congrArg Fin.val (hsrc_inj (Fin.ext hv)))
              have hdisj_i : ¬ ((srcIdx cur).val * q_ct ≤ a.val ∧
                  a.val < (srcIdx cur).val * q_ct + q_ct) := by
                rcases lt_or_gt_of_ne hne with hlt' | hgt'
                · have : (srcIdx i).val * q_ct + q_ct ≤ (srcIdx cur).val * q_ct := by
                    have := Nat.mul_le_mul_right q_ct hlt'; linarith
                  omega
                · have : (srcIdx cur).val * q_ct + q_ct ≤ (srcIdx i).val * q_ct := by
                    have := Nat.mul_le_mul_right q_ct hgt'; linarith
                  omega
              have ha_lt : a.val < q_fin := by
                have : ((srcIdx i).val + 1) * q_ct ≤ K * q_ct :=
                  Nat.mul_le_mul_right q_ct (srcIdx i).isLt
                linarith
              have := ((h a).1 i hist).1 h1 h2
              rwa [hsw_id a hdisj_i (by omega)] at this
            · have hi_eq : i = cur := Fin.ext (by dsimp [cur]; omega)
              subst hi_eq
              have hpos : q_fin + K + step * Q_cap + (a.val - (srcIdx cur).val * q_ct) < M := by
                omega
              have := (h ⟨q_fin + K + step * Q_cap + (a.val - (srcIdx cur).val * q_ct), hpos⟩).2.2
                (by dsimp; omega)
              have hn1 : ¬ ((srcIdx cur).val * q_ct ≤ q_fin + K + step * Q_cap +
                  (a.val - (srcIdx cur).val * q_ct) ∧
                q_fin + K + step * Q_cap + (a.val - (srcIdx cur).val * q_ct) <
                  (srcIdx cur).val * q_ct + q_ct) := by omega
              have hb2 : q_fin + K + step * Q_cap ≤ q_fin + K + step * Q_cap +
                  (a.val - (srcIdx cur).val * q_ct) ∧
                q_fin + K + step * Q_cap + (a.val - (srcIdx cur).val * q_ct) <
                  q_fin + K + step * Q_cap + q_ct := by omega
              have hsw_eq : sw ⟨q_fin + K + step * Q_cap + (a.val - (srcIdx cur).val * q_ct),
                  hpos⟩ = a := by
                simp only [sw, blockSwapEquiv_apply, hn1, hb2, and_self, ↓reduceDIte]
                exact Fin.ext (by dsimp; omega)
              rwa [hsw_eq] at this
          · by_cases hist : i.val < step
            · have hle : i.val * Q_cap + Q_cap ≤ step * Q_cap := by
                have := Nat.mul_le_mul_right Q_cap (by omega : i.val + 1 ≤ step); linarith
              have hiQ : (i.val + 1) * Q_cap = i.val * Q_cap + Q_cap := by ring
              have := ((h a).1 i hist).2 h1 h2
              rwa [hsw_id a (by omega) (by omega)] at this
            · have hi_eq : i.val = step := by omega
              rw [hi_eq] at h1 h2
              have := (h a).2.2 (by omega)
              rwa [hsw_id a (by omega) (by omega)] at this
          · have := (h a).2.1 h1 h2
            rwa [hsw_id a (by omega) (by omega)] at this
          · have := (h a).2.2 (by omega)
            rwa [hsw_id a (by omega) (by omega)] at this
        · intro h a
          refine ⟨fun i hi => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩, fun h1 h2 => ?_, fun ha => ?_⟩
          · have hne : (srcIdx i).val ≠ (srcIdx cur).val := fun hv =>
              (by omega : i.val ≠ step) (congrArg Fin.val (hsrc_inj (Fin.ext hv)))
            have hdisj_i : ¬ ((srcIdx cur).val * q_ct ≤ a.val ∧
                a.val < (srcIdx cur).val * q_ct + q_ct) := by
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · have : (srcIdx i).val * q_ct + q_ct ≤ (srcIdx cur).val * q_ct := by
                  have := Nat.mul_le_mul_right q_ct hlt'; linarith
                omega
              · have : (srcIdx cur).val * q_ct + q_ct ≤ (srcIdx i).val * q_ct := by
                  have := Nat.mul_le_mul_right q_ct hgt'; linarith
                omega
            have ha_lt : a.val < q_fin := by
              have : ((srcIdx i).val + 1) * q_ct ≤ K * q_ct :=
                Nat.mul_le_mul_right q_ct (srcIdx i).isLt
              linarith
            rw [hsw_id a hdisj_i (by omega)]
            exact ((h a).1 i (by omega)).1 h1 h2
          · have hle : i.val * Q_cap + Q_cap ≤ step * Q_cap := by
              have := Nat.mul_le_mul_right Q_cap (by omega : i.val + 1 ≤ step); linarith
            have hiQ : (i.val + 1) * Q_cap = i.val * Q_cap + Q_cap := by ring
            rw [hsw_id a (by omega) (by omega)]
            exact ((h a).1 i (by omega)).2 h1 h2
          · rw [hsw_id a (by omega) (by omega)]
            exact (h a).2.1 h1 h2
          · by_cases ha1 : a.val < q_fin + K + step * Q_cap + q_ct
            · have hn1 : ¬ ((srcIdx cur).val * q_ct ≤ a.val ∧
                  a.val < (srcIdx cur).val * q_ct + q_ct) := by omega
              have hb2 : q_fin + K + step * Q_cap ≤ a.val ∧
                  a.val < q_fin + K + step * Q_cap + q_ct := ⟨ha, ha1⟩
              have hsw_a : sw a = ⟨(srcIdx cur).val * q_ct +
                  (a.val - (q_fin + K + step * Q_cap)), by omega⟩ := by
                simp only [sw, blockSwapEquiv_apply, hn1, hb2, and_self, ↓reduceDIte]
              rw [hsw_a]
              exact ((h _).1 cur (by dsimp [cur]; omega)).1 (by dsimp; omega) (by dsimp; omega)
            · by_cases ha2 : a.val < q_fin + K + (step + 1) * Q_cap
              · rw [hsw_id a (by omega) (by omega)]
                exact ((h a).1 cur (by dsimp [cur]; omega)).2 (by dsimp [cur]; omega)
                  (by dsimp [cur]; omega)
              · rw [hsw_id a (by omega) (by omega)]
                exact (h a).2.2 (by omega)
      simp only [Function.comp_apply, hct_i, hpred]

end Papers.arxiv_2506_19542
