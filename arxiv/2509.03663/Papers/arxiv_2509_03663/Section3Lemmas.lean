module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudi Brits, Muhammad Hassen, Cheick Toure,
   "The Multiplicative Kowalski-Slodkowski Theorem for Hermitian Algebras", arXiv:2509.03663,
   https://arxiv.org/abs/2509.03663v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03663.PtakAsymptotics

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Section 3 Perturbation Lemmas for `arXiv:2509.03663v2`

Exponential and resolvent perturbation lemmas (Lemmas 3.5–3.7: , ,
) from Section 3 of Brits, Hassen, and Touré, *"The Multiplicative
Kowalski-Słodkowski Theorem for Hermitian Algebras"* (`arXiv:2509.03663v2`), on unital Hermitian
complex Banach `⋆`-algebras without assuming `[ContinuousStar A]`.
-/

public section

namespace Papers.arxiv_2509_03663

open Filter Topology StarAlgebra
open scoped ENNReal NNReal

/-! ### Private spectral and resolvent perturbation helpers -/

private lemma isNormalModRadical_algebraMap_sub {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (z : ℂ) {x : A} (hx : IsNormalModRadical x) :
    IsNormalModRadical (algebraMap ℂ A z - x) := by
  rw [IsNormalModRadical.iff_mkStarAlgHom_commute] at hx ⊢
  set q : JacobsonQuotient A := JacobsonQuotient.mkStarAlgHom x
  have hmap : JacobsonQuotient.mkStarAlgHom (algebraMap ℂ A z - x) = z • 1 - q := by
    rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, map_one]
  rw [hmap, star_sub, star_smul, star_one]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one, hx]
  have hscalar : (star z • (z • (1 : JacobsonQuotient A))) = z • (star z • 1) := by
    rw [smul_smul, smul_smul, mul_comm]
  rw [hscalar]; abel

private lemma gelfandRadius_le_of_spectrum_norm_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {x : A} {C : ℝ} (hC : 0 ≤ C) (h : ∀ z ∈ spectrum ℂ x, ‖z‖ ≤ C) :
    gelfandRadius x ≤ C := by
  have hrad : spectralRadius ℂ x ≤ ENNReal.ofReal C := by
    refine iSup_le fun z ↦ iSup_le fun hz ↦ ?_
    rw [quasispectrum_eq_spectrum_union_zero] at hz
    rcases hz with hz | rfl
    · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (h z hz)
    · simp
  rwa [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_le_ofReal_iff hC] at hrad

private lemma mem_spectrum_add_inv_smul_mul {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsSpectrallyMultiplicative φ) {α cα w₀ : ℂ} (hα : α ≠ 0) {x u : A}
    (hc : φ (α • (1 : A) + x) = cα * α) (hu : φ u = w₀) :
    cα * w₀ ∈ spectrum ℂ (u + α⁻¹ • (x * u)) := by
  have hprod : α * (cα * w₀) ∈ spectrum ℂ ((α • (1 : A) + x) * u) := by
    have hmul : α * (cα * w₀) = φ (α • (1 : A) + x) * φ u := by rw [hc, hu]; ring
    rw [hmul]; exact hφ (α • (1 : A) + x) u
  rw [spectrum.mem_iff] at hprod ⊢
  intro hunit
  apply hprod
  have hid : algebraMap ℂ A (α * (cα * w₀)) - (α • (1 : A) + x) * u =
      α • (algebraMap ℂ A (cα * w₀) - (u + α⁻¹ • (x * u))) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, add_mul,
      smul_mul_assoc, one_mul, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hα, one_smul]
  rw [hid, Algebra.smul_def]
  exact ((IsUnit.mk0 α hα).map (algebraMap ℂ A)).mul hunit

/-! ### Section 3 perturbation lemmas (Lemmas 3.5–3.7) -/

section HermitianTheory

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [StarModule ℂ A] [IsHermitianStarAlgebra A]

private lemma characterGenerating_realPart_and_imagPart_eq_zero {φ : A → ℂ}
    (hcont : Continuous φ) (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) {x : A}
    (hψx : characterGenerating φ x = 0) :
    characterGenerating φ (realPart x : A) = 0 ∧
      characterGenerating φ (imaginaryPart x : A) = 0 := by
  set ψ := characterGeneratingAlgHom φ hcont hφ hone
  have hR_im : (ψ (realPart x : A)).im = 0 := by
    rw [characterGeneratingAlgHom_eq_of_isSelfAdjoint φ hcont hφ hone (realPart x).2]
    exact im_eq_zero_of_isSpectrallyMultiplicative hφ hone (realPart x).2
  have hI_im : (ψ (imaginaryPart x : A)).im = 0 := by
    rw [characterGeneratingAlgHom_eq_of_isSelfAdjoint φ hcont hφ hone (imaginaryPart x).2]
    exact im_eq_zero_of_isSpectrallyMultiplicative hφ hone (imaginaryPart x).2
  have hdecomp : ψ (realPart x : A) + Complex.I * ψ (imaginaryPart x : A) = 0 := by
    have hx := congrArg ψ (realPart_add_I_smul_imaginaryPart x)
    rwa [map_add, map_smul, smul_eq_mul, characterGeneratingAlgHom_apply φ hcont hφ hone x,
      hψx] at hx
  have hre := congrArg Complex.re hdecomp
  have him := congrArg Complex.im hdecomp
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, hI_im, neg_zero, add_zero, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    hR_im, zero_add, Complex.zero_im] at him
  exact ⟨Complex.ext hre hR_im, Complex.ext him hI_im⟩

private lemma sq_mem_spectralNonnegCone {h : A} (hh : IsSelfAdjoint h) :
    h ^ 2 ∈ spectralNonnegCone A := by
  have hid : h ^ 2 = star h * h := by rw [sq, hh.star_eq]
  exact hid ▸ IsHermitianStarAlgebra.star_mul_self_mem_spectralNonnegCone h

private lemma sumSq_realPart_imagPart_mem_spectralNonnegCone (x : A) :
    (realPart x : A) ^ 2 + (imaginaryPart x : A) ^ 2 ∈ spectralNonnegCone A :=
  IsHermitianStarAlgebra.add_mem_spectralNonnegCone
    (sq_mem_spectralNonnegCone (realPart x).2)
    (sq_mem_spectralNonnegCone (imaginaryPart x).2)

private lemma expTestArg_mem_spectralPosCone (x : A) (n : ℕ+) :
    (realPart x : A) ^ 2 + (imaginaryPart x : A) ^ 2 +
      (2 / (n : ℝ) ^ 2) • (1 : A) ∈ spectralPosCone A := by
  have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  exact add_smul_one_mem_spectralPosCone (sumSq_realPart_imagPart_mem_spectralNonnegCone x)
    (by positivity)

private noncomputable def expTestSqrt (x : A) (n : ℕ+) : A :=
  posSqrt (expTestArg_mem_spectralPosCone x n)

private noncomputable def expTestSeq (x : A) (n : ℕ+) : A :=
  NormedSpace.exp (-(n : ℝ) • expTestSqrt x n)

private lemma algHom_apply_posSqrt_of_sq_eq (ψ : A →ₐ[ℂ] ℂ) {H : A}
    (hH : H ∈ spectralPosCone A) {c : ℝ} (hc : 0 ≤ c) (hsq : ψ H = ((c ^ 2 : ℝ) : ℂ)) :
    ψ (posSqrt hH) = (c : ℂ) := by
  obtain ⟨him, hre⟩ :=
    (mem_spectralPosCone_posSqrt hH).2 _ ((isCharacter_coe_algHom ψ).mem_spectrum (posSqrt hH))
  set r : ℝ := (ψ (posSqrt hH)).re
  have hψs : ψ (posSqrt hH) = (r : ℂ) := Complex.ext rfl (by simpa using him)
  have hr_sq : r ^ 2 = c ^ 2 := by
    have hmul : ψ (posSqrt hH * posSqrt hH) = ψ H := congrArg ψ (posSqrt_mul_self hH)
    rw [map_mul, hψs, ← Complex.ofReal_mul, ← sq, hsq] at hmul
    exact Complex.ofReal_inj.mp hmul
  rw [hψs, show r = c by nlinarith [hre, hc, hr_sq]]

private lemma apply_expTestSeq_eq {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) {x : A}
    (hψx : characterGenerating φ x = 0) (n : ℕ+) :
    φ (expTestSeq x n) = (Real.exp (-√2) : ℂ) := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  set ψ := characterGeneratingAlgHom φ hcont hφ hone
  obtain ⟨hψR, hψI⟩ := characterGenerating_realPart_and_imagPart_eq_zero hcont hφ hone hψx
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hψ_arg : ψ ((realPart x : A) ^ 2 + (imaginaryPart x : A) ^ 2 +
      (2 / (n : ℝ) ^ 2) • (1 : A)) = (((√2 / (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.coe_smul, map_add, map_add, map_pow, map_pow, map_smul, map_one,
      characterGeneratingAlgHom_apply, hψR, characterGeneratingAlgHom_apply, hψI, smul_eq_mul,
      mul_one, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  have hψ_sqrt : ψ (expTestSqrt x n) = ((√2 / (n : ℝ) : ℝ) : ℂ) :=
    algHom_apply_posSqrt_of_sq_eq ψ (expTestArg_mem_spectralPosCone x n) (by positivity) hψ_arg
  have h1 := characterGeneratingAlgHom_eq_of_mem_connectedComponent φ hcont hφ hone
    (unitExp_mem_connectedComponent_one (-(n : ℝ) • expTestSqrt x n))
  rw [coe_unitExp, characterGeneratingAlgHom_apply] at h1
  rw [show expTestSeq x n = NormedSpace.exp (-(n : ℝ) • expTestSqrt x n) from rfl, ← h1,
    ← characterGeneratingAlgHom_apply φ hcont hφ hone]
  have hexp : ψ (NormedSpace.exp (-(n : ℝ) • expTestSqrt x n)) =
      Complex.exp (ψ (-(n : ℝ) • expTestSqrt x n)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp ψ (continuous_characterGeneratingAlgHom φ hcont hφ hone) _
  rw [hexp, neg_smul, ← Complex.coe_smul, map_neg, map_smul, hψ_sqrt, smul_eq_mul]
  have harg : -(((n : ℝ) : ℂ) * ((√2 / (n : ℝ) : ℝ) : ℂ)) = ((-√2 : ℝ) : ℂ) := by
    push_cast; field_simp [hn_pos.ne']
  rw [harg, ← Complex.ofReal_exp]

private lemma tendsto_ptakRadius_mul_zero_of_realPart_imagPart (x : A) {W : ℕ+ → A}
    (hR : Tendsto (fun n : ℕ+ ↦ ptakRadius ((realPart x : A) * W n)) atTop (𝓝 0))
    (hI : Tendsto (fun n : ℕ+ ↦ ptakRadius ((imaginaryPart x : A) * W n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ+ ↦ ptakRadius (x * W n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ ptakRadius_nonneg _) (fun n ↦ ?_) (by simpa using hR.add hI)
  calc
    ptakRadius (x * W n)
        = ptakRadius ((realPart x : A) * W n +
            Complex.I • ((imaginaryPart x : A) * W n)) := by
              rw [← smul_mul_assoc, ← add_mul, realPart_add_I_smul_imaginaryPart]
    _ ≤ ptakRadius ((realPart x : A) * W n) +
          ptakRadius (Complex.I • ((imaginaryPart x : A) * W n)) :=
            IsHermitianStarAlgebra.ptakRadius_add_le _ _
    _ = ptakRadius ((realPart x : A) * W n) +
          ptakRadius ((imaginaryPart x : A) * W n) := by
            rw [ptakRadius_smul, Complex.norm_I, one_mul]

private lemma tendsto_ptakRadius_mul_expTestSeq_zero (x : A) :
    Tendsto (fun n : ℕ+ ↦ ptakRadius (x * expTestSeq x n)) atTop (𝓝 0) := by
  have hS := tendsto_ptakRadius_mul_exp_neg_zero_of_mem_spectralPosCone
    (fun n ↦ mem_spectralPosCone_posSqrt (expTestArg_mem_spectralPosCone x n))
  have hcomp : ∀ {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b),
      a ^ 2 + b ^ 2 = (realPart x : A) ^ 2 + (imaginaryPart x : A) ^ 2 →
        Tendsto (fun n : ℕ+ ↦ ptakRadius (a * expTestSeq x n)) atTop (𝓝 0) := by
    intro a b ha hb hab
    have hlt : ∀ n : ℕ+, spectralLt (posSqrt (sq_add_inv_sq_mem_spectralPosCone ha n) ^ 2)
        (expTestSqrt x n ^ 2) := fun n ↦ by
      rw [spectralLt_iff, sq (posSqrt _), posSqrt_mul_self, sq (expTestSqrt x n), expTestSqrt,
        posSqrt_mul_self, ← hab,
        show (2 / (n : ℝ) ^ 2 : ℝ) = 1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 by ring, add_smul]
      convert sq_add_inv_sq_mem_spectralPosCone hb n using 1
      abel
    exact tendsto_ptakRadius_mul_zero_of_posSqrt_sq_add_inv_sq ha
      (tendsto_ptakRadius_mul_zero_of_sq_spectralLt
        (fun _ ↦ isSelfAdjoint_posSqrt _) (fun _ ↦ isSelfAdjoint_posSqrt _) hlt hS)
  exact tendsto_ptakRadius_mul_zero_of_realPart_imagPart x
    (hcomp (realPart x).2 (imaginaryPart x).2 rfl)
    (hcomp (imaginaryPart x).2 (realPart x).2 (add_comm _ _))

private lemma spectrum_expTestSeq_subset_Icc (x : A) (n : ℕ+) :
    spectrum ℂ (expTestSeq x n) ⊆ Complex.ofReal '' Set.Icc 0 (Real.exp (-√2)) := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  set s : A := expTestSqrt x n
  have hs_pos : s ∈ spectralPosCone A :=
    mem_spectralPosCone_posSqrt (expTestArg_mem_spectralPosCone x n)
  have hs_comm : ∀ a ∈ ({s} : Set A), ∀ b ∈ ({s} : Set A), a * b = b * a :=
    fun _ ha _ hb ↦ ha ▸ hb ▸ rfl
  let B := Subalgebra.CommBicommutant hs_comm
  let +nondep : NormedAlgebra ℚ B := RestrictScalars.normedAlgebra ℚ ℂ B
  let sB : B := ⟨s, Subalgebra.subset_bicommutant hs_comm rfl⟩
  let valHom : B →ₐ[ℂ] A :=
    { toFun := Subalgebra.CommBicommutant.val
      map_one' := rfl, map_mul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl
      commutes' _ := rfl }
  have hval_cont : Continuous valHom :=
    Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hy ↦ hy⟩
  let wB : B := NormedSpace.exp (((-(n : ℝ) : ℝ) : ℂ) • sB)
  have hwB_val : wB.val = expTestSeq x n := by
    have hexp := NormedSpace.map_exp valHom hval_cont (((-(n : ℝ) : ℝ) : ℂ) • sB)
    have hsmul : valHom (((-(n : ℝ) : ℝ) : ℂ) • sB) = -(n : ℝ) • s := by
      change (((-(n : ℝ) : ℝ) : ℂ) • s) = -(n : ℝ) • s
      rw [Complex.coe_smul, neg_smul]
    exact hexp.trans (congrArg NormedSpace.exp hsmul)
  intro z hz
  rw [← hwB_val, ← Subalgebra.CommBicommutant.spectrum_eq wB] at hz
  obtain ⟨χ, rfl⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
  have hs_mem : χ sB ∈ spectrum ℂ s := by
    change χ sB ∈ spectrum ℂ sB.val
    rw [← Subalgebra.CommBicommutant.spectrum_eq sB]
    exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨χ, rfl⟩
  obtain ⟨him, hre⟩ := hs_pos.2 _ hs_mem
  set r : ℝ := (χ sB).re
  have hχs : χ sB = (r : ℂ) := Complex.ext rfl (by simpa using him)
  have hrsq_mem : ((r ^ 2 : ℝ) : ℂ) ∈
      spectrum ℂ ((realPart x : A) ^ 2 + (imaginaryPart x : A) ^ 2 +
        (2 / (n : ℝ) ^ 2) • (1 : A)) := by
    have hsq_val : (sB * sB).val = (realPart x : A) ^ 2 + (imaginaryPart x : A) ^ 2 +
        (2 / (n : ℝ) ^ 2) • (1 : A) := posSqrt_mul_self (expTestArg_mem_spectralPosCone x n)
    rw [← hsq_val, ← Subalgebra.CommBicommutant.spectrum_eq (sB * sB)]
    exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr
      ⟨χ, by rw [map_mul, hχs, ← Complex.ofReal_mul, sq]⟩
  have hshift_mem : ((r ^ 2 - 2 / (n : ℝ) ^ 2 : ℝ) : ℂ) ∈
      spectrum ℂ ((realPart x : A) ^ 2 + (imaginaryPart x : A) ^ 2) := by
    rw [spectrum.mem_iff] at hrsq_mem ⊢
    intro hu; apply hrsq_mem
    convert hu using 1
    rw [← Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, Complex.ofReal_sub, map_sub]
    abel
  have hge0 := ((sumSq_realPart_imagPart_mem_spectralNonnegCone x).2 _ hshift_mem).2
  simp only [Complex.ofReal_re, sub_nonneg] at hge0
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hnr_ge : √2 ≤ (n : ℝ) * r := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hn_pos)).mp hge0
    have hsq_le : √2 ^ 2 ≤ ((n : ℝ) * r) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [show r ^ 2 * (n : ℝ) ^ 2 = ((n : ℝ) * r) ^ 2 by ring]
    nlinarith [Real.sqrt_nonneg 2, mul_pos hn_pos hre]
  have hχw : χ wB = (Real.exp (-((n : ℝ) * r)) : ℂ) := by
    dsimp only [wB]
    rw [show χ (NormedSpace.exp _) = Complex.exp (χ _) from by
        rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.map_exp χ (map_continuous χ) _,
      map_smul, hχs, smul_eq_mul,
      show ((-(n : ℝ) : ℝ) : ℂ) * (r : ℂ) = ((-((n : ℝ) * r) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
  rw [hχw]
  exact ⟨Real.exp (-((n : ℝ) * r)),
    ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by linarith)⟩, rfl⟩

private lemma false_of_mem_spectrum_add_of_notMem_compact {K : Set ℂ} (hK : IsCompact K)
    (hK_ne : K.Nonempty) {z₀ : ℂ} (hz₀_notMem : z₀ ∉ K) {U Y : ℕ+ → A}
    (hspec_U : ∀ n : ℕ+, spectrum ℂ (U n) ⊆ K) (hU_norm : ∀ n : ℕ+, IsNormalModRadical (U n))
    (hz₀_mem : ∀ n : ℕ+, z₀ ∈ spectrum ℂ (U n + Y n))
    (hY_tendsto : Tendsto (fun n : ℕ+ ↦ ptakRadius (Y n)) atTop (𝓝 0)) : False := by
  have hδ_pos : 0 < Metric.infDist z₀ K :=
    (hK.isClosed.notMem_iff_infDist_pos hK_ne).mp hz₀_notMem
  set δ : ℝ := Metric.infDist z₀ K
  have hbound : ∀ n : ℕ+, 1 ≤ ptakRadius (Y n) * δ⁻¹ := fun n ↦ by
    have hu_n : IsUnit (algebraMap ℂ A z₀ - U n) := by
      by_contra hnu; exact hz₀_notMem (hspec_U n (spectrum.mem_iff.mpr hnu))
    set Rn : Aˣ := hu_n.unit
    have hRn_coe : (Rn : A) = algebraMap ℂ A z₀ - U n := IsUnit.unit_spec hu_n
    have hRn_inv_norm : IsNormalModRadical ((Rn⁻¹ : Aˣ) : A) :=
      IsNormalModRadical.units_inv Rn (hRn_coe ▸ isNormalModRadical_algebraMap_sub z₀ (hU_norm n))
    have hRn_inv_ptak : ptakRadius ((Rn⁻¹ : Aˣ) : A) ≤ δ⁻¹ := by
      rw [hRn_inv_norm.ptakRadius_eq_gelfandRadius]
      refine gelfandRadius_le_of_spectrum_norm_le (inv_nonneg.mpr hδ_pos.le) (fun μ hμ ↦ ?_)
      have hμ_ne : μ ≠ 0 := by
        rintro rfl; rw [spectrum.mem_iff, map_zero, zero_sub] at hμ
        exact hμ (Rn⁻¹ : Aˣ).isUnit.neg
      have hshift_mem : z₀ - μ⁻¹ ∈ spectrum ℂ (U n) := by
        rw [spectrum.mem_iff] at hμ ⊢
        intro hunit; apply hμ
        have hid : algebraMap ℂ A (z₀ - μ⁻¹) - U n =
            μ⁻¹ • ((algebraMap ℂ A μ - ((Rn⁻¹ : Aˣ) : A)) * (Rn : A)) := by
          rw [map_sub, sub_right_comm, ← hRn_coe, Algebra.algebraMap_eq_smul_one μ⁻¹,
            Algebra.algebraMap_eq_smul_one μ, sub_mul, smul_mul_assoc, one_mul, Units.inv_mul,
            smul_sub, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
        rw [hid, Algebra.smul_def] at hunit
        exact Rn.isUnit.mul_right_iff.mp
          (((IsUnit.mk0 μ⁻¹ (inv_ne_zero hμ_ne)).map (algebraMap ℂ A)).mul_left_iff.mp hunit)
      have hdist_le : δ ≤ ‖μ‖⁻¹ := by
        simpa only [δ, Complex.dist_eq, sub_sub_cancel, norm_inv] using
          Metric.infDist_le_dist_of_mem (hspec_U n hshift_mem) (x := z₀)
      exact (le_inv_comm₀ hδ_pos (norm_pos_iff.mpr hμ_ne)).mp hdist_le
    have hone_mem : (1 : ℂ) ∈ spectrum ℂ (Y n * ((Rn⁻¹ : Aˣ) : A)) := by
      rw [spectrum.mem_iff, map_one]
      intro hunit
      have hprod_unit := hunit.mul Rn.isUnit
      rw [sub_mul, one_mul, mul_assoc, Units.inv_mul, mul_one, hRn_coe, sub_sub] at hprod_unit
      exact (spectrum.mem_iff.mp (hz₀_mem n)) hprod_unit
    calc
      1 ≤ ptakRadius (Y n * ((Rn⁻¹ : Aˣ) : A)) := by
          simpa only [norm_one] using
            IsHermitianStarAlgebra.norm_le_ptakRadius_of_mem_spectrum _ hone_mem
      _ ≤ ptakRadius (Y n) * ptakRadius ((Rn⁻¹ : Aˣ) : A) :=
          IsHermitianStarAlgebra.ptakRadius_mul_le _ _
      _ ≤ ptakRadius (Y n) * δ⁻¹ :=
          mul_le_mul_of_nonneg_left hRn_inv_ptak (ptakRadius_nonneg (Y n))
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using hY_tendsto.mul_const δ⁻¹) (.of_forall hbound)]

/-- Let `φ : A → ℂ` be a continuous spectrally multiplicative function on a unital Hermitian
Banach `⋆`-algebra `A` with `φ 1 = 1`. If `characterGenerating φ x = 0`, then `φ x = 0`. -/
theorem apply_eq_zero_of_characterGenerating_eq_zero {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) {x : A}
    (hψx : characterGenerating φ x = 0) : φ x = 0 := by
  have hbound : ∀ n : ℕ+, ‖φ x‖ ≤ Real.exp √2 * ptakRadius (x * expTestSeq x n) := fun n ↦ by
    have hmem : φ x * (Real.exp (-√2) : ℂ) ∈ spectrum ℂ (x * expTestSeq x n) := by
      rw [← apply_expTestSeq_eq hcont hφ hone hψx n]; exact hφ x (expTestSeq x n)
    have hle := IsHermitianStarAlgebra.norm_le_ptakRadius_of_mem_spectrum _ hmem
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hle
    calc
      ‖φ x‖ = Real.exp √2 * (‖φ x‖ * Real.exp (-√2)) := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp √2 * ptakRadius (x * expTestSeq x n) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (tendsto_ptakRadius_mul_expTestSeq_zero x).const_mul (Real.exp √2))
    (.of_forall hbound))

/-- Let `φ : A → ℂ` be a continuous spectrally multiplicative function on a unital Hermitian
Banach `⋆`-algebra `A` with `φ 1 = 1`. For every `α : ℂ` and every `x : A` with
`characterGenerating φ x = 0`, there exists `c ∈ Set.Icc (0 : ℝ) 1` such that
`φ (α • 1 + x) = (c : ℂ) * α`. -/
theorem exists_mem_Icc_apply_smul_one_add_eq {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (α : ℂ) {x : A}
    (hψx : characterGenerating φ x = 0) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, φ (α • (1 : A) + x) = (c : ℂ) * α := by
  by_cases hα : α = 0
  · subst hα
    exact ⟨0, ⟨le_rfl, zero_le_one⟩,
      by simpa using apply_eq_zero_of_characterGenerating_eq_zero hcont hφ hone hψx⟩
  · set cα : ℂ := φ (α • (1 : A) + x) / α
    set z₀ : ℂ := cα * (Real.exp (-√2) : ℂ)
    set K : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) (Real.exp (-√2))
    by_contra hnot
    have hz₀_notMem : z₀ ∉ K := by
      rintro ⟨r, ⟨hr0, hr1⟩, hr_eq⟩
      apply hnot
      refine ⟨r * Real.exp √2, ⟨mul_nonneg hr0 (Real.exp_pos _).le, ?_⟩, ?_⟩
      · calc
          r * Real.exp √2 ≤ Real.exp (-√2) * Real.exp √2 :=
            mul_le_mul_of_nonneg_right hr1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      · have hcα_eq : ((r * Real.exp √2 : ℝ) : ℂ) = cα := by
          rw [Complex.ofReal_mul, hr_eq]; dsimp only [z₀]
          rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            Complex.ofReal_one, mul_one]
        rw [hcα_eq, div_mul_cancel₀ _ hα]
    have hU_norm : ∀ n : ℕ+, IsNormalModRadical (expTestSeq x n) := fun n ↦ by
      have hsa : IsSelfAdjoint (-(n : ℝ) • expTestSqrt x n) := by
        dsimp only [expTestSqrt]
        rw [IsSelfAdjoint, neg_smul, ← Complex.coe_smul, star_neg, star_smul,
          (isSelfAdjoint_posSqrt _).star_eq]; simp
      exact (isSelfAdjointModRadical_exp hsa).isNormalModRadical
    have hY_tendsto : Tendsto (fun n : ℕ+ ↦ ptakRadius (α⁻¹ • (x * expTestSeq x n)))
        atTop (𝓝 0) := by
      simpa only [ptakRadius_smul, mul_zero] using
        (tendsto_ptakRadius_mul_expTestSeq_zero x).const_mul ‖α⁻¹‖
    exact false_of_mem_spectrum_add_of_notMem_compact
      (isCompact_Icc.image Complex.continuous_ofReal)
      ⟨0, 0, ⟨le_rfl, (Real.exp_pos _).le⟩, Complex.ofReal_zero⟩
      hz₀_notMem (fun n ↦ spectrum_expTestSeq_subset_Icc x n) hU_norm
      (fun n ↦ mem_spectrum_add_inv_smul_mul hφ hα (div_mul_cancel₀ _ hα).symm
        (apply_expTestSeq_eq hcont hφ hone hψx n)) hY_tendsto

/-- Let `φ : A → ℂ` be a continuous spectrally multiplicative function on a unital Hermitian
Banach `⋆`-algebra `A` with `φ 1 = 1`. If `characterGenerating φ x = 0`, then for every `α : ℂ`,
either `φ (α • 1 + x) = 0` or `φ (α • 1 + x) = α`. -/
theorem apply_smul_one_add_eq_zero_or_eq {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (α : ℂ) {x : A}
    (hψx : characterGenerating φ x = 0) :
    φ (α • (1 : A) + x) = 0 ∨ φ (α • (1 : A) + x) = α := by
  by_cases hα : α = 0
  · subst hα
    exact Or.inl (by simpa using apply_eq_zero_of_characterGenerating_eq_zero hcont hφ hone hψx)
  · obtain ⟨c, ⟨hc0, hc1⟩, hc_eq⟩ := exists_mem_Icc_apply_smul_one_add_eq hcont hφ hone α hψx
    rcases hc0.eq_or_lt with rfl | hc_pos
    · exact Or.inl (by simpa using hc_eq)
    rcases hc1.eq_or_lt with rfl | hc_lt
    · exact Or.inr (by simpa using hc_eq)
    exfalso
    have hsum_nonneg := sumSq_realPart_imagPart_mem_spectralNonnegCone x
    let T : ℕ+ → A := fun n ↦ posSqrt (add_inv_sq_mem_spectralPosCone hsum_nonneg n)
    have hT_pos : ∀ n : ℕ+, T n ∈ spectralPosCone A :=
      fun n ↦ mem_spectralPosCone_posSqrt (add_inv_sq_mem_spectralPosCone hsum_nonneg n)
    let V : ℕ+ → Aˣ := fun n ↦ (oneAddIMulUnit (hT_pos n) (n : ℝ) (Nat.cast_nonneg _))⁻¹
    let U : ℕ+ → A := fun n ↦ ((V n : Aˣ) : A)
    set w₀ : ℂ := 1 / 2 - Complex.I / 2
    set z₀ : ℂ := (c : ℂ) * w₀
    have hφV : ∀ n : ℕ+, φ (U n) = w₀ := fun n ↦ by
      set ψ := characterGeneratingAlgHom φ hcont hφ hone
      obtain ⟨hψR, hψI⟩ := characterGenerating_realPart_and_imagPart_eq_zero hcont hφ hone hψx
      have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
      have hψ_arg : ψ (((realPart x : A) ^ 2 + (imaginaryPart x : A) ^ 2) +
          (1 / (n : ℝ) ^ 2) • (1 : A)) = (((1 / (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.coe_smul, map_add, map_add, map_pow, map_pow, map_smul, map_one,
          characterGeneratingAlgHom_apply, hψR, characterGeneratingAlgHom_apply, hψI, smul_eq_mul,
          mul_one, one_div_pow]; simp
      have hψT : ψ (T n) = ((1 / (n : ℝ) : ℝ) : ℂ) :=
        algHom_apply_posSqrt_of_sq_eq ψ (add_inv_sq_mem_spectralPosCone hsum_nonneg n)
          (by positivity) hψ_arg
      have hV_mem : V n ∈ connectedComponent (1 : Aˣ) :=
        mem_identityComponent_iff.mp
          (inv_oneAddIMulUnit_mem_identityComponent (hT_pos n) (n : ℝ) (Nat.cast_nonneg _))
      rw [← characterGeneratingAlgHom_eq_of_mem_connectedComponent φ hcont hφ hone hV_mem]
      set u : Aˣ := oneAddIMulUnit (hT_pos n) (n : ℝ) (Nat.cast_nonneg _)
      have hψu : ψ (u : A) = 1 + Complex.I := by
        rw [coe_oneAddIMulUnit, map_add, map_one, map_smul, hψT, smul_eq_mul]
        push_cast; field_simp [hn_pos.ne']
      have hmul_one : (1 + Complex.I) * ψ (U n) = (1 + Complex.I) * w₀ := by
        conv_lhs => rw [← hψu, ← map_mul, show (u : A) * U n = 1 from Units.mul_inv u, map_one]
        dsimp only [w₀]; ring_nf; simp [Complex.I_sq]; ring
      exact mul_left_cancel₀ (fun h0 ↦ by have := congrArg Complex.re h0; simp at this) hmul_one
    have hTV : Tendsto (fun n : ℕ+ ↦ ptakRadius (T n * U n)) atTop (𝓝 0) :=
      tendsto_ptakRadius_posSqrt_mul_inv_one_add_I_zero hsum_nonneg
    have h2TV_tendsto :
        Tendsto (fun n : ℕ+ ↦ ptakRadius (((2 : ℝ) • T n) * U n)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ+ ↦ ptakRadius (((2 : ℝ) • T n) * U n)) =
          fun n : ℕ+ ↦ 2 * ptakRadius (T n * U n) := by
        ext n; rw [← Complex.coe_smul, smul_mul_assoc, ptakRadius_smul]; norm_num
      rw [heq]; simpa using hTV.const_mul 2
    have hcomp : ∀ {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b),
        a ^ 2 + b ^ 2 = (realPart x : A) ^ 2 + (imaginaryPart x : A) ^ 2 →
          Tendsto (fun n : ℕ+ ↦ ptakRadius (a * U n)) atTop (𝓝 0) := by
      intro a b ha hb hab
      have h2T_sa : ∀ n : ℕ+, IsSelfAdjoint ((2 : ℝ) • T n) := fun n ↦ by
        rw [two_smul]; exact (isSelfAdjoint_posSqrt _).add (isSelfAdjoint_posSqrt _)
      have hlt : ∀ n : ℕ+, spectralLt (posSqrt (sq_add_inv_sq_mem_spectralPosCone ha n) ^ 2)
          (((2 : ℝ) • T n) ^ 2) := fun n ↦ by
        rw [spectralLt_iff, sq (posSqrt _), posSqrt_mul_self]
        have hT_sq : T n * T n = a ^ 2 + b ^ 2 + (1 / (n : ℝ) ^ 2) • (1 : A) :=
          hab ▸ posSqrt_mul_self _
        have h2T_sq : ((2 : ℝ) • T n) ^ 2 =
            (4 : ℝ) • (a ^ 2 + b ^ 2 + (1 / (n : ℝ) ^ 2) • (1 : A)) := by
          rw [two_smul, sq, add_mul, mul_add, hT_sq, show (4 : ℝ) = 1 + 1 + (1 + 1) by norm_num]
          simp only [add_smul, one_smul]
        have hid : ((2 : ℝ) • T n) ^ 2 - (a ^ 2 + (1 / (n : ℝ) ^ 2) • (1 : A)) =
            (3 : ℝ) • a ^ 2 + (4 : ℝ) • b ^ 2 + (3 / (n : ℝ) ^ 2) • (1 : A) := by
          rw [h2T_sq, smul_add, smul_add, smul_smul,
            show (4 : ℝ) * (1 / (n : ℝ) ^ 2) = 3 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 by ring,
            show (4 : ℝ) • a ^ 2 = (3 : ℝ) • a ^ 2 + a ^ 2 by
              rw [show (4 : ℝ) = 3 + 1 by norm_num, add_smul, one_smul],
            add_smul]
          abel
        rw [hid]
        have hnonneg : (3 : ℝ) • a ^ 2 + (4 : ℝ) • b ^ 2 ∈ spectralNonnegCone A :=
          IsHermitianStarAlgebra.add_mem_spectralNonnegCone
            (smul_mem_spectralNonnegCone (by norm_num) (sq_mem_spectralNonnegCone ha))
            (smul_mem_spectralNonnegCone (by norm_num) (sq_mem_spectralNonnegCone hb))
        have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
        exact add_smul_one_mem_spectralPosCone hnonneg (by positivity)
      exact tendsto_ptakRadius_mul_zero_of_posSqrt_sq_add_inv_sq ha
        (tendsto_ptakRadius_mul_zero_of_sq_spectralLt
          (fun _ ↦ isSelfAdjoint_posSqrt _) h2T_sa hlt h2TV_tendsto)
    have hxU := tendsto_ptakRadius_mul_zero_of_realPart_imagPart x
      (hcomp (realPart x).2 (imaginaryPart x).2 rfl)
      (hcomp (imaginaryPart x).2 (realPart x).2 (add_comm _ _))
    have hZ_tendsto : Tendsto (fun n : ℕ+ ↦ ptakRadius (α⁻¹ • (x * U n))) atTop (𝓝 0) := by
      simpa only [ptakRadius_smul, mul_zero] using hxU.const_mul ‖α⁻¹‖
    have hz₀_notMem : z₀ ∉ Metric.sphere (1 / 2 : ℂ) (1 / 2) := by
      rw [Metric.mem_sphere, Complex.dist_eq]
      intro hdist
      have hsq_eq : ‖z₀ - (1 / 2 : ℂ)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [hdist]
      have hre_z : (z₀ - (1 / 2 : ℂ)).re = c / 2 - 1 / 2 := by simp [z₀, w₀]; ring
      have him_z : (z₀ - (1 / 2 : ℂ)).im = -c / 2 := by simp [z₀, w₀]; ring
      rw [Complex.sq_norm, Complex.normSq_apply, hre_z, him_z] at hsq_eq
      nlinarith
    have hU_norm : ∀ n : ℕ+, IsNormalModRadical (U n) := fun n ↦ by
      have : IsStarNormal (U n) :=
        isStarNormal_inv_oneAddIMulUnit (hT_pos n) (n : ℝ) (Nat.cast_nonneg _)
      exact IsStarNormal.isNormalModRadical (U n)
    exact false_of_mem_spectrum_add_of_notMem_compact
      (isCompact_sphere (1 / 2 : ℂ) (1 / 2))
      ⟨1, by rw [Metric.mem_sphere, Complex.dist_eq]; norm_num⟩ hz₀_notMem
      (fun n ↦ spectrum_inv_oneAddIMulUnit_subset_sphere (hT_pos n) (n : ℝ) (Nat.cast_nonneg _))
      hU_norm (fun n ↦ mem_spectrum_add_inv_smul_mul hφ hα hc_eq (hφV n)) hZ_tendsto

end HermitianTheory

end Papers.arxiv_2509_03663
