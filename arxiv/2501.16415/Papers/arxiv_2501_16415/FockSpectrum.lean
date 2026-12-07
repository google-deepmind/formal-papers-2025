module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Tang, Pradip Kattel, J. H. Pixley,
   Natan Andrei, "Two Channel Kondo behavior in the quantum XX chain with a boundary defect",
   arXiv:2501.16415 (v2), https://arxiv.org/abs/2501.16415v2, DOI:
   https://doi.org/10.1103/t78z-pyfr. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2501_16415.SingleParticleSpectrum

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Many-Body Fock-Space Diagonalization, Supercritical Modes, and Ground-State Energy

Formalizes the boundary bound mode ($J^2 > 2 + 2 / N$, including `two_lt_two_mul_cosh` and
`abs_two_mul_cos_lt_two_mul_cosh`), Eq. (5) quantization for supercritical ($J^2 > 2 + 2 / N$)
and critical ($J = \sqrt{2}$) scattering modes, the complete $2^{N+1}$-state Fock-space
diagonalization (Eq. (6)) of `spinHamiltonian N J`, and lowest-eigenvalue optimality of
`discreteGroundStateEnergy` (`arXiv:2501.16415v2`).

All definitions and theorems use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_16415

open QuantumInformation
open scoped InnerProductSpace Matrix

noncomputable section

private lemma fin_ite_eq {n : ℕ} (k : ℕ) (f : ℕ → ℝ) (hf : n ≤ k → f k = 0) :
    (∑ j : Fin n, if (j : ℕ) = k then f j else 0) = f k := by
  by_cases hk : k < n
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun _ _ hj ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (Fin.ext h) hj) (by simp)]; simp
  · rw [hf (by omega)]; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
private lemma sq_gt_two {N : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJ : 2 + 2 / (N : ℝ) < J ^ 2) : 2 < J ^ 2 :=
  by linarith [div_pos (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
lemma symm_negPow {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (k : ℕ)
    {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) : (((-1 : ℂ) ^ k) • A).IsSymmetric := fun ψ φ ↦ by
  rw [show ((-1 : ℂ) ^ k) = ((((-1 : ℝ) ^ k : ℝ) : ℂ)) by push_cast; rfl]
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hA ψ φ]
private lemma ac_smul_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {c₁ c₂ : ℂ} {A B : V →ₗ[ℂ] V}
    (h : anticommutatorOp A B = 0) : anticommutatorOp (c₁ • A) (c₂ • B) = 0 := by
  rw [anticommutatorOp_smul_left, anticommutatorOp_smul_right, h, smul_zero, smul_zero]
private lemma ac_sum_left {ι V : Type*} [AddCommGroup V] [Module ℂ V] (s : Finset ι)
    (f : ι → (V →ₗ[ℂ] V)) (B : V →ₗ[ℂ] V) :
    anticommutatorOp (∑ i ∈ s, f i) B = ∑ i ∈ s, anticommutatorOp (f i) B := by
  ext v; simp [anticommutatorOp_apply, Finset.sum_apply, map_sum, Finset.sum_add_distrib]
private lemma ac_sum_right {ι V : Type*} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] V)
    (s : Finset ι) (f : ι → (V →ₗ[ℂ] V)) :
    anticommutatorOp A (∑ i ∈ s, f i) = ∑ i ∈ s, anticommutatorOp A (f i) :=
  (anticommutatorOp_comm _ _).trans <|
    (ac_sum_left s f A).trans (Finset.sum_congr rfl fun _ _ ↦ anticommutatorOp_comm _ _)
lemma sum_succ_Icc {M : ℕ} (f : ℕ → ℝ) :
    (∑ j : Fin M, f (j.1 + 1)) = ∑ j ∈ Finset.Icc 1 M, f j :=
  Finset.sum_bij (fun j _ ↦ j.1 + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun m hm ↦ let h := Finset.mem_Icc.mp hm
      ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by simp [Nat.sub_add_cancel h.1]⟩) fun _ _ ↦ rfl
lemma sum_split_add {V : Type*} [AddCommMonoid V] {a b n : ℕ} (hab : a + b = n) (f : Fin n → V) :
    (∑ i : Fin n, f i) =
      (∑ j : Fin a, f ⟨j.1, by omega⟩) + (∑ k : Fin b, f ⟨a + k.1, by omega⟩) := by
  subst hab; exact Fin.sum_univ_add f
lemma sum_split_last {M : ℕ} (hM : 1 ≤ M) (f : Fin M → ℝ) : (∑ j : Fin M, f j) =
    (∑ j : Fin (M - 1), f ⟨j.1, by omega⟩) + f ⟨M - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0); exact Fin.sum_univ_castSucc f
private lemma sum_even_odd {V : Type*} [AddCommMonoid V] {n : ℕ} (F : Fin n → V) :
    (∑ r : Fin n, F r) = (∑ a : Fin ((n + 1) / 2), F ⟨2 * a.1, by have := a.isLt; omega⟩) +
      (∑ b : Fin (n / 2), F ⟨2 * b.1 + 1, by have := b.isLt; omega⟩) := by
  let e : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n :=
    ⟨fun | .inl a => ⟨2 * a.1, by have := a.isLt; omega⟩
         | .inr b => ⟨2 * b.1 + 1, by have := b.isLt; omega⟩,
     fun r => if h : r.1 % 2 = 0 then .inl ⟨r.1 / 2, by have := r.isLt; omega⟩
       else .inr ⟨r.1 / 2, by have := r.isLt; omega⟩,
     fun | .inl _ => by simp | .inr _ => by simp [Fin.ext_iff]; omega,
     fun r => by
       rcases Nat.mod_two_eq_zero_or_one r.1 with h | h <;> simp [h, Fin.ext_iff] <;> omega⟩
  rw [← Fintype.sum_equiv e (fun x ↦ F (e x)) F fun _ ↦ rfl, Fintype.sum_sum_type]; rfl
lemma cos_inj {m : ℕ} {f : ℕ → ℝ} (hf : ∀ j < m, f (j + 1) ∈ Set.Ioo 0 (Real.pi / 2))
    (hf_mono : ∀ j₁ j₂, j₁ < j₂ → j₂ < m → f (j₁ + 1) < f (j₂ + 1)) :
    Function.Injective (fun k : Fin m ↦ 2 * Real.cos (f (k.1 + 1))) := fun a b h ↦ by
  have heq := Real.strictAntiOn_cos.injOn
    ⟨(hf a.1 a.isLt).1.le, (hf a.1 a.isLt).2.le.trans (by linarith [Real.pi_pos])⟩
    ⟨(hf b.1 b.isLt).1.le, (hf b.1 b.isLt).2.le.trans (by linarith [Real.pi_pos])⟩ (by linarith)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  exacts [absurd heq (hf_mono a.1 b.1 hlt b.isLt).ne, rfl,
    absurd heq.symm (hf_mono b.1 a.1 hgt a.isLt).ne]

/-! ### 1. Bound-Mode Properties, Dominance, and Decay Constant -/

/-- Non-vanishing of the bound-mode eigenvector `boundModeVec N J t` for $N \ge 1$ and $t > 0$. -/
theorem boundModeVec_ne_zero {N : ℕ} (hN : 1 ≤ N) (J : ℝ) {t : ℝ} (ht : 0 < t) :
    boundModeVec N J t ≠ 0 := fun hzero ↦ by
  have h1 := congr_fun hzero ⟨1, by omega⟩
  simp only [boundModeVec_apply, one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Pi.zero_apply] at h1
  linarith [Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hN : (0 : ℝ) < N) ht)]
/-- Energy gap above the scattering band: $2 < 2 \cosh t$ for $t > 0$. -/
theorem two_lt_two_mul_cosh {t : ℝ} (ht : 0 < t) : 2 < 2 * Real.cosh t := by
  linarith [Real.one_lt_cosh.mpr ht.ne']
/-- Dominance of the bound-mode energy over every band mode: $|2 \cos k| < 2 \cosh t$. -/
theorem abs_two_mul_cos_lt_two_mul_cosh {t : ℝ} (ht : 0 < t) (k : ℝ) :
    |2 * Real.cos k| < 2 * Real.cosh t := by
  rw [abs_mul, abs_of_pos (by norm_num)]; linarith [Real.abs_cos_le_one k, two_lt_two_mul_cosh ht]
/-- Spin-Hamiltonian commutator eigenoperator identity for the boundary bound mode
($4 \cosh t$). -/
theorem commutatorOp_spinHamiltonian_boundMode {N : ℕ} (hN : 1 ≤ N) {J t : ℝ} (hJ : J ≠ 0)
    (ht : Real.sinh (((N + 2 : ℕ) : ℝ) * t) + (1 - J ^ 2) * Real.sinh ((N : ℝ) * t) = 0) :
    commutatorOp (spinHamiltonian N J)
      (majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 * (boundModeVec N J t r : ℂ))) =
      (-(4 * Real.cosh t : ℂ)) • majoranaCombo chain2Majorana
        (fun r ↦ (-Complex.I) ^ r.1 * (boundModeVec N J t r : ℂ)) := by
  rw [commutatorOp_spinHamiltonian_majoranaCombo_chain2 N J
    (boundaryDefectMatrix_mulVec_boundMode hN hJ ht)]; congr 1; push_cast; ring
/-- Unique positive spatial decay rate $t_N > 0$ for $J^2 > 2 + 2 / N$ (and $0$ otherwise). -/
def boundModeDecay (J : ℝ) (N : ℕ) : ℝ :=
  if h : 1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2 then
    Classical.choose (exists_unique_boundMode_of_gt_threshold h.1 h.2) else 0
/-- Definitional expansion of `boundModeDecay`. -/
lemma boundModeDecay_def (J : ℝ) (N : ℕ) :
    boundModeDecay J N = if h : 1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2 then
      Classical.choose (exists_unique_boundMode_of_gt_threshold h.1 h.2) else 0 := by rfl
/-- Positivity and hyperbolic quantization equation for `boundModeDecay J N`. -/
theorem boundModeDecay_spec {N : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJ : 2 + 2 / (N : ℝ) < J ^ 2) :
    0 < boundModeDecay J N ∧ Real.sinh (((N + 2 : ℕ) : ℝ) * boundModeDecay J N) +
        (1 - J ^ 2) * Real.sinh ((N : ℝ) * boundModeDecay J N) = 0 := by
  rw [boundModeDecay_def]; split_ifs with h
  exacts [(Classical.choose_spec (exists_unique_boundMode_of_gt_threshold h.1 h.2)).1,
    absurd ⟨hN, hJ⟩ h]
/-- Positivity of `boundModeDecay J N` when $J^2 > 2 + 2 / N$. -/
lemma boundModeDecay_pos {N : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJ : 2 + 2 / (N : ℝ) < J ^ 2) :
    0 < boundModeDecay J N := (boundModeDecay_spec hN hJ).1
private lemma eventually_boundModeDecay_spec {J : ℝ} (hJ : Real.sqrt 2 < J) :
    ∀ᶠ N in Filter.atTop, 0 < boundModeDecay J N ∧ Real.sinh (((N + 2 : ℕ) : ℝ) *
        boundModeDecay J N) + (1 - J ^ 2) * Real.sinh ((N : ℝ) * boundModeDecay J N) = 0 := by
  have hJ2 : 2 < J ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg 2]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (J ^ 2 - 2))
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN ↦ boundModeDecay_spec (by omega) ?_⟩
  have h1 : 2 < (N : ℝ) * (J ^ 2 - 2) :=
    (div_lt_iff₀ (by linarith)).mp (hN₀.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN)))
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]; linarith
/-- Thermodynamic limit $t_N \to \frac{1}{2} \ln(J^2 - 1)$ for $J > \sqrt{2}$. -/
theorem tendsto_boundModeDecay {J : ℝ} (hJ : Real.sqrt 2 < J) :
    Filter.Tendsto (boundModeDecay J) Filter.atTop (nhds ((1 / 2) * Real.log (J ^ 2 - 1))) :=
  (boundMode_asymptotics hJ (eventually_boundModeDecay_spec hJ)).1
/-- Thermodynamic limit $2 \cosh t_N \to J^2 / \sqrt{J^2 - 1}$ for $J > \sqrt{2}$. -/
theorem tendsto_two_mul_cosh_boundModeDecay {J : ℝ} (hJ : Real.sqrt 2 < J) :
    Filter.Tendsto (fun N ↦ 2 * Real.cosh (boundModeDecay J N)) Filter.atTop
      (nhds (J ^ 2 / Real.sqrt (J ^ 2 - 1))) := (boundMode_asymptotics hJ
    (eventually_boundModeDecay_spec hJ)).2

/-! ### 2. Quantization Eq. (5), Supercritical Scattering Modes, and Critical Modes -/

/-- Non-vanishing of $1 + (1 - J^2) e^{2ik}$ on $k \in (0, \pi / 2)$. -/
lemma phaseShift_quantization_den_ne_zero (J : ℝ) {k : ℝ} (hk0 : 0 < k) (hkpi : k < Real.pi / 2) :
    1 + (1 - (J : ℂ) ^ 2) * Complex.exp (2 * Complex.I * k) ≠ 0 := by
  intro h; have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith : 2 * k < Real.pi)
  rw [show (2 : ℂ) * Complex.I * (k : ℂ) = ((2 * k : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  have him := congr_arg Complex.im h; have hre := congr_arg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.mul_re, Complex.zero_im, Complex.zero_re, mul_zero,
    zero_mul, mul_one, add_zero, zero_add, sub_zero] at him hre
  rw [(mul_eq_zero.mp him).resolve_right hsin.ne', zero_mul] at hre; linarith
/-- Any root $k \in (0, \pi / 2)$ of $(N + 1)k + \delta_J(k) = \pi j$ solves Eq. (5) and makes
$2 \cos k\, I_{N+1} - B_{N+1}(J)$ singular. -/
theorem det_sub_boundaryDefectMatrix_eq_zero_of_quantized {N : ℕ} (hN : 1 ≤ N) (J : ℝ) {k : ℝ}
    (hk0 : 0 < k) (hkpi : k < Real.pi / 2) {j : ℕ}
    (heq : ((N : ℝ) + 1) * k + phaseShift J k = Real.pi * (j : ℝ)) :
    Complex.exp (-2 * Complex.I * k * (N + 1)) =
        boundaryScatteringAmp J (Complex.exp (Complex.I * k)) ∧
      ((2 * (Real.cos k : ℂ)) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
        (boundaryDefectMatrix (N + 1) J).map Complex.ofReal).det = 0 ∧
      ((2 * Real.cos k) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) -
        boundaryDefectMatrix (N + 1) J).det = 0 := by
  have hkpi' : k < Real.pi := hkpi.trans (by linarith [Real.pi_pos])
  have hden := phaseShift_quantization_den_ne_zero J hk0 hkpi
  have hamp : Complex.exp (-2 * Complex.I * k * (N + 1)) =
      boundaryScatteringAmp J (Complex.exp (Complex.I * k)) := by
    rw [← exp_two_mul_I_mul_phaseShift J hk0 hkpi' hden, eq_comm, Complex.exp_eq_exp_iff_exists_int]
    have h : (((N : ℝ) + 1) * k + phaseShift J k : ℂ) = (Real.pi * (j : ℝ) : ℂ) := by
      exact_mod_cast heq
    exact ⟨j, by push_cast at h ⊢; linear_combination 2 * Complex.I * h⟩
  have hdetC := (quantization_condition_exp_iff hN J
    (Real.sin_pos_of_pos_of_lt_pi hk0 hkpi').ne' hden).mpr hamp
  have hmap : ((algebraMap ℝ ℂ).mapMatrix ((2 * Real.cos k) •
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - boundaryDefectMatrix (N + 1) J)).det = 0 := by
    convert hdetC using 2; ext a b; by_cases h : a = b <;> simp [h]
  rw [← RingHom.map_det] at hmap
  exact ⟨hamp, hdetC, Complex.ofReal_eq_zero.mp (by simpa [Complex.coe_algebraMap] using hmap)⟩
/-- Every Kondo-regime quantized momentum `quantizedMomentum J N j` solves Eq. (5) directly. -/
theorem quantizedMomentum_solves_quantization_condition {J : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) {N j : ℕ} (hN : 1 ≤ N) (hj1 : 1 ≤ j) (hjN : 2 * j ≤ N + 1) :
    Complex.exp (-2 * Complex.I * quantizedMomentum J N j * (N + 1)) =
        boundaryScatteringAmp J (Complex.exp (Complex.I * quantizedMomentum J N j)) ∧
      ((2 * Real.cos (quantizedMomentum J N j)) •
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - boundaryDefectMatrix (N + 1) J).det = 0 := by
  obtain ⟨hk, heq⟩ := quantizedMomentum_spec hJ0 hJ2 hj1 hjN
  have h := det_sub_boundaryDefectMatrix_eq_zero_of_quantized hN J hk.1 hk.2 heq; exact ⟨h.1, h.2.2⟩
private lemma boundaryDefectMatrix_mulVec_sin_of_bc {N : ℕ} (hN : 1 ≤ N) {J k : ℝ} (hJ : J ≠ 0)
    (hbc : Real.sin (((N + 2 : ℕ) : ℝ) * k) + (1 - J ^ 2) * Real.sin ((N : ℝ) * k) = 0) :
    boundaryDefectMatrix (N + 1) J *ᵥ coupledModeVec N J k =
      (2 * Real.cos k) • coupledModeVec N J k := by
  let w (r : ℕ) : ℝ := Real.sin ((r : ℝ) * k)
  have hw (r : ℕ) (hr : 1 ≤ r) : w (r + 1) + w (r - 1) = 2 * Real.cos k * w r := by
    dsimp [w]; rw [Nat.cast_add, Nat.cast_sub hr]; push_cast
    simp only [add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]; ring
  ext i; rw [show coupledModeVec N J k = fun j : Fin (N + 1) ↦ if (j : ℕ) = 0 then
    w (N + 1) / J else w (N + 1 - j) by ext j; simp [coupledModeVec_apply, w]]
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hi0 : (i : ℕ) = 0
  · rw [Finset.sum_eq_single ⟨1, by omega⟩ (fun j _ hj ↦ by
        have : (j : ℕ) ≠ 1 := fun h ↦ hj (Fin.ext h)
        rw [boundaryDefectMatrix_apply]; split_ifs <;> first | rw [zero_mul] | omega) (by simp)]
    have h1 := hw (N + 1) (by omega)
    simp only [boundaryDefectMatrix_apply, hi0, one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      true_and, true_or] at h1 ⊢
    rw [mul_div_assoc', eq_div_iff hJ]; dsimp only [w] at h1; linear_combination h1 - hbc
  · have hiN : (i : ℕ) ≤ N := by have := i.isLt; omega
    simp_rw [show ∀ j : Fin (N + 1), boundaryDefectMatrix (N + 1) J i j * (if (j : ℕ) = 0 then
        w (N + 1) / J else w (N + 1 - j)) = (if (j : ℕ) = (i : ℕ) - 1 then w (N + 1 - j) else 0) +
        (if (j : ℕ) = (i : ℕ) + 1 then w (N + 1 - j) else 0) from fun j ↦ by
      rw [boundaryDefectMatrix_apply]; split_ifs <;> first | (exfalso; omega) |
        (rw [show N + 1 - (j : ℕ) = N + 1 by omega]; field_simp [hJ]; ring) | ring]
    rw [Finset.sum_add_distrib, fin_ite_eq ((i : ℕ) - 1) (fun r ↦ w (N + 1 - r)) (by omega),
      fin_ite_eq ((i : ℕ) + 1) (fun r ↦ w (N + 1 - r))
        (fun _ ↦ by simp [w, show N + 1 - ((i : ℕ) + 1) = 0 by omega])]
    simpa [hi0, show N + 1 - ((i : ℕ) - 1) = (N + 1 - i) + 1 by omega,
      show N + 1 - ((i : ℕ) + 1) = (N + 1 - i) - 1 by omega] using hw (N + 1 - i) (by omega)
/-- General eigenvector theorem: for $J \ne 0$, $N \ge 1$, and $k \in (0, \pi / 2)$ solving
$(N + 1) k + \delta_J(k) = \pi j$, `coupledModeVec N J k` is a $2 \cos k$-eigenvector of
$B_{N+1}(J)$. -/
theorem boundaryDefectMatrix_mulVec_of_quantized {N : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJ0 : J ≠ 0)
    {k : ℝ} (hk0 : 0 < k) (_ : k < Real.pi / 2) {j : ℕ}
    (heq : ((N : ℝ) + 1) * k + phaseShift J k = Real.pi * (j : ℝ)) :
    boundaryDefectMatrix (N + 1) J *ᵥ coupledModeVec N J k =
      (2 * Real.cos k) • coupledModeVec N J k := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hk0 (by linarith [Real.pi_pos])
  let u : ℝ := ((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k)
  have hsq : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrel_ps : (2 - J ^ 2) * Real.sin (phaseShift J k) * Real.cos k =
      J ^ 2 * Real.cos (phaseShift J k) * Real.sin k := by
    by_cases hlt2 : J ^ 2 < 2
    · rw [show phaseShift J k = Real.pi / 2 - Real.arctan u by
          simp only [phaseShift_def, hJ0, hlt2, ↓reduceIte, u, hk0.ne'],
        Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.cos_arctan, Real.sin_arctan]
      dsimp only [u]; field_simp [hJ0, hsin.ne', hsq.ne']
    · by_cases hgt2 : 2 < J ^ 2
      · rw [show phaseShift J k = -(Real.pi / 2 + Real.arctan u) by
            simp only [phaseShift_def, hJ0, hlt2, hgt2, ↓reduceIte, u, hk0.ne']; ring]
        simp only [Real.sin_neg, Real.cos_neg, Real.sin_add, Real.cos_add, Real.sin_pi_div_two,
          Real.cos_pi_div_two, one_mul, zero_mul, add_zero, zero_sub, Real.cos_arctan,
          Real.sin_arctan]; dsimp only [u]; field_simp [hJ0, hsin.ne', hsq.ne']
      · rw [show phaseShift J k = Real.pi / 2 by
            simp only [phaseShift_def, hJ0, hlt2, hgt2, ↓reduceIte, hk0.ne'],
          le_antisymm (not_lt.mp hgt2) (not_lt.mp hlt2), Real.sin_pi_div_two, Real.cos_pi_div_two]
        ring
  have hrelN1 : -(2 - J ^ 2) * Real.sin (((N : ℝ) + 1) * k) * Real.cos k =
      J ^ 2 * Real.cos (((N : ℝ) + 1) * k) * Real.sin k := by
    rw [show ((N : ℝ) + 1) * k = (j : ℝ) * Real.pi - phaseShift J k by linarith,
      Real.sin_sub, Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    linear_combination ((-1 : ℝ) ^ j) * hrel_ps
  exact boundaryDefectMatrix_mulVec_sin_of_bc hN hJ0 (by
    rw [show ((N + 2 : ℕ) : ℝ) * k = (((N : ℝ) + 1) * k) + k by push_cast; ring,
      show (N : ℝ) * k = (((N : ℝ) + 1) * k) - k by ring, Real.sin_add, Real.sin_sub]; linarith)
/-- Lower bound $-J^2 / (J^2 - 2) \le \delta_J'(k)$ for $J^2 > 2$. -/
theorem neg_div_le_phaseShiftDeriv {J : ℝ} (hJ2 : 2 < J ^ 2) (k : ℝ) :
    -(J ^ 2 / (J ^ 2 - 2)) ≤ phaseShiftDeriv J k := by
  rw [phaseShiftDeriv_def]; have hJm2 : 0 < J ^ 2 - 2 := sub_pos.mpr hJ2
  have hden_ge : (2 - J ^ 2) ^ 2 ≤ (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 + J ^ 4 * Real.sin k ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq k, mul_le_mul_of_nonneg_right
      (by nlinarith : (2 - J ^ 2) ^ 2 ≤ J ^ 4) (sq_nonneg (Real.sin k))]
  rw [← neg_div, div_le_div_iff₀ hJm2 (lt_of_lt_of_le (sq_pos_of_ne_zero (by linarith)) hden_ge)]
  have := mul_le_mul_of_nonpos_left hden_ge (neg_nonpos.mpr (sq_nonneg J))
  linarith [show J ^ 2 * (2 - J ^ 2) * (J ^ 2 - 2) = -(J ^ 2) * (2 - J ^ 2) ^ 2 by ring]
/-- Strict monotonicity of $k \mapsto (N + 1) k + \delta_J(k)$ on $[0, \pi / 2]$ for
$J^2 > 2 + 2 / N$. -/
theorem strictMonoOn_quantization_of_gt_threshold {N : ℕ} (hN : 1 ≤ N) {J : ℝ}
    (hJ : 2 + 2 / (N : ℝ) < J ^ 2) :
    StrictMonoOn (fun k ↦ ((N : ℝ) + 1) * k + phaseShift J k) (Set.Icc 0 (Real.pi / 2)) := by
  have hJ2 := sq_gt_two hN hJ; have hJ0 : J ≠ 0 := fun h ↦ by subst h; norm_num at hJ2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    ((Continuous.continuousOn (by fun_prop)).add (continuousOn_phaseShift hJ2.ne')) fun k hk ↦ ?_
  rw [interior_Icc] at hk
  have hd : HasDerivAt (fun x ↦ ((N : ℝ) + 1) * x + phaseShift J x)
      ((N : ℝ) + 1 + phaseShiftDeriv J k) k := (((hasDerivAt_id k).const_mul ((N : ℝ) + 1)).add
    (hasDerivAt_phaseShift hJ0 hk.1 (hk.2.trans (by linarith [Real.pi_pos])))).congr_deriv (by ring)
  have hNgt := mul_lt_mul_of_pos_left hJ hNpos; rw [mul_add, mul_div_cancel₀ _ hNpos.ne'] at hNgt
  have : 0 < ((N : ℝ) + 1) - J ^ 2 / (J ^ 2 - 2) := by
    rw [sub_pos, div_lt_iff₀ (sub_pos.mpr hJ2)]; linarith
  rw [hd.deriv]; linarith [neg_div_le_phaseShiftDeriv hJ2 k]
/-- Existence and uniqueness of supercritical scattering momenta $k_{j,2} \in [0, \pi / 2]$ for
$J^2 > 2 + 2 / N$, $1 \le j$, and $2j < N$. -/
theorem exists_unique_quantized_root_supercritical {N : ℕ} (hN : 1 ≤ N) {J : ℝ}
    (hJ : 2 + 2 / (N : ℝ) < J ^ 2) {j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j < N) :
    ∃! k : ℝ, k ∈ Set.Icc 0 (Real.pi / 2) ∧
      ((N : ℝ) + 1) * k + phaseShift J k = Real.pi * (j : ℝ) := by
  have hJ2 := sq_gt_two hN hJ; have hJ0 : J ≠ 0 := fun h ↦ by subst h; norm_num at hJ2
  let f : ℝ → ℝ := fun k ↦ ((N : ℝ) + 1) * k + phaseShift J k
  have hhi : Real.pi * (j : ℝ) ≤ f (Real.pi / 2) := by
    dsimp only [f]; rw [phaseShift_pi_div_two hJ0, ite_eq_left_iff.mpr (fun h ↦ absurd hJ2 h)]
    have : (2 : ℝ) * (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
    nlinarith [Real.pi_pos]
  obtain ⟨k, hk_mem, hk_eq⟩ := intermediate_value_Icc (by positivity [Real.pi_pos])
    ((Continuous.continuousOn (by fun_prop)).add (continuousOn_phaseShift hJ2.ne'))
    ⟨by simp only [Pi.add_apply, mul_zero, phaseShift_zero, add_zero]; positivity [Real.pi_pos],
      hhi⟩
  exact ⟨k, ⟨hk_mem, hk_eq⟩, fun k' ⟨hk'_mem, hk'_eq⟩ ↦ (strictMonoOn_quantization_of_gt_threshold
    hN hJ).injOn hk'_mem hk_mem (hk'_eq.trans hk_eq.symm)⟩
/-- Supercritical scattering momentum $k_{j,2} \in (0, \pi / 2)$ for $J^2 > 2 + 2 / N$. -/
def quantizedMomentumSupercritical (J : ℝ) (N j : ℕ) : ℝ :=
  if h : 1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2 ∧ 1 ≤ j ∧ 2 * j < N then
    Classical.choose (exists_unique_quantized_root_supercritical h.1 h.2.1 h.2.2.1 h.2.2.2)
  else uncoupledMomentum N j
/-- Definitional expansion of `quantizedMomentumSupercritical`. -/
lemma quantizedMomentumSupercritical_def (J : ℝ) (N j : ℕ) :
    quantizedMomentumSupercritical J N j =
      if h : 1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2 ∧ 1 ≤ j ∧ 2 * j < N then
        Classical.choose (exists_unique_quantized_root_supercritical h.1 h.2.1 h.2.2.1 h.2.2.2)
      else uncoupledMomentum N j := by rfl
/-- Specification of `quantizedMomentumSupercritical J N j`: $k_{j,2} \in (0, \pi / 2)$ and
$(N + 1) k_{j,2} + \delta_J(k_{j,2}) = \pi j$. -/
theorem quantizedMomentumSupercritical_spec {N : ℕ} (hN : 1 ≤ N) {J : ℝ}
    (hJ : 2 + 2 / (N : ℝ) < J ^ 2) {j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j < N) :
    quantizedMomentumSupercritical J N j ∈ Set.Ioo 0 (Real.pi / 2) ∧
      ((N : ℝ) + 1) * quantizedMomentumSupercritical J N j +
        phaseShift J (quantizedMomentumSupercritical J N j) = Real.pi * (j : ℝ) := by
  rw [quantizedMomentumSupercritical_def]; split_ifs with h
  · have hs := (Classical.choose_spec
      (exists_unique_quantized_root_supercritical h.1 h.2.1 h.2.2.1 h.2.2.2)).1
    have hJ2 := sq_gt_two hN hJ; have hJ0 : J ≠ 0 := fun h ↦ by subst h; norm_num at hJ2
    refine ⟨⟨lt_of_le_of_ne hs.1.1 fun h0 ↦ ?_, lt_of_le_of_ne hs.1.2 fun hpi ↦ ?_⟩, hs.2⟩
    · have := hs.2; rw [← h0, mul_zero, phaseShift_zero, add_zero] at this
      linarith [mul_pos Real.pi_pos (Nat.cast_pos.mpr hj1 : (0 : ℝ) < j)]
    · have := hs.2
      rw [hpi, phaseShift_pi_div_two hJ0, ite_eq_left_iff.mpr (fun h ↦ absurd hJ2 h)] at this
      have : (2 : ℝ) * (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
      nlinarith [Real.pi_pos]
  · exact absurd ⟨hN, hJ, hj1, hjN⟩ h
/-- Supercritical scattering momenta solve Eq. (5) and make
$2 \cos k_{j,2}\, I_{N+1} - B_{N+1}(J)$ singular. -/
theorem quantizedMomentumSupercritical_solves_quantization_condition {N : ℕ} (hN : 1 ≤ N)
    {J : ℝ} (hJ : 2 + 2 / (N : ℝ) < J ^ 2) {j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j < N) :
    Complex.exp (-2 * Complex.I * quantizedMomentumSupercritical J N j * (N + 1)) =
        boundaryScatteringAmp J (Complex.exp (Complex.I * quantizedMomentumSupercritical J N j)) ∧
      ((2 * Real.cos (quantizedMomentumSupercritical J N j)) •
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - boundaryDefectMatrix (N + 1) J).det = 0 := by
  obtain ⟨hk, heq⟩ := quantizedMomentumSupercritical_spec hN hJ hj1 hjN
  have h := det_sub_boundaryDefectMatrix_eq_zero_of_quantized hN J hk.1 hk.2 heq; exact ⟨h.1, h.2.2⟩
/-- Strict monotonicity of `quantizedMomentumSupercritical J N` in the mode index $j$. -/
theorem quantizedMomentumSupercritical_strictMono {N : ℕ} (hN : 1 ≤ N) {J : ℝ}
    (hJ : 2 + 2 / (N : ℝ) < J ^ 2) {j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hj12 : j₁ < j₂)
    (hj2 : 2 * j₂ < N) :
    quantizedMomentumSupercritical J N j₁ < quantizedMomentumSupercritical J N j₂ := by
  obtain ⟨hk1, heq1⟩ := quantizedMomentumSupercritical_spec hN hJ hj1 (by omega)
  obtain ⟨hk2, heq2⟩ := quantizedMomentumSupercritical_spec hN hJ (by omega) hj2
  exact ((strictMonoOn_quantization_of_gt_threshold hN hJ).lt_iff_lt ⟨hk1.1.le, hk1.2.le⟩
    ⟨hk2.1.le, hk2.2.le⟩).mp (by rw [heq1, heq2]; gcongr)
/-- Interlacing bound $|k_{j,2} - k_{j,1}| \le \frac{\pi / 2}{N + 1}$ in the supercritical
regime. -/
theorem abs_quantizedMomentumSupercritical_sub_uncoupledMomentum_le {N : ℕ} (hN : 1 ≤ N)
    {J : ℝ} (hJ : 2 + 2 / (N : ℝ) < J ^ 2) {j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j < N) :
    |quantizedMomentumSupercritical J N j - uncoupledMomentum N j| ≤
      (Real.pi / 2) / ((N : ℝ) + 1) := by
  obtain ⟨hk_mem, hk_eq⟩ := quantizedMomentumSupercritical_spec hN hJ hj1 hjN
  let k := quantizedMomentumSupercritical J N j
  have hJ2 := sq_gt_two hN hJ; have hJ0 : J ≠ 0 := fun h ↦ by subst h; norm_num at hJ2
  have hsin := Real.sin_pos_of_pos_of_lt_pi hk_mem.1 (hk_mem.2.trans (by linarith [Real.pi_pos]))
  have hcos := Real.cos_pos_of_mem_Ioo ⟨lt_trans (by linarith [Real.pi_pos]) hk_mem.1, hk_mem.2⟩
  let u : ℝ := ((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k)
  have hu_neg : u < 0 := mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (sub_neg.mpr hJ2) (by linarith)) (div_pos hcos hsin)
  have hps : phaseShift J k = -Real.pi / 2 - Real.arctan u := by
    simp only [phaseShift_def, hJ0, show ¬ J ^ 2 < 2 by linarith, hJ2,
      show k ≠ 0 from hk_mem.1.ne', ↓reduceIte, u]
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [show k - uncoupledMomentum N j = -(phaseShift J k / ((N : ℝ) + 1)) by
      rw [uncoupledMomentum_def, ← hk_eq]; field_simp [hden.ne']; ring,
    abs_neg, abs_div, abs_of_pos hden,
    abs_of_neg (by rw [hps]; linarith [Real.neg_pi_div_two_lt_arctan u])]
  exact div_le_div_of_nonneg_right (by rw [hps]; linarith [Real.arctan_lt_zero.mpr hu_neg]) hden.le
/-- Eigenvector equation for supercritical scattering modes of
`boundaryDefectMatrix (N + 1) J`. -/
theorem boundaryDefectMatrix_mulVec_quantizedSupercritical {N : ℕ} (hN : 1 ≤ N) {J : ℝ}
    (hJ : 2 + 2 / (N : ℝ) < J ^ 2) {j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j < N) :
    boundaryDefectMatrix (N + 1) J *ᵥ
        coupledModeVec N J (quantizedMomentumSupercritical J N j) =
      (2 * Real.cos (quantizedMomentumSupercritical J N j)) •
        coupledModeVec N J (quantizedMomentumSupercritical J N j) := by
  obtain ⟨hk_mem, hk_eq⟩ := quantizedMomentumSupercritical_spec hN hJ hj1 hjN
  have hJ2 := sq_gt_two hN hJ
  exact boundaryDefectMatrix_mulVec_of_quantized hN (fun h ↦ by subst h; norm_num at hJ2)
    hk_mem.1 hk_mem.2 hk_eq
/-- Spin-Hamiltonian commutator eigenoperator identity for a supercritical scattering mode. -/
theorem commutatorOp_spinHamiltonian_coupledModeSupercritical {N : ℕ} (hN : 1 ≤ N) {J : ℝ}
    (hJ : 2 + 2 / (N : ℝ) < J ^ 2) {j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j < N) :
    commutatorOp (spinHamiltonian N J)
      (majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 *
        (coupledModeVec N J (quantizedMomentumSupercritical J N j) r : ℂ))) =
      (-(4 * Real.cos (quantizedMomentumSupercritical J N j) : ℂ)) •
        majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 *
          (coupledModeVec N J (quantizedMomentumSupercritical J N j) r : ℂ)) := by
  rw [commutatorOp_spinHamiltonian_majoranaCombo_chain2 N J
    (boundaryDefectMatrix_mulVec_quantizedSupercritical hN hJ hj1 hjN)]; congr 1; push_cast; ring
/-- Critical momentum $k_{j,2} = \pi (j - 1 / 2) / (N + 1)$ at $J = \sqrt{2}$. -/
def criticalMomentum (N j : ℕ) : ℝ := Real.pi * ((j : ℝ) - 1 / 2) / ((N : ℝ) + 1)
/-- Definitional expansion of `criticalMomentum`. -/
lemma criticalMomentum_def (N j : ℕ) :
    criticalMomentum N j = Real.pi * ((j : ℝ) - 1 / 2) / ((N : ℝ) + 1) := by rfl
/-- Half-band localization $0 < k_{j,2} < \pi / 2$ of `criticalMomentum N j`. -/
lemma criticalMomentum_mem_Ioo {N j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j ≤ N + 1) :
    criticalMomentum N j ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [Set.mem_Ioo, criticalMomentum_def]; have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj1
  have : (2 : ℝ) * j ≤ (N : ℝ) + 1 := by exact_mod_cast hjN
  exact ⟨div_pos (mul_pos Real.pi_pos (by linarith)) hden,
    (div_lt_div_iff₀ hden (by norm_num)).mpr (by nlinarith [Real.pi_pos])⟩
/-- Strict monotonicity of `criticalMomentum N` in $j$. -/
lemma criticalMomentum_strictMono (N : ℕ) : StrictMono (criticalMomentum N) := fun _ _ hab ↦
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (sub_lt_sub_right (Nat.cast_lt.mpr hab) _) Real.pi_pos) (by positivity)
/-- Critical-coupling eigenvector equation for `boundaryDefectMatrix (N + 1) (Real.sqrt 2)`. -/
theorem boundaryDefectMatrix_mulVec_critical {N : ℕ} (hN : 1 ≤ N) {j : ℕ} (hj1 : 1 ≤ j)
    (hjN : 2 * j ≤ N + 1) :
    boundaryDefectMatrix (N + 1) (Real.sqrt 2) *ᵥ
        coupledModeVec N (Real.sqrt 2) (criticalMomentum N j) =
      (2 * Real.cos (criticalMomentum N j)) •
        coupledModeVec N (Real.sqrt 2) (criticalMomentum N j) := by
  have hk := criticalMomentum_mem_Ioo hj1 hjN
  have hJ0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hps : phaseShift (Real.sqrt 2) (criticalMomentum N j) = Real.pi / 2 := by
    simp [phaseShift_def, hJ0, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hk.1.ne']
  exact @boundaryDefectMatrix_mulVec_of_quantized _ hN _ hJ0 _ hk.1 hk.2 j (by
    rw [hps, criticalMomentum_def]; field_simp [(by positivity : ((N : ℝ) + 1) ≠ 0)]; ring)
/-- Spin-Hamiltonian commutator eigenoperator identity at $J = \sqrt{2}$. -/
theorem commutatorOp_spinHamiltonian_coupledModeCritical {N : ℕ} (hN : 1 ≤ N) {j : ℕ}
    (hj1 : 1 ≤ j) (hjN : 2 * j ≤ N + 1) :
    commutatorOp (spinHamiltonian N (Real.sqrt 2))
      (majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 *
        (coupledModeVec N (Real.sqrt 2) (criticalMomentum N j) r : ℂ))) =
      (-(4 * Real.cos (criticalMomentum N j) : ℂ)) •
        majoranaCombo chain2Majorana (fun r ↦ (-Complex.I) ^ r.1 *
          (coupledModeVec N (Real.sqrt 2) (criticalMomentum N j) r : ℂ)) := by
  rw [commutatorOp_spinHamiltonian_majoranaCombo_chain2 N (Real.sqrt 2)
    (boundaryDefectMatrix_mulVec_critical hN hj1 hjN)]; congr 1; push_cast; ring
/-- Exact critical momentum shift $|k_{j,2} - k_{j,1}| = \frac{\pi / 2}{N + 1}$. -/
theorem abs_criticalMomentum_sub_uncoupledMomentum_eq (N j : ℕ) :
    |criticalMomentum N j - uncoupledMomentum N j| = (Real.pi / 2) / ((N : ℝ) + 1) := by
  rw [criticalMomentum_def, uncoupledMomentum_def,
    show Real.pi * ((j : ℝ) - 1 / 2) / ((N : ℝ) + 1) - Real.pi * (j : ℝ) / ((N : ℝ) + 1) =
      -((Real.pi / 2) / ((N : ℝ) + 1)) by ring,
    abs_neg, abs_of_pos (div_pos (by positivity [Real.pi_pos]) (by positivity))]

/-! ### 3. Abstract Dirac Fermions, Vacuum Construction, and Fock-Space Diagonalization -/

/-- Canonical Dirac annihilation operator $c_\mu = \frac{1}{2}(E_\mu - i O_\mu)$. -/
def diracAnnihilate {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (E O : Fin m → (V →ₗ[ℂ] V)) (μ : Fin m) : V →ₗ[ℂ] V := (1 / 2 : ℂ) • (E μ - Complex.I • O μ)
/-- Definitional expansion of `diracAnnihilate`. -/
lemma diracAnnihilate_def {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (E O : Fin m → (V →ₗ[ℂ] V)) (μ : Fin m) :
    diracAnnihilate E O μ = (1 / 2 : ℂ) • (E μ - Complex.I • O μ) := by rfl
/-- Canonical Dirac creation operator $c_\mu^\dagger = \frac{1}{2}(E_\mu + i O_\mu)$. -/
def diracCreate {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (E O : Fin m → (V →ₗ[ℂ] V)) (μ : Fin m) : V →ₗ[ℂ] V := (1 / 2 : ℂ) • (E μ + Complex.I • O μ)
/-- Definitional expansion of `diracCreate`. -/
lemma diracCreate_def {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (E O : Fin m → (V →ₗ[ℂ] V)) (μ : Fin m) :
    diracCreate E O μ = (1 / 2 : ℂ) • (E μ + Complex.I • O μ) := by rfl
section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {m : ℕ}
private lemma ac_dirac_param {E O : Fin m → (V →ₗ[ℂ] V)}
    (hEE : ∀ μ ν, anticommutatorOp (E μ) (E ν) = if μ = ν then (2 : ℂ) • LinearMap.id else 0)
    (hOO : ∀ μ ν, anticommutatorOp (O μ) (O ν) = if μ = ν then (2 : ℂ) • LinearMap.id else 0)
    (hEO : ∀ μ ν, anticommutatorOp (E μ) (O ν) = 0) (s₁ s₂ : ℂ) (μ ν : Fin m) :
    anticommutatorOp ((1 / 2 : ℂ) • (E μ + (s₁ * Complex.I) • O μ))
        ((1 / 2 : ℂ) • (E ν + (s₂ * Complex.I) • O ν)) =
      if μ = ν then ((1 - s₁ * s₂) / 2 : ℂ) • LinearMap.id else 0 := by
  simp only [anticommutatorOp_smul_left, anticommutatorOp_smul_right, anticommutatorOp_add_left,
    anticommutatorOp_add_right, hEE μ ν, hOO μ ν, hEO μ ν, anticommutatorOp_comm (O μ) (E ν),
    hEO ν μ]
  split_ifs <;> ext v <;> simp [smul_smul, ← add_smul]; congr 1; ring_nf; rw [Complex.I_sq]; ring
private lemma diracCreate_comp_diracAnnihilate_eq {E O : Fin m → (V →ₗ[ℂ] V)}
    (hEE : ∀ μ ν, anticommutatorOp (E μ) (E ν) = if μ = ν then (2 : ℂ) • LinearMap.id else 0)
    (hOO : ∀ μ ν, anticommutatorOp (O μ) (O ν) = if μ = ν then (2 : ℂ) • LinearMap.id else 0)
    (hEO : ∀ μ ν, anticommutatorOp (E μ) (O ν) = 0) (μ : Fin m) :
    diracCreate E O μ ∘ₗ diracAnnihilate E O μ =
      (1 / 2 : ℂ) • LinearMap.id - (Complex.I / 2 : ℂ) • (E μ ∘ₗ O μ) := by
  have hsq {A : V →ₗ[ℂ] V} (hA : anticommutatorOp A A = (2 : ℂ) • LinearMap.id) (v : V) :
      A (A v) = v := by
    rw [anticommutatorOp_self, two_smul, ← two_smul ℂ] at hA
    simpa [smul_smul] using congrArg ((1 / 2 : ℂ) • ·) (LinearMap.congr_fun hA v)
  have hOE' : O μ ∘ₗ E μ = -(E μ ∘ₗ O μ) := eq_neg_of_add_eq_zero_left
    (by rw [← anticommutatorOp_def, anticommutatorOp_comm]; exact hEO μ μ)
  have hOE (v : V) : O μ (E μ v) = -(E μ (O μ v)) := LinearMap.congr_fun hOE' v
  ext v; simp only [diracCreate_def, diracAnnihilate_def, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
    map_sub, hsq (by simpa using hEE μ μ), hsq (by simpa using hOO μ μ), hOE,
    smul_add, smul_sub, smul_neg, smul_smul]
  calc _ = (1 / 4 - 1 / 4 * Complex.I ^ 2 : ℂ) • v - (Complex.I / 2 : ℂ) • E μ (O μ v) := by module
    _ = _ := by congr 2; rw [Complex.I_sq]; norm_num
private lemma exists_fock_vacuum (c : Fin m → (V →ₗ[ℂ] V))
    (hc : ∀ μ ν, anticommutatorOp (c μ) (c ν) = 0) (ψ₀ : V) (hψ₀ : ‖ψ₀‖ = 1) :
    ∃ ω : V, ‖ω‖ = 1 ∧ ∀ μ : Fin m, c μ ω = 0 := by
  suffices h : ∀ k ≤ m, ∃ ω : V, ‖ω‖ = 1 ∧ ∀ μ : Fin m, μ.1 < k → c μ ω = 0 from
    let ⟨ω, h1, h2⟩ := h m le_rfl; ⟨ω, h1, fun μ ↦ h2 μ μ.isLt⟩
  intro k; induction k with
  | zero => exact fun _ ↦ ⟨ψ₀, hψ₀, fun _ hμ ↦ absurd hμ (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk; obtain ⟨ω, hω, hωa⟩ := ih (Nat.le_of_succ_le hk); let μ₀ : Fin m := ⟨k, hk⟩
    by_cases h0 : c μ₀ ω = 0
    · exact ⟨ω, hω, fun ν hν ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hν)).elim
        (hωa ν) fun h ↦ by rw [show ν = μ₀ from Fin.ext h, h0]⟩
    · refine ⟨(‖c μ₀ ω‖⁻¹ : ℂ) • c μ₀ ω, by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)], fun ν hν ↦ ?_⟩
      rw [map_smul]; suffices c ν (c μ₀ ω) = 0 by rw [this, smul_zero]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hν) with h | h
      · have ha := LinearMap.congr_fun (hc ν μ₀) ω
        simpa [anticommutatorOp_apply, hωa ν h] using ha
      · have ha := LinearMap.congr_fun (hc μ₀ μ₀) ω
        simp only [anticommutatorOp_self, LinearMap.zero_apply] at ha
        rw [two_smul, ← two_smul ℂ] at ha; rw [show ν = μ₀ from Fin.ext h]
        exact (smul_eq_zero.mp ha).resolve_left (by norm_num)
private def fockPrefix (cDag : Fin m → (V →ₗ[ℂ] V)) (ω : V) (n : Fin m → Bool) : ℕ → V
  | 0 => ω
  | k + 1 => if hk : k < m then if n ⟨k, hk⟩ then
      cDag ⟨k, hk⟩ (fockPrefix cDag ω n k) else fockPrefix cDag ω n k else fockPrefix cDag ω n k
private lemma fockPrefix_annihilate_ge {c cDag : Fin m → (V →ₗ[ℂ] V)}
    (hccDag : ∀ μ ν, anticommutatorOp (cDag μ) (c ν) = if μ = ν then LinearMap.id else 0)
    {ω : V} (hω : ∀ μ, c μ ω = 0) (n : Fin m → Bool) :
    ∀ k ≤ m, ∀ μ : Fin m, k ≤ μ.1 → c μ (fockPrefix cDag ω n k) = 0 := by
  intro k; induction k with
  | zero => exact fun _ μ _ ↦ hω μ
  | succ k ih =>
    intro hk μ hμ; simp only [fockPrefix, Nat.lt_of_succ_le hk, ↓reduceDIte]
    split_ifs with hn
    · have hne : (⟨k, hk⟩ : Fin m) ≠ μ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have ha := LinearMap.congr_fun (hccDag ⟨k, hk⟩ μ) (fockPrefix cDag ω n k)
      simp only [anticommutatorOp_apply, hne, ↓reduceIte, LinearMap.zero_apply,
        ih (Nat.le_of_succ_le hk) μ (by omega), map_zero, zero_add] at ha
      exact ha
    · exact ih (Nat.le_of_succ_le hk) μ (by omega)
private lemma fockPrefix_inner {c cDag : Fin m → (V →ₗ[ℂ] V)}
    (hadj : ∀ μ x y, ⟪c μ x, y⟫_ℂ = ⟪x, cDag μ y⟫_ℂ)
    (hccDag : ∀ μ ν, anticommutatorOp (cDag μ) (c ν) = if μ = ν then LinearMap.id else 0)
    {ω : V} (hωn : ‖ω‖ = 1) (hωa : ∀ μ, c μ ω = 0) (n₁ n₂ : Fin m → Bool) :
    ∀ k ≤ m, ⟪fockPrefix cDag ω n₁ k, fockPrefix cDag ω n₂ k⟫_ℂ =
        if ∀ i : Fin m, i.1 < k → n₁ i = n₂ i then 1 else 0 := by
  intro k; induction k with
  | zero => exact fun _ ↦ by simp [fockPrefix, inner_self_eq_norm_sq_to_K, hωn]
  | succ k ih =>
    intro hk; have hp := ih (Nat.le_of_succ_le hk); let μ : Fin m := ⟨k, hk⟩
    have ha1 := fockPrefix_annihilate_ge hccDag hωa n₁ k (Nat.le_of_succ_le hk) μ le_rfl
    have ha2 := fockPrefix_annihilate_ge hccDag hωa n₂ k (Nat.le_of_succ_le hk) μ le_rfl
    have hc1 : c μ (cDag μ (fockPrefix cDag ω n₁ k)) = fockPrefix cDag ω n₁ k := by
      simpa [ha1] using LinearMap.congr_fun (hccDag μ μ) (fockPrefix cDag ω n₁ k)
    have hcond : (∀ i : Fin m, i.1 < k + 1 → n₁ i = n₂ i) ↔
        ((∀ i : Fin m, i.1 < k → n₁ i = n₂ i) ∧ n₁ μ = n₂ μ) :=
      ⟨fun H ↦ ⟨fun i hi ↦ H i (by omega), H μ (Nat.lt_succ_self k)⟩, fun H i hi ↦
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (H.1 i) fun h ↦ by
          rw [show i = μ from Fin.ext h]; exact H.2⟩
    simp only [fockPrefix, Nat.lt_of_succ_le hk, ↓reduceDIte]
    cases hb1 : n₁ μ <;> cases hb2 : n₂ μ <;> simp only [Bool.false_eq_true, ↓reduceIte, hcond,
      hb1, hb2, and_true, and_false, Bool.true_eq_false]
    exacts [hp, by rw [← hadj μ, ha1, inner_zero_left],
      by rw [← inner_conj_symm, ← hadj μ, ha2, inner_zero_left, map_zero],
      by rw [← hadj μ, hc1, hp]]
private lemma fockPrefix_numOp {c cDag : Fin m → (V →ₗ[ℂ] V)}
    (hcDag : ∀ μ ν, anticommutatorOp (cDag μ) (cDag ν) = 0)
    (hccDag : ∀ μ ν, anticommutatorOp (cDag μ) (c ν) = if μ = ν then LinearMap.id else 0)
    {ω : V} (hωa : ∀ μ, c μ ω = 0) (n : Fin m → Bool) :
    ∀ k ≤ m, ∀ ν : Fin m, (cDag ν ∘ₗ c ν) (fockPrefix cDag ω n k) =
        if ν.1 < k then (if n ν then (1 : ℂ) else 0) • fockPrefix cDag ω n k else 0 := by
  intro k; induction k with
  | zero => exact fun _ ν ↦ by simp [fockPrefix, hωa]
  | succ k ih =>
    intro hk ν; have hp := ih (Nat.le_of_succ_le hk) ν; let μ : Fin m := ⟨k, hk⟩
    simp only [fockPrefix, Nat.lt_of_succ_le hk, ↓reduceDIte]
    by_cases hνμ : ν = μ
    · rw [hνμ]; have ha := fockPrefix_annihilate_ge hccDag hωa n k (Nat.le_of_succ_le hk) μ le_rfl
      have hcc : c μ (cDag μ (fockPrefix cDag ω n k)) = fockPrefix cDag ω n k := by
        simpa [ha] using LinearMap.congr_fun (hccDag μ μ) (fockPrefix cDag ω n k)
      cases hb : n μ <;> simp [LinearMap.comp_apply, ha, hcc, μ]
    · have hlt : ν.1 < k + 1 ↔ ν.1 < k := by have : ν.1 ≠ k := fun h ↦ hνμ (Fin.ext h); omega
      have hcomm (x : V) : (cDag ν ∘ₗ c ν) (cDag μ x) = cDag μ ((cDag ν ∘ₗ c ν) x) := by
        have h1 := LinearMap.congr_fun (hccDag μ ν) x
        have h2 := LinearMap.congr_fun (hcDag ν μ) (c ν x)
        simp only [anticommutatorOp_apply, Ne.symm hνμ, ↓reduceIte, LinearMap.zero_apply] at h1 h2
        simp only [LinearMap.comp_apply, eq_neg_of_add_eq_zero_right h1, map_neg,
          eq_neg_of_add_eq_zero_left h2, neg_neg]
      cases hb : n μ <;> simp only [Bool.false_eq_true, ↓reduceIte, hp, hlt]
      rw [hcomm, hp]; split_ifs <;> simp [μ]
end
/-- General many-body Fock-space diagonalization on any $2^m$-dimensional Hilbert space from $m$
mutually anticommuting Hermitian Majorana pairs $(E_\mu, O_\mu)$ decomposing a quadratic operator
$H$. -/
theorem fock_diagonalization_of_majoranaPairs_of_finrank {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {m : ℕ}
    (hdim : Module.finrank ℂ V = 2 ^ m) {ψ₀ : V} (hψ₀ : ‖ψ₀‖ = 1)
    (E O : Fin m → (V →ₗ[ℂ] V)) (hEsym : ∀ μ, (E μ).IsSymmetric)
    (hOsym : ∀ μ, (O μ).IsSymmetric)
    (hEE : ∀ μ ν, anticommutatorOp (E μ) (E ν) = if μ = ν then (2 : ℂ) • LinearMap.id else 0)
    (hOO : ∀ μ ν, anticommutatorOp (O μ) (O ν) = if μ = ν then (2 : ℂ) • LinearMap.id else 0)
    (hEO : ∀ μ ν, anticommutatorOp (E μ) (O ν) = 0) (lam : Fin m → ℝ) (H : V →ₗ[ℂ] V)
    (hH : H = ∑ μ : Fin m, (-Complex.I * (lam μ : ℂ)) • (E μ ∘ₗ O μ)) :
    ∃ Φ : OrthonormalBasis (Fin m → Bool) ℂ V,
      (∀ n : Fin m → Bool, H (Φ n) =
        (((∑ μ : Fin m, 2 * lam μ * (if n μ then 1 else 0)) -
          ∑ μ : Fin m, lam μ : ℝ) : ℂ) • Φ n) ∧
      ((∀ μ, 0 ≤ lam μ) → ∀ ψ : V,
        -(∑ μ : Fin m, lam μ) * ‖ψ‖ ^ 2 ≤ (⟪ψ, H ψ⟫_ℂ).re) := by
  let c := diracAnnihilate E O; let cDag := diracCreate E O
  have hcc (μ ν) : anticommutatorOp (c μ) (c ν) = 0 := by
    simpa [c, diracAnnihilate_def, sub_eq_add_neg] using ac_dirac_param hEE hOO hEO (-1) (-1) μ ν
  have hcDcD (μ ν) : anticommutatorOp (cDag μ) (cDag ν) = 0 := by
    simpa [cDag, diracCreate_def] using ac_dirac_param hEE hOO hEO 1 1 μ ν
  have hcDc (μ ν) : anticommutatorOp (cDag μ) (c ν) = if μ = ν then LinearMap.id else 0 := by
    simpa [c, cDag, diracCreate_def, diracAnnihilate_def, sub_eq_add_neg] using
      ac_dirac_param hEE hOO hEO 1 (-1) μ ν
  have hadj (μ x y) : ⟪c μ x, y⟫_ℂ = ⟪x, cDag μ y⟫_ℂ := by
    dsimp only [c, cDag]; rw [diracAnnihilate_def, diracCreate_def]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, inner_smul_left,
      inner_smul_right, inner_sub_left, inner_add_right, map_div₀, map_one, map_ofNat,
      Complex.conj_I, hEsym μ x y, hOsym μ x y]; ring
  obtain ⟨ω, hωn, hωa⟩ := exists_fock_vacuum c hcc ψ₀ hψ₀
  let vec := fun n : Fin m → Bool ↦ fockPrefix cDag ω n m
  have horth : Orthonormal ℂ vec := by
    rw [orthonormal_iff_ite]; intro n₁ n₂
    have heq : (∀ i : Fin m, i.1 < m → n₁ i = n₂ i) ↔ n₁ = n₂ :=
      ⟨fun H ↦ funext fun i ↦ H i i.isLt, fun H i _ ↦ congrFun H i⟩
    simpa only [vec, heq] using fockPrefix_inner hadj hcDc hωn hωa n₁ n₂ m le_rfl
  let Φ : OrthonormalBasis (Fin m → Bool) ℂ V := OrthonormalBasis.mk
    horth (le_of_eq (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card horth.linearIndependent, hdim, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin])).symm)
  have heig (n : Fin m → Bool) : H (Φ n) = (((∑ μ : Fin m,
      2 * lam μ * (if n μ then 1 else 0)) - ∑ μ : Fin m, lam μ : ℝ) : ℂ) • Φ n := by
    have hterm (μ : Fin m) : ((-Complex.I * (lam μ : ℂ)) • (E μ ∘ₗ O μ)) (vec n) =
        ((2 * lam μ * (if n μ then 1 else 0) - lam μ : ℝ) : ℂ) • vec n := by
      have hnum : (-Complex.I * (lam μ : ℂ)) • (E μ ∘ₗ O μ) =
          (2 * (lam μ : ℂ)) • (cDag μ ∘ₗ c μ - (1 / 2 : ℂ) • LinearMap.id) := by
        rw [diracCreate_comp_diracAnnihilate_eq hEE hOO hEO μ, sub_sub_cancel_left, smul_neg,
          smul_smul, show (2 * (lam μ : ℂ)) * (Complex.I / 2) = Complex.I * (lam μ : ℂ) by ring,
          ← neg_smul, neg_mul]
      have hμ := fockPrefix_numOp hcDcD hcDc hωa n m le_rfl μ
      simp only [μ.isLt, ↓reduceIte] at hμ
      rw [hnum, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      change (2 * (lam μ : ℂ)) • ((cDag μ ∘ₗ c μ) (vec n) - (1 / 2 : ℂ) • vec n) = _
      rw [hμ, ← sub_smul, smul_smul]; congr 1; split_ifs <;> push_cast <;> ring
    rw [show Φ n = vec n by simp [Φ], hH, LinearMap.sum_apply]
    simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, Finset.sum_sub_distrib]
  refine ⟨Φ, heig, fun hlam ψ ↦ ?_⟩
  let E_eig (n : Fin m → Bool) : ℝ := (∑ μ : Fin m, 2 * lam μ * (if n μ then 1 else 0)) -
    ∑ μ : Fin m, lam μ
  have hin : ⟪ψ, H ψ⟫_ℂ = ∑ n, ((‖⟪Φ n, ψ⟫_ℂ‖ ^ 2 * E_eig n : ℝ) : ℂ) := by
    rw [show ⟪ψ, H ψ⟫_ℂ = ⟪∑ i, ⟪Φ i, ψ⟫_ℂ • Φ i, H (∑ n, ⟪Φ n, ψ⟫_ℂ • Φ n)⟫_ℂ by
      rw [Φ.sum_repr' ψ], map_sum, inner_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, heig n, smul_smul, sum_inner, Finset.sum_eq_single n
      (fun k _ hk ↦ by simp [inner_smul_left, inner_smul_right, Φ.inner_eq_ite, hk]) (by simp),
      inner_smul_left, inner_smul_right, Φ.inner_eq_one, mul_one, ← mul_assoc,
      Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
  rw [hin, Complex.re_sum, ← Φ.sum_sq_norm_inner_right, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ ↦ by
    have hE := Finset.sum_nonneg fun (μ : Fin m) (_ : μ ∈ Finset.univ) ↦
      show 0 ≤ 2 * lam μ * (if n μ then 1 else 0) by split_ifs <;> linarith [hlam μ]
    simp only [Complex.ofReal_re]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by dsimp only [E_eig]; linarith) (sq_nonneg _)
/-- Complete many-body Fock-space diagonalization on `QubitSpace (N + 1)` from $N + 1$
mutually anticommuting Hermitian Majorana pairs $(E_\mu, O_\mu)$ decomposing $H_s$. -/
theorem fock_diagonalization_of_majoranaPairs {N : ℕ} {J : ℝ}
    (E O : Fin (N + 1) → (QubitSpace (N + 1) →ₗ[ℂ] QubitSpace (N + 1)))
    (hEsym : ∀ μ, (E μ).IsSymmetric) (hOsym : ∀ μ, (O μ).IsSymmetric)
    (hEE : ∀ μ ν, anticommutatorOp (E μ) (E ν) = if μ = ν then (2 : ℂ) • LinearMap.id else 0)
    (hOO : ∀ μ ν, anticommutatorOp (O μ) (O ν) = if μ = ν then (2 : ℂ) • LinearMap.id else 0)
    (hEO : ∀ μ ν, anticommutatorOp (E μ) (O ν) = 0) (lam : Fin (N + 1) → ℝ)
    (hH : spinHamiltonian N J = ∑ μ : Fin (N + 1), (-Complex.I * (lam μ : ℂ)) • (E μ ∘ₗ O μ)) :
    ∃ Φ : OrthonormalBasis (Fin (N + 1) → Bool) ℂ (QubitSpace (N + 1)),
      (∀ n : Fin (N + 1) → Bool, spinHamiltonian N J (Φ n) =
        (((∑ μ : Fin (N + 1), 2 * lam μ * (if n μ then 1 else 0)) -
          ∑ μ : Fin (N + 1), lam μ : ℝ) : ℂ) • Φ n) ∧
      ((∀ μ, 0 ≤ lam μ) → ∀ ψ : QubitSpace (N + 1),
        -(∑ μ : Fin (N + 1), lam μ) * ‖ψ‖ ^ 2 ≤ (⟪ψ, spinHamiltonian N J ψ⟫_ℂ).re) :=
  fock_diagonalization_of_majoranaPairs_of_finrank
    (by rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
    (ψ₀ := EuclideanSpace.single (fun _ : Fin (N + 1) ↦ false) (1 : ℂ)) (by simp)
    E O hEsym hOsym hEE hOO hEO lam (spinHamiltonian N J) hH

/-! ### 4. Bipartite Majorana Decomposition, General SVD, and Exact Fock Spectra -/

/-- Even-sublattice Majorana operators $e_a = (-1)^a \gamma_{2a}$. -/
def evenSubMajorana {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (γ : Fin n → (V →ₗ[ℂ] V)) (a : Fin ((n + 1) / 2)) : V →ₗ[ℂ] V :=
  ((-1 : ℂ) ^ a.1) • γ ⟨2 * a.1, by have := a.isLt; omega⟩
/-- Definitional expansion of `evenSubMajorana`. -/
lemma evenSubMajorana_def {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (γ : Fin n → (V →ₗ[ℂ] V)) (a : Fin ((n + 1) / 2)) :
    evenSubMajorana γ a = ((-1 : ℂ) ^ a.1) • γ ⟨2 * a.1, by have := a.isLt; omega⟩ := by rfl
/-- Odd-sublattice Majorana operators $o_b = (-1)^b \gamma_{2b + 1}$. -/
def oddSubMajorana {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (γ : Fin n → (V →ₗ[ℂ] V)) (b : Fin (n / 2)) : V →ₗ[ℂ] V :=
  ((-1 : ℂ) ^ b.1) • γ ⟨2 * b.1 + 1, by have := b.isLt; omega⟩
/-- Definitional expansion of `oddSubMajorana`. -/
lemma oddSubMajorana_def {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (γ : Fin n → (V →ₗ[ℂ] V)) (b : Fin (n / 2)) :
    oddSubMajorana γ b = ((-1 : ℂ) ^ b.1) • γ ⟨2 * b.1 + 1, by have := b.isLt; omega⟩ := by rfl
/-- Real orthogonal-mode Majorana linear combination $\sum_r w_r \gamma_r$. -/
def majoranaRealCombo {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (γ : Fin m → (V →ₗ[ℂ] V)) (w : Fin m → ℝ) : V →ₗ[ℂ] V := ∑ r : Fin m, (w r : ℂ) • γ r
/-- Definitional expansion of `majoranaRealCombo`. -/
lemma majoranaRealCombo_def {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (γ : Fin m → (V →ₗ[ℂ] V)) (w : Fin m → ℝ) :
    majoranaRealCombo γ w = ∑ r : Fin m, (w r : ℂ) • γ r := by rfl
/-- Rectangular even–odd hopping matrix $B_{a,b} = T_{2a, 2b+1}$. -/
def bipartiteMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin ((n + 1) / 2)) (Fin (n / 2)) ℝ :=
  Matrix.of fun a b ↦ T ⟨2 * a.1, by have := a.isLt; omega⟩ ⟨2 * b.1 + 1, by have := b.isLt; omega⟩
/-- Definitional expansion of `bipartiteMatrix`. -/
lemma bipartiteMatrix_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    bipartiteMatrix T = Matrix.of fun a b ↦
      T ⟨2 * a.1, by have := a.isLt; omega⟩ ⟨2 * b.1 + 1, by have := b.isLt; omega⟩ := by rfl
lemma symm_combo {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {m : ℕ}
    {γ : Fin m → (V →ₗ[ℂ] V)} (hγ : ∀ r, (γ r).IsSymmetric) (w : Fin m → ℝ) :
    (majoranaRealCombo γ w).IsSymmetric := fun ψ φ ↦ by
  simp only [majoranaRealCombo_def, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    sum_inner, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hγ r ψ φ]
section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
lemma ac_sub_pair {n : ℕ} {γ : Fin n → (V →ₗ[ℂ] V)}
    (hcar : ∀ r s, anticommutatorOp (γ r) (γ s) = if r = s then (2 : ℂ) • LinearMap.id else 0) :
    (∀ a₁ a₂, anticommutatorOp (evenSubMajorana γ a₁) (evenSubMajorana γ a₂) =
        if a₁ = a₂ then (2 : ℂ) • LinearMap.id else 0) ∧
      (∀ b₁ b₂, anticommutatorOp (oddSubMajorana γ b₁) (oddSubMajorana γ b₂) =
        if b₁ = b₂ then (2 : ℂ) • LinearMap.id else 0) ∧
      (∀ a b, anticommutatorOp (evenSubMajorana γ a) (oddSubMajorana γ b) = 0) := by
  have hs {p : ℕ} (ι : Fin p → Fin n) (hι : Function.Injective ι) (a₁ a₂ : Fin p) :
      anticommutatorOp (((-1 : ℂ) ^ a₁.1) • γ (ι a₁)) (((-1 : ℂ) ^ a₂.1) • γ (ι a₂)) =
        if a₁ = a₂ then (2 : ℂ) • LinearMap.id else 0 := by
    rw [anticommutatorOp_smul_left, anticommutatorOp_smul_right, hcar]
    by_cases ha : a₁ = a₂
    · subst ha; simp only [↓reduceIte, smul_smul]; congr 1; rw [← mul_assoc, ← mul_pow]; norm_num
    · simp [ha, hι.ne ha]
  simp only [evenSubMajorana_def, oddSubMajorana_def]
  refine ⟨hs _ (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
    hs _ (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)), fun a b ↦ ?_⟩
  rw [anticommutatorOp_smul_left, anticommutatorOp_smul_right, hcar]; simp [Fin.ext_iff]; omega
lemma ac_combo_onb {m : ℕ} {γ : Fin m → (V →ₗ[ℂ] V)}
    (hcar : ∀ r s, anticommutatorOp (γ r) (γ s) = if r = s then (2 : ℂ) • LinearMap.id else 0)
    (u : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (a b : Fin m) :
    anticommutatorOp (majoranaRealCombo γ ⇑(u a)) (majoranaRealCombo γ ⇑(u b)) =
      if a = b then (2 : ℂ) • LinearMap.id else 0 := by
  rw [majoranaRealCombo_def, majoranaRealCombo_def, ac_sum_left]
  simp_rw [ac_sum_right, anticommutatorOp_smul_left, anticommutatorOp_smul_right, hcar]
  have ht (r : Fin m) : (∑ s : Fin m, (u a r : ℂ) • (u b s : ℂ) • (if r = s then (2 : ℂ) •
      LinearMap.id else 0)) = (2 * ((u a r * u b r : ℝ) : ℂ)) • (LinearMap.id : V →ₗ[ℂ] V) := by
    rw [Finset.sum_eq_single r (fun _ _ hs ↦ by simp [hs.symm]) (by simp)]
    simp only [↓reduceIte, smul_smul]; congr 1; push_cast; ring
  have hin := u.inner_eq_ite a b
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hin
  simp_rw [ht, ← Finset.sum_smul, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [show (∑ r : Fin m, u a r * u b r) = if a = b then 1 else 0 from hin]; split_ifs <;> simp
lemma ac_op {m : ℕ} {γ : Fin m → (V →ₗ[ℂ] V)} {A : V →ₗ[ℂ] V} (w : Fin m → ℝ)
    (hanti : ∀ r, anticommutatorOp (γ r) A = 0) :
    anticommutatorOp (majoranaRealCombo γ w) A = 0 :=
  (majoranaRealCombo_def γ w).symm ▸ (ac_sum_left Finset.univ _ A).trans
    (Finset.sum_eq_zero fun r _ ↦ by rw [anticommutatorOp_smul_left, hanti r, smul_zero])
lemma ac_cross {m₁ m₂ : ℕ} {γ₁ : Fin m₁ → (V →ₗ[ℂ] V)} {γ₂ : Fin m₂ → (V →ₗ[ℂ] V)}
    (hanti : ∀ r s, anticommutatorOp (γ₁ r) (γ₂ s) = 0) (w₁ : Fin m₁ → ℝ) (w₂ : Fin m₂ → ℝ) :
    anticommutatorOp (majoranaRealCombo γ₁ w₁) (majoranaRealCombo γ₂ w₂) = 0 :=
  (anticommutatorOp_comm _ _).trans <|
    ac_op w₂ fun s ↦ (anticommutatorOp_comm _ _).trans (ac_op w₁ (hanti · s))
lemma ac_sum_car {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    {f : α → (V →ₗ[ℂ] V)} {g : β → (V →ₗ[ℂ] V)}
    (hf : ∀ a₁ a₂, anticommutatorOp (f a₁) (f a₂) = if a₁ = a₂ then (2 : ℂ) • LinearMap.id else 0)
    (hg : ∀ b₁ b₂, anticommutatorOp (g b₁) (g b₂) = if b₁ = b₂ then (2 : ℂ) • LinearMap.id else 0)
    (hfg : ∀ a b, anticommutatorOp (f a) (g b) = 0) (t : ι → α ⊕ β)
    (ht : Function.Injective t) (μ ν : ι) :
    anticommutatorOp (Sum.elim f g (t μ)) (Sum.elim f g (t ν)) =
      if μ = ν then (2 : ℂ) • LinearMap.id else 0 := by
  rcases h1 : t μ with a₁ | b₁ <;> rcases h2 : t ν with a₂ | b₂ <;> simp only [Sum.elim_inl,
    Sum.elim_inr]
  · rw [hf]; by_cases ha : a₁ = a₂ <;> [have hμ := ht (h1.trans (ha ▸ h2.symm));
      have hμ : μ ≠ ν := fun h ↦ ha (Sum.inl.inj (h1.symm.trans (h ▸ h2)))] <;> simp [ha, hμ]
  · rw [hfg, eq_comm, ite_eq_right_iff]; exact fun h ↦ by cases (h ▸ h1).symm.trans h2
  · rw [anticommutatorOp_comm, hfg, eq_comm, ite_eq_right_iff]
    exact fun h ↦ by cases (h ▸ h1).symm.trans h2
  · rw [hg]; by_cases hb : b₁ = b₂ <;> [have hμ := ht (h1.trans (hb ▸ h2.symm));
      have hμ : μ ≠ ν := fun h ↦ hb (Sum.inr.inj (h1.symm.trans (h ▸ h2)))] <;> simp [hb, hμ]
lemma chain_eq_svd {m : ℕ} (γ : Fin (m + 1) → (V →ₗ[ℂ] V))
    (hcar : ∀ r s, anticommutatorOp (γ r) (γ s) = if r = s then (2 : ℂ) • LinearMap.id else 0)
    (c : Fin m → ℝ) (B : Matrix (Fin ((m + 2) / 2)) (Fin ((m + 1) / 2)) ℝ)
    (hB_entry : ∀ a b, B a b = (if _ : a.1 = b.1 then c ⟨2 * b.1, by omega⟩ else 0) +
      (if _ : a.1 = b.1 + 1 then c ⟨2 * b.1 + 1, by omega⟩ else 0))
    (σ : Fin ((m + 1) / 2) → ℝ)
    (u : OrthonormalBasis (Fin ((m + 2) / 2)) ℝ (EuclideanSpace ℝ (Fin ((m + 2) / 2))))
    (v : OrthonormalBasis (Fin ((m + 1) / 2)) ℝ (EuclideanSpace ℝ (Fin ((m + 1) / 2))))
    (hB : ∀ i j, B i j = ∑ k : Fin ((m + 1) / 2), σ k * u ⟨k.1, by omega⟩ i * v k j) :
    ∑ r : Fin m, (Complex.I * (c r : ℂ)) • (γ r.castSucc ∘ₗ γ r.succ) =
      ∑ k : Fin ((m + 1) / 2), (Complex.I * (σ k : ℂ)) •
        (majoranaRealCombo (evenSubMajorana γ) ⇑(u ⟨k.1, by omega⟩) ∘ₗ
          majoranaRealCombo (oddSubMajorana γ) ⇑(v k)) := by
  let F (r : Fin m) : V →ₗ[ℂ] V := (Complex.I * (c r : ℂ)) • (γ r.castSucc ∘ₗ γ r.succ)
  let op a b := evenSubMajorana γ a ∘ₗ oddSubMajorana γ b
  have hterm (a : Fin ((m + 2) / 2)) (b : Fin ((m + 1) / 2)) : (Complex.I * (B a b : ℂ)) • op a b =
      (if h : a.1 = b.1 then F ⟨2 * b.1, by have := b.isLt; omega⟩ else 0) +
      (if h : a.1 = b.1 + 1 then F ⟨2 * b.1 + 1, by have := a.isLt; omega⟩ else 0) := by
    have ha := a.isLt; have hb := b.isLt
    have hp : ((-1 : ℂ) ^ b.1) * ((-1 : ℂ) ^ b.1) = 1 := by rw [← mul_pow]; norm_num
    rw [hB_entry]; by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.1 = b.1 + 1
    · exfalso; omega
    · simp only [h2, ↓reduceDIte, add_zero]
      simp only [h1, ↓reduceDIte, op, F, evenSubMajorana_def, oddSubMajorana_def,
        LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, Fin.castSucc_mk, Fin.succ_mk]
      congr 1; rw [mul_assoc, hp, mul_one]
    · have hne : (⟨2 * (b.1 + 1), by omega⟩ : Fin (m + 1)) ≠ ⟨2 * b.1 + 1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hac : anticommutatorOp (γ ⟨2 * (b.1 + 1), by omega⟩) (γ ⟨2 * b.1 + 1, by omega⟩) =
          0 := by simpa [hne] using hcar ⟨2 * (b.1 + 1), by omega⟩ ⟨2 * b.1 + 1, by omega⟩
      have hanti : γ ⟨2 * (b.1 + 1), by omega⟩ ∘ₗ γ ⟨2 * b.1 + 1, by omega⟩ =
          -(γ ⟨2 * b.1 + 1, by omega⟩ ∘ₗ γ ⟨2 * (b.1 + 1), by omega⟩) :=
        eq_neg_of_add_eq_zero_left (by rw [← anticommutatorOp_def]; exact hac)
      simp only [h1, ↓reduceDIte, zero_add]
      simp only [h2, ↓reduceDIte, op, F, evenSubMajorana_def, oddSubMajorana_def,
        LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, Fin.castSucc_mk, Fin.succ_mk]
      rw [show (⟨2 * b.1 + 2, by omega⟩ : Fin (m + 1)) = ⟨2 * (b.1 + 1), by omega⟩ from
        Fin.ext (by dsimp; omega), hanti, smul_neg, ← neg_smul]; congr 1
      rw [pow_succ, ← mul_assoc ((-1 : ℂ) ^ b.1), hp]; ring
    · simp only [h1, h2, ↓reduceDIte, add_zero, mul_zero, Complex.ofReal_zero, zero_smul]
  have hbip : ∑ r : Fin m, F r =
      ∑ a : Fin ((m + 2) / 2), ∑ b : Fin ((m + 1) / 2), (Complex.I * (B a b : ℂ)) • op a b := by
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ), sum_even_odd F]; symm
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by
      rw [Finset.sum_eq_single ⟨b.1, by omega⟩ (fun _ _ ha ↦ dite_eq_right
        fun h ↦ ha (Fin.ext h)) (by simp)]; simp) ?_
    refine (Fintype.sum_equiv (Fin.castOrderIso (show (m + 2) / 2 = m / 2 + 1 by omega)).toEquiv
      _ (fun y : Fin (m / 2 + 1) ↦ ∑ b : Fin ((m + 1) / 2),
        if h : y.1 = b.1 + 1 then F ⟨2 * b.1 + 1, by have := y.isLt; omega⟩ else 0)
      fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun _ _ ↦ dite_eq_right (by simp)), zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single ⟨j.1, by omega⟩ (fun _ _ hb ↦ dite_eq_right fun h ↦
      hb (Fin.ext (by dsimp at h ⊢; omega))) (by simp)]; simp
  rw [hbip]; simp_rw [hB, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_smul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ext ψ
  simp only [majoranaRealCombo_def, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, Finset.smul_sum, map_sum, map_smul, smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    dsimp only [op]; congr 1; ring
end
private lemma onb_of_diag {p q : ℕ} (hpq : q ≤ p) (w : Fin q → (Fin p → ℝ)) (d : Fin q → ℝ)
    (hd : ∀ k, 0 ≤ d k) (hw : ∀ a b, dotProduct (w a) (w b) = if a = b then d b else 0) :
    ∃ u : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)),
      ∀ k : Fin q, d k ≠ 0 → ⇑(u ⟨k.1, by omega⟩) = (Real.sqrt (d k))⁻¹ • w k := by
  let u₀ : Fin p → EuclideanSpace ℝ (Fin p) := fun i ↦
    if h : i.1 < q then (Real.sqrt (d ⟨i.1, h⟩))⁻¹ • WithLp.toLp 2 (w ⟨i.1, h⟩) else 0
  have horth : Orthonormal ℝ ({i : Fin p | ∃ h : i.1 < q,
      Real.sqrt (d ⟨i.1, h⟩) ≠ 0}.domRestrict u₀) := by
    rw [orthonormal_iff_ite]; rintro ⟨i₁, hi₁, hσ₁⟩ ⟨i₂, hi₂, _⟩
    simp only [Set.domRestrict_apply, u₀, hi₁, hi₂, ↓reduceDIte, Subtype.mk.injEq]
    rw [inner_smul_left, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_comm, hw ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩]
    by_cases heq : i₁ = i₂
    · subst heq; simp only [↓reduceIte, starRingEnd_apply, star_trivial]
      field_simp [hσ₁]; rw [Real.sq_sqrt (hd _)]
    · simp [heq, show (⟨i₁.1, hi₁⟩ : Fin q) ≠ ⟨i₂.1, hi₂⟩ from
        fun h ↦ heq (Fin.ext (by simpa using congrArg Fin.val h))]
  obtain ⟨u, hu⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨u, fun k hk ↦ ?_⟩
  have hu_eq := hu ⟨k.1, by omega⟩ ⟨k.isLt, fun h ↦ hk (by
    have := Real.sq_sqrt (hd k); rw [h] at this; linarith)⟩
  simp only [u₀, k.isLt, ↓reduceDIte, Fin.eta] at hu_eq; rw [hu_eq]; rfl
private lemma mat_eq_sum_onb {p q : ℕ} (hpq : q ≤ p) (B : Matrix (Fin p) (Fin q) ℝ)
    (σ : Fin q → ℝ) (u : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)))
    (v : OrthonormalBasis (Fin q) ℝ (EuclideanSpace ℝ (Fin q)))
    (hBv : ∀ k : Fin q, B *ᵥ ⇑(v k) = σ k • ⇑(u ⟨k.1, by omega⟩)) (i : Fin p) (j : Fin q) :
    B i j = ∑ k : Fin q, σ k * u ⟨k.1, by omega⟩ i * v k j := by
  have hsum_v (a : Fin q) : ∑ k : Fin q, (v k) a * (v k) j = if a = j then 1 else 0 := by
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, PiLp.single_apply,
      real_inner_comm, eq_comm] using
      v.sum_inner_mul_inner (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  rw [show B i j = ∑ a : Fin q, B i a * (if a = j then 1 else 0) by simp]
  simp_rw [← hsum_v, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show σ k * u ⟨k.1, by omega⟩ i = (B *ᵥ ⇑(v k)) i by rw [hBv k]; rfl,
    Matrix.mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma bipartite_svd {p q : ℕ} (hpq : q ≤ p) (B : Matrix (Fin p) (Fin q) ℝ) :
    ∃ (σ : Fin q → ℝ) (u : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)))
      (v : OrthonormalBasis (Fin q) ℝ (EuclideanSpace ℝ (Fin q))),
      (∀ k, 0 ≤ σ k) ∧ ∀ i j, B i j = ∑ k : Fin q, σ k * u ⟨k.1, by omega⟩ i * v k j := by
  let G : Matrix (Fin q) (Fin q) ℝ := Bᵀ * B
  have hG : G.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, G, Matrix.mul_apply,
      Matrix.transpose_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let v := hG.eigenvectorBasis; let μ := hG.eigenvalues
  have hBv_dot (a b : Fin q) :
      dotProduct (B *ᵥ ⇑(v a)) (B *ᵥ ⇑(v b)) = if a = b then μ b else 0 := by
    have hin := v.inner_eq_ite a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hin
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      show Bᵀ * B = G from rfl, hG.mulVec_eigenvectorBasis b, dotProduct_smul, smul_eq_mul, hin]
    split_ifs <;> ring
  have hμ_nonneg (b : Fin q) : 0 ≤ μ b := by
    have h := hBv_dot b b; simp only [↓reduceIte] at h
    rw [← h]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  obtain ⟨u, hu⟩ := onb_of_diag hpq (fun k ↦ B *ᵥ ⇑(v k)) μ hμ_nonneg hBv_dot
  let σ : Fin q → ℝ := fun b ↦ Real.sqrt (μ b)
  refine ⟨σ, u, v, fun k ↦ Real.sqrt_nonneg _, mat_eq_sum_onb hpq B σ u v fun k ↦ ?_⟩
  by_cases hμk : μ k = 0
  · have hzero : ∑ j : Fin p, ((B *ᵥ ⇑(v k)) j) ^ 2 = 0 := by
      simpa [dotProduct, sq, hμk] using hBv_dot k k
    ext i; have hi := Finset.single_le_sum (f := fun j ↦ ((B *ᵥ ⇑(v k)) j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hzero] at hi; simp [σ, hμk, show (B *ᵥ ⇑(v k)) i = 0 by nlinarith]
  · rw [hu k hμk]; ext i; simp [σ, field,
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (hμ_nonneg k) (Ne.symm hμk))).ne']
lemma bipartite_svd_pos {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (hTsym : T.IsSymm)
    (hTbip : ∀ i j : Fin n, T i j ≠ 0 → i.1 % 2 ≠ j.1 % 2)
    (w : Fin (n / 2) → (Fin n → ℝ)) (lam : Fin (n / 2) → ℝ) (hw_ne : ∀ k, w k ≠ 0)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_inj : Function.Injective lam)
    (heig : ∀ k, T *ᵥ w k = lam k • w k) :
    ∃ (u : OrthonormalBasis (Fin ((n + 1) / 2)) ℝ (EuclideanSpace ℝ (Fin ((n + 1) / 2))))
      (v : OrthonormalBasis (Fin (n / 2)) ℝ (EuclideanSpace ℝ (Fin (n / 2)))),
      ∀ i j, bipartiteMatrix T i j = ∑ k : Fin (n / 2), lam k * u ⟨k.1, by omega⟩ i * v k j := by
  let S (x : Fin n → ℝ) (r : Fin n) := if r.1 % 2 = 0 then x r else -(x r)
  let ev (a : Fin ((n + 1) / 2)) : Fin n := ⟨2 * a.1, by have := a.isLt; omega⟩
  let ep (x : Fin n → ℝ) (a : Fin ((n + 1) / 2)) := x (ev a)
  let op (x : Fin n → ℝ) (b : Fin (n / 2)) := x ⟨2 * b.1 + 1, by have := b.isLt; omega⟩
  have hTS (x) : T *ᵥ S x = -(S (T *ᵥ x)) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, S]
    have hterm (j : Fin n) : T i j * (if j.1 % 2 = 0 then x j else -(x j)) =
        if i.1 % 2 = 0 then -(T i j * x j) else T i j * x j := by
      by_cases h0 : T i j = 0; · simp [h0]
      · have := hTbip i j h0
        split_ifs <;>
          [exact absurd (by omega) this; rfl; exact mul_neg _ _; exact absurd (by omega) this]
    simp_rw [hterm]; split_ifs <;> simp [Finset.sum_neg_distrib]
  have heig_symm {x y : Fin n → ℝ} {a b : ℝ} (hx : T *ᵥ x = a • x) (hy : T *ᵥ y = b • y)
      (hab : a ≠ b) : dotProduct x y = 0 := by
    have h1 : a * dotProduct x y = dotProduct (T *ᵥ x) y := by rw [hx, smul_dotProduct, smul_eq_mul]
    have h2 : b * dotProduct x y = dotProduct (T *ᵥ x) y := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← hy, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hTsym.eq]
    exact (mul_eq_zero.mp (by linear_combination h1 - h2)).resolve_left (sub_ne_zero.mpr hab)
  have hdot_split (x y : Fin n → ℝ) : dotProduct x y = dotProduct (ep x) (ep y) +
      dotProduct (op x) (op y) ∧
      dotProduct x (S y) = dotProduct (ep x) (ep y) - dotProduct (op x) (op y) := by
    refine ⟨by simpa [dotProduct, ep, op] using sum_even_odd (fun r ↦ x r * y r), ?_⟩
    rw [dotProduct, sum_even_odd (fun r ↦ x r * S y r), sub_eq_add_neg, dotProduct, dotProduct,
      ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      simp [S, ep, ev, op, Nat.mul_mod_right, show ∀ k, (2 * k + 1) % 2 = 1 by omega]
  have hB_op (k : Fin (n / 2)) : bipartiteMatrix T *ᵥ op (w k) = lam k • ep (w k) := by
    ext a; have hrow := congrFun (heig k) (ev a)
    simp only [Matrix.mulVec, dotProduct, bipartiteMatrix_def, Matrix.of_apply, op, ep,
      Pi.smul_apply, smul_eq_mul] at hrow ⊢
    rw [sum_even_odd (fun j ↦ T (ev a) j * w k j)] at hrow
    have hev : (∑ a' : Fin ((n + 1) / 2), T (ev a) (ev a') * w k (ev a')) = 0 :=
      Finset.sum_eq_zero fun a' _ ↦ by
        by_cases h0 : T (ev a) (ev a') = 0
        · simp [h0]
        · have hne := hTbip _ _ h0; dsimp [ev] at hne; omega
    rwa [hev, zero_add] at hrow
  let d : Fin (n / 2) → ℝ := fun k ↦ (1 / 2) * dotProduct (w k) (w k)
  have hd_pos (k : Fin (n / 2)) : 0 < d k := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (hw_ne k)
    exact mul_pos (by norm_num) <| lt_of_lt_of_le (sq_pos_iff.mpr hr) (by
      simpa [dotProduct, sq] using Finset.single_le_sum (f := fun i : Fin n ↦ w k i ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))
  have hepop_orth (k₁ k₂ : Fin (n / 2)) :
      dotProduct (ep (w k₁)) (ep (w k₂)) = (if k₁ = k₂ then d k₂ else 0) ∧
      dotProduct (op (w k₁)) (op (w k₂)) = (if k₁ = k₂ then d k₂ else 0) := by
    have hSw : T *ᵥ S (w k₂) = (-lam k₂) • S (w k₂) := by
      rw [hTS, heig k₂]; ext r
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, S]; split_ifs <;> ring
    have hanti := heig_symm (heig k₁) hSw (by linarith [hlam_pos k₁, hlam_pos k₂])
    have ⟨hadd, hsub⟩ := hdot_split (w k₁) (w k₂); rw [hanti] at hsub; dsimp only [d]
    by_cases hk : k₁ = k₂
    · subst hk; simp only [↓reduceIte]; constructor <;> linarith
    · rw [heig_symm (heig k₁) (heig k₂) (fun h ↦ hk (hlam_inj h))] at hadd
      simp only [hk, ↓reduceIte]; constructor <;> linarith
  obtain ⟨u, hu⟩ := onb_of_diag (by omega : n / 2 ≤ (n + 1) / 2)
    (fun k ↦ ep (w k)) d (fun k ↦ (hd_pos k).le) fun a b ↦ (hepop_orth a b).1
  obtain ⟨v, hv⟩ := onb_of_diag le_rfl (fun k ↦ op (w k)) d
    (fun k ↦ (hd_pos k).le) fun a b ↦ (hepop_orth a b).2
  exact ⟨u, v, mat_eq_sum_onb (by omega) (bipartiteMatrix T) lam u v fun k ↦ by
    rw [hv k (hd_pos k).ne', hu k (hd_pos k).ne', Matrix.mulVec_smul, hB_op k, smul_comm]⟩
private lemma fock_of_bipartite (N : ℕ) (J : ℝ) (σ₁ : Fin (N / 2) → ℝ)
    (u₁ : OrthonormalBasis (Fin ((N + 1) / 2)) ℝ (EuclideanSpace ℝ (Fin ((N + 1) / 2))))
    (v₁ : OrthonormalBasis (Fin (N / 2)) ℝ (EuclideanSpace ℝ (Fin (N / 2))))
    (hB₁ : ∀ i j, bipartiteMatrix (pathAdjacencyMatrix N) i j =
      ∑ k : Fin (N / 2), σ₁ k * u₁ ⟨k.1, by omega⟩ i * v₁ k j) (σ₂ : Fin ((N + 1) / 2) → ℝ)
    (u₂ : OrthonormalBasis (Fin ((N + 2) / 2)) ℝ (EuclideanSpace ℝ (Fin ((N + 2) / 2))))
    (v₂ : OrthonormalBasis (Fin ((N + 1) / 2)) ℝ (EuclideanSpace ℝ (Fin ((N + 1) / 2))))
    (hB₂ : ∀ i j, bipartiteMatrix (boundaryDefectMatrix (N + 1) J) i j =
      ∑ k : Fin ((N + 1) / 2), σ₂ k * u₂ ⟨k.1, by omega⟩ i * v₂ k j) :
    ∃ (lam : Fin (N + 1) → ℝ) (Φ : OrthonormalBasis (Fin (N + 1) → Bool) ℂ (QubitSpace (N + 1))),
      (∀ μ : Fin (N + 1), lam μ = if h1 : μ.1 < N / 2 then σ₁ ⟨μ.1, h1⟩
        else if h2 : μ.1 < N then σ₂ ⟨μ.1 - N / 2, by omega⟩ else 0) ∧
      (∀ n : Fin (N + 1) → Bool, spinHamiltonian N J (Φ n) = (((∑ μ : Fin (N + 1),
        2 * lam μ * (if n μ then 1 else 0)) - ∑ μ : Fin (N + 1), lam μ : ℝ) : ℂ) • Φ n) ∧
      ((∀ μ, 0 ≤ lam μ) → ∀ ψ : QubitSpace (N + 1),
        -(∑ μ : Fin (N + 1), lam μ) * ‖ψ‖ ^ 2 ≤ (⟪ψ, spinHamiltonian N J ψ⟫_ℂ).re) := by
  let e₁ := evenSubMajorana (chain1Majorana (N := N))
  let o₁ := oddSubMajorana (chain1Majorana (N := N))
  let e₂ := evenSubMajorana (chain2Majorana (N := N))
  let o₂ := oddSubMajorana (chain2Majorana (N := N))
  let X₀ := majoranaX (0 : Fin (N + 1))
  let E₁ a := majoranaRealCombo e₁ ⇑(u₁ a); let O₁ a := majoranaRealCombo o₁ ⇑(v₁ a)
  let E₂ b := majoranaRealCombo e₂ ⇑(u₂ b); let O₂ b := majoranaRealCombo o₂ ⇑(v₂ b)
  let tagE (μ : Fin (N + 1)) : Fin ((N + 1) / 2) ⊕ Fin ((N + 2) / 2) :=
    if h1 : μ.1 < N / 2 then Sum.inl ⟨μ.1, by omega⟩
    else if h2 : μ.1 < N then Sum.inr ⟨μ.1 - N / 2, by omega⟩
    else if hE : N % 2 = 0 then Sum.inr ⟨N / 2, by omega⟩ else Sum.inl ⟨N / 2, by omega⟩
  let tagO (μ : Fin (N + 1)) : Fin (N / 2) ⊕ Fin ((N + 1) / 2) ⊕ Unit :=
    if h1 : μ.1 < N / 2 then Sum.inl ⟨μ.1, h1⟩ else if h2 : μ.1 < N then
      Sum.inr (Sum.inl ⟨μ.1 - N / 2, by omega⟩) else Sum.inr (Sum.inr ())
  have htagE_inj : Function.Injective tagE := fun μ ν h ↦ by
    have := μ.isLt; have := ν.isLt; dsimp only [tagE] at h; split_ifs at h <;>
      simp only [Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq] at h ⊢ <;> omega
  have htagO_inj : Function.Injective tagO := fun μ ν h ↦ by
    have := μ.isLt; have := ν.isLt; dsimp only [tagO] at h; split_ifs at h <;>
      simp only [Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;> omega
  let E (μ : Fin (N + 1)) := Sum.elim E₁ E₂ (tagE μ)
  let O (μ : Fin (N + 1)) := Sum.elim O₁ (Sum.elim O₂ (fun _ ↦ X₀)) (tagO μ)
  let lam (μ : Fin (N + 1)) : ℝ := if h1 : μ.1 < N / 2 then σ₁ ⟨μ.1, h1⟩
    else if h2 : μ.1 < N then σ₂ ⟨μ.1 - N / 2, by omega⟩ else 0
  obtain ⟨he₁, ho₁, he₁o₁⟩ := ac_sub_pair (anticommutatorOp_chain1Majorana (N := N))
  obtain ⟨he₂, ho₂, he₂o₂⟩ := ac_sub_pair (anticommutatorOp_chain2Majorana (N := N))
  have h12 := anticommutatorOp_chain1Majorana_chain2Majorana (N := N)
  have hEsym (μ) : (E μ).IsSymmetric := by
    dsimp only [E]; rcases tagE μ with _ | _ <;> exact symm_combo (fun _ ↦ symm_negPow _
      (by first | exact isSymmetric_chain1Majorana _ | exact isSymmetric_chain2Majorana _)) _
  have hOsym (μ) : (O μ).IsSymmetric := by
    dsimp only [O]; rcases tagO μ with _ | _ | _
    exacts [symm_combo (fun _ ↦ symm_negPow _ (isSymmetric_chain1Majorana _)) _,
      symm_combo (fun _ ↦ symm_negPow _ (isSymmetric_chain2Majorana _)) _, isSymmetric_majoranaX _]
  have hEE : ∀ μ ν, anticommutatorOp (E μ) (E ν) = if μ = ν then (2 : ℂ) • LinearMap.id else 0 :=
    ac_sum_car (ac_combo_onb he₁ u₁) (ac_combo_onb he₂ u₂)
      (fun _ _ ↦ ac_cross (fun _ _ ↦ ac_smul_zero (h12 _ _)) _ _) tagE htagE_inj
  have hg₂ : ∀ x y : Fin ((N + 1) / 2) ⊕ Unit, anticommutatorOp (Sum.elim O₂ (fun _ ↦ X₀) x)
      (Sum.elim O₂ (fun _ ↦ X₀) y) = if x = y then (2 : ℂ) • LinearMap.id else 0 :=
    ac_sum_car (ac_combo_onb ho₂ v₂) (fun _ _ ↦ by simp [X₀, anticommutatorOp_majoranaX_majoranaX])
      (fun _ _ ↦ ac_op _ fun _ ↦ by simp [X₀, oddSubMajorana_def, anticommutatorOp_smul_left])
      id Function.injective_id
  have hOO : ∀ μ ν, anticommutatorOp (O μ) (O ν) = if μ = ν then (2 : ℂ) • LinearMap.id else 0 :=
    ac_sum_car (ac_combo_onb ho₁ v₁) hg₂ (fun _ x ↦ by
      rcases x with _ | _; exacts [ac_cross (fun _ _ ↦ ac_smul_zero (h12 _ _)) _ _,
        ac_op _ fun _ ↦ by simp [X₀, oddSubMajorana_def, anticommutatorOp_smul_left]])
      tagO htagO_inj
  have hEO (μ ν) : anticommutatorOp (E μ) (O ν) = 0 := by
    dsimp only [E, O]; rcases tagE μ with _ | _ <;> rcases tagO ν with _ | _ | _ <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [ac_cross he₁o₁ _ _, ac_cross (fun _ _ ↦ ac_smul_zero (h12 _ _)) _ _,
      ac_op _ fun _ ↦ by simp [e₁, X₀, evenSubMajorana_def, anticommutatorOp_smul_left],
      by rw [anticommutatorOp_comm]; exact ac_cross (fun _ _ ↦ ac_smul_zero (h12 _ _)) _ _,
      ac_cross he₂o₂ _ _,
      ac_op _ fun _ ↦ by simp [e₂, X₀, evenSubMajorana_def, anticommutatorOp_smul_left]]
  have hH₁ : uncoupledChainHamiltonian N =
      ∑ k : Fin (N / 2), (Complex.I * (σ₁ k : ℂ)) • (E₁ ⟨k.1, by omega⟩ ∘ₗ O₁ k) := by
    cases N with
    | zero => simp [uncoupledChainHamiltonian_def]
    | succ m =>
      rw [uncoupledChainHamiltonian_def]
      exact (Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_cancel m 1)).toEquiv _ _
        fun _ ↦ by simp; rfl).trans (chain_eq_svd chain1Majorana
        (anticommutatorOp_chain1Majorana (N := m + 1)) (fun _ ↦ 1)
        (bipartiteMatrix (pathAdjacencyMatrix (m + 1))) (fun _ _ ↦ by
          simp only [bipartiteMatrix_def, Matrix.of_apply, pathAdjacencyMatrix_apply]
          split_ifs <;> first | (exfalso; omega) | simp) σ₁ u₁ v₁ hB₁)
  have hH₂ : coupledChainHamiltonian N J =
      ∑ k : Fin ((N + 1) / 2), (Complex.I * (σ₂ k : ℂ)) • (E₂ ⟨k.1, by omega⟩ ∘ₗ O₂ k) := by
    rw [coupledChainHamiltonian_def]
    exact (Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp).trans (chain_eq_svd chain2Majorana
      (anticommutatorOp_chain2Majorana (N := N)) (fun r ↦ if r.1 = 0 then J else 1)
      (bipartiteMatrix (boundaryDefectMatrix (N + 1) J)) (fun _ _ ↦ by
        simp only [bipartiteMatrix_def, Matrix.of_apply, boundaryDefectMatrix_apply]
        split_ifs <;> first | (exfalso; omega) | simp) σ₂ u₂ v₂ hB₂)
  have hH_decomp : spinHamiltonian N J =
      ∑ μ : Fin (N + 1), (-Complex.I * (lam μ : ℂ)) • (E μ ∘ₗ O μ) := by
    have hlast : lam (Fin.last N) = 0 := by
      dsimp only [lam]; simp [Fin.val_last, Nat.not_lt.mpr (Nat.div_le_self N 2)]
    rw [show spinHamiltonian N J = -(uncoupledChainHamiltonian N + coupledChainHamiltonian N J) by
        rw [← majoranaHamiltonian_eq_add, majoranaHamiltonian_eq_neg_spinHamiltonian, neg_neg],
      hH₁, hH₂, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Fin.sum_univ_castSucc,
      show (-Complex.I * (lam (Fin.last N) : ℂ)) • (E (Fin.last N) ∘ₗ O (Fin.last N)) = 0 by
        simp [hlast], add_zero, sum_split_add (by omega : N / 2 + (N + 1) / 2 = N) _]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;>
      [dsimp only [E, O, tagE, tagO, lam]; dsimp only [E, O, tagE, tagO, lam]] <;>
      simp [k.isLt, show ¬ N / 2 + k.1 < N / 2 by omega,
        show N / 2 + k.1 < N by have := k.isLt; omega, neg_smul, neg_mul]
  obtain ⟨Φ, heig, hmin⟩ :=
    fock_diagonalization_of_majoranaPairs E O hEsym hOsym hEE hOO hEO lam hH_decomp
  exact ⟨lam, Φ, fun _ ↦ rfl, heig, hmin⟩
private lemma fock_eigs_nat (N : ℕ) (J : ℝ) (σ₂ : Fin ((N + 1) / 2) → ℝ)
    (w₂ : Fin ((N + 1) / 2) → (Fin (N + 1) → ℝ))
    (hw₂_ne : ∀ k, w₂ k ≠ 0) (hσ₂_pos : ∀ k, 0 < σ₂ k) (hσ₂_inj : Function.Injective σ₂)
    (heig₂ : ∀ k, boundaryDefectMatrix (N + 1) J *ᵥ w₂ k = σ₂ k • w₂ k) :
    ∃ Φ : OrthonormalBasis (Fin (N + 1) → Bool) ℂ (QubitSpace (N + 1)),
      (∀ n : Fin (N + 1) → Bool, spinHamiltonian N J (Φ n) =
        (((∑ j : Fin (N / 2), 4 * Real.cos (uncoupledMomentum N (j.1 + 1)) *
            (if n ⟨j.1, by omega⟩ then 1 else 0)) +
          (∑ j : Fin ((N + 1) / 2), 2 * σ₂ j * (if n ⟨N / 2 + j.1, by omega⟩ then 1 else 0)) -
          (2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
            ∑ j : Fin ((N + 1) / 2), σ₂ j) : ℝ) : ℂ) • Φ n) ∧
      (∀ ψ : QubitSpace (N + 1),
        -(2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
          ∑ j : Fin ((N + 1) / 2), σ₂ j) * ‖ψ‖ ^ 2 ≤ (⟪ψ, spinHamiltonian N J ψ⟫_ℂ).re) := by
  let σ₁ : Fin (N / 2) → ℝ := fun k ↦ 2 * Real.cos (uncoupledMomentum N (k.1 + 1))
  have hk₁ : ∀ k < N / 2, uncoupledMomentum N (k + 1) ∈ Set.Ioo 0 (Real.pi / 2) :=
    fun _ hk ↦ ⟨uncoupledMomentum_pos (by omega), uncoupledMomentum_lt_pi_div_two (by omega)⟩
  obtain ⟨u₁, v₁, hB₁⟩ := bipartite_svd_pos (pathAdjacencyMatrix N) (isSymm_pathAdjacencyMatrix _)
    (fun i j h ↦ by simp [pathAdjacencyMatrix_apply] at h; omega)
    (fun k ↦ uncoupledModeVec N (uncoupledMomentum N (k.1 + 1))) σ₁
    (fun k ↦ uncoupledModeVec_ne_zero (by omega) (by have := k.isLt; omega))
    (fun k ↦ mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo
      ⟨(hk₁ k.1 k.isLt).1.trans' (by linarith [Real.pi_pos]), (hk₁ k.1 k.isLt).2⟩))
    (cos_inj hk₁ fun _ _ _ _ ↦ uncoupledMomentum_strictMono N (by omega))
    (fun k ↦ pathAdjacencyMatrix_mulVec_uncoupledMode N (k.1 + 1))
  obtain ⟨u₂, v₂, hB₂⟩ := bipartite_svd_pos (boundaryDefectMatrix (N + 1) J)
    (isSymm_boundaryDefectMatrix _ _) (fun i j h ↦ by
      simp only [boundaryDefectMatrix_apply, ne_eq] at h
      by_contra; apply h; split_ifs <;> first | (exfalso; omega) | rfl)
    w₂ σ₂ hw₂_ne hσ₂_pos hσ₂_inj heig₂
  obtain ⟨lam, Φ, hlam_eq, heig, hmin⟩ := fock_of_bipartite N J σ₁ u₁ v₁ hB₁ σ₂ u₂ v₂ hB₂
  have hlam_nonneg (μ) : 0 ≤ lam μ := by
    rw [hlam_eq μ]; split_ifs
    · exact mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, (hk₁ μ.1 (by omega)).1], (hk₁ μ.1 (by omega)).2.le⟩)
    exacts [(hσ₂_pos _).le, le_rfl]
  have hsplit (f : Fin (N + 1) → ℝ) : (∑ μ : Fin (N + 1), f μ) =
      (∑ j : Fin (N / 2), f ⟨j.1, by omega⟩) +
        (∑ j : Fin ((N + 1) / 2), f ⟨N / 2 + j.1, by omega⟩) + f (Fin.last N) := by
    rw [Fin.sum_univ_castSucc, sum_split_add (by omega : N / 2 + (N + 1) / 2 = N)
      (fun j ↦ f j.castSucc)]; rfl
  have hlast : lam (Fin.last N) = 0 := by
    rw [hlam_eq]; simp [Fin.val_last, Nat.not_lt.mpr (Nat.div_le_self N 2)]
  have hlam1 (j : Fin (N / 2)) : lam ⟨j.1, Nat.lt_succ_of_lt (lt_of_lt_of_le j.isLt
      (Nat.div_le_self N 2))⟩ = 2 * Real.cos (uncoupledMomentum N (j.1 + 1)) := by
    rw [hlam_eq]; simp only [j.isLt, ↓reduceDIte]; rfl
  have hltN (j : Fin ((N + 1) / 2)) : N / 2 + j.1 < N := by
    have := Nat.div_add_mod N 2; have := Nat.div_add_mod (N + 1) 2
    have := Nat.mod_lt N (by decide : 0 < 2); have := Nat.mod_lt (N + 1) (by decide : 0 < 2)
    have := j.isLt; omega
  have hlam2 (j : Fin ((N + 1) / 2)) : lam ⟨N / 2 + j.1, Nat.lt_succ_of_lt (hltN j)⟩ = σ₂ j := by
    rw [hlam_eq]; simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), hltN j, ↓reduceDIte,
      Nat.add_sub_cancel_left]
  have hsum_lam : (∑ μ : Fin (N + 1), lam μ) =
      2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
        ∑ j : Fin ((N + 1) / 2), σ₂ j := by
    rw [hsplit, hlast, add_zero, ← sum_succ_Icc, Finset.mul_sum]; simp_rw [hlam1, hlam2]
  refine ⟨Φ, fun n ↦ ?_, fun ψ ↦ by simpa only [hsum_lam] using hmin hlam_nonneg ψ⟩
  rw [heig n, hsplit, hlast, mul_zero, zero_mul, add_zero, hsum_lam]; simp_rw [hlam1, hlam2]
  congr 4; exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma fock_cos_nat (N : ℕ) {J : ℝ} (hJ0 : J ≠ 0) (k₂ : ℕ → ℝ)
    (hk_mem : ∀ j, 1 ≤ j → j ≤ (N + 1) / 2 → k₂ j ∈ Set.Ioo 0 (Real.pi / 2))
    (hk_mono : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ (N + 1) / 2 → k₂ j₁ < k₂ j₂)
    (heig₂ : ∀ j, 1 ≤ j → j ≤ (N + 1) / 2 →
      boundaryDefectMatrix (N + 1) J *ᵥ coupledModeVec N J (k₂ j) =
        (2 * Real.cos (k₂ j)) • coupledModeVec N J (k₂ j)) :
    ∃ Φ : OrthonormalBasis (Fin (N + 1) → Bool) ℂ (QubitSpace (N + 1)),
      (∀ n : Fin (N + 1) → Bool, spinHamiltonian N J (Φ n) =
        (((∑ j : Fin (N / 2), 4 * Real.cos (uncoupledMomentum N (j.1 + 1)) *
            (if n ⟨j.1, by omega⟩ then 1 else 0)) +
          (∑ j : Fin ((N + 1) / 2), 4 * Real.cos (k₂ (j.1 + 1)) *
            (if n ⟨N / 2 + j.1, by omega⟩ then 1 else 0)) -
          (2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
            2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (k₂ j)) : ℝ) : ℂ) • Φ n) ∧
      (∀ ψ : QubitSpace (N + 1),
        -(2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
          2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (k₂ j)) * ‖ψ‖ ^ 2 ≤
          (⟪ψ, spinHamiltonian N J ψ⟫_ℂ).re) := by
  let σ₂ : Fin ((N + 1) / 2) → ℝ := fun k ↦ 2 * Real.cos (k₂ (k.1 + 1))
  obtain ⟨Φ, heig, hmin⟩ := fock_eigs_nat N J σ₂ (fun k ↦ coupledModeVec N J (k₂ (k.1 + 1)))
    (fun k ↦ have := k.isLt; coupledModeVec_ne_zero (by omega) hJ0 (hk_mem _ (by omega) k.isLt).1
      ((hk_mem _ (by omega) k.isLt).2.trans (by linarith [Real.pi_pos])))
    (fun k ↦ mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo
      ⟨(hk_mem _ (by omega) k.isLt).1.trans' (by linarith [Real.pi_pos]),
        (hk_mem _ (by omega) k.isLt).2⟩))
    (cos_inj (fun _ hj ↦ hk_mem _ (by omega) hj)
      fun _ _ _ h2 ↦ hk_mono _ _ (by omega) (by omega) h2)
    (fun k ↦ heig₂ (k.1 + 1) (by omega) k.isLt)
  have hsum2 : ∑ j : Fin ((N + 1) / 2), σ₂ j =
      2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (k₂ j) := by
    rw [← sum_succ_Icc, Finset.mul_sum]
  refine ⟨Φ, fun n ↦ ?_, fun ψ ↦ by simpa only [hsum2] using hmin ψ⟩
  rw [heig n, show (∑ j : Fin ((N + 1) / 2), 2 * σ₂ j * (if n ⟨N / 2 + j.1, by omega⟩ then 1
    else 0)) = ∑ j : Fin ((N + 1) / 2), 4 * Real.cos (k₂ (j.1 + 1)) *
      (if n ⟨N / 2 + j.1, by omega⟩ then 1 else 0) from
    Finset.sum_congr rfl fun _ _ ↦ by dsimp only [σ₂]; ring, hsum2]
/-- General many-body Fock-space diagonalization of `spinHamiltonian N J` for any `N, J`. -/
theorem spinHamiltonian_fock_spectrum_general (N : ℕ) (J : ℝ) :
    ∃ (lam : Fin (N + 1) → ℝ) (Φ : OrthonormalBasis (Fin (N + 1) → Bool) ℂ (QubitSpace (N + 1))),
      (∀ μ, 0 ≤ lam μ) ∧
      (∀ n : Fin (N + 1) → Bool, spinHamiltonian N J (Φ n) =
        (((∑ μ : Fin (N + 1), 2 * lam μ * (if n μ then 1 else 0)) -
          ∑ μ : Fin (N + 1), lam μ : ℝ) : ℂ) • Φ n) ∧
      (∀ ψ : QubitSpace (N + 1),
        -(∑ μ : Fin (N + 1), lam μ) * ‖ψ‖ ^ 2 ≤ (⟪ψ, spinHamiltonian N J ψ⟫_ℂ).re) := by
  obtain ⟨σ₁, u₁, v₁, hσ₁, hB₁⟩ := bipartite_svd (by omega : N / 2 ≤ (N + 1) / 2)
    (bipartiteMatrix (pathAdjacencyMatrix N))
  obtain ⟨σ₂, u₂, v₂, hσ₂, hB₂⟩ := bipartite_svd (by omega : (N + 1) / 2 ≤ (N + 2) / 2)
    (bipartiteMatrix (boundaryDefectMatrix (N + 1) J))
  obtain ⟨lam, Φ, hlam_eq, heig, hmin⟩ := fock_of_bipartite N J σ₁ u₁ v₁ hB₁ σ₂ u₂ v₂ hB₂
  have hlam (μ) : 0 ≤ lam μ := by
    rw [hlam_eq μ]; split_ifs <;> first | exact hσ₁ _ | exact hσ₂ _ | exact le_rfl
  exact ⟨lam, Φ, hlam, heig, hmin hlam⟩
/-- Complete many-body Fock-space spectrum of `spinHamiltonian N J` in the Kondo regime
$0 < J < \sqrt{2}$ for arbitrary bulk chain length $N$. -/
theorem spinHamiltonian_fock_spectrum_subcritical_nat (N : ℕ) {J : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) :
    ∃ Φ : OrthonormalBasis (Fin (N + 1) → Bool) ℂ (QubitSpace (N + 1)),
      (∀ n : Fin (N + 1) → Bool, spinHamiltonian N J (Φ n) =
        (((∑ j : Fin (N / 2), 4 * Real.cos (uncoupledMomentum N (j.1 + 1)) *
            (if n ⟨j.1, by omega⟩ then 1 else 0)) +
          (∑ j : Fin ((N + 1) / 2), 4 * Real.cos (quantizedMomentum J N (j.1 + 1)) *
            (if n ⟨N / 2 + j.1, by omega⟩ then 1 else 0)) -
          (2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
            2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (quantizedMomentum J N j)) : ℝ) : ℂ) •
          Φ n) ∧
      (∀ ψ : QubitSpace (N + 1),
        -(2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
          2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (quantizedMomentum J N j)) * ‖ψ‖ ^ 2 ≤
          (⟪ψ, spinHamiltonian N J ψ⟫_ℂ).re) :=
  fock_cos_nat N hJ0.ne' (quantizedMomentum J N)
    (fun _ hj1 hjN ↦ (quantizedMomentum_spec hJ0 hJ2 hj1 (by omega)).1)
    (fun _ _ hj1 hj12 hj2 ↦ quantizedMomentum_strictMono hJ0 hJ2 N hj1 hj12 (by omega))
    (fun _ hj1 hjN ↦ boundaryDefectMatrix_mulVec_quantized hJ0 hJ2 hj1 (by omega))
/-- Complete many-body Fock-space spectrum of `spinHamiltonian (2 * M) J` in the Kondo regime
$0 < J < \sqrt{2}$ on an even bulk chain $N = 2M$. -/
theorem spinHamiltonian_fock_spectrum_subcritical (M : ℕ) {J : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) :
    ∃ Φ : OrthonormalBasis (Fin (2 * M + 1) → Bool) ℂ (QubitSpace (2 * M + 1)),
      (∀ n : Fin (2 * M + 1) → Bool, spinHamiltonian (2 * M) J (Φ n) =
        (((∑ j : Fin M, 4 * Real.cos (uncoupledMomentum (2 * M) (j.1 + 1)) *
            (if n ⟨j.1, by omega⟩ then 1 else 0)) +
          (∑ j : Fin M, 4 * Real.cos (quantizedMomentum J (2 * M) (j.1 + 1)) *
            (if n ⟨M + j.1, by omega⟩ then 1 else 0)) -
          (2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (uncoupledMomentum (2 * M) j) +
            2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (quantizedMomentum J (2 * M) j)) : ℝ) : ℂ) • Φ n) ∧
      (∀ ψ : QubitSpace (2 * M + 1),
        -(2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (uncoupledMomentum (2 * M) j) +
          2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (quantizedMomentum J (2 * M) j)) * ‖ψ‖ ^ 2 ≤
          (⟪ψ, spinHamiltonian (2 * M) J ψ⟫_ℂ).re) := by
  obtain ⟨Φ, heig, hmin⟩ := spinHamiltonian_fock_spectrum_subcritical_nat (2 * M) hJ0 hJ2
  have ⟨h1, h2⟩ : (2 * M) / 2 = M ∧ (2 * M + 1) / 2 = M := ⟨by omega, by omega⟩
  refine ⟨Φ, fun n ↦ ?_, fun ψ ↦ by simpa only [h1, h2] using hmin ψ⟩
  rw [heig n]; congr 2; simp only [h1, h2]; congr 1; congr 1
  exacts [Fintype.sum_equiv (Fin.castOrderIso h1).toEquiv _ _ fun _ ↦ rfl,
    Fintype.sum_equiv (Fin.castOrderIso h2).toEquiv _ _ fun _ ↦ by simp]
/-- Complete many-body Fock-space spectrum of `spinHamiltonian N (Real.sqrt 2)` at $J = \sqrt{2}$
for arbitrary bulk chain length $N$. -/
theorem spinHamiltonian_fock_spectrum_critical_nat (N : ℕ) :
    ∃ Φ : OrthonormalBasis (Fin (N + 1) → Bool) ℂ (QubitSpace (N + 1)),
      (∀ n : Fin (N + 1) → Bool, spinHamiltonian N (Real.sqrt 2) (Φ n) =
        (((∑ j : Fin (N / 2), 4 * Real.cos (uncoupledMomentum N (j.1 + 1)) *
            (if n ⟨j.1, by omega⟩ then 1 else 0)) +
          (∑ j : Fin ((N + 1) / 2), 4 * Real.cos (criticalMomentum N (j.1 + 1)) *
            (if n ⟨N / 2 + j.1, by omega⟩ then 1 else 0)) -
          (2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
            2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (criticalMomentum N j)) : ℝ) : ℂ) •
          Φ n) ∧
      (∀ ψ : QubitSpace (N + 1),
        -(2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
          2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (criticalMomentum N j)) * ‖ψ‖ ^ 2 ≤
          (⟪ψ, spinHamiltonian N (Real.sqrt 2) ψ⟫_ℂ).re) :=
  fock_cos_nat N (Real.sqrt_pos.mpr (by norm_num)).ne' (criticalMomentum N)
    (fun _ hj1 hjN ↦ criticalMomentum_mem_Ioo hj1 (by omega))
    (fun _ _ _ hj12 _ ↦ criticalMomentum_strictMono N hj12)
    (fun _ hj1 hjN ↦ boundaryDefectMatrix_mulVec_critical (by omega) hj1 (by omega))
/-- Complete many-body Fock-space spectrum of `spinHamiltonian (2 * M) J` at $J = \sqrt{2}$ on
$N = 2M$. -/
theorem spinHamiltonian_fock_spectrum_critical (M : ℕ) :
    ∃ Φ : OrthonormalBasis (Fin (2 * M + 1) → Bool) ℂ (QubitSpace (2 * M + 1)),
      (∀ n : Fin (2 * M + 1) → Bool, spinHamiltonian (2 * M) (Real.sqrt 2) (Φ n) =
        (((∑ j : Fin M, 4 * Real.cos (uncoupledMomentum (2 * M) (j.1 + 1)) *
            (if n ⟨j.1, by omega⟩ then 1 else 0)) +
          (∑ j : Fin M, 4 * Real.cos (criticalMomentum (2 * M) (j.1 + 1)) *
            (if n ⟨M + j.1, by omega⟩ then 1 else 0)) -
          (2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (uncoupledMomentum (2 * M) j) +
            2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (criticalMomentum (2 * M) j)) : ℝ) : ℂ) • Φ n) ∧
      (∀ ψ : QubitSpace (2 * M + 1),
        -(2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (uncoupledMomentum (2 * M) j) +
          2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (criticalMomentum (2 * M) j)) * ‖ψ‖ ^ 2 ≤
          (⟪ψ, spinHamiltonian (2 * M) (Real.sqrt 2) ψ⟫_ℂ).re) := by
  obtain ⟨Φ, heig, hmin⟩ := spinHamiltonian_fock_spectrum_critical_nat (2 * M)
  have ⟨h1, h2⟩ : (2 * M) / 2 = M ∧ (2 * M + 1) / 2 = M := ⟨by omega, by omega⟩
  refine ⟨Φ, fun n ↦ ?_, fun ψ ↦ by simpa only [h1, h2] using hmin ψ⟩
  rw [heig n]; congr 2; simp only [h1, h2]; congr 1; congr 1
  exacts [Fintype.sum_equiv (Fin.castOrderIso h1).toEquiv _ _ fun _ ↦ rfl,
    Fintype.sum_equiv (Fin.castOrderIso h2).toEquiv _ _ fun _ ↦ by simp]
/-- Complete many-body Fock-space spectrum of `spinHamiltonian N J` in the supercritical
bound-mode regime $J^2 > 2 + 2 / N$ for arbitrary $N \ge 1$. -/
theorem spinHamiltonian_fock_spectrum_supercritical_nat {N : ℕ} (hN : 1 ≤ N) {J : ℝ}
    (hJ : 2 + 2 / (N : ℝ) < J ^ 2) :
    ∃ Φ : OrthonormalBasis (Fin (N + 1) → Bool) ℂ (QubitSpace (N + 1)),
      (∀ n : Fin (N + 1) → Bool, spinHamiltonian N J (Φ n) =
        (((∑ j : Fin (N / 2), 4 * Real.cos (uncoupledMomentum N (j.1 + 1)) *
            (if n ⟨j.1, by omega⟩ then 1 else 0)) +
          (∑ j : Fin ((N + 1) / 2 - 1),
            4 * Real.cos (quantizedMomentumSupercritical J N (j.1 + 1)) *
              (if n ⟨N / 2 + j.1, by omega⟩ then 1 else 0)) +
          4 * Real.cosh (boundModeDecay J N) *
            (if n ⟨N - 1, by omega⟩ then 1 else 0) -
          (2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
            2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1),
              Real.cos (quantizedMomentumSupercritical J N j) +
            2 * Real.cosh (boundModeDecay J N)) : ℝ) : ℂ) • Φ n) ∧
      (∀ ψ : QubitSpace (N + 1),
        -(2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
          2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1),
            Real.cos (quantizedMomentumSupercritical J N j) +
          2 * Real.cosh (boundModeDecay J N)) * ‖ψ‖ ^ 2 ≤
          (⟪ψ, spinHamiltonian N J ψ⟫_ℂ).re) := by
  have hM : 1 ≤ (N + 1) / 2 := by omega
  have hJ2 := sq_gt_two hN hJ; have hJ0 : J ≠ 0 := fun h ↦ by subst h; norm_num at hJ2
  obtain ⟨ht_pos, ht_eq⟩ := boundModeDecay_spec hN hJ
  let kS := quantizedMomentumSupercritical J N; let t := boundModeDecay J N
  let σ₀ (k : ℕ) := if k < (N + 1) / 2 - 1 then 2 * Real.cos (kS (k + 1)) else 2 * Real.cosh t
  let w₀ (k : ℕ) := if k < (N + 1) / 2 - 1 then coupledModeVec N J (kS (k + 1))
    else boundModeVec N J t
  have hspec : ∀ k < (N + 1) / 2 - 1, kS (k + 1) ∈ Set.Ioo 0 (Real.pi / 2) := fun k hk ↦
    (quantizedMomentumSupercritical_spec hN hJ (by omega) (by omega)).1
  have hcos_inj := cos_inj hspec fun _ _ _ _ ↦
    quantizedMomentumSupercritical_strictMono hN hJ (by omega) (by omega) (by omega)
  obtain ⟨Φ, heig, hmin⟩ := fock_eigs_nat N J (fun k ↦ σ₀ k.1) (fun k ↦ w₀ k.1)
    (fun k ↦ by
      dsimp only [w₀]; split_ifs with hk
      · exact coupledModeVec_ne_zero hN hJ0 (hspec k.1 hk).1
          ((hspec k.1 hk).2.trans (by linarith [Real.pi_pos]))
      · exact boundModeVec_ne_zero hN J ht_pos)
    (fun k ↦ by
      dsimp only [σ₀]; split_ifs with hk
      · exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo
          ⟨(hspec k.1 hk).1.trans' (by linarith [Real.pi_pos]), (hspec k.1 hk).2⟩)
      · exact lt_trans (by norm_num) (two_lt_two_mul_cosh ht_pos))
    (fun k₁ k₂ h ↦ by
      have hlt (j) : 2 * Real.cos (kS (j + 1)) < 2 * Real.cosh t :=
        lt_of_le_of_lt (le_abs_self _) (abs_two_mul_cos_lt_two_mul_cosh ht_pos _)
      dsimp only [σ₀] at h; split_ifs at h with hk1 hk2 hk2
      · exact Fin.ext (congrArg (Fin.val : Fin ((N + 1) / 2 - 1) → ℕ)
          (hcos_inj h : (⟨k₁.1, hk1⟩ : Fin ((N + 1) / 2 - 1)) = ⟨k₂.1, hk2⟩))
      exacts [absurd h (hlt k₁.1).ne, absurd h.symm (hlt k₂.1).ne,
        Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega)])
    (fun k ↦ by dsimp only [w₀, σ₀]; split_ifs; exacts [
      boundaryDefectMatrix_mulVec_quantizedSupercritical hN hJ (by omega) (by omega),
      boundaryDefectMatrix_mulVec_boundMode hN hJ0 ht_eq])
  have hsum2 : ∑ j : Fin ((N + 1) / 2), σ₀ j.1 = 2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1),
      Real.cos (kS j) + 2 * Real.cosh t := by
    rw [sum_split_last hM (fun j : Fin ((N + 1) / 2) ↦ σ₀ j.1), ← sum_succ_Icc, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by dsimp only [σ₀]; rw
      [ite_eq_left_iff.mpr (absurd j.isLt)])
      (by dsimp only [σ₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)])
  refine ⟨Φ, fun n ↦ ?_, fun ψ ↦ by simpa only [hsum2, add_assoc] using hmin ψ⟩
  have hex2 : (∑ j : Fin ((N + 1) / 2), 2 * σ₀ j.1 * (if n ⟨N / 2 + j.1, by omega⟩ then 1 else 0)) =
      (∑ j : Fin ((N + 1) / 2 - 1), 4 * Real.cos (kS (j.1 + 1)) * (if n ⟨N / 2 + j.1, by omega⟩
        then 1 else 0)) + 4 * Real.cosh t * (if n ⟨N - 1, by omega⟩ then 1 else 0) := by
    rw [sum_split_last hM (fun j : Fin ((N + 1) / 2) ↦
      2 * σ₀ j.1 * (if n ⟨N / 2 + j.1, by omega⟩ then 1 else 0))]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [σ₀]; rw [ite_eq_left_iff.mpr (absurd j.isLt)]; ring)
      (by dsimp only [σ₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        show (⟨N / 2 + ((N + 1) / 2 - 1), by omega⟩ : Fin (N + 1)) = ⟨N - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]; ring)
  rw [heig n, hex2, hsum2]; congr 1; congr 1; ring
/-- Complete many-body Fock-space spectrum of `spinHamiltonian (2 * M) J` in the supercritical
bound-mode regime $J^2 > 2 + 2 / (2M)$ on $N = 2M \ge 2$. -/
theorem spinHamiltonian_fock_spectrum_supercritical {M : ℕ} (hM : 1 ≤ M) {J : ℝ}
    (hJ : 2 + 2 / ((2 * M : ℕ) : ℝ) < J ^ 2) :
    ∃ Φ : OrthonormalBasis (Fin (2 * M + 1) → Bool) ℂ (QubitSpace (2 * M + 1)),
      (∀ n : Fin (2 * M + 1) → Bool, spinHamiltonian (2 * M) J (Φ n) =
        (((∑ j : Fin M, 4 * Real.cos (uncoupledMomentum (2 * M) (j.1 + 1)) *
            (if n ⟨j.1, by omega⟩ then 1 else 0)) +
          (∑ j : Fin (M - 1), 4 * Real.cos (quantizedMomentumSupercritical J (2 * M) (j.1 + 1)) *
            (if n ⟨M + j.1, by omega⟩ then 1 else 0)) +
          4 * Real.cosh (boundModeDecay J (2 * M)) *
            (if n ⟨2 * M - 1, by omega⟩ then 1 else 0) -
          (2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (uncoupledMomentum (2 * M) j) +
            2 * ∑ j ∈ Finset.Icc 1 (M - 1), Real.cos (quantizedMomentumSupercritical J (2 * M) j) +
            2 * Real.cosh (boundModeDecay J (2 * M))) : ℝ) : ℂ) • Φ n) ∧
      (∀ ψ : QubitSpace (2 * M + 1),
        -(2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (uncoupledMomentum (2 * M) j) +
          2 * ∑ j ∈ Finset.Icc 1 (M - 1), Real.cos (quantizedMomentumSupercritical J (2 * M) j) +
          2 * Real.cosh (boundModeDecay J (2 * M))) * ‖ψ‖ ^ 2 ≤
          (⟪ψ, spinHamiltonian (2 * M) J ψ⟫_ℂ).re) := by
  obtain ⟨Φ, heig, hmin⟩ := spinHamiltonian_fock_spectrum_supercritical_nat (by omega : 1 ≤ 2 * M)
    (by simpa using hJ)
  have ⟨h1, h2⟩ : (2 * M) / 2 = M ∧ (2 * M + 1) / 2 - 1 = M - 1 := ⟨by omega, by omega⟩
  refine ⟨Φ, fun n ↦ ?_, fun ψ ↦ by simpa only [h1, h2] using hmin ψ⟩
  rw [heig n]; congr 2; simp only [h1, h2]; congr 1; congr 1; congr 1
  exacts [Fintype.sum_equiv (Fin.castOrderIso h1).toEquiv _ _ fun _ ↦ rfl,
    Fintype.sum_equiv (Fin.castOrderIso h2).toEquiv _ _ fun _ ↦ by simp]
/-- Exact finite-size ground-state energy $E_0(J, N)$ of the $N$-site bulk boundary-defect chain. -/
def discreteGroundStateEnergyN (J : ℝ) (N : ℕ) : ℝ :=
  if 0 < J ∧ J < Real.sqrt 2 then -(2 * ∑ j ∈ Finset.Icc 1 (N / 2),
      Real.cos (uncoupledMomentum N j) +
    2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (quantizedMomentum J N j))
  else if J = Real.sqrt 2 then -(2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
    2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (criticalMomentum N j))
  else if 1 ≤ N ∧ 0 < J ∧ 2 + 2 / (N : ℝ) < J ^ 2 then
    -(2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
      2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1), Real.cos (quantizedMomentumSupercritical J N j) +
      2 * Real.cosh (boundModeDecay J N))
  else 0
/-- Definitional expansion of `discreteGroundStateEnergyN`. -/
lemma discreteGroundStateEnergyN_def (J : ℝ) (N : ℕ) : discreteGroundStateEnergyN J N =
    if 0 < J ∧ J < Real.sqrt 2 then -(2 * ∑ j ∈ Finset.Icc 1 (N / 2),
        Real.cos (uncoupledMomentum N j) +
      2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (quantizedMomentum J N j))
    else if J = Real.sqrt 2 then -(2 * ∑ j ∈ Finset.Icc 1 (N / 2),
        Real.cos (uncoupledMomentum N j) +
      2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), Real.cos (criticalMomentum N j))
    else if 1 ≤ N ∧ 0 < J ∧ 2 + 2 / (N : ℝ) < J ^ 2 then
      -(2 * ∑ j ∈ Finset.Icc 1 (N / 2), Real.cos (uncoupledMomentum N j) +
        2 * ∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1), Real.cos (quantizedMomentumSupercritical J N j) +
        2 * Real.cosh (boundModeDecay J N)) else 0 := by rfl
/-- Exact finite-size ground-state energy $E_0(J, M)$ of the $N = 2M$ boundary-defect chain. -/
def discreteGroundStateEnergy (J : ℝ) (M : ℕ) : ℝ := discreteGroundStateEnergyN J (2 * M)
/-- Consistency identity `discreteGroundStateEnergyN J (2 * M) = discreteGroundStateEnergy J M`. -/
@[simp] lemma discreteGroundStateEnergyN_two_mul (J : ℝ) (M : ℕ) :
    discreteGroundStateEnergyN J (2 * M) = discreteGroundStateEnergy J M := by rfl
/-- Definitional expansion of `discreteGroundStateEnergy`. -/
lemma discreteGroundStateEnergy_def (J : ℝ) (M : ℕ) : discreteGroundStateEnergy J M =
    if 0 < J ∧ J < Real.sqrt 2 then -(2 * ∑ j ∈ Finset.Icc 1 M,
        Real.cos (uncoupledMomentum (2 * M) j) +
      2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (quantizedMomentum J (2 * M) j))
    else if J = Real.sqrt 2 then -(2 * ∑ j ∈ Finset.Icc 1 M,
        Real.cos (uncoupledMomentum (2 * M) j) +
      2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (criticalMomentum (2 * M) j))
    else if 1 ≤ M ∧ 0 < J ∧ 2 + 2 / ((2 * M : ℕ) : ℝ) < J ^ 2 then
      -(2 * ∑ j ∈ Finset.Icc 1 M, Real.cos (uncoupledMomentum (2 * M) j) +
        2 * ∑ j ∈ Finset.Icc 1 (M - 1), Real.cos (quantizedMomentumSupercritical J (2 * M) j) +
        2 * Real.cosh (boundModeDecay J (2 * M))) else 0 := by
  simp only [discreteGroundStateEnergy, discreteGroundStateEnergyN_def,
    show (2 * M) / 2 = M by omega, show (2 * M + 1) / 2 = M by omega,
    show (1 ≤ 2 * M) ↔ (1 ≤ M) by omega, Nat.cast_mul, Nat.cast_ofNat]
/-- Sharp lowest-eigenvalue optimality of `discreteGroundStateEnergyN J N` across all three
regimes for arbitrary chain length $N$. -/
theorem discreteGroundStateEnergyN_isLowestEigenvalue {J : ℝ} {N : ℕ}
    (hreg : (0 < J ∧ J < Real.sqrt 2) ∨ J = Real.sqrt 2 ∨
      (1 ≤ N ∧ 0 < J ∧ 2 + 2 / (N : ℝ) < J ^ 2)) :
    (∀ ψ : QubitSpace (N + 1),
      discreteGroundStateEnergyN J N * ‖ψ‖ ^ 2 ≤ (⟪ψ, spinHamiltonian N J ψ⟫_ℂ).re) ∧
      ∃ ψ₀ : QubitSpace (N + 1), ‖ψ₀‖ = 1 ∧
        spinHamiltonian N J ψ₀ = (discreteGroundStateEnergyN J N : ℂ) • ψ₀ := by
  rcases hreg with ⟨hJ0, hJ2⟩ | rfl | ⟨hN, hJ0, hJ⟩
  · obtain ⟨Φ, heig, hmin⟩ := spinHamiltonian_fock_spectrum_subcritical_nat N hJ0 hJ2
    rw [discreteGroundStateEnergyN_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hJ0, hJ2⟩ h]
    exact ⟨hmin, Φ fun _ ↦ false, Φ.orthonormal.1 _, by simpa using heig fun _ ↦ false⟩
  · obtain ⟨Φ, heig, hmin⟩ := spinHamiltonian_fock_spectrum_critical_nat N
    rw [discreteGroundStateEnergyN_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (lt_irrefl _),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact ⟨hmin, Φ fun _ ↦ false, Φ.orthonormal.1 _, by simpa using heig fun _ ↦ false⟩
  · have hJ2 : Real.sqrt 2 < J :=
      (Real.sqrt_sq hJ0.le) ▸ Real.sqrt_lt_sqrt (by norm_num) (sq_gt_two hN hJ)
    obtain ⟨Φ, heig, hmin⟩ := spinHamiltonian_fock_spectrum_supercritical_nat hN hJ
    rw [discreteGroundStateEnergyN_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (by linarith)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hN, hJ0, hJ⟩ h)]
    exact ⟨hmin, Φ fun _ ↦ false, Φ.orthonormal.1 _, by simpa using heig fun _ ↦ false⟩
/-- Sharp lowest-eigenvalue optimality of `discreteGroundStateEnergy J M` across all three
regimes. -/
theorem discreteGroundStateEnergy_isLowestEigenvalue {J : ℝ} {M : ℕ}
    (hreg : (0 < J ∧ J < Real.sqrt 2) ∨ J = Real.sqrt 2 ∨
      (1 ≤ M ∧ 0 < J ∧ 2 + 2 / ((2 * M : ℕ) : ℝ) < J ^ 2)) :
    (∀ ψ : QubitSpace (2 * M + 1),
      discreteGroundStateEnergy J M * ‖ψ‖ ^ 2 ≤ (⟪ψ, spinHamiltonian (2 * M) J ψ⟫_ℂ).re) ∧
      ∃ ψ₀ : QubitSpace (2 * M + 1), ‖ψ₀‖ = 1 ∧
        spinHamiltonian (2 * M) J ψ₀ = (discreteGroundStateEnergy J M : ℂ) • ψ₀ :=
  discreteGroundStateEnergyN_isLowestEigenvalue (hreg.imp_right fun h ↦ h.imp_right fun ⟨hM, h⟩ ↦
    ⟨by omega, by simpa using h⟩)
end
end Papers.arxiv_2501_16415
