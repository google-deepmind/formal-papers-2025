module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, Joonwoo Bae, "Quantum Advantage in Locally Differentially Private Hypothesis Testing",
   arXiv:2501.10152 (v1), https://arxiv.org/abs/2501.10152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10152.Preliminaries

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Chernoff Information, Relative Entropy, Privacy Bounds, and Data-Processing Inequalities

Definitions and properties of quantum and classical Chernoff information and relative entropy,
diagonal embeddings, privacy-induced upper bounds under Loewner or likelihood-ratio domination, and
classical data-processing inequalities under row-stochastic post-processing, corresponding to
Section II.C of Nam, Park, Lee, and Bae (`arXiv:2501.10152v4`).

## Main declarations

- `Papers.arxiv_2501_10152.matRpow`, `Papers.arxiv_2501_10152.quantumChernoff`,
  `Papers.arxiv_2501_10152.classicalChernoff`, `Papers.arxiv_2501_10152.classicalRelEnt`:
  matrix real power, quantum and classical Chernoff information, and classical relative entropy.
- `Papers.arxiv_2501_10152.quantumChernoff_diagState`,
  `Papers.arxiv_2501_10152.relativeEntropy_diagState`: agreement between quantum and classical
  divergences on diagonal states.
- `Papers.arxiv_2501_10152.quantumChernoff_le_of_loewner`,
  `Papers.arxiv_2501_10152.relativeEntropy_toReal_le_of_loewner`,
  `Papers.arxiv_2501_10152.classicalChernoff_le_of_ratio`,
  `Papers.arxiv_2501_10152.classicalRelEnt_le_of_ratio`: `ε` upper bounds under `ε`-QLDP /
  `ε`-LDP domination.
- `Papers.arxiv_2501_10152.classicalChernoff_mul_le`,
  `Papers.arxiv_2501_10152.classicalRelEnt_mul_le`: classical data-processing inequalities.

## Source correspondence

- `draft.tex`, Section `\label{sec:preliminaries}`, Subsection
  `Hypothesis testing` (`arXiv:2501.10152v4`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2501_10152

section DivergencesAndDPI

/-- Matrix real power `ρ^s` via Hermitian continuous functional calculus `cfc (· ^ s) ρ`. -/
def matRpow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  cfc (fun t : ℝ ↦ t ^ s) ρ

/-- Definitional unfolding of `matRpow`. -/
theorem matRpow_def {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    matRpow ρ s = cfc (fun t : ℝ ↦ t ^ s) ρ := rfl

/-- Quantum Chernoff information `C(ρ, σ) = -log inf_{s ∈ [0, 1]} Tr(ρ^s σ^{1-s})`. -/
def quantumChernoff {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  -Real.log (sInf ((fun s : ℝ ↦
    RCLike.re (matRpow ρ s * matRpow σ (1 - s)).trace) '' Icc 0 1))

/-- Definitional unfolding of `quantumChernoff`. -/
theorem quantumChernoff_def {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) :
    quantumChernoff ρ σ = -Real.log (sInf ((fun s : ℝ ↦
      RCLike.re (matRpow ρ s * matRpow σ (1 - s)).trace) '' Icc 0 1)) := rfl

/-- Classical Chernoff information `C(p, r) = -log inf_{s ∈ [0, 1]} ∑_y p_y^s r_y^{1-s}`. -/
def classicalChernoff {b : ℕ} (p r : Fin b → ℝ) : ℝ :=
  -Real.log (sInf ((fun s : ℝ ↦ ∑ y : Fin b, p y ^ s * r y ^ (1 - s)) '' Icc 0 1))

/-- Definitional unfolding of `classicalChernoff`. -/
theorem classicalChernoff_def {b : ℕ} (p r : Fin b → ℝ) :
    classicalChernoff p r =
      -Real.log (sInf ((fun s : ℝ ↦ ∑ y : Fin b, p y ^ s * r y ^ (1 - s)) '' Icc 0 1)) := rfl

/-- Classical Kullback–Leibler relative entropy `D(p ‖ r) = ∑_y p_y log(p_y / r_y)`. -/
def classicalRelEnt {b : ℕ} (p r : Fin b → ℝ) : ℝ :=
  ∑ y : Fin b, p y * Real.log (p y / r y)

/-- Definitional unfolding of `classicalRelEnt`. -/
theorem classicalRelEnt_def {b : ℕ} (p r : Fin b → ℝ) :
    classicalRelEnt p r = ∑ y : Fin b, p y * Real.log (p y / r y) := rfl

/-- `matRpow` on a real diagonal matrix applies `(· ^ s)` entrywise. -/
theorem matRpow_diagonal_ofReal {d : ℕ} (p : Fin d → ℝ) (s : ℝ) :
    matRpow (Matrix.diagonal fun y ↦ (p y : ℂ)) s =
      Matrix.diagonal fun y ↦ ((p y ^ s : ℝ) : ℂ) :=
  cfc_diagonal_ofReal p (fun t : ℝ ↦ t ^ s)

/-- Quantum Chernoff information on diagonal states equals classical Chernoff information. -/
theorem quantumChernoff_diagState {b : ℕ} (p r : Fin b → ℝ) :
    quantumChernoff (diagState p) (diagState r) = classicalChernoff p r := by
  rw [quantumChernoff_def, classicalChernoff_def]
  congr 3
  refine Set.image_congr fun s _ ↦ ?_
  simp only [diagState_def, matRpow_diagonal_ofReal, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, RCLike.re_eq_complex_re,
    Complex.ofReal_re]

/-- Umegaki relative entropy on diagonal states equals `classicalRelEnt` under support
domination. -/
theorem relativeEntropy_diagState {b : ℕ} {p r : Fin b → ℝ}
    (hp : ∀ y, 0 ≤ p y) (hr : ∀ y, 0 ≤ r y) (hsupp : ∀ y, r y = 0 → p y = 0) :
    Matrix.relativeEntropy (diagState p) (diagState r) = (classicalRelEnt p r : EReal) := by
  have hker : LinearMap.ker (diagState r).mulVecLin ≤ LinearMap.ker (diagState p).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    ext y
    have hvy : (r y : ℂ) * v y = 0 := by
      simpa [diagState_def, Matrix.mulVec_diagonal] using congrFun hv y
    rcases mul_eq_zero.mp hvy with hry | hvy0
    · have hry0 : r y = 0 := Complex.ofReal_eq_zero.mp hry
      simp [diagState_def, Matrix.mulVec_diagonal, hsupp y hry0]
    · simp [diagState_def, Matrix.mulVec_diagonal, hvy0]
  rw [Matrix.relativeEntropy_of_ker_le hker]
  congr 1
  simp only [diagState_def, cfc_diagonal_ofReal, Matrix.diagonal_sub,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, RCLike.re_eq_complex_re, Complex.ofReal_re,
    classicalRelEnt_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases (hp y).eq_or_lt with hpy0 | hpy_pos
  · simp [← hpy0]
  · have hry_pos : 0 < r y := (hr y).lt_of_ne fun h ↦ hpy_pos.ne' (hsupp y h.symm)
    rw [Real.log_div hpy_pos.ne' hry_pos.ne']

private lemma weighted_rpow_le {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    a ^ s * b ^ (1 - s) ≤ s * a + (1 - s) * b := by
  rcases hs0.eq_or_lt with rfl | hs_pos
  · simp
  rcases hs1.eq_or_lt with rfl | hs_lt
  · simp
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [Real.zero_rpow hs_pos.ne', zero_mul, mul_zero, zero_add]
    exact mul_nonneg h1s_pos.le hb
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [Real.zero_rpow h1s_pos.ne', mul_zero, mul_zero, add_zero]
    exact mul_nonneg hs_pos.le ha_pos.le
  set c : ℝ := s * a + (1 - s) * b
  have hc_pos : 0 < c := by positivity
  have hloga := Real.log_le_sub_one_of_pos (div_pos ha_pos hc_pos)
  have hlogb := Real.log_le_sub_one_of_pos (div_pos hb_pos hc_pos)
  have hcomb : s * Real.log (a / c) + (1 - s) * Real.log (b / c) ≤ 0 := by
    calc s * Real.log (a / c) + (1 - s) * Real.log (b / c)
        ≤ s * (a / c - 1) + (1 - s) * (b / c - 1) := by nlinarith
      _ = (s * a + (1 - s) * b) / c - 1 := by ring
      _ = 0 := by simp [c, div_self hc_pos.ne']
  have hexp : Real.exp (s * Real.log (a / c) + (1 - s) * Real.log (b / c)) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr hcomb
  rw [Real.exp_add, mul_comm s, mul_comm (1 - s),
    ← Real.rpow_def_of_pos (div_pos ha_pos hc_pos),
    ← Real.rpow_def_of_pos (div_pos hb_pos hc_pos), Real.div_rpow ha_pos.le hc_pos.le,
    Real.div_rpow hb_pos.le hc_pos.le, div_mul_div_comm,
    ← Real.rpow_add hc_pos, add_sub_cancel, Real.rpow_one, div_le_one hc_pos] at hexp
  exact hexp

/-- For density matrices `ρ, σ` and `s ∈ [0, 1]`, `0 ≤ Re Tr(ρ^s σ^{1-s}) ≤ 1`. -/
theorem re_trace_matRpow_mem_Icc {d : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {s : ℝ} (hs : s ∈ Icc 0 1) :
    RCLike.re (matRpow ρ s * matRpow σ (1 - s)).trace ∈ Icc 0 1 := by
  classical
  rw [matRpow_def, matRpow_def,
    Matrix.IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian]
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hρ.posSemidef.eigenvalues_nonneg i) _)
      (Real.rpow_nonneg (hσ.posSemidef.eigenvalues_nonneg j) _)) (sq_nonneg _)
  · calc ∑ i : Fin d, ∑ j : Fin d,
          hρ.isHermitian.eigenvalues i ^ s * hσ.isHermitian.eigenvalues j ^ (1 - s) *
            ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d,
            (s * hρ.isHermitian.eigenvalues i + (1 - s) * hσ.isHermitian.eigenvalues j) *
              ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (weighted_rpow_le (hρ.posSemidef.eigenvalues_nonneg i)
              (hσ.posSemidef.eigenvalues_nonneg j) hs.1 hs.2) (sq_nonneg _)
      _ = s * (∑ i : Fin d, hρ.isHermitian.eigenvalues i *
              ∑ j : Fin d, ‖⟪hρ.isHermitian.eigenvectorBasis i,
                hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2) +
            (1 - s) * (∑ j : Fin d, hσ.isHermitian.eigenvalues j *
              ∑ i : Fin d, ‖⟪hρ.isHermitian.eigenvectorBasis i,
                hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2) := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = s * RCLike.re ρ.trace + (1 - s) * RCLike.re σ.trace := by
          have hwL : ∀ i, ∑ j : Fin d,
              ‖⟪hρ.isHermitian.eigenvectorBasis i,
                hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 1 := by
            intro i
            rw [OrthonormalBasis.sum_sq_norm_inner_left,
              hρ.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
          have hwR : ∀ j, ∑ i : Fin d,
              ‖⟪hρ.isHermitian.eigenvectorBasis i,
                hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 1 := by
            intro j
            rw [OrthonormalBasis.sum_sq_norm_inner_right,
              hσ.isHermitian.eigenvectorBasis.orthonormal.1 j, one_pow]
          rw [hρ.isHermitian.trace_eq_sum_eigenvalues, hσ.isHermitian.trace_eq_sum_eigenvalues]
          simp only [hwL, hwR, mul_one, map_sum, RCLike.ofReal_re]
      _ = 1 := by rw [hρ.re_trace, hσ.re_trace]; ring

/-- Nonnegativity of `quantumChernoff` for density matrices. -/
theorem quantumChernoff_nonneg {d : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : 0 ≤ quantumChernoff ρ σ := by
  rw [quantumChernoff_def, Left.nonneg_neg_iff]
  set S : Set ℝ := (fun s : ℝ ↦ RCLike.re (matRpow ρ s * matRpow σ (1 - s)).trace) '' Icc 0 1
  have hne : S.Nonempty := ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd : BddBelow S :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (re_trace_matRpow_mem_Icc hρ hσ hs).1⟩
  have h0 : 0 ≤ sInf S := le_csInf hne fun _ ⟨s, hs, h⟩ ↦ h ▸ (re_trace_matRpow_mem_Icc hρ hσ hs).1
  have h1 : sInf S ≤ 1 := (csInf_le hbdd ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩).trans
    (re_trace_matRpow_mem_Icc hρ hσ ⟨by norm_num, by norm_num⟩).2
  exact Real.log_nonpos h0 h1

/-- Evaluation of `quantumChernoff` when a minimizer `c ∈ [0, 1]` is known. -/
theorem quantumChernoff_eq_neg_log_of_min {d : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {c : ℝ} (hc : c ∈ Icc 0 1)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1,
      RCLike.re (matRpow ρ c * matRpow σ (1 - c)).trace ≤
        RCLike.re (matRpow ρ s * matRpow σ (1 - s)).trace) :
    quantumChernoff ρ σ = -Real.log (RCLike.re (matRpow ρ c * matRpow σ (1 - c)).trace) := by
  rw [quantumChernoff_def]
  congr 2
  set S : Set ℝ := (fun s : ℝ ↦ RCLike.re (matRpow ρ s * matRpow σ (1 - s)).trace) '' Icc 0 1
  have hne : S.Nonempty := ⟨_, ⟨c, hc, rfl⟩⟩
  have hbdd : BddBelow S :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (re_trace_matRpow_mem_Icc hρ hσ hs).1⟩
  exact le_antisymm (csInf_le hbdd ⟨c, hc, rfl⟩) (le_csInf hne fun _ ⟨s, hs, h⟩ ↦ h ▸ hmin s hs)

/-- Evaluation of `classicalChernoff` when a minimizer `c ∈ [0, 1]` is known. -/
theorem classicalChernoff_eq_neg_log_of_min {b : ℕ} {p r : Fin b → ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hr0 : ∀ y, 0 ≤ r y) (hr1 : ∑ y, r y = 1)
    {c : ℝ} (hc : c ∈ Icc 0 1)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1,
      ∑ y, p y ^ c * r y ^ (1 - c) ≤ ∑ y, p y ^ s * r y ^ (1 - s)) :
    classicalChernoff p r = -Real.log (∑ y, p y ^ c * r y ^ (1 - c)) := by
  have hdp : (diagState p).IsDensityMatrix := (isDensityMatrix_diagState_iff p).mpr ⟨hp0, hp1⟩
  have hdr : (diagState r).IsDensityMatrix := (isDensityMatrix_diagState_iff r).mpr ⟨hr0, hr1⟩
  have heq : ∀ s : ℝ, RCLike.re (matRpow (diagState p) s * matRpow (diagState r) (1 - s)).trace =
      ∑ y, p y ^ s * r y ^ (1 - s) := fun s ↦ by
    simp only [diagState_def, matRpow_diagonal_ofReal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, RCLike.re_eq_complex_re,
      Complex.ofReal_re]
  rw [← quantumChernoff_diagState, quantumChernoff_eq_neg_log_of_min hdp hdr hc]
  · rw [heq]
  · intro s hs; rw [heq, heq]; exact hmin s hs

/-- Nonnegativity of `classicalChernoff` for probability vectors. -/
theorem classicalChernoff_nonneg {b : ℕ} {p r : Fin b → ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hr0 : ∀ y, 0 ≤ r y) (hr1 : ∑ y, r y = 1) :
    0 ≤ classicalChernoff p r := by
  have hdp : (diagState p).IsDensityMatrix := (isDensityMatrix_diagState_iff p).mpr ⟨hp0, hp1⟩
  have hdr : (diagState r).IsDensityMatrix := (isDensityMatrix_diagState_iff r).mpr ⟨hr0, hr1⟩
  rw [← quantumChernoff_diagState]
  exact quantumChernoff_nonneg hdp hdr

/-- Under Loewner domination `ρ ≤ e^ε σ`, Umegaki relative entropy is finite and `≤ ε`. -/
theorem relativeEntropy_toReal_le_of_loewner {d : ℕ} {ε : ℝ} {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hloew : ((Real.exp ε : ℂ) • σ - ρ).PosSemidef) :
    Matrix.relativeEntropy ρ σ ≠ ⊤ ∧ (Matrix.relativeEntropy ρ σ).toReal ≤ ε := by
  classical
  have heps_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hker : LinearMap.ker ((Real.exp ε : ℂ) • σ).mulVecLin ≤ LinearMap.ker ρ.mulVecLin :=
    fun v hv ↦ hρ.posSemidef.mulVec_eq_zero_of_posSemidef_sub hloew hv
  have hker_σ : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    intro v hv
    refine hker ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.smul_mulVec, hv, smul_zero]
  refine ⟨by simp [Matrix.relativeEntropy_eq_top_iff, hker_σ], ?_⟩
  rw [Matrix.relativeEntropy_of_ker_le hker_σ, EReal.toReal_coe]
  have hmon := hρ.posSemidef.re_trace_mul_cfc_log_le hloew
  have hscale : RCLike.re (ρ * cfc Real.log ((Real.exp ε : ℂ) • σ)).trace =
      ε + RCLike.re (ρ * cfc Real.log σ).trace := by
    let W : Matrix (Fin d) (Fin d) ℂ :=
      (hσ.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    have hW : Wᴴ * W = 1 := Unitary.coe_star_mul_self _
    have hW' : W * Wᴴ = 1 := Unitary.coe_mul_star_self _
    have hσ_eq : σ = W * Matrix.diagonal (fun j ↦ (hσ.isHermitian.eigenvalues j : ℂ)) * Wᴴ := by
      simpa [W, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
        using hσ.isHermitian.spectral_theorem
    have hε_eq : (Real.exp ε : ℂ) • σ =
        W * Matrix.diagonal
          (fun j ↦ ((Real.exp ε * hσ.isHermitian.eigenvalues j : ℝ) : ℂ)) * Wᴴ := by
      conv_lhs => rw [hσ_eq]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Complex.ofReal_mul]
      split_ifs <;> simp
    have hlog_σ : cfc Real.log σ =
        W * Matrix.diagonal (fun j ↦ (Real.log (hσ.isHermitian.eigenvalues j) : ℂ)) * Wᴴ := by
      conv_lhs => rw [hσ_eq]
      rw [Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero, cfc_diagonal_ofReal]
    have hlog_ε : cfc Real.log ((Real.exp ε : ℂ) • σ) =
        W * Matrix.diagonal
          (fun j ↦ (Real.log (Real.exp ε * hσ.isHermitian.eigenvalues j) : ℂ)) * Wᴴ := by
      conv_lhs => rw [hε_eq]
      rw [Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero, cfc_diagonal_ofReal]
    let M : Matrix (Fin d) (Fin d) ℂ := Wᴴ * ρ * W
    have hM_psd : M.PosSemidef := hρ.posSemidef.conjTranspose_mul_mul_same W
    have hM_diag : ∀ j : Fin d, 0 ≤ RCLike.re (M j j) := fun j ↦ by
      have hquad := hM_psd.dotProduct_mulVec_nonneg (Pi.single j 1)
      have hentry : star (Pi.single j (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single j 1) = M j j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hentry] at hquad
      exact (Complex.nonneg_iff.mp hquad).1
    have hM_zero : ∀ j : Fin d, hσ.isHermitian.eigenvalues j = 0 → RCLike.re (M j j) = 0 := by
      intro j hj
      have hdiff_psd : (Wᴴ * ((Real.exp ε : ℂ) • σ - ρ) * W).PosSemidef :=
        hloew.conjTranspose_mul_mul_same W
      have hquad := hdiff_psd.dotProduct_mulVec_nonneg (Pi.single j 1)
      have hentry : star (Pi.single j (1 : ℂ)) ⬝ᵥ
          ((Wᴴ * ((Real.exp ε : ℂ) • σ - ρ) * W) *ᵥ Pi.single j 1) =
          (Wᴴ * ((Real.exp ε : ℂ) • σ - ρ) * W) j j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hentry] at hquad
      have hWσW : Wᴴ * σ * W = Matrix.diagonal (fun k ↦ (hσ.isHermitian.eigenvalues k : ℂ)) := by
        conv_lhs => rw [hσ_eq]
        calc Wᴴ * (W * Matrix.diagonal (fun k ↦ (hσ.isHermitian.eigenvalues k : ℂ)) * Wᴴ) * W
            = (Wᴴ * W) * Matrix.diagonal (fun k ↦ (hσ.isHermitian.eigenvalues k : ℂ)) *
                (Wᴴ * W) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun k ↦ (hσ.isHermitian.eigenvalues k : ℂ)) := by
              rw [hW, Matrix.one_mul, Matrix.mul_one]
      have hmat_eq : Wᴴ * ((Real.exp ε : ℂ) • σ - ρ) * W =
          (Real.exp ε : ℂ) • (Wᴴ * σ * W) - M := by
        simp only [M, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc]
      rw [hmat_eq, Matrix.sub_apply, Matrix.smul_apply, hWσW, Matrix.diagonal_apply_eq, hj,
        Complex.ofReal_zero, smul_eq_mul, mul_zero, zero_sub] at hquad
      have hre_nonpos : RCLike.re (M j j) ≤ 0 := by
        have h1 := (Complex.nonneg_iff.mp hquad).1
        simpa using h1
      exact le_antisymm hre_nonpos (hM_diag j)
    have hM_tr : ∑ j : Fin d, RCLike.re (M j j) = 1 := by
      have htr : M.trace = ρ.trace := by
        dsimp only [M]
        rw [Matrix.trace_mul_cycle, hW', one_mul]
      have hre : RCLike.re M.trace = ∑ j : Fin d, RCLike.re (M j j) := by
        rw [Matrix.trace, map_sum]; rfl
      rw [← hre, htr, hρ.re_trace]
    have hdiff_tr : RCLike.re (ρ * cfc Real.log ((Real.exp ε : ℂ) • σ)).trace -
        RCLike.re (ρ * cfc Real.log σ).trace = ε := by
      rw [hlog_ε, hlog_σ, ← map_sub, ← Matrix.trace_sub, ← Matrix.mul_sub]
      have hsub_diag : W * Matrix.diagonal
            (fun j ↦ (Real.log (Real.exp ε * hσ.isHermitian.eigenvalues j) : ℂ)) * Wᴴ -
          W * Matrix.diagonal (fun j ↦ (Real.log (hσ.isHermitian.eigenvalues j) : ℂ)) * Wᴴ =
          W * Matrix.diagonal (fun j ↦
            ((Real.log (Real.exp ε * hσ.isHermitian.eigenvalues j) -
              Real.log (hσ.isHermitian.eigenvalues j) : ℝ) : ℂ)) * Wᴴ := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2
        ext i j
        simp only [Matrix.sub_apply, Matrix.diagonal_apply, Complex.ofReal_sub]
        split_ifs <;> simp
      rw [hsub_diag]
      have hcyc : (ρ * (W * Matrix.diagonal (fun j ↦
            ((Real.log (Real.exp ε * hσ.isHermitian.eigenvalues j) -
              Real.log (hσ.isHermitian.eigenvalues j) : ℝ) : ℂ)) * Wᴴ)).trace =
          (M * Matrix.diagonal (fun j ↦
            ((Real.log (Real.exp ε * hσ.isHermitian.eigenvalues j) -
              Real.log (hσ.isHermitian.eigenvalues j) : ℝ) : ℂ))).trace := by
        dsimp only [M]
        calc (ρ * (W * Matrix.diagonal _ * Wᴴ)).trace
            = (Wᴴ * (ρ * (W * Matrix.diagonal _))).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          _ = (Wᴴ * ρ * W * Matrix.diagonal _).trace := by
              simp only [Matrix.mul_assoc]
      rw [hcyc, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_diagonal, map_sum]
      have hterm : ∀ j : Fin d,
          RCLike.re (M j j * ((Real.log (Real.exp ε * hσ.isHermitian.eigenvalues j) -
            Real.log (hσ.isHermitian.eigenvalues j) : ℝ) : ℂ)) =
          RCLike.re (M j j) * ε := by
        intro j
        have hre_mul : RCLike.re (M j j * ((Real.log (Real.exp ε * hσ.isHermitian.eigenvalues j) -
              Real.log (hσ.isHermitian.eigenvalues j) : ℝ) : ℂ)) =
            RCLike.re (M j j) * (Real.log (Real.exp ε * hσ.isHermitian.eigenvalues j) -
              Real.log (hσ.isHermitian.eigenvalues j)) := by
          simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            sub_zero, zero_mul, mul_comm]
        rw [hre_mul]
        rcases (hσ.posSemidef.eigenvalues_nonneg j).eq_or_lt with heig0 | heig_pos
        · rw [hM_zero j heig0.symm, zero_mul, zero_mul]
        · rw [Real.log_mul heps_pos.ne' heig_pos.ne', Real.log_exp, add_sub_cancel_right]
      simp_rw [hterm, ← Finset.sum_mul, hM_tr, one_mul]
    linarith
  rw [mul_sub, Matrix.trace_sub, map_sub]
  linarith

/-- Under Loewner domination `ρ ≤ e^ε σ` with `ε ≥ 0`, quantum Chernoff information satisfies
`C(ρ, σ) ≤ ε`. -/
theorem quantumChernoff_le_of_loewner {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hloew : ((Real.exp ε : ℂ) • σ - ρ).PosSemidef) :
    quantumChernoff ρ σ ≤ ε := by
  classical
  have hker_σ : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    intro v hv
    refine hρ.posSemidef.mulVec_eq_zero_of_posSemidef_sub hloew ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    rw [Matrix.smul_mulVec, hv, smul_zero]
  set D : ℝ := RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace
  have hD_le : D ≤ ε := by
    have h := (relativeEntropy_toReal_le_of_loewner hρ hσ hloew).2
    rwa [Matrix.relativeEntropy_of_ker_le hker_σ, EReal.toReal_coe] at h
  have hD_eq : D = ∑ p : Fin d × Fin d,
      (hρ.isHermitian.eigenvalues p.1 *
        ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_ℂ‖ ^ 2) *
        (Real.log (hρ.isHermitian.eigenvalues p.1) -
          Real.log (hσ.isHermitian.eigenvalues p.2)) := by
    have hρ1 : ρ = cfc (fun x : ℝ ↦ x) ρ := (cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint).symm
    have h1 : ρ * cfc Real.log ρ =
        cfc (fun x : ℝ ↦ x * Real.log x) ρ * cfc (fun _ : ℝ ↦ (1 : ℝ)) σ := by
      rw [hρ.isHermitian.mul_cfc, cfc_const_one ℝ σ hσ.isHermitian.isSelfAdjoint, mul_one]
    have h2 : ρ * cfc Real.log σ = cfc (fun x : ℝ ↦ x) ρ * cfc Real.log σ := by rw [← hρ1]
    dsimp only [D]
    rw [mul_sub, Matrix.trace_sub, map_sub, h1, h2,
      Matrix.IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian,
      Matrix.IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian,
      Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_one]
    ring
  let w : Fin d × Fin d → ℝ := fun p ↦
    hρ.isHermitian.eigenvalues p.1 *
      ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_ℂ‖ ^ 2
  have hw_nonneg : ∀ p, 0 ≤ w p := fun p ↦
    mul_nonneg (hρ.posSemidef.eigenvalues_nonneg p.1) (sq_nonneg _)
  have hw_sum : ∑ p : Fin d × Fin d, w p = 1 := by
    rw [Fintype.sum_prod_type]
    have hwL : ∀ i, ∑ j : Fin d,
        ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 1 :=
      fun i ↦ by
      rw [OrthonormalBasis.sum_sq_norm_inner_left,
        hρ.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
    calc ∑ i : Fin d, ∑ j : Fin d, w (i, j)
        = ∑ i : Fin d, hρ.isHermitian.eigenvalues i * 1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hwL i, Finset.mul_sum]
      _ = RCLike.re ρ.trace := by simp [hρ.isHermitian.trace_eq_sum_eigenvalues]
      _ = 1 := hρ.re_trace
  have htr_lb : ∀ s ∈ Icc (0 : ℝ) 1,
      Real.exp (-ε) ≤ RCLike.re (matRpow ρ s * matRpow σ (1 - s)).trace := by
    intro s hs
    have hprod : ∑ p : Fin d × Fin d,
          hρ.isHermitian.eigenvalues p.1 ^ s * hσ.isHermitian.eigenvalues p.2 ^ (1 - s) *
            ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_ℂ‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d,
          hρ.isHermitian.eigenvalues i ^ s * hσ.isHermitian.eigenvalues j ^ (1 - s) *
            ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 :=
      Fintype.sum_prod_type _
    rw [matRpow_def, matRpow_def,
      Matrix.IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian, ← hprod]
    let x : Fin d × Fin d → ℝ := fun p ↦
      (1 - s) * (Real.log (hσ.isHermitian.eigenvalues p.2) -
        Real.log (hρ.isHermitian.eigenvalues p.1) + D)
    have hx_sum : ∑ p : Fin d × Fin d, w p * x p = 0 := by
      have hexp : ∑ p : Fin d × Fin d, w p * x p =
          (1 - s) * (-∑ p, w p * (Real.log (hρ.isHermitian.eigenvalues p.1) -
            Real.log (hσ.isHermitian.eigenvalues p.2)) + D * ∑ p, w p) := by
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [x]
        ring
      rw [hexp, ← hD_eq, hw_sum, mul_one, neg_add_cancel, mul_zero]
    have hterm : ∀ p : Fin d × Fin d,
        w p * (1 + x p) ≤
          (hρ.isHermitian.eigenvalues p.1 ^ s * hσ.isHermitian.eigenvalues p.2 ^ (1 - s) *
            ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_ℂ‖ ^ 2) *
            Real.exp ((1 - s) * D) := by
      intro p
      by_cases hij :
          ⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_ℂ = 0
      · simp [w, hij]
      rcases (hρ.posSemidef.eigenvalues_nonneg p.1).eq_or_lt with heig0 | heig_pos
      · simp only [w, ← heig0, zero_mul]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg le_rfl s)
          (Real.rpow_nonneg (hσ.posSemidef.eigenvalues_nonneg p.2) _)) (sq_nonneg _))
          (Real.exp_pos _).le
      have hμ_pos : 0 < hσ.isHermitian.eigenvalues p.2 :=
        (hσ.posSemidef.eigenvalues_nonneg p.2).lt_of_ne fun h0 ↦
          heig_pos.ne' (Matrix.IsHermitian.eigenvalues_eq_zero_of_inner_ne_zero hρ.isHermitian
            hσ.isHermitian hker_σ hij h0.symm)
      have hexp_x := Real.add_one_le_exp (x p)
      have h1x : 1 + x p ≤ Real.exp (x p) := by linarith
      have hident : w p * Real.exp (x p) =
          (hρ.isHermitian.eigenvalues p.1 ^ s * hσ.isHermitian.eigenvalues p.2 ^ (1 - s) *
            ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_ℂ‖ ^ 2) *
            Real.exp ((1 - s) * D) := by
        have hpow_eq : hρ.isHermitian.eigenvalues p.1 *
            Real.exp ((1 - s) * (Real.log (hσ.isHermitian.eigenvalues p.2) -
              Real.log (hρ.isHermitian.eigenvalues p.1))) =
            hρ.isHermitian.eigenvalues p.1 ^ s * hσ.isHermitian.eigenvalues p.2 ^ (1 - s) := by
          rw [Real.rpow_def_of_pos heig_pos, Real.rpow_def_of_pos hμ_pos, ← Real.exp_add]
          calc hρ.isHermitian.eigenvalues p.1 *
                Real.exp ((1 - s) * (Real.log (hσ.isHermitian.eigenvalues p.2) -
                  Real.log (hρ.isHermitian.eigenvalues p.1)))
              = Real.exp (Real.log (hρ.isHermitian.eigenvalues p.1)) *
                Real.exp ((1 - s) * (Real.log (hσ.isHermitian.eigenvalues p.2) -
                  Real.log (hρ.isHermitian.eigenvalues p.1))) := by rw [Real.exp_log heig_pos]
            _ = Real.exp (Real.log (hρ.isHermitian.eigenvalues p.1) +
                (1 - s) * (Real.log (hσ.isHermitian.eigenvalues p.2) -
                  Real.log (hρ.isHermitian.eigenvalues p.1))) := (Real.exp_add _ _).symm
            _ = Real.exp (Real.log (hρ.isHermitian.eigenvalues p.1) * s +
                Real.log (hσ.isHermitian.eigenvalues p.2) * (1 - s)) := by congr 1; ring
        dsimp only [w, x]
        rw [mul_add, Real.exp_add]
        calc (hρ.isHermitian.eigenvalues p.1 *
              ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_ℂ‖ ^ 2) *
              (Real.exp ((1 - s) * (Real.log (hσ.isHermitian.eigenvalues p.2) -
                Real.log (hρ.isHermitian.eigenvalues p.1))) * Real.exp ((1 - s) * D))
            = (hρ.isHermitian.eigenvalues p.1 *
                Real.exp ((1 - s) * (Real.log (hσ.isHermitian.eigenvalues p.2) -
                  Real.log (hρ.isHermitian.eigenvalues p.1)))) *
                ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_ℂ‖ ^ 2 *
                Real.exp ((1 - s) * D) := by ring
          _ = _ := by rw [hpow_eq]
      exact (mul_le_mul_of_nonneg_left h1x (hw_nonneg p)).trans_eq hident
    have hsum_le : 1 ≤
        (∑ p : Fin d × Fin d,
          hρ.isHermitian.eigenvalues p.1 ^ s * hσ.isHermitian.eigenvalues p.2 ^ (1 - s) *
            ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_ℂ‖ ^ 2) *
          Real.exp ((1 - s) * D) := by
      calc (1 : ℝ) = ∑ p, w p + ∑ p, w p * x p := by rw [hw_sum, hx_sum, add_zero]
        _ = ∑ p, w p * (1 + x p) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ ≤ ∑ p, (hρ.isHermitian.eigenvalues p.1 ^ s * hσ.isHermitian.eigenvalues p.2 ^ (1 - s) *
              ‖⟪hρ.isHermitian.eigenvectorBasis p.1, hσ.isHermitian.eigenvectorBasis p.2⟫_ℂ‖ ^ 2) *
              Real.exp ((1 - s) * D) := Finset.sum_le_sum fun p _ ↦ hterm p
        _ = _ := by rw [← Finset.sum_mul]
    have hexp_le : Real.exp ((1 - s) * D) ≤ Real.exp ε :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
    have hpos_exp : 0 < Real.exp ((1 - s) * D) := Real.exp_pos _
    calc Real.exp (-ε) = (Real.exp ε)⁻¹ := Real.exp_neg ε
      _ ≤ (Real.exp ((1 - s) * D))⁻¹ := inv_anti₀ hpos_exp hexp_le
      _ ≤ ∑ p : Fin d × Fin d,
            hρ.isHermitian.eigenvalues p.1 ^ s * hσ.isHermitian.eigenvalues p.2 ^ (1 - s) *
              ‖⟪hρ.isHermitian.eigenvectorBasis p.1,
                hσ.isHermitian.eigenvectorBasis p.2⟫_ℂ‖ ^ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ hpos_exp]
        exact hsum_le
  set S : Set ℝ := (fun s : ℝ ↦ RCLike.re (matRpow ρ s * matRpow σ (1 - s)).trace) '' Icc 0 1
  have hne : S.Nonempty := ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hinf : Real.exp (-ε) ≤ sInf S := le_csInf hne fun _ ⟨s, hs, h⟩ ↦ h ▸ htr_lb s hs
  have hlog := Real.log_le_log (Real.exp_pos (-ε)) hinf
  rw [Real.log_exp] at hlog
  rw [quantumChernoff_def]
  linarith

/-- Classical Chernoff information under `ε`-LDP ratio domination `p_y ≤ e^ε r_y` (`ε ≥ 0`) is at
most `ε`. -/
theorem classicalChernoff_le_of_ratio {b : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {p r : Fin b → ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hr0 : ∀ y, 0 ≤ r y) (hr1 : ∑ y, r y = 1)
    (hrat : ∀ y, p y ≤ Real.exp ε * r y) :
    classicalChernoff p r ≤ ε := by
  have hdp : (diagState p).IsDensityMatrix := (isDensityMatrix_diagState_iff p).mpr ⟨hp0, hp1⟩
  have hdr : (diagState r).IsDensityMatrix := (isDensityMatrix_diagState_iff r).mpr ⟨hr0, hr1⟩
  have hloew : ((Real.exp ε : ℂ) • diagState r - diagState p).PosSemidef := by
    have hdiag : (Real.exp ε : ℂ) • diagState r - diagState p =
        Matrix.diagonal fun y ↦ ((Real.exp ε * r y - p y : ℝ) : ℂ) := by
      ext i j
      simp only [diagState_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
      split_ifs <;> simp
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro y
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hrat y), rfl⟩
  rw [← quantumChernoff_diagState]
  exact quantumChernoff_le_of_loewner hε hdp hdr hloew

/-- Classical relative entropy under `ε`-LDP ratio domination `p_y ≤ e^ε r_y` is at most `ε`. -/
theorem classicalRelEnt_le_of_ratio {b : ℕ} {ε : ℝ} {p r : Fin b → ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) (hr0 : ∀ y, 0 ≤ r y) (hr1 : ∑ y, r y = 1)
    (hrat : ∀ y, p y ≤ Real.exp ε * r y) :
    classicalRelEnt p r ≤ ε := by
  have hsupp : ∀ y, r y = 0 → p y = 0 := fun y hy ↦ by
    have h := hrat y
    rw [hy, mul_zero] at h
    exact le_antisymm h (hp0 y)
  have hdp : (diagState p).IsDensityMatrix := (isDensityMatrix_diagState_iff p).mpr ⟨hp0, hp1⟩
  have hdr : (diagState r).IsDensityMatrix := (isDensityMatrix_diagState_iff r).mpr ⟨hr0, hr1⟩
  have hloew : ((Real.exp ε : ℂ) • diagState r - diagState p).PosSemidef := by
    have hdiag : (Real.exp ε : ℂ) • diagState r - diagState p =
        Matrix.diagonal fun y ↦ ((Real.exp ε * r y - p y : ℝ) : ℂ) := by
      ext i j
      simp only [diagState_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
      split_ifs <;> simp
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro y
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hrat y), rfl⟩
  have h := (relativeEntropy_toReal_le_of_loewner hdp hdr hloew).2
  rwa [relativeEntropy_diagState hp0 hr0 hsupp, EReal.toReal_coe] at h

/-- Data-processing inequality for classical Chernoff information under a row-stochastic matrix
`Φ` when `p` and `r` share at least one strictly positive coordinate. -/
theorem classicalChernoff_mul_le {b c : ℕ} {p r : Fin b → ℝ} {Φ : Matrix (Fin b) (Fin c) ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hr0 : ∀ y, 0 ≤ r y) (hsupp : ∃ y, 0 < p y ∧ 0 < r y)
    (hΦ : IsRowStochastic Φ) :
    classicalChernoff (fun z ↦ ∑ y, p y * Φ y z) (fun z ↦ ∑ y, r y * Φ y z) ≤
      classicalChernoff p r := by
  let p' : Fin c → ℝ := fun z ↦ ∑ y, p y * Φ y z
  let r' : Fin c → ℝ := fun z ↦ ∑ y, r y * Φ y z
  have hp'0 : ∀ z, 0 ≤ p' z := fun z ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hp0 y) (hΦ.1 y z)
  have hr'0 : ∀ z, 0 ≤ r' z := fun z ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hr0 y) (hΦ.1 y z)
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1,
      ∑ y : Fin b, p y ^ s * r y ^ (1 - s) ≤ ∑ z : Fin c, p' z ^ s * r' z ^ (1 - s) := by
    intro s hs
    have hz_le : ∀ z : Fin c,
        ∑ y : Fin b, Φ y z * (p y ^ s * r y ^ (1 - s)) ≤ p' z ^ s * r' z ^ (1 - s) := by
      intro z
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one, p', r']
        exact le_of_eq (Finset.sum_congr rfl fun y _ ↦ mul_comm _ _)
      rcases hs.2.eq_or_lt with rfl | hs_lt
      · simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, p', r']
        exact le_of_eq (Finset.sum_congr rfl fun y _ ↦ mul_comm _ _)
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
      rcases (hp'0 z).eq_or_lt with hp'z0 | hp'z_pos
      · have hzero : ∀ y : Fin b, p y * Φ y z = 0 := fun y ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hp0 i) (hΦ.1 i z))).mp
            hp'z0.symm y (Finset.mem_univ y)
        rw [← hp'z0, Real.zero_rpow hs_pos.ne', zero_mul]
        exact le_of_eq (Finset.sum_eq_zero fun y _ ↦ by
          rcases mul_eq_zero.mp (hzero y) with hpy | hΦy
          · simp [hpy, Real.zero_rpow hs_pos.ne']
          · simp [hΦy])
      rcases (hr'0 z).eq_or_lt with hr'z0 | hr'z_pos
      · have hzero : ∀ y : Fin b, r y * Φ y z = 0 := fun y ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hr0 i) (hΦ.1 i z))).mp
            hr'z0.symm y (Finset.mem_univ y)
        rw [← hr'z0, Real.zero_rpow h1s_pos.ne', mul_zero]
        exact le_of_eq (Finset.sum_eq_zero fun y _ ↦ by
          rcases mul_eq_zero.mp (hzero y) with hry | hΦy
          · simp [hry, Real.zero_rpow h1s_pos.ne']
          · simp [hΦy])
      have hsum_div : ∑ y : Fin b,
          (p y * Φ y z / p' z) ^ s * (r y * Φ y z / r' z) ^ (1 - s) ≤ 1 := by
        calc ∑ y : Fin b, (p y * Φ y z / p' z) ^ s * (r y * Φ y z / r' z) ^ (1 - s)
            ≤ ∑ y : Fin b, (s * (p y * Φ y z / p' z) + (1 - s) * (r y * Φ y z / r' z)) := by
              refine Finset.sum_le_sum fun y _ ↦ weighted_rpow_le ?_ ?_ hs.1 hs.2
              · exact div_nonneg (mul_nonneg (hp0 y) (hΦ.1 y z)) hp'z_pos.le
              · exact div_nonneg (mul_nonneg (hr0 y) (hΦ.1 y z)) hr'z_pos.le
          _ = s * ((∑ y, p y * Φ y z) / p' z) + (1 - s) * ((∑ y, r y * Φ y z) / r' z) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            simp only [div_eq_mul_inv, Finset.sum_mul]
          _ = 1 := by
            change s * (p' z / p' z) + (1 - s) * (r' z / r' z) = 1
            rw [div_self hp'z_pos.ne', div_self hr'z_pos.ne']
            ring
      have hrewrite : ∑ y : Fin b,
          (p y * Φ y z / p' z) ^ s * (r y * Φ y z / r' z) ^ (1 - s) =
          (∑ y : Fin b, Φ y z * (p y ^ s * r y ^ (1 - s))) / (p' z ^ s * r' z ^ (1 - s)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Real.div_rpow (mul_nonneg (hp0 y) (hΦ.1 y z)) hp'z_pos.le,
          Real.div_rpow (mul_nonneg (hr0 y) (hΦ.1 y z)) hr'z_pos.le,
          Real.mul_rpow (hp0 y) (hΦ.1 y z), Real.mul_rpow (hr0 y) (hΦ.1 y z),
          div_mul_div_comm]
        congr 1
        have hΦs : Φ y z ^ s * Φ y z ^ (1 - s) = Φ y z := by
          rcases (hΦ.1 y z).eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow hs_pos.ne', zero_mul]
          · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
        calc (p y ^ s * Φ y z ^ s) * (r y ^ (1 - s) * Φ y z ^ (1 - s))
            = (Φ y z ^ s * Φ y z ^ (1 - s)) * (p y ^ s * r y ^ (1 - s)) := by ring
          _ = Φ y z * (p y ^ s * r y ^ (1 - s)) := by rw [hΦs]
      rw [hrewrite, div_le_one (mul_pos (Real.rpow_pos_of_pos hp'z_pos s)
        (Real.rpow_pos_of_pos hr'z_pos (1 - s)))] at hsum_div
      exact hsum_div
    calc ∑ y : Fin b, p y ^ s * r y ^ (1 - s)
        = ∑ z : Fin c, ∑ y : Fin b, Φ y z * (p y ^ s * r y ^ (1 - s)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_mul, hΦ.2, one_mul]
      _ ≤ ∑ z : Fin c, p' z ^ s * r' z ^ (1 - s) := Finset.sum_le_sum fun z _ ↦ hz_le z
  have hpos_inf : 0 < sInf ((fun s : ℝ ↦ ∑ y, p y ^ s * r y ^ (1 - s)) '' Icc 0 1) := by
    obtain ⟨y₀, hpy₀, hry₀⟩ := hsupp
    set m : ℝ := min (p y₀) (r y₀)
    have hm_pos : 0 < m := lt_min hpy₀ hry₀
    have hne : ((fun s : ℝ ↦ ∑ y, p y ^ s * r y ^ (1 - s)) '' Icc 0 1).Nonempty :=
      ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    refine lt_of_lt_of_le hm_pos (le_csInf hne ?_)
    rintro _ ⟨s, hs, rfl⟩
    have hm_le : m ≤ p y₀ ^ s * r y₀ ^ (1 - s) := by
      have h1 : m ^ s ≤ p y₀ ^ s := Real.rpow_le_rpow hm_pos.le (min_le_left _ _) hs.1
      have h2 : m ^ (1 - s) ≤ r y₀ ^ (1 - s) :=
        Real.rpow_le_rpow hm_pos.le (min_le_right _ _) (sub_nonneg.mpr hs.2)
      calc m = m ^ (1 : ℝ) := (Real.rpow_one m).symm
        _ = m ^ (s + (1 - s)) := by ring_nf
        _ = m ^ s * m ^ (1 - s) := Real.rpow_add hm_pos s (1 - s)
        _ ≤ p y₀ ^ s * r y₀ ^ (1 - s) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg (hp0 y₀) _)
    exact hm_le.trans (Finset.single_le_sum
      (fun y _ ↦ mul_nonneg (Real.rpow_nonneg (hp0 y) _) (Real.rpow_nonneg (hr0 y) _))
      (Finset.mem_univ y₀))
  set S : Set ℝ := (fun s : ℝ ↦ ∑ y, p y ^ s * r y ^ (1 - s)) '' Icc 0 1
  set S' : Set ℝ := (fun s : ℝ ↦ ∑ z, p' z ^ s * r' z ^ (1 - s)) '' Icc 0 1
  have hne' : S'.Nonempty := ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd : BddBelow S :=
    ⟨0, (by rintro _ ⟨s, _, rfl⟩; exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Real.rpow_nonneg (hp0 y) _) (Real.rpow_nonneg (hr0 y) _))⟩
  have hinf_le : sInf S ≤ sInf S' := le_csInf hne' fun _ ⟨s, hs, h⟩ ↦
    h ▸ (csInf_le hbdd ⟨s, hs, rfl⟩).trans (hstep s hs)
  rw [classicalChernoff_def, classicalChernoff_def]
  exact neg_le_neg (Real.log_le_log hpos_inf hinf_le)

/-- Data-processing inequality for classical relative entropy under a row-stochastic matrix `Φ`. -/
theorem classicalRelEnt_mul_le {b c : ℕ} {p r : Fin b → ℝ} {Φ : Matrix (Fin b) (Fin c) ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hr0 : ∀ y, 0 ≤ r y) (hsupp : ∀ y, r y = 0 → p y = 0)
    (hΦ : IsRowStochastic Φ) :
    classicalRelEnt (fun z ↦ ∑ y, p y * Φ y z) (fun z ↦ ∑ y, r y * Φ y z) ≤
      classicalRelEnt p r := by
  let p' : Fin c → ℝ := fun z ↦ ∑ y, p y * Φ y z
  let r' : Fin c → ℝ := fun z ↦ ∑ y, r y * Φ y z
  have hp'0 : ∀ z, 0 ≤ p' z := fun z ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hp0 y) (hΦ.1 y z)
  have hr'0 : ∀ z, 0 ≤ r' z := fun z ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hr0 y) (hΦ.1 y z)
  have hz_le : ∀ z : Fin c,
      p' z * Real.log (p' z / r' z) ≤ ∑ y : Fin b, Φ y z * (p y * Real.log (p y / r y)) := by
    intro z
    rcases (hr'0 z).eq_or_lt with hr'z0 | hr'z_pos
    · have hzero : ∀ y : Fin b, r y * Φ y z = 0 := fun y ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hr0 i) (hΦ.1 i z))).mp
          hr'z0.symm y (Finset.mem_univ y)
      have hp'z0 : p' z = 0 := Finset.sum_eq_zero fun y _ ↦ by
        rcases mul_eq_zero.mp (hzero y) with hry | hΦy
        · simp [hsupp y hry]
        · simp [hΦy]
      rw [hp'z0, zero_mul, Finset.sum_eq_zero]
      intro y _
      rcases mul_eq_zero.mp (hzero y) with hry | hΦy
      · simp [hsupp y hry]
      · simp [hΦy]
    · set T : ℝ := p' z / r' z
      have hT_nonneg : 0 ≤ T := div_nonneg (hp'0 z) hr'z_pos.le
      rcases hT_nonneg.eq_or_lt with hT0 | hT_pos
      · have hp'z0 : p' z = 0 := (div_eq_zero_iff.mp hT0.symm).resolve_right hr'z_pos.ne'
        have hzero : ∀ y : Fin b, p y * Φ y z = 0 := fun y ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hp0 i) (hΦ.1 i z))).mp
            hp'z0 y (Finset.mem_univ y)
        rw [hp'z0, zero_mul, Finset.sum_eq_zero]
        intro y _
        rcases mul_eq_zero.mp (hzero y) with hpy | hΦy
        · simp [hpy]
        · simp [hΦy]
      · let w : Fin b → ℝ := fun y ↦ r y * Φ y z / r' z
        let t : Fin b → ℝ := fun y ↦ if r y = 0 then 0 else p y / r y
        have hw0 : ∀ y, 0 ≤ w y := fun y ↦
          div_nonneg (mul_nonneg (hr0 y) (hΦ.1 y z)) hr'z_pos.le
        have hw_sum : ∑ y, w y = 1 := by
          dsimp only [w]
          rw [← Finset.sum_div, div_self hr'z_pos.ne']
        have hwt : ∀ y, w y * t y = p y * Φ y z / r' z := fun y ↦ by
          dsimp only [w, t]
          split_ifs with hry
          · simp [hry, hsupp y hry]
          · field_simp [hry]
        have hwt_sum : ∑ y, w y * t y = T := by
          simp_rw [hwt]
          rw [← Finset.sum_div]
        have hineq : ∀ y, w y * (t y * Real.log T - t y * Real.log (t y)) ≤ w y * (T - t y) := by
          intro y
          refine mul_le_mul_of_nonneg_left ?_ (hw0 y)
          have ht0 : 0 ≤ t y := by
            dsimp only [t]; split_ifs
            · exact le_rfl
            · exact div_nonneg (hp0 y) (hr0 y)
          rcases ht0.eq_or_lt with hty0 | hty_pos
          · simp [← hty0, hT_pos.le]
          · have hlog := Real.log_le_sub_one_of_pos (div_pos hT_pos hty_pos)
            rw [Real.log_div hT_pos.ne' hty_pos.ne'] at hlog
            have hmul := mul_le_mul_of_nonneg_left hlog hty_pos.le
            have hcancel : t y * (T / t y - 1) = T - t y := by
              rw [mul_sub, mul_div_cancel₀ _ hty_pos.ne', mul_one]
            linarith
        have hsum_ineq : ∑ y : Fin b, w y * (t y * Real.log T - t y * Real.log (t y)) ≤
            ∑ y : Fin b, w y * (T - t y) := Finset.sum_le_sum fun y _ ↦ hineq y
        have hrhs : ∑ y, w y * (T - t y) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, hwt_sum,
            sub_self]
        have hlhs : ∑ y, w y * (t y * Real.log T - t y * Real.log (t y)) =
            T * Real.log T - ∑ y, w y * (t y * Real.log (t y)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, hwt_sum]
        have hT_le : T * Real.log T ≤ ∑ y, w y * (t y * Real.log (t y)) := by linarith
        have hmul_r' := mul_le_mul_of_nonneg_left hT_le hr'z_pos.le
        have hleft_eq : r' z * (T * Real.log T) = p' z * Real.log (p' z / r' z) := by
          dsimp only [T]
          rw [← mul_assoc, mul_div_cancel₀ _ hr'z_pos.ne']
        have hright_eq : r' z * ∑ y, w y * (t y * Real.log (t y)) =
            ∑ y, Φ y z * (p y * Real.log (p y / r y)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          dsimp only [w, t]
          split_ifs with hry
          · simp [hry, hsupp y hry]
          · have hcancel : r' z * (r y * Φ y z / r' z * (p y / r y * Real.log (p y / r y))) =
                Φ y z * (p y * Real.log (p y / r y)) := by
              field_simp [hr'z_pos.ne', hry]
            exact hcancel
        linarith
  rw [classicalRelEnt_def, classicalRelEnt_def]
  calc ∑ z : Fin c, p' z * Real.log (p' z / r' z)
      ≤ ∑ z : Fin c, ∑ y : Fin b, Φ y z * (p y * Real.log (p y / r y)) :=
        Finset.sum_le_sum fun z _ ↦ hz_le z
    _ = ∑ y : Fin b, p y * Real.log (p y / r y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.sum_mul, hΦ.2, one_mul]

end DivergencesAndDPI

end Papers.arxiv_2501_10152
