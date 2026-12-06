module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Cescon, Andrea Martin, Giancarlo
   Ferrari-Trecate, "On the Global Optimality of Linear Policies for Sinkhorn Distributionally
   Robust Linear Quadratic Control", arXiv:2509.00956 (v1), https://arxiv.org/abs/2509.00956.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2509_00956.ExogenousTrace
public import Papers.arxiv_2509_00956.GelbrichAmbiguity
public import Papers.arxiv_2509_00956.PurifiedLQG

import Papers.arxiv_2509_00956.GelbrichGeometry
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt

/-!
# Zero-Regularization Gelbrich Closure and Positive-Definite Lifting

This module establishes the convexity, compactness, and Loewner positive-definite lifting property
for the positive-semidefinite closure `gelbrichMatrixSetPSD S₁ ρ` of the unregularized (`ε = 0`)
Bures–Wasserstein / Gelbrich covariance set `{M ≻ 0 : G₀(S₁, M) ≤ ρ}`, together with the stacked
versions `covMatrixSetWPSD` and `covMatrixSetVPSD` and Loewner monotonicity of `traceObjective`.
These properties enable extending Sion minimax duality and Theorem 1 to the
unregularized `ε = 0` 2-Wasserstein boundary point under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2509.00956».gelbrichMatrixSetPSD`: positive-semidefinite closure
  `{M ⪰ 0 : Tr(S₁) + Tr(M) - 2 Tr((S₁^{1/2} M S₁^{1/2})^{1/2}) ≤ ρ}`.
* `Papers.«arxiv-2509.00956».covMatrixSetWPSD`,
  `Papers.«arxiv-2509.00956».covMatrixSetVPSD`: stacked PSD closures at `ε = 0`.

## Main statements

* `Papers.«arxiv-2509.00956».gelbrichMatrixSet_zero_subset_gelbrichMatrixSetPSD`: inclusion
  `gelbrichMatrixSet S S₁ 0 ρ ⊆ gelbrichMatrixSetPSD S₁ ρ`.
* `Papers.«arxiv-2509.00956».convex_gelbrichMatrixSetPSD`: convexity of `gelbrichMatrixSetPSD`.
* `Papers.«arxiv-2509.00956».isCompact_gelbrichMatrixSetPSD`: compactness of `gelbrichMatrixSetPSD`.
* `Papers.«arxiv-2509.00956».exists_posDef_ge_of_mem_gelbrichMatrixSetPSD`: every matrix in
  `gelbrichMatrixSetPSD S₁ ρ` is majorized in the Loewner order by a strictly positive-definite
  matrix in `gelbrichMatrixSet S S₁ 0 ρ`.
* `Papers.«arxiv-2509.00956».exists_posDef_ge_of_mem_covMatrixSetWPSD`,
  `Papers.«arxiv-2509.00956».exists_posDef_ge_of_mem_covMatrixSetVPSD`,
  `Papers.«arxiv-2509.00956».traceObjective_mono_of_posSemidef`: stacked Loewner lifting and
  trace-objective monotonicity.
-/

public section

namespace Papers.arxiv_2509_00956

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder ContinuousFunctionalCalculus

section ZeroRegClosure

variable {d : ℕ}

/-- Positive-semidefinite closure of the zero-regularization Gelbrich covariance set:
`{M ⪰ 0 : Tr(S₁) + Tr(M) - 2 Tr((S₁^{1/2} M S₁^{1/2})^{1/2}) ≤ ρ}`. -/
def gelbrichMatrixSetPSD (S₁ : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  {M | M.PosSemidef ∧
    S₁.trace + M.trace - 2 * (CFC.sqrt (CFC.sqrt S₁ * M * CFC.sqrt S₁)).trace ≤ ρ}

@[simp]
theorem mem_gelbrichMatrixSetPSD {S₁ M : Matrix (Fin d) (Fin d) ℝ} {ρ : ℝ} :
    M ∈ gelbrichMatrixSetPSD S₁ ρ ↔
      M.PosSemidef ∧
        S₁.trace + M.trace - 2 * (CFC.sqrt (CFC.sqrt S₁ * M * CFC.sqrt S₁)).trace ≤ ρ :=
  Iff.rfl

/-- `gelbrichMatrixSet S S₁ 0 ρ` is contained in `gelbrichMatrixSetPSD S₁ ρ`. -/
theorem gelbrichMatrixSet_zero_subset_gelbrichMatrixSetPSD
    (S S₁ : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) :
    gelbrichMatrixSet S S₁ 0 ρ ⊆ gelbrichMatrixSetPSD S₁ ρ := by
  rintro M ⟨hMpos, hMle⟩
  refine ⟨hMpos.posSemidef, ?_⟩
  simpa [entropyRegGelbrich_zero] using hMle

private lemma posSemidef_cfcSqrt' {A : Matrix (Fin d) (Fin d) ℝ} :
    (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

private lemma posSemidef_conj_cfcSqrt' {S₁ M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    (CFC.sqrt S₁ * M * CFC.sqrt S₁).PosSemidef := by
  have h1 := hM.mul_mul_conjTranspose_same (CFC.sqrt S₁)
  rwa [posSemidef_cfcSqrt'.isHermitian.eq] at h1

private lemma dotProduct_self_nonneg' (x : Fin d → ℝ) : 0 ≤ star x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ by simp only [star_trivial]; exact mul_self_nonneg (x i)

private lemma inner_toEuclideanLin_eq_dotProduct' {M : Matrix (Fin d) (Fin d) ℝ} (x : Fin d → ℝ) :
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    ⟪u, M.toEuclideanLin u⟫ = star x ⬝ᵥ M *ᵥ x := by
  intro u
  simp only [u, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply', conj_trivial, dotProduct, mulVec]

private lemma inner_self_toLp_eq_dotProduct' (x : Fin d → ℝ) :
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    ⟪u, u⟫ = star x ⬝ᵥ x := by
  intro u
  simp only [u, star_trivial, PiLp.inner_apply, RCLike.inner_apply', conj_trivial, dotProduct]

private lemma trace_mul_nonneg_of_posSemidef' {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hpsd : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := posSemidef_conj_cfcSqrt' hB
  have htr : (A * B).trace = (CFC.sqrt A * B * CFC.sqrt A).trace := by
    calc (A * B).trace
        = (CFC.sqrt A * CFC.sqrt A * B).trace := by rw [hsq]
      _ = (CFC.sqrt A * (CFC.sqrt A * B)).trace := by rw [Matrix.mul_assoc]
      _ = (CFC.sqrt A * B * CFC.sqrt A).trace := Matrix.trace_mul_comm _ _
  rw [htr]
  exact hpsd.trace_nonneg

private lemma posSemidef_trace_smul_one_sub' {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) :
    (A.trace • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub hA.isHermitian, fun x ↦ ?_⟩
  set Y := CFC.sqrt A
  have hYsym : Y.IsHermitian := posSemidef_cfcSqrt'.isHermitian
  have hYsq : Y * Y = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hquad : star x ⬝ᵥ A *ᵥ x = ∑ i : Fin d, (Y *ᵥ x) i ^ 2 := by
    have h1 : star x ⬝ᵥ A *ᵥ x = (Y *ᵥ x) ⬝ᵥ (Y *ᵥ x) := by
      rw [← hYsq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1
      ext i
      simp only [vecMul, mulVec, dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hji : Y j i = Y i j :=
        congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z i j) hYsym.eq
      rw [hji, mul_comm]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcs : ∑ i : Fin d, (Y *ᵥ x) i ^ 2 ≤ A.trace * (star x ⬝ᵥ x) := by
    calc ∑ i : Fin d, (Y *ᵥ x) i ^ 2
        = ∑ i : Fin d, (∑ j : Fin d, Y i j * x j) ^ 2 := rfl
      _ ≤ ∑ i : Fin d, (∑ j : Fin d, Y i j ^ 2) * (∑ j : Fin d, x j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Y i) x
      _ = (∑ i : Fin d, ∑ j : Fin d, Y i j ^ 2) * (∑ j : Fin d, x j ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = A.trace * (star x ⬝ᵥ x) := by
          congr 1
          · rw [← hYsq, Matrix.trace]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.diag_apply, Matrix.mul_apply, sq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hji : Y j i = Y i j :=
              congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z i j) hYsym.eq
            rw [hji]
          · simp [dotProduct, sq]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

private lemma trace_mul_le_trace_mul_trace' {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace ≤ A.trace * B.trace := by
  have hnn := trace_mul_nonneg_of_posSemidef' (posSemidef_trace_smul_one_sub' hA) hB
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul] at hnn
  linarith

private lemma trace_cfcSqrt_le' {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosSemidef) :
    (CFC.sqrt X).trace ≤ Real.sqrt (d * X.trace) := by
  set Y := CFC.sqrt X
  have hY : Y.PosSemidef := posSemidef_cfcSqrt'
  have hYsq : Y * Y = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ)) Y.diag
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have htr_sq : (∑ i : Fin d, Y.diag i ^ 2) ≤ X.trace := by
    rw [← hYsq, Matrix.trace]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, sq]
    refine Finset.single_le_sum (f := fun j : Fin d ↦ Y i j * Y j i)
      (fun j _ ↦ ?_) (Finset.mem_univ i)
    have hsym : Y j i = Y i j :=
      congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z i j) hY.isHermitian.eq
    rw [hsym]
    exact mul_self_nonneg (Y i j)
  have hsq_le : Y.trace ^ 2 ≤ d * X.trace := by
    calc Y.trace ^ 2 = (∑ i : Fin d, Y.diag i) ^ 2 := rfl
      _ ≤ d * ∑ i : Fin d, Y.diag i ^ 2 := hcs
      _ ≤ d * X.trace := mul_le_mul_of_nonneg_left htr_sq (Nat.cast_nonneg d)
  exact Real.le_sqrt_of_sq_le hsq_le

private lemma entry_abs_le_of_dotProduct_le' {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {R : ℝ} (_hR : 0 ≤ R)
    (hle : ∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ M *ᵥ x ∧ star x ⬝ᵥ M *ᵥ x ≤ R * (star x ⬝ᵥ x))
    (i j : Fin d) : |M i j| ≤ R := by
  let ei : Fin d → ℝ := fun k ↦ if k = i then 1 else 0
  let ej : Fin d → ℝ := fun k ↦ if k = j then 1 else 0
  have hquad_e : ∀ a b : Fin d, star (fun k : Fin d ↦ if k = a then (1 : ℝ) else 0) ⬝ᵥ
      M *ᵥ (fun k : Fin d ↦ if k = b then (1 : ℝ) else 0) = M a b := fun a b ↦ by
    simp [dotProduct, mulVec, star_trivial]
  have hnorm_e : ∀ a b : Fin d, star (fun k : Fin d ↦ if k = a then (1 : ℝ) else 0) ⬝ᵥ
      (fun k : Fin d ↦ if k = b then (1 : ℝ) else 0) = if a = b then 1 else 0 := fun a b ↦ by
    by_cases hab : a = b <;> simp [dotProduct, star_trivial, hab, ne_comm]
  have hplus := hle (ei + ej)
  have hminus := hle (ei - ej)
  have hii := (hle ei).1
  have hjj := (hle ej).1
  have hsym : M j i = M i j := by simpa using (hM.apply j i).symm
  have hq1 : star (ei + ej) ⬝ᵥ M *ᵥ (ei + ej) = M i i + 2 * M i j + M j j := by
    simp only [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    rw [hquad_e i i, hquad_e i j, hquad_e j i, hquad_e j j, hsym]; ring
  have hq2 : star (ei - ej) ⬝ᵥ M *ᵥ (ei - ej) = M i i - 2 * M i j + M j j := by
    simp only [star_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    rw [hquad_e i i, hquad_e i j, hquad_e j i, hquad_e j j, hsym]; ring
  have h1 : star (ei + ej) ⬝ᵥ (ei + ej) ≤ 4 := by
    simp only [star_add, dotProduct_add, add_dotProduct]
    rw [hnorm_e i i, hnorm_e i j, hnorm_e j i, hnorm_e j j]
    split_ifs <;> norm_num
  have h2 : star (ei - ej) ⬝ᵥ (ei - ej) ≤ 4 := by
    simp only [star_sub, dotProduct_sub, sub_dotProduct]
    rw [hnorm_e i i, hnorm_e i j, hnorm_e j i, hnorm_e j j]
    split_ifs <;> norm_num
  have hdi : star ei ⬝ᵥ M *ᵥ ei = M i i := hquad_e i i
  have hdj : star ej ⬝ᵥ M *ᵥ ej = M j j := hquad_e j j
  rw [hq1] at hplus; rw [hq2] at hminus; rw [hdi] at hii; rw [hdj] at hjj
  rw [abs_le]; constructor <;> nlinarith

private lemma entry_abs_le_of_trace_sq_le {E : Matrix (Fin d) (Fin d) ℝ}
    (hE : E.PosSemidef) {RE : ℝ} (hRE1 : 1 ≤ RE) (htr : (E * E).trace ≤ RE)
    (i j : Fin d) : |E i j| ≤ RE := by
  have hREpos : 0 < RE := lt_of_lt_of_le one_pos hRE1
  have hE2psd : (E * E).PosSemidef := by
    have h : (E * (1 : Matrix (Fin d) (Fin d) ℝ) * Eᴴ).PosSemidef :=
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same E
    rwa [Matrix.mul_one, hE.isHermitian.eq] at h
  have hE2_le : ∀ x : Fin d → ℝ, star x ⬝ᵥ (E * E) *ᵥ x ≤ RE * (star x ⬝ᵥ x) := by
    intro x
    have hsub := (posSemidef_trace_smul_one_sub' hE2psd).dotProduct_mulVec_nonneg x
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hsub
    have hxx : 0 ≤ star x ⬝ᵥ x := dotProduct_self_nonneg' x
    nlinarith
  have hEhi : ∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ E *ᵥ x ∧ star x ⬝ᵥ E *ᵥ x ≤ RE * (star x ⬝ᵥ x) := by
    intro x
    refine ⟨hE.dotProduct_mulVec_nonneg x, ?_⟩
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (E *ᵥ x)
    have huw : ⟪u, w⟫ = star x ⬝ᵥ E *ᵥ x := inner_toEuclideanLin_eq_dotProduct' x
    have hww : star x ⬝ᵥ (E * E) *ᵥ x = ⟪w, w⟫ := by
      have h1 : star x ⬝ᵥ (E * E) *ᵥ x = star (E *ᵥ x) ⬝ᵥ (E *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1
        ext a
        simp only [vecMul, mulVec, dotProduct, star_trivial]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hba : E b a = E a b :=
          congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z a b) hE.isHermitian.eq
        rw [hba, mul_comm]
      exact h1.trans (inner_self_toLp_eq_dotProduct' (E *ᵥ x)).symm
    have hcs : (star x ⬝ᵥ E *ᵥ x) ^ 2 ≤ (star x ⬝ᵥ x) * (RE * (star x ⬝ᵥ x)) := by
      have h1 : ⟪u, w⟫ * ⟪u, w⟫ ≤ ⟪u, u⟫ * ⟪w, w⟫ := real_inner_mul_inner_self_le u w
      have huu : ⟪u, u⟫ = star x ⬝ᵥ x := inner_self_toLp_eq_dotProduct' x
      rw [huw, huu, ← hww, ← sq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hE2_le x) (dotProduct_self_nonneg' x))
    have hsq : (star x ⬝ᵥ E *ᵥ x) ^ 2 ≤ (RE * (star x ⬝ᵥ x)) ^ 2 := by
      have hxx : 0 ≤ star x ⬝ᵥ x := dotProduct_self_nonneg' x
      nlinarith [sq_nonneg (star x ⬝ᵥ x)]
    have hRExx : 0 ≤ RE * (star x ⬝ᵥ x) := mul_nonneg hREpos.le (dotProduct_self_nonneg' x)
    exact (abs_le_of_sq_le_sq' hsq hRExx).2
  exact entry_abs_le_of_dotProduct_le' hE.isHermitian hREpos.le hEhi i j

private lemma tendsto_trace_cfcSqrt_add_inv {A C : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    Tendsto (fun k : ℕ ↦ (CFC.sqrt (A + ((1 : ℝ) / (k + 1)) • C)).trace)
      atTop (nhds (CFC.sqrt A).trace) := by
  let E : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ CFC.sqrt (A + ((1 : ℝ) / (k + 1)) • C)
  have hE_psd : ∀ k : ℕ, (E k).PosSemidef := fun k ↦ posSemidef_cfcSqrt'
  let RE : ℝ := A.trace + C.trace + 1
  have hRE1 : 1 ≤ RE := by
    have := hA.trace_nonneg
    have := hC.trace_nonneg
    linarith
  let Bbox : Set (Fin d → Fin d → ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-RE) RE
  have hbox_comp : IsCompact Bbox :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hE_mem : ∀ k : ℕ, (fun i j ↦ E k i j) ∈ Bbox := fun k ↦ by
    have hAk_psd : (A + ((1 : ℝ) / (k + 1)) • C).PosSemidef :=
      hA.add (hC.smul (by positivity))
    have hEk_psd : (E k).PosSemidef := hE_psd k
    have hEk_sq : E k * E k = A + ((1 : ℝ) / (k + 1)) • C :=
      CFC.sqrt_mul_sqrt_self _ hAk_psd.nonneg
    have htr : (E k * E k).trace ≤ RE := by
      rw [hEk_sq, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      have hk1 : (1 : ℝ) / (k + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hC_nn := hC.trace_nonneg
      nlinarith
    intro i _ j _
    rw [Set.mem_Icc, ← abs_le]
    exact entry_abs_le_of_trace_sq_le hEk_psd hRE1 htr i j
  by_contra hnt
  rw [tendsto_atTop_nhds] at hnt
  push Not at hnt
  obtain ⟨U, hU_mem, hU_open, hnot⟩ := hnt
  have hsub : ∀ N : ℕ, ∃ k ≥ N, (E k).trace ∉ U := fun N ↦ hnot N
  choose f hf using hsub
  let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev ↦ f (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (hf (φ n + 1)).1
  have hφ_not : ∀ n, (E (φ n)).trace ∉ U := by
    intro n
    induction n with
    | zero => exact (hf 0).2
    | succ n _ => exact (hf (φ n + 1)).2
  obtain ⟨E₀f, _, ψ, hψ_strict, hψ_tend⟩ := hbox_comp.tendsto_subseq (fun n ↦ hE_mem (φ n))
  let E₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.of E₀f
  have hE₀_tend : Tendsto (fun n ↦ E (φ (ψ n))) atTop (nhds E₀) := hψ_tend
  have hE₀_herm : E₀.IsHermitian := by
    have hcl : IsClosed {M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian} := by
      have heq : {M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian} =
          ⋂ i : Fin d, ⋂ j : Fin d, {M | M j i = M i j} := by
        ext M
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian]
        refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
        · have h1 := congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z i j) h
          simpa [Matrix.conjTranspose_apply] using h1
        · ext i j
          simpa [Matrix.conjTranspose_apply] using h i j
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq ((continuous_apply i).comp (continuous_apply j))
          ((continuous_apply j).comp (continuous_apply i))
    exact hcl.mem_of_tendsto hE₀_tend (Filter.Eventually.of_forall fun n ↦
      (hE_psd (φ (ψ n))).isHermitian)
  have hE₀_psd : E₀.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hE₀_herm, fun x ↦ ?_⟩
    have hq : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ star x ⬝ᵥ M *ᵥ x) := by
      simp only [dotProduct, mulVec, star_trivial]
      fun_prop
    exact ge_of_tendsto (hq.continuousAt.tendsto.comp hE₀_tend)
      (Filter.Eventually.of_forall fun n ↦ (hE_psd (φ (ψ n))).dotProduct_mulVec_nonneg x)
  have hE₀_sq : E₀ * E₀ = A := by
    have hlim1 : Tendsto (fun n ↦ E (φ (ψ n)) * E (φ (ψ n))) atTop (nhds (E₀ * E₀)) :=
      hE₀_tend.mul hE₀_tend
    have hcoeff : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((Nat.cast (φ (ψ n)) : ℝ) + 1))
        atTop (nhds 0) := by
      have hnat : Tendsto (fun n ↦ φ (ψ n)) atTop atTop :=
        (hφ_strict.comp hψ_strict).tendsto_atTop
      have hcast : Tendsto (fun n ↦ ((Nat.cast (φ (ψ n)) : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hnat).atTop_add tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp hcast).congr (fun n ↦ (one_div _).symm)
    have hlim2 : Tendsto (fun n ↦ A + ((1 : ℝ) / ((Nat.cast (φ (ψ n)) : ℝ) + 1)) • C)
        atTop (nhds A) := by
      have hsm := hcoeff.smul_const C
      simpa using tendsto_const_nhds.add hsm
    have heq : ∀ n : ℕ, E (φ (ψ n)) * E (φ (ψ n)) =
        A + ((1 : ℝ) / ((Nat.cast (φ (ψ n)) : ℝ) + 1)) • C := fun n ↦ by
      have hAk : (A + ((1 : ℝ) / ((Nat.cast (φ (ψ n)) : ℝ) + 1)) • C).PosSemidef :=
        hA.add (hC.smul (by positivity))
      exact CFC.sqrt_mul_sqrt_self _ hAk.nonneg
    exact tendsto_nhds_unique (hlim1.congr heq) hlim2
  have hE₀_eq : E₀ = CFC.sqrt A := by
    rw [← hE₀_sq]
    exact (CFC.sqrt_mul_self E₀ hE₀_psd.nonneg).symm
  have htr_tend : Tendsto (fun n ↦ (E (φ (ψ n))).trace) atTop (nhds (CFC.sqrt A).trace) := by
    rw [← hE₀_eq]
    have htr_cont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.trace) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
    exact htr_cont.continuousAt.tendsto.comp hE₀_tend
  obtain ⟨N, hN⟩ := (htr_tend.eventually (hU_open.mem_nhds hU_mem)).exists
  exact hφ_not (ψ N) hN

/-- Convexity of `gelbrichMatrixSetPSD S₁ ρ` when `S₁.PosDef` and `0 ≤ ρ`. -/
theorem convex_gelbrichMatrixSetPSD {S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) {ρ : ℝ} (_hρ : 0 ≤ ρ) :
    Convex ℝ (gelbrichMatrixSetPSD S₁ ρ) := by
  intro M₁ hM₁ M₂ hM₂ a b ha hb hab
  refine ⟨(hM₁.1.smul ha).add (hM₂.1.smul hb), ?_⟩
  set R₁ := CFC.sqrt S₁
  have hR₁sq : R₁ * R₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  let M₁k : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ M₁ + ((1 : ℝ) / (k + 1)) • 1
  let M₂k : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ M₂ + ((1 : ℝ) / (k + 1)) • 1
  let Mk : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ a • M₁k k + b • M₂k k
  have hMk_eq : ∀ k : ℕ, Mk k = (a • M₁ + b • M₂) + ((1 : ℝ) / (k + 1)) • 1 := fun k ↦ by
    dsimp only [Mk, M₁k, M₂k]
    rw [smul_add, smul_add, smul_smul, smul_smul]
    calc a • M₁ + (a * ((1 : ℝ) / (k + 1))) • 1 + (b • M₂ + (b * ((1 : ℝ) / (k + 1))) • 1)
        = (a • M₁ + b • M₂) + (a * ((1 : ℝ) / (k + 1)) + b * ((1 : ℝ) / (k + 1))) • 1 := by
          rw [add_smul]; abel
      _ = (a • M₁ + b • M₂) + ((a + b) * ((1 : ℝ) / (k + 1))) • 1 := by rw [← add_mul]
      _ = (a • M₁ + b • M₂) + ((1 : ℝ) / (k + 1)) • 1 := by rw [hab, one_mul]
  let G : Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun M ↦ S₁.trace + M.trace - 2 * (CFC.sqrt (R₁ * M * R₁)).trace
  have hG_tend : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.PosSemidef →
      Tendsto (fun k : ℕ ↦ G (M + ((1 : ℝ) / (k + 1)) • 1)) atTop (nhds (G M)) := by
    intro M hM
    have hconj_eq : ∀ k : ℕ,
        R₁ * (M + ((1 : ℝ) / (k + 1)) • 1) * R₁ =
          R₁ * M * R₁ + ((1 : ℝ) / (k + 1)) • S₁ := fun k ↦ by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hR₁sq]
    have htr_tend : Tendsto (fun k : ℕ ↦ (M + ((1 : ℝ) / (k + 1)) • 1).trace)
        atTop (nhds M.trace) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / (k + 1)) * (d : ℝ)) atTop (nhds 0) := by
        have hc : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using hc.mul_const (d : ℝ)
      have h2 : (fun k : ℕ ↦ (M + ((1 : ℝ) / (k + 1)) • 1).trace) =
          fun k : ℕ ↦ M.trace + ((1 : ℝ) / (k + 1)) * (d : ℝ) := by
        funext k
        simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      rw [h2]
      simpa using tendsto_const_nhds.add h1
    have hsqrt_tend : Tendsto (fun k : ℕ ↦
        (CFC.sqrt (R₁ * (M + ((1 : ℝ) / (k + 1)) • 1) * R₁)).trace)
        atTop (nhds (CFC.sqrt (R₁ * M * R₁)).trace) := by
      simp_rw [hconj_eq]
      exact tendsto_trace_cfcSqrt_add_inv (posSemidef_conj_cfcSqrt' hM) hS₁.posSemidef
    exact (tendsto_const_nhds.add htr_tend).sub (hsqrt_tend.const_mul 2)
  have hle_k : ∀ k : ℕ, G (Mk k) ≤ max (G (M₁k k)) (G (M₂k k)) := by
    intro k
    have hM₁k : (M₁k k).PosDef := by
      rw [show M₁k k = ((1 : ℝ) / (k + 1)) • 1 + M₁ from add_comm _ _]
      exact (Matrix.PosDef.one.smul (by positivity)).add_posSemidef hM₁.1
    have hM₂k : (M₂k k).PosDef := by
      rw [show M₂k k = ((1 : ℝ) / (k + 1)) • 1 + M₂ from add_comm _ _]
      exact (Matrix.PosDef.one.smul (by positivity)).add_posSemidef hM₂.1
    let ρk : ℝ := max (G (M₁k k)) (G (M₂k k))
    have hρk_nn : 0 ≤ ρk := by
      have h0 : 0 ≤ G (M₁k k) := by
        dsimp only [G]
        rw [← entropyRegGelbrich_zero (S := S₁) (S₁ := S₁) (S₂ := M₁k k)]
        exact entropyRegGelbrich_nonneg hS₁ hS₁ hM₁k le_rfl
      exact h0.trans (le_max_left _ _)
    have hm1 : M₁k k ∈ gelbrichMatrixSet S₁ S₁ 0 ρk := by
      refine ⟨hM₁k, ?_⟩
      rw [entropyRegGelbrich_zero]
      exact le_max_left (G (M₁k k)) (G (M₂k k))
    have hm2 : M₂k k ∈ gelbrichMatrixSet S₁ S₁ 0 ρk := by
      refine ⟨hM₂k, ?_⟩
      rw [entropyRegGelbrich_zero]
      exact le_max_right (G (M₁k k)) (G (M₂k k))
    have hconv := convex_gelbrichMatrixSet hS₁ hS₁ le_rfl hρk_nn hm1 hm2 ha hb hab
    have hconv2 := hconv.2
    rw [entropyRegGelbrich_zero] at hconv2
    exact hconv2
  have hLHS : Tendsto (fun k : ℕ ↦ G (Mk k)) atTop (nhds (G (a • M₁ + b • M₂))) := by
    simp_rw [hMk_eq]
    exact hG_tend (a • M₁ + b • M₂) ((hM₁.1.smul ha).add (hM₂.1.smul hb))
  have hRHS : Tendsto (fun k : ℕ ↦ max (G (M₁k k)) (G (M₂k k)))
      atTop (nhds (max (G M₁) (G M₂))) :=
    (hG_tend M₁ hM₁.1).max (hG_tend M₂ hM₂.1)
  have hlim_le : G (a • M₁ + b • M₂) ≤ max (G M₁) (G M₂) :=
    le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall hle_k)
  exact hlim_le.trans (max_le hM₁.2 hM₂.2)

/-- Compactness of `gelbrichMatrixSetPSD S₁ ρ` when `S₁.PosDef`. -/
theorem isCompact_gelbrichMatrixSetPSD {S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (ρ : ℝ) :
    IsCompact (gelbrichMatrixSetPSD S₁ ρ) := by
  by_cases hd : d = 0
  · subst hd
    exact Set.Subsingleton.isCompact fun _ _ _ _ ↦ Subsingleton.elim _ _
  set R₁ := CFC.sqrt S₁
  have hR₁sq : R₁ * R₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  let B : ℝ := 2 * Real.sqrt ((d : ℝ) * S₁.trace)
  let R : ℝ := (Real.sqrt (B ^ 2 + max (ρ - S₁.trace) 0 + 1) + B) ^ 2 + 1
  have hRpos : 0 < R := by positivity
  have hR_bound : ∀ M ∈ gelbrichMatrixSetPSD S₁ ρ, M.trace ≤ R := by
    rintro M ⟨hMpsd, hMle⟩
    have hconj_psd : (R₁ * M * R₁).PosSemidef := posSemidef_conj_cfcSqrt' hMpsd
    have htr_conj : (R₁ * M * R₁).trace ≤ S₁.trace * M.trace := by
      calc (R₁ * M * R₁).trace
          = (R₁ * R₁ * M).trace := by
            rw [Matrix.trace_mul_comm (R₁ * M) R₁, ← Matrix.mul_assoc]
        _ = (S₁ * M).trace := by rw [hR₁sq]
        _ ≤ S₁.trace * M.trace := trace_mul_le_trace_mul_trace' hS₁.posSemidef hMpsd
    have hD_le : (CFC.sqrt (R₁ * M * R₁)).trace ≤
        Real.sqrt ((d : ℝ) * S₁.trace) * Real.sqrt M.trace := by
      calc (CFC.sqrt (R₁ * M * R₁)).trace
          ≤ Real.sqrt ((d : ℝ) * (R₁ * M * R₁).trace) := trace_cfcSqrt_le' hconj_psd
        _ ≤ Real.sqrt ((d : ℝ) * (S₁.trace * M.trace)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htr_conj (Nat.cast_nonneg d))
        _ = Real.sqrt ((d : ℝ) * S₁.trace) * Real.sqrt M.trace := by
            rw [← mul_assoc,
              Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg d) hS₁.posSemidef.trace_nonneg)]
    let u : ℝ := Real.sqrt M.trace
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu2 : u ^ 2 = M.trace := Real.sq_sqrt hMpsd.trace_nonneg
    have hquad : u ^ 2 - B * u ≤ max (ρ - S₁.trace) 0 := by
      have h1 : M.trace - 2 * (CFC.sqrt (R₁ * M * R₁)).trace ≤ ρ - S₁.trace := by linarith
      have h2 : M.trace - B * u ≤ M.trace - 2 * (CFC.sqrt (R₁ * M * R₁)).trace := by
        dsimp only [B, u]; linarith
      exact (h2.trans (h1.trans (le_max_left _ _))).trans_eq' (by rw [hu2])
    have hu_le : u ≤ Real.sqrt (B ^ 2 + max (ρ - S₁.trace) 0 + 1) + B := by
      have hsq : (u - B / 2) ^ 2 ≤ B ^ 2 + max (ρ - S₁.trace) 0 + 1 := by nlinarith
      have hsqrt := abs_le_of_sq_le_sq'
        (hsq.trans (le_of_eq (Real.sq_sqrt (by positivity)).symm)) (Real.sqrt_nonneg _)
      have hB_nn : 0 ≤ B := by positivity
      linarith [hsqrt.2]
    calc M.trace = u ^ 2 := hu2.symm
      _ ≤ (Real.sqrt (B ^ 2 + max (ρ - S₁.trace) 0 + 1) + B) ^ 2 :=
          pow_le_pow_left₀ hu_nn hu_le 2
      _ ≤ R := by dsimp only [R]; linarith
  let RE : ℝ := max 1 (S₁.trace * R + 1)
  have hRE1 : 1 ≤ RE := le_max_left _ _
  have hREpos : 0 < RE := lt_of_lt_of_le one_pos hRE1
  let Dtilde : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
    {p | p.1.IsHermitian ∧ p.2.IsHermitian ∧
      (∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ p.1 *ᵥ x) ∧
      (∀ x : Fin d → ℝ, star x ⬝ᵥ p.1 *ᵥ x ≤ R * (star x ⬝ᵥ x)) ∧
      (∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ p.2 *ᵥ x) ∧
      (∀ x : Fin d → ℝ, star x ⬝ᵥ p.2 *ᵥ x ≤ RE * (star x ⬝ᵥ x)) ∧
      p.2 * p.2 = R₁ * p.1 * R₁ ∧
      S₁.trace + p.1.trace - 2 * p.2.trace ≤ ρ}
  have hDtilde_comp : IsCompact Dtilde := by
    have hquad1 : ∀ x : Fin d → ℝ, Continuous
        (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦ star x ⬝ᵥ p.1 *ᵥ x) := by
      intro x; simp only [dotProduct, mulVec, star_trivial]; fun_prop
    have hquad2 : ∀ x : Fin d → ℝ, Continuous
        (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦ star x ⬝ᵥ p.2 *ᵥ x) := by
      intro x; simp only [dotProduct, mulVec, star_trivial]; fun_prop
    have hclosed : IsClosed Dtilde := by
      have hherm1 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
          p.1.IsHermitian} := by
        have heq : {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ | p.1.IsHermitian} =
            ⋂ i : Fin d, ⋂ j : Fin d, {p | p.1 j i = p.1 i j} := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian]
          refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
          · have h1 := congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z i j) h
            simpa [Matrix.conjTranspose_apply] using h1
          · ext i j
            simpa [Matrix.conjTranspose_apply] using h i j
        rw [heq]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq ((continuous_apply i).comp ((continuous_apply j).comp continuous_fst))
            ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
      have hherm2 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
          p.2.IsHermitian} := by
        have heq : {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ | p.2.IsHermitian} =
            ⋂ i : Fin d, ⋂ j : Fin d, {p | p.2 j i = p.2 i j} := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian]
          refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
          · have h1 := congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z i j) h
            simpa [Matrix.conjTranspose_apply] using h1
          · ext i j
            simpa [Matrix.conjTranspose_apply] using h i j
        rw [heq]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_eq ((continuous_apply i).comp ((continuous_apply j).comp continuous_snd))
            ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
      have h3 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
          ∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ p.1 *ᵥ x} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun x ↦ isClosed_le continuous_const (hquad1 x)
      have h4 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
          ∀ x : Fin d → ℝ, star x ⬝ᵥ p.1 *ᵥ x ≤ R * (star x ⬝ᵥ x)} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun x ↦ isClosed_le (hquad1 x) continuous_const
      have h5 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
          ∀ x : Fin d → ℝ, 0 ≤ star x ⬝ᵥ p.2 *ᵥ x} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun x ↦ isClosed_le continuous_const (hquad2 x)
      have h6 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
          ∀ x : Fin d → ℝ, star x ⬝ᵥ p.2 *ᵥ x ≤ RE * (star x ⬝ᵥ x)} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun x ↦ isClosed_le (hquad2 x) continuous_const
      have h7 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
          p.2 * p.2 = R₁ * p.1 * R₁} :=
        isClosed_eq (continuous_snd.mul continuous_snd)
          ((continuous_const.mul continuous_fst).mul continuous_const)
      have h8 : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
          S₁.trace + p.1.trace - 2 * p.2.trace ≤ ρ} :=
        isClosed_le ((continuous_const.add continuous_fst.matrix_trace).sub
          (continuous_const.mul continuous_snd.matrix_trace)) continuous_const
      exact hherm1.inter (hherm2.inter
        (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
    let Bbox : Set (Matrix (Fin d) (Fin d) ℝ) :=
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-max R RE) (max R RE)
    have hbox_comp : IsCompact Bbox :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : Dtilde ⊆ Bbox ×ˢ Bbox := by
      rintro p ⟨h1, h2, hlo1, hhi1, hlo2, hhi2, _⟩
      refine ⟨?_, ?_⟩
      · intro i _ j _
        rw [Set.mem_Icc, ← abs_le]
        exact (entry_abs_le_of_dotProduct_le' h1 hRpos.le (fun x ↦ ⟨hlo1 x, hhi1 x⟩) i j).trans
          (le_max_left _ _)
      · intro i _ j _
        rw [Set.mem_Icc, ← abs_le]
        exact (entry_abs_le_of_dotProduct_le' h2 hREpos.le (fun x ↦ ⟨hlo2 x, hhi2 x⟩) i j).trans
          (le_max_right _ _)
    exact IsCompact.of_isClosed_subset (hbox_comp.prod hbox_comp) hclosed hsub
  have himg : Prod.fst '' Dtilde = gelbrichMatrixSetPSD S₁ ρ := by
    ext M
    simp only [Set.mem_image, Prod.exists, mem_gelbrichMatrixSetPSD, Dtilde, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, E, ⟨h1, h2, hlo1, _, hlo2, _, hEsq, hg⟩, rfl⟩
      have hMpsd : a.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨h1, hlo1⟩
      have hEpsd : E.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨h2, hlo2⟩
      have hEeq : E = CFC.sqrt (R₁ * a * R₁) := by
        rw [← hEsq]
        exact (CFC.sqrt_mul_self E hEpsd.nonneg).symm
      rw [hEeq] at hg
      exact ⟨hMpsd, hg⟩
    · rintro ⟨hMpsd, hMle⟩
      have hMt : M.trace ≤ R := hR_bound M ⟨hMpsd, hMle⟩
      have hMhi : ∀ x : Fin d → ℝ, star x ⬝ᵥ M *ᵥ x ≤ R * (star x ⬝ᵥ x) := fun x ↦ by
        have hsub := (posSemidef_trace_smul_one_sub' hMpsd).dotProduct_mulVec_nonneg x
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul] at hsub
        have hxx : 0 ≤ star x ⬝ᵥ x := dotProduct_self_nonneg' x
        nlinarith
      have hconj_psd : (R₁ * M * R₁).PosSemidef := posSemidef_conj_cfcSqrt' hMpsd
      set E := CFC.sqrt (R₁ * M * R₁)
      have hEpsd : E.PosSemidef := posSemidef_cfcSqrt'
      have hEsq : E * E = R₁ * M * R₁ := CFC.sqrt_mul_sqrt_self _ hconj_psd.nonneg
      have hEhi : ∀ x : Fin d → ℝ, star x ⬝ᵥ E *ᵥ x ≤ RE * (star x ⬝ᵥ x) := fun x ↦ by
        have hE2_le : ∀ y : Fin d → ℝ, star y ⬝ᵥ (E * E) *ᵥ y ≤ RE * (star y ⬝ᵥ y) := by
          intro y
          have hE2psd : (E * E).PosSemidef := by rw [hEsq]; exact hconj_psd
          have hsub2 := (posSemidef_trace_smul_one_sub' hE2psd).dotProduct_mulVec_nonneg y
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul] at hsub2
          have htr_mul : (R₁ * M * R₁).trace ≤ S₁.trace * M.trace := by
            calc (R₁ * M * R₁).trace
                = (R₁ * R₁ * M).trace := by
                  rw [Matrix.trace_mul_comm (R₁ * M) R₁, ← Matrix.mul_assoc]
              _ = (S₁ * M).trace := by rw [hR₁sq]
              _ ≤ S₁.trace * M.trace := trace_mul_le_trace_mul_trace' hS₁.posSemidef hMpsd
          have h1 : S₁.trace * M.trace ≤ S₁.trace * R :=
            mul_le_mul_of_nonneg_left hMt hS₁.posSemidef.trace_nonneg
          have htrE2 : (E * E).trace ≤ RE := by
            rw [hEsq]
            exact (htr_mul.trans (by linarith)).trans (le_max_right _ _)
          have hyy : 0 ≤ star y ⬝ᵥ y := dotProduct_self_nonneg' y
          nlinarith
        let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
        let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (E *ᵥ x)
        have huw : ⟪u, w⟫ = star x ⬝ᵥ E *ᵥ x := inner_toEuclideanLin_eq_dotProduct' x
        have hww : star x ⬝ᵥ (E * E) *ᵥ x = ⟪w, w⟫ := by
          have h1 : star x ⬝ᵥ (E * E) *ᵥ x = star (E *ᵥ x) ⬝ᵥ (E *ᵥ x) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            congr 1
            ext a
            simp only [vecMul, mulVec, dotProduct, star_trivial]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hba : E b a = E a b :=
              congrArg (fun Z : Matrix (Fin d) (Fin d) ℝ ↦ Z a b) hEpsd.isHermitian.eq
            rw [hba, mul_comm]
          exact h1.trans (inner_self_toLp_eq_dotProduct' (E *ᵥ x)).symm
        have hcs : (star x ⬝ᵥ E *ᵥ x) ^ 2 ≤ (star x ⬝ᵥ x) * (RE * (star x ⬝ᵥ x)) := by
          have h1 : ⟪u, w⟫ * ⟪u, w⟫ ≤ ⟪u, u⟫ * ⟪w, w⟫ := real_inner_mul_inner_self_le u w
          have huu : ⟪u, u⟫ = star x ⬝ᵥ x := inner_self_toLp_eq_dotProduct' x
          rw [huw, huu, ← hww, ← sq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (hE2_le x) (dotProduct_self_nonneg' x))
        have hsq : (star x ⬝ᵥ E *ᵥ x) ^ 2 ≤ (RE * (star x ⬝ᵥ x)) ^ 2 := by
          have hxx : 0 ≤ star x ⬝ᵥ x := dotProduct_self_nonneg' x
          nlinarith [sq_nonneg (star x ⬝ᵥ x)]
        exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hREpos.le (dotProduct_self_nonneg' x))).2
      exact ⟨M, E, ⟨hMpsd.isHermitian, hEpsd.isHermitian, hMpsd.dotProduct_mulVec_nonneg, hMhi,
        hEpsd.dotProduct_mulVec_nonneg, hEhi, hEsq, hMle⟩, rfl⟩
  rw [← himg]
  exact hDtilde_comp.image continuous_fst

/-- Every positive-semidefinite matrix `M ∈ gelbrichMatrixSetPSD S₁ ρ` is majorized in the
Loewner order (`(M' - M).PosSemidef`) by a strictly positive-definite
`M' ∈ gelbrichMatrixSet S S₁ 0 ρ`. -/
theorem exists_posDef_ge_of_mem_gelbrichMatrixSetPSD
    {S S₁ : Matrix (Fin d) (Fin d) ℝ} (_hS : S.PosDef) (hS₁ : S₁.PosDef)
    {ρ : ℝ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ gelbrichMatrixSetPSD S₁ ρ) :
    ∃ M' ∈ gelbrichMatrixSet S S₁ 0 ρ, (M' - M).PosSemidef := by
  by_cases hMpd : M.PosDef
  · refine ⟨M, ⟨hMpd, ?_⟩, ?_⟩
    · simpa [entropyRegGelbrich_zero] using hM.2
    · rw [sub_self]; exact Matrix.PosSemidef.zero
  set R₁ := CFC.sqrt S₁
  have hR₁pd : R₁.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
    ⟨CFC.sqrt_nonneg S₁, hS₁.isStrictlyPositive.isUnit_cfcSqrt S₁⟩
  have hR₁sq : R₁ * R₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hR₁inv_l : R₁⁻¹ * R₁ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR₁pd.det_pos.ne')
  have hR₁inv_r : R₁ * R₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR₁pd.det_pos.ne')
  have hconj_posDef : ∀ X : Matrix (Fin d) (Fin d) ℝ,
      (R₁ * X * R₁).PosDef → X.PosDef := by
    intro X hXpd
    have hXeq : X = R₁⁻¹ * (R₁ * X * R₁) * R₁⁻¹ := by
      calc X = (R₁⁻¹ * R₁) * X * (R₁ * R₁⁻¹) := by
            rw [hR₁inv_l, hR₁inv_r, Matrix.one_mul, Matrix.mul_one]
        _ = R₁⁻¹ * (R₁ * X * R₁) * R₁⁻¹ := by simp only [Matrix.mul_assoc]
    rw [hXeq, Matrix.posDef_iff_dotProduct_mulVec]
    have hR₁invH : R₁⁻¹.IsHermitian := by simpa using hR₁pd.isHermitian.inv
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hR₁invH.eq, hXpd.isHermitian.eq]
      simp only [Matrix.mul_assoc]
    · have hmul : R₁⁻¹ *ᵥ x ≠ 0 := by
        intro h0
        have := congrArg (R₁ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, hR₁inv_r, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact hx this
      have hquad : star x ⬝ᵥ (R₁⁻¹ * (R₁ * X * R₁) * R₁⁻¹) *ᵥ x =
          star (R₁⁻¹ *ᵥ x) ⬝ᵥ (R₁ * X * R₁) *ᵥ (R₁⁻¹ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
        have hR₁invT : R₁⁻¹ᵀ = R₁⁻¹ := by simpa using hR₁invH.eq
        rw [hR₁invT, star_trivial, star_trivial]
      rw [hquad]
      exact hXpd.dotProduct_mulVec_pos hmul
  set A := R₁ * M * R₁
  have hApsd : A.PosSemidef := posSemidef_conj_cfcSqrt' hM.1
  have hAnotpd : ¬ A.PosDef := fun hApd ↦ hMpd (hconj_posDef M hApd)
  let b := hApsd.isHermitian.eigenvectorBasis
  let ev := hApsd.isHermitian.eigenvalues
  have hev_nn : ∀ i : Fin d, 0 ≤ ev i :=
    (hApsd.isHermitian.posSemidef_iff_eigenvalues_nonneg).mp hApsd
  let Z : Finset (Fin d) := Finset.univ.filter fun i ↦ ev i = 0
  have hZ_ne : Z.Nonempty := by
    by_contra hZ_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hZ_empty
    have hev_pos : ∀ i : Fin d, 0 < ev i := fun i ↦ by
      have hne : ev i ≠ 0 := by
        intro h0
        have : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
        rw [hZ_empty] at this
        exact Finset.notMem_empty i this
      exact lt_of_le_of_ne (hev_nn i) hne.symm
    exact hAnotpd (hApsd.isHermitian.posDef_iff_eigenvalues_pos.mpr hev_pos)
  let v : Fin d → Fin d → ℝ := fun i ↦ ⇑(b i)
  let P : Fin d → Matrix (Fin d) (Fin d) ℝ := fun i ↦ Matrix.of fun a c ↦ v i a * v i c
  have hP_psd : ∀ i, (P i).PosSemidef := fun i ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext a c; simp [P, mul_comm]
    · have hdot : star x ⬝ᵥ (P i) *ᵥ x = (v i ⬝ᵥ x) ^ 2 := by
        simp only [dotProduct, mulVec, P, Matrix.of_apply, star_trivial, sq]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      rw [hdot]; exact sq_nonneg _
  have hv_ortho : ∀ i j : Fin d, v i ⬝ᵥ v j = if i = j then 1 else 0 := fun i j ↦ by
    have ho := orthonormal_iff_ite.mp b.orthonormal i j
    have hdot : ⟪b i, b j⟫ = v i ⬝ᵥ v j := by
      simp [PiLp.inner_apply, v, dotProduct, mul_comm]
    rw [← hdot]
    exact ho
  have hP_mulVec : ∀ i j : Fin d, (P i) *ᵥ v j = if i = j then v i else 0 := fun i j ↦ by
    ext a
    change (∑ c, v i a * v i c * v j c) = (if i = j then v i else 0) a
    have hsum : ∑ c, v i a * v i c * v j c = v i a * (v i ⬝ᵥ v j) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsum, hv_ortho i j]
    split_ifs <;> simp
  have hP_mul : ∀ i j : Fin d, P i * P j = if i = j then P i else 0 := fun i j ↦ by
    ext a c
    simp only [Matrix.mul_apply, P, Matrix.of_apply]
    have hsum : ∑ k, v i a * v i k * (v j k * v j c) = v i a * (v i ⬝ᵥ v j) * v j c := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, hv_ortho i j]
    split_ifs with hij
    · subst hij; simp
    · simp
  have hP_trace : ∀ i : Fin d, (P i).trace = 1 := fun i ↦ by
    simpa [Matrix.trace, P, dotProduct] using hv_ortho i i
  have hsum_mulVec : ∀ (s : Finset (Fin d)) (f : Fin d → Matrix (Fin d) (Fin d) ℝ)
      (x : Fin d → ℝ), (∑ i ∈ s, f i) *ᵥ x = ∑ i ∈ s, (f i) *ᵥ x := by
    intro s f x
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hbasis_span : ∀ (K : Matrix (Fin d) (Fin d) ℝ),
      (∀ j : Fin d, K *ᵥ v j = 0) → K = 0 := by
    intro K hKv
    have hx : ∀ x : Fin d → ℝ, K *ᵥ x = 0 := fun x ↦ by
      let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      have hu : u = ∑ j : Fin d, ⟪b j, u⟫ • b j := (b.sum_repr' u).symm
      have hx_eq : x = ∑ j : Fin d, ⟪b j, u⟫ • v j := by
        ext a
        have := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z a) hu
        simpa [u, v] using this
      rw [hx_eq]
      have hKsum : ∀ (s : Finset (Fin d)) (c : Fin d → ℝ),
          K *ᵥ (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j • (K *ᵥ v j) := by
        intro s c
        induction s using Finset.induction with
        | empty => simp [Matrix.mulVec_zero]
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, Matrix.mulVec_add,
            Matrix.mulVec_smul, ih]
      rw [hKsum]
      simp [hKv]
    ext a c
    have := congrFun (hx (Pi.single c 1)) a
    simpa [Matrix.mulVec_single] using this
  have hA_eq : A = ∑ i : Fin d, ev i • P i := by
    apply sub_eq_zero.mp
    apply hbasis_span
    intro j
    rw [Matrix.sub_mulVec, hsum_mulVec]
    have h1 : A *ᵥ v j = ev j • v j := hApsd.isHermitian.mulVec_eigenvectorBasis j
    have h2 : ∑ i : Fin d, (ev i • P i) *ᵥ v j = ev j • v j := by
      simp [Matrix.smul_mulVec, hP_mulVec]
    change A *ᵥ v j - ∑ i : Fin d, (ev i • P i) *ᵥ v j = 0
    rw [h1, h2, sub_self]
  let Pker : Matrix (Fin d) (Fin d) ℝ := ∑ i ∈ Z, P i
  have hPker_psd : Pker.PosSemidef := by
    have : ∀ s : Finset (Fin d), (∑ i ∈ s, P i).PosSemidef := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (hP_psd a).add ih
    exact this Z
  let Δ : Matrix (Fin d) (Fin d) ℝ := R₁⁻¹ * Pker * R₁⁻¹
  have hΔ_psd : Δ.PosSemidef := by
    have h : (R₁⁻¹ * Pker * R₁⁻¹ᴴ).PosSemidef := hPker_psd.mul_mul_conjTranspose_same R₁⁻¹
    have hR₁invH : R₁⁻¹ᴴ = R₁⁻¹ := by simpa using hR₁pd.isHermitian.inv.eq
    rwa [hR₁invH] at h
  let δ : ℝ := min 1 (1 / (Δ.trace + 1) ^ 2)
  have hδpos : 0 < δ := by
    have htr_nn := hΔ_psd.trace_nonneg
    positivity
  let M' : Matrix (Fin d) (Fin d) ℝ := M + δ • Δ
  have hM'_ge : (M' - M).PosSemidef := by
    simpa [M'] using hΔ_psd.smul hδpos.le
  have hconj_M' : R₁ * M' * R₁ = A + δ • Pker := by
    calc R₁ * (M + δ • Δ) * R₁
        = R₁ * M * R₁ + δ • (R₁ * (R₁⁻¹ * Pker * R₁⁻¹) * R₁) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = A + δ • Pker := by
          congr 2
          calc R₁ * (R₁⁻¹ * Pker * R₁⁻¹) * R₁
              = (R₁ * R₁⁻¹) * Pker * (R₁⁻¹ * R₁) := by simp only [Matrix.mul_assoc]
            _ = Pker := by rw [hR₁inv_r, hR₁inv_l, Matrix.one_mul, Matrix.mul_one]
  let f' : Fin d → ℝ := fun i ↦ if i ∈ Z then Real.sqrt δ else Real.sqrt (ev i)
  let E' : Matrix (Fin d) (Fin d) ℝ := ∑ i : Fin d, f' i • P i
  have hf'_pos : ∀ i : Fin d, 0 < f' i := fun i ↦ by
    dsimp only [f']
    split_ifs with hi
    · exact Real.sqrt_pos.mpr hδpos
    · have hne : ev i ≠ 0 := fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
      exact Real.sqrt_pos.mpr (lt_of_le_of_ne (hev_nn i) hne.symm)
  have hE'_psd : E'.PosSemidef := by
    have : ∀ s : Finset (Fin d), (∑ i ∈ s, f' i • P i).PosSemidef := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((hP_psd a).smul (hf'_pos a).le).add ih
    exact this Finset.univ
  have hE'_sq : E' * E' = R₁ * M' * R₁ := by
    rw [hconj_M']
    have hlhs : E' * E' = ∑ i : Fin d, (f' i ^ 2) • P i := by
      simp only [E', Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ∑ j : Fin d, (f' i * f' j) • (P j * P i) = (f' i ^ 2) • P i := by
        simp [hP_mul, sq]
      exact hterm
    have hrhs : A + δ • Pker = ∑ i : Fin d, (if i ∈ Z then δ else ev i) • P i := by
      rw [hA_eq]
      dsimp only [Pker]
      rw [Finset.smul_sum]
      have hPker_eq : ∑ i ∈ Z, δ • P i = ∑ i : Fin d, if i ∈ Z then δ • P i else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp
      rw [hPker_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ Z
      · have hev0 : ev i = 0 := (Finset.mem_filter.mp hi).2
        simp [hi, hev0]
      · simp [hi]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f']
    split_ifs with hi
    · rw [Real.sq_sqrt hδpos.le]
    · rw [Real.sq_sqrt (hev_nn i)]
  have hconj_M'_pd : (R₁ * M' * R₁).PosDef := by
    rw [← hE'_sq, Matrix.posDef_iff_dotProduct_mulVec]
    have hE2H : (E' * E').IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hE'_psd.isHermitian.eq]
    refine ⟨hE2H, fun x hx ↦ ?_⟩
    have hEx_ne : E' *ᵥ x ≠ 0 := by
      intro h0
      have hvx0 : ∀ j : Fin d, v j ⬝ᵥ x = 0 := fun j ↦ by
        have hEj : E' *ᵥ v j = f' j • v j := by
          simp [E', hsum_mulVec, Matrix.smul_mulVec, hP_mulVec]
        have hdot0 : v j ⬝ᵥ (E' *ᵥ x) = 0 := by rw [h0, dotProduct_zero]
        have hsym : v j ⬝ᵥ (E' *ᵥ x) = (E' *ᵥ v j) ⬝ᵥ x := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          have hE'T : E'ᵀ = E' := by simpa using hE'_psd.isHermitian.eq
          rw [hE'T]
        rw [hsym, hEj, smul_dotProduct, smul_eq_mul] at hdot0
        exact (mul_eq_zero.mp hdot0).resolve_left (hf'_pos j).ne'
      apply hx
      let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      have hu : u = ∑ j : Fin d, ⟪b j, u⟫ • b j := (b.sum_repr' u).symm
      have hu0 : u = 0 := by
        rw [hu]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hinner : ⟪b j, u⟫ = v j ⬝ᵥ x := by
          simp [PiLp.inner_apply, u, v, dotProduct, mul_comm]
        rw [hinner, hvx0 j, zero_smul]
      ext a
      exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z a) hu0
    have hquad : star x ⬝ᵥ (E' * E') *ᵥ x = star (E' *ᵥ x) ⬝ᵥ (E' *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hE'T : E'ᵀ = E' := by simpa using hE'_psd.isHermitian.eq
      rw [hE'T, star_trivial, star_trivial]
    rw [hquad]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hEx_ne
    have hnn : ∀ j : Fin d, 0 ≤ star (E' *ᵥ x) j * (E' *ᵥ x) j := fun j ↦ by
      simp only [star_trivial]; exact mul_self_nonneg _
    have hpos_i : 0 < star (E' *ᵥ x) i * (E' *ᵥ x) i := by
      simp only [star_trivial]; exact mul_self_pos.mpr hi
    exact Finset.sum_pos' (fun j _ ↦ hnn j) ⟨i, Finset.mem_univ i, hpos_i⟩
  have hM'_pd : M'.PosDef := hconj_posDef M' hconj_M'_pd
  let E₀ : Matrix (Fin d) (Fin d) ℝ := ∑ i : Fin d, Real.sqrt (ev i) • P i
  have hE₀_psd : E₀.PosSemidef := by
    have : ∀ s : Finset (Fin d), (∑ i ∈ s, Real.sqrt (ev i) • P i).PosSemidef := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((hP_psd a).smul (Real.sqrt_nonneg _)).add ih
    exact this Finset.univ
  have hE₀_sq : E₀ * E₀ = A := by
    have hlhs : E₀ * E₀ = ∑ i : Fin d, (Real.sqrt (ev i) ^ 2) • P i := by
      simp only [E₀, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ∑ j : Fin d, (Real.sqrt (ev i) * Real.sqrt (ev j)) • (P j * P i) =
          (Real.sqrt (ev i) ^ 2) • P i := by
        simp [hP_mul, sq]
      exact hterm
    rw [hlhs, hA_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.sq_sqrt (hev_nn i)]
  have hsqrt_A : CFC.sqrt A = E₀ := by
    rw [← hE₀_sq]
    exact CFC.sqrt_mul_self E₀ hE₀_psd.nonneg
  have hsqrt_M' : CFC.sqrt (R₁ * M' * R₁) = E' := by
    rw [← hE'_sq]
    exact CFC.sqrt_mul_self E' hE'_psd.nonneg
  have htr_E' : E'.trace = (CFC.sqrt A).trace + (Z.card : ℝ) * Real.sqrt δ := by
    rw [hsqrt_A]
    have htr1 : E'.trace = ∑ i : Fin d, f' i := by
      simp only [E', Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hP_trace, mul_one]
    have htr0 : E₀.trace = ∑ i : Fin d, Real.sqrt (ev i) := by
      simp only [E₀, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hP_trace, mul_one]
    rw [htr1, htr0]
    have hdiff : ∑ i : Fin d, f' i - ∑ i : Fin d, Real.sqrt (ev i) =
        ∑ i : Fin d, if i ∈ Z then Real.sqrt δ else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f']
      by_cases hi : i ∈ Z
      · have hev0 : ev i = 0 := (Finset.mem_filter.mp hi).2
        simp [hi, hev0]
      · simp [hi]
    have hsumZ : ∑ i : Fin d, (if i ∈ Z then Real.sqrt δ else 0) =
        (Z.card : ℝ) * Real.sqrt δ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    linarith
  have htr_M' : M'.trace = M.trace + δ * Δ.trace := by
    simp [M', Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hZcard : (1 : ℝ) ≤ (Z.card : ℝ) := by
    exact_mod_cast hZ_ne.card_pos
  have hdelta_le : δ ≤ 1 / (Δ.trace + 1) ^ 2 := min_le_right _ _
  have hsqrt_delta_le : Real.sqrt δ ≤ 1 / (Δ.trace + 1) := by
    calc Real.sqrt δ
        ≤ Real.sqrt (1 / (Δ.trace + 1) ^ 2) := Real.sqrt_le_sqrt hdelta_le
      _ = 1 / (Δ.trace + 1) := by
          have htr_nn := hΔ_psd.trace_nonneg
          rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by linarith), one_div]
  have hshrink : δ * Δ.trace - 2 * ((Z.card : ℝ) * Real.sqrt δ) ≤ 0 := by
    have htr_nn := hΔ_psd.trace_nonneg
    have h1 : Real.sqrt δ * Δ.trace ≤ Δ.trace / (Δ.trace + 1) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hsqrt_delta_le htr_nn |>.trans_eq (mul_comm _ _)
    have h2 : Δ.trace / (Δ.trace + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have h3 : Real.sqrt δ * Δ.trace - 2 * (Z.card : ℝ) ≤ 0 := by linarith
    have h4 : δ * Δ.trace - 2 * ((Z.card : ℝ) * Real.sqrt δ) =
        Real.sqrt δ * (Real.sqrt δ * Δ.trace - 2 * (Z.card : ℝ)) := by
      calc δ * Δ.trace - 2 * ((Z.card : ℝ) * Real.sqrt δ)
          = (Real.sqrt δ * Real.sqrt δ) * Δ.trace - 2 * ((Z.card : ℝ) * Real.sqrt δ) := by
            rw [Real.mul_self_sqrt hδpos.le]
        _ = Real.sqrt δ * (Real.sqrt δ * Δ.trace - 2 * (Z.card : ℝ)) := by ring
    rw [h4]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h3
  refine ⟨M', ⟨hM'_pd, ?_⟩, hM'_ge⟩
  rw [entropyRegGelbrich_zero, hsqrt_M', htr_M', htr_E']
  have hM_bound : S₁.trace + M.trace - 2 * (CFC.sqrt A).trace ≤ ρ := hM.2
  linarith

end ZeroRegClosure

section StackedZeroClosure

variable {T d m p : ℕ}

/-- Positive-semidefinite closure of the stacked process-noise covariance set `covMatrixSetW`
at `ε = 0`. -/
def covMatrixSetWPSD (Xhat₀ : Matrix (Fin d) (Fin d) ℝ)
    (What : Fin T → Matrix (Fin d) (Fin d) ℝ) (ρ₀ : ℝ) (ρw : Fin T → ℝ) :
    Set (Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ) :=
  { Wmat | ∃ X₀ W, X₀ ∈ gelbrichMatrixSetPSD Xhat₀ ρ₀ ∧
    (∀ t, W t ∈ gelbrichMatrixSetPSD (What t) (ρw t)) ∧ Wmat = stackedCovW X₀ W }

@[simp] theorem mem_covMatrixSetWPSD {Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ} {ρ₀ : ℝ} {ρw : Fin T → ℝ}
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ} :
    Wmat ∈ covMatrixSetWPSD Xhat₀ What ρ₀ ρw ↔
      ∃ X₀ W, X₀ ∈ gelbrichMatrixSetPSD Xhat₀ ρ₀ ∧
        (∀ t, W t ∈ gelbrichMatrixSetPSD (What t) (ρw t)) ∧ Wmat = stackedCovW X₀ W := Iff.rfl

/-- Positive-semidefinite closure of the stacked measurement-noise covariance set `covMatrixSetV`
at `ε = 0`. -/
def covMatrixSetVPSD (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ) (ρv : Fin T → ℝ) :
    Set (Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) :=
  { Vmat | ∃ V, (∀ t, V t ∈ gelbrichMatrixSetPSD (Vhat t) (ρv t)) ∧ Vmat = stackedCovV V }

@[simp] theorem mem_covMatrixSetVPSD {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ} {ρv : Fin T → ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ} :
    Vmat ∈ covMatrixSetVPSD Vhat ρv ↔
      ∃ V, (∀ t, V t ∈ gelbrichMatrixSetPSD (Vhat t) (ρv t)) ∧ Vmat = stackedCovV V := Iff.rfl

/-- Inclusion of `covMatrixSetW` at `ε = 0` into `covMatrixSetWPSD`. -/
theorem covMatrixSetW_zero_subset_covMatrixSetWPSD
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (ρ₀ : ℝ) (ρw : Fin T → ℝ) :
    covMatrixSetW Sx Sw Xhat₀ What 0 ρ₀ ρw ⊆ covMatrixSetWPSD Xhat₀ What ρ₀ ρw := by
  rintro Wmat ⟨X₀, W, hX₀, hWt, rfl⟩
  exact ⟨X₀, W, gelbrichMatrixSet_zero_subset_gelbrichMatrixSetPSD Sx Xhat₀ ρ₀ hX₀,
    fun t ↦ gelbrichMatrixSet_zero_subset_gelbrichMatrixSetPSD Sw (What t) (ρw t) (hWt t), rfl⟩

/-- Inclusion of `covMatrixSetV` at `ε = 0` into `covMatrixSetVPSD`. -/
theorem covMatrixSetV_zero_subset_covMatrixSetVPSD
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ρv : Fin T → ℝ) :
    covMatrixSetV Sv Vhat 0 ρv ⊆ covMatrixSetVPSD Vhat ρv := by
  rintro Vmat ⟨V, hVt, rfl⟩
  exact ⟨V, fun t ↦ gelbrichMatrixSet_zero_subset_gelbrichMatrixSetPSD Sv (Vhat t) (ρv t) (hVt t),
    rfl⟩

/-- Every matrix in `covMatrixSetWPSD` is positive semidefinite. -/
theorem posSemidef_of_mem_covMatrixSetWPSD {Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ} {ρ₀ : ℝ} {ρw : Fin T → ℝ}
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    (hW : Wmat ∈ covMatrixSetWPSD Xhat₀ What ρ₀ ρw) : Wmat.PosSemidef := by
  obtain ⟨X₀, W, hX₀, hWt, rfl⟩ := hW
  exact posSemidef_stackedR (Fin.cases hX₀.1 fun t ↦ (hWt t).1)

/-- Every matrix in `covMatrixSetVPSD` is positive semidefinite. -/
theorem posSemidef_of_mem_covMatrixSetVPSD {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    {ρv : Fin T → ℝ} {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hV : Vmat ∈ covMatrixSetVPSD Vhat ρv) : Vmat.PosSemidef := by
  obtain ⟨V, hVt, rfl⟩ := hV
  exact posSemidef_stackedR fun t ↦ (hVt t).1

private lemma covMatrixSetWPSD_eq_image (Xhat₀ : Matrix (Fin d) (Fin d) ℝ)
    (What : Fin T → Matrix (Fin d) (Fin d) ℝ) (ρ₀ : ℝ) (ρw : Fin T → ℝ) :
    covMatrixSetWPSD Xhat₀ What ρ₀ ρw =
      stackedCovWLinear T d ''
        (gelbrichMatrixSetPSD Xhat₀ ρ₀ ×ˢ
          Set.univ.pi fun t ↦ gelbrichMatrixSetPSD (What t) (ρw t)) := by
  ext Wmat
  simp only [mem_covMatrixSetWPSD, Set.mem_image, Set.mem_prod, Set.mem_pi, Set.mem_univ,
    true_implies, Prod.exists, stackedCovWLinear_apply]
  constructor
  · rintro ⟨X₀, W, hX₀, hW, rfl⟩; exact ⟨X₀, W, ⟨hX₀, hW⟩, rfl⟩
  · rintro ⟨X₀, W, ⟨hX₀, hW⟩, rfl⟩; exact ⟨X₀, W, hX₀, hW, rfl⟩

private lemma covMatrixSetVPSD_eq_image (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ρv : Fin T → ℝ) :
    covMatrixSetVPSD Vhat ρv =
      stackedCovVLinear T p '' Set.univ.pi fun t ↦ gelbrichMatrixSetPSD (Vhat t) (ρv t) := by
  ext Vmat
  simp only [mem_covMatrixSetVPSD, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies,
    stackedCovVLinear_apply]
  constructor
  · rintro ⟨V, hV, rfl⟩; exact ⟨V, hV, rfl⟩
  · rintro ⟨V, hV, rfl⟩; exact ⟨V, hV, rfl⟩

/-- Convexity of `covMatrixSetWPSD`. -/
theorem convex_covMatrixSetWPSD {Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef)
    {ρ₀ : ℝ} {ρw : Fin T → ℝ} (hρ₀ : 0 ≤ ρ₀) (hρw : ∀ t, 0 ≤ ρw t) :
    Convex ℝ (covMatrixSetWPSD Xhat₀ What ρ₀ ρw) := by
  rw [covMatrixSetWPSD_eq_image]
  exact ((convex_gelbrichMatrixSetPSD hXhat₀ hρ₀).prod
    (convex_pi fun t _ ↦ convex_gelbrichMatrixSetPSD (hWhat t) (hρw t))).linear_image
    (stackedCovWLinear T d)

/-- Convexity of `covMatrixSetVPSD`. -/
theorem convex_covMatrixSetVPSD {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hVhat : ∀ t, (Vhat t).PosDef) {ρv : Fin T → ℝ} (hρv : ∀ t, 0 ≤ ρv t) :
    Convex ℝ (covMatrixSetVPSD Vhat ρv) := by
  rw [covMatrixSetVPSD_eq_image]
  exact (convex_pi fun t _ ↦ convex_gelbrichMatrixSetPSD (hVhat t) (hρv t)).linear_image
    (stackedCovVLinear T p)

/-- Compactness of `covMatrixSetWPSD`. -/
theorem isCompact_covMatrixSetWPSD {Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (ρ₀ : ℝ) (ρw : Fin T → ℝ) :
    IsCompact (covMatrixSetWPSD Xhat₀ What ρ₀ ρw) := by
  rw [covMatrixSetWPSD_eq_image]
  exact ((isCompact_gelbrichMatrixSetPSD hXhat₀ ρ₀).prod
    (isCompact_univ_pi fun t ↦ isCompact_gelbrichMatrixSetPSD (hWhat t) (ρw t))).image
    (stackedCovWLinear T d).continuous_of_finiteDimensional

/-- Compactness of `covMatrixSetVPSD`. -/
theorem isCompact_covMatrixSetVPSD {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hVhat : ∀ t, (Vhat t).PosDef) (ρv : Fin T → ℝ) :
    IsCompact (covMatrixSetVPSD Vhat ρv) := by
  rw [covMatrixSetVPSD_eq_image]
  exact (isCompact_univ_pi fun t ↦ isCompact_gelbrichMatrixSetPSD (hVhat t) (ρv t)).image
    (stackedCovVLinear T p).continuous_of_finiteDimensional

/-- Every matrix in `covMatrixSetWPSD` is majorized in the Loewner order by a strictly
positive-definite matrix in `covMatrixSetW Sx Sw Xhat₀ What 0 ρ₀ ρw`. -/
theorem exists_posDef_ge_of_mem_covMatrixSetWPSD
    {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ} {What : Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef)
    {ρ₀ : ℝ} {ρw : Fin T → ℝ} {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    (hW : Wmat ∈ covMatrixSetWPSD Xhat₀ What ρ₀ ρw) :
    ∃ Wmat' ∈ covMatrixSetW Sx Sw Xhat₀ What 0 ρ₀ ρw, (Wmat' - Wmat).PosSemidef := by
  obtain ⟨X₀, W, hX₀, hWt, rfl⟩ := hW
  obtain ⟨X₀', hX₀', hX₀_sub⟩ := exists_posDef_ge_of_mem_gelbrichMatrixSetPSD hSx hXhat₀ hX₀
  have hW_ex : ∀ t : Fin T, ∃ M' ∈ gelbrichMatrixSet Sw (What t) 0 (ρw t),
      (M' - W t).PosSemidef := fun t ↦
    exists_posDef_ge_of_mem_gelbrichMatrixSetPSD hSw (hWhat t) (hWt t)
  choose W' hW'_mem hW'_sub using hW_ex
  refine ⟨stackedCovW X₀' W', ⟨X₀', W', hX₀', hW'_mem, rfl⟩, ?_⟩
  have hsub : stackedCovW X₀' W' - stackedCovW X₀ W = stackedCovW (X₀' - X₀) (W' - W) :=
    ((stackedCovWLinear T d).map_sub (X₀', W') (X₀, W)).symm
  rw [hsub]
  exact posSemidef_stackedR (Fin.cases hX₀_sub hW'_sub)

/-- Every matrix in `covMatrixSetVPSD` is majorized in the Loewner order by a strictly
positive-definite matrix in `covMatrixSetV Sv Vhat 0 ρv`. -/
theorem exists_posDef_ge_of_mem_covMatrixSetVPSD
    {Sv : Matrix (Fin p) (Fin p) ℝ} {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hSv : Sv.PosDef) (hVhat : ∀ t, (Vhat t).PosDef) {ρv : Fin T → ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hV : Vmat ∈ covMatrixSetVPSD Vhat ρv) :
    ∃ Vmat' ∈ covMatrixSetV Sv Vhat 0 ρv, (Vmat' - Vmat).PosSemidef := by
  obtain ⟨V, hVt, rfl⟩ := hV
  have hV_ex : ∀ t : Fin T, ∃ M' ∈ gelbrichMatrixSet Sv (Vhat t) 0 (ρv t),
      (M' - V t).PosSemidef := fun t ↦
    exists_posDef_ge_of_mem_gelbrichMatrixSetPSD hSv (hVhat t) (hVt t)
  choose V' hV'_mem hV'_sub using hV_ex
  refine ⟨stackedCovV V', ⟨V', hV'_mem, rfl⟩, ?_⟩
  have hsub : stackedCovV V' - stackedCovV V = stackedCovV (V' - V) :=
    ((stackedCovVLinear T p).map_sub V' V).symm
  rw [hsub]
  exact posSemidef_stackedR hV'_sub

/-- Loewner-order monotonicity of `traceObjective plant Q R U q · ·` in `(Wmat, Vmat)` when
`Q t ⪰ 0` and `R t ⪰ 0`. -/
theorem traceObjective_mono_of_posSemidef (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) (q : EuclideanSpace ℝ (Fin T × Fin m))
    {W₁ W₂ : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {V₁ V₂ : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : (W₂ - W₁).PosSemidef) (hV : (V₂ - V₁).PosSemidef) :
    traceObjective plant Q R U q W₁ V₁ ≤ traceObjective plant Q R U q W₂ V₂ := by
  have h1 : 0 ≤ (traceMatrixF1 plant Q R U * (W₂ - W₁)).trace :=
    trace_mul_nonneg_of_posSemidef (posSemidef_traceMatrixF1 plant Q R hQ hR U) hW
  have h2 : 0 ≤ (traceMatrixF2 plant Q R U * (V₂ - V₁)).trace :=
    trace_mul_nonneg_of_posSemidef (posSemidef_traceMatrixF2 plant Q R hQ hR U) hV
  rw [Matrix.mul_sub, Matrix.trace_sub] at h1 h2
  simp only [traceObjective_def]
  linarith

end StackedZeroClosure

end
attribute [nolint defsWithUnderscore] gelbrichMatrixSetPSD covMatrixSetWPSD covMatrixSetVPSD

end Papers.arxiv_2509_00956
