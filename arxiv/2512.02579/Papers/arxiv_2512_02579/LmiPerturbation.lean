module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesus-Pablo Toledo-Zucco, Frédéric
   Gouaisbaut, Gaetan Chapput, "Reduced-order Smith predictor for state feedback control with
   guaranteed stability", arXiv:2512.02579 (v1), https://arxiv.org/abs/2512.02579. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2512_02579.LmiCertificates
import Mathlib.Tactic

/-!
# Perturbation Bounds, Scaled Power Chains, and Gram-Matrix Positivity for LMI Certificates

This module provides:
1. Fast scaled integer power chains (`isApproxPowList`) and entrywise error propagation bounds for
   approximate matrix exponential powers `E_δ^m` and hat-basis gain approximations `K₁`, `K₂`.
2. Gain-parameterized closed-loop LMI matrix `matrixLambdaOfGains` together with an explicit
   Lipschitz perturbation bound (`abs_matrixLambdaOfGains_sub_le`).
3. Fast integer `List (List Int)` Gram-matrix plus diagonal positivity verification
   (`isGramAddDiagRows`, `posDef_of_intGramAddDiag`) and Cauchy–Schwarz matrix-norm perturbation
   positivity (`posDef_of_entrywise_near_posDefLower`).
-/

public section

namespace Papers.arxiv_2512_02579

open Finset Matrix

private theorem mat3Z_toMatrix_eq (M : Mat3Z) :
    M.toMatrix = Matrix.of fun i j ↦ (M.entry i j : ℝ) := rfl

private theorem mat3Z_entry_eq (M : Mat3Z) (i j : Fin 3) :
    M.entry i j =
      if i.val = 0 then (if j.val = 0 then M.m00 else if j.val = 1 then M.m01 else M.m02)
      else if i.val = 1 then (if j.val = 0 then M.m10 else if j.val = 1 then M.m11 else M.m12)
      else (if j.val = 0 then M.m20 else if j.val = 1 then M.m21 else M.m22) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem gainK2_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) :
    gainK2 A K D = K * NormedSpace.exp (D • A) := rfl

private theorem gainK1_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ) :
    gainK1 A B K D N = Matrix.of fun _ j ↦
      ∫ ζ in (0 : ℝ)..D,
        (K * NormedSpace.exp ((D - ζ) • A) * B) 0 0 * pwLinearBasis D N j ζ := rfl

private theorem matrixBd_eq (N : ℕ) :
    matrixBd N = Matrix.of fun i _ ↦ if i.val + 1 = N then (1 : ℝ) else 0 := rfl

/-! ### 1. Scaled Approximate Power Chains and Subdivision Gain Bounds -/

/-- Scalar diagonal matrix $d I_3$ in `Mat3Z`. -/
@[expose] def Mat3Z.diag (d : Int) : Mat3Z := ⟨d, 0, 0, 0, d, 0, 0, 0, d⟩

/-- Checks $|S_Q Q_{\text{next}} - E_0 Q_{\text{cur}}| \le S_Q$ entrywise for scaled approximate
powers. -/
@[expose] def isApproxPowStep (S_Q : Int) (E0 Qcur Qnext : Mat3Z) : Bool :=
  let P := Mat3Z.mul E0 Qcur
  decide (-S_Q ≤ Qnext.m00 * S_Q - P.m00 && Qnext.m00 * S_Q - P.m00 ≤ S_Q) &&
  decide (-S_Q ≤ Qnext.m01 * S_Q - P.m01 && Qnext.m01 * S_Q - P.m01 ≤ S_Q) &&
  decide (-S_Q ≤ Qnext.m02 * S_Q - P.m02 && Qnext.m02 * S_Q - P.m02 ≤ S_Q) &&
  decide (-S_Q ≤ Qnext.m10 * S_Q - P.m10 && Qnext.m10 * S_Q - P.m10 ≤ S_Q) &&
  decide (-S_Q ≤ Qnext.m11 * S_Q - P.m11 && Qnext.m11 * S_Q - P.m11 ≤ S_Q) &&
  decide (-S_Q ≤ Qnext.m12 * S_Q - P.m12 && Qnext.m12 * S_Q - P.m12 ≤ S_Q) &&
  decide (-S_Q ≤ Qnext.m20 * S_Q - P.m20 && Qnext.m20 * S_Q - P.m20 ≤ S_Q) &&
  decide (-S_Q ≤ Qnext.m21 * S_Q - P.m21 && Qnext.m21 * S_Q - P.m21 ≤ S_Q) &&
  decide (-S_Q ≤ Qnext.m22 * S_Q - P.m22 && Qnext.m22 * S_Q - P.m22 ≤ S_Q)

/-- Checks a chain of approximate scaled matrix power steps. -/
@[expose] def isApproxPowChain (S_Q : Int) (E0 cur : Mat3Z) : List Mat3Z → Bool
  | [] => true
  | q :: qs => isApproxPowStep S_Q E0 cur q && isApproxPowChain S_Q E0 q qs

/-- Checks that a list starts at $S_Q I_3$ and forms a valid approximate power chain. -/
@[expose] def isApproxPowList (S_Q : Int) (E0 : Mat3Z) : List Mat3Z → Bool
  | [] => false
  | q0 :: rest => decide (q0 = Mat3Z.diag S_Q) && isApproxPowChain S_Q E0 q0 rest

private lemma isApproxPowStep_entry_abs_le {S_Q : Int} (hS : 0 < S_Q)
    {E0 Qcur Qnext : Mat3Z} (h : isApproxPowStep S_Q E0 Qcur Qnext = true)
    (a b : Fin 3) :
    |(Qnext.toMatrix a b / (S_Q : ℝ)) -
      ((S_Q : ℝ)⁻¹ • E0.toMatrix * ((S_Q : ℝ)⁻¹ • Qcur.toMatrix)) a b| ≤ (S_Q : ℝ)⁻¹ := by
  have hSpos : (0 : ℝ) < (S_Q : ℝ) := by exact_mod_cast hS
  have hMul : ((S_Q : ℝ)⁻¹ • E0.toMatrix * ((S_Q : ℝ)⁻¹ • Qcur.toMatrix)) a b =
      ((E0.mul Qcur).toMatrix a b) / ((S_Q : ℝ) * (S_Q : ℝ)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      Mat3Z.toMatrix_mul, div_eq_mul_inv]
    ring
  rw [hMul]
  have hdiff : |(Qnext.toMatrix a b * (S_Q : ℝ) - (E0.mul Qcur).toMatrix a b)| ≤ (S_Q : ℝ) := by
    simp only [isApproxPowStep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩
    have hcast : ∀ {x y : Int}, (-S_Q ≤ x * S_Q - y ∧ x * S_Q - y ≤ S_Q) →
        |(x : ℝ) * (S_Q : ℝ) - (y : ℝ)| ≤ (S_Q : ℝ) := by
      intro x y hxy
      rw [abs_le]
      exact ⟨by exact_mod_cast hxy.1, by exact_mod_cast hxy.2⟩
    fin_cases a <;> fin_cases b
    · simpa [mat3Z_toMatrix_eq, mat3Z_entry_eq] using hcast h00
    · simpa [mat3Z_toMatrix_eq, mat3Z_entry_eq] using hcast h01
    · simpa [mat3Z_toMatrix_eq, mat3Z_entry_eq] using hcast h02
    · simpa [mat3Z_toMatrix_eq, mat3Z_entry_eq] using hcast h10
    · simpa [mat3Z_toMatrix_eq, mat3Z_entry_eq] using hcast h11
    · simpa [mat3Z_toMatrix_eq, mat3Z_entry_eq] using hcast h12
    · simpa [mat3Z_toMatrix_eq, mat3Z_entry_eq] using hcast h20
    · simpa [mat3Z_toMatrix_eq, mat3Z_entry_eq] using hcast h21
    · simpa [mat3Z_toMatrix_eq, mat3Z_entry_eq] using hcast h22
  have heq : (Qnext.toMatrix a b / (S_Q : ℝ)) -
      ((E0.mul Qcur).toMatrix a b) / ((S_Q : ℝ) * (S_Q : ℝ)) =
      (Qnext.toMatrix a b * (S_Q : ℝ) - (E0.mul Qcur).toMatrix a b) /
        ((S_Q : ℝ) * (S_Q : ℝ)) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos hSpos hSpos), div_le_iff₀ (mul_pos hSpos hSpos)]
  calc |Qnext.toMatrix a b * (S_Q : ℝ) - (E0.mul Qcur).toMatrix a b|
    _ ≤ (S_Q : ℝ) := hdiff
    _ = (S_Q : ℝ)⁻¹ * ((S_Q : ℝ) * (S_Q : ℝ)) := by field_simp

private lemma approxPowChain_sub_exp_abs_le {S_Q : Int} (hS : 0 < S_Q)
    {Eδ : Matrix (Fin 3) (Fin 3) ℝ} {E0_z : Mat3Z} {ε_E μ_E B_Q : ℝ}
    (hE0 : ∀ a b : Fin 3, |Eδ a b - E0_z.toMatrix a b / (S_Q : ℝ)| ≤ ε_E)
    (hμ : ∀ i : Fin 3, ∑ j : Fin 3, |Eδ i j| ≤ μ_E) (_hμ0 : 0 ≤ μ_E)
    (cur : Mat3Z) (qs : List Mat3Z)
    (hchain : isApproxPowChain S_Q E0_z cur qs = true)
    (hcurB : ∀ a b : Fin 3, |cur.toMatrix a b / (S_Q : ℝ)| ≤ B_Q)
    (hqsB : ∀ q ∈ qs, ∀ a b : Fin 3, |q.toMatrix a b / (S_Q : ℝ)| ≤ B_Q)
    (m0 : ℕ) (em : ℝ)
    (hcur : ∀ a b : Fin 3, |(Eδ ^ m0) a b - cur.toMatrix a b / (S_Q : ℝ)| ≤ em)
    (k : ℕ) (hk : k < qs.length + 1) :
    let qk := if h0 : k = 0 then cur else qs.get ⟨k - 1, by omega⟩
    ∀ a b : Fin 3,
      |(Eδ ^ (m0 + k)) a b - qk.toMatrix a b / (S_Q : ℝ)| ≤
        μ_E ^ k * em + (3 * B_Q * ε_E + (S_Q : ℝ)⁻¹) * ∑ r ∈ Finset.range k, μ_E ^ r := by
  induction qs generalizing cur m0 em k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [hcur]
  | cons q qs ih =>
    simp only [isApproxPowChain, Bool.and_eq_true] at hchain
    cases k with
    | zero =>
      simp [hcur]
    | succ k =>
      have hk' : k < qs.length + 1 := by simpa using hk
      have hB_q : ∀ a b : Fin 3, |q.toMatrix a b / (S_Q : ℝ)| ≤ B_Q :=
        hqsB q (by simp)
      have hB_qs : ∀ x ∈ qs, ∀ a b : Fin 3, |x.toMatrix a b / (S_Q : ℝ)| ≤ B_Q :=
        fun x hx ↦ hqsB x (by simp [hx])
      have hstep : ∀ a b : Fin 3,
          |(Eδ ^ (m0 + 1)) a b - q.toMatrix a b / (S_Q : ℝ)| ≤
            μ_E * em + (3 * B_Q * ε_E + (S_Q : ℝ)⁻¹) := by
        intro a b
        have hS0 : (S_Q : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
        have h1 : (Eδ ^ (m0 + 1)) a b - q.toMatrix a b / (S_Q : ℝ) =
            (∑ c : Fin 3, Eδ a c * ((Eδ ^ m0) c b - cur.toMatrix c b / (S_Q : ℝ))) +
            (∑ c : Fin 3, (Eδ a c - E0_z.toMatrix a c / (S_Q : ℝ)) *
              (cur.toMatrix c b / (S_Q : ℝ))) +
            (((S_Q : ℝ)⁻¹ • E0_z.toMatrix * ((S_Q : ℝ)⁻¹ • cur.toMatrix)) a b -
              q.toMatrix a b / (S_Q : ℝ)) := by
          rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
          simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
          have hsum_eq : ∑ j : Fin 3, Eδ a j * (Eδ ^ m0) j b =
              ∑ c : Fin 3, Eδ a c * ((Eδ ^ m0) c b - cur.toMatrix c b * (S_Q : ℝ)⁻¹) +
              ∑ c : Fin 3, (Eδ a c - E0_z.toMatrix a c * (S_Q : ℝ)⁻¹) *
                (cur.toMatrix c b * (S_Q : ℝ)⁻¹) +
              ∑ c : Fin 3, (S_Q : ℝ)⁻¹ * E0_z.toMatrix a c * ((S_Q : ℝ)⁻¹ * cur.toMatrix c b) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
          rw [hsum_eq]; ring
        rw [h1]
        have t1 : |∑ c : Fin 3, Eδ a c * ((Eδ ^ m0) c b - cur.toMatrix c b / (S_Q : ℝ))| ≤
            μ_E * em := by
          calc |∑ c : Fin 3, Eδ a c * ((Eδ ^ m0) c b - cur.toMatrix c b / (S_Q : ℝ))|
            _ ≤ ∑ c : Fin 3, |Eδ a c * ((Eδ ^ m0) c b - cur.toMatrix c b / (S_Q : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ c : Fin 3, |Eδ a c| * em := by
                refine Finset.sum_le_sum fun c _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hcur c b) (abs_nonneg _)
            _ = (∑ c : Fin 3, |Eδ a c|) * em := (Finset.sum_mul _ _ _).symm
            _ ≤ μ_E * em := mul_le_mul_of_nonneg_right (hμ a)
                (le_trans (abs_nonneg _) (hcur a b))
        have t2 : |∑ c : Fin 3, (Eδ a c - E0_z.toMatrix a c / (S_Q : ℝ)) *
            (cur.toMatrix c b / (S_Q : ℝ))| ≤ 3 * B_Q * ε_E := by
          calc |∑ c : Fin 3, (Eδ a c - E0_z.toMatrix a c / (S_Q : ℝ)) *
                (cur.toMatrix c b / (S_Q : ℝ))|
            _ ≤ ∑ c : Fin 3, |(Eδ a c - E0_z.toMatrix a c / (S_Q : ℝ)) *
                  (cur.toMatrix c b / (S_Q : ℝ))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _c : Fin 3, ε_E * B_Q := by
                refine Finset.sum_le_sum fun c _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul (hE0 a c) (hcurB c b) (abs_nonneg _)
                  (le_trans (abs_nonneg _) (hE0 a c))
            _ = 3 * B_Q * ε_E := by simp; ring
        have t3 : |((S_Q : ℝ)⁻¹ • E0_z.toMatrix * ((S_Q : ℝ)⁻¹ • cur.toMatrix)) a b -
            q.toMatrix a b / (S_Q : ℝ)| ≤ (S_Q : ℝ)⁻¹ := by
          rw [abs_sub_comm]
          exact isApproxPowStep_entry_abs_le hS hchain.1 a b
        have ha1 := abs_add_le
          ((∑ c : Fin 3, Eδ a c * ((Eδ ^ m0) c b - cur.toMatrix c b / (S_Q : ℝ))) +
            ∑ c : Fin 3, (Eδ a c - E0_z.toMatrix a c / (S_Q : ℝ)) *
              (cur.toMatrix c b / (S_Q : ℝ)))
          (((S_Q : ℝ)⁻¹ • E0_z.toMatrix * ((S_Q : ℝ)⁻¹ • cur.toMatrix)) a b -
            q.toMatrix a b / (S_Q : ℝ))
        have ha2 := abs_add_le
          (∑ c : Fin 3, Eδ a c * ((Eδ ^ m0) c b - cur.toMatrix c b / (S_Q : ℝ)))
          (∑ c : Fin 3, (Eδ a c - E0_z.toMatrix a c / (S_Q : ℝ)) *
            (cur.toMatrix c b / (S_Q : ℝ)))
        linarith
      have ih' := ih q hchain.2 hB_q hB_qs (m0 + 1)
        (μ_E * em + (3 * B_Q * ε_E + (S_Q : ℝ)⁻¹)) hstep k hk'
      dsimp only
      intro a b
      have hq_eq : (if h0 : k + 1 = 0 then cur else (q :: qs).get ⟨k + 1 - 1, by omega⟩) =
          if h0' : k = 0 then q else qs.get ⟨k - 1, by omega⟩ := by
        cases k with
        | zero => simp
        | succ k' => simp
      rw [hq_eq]
      have hadd : m0 + (k + 1) = m0 + 1 + k := by omega
      rw [hadd]
      refine (ih' a b).trans_eq ?_
      rw [Finset.sum_range_succ, pow_succ]
      ring

theorem approxPowList_sub_exp_abs_le {S_Q : Int} (hS : 0 < S_Q)
    {Eδ : Matrix (Fin 3) (Fin 3) ℝ} {E0_z : Mat3Z} {ε_E μ_E B_Q : ℝ}
    (hE0 : ∀ a b : Fin 3, |Eδ a b - E0_z.toMatrix a b / (S_Q : ℝ)| ≤ ε_E)
    (hμ : ∀ i : Fin 3, ∑ j : Fin 3, |Eδ i j| ≤ μ_E) (hμ0 : 0 ≤ μ_E)
    (qs : List Mat3Z) (hqs : isApproxPowList S_Q E0_z qs = true)
    (hqsB : ∀ q ∈ qs, ∀ a b : Fin 3, |q.toMatrix a b / (S_Q : ℝ)| ≤ B_Q)
    (m : ℕ) (hm : m < qs.length) (a b : Fin 3) :
    |(Eδ ^ m) a b - (qs.get ⟨m, hm⟩).toMatrix a b / (S_Q : ℝ)| ≤
      (3 * B_Q * ε_E + (S_Q : ℝ)⁻¹) * ∑ r ∈ Finset.range m, μ_E ^ r := by
  cases qs with
  | nil => simp [isApproxPowList] at hqs
  | cons q0 rest =>
    simp only [isApproxPowList, Bool.and_eq_true, decide_eq_true_eq] at hqs
    have hq0_B : ∀ i j : Fin 3, |q0.toMatrix i j / (S_Q : ℝ)| ≤ B_Q :=
      hqsB q0 (by simp)
    have hrest_B : ∀ q ∈ rest, ∀ i j : Fin 3, |q.toMatrix i j / (S_Q : ℝ)| ≤ B_Q :=
      fun q hq ↦ hqsB q (by simp [hq])
    have hq0_err : ∀ i j : Fin 3, |(Eδ ^ 0) i j - q0.toMatrix i j / (S_Q : ℝ)| ≤ 0 := by
      intro i j
      rw [hqs.1]
      have hS0 : (S_Q : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
      fin_cases i <;> fin_cases j <;>
        simp [Mat3Z.diag, mat3Z_toMatrix_eq, mat3Z_entry_eq, hS0]
    have hchain := approxPowChain_sub_exp_abs_le hS hE0 hμ hμ0 q0 rest hqs.2 hq0_B hrest_B
      0 0 hq0_err m (by simpa using hm) a b
    simp only [zero_add, mul_zero] at hchain
    cases m with
    | zero => simpa using hchain
    | succ m' => simpa using hchain

/-! ### 2. Fast Integer Subdivision `K₁` and `K₂` Approximations -/

/-- Integer-scaled inner product computing $K_z Q_M$ for the $K_2$ approximation. -/
@[expose] def evalGainK2Num (K_z : Fin 3 → Int) (QM : Mat3Z) (b : Fin 3) : Int :=
  K_z 0 * QM.entry 0 b + K_z 1 * QM.entry 1 b + K_z 2 * QM.entry 2 b

/-- Integer-scaled bilinear form $K_z^\top (Q J) B_z$ for `Mat3Z` matrices. -/
@[expose] def mat3ZDotRowCol (K_z B_z : Fin 3 → Int) (Q J : Mat3Z) : Int :=
  K_z 0 * (Q.m00 * (J.m00 * B_z 0 + J.m01 * B_z 1 + J.m02 * B_z 2) +
           Q.m01 * (J.m10 * B_z 0 + J.m11 * B_z 1 + J.m12 * B_z 2) +
           Q.m02 * (J.m20 * B_z 0 + J.m21 * B_z 1 + J.m22 * B_z 2)) +
  K_z 1 * (Q.m10 * (J.m00 * B_z 0 + J.m01 * B_z 1 + J.m02 * B_z 2) +
           Q.m11 * (J.m10 * B_z 0 + J.m11 * B_z 1 + J.m12 * B_z 2) +
           Q.m12 * (J.m20 * B_z 0 + J.m21 * B_z 1 + J.m22 * B_z 2)) +
  K_z 2 * (Q.m20 * (J.m00 * B_z 0 + J.m01 * B_z 1 + J.m02 * B_z 2) +
           Q.m21 * (J.m10 * B_z 0 + J.m11 * B_z 1 + J.m12 * B_z 2) +
           Q.m22 * (J.m20 * B_z 0 + J.m21 * B_z 1 + J.m22 * B_z 2))

private lemma mat3Z_dotRowCol_eq_sum (K_z B_z : Fin 3 → Int) (Q J : Mat3Z) :
    (mat3ZDotRowCol K_z B_z Q J : ℝ) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (K_z a : ℝ) * (Q.toMatrix a c * J.toMatrix c b) * (B_z b : ℝ) := by
  simp [mat3ZDotRowCol, Fin.sum_univ_three, mat3Z_toMatrix_eq, mat3Z_entry_eq]
  ring

/-- Integer-scaled subdivision trapezoidal/hat quadrature numerator for `gainK1`. -/
@[expose] def evalGainK1Num (K_z B_z : Fin 3 → Int) (N L : ℕ)
    (qs : List Mat3Z) (J0_z J1_z : Mat3Z) (j : Fin N) : Int :=
  let leftSum :=
    if 0 < j.val then
      (List.range L).foldl (fun acc r ↦
        let m := (N - 1 - j.val) * L + (L - 1 - r)
        let Q := qs.getD m Mat3Z.zero
        acc + (Int.ofNat r * mat3ZDotRowCol K_z B_z Q J0_z +
               mat3ZDotRowCol K_z B_z Q J1_z)) 0
    else 0
  let rightSum :=
    if j.val + 1 < N then
      (List.range L).foldl (fun acc r ↦
        let m := (N - 2 - j.val) * L + (L - 1 - r)
        let Q := qs.getD m Mat3Z.zero
        acc + (Int.ofNat (L - r) * mat3ZDotRowCol K_z B_z Q J0_z -
               mat3ZDotRowCol K_z B_z Q J1_z)) 0
    else 0
  leftSum + rightSum

private lemma foldl_add_range (f : ℕ → Int) (n : ℕ) (init : Int) :
    (List.range n).foldl (fun acc r ↦ acc + f r) init =
      init + ∑ r ∈ Finset.range n, f r := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]
    ring

theorem evalGainK2_sub_abs_le {A : Matrix (Fin 3) (Fin 3) ℝ}
    {K : Matrix (Fin 1) (Fin 3) ℝ} {K_z : Fin 3 → Int} {S_K : Int} (hSK : 0 < S_K)
    {ε_K M_K : ℝ} (hK : ∀ a : Fin 3, |K 0 a - (K_z a : ℝ) / (S_K : ℝ)| ≤ ε_K)
    (hMK : ∀ a : Fin 3, |K 0 a| ≤ M_K)
    {D : ℝ} {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L)
    {Eδ : Matrix (Fin 3) (Fin 3) ℝ} (hEδ : Eδ = NormedSpace.exp ((meshStep D N / (L : ℝ)) • A))
    (QM : Mat3Z) {S_Q : Int} (hSQ : 0 < S_Q) {ε_M : ℝ}
    (hQM : ∀ a b : Fin 3, |(Eδ ^ ((N - 1) * L)) a b - QM.toMatrix a b / (S_Q : ℝ)| ≤ ε_M)
    {B_Q : ℝ} (hQMB : ∀ a b : Fin 3, |QM.toMatrix a b / (S_Q : ℝ)| ≤ B_Q)
    (b : Fin 3) :
    |gainK2 A K D 0 b - (evalGainK2Num K_z QM b : ℝ) / ((S_K : ℝ) * (S_Q : ℝ))| ≤
      3 * (ε_K * B_Q + M_K * ε_M) := by
  have hexp : NormedSpace.exp (D • A) = Eδ ^ ((N - 1) * L) := by
    rw [hEδ]
    exact exp_self_eq_pow_subdiv A hN hL
  have hL1 : gainK2 A K D 0 b =
      ∑ a : Fin 3, K 0 a * (Eδ ^ ((N - 1) * L)) a b := by
    simp only [gainK2_eq, Matrix.mul_apply, hexp]
  have hL2 : (evalGainK2Num K_z QM b : ℝ) / ((S_K : ℝ) * (S_Q : ℝ)) =
      ∑ a : Fin 3, ((K_z a : ℝ) / (S_K : ℝ)) * (QM.toMatrix a b / (S_Q : ℝ)) := by
    have hSK0 : (S_K : ℝ) ≠ 0 := by exact_mod_cast hSK.ne'
    have hSQ0 : (S_Q : ℝ) ≠ 0 := by exact_mod_cast hSQ.ne'
    simp only [evalGainK2Num, Fin.sum_univ_three, mat3Z_toMatrix_eq, Matrix.of_apply]
    push_cast
    field_simp
  rw [hL1, hL2, ← Finset.sum_sub_distrib]
  calc |∑ a : Fin 3, _|
    _ ≤ ∑ a : Fin 3, |K 0 a * (Eδ ^ ((N - 1) * L)) a b -
          ((K_z a : ℝ) / (S_K : ℝ)) * (QM.toMatrix a b / (S_Q : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 3, (ε_K * B_Q + M_K * ε_M) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hrew : K 0 a * (Eδ ^ ((N - 1) * L)) a b -
            ((K_z a : ℝ) / (S_K : ℝ)) * (QM.toMatrix a b / (S_Q : ℝ)) =
            (K 0 a - (K_z a : ℝ) / (S_K : ℝ)) * (QM.toMatrix a b / (S_Q : ℝ)) +
              K 0 a * ((Eδ ^ ((N - 1) * L)) a b - QM.toMatrix a b / (S_Q : ℝ)) := by
          ring
        rw [hrew]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul (hK a) (hQMB a b) (abs_nonneg _) (le_trans (abs_nonneg _) (hK a)))
          (mul_le_mul (hMK a) (hQM a b) (abs_nonneg _) (le_trans (abs_nonneg _) (hMK a)))
    _ = 3 * (ε_K * B_Q + M_K * ε_M) := by simp; ring

theorem evalGainK1_sub_abs_le {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B : Matrix (Fin 3) (Fin 1) ℝ} {B_z : Fin 3 → Int} {S_B : Int} (hSB : 0 < S_B)
    (hB : ∀ b : Fin 3, B b 0 = (B_z b : ℝ) / (S_B : ℝ))
    {M_B : ℝ} (hMB : ∀ b : Fin 3, |B b 0| ≤ M_B)
    {K : Matrix (Fin 1) (Fin 3) ℝ} {K_z : Fin 3 → Int} {S_K : Int} (hSK : 0 < S_K)
    {ε_K M_K : ℝ} (hK : ∀ a : Fin 3, |K 0 a - (K_z a : ℝ) / (S_K : ℝ)| ≤ ε_K)
    (hMK : ∀ a : Fin 3, |K 0 a| ≤ M_K)
    {D : ℝ} {N L : ℕ} (hD : 0 < D) (hN : 2 ≤ N) (hL : 1 ≤ L)
    {Eδ J0 J1 : Matrix (Fin 3) (Fin 3) ℝ}
    (hEδ : Eδ = NormedSpace.exp ((meshStep D N / (L : ℝ)) • A))
    (hJ0 : J0 = subdivJ0 A (meshStep D N / (L : ℝ)))
    (hJ1 : J1 = subdivJ1 A (meshStep D N / (L : ℝ)))
    (qs : List Mat3Z) (J0_z J1_z : Mat3Z) {S_Q : Int} (hSQ : 0 < S_Q)
    {ε_Q ε_J B_Q M_J : ℝ}
    (hQerr : ∀ m < (N - 1) * L, ∀ a c : Fin 3,
      |(Eδ ^ m) a c - ((qs.getD m Mat3Z.zero).toMatrix a c / (S_Q : ℝ))| ≤ ε_Q)
    (hQB : ∀ m < (N - 1) * L, ∀ a c : Fin 3,
      |(qs.getD m Mat3Z.zero).toMatrix a c / (S_Q : ℝ)| ≤ B_Q)
    (hJ0err : ∀ c b : Fin 3, |J0 c b - J0_z.toMatrix c b / (S_Q : ℝ)| ≤ ε_J)
    (hJ1err : ∀ c b : Fin 3, |J1 c b - J1_z.toMatrix c b / (S_Q : ℝ)| ≤ ε_J)
    (hJ0B : ∀ c b : Fin 3, |J0 c b| ≤ M_J)
    (hJ1B : ∀ c b : Fin 3, |J1 c b| ≤ M_J)
    (hJ0zB : ∀ c b : Fin 3, |J0_z.toMatrix c b / (S_Q : ℝ)| ≤ M_J)
    (hJ1zB : ∀ c b : Fin 3, |J1_z.toMatrix c b / (S_Q : ℝ)| ≤ M_J)
    (j : Fin N) :
    |gainK1 A B K D N 0 j -
        (evalGainK1Num K_z B_z N L qs J0_z J1_z j : ℝ) /
          ((S_K : ℝ) * (S_B : ℝ) * (S_Q : ℝ) * (S_Q : ℝ) * (L : ℝ))| ≤
      3 * (L : ℝ) * 27 * (ε_K * M_B * B_Q * M_J + M_K * M_B * (ε_Q * M_J + B_Q * ε_J)) := by
  have hSK0 : (S_K : ℝ) ≠ 0 := by exact_mod_cast hSK.ne'
  have hSB0 : (S_B : ℝ) ≠ 0 := by exact_mod_cast hSB.ne'
  have hSQ0 : (S_Q : ℝ) ≠ 0 := by exact_mod_cast hSQ.ne'
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'
  let den : ℝ := (S_K : ℝ) * (S_B : ℝ) * (S_Q : ℝ) * (S_Q : ℝ) * (L : ℝ)
  have hden0 : den ≠ 0 := by positivity
  -- Exact integral decomposition of gainK1
  have hcontE : ∀ a b : Fin 3, Continuous (fun ζ : ℝ ↦ NormedSpace.exp ((D - ζ) • A) a b) :=
    fun a b ↦ (continuous_exp_smul_entry A a b).comp (continuous_const.sub continuous_id)
  have hK1_eq : gainK1 A B K D N 0 j =
      ∑ a : Fin 3, ∑ b : Fin 3,
        K 0 a * (∫ ζ in (0 : ℝ)..D, NormedSpace.exp ((D - ζ) • A) a b *
          pwLinearBasis D N j ζ) * B b 0 := by
    rw [gainK1_eq]; dsimp only [Matrix.of_apply]
    have hrew : (fun ζ ↦ (K * NormedSpace.exp ((D - ζ) • A) * B) 0 0 *
        pwLinearBasis D N j ζ) =
        fun ζ ↦ ∑ a : Fin 3, ∑ b : Fin 3,
          K 0 a * (NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ) * B b 0 := by
      ext ζ
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hpwC : ContinuousOn (fun ζ ↦ pwLinearBasis D N j ζ) (Set.Icc 0 D) := by
      simpa [Set.uIcc_of_le hD.le] using pwLinearBasis_continuousOn hD hN j
    have hint_ab : ∀ a b : Fin 3, IntervalIntegrable
        (fun ζ ↦ K 0 a * (NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ) * B b 0)
        MeasureTheory.volume 0 D := fun a b ↦
      ((continuousOn_const.mul ((hcontE a b).continuousOn.mul hpwC)).mul
        continuousOn_const).intervalIntegrable_of_Icc hD.le
    rw [hrew, intervalIntegral_finset_sum Finset.univ _ fun a _ ↦ by
      convert IntervalIntegrable.sum Finset.univ fun b _ ↦ hint_ab a b; simp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [intervalIntegral_finset_sum Finset.univ _ fun b _ ↦ hint_ab a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  -- Now substitute subdiv formula for each (a, b)
  have hsubdiv : ∀ a b : Fin 3,
      (∫ ζ in (0 : ℝ)..D, NormedSpace.exp ((D - ζ) • A) a b * pwLinearBasis D N j ζ) =
        (if 0 < j.val then
          ∑ r ∈ Finset.range L, ∑ c : Fin 3,
            (Eδ ^ ((N - 1 - j.val) * L + (L - 1 - r))) a c *
              (((r : ℝ) / (L : ℝ)) * J0 c b + (1 / (L : ℝ)) * J1 c b)
        else 0) +
        (if j.val + 1 < N then
          ∑ r ∈ Finset.range L, ∑ c : Fin 3,
            (Eδ ^ ((N - 2 - j.val) * L + (L - 1 - r))) a c *
              ((((L - r : ℕ) : ℝ) / (L : ℝ)) * J0 c b - (1 / (L : ℝ)) * J1 c b)
        else 0) := by
    intro a b
    simpa [← hEδ, ← hJ0, ← hJ1] using
      integral_exp_sub_mul_pwLinearBasis_eq_subdiv A hD hN hL a b j
  simp_rw [hsubdiv] at hK1_eq
  -- Define exact & approx term helper per (m, a, b, c)
  let errOne : ℝ :=
    ε_K * M_B * B_Q * M_J + M_K * M_B * (ε_Q * M_J + B_Q * ε_J)
  have htermBound : ∀ (m : ℕ) (hm : m < (N - 1) * L) (J : Matrix (Fin 3) (Fin 3) ℝ)
      (Jz : Mat3Z) (hJerr : ∀ c b, |J c b - Jz.toMatrix c b / (S_Q : ℝ)| ≤ ε_J)
      (hJB : ∀ c b, |J c b| ≤ M_J) (hJzB : ∀ c b, |Jz.toMatrix c b / (S_Q : ℝ)| ≤ M_J)
      (a b c : Fin 3),
      |K 0 a * ((Eδ ^ m) a c * J c b) * B b 0 -
        ((K_z a : ℝ) / (S_K : ℝ)) *
          ((qs.getD m Mat3Z.zero).toMatrix a c / (S_Q : ℝ) *
            (Jz.toMatrix c b / (S_Q : ℝ))) * (B_z b : ℝ) / (S_B : ℝ)| ≤ errOne := by
    intro m hm J Jz hJerr hJB hJzB a b c
    let Q := qs.getD m Mat3Z.zero
    have hsplit : K 0 a * ((Eδ ^ m) a c * J c b) * B b 0 -
        ((K_z a : ℝ) / (S_K : ℝ)) *
          (Q.toMatrix a c / (S_Q : ℝ) * (Jz.toMatrix c b / (S_Q : ℝ))) * (B_z b : ℝ) / (S_B : ℝ) =
        (K 0 a - (K_z a : ℝ) / (S_K : ℝ)) * B b 0 * (Q.toMatrix a c / (S_Q : ℝ)) *
            (Jz.toMatrix c b / (S_Q : ℝ)) +
          K 0 a * B b 0 * ((Eδ ^ m) a c - Q.toMatrix a c / (S_Q : ℝ)) * J c b +
          K 0 a * B b 0 * (Q.toMatrix a c / (S_Q : ℝ)) * (J c b - Jz.toMatrix c b / (S_Q : ℝ)) := by
      rw [hB b]
      ring
    rw [hsplit]
    have t1 : |(K 0 a - (K_z a : ℝ) / (S_K : ℝ)) * B b 0 * (Q.toMatrix a c / (S_Q : ℝ)) *
        (Jz.toMatrix c b / (S_Q : ℝ))| ≤ ε_K * M_B * B_Q * M_J := by
      simp only [abs_mul]
      refine mul_le_mul (mul_le_mul (mul_le_mul (hK a) (hMB b) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hK a))) (hQB m hm a c) (abs_nonneg _)
        (mul_nonneg (le_trans (abs_nonneg _) (hK a)) (le_trans (abs_nonneg _) (hMB b))))
        (hJzB c b) (abs_nonneg _) (by
          have := le_trans (abs_nonneg _) (hK a)
          have := le_trans (abs_nonneg _) (hMB b)
          have := le_trans (abs_nonneg _) (hQB m hm a c)
          positivity)
    have t2 : |K 0 a * B b 0 * ((Eδ ^ m) a c - Q.toMatrix a c / (S_Q : ℝ)) * J c b| ≤
        M_K * M_B * (ε_Q * M_J) := by
      have heq : |K 0 a * B b 0 * ((Eδ ^ m) a c - Q.toMatrix a c / (S_Q : ℝ)) * J c b| =
          (|K 0 a| * |B b 0|) * (|(Eδ ^ m) a c - Q.toMatrix a c / (S_Q : ℝ)| * |J c b|) := by
        simp only [abs_mul]; ring
      rw [heq]
      refine mul_le_mul
        (mul_le_mul (hMK a) (hMB b) (abs_nonneg _) (le_trans (abs_nonneg _) (hMK a)))
        (mul_le_mul (hQerr m hm a c) (hJB c b) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hQerr m hm a c)))
        (by positivity)
        (mul_nonneg (le_trans (abs_nonneg _) (hMK a)) (le_trans (abs_nonneg _) (hMB b)))
    have t3 : |K 0 a * B b 0 * (Q.toMatrix a c / (S_Q : ℝ)) *
        (J c b - Jz.toMatrix c b / (S_Q : ℝ))| ≤ M_K * M_B * (B_Q * ε_J) := by
      have heq : |K 0 a * B b 0 * (Q.toMatrix a c / (S_Q : ℝ)) *
          (J c b - Jz.toMatrix c b / (S_Q : ℝ))| =
          (|K 0 a| * |B b 0|) *
            (|Q.toMatrix a c / (S_Q : ℝ)| * |J c b - Jz.toMatrix c b / (S_Q : ℝ)|) := by
        simp only [abs_mul]; ring
      rw [heq]
      refine mul_le_mul
        (mul_le_mul (hMK a) (hMB b) (abs_nonneg _) (le_trans (abs_nonneg _) (hMK a)))
        (mul_le_mul (hQB m hm a c) (hJerr c b) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hQB m hm a c)))
        (by positivity)
        (mul_nonneg (le_trans (abs_nonneg _) (hMK a)) (le_trans (abs_nonneg _) (hMB b)))
    have ha1 := abs_add_le
      ((K 0 a - (K_z a : ℝ) / (S_K : ℝ)) * B b 0 * (Q.toMatrix a c / (S_Q : ℝ)) *
        (Jz.toMatrix c b / (S_Q : ℝ)) +
        K 0 a * B b 0 * ((Eδ ^ m) a c - Q.toMatrix a c / (S_Q : ℝ)) * J c b)
      (K 0 a * B b 0 * (Q.toMatrix a c / (S_Q : ℝ)) * (J c b - Jz.toMatrix c b / (S_Q : ℝ)))
    have ha2 := abs_add_le
      ((K 0 a - (K_z a : ℝ) / (S_K : ℝ)) * B b 0 * (Q.toMatrix a c / (S_Q : ℝ)) *
        (Jz.toMatrix c b / (S_Q : ℝ)))
      (K 0 a * B b 0 * ((Eδ ^ m) a c - Q.toMatrix a c / (S_Q : ℝ)) * J c b)
    linarith [t1, t2, t3, ha1, ha2, show ε_K * M_B * B_Q * M_J + M_K * M_B * (ε_Q * M_J) +
      M_K * M_B * (B_Q * ε_J) = errOne by ring]
  -- Unfold evalGainK1Num
  have heval : (evalGainK1Num K_z B_z N L qs J0_z J1_z j : ℝ) / den =
      (if 0 < j.val then
        ∑ r ∈ Finset.range L, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (((r : ℝ) / (L : ℝ)) *
            (((K_z a : ℝ) / (S_K : ℝ)) *
              ((qs.getD ((N - 1 - j.val) * L + (L - 1 - r)) Mat3Z.zero).toMatrix a c / (S_Q : ℝ) *
                (J0_z.toMatrix c b / (S_Q : ℝ))) * (B_z b : ℝ) / (S_B : ℝ)) +
          (1 / (L : ℝ)) *
            (((K_z a : ℝ) / (S_K : ℝ)) *
              ((qs.getD ((N - 1 - j.val) * L + (L - 1 - r)) Mat3Z.zero).toMatrix a c / (S_Q : ℝ) *
                (J1_z.toMatrix c b / (S_Q : ℝ))) * (B_z b : ℝ) / (S_B : ℝ)))
      else 0) +
      (if j.val + 1 < N then
        ∑ r ∈ Finset.range L, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          ((((L - r : ℕ) : ℝ) / (L : ℝ)) *
            (((K_z a : ℝ) / (S_K : ℝ)) *
              ((qs.getD ((N - 2 - j.val) * L + (L - 1 - r)) Mat3Z.zero).toMatrix a c / (S_Q : ℝ) *
                (J0_z.toMatrix c b / (S_Q : ℝ))) * (B_z b : ℝ) / (S_B : ℝ)) -
          (1 / (L : ℝ)) *
            (((K_z a : ℝ) / (S_K : ℝ)) *
              ((qs.getD ((N - 2 - j.val) * L + (L - 1 - r)) Mat3Z.zero).toMatrix a c / (S_Q : ℝ) *
                (J1_z.toMatrix c b / (S_Q : ℝ))) * (B_z b : ℝ) / (S_B : ℝ)))
      else 0) := by
    dsimp only [evalGainK1Num]
    push_cast
    rw [add_div]
    congr 1 <;> split_ifs with hcond
    · rw [foldl_add_range _ L 0, zero_add]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mat3Z_dotRowCol_eq_sum, mat3Z_dotRowCol_eq_sum]
      simp only [div_eq_mul_inv, add_mul, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [den]
      have hof : (Int.ofNat r : ℝ) = (r : ℝ) := rfl
      rw [hof]
      field_simp
    · simp
    · rw [foldl_add_range _ L 0, zero_add]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [mat3Z_dotRowCol_eq_sum, mat3Z_dotRowCol_eq_sum]
      simp only [div_eq_mul_inv, sub_mul, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [den]
      have hof : (Int.ofNat (L - r) : ℝ) = ((L - r : ℕ) : ℝ) := rfl
      rw [hof]
      field_simp
    · simp
  -- Bound the difference
  rw [hK1_eq, heval]
  have hK1_re :
      (∑ a : Fin 3, ∑ b : Fin 3,
        K 0 a * ((if 0 < j.val then
          ∑ r ∈ Finset.range L, ∑ c : Fin 3,
            (Eδ ^ ((N - 1 - j.val) * L + (L - 1 - r))) a c *
              (((r : ℝ) / (L : ℝ)) * J0 c b + (1 / (L : ℝ)) * J1 c b)
        else 0) +
        (if j.val + 1 < N then
          ∑ r ∈ Finset.range L, ∑ c : Fin 3,
            (Eδ ^ ((N - 2 - j.val) * L + (L - 1 - r))) a c *
              ((((L - r : ℕ) : ℝ) / (L : ℝ)) * J0 c b - (1 / (L : ℝ)) * J1 c b)
        else 0)) * B b 0) =
      (if 0 < j.val then
        ∑ r ∈ Finset.range L, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (((r : ℝ) / (L : ℝ)) * (K 0 a * ((Eδ ^ ((N - 1 - j.val) * L + (L - 1 - r))) a c *
              J0 c b) * B b 0) +
          (1 / (L : ℝ)) * (K 0 a * ((Eδ ^ ((N - 1 - j.val) * L + (L - 1 - r))) a c *
              J1 c b) * B b 0))
      else 0) +
      (if j.val + 1 < N then
        ∑ r ∈ Finset.range L, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          ((((L - r : ℕ) : ℝ) / (L : ℝ)) *
            (K 0 a * ((Eδ ^ ((N - 2 - j.val) * L + (L - 1 - r))) a c * J0 c b) * B b 0) -
          (1 / (L : ℝ)) *
            (K 0 a * ((Eδ ^ ((N - 2 - j.val) * L + (L - 1 - r))) a c * J1 c b) * B b 0))
      else 0) := by
    have hswap : ∀ f : ℕ → Fin 3 → Fin 3 → Fin 3 → ℝ,
        (∑ a : Fin 3, ∑ b : Fin 3, K 0 a * (∑ r ∈ Finset.range L, ∑ c : Fin 3, f r a b c) *
          B b 0) =
        ∑ r ∈ Finset.range L, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          K 0 a * f r a b c * B b 0 := by
      intro f
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
    have hsplit_outer : ∀ X Y : Fin 3 → Fin 3 → ℝ,
        (∑ a : Fin 3, ∑ b : Fin 3, K 0 a * (X a b + Y a b) * B b 0) =
        (∑ a : Fin 3, ∑ b : Fin 3, K 0 a * X a b * B b 0) +
          (∑ a : Fin 3, ∑ b : Fin 3, K 0 a * Y a b * B b 0) := by
      intro X Y
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
    by_cases hc1 : 0 < j.val <;> by_cases hc2 : j.val + 1 < N
    · simp only [hc1, hc2, ↓reduceIte]
      rw [hsplit_outer]
      congr 1
      · rw [hswap]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      · rw [hswap]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    · simp only [hc1, hc2, ↓reduceIte, add_zero]
      rw [hswap]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    · simp only [hc1, hc2, ↓reduceIte, zero_add]
      rw [hswap]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    · simp [hc1, hc2]
  rw [hK1_re]
  have hNL : 0 < (N - 1) * L := Nat.mul_pos (by omega) hL
  have herrNonneg : 0 ≤ errOne := by
    have := le_trans (abs_nonneg _) (hK 0)
    have := le_trans (abs_nonneg _) (hMB 0)
    have := le_trans (abs_nonneg _) (hMK 0)
    have := le_trans (abs_nonneg _) (hQB 0 hNL 0 0)
    have := le_trans (abs_nonneg _) (hJ0zB 0 0)
    have := le_trans (abs_nonneg _) (hJ0B 0 0)
    have := le_trans (abs_nonneg _) (hQerr 0 hNL 0 0)
    have := le_trans (abs_nonneg _) (hJ0err 0 0)
    dsimp [errOne]
    positivity
  have hB1 : ∀ (hc1 : 0 < j.val),
      |(∑ r ∈ Finset.range L, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (((r : ℝ) / (L : ℝ)) *
            (K 0 a * ((Eδ ^ ((N - 1 - j.val) * L + (L - 1 - r))) a c * J0 c b) * B b 0) +
          (1 / (L : ℝ)) *
            (K 0 a * ((Eδ ^ ((N - 1 - j.val) * L + (L - 1 - r))) a c * J1 c b) * B b 0))) -
        (∑ r ∈ Finset.range L, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (((r : ℝ) / (L : ℝ)) *
            (((K_z a : ℝ) / (S_K : ℝ)) *
              ((qs.getD ((N - 1 - j.val) * L + (L - 1 - r)) Mat3Z.zero).toMatrix a c /
                (S_Q : ℝ) * (J0_z.toMatrix c b / (S_Q : ℝ))) * (B_z b : ℝ) / (S_B : ℝ)) +
          (1 / (L : ℝ)) *
            (((K_z a : ℝ) / (S_K : ℝ)) *
              ((qs.getD ((N - 1 - j.val) * L + (L - 1 - r)) Mat3Z.zero).toMatrix a c /
                (S_Q : ℝ) * (J1_z.toMatrix c b / (S_Q : ℝ))) * (B_z b : ℝ) / (S_B : ℝ))))| ≤
      (L : ℝ) * 27 * errOne := by
    intro hjpos
    simp only [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r ∈ Finset.range L, |∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, _|
      _ ≤ ∑ _r ∈ Finset.range L, 27 * errOne := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hm : (N - 1 - j.val) * L + (L - 1 - r) < (N - 1) * L := by
            rw [show N - 1 = (N - 2) + 1 by omega, Nat.add_mul, one_mul]
            exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right L (by omega)) (by omega)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ a : Fin 3, |∑ b : Fin 3, ∑ c : Fin 3, _|
            _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, errOne := by
                refine Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun b _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun c _ ↦ ?_))
                have hr0 : 0 ≤ (r : ℝ) / (L : ℝ) := by positivity
                have h1L0 : 0 ≤ 1 / (L : ℝ) := by positivity
                have hr1 : (r : ℝ) / (L : ℝ) + 1 / (L : ℝ) ≤ 1 := by
                  rw [← add_div, div_le_one hLpos]
                  exact_mod_cast (by omega : r + 1 ≤ L)
                have hdiff : ∀ X Y X' Y' : ℝ,
                    |(r : ℝ) / (L : ℝ) * X + 1 / (L : ℝ) * Y -
                      ((r : ℝ) / (L : ℝ) * X' + 1 / (L : ℝ) * Y')| ≤
                    ((r : ℝ) / (L : ℝ)) * |X - X'| + (1 / (L : ℝ)) * |Y - Y'| := by
                  intro X Y X' Y'
                  have hre : (r : ℝ) / (L : ℝ) * X + 1 / (L : ℝ) * Y -
                      ((r : ℝ) / (L : ℝ) * X' + 1 / (L : ℝ) * Y') =
                      (r : ℝ) / (L : ℝ) * (X - X') + (1 / (L : ℝ)) * (Y - Y') := by ring
                  rw [hre]
                  refine (abs_add_le _ _).trans ?_
                  rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg h1L0]
                refine (hdiff _ _ _ _).trans ?_
                have b0 := htermBound ((N - 1 - j.val) * L + (L - 1 - r)) hm J0 J0_z
                  hJ0err hJ0B hJ0zB a b c
                have b1 := htermBound ((N - 1 - j.val) * L + (L - 1 - r)) hm J1 J1_z
                  hJ1err hJ1B hJ1zB a b c
                calc ((r : ℝ) / (L : ℝ)) * |_| + (1 / (L : ℝ)) * |_|
                  _ ≤ ((r : ℝ) / (L : ℝ)) * errOne + (1 / (L : ℝ)) * errOne :=
                      add_le_add (mul_le_mul_of_nonneg_left b0 hr0)
                        (mul_le_mul_of_nonneg_left b1 h1L0)
                  _ = ((r : ℝ) / (L : ℝ) + 1 / (L : ℝ)) * errOne := by ring
                  _ ≤ 1 * errOne := mul_le_mul_of_nonneg_right hr1 herrNonneg
                  _ = errOne := one_mul _
            _ = 27 * errOne := by simp; ring
      _ = (L : ℝ) * 27 * errOne := by simp; ring
  have hB2 : ∀ (hc2 : j.val + 1 < N),
      |(∑ r ∈ Finset.range L, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          ((((L - r : ℕ) : ℝ) / (L : ℝ)) *
            (K 0 a * ((Eδ ^ ((N - 2 - j.val) * L + (L - 1 - r))) a c * J0 c b) * B b 0) -
          (1 / (L : ℝ)) *
            (K 0 a * ((Eδ ^ ((N - 2 - j.val) * L + (L - 1 - r))) a c * J1 c b) * B b 0))) -
        (∑ r ∈ Finset.range L, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          ((((L - r : ℕ) : ℝ) / (L : ℝ)) *
            (((K_z a : ℝ) / (S_K : ℝ)) *
              ((qs.getD ((N - 2 - j.val) * L + (L - 1 - r)) Mat3Z.zero).toMatrix a c / (S_Q : ℝ) *
                (J0_z.toMatrix c b / (S_Q : ℝ))) * (B_z b : ℝ) / (S_B : ℝ)) -
          (1 / (L : ℝ)) *
            (((K_z a : ℝ) / (S_K : ℝ)) *
              ((qs.getD ((N - 2 - j.val) * L + (L - 1 - r)) Mat3Z.zero).toMatrix a c / (S_Q : ℝ) *
                (J1_z.toMatrix c b / (S_Q : ℝ))) * (B_z b : ℝ) / (S_B : ℝ))))| ≤
      2 * (L : ℝ) * 27 * errOne := by
    intro hjN
    simp only [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r ∈ Finset.range L, |∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, _|
      _ ≤ ∑ _r ∈ Finset.range L, 2 * 27 * errOne := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hm : (N - 2 - j.val) * L + (L - 1 - r) < (N - 1) * L := by
            rw [show N - 1 = (N - 2) + 1 by omega, Nat.add_mul, one_mul]
            exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right L (by omega)) (by omega)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ a : Fin 3, |∑ b : Fin 3, ∑ c : Fin 3, _|
            _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, 2 * errOne := by
                refine Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun b _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun c _ ↦ ?_))
                have hLr0 : 0 ≤ ((L - r : ℕ) : ℝ) / (L : ℝ) := by positivity
                have h1L0 : 0 ≤ 1 / (L : ℝ) := by positivity
                have hLr1 : ((L - r : ℕ) : ℝ) / (L : ℝ) ≤ 1 := by
                  rw [div_le_one hLpos]
                  exact_mod_cast (Nat.sub_le L r)
                have h1L : (1 / (L : ℝ)) ≤ 1 := div_le_one_of_le₀
                  (by exact_mod_cast hL) hLpos.le
                have hdiff : ∀ X Y X' Y' : ℝ,
                    |((L - r : ℕ) : ℝ) / (L : ℝ) * X - 1 / (L : ℝ) * Y -
                      (((L - r : ℕ) : ℝ) / (L : ℝ) * X' - 1 / (L : ℝ) * Y')| ≤
                    (((L - r : ℕ) : ℝ) / (L : ℝ)) * |X - X'| + (1 / (L : ℝ)) * |Y - Y'| := by
                  intro X Y X' Y'
                  have hre : ((L - r : ℕ) : ℝ) / (L : ℝ) * X - 1 / (L : ℝ) * Y -
                      (((L - r : ℕ) : ℝ) / (L : ℝ) * X' - 1 / (L : ℝ) * Y') =
                      ((L - r : ℕ) : ℝ) / (L : ℝ) * (X - X') - (1 / (L : ℝ)) * (Y - Y') := by ring
                  rw [hre]
                  refine (abs_sub _ _).trans ?_
                  rw [abs_mul, abs_mul, abs_of_nonneg hLr0, abs_of_nonneg h1L0]
                refine (hdiff _ _ _ _).trans ?_
                have b0 := htermBound ((N - 2 - j.val) * L + (L - 1 - r)) hm J0 J0_z
                  hJ0err hJ0B hJ0zB a b c
                have b1 := htermBound ((N - 2 - j.val) * L + (L - 1 - r)) hm J1 J1_z
                  hJ1err hJ1B hJ1zB a b c
                calc (((L - r : ℕ) : ℝ) / (L : ℝ)) * |_| + (1 / (L : ℝ)) * |_|
                  _ ≤ (((L - r : ℕ) : ℝ) / (L : ℝ)) * errOne + (1 / (L : ℝ)) * errOne :=
                      add_le_add (mul_le_mul_of_nonneg_left b0 hLr0)
                        (mul_le_mul_of_nonneg_left b1 h1L0)
                  _ = (((L - r : ℕ) : ℝ) / (L : ℝ) + 1 / (L : ℝ)) * errOne := by ring
                  _ ≤ (1 + 1) * errOne :=
                      mul_le_mul_of_nonneg_right (add_le_add hLr1 h1L) herrNonneg
                  _ = 2 * errOne := by ring
            _ = 2 * 27 * errOne := by simp; ring
      _ = 2 * (L : ℝ) * 27 * errOne := by simp; ring
  by_cases hc1 : 0 < j.val <;> by_cases hc2 : j.val + 1 < N <;>
    simp only [hc1, hc2, ↓reduceIte, add_zero, zero_add, sub_self, abs_zero]
  · rw [show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by ring]
    exact (abs_add_le _ _).trans (by linarith [hB1 hc1, hB2 hc2])
  · exact (hB1 hc1).trans (by linarith [show 0 ≤ (L : ℝ) * 27 * errOne by positivity])
  · exact (hB2 hc2).trans (by linarith [show 0 ≤ (L : ℝ) * 27 * errOne by positivity])
  · positivity

/-! ### 3. Fast Integer Gram Positivity and Cauchy–Schwarz Perturbation -/

/-- Dot product of two `List Int` vectors. -/
@[expose] def dotIntList : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotIntList xs ys
  | _, _ => 0

/-- Checks one row of the integer Gram identity $M = L^\top L + \delta I$. -/
@[expose] def isGramAddDiagRow (δ : Int) (i : Nat) (Li : List Int) :
    Nat → List (List Int) → List Int → Bool
  | _, [], [] => true
  | j, Lj :: Lrest, m :: mrest =>
    let target := dotIntList Li Lj + (if i = j then δ else 0)
    decide (m = target) && isGramAddDiagRow δ i Li (j + 1) Lrest mrest
  | _, _, _ => false

/-- Row-wise recursive helper checking $M = L^\top L + \delta I$. -/
@[expose] def isGramAddDiagRowsAux (δ : Int) (Lall : List (List Int)) :
    Nat → List (List Int) → List (List Int) → Bool
  | _, [], [] => true
  | i, Li :: Lrest, Mi :: Mrest =>
    isGramAddDiagRow δ i Li 0 Lall Mi && isGramAddDiagRowsAux δ Lall (i + 1) Lrest Mrest
  | _, _, _ => false

/-- Checks the full integer Gram certificate $M = L^\top L + \delta I$. -/
@[expose] def isGramAddDiagRows (δ : Int) (L M : List (List Int)) : Bool :=
  isGramAddDiagRowsAux δ L 0 L M

private lemma dotIntList_eq_sum (xs ys : List Int) (m : ℕ)
    (hx : xs.length = m) (hy : ys.length = m) :
    (dotIntList xs ys : ℝ) =
      ∑ k : Fin m, (xs.getD k.val 0 : ℝ) * (ys.getD k.val 0 : ℝ) := by
  induction xs generalizing ys m with
  | nil =>
    cases ys with
    | nil =>
      have hm : m = 0 := by simpa using hx.symm
      subst hm; simp [dotIntList]
    | cons _ _ =>
      simp [← hx] at hy
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp [← hy] at hx
    | cons y ys =>
      cases m with
      | zero => simp at hx
      | succ m =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        simp only [dotIntList, Int.cast_add, Int.cast_mul, Fin.sum_univ_succ]
        rw [ih ys m hx hy]
        simp

private lemma isGramAddDiagRow_eq {δ : Int} {i : Nat} {Li : List Int}
    {j0 : Nat} {Lrest : List (List Int)} {Mrow_i : List Int}
    (h : isGramAddDiagRow δ i Li j0 Lrest Mrow_i = true)
    (h1 : Lrest.length = Mrow_i.length) :
    ∀ k : ℕ, k < Mrow_i.length →
      Mrow_i.getD k 0 =
        dotIntList Li (Lrest.getD k []) + (if i = j0 + k then δ else 0) := by
  induction Lrest generalizing j0 Mrow_i with
  | nil =>
    cases Mrow_i with
    | nil => intro k hk; simp at hk
    | cons _ _ => simp [isGramAddDiagRow] at h
  | cons Lj Lrest ih =>
    cases Mrow_i with
    | nil => simp [isGramAddDiagRow] at h
    | cons m mrest =>
      simp only [isGramAddDiagRow, Bool.and_eq_true, decide_eq_true_eq] at h
      intro k hk
      cases k with
      | zero => simpa using h.1
      | succ k =>
        have hlen : Lrest.length = mrest.length := by simpa using h1
        have hk' : k < mrest.length := by simpa using hk
        have ih' := ih h.2 hlen k hk'
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih'

private lemma isGramAddDiagRowsAux_eq {δ : Int} {Lall : List (List Int)}
    {i0 : Nat} {Lsub Msub : List (List Int)}
    (h : isGramAddDiagRowsAux δ Lall i0 Lsub Msub = true) :
    Lsub.length = Msub.length ∧
      ∀ r : ℕ, r < Msub.length →
        isGramAddDiagRow δ (i0 + r) (Lsub.getD r []) 0 Lall (Msub.getD r []) = true := by
  induction Lsub generalizing i0 Msub with
  | nil =>
    cases Msub with
    | nil => simp
    | cons _ _ => simp [isGramAddDiagRowsAux] at h
  | cons Li Lrest ih =>
    cases Msub with
    | nil => simp [isGramAddDiagRowsAux] at h
    | cons Mi Mrest =>
      simp only [isGramAddDiagRowsAux, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih h.2
      refine ⟨by simp [h1], fun r hr ↦ ?_⟩
      cases r with
      | zero => simpa using h.1
      | succ r =>
        have hr' : r < Mrest.length := by simpa using hr
        have h2' := h2 r hr'
        simpa [Nat.add_assoc, Nat.add_comm 1 r] using h2'

private lemma isGramAddDiagRow_length {δ : Int} {i : Nat} {Li : List Int}
    {j0 : Nat} {Lall : List (List Int)} {Mi : List Int}
    (h : isGramAddDiagRow δ i Li j0 Lall Mi = true) :
    Lall.length = Mi.length := by
  induction Lall generalizing j0 Mi with
  | nil =>
    cases Mi with
    | nil => rfl
    | cons _ _ => simp [isGramAddDiagRow] at h
  | cons _ _ ih =>
    cases Mi with
    | nil => simp [isGramAddDiagRow] at h
    | cons _ _ =>
      simp only [isGramAddDiagRow, Bool.and_eq_true] at h
      simp [ih h.2]

theorem isGramAddDiagRows_lower {m : ℕ} (δ S : Int) (hδ : 0 < δ) (hS : 0 < S)
    (Lrows Mrows : List (List Int))
    (hLlen : Lrows.length = m)
    (hLcol : ∀ r ∈ Lrows, r.length = m)
    (hchk : isGramAddDiagRows δ Lrows Mrows = true)
    (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j : Fin m, M i j = ((Mrows.getD i.val []).getD j.val 0 : ℝ) / (S : ℝ)) :
    M.IsSymm ∧ ∀ v : Fin m → ℝ, ((δ : ℝ) / (S : ℝ)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨hLMlen, hrow⟩ := isGramAddDiagRowsAux_eq hchk
  have hMlen : Mrows.length = m := by omega
  have hEntry : ∀ i j : Fin m,
      M i j = (S : ℝ)⁻¹ *
        ((∑ k : Fin m, (Lrows.getD i.val [] |>.getD k.val 0 : ℝ) *
            (Lrows.getD j.val [] |>.getD k.val 0 : ℝ)) +
          if i = j then (δ : ℝ) else 0) := by
    intro i j
    have hi : i.val < Mrows.length := by omega
    have hr := hrow i.val hi
    have hcolLen : Lrows.length = (Mrows.getD i.val []).length := isGramAddDiagRow_length hr
    have hj : j.val < (Mrows.getD i.val []).length := by omega
    have hrow_eq := isGramAddDiagRow_eq hr hcolLen j.val hj
    rw [hM i j, hrow_eq]
    have hLi : (Lrows.getD i.val []).length = m := by
      have hiL : i.val < Lrows.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
      exact hLcol _ (List.getElem_mem hiL)
    have hLj : (Lrows.getD j.val []).length = m := by
      have hjL : j.val < Lrows.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL]
      exact hLcol _ (List.getElem_mem hjL)
    push_cast
    rw [dotIntList_eq_sum _ _ m hLi hLj]
    have hij : (i.val = j.val) ↔ (i = j) := Fin.ext_iff.symm
    simp only [zero_add, hij]
    split_ifs <;> [ring; ring]
  have hSymm : M.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, hEntry i j, hEntry j i]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  refine ⟨hSymm, fun v ↦ ?_⟩
  have hquad : v ⬝ᵥ (M *ᵥ v) =
      (S : ℝ)⁻¹ *
        ((∑ k : Fin m, (∑ i : Fin m, (Lrows.getD i.val [] |>.getD k.val 0 : ℝ) * v i) ^ 2) +
          (δ : ℝ) * (v ⬝ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, hEntry, Finset.mul_sum]
    have hsplit1 :
        (∑ x : Fin m, ∑ i : Fin m,
          v x * ((S : ℝ)⁻¹ *
              ((∑ k : Fin m, (Lrows.getD x.val [] |>.getD k.val 0 : ℝ) *
                  (Lrows.getD i.val [] |>.getD k.val 0 : ℝ)) +
                if x = i then (δ : ℝ) else 0) * v i)) =
        (S : ℝ)⁻¹ *
          ((∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m,
              ((Lrows.getD i.val [] |>.getD k.val 0 : ℝ) * v i) *
              ((Lrows.getD j.val [] |>.getD k.val 0 : ℝ) * v j)) +
            (δ : ℝ) * (∑ i : Fin m, v i * v i)) := by
      calc _
        _ = ∑ i : Fin m, ∑ j : Fin m,
              (S : ℝ)⁻¹ * ((∑ k : Fin m,
                  ((Lrows.getD i.val [] |>.getD k.val 0 : ℝ) * v i) *
                  ((Lrows.getD j.val [] |>.getD k.val 0 : ℝ) * v j)) +
                v i * (if i = j then (δ : ℝ) else 0) * v j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ by ring
            · ring
        _ = (S : ℝ)⁻¹ * (∑ i : Fin m, ∑ j : Fin m,
              ((∑ k : Fin m,
                  ((Lrows.getD i.val [] |>.getD k.val 0 : ℝ) * v i) *
                  ((Lrows.getD j.val [] |>.getD k.val 0 : ℝ) * v j)) +
                v i * (if i = j then (δ : ℝ) else 0) * v j)) := by
            simp_rw [← Finset.mul_sum]
        _ = (S : ℝ)⁻¹ * ((∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
                ((Lrows.getD i.val [] |>.getD k.val 0 : ℝ) * v i) *
                ((Lrows.getD j.val [] |>.getD k.val 0 : ℝ) * v j)) +
              ∑ i : Fin m, ∑ j : Fin m, v i * (if i = j then (δ : ℝ) else 0) * v j) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (S : ℝ)⁻¹ * ((∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m,
                ((Lrows.getD i.val [] |>.getD k.val 0 : ℝ) * v i) *
                ((Lrows.getD j.val [] |>.getD k.val 0 : ℝ) * v j)) +
              (δ : ℝ) * (∑ i : Fin m, v i * v i)) := by
            congr 1; congr 1
            · rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i]
              · simp; ring
              · intro j _ hne; simp [Ne.symm hne]
              · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hsplit1]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    · simp only [Finset.mul_sum]
  rw [hquad]
  have hsq : 0 ≤ ∑ k : Fin m, (∑ i : Fin m, (Lrows.getD i.val [] |>.getD k.val 0 : ℝ) * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [div_eq_mul_inv, mul_comm (δ : ℝ) (S : ℝ)⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsq) (by positivity)

private lemma dotProduct_self_pos_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (f := fun j : Fin m ↦ v j * v j)
      (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))

theorem posDef_of_intGramAddDiag {m : ℕ} (δ S : Int) (hδ : 0 < δ) (hS : 0 < S)
    (Lrows Mrows : List (List Int))
    (hLlen : Lrows.length = m) (hLcol : ∀ r ∈ Lrows, r.length = m)
    (hchk : isGramAddDiagRows δ Lrows Mrows = true)
    (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j : Fin m, M i j = ((Mrows.getD i.val []).getD j.val 0 : ℝ) / (S : ℝ)) :
    M.PosDef := by
  obtain ⟨hSymm, hlow⟩ := isGramAddDiagRows_lower δ S hδ hS Lrows Mrows hLlen hLcol hchk M hM
  have hδS : (0 : ℝ) < (δ : ℝ) / (S : ℝ) := by
    have hδp : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    have hSp : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    exact div_pos hδp hSp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun v hv ↦ ?_
  have hvpos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
  exact lt_of_lt_of_le (mul_pos hδS hvpos) (hlow v)

theorem posDef_of_entrywise_near_posDefLower {m : ℕ}
    {M_ref M_tgt : Matrix (Fin m) (Fin m) ℝ}
    (hSymm : M_tgt.IsSymm)
    {c_low ε : ℝ} (hε : 0 ≤ ε)
    (hlow : ∀ v : Fin m → ℝ, c_low * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M_ref *ᵥ v))
    (hnear : ∀ i j : Fin m, |M_tgt i j - M_ref i j| ≤ ε)
    (hgap : (m : ℝ) * ε < c_low) :
    M_tgt.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun v hv ↦ ?_
  have hvpos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
  have hdiff : |v ⬝ᵥ (M_tgt *ᵥ v) - v ⬝ᵥ (M_ref *ᵥ v)| ≤ (m : ℝ) * ε * (v ⬝ᵥ v) := by
    have hsub : v ⬝ᵥ (M_tgt *ᵥ v) - v ⬝ᵥ (M_ref *ᵥ v) =
        ∑ i : Fin m, ∑ j : Fin m, v i * (M_tgt i j - M_ref i j) * v j := by
      simp only [dotProduct, Matrix.mulVec, mul_sub, sub_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub]
    calc |∑ i : Fin m, ∑ j : Fin m, v i * (M_tgt i j - M_ref i j) * v j|
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, |v i * (M_tgt i j - M_ref i j) * v j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ε * (|v i| * |v j|) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          calc |v i| * |M_tgt i j - M_ref i j| * |v j|
            _ ≤ |v i| * ε * |v j| := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hnear i j) (abs_nonneg _)) (abs_nonneg _)
            _ = ε * (|v i| * |v j|) := by ring
      _ = ε * (∑ i : Fin m, |v i|) ^ 2 := by
          rw [sq, Finset.sum_mul]
          simp only [Finset.mul_sum]
      _ ≤ ε * ((m : ℝ) * ∑ i : Fin m, |v i| ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hε
          have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (|v i| - |v j|) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hexp : ∑ i : Fin m, ∑ j : Fin m, (|v i| - |v j|) ^ 2 =
              2 * ((m : ℝ) * ∑ i : Fin m, |v i| ^ 2) - 2 * (∑ i : Fin m, |v i|) ^ 2 := by
            have h1 : ∀ i j : Fin m, (|v i| - |v j|) ^ 2 =
                |v i| ^ 2 + |v j| ^ 2 - 2 * (|v i| * |v j|) := fun i j ↦ by ring
            have hcross : ∑ i : Fin m, ∑ j : Fin m, 2 * (|v i| * |v j|) =
                2 * (∑ i : Fin m, |v i|) ^ 2 := by
              rw [sq, Finset.sum_mul]
              simp only [Finset.mul_sum]
            simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hsum_m : (∑ _i : Fin m, (m : ℝ) * ∑ x : Fin m, |v x| ^ 2) =
                (m : ℝ) * (m : ℝ) * ∑ x : Fin m, |v x| ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            rw [← Finset.mul_sum]
            linarith [hcross, hsum_m]
          linarith
      _ = (m : ℝ) * ε * (v ⬝ᵥ v) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq_abs]; ring
  have h1 := (abs_le.mp hdiff).1
  have hlt : (m : ℝ) * ε * (v ⬝ᵥ v) < c_low * (v ⬝ᵥ v) :=
    mul_lt_mul_of_pos_right hgap hvpos
  have h2 := hlow v
  have hstar : star v = v := star_trivial v
  rw [hstar]
  linarith

/-! ### 4. Gain-Parameterized Closed-Loop LMI Matrix and Lipschitz Perturbation Bound -/

/-- Controller internal state matrix $\tilde{A}_d = E_d^{-1}(A_d + B_d K_1)$ parameterized by
`(K1, K2)`. -/
@[expose] noncomputable def tildeAdOfGains {N : ℕ} (D : ℝ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (matrixEd D N)⁻¹ * (matrixAd N + matrixBd N * K1)

/-- Controller plant-coupling matrix $\tilde{B}_d = E_d^{-1} B_d K_2$ parameterized by `K2`. -/
@[expose] noncomputable def tildeBdOfGains {n N : ℕ} (D : ℝ)
    (K2 : Matrix (Fin 1) (Fin n) ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  (matrixEd D N)⁻¹ * (matrixBd N * K2)

/-- Augmented gain row $[K_2,\, K_1,\, 0]$ parameterized by `(K1, K2)`. -/
@[expose] noncomputable def barKOfGains {n N : ℕ} (l : ℕ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ) :
    Matrix (Fin 1) (AugIdx n N l) ℝ :=
  Matrix.of fun r idx ↦
    match idx with
    | Sum.inl (Sum.inl i) => K2 r i
    | Sum.inl (Sum.inr j) => K1 r j
    | Sum.inr _ => 0

/-- Augmented closed-loop drift matrix $\mathcal{A}$ parameterized by `(K1, K2)`. -/
@[expose] noncomputable def mathcalAOfGains {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ) :
    Matrix (AugIdx n N l) (AugIdx n N l) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks A 0 (tildeBdOfGains D K2) (tildeAdOfGains D K1))
    0 0 (-(1 / D) • matrixM l)

/-- LMI top-left block $\Psi$ parameterized by `(K1, K2)`. -/
@[expose] noncomputable def matrixPsiOfGains {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ) :
    Matrix (AugIdx n N l) (AugIdx n N l) ℝ :=
  (mathcalAOfGains A D N l K1 K2)ᵀ * P + P * (mathcalAOfGains A D N l K1 K2) +
    (α * (1 + D)) • ((barKOfGains l K1 K2)ᵀ * (barKOfGains l K1 K2)) -
    (α / D) • (barQ n N l) +
    P * (mathcalB1 n N l) * (barKOfGains l K1 K2) +
    (barKOfGains l K1 K2)ᵀ * (mathcalB1 n N l)ᵀ * P

/-- Closed-loop LMI matrix $\Lambda$ parameterized by `(K1, K2)`. -/
@[expose] noncomputable def matrixLambdaOfGains {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ) (N l : ℕ)
    (K1 : Matrix (Fin 1) (Fin N) ℝ) (K2 : Matrix (Fin 1) (Fin n) ℝ)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ) :
    Matrix (LambdaIdx n N l) (LambdaIdx n N l) ℝ :=
  Matrix.fromBlocks (matrixPsiOfGains A D N l K1 K2 P α) (P * mathcalB2 B N l)
    ((mathcalB2 B N l)ᵀ * P) (Matrix.of fun _ _ ↦ -α)

theorem matrixLambda_eq_ofGains {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ) (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ) :
    matrixLambda A B K D N l P α =
      matrixLambdaOfGains A B D N l (gainK1 A B K D N) (gainK2 A K D) P α :=
  rfl

private lemma abs_barK_diff_le {n N l : ℕ}
    {K1 K1' : Matrix (Fin 1) (Fin N) ℝ} {K2 K2' : Matrix (Fin 1) (Fin n) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (h1 : ∀ j : Fin N, |K1 0 j - K1' 0 j| ≤ ε)
    (h2 : ∀ i : Fin n, |K2 0 i - K2' 0 i| ≤ ε)
    (idx : AugIdx n N l) :
    |barKOfGains l K1 K2 0 idx - barKOfGains l K1' K2' 0 idx| ≤ ε := by
  rcases idx with (i | j) | k
  · exact h2 i
  · exact h1 j
  · simp only [barKOfGains, Matrix.of_apply, sub_self, abs_zero]
    exact hε

private lemma vecLD_abs_sum_le (l : ℕ) :
    ∑ k : Fin l, |vecLD l k 0| ≤ (l : ℝ) ^ 2 := by
  have h1 : ∀ k : Fin l, |vecLD l k 0| ≤ (2 * (k.val : ℝ) + 1) := by
    intro k
    have hk0 : (0 : ℝ) ≤ 2 * (k.val : ℝ) + 1 := by positivity
    have h1ge : (1 : ℝ) ≤ 2 * (k.val : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k.val by positivity]
    have hveq : vecLD l k 0 = 1 := rfl
    rw [hveq, abs_one]
    exact h1ge
  calc ∑ k : Fin l, |vecLD l k 0|
    _ ≤ ∑ k : Fin l, (2 * (k.val : ℝ) + 1) := Finset.sum_le_sum fun k _ ↦ h1 k
    _ = (l : ℝ) ^ 2 := by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [Fin.sum_univ_castSucc]
          have ih' : (∑ i : Fin l, (2 * ((i.castSucc : Fin (l + 1)).val : ℝ) + 1)) =
              (l : ℝ) ^ 2 := by
            simpa using ih
          rw [ih']
          simp [Fin.val_last]
          ring

theorem abs_matrixLambdaOfGains_sub_le {n N l : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ)
    (K1 K1' : Matrix (Fin 1) (Fin N) ℝ) (K2 K2' : Matrix (Fin 1) (Fin n) ℝ)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ)
    {ε M_E M_P M_K : ℝ} (hε : 0 ≤ ε)
    (h1 : ∀ j : Fin N, |K1 0 j - K1' 0 j| ≤ ε)
    (h2 : ∀ i : Fin n, |K2 0 i - K2' 0 i| ≤ ε)
    (hE : ∀ j : Fin N, |(matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩| ≤ M_E)
    (hP : ∀ r c : AugIdx n N l, |P r c| ≤ M_P)
    (hK : ∀ idx : AugIdx n N l, |barKOfGains l K1' K2' 0 idx| ≤ M_K)
    (r c : LambdaIdx n N l) :
    |(-matrixLambdaOfGains A B D N l K1 K2 P α) r c -
        (-matrixLambdaOfGains A B D N l K1' K2' P α) r c| ≤
      ε * (2 * (N : ℝ) * M_E * M_P + |α * (1 + D)| * (2 * M_K + ε) + 2 * M_P * (l : ℝ) ^ 2) := by
  have hM_E0 : 0 ≤ M_E := le_trans (abs_nonneg _) (hE ⟨0, by omega⟩)
  have hM_P0 : 0 ≤ M_P := le_trans (abs_nonneg _) (hP (Sum.inl (Sum.inr ⟨0, by omega⟩))
    (Sum.inl (Sum.inr ⟨0, by omega⟩)))
  have hM_K0 : 0 ≤ M_K := le_trans (abs_nonneg _) (hK (Sum.inl (Sum.inr ⟨0, by omega⟩)))
  rcases r with r | r <;> rcases c with c | c
  · simp only [Matrix.neg_apply, matrixLambdaOfGains, Matrix.fromBlocks_apply₁₁, neg_sub_neg]
    rw [abs_sub_comm]
    have hAd_diff : ∀ j₁ j₂ : Fin N,
        |tildeAdOfGains D K1 j₁ j₂ - tildeAdOfGains D K1' j₁ j₂| ≤ M_E * ε := by
      intro j₁ j₂
      dsimp only [tildeAdOfGains]
      have heq : ((matrixEd D N)⁻¹ * (matrixAd N + matrixBd N * K1)) j₁ j₂ -
          ((matrixEd D N)⁻¹ * (matrixAd N + matrixBd N * K1')) j₁ j₂ =
          (matrixEd D N)⁻¹ j₁ ⟨N - 1, by omega⟩ * (K1 0 j₂ - K1' 0 j₂) := by
        simp only [Matrix.mul_apply, Matrix.add_apply, matrixBd_eq, Matrix.of_apply]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨N - 1, by omega⟩]
        · have hN1 : (N - 1) + 1 = N := by omega
          simp [hN1]; ring
        · intro b _ hne
          have hb0 : b.val ≠ N - 1 := fun hval ↦ hne (Fin.ext hval)
          have hb : b.val + 1 ≠ N := by omega
          simp [hb]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [heq, abs_mul]
      exact mul_le_mul (hE j₁) (h1 j₂) (abs_nonneg _) hM_E0
    have hBd_diff : ∀ (j : Fin N) (i : Fin n),
        |tildeBdOfGains D K2 j i - tildeBdOfGains D K2' j i| ≤ M_E * ε := by
      intro j i
      dsimp only [tildeBdOfGains]
      have heq : ((matrixEd D N)⁻¹ * (matrixBd N * K2)) j i -
          ((matrixEd D N)⁻¹ * (matrixBd N * K2')) j i =
          (matrixEd D N)⁻¹ j ⟨N - 1, by omega⟩ * (K2 0 i - K2' 0 i) := by
        simp only [Matrix.mul_apply, matrixBd_eq, Matrix.of_apply]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨N - 1, by omega⟩]
        · have hN1 : (N - 1) + 1 = N := by omega
          simp [hN1]; ring
        · intro b _ hne
          have hb0 : b.val ≠ N - 1 := fun hval ↦ hne (Fin.ext hval)
          have hb : b.val + 1 ≠ N := by omega
          simp [hb]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [heq, abs_mul]
      exact mul_le_mul (hE j) (h2 i) (abs_nonneg _) hM_E0
    have hA_diff_row : ∀ r' c' : AugIdx n N l,
        |mathcalAOfGains A D N l K1 K2 r' c' - mathcalAOfGains A D N l K1' K2' r' c'| ≤
          if ∃ j : Fin N, r' = Sum.inl (Sum.inr j) then M_E * ε else 0 := by
      intro r' c'
      rcases r' with (i | j) | k <;> rcases c' with (i' | j') | k' <;>
        simp [mathcalAOfGains, hAd_diff, hBd_diff, mul_nonneg hM_E0 hε]
    have hAP1 : |((mathcalAOfGains A D N l K1 K2)ᵀ * P) r c -
        ((mathcalAOfGains A D N l K1' K2')ᵀ * P) r c| ≤ (N : ℝ) * M_E * M_P * ε := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_sub_distrib, ← sub_mul]
      calc |∑ x : AugIdx n N l,
            (mathcalAOfGains A D N l K1 K2 x r - mathcalAOfGains A D N l K1' K2' x r) * P x c|
        _ ≤ ∑ x : AugIdx n N l,
              |(mathcalAOfGains A D N l K1 K2 x r - mathcalAOfGains A D N l K1' K2' x r) *
                P x c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : AugIdx n N l,
              (if ∃ j : Fin N, x = Sum.inl (Sum.inr j) then M_E * ε * M_P else 0) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [abs_mul]
            split_ifs with hx
            · exact mul_le_mul (by simpa [hx] using hA_diff_row x r) (hP x c)
                (abs_nonneg _) (mul_nonneg hM_E0 hε)
            · have h0 : |mathcalAOfGains A D N l K1 K2 x r -
                  mathcalAOfGains A D N l K1' K2' x r| ≤ 0 := by
                simpa [hx] using hA_diff_row x r
              have h0' := le_antisymm h0 (abs_nonneg _)
              simp [h0']
        _ = (N : ℝ) * M_E * M_P * ε := by
            simp [Fintype.sum_sum_type]; ring
    have hAP2 : |(P * mathcalAOfGains A D N l K1 K2) r c -
        (P * mathcalAOfGains A D N l K1' K2') r c| ≤ (N : ℝ) * M_E * M_P * ε := by
      simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, ← mul_sub]
      calc |∑ x : AugIdx n N l,
            P r x * (mathcalAOfGains A D N l K1 K2 x c - mathcalAOfGains A D N l K1' K2' x c)|
        _ ≤ ∑ x : AugIdx n N l,
              |P r x * (mathcalAOfGains A D N l K1 K2 x c -
                mathcalAOfGains A D N l K1' K2' x c)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : AugIdx n N l,
              (if ∃ j : Fin N, x = Sum.inl (Sum.inr j) then M_P * (M_E * ε) else 0) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [abs_mul]
            split_ifs with hx
            · exact mul_le_mul (hP r x) (by simpa [hx] using hA_diff_row x c)
                (abs_nonneg _) hM_P0
            · have h0 : mathcalAOfGains A D N l K1 K2 x c -
                  mathcalAOfGains A D N l K1' K2' x c = 0 := by
                have := hA_diff_row x c
                simp only [hx, ite_false, abs_nonpos_iff] at this
                exact this
              simp [h0]
        _ = (N : ℝ) * M_E * M_P * ε := by
            simp [Fintype.sum_sum_type]; ring
    have hKK : |((α * (1 + D)) • ((barKOfGains l K1 K2)ᵀ * barKOfGains l K1 K2)) r c -
        ((α * (1 + D)) • ((barKOfGains l K1' K2')ᵀ * barKOfGains l K1' K2')) r c| ≤
        |α * (1 + D)| * (2 * M_K + ε) * ε := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      have hre : (α * (1 + D)) * (barKOfGains l K1 K2 0 r * barKOfGains l K1 K2 0 c) -
          (α * (1 + D)) * (barKOfGains l K1' K2' 0 r * barKOfGains l K1' K2' 0 c) =
          (α * (1 + D)) *
            ((barKOfGains l K1 K2 0 r - barKOfGains l K1' K2' 0 r) * barKOfGains l K1' K2' 0 c +
              barKOfGains l K1 K2 0 r * (barKOfGains l K1 K2 0 c - barKOfGains l K1' K2' 0 c)) := by
        ring
      rw [hre, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have d_r := abs_barK_diff_le hε h1 h2 r
      have d_c := abs_barK_diff_le hε h1 h2 c
      have hbr : |barKOfGains l K1 K2 0 r| ≤ M_K + ε := by
        have htri : |barKOfGains l K1 K2 0 r| ≤
            |barKOfGains l K1 K2 0 r - barKOfGains l K1' K2' 0 r| +
              |barKOfGains l K1' K2' 0 r| := by
          simpa using abs_add_le (barKOfGains l K1 K2 0 r - barKOfGains l K1' K2' 0 r)
            (barKOfGains l K1' K2' 0 r)
        linarith [hK r]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 := mul_le_mul d_r (hK c) (abs_nonneg _) hε
      have t2 := mul_le_mul hbr d_c (abs_nonneg _) (by positivity)
      linarith
    have hPB1 : |(P * mathcalB1 n N l * barKOfGains l K1 K2) r c -
        (P * mathcalB1 n N l * barKOfGains l K1' K2') r c| ≤ M_P * (l : ℝ) ^ 2 * ε := by
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, ← mul_sub]
      rw [abs_mul]
      have hPB_bound : |(P * mathcalB1 n N l) r 0| ≤ M_P * (l : ℝ) ^ 2 := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, mathcalB1_inl, mul_zero,
          Finset.sum_const_zero, zero_add, mathcalB1_inr]
        calc |∑ k : Fin l, P r (Sum.inr k) * vecLD l k 0|
          _ ≤ ∑ k : Fin l, |P r (Sum.inr k) * vecLD l k 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin l, M_P * |vecLD l k 0| := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hP r (Sum.inr k)) (abs_nonneg _)
          _ = M_P * ∑ k : Fin l, |vecLD l k 0| := (Finset.mul_sum _ _ _).symm
          _ ≤ M_P * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (vecLD_abs_sum_le l) hM_P0
      exact mul_le_mul hPB_bound (abs_barK_diff_le hε h1 h2 c) (abs_nonneg _) (by positivity)
    have hPB2 : |((barKOfGains l K1 K2)ᵀ * (mathcalB1 n N l)ᵀ * P) r c -
        ((barKOfGains l K1' K2')ᵀ * (mathcalB1 n N l)ᵀ * P) r c| ≤ M_P * (l : ℝ) ^ 2 * ε := by
      have heq : ∀ K_g1 K_g2,
          ((barKOfGains l K_g1 K_g2)ᵀ * (mathcalB1 n N l)ᵀ * P) r c =
          (Pᵀ * mathcalB1 n N l * barKOfGains l K_g1 K_g2) c r := fun K_g1 K_g2 ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [heq K1 K2, heq K1' K2']
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, ← mul_sub]
      rw [abs_mul]
      have hPB_bound : |(Pᵀ * mathcalB1 n N l) c 0| ≤ M_P * (l : ℝ) ^ 2 := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, mathcalB1_inl, mul_zero,
          Finset.sum_const_zero, zero_add, mathcalB1_inr, Matrix.transpose_apply]
        calc |∑ k : Fin l, P (Sum.inr k) c * vecLD l k 0|
          _ ≤ ∑ k : Fin l, |P (Sum.inr k) c * vecLD l k 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin l, M_P * |vecLD l k 0| := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hP (Sum.inr k) c) (abs_nonneg _)
          _ = M_P * ∑ k : Fin l, |vecLD l k 0| := (Finset.mul_sum _ _ _).symm
          _ ≤ M_P * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (vecLD_abs_sum_le l) hM_P0
      exact mul_le_mul hPB_bound (abs_barK_diff_le hε h1 h2 r) (abs_nonneg _) (by positivity)
    dsimp only [matrixPsiOfGains, Matrix.add_apply, Matrix.sub_apply]
    have hsplit : ∀ a1 a2 a3 a4 a5 a6 b1 b2 b3 b5 b6 : ℝ,
        (a1 + a2 + a3 - a4 + a5 + a6) - (b1 + b2 + b3 - a4 + b5 + b6) =
          (a1 - b1) + (a2 - b2) + (a3 - b3) + (a5 - b5) + (a6 - b6) :=
        fun _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
    have htri5 : ∀ x1 x2 x3 x4 x5 : ℝ,
        |x1 + x2 + x3 + x4 + x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := fun x1 x2 x3 x4 x5 ↦ by
      linarith [abs_add_le (x1 + x2 + x3 + x4) x5, abs_add_le (x1 + x2 + x3) x4,
        abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
    rw [hsplit]
    have hbound := htri5
      (((mathcalAOfGains A D N l K1 K2)ᵀ * P) r c -
        ((mathcalAOfGains A D N l K1' K2')ᵀ * P) r c)
      ((P * mathcalAOfGains A D N l K1 K2) r c -
        (P * mathcalAOfGains A D N l K1' K2') r c)
      (((α * (1 + D)) • ((barKOfGains l K1 K2)ᵀ * barKOfGains l K1 K2)) r c -
        ((α * (1 + D)) • ((barKOfGains l K1' K2')ᵀ * barKOfGains l K1' K2')) r c)
      ((P * mathcalB1 n N l * barKOfGains l K1 K2) r c -
        (P * mathcalB1 n N l * barKOfGains l K1' K2') r c)
      (((barKOfGains l K1 K2)ᵀ * (mathcalB1 n N l)ᵀ * P) r c -
        ((barKOfGains l K1' K2')ᵀ * (mathcalB1 n N l)ᵀ * P) r c)
    linarith [hbound, hAP1, hAP2, hKK, hPB1, hPB2, show (((N : ℝ) * M_E * M_P * ε +
      (N : ℝ) * M_E * M_P * ε) + |α * (1 + D)| * (2 * M_K + ε) * ε) +
      M_P * (l : ℝ) ^ 2 * ε + M_P * (l : ℝ) ^ 2 * ε =
      ε * (2 * (N : ℝ) * M_E * M_P + |α * (1 + D)| * (2 * M_K + ε) +
        2 * M_P * (l : ℝ) ^ 2) by ring]
  · suffices 0 ≤ ε * (2 * (N : ℝ) * M_E * M_P + |α * (1 + D)| * (2 * M_K + ε) +
        2 * M_P * (l : ℝ) ^ 2) by
      simpa [matrixLambdaOfGains] using this
    positivity
  · suffices 0 ≤ ε * (2 * (N : ℝ) * M_E * M_P + |α * (1 + D)| * (2 * M_K + ε) +
        2 * M_P * (l : ℝ) ^ 2) by
      simpa [matrixLambdaOfGains] using this
    positivity
  · suffices 0 ≤ ε * (2 * (N : ℝ) * M_E * M_P + |α * (1 + D)| * (2 * M_K + ε) +
        2 * M_P * (l : ℝ) ^ 2) by
      simpa [matrixLambdaOfGains] using this
    positivity

end Papers.arxiv_2512_02579
