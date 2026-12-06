module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Dufresne-Piché, Siva Nadarajah,
   "Linearly Stable Generalizations of ESFR Schemes", arXiv:2510.15043,
   https://arxiv.org/abs/2510.15043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15043.LegendreOperators
import Papers.arxiv_2510_15043.ReferenceElement

/-!
# Linearly Stable Generalizations of ESFR Schemes (EESFR and SSDG)

Formalizes Sections 3.1–3.2 (Equations (33)–(44)) of Dufresne-Piché and Nadarajah
(`arXiv:2510.15043v1`):

* General Extended Energy Stable Flux Reconstruction (EESFR) conditions on the symmetric
  filter/correction matrix $\mathbf{Q}$ (conservativeness, symmetry, skew-symmetry of
  $\mathbf{Q}\mathbf{D}$, positive definiteness $\mathbf{M} + \mathbf{Q} \succ 0$, and parity
  commutation $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$), together with the resulting
  symmetry of the right and left correction derivatives $g_R'(-\xi) = -g_L'(\xi)$.
* Two-parameter EESFR matrix $\mathbf{Q}_{EESFR}(q_0, q_1)$ with $\beta_p = \frac{2p-1}{2p-3}$,
  its symmetry, parity commutation, conservativeness for $p \ge 3$, exact positive-definiteness
  characterization $\mathbf{M} + \mathbf{Q}_{EESFR} \succ 0$, recovery of ESFR at $q_1 = 0$,
  and asymptotic collapse to degree-$(p-1)$ ESFR as $q_0 \to \infty$.
* Sobolev Stable Discontinuous Galerkin (SSDG) filter matrix
  $\mathbf{K}_{SSDG} = \frac{1}{2} \sum_{k=1}^p c_k (\mathbf{D}^k)^T \mathbf{M} \mathbf{D}^k$,
  its symmetry, conservativeness, stability for $c_k \ge 0$, two-parameter diagonal form,
  exact positive-definiteness bounds, and asymptotic limits as $c_{p-1} \to \infty$ (collapse to
  degree-$(p-2)$ DG) and $c_p \to \infty$ (collapse to degree-$(p-1)$ ESFR).

## Main declarations

* `IsGeneralEESFR`, `legendreParityMat_mul_massAdd_inv`, `eesfr_corr_symmetry`.
* `eesfrBeta`, `eesfrMatrix`, `eesfrMatrix_isSymm`, `eesfrMatrix_comm_parity`,
  `eesfrMatrix_conservative`, `eesfrMatrix_mul_diffMatrix_skew`, `eesfr_posDef_iff`,
  `eesfrMatrix_isGeneralEESFR`, `eesfrMatrix_isGeneralEESFR_iff`, `eesfrMatrix_q1_zero`,
  `tendsto_eesfr_inv_atTop`.
* `ssdgFilterMatrix`, `ssdgFilterMatrix_isSymm`, `ssdgFilterMatrix_conservative`,
  `ssdgFilterMatrix_posDef_of_nonneg`, `ssdgTwoParamMatrix`, `ssdgTwoParamMatrix_eq_diagonal`,
  `ssdgTwoParam_posDef_iff`, `tendsto_ssdgTwoParam_inv_c_pred_atTop`,
  `tendsto_ssdgTwoParam_inv_c_p_atTop`.

## Source correspondence

* `paper.tex` (`sec:gen`, Subsections 3.1–3.2, Eqs. (33)–(44)).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix Nat Polynomial Topology
open Filter

namespace Papers.arxiv_2510_15043

/-! ## Private Matrix-Unit Helpers -/

private def elemMat {n : ℕ} (a b : Fin n) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = a ∧ j = b then x else 0

private lemma elemMat_apply {n : ℕ} (a b : Fin n) (x : ℝ) (i j : Fin n) :
    elemMat a b x i j = if i = a ∧ j = b then x else 0 := rfl

private lemma elemMat_mulVec {n : ℕ} (a b : Fin n) (x : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (elemMat a b x).mulVec v i = if i = a then x * v b else 0 := by
  simp only [Matrix.mulVec, dotProduct, elemMat_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hia : i = a <;> simp [hia]
  · intro j _ hjb; simp [hjb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma dotProduct_elemMat_mulVec {n : ℕ} (a b : Fin n) (x : ℝ) (v : Fin n → ℝ) :
    star v ⬝ᵥ (elemMat a b x).mulVec v = x * v a * v b := by
  simp only [dotProduct, star_trivial, elemMat_mulVec]
  rw [Finset.sum_eq_single a]
  · simp; ring
  · intro i _ hia; simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma diagonal_mul_elemMat {n : ℕ} (d : Fin n → ℝ) (a b : Fin n) (x : ℝ) :
    Matrix.diagonal d * elemMat a b x = elemMat a b (d a * x) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, elemMat_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hia : i = a
    · subst hia; by_cases hjb : j = b <;> simp [hjb]
    · simp [hia]
  · intro k _ hka; simp [hka]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma elemMat_mul_diagonal {n : ℕ} (a b : Fin n) (x : ℝ) (d : Fin n → ℝ) :
    elemMat a b x * Matrix.diagonal d = elemMat a b (x * d b) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, elemMat_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hjb : j = b
    · subst hjb; by_cases hia : i = a <;> simp [hia]
    · have hbj : b ≠ j := fun h => hjb h.symm
      simp [hjb, hbj]
  · intro k _ hkb; simp [hkb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma elemMat_mul_elemMat {n : ℕ} (a b c d : Fin n) (x y : ℝ) :
    elemMat a b x * elemMat c d y = if b = c then elemMat a d (x * y) else 0 := by
  ext i j
  simp only [Matrix.mul_apply, elemMat_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hbc : b = c
    · subst hbc
      simp only [ite_true, elemMat_apply]
      by_cases hia : i = a
      · subst hia; by_cases hjd : j = d <;> simp [hjd]
      · simp [hia]
    · simp [hbc]
  · intro k _ hkb; simp [hkb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-! ## General EESFR Conditions and Correction-Function Symmetry -/

/-- Structural conditions defining a general Extended Energy Stable Flux Reconstruction
(EESFR) matrix $\mathbf{Q}$ in the Legendre basis: vanishing first row and column, symmetry,
skew-symmetry of $\mathbf{Q}\mathbf{D}$, positive definiteness of $\mathbf{M} + \mathbf{Q}$, and
commutation with the parity reflection matrix $\mathbf{J}$. -/
@[nolint defsWithUnderscore]
def IsGeneralEESFR (p : ℕ) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) : Prop :=
  (∀ j, Q ⟨0, Nat.succ_pos p⟩ j = 0) ∧
    (∀ i, Q i ⟨0, Nat.succ_pos p⟩ = 0) ∧
    Q.IsSymm ∧
    Q * legendreDiffMatrix p + (legendreDiffMatrix p)ᵀ * Qᵀ = 0 ∧
    (legendreMassMatrix p + Q).PosDef ∧
    legendreParityMat p * Q = Q * legendreParityMat p

lemma IsGeneralEESFR_def (p : ℕ) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    IsGeneralEESFR p Q =
      ((∀ j, Q ⟨0, Nat.succ_pos p⟩ j = 0) ∧
        (∀ i, Q i ⟨0, Nat.succ_pos p⟩ = 0) ∧
        Q.IsSymm ∧
        Q * legendreDiffMatrix p + (legendreDiffMatrix p)ᵀ * Qᵀ = 0 ∧
        (legendreMassMatrix p + Q).PosDef ∧
        legendreParityMat p * Q = Q * legendreParityMat p) := by
  unfold IsGeneralEESFR; rfl

/-- The diagonal parity reflection matrix $\mathbf{J}$ commutes with the diagonal Legendre
mass matrix $\mathbf{M}$. -/
theorem legendreParityMat_mul_legendreMassMatrix (p : ℕ) :
    legendreParityMat p * legendreMassMatrix p =
      legendreMassMatrix p * legendreParityMat p := by
  ext i j
  simp only [Matrix.mul_apply, legendreParityMat_apply, legendreMassMatrix_apply,
    ite_mul, mul_ite, zero_mul, mul_zero]
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [hij]

/-- If $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$ and $\mathbf{M} + \mathbf{Q}$ is
invertible, then $\mathbf{J}$ commutes with $(\mathbf{M} + \mathbf{Q})^{-1}$. -/
theorem legendreParityMat_mul_massAdd_inv {p : ℕ}
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hComm : legendreParityMat p * Q = Q * legendreParityMat p)
    (hDet : IsUnit (legendreMassMatrix p + Q).det) :
    legendreParityMat p * (legendreMassMatrix p + Q)⁻¹ =
      (legendreMassMatrix p + Q)⁻¹ * legendreParityMat p := by
  set A := legendreMassMatrix p + Q
  have hJA : legendreParityMat p * A = A * legendreParityMat p := by
    simp only [A, Matrix.mul_add, Matrix.add_mul, legendreParityMat_mul_legendreMassMatrix, hComm]
  calc legendreParityMat p * A⁻¹
      = (A⁻¹ * A) * (legendreParityMat p * A⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hDet, Matrix.one_mul]
    _ = A⁻¹ * (A * legendreParityMat p) * A⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (legendreParityMat p * A) * A⁻¹ := by
          rw [hJA]
    _ = A⁻¹ * legendreParityMat p * (A * A⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = A⁻¹ * legendreParityMat p := by
          rw [Matrix.mul_nonsing_inv _ hDet, Matrix.mul_one]

/-- Symmetry of the Legendre-basis correction derivatives $g_R'(-\xi) = -g_L'(\xi)$ induced by
parity commutation $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$. -/
theorem eesfr_corr_symmetry {p : ℕ}
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hComm : legendreParityMat p * Q = Q * legendreParityMat p)
    (hDet : IsUnit (legendreMassMatrix p + Q).det) (ξ : ℝ) :
    ∑ i : Fin (p + 1),
      (Polynomial.legendre i.1).eval (-ξ) *
        ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p) i) =
    ∑ i : Fin (p + 1),
      (Polynomial.legendre i.1).eval ξ *
        ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p) i) := by
  have hInvComm := legendreParityMat_mul_massAdd_inv hComm hDet
  have hVec :
      (legendreParityMat p).mulVec ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p)) =
        (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p) := by
    rw [Matrix.mulVec_mulVec, hInvComm, ← Matrix.mulVec_mulVec,
      ← legendreLeftVec_eq_parity_mulVec_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hEntry :
      (-1 : ℝ) ^ i.1 * ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p) i) =
        (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p) i := by
    have hi := congr_fun hVec i
    simpa [Matrix.mulVec, dotProduct, legendreParityMat_apply] using hi
  rw [Polynomial.legendre_eval_neg, mul_right_comm, hEntry, mul_comm]

/-- Any general EESFR matrix satisfies inverse parity commutation and correction derivative
symmetry. -/
theorem IsGeneralEESFR.corr_symmetry {p : ℕ}
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (h : IsGeneralEESFR p Q) (ξ : ℝ) :
    legendreParityMat p * (legendreMassMatrix p + Q)⁻¹ =
      (legendreMassMatrix p + Q)⁻¹ * legendreParityMat p ∧
    ∑ i : Fin (p + 1),
      (Polynomial.legendre i.1).eval (-ξ) *
        ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p) i) =
    ∑ i : Fin (p + 1),
      (Polynomial.legendre i.1).eval ξ *
        ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p) i) := by
  have hDet : IsUnit (legendreMassMatrix p + Q).det := h.2.2.2.2.1.det_pos.ne'.isUnit
  exact ⟨legendreParityMat_mul_massAdd_inv h.2.2.2.2.2 hDet,
    eesfr_corr_symmetry h.2.2.2.2.2 hDet ξ⟩

/-! ## Two-Parameter EESFR Schemes -/

/-- Coupling ratio $\beta_p := \frac{2p - 1}{2p - 3}$ for two-parameter EESFR schemes. -/
@[nolint defsWithUnderscore]
def eesfrBeta (p : ℕ) : ℝ :=
  (2 * (p : ℝ) - 1) / (2 * (p : ℝ) - 3)

lemma eesfrBeta_def (p : ℕ) :
    eesfrBeta p = (2 * (p : ℝ) - 1) / (2 * (p : ℝ) - 3) := by
  unfold eesfrBeta; rfl

lemma eesfrBeta_pos {p : ℕ} (hp : 2 ≤ p) : 0 < eesfrBeta p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hnum : 0 < 2 * (p : ℝ) - 1 := by linarith
  have hden : 0 < 2 * (p : ℝ) - 3 := by linarith
  rw [eesfrBeta_def]
  exact div_pos hnum hden

/-- Two-parameter EESFR matrix $\mathbf{Q}_{EESFR}(q_0, q_1)$ in the Legendre basis, with
entries $-\beta_p q_1$ at $(p - 2, p)$ and $(p, p - 2)$, $q_1$ at $(p - 1, p - 1)$, $q_0$ at
$(p, p)$, and $0$ elsewhere. -/
@[nolint defsWithUnderscore]
def eesfrMatrix (p : ℕ) (q₀ q₁ : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j =>
    if (i.1 = p - 2 ∧ j.1 = p) ∨ (i.1 = p ∧ j.1 = p - 2) then -eesfrBeta p * q₁
    else if i.1 = p - 1 ∧ j.1 = p - 1 then q₁
    else if i.1 = p ∧ j.1 = p then q₀
    else 0

lemma eesfrMatrix_def (p : ℕ) (q₀ q₁ : ℝ) :
    eesfrMatrix p q₀ q₁ =
      Matrix.of fun i j =>
        if (i.1 = p - 2 ∧ j.1 = p) ∨ (i.1 = p ∧ j.1 = p - 2) then -eesfrBeta p * q₁
        else if i.1 = p - 1 ∧ j.1 = p - 1 then q₁
        else if i.1 = p ∧ j.1 = p then q₀
        else 0 := by
  unfold eesfrMatrix; rfl

@[simp]
theorem eesfrMatrix_apply (p : ℕ) (q₀ q₁ : ℝ) (i j : Fin (p + 1)) :
    eesfrMatrix p q₀ q₁ i j =
      if (i.1 = p - 2 ∧ j.1 = p) ∨ (i.1 = p ∧ j.1 = p - 2) then -eesfrBeta p * q₁
      else if i.1 = p - 1 ∧ j.1 = p - 1 then q₁
      else if i.1 = p ∧ j.1 = p then q₀
      else 0 := by
  unfold eesfrMatrix; rfl

private lemma eesfrMatrix_eq_elemMat {p : ℕ} (hp : 2 ≤ p) (q₀ q₁ : ℝ) :
    eesfrMatrix p q₀ q₁ =
      elemMat ⟨p - 2, by omega⟩ ⟨p, Nat.lt_succ_self p⟩ (-eesfrBeta p * q₁) +
        elemMat ⟨p, Nat.lt_succ_self p⟩ ⟨p - 2, by omega⟩ (-eesfrBeta p * q₁) +
        elemMat ⟨p - 1, by omega⟩ ⟨p - 1, by omega⟩ q₁ +
        elemMat ⟨p, Nat.lt_succ_self p⟩ ⟨p, Nat.lt_succ_self p⟩ q₀ := by
  ext i j
  simp only [eesfrMatrix_apply, Matrix.add_apply, elemMat_apply, Fin.ext_iff]
  split_ifs <;> first | omega | ring

/-- Symmetry $\mathbf{Q}_{EESFR}^T = \mathbf{Q}_{EESFR}$ of the two-parameter EESFR matrix. -/
theorem eesfrMatrix_isSymm (p : ℕ) (q₀ q₁ : ℝ) : (eesfrMatrix p q₀ q₁).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, eesfrMatrix_apply]
  have h1 :
      ((j.1 = p - 2 ∧ i.1 = p) ∨ (j.1 = p ∧ i.1 = p - 2)) ↔
        ((i.1 = p - 2 ∧ j.1 = p) ∨ (i.1 = p ∧ j.1 = p - 2)) := by tauto
  have h2 : (j.1 = p - 1 ∧ i.1 = p - 1) ↔ (i.1 = p - 1 ∧ j.1 = p - 1) := and_comm
  have h3 : (j.1 = p ∧ i.1 = p) ↔ (i.1 = p ∧ j.1 = p) := and_comm
  simp only [h1, h2, h3]

/-- Parity commutation $\mathbf{J} \mathbf{Q}_{EESFR} = \mathbf{Q}_{EESFR} \mathbf{J}$ for
$p \ge 2$, following from $(-1)^{p-2} = (-1)^p$. -/
theorem eesfrMatrix_comm_parity {p : ℕ} (hp : 2 ≤ p) (q₀ q₁ : ℝ) :
    legendreParityMat p * eesfrMatrix p q₀ q₁ =
      eesfrMatrix p q₀ q₁ * legendreParityMat p := by
  have hpar : (-1 : ℝ) ^ (p - 2) = (-1 : ℝ) ^ p := by
    conv_rhs => rw [show p = (p - 2) + 2 by omega]
    rw [pow_add]; norm_num
  ext i j
  simp only [Matrix.mul_apply, legendreParityMat_apply, eesfrMatrix_apply]
  rw [Finset.sum_eq_single i (fun k _ hki => by simp [Ne.symm hki])
      (fun h => absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j (fun k _ hkj => by simp [hkj])
      (fun h => absurd (Finset.mem_univ j) h)]
  simp only [ite_true]
  split_ifs with h1 h2 h3
  · rcases h1 with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rw [hi, hj, hpar] <;> ring
  · rcases h2 with ⟨hi, hj⟩; rw [hi, hj, mul_comm]
  · rcases h3 with ⟨hi, hj⟩; rw [hi, hj, mul_comm]
  · simp

/-- Conservativeness (vanishing row $0$ and column $0$) of $\mathbf{Q}_{EESFR}$ for $p \ge 3$. -/
theorem eesfrMatrix_conservative {p : ℕ} (hp : 3 ≤ p) (q₀ q₁ : ℝ) :
    (∀ j, eesfrMatrix p q₀ q₁ ⟨0, Nat.succ_pos p⟩ j = 0) ∧
      (∀ i, eesfrMatrix p q₀ q₁ i ⟨0, Nat.succ_pos p⟩ = 0) := by
  refine ⟨fun j => ?_, fun i => ?_⟩
  · simp only [eesfrMatrix_apply]; split_ifs <;> simp_all <;> omega
  · simp only [eesfrMatrix_apply]; split_ifs <;> simp_all <;> omega

private lemma elemMat_mul_matrix {n : ℕ} (a b : Fin n) (x : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (elemMat a b x * M) i j = if i = a then x * M b j else 0 := by
  simp only [Matrix.mul_apply, elemMat_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hia : i = a <;> simp [hia]
  · intro k _ hkb; simp [hkb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Skew-symmetry identity $\mathbf{Q}_{EESFR}\mathbf{D} + \mathbf{D}^T\mathbf{Q}_{EESFR}^T = 0$
for two-parameter EESFR matrices ($p \ge 2$). -/
theorem eesfrMatrix_mul_diffMatrix_skew {p : ℕ} (hp : 2 ≤ p) (q₀ q₁ : ℝ) :
    eesfrMatrix p q₀ q₁ * legendreDiffMatrix p +
      (legendreDiffMatrix p)ᵀ * (eesfrMatrix p q₀ q₁)ᵀ = 0 := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let ip1 : Fin (p + 1) := ⟨p - 1, by omega⟩
  let ip2 : Fin (p + 1) := ⟨p - 2, by omega⟩
  have hDp : ∀ b : Fin (p + 1), legendreDiffMatrix p ip b = 0 := fun b => by
    simp [legendreDiffMatrix_apply, ip, not_lt.mpr (Nat.lt_succ_iff.mp b.2)]
  have hD1 : ∀ b : Fin (p + 1),
      legendreDiffMatrix p ip1 b = if b = ip then 2 * (p : ℝ) - 1 else 0 := fun b => by
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    simp only [legendreDiffMatrix_apply, ip1, ip, Fin.ext_iff]
    by_cases hb : b.1 = p
    · have h1p : p - 1 < p := by omega
      have hodd : Odd (p - (p - 1)) := by rw [show p - (p - 1) = 1 by omega]; exact odd_one
      rw [hb]; simp [h1p, hodd, hcast]; ring
    · have hnb : ¬ (p - 1 < b.1 ∧ Odd (b.1 - (p - 1))) := fun ⟨h, _⟩ =>
        hb (by have := b.2; omega)
      simp [hb, hnb]
  have hD2 : ∀ b : Fin (p + 1),
      legendreDiffMatrix p ip2 b = if b = ip1 then 2 * (p : ℝ) - 3 else 0 := fun b => by
    have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub hp]; norm_num
    simp only [legendreDiffMatrix_apply, ip2, ip1, Fin.ext_iff]
    by_cases hb : b.1 = p - 1
    · have h21 : p - 2 < p - 1 := by omega
      have hodd : Odd (p - 1 - (p - 2)) := by
        rw [show p - 1 - (p - 2) = 1 by omega]; exact odd_one
      rw [hb]; simp [h21, hodd, hcast]; ring
    · have hnb : ¬ (p - 2 < b.1 ∧ Odd (b.1 - (p - 2))) := by
        rintro ⟨h1, h2⟩
        have hbp : b.1 = p := by have := b.2; omega
        rw [hbp, show p - (p - 2) = 2 by omega] at h2
        exact Nat.not_odd_iff_even.mpr even_two h2
      simp [hb, hnb]
  have hne3 : 2 * (p : ℝ) - 3 ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hbeta : -eesfrBeta p * q₁ * (2 * (p : ℝ) - 3) = -(2 * (p : ℝ) - 1) * q₁ := by
    rw [eesfrBeta_def]; field_simp [hne3]
  have hQD : ∀ a b : Fin (p + 1), (eesfrMatrix p q₀ q₁ * legendreDiffMatrix p) a b =
      (if a = ip1 ∧ b = ip then (2 * (p : ℝ) - 1) * q₁ else 0) +
      (if a = ip ∧ b = ip1 then -(2 * (p : ℝ) - 1) * q₁ else 0) := fun a b => by
    rw [eesfrMatrix_eq_elemMat hp]
    simp only [Matrix.add_mul, Matrix.add_apply, elemMat_mul_matrix]
    change (if a = ip2 then -eesfrBeta p * q₁ * legendreDiffMatrix p ip b else 0) +
      (if a = ip then -eesfrBeta p * q₁ * legendreDiffMatrix p ip2 b else 0) +
      (if a = ip1 then q₁ * legendreDiffMatrix p ip1 b else 0) +
      (if a = ip then q₀ * legendreDiffMatrix p ip b else 0) = _
    rw [hDp b, hD1 b, hD2 b]
    have h10 : ip1 ≠ ip := by simp [ip1, ip, Fin.ext_iff]; omega
    simp only [mul_zero, ite_self, zero_add, add_zero, mul_ite, hbeta]
    by_cases ha0 : a = ip
    · by_cases hb1 : b = ip1 <;> simp [ha0, hb1, h10, h10.symm]
    · by_cases ha1 : a = ip1 <;> by_cases hb0 : b = ip <;>
        simp [ha0, ha1, hb0, h10, h10.symm]; ring
  ext i j
  rw [Matrix.add_apply, Matrix.zero_apply,
    ← Matrix.transpose_mul (eesfrMatrix p q₀ q₁) (legendreDiffMatrix p),
    Matrix.transpose_apply, hQD i j, hQD j i]
  simp only [and_comm (a := j = ip1), and_comm (a := j = ip)]
  split_ifs <;> ring

private lemma quadForm_eesfr_add_mass {p : ℕ} (hp : 2 ≤ p) (q₀ q₁ : ℝ) (v : Fin (p + 1) → ℝ) :
    star v ⬝ᵥ (legendreMassMatrix p + eesfrMatrix p q₀ q₁).mulVec v =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) => i.1 < p - 2),
        (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2) +
      (2 / (2 * (p : ℝ) - 1) + q₁) * v ⟨p - 1, by omega⟩ ^ 2 +
      (2 / (2 * (p : ℝ) - 3)) *
        (v ⟨p - 2, by omega⟩ - ((2 * (p : ℝ) - 1) / 2) * q₁ * v ⟨p, Nat.lt_succ_self p⟩) ^ 2 +
      (2 / (2 * (p : ℝ) + 1) + q₀ -
        (2 * (p : ℝ) - 1) ^ 2 / (2 * (2 * (p : ℝ) - 3)) * q₁ ^ 2) *
        v ⟨p, Nat.lt_succ_self p⟩ ^ 2 := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let ip1 : Fin (p + 1) := ⟨p - 1, by omega⟩
  let ip2 : Fin (p + 1) := ⟨p - 2, by omega⟩
  have hcast1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hcast2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub hp]; norm_num
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hne3 : 2 * (p : ℝ) - 3 ≠ 0 := by linarith
  have hdiag :
      star v ⬝ᵥ (legendreMassMatrix p).mulVec v =
        ∑ i : Fin (p + 1), (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, legendreMassMatrix_apply, star_trivial, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hQ :
      star v ⬝ᵥ (eesfrMatrix p q₀ q₁).mulVec v =
        -2 * eesfrBeta p * q₁ * v ip2 * v ip + q₁ * v ip1 ^ 2 + q₀ * v ip ^ 2 := by
    rw [eesfrMatrix_eq_elemMat hp]
    simp only [Matrix.add_mulVec, dotProduct_add, dotProduct_elemMat_mulVec]
    ring
  have hsplit :
      (∑ i : Fin (p + 1), (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) => i.1 < p - 2),
          (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2) +
        (2 / (2 * (p : ℝ) - 3)) * v ip2 ^ 2 +
        (2 / (2 * (p : ℝ) - 1)) * v ip1 ^ 2 +
        (2 / (2 * (p : ℝ) + 1)) * v ip ^ 2 := by
    have hpart := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin (p + 1))))
      (p := fun i : Fin (p + 1) => i.1 < p - 2)
      (f := fun i : Fin (p + 1) => (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2)
    have hrem :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) => ¬ i.1 < p - 2),
          (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2) =
          ∑ i : Fin (p + 1),
            ((if i = ip2 then (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2 else 0) +
              (if i = ip1 then (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2 else 0) +
              (if i = ip then (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2 else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi2 : i = ip2
      · subst hi2
        have h12 : ip2 ≠ ip1 := fun h => by
          have := congr_arg Fin.val h; dsimp [ip2, ip1] at this; omega
        have h02 : ip2 ≠ ip := fun h => by
          have := congr_arg Fin.val h; dsimp [ip2, ip] at this; omega
        have hlt2 : ¬ ip2.1 < p - 2 := by dsimp [ip2]; omega
        simp [hlt2, h12, h02]
      · by_cases hi1 : i = ip1
        · subst hi1
          have h01 : ip1 ≠ ip := fun h => by
            have := congr_arg Fin.val h; dsimp [ip1, ip] at this; omega
          have hlt1 : ¬ ip1.1 < p - 2 := by dsimp [ip1]; omega
          simp [hlt1, hi2, h01]
        · by_cases hi0 : i = ip
          · subst hi0
            have hlt0 : ¬ ip.1 < p - 2 := by dsimp [ip]; omega
            simp [hlt0, hi2, hi1]
          · simp only [not_lt, hi2, hi1, hi0, ite_false, add_zero]
            refine ite_eq_right fun hge => False.elim ?_
            have hne2 : i.1 ≠ p - 2 := fun h => hi2 (Fin.ext h)
            have hne1 : i.1 ≠ p - 1 := fun h => hi1 (Fin.ext h)
            have hne0 : i.1 ≠ p := fun h => hi0 (Fin.ext h)
            have hle : i.1 ≤ p := Nat.lt_succ_iff.mp i.2
            omega
    rw [← hpart, hrem, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, ip2, ip1, ip, hcast2, hcast1]
    ring
  rw [Matrix.add_mulVec, dotProduct_add, hdiag, hQ, hsplit]
  dsimp only [ip2, ip1, ip]
  rw [eesfrBeta_def]
  field_simp [hne3]
  ring

/-- Sharp positive-definiteness characterization for two-parameter EESFR schemes:
$\mathbf{M} + \mathbf{Q}_{EESFR}(q_0, q_1) \succ 0$ if and only if
$q_1 > -\frac{2}{2p-1}$ and $q_1^2 < \frac{2(2p-3)}{(2p-1)^2}\left(\frac{2}{2p+1} + q_0\right)$. -/
theorem eesfr_posDef_iff {p : ℕ} (hp : 2 ≤ p) (q₀ q₁ : ℝ) :
    (legendreMassMatrix p + eesfrMatrix p q₀ q₁).PosDef ↔
      (-2 / (2 * (p : ℝ) - 1) < q₁) ∧
        (q₁ ^ 2 < (2 * (2 * (p : ℝ) - 3) / (2 * (p : ℝ) - 1) ^ 2) *
          (2 / (2 * (p : ℝ) + 1) + q₀)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos1 : 0 < 2 * (p : ℝ) - 1 := by linarith
  have hpos3 : 0 < 2 * (p : ℝ) - 3 := by linarith
  have hsymm : (legendreMassMatrix p + eesfrMatrix p q₀ q₁).IsSymm :=
    (legendrePolyBasis p).massMatrix_isSymm.add (eesfrMatrix_isSymm p q₀ q₁)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpd⟩
    let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
    let ip1 : Fin (p + 1) := ⟨p - 1, by omega⟩
    let ip2 : Fin (p + 1) := ⟨p - 2, by omega⟩
    have h1 : -2 / (2 * (p : ℝ) - 1) < q₁ := by
      let v : Fin (p + 1) → ℝ := fun i => if i = ip1 then 1 else 0
      have hv : v ≠ 0 := fun h0 => by have := congr_fun h0 ip1; simp [v] at this
      have hpos := hpd hv
      rw [quadForm_eesfr_add_mass hp] at hpos
      have hsum0 :
          (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) => i.1 < p - 2),
            (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hlt : i.1 < p - 2 := (Finset.mem_filter.mp hi).2
        have hne : i ≠ ip1 := fun h => by
          have := congr_arg Fin.val h; dsimp [ip1] at this; omega
        simp [v, hne]
      have hne21 : ip2 ≠ ip1 := fun h => by
        have := congr_arg Fin.val h; dsimp [ip2, ip1] at this; omega
      have hne01 : ip ≠ ip1 := fun h => by
        have := congr_arg Fin.val h; dsimp [ip, ip1] at this; omega
      have hv1 : v ip1 = 1 := by simp [v]
      have hv2 : v ip2 = 0 := by simp [v, hne21]
      have hv0 : v ip = 0 := by simp [v, hne01]
      dsimp only [ip2, ip1, ip] at hv1 hv2 hv0
      rw [hsum0, hv1, hv2, hv0] at hpos
      simp only [one_pow, mul_one, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, add_zero] at hpos
      linarith [show -2 / (2 * (p : ℝ) - 1) = -(2 / (2 * (p : ℝ) - 1)) by ring]
    have h2 :
        q₁ ^ 2 < (2 * (2 * (p : ℝ) - 3) / (2 * (p : ℝ) - 1) ^ 2) *
          (2 / (2 * (p : ℝ) + 1) + q₀) := by
      let v : Fin (p + 1) → ℝ := fun i =>
        if i = ip2 then ((2 * (p : ℝ) - 1) / 2) * q₁
        else if i = ip then 1
        else 0
      have hne02 : ip ≠ ip2 := fun h => by
        have := congr_arg Fin.val h; dsimp [ip, ip2] at this; omega
      have hne12 : ip1 ≠ ip2 := fun h => by
        have := congr_arg Fin.val h; dsimp [ip1, ip2] at this; omega
      have hne10 : ip1 ≠ ip := fun h => by
        have := congr_arg Fin.val h; dsimp [ip1, ip] at this; omega
      have hv : v ≠ 0 := fun h0 => by
        have := congr_fun h0 ip; simp [v, hne02] at this
      have hpos := hpd hv
      rw [quadForm_eesfr_add_mass hp] at hpos
      have hsum0 :
          (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) => i.1 < p - 2),
            (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hlt : i.1 < p - 2 := (Finset.mem_filter.mp hi).2
        have hne2 : i ≠ ip2 := fun h => by
          have := congr_arg Fin.val h; dsimp [ip2] at this; omega
        have hne0 : i ≠ ip := fun h => by
          have := congr_arg Fin.val h; dsimp [ip] at this; omega
        simp [v, hne2, hne0]
      have hv2 : v ip2 = ((2 * (p : ℝ) - 1) / 2) * q₁ := by simp [v]
      have hv1 : v ip1 = 0 := by simp [v, hne12, hne10]
      have hv0 : v ip = 1 := by simp [v, hne02]
      dsimp only [ip2, ip1, ip] at hv2 hv1 hv0
      rw [hsum0, hv2, hv1, hv0] at hpos
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
        mul_one, sub_self, add_zero, one_pow] at hpos
      have hscale : 0 < 2 * (2 * (p : ℝ) - 3) / (2 * (p : ℝ) - 1) ^ 2 := by positivity
      have hmul := mul_lt_mul_of_pos_left hpos hscale
      have hne1 : 2 * (p : ℝ) - 1 ≠ 0 := hpos1.ne'
      have hne3 : 2 * (p : ℝ) - 3 ≠ 0 := hpos3.ne'
      have hlhs :
          (2 * (2 * (p : ℝ) - 3) / (2 * (p : ℝ) - 1) ^ 2) *
            (2 / (2 * (p : ℝ) + 1) + q₀ -
              (2 * (p : ℝ) - 1) ^ 2 / (2 * (2 * (p : ℝ) - 3)) * q₁ ^ 2) =
            (2 * (2 * (p : ℝ) - 3) / (2 * (p : ℝ) - 1) ^ 2) *
              (2 / (2 * (p : ℝ) + 1) + q₀) - q₁ ^ 2 := by
        field_simp [hne1, hne3]
      linarith
    exact ⟨h1, h2⟩
  · rintro ⟨hq1, hq0⟩
    refine ⟨hsymm, fun v hv => ?_⟩
    have hc1 : 0 < 2 / (2 * (p : ℝ) - 1) + q₁ := by
      have hneg : -2 / (2 * (p : ℝ) - 1) = -(2 / (2 * (p : ℝ) - 1)) := by ring
      linarith
    have hc0 : 0 < 2 / (2 * (p : ℝ) + 1) + q₀ -
        (2 * (p : ℝ) - 1) ^ 2 / (2 * (2 * (p : ℝ) - 3)) * q₁ ^ 2 := by
      have hscale : 0 < (2 * (p : ℝ) - 1) ^ 2 / (2 * (2 * (p : ℝ) - 3)) := by positivity
      have hmul := mul_lt_mul_of_pos_left hq0 hscale
      have hne1 : 2 * (p : ℝ) - 1 ≠ 0 := hpos1.ne'
      have hne3 : 2 * (p : ℝ) - 3 ≠ 0 := hpos3.ne'
      have hrhs :
          ((2 * (p : ℝ) - 1) ^ 2 / (2 * (2 * (p : ℝ) - 3))) *
            ((2 * (2 * (p : ℝ) - 3) / (2 * (p : ℝ) - 1) ^ 2) *
              (2 / (2 * (p : ℝ) + 1) + q₀)) =
            2 / (2 * (p : ℝ) + 1) + q₀ := by
        field_simp [hne1, hne3]
      linarith
    have ht0 :
        0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) => i.1 < p - 2),
          (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2 :=
      Finset.sum_nonneg fun i _ => by positivity
    have ht1 : 0 ≤ (2 / (2 * (p : ℝ) - 1) + q₁) * v ⟨p - 1, by omega⟩ ^ 2 := by positivity
    have ht2 :
        0 ≤ (2 / (2 * (p : ℝ) - 3)) *
          (v ⟨p - 2, by omega⟩ - ((2 * (p : ℝ) - 1) / 2) * q₁ * v ⟨p, Nat.lt_succ_self p⟩) ^ 2 := by
      positivity
    have ht3 :
        0 ≤ (2 / (2 * (p : ℝ) + 1) + q₀ -
          (2 * (p : ℝ) - 1) ^ 2 / (2 * (2 * (p : ℝ) - 3)) * q₁ ^ 2) *
          v ⟨p, Nat.lt_succ_self p⟩ ^ 2 := by positivity
    rw [quadForm_eesfr_add_mass hp]
    by_contra! hle
    have hz0 :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) => i.1 < p - 2),
          (2 / (2 * (i.1 : ℝ) + 1)) * v i ^ 2) = 0 := by linarith
    have hz1 : (2 / (2 * (p : ℝ) - 1) + q₁) * v ⟨p - 1, by omega⟩ ^ 2 = 0 := by linarith
    have hz2 :
        (2 / (2 * (p : ℝ) - 3)) *
          (v ⟨p - 2, by omega⟩ -
            ((2 * (p : ℝ) - 1) / 2) * q₁ * v ⟨p, Nat.lt_succ_self p⟩) ^ 2 = 0 := by
      linarith
    have hz3 :
        (2 / (2 * (p : ℝ) + 1) + q₀ -
          (2 * (p : ℝ) - 1) ^ 2 / (2 * (2 * (p : ℝ) - 3)) * q₁ ^ 2) *
          v ⟨p, Nat.lt_succ_self p⟩ ^ 2 = 0 := by linarith
    have hvp : v ⟨p, Nat.lt_succ_self p⟩ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left hc0.ne')
    have hvp1 : v ⟨p - 1, by omega⟩ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left hc1.ne')
    have hvp2 : v ⟨p - 2, by omega⟩ = 0 := by
      have hc2 : (2 / (2 * (p : ℝ) - 3)) ≠ 0 := by positivity
      have hlin := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left hc2)
      rw [hvp] at hlin; linarith
    have hvlt : ∀ i : Fin (p + 1), i.1 < p - 2 → v i = 0 := by
      intro i hi
      have hmem : i ∈ Finset.univ.filter (fun j : Fin (p + 1) => j.1 < p - 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hz0 i hmem
      have hc : (2 / (2 * (i.1 : ℝ) + 1)) ≠ 0 := by positivity
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hc)
    apply hv
    ext i
    by_cases hlt : i.1 < p - 2
    · exact hvlt i hlt
    · by_cases hi2 : i.1 = p - 2
      · rw [show i = ⟨p - 2, by omega⟩ from Fin.ext hi2]; exact hvp2
      · by_cases hi1 : i.1 = p - 1
        · rw [show i = ⟨p - 1, by omega⟩ from Fin.ext hi1]; exact hvp1
        · have hle_p : i.1 ≤ p := Nat.lt_succ_iff.mp i.2
          have hi0 : i.1 = p := by omega
          rw [show i = ⟨p, Nat.lt_succ_self p⟩ from Fin.ext hi0]; exact hvp

/-- Every positive-definite two-parameter EESFR matrix with $p \ge 3$ satisfies all structural
conditions of `IsGeneralEESFR` (`paper.tex` Eqs. (33)–(37)). -/
theorem eesfrMatrix_isGeneralEESFR {p : ℕ} (hp : 3 ≤ p) {q₀ q₁ : ℝ}
    (hq₁ : -2 / (2 * (p : ℝ) - 1) < q₁)
    (hq₀ : q₁ ^ 2 < (2 * (2 * (p : ℝ) - 3) / (2 * (p : ℝ) - 1) ^ 2) *
      (2 / (2 * (p : ℝ) + 1) + q₀)) :
    IsGeneralEESFR p (eesfrMatrix p q₀ q₁) :=
  ⟨(eesfrMatrix_conservative hp q₀ q₁).1,
    (eesfrMatrix_conservative hp q₀ q₁).2,
    eesfrMatrix_isSymm p q₀ q₁,
    eesfrMatrix_mul_diffMatrix_skew (by omega) q₀ q₁,
    (eesfr_posDef_iff (by omega) q₀ q₁).mpr ⟨hq₁, hq₀⟩,
    eesfrMatrix_comm_parity (by omega) q₀ q₁⟩

/-- Equivalence between `IsGeneralEESFR p (eesfrMatrix p q₀ q₁)` and the positivity inequalities
for $p \ge 3$. -/
theorem eesfrMatrix_isGeneralEESFR_iff {p : ℕ} (hp : 3 ≤ p) (q₀ q₁ : ℝ) :
    IsGeneralEESFR p (eesfrMatrix p q₀ q₁) ↔
      (-2 / (2 * (p : ℝ) - 1) < q₁) ∧
        (q₁ ^ 2 < (2 * (2 * (p : ℝ) - 3) / (2 * (p : ℝ) - 1) ^ 2) *
          (2 / (2 * (p : ℝ) + 1) + q₀)) :=
  ⟨fun h => (eesfr_posDef_iff (by omega) q₀ q₁).mp h.2.2.2.2.1,
    fun h => eesfrMatrix_isGeneralEESFR hp h.1 h.2⟩

/-- Recovery of the one-parameter ESFR matrix when $q_1 = 0$ and $q_0 = k_p^2 c_p$. -/
theorem eesfrMatrix_q1_zero {p : ℕ} (hp : 2 ≤ p) (c_p : ℝ) :
    eesfrMatrix p ((legendreLeadDerivConst p) ^ 2 * c_p) 0 =
      (c_p / 2) •
        ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) := by
  rw [transpose_diffPow_p_mul_mass_mul_diffPow_p]
  ext i j
  simp only [eesfrMatrix_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, mul_zero]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    split_ifs <;> first | omega | ring
  · simp only [hij, ite_false]
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    split_ifs <;> first | omega | ring

private def eesfrBlockDet (p : ℕ) (q₀ q₁ : ℝ) : ℝ :=
  (2 / (2 * (p : ℝ) - 3)) * (2 / (2 * (p : ℝ) + 1) + q₀) - (eesfrBeta p * q₁) ^ 2

private def eesfrInvMatrix {p : ℕ} (hp : 2 ≤ p) (q₀ q₁ : ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  let Δ := eesfrBlockDet p q₀ q₁
  let a := 2 / (2 * (p : ℝ) - 3)
  let b := eesfrBeta p * q₁
  let c := 2 / (2 * (p : ℝ) + 1) + q₀
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let ip1 : Fin (p + 1) := ⟨p - 1, by omega⟩
  let ip2 : Fin (p + 1) := ⟨p - 2, by omega⟩
  Matrix.diagonal (fun i : Fin (p + 1) =>
    if i.1 = p - 2 ∨ i.1 = p - 1 ∨ i.1 = p then 0 else (2 * (i.1 : ℝ) + 1) / 2) +
  elemMat ip2 ip2 (c / Δ) +
  elemMat ip2 ip (b / Δ) +
  elemMat ip ip2 (b / Δ) +
  elemMat ip ip (a / Δ) +
  elemMat ip1 ip1 ((2 / (2 * (p : ℝ) - 1) + q₁)⁻¹)

private lemma eesfrInvMatrix_apply_ip_ip {p : ℕ} (hp : 2 ≤ p) (q₀ q₁ : ℝ) :
    eesfrInvMatrix hp q₀ q₁ ⟨p, Nat.lt_succ_self p⟩ ⟨p, Nat.lt_succ_self p⟩ =
      (2 / (2 * (p : ℝ) - 3)) / eesfrBlockDet p q₀ q₁ := by
  have hne01 : p ≠ p - 1 := by omega
  have hne02 : p ≠ p - 2 := by omega
  simp [eesfrInvMatrix, Matrix.add_apply, elemMat_apply, Fin.ext_iff, hne01, hne02]

private lemma eesfrInvMatrix_apply_ip2_ip {p : ℕ} (hp : 2 ≤ p) (q₀ q₁ : ℝ) :
    eesfrInvMatrix hp q₀ q₁ ⟨p - 2, by omega⟩ ⟨p, Nat.lt_succ_self p⟩ =
      (eesfrBeta p * q₁) / eesfrBlockDet p q₀ q₁ := by
  have hne20 : p - 2 ≠ p := by omega
  have hne21 : p - 2 ≠ p - 1 := by omega
  simp [eesfrInvMatrix, Matrix.add_apply, elemMat_apply, Fin.ext_iff, hne20, hne20.symm, hne21]

private lemma eesfrInvMatrix_apply_ip_ip2 {p : ℕ} (hp : 2 ≤ p) (q₀ q₁ : ℝ) :
    eesfrInvMatrix hp q₀ q₁ ⟨p, Nat.lt_succ_self p⟩ ⟨p - 2, by omega⟩ =
      (eesfrBeta p * q₁) / eesfrBlockDet p q₀ q₁ := by
  have hne02 : p ≠ p - 2 := by omega
  have hne01 : p ≠ p - 1 := by omega
  simp [eesfrInvMatrix, Matrix.add_apply, elemMat_apply, Fin.ext_iff, hne02, hne02.symm, hne01]

private lemma eesfrInvMatrix_apply_ip2_ip2 {p : ℕ} (hp : 2 ≤ p) (q₀ q₁ : ℝ) :
    eesfrInvMatrix hp q₀ q₁ ⟨p - 2, by omega⟩ ⟨p - 2, by omega⟩ =
      (2 / (2 * (p : ℝ) + 1) + q₀) / eesfrBlockDet p q₀ q₁ := by
  have hne20 : p - 2 ≠ p := by omega
  have hne21 : p - 2 ≠ p - 1 := by omega
  simp [eesfrInvMatrix, Matrix.add_apply, elemMat_apply, Fin.ext_iff, hne20, hne21]

private lemma eesfrInvMatrix_apply_ip1_ip1 {p : ℕ} (hp : 2 ≤ p) (q₀ q₁ : ℝ) :
    eesfrInvMatrix hp q₀ q₁ ⟨p - 1, by omega⟩ ⟨p - 1, by omega⟩ =
      (2 / (2 * (p : ℝ) - 1) + q₁)⁻¹ := by
  have hne10 : p - 1 ≠ p := by omega
  have hne12 : p - 1 ≠ p - 2 := by omega
  simp [eesfrInvMatrix, Matrix.add_apply, elemMat_apply, Fin.ext_iff, hne10, hne12]

private lemma elemMat_add_rhs {n : ℕ} (a b : Fin n) (x y : ℝ) :
    elemMat a b x + elemMat a b y = elemMat a b (x + y) := by
  ext i j
  simp only [Matrix.add_apply, elemMat_apply]
  split_ifs <;> ring

private lemma eesfr_massAdd_inv_eq {p : ℕ} (hp : 2 ≤ p) {q₀ q₁ : ℝ}
    (hq₁ : 2 / (2 * (p : ℝ) - 1) + q₁ ≠ 0)
    (hΔ : eesfrBlockDet p q₀ q₁ ≠ 0) :
    (legendreMassMatrix p + eesfrMatrix p q₀ q₁)⁻¹ = eesfrInvMatrix hp q₀ q₁ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hcast1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hcast2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub hp]; norm_num
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let ip1 : Fin (p + 1) := ⟨p - 1, by omega⟩
  let ip2 : Fin (p + 1) := ⟨p - 2, by omega⟩
  have h01 : ip ≠ ip1 := fun h => by have := congr_arg Fin.val h; dsimp [ip, ip1] at this; omega
  have h10 : ip1 ≠ ip := h01.symm
  have h02 : ip ≠ ip2 := fun h => by have := congr_arg Fin.val h; dsimp [ip, ip2] at this; omega
  have h20 : ip2 ≠ ip := h02.symm
  have h12 : ip1 ≠ ip2 := fun h => by
    have := congr_arg Fin.val h; dsimp [ip1, ip2] at this; omega
  have h21 : ip2 ≠ ip1 := h12.symm
  let d : Fin (p + 1) → ℝ := fun i => 2 / (2 * (i.1 : ℝ) + 1)
  let dinv : Fin (p + 1) → ℝ := fun i =>
    if i.1 = p - 2 ∨ i.1 = p - 1 ∨ i.1 = p then 0 else (2 * (i.1 : ℝ) + 1) / 2
  have hd_ip2 : d ip2 = 2 / (2 * (p : ℝ) - 3) := by
    dsimp [d, ip2]; rw [hcast2]; ring
  have hd_ip1 : d ip1 = 2 / (2 * (p : ℝ) - 1) := by
    dsimp [d, ip1]; rw [hcast1]; ring
  have hd_ip : d ip = 2 / (2 * (p : ℝ) + 1) := rfl
  have hdinv_ip2 : dinv ip2 = 0 := by dsimp [dinv, ip2]; simp
  have hdinv_ip1 : dinv ip1 = 0 := by dsimp [dinv, ip1]; simp
  have hdinv_ip : dinv ip = 0 := by dsimp [dinv, ip]; simp
  have hM : legendreMassMatrix p = Matrix.diagonal d := by
    ext i j; simp only [legendreMassMatrix_apply, Matrix.diagonal_apply, d]
  have helem0 : ∀ u v : Fin (p + 1), elemMat u v 0 = 0 := fun u v => by
    ext i j; simp [elemMat_apply]
  set Δ := eesfrBlockDet p q₀ q₁
  set a := 2 / (2 * (p : ℝ) - 3)
  set b := eesfrBeta p * q₁
  set c := 2 / (2 * (p : ℝ) + 1) + q₀
  have hΔ' : Δ = a * c - b ^ 2 := rfl
  have hmul : (legendreMassMatrix p + eesfrMatrix p q₀ q₁) * eesfrInvMatrix hp q₀ q₁ = 1 := by
    rw [hM, eesfrMatrix_eq_elemMat hp]
    dsimp only [eesfrInvMatrix]
    rw [show -eesfrBeta p * q₁ = -b by dsimp [b]; ring]
    change (Matrix.diagonal d +
        (elemMat ip2 ip (-b) + elemMat ip ip2 (-b) +
          elemMat ip1 ip1 q₁ + elemMat ip ip q₀)) *
      (Matrix.diagonal dinv + elemMat ip2 ip2 (c / Δ) + elemMat ip2 ip (b / Δ) +
        elemMat ip ip2 (b / Δ) + elemMat ip ip (a / Δ) +
        elemMat ip1 ip1 ((2 / (2 * (p : ℝ) - 1) + q₁)⁻¹)) = 1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.diagonal_mul_diagonal,
      diagonal_mul_elemMat, elemMat_mul_diagonal, elemMat_mul_elemMat,
      hd_ip2, hd_ip1, hd_ip, hdinv_ip2, hdinv_ip1, hdinv_ip,
      h01, h10, h02, h20, h12, h21, ite_true, ite_false, mul_zero, helem0, add_zero, zero_add]
    have hc_sub : 2 / (2 * (p : ℝ) + 1) = c - q₀ := by dsimp [c]; ring
    rw [hc_sub]
    have hdiag_part :
        Matrix.diagonal (fun i => d i * dinv i) +
          elemMat ip2 ip2 (a * (c / Δ) + -b * (b / Δ)) +
          elemMat ip1 ip1 (2 / (2 * (p : ℝ) - 1) * (2 / (2 * (p : ℝ) - 1) + q₁)⁻¹ +
            q₁ * (2 / (2 * (p : ℝ) - 1) + q₁)⁻¹) +
          elemMat ip ip ((c - q₀) * (a / Δ) + (-b * (b / Δ) + q₀ * (a / Δ))) = 1 := by
      have hc1 : a * (c / Δ) + -b * (b / Δ) = 1 := by
        rw [hΔ'] at hΔ ⊢; field_simp [hΔ]; ring
      have hc2 :
          2 / (2 * (p : ℝ) - 1) * (2 / (2 * (p : ℝ) - 1) + q₁)⁻¹ +
            q₁ * (2 / (2 * (p : ℝ) - 1) + q₁)⁻¹ = 1 := by
        rw [← add_mul, mul_inv_cancel₀ hq₁]
      have hc3 : (c - q₀) * (a / Δ) + (-b * (b / Δ) + q₀ * (a / Δ)) = 1 := by
        have hsimpl : (c - q₀) * (a / Δ) + (-b * (b / Δ) + q₀ * (a / Δ)) =
            (a * c - b ^ 2) / Δ := by ring
        rw [hsimpl, ← hΔ', div_self hΔ]
      rw [hc1, hc2, hc3]
      have hne_21 : p - 2 ≠ p - 1 := by omega
      have hne_20 : p - 2 ≠ p := by omega
      have hne_10 : p - 1 ≠ p := by omega
      ext i j
      simp only [Matrix.add_apply, Matrix.diagonal_apply, elemMat_apply, Matrix.one_apply, d, dinv,
        ip2, ip1, ip]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        by_cases hi2 : i.1 = p - 2
        · have heq : i = ⟨p - 2, by omega⟩ := Fin.ext hi2
          simp [heq, hne_21, hne_20]
        · by_cases hi1 : i.1 = p - 1
          · have heq : i = ⟨p - 1, by omega⟩ := Fin.ext hi1
            simp [heq, hne_21.symm, hne_10]
          · by_cases hip : i.1 = p
            · have heq : i = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext hip
              simp [heq, hne_20.symm, hne_10.symm]
            · simp only [hi2, hi1, hip, or_self, ite_false]
              have hpos : (2 * (i.1 : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hpos]
              have h1 : i ≠ ⟨p - 2, by omega⟩ := fun h => hi2 (congrArg Fin.val h)
              have h2 : i ≠ ⟨p - 1, by omega⟩ := fun h => hi1 (congrArg Fin.val h)
              have h3 : i ≠ ⟨p, Nat.lt_succ_self p⟩ := fun h => hip (congrArg Fin.val h)
              simp only [h1, h2, h3, false_and, ite_false, add_zero]
      · simp only [hij, ite_false]
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        have h1 : ¬(i = ⟨p - 2, by omega⟩ ∧ j = ⟨p - 2, by omega⟩) :=
          fun h => hne (congrArg Fin.val (h.1.trans h.2.symm))
        have h2 : ¬(i = ⟨p - 1, by omega⟩ ∧ j = ⟨p - 1, by omega⟩) :=
          fun h => hne (congrArg Fin.val (h.1.trans h.2.symm))
        have h3 : ¬(i = ⟨p, Nat.lt_succ_self p⟩ ∧ j = ⟨p, Nat.lt_succ_self p⟩) :=
          fun h => hne (congrArg Fin.val (h.1.trans h.2.symm))
        simp only [h1, h2, h3, ite_false, add_zero]
    have hoff1 : a * (b / Δ) + -b * (a / Δ) = 0 := by ring
    have hoff2 : (c - q₀) * (b / Δ) + (-b * (c / Δ) + q₀ * (b / Δ)) = 0 := by ring
    rw [← hdiag_part]
    ext i j
    simp only [Matrix.add_apply, elemMat_apply]
    split_ifs <;> ring
  exact Matrix.inv_eq_right_inv hmul

/-- Asymptotic limit $q_0 \to \infty$ of $(\mathbf{M} + \mathbf{Q}_{EESFR}(q_0, q_1))^{-1}$ for
$p \ge 2$ and $q_1 > -\frac{2}{2p-1}$: the $(p, p)$, $(p-2, p)$, and $(p, p-2)$ entries vanish,
the $(p-2, p-2)$ entry converges to $\frac{2p-3}{2}$ (matching degree-$(p-1)$ ESFR), and the
$(p-1, p-1)$ entry equals $\left(\frac{2}{2p-1} + q_1\right)^{-1}$. -/
theorem tendsto_eesfr_inv_atTop {p : ℕ} (hp : 2 ≤ p) {q₁ : ℝ}
    (hq₁ : -2 / (2 * (p : ℝ) - 1) < q₁) :
    Tendsto
        (fun q₀ =>
          (legendreMassMatrix p + eesfrMatrix p q₀ q₁)⁻¹
            ⟨p, Nat.lt_succ_self p⟩ ⟨p, Nat.lt_succ_self p⟩)
        atTop (nhds 0) ∧
      Tendsto
        (fun q₀ =>
          (legendreMassMatrix p + eesfrMatrix p q₀ q₁)⁻¹
            ⟨p - 2, by omega⟩ ⟨p, Nat.lt_succ_self p⟩)
        atTop (nhds 0) ∧
      Tendsto
        (fun q₀ =>
          (legendreMassMatrix p + eesfrMatrix p q₀ q₁)⁻¹
            ⟨p, Nat.lt_succ_self p⟩ ⟨p - 2, by omega⟩)
        atTop (nhds 0) ∧
      Tendsto
        (fun q₀ =>
          (legendreMassMatrix p + eesfrMatrix p q₀ q₁)⁻¹
            ⟨p - 2, by omega⟩ ⟨p - 2, by omega⟩)
        atTop (nhds ((2 * (p : ℝ) - 3) / 2)) ∧
      (∀ᶠ q₀ in atTop,
        (legendreMassMatrix p + eesfrMatrix p q₀ q₁)⁻¹
          ⟨p - 1, by omega⟩ ⟨p - 1, by omega⟩ =
          (2 / (2 * (p : ℝ) - 1) + q₁)⁻¹) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos3 : 0 < 2 * (p : ℝ) - 3 := by linarith
  have ha_pos : 0 < 2 / (2 * (p : ℝ) - 3) := by positivity
  have hq₁_ne : 2 / (2 * (p : ℝ) - 1) + q₁ ≠ 0 := by
    have hneg : -2 / (2 * (p : ℝ) - 1) = -(2 / (2 * (p : ℝ) - 1)) := by ring
    linarith
  have hc_tendsto : Tendsto (fun q₀ : ℝ => 2 / (2 * (p : ℝ) + 1) + q₀) atTop atTop :=
    tendsto_atTop_add_const_left atTop (2 / (2 * (p : ℝ) + 1)) tendsto_id
  have hΔ_tendsto : Tendsto (fun q₀ : ℝ => eesfrBlockDet p q₀ q₁) atTop atTop := by
    unfold eesfrBlockDet
    exact tendsto_atTop_add_const_right atTop (-(eesfrBeta p * q₁) ^ 2)
      (hc_tendsto.const_mul_atTop ha_pos)
  have hev_Δ : ∀ᶠ q₀ in atTop, eesfrBlockDet p q₀ q₁ ≠ 0 :=
    (hΔ_tendsto.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne'
  have hev_c : ∀ᶠ q₀ in atTop, 2 / (2 * (p : ℝ) + 1) + q₀ ≠ 0 :=
    (hc_tendsto.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne'
  have hinv_pp :
      Tendsto (fun q₀ => (2 / (2 * (p : ℝ) - 3)) / eesfrBlockDet p q₀ q₁) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hΔ_tendsto.inv_tendsto_atTop
  have hinv_p2p :
      Tendsto (fun q₀ => (eesfrBeta p * q₁) / eesfrBlockDet p q₀ q₁) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hΔ_tendsto.inv_tendsto_atTop
  have hquot :
      Tendsto
        (fun q₀ =>
          (2 / (2 * (p : ℝ) + 1) + q₀) /
            ((2 / (2 * (p : ℝ) - 3)) * (2 / (2 * (p : ℝ) + 1) + q₀) -
              (eesfrBeta p * q₁) ^ 2))
        atTop (nhds ((2 * (p : ℝ) - 3) / 2)) := by
    have hdenom :
        Tendsto
          (fun q₀ =>
            2 / (2 * (p : ℝ) - 3) -
              (eesfrBeta p * q₁) ^ 2 * (2 / (2 * (p : ℝ) + 1) + q₀)⁻¹)
          atTop (nhds (2 / (2 * (p : ℝ) - 3))) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.mul hc_tendsto.inv_tendsto_atTop)
    have hne : (2 / (2 * (p : ℝ) - 3)) ≠ 0 := ha_pos.ne'
    have hlim : (2 / (2 * (p : ℝ) - 3))⁻¹ = (2 * (p : ℝ) - 3) / 2 := by field_simp [hne]
    have hinv := hdenom.inv₀ hne
    rw [hlim] at hinv
    have hdiv_alg : ∀ x y z : ℝ, y ≠ 0 → x * y - z ≠ 0 → (x - z * y⁻¹)⁻¹ = y / (x * y - z) :=
      fun x y z hy hxyz => by field_simp [hy, hxyz]
    refine hinv.congr' ?_
    filter_upwards [hev_c, hev_Δ] with q₀ hcq hΔ
    unfold eesfrBlockDet at hΔ
    exact hdiv_alg _ _ _ hcq hΔ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine hinv_pp.congr' ?_
    filter_upwards [hev_Δ] with q₀ hΔ
    rw [eesfr_massAdd_inv_eq hp hq₁_ne hΔ, eesfrInvMatrix_apply_ip_ip]
  · refine hinv_p2p.congr' ?_
    filter_upwards [hev_Δ] with q₀ hΔ
    rw [eesfr_massAdd_inv_eq hp hq₁_ne hΔ, eesfrInvMatrix_apply_ip2_ip]
  · refine hinv_p2p.congr' ?_
    filter_upwards [hev_Δ] with q₀ hΔ
    rw [eesfr_massAdd_inv_eq hp hq₁_ne hΔ, eesfrInvMatrix_apply_ip_ip2]
  · refine hquot.congr' ?_
    filter_upwards [hev_Δ] with q₀ hΔ
    rw [eesfr_massAdd_inv_eq hp hq₁_ne hΔ, eesfrInvMatrix_apply_ip2_ip2]
    rfl
  · filter_upwards [hev_Δ] with q₀ hΔ
    rw [eesfr_massAdd_inv_eq hp hq₁_ne hΔ, eesfrInvMatrix_apply_ip1_ip1]

/-! ## Sobolev Stable Discontinuous Galerkin (SSDG) Schemes -/

/-- General Sobolev Stable Discontinuous Galerkin (SSDG) filter matrix
$\mathbf{K}_{SSDG} := \frac{1}{2} \sum_{k=1}^p c_k (\mathbf{D}^k)^T \mathbf{M} \mathbf{D}^k$
(0-indexed over $k \in \{0, \dots, p - 1\}$). -/
@[nolint defsWithUnderscore]
def ssdgFilterMatrix (p : ℕ) (c : Fin p → ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (1 / 2 : ℝ) •
    ∑ k : Fin p,
      c k • ((legendreDiffMatrix p ^ (k.1 + 1))ᵀ * legendreMassMatrix p *
        legendreDiffMatrix p ^ (k.1 + 1))

lemma ssdgFilterMatrix_def (p : ℕ) (c : Fin p → ℝ) :
    ssdgFilterMatrix p c =
      (1 / 2 : ℝ) •
        ∑ k : Fin p,
          c k • ((legendreDiffMatrix p ^ (k.1 + 1))ᵀ * legendreMassMatrix p *
            legendreDiffMatrix p ^ (k.1 + 1)) := by
  unfold ssdgFilterMatrix; rfl

@[simp]
theorem ssdgFilterMatrix_apply (p : ℕ) (c : Fin p → ℝ) (i j : Fin (p + 1)) :
    ssdgFilterMatrix p c i j =
      (1 / 2 : ℝ) *
        ∑ k : Fin p,
          c k * ((legendreDiffMatrix p ^ (k.1 + 1))ᵀ * legendreMassMatrix p *
            legendreDiffMatrix p ^ (k.1 + 1)) i j := by
  simp [ssdgFilterMatrix_def, Matrix.sum_apply]

/-- Symmetry $\mathbf{K}_{SSDG}^T = \mathbf{K}_{SSDG}$ of the general SSDG filter matrix. -/
theorem ssdgFilterMatrix_isSymm (p : ℕ) (c : Fin p → ℝ) : (ssdgFilterMatrix p c).IsSymm := by
  ext i j
  have hterm : ∀ k : Fin p,
      ((legendreDiffMatrix p ^ (k.1 + 1))ᵀ * legendreMassMatrix p *
        legendreDiffMatrix p ^ (k.1 + 1)) j i =
      ((legendreDiffMatrix p ^ (k.1 + 1))ᵀ * legendreMassMatrix p *
        legendreDiffMatrix p ^ (k.1 + 1)) i j := by
    intro k
    have hsymm :
        ((legendreDiffMatrix p ^ (k.1 + 1))ᵀ * legendreMassMatrix p *
          legendreDiffMatrix p ^ (k.1 + 1)).IsSymm := by
      have hM : (legendreMassMatrix p).IsSymm := (legendrePolyBasis p).massMatrix_isSymm
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hM.eq, Matrix.mul_assoc]
    exact congr_fun (congr_fun hsymm i) j
  simp only [Matrix.transpose_apply, ssdgFilterMatrix_apply, hterm]

private lemma legendreDiffMatrix_pow_succ_col_zero (p m : ℕ) (r : Fin (p + 1)) :
    (legendreDiffMatrix p ^ (m + 1)) r ⟨0, Nat.succ_pos p⟩ = 0 := by
  rw [pow_succ, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp [legendreDiffMatrix_apply]

/-- Conservativeness (vanishing row $0$ and column $0$) of $\mathbf{K}_{SSDG}$. -/
theorem ssdgFilterMatrix_conservative (p : ℕ) (c : Fin p → ℝ) :
    (∀ j, ssdgFilterMatrix p c ⟨0, Nat.succ_pos p⟩ j = 0) ∧
      (∀ i, ssdgFilterMatrix p c i ⟨0, Nat.succ_pos p⟩ = 0) := by
  refine ⟨fun j => ?_, fun i => ?_⟩
  · simp only [ssdgFilterMatrix_apply]
    have h0 : ∀ k ∈ (Finset.univ : Finset (Fin p)),
        c k * ((legendreDiffMatrix p ^ (k.1 + 1))ᵀ * legendreMassMatrix p *
          legendreDiffMatrix p ^ (k.1 + 1)) ⟨0, Nat.succ_pos p⟩ j = 0 := by
      intro k _
      simp only [Matrix.mul_apply, Matrix.transpose_apply,
        legendreDiffMatrix_pow_succ_col_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    rw [Finset.sum_eq_zero h0, mul_zero]
  · simp only [ssdgFilterMatrix_apply]
    have h0 : ∀ k ∈ (Finset.univ : Finset (Fin p)),
        c k * ((legendreDiffMatrix p ^ (k.1 + 1))ᵀ * legendreMassMatrix p *
          legendreDiffMatrix p ^ (k.1 + 1)) i ⟨0, Nat.succ_pos p⟩ = 0 := by
      intro k _
      simp only [Matrix.mul_apply, legendreDiffMatrix_pow_succ_col_zero, mul_zero,
        Finset.sum_const_zero]
    rw [Finset.sum_eq_zero h0, mul_zero]

/-- Positive definiteness $\mathbf{M} + \mathbf{K}_{SSDG} \succ 0$ whenever $c_k \ge 0$ for all
$k$. -/
theorem ssdgFilterMatrix_posDef_of_nonneg {p : ℕ} {c : Fin p → ℝ} (hc : ∀ k, 0 ≤ c k) :
    (legendreMassMatrix p + ssdgFilterMatrix p c).PosDef := by
  have hsymm : (legendreMassMatrix p + ssdgFilterMatrix p c).IsSymm :=
    (legendrePolyBasis p).massMatrix_isSymm.add (ssdgFilterMatrix_isSymm p c)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun {v} hv => ?_⟩
  have hm : 0 < star v ⬝ᵥ (legendreMassMatrix p).mulVec v :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp (legendreMassMatrix_posDef p)).2 hv
  have hk : 0 ≤ star v ⬝ᵥ (ssdgFilterMatrix p c).mulVec v := by
    simp only [ssdgFilterMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.sum_mulVec, dotProduct_sum]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => ?_)
    refine mul_nonneg (hc k) ?_
    set Dk := legendreDiffMatrix p ^ (k.1 + 1)
    have hquad :
        star v ⬝ᵥ (Dkᵀ * legendreMassMatrix p * Dk).mulVec v =
          star (Dk.mulVec v) ⬝ᵥ (legendreMassMatrix p).mulVec (Dk.mulVec v) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, star_trivial, star_trivial]
    rw [hquad]
    exact (legendreMassMatrix_posDef p).posSemidef.dotProduct_mulVec_nonneg (Dk.mulVec v)
  rw [Matrix.add_mulVec, dotProduct_add]
  linarith

/-- Two-parameter SSDG filter matrix retaining only the $(p-1)$-st and $p$-th derivative
penalties:
$\mathbf{K}_{SSDG}(c_{p-1}, c_p) = \frac{c_{p-1}}{2} (\mathbf{D}^{p-1})^T \mathbf{M}
\mathbf{D}^{p-1} + \frac{c_p}{2} (\mathbf{D}^p)^T \mathbf{M} \mathbf{D}^p$. -/
@[nolint defsWithUnderscore]
def ssdgTwoParamMatrix (p : ℕ) (c_pred c_p : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (c_pred / 2) •
      ((legendreDiffMatrix p ^ (p - 1))ᵀ * legendreMassMatrix p *
        legendreDiffMatrix p ^ (p - 1)) +
    (c_p / 2) •
      ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p)

lemma ssdgTwoParamMatrix_def (p : ℕ) (c_pred c_p : ℝ) :
    ssdgTwoParamMatrix p c_pred c_p =
      (c_pred / 2) •
          ((legendreDiffMatrix p ^ (p - 1))ᵀ * legendreMassMatrix p *
            legendreDiffMatrix p ^ (p - 1)) +
        (c_p / 2) •
          ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) := by
  unfold ssdgTwoParamMatrix; rfl

/-- For $p \ge 2$, the two-parameter SSDG matrix equals `ssdgFilterMatrix` with $c_k = 0$ for
$k < p - 2$. -/
theorem ssdgTwoParamMatrix_eq_ssdgFilterMatrix {p : ℕ} (hp : 2 ≤ p) (c_pred c_p : ℝ) :
    ssdgTwoParamMatrix p c_pred c_p =
      ssdgFilterMatrix p fun k : Fin p =>
        if k.1 = p - 2 then c_pred else if k.1 = p - 1 then c_p else 0 := by
  let kp2 : Fin p := ⟨p - 2, by omega⟩
  let kp1 : Fin p := ⟨p - 1, by omega⟩
  have hne : kp2 ≠ kp1 := fun h => by
    have := congr_arg Fin.val h; dsimp [kp2, kp1] at this; omega
  have hne_p : p - 1 ≠ p - 2 := by omega
  ext i j
  simp only [ssdgTwoParamMatrix_def, ssdgFilterMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hsum :
      (∑ k : Fin p,
        (if k.1 = p - 2 then c_pred else if k.1 = p - 1 then c_p else 0) *
          ((legendreDiffMatrix p ^ (k.1 + 1))ᵀ * legendreMassMatrix p *
            legendreDiffMatrix p ^ (k.1 + 1)) i j) =
        ∑ k : Fin p,
          ((if k = kp2 then
              c_pred * ((legendreDiffMatrix p ^ (p - 1))ᵀ * legendreMassMatrix p *
                legendreDiffMatrix p ^ (p - 1)) i j
            else 0) +
            (if k = kp1 then
              c_p * ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p *
                legendreDiffMatrix p ^ p) i j
            else 0)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk2 : k = kp2
    · subst hk2
      have hidx : kp2.1 + 1 = p - 1 := by dsimp [kp2]; omega
      simp [kp2, hne, hidx]
    · by_cases hk1 : k = kp1
      · subst hk1
        have hidx : kp1.1 + 1 = p := by dsimp [kp1]; omega
        simp only [kp1, hk2, hne_p, ite_true, ite_false, hidx]
        ring
      · have hne2 : k.1 ≠ p - 2 := fun h => hk2 (Fin.ext h)
        have hne1 : k.1 ≠ p - 1 := fun h => hk1 (Fin.ext h)
        simp [hk2, hk1, hne2, hne1]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- Recovery of the ESFR filter matrix when $c_{p-1} = 0$. -/
theorem ssdgTwoParamMatrix_c_pred_zero (p : ℕ) (c_p : ℝ) :
    ssdgTwoParamMatrix p 0 c_p =
      (c_p / 2) •
        ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) := by
  simp [ssdgTwoParamMatrix_def]

/-- Exact diagonal form of the two-parameter SSDG matrix in the Legendre basis for $p \ge 1$:
$\mathbf{K}_{SSDG} = \mathrm{diag}(0, \dots, 0, k_{p-1}^2 c_{p-1},
\frac{1}{3} k_p^2 c_{p-1} + k_p^2 c_p)$. -/
theorem ssdgTwoParamMatrix_eq_diagonal {p : ℕ} (hp : 1 ≤ p) (c_pred c_p : ℝ) :
    ssdgTwoParamMatrix p c_pred c_p =
      Matrix.diagonal fun i : Fin (p + 1) =>
        if i.1 = p - 1 then (legendreLeadDerivConst (p - 1)) ^ 2 * c_pred
        else if i.1 = p then
          (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
            (legendreLeadDerivConst p) ^ 2 * c_p
        else 0 := by
  have hne10 : p - 1 ≠ p := by omega
  have hne01 : p ≠ p - 1 := by omega
  rw [ssdgTwoParamMatrix_def, transpose_diffPow_pred_mul_mass_mul_diffPow_pred hp,
    transpose_diffPow_p_mul_mass_mul_diffPow_p p]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    by_cases hi1 : i.1 = p - 1
    · simp only [hi1, hne10, ite_true, ite_false]
      ring
    · by_cases hi0 : i.1 = p
      · simp only [hi0, hne01, ite_true, ite_false]
        ring
      · simp only [hi1, hi0, ite_false]
        ring
  · simp [hij]

@[simp]
theorem ssdgTwoParamMatrix_apply {p : ℕ} (hp : 1 ≤ p) (c_pred c_p : ℝ) (i j : Fin (p + 1)) :
    ssdgTwoParamMatrix p c_pred c_p i j =
      if i = j then
        if i.1 = p - 1 then (legendreLeadDerivConst (p - 1)) ^ 2 * c_pred
        else if i.1 = p then
          (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
            (legendreLeadDerivConst p) ^ 2 * c_p
        else 0
      else 0 := by
  rw [ssdgTwoParamMatrix_eq_diagonal hp, Matrix.diagonal_apply]

/-- Sharp positive-definiteness characterization for two-parameter SSDG schemes ($p \ge 1$):
$\mathbf{M} + \mathbf{K}_{SSDG}(c_{p-1}, c_p) \succ 0$ if and only if
$c_{p-1} > -\frac{2}{k_{p-1}^2 (2p - 1)}$ and
$c_p > -\frac{1}{3} c_{p-1} - \frac{2}{k_p^2 (2p + 1)}$. -/
theorem ssdgTwoParam_posDef_iff {p : ℕ} (hp : 1 ≤ p) (c_pred c_p : ℝ) :
    (legendreMassMatrix p + ssdgTwoParamMatrix p c_pred c_p).PosDef ↔
      (-2 / ((legendreLeadDerivConst (p - 1)) ^ 2 * (2 * (p : ℝ) - 1)) < c_pred) ∧
        (-(1 / 3 : ℝ) * c_pred -
          2 / ((legendreLeadDerivConst p) ^ 2 * (2 * (p : ℝ) + 1)) < c_p) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos1 : 0 < 2 * (p : ℝ) - 1 := by linarith
  have hposp : 0 < 2 * (p : ℝ) + 1 := by linarith
  set k1 := (legendreLeadDerivConst (p - 1)) ^ 2
  set k0 := (legendreLeadDerivConst p) ^ 2
  have hk1_pos : 0 < k1 := sq_pos_of_pos (legendreLeadDerivConst_pos (p - 1))
  have hk0_pos : 0 < k0 := sq_pos_of_pos (legendreLeadDerivConst_pos p)
  let d : Fin (p + 1) → ℝ := fun i =>
    2 / (2 * (i.1 : ℝ) + 1) +
      if i.1 = p - 1 then k1 * c_pred
      else if i.1 = p then (1 / 3 : ℝ) * k0 * c_pred + k0 * c_p
      else 0
  have hdiag_eq : legendreMassMatrix p + ssdgTwoParamMatrix p c_pred c_p = Matrix.diagonal d := by
    rw [legendreMassMatrix_eq_diagonal, ssdgTwoParamMatrix_eq_diagonal hp]
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, d, k1, k0]
    split_ifs <;> ring
  have hdiag_iff : (Matrix.diagonal d).PosDef ↔ ∀ i, 0 < d i := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨_, hpd⟩ i
      let v : Fin (p + 1) → ℝ := fun j => if j = i then 1 else 0
      have hv : v ≠ 0 := fun h0 => by have := congr_fun h0 i; simp [v] at this
      have hpos := hpd hv
      have hquad : star v ⬝ᵥ (Matrix.diagonal d).mulVec v = d i := by
        simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial, v]
        have hsum :
            (∑ x : Fin (p + 1), (if x = i then (1 : ℝ) else 0) * (d x * if x = i then 1 else 0)) =
              ∑ x : Fin (p + 1), if x = i then d i else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hxi : x = i
          · subst hxi; simp
          · simp [hxi]
        rw [hsum, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ i) h)]
      linarith
    · intro hall
      refine ⟨Matrix.diagonal_transpose d, fun {v} hv => ?_⟩
      have hquad : star v ⬝ᵥ (Matrix.diagonal d).mulVec v = ∑ i : Fin (p + 1), d i * v i ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hquad]
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (p + 1))), 0 ≤ d i * v i ^ 2 := fun i _ =>
        mul_nonneg (hall i).le (sq_nonneg _)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' hnonneg ⟨i₀, Finset.mem_univ i₀,
        mul_pos (hall i₀) (sq_pos_of_ne_zero hi₀)⟩
  rw [hdiag_eq, hdiag_iff]
  have hcast1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp]; norm_num
  have h2p1 : 2 * ((p : ℝ) - 1) + 1 = 2 * (p : ℝ) - 1 := by ring
  constructor
  · intro hall
    have h1 := hall ⟨p - 1, by omega⟩
    have h0 := hall ⟨p, Nat.lt_succ_self p⟩
    have hne : p ≠ p - 1 := by omega
    dsimp only [d] at h1 h0
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hcast1, h2p1] at h1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
      ite_eq_left_iff.mpr (fun h => absurd rfl h)] at h0
    have h1' : 0 < 2 / (2 * (p : ℝ) - 1) + k1 * c_pred := by linarith
    have hc_pred : -2 / (k1 * (2 * (p : ℝ) - 1)) < c_pred := by
      have hmul := mul_lt_mul_of_pos_left h1' (inv_pos.mpr hk1_pos)
      have hne_k : k1 ≠ 0 := hk1_pos.ne'
      have hne_p : 2 * (p : ℝ) - 1 ≠ 0 := hpos1.ne'
      have hrhs :
          k1⁻¹ * (2 / (2 * (p : ℝ) - 1) + k1 * c_pred) =
            c_pred - (-2 / (k1 * (2 * (p : ℝ) - 1))) := by
        field_simp [hne_k, hne_p]; ring
      linarith
    have hc_p : -(1 / 3 : ℝ) * c_pred - 2 / (k0 * (2 * (p : ℝ) + 1)) < c_p := by
      have hmul := mul_lt_mul_of_pos_left h0 (inv_pos.mpr hk0_pos)
      have hne_k : k0 ≠ 0 := hk0_pos.ne'
      have hne_p : 2 * (p : ℝ) + 1 ≠ 0 := hposp.ne'
      have hrhs :
          k0⁻¹ * (2 / (2 * (p : ℝ) + 1) + ((1 / 3 : ℝ) * k0 * c_pred + k0 * c_p)) =
            c_p - (-(1 / 3 : ℝ) * c_pred - 2 / (k0 * (2 * (p : ℝ) + 1))) := by
        field_simp [hne_k, hne_p]; ring
      linarith
    exact ⟨hc_pred, hc_p⟩
  · rintro ⟨hc_pred, hc_p⟩ i
    dsimp only [d]
    by_cases hi1 : i.1 = p - 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hi1 h), hi1, hcast1, h2p1]
      have hmul := mul_lt_mul_of_pos_left hc_pred hk1_pos
      have hne_k : k1 ≠ 0 := hk1_pos.ne'
      have hne_p : 2 * (p : ℝ) - 1 ≠ 0 := hpos1.ne'
      have hlhs : k1 * (-2 / (k1 * (2 * (p : ℝ) - 1))) = -(2 / (2 * (p : ℝ) - 1)) := by
        field_simp [hne_k, hne_p]
      linarith
    · by_cases hi0 : i.1 = p
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hi1),
          ite_eq_left_iff.mpr (fun h => absurd hi0 h), hi0]
        have hmul := mul_lt_mul_of_pos_left hc_p hk0_pos
        have hne_k : k0 ≠ 0 := hk0_pos.ne'
        have hne_p : 2 * (p : ℝ) + 1 ≠ 0 := hposp.ne'
        have hlhs :
            k0 * (-(1 / 3 : ℝ) * c_pred - 2 / (k0 * (2 * (p : ℝ) + 1))) =
              -(2 / (2 * (p : ℝ) + 1) + (1 / 3 : ℝ) * k0 * c_pred) := by
          field_simp [hne_k, hne_p]; ring
        linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hi1),
          ite_eq_right_iff.mpr (fun h => absurd h hi0), add_zero]
        positivity

private lemma ssdgTwoParam_massAdd_inv_diagonal {p : ℕ} (hp : 1 ≤ p) (c_pred c_p : ℝ)
    (h1 : 2 / (2 * (p : ℝ) - 1) + (legendreLeadDerivConst (p - 1)) ^ 2 * c_pred ≠ 0)
    (h0 : 2 / (2 * (p : ℝ) + 1) +
      (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
      (legendreLeadDerivConst p) ^ 2 * c_p ≠ 0) :
    (legendreMassMatrix p + ssdgTwoParamMatrix p c_pred c_p)⁻¹ =
      Matrix.diagonal fun i : Fin (p + 1) =>
        if i.1 = p - 1 then
          (2 / (2 * (p : ℝ) - 1) + (legendreLeadDerivConst (p - 1)) ^ 2 * c_pred)⁻¹
        else if i.1 = p then
          (2 / (2 * (p : ℝ) + 1) +
            (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
            (legendreLeadDerivConst p) ^ 2 * c_p)⁻¹
        else (2 * (i.1 : ℝ) + 1) / 2 := by
  have hcast1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp]; norm_num
  have hdiag_lhs :
      legendreMassMatrix p + ssdgTwoParamMatrix p c_pred c_p =
        Matrix.diagonal fun i : Fin (p + 1) =>
          2 / (2 * (i.1 : ℝ) + 1) +
            if i.1 = p - 1 then (legendreLeadDerivConst (p - 1)) ^ 2 * c_pred
            else if i.1 = p then
              (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
                (legendreLeadDerivConst p) ^ 2 * c_p
            else 0 := by
    rw [legendreMassMatrix_eq_diagonal, ssdgTwoParamMatrix_eq_diagonal hp]
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  have hmul :
      (legendreMassMatrix p + ssdgTwoParamMatrix p c_pred c_p) *
        (Matrix.diagonal fun i : Fin (p + 1) =>
          if i.1 = p - 1 then
            (2 / (2 * (p : ℝ) - 1) + (legendreLeadDerivConst (p - 1)) ^ 2 * c_pred)⁻¹
          else if i.1 = p then
            (2 / (2 * (p : ℝ) + 1) +
              (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
              (legendreLeadDerivConst p) ^ 2 * c_p)⁻¹
          else (2 * (i.1 : ℝ) + 1) / 2) = 1 := by
    rw [hdiag_lhs, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij hi1 hi0
    · rw [hi1, hcast1]
      have heq : 2 / (2 * ((p : ℝ) - 1) + 1) = 2 / (2 * (p : ℝ) - 1) := by ring
      rw [heq]
      exact mul_inv_cancel₀ h1
    · rw [hi0]
      have hassoc :
          2 / (2 * (p : ℝ) + 1) +
            ((1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
              (legendreLeadDerivConst p) ^ 2 * c_p) =
            2 / (2 * (p : ℝ) + 1) +
              (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
              (legendreLeadDerivConst p) ^ 2 * c_p := by ring
      rw [hassoc]
      exact mul_inv_cancel₀ h0
    · rw [add_zero]
      have hpos : (2 * (i.1 : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]
    · rfl
  exact Matrix.inv_eq_right_inv hmul

/-- Asymptotic limit $c_{p-1} \to \infty$ (with fixed $c_p$) of
$(\mathbf{M} + \mathbf{K}_{SSDG}(c_{p-1}, c_p))^{-1}$ for $p \ge 1$: both the $(p-1, p-1)$ and
$(p, p)$ inverse diagonal entries vanish, collapsing degree-$p$ SSDG to degree-$(p-2)$ DG. -/
theorem tendsto_ssdgTwoParam_inv_c_pred_atTop {p : ℕ} (hp : 1 ≤ p) (c_p : ℝ) :
    Tendsto
        (fun c_pred =>
          (legendreMassMatrix p + ssdgTwoParamMatrix p c_pred c_p)⁻¹
            ⟨p - 1, by omega⟩ ⟨p - 1, by omega⟩)
        atTop (nhds 0) ∧
      Tendsto
        (fun c_pred =>
          (legendreMassMatrix p + ssdgTwoParamMatrix p c_pred c_p)⁻¹
            ⟨p, Nat.lt_succ_self p⟩ ⟨p, Nat.lt_succ_self p⟩)
        atTop (nhds 0) ∧
      (∀ i : Fin (p + 1), i.1 < p - 1 →
        ∀ᶠ c_pred in atTop,
          (legendreMassMatrix p + ssdgTwoParamMatrix p c_pred c_p)⁻¹ i i =
            (2 * (i.1 : ℝ) + 1) / 2) := by
  have hk1_pos : 0 < (legendreLeadDerivConst (p - 1)) ^ 2 :=
    sq_pos_of_pos (legendreLeadDerivConst_pos (p - 1))
  have hk0_pos : 0 < (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 := by
    have := sq_pos_of_pos (legendreLeadDerivConst_pos p)
    positivity
  have hd1_tendsto :
      Tendsto
        (fun c_pred : ℝ => 2 / (2 * (p : ℝ) - 1) + (legendreLeadDerivConst (p - 1)) ^ 2 * c_pred)
        atTop atTop :=
    tendsto_atTop_add_const_left atTop (2 / (2 * (p : ℝ) - 1))
      (tendsto_id.const_mul_atTop hk1_pos)
  have hd0_tendsto :
      Tendsto
        (fun c_pred : ℝ =>
          2 / (2 * (p : ℝ) + 1) +
            (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
            (legendreLeadDerivConst p) ^ 2 * c_p)
        atTop atTop := by
    have h1 := tendsto_atTop_add_const_left atTop (2 / (2 * (p : ℝ) + 1))
      (tendsto_id.const_mul_atTop hk0_pos)
    simpa [add_assoc] using tendsto_atTop_add_const_right atTop
      ((legendreLeadDerivConst p) ^ 2 * c_p) h1
  have hev1 :
      ∀ᶠ c_pred in atTop,
        2 / (2 * (p : ℝ) - 1) + (legendreLeadDerivConst (p - 1)) ^ 2 * c_pred ≠ 0 :=
    (hd1_tendsto.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne'
  have hev0 :
      ∀ᶠ c_pred in atTop,
        2 / (2 * (p : ℝ) + 1) +
          (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
          (legendreLeadDerivConst p) ^ 2 * c_p ≠ 0 :=
    (hd0_tendsto.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne'
  have hne : p ≠ p - 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine hd1_tendsto.inv_tendsto_atTop.congr' ?_
    filter_upwards [hev1, hev0] with c_pred h1 h0
    rw [ssdgTwoParam_massAdd_inv_diagonal hp c_pred c_p h1 h0]
    simp
  · refine hd0_tendsto.inv_tendsto_atTop.congr' ?_
    filter_upwards [hev1, hev0] with c_pred h1 h0
    rw [ssdgTwoParam_massAdd_inv_diagonal hp c_pred c_p h1 h0]
    simp [hne]
  · intro i hi
    have hne1 : i.1 ≠ p - 1 := by omega
    have hne0 : i.1 ≠ p := by omega
    filter_upwards [hev1, hev0] with c_pred h1 h0
    rw [ssdgTwoParam_massAdd_inv_diagonal hp c_pred c_p h1 h0]
    simp [hne1, hne0]

/-- Asymptotic limit $c_p \to \infty$ (with fixed $c_{p-1} > -\frac{2}{k_{p-1}^2(2p-1)}$) of
$(\mathbf{M} + \mathbf{K}_{SSDG}(c_{p-1}, c_p))^{-1}$ for $p \ge 1$: the $(p, p)$ entry
vanishes while the $(p-1, p-1)$ entry equals
$\left(\frac{2}{2p-1} + k_{p-1}^2 c_{p-1}\right)^{-1}$, collapsing degree-$p$ SSDG to
degree-$(p-1)$ ESFR. -/
theorem tendsto_ssdgTwoParam_inv_c_p_atTop {p : ℕ} (hp : 1 ≤ p) {c_pred : ℝ}
    (hc : -2 / ((legendreLeadDerivConst (p - 1)) ^ 2 * (2 * (p : ℝ) - 1)) < c_pred) :
    Tendsto
        (fun c_p =>
          (legendreMassMatrix p + ssdgTwoParamMatrix p c_pred c_p)⁻¹
            ⟨p, Nat.lt_succ_self p⟩ ⟨p, Nat.lt_succ_self p⟩)
        atTop (nhds 0) ∧
      (∀ᶠ c_p in atTop,
        (legendreMassMatrix p + ssdgTwoParamMatrix p c_pred c_p)⁻¹
          ⟨p - 1, by omega⟩ ⟨p - 1, by omega⟩ =
          (2 / (2 * (p : ℝ) - 1) + (legendreLeadDerivConst (p - 1)) ^ 2 * c_pred)⁻¹) ∧
      (∀ i : Fin (p + 1), i.1 < p - 1 →
        ∀ᶠ c_p in atTop,
          (legendreMassMatrix p + ssdgTwoParamMatrix p c_pred c_p)⁻¹ i i =
            (2 * (i.1 : ℝ) + 1) / 2) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos1 : 0 < 2 * (p : ℝ) - 1 := by linarith
  have hk1_pos : 0 < (legendreLeadDerivConst (p - 1)) ^ 2 :=
    sq_pos_of_pos (legendreLeadDerivConst_pos (p - 1))
  have hk0_pos : 0 < (legendreLeadDerivConst p) ^ 2 :=
    sq_pos_of_pos (legendreLeadDerivConst_pos p)
  have h1 : 2 / (2 * (p : ℝ) - 1) + (legendreLeadDerivConst (p - 1)) ^ 2 * c_pred ≠ 0 := by
    have hmul := mul_lt_mul_of_pos_left hc hk1_pos
    have hne_k0 : legendreLeadDerivConst (p - 1) ≠ 0 := (legendreLeadDerivConst_pos (p - 1)).ne'
    have hne_p : 2 * (p : ℝ) - 1 ≠ 0 := hpos1.ne'
    have hlhs :
        (legendreLeadDerivConst (p - 1)) ^ 2 *
          (-2 / ((legendreLeadDerivConst (p - 1)) ^ 2 * (2 * (p : ℝ) - 1))) =
          -(2 / (2 * (p : ℝ) - 1)) := by
      field_simp [hne_k0, hne_p]
    linarith
  have hd0_tendsto :
      Tendsto
        (fun c_p : ℝ =>
          2 / (2 * (p : ℝ) + 1) +
            (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
            (legendreLeadDerivConst p) ^ 2 * c_p)
        atTop atTop :=
    tendsto_atTop_add_const_left atTop
      (2 / (2 * (p : ℝ) + 1) + (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred)
      (tendsto_id.const_mul_atTop hk0_pos)
  have hev0 :
      ∀ᶠ c_p in atTop,
        2 / (2 * (p : ℝ) + 1) +
          (1 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2 * c_pred +
          (legendreLeadDerivConst p) ^ 2 * c_p ≠ 0 :=
    (hd0_tendsto.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne'
  have hne : p ≠ p - 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine hd0_tendsto.inv_tendsto_atTop.congr' ?_
    filter_upwards [hev0] with c_p h0
    rw [ssdgTwoParam_massAdd_inv_diagonal hp c_pred c_p h1 h0]
    simp [hne]
  · filter_upwards [hev0] with c_p h0
    rw [ssdgTwoParam_massAdd_inv_diagonal hp c_pred c_p h1 h0]
    simp
  · intro i hi
    have hne1 : i.1 ≠ p - 1 := by omega
    have hne0 : i.1 ≠ p := by omega
    filter_upwards [hev0] with c_p h0
    rw [ssdgTwoParam_massAdd_inv_diagonal hp c_pred c_p h1 h0]
    simp [hne1, hne0]

end Papers.arxiv_2510_15043
