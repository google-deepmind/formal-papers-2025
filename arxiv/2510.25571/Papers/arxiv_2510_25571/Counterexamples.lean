module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi,
   "Perturbation Bounds for Low-Rank Inverse Approximations under Noise", arXiv:2510.25571 (v1),
   https://arxiv.org/abs/2510.25571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25571.Witnesses

/-!
# Counterexample Toolkit and Lemma 5.4 Discrepancy (`arXiv:2510.25571v1`)

This module provides shared diagonal/orthogonal/PCG counterexample infrastructure and the
compiling counterexample for the missing logarithmic factor in Lemma 5.4 (see
`README.md`, `## Formalization Notes`):
- `erratum_lemma_M3_counterexample` (Lemma 5.4, `inverse-arxiv.tex`, lines
  1011–1013 and 1154–1160): exhibits an `8 × 8` invertible real symmetric family with `x = 0`
  where `vertFirstOrderM A E a₁ T ≥ (δ / 300) * Real.log (1 / δ)` exceeds any constant multiple
  of `‖E‖ / (λ_{k-k₁} * σ_{n-r}) + r^2 * x / (λ_{k-k₁} * δ_{k-k₁})` for both `r = min r₁ r₂`
  and `r = I_r.card`.

The statement-discrepancy counterexamples for Theorem 5.1 and Corollary
B.1 (Eq. (15)) are formalized in
`Papers.arxiv_2510_25571.CounterexampleMain0` and
`Papers.arxiv_2510_25571.CounterexamplePCG`.

## Source correspondence

- `inverse-arxiv.tex`, Lemma 5.4, lines
  1011–1013 and 1154–1160 (`erratum_lemma_M3_counterexample`).
-/

public section

open Complex MeasureTheory Set intervalIntegral
open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

/-! ### 1. Shared Diagonal, Orthogonal, Resolvent, and PCG Counterexample Toolkit -/

section CounterexampleToolkit

/-- A function `f : Fin n → ℝ` is strictly antitone if each consecutive step strictly decreases. -/
lemma strictAnti_fin_of_succ {n : ℕ} {f : Fin n → ℝ}
    (h : ∀ i : ℕ, (hi : i + 1 < n) → f ⟨i + 1, hi⟩ < f ⟨i, Nat.lt_of_succ_lt hi⟩) :
    StrictAnti f := by
  intro a b hab
  have hstep : ∀ k : ℕ, (a : ℕ) < k → (hk : k < n) → f ⟨k, hk⟩ < f a := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ m ih =>
        intro hlt hm
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hltm
        · simpa using h (a : ℕ) hm
        · exact (h m hm).trans (ih hltm (Nat.lt_of_succ_lt hm))
  exact hstep (b : ℕ) hab b.isLt

/-- Symmetric `n × n` matrix with value `c` at entries `(a, b)` and `(b, a)` and `0` elsewhere. -/
noncomputable def offDiagPair (n a b : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if ((i : ℕ) = a ∧ (j : ℕ) = b) ∨ ((i : ℕ) = b ∧ (j : ℕ) = a) then c else 0

theorem offDiagPair_apply (n a b : ℕ) (c : ℝ) (i j : Fin n) :
    offDiagPair n a b c i j =
      if ((i : ℕ) = a ∧ (j : ℕ) = b) ∨ ((i : ℕ) = b ∧ (j : ℕ) = a) then c else 0 := by rfl

lemma offDiagPair_isHermitian (n a b : ℕ) (c : ℝ) :
    (offDiagPair n a b c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, offDiagPair, Matrix.of_apply]
  by_cases h1 : ((i : ℕ) = a ∧ (j : ℕ) = b) ∨ ((i : ℕ) = b ∧ (j : ℕ) = a)
  · have h2 : ((j : ℕ) = a ∧ (i : ℕ) = b) ∨ ((j : ℕ) = b ∧ (i : ℕ) = a) := by tauto
    simp [h1, h2]
  · have h2 : ¬ (((j : ℕ) = a ∧ (i : ℕ) = b) ∨ ((j : ℕ) = b ∧ (i : ℕ) = a)) := by tauto
    simp [h1, h2]

lemma offDiagPair_l2_opNorm {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) (c : ℝ) :
    ‖offDiagPair n a b c‖ = |c| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, sq_abs]
    change ‖(offDiagPair n a b c).toEuclideanLin v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let ia : Fin n := ⟨a, ha⟩
    let ib : Fin n := ⟨b, hb⟩
    have hne : ia ≠ ib := Fin.ne_of_val_ne hab
    have hterm : ∀ i : Fin n,
        ‖((offDiagPair n a b c).toEuclideanLin v).ofLp i‖ ^ 2 ≤
          if i = ia then c ^ 2 * ‖v.ofLp ib‖ ^ 2
          else if i = ib then c ^ 2 * ‖v.ofLp ia‖ ^ 2 else 0 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
      change (∑ j : Fin n, offDiagPair n a b c i j * v.ofLp j) ^ 2 ≤ _
      by_cases hia : i = ia
      · subst hia
        have hsum : (∑ j : Fin n, offDiagPair n a b c ia j * v.ofLp j) = c * v.ofLp ib := by
          rw [Finset.sum_eq_single ib]
          · simp [offDiagPair, ia, ib]
          · intro j _ hj
            have hjb : (j : ℕ) ≠ b := fun h ↦ hj (Fin.ext h)
            simp [offDiagPair, ia, hjb, hab]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp [hsum, mul_pow]
      · by_cases hib : i = ib
        · subst hib
          have hsum : (∑ j : Fin n, offDiagPair n a b c ib j * v.ofLp j) = c * v.ofLp ia := by
            rw [Finset.sum_eq_single ia]
            · simp [offDiagPair, ia, ib]
            · intro j _ hj
              have hja : (j : ℕ) ≠ a := fun h ↦ hj (Fin.ext h)
              simp [offDiagPair, ib, hja, hab.symm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp [hia, hsum, mul_pow]
        · have hia' : (i : ℕ) ≠ a := fun h ↦ hia (Fin.ext h)
          have hib' : (i : ℕ) ≠ b := fun h ↦ hib (Fin.ext h)
          have h0 : (∑ j : Fin n, offDiagPair n a b c i j * v.ofLp j) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [offDiagPair, hia', hib']
          simp [hia, hib, h0]
    calc ∑ i : Fin n, ‖((offDiagPair n a b c).toEuclideanLin v).ofLp i‖ ^ 2
        ≤ ∑ i : Fin n, (if i = ia then c ^ 2 * ‖v.ofLp ib‖ ^ 2
            else if i = ib then c ^ 2 * ‖v.ofLp ia‖ ^ 2 else 0) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = c ^ 2 * ‖v.ofLp ib‖ ^ 2 + c ^ 2 * ‖v.ofLp ia‖ ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ia),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ib⟩)]
          have h0 : ∑ x ∈ (Finset.univ.erase ia).erase ib,
              (if x = ia then c ^ 2 * ‖v.ofLp ib‖ ^ 2
                else if x = ib then c ^ 2 * ‖v.ofLp ia‖ ^ 2 else 0) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hne1 := Finset.ne_of_mem_erase hj
              have hne0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
              simp [hne0, hne1]
          simp only [↓reduceIte, hne.symm, h0, add_zero]
      _ ≤ c ^ 2 * (‖v.ofLp ia‖ ^ 2 + ‖v.ofLp ib‖ ^ 2) := by nlinarith [sq_nonneg c]
      _ ≤ c ^ 2 * ∑ i : Fin n, ‖v.ofLp i‖ ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.add_le_sum (f := fun i : Fin n ↦ ‖v.ofLp i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ia) (Finset.mem_univ ib) hne) (sq_nonneg c)
  · rw [Matrix.l2_opNorm_toEuclideanCLM]
    simpa [offDiagPair, hab] using abs_entry_le_l2_opNorm (offDiagPair n a b c) ⟨a, ha⟩ ⟨b, hb⟩

lemma complex_norm_entry_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (i j : ι) : ‖M i j‖ ≤ ‖M‖ := by
  let e := EuclideanSpace.basisFun ι ℂ
  have h1 : ‖e i‖ = 1 := e.orthonormal.1 i
  have h2 : ‖e j‖ = 1 := e.orthonormal.1 j
  have hinner : ⟪e i, M.toEuclideanLin (e j)⟫_ℂ = M i j := by
    rw [PiLp.inner_apply]
    have hmul : ∀ k : ι, (M.toEuclideanLin (e j)).ofLp k = M k j := fun k ↦ by
      change (M *ᵥ (e j).ofLp) k = M k j
      simp [e, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
    rw [Finset.sum_eq_single i]
    · rw [RCLike.inner_apply, hmul i]
      simp [e, EuclideanSpace.basisFun_apply]
    · intro k _ hki
      rw [RCLike.inner_apply]
      simp [e, EuclideanSpace.basisFun_apply, hki.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  calc ‖M i j‖
      = ‖⟪e i, M.toEuclideanLin (e j)⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖e i‖ * ‖M.toEuclideanLin (e j)‖ := norm_inner_le_norm _ _
    _ = ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M) (e j)‖ := by rw [h1, one_mul]; rfl
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖e j‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm (e j)
    _ = ‖M‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, h2, mul_one]

lemma diagonal_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · simp [hij]

lemma diagonal_complexResolvent_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) {z : ℂ} (hz : ∀ i, z ≠ (d i : ℂ)) :
    complexResolvent (Matrix.diagonal d) z = Matrix.diagonal (fun i ↦ (z - (d i : ℂ))⁻¹) := by
  rw [complexResolvent_def]
  refine Matrix.inv_eq_left_inv ?_
  have hsub : z • (1 : Matrix ι ι ℂ) - (Matrix.diagonal d).toComplex =
      Matrix.diagonal (fun i ↦ z - (d i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (sub_ne_zero.mpr (hz i))]
  · simp [hij]

lemma diagonal_eigenbasis₀_eigenvector {n : ℕ} {d : Fin n → ℝ}
    (_hanti : Antitone d) (hd_inj : Function.Injective d)
    (heig : ∀ (i : Fin (Fintype.card (Fin n))) (j : Fin n), (i : ℕ) = (j : ℕ) →
      (isHermitian_diagonal d).eigenvalues₀ i = d j)
    {i : Fin (Fintype.card (Fin n))} {k : Fin n} (hik : (i : ℕ) = (k : ℕ)) :
    ∃ α : ℝ, eigenbasis₀ (isHermitian_diagonal d) i = α • EuclideanSpace.basisFun (Fin n) ℝ k := by
  let A := Matrix.diagonal d
  let hA := isHermitian_diagonal d
  let u := eigenbasis₀ hA i
  have hu_eig : A.toEuclideanLin u = d k • u := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    change A.toEuclideanLin (eigenbasis₀ hA i) = d k • eigenbasis₀ hA i
    rw [eigenbasis₀_apply, ← heig i k hik, ← hA.eigenvalues_apply_equivOfCardEq i]
    apply WithLp.ofLp_injective 2
    exact hA.mulVec_eigenvectorBasis (e i)
  have hcoord : ∀ j : Fin n, j ≠ k → u.ofLp j = 0 := by
    intro j hjk
    have hj := congr_fun (congrArg WithLp.ofLp hu_eig) j
    change (A *ᵥ u.ofLp) j = d k * u.ofLp j at hj
    rw [Matrix.mulVec_diagonal] at hj
    have hneq : d j - d k ≠ 0 := sub_ne_zero.mpr fun h ↦ hjk (hd_inj h)
    have hmul : (d j - d k) * u.ofLp j = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hneq
  refine ⟨u.ofLp k, ?_⟩
  apply WithLp.ofLp_injective 2
  ext j
  by_cases hjk : j = k
  · subst hjk; simp [u]
  · simpa [u, hjk] using hcoord j hjk

lemma diagonal_eigenvalues₀_apply_nat {n : ℕ} (d : Fin n → ℝ) (hanti : Antitone d)
    (i : Fin (Fintype.card (Fin n))) (j : Fin n) (hij : (i : ℕ) = (j : ℕ)) :
    (isHermitian_diagonal d).eigenvalues₀ i = d j := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have heq : (isHermitian_diagonal d).eigenvalues₀ = d ∘ e :=
    diagonal_eigenvalues₀_eq_of_perm d e fun a b hab ↦
      hanti (Fin.mk_le_mk.mpr (by simpa [e] using hab))
  have hi := congr_fun heq i
  rw [hi, Function.comp_apply]
  exact congr_arg d (Fin.ext (by simp [e, hij]))

/-- Orthonormal basis formed by the columns of an orthogonal `n × n` matrix `Q`. -/
noncomputable def colOrthoBasis {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  let cols : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ Q i j)
  have horth : Orthonormal ℝ cols := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hdot : ⟪cols j₁, cols j₂⟫_ℝ = (Qᵀ * Q) j₁ j₂ := by
      rw [PiLp.inner_apply]
      simp [cols, Matrix.mul_apply, mul_comm]
    rw [hdot, hQ, Matrix.one_apply, eq_comm]
  let b := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp)
  b.toOrthonormalBasis (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact horth)

private lemma colOrthoBasis_apply {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (j i : Fin n) : (colOrthoBasis hQ j).ofLp i = Q i j := by
  dsimp only [colOrthoBasis]
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

private lemma orthoConj_herm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) : (Q * Matrix.diagonal d * Qᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

private lemma orthoConj_mul_col {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (d : Fin n → ℝ) (j : Fin n) :
    (Q * Matrix.diagonal d * Qᵀ).toEuclideanLin (colOrthoBasis hQ j) =
      d j • colOrthoBasis hQ j := by
  apply WithLp.ofLp_injective 2
  ext i
  have hmul : (Q * Matrix.diagonal d * Qᵀ) *ᵥ (colOrthoBasis hQ j).ofLp =
      (Q * Matrix.diagonal d) *ᵥ (Qᵀ *ᵥ (colOrthoBasis hQ j).ofLp) := by
    rw [← Matrix.mulVec_mulVec]
  have hcol : Qᵀ *ᵥ (colOrthoBasis hQ j).ofLp = Pi.single j (1 : ℝ) := by
    ext k
    have hkj := (congr_fun (congr_fun hQ k) j).symm
    simp only [Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply] at hkj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, colOrthoBasis_apply,
      Pi.single_apply]
    rw [hkj]
  change ((Q * Matrix.diagonal d * Qᵀ) *ᵥ (colOrthoBasis hQ j).ofLp) i =
    d j * (colOrthoBasis hQ j).ofLp i
  rw [hmul, hcol, ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one,
    Matrix.mulVec_single, colOrthoBasis_apply, mul_comm]
  simp

lemma orthoConj_sv_eq_of_perm {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (d : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (hanti : Antitone (fun k : Fin n ↦ |d (σ k)|)) (k : Fin n) :
    (Q * Matrix.diagonal d * Qᵀ).singularValue (k : ℕ) = |d (σ k)| := by
  let A := Q * Matrix.diagonal d * Qᵀ
  have hA := orthoConj_herm Q d
  let w := (colOrthoBasis hQ).reindex σ.symm
  have hadj : LinearMap.adjoint A.toEuclideanLin = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  have heig : ∀ j : Fin n,
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (w j) =
        (|d (σ j)| ^ 2 : ℝ) • w j := fun j ↦ by
    have hAw : A.toEuclideanLin (w j) = d (σ j) • w j := by
      simpa [A, w] using orthoConj_mul_col hQ d (σ j)
    rw [LinearMap.comp_apply, hadj, hAw, map_smul, hAw, smul_smul, ← sq, sq_abs]
  have hanti2 : Antitone fun j : Fin n ↦ |d (σ j)| ^ 2 :=
    fun _ _ hij ↦ pow_le_pow_left₀ (abs_nonneg _) (hanti hij) 2
  have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w hanti2 heig k
  rw [Matrix.singularValue_def]
  exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg _) (abs_nonneg _)).mp hsq

lemma cfc_sqrt_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  have ha : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ Matrix.diagonal d :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal fun i ↦ hd i)
  have hb : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ Matrix.diagonal (fun i ↦ Real.sqrt (d i)) :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg _)
  rw [CFC.sqrt_eq_iff _ _ ha hb, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact Real.mul_self_sqrt (hd i)

lemma diagonal_proj_pinv {n : ℕ} (k : ℕ) :
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ if (i : ℕ) = k then 1 else 0)
    P.pinv = P := by
  intro P
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hP2 : P * P = P := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> simp
  have hPh : P.IsHermitian := isHermitian_diagonal _
  exact ⟨by rw [hP2, hP2], by rw [hP2, hP2], by rw [hP2]; exact hPh, by rw [hP2]; exact hPh⟩

lemma pcgIterate_smul_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} (hM : M.PosDef) (hA : A.PosDef)
    (b : EuclideanSpace ℝ ι) {c : ℝ} (_hc : c ≠ 0) (k : ℕ) :
    A.pcgIterate M (c • b) 0 k = c • A.pcgIterate M b 0 k := by
  let S := CFC.sqrt M
  let H := A.pcgPrecondMatrix M
  have hH : H.PosDef := by
    have hS_herm : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
    have hinj : Function.Injective S.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr (hM.isStrictlyPositive.isUnit_cfcSqrt M)
    have hpd := hA.conjTranspose_mul_mul_same hinj
    have hSt : Sᵀ = S := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm
    simpa [H, Matrix.pcgPrecondMatrix_def, S, hSt] using hpd
  let b' := S.toEuclideanLin b
  let y := H.cgIterate b' 0 k
  have hy_mem : y - 0 ∈ Module.End.krylovSubspace H.toEuclideanLin (b' - H.toEuclideanLin 0) k :=
    Matrix.cgIterate_sub_mem_krylovSubspace hH b' 0 k
  rw [sub_zero, map_zero, sub_zero] at hy_mem
  obtain ⟨q, hq_deg, hqy⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hy_mem
  have hcy_mem : c • y - 0 ∈
      Module.End.krylovSubspace H.toEuclideanLin ((c • b') - H.toEuclideanLin 0) k := by
    rw [sub_zero, map_zero, sub_zero]
    refine Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨q, hq_deg, ?_⟩
    rw [map_smul, hqy]
  have hcy_orth : ∀ w ∈ Module.End.krylovSubspace H.toEuclideanLin
      ((c • b') - H.toEuclideanLin 0) k,
      ⟪(c • b') - H.toEuclideanLin (c • y), w⟫_ℝ = 0 := by
    intro w hw
    rw [map_zero, sub_zero] at hw
    obtain ⟨p, hp_deg, hpw⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hw
    have hw0_mem : Polynomial.aeval H.toEuclideanLin p b' ∈
        Module.End.krylovSubspace H.toEuclideanLin (b' - H.toEuclideanLin 0) k := by
      rw [map_zero, sub_zero]
      exact Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨p, hp_deg, rfl⟩
    have horth0 := Matrix.cgIterate_orthog hH b' 0 k hw0_mem
    have hweq : w = c • Polynomial.aeval H.toEuclideanLin p b' := by rw [← hpw, map_smul]
    rw [hweq, map_smul, ← smul_sub, inner_smul_left, inner_smul_right, conj_trivial]
    change c * (c * ⟪b' - H.toEuclideanLin y, Polynomial.aeval H.toEuclideanLin p b'⟫_ℝ) = 0
    rw [horth0, mul_zero, mul_zero]
  have huniq := ((Matrix.existsUnique_cgIterate_orthog hH (c • b') 0 k).2 (c • y) hcy_mem).2.mp
    hcy_orth
  have hS0 : S⁻¹.toEuclideanLin (0 : EuclideanSpace ℝ ι) = 0 := map_zero _
  rw [Matrix.pcgIterate_def, Matrix.pcgIterate_def, hS0, map_smul]
  change S.toEuclideanLin (H.cgIterate (c • b') 0 k) = c • S.toEuclideanLin y
  rw [← huniq, map_smul]

end CounterexampleToolkit

/-! ### 2. Counterexample to Lemma 5.4 (`L1011–1013`, `L1154–1160`) -/

section CounterexampleM3

private noncomputable def dM3 (δ : ℝ) : Fin 8 → ℝ :=
  ![11, 2 + δ, 2, 3 / 2, -(8 / 5), -(5 / 2), -3, -10]

private def σpM3 : Equiv.Perm (Fin 8) where
  toFun := ![0, 7, 6, 5, 1, 2, 4, 3]
  invFun := ![0, 4, 5, 7, 6, 3, 2, 1]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma m3_vert_lower {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8)
    (hA : (Matrix.diagonal (dM3 δ)).IsHermitian)
    (heig : ∀ (i : Fin (Fintype.card (Fin 8))) (j : Fin 8), (i : ℕ) = (j : ℕ) →
      hA.eigenvalues₀ i = dM3 δ j) :
    (δ / 300) * Real.log (1 / δ) ≤
      vertFirstOrderM (Matrix.diagonal (dM3 δ)) (offDiagPair 8 0 1 (δ / 5)) (2 + δ / 2) 22 := by
  let d := dM3 δ
  let A := Matrix.diagonal d
  let E := offDiagPair 8 0 1 (δ / 5)
  rw [vertFirstOrderM_def, vertArcIntegral_def]
  let f : ℝ → ℝ := fun t ↦ ‖firstOrderIntegrand A E (((2 + δ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
  have havoid : ∀ t : ℝ, ∀ i : Fin 8,
      ((2 + δ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ (d i : ℂ) := by
    intro t i heq
    have hre := congrArg Complex.re heq
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at hre
    fin_cases i <;> dsimp [d, dM3] at hre <;> linarith
  have hcont : Continuous f := by
    let γ : ℝ → ℂ := fun t ↦ ((2 + δ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hγ_cont : Continuous γ := by fun_prop
    have hγ_ne0 : ∀ t : ℝ, γ t ≠ 0 := fun t heq ↦ by
      have hre := congrArg Complex.re heq
      simp [γ] at hre; linarith
    have hres_cont : Continuous fun t : ℝ ↦ complexResolvent A (γ t) := by
      have hmem : ∀ z ∈ Set.range γ, z ∉ spectrum ℂ A.toComplex := by
        rintro _ ⟨t, rfl⟩
        refine notMem_spectrum_toComplex_of_ne_eigenvalues hA fun i ↦ ?_
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 8)))
        obtain ⟨k, rfl⟩ := e.surjective i
        rw [hA.eigenvalues_apply_equivOfCardEq]
        obtain ⟨j, hj⟩ : ∃ j : Fin 8, (k : ℕ) = (j : ℕ) :=
          ⟨⟨k, k.isLt.trans_eq (Fintype.card_fin 8)⟩, rfl⟩
        rw [heig k j hj]
        exact havoid t j
      exact (continuousOn_complexResolvent hA hmem).comp_continuous hγ_cont fun t ↦ ⟨t, rfl⟩
    dsimp only [f]
    simp_rw [firstOrderIntegrand_def]
    exact Continuous.norm ((Continuous.inv₀ hγ_cont hγ_ne0).smul
      ((hres_cont.mul continuous_const).mul hres_cont))
  have hint_sub : IntervalIntegrable f volume δ 1 := hcont.intervalIntegrable δ 1
  have hlow : ∀ t ∈ Set.Icc δ 1, (δ / 300) * t⁻¹ ≤ f t := by
    intro t ⟨ht_lo, ht_hi⟩
    have ht_pos : 0 < t := hδ0.trans_le ht_lo
    let z : ℂ := ((2 + δ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hz_ne0 : z ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hres_eq := diagonal_complexResolvent_eq d (havoid t)
    have hentry : firstOrderIntegrand A E z 0 1 =
        z⁻¹ * ((z - (11 : ℂ))⁻¹ * ((δ / 5 : ℝ) : ℂ) * (z - ((2 + δ : ℝ) : ℂ))⁻¹) := by
      rw [firstOrderIntegrand_def, Matrix.smul_apply, hres_eq, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.toComplex_apply]
      have hE01 : E 0 1 = δ / 5 := by simp [E, offDiagPair]
      have hd0 : d 0 = 11 := rfl
      have hd1 : d 1 = 2 + δ := rfl
      have hz_def : ((2 + δ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I = z := rfl
      rw [hE01, hd0, hd1, smul_eq_mul, hz_def]
      simp only [Complex.ofReal_ofNat, Complex.ofReal_add, RCLike.re_to_real,
        RCLike.im_to_real, Complex.ofReal_zero, zero_mul, add_zero]
    have hz_re : z.re = 2 + δ / 2 := by simp [z]
    have hz_im : z.im = t := by simp [z]
    have hz_norm : ‖z‖ ≤ 3 := by
      rw [← sq_le_sq₀ (norm_nonneg z) (by norm_num), Complex.sq_norm, Complex.normSq_apply,
        hz_re, hz_im]
      nlinarith
    have h11_norm : ‖z - (11 : ℂ)‖ ≤ 10 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, hz_re, hz_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero]
      nlinarith
    have h2d_norm : ‖z - ((2 + δ : ℝ) : ℂ)‖ ≤ 2 * t := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, hz_re, hz_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      have hdt : δ ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) ht_lo
      nlinarith
    have hprod_pos : 0 < ‖z‖ * ‖z - (11 : ℂ)‖ * ‖z - ((2 + δ : ℝ) : ℂ)‖ :=
      mul_pos (mul_pos (norm_pos_iff.mpr hz_ne0)
        (norm_pos_iff.mpr (sub_ne_zero.mpr (havoid t 0))))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (havoid t 1)))
    have hprod_le : ‖z‖ * ‖z - (11 : ℂ)‖ * ‖z - ((2 + δ : ℝ) : ℂ)‖ ≤ 60 * t := by
      have h12 : ‖z‖ * ‖z - (11 : ℂ)‖ ≤ 3 * 10 :=
        mul_le_mul hz_norm h11_norm (norm_nonneg _) (by norm_num)
      calc ‖z‖ * ‖z - (11 : ℂ)‖ * ‖z - ((2 + δ : ℝ) : ℂ)‖
          ≤ (3 * 10) * (2 * t) := mul_le_mul h12 h2d_norm (norm_nonneg _) (by norm_num)
        _ = 60 * t := by ring
    have hnorm_entry : (δ / 300) * t⁻¹ ≤ ‖firstOrderIntegrand A E z 0 1‖ := by
      rw [hentry, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (δ / 300) * t⁻¹ = (δ / 5) * (60 * t)⁻¹ := by rw [mul_inv]; ring
        _ ≤ (δ / 5) * (‖z‖ * ‖z - (11 : ℂ)‖ * ‖z - ((2 + δ : ℝ) : ℂ)‖)⁻¹ := by gcongr
        _ = ‖z‖⁻¹ * (‖z - (11 : ℂ)‖⁻¹ * (δ / 5) * ‖z - ((2 + δ : ℝ) : ℂ)‖⁻¹) := by
            rw [mul_inv, mul_inv]; ring
    exact hnorm_entry.trans (complex_norm_entry_le_l2_opNorm (firstOrderIntegrand A E z) 0 1)
  have hlog_eq : (∫ t : ℝ in δ..1, (δ / 300) * t⁻¹) = (δ / 300) * Real.log (1 / δ) := by
    rw [intervalIntegral.integral_const_mul, integral_inv (by
      rw [Set.uIcc_of_le (by linarith : δ ≤ 1)]
      exact fun h ↦ absurd h.1 (not_le.mpr hδ0))]
  have hint_low : IntervalIntegrable (fun t : ℝ ↦ (δ / 300) * t⁻¹) volume δ 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith : δ ≤ 1)]
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun t ht h0 ↦ by
      rw [h0] at ht; linarith [ht.1])
  have hsub_le : (δ / 300) * Real.log (1 / δ) ≤ ∫ t : ℝ in δ..1, f t := by
    rw [← hlog_eq]
    exact intervalIntegral.integral_mono_on (by linarith) hint_low hint_sub hlow
  have hmono_int : (∫ t : ℝ in δ..1, f t) ≤ ∫ t : ℝ in (-22)..22, f t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-22) δ) hint_sub
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont.intervalIntegrable (-22) δ).trans hint_sub) (hcont.intervalIntegrable 1 22)
    have hn1 : 0 ≤ ∫ t : ℝ in (-22)..δ, f t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ norm_nonneg _
    have hn2 : 0 ≤ ∫ t : ℝ in (1 : ℝ)..22, f t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ norm_nonneg _
    linarith
  exact hsub_le.trans hmono_int

private lemma m3_data {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    let d := dM3 δ
    let A := Matrix.diagonal d
    let E := offDiagPair 8 0 1 (δ / 5)
    let hA : A.IsHermitian := isHermitian_diagonal d
    IsUnit A ∧ E.IsHermitian ∧
      (∀ i : Fin (Fintype.card (Fin 8)), (i : ℕ) < 4 ↔ 0 < hA.eigenvalues₀ i) ∧
      (∀ i : Fin (Fintype.card (Fin 8)),
        ((2 ≤ (i : ℕ) ∧ (i : ℕ) < 5) → |hA.eigenvalues₀ i| ≤ A.singularValue 5) ∧
        (((i : ℕ) < 2 ∨ 5 ≤ (i : ℕ)) → A.singularValue 4 ≤ |hA.eigenvalues₀ i|)) ∧
      (2 * hA.eigenvalues₀ 3 ≤ hA.eigenvalues₀ 0 ∧
        ∀ m, 1 ≤ m → ∀ (hm3 : m < 3),
          2 * hA.eigenvalues₀ 3 > hA.eigenvalues₀ ⟨3 - m, by simp; omega⟩) ∧
      (2 * |hA.eigenvalues₀ 4| ≤ |hA.eigenvalues₀ 7| ∧
        ∀ m, 1 ≤ m → ∀ (hm3 : m < 3),
          ¬ (2 * |hA.eigenvalues₀ 4| ≤ |hA.eigenvalues₀ ⟨4 + m, by simp; omega⟩|)) ∧
      4 * ‖E‖ < min (eigGap hA 1) (min (eigGap hA 4) (A.singularValue 7)) ∧
      2 * ‖E‖ < A.singularValue 4 - A.singularValue 5 ∧
      interactionParam (eigenbasis₀ hA) E
        (Finset.univ.filter (fun i ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 6)) = 0 ∧
      hA.eigenvalues₀ 1 = 2 + δ ∧
      hA.eigenvalues₀ 2 = 2 ∧
      A.singularValue 0 = 11 ∧
      A.singularValue 1 = 10 ∧
      A.singularValue 4 = 2 + δ ∧
      ‖E‖ = δ / 5 ∧
      (δ / 300) * Real.log (1 / δ) ≤
        vertFirstOrderM A E ((hA.eigenvalues₀ 1 + hA.eigenvalues₀ 2) / 2)
          (2 * A.singularValue 0) := by
  intro d A E hA
  have hE : E.IsHermitian := offDiagPair_isHermitian 8 0 1 (δ / 5)
  have hd_ne0 : ∀ i, d i ≠ 0 := fun i ↦ by fin_cases i <;> dsimp [d, dM3] <;> linarith
  have hunit : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det A).mpr (by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ hd_ne0 i)
  have hd_strict : StrictAnti d := strictAnti_fin_of_succ fun i hi ↦ by
    have hi7 : i < 7 := by omega
    interval_cases i <;> dsimp [d, dM3] <;> linarith
  have hd_anti : Antitone d := hd_strict.antitone
  have hd_inj : Function.Injective d := hd_strict.injective
  have heig : ∀ (i : Fin (Fintype.card (Fin 8))) (j : Fin 8), (i : ℕ) = (j : ℕ) →
      hA.eigenvalues₀ i = d j :=
    diagonal_eigenvalues₀_apply_nat d hd_anti
  let s : Fin 8 → ℝ := ![11, 10, 3, 5 / 2, 2 + δ, 2, 8 / 5, 3 / 2]
  have hs_eq : ∀ k : Fin 8, |d (σpM3 k)| = s k := fun k ↦ by
    fin_cases k
    · dsimp [σpM3, d, dM3, s]; rw [abs_of_pos (by linarith)]
    · dsimp [σpM3, d, dM3, s]; rw [abs_of_neg (by linarith)]; ring
    · dsimp [σpM3, d, dM3, s]; rw [abs_of_neg (by linarith)]; ring
    · dsimp [σpM3, d, dM3, s]; rw [abs_of_neg (by linarith)]; ring
    · dsimp [σpM3, d, dM3, s]; rw [abs_of_pos (by linarith)]
    · dsimp [σpM3, d, dM3, s]; rw [abs_of_pos (by linarith)]
    · dsimp [σpM3, d, dM3, s]; rw [abs_of_neg (by linarith)]; ring
    · dsimp [σpM3, d, dM3, s]; rw [abs_of_pos (by linarith)]
  have hanti_abs : Antitone fun k : Fin 8 ↦ |d (σpM3 k)| :=
    (strictAnti_fin_of_succ fun i hi ↦ by
      rw [hs_eq, hs_eq]
      have hi7 : i < 7 := by omega
      interval_cases i <;> dsimp [s] <;> linarith).antitone
  have hsv : ∀ k : Fin 8, A.singularValue (k : ℕ) = |d (σpM3 k)| :=
    diagonal_singularValue_eq_of_perm d σpM3 hanti_abs
  have hsv0 : A.singularValue 0 = 11 := (hsv 0).trans ((hs_eq 0).trans rfl)
  have hsv1 : A.singularValue 1 = 10 := (hsv 1).trans ((hs_eq 1).trans rfl)
  have hsv4 : A.singularValue 4 = 2 + δ := (hsv 4).trans ((hs_eq 4).trans rfl)
  have hsv5 : A.singularValue 5 = 2 := (hsv 5).trans ((hs_eq 5).trans rfl)
  have hsv7 : A.singularValue 7 = 3 / 2 := (hsv 7).trans ((hs_eq 7).trans rfl)
  have hnormE : ‖E‖ = δ / 5 := by
    dsimp only [E]
    rw [offDiagPair_l2_opNorm (by decide) (by decide) (by decide), abs_of_pos (by positivity)]
  have hsign : ∀ i : Fin (Fintype.card (Fin 8)), (i : ℕ) < 4 ↔ 0 < hA.eigenvalues₀ i := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin 8, (i : ℕ) = (j : ℕ) :=
      ⟨⟨i, i.isLt.trans_eq (Fintype.card_fin 8)⟩, rfl⟩
    rw [heig i j hj, hj]
    fin_cases j <;> dsimp [d, dM3] <;> constructor <;> intro h <;> first | omega | linarith
  have hwin : ∀ i : Fin (Fintype.card (Fin 8)),
      ((2 ≤ (i : ℕ) ∧ (i : ℕ) < 5) → |hA.eigenvalues₀ i| ≤ A.singularValue 5) ∧
      (((i : ℕ) < 2 ∨ 5 ≤ (i : ℕ)) → A.singularValue 4 ≤ |hA.eigenvalues₀ i|) := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin 8, (i : ℕ) = (j : ℕ) :=
      ⟨⟨i, i.isLt.trans_eq (Fintype.card_fin 8)⟩, rfl⟩
    rw [heig i j hj, hj, hsv5, hsv4]
    fin_cases j <;> dsimp [d, dM3] <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first | omega | (rw [abs_le]; constructor <;> norm_num) |
        (rw [abs_of_pos (by norm_num)]; linarith) |
        (rw [abs_of_neg (by norm_num)]; linarith) | exact le_abs_self _
  have hr1 : 2 * hA.eigenvalues₀ 3 ≤ hA.eigenvalues₀ 0 ∧
      ∀ m, 1 ≤ m → ∀ (hm3 : m < 3),
        2 * hA.eigenvalues₀ 3 > hA.eigenvalues₀ ⟨3 - m, by simp; omega⟩ := by
    refine ⟨?_, fun m hm1 hm3 ↦ ?_⟩
    · rw [heig 3 3 (by simp), heig 0 0 (by simp)]; dsimp [d, dM3]; linarith
    · interval_cases m
      · rw [heig 3 3 (by simp), heig _ 2 (by simp)]; dsimp [d, dM3]; linarith
      · rw [heig 3 3 (by simp), heig _ 1 (by simp)]; dsimp [d, dM3]; linarith
  have hr2 : 2 * |hA.eigenvalues₀ 4| ≤ |hA.eigenvalues₀ 7| ∧
      ∀ m, 1 ≤ m → ∀ (hm3 : m < 3),
        ¬ (2 * |hA.eigenvalues₀ 4| ≤ |hA.eigenvalues₀ ⟨4 + m, by simp; omega⟩|) := by
    refine ⟨?_, fun m hm1 hm3 hle ↦ ?_⟩
    · rw [heig 4 4 (by simp), heig 7 7 (by simp)]; dsimp [d, dM3]; norm_num
    · interval_cases m
      · rw [heig 4 4 (by simp), heig _ 5 (by simp)] at hle
        dsimp [d, dM3] at hle; norm_num at hle
      · rw [heig 4 4 (by simp), heig _ 6 (by simp)] at hle
        dsimp [d, dM3] at hle; norm_num at hle
  have hpert1 : 4 * ‖E‖ < min (eigGap hA 1) (min (eigGap hA 4) (A.singularValue 7)) := by
    rw [eigGap_of_lt _ (by simp), eigGap_of_lt _ (by simp), heig _ 1 (by simp),
      heig _ 2 (by simp), heig _ 4 (by simp), heig _ 5 (by simp), hsv7, hnormE]
    dsimp [d, dM3]
    refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hpert2 : 2 * ‖E‖ < A.singularValue 4 - A.singularValue 5 := by
    rw [hsv4, hsv5, hnormE]; linarith
  let I_r : Finset (Fin (Fintype.card (Fin 8))) :=
    Finset.univ.filter (fun i ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 6)
  have hx0 : interactionParam (eigenbasis₀ hA) E I_r = 0 := by
    refine le_antisymm ?_ (interactionParam_nonneg _ _ _)
    rw [interactionParam_def]
    let one8 : Fin (Fintype.card (Fin 8)) := ⟨1, by simp⟩
    have hne : (I_r ×ˢ I_r).Nonempty := ⟨(one8, one8), Finset.mem_product.mpr ⟨by
      simp [I_r, one8], by simp [I_r, one8]⟩⟩
    simp only [hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hi1 := (Finset.mem_filter.mp hp1).2
    have hj1 := (Finset.mem_filter.mp hp2).2
    let k₁ : Fin 8 := ⟨p.1, p.1.isLt.trans_eq (Fintype.card_fin 8)⟩
    let k₂ : Fin 8 := ⟨p.2, p.2.isLt.trans_eq (Fintype.card_fin 8)⟩
    obtain ⟨α₁, hα₁⟩ := diagonal_eigenbasis₀_eigenvector hd_anti hd_inj heig (i := p.1)
      (k := k₁) rfl
    obtain ⟨α₂, hα₂⟩ := diagonal_eigenbasis₀_eigenvector hd_anti hd_inj heig (i := p.2)
      (k := k₂) rfl
    have hk1_ne0 : (k₁ : ℕ) ≠ 0 := by change (p.1 : ℕ) ≠ 0; omega
    have hk2_ne0 : (k₂ : ℕ) ≠ 0 := by change (p.2 : ℕ) ≠ 0; omega
    have hE0 : E k₁ k₂ = 0 := by dsimp [E, offDiagPair]; simp [hk1_ne0, hk2_ne0]
    have hin : ⟪eigenbasis₀ hA p.1, E.toEuclideanLin (eigenbasis₀ hA p.2)⟫_ℝ = 0 := by
      rw [hα₁, hα₂, inner_smul_left, map_smul, inner_smul_right]
      have hbas : ⟪EuclideanSpace.basisFun (Fin 8) ℝ k₁,
          E.toEuclideanLin (EuclideanSpace.basisFun (Fin 8) ℝ k₂)⟫_ℝ = E k₁ k₂ := by
        change ⟪EuclideanSpace.basisFun (Fin 8) ℝ k₁,
          (Matrix.toEuclideanCLM (𝕜 := ℝ) E) (EuclideanSpace.basisFun (Fin 8) ℝ k₂)⟫_ℝ = _
        rw [Matrix.inner_toEuclideanCLM]
        simp [dotProduct, Matrix.mulVec]
      rw [hbas, hE0, mul_zero, mul_zero]
    rw [hin, abs_zero]
  have hlam1 : hA.eigenvalues₀ 1 = 2 + δ := heig 1 1 (by simp)
  have hlam2 : hA.eigenvalues₀ 2 = 2 := heig 2 2 (by simp)
  have ha1 : (hA.eigenvalues₀ 1 + hA.eigenvalues₀ 2) / 2 = 2 + δ / 2 := by
    rw [hlam1, hlam2]; ring
  have hT : 2 * A.singularValue 0 = 22 := by rw [hsv0]; norm_num
  have hlow := m3_vert_lower hδ0 hδ1 hA heig
  rw [← ha1, ← hT] at hlow
  exact ⟨hunit, hE, hsign, hwin, hr1, hr2, hpert1, hpert2, hx0,
    hlam1, hlam2, hsv0, hsv1, hsv4, hnormE, hlow⟩

/-- **Counterexample to un-repaired Lemma 5.4 (`inverse-arxiv.tex`,
lines 1011–1013 and 1154–1160)**: for every `C > 0`, there exist an `8 × 8` invertible real
symmetric matrix `A` (`k = 4, p = 3, k₁ = 2`), a symmetric perturbation `E`, and the paper's
minimal doubling choices `r₁ = 3, r₂ = 3` (`I_r = {1, ..., 6}`, `x = 0`) satisfying all hypotheses
of Theorem 5.1, yet `vertFirstOrderM A E a₁ T` strictly exceeds
`C * (‖E‖ / (λ₂ * σ_{8-r}) + r² * x / (λ₂ * δ₂))` for both `r = min r₁ r₂ = 3` and
`r = I_r.card = 6`. -/
theorem erratum_lemma_M3_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ (A E : Matrix (Fin 8) (Fin 8) ℝ) (hA : A.IsHermitian), IsUnit A ∧ E.IsHermitian ∧
      (∀ i : Fin (Fintype.card (Fin 8)), (i : ℕ) < 4 ↔ 0 < hA.eigenvalues₀ i) ∧
      (∀ i : Fin (Fintype.card (Fin 8)),
        ((2 ≤ (i : ℕ) ∧ (i : ℕ) < 5) → |hA.eigenvalues₀ i| ≤ A.singularValue 5) ∧
        (((i : ℕ) < 2 ∨ 5 ≤ (i : ℕ)) → A.singularValue 4 ≤ |hA.eigenvalues₀ i|)) ∧
      (2 * hA.eigenvalues₀ 3 ≤ hA.eigenvalues₀ 0 ∧
        ∀ m, 1 ≤ m → ∀ (hm3 : m < 3),
          2 * hA.eigenvalues₀ 3 > hA.eigenvalues₀ ⟨3 - m, by simp; omega⟩) ∧
      (2 * |hA.eigenvalues₀ 4| ≤ |hA.eigenvalues₀ 7| ∧
        ∀ m, 1 ≤ m → ∀ (hm3 : m < 3),
          ¬ (2 * |hA.eigenvalues₀ 4| ≤ |hA.eigenvalues₀ ⟨4 + m, by simp; omega⟩|)) ∧
      4 * ‖E‖ < min (eigGap hA 1) (min (eigGap hA 4) (A.singularValue 7)) ∧
      2 * ‖E‖ < A.singularValue 4 - A.singularValue 5 ∧
      let I_r : Finset (Fin (Fintype.card (Fin 8))) :=
        Finset.univ.filter (fun i ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 6)
      let x := interactionParam (eigenbasis₀ hA) E I_r
      x = 0 ∧
      let a₁ := (hA.eigenvalues₀ 1 + hA.eigenvalues₀ 2) / 2
      let T := 2 * A.singularValue 0
      C * (‖E‖ / (hA.eigenvalues₀ 1 * A.singularValue 4) +
          (3 : ℝ) ^ 2 * x / (hA.eigenvalues₀ 1 * eigGap hA 1)) <
        vertFirstOrderM A E a₁ T ∧
      C * (‖E‖ / (hA.eigenvalues₀ 1 * A.singularValue 1) +
          (6 : ℝ) ^ 2 * x / (hA.eigenvalues₀ 1 * eigGap hA 1)) <
        vertFirstOrderM A E a₁ T := by
  let δ : ℝ := min (1 / 8) (Real.exp (-300 * C - 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_exp : δ ≤ Real.exp (-300 * C - 1) := min_le_right _ _
  let d := dM3 δ
  let A := Matrix.diagonal d
  let E := offDiagPair 8 0 1 (δ / 5)
  have hA : A.IsHermitian := isHermitian_diagonal d
  obtain ⟨hunit, hE, hsign, hwin, hr1, hr2, hpert1, hpert2, hx0,
    hlam1, _, _, hsv1, hsv4, hnormE, hM3_low⟩ := m3_data hδ_pos hδ_le
  have hlog_gt : 300 * C < Real.log (1 / δ) := by
    have h1 : Real.exp (300 * C + 1) ≤ 1 / δ := by
      rw [one_div, le_inv_comm₀ (Real.exp_pos _) hδ_pos, ← Real.exp_neg,
        show -(300 * C + 1) = -300 * C - 1 by ring]
      exact hδ_exp
    have h2 : 300 * C + 1 ≤ Real.log (1 / δ) := by
      rw [← Real.log_exp (300 * C + 1)]
      exact Real.log_le_log (Real.exp_pos _) h1
    linarith
  have hrhs3 : C * (‖E‖ / (hA.eigenvalues₀ 1 * A.singularValue 4) +
      (3 : ℝ) ^ 2 * 0 / (hA.eigenvalues₀ 1 * eigGap hA 1)) ≤ C * (δ / 10) := by
    rw [hnormE, hlam1, hsv4, mul_zero, zero_div, add_zero]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    calc (δ / 5) / ((2 + δ) * (2 + δ)) ≤ (δ / 5) / 2 := by
          gcongr; nlinarith
      _ = δ / 10 := by ring
  have hrhs6 : C * (‖E‖ / (hA.eigenvalues₀ 1 * A.singularValue 1) +
      (6 : ℝ) ^ 2 * 0 / (hA.eigenvalues₀ 1 * eigGap hA 1)) ≤ C * (δ / 10) := by
    rw [hnormE, hlam1, hsv1, mul_zero, zero_div, add_zero]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    calc (δ / 5) / ((2 + δ) * 10) ≤ (δ / 5) / 2 := by
          gcongr; linarith
      _ = δ / 10 := by ring
  have hstrict : C * (δ / 10) < (δ / 300) * Real.log (1 / δ) := by
    have hlt : 30 * C < Real.log (1 / δ) := by linarith
    calc C * (δ / 10) = (δ / 300) * (30 * C) := by ring
      _ < (δ / 300) * Real.log (1 / δ) := mul_lt_mul_of_pos_left hlt (by positivity)
  refine ⟨A, E, hA, hunit, hE, hsign, hwin, hr1, hr2, hpert1, hpert2, hx0, ?_, ?_⟩
  · rw [hx0]
    exact lt_of_le_of_lt hrhs3 (lt_of_lt_of_le hstrict hM3_low)
  · rw [hx0]
    exact lt_of_le_of_lt hrhs6 (lt_of_lt_of_le hstrict hM3_low)

end CounterexampleM3

end Papers.arxiv_2510_25571

