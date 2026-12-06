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

public import Papers.arxiv_2510_15043.Generalizations
public import Papers.arxiv_2510_15043.LegendreOperators
public import Papers.arxiv_2510_15043.ReferenceElement
public import Papers.arxiv_2510_15043.StabilityAndConservation
public import Papers.arxiv_2510_15043.VonNeumann

/-!
# Equivalence Between Filtered DG and Flux Reconstruction Schemes

Formalizes Section 3.4 and Appendix A (Lemma 1 `lem:equivalence` and Theorem 4) of
Dufresne-Piché and Nadarajah (`arXiv:2510.15043v1`):

* Semi-discrete and Bloch-wave equivalence between Filtered Discontinuous Galerkin (FDG) and
  Flux Reconstruction (FR) schemes (`fdg_eq_fr_semiDiscrete_of_conds`, `fdg_eq_fr_blochOp_iff`,
  `fdg_expressible_as_fr_iff`, `fr_expressible_as_fdg_iff`).
* Degenerate pure-upwind ($\alpha = 0$) equivalence (`fdg_eq_fr_blochOp_upwind_iff`,
  `exists_fdg_of_fr_upwind`), where only the left boundary constraint remains.
* Characterization of $\mathbf{K}\mathbf{D} = 0$ in the Legendre basis
  (`legendre_mul_diffMatrix_eq_zero_iff`) and Theorem 4 Part 1 (`theorem4_symm_fdg_eq_esfr`):
  every symmetric FDG scheme expressible in FR form is an ESFR scheme.
* Parity refinement under $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$
  (`theorem4_parity_comm_refinement`, vanishing of all modes of opposite parity to $p$),
  conservative row-$0$ vanishing (`theorem4_parity_comm_row_zero_of_conservative`,
  `theorem4_parity_comm_p2_of_conservative`), and explicit counterexamples
  (`theorem4_parity_comm_counterexample_p2` without FR conservation, and
  `theorem4_parity_comm_counterexample_p3` satisfying all standing FR conservation, symmetry,
  and positive-definiteness hypotheses).
* Section 3.4 intersection theorem (`ssdg_eq_esfr_of_mul_diffMatrix_eq_zero`,
  `general_eesfr_inter_ssdg_eq_esfr`, `esfr_mem_general_eesfr_and_ssdg`,
  `eesfr_inter_ssdg_eq_esfr`): the intersection of EESFR and SSDG schemes consists precisely of
  classical ESFR schemes.

## Main declarations

* `fdg_eq_fr_semiDiscrete_of_conds`, `fdg_eq_fr_blochOp_of_conds`, `fdg_eq_fr_blochOp_iff`,
  `fdg_expressible_as_fr_iff`, `fr_expressible_as_fdg_iff`.
* `fdg_eq_fr_blochOp_upwind_iff`, `exists_fdg_of_fr_upwind`, `exists_fdg_of_fr_upwind_iff`,
  `fr_upwind_not_fdg_counterexample_p2`.
* `legendre_mul_diffMatrix_eq_zero_iff`, `theorem4_symm_fdg_eq_esfr`,
  `theorem4_parity_comm_refinement`, `theorem4_parity_comm_row_zero_of_conservative`,
  `theorem4_parity_comm_p2_of_conservative`, `theorem4_parity_comm_counterexample_p2`,
  `theorem4_parity_comm_counterexample_p3`.
* `ssdg_eq_esfr_of_mul_diffMatrix_eq_zero`, `general_eesfr_inter_ssdg_eq_esfr`,
  `esfr_mem_general_eesfr_and_ssdg`, `eesfr_inter_ssdg_eq_esfr`.

## Source correspondence

* `paper.tex` (Subsection 3.4, Appendix A `app1`, `lem:equivalence`,
  Theorem 4, Eqs. (69)–(77)).
* Note on Appendix A (`paper.tex` lines 898–955): the second claim of Theorem 4 states that
  $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$ forces $\mathbf{K}$ to be an ESFR matrix.
  In 0-based indexing with $\mathbf{J}_{ij} = (-1)^{i+1}\delta_{ij}$,
  $\mathbf{l} = -\mathbf{J}\mathbf{r}$ holds, but index/sign slips in Eqs. (76)–(77) mask the
  fact that modes $\mathbf{K}_{ip}$ of
  the same parity as $p$ ($i \equiv p \pmod 2$) satisfy the parity equation identically.
  Adding the standing FR conservation condition ($\int g_R' = 1$) forces $\mathbf{K}_{0p} = 0$,
  so Theorem 4 Part 2 holds for $p \le 2$ (`theorem4_parity_comm_p2_of_conservative`), while
  conservative, symmetric, positive-definite counterexamples start at $p = 3$
  (`theorem4_parity_comm_counterexample_p3`).
* Note on pure upwind (`paper.tex` line 957): the informal remark claims every FR scheme can be
  expressed in FDG form when $\alpha = 0$. In fact, expressibility holds if and only if
  $((\mathbf{M}+\mathbf{Q})^{-1}\mathbf{l})_p \neq 0$ (`exists_fdg_of_fr_upwind_iff`);
  `fr_upwind_not_fdg_counterexample_p2` exhibits a conservative, symmetric, positive-definite
  $p = 2$ FR scheme with $((\mathbf{M}+\mathbf{Q})^{-1}\mathbf{l})_2 = 0$ that is not FDG.
-/

public section

noncomputable section

open scoped BigOperators Matrix Nat Polynomial

namespace Papers.arxiv_2510_15043

/-! ## Private Linear Algebra Helpers -/

private lemma exists_polyBasis_eval_ne_zero {p : ℕ} (B : PolyBasis p) (x₀ : ℝ) :
    ∃ i : Fin (p + 1), (B.poly i).eval x₀ ≠ 0 := by
  by_contra! hall
  rcases p with _ | m
  · have hdeg := B.degree_le 0
    have hC := Polynomial.eq_C_of_natDegree_le_zero hdeg
    have hev := hall 0
    rw [hC, Polynomial.eval_C] at hev
    rw [hev, map_zero] at hC
    exact B.linearIndependent.ne_zero 0 hC
  · let lin : ℝ[X] := Polynomial.X - Polynomial.C x₀
    have hmon : lin.Monic := Polynomial.monic_X_sub_C x₀
    let g : Fin (m + 2) → ℝ[X] := fun i => B.poly i /ₘ lin
    have hfac : ∀ i, B.poly i = lin * g i := fun i =>
      (Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (hall i)).symm
    have hg_li : LinearIndependent ℝ g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ i : Fin (m + 2), c i • B.poly i = 0 := by
        have hsum : (∑ i : Fin (m + 2), c i • B.poly i) = lin * ∑ i : Fin (m + 2), c i • g i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hfac i, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
          ring
        rw [hsum, hc, mul_zero]
      exact Fintype.linearIndependent_iff.mp B.linearIndependent c hc'
    have hg_deg : ∀ i : Fin (m + 2), g i ∈ Polynomial.degreeLT ℝ (m + 1) := by
      intro i
      rw [Polynomial.mem_degreeLT]
      have hne_f : B.poly i ≠ 0 := B.linearIndependent.ne_zero i
      have hne_g : g i ≠ 0 := fun h0 => hne_f (by rw [hfac i, h0, mul_zero])
      have hdeg_f := B.degree_le i
      rw [hfac i, Polynomial.natDegree_mul hmon.ne_zero hne_g, Polynomial.natDegree_X_sub_C]
        at hdeg_f
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
    let coeffVec : ℝ[X] →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
      { toFun := fun q j => q.coeff j.1
        map_add' := fun p q => by ext j; simp
        map_smul' := fun r p => by ext j; simp }
    have hgv_li : LinearIndependent ℝ (fun i => coeffVec (g i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hg_li c
      have hdeg_sum : (∑ i : Fin (m + 2), c i • g i).natDegree ≤ m := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i _ => ?_)
        refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
        have hgi := B.degree_le i
        have hne_g : g i ≠ 0 := fun h0 =>
          B.linearIndependent.ne_zero i (by rw [hfac i, h0, mul_zero])
        rw [hfac i, Polynomial.natDegree_mul hmon.ne_zero hne_g, Polynomial.natDegree_X_sub_C]
          at hgi
        omega
      ext n
      by_cases hn : n < m + 1
      · have hcn := congr_fun hc ⟨n, hn⟩
        simpa [coeffVec] using hcn
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hcard := hgv_li.fintype_card_le_finrank
    simp at hcard

private lemma polyBasis_rightVec_ne_zero {p : ℕ} (B : PolyBasis p) : B.rightVec ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_polyBasis_eval_ne_zero B 1
  exact fun h0 => hi (congr_fun h0 i)

private lemma polyBasis_leftVec_ne_zero {p : ℕ} (B : PolyBasis p) : B.leftVec ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_polyBasis_eval_ne_zero B (-1)
  exact fun h0 => hi (congr_fun h0 i)

private lemma realVecToComplex_ne_zero {n : Type*} {v : n → ℝ} (hv : v ≠ 0) :
    realVecToComplex v ≠ 0 := by
  intro h0
  apply hv
  ext i
  exact Complex.ofReal_eq_zero.mp (congr_fun h0 i)

private lemma vecMulVec_eq_zero_iff {n : Type*} (u v : n → ℂ) :
    Matrix.vecMulVec u v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h0
    by_cases hu : u = 0
    · exact Or.inl hu
    · right
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      ext j
      have hij : u i * v j = 0 := congr_fun (congr_fun h0 i) j
      exact (mul_eq_zero.mp hij).resolve_left hi
  · rintro (rfl | rfl)
    · ext i j; simp [Matrix.vecMulVec_apply]
    · ext i j; simp [Matrix.vecMulVec_apply]

private lemma realMatToComplex_injective {n : Type*} :
    Function.Injective (realMatToComplex : Matrix n n ℝ → Matrix n n ℂ) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congr_fun (congr_fun h i) j)

private lemma realVecToComplex_injective {n : Type*} :
    Function.Injective (realVecToComplex : (n → ℝ) → (n → ℂ)) := by
  intro u v h
  ext i
  exact Complex.ofReal_injective (congr_fun h i)

private lemma realMatToComplex_mul_helper {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    realMatToComplex (A * B) = realMatToComplex A * realMatToComplex B := by
  ext i j; simp [Matrix.mul_apply]

private lemma realMatToComplex_inv_helper {n : Type*} [DecidableEq n] [Fintype n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    (realMatToComplex A)⁻¹ = realMatToComplex A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← realMatToComplex_mul_helper, Matrix.mul_nonsing_inv _ hA]
  ext i j; simp [Matrix.one_apply]; split_ifs <;> simp

private lemma realMatToComplex_mulVec_helper {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (v : n → ℝ) :
    (realMatToComplex A).mulVec (realVecToComplex v) = realVecToComplex (A.mulVec v) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma realVecToComplex_vecMulVec_helper {n : Type*} (u v : n → ℝ) :
    Matrix.vecMulVec (realVecToComplex u) (realVecToComplex v) =
      realMatToComplex (Matrix.vecMulVec u v) := by
  ext i j; simp [Matrix.vecMulVec_apply]

private lemma mat_mul_vecMulVec {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (u v : n → ℂ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A.mulVec u) v := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

private lemma trig_fourier_three_point_zero {n : Type*} (A₀ Apos Aneg : Matrix n n ℂ)
    (h0 : A₀ + Apos + Aneg = 0)
    (hpos : A₀ + Complex.I • Apos - Complex.I • Aneg = 0)
    (hneg : A₀ - Complex.I • Apos + Complex.I • Aneg = 0) :
    A₀ = 0 ∧ Apos = 0 ∧ Aneg = 0 := by
  have hall : ∀ i j, A₀ i j = 0 ∧ Apos i j = 0 ∧ Aneg i j = 0 := by
    intro i j
    have e0 : A₀ i j + Apos i j + Aneg i j = 0 := congr_fun (congr_fun h0 i) j
    have ep : A₀ i j + Complex.I * Apos i j - Complex.I * Aneg i j = 0 :=
      congr_fun (congr_fun hpos i) j
    have en : A₀ i j - Complex.I * Apos i j + Complex.I * Aneg i j = 0 :=
      congr_fun (congr_fun hneg i) j
    have hA0 : A₀ i j = 0 := by
      have h2 : 2 * A₀ i j = 0 := by linear_combination ep + en
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hsum : Apos i j + Aneg i j = 0 := by linear_combination e0 - hA0
    have hdiff : Complex.I * (Apos i j - Aneg i j) = 0 := by linear_combination ep - hA0
    have hsub : Apos i j - Aneg i j = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left Complex.I_ne_zero
    have hAp : Apos i j = 0 := by
      have h2 : 2 * Apos i j = 0 := by linear_combination hsum + hsub
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hAn : Aneg i j = 0 := by linear_combination hsum - hAp
    exact ⟨hA0, hAp, hAn⟩
  exact ⟨Matrix.ext fun i j => (hall i j).1, Matrix.ext fun i j => (hall i j).2.1,
    Matrix.ext fun i j => (hall i j).2.2⟩

/-! ## Lemma 1: Equivalence Between FDG and FR Schemes (Equations (69)–(71)) -/

/-- Sufficiency of Lemma 1 conditions for semi-discrete equivalence: when $\mathbf{M}+\mathbf{K}$
and $\mathbf{M}+\mathbf{Q}$ are invertible, $\mathbf{K}\mathbf{D} = 0$,
$(\mathbf{M}+\mathbf{K})^{-1}\mathbf{r} = (\mathbf{M}+\mathbf{Q})^{-1}\mathbf{r}$, and
$(\mathbf{M}+\mathbf{K})^{-1}\mathbf{l} = (\mathbf{M}+\mathbf{Q})^{-1}\mathbf{l}$, applying
$(\mathbf{M}+\mathbf{K})^{-1}$ to the FDG right-hand side yields the FR right-hand side for
every flux vector and boundary flux pair. -/
theorem fdg_eq_fr_semiDiscrete_of_conds {p : ℕ} (B : PolyBasis p)
    {K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (B.massMatrix + K).det)
    (_hMQ : IsUnit (B.massMatrix + Q).det)
    (hKD : K * B.derivMatrix = 0)
    (hr : (B.massMatrix + K)⁻¹.mulVec B.rightVec = (B.massMatrix + Q)⁻¹.mulVec B.rightVec)
    (hl : (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec)
    (fHat : Fin (p + 1) → ℝ) (fStarR fStarL : ℝ) :
    (B.massMatrix + K)⁻¹.mulVec (fdgGeneralRhs B fHat fStarR fStarL) =
      frRhs B Q fHat fStarR fStarL := by
  have hMD : (B.massMatrix + K)⁻¹ * (B.massMatrix * B.derivMatrix) = B.derivMatrix := by
    have hsum : (B.massMatrix + K) * B.derivMatrix = B.massMatrix * B.derivMatrix := by
      rw [Matrix.add_mul, hKD, add_zero]
    rw [← hsum, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMK, Matrix.one_mul]
  rw [fdgGeneralRhs_def, frRhs_def]
  dsimp only
  rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hMD,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hr, hl,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]

/-- Sufficiency of Lemma 1 conditions for Bloch-wave equivalence:
$\mathbf{H}_{FDG}(B, \mathbf{K}, \alpha, \theta) = \mathbf{H}_{FR}(B, \mathbf{Q}, \alpha, \theta)$
for all $\alpha, \theta \in \mathbb{R}$. -/
theorem fdg_eq_fr_blochOp_of_conds {p : ℕ} (B : PolyBasis p)
    {K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (B.massMatrix + K).det)
    (hMQ : IsUnit (B.massMatrix + Q).det)
    (hKD : K * B.derivMatrix = 0)
    (hr : (B.massMatrix + K)⁻¹.mulVec B.rightVec = (B.massMatrix + Q)⁻¹.mulVec B.rightVec)
    (hl : (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec)
    (α θ : ℝ) :
    fdgBlochOp B K α θ = frBlochOp B Q α θ := by
  have hMD : (B.massMatrix + K)⁻¹ * (B.massMatrix * B.derivMatrix) = B.derivMatrix := by
    have hsum : (B.massMatrix + K) * B.derivMatrix = B.massMatrix * B.derivMatrix := by
      rw [Matrix.add_mul, hKD, add_zero]
    rw [← hsum, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMK, Matrix.one_mul]
  have hMD_C :
      (realMatToComplex (B.massMatrix + K))⁻¹ *
        realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix =
      realMatToComplex B.derivMatrix := by
    rw [realMatToComplex_inv_helper hMK, Matrix.mul_assoc, ← realMatToComplex_mul_helper,
      ← realMatToComplex_mul_helper, hMD]
  have hr_C :
      (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.rightVec) =
        (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.rightVec) := by
    rw [realMatToComplex_inv_helper hMK, realMatToComplex_mulVec_helper, hr,
      ← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMQ]
  have hl_C :
      (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.leftVec) =
        (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.leftVec) := by
    rw [realMatToComplex_inv_helper hMK, realMatToComplex_mulVec_helper, hl,
      ← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMQ]
  have houter : ∀ u v : Fin (p + 1) → ℝ,
      (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex u) =
        (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex u) →
      (realMatToComplex (B.massMatrix + K))⁻¹ *
          Matrix.vecMulVec (realVecToComplex u) (realVecToComplex v) =
        (realMatToComplex (B.massMatrix + Q))⁻¹ *
          Matrix.vecMulVec (realVecToComplex u) (realVecToComplex v) := by
    intro u v huv
    rw [mat_mul_vecMulVec, huv, ← mat_mul_vecMulVec]
  rw [fdgBlochOp_def, frBlochOp_def]
  dsimp only
  rw [hMD_C, houter _ _ hr_C, houter _ _ hl_C, houter _ _ hr_C, houter _ _ hl_C]

private lemma fdg_sub_fr_blochOp_decomp {p : ℕ} (B : PolyBasis p)
    (K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (α θ : ℝ) :
    fdgBlochOp B K α θ - frBlochOp B Q α θ =
      ((realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix -
        realMatToComplex B.derivMatrix -
        ((α / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.rightVec)) +
        (((2 - α) / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.leftVec))) +
      Complex.exp (Complex.I * (θ : ℂ)) •
        (((α / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.leftVec))) +
      Complex.exp (-Complex.I * (θ : ℂ)) •
        (-(((2 - α) / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec))) := by
  rw [fdgBlochOp_def, frBlochOp_def]
  dsimp only
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_mul, smul_eq_mul]
  ring

/-- **Lemma 1 (`lem:equivalence`)**: For any non-upwind, non-downwind numerical flux
($\alpha \neq 0$ and $\alpha \neq 2$) and invertible $\mathbf{M} + \mathbf{K}$,
$\mathbf{M} + \mathbf{Q}$, the FDG and FR Bloch-wave operators coincide for all wavenumbers
$\theta \in \mathbb{R}$ if and only if
1. $\mathbf{K}\mathbf{D} = 0$,
2. $(\mathbf{M} + \mathbf{K})^{-1}\mathbf{r} = (\mathbf{M} + \mathbf{Q})^{-1}\mathbf{r}$, and
3. $(\mathbf{M} + \mathbf{K})^{-1}\mathbf{l} = (\mathbf{M} + \mathbf{Q})^{-1}\mathbf{l}$. -/
theorem fdg_eq_fr_blochOp_iff {p : ℕ} (B : PolyBasis p)
    {K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (B.massMatrix + K).det)
    (hMQ : IsUnit (B.massMatrix + Q).det)
    {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) :
    (∀ θ : ℝ, fdgBlochOp B K α θ = frBlochOp B Q α θ) ↔
      K * B.derivMatrix = 0 ∧
        (B.massMatrix + K)⁻¹.mulVec B.rightVec = (B.massMatrix + Q)⁻¹.mulVec B.rightVec ∧
        (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec := by
  constructor
  · intro hθ
    let A₀ :=
      (realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix -
        realMatToComplex B.derivMatrix -
        ((α / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.rightVec)) +
        (((2 - α) / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.leftVec))
    let Apos :=
      ((α / 2 : ℝ) : ℂ) •
        (((realMatToComplex (B.massMatrix + K))⁻¹ -
            (realMatToComplex (B.massMatrix + Q))⁻¹) *
          Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.leftVec))
    let Aneg :=
      -(((2 - α) / 2 : ℝ) : ℂ) •
        (((realMatToComplex (B.massMatrix + K))⁻¹ -
            (realMatToComplex (B.massMatrix + Q))⁻¹) *
          Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec))
    have h0 : A₀ + Apos + Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ 0)
      have hneg0 : (-Complex.I * 0 : ℂ) = 0 := by ring
      rw [fdg_sub_fr_blochOp_decomp, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_smul, hneg0, Complex.exp_zero, one_smul] at h
      exact h
    have hpos : A₀ + Complex.I • Apos - Complex.I • Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ (Real.pi / 2))
      rw [fdg_sub_fr_blochOp_decomp] at h
      have hexp1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      have hexp2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
        have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
            ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      rw [hexp1, hexp2, neg_smul, ← sub_eq_add_neg] at h
      exact h
    have hneg : A₀ - Complex.I • Apos + Complex.I • Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ (-(Real.pi / 2)))
      rw [fdg_sub_fr_blochOp_decomp] at h
      have hexp1 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
        have harg : Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
            ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by ring
        rw [harg, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      have hexp2 : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
        have harg : -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      rw [hexp1, hexp2, neg_smul, ← sub_eq_add_neg] at h
      exact h
    obtain ⟨hA0, hApos, hAneg⟩ := trig_fourier_three_point_zero A₀ Apos Aneg h0 hpos hneg
    have hα_half_ne : (((α / 2 : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero hα0 two_ne_zero)
    have h2α_half_ne : ((((2 - α) / 2 : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hα2.symm) two_ne_zero)
    have hr_C :
        (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.rightVec) =
          (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.rightVec) := by
      have h1 :
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.leftVec)) = 0 :=
        (smul_eq_zero.mp hApos).resolve_left hα_half_ne
      rw [mat_mul_vecMulVec, Matrix.sub_mulVec, vecMulVec_eq_zero_iff] at h1
      have hdiff := h1.resolve_right (realVecToComplex_ne_zero (polyBasis_leftVec_ne_zero B))
      exact sub_eq_zero.mp hdiff
    have hl_C :
        (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.leftVec) =
          (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.leftVec) := by
      have hAneg' := hAneg
      dsimp only [Aneg] at hAneg'
      rw [neg_smul] at hAneg'
      have hneg' :
          (((2 - α) / 2 : ℝ) : ℂ) •
            (((realMatToComplex (B.massMatrix + K))⁻¹ -
                (realMatToComplex (B.massMatrix + Q))⁻¹) *
              Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec)) = 0 :=
        neg_eq_zero.mp hAneg'
      have h1 :
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec)) = 0 :=
        (smul_eq_zero.mp hneg').resolve_left h2α_half_ne
      rw [mat_mul_vecMulVec, Matrix.sub_mulVec, vecMulVec_eq_zero_iff] at h1
      have hdiff := h1.resolve_right (realVecToComplex_ne_zero (polyBasis_rightVec_ne_zero B))
      exact sub_eq_zero.mp hdiff
    have hr : (B.massMatrix + K)⁻¹.mulVec B.rightVec = (B.massMatrix + Q)⁻¹.mulVec B.rightVec := by
      apply realVecToComplex_injective
      rw [← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMK, hr_C,
        realMatToComplex_inv_helper hMQ, realMatToComplex_mulVec_helper]
    have hl : (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec := by
      apply realVecToComplex_injective
      rw [← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMK, hl_C,
        realMatToComplex_inv_helper hMQ, realMatToComplex_mulVec_helper]
    have houter_zero : ∀ u v : Fin (p + 1) → ℝ,
        (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex u) =
          (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex u) →
        (((realMatToComplex (B.massMatrix + K))⁻¹ -
            (realMatToComplex (B.massMatrix + Q))⁻¹) *
          Matrix.vecMulVec (realVecToComplex u) (realVecToComplex v)) = 0 := by
      intro u v huv
      rw [mat_mul_vecMulVec, Matrix.sub_mulVec, sub_eq_zero.mpr huv]
      ext i j; simp [Matrix.vecMulVec_apply]
    have hMD_C :
        (realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix =
        realMatToComplex B.derivMatrix := by
      have h0' := hA0
      dsimp only [A₀] at h0'
      rw [houter_zero _ _ hr_C, houter_zero _ _ hl_C, smul_zero, smul_zero, sub_zero,
        add_zero] at h0'
      exact sub_eq_zero.mp h0'
    have hMD : (B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix = B.derivMatrix := by
      apply realMatToComplex_injective
      rw [realMatToComplex_mul_helper, realMatToComplex_mul_helper,
        ← realMatToComplex_inv_helper hMK, hMD_C]
    have hKD : K * B.derivMatrix = 0 := by
      have hmul : (B.massMatrix + K) * ((B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix) =
          (B.massMatrix + K) * B.derivMatrix := congr_arg ((B.massMatrix + K) * ·) hMD
      have hleft : (B.massMatrix + K) * ((B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix) =
          B.massMatrix * B.derivMatrix := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mul]
      rw [hleft, Matrix.add_mul] at hmul
      ext i j
      have hij := congr_fun (congr_fun hmul i) j
      simp only [Matrix.add_apply] at hij
      exact left_eq_add.mp hij
    exact ⟨hKD, hr, hl⟩
  · rintro ⟨hKD, hr, hl⟩ θ
    exact fdg_eq_fr_blochOp_of_conds B hMK hMQ hKD hr hl α θ

/-- **Lemma 1 Part 1**: An FDG scheme with $\mathbf{M} + \mathbf{K}$ invertible can be expressed
in FR form (for non-upwind/non-downwind fluxes $\alpha \notin \{0, 2\}$) if and only if
$\mathbf{K}\mathbf{D} = 0$. -/
theorem fdg_expressible_as_fr_iff {p : ℕ} (B : PolyBasis p)
    {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (B.massMatrix + K).det)
    {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) :
    (∃ Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      IsUnit (B.massMatrix + Q).det ∧
      ∀ θ : ℝ, fdgBlochOp B K α θ = frBlochOp B Q α θ) ↔
    K * B.derivMatrix = 0 := by
  constructor
  · rintro ⟨Q, hMQ, hθ⟩
    exact ((fdg_eq_fr_blochOp_iff B hMK hMQ hα0 hα2).mp hθ).1
  · intro hKD
    refine ⟨K, hMK, fun θ => ?_⟩
    exact fdg_eq_fr_blochOp_of_conds B hMK hMK hKD rfl rfl α θ

/-- **Lemma 1 Part 2**: An FR scheme with $\mathbf{M} + \mathbf{Q}$ invertible can be expressed
in FDG form (for non-upwind/non-downwind fluxes $\alpha \notin \{0, 2\}$) if and only if there
exists $\mathbf{K}$ with $\mathbf{M} + \mathbf{K}$ invertible satisfying
$\mathbf{K}\mathbf{D} = 0$, $(\mathbf{M} + \mathbf{K})^{-1}\mathbf{r} =
(\mathbf{M} + \mathbf{Q})^{-1}\mathbf{r}$, and
$(\mathbf{M} + \mathbf{K})^{-1}\mathbf{l} = (\mathbf{M} + \mathbf{Q})^{-1}\mathbf{l}$. -/
theorem fr_expressible_as_fdg_iff {p : ℕ} (B : PolyBasis p)
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMQ : IsUnit (B.massMatrix + Q).det)
    {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) :
    (∃ K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      IsUnit (B.massMatrix + K).det ∧
      ∀ θ : ℝ, fdgBlochOp B K α θ = frBlochOp B Q α θ) ↔
    ∃ K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      IsUnit (B.massMatrix + K).det ∧
      K * B.derivMatrix = 0 ∧
      (B.massMatrix + K)⁻¹.mulVec B.rightVec = (B.massMatrix + Q)⁻¹.mulVec B.rightVec ∧
      (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec := by
  constructor
  · rintro ⟨K, hMK, hθ⟩
    obtain ⟨hKD, hr, hl⟩ := (fdg_eq_fr_blochOp_iff B hMK hMQ hα0 hα2).mp hθ
    exact ⟨K, hMK, hKD, hr, hl⟩
  · rintro ⟨K, hMK, hKD, hr, hl⟩
    refine ⟨K, hMK, fun θ => ?_⟩
    exact fdg_eq_fr_blochOp_of_conds B hMK hMQ hKD hr hl α θ

/-! ## Degenerate Pure-Upwind ($\alpha = 0$) Case (`paper.tex` line 957) -/

/-- For a pure-upwind numerical flux ($\alpha = 0$), the $e^{I\theta}$ terms vanish identically,
so FDG and FR Bloch operators coincide if and only if $\mathbf{K}\mathbf{D} = 0$ and
$(\mathbf{M} + \mathbf{K})^{-1}\mathbf{l} = (\mathbf{M} + \mathbf{Q})^{-1}\mathbf{l}$. -/
theorem fdg_eq_fr_blochOp_upwind_iff {p : ℕ} (B : PolyBasis p)
    {K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (B.massMatrix + K).det)
    (hMQ : IsUnit (B.massMatrix + Q).det) :
    (∀ θ : ℝ, fdgBlochOp B K 0 θ = frBlochOp B Q 0 θ) ↔
      K * B.derivMatrix = 0 ∧
        (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec := by
  constructor
  · intro hθ
    let A₀ :=
      (realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix -
        realMatToComplex B.derivMatrix +
        (((2 - 0) / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.leftVec))
    let Aneg :=
      -(((2 - 0) / 2 : ℝ) : ℂ) •
        (((realMatToComplex (B.massMatrix + K))⁻¹ -
            (realMatToComplex (B.massMatrix + Q))⁻¹) *
          Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec))
    have h0 : A₀ + 0 + Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ 0)
      rw [fdg_sub_fr_blochOp_decomp] at h
      simpa [A₀, Aneg] using h
    have hpos : A₀ + Complex.I • (0 : Matrix _ _ ℂ) - Complex.I • Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ (Real.pi / 2))
      rw [fdg_sub_fr_blochOp_decomp] at h
      have hexp2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
        have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
            ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      rw [hexp2] at h
      simpa [A₀, Aneg, sub_eq_add_neg] using h
    have hneg : A₀ - Complex.I • (0 : Matrix _ _ ℂ) + Complex.I • Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ (-(Real.pi / 2)))
      rw [fdg_sub_fr_blochOp_decomp] at h
      have hexp2 : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
        have harg : -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      rw [hexp2] at h
      simpa [A₀, Aneg, sub_eq_add_neg] using h
    obtain ⟨hA0, _, hAneg⟩ := trig_fourier_three_point_zero A₀ 0 Aneg h0 hpos hneg
    have hl_C :
        (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.leftVec) =
          (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.leftVec) := by
      have h1 :
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec)) = 0 := by
        simpa [Aneg] using hAneg
      rw [mat_mul_vecMulVec, Matrix.sub_mulVec, vecMulVec_eq_zero_iff] at h1
      have hdiff := h1.resolve_right (realVecToComplex_ne_zero (polyBasis_rightVec_ne_zero B))
      exact sub_eq_zero.mp hdiff
    have hl : (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec := by
      apply realVecToComplex_injective
      rw [← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMK, hl_C,
        realMatToComplex_inv_helper hMQ, realMatToComplex_mulVec_helper]
    have houter_zero :
        (((realMatToComplex (B.massMatrix + K))⁻¹ -
            (realMatToComplex (B.massMatrix + Q))⁻¹) *
          Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.leftVec)) = 0 := by
      rw [mat_mul_vecMulVec, Matrix.sub_mulVec, sub_eq_zero.mpr hl_C]
      ext i j; simp [Matrix.vecMulVec_apply]
    have hMD_C :
        (realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix =
        realMatToComplex B.derivMatrix := by
      have h0' := hA0
      dsimp only [A₀] at h0'
      rw [houter_zero, smul_zero, add_zero] at h0'
      exact sub_eq_zero.mp h0'
    have hMD : (B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix = B.derivMatrix := by
      apply realMatToComplex_injective
      rw [realMatToComplex_mul_helper, realMatToComplex_mul_helper,
        ← realMatToComplex_inv_helper hMK, hMD_C]
    have hKD : K * B.derivMatrix = 0 := by
      have hmul : (B.massMatrix + K) * ((B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix) =
          (B.massMatrix + K) * B.derivMatrix := congr_arg ((B.massMatrix + K) * ·) hMD
      have hleft : (B.massMatrix + K) * ((B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix) =
          B.massMatrix * B.derivMatrix := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mul]
      rw [hleft, Matrix.add_mul] at hmul
      ext i j
      have hij := congr_fun (congr_fun hmul i) j
      simp only [Matrix.add_apply] at hij
      exact left_eq_add.mp hij
    exact ⟨hKD, hl⟩
  · rintro ⟨hKD, hl⟩ θ
    have hMD : (B.massMatrix + K)⁻¹ * (B.massMatrix * B.derivMatrix) = B.derivMatrix := by
      have hsum : (B.massMatrix + K) * B.derivMatrix = B.massMatrix * B.derivMatrix := by
        rw [Matrix.add_mul, hKD, add_zero]
      rw [← hsum, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMK, Matrix.one_mul]
    have hMD_C :
        (realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix =
        realMatToComplex B.derivMatrix := by
      rw [realMatToComplex_inv_helper hMK, Matrix.mul_assoc, ← realMatToComplex_mul_helper,
        ← realMatToComplex_mul_helper, hMD]
    have hl_C :
        (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.leftVec) =
          (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.leftVec) := by
      rw [realMatToComplex_inv_helper hMK, realMatToComplex_mulVec_helper, hl,
        ← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMQ]
    have houter : ∀ v : Fin (p + 1) → ℝ,
        (realMatToComplex (B.massMatrix + K))⁻¹ *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex v) =
          (realMatToComplex (B.massMatrix + Q))⁻¹ *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex v) := by
      intro v
      rw [mat_mul_vecMulVec, hl_C, ← mat_mul_vecMulVec]
    rw [fdgBlochOp_def, frBlochOp_def]
    dsimp only
    rw [hMD_C, houter _, houter _]
    simp

/-! ## Characterization of $\mathbf{K}\mathbf{D} = 0$ and Theorem 4 (Appendix A) -/

/-- In the Legendre basis, $\mathbf{K}\mathbf{D} = 0$ if and only if columns $0, \dots, p - 1$
of $\mathbf{K}$ vanish identically (`paper.tex` Eq. (72)). -/
theorem legendre_mul_diffMatrix_eq_zero_iff (p : ℕ)
    (K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    K * legendreDiffMatrix p = 0 ↔
      ∀ (i j : Fin (p + 1)), j.1 < p → K i j = 0 := by
  constructor
  · intro hKD i j hj
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j.1 = m := ⟨j.1, rfl⟩
    revert j
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hj hm
      subst hm
      let r : Fin (p + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hj⟩
      have h0 : (K * legendreDiffMatrix p) i r = 0 := congr_fun (congr_fun hKD i) r
      rw [Matrix.mul_apply, Finset.sum_eq_single j] at h0
      · have hd : legendreDiffMatrix p j r = 2 * (j.1 : ℝ) + 1 := by
          simp only [legendreDiffMatrix_apply, r]
          have hlt : j.1 < j.1 + 1 := Nat.lt_succ_self j.1
          simp [hlt]
        rw [hd] at h0
        have hpos : (2 * (j.1 : ℝ) + 1) ≠ 0 := by positivity
        exact (mul_eq_zero.mp h0).resolve_right hpos
      · intro s _ hsj
        by_cases hslt : s.1 < j.1
        · rw [ih s.1 hslt s (by omega) rfl, zero_mul]
        · have hsge : j.1 + 1 ≤ s.1 := by
            have hne : s.1 ≠ j.1 := fun h => hsj (Fin.ext h)
            omega
          have hd0 : legendreDiffMatrix p s r = 0 := by
            rw [legendreDiffMatrix_apply]
            refine ite_eq_right_iff.mpr fun h => ?_
            dsimp [r] at h
            omega
          rw [hd0, mul_zero]
      · intro hj_mem
        exact absurd (Finset.mem_univ j) hj_mem
  · intro hK
    ext i r
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hslt : s.1 < p
    · rw [hK i s hslt, zero_mul]
    · have hsp : s.1 = p := by have := s.2; omega
      have hd0 : legendreDiffMatrix p s r = 0 := by
        rw [legendreDiffMatrix_apply]
        refine ite_eq_right_iff.mpr fun h => ?_
        have := r.2
        omega
      rw [hd0, mul_zero]

/-- **Degenerate Upwind ($\alpha = 0$) FR-to-FDG Expressibility (`paper.tex` line 957)**:
In the Legendre basis, for a pure-upwind flux ($\alpha = 0$) and any FR matrix $\mathbf{Q}$ with
$\mathbf{M} + \mathbf{Q}$ invertible and $((\mathbf{M} + \mathbf{Q})^{-1}\mathbf{l})_p \neq 0$,
there exists a filtering matrix $\mathbf{K}$ with $\mathbf{M} + \mathbf{K}$ invertible such that
$\mathbf{H}_{FDG}(\mathbf{K}, 0, \theta) = \mathbf{H}_{FR}(\mathbf{Q}, 0, \theta)$ for all
$\theta \in \mathbb{R}$. -/
theorem exists_fdg_of_fr_upwind (p : ℕ)
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMQ : IsUnit (legendreMassMatrix p + Q).det)
    (hwp : ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p))
      ⟨p, Nat.lt_succ_self p⟩ ≠ 0) :
    ∃ K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      IsUnit (legendreMassMatrix p + K).det ∧
      ∀ θ : ℝ,
        fdgBlochOp (legendrePolyBasis p) K 0 θ = frBlochOp (legendrePolyBasis p) Q 0 θ := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let w : Fin (p + 1) → ℝ := (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p)
  let κ : Fin (p + 1) → ℝ := fun i =>
    (legendreLeftVec p i - (2 / (2 * (i.1 : ℝ) + 1)) * w i) / w ip
  let K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    Matrix.of fun i j => if j = ip then κ i else 0
  have hKD : K * legendreDiffMatrix p = 0 := by
    rw [legendre_mul_diffMatrix_eq_zero_iff]
    intro i j hj
    have hjne : j ≠ ip := fun h => by
      have := congr_arg Fin.val h; dsimp [ip] at this; omega
    simp [K, hjne]
  have hMK_upper : (legendreMassMatrix p + K).BlockTriangular id := by
    intro i j hij
    have hjne : j ≠ ip := fun h => by
      have := congr_arg Fin.val h; dsimp [ip] at this; dsimp [id] at hij; have := i.2; omega
    have hine : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [K, legendreMassMatrix_apply, hine, hjne]
  have hMK_det_ne : (legendreMassMatrix p + K).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hMK_upper, Finset.prod_ne_zero_iff]
    intro i _
    by_cases hip : i = ip
    · subst hip
      have hwp' : w ip ≠ 0 := hwp
      have hdiag : (legendreMassMatrix p + K) ip ip = legendreLeftVec p ip / w ip := by
        simp only [Matrix.add_apply, legendreMassMatrix_apply, K, Matrix.of_apply, ite_true, κ]
        field_simp [hwp']
        ring
      rw [hdiag]
      have hlp : legendreLeftVec p ip = (-1 : ℝ) ^ p := by
        simp [legendreLeftVec_apply, ip]
      rw [hlp]
      exact div_ne_zero (pow_ne_zero p (by norm_num)) hwp
    · simp only [Matrix.add_apply, legendreMassMatrix_apply, K, Matrix.of_apply, ite_true, hip,
        ite_false, add_zero]
      have hpos : (2 * (i.1 : ℝ) + 1) ≠ 0 := by positivity
      exact div_ne_zero two_ne_zero hpos
  have hMK : IsUnit (legendreMassMatrix p + K).det := hMK_det_ne.isUnit
  have hMK_mul_w : (legendreMassMatrix p + K).mulVec w = legendreLeftVec p := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, legendreMassMatrix_apply, K,
      Matrix.of_apply]
    by_cases hip : i = ip
    · subst hip
      have hwp' : w ip ≠ 0 := hwp
      rw [Finset.sum_eq_single ip]
      · simp only [ite_true, κ]
        rw [add_mul, div_mul_cancel₀ _ hwp']
        ring
      · intro k _ hkip
        have hipk : ip ≠ k := fun h => hkip h.symm
        simp [hkip, hipk]
      · intro hip_mem
        exact absurd (Finset.mem_univ ip) hip_mem
    · have hipi : ip ≠ i := fun h => hip h.symm
      rw [Finset.sum_eq_add i ip hip]
      · simp only [ite_true, hip, ite_false, add_zero, zero_add, κ]
        rw [div_mul_cancel₀ _ hwp]
        ring
      · intro k _ hk_ne
        have hki : k ≠ i := hk_ne.1
        have hkip : k ≠ ip := hk_ne.2
        have hik : i ≠ k := fun h => hki h.symm
        simp [hik, hkip]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
      · intro hip_mem; exact absurd (Finset.mem_univ ip) hip_mem
  have hl :
      (legendreMassMatrix p + K)⁻¹.mulVec (legendreLeftVec p) =
        (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p) := by
    change (legendreMassMatrix p + K)⁻¹.mulVec (legendreLeftVec p) = w
    rw [← hMK_mul_w, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMK, Matrix.one_mulVec]
  refine ⟨K, hMK, fun θ => ?_⟩
  exact (fdg_eq_fr_blochOp_upwind_iff (legendrePolyBasis p) hMK hMQ).mpr ⟨hKD, hl⟩ θ

/-- **Sharp Upwind ($\alpha = 0$) FR-to-FDG Equivalence (`paper.tex` line 957)**:
In the Legendre basis, an FR scheme with $\mathbf{M} + \mathbf{Q}$ invertible can be expressed in
FDG form for a pure-upwind flux ($\alpha = 0$) if and only if
$((\mathbf{M} + \mathbf{Q})^{-1}\mathbf{l})_p \neq 0$. -/
theorem exists_fdg_of_fr_upwind_iff (p : ℕ)
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMQ : IsUnit (legendreMassMatrix p + Q).det) :
    (∃ K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      IsUnit (legendreMassMatrix p + K).det ∧
      ∀ θ : ℝ,
        fdgBlochOp (legendrePolyBasis p) K 0 θ = frBlochOp (legendrePolyBasis p) Q 0 θ) ↔
      ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p))
        ⟨p, Nat.lt_succ_self p⟩ ≠ 0 := by
  constructor
  · rintro ⟨K, hMK, hθ⟩ hwp
    obtain ⟨hKD, hl⟩ := (fdg_eq_fr_blochOp_upwind_iff (legendrePolyBasis p) hMK hMQ).mp hθ
    change K * legendreDiffMatrix p = 0 at hKD
    change (legendreMassMatrix p + K)⁻¹.mulVec (legendreLeftVec p) =
      (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p) at hl
    let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
    let w : Fin (p + 1) → ℝ := (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p)
    have hMKw : (legendreMassMatrix p + K).mulVec w = legendreLeftVec p := by
      dsimp [w]
      rw [← hl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mulVec]
    have hp_eq := congr_fun hMKw ip
    have hcol := (legendre_mul_diffMatrix_eq_zero_iff p K).mp hKD
    have hsum : (legendreMassMatrix p + K).mulVec w ip =
        (legendreMassMatrix p + K) ip ip * w ip := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ip]
      · intro j _ hj
        have hjlt : j.1 < p := by
          have hne : j.1 ≠ p := fun h => hj (Fin.ext h)
          have := j.2; omega
        have hipj : ip ≠ j := fun h => hj h.symm
        simp [Matrix.add_apply, legendreMassMatrix_apply, hipj, hcol ip j hjlt]
      · intro hmem; exact absurd (Finset.mem_univ ip) hmem
    rw [hsum, show w ip = 0 from hwp, mul_zero, legendreLeftVec_apply] at hp_eq
    exact pow_ne_zero p (by norm_num) hp_eq.symm
  · exact exists_fdg_of_fr_upwind p hMQ

/-- **Counterexample to the Unguarded Pure-Upwind Remark (`paper.tex` line 957)**:
For $p = 2$, taking $\mathbf{Q} = \mathrm{diag}(0, \tfrac{1}{3}, \tfrac{8}{5}) - E_{1,2} - E_{2,1}$
gives a conservative, symmetric, linearly stable ($\mathbf{M} + \mathbf{Q} \succ 0$) FR matrix
satisfying $((\mathbf{M} + \mathbf{Q})^{-1}\mathbf{l})_2 = 0$, for which no FDG matrix $\mathbf{K}$
matches $\mathbf{H}_{FR}(\mathbf{Q}, 0, \theta)$. -/
theorem fr_upwind_not_fdg_counterexample_p2 :
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      !![0, 0, 0; 0, 1 / 3, -1; 0, -1, 8 / 5]
    (∀ j, Q 0 j = 0) ∧
      (∀ i, Q i 0 = 0) ∧
      Q.IsSymm ∧
      (legendreMassMatrix 2 + Q).PosDef ∧
      ¬ ∃ K : Matrix (Fin 3) (Fin 3) ℝ,
        IsUnit (legendreMassMatrix 2 + K).det ∧
        ∀ θ : ℝ,
          fdgBlochOp (legendrePolyBasis 2) K 0 θ =
            frBlochOp (legendrePolyBasis 2) Q 0 θ := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, 0, 0; 0, 1 / 3, -1; 0, -1, 8 / 5]
  have hMQ_eq : legendreMassMatrix 2 + Q = !![2, 0, 0; 0, 1, -1; 0, -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, legendreMassMatrix_apply] <;> norm_num
  have hSymm : Q.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hPos : (legendreMassMatrix 2 + Q).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [hMQ_eq]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · have hq : star v ⬝ᵥ (legendreMassMatrix 2 + Q).mulVec v =
          2 * (v 0) ^ 2 + (v 1 - v 2) ^ 2 + (v 2) ^ 2 := by
        rw [hMQ_eq]
        have h0 : (!![2, 0, 0; 0, 1, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℝ).mulVec v 0 =
            2 * v 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h1 : (!![2, 0, 0; 0, 1, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℝ).mulVec v 1 =
            v 1 - v 2 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        have h2 : (!![2, 0, 0; 0, 1, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℝ).mulVec v 2 =
            -v 1 + 2 * v 2 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        simp only [dotProduct, star_trivial]
        rw [Fin.sum_univ_three]
        change v 0 * _ + v 1 * _ + v 2 * _ = _
        rw [h0, h1, h2]; ring
      rw [hq]
      by_contra hle
      push Not at hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
      have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
      have hv12 : v 1 - v 2 = 0 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
      apply hv; ext i
      fin_cases i <;> first | exact hv0 | exact hv2 | exact show v 1 = 0 by linarith
  refine ⟨fun j => by fin_cases j <;> simp, fun i => by fin_cases i <;> simp,
    hSymm, hPos, ?_⟩
  have hMQ_unit : IsUnit (legendreMassMatrix 2 + Q).det := hPos.det_pos.ne'.isUnit
  rw [exists_fdg_of_fr_upwind_iff 2 hMQ_unit, not_not]
  let w : Fin 3 → ℝ := ![1 / 2, -1, 0]
  have hmul : (legendreMassMatrix 2 + Q).mulVec w = legendreLeftVec 2 := by
    rw [hMQ_eq]
    ext i; fin_cases i <;> simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      legendreLeftVec_apply]
  have hinv : (legendreMassMatrix 2 + Q)⁻¹.mulVec (legendreLeftVec 2) = w := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMQ_unit, Matrix.one_mulVec]
  rw [hinv]
  simp [w]

/-- **Theorem 4 Part 1**: Every symmetric FDG filtering matrix $\mathbf{K} = \mathbf{K}^T$
satisfying $\mathbf{K}\mathbf{D} = 0$ in the Legendre basis is an ESFR filtering matrix
$\mathbf{K} = \frac{c_p}{2} (\mathbf{D}^p)^T \mathbf{M} \mathbf{D}^p$. -/
theorem theorem4_symm_fdg_eq_esfr (p : ℕ)
    {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hKD : K * legendreDiffMatrix p = 0)
    (hSymm : K.IsSymm) :
    ∃ c_p : ℝ,
      K = (c_p / 2) •
        ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let c_p : ℝ := K ip ip / (legendreLeadDerivConst p) ^ 2
  refine ⟨c_p, ?_⟩
  have hcol := (legendre_mul_diffMatrix_eq_zero_iff p K).mp hKD
  rw [transpose_diffPow_p_mul_mass_mul_diffPow_p p]
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    by_cases hip : i.1 = p
    · have hi_eq : i = ip := Fin.ext hip
      subst hi_eq
      simp only [hip, ite_true, c_p]
      have hkc : legendreLeadDerivConst p ≠ 0 := (legendreLeadDerivConst_pos p).ne'
      have hk_ne : (legendreLeadDerivConst p) ^ 2 ≠ 0 := pow_ne_zero 2 hkc
      have hdiv : K ip ip / (legendreLeadDerivConst p) ^ 2 / 2 *
          (2 * (legendreLeadDerivConst p) ^ 2) = K ip ip := by
        field_simp [hk_ne]
      exact hdiv.symm
    · have hilt : i.1 < p := by have := i.2; omega
      rw [hcol i i hilt]
      simp [hip]
  · simp only [hij, ite_false]
    by_cases hjlt : j.1 < p
    · rw [hcol i j hjlt, mul_zero]
    · have hjp : j.1 = p := by have := j.2; omega
      have hilt : i.1 < p := by
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        have := i.2; omega
      rw [← hSymm.apply i j, hcol j i hilt, mul_zero]

private lemma legendreMassAdd_mulVec_of_mul_diffMatrix_eq_zero {p : ℕ}
    {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hKD : K * legendreDiffMatrix p = 0) (v : Fin (p + 1) → ℝ) (r : Fin (p + 1)) :
    (legendreMassMatrix p + K).mulVec v r =
      (2 / (2 * (r.1 : ℝ) + 1)) * v r +
        K r ⟨p, Nat.lt_succ_self p⟩ * v ⟨p, Nat.lt_succ_self p⟩ := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  have hcol := (legendre_mul_diffMatrix_eq_zero_iff p K).mp hKD
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, legendreMassMatrix_apply]
  by_cases hrp : r.1 = p
  · have hrip : r = ip := Fin.ext hrp
    subst hrip
    rw [Finset.sum_eq_single ip]
    · simp only [ite_true, ip]; ring
    · intro s _ hsip
      have hslt : s.1 < p := by have hne : s.1 ≠ p := fun h => hsip (Fin.ext h); have := s.2; omega
      simp [Ne.symm hsip, hcol ip s hslt]
    · intro hmem; exact absurd (Finset.mem_univ ip) hmem
  · have hne : r ≠ ip := fun h => hrp (congr_arg Fin.val h)
    have hrlt : r.1 < p := by have := r.2; omega
    rw [Finset.sum_eq_add r ip hne]
    · simp [hne, hcol r r hrlt, ip]
    · intro s _ hs_ne
      have hslt : s.1 < p := by
        have hsne : s.1 ≠ p := fun h => hs_ne.2 (Fin.ext h); have := s.2; omega
      simp [Ne.symm hs_ne.1, hcol r s hslt]
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
    · intro hmem; exact absurd (Finset.mem_univ ip) hmem

/-- **Theorem 4 Part 2 (Sharp Parity Refinement)**: Under the Lemma 1 equivalence conditions
and parity commutation $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$ in the Legendre basis,
every entry $\mathbf{K}_{ip}$ with $i$ of opposite parity to $p$ ($i \not\equiv p \pmod 2$)
vanishes. -/
theorem theorem4_parity_comm_refinement (p : ℕ)
    {K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (legendreMassMatrix p + K).det)
    (hMQ : IsUnit (legendreMassMatrix p + Q).det)
    (hKD : K * legendreDiffMatrix p = 0)
    (hr : (legendreMassMatrix p + K)⁻¹.mulVec (legendreRightVec p) =
      (legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p))
    (hl : (legendreMassMatrix p + K)⁻¹.mulVec (legendreLeftVec p) =
      (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p))
    (hJQ : legendreParityMat p * Q = Q * legendreParityMat p) :
    ∀ i : Fin (p + 1), i.1 < p → (i.1 % 2 ≠ p % 2) →
      K i ⟨p, Nat.lt_succ_self p⟩ = 0 := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  have hInvComm := legendreParityMat_mul_massAdd_inv hJQ hMQ
  let w : Fin (p + 1) → ℝ := (legendreMassMatrix p + K)⁻¹.mulVec (legendreRightVec p)
  have hMKw_r : (legendreMassMatrix p + K).mulVec w = legendreRightVec p := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mulVec]
  have hJw_eq : (legendreParityMat p).mulVec w =
      (legendreMassMatrix p + K)⁻¹.mulVec (legendreLeftVec p) := by
    calc (legendreParityMat p).mulVec w
        = (legendreParityMat p).mulVec
            ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p)) := by rw [← hr]
      _ = (legendreMassMatrix p + Q)⁻¹.mulVec
            ((legendreParityMat p).mulVec (legendreRightVec p)) := by
            rw [Matrix.mulVec_mulVec, hInvComm, ← Matrix.mulVec_mulVec]
      _ = (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p) := by
            rw [← legendreLeftVec_eq_parity_mulVec_right]
      _ = (legendreMassMatrix p + K)⁻¹.mulVec (legendreLeftVec p) := hl.symm
  have hMKJw_l : (legendreMassMatrix p + K).mulVec ((legendreParityMat p).mulVec w) =
      legendreLeftVec p := by
    rw [hJw_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mulVec]
  have hJmul : ∀ v : Fin (p + 1) → ℝ, ∀ r : Fin (p + 1),
      (legendreParityMat p).mulVec v r = (-1 : ℝ) ^ r.1 * v r := fun v r => by
    simp [Matrix.mulVec, dotProduct, legendreParityMat_apply]
  have hwp_ne : w ip ≠ 0 := by
    have hp_eq := congr_fun hMKw_r ip
    rw [legendreMassAdd_mulVec_of_mul_diffMatrix_eq_zero hKD w ip] at hp_eq
    simp only [legendreRightVec_apply] at hp_eq
    intro h0
    have h0' : w ⟨p, Nat.lt_succ_self p⟩ = 0 := h0
    rw [h0', mul_zero, mul_zero, add_zero] at hp_eq
    norm_num at hp_eq
  intro i hilt hpar_ne
  have hri : (2 / (2 * (i.1 : ℝ) + 1)) * w i + K i ip * w ip = 1 := by
    have hi := congr_fun hMKw_r i
    rw [legendreMassAdd_mulVec_of_mul_diffMatrix_eq_zero hKD w i] at hi
    simpa [legendreRightVec_apply, ip] using hi
  have hli : (2 / (2 * (i.1 : ℝ) + 1)) * ((-1 : ℝ) ^ i.1 * w i) +
      K i ip * ((-1 : ℝ) ^ p * w ip) = (-1 : ℝ) ^ i.1 := by
    have hi := congr_fun hMKJw_l i
    rw [legendreMassAdd_mulVec_of_mul_diffMatrix_eq_zero hKD _ i] at hi
    simpa [hJmul w i, hJmul w ip, legendreLeftVec_apply, ip] using hi
  have hprod : ((-1 : ℝ) ^ p - (-1 : ℝ) ^ i.1) * (K i ip * w ip) = 0 := by
    have hc := congr_arg₂ (· - (-1 : ℝ) ^ i.1 * ·) hli hri
    linear_combination hc
  have hsign_ne : (-1 : ℝ) ^ p - (-1 : ℝ) ^ i.1 ≠ 0 := by
    rcases Nat.even_or_odd p with hp_ev | hp_od <;> rcases Nat.even_or_odd i.1 with hi_ev | hi_od
    · rw [Nat.even_iff] at hp_ev hi_ev; omega
    · rw [hp_ev.neg_one_pow, hi_od.neg_one_pow]; norm_num
    · rw [hp_od.neg_one_pow, hi_ev.neg_one_pow]; norm_num
    · rw [Nat.odd_iff] at hp_od hi_od; omega
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hsign_ne)).resolve_right hwp_ne

/-- Under Lemma 1 and FR conservativeness $(\hat{\mathbf{e}}^0)^T \mathbf{Q} = 0$ for $p \ge 1$,
row $0$ entry $\mathbf{K}_{0p}$ also vanishes because $((\mathbf{M}+\mathbf{Q})^{-1}\mathbf{r})_0 =
\tfrac{1}{2}$. -/
theorem theorem4_parity_comm_row_zero_of_conservative {p : ℕ} (_hp : 1 ≤ p)
    {K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (legendreMassMatrix p + K).det)
    (hMQ : IsUnit (legendreMassMatrix p + Q).det)
    (hKD : K * legendreDiffMatrix p = 0)
    (hr : (legendreMassMatrix p + K)⁻¹.mulVec (legendreRightVec p) =
      (legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p))
    (hQ_left : ∀ j, Q 0 j = 0) :
    K 0 ⟨p, Nat.lt_succ_self p⟩ = 0 := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let w : Fin (p + 1) → ℝ := (legendreMassMatrix p + K)⁻¹.mulVec (legendreRightVec p)
  have hMKw_r : (legendreMassMatrix p + K).mulVec w = legendreRightVec p := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mulVec]
  have hwp_ne : w ip ≠ 0 := by
    have hp_eq := congr_fun hMKw_r ip
    rw [legendreMassAdd_mulVec_of_mul_diffMatrix_eq_zero hKD w ip] at hp_eq
    simp only [legendreRightVec_apply] at hp_eq
    intro h0
    have h0' : w ⟨p, Nat.lt_succ_self p⟩ = 0 := h0
    rw [h0', mul_zero, mul_zero, add_zero] at hp_eq
    norm_num at hp_eq
  have hw0 : w 0 = 1 / 2 := by
    dsimp [w]; rw [hr]; simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun j _ => by
      rw [inv_legendreMassMatrix_add_row_zero hMQ hQ_left j, legendreRightVec_apply]]
    simp
  have h0_eq := congr_fun hMKw_r 0
  rw [legendreMassAdd_mulVec_of_mul_diffMatrix_eq_zero hKD w 0] at h0_eq
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, div_one,
    legendreRightVec_apply, hw0] at h0_eq
  have hkw : K 0 ip * w ip = 0 := by dsimp [ip]; linarith
  exact (mul_eq_zero.mp hkw).resolve_right hwp_ne

/-- At $p = 2$, Theorem 4 Part 2 **does** hold once the standing FR conservation condition
$(\hat{\mathbf{e}}^0)^T \mathbf{Q} = 0$ is included. -/
theorem theorem4_parity_comm_p2_of_conservative
    {K Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hMK : IsUnit (legendreMassMatrix 2 + K).det)
    (hMQ : IsUnit (legendreMassMatrix 2 + Q).det)
    (hKD : K * legendreDiffMatrix 2 = 0)
    (hr : (legendreMassMatrix 2 + K)⁻¹.mulVec (legendreRightVec 2) =
      (legendreMassMatrix 2 + Q)⁻¹.mulVec (legendreRightVec 2))
    (hl : (legendreMassMatrix 2 + K)⁻¹.mulVec (legendreLeftVec 2) =
      (legendreMassMatrix 2 + Q)⁻¹.mulVec (legendreLeftVec 2))
    (hJQ : legendreParityMat 2 * Q = Q * legendreParityMat 2)
    (hQ_left : ∀ j, Q 0 j = 0) :
    ∃ c_2 : ℝ,
      K = (c_2 / 2) •
        ((legendreDiffMatrix 2 ^ 2)ᵀ * legendreMassMatrix 2 * legendreDiffMatrix 2 ^ 2) := by
  have h02 := theorem4_parity_comm_row_zero_of_conservative
    (by decide : 1 ≤ 2) hMK hMQ hKD hr hQ_left
  have h12 := theorem4_parity_comm_refinement 2 hMK hMQ hKD hr hl hJQ ⟨1, by decide⟩ (by decide)
    (by decide)
  have hcol := (legendre_mul_diffMatrix_eq_zero_iff 2 K).mp hKD
  refine ⟨K ⟨2, by decide⟩ ⟨2, by decide⟩ / (legendreLeadDerivConst 2) ^ 2, ?_⟩
  rw [transpose_diffPow_p_mul_mass_mul_diffPow_p 2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  · exact (hcol _ _ (by decide)).trans (by simp)
  · exact (hcol _ _ (by decide)).trans (by simp)
  · simpa using h02
  · exact (hcol _ _ (by decide)).trans (by simp)
  · exact (hcol _ _ (by decide)).trans (by simp)
  · simpa using h12
  · exact (hcol _ _ (by decide)).trans (by simp)
  · exact (hcol _ _ (by decide)).trans (by simp)
  · simp only [ite_true]
    have hne : legendreLeadDerivConst 2 ≠ 0 := (legendreLeadDerivConst_pos 2).ne'
    field_simp

/-- **Explicit $p = 2$ Algebraic Counterexample to Theorem 4 Part 2**:
Without the standing FR conservation condition, taking $\mathbf{K} = \mathbf{Q} = E_{0, 2}$ at
$p = 2$ satisfies Lemma 1 and $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$ (since
$0 \equiv 2 \pmod 2$), yet $\mathbf{K}$ is not an ESFR matrix. -/
theorem theorem4_parity_comm_counterexample_p2 :
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => if i.1 = 0 ∧ j.1 = 2 then 1 else 0
    IsUnit (legendreMassMatrix 2 + K).det ∧
      K * legendreDiffMatrix 2 = 0 ∧
      legendreParityMat 2 * K = K * legendreParityMat 2 ∧
      ∀ c_2 : ℝ,
        K ≠ (c_2 / 2) •
          ((legendreDiffMatrix 2 ^ 2)ᵀ * legendreMassMatrix 2 * legendreDiffMatrix 2 ^ 2) := by
  let K : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => if i.1 = 0 ∧ j.1 = 2 then 1 else 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htri : (legendreMassMatrix 2 + K).BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [K, legendreMassMatrix_apply]
    have hdet : (legendreMassMatrix 2 + K).det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_three]
      simp [K, legendreMassMatrix_apply]; norm_num
    exact hdet.isUnit
  · rw [legendre_mul_diffMatrix_eq_zero_iff]; intro i j hj; fin_cases j <;> simp at hj ⊢
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, legendreParityMat_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  · intro c_2 heq
    rw [transpose_diffPow_p_mul_mass_mul_diffPow_p 2] at heq
    have h02 := congr_fun (congr_fun heq ⟨0, by omega⟩) ⟨2, by omega⟩
    simp at h02

/-- **Sharp Conservative, Symmetric, Positive-Definite $p = 3$ Counterexample to Theorem 4 Part 2**:
For $p = 3$, taking $\mathbf{Q} = \mathrm{diag}(0, \tfrac{1}{3}, 0, 0)$ and
$\mathbf{K} = \tfrac{2}{21} E_{1, 3}$ satisfies **all** standing FR hypotheses (Theorem 3
conservativeness, $\int_{-1}^1 g_R' = 1$, $\int_{-1}^1 g_L' = -1$, symmetry $\mathbf{Q}^T =
\mathbf{Q}$, positive definiteness $\mathbf{M} + \mathbf{Q} \succ 0$, parity commutation
$\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$) and Lemma 1 ($\mathbf{H}_{FDG}(\mathbf{K},
\alpha, \theta) = \mathbf{H}_{FR}(\mathbf{Q}, \alpha, \theta)$ for all $\alpha, \theta$), yet
$\mathbf{K}$ is not an ESFR matrix. -/
theorem theorem4_parity_comm_counterexample_p3 :
    let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 1 / 3, 0, 0]
    let K : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j => if i.1 = 1 ∧ j.1 = 3 then 2 / 21 else 0
    (∀ j, Q 0 j = 0) ∧ (∀ i, Q i 0 = 0) ∧ Q.IsSymm ∧ (legendreMassMatrix 3 + Q).PosDef ∧
      legendreParityMat 3 * Q = Q * legendreParityMat 3 ∧
      (∫ ξ in (-1 : ℝ)..1, corrRightDeriv (legendrePolyBasis 3) Q ξ = 1) ∧
      (∫ ξ in (-1 : ℝ)..1, corrLeftDeriv (legendrePolyBasis 3) Q ξ = -1) ∧
      IsUnit (legendreMassMatrix 3 + K).det ∧ K * legendreDiffMatrix 3 = 0 ∧
      (∀ α θ : ℝ, fdgBlochOp (legendrePolyBasis 3) K α θ =
        frBlochOp (legendrePolyBasis 3) Q α θ) ∧
      ∀ c_3 : ℝ, K ≠ (c_3 / 2) •
        ((legendreDiffMatrix 3 ^ 3)ᵀ * legendreMassMatrix 3 * legendreDiffMatrix 3 ^ 3) := by
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 1 / 3, 0, 0]
  let K : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j => if i.1 = 1 ∧ j.1 = 3 then 2 / 21 else 0
  have hQ_pos : (legendreMassMatrix 3 + Q).PosDef := by
    have hdiag : legendreMassMatrix 3 + Q = Matrix.diagonal ![2, 1, 2 / 5, 2 / 7] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, legendreMassMatrix_apply] <;> norm_num
    rw [hdiag, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.diagonal_transpose _, fun {v} hv => ?_⟩
    have hq : star v ⬝ᵥ (Matrix.diagonal ![2, 1, 2 / 5, 2 / 7]).mulVec v =
        2 * (v 0) ^ 2 + (v 1) ^ 2 + (2 / 5) * (v 2) ^ 2 + (2 / 7) * (v 3) ^ 2 := by
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]; ring
    rw [hq]
    by_contra hle; push Not at hle
    have hnn := fun i : Fin 4 => sq_nonneg (v i)
    have hv0 : v 0 = 0 := by nlinarith [hnn 0, hnn 1, hnn 2, hnn 3]
    have hv1 : v 1 = 0 := by nlinarith [hnn 0, hnn 1, hnn 2, hnn 3]
    have hv2 : v 2 = 0 := by nlinarith [hnn 0, hnn 1, hnn 2, hnn 3]
    have hv3 : v 3 = 0 := by nlinarith [hnn 0, hnn 1, hnn 2, hnn 3]
    apply hv; ext i; fin_cases i <;> assumption
  have hMQ : IsUnit (legendreMassMatrix 3 + Q).det := hQ_pos.det_pos.ne'.isUnit
  have hMK : IsUnit (legendreMassMatrix 3 + K).det := by
    have htri : (legendreMassMatrix 3 + K).BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [K, legendreMassMatrix_apply]
    have hdet : (legendreMassMatrix 3 + K).det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
      simp [K, legendreMassMatrix_apply]; norm_num
    exact hdet.isUnit
  have hKD : K * legendreDiffMatrix 3 = 0 := by
    rw [legendre_mul_diffMatrix_eq_zero_iff]; intro i j hj; fin_cases j <;> simp [K] at hj ⊢
  have hQ0l : ∀ j, Q 0 j = 0 := fun j => by fin_cases j <;> simp [Q]
  have hQ0r : ∀ i, Q i 0 = 0 := fun i => by fin_cases i <;> simp [Q]
  have hr : (legendreMassMatrix 3 + K)⁻¹.mulVec (legendreRightVec 3) =
      (legendreMassMatrix 3 + Q)⁻¹.mulVec (legendreRightVec 3) := by
    let w : Fin 4 → ℝ := ![1 / 2, 1, 5 / 2, 7 / 2]
    have hwK : (legendreMassMatrix 3 + K).mulVec w = legendreRightVec 3 := by
      ext i; fin_cases i <;> simp [w, K, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        legendreMassMatrix_apply, legendreRightVec_apply] <;> norm_num
    have hwQ : (legendreMassMatrix 3 + Q).mulVec w = legendreRightVec 3 := by
      ext i; fin_cases i <;> simp [w, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        legendreMassMatrix_apply, legendreRightVec_apply] <;> norm_num
    conv_lhs => rw [← hwK]
    conv_rhs => rw [← hwQ]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMK, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMQ, Matrix.one_mulVec]
  have hl : (legendreMassMatrix 3 + K)⁻¹.mulVec (legendreLeftVec 3) =
      (legendreMassMatrix 3 + Q)⁻¹.mulVec (legendreLeftVec 3) := by
    let w : Fin 4 → ℝ := ![1 / 2, -1, 5 / 2, -7 / 2]
    have hwK : (legendreMassMatrix 3 + K).mulVec w = legendreLeftVec 3 := by
      ext i; fin_cases i <;> simp [w, K, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        legendreMassMatrix_apply, legendreLeftVec_apply] <;> norm_num
    have hwQ : (legendreMassMatrix 3 + Q).mulVec w = legendreLeftVec 3 := by
      ext i; fin_cases i <;> simp [w, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        legendreMassMatrix_apply, legendreLeftVec_apply] <;> norm_num
    conv_lhs => rw [← hwK]
    conv_rhs => rw [← hwQ]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMK, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMQ, Matrix.one_mulVec]
  refine ⟨hQ0l, hQ0r, Matrix.isSymm_diagonal _, hQ_pos, ?_,
    integral_corrRightDeriv_eq_one hMQ hQ0l hQ0r, integral_corrLeftDeriv_eq_neg_one hMQ hQ0l hQ0r,
    hMK, hKD, fun α θ => fdg_eq_fr_blochOp_of_conds (legendrePolyBasis 3) hMK hMQ hKD hr hl α θ,
    fun c_3 heq => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [legendreParityMat_apply]
  · rw [transpose_diffPow_p_mul_mass_mul_diffPow_p 3] at heq
    have h13 := congr_fun (congr_fun heq ⟨1, by omega⟩) ⟨3, by omega⟩
    simp at h13

/-! ## Section 3.4 Intersection Theorem: EESFR $\cap$ SSDG = ESFR -/

/-- Any general SSDG scheme expressible in FR form ($\mathbf{K}_{SSDG}\mathbf{D} = 0$) is a
classical ESFR scheme. -/
theorem ssdg_eq_esfr_of_mul_diffMatrix_eq_zero (p : ℕ) (c : Fin p → ℝ)
    (hKD : ssdgFilterMatrix p c * legendreDiffMatrix p = 0) :
    ∃ c_p : ℝ,
      ssdgFilterMatrix p c = (c_p / 2) •
        ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) :=
  theorem4_symm_fdg_eq_esfr p hKD (ssdgFilterMatrix_isSymm p c)

private theorem symm_skew_inter_ssdg_eq_esfr (p : ℕ)
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} {c : Fin p → ℝ}
    (hQ_symm : Q.IsSymm)
    (hQ_skew : Q * legendreDiffMatrix p + (legendreDiffMatrix p)ᵀ * Qᵀ = 0)
    (hMQ : IsUnit (legendreMassMatrix p + Q).det)
    (hMK : IsUnit (legendreMassMatrix p + ssdgFilterMatrix p c).det)
    {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2)
    (hEq : ∀ θ : ℝ,
      fdgBlochOp (legendrePolyBasis p) (ssdgFilterMatrix p c) α θ =
        frBlochOp (legendrePolyBasis p) Q α θ) :
    ∃ c_p : ℝ,
      ssdgFilterMatrix p c = (c_p / 2) •
        ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) ∧
      Q = (c_p / 2) •
        ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) := by
  obtain ⟨hKD, hr, _⟩ := (fdg_eq_fr_blochOp_iff (legendrePolyBasis p) hMK hMQ hα0 hα2).mp hEq
  change ssdgFilterMatrix p c * legendreDiffMatrix p = 0 at hKD
  obtain ⟨c_p, hK_esfr⟩ := ssdg_eq_esfr_of_mul_diffMatrix_eq_zero p c hKD
  let K := ssdgFilterMatrix p c
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let w : Fin (p + 1) → ℝ := (legendreMassMatrix p + K)⁻¹.mulVec (legendreRightVec p)
  have hMKw : (legendreMassMatrix p + K).mulVec w = legendreRightVec p := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mulVec]
  have hMQw : (legendreMassMatrix p + Q).mulVec w = legendreRightVec p := by
    have hwQ : w = (legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p) := hr
    rw [hwQ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMQ, Matrix.one_mulVec]
  have hΔw : (Q - K).mulVec w = 0 := by
    have hdiff : (legendreMassMatrix p + Q).mulVec w - (legendreMassMatrix p + K).mulVec w = 0 := by
      rw [hMQw, hMKw, sub_self]
    rw [Matrix.add_mulVec, Matrix.add_mulVec] at hdiff
    ext i; have hi := congr_fun hdiff i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith
  have hK_symm : K.IsSymm := ssdgFilterMatrix_isSymm p c
  have hΔ_symm : (Q - K).IsSymm := by
    ext i j; simp only [Matrix.transpose_sub, Matrix.sub_apply, hQ_symm.eq, hK_symm.eq]
  have hK_skew : K * legendreDiffMatrix p + (legendreDiffMatrix p)ᵀ * Kᵀ = 0 := by
    change K * legendreDiffMatrix p = 0 at hKD
    rw [hKD, zero_add, ← Matrix.transpose_mul, hKD, Matrix.transpose_zero]
  have hΔ_skew : (Q - K) * legendreDiffMatrix p + (legendreDiffMatrix p)ᵀ * (Q - K)ᵀ = 0 := by
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
    ext i j
    have h1 := congr_fun (congr_fun hQ_skew i) j
    have h2 := congr_fun (congr_fun hK_skew i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2 ⊢; linarith
  have hwp : w ip ≠ 0 := by
    have hK_diag : K = Matrix.diagonal fun i : Fin (p + 1) =>
        if i.1 = p then (legendreLeadDerivConst p) ^ 2 * c_p else 0 := by
      rw [show K = ssdgFilterMatrix p c from rfl, hK_esfr,
        transpose_diffPow_p_mul_mass_mul_diffPow_p p]
      ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> ring
    have hp_eq := congr_fun hMKw ip
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, legendreMassMatrix_apply, hK_diag,
      Matrix.diagonal_apply, legendreRightVec_apply] at hp_eq
    rw [Finset.sum_eq_single ip] at hp_eq
    · simp only [ite_true, ip] at hp_eq
      intro h0; rw [h0, mul_zero] at hp_eq; norm_num at hp_eq
    · intro s _ hs0; have hip_s : ip ≠ s := fun h => hs0 h.symm; simp [hip_s]
    · intro hmem; exact absurd (Finset.mem_univ ip) hmem
  have hΔ0 : Q - K = 0 := eq_zero_of_symm_skew_mulVec_eq_zero p hΔ_symm hΔ_skew hΔw hwp
  refine ⟨c_p, hK_esfr, ?_⟩; rw [sub_eq_zero.mp hΔ0, ← hK_esfr]

/-- **Section 3.4 General Intersection Theorem (`paper.tex` lines 465–481)**:
For any polynomial degree $p$ and any non-upwind, non-downwind flux ($\alpha \notin \{0, 2\}$),
if a general EESFR scheme `IsGeneralEESFR p Q` and a general SSDG scheme $\mathbf{K}_{SSDG}(c)$
produce the same Bloch operator (with $\mathbf{M} + \mathbf{K}_{SSDG}$ invertible), then both
collapse to the exact same classical ESFR scheme
$\frac{c_p}{2}(\mathbf{D}^p)^T\mathbf{M}\mathbf{D}^p$. -/
theorem general_eesfr_inter_ssdg_eq_esfr (p : ℕ)
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} {c : Fin p → ℝ}
    (hQ : IsGeneralEESFR p Q)
    (hMK : IsUnit (legendreMassMatrix p + ssdgFilterMatrix p c).det)
    {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2)
    (hEq : ∀ θ : ℝ,
      fdgBlochOp (legendrePolyBasis p) (ssdgFilterMatrix p c) α θ =
        frBlochOp (legendrePolyBasis p) Q α θ) :
    ∃ c_p : ℝ,
      ssdgFilterMatrix p c = (c_p / 2) •
        ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) ∧
      Q = (c_p / 2) •
        ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) := by
  rw [IsGeneralEESFR_def] at hQ
  exact symm_skew_inter_ssdg_eq_esfr p hQ.2.2.1 hQ.2.2.2.1
    hQ.2.2.2.2.1.det_pos.ne'.isUnit hMK hα0 hα2 hEq

/-- Reverse inclusion of Section 3.4 (`paper.tex` lines 465–481): for $p \ge 1$ and any
$c_p > c_{ESFR}^-$, the classical ESFR matrix lies in both `IsGeneralEESFR p` and the general
SSDG family `ssdgFilterMatrix p`. -/
theorem esfr_mem_general_eesfr_and_ssdg {p : ℕ} (hp : 1 ≤ p) {c_p : ℝ}
    (hc : esfrMinus p < c_p) :
    IsGeneralEESFR p (esfrFilterMatrix p c_p) ∧
      ∃ c : Fin p → ℝ, esfrFilterMatrix p c_p = ssdgFilterMatrix p c := by
  rw [IsGeneralEESFR_def]
  refine ⟨⟨(esfr_conservative hp c_p).1, (esfr_conservative hp c_p).2,
    esfrFilterMatrix_isSymm p c_p, ?_, (esfr_posDef_iff p c_p).mpr hc, ?_⟩, ?_⟩
  · have hKD := esfrFilterMatrix_mul_derivMatrix_eq_zero p c_p
    rw [hKD, zero_add, ← Matrix.transpose_mul, hKD, Matrix.transpose_zero]
  · ext i j
    simp only [Matrix.mul_apply, legendreParityMat_apply, esfrFilterMatrix_apply]
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [Ne.symm hki])
        (fun h => absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single j (fun k _ hkj => by simp [hkj])
        (fun h => absurd (Finset.mem_univ j) h)]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; split_ifs <;> ring
    · simp [hij]
  · refine ⟨fun k => if k.1 = p - 1 then c_p else 0, ?_⟩
    rw [ssdgFilterMatrix_def, esfrFilterMatrix_def]
    let kp : Fin p := ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
    rw [Finset.sum_eq_single kp]
    · have hkp : kp.1 + 1 = p := by dsimp [kp]; omega
      simp only [kp, ite_true, hkp]; rw [smul_smul]; ring_nf
    · intro k _ hkne; have hk_ne : k.1 ≠ p - 1 := fun h => hkne (Fin.ext h); simp [hk_ne]
    · intro hmem; exact absurd (Finset.mem_univ kp) hmem

/-- **Section 3.4 Intersection Theorem (`paper.tex` lines 465–481)**:
For $p \ge 2$ and any non-upwind, non-downwind numerical flux ($\alpha \notin \{0, 2\}$), if a
two-parameter EESFR scheme $\mathbf{Q}_{EESFR}(q_0, q_1)$ and a general SSDG scheme
$\mathbf{K}_{SSDG}(c)$ produce the same Bloch operator (with $\mathbf{M} + \mathbf{K}_{SSDG}$
and $\mathbf{M} + \mathbf{Q}_{EESFR}$ invertible), then both collapse to the exact same
classical ESFR scheme: $q_1 = 0$ and $q_0 = k_p^2 c_p$ for a common ESFR parameter $c_p$. -/
theorem eesfr_inter_ssdg_eq_esfr {p : ℕ} (hp : 2 ≤ p)
    {q₀ q₁ : ℝ} {c : Fin p → ℝ}
    (hMK : IsUnit (legendreMassMatrix p + ssdgFilterMatrix p c).det)
    (hMQ : IsUnit (legendreMassMatrix p + eesfrMatrix p q₀ q₁).det)
    {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2)
    (hEq : ∀ θ : ℝ,
      fdgBlochOp (legendrePolyBasis p) (ssdgFilterMatrix p c) α θ =
        frBlochOp (legendrePolyBasis p) (eesfrMatrix p q₀ q₁) α θ) :
    q₁ = 0 ∧
      ∃ c_p : ℝ,
        q₀ = (legendreLeadDerivConst p) ^ 2 * c_p ∧
        ssdgFilterMatrix p c = (c_p / 2) •
          ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) ∧
        eesfrMatrix p q₀ q₁ = (c_p / 2) •
          ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) := by
  obtain ⟨c_p, hK_esfr, hQ_esfr⟩ := symm_skew_inter_ssdg_eq_esfr p
    (eesfrMatrix_isSymm p q₀ q₁) (eesfrMatrix_mul_diffMatrix_skew hp q₀ q₁) hMQ hMK hα0 hα2 hEq
  have hdiag := hQ_esfr
  rw [transpose_diffPow_p_mul_mass_mul_diffPow_p p] at hdiag
  have h11 := congr_fun (congr_fun hdiag ⟨p - 1, by omega⟩) ⟨p - 1, by omega⟩
  have hpp := congr_fun (congr_fun hdiag ⟨p, Nat.lt_succ_self p⟩) ⟨p, Nat.lt_succ_self p⟩
  have hq1 : q₁ = 0 := by
    simp [eesfrMatrix_apply, show p - 1 ≠ p - 2 by omega, show p - 1 ≠ p by omega] at h11; linarith
  have hq0 : q₀ = (legendreLeadDerivConst p) ^ 2 * c_p := by
    simp [eesfrMatrix_apply, show p ≠ p - 2 by omega, show p ≠ p - 1 by omega] at hpp; linarith
  exact ⟨hq1, c_p, hq0, hK_esfr, hQ_esfr⟩

end Papers.arxiv_2510_15043
