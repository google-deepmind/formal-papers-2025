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

public import Papers.arxiv_2510_25571.ContourBootstrapping

/-!
# Perturbation Bounds for Low-Rank Inverse Approximations of General Symmetric Matrices

Formalizes Section 4 and the supporting contour segment estimates of
Section 6 for invertible real symmetric `A : Matrix ι ι ℝ` (`n = card ι`)
with `k` positive and `n - k` negative eigenvalues, where `k₁` of the `p` least singular values
are positive and `p - k₁` are negative:

- **Vertical segments (Lemmas 4.3 and 4.4)**: `vertFirstOrderM_pos_inner_le`,
  `vertFirstOrderM_neg_inner_le`, `vertFirstOrderM_pos_outer_le`, `vertFirstOrderM_neg_outer_le`.
- **Horizontal & connecting segments (Lemmas 4.5 and 4.6)**: `horizResolventN_symm_pos_le`,
  `horizResolventN_symm_neg_le`, `segmentFL_symm_le` at height `T = 2 * A.singularValue 0`.
- **Main theorem (Theorem 4.1) & boundary cases**: `symm_perturbation_bound`
  (`1 ≤ k₁ < k`, `k₁ < p`, `k + p - k₁ < n`), plus `symm_perturbation_bound_zero_pos` (`k₁ = 0`),
  `symm_perturbation_bound_all_pos` (`k₁ = p`), `symm_perturbation_bound_pos_top` (`k₁ = k`),
  `symm_perturbation_bound_neg_bottom` (`k + p - k₁ = n`), `symm_perturbation_bound_exact_pos`
  (`k₁ = k = p`), and `symm_perturbation_bound_exact_neg` (`k₁ = 0 ∧ k + p = n`).

## Source correspondence

- `inverse-arxiv.tex`, lines 776–973 (Section 4) and lines 1146–1194.
- Note on Lemma 4.4 (line 951): compiled TeX has a stray `\min` token before
  `4\pi \|E\| / (\lambda_{k-k_1} \delta_{k-k_1})`; line 1158 and Theorem 4.1
  prove and use `4\pi \|E\| / (\lambda_{k-k_1} \delta_{k-k_1})`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2510_25571

open Complex MeasureTheory Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Real

section SingularValueBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hermitian_eigenvalues₀_ne_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hunit : IsUnit A) (i : Fin (Fintype.card ι)) : hA.eigenvalues₀ i ≠ 0 := by
  rw [← hA.eigenvalues_apply_equivOfCardEq i]
  exact eigenvalues_ne_zero_of_isUnit hA hunit _

private lemma hermitian_singularValue_eq_abs_sortDesc {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    A.singularValue k =
      |hA.eigenvalues₀
        (Tuple.sortDesc (fun i : Fin (Fintype.card ι) ↦ |hA.eigenvalues₀ i|) k)| := by
  let f : Fin (Fintype.card ι) → ℝ := fun i ↦ |hA.eigenvalues₀ i|
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sortDesc f
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let w := b.reindex σ.symm
  have hw_apply (j : Fin (Fintype.card ι)) :
      A.toEuclideanLin (w j) = hA.eigenvalues₀ (σ j) • w j := by
    simp only [w, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact hT.apply_eigenvectorBasis finrank_euclideanSpace (σ j)
  have heig (j : Fin (Fintype.card ι)) :
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (w j) =
        (f (σ j) ^ 2 : ℝ) • w j := by
    rw [LinearMap.comp_apply, hw_apply j, map_smul,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq, hw_apply j, smul_smul, ← sq]
    dsimp only [f]
    rw [sq_abs]
  have hanti : Antitone fun j : Fin (Fintype.card ι) ↦ f (σ j) ^ 2 := fun i j hij ↦
    pow_le_pow_left₀ (abs_nonneg _) (Tuple.antitone_sortDesc f hij) 2
  have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w hanti heig k
  rw [Matrix.singularValue_def]
  exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg _) (abs_nonneg _)).mp hsq

private lemma hermitian_inv_singularValues_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hunit : IsUnit A) (k : Fin (Fintype.card ι)) :
    (Matrix.toEuclideanLin A⁻¹).singularValues k = (A.singularValue k.rev)⁻¹ := by
  let f : Fin (Fintype.card ι) → ℝ := fun i ↦ |hA.eigenvalues₀ i|
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sortDesc f
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let e : Equiv.Perm (Fin (Fintype.card ι)) := Fin.revPerm.trans σ
  let w := b.reindex e.symm
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have heig_ne : ∀ i : Fin (Fintype.card ι), hA.eigenvalues₀ i ≠ 0 :=
    hermitian_eigenvalues₀_ne_zero hA hunit
  have hAinv_w (j : Fin (Fintype.card ι)) :
      A⁻¹.toEuclideanLin (w j) = (hA.eigenvalues₀ (σ j.rev))⁻¹ • w j := by
    have heig : A.toEuclideanLin (w j) = hA.eigenvalues₀ (σ j.rev) • w j := by
      simp only [w, e, OrthonormalBasis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply,
        Fin.revPerm_apply]
      exact hT.apply_eigenvectorBasis finrank_euclideanSpace (σ j.rev)
    have hid : A⁻¹.toEuclideanLin (A.toEuclideanLin (w j)) = w j := by
      apply WithLp.ofLp_injective 2
      change A⁻¹ *ᵥ (A *ᵥ (w j).ofLp) = (w j).ofLp
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA, Matrix.one_mulVec]
    have hmul : hA.eigenvalues₀ (σ j.rev) • A⁻¹.toEuclideanLin (w j) = w j := by
      simpa only [heig, map_smul] using hid
    calc A⁻¹.toEuclideanLin (w j)
        = (hA.eigenvalues₀ (σ j.rev))⁻¹ •
            (hA.eigenvalues₀ (σ j.rev) • A⁻¹.toEuclideanLin (w j)) := by
          rw [smul_smul, inv_mul_cancel₀ (heig_ne _), one_smul]
      _ = (hA.eigenvalues₀ (σ j.rev))⁻¹ • w j := by rw [hmul]
  have heig_inv (j : Fin (Fintype.card ι)) :
      (LinearMap.adjoint A⁻¹.toEuclideanLin ∘ₗ A⁻¹.toEuclideanLin) (w j) =
        ((f (σ j.rev))⁻¹ ^ 2 : ℝ) • w j := by
    rw [LinearMap.comp_apply, hAinv_w j, map_smul,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.inv.eq, hAinv_w j, smul_smul,
      ← sq, inv_pow]
    dsimp only [f]
    rw [inv_pow, sq_abs]
  have hanti : Antitone fun j : Fin (Fintype.card ι) ↦ (f (σ j.rev))⁻¹ ^ 2 := fun i j hij ↦ by
    have hle : f (σ i.rev) ≤ f (σ j.rev) := Tuple.antitone_sortDesc f (Fin.rev_le_rev.mpr hij)
    have hpos : 0 < f (σ i.rev) := abs_pos.mpr (heig_ne _)
    exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) (inv_anti₀ hpos hle) 2
  have hsq :=
    A⁻¹.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w hanti heig_inv k
  rw [hermitian_singularValue_eq_abs_sortDesc hA k.rev]
  exact (sq_eq_sq₀ (A⁻¹.toEuclideanLin.singularValues_nonneg _)
    (inv_nonneg.mpr (abs_nonneg _))).mp hsq

private lemma hermitian_singularValue_last_le_abs_eigenvalues₀ [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    A.singularValue (Fintype.card ι - 1) ≤ |hA.eigenvalues₀ i| := by
  let f : Fin (Fintype.card ι) → ℝ := fun j ↦ |hA.eigenvalues₀ j|
  let σ := Tuple.sortDesc f
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hle : σ.symm i ≤ ⟨Fintype.card ι - 1, by omega⟩ :=
    Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (σ.symm i).isLt)
  have hanti := A.singularValue_antitone hle
  rw [hermitian_singularValue_eq_abs_sortDesc hA (σ.symm i), Equiv.apply_symm_apply] at hanti
  exact hanti

private lemma hermitian_singularValue_last_pos [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hunit : IsUnit A) :
    0 < A.singularValue (Fintype.card ι - 1) := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  rw [hermitian_singularValue_eq_abs_sortDesc hA ⟨Fintype.card ι - 1, by omega⟩]
  exact abs_pos.mpr (hermitian_eigenvalues₀_ne_zero hA hunit _)

private lemma hermitian_abs_eigenvalues₀_le_singularValue_zero {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ i| ≤ A.singularValue 0 := by
  let f : Fin (Fintype.card ι) → ℝ := fun j ↦ |hA.eigenvalues₀ j|
  let σ := Tuple.sortDesc f
  have hanti := A.singularValue_antitone (Nat.zero_le (σ.symm i : ℕ))
  rw [hermitian_singularValue_eq_abs_sortDesc hA (σ.symm i), Equiv.apply_symm_apply] at hanti
  exact hanti

private lemma hermitian_singularValue_zero_pos [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hunit : IsUnit A) :
    0 < A.singularValue 0 :=
  (hermitian_singularValue_last_pos hA hunit).trans_le (A.singularValue_antitone (Nat.zero_le _))

private lemma hermitian_split_of_sign_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hunit : IsUnit A) {k : ℕ}
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i) :
    ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0) :=
  fun i ↦ ⟨(hsign i).mp, fun hki ↦ lt_of_le_of_ne
    (not_lt.mp fun hp ↦ absurd ((hsign i).mpr hp) (not_lt.mpr hki))
    (hermitian_eigenvalues₀_ne_zero hA hunit i)⟩

private lemma hermitian_add_isUnit_and_sign_split [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian) {k : ℕ}
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hpert : ‖E‖ < A.singularValue (Fintype.card ι - 1)) :
    IsUnit (A + E) ∧
      ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < (hA.add hE).eigenvalues₀ i := by
  have hAE := hA.add hE
  have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hweyl : ∀ i : Fin (Fintype.card ι), |hA.eigenvalues₀ i - hAE.eigenvalues₀ i| ≤ ‖E‖ :=
    fun i ↦ by simpa using hA.abs_eigenvalues₀_sub_le_norm hAE i
  have hsignAE : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hAE.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hAE.eigenvalues₀ i < 0) := by
    intro i
    have hlast := hermitian_singularValue_last_le_abs_eigenvalues₀ hA i
    have hw := abs_le.mp (hweyl i)
    refine ⟨fun hik ↦ ?_, fun hki ↦ ?_⟩
    · rw [abs_of_pos ((hsplit i).1 hik)] at hlast; linarith
    · rw [abs_of_neg ((hsplit i).2 hki)] at hlast; linarith
  have hunitAE : IsUnit (A + E) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_iff_ne_zero.mpr ?_
    rw [hAE.det_eq_prod_eigenvalues]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [hAE.eigenvalues_apply_equivOfCardEq]
    rcases lt_or_ge (i : ℕ) k with hik | hki
    · exact ((hsignAE i).1 hik).ne'
    · exact ((hsignAE i).2 hki).ne
  refine ⟨hunitAE, fun i ↦ ⟨(hsignAE i).1, fun hpos ↦ ?_⟩⟩
  by_contra hnot
  exact absurd hpos (not_lt.mpr ((hsignAE i).2 (not_lt.mp hnot)).le)

end SingularValueBridge

section SegmentBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 4.3 (positive inner vertical edge)**:
on `a₀ = λ_k / 2` with `0 ≤ T`, `M₁ ≤ 4π ‖E‖ / λ_k ^ 2`. -/
theorem vertFirstOrderM_pos_inner_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    {T : ℝ} (hT : 0 ≤ T) :
    vertFirstOrderM A E (hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2) T ≤
      4 * π * ‖E‖ / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 := by
  let lamK := hA.eigenvalues₀ ⟨k - 1, by omega⟩
  have hlamK_pos : 0 < lamK := (hsplit ⟨k - 1, by omega⟩).1 (by simp; omega)
  have ha₀_pos : 0 < lamK / 2 := by positivity
  have hdist : ∀ i : ι, lamK / 2 ≤ |lamK / 2 - hA.eigenvalues i| := by
    intro i
    obtain ⟨j, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hA.eigenvalues_apply_equivOfCardEq]
    rcases lt_or_ge (j : ℕ) k with hj | hj
    · have hge : lamK ≤ hA.eigenvalues₀ j :=
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : j ≤ ⟨k - 1, by omega⟩)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have hneg : hA.eigenvalues₀ j < 0 := (hsplit j).2 hj
      rw [abs_of_nonneg (by linarith)]; linarith
  have hm := vertFirstOrderM_le_of_dist_ge hA E ha₀_pos.ne' ha₀_pos hT hdist
  rwa [abs_of_pos ha₀_pos,
    show π * ‖E‖ / (lamK / 2 * (lamK / 2)) = 4 * π * ‖E‖ / lamK ^ 2 from by ring] at hm

/-- **Lemma 4.3 (negative inner vertical edge)**:
on `b₀ = λ_{k+1} / 2` with `0 ≤ T`, `M₁ ≤ 4π ‖E‖ / |λ_{k+1}| ^ 2`. -/
theorem vertFirstOrderM_neg_inner_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) {k : ℕ} (hk_lt : k < Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    {T : ℝ} (hT : 0 ≤ T) :
    vertFirstOrderM A E (hA.eigenvalues₀ ⟨k, hk_lt⟩ / 2) T ≤
      4 * π * ‖E‖ / |hA.eigenvalues₀ ⟨k, hk_lt⟩| ^ 2 := by
  let lamKp1 := hA.eigenvalues₀ ⟨k, hk_lt⟩
  have hlamKp1_neg : lamKp1 < 0 := (hsplit ⟨k, hk_lt⟩).2 (by simp)
  have hb₀_neg : lamKp1 / 2 < 0 := by linarith
  have hd_pos : 0 < |lamKp1 / 2| := abs_pos.mpr hb₀_neg.ne
  have hdist : ∀ i : ι, |lamKp1 / 2| ≤ |lamKp1 / 2 - hA.eigenvalues i| := by
    intro i
    obtain ⟨j, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hA.eigenvalues_apply_equivOfCardEq]
    rcases lt_or_ge (j : ℕ) k with hj | hj
    · have hpos : 0 < hA.eigenvalues₀ j := (hsplit j).1 hj
      rw [abs_of_neg hb₀_neg, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have hle : hA.eigenvalues₀ j ≤ lamKp1 :=
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj : ⟨k, hk_lt⟩ ≤ j)
      rw [abs_of_neg hb₀_neg, abs_of_nonneg (by linarith)]; linarith
  have hm := vertFirstOrderM_le_of_dist_ge hA E hb₀_neg.ne hd_pos hT hdist
  have hden : |lamKp1 / 2| * |lamKp1 / 2| = |lamKp1| ^ 2 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [hden] at hm
  exact hm.trans_eq (by ring)

/-- **Lemma 4.4 (positive outer vertical edge)**:
on `a₁ = (λ_{k-k₁} + λ_{k-k₁+1}) / 2` with `0 < δ_{k-k₁}` and `0 ≤ T`,
`M₃ ≤ 4π ‖E‖ / (λ_{k-k₁} * δ_{k-k₁})` (resolving the stray `\min` token in the paper). -/
theorem vertFirstOrderM_pos_outer_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) {k k₁ : ℕ} (hk1_pos : 1 ≤ k₁) (hk1_lt : k₁ < k)
    (hk_le : k ≤ Fintype.card ι) (hpos : 0 < hA.eigenvalues₀ ⟨k - k₁, by omega⟩)
    (hgap : 0 < eigGap hA (k - k₁ - 1)) {T : ℝ} (hT : 0 ≤ T) :
    vertFirstOrderM A E
        ((hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ +
          hA.eigenvalues₀ ⟨k - k₁, by omega⟩) / 2) T ≤
      4 * π * ‖E‖ / (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) := by
  let lamHi := hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩
  let lamLo := hA.eigenvalues₀ ⟨k - k₁, by omega⟩
  let a₁ := (lamHi + lamLo) / 2
  have hgap_eq : eigGap hA (k - k₁ - 1) = lamHi - lamLo := by
    rw [eigGap_of_lt hA (by omega)]; congr 2; ext; dsimp; omega
  have hlamHi_pos : 0 < lamHi := by dsimp [lamHi, lamLo] at *; linarith [hgap_eq]
  have ha₁_pos : 0 < a₁ := by dsimp [a₁, lamHi, lamLo] at *; linarith
  have hdist : ∀ i : ι, eigGap hA (k - k₁ - 1) / 2 ≤ |a₁ - hA.eigenvalues i| := by
    intro i
    obtain ⟨j, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hA.eigenvalues_apply_equivOfCardEq]
    rcases lt_or_ge (j : ℕ) (k - k₁) with hj | hj
    · have hge : lamHi ≤ hA.eigenvalues₀ j :=
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : j ≤ ⟨k - k₁ - 1, by omega⟩)
      rw [abs_sub_comm, abs_of_nonneg (by dsimp [a₁]; linarith [hgap_eq])]
      dsimp [a₁]; linarith [hgap_eq]
    · have hle : hA.eigenvalues₀ j ≤ lamLo :=
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj : ⟨k - k₁, by omega⟩ ≤ j)
      rw [abs_of_nonneg (by dsimp [a₁]; linarith [hgap_eq])]
      dsimp [a₁]; linarith [hgap_eq]
  have hm := vertFirstOrderM_le_of_dist_ge hA E ha₁_pos.ne' (by positivity) hT hdist
  have hden_ge : lamHi * eigGap hA (k - k₁ - 1) / 4 ≤ |a₁| * (eigGap hA (k - k₁ - 1) / 2) := by
    rw [abs_of_pos ha₁_pos]; dsimp [a₁]; nlinarith
  have hden_pos : 0 < lamHi * eigGap hA (k - k₁ - 1) / 4 := by positivity
  calc vertFirstOrderM A E a₁ T
      ≤ π * ‖E‖ / (|a₁| * (eigGap hA (k - k₁ - 1) / 2)) := hm
    _ ≤ π * ‖E‖ / (lamHi * eigGap hA (k - k₁ - 1) / 4) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = 4 * π * ‖E‖ / (lamHi * eigGap hA (k - k₁ - 1)) := by ring

/-- **Lemma 4.4 (negative outer vertical edge)**:
on `b₁ = (λ_{k+p-k₁} + λ_{k+p-k₁+1}) / 2` with `0 < δ_{k+p-k₁}` and `0 ≤ T`,
`M₃ ≤ 4π ‖E‖ / (|λ_{k+p-k₁+1}| * δ_{k+p-k₁})`. -/
theorem vertFirstOrderM_neg_outer_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E : Matrix ι ι ℝ) {k p k₁ : ℕ} (hk1_lt : k₁ < p)
    (hkpk1_lt : k + p - k₁ < Fintype.card ι)
    (hneg : hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ < 0)
    (hgap : 0 < eigGap hA (k + p - k₁ - 1)) {T : ℝ} (hT : 0 ≤ T) :
    vertFirstOrderM A E
        ((hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ +
          hA.eigenvalues₀ ⟨k + p - k₁, hkpk1_lt⟩) / 2) T ≤
      4 * π * ‖E‖ /
        (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1_lt⟩| * eigGap hA (k + p - k₁ - 1)) := by
  let lamHi := hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩
  let lamLo := hA.eigenvalues₀ ⟨k + p - k₁, hkpk1_lt⟩
  let b₁ := (lamHi + lamLo) / 2
  have hgap_eq : eigGap hA (k + p - k₁ - 1) = lamHi - lamLo := by
    rw [eigGap_of_lt hA (by omega)]; congr 2; ext; dsimp; omega
  have hlamLo_neg : lamLo < 0 := by linarith
  have hb₁_neg : b₁ < 0 := by dsimp [b₁]; linarith
  have hb₁_abs : |lamLo| / 2 ≤ |b₁| := by
    rw [abs_of_neg hb₁_neg, abs_of_neg hlamLo_neg]; dsimp [b₁]; linarith
  have hdist : ∀ i : ι, eigGap hA (k + p - k₁ - 1) / 2 ≤ |b₁ - hA.eigenvalues i| := by
    intro i
    obtain ⟨j, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hA.eigenvalues_apply_equivOfCardEq]
    rcases lt_or_ge (j : ℕ) (k + p - k₁) with hj | hj
    · have hge : lamHi ≤ hA.eigenvalues₀ j :=
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : j ≤ ⟨k + p - k₁ - 1, by omega⟩)
      rw [abs_sub_comm, abs_of_nonneg (by dsimp [b₁]; linarith [hgap_eq])]
      dsimp [b₁]; linarith [hgap_eq]
    · have hle : hA.eigenvalues₀ j ≤ lamLo :=
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj : ⟨k + p - k₁, hkpk1_lt⟩ ≤ j)
      rw [abs_of_nonneg (by dsimp [b₁]; linarith [hgap_eq])]
      dsimp [b₁]; linarith [hgap_eq]
  have hm := vertFirstOrderM_le_of_dist_ge hA E hb₁_neg.ne (by positivity) hT hdist
  have hden_ge :
      |lamLo| * eigGap hA (k + p - k₁ - 1) / 4 ≤ |b₁| * (eigGap hA (k + p - k₁ - 1) / 2) := by
    nlinarith [abs_pos.mpr hlamLo_neg.ne]
  have hden_pos : 0 < |lamLo| * eigGap hA (k + p - k₁ - 1) / 4 :=
    div_pos (mul_pos (abs_pos.mpr hlamLo_neg.ne) hgap) (by norm_num)
  calc vertFirstOrderM A E b₁ T
      ≤ π * ‖E‖ / (|b₁| * (eigGap hA (k + p - k₁ - 1) / 2)) := hm
    _ ≤ π * ‖E‖ / (|lamLo| * eigGap hA (k + p - k₁ - 1) / 4) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = 4 * π * ‖E‖ / (|lamLo| * eigGap hA (k + p - k₁ - 1)) := by ring

/-- **Lemma 4.5 (positive rectangle `Γ^{[1]}`)**:
for `T = 2 * A.singularValue 0`, `|a₁ - a₀| ≤ T` and `N₂, N₄ ≤ 1 / T ^ 2`. -/
theorem horizResolventN_symm_pos_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) {k k₁ : ℕ}
    (hk1_pos : 1 ≤ k₁) (hk1_lt : k₁ < k) (hk_le : k ≤ Fintype.card ι)
    (hpos : 0 < hA.eigenvalues₀ ⟨k - 1, by omega⟩) :
    horizResolventN A (hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2)
        ((hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ + hA.eigenvalues₀ ⟨k - k₁, by omega⟩) / 2)
        (2 * A.singularValue 0) ≤
      1 / (2 * A.singularValue 0) ^ 2 ∧
    horizResolventN A (hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2)
        ((hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ + hA.eigenvalues₀ ⟨k - k₁, by omega⟩) / 2)
        (-(2 * A.singularValue 0)) ≤
      1 / (2 * A.singularValue 0) ^ 2 := by
  have hσ₁ : 0 < A.singularValue 0 := hermitian_singularValue_zero_pos hA hunit
  have hhi_le : hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ ≤ A.singularValue 0 :=
    (le_abs_self _).trans (hermitian_abs_eigenvalues₀_le_singularValue_zero hA _)
  have hlo_le : hA.eigenvalues₀ ⟨k - k₁, by omega⟩ ≤ hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ :=
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  have hk_le' : hA.eigenvalues₀ ⟨k - 1, by omega⟩ ≤ hA.eigenvalues₀ ⟨k - k₁, by omega⟩ :=
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  have hlen :
      |(hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ + hA.eigenvalues₀ ⟨k - k₁, by omega⟩) / 2 -
        hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2| ≤ 2 * A.singularValue 0 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  exact horizResolventN_le_inv_sq hA (by positivity) hlen

/-- **Lemma 4.5 (negative rectangle `Γ^{[2]}`)**:
for `T = 2 * A.singularValue 0`, `|b₀ - b₁| ≤ T` and `N₂, N₄ ≤ 1 / T ^ 2`. -/
theorem horizResolventN_symm_neg_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) {k p k₁ : ℕ}
    (hk1_lt : k₁ < p) (hkpk1_lt : k + p - k₁ < Fintype.card ι)
    (hneg : hA.eigenvalues₀ ⟨k, by omega⟩ < 0) :
    horizResolventN A
        ((hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ +
          hA.eigenvalues₀ ⟨k + p - k₁, hkpk1_lt⟩) / 2)
        (hA.eigenvalues₀ ⟨k, by omega⟩ / 2) (2 * A.singularValue 0) ≤
      1 / (2 * A.singularValue 0) ^ 2 ∧
    horizResolventN A
        ((hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ +
          hA.eigenvalues₀ ⟨k + p - k₁, hkpk1_lt⟩) / 2)
        (hA.eigenvalues₀ ⟨k, by omega⟩ / 2) (-(2 * A.singularValue 0)) ≤
      1 / (2 * A.singularValue 0) ^ 2 := by
  have hσ₁ : 0 < A.singularValue 0 := hermitian_singularValue_zero_pos hA hunit
  have hlo_ge : -A.singularValue 0 ≤ hA.eigenvalues₀ ⟨k + p - k₁, hkpk1_lt⟩ := by
    linarith [neg_abs_le (hA.eigenvalues₀ ⟨k + p - k₁, hkpk1_lt⟩),
      hermitian_abs_eigenvalues₀_le_singularValue_zero hA ⟨k + p - k₁, hkpk1_lt⟩]
  have hhi_le :
      hA.eigenvalues₀ ⟨k + p - k₁, hkpk1_lt⟩ ≤ hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ :=
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  have hk_ge : hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ ≤ hA.eigenvalues₀ ⟨k, by omega⟩ :=
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  have hlen :
      |hA.eigenvalues₀ ⟨k, by omega⟩ / 2 -
        (hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ +
          hA.eigenvalues₀ ⟨k + p - k₁, hkpk1_lt⟩) / 2| ≤ 2 * A.singularValue 0 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  exact horizResolventN_le_inv_sq hA (by positivity) hlen

/-- **Lemma 4.6 (connecting segment `L`)**:
for `T = 2 * A.singularValue 0`, `|a₀ - b₀| ≤ T` and `F₁^{[L]} ≤ ‖E‖ / (8π σ₁²)`. -/
theorem segmentFL_symm_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (E : Matrix ι ι ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι) :
    segmentFL A E (hA.eigenvalues₀ ⟨k, hkn⟩ / 2)
        (hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2) (2 * A.singularValue 0) ≤
      ‖E‖ / (8 * π * A.singularValue 0 ^ 2) := by
  let a₀ := hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2
  let b₀ := hA.eigenvalues₀ ⟨k, hkn⟩ / 2
  have hσ₁ : 0 < A.singularValue 0 := hermitian_singularValue_zero_pos hA hunit
  have hT : 0 < 2 * A.singularValue 0 := by positivity
  have ha_abs : |hA.eigenvalues₀ ⟨k - 1, by omega⟩| ≤ A.singularValue 0 :=
    hermitian_abs_eigenvalues₀_le_singularValue_zero hA _
  have hb_abs : |hA.eigenvalues₀ ⟨k, hkn⟩| ≤ A.singularValue 0 :=
    hermitian_abs_eigenvalues₀_le_singularValue_zero hA _
  have hlen : |a₀ - b₀| ≤ 2 * A.singularValue 0 := by
    calc |a₀ - b₀| ≤ |a₀| + |b₀| := abs_sub _ _
      _ = |hA.eigenvalues₀ ⟨k - 1, by omega⟩| / 2 + |hA.eigenvalues₀ ⟨k, hkn⟩| / 2 := by
          simp only [a₀, b₀, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ A.singularValue 0 / 2 + A.singularValue 0 / 2 := by linarith
      _ ≤ 2 * A.singularValue 0 := by linarith
  calc segmentFL A E b₀ a₀ (2 * A.singularValue 0)
      ≤ (2 * π)⁻¹ * (|a₀ - b₀| * ‖E‖ / (2 * A.singularValue 0) ^ 3) :=
        segmentFL_le hA E b₀ a₀ hT
    _ ≤ (2 * π)⁻¹ * ((2 * A.singularValue 0) * ‖E‖ / (2 * A.singularValue 0) ^ 3) := by gcongr
    _ = ‖E‖ / (8 * π * A.singularValue 0 ^ 2) := by
        have hne : A.singularValue 0 ≠ 0 := hσ₁.ne'
        field_simp [Real.pi_ne_zero, hne]; ring

end SegmentBounds

section PerturbationHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eigGap_sub_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < Fintype.card ι) :
    eigGap hA (m - 1) = hA.eigenvalues₀ ⟨m - 1, by omega⟩ - hA.eigenvalues₀ ⟨m, hmn⟩ := by
  rw [eigGap_of_lt hA (by omega)]; congr 2; ext; dsimp; omega

private lemma vertFirstOrderM_two_sigma_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (E : Matrix ι ι ℝ) (s : ℝ)
    (hs : s = 2 * A.singularValue 0 ∨ s = -(2 * A.singularValue 0)) (T : ℝ) (hT : 0 ≤ T) :
    vertFirstOrderM A E s T ≤ π * ‖E‖ / (2 * A.singularValue 0 ^ 2) := by
  have hσ₁ : 0 < A.singularValue 0 := hermitian_singularValue_zero_pos hA hunit
  have hdist : ∀ i : ι, A.singularValue 0 ≤ |s - hA.eigenvalues i| := by
    intro i
    obtain ⟨j, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hA.eigenvalues_apply_equivOfCardEq]
    have hab := abs_le.mp (hermitian_abs_eigenvalues₀_le_singularValue_zero hA j)
    rcases hs with rfl | rfl <;> [rw [abs_of_nonneg (by linarith)];
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]] <;> linarith
  have hs_abs : |s| = 2 * A.singularValue 0 := by
    rcases hs with rfl | rfl <;> [exact abs_of_pos (by positivity);
      exact (abs_neg _).trans (abs_of_pos (by positivity))]
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs_abs; linarith
  have hm := vertFirstOrderM_le_of_dist_ge hA E hs_ne hσ₁ hT hdist
  rw [hs_abs] at hm; exact hm.trans_eq (by ring)

private lemma symm_truncatedSVD_inv_eq_rectContourIntegral {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) {p : ℕ} {x₀ x₁ T tol : ℝ}
    (hx : x₀ < x₁) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁)) (hT : 0 < T) (htol : 0 < tol)
    (htol_lo : ∀ j : ℕ, j < p → tol ≤ (Matrix.toEuclideanLin A⁻¹).singularValues j)
    (htol_hi : (Matrix.toEuclideanLin A⁻¹).singularValues p < tol)
    (heig_iff : ∀ i : ι,
      |hA.eigenvalues i| ≤ tol⁻¹ ↔ x₀ < hA.eigenvalues i ∧ hA.eigenvalues i < x₁)
    (heig_not_bd : ∀ i : ι, hA.eigenvalues i ≠ x₀ ∧ hA.eigenvalues i ≠ x₁) :
    ((A⁻¹).truncatedSVD p).toComplex =
      rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T := by
  have heig_ne0 : ∀ i : ι, hA.eigenvalues i ≠ 0 := eigenvalues_ne_zero_of_isUnit hA hunit
  rw [← Matrix.truncSvdTol_eq_truncatedSVD A⁻¹ htol_lo htol_hi,
    inv_truncSvdTol_eq_cfc_of_isHermitian hA hunit htol,
    matrix_rectContourIntegral_resolvent_eq_cfc hA hx hT h0 heig_ne0
      (fun i ↦ (heig_not_bd i).1) (fun i ↦ (heig_not_bd i).2)]
  congr 1; rw [hA.cfc_eq, hA.cfc_eq]; simp only [Matrix.IsHermitian.cfc]; congr 2; ext i
  by_cases h1 : x₀ < hA.eigenvalues i ∧ hA.eigenvalues i < x₁
  · simp [heig_ne0 i, (heig_iff i).mpr h1, h1]
  · have hcond : ¬ (hA.eigenvalues i ≠ 0 ∧ |hA.eigenvalues i| ≤ tol⁻¹) :=
      fun ⟨_, hle⟩ ↦ h1 ((heig_iff i).mp hle)
    simp [hcond, h1]

private lemma inv_singularValues_sep [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    (hAEunit : IsUnit (A + E)) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hgap : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    let tol :=
      ((A.singularValue (Fintype.card ι - p - 1) + A.singularValue (Fintype.card ι - p)) / 2)⁻¹
    0 < tol ∧
      (∀ j : ℕ, j < p → tol ≤ (Matrix.toEuclideanLin A⁻¹).singularValues j) ∧
      (Matrix.toEuclideanLin A⁻¹).singularValues p < tol ∧
      (∀ j : ℕ, j < p → tol ≤ (Matrix.toEuclideanLin (A + E)⁻¹).singularValues j) ∧
      (Matrix.toEuclideanLin (A + E)⁻¹).singularValues p < tol := by
  intro tol
  set s_hi := A.singularValue (Fintype.card ι - p - 1)
  set s_lo := A.singularValue (Fintype.card ι - p)
  have hlast_pos := hermitian_singularValue_last_pos hA hunit
  have hs_lo_pos : 0 < s_lo := hlast_pos.trans_le (A.singularValue_antitone (by omega))
  have htol_inv_eq : tol⁻¹ = (s_hi + s_lo) / 2 := inv_inv _
  have htol_inv_pos : 0 < tol⁻¹ := by linarith [norm_nonneg E]
  have hAE := hA.add hE
  have hweyl_sv (m : ℕ) : |(A + E).singularValue m - A.singularValue m| ≤ ‖E‖ := by
    have h := Matrix.abs_singularValue_sub_le (A + E) A m
    rwa [add_sub_cancel_left, Matrix.spectralNorm_eq_l2OpNorm] at h
  have hAE_lo_lt : (A + E).singularValue (Fintype.card ι - p) < tol⁻¹ := by
    linarith [(abs_le.mp (hweyl_sv (Fintype.card ι - p))).2]
  have hAE_hi_gt : tol⁻¹ < (A + E).singularValue (Fintype.card ι - p - 1) := by
    linarith [(abs_le.mp (hweyl_sv (Fintype.card ι - p - 1))).1]
  have hmk_rev (j : ℕ) (hj : j < Fintype.card ι) :
      ((⟨j, hj⟩ : Fin (Fintype.card ι)).rev : ℕ) = Fintype.card ι - 1 - j := by
    simp [Fin.rev]; omega
  have hinv {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hMu : IsUnit M)
      (hMlast : 0 < M.singularValue (Fintype.card ι - 1))
      (hMlo : M.singularValue (Fintype.card ι - p) ≤ tol⁻¹)
      (hMhi : tol⁻¹ < M.singularValue (Fintype.card ι - p - 1)) :
      (∀ j : ℕ, j < p → tol ≤ (Matrix.toEuclideanLin M⁻¹).singularValues j) ∧
      (Matrix.toEuclideanLin M⁻¹).singularValues p < tol := by
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hjn : j < Fintype.card ι := hj.trans hpn
      change tol ≤
        (Matrix.toEuclideanLin M⁻¹).singularValues ((⟨j, hjn⟩ : Fin (Fintype.card ι)) : ℕ)
      rw [hermitian_inv_singularValues_eq hM hMu, hmk_rev j hjn]
      have hpos_j :=
        hMlast.trans_le (M.singularValue_antitone (Nat.sub_le (Fintype.card ι - 1) j))
      have hle : M.singularValue (Fintype.card ι - 1 - j) ≤ tol⁻¹ :=
        (M.singularValue_antitone (by omega) :
          _ ≤ M.singularValue (Fintype.card ι - p)).trans hMlo
      exact (inv_inv tol).symm.trans_le (inv_anti₀ hpos_j hle)
    · change (Matrix.toEuclideanLin M⁻¹).singularValues
          ((⟨p, hpn⟩ : Fin (Fintype.card ι)) : ℕ) < tol
      rw [hermitian_inv_singularValues_eq hM hMu, hmk_rev p hpn,
        show Fintype.card ι - 1 - p = Fintype.card ι - p - 1 from by omega]
      exact (inv_strictAnti₀ htol_inv_pos hMhi).trans_eq (inv_inv tol)
  have hA_sep := hinv hA hunit hlast_pos (by linarith [norm_nonneg E] : s_lo ≤ tol⁻¹)
    (by linarith [norm_nonneg E] : tol⁻¹ < s_hi)
  have hAE_sep := hinv hAE hAEunit (hermitian_singularValue_last_pos hAE hAEunit) hAE_lo_lt.le
    hAE_hi_gt
  exact ⟨inv_pos.mpr (by linarith [norm_nonneg E]), hA_sep.1, hA_sep.2, hAE_sep.1, hAE_sep.2⟩

private abbrev SepAt (A E : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (hE : E.IsHermitian) (δ x : ℝ) (m : ℕ) : Prop :=
  (∀ j : Fin (Fintype.card ι), δ / 2 ≤ |x - hA.eigenvalues₀ j|) ∧
  (∀ j : Fin (Fintype.card ι), δ / 4 ≤ |x - (hA.add hE).eigenvalues₀ j|) ∧
  (∀ j : Fin (Fintype.card ι), ((j : ℕ) < m → x < hA.eigenvalues₀ j) ∧
    (m ≤ (j : ℕ) → hA.eigenvalues₀ j < x)) ∧
  (∀ j : Fin (Fintype.card ι), ((j : ℕ) < m → x < (hA.add hE).eigenvalues₀ j) ∧
    (m ≤ (j : ℕ) → (hA.add hE).eigenvalues₀ j < x))

private lemma frontier_dist_of_re_sep {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {x₀ x₁ T d : ℝ} (hx : x₀ ≤ x₁) (hT : 0 < T)
    (hx₀ : ∀ j : Fin (Fintype.card ι), d ≤ |x₀ - hA.eigenvalues₀ j|)
    (hx₁ : ∀ j : Fin (Fintype.card ι), d ≤ |x₁ - hA.eigenvalues₀ j|) :
    ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)),
      ∀ i : ι, min T d ≤ ‖z - (hA.eigenvalues i : ℂ)‖ := by
  intro z hz i
  rw [mem_frontier_rect_iff hx hT.le] at hz
  rcases hz with ⟨_, him⟩ | ⟨hre, _⟩
  · have him' : |z.im| = T :=
      him.elim (fun h ↦ by rw [h, abs_neg, abs_of_pos hT]) (fun h ↦ by rw [h, abs_of_pos hT])
    calc min T d ≤ T := min_le_left _ _
      _ = |(z - (hA.eigenvalues i : ℂ)).im| := by simp [him']
      _ ≤ ‖z - (hA.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
  · obtain ⟨j, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hA.eigenvalues_apply_equivOfCardEq]
    have hre' : d ≤ |z.re - hA.eigenvalues₀ j| := by
      rcases hre with h | h <;> rw [h]; exacts [hx₀ j, hx₁ j]
    calc min T d ≤ d := min_le_right _ _
      _ ≤ |z.re - hA.eigenvalues₀ j| := hre'
      _ = |(z - (hA.eigenvalues₀ j : ℂ)).re| := by simp only [sub_re, ofReal_re]
      _ ≤ ‖z - (hA.eigenvalues₀ j : ℂ)‖ := Complex.abs_re_le_norm _

private lemma rect_resolvent_boot {A E : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hE : E.IsHermitian) {x₀ x₁ T δ : ℝ} {m₀ m₁ : ℕ}
    (hx : x₀ ≤ x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (hδ_pos : 0 < δ) (hE_le : ‖E‖ ≤ min T (δ / 4))
    (hx₀ : SepAt A E hA hE δ x₀ m₀) (hx₁ : SepAt A E hA hE δ x₁ m₁) :
    (∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ)) ∧
      (∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I)),
        ∀ i : ι, z ≠ ((hA.add hE).eigenvalues i : ℂ)) ∧
      contourF A (A + E) x₀ x₁ T ≤ 2 * contourF1 A E x₀ x₁ T := by
  have hdistAE := frontier_dist_of_re_sep (hA.add hE) hx hT hx₀.2.1 hx₁.2.1
  have hne {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {d : ℝ} (hd : 0 < d)
      (hdist : ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, min T d ≤ ‖z - (hM.eigenvalues i : ℂ)‖) :
      ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hM.eigenvalues i : ℂ) :=
    fun z hz i heq ↦ by
      have h := hdist z hz i; rw [heq, sub_self, norm_zero] at h; linarith [lt_min hT hd]
  have hneA := hne hA (by positivity : 0 < δ / 2) (frontier_dist_of_re_sep hA hx hT hx₀.1 hx₁.1)
  have hneAE := hne (hA.add hE) (by positivity : 0 < δ / 4) hdistAE
  refine ⟨hneA, hneAE, contourF_le_two_mul_contourF1_of_resolvent_le hA hE hx hT h0 hneA hneAE
    fun z hz ↦ ?_⟩
  have hposAE : 0 < min T (δ / 4) := lt_min hT (by positivity)
  have hres := norm_complexResolvent_le_of_dist_ge (hA.add hE) hposAE (hdistAE z hz)
  exact (mul_le_mul hE_le hres (norm_nonneg _) hposAE.le).trans_eq (mul_inv_cancel₀ hposAE.ne')

private lemma re_sep_of_bounds {A E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {m : ℕ} {x δ : ℝ} (hE_lt : 4 * ‖E‖ < δ)
    (hb : ∀ j : Fin (Fintype.card ι),
      ((j : ℕ) < m → x + δ / 2 ≤ hA.eigenvalues₀ j) ∧
      (m ≤ (j : ℕ) → hA.eigenvalues₀ j ≤ x - δ / 2)) :
    SepAt A E hA hE δ x m := by
  have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hE_lt
  have hAE := hA.add hE
  have hweyl (j : Fin (Fintype.card ι)) : |hA.eigenvalues₀ j - hAE.eigenvalues₀ j| ≤ ‖E‖ := by
    simpa using hA.abs_eigenvalues₀_sub_le_norm hAE j
  have hsep (j : Fin (Fintype.card ι)) :
      δ / 2 ≤ |x - hA.eigenvalues₀ j| ∧ δ / 4 ≤ |x - hAE.eigenvalues₀ j| := by
    have hw := abs_le.mp (hweyl j)
    rcases lt_or_ge (j : ℕ) m with hj | hj
    · have := (hb j).1 hj
      exact ⟨by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith,
        by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith⟩
    · have := (hb j).2 hj
      exact ⟨by rw [abs_of_nonneg (by linarith)]; linarith,
        by rw [abs_of_nonneg (by linarith)]; linarith⟩
  exact ⟨fun j ↦ (hsep j).1, fun j ↦ (hsep j).2,
    fun j ↦ ⟨fun hj ↦ by linarith [(hb j).1 hj], fun hj ↦ by linarith [(hb j).2 hj]⟩,
    fun j ↦ have hw := abs_le.mp (hweyl j)
      ⟨fun hj ↦ by linarith [(hb j).1 hj], fun hj ↦ by linarith [(hb j).2 hj]⟩⟩

private lemma pos_inner_sep {A E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    {δ : ℝ} (hδ_le : δ ≤ hA.eigenvalues₀ ⟨k - 1, by omega⟩) (hE_lt : 4 * ‖E‖ < δ) :
    SepAt A E hA hE δ (hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2) k :=
  re_sep_of_bounds hA hE hE_lt fun j ↦ ⟨fun hj ↦ by
    have hge := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : j ≤ ⟨k - 1, by omega⟩)
    linarith, fun hj ↦ by linarith [(hsplit j).2 hj]⟩

private lemma neg_inner_sep {A E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {k : ℕ} (hkn : k < Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    {δ : ℝ} (hδ_le : δ ≤ |hA.eigenvalues₀ ⟨k, hkn⟩|) (hE_lt : 4 * ‖E‖ < δ) :
    SepAt A E hA hE δ (hA.eigenvalues₀ ⟨k, hkn⟩ / 2) k := by
  have hneg_k := (hsplit ⟨k, hkn⟩).2 (by simp)
  have hδ_le' : δ ≤ -hA.eigenvalues₀ ⟨k, hkn⟩ := by rwa [abs_of_neg hneg_k] at hδ_le
  exact re_sep_of_bounds hA hE hE_lt fun j ↦ ⟨fun hj ↦ by linarith [(hsplit j).1 hj], fun hj ↦ by
    have hle := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj : ⟨k, hkn⟩ ≤ j); linarith⟩

private lemma outer_gap_sep {A E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < Fintype.card ι)
    {δ : ℝ} (hδ_le : δ ≤ eigGap hA (m - 1)) (hE_lt : 4 * ‖E‖ < δ) :
    SepAt A E hA hE δ
      ((hA.eigenvalues₀ ⟨m - 1, by omega⟩ + hA.eigenvalues₀ ⟨m, hmn⟩) / 2) m := by
  have hgap_eq := eigGap_sub_eq hA hm1 hmn
  exact re_sep_of_bounds hA hE hE_lt fun j ↦
    ⟨fun hj ↦ by
      have hge := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : j ≤ ⟨m - 1, by omega⟩)
      linarith [hgap_eq],
    fun hj ↦ by
      have hle := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj : ⟨m, hmn⟩ ≤ j)
      linarith [hgap_eq]⟩

private lemma pos_box_sep {A E : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hE : E.IsHermitian) {δ : ℝ} (hδ_le : δ ≤ A.singularValue (Fintype.card ι - 1))
    (hE_lt : 4 * ‖E‖ < δ) : SepAt A E hA hE δ (2 * A.singularValue 0) 0 := by
  have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hE_lt
  have hlast_le := A.singularValue_antitone (Nat.zero_le (Fintype.card ι - 1))
  exact re_sep_of_bounds hA hE hE_lt fun j ↦ ⟨fun hj ↦ by omega, fun _ ↦ by
    have hj := (abs_le.mp (hermitian_abs_eigenvalues₀_le_singularValue_zero hA j)).2; linarith⟩

private lemma neg_box_sep {A E : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hE : E.IsHermitian) {δ : ℝ} (hδ_le : δ ≤ A.singularValue (Fintype.card ι - 1))
    (hE_lt : 4 * ‖E‖ < δ) : SepAt A E hA hE δ (-(2 * A.singularValue 0)) (Fintype.card ι) := by
  have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hE_lt
  have hlast_le := A.singularValue_antitone (Nat.zero_le (Fintype.card ι - 1))
  exact re_sep_of_bounds hA hE hE_lt fun j ↦
    ⟨fun _ ↦ by
      have hj := (abs_le.mp (hermitian_abs_eigenvalues₀_le_singularValue_zero hA j)).1; linarith,
    fun hj ↦ absurd hj (not_le.mpr j.isLt)⟩

private lemma win_abs_le_tol {A E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {p lo hi : ℕ}
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((lo ≤ (i : ℕ) ∧ (i : ℕ) < hi) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (((i : ℕ) < lo ∨ hi ≤ (i : ℕ)) →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hgap : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    let tol :=
      ((A.singularValue (Fintype.card ι - p - 1) + A.singularValue (Fintype.card ι - p)) / 2)⁻¹
    let hAE := hA.add hE
    (∀ j : Fin (Fintype.card ι),
      ((lo ≤ (j : ℕ) ∧ (j : ℕ) < hi) → |hA.eigenvalues₀ j| ≤ tol⁻¹) ∧
      (((j : ℕ) < lo ∨ hi ≤ (j : ℕ)) → tol⁻¹ < |hA.eigenvalues₀ j|)) ∧
    (∀ j : Fin (Fintype.card ι),
      ((lo ≤ (j : ℕ) ∧ (j : ℕ) < hi) → |hAE.eigenvalues₀ j| ≤ tol⁻¹) ∧
      (((j : ℕ) < lo ∨ hi ≤ (j : ℕ)) → tol⁻¹ < |hAE.eigenvalues₀ j|)) := by
  intro tol hAE
  have hE_nn : 0 ≤ ‖E‖ := norm_nonneg E
  have htol_inv : tol⁻¹ =
      (A.singularValue (Fintype.card ι - p - 1) + A.singularValue (Fintype.card ι - p)) / 2 :=
    inv_inv _
  have hweyl (j : Fin (Fintype.card ι)) : |hA.eigenvalues₀ j - hAE.eigenvalues₀ j| ≤ ‖E‖ := by
    simpa using hA.abs_eigenvalues₀_sub_le_norm hAE j
  refine ⟨fun j ↦ ⟨fun h ↦ by linarith [(hwin j).1 h], fun h ↦ by linarith [(hwin j).2 h]⟩,
    fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h0 := abs_sub_le (hAE.eigenvalues₀ j) (hA.eigenvalues₀ j) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at h0; linarith [(hwin j).1 h, hweyl j]
  · have h0 := abs_sub_le (hA.eigenvalues₀ j) (hAE.eigenvalues₀ j) 0
    rw [sub_zero, sub_zero] at h0; linarith [(hwin j).2 h, hweyl j]

private lemma heig_of_two_rects {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {k lo hi : ℕ}
    (hk_le : k ≤ hi) {b₁ b₀ a₀ a₁ tol_inv : ℝ}
    (hb : b₁ < b₀) (hb₀ : b₀ < 0) (ha₀ : 0 < a₀) (ha : a₀ < a₁)
    (hwin : ∀ j : Fin (Fintype.card ι),
      ((lo ≤ (j : ℕ) ∧ (j : ℕ) < hi) → |hM.eigenvalues₀ j| ≤ tol_inv) ∧
      (((j : ℕ) < lo ∨ hi ≤ (j : ℕ)) → tol_inv < |hM.eigenvalues₀ j|))
    (hsep : ∀ j : Fin (Fintype.card ι),
      ((j : ℕ) < lo → a₁ < hM.eigenvalues₀ j) ∧
      ((lo ≤ (j : ℕ) ∧ (j : ℕ) < k) → a₀ < hM.eigenvalues₀ j ∧ hM.eigenvalues₀ j < a₁) ∧
      ((k ≤ (j : ℕ) ∧ (j : ℕ) < hi) → b₁ < hM.eigenvalues₀ j ∧ hM.eigenvalues₀ j < b₀) ∧
      (hi ≤ (j : ℕ) → hM.eigenvalues₀ j < b₁)) :
    (∀ i : ι, |hM.eigenvalues i| ≤ tol_inv ↔
      (b₁ < hM.eigenvalues i ∧ hM.eigenvalues i < b₀) ∨
      (a₀ < hM.eigenvalues i ∧ hM.eigenvalues i < a₁)) ∧
    (∀ i : ι, hM.eigenvalues i ≠ b₁ ∧ hM.eigenvalues i ≠ b₀ ∧
      hM.eigenvalues i ≠ a₀ ∧ hM.eigenvalues i ≠ a₁) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hmain (j : Fin (Fintype.card ι)) :
      (|hM.eigenvalues₀ j| ≤ tol_inv ↔
        (b₁ < hM.eigenvalues₀ j ∧ hM.eigenvalues₀ j < b₀) ∨
        (a₀ < hM.eigenvalues₀ j ∧ hM.eigenvalues₀ j < a₁)) ∧
      (hM.eigenvalues₀ j ≠ b₁ ∧ hM.eigenvalues₀ j ≠ b₀ ∧
        hM.eigenvalues₀ j ≠ a₀ ∧ hM.eigenvalues₀ j ≠ a₁) := by
    rcases lt_or_ge (j : ℕ) lo with h1 | h1
    · have := (hsep j).1 h1; have hn := not_le.mpr ((hwin j).2 (Or.inl h1))
      exact ⟨⟨fun h ↦ absurd h hn, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith⟩,
        by linarith, by linarith, by linarith, by linarith⟩
    · rcases lt_or_ge (j : ℕ) k with h2 | h2
      · have hin := (hsep j).2.1 ⟨h1, h2⟩
        exact ⟨by simp [(hwin j).1 ⟨h1, by omega⟩, hin],
          by linarith, by linarith, hin.1.ne', hin.2.ne⟩
      · rcases lt_or_ge (j : ℕ) hi with h3 | h3
        · have hin := (hsep j).2.2.1 ⟨h2, h3⟩
          exact ⟨by simp [(hwin j).1 ⟨h1, h3⟩, hin],
            hin.1.ne', hin.2.ne, by linarith, by linarith⟩
        · have := (hsep j).2.2.2 h3; have hn := not_le.mpr ((hwin j).2 (Or.inr h3))
          exact ⟨⟨fun h ↦ absurd h hn, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith⟩,
            by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨fun i ↦ by obtain ⟨j, rfl⟩ := e.surjective i
                    rw [hM.eigenvalues_apply_equivOfCardEq]; exact (hmain j).1,
         fun i ↦ by obtain ⟨j, rfl⟩ := e.surjective i
                    rw [hM.eigenvalues_apply_equivOfCardEq]; exact (hmain j).2⟩

private lemma heig_of_one_rect {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {lo hi : ℕ}
    {x₀ x₁ tol_inv : ℝ} (hx : x₀ < x₁)
    (hwin : ∀ j : Fin (Fintype.card ι),
      ((lo ≤ (j : ℕ) ∧ (j : ℕ) < hi) → |hM.eigenvalues₀ j| ≤ tol_inv) ∧
      (((j : ℕ) < lo ∨ hi ≤ (j : ℕ)) → tol_inv < |hM.eigenvalues₀ j|))
    (hsep : ∀ j : Fin (Fintype.card ι),
      ((lo ≤ (j : ℕ) ∧ (j : ℕ) < hi) → x₀ < hM.eigenvalues₀ j ∧ hM.eigenvalues₀ j < x₁) ∧
      (((j : ℕ) < lo ∨ hi ≤ (j : ℕ)) → hM.eigenvalues₀ j < x₀ ∨ x₁ < hM.eigenvalues₀ j)) :
    (∀ i : ι, |hM.eigenvalues i| ≤ tol_inv ↔
      x₀ < hM.eigenvalues i ∧ hM.eigenvalues i < x₁) ∧
    (∀ i : ι, hM.eigenvalues i ≠ x₀ ∧ hM.eigenvalues i ≠ x₁) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hmain (j : Fin (Fintype.card ι)) :
      (|hM.eigenvalues₀ j| ≤ tol_inv ↔ x₀ < hM.eigenvalues₀ j ∧ hM.eigenvalues₀ j < x₁) ∧
      (hM.eigenvalues₀ j ≠ x₀ ∧ hM.eigenvalues₀ j ≠ x₁) := by
    by_cases h : lo ≤ (j : ℕ) ∧ (j : ℕ) < hi
    · have hin := (hsep j).1 h
      exact ⟨by simp [(hwin j).1 h, hin], hin.1.ne', hin.2.ne⟩
    · have hout : (j : ℕ) < lo ∨ hi ≤ (j : ℕ) := by omega
      have hn := not_le.mpr ((hwin j).2 hout)
      rcases (hsep j).2 hout with hl | hr <;>
        exact ⟨⟨fun h' ↦ absurd h' hn, fun ⟨_, _⟩ ↦ by linarith⟩, by linarith, by linarith⟩
  exact ⟨fun i ↦ by obtain ⟨j, rfl⟩ := e.surjective i
                    rw [hM.eigenvalues_apply_equivOfCardEq]; exact (hmain j).1,
         fun i ↦ by obtain ⟨j, rfl⟩ := e.surjective i
                    rw [hM.eigenvalues_apply_equivOfCardEq]; exact (hmain j).2⟩

private lemma symm_contour_setup [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p lo hi : ℕ} (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((lo ≤ (i : ℕ) ∧ (i : ℕ) < hi) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (((i : ℕ) < lo ∨ hi ≤ (i : ℕ)) →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_sv : δ ≤ A.singularValue (Fintype.card ι - 1))
    (hpert1 : 4 * ‖E‖ < δ) :
    let tol :=
      ((A.singularValue (Fintype.card ι - p - 1) + A.singularValue (Fintype.card ι - p)) / 2)⁻¹
    let hAE := hA.add hE
    IsUnit (A + E) ∧ 0 < 2 * A.singularValue 0 ∧ ‖E‖ ≤ min (2 * A.singularValue 0) (δ / 4) ∧
      0 < tol ∧
      (∀ j : ℕ, j < p → tol ≤ (Matrix.toEuclideanLin A⁻¹).singularValues j) ∧
      (Matrix.toEuclideanLin A⁻¹).singularValues p < tol ∧
      (∀ j : ℕ, j < p → tol ≤ (Matrix.toEuclideanLin (A + E)⁻¹).singularValues j) ∧
      (Matrix.toEuclideanLin (A + E)⁻¹).singularValues p < tol ∧
      (∀ j : Fin (Fintype.card ι), ((lo ≤ (j : ℕ) ∧ (j : ℕ) < hi) →
        |hA.eigenvalues₀ j| ≤ tol⁻¹) ∧ (((j : ℕ) < lo ∨ hi ≤ (j : ℕ)) →
        tol⁻¹ < |hA.eigenvalues₀ j|)) ∧
      (∀ j : Fin (Fintype.card ι), ((lo ≤ (j : ℕ) ∧ (j : ℕ) < hi) →
        |hAE.eigenvalues₀ j| ≤ tol⁻¹) ∧ (((j : ℕ) < lo ∨ hi ≤ (j : ℕ)) →
        tol⁻¹ < |hAE.eigenvalues₀ j|)) := by
  obtain ⟨hAEunit, _⟩ := hermitian_add_isUnit_and_sign_split hA hunit hE hsign (by linarith)
  have hσ₁ := hermitian_singularValue_zero_pos hA hunit
  have hE_le : ‖E‖ ≤ min (2 * A.singularValue 0) (δ / 4) := le_min
    (by linarith [hδ_sv, A.singularValue_antitone (Nat.zero_le (Fintype.card ι - 1))])
    (by linarith)
  obtain ⟨htol, hAlo, hAhi, hAElo, hAEhi⟩ :=
    inv_singularValues_sep hA hunit hE hAEunit hp1 hpn hpert2
  obtain ⟨hwinA, hwinAE⟩ := win_abs_le_tol hA hE hwin hpert2
  exact ⟨hAEunit, by positivity, hE_le, htol, hAlo, hAhi, hAElo, hAEhi, hwinA, hwinAE⟩

private lemma two_rect_perturbation_engine [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p lo hi : ℕ} (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι) (hk_le : k ≤ hi)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((lo ≤ (i : ℕ) ∧ (i : ℕ) < hi) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (((i : ℕ) < lo ∨ hi ≤ (i : ℕ)) →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p))
    {b₁ b₀ a₀ a₁ δ : ℝ} (hb : b₁ < b₀) (hb₀ : b₀ < 0) (ha₀ : 0 < a₀) (ha : a₀ < a₁)
    (hδ_pos : 0 < δ) (hδ_sv : δ ≤ A.singularValue (Fintype.card ι - 1)) (hpert1 : 4 * ‖E‖ < δ)
    (hb₁ : SepAt A E hA hE δ b₁ hi) (hb₀_sep : SepAt A E hA hE δ b₀ k)
    (ha₀_sep : SepAt A E hA hE δ a₀ k) (ha₁ : SepAt A E hA hE δ a₁ lo) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      2 * contourF1 A E b₁ b₀ (2 * A.singularValue 0) +
        2 * contourF1 A E a₀ a₁ (2 * A.singularValue 0) := by
  obtain ⟨hAEunit, hT, hE_le, htol, hAlo, hAhi, hAElo, hAEhi, hwinA, hwinAE⟩ :=
    symm_contour_setup hA hunit hE hp1 hpn hsign hwin hpert2 hδ_pos hδ_sv hpert1
  have hAE := hA.add hE
  set T := 2 * A.singularValue 0
  obtain ⟨hiffA, hbdA⟩ := heig_of_two_rects hA hk_le hb hb₀ ha₀ ha hwinA fun j ↦
    ⟨fun hj ↦ (ha₁.2.2.1 j).1 hj, fun ⟨h1, h2⟩ ↦ ⟨(ha₀_sep.2.2.1 j).1 h2, (ha₁.2.2.1 j).2 h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(hb₁.2.2.1 j).1 h2, (hb₀_sep.2.2.1 j).2 h1⟩, fun hj ↦ (hb₁.2.2.1 j).2 hj⟩
  obtain ⟨hiffAE, hbdAE⟩ := heig_of_two_rects hAE hk_le hb hb₀ ha₀ ha hwinAE fun j ↦
    ⟨fun hj ↦ (ha₁.2.2.2 j).1 hj, fun ⟨h1, h2⟩ ↦ ⟨(ha₀_sep.2.2.2 j).1 h2, (ha₁.2.2.2 j).2 h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(hb₁.2.2.2 j).1 h2, (hb₀_sep.2.2.2 j).2 h1⟩, fun hj ↦ (hb₁.2.2.2 j).2 hj⟩
  obtain ⟨hneAb, hneAEb, hboot_b⟩ := rect_resolvent_boot hA hE hb.le hT
    (fun h ↦ absurd (h.2.trans_lt hb₀) (lt_irrefl 0)) hδ_pos hE_le hb₁ hb₀_sep
  obtain ⟨hneAa, hneAEa, hboot_a⟩ := rect_resolvent_boot hA hE ha.le hT
    (fun h ↦ absurd (ha₀.trans_le h.1) (lt_irrefl 0)) hδ_pos hE_le ha₀_sep ha₁
  have hF_le := norm_sub_le_add_contourF_of_rectContourIntegral hA hAE hb hb₀ ha₀ ha hT
    hneAb hneAEb hneAa hneAEa
    (symm_truncatedSVD_inv_eq_add_rectContourIntegral hA hunit hb hb₀ ha₀ ha hT htol
      hAlo hAhi hiffA hbdA)
    (symm_truncatedSVD_inv_eq_add_rectContourIntegral hAE hAEunit hb hb₀ ha₀ ha hT htol
      hAElo hAEhi hiffAE hbdAE)
  linarith

private lemma one_rect_perturbation_engine [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p lo hi : ℕ} (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((lo ≤ (i : ℕ) ∧ (i : ℕ) < hi) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (((i : ℕ) < lo ∨ hi ≤ (i : ℕ)) →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p))
    {x₀ x₁ δ : ℝ} (hx : x₀ < x₁) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (hδ_pos : 0 < δ) (hδ_sv : δ ≤ A.singularValue (Fintype.card ι - 1)) (hpert1 : 4 * ‖E‖ < δ)
    (hx₀ : SepAt A E hA hE δ x₀ hi) (hx₁ : SepAt A E hA hE δ x₁ lo) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      2 * contourF1 A E x₀ x₁ (2 * A.singularValue 0) := by
  obtain ⟨hAEunit, hT, hE_le, htol, hAlo, hAhi, hAElo, hAEhi, hwinA, hwinAE⟩ :=
    symm_contour_setup hA hunit hE hp1 hpn hsign hwin hpert2 hδ_pos hδ_sv hpert1
  have hAE := hA.add hE
  set T := 2 * A.singularValue 0
  obtain ⟨hiffA, hbdA⟩ := heig_of_one_rect hA hx hwinA fun j ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨(hx₀.2.2.1 j).1 h2, (hx₁.2.2.1 j).2 h1⟩,
      fun hout ↦ hout.elim (fun h ↦ Or.inr ((hx₁.2.2.1 j).1 h))
        (fun h ↦ Or.inl ((hx₀.2.2.1 j).2 h))⟩
  obtain ⟨hiffAE, hbdAE⟩ := heig_of_one_rect hAE hx hwinAE fun j ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨(hx₀.2.2.2 j).1 h2, (hx₁.2.2.2 j).2 h1⟩,
      fun hout ↦ hout.elim (fun h ↦ Or.inr ((hx₁.2.2.2 j).1 h))
        (fun h ↦ Or.inl ((hx₀.2.2.2 j).2 h))⟩
  obtain ⟨hneA, hneAE, hboot⟩ := rect_resolvent_boot hA hE hx.le hT h0 hδ_pos hE_le hx₀ hx₁
  have hF_le := norm_sub_le_contourF_of_rectContourIntegral hA hAE hx hT h0 hneA hneAE
    (symm_truncatedSVD_inv_eq_rectContourIntegral hA hunit hx h0 hT htol hAlo hAhi hiffA hbdA)
    (symm_truncatedSVD_inv_eq_rectContourIntegral hAE hAEunit hx h0 hT htol
      hAElo hAEhi hiffAE hbdAE)
  exact hF_le.trans hboot

private lemma pos_gap_absorb {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < Fintype.card ι)
    (hpos : 0 < hA.eigenvalues₀ ⟨m, hmn⟩) (hgap : 0 < eigGap hA (m - 1))
    (E : Matrix ι ι ℝ) {c : ℝ} (hc1 : c ≤ 1) :
    c * ‖E‖ / A.singularValue 0 ^ 2 ≤
      ‖E‖ / (hA.eigenvalues₀ ⟨m - 1, by omega⟩ * eigGap hA (m - 1)) := by
  have hgap_eq := eigGap_sub_eq hA hm1 hmn
  have hhi_pos : 0 < hA.eigenvalues₀ ⟨m - 1, by omega⟩ := by linarith
  have hhi_le : hA.eigenvalues₀ ⟨m - 1, by omega⟩ ≤ A.singularValue 0 :=
    (le_abs_self _).trans (hermitian_abs_eigenvalues₀_le_singularValue_zero hA _)
  have h1 : c * ‖E‖ / A.singularValue 0 ^ 2 ≤ 1 * ‖E‖ / A.singularValue 0 ^ 2 := by gcongr
  rw [one_mul] at h1
  exact h1.trans (div_le_div_of_nonneg_left (norm_nonneg E) (mul_pos hhi_pos hgap) (by nlinarith))

private lemma neg_gap_absorb {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < Fintype.card ι)
    (hneg : hA.eigenvalues₀ ⟨m - 1, by omega⟩ < 0) (hgap : 0 < eigGap hA (m - 1))
    (E : Matrix ι ι ℝ) {c : ℝ} (hc1 : c ≤ 1) :
    c * ‖E‖ / A.singularValue 0 ^ 2 ≤
      ‖E‖ / (|hA.eigenvalues₀ ⟨m, hmn⟩| * eigGap hA (m - 1)) := by
  have hgap_eq := eigGap_sub_eq hA hm1 hmn
  have hlo_neg : hA.eigenvalues₀ ⟨m, hmn⟩ < 0 := by linarith
  have hlo_abs_le := hermitian_abs_eigenvalues₀_le_singularValue_zero hA ⟨m, hmn⟩
  have hgap_le : eigGap hA (m - 1) ≤ |hA.eigenvalues₀ ⟨m, hmn⟩| := by
    rw [hgap_eq, abs_of_neg hlo_neg]; linarith
  have hprod_pos := mul_pos (abs_pos.mpr hlo_neg.ne) hgap
  have h1 : c * ‖E‖ / A.singularValue 0 ^ 2 ≤ 1 * ‖E‖ / A.singularValue 0 ^ 2 := by gcongr
  rw [one_mul] at h1
  exact h1.trans (div_le_div_of_nonneg_left (norm_nonneg E) hprod_pos
    (by nlinarith [abs_nonneg (hA.eigenvalues₀ ⟨m, hmn⟩)]))

private lemma half_add_two_inv_two_pi_le_one :
    (1 / 2 : ℝ) + (2 * π)⁻¹ + (2 * π)⁻¹ ≤ 1 := by
  have hpi : (2 * π)⁻¹ + (2 * π)⁻¹ = π⁻¹ := by field_simp [Real.pi_ne_zero]; ring
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) Real.two_le_pi]

private lemma box_extra_exact_absorb (A E : Matrix ι ι ℝ) :
    (1 / 2 + (2 * π)⁻¹) * ‖E‖ / A.singularValue 0 ^ 2 ≤ ‖E‖ / A.singularValue 0 ^ 2 := by
  have hc : (1 / 2 : ℝ) + (2 * π)⁻¹ ≤ 1 := by
    linarith [half_add_two_inv_two_pi_le_one, show (0 : ℝ) ≤ (2 * π)⁻¹ by positivity]
  have hnn : 0 ≤ ‖E‖ / A.singularValue 0 ^ 2 := by positivity
  simpa [mul_div_assoc] using (mul_le_mul_of_nonneg_right hc hnn).trans_eq (one_mul _)

private lemma pos_gap_interval_props {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) (hk_le : k ≤ Fintype.card ι)
    (hpos : 0 < hA.eigenvalues₀ ⟨k - 1, by omega⟩) (hgap : 0 < eigGap hA (m - 1)) :
    0 < hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2 ∧
      hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2 <
        (hA.eigenvalues₀ ⟨m - 1, by omega⟩ + hA.eigenvalues₀ ⟨m, by omega⟩) / 2 ∧
      |(hA.eigenvalues₀ ⟨m - 1, by omega⟩ + hA.eigenvalues₀ ⟨m, by omega⟩) / 2 -
        hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2| ≤ 2 * A.singularValue 0 := by
  have hgap_eq := eigGap_sub_eq hA hm1 (hmk.trans_le hk_le)
  have hge := hA.eigenvalues₀_antitone
    (Fin.mk_le_mk.mpr (by omega) : ⟨m, by omega⟩ ≤ ⟨k - 1, by omega⟩)
  have hhi_le : hA.eigenvalues₀ ⟨m - 1, by omega⟩ ≤ A.singularValue 0 :=
    (le_abs_self _).trans (hermitian_abs_eigenvalues₀_le_singularValue_zero hA _)
  refine ⟨by positivity, by linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩

private lemma neg_gap_interval_props {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {k m : ℕ} (hkm : k < m) (hmn : m < Fintype.card ι)
    (hneg : hA.eigenvalues₀ ⟨k, by omega⟩ < 0) (hgap : 0 < eigGap hA (m - 1)) :
    (hA.eigenvalues₀ ⟨m - 1, by omega⟩ + hA.eigenvalues₀ ⟨m, hmn⟩) / 2 <
        hA.eigenvalues₀ ⟨k, by omega⟩ / 2 ∧
      hA.eigenvalues₀ ⟨k, by omega⟩ / 2 < 0 ∧
      |hA.eigenvalues₀ ⟨k, by omega⟩ / 2 -
        (hA.eigenvalues₀ ⟨m - 1, by omega⟩ + hA.eigenvalues₀ ⟨m, hmn⟩) / 2| ≤
        2 * A.singularValue 0 := by
  have hgap_eq := eigGap_sub_eq hA (by omega) hmn
  have hle := hA.eigenvalues₀_antitone
    (Fin.mk_le_mk.mpr (by omega) : ⟨k, by omega⟩ ≤ ⟨m - 1, by omega⟩)
  have hlo_ge : -A.singularValue 0 ≤ hA.eigenvalues₀ ⟨m, hmn⟩ := by
    linarith [neg_abs_le (hA.eigenvalues₀ ⟨m, hmn⟩),
      hermitian_abs_eigenvalues₀_le_singularValue_zero hA ⟨m, hmn⟩]
  refine ⟨by linarith, by linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩

private lemma pos_box_interval_props [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hunit : IsUnit A) {k : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ Fintype.card ι)
    (hpos : 0 < hA.eigenvalues₀ ⟨k - 1, by omega⟩) :
    0 < hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2 ∧
      hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2 < 2 * A.singularValue 0 ∧
      |2 * A.singularValue 0 - hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2| ≤
        2 * A.singularValue 0 := by
  have hσ₁ := hermitian_singularValue_zero_pos hA hunit
  have hle : hA.eigenvalues₀ ⟨k - 1, by omega⟩ ≤ A.singularValue 0 :=
    (le_abs_self _).trans (hermitian_abs_eigenvalues₀_le_singularValue_zero hA _)
  refine ⟨by positivity, by linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩

private lemma neg_box_interval_props [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hunit : IsUnit A) {k : ℕ} (hkn : k < Fintype.card ι)
    (hneg : hA.eigenvalues₀ ⟨k, hkn⟩ < 0) :
    -(2 * A.singularValue 0) < hA.eigenvalues₀ ⟨k, hkn⟩ / 2 ∧
      hA.eigenvalues₀ ⟨k, hkn⟩ / 2 < 0 ∧
      |hA.eigenvalues₀ ⟨k, hkn⟩ / 2 - -(2 * A.singularValue 0)| ≤ 2 * A.singularValue 0 := by
  have hσ₁ := hermitian_singularValue_zero_pos hA hunit
  have hge : -A.singularValue 0 ≤ hA.eigenvalues₀ ⟨k, hkn⟩ := by
    linarith [neg_abs_le (hA.eigenvalues₀ ⟨k, hkn⟩),
      hermitian_abs_eigenvalues₀_le_singularValue_zero hA ⟨k, hkn⟩]
  refine ⟨by linarith, by linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩

private lemma rect_contourF1_pi_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (E : Matrix ι ι ℝ) {x₀ x₁ v₀ v₁ : ℝ}
    (hlen : |x₁ - x₀| ≤ 2 * A.singularValue 0)
    (hm0 : vertFirstOrderM A E x₀ (2 * A.singularValue 0) ≤ π * v₀)
    (hm1 : vertFirstOrderM A E x₁ (2 * A.singularValue 0) ≤ π * v₁) :
    2 * contourF1 A E x₀ x₁ (2 * A.singularValue 0) ≤
      v₀ + v₁ + ‖E‖ / (2 * π * A.singularValue 0 ^ 2) := by
  have hσ₁ := hermitian_singularValue_zero_pos hA hunit
  have hT : 0 < 2 * A.singularValue 0 := by positivity
  have hN := horizResolventN_le_inv_sq hA hT hlen
  have htop := (horizArcIntegral_firstOrder_le hA E x₀ x₁ hT.ne').trans
    (mul_le_mul_of_nonneg_left hN.1 (norm_nonneg E))
  have hbot := (horizArcIntegral_firstOrder_le hA E x₀ x₁ (neg_ne_zero.mpr hT.ne')).trans
    (mul_le_mul_of_nonneg_left hN.2 (norm_nonneg E))
  rw [contourF1_def, rectArcIntegral_def, ← vertFirstOrderM_def, ← vertFirstOrderM_def,
    ← mul_assoc, show (2 : ℝ) * (2 * π)⁻¹ = π⁻¹ by field_simp [Real.pi_ne_zero]]
  calc π⁻¹ * _ ≤ π⁻¹ * (π * v₀ + π * v₁ + 2 * (‖E‖ * (1 / (2 * A.singularValue 0) ^ 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = v₀ + v₁ + ‖E‖ / (2 * π * A.singularValue 0 ^ 2) := by
      field_simp [Real.pi_ne_zero, hσ₁.ne']

private lemma two_contourF1_neg_gap_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (E : Matrix ι ι ℝ) {k m : ℕ}
    (hkm : k < m) (hmn : m < Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    (hgap : 0 < eigGap hA (m - 1)) :
    2 * contourF1 A E
        ((hA.eigenvalues₀ ⟨m - 1, by omega⟩ + hA.eigenvalues₀ ⟨m, hmn⟩) / 2)
        (hA.eigenvalues₀ ⟨k, by omega⟩ / 2) (2 * A.singularValue 0) ≤
      4 * ‖E‖ / |hA.eigenvalues₀ ⟨k, by omega⟩| ^ 2 +
      4 * ‖E‖ / (|hA.eigenvalues₀ ⟨m, hmn⟩| * eigGap hA (m - 1)) +
      ‖E‖ / (2 * π * A.singularValue 0 ^ 2) := by
  have hneg_k := (hsplit ⟨k, by omega⟩).2 (by simp)
  have hneg_m := (hsplit ⟨m - 1, by omega⟩).2 (by simp; omega)
  have hσ₁ := hermitian_singularValue_zero_pos hA hunit
  have hlen := (neg_gap_interval_props hA hkm hmn hneg_k hgap).2.2
  have hM0 := vertFirstOrderM_neg_inner_le hA E (by omega : k < Fintype.card ι) hsplit
    (by positivity : 0 ≤ 2 * A.singularValue 0)
  have hM1 := vertFirstOrderM_neg_outer_le hA E (k := k) (p := m - k) (k₁ := 0)
    (by omega) (by omega) (by convert hneg_m using 2; ext; dsimp; omega)
    (by convert hgap using 2; omega) (by positivity : 0 ≤ 2 * A.singularValue 0)
  simp only [Nat.sub_zero, Nat.add_sub_cancel' hkm.le] at hM1
  exact (rect_contourF1_pi_le hA hunit E hlen
    (v₀ := 4 * ‖E‖ / (|hA.eigenvalues₀ ⟨m, hmn⟩| * eigGap hA (m - 1)))
    (v₁ := 4 * ‖E‖ / |hA.eigenvalues₀ ⟨k, by omega⟩| ^ 2)
    (hM1.trans_eq (by ring)) (hM0.trans_eq (by ring))).trans_eq (by ring)

private lemma pos_gap_contour_absorb [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (E : Matrix ι ι ℝ) {k m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m < k) (hk_le : k ≤ Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    (hgap : 0 < eigGap hA (m - 1)) {c : ℝ} (hc : c + (2 * π)⁻¹ ≤ 1) :
    2 * contourF1 A E (hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2)
        ((hA.eigenvalues₀ ⟨m - 1, by omega⟩ + hA.eigenvalues₀ ⟨m, by omega⟩) / 2)
        (2 * A.singularValue 0) + c * ‖E‖ / A.singularValue 0 ^ 2 ≤
      4 * ‖E‖ / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 +
      5 * ‖E‖ / (hA.eigenvalues₀ ⟨m - 1, by omega⟩ * eigGap hA (m - 1)) := by
  have hpos_k := (hsplit ⟨k - 1, by omega⟩).1 (by simp; omega)
  have hpos_m := (hsplit ⟨m, by omega⟩).1 (by simp; omega)
  have hσ₁ := hermitian_singularValue_zero_pos hA hunit
  have hlen := (pos_gap_interval_props hA hm1 hmk hk_le hpos_k hgap).2.2
  have hM0 := vertFirstOrderM_pos_inner_le hA E (by omega) hk_le hsplit
    (by positivity : 0 ≤ 2 * A.singularValue 0)
  have hM1 := vertFirstOrderM_pos_outer_le hA E (k := k) (k₁ := k - m)
    (by omega) (by omega) hk_le (by convert hpos_m using 2; ext; dsimp; omega)
    (by convert hgap using 2; omega) (by positivity : 0 ≤ 2 * A.singularValue 0)
  simp only [Nat.sub_sub_self hmk.le] at hM1
  have hF := rect_contourF1_pi_le hA hunit E hlen
    (v₀ := 4 * ‖E‖ / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2)
    (v₁ := 4 * ‖E‖ / (hA.eigenvalues₀ ⟨m - 1, by omega⟩ * eigGap hA (m - 1)))
    (hM0.trans_eq (by ring)) (hM1.trans_eq (by ring))
  have habs := pos_gap_absorb hA hm1 (hmk.trans_le hk_le) hpos_m hgap E hc
  have h_eq : ‖E‖ / (2 * π * A.singularValue 0 ^ 2) + c * ‖E‖ / A.singularValue 0 ^ 2 =
      (c + (2 * π)⁻¹) * ‖E‖ / A.singularValue 0 ^ 2 := by
    field_simp [Real.pi_ne_zero, hσ₁.ne']; ring
  have h41 : 4 * ‖E‖ / (hA.eigenvalues₀ ⟨m - 1, by omega⟩ * eigGap hA (m - 1)) +
      ‖E‖ / (hA.eigenvalues₀ ⟨m - 1, by omega⟩ * eigGap hA (m - 1)) =
      5 * ‖E‖ / (hA.eigenvalues₀ ⟨m - 1, by omega⟩ * eigGap hA (m - 1)) := by ring
  linarith

private lemma neg_gap_contour_absorb [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (E : Matrix ι ι ℝ) {k m : ℕ}
    (hkm : k < m) (hmn : m < Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    (hgap : 0 < eigGap hA (m - 1)) {c : ℝ} (hc : c + (2 * π)⁻¹ ≤ 1) :
    2 * contourF1 A E
        ((hA.eigenvalues₀ ⟨m - 1, by omega⟩ + hA.eigenvalues₀ ⟨m, hmn⟩) / 2)
        (hA.eigenvalues₀ ⟨k, by omega⟩ / 2) (2 * A.singularValue 0) +
        c * ‖E‖ / A.singularValue 0 ^ 2 ≤
      4 * ‖E‖ / |hA.eigenvalues₀ ⟨k, by omega⟩| ^ 2 +
      5 * ‖E‖ / (|hA.eigenvalues₀ ⟨m, hmn⟩| * eigGap hA (m - 1)) := by
  have hF := two_contourF1_neg_gap_le hA hunit E hkm hmn hsplit hgap
  have habs := neg_gap_absorb hA (by omega) hmn
    ((hsplit ⟨m - 1, by omega⟩).2 (by simp; omega)) hgap E hc
  have hσ₁ := hermitian_singularValue_zero_pos hA hunit
  have h_eq : ‖E‖ / (2 * π * A.singularValue 0 ^ 2) + c * ‖E‖ / A.singularValue 0 ^ 2 =
      (c + (2 * π)⁻¹) * ‖E‖ / A.singularValue 0 ^ 2 := by
    field_simp [Real.pi_ne_zero, hσ₁.ne']; ring
  have h41 : 4 * ‖E‖ / (|hA.eigenvalues₀ ⟨m, hmn⟩| * eigGap hA (m - 1)) +
      ‖E‖ / (|hA.eigenvalues₀ ⟨m, hmn⟩| * eigGap hA (m - 1)) =
      5 * ‖E‖ / (|hA.eigenvalues₀ ⟨m, hmn⟩| * eigGap hA (m - 1)) := by ring
  linarith

private lemma two_contourF1_pos_box_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (E : Matrix ι ι ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk_le : k ≤ Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0)) :
    2 * contourF1 A E (hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2) (2 * A.singularValue 0)
        (2 * A.singularValue 0) ≤
      4 * ‖E‖ / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 +
      (1 / 2 + (2 * π)⁻¹) * ‖E‖ / A.singularValue 0 ^ 2 := by
  have hσ₁ := hermitian_singularValue_zero_pos hA hunit
  have hlen := (pos_box_interval_props hA hunit hk1 hk_le
    ((hsplit ⟨k - 1, by omega⟩).1 (by simp; omega))).2.2
  have hM0 := vertFirstOrderM_pos_inner_le hA E hk1 hk_le hsplit
    (by positivity : 0 ≤ 2 * A.singularValue 0)
  have hM1 := vertFirstOrderM_two_sigma_le hA hunit E (2 * A.singularValue 0)
    (Or.inl rfl) (2 * A.singularValue 0) (by positivity)
  have hF := rect_contourF1_pi_le hA hunit E hlen
    (v₀ := 4 * ‖E‖ / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2)
    (v₁ := ‖E‖ / (2 * A.singularValue 0 ^ 2))
    (hM0.trans_eq (by ring)) (hM1.trans_eq (by ring))
  have heq : ‖E‖ / (2 * A.singularValue 0 ^ 2) + ‖E‖ / (2 * π * A.singularValue 0 ^ 2) =
      (1 / 2 + (2 * π)⁻¹) * ‖E‖ / A.singularValue 0 ^ 2 := by
    field_simp [Real.pi_ne_zero, hσ₁.ne']
  linarith

private lemma two_contourF1_neg_box_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (E : Matrix ι ι ℝ) {k : ℕ}
    (hkn : k < Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0)) :
    2 * contourF1 A E (-(2 * A.singularValue 0)) (hA.eigenvalues₀ ⟨k, hkn⟩ / 2)
        (2 * A.singularValue 0) ≤
      4 * ‖E‖ / |hA.eigenvalues₀ ⟨k, hkn⟩| ^ 2 +
      (1 / 2 + (2 * π)⁻¹) * ‖E‖ / A.singularValue 0 ^ 2 := by
  have hσ₁ := hermitian_singularValue_zero_pos hA hunit
  have hlen := (neg_box_interval_props hA hunit hkn ((hsplit ⟨k, hkn⟩).2 (by simp))).2.2
  have hM0 := vertFirstOrderM_neg_inner_le hA E hkn hsplit
    (by positivity : 0 ≤ 2 * A.singularValue 0)
  have hM1 := vertFirstOrderM_two_sigma_le hA hunit E (-(2 * A.singularValue 0))
    (Or.inr rfl) (2 * A.singularValue 0) (by positivity)
  have hF := rect_contourF1_pi_le hA hunit E hlen
    (v₀ := ‖E‖ / (2 * A.singularValue 0 ^ 2))
    (v₁ := 4 * ‖E‖ / |hA.eigenvalues₀ ⟨k, hkn⟩| ^ 2)
    (hM1.trans_eq (by ring)) (hM0.trans_eq (by ring))
  have heq : ‖E‖ / (2 * A.singularValue 0 ^ 2) + ‖E‖ / (2 * π * A.singularValue 0 ^ 2) =
      (1 / 2 + (2 * π)⁻¹) * ‖E‖ / A.singularValue 0 ^ 2 := by
    field_simp [Real.pi_ne_zero, hσ₁.ne']
  linarith

private lemma last_sv_le_pos_eig [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    {δ : ℝ} (hδ : δ ≤ A.singularValue (Fintype.card ι - 1)) :
    δ ≤ hA.eigenvalues₀ ⟨k - 1, by omega⟩ := by
  have h1 := hermitian_singularValue_last_le_abs_eigenvalues₀ hA ⟨k - 1, by omega⟩
  rw [abs_of_pos ((hsplit ⟨k - 1, by omega⟩).1 (by simp; omega))] at h1; exact hδ.trans h1

private lemma hwin_zero_lo {A : Matrix ι ι ℝ} {hA : A.IsHermitian} {p : ℕ}
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < p → |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (p ≤ (i : ℕ) → A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|)) :
    ∀ i : Fin (Fintype.card ι),
      ((0 ≤ (i : ℕ) ∧ (i : ℕ) < p) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (((i : ℕ) < 0 ∨ p ≤ (i : ℕ)) →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|) :=
  fun i ↦ ⟨fun ⟨_, h⟩ ↦ (hwin i).1 h, fun h ↦ h.elim (fun h0 ↦ by omega) (hwin i).2⟩

private lemma hwin_card_hi {A : Matrix ι ι ℝ} {hA : A.IsHermitian} {lo p : ℕ}
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((lo ≤ (i : ℕ) ∧ (i : ℕ) < Fintype.card ι) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      ((i : ℕ) < lo → A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|)) :
    ∀ i : Fin (Fintype.card ι),
      ((lo ≤ (i : ℕ) ∧ (i : ℕ) < Fintype.card ι) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (((i : ℕ) < lo ∨ Fintype.card ι ≤ (i : ℕ)) →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|) :=
  fun i ↦ ⟨(hwin i).1, fun h ↦ h.elim (hwin i).2 (fun h1 ↦ absurd h1 (not_le.mpr i.isLt))⟩

end PerturbationHelpers

section MainTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 4.1 (Main perturbation bound for general invertible real
symmetric matrices)**:
for invertible symmetric `A : Matrix ι ι ℝ` (`k` positive eigenvalues, `n - k` negative
eigenvalues), rank `1 ≤ p < n` where `k₁` (`1 ≤ k₁ < k`, `k₁ < p`, `k + p - k₁ < n`) of the `p`
least singular values of `A` are positive eigenvalues, if
`4 * ‖E‖ < min δ_{k-k₁} (min δ_{k+p-k₁} σ_n)` and `2 * ‖E‖ < σ_{n-p} - σ_{n-p+1}`, then
`‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤`
`4‖E‖/λ_k² + 5‖E‖/(λ_{k-k₁} δ_{k-k₁}) + 4‖E‖/|λ_{k+1}|² + 5‖E‖/(|λ_{k+p-k₁+1}| δ_{k+p-k₁})`. -/
theorem symm_perturbation_bound [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p k₁ : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι)
    (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hk1_pos : 1 ≤ k₁) (hk1_lt_k : k₁ < k) (hk1_lt_p : k₁ < p)
    (hkpk1 : k + p - k₁ < Fintype.card ι)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((k - k₁ ≤ (i : ℕ) ∧ (i : ℕ) < k + p - k₁) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (((i : ℕ) < k - k₁ ∨ k + p - k₁ ≤ (i : ℕ)) →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hpert1 : 4 * ‖E‖ < min (eigGap hA (k - k₁ - 1))
      (min (eigGap hA (k + p - k₁ - 1)) (A.singularValue (Fintype.card ι - 1))))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      4 * ‖E‖ / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 +
      5 * ‖E‖ / (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) +
      4 * ‖E‖ / |hA.eigenvalues₀ ⟨k, hkn⟩| ^ 2 +
      5 * ‖E‖ / (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1)) := by
  let n := Fintype.card ι
  let δ := min (eigGap hA (k - k₁ - 1))
    (min (eigGap hA (k + p - k₁ - 1)) (A.singularValue (n - 1)))
  have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hpert1
  have hδ_gpos : δ ≤ eigGap hA (k - k₁ - 1) := min_le_left _ _
  have hδ_gneg : δ ≤ eigGap hA (k + p - k₁ - 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_sv : δ ≤ A.singularValue (n - 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hδ_lk := last_sv_le_pos_eig hA hk1 hkn.le hsplit hδ_sv
  have hδ_lkp1 := hδ_sv.trans (hermitian_singularValue_last_le_abs_eigenvalues₀ hA ⟨k, hkn⟩)
  obtain ⟨ha₀_pos, ha, _⟩ := pos_gap_interval_props hA (by omega) (by omega : k - k₁ < k)
    hkn.le ((hsplit ⟨k - 1, by omega⟩).1 (by simp; omega)) (hδ_pos.trans_le hδ_gpos)
  obtain ⟨hb, hb₀_neg, _⟩ := neg_gap_interval_props hA (by omega : k < k + p - k₁) hkpk1
    ((hsplit ⟨k, hkn⟩).2 (by simp)) (hδ_pos.trans_le hδ_gneg)
  have h2rect := two_rect_perturbation_engine hA hunit hE hp1 hpn (by omega) hsign hwin hpert2
    hb hb₀_neg ha₀_pos ha hδ_pos hδ_sv hpert1
    (outer_gap_sep hA hE (by omega) hkpk1 hδ_gneg hpert1)
    (neg_inner_sep hA hE hkn hsplit hδ_lkp1 hpert1)
    (pos_inner_sep hA hE hk1 hkn.le hsplit hδ_lk hpert1)
    (outer_gap_sep hA hE (by omega) (by omega : k - k₁ < n) hδ_gpos hpert1)
  have hFb := two_contourF1_neg_gap_le hA hunit E (by omega : k < k + p - k₁)
    hkpk1 hsplit (hδ_pos.trans_le hδ_gneg)
  have hFa := pos_gap_contour_absorb hA hunit E (by omega) (by omega : k - k₁ < k) hkn.le
    hsplit (hδ_pos.trans_le hδ_gpos) (c := (2 * π)⁻¹)
    (by linarith [half_add_two_inv_two_pi_le_one])
  have h_eq : ‖E‖ / (2 * π * A.singularValue 0 ^ 2) =
      (2 * π)⁻¹ * ‖E‖ / A.singularValue 0 ^ 2 := by ring
  have h5' : 4 * ‖E‖ / (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1)) ≤
      5 * ‖E‖ / (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1)) := by
    have hpos_den : 0 < |hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1) :=
      mul_pos (abs_pos.mpr (hermitian_eigenvalues₀_ne_zero hA hunit _)) (hδ_pos.trans_le hδ_gneg)
    gcongr; norm_num
  linarith

/-- **Boundary variant (`k₁ = 0`)**: when all `p` least singular values are negative
(`0 ≤ k`, `k + p < n`), the bound reduces to the negative inner and outer terms. -/
theorem symm_perturbation_bound_zero_pos [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p : ℕ} (hp1 : 1 ≤ p) (hkpn : k + p < Fintype.card ι)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((k ≤ (i : ℕ) ∧ (i : ℕ) < k + p) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (((i : ℕ) < k ∨ k + p ≤ (i : ℕ)) →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hpert1 : 4 * ‖E‖ < min (eigGap hA (k + p - 1)) (A.singularValue (Fintype.card ι - 1)))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      4 * ‖E‖ / |hA.eigenvalues₀ ⟨k, by omega⟩| ^ 2 +
      5 * ‖E‖ / (|hA.eigenvalues₀ ⟨k + p, hkpn⟩| * eigGap hA (k + p - 1)) := by
  let n := Fintype.card ι
  have hkn : k < n := by omega
  have hpn : p < n := by omega
  let δ := min (eigGap hA (k + p - 1)) (A.singularValue (n - 1))
  have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hpert1
  have hδ_gneg : δ ≤ eigGap hA (k + p - 1) := min_le_left _ _
  have hδ_sv : δ ≤ A.singularValue (n - 1) := min_le_right _ _
  have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hδ_lkp1 := hδ_sv.trans (hermitian_singularValue_last_le_abs_eigenvalues₀ hA ⟨k, hkn⟩)
  obtain ⟨hb, hb₀_neg, _⟩ := neg_gap_interval_props hA (by omega : k < k + p) hkpn
    ((hsplit ⟨k, hkn⟩).2 (by simp)) (hδ_pos.trans_le hδ_gneg)
  have h1rect := one_rect_perturbation_engine hA hunit hE hp1 hpn hsign hwin hpert2
    hb (fun h ↦ absurd (h.2.trans_lt hb₀_neg) (lt_irrefl 0)) hδ_pos hδ_sv hpert1
    (outer_gap_sep hA hE (by omega) hkpn hδ_gneg hpert1)
    (neg_inner_sep hA hE hkn hsplit hδ_lkp1 hpert1)
  have hFb := neg_gap_contour_absorb hA hunit E (by omega : k < k + p) hkpn hsplit
    (hδ_pos.trans_le hδ_gneg) (c := 0)
    (by linarith [half_add_two_inv_two_pi_le_one, show (0 : ℝ) ≤ (2 * π)⁻¹ by positivity])
  simp only [zero_mul, zero_div, add_zero] at hFb
  linarith

/-- **Boundary variant (`k₁ = p < k ≤ n`)**: when all `p` least singular values are positive
(`p < k ≤ n`), the bound reduces to the positive inner and outer terms. -/
theorem symm_perturbation_bound_all_pos [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p : ℕ} (hp1 : 1 ≤ p) (hpk : p < k) (hk_le : k ≤ Fintype.card ι)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((k - p ≤ (i : ℕ) ∧ (i : ℕ) < k) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (((i : ℕ) < k - p ∨ k ≤ (i : ℕ)) →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hpert1 : 4 * ‖E‖ < min (eigGap hA (k - p - 1)) (A.singularValue (Fintype.card ι - 1)))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      4 * ‖E‖ / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 +
      5 * ‖E‖ / (hA.eigenvalues₀ ⟨k - p - 1, by omega⟩ * eigGap hA (k - p - 1)) := by
  let n := Fintype.card ι
  have hpn : p < n := by omega
  let δ := min (eigGap hA (k - p - 1)) (A.singularValue (n - 1))
  have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hpert1
  have hδ_gpos : δ ≤ eigGap hA (k - p - 1) := min_le_left _ _
  have hδ_sv : δ ≤ A.singularValue (n - 1) := min_le_right _ _
  have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hδ_lk := last_sv_le_pos_eig hA (by omega) hk_le hsplit hδ_sv
  obtain ⟨ha₀_pos, ha, _⟩ := pos_gap_interval_props hA (by omega) (by omega : k - p < k)
    hk_le ((hsplit ⟨k - 1, by omega⟩).1 (by simp; omega)) (hδ_pos.trans_le hδ_gpos)
  have h1rect := one_rect_perturbation_engine hA hunit hE hp1 hpn hsign hwin hpert2
    ha (fun h ↦ absurd (ha₀_pos.trans_le h.1) (lt_irrefl 0)) hδ_pos hδ_sv hpert1
    (pos_inner_sep hA hE (by omega) hk_le hsplit hδ_lk hpert1)
    (outer_gap_sep hA hE (by omega) (by omega : k - p < n) hδ_gpos hpert1)
  have hFa := pos_gap_contour_absorb hA hunit E (by omega) (by omega : k - p < k) hk_le hsplit
    (hδ_pos.trans_le hδ_gpos) (c := 0)
    (by linarith [half_add_two_inv_two_pi_le_one, show (0 : ℝ) ≤ (2 * π)⁻¹ by positivity])
  simp only [zero_mul, zero_div, add_zero] at hFa
  linarith

/-- **Boundary variant (`k₁ = k < p < n`)**: when all `k` positive eigenvalues belong to the
`p` least singular values (`a₁ = 2 * σ₁`), the outer positive eigengap term vanishes. -/
theorem symm_perturbation_bound_pos_top [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p < Fintype.card ι)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < p → |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (p ≤ (i : ℕ) → A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hpert1 : 4 * ‖E‖ < min (eigGap hA (p - 1)) (A.singularValue (Fintype.card ι - 1)))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      4 * ‖E‖ / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 +
      4 * ‖E‖ / |hA.eigenvalues₀ ⟨k, by omega⟩| ^ 2 +
      5 * ‖E‖ / (|hA.eigenvalues₀ ⟨p, hpn⟩| * eigGap hA (p - 1)) := by
  let n := Fintype.card ι
  have hkn : k < n := hkp.trans hpn
  have hp1 : 1 ≤ p := hk1.trans hkp.le
  let δ := min (eigGap hA (p - 1)) (A.singularValue (n - 1))
  have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hpert1
  have hδ_gneg : δ ≤ eigGap hA (p - 1) := min_le_left _ _
  have hδ_sv : δ ≤ A.singularValue (n - 1) := min_le_right _ _
  have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hδ_lk := last_sv_le_pos_eig hA hk1 hkn.le hsplit hδ_sv
  have hδ_lkp1 := hδ_sv.trans (hermitian_singularValue_last_le_abs_eigenvalues₀ hA ⟨k, hkn⟩)
  obtain ⟨ha₀_pos, ha, _⟩ := pos_box_interval_props hA hunit hk1 hkn.le
    ((hsplit ⟨k - 1, by omega⟩).1 (by simp; omega))
  obtain ⟨hb, hb₀_neg, _⟩ := neg_gap_interval_props hA hkp hpn
    ((hsplit ⟨k, hkn⟩).2 (by simp)) (hδ_pos.trans_le hδ_gneg)
  have h2rect := two_rect_perturbation_engine hA hunit hE hp1 hpn hkp.le hsign
    (hwin_zero_lo hwin) hpert2 hb hb₀_neg ha₀_pos ha hδ_pos hδ_sv hpert1
    (outer_gap_sep hA hE hp1 hpn hδ_gneg hpert1)
    (neg_inner_sep hA hE hkn hsplit hδ_lkp1 hpert1)
    (pos_inner_sep hA hE hk1 hkn.le hsplit hδ_lk hpert1) (pos_box_sep hA hE hδ_sv hpert1)
  have hFa := two_contourF1_pos_box_le hA hunit E hk1 hkn.le hsplit
  have hFb := neg_gap_contour_absorb hA hunit E hkp hpn hsplit (hδ_pos.trans_le hδ_gneg)
    (c := 1 / 2 + (2 * π)⁻¹) (by linarith [half_add_two_inv_two_pi_le_one])
  linarith

/-- **Boundary variant (`k + p - k₁ = n`)**: when all `n - k` negative eigenvalues belong to
the `p` least singular values (`b₁ = -2 * σ₁`), the outer negative eigengap term vanishes. -/
theorem symm_perturbation_bound_neg_bottom [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p k₁ : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι)
    (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hk1_pos : 1 ≤ k₁) (hk1_lt_k : k₁ < k) (hk1_lt_p : k₁ < p)
    (hkpk1_eq : k + p - k₁ = Fintype.card ι)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((k - k₁ ≤ (i : ℕ) ∧ (i : ℕ) < Fintype.card ι) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      ((i : ℕ) < k - k₁ →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hpert1 : 4 * ‖E‖ < min (eigGap hA (k - k₁ - 1)) (A.singularValue (Fintype.card ι - 1)))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      4 * ‖E‖ / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 +
      5 * ‖E‖ / (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) +
      4 * ‖E‖ / |hA.eigenvalues₀ ⟨k, hkn⟩| ^ 2 := by
  let n := Fintype.card ι
  let δ := min (eigGap hA (k - k₁ - 1)) (A.singularValue (n - 1))
  have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hpert1
  have hδ_gpos : δ ≤ eigGap hA (k - k₁ - 1) := min_le_left _ _
  have hδ_sv : δ ≤ A.singularValue (n - 1) := min_le_right _ _
  have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hδ_lk := last_sv_le_pos_eig hA hk1 hkn.le hsplit hδ_sv
  have hδ_lkp1 := hδ_sv.trans (hermitian_singularValue_last_le_abs_eigenvalues₀ hA ⟨k, hkn⟩)
  obtain ⟨ha₀_pos, ha, _⟩ := pos_gap_interval_props hA (by omega) (by omega : k - k₁ < k)
    hkn.le ((hsplit ⟨k - 1, by omega⟩).1 (by simp; omega)) (hδ_pos.trans_le hδ_gpos)
  obtain ⟨hb, hb₀_neg, _⟩ := neg_box_interval_props hA hunit hkn ((hsplit ⟨k, hkn⟩).2 (by simp))
  have hk_le_n : k ≤ Fintype.card ι :=
    (hkpk1_eq ▸ Nat.lt_sub_of_add_lt (Nat.add_lt_add_left hk1_lt_p k)).le
  have h2rect := two_rect_perturbation_engine hA hunit hE hp1 hpn hk_le_n hsign
    (hwin_card_hi hwin) hpert2 hb hb₀_neg ha₀_pos ha hδ_pos hδ_sv hpert1
    (neg_box_sep hA hE hδ_sv hpert1) (neg_inner_sep hA hE hkn hsplit hδ_lkp1 hpert1)
    (pos_inner_sep hA hE hk1 hkn.le hsplit hδ_lk hpert1)
    (outer_gap_sep hA hE (by omega) (by omega : k - k₁ < n) hδ_gpos hpert1)
  have hFa := pos_gap_contour_absorb hA hunit E (by omega) (by omega : k - k₁ < k) hkn.le
    hsplit (hδ_pos.trans_le hδ_gpos) (c := 1 / 2 + (2 * π)⁻¹)
    (by linarith [half_add_two_inv_two_pi_le_one])
  have hFb := two_contourF1_neg_box_le hA hunit E hkn hsplit
  linarith

/-- **Double-corner variant (`k₁ = k = p < n`)**: when the `p` least singular values are all `p`
positive eigenvalues, the box `[λ_p/2, 2σ₁]` yields `4‖E‖/λ_p² + ‖E‖/σ₁²`. -/
theorem symm_perturbation_bound_exact_pos [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < p ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < p → |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (p ≤ (i : ℕ) → A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hpert1 : 4 * ‖E‖ < A.singularValue (Fintype.card ι - 1))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      4 * ‖E‖ / (hA.eigenvalues₀ ⟨p - 1, by omega⟩) ^ 2 + ‖E‖ / A.singularValue 0 ^ 2 := by
  have hδ_pos : 0 < A.singularValue (Fintype.card ι - 1) := lt_of_le_of_lt (by positivity) hpert1
  have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hδ_lp := last_sv_le_pos_eig hA hp1 hpn.le hsplit le_rfl
  obtain ⟨ha₀_pos, ha, _⟩ := pos_box_interval_props hA hunit hp1 hpn.le
    ((hsplit ⟨p - 1, by omega⟩).1 (by simp; omega))
  have h1rect := one_rect_perturbation_engine hA hunit hE hp1 hpn hsign (hwin_zero_lo hwin) hpert2
    ha (fun h ↦ absurd (ha₀_pos.trans_le h.1) (lt_irrefl 0)) hδ_pos le_rfl hpert1
    (pos_inner_sep hA hE hp1 hpn.le hsplit hδ_lp hpert1) (pos_box_sep hA hE le_rfl hpert1)
  have hFa := two_contourF1_pos_box_le hA hunit E hp1 hpn.le hsplit
  have hextra := box_extra_exact_absorb A E
  linarith

/-- **Double-corner variant (`k₁ = 0 ∧ k + p = n`)**: when the `p` least singular values are
all `n - k` negative eigenvalues, `[-2σ₁, λ_{k+1}/2]` yields `4‖E‖/|λ_{k+1}|² + ‖E‖/σ₁²`. -/
theorem symm_perturbation_bound_exact_neg [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p : ℕ} (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hkp_eq : k + p = Fintype.card ι)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((k ≤ (i : ℕ) ∧ (i : ℕ) < Fintype.card ι) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      ((i : ℕ) < k → A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hpert1 : 4 * ‖E‖ < A.singularValue (Fintype.card ι - 1))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      4 * ‖E‖ / |hA.eigenvalues₀ ⟨k, by omega⟩| ^ 2 + ‖E‖ / A.singularValue 0 ^ 2 := by
  have hkn : k < Fintype.card ι := by omega
  have hδ_pos : 0 < A.singularValue (Fintype.card ι - 1) := lt_of_le_of_lt (by positivity) hpert1
  have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hδ_lkp1 := hermitian_singularValue_last_le_abs_eigenvalues₀ hA ⟨k, hkn⟩
  obtain ⟨hb, hb₀_neg, _⟩ := neg_box_interval_props hA hunit hkn ((hsplit ⟨k, hkn⟩).2 (by simp))
  have h1rect := one_rect_perturbation_engine hA hunit hE hp1 hpn hsign (hwin_card_hi hwin) hpert2
    hb (fun h ↦ absurd (h.2.trans_lt hb₀_neg) (lt_irrefl 0)) hδ_pos le_rfl hpert1
    (neg_box_sep hA hE le_rfl hpert1) (neg_inner_sep hA hE hkn hsplit hδ_lkp1 hpert1)
  have hFb := two_contourF1_neg_box_le hA hunit E hkn hsplit
  have hextra := box_extra_exact_absorb A E
  linarith

end MainTheorems

end Papers.arxiv_2510_25571
