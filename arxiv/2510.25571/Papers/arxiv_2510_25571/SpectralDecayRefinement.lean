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

public import Papers.arxiv_2510_25571.ContourSplitting

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Log-Free Spectral-Decay Perturbation Bounds (`arXiv:2510.25571v1`, Section 5)

This module formalizes the log-free spectral-decay perturbation bounds from Section 5 of Phuc
Tran and Nisheeth K. Vishnoi, *"Perturbation Bounds for
Low-Rank Inverse Approximations under Noise"* (`arXiv:2510.25571v1`), building on the spectral
block estimates and splitting remainder bounds in
`Papers.arxiv_2510_25571.SpectralBlockBounds` and `Papers.arxiv_2510_25571.ContourSplitting`:
1. **`posDef_spectralDecay_perturbation_bound`**: log-free explicit
   spectral-decay perturbation bound for positive definite `A` (`1 ≤ p ≤ r < n`), proved via
   first-order residue + second-order remainder splitting (`E = E_0 + E_1` with
   `E_0 = P_r E P_r`), avoiding any logarithmic blowup (with `exists_min_posDef_doubling_distance`,
   `r = n` case `posDef_spectralDecay_perturbation_bound_all`, and
   `posDef_spectralDecay_of_doubling_or_all`).
2. **`symm_spectral_decay_perturbation_bound`**: log-free bound for general
   invertible symmetric `A` (`1 ≤ p ≤ r < n`) with singular-value doubling `2 σ_{n-p+1} ≤ σ_{n-r}`
   on an important subset `I_r` of size `r` (plus `r = n` case
   `symm_spectral_decay_perturbation_bound_all` and `symm_spectral_decay_of_doubling_or_all`; see
   `README.md`, `## Formalization Notes`).

## Main declarations

- `exists_importantSubset_card`: existence of the `r`-element important subset `I_r` covering all
  eigenvalues below `σ_{n-r}`.
- `exists_min_posDef_doubling_distance`: existence of minimal doubling distance `r ≥ p` for SPD `A`.
- `posDef_spectralDecay_perturbation_bound`,
  `posDef_spectralDecay_perturbation_bound_all`, `posDef_spectralDecay_of_doubling_or_all`:
  positive-definite spectral-decay refinements.
- `symm_spectral_decay_perturbation_bound_of_subset`,
  `symm_spectral_decay_perturbation_bound`,
  `symm_spectral_decay_perturbation_bound_all`, `symm_spectral_decay_of_doubling_or_all`:
  symmetric spectral-decay refinements.

## Source correspondence

- `inverse-arxiv.tex`, lines 978–1025 and 1060–1163.

## Formalization notes

- **Lemma 5.4**: proved with the logarithmic cross-term factor in
  `Papers.arxiv_2510_25571.SpectralBlockBounds` (see `README.md`,
  `## Formalization Notes`).
- **Theorem 5.1**: formalized with `r = |I_r|` and singular-value doubling
  `2 σ_{n-p+1} ≤ σ_{n-r}` instead of `r = min{r_1, r_2}` and `2 λ_k ≤ λ_{k-r_1}` (see
  `README.md`, `## Formalization Notes`), evaluating `E_1` by Cauchy
  residue + geometric series alongside second-order splitting.
-/

public section

open Complex MeasureTheory Set intervalIntegral
open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

/-! ### 4. Singular-Value Ordering, Important Subset, and Symmetric Contour Setup -/

section SymmetricSpectralBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hermitian_eigenvalues₀_ne_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hunit : IsUnit A) (i : Fin (Fintype.card ι)) : hA.eigenvalues₀ i ≠ 0 := by
  rw [← hA.eigenvalues_apply_equivOfCardEq i]; exact eigenvalues_ne_zero_of_isUnit hA hunit _

private lemma hermitian_singularValue_eq_abs_sortDesc {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    A.singularValue k = |hA.eigenvalues₀
      (Tuple.sortDesc (fun i : Fin (Fintype.card ι) ↦ |hA.eigenvalues₀ i|) k)| := by
  let f : Fin (Fintype.card ι) → ℝ := fun i ↦ |hA.eigenvalues₀ i|
  let σ := Tuple.sortDesc f
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex σ.symm
  have hw (j : Fin (Fintype.card ι)) : A.toEuclideanLin (w j) = hA.eigenvalues₀ (σ j) • w j := by
    simp only [w, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact hT.apply_eigenvectorBasis finrank_euclideanSpace (σ j)
  have heig (j : Fin (Fintype.card ι)) :
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (w j) = (f (σ j) ^ 2 : ℝ) • w j := by
    rw [LinearMap.comp_apply, hw j, map_smul, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hA.eq, hw j, smul_smul, ← sq]
    dsimp only [f]; rw [sq_abs]
  have hanti : Antitone fun j : Fin (Fintype.card ι) ↦ f (σ j) ^ 2 := fun _ _ hij ↦
    pow_le_pow_left₀ (abs_nonneg _) (Tuple.antitone_sortDesc f hij) 2
  rw [Matrix.singularValue_def]
  exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg _) (abs_nonneg _)).mp
    (A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w hanti heig k)

private lemma hermitian_inv_singularValues_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hunit : IsUnit A) (k : Fin (Fintype.card ι)) :
    (Matrix.toEuclideanLin A⁻¹).singularValues k = (A.singularValue k.rev)⁻¹ := by
  let f : Fin (Fintype.card ι) → ℝ := fun i ↦ |hA.eigenvalues₀ i|
  let σ := Tuple.sortDesc f; have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex (Fin.revPerm.trans σ).symm
  have hdetA := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have heig_ne := hermitian_eigenvalues₀_ne_zero hA hunit
  have hAinv_w (j : Fin (Fintype.card ι)) :
      A⁻¹.toEuclideanLin (w j) = (hA.eigenvalues₀ (σ j.rev))⁻¹ • w j := by
    have heig : A.toEuclideanLin (w j) = hA.eigenvalues₀ (σ j.rev) • w j := by
      simp only [w, OrthonormalBasis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply,
        Fin.revPerm_apply]
      exact hT.apply_eigenvectorBasis finrank_euclideanSpace (σ j.rev)
    have hid : A⁻¹.toEuclideanLin (A.toEuclideanLin (w j)) = w j := by
      apply WithLp.ofLp_injective 2; change A⁻¹ *ᵥ (A *ᵥ (w j).ofLp) = (w j).ofLp
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA, Matrix.one_mulVec]
    have hmul : hA.eigenvalues₀ (σ j.rev) • A⁻¹.toEuclideanLin (w j) = w j := by
      simpa only [heig, map_smul] using hid
    calc A⁻¹.toEuclideanLin (w j)
        = (hA.eigenvalues₀ (σ j.rev))⁻¹ • (hA.eigenvalues₀ (σ j.rev) • A⁻¹.toEuclideanLin (w j))
          := by
            rw [smul_smul, inv_mul_cancel₀ (heig_ne _), one_smul]
      _ = (hA.eigenvalues₀ (σ j.rev))⁻¹ • w j := by rw [hmul]
  have heig_inv (j : Fin (Fintype.card ι)) :
      (LinearMap.adjoint A⁻¹.toEuclideanLin ∘ₗ A⁻¹.toEuclideanLin) (w j) =
        ((f (σ j.rev))⁻¹ ^ 2 : ℝ) • w j := by
    rw [LinearMap.comp_apply, hAinv_w j, map_smul, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hA.inv.eq, hAinv_w j, smul_smul, ← sq, inv_pow]
    dsimp only [f]; rw [inv_pow, sq_abs]
  have hanti : Antitone fun j : Fin (Fintype.card ι) ↦ (f (σ j.rev))⁻¹ ^ 2 := fun _ _ hij ↦
    pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _))
      (inv_anti₀ (abs_pos.mpr (heig_ne _)) (Tuple.antitone_sortDesc f (Fin.rev_le_rev.mpr hij))) 2
  rw [hermitian_singularValue_eq_abs_sortDesc hA k.rev]
  exact (sq_eq_sq₀ (A⁻¹.toEuclideanLin.singularValues_nonneg _) (inv_nonneg.mpr (abs_nonneg _))).mp
    (A⁻¹.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w hanti heig_inv k)

private lemma hermitian_singularValue_last_le_abs_eigenvalues₀ {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    A.singularValue (Fintype.card ι - 1) ≤ |hA.eigenvalues₀ i| := by
  let σ := Tuple.sortDesc (fun j : Fin (Fintype.card ι) ↦ |hA.eigenvalues₀ j|)
  have hanti := A.singularValue_antitone (Nat.le_sub_one_of_lt (σ.symm i).isLt)
  rwa [hermitian_singularValue_eq_abs_sortDesc hA (σ.symm i), Equiv.apply_symm_apply] at hanti

private lemma hermitian_singularValue_last_pos [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) : 0 < A.singularValue (Fintype.card ι - 1) := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  rw [hermitian_singularValue_eq_abs_sortDesc hA ⟨Fintype.card ι - 1, by omega⟩]
  exact abs_pos.mpr (hermitian_eigenvalues₀_ne_zero hA hunit _)

private lemma hermitian_abs_eigenvalues₀_le_singularValue_zero {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ i| ≤ A.singularValue 0 := by
  let σ := Tuple.sortDesc (fun j : Fin (Fintype.card ι) ↦ |hA.eigenvalues₀ j|)
  have hanti := A.singularValue_antitone (Nat.zero_le (σ.symm i : ℕ))
  rwa [hermitian_singularValue_eq_abs_sortDesc hA (σ.symm i), Equiv.apply_symm_apply] at hanti

private lemma hermitian_singularValue_zero_pos [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) : 0 < A.singularValue 0 :=
  (hermitian_singularValue_last_pos hA hunit).trans_le (A.singularValue_antitone (Nat.zero_le _))

private lemma hermitian_split_of_sign_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hunit : IsUnit A) {k : ℕ}
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i) :
    ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0) :=
  fun i ↦ ⟨(hsign i).mp, fun hki ↦ lt_of_le_of_ne
    (not_lt.mp fun hp ↦ absurd ((hsign i).mpr hp) (not_lt.mpr hki))
    (hermitian_eigenvalues₀_ne_zero hA hunit i)⟩

private lemma hermitian_add_isUnit_and_sign_split {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian) {k : ℕ}
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hpert : ‖E‖ < A.singularValue (Fintype.card ι - 1)) :
    IsUnit (A + E) ∧ ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < (hA.add hE).eigenvalues₀ i := by
  have hAE := hA.add hE; have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hweyl (i : Fin (Fintype.card ι)) : |hA.eigenvalues₀ i - hAE.eigenvalues₀ i| ≤ ‖E‖ := by
    simpa using hA.abs_eigenvalues₀_sub_le_norm hAE i
  have hsignAE : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hAE.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hAE.eigenvalues₀ i < 0) := fun i ↦ by
    have hlast := hermitian_singularValue_last_le_abs_eigenvalues₀ hA i
    have hw := abs_le.mp (hweyl i)
    refine ⟨fun hik ↦ ?_, fun hki ↦ ?_⟩
    · rw [abs_of_pos ((hsplit i).1 hik)] at hlast; linarith
    · rw [abs_of_neg ((hsplit i).2 hki)] at hlast; linarith
  have hunitAE : IsUnit (A + E) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hAE.det_eq_prod_eigenvalues]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    obtain ⟨i, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective j
    rw [hAE.eigenvalues_apply_equivOfCardEq]
    rcases lt_or_ge (i : ℕ) k with hik | hki
    exacts [((hsignAE i).1 hik).ne', ((hsignAE i).2 hki).ne]
  exact ⟨hunitAE, fun i ↦ ⟨(hsignAE i).1, fun hpos ↦ by
    by_contra hnot; exact absurd hpos (not_lt.mpr ((hsignAE i).2 (not_lt.mp hnot)).le)⟩⟩

private lemma hermitian_singularValue_sep [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    (hAEunit : IsUnit (A + E)) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hgap : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    let tol :=
      ((A.singularValue (Fintype.card ι - p - 1) + A.singularValue (Fintype.card ι - p)) / 2)⁻¹
    0 < tol ∧ 0 < A.singularValue (Fintype.card ι - 1) ∧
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
      let fj : Fin (Fintype.card ι) := ⟨j, hjn⟩
      change tol ≤ (Matrix.toEuclideanLin M⁻¹).singularValues (fj : ℕ)
      rw [hermitian_inv_singularValues_eq hM hMu, hmk_rev j hjn]
      have hpos_j := hMlast.trans_le (M.singularValue_antitone (Nat.sub_le (Fintype.card ι - 1) j))
      have hle : M.singularValue (Fintype.card ι - 1 - j) ≤ tol⁻¹ :=
        (M.singularValue_antitone (by omega) : _ ≤ M.singularValue (Fintype.card ι - p)).trans hMlo
      exact (inv_inv tol).symm.trans_le (inv_anti₀ hpos_j hle)
    · let fp : Fin (Fintype.card ι) := ⟨p, hpn⟩
      change (Matrix.toEuclideanLin M⁻¹).singularValues (fp : ℕ) < tol
      rw [hermitian_inv_singularValues_eq hM hMu, hmk_rev p hpn,
        show Fintype.card ι - 1 - p = Fintype.card ι - p - 1 from by omega]
      exact (inv_strictAnti₀ htol_inv_pos hMhi).trans_eq (inv_inv tol)
  have hA_sep := hinv hA hunit hlast_pos (by linarith [norm_nonneg E]) (by linarith [norm_nonneg E])
  have hAE_sep := hinv hAE hAEunit (hermitian_singularValue_last_pos hAE hAEunit) hAE_lo_lt.le
    hAE_hi_gt
  exact ⟨inv_pos.mpr (htol_inv_eq ▸ htol_inv_pos), hlast_pos,
    hA_sep.1, hA_sep.2, hAE_sep.1, hAE_sep.2⟩

/-- Existence of an `r`-element spectral subset `I_r` (corresponding to the `r` least singular
values of `A`) such that `σ_{n-r} ≤ |λ_j|` for all `j ∉ I_r` and every eigenvalue strictly below
`σ_{n-r}` lies in `I_r`. -/
theorem exists_importantSubset_card {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {r : ℕ} (hr_lt : r < Fintype.card ι) :
    ∃ I_r : Finset (Fin (Fintype.card ι)), I_r.card = r ∧
      (∀ j ∉ I_r, A.singularValue (Fintype.card ι - r - 1) ≤ |hA.eigenvalues₀ j|) ∧
      (∀ i : Fin (Fintype.card ι),
        |hA.eigenvalues₀ i| < A.singularValue (Fintype.card ι - r - 1) → i ∈ I_r) := by
  let n := Fintype.card ι
  let σ := Tuple.sortDesc (fun i : Fin n ↦ |hA.eigenvalues₀ i|)
  let I_r : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n - r ≤ (σ.symm i : ℕ))
  have hcard : I_r.card = r := by
    have hbij : I_r.card = (Finset.Ico (n - r) n).card := Finset.card_bij (fun i _ ↦ (σ.symm i : ℕ))
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, (σ.symm i).isLt⟩)
      (fun _ _ _ _ h ↦ σ.symm.injective (Fin.ext h)) fun m hm ↦
      ⟨σ ⟨m, (Finset.mem_Ico.mp hm).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_Ico.mp hm).1⟩, by simp⟩
    rw [hbij, Nat.card_Ico]; omega
  have hout : ∀ j ∉ I_r, A.singularValue (n - r - 1) ≤ |hA.eigenvalues₀ j| := fun j hj ↦ by
    have hj_lt : (σ.symm j : ℕ) ≤ n - r - 1 := by
      have : ¬ (n - r ≤ (σ.symm j : ℕ)) := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hanti : A.singularValue (n - r - 1) ≤ A.singularValue (σ.symm j) :=
      A.singularValue_antitone hj_lt
    rwa [hermitian_singularValue_eq_abs_sortDesc hA (σ.symm j), Equiv.apply_symm_apply] at hanti
  exact ⟨I_r, hcard, hout, fun i hi ↦ by by_contra hnot; exact absurd (hout i hnot) (not_le.mpr hi)⟩

private abbrev SepAt (A E : Matrix ι ι ℝ) (hA : A.IsHermitian) (hE : E.IsHermitian)
    (δ x : ℝ) (m : ℕ) : Prop :=
  (∀ j : Fin (Fintype.card ι), δ / 2 ≤ |x - hA.eigenvalues₀ j|) ∧
  (∀ j : Fin (Fintype.card ι), δ / 4 ≤ |x - (hA.add hE).eigenvalues₀ j|) ∧
  (∀ j : Fin (Fintype.card ι), ((j : ℕ) < m → x < hA.eigenvalues₀ j) ∧
    (m ≤ (j : ℕ) → hA.eigenvalues₀ j < x)) ∧
  (∀ j : Fin (Fintype.card ι), ((j : ℕ) < m → x < (hA.add hE).eigenvalues₀ j) ∧
    (m ≤ (j : ℕ) → (hA.add hE).eigenvalues₀ j < x))

private lemma re_sep_of_bounds {A E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hE : E.IsHermitian)
    (m : ℕ) (x d : ℝ) (hE_lt : 4 * ‖E‖ < d)
    (hb : ∀ j : Fin (Fintype.card ι), ((j : ℕ) < m → x + d / 2 ≤ hA.eigenvalues₀ j) ∧
      (m ≤ (j : ℕ) → hA.eigenvalues₀ j ≤ x - d / 2)) : SepAt A E hA hE d x m := by
  have hd : 0 < d := lt_of_le_of_lt (by positivity) hE_lt
  have hAE := hA.add hE
  have hweyl (j : Fin (Fintype.card ι)) : |hA.eigenvalues₀ j - hAE.eigenvalues₀ j| ≤ ‖E‖ := by
    simpa using hA.abs_eigenvalues₀_sub_le_norm hAE j
  have hsep (j : Fin (Fintype.card ι)) : d / 2 ≤ |x - hA.eigenvalues₀ j| ∧
      d / 4 ≤ |x - hAE.eigenvalues₀ j| := by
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

private lemma sepAt_mono {A E : Matrix ι ι ℝ} {hA : A.IsHermitian} {hE : E.IsHermitian}
    {d d' x : ℝ} {m : ℕ} (hd : d ≤ d') (hs : SepAt A E hA hE d' x m) : SepAt A E hA hE d x m :=
  ⟨fun j ↦ by linarith [hs.1 j], fun j ↦ by linarith [hs.2.1 j], hs.2.2.1, hs.2.2.2⟩

private lemma sepAt_pos_inner {A E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    {d : ℝ} (hd_le : d ≤ hA.eigenvalues₀ ⟨k - 1, by omega⟩) (hE_lt : 4 * ‖E‖ < d) :
    SepAt A E hA hE d (hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2) k :=
  re_sep_of_bounds hA hE k _ d hE_lt fun j ↦ ⟨fun hj ↦ by
    have hge := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : j ≤ ⟨k - 1, by omega⟩)
    linarith, fun hj ↦ by linarith [(hsplit j).2 hj]⟩

private lemma sepAt_neg_inner {A E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {k : ℕ} (hkn : k < Fintype.card ι)
    (hsplit : ∀ i : Fin (Fintype.card ι),
      ((i : ℕ) < k → 0 < hA.eigenvalues₀ i) ∧ (k ≤ (i : ℕ) → hA.eigenvalues₀ i < 0))
    {d : ℝ} (hd_le : d ≤ |hA.eigenvalues₀ ⟨k, hkn⟩|) (hE_lt : 4 * ‖E‖ < d) :
    SepAt A E hA hE d (hA.eigenvalues₀ ⟨k, hkn⟩ / 2) k := by
  have hd' : d ≤ -hA.eigenvalues₀ ⟨k, hkn⟩ := by
    rwa [abs_of_neg ((hsplit ⟨k, hkn⟩).2 (by simp))] at hd_le
  exact re_sep_of_bounds hA hE k _ d hE_lt fun j ↦
    ⟨fun hj ↦ by linarith [(hsplit j).1 hj], fun hj ↦ by
      have hle := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj : ⟨k, hkn⟩ ≤ j); linarith⟩

private lemma sepAt_outer_gap {A E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < Fintype.card ι)
    {d : ℝ} (hd_le : d ≤ eigGap hA (m - 1)) (hE_lt : 4 * ‖E‖ < d) :
    SepAt A E hA hE d ((hA.eigenvalues₀ ⟨m - 1, by omega⟩ + hA.eigenvalues₀ ⟨m, hmn⟩) / 2) m := by
  have hgap : eigGap hA (m - 1) = hA.eigenvalues₀ ⟨m - 1, by omega⟩ - hA.eigenvalues₀ ⟨m, hmn⟩ := by
    rw [eigGap_of_lt hA (by omega)]; congr 2; ext; dsimp; omega
  exact re_sep_of_bounds hA hE m _ d hE_lt fun j ↦
    ⟨fun hj ↦ by
      have := hA.eigenvalues₀_antitone
        (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hj) : j ≤ ⟨m - 1, by omega⟩)
      linarith [hgap],
    fun hj ↦ by have :=
      hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj : ⟨m, hmn⟩ ≤ j); linarith [hgap]⟩

private lemma frontier_dist_of_re_sep {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {x₀ x₁ T d : ℝ}
    (hx : x₀ ≤ x₁) (hT : 0 < T) (hx₀ : ∀ j : Fin (Fintype.card ι), d ≤ |x₀ - hM.eigenvalues₀ j|)
    (hx₁ : ∀ j : Fin (Fintype.card ι), d ≤ |x₁ - hM.eigenvalues₀ j|) :
    ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, min T d ≤ ‖z - (hM.eigenvalues i : ℂ)‖ := by
  intro z hz i; rw [mem_frontier_rect_iff hx hT.le] at hz
  rcases hz with ⟨_, him⟩ | ⟨hre, _⟩
  · have him' : |z.im| = T :=
      him.elim (fun h ↦ by rw [h, abs_neg, abs_of_pos hT]) (fun h ↦ by rw [h, abs_of_pos hT])
    calc min T d ≤ T := min_le_left _ _
      _ = |(z - (hM.eigenvalues i : ℂ)).im| := by simp [him']
      _ ≤ ‖z - (hM.eigenvalues i : ℂ)‖ := Complex.abs_im_le_norm _
  · obtain ⟨j, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
    rw [hM.eigenvalues_apply_equivOfCardEq]
    have hre' : d ≤ |z.re - hM.eigenvalues₀ j| := by
      rcases hre with h | h <;> rw [h]; exacts [hx₀ j, hx₁ j]
    calc min T d ≤ d := min_le_right _ _
      _ ≤ |z.re - hM.eigenvalues₀ j| := hre'
      _ = |(z - (hM.eigenvalues₀ j : ℂ)).re| := by simp only [sub_re, ofReal_re]
      _ ≤ ‖z - (hM.eigenvalues₀ j : ℂ)‖ := Complex.abs_re_le_norm _

private lemma heig_of_two_rects' {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {k lo hi : ℕ}
    (hk_le : k ≤ hi) {b₁ b₀ a₀ a₁ tol_inv : ℝ}
    (hb : b₁ < b₀) (hb₀ : b₀ < 0) (ha₀ : 0 < a₀) (ha : a₀ < a₁)
    (hwin : ∀ j : Fin (Fintype.card ι),
      ((lo ≤ (j : ℕ) ∧ (j : ℕ) < hi) → |hM.eigenvalues₀ j| ≤ tol_inv) ∧
      (((j : ℕ) < lo ∨ hi ≤ (j : ℕ)) → tol_inv < |hM.eigenvalues₀ j|))
    (hsep : ∀ j : Fin (Fintype.card ι), ((j : ℕ) < lo → a₁ < hM.eigenvalues₀ j) ∧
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
        exact ⟨by simp [(hwin j).1 ⟨h1, by omega⟩, hin], by linarith, by linarith, hin.1.ne',
          hin.2.ne⟩
      · rcases lt_or_ge (j : ℕ) hi with h3 | h3
        · have hin := (hsep j).2.2.1 ⟨h2, h3⟩
          exact ⟨by simp [(hwin j).1 ⟨h1, h3⟩, hin], hin.1.ne', hin.2.ne, by linarith, by linarith⟩
        · have := (hsep j).2.2.2 h3; have hn := not_le.mpr ((hwin j).2 (Or.inr h3))
          exact ⟨⟨fun h ↦ absurd h hn, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith⟩,
            by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨fun i ↦ by obtain ⟨j, rfl⟩ := e.surjective i
                    rw [hM.eigenvalues_apply_equivOfCardEq]; exact (hmain j).1,
         fun i ↦ by obtain ⟨j, rfl⟩ := e.surjective i
                    rw [hM.eigenvalues_apply_equivOfCardEq]; exact (hmain j).2⟩

private lemma win_abs_le_tol' {A E : Matrix ι ι ℝ} (hA : A.IsHermitian) (hE : E.IsHermitian)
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
  have htol_inv : tol⁻¹ =
      (A.singularValue (Fintype.card ι - p - 1) + A.singularValue (Fintype.card ι - p)) / 2 :=
    inv_inv _
  have hnn : 0 ≤ ‖E‖ := norm_nonneg E
  have hweyl (j : Fin (Fintype.card ι)) : |hA.eigenvalues₀ j - hAE.eigenvalues₀ j| ≤ ‖E‖ := by
    simpa using hA.abs_eigenvalues₀_sub_le_norm hAE j
  refine ⟨fun j ↦ ⟨fun h ↦ by linarith [(hwin j).1 h, htol_inv, hgap, hnn],
      fun h ↦ by linarith [(hwin j).2 h, htol_inv, hgap, hnn]⟩, fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h0 := abs_sub_le (hAE.eigenvalues₀ j) (hA.eigenvalues₀ j) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at h0; linarith [(hwin j).1 h, hweyl j, htol_inv, hgap]
  · have h0 := abs_sub_le (hA.eigenvalues₀ j) (hAE.eigenvalues₀ j) 0
    rw [sub_zero, sub_zero] at h0; linarith [(hwin j).2 h, hweyl j, htol_inv, hgap]

private lemma lift_eig0 {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {r' d : ℝ}
    (hd : ∀ j : Fin (Fintype.card ι), d ≤ |r' - hM.eigenvalues₀ j|) :
    ∀ i : ι, d ≤ |r' - hM.eigenvalues i| := fun i ↦ by
  obtain ⟨j, rfl⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).surjective i
  rw [hM.eigenvalues_apply_equivOfCardEq]; exact hd j

end SymmetricSpectralBridge

/-! ### 5. Log-Free Refined Main Theorems (Theorem 5.2 and Repaired Theorem 5.1) -/

section RefinedMainTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma specProj_univ {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    specProj hA Finset.univ = 1 := by
  rw [specProj_def]; simp only [Finset.mem_univ, ↓reduceIte, Matrix.diagonal_one, Matrix.mul_one]
  exact (real_eigenvectorUnitary_mul hA).1

private lemma posDef_x1_sep {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {p : ℕ}
    (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hgap_eq : eigGap hA (Fintype.card ι - p - 1) =
      hA.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ -
        hA.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩)
    (j : Fin (Fintype.card ι)) :
    eigGap hA (Fintype.card ι - p - 1) / 2 ≤
      |(hA.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ +
        eigGap hA (Fintype.card ι - p - 1) / 2) - hA.eigenvalues₀ j| := by
  by_cases hj : (j : ℕ) ≤ Fintype.card ι - p - 1
  · have : hA.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ ≤ hA.eigenvalues₀ j :=
      hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj)
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hgap_eq, eigGap_nonneg hA (Fintype.card ι - p -
      1)])]
    linarith [hgap_eq, eigGap_nonneg hA (Fintype.card ι - p - 1)]
  · have : hA.eigenvalues₀ j ≤ hA.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ :=
      hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
    rw [abs_of_nonneg (by linarith [hgap_eq, eigGap_nonneg hA (Fintype.card ι - p - 1)])]
    linarith [hgap_eq, eigGap_nonneg hA (Fintype.card ι - p - 1)]

private lemma posDef_spectralDecay_setup [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.PosDef) (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hgap_pos : 0 < eigGap hA.isHermitian (Fintype.card ι - p - 1))
    (hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue
      (eigGap hA.isHermitian (Fintype.card ι - p - 1))) :
    let hAh := hA.isHermitian
    let hAE := hAh.add hE
    let x₀ := hAh.minEigenvalue / 2
    let x₁ := hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ +
      eigGap hAh (Fintype.card ι - p - 1) / 2
    let T := 2 * hAh.maxEigenvalue
    x₀ < x₁ ∧ 0 < x₀ ∧ 0 < T ∧
      ((A⁻¹).truncatedSVD p).toComplex =
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T ∧
      (((A + E)⁻¹).truncatedSVD p).toComplex =
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent (A + E) z) x₀ x₁ T ∧
      (∀ i : ι, hAh.eigenvalues i ≠ 0) ∧
      (∀ i : ι, hAh.eigenvalues i ≠ x₀) ∧ (∀ i : ι, hAh.eigenvalues i ≠ x₁) ∧
      (∀ i : ι, hAh.minEigenvalue / 2 ≤ |x₀ - hAh.eigenvalues i|) ∧
      (∀ i : ι, eigGap hAh (Fintype.card ι - p - 1) / 2 ≤ |x₁ - hAh.eigenvalues i|) ∧
      (∀ i : ι, hAh.minEigenvalue / 4 ≤ |x₀ - hAE.eigenvalues i|) ∧
      (∀ i : ι, eigGap hAh (Fintype.card ι - p - 1) / 4 ≤ |x₁ - hAE.eigenvalues i|) := by
  intro hAh hAE x₀ x₁ T
  have hmin_pos : 0 < hAh.minEigenvalue := hA.minEigenvalue_pos
  have hx₀_pos : 0 < x₀ := div_pos hmin_pos zero_lt_two
  have hgap_eq : eigGap hAh (Fintype.card ι - p - 1) =
      hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ -
        hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ := by
    rw [eigGap_of_lt hAh (by omega)]; congr 2; ext; dsimp; omega
  have hx : x₀ < x₁ := by
    have := hAh.minEigenvalue_le_eigenvalues₀ ⟨Fintype.card ι -
      p, by omega⟩; dsimp [x₀, x₁]; linarith
  have hT_pos : 0 < T := by have := hAh.minEigenvalue_le_maxEigenvalue; dsimp [T]; linarith
  have hE_lam := hpert.trans (min_le_left _ _)
  have hE_gap := hpert.trans (min_le_right _ _)
  have hAB : ‖A - (A + E)‖ ≤ (1 / 4 : ℝ) * hAh.minEigenvalue := by
    rw [sub_add_cancel_left, norm_neg]; linarith
  have hAE_pd := hA.posDef_of_l2_opNorm_sub_le (hAh.add hE) (b := 1 / 4) (by norm_num) hAB
  have hloA : x₀ < hAh.minEigenvalue := by dsimp [x₀]; linarith
  have hsep1A : hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ < x₁ := by dsimp [x₁]; linarith
  have hsep2A : x₁ < hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ := by
    dsimp [x₁]; linarith [hgap_eq]
  have hloAE : x₀ < hAE_pd.isHermitian.minEigenvalue := by
    have := hA.one_sub_mul_minEigenvalue_le (hAh.add hE) hAB; dsimp [x₀]; linarith
  have hw0 := hAh.abs_eigenvalues₀_sub_le_norm hAE ⟨Fintype.card ι - p, by omega⟩
  have hw1 := hAh.abs_eigenvalues₀_sub_le_norm hAE ⟨Fintype.card ι - p - 1, by omega⟩
  rw [sub_add_cancel_left, norm_neg] at hw0 hw1
  have hsep1AE : hAE_pd.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ < x₁ := by
    have := (abs_le.mp hw0).1; dsimp [x₁]; linarith
  have hsep2AE : x₁ < hAE_pd.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ := by
    have := (abs_le.mp hw1).2; dsimp [x₁]; linarith [hgap_eq]
  have hin0A : ∀ i : ι, hAh.minEigenvalue / 2 ≤ |x₀ - hAh.eigenvalues i| := fun i ↦ by
    have := hAh.minEigenvalue_le_eigenvalues i
    rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₀]; linarith)]; dsimp [x₀]; linarith
  have hin1A := lift_eig0 hAh (posDef_x1_sep hAh hp1 hp_lt hgap_eq)
  have hin0AE : ∀ i : ι, hAh.minEigenvalue / 4 ≤ |x₀ - hAE.eigenvalues i| :=
    lift_eig0 hAE fun j ↦ by
    have hw := abs_le.mp (by simpa using hAh.abs_eigenvalues₀_sub_le_norm hAE j)
    have := hAh.minEigenvalue_le_eigenvalues₀ j
    rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₀]; linarith)]; dsimp [x₀]; linarith
  have hin1AE : ∀ i : ι, eigGap hAh (Fintype.card ι - p - 1) / 4 ≤ |x₁ - hAE.eigenvalues i| :=
    lift_eig0 hAE fun j ↦ by
      have hw : |hAh.eigenvalues₀ j - hAE.eigenvalues₀ j| ≤ ‖E‖ := by
        simpa using hAh.abs_eigenvalues₀_sub_le_norm hAE j
      have h0 := abs_sub_le (x₁ - hAh.eigenvalues₀ j) (x₁ - hAE.eigenvalues₀ j) 0
      have heq : (x₁ - hAh.eigenvalues₀ j) - (x₁ - hAE.eigenvalues₀ j) =
          -(hAh.eigenvalues₀ j - hAE.eigenvalues₀ j) := by ring
      rw [sub_zero, sub_zero, heq, abs_neg] at h0
      have hsep := posDef_x1_sep hAh hp1 hp_lt hgap_eq j
      change eigGap hAh (Fintype.card ι - p - 1) / 2 ≤ |x₁ - hAh.eigenvalues₀ j| at hsep; linarith
  exact ⟨hx, hx₀_pos, hT_pos,
    posDef_truncatedSVD_inv_eq_rectContourIntegral hA hx₀_pos hx hT_pos hp1 hp_lt hloA hsep1A
      hsep2A,
    posDef_truncatedSVD_inv_eq_rectContourIntegral hAE_pd hx₀_pos hx hT_pos hp1 hp_lt hloAE hsep1AE
      hsep2AE,
    fun i ↦ (hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues i)).ne',
    fun i ↦ (hloA.trans_le (hAh.minEigenvalue_le_eigenvalues i)).ne',
    fun i heq ↦ by have h := hin1A i; rw [heq, sub_self, abs_zero] at h; linarith,
    hin0A, hin1A, hin0AE, hin1AE⟩

private lemma posDef_PEP_term_le [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (E : Matrix ι ι ℝ) (I_r : Finset (Fin (Fintype.card ι))) {p : ℕ}
    (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι) (hI_ne : I_r.Nonempty)
    (hgap_pos : 0 < eigGap hA.isHermitian (Fintype.card ι - p - 1)) :
    let hAh := hA.isHermitian; let x₀ := hAh.minEigenvalue / 2
    let x₁ := hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ +
      eigGap hAh (Fintype.card ι - p - 1) / 2
    let T := 2 * hAh.maxEigenvalue; let x := interactionParam (eigenbasis₀ hAh) E I_r
    2 * contourF1 A (specProj hAh I_r * E * specProj hAh I_r) x₀ x₁ T ≤
      4 * (I_r.card : ℝ) ^ 2 * x / hAh.minEigenvalue ^ 2 +
      5 * (I_r.card : ℝ) ^ 2 * x / (hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
        eigGap hAh (Fintype.card ι - p - 1)) := by
  intro hAh x₀ x₁ T x
  have hmin_pos := hA.minEigenvalue_pos
  have hx₀_pos : 0 < x₀ := div_pos hmin_pos zero_lt_two
  have hσ₁_pos := hmin_pos.trans_le hAh.minEigenvalue_le_maxEigenvalue
  have hgap_eq : eigGap hAh (Fintype.card ι - p - 1) =
      hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ -
        hAh.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ := by
    rw [eigGap_of_lt hAh (by omega)]; congr 2; ext; dsimp; omega
  have hle_np := hAh.minEigenvalue_le_eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩
  have hx : x₀ < x₁ := by dsimp [x₀, x₁]; linarith
  have hx₁_pos := hx₀_pos.trans hx
  have hlam_npm_pos : 0 < hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ := by
    linarith [hmin_pos, hle_np, hgap_eq, hgap_pos]
  have hlen : |x₁ - x₀| ≤ T := by
    have hx₁_le : x₁ ≤ hAh.maxEigenvalue := by
      rw [hAh.maxEigenvalue_def]
      have := hAh.eigenvalues₀_antitone (Fin.zero_le ⟨Fintype.card ι - p - 1, by omega⟩)
      dsimp [x₁]; linarith [hgap_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr hx.le)]; dsimp [T]; linarith
  have hdenom_le : hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
      eigGap hAh (Fintype.card ι - p - 1) ≤ 2 * π * hAh.maxEigenvalue ^ 2 := by
    have h1 : hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ ≤ hAh.maxEigenvalue := by
      rw [hAh.maxEigenvalue_def]
      exact hAh.eigenvalues₀_antitone (Fin.zero_le ⟨Fintype.card ι - p - 1, by omega⟩)
    have h2 : eigGap hAh (Fintype.card ι - p - 1) ≤ hAh.maxEigenvalue := by
      linarith [hgap_eq, hmin_pos, hle_np]
    have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    calc _ ≤ hAh.maxEigenvalue * hAh.maxEigenvalue := mul_le_mul h1 h2 hgap_pos.le hσ₁_pos.le
      _ = 1 * hAh.maxEigenvalue ^ 2 := by ring
      _ ≤ 2 * π * hAh.maxEigenvalue ^ 2 := by gcongr
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hin0 : ∀ i ∈ I_r, hAh.minEigenvalue / 2 ≤ |x₀ - hAh.eigenvalues₀ i| := fun i _ ↦ by
    have := hAh.minEigenvalue_le_eigenvalues₀ i
    rw [abs_sub_comm, abs_of_nonneg (by dsimp [x₀]; linarith)]; dsimp [x₀]; linarith
  have hin1 := posDef_x1_sep hAh hp1 hp_lt hgap_eq
  have heig_x0 : ∀ i : ι, x₀ ≠ hAh.eigenvalues i := fun i h ↦
    by have := hAh.minEigenvalue_le_eigenvalues i; dsimp [x₀] at h; linarith
  have heig_x1 : ∀ i : ι, x₁ ≠ hAh.eigenvalues i := fun i h ↦ by
    obtain ⟨j, rfl⟩ := e.surjective i; have hd := hin1 j
    rw [← hAh.eigenvalues_apply_equivOfCardEq j] at hd
    change eigGap hAh (Fintype.card ι - p - 1) / 2 ≤ |x₁ - hAh.eigenvalues (e j)| at hd
    rw [← h, sub_self, abs_zero] at hd; linarith
  have hF1 := two_contourF1_PEP_le hAh (E := E) I_r x₀ x₁ hAh.maxEigenvalue
    (hAh.minEigenvalue / 2) (eigGap hAh (Fintype.card ι - p - 1) / 2)
    (hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ * eigGap hAh (Fintype.card ι - p - 1))
    hx.le (fun h ↦ absurd (hx₀_pos.trans_le h.1) (lt_irrefl 0)) hI_ne hσ₁_pos
    (by positivity) (by positivity) (mul_pos hlam_npm_pos hgap_pos) hdenom_le hlen
    heig_x0 heig_x1 hin0 (fun i _ ↦ hin1 i)
  have hx_nn := interactionParam_nonneg (eigenbasis₀ hAh) E I_r
  have h0_eq : (I_r.card : ℝ) ^ 2 * x / (|x₀| * (hAh.minEigenvalue / 2)) =
      4 * (I_r.card : ℝ) ^ 2 * x / hAh.minEigenvalue ^ 2 := by
    rw [abs_of_pos hx₀_pos]; dsimp [x₀]; field_simp [hmin_pos.ne']; ring
  have h1_le : (I_r.card : ℝ) ^ 2 * x / (|x₁| * (eigGap hAh (Fintype.card ι - p - 1) / 2)) ≤
      4 * (I_r.card : ℝ) ^ 2 * x / (hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
        eigGap hAh (Fintype.card ι - p - 1)) := by
    have hx1_ge : hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ / 2 ≤ |x₁| := by
      rw [abs_of_pos hx₁_pos]; dsimp [x₁]; linarith [hgap_eq, hmin_pos, hle_np]
    have hprod := mul_le_mul hx1_ge le_rfl (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hx_nn)
      (div_pos (mul_pos hlam_npm_pos hgap_pos) (by norm_num))
      (show hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
        eigGap hAh (Fintype.card ι - p - 1) / 4 ≤
        |x₁| * (eigGap hAh (Fintype.card ι - p - 1) / 2) by nlinarith [hprod])).trans_eq (by ring)
  have hcomb : 4 * (I_r.card : ℝ) ^ 2 * x / (hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
        eigGap hAh (Fintype.card ι - p - 1)) + (I_r.card : ℝ) ^ 2 * x /
      (hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
        eigGap hAh (Fintype.card ι - p - 1)) = 5 * (I_r.card : ℝ) ^ 2 * x /
      (hAh.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩ *
        eigGap hAh (Fintype.card ι - p - 1)) := by ring
  dsimp only at hF1; linarith [hF1, h0_eq, h1_le, hcomb]

/-- **Theorem 5.2 (Refinement of Theorem 2.1)**
(`inverse-arxiv.tex`, lines 998–1000): for real symmetric positive definite `A` (`1 ≤ p ≤ r < n`)
satisfying `2 * λ_{n-p+1} ≤ λ_{n-r}` (`2 * λ₀(n-p) ≤ λ₀(n-r-1)`), symmetric `E` with
`4 * ‖E‖ ≤ min λ_n δ_{n-p}`, and `I_r = {i | n - r ≤ i}` (`x := interactionParam`),
`‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤`
`17 * ‖E‖ / (λ_n * λ_{n-r}) + 4 * r^2 * x / λ_n^2 + 5 * r^2 * x / (λ_{n-p} * δ_{n-p})`. -/
theorem posDef_spectralDecay_perturbation_bound [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.PosDef) (hE : E.IsHermitian) {p r : ℕ} (hp1 : 1 ≤ p) (hpr : p ≤ r)
    (hr_lt : r < Fintype.card ι)
    (hdoub : 2 * hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ ≤
      hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - r - 1, by omega⟩)
    (hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue
      (eigGap hA.isHermitian (Fintype.card ι - p - 1))) :
    let n := Fintype.card ι
    let I_r : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n - r ≤ (i : ℕ))
    let x := interactionParam (eigenbasis₀ hA.isHermitian) E I_r
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      17 * ‖E‖ / (hA.isHermitian.minEigenvalue *
        hA.isHermitian.eigenvalues₀ ⟨n - r - 1, by omega⟩) +
      4 * (r : ℝ) ^ 2 * x / hA.isHermitian.minEigenvalue ^ 2 +
      5 * (r : ℝ) ^ 2 * x / (hA.isHermitian.eigenvalues₀ ⟨n - p - 1, by omega⟩ *
        eigGap hA.isHermitian (n - p - 1)) := by
  intro n I_r x; let hAh := hA.isHermitian; have hp_lt : p < n := lt_of_le_of_lt hpr hr_lt
  have hmin_pos := hA.minEigenvalue_pos
  rcases (eigGap_nonneg hAh (n - p - 1)).eq_or_lt with hgap0 | hgap_pos
  · have hE0 : E = 0 := norm_eq_zero.mp (le_antisymm (by
      linarith [min_le_right hAh.minEigenvalue (eigGap hAh (n - p - 1))]) (norm_nonneg E))
    have hlam_pos := hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ ⟨n - p - 1, by omega⟩)
    have hσ_pos := hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ ⟨n - r - 1, by omega⟩)
    have hgap_nn := eigGap_nonneg hAh (n - p - 1)
    have hx_nn := interactionParam_nonneg (eigenbasis₀ hAh) (0 : Matrix ι ι ℝ) I_r
    dsimp only [x]; rw [hE0, add_zero, sub_self, norm_zero]
    exact add_nonneg (add_nonneg (div_nonneg (by norm_num) (mul_pos hmin_pos hσ_pos).le)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hx_nn) (sq_nonneg _)))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hx_nn)
        (mul_nonneg hlam_pos.le hgap_nn))
  · obtain ⟨hx, hx₀_pos, _, hrepA, hrepAE, heig_ne0, heig_x0, heig_x1,
        hin0A, hin1A, hin0AE, hin1AE⟩ :=
      posDef_spectralDecay_setup hA hE hp1 hp_lt hgap_pos hpert
    let x₀ := hAh.minEigenvalue / 2
    let x₁ := hAh.eigenvalues₀ ⟨n - p, by omega⟩ + eigGap hAh (n - p - 1) / 2
    let T := 2 * hAh.maxEigenvalue; let σ_lo := hAh.minEigenvalue
    let σ_in := hAh.eigenvalues₀ ⟨n - p, by omega⟩
    let σ_out := hAh.eigenvalues₀ ⟨n - r - 1, by omega⟩; let σ₁ := hAh.maxEigenvalue
    have hσ_in_pos := hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ ⟨n - p, by omega⟩)
    have hσ_out_pos := hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ ⟨n - r - 1, by omega⟩)
    have hσ₁_pos := hmin_pos.trans_le hAh.minEigenvalue_le_maxEigenvalue
    have hσ_out_le : σ_out ≤ σ₁ := by
      dsimp only [σ_out,
        σ₁]; rw [hAh.maxEigenvalue_def]; exact hAh.eigenvalues₀_antitone (Fin.zero_le _)
    have hgap_eq : eigGap hAh (n - p - 1) = hAh.eigenvalues₀ ⟨n - p - 1, by omega⟩ - σ_in := by
      rw [eigGap_of_lt hAh (by omega)]; congr 2; ext; dsimp; omega
    have hnp : ∀ j : Fin n, hAh.eigenvalues₀ j < x₁ → n - p ≤ (j : ℕ) := fun j hlt ↦ by
      by_contra hlt_p
      have := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : j ≤ ⟨n - p - 1, by omega⟩)
      dsimp only [x₁] at hlt; linarith [hgap_eq]
    have hsub : Finset.univ.filter (fun j : Fin n ↦
        x₀ < hAh.eigenvalues₀ j ∧ hAh.eigenvalues₀ j < x₁) ⊆ I_r := fun j hj ↦
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by have := hnp j (Finset.mem_filter.mp hj).2.2; omega⟩
    have hin_bd : ∀ i ∈ Finset.univ.filter (fun j : Fin n ↦
        x₀ < hAh.eigenvalues₀ j ∧ hAh.eigenvalues₀ j < x₁),
        σ_lo ≤ |hAh.eigenvalues₀ i| ∧ |hAh.eigenvalues₀ i| ≤ σ_in := fun i hi ↦ by
      rw [abs_of_pos (hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ i))]
      exact ⟨hAh.minEigenvalue_le_eigenvalues₀ i, hAh.eigenvalues₀_antitone
        (Fin.mk_le_mk.mpr (hnp i (Finset.mem_filter.mp hi).2.2) : ⟨n - p, by omega⟩ ≤ i)⟩
    have hout_bd : ∀ j ∉ I_r, σ_out ≤ |hAh.eigenvalues₀ j| := fun j hj ↦ by
      have hj_le : (j : ℕ) ≤ n - r - 1 := by
        have : ¬ (n - r ≤ (j : ℕ)) := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      rw [abs_of_pos (hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ j))]
      exact hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj_le : j ≤ ⟨n - r - 1, by omega⟩)
    have hout0 : ∀ j ∉ I_r, σ_out / 2 ≤ |x₀ - hAh.eigenvalues₀ j| :=
      abs_half_sub_eigenvalues₀_ge hAh I_r (by
        rw [abs_of_pos hx₀_pos]; dsimp only [σ_out]
        linarith [hAh.minEigenvalue_le_eigenvalues₀ ⟨n - p, by omega⟩]) hout_bd
    have hout1 : ∀ j ∉ I_r, σ_out / 4 ≤ |x₁ - hAh.eigenvalues₀ j| := fun j hj ↦ by
      have hj_le : (j : ℕ) ≤ n - r - 1 := by
        have : ¬ (n - r ≤ (j : ℕ)) := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      have hj_ge_out :=
        hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj_le : j ≤ ⟨n - r - 1, by omega⟩)
      have hj_ge_np :=
        hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega) : j ≤ ⟨n - p - 1, by omega⟩)
      rw [abs_sub_comm, abs_of_nonneg (by dsimp only [x₁]; linarith [hgap_eq])]
      dsimp only [x₁]; linarith [hgap_eq]
    have hlen : |x₁ - x₀| ≤ T := by
      have hx₁_le : x₁ ≤ σ₁ := by
        dsimp only [x₁, σ₁]; rw [hAh.maxEigenvalue_def]
        have htop := hAh.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _) :
          (⟨0, Fintype.card_pos⟩ : Fin n) ≤ ⟨n - p - 1, by omega⟩)
        dsimp only [n] at htop; linarith [hgap_eq]
      rw [abs_of_nonneg (sub_nonneg.mpr hx.le)]; dsimp only [x₀, x₁, T, σ₁] at hx₁_le ⊢; linarith
    have hdiff := norm_rectContourIntegral_diff_spectralDecay_le hAh hE I_r hx rfl
      (fun h ↦ absurd (hx₀_pos.trans_le h.1) (lt_irrefl 0)) heig_ne0 heig_x0 heig_x1 hsub
      hmin_pos hσ_in_pos.le hσ_out_pos hσ₁_pos hAh.minEigenvalue_le_maxEigenvalue hσ_out_le hdoub
      hin_bd hout_bd (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by linarith) (by linarith) (by rw [abs_of_pos hx₀_pos])
      (by rw [abs_of_pos (hx₀_pos.trans hx)]
          linarith [hAh.minEigenvalue_le_eigenvalues₀ ⟨n - p, by omega⟩])
      (hpert.trans (min_le_left _ _)) (by linarith [hpert.trans (min_le_left _ _)])
      (by linarith [hpert.trans (min_le_right _ _)]) (Or.inl ⟨le_rfl, le_rfl, le_rfl⟩) hlen
      hin0A hin1A hout0 hout1 hin0AE hin1AE
    have hI_card : I_r.card = r := by
      have hbij : I_r.card = (Finset.Ico (n - r) n).card := Finset.card_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    have hF1 := posDef_PEP_term_le hA E I_r hp1 hp_lt (Finset.card_pos.mp (by omega)) hgap_pos
    dsimp only at hF1; rw [hI_card] at hF1
    rw [← Matrix.l2_opNorm_toComplex, Matrix.toComplex_sub, hrepAE, hrepA]; dsimp only [x]; linarith

private lemma rect_frontier_ne {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {x₀ x₁ T d₀ d₁ : ℝ}
    (hx : x₀ ≤ x₁) (hT : 0 < T) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    (h0d : ∀ i : ι, d₀ ≤ |x₀ - hM.eigenvalues i|) (h1d : ∀ i : ι, d₁ ≤ |x₁ - hM.eigenvalues i|) :
    ∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hM.eigenvalues i : ℂ) := by
  intro z hz i heq; rw [heq, mem_frontier_rect_iff hx hT.le] at hz
  rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩ <;> simp only [ofReal_im, ofReal_re] at h1
  exacts [by linarith, by linarith,
    by have := h0d i; rw [← h1, sub_self, abs_zero] at this; linarith,
    by have := h1d i; rw [← h1, sub_self, abs_zero] at this; linarith]

/-- Boundary case `r = n` (`I_r = Finset.univ`, `I_rᶜ = ∅`, `E₁ = 0`) of
`posDef_spectralDecay_perturbation_bound`. -/
theorem posDef_spectralDecay_perturbation_bound_all [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.PosDef) (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue
      (eigGap hA.isHermitian (Fintype.card ι - p - 1))) :
    let n := Fintype.card ι
    let x := interactionParam (eigenbasis₀ hA.isHermitian) E Finset.univ
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      4 * (n : ℝ) ^ 2 * x / hA.isHermitian.minEigenvalue ^ 2 +
      5 * (n : ℝ) ^ 2 * x / (hA.isHermitian.eigenvalues₀ ⟨n - p - 1, by omega⟩ *
        eigGap hA.isHermitian (n - p - 1)) := by
  intro n x; let hAh := hA.isHermitian; have hmin_pos := hA.minEigenvalue_pos
  rcases (eigGap_nonneg hAh (n - p - 1)).eq_or_lt with hgap0 | hgap_pos
  · have hE0 : E = 0 := norm_eq_zero.mp (le_antisymm (by
      linarith [min_le_right hAh.minEigenvalue (eigGap hAh (n - p - 1))]) (norm_nonneg E))
    have hlam_pos := hmin_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ ⟨n - p - 1, by omega⟩)
    have hgap_nn := eigGap_nonneg hAh (n - p - 1)
    have hx_nn := interactionParam_nonneg (eigenbasis₀ hAh) (0 : Matrix ι ι ℝ) Finset.univ
    dsimp only [x]; rw [hE0, add_zero, sub_self, norm_zero]
    exact add_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hx_nn) (sq_nonneg _))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hx_nn)
        (mul_nonneg hlam_pos.le hgap_nn))
  · obtain ⟨hx, hx₀_pos, hT_pos, hrepA, hrepAE, _, _, _, hin0A, hin1A, hin0AE, hin1AE⟩ :=
      posDef_spectralDecay_setup hA hE hp1 hp_lt hgap_pos hpert
    let x₀ := hAh.minEigenvalue / 2
    let x₁ := hAh.eigenvalues₀ ⟨n - p, by omega⟩ + eigGap hAh (n - p - 1) / 2
    let T := 2 * hAh.maxEigenvalue
    have h0_not : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁) := fun h ↦ absurd (hx₀_pos.trans_le h.1) (lt_irrefl 0)
    have hET : ‖E‖ ≤ T := by
      linarith [hpert.trans (min_le_left _ _), hAh.minEigenvalue_le_maxEigenvalue]
    have hboot := contourF_le_two_mul_contourF1 hA hE hp1 hp_lt hT_pos hET hgap_pos hpert
    have hAB : ‖A - (A + E)‖ ≤ (1 / 4 : ℝ) * hAh.minEigenvalue := by
      rw [sub_add_cancel_left, norm_neg]; linarith [hpert.trans (min_le_left _ _)]
    have hAE_pd := hA.posDef_of_l2_opNorm_sub_le (hAh.add hE) (b := 1 / 4) (by norm_num) hAB
    have hdiff_F := norm_sub_le_contourF_of_rectContourIntegral hAh hAE_pd.isHermitian hx hT_pos
      h0_not (rect_frontier_ne hAh hx.le hT_pos (by positivity) (by positivity) hin0A hin1A)
      (rect_frontier_ne hAE_pd.isHermitian hx.le hT_pos (by positivity) (by positivity)
        hin0AE hin1AE) hrepA hrepAE
    have hF1 := posDef_PEP_term_le hA E Finset.univ hp1 hp_lt Finset.univ_nonempty hgap_pos
    dsimp only at hboot hF1
    rw [specProj_univ, Matrix.one_mul, Matrix.mul_one, Finset.card_univ, Fintype.card_fin] at hF1
    dsimp only [n, x]; linarith [hdiff_F, hboot, hF1]

/-- Minimal doubling distance `r` (`p ≤ r < n`) for SPD `A` (`inverse-arxiv.tex`, lines
989–992): whenever `2 * λ_{n-p+1} ≤ λ₁`, there is a smallest `r ≥ p` with
`2 * λ_{n-p+1} ≤ λ_{n-r}`. -/
theorem exists_min_posDef_doubling_distance [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hdoub_top : 2 * hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ ≤
      hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :
    ∃ r : ℕ, p ≤ r ∧ r < Fintype.card ι ∧
      (∃ hr : r < Fintype.card ι,
        2 * hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ ≤
          hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - r - 1, by omega⟩) ∧
      ∀ r', p ≤ r' → r' < r → ∀ hr' : r' < Fintype.card ι,
        hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - r' - 1, by omega⟩ <
          2 * hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ := by
  classical
  let P : ℕ → Prop := fun r ↦ p ≤ r ∧ ∃ hr : r < Fintype.card ι,
    2 * hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ ≤
      hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - r - 1, by omega⟩
  have hex : ∃ r, P r := ⟨Fintype.card ι - 1, by omega, by omega, by
    simpa [show Fintype.card ι - (Fintype.card ι - 1) - 1 = 0 from by omega] using hdoub_top⟩
  obtain ⟨hpr, hrn, hdoub⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hpr, hrn, ⟨hrn, hdoub⟩, fun r' hpr' hr'lt hr'n ↦ ?_⟩
  by_contra! hle; exact Nat.find_min hex hr'lt ⟨hpr', hr'n, hle⟩

/-- Unified SPD spectral-decay perturbation theorem (`inverse-arxiv.tex`, lines 989–1000). -/
theorem posDef_spectralDecay_of_doubling_or_all [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.PosDef) (hE : E.IsHermitian) {p : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hpert : 4 * ‖E‖ ≤ min hA.isHermitian.minEigenvalue
      (eigGap hA.isHermitian (Fintype.card ι - p - 1))) :
    let n := Fintype.card ι
    (2 * hA.isHermitian.eigenvalues₀ ⟨n - p, by omega⟩ ≤
        hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∧
      ∃ r : ℕ, p ≤ r ∧ ∃ hr : r < n,
        2 * hA.isHermitian.eigenvalues₀ ⟨n - p, by omega⟩ ≤
          hA.isHermitian.eigenvalues₀ ⟨n - r - 1, by omega⟩ ∧
        (∀ r', p ≤ r' → r' < r → ∀ hr' : r' < n,
          hA.isHermitian.eigenvalues₀ ⟨n - r' - 1, by omega⟩ <
            2 * hA.isHermitian.eigenvalues₀ ⟨n - p, by omega⟩) ∧
        let I_r : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n - r ≤ (i : ℕ))
        let x := interactionParam (eigenbasis₀ hA.isHermitian) E I_r
        ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
          17 * ‖E‖ / (hA.isHermitian.minEigenvalue *
            hA.isHermitian.eigenvalues₀ ⟨n - r - 1, by omega⟩) +
          4 * (r : ℝ) ^ 2 * x / hA.isHermitian.minEigenvalue ^ 2 +
          5 * (r : ℝ) ^ 2 * x / (hA.isHermitian.eigenvalues₀ ⟨n - p - 1, by omega⟩ *
            eigGap hA.isHermitian (n - p - 1))) ∨
    (hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
        2 * hA.isHermitian.eigenvalues₀ ⟨n - p, by omega⟩ ∧
      let x := interactionParam (eigenbasis₀ hA.isHermitian) E Finset.univ
      ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
        4 * (n : ℝ) ^ 2 * x / hA.isHermitian.minEigenvalue ^ 2 +
        5 * (n : ℝ) ^ 2 * x / (hA.isHermitian.eigenvalues₀ ⟨n - p - 1, by omega⟩ *
          eigGap hA.isHermitian (n - p - 1))) := by
  by_cases htop : 2 * hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ ≤
      hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  · obtain ⟨r, hpr, hrn, ⟨_, hdoub⟩, hmin⟩ := exists_min_posDef_doubling_distance hA hp1 hp_lt htop
    exact Or.inl ⟨htop, r, hpr, hrn, hdoub, hmin,
      posDef_spectralDecay_perturbation_bound hA hE hp1 hpr hrn hdoub hpert⟩
  · exact Or.inr ⟨lt_of_not_ge htop,
    posDef_spectralDecay_perturbation_bound_all hA hE hp1 hp_lt hpert⟩

private lemma symm_two_rect_setup [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p k₁ : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι) (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hk1_pos : 1 ≤ k₁) (hk1_lt_k : k₁ < k) (hk1_lt_p : k₁ < p) (hkpk1 : k + p - k₁ < Fintype.card ι)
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
    let b₁ := (hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ + hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩) / 2
    let b₀ := hA.eigenvalues₀ ⟨k, hkn⟩ / 2; let a₀ := hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2
    let a₁ := (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ + hA.eigenvalues₀ ⟨k - k₁, by omega⟩) / 2
    let T := 2 * A.singularValue 0
    b₁ < b₀ ∧ b₀ < 0 ∧ 0 < a₀ ∧ a₀ < a₁ ∧
      ((A⁻¹).truncatedSVD p).toComplex =
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) b₁ b₀ T +
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) a₀ a₁ T ∧
      (((A + E)⁻¹).truncatedSVD p).toComplex =
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent (A + E) z) b₁ b₀ T +
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent (A + E) z) a₀ a₁ T ∧
      (∀ i : ι, hA.eigenvalues i ≠ 0) ∧ (∀ i : ι, hA.eigenvalues i ≠ b₁ ∧ hA.eigenvalues i ≠ b₀ ∧
        hA.eigenvalues i ≠ a₀ ∧ hA.eigenvalues i ≠ a₁) ∧
      SepAt A E hA hE (A.singularValue (Fintype.card ι - 1)) a₀ k ∧
      SepAt A E hA hE (eigGap hA (k - k₁ - 1)) a₁ (k - k₁) ∧
      SepAt A E hA hE (A.singularValue (Fintype.card ι - 1)) b₀ k ∧
      SepAt A E hA hE (eigGap hA (k + p - k₁ - 1)) b₁ (k + p - k₁) ∧
      (|a₁ - a₀| ≤ T ∧ |b₀ - b₁| ≤ T) ∧ (IsUnit (A + E) ∧ ∀ i : ι,
        (hA.add hE).eigenvalues i ≠ b₁ ∧ (hA.add hE).eigenvalues i ≠ b₀ ∧
        (hA.add hE).eigenvalues i ≠ a₀ ∧ (hA.add hE).eigenvalues i ≠ a₁) := by
  intro b₁ b₀ a₀ a₁ T; let n := Fintype.card ι
  have hσ_lo_pos := hermitian_singularValue_last_pos hA hunit
  have hσ₁_pos := hermitian_singularValue_zero_pos hA hunit
  have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hpos_k := (hsplit ⟨k - 1, by omega⟩).1 (by simp; omega)
  have hneg_k := (hsplit ⟨k, hkn⟩).2 (by simp)
  have hb : b₁ < b₀ := by
    have := hA.eigenvalues₀_antitone
      (Fin.mk_le_mk.mpr (by omega) : ⟨k, hkn⟩ ≤ ⟨k + p - k₁ - 1, by omega⟩)
    have := hA.eigenvalues₀_antitone
      (Fin.mk_le_mk.mpr (by omega) : ⟨k + p - k₁ - 1, by omega⟩ ≤ ⟨k + p - k₁, hkpk1⟩)
    dsimp [b₁, b₀]; linarith
  have hb₀ : b₀ < 0 := by dsimp [b₀]; linarith
  have ha₀ : 0 < a₀ := by dsimp [a₀]; linarith
  have ha : a₀ < a₁ := by
    have := hA.eigenvalues₀_antitone
      (Fin.mk_le_mk.mpr (by omega) : ⟨k - k₁, by omega⟩ ≤ ⟨k - 1, by omega⟩)
    have := hA.eigenvalues₀_antitone
      (Fin.mk_le_mk.mpr (by omega) : ⟨k - k₁ - 1, by omega⟩ ≤ ⟨k - k₁, by omega⟩)
    dsimp [a₀, a₁]; linarith
  have hE_sv : ‖E‖ < A.singularValue (n - 1) := by
    linarith [hpert1.trans_le ((min_le_right _ _).trans (min_le_right _ _)), norm_nonneg E]
  obtain ⟨hAEunit, _⟩ := hermitian_add_isUnit_and_sign_split hA hunit hE hsign hE_sv
  obtain ⟨htol, _, hAlo, hAhi, hAElo, hAEhi⟩ :=
    hermitian_singularValue_sep hA hunit hE hAEunit hp1 hpn hpert2
  obtain ⟨hwinA, hwinAE⟩ := win_abs_le_tol' hA hE hwin hpert2
  have ha₀_s := sepAt_pos_inner hA hE hk1 hkn.le hsplit (by
    have h := hermitian_singularValue_last_le_abs_eigenvalues₀ hA ⟨k - 1, by omega⟩
    rwa [abs_of_pos hpos_k] at h)
    (lt_of_lt_of_le hpert1 ((min_le_right _ _).trans (min_le_right _ _)))
  have hb₀_s := sepAt_neg_inner hA hE hkn hsplit
    (hermitian_singularValue_last_le_abs_eigenvalues₀ hA ⟨k, hkn⟩)
    (lt_of_lt_of_le hpert1 ((min_le_right _ _).trans (min_le_right _ _)))
  have ha₁_s : SepAt A E hA hE (eigGap hA (k - k₁ - 1)) a₁ (k - k₁) := by
    simpa only [show k - k₁ - 1 + 1 = k - k₁ from by omega] using
      sepAt_outer_gap hA hE (m := k - k₁) (by omega) (by omega) le_rfl
        (lt_of_lt_of_le hpert1 (min_le_left _ _))
  have hb₁_s : SepAt A E hA hE (eigGap hA (k + p - k₁ - 1)) b₁ (k + p - k₁) := by
    simpa only [show k + p - k₁ - 1 + 1 = k + p - k₁ from by omega] using
      sepAt_outer_gap hA hE (m := k + p - k₁) (by omega) hkpk1 le_rfl
        (lt_of_lt_of_le hpert1 ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hiffA, hbdA⟩ := heig_of_two_rects' hA (by omega : k ≤ k + p - k₁) hb hb₀ ha₀ ha hwinA
    fun j ↦ ⟨fun hj ↦ (ha₁_s.2.2.1 j).1 hj,
      fun ⟨h1, h2⟩ ↦ ⟨(ha₀_s.2.2.1 j).1 h2, (ha₁_s.2.2.1 j).2 h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(hb₁_s.2.2.1 j).1 h2, (hb₀_s.2.2.1 j).2 h1⟩,
      fun hj ↦ (hb₁_s.2.2.1 j).2 hj⟩
  obtain ⟨hiffAE, hbdAE⟩ := heig_of_two_rects' (hA.add hE) (by omega : k ≤ k + p - k₁)
    hb hb₀ ha₀ ha hwinAE fun j ↦ ⟨fun hj ↦ (ha₁_s.2.2.2 j).1 hj,
      fun ⟨h1, h2⟩ ↦ ⟨(ha₀_s.2.2.2 j).1 h2, (ha₁_s.2.2.2 j).2 h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(hb₁_s.2.2.2 j).1 h2, (hb₀_s.2.2.2 j).2 h1⟩,
      fun hj ↦ (hb₁_s.2.2.2 j).2 hj⟩
  have hlen_a : |a₁ - a₀| ≤ T := by
    have := (abs_le.mp
      (hermitian_abs_eigenvalues₀_le_singularValue_zero hA ⟨k - k₁ - 1, by omega⟩)).2
    have := hA.eigenvalues₀_antitone
      (Fin.mk_le_mk.mpr (by omega) : ⟨k - k₁ - 1, by omega⟩ ≤ ⟨k - k₁, by omega⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr ha.le)]; dsimp only [a₁, T]; linarith
  have hlen_b : |b₀ - b₁| ≤ T := by
    have := (abs_le.mp (hermitian_abs_eigenvalues₀_le_singularValue_zero hA ⟨k + p - k₁, hkpk1⟩)).1
    have := hA.eigenvalues₀_antitone
      (Fin.mk_le_mk.mpr (by omega) : ⟨k + p - k₁ - 1, by omega⟩ ≤ ⟨k + p - k₁, hkpk1⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hb.le)]; dsimp only [b₁, T]; linarith
  have hT_pos : 0 < T := by dsimp only [T]; linarith
  exact ⟨hb, hb₀, ha₀, ha,
    symm_truncatedSVD_inv_eq_add_rectContourIntegral hA hunit hb hb₀ ha₀ ha hT_pos htol
      hAlo hAhi hiffA hbdA,
    symm_truncatedSVD_inv_eq_add_rectContourIntegral (hA.add hE) hAEunit hb hb₀ ha₀ ha hT_pos
      htol hAElo hAEhi hiffAE hbdAE,
    eigenvalues_ne_zero_of_isUnit hA hunit, hbdA, ha₀_s, ha₁_s, hb₀_s, hb₁_s, ⟨hlen_a, hlen_b⟩,
    hAEunit, hbdAE⟩

private lemma symm_two_rect_PEP_bounds [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p k₁ : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι) (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hk1_pos : 1 ≤ k₁) (hk1_lt_k : k₁ < k) (hk1_lt_p : k₁ < p)
    (hkpk1 : k + p - k₁ < Fintype.card ι) (I_r : Finset (Fin (Fintype.card ι)))
    (hI_ne : I_r.Nonempty)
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
    let b₁ := (hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ +
      hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩) / 2
    let b₀ := hA.eigenvalues₀ ⟨k, hkn⟩ / 2
    let a₀ := hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2
    let a₁ := (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ +
      hA.eigenvalues₀ ⟨k - k₁, by omega⟩) / 2
    let T := 2 * A.singularValue 0; let x := interactionParam (eigenbasis₀ hA) E I_r
    let r : ℝ := (I_r.card : ℝ)
    2 * contourF1 A (specProj hA I_r * E * specProj hA I_r) a₀ a₁ T ≤
      4 * r ^ 2 * x / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 +
      5 * r ^ 2 * x / (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) ∧
    2 * contourF1 A (specProj hA I_r * E * specProj hA I_r) b₁ b₀ T ≤
      4 * r ^ 2 * x / |hA.eigenvalues₀ ⟨k, hkn⟩| ^ 2 +
      5 * r ^ 2 * x / (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1)) := by
  intro b₁ b₀ a₀ a₁ T x r
  obtain ⟨hb, hb₀, ha₀, ha, _, _, _, hbdA, _, _, _, _, ⟨hlen_a, hlen_b⟩, _, _⟩ :=
    symm_two_rect_setup hA hunit hE hk1 hkn hp1 hpn hk1_pos hk1_lt_k hk1_lt_p hkpk1
      hsign hwin hpert1 hpert2
  have hσ₁_pos := hermitian_singularValue_zero_pos hA hunit
  have hgpos_pos : 0 < eigGap hA (k - k₁ - 1) :=
    lt_of_le_of_lt (by positivity) (hpert1.trans_le (min_le_left _ _))
  have hgneg_pos : 0 < eigGap hA (k + p - k₁ - 1) :=
    lt_of_le_of_lt (by positivity) (hpert1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hpos_k := (hsplit ⟨k - 1, by omega⟩).1 (by simp; omega)
  have hneg_k := (hsplit ⟨k, hkn⟩).2 (by simp)
  have hpos_kk1 := (hsplit ⟨k - k₁, by omega⟩).1 (by simp; omega)
  have hpos_kk1m := (hsplit ⟨k - k₁ - 1, by omega⟩).1 (by simp; omega)
  have hneg_kpk1 := (hsplit ⟨k + p - k₁ - 1, by omega⟩).2 (by simp; omega)
  have hgap_p : eigGap hA (k - k₁ - 1) =
      hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ - hA.eigenvalues₀ ⟨k - k₁, by omega⟩ := by
    rw [eigGap_of_lt hA (by omega)]; congr 2; ext; dsimp; omega
  have hgap_n : eigGap hA (k + p - k₁ - 1) =
      hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ - hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩ := by
    rw [eigGap_of_lt hA (by omega)]; congr 2; ext; dsimp; omega
  have hneg_kpk1p : hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩ < 0 := by linarith [hgap_n, hneg_kpk1]
  have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hden_a_le : hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1) ≤
      2 * π * A.singularValue 0 ^ 2 := by
    have h1 := (abs_le.mp (hermitian_abs_eigenvalues₀_le_singularValue_zero hA
      ⟨k - k₁ - 1, by omega⟩)).2
    have h2 : eigGap hA (k - k₁ - 1) ≤ A.singularValue 0 := by linarith [hgap_p, hpos_kk1]
    calc _ ≤ A.singularValue 0 * A.singularValue 0 := mul_le_mul h1 h2 hgpos_pos.le hσ₁_pos.le
      _ = 1 * A.singularValue 0 ^ 2 := by ring
      _ ≤ 2 * π * A.singularValue 0 ^ 2 := by gcongr
  have hden_b_le : |hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1) ≤
      2 * π * A.singularValue 0 ^ 2 := by
    have h1 := hermitian_abs_eigenvalues₀_le_singularValue_zero hA ⟨k + p - k₁, hkpk1⟩
    have h2 : eigGap hA (k + p - k₁ - 1) ≤ |hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| := by
      rw [hgap_n, abs_of_neg hneg_kpk1p]; linarith
    calc _ ≤ A.singularValue 0 * A.singularValue 0 :=
          mul_le_mul h1 (h2.trans h1) hgneg_pos.le hσ₁_pos.le
      _ = 1 * A.singularValue 0 ^ 2 := by ring
      _ ≤ 2 * π * A.singularValue 0 ^ 2 := by gcongr
  have hgap_sep : ∀ {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < Fintype.card ι) (j : Fin (Fintype.card ι)),
      eigGap hA (m - 1) / 2 ≤ |(hA.eigenvalues₀ ⟨m - 1, by omega⟩ + hA.eigenvalues₀ ⟨m, hmn⟩) / 2 -
        hA.eigenvalues₀ j| := fun {m} hm1 hmn j ↦ by
    have hgap : eigGap hA (m - 1) = hA.eigenvalues₀ ⟨m - 1, by omega⟩ - hA.eigenvalues₀ ⟨m, hmn⟩ :=
      by rw [eigGap_of_lt hA (by omega)]; congr 2; ext; dsimp; omega
    rcases lt_or_ge (j : ℕ) m with hj | hj
    · have : hA.eigenvalues₀ ⟨m - 1, by omega⟩ ≤ hA.eigenvalues₀ j :=
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hj))
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hgap, eigGap_nonneg hA (m - 1)])]
      linarith [hgap, eigGap_nonneg hA (m - 1)]
    · have : hA.eigenvalues₀ j ≤ hA.eigenvalues₀ ⟨m, hmn⟩ :=
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj)
      rw [abs_of_nonneg (by linarith [hgap, eigGap_nonneg hA (m - 1)])]
      linarith [hgap, eigGap_nonneg hA (m - 1)]
  have hFa := two_contourF1_PEP_le hA (E := E) I_r a₀ a₁ (A.singularValue 0)
    (hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2) (eigGap hA (k - k₁ - 1) / 2)
    (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) ha.le
    (fun h ↦ absurd (ha₀.trans_le h.1) (lt_irrefl 0)) hI_ne hσ₁_pos
    (by positivity) (by positivity) (mul_pos hpos_kk1m hgpos_pos) hden_a_le hlen_a
    (fun i ↦ (hbdA i).2.2.1.symm) (fun i ↦ (hbdA i).2.2.2.symm)
    (fun j _ ↦ by
      rcases lt_or_ge (j : ℕ) k with hj | hj
      · have := hA.eigenvalues₀_antitone
          (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hj) : j ≤ ⟨k - 1, by omega⟩)
        dsimp only [a₀]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have := (hsplit j).2 hj
        dsimp only [a₀]; rw [abs_of_nonneg (by linarith)]; linarith)
    (fun j _ ↦ by
      dsimp only [a₁]
      simpa only [show k - k₁ - 1 + 1 = k - k₁ from by omega] using
        hgap_sep (m := k - k₁) (by omega) (by omega) j)
  have hFb := two_contourF1_PEP_le hA (E := E) I_r b₁ b₀ (A.singularValue 0)
    (eigGap hA (k + p - k₁ - 1) / 2) (|hA.eigenvalues₀ ⟨k, hkn⟩| / 2)
    (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1)) hb.le
    (fun h ↦ absurd (h.2.trans_lt hb₀) (lt_irrefl 0)) hI_ne hσ₁_pos
    (by positivity) (div_pos (abs_pos.mpr hneg_k.ne) zero_lt_two)
    (mul_pos (abs_pos.mpr hneg_kpk1p.ne) hgneg_pos)
    hden_b_le hlen_b (fun i ↦ (hbdA i).1.symm) (fun i ↦ (hbdA i).2.1.symm)
    (fun j _ ↦ by
      dsimp only [b₁]
      simpa only [show k + p - k₁ - 1 + 1 = k + p - k₁ from by omega] using
        hgap_sep (m := k + p - k₁) (by omega) hkpk1 j)
    fun j _ ↦ by
      rcases lt_or_ge (j : ℕ) k with hj | hj
      · have := (hsplit j).1 hj
        dsimp only [b₀]; rw [abs_of_neg hneg_k, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj : ⟨k, hkn⟩ ≤ j)
        dsimp only [b₀]; rw [abs_of_neg hneg_k, abs_of_nonneg (by linarith)]; linarith
  have hx_nn : 0 ≤ x := interactionParam_nonneg _ _ _
  dsimp only at hFa hFb; refine ⟨?_, ?_⟩
  · have h0 : r ^ 2 * x / (|a₀| * (hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2)) =
        4 * r ^ 2 * x / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 := by
      rw [abs_of_pos ha₀]; field_simp [hpos_k.ne']; ring
    have ha1_ge : hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ / 2 ≤ |a₁| := by
      rw [abs_of_pos (ha₀.trans ha)]; linarith [hpos_kk1]
    have h1 : r ^ 2 * x / (|a₁| * (eigGap hA (k - k₁ - 1) / 2)) ≤
        4 * r ^ 2 * x / (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) :=
      (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg r) hx_nn)
        (div_pos (mul_pos hpos_kk1m hgpos_pos) (by norm_num))
        (show hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1) / 4 ≤
          |a₁| * (eigGap hA (k - k₁ - 1) / 2) by nlinarith [hgpos_pos])).trans_eq (by ring)
    have hcomb : 4 * r ^ 2 * x / (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) +
        r ^ 2 * x / (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) =
        5 * r ^ 2 * x / (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) := by ring
    dsimp only [a₀, a₁, T, r, x] at hFa h0 h1 hcomb ⊢; linarith [hFa, h0, h1, hcomb]
  · have h1 : r ^ 2 * x / (|b₀| * (|hA.eigenvalues₀ ⟨k, hkn⟩| / 2)) =
        4 * r ^ 2 * x / |hA.eigenvalues₀ ⟨k, hkn⟩| ^ 2 := by
      rw [abs_of_neg hb₀, abs_of_neg hneg_k]; field_simp [hneg_k.ne]; ring
    have hb1_ge : |hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| / 2 ≤ |b₁| := by
      rw [abs_of_neg (hb.trans hb₀), abs_of_neg hneg_kpk1p]; linarith
    have h0 : r ^ 2 * x / (|b₁| * (eigGap hA (k + p - k₁ - 1) / 2)) ≤ 4 * r ^ 2 * x /
        (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1)) :=
      (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg r) hx_nn)
        (div_pos (mul_pos (abs_pos.mpr hneg_kpk1p.ne) hgneg_pos) (by norm_num))
        (show |hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1) / 4 ≤
          |b₁| * (eigGap hA (k + p - k₁ - 1) / 2) by nlinarith [hgneg_pos])).trans_eq (by ring)
    have hcomb : 4 * r ^ 2 * x / (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| *
          eigGap hA (k + p - k₁ - 1)) + r ^ 2 * x / (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| *
          eigGap hA (k + p - k₁ - 1)) = 5 * r ^ 2 * x / (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| *
          eigGap hA (k + p - k₁ - 1)) := by ring
    dsimp only [b₁, b₀, T, r, x] at hFb h0 h1 hcomb ⊢; linarith [hFb, h0, h1, hcomb]

/-- Subset-explicit form of Theorem 5.1 (`inverse-arxiv.tex`, lines 985–987;
see `README.md`, `## Formalization Notes`): for any `r`-element subset `I_r`
containing `[k - k₁, k + p - k₁)` and satisfying singular-value doubling
`2 * σ_{n-p+1} ≤ σ_{n-r}` outside `I_r`, the log-free perturbation bound holds with constants
`34, 4, 5, 4, 5`. -/
theorem symm_spectral_decay_perturbation_bound_of_subset [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p k₁ r : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι)
    (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hk1_pos : 1 ≤ k₁) (hk1_lt_k : k₁ < k) (hk1_lt_p : k₁ < p)
    (hkpk1 : k + p - k₁ < Fintype.card ι)
    (hr_pos : 1 ≤ r) (hrn : r < Fintype.card ι)
    (I_r : Finset (Fin (Fintype.card ι))) (hI_card : I_r.card = r)
    (hI_sub : ∀ i : Fin (Fintype.card ι), k - k₁ ≤ (i : ℕ) → (i : ℕ) < k + p - k₁ → i ∈ I_r)
    (hI_out : ∀ j ∉ I_r, A.singularValue (Fintype.card ι - r - 1) ≤ |hA.eigenvalues₀ j|)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((k - k₁ ≤ (i : ℕ) ∧ (i : ℕ) < k + p - k₁) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (((i : ℕ) < k - k₁ ∨ k + p - k₁ ≤ (i : ℕ)) →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hdoub : 2 * A.singularValue (Fintype.card ι - p) ≤
      A.singularValue (Fintype.card ι - r - 1))
    (hpert1 : 4 * ‖E‖ < min (eigGap hA (k - k₁ - 1))
      (min (eigGap hA (k + p - k₁ - 1)) (A.singularValue (Fintype.card ι - 1))))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    let x := interactionParam (eigenbasis₀ hA) E I_r
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      34 * ‖E‖ / (A.singularValue (Fintype.card ι - 1) *
        A.singularValue (Fintype.card ι - r - 1)) +
      4 * (r : ℝ) ^ 2 * x / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 +
      5 * (r : ℝ) ^ 2 * x /
        (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) +
      4 * (r : ℝ) ^ 2 * x / |hA.eigenvalues₀ ⟨k, hkn⟩| ^ 2 +
      5 * (r : ℝ) ^ 2 * x /
        (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1)) := by
  intro x
  let b₁ := (hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ +
    hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩) / 2
  let b₀ := hA.eigenvalues₀ ⟨k, hkn⟩ / 2
  let a₀ := hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2
  let a₁ := (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ + hA.eigenvalues₀ ⟨k - k₁, by omega⟩) / 2
  let σ₁ := A.singularValue 0; let T := 2 * σ₁
  let σ_lo := A.singularValue (Fintype.card ι - 1)
  let σ_in := A.singularValue (Fintype.card ι - p)
  let σ_out := A.singularValue (Fintype.card ι - r - 1)
  obtain ⟨hb, hb₀, ha₀, ha, hrepA, hrepAE, heig_ne0, hbdA,
      ha₀_s, ha₁_s, hb₀_s, hb₁_s, ⟨hlen_a, hlen_b⟩, _, _⟩ :=
    symm_two_rect_setup hA hunit hE hk1 hkn hp1 hpn hk1_pos hk1_lt_k hk1_lt_p hkpk1
      hsign hwin hpert1 hpert2
  have hσ_lo_pos := hermitian_singularValue_last_pos hA hunit
  have hσ_in_nn := A.singularValue_nonneg (Fintype.card ι - p)
  have hσ_out_pos : 0 < σ_out := hσ_lo_pos.trans_le (A.singularValue_antitone (by omega))
  have hσ₁_pos := hermitian_singularValue_zero_pos hA hunit
  have hσ_lo_le : σ_lo ≤ σ₁ := A.singularValue_antitone (Nat.zero_le _)
  have hσ_out_le : σ_out ≤ σ₁ := A.singularValue_antitone (Nat.zero_le _)
  have hgpos_pos : 0 < eigGap hA (k - k₁ - 1) :=
    lt_of_le_of_lt (by positivity) (hpert1.trans_le (min_le_left _ _))
  have hgneg_pos : 0 < eigGap hA (k + p - k₁ - 1) :=
    lt_of_le_of_lt (by positivity) (hpert1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsplit := hermitian_split_of_sign_iff hA hunit hsign
  have hpos_k := (hsplit ⟨k - 1, by omega⟩).1 (by simp; omega)
  have hneg_k := (hsplit ⟨k, hkn⟩).2 (by simp)
  have hpos_kk1 := (hsplit ⟨k - k₁, by omega⟩).1 (by simp; omega)
  have hneg_kpk1 := (hsplit ⟨k + p - k₁ - 1, by omega⟩).2 (by simp; omega)
  have hE_le_σlo : 4 * ‖E‖ ≤ σ_lo :=
    (hpert1.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hE_le_gp : 4 * ‖E‖ ≤ eigGap hA (k - k₁ - 1) := (hpert1.trans_le (min_le_left _ _)).le
  have hE_le_gn : 4 * ‖E‖ ≤ eigGap hA (k + p - k₁ - 1) :=
    (hpert1.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have h_pos_in : ∀ j : Fin (Fintype.card ι),
      a₀ < hA.eigenvalues₀ j → hA.eigenvalues₀ j < a₁ → k - k₁ ≤ (j : ℕ) ∧ (j : ℕ) < k :=
    fun j h1 h2 ↦
      ⟨by_contra fun h ↦ absurd ((ha₁_s.2.2.1 j).1 (Nat.lt_of_not_le h)) (not_lt.mpr h2.le),
       by_contra fun h ↦ absurd ((ha₀_s.2.2.1 j).2 (not_lt.mp h)) (not_lt.mpr h1.le)⟩
  have h_neg_in : ∀ j : Fin (Fintype.card ι),
      b₁ < hA.eigenvalues₀ j → hA.eigenvalues₀ j < b₀ → k ≤ (j : ℕ) ∧ (j : ℕ) < k + p - k₁ :=
    fun j h1 h2 ↦
      ⟨by_contra fun h ↦ absurd ((hb₀_s.2.2.1 j).1 (Nat.lt_of_not_le h)) (not_lt.mpr h2.le),
       by_contra fun h ↦ absurd ((hb₁_s.2.2.1 j).2 (not_lt.mp h)) (not_lt.mpr h1.le)⟩
  have hdoub_lk : 2 * |a₀| ≤ σ_out := by
    have := (hwin ⟨k - 1, by omega⟩).1 ⟨by simp; omega, by simp; omega⟩
    rw [abs_of_pos hpos_k] at this; rw [abs_of_pos ha₀]; linarith
  have hdoub_lkp1 : 2 * |b₀| ≤ σ_out := by
    have := (hwin ⟨k, hkn⟩).1 ⟨by simp, by simp; omega⟩
    rw [abs_of_neg hneg_k] at this; rw [abs_of_neg hb₀]; linarith
  have hdoub_kk1 : 2 * hA.eigenvalues₀ ⟨k - k₁, by omega⟩ ≤ σ_out := by
    have := (hwin ⟨k - k₁, by omega⟩).1 ⟨by simp, by simp; omega⟩
    rw [abs_of_pos hpos_kk1] at this; linarith
  have hdoub_kpk1 : 2 * |hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩| ≤ σ_out := by
    linarith [(hwin ⟨k + p - k₁ - 1, by omega⟩).1 ⟨by simp; omega, by simp; omega⟩]
  have hdiff_a := norm_rectContourIntegral_diff_spectralDecay_le hA hE I_r ha rfl
    (fun h ↦ absurd (ha₀.trans_le h.1) (lt_irrefl 0)) heig_ne0
    (fun i ↦ (hbdA i).2.2.1) (fun i ↦ (hbdA i).2.2.2)
    (fun j hj ↦ hI_sub j (h_pos_in j (Finset.mem_filter.mp hj).2.1
      (Finset.mem_filter.mp hj).2.2).1 (by
        have := (h_pos_in j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2).2; omega))
    hσ_lo_pos hσ_in_nn hσ_out_pos hσ₁_pos hσ_lo_le hσ_out_le hdoub
    (fun i hi ↦ ⟨hermitian_singularValue_last_le_abs_eigenvalues₀ hA i, (hwin i).1
      ⟨(h_pos_in i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2).1, by
        have := (h_pos_in i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2).2; omega⟩⟩)
    hI_out (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by linarith) (by linarith)
    (by rw [abs_of_pos ha₀]; have h := hermitian_singularValue_last_le_abs_eigenvalues₀ hA
          ⟨k - 1, by omega⟩; rw [abs_of_pos hpos_k] at h; linarith)
    (by rw [abs_of_pos (ha₀.trans ha)]
        have h := hermitian_singularValue_last_le_abs_eigenvalues₀ hA ⟨k - k₁ - 1, by omega⟩
        rw [abs_of_pos ((hsplit ⟨k - k₁ - 1, by omega⟩).1 (by simp; omega))] at h
        have := hA.eigenvalues₀_antitone
          (Fin.mk_le_mk.mpr (by omega) : ⟨k - k₁ - 1, by omega⟩ ≤ ⟨k - k₁, by omega⟩)
        linarith)
    hE_le_σlo (by linarith [hE_le_σlo]) (by linarith [hE_le_gp]) (Or.inl ⟨le_rfl, le_rfl, le_rfl⟩)
    hlen_a (lift_eig0 hA ha₀_s.1) (lift_eig0 hA ha₁_s.1)
    (abs_half_sub_eigenvalues₀_ge hA I_r hdoub_lk hI_out)
    (abs_outerPos_sub_eigenvalues₀_ge hA I_r hk1_pos hk1_lt_k hkn.le hpos_kk1 hσ_out_pos
      hdoub_kk1 hI_out)
    (lift_eig0 (hA.add hE) ha₀_s.2.1) (lift_eig0 (hA.add hE) ha₁_s.2.1)
  have hdiff_b := norm_rectContourIntegral_diff_spectralDecay_le hA hE I_r hb rfl
    (fun h ↦ absurd (h.2.trans_lt hb₀) (lt_irrefl 0)) heig_ne0
    (fun i ↦ (hbdA i).1) (fun i ↦ (hbdA i).2.1)
    (fun j hj ↦ hI_sub j (by
      have := (h_neg_in j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2).1; omega)
      (h_neg_in j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2).2)
    hσ_lo_pos hσ_in_nn hσ_out_pos hσ₁_pos hσ_lo_le hσ_out_le hdoub
    (fun i hi ↦ ⟨hermitian_singularValue_last_le_abs_eigenvalues₀ hA i, (hwin i).1
      ⟨by have := (h_neg_in i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2).1; omega,
       (h_neg_in i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2).2⟩⟩)
    hI_out (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by linarith) (by linarith)
    (by rw [abs_of_neg (hb.trans hb₀)]
        have h := hermitian_singularValue_last_le_abs_eigenvalues₀ hA ⟨k, hkn⟩
        rw [abs_of_neg hneg_k] at h
        have := hA.eigenvalues₀_antitone
          (Fin.mk_le_mk.mpr (by omega) : ⟨k, hkn⟩ ≤ ⟨k + p - k₁ - 1, by omega⟩)
        have := hA.eigenvalues₀_antitone
          (Fin.mk_le_mk.mpr (by omega) : ⟨k + p - k₁ - 1, by omega⟩ ≤ ⟨k + p - k₁, hkpk1⟩)
        linarith)
    (by rw [abs_of_neg hb₀]; have h := hermitian_singularValue_last_le_abs_eigenvalues₀ hA ⟨k, hkn⟩
        rw [abs_of_neg hneg_k] at h; linarith)
    hE_le_σlo (by linarith [hE_le_gn]) (by linarith [hE_le_σlo]) (Or.inr ⟨le_rfl, le_rfl, le_rfl⟩)
    hlen_b (lift_eig0 hA hb₁_s.1) (lift_eig0 hA hb₀_s.1)
    (abs_outerNeg_sub_eigenvalues₀_ge hA I_r hk1_lt_p hkpk1 hneg_kpk1 hσ_out_pos
      hdoub_kpk1 hI_out)
    (abs_half_sub_eigenvalues₀_ge hA I_r hdoub_lkp1 hI_out)
    (lift_eig0 (hA.add hE) hb₁_s.2.1) (lift_eig0 (hA.add hE) hb₀_s.2.1)
  obtain ⟨hFa', hFb'⟩ := symm_two_rect_PEP_bounds hA hunit hE hk1 hkn hp1 hpn hk1_pos hk1_lt_k
    hk1_lt_p hkpk1 I_r (Finset.card_pos.mp (by omega)) hsign hwin hpert1 hpert2
  rw [hI_card] at hFa' hFb'; dsimp only [σ₁, σ_lo, σ_out, a₀, a₁, b₀, b₁] at hdiff_a hdiff_b
  have h34 : 17 * ‖E‖ / (A.singularValue (Fintype.card ι - 1) *
        A.singularValue (Fintype.card ι - r - 1)) + 17 * ‖E‖ /
      (A.singularValue (Fintype.card ι - 1) * A.singularValue (Fintype.card ι - r - 1)) =
      34 * ‖E‖ / (A.singularValue (Fintype.card ι - 1) *
        A.singularValue (Fintype.card ι - r - 1)) := by ring
  rw [← Matrix.l2_opNorm_toComplex, Matrix.toComplex_sub, hrepAE, hrepA, add_sub_add_comm]
  dsimp only [x]
  exact ((norm_add_le _ _).trans (add_le_add hdiff_b hdiff_a)).trans (by linarith [hFa', hFb', h34])

/-- **Theorem 5.1** (`inverse-arxiv.tex`, lines 985–987; see
`README.md`, `## Formalization Notes`): for invertible real symmetric `A`
(`1 ≤ p ≤ r < n`) satisfying singular-value doubling `2 * σ_{n-p+1} ≤ σ_{n-r}`, there exists an
important subset `I_r` of cardinality `r` covering `[k - k₁, k + p - k₁)` with `σ_{n-r} ≤ |λ_j|`
for `j ∉ I_r` such that
`‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤ 34 * ‖E‖ / (σ_n * σ_{n-r}) +`
`4 * r^2 * x / λ_k^2 + 5 * r^2 * x / (λ_{k-k₁} * δ_{k-k₁}) + 4 * r^2 * x / |λ_{k+1}|^2 +`
`5 * r^2 * x / (|λ_{k+p-k₁+1}| * δ_{k+p-k₁})`. -/
theorem symm_spectral_decay_perturbation_bound [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p k₁ r : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι)
    (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hk1_pos : 1 ≤ k₁) (hk1_lt_k : k₁ < k) (hk1_lt_p : k₁ < p)
    (hkpk1 : k + p - k₁ < Fintype.card ι)
    (hpr : p ≤ r) (hrn : r < Fintype.card ι)
    (hsign : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ 0 < hA.eigenvalues₀ i)
    (hwin : ∀ i : Fin (Fintype.card ι),
      ((k - k₁ ≤ (i : ℕ) ∧ (i : ℕ) < k + p - k₁) →
        |hA.eigenvalues₀ i| ≤ A.singularValue (Fintype.card ι - p)) ∧
      (((i : ℕ) < k - k₁ ∨ k + p - k₁ ≤ (i : ℕ)) →
        A.singularValue (Fintype.card ι - p - 1) ≤ |hA.eigenvalues₀ i|))
    (hdoub : 2 * A.singularValue (Fintype.card ι - p) ≤
      A.singularValue (Fintype.card ι - r - 1))
    (hpert1 : 4 * ‖E‖ < min (eigGap hA (k - k₁ - 1))
      (min (eigGap hA (k + p - k₁ - 1)) (A.singularValue (Fintype.card ι - 1))))
    (hpert2 : 2 * ‖E‖ <
      A.singularValue (Fintype.card ι - p - 1) - A.singularValue (Fintype.card ι - p)) :
    ∃ I_r : Finset (Fin (Fintype.card ι)),
      I_r.card = r ∧
      (∀ i : Fin (Fintype.card ι), k - k₁ ≤ (i : ℕ) → (i : ℕ) < k + p - k₁ → i ∈ I_r) ∧
      (∀ j ∉ I_r, A.singularValue (Fintype.card ι - r - 1) ≤ |hA.eigenvalues₀ j|) ∧
      let x := interactionParam (eigenbasis₀ hA) E I_r
      ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
        34 * ‖E‖ / (A.singularValue (Fintype.card ι - 1) *
          A.singularValue (Fintype.card ι - r - 1)) +
        4 * (r : ℝ) ^ 2 * x / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 +
        5 * (r : ℝ) ^ 2 * x /
          (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) +
        4 * (r : ℝ) ^ 2 * x / |hA.eigenvalues₀ ⟨k, hkn⟩| ^ 2 +
        5 * (r : ℝ) ^ 2 * x /
          (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1)) := by
  obtain ⟨I_r, hcard, hout, hlt_mem⟩ := exists_importantSubset_card hA hrn
  have hsv_lt :
      A.singularValue (Fintype.card ι - p) < A.singularValue (Fintype.card ι - p - 1) := by
    linarith [norm_nonneg E]
  have hsub : ∀ i : Fin (Fintype.card ι), k - k₁ ≤ (i : ℕ) → (i : ℕ) < k + p - k₁ → i ∈ I_r :=
    fun i h1 h2 ↦ hlt_mem i (((hwin i).1 ⟨h1, h2⟩).trans_lt
      (hsv_lt.trans_le (A.singularValue_antitone (by omega))))
  exact ⟨I_r, hcard, hsub, hout, symm_spectral_decay_perturbation_bound_of_subset hA hunit hE hk1
    hkn hp1 hpn hk1_pos hk1_lt_k hk1_lt_p hkpk1 (hp1.trans hpr) hrn I_r hcard hsub hout hsign
    hwin hdoub hpert1 hpert2⟩

/-- Boundary case `r = n` (`I_r = Finset.univ`, `I_rᶜ = ∅`, `E₁ = 0`) of
`symm_spectral_decay_perturbation_bound`: when `I_r = Finset.univ`, the complement singular-value
term vanishes and the bound reduces directly to the four interaction-parameter terms. -/
theorem symm_spectral_decay_perturbation_bound_all [Nonempty ι] {A E : Matrix ι ι ℝ}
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
    let n := Fintype.card ι
    let x := interactionParam (eigenbasis₀ hA) E Finset.univ
    ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
      4 * (n : ℝ) ^ 2 * x / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 +
      5 * (n : ℝ) ^ 2 * x /
        (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) +
      4 * (n : ℝ) ^ 2 * x / |hA.eigenvalues₀ ⟨k, hkn⟩| ^ 2 +
      5 * (n : ℝ) ^ 2 * x /
        (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1)) := by
  intro n x
  let b₁ := (hA.eigenvalues₀ ⟨k + p - k₁ - 1, by omega⟩ + hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩) / 2
  let b₀ := hA.eigenvalues₀ ⟨k, hkn⟩ / 2; let a₀ := hA.eigenvalues₀ ⟨k - 1, by omega⟩ / 2
  let a₁ := (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ + hA.eigenvalues₀ ⟨k - k₁, by omega⟩) / 2
  let T := 2 * A.singularValue 0
  obtain ⟨hb, hb₀, ha₀, ha, hrepA, hrepAE, _, _, ha₀_s, ha₁_s, hb₀_s, hb₁_s, _, _, _⟩ :=
    symm_two_rect_setup hA hunit hE hk1 hkn hp1 hpn hk1_pos hk1_lt_k hk1_lt_p hkpk1
      hsign hwin hpert1 hpert2
  have hT_pos : 0 < T := by
    have := hermitian_singularValue_zero_pos hA hunit; dsimp only [T]; linarith
  let δ := min (eigGap hA (k - k₁ - 1))
    (min (eigGap hA (k + p - k₁ - 1)) (A.singularValue (Fintype.card ι - 1)))
  have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hpert1
  have ha0 := sepAt_mono (d := δ) ((min_le_right _ _).trans (min_le_right _ _)) ha₀_s
  have ha1 := sepAt_mono (d := δ) (min_le_left _ _) ha₁_s
  have hb0 := sepAt_mono (d := δ) ((min_le_right _ _).trans (min_le_right _ _)) hb₀_s
  have hb1 := sepAt_mono (d := δ) ((min_le_right _ _).trans (min_le_left _ _)) hb₁_s
  have boot_rect : ∀ {x₀ x₁ : ℝ} {m0 m1 : ℕ} (hx : x₀ < x₁) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
      (hx0 : SepAt A E hA hE δ x₀ m0) (hx1 : SepAt A E hA hE δ x₁ m1),
      (∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ)) ∧
      (∀ z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I)), ∀ i : ι, z ≠ ((hA.add hE).eigenvalues i : ℂ)) ∧
      contourF A (A + E) x₀ x₁ T ≤ 2 * contourF1 A E x₀ x₁ T := fun hx h0 hx0 hx1 ↦ by
    have hneA := rect_frontier_ne hA hx.le hT_pos (by positivity) (by positivity)
      (lift_eig0 hA hx0.1) (lift_eig0 hA hx1.1)
    have hneAE := rect_frontier_ne (hA.add hE) hx.le hT_pos (by positivity) (by positivity)
      (lift_eig0 (hA.add hE) hx0.2.1) (lift_eig0 (hA.add hE) hx1.2.1)
    have hm : 0 < min T (δ / 4) := lt_min hT_pos (by positivity)
    have hEm : ‖E‖ ≤ min T (δ / 4) := le_min (by
      have h1 : δ ≤ A.singularValue (Fintype.card ι - 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 := A.singularValue_antitone (Nat.zero_le (Fintype.card ι - 1))
      dsimp only [δ, T] at h1 ⊢; linarith) (by linarith)
    refine ⟨hneA, hneAE, contourF_le_two_mul_contourF1_of_resolvent_le hA hE hx.le hT_pos h0
      hneA hneAE fun z hz ↦ (mul_le_mul hEm (norm_complexResolvent_le_of_dist_ge (hA.add hE) hm
        (frontier_dist_of_re_sep (hA.add hE) hx.le hT_pos hx0.2.1 hx1.2.1 z hz))
        (norm_nonneg _) hm.le).trans_eq (mul_inv_cancel₀ hm.ne')⟩
  obtain ⟨hneAb, hneAEb, hboot_b⟩ :=
    boot_rect hb (fun h ↦ absurd (h.2.trans_lt hb₀) (lt_irrefl 0)) hb1 hb0
  obtain ⟨hneAa, hneAEa, hboot_a⟩ :=
    boot_rect ha (fun h ↦ absurd (ha₀.trans_le h.1) (lt_irrefl 0)) ha0 ha1
  have hF := norm_sub_le_add_contourF_of_rectContourIntegral hA (hA.add hE) hb hb₀ ha₀ ha
    hT_pos hneAb hneAEb hneAa hneAEa hrepA hrepAE
  obtain ⟨hFa, hFb⟩ := symm_two_rect_PEP_bounds hA hunit hE hk1 hkn hp1 hpn hk1_pos hk1_lt_k
    hk1_lt_p hkpk1 Finset.univ Finset.univ_nonempty hsign hwin hpert1 hpert2
  rw [specProj_univ, Matrix.one_mul, Matrix.mul_one, Finset.card_univ, Fintype.card_fin] at hFa hFb
  dsimp only [n, x]; linarith [hF, hboot_b, hboot_a, hFa, hFb]

/-- Unified symmetric spectral-decay perturbation theorem (`inverse-arxiv.tex`, lines 985–992). -/
theorem symm_spectral_decay_of_doubling_or_all [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A) (hE : E.IsHermitian)
    {k p k₁ : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι) (hp1 : 1 ≤ p) (hpn : p < Fintype.card ι)
    (hk1_pos : 1 ≤ k₁) (hk1_lt_k : k₁ < k) (hk1_lt_p : k₁ < p) (hkpk1 : k + p - k₁ < Fintype.card ι)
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
    let n := Fintype.card ι
    (2 * A.singularValue (n - p) ≤ A.singularValue 0 ∧
      ∃ r : ℕ, p ≤ r ∧ ∃ hr : r < n,
        2 * A.singularValue (n - p) ≤ A.singularValue (n - r - 1) ∧
        (∀ r', p ≤ r' → r' < r → A.singularValue (n - r' - 1) < 2 * A.singularValue (n - p)) ∧
        ∃ I_r : Finset (Fin n), I_r.card = r ∧
          (∀ i : Fin n, k - k₁ ≤ (i : ℕ) → (i : ℕ) < k + p - k₁ → i ∈ I_r) ∧
          (∀ j ∉ I_r, A.singularValue (n - r - 1) ≤ |hA.eigenvalues₀ j|) ∧
          let x := interactionParam (eigenbasis₀ hA) E I_r
          ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
            34 * ‖E‖ / (A.singularValue (n - 1) * A.singularValue (n - r - 1)) +
            4 * (r : ℝ) ^ 2 * x / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 + 5 * (r : ℝ) ^ 2 * x /
              (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) +
            4 * (r : ℝ) ^ 2 * x / |hA.eigenvalues₀ ⟨k, hkn⟩| ^ 2 + 5 * (r : ℝ) ^ 2 * x /
              (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1))) ∨
    (A.singularValue 0 < 2 * A.singularValue (n - p) ∧
      let x := interactionParam (eigenbasis₀ hA) E Finset.univ
      ‖((A + E)⁻¹).truncatedSVD p - (A⁻¹).truncatedSVD p‖ ≤
        4 * (n : ℝ) ^ 2 * x / (hA.eigenvalues₀ ⟨k - 1, by omega⟩) ^ 2 + 5 * (n : ℝ) ^ 2 * x /
          (hA.eigenvalues₀ ⟨k - k₁ - 1, by omega⟩ * eigGap hA (k - k₁ - 1)) +
        4 * (n : ℝ) ^ 2 * x / |hA.eigenvalues₀ ⟨k, hkn⟩| ^ 2 + 5 * (n : ℝ) ^ 2 * x /
          (|hA.eigenvalues₀ ⟨k + p - k₁, hkpk1⟩| * eigGap hA (k + p - k₁ - 1))) := by
  classical
  by_cases htop : 2 * A.singularValue (Fintype.card ι - p) ≤ A.singularValue 0
  · let P : ℕ → Prop := fun r ↦ p ≤ r ∧ r < Fintype.card ι ∧
      2 * A.singularValue (Fintype.card ι - p) ≤ A.singularValue (Fintype.card ι - r - 1)
    have hex : ∃ r, P r := ⟨Fintype.card ι - 1, by omega, by omega, by
      simpa [show Fintype.card ι - (Fintype.card ι - 1) - 1 = 0 from by omega] using htop⟩
    obtain ⟨hpr, hrn, hdoub⟩ := Nat.find_spec hex
    have hmin : ∀ r', p ≤ r' → r' < Nat.find hex →
        A.singularValue (Fintype.card ι - r' - 1) <
          2 * A.singularValue (Fintype.card ι - p) := fun r' hpr' hr'lt ↦ by
      by_contra! hle; exact Nat.find_min hex hr'lt ⟨hpr', hr'lt.trans hrn, hle⟩
    exact Or.inl ⟨htop, Nat.find hex, hpr, hrn, hdoub, hmin,
      symm_spectral_decay_perturbation_bound hA hunit hE hk1 hkn hp1 hpn hk1_pos hk1_lt_k hk1_lt_p
        hkpk1 hpr hrn hsign hwin hdoub hpert1 hpert2⟩
  · exact Or.inr ⟨lt_of_not_ge htop,
      symm_spectral_decay_perturbation_bound_all hA hunit hE hk1 hkn hp1 hpn hk1_pos hk1_lt_k
        hk1_lt_p hkpk1 hsign hwin hpert1 hpert2⟩

end RefinedMainTheorems

end Papers.arxiv_2510_25571
