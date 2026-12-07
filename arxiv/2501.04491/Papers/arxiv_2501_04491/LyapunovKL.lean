module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanan Zhao, Qiaoli Dong, Yufei Zhao,
   Chunlin Wu, "A fast iterative thresholding and support-and-scale shrinking algorithm (fits3)
   for non-lipschitz group sparse optimization (i): the case of least-squares fidelity",
   arXiv:2501.04491v1, https://arxiv.org/abs/2501.04491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Papers.arxiv_2501_04491.Regularizer

import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic

/-!
# Semialgebraicity and Kurdyka–Łojasiewicz Property of Inertial Lyapunov Potentials

This module establishes the semialgebraicity and nonsmooth Kurdyka–Łojasiewicz (`KL`) property of
the inertial Lyapunov functional `ℋ(x, u) = ℰ(x) + (β (1 - ε) / 2) ‖x - u‖₂²` associated with
non-Lipschitz group-sparse least-squares optimization (`FITS³`):

1. **Euclidean coordinate equivalences**: continuous linear equivalences `euclideanCoordEquiv` and
   `prodEuclideanCoordEquiv` identifying `EuclideanSpace ℝ (Fin n)` and
   `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` with `Fin n → ℝ` and `Fin (n + n) → ℝ`.
2. **Semialgebraicity transfer from `ℰ` to `ℋ` and KL corollary**: whenever an objective functional
   `E_fun : EuclideanSpace ℝ (Fin n) → ℝ` is semialgebraic
   (`VariationalAnalysis.IsSemialgebraicEReal` via `euclideanCoordEquiv`), adding the inertial
   quadratic coupling `(β * (1 - ε) / 2) * ‖x - u‖ ^ 2` preserves semialgebraicity on
   `Fin (n + n) → ℝ` and yields `VariationalAnalysis.IsSubdiffKLFun` on both
   `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` and
   `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))`, specializing directly to
   `objective`, `lyapunovH`, and `lyapunovHWithLp`.
3. **Concrete semialgebraicity and KL property of the rational-exponent `ℓ₂`–`ℓ_{p, q}` model**:
   for all rational group norm exponents `p = p_num / p_den` (`1 ≤ p_den ≤ p_num`, and more
   generally any positive rational `p > 0`) and rational regularizer exponents `q = q_num / q_den`
   (`0 < q_num < q_den`, including `p = 1`, `p = 2`, and `q = 1 / 2`), the `ℓ₂`–`ℓ_{p, q}` objective
   `objective G A b α p (fun t ↦ t ^ q)` is semialgebraic and both `lyapunovH` and `lyapunovHWithLp`
   are unconditionally subdifferential KL functions.

## Main declarations

* `Papers.arxiv_2501_04491.euclideanCoordEquiv`,
  `Papers.arxiv_2501_04491.prodEuclideanCoordEquiv`.
* `Papers.arxiv_2501_04491.isSemialgebraicEReal_add_norm_sub_sq`,
  `Papers.arxiv_2501_04491.isSubdiffKLFun_add_norm_sub_sq_of_isSemialgebraicEReal`,
  `Papers.arxiv_2501_04491.isSubdiffKLFun_withLp_add_norm_sub_sq_of_isSemialgebraicEReal`,
  `Papers.arxiv_2501_04491.isSemialgebraicEReal_lyapunovH_of_objective`,
  `Papers.arxiv_2501_04491.isSubdiffKLFun_lyapunovH_of_isSemialgebraicEReal_objective`,
  `Papers.arxiv_2501_04491.isSubdiffKLFun_lyapunovHWithLp_of_semialgebraic_objective`.
* `Papers.arxiv_2501_04491.isSemialgebraicEReal_groupLpNorm_rat`,
  `Papers.arxiv_2501_04491.isSemialgebraicEReal_lpqQuasiNormRpow_rat`,
  `Papers.arxiv_2501_04491.isSemialgebraicEReal_objective_rat_rpow_of_pos`,
  `Papers.arxiv_2501_04491.isSemialgebraicEReal_objective_rat_rpow`,
  `Papers.arxiv_2501_04491.isSemialgebraicEReal_lyapunovH_rat_rpow`,
  `Papers.arxiv_2501_04491.isSubdiffKLFun_lyapunovH_rat_rpow`,
  `Papers.arxiv_2501_04491.isSubdiffKLFun_lyapunovHWithLp_rat_rpow`,
  `Papers.arxiv_2501_04491.isRegularizer_and_isSubdiffKLFun_rat_rpow`.

## Source correspondence

Anchored to `FITS3-group.tex` (`arXiv:2501.04491v1`, submitted
2025-01-08):

* Remark 4 following Theorem 2 (`FITS3-group.tex`, lines 1775–1781, transferring
  semialgebraicity from `ℰ` to the Lyapunov potential `ℋ` in Eq. (17) and deducing the `KL`
  property):
  `isSemialgebraicEReal_add_norm_sub_sq`,
  `isSubdiffKLFun_add_norm_sub_sq_of_isSemialgebraicEReal`,
  `isSubdiffKLFun_withLp_add_norm_sub_sq_of_isSemialgebraicEReal`,
  `isSemialgebraicEReal_lyapunovH_of_objective`,
  `isSubdiffKLFun_lyapunovH_of_isSemialgebraicEReal_objective`,
  `isSubdiffKLFun_lyapunovHWithLp_of_semialgebraic_objective`.
* Eq. (2) (`FITS3-group.tex`, lines 163–165) and Eq. (17) (`FITS3-group.tex`, lines 968–970;
  concrete semialgebraicity and `KL` property of the rational-exponent `ℓ₂`–`ℓ_{p, q}` model and
  its `p ∈ {1, 2}`, `q = 1 / 2` specializations):
  `isSemialgebraicEReal_groupLpNorm_rat`, `isSemialgebraicEReal_lpqQuasiNormRpow_rat`,
  `isSemialgebraicEReal_objective_rat_rpow`, `isSemialgebraicEReal_lyapunovH_rat_rpow`,
  `isSubdiffKLFun_lyapunovH_rat_rpow`, `isSubdiffKLFun_lyapunovHWithLp_rat_rpow`,
  `isRegularizer_and_isSubdiffKLFun_rat_rpow`,
  `isSubdiffKLFun_lyapunovH_one_rpow_half`, `isSubdiffKLFun_lyapunovHWithLp_one_rpow_half`,
  `isSubdiffKLFun_lyapunovH_two_rpow_half`, `isSubdiffKLFun_lyapunovHWithLp_two_rpow_half`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MvPolynomial Set
open scoped Matrix

namespace Papers.arxiv_2501_04491

/-! ### Coordinate Equivalences for Euclidean Spaces -/

section CoordinateEquiv

/-- Canonical continuous linear equivalence identifying `(Fin n → ℝ)` with
`EuclideanSpace ℝ (Fin n)`. -/
def euclideanCoordEquiv (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm

/-- Definitional unfolding of `euclideanCoordEquiv`. -/
theorem euclideanCoordEquiv_def (n : ℕ) :
    euclideanCoordEquiv n = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm := by rfl

/-- Coordinate evaluation of `euclideanCoordEquiv`. -/
@[simp, grind =]
theorem euclideanCoordEquiv_apply {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    euclideanCoordEquiv n v j = v j := by rfl

/-- Coordinate evaluation of `(euclideanCoordEquiv n).symm`. -/
@[simp, grind =]
theorem euclideanCoordEquiv_symm_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (euclideanCoordEquiv n).symm x j = x j := by rfl

/-- Continuous linear equivalence splitting `(Fin (n + n) → ℝ)` into left and right coordinates in
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
def prodEuclideanCoordEquiv (n : ℕ) :
    (Fin (n + n) → ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toLinearEquiv :=
    { toFun := fun z ↦
        (euclideanCoordEquiv n (fun j ↦ z (Fin.castAdd n j)),
         euclideanCoordEquiv n (fun j ↦ z (Fin.natAdd n j)))
      map_add' := fun _ _ ↦ by ext j <;> rfl
      map_smul' := fun _ _ ↦ by ext j <;> rfl
      invFun := fun p ↦
        Fin.append ((euclideanCoordEquiv n).symm p.1) ((euclideanCoordEquiv n).symm p.2)
      left_inv := fun z ↦ by
        ext k
        exact Fin.addCases (fun _ ↦ Fin.append_left ..) (fun _ ↦ Fin.append_right ..) k
      right_inv := fun p ↦ by
        ext j
        · exact Fin.append_left _ _ j
        · exact Fin.append_right _ _ j }
  continuous_toFun :=
    ((euclideanCoordEquiv n).continuous.comp
      (continuous_pi fun j ↦ continuous_apply (Fin.castAdd n j))).prodMk
    ((euclideanCoordEquiv n).continuous.comp
      (continuous_pi fun j ↦ continuous_apply (Fin.natAdd n j)))
  continuous_invFun := continuous_pi fun k ↦
    Fin.addCases
      (fun j ↦ by
        simpa only [Fin.append_left, Function.comp_def] using
          (continuous_apply j).comp ((euclideanCoordEquiv n).symm.continuous.comp continuous_fst))
      (fun j ↦ by
        simpa only [Fin.append_right, Function.comp_def] using
          (continuous_apply j).comp ((euclideanCoordEquiv n).symm.continuous.comp continuous_snd))
      k

/-- Definitional characterization of `prodEuclideanCoordEquiv` on coordinates. -/
theorem prodEuclideanCoordEquiv_def (n : ℕ) (z : Fin (n + n) → ℝ) :
    prodEuclideanCoordEquiv n z =
      (euclideanCoordEquiv n (fun j ↦ z (Fin.castAdd n j)),
       euclideanCoordEquiv n (fun j ↦ z (Fin.natAdd n j))) := by rfl

/-- Evaluation formula for `prodEuclideanCoordEquiv`. -/
@[simp, grind =]
theorem prodEuclideanCoordEquiv_apply {n : ℕ} (z : Fin (n + n) → ℝ) :
    prodEuclideanCoordEquiv n z =
      (euclideanCoordEquiv n (fun j ↦ z (Fin.castAdd n j)),
       euclideanCoordEquiv n (fun j ↦ z (Fin.natAdd n j))) := by rfl

/-- Definitional unfolding of `(prodEuclideanCoordEquiv n).symm`. -/
theorem prodEuclideanCoordEquiv_symm_def {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (prodEuclideanCoordEquiv n).symm p =
      Fin.append ((euclideanCoordEquiv n).symm p.1) ((euclideanCoordEquiv n).symm p.2) := by rfl

/-- Left-block evaluation of `(prodEuclideanCoordEquiv n).symm`. -/
@[simp, grind =]
theorem prodEuclideanCoordEquiv_symm_castAdd {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (prodEuclideanCoordEquiv n).symm p (Fin.castAdd n j) = p.1 j :=
  Fin.append_left _ _ j

/-- Right-block evaluation of `(prodEuclideanCoordEquiv n).symm`. -/
theorem prodEuclideanCoordEquiv_symm_natAdd {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (prodEuclideanCoordEquiv n).symm p (Fin.natAdd n j) = p.2 j :=
  Fin.append_right _ _ j

end CoordinateEquiv

/-! ### Semialgebraicity Transfer and KL Property of Inertial Lyapunov Potentials -/

section LyapunovSemialgebraicTransfer

/-- Adding the inertial quadratic coupling `(β * (1 - ε) / 2) * ‖x - u‖ ^ 2` to any semialgebraic
functional `E_fun : EuclideanSpace ℝ (Fin n) → ℝ` yields a semialgebraic functional on
`Fin (n + n) → ℝ` via `prodEuclideanCoordEquiv n`. -/
theorem isSemialgebraicEReal_add_norm_sub_sq {n : ℕ}
    {E_fun : EuclideanSpace ℝ (Fin n) → ℝ}
    (hE : VariationalAnalysis.IsSemialgebraicEReal
      (fun v : Fin n → ℝ ↦ (E_fun (euclideanCoordEquiv n v) : EReal)))
    (β ε : ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal (fun z : Fin (n + n) → ℝ ↦
      ((E_fun (prodEuclideanCoordEquiv n z).1 +
        (β * (1 - ε) / 2) *
          ‖(prodEuclideanCoordEquiv n z).1 - (prodEuclideanCoordEquiv n z).2‖ ^ 2 : ℝ) :
        EReal)) := by
  have h1 : VariationalAnalysis.IsSemialgebraicEReal (fun z : Fin (n + n) → ℝ ↦
      (E_fun (prodEuclideanCoordEquiv n z).1 : EReal)) :=
    VariationalAnalysis.isSemialgebraicEReal_preimage_coord hE (Fin.castAdd n)
  let P : MvPolynomial (Fin (n + n)) ℝ :=
    C (β * (1 - ε) / 2) * ∑ j : Fin n, (X (Fin.castAdd n j) - X (Fin.natAdd n j)) ^ 2
  have h2 : VariationalAnalysis.IsSemialgebraicEReal (fun z : Fin (n + n) → ℝ ↦
      (((β * (1 - ε) / 2) *
        ‖(prodEuclideanCoordEquiv n z).1 - (prodEuclideanCoordEquiv n z).2‖ ^ 2 : ℝ) : EReal)) := by
    convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P using 1
    ext z
    rw [EReal.coe_eq_coe_iff, EuclideanSpace.real_norm_sq_eq]
    simp [P]
  convert VariationalAnalysis.isSemialgebraicEReal_add h1 h2 using 1
  ext z
  exact EReal.coe_add _ _

/-- For any semialgebraic functional `E_fun : EuclideanSpace ℝ (Fin n) → ℝ` and any parameters
`β ε : ℝ`, the inertial Lyapunov potential `(x, u) ↦ E_fun x + (β * (1 - ε) / 2) * ‖x - u‖ ^ 2`
is a subdifferential Kurdyka–Łojasiewicz function on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
theorem isSubdiffKLFun_add_norm_sub_sq_of_isSemialgebraicEReal {n : ℕ}
    {E_fun : EuclideanSpace ℝ (Fin n) → ℝ}
    (hE : VariationalAnalysis.IsSemialgebraicEReal
      (fun v : Fin n → ℝ ↦ (E_fun (euclideanCoordEquiv n v) : EReal)))
    (β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ((E_fun p_xu.1 + (β * (1 - ε) / 2) * ‖p_xu.1 - p_xu.2‖ ^ 2 : ℝ) : EReal)) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp (prodEuclideanCoordEquiv n)
    (isSemialgebraicEReal_add_norm_sub_sq hE β ε)

/-- For any semialgebraic functional `E_fun : EuclideanSpace ℝ (Fin n) → ℝ` and any parameters
`β ε : ℝ`, the `L²`-product inertial Lyapunov potential on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` is a subdifferential
Kurdyka–Łojasiewicz function. -/
theorem isSubdiffKLFun_withLp_add_norm_sub_sq_of_isSemialgebraicEReal {n : ℕ}
    {E_fun : EuclideanSpace ℝ (Fin n) → ℝ}
    (hE : VariationalAnalysis.IsSemialgebraicEReal
      (fun v : Fin n → ℝ ↦ (E_fun (euclideanCoordEquiv n v) : EReal)))
    (β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ((E_fun (WithLp.ofLp p_xu).1 +
          (β * (1 - ε) / 2) * ‖(WithLp.ofLp p_xu).1 - (WithLp.ofLp p_xu).2‖ ^ 2 : ℝ) :
          EReal)) :=
  (VariationalAnalysis.isSubdiffKLFun_comp_continuousLinearEquiv
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))).2
    (isSubdiffKLFun_add_norm_sub_sq_of_isSemialgebraicEReal hE β ε)

/-- Semialgebraicity transfer from `objective G A b α p ψ` to `lyapunovH G A b α p ψ β ε` via
`prodEuclideanCoordEquiv n`. -/
theorem isSemialgebraicEReal_lyapunovH_of_objective {m n r : ℕ}
    {G : GroupPartition n r} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {α p : ℝ} {ψ : ℝ → ℝ}
    (hE : VariationalAnalysis.IsSemialgebraicEReal
      (fun v : Fin n → ℝ ↦ (objective G A b α p ψ (euclideanCoordEquiv n v) : EReal)))
    (β ε : ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal (fun z : Fin (n + n) → ℝ ↦
      (lyapunovH G A b α p ψ β ε (prodEuclideanCoordEquiv n z) : EReal)) := by
  simpa only [lyapunovH_def] using isSemialgebraicEReal_add_norm_sub_sq hE β ε

/-- If `objective G A b α p ψ` is semialgebraic via `euclideanCoordEquiv n`, then
`lyapunovH G A b α p ψ β ε` is a subdifferential Kurdyka–Łojasiewicz function on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
theorem isSubdiffKLFun_lyapunovH_of_isSemialgebraicEReal_objective {m n r : ℕ}
    {G : GroupPartition n r} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {α p : ℝ} {ψ : ℝ → ℝ}
    (hE : VariationalAnalysis.IsSemialgebraicEReal
      (fun v : Fin n → ℝ ↦ (objective G A b α p ψ (euclideanCoordEquiv n v) : EReal)))
    (β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (lyapunovH G A b α p ψ β ε p_xu : EReal)) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp (prodEuclideanCoordEquiv n)
    (isSemialgebraicEReal_lyapunovH_of_objective hE β ε)

/-- If `objective G A b α p ψ` is semialgebraic via `euclideanCoordEquiv n`, then
`lyapunovHWithLp G A b α p ψ β ε` is a subdifferential Kurdyka–Łojasiewicz function on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))`. -/
theorem isSubdiffKLFun_lyapunovHWithLp_of_semialgebraic_objective {m n r : ℕ}
    {G : GroupPartition n r} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {α p : ℝ} {ψ : ℝ → ℝ}
    (hE : VariationalAnalysis.IsSemialgebraicEReal
      (fun v : Fin n → ℝ ↦ (objective G A b α p ψ (euclideanCoordEquiv n v) : EReal)))
    (β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        (lyapunovHWithLp G A b α p ψ β ε p_xu : EReal)) := by
  simp_rw [lyapunovHWithLp_def]
  exact (VariationalAnalysis.isSubdiffKLFun_comp_continuousLinearEquiv
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))).2
    (isSubdiffKLFun_lyapunovH_of_isSemialgebraicEReal_objective hE β ε)

end LyapunovSemialgebraicTransfer

/-! ### Concrete Semialgebraicity and KL Property of the Rational-Exponent `ℓ₂`–`ℓ_{p, q}` Model -/

section RationalLpqModelKL

open Real.OMinimalStructure

private lemma isSemialgebraicEReal_coe_of_isDefinableFun {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ f) :
    VariationalAnalysis.IsSemialgebraicEReal (fun v : Fin n → ℝ ↦ (f v : EReal)) := by
  rw [VariationalAnalysis.isSemialgebraicEReal_iff]
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  rw [isDefinableFun_iff, isDefinable_iff,
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff] at hf
  convert hf using 1
  ext z
  simp [eq_comm]

private lemma isDefinableFun_finset_sum {D : Real.OMinimalStructure} {ι : Type*} {n : ℕ}
    (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ i ∈ s, D.IsDefinableFun Set.univ (f i)) :
    D.IsDefinableFun Set.univ (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using IsDefinableFun.const (IsDefinable.univ D n) 0
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun v _ ↦ by
        simp [Finset.sum_insert ha]

private lemma isDefinableFun_rpow_nat_div_Ici (D : Real.OMinimalStructure) (k d : ℕ)
    (hd : 0 < d) :
    D.IsDefinableFun {u : Fin 1 → ℝ | 0 ≤ u 0} (fun u ↦ (u 0) ^ ((k : ℝ) / (d : ℝ))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine (((IsDefinable.const_le_coord D 0 (0 : Fin 2)).inter
    (IsDefinable.const_le_coord D 0 (1 : Fin 2))).inter
    (IsDefinable.poly_zero D (X 1 ^ d - X 0 ^ k))).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, map_sub, map_pow, eval_X, sub_eq_zero, Fin.init,
    Fin.castSucc_zero, show (Fin.last 1 : Fin 2) = 1 from rfl]
  refine ⟨fun ⟨⟨hz0, hz1⟩, hpow⟩ ↦ ⟨hz0, ?_⟩, fun ⟨hz0, hzeq⟩ ↦
    ⟨⟨hz0, hzeq.symm ▸ Real.rpow_nonneg hz0 _⟩, by
      rw [hzeq, ← Real.rpow_natCast, ← Real.rpow_mul hz0, div_mul_cancel₀ _ hd'.ne',
        Real.rpow_natCast]⟩⟩
  have h1 : (z 1 ^ (d : ℝ)) ^ (d : ℝ)⁻¹ = (z 0 ^ (k : ℝ)) ^ (d : ℝ)⁻¹ :=
    congrArg (· ^ (d : ℝ)⁻¹) (by simpa only [Real.rpow_natCast] using hpow)
  rwa [← Real.rpow_mul hz1, ← Real.rpow_mul hz0, mul_inv_cancel₀ hd'.ne',
    Real.rpow_one, ← div_eq_mul_inv] at h1

private lemma isDefinableFun_comp_rpow_nat_div {D : Real.OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun Set.univ f) (hnn : ∀ v, 0 ≤ f v)
    (k : ℕ) {d : ℕ} (hd : 0 < d) :
    D.IsDefinableFun Set.univ (fun v ↦ (f v) ^ ((k : ℝ) / (d : ℝ))) :=
  (isDefinableFun_rpow_nat_div_Ici D k d hd).comp_map (f := fun v ↦ ![f v])
    ⟨IsDefinable.univ D n, fun i ↦ by fin_cases i; exact hf⟩
    (fun v _ ↦ hnn v)

private lemma isDefinableFun_leastSquares {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun v : Fin n → ℝ ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin (euclideanCoordEquiv n v) - b‖ ^ 2) := by
  let D := Real.semialgebraicOMinimalStructure
  have hU : D.IsDefinable (Set.univ : Set (Fin n → ℝ)) := IsDefinable.univ D n
  have hrow : ∀ i : Fin m, D.IsDefinableFun Set.univ
      (fun v : Fin n → ℝ ↦ (∑ j : Fin n, A i j * v j - b i) ^ 2) := fun i ↦ by
    have hlin : D.IsDefinableFun Set.univ (fun v : Fin n → ℝ ↦ ∑ j : Fin n, A i j * v j - b i) :=
      (isDefinableFun_finset_sum Finset.univ fun j _ ↦
        (IsDefinableFun.const hU (A i j)).mul (IsDefinableFun.proj hU j)).sub
        (IsDefinableFun.const hU (b i))
    exact (hlin.mul hlin).congr fun _ _ ↦ (sq _).symm
  refine ((IsDefinableFun.const hU (1 / 2 : ℝ)).mul
    (isDefinableFun_finset_sum Finset.univ fun i _ ↦ hrow i)).congr fun v _ ↦ ?_
  dsimp only
  rw [EuclideanSpace.real_norm_sq_eq]
  congr 1

private lemma isDefinableFun_groupLpNorm_rat {n r : ℕ} (G : GroupPartition n r)
    {p_num p_den : ℕ} (hp_num : 0 < p_num) (hp_den : 0 < p_den) (i : Fin r) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun v : Fin n → ℝ ↦
        groupLpNorm G ((p_num : ℝ) / (p_den : ℝ)) (euclideanCoordEquiv n v) i) := by
  let D := Real.semialgebraicOMinimalStructure
  have hU : D.IsDefinable (Set.univ : Set (Fin n → ℝ)) := IsDefinable.univ D n
  have hterm : ∀ j : Fin n, D.IsDefinableFun Set.univ
      (fun v : Fin n → ℝ ↦ |v j| ^ ((p_num : ℝ) / (p_den : ℝ))) := fun j ↦
    isDefinableFun_comp_rpow_nat_div (IsDefinableFun.proj hU j).abs (fun v ↦ abs_nonneg (v j))
      p_num hp_den
  have hsum : D.IsDefinableFun Set.univ
      (fun v : Fin n → ℝ ↦ ∑ j ∈ G.group i, |v j| ^ ((p_num : ℝ) / (p_den : ℝ))) :=
    isDefinableFun_finset_sum (G.group i) fun j _ ↦ hterm j
  have hsum_nn : ∀ v : Fin n → ℝ,
      0 ≤ ∑ j ∈ G.group i, |v j| ^ ((p_num : ℝ) / (p_den : ℝ)) := fun v ↦
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (v j)) _
  refine (isDefinableFun_comp_rpow_nat_div hsum hsum_nn p_den hp_num).congr fun v _ ↦ ?_
  dsimp only
  rw [groupLpNorm_def, lpNorm_def, one_div_div]
  congr 1
  simp only [euclideanCoordEquiv_apply]
  exact (Finset.sum_coe_sort (G.group i)
    (fun j ↦ |v j| ^ ((p_num : ℝ) / (p_den : ℝ)))).symm

private lemma isDefinableFun_lpqQuasiNormRpow_rat {n r : ℕ} (G : GroupPartition n r)
    {p_num p_den : ℕ} (hp_num : 0 < p_num) (hp_den : 0 < p_den)
    (q_num : ℕ) {q_den : ℕ} (hq_den : 0 < q_den) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun v : Fin n → ℝ ↦
        lpqQuasiNormRpow G ((p_num : ℝ) / (p_den : ℝ)) ((q_num : ℝ) / (q_den : ℝ))
          (euclideanCoordEquiv n v)) := by
  refine (isDefinableFun_finset_sum Finset.univ fun i _ ↦
    isDefinableFun_comp_rpow_nat_div (isDefinableFun_groupLpNorm_rat G hp_num hp_den i)
      (fun v ↦ groupLpNorm_nonneg G _ (euclideanCoordEquiv n v) i) q_num hq_den).congr
      fun v _ ↦ (lpqQuasiNormRpow_def G _ _ _).symm

/-- Semialgebraicity of each rational-exponent group (quasi-)norm
`v ↦ groupLpNorm G (p_num / p_den) (euclideanCoordEquiv n v) i` for `0 < p_num` and `0 < p_den`. -/
theorem isSemialgebraicEReal_groupLpNorm_rat {n r : ℕ} (G : GroupPartition n r)
    {p_num p_den : ℕ} (hp_num : 0 < p_num) (hp_den : 0 < p_den) (i : Fin r) :
    VariationalAnalysis.IsSemialgebraicEReal (fun v : Fin n → ℝ ↦
      (groupLpNorm G ((p_num : ℝ) / (p_den : ℝ)) (euclideanCoordEquiv n v) i : EReal)) :=
  isSemialgebraicEReal_coe_of_isDefinableFun (isDefinableFun_groupLpNorm_rat G hp_num hp_den i)

/-- Semialgebraicity of the rational-exponent `ℓ_{p, q}` group regularizer
`v ↦ lpqQuasiNormRpow G (p_num / p_den) (q_num / q_den) (euclideanCoordEquiv n v)` for
`0 < p_num`, `0 < p_den`, and `0 < q_den`. -/
theorem isSemialgebraicEReal_lpqQuasiNormRpow_rat {n r : ℕ} (G : GroupPartition n r)
    {p_num p_den : ℕ} (hp_num : 0 < p_num) (hp_den : 0 < p_den)
    (q_num : ℕ) {q_den : ℕ} (hq_den : 0 < q_den) :
    VariationalAnalysis.IsSemialgebraicEReal (fun v : Fin n → ℝ ↦
      (lpqQuasiNormRpow G ((p_num : ℝ) / (p_den : ℝ)) ((q_num : ℝ) / (q_den : ℝ))
        (euclideanCoordEquiv n v) : EReal)) :=
  isSemialgebraicEReal_coe_of_isDefinableFun
    (isDefinableFun_lpqQuasiNormRpow_rat G hp_num hp_den q_num hq_den)

/-- Semialgebraicity of `objective G A b α (p_num / p_den) (fun t ↦ t ^ (q_num / q_den))` for any
positive rational group exponent `p = p_num / p_den` (`0 < p_num`, `0 < p_den`) and nonnegative
rational regularizer exponent `q = q_num / q_den` (`0 < q_den`). -/
theorem isSemialgebraicEReal_objective_rat_rpow_of_pos {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p_num p_den : ℕ} (hp_num : 0 < p_num) (hp_den : 0 < p_den)
    (q_num : ℕ) {q_den : ℕ} (hq_den : 0 < q_den) :
    VariationalAnalysis.IsSemialgebraicEReal (fun v : Fin n → ℝ ↦
      (objective G A b α ((p_num : ℝ) / (p_den : ℝ))
        (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) (euclideanCoordEquiv n v) : EReal)) := by
  let D := Real.semialgebraicOMinimalStructure
  refine isSemialgebraicEReal_coe_of_isDefinableFun ?_
  refine ((isDefinableFun_leastSquares A b).add
    ((IsDefinableFun.const (IsDefinable.univ D n) α).mul
      (isDefinableFun_lpqQuasiNormRpow_rat G hp_num hp_den q_num hq_den))).congr fun v _ ↦ ?_
  exact (objective_rpow_eq G A b α _ _ _).symm

/-- Semialgebraicity of the `ℓ₂`–`ℓ_{p, q}` objective
`objective G A b α (p_num / p_den) (fun t ↦ t ^ (q_num / q_den))` for any rational group norm
exponent `p = p_num / p_den` with `1 ≤ p_den ≤ p_num` (`1 ≤ p`) and any rational regularizer
exponent `q = q_num / q_den` with `0 < q_num < q_den` (`0 < q < 1`). -/
theorem isSemialgebraicEReal_objective_rat_rpow {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p_num p_den q_num q_den : ℕ}
    (hp_den : 1 ≤ p_den) (hp_le : p_den ≤ p_num)
    (hq_pos : 0 < q_num) (hq_lt : q_num < q_den) :
    VariationalAnalysis.IsSemialgebraicEReal (fun v : Fin n → ℝ ↦
      (objective G A b α ((p_num : ℝ) / (p_den : ℝ))
        (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) (euclideanCoordEquiv n v) : EReal)) :=
  isSemialgebraicEReal_objective_rat_rpow_of_pos G A b α
    (Nat.lt_of_lt_of_le hp_den hp_le) hp_den q_num (Nat.lt_trans hq_pos hq_lt)

/-- Semialgebraicity of the inertial Lyapunov potential
`lyapunovH G A b α (p_num / p_den) (fun t ↦ t ^ (q_num / q_den)) β ε` for any rational exponents
`1 ≤ p_den ≤ p_num` and `0 < q_num < q_den`. -/
theorem isSemialgebraicEReal_lyapunovH_rat_rpow {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p_num p_den q_num q_den : ℕ}
    (hp_den : 1 ≤ p_den) (hp_le : p_den ≤ p_num)
    (hq_pos : 0 < q_num) (hq_lt : q_num < q_den)
    (β ε : ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal (fun z : Fin (n + n) → ℝ ↦
      (lyapunovH G A b α ((p_num : ℝ) / (p_den : ℝ))
        (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) β ε (prodEuclideanCoordEquiv n z) : EReal)) :=
  isSemialgebraicEReal_lyapunovH_of_objective
    (isSemialgebraicEReal_objective_rat_rpow G A b α hp_den hp_le hq_pos hq_lt) β ε

/-- Unconditional subdifferential Kurdyka–Łojasiewicz property of
`lyapunovH G A b α (p_num / p_den) (fun t ↦ t ^ (q_num / q_den)) β ε` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` for all rational exponents
`1 ≤ p_den ≤ p_num` and `0 < q_num < q_den`. -/
theorem isSubdiffKLFun_lyapunovH_rat_rpow {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p_num p_den q_num q_den : ℕ}
    (hp_den : 1 ≤ p_den) (hp_le : p_den ≤ p_num)
    (hq_pos : 0 < q_num) (hq_lt : q_num < q_den)
    (β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (lyapunovH G A b α ((p_num : ℝ) / (p_den : ℝ))
          (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) β ε p_xu : EReal)) :=
  isSubdiffKLFun_lyapunovH_of_isSemialgebraicEReal_objective
    (isSemialgebraicEReal_objective_rat_rpow G A b α hp_den hp_le hq_pos hq_lt) β ε

/-- Unconditional subdifferential Kurdyka–Łojasiewicz property of
`lyapunovHWithLp G A b α (p_num / p_den) (fun t ↦ t ^ (q_num / q_den)) β ε` on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` for all rational exponents
`1 ≤ p_den ≤ p_num` and `0 < q_num < q_den`. -/
theorem isSubdiffKLFun_lyapunovHWithLp_rat_rpow {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p_num p_den q_num q_den : ℕ}
    (hp_den : 1 ≤ p_den) (hp_le : p_den ≤ p_num)
    (hq_pos : 0 < q_num) (hq_lt : q_num < q_den)
    (β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        (lyapunovHWithLp G A b α ((p_num : ℝ) / (p_den : ℝ))
          (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) β ε p_xu : EReal)) :=
  isSubdiffKLFun_lyapunovHWithLp_of_semialgebraic_objective
    (isSemialgebraicEReal_objective_rat_rpow G A b α hp_den hp_le hq_pos hq_lt) β ε

/-- Joint model verification for the rational-exponent `ℓ₂`–`ℓ_{p, q}` problem: whenever
`1 ≤ p_den ≤ p_num` and `0 < q_num < q_den`, `p = p_num / p_den ≥ 1`, `q = q_num / q_den ∈ (0, 1)`,
`t ↦ t ^ q` satisfies `IsRegularizer`, `objective` is semialgebraic, and both `lyapunovH` and
`lyapunovHWithLp` are subdifferential Kurdyka–Łojasiewicz functions. -/
theorem isRegularizer_and_isSubdiffKLFun_rat_rpow {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {p_num p_den q_num q_den : ℕ}
    (hp_den : 1 ≤ p_den) (hp_le : p_den ≤ p_num)
    (hq_pos : 0 < q_num) (hq_lt : q_num < q_den)
    (β ε : ℝ) :
    1 ≤ (p_num : ℝ) / (p_den : ℝ) ∧
      (q_num : ℝ) / (q_den : ℝ) ∈ Set.Ioo 0 1 ∧
      IsRegularizer (fun t : ℝ ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) ∧
      VariationalAnalysis.IsSemialgebraicEReal (fun v : Fin n → ℝ ↦
        (objective G A b α ((p_num : ℝ) / (p_den : ℝ))
          (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) (euclideanCoordEquiv n v) : EReal)) ∧
      VariationalAnalysis.IsSubdiffKLFun
        (fun p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (lyapunovH G A b α ((p_num : ℝ) / (p_den : ℝ))
            (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) β ε p_xu : EReal)) ∧
      VariationalAnalysis.IsSubdiffKLFun
        (fun p_xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          (lyapunovHWithLp G A b α ((p_num : ℝ) / (p_den : ℝ))
            (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) β ε p_xu : EReal)) := by
  have hp_den_pos : (0 : ℝ) < p_den := by exact_mod_cast hp_den
  have hq_den_pos : (0 : ℝ) < q_den := by exact_mod_cast Nat.lt_trans hq_pos hq_lt
  have hp1 : 1 ≤ (p_num : ℝ) / (p_den : ℝ) :=
    (one_le_div hp_den_pos).2 (by exact_mod_cast hp_le)
  have hq0 : 0 < (q_num : ℝ) / (q_den : ℝ) :=
    div_pos (by exact_mod_cast hq_pos) hq_den_pos
  have hq1 : (q_num : ℝ) / (q_den : ℝ) < 1 :=
    (div_lt_one hq_den_pos).2 (by exact_mod_cast hq_lt)
  exact ⟨hp1, ⟨hq0, hq1⟩, isRegularizer_rpow hq0 hq1,
    isSemialgebraicEReal_objective_rat_rpow G A b α hp_den hp_le hq_pos hq_lt,
    isSubdiffKLFun_lyapunovH_rat_rpow G A b α hp_den hp_le hq_pos hq_lt β ε,
    isSubdiffKLFun_lyapunovHWithLp_rat_rpow G A b α hp_den hp_le hq_pos hq_lt β ε⟩

/-- Semialgebraicity of the `ℓ₂`–`ℓ_{1, q}` objective `objective G A b α 1 (fun t ↦ t ^ q)` for
any rational exponent `q = q_num / q_den` with `0 < q_num < q_den`. -/
theorem isSemialgebraicEReal_objective_one_rat_rpow {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {q_num q_den : ℕ} (hq_pos : 0 < q_num) (hq_lt : q_num < q_den) :
    VariationalAnalysis.IsSemialgebraicEReal (fun v : Fin n → ℝ ↦
      (objective G A b α 1 (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ)))
        (euclideanCoordEquiv n v) : EReal)) := by
  simpa using isSemialgebraicEReal_objective_rat_rpow G A b α
    (le_refl 1) (le_refl 1) hq_pos hq_lt

/-- Subdifferential Kurdyka–Łojasiewicz property of `lyapunovH G A b α 1 (fun t ↦ t ^ q) β ε` for
any rational exponent `q = q_num / q_den` with `0 < q_num < q_den`. -/
theorem isSubdiffKLFun_lyapunovH_one_rat_rpow {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {q_num q_den : ℕ} (hq_pos : 0 < q_num) (hq_lt : q_num < q_den)
    (β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (lyapunovH G A b α 1 (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) β ε p_xu : EReal)) :=
  isSubdiffKLFun_lyapunovH_of_isSemialgebraicEReal_objective
    (isSemialgebraicEReal_objective_one_rat_rpow G A b α hq_pos hq_lt) β ε

/-- Subdifferential Kurdyka–Łojasiewicz property of `lyapunovHWithLp G A b α 1 (fun t ↦ t ^ q) β ε`
for any rational exponent `q = q_num / q_den` with `0 < q_num < q_den`. -/
theorem isSubdiffKLFun_lyapunovHWithLp_one_rat_rpow {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {q_num q_den : ℕ} (hq_pos : 0 < q_num) (hq_lt : q_num < q_den)
    (β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        (lyapunovHWithLp G A b α 1 (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) β ε p_xu : EReal)) :=
  isSubdiffKLFun_lyapunovHWithLp_of_semialgebraic_objective
    (isSemialgebraicEReal_objective_one_rat_rpow G A b α hq_pos hq_lt) β ε

/-- Semialgebraicity of the `ℓ₂`–`ℓ_{2, q}` objective `objective G A b α 2 (fun t ↦ t ^ q)` for
any rational exponent `q = q_num / q_den` with `0 < q_num < q_den`. -/
theorem isSemialgebraicEReal_objective_two_rat_rpow {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {q_num q_den : ℕ} (hq_pos : 0 < q_num) (hq_lt : q_num < q_den) :
    VariationalAnalysis.IsSemialgebraicEReal (fun v : Fin n → ℝ ↦
      (objective G A b α 2 (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ)))
        (euclideanCoordEquiv n v) : EReal)) := by
  simpa using isSemialgebraicEReal_objective_rat_rpow G A b α
    (p_num := 2) (p_den := 1) (le_refl 1) (by omega) hq_pos hq_lt

/-- Subdifferential Kurdyka–Łojasiewicz property of `lyapunovH G A b α 2 (fun t ↦ t ^ q) β ε` for
any rational exponent `q = q_num / q_den` with `0 < q_num < q_den`. -/
theorem isSubdiffKLFun_lyapunovH_two_rat_rpow {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {q_num q_den : ℕ} (hq_pos : 0 < q_num) (hq_lt : q_num < q_den)
    (β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (lyapunovH G A b α 2 (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) β ε p_xu : EReal)) :=
  isSubdiffKLFun_lyapunovH_of_isSemialgebraicEReal_objective
    (isSemialgebraicEReal_objective_two_rat_rpow G A b α hq_pos hq_lt) β ε

/-- Subdifferential Kurdyka–Łojasiewicz property of `lyapunovHWithLp G A b α 2 (fun t ↦ t ^ q) β ε`
for any rational exponent `q = q_num / q_den` with `0 < q_num < q_den`. -/
theorem isSubdiffKLFun_lyapunovHWithLp_two_rat_rpow {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    {q_num q_den : ℕ} (hq_pos : 0 < q_num) (hq_lt : q_num < q_den)
    (β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        (lyapunovHWithLp G A b α 2 (fun t ↦ t ^ ((q_num : ℝ) / (q_den : ℝ))) β ε p_xu : EReal)) :=
  isSubdiffKLFun_lyapunovHWithLp_of_semialgebraic_objective
    (isSemialgebraicEReal_objective_two_rat_rpow G A b α hq_pos hq_lt) β ε

/-- Unconditional subdifferential Kurdyka–Łojasiewicz property of the `ℓ₂`–`ℓ_{1, 1/2}` Lyapunov
potential `lyapunovH G A b α 1 (fun t ↦ t ^ (1 / 2 : ℝ)) β ε`. -/
theorem isSubdiffKLFun_lyapunovH_one_rpow_half {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (lyapunovH G A b α 1 (fun t ↦ t ^ (1 / 2 : ℝ)) β ε p_xu : EReal)) := by
  simpa using isSubdiffKLFun_lyapunovH_one_rat_rpow G A b α
    (q_num := 1) (q_den := 2) Nat.zero_lt_one (by omega) β ε

/-- Unconditional subdifferential Kurdyka–Łojasiewicz property of the `ℓ₂`–`ℓ_{1, 1/2}` Hilbert
product Lyapunov potential `lyapunovHWithLp G A b α 1 (fun t ↦ t ^ (1 / 2 : ℝ)) β ε`. -/
theorem isSubdiffKLFun_lyapunovHWithLp_one_rpow_half {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        (lyapunovHWithLp G A b α 1 (fun t ↦ t ^ (1 / 2 : ℝ)) β ε p_xu : EReal)) := by
  simpa using isSubdiffKLFun_lyapunovHWithLp_one_rat_rpow G A b α
    (q_num := 1) (q_den := 2) Nat.zero_lt_one (by omega) β ε

/-- Unconditional subdifferential Kurdyka–Łojasiewicz property of the `ℓ₂`–`ℓ_{2, 1/2}` Lyapunov
potential `lyapunovH G A b α 2 (fun t ↦ t ^ (1 / 2 : ℝ)) β ε`. -/
theorem isSubdiffKLFun_lyapunovH_two_rpow_half {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (lyapunovH G A b α 2 (fun t ↦ t ^ (1 / 2 : ℝ)) β ε p_xu : EReal)) := by
  simpa using isSubdiffKLFun_lyapunovH_two_rat_rpow G A b α
    (q_num := 1) (q_den := 2) Nat.zero_lt_one (by omega) β ε

/-- Unconditional subdifferential Kurdyka–Łojasiewicz property of the `ℓ₂`–`ℓ_{2, 1/2}` Hilbert
product Lyapunov potential `lyapunovHWithLp G A b α 2 (fun t ↦ t ^ (1 / 2 : ℝ)) β ε`. -/
theorem isSubdiffKLFun_lyapunovHWithLp_two_rpow_half {m n r : ℕ}
    (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α β ε : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun p_xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        (lyapunovHWithLp G A b α 2 (fun t ↦ t ^ (1 / 2 : ℝ)) β ε p_xu : EReal)) := by
  simpa using isSubdiffKLFun_lyapunovHWithLp_two_rat_rpow G A b α
    (q_num := 1) (q_den := 2) Nat.zero_lt_one (by omega) β ε

end RationalLpqModelKL

end Papers.arxiv_2501_04491
