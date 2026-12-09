module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization; shared prerequisite from arXiv:2310.14266
   imported by arxiv:2509.22373) from: Daizhan Cheng, Zhengping Ji, "On Universal Eigenvalues
   and Eigenvectors of Hypermatrices", arXiv:2310.14266, https://arxiv.org/abs/2310.14266v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding
public import PaperLib.LinearAlgebra.TensorProduct.Rank

/-!
# Kronecker Vector/Matrix Decomposability, Head Index, MDA, and Shuffle Permutation

Vector- and matrix-form Kronecker decomposability, projective and span uniqueness, extended (`ℕ∞`)
and finite (`ℕ`) Kronecker ranks bridged directly to `Matrix.eCPRank` / `Matrix.cpRank` (valid for
all `d : ℕ`, including `d = 0`), proof-carrying head indices and values, exact MDA projectors and
the monic decomposition algorithm, and the matrix-form shuffle permutation inside
`namespace Matrix`.

## Main declarations
* Vector decomposability & rank: `IsKroneckerDecomposableVec`, `eKroneckerVecRank`,
  `kroneckerVecRank`, `iteratedSemiTensorVec_eq_iff_segreScaleEquiv`,
  `exists_domain_scale_of_iteratedSemiTensorVec_eq`, `span_range_eq_of_iteratedSemiTensorVec_eq`.
* Head index & MDA: `vecHeadIndex`, `vecHeadVal`, `iteratedHeadModes`, `mdaProjector`,
  `mdaMonicFactors`, `exists_smul_iteratedSemiTensorVec_iff_mda`,
  `isKroneckerDecomposableVec_iff_mda`, `kroneckerVecRank_eq_one_iff_mda`.
* Matrix shuffle & rank: `matrixShufflePerm`, `matrixModeDims`, `matrixInterleaveDims`,
  `matrixShuffledVecEquiv`, `matrixShuffledVecFlatEquiv`, `IsMatrixKroneckerDecomposable`,
  `eMatrixKroneckerRank`, `matrixKroneckerRank`.

tex`, Section
`\label{sec:la-stp}`, Subsection `\label{subsec:la-stp-head-mda}` (Daizhan Cheng,
*A Numerical Solution to KPD*, `arXiv:2603.14612`, Subsections 2.3, 3.1, and 4.1):
* `\label{def:la-stp-decomp-rank}`: `IsKroneckerDecomposableVec`, `eKroneckerVecRank`,
  `kroneckerVecRank`, `kroneckerVecRank_le_iff_weighted`, `kroneckerVecRank_le_iff_unweighted`.
* `\label{prop:la-stp-projective-unique}`: `iteratedSemiTensorVec_eq_lexVecEquiv_coordSegreMap`,
  `iteratedSemiTensorVec_eq_iff_segreScaleEquiv`,
  `exists_domain_scale_of_iteratedSemiTensorVec_eq`, `span_range_eq_of_iteratedSemiTensorVec_eq`.
* `\label{def:la-stp-head-index}`: `vecHeadIndex`, `vecHeadVal`, `iteratedHeadModes`,
  `vecHeadIndex_iteratedSemiTensorVec`, `iteratedHeadModes_iteratedSemiTensorVec`,
  `vecHeadVal_iteratedSemiTensorVec`.
* `\label{thm:la-stp-mda}`: `mdaProjector`, `mdaProjector_mulVec_apply`,
  `mdaProjector_eq_iteratedLexKronecker`, `mdaMonicFactors`,
  `exists_smul_iteratedSemiTensorVec_iff_mda`, `isKroneckerDecomposableVec_iff_mda`,
  `kroneckerVecRank_eq_one_iff_mda`.
* `\label{def:la-stp-matrix-shuffle}`: `matrixModeDims`, `matrixInterleaveDims`,
  `matrixShufflePerm`, `matrixShuffledVecEquiv`, `matrixShuffledVecFlatEquiv`,
  `IsMatrixKroneckerDecomposable`, `eMatrixKroneckerRank`, `matrixKroneckerRank`.
* `\label{prop:la-stp-matrix-shuffle}`: `kroneckerPermMatrix_mulVec_lexRowMatrixEquiv`,
  `kroneckerPermMatrix_mulVec_iteratedLexKronecker`, `matrixShuffledVecEquiv_iteratedLexKronecker`,
  `eq_iteratedLexKronecker_iff_shuffle`, `eq_iteratedLexKronecker_iff_kroneckerPermMatrix`,
  `isMatrixKroneckerDecomposable_iff_shuffled_vec`, `iteratedLexKronecker_eq_iff_segreScaleEquiv`,
  `exists_domain_scale_of_iteratedLexKronecker_eq`, `matrixKroneckerRank_le_iff_weighted`,
  `matrixKroneckerRank_le_iff_unweighted`.
* `\label{rem:la-stp-head-mda-witnesses}`: `exists_vecHeadIndex_fin_four`,
  `exists_isKroneckerDecomposableVec_mda_witness`,
  `exists_not_isKroneckerDecomposableVec_id_fin_two`,
  `exists_span_range_ne_of_zero_iteratedSemiTensorVec`, `exists_zero_dim_weighted_not_unweighted`,
  `exists_matrixKroneckerRank_witnesses`.
-/

public section
namespace Matrix

/-! ### 1. Kronecker decomposability, projective/span uniqueness, and vector rank -/
section KroneckerDecompVec
variable {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]

/-- A vector `V : Fin (∏ s, n s) → R` is Kronecker decomposable if `V = iteratedSemiTensorVec x`. -/
def IsKroneckerDecomposableVec (V : Fin (∏ s, n s) → R) : Prop :=
  ∃ x : (s : Fin d) → Fin (n s) → R, V = iteratedSemiTensorVec x

theorem isKroneckerDecomposableVec_def : IsKroneckerDecomposableVec (n := n) (R := R) =
    fun V ↦ ∃ x : (s : Fin d) → Fin (n s) → R, V = iteratedSemiTensorVec x := by rfl

@[grind =] theorem isKroneckerDecomposableVec_iff {V : Fin (∏ s, n s) → R} :
    IsKroneckerDecomposableVec V ↔
      ∃ x : (s : Fin d) → Fin (n s) → R, V = iteratedSemiTensorVec x := by rfl

/-- Every `Matrix.iteratedSemiTensorVec x` is Kronecker decomposable. -/
theorem isKroneckerDecomposableVec_iteratedSemiTensorVec (x : (s : Fin d) → Fin (n s) → R) :
    IsKroneckerDecomposableVec (iteratedSemiTensorVec x) := ⟨x, rfl⟩

/-- For positive order `0 < d`, the zero vector is Kronecker decomposable. -/
theorem isKroneckerDecomposableVec_zero (hd : 0 < d) :
    IsKroneckerDecomposableVec (0 : Fin (∏ s, n s) → R) :=
  ⟨Function.update (fun _ _ ↦ 0) ⟨0, hd⟩ 0, (iteratedSemiTensorVec_update_zero _ ⟨0, hd⟩).symm⟩

/-- For positive order `0 < d`, Kronecker decomposability is closed under scalar multiplication. -/
theorem isKroneckerDecomposableVec_smul (hd : 0 < d) (c : R) {V : Fin (∏ s, n s) → R}
    (hV : IsKroneckerDecomposableVec V) : IsKroneckerDecomposableVec (c • V) := by
  rcases hV with ⟨x, rfl⟩; refine ⟨Function.update x ⟨0, hd⟩ (c • x ⟨0, hd⟩), ?_⟩
  rw [iteratedSemiTensorVec_update_smul, Function.update_eq_self]

/-- Bridge expressing `Matrix.iteratedSemiTensorVec` via `PiTensorProduct.coordSegreMap`. -/
theorem iteratedSemiTensorVec_eq_lexVecEquiv_coordSegreMap (x : (s : Fin d) → Fin (n s) → R) :
    iteratedSemiTensorVec x =
      lexVecEquiv n R (PiTensorProduct.coordSegreMap R (fun s ↦ Fin (n s)) x) := by
  rw [iteratedSemiTensorVec_def]; congr 1
  ext i; rw [outerProd_apply, PiTensorProduct.coordSegreMap_apply]

theorem isKroneckerDecomposableVec_iff_mem_coordSegreCone {V : Fin (∏ s, n s) → R} :
    IsKroneckerDecomposableVec V ↔
      (lexVecEquiv n R).symm V ∈ PiTensorProduct.coordSegreCone R (fun s ↦ Fin (n s)) := by
  simp only [isKroneckerDecomposableVec_iff, PiTensorProduct.mem_coordSegreCone_iff,
    iteratedSemiTensorVec_eq_lexVecEquiv_coordSegreMap]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by rw [hx, LinearEquiv.symm_apply_apply]⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, by rw [hx, LinearEquiv.apply_symm_apply]⟩⟩

/-- Every mode factor of a nonzero `Matrix.iteratedSemiTensorVec x` is nonzero. -/
theorem ne_zero_of_iteratedSemiTensorVec_ne_zero {x : (s : Fin d) → Fin (n s) → R}
    (hx : iteratedSemiTensorVec x ≠ 0) (s : Fin d) : x s ≠ 0 := fun hs ↦ hx <| by
  ext k; rw [iteratedSemiTensorVec_apply, Pi.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ s) (congrFun hs _)

/-- Over any commutative semiring domain, `iteratedSemiTensorVec x ≠ 0` iff all factors are
nonzero. -/
theorem iteratedSemiTensorVec_ne_zero_iff [IsDomain R] {x : (s : Fin d) → Fin (n s) → R} :
    iteratedSemiTensorVec x ≠ 0 ↔ ∀ s : Fin d, x s ≠ 0 := by
  refine ⟨ne_zero_of_iteratedSemiTensorVec_ne_zero, fun hx h0 ↦ ?_⟩
  choose i hi using fun s : Fin d ↦ Function.ne_iff.mp (hx s)
  have hv := congrFun h0 (lexMultiIndexEquiv n i)
  rw [iteratedSemiTensorVec_lexMultiIndexEquiv, Pi.zero_apply] at hv
  exact Finset.prod_ne_zero_iff.mpr (fun s _ ↦ hi s) hv

/-- Projective uniqueness over any field `K` via `coordSegreMap_eq_iff_segreScaleEquiv`. -/
theorem iteratedSemiTensorVec_eq_iff_segreScaleEquiv {K : Type*} [Field K]
    {x y : (s : Fin d) → Fin (n s) → K} (hx : iteratedSemiTensorVec x ≠ 0) :
    iteratedSemiTensorVec x = iteratedSemiTensorVec y ↔ PiTensorProduct.SegreScaleEquiv K x y := by
  rw [iteratedSemiTensorVec_eq_lexVecEquiv_coordSegreMap,
    iteratedSemiTensorVec_eq_lexVecEquiv_coordSegreMap, (lexVecEquiv n K).injective.eq_iff]
  exact PiTensorProduct.coordSegreMap_eq_iff_segreScaleEquiv
    (ne_zero_of_iteratedSemiTensorVec_ne_zero hx)

/-- Cross-ratio uniqueness over any commutative semiring domain `R`. -/
theorem exists_domain_scale_of_iteratedSemiTensorVec_eq [IsDomain R]
    {x y : (s : Fin d) → Fin (n s) → R} (hx : iteratedSemiTensorVec x ≠ 0)
    (heq : iteratedSemiTensorVec x = iteratedSemiTensorVec y) :
    ∃ a b : Fin d → R, (∀ s, a s ≠ 0) ∧ (∀ s, b s ≠ 0) ∧
      (∏ s, a s = ∏ s, b s) ∧ ∀ s, a s • y s = b s • x s := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx; let i₀ := (lexMultiIndexEquiv n).symm k₀
  have hpx : ∏ s, x s (i₀ s) ≠ 0 := by
    simpa only [iteratedSemiTensorVec_apply, Pi.zero_apply] using hk₀
  have hp : ∏ s, x s (i₀ s) = ∏ s, y s (i₀ s) := by
    simpa only [iteratedSemiTensorVec_apply] using congrFun heq k₀
  refine ⟨fun s ↦ x s (i₀ s), fun s ↦ y s (i₀ s),
    fun s ↦ Finset.prod_ne_zero_iff.mp hpx s (Finset.mem_univ s),
    fun s ↦ Finset.prod_ne_zero_iff.mp (hp ▸ hpx) s (Finset.mem_univ s), hp,
    fun s ↦ funext fun j ↦ mul_right_cancel₀ hpx ?_⟩
  have hpeel : ∀ z : (t : Fin d) → Fin (n t) → R, ∏ t, z t (Function.update i₀ s j t) =
      z s j * ∏ t ∈ Finset.univ.erase s, z t (i₀ t) := fun z ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
    exact congrArg (z s j * ·) (Finset.prod_congr rfl fun t ht ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)])
  have hu := congrFun heq (lexMultiIndexEquiv n (Function.update i₀ s j))
  rw [iteratedSemiTensorVec_lexMultiIndexEquiv, iteratedSemiTensorVec_lexMultiIndexEquiv,
    hpeel x, hpeel y] at hu
  change x s (i₀ s) * y s j * (∏ t, x t (i₀ t)) = y s (i₀ s) * x s j * (∏ t, x t (i₀ t))
  rw [show x s (i₀ s) * y s j * (∏ t, x t (i₀ t)) = x s (i₀ s) * y s (i₀ s) *
      (y s j * ∏ t ∈ Finset.univ.erase s, y t (i₀ t)) by
        rw [hp, ← Finset.mul_prod_erase Finset.univ (fun t ↦ y t (i₀ t)) (Finset.mem_univ s)]; ring,
    ← hu, ← Finset.mul_prod_erase Finset.univ (fun t ↦ x t (i₀ t)) (Finset.mem_univ s)]; ring

/-- Span uniqueness for uniform-dimension nonzero Kronecker vector products over a field `K`. -/
theorem span_range_eq_of_iteratedSemiTensorVec_eq {K : Type*} [Field K] {m : ℕ}
    {x y : Fin d → Fin m → K} (hx : iteratedSemiTensorVec (n := fun _ ↦ m) x ≠ 0)
    (heq : iteratedSemiTensorVec (n := fun _ ↦ m) x = iteratedSemiTensorVec (n := fun _ ↦ m) y) :
    Submodule.span K (Set.range x) = Submodule.span K (Set.range y) := by
  obtain ⟨μ, hp, hμ⟩ := (iteratedSemiTensorVec_eq_iff_segreScaleEquiv hx).mp heq
  have hμ0 : ∀ s, μ s ≠ 0 := fun s hs ↦
    one_ne_zero (hp.symm.trans (Finset.prod_eq_zero (Finset.mem_univ s) hs))
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨s, hs⟩ ↦ hs ▸ hμ s ▸
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
    (Submodule.span_le.mpr fun _ ⟨s, hs⟩ ↦ ?_)
  rw [← hs, show y s = (μ s)⁻¹ • x s by rw [hμ s, inv_smul_smul₀ (hμ0 s)]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

section VecRank
variable (n : Fin d → ℕ)
/-- Extended (`ℕ∞`) Kronecker rank of `V`, bridged to `Matrix.eCPRank` (valid for all `d`). -/
noncomputable def eKroneckerVecRank (V : Fin (∏ s, n s) → R) : ℕ∞ :=
  eCPRank ((lexVecEquiv n R).symm V)

theorem eKroneckerVecRank_def (V : Fin (∏ s, n s) → R) :
    eKroneckerVecRank n V = eCPRank ((lexVecEquiv n R).symm V) := by rfl

/-- Finite (`ℕ`) Kronecker rank of `V`, bridged to `Matrix.cpRank` (valid for all `d`). -/
noncomputable def kroneckerVecRank (V : Fin (∏ s, n s) → R) : ℕ := cpRank ((lexVecEquiv n R).symm V)

theorem kroneckerVecRank_def (V : Fin (∏ s, n s) → R) :
    kroneckerVecRank n V = cpRank ((lexVecEquiv n R).symm V) := by rfl

theorem eKroneckerVecRank_ne_top (V : Fin (∏ s, n s) → R) : eKroneckerVecRank n V ≠ ⊤ :=
  eCPRank_ne_top _

@[simp, grind =] theorem coe_kroneckerVecRank (V : Fin (∏ s, n s) → R) :
    (kroneckerVecRank n V : ℕ∞) = eKroneckerVecRank n V := coe_cpRank_eq_eCPRank _

@[simp, grind =] theorem kroneckerVecRank_zero :
    kroneckerVecRank n (0 : Fin (∏ s, n s) → R) = 0 := by
  rw [kroneckerVecRank_def, map_zero, cpRank_zero]

@[simp, grind =] theorem kroneckerVecRank_eq_zero_iff {V : Fin (∏ s, n s) → R} :
    kroneckerVecRank n V = 0 ↔ V = 0 := by
  rw [kroneckerVecRank_def, cpRank_eq_zero_iff, map_eq_zero_iff _ (lexVecEquiv n R).symm.injective]

theorem kroneckerVecRank_iteratedSemiTensorVec_le_one (x : (s : Fin d) → Fin (n s) → R) :
    kroneckerVecRank n (iteratedSemiTensorVec x) ≤ 1 := by
  rw [kroneckerVecRank_def, lexVecEquiv_symm_iteratedSemiTensorVec]; exact cpRank_outerProd_le_one x

theorem kroneckerVecRank_iteratedSemiTensorVec_eq_one {x : (s : Fin d) → Fin (n s) → R}
    (hx : iteratedSemiTensorVec x ≠ 0) : kroneckerVecRank n (iteratedSemiTensorVec x) = 1 :=
  have := kroneckerVecRank_iteratedSemiTensorVec_le_one n x
  have : kroneckerVecRank n (iteratedSemiTensorVec x) ≠ 0 :=
    mt (kroneckerVecRank_eq_zero_iff n).mp hx
  by omega

/-- Weighted upper-bound characterization of `Matrix.kroneckerVecRank` (valid for all `d`). -/
theorem kroneckerVecRank_le_iff_weighted {V : Fin (∏ s, n s) → R} {r : ℕ} :
    kroneckerVecRank n V ≤ r ↔ ∃ (c : Fin r → R) (x : Fin r → (s : Fin d) → Fin (n s) → R),
      V = ∑ t : Fin r, c t • iteratedSemiTensorVec (x t) := by
  rw [kroneckerVecRank_def, cpRank_le_iff, isCPDecomp_def]; constructor
  · rintro ⟨c, x, hx⟩; refine ⟨c, x, ?_⟩
    have h := congrArg (lexVecEquiv n R) hx; rw [LinearEquiv.apply_symm_apply, map_sum] at h
    exact h.trans (Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, ← iteratedSemiTensorVec_def])
  · rintro ⟨c, x, rfl⟩; refine ⟨c, x, ?_⟩; rw [map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, lexVecEquiv_symm_iteratedSemiTensorVec]

/-- For `0 < d`, `kroneckerVecRank n V ≤ r` iff `V` is an unweighted sum of `r` terms. -/
theorem kroneckerVecRank_le_iff_unweighted (hd : 0 < d) {V : Fin (∏ s, n s) → R} {r : ℕ} :
    kroneckerVecRank n V ≤ r ↔
      ∃ x : Fin r → (s : Fin d) → Fin (n s) → R, V = ∑ t : Fin r, iteratedSemiTensorVec (x t) := by
  rw [kroneckerVecRank_def, cpRank_le_iff, isCPDecomp_iff_unweighted hd]; constructor
  · rintro ⟨x, hx⟩; refine ⟨x, ?_⟩
    have h := congrArg (lexVecEquiv n R) hx; rw [LinearEquiv.apply_symm_apply, map_sum] at h
    exact h.trans (Finset.sum_congr rfl fun t _ ↦ (iteratedSemiTensorVec_def (x t)).symm)
  · rintro ⟨x, rfl⟩; refine ⟨x, ?_⟩; rw [map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ lexVecEquiv_symm_iteratedSemiTensorVec (x t)

@[simp, grind =] theorem kroneckerVecRank_kroneckerPermMatrix_mulVec (σ : Equiv.Perm (Fin d))
    (V : Fin (∏ s, n s) → R) :
    kroneckerVecRank (fun s ↦ n (σ s)) (kroneckerPermMatrix n σ R *ᵥ V) = kroneckerVecRank n V := by
  have hm := kroneckerPermMatrix_mulVec n σ ((lexVecEquiv n R).symm V)
  rw [LinearEquiv.apply_symm_apply] at hm
  rw [kroneckerVecRank_def, kroneckerVecRank_def, hm, LinearEquiv.symm_apply_apply,
    cpRank_permuteModes]
end VecRank
end KroneckerDecompVec

/-! ### 2. Head index, head value, and Monic Decomposition Algorithm (MDA) -/
section HeadIndex
section BasicHead
variable {N : ℕ} {R : Type*} [Zero R]
/-- Proof-carrying head index of a nonzero vector `V : Fin N → R`: smallest `k` with `V k ≠ 0`. -/
noncomputable def vecHeadIndex (V : Fin N → R) (hV : V ≠ 0) : Fin N := by
  classical
  exact (Finset.univ.filter fun i : Fin N ↦ V i ≠ 0).min' <|
    let ⟨i, hi⟩ := Function.ne_iff.mp hV; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Head value `V (vecHeadIndex V hV)` of a nonzero vector `V : Fin N → R`. -/
noncomputable def vecHeadVal (V : Fin N → R) (hV : V ≠ 0) : R := V (vecHeadIndex V hV)

theorem vecHeadVal_def (V : Fin N → R) (hV : V ≠ 0) :
    vecHeadVal V hV = V (vecHeadIndex V hV) := by rfl

theorem vecHeadVal_ne_zero {V : Fin N → R} (hV : V ≠ 0) : vecHeadVal V hV ≠ 0 := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun i ↦ V i ≠ 0) _)).2

theorem vecHeadIndex_le_of_ne_zero {V : Fin N → R} (hV : V ≠ 0) {j : Fin N} (hj : V j ≠ 0) :
    vecHeadIndex V hV ≤ j := by
  classical
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

theorem eq_zero_of_lt_vecHeadIndex {V : Fin N → R} (hV : V ≠ 0) {j : Fin N}
    (hj : j < vecHeadIndex V hV) : V j = 0 :=
  by_contra fun hne ↦ not_le.mpr hj (vecHeadIndex_le_of_ne_zero hV hne)

theorem vecHeadIndex_eq_iff {V : Fin N → R} (hV : V ≠ 0) {k : Fin N} :
    vecHeadIndex V hV = k ↔ V k ≠ 0 ∧ ∀ j : Fin N, j < k → V j = 0 :=
  ⟨fun h ↦ h ▸ ⟨vecHeadVal_ne_zero hV, fun _ hj ↦ eq_zero_of_lt_vecHeadIndex hV hj⟩,
   fun ⟨hk, hl⟩ ↦ le_antisymm (vecHeadIndex_le_of_ne_zero hV hk) <|
     by_contra fun h ↦ vecHeadVal_ne_zero hV (hl _ (lt_of_not_ge h))⟩
end BasicHead

section SmulHead
variable {N : ℕ} {R : Type*} [MulZeroClass R] [NoZeroDivisors R]
theorem vecHeadIndex_smul {c : R} (hc : c ≠ 0) {V : Fin N → R} (hV : V ≠ 0) (hcV : c • V ≠ 0) :
    vecHeadIndex (c • V) hcV = vecHeadIndex V hV :=
  (vecHeadIndex_eq_iff hcV).mpr ⟨mul_ne_zero hc (vecHeadVal_ne_zero hV), fun j hj ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, eq_zero_of_lt_vecHeadIndex hV hj, mul_zero]⟩

theorem vecHeadVal_smul {c : R} (hc : c ≠ 0) {V : Fin N → R} (hV : V ≠ 0) (hcV : c • V ≠ 0) :
    vecHeadVal (c • V) hcV = c * vecHeadVal V hV := by
  rw [vecHeadVal_def, vecHeadIndex_smul hc hV hcV]; rfl
end SmulHead

variable {d : ℕ} {n : Fin d → ℕ}
/-- Multi-index decoding of `Matrix.vecHeadIndex V hV` along `Matrix.lexMultiIndexEquiv n`. -/
noncomputable def iteratedHeadModes {R : Type*} [Zero R] (V : Fin (∏ s, n s) → R) (hV : V ≠ 0) :
    (s : Fin d) → Fin (n s) := (lexMultiIndexEquiv n).symm (vecHeadIndex V hV)

theorem iteratedHeadModes_def {R : Type*} [Zero R] (V : Fin (∏ s, n s) → R) (hV : V ≠ 0) :
    iteratedHeadModes V hV = (lexMultiIndexEquiv n).symm (vecHeadIndex V hV) := by rfl

@[simp, grind =] theorem lexMultiIndexEquiv_iteratedHeadModes {R : Type*} [Zero R]
    (V : Fin (∏ s, n s) → R) (hV : V ≠ 0) :
    lexMultiIndexEquiv n (iteratedHeadModes V hV) = vecHeadIndex V hV :=
  (lexMultiIndexEquiv n).apply_symm_apply _

theorem iteratedHeadModes_smul {R : Type*} [MulZeroClass R] [NoZeroDivisors R] {c : R}
    (hc : c ≠ 0) {V : Fin (∏ s, n s) → R} (hV : V ≠ 0) (hcV : c • V ≠ 0) :
    iteratedHeadModes (c • V) hcV = iteratedHeadModes V hV := by
  rw [iteratedHeadModes_def, iteratedHeadModes_def, vecHeadIndex_smul hc hV hcV]

private lemma exists_lt_of_lexMultiIndexEquiv_lt {i j : (s : Fin d) → Fin (n s)}
    (h : lexMultiIndexEquiv n i < lexMultiIndexEquiv n j) : ∃ s : Fin d, i s < j s := by
  by_contra hall; push Not at hall; refine not_le.mpr h (Fin.le_def.mpr ?_)
  rw [lexMultiIndexEquiv_val, lexMultiIndexEquiv_val]
  exact Finset.sum_le_sum fun s _ ↦ Nat.mul_le_mul_right _ (hall s)

private lemma lexMultiIndexEquiv_update_lt (e : (s : Fin d) → Fin (n s)) (s : Fin d)
    {j : Fin (n s)} (hj : j < e s) :
    lexMultiIndexEquiv n (Function.update e s j) < lexMultiIndexEquiv n e := by
  have hst : 0 < lexStride n s :=
    lexStride_def n s ▸ Finset.prod_pos fun t _ ↦ Nat.zero_lt_of_lt (e t).isLt
  rw [Fin.lt_def, lexMultiIndexEquiv_val, lexMultiIndexEquiv_val]
  refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨s, Finset.mem_univ s, by
    rw [Function.update_self]; exact Nat.mul_lt_mul_of_pos_right hj hst⟩
  by_cases h : t = s <;> [ (subst h; rw [Function.update_self]; exact Nat.mul_le_mul_right _ hj.le);
    rw [Function.update_of_ne h] ]

/-- Head index of a nonzero iterated Kronecker vector product equals the row-major encoding of
the factor head indices over any commutative semiring without zero divisors. -/
theorem vecHeadIndex_iteratedSemiTensorVec {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {x : (s : Fin d) → Fin (n s) → R} (hx : iteratedSemiTensorVec x ≠ 0) :
    vecHeadIndex (iteratedSemiTensorVec x) hx = lexMultiIndexEquiv n
      (fun s ↦ vecHeadIndex (x s) (ne_zero_of_iteratedSemiTensorVec_ne_zero hx s)) := by
  have hnt : Nontrivial R :=
    let ⟨k, hk⟩ := Function.ne_iff.mp hx; ⟨iteratedSemiTensorVec x k, 0, hk⟩
  rw [vecHeadIndex_eq_iff]; refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [iteratedSemiTensorVec_lexMultiIndexEquiv]
    exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ vecHeadVal_ne_zero _
  · obtain ⟨i, rfl⟩ := (lexMultiIndexEquiv n).surjective k
    obtain ⟨s, hs⟩ := exists_lt_of_lexMultiIndexEquiv_lt hk
    rw [iteratedSemiTensorVec_lexMultiIndexEquiv]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (eq_zero_of_lt_vecHeadIndex _ hs)

/-- Decoded head modes of nonzero `iteratedSemiTensorVec x` recover each factor's head index. -/
theorem iteratedHeadModes_iteratedSemiTensorVec {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {x : (s : Fin d) → Fin (n s) → R} (hx : iteratedSemiTensorVec x ≠ 0) (s : Fin d) :
    iteratedHeadModes (iteratedSemiTensorVec x) hx s =
      vecHeadIndex (x s) (ne_zero_of_iteratedSemiTensorVec_ne_zero hx s) := by
  have h := congrArg (lexMultiIndexEquiv n).symm (vecHeadIndex_iteratedSemiTensorVec hx)
  rw [Equiv.symm_apply_apply] at h; exact congrFun h s

/-- Head value of nonzero `iteratedSemiTensorVec x` equals the product of factor head values. -/
theorem vecHeadVal_iteratedSemiTensorVec {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {x : (s : Fin d) → Fin (n s) → R} (hx : iteratedSemiTensorVec x ≠ 0) :
    vecHeadVal (iteratedSemiTensorVec x) hx =
      ∏ s : Fin d, vecHeadVal (x s) (ne_zero_of_iteratedSemiTensorVec_ne_zero hx s) := by
  rw [vecHeadVal_def, vecHeadIndex_iteratedSemiTensorVec hx,
    iteratedSemiTensorVec_lexMultiIndexEquiv]; rfl
end HeadIndex

section MDAProjector
variable {d : ℕ}
/-- Exact MDA projector matrix `Ξ^e_{s,n}` extracting the axial slice at mode `s` anchored at
`e`. -/
def mdaProjector (n : Fin d → ℕ) (e : (s : Fin d) → Fin (n s)) (s : Fin d) (R : Type*)
    [Semiring R] : Matrix (Fin (n s)) (Fin (∏ t, n t)) R :=
  Matrix.of fun j k ↦ if (lexMultiIndexEquiv n).symm k = Function.update e s j then 1 else 0

theorem mdaProjector_def (n : Fin d → ℕ) (e : (s : Fin d) → Fin (n s)) (s : Fin d) (R : Type*)
    [Semiring R] : mdaProjector n e s R = Matrix.of fun j k ↦
      if (lexMultiIndexEquiv n).symm k = Function.update e s j then 1 else 0 := by rfl

@[simp, grind =] theorem mdaProjector_apply (n : Fin d → ℕ) (e : (s : Fin d) → Fin (n s))
    (s : Fin d) (R : Type*) [Semiring R] (j : Fin (n s)) (k : Fin (∏ t, n t)) :
    mdaProjector n e s R j k =
      if (lexMultiIndexEquiv n).symm k = Function.update e s j then 1 else 0 := by rfl

/-- Action of `Matrix.mdaProjector` on `V` extracts the mode-`s` axial fiber through `e`. -/
@[simp, grind =] theorem mdaProjector_mulVec_apply (n : Fin d → ℕ) (e : (s : Fin d) → Fin (n s))
    (s : Fin d) {R : Type*} [Semiring R] (V : Fin (∏ t, n t) → R) (j : Fin (n s)) :
    (mdaProjector n e s R *ᵥ V) j = V (lexMultiIndexEquiv n (Function.update e s j)) := by
  simp only [mulVec, dotProduct, mdaProjector_apply]; rw [← (lexMultiIndexEquiv n).sum_comp]
  simp only [Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Kronecker-product identity for `Matrix.mdaProjector`: `mdaProjector n e s R` equals
`iteratedLexKronecker` of `I_{n_s}` in mode `s` and row selectors `(δ^{e_t})ᵀ` for `t ≠ s`. -/
theorem mdaProjector_eq_iteratedLexKronecker (n : Fin d → ℕ) (e : (s : Fin d) → Fin (n s))
    (s : Fin d) (R : Type*) [CommSemiring R] :
    mdaProjector n e s R =
      (iteratedLexKronecker (m := fun t ↦ if t = s then n t else 1) (n := n)
        (fun t ↦ Matrix.of fun (r : Fin (if t = s then n t else 1)) (c : Fin (n t)) ↦
          if t = s then (if r.val = c.val then (1 : R) else 0)
          else (if c = e t then 1 else 0))).submatrix
        (finCongr (by rw [Finset.prod_ite_eq' Finset.univ s n]; simp :
          (∏ t : Fin d, if t = s then n t else 1) = n s).symm) id := by
  ext j k
  let r₀ : (t : Fin d) → Fin (if t = s then n t else 1) := fun t ↦
    if ht : t = s then finCongr (by simp [ht]) (ht ▸ j) else ⟨0, by simp [ht]⟩
  have hrow : finCongr (by rw [Finset.prod_ite_eq' Finset.univ s n]; simp :
      (∏ t : Fin d, if t = s then n t else 1) = n s).symm j =
      lexMultiIndexEquiv (fun t ↦ if t = s then n t else 1) r₀ := Fin.ext <| by
    simp only [finCongr_apply, Fin.val_cast, lexMultiIndexEquiv_val]
    rw [Finset.sum_eq_single s (fun t _ h ↦ by simp [r₀, h]) (fun h ↦ absurd (Finset.mem_univ s) h)]
    have hst : lexStride (fun t ↦ if t = s then n t else 1) s = 1 :=
      lexStride_def _ s ▸ Finset.prod_eq_one fun t ht ↦ by
        simp [ne_of_gt (Finset.mem_filter.mp ht).2]
    simp [r₀, hst]
  simp only [mdaProjector_apply, submatrix_apply, id_eq, hrow, iteratedLexKronecker_apply,
    Equiv.symm_apply_apply, of_apply]
  by_cases heq : (lexMultiIndexEquiv n).symm k = Function.update e s j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    refine (Finset.prod_eq_one fun t _ ↦ ?_).symm; by_cases hts : t = s
    · subst hts; have hk := congrFun heq t; simp only [Function.update_self] at hk; simp [r₀, hk]
    · have hk := congrFun heq t; rw [Function.update_of_ne hts] at hk; simp [hts, hk]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]; obtain ⟨t, ht⟩ := Function.ne_iff.mp heq
    refine (Finset.prod_eq_zero (Finset.mem_univ t) ?_).symm; by_cases hts : t = s
    · subst hts; rw [Function.update_self] at ht
      simp [r₀, show j.val ≠ ((lexMultiIndexEquiv n).symm k t).val from fun h ↦ ht (Fin.ext h.symm)]
    · rw [Function.update_of_ne hts] at ht; simp [hts, ht]

section MDAField
variable {n : Fin d → ℕ} {K : Type*} [Field K]
/-- Monic MDA factor vectors `x_s = Ξ^e_{s,n} (h(V)⁻¹ • V)` extracted from nonzero `V`. -/
noncomputable def mdaMonicFactors (V : Fin (∏ s, n s) → K) (hV : V ≠ 0) (s : Fin d) :
    Fin (n s) → K := mdaProjector n (iteratedHeadModes V hV) s K *ᵥ ((vecHeadVal V hV)⁻¹ • V)

theorem mdaMonicFactors_def (V : Fin (∏ s, n s) → K) (hV : V ≠ 0) (s : Fin d) :
    mdaMonicFactors V hV s =
      mdaProjector n (iteratedHeadModes V hV) s K *ᵥ ((vecHeadVal V hV)⁻¹ • V) := by rfl

/-- Entrywise formula for `Matrix.mdaMonicFactors`. -/
theorem mdaMonicFactors_apply (V : Fin (∏ s, n s) → K) (hV : V ≠ 0) (s : Fin d)
    (j : Fin (n s)) : mdaMonicFactors V hV s j = (vecHeadVal V hV)⁻¹ *
      V (lexMultiIndexEquiv n (Function.update (iteratedHeadModes V hV) s j)) := by
  rw [mdaMonicFactors_def, mdaProjector_mulVec_apply]; rfl

/-- Every monic MDA factor evaluates to `1` at its decoded head mode. -/
@[simp, grind =] theorem mdaMonicFactors_head (V : Fin (∏ s, n s) → K) (hV : V ≠ 0) (s : Fin d) :
    mdaMonicFactors V hV s (iteratedHeadModes V hV s) = 1 := by
  rw [mdaMonicFactors_apply, Function.update_eq_self, lexMultiIndexEquiv_iteratedHeadModes,
    ← vecHeadVal_def V hV, inv_mul_cancel₀ (vecHeadVal_ne_zero hV)]

theorem mdaMonicFactors_ne_zero {V : Fin (∏ s, n s) → K} (hV : V ≠ 0) (s : Fin d) :
    mdaMonicFactors V hV s ≠ 0 := fun h ↦ by
  have h1 := congrFun h (iteratedHeadModes V hV s)
  rw [mdaMonicFactors_head, Pi.zero_apply] at h1; exact one_ne_zero h1

theorem vecHeadIndex_mdaMonicFactors {V : Fin (∏ s, n s) → K} (hV : V ≠ 0) (s : Fin d) :
    vecHeadIndex (mdaMonicFactors V hV s) (mdaMonicFactors_ne_zero hV s) =
      iteratedHeadModes V hV s :=
  (vecHeadIndex_eq_iff _).mpr ⟨by rw [mdaMonicFactors_head]; exact one_ne_zero, fun j hj ↦ by
    rw [mdaMonicFactors_apply, eq_zero_of_lt_vecHeadIndex hV (by
      simpa only [lexMultiIndexEquiv_iteratedHeadModes] using
        lexMultiIndexEquiv_update_lt (iteratedHeadModes V hV) s hj), mul_zero]⟩

@[simp, grind =] theorem vecHeadVal_mdaMonicFactors {V : Fin (∏ s, n s) → K} (hV : V ≠ 0)
    (s : Fin d) : vecHeadVal (mdaMonicFactors V hV s) (mdaMonicFactors_ne_zero hV s) = 1 := by
  rw [vecHeadVal_def, vecHeadIndex_mdaMonicFactors, mdaMonicFactors_head]

/-- Unconditional weighted MDA criterion (valid for all `d : ℕ`, including `d = 0`). -/
theorem exists_smul_iteratedSemiTensorVec_iff_mda {V : Fin (∏ s, n s) → K} (hV : V ≠ 0) :
    (∃ (c : K) (x : (s : Fin d) → Fin (n s) → K), V = c • iteratedSemiTensorVec x) ↔
      V = vecHeadVal V hV • iteratedSemiTensorVec (mdaMonicFactors V hV) := by
  refine ⟨fun ⟨c, x, hx⟩ ↦ ?_, fun h ↦ ⟨vecHeadVal V hV, mdaMonicFactors V hV, h⟩⟩; subst hx
  let e := iteratedHeadModes (c • iteratedSemiTensorVec x) hV
  have hv : ∀ p, (c • iteratedSemiTensorVec x) (lexMultiIndexEquiv n p) =
      c * PiTensorProduct.coordSegreMap K (fun s ↦ Fin (n s)) x p := fun p ↦ by
    simp [PiTensorProduct.coordSegreMap_apply]
  have hh : vecHeadVal (c • iteratedSemiTensorVec x) hV =
      c * PiTensorProduct.coordSegreMap K (fun s ↦ Fin (n s)) x e := by
    simpa only [vecHeadVal_def, e, lexMultiIndexEquiv_iteratedHeadModes] using hv e
  have hne := hh ▸ vecHeadVal_ne_zero hV
  have hc := left_ne_zero_of_mul hne; have hs := right_ne_zero_of_mul hne
  ext k; obtain ⟨p, rfl⟩ := (lexMultiIndexEquiv n).surjective k
  rw [hv p, Pi.smul_apply, smul_eq_mul, iteratedSemiTensorVec_lexMultiIndexEquiv, hh,
    Finset.prod_congr rfl fun s _ ↦ show mdaMonicFactors (c • iteratedSemiTensorVec x) hV s (p s) =
      PiTensorProduct.coordSegreMap K (fun t ↦ Fin (n t)) x (Function.update e s (p s)) /
        PiTensorProduct.coordSegreMap K (fun t ↦ Fin (n t)) x e by
      rw [mdaMonicFactors_apply, hh, hv (Function.update e s (p s))]; field_simp [hc, hs],
    mul_assoc]
  exact congrArg (c * ·) (PiTensorProduct.coordSegreMap_eq_mul_prod_div hs p)

/-- Exact unweighted MDA theorem for positive order `0 < d`. -/
theorem isKroneckerDecomposableVec_iff_mda (hd : 0 < d) {V : Fin (∏ s, n s) → K} (hV : V ≠ 0) :
    IsKroneckerDecomposableVec V ↔
      V = vecHeadVal V hV • iteratedSemiTensorVec (mdaMonicFactors V hV) :=
  ⟨fun ⟨x, hx⟩ ↦ (exists_smul_iteratedSemiTensorVec_iff_mda hV).mp ⟨1, x, by simp [hx]⟩,
    fun h ↦ h ▸ isKroneckerDecomposableVec_smul hd _
      (isKroneckerDecomposableVec_iteratedSemiTensorVec _)⟩

/-- Rank-one MDA equivalence (valid for all `d : ℕ`, including `d = 0`). -/
theorem kroneckerVecRank_eq_one_iff_mda {V : Fin (∏ s, n s) → K} (hV : V ≠ 0) :
    kroneckerVecRank n V = 1 ↔
      V = vecHeadVal V hV • iteratedSemiTensorVec (mdaMonicFactors V hV) := by
  have : kroneckerVecRank n V ≠ 0 := mt (kroneckerVecRank_eq_zero_iff n).mp hV
  rw [show kroneckerVecRank n V = 1 ↔ kroneckerVecRank n V ≤ 1 by omega,
    kroneckerVecRank_le_iff_weighted, ← exists_smul_iteratedSemiTensorVec_iff_mda hV]
  exact ⟨fun ⟨c, x, hx⟩ ↦ ⟨c 0, x 0, by simpa using hx⟩,
    fun ⟨c, x, hx⟩ ↦ ⟨fun _ ↦ c, fun _ ↦ x, by simpa using hx⟩⟩
end MDAField
end MDAProjector

/-! ### 3. Matrix-form Kronecker decomposability, shuffle permutation, and matrix rank -/
section MatrixShuffle
private def pairEquiv (d : ℕ) : Fin d × Fin 2 ≃ Fin (2 * d) :=
  finProdFinEquiv.trans (finCongr (mul_comm d 2))

/-- Perfect-shuffle permutation `σ ∈ Equiv.Perm (Fin (2 * d))` mapping `2*s ↦ s`, `2*s+1 ↦ d+s`. -/
def matrixShufflePerm (d : ℕ) : Equiv.Perm (Fin (2 * d)) :=
  (pairEquiv d).symm.trans ((Equiv.prodComm (Fin d) (Fin 2)).trans finProdFinEquiv)

private lemma matrixShufflePerm_pairEquiv {d : ℕ} (s : Fin d) (b : Fin 2) :
    matrixShufflePerm d (pairEquiv d (s, b)) = finProdFinEquiv (b, s) := by simp [matrixShufflePerm]

private lemma pairEquiv_val {d : ℕ} (s : Fin d) (b : Fin 2) :
    (pairEquiv d (s, b)).val = 2 * s.val + b.val := by
  simp only [pairEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  omega

/-- Explicit value formula for `Matrix.matrixShufflePerm`: sends `2 * s + b` to `b * d + s`. -/
theorem matrixShufflePerm_apply_val (d : ℕ) (k : Fin (2 * d)) :
    (matrixShufflePerm d k).val = (k.val % 2) * d + k.val / 2 := by
  obtain ⟨⟨s, b⟩, rfl⟩ := (pairEquiv d).surjective k
  rw [matrixShufflePerm_pairEquiv, finProdFinEquiv_apply_val, pairEquiv_val]
  rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
  · simp only [Fin.val_zero, mul_zero, add_zero, Nat.mul_mod_right, zero_mul, zero_add,
      Nat.mul_div_right _ Nat.zero_lt_two]
  · simp only [Fin.val_one, mul_one]
    rw [show (2 * s.val + 1) % 2 = 1 by omega, show (2 * s.val + 1) / 2 = s.val by omega, one_mul,
      add_comm]

/-- Explicit inverse value formula for `Matrix.matrixShufflePerm`: sends `b * d + s` to
`2 * s + b`. -/
theorem matrixShufflePerm_symm_apply_val (d : ℕ) (k : Fin (2 * d)) :
    ((matrixShufflePerm d).symm k).val = 2 * (k.val % d) + k.val / d := by
  obtain ⟨⟨b, s⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := d)).surjective k
  have hs : (matrixShufflePerm d).symm (finProdFinEquiv (b, s)) = pairEquiv d (s, b) :=
    (matrixShufflePerm d).symm_apply_eq.mpr (matrixShufflePerm_pairEquiv s b).symm
  rw [hs, pairEquiv_val, finProdFinEquiv_apply_val]; have hlt := s.isLt
  rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
  · simp only [Fin.val_zero, mul_zero, add_zero, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
  · simp only [Fin.val_one, mul_one, Nat.add_mod_right, Nat.mod_eq_of_lt hlt,
      Nat.add_div_right _ (Nat.zero_lt_of_lt hlt), Nat.div_eq_of_lt hlt]

private lemma fin_val_congr' {α : Type*} {f : α → ℕ} (q : (a : α) → Fin (f a)) {a b : α}
    (h : a = b) : (q a).val = (q b).val := by subst h; rfl

private lemma finProd_lt_iff {a b : ℕ} (i₁ i₂ : Fin a) (j₁ j₂ : Fin b) :
    finProdFinEquiv (i₁, j₁) < finProdFinEquiv (i₂, j₂) ↔ i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂) := by
  simpa only [doubleIndexOrderIso_apply, ofLex_toLex, Prod.Lex.lt_iff] using
    (doubleIndexOrderIso a b).lt_iff_lt (x := toLex (i₁, j₁)) (y := toLex (i₂, j₂))
section ShuffleDims
variable {d : ℕ} (m n : Fin d → ℕ)
/-- Concatenated `2 * d` mode dimensions `(m_0, ..., m_{d-1}, n_0, ..., n_{d-1})`. -/
def matrixModeDims (k : Fin (2 * d)) : ℕ :=
  if ((finProdFinEquiv (m := 2) (n := d)).symm k).1 = 0 then
    m ((finProdFinEquiv (m := 2) (n := d)).symm k).2
  else n ((finProdFinEquiv (m := 2) (n := d)).symm k).2

/-- Interleaved `2 * d` mode dimensions `(m_0, n_0, ..., m_{d-1}, n_{d-1})`. -/
def matrixInterleaveDims (k : Fin (2 * d)) : ℕ := matrixModeDims m n (matrixShufflePerm d k)

theorem matrixModeDims_def (k : Fin (2 * d)) : matrixModeDims m n k =
    if ((finProdFinEquiv (m := 2) (n := d)).symm k).1 = 0 then
      m ((finProdFinEquiv (m := 2) (n := d)).symm k).2
    else n ((finProdFinEquiv (m := 2) (n := d)).symm k).2 := by rfl

theorem matrixInterleaveDims_def (k : Fin (2 * d)) :
    matrixInterleaveDims m n k = matrixModeDims m n (matrixShufflePerm d k) := by rfl

@[simp, grind =] theorem matrixModeDims_finProd (b : Fin 2) (s : Fin d) :
    matrixModeDims m n (finProdFinEquiv (b, s)) = if b = 0 then m s else n s := by
  rw [matrixModeDims_def, Equiv.symm_apply_apply]

@[simp, grind =] theorem matrixModeDims_matrixShufflePerm (k : Fin (2 * d)) :
    matrixModeDims m n (matrixShufflePerm d k) = matrixInterleaveDims m n k := by rfl

private lemma matrixInterleaveDims_pairEquiv (s : Fin d) (b : Fin 2) :
    matrixInterleaveDims m n (pairEquiv d (s, b)) = if b = 0 then m s else n s := by
  rw [← matrixModeDims_matrixShufflePerm, matrixShufflePerm_pairEquiv, matrixModeDims_finProd]

private lemma pairEquiv_lt_iff {d : ℕ} (s t : Fin d) (b c : Fin 2) :
    pairEquiv d (s, b) < pairEquiv d (t, c) ↔ s < t ∨ (s = t ∧ b < c) := by
  rw [← finProd_lt_iff s t b c, Fin.lt_def, Fin.lt_def]; rfl

theorem prod_matrixModeDims :
    (∏ k : Fin (2 * d), matrixModeDims m n k) = (∏ s : Fin d, m s) * (∏ s : Fin d, n s) := by
  rw [← (finProdFinEquiv (m := 2) (n := d)).prod_comp, Fintype.prod_prod_type, Fin.prod_univ_two]
  simp

theorem prod_matrixInterleaveDims :
    (∏ k : Fin (2 * d), matrixInterleaveDims m n k) = ∏ s : Fin d, (m s * n s) := by
  rw [← (pairEquiv d).prod_comp, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun s _ ↦ by
    rw [Fin.prod_univ_two, matrixInterleaveDims_pairEquiv, matrixInterleaveDims_pairEquiv]; simp

theorem prod_matrixModeDims_comp_shuffle :
    (∏ k : Fin (2 * d), matrixModeDims m n (matrixShufflePerm d k)) = ∏ s : Fin d, (m s * n s) :=
  prod_matrixInterleaveDims m n

private lemma lexStride_matrixModeDims (b : Fin 2) (s : Fin d) :
    lexStride (matrixModeDims m n) (finProdFinEquiv (b, s)) =
      if b = 0 then lexStride m s * ∏ t, n t else lexStride n s := by
  rw [lexStride_def, lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter,
    Finset.prod_filter, ← (finProdFinEquiv (m := 2) (n := d)).prod_comp, Fintype.prod_prod_type,
    Fin.prod_univ_two]
  rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl <;>
    simp [matrixModeDims_finProd, finProd_lt_iff]

private lemma lexStride_matrixInterleaveDims (s : Fin d) (b : Fin 2) :
    lexStride (matrixInterleaveDims m n) (pairEquiv d (s, b)) =
      (if b = 0 then n s else 1) * lexStride (fun t ↦ m t * n t) s := by
  rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter,
    ← (pairEquiv d).prod_comp, Fintype.prod_prod_type,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  have hself : (∏ c : Fin 2, if pairEquiv d (s, b) < pairEquiv d (s, c) then
      matrixInterleaveDims m n (pairEquiv d (s, c)) else 1) = if b = 0 then n s else 1 := by
    rw [Fin.prod_univ_two]; rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl <;>
      simp [pairEquiv_lt_iff, matrixInterleaveDims_pairEquiv]
  rw [hself, show (∏ t : Fin d, if s < t then m t * n t else 1) =
    ∏ t ∈ Finset.univ.erase s, if s < t then m t * n t else 1 by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]; simp]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun t ht ↦ ?_)
  rw [Fin.prod_univ_two]; by_cases hst : s < t <;>
    simp [pairEquiv_lt_iff, (Finset.ne_of_mem_erase ht).symm, hst, matrixInterleaveDims_pairEquiv]

/-- `R`-linear equivalence rearranging a `(∏ m_s) × (∏ n_s)` matrix into a `d`-way tensor with
mode dimensions `m_s * n_s` (sending `iteratedLexKronecker A` to `outerProd (V_r ∘ A)`). -/
def matrixShuffledVecEquiv (R : Type*) [Semiring R] :
    Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R ≃ₗ[R] (((s : Fin d) → Fin (m s * n s)) → R) where
  toFun A p := A (lexMultiIndexEquiv m fun s ↦ (finProdFinEquiv.symm (p s)).1)
    (lexMultiIndexEquiv n fun s ↦ (finProdFinEquiv.symm (p s)).2)
  invFun T := Matrix.of fun r c ↦ T fun s ↦
    finProdFinEquiv ((lexMultiIndexEquiv m).symm r s, (lexMultiIndexEquiv n).symm c s)
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv A := by ext r c; simp
  right_inv T := by
    funext p; dsimp only [of_apply]; simp only [Equiv.symm_apply_apply]
    congr 1; funext s; exact finProdFinEquiv.apply_symm_apply _

@[simp, grind =] theorem matrixShuffledVecEquiv_apply {R : Type*} [Semiring R]
    (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) (p : (s : Fin d) → Fin (m s * n s)) :
    matrixShuffledVecEquiv m n R A p =
      A (lexMultiIndexEquiv m fun s ↦ (finProdFinEquiv.symm (p s)).1)
        (lexMultiIndexEquiv n fun s ↦ (finProdFinEquiv.symm (p s)).2) := by rfl

@[simp, grind =] theorem matrixShuffledVecEquiv_symm_apply {R : Type*} [Semiring R]
    (T : ((s : Fin d) → Fin (m s * n s)) → R) (r : Fin (∏ s, m s)) (c : Fin (∏ s, n s)) :
    (matrixShuffledVecEquiv m n R).symm T r c = T fun s ↦
      finProdFinEquiv ((lexMultiIndexEquiv m).symm r s, (lexMultiIndexEquiv n).symm c s) := by rfl

/-- Vectorized form of `Matrix.matrixShuffledVecEquiv`, landing in `Fin (∏ s, m s * n s) → R`. -/
def matrixShuffledVecFlatEquiv (R : Type*) [Semiring R] :
    Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R ≃ₗ[R] (Fin (∏ s, m s * n s) → R) :=
  (matrixShuffledVecEquiv m n R).trans (lexVecEquiv (fun s ↦ m s * n s) R)

theorem matrixShuffledVecFlatEquiv_def (R : Type*) [Semiring R] :
    matrixShuffledVecFlatEquiv m n R =
      (matrixShuffledVecEquiv m n R).trans (lexVecEquiv (fun s ↦ m s * n s) R) := by rfl

@[simp, grind =] theorem matrixShuffledVecFlatEquiv_apply {R : Type*} [Semiring R]
    (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) (k : Fin (∏ s, m s * n s)) :
    matrixShuffledVecFlatEquiv m n R A k =
      matrixShuffledVecEquiv m n R A ((lexMultiIndexEquiv (fun s ↦ m s * n s)).symm k) := by
  rw [matrixShuffledVecFlatEquiv_def, LinearEquiv.trans_apply, lexVecEquiv_apply]

/-- Exact shuffle-permutation identity relating `kroneckerPermMatrix` acting on `V_r(A)` to
`matrixShuffledVecFlatEquiv m n R A`. -/
theorem kroneckerPermMatrix_mulVec_lexRowMatrixEquiv {R : Type*} [Semiring R]
    (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R)
    (k : Fin (∏ t, matrixModeDims m n (matrixShufflePerm d t))) :
    (kroneckerPermMatrix (matrixModeDims m n) (matrixShufflePerm d) R *ᵥ
      (lexRowMatrixEquiv (∏ s, m s) (∏ s, n s) R A ∘ finCongr (prod_matrixModeDims m n))) k =
      matrixShuffledVecFlatEquiv m n R A (finCongr (prod_matrixModeDims_comp_shuffle m n) k) := by
  rw [kroneckerPermMatrix_mulVec_apply, Function.comp_apply, lexRowMatrixEquiv_apply,
    matrixShuffledVecFlatEquiv_apply, matrixShuffledVecEquiv_apply]
  let p := (lexMultiIndexEquiv (fun t ↦ matrixModeDims m n (matrixShufflePerm d t))).symm k
  let q := Equiv.piCongrLeft (fun t ↦ Fin (matrixModeDims m n t)) (matrixShufflePerm d) p
  have hlex : lexPermEquiv (matrixModeDims m n) (matrixShufflePerm d) k =
      lexMultiIndexEquiv (matrixModeDims m n) q := by rw [lexPermEquiv_def]; rfl
  let i : (s : Fin d) → Fin (m s) := fun s ↦ finCongr (by simp) (q (finProdFinEquiv (0, s)))
  let j : (s : Fin d) → Fin (n s) := fun s ↦ finCongr (by simp) (q (finProdFinEquiv (1, s)))
  have hq : finCongr (prod_matrixModeDims m n) (lexMultiIndexEquiv (matrixModeDims m n) q) =
      finProdFinEquiv (lexMultiIndexEquiv m i, lexMultiIndexEquiv n j) := by
    ext; simp only [finCongr_apply, Fin.val_cast, lexMultiIndexEquiv_val, finProdFinEquiv_apply_val]
    rw [← (finProdFinEquiv (m := 2) (n := d)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      add_comm (∑ s, (j s).val * lexStride n s), Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ by
      rw [lexStride_matrixModeDims]; simp only [↓reduceIte, i, finCongr_apply, Fin.val_cast]; ring)
      (Finset.sum_congr rfl fun s _ ↦ by rw [lexStride_matrixModeDims]; simp [j])
  have hp : finCongr (prod_matrixModeDims_comp_shuffle m n) k =
      lexMultiIndexEquiv (fun s ↦ m s * n s) (fun s ↦ finProdFinEquiv (i s, j s)) := by
    ext; have hk := ((lexMultiIndexEquiv _).apply_symm_apply k).symm
    rw [finCongr_apply, Fin.val_cast, hk, lexMultiIndexEquiv_val, lexMultiIndexEquiv_val,
      ← (pairEquiv d).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fin.sum_univ_two, finProdFinEquiv_apply_val]
    have hqeq : ∀ b : Fin 2, (p (pairEquiv d (s, b))).val = (q (finProdFinEquiv (b, s))).val :=
      fun b ↦ ((congrArg Fin.val (Equiv.piCongrLeft_apply_apply
        (fun t ↦ Fin (matrixModeDims m n t)) (matrixShufflePerm d) p
        (pairEquiv d (s, b)))).symm).trans (fin_val_congr' q (matrixShufflePerm_pairEquiv s b))
    rw [show (p (pairEquiv d (s, 0))).val = (i s).val by simpa [i] using hqeq 0,
      show (p (pairEquiv d (s, 1))).val = (j s).val by simpa [j] using hqeq 1,
      show lexStride (fun t ↦ matrixModeDims m n (matrixShufflePerm d t)) =
        lexStride (matrixInterleaveDims m n) by rfl,
      lexStride_matrixInterleaveDims, lexStride_matrixInterleaveDims]
    simp only [↓reduceIte, one_ne_zero, one_mul]; ring
  rw [hlex, hq, Equiv.symm_apply_apply, hp, Equiv.symm_apply_apply]; simp
end ShuffleDims

section MatrixDecompRank
variable {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [CommSemiring R]
/-- `Matrix.matrixShuffledVecEquiv` sends `iteratedLexKronecker A` to `outerProd` of row
vectorizations `lexRowMatrixEquiv (m s) (n s) R (A s)`. -/
@[simp, grind =] theorem matrixShuffledVecEquiv_iteratedLexKronecker
    (A : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R) :
    matrixShuffledVecEquiv m n R (iteratedLexKronecker A) =
      outerProd (fun s ↦ lexRowMatrixEquiv (m s) (n s) R (A s)) := by
  ext p; simp only [matrixShuffledVecEquiv_apply, iteratedLexKronecker_apply_lex, outerProd_apply,
    lexRowMatrixEquiv_apply]

/-- `Matrix.matrixShuffledVecFlatEquiv` sends `iteratedLexKronecker A` to the iterated Kronecker
vector product of the row vectorizations `lexRowMatrixEquiv (m s) (n s) R (A s)`. -/
@[simp, grind =] theorem matrixShuffledVecFlatEquiv_iteratedLexKronecker
    (A : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R) :
    matrixShuffledVecFlatEquiv m n R (iteratedLexKronecker A) =
      iteratedSemiTensorVec (fun s ↦ lexRowMatrixEquiv (m s) (n s) R (A s)) := by
  rw [matrixShuffledVecFlatEquiv_def, LinearEquiv.trans_apply,
    matrixShuffledVecEquiv_iteratedLexKronecker, iteratedSemiTensorVec_def]

/-- Action of the shuffle permutation matrix on `iteratedLexKronecker A`. -/
theorem kroneckerPermMatrix_mulVec_iteratedLexKronecker
    (A : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R)
    (k : Fin (∏ t, matrixModeDims m n (matrixShufflePerm d t))) :
    (kroneckerPermMatrix (matrixModeDims m n) (matrixShufflePerm d) R *ᵥ
      (lexRowMatrixEquiv (∏ s, m s) (∏ s, n s) R (iteratedLexKronecker A) ∘
        finCongr (prod_matrixModeDims m n))) k =
      iteratedSemiTensorVec (fun s ↦ lexRowMatrixEquiv (m s) (n s) R (A s))
        (finCongr (prod_matrixModeDims_comp_shuffle m n) k) := by
  rw [kroneckerPermMatrix_mulVec_lexRowMatrixEquiv, matrixShuffledVecFlatEquiv_iteratedLexKronecker]

/-- Matrix Kronecker factorization equals shuffled-vector Kronecker factorization. -/
theorem eq_iteratedLexKronecker_iff_shuffle (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R)
    (B : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R) : A = iteratedLexKronecker B ↔
      matrixShuffledVecFlatEquiv m n R A =
        iteratedSemiTensorVec (fun s ↦ lexRowMatrixEquiv (m s) (n s) R (B s)) := by
  rw [← matrixShuffledVecFlatEquiv_iteratedLexKronecker,
    (matrixShuffledVecFlatEquiv m n R).injective.eq_iff]

/-- Matrix Kronecker factorization via the explicit `kroneckerPermMatrix` shuffle equation. -/
theorem eq_iteratedLexKronecker_iff_kroneckerPermMatrix
    (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R)
    (B : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R) :
    A = iteratedLexKronecker B ↔ kroneckerPermMatrix (matrixModeDims m n) (matrixShufflePerm d) R *ᵥ
        (lexRowMatrixEquiv (∏ s, m s) (∏ s, n s) R A ∘ finCongr (prod_matrixModeDims m n)) =
      iteratedSemiTensorVec (fun s ↦ lexRowMatrixEquiv (m s) (n s) R (B s)) ∘
        finCongr (prod_matrixModeDims_comp_shuffle m n) :=
  (eq_iteratedLexKronecker_iff_shuffle A B).trans
    ⟨fun h ↦ funext fun k ↦ by rw [kroneckerPermMatrix_mulVec_lexRowMatrixEquiv, h]; rfl,
     fun h ↦ funext fun j ↦ by
      obtain ⟨k, rfl⟩ := (finCongr (prod_matrixModeDims_comp_shuffle m n)).surjective j
      simpa only [kroneckerPermMatrix_mulVec_lexRowMatrixEquiv, Function.comp_apply] using
        congrFun h k⟩

/-- A matrix `A` is *matrix-form Kronecker decomposable* if `A = iteratedLexKronecker B`. -/
def IsMatrixKroneckerDecomposable (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) : Prop :=
  ∃ B : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R, A = iteratedLexKronecker B

theorem isMatrixKroneckerDecomposable_def :
    IsMatrixKroneckerDecomposable (m := m) (n := n) (R := R) =
      fun A ↦ ∃ B : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R,
        A = iteratedLexKronecker B := by rfl

@[grind =] theorem isMatrixKroneckerDecomposable_iff
    {A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R} : IsMatrixKroneckerDecomposable A ↔
      ∃ B : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R, A = iteratedLexKronecker B := by rfl

theorem isMatrixKroneckerDecomposable_iteratedLexKronecker
    (B : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R) :
    IsMatrixKroneckerDecomposable (iteratedLexKronecker B) := ⟨B, rfl⟩

theorem isMatrixKroneckerDecomposable_zero (hd : 0 < d) :
    IsMatrixKroneckerDecomposable (0 : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) :=
  ⟨Function.update (fun _ ↦ 0) ⟨0, hd⟩ 0, (iteratedLexKronecker_update_zero _ ⟨0, hd⟩).symm⟩

theorem isMatrixKroneckerDecomposable_smul (hd : 0 < d) (c : R)
    {A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R} (hA : IsMatrixKroneckerDecomposable A) :
    IsMatrixKroneckerDecomposable (c • A) := by
  rcases hA with ⟨B, rfl⟩; refine ⟨Function.update B ⟨0, hd⟩ (c • B ⟨0, hd⟩), ?_⟩
  rw [iteratedLexKronecker_update_smul, Function.update_eq_self]

/-- Matrix-form Kronecker decomposability is equivalent to vector-form Kronecker decomposability
of the shuffled row vectorization. -/
theorem isMatrixKroneckerDecomposable_iff_shuffled_vec
    (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) : IsMatrixKroneckerDecomposable A ↔
      IsKroneckerDecomposableVec (matrixShuffledVecFlatEquiv m n R A) :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨fun s ↦ lexRowMatrixEquiv (m s) (n s) R (B s),
     hB ▸ matrixShuffledVecFlatEquiv_iteratedLexKronecker B⟩,
   fun ⟨v, hv⟩ ↦ ⟨fun s ↦ (lexRowMatrixEquiv (m s) (n s) R).symm (v s),
     (eq_iteratedLexKronecker_iff_shuffle A _).mpr (by simpa only [LinearEquiv.apply_symm_apply]
       using hv)⟩⟩

private lemma shuffled_vec_ne_zero {A : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R}
    (hA : iteratedLexKronecker A ≠ 0) :
    iteratedSemiTensorVec (fun s ↦ lexRowMatrixEquiv (m s) (n s) R (A s)) ≠ 0 := by
  rw [← matrixShuffledVecFlatEquiv_iteratedLexKronecker]
  exact fun h ↦ hA ((map_eq_zero_iff _ (matrixShuffledVecFlatEquiv m n R).injective).mp h)

/-- Projective uniqueness of nonzero matrix-form Kronecker products over any field `K`. -/
theorem iteratedLexKronecker_eq_iff_segreScaleEquiv {K : Type*} [Field K]
    {A B : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) K} (hA : iteratedLexKronecker A ≠ 0) :
    iteratedLexKronecker A = iteratedLexKronecker B ↔ PiTensorProduct.SegreScaleEquiv K A B := by
  rw [← (matrixShuffledVecFlatEquiv m n K).injective.eq_iff,
    matrixShuffledVecFlatEquiv_iteratedLexKronecker,
    matrixShuffledVecFlatEquiv_iteratedLexKronecker,
    iteratedSemiTensorVec_eq_iff_segreScaleEquiv (shuffled_vec_ne_zero hA)]
  exact ⟨fun ⟨μ, hp, hμ⟩ ↦ ⟨μ, hp, fun s ↦ (lexRowMatrixEquiv (m s) (n s) K).injective
    (by rw [map_smul]; exact hμ s)⟩, fun ⟨μ, hp, hμ⟩ ↦ ⟨μ, hp, fun s ↦ by
      dsimp only; rw [hμ s, map_smul]⟩⟩

/-- Cross-ratio uniqueness of nonzero matrix Kronecker products over a commutative semiring
domain `R`. -/
theorem exists_domain_scale_of_iteratedLexKronecker_eq [IsDomain R]
    {A B : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R} (hA : iteratedLexKronecker A ≠ 0)
    (heq : iteratedLexKronecker A = iteratedLexKronecker B) :
    ∃ a b : Fin d → R, (∀ s, a s ≠ 0) ∧ (∀ s, b s ≠ 0) ∧
      (∏ s, a s = ∏ s, b s) ∧ ∀ s, a s • B s = b s • A s := by
  have hveq : iteratedSemiTensorVec (fun s ↦ lexRowMatrixEquiv (m s) (n s) R (A s)) =
      iteratedSemiTensorVec (fun s ↦ lexRowMatrixEquiv (m s) (n s) R (B s)) := by
    rw [← matrixShuffledVecFlatEquiv_iteratedLexKronecker,
      ← matrixShuffledVecFlatEquiv_iteratedLexKronecker, heq]
  obtain ⟨a, b, ha, hb, hp, hsc⟩ :=
    exists_domain_scale_of_iteratedSemiTensorVec_eq (shuffled_vec_ne_zero hA) hveq
  exact ⟨a, b, ha, hb, hp, fun s ↦ (lexRowMatrixEquiv (m s) (n s) R).injective
    (by rw [map_smul, map_smul]; exact hsc s)⟩

section MatRank
variable (m n : Fin d → ℕ)
/-- Extended (`ℕ∞`) matrix Kronecker rank of `A`, bridged to `Matrix.eCPRank`. -/
noncomputable def eMatrixKroneckerRank (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) : ℕ∞ :=
  eCPRank (matrixShuffledVecEquiv m n R A)

theorem eMatrixKroneckerRank_def (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) :
    eMatrixKroneckerRank m n A = eCPRank (matrixShuffledVecEquiv m n R A) := by rfl

/-- Finite (`ℕ`) matrix Kronecker rank of `A`, bridged to `Matrix.cpRank`. -/
noncomputable def matrixKroneckerRank (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) : ℕ :=
  cpRank (matrixShuffledVecEquiv m n R A)

theorem matrixKroneckerRank_def (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) :
    matrixKroneckerRank m n A = cpRank (matrixShuffledVecEquiv m n R A) := by rfl

theorem eMatrixKroneckerRank_eq_eKroneckerVecRank
    (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) : eMatrixKroneckerRank m n A =
      eKroneckerVecRank (fun s ↦ m s * n s) (matrixShuffledVecFlatEquiv m n R A) := by
  rw [eMatrixKroneckerRank_def, eKroneckerVecRank_def, matrixShuffledVecFlatEquiv_def,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem matrixKroneckerRank_eq_kroneckerVecRank (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) :
    matrixKroneckerRank m n A =
      kroneckerVecRank (fun s ↦ m s * n s) (matrixShuffledVecFlatEquiv m n R A) := by
  rw [matrixKroneckerRank_def, kroneckerVecRank_def, matrixShuffledVecFlatEquiv_def,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem eMatrixKroneckerRank_ne_top (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) :
    eMatrixKroneckerRank m n A ≠ ⊤ := eCPRank_ne_top _

@[simp, grind =] theorem coe_matrixKroneckerRank
    (A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) :
    (matrixKroneckerRank m n A : ℕ∞) = eMatrixKroneckerRank m n A := coe_cpRank_eq_eCPRank _

@[simp, grind =] theorem matrixKroneckerRank_zero :
    matrixKroneckerRank m n (0 : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R) = 0 := by
  rw [matrixKroneckerRank_def, map_zero, cpRank_zero]

@[simp, grind =] theorem matrixKroneckerRank_eq_zero_iff
    {A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R} : matrixKroneckerRank m n A = 0 ↔ A = 0 := by
  rw [matrixKroneckerRank_def, cpRank_eq_zero_iff,
    map_eq_zero_iff _ (matrixShuffledVecEquiv m n R).injective]

theorem matrixKroneckerRank_iteratedLexKronecker_le_one
    (B : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R) :
    matrixKroneckerRank m n (iteratedLexKronecker B) ≤ 1 := by
  rw [matrixKroneckerRank_def, matrixShuffledVecEquiv_iteratedLexKronecker]
  exact cpRank_outerProd_le_one _

theorem matrixKroneckerRank_iteratedLexKronecker_eq_one
    {B : (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R} (hB : iteratedLexKronecker B ≠ 0) :
    matrixKroneckerRank m n (iteratedLexKronecker B) = 1 :=
  have := matrixKroneckerRank_iteratedLexKronecker_le_one m n B
  have : matrixKroneckerRank m n (iteratedLexKronecker B) ≠ 0 :=
    mt (matrixKroneckerRank_eq_zero_iff m n).mp hB
  by omega

/-- Weighted upper-bound characterization of `Matrix.matrixKroneckerRank` (all `d : ℕ`). -/
theorem matrixKroneckerRank_le_iff_weighted {A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R}
    {r : ℕ} : matrixKroneckerRank m n A ≤ r ↔
      ∃ (c : Fin r → R) (B : Fin r → (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R),
        A = ∑ t : Fin r, c t • iteratedLexKronecker (B t) := by
  rw [matrixKroneckerRank_eq_kroneckerVecRank, kroneckerVecRank_le_iff_weighted]; constructor
  · rintro ⟨c, x, hx⟩; refine ⟨c, fun t s ↦ (lexRowMatrixEquiv (m s) (n s) R).symm (x t s), ?_⟩
    apply (matrixShuffledVecFlatEquiv m n R).injective; rw [hx, map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [map_smul, matrixShuffledVecFlatEquiv_iteratedLexKronecker]
      simp only [LinearEquiv.apply_symm_apply]
  · rintro ⟨c, B, rfl⟩; exact ⟨c, fun t s ↦ lexRowMatrixEquiv (m s) (n s) R (B t s), by
      rw [map_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
        rw [map_smul, matrixShuffledVecFlatEquiv_iteratedLexKronecker]⟩

/-- For `0 < d`, `matrixKroneckerRank m n A ≤ r` iff `A` is an unweighted sum of `r` terms. -/
theorem matrixKroneckerRank_le_iff_unweighted (hd : 0 < d)
    {A : Matrix (Fin (∏ s, m s)) (Fin (∏ s, n s)) R} {r : ℕ} : matrixKroneckerRank m n A ≤ r ↔
      ∃ B : Fin r → (s : Fin d) → Matrix (Fin (m s)) (Fin (n s)) R,
        A = ∑ t : Fin r, iteratedLexKronecker (B t) := by
  rw [matrixKroneckerRank_eq_kroneckerVecRank, kroneckerVecRank_le_iff_unweighted _ hd]; constructor
  · rintro ⟨x, hx⟩; refine ⟨fun t s ↦ (lexRowMatrixEquiv (m s) (n s) R).symm (x t s), ?_⟩
    apply (matrixShuffledVecFlatEquiv m n R).injective; rw [hx, map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [matrixShuffledVecFlatEquiv_iteratedLexKronecker]; simp only [LinearEquiv.apply_symm_apply]
  · rintro ⟨B, rfl⟩; exact ⟨fun t s ↦ lexRowMatrixEquiv (m s) (n s) R (B t s), by
      rw [map_sum]; exact Finset.sum_congr rfl fun t _ ↦
        matrixShuffledVecFlatEquiv_iteratedLexKronecker (B t)⟩
end MatRank
end MatrixDecompRank
end MatrixShuffle

/-! ### 4. Non-vacuity and sharpness witnesses -/
section Witnesses
/-- Concrete `Fin 4 → ℚ` witness verifying `vecHeadIndex` and `vecHeadVal`. -/
theorem exists_vecHeadIndex_fin_four :
    ∃ (V : Fin 4 → ℚ) (hV : V ≠ 0), vecHeadIndex V hV = 2 ∧ vecHeadVal V hV = 3 := by
  let V : Fin 4 → ℚ := ![0, 0, 3, -5]
  have hV : V ≠ 0 := fun h ↦ by have h2 := congrFun h 2; norm_num [V] at h2
  have hi : vecHeadIndex V hV = 2 := (vecHeadIndex_eq_iff hV).mpr
    ⟨by norm_num [V], fun j hj ↦ by fin_cases j <;> simp_all [V]⟩
  exact ⟨V, hV, hi, by rw [vecHeadVal_def, hi]; norm_num [V]⟩

/-- Concrete `2 × 2` decomposable witness over `ℚ` verifying MDA and `kroneckerVecRank = 1`. -/
theorem exists_isKroneckerDecomposableVec_mda_witness :
    ∃ (V : Fin (∏ _ : Fin 2, 2) → ℚ) (hV : V ≠ 0),
      IsKroneckerDecomposableVec (n := fun _ : Fin 2 ↦ 2) V ∧
      kroneckerVecRank (fun _ : Fin 2 ↦ 2) V = 1 ∧ vecHeadVal V hV = 6 ∧
      V = vecHeadVal V hV • iteratedSemiTensorVec (n := fun _ : Fin 2 ↦ 2)
        (mdaMonicFactors V hV) := by
  let x : Fin 2 → Fin 2 → ℚ | 0 => ![0, 2] | 1 => ![3, 6]
  have hV : iteratedSemiTensorVec (n := fun _ : Fin 2 ↦ 2) x ≠ 0 := fun h ↦ by
    have h2 := congrFun h (lexMultiIndexEquiv (fun _ : Fin 2 ↦ 2) ![1, 0])
    rw [iteratedSemiTensorVec_lexMultiIndexEquiv, Fin.prod_univ_two] at h2; norm_num [x] at h2
  have hi0 : vecHeadIndex (x 0) (ne_zero_of_iteratedSemiTensorVec_ne_zero hV 0) = 1 :=
    (vecHeadIndex_eq_iff _).mpr ⟨by norm_num [x], fun j hj ↦ by fin_cases j <;> simp_all [x]⟩
  have hi1 : vecHeadIndex (x 1) (ne_zero_of_iteratedSemiTensorVec_ne_zero hV 1) = 0 :=
    (vecHeadIndex_eq_iff _).mpr ⟨by norm_num [x], fun j hj ↦ by fin_cases j <;> simp_all⟩
  exact ⟨_, hV, ⟨x, rfl⟩, kroneckerVecRank_iteratedSemiTensorVec_eq_one _ hV, by
      rw [vecHeadVal_iteratedSemiTensorVec hV, Fin.prod_univ_two, vecHeadVal_def, vecHeadVal_def,
        hi0, hi1]; norm_num [x],
    (isKroneckerDecomposableVec_iff_mda (by decide) hV).mp ⟨x, rfl⟩⟩

/-- Negative witness: `2 × 2` identity vector has rank `2`, is indecomposable, and fails MDA. -/
theorem exists_not_isKroneckerDecomposableVec_id_fin_two :
    ∃ (V : Fin (∏ s : Fin 2, (![2, 2] : Fin 2 → ℕ) s) → ℝ) (hV : V ≠ 0),
      kroneckerVecRank ![2, 2] V = 2 ∧ ¬ IsKroneckerDecomposableVec (n := ![2, 2]) V ∧
      V ≠ vecHeadVal V hV • iteratedSemiTensorVec (n := ![2, 2]) (mdaMonicFactors V hV) := by
  let V := lexVecEquiv ![2, 2] ℝ idTensorFinTwo
  have hr : kroneckerVecRank ![2, 2] V = 2 := by
    rw [kroneckerVecRank_def]; simp only [V, LinearEquiv.symm_apply_apply]
    exact cpRank_idTensorFinTwo
  have hV : V ≠ 0 := fun h ↦ by have := (kroneckerVecRank_eq_zero_iff ![2, 2]).mpr h; omega
  have hn : ¬ IsKroneckerDecomposableVec (n := ![2, 2]) V := fun ⟨x, hx⟩ ↦ by
    have := kroneckerVecRank_iteratedSemiTensorVec_le_one ![2, 2] x; rw [← hx, hr] at this; omega
  exact ⟨V, hV, hr, hn, fun hm ↦ hn ((isKroneckerDecomposableVec_iff_mda (by decide) hV).mpr hm)⟩

/-- Sharpness witness for span uniqueness: dropping `≠ 0` allows distinct factor spans. -/
theorem exists_span_range_ne_of_zero_iteratedSemiTensorVec :
    ∃ x y : Fin 2 → Fin 2 → ℚ, iteratedSemiTensorVec (n := fun _ ↦ 2) x = 0 ∧
      iteratedSemiTensorVec (n := fun _ ↦ 2) y = 0 ∧
      Submodule.span ℚ (Set.range x) ≠ Submodule.span ℚ (Set.range y) := by
  let x : Fin 2 → Fin 2 → ℚ | 0 => 0 | 1 => ![1, 0]
  let y : Fin 2 → Fin 2 → ℚ | 0 => 0 | 1 => ![0, 1]
  have hz : ∀ z : Fin 2 → Fin 2 → ℚ, z 0 = 0 → iteratedSemiTensorVec (n := fun _ ↦ 2) z = 0 :=
    fun z h0 ↦ funext fun k ↦ (iteratedSemiTensorVec_apply z k).trans <|
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (congrFun h0 _)
  refine ⟨x, y, hz x rfl, hz y rfl, fun heq ↦ ?_⟩
  have hmem : (![1, 0] : Fin 2 → ℚ) ∈ Submodule.span ℚ (Set.range y) := by
    rw [← heq]; exact Submodule.subset_span ⟨1, rfl⟩
  have hsub : Submodule.span ℚ (Set.range y) ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (0 : Fin 2)) :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [y]
  have hv0 : (![1, 0] : Fin 2 → ℚ) 0 = 0 := hsub hmem; norm_num at hv0

/-- Sharpness witness at `d = 0`: `fun _ ↦ 2` has `kroneckerVecRank = 1` (no `Nat.sInf ∅ = 0` bug)
and satisfies weighted MDA, yet is NOT unweighted Kronecker decomposable (`0 < d` sharp). -/
theorem exists_zero_dim_weighted_not_unweighted :
    ∃ (V : Fin (∏ s : Fin 0, (Fin.elim0 : Fin 0 → ℕ) s) → ℚ) (hV : V ≠ 0),
      kroneckerVecRank (Fin.elim0 : Fin 0 → ℕ) V = 1 ∧
      V = vecHeadVal V hV • iteratedSemiTensorVec (n := Fin.elim0) (mdaMonicFactors V hV) ∧
      ¬ IsKroneckerDecomposableVec (n := Fin.elim0) V := by
  let V : Fin (∏ s : Fin 0, (Fin.elim0 : Fin 0 → ℕ) s) → ℚ := fun _ ↦ 2
  have hV : V ≠ 0 := fun h ↦ by have h0 := congrFun h ⟨0, by simp⟩; norm_num [V] at h0
  have hmda := (exists_smul_iteratedSemiTensorVec_iff_mda hV).mp
    ⟨2, fun s ↦ Fin.elim0 s, by ext k; simp [V, iteratedSemiTensorVec_zero_dim]⟩
  exact ⟨V, hV, (kroneckerVecRank_eq_one_iff_mda hV).mpr hmda, hmda, fun ⟨x, hx⟩ ↦ by
    have h0 := congrFun hx ⟨0, by simp⟩; rw [iteratedSemiTensorVec_zero_dim] at h0
    norm_num [V] at h0⟩

/-- Matrix-form Kronecker rank witnesses on `4 × 4` rational matrices: rank `1` vs rank `2`. -/
theorem exists_matrixKroneckerRank_witnesses :
    (∃ A : Matrix (Fin (∏ _ : Fin 2, 2)) (Fin (∏ _ : Fin 2, 2)) ℚ,
      IsMatrixKroneckerDecomposable (m := fun _ ↦ 2) (n := fun _ ↦ 2) A ∧
      matrixKroneckerRank (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2) A = 1) ∧
    (∃ M : Matrix (Fin (∏ _ : Fin 2, 2)) (Fin (∏ _ : Fin 2, 2)) ℚ,
      ¬ IsMatrixKroneckerDecomposable (m := fun _ ↦ 2) (n := fun _ ↦ 2) M ∧
      matrixKroneckerRank (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2) M = 2) := by
  constructor
  · let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := fun _ ↦ 1
    have hB : iteratedLexKronecker (m := fun _ ↦ 2) (n := fun _ ↦ 2) B ≠ 0 := fun h ↦ by
      have h0 := congrFun (congrFun h (lexMultiIndexEquiv _ 0)) (lexMultiIndexEquiv _ 0)
      rw [iteratedLexKronecker_apply_lex] at h0; simp [B] at h0
    exact ⟨iteratedLexKronecker B, ⟨B, rfl⟩,
      matrixKroneckerRank_iteratedLexKronecker_eq_one (fun _ ↦ 2) (fun _ ↦ 2) hB⟩
  · let E : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℚ :=
      fun t _ ↦ Matrix.of fun i j ↦ if i = t ∧ j = t then 1 else 0
    let M := iteratedLexKronecker (m := fun _ ↦ 2) (n := fun _ ↦ 2) (E 0) +
      iteratedLexKronecker (m := fun _ ↦ 2) (n := fun _ ↦ 2) (E 1)
    have hle : matrixKroneckerRank (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2) M ≤ 2 :=
      (matrixKroneckerRank_le_iff_unweighted _ _ (by decide)).mpr ⟨E, by rw [Fin.sum_univ_two]⟩
    have hnot1 : ¬ matrixKroneckerRank (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2) M ≤ 1 := by
      rw [matrixKroneckerRank_le_iff_weighted]; rintro ⟨c, B, hM⟩
      have ev : ∀ a b : Fin 2, c 0 * (B 0 0 a a * B 0 1 b b) = if a = b then 1 else 0 :=
        fun a b ↦ by
          have h := congrFun (congrFun hM (lexMultiIndexEquiv (fun _ : Fin 2 ↦ 2) ![a, b]))
            (lexMultiIndexEquiv (fun _ : Fin 2 ↦ 2) ![a, b])
          fin_cases a <;> fin_cases b <;>
            simpa [M, E, Fin.sum_univ_one, Fin.prod_univ_two] using h.symm
      have hm : (c 0 * (B 0 0 0 0 * B 0 1 0 0)) * (c 0 * (B 0 0 1 1 * B 0 1 1 1)) =
          (c 0 * (B 0 0 0 0 * B 0 1 1 1)) * (c 0 * (B 0 0 1 1 * B 0 1 0 0)) := by ring
      simp only [ev] at hm; norm_num at hm
    exact ⟨M, fun ⟨B, hMB⟩ ↦ hnot1 (hMB ▸ matrixKroneckerRank_iteratedLexKronecker_le_one _ _ B),
      by omega⟩
end Witnesses
end Matrix
