module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keishi Sando, Hideitsu Hino, "Complex
   non-backtracking matrix for directed graphs", arXiv:2507.12503 (v2),
   https://arxiv.org/abs/2507.12503, DOI: https://doi.org/10.1093/comnet/cnaf012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12503.Matrices
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

import PaperLib.Combinatorics.GraphCurvature.WeightedForman

/-!
# Linearized Belief Propagation, Digraph Non-Backtracking Bridges, and Log-Ratio Reduction

Linearized belief-propagation message reshaping, Kronecker–Sylvester equivalence, explicit bridges
between neighborhood message updates on loopless directed graphs and the non-backtracking and
complex non-backtracking matrices $B$ and $B_\alpha$, and Appendix B derivation of the linearized
update from the auxiliary external field and pairwise log-ratio equations under standard Lean
axioms.

## Main declarations

- **Reshaping and Kronecker–Sylvester equivalence**:
  `bpMat`, `bpMatLinearEquiv`, `bpMat_kroneckerMap_mulVec`, `eq_kroneckerMap_mulVec_iff_bpMat_eq`,
  `bpMat_mul_transpose_eq_diagonal_mul`, `mul_bpMat_mul_transpose_eq_mul_diagonal_mul`,
  `eq_kroneckerMap_mulVec_iff_bpMat_eq_mul_diagonal_mul`.
- **Digraph non-backtracking and CNBT bridges**:
  `bp_neighborhood_sum_eq_kroneckerMap_transpose_mulVec`,
  `bp_neighborhood_fixedPoint_iff_kroneckerMap_transpose`,
  `bp_neighborhood_sum_symm_eq_kroneckerMap_mulVec`,
  `bp_neighborhood_fixedPoint_iff_kroneckerMap_symm`,
  `bp_neighborhood_fixedPoint_iff_bpMat_symm_eq`,
  `nonBacktrackingMatrix_mul_bpMat_mul_transpose_eq_complexNonBacktrackingMatrix_mul`,
  `eq_kroneckerMap_nonBacktrackingMatrix_iff_bpMat_eq_complexNonBacktrackingMatrix_mul`,
  `nonBacktrackingMatrix_mul_bpMat_mul_transpose_eq_smul_complexNonBacktrackingMatrix_mul`,
  `eq_kroneckerMap_nonBacktrackingMatrix_iff_bpMat_eq_smul_complexNonBacktrackingMatrix_mul`.
- **Auxiliary external field and pairwise log-ratio reduction**:
  `bpExternalField`, `bpExternalField_eq_of_uniform`, `bpExternalField_card_eq_of_uniform`,
  `bpExternalField_const_of_uniform`, `bp_linearized_delta_eq_of_pairwise_log_ratio`,
  `bp_linearized_delta_eq_of_bpExternalField`,
  `bp_pairwise_log_ratio_implies_kronecker_delta_eq`,
  `bp_linearized_delta_eq_of_literal_pairwise_log_ratio`,
  `bp_literal_pairwise_log_ratio_counterexample`,
  `not_forall_bp_literal_pairwise_log_ratio_implies_kronecker_delta_eq`,
  `bp_pairwise_log_ratio_nonvacuity`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v2`, `main.tex`
  (Section 4.4, Eq. (8), lines 776–822, 847–855; and Appendix B, lines 1023–1066).

## Formalization Notes

- **Pairwise log-ratio equation in Appendix B (`main.tex`, lines 1060–1066, `arXiv:2507.12503v2`)**:
  Under the standing uniform-prior and constant-degree assumptions (`ν_{w→u}(d) = 1/K + δ_{w→u}(d)`
  with `∑_d c_{ad} = c`), the neighbor sum in `Eq. (9)` (`main.tex`, line 1053) expands as
  `∑_d c_{ad} ν_{w→u}(d) = c / K + ∑_d c_{ad} δ_{w→u}(d)`. Linearizing `log(C + x) ≈ log C + x/C`
  around `C = c / K` therefore yields the coefficient `(K / c) * (c_{ad} - c_{bd}) δ_{w→u}(d)`
  rather than the printed `(1 / c) * (c_{ad} - c_{bd}) δ_{w→u}(d)` in `main.tex`, lines 1062–1064.
  Keeping the literal printed `1 / c` factor misses a factor of `K` and leads to
  `δ_{u→v}(a) = (1 / K) * ∑_{w ∈ N_u \ {v}} ∑_d (c_{ad} / c) δ_{w→u}(d)`
  (`bp_linearized_delta_eq_of_literal_pairwise_log_ratio`), which fails to recover `Eq. (8)`
  (`main.tex`, line 818; refuted in `bp_literal_pairwise_log_ratio_counterexample` and
  `not_forall_bp_literal_pairwise_log_ratio_implies_kronecker_delta_eq`). Restoring the exact
  `(K / c)` factor (together with the constant column-sum condition `∑_b c_{bd} = c` alongside
  `∑_b c_{ab} = c` when summing over `b ≠ a`) in `bp_linearized_delta_eq_of_pairwise_log_ratio`
  and `bp_pairwise_log_ratio_implies_kronecker_delta_eq` recovers `Eq. (8)`
  (`bp_pairwise_log_ratio_nonvacuity`).
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function
open scoped BigOperators Kronecker Matrix

/-! ### 1. Belief-Propagation Reshaping and Kronecker–Sylvester Equivalence -/

section BPReshape

variable {Cluster Edge R : Type*}

/-- Reshapes a cluster-edge stacked vector `δ : Cluster × Edge → R` into an `Edge × Cluster`
matrix $\mathrm{mat}(\bm{\delta})$ with `(e, a)`-entry `δ (a, e)`. -/
def bpMat (δ : Cluster × Edge → R) : Matrix Edge Cluster R :=
  Matrix.of fun e a ↦ δ (a, e)

/-- Unapplied definitional formula for `bpMat`. -/
theorem bpMat_def :
    (bpMat : (Cluster × Edge → R) → Matrix Edge Cluster R) =
      fun δ ↦ Matrix.of fun e a ↦ δ (a, e) := by rfl

@[simp, grind =]
theorem bpMat_apply (δ : Cluster × Edge → R) (e : Edge) (a : Cluster) :
    bpMat δ e a = δ (a, e) := by rfl

@[simp, grind =]
theorem vec_bpMat (δ : Cluster × Edge → R) : (bpMat δ).vec = δ := by rfl

@[simp, grind =]
theorem bpMat_vec (M : Matrix Edge Cluster R) : bpMat M.vec = M := by rfl

/-- Injectivity of the reshaping map `bpMat`. -/
theorem bpMat_injective :
    Function.Injective (bpMat : (Cluster × Edge → R) → Matrix Edge Cluster R) := by
  intro _ _ h
  exact congrArg Matrix.vec h

@[simp]
theorem bpMat_inj {δ₁ δ₂ : Cluster × Edge → R} : bpMat δ₁ = bpMat δ₂ ↔ δ₁ = δ₂ :=
  bpMat_injective.eq_iff

@[simp, grind =]
theorem bpMat_zero [Zero R] : bpMat (0 : Cluster × Edge → R) = 0 := by rfl

@[simp, grind =]
theorem bpMat_add [Add R] (δ₁ δ₂ : Cluster × Edge → R) :
    bpMat (δ₁ + δ₂) = bpMat δ₁ + bpMat δ₂ := by rfl

@[simp, grind =]
theorem bpMat_sub [Sub R] (δ₁ δ₂ : Cluster × Edge → R) :
    bpMat (δ₁ - δ₂) = bpMat δ₁ - bpMat δ₂ := by rfl

@[simp, grind =]
theorem bpMat_neg [Neg R] (δ : Cluster × Edge → R) : bpMat (-δ) = -bpMat δ := by rfl

@[simp, grind =]
theorem bpMat_smul {S : Type*} [SMul S R] (c : S) (δ : Cluster × Edge → R) :
    bpMat (c • δ) = c • bpMat δ := by rfl

/-- `bpMat` bundled as an `R`-linear equivalence `(Cluster × Edge → R) ≃ₗ[R]
Matrix Edge Cluster R` with inverse `Matrix.vec`. -/
def bpMatLinearEquiv (R Cluster Edge : Type*) [Semiring R] :
    (Cluster × Edge → R) ≃ₗ[R] Matrix Edge Cluster R where
  toFun := bpMat
  invFun := Matrix.vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `bpMatLinearEquiv`. -/
theorem bpMatLinearEquiv_def (R Cluster Edge : Type*) [Semiring R] :
    bpMatLinearEquiv R Cluster Edge =
      { toFun := bpMat, invFun := Matrix.vec,
        map_add' := bpMat_add, map_smul' := bpMat_smul,
        left_inv := vec_bpMat, right_inv := bpMat_vec } := by rfl

@[simp, grind =]
theorem bpMatLinearEquiv_apply [Semiring R] (δ : Cluster × Edge → R) :
    bpMatLinearEquiv R Cluster Edge δ = bpMat δ := by rfl

@[simp, grind =]
theorem bpMatLinearEquiv_symm_apply [Semiring R] (M : Matrix Edge Cluster R) :
    (bpMatLinearEquiv R Cluster Edge).symm M = M.vec := by rfl

end BPReshape

section BPKronecker

variable {Cluster Edge R : Type*} [CommSemiring R] [Fintype Cluster] [Fintype Edge]

/-- Reshaping `(T ⊗ B) δ` via `bpMat` produces `B * bpMat δ * Tᵀ`. -/
theorem bpMat_kroneckerMap_mulVec (T : Matrix Cluster Cluster R) (B : Matrix Edge Edge R)
    (δ : Cluster × Edge → R) :
    bpMat (Matrix.kroneckerMap (· * ·) T B *ᵥ δ) = B * bpMat δ * Tᵀ := by
  have h := Matrix.kronecker_mulVec_vec B (bpMat δ) T
  change Matrix.kroneckerMap (· * ·) T B *ᵥ (bpMat δ).vec = (B * bpMat δ * Tᵀ).vec at h
  rw [vec_bpMat] at h
  rw [h, bpMat_vec]

/-- Fixed-point equivalence between the Kronecker linear system
`δ = kroneckerMap (· * ·) T B *ᵥ δ` and the Sylvester equation `bpMat δ = B * bpMat δ * Tᵀ`. -/
theorem eq_kroneckerMap_mulVec_iff_bpMat_eq (T : Matrix Cluster Cluster R)
    (B : Matrix Edge Edge R) (δ : Cluster × Edge → R) :
    δ = Matrix.kroneckerMap (· * ·) T B *ᵥ δ ↔ bpMat δ = B * bpMat δ * Tᵀ := by
  rw [← bpMat_inj, bpMat_kroneckerMap_mulVec]

/-- When each row `i` of `bpMat δ` is a right eigenvector of `T` with eigenvalue `μ i`, right
multiplication by `Tᵀ` equals left multiplication by `diagonal μ`. -/
theorem bpMat_mul_transpose_eq_diagonal_mul [DecidableEq Edge]
    (T : Matrix Cluster Cluster R) (δ : Cluster × Edge → R) (μ : Edge → R)
    (hrow : ∀ i : Edge, T *ᵥ (fun a ↦ bpMat δ i a) = μ i • (fun a ↦ bpMat δ i a)) :
    bpMat δ * Tᵀ = Matrix.diagonal μ * bpMat δ := by
  ext i a
  have hi := congrFun (hrow i) a
  simp only [Matrix.mulVec, dotProduct, bpMat_apply, Pi.smul_apply, smul_eq_mul] at hi
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [bpMat_apply, Matrix.transpose_apply]
  rw [← hi]
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- Row-eigenvector diagonalization: if every row `i` of `bpMat δ` satisfies
`T *ᵥ (bpMat δ i) = μ i • (bpMat δ i)`, then `B * bpMat δ * Tᵀ = B * diagonal μ * bpMat δ`. -/
theorem mul_bpMat_mul_transpose_eq_mul_diagonal_mul [DecidableEq Edge]
    (T : Matrix Cluster Cluster R) (B : Matrix Edge Edge R)
    (δ : Cluster × Edge → R) (μ : Edge → R)
    (hrow : ∀ i : Edge, T *ᵥ (fun a ↦ bpMat δ i a) = μ i • (fun a ↦ bpMat δ i a)) :
    B * bpMat δ * Tᵀ = B * Matrix.diagonal μ * bpMat δ := by
  rw [Matrix.mul_assoc, bpMat_mul_transpose_eq_diagonal_mul T δ μ hrow, ← Matrix.mul_assoc]

/-- Under the row-eigenvector hypothesis `T *ᵥ (bpMat δ i) = μ i • (bpMat δ i)` for all `i`,
the Kronecker fixed-point equation `δ = kroneckerMap (· * ·) T B *ᵥ δ` is equivalent to
`bpMat δ = B * diagonal μ * bpMat δ`. -/
theorem eq_kroneckerMap_mulVec_iff_bpMat_eq_mul_diagonal_mul [DecidableEq Edge]
    (T : Matrix Cluster Cluster R) (B : Matrix Edge Edge R)
    (δ : Cluster × Edge → R) (μ : Edge → R)
    (hrow : ∀ i : Edge, T *ᵥ (fun a ↦ bpMat δ i a) = μ i • (fun a ↦ bpMat δ i a)) :
    δ = Matrix.kroneckerMap (· * ·) T B *ᵥ δ ↔
      bpMat δ = B * Matrix.diagonal μ * bpMat δ := by
  rw [eq_kroneckerMap_mulVec_iff_bpMat_eq,
    mul_bpMat_mul_transpose_eq_mul_diagonal_mul T B δ μ hrow]

end BPKronecker

/-! ### 2. Digraph Non-Backtracking and Complex Non-Backtracking Bridges -/

section DigraphNBTBridges

private lemma sum_erase_mixedNeighborFinset_eq_transpose_nonBacktrackingMatrix_mulVec
    {V S : Type*} [Fintype V] [DecidableEq V] [Semiring S]
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj] (hG : G.IsLoopless)
    (φ : G.toSimpleGraphInclusive.Dart → S) (f : G.toSimpleGraphInclusive.Dart) :
    (∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
      if hw : G.toSimpleGraphInclusive.Adj w f.fst then φ ⟨(w, f.fst), hw⟩ else 0) =
      ((nonBacktrackingMatrix G.toSimpleGraphInclusive S)ᵀ *ᵥ φ) f := by
  rw [isLoopless_mixedNeighborFinset_eq hG f.fst]
  have hrhs : ((nonBacktrackingMatrix G.toSimpleGraphInclusive S)ᵀ *ᵥ φ) f =
      ∑ d ∈ univ.filter
          (fun d : G.toSimpleGraphInclusive.Dart ↦ d.snd = f.fst ∧ d.fst ≠ f.snd), φ d := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      nonBacktrackingMatrix_apply_fst_snd, ite_mul, one_mul, zero_mul, Finset.sum_ite,
      Finset.sum_const_zero, add_zero]
  rw [hrhs]
  refine Finset.sum_bij
    (fun w hw ↦
      ⟨(w, f.fst),
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hw).2).symm⟩)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_erase.mp hw).1⟩)
    (fun _ _ _ _ h ↦ congrArg (fun d : G.toSimpleGraphInclusive.Dart ↦ d.fst) h)
    (fun d hd ↦ ?_)
    (fun w hw ↦ ?_)
  · rcases Finset.mem_filter.mp hd with ⟨_, hsnd, hne⟩
    refine ⟨d.fst, Finset.mem_erase.mpr ⟨hne,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hsnd ▸ d.adj).symm⟩, ?_⟩
    ext <;> simp [hsnd]
  · have hadj : G.toSimpleGraphInclusive.Adj w f.fst :=
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hw).2).symm
    split_ifs
    rfl

/-- On a finite loopless digraph `G`, the neighborhood linearized BP update sum at dart `f` and
cluster `a` equals the `(a, f)`-component of `(T ⊗ Bᵀ) *ᵥ δ_fwd`, where `B` is
`nonBacktrackingMatrix G.toSimpleGraphInclusive S` and `δ_fwd (b, d) = δ_msg d b`. -/
theorem bp_neighborhood_sum_eq_kroneckerMap_transpose_mulVec
    {V Cluster S : Type*} [Fintype V] [DecidableEq V] [Fintype Cluster] [CommSemiring S]
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj] (hG : G.IsLoopless)
    (T : Matrix Cluster Cluster S) (δ_msg : G.toSimpleGraphInclusive.Dart → Cluster → S)
    (f : G.toSimpleGraphInclusive.Dart) (a : Cluster) :
    (∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
      ∑ b : Cluster, T a b *
        (if hw : G.toSimpleGraphInclusive.Adj w f.fst then δ_msg ⟨(w, f.fst), hw⟩ b else 0)) =
      (Matrix.kroneckerMap (· * ·) T (nonBacktrackingMatrix G.toSimpleGraphInclusive S)ᵀ *ᵥ
        fun p : Cluster × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2 p.1) (a, f) := by
  rw [Finset.sum_comm]
  have hinner : ∀ b : Cluster,
      (∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
        T a b * (if hw : G.toSimpleGraphInclusive.Adj w f.fst then
          δ_msg ⟨(w, f.fst), hw⟩ b else 0)) =
        T a b * (((nonBacktrackingMatrix G.toSimpleGraphInclusive S)ᵀ *ᵥ
          fun d ↦ δ_msg d b) f) := fun b ↦ by
    rw [← Finset.mul_sum,
      sum_erase_mixedNeighborFinset_eq_transpose_nonBacktrackingMatrix_mulVec G hG
        (fun d ↦ δ_msg d b) f]
  simp_rw [hinner]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.mul_sum, mul_assoc]

/-- Forward-dart fixed-point equivalence: a message family `δ_msg` satisfies the neighborhood
linearized BP update on all darts and clusters if and only if `(b, d) ↦ δ_msg d b` is a fixed
point of `T ⊗ Bᵀ`. -/
theorem bp_neighborhood_fixedPoint_iff_kroneckerMap_transpose
    {V Cluster S : Type*} [Fintype V] [DecidableEq V] [Fintype Cluster] [CommSemiring S]
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj] (hG : G.IsLoopless)
    (T : Matrix Cluster Cluster S) (δ_msg : G.toSimpleGraphInclusive.Dart → Cluster → S) :
    (∀ (f : G.toSimpleGraphInclusive.Dart) (a : Cluster),
      δ_msg f a = ∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
        ∑ b : Cluster, T a b *
          (if hw : G.toSimpleGraphInclusive.Adj w f.fst then δ_msg ⟨(w, f.fst), hw⟩ b else 0)) ↔
      (fun p : Cluster × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2 p.1) =
        Matrix.kroneckerMap (· * ·) T (nonBacktrackingMatrix G.toSimpleGraphInclusive S)ᵀ *ᵥ
          fun p : Cluster × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2 p.1 := by
  conv_rhs => rw [funext_iff, Prod.forall, forall_comm]
  refine forall_congr' fun f ↦ forall_congr' fun a ↦ ?_
  rw [bp_neighborhood_sum_eq_kroneckerMap_transpose_mulVec G hG T δ_msg f a]

/-- Reversed-dart evaluation via `SimpleGraph.dartSymmEquiv` and
`nonBacktrackingMatrix_symm_eq_transpose`: for any dart `e` (indexing message $\delta_{e^{-1}}$),
the neighborhood linearized BP sum at `e.symm` equals the `(a, e)`-component of
`(T ⊗ B) *ᵥ (fun p ↦ δ_msg p.2.symm p.1)`. -/
theorem bp_neighborhood_sum_symm_eq_kroneckerMap_mulVec
    {V Cluster S : Type*} [Fintype V] [DecidableEq V] [Fintype Cluster] [CommSemiring S]
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj] (hG : G.IsLoopless)
    (T : Matrix Cluster Cluster S) (δ_msg : G.toSimpleGraphInclusive.Dart → Cluster → S)
    (e : G.toSimpleGraphInclusive.Dart) (a : Cluster) :
    (∑ w ∈ (mixedNeighborFinset G e.symm.fst).erase e.symm.snd,
      ∑ b : Cluster, T a b *
        (if hw : G.toSimpleGraphInclusive.Adj w e.symm.fst then
          δ_msg ⟨(w, e.symm.fst), hw⟩ b else 0)) =
      (Matrix.kroneckerMap (· * ·) T (nonBacktrackingMatrix G.toSimpleGraphInclusive S) *ᵥ
        fun p : Cluster × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2.symm p.1) (a, e) := by
  rw [bp_neighborhood_sum_eq_kroneckerMap_transpose_mulVec G hG T δ_msg e.symm a]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Equiv.sum_comp (SimpleGraph.dartSymmEquiv G.toSimpleGraphInclusive)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [SimpleGraph.dartSymmEquiv_apply,
    ← nonBacktrackingMatrix_symm_eq_transpose G.toSimpleGraphInclusive S e.symm d.symm,
    SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm]

/-- Reversed-dart fixed-point equivalence: under reversed-dart
message indexing `δ_rev (a, e) = δ_msg e.symm a`, the neighborhood linearized BP update holds on
all darts and clusters if and only if `δ_rev = (T ⊗ B) *ᵥ δ_rev` with the exact non-backtracking
matrix `B = nonBacktrackingMatrix G.toSimpleGraphInclusive S`. -/
theorem bp_neighborhood_fixedPoint_iff_kroneckerMap_symm
    {V Cluster S : Type*} [Fintype V] [DecidableEq V] [Fintype Cluster] [CommSemiring S]
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj] (hG : G.IsLoopless)
    (T : Matrix Cluster Cluster S) (δ_msg : G.toSimpleGraphInclusive.Dart → Cluster → S) :
    (∀ (f : G.toSimpleGraphInclusive.Dart) (a : Cluster),
      δ_msg f a = ∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
        ∑ b : Cluster, T a b *
          (if hw : G.toSimpleGraphInclusive.Adj w f.fst then δ_msg ⟨(w, f.fst), hw⟩ b else 0)) ↔
      (fun p : Cluster × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2.symm p.1) =
        Matrix.kroneckerMap (· * ·) T (nonBacktrackingMatrix G.toSimpleGraphInclusive S) *ᵥ
          fun p : Cluster × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2.symm p.1 := by
  conv_rhs => rw [funext_iff, Prod.forall, forall_comm]
  simp_rw [← bp_neighborhood_sum_symm_eq_kroneckerMap_mulVec G hG T δ_msg]
  have h := Equiv.forall_congr_left (SimpleGraph.dartSymmEquiv G.toSimpleGraphInclusive)
    (p := fun f ↦ ∀ a : Cluster, δ_msg f a =
      ∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd, ∑ b : Cluster, T a b *
        if hw : G.toSimpleGraphInclusive.Adj w f.fst then
          δ_msg ⟨(w, f.fst), hw⟩ b else 0)
  simp_rw [SimpleGraph.dartSymmEquiv_symm, SimpleGraph.dartSymmEquiv_apply] at h
  exact h

/-- Sylvester matrix form of `bp_neighborhood_fixedPoint_iff_kroneckerMap_symm`: the neighborhood
linearized BP update holds on all darts and clusters if and only if
`bpMat δ_rev = B * bpMat δ_rev * Tᵀ` for `δ_rev (a, e) = δ_msg e.symm a`. -/
theorem bp_neighborhood_fixedPoint_iff_bpMat_symm_eq
    {V Cluster S : Type*} [Fintype V] [DecidableEq V] [Fintype Cluster] [CommSemiring S]
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj] (hG : G.IsLoopless)
    (T : Matrix Cluster Cluster S) (δ_msg : G.toSimpleGraphInclusive.Dart → Cluster → S) :
    (∀ (f : G.toSimpleGraphInclusive.Dart) (a : Cluster),
      δ_msg f a = ∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
        ∑ b : Cluster, T a b *
          (if hw : G.toSimpleGraphInclusive.Adj w f.fst then δ_msg ⟨(w, f.fst), hw⟩ b else 0)) ↔
      bpMat (fun p : Cluster × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2.symm p.1) =
        nonBacktrackingMatrix G.toSimpleGraphInclusive S *
          bpMat (fun p : Cluster × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2.symm p.1) * Tᵀ := by
  rw [bp_neighborhood_fixedPoint_iff_kroneckerMap_symm G hG T δ_msg,
    eq_kroneckerMap_mulVec_iff_bpMat_eq]

/-- Row-eigenvector bridge to `complexNonBacktrackingMatrix G α`: when every row `e` of `bpMat δ`
is a right eigenvector of `T` with eigenvalue `dartWeight G α e`, the product `B * bpMat δ * Tᵀ`
simplifies directly to `complexNonBacktrackingMatrix G α * bpMat δ`. -/
theorem nonBacktrackingMatrix_mul_bpMat_mul_transpose_eq_complexNonBacktrackingMatrix_mul
    {V Cluster : Type*} [Fintype Cluster] (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] (α : ℂ)
    (T : Matrix Cluster Cluster ℂ) (δ : Cluster × G.toSimpleGraphInclusive.Dart → ℂ)
    (hrow : ∀ e : G.toSimpleGraphInclusive.Dart,
      T *ᵥ (fun a ↦ bpMat δ e a) = dartWeight G α e • (fun a ↦ bpMat δ e a)) :
    nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ * bpMat δ * Tᵀ =
      complexNonBacktrackingMatrix G α * bpMat δ := by
  classical
  rw [mul_bpMat_mul_transpose_eq_mul_diagonal_mul T
    (nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ) δ (dartWeight G α) hrow]
  congr 1
  ext e f
  rw [Matrix.mul_diagonal, complexNonBacktrackingMatrix_apply]

/-- Fixed-point bridge to `complexNonBacktrackingMatrix G α`: when every row `e` of `bpMat δ` is
a right eigenvector of `T` with eigenvalue `dartWeight G α e`, the Kronecker fixed-point equation
`δ = (T ⊗ B) *ᵥ δ` is equivalent to `bpMat δ = complexNonBacktrackingMatrix G α * bpMat δ`. -/
theorem eq_kroneckerMap_nonBacktrackingMatrix_iff_bpMat_eq_complexNonBacktrackingMatrix_mul
    {V Cluster : Type*} [Fintype Cluster] (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] (α : ℂ)
    (T : Matrix Cluster Cluster ℂ) (δ : Cluster × G.toSimpleGraphInclusive.Dart → ℂ)
    (hrow : ∀ e : G.toSimpleGraphInclusive.Dart,
      T *ᵥ (fun a ↦ bpMat δ e a) = dartWeight G α e • (fun a ↦ bpMat δ e a)) :
    δ = Matrix.kroneckerMap (· * ·) T
        (nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ) *ᵥ δ ↔
      bpMat δ = complexNonBacktrackingMatrix G α * bpMat δ := by
  rw [eq_kroneckerMap_mulVec_iff_bpMat_eq,
    nonBacktrackingMatrix_mul_bpMat_mul_transpose_eq_complexNonBacktrackingMatrix_mul G α T δ hrow]

/-- Scalar-scaled row-eigenvector bridge to `complexNonBacktrackingMatrix G α`: when every row
`e` of `bpMat δ` has eigenvalue `c * dartWeight G α e` for a common scalar `c : ℂ`, the product
`B * bpMat δ * Tᵀ` equals `c • (complexNonBacktrackingMatrix G α * bpMat δ)`. -/
theorem nonBacktrackingMatrix_mul_bpMat_mul_transpose_eq_smul_complexNonBacktrackingMatrix_mul
    {V Cluster : Type*} [Fintype Cluster] (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] (α c : ℂ)
    (T : Matrix Cluster Cluster ℂ) (δ : Cluster × G.toSimpleGraphInclusive.Dart → ℂ)
    (hrow : ∀ e : G.toSimpleGraphInclusive.Dart,
      T *ᵥ (fun a ↦ bpMat δ e a) = (c * dartWeight G α e) • (fun a ↦ bpMat δ e a)) :
    nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ * bpMat δ * Tᵀ =
      c • (complexNonBacktrackingMatrix G α * bpMat δ) := by
  classical
  rw [mul_bpMat_mul_transpose_eq_mul_diagonal_mul T
    (nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ) δ (fun e ↦ c * dartWeight G α e) hrow,
    ← Matrix.smul_mul]
  congr 1
  ext e f
  rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, complexNonBacktrackingMatrix_apply]
  ring

/-- Scaled fixed-point bridge to `complexNonBacktrackingMatrix G α`: under
`T *ᵥ (bpMat δ e) = (c * dartWeight G α e) • (bpMat δ e)`, `δ = (T ⊗ B) *ᵥ δ` holds if and only
if `bpMat δ = c • (complexNonBacktrackingMatrix G α * bpMat δ)`. -/
theorem eq_kroneckerMap_nonBacktrackingMatrix_iff_bpMat_eq_smul_complexNonBacktrackingMatrix_mul
    {V Cluster : Type*} [Fintype Cluster] (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] (α c : ℂ)
    (T : Matrix Cluster Cluster ℂ) (δ : Cluster × G.toSimpleGraphInclusive.Dart → ℂ)
    (hrow : ∀ e : G.toSimpleGraphInclusive.Dart,
      T *ᵥ (fun a ↦ bpMat δ e a) = (c * dartWeight G α e) • (fun a ↦ bpMat δ e a)) :
    δ = Matrix.kroneckerMap (· * ·) T
        (nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ) *ᵥ δ ↔
      bpMat δ = c • (complexNonBacktrackingMatrix G α * bpMat δ) := by
  rw [eq_kroneckerMap_mulVec_iff_bpMat_eq,
    nonBacktrackingMatrix_mul_bpMat_mul_transpose_eq_smul_complexNonBacktrackingMatrix_mul
      G α c T δ hrow]

end DigraphNBTBridges

/-! ### 3. Auxiliary External Field and Pairwise Log-Ratio Reduction -/

section BPLogRatioReduction

/-- Auxiliary external field $h(a) = \frac{1}{N} \sum_{w \in V} \sum_b c_{ab} \nu_w(b)$
summarizing the influence from non-adjacent vertices in sparse-SBM belief propagation. -/
noncomputable def bpExternalField {V : Type*} [Fintype V] {K : ℕ} (N : ℕ)
    (C_mat : Matrix (Fin K) (Fin K) ℝ) (ν : V → Fin K → ℝ) (a : Fin K) : ℝ :=
  (1 / (N : ℝ)) * ∑ w : V, ∑ b : Fin K, C_mat a b * ν w b

/-- Unapplied definitional formula for `bpExternalField`. -/
theorem bpExternalField_def {V : Type*} [Fintype V] {K : ℕ} (N : ℕ)
    (C_mat : Matrix (Fin K) (Fin K) ℝ) (ν : V → Fin K → ℝ) :
    bpExternalField N C_mat ν =
      fun a ↦ (1 / (N : ℝ)) * ∑ w : V, ∑ b : Fin K, C_mat a b * ν w b := by rfl

@[simp, grind =]
theorem bpExternalField_apply {V : Type*} [Fintype V] {K : ℕ} (N : ℕ)
    (C_mat : Matrix (Fin K) (Fin K) ℝ) (ν : V → Fin K → ℝ) (a : Fin K) :
    bpExternalField N C_mat ν a =
      (1 / (N : ℝ)) * ∑ w : V, ∑ b : Fin K, C_mat a b * ν w b := by rfl

/-- Under constant row sums `∑ b, C_mat a b = c` and uniform marginals `ν w b = 1 / K`, the
external field evaluates to `((Fintype.card V : ℝ) / N) * (c / K)` independently of `a`. -/
theorem bpExternalField_eq_of_uniform {V : Type*} [Fintype V] {K : ℕ} {c : ℝ}
    {C_mat : Matrix (Fin K) (Fin K) ℝ} (hrow : ∀ a : Fin K, ∑ b : Fin K, C_mat a b = c)
    {ν : V → Fin K → ℝ} (hν : ∀ (w : V) (b : Fin K), ν w b = 1 / (K : ℝ))
    (N : ℕ) (a : Fin K) :
    bpExternalField N C_mat ν a = ((Fintype.card V : ℝ) / (N : ℝ)) * (c / (K : ℝ)) := by
  rw [bpExternalField_apply]
  have hw : ∀ w : V, ∑ b : Fin K, C_mat a b * ν w b = c / (K : ℝ) := fun w ↦ by
    simp_rw [hν w, ← Finset.sum_mul, hrow a]
    ring
  simp_rw [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- When `N = Fintype.card V` on a nonempty vertex set `V`, uniform marginals `ν w b = 1 / K`
and constant row sums `∑ b, C_mat a b = c` give `bpExternalField (Fintype.card V) C_mat ν a =
c / K`. -/
theorem bpExternalField_card_eq_of_uniform {V : Type*} [Fintype V] [Nonempty V] {K : ℕ} {c : ℝ}
    {C_mat : Matrix (Fin K) (Fin K) ℝ} (hrow : ∀ a : Fin K, ∑ b : Fin K, C_mat a b = c)
    {ν : V → Fin K → ℝ} (hν : ∀ (w : V) (b : Fin K), ν w b = 1 / (K : ℝ)) (a : Fin K) :
    bpExternalField (Fintype.card V) C_mat ν a = c / (K : ℝ) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [bpExternalField_eq_of_uniform hrow hν (Fintype.card V) a, div_self hcard, one_mul]

/-- Cluster-index constancy of `bpExternalField` under uniform marginals and constant row sums,
holding unconditionally for every `N : ℕ` and possibly empty `V`. -/
theorem bpExternalField_const_of_uniform {V : Type*} [Fintype V] {K : ℕ} {c : ℝ}
    {C_mat : Matrix (Fin K) (Fin K) ℝ} (hrow : ∀ a : Fin K, ∑ b : Fin K, C_mat a b = c)
    {ν : V → Fin K → ℝ} (hν : ∀ (w : V) (b : Fin K), ν w b = 1 / (K : ℝ))
    (N : ℕ) (a b : Fin K) :
    bpExternalField N C_mat ν a = bpExternalField N C_mat ν b := by
  rw [bpExternalField_eq_of_uniform hrow hν N a, bpExternalField_eq_of_uniform hrow hν N b]

/-- Algebraic reduction of pairwise linearized belief-propagation log-ratio equations: under
uniform cluster priors `1 / K`, nonzero constant column sums `∑ b, C_mat b d = c`, constant
external field `h`, and zero-sum message perturbations `δ_uv` and `δ_msg w`, summing the
pairwise equation over `b ≠ a` yields `δ_uv a = ∑ w ∈ S, ∑ d, (C_mat a d / c) * δ_msg w d`. -/
theorem bp_linearized_delta_eq_of_pairwise_log_ratio {W : Type*} {K : ℕ} [NeZero K]
    {c : ℝ} (hc : c ≠ 0) {C_mat : Matrix (Fin K) (Fin K) ℝ}
    (hC : ∀ d : Fin K, ∑ b : Fin K, C_mat b d = c)
    {h : Fin K → ℝ} (hh : ∀ a b : Fin K, h a = h b)
    {S : Finset W} {δ_uv : Fin K → ℝ} (hδ_uv : ∑ b : Fin K, δ_uv b = 0)
    {δ_msg : W → Fin K → ℝ} (hδ_msg : ∀ w ∈ S, ∑ d : Fin K, δ_msg w d = 0)
    (hpair : ∀ a b : Fin K, b ≠ a →
      (K : ℝ) * δ_uv a - (K : ℝ) * δ_uv b =
        -(h a - h b) +
          ∑ w ∈ S, ∑ d : Fin K, ((K : ℝ) / c) * (C_mat a d - C_mat b d) * δ_msg w d)
    (a : Fin K) :
    δ_uv a = ∑ w ∈ S, ∑ d : Fin K, (C_mat a d / c) * δ_msg w d := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hpair_all : ∀ b : Fin K, (K : ℝ) * δ_uv a - (K : ℝ) * δ_uv b =
      ∑ w ∈ S, ∑ d : Fin K, ((K : ℝ) / c) * (C_mat a d - C_mat b d) * δ_msg w d := fun b ↦ by
    by_cases hba : b = a
    · subst hba; simp
    · rw [hpair a b hba, hh a b, sub_self, neg_zero, zero_add]
  have hsum : ∑ b : Fin K, ((K : ℝ) * δ_uv a - (K : ℝ) * δ_uv b) =
      ∑ b : Fin K, ∑ w ∈ S, ∑ d : Fin K, ((K : ℝ) / c) * (C_mat a d - C_mat b d) * δ_msg w d :=
    Finset.sum_congr rfl fun b _ ↦ hpair_all b
  have hlhs : ∑ b : Fin K, ((K : ℝ) * δ_uv a - (K : ℝ) * δ_uv b) = (K : ℝ) ^ 2 * δ_uv a := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hδ_uv, mul_zero, sub_zero]
    ring
  have hrhs : (∑ b : Fin K, ∑ w ∈ S, ∑ d : Fin K,
        ((K : ℝ) / c) * (C_mat a d - C_mat b d) * δ_msg w d) =
      (K : ℝ) ^ 2 * ∑ w ∈ S, ∑ d : Fin K, (C_mat a d / c) * δ_msg w d := by
    rw [Finset.sum_comm]
    have hinner : ∀ w ∈ S, (∑ b : Fin K, ∑ d : Fin K,
          ((K : ℝ) / c) * (C_mat a d - C_mat b d) * δ_msg w d) =
        (K : ℝ) ^ 2 * ∑ d : Fin K, (C_mat a d / c) * δ_msg w d := fun w hw ↦ by
      rw [Finset.sum_comm]
      have hd_sum : ∀ d : Fin K,
          (∑ b : Fin K, ((K : ℝ) / c) * (C_mat a d - C_mat b d) * δ_msg w d) =
            (K : ℝ) ^ 2 * ((C_mat a d / c) * δ_msg w d) - (K : ℝ) * δ_msg w d := fun d ↦ by
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC d]
        field_simp [hc]
      simp_rw [hd_sum]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hδ_msg w hw, mul_zero,
        sub_zero]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hlhs, hrhs] at hsum
  exact mul_left_cancel₀ (pow_ne_zero 2 hK_ne) hsum

/-- Direct specialization of `bp_linearized_delta_eq_of_pairwise_log_ratio` to the auxiliary
external field `bpExternalField N C_mat ν` under uniform marginals and doubly constant affinity
sums `c ≠ 0`. -/
theorem bp_linearized_delta_eq_of_bpExternalField {V W : Type*} [Fintype V] {K : ℕ} [NeZero K]
    {N : ℕ} {c : ℝ} (hc : c ≠ 0) {C_mat : Matrix (Fin K) (Fin K) ℝ}
    (hrow : ∀ a : Fin K, ∑ b : Fin K, C_mat a b = c)
    (hcol : ∀ d : Fin K, ∑ b : Fin K, C_mat b d = c)
    {ν : V → Fin K → ℝ} (hν : ∀ (w : V) (b : Fin K), ν w b = 1 / (K : ℝ))
    {S : Finset W} {δ_uv : Fin K → ℝ} (hδ_uv : ∑ b : Fin K, δ_uv b = 0)
    {δ_msg : W → Fin K → ℝ} (hδ_msg : ∀ w ∈ S, ∑ d : Fin K, δ_msg w d = 0)
    (hpair : ∀ a b : Fin K, b ≠ a →
      (K : ℝ) * δ_uv a - (K : ℝ) * δ_uv b =
        -(bpExternalField N C_mat ν a - bpExternalField N C_mat ν b) +
          ∑ w ∈ S, ∑ d : Fin K, ((K : ℝ) / c) * (C_mat a d - C_mat b d) * δ_msg w d)
    (a : Fin K) :
    δ_uv a = ∑ w ∈ S, ∑ d : Fin K, (C_mat a d / c) * δ_msg w d :=
  bp_linearized_delta_eq_of_pairwise_log_ratio hc hcol
    (bpExternalField_const_of_uniform hrow hν N) hδ_uv hδ_msg hpair a

/-- End-to-end Appendix B derivation of Eq. (8) (`main.tex`, lines 817–820) on a finite loopless
digraph `G`: if zero-sum dart message perturbations `δ_msg` satisfy the corrected pairwise
linearized log-ratio equation (with `(K / c)` in place of the printed `1 / c` at `main.tex`,
line 1063) with `bpExternalField N C_mat ν` over `(mixedNeighborFinset G f.fst).erase f.snd` for
every dart `f`, then `δ_rev (a, e) = δ_msg e.symm a` satisfies
`δ_rev = (T ⊗ B) *ᵥ δ_rev` for `T = c⁻¹ • C_mat` and `B = nonBacktrackingMatrix`. -/
theorem bp_pairwise_log_ratio_implies_kronecker_delta_eq
    {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} [NeZero K]
    (G : Digraph V) [DecidableRel G.toSimpleGraphInclusive.Adj] (hG : G.IsLoopless)
    {N : ℕ} {c : ℝ} (hc : c ≠ 0) {C_mat : Matrix (Fin K) (Fin K) ℝ}
    (hrow : ∀ a : Fin K, ∑ b : Fin K, C_mat a b = c)
    (hcol : ∀ d : Fin K, ∑ b : Fin K, C_mat b d = c)
    {ν : V → Fin K → ℝ} (hν : ∀ (w : V) (b : Fin K), ν w b = 1 / (K : ℝ))
    {δ_msg : G.toSimpleGraphInclusive.Dart → Fin K → ℝ}
    (hδ_zero : ∀ f : G.toSimpleGraphInclusive.Dart, ∑ b : Fin K, δ_msg f b = 0)
    (hpair : ∀ (f : G.toSimpleGraphInclusive.Dart) (a b : Fin K), b ≠ a →
      (K : ℝ) * δ_msg f a - (K : ℝ) * δ_msg f b =
        -(bpExternalField N C_mat ν a - bpExternalField N C_mat ν b) +
          ∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
            ∑ d : Fin K, ((K : ℝ) / c) * (C_mat a d - C_mat b d) *
              (if hw : G.toSimpleGraphInclusive.Adj w f.fst then
                δ_msg ⟨(w, f.fst), hw⟩ d else 0)) :
    (fun p : Fin K × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2.symm p.1) =
      Matrix.kroneckerMap (· * ·) (c⁻¹ • C_mat)
        (nonBacktrackingMatrix G.toSimpleGraphInclusive ℝ) *ᵥ
        fun p : Fin K × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2.symm p.1 := by
  rw [← bp_neighborhood_fixedPoint_iff_kroneckerMap_symm G hG (c⁻¹ • C_mat) δ_msg]
  intro f a
  have hS_zero : ∀ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
      ∑ d : Fin K,
        (if hw : G.toSimpleGraphInclusive.Adj w f.fst then δ_msg ⟨(w, f.fst), hw⟩ d else 0) =
        0 := fun w _ ↦ by
    split_ifs with hw
    · exact hδ_zero ⟨(w, f.fst), hw⟩
    · simp
  rw [bp_linearized_delta_eq_of_bpExternalField hc hrow hcol hν (hδ_zero f) hS_zero (hpair f) a]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Consequence of the *literal* printed Appendix B pairwise log-ratio equation (`main.tex`, lines
1062–1064) with factor `1 / c` instead of `K / c`: summing over `b ≠ a` produces an unwanted
extra `1 / K` factor relative to `Eq. (8)` (`main.tex`, line 818). -/
theorem bp_linearized_delta_eq_of_literal_pairwise_log_ratio {W : Type*} {K : ℕ} [NeZero K]
    {c : ℝ} (hc : c ≠ 0) {C_mat : Matrix (Fin K) (Fin K) ℝ}
    (hC : ∀ d : Fin K, ∑ b : Fin K, C_mat b d = c)
    {h : Fin K → ℝ} (hh : ∀ a b : Fin K, h a = h b)
    {S : Finset W} {δ_uv : Fin K → ℝ} (hδ_uv : ∑ b : Fin K, δ_uv b = 0)
    {δ_msg : W → Fin K → ℝ} (hδ_msg : ∀ w ∈ S, ∑ d : Fin K, δ_msg w d = 0)
    (hpair : ∀ a b : Fin K, b ≠ a →
      (K : ℝ) * δ_uv a - (K : ℝ) * δ_uv b =
        -(h a - h b) +
          ∑ w ∈ S, ∑ d : Fin K, (1 / c) * (C_mat a d - C_mat b d) * δ_msg w d)
    (a : Fin K) :
    δ_uv a = (1 / (K : ℝ)) * ∑ w ∈ S, ∑ d : Fin K, (C_mat a d / c) * δ_msg w d := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hpair_scaled : ∀ a b : Fin K, b ≠ a →
      (K : ℝ) * ((K : ℝ) * δ_uv a) - (K : ℝ) * ((K : ℝ) * δ_uv b) =
        -(h a - h b) +
          ∑ w ∈ S, ∑ d : Fin K, ((K : ℝ) / c) * (C_mat a d - C_mat b d) * δ_msg w d := by
    intro a' b' hba
    have h1 := hpair a' b' hba
    rw [hh a' b', sub_self, neg_zero, zero_add] at h1 ⊢
    calc (K : ℝ) * ((K : ℝ) * δ_uv a') - (K : ℝ) * ((K : ℝ) * δ_uv b')
        = (K : ℝ) * ((K : ℝ) * δ_uv a' - (K : ℝ) * δ_uv b') := by ring
      _ = (K : ℝ) * ∑ w ∈ S, ∑ d : Fin K, (1 / c) * (C_mat a' d - C_mat b' d) * δ_msg w d :=
          by rw [h1]
      _ = ∑ w ∈ S, ∑ d : Fin K, ((K : ℝ) / c) * (C_mat a' d - C_mat b' d) * δ_msg w d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hsum_scaled : ∑ b : Fin K, (K : ℝ) * δ_uv b = 0 := by
    rw [← Finset.mul_sum, hδ_uv, mul_zero]
  have hres := bp_linearized_delta_eq_of_pairwise_log_ratio hc hC hh hsum_scaled hδ_msg
    hpair_scaled a
  have hmul : (K : ℝ) * δ_uv a = ∑ w ∈ S, ∑ d : Fin K, (C_mat a d / c) * δ_msg w d := hres
  calc δ_uv a = (1 / (K : ℝ)) * ((K : ℝ) * δ_uv a) := by field_simp [hK_ne]
    _ = (1 / (K : ℝ)) * ∑ w ∈ S, ∑ d : Fin K, (C_mat a d / c) * δ_msg w d := by rw [hmul]

private lemma k4_mixedNeighborFinset_erase_card
    (f : (⊤ : SimpleGraph (Fin 4)).toDigraph.toSimpleGraphInclusive.Dart) :
    #((mixedNeighborFinset (⊤ : SimpleGraph (Fin 4)).toDigraph f.fst).erase f.snd) = 2 := by
  classical
  have hL : (⊤ : SimpleGraph (Fin 4)).toDigraph.IsLoopless :=
    (⊤ : SimpleGraph (Fin 4)).isLoopless_toDigraph
  rw [isLoopless_mixedNeighborFinset_eq hL f.fst]
  have hmem : f.snd ∈ (⊤ : SimpleGraph (Fin 4)).toDigraph.toSimpleGraphInclusive.neighborFinset
      f.fst := by
    rw [SimpleGraph.mem_neighborFinset]
    exact f.adj
  rw [Finset.card_erase_of_mem hmem]
  have hcard :
      #((⊤ : SimpleGraph (Fin 4)).toDigraph.toSimpleGraphInclusive.neighborFinset f.fst) = 3 := by
    have hsub : (⊤ : SimpleGraph (Fin 4)).toDigraph.toSimpleGraphInclusive.neighborFinset f.fst =
        Finset.univ.erase f.fst := by
      ext v
      simp [SimpleGraph.mem_neighborFinset, ne_comm]
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma k4_adj_of_mem_erase
    (f : (⊤ : SimpleGraph (Fin 4)).toDigraph.toSimpleGraphInclusive.Dart) {w : Fin 4}
    (hw : w ∈ (mixedNeighborFinset (⊤ : SimpleGraph (Fin 4)).toDigraph f.fst).erase f.snd) :
    (⊤ : SimpleGraph (Fin 4)).toDigraph.toSimpleGraphInclusive.Adj w f.fst := by
  classical
  have hL : (⊤ : SimpleGraph (Fin 4)).toDigraph.IsLoopless :=
    (⊤ : SimpleGraph (Fin 4)).isLoopless_toDigraph
  have hmem := (Finset.mem_erase.mp hw).2
  rw [isLoopless_mixedNeighborFinset_eq hL f.fst, SimpleGraph.mem_neighborFinset] at hmem
  exact hmem.symm

/-- Concrete counterexample on $K_4$ (`K = 2`) showing that the literal printed Appendix B
equation (`main.tex`, lines 1062–1064) with `(1 / c)` holds for a nonzero zero-sum dart message
perturbation `δ_msg`, yet fails to yield `Eq. (8)` (`main.tex`, line 818). -/
theorem bp_literal_pairwise_log_ratio_counterexample
    {G : Digraph (Fin 4)} [DecidableRel G.toSimpleGraphInclusive.Adj]
    (hG : G = (⊤ : SimpleGraph (Fin 4)).toDigraph) :
    G.IsLoopless ∧ (2 : ℝ) ≠ 0 ∧
      (∀ a : Fin 2, ∑ b : Fin 2, (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) a b = 2) ∧
      (∀ d : Fin 2, ∑ b : Fin 2, (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) b d = 2) ∧
      (∀ (w : Fin 4) (b : Fin 2), (fun (_ : Fin 4) (_ : Fin 2) ↦ (1 / 2 : ℝ)) w b = 1 / 2) ∧
      (∀ f : G.toSimpleGraphInclusive.Dart,
        ∑ b : Fin 2, (fun _ a ↦ if a = 0 then (1 : ℝ) else -1) f b = 0) ∧
      (fun (_ : G.toSimpleGraphInclusive.Dart) (a : Fin 2) ↦
        if a = 0 then (1 : ℝ) else -1) ≠ 0 ∧
      (∀ (f : G.toSimpleGraphInclusive.Dart) (a b : Fin 2),
        b ≠ a →
          (2 : ℝ) * (if a = 0 then (1 : ℝ) else -1) -
              (2 : ℝ) * (if b = 0 then (1 : ℝ) else -1) =
            -(bpExternalField 4 !![2, 0; 0, 2]
                  (fun (_ : Fin 4) (_ : Fin 2) ↦ 1 / 2) a -
                bpExternalField 4 !![2, 0; 0, 2]
                  (fun (_ : Fin 4) (_ : Fin 2) ↦ 1 / 2) b) +
              ∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
                ∑ d : Fin 2, (1 / (2 : ℝ)) *
                    ((!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) a d -
                      (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) b d) *
                  (if _ : G.toSimpleGraphInclusive.Adj w f.fst
                    then (if d = 0 then (1 : ℝ) else -1) else 0)) ∧
      (fun p : Fin 2 × G.toSimpleGraphInclusive.Dart ↦
          if p.1 = 0 then (1 : ℝ) else -1) ≠
        Matrix.kroneckerMap (· * ·) ((2 : ℝ)⁻¹ • (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ))
          (nonBacktrackingMatrix G.toSimpleGraphInclusive ℝ) *ᵥ
          fun p : Fin 2 × G.toSimpleGraphInclusive.Dart ↦
            if p.1 = 0 then (1 : ℝ) else -1 := by
  subst hG
  let G : Digraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).toDigraph
  let C_mat : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 2]
  let ν : Fin 4 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let δ_msg : G.toSimpleGraphInclusive.Dart → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else -1
  have hL : G.IsLoopless := (⊤ : SimpleGraph (Fin 4)).isLoopless_toDigraph
  have hc : (2 : ℝ) ≠ 0 := by norm_num
  have hrow : ∀ a : Fin 2, ∑ b : Fin 2, C_mat a b = 2 := fun a ↦ by
    fin_cases a <;> simp [C_mat, Fin.sum_univ_two]
  have hcol : ∀ d : Fin 2, ∑ b : Fin 2, C_mat b d = 2 := fun d ↦ by
    fin_cases d <;> simp [C_mat, Fin.sum_univ_two]
  have hν : ∀ (w : Fin 4) (b : Fin 2), ν w b = 1 / (2 : ℝ) := fun _ _ ↦ rfl
  have hδ0 : ∀ f : G.toSimpleGraphInclusive.Dart, ∑ b : Fin 2, δ_msg f b = 0 := fun _ ↦ by
    simp [δ_msg, Fin.sum_univ_two]
  have hδne : δ_msg ≠ 0 := by
    intro h0
    have hadj : G.toSimpleGraphInclusive.Adj 0 1 := by simp [G]
    have hval := congrFun (congrFun h0 ⟨(0, 1), hadj⟩) 0
    simp [δ_msg] at hval
  have hpair : ∀ (f : G.toSimpleGraphInclusive.Dart) (a b : Fin 2), b ≠ a →
      (2 : ℝ) * δ_msg f a - (2 : ℝ) * δ_msg f b =
        -(bpExternalField 4 C_mat ν a - bpExternalField 4 C_mat ν b) +
          ∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
            ∑ d : Fin 2, (1 / (2 : ℝ)) * (C_mat a d - C_mat b d) *
              (if hw : G.toSimpleGraphInclusive.Adj w f.fst then
                δ_msg ⟨(w, f.fst), hw⟩ d else 0) := by
    intro f a b hba
    rw [bpExternalField_const_of_uniform hrow hν 4 a b, sub_self, neg_zero, zero_add]
    have hterm : ∀ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
        (∑ d : Fin 2, (1 / (2 : ℝ)) * (C_mat a d - C_mat b d) *
          (if hw : G.toSimpleGraphInclusive.Adj w f.fst then
            δ_msg ⟨(w, f.fst), hw⟩ d else 0)) =
          δ_msg f a - δ_msg f b := fun w hw ↦ by
      have hadj : G.toSimpleGraphInclusive.Adj w f.fst := k4_adj_of_mem_erase f hw
      simp only [hadj, ↓reduceDIte]
      fin_cases a <;> fin_cases b
      · exact (hba rfl).elim
      · simp [C_mat, δ_msg, Fin.sum_univ_two]
      · simp [C_mat, δ_msg, Fin.sum_univ_two]; norm_num
      · exact (hba rfl).elim
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, k4_mixedNeighborFinset_erase_card f,
      nsmul_eq_mul]
    push_cast
    ring
  refine ⟨hL, hc, hrow, hcol, hν, hδ0, hδne, hpair, ?_⟩
  intro heq
  have hadj : G.toSimpleGraphInclusive.Adj 0 1 := by simp [G]
  let e : G.toSimpleGraphInclusive.Dart := ⟨(0, 1), hadj⟩
  have hpt := congrFun heq (0, e)
  change δ_msg e.symm 0 =
      (Matrix.kroneckerMap (· * ·) ((2 : ℝ)⁻¹ • C_mat)
        (nonBacktrackingMatrix G.toSimpleGraphInclusive ℝ) *ᵥ
        fun p : Fin 2 × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2.symm p.1) (0, e) at hpt
  rw [← bp_neighborhood_sum_symm_eq_kroneckerMap_mulVec G hL ((2 : ℝ)⁻¹ • C_mat) δ_msg e 0] at hpt
  have hsum2 : (∑ w ∈ (mixedNeighborFinset G e.symm.fst).erase e.symm.snd,
      ∑ b : Fin 2, ((2 : ℝ)⁻¹ • C_mat) 0 b *
        (if hw : G.toSimpleGraphInclusive.Adj w e.symm.fst then
          δ_msg ⟨(w, e.symm.fst), hw⟩ b else 0)) = 2 := by
    have hterm : ∀ w ∈ (mixedNeighborFinset G e.symm.fst).erase e.symm.snd,
        (∑ b : Fin 2, ((2 : ℝ)⁻¹ • C_mat) 0 b *
          (if hw : G.toSimpleGraphInclusive.Adj w e.symm.fst then
            δ_msg ⟨(w, e.symm.fst), hw⟩ b else 0)) = 1 := fun w hw ↦ by
      have hadjw : G.toSimpleGraphInclusive.Adj w e.symm.fst := k4_adj_of_mem_erase e.symm hw
      simp only [hadjw, ↓reduceDIte]
      simp [C_mat, δ_msg, Fin.sum_univ_two]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, k4_mixedNeighborFinset_erase_card e.symm,
      nsmul_eq_mul]
    norm_num
  rw [hsum2] at hpt
  simp [δ_msg] at hpt

/-- Refutation of the literal printed Appendix B implication (`main.tex`, lines 1062–1064) with
coefficient `1 / c` across loopless digraphs. -/
theorem not_forall_bp_literal_pairwise_log_ratio_implies_kronecker_delta_eq :
    ¬ ∀ (G : Digraph (Fin 4)) [DecidableRel G.toSimpleGraphInclusive.Adj], G.IsLoopless →
      ∀ (c : ℝ), c ≠ 0 → ∀ (C_mat : Matrix (Fin 2) (Fin 2) ℝ),
        (∀ a : Fin 2, ∑ b : Fin 2, C_mat a b = c) →
        (∀ d : Fin 2, ∑ b : Fin 2, C_mat b d = c) →
        ∀ (ν : Fin 4 → Fin 2 → ℝ), (∀ (w : Fin 4) (b : Fin 2), ν w b = 1 / (2 : ℝ)) →
        ∀ (δ_msg : G.toSimpleGraphInclusive.Dart → Fin 2 → ℝ),
          (∀ f : G.toSimpleGraphInclusive.Dart, ∑ b : Fin 2, δ_msg f b = 0) →
          (∀ (f : G.toSimpleGraphInclusive.Dart) (a b : Fin 2), b ≠ a →
            (2 : ℝ) * δ_msg f a - (2 : ℝ) * δ_msg f b =
              -(bpExternalField 4 C_mat ν a - bpExternalField 4 C_mat ν b) +
                ∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
                  ∑ d : Fin 2, (1 / c) * (C_mat a d - C_mat b d) *
                    (if hw : G.toSimpleGraphInclusive.Adj w f.fst then
                      δ_msg ⟨(w, f.fst), hw⟩ d else 0)) →
          (fun p : Fin 2 × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2.symm p.1) =
            Matrix.kroneckerMap (· * ·) (c⁻¹ • C_mat)
              (nonBacktrackingMatrix G.toSimpleGraphInclusive ℝ) *ᵥ
              fun p : Fin 2 × G.toSimpleGraphInclusive.Dart ↦ δ_msg p.2.symm p.1 := by
  intro hall
  let inst : DecidableRel (⊤ : SimpleGraph (Fin 4)).toDigraph.toSimpleGraphInclusive.Adj :=
    Classical.decRel _
  obtain ⟨hL, hc, hrow, hcol, hν, hδ0, _, hpair, hne⟩ :=
    @bp_literal_pairwise_log_ratio_counterexample (⊤ : SimpleGraph (Fin 4)).toDigraph inst rfl
  exact hne (@hall (⊤ : SimpleGraph (Fin 4)).toDigraph inst hL 2 hc !![2, 0; 0, 2] hrow hcol
    (fun _ _ ↦ 1 / 2) hν (fun _ a ↦ if a = 0 then 1 else -1) hδ0 hpair)

/-- Joint intended-domain non-vacuity for `bp_pairwise_log_ratio_implies_kronecker_delta_eq`: on
$K_4$ with `K = 2`, `C_mat = !![3, 1; 1, 3]`, `c = 4`, uniform `ν = 1 / 2`, and nonzero zero-sum
`δ_msg`, all hypotheses of the corrected `(K / c)` Appendix B reduction hold simultaneously and
yield a genuine nonzero fixed point of `(c⁻¹ • C_mat) ⊗ B`. -/
theorem bp_pairwise_log_ratio_nonvacuity
    {G : Digraph (Fin 4)} [DecidableRel G.toSimpleGraphInclusive.Adj]
    (hG : G = (⊤ : SimpleGraph (Fin 4)).toDigraph) :
    G.IsLoopless ∧ (4 : ℝ) ≠ 0 ∧
      (∀ a : Fin 2, ∑ b : Fin 2, (!![3, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ) a b = 4) ∧
      (∀ d : Fin 2, ∑ b : Fin 2, (!![3, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ) b d = 4) ∧
      (∀ (w : Fin 4) (b : Fin 2), (fun (_ : Fin 4) (_ : Fin 2) ↦ (1 / 2 : ℝ)) w b = 1 / 2) ∧
      (∀ f : G.toSimpleGraphInclusive.Dart,
        ∑ b : Fin 2, (fun _ a ↦ if a = 0 then (1 : ℝ) else -1) f b = 0) ∧
      (fun (_ : G.toSimpleGraphInclusive.Dart) (a : Fin 2) ↦
        if a = 0 then (1 : ℝ) else -1) ≠ 0 ∧
      (∀ (f : G.toSimpleGraphInclusive.Dart) (a b : Fin 2),
        b ≠ a →
          (2 : ℝ) * (if a = 0 then (1 : ℝ) else -1) -
              (2 : ℝ) * (if b = 0 then (1 : ℝ) else -1) =
            -(bpExternalField 4 !![3, 1; 1, 3]
                  (fun (_ : Fin 4) (_ : Fin 2) ↦ 1 / 2) a -
                bpExternalField 4 !![3, 1; 1, 3]
                  (fun (_ : Fin 4) (_ : Fin 2) ↦ 1 / 2) b) +
              ∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
                ∑ d : Fin 2, ((2 : ℝ) / 4) *
                    ((!![3, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ) a d -
                      (!![3, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ) b d) *
                  (if _ : G.toSimpleGraphInclusive.Adj w f.fst
                    then (if d = 0 then (1 : ℝ) else -1) else 0)) ∧
      (fun p : Fin 2 × G.toSimpleGraphInclusive.Dart ↦
          if p.1 = 0 then (1 : ℝ) else -1) =
        Matrix.kroneckerMap (· * ·) ((4 : ℝ)⁻¹ • (!![3, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ))
          (nonBacktrackingMatrix G.toSimpleGraphInclusive ℝ) *ᵥ
          fun p : Fin 2 × G.toSimpleGraphInclusive.Dart ↦
            if p.1 = 0 then (1 : ℝ) else -1 := by
  subst hG
  let G : Digraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).toDigraph
  let C_mat : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 3]
  let ν : Fin 4 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let δ_msg : G.toSimpleGraphInclusive.Dart → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else -1
  have hL : G.IsLoopless := (⊤ : SimpleGraph (Fin 4)).isLoopless_toDigraph
  have hc : (4 : ℝ) ≠ 0 := by norm_num
  have hrow : ∀ a : Fin 2, ∑ b : Fin 2, C_mat a b = 4 := fun a ↦ by
    fin_cases a <;> simp [C_mat, Fin.sum_univ_two] <;> norm_num
  have hcol : ∀ d : Fin 2, ∑ b : Fin 2, C_mat b d = 4 := fun d ↦ by
    fin_cases d <;> simp [C_mat, Fin.sum_univ_two] <;> norm_num
  have hν : ∀ (w : Fin 4) (b : Fin 2), ν w b = 1 / (2 : ℝ) := fun _ _ ↦ rfl
  have hδ0 : ∀ f : G.toSimpleGraphInclusive.Dart, ∑ b : Fin 2, δ_msg f b = 0 := fun _ ↦ by
    simp [δ_msg, Fin.sum_univ_two]
  have hδne : δ_msg ≠ 0 := by
    intro h0
    have hadj : G.toSimpleGraphInclusive.Adj 0 1 := by simp [G]
    have hval := congrFun (congrFun h0 ⟨(0, 1), hadj⟩) 0
    simp [δ_msg] at hval
  have hpair : ∀ (f : G.toSimpleGraphInclusive.Dart) (a b : Fin 2), b ≠ a →
      (2 : ℝ) * δ_msg f a - (2 : ℝ) * δ_msg f b =
        -(bpExternalField 4 C_mat ν a - bpExternalField 4 C_mat ν b) +
          ∑ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
            ∑ d : Fin 2, ((2 : ℝ) / 4) * (C_mat a d - C_mat b d) *
              (if hw : G.toSimpleGraphInclusive.Adj w f.fst then
                δ_msg ⟨(w, f.fst), hw⟩ d else 0) := by
    intro f a b hba
    rw [bpExternalField_const_of_uniform hrow hν 4 a b, sub_self, neg_zero, zero_add]
    have hterm : ∀ w ∈ (mixedNeighborFinset G f.fst).erase f.snd,
        (∑ d : Fin 2, ((2 : ℝ) / 4) * (C_mat a d - C_mat b d) *
          (if hw : G.toSimpleGraphInclusive.Adj w f.fst then
            δ_msg ⟨(w, f.fst), hw⟩ d else 0)) =
          δ_msg f a - δ_msg f b := fun w hw ↦ by
      have hadj : G.toSimpleGraphInclusive.Adj w f.fst := k4_adj_of_mem_erase f hw
      simp only [hadj, ↓reduceDIte]
      fin_cases a <;> fin_cases b
      · exact (hba rfl).elim
      · simp [C_mat, δ_msg, Fin.sum_univ_two]; norm_num
      · simp [C_mat, δ_msg, Fin.sum_univ_two]; norm_num
      · exact (hba rfl).elim
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, k4_mixedNeighborFinset_erase_card f,
      nsmul_eq_mul]
    push_cast
    ring
  exact ⟨hL, hc, hrow, hcol, hν, hδ0, hδne, hpair,
    bp_pairwise_log_ratio_implies_kronecker_delta_eq G hL hc hrow hcol hν hδ0 hpair⟩

end BPLogRatioReduction

end Papers.arxiv_2507_12503
