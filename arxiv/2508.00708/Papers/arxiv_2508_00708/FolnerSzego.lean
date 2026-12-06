/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Gayathri Memana, "Szegő-Type Limit
   Theorem in the Drury-Arveson space", arXiv:2508.00708 (v1), https://arxiv.org/abs/2508.00708.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Probability.FreeProbability.Law.Basic
public import TauCeti.Probability.FreeProbability.Law.GNS

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Følner Sequences and Bédos's $C^*$-Algebraic Szegő Limit Theorem

This module formalizes the $C^*$-algebraic Følner-sequence and Szegő-pair framework from
Section 2 of Arya Gayathri Memana, *Szegő-Type Limit Theorem in the Drury-Arveson Space*
(`arXiv:2508.00708`), following Arveson and Bédos (`\cite{MR1276162, MR1458766}`).

## Main declarations

* `Papers.arxiv_2508_00708.subspaceProj`, `subspaceRank`, `subspaceTrace`: orthogonal
  projections $P_N$ onto a sequence of finite-dimensional subspaces $K_N \subseteq H$, their
  ranks $\mathrm{rank}(P_N)$, and the compressed trace $\mathrm{Tr}(P_N A P_N)$.
* `Papers.arxiv_2508_00708.IsFolnerSequence`, `isFolnerSequence_iff_one_sub`: Følner sequence
  property $\lim_{N \to \infty} \|A P_N - P_N A\|_2 / \|P_N\|_2 = 0$ and its equivalence with
  $\lim_{N \to \infty} \|(I - P_N) A P_N\|_2 / \|P_N\|_2 = 0$ (Lemma 2.5 / Bédos Lemma 1).
* `Papers.arxiv_2508_00708.empiricalSpectralMeasure`: the normalized empirical eigenvalue
  measure $\mu_A^N$ of the compression $P_N A|_{K_N}$ (Eq. (3)).
* `Papers.arxiv_2508_00708.gnsSpectralMeasure`, `gnsSpectralMeasure_eq_gns_diagMeasure`: the
  spectral probability measure $\mu_a^\chi$ induced by the GNS representation of a state $\chi$.
* `Papers.arxiv_2508_00708.IsSzegoPair`: Definition 2.6 of a Szegő pair $\{\{P_N\}, \chi\}$.
* `Papers.arxiv_2508_00708.isSzegoPair_iff`: Theorem 2.7 (Bédos Theorem 6),
  characterizing Szegő pairs by trace-per-unit-volume convergence and the Følner condition.

## Source correspondence

* `main.tex` (`arXiv:2508.00708`):
  * Section 1, Eq. (3): `empiricalSpectralMeasure`.
  * Section 2, Lemma 2.5 (`\cite{MR1458766}`, Lemma 1): `IsFolnerSequence`,
    `isFolnerSequence_iff_one_sub`.
  * Section 2, Definition 2.6 (`\cite{MR1458766}`): `IsSzegoPair`.
  * Section 2, Theorem 2.7 (`\cite{MR1458766}`, Theorem 6): `isSzegoPair_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped CStarAlgebra InnerProductSpace ComplexOrder ENNReal Polynomial

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

namespace Papers.arxiv_2508_00708

/-! ### 1. Finite-Dimensional Subspace Projections, Ranks, and Traces -/

private instance instCompleteSpaceFiniteDimensionalSubmodule
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K : Submodule ℂ H)
    [FiniteDimensional ℂ K] : CompleteSpace K :=
  FiniteDimensional.completeSpace ℂ K

private instance instHasOrthogonalProjectionFiniteDimensionalSubmodule
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ H) [FiniteDimensional ℂ K] : K.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace K

/-- Scoped $C^*$-algebra structure on a norm-closed unital $*$-subalgebra of $B(H)$. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instCStarAlgebraStarSubalgebra {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (𝒜 : Set (H →L[ℂ] H))] :
    CStarAlgebra 𝒜 :=
  StarSubalgebra.cstarAlgebra 𝒜

/-- Scoped star-ordered ring structure on a norm-closed unital $*$-subalgebra of $B(H)$. -/
noncomputable scoped instance instStarOrderedRingStarSubalgebra.{u} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (𝒜 : Set (H →L[ℂ] H))] :
    StarOrderedRing 𝒜 :=
  StarOrderedRing.of_nonneg_iff' (R := 𝒜)
    (fun {x y} hxy z => by
      change (x : H →L[ℂ] H) ≤ (y : H →L[ℂ] H) at hxy
      exact add_le_add_right hxy (z : H →L[ℂ] H))
    (fun x => by
      constructor
      · intro hx
        have hx' : 0 ≤ (x : H →L[ℂ] H) := hx
        let y : 𝒜 := ⟨cfc Real.sqrt (x : H →L[ℂ] H), cfc_mem (𝕜' := ℂ) Real.sqrt x.2⟩
        refine ⟨y, Subtype.ext ?_⟩
        change (x : H →L[ℂ] H) =
          star (cfc Real.sqrt (x : H →L[ℂ] H)) * cfc Real.sqrt (x : H →L[ℂ] H)
        rw [(IsSelfAdjoint.of_nonneg (cfc_nonneg fun t _ => Real.sqrt_nonneg t)).star_eq,
          ← cfc_mul Real.sqrt Real.sqrt (x : H →L[ℂ] H),
          cfc_congr fun t ht => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hx' ht),
          cfc_id' ℝ (x : H →L[ℂ] H)]
      · rintro ⟨y, rfl⟩
        change 0 ≤ star (y : H →L[ℂ] H) * (y : H →L[ℂ] H)
        exact star_mul_self_nonneg (y : H →L[ℂ] H))

theorem isPositive_of_starSubalgebra_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H))
    {x : 𝒜} (hx : (0 : 𝒜) ≤ x) :
    (x : H →L[ℂ] H).IsPositive := by
  have hx' : (0 : H →L[ℂ] H) ≤ (x : H →L[ℂ] H) := hx
  have hcoe_eq :
      (x : H →L[ℂ] H) =
        star (cfc Real.sqrt (x : H →L[ℂ] H)) * cfc Real.sqrt (x : H →L[ℂ] H) := by
    rw [(IsSelfAdjoint.of_nonneg (cfc_nonneg fun t _ => Real.sqrt_nonneg t)).star_eq,
      ← cfc_mul Real.sqrt Real.sqrt (x : H →L[ℂ] H),
      cfc_congr fun t ht => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hx' ht),
      cfc_id' ℝ (x : H →L[ℂ] H)]
  rw [hcoe_eq]
  refine ⟨fun u w => ?_, fun v => ?_⟩
  · change ⟪(star (cfc Real.sqrt (x : H →L[ℂ] H)) * cfc Real.sqrt (x : H →L[ℂ] H)) u, w⟫_ℂ =
      ⟪u, (star (cfc Real.sqrt (x : H →L[ℂ] H)) * cfc Real.sqrt (x : H →L[ℂ] H)) w⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (IsSelfAdjoint.of_nonneg (star_mul_self_nonneg _)).star_eq]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    exact inner_self_nonneg

/-- The orthogonal projection $P_N \in \mathcal{B}(H)$ onto the $N$-th finite-dimensional subspace
$K_N \subseteq H$. -/
@[nolint defsWithUnderscore]
noncomputable def subspaceProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) :
    H →L[ℂ] H :=
  (K N).starProjection

theorem subspaceProj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) :
    subspaceProj K N = (K N).starProjection := by
  unfold subspaceProj; rfl

/-- The rank $\mathrm{rank}(P_N) = \dim_{\mathbb{C}} K_N$. -/
@[expose, nolint defsWithUnderscore] public noncomputable def subspaceRank {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K : ℕ → Submodule ℂ H) (N : ℕ) :
    ℕ :=
  Module.finrank ℂ (K N)

/-- The trace $\mathrm{Tr}(P_N A P_N)$ computed on the finite-dimensional compression
$P_N A|_{K_N} \in \mathcal{B}(K_N)$. -/
@[nolint defsWithUnderscore]
noncomputable def subspaceTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ)
    (A : H →L[ℂ] H) : ℂ :=
  LinearMap.trace ℂ (K N) (A.compression (K N).subtypeL : K N →L[ℂ] K N)

theorem subspaceTrace_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ)
    (A : H →L[ℂ] H) :
    subspaceTrace K N A =
      LinearMap.trace ℂ (K N) (A.compression (K N).subtypeL : K N →L[ℂ] K N) := by
  unfold subspaceTrace; rfl

theorem subspaceProj_apply_of_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ)
    (u : K N) :
    subspaceProj K N (u : H) = (u : H) :=
  (K N).starProjection_eq_self_iff.mpr u.2

theorem subspaceProj_mul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) :
    subspaceProj K N * subspaceProj K N = subspaceProj K N := by
  ext x
  exact (K N).starProjection_eq_self_iff.mpr ((K N).starProjection_apply_mem x)

theorem adjoint_subspaceProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) :
    ContinuousLinearMap.adjoint (subspaceProj K N) = subspaceProj K N := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact isSelfAdjoint_starProjection (K N)

private theorem one_sub_subspaceProj_apply_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) (u : K N) :
    (1 - subspaceProj K N) (u : H) = 0 := by
  rw [sub_apply, one_apply_eq_self, subspaceProj_apply_of_mem, sub_self]

private theorem coe_compression_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ)
    (A : H →L[ℂ] H) (u : K N) :
    (A.compression (K N).subtypeL u : H) = subspaceProj K N (A (u : H)) := by
  rw [ContinuousLinearMap.compression_apply, Submodule.adjoint_subtypeL]
  rfl

private theorem trace_clm_eq_sum_orthonormalBasis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) :
    LinearMap.trace ℂ E (T : E →ₗ[ℂ] E) = ∑ i : ι, ⟪b i, T (b i)⟫_ℂ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (LinearMap.toMatrix b.toBasis b.toBasis (T : E →ₗ[ℂ] E)) i i = ⟪b i, T (b i)⟫_ℂ
  rw [LinearMap.toMatrix_apply, b.coe_toBasis]
  exact b.repr_apply_apply (T (b i)) i

theorem subspaceTrace_eq_sum_orthonormalBasis {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) [Fintype ι]
    (b : OrthonormalBasis ι ℂ (K N)) (A : H →L[ℂ] H) :
    subspaceTrace K N A = ∑ i : ι, ⟪(b i : H), A (b i : H)⟫_ℂ := by
  unfold subspaceTrace
  rw [trace_clm_eq_sum_orthonormalBasis b]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ContinuousLinearMap.inner_compression_apply A (K N).subtypeL (b i) (b i)

private theorem hilbertSchmidtEnergy_subspaceProj {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) (e : HilbertBasis ι ℂ H) :
    (subspaceProj K N).hilbertSchmidtEnergy e = (subspaceRank K N : ℝ≥0∞) := by
  let b : OrthonormalBasis (Fin (subspaceRank K N)) ℂ (K N) := stdOrthonormalBasis ℂ (K N)
  have h1 :
      (subspaceProj K N).hilbertSchmidtEnergy e =
        ((K N).orthogonalProjectionOnto).hilbertSchmidtEnergy e := by
    simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    refine tsum_congr fun i => ?_
    change ‖((K N).starProjection (e i))‖ₑ ^ 2 =
      ‖(K N).orthogonalProjectionOnto (e i)‖ₑ ^ 2
    rw [(K N).starProjection_apply, ← eNorm_norm, Submodule.norm_coe, eNorm_norm]
  rw [h1, ← Submodule.adjoint_subtypeL,
    ContinuousLinearMap.hilbertSchmidtEnergy_adjoint (K N).subtypeL b.toHilbertBasis e,
    ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
  simp [b.coe_toHilbertBasis, ← eNorm_norm, Submodule.norm_coe, b.orthonormal.norm_eq_one]
  norm_num

/-- $\|P_N\|_2 = \sqrt{\mathrm{rank}(P_N)}$. -/
theorem hilbertSchmidtNorm_subspaceProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) :
    (subspaceProj K N).hilbertSchmidtNorm = Real.sqrt (subspaceRank K N : ℝ) := by
  obtain ⟨_, e, -⟩ := exists_hilbertBasis ℂ H
  rw [(subspaceProj K N).hilbertSchmidtNorm_eq_sqrt e,
    hilbertSchmidtEnergy_subspaceProj K N e, ENNReal.toReal_natCast]

/-! ### 2. Følner Sequences and Lemma 2.5 (Bédos Lemma 1) -/

/-- A sequence of finite-dimensional subspaces $\{K_N\}$ (with projections $P_N$) is a **Følner
sequence** for $\mathcal{A} \subseteq \mathcal{B}(H)$ if
$\lim_{N \to \infty} \|A P_N - P_N A\|_2 / \|P_N\|_2 = 0$ for every $A \in \mathcal{A}$. -/
@[nolint defsWithUnderscore]
def IsFolnerSequence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)]
    (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ A ∈ 𝒜,
    Tendsto
      (fun N : ℕ =>
        (A * subspaceProj K N - subspaceProj K N * A).hilbertSchmidtNorm /
          (subspaceProj K N).hilbertSchmidtNorm)
      atTop (nhds 0)

private theorem hilbertSchmidtEnergy_one_sub_mul_comp_le {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) (X Y : H →L[ℂ] H) (e : HilbertBasis ι ℂ H) :
    (X * subspaceProj K N * Y).hilbertSchmidtEnergy e ≤
      ‖X‖ₑ ^ 2 * (subspaceRank K N : ℝ≥0∞) * ‖Y‖ₑ ^ 2 := by
  calc
    (X * subspaceProj K N * Y).hilbertSchmidtEnergy e
      ≤ ‖X‖ₑ ^ 2 * (subspaceProj K N).hilbertSchmidtEnergy e * ‖Y‖ₑ ^ 2 :=
        ContinuousLinearMap.hilbertSchmidtEnergy_comp_comp_le X (subspaceProj K N) Y e e
    _ = ‖X‖ₑ ^ 2 * (subspaceRank K N : ℝ≥0∞) * ‖Y‖ₑ ^ 2 := by
        rw [hilbertSchmidtEnergy_subspaceProj]

private theorem hilbertSchmidtEnergy_one_sub_mul_ne_top {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) (X Y : H →L[ℂ] H) (e : HilbertBasis ι ℂ H) :
    (X * subspaceProj K N * Y).hilbertSchmidtEnergy e ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (hilbertSchmidtEnergy_one_sub_mul_comp_le K N X Y e)
  simp [ENNReal.mul_eq_top]

/-- Orthogonal Hilbert–Schmidt decomposition:
$\|A P_N - P_N A\|_2^2 = \|(I - P_N) A P_N\|_2^2 + \|(I - P_N) A^* P_N\|_2^2$. -/
theorem hilbertSchmidtNorm_sq_commutator_subspaceProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) (A : H →L[ℂ] H) :
    (A * subspaceProj K N - subspaceProj K N * A).hilbertSchmidtNorm ^ 2 =
      ((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm ^ 2 +
        ((1 - subspaceProj K N) * ContinuousLinearMap.adjoint A *
          subspaceProj K N).hilbertSchmidtNorm ^ 2 := by
  obtain ⟨_, e, -⟩ := exists_hilbertBasis ℂ H
  let P := subspaceProj K N
  let X : H →L[ℂ] H := (1 - P) * A * P
  let Y : H →L[ℂ] H := P * A * (1 - P)
  have hP2 : P * P = P := subspaceProj_mul_self K N
  have hPadj : ContinuousLinearMap.adjoint P = P := adjoint_subspaceProj K N
  have hsplit : A * P - P * A = X - Y := by
    dsimp only [X, Y]
    noncomm_ring
  have horth_vec : ∀ x : H, ‖(X - Y) x‖ ^ 2 = ‖X x‖ ^ 2 + ‖Y x‖ ^ 2 := by
    intro x
    have hinner : inner ℂ (X x) (Y x) = 0 := by
      have hX : X x = (1 - P) (A (P x)) := rfl
      have hY : Y x = P (A ((1 - P) x)) := rfl
      rw [hX, hY, ← ContinuousLinearMap.adjoint_inner_left, hPadj]
      have hP0 : P ((1 - P) (A (P x))) = 0 := by
        have hmul : P * (1 - P) = 0 := by
          rw [mul_sub, mul_one, hP2, sub_self]
        exact congr_fun (congr_arg DFunLike.coe hmul) (A (P x))
      rw [hP0, inner_zero_left]
    rw [sub_apply, @norm_sub_sq ℂ H _ _ _ (X x) (Y x), hinner, map_zero, mul_zero, sub_zero]
  have hX_fin : X.hilbertSchmidtEnergy e ≠ ⊤ := by
    simpa only [X, mul_one] using
      hilbertSchmidtEnergy_one_sub_mul_ne_top K N ((1 - P) * A) 1 e
  have hY_fin : Y.hilbertSchmidtEnergy e ≠ ⊤ := by
    have hY' : Y = 1 * P * (A * (1 - P)) := by
      dsimp only [Y]
      noncomm_ring
    rw [hY']
    exact hilbertSchmidtEnergy_one_sub_mul_ne_top K N 1 (A * (1 - P)) e
  have henergy_add :
      (A * P - P * A).hilbertSchmidtEnergy e =
        X.hilbertSchmidtEnergy e + Y.hilbertSchmidtEnergy e := by
    rw [hsplit]
    simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def, ← tsum_add]
    refine tsum_congr fun i => ?_
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), horth_vec]
  have hadjY :
      ContinuousLinearMap.adjoint Y =
        (1 - P) * ContinuousLinearMap.adjoint A * P := by
    dsimp only [Y]
    simp only [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_sub, star_one, mul_assoc]
    rw [ContinuousLinearMap.star_eq_adjoint, hPadj]
  rw [← hadjY, Y.hilbertSchmidtNorm_adjoint, (A * P - P * A).sq_hilbertSchmidtNorm e,
    X.sq_hilbertSchmidtNorm e, Y.sq_hilbertSchmidtNorm e, henergy_add,
    ENNReal.toReal_add hX_fin hY_fin]

/-- **Lemma 2.5** (`\cite{MR1458766}`, Lemma 1): $\{P_N\}$ is a Følner sequence for $\mathcal{A}$
if and only if $\lim_{N \to \infty} \|(I - P_N) A P_N\|_2 / \|P_N\|_2 = 0$ for all
$A \in \mathcal{A}$. -/
theorem isFolnerSequence_iff_one_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)]
    (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) :
    IsFolnerSequence K 𝒜 ↔
      ∀ A ∈ 𝒜,
        Tendsto
          (fun N : ℕ =>
            ((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm /
              (subspaceProj K N).hilbertSchmidtNorm)
          atTop (nhds 0) := by
  constructor
  · intro hFolner A hA
    have h0 := hFolner A hA
    rw [Metric.tendsto_nhds] at h0 ⊢
    intro ε hε
    filter_upwards [h0 ε hε] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))] at hN ⊢
    have hsq := hilbertSchmidtNorm_sq_commutator_subspaceProj K N A
    have hle :
        ((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm ≤
          (A * subspaceProj K N - subspaceProj K N * A).hilbertSchmidtNorm := by
      have hsq_le :
          ((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm ^ 2 ≤
            (A * subspaceProj K N - subspaceProj K N * A).hilbertSchmidtNorm ^ 2 := by
        have hnonneg :
            0 ≤ ((1 - subspaceProj K N) * ContinuousLinearMap.adjoint A *
              subspaceProj K N).hilbertSchmidtNorm ^ 2 := sq_nonneg _
        linarith
      nlinarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg
          ((1 - subspaceProj K N) * A * subspaceProj K N),
        ContinuousLinearMap.hilbertSchmidtNorm_nonneg
          (A * subspaceProj K N - subspaceProj K N * A)]
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right hle (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)) hN
  · intro hOneSub A hA
    have hA_star : ContinuousLinearMap.adjoint A ∈ 𝒜 := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact star_mem hA
    have h1 := hOneSub A hA
    have h2 := hOneSub (ContinuousLinearMap.adjoint A) hA_star
    have hsq_tendsto :
        Tendsto
          (fun N : ℕ =>
            ((A * subspaceProj K N - subspaceProj K N * A).hilbertSchmidtNorm /
              (subspaceProj K N).hilbertSchmidtNorm) ^ 2)
          atTop (nhds 0) := by
      have hsum :
          Tendsto
            (fun N : ℕ =>
              (((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm /
                (subspaceProj K N).hilbertSchmidtNorm) ^ 2 +
              (((1 - subspaceProj K N) * ContinuousLinearMap.adjoint A *
                subspaceProj K N).hilbertSchmidtNorm /
                (subspaceProj K N).hilbertSchmidtNorm) ^ 2)
            atTop (nhds (0 ^ 2 + 0 ^ 2)) :=
        (h1.pow 2).add (h2.pow 2)
      rw [sq, mul_zero, add_zero] at hsum
      refine hsum.congr fun N => ?_
      rw [div_pow, div_pow, div_pow, ← add_div,
        hilbertSchmidtNorm_sq_commutator_subspaceProj K N A]
    have hsqrt := hsq_tendsto.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun N => ?_
    exact Real.sqrt_sq (div_nonneg
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))

/-! ### 3. Empirical Eigenvalue Distributions, GNS Measures, and Szegő Pairs -/

/-- The normalized empirical eigenvalue distribution $\mu_A^N$ (Eq. (3)) of the
finite-dimensional compression $P_N A|_{K_N}$ for a self-adjoint operator $A \in \mathcal{B}(H)$,
counting eigenvalues according to multiplicity. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalSpectralMeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    Measure ℝ :=
  ((subspaceRank K N : ℝ≥0∞)⁻¹) •
    ∑ i : Fin (subspaceRank K N),
      Measure.dirac
        ((ContinuousLinearMap.isSymmetric_compression (K N).subtypeL
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA)).eigenvalues rfl i)

private theorem integrable_sum_dirac_finset {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {g : ℝ → ℝ} :
    Integrable g (∑ i ∈ s, Measure.dirac (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (integrable_dirac (by simp)).add_measure ih

theorem integral_empiricalSpectralMeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (g : ℝ → ℝ) :
    ∫ x, g x ∂(empiricalSpectralMeasure K N hA) =
      (∑ i : Fin (subspaceRank K N),
        g ((ContinuousLinearMap.isSymmetric_compression (K N).subtypeL
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA)).eigenvalues
            (n := subspaceRank K N) rfl i)) /
        (subspaceRank K N : ℝ) := by
  unfold empiricalSpectralMeasure subspaceRank
  have hsum :
      ∀ (f : Fin (Module.finrank ℂ (K N)) → ℝ)
        (s : Finset (Fin (Module.finrank ℂ (K N)))),
        ∫ x, g x ∂(∑ i ∈ s, Measure.dirac (f i)) = ∑ i ∈ s, g (f i) := by
    intro f s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure (integrable_dirac (by simp)) (integrable_sum_dirac_finset s _),
        integral_dirac, ih]
  rw [integral_smul_measure, hsum _ Finset.univ, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div]

private theorem finset_sum_measure_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (A : Set ℝ) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

theorem isProbabilityMeasure_empiricalSpectralMeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] {N : ℕ} (hRank : 0 < subspaceRank K N)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsProbabilityMeasure (empiricalSpectralMeasure K N hA) where
  measure_univ := by
    unfold empiricalSpectralMeasure
    rw [smul_apply, finset_sum_measure_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hRank.ne') (ENNReal.natCast_ne_top _)

theorem integral_pow_empiricalSpectralMeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (k : ℕ) :
    ((∫ x, x ^ k ∂(empiricalSpectralMeasure K N hA) : ℝ) : ℂ) =
      LinearMap.trace ℂ (K N)
        (((A.compression (K N).subtypeL) ^ k : K N →L[ℂ] K N) : K N →ₗ[ℂ] K N) /
        (subspaceRank K N : ℂ) := by
  rw [integral_empiricalSpectralMeasure K N hA (fun x : ℝ => x ^ k),
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  unfold subspaceRank
  congr 1
  let hSym := ContinuousLinearMap.isSymmetric_compression (K N).subtypeL
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA)
  let e := hSym.eigenvectorBasis rfl
  have heig1 : ∀ i, A.compression (K N).subtypeL (e i) = (hSym.eigenvalues rfl i : ℂ) • e i :=
    fun i => hSym.apply_eigenvectorBasis rfl i
  rw [trace_clm_eq_sum_orthonormalBasis e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heig :
      ((A.compression (K N).subtypeL) ^ k) (e i) =
        ((hSym.eigenvalues rfl i : ℂ) ^ k) • e i := by
    induction k with
    | zero => simp
    | succ k ihk =>
      have hmul :
          ((A.compression (K N).subtypeL) ^ (k + 1)) (e i) =
            (A.compression (K N).subtypeL) (((A.compression (K N).subtypeL) ^ k) (e i)) := by
        rw [pow_succ']
        rfl
      rw [hmul, ihk, map_smul, heig1 i, smul_smul, pow_succ]
  rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one]
  simp [Complex.ofReal_pow]

theorem empiricalSpectralMeasure_compl_Icc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    empiricalSpectralMeasure K N hA (Set.Icc (-‖A‖) ‖A‖)ᶜ = 0 := by
  unfold empiricalSpectralMeasure subspaceRank
  rw [smul_apply, finset_sum_measure_apply]
  simp only [smul_eq_mul, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.dirac_apply' _ (measurableSet_Icc.compl), Set.indicator_of_notMem]
  rw [Set.notMem_compl_iff, Set.mem_Icc, abs_le.symm]
  let hSym := ContinuousLinearMap.isSymmetric_compression (K N).subtypeL
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA)
  let e := hSym.eigenvectorBasis rfl
  have heig : A.compression (K N).subtypeL (e i) = (hSym.eigenvalues rfl i : ℂ) • e i :=
    hSym.apply_eigenvectorBasis rfl i
  have hnorm_ev :
      |hSym.eigenvalues rfl i| = ‖A.compression (K N).subtypeL (e i)‖ := by
    rw [heig, norm_smul, e.orthonormal.norm_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_ev]
  calc
    ‖A.compression (K N).subtypeL (e i)‖
      ≤ ‖subspaceProj K N (A (e i : H))‖ := by
        rw [← coe_compression_apply, Submodule.norm_coe]
    _ ≤ ‖A (e i : H)‖ := (K N).norm_starProjection_apply_le _
    _ ≤ ‖A‖ * ‖(e i : H)‖ := A.le_opNorm _
    _ = ‖A‖ := by rw [Submodule.norm_coe, e.orthonormal.norm_eq_one, mul_one]

/-- The Borel spectral probability measure $\mu_a^\chi$ on $\mathbb{R}$ associated with a state
$\chi$ on a unital $C^*$-algebra $\mathcal{A}$ and a self-adjoint element $a \in \mathcal{A}$. -/
@[nolint defsWithUnderscore]
noncomputable def gnsSpectralMeasure {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜] (χ : 𝒜 →ₚ[ℂ] ℂ) (a : 𝒜) : Measure ℝ :=
  χ.law a

/-- Identification of `gnsSpectralMeasure χ a` with the scalar spectral measure of the GNS
operator $\pi_\chi(a)$ at the canonical GNS cyclic vector $\xi_\chi$ (Section 2). -/
theorem gnsSpectralMeasure_eq_gns_diagMeasure {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜] (χ : 𝒜 →ₚ[ℂ] ℂ) {a : 𝒜} (ha : IsSelfAdjoint a) :
    let _ : IsStarNormal (χ.gnsStarAlgHom a) := (ha.map χ.gnsStarAlgHom).isStarNormal
    gnsSpectralMeasure χ a =
      ((χ.gnsStarAlgHom a).diagMeasure χ.gnsVector).map
        (fun z : spectrum ℂ (χ.gnsStarAlgHom a) => (z : ℂ).re) :=
  χ.law_eq_map_gns_diagMeasure ha

/-- **Definition 2.6** (`\cite{MR1458766}`): $\{\{P_N\}, \chi\}$ is a **Szegő pair** for a
unital $C^*$-subalgebra $\mathcal{A} \subseteq \mathcal{B}(H)$ if for every self-adjoint
$A \in \mathcal{A}$ and every continuous function $g \in C(\mathbb{R}, \mathbb{R})$,
$$\lim_{N \to \infty} \int_{\mathbb{R}} g\, d\mu_A^N = \int_{\mathbb{R}} g\, d\mu_A^\chi.$$ -/
@[nolint defsWithUnderscore]
def IsSzegoPair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)]
    (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (𝒜 : Set (H →L[ℂ] H))]
    (χ : 𝒜 →ₚ[ℂ] ℂ) : Prop :=
  ∀ (a : 𝒜) (ha : IsSelfAdjoint a) (g : C(ℝ, ℝ)),
    Tendsto
      (fun N : ℕ => ∫ x, g x ∂(empiricalSpectralMeasure K N (ha.map 𝒜.subtype)))
      atTop
      (nhds (∫ x, g x ∂(gnsSpectralMeasure χ a)))

theorem isSzegoPair_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)]
    (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (𝒜 : Set (H →L[ℂ] H))]
    (χ : 𝒜 →ₚ[ℂ] ℂ) :
    IsSzegoPair K 𝒜 χ ↔
      ∀ (a : 𝒜) (ha : IsSelfAdjoint a) (g : C(ℝ, ℝ)),
        Tendsto
          (fun N : ℕ => ∫ x, g x ∂(empiricalSpectralMeasure K N (ha.map 𝒜.subtype)))
          atTop
          (nhds (∫ x, g x ∂(gnsSpectralMeasure χ a))) := by
  unfold IsSzegoPair; rfl

/-! ### 4. Bédos's Characterization of Szegő Pairs (Theorem 2.7) -/

private theorem sum_norm_one_sub_subspaceProj_mul_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (N : ℕ) (X : H →L[ℂ] H) :
    (∑ i : Fin (subspaceRank K N),
        ‖((1 - subspaceProj K N) * X * subspaceProj K N)
          (stdOrthonormalBasis ℂ (K N) i : H)‖ ^ 2) ≤
      ((1 - subspaceProj K N) * X * subspaceProj K N).hilbertSchmidtNorm ^ 2 := by
  obtain ⟨_, e, -⟩ := exists_hilbertBasis ℂ H
  let b : OrthonormalBasis (Fin (subspaceRank K N)) ℂ (K N) := stdOrthonormalBasis ℂ (K N)
  let Z : H →L[ℂ] H := (1 - subspaceProj K N) * X * subspaceProj K N
  have hZ_fin : Z.hilbertSchmidtEnergy e ≠ ⊤ :=
    hilbertSchmidtEnergy_one_sub_mul_ne_top K N ((1 - subspaceProj K N) * X) 1 e
  have hcomp :
      (Z ∘L (K N).subtypeL).hilbertSchmidtEnergy b.toHilbertBasis ≤
        Z.hilbertSchmidtEnergy e := by
    calc
      (Z ∘L (K N).subtypeL).hilbertSchmidtEnergy b.toHilbertBasis
        ≤ Z.hilbertSchmidtEnergy e * ‖(K N).subtypeL‖ₑ ^ 2 :=
          ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_right Z (K N).subtypeL
            b.toHilbertBasis e
      _ ≤ Z.hilbertSchmidtEnergy e * 1 ^ 2 := by
          gcongr
          exact ContinuousLinearMap.opENorm_le_bound _ fun u => by
            rw [Submodule.subtypeL_apply, ← ofReal_norm, ← ofReal_norm, Submodule.norm_coe,
              one_mul]
      _ = Z.hilbertSchmidtEnergy e := by simp
  rw [Z.sq_hilbertSchmidtNorm e]
  have hsum_enorm :
      ENNReal.ofReal (∑ i : Fin (subspaceRank K N), ‖Z (b i : H)‖ ^ 2) =
        (Z ∘L (K N).subtypeL).hilbertSchmidtEnergy b.toHilbertBasis := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b.coe_toHilbertBasis, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  change (ENNReal.ofReal (∑ i : Fin (subspaceRank K N), ‖Z (b i : H)‖ ^ 2)).toReal ≤ _
  rw [hsum_enorm]
  exact ENNReal.toReal_mono hZ_fin hcomp

private theorem opNorm_clm_pow_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (k : ℕ) :
    ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  induction k with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ m ihm =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ihm (norm_nonneg A))

private theorem exists_bound_compression_pow_sub_pow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (A : H →L[ℂ] H) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      Real.sqrt (∑ i : Fin (subspaceRank K N),
        ‖(((A.compression (K N).subtypeL) ^ k) (stdOrthonormalBasis ℂ (K N) i) : H) -
          (A ^ k) (stdOrthonormalBasis ℂ (K N) i : H)‖ ^ 2) ≤
        C * ((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun N => ?_⟩
    simp
  | succ k ihk =>
    rcases ihk with ⟨C, hC0, hC⟩
    refine ⟨2 * ‖A‖ * C + ‖A‖ ^ k, by positivity, fun N => ?_⟩
    let b : OrthonormalBasis (Fin (subspaceRank K N)) ℂ (K N) := stdOrthonormalBasis ℂ (K N)
    let P := subspaceProj K N
    let T := A.compression (K N).subtypeL
    let δ : Fin (subspaceRank K N) → H := fun i => ((T ^ k) (b i) : H) - (A ^ k) (b i : H)
    have hstep_vec :
        ∀ i : Fin (subspaceRank K N),
          (((T ^ (k + 1)) (b i) : H) - (A ^ (k + 1)) (b i : H)) =
            P (A (δ i)) + (1 - P) (A ((1 - P) (δ i))) -
              ((1 - P) * A * P) ((A ^ k) (b i : H)) := by
      intro i
      have hT_succ : ((T ^ (k + 1)) (b i) : H) = P (A ((T ^ k) (b i) : H)) := by
        have hmul : (T ^ (k + 1)) (b i) = T ((T ^ k) (b i)) := by rw [pow_succ']; rfl
        rw [hmul]
        exact coe_compression_apply K N A ((T ^ k) (b i))
      have hA_succ : (A ^ (k + 1)) (b i : H) = A ((A ^ k) (b i : H)) := by
        rw [pow_succ']; rfl
      have hdecomp :
          (A ^ k) (b i : H) = P ((A ^ k) (b i : H)) + (1 - P) ((A ^ k) (b i : H)) := by
        simp [sub_apply]
      have h1P_Ak : (1 - P) ((A ^ k) (b i : H)) = -(1 - P) (δ i) := by
        dsimp only [δ]
        rw [map_sub, one_sub_subspaceProj_apply_of_mem K N ((T ^ k) (b i)), zero_sub, neg_neg]
      rw [hT_succ, hA_succ]
      calc
        P (A ((T ^ k) (b i) : H)) - A ((A ^ k) (b i : H))
          = P (A (δ i)) - (1 - P) (A ((A ^ k) (b i : H))) := by
              dsimp only [δ]
              rw [map_sub, map_sub, sub_apply, one_apply_eq_self]
              abel
        _ = P (A (δ i)) -
              (1 - P) (A (P ((A ^ k) (b i : H)) + (1 - P) ((A ^ k) (b i : H)))) := by
              conv_lhs => rw [hdecomp]
        _ = P (A (δ i)) + (1 - P) (A ((1 - P) (δ i))) -
              ((1 - P) * A * P) ((A ^ k) (b i : H)) := by
              rw [map_add, map_add, h1P_Ak, map_neg, map_neg]
              change P (A (δ i)) - (((1 - P) * A * P) ((A ^ k) (b i : H)) +
                -(1 - P) (A ((1 - P) (δ i)))) = _
              abel
    have hnorm_P : ‖P‖ ≤ 1 := (K N).starProjection_norm_le
    have hnorm_1P : ‖1 - P‖ ≤ 1 := by
      rw [show (1 : H →L[ℂ] H) - P = (K N)ᗮ.starProjection from
        (K N).starProjection_orthogonal'.symm]
      exact (K N)ᗮ.starProjection_norm_le
    have hvec_bound :
        ∀ i : Fin (subspaceRank K N),
          ‖((T ^ (k + 1)) (b i) : H) - (A ^ (k + 1)) (b i : H)‖ ≤
            (2 * ‖A‖) * ‖δ i‖ + ‖((1 - P) * A * P) ((A ^ k) (b i : H))‖ := by
      intro i
      rw [hstep_vec i]
      have h1 : ‖P (A (δ i))‖ ≤ ‖A‖ * ‖δ i‖ := by
        calc
          ‖P (A (δ i))‖ ≤ ‖P‖ * ‖A (δ i)‖ := P.le_opNorm _
          _ ≤ 1 * (‖A‖ * ‖δ i‖) := mul_le_mul hnorm_P (A.le_opNorm _) (norm_nonneg _) zero_le_one
          _ = ‖A‖ * ‖δ i‖ := one_mul _
      have h2 : ‖(1 - P) (A ((1 - P) (δ i)))‖ ≤ ‖A‖ * ‖δ i‖ := by
        calc
          ‖(1 - P) (A ((1 - P) (δ i)))‖
            ≤ ‖1 - P‖ * ‖A ((1 - P) (δ i))‖ := (1 - P).le_opNorm _
          _ ≤ 1 * (‖A‖ * ‖(1 - P) (δ i)‖) :=
              mul_le_mul hnorm_1P (A.le_opNorm _) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (‖A‖ * (1 * ‖δ i‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (le_trans ((1 - P).le_opNorm (δ i))
                    (mul_le_mul_of_nonneg_right hnorm_1P (norm_nonneg _)))
                  (norm_nonneg _))
                zero_le_one
          _ = ‖A‖ * ‖δ i‖ := by ring
      calc
        ‖P (A (δ i)) + (1 - P) (A ((1 - P) (δ i))) - ((1 - P) * A * P) ((A ^ k) (b i : H))‖
          ≤ ‖P (A (δ i)) + (1 - P) (A ((1 - P) (δ i)))‖ +
              ‖((1 - P) * A * P) ((A ^ k) (b i : H))‖ := norm_sub_le _ _
        _ ≤ ‖P (A (δ i))‖ + ‖(1 - P) (A ((1 - P) (δ i)))‖ +
              ‖((1 - P) * A * P) ((A ^ k) (b i : H))‖ := by
              gcongr
              exact norm_add_le _ _
        _ ≤ (2 * ‖A‖) * ‖δ i‖ + ‖((1 - P) * A * P) ((A ^ k) (b i : H))‖ := by linarith
    let v₁ : EuclideanSpace ℂ (Fin (subspaceRank K N)) :=
      WithLp.toLp 2 (fun i => ((2 * ‖A‖ * ‖δ i‖ : ℝ) : ℂ))
    let v₂ : EuclideanSpace ℂ (Fin (subspaceRank K N)) :=
      WithLp.toLp 2 (fun i => (‖((1 - P) * A * P) ((A ^ k) (b i : H))‖ : ℂ))
    have hv₁_norm :
        ‖v₁‖ = (2 * ‖A‖) * Real.sqrt (∑ i, ‖δ i‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp only [v₁, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 2 * ‖A‖ * ‖δ _‖), mul_pow, ← Finset.mul_sum]
      rw [← mul_pow 2 ‖A‖, Real.sqrt_mul (sq_nonneg (2 * ‖A‖)),
        Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖A‖)]
    have hv₂_norm :
        ‖v₂‖ ≤ ‖A‖ ^ k * ((1 - P) * A * P).hilbertSchmidtNorm := by
      rw [EuclideanSpace.norm_eq]
      simp only [v₂, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hsq :
          (∑ i : Fin (subspaceRank K N), ‖((1 - P) * A * P) ((A ^ k) (b i : H))‖ ^ 2) ≤
            (‖A‖ ^ k * ((1 - P) * A * P).hilbertSchmidtNorm) ^ 2 := by
        have h1 :
            (∑ i : Fin (subspaceRank K N),
                ‖(((1 - P) * A * P * (A ^ k)) (b i : H))‖ ^ 2) ≤
              ((1 - P) * A * P * (A ^ k)).hilbertSchmidtNorm ^ 2 := by
          have hproj :
              (1 - P) * A * P * (A ^ k) * P =
                (1 - P) * (A * P * (A ^ k)) * P := by noncomm_ring
          calc
            ∑ i : Fin (subspaceRank K N), ‖(((1 - P) * A * P * (A ^ k)) (b i : H))‖ ^ 2
              = ∑ i : Fin (subspaceRank K N),
                  ‖(((1 - P) * (A * P * (A ^ k)) * P) (b i : H))‖ ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hbi : P (b i : H) = (b i : H) := subspaceProj_apply_of_mem K N (b i)
                  change ‖(1 - P) (A (P ((A ^ k) (b i : H))))‖ ^ 2 =
                    ‖(1 - P) (A (P ((A ^ k) (P (b i : H)))))‖ ^ 2
                  rw [hbi]
            _ ≤ ((1 - P) * (A * P * (A ^ k)) * P).hilbertSchmidtNorm ^ 2 :=
                  sum_norm_one_sub_subspaceProj_mul_le K N (A * P * (A ^ k))
            _ = ((1 - P) * A * P * (A ^ k) * P).hilbertSchmidtNorm ^ 2 := by rw [← hproj]
            _ ≤ ((1 - P) * A * P * (A ^ k)).hilbertSchmidtNorm ^ 2 := by
                  obtain ⟨_, e, -⟩ := exists_hilbertBasis ℂ H
                  have hfin : ((1 - P) * A * P * (A ^ k)).hilbertSchmidtEnergy e ≠ ⊤ :=
                    hilbertSchmidtEnergy_one_sub_mul_ne_top K N ((1 - P) * A) (A ^ k) e
                  have h2 := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le
                    (ContinuousLinearMap.id ℂ H) ((1 - P) * A * P * (A ^ k)) P e hfin
                  simp only [ContinuousLinearMap.id_comp] at h2
                  have h2' :
                      (((1 - P) * A * P * (A ^ k)) ∘SL P).hilbertSchmidtNorm ≤
                        ((1 - P) * A * P * (A ^ k)).hilbertSchmidtNorm := by
                    calc
                      (((1 - P) * A * P * (A ^ k)) ∘SL P).hilbertSchmidtNorm
                        ≤ ‖ContinuousLinearMap.id ℂ H‖ *
                            ((1 - P) * A * P * (A ^ k)).hilbertSchmidtNorm * ‖P‖ := h2
                      _ ≤ 1 * ((1 - P) * A * P * (A ^ k)).hilbertSchmidtNorm * 1 :=
                          mul_le_mul
                            (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le
                              (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
                            hnorm_P (norm_nonneg _)
                            (mul_nonneg zero_le_one
                              (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
                      _ = ((1 - P) * A * P * (A ^ k)).hilbertSchmidtNorm := by ring
                  change (((1 - P) * A * P * (A ^ k)) ∘SL P).hilbertSchmidtNorm ^ 2 ≤ _
                  exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h2' 2
        calc
          ∑ i : Fin (subspaceRank K N), ‖((1 - P) * A * P) ((A ^ k) (b i : H))‖ ^ 2
            ≤ ((1 - P) * A * P * (A ^ k)).hilbertSchmidtNorm ^ 2 := h1
          _ ≤ (((1 - P) * A * P).hilbertSchmidtNorm * ‖A ^ k‖) ^ 2 := by
              obtain ⟨_, e, -⟩ := exists_hilbertBasis ℂ H
              have hfin : ((1 - P) * A * P).hilbertSchmidtEnergy e ≠ ⊤ :=
                hilbertSchmidtEnergy_one_sub_mul_ne_top K N ((1 - P) * A) 1 e
              have h2 := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le
                (ContinuousLinearMap.id ℂ H) ((1 - P) * A * P) (A ^ k) e hfin
              simp only [ContinuousLinearMap.id_comp] at h2
              have h2' :
                  (((1 - P) * A * P) ∘SL (A ^ k)).hilbertSchmidtNorm ≤
                    ((1 - P) * A * P).hilbertSchmidtNorm * ‖A ^ k‖ := by
                calc
                  (((1 - P) * A * P) ∘SL (A ^ k)).hilbertSchmidtNorm
                    ≤ ‖ContinuousLinearMap.id ℂ H‖ *
                        ((1 - P) * A * P).hilbertSchmidtNorm * ‖A ^ k‖ := h2
                  _ ≤ 1 * ((1 - P) * A * P).hilbertSchmidtNorm * ‖A ^ k‖ :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le
                          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
                        (norm_nonneg _)
                  _ = ((1 - P) * A * P).hilbertSchmidtNorm * ‖A ^ k‖ := by rw [one_mul]
              change (((1 - P) * A * P) ∘SL (A ^ k)).hilbertSchmidtNorm ^ 2 ≤ _
              exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h2' 2
          _ ≤ (‖A‖ ^ k * ((1 - P) * A * P).hilbertSchmidtNorm) ^ 2 := by
              refine pow_le_pow_left₀ (mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
                (norm_nonneg _)) ?_ 2
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (opNorm_clm_pow_le A k)
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      calc
        Real.sqrt (∑ i : Fin (subspaceRank K N), ‖((1 - P) * A * P) ((A ^ k) (b i : H))‖ ^ 2)
          ≤ Real.sqrt ((‖A‖ ^ k * ((1 - P) * A * P).hilbertSchmidtNorm) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = ‖A‖ ^ k * ((1 - P) * A * P).hilbertSchmidtNorm :=
            Real.sqrt_sq (mul_nonneg (pow_nonneg (norm_nonneg A) k)
              (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
    have htot_le :
        Real.sqrt (∑ i, ‖((T ^ (k + 1)) (b i) : H) - (A ^ (k + 1)) (b i : H)‖ ^ 2) ≤
          ‖v₁ + v₂‖ := by
      have hsq :
          (∑ i, ‖((T ^ (k + 1)) (b i) : H) - (A ^ (k + 1)) (b i : H)‖ ^ 2) ≤ ‖v₁ + v₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_le_sum fun i _ => ?_
        have hcomp_i :
            ‖(v₁ + v₂) i‖ = (2 * ‖A‖) * ‖δ i‖ + ‖((1 - P) * A * P) ((A ^ k) (b i : H))‖ := by
          change ‖v₁.ofLp i + v₂.ofLp i‖ =
            (2 * ‖A‖) * ‖δ i‖ + ‖((1 - P) * A * P) ((A ^ k) (b i : H))‖
          dsimp only [v₁, v₂]
          rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
        rw [hcomp_i]
        exact pow_le_pow_left₀ (norm_nonneg _) (hvec_bound i) 2
      calc
        Real.sqrt (∑ i, ‖((T ^ (k + 1)) (b i) : H) - (A ^ (k + 1)) (b i : H)‖ ^ 2)
          ≤ Real.sqrt (‖v₁ + v₂‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖v₁ + v₂‖ := Real.sqrt_sq (norm_nonneg _)
    calc
      Real.sqrt (∑ i, ‖((T ^ (k + 1)) (b i) : H) - (A ^ (k + 1)) (b i : H)‖ ^ 2)
        ≤ ‖v₁ + v₂‖ := htot_le
      _ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le _ _
      _ ≤ (2 * ‖A‖) * (C * ((1 - P) * A * P).hilbertSchmidtNorm) +
            ‖A‖ ^ k * ((1 - P) * A * P).hilbertSchmidtNorm := by
          rw [hv₁_norm]
          gcongr
          exact hC N
      _ = (2 * ‖A‖ * C + ‖A‖ ^ k) * ((1 - P) * A * P).hilbertSchmidtNorm := by ring

private theorem tendsto_compression_pow_trace_sub_subspaceTrace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : ℕ → Submodule ℂ H)
    [∀ N, FiniteDimensional ℂ (K N)] (hRank : ∀ᶠ N in atTop, 0 < subspaceRank K N)
    {A : H →L[ℂ] H}
    (hFolner1 :
      Tendsto
        (fun N : ℕ =>
          ((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm /
            (subspaceProj K N).hilbertSchmidtNorm)
        atTop (nhds 0))
    (k : ℕ) :
    Tendsto
      (fun N : ℕ =>
        LinearMap.trace ℂ (K N)
          (((A.compression (K N).subtypeL) ^ k : K N →L[ℂ] K N) : K N →ₗ[ℂ] K N) /
          (subspaceRank K N : ℂ) -
        subspaceTrace K N (A ^ k) / (subspaceRank K N : ℂ))
      atTop (nhds 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_compression_pow_sub_pow K A k
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ (hFolner1.const_mul C |>.trans (by simp))
  filter_upwards [hRank] with N hRN
  rw [norm_norm, ← sub_div, norm_div, Complex.norm_natCast]
  let b : OrthonormalBasis (Fin (subspaceRank K N)) ℂ (K N) := stdOrthonormalBasis ℂ (K N)
  rw [trace_clm_eq_sum_orthonormalBasis b, subspaceTrace_eq_sum_orthonormalBasis K N b,
    ← Finset.sum_sub_distrib]
  have hsum_le :
      ‖∑ i : Fin (subspaceRank K N),
          (⟪b i, ((A.compression (K N).subtypeL) ^ k) (b i)⟫_ℂ -
            ⟪(b i : H), (A ^ k) (b i : H)⟫_ℂ)‖ ≤
        Real.sqrt (subspaceRank K N : ℝ) *
          (C * ((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm) := by
    calc
      ‖∑ i : Fin (subspaceRank K N),
          (⟪b i, ((A.compression (K N).subtypeL) ^ k) (b i)⟫_ℂ -
            ⟪(b i : H), (A ^ k) (b i : H)⟫_ℂ)‖
        ≤ ∑ i : Fin (subspaceRank K N),
            ‖⟪b i, ((A.compression (K N).subtypeL) ^ k) (b i)⟫_ℂ -
              ⟪(b i : H), (A ^ k) (b i : H)⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (subspaceRank K N),
            ‖(((A.compression (K N).subtypeL) ^ k) (b i) : H) - (A ^ k) (b i : H)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hinner_eq :
              ⟪b i, ((A.compression (K N).subtypeL) ^ k) (b i)⟫_ℂ -
                ⟪(b i : H), (A ^ k) (b i : H)⟫_ℂ =
                ⟪(b i : H),
                  (((A.compression (K N).subtypeL) ^ k) (b i) : H) - (A ^ k) (b i : H)⟫_ℂ := by
            rw [inner_sub_right]
            rfl
          rw [hinner_eq]
          calc
            ‖⟪(b i : H),
                (((A.compression (K N).subtypeL) ^ k) (b i) : H) - (A ^ k) (b i : H)⟫_ℂ‖
              ≤ ‖(b i : H)‖ *
                  ‖(((A.compression (K N).subtypeL) ^ k) (b i) : H) - (A ^ k) (b i : H)‖ :=
                norm_inner_le_norm _ _
            _ = ‖(((A.compression (K N).subtypeL) ^ k) (b i) : H) - (A ^ k) (b i : H)‖ := by
                rw [Submodule.norm_coe, b.orthonormal.norm_eq_one, one_mul]
      _ ≤ Real.sqrt (subspaceRank K N : ℝ) *
            Real.sqrt (∑ i : Fin (subspaceRank K N),
              ‖(((A.compression (K N).subtypeL) ^ k) (b i) : H) - (A ^ k) (b i : H)‖ ^ 2) := by
          have hcs := sq_sum_le_card_mul_sum_sq
            (s := (Finset.univ : Finset (Fin (subspaceRank K N))))
            (f := fun i =>
              ‖(((A.compression (K N).subtypeL) ^ k) (b i) : H) - (A ^ k) (b i : H)‖)
          simp only [Finset.card_univ, Fintype.card_fin] at hcs
          calc
            ∑ i : Fin (subspaceRank K N),
                ‖(((A.compression (K N).subtypeL) ^ k) (b i) : H) - (A ^ k) (b i : H)‖
              ≤ Real.sqrt ((∑ i : Fin (subspaceRank K N),
                  ‖(((A.compression (K N).subtypeL) ^ k) (b i) : H) -
                    (A ^ k) (b i : H)‖) ^ 2) :=
                (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm.le
            _ ≤ Real.sqrt ((subspaceRank K N : ℝ) * ∑ i : Fin (subspaceRank K N),
                  ‖(((A.compression (K N).subtypeL) ^ k) (b i) : H) -
                    (A ^ k) (b i : H)‖ ^ 2) := Real.sqrt_le_sqrt hcs
            _ = Real.sqrt (subspaceRank K N : ℝ) *
                  Real.sqrt (∑ i : Fin (subspaceRank K N),
                    ‖(((A.compression (K N).subtypeL) ^ k) (b i) : H) -
                      (A ^ k) (b i : H)‖ ^ 2) :=
                Real.sqrt_mul (Nat.cast_nonneg _) _
      _ ≤ Real.sqrt (subspaceRank K N : ℝ) *
            (C * ((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm) := by
          gcongr
          exact hC N
  have hd_pos : (0 : ℝ) < (subspaceRank K N : ℝ) := Nat.cast_pos.mpr hRN
  calc
    ‖∑ i : Fin (subspaceRank K N),
        (⟪b i, ((A.compression (K N).subtypeL) ^ k) (b i)⟫_ℂ -
          ⟪(b i : H), (A ^ k) (b i : H)⟫_ℂ)‖ / (subspaceRank K N : ℝ)
      ≤ (Real.sqrt (subspaceRank K N : ℝ) *
          (C * ((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm)) /
          (subspaceRank K N : ℝ) := by gcongr
    _ = C * (((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm /
          (subspaceProj K N).hilbertSchmidtNorm) := by
        rw [hilbertSchmidtNorm_subspaceProj K N]
        have hsq : Real.sqrt (subspaceRank K N : ℝ) * Real.sqrt (subspaceRank K N : ℝ) =
            (subspaceRank K N : ℝ) := Real.mul_self_sqrt hd_pos.le
        have hne : Real.sqrt (subspaceRank K N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
        calc
          (Real.sqrt (subspaceRank K N : ℝ) *
              (C * ((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm)) /
              (subspaceRank K N : ℝ)
            = (Real.sqrt (subspaceRank K N : ℝ) *
                (C * ((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm)) /
                (Real.sqrt (subspaceRank K N : ℝ) * Real.sqrt (subspaceRank K N : ℝ)) := by
              rw [hsq]
          _ = C * (((1 - subspaceProj K N) * A * subspaceProj K N).hilbertSchmidtNorm /
                Real.sqrt (subspaceRank K N : ℝ)) := by
              field_simp [hne]

/-- **Theorem 2.7** (`\cite{MR1458766}`, Theorem 6): Let $\{P_N\}$ be a sequence of
finite-rank projections on $H$ with $\mathrm{rank}(P_N) > 0$ eventually, $\mathcal{A} \subseteq
\mathcal{B}(H)$ a unital $C^*$-subalgebra, and $\chi$ a state on $\mathcal{A}$. Then
$\{\{P_N\}, \chi\}$ is a Szegő pair for $\mathcal{A}$ if and only if:
1. $\chi(A) = \lim_{N \to \infty} \frac{\mathrm{Tr}(P_N A)}{\mathrm{rank}(P_N)}$ for all
   $A \in \mathcal{A}$, and
2. $\{P_N\}$ is a Følner sequence for $\mathcal{A}$. -/
theorem isSzegoPair_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : ℕ → Submodule ℂ H) [∀ N, FiniteDimensional ℂ (K N)]
    (hRank : ∀ᶠ N in atTop, 0 < subspaceRank K N)
    (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (𝒜 : Set (H →L[ℂ] H))]
    (χ : 𝒜 →ₚ[ℂ] ℂ) (hχ1 : χ 1 = 1) :
    IsSzegoPair K 𝒜 χ ↔
      (∀ a : 𝒜,
        Tendsto
          (fun N : ℕ => subspaceTrace K N (a : H →L[ℂ] H) / (subspaceRank K N : ℂ))
          atTop (nhds (χ a))) ∧
      IsFolnerSequence K 𝒜 := by
  have hprob_gns : ∀ a : 𝒜, IsSelfAdjoint a → IsProbabilityMeasure (gnsSpectralMeasure χ a) :=
    fun a ha => χ.isProbabilityMeasure_law hχ1 ha
  constructor
  · intro hSzego
    have htrace_sa :
        ∀ b : 𝒜, IsSelfAdjoint b →
          Tendsto
            (fun N : ℕ => subspaceTrace K N (b : H →L[ℂ] H) / (subspaceRank K N : ℂ))
            atTop (nhds (χ b)) := by
      intro b hb
      let gId : C(ℝ, ℝ) := ContinuousMap.id ℝ
      have h1 := (Complex.continuous_ofReal.tendsto _).comp (hSzego b hb gId)
      have hchi_id : ((∫ x, gId x ∂(gnsSpectralMeasure χ b) : ℝ) : ℂ) = χ b := by
        simpa [gId, gnsSpectralMeasure] using χ.ofReal_integral_pow_law hb 1
      rw [hchi_id] at h1
      refine h1.congr fun N => ?_
      have hpow1 := integral_pow_empiricalSpectralMeasure K N (hb.map 𝒜.subtype) 1
      simpa [gId, subspaceTrace] using hpow1
    have htrace_all :
        ∀ a : 𝒜,
          Tendsto
            (fun N : ℕ => subspaceTrace K N (a : H →L[ℂ] H) / (subspaceRank K N : ℂ))
            atTop (nhds (χ a)) := by
      intro a
      let reA : 𝒜 := ((1 / 2 : ℝ) : ℂ) • (a + star a)
      let imA : 𝒜 := ((-1 / 2 : ℝ) : ℂ) • (Complex.I • (a - star a))
      have hre_sa : IsSelfAdjoint reA := by
        rw [isSelfAdjoint_iff, star_smul, star_add, star_star, add_comm]
        simp [reA]
      have him_sa : IsSelfAdjoint imA := by
        rw [isSelfAdjoint_iff]
        ext x
        have h1 :
            (star imA : H →L[ℂ] H) x =
              star ((-1 / 2 : ℝ) : ℂ) •
                (-Complex.I • ((star a : H →L[ℂ] H) x - (a : H →L[ℂ] H) x)) := by
          change (star (((-1 / 2 : ℝ) : ℂ) •
            (Complex.I • ((a : H →L[ℂ] H) - (star a : H →L[ℂ] H))))) x = _
          simp [star_smul, star_sub, Complex.conj_I, sub_apply, smul_apply]
        change (star (imA : H →L[ℂ] H)) x = (imA : H →L[ℂ] H) x
        rw [h1]
        change _ = ((-1 / 2 : ℝ) : ℂ) •
          (Complex.I • ((a : H →L[ℂ] H) x - (star a : H →L[ℂ] H) x))
        simp only [Complex.star_def, Complex.conj_ofReal]
        module
      have ha_decomp : a = reA + Complex.I • imA := by
        dsimp only [reA, imA]
        rw [smul_smul, smul_smul, mul_comm Complex.I ((-1 / 2 : ℝ) : ℂ), mul_assoc,
          Complex.I_mul_I]
        norm_num
        module
      have hlim :=
        (htrace_sa reA hre_sa).add ((htrace_sa imA him_sa).const_smul Complex.I)
      rw [← map_smul, ← map_add, ← ha_decomp] at hlim
      refine hlim.congr fun N => ?_
      have hcoe_decomp :
          (a : H →L[ℂ] H) = (reA : H →L[ℂ] H) + Complex.I • (imA : H →L[ℂ] H) :=
        congr_arg Subtype.val ha_decomp
      rw [hcoe_decomp]
      simp only [subspaceTrace, ContinuousLinearMap.compression_add,
        ContinuousLinearMap.compression_smul, ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul, add_div,
        mul_div_assoc]
    refine ⟨htrace_all, (isFolnerSequence_iff_one_sub K 𝒜).mpr ?_⟩
    have hone_sub_sa :
        ∀ b : 𝒜, IsSelfAdjoint b →
          Tendsto
            (fun N : ℕ =>
              ((1 - subspaceProj K N) * (b : H →L[ℂ] H) * subspaceProj K N).hilbertSchmidtNorm /
                (subspaceProj K N).hilbertSchmidtNorm)
            atTop (nhds 0) := by
      intro b hb
      let B : H →L[ℂ] H := b
      have hB_sa : IsSelfAdjoint B := hb.map 𝒜.subtype
      let gSq : C(ℝ, ℝ) := ⟨fun x => x ^ 2, by fun_prop⟩
      have hsq_lim := hSzego b hb gSq
      have hchi_sq : ∫ x, gSq x ∂(gnsSpectralMeasure χ b) = (χ (b ^ 2)).re := by
        have h0 := χ.ofReal_integral_pow_law hb 2
        exact congr_arg Complex.re h0
      rw [hchi_sq] at hsq_lim
      have htr_lim := (Complex.continuous_re.tendsto _).comp (htrace_all (b ^ 2))
      have hdiff_lim :
          Tendsto
            (fun N : ℕ =>
              (subspaceTrace K N (B ^ 2) / (subspaceRank K N : ℂ)).re -
                ∫ x, gSq x ∂(empiricalSpectralMeasure K N hB_sa))
            atTop (nhds ((χ (b ^ 2)).re - (χ (b ^ 2)).re)) :=
        htr_lim.sub hsq_lim
      rw [sub_self] at hdiff_lim
      have hratio_sq :
          Tendsto
            (fun N : ℕ =>
              (((1 - subspaceProj K N) * B * subspaceProj K N).hilbertSchmidtNorm /
                (subspaceProj K N).hilbertSchmidtNorm) ^ 2)
            atTop (nhds 0) := by
        refine hdiff_lim.congr' ?_
        filter_upwards [hRank] with N hRN
        let bN : OrthonormalBasis (Fin (subspaceRank K N)) ℂ (K N) := stdOrthonormalBasis ℂ (K N)
        let P := subspaceProj K N
        let T := B.compression (K N).subtypeL
        have hpyth :
            (subspaceTrace K N (B ^ 2)).re =
              (LinearMap.trace ℂ (K N) ((T ^ 2 : K N →L[ℂ] K N) : K N →ₗ[ℂ] K N)).re +
                ∑ i : Fin (subspaceRank K N), ‖((1 - P) * B * P) (bN i : H)‖ ^ 2 := by
          rw [subspaceTrace_eq_sum_orthonormalBasis K N bN,
            trace_clm_eq_sum_orthonormalBasis bN, Complex.re_sum, Complex.re_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hB2_inner :
              ⟪(bN i : H), (B ^ 2) (bN i : H)⟫_ℂ = ((‖B (bN i : H)‖ ^ 2 : ℝ) : ℂ) := by
            have hBsq : (B ^ 2) (bN i : H) = B (B (bN i : H)) := rfl
            rw [hBsq, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, hB_sa.star_eq, inner_self_eq_norm_sq_to_K]
            simp [Complex.ofReal_pow]
          have hT2_inner :
              ⟪bN i, (T ^ 2) (bN i)⟫_ℂ = ((‖P (B (bN i : H))‖ ^ 2 : ℝ) : ℂ) := by
            have hT_sa : IsSelfAdjoint T :=
              ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
                (ContinuousLinearMap.isSymmetric_compression (K N).subtypeL
                  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB_sa))
            have hTsq : (T ^ 2) (bN i) = T (T (bN i)) := rfl
            rw [hTsq, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, hT_sa.star_eq, inner_self_eq_norm_sq_to_K,
              ← Submodule.norm_coe (T (bN i))]
            dsimp only [T]
            rw [coe_compression_apply K N B (bN i)]
            simp [P, Complex.ofReal_pow]
          have hvec_pyth :
              ‖B (bN i : H)‖ ^ 2 =
                ‖P (B (bN i : H))‖ ^ 2 + ‖((1 - P) * B * P) (bN i : H)‖ ^ 2 := by
            have h1P_bi : ((1 - P) * B * P) (bN i : H) = (1 - P) (B (bN i : H)) := by
              change (1 - P) (B (P (bN i : H))) = (1 - P) (B (bN i : H))
              rw [subspaceProj_apply_of_mem K N (bN i)]
            rw [h1P_bi]
            have hsplit_v : B (bN i : H) = P (B (bN i : H)) + (1 - P) (B (bN i : H)) := by
              simp [sub_apply]
            have horth_v : inner ℂ (P (B (bN i : H))) ((1 - P) (B (bN i : H))) = 0 := by
              rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_subspaceProj K N]
              have hP0 : P ((1 - P) (B (bN i : H))) = 0 := by
                have hmul : P * (1 - P) = 0 := by
                  rw [mul_sub, mul_one, subspaceProj_mul_self K N, sub_self]
                exact congr_fun (congr_arg DFunLike.coe hmul) (B (bN i : H))
              rw [hP0, inner_zero_right]
            conv_lhs => rw [hsplit_v]
            rw [norm_add_sq (𝕜 := ℂ), horth_v]
            simp
          rw [hB2_inner, hT2_inner, Complex.ofReal_re, Complex.ofReal_re, hvec_pyth]
        have hhs_eq :
            ((1 - P) * B * P).hilbertSchmidtNorm ^ 2 =
              ∑ i : Fin (subspaceRank K N), ‖((1 - P) * B * P) (bN i : H)‖ ^ 2 := by
          refine le_antisymm ?_ (sum_norm_one_sub_subspaceProj_mul_le K N B)
          obtain ⟨_, e, -⟩ := exists_hilbertBasis ℂ H
          let Z : H →L[ℂ] H := (1 - P) * B * P
          have hZ_fac : Z = (Z ∘L (K N).subtypeL) ∘L (K N).orthogonalProjectionOnto := by
            ext x
            change (1 - P) (B (P x)) = (1 - P) (B (P (P x)))
            have hP2 : P (P x) = P x :=
              congr_fun (congr_arg DFunLike.coe (subspaceProj_mul_self K N)) x
            rw [hP2]
          have hsum_enorm :
              (Z ∘L (K N).subtypeL).hilbertSchmidtEnergy bN.toHilbertBasis =
                ENNReal.ofReal (∑ i : Fin (subspaceRank K N), ‖Z (bN i : H)‖ ^ 2) := by
            rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype,
              ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [bN.coe_toHilbertBasis, ENNReal.ofReal_pow (norm_nonneg _)]
          have henergy_le :
              Z.hilbertSchmidtEnergy e ≤
                ENNReal.ofReal (∑ i : Fin (subspaceRank K N), ‖Z (bN i : H)‖ ^ 2) := by
            conv_lhs => rw [hZ_fac]
            rw [← hsum_enorm]
            calc
              ((Z ∘L (K N).subtypeL) ∘L (K N).orthogonalProjectionOnto).hilbertSchmidtEnergy e
                ≤ (Z ∘L (K N).subtypeL).hilbertSchmidtEnergy bN.toHilbertBasis *
                    ‖(K N).orthogonalProjectionOnto‖ₑ ^ 2 :=
                  ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_right
                    (Z ∘L (K N).subtypeL) (K N).orthogonalProjectionOnto e bN.toHilbertBasis
              _ ≤ (Z ∘L (K N).subtypeL).hilbertSchmidtEnergy bN.toHilbertBasis * 1 ^ 2 := by
                  gcongr
                  exact ContinuousLinearMap.opENorm_le_bound _ fun x => by
                    rw [one_mul]
                    change ‖(K N).starProjection x‖ₑ ≤ ‖x‖ₑ
                    rw [← ofReal_norm, ← ofReal_norm]
                    exact ENNReal.ofReal_le_ofReal ((K N).norm_starProjection_apply_le x)
              _ = (Z ∘L (K N).subtypeL).hilbertSchmidtEnergy bN.toHilbertBasis := by simp
          rw [Z.sq_hilbertSchmidtNorm e,
            ← ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top henergy_le
        have hmu_sq :
            ∫ x, gSq x ∂(empiricalSpectralMeasure K N hB_sa) =
              (LinearMap.trace ℂ (K N)
                ((T ^ 2 : K N →L[ℂ] K N) : K N →ₗ[ℂ] K N)).re / (subspaceRank K N : ℝ) := by
          have h0 := congr_arg Complex.re (integral_pow_empiricalSpectralMeasure K N hB_sa 2)
          simpa [gSq, T] using h0
        have htr_re :
            (subspaceTrace K N (B ^ 2) / (subspaceRank K N : ℂ)).re =
              (subspaceTrace K N (B ^ 2)).re / (subspaceRank K N : ℝ) :=
          Complex.div_natCast_re _ _
        have hP_norm_sq : (subspaceProj K N).hilbertSchmidtNorm ^ 2 = (subspaceRank K N : ℝ) := by
          rw [hilbertSchmidtNorm_subspaceProj K N]
          exact Real.sq_sqrt (Nat.cast_nonneg _)
        rw [div_pow, hP_norm_sq, hhs_eq, htr_re, hmu_sq, hpyth, add_div, add_sub_cancel_left]
      have hone_sub_b :
          Tendsto
            (fun N : ℕ =>
              ((1 - subspaceProj K N) * B * subspaceProj K N).hilbertSchmidtNorm /
                (subspaceProj K N).hilbertSchmidtNorm)
            atTop (nhds 0) := by
        have hsqrt := hratio_sq.sqrt
        rw [Real.sqrt_zero] at hsqrt
        refine hsqrt.congr fun N => ?_
        exact Real.sqrt_sq (div_nonneg
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
      exact hone_sub_b
    intro A hA
    let a : 𝒜 := ⟨A, hA⟩
    let reA : 𝒜 := ((1 / 2 : ℝ) : ℂ) • (a + star a)
    let imA : 𝒜 := ((-1 / 2 : ℝ) : ℂ) • (Complex.I • (a - star a))
    have hre_sa : IsSelfAdjoint reA := by
      rw [isSelfAdjoint_iff, star_smul, star_add, star_star, add_comm]
      simp [reA]
    have him_sa : IsSelfAdjoint imA := by
      rw [isSelfAdjoint_iff]
      ext x
      have h1 :
          (star imA : H →L[ℂ] H) x =
            star ((-1 / 2 : ℝ) : ℂ) •
              (-Complex.I • ((star a : H →L[ℂ] H) x - (a : H →L[ℂ] H) x)) := by
        change (star (((-1 / 2 : ℝ) : ℂ) •
          (Complex.I • ((a : H →L[ℂ] H) - (star a : H →L[ℂ] H))))) x = _
        simp [star_smul, star_sub, Complex.conj_I, sub_apply, smul_apply]
      change (star (imA : H →L[ℂ] H)) x = (imA : H →L[ℂ] H) x
      rw [h1]
      change _ = ((-1 / 2 : ℝ) : ℂ) •
        (Complex.I • ((a : H →L[ℂ] H) x - (star a : H →L[ℂ] H) x))
      simp only [Complex.star_def, Complex.conj_ofReal]
      module
    have ha_decomp : a = reA + Complex.I • imA := by
      dsimp only [reA, imA]
      rw [smul_smul, smul_smul, mul_comm Complex.I ((-1 / 2 : ℝ) : ℂ), mul_assoc,
        Complex.I_mul_I]
      norm_num
      module
    have hA_decomp : A = (reA : H →L[ℂ] H) + Complex.I • (imA : H →L[ℂ] H) :=
      congr_arg Subtype.val ha_decomp
    have hlim_re := hone_sub_sa reA hre_sa
    have hlim_im := hone_sub_sa imA him_sa
    have hsum_lim :
        Tendsto
          (fun N : ℕ =>
            ((1 - subspaceProj K N) * (reA : H →L[ℂ] H) * subspaceProj K N).hilbertSchmidtNorm /
              (subspaceProj K N).hilbertSchmidtNorm +
            ((1 - subspaceProj K N) * (imA : H →L[ℂ] H) * subspaceProj K N).hilbertSchmidtNorm /
              (subspaceProj K N).hilbertSchmidtNorm)
          atTop (nhds (0 + 0)) := hlim_re.add hlim_im
    rw [add_zero] at hsum_lim
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ hsum_lim
    filter_upwards with N
    rw [norm_norm, Real.norm_of_nonneg (div_nonneg
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)), ← add_div]
    refine div_le_div_of_nonneg_right ?_ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    let P := subspaceProj K N
    let X : H →L[ℂ] H := (1 - P) * (reA : H →L[ℂ] H) * P
    let Y : H →L[ℂ] H := (1 - P) * (imA : H →L[ℂ] H) * P
    have hZ_eq : (1 - P) * A * P = X + Complex.I • Y := by
      rw [hA_decomp]
      dsimp only [X, Y]
      ext x
      simp [add_apply, smul_apply, map_add, map_smul]
    obtain ⟨_, e, -⟩ := exists_hilbertBasis ℂ H
    have hX_fin : X.hilbertSchmidtEnergy e ≠ ⊤ :=
      hilbertSchmidtEnergy_one_sub_mul_ne_top K N ((1 - P) * (reA : H →L[ℂ] H)) 1 e
    rw [hZ_eq]
    calc
      (X + Complex.I • Y).hilbertSchmidtNorm
        ≤ X.hilbertSchmidtNorm + (Complex.I • Y).hilbertSchmidtNorm :=
          X.hilbertSchmidtNorm_add_le (Complex.I • Y) e hX_fin
      _ = X.hilbertSchmidtNorm + Y.hilbertSchmidtNorm := by
          rw [Y.hilbertSchmidtNorm_smul Complex.I, Complex.norm_I, one_mul]
  · intro ⟨htrace, hFolner⟩ a ha g
    let A : H →L[ℂ] H := a
    have hA : IsSelfAdjoint A := ha.map 𝒜.subtype
    have hFolner1 := (isFolnerSequence_iff_one_sub K 𝒜).mp hFolner A a.2
    have hpoly :
        ∀ p : ℝ[X],
          Tendsto
            (fun N : ℕ => ∫ x, p.eval x ∂(empiricalSpectralMeasure K N hA))
            atTop (nhds (∫ x, p.eval x ∂(gnsSpectralMeasure χ a))) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq =>
        have hint_gns_p : Integrable (fun x => p.eval x) (gnsSpectralMeasure χ a) :=
          χ.integrable_law a (fun x => p.eval x) (hf := (Polynomial.continuous p).continuousOn)
        have hint_gns_q : Integrable (fun x => q.eval x) (gnsSpectralMeasure χ a) :=
          χ.integrable_law a (fun x => q.eval x) (hf := (Polynomial.continuous q).continuousOn)
        have hsum := ihp.add ihq
        rw [← integral_add hint_gns_p hint_gns_q] at hsum
        simp only [Polynomial.eval_add] at hsum ⊢
        refine hsum.congr' ?_
        filter_upwards [hRank] with N hRN
        have hint_emp_p : Integrable (fun x => p.eval x) (empiricalSpectralMeasure K N hA) := by
          unfold empiricalSpectralMeasure
          exact Integrable.smul_measure (integrable_sum_dirac_finset Finset.univ _)
            (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hRN.ne'))
        have hint_emp_q : Integrable (fun x => q.eval x) (empiricalSpectralMeasure K N hA) := by
          unfold empiricalSpectralMeasure
          exact Integrable.smul_measure (integrable_sum_dirac_finset Finset.univ _)
            (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hRN.ne'))
        exact (integral_add hint_emp_p hint_emp_q).symm
      | monomial k c =>
        have hcomm_lim := tendsto_compression_pow_trace_sub_subspaceTrace K hRank hFolner1 k
        have htr_lim := htrace (a ^ k)
        have hcomp_lim :
            Tendsto
              (fun N : ℕ =>
                LinearMap.trace ℂ (K N)
                  (((A.compression (K N).subtypeL) ^ k : K N →L[ℂ] K N) : K N →ₗ[ℂ] K N) /
                  (subspaceRank K N : ℂ))
              atTop (nhds (χ (a ^ k))) := by
          have hsum := hcomm_lim.add htr_lim
          rw [zero_add] at hsum
          refine hsum.congr fun N => ?_
          exact sub_add_cancel _ _
        have hpow_lim :
            Tendsto
              (fun N : ℕ => ∫ x, x ^ k ∂(empiricalSpectralMeasure K N hA))
              atTop (nhds (∫ x, x ^ k ∂(gnsSpectralMeasure χ a))) := by
          have hre := (Complex.continuous_re.tendsto _).comp hcomp_lim
          have h2 := congr_arg Complex.re (χ.ofReal_integral_pow_law ha k)
          simp only [Complex.ofReal_re] at h2
          rw [← h2] at hre
          refine hre.congr fun N => ?_
          have h1 := congr_arg Complex.re (integral_pow_empiricalSpectralMeasure K N hA k)
          simpa using h1.symm
        simpa only [Polynomial.eval_monomial, integral_const_mul] using hpow_lim.const_mul c
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := ‖A‖ + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M g g.continuous.continuousOn
      (ε / 3) (by positivity)
    have hspec_sub : spectrum ℝ a ⊆ Set.Icc (-M) M := by
      intro x hx
      rcases subsingleton_or_nontrivial H with hsub | hnt
      · have hsubA : Subsingleton 𝒜 := ⟨fun u v => Subtype.ext (Subsingleton.elim _ _)⟩
        exfalso
        apply hx
        exact ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
      · have hspec_eq : spectrum ℂ a = spectrum ℂ (a : H →L[ℂ] H) :=
          StarSubalgebra.spectrum_eq 𝒜
        have hx_alg : (x : ℂ) ∈ spectrum ℂ a := by
          simpa only [Complex.coe_algebraMap] using spectrum.algebraMap_mem ℂ hx
        have hxC : (x : ℂ) ∈ spectrum ℂ (a : H →L[ℂ] H) :=
          hspec_eq ▸ hx_alg
        have hnorm_le : |x| ≤ ‖(a : H →L[ℂ] H)‖ := by
          simpa [Complex.dist_eq] using
            Metric.mem_closedBall.mp (spectrum.subset_closedBall_norm (a := (a : H →L[ℂ] H)) hxC)
        have hnorm_a : ‖(a : H →L[ℂ] H)‖ = ‖A‖ := rfl
        rw [hnorm_a, abs_le] at hnorm_le
        exact ⟨by linarith [hnorm_le.1], by linarith [hnorm_le.2]⟩
    have hgns_compl : gnsSpectralMeasure χ a (Set.Icc (-M) M)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hspec_sub) (χ.law_compl_spectrum a)
    have hgns_approx :
        |∫ x, p.eval x ∂(gnsSpectralMeasure χ a) - ∫ x, g x ∂(gnsSpectralMeasure χ a)| ≤
          ε / 3 := by
      let _ : IsProbabilityMeasure (gnsSpectralMeasure χ a) := hprob_gns a ha
      have hint_p : Integrable (fun x => p.eval x) (gnsSpectralMeasure χ a) :=
        χ.integrable_law a (fun x => p.eval x) (hf := (Polynomial.continuous p).continuousOn)
      have hint_g : Integrable (fun x => g x) (gnsSpectralMeasure χ a) :=
        χ.integrable_law a g (hf := g.continuous.continuousOn)
      rw [← integral_sub hint_p hint_g]
      have hae : ∀ᵐ x ∂(gnsSpectralMeasure χ a), ‖p.eval x - g x‖ ≤ ε / 3 := by
        rw [ae_iff]
        refine measure_mono_null ?_ hgns_compl
        intro x hx hmem
        exact hx (le_of_lt (hp x hmem))
      have hbound := norm_integral_le_of_norm_le_const hae
      rw [Real.norm_eq_abs] at hbound
      simpa using hbound
    have hpoly_close := Metric.tendsto_atTop.mp (hpoly p) (ε / 3) (by positivity)
    rcases hpoly_close with ⟨N₁, hN₁⟩
    rcases Filter.eventually_atTop.mp hRank with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have hRN : 0 < subspaceRank K N := hN₂ N (le_of_max_le_right hN)
    have hemp_compl : empiricalSpectralMeasure K N hA (Set.Icc (-M) M)ᶜ = 0 := by
      refine measure_mono_null (Set.compl_subset_compl.mpr ?_)
        (empiricalSpectralMeasure_compl_Icc K N hA)
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hemp_approx :
        |∫ x, p.eval x ∂(empiricalSpectralMeasure K N hA) -
            ∫ x, g x ∂(empiricalSpectralMeasure K N hA)| ≤ ε / 3 := by
      let _ : IsProbabilityMeasure (empiricalSpectralMeasure K N hA) :=
        isProbabilityMeasure_empiricalSpectralMeasure K hRN hA
      have hint_p : Integrable (fun x => p.eval x) (empiricalSpectralMeasure K N hA) := by
        unfold empiricalSpectralMeasure
        exact Integrable.smul_measure (integrable_sum_dirac_finset Finset.univ _)
          (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hRN.ne'))
      have hint_g : Integrable (fun x => g x) (empiricalSpectralMeasure K N hA) := by
        unfold empiricalSpectralMeasure
        exact Integrable.smul_measure (integrable_sum_dirac_finset Finset.univ _)
          (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hRN.ne'))
      rw [← integral_sub hint_p hint_g]
      have hae : ∀ᵐ x ∂(empiricalSpectralMeasure K N hA), ‖p.eval x - g x‖ ≤ ε / 3 := by
        rw [ae_iff]
        refine measure_mono_null ?_ hemp_compl
        intro x hx hmem
        exact hx (le_of_lt (hp x hmem))
      have hbound := norm_integral_le_of_norm_le_const hae
      rw [Real.norm_eq_abs] at hbound
      simpa using hbound
    have hp_N := hN₁ N (le_of_max_le_left hN)
    rw [Real.dist_eq] at hp_N ⊢
    let t₁ : ℝ := ∫ x, g x ∂(empiricalSpectralMeasure K N hA) -
      ∫ x, p.eval x ∂(empiricalSpectralMeasure K N hA)
    let t₂ : ℝ := ∫ x, p.eval x ∂(empiricalSpectralMeasure K N hA) -
      ∫ x, p.eval x ∂(gnsSpectralMeasure χ a)
    let t₃ : ℝ := ∫ x, p.eval x ∂(gnsSpectralMeasure χ a) -
      ∫ x, g x ∂(gnsSpectralMeasure χ a)
    calc
      |∫ x, g x ∂(empiricalSpectralMeasure K N hA) - ∫ x, g x ∂(gnsSpectralMeasure χ a)|
        = |(t₁ + t₂) + t₃| := by dsimp only [t₁, t₂, t₃]; ring_nf
      _ ≤ |t₁ + t₂| + |t₃| := abs_add_le _ _
      _ ≤ (|t₁| + |t₂|) + |t₃| := add_le_add_left (abs_add_le _ _) _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [abs_sub_comm] at hemp_approx
          linarith [hemp_approx, hp_N, hgns_approx]
      _ = ε := by ring

end Papers.arxiv_2508_00708

