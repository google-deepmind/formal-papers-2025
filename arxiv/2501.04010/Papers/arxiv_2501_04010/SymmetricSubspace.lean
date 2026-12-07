module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, Jun Zhang, "Pairs of Subspaces,
   Split Quaternions and the Modular Operator", arXiv:2501.04010 (v2),
   https://arxiv.org/abs/2501.04010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04010.SubspacePair
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Symmetric Subspace and Reduction to Generic Position

Formalization of Section 2.6 of Jan Naudts and Jun Zhang,
*Pairs of Subspaces, Split Quaternions and the Modular Operator* (`arXiv:2501.04010v2`),
under standard Lean axioms.

For any pair of orthogonal projections $P, Q$ on a real Hilbert space $V$, this module defines the
symmetric subspace $S = \{x \in V : T x = x\} = \ker(1 - T)$, identifies $S$ with $\ker(C^2)$,
$\ker C$, $\ker(P + Q - 1)$, and $\ker K$, and proves that $\overline{\mathrm{ran}(C)} = S^\perp$
and $K^2 = P_{S^\perp}$ (with exact range equalities in finite dimensions). For closed
complementary subspaces $K, L$ (`IsCompl K L`), it proves Proposition 2.6 characterizing $S$ as
$(L^\perp \cap K) \oplus (K^\perp \cap L)$, Corollary 2.7 relating $S = \{0\}$ to Halmos generic
position and $S = V$ to orthogonal complementarity, Proposition 2.8 showing that $K, L$ induce
an orthogonal decomposition on $S$ and restrict on $S^\perp$ to a complementary pair in generic
position, and the finite-dimensional unequal-dimension theorems showing that generic position
forces $\dim K = \dim L$ while $\dim K \ne \dim L$ forces $S \ne \{0\}$ and singularity of
$P + Q - 1$ and $C = |P + Q - 1|$.

## Main declarations

* `Papers.arxiv_2501_04010.symmSubspace`: the symmetric subspace $S = \ker(1 - T)$.
* `Papers.arxiv_2501_04010.symmSubspace_eq_ker_opC_sq`,
  `Papers.arxiv_2501_04010.symmSubspace_eq_ker_opC`,
  `Papers.arxiv_2501_04010.symmSubspace_eq_ker_add_sub_one`,
  `Papers.arxiv_2501_04010.symmSubspace_eq_ker_opK`: kernel characterizations of $S$.
* `Papers.arxiv_2501_04010.topologicalClosure_range_opC`,
  `Papers.arxiv_2501_04010.opK_sq_eq_symmSubspace_orthogonal_starProjection`:
  $\overline{\mathrm{ran}(C)} = S^\perp$ and $K^2 = P_{S^\perp}$.
* `Papers.arxiv_2501_04010.map_opJ_symmSubspace`,
  `Papers.arxiv_2501_04010.mem_symmSubspace_of_add_mem`,
  `Papers.arxiv_2501_04010.symmSubspace_inf_left_props`,
  `Papers.arxiv_2501_04010.symmSubspace_inf_right_props`,
  `Papers.arxiv_2501_04010.symmSubspace_eq_sup`,
  `Papers.arxiv_2501_04010.symmSubspace_inf_left`,
  `Papers.arxiv_2501_04010.symmSubspace_inf_right`,
  `Papers.arxiv_2501_04010.symmSubspace_props`: Proposition 2.6 (a)--(e).
* `Papers.arxiv_2501_04010.symmSubspace_eq_bot_iff_isGenericPair`,
  `Papers.arxiv_2501_04010.add_starProjection_eq_one_and_symmSubspace_eq_top_of_eq_orthogonal`,
  `add_starProjection_eq_one_and_symmSubspace_eq_top_of_eq_orthogonal_right`: Corollary 2.7.
* `Papers.arxiv_2501_04010.isCompl_comap_symmSubspace`,
  `Papers.arxiv_2501_04010.mem_symmSubspace_orthogonal_of_add_mem`,
  `Papers.arxiv_2501_04010.isCompl_comap_symmSubspace_orthogonal`,
  `Papers.arxiv_2501_04010.isGenericPair_comap_symmSubspace_orthogonal`: Proposition 2.8,
  complementarity of $(K \cap S, L \cap S)$ in $S$, and restriction of $(K, L)$ to a
  complementary generic pair in $S^\perp$.
* `Papers.arxiv_2501_04010.finrank_eq_of_isGenericPair`,
  `Papers.arxiv_2501_04010.not_isGenericPair_of_finrank_ne`,
  `Papers.arxiv_2501_04010.symmSubspace_ne_bot_of_finrank_ne`,
  `Papers.arxiv_2501_04010.not_isUnit_add_starProjection_sub_one_of_finrank_ne`,
  `Papers.arxiv_2501_04010.not_isUnit_opC_of_finrank_ne`: finite-dimensional unequal-dimension
  non-genericity and singularity of $P + Q - 1$ and $C$.

## Source correspondence

* Section 2.6 (`kms24v5.tex`, lines 580--825):
  `symmSubspace`, `mem_symmSubspace_iff`, `symmSubspace_eq_ker_opC_sq`,
  `symmSubspace_eq_ker_opC`, `symmSubspace_eq_ker_add_sub_one`, `symmSubspace_eq_ker_opK`,
  `topologicalClosure_range_one_sub_opT`, `topologicalClosure_range_opC`,
  `opK_sq_eq_symmSubspace_orthogonal_starProjection`, `range_one_sub_opT_of_finiteDimensional`,
  `range_opC_of_finiteDimensional`, `map_opJ_symmSubspace`, `mem_symmSubspace_of_add_mem`,
  `symmSubspace_inf_left_props`, `symmSubspace_inf_right_props`, `symmSubspace_eq_sup`,
  `symmSubspace_inf_left`, `symmSubspace_inf_right`, `symmSubspace_props`,
  `symmSubspace_eq_bot_of_isGenericPair`, `symmSubspace_eq_bot_iff_isGenericPair`,
  `opK_sq_eq_one_of_isGenericPair`, `isometry_opK_of_isGenericPair`,
  `isUnit_opC_of_isGenericPair`,
  `add_starProjection_eq_one_and_symmSubspace_eq_top_of_eq_orthogonal`,
  `add_starProjection_eq_one_and_symmSubspace_eq_top_of_eq_orthogonal_right`,
  `inner_eq_zero_of_mem_inf_symmSubspace`, `inf_symmSubspace_sup_inf_symmSubspace`,
  `comap_symmSubspace_orthogonal_eq`, `isCompl_comap_symmSubspace`,
  `mem_symmSubspace_orthogonal_of_add_mem`,
  `mem_symmSubspace_orthogonal_of_mem_range_one_sub_opT`,
  `isCompl_comap_symmSubspace_orthogonal`, `isGenericPair_comap_symmSubspace_orthogonal`.
* Section 2.5 (`kms24v5.tex`, lines 457--459) and Section 4 (`kms24v5.tex`, lines 2438--2439):
  `finrank_eq_of_isGenericPair`, `not_isGenericPair_of_finrank_ne`,
  `symmSubspace_ne_bot_of_finrank_ne`,
  `not_isUnit_add_starProjection_sub_one_of_finrank_ne`,
  `not_isUnit_opC_of_finrank_ne`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

section GeneralProjections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ### Definition and Operator-Kernel Characterizations of the Symmetric Subspace -/

/-- The symmetric subspace $S = \{x \in V : T x = x\} = \ker(1 - T)$ associated with two bounded
operators $P, Q$ on a real Hilbert space $V$. -/
def symmSubspace (P Q : V →L[ℝ] V) : Submodule ℝ V :=
  ((1 : V →L[ℝ] V) - opT P Q).ker

theorem symmSubspace_def (P Q : V →L[ℝ] V) :
    symmSubspace P Q = ((1 : V →L[ℝ] V) - opT P Q).ker := by rfl

@[simp, grind =]
theorem mem_symmSubspace_iff {P Q : V →L[ℝ] V} {x : V} :
    x ∈ symmSubspace P Q ↔ opT P Q x = x := by
  rw [symmSubspace_def, LinearMap.mem_ker, coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero,
    eq_comm]

/-- Symmetry $T(P, Q) = T(Q, P)$ of the modulus $T = |P - Q|$. -/
theorem opT_comm (P Q : V →L[ℝ] V) : opT P Q = opT Q P := by
  rw [opT_def, opT_def, show P - Q = -(Q - P) by abel, modulus_neg]

/-- Symmetry $S(P, Q) = S(Q, P)$ of the symmetric subspace. -/
theorem symmSubspace_comm (P Q : V →L[ℝ] V) : symmSubspace P Q = symmSubspace Q P := by
  rw [symmSubspace_def, symmSubspace_def, opT_comm]

/-- The symmetric subspace $S = \ker(1 - T)$ is closed in $V$. -/
theorem isClosed_symmSubspace (P Q : V →L[ℝ] V) : IsClosed (symmSubspace P Q : Set V) :=
  isClosed_ker ((1 : V →L[ℝ] V) - opT P Q)

scoped instance instHasOrthogonalProjectionSymmSubspace (P Q : V →L[ℝ] V) :
    (symmSubspace P Q).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.2 (isClosed_symmSubspace P Q)

omit [CompleteSpace V] in
private lemma injective_of_isUnit_clm {A : V →L[ℝ] V} (hA : IsUnit A) : Function.Injective A := by
  obtain ⟨u, rfl⟩ := hA
  intro x y hxy
  have h1 := congrArg ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) hxy
  have hmul : ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * (u : V →L[ℝ] V) = 1 := u.inv_mul
  change (((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * (u : V →L[ℝ] V)) x =
    (((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * (u : V →L[ℝ] V)) y at h1
  simpa [hmul] using h1

omit [CompleteSpace V] in
private lemma starProjection_congr_symm {U W : Submodule ℝ V} [U.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (h : U = W) : U.starProjection = W.starProjection := by
  subst h; rfl

private lemma topologicalClosure_range_eq_ker_orthogonal_of_isSelfAdjoint {A : V →L[ℝ] V}
    (hA : _root_.IsSelfAdjoint A) : A.range.topologicalClosure = A.kerᗮ := by
  have hU : A.polarFactor† = A.polarFactor := by
    rw [← A.polarFactor_adjoint, show A† = A from hA]
  have hproj : A.range.topologicalClosure.starProjection = A.kerᗮ.starProjection := by
    rw [← A.polarFactor_comp_adjoint_polarFactor, ← A.adjoint_polarFactor_comp_polarFactor, hU]
  ext x
  rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff, hproj]

/-- The operator $1 + T$ is strictly positive because $0 \le T$. -/
theorem isStrictlyPositive_one_add_opT (P Q : V →L[ℝ] V) :
    IsStrictlyPositive ((1 : V →L[ℝ] V) + opT P Q) :=
  IsStrictlyPositive.add_nonneg_real isStrictlyPositive_one (opT_nonneg P Q)

/-- Factorization $(1 + T)(1 - T) = C^2$ for orthogonal projections $P, Q$. -/
theorem one_add_opT_mul_one_sub_opT {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    ((1 : V →L[ℝ] V) + opT P Q) * ((1 : V →L[ℝ] V) - opT P Q) = opC P Q ^ 2 := by
  have h1 : ((1 : V →L[ℝ] V) + opT P Q) * ((1 : V →L[ℝ] V) - opT P Q) = 1 - opT P Q ^ 2 := by
    rw [sq]; noncomm_ring
  rw [h1, eq_sub_of_add_eq' (opT_sq_add_opC_sq hP hQ)]

/-- For orthogonal projections $P, Q$, $S = \ker(C^2)$ since $(1 + T)(1 - T) = C^2$ and $1 + T$ is
strictly positive. -/
theorem symmSubspace_eq_ker_opC_sq {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : symmSubspace P Q = (opC P Q ^ 2).ker := by
  have hinj := injective_of_isUnit_clm (isStrictlyPositive_one_add_opT P Q).isUnit
  ext x
  rw [symmSubspace_def, ← one_add_opT_mul_one_sub_opT hP hQ, LinearMap.mem_ker, LinearMap.mem_ker]
  change (1 - opT P Q) x = 0 ↔ (1 + opT P Q) ((1 - opT P Q) x) = 0
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hinj (by rw [h, map_zero])⟩

/-- For orthogonal projections $P, Q$, $S = \ker C$. -/
theorem symmSubspace_eq_ker_opC {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : symmSubspace P Q = (opC P Q).ker := by
  rw [symmSubspace_eq_ker_opC_sq hP hQ]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, sq]
  change opC P Q (opC P Q x) = 0 ↔ opC P Q x = 0
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
  have h0 : ⟪opC P Q x, opC P Q x⟫_ℝ = 0 := by
    rw [← adjoint_inner_left (opC P Q), adjoint_opC, hx, inner_zero_left]
  exact inner_self_eq_zero.1 h0

/-- For orthogonal projections $P, Q$, $S = \ker(P + Q - 1)$. -/
theorem symmSubspace_eq_ker_add_sub_one {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : symmSubspace P Q = (P + Q - 1).ker :=
  (symmSubspace_eq_ker_opC hP hQ).trans (ker_opC P Q)

/-- For orthogonal projections $P, Q$, $S = \ker K$. -/
theorem symmSubspace_eq_ker_opK {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : symmSubspace P Q = (opK P Q).ker :=
  (symmSubspace_eq_ker_add_sub_one hP hQ).trans (ker_opK P Q).symm

/-- The closure of the range of $1 - T$ equals $S^\perp$. -/
theorem topologicalClosure_range_one_sub_opT (P Q : V →L[ℝ] V) :
    ((1 : V →L[ℝ] V) - opT P Q).range.topologicalClosure = (symmSubspace P Q)ᗮ := by
  rw [symmSubspace_def]
  exact topologicalClosure_range_eq_ker_orthogonal_of_isSelfAdjoint
    ((IsSelfAdjoint.one _).sub (isSelfAdjoint_opT P Q))

/-- For orthogonal projections $P, Q$, the closure of the range of $C$ equals $S^\perp$. -/
theorem topologicalClosure_range_opC {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    (opC P Q).range.topologicalClosure = (symmSubspace P Q)ᗮ := by
  rw [opC_def, topologicalClosure_range_modulus, symmSubspace_eq_ker_add_sub_one hP hQ]

/-- For orthogonal projections $P, Q$, $K^2$ is the orthogonal projection onto $S^\perp$. -/
theorem opK_sq_eq_symmSubspace_orthogonal_starProjection {P Q : V →L[ℝ] V}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    opK P Q ^ 2 = (symmSubspace P Q)ᗮ.starProjection := by
  rw [opK_sq_eq_starProjection hP.isSelfAdjoint hQ.isSelfAdjoint]
  exact starProjection_congr_symm (topologicalClosure_range_opC hP hQ)

/-- Equivalent adjoint form $K^\dagger K = P_{S^\perp}$ for orthogonal projections $P, Q$. -/
theorem adjoint_opK_mul_opK_eq_symmSubspace_orthogonal_starProjection {P Q : V →L[ℝ] V}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (opK P Q)† * opK P Q = (symmSubspace P Q)ᗮ.starProjection := by
  rw [adjoint_opK hP.isSelfAdjoint hQ.isSelfAdjoint, ← sq]
  exact opK_sq_eq_symmSubspace_orthogonal_starProjection hP hQ

end GeneralProjections

section FiniteDimensionalProjections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- When $V$ is finite-dimensional, $\mathrm{ran}(1 - T) = S^\perp$. -/
theorem range_one_sub_opT_of_finiteDimensional (P Q : V →L[ℝ] V) :
    ((1 : V →L[ℝ] V) - opT P Q).range = (symmSubspace P Q)ᗮ := by
  rw [← topologicalClosure_range_one_sub_opT P Q]
  exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq.symm

/-- When $V$ is finite-dimensional and $P, Q$ are orthogonal projections,
$\mathrm{ran}(C) = S^\perp$. -/
theorem range_opC_of_finiteDimensional {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    (opC P Q).range = (symmSubspace P Q)ᗮ := by
  rw [← topologicalClosure_range_opC hP hQ]
  exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq.symm

end FiniteDimensionalProjections

section ClosedComplementedPair

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ### Proposition 2.6: Structure of the Symmetric Subspace -/

private lemma opT_eq_opJ_mul_sub (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    opT K.starProjection L.starProjection =
      opJ K.starProjection L.starProjection * (K.starProjection - L.starProjection) := by
  let P := K.starProjection; let Q := L.starProjection
  rw [← one_mul (opT P Q), ← opJ_mul_opJ_eq_one K L hKL, mul_assoc, opJ_mul_opT]

/-- Proposition 2.6(a): $J$ maps the symmetric subspace $S$ onto itself ($J S = S$). -/
theorem map_opJ_symmSubspace (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (symmSubspace K.starProjection L.starProjection).map
      (opJ K.starProjection L.starProjection).toLinearMap =
      symmSubspace K.starProjection L.starProjection := by
  let P := K.starProjection; let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  have hmem : ∀ x ∈ symmSubspace P Q, opJ P Q x ∈ symmSubspace P Q := fun x hx ↦ by
    rw [mem_symmSubspace_iff] at hx ⊢
    have hTJ : opT P Q (opJ P Q x) = opJ P Q (opT P Q x) :=
      congr($((commute_opJ_opT hP.isSelfAdjoint hQ.isSelfAdjoint).symm.eq) x)
    rw [hTJ, hx]
  ext x
  rw [Submodule.mem_map]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hmem u hu,
    fun hx ↦ ⟨opJ P Q x, hmem x hx, opJ_apply_opJ_apply K L hKL x⟩⟩

/-- Proposition 2.6(b): If $x \in S$ decomposes as $x = y + z$ with $y \in K$ and $z \in L$, then
both $y \in S$ and $z \in S$. -/
theorem mem_symmSubspace_of_add_mem (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {x y z : V}
    (hx : x ∈ symmSubspace K.starProjection L.starProjection)
    (hy : y ∈ K) (hz : z ∈ L) (hxyz : x = y + z) :
    y ∈ symmSubspace K.starProjection L.starProjection ∧
      z ∈ symmSubspace K.starProjection L.starProjection := by
  let P := K.starProjection; let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  have hTy_K : opT P Q y ∈ K := Submodule.starProjection_eq_self_iff.1 <| by
    have hTP : P (opT P Q y) = opT P Q (P y) := congr($((commute_opT_left hP hQ).symm.eq) y)
    change P (opT P Q y) = opT P Q y
    rw [hTP, Submodule.starProjection_eq_self_iff.2 hy]
  have hTz_L : opT P Q z ∈ L := Submodule.starProjection_eq_self_iff.1 <| by
    have hTQ : Q (opT P Q z) = opT P Q (Q z) := congr($((commute_opT_right hP hQ).symm.eq) z)
    change Q (opT P Q z) = opT P Q z
    rw [hTQ, Submodule.starProjection_eq_self_iff.2 hz]
  have hTx : x = opT P Q y + opT P Q z := by
    rw [← mem_symmSubspace_iff.1 hx, hxyz, map_add]
  have heq : ((opT P Q y, opT P Q z) : V × V) = (y, z) :=
    (existsUnique_add_mem_of_isCompl K L hKL x).unique ⟨hTy_K, hTz_L, hTx⟩ ⟨hy, hz, hxyz⟩
  exact ⟨mem_symmSubspace_iff.2 (congrArg Prod.fst heq),
    mem_symmSubspace_iff.2 (congrArg Prod.snd heq)⟩

/-- Proposition 2.6(c), first part: for $y \in S \cap K$, one has $J Q y = -Q y$, $P Q y = 0$,
and $Q y \in S$. -/
theorem symmSubspace_inf_left_props (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {y : V}
    (hy : y ∈ symmSubspace K.starProjection L.starProjection ⊓ K) :
    let P := K.starProjection
    let Q := L.starProjection
    opJ P Q (Q y) = -(Q y) ∧ P (Q y) = 0 ∧ Q y ∈ symmSubspace P Q := by
  let P := K.starProjection; let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  rcases hy with ⟨hyS, hyK⟩
  have hTy : opT P Q y = y := mem_symmSubspace_iff.1 hyS
  have hPy : P y = y := Submodule.starProjection_eq_self_iff.2 hyK
  have hJy : opJ P Q y = y - Q y := by
    conv_lhs => rw [← hTy]
    rw [opJ_opT_apply P Q y, sub_apply, hPy]
  have hQy : Q y = y - opJ P Q y := by rw [hJy, sub_sub_cancel]
  have hJQy : opJ P Q (Q y) = -(Q y) := by
    rw [hQy, map_sub, opJ_apply_opJ_apply K L hKL]; abel
  have hPQy : P (Q y) = 0 := by
    have hT2y : (opT P Q ^ 2) y = y := by
      rw [sq]; change opT P Q (opT P Q y) = y; rw [hTy, hTy]
    have hexp : (opT P Q ^ 2) y = y - P (Q y) := by
      rw [opT_sq hP hQ]
      change P y + Q y - P (Q y) - Q (P y) = y - P (Q y)
      rw [hPy]; abel
    have hdiff : y - (y - P (Q y)) = 0 := sub_eq_zero.2 (hT2y.symm.trans hexp)
    simpa only [sub_sub_cancel] using hdiff
  have hQyS : Q y ∈ symmSubspace P Q := by
    have hQQy : Q (Q y) = Q y := congr($(hQ.isIdempotentElem.eq) y)
    rw [mem_symmSubspace_iff, opT_eq_opJ_mul_sub K L hKL]
    change opJ P Q (P (Q y) - Q (Q y)) = Q y
    rw [hPQy, hQQy, zero_sub, map_neg, hJQy, neg_neg]
  exact ⟨hJQy, hPQy, hQyS⟩

/-- Proposition 2.6(c), second part: for $z \in S \cap L$, one has $J P z = P z$, $Q P z = 0$,
and $P z \in S$. -/
theorem symmSubspace_inf_right_props (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {z : V}
    (hz : z ∈ symmSubspace K.starProjection L.starProjection ⊓ L) :
    let P := K.starProjection
    let Q := L.starProjection
    opJ P Q (P z) = P z ∧ Q (P z) = 0 ∧ P z ∈ symmSubspace P Q := by
  let P := K.starProjection; let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  rcases hz with ⟨hzS, hzL⟩
  have hTz : opT P Q z = z := mem_symmSubspace_iff.1 hzS
  have hQz : Q z = z := Submodule.starProjection_eq_self_iff.2 hzL
  have hJz : opJ P Q z = P z - z := by
    conv_lhs => rw [← hTz]
    rw [opJ_opT_apply P Q z, sub_apply, hQz]
  have hPz : P z = z + opJ P Q z := by rw [hJz, add_sub_cancel]
  have hJPz : opJ P Q (P z) = P z := by
    rw [hPz, map_add, opJ_apply_opJ_apply K L hKL, add_comm]
  have hQPz : Q (P z) = 0 := by
    have hT2z : (opT P Q ^ 2) z = z := by
      rw [sq]; change opT P Q (opT P Q z) = z; rw [hTz, hTz]
    have hexp : (opT P Q ^ 2) z = z - Q (P z) := by
      rw [opT_sq hP hQ]
      change P z + Q z - P (Q z) - Q (P z) = z - Q (P z)
      rw [hQz]; abel
    have hdiff : z - (z - Q (P z)) = 0 := sub_eq_zero.2 (hT2z.symm.trans hexp)
    simpa only [sub_sub_cancel] using hdiff
  have hPzS : P z ∈ symmSubspace P Q := by
    have hPPz : P (P z) = P z := congr($(hP.isIdempotentElem.eq) z)
    rw [mem_symmSubspace_iff, opT_eq_opJ_mul_sub K L hKL]
    change opJ P Q (P (P z) - Q (P z)) = P z
    rw [hPPz, hQPz, sub_zero, hJPz]
  exact ⟨hJPz, hQPz, hPzS⟩

private lemma mem_orthogonal_of_mem_symmSubspace_inf (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] {y : V}
    (hy : y ∈ symmSubspace K.starProjection L.starProjection ⊓ K) : y ∈ Lᗮ := by
  let P := K.starProjection; let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  have hker : (P + Q - 1) y = 0 :=
    LinearMap.mem_ker.1 (symmSubspace_eq_ker_add_sub_one hP hQ ▸ hy.1)
  have hPy : P y = y := Submodule.starProjection_eq_self_iff.2 hy.2
  have hQy : Q y = 0 := by simpa [sub_apply, add_apply, hPy] using hker
  rw [← Submodule.ker_starProjection]
  exact LinearMap.mem_ker.2 hQy

/-- Proposition 2.6(d): Decomposition $S = (L^\perp \cap K) + (K^\perp \cap L)$ of the symmetric
subspace. -/
theorem symmSubspace_eq_sup (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    symmSubspace K.starProjection L.starProjection = (Lᗮ ⊓ K) ⊔ (Kᗮ ⊓ L) := by
  let P := K.starProjection; let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  apply le_antisymm
  · intro x hx
    rcases Submodule.mem_sup.1 (hKL.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ K ⊔ L) with
      ⟨y, hyK, z, hzL, hxyz⟩
    obtain ⟨hyS, hzS⟩ := mem_symmSubspace_of_add_mem K L hKL hx hyK hzL hxyz.symm
    have hyLorth : y ∈ Lᗮ := mem_orthogonal_of_mem_symmSubspace_inf K L ⟨hyS, hyK⟩
    have hzKorth : z ∈ Kᗮ :=
      mem_orthogonal_of_mem_symmSubspace_inf L K ⟨symmSubspace_comm P Q ▸ hzS, hzL⟩
    exact hxyz ▸ Submodule.add_mem_sup ⟨hyLorth, hyK⟩ ⟨hzKorth, hzL⟩
  · refine sup_le (fun y ⟨hyLorth, hyK⟩ ↦ ?_) (fun z ⟨hzKorth, hzL⟩ ↦ ?_)
    · rw [symmSubspace_eq_ker_add_sub_one hP hQ, LinearMap.mem_ker, coe_coe]
      have hPy : P y = y := Submodule.starProjection_eq_self_iff.2 hyK
      have hQy : Q y = 0 := LinearMap.mem_ker.1 (Submodule.ker_starProjection L ▸ hyLorth)
      simp [sub_apply, add_apply, hPy, hQy]
    · rw [symmSubspace_eq_ker_add_sub_one hP hQ, LinearMap.mem_ker, coe_coe]
      have hPz : P z = 0 := LinearMap.mem_ker.1 (Submodule.ker_starProjection K ▸ hzKorth)
      have hQz : Q z = z := Submodule.starProjection_eq_self_iff.2 hzL
      simp [sub_apply, add_apply, hPz, hQz]

/-- Proposition 2.6(e), first part: $S \cap K = L^\perp \cap K$. -/
theorem symmSubspace_inf_left (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    symmSubspace K.starProjection L.starProjection ⊓ K = Lᗮ ⊓ K := by
  refine le_antisymm (fun x hx ↦ ⟨mem_orthogonal_of_mem_symmSubspace_inf K L hx, hx.2⟩) ?_
  refine le_inf ?_ inf_le_right
  rw [symmSubspace_eq_sup K L hKL]
  exact le_sup_left

/-- Proposition 2.6(e), second part: $S \cap L = K^\perp \cap L$. -/
theorem symmSubspace_inf_right (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    symmSubspace K.starProjection L.starProjection ⊓ L = Kᗮ ⊓ L := by
  rw [symmSubspace_comm]
  exact symmSubspace_inf_left L K hKL.symm

/-- Combined statement of Proposition 2.6 (a)--(e) for closed complementary subspaces $K, L$. -/
theorem symmSubspace_props (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    let P := K.starProjection
    let Q := L.starProjection
    let S := symmSubspace P Q
    S.map (opJ P Q).toLinearMap = S ∧
      (∀ x ∈ S, ∀ y ∈ K, ∀ z ∈ L, x = y + z → y ∈ S ∧ z ∈ S) ∧
      ((∀ y ∈ S ⊓ K, opJ P Q (Q y) = -(Q y) ∧ P (Q y) = 0 ∧ Q y ∈ S) ∧
        (∀ z ∈ S ⊓ L, opJ P Q (P z) = P z ∧ Q (P z) = 0 ∧ P z ∈ S)) ∧
      S = (Lᗮ ⊓ K) ⊔ (Kᗮ ⊓ L) ∧
      (S ⊓ K = Lᗮ ⊓ K ∧ S ⊓ L = Kᗮ ⊓ L) :=
  ⟨map_opJ_symmSubspace K L hKL,
    fun _ hx _ hy _ hz hxyz ↦ mem_symmSubspace_of_add_mem K L hKL hx hy hz hxyz,
    ⟨fun _ hy ↦ symmSubspace_inf_left_props K L hKL hy,
      fun _ hz ↦ symmSubspace_inf_right_props K L hKL hz⟩,
    symmSubspace_eq_sup K L hKL,
    ⟨symmSubspace_inf_left K L hKL, symmSubspace_inf_right K L hKL⟩⟩

/-! ### Corollary 2.7: Generic Position vs. Orthogonal Complementarity -/

/-- Corollary 2.7, first part: if $(K, L)$ is in generic position, then $S = \{0\}$. -/
theorem symmSubspace_eq_bot_of_isGenericPair (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) (hgen : IsGenericPair K L) :
    symmSubspace K.starProjection L.starProjection = ⊥ := by
  rcases isGenericPair_iff.1 hgen with ⟨_, hKLorth, hKorthL, _⟩
  rw [symmSubspace_eq_sup K L hKL, inf_comm Lᗮ K, hKLorth, hKorthL, bot_sup_eq]

/-- For closed complementary subspaces $K, L$, $S = \{0\}$ holds if and only if $(K, L)$ is in
generic position. -/
theorem symmSubspace_eq_bot_iff_isGenericPair (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    symmSubspace K.starProjection L.starProjection = ⊥ ↔ IsGenericPair K L := by
  refine ⟨fun hS ↦ ?_, symmSubspace_eq_bot_of_isGenericPair K L hKL⟩
  rw [symmSubspace_eq_sup K L hKL, sup_eq_bot_iff, inf_comm Lᗮ K] at hS
  exact isGenericPair_iff.2 ⟨disjoint_iff.1 hKL.disjoint, hS.1, hS.2,
    orthogonal_inf_orthogonal_eq_bot K L hKL.codisjoint.eq_top⟩

/-- When $(K, L)$ is a closed complementary pair in generic position, $K_{\mathrm{op}}^2 = 1$. -/
theorem opK_sq_eq_one_of_isGenericPair (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) (hgen : IsGenericPair K L) :
    opK K.starProjection L.starProjection ^ 2 = 1 := by
  have hP : IsStarProjection K.starProjection := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection L.starProjection := isStarProjection_starProjection (E := V) (U := L)
  have hS : (symmSubspace K.starProjection L.starProjection)ᗮ = ⊤ := by
    rw [symmSubspace_eq_bot_of_isGenericPair K L hKL hgen, Submodule.bot_orthogonal_eq_top]
  rw [opK_sq_eq_symmSubspace_orthogonal_starProjection hP hQ]
  exact (starProjection_congr_symm hS).trans Submodule.starProjection_top'

/-- When $(K, L)$ is a closed complementary pair in generic position, the partial isometry
$K_{\mathrm{op}}$ is an isometry on $V$. -/
theorem isometry_opK_of_isGenericPair (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) (hgen : IsGenericPair K L) :
    Isometry (opK K.starProjection L.starProjection) := by
  have hP : IsStarProjection K.starProjection := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection L.starProjection := isStarProjection_starProjection (E := V) (U := L)
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
  change (opK K.starProjection L.starProjection)† * opK K.starProjection L.starProjection = 1
  rw [adjoint_opK hP.isSelfAdjoint hQ.isSelfAdjoint, ← sq]
  exact opK_sq_eq_one_of_isGenericPair K L hKL hgen

/-- In a finite-dimensional real inner product space, if $(K, L)$ is a complementary pair in
generic position, then $C = |P + Q - 1|$ is invertible. -/
theorem isUnit_opC_of_isGenericPair [FiniteDimensional ℝ V] (K L : Submodule ℝ V)
    (hKL : IsCompl K L) (hgen : IsGenericPair K L) :
    IsUnit (opC K.starProjection L.starProjection) := by
  have hP : IsStarProjection K.starProjection := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection L.starProjection := isStarProjection_starProjection (E := V) (U := L)
  have hker : LinearMap.ker (opC K.starProjection L.starProjection).toLinearMap = ⊥ := by
    rw [← symmSubspace_eq_ker_opC hP hQ]
    exact symmSubspace_eq_bot_of_isGenericPair K L hKL hgen
  have hinj : Function.Injective (opC K.starProjection L.starProjection).toLinearMap :=
    LinearMap.ker_eq_bot.1 hker
  let e := LinearEquiv.ofInjectiveEndo (opC K.starProjection L.starProjection).toLinearMap hinj
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap]
  exact ⟨⟨e.toLinearMap, e.symm.toLinearMap, LinearMap.ext e.right_inv,
    LinearMap.ext e.left_inv⟩, rfl⟩

/-- Corollary 2.7, second part: if $K = L^\perp$ and $L = K^\perp$, then $P + Q = 1$ and
$S = V$. -/
theorem add_starProjection_eq_one_and_symmSubspace_eq_top_of_eq_orthogonal
    (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (hK : K = Lᗮ) (hL : L = Kᗮ) :
    K.starProjection + L.starProjection = 1 ∧
      symmSubspace K.starProjection L.starProjection = ⊤ := by
  have hKL : IsCompl K L := hL ▸ Submodule.isCompl_orthogonal K
  have hQ : L.starProjection = 1 - K.starProjection :=
    (starProjection_congr_symm hL).trans K.starProjection_orthogonal'
  refine ⟨by rw [hQ, add_sub_cancel], ?_⟩
  rw [symmSubspace_eq_sup K L hKL, ← hK, ← hL, inf_idem, inf_idem]
  exact hKL.codisjoint.eq_top

/-- Single-sided Corollary 2.7, second part: if $L = K^\perp$, then $P + Q = 1$ and $S = V$. -/
theorem add_starProjection_eq_one_and_symmSubspace_eq_top_of_eq_orthogonal_right
    (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (hL : L = Kᗮ) :
    K.starProjection + L.starProjection = 1 ∧
      symmSubspace K.starProjection L.starProjection = ⊤ := by
  have hK : K = Lᗮ := by
    rw [hL, Submodule.orthogonal_orthogonal]
  exact add_starProjection_eq_one_and_symmSubspace_eq_top_of_eq_orthogonal K L hK hL

/-! ### Proposition 2.8: Orthogonal Decomposition on $S$ and Generic Position on $S^\perp$ -/

/-- Vectors in $K \cap S$ and $L \cap S$ are mutually orthogonal. -/
theorem inner_eq_zero_of_mem_inf_symmSubspace (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {y z : V}
    (hy : y ∈ K ⊓ symmSubspace K.starProjection L.starProjection)
    (hz : z ∈ L ⊓ symmSubspace K.starProjection L.starProjection) :
    ⟪y, z⟫_ℝ = 0 := by
  rw [inf_comm, symmSubspace_inf_left K L hKL] at hy
  exact (L.mem_orthogonal' y).1 hy.1 z hz.1

/-- The intersections $K \cap S$ and $L \cap S$ span the symmetric subspace $S$. -/
theorem inf_symmSubspace_sup_inf_symmSubspace (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (K ⊓ symmSubspace K.starProjection L.starProjection) ⊔
      (L ⊓ symmSubspace K.starProjection L.starProjection) =
      symmSubspace K.starProjection L.starProjection := by
  rw [inf_comm K, inf_comm L, symmSubspace_inf_left K L hKL, symmSubspace_inf_right K L hKL,
    ← symmSubspace_eq_sup K L hKL]

/-- Viewed inside the Hilbert space $S$, the restrictions $K \cap S$ and $L \cap S$ are orthogonal
complements of one another. -/
theorem comap_symmSubspace_orthogonal_eq (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (K.comap (symmSubspace K.starProjection L.starProjection).subtype)ᗮ =
      L.comap (symmSubspace K.starProjection L.starProjection).subtype ∧
    (L.comap (symmSubspace K.starProjection L.starProjection).subtype)ᗮ =
      K.comap (symmSubspace K.starProjection L.starProjection).subtype := by
  let S := symmSubspace K.starProjection L.starProjection
  have haux : ∀ (A B : Submodule ℝ V) [A.HasOrthogonalProjection] [B.HasOrthogonalProjection],
      IsCompl A B → S = symmSubspace A.starProjection B.starProjection →
      (A.comap S.subtype)ᗮ = B.comap S.subtype := by
    intro A B _ _ hAB hS
    ext x
    rw [Submodule.mem_orthogonal, Submodule.mem_comap, Submodule.coe_subtype]
    refine ⟨fun hxorth ↦ ?_, fun hxB u huA ↦ ?_⟩
    · have hxS : (x : V) ∈ symmSubspace A.starProjection B.starProjection := hS ▸ x.2
      rcases Submodule.mem_sup.1 (hAB.codisjoint.eq_top ▸ Submodule.mem_top : (x : V) ∈ A ⊔ B) with
        ⟨u, huA, v, hvB, hux⟩
      obtain ⟨huS, hvS⟩ := mem_symmSubspace_of_add_mem A B hAB hxS huA hvB hux.symm
      have huv0 := inner_eq_zero_of_mem_inf_symmSubspace A B hAB ⟨huA, huS⟩ ⟨hvB, hvS⟩
      have h1 : ⟪u, (x : V)⟫_ℝ = 0 := hxorth ⟨u, hS.symm ▸ huS⟩ huA
      rw [← hux, inner_add_right, huv0, add_zero] at h1
      rw [← hux, inner_self_eq_zero.1 h1, zero_add]
      exact hvB
    · have hxS : (x : V) ∈ symmSubspace A.starProjection B.starProjection ⊓ B := ⟨hS ▸ x.2, hxB⟩
      rw [symmSubspace_inf_right A B hAB] at hxS
      exact (A.mem_orthogonal (x : V)).1 hxS.1 (u : V) huA
  exact ⟨haux K L hKL rfl, haux L K hKL.symm (symmSubspace_comm _ _)⟩

/-- Viewed inside the Hilbert space $S$, the restrictions $K \cap S$ and $L \cap S$ are
complementary (`IsCompl`). -/
theorem isCompl_comap_symmSubspace (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsCompl (K.comap (symmSubspace K.starProjection L.starProjection).subtype)
      (L.comap (symmSubspace K.starProjection L.starProjection).subtype) := by
  let S := symmSubspace K.starProjection L.starProjection
  refine ⟨disjoint_iff.2 (eq_bot_iff.2 ?_), codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  · rintro x ⟨hxK, hxL⟩
    rw [Submodule.mem_bot]
    apply Subtype.ext
    exact inner_self_eq_zero.1
      (inner_eq_zero_of_mem_inf_symmSubspace K L hKL ⟨hxK, x.2⟩ ⟨hxL, x.2⟩)
  · intro x _
    have hxS : (x : V) ∈ (K ⊓ S) ⊔ (L ⊓ S) := by
      rw [inf_symmSubspace_sup_inf_symmSubspace K L hKL]
      exact x.2
    rcases Submodule.mem_sup.1 hxS with ⟨y, ⟨hyK, hyS⟩, z, ⟨hzL, hzS⟩, hxyz⟩
    exact (Subtype.ext hxyz.symm : x = (⟨y, hyS⟩ : S) + ⟨z, hzS⟩) ▸ Submodule.add_mem_sup hyK hzL

/-- Proposition 2.8: If $x \in S^\perp$ decomposes as $x = y + z$ with $y \in K$ and $z \in L$,
then both $y \in S^\perp$ and $z \in S^\perp$. -/
theorem mem_symmSubspace_orthogonal_of_add_mem (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {x y z : V}
    (hx : x ∈ (symmSubspace K.starProjection L.starProjection)ᗮ)
    (hy : y ∈ K) (hz : z ∈ L) (hxyz : x = y + z) :
    y ∈ (symmSubspace K.starProjection L.starProjection)ᗮ ∧
      z ∈ (symmSubspace K.starProjection L.starProjection)ᗮ := by
  let P := K.starProjection; let Q := L.starProjection
  have hyOrth : y ∈ (symmSubspace P Q)ᗮ := by
    rw [(symmSubspace P Q).mem_orthogonal]
    intro u hu
    have hu' : u ∈ (Lᗮ ⊓ K) ⊔ (Kᗮ ⊓ L) := by
      rwa [symmSubspace_eq_sup K L hKL] at hu
    rcases Submodule.mem_sup.1 hu' with ⟨v, ⟨hvLorth, hvK⟩, w, ⟨hwKorth, _⟩, rfl⟩
    have hvS : v ∈ symmSubspace P Q := by
      rw [symmSubspace_eq_sup K L hKL]
      exact Submodule.mem_sup_left ⟨hvLorth, hvK⟩
    have hTv : opT P Q v = v := mem_symmSubspace_iff.1 hvS
    have hTxv : ⟪v, opT P Q x⟫_ℝ = 0 := by
      conv_lhs => rw [← adjoint_opT P Q]
      rw [adjoint_inner_right, hTv]
      exact ((symmSubspace P Q).mem_orthogonal x).1 hx v hvS
    have hvTz : ⟪v, opT P Q z⟫_ℝ = 0 := by
      conv_lhs => rw [← adjoint_opT P Q]
      rw [adjoint_inner_right, hTv]
      exact (L.mem_orthogonal' v).1 hvLorth z hz
    rw [hxyz, map_add, inner_add_right, hvTz, add_zero] at hTxv
    have hvy : ⟪v, y⟫_ℝ = 0 := by
      rw [← hTv, ← adjoint_inner_right, adjoint_opT]
      exact hTxv
    rw [inner_add_left, hvy, (K.mem_orthogonal' w).1 hwKorth y hy, add_zero]
  exact ⟨hyOrth, eq_sub_of_add_eq' hxyz.symm ▸ (symmSubspace P Q)ᗮ.sub_mem hx hyOrth⟩

/-- Specialization of Proposition 2.8 to vectors $x$ in the range of $1 - T$. -/
theorem mem_symmSubspace_orthogonal_of_mem_range_one_sub_opT (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L) {x y z : V}
    (hx : x ∈ ((1 : V →L[ℝ] V) - opT K.starProjection L.starProjection).range)
    (hy : y ∈ K) (hz : z ∈ L) (hxyz : x = y + z) :
    y ∈ (symmSubspace K.starProjection L.starProjection)ᗮ ∧
      z ∈ (symmSubspace K.starProjection L.starProjection)ᗮ := by
  refine mem_symmSubspace_orthogonal_of_add_mem K L hKL ?_ hy hz hxyz
  rw [← topologicalClosure_range_one_sub_opT]
  exact Submodule.le_topologicalClosure _ hx

/-- The restriction $U \cap S^\perp$ of any closed subspace $U \subseteq V$ to the Hilbert space
$S^\perp$ is closed and admits an orthogonal projection. -/
theorem hasOrthogonalProjection_comap_symmSubspace_orthogonal (U : Submodule ℝ V)
    [U.HasOrthogonalProjection] (P Q : V →L[ℝ] V) :
    (U.comap (symmSubspace P Q)ᗮ.subtype).HasOrthogonalProjection := by
  have : CompleteSpace (symmSubspace P Q)ᗮ :=
    Submodule.completeSpace_coe_of_hasOrthogonalProjection (symmSubspace P Q)ᗮ
  rw [Submodule.hasOrthogonalProjection_iff_isClosed]
  exact (Submodule.isClosed_of_hasOrthogonalProjection U).preimage continuous_subtype_val

/-- The restrictions of closed complementary subspaces $K, L$ to the Hilbert space $S^\perp$ remain
complementary (`IsCompl`). -/
theorem isCompl_comap_symmSubspace_orthogonal (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsCompl (K.comap (symmSubspace K.starProjection L.starProjection)ᗮ.subtype)
      (L.comap (symmSubspace K.starProjection L.starProjection)ᗮ.subtype) := by
  let S := symmSubspace K.starProjection L.starProjection
  refine ⟨disjoint_iff.2 (eq_bot_iff.2 ?_), codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  · rintro x ⟨hxK, hxL⟩
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hmem : (x : V) ∈ K ⊓ L := ⟨hxK, hxL⟩
    rwa [disjoint_iff.1 hKL.disjoint, Submodule.mem_bot] at hmem
  · intro x _
    rcases Submodule.mem_sup.1 (hKL.codisjoint.eq_top ▸ Submodule.mem_top : (x : V) ∈ K ⊔ L) with
      ⟨y, hyK, z, hzL, hxyz⟩
    obtain ⟨hyS, hzS⟩ := mem_symmSubspace_orthogonal_of_add_mem K L hKL x.2 hyK hzL hxyz.symm
    exact (Subtype.ext hxyz.symm : x = (⟨y, hyS⟩ : Sᗮ) + ⟨z, hzS⟩) ▸ Submodule.add_mem_sup hyK hzL

private lemma comap_inf_orthogonal_eq_bot_of_eq_symmSubspace
    (K L S : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    [S.HasOrthogonalProjection] (hKL : IsCompl K L)
    (hS : S = symmSubspace K.starProjection L.starProjection) :
    K.comap Sᗮ.subtype ⊓ (L.comap Sᗮ.subtype)ᗮ = ⊥ := by
  rw [eq_bot_iff]
  rintro y' ⟨hyK, hyL'orth⟩
  rw [Submodule.mem_bot]
  apply Subtype.ext
  let y : V := y'
  have hyLorth : y ∈ Lᗮ := by
    rw [L.mem_orthogonal]
    intro z hzL
    let z₁ : V := S.starProjection z
    let z₂ : V := Sᗮ.starProjection z
    have hz_decomp : z = z₁ + z₂ := by
      simp only [z₁, z₂, Submodule.starProjection_orthogonal_val, add_sub_cancel]
    have hz₁S : z₁ ∈ (Lᗮ ⊓ K) ⊔ (Kᗮ ⊓ L) := by
      rw [← symmSubspace_eq_sup K L hKL, ← hS]
      exact Submodule.starProjection_apply_mem S z
    rcases Submodule.mem_sup.1 hz₁S with ⟨a, ⟨haLorth, haK⟩, b, ⟨_, hbL⟩, hz₁_eq⟩
    have haS : a ∈ S :=
      hS.symm ▸ symmSubspace_eq_sup K L hKL ▸ Submodule.mem_sup_left ⟨haLorth, haK⟩
    have ha0 : a = 0 := by
      have haz : ⟪a, z⟫_ℝ = 0 := (L.mem_orthogonal' a).1 haLorth z hzL
      have hab : ⟪a, b⟫_ℝ = 0 := (L.mem_orthogonal' a).1 haLorth b hbL
      have haz₂ : ⟪a, z₂⟫_ℝ = 0 :=
        (S.mem_orthogonal z₂).1 (Submodule.starProjection_apply_mem Sᗮ z) a haS
      rw [hz_decomp, ← hz₁_eq, inner_add_right, inner_add_right, hab, haz₂, add_zero,
        add_zero] at haz
      exact inner_self_eq_zero.1 haz
    have hz₁_L : z₁ ∈ L := by rw [← hz₁_eq, ha0, zero_add]; exact hbL
    have hz₂_L : z₂ ∈ L := eq_sub_of_add_eq' hz_decomp.symm ▸ L.sub_mem hzL hz₁_L
    have h1 : ⟪z₁, y⟫_ℝ = 0 :=
      (S.mem_orthogonal y).1 y'.2 z₁ (Submodule.starProjection_apply_mem S z)
    have h2 : ⟪z₂, y⟫_ℝ = 0 := ((L.comap Sᗮ.subtype).mem_orthogonal y').1 hyL'orth
      ⟨z₂, Submodule.starProjection_apply_mem Sᗮ z⟩ hz₂_L
    rw [hz_decomp, inner_add_left, h1, h2, add_zero]
  have hyS : y ∈ S :=
    hS.symm ▸ symmSubspace_eq_sup K L hKL ▸ Submodule.mem_sup_left ⟨hyLorth, hyK⟩
  exact inner_self_eq_zero.1 ((S.mem_orthogonal y).1 y'.2 y hyS)

/-- The restrictions of closed complementary subspaces $K, L$ to the Hilbert space $S^\perp$ are in
Halmos generic position (`IsGenericPair`). -/
theorem isGenericPair_comap_symmSubspace_orthogonal (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsGenericPair (K.comap (symmSubspace K.starProjection L.starProjection)ᗮ.subtype)
      (L.comap (symmSubspace K.starProjection L.starProjection)ᗮ.subtype) := by
  let S := symmSubspace K.starProjection L.starProjection
  have hCompl := isCompl_comap_symmSubspace_orthogonal K L hKL
  have hKL_orth : K.comap Sᗮ.subtype ⊓ (L.comap Sᗮ.subtype)ᗮ = ⊥ :=
    comap_inf_orthogonal_eq_bot_of_eq_symmSubspace K L S hKL rfl
  have hLK_orth : (K.comap Sᗮ.subtype)ᗮ ⊓ L.comap Sᗮ.subtype = ⊥ := by
    rw [inf_comm]
    exact comap_inf_orthogonal_eq_bot_of_eq_symmSubspace L K S hKL.symm (symmSubspace_comm _ _)
  exact isGenericPair_iff.2 ⟨disjoint_iff.1 hCompl.disjoint, hKL_orth, hLK_orth,
    orthogonal_inf_orthogonal_eq_bot _ _ hCompl.codisjoint.eq_top⟩

end ClosedComplementedPair

section FiniteDimensionalComplementedPair

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma finrank_le_of_inf_orthogonal_eq_bot_aux {U W : Submodule ℝ V}
    (hUW : U ⊓ Wᗮ = ⊥) : Module.finrank ℝ U ≤ Module.finrank ℝ W := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U Wᗮ
  rw [hUW, finrank_bot, add_zero] at hdim
  have hle : Module.finrank ℝ U + Module.finrank ℝ Wᗮ ≤ Module.finrank ℝ V := by
    rw [← hdim]
    exact Submodule.finrank_le (U ⊔ Wᗮ)
  have horth : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = Module.finrank ℝ V :=
    Submodule.finrank_add_finrank_orthogonal W
  omega

/-- In a finite-dimensional real inner product space, any pair of subspaces $(K, L)$ in Halmos
generic position has equal dimension (`kms24v5.tex`, Section 4, lines 2438--2439). -/
theorem finrank_eq_of_isGenericPair (K L : Submodule ℝ V) (hgen : IsGenericPair K L) :
    Module.finrank ℝ K = Module.finrank ℝ L := by
  rcases isGenericPair_iff.1 hgen with ⟨_, hKLorth, hKorthL, _⟩
  exact Nat.le_antisymm
    (finrank_le_of_inf_orthogonal_eq_bot_aux hKLorth)
    (finrank_le_of_inf_orthogonal_eq_bot_aux (inf_comm Kᗮ L ▸ hKorthL))

/-- In a finite-dimensional real inner product space, two subspaces $K, L$ of unequal dimension
cannot be in generic position (`kms24v5.tex`, Section 4, lines 2438--2439). -/
theorem not_isGenericPair_of_finrank_ne (K L : Submodule ℝ V)
    (hne : Module.finrank ℝ K ≠ Module.finrank ℝ L) : ¬ IsGenericPair K L :=
  fun hgen ↦ hne (finrank_eq_of_isGenericPair K L hgen)

/-- For complementary subspaces $K, L$ of unequal dimension in a finite-dimensional real inner
product space, the symmetric subspace $S$ is nontrivial (`S ≠ ⊥`). -/
theorem symmSubspace_ne_bot_of_finrank_ne (K L : Submodule ℝ V) (hKL : IsCompl K L)
    (hne : Module.finrank ℝ K ≠ Module.finrank ℝ L) :
    symmSubspace K.starProjection L.starProjection ≠ ⊥ :=
  mt (symmSubspace_eq_bot_iff_isGenericPair K L hKL).1 (not_isGenericPair_of_finrank_ne K L hne)

/-- For complementary subspaces $K, L$ of unequal dimension in a finite-dimensional real inner
product space, the operator $P + Q - 1$ is singular (`¬ IsUnit (P + Q - 1)`,
`kms24v5.tex`, Section 2.5, lines 457--459). -/
theorem not_isUnit_add_starProjection_sub_one_of_finrank_ne (K L : Submodule ℝ V)
    (hKL : IsCompl K L) (hne : Module.finrank ℝ K ≠ Module.finrank ℝ L) :
    ¬ IsUnit (K.starProjection + L.starProjection - 1) := by
  have hP : IsStarProjection K.starProjection := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection L.starProjection := isStarProjection_starProjection (E := V) (U := L)
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
  change (K.starProjection + L.starProjection - 1).ker ≠ ⊥
  rw [← symmSubspace_eq_ker_add_sub_one hP hQ]
  exact symmSubspace_ne_bot_of_finrank_ne K L hKL hne

/-- For complementary subspaces $K, L$ of unequal dimension in a finite-dimensional real inner
product space, the modulus $C = |P + Q - 1|$ is singular (`¬ IsUnit (opC P Q)`,
`kms24v5.tex`, Section 2.5, lines 457--459). -/
theorem not_isUnit_opC_of_finrank_ne (K L : Submodule ℝ V) (hKL : IsCompl K L)
    (hne : Module.finrank ℝ K ≠ Module.finrank ℝ L) :
    ¬ IsUnit (opC K.starProjection L.starProjection) := by
  have hP : IsStarProjection K.starProjection := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection L.starProjection := isStarProjection_starProjection (E := V) (U := L)
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
  change (opC K.starProjection L.starProjection).ker ≠ ⊥
  rw [← symmSubspace_eq_ker_opC hP hQ]
  exact symmSubspace_ne_bot_of_finrank_ne K L hKL hne

end FiniteDimensionalComplementedPair

end Papers.arxiv_2501_04010
