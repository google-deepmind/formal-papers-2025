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

public import Mathlib.Analysis.Normed.Module.Complemented
public import Papers.arxiv_2501_04010.OrthogonalProjections
public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Complementary Subspace Pairs and Uniqueness of the Conjugation Isometry $J$

Formalization of Sections 2.4 and 2.5 of Jan Naudts and Jun Zhang,
*Pairs of Subspaces, Split Quaternions and the Modular Operator* (`arXiv:2501.04010v2`),
under standard Lean axioms.

Given two closed complementary subspaces $K, L$ of a real Hilbert space $V$ ($K + L = V$ and
$K \cap L = \{0\}$, modeled by `IsCompl K L` with orthogonal projections `P = K.starProjection`
and `Q = L.starProjection`), this module proves:
* the complementary decomposition of $K^\perp$ and $L^\perp$ (`isCompl_orthogonal`),
* strict positivity and invertibility of $P + Q$, $2 - (P + Q)$, $P - Q$, and $T$, together with
  $T = (P + Q)^{1/2}(2 - (P + Q))^{1/2}$, orthogonality and involution $J^2 = 1$ of $J$, and the
  intertwining identities $J P = (1 - Q) J$ and $J Q = (1 - P) J$,
* Rieffel and van Daele's characterization of $J$ as the unique self-adjoint orthogonal operator
  mapping $K$ onto $L^\perp$ and $L$ onto $K^\perp$ with $\langle J y, y \rangle \ge 0$ on $K$
  and $\langle J z, z \rangle \le 0$ on $L$.

## Main declarations

* `Papers.arxiv_2501_04010.IsGenericPair`: Halmos generic-position predicate for two subspaces.
* `Papers.arxiv_2501_04010.isCompl_orthogonal`: $K^\perp \cap L^\perp = \{0\}$ and
  $K^\perp + L^\perp = V$.
* `Papers.arxiv_2501_04010.isStrictlyPositive_add_starProjection`,
  `Papers.arxiv_2501_04010.isStrictlyPositive_two_sub_add_starProjection`,
  `Papers.arxiv_2501_04010.opT_eq_sqrt_mul_sqrt`,
  `Papers.arxiv_2501_04010.isStrictlyPositive_opT`,
  `Papers.arxiv_2501_04010.opJ_sq_eq_one`,
  `Papers.arxiv_2501_04010.opJ_mul_starProjection_left`,
  `Papers.arxiv_2501_04010.opJ_mul_starProjection_right`: properties of $P + Q$, $T$, and $J$.
* `Papers.arxiv_2501_04010.existsUnique_opJ_characterization`,
  `Papers.arxiv_2501_04010.existsUnique_opJ_characterization_orthogonal`: existence and
  uniqueness of $J$.

## Source correspondence

* Section 2.4 (`kms24v5.tex`, lines 396--442): `existsUnique_add_mem_of_isCompl`,
  `IsGenericPair`, `isGenericPair_symm`,
  `isGenericPair_orthogonal_iff`, `isGenericPair_all_six`, `orthogonal_inf_orthogonal_eq_bot`,
  `orthogonal_sup_orthogonal_eq_top`, `orthogonal_sup_orthogonal_eq_top_of_finiteDimensional`,
  `isCompl_orthogonal`.
* Section 2.5 (`kms24v5.tex`, lines 443--576):
  `isUnit_sub_starProjection`, `isStrictlyPositive_add_starProjection`,
  `isStrictlyPositive_two_sub_add_starProjection`, `opT_eq_sqrt_mul_sqrt`,
  `isStrictlyPositive_opT`, `opJ_sq_eq_one`, `isometry_opJ`, `opJLinearIsometryEquiv`,
  `commute_opT_left`, `commute_opT_right`,
  `opJ_mul_starProjection_left`, `opJ_mul_starProjection_right`, `subspacePair_props`,
  `map_opJ_left`, `map_opJ_right`, `inner_opJ_self_nonneg_of_mem_left`,
  `inner_opJ_self_nonpos_of_mem_right`, `existsUnique_opJ_characterization`,
  `existsUnique_opJ_characterization_orthogonal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

section SubspaceDecomposition

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Halmos's generic-position condition on a pair of subspaces $K, L \subseteq V$: all four
pairwise intersections among $K, L, K^\perp, L^\perp$ are trivial. -/
def IsGenericPair (K L : Submodule ℝ V) : Prop :=
  K ⊓ L = ⊥ ∧ K ⊓ Lᗮ = ⊥ ∧ Kᗮ ⊓ L = ⊥ ∧ Kᗮ ⊓ Lᗮ = ⊥

theorem isGenericPair_def (K L : Submodule ℝ V) :
    IsGenericPair K L = (K ⊓ L = ⊥ ∧ K ⊓ Lᗮ = ⊥ ∧ Kᗮ ⊓ L = ⊥ ∧ Kᗮ ⊓ Lᗮ = ⊥) := by rfl

@[simp, grind =]
theorem isGenericPair_iff {K L : Submodule ℝ V} :
    IsGenericPair K L ↔ K ⊓ L = ⊥ ∧ K ⊓ Lᗮ = ⊥ ∧ Kᗮ ⊓ L = ⊥ ∧ Kᗮ ⊓ Lᗮ = ⊥ := Iff.rfl

/-- Symmetry of Halmos's generic-position predicate in $K$ and $L$. -/
theorem isGenericPair_symm (K L : Submodule ℝ V) :
    IsGenericPair K L ↔ IsGenericPair L K := by
  simp only [isGenericPair_iff, inf_comm]
  tauto

/-- When $K$ and $L$ are in generic position, all six pairwise intersections among
$K, L, K^\perp, L^\perp$ are trivial. -/
theorem isGenericPair_all_six (K L : Submodule ℝ V) :
    IsGenericPair K L →
      K ⊓ L = ⊥ ∧ K ⊓ Kᗮ = ⊥ ∧ K ⊓ Lᗮ = ⊥ ∧ L ⊓ Kᗮ = ⊥ ∧ L ⊓ Lᗮ = ⊥ ∧ Kᗮ ⊓ Lᗮ = ⊥ := by
  rintro ⟨hKL, hKL', hK'L, hK'L'⟩
  exact ⟨hKL, K.inf_orthogonal_eq_bot, hKL', by rwa [inf_comm], L.inf_orthogonal_eq_bot, hK'L'⟩

/-- Every vector $x \in V$ decomposes uniquely as $x = y + z$ with $y \in K$ and $z \in L$ when
$K$ and $L$ are complementary subspaces (`IsCompl K L`). -/
theorem existsUnique_add_mem_of_isCompl (K L : Submodule ℝ V) (hKL : IsCompl K L) (x : V) :
    ∃! yz : V × V, yz.1 ∈ K ∧ yz.2 ∈ L ∧ x = yz.1 + yz.2 := by
  let p : V →ₗ[ℝ] K := K.projectionOnto L hKL
  refine ⟨((p x : V), x - (p x : V)), ⟨(p x).2, ?_, (add_sub_cancel _ _).symm⟩, ?_⟩
  · have hker : p (x - (p x : V)) = 0 := by
      rw [map_sub, Submodule.projectionOnto_apply_of_mem_left hKL (p x).2, sub_self]
    exact (Submodule.projectionOnto_apply_eq_zero_iff hKL).1 hker
  · rintro ⟨y, z⟩ ⟨hy, hz, rfl⟩
    have hpy : p (y + z) = ⟨y, hy⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_of_mem_left hKL hy,
        Submodule.projectionOnto_apply_right hKL ⟨z, hz⟩, add_zero]
    have hy_eq : y = (p (y + z) : V) := congrArg Subtype.val hpy.symm
    refine Prod.ext hy_eq ?_
    rw [← hy_eq, add_sub_cancel_left]

/-- If $K + L = V$, then $K^\perp \cap L^\perp = \{0\}$. -/
theorem orthogonal_inf_orthogonal_eq_bot (K L : Submodule ℝ V) (hsup : K ⊔ L = ⊤) :
    Kᗮ ⊓ Lᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rcases hx with ⟨hxK, hxL⟩
  have hall : ∀ w ∈ K ⊔ L, ⟪w, x⟫_ℝ = 0 := by
    intro w hw
    rcases Submodule.mem_sup.1 hw with ⟨y, hy, z, hz, rfl⟩
    rw [inner_add_left, (K.mem_orthogonal x).1 hxK y hy,
      (L.mem_orthogonal x).1 hxL z hz, add_zero]
  have hself : ⟪x, x⟫_ℝ = 0 := hall x (hsup ▸ Submodule.mem_top)
  exact inner_self_eq_zero.1 hself

/-- In a finite-dimensional real inner product space, $K \cap L = \{0\}$ implies
$K^\perp + L^\perp = V$ (`kms24v5.tex`, Section 2.4, lines 437--441). -/
theorem orthogonal_sup_orthogonal_eq_top_of_finiteDimensional [FiniteDimensional ℝ V]
    (K L : Submodule ℝ V) (hinf : K ⊓ L = ⊥) : Kᗮ ⊔ Lᗮ = ⊤ := by
  have h1 : (Kᗮ ⊔ Lᗮ)ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have hxK : x ∈ K := by
      rw [← Submodule.orthogonal_orthogonal (K := K), Submodule.mem_orthogonal]
      intro u hu
      exact hx u (Submodule.mem_sup_left hu)
    have hxL : x ∈ L := by
      rw [← Submodule.orthogonal_orthogonal (K := L), Submodule.mem_orthogonal]
      intro v hv
      exact hx v (Submodule.mem_sup_right hv)
    have hmem : x ∈ K ⊓ L := ⟨hxK, hxL⟩
    rwa [hinf, Submodule.mem_bot] at hmem
  rw [← Submodule.orthogonal_orthogonal (K := Kᗮ ⊔ Lᗮ), h1, Submodule.bot_orthogonal_eq_top]

private lemma starProjection_congr' {U W : Submodule ℝ V} [U.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (h : U = W) : U.starProjection = W.starProjection := by
  subst h
  rfl

private lemma injective_of_isUnit {A : V →L[ℝ] V} (hA : IsUnit A) : Function.Injective A := by
  obtain ⟨u, rfl⟩ := hA
  intro x y hxy
  have h1 : ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ((u : V →L[ℝ] V) x) =
      ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) ((u : V →L[ℝ] V) y) := congrArg _ hxy
  have hmul : ((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * (u : V →L[ℝ] V) = 1 := u.inv_mul
  change (((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * (u : V →L[ℝ] V)) x =
    (((u⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) * (u : V →L[ℝ] V)) y at h1
  simpa [hmul] using h1

end SubspaceDecomposition

section ClosedComplementedPair

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma isStarProjection_nonneg {P : V →L[ℝ] V} (hP : IsStarProjection P) : 0 ≤ P := by
  have heq : star P * P = P := by rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  exact heq ▸ star_mul_self_nonneg P

/-- Continuous oblique projection onto $K$ along $L$ for closed complementary subspaces. -/
private def obliqueProj (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) : V →L[ℝ] V :=
  K.subtypeL ∘L K.projectionOntoL L
    (Submodule.IsCompl.isTopCompl_of_isClosed hKL
      (Submodule.isClosed_of_hasOrthogonalProjection K)
      (Submodule.isClosed_of_hasOrthogonalProjection L))

private lemma obliqueProj_apply_mem_left (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {y : V} (hy : y ∈ K) :
    obliqueProj K L hKL y = y := by
  simp [obliqueProj, Submodule.coe_projectionOntoL,
    Submodule.projectionOnto_apply_of_mem_left hKL hy]

private lemma obliqueProj_apply_mem_right (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {z : V} (hz : z ∈ L) :
    obliqueProj K L hKL z = 0 := by
  have h := Submodule.projectionOnto_apply_right hKL ⟨z, hz⟩
  simp [obliqueProj, Submodule.coe_projectionOntoL, h]

private lemma obliqueProj_mem_left (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) (x : V) :
    obliqueProj K L hKL x ∈ K :=
  (K.projectionOntoL L
    (Submodule.IsCompl.isTopCompl_of_isClosed hKL
      (Submodule.isClosed_of_hasOrthogonalProjection K)
      (Submodule.isClosed_of_hasOrthogonalProjection L)) x).2

private lemma sub_obliqueProj_mem_right (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) (x : V) :
    x - obliqueProj K L hKL x ∈ L := by
  have h1 : K.projectionOnto L hKL (x - obliqueProj K L hKL x) = 0 := by
    rw [map_sub]
    have h2 : obliqueProj K L hKL x = (K.projectionOnto L hKL x : V) := by
      simp [obliqueProj, Submodule.coe_projectionOntoL]
    rw [h2, Submodule.projectionOnto_apply_of_mem_left hKL (K.projectionOnto L hKL x).2, sub_self]
  exact (Submodule.projectionOnto_apply_eq_zero_iff hKL).1 h1

/-- Auxiliary reflection $S_0(y + z) = y - z$ used internally to establish bounded invertibility of
$P - Q$, $P + Q$, and $2 - (P + Q)$ on arbitrary complete real Hilbert spaces. -/
private def reflAux (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) : V →L[ℝ] V :=
  (2 : ℝ) • obliqueProj K L hKL - 1

private lemma reflAux_apply_mem_left (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {y : V} (hy : y ∈ K) :
    reflAux K L hKL y = y := by
  rw [reflAux, sub_apply, smul_apply, obliqueProj_apply_mem_left K L hKL hy,
    one_apply_eq_self, two_smul, add_sub_cancel_right]

private lemma reflAux_apply_mem_right (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {z : V} (hz : z ∈ L) :
    reflAux K L hKL z = -z := by
  simp [reflAux, obliqueProj_apply_mem_right K L hKL hz]

private lemma reflAux_sq (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    reflAux K L hKL * reflAux K L hKL = 1 := by
  ext x
  have hy := obliqueProj_mem_left K L hKL x
  have hz := sub_obliqueProj_mem_right K L hKL x
  have hx : x = obliqueProj K L hKL x + (x - obliqueProj K L hKL x) := (add_sub_cancel _ _).symm
  change reflAux K L hKL (reflAux K L hKL x) = x
  conv_lhs => rw [hx]
  rw [map_add, reflAux_apply_mem_left K L hKL hy, reflAux_apply_mem_right K L hKL hz,
    map_add, reflAux_apply_mem_left K L hKL hy, map_neg, reflAux_apply_mem_right K L hKL hz,
    neg_neg]
  exact hx.symm

private lemma reflAux_mul_starProjection_left (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    reflAux K L hKL * K.starProjection = K.starProjection := by
  ext x
  exact reflAux_apply_mem_left K L hKL (Submodule.starProjection_apply_mem K x)

private lemma reflAux_mul_starProjection_right (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    reflAux K L hKL * L.starProjection = -L.starProjection := by
  ext x
  exact reflAux_apply_mem_right K L hKL (Submodule.starProjection_apply_mem L x)

private lemma sub_starProjection_mul_reflAux (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (K.starProjection - L.starProjection) * reflAux K L hKL =
      (2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection) := by
  ext x
  let y := obliqueProj K L hKL x
  let z := x - obliqueProj K L hKL x
  have hy : y ∈ K := obliqueProj_mem_left K L hKL x
  have hz : z ∈ L := sub_obliqueProj_mem_right K L hKL x
  have hx : x = y + z := (add_sub_cancel _ _).symm
  have hPy : K.starProjection y = y := Submodule.starProjection_eq_self_iff.2 hy
  have hQz : L.starProjection z = z := Submodule.starProjection_eq_self_iff.2 hz
  change (K.starProjection - L.starProjection) (reflAux K L hKL x) =
    ((2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection)) x
  rw [hx, map_add, reflAux_apply_mem_left K L hKL hy, reflAux_apply_mem_right K L hKL hz]
  rw [sub_apply, sub_apply, smul_apply, one_apply_eq_self, add_apply,
    map_add, map_add, map_add, map_add, map_neg, map_neg, hPy, hQz, two_smul]
  abel

/-- When $K$ and $L$ are closed complementary subspaces of $V$, their orthogonal complements also
span $V$: $K^\perp + L^\perp = V$. -/
theorem orthogonal_sup_orthogonal_eq_top (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) : Kᗮ ⊔ Lᗮ = ⊤ := by
  rw [eq_top_iff]
  intro v _
  let P₀ := obliqueProj K L hKL
  have h1 : (1 - P₀†) v ∈ Kᗮ := by
    rw [K.mem_orthogonal]
    intro y hy
    calc
      ⟪y, (1 - P₀†) v⟫_ℝ = ⟪y, v⟫_ℝ - ⟪y, (P₀†) v⟫_ℝ := by
        rw [sub_apply, one_apply_eq_self, inner_sub_right]
      _ = ⟪y, v⟫_ℝ - ⟪P₀ y, v⟫_ℝ := by rw [adjoint_inner_right]
      _ = ⟪y, v⟫_ℝ - ⟪y, v⟫_ℝ := by rw [obliqueProj_apply_mem_left K L hKL hy]
      _ = 0 := sub_self _
  have h2 : (P₀†) v ∈ Lᗮ := by
    rw [L.mem_orthogonal]
    intro z hz
    rw [adjoint_inner_right, obliqueProj_apply_mem_right K L hKL hz, inner_zero_left]
  have hv : (1 - P₀†) v + (P₀†) v = v := by simp [sub_apply]
  exact hv ▸ Submodule.add_mem_sup h1 h2

/-- When $K$ and $L$ are closed complementary subspaces of $V$, their orthogonal complements
$K^\perp$ and $L^\perp$ are also complementary (`IsCompl Kᗮ Lᗮ`). -/
theorem isCompl_orthogonal (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) : IsCompl Kᗮ Lᗮ :=
  ⟨disjoint_iff.2 (orthogonal_inf_orthogonal_eq_bot K L hKL.codisjoint.eq_top),
    codisjoint_iff.2 (orthogonal_sup_orthogonal_eq_top K L hKL)⟩

/-- For closed subspaces $K, L \subseteq V$, $(K^\perp, L^\perp)$ is in generic position if and
only if $(K, L)$ is in generic position. -/
theorem isGenericPair_orthogonal_iff (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] : IsGenericPair Kᗮ Lᗮ ↔ IsGenericPair K L := by
  let _ := ‹CompleteSpace V›
  simp only [isGenericPair_iff, Submodule.orthogonal_orthogonal]
  tauto

/-! ### Section 2.5: Invertibility, Strict Positivity, and Uniqueness of $J$ -/

/-- For closed complementary subspaces $K, L$, the difference of projections $P - Q$ is invertible
as a bounded linear operator on $V$. -/
theorem isUnit_sub_starProjection (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsUnit (K.starProjection - L.starProjection) := by
  let P := K.starProjection
  let Q := L.starProjection
  let S := reflAux K L hKL
  have hPsa : star P = P := (isStarProjection_starProjection (E := V) (U := K)).isSelfAdjoint
  have hQsa : star Q = Q := (isStarProjection_starProjection (E := V) (U := L)).isSelfAdjoint
  have hSP_sub : S * (P - Q) = P + Q := by
    calc
      S * (P - Q) = S * P - S * Q := mul_sub S P Q
      _ = P - (-Q) := by
        rw [reflAux_mul_starProjection_left K L hKL, reflAux_mul_starProjection_right K L hKL]
      _ = P + Q := sub_neg_eq_add P Q
  have hPS_adj : (P - Q) * star S = P + Q := by
    have hadj := congrArg star hSP_sub
    simpa only [star_mul, star_sub, star_add, hPsa, hQsa] using hadj
  have hPS : (P - Q) * S = (2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q) :=
    sub_starProjection_mul_reflAux K L hKL
  let W : V →L[ℝ] V := (2⁻¹ : ℝ) • (S + star S)
  have hright : (P - Q) * W = 1 := by
    calc
      (P - Q) * ((2⁻¹ : ℝ) • (S + star S))
        = (2⁻¹ : ℝ) • ((P - Q) * S + (P - Q) * star S) := by rw [mul_smul_comm, mul_add]
      _ = (2⁻¹ : ℝ) • (((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q)) + (P + Q)) := by rw [hPS, hPS_adj]
      _ = (2⁻¹ : ℝ) • (2 : ℝ) • (1 : V →L[ℝ] V) := by rw [sub_add_cancel]
      _ = 1 := by norm_num [smul_smul]
  have hWsa : star W = W := by
    simp only [W, star_smul, star_add, star_star, star_trivial]
    rw [add_comm]
  have hleft : W * (P - Q) = 1 := by
    have hadj := congrArg star hright
    simpa only [star_mul, star_sub, star_one, hPsa, hQsa, hWsa] using hadj
  exact ⟨⟨P - Q, W, hright, hleft⟩, rfl⟩

/-- Every orthogonal projection is nonnegative in the Loewner order (`0 ≤ U.starProjection`). -/
theorem starProjection_nonneg (U : Submodule ℝ V) [U.HasOrthogonalProjection] :
    0 ≤ U.starProjection :=
  isStarProjection_nonneg (isStarProjection_starProjection (E := V) (U := U))

/-- For closed complementary subspaces $K, L$, the sum $P + Q$ is strictly positive. -/
theorem isStrictlyPositive_add_starProjection (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsStrictlyPositive (K.starProjection + L.starProjection) := by
  have hS : IsUnit (reflAux K L hKL) :=
    ⟨⟨reflAux K L hKL, reflAux K L hKL, reflAux_sq K L hKL, reflAux_sq K L hKL⟩, rfl⟩
  have hSP_sub : reflAux K L hKL * (K.starProjection - L.starProjection) =
      K.starProjection + L.starProjection := by
    rw [mul_sub, reflAux_mul_starProjection_left K L hKL,
      reflAux_mul_starProjection_right K L hKL, sub_neg_eq_add]
  have hunit : IsUnit (K.starProjection + L.starProjection) :=
    hSP_sub ▸ hS.mul (isUnit_sub_starProjection K L hKL)
  exact hunit.isStrictlyPositive (add_nonneg (starProjection_nonneg K) (starProjection_nonneg L))

/-- Strict inner-product positivity $\langle (P + Q) x, x \rangle > 0$ for all $x \ne 0$. -/
theorem inner_add_starProjection_pos (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {x : V} (hx : x ≠ 0) :
    0 < ⟪(K.starProjection + L.starProjection) x, x⟫_ℝ := by
  have hPK : ∀ u : Submodule ℝ V, [u.HasOrthogonalProjection] →
      ⟪u.starProjection x, x⟫_ℝ = ‖u.starProjection x‖ ^ 2 := by
    intro u _
    have hu : IsStarProjection u.starProjection := isStarProjection_starProjection (E := V) (U := u)
    have hsq : u.starProjection† ∘L u.starProjection = u.starProjection := by
      change star u.starProjection * u.starProjection = u.starProjection
      rw [hu.isSelfAdjoint.star_eq, hu.isIdempotentElem.eq]
    calc
      ⟪u.starProjection x, x⟫_ℝ = ⟪(u.starProjection† ∘L u.starProjection) x, x⟫_ℝ := by rw [hsq]
      _ = ⟪u.starProjection x, u.starProjection x⟫_ℝ := by simp [adjoint_inner_left]
      _ = ‖u.starProjection x‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [add_apply, inner_add_left, hPK K, hPK L]
  have hnonneg : 0 ≤ ‖K.starProjection x‖ ^ 2 + ‖L.starProjection x‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
  have hK0 : K.starProjection x = 0 := by
    have hsq0 : ‖K.starProjection x‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖K.starProjection x‖, sq_nonneg ‖L.starProjection x‖]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
  have hL0 : L.starProjection x = 0 := by
    have hsq0 : ‖L.starProjection x‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖K.starProjection x‖, sq_nonneg ‖L.starProjection x‖]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
  have hxK : x ∈ Kᗮ := by
    rw [← Submodule.ker_starProjection]
    exact LinearMap.mem_ker.2 hK0
  have hxL : x ∈ Lᗮ := by
    rw [← Submodule.ker_starProjection]
    exact LinearMap.mem_ker.2 hL0
  have hmem : x ∈ Kᗮ ⊓ Lᗮ := ⟨hxK, hxL⟩
  rwa [orthogonal_inf_orthogonal_eq_bot K L hKL.codisjoint.eq_top, Submodule.mem_bot] at hmem

/-- For closed complementary subspaces $K, L$, the operator $2 - (P + Q)$ is strictly positive. -/
theorem isStrictlyPositive_two_sub_add_starProjection (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsStrictlyPositive ((2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection)) := by
  have heq : (2 : ℝ) • (1 : V →L[ℝ] V) - (K.starProjection + L.starProjection) =
      Kᗮ.starProjection + Lᗮ.starProjection := by
    rw [Submodule.starProjection_orthogonal', Submodule.starProjection_orthogonal', two_smul]
    abel
  rw [heq]
  exact isStrictlyPositive_add_starProjection Kᗮ Lᗮ (isCompl_orthogonal K L hKL)

/-- Factorization $T = (P + Q)^{1/2} (2 - (P + Q))^{1/2}$ for any pair of orthogonal projections
$P, Q$. -/
theorem opT_eq_sqrt_mul_sqrt {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) :
    opT P Q = CFC.sqrt (P + Q) * CFC.sqrt ((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q)) := by
  let A : V →L[ℝ] V := P + Q
  let B : V →L[ℝ] V := (2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q)
  have hA0 : 0 ≤ A := add_nonneg (isStarProjection_nonneg hP) (isStarProjection_nonneg hQ)
  have hB0 : 0 ≤ B := by
    have hBeq : B = (1 - P) + (1 - Q) := by
      simp only [B, two_smul]
      abel
    rw [hBeq]
    exact add_nonneg (isStarProjection_nonneg hP.one_sub) (isStarProjection_nonneg hQ.one_sub)
  have hAB_comm : Commute A B := by
    simp only [B]
    exact ((Commute.one_right A).smul_right 2).sub_right (Commute.refl A)
  have hsqrt_comm : Commute (CFC.sqrt A) (CFC.sqrt B) := by
    rw [CFC.sqrt_eq_real_sqrt A hA0, CFC.sqrt_eq_real_sqrt B hB0]
    have h1 : Commute (cfcₙ Real.sqrt A) B := hAB_comm.cfcₙ_real Real.sqrt
    exact (h1.symm.cfcₙ_real Real.sqrt).symm
  have hprod_nonneg : 0 ≤ CFC.sqrt A * CFC.sqrt B :=
    hsqrt_comm.mul_nonneg (CFC.sqrt_nonneg A) (CFC.sqrt_nonneg B)
  have hprod_sq : (CFC.sqrt A * CFC.sqrt B) ∘L (CFC.sqrt A * CFC.sqrt B) =
      (P - Q)† ∘L (P - Q) := by
    change (CFC.sqrt A * CFC.sqrt B) * (CFC.sqrt A * CFC.sqrt B) = (P - Q)† * (P - Q)
    calc
      (CFC.sqrt A * CFC.sqrt B) * (CFC.sqrt A * CFC.sqrt B)
        = CFC.sqrt A * (CFC.sqrt B * CFC.sqrt A) * CFC.sqrt B := by noncomm_ring
      _ = CFC.sqrt A * (CFC.sqrt A * CFC.sqrt B) * CFC.sqrt B := by rw [hsqrt_comm.symm.eq]
      _ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt B * CFC.sqrt B) := by noncomm_ring
      _ = A * B := by rw [CFC.sqrt_mul_sqrt_self A hA0, CFC.sqrt_mul_sqrt_self B hB0]
      _ = P + Q - P * Q - Q * P := by
        simp only [A, B, two_smul]
        calc
          (P + Q) * (1 + 1 - (P + Q))
            = 2 • P + 2 • Q - P * P - P * Q - Q * P - Q * Q := by noncomm_ring
          _ = P + Q - P * Q - Q * P := by
            rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
            noncomm_ring
      _ = (P - Q)† * (P - Q) := by
        have hsub : (P - Q)† = P - Q := hP.isSelfAdjoint.sub hQ.isSelfAdjoint
        rw [hsub]
        calc
          P + Q - P * Q - Q * P = P * P - P * Q - Q * P + Q * Q := by
            rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
            noncomm_ring
          _ = (P - Q) * (P - Q) := by noncomm_ring
  rw [opT_def]
  exact (eq_modulus_iff.2 ⟨nonneg_iff_isPositive.1 hprod_nonneg, hprod_sq⟩).symm

/-- For closed complementary subspaces $K, L$, the operator $T = |P - Q|$ is strictly positive. -/
theorem isStrictlyPositive_opT (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsStrictlyPositive (opT K.starProjection L.starProjection) := by
  rw [opT_def]
  exact (K.starProjection - L.starProjection).isStrictlyPositive_modulus_of_isInvertible
    (ContinuousLinearMap.isInvertible_iff_isUnit.mpr (isUnit_sub_starProjection K L hKL))

/-- For closed complementary subspaces $K, L$, the operator $T = |P - Q|$ is invertible. -/
theorem isUnit_opT_of_isCompl (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    IsUnit (opT K.starProjection L.starProjection) :=
  (isStrictlyPositive_opT K L hKL).isUnit

/-- For closed complementary subspaces $K, L$, the polar factor $J$ satisfies $J^2 = 1$. -/
@[simp]
theorem opJ_sq_eq_one (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    opJ K.starProjection L.starProjection ^ 2 = 1 := by
  let P := K.starProjection
  let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  have hinj : Function.Injective (P - Q) :=
    injective_of_isUnit (isUnit_sub_starProjection K L hKL)
  have hker : (P - Q).kerᗮ = ⊤ := by
    rw [LinearMap.ker_eq_bot.2 hinj, Submodule.bot_orthogonal_eq_top]
  rw [sq, show opJ P Q * opJ P Q = (opJ P Q)† ∘L opJ P Q by
      rw [adjoint_opJ hP.isSelfAdjoint hQ.isSelfAdjoint]; rfl,
    opJ_def, adjoint_polarFactor_comp_polarFactor]
  exact (starProjection_congr' hker).trans Submodule.starProjection_top'

/-- Involution identity $J J = 1$ for closed complementary subspaces $K$ and $L$. -/
theorem opJ_mul_opJ_eq_one (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    opJ K.starProjection L.starProjection * opJ K.starProjection L.starProjection = 1 := by
  rw [← sq]
  exact opJ_sq_eq_one K L hKL

@[simp]
theorem opJ_apply_opJ_apply (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) (x : V) :
    opJ K.starProjection L.starProjection (opJ K.starProjection L.starProjection x) = x :=
  congr($(opJ_mul_opJ_eq_one K L hKL) x)

/-- Bundled linear isometric equivalence $J : V \simeq_{\ell_i} V$ when $K$ and $L$ are closed
complementary subspaces. -/
def opJLinearIsometryEquiv (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) : V ≃ₗᵢ[ℝ] V where
  toLinearMap := (opJ K.starProjection L.starProjection).toLinearMap
  invFun := opJ K.starProjection L.starProjection
  left_inv := opJ_apply_opJ_apply K L hKL
  right_inv := opJ_apply_opJ_apply K L hKL
  norm_map' x := by
    have h : ‖opJ K.starProjection L.starProjection x‖ = ‖x‖ := by
      rw [opJ_def]
      exact (K.starProjection - L.starProjection).norm_polarFactor_apply_of_injective
        (injective_of_isUnit (isUnit_sub_starProjection K L hKL)) x
    exact h

@[simp]
theorem opJLinearIsometryEquiv_apply (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) (x : V) :
    opJLinearIsometryEquiv K L hKL x = opJ K.starProjection L.starProjection x := by rfl

/-- When $K$ and $L$ are closed complementary subspaces, the polar factor $J$ is an isometry. -/
theorem isometry_opJ (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    Isometry (opJ K.starProjection L.starProjection) :=
  (opJLinearIsometryEquiv K L hKL).isometry

/-- The positive operator $T$ commutes with $P$ for any pair of orthogonal projections $P, Q$. -/
theorem commute_opT_left {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : Commute (opT P Q) P := by
  rw [opT_def]
  refine (commute_modulus_of_commute ?_).symm
  have hsub : (P - Q)† = P - Q := hP.isSelfAdjoint.sub hQ.isSelfAdjoint
  change P * ((P - Q)† * (P - Q)) = ((P - Q)† * (P - Q)) * P
  rw [hsub, ← sq, ← opT_sq_eq_sub_sq hP.isSelfAdjoint hQ.isSelfAdjoint, opT_sq hP hQ]
  calc
    P * (P + Q - P * Q - Q * P)
      = P * P + P * Q - (P * P) * Q - P * Q * P := by noncomm_ring
    _ = P - P * Q * P := by rw [hP.isIdempotentElem.eq]; noncomm_ring
    _ = P * P + Q * P - P * Q * P - Q * (P * P) := by rw [hP.isIdempotentElem.eq]; noncomm_ring
    _ = (P + Q - P * Q - Q * P) * P := by noncomm_ring

/-- The positive operator $T$ commutes with $Q$ for any pair of orthogonal projections $P, Q$. -/
theorem commute_opT_right {P Q : V →L[ℝ] V} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : Commute (opT P Q) Q := by
  rw [opT_def]
  refine (commute_modulus_of_commute ?_).symm
  have hsub : (P - Q)† = P - Q := hP.isSelfAdjoint.sub hQ.isSelfAdjoint
  change Q * ((P - Q)† * (P - Q)) = ((P - Q)† * (P - Q)) * Q
  rw [hsub, ← sq, ← opT_sq_eq_sub_sq hP.isSelfAdjoint hQ.isSelfAdjoint, opT_sq hP hQ]
  calc
    Q * (P + Q - P * Q - Q * P)
      = Q * P + Q * Q - Q * P * Q - (Q * Q) * P := by noncomm_ring
    _ = Q - Q * P * Q := by rw [hQ.isIdempotentElem.eq]; noncomm_ring
    _ = P * Q + Q * Q - P * (Q * Q) - Q * P * Q := by rw [hQ.isIdempotentElem.eq]; noncomm_ring
    _ = (P + Q - P * Q - Q * P) * Q := by noncomm_ring

/-- Intertwining relation $J P = (1 - Q) J$ for closed complementary subspaces $K, L$. -/
theorem opJ_mul_starProjection_left (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    opJ K.starProjection L.starProjection * K.starProjection =
      (1 - L.starProjection) * opJ K.starProjection L.starProjection := by
  let P := K.starProjection
  let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  have h1 : opT P Q * (opJ P Q * P) = P - Q * P := by
    calc
      opT P Q * (opJ P Q * P) = (opT P Q * opJ P Q) * P := (mul_assoc _ _ _).symm
      _ = (P - Q) * P := by rw [opT_mul_opJ hP.isSelfAdjoint hQ.isSelfAdjoint]
      _ = P * P - Q * P := sub_mul P Q P
      _ = P - Q * P := by rw [hP.isIdempotentElem.eq]
  have h2 : opT P Q * ((1 - Q) * opJ P Q) = P - Q * P := by
    have hT1Q : opT P Q * (1 - Q) = (1 - Q) * opT P Q := by
      rw [mul_sub, mul_one, sub_mul, one_mul, (commute_opT_right hP hQ).eq]
    calc
      opT P Q * ((1 - Q) * opJ P Q) = (opT P Q * (1 - Q)) * opJ P Q := (mul_assoc _ _ _).symm
      _ = (1 - Q) * (opT P Q * opJ P Q) := by rw [hT1Q, mul_assoc]
      _ = (1 - Q) * (P - Q) := by rw [opT_mul_opJ hP.isSelfAdjoint hQ.isSelfAdjoint]
      _ = P - Q - Q * P + Q * Q := by noncomm_ring
      _ = P - Q * P := by rw [hQ.isIdempotentElem.eq]; noncomm_ring
  exact (isUnit_opT_of_isCompl K L hKL).mul_left_cancel (h1.trans h2.symm)

/-- Intertwining relation $J Q = (1 - P) J$ for closed complementary subspaces $K, L$. -/
theorem opJ_mul_starProjection_right (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    opJ K.starProjection L.starProjection * L.starProjection =
      (1 - K.starProjection) * opJ K.starProjection L.starProjection := by
  let P := K.starProjection
  let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  have hJsa : star (opJ P Q) = opJ P Q := isSelfAdjoint_opJ hP.isSelfAdjoint hQ.isSelfAdjoint
  have hPJ : P * opJ P Q = opJ P Q * (1 - Q) := by
    have hadj : star (opJ P Q * P) = star ((1 - Q) * opJ P Q) :=
      congrArg star (opJ_mul_starProjection_left K L hKL)
    simpa only [star_mul, star_sub, star_one, hP.isSelfAdjoint.star_eq,
      hQ.isSelfAdjoint.star_eq, hJsa] using hadj
  calc
    opJ P Q * Q = opJ P Q - opJ P Q * (1 - Q) := by noncomm_ring
    _ = opJ P Q - P * opJ P Q := by rw [hPJ]
    _ = (1 - P) * opJ P Q := by noncomm_ring

/-- Combined statement of all five parts of Rieffel--van Daele's projection proposition for closed
complementary subspaces $K, L$. -/
theorem subspacePair_props (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    let P := K.starProjection
    let Q := L.starProjection
    (IsStrictlyPositive (P + Q) ∧ IsStrictlyPositive ((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q))) ∧
      (opT P Q = CFC.sqrt (P + Q) * CFC.sqrt ((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q)) ∧
        IsStrictlyPositive (opT P Q)) ∧
      (_root_.IsSelfAdjoint (opJ P Q) ∧ Isometry (opJ P Q) ∧
        Function.Bijective (opJ P Q) ∧ opJ P Q ^ 2 = 1) ∧
      (Commute (opT P Q) P ∧ Commute (opT P Q) Q ∧ Commute (opT P Q) (opJ P Q)) ∧
      (opJ P Q * P = (1 - Q) * opJ P Q ∧ opJ P Q * Q = (1 - P) * opJ P Q) := by
  have hP : IsStarProjection K.starProjection := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection L.starProjection := isStarProjection_starProjection (E := V) (U := L)
  exact ⟨⟨isStrictlyPositive_add_starProjection K L hKL,
      isStrictlyPositive_two_sub_add_starProjection K L hKL⟩,
    ⟨opT_eq_sqrt_mul_sqrt hP hQ, isStrictlyPositive_opT K L hKL⟩,
    ⟨isSelfAdjoint_opJ hP.isSelfAdjoint hQ.isSelfAdjoint, isometry_opJ K L hKL,
      (opJLinearIsometryEquiv K L hKL).bijective, opJ_sq_eq_one K L hKL⟩,
    ⟨commute_opT_left hP hQ, commute_opT_right hP hQ,
      (commute_opJ_opT hP.isSelfAdjoint hQ.isSelfAdjoint).symm⟩,
    ⟨opJ_mul_starProjection_left K L hKL, opJ_mul_starProjection_right K L hKL⟩⟩

/-- Image identity $J K = L^\perp$ for closed complementary subspaces $K, L$. -/
theorem map_opJ_left (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    K.map (opJ K.starProjection L.starProjection).toLinearMap = Lᗮ := by
  let J := opJ K.starProjection L.starProjection
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hPy : K.starProjection y = y := Submodule.starProjection_eq_self_iff.2 hy
    have h1 : J (K.starProjection y) = (1 - L.starProjection) (J y) :=
      congr($(opJ_mul_starProjection_left K L hKL) y)
    rw [hPy, ← Submodule.starProjection_orthogonal'] at h1
    change J y ∈ Lᗮ
    rw [h1]
    exact Submodule.starProjection_apply_mem Lᗮ (J y)
  · intro hw
    refine ⟨J w, ?_, opJ_apply_opJ_apply K L hKL w⟩
    have hQw : (1 - L.starProjection) w = w := by
      rw [← Submodule.starProjection_orthogonal']
      exact Submodule.starProjection_eq_self_iff.2 hw
    have h1 : J (K.starProjection (J w)) = (1 - L.starProjection) (J (J w)) :=
      congr($(opJ_mul_starProjection_left K L hKL) (J w))
    rw [opJ_apply_opJ_apply K L hKL, hQw] at h1
    have h2 : J (J (K.starProjection (J w))) = J w := congrArg J h1
    rw [opJ_apply_opJ_apply K L hKL] at h2
    exact Submodule.starProjection_eq_self_iff.1 h2

/-- Image identity $J L = K^\perp$ for closed complementary subspaces $K, L$. -/
theorem map_opJ_right (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    L.map (opJ K.starProjection L.starProjection).toLinearMap = Kᗮ := by
  let J := opJ K.starProjection L.starProjection
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hQz : L.starProjection z = z := Submodule.starProjection_eq_self_iff.2 hz
    have h1 : J (L.starProjection z) = (1 - K.starProjection) (J z) :=
      congr($(opJ_mul_starProjection_right K L hKL) z)
    rw [hQz, ← Submodule.starProjection_orthogonal'] at h1
    change J z ∈ Kᗮ
    rw [h1]
    exact Submodule.starProjection_apply_mem Kᗮ (J z)
  · intro hw
    refine ⟨J w, ?_, opJ_apply_opJ_apply K L hKL w⟩
    have hPw : (1 - K.starProjection) w = w := by
      rw [← Submodule.starProjection_orthogonal']
      exact Submodule.starProjection_eq_self_iff.2 hw
    have h1 : J (L.starProjection (J w)) = (1 - K.starProjection) (J (J w)) :=
      congr($(opJ_mul_starProjection_right K L hKL) (J w))
    rw [opJ_apply_opJ_apply K L hKL, hPw] at h1
    have h2 : J (J (L.starProjection (J w))) = J w := congrArg J h1
    rw [opJ_apply_opJ_apply K L hKL] at h2
    exact Submodule.starProjection_eq_self_iff.1 h2

/-- For $y \in K$, $\langle J y, y \rangle \ge 0$ (in fact $\langle J y, y \rangle =
\langle T y, y \rangle$). -/
theorem inner_opJ_self_nonneg_of_mem_left (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {y : V} (hy : y ∈ K) :
    0 ≤ ⟪opJ K.starProjection L.starProjection y, y⟫_ℝ := by
  let P := K.starProjection
  let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  have hPy : P y = y := Submodule.starProjection_eq_self_iff.2 hy
  have hPJP : P * opJ P Q * P = P * opT P Q := by
    calc
      P * opJ P Q * P = P * (opJ P Q * P) := mul_assoc _ _ _
      _ = P * ((1 - Q) * opJ P Q) := by rw [opJ_mul_starProjection_left K L hKL]
      _ = (P - P * Q) * opJ P Q := by noncomm_ring
      _ = (P * P - P * Q) * opJ P Q := by rw [hP.isIdempotentElem.eq]
      _ = P * (P - Q) * opJ P Q := by noncomm_ring
      _ = P * ((opJ P Q * opT P Q) * opJ P Q) := by rw [opJ_mul_opT, mul_assoc]
      _ = P * (opT P Q * (opJ P Q * opJ P Q)) := by
        rw [(commute_opJ_opT hP.isSelfAdjoint hQ.isSelfAdjoint).eq, mul_assoc]
      _ = P * opT P Q := by rw [opJ_mul_opJ_eq_one K L hKL, mul_one]
  have hPs : P† = P := hP.isSelfAdjoint
  have hinner : ⟪opJ P Q y, y⟫_ℝ = ⟪opT P Q y, y⟫_ℝ := by
    calc
      ⟪opJ P Q y, y⟫_ℝ = ⟪opJ P Q (P y), P y⟫_ℝ := by rw [hPy]
      _ = ⟪(P†) (opJ P Q (P y)), y⟫_ℝ := by rw [adjoint_inner_left]
      _ = ⟪(P * opJ P Q * P) y, y⟫_ℝ := by rw [hPs]; rfl
      _ = ⟪(P * opT P Q) y, y⟫_ℝ := by rw [hPJP]
      _ = ⟪(P†) (opT P Q y), y⟫_ℝ := by rw [hPs]; rfl
      _ = ⟪opT P Q y, P y⟫_ℝ := by rw [adjoint_inner_left]
      _ = ⟪opT P Q y, y⟫_ℝ := by rw [hPy]
  rw [hinner]
  have hTpos : 0 ≤ (opT P Q).reApplyInnerSelf y := (isPositive_opT P Q).2 y
  simpa [reApplyInnerSelf_apply] using hTpos

/-- For $z \in L$, $\langle J z, z \rangle \le 0$ (in fact $\langle J z, z \rangle =
-\langle T z, z \rangle$). -/
theorem inner_opJ_self_nonpos_of_mem_right (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {z : V} (hz : z ∈ L) :
    ⟪opJ K.starProjection L.starProjection z, z⟫_ℝ ≤ 0 := by
  let P := K.starProjection
  let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  have hQz : Q z = z := Submodule.starProjection_eq_self_iff.2 hz
  have hQJQ : Q * opJ P Q * Q = -(Q * opT P Q) := by
    calc
      Q * opJ P Q * Q = Q * (opJ P Q * Q) := mul_assoc _ _ _
      _ = Q * ((1 - P) * opJ P Q) := by rw [opJ_mul_starProjection_right K L hKL]
      _ = (Q - Q * P) * opJ P Q := by noncomm_ring
      _ = (Q * Q - Q * P) * opJ P Q := by rw [hQ.isIdempotentElem.eq]
      _ = -(Q * (P - Q) * opJ P Q) := by noncomm_ring
      _ = -(Q * ((opJ P Q * opT P Q) * opJ P Q)) := by rw [opJ_mul_opT, mul_assoc]
      _ = -(Q * (opT P Q * (opJ P Q * opJ P Q))) := by
        rw [(commute_opJ_opT hP.isSelfAdjoint hQ.isSelfAdjoint).eq, mul_assoc]
      _ = -(Q * opT P Q) := by rw [opJ_mul_opJ_eq_one K L hKL, mul_one]
  have hQs : Q† = Q := hQ.isSelfAdjoint
  have hinner : ⟪opJ P Q z, z⟫_ℝ = -⟪opT P Q z, z⟫_ℝ := by
    calc
      ⟪opJ P Q z, z⟫_ℝ = ⟪opJ P Q (Q z), Q z⟫_ℝ := by rw [hQz]
      _ = ⟪(Q†) (opJ P Q (Q z)), z⟫_ℝ := by rw [adjoint_inner_left]
      _ = ⟪(Q * opJ P Q * Q) z, z⟫_ℝ := by rw [hQs]; rfl
      _ = ⟪-(Q * opT P Q) z, z⟫_ℝ := by rw [hQJQ, neg_apply]
      _ = -⟪(Q†) (opT P Q z), z⟫_ℝ := by rw [inner_neg_left, hQs]; rfl
      _ = -⟪opT P Q z, Q z⟫_ℝ := by rw [adjoint_inner_left]
      _ = -⟪opT P Q z, z⟫_ℝ := by rw [hQz]
  rw [hinner, neg_nonpos]
  have hTpos : 0 ≤ (opT P Q).reApplyInnerSelf z := (isPositive_opT P Q).2 z
  simpa [reApplyInnerSelf_apply] using hTpos

/-- Orthogonality $\langle J y, z \rangle = 0$ and $\langle J z, y \rangle = 0$ for $y \in K$ and
$z \in L$. -/
theorem inner_opJ_eq_zero_of_mem (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) {y z : V} (hy : y ∈ K) (hz : z ∈ L) :
    ⟪opJ K.starProjection L.starProjection y, z⟫_ℝ = 0 ∧
      ⟪opJ K.starProjection L.starProjection z, y⟫_ℝ = 0 := by
  have hJy : opJ K.starProjection L.starProjection y ∈ Lᗮ := by
    rw [← map_opJ_left K L hKL]
    exact Submodule.mem_map_of_mem hy
  have hJz : opJ K.starProjection L.starProjection z ∈ Kᗮ := by
    rw [← map_opJ_right K L hKL]
    exact Submodule.mem_map_of_mem hz
  exact ⟨(L.mem_orthogonal' _).1 hJy z hz, (K.mem_orthogonal' _).1 hJz y hy⟩

private lemma proj_intertwine_of_map_eq {U : V →L[ℝ] V} {A B : Submodule ℝ V}
    [A.HasOrthogonalProjection] [B.HasOrthogonalProjection]
    (hUsa : _root_.IsSelfAdjoint U) (hUsq : U * U = 1) (hmap : A.map U.toLinearMap = B) :
    U * A.starProjection = B.starProjection * U := by
  have hPA : IsStarProjection A.starProjection := isStarProjection_starProjection (E := V) (U := A)
  let M : V →L[ℝ] V := U * A.starProjection * U
  have hM_idem : M * M = M := by
    calc
      (U * A.starProjection * U) * (U * A.starProjection * U)
        = U * A.starProjection * (U * U) * A.starProjection * U := by noncomm_ring
      _ = U * A.starProjection * 1 * A.starProjection * U := by rw [hUsq]
      _ = U * (A.starProjection * A.starProjection) * U := by noncomm_ring
      _ = U * A.starProjection * U := by rw [hPA.isIdempotentElem.eq]
  have hM_sa : M† = M := by
    change star (U * A.starProjection * U) = U * A.starProjection * U
    simp only [star_mul, hUsa.star_eq, hPA.isSelfAdjoint.star_eq, mul_assoc]
  have hran : M.range = B := by
    ext x
    simp only [LinearMap.mem_range, coe_coe]
    constructor
    · rintro ⟨v, rfl⟩
      rw [← hmap]
      exact Submodule.mem_map_of_mem (Submodule.starProjection_apply_mem A (U v))
    · intro hx
      rw [← hmap] at hx
      rcases Submodule.mem_map.1 hx with ⟨a, ha, rfl⟩
      refine ⟨U a, ?_⟩
      have hU2 : U (U a) = a := congr($(hUsq) a)
      change U (A.starProjection (U (U a))) = U a
      rw [hU2, Submodule.starProjection_eq_self_iff.2 ha]
  have heq : M = B.starProjection := by
    ext x
    have hxB : M x ∈ B := by
      rw [← hran]
      exact ⟨x, rfl⟩
    have hxOrth : x - M x ∈ Bᗮ := by
      rw [B.mem_orthogonal]
      intro b hb
      rw [← hran] at hb
      rcases hb with ⟨w, rfl⟩
      have hidem : M (M w) = M w := congr($(hM_idem) w)
      calc
        ⟪M w, x - M x⟫_ℝ = ⟪M w, x⟫_ℝ - ⟪M w, M x⟫_ℝ := inner_sub_right _ _ _
        _ = ⟪M w, x⟫_ℝ - ⟪(M†) (M w), x⟫_ℝ := by rw [adjoint_inner_left]
        _ = 0 := by rw [hM_sa, hidem, sub_self]
    have hxOrth0 : B.starProjection (x - M x) = 0 :=
      LinearMap.mem_ker.1 (Submodule.ker_starProjection B ▸ hxOrth)
    have hdecomp : x = M x + (x - M x) := (add_sub_cancel _ _).symm
    conv_rhs => rw [hdecomp]
    rw [map_add, Submodule.starProjection_eq_self_iff.2 hxB, hxOrth0, add_zero]
  calc
    U * A.starProjection = M * U := by
      simp only [M]
      rw [mul_assoc (U * A.starProjection), hUsq, mul_one]
    _ = B.starProjection * U := by rw [heq]

/-- Rieffel and van Daele's uniqueness characterization: $J$ is the unique self-adjoint
orthogonal operator ($U^\dagger = U$ and $U^2 = 1$) on $V$ mapping $K$ onto $L^\perp$ and $L$
onto $K^\perp$ with $\langle U y, y \rangle \ge 0$ for $y \in K$, $\langle U z, z \rangle \le 0$
for $z \in L$, and $\langle U y, z \rangle = \langle U z, y \rangle = 0$. -/
theorem existsUnique_opJ_characterization (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    ∃! U : V →L[ℝ] V,
      _root_.IsSelfAdjoint U ∧ U * U = 1 ∧
      (K.map U.toLinearMap = Lᗮ ∧ L.map U.toLinearMap = Kᗮ) ∧
      (∀ y ∈ K, ∀ z ∈ L,
        0 ≤ ⟪U y, y⟫_ℝ ∧ ⟪U z, z⟫_ℝ ≤ 0 ∧ ⟪U y, z⟫_ℝ = 0 ∧ ⟪U z, y⟫_ℝ = 0) := by
  let P := K.starProjection
  let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  refine ⟨opJ P Q, ⟨isSelfAdjoint_opJ hP.isSelfAdjoint hQ.isSelfAdjoint,
    opJ_mul_opJ_eq_one K L hKL, ⟨map_opJ_left K L hKL, map_opJ_right K L hKL⟩,
    fun y hy z hz ↦ ⟨inner_opJ_self_nonneg_of_mem_left K L hKL hy,
      inner_opJ_self_nonpos_of_mem_right K L hKL hz,
      (inner_opJ_eq_zero_of_mem K L hKL hy hz).1,
      (inner_opJ_eq_zero_of_mem K L hKL hy hz).2⟩⟩, ?_⟩
  rintro U ⟨hUsa, hUsq, ⟨hUK, hUL⟩, hUsign⟩
  have hUP : U * P = (1 - Q) * U := by
    rw [← Submodule.starProjection_orthogonal']
    exact proj_intertwine_of_map_eq hUsa hUsq hUK
  have hUQ : U * Q = (1 - P) * U := by
    rw [← Submodule.starProjection_orthogonal']
    exact proj_intertwine_of_map_eq hUsa hUsq hUL
  have hUadj : U† = U := hUsa
  let R : V →L[ℝ] V := U * (P - Q)
  have hPU : P * U = U * (1 - Q) := by
    have hadj := congrArg star hUP
    simpa only [star_mul, star_sub, star_one, hP.isSelfAdjoint.star_eq,
      hQ.isSelfAdjoint.star_eq, hUsa.star_eq] using hadj
  have hQU : Q * U = U * (1 - P) := by
    have hadj := congrArg star hUQ
    simpa only [star_mul, star_sub, star_one, hP.isSelfAdjoint.star_eq,
      hQ.isSelfAdjoint.star_eq, hUsa.star_eq] using hadj
  have hRsa : star R = R := by
    calc
      star R = star (P - Q) * star U := star_mul U (P - Q)
      _ = (P - Q) * U := by rw [(hP.isSelfAdjoint.sub hQ.isSelfAdjoint).star_eq, hUsa.star_eq]
      _ = P * U - Q * U := sub_mul P Q U
      _ = U * (1 - Q) - U * (1 - P) := by rw [hPU, hQU]
      _ = U * (P - Q) := by noncomm_ring
  let S := reflAux K L hKL
  have hUS_sa : star (U * S) = U * S := by
    change (U * S)† = U * S
    ext x
    apply ext_inner_right ℝ
    intro x'
    let y := obliqueProj K L hKL x
    let z := x - obliqueProj K L hKL x
    let y' := obliqueProj K L hKL x'
    let z' := x' - obliqueProj K L hKL x'
    have hy : y ∈ K := obliqueProj_mem_left K L hKL x
    have hz : z ∈ L := sub_obliqueProj_mem_right K L hKL x
    have hy' : y' ∈ K := obliqueProj_mem_left K L hKL x'
    have hz' : z' ∈ L := sub_obliqueProj_mem_right K L hKL x'
    have hx : x = y + z := (add_sub_cancel _ _).symm
    have hx' : x' = y' + z' := (add_sub_cancel _ _).symm
    have hUy : U y ∈ Lᗮ := hUK ▸ Submodule.mem_map_of_mem hy
    have hUz : U z ∈ Kᗮ := hUL ▸ Submodule.mem_map_of_mem hz
    have hUy' : U y' ∈ Lᗮ := hUK ▸ Submodule.mem_map_of_mem hy'
    have hUz' : U z' ∈ Kᗮ := hUL ▸ Submodule.mem_map_of_mem hz'
    rw [adjoint_inner_left]
    change ⟪x, U (S x')⟫_ℝ = ⟪U (S x), x'⟫_ℝ
    rw [hx, hx', map_add S y z, map_add S y' z',
      reflAux_apply_mem_left K L hKL hy, reflAux_apply_mem_right K L hKL hz,
      reflAux_apply_mem_left K L hKL hy', reflAux_apply_mem_right K L hKL hz',
      map_add U, map_add U, map_neg U, map_neg U]
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      (L.mem_orthogonal' _).1 hUy z' hz', (K.mem_orthogonal' _).1 hUz y' hy',
      (L.mem_orthogonal _).1 hUy' z hz, (K.mem_orthogonal _).1 hUz' y hy]
    have hsym_y : ⟪y, U y'⟫_ℝ = ⟪U y, y'⟫_ℝ := by rw [← adjoint_inner_left, hUadj]
    have hsym_z : ⟪z, U z'⟫_ℝ = ⟪U z, z'⟫_ℝ := by rw [← adjoint_inner_left, hUadj]
    linarith
  have hUS_nonneg : 0 ≤ U * S := by
    rw [nonneg_iff_isPositive]
    refine ⟨isSelfAdjoint_iff_isSymmetric.1 hUS_sa, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply]
    let y := obliqueProj K L hKL x
    let z := x - obliqueProj K L hKL x
    have hy : y ∈ K := obliqueProj_mem_left K L hKL x
    have hz : z ∈ L := sub_obliqueProj_mem_right K L hKL x
    have hx : x = y + z := (add_sub_cancel _ _).symm
    have hsign := hUsign y hy z hz
    change 0 ≤ ⟪U (S x), x⟫_ℝ
    rw [hx, map_add S y z, reflAux_apply_mem_left K L hKL hy,
      reflAux_apply_mem_right K L hKL hz, map_add U, map_neg U]
    simp only [inner_add_left, inner_add_right, inner_neg_left, hsign.2.2.1, hsign.2.2.2]
    linarith [hsign.1, hsign.2.1]
  have hR_eq : R = (P + Q) * (U * S) := by
    have hPS : (P - Q) * S = (2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q) :=
      sub_starProjection_mul_reflAux K L hKL
    have h2PQ : (P - Q) = ((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q)) * S := by
      calc
        P - Q = (P - Q) * (S * S) := by rw [reflAux_sq K L hKL, mul_one]
        _ = ((P - Q) * S) * S := (mul_assoc _ _ _).symm
        _ = ((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q)) * S := by rw [hPS]
    have hU2 : U * ((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q)) = (P + Q) * U := by
      rw [two_smul]
      calc
        U * (1 + 1 - (P + Q)) = 2 • U - U * P - U * Q := by noncomm_ring
        _ = 2 • U - (1 - Q) * U - (1 - P) * U := by rw [hUP, hUQ]
        _ = (P + Q) * U := by noncomm_ring
    calc
      R = U * (((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q)) * S) := by rw [← h2PQ]
      _ = (U * ((2 : ℝ) • (1 : V →L[ℝ] V) - (P + Q))) * S := (mul_assoc _ _ _).symm
      _ = ((P + Q) * U) * S := by rw [hU2]
      _ = (P + Q) * (U * S) := mul_assoc _ _ _
  have hcomm_R : Commute (P + Q) (U * S) := by
    change (P + Q) * (U * S) = (U * S) * (P + Q)
    rw [← hR_eq]
    calc
      R = star R := hRsa.symm
      _ = star ((P + Q) * (U * S)) := by rw [hR_eq]
      _ = star (U * S) * star (P + Q) := star_mul (P + Q) (U * S)
      _ = (U * S) * (P + Q) := by
        rw [hUS_sa, (hP.isSelfAdjoint.add hQ.isSelfAdjoint).star_eq]
  have hR_nonneg : 0 ≤ R := by
    rw [hR_eq]
    exact hcomm_R.mul_nonneg (add_nonneg (starProjection_nonneg K) (starProjection_nonneg L))
      hUS_nonneg
  have hR_sq : R ∘L R = (P - Q)† ∘L (P - Q) := by
    change R * R = star (P - Q) * (P - Q)
    calc
      R * R = star R * R := by rw [hRsa]
      _ = (star (P - Q) * star U) * (U * (P - Q)) := by rw [star_mul U (P - Q)]
      _ = star (P - Q) * (U * U) * (P - Q) := by rw [hUsa.star_eq]; noncomm_ring
      _ = star (P - Q) * (P - Q) := by rw [hUsq, mul_one]
  have hR_eq_T : R = opT P Q := by
    rw [opT_def]
    exact eq_modulus_iff.2 ⟨nonneg_iff_isPositive.1 hR_nonneg, hR_sq⟩
  have hU_mul : U * (P - Q) = opJ P Q * (P - Q) := by
    calc
      U * (P - Q) = opT P Q := hR_eq_T
      _ = (opJ P Q * opJ P Q) * opT P Q := by rw [opJ_mul_opJ_eq_one K L hKL, one_mul]
      _ = opJ P Q * (opJ P Q * opT P Q) := mul_assoc _ _ _
      _ = opJ P Q * (P - Q) := by rw [opJ_mul_opT]
  exact (isUnit_sub_starProjection K L hKL).mul_right_cancel hU_mul

/-- Rieffel and van Daele's uniqueness characterization stated directly in terms of self-adjoint
orthogonal (bijective isometric) operators (`kms24v5.tex`, Section 2.5, lines 471, 528--529). -/
theorem existsUnique_opJ_characterization_orthogonal (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    ∃! U : V →L[ℝ] V,
      _root_.IsSelfAdjoint U ∧ Isometry U ∧ Function.Bijective U ∧
      (K.map U.toLinearMap = Lᗮ ∧ L.map U.toLinearMap = Kᗮ) ∧
      (∀ y ∈ K, ∀ z ∈ L,
        0 ≤ ⟪U y, y⟫_ℝ ∧ ⟪U z, z⟫_ℝ ≤ 0 ∧ ⟪U y, z⟫_ℝ = 0 ∧ ⟪U z, y⟫_ℝ = 0) := by
  let P := K.starProjection
  let Q := L.starProjection
  have hP : IsStarProjection P := isStarProjection_starProjection (E := V) (U := K)
  have hQ : IsStarProjection Q := isStarProjection_starProjection (E := V) (U := L)
  refine ⟨opJ P Q, ⟨isSelfAdjoint_opJ hP.isSelfAdjoint hQ.isSelfAdjoint,
    isometry_opJ K L hKL, (opJLinearIsometryEquiv K L hKL).bijective,
    ⟨map_opJ_left K L hKL, map_opJ_right K L hKL⟩,
    fun y hy z hz ↦ ⟨inner_opJ_self_nonneg_of_mem_left K L hKL hy,
      inner_opJ_self_nonpos_of_mem_right K L hKL hz,
      (inner_opJ_eq_zero_of_mem K L hKL hy hz).1,
      (inner_opJ_eq_zero_of_mem K L hKL hy hz).2⟩⟩, ?_⟩
  rintro U ⟨hUsa, hUiso, _, hmaps, hsign⟩
  have hnorm : ∀ w : V, ‖U w‖ = ‖w‖ := fun w ↦ by
    simpa [dist_eq_norm] using hUiso.dist_eq w 0
  have hinner : ∀ x y : V, ⟪U x, U y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
    have h1 : ⟪U (x + y), U (x + y)⟫_ℝ = ⟪x + y, x + y⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm (x + y)]
    have h2 : ⟪U x, U x⟫_ℝ = ⟪x, x⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm x]
    have h3 : ⟪U y, U y⟫_ℝ = ⟪y, y⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm y]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (U x) (U y), h2, h3] at h1
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm x y] at h1
    linarith
  have hUsq : U * U = 1 := by
    ext x
    apply ext_inner_right ℝ
    intro y
    change ⟪U (U x), y⟫_ℝ = ⟪x, y⟫_ℝ
    rw [← adjoint_inner_right, show U† = U from hUsa, hinner x y]
  exact (existsUnique_opJ_characterization K L hKL).unique
    ⟨hUsa, hUsq, hmaps, hsign⟩
    ⟨isSelfAdjoint_opJ hP.isSelfAdjoint hQ.isSelfAdjoint,
      opJ_mul_opJ_eq_one K L hKL, ⟨map_opJ_left K L hKL, map_opJ_right K L hKL⟩,
      fun y hy z hz ↦ ⟨inner_opJ_self_nonneg_of_mem_left K L hKL hy,
        inner_opJ_self_nonpos_of_mem_right K L hKL hz,
        (inner_opJ_eq_zero_of_mem K L hKL hy hz).1,
        (inner_opJ_eq_zero_of_mem K L hKL hy hz).2⟩⟩

end ClosedComplementedPair

/-- Standing-hypothesis non-vacuity witness: there exists a complete real inner product space $V$
and two non-trivial closed complementary subspaces $K, L \subseteq V$ (`IsCompl K L`). -/
theorem exists_isCompl_nondegenerate :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V)
      (K L : Submodule ℝ V) (_ : K.HasOrthogonalProjection) (_ : L.HasOrthogonalProjection),
      IsCompl K L ∧ K ≠ ⊥ ∧ L ≠ ⊥ := by
  let V := EuclideanSpace ℝ (Fin 2)
  let e₀ : V := WithLp.toLp 2 fun | ⟨0, _⟩ => (1 : ℝ) | ⟨1, _⟩ => (0 : ℝ)
  let e₁ : V := WithLp.toLp 2 fun | ⟨0, _⟩ => (0 : ℝ) | ⟨1, _⟩ => (1 : ℝ)
  let K : Submodule ℝ V := Submodule.span ℝ {e₀}
  let L : Submodule ℝ V := Submodule.span ℝ {e₁}
  refine ⟨V, inferInstance, inferInstance, inferInstance, K, L,
    inferInstance, inferInstance, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.1 hx with ⟨hxK, hxL⟩
    rcases Submodule.mem_span_singleton.1 hxK with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.1 hxL with ⟨b, hb⟩
    have hb1 : (b • e₁) 1 = (a • e₀) 1 := congr($hb 1)
    have hb0 : b = 0 := by
      change b * e₁ 1 = a * e₀ 1 at hb1
      have he11 : e₁ 1 = 1 := rfl
      have he01 : e₀ 1 = 0 := rfl
      rw [he11, he01] at hb1
      linarith
    rw [hb0, zero_smul] at hb
    rw [← hb]
    exact Submodule.zero_mem ⊥
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hdecomp : x 0 • e₀ + x 1 • e₁ = x := by
      ext i
      fin_cases i
      · change x 0 * e₀ 0 + x 1 * e₁ 0 = x 0
        have he00 : e₀ 0 = 1 := rfl
        have he10 : e₁ 0 = 0 := rfl
        rw [he00, he10]
        ring
      · change x 0 * e₀ 1 + x 1 * e₁ 1 = x 1
        have he01 : e₀ 1 = 0 := rfl
        have he11 : e₁ 1 = 1 := rfl
        rw [he01, he11]
        ring
    exact hdecomp ▸ Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  · intro hK
    have he₀ : e₀ ≠ 0 := fun h ↦ by
      have h0 : e₀ 0 = (0 : V) 0 := congr($h 0)
      change (1 : ℝ) = 0 at h0
      norm_num at h0
    have hmem : e₀ ∈ (⊥ : Submodule ℝ V) := hK ▸ Submodule.subset_span rfl
    exact he₀ ((Submodule.mem_bot ℝ).1 hmem)
  · intro hL
    have he₁ : e₁ ≠ 0 := fun h ↦ by
      have h1 : e₁ 1 = (0 : V) 1 := congr($h 1)
      change (1 : ℝ) = 0 at h1
      norm_num at h1
    have hmem : e₁ ∈ (⊥ : Submodule ℝ V) := hL ▸ Submodule.subset_span rfl
    exact he₁ ((Submodule.mem_bot ℝ).1 hmem)

end Papers.arxiv_2501_04010
