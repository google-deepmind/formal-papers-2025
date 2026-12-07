module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran T. A. Nghia, Nghia V. Vo, Khoa V. H.
   Vu, "Nonsmooth Newton methods with effective subspaces for polyhedral regularization",
   arXiv:2511.16514, https://arxiv.org/abs/2511.16514. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.PolyhedralFunction
public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2511_16514.Defs

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Convex.Cone.DualFinite
import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Basic
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Primal Effective-Subspace Formula and Non-Degenerate Identification

Formalization of the primal effective-subspace formula and Remark 3.4 (Similarities) from
Tran T. A. Nghia, Nghia V. Vo, and Khoa V. H. Vu, *Nonsmooth Newton methods with effective
subspaces for polyhedral regularization* (`arXiv:2511.16514v3`):

1. **Primal-only effective subspace formula (Section 3, Eq. (3.10))**: characterization of
   `effectiveSubspace g z` bypassing `g*` via tangent cones, dual cones, and lineality subspaces
   of `cone(∂g(y) - z)` and `T_{∂g(y)}(z)`.
2. **Remark 3.4, Similarities (Section 3, Eqs. (3.31)–(3.33))**: primal and dual stratifications,
   eventual relative-interior inclusion `z_k ∈ ri ∂g(y_k)`, and stabilization
   `L_k = T_{y_k} M(y_k) = T_{xBar} M(xBar)` under `-∇f(xBar) ∈ ri ∂g(xBar)` and graph
   convergence `(y_k, z_k) → (xBar, -∇f(xBar))`.

See `VaryingSubspaceExample.lean` for Section 3, Example 3.5.

## Source correspondence

Read against `main.tex` (`arXiv:2511.16514v3`):

- Section 3, Eq. (3.10): `linealitySubspace`, `dualCone`, `isPolyhedralConvexFun_fenchelConjugate`,
  `effectiveSubspace_eq_primal_chain`, `effectiveSubspace_eq_orthogonal_lineality_primal`.
- Remark 3.4, Similarities (Eqs. (3.31)–(3.33)): `primalStratum`, `dualStratum`, `stratumImage`,
  `stratumImage_primalStratum`, `mem_intrinsicInterior_subdifferential_iff_conj`,
  `remark34_similarities`, `remark34_similarities_newtonSeq`.
-/

public section

namespace Papers.arxiv_2511_16514

open Filter Set Topology
open scoped InnerProductSpace NNReal BigOperators Pointwise

/-! ### 1. Primal-Only Effective Subspace Formula (Section 3, Eq. (3.10)) -/

section PrimalCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The lineality subspace `lin K := K ∩ (-K)` of a set `K : Set H`. -/
def linealitySubspace (K : Set H) : Set H := K ∩ (-K)

omit [InnerProductSpace ℝ H] in
/-- Definitional unfolding of `linealitySubspace`. -/
theorem linealitySubspace_def (K : Set H) : linealitySubspace K = K ∩ (-K) := by
  rw [linealitySubspace]

omit [InnerProductSpace ℝ H] in
/-- Membership characterization for `linealitySubspace`. -/
@[simp]
theorem mem_linealitySubspace_iff {K : Set H} {v : H} :
    v ∈ linealitySubspace K ↔ v ∈ K ∧ -v ∈ K := by
  rw [linealitySubspace, Set.mem_inter_iff, Set.mem_neg]

/-- The dual cone `K* := {v | ∀ d ∈ K, 0 ≤ ⟪v, d⟫_ℝ}` of a set `K : Set H`. -/
def dualCone (K : Set H) : Set H := {v : H | ∀ d ∈ K, 0 ≤ ⟪v, d⟫_ℝ}

/-- Definitional unfolding of `dualCone`. -/
theorem dualCone_def (K : Set H) : dualCone K = {v : H | ∀ d ∈ K, 0 ≤ ⟪v, d⟫_ℝ} := by rw [dualCone]

/-- Membership characterization for `dualCone`. -/
@[simp]
theorem mem_dualCone_iff {K : Set H} {v : H} :
    v ∈ dualCone K ↔ ∀ d ∈ K, 0 ≤ ⟪v, d⟫_ℝ := by rw [dualCone]; rfl

/-- `linealitySubspace` of a convex cone `K` (closed under `0`, `+`, `ℝ≥0`-smul) is a
`Submodule`. -/
def linealitySubmodule {K : Set H} (h0 : (0 : H) ∈ K)
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) : Submodule ℝ H where
  carrier := linealitySubspace K
  zero_mem' := ⟨h0, by simpa using h0⟩
  add_mem' hx hy := ⟨hadd _ hx.1 _ hy.1, by simpa [neg_add, add_comm] using hadd _ hy.2 _ hx.2⟩
  smul_mem' c x hx := by
    rcases le_total 0 c with hc | hc
    · exact ⟨hsmul c hc _ hx.1, by simpa [smul_neg] using hsmul c hc _ hx.2⟩
    · have hneg : 0 ≤ -c := neg_nonneg.mpr hc
      refine ⟨?_, ?_⟩
      · simpa [neg_smul, smul_neg] using hsmul (-c) hneg _ hx.2
      · simpa [neg_smul] using hsmul (-c) hneg _ hx.1

@[simp]
theorem mem_linealitySubmodule_iff {K : Set H} (h0 : (0 : H) ∈ K)
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) {v : H} :
    v ∈ linealitySubmodule h0 hadd hsmul ↔ v ∈ linealitySubspace K := Iff.rfl

private lemma mem_pointedCone_hull_sub_iff_of_convex {S : Set H} (hS : Convex ℝ S) {x₀ : H}
    (hx₀ : x₀ ∈ S) {v : H} :
    v ∈ (PointedCone.hull ℝ ((fun u ↦ u - x₀) '' S) : Set H) ↔
      ∃ t : ℝ, 0 ≤ t ∧ ∃ u ∈ S, v = t • (u - x₀) := by
  let K : PointedCone ℝ H :=
    { carrier := {w : H | ∃ t : ℝ, 0 ≤ t ∧ ∃ u ∈ S, w = t • (u - x₀)}
      zero_mem' := ⟨0, le_rfl, x₀, hx₀, by simp⟩
      add_mem' := by
        rintro _ _ ⟨t₁, ht₁, u₁, hu₁, rfl⟩ ⟨t₂, ht₂, u₂, hu₂, rfl⟩
        rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
        · exact ⟨t₂, ht₂, u₂, hu₂, by simp⟩
        rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
        · exact ⟨t₁, ht₁_pos.le, u₁, hu₁, by simp⟩
        have hsum_pos : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
        have hu : (t₁ / (t₁ + t₂)) • u₁ + (t₂ / (t₁ + t₂)) • u₂ ∈ S :=
          hS hu₁ hu₂ (div_nonneg ht₁_pos.le hsum_pos.le) (div_nonneg ht₂_pos.le hsum_pos.le)
            (by field_simp [hsum_pos.ne'])
        refine ⟨t₁ + t₂, hsum_pos.le, _, hu, ?_⟩
        have h1 : (t₁ + t₂) * (t₁ / (t₁ + t₂)) = t₁ := by field_simp [hsum_pos.ne']
        have h2 : (t₁ + t₂) * (t₂ / (t₁ + t₂)) = t₂ := by field_simp [hsum_pos.ne']
        calc t₁ • (u₁ - x₀) + t₂ • (u₂ - x₀)
            = t₁ • u₁ + t₂ • u₂ - (t₁ + t₂) • x₀ := by rw [smul_sub, smul_sub, add_smul]; abel
          _ = (t₁ + t₂) • ((t₁ / (t₁ + t₂)) • u₁ + (t₂ / (t₁ + t₂)) • u₂ - x₀) := by
              rw [smul_sub, smul_add, smul_smul, smul_smul, h1, h2]
      smul_mem' := by
        rintro c _ ⟨t, ht, u, hu, rfl⟩
        exact ⟨c.1 * t, mul_nonneg c.2 ht, u, hu, by simp [mul_smul]⟩ }
  change v ∈ PointedCone.hull ℝ ((fun u ↦ u - x₀) '' S) ↔ v ∈ K
  constructor
  · intro hv
    have hle : PointedCone.hull ℝ ((fun u ↦ u - x₀) '' S) ≤ K := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨1, zero_le_one, u, hu, (one_smul ℝ _).symm⟩
    exact hle hv
  · rintro ⟨t, ht, u, hu, rfl⟩
    exact PointedCone.smul_mem _ ht (PointedCone.subset_hull ⟨u, hu, rfl⟩)

private lemma posTangentConeAt_eq_pointedCone_hull_of_isConvexPolyhedron
    [FiniteDimensional ℝ H] {P : Set H} (hP : TauCeti.IsConvexPolyhedron P) {p : H}
    (hp : p ∈ P) :
    posTangentConeAt P p = (PointedCone.hull ℝ ((fun u ↦ u - p) '' P) : Set H) := by
  obtain ⟨m, a, b, rfl⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hP
  have hconv : Convex ℝ {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum i
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hx i) hc₁
    have h2 := mul_le_mul_of_nonneg_left (hy i) hc₂
    have hcb : c₁ * b i + c₂ * b i = b i := by
      calc c₁ * b i + c₂ * b i = (c₁ + c₂) * b i := (add_mul _ _ _).symm
        _ = b i := by rw [hsum, one_mul]
    linarith
  rw [VariationalAnalysis.posTangentConeAt_halfspaceInter a b hp]
  ext d
  rw [mem_pointedCone_hull_sub_iff_of_convex hconv hp]
  constructor
  · intro hd
    let J : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, p⟫_ℝ < b i
    let fJ : Fin m → ℝ := fun i ↦ (b i - ⟪a i, p⟫_ℝ) / (1 + |⟪a i, d⟫_ℝ|)
    let s : ℝ := if hJ : J.Nonempty then min 1 (J.inf' hJ fJ) else 1
    have hs_pos : 0 < s := by
      dsimp [s]; split_ifs with hJ
      · exact lt_min zero_lt_one ((Finset.lt_inf'_iff hJ).2 fun i hi ↦
          div_pos (sub_pos.2 (Finset.mem_filter.1 hi).2) (by positivity))
      · exact zero_lt_one
    have hps : p + s • d ∈ {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} := fun i ↦ by
      rcases (hp i).eq_or_lt with heq | hlt
      · rw [inner_add_right, inner_smul_right, heq]
        linarith [mul_nonpos_of_nonneg_of_nonpos hs_pos.le (hd i heq)]
      · have hiJ : i ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
        have hs_le : s ≤ fJ i := by
          dsimp [s]; split_ifs with hJ
          · exact (min_le_right _ _).trans (Finset.inf'_le fJ hiJ)
          · exact absurd ⟨i, hiJ⟩ hJ
        have h1 : s * (1 + |⟪a i, d⟫_ℝ|) ≤ b i - ⟪a i, p⟫_ℝ :=
          (le_div_iff₀ (by positivity)).1 hs_le
        have h2 : s * ⟪a i, d⟫_ℝ ≤ s * (1 + |⟪a i, d⟫_ℝ|) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hs_pos.le
        rw [inner_add_right, inner_smul_right]; linarith
    refine ⟨s⁻¹, inv_nonneg.2 hs_pos.le, p + s • d, hps, ?_⟩
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  · rintro ⟨t, ht, u, hu, rfl⟩ i hi
    rw [inner_smul_right, inner_sub_right, hi]
    exact mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.2 (hu i))

section PolyhedralConjugate

variable [FiniteDimensional ℝ H]

private lemma isConvexPolyhedron_epigraph_fenchelConjugate {g : H → EReal}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) :
    TauCeti.IsConvexPolyhedron
      {p : H × ℝ | TauCeti.fenchelConjugate (innerₗ H) g p.1 ≤ (p.2 : EReal)} := by
  classical
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] H × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hE_poly : TauCeti.IsConvexPolyhedron (e ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :=
    hg.isConvexPolyhedron_epigraph.preimage e.toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨m, a, b, hE_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hE_poly
  obtain ⟨x₀, hx₀⟩ := hg.isProper.exists_ne_top
  have hmem_E_iff : ∀ x : H, ∀ t : ℝ, g x ≤ (t : EReal) ↔
      ∀ i : Fin m, ⟪a i, WithLp.toLp 2 (x, t)⟫_ℝ ≤ b i := fun x t ↦ by
    simpa [e] using Set.ext_iff.1 hE_eq (WithLp.toLp 2 (x, t))
  let φ : Fin m → Module.Dual ℝ (H × ℝ × ℝ) := fun i ↦
    { toFun := fun q ↦ b i * q.2.2 - ⟪(WithLp.ofLp (a i)).1, q.1⟫_ℝ - (WithLp.ofLp (a i)).2 * q.2.1
      map_add' := fun q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring
      map_smul' := fun c q ↦ by dsimp; rw [inner_smul_right]; ring }
  let φτ : Module.Dual ℝ (H × ℝ × ℝ) :=
    { toFun := fun q ↦ q.2.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let S_dual : Finset (Module.Dual ℝ (H × ℝ × ℝ)) := Finset.univ.image φ ∪ {φτ}
  let K : PointedCone ℝ (H × ℝ × ℝ) := PointedCone.dual LinearMap.id S_dual
  obtain ⟨G, hG⟩ := (PointedCone.DualFG.dual_of_finset LinearMap.id S_dual).fg
  have hK_mem_iff : ∀ q : H × ℝ × ℝ, q ∈ K ↔ 0 ≤ q.2.2 ∧ ∀ i : Fin m,
      ⟪(WithLp.ofLp (a i)).1, q.1⟫_ℝ + (WithLp.ofLp (a i)).2 * q.2.1 ≤ b i * q.2.2 := by
    intro q
    simp only [K, PointedCone.mem_dual, LinearMap.id_apply, S_dual, Finset.coe_union,
      Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_singleton, Set.mem_union,
      Set.mem_range, Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨h (Or.inr rfl), fun i ↦ ?_⟩
      have hi := h (Or.inl ⟨i, rfl⟩)
      change 0 ≤ b i * q.2.2 - ⟪(WithLp.ofLp (a i)).1, q.1⟫_ℝ -
        (WithLp.ofLp (a i)).2 * q.2.1 at hi
      linarith
    · rintro ⟨hτ, hi⟩ f (⟨i, rfl⟩ | rfl)
      · change 0 ≤ b i * q.2.2 - ⟪(WithLp.ofLp (a i)).1, q.1⟫_ℝ - (WithLp.ofLp (a i)).2 * q.2.1
        linarith [hi i]
      · exact hτ
  let l : G → (H × ℝ) →ᵃ[ℝ] ℝ := fun q ↦
    { toFun := fun p ↦ ⟪p.1, q.1.1⟫_ℝ - q.1.2.1 - p.2 * q.1.2.2
      linear :=
        { toFun := fun p ↦ ⟪p.1, q.1.1⟫_ℝ - p.2 * q.1.2.2
          map_add' := fun p₁ p₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring
          map_smul' := fun c p ↦ by dsimp; rw [inner_smul_left, conj_trivial]; ring }
      map_vadd' := fun p₁ p₂ ↦ by
        simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, inner_add_left, LinearMap.coe_mk,
          AddHom.coe_mk]
        ring }
  let lC : G → ((H × ℝ) →ᴬ[ℝ] ℝ) := fun q ↦
    ⟨l q, by change Continuous fun p : H × ℝ ↦ ⟪p.1, q.1.1⟫_ℝ - q.1.2.1 - p.2 * q.1.2.2; fun_prop⟩
  have heq : {p : H × ℝ | TauCeti.fenchelConjugate (innerₗ H) g p.1 ≤ (p.2 : EReal)} =
      {p : H × ℝ | ∀ q : G, lC q p ≤ 0} := by
    ext ⟨z, s⟩
    simp only [Set.mem_ofPred_eq, TauCeti.fenchelConjugate_le_iff, lC, ContinuousAffineMap.coe_mk,
      l, AffineMap.coe_mk]
    constructor
    · intro hz q
      have hqK : q.1 ∈ K := by dsimp only [K]; rw [← hG]; exact Submodule.subset_span q.2
      obtain ⟨hτ, hi⟩ := (hK_mem_iff q.1).1 hqK
      rcases hτ.eq_or_lt with hτ0 | hτpos
      · have hlin : ∀ lam : ℝ, 0 ≤ lam →
            ∀ i : Fin m, ⟪a i, WithLp.toLp 2 (x₀ + lam • q.1.1,
              (g x₀).toReal + lam * q.1.2.1)⟫_ℝ ≤ b i := by
          intro lam hlam i
          have h0 := (hmem_E_iff x₀ (g x₀).toReal).1
            (by rw [EReal.coe_toReal hx₀ (hg.isProper.ne_bot x₀)]) i
          have hq_i := hi i
          rw [← hτ0, mul_zero] at hq_i
          rw [WithLp.prod_inner_apply] at h0 ⊢
          simp only [Real.inner_apply, inner_add_right, inner_smul_right] at h0 ⊢
          nlinarith
        have hstep : ∀ lam : ℝ, 0 ≤ lam →
            lam * (⟪z, q.1.1⟫_ℝ - q.1.2.1) ≤ s - ⟪z, x₀⟫_ℝ + (g x₀).toReal := by
          intro lam hlam
          have hg_le : g (x₀ + lam • q.1.1) ≤ (((g x₀).toReal + lam * q.1.2.1 : ℝ) : EReal) :=
            (hmem_E_iff _ _).2 (hlin lam hlam)
          have hsub : ((⟪x₀ + lam • q.1.1, z⟫_ℝ -
              ((g x₀).toReal + lam * q.1.2.1) : ℝ) : EReal) ≤ (s : EReal) := by
            calc ((⟪x₀ + lam • q.1.1, z⟫_ℝ - ((g x₀).toReal + lam * q.1.2.1) : ℝ) : EReal)
                = ((innerₗ H (x₀ + lam • q.1.1) z : ℝ) : EReal) -
                    (((g x₀).toReal + lam * q.1.2.1 : ℝ) : EReal) := by
                  rw [EReal.coe_sub, innerₗ_apply_apply]
              _ ≤ ((innerₗ H (x₀ + lam • q.1.1) z : ℝ) : EReal) - g (x₀ + lam • q.1.1) :=
                  EReal.sub_le_sub le_rfl hg_le
              _ ≤ (s : EReal) := hz (x₀ + lam • q.1.1)
          rw [EReal.coe_le_coe_iff, inner_add_left, inner_smul_left, conj_trivial] at hsub
          rw [show ⟪x₀, z⟫_ℝ = ⟪z, x₀⟫_ℝ from real_inner_comm _ _,
            show ⟪q.1.1, z⟫_ℝ = ⟪z, q.1.1⟫_ℝ from real_inner_comm _ _] at hsub
          linarith
        have hle0 : ⟪z, q.1.1⟫_ℝ - q.1.2.1 ≤ 0 := by
          by_contra hgt
          have hpos : 0 < ⟪z, q.1.1⟫_ℝ - q.1.2.1 := not_le.1 hgt
          let lam : ℝ := (|s - ⟪z, x₀⟫_ℝ + (g x₀).toReal| + 1) / (⟪z, q.1.1⟫_ℝ - q.1.2.1)
          have hbound := hstep lam (by positivity)
          have hprod : lam * (⟪z, q.1.1⟫_ℝ - q.1.2.1) = |s - ⟪z, x₀⟫_ℝ + (g x₀).toReal| + 1 := by
            dsimp [lam]; field_simp [hpos.ne']
          linarith [le_abs_self (s - ⟪z, x₀⟫_ℝ + (g x₀).toReal)]
        rw [← hτ0, mul_zero, sub_zero]; exact hle0
      · let x : H := (q.1.2.2)⁻¹ • q.1.1
        let t : ℝ := (q.1.2.2)⁻¹ * q.1.2.1
        have hxt : g x ≤ (t : EReal) := by
          rw [hmem_E_iff]; intro i
          rw [WithLp.prod_inner_apply]
          simp only [Real.inner_apply, x, t, inner_smul_right]
          have h1 := mul_le_mul_of_nonneg_left (hi i) (inv_nonneg.2 hτpos.le)
          have h2 : (q.1.2.2)⁻¹ * (b i * q.1.2.2) = b i := by field_simp [hτpos.ne']
          linarith
        have hsub : ((⟪x, z⟫_ℝ - t : ℝ) : EReal) ≤ (s : EReal) := by
          calc ((⟪x, z⟫_ℝ - t : ℝ) : EReal)
              = ((innerₗ H x z : ℝ) : EReal) - (t : EReal) := by
                rw [EReal.coe_sub, innerₗ_apply_apply]
            _ ≤ ((innerₗ H x z : ℝ) : EReal) - g x := EReal.sub_le_sub le_rfl hxt
            _ ≤ (s : EReal) := hz x
        rw [EReal.coe_le_coe_iff] at hsub
        simp only [x, t, inner_smul_left, conj_trivial] at hsub
        rw [real_inner_comm] at hsub
        have hmul := mul_le_mul_of_nonneg_left hsub hτpos.le
        have hrew : q.1.2.2 * ((q.1.2.2)⁻¹ * ⟪z, q.1.1⟫_ℝ - (q.1.2.2)⁻¹ * q.1.2.1) =
            ⟪z, q.1.1⟫_ℝ - q.1.2.1 := by field_simp [hτpos.ne']
        linarith
    · intro hG_le x
      by_cases hx_top : g x = ⊤
      · simp [hx_top]
      · have hgx : g x ≤ ((g x).toReal : EReal) :=
          (EReal.coe_toReal hx_top (hg.isProper.ne_bot x)).symm.le
        have hq_mem : (x, (g x).toReal, (1 : ℝ)) ∈ K := by
          rw [hK_mem_iff]
          refine ⟨zero_le_one, fun i ↦ ?_⟩
          have hi := (hmem_E_iff x (g x).toReal).1 hgx i
          rw [WithLp.prod_inner_apply] at hi
          simpa [mul_comm] using hi
        dsimp only [K] at hq_mem; rw [← hG, Submodule.mem_span_finset] at hq_mem
        obtain ⟨c, hc_sum⟩ := hq_mem
        have hle_sum : ⟪z, x⟫_ℝ - (g x).toReal ≤ s * 1 := by
          have hcomb := Finset.sum_le_sum (s := G)
            (f := fun q ↦ (c q : ℝ) * (⟪z, q.1⟫_ℝ - q.2.1))
            (g := fun q ↦ (c q : ℝ) * (s * q.2.2)) fun q hq ↦
            mul_le_mul_of_nonneg_left (by linarith [hG_le ⟨q, hq⟩]) (c q).2
          have h1 : (∑ q ∈ G, (c q : ℝ) • q).1 = x := by
            simpa [Prod.fst_sum] using congrArg Prod.fst hc_sum.2
          have h2 : (∑ q ∈ G, (c q : ℝ) • q).2.1 = (g x).toReal := by
            simpa [Prod.snd_sum, Prod.fst_sum] using
              congrArg (fun p : H × ℝ × ℝ ↦ p.2.1) hc_sum.2
          have h3 : (∑ q ∈ G, (c q : ℝ) • q).2.2 = 1 := by
            simpa [Prod.snd_sum] using congrArg (fun p : H × ℝ × ℝ ↦ p.2.2) hc_sum.2
          have hLHS : ∑ q ∈ G, (c q : ℝ) * (⟪z, q.1⟫_ℝ - q.2.1) = ⟪z, x⟫_ℝ - (g x).toReal := by
            rw [← h2]; nth_rw 1 [← h1]
            simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
              inner_sum, inner_smul_right, Finset.sum_sub_distrib, mul_sub]
          have hRHS : ∑ q ∈ G, (c q : ℝ) * (s * q.2.2) = s * 1 := by
            rw [← h3]
            simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
          linarith
        rw [mul_one] at hle_sum
        rw [← EReal.coe_toReal hx_top (hg.isProper.ne_bot x), innerₗ_apply_apply,
          real_inner_comm z x, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact hle_sum
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall lC

/-- **Polyhedrality of the Fenchel conjugate**: if `g : H → EReal` is a polyhedral convex function
on a finite-dimensional real inner product space, then its Fenchel conjugate `g*` is also a
polyhedral convex function. -/
theorem isPolyhedralConvexFun_fenchelConjugate {g : H → EReal}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) :
    VariationalAnalysis.IsPolyhedralConvexFun (TauCeti.fenchelConjugate (innerₗ H) g) := by
  rw [VariationalAnalysis.isPolyhedralConvexFun_iff]
  refine ⟨TauCeti.isProper_iff.mpr ⟨fun z ↦ ?_, ?_⟩,
    isConvexPolyhedron_epigraph_fenchelConjugate hg⟩
  · obtain ⟨x₀, hx₀⟩ := hg.isProper.exists_ne_top
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ H) hx₀ z
  · obtain ⟨m₁, m₂, hm₁, a, b, c, d, hdom, hval⟩ := hg.exists_max_affine_rep
    let i₀ : Fin m₁ := ⟨0, hm₁⟩
    refine ⟨a i₀, ?_⟩
    have hle : TauCeti.fenchelConjugate (innerₗ H) g (a i₀) ≤ ((-b i₀ : ℝ) : EReal) := by
      rw [TauCeti.fenchelConjugate_le_iff]
      intro x
      by_cases hx : g x = ⊤
      · simp [hx]
      · have hgx : ⟪a i₀, x⟫_ℝ + b i₀ ≤ (g x).toReal := by
          rw [hval x hx]
          exact Finset.le_max' _ _
            (Finset.mem_image_of_mem (fun i : Fin m₁ ↦ ⟪a i, x⟫_ℝ + b i) (Finset.mem_univ i₀))
        rw [← EReal.coe_toReal hx (hg.isProper.ne_bot x), innerₗ_apply_apply, real_inner_comm,
          ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- For any polyhedral convex function `g` and `z : H`, `∂g*(z)` is a convex polyhedron. -/
theorem isConvexPolyhedron_subdifferential_fenchelConjugate {g : H → EReal}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) (z : H) :
    TauCeti.IsConvexPolyhedron
      (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) := by
  by_cases hz : TauCeti.fenchelConjugate (innerₗ H) g z = ⊤
  · rw [TauCeti.subdifferential_eq_empty_of_eq_top _ hz]
    exact TauCeti.isConvexPolyhedron_empty
  · have hne := hg.nonempty_subdifferential_fenchelConjugate hz
    obtain ⟨m₁, m₂, hm₁, a, b, c, d, hdom, hval⟩ := hg.exists_max_affine_rep
    let gStarZ : ℝ := (TauCeti.fenchelConjugate (innerₗ H) g z).toReal
    have hgStar_bot : TauCeti.fenchelConjugate (innerₗ H) g z ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ H) hg.isProper.exists_ne_top.choose_spec z
    have hmem_iff : ∀ x : H,
        x ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z ↔
          (∀ j : Fin m₂, ⟪c j, x⟫_ℝ ≤ d j) ∧
          (∀ i : Fin m₁, ⟪a i - z, x⟫_ℝ ≤ -gStarZ - b i) := by
      intro x
      have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
        (x := x) (y := z)
        (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate x)
      rw [flip_innerₗ] at hrec
      rw [hrec, TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq]
      constructor
      · intro hadd
        have hx_top : g x ≠ ⊤ := by
          intro htop
          rw [htop, EReal.top_add_of_ne_bot hgStar_bot] at hadd
          exact EReal.top_ne_coe _ hadd
        have hdom_x : x ∈ {u : H | ∀ j : Fin m₂, ⟪c j, u⟫_ℝ ≤ d j} := by
          rw [← hdom]; exact hx_top
        have hreal : (g x).toReal + gStarZ = ⟪x, z⟫_ℝ := by
          have := congrArg EReal.toReal hadd
          rwa [EReal.toReal_add hx_top (hg.isProper.ne_bot x) hz hgStar_bot, EReal.toReal_coe]
            at this
        refine ⟨hdom_x, fun i ↦ ?_⟩
        have hle : ⟪a i, x⟫_ℝ + b i ≤ (g x).toReal := by
          rw [hval x hx_top]
          exact Finset.le_max' _ _
            (Finset.mem_image_of_mem (fun j : Fin m₁ ↦ ⟪a j, x⟫_ℝ + b j) (Finset.mem_univ i))
        rw [inner_sub_left]
        linarith [real_inner_comm z x]
      · rintro ⟨hx_dom, hx_aff⟩
        have hx_top : g x ≠ ⊤ := by
          change x ∈ {u : H | g u ≠ ⊤}; rw [hdom]; exact hx_dom
        have hle1 : ⟪x, z⟫_ℝ ≤ (g x).toReal + gStarZ :=
          TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hx_top hz
        have hle2 : (g x).toReal + gStarZ ≤ ⟪x, z⟫_ℝ := by
          rw [hval x hx_top]
          obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (Finset.max'_mem _
            ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm₁)).image
              (fun j : Fin m₁ ↦ ⟪a j, x⟫_ℝ + b j)))
          rw [← hi]
          have h := hx_aff i
          rw [inner_sub_left] at h
          linarith [real_inner_comm z x]
        have heq : (g x).toReal + gStarZ = ⟪x, z⟫_ℝ := le_antisymm hle2 hle1
        rw [← EReal.coe_toReal hx_top (hg.isProper.ne_bot x),
          ← EReal.coe_toReal hz hgStar_bot, ← EReal.coe_add, heq, innerₗ_apply_apply]
    let l₁ : Fin m₂ → (H →ᵃ[ℝ] ℝ) := fun j ↦
      { toFun := fun x ↦ ⟪c j, x⟫_ℝ - d j
        linear :=
          { toFun := fun x ↦ ⟪c j, x⟫_ℝ
            map_add' := fun u v ↦ inner_add_right (c j) u v
            map_smul' := fun r x ↦ by dsimp; rw [inner_smul_right] }
        map_vadd' := fun v x ↦ by simp [vadd_eq_add, inner_add_right]; ring }
    let l₂ : Fin m₁ → (H →ᵃ[ℝ] ℝ) := fun i ↦
      { toFun := fun x ↦ ⟪a i - z, x⟫_ℝ - (-gStarZ - b i)
        linear :=
          { toFun := fun x ↦ ⟪a i - z, x⟫_ℝ
            map_add' := fun u v ↦ inner_add_right (a i - z) u v
            map_smul' := fun r x ↦ by dsimp; rw [inner_smul_right] }
        map_vadd' := fun v x ↦ by simp [vadd_eq_add, inner_add_right]; ring }
    let l : Fin m₂ ⊕ Fin m₁ → (H →ᴬ[ℝ] ℝ) := Sum.elim
      (fun j ↦ ⟨l₁ j, by change Continuous fun x : H ↦ ⟪c j, x⟫_ℝ - d j; fun_prop⟩)
      (fun i ↦ ⟨l₂ i, by
        change Continuous fun x : H ↦ ⟪a i - z, x⟫_ℝ - (-gStarZ - b i); fun_prop⟩)
    have hset : TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z =
        {x : H | ∀ k : Fin m₂ ⊕ Fin m₁, l k x ≤ 0} := by
      ext x; rw [hmem_iff]
      simp only [Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
        ContinuousAffineMap.coe_mk, l, l₁, l₂, AffineMap.coe_mk, sub_nonpos]
    rw [hset]
    exact TauCeti.isConvexPolyhedron_setOf_forall l

/-- For any polyhedral convex function `g` and `y : H`, `∂g(y)` is a convex polyhedron. -/
theorem isConvexPolyhedron_subdifferential {g : H → EReal}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) (y : H) :
    TauCeti.IsConvexPolyhedron (TauCeti.subdifferential (innerₗ H) g y) := by
  have hgStar := isPolyhedralConvexFun_fenchelConjugate hg
  have hpoly := isConvexPolyhedron_subdifferential_fenchelConjugate hgStar y
  have heq : TauCeti.subdifferential (innerₗ H) g y =
      TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g)) y := by
    rw [hg.fenchelConjugate_fenchelConjugate]
  rwa [heq]

end PolyhedralConjugate

section Eq310

variable [FiniteDimensional ℝ H]

/-- **Section 3, Eq. (3.10) (full identity chain)**: for a polyhedral convex function
`g : H → EReal` on a finite-dimensional real inner product space `H` and any `(y, z) ∈ gph ∂g`,
the effective subspace `L = par(∂g*(z))` satisfies all representations in Eq. (3.10):
1. `(L : Set H) = cone(∂g*(z) - y) - cone(∂g*(z) - y)`;
2. `posTangentConeAt (∂g*(z)) y = cone(∂g*(z) - y)`, so
   `(L : Set H) = posTangentConeAt (∂g*(z)) y - posTangentConeAt (∂g*(z)) y`;
3. `L = Submodule.span ℝ (posTangentConeAt (∂g*(z)) y)`;
4. `L = (Submodule.span ℝ (linealitySubspace (dualCone (posTangentConeAt (∂g*(z)) y))))ᗮ`;
5. `posTangentConeAt (∂g(y)) z = cone(∂g(y) - z)`;
6. `L = (Submodule.span ℝ (linealitySubspace (posTangentConeAt (∂g(y)) z)))ᗮ =
   (Submodule.span ℝ (linealitySubspace (cone(∂g(y) - z))))ᗮ`. -/
theorem effectiveSubspace_eq_primal_chain {g : H → EReal}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) {y z : H}
    (hz : z ∈ TauCeti.subdifferential (innerₗ H) g y) :
    let DStar : Set H :=
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z
    let D : Set H := TauCeti.subdifferential (innerₗ H) g y
    let KStar : Set H := (PointedCone.hull ℝ ((fun u ↦ u - y) '' DStar) : Set H)
    let K : Set H := (PointedCone.hull ℝ ((fun w ↦ w - z) '' D) : Set H)
    (effectiveSubspace g z : Set H) = KStar - KStar ∧
      posTangentConeAt DStar y = KStar ∧
      (effectiveSubspace g z : Set H) = posTangentConeAt DStar y - posTangentConeAt DStar y ∧
      effectiveSubspace g z = Submodule.span ℝ (posTangentConeAt DStar y) ∧
      effectiveSubspace g z =
        (Submodule.span ℝ (linealitySubspace (dualCone (posTangentConeAt DStar y))))ᗮ ∧
      posTangentConeAt D z = K ∧
      effectiveSubspace g z = (Submodule.span ℝ (linealitySubspace (posTangentConeAt D z)))ᗮ ∧
      effectiveSubspace g z = (Submodule.span ℝ (linealitySubspace K))ᗮ := by
  intro DStar D KStar K
  have hyDStar : y ∈ DStar := by
    have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
      (x := y) (y := z)
      (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate y)
    rw [flip_innerₗ] at hrec
    exact hrec.2 hz
  have hDStar_poly : TauCeti.IsConvexPolyhedron DStar :=
    isConvexPolyhedron_subdifferential_fenchelConjugate hg z
  have hD_poly : TauCeti.IsConvexPolyhedron D := isConvexPolyhedron_subdifferential hg y
  have hTKStar : posTangentConeAt DStar y = KStar :=
    posTangentConeAt_eq_pointedCone_hull_of_isConvexPolyhedron hDStar_poly hyDStar
  have hTK : posTangentConeAt D z = K :=
    posTangentConeAt_eq_pointedCone_hull_of_isConvexPolyhedron hD_poly hz
  have h0KStar : (0 : H) ∈ KStar := (PointedCone.hull ℝ _).zero_mem
  have hL_span : effectiveSubspace g z = Submodule.span ℝ KStar := by
    rw [effectiveSubspace_eq_span_sub_of_mem hyDStar]
    apply le_antisymm
    · exact Submodule.span_mono PointedCone.subset_hull
    · rw [Submodule.span_le]
      intro v hv
      obtain ⟨t, _, u, hu, rfl⟩ :=
        (mem_pointedCone_hull_sub_iff_of_convex (TauCeti.convex_subdifferential _ _ _) hyDStar).1 hv
      exact (Submodule.span ℝ _).smul_mem t (Submodule.subset_span ⟨u, hu, rfl⟩)
  have hL_diff : (effectiveSubspace g z : Set H) = KStar - KStar := by
    rw [hL_span, ← vectorSpan_eq_span_of_zero_mem h0KStar]
    ext v
    rw [SetLike.mem_coe, mem_vectorSpan_iff_exists_sub_of_convex_cone h0KStar
      (fun _ hx _ hy ↦ (PointedCone.hull ℝ _).add_mem hx hy)
      (fun c hc _ hx ↦ PointedCone.smul_mem _ hc hx)]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hx, y, hy, hxy.symm⟩,
      fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hx, y, hy, hxy.symm⟩⟩
  have hL_Tdiff : (effectiveSubspace g z : Set H) =
      posTangentConeAt DStar y - posTangentConeAt DStar y := by
    rw [hTKStar]; exact hL_diff
  have hL_Tspan : effectiveSubspace g z = Submodule.span ℝ (posTangentConeAt DStar y) := by
    rw [hTKStar]; exact hL_span
  have hdual_lin : (Submodule.span ℝ (linealitySubspace (dualCone (posTangentConeAt DStar y)))) =
      (effectiveSubspace g z)ᗮ := by
    have heq_set : linealitySubspace (dualCone (posTangentConeAt DStar y)) =
        ((effectiveSubspace g z)ᗮ : Set H) := by
      ext v
      simp only [mem_linealitySubspace_iff, mem_dualCone_iff, SetLike.mem_coe,
        Submodule.mem_orthogonal', hL_Tspan]
      constructor
      · rintro ⟨hpos, hneg⟩ d hd
        refine Submodule.span_induction (p := fun w _ ↦ ⟪v, w⟫_ℝ = 0) ?_ ?_ ?_ ?_ hd
        · intro w hw
          have h1 := hpos w hw
          have h2 := hneg w hw
          rw [inner_neg_left] at h2
          linarith
        · exact inner_zero_right _
        · intro w₁ w₂ _ _ h₁ h₂; rw [inner_add_right, h₁, h₂, add_zero]
        · intro c w _ hw; rw [inner_smul_right, hw, mul_zero]
      · intro hv
        refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
        · exact (hv d (Submodule.subset_span hd)).ge
        · have h0 := hv d (Submodule.subset_span hd)
          rw [inner_neg_left, h0, neg_zero]
    rw [heq_set, Submodule.span_eq]
  have hL_dual : effectiveSubspace g z =
      (Submodule.span ℝ (linealitySubspace (dualCone (posTangentConeAt DStar y))))ᗮ := by
    rw [hdual_lin, Submodule.orthogonal_orthogonal]
  have hL_eq_K_orth : effectiveSubspace g z = (Submodule.span ℝ (linealitySubspace K))ᗮ := by
    have hK_orth : (Submodule.span ℝ (linealitySubspace K)) = (effectiveSubspace g z)ᗮ := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro v hv d hd
        obtain ⟨hv1, hv2⟩ := mem_linealitySubspace_iff.1 hv
        obtain ⟨t₁, ht₁, z₁, hz₁, hv1_eq⟩ :=
          (mem_pointedCone_hull_sub_iff_of_convex (TauCeti.convex_subdifferential _ _ _) hz).1 hv1
        obtain ⟨t₂, ht₂, z₂, hz₂, hv2_eq⟩ :=
          (mem_pointedCone_hull_sub_iff_of_convex (TauCeti.convex_subdifferential _ _ _) hz).1 hv2
        have horth_DStar : ∀ u ∈ DStar, ⟪u - y, v⟫_ℝ = 0 := fun u hu ↦ by
          have hzu : z ∈ TauCeti.subdifferential (innerₗ H) g u := by
            have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
              (x := u) (y := z)
              (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate u)
            rw [flip_innerₗ] at hrec
            exact hrec.1 hu
          have hmono₁ := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hzu hz₁
          have hmono₂ := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hzu hz₂
          simp only [innerₗ_apply_apply] at hmono₁ hmono₂
          have hle1 : ⟪u - y, z₁ - z⟫_ℝ ≤ 0 := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right]
            rw [inner_sub_left, inner_sub_left] at hmono₁; linarith
          have hle2 : ⟪u - y, z₂ - z⟫_ℝ ≤ 0 := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right]
            rw [inner_sub_left, inner_sub_left] at hmono₂; linarith
          have hle0 : ⟪u - y, v⟫_ℝ ≤ 0 := by
            rw [hv1_eq, inner_smul_right]
            exact mul_nonpos_of_nonneg_of_nonpos ht₁ hle1
          have hge0 : 0 ≤ ⟪u - y, v⟫_ℝ := by
            have h := mul_nonpos_of_nonneg_of_nonpos ht₂ hle2
            rw [← inner_smul_right, ← hv2_eq, inner_neg_right] at h
            linarith
          exact le_antisymm hle0 hge0
        rw [effectiveSubspace_eq_span_sub_of_mem hyDStar] at hd
        refine Submodule.span_induction (p := fun w _ ↦ ⟪w, v⟫_ℝ = 0) ?_ ?_ ?_ ?_ hd
        · rintro _ ⟨u, hu, rfl⟩; exact horth_DStar u hu
        · exact inner_zero_left _
        · intro w₁ w₂ _ _ h₁ h₂; rw [inner_add_left, h₁, h₂, add_zero]
        · intro c w _ hw; rw [inner_smul_left, hw, mul_zero]
      · intro v hv
        apply Submodule.subset_span
        have hv_orth_DStar : ∀ u ∈ DStar, ⟪v, u - y⟫_ℝ = 0 := fun u hu ↦ by
          have hmem : u - y ∈ effectiveSubspace g z := sub_mem_effectiveSubspace hyDStar hu
          have h := hv (u - y) hmem
          rwa [real_inner_comm]
        have hv_N : v ∈ Optimization.normalCone DStar y :=
          ⟨hyDStar, fun u hu ↦ (hv_orth_DStar u hu).le⟩
        have hnegv_N : -v ∈ Optimization.normalCone DStar y :=
          ⟨hyDStar, fun u hu ↦ by rw [inner_neg_left, hv_orth_DStar u hu, neg_zero]⟩
        have hN_sub_K : Optimization.normalCone DStar y ⊆ K := by
          obtain ⟨m₁, m₂, hm₁, a, b, c, d, hdom, hval⟩ := hg.exists_max_affine_rep
          let gStarZ : ℝ := (TauCeti.fenchelConjugate (innerₗ H) g z).toReal
          have hz_top : TauCeti.fenchelConjugate (innerₗ H) g z ≠ ⊤ :=
            TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hz
          have hgStar_bot : TauCeti.fenchelConjugate (innerₗ H) g z ≠ ⊥ :=
            TauCeti.fenchelConjugate_ne_bot (innerₗ H) hg.isProper.exists_ne_top.choose_spec z
          let c' : Fin (m₂ + m₁) → H := Sum.elim c (fun i ↦ a i - z) ∘ finSumFinEquiv.symm
          let d' : Fin (m₂ + m₁) → ℝ := Sum.elim d (fun i ↦ -gStarZ - b i) ∘ finSumFinEquiv.symm
          have hDStar_eq : DStar = {x : H | ∀ k : Fin (m₂ + m₁), ⟪c' k, x⟫_ℝ ≤ d' k} := by
            ext x
            change x ∈ TauCeti.subdifferential (innerₗ H)
              (TauCeti.fenchelConjugate (innerₗ H) g) z ↔ _
            have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
              (x := x) (y := z)
              (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate x)
            rw [flip_innerₗ] at hrec
            rw [hrec, TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq]
            simp only [Set.mem_ofPred_eq, c', d', Function.comp_apply]
            rw [Equiv.forall_congr_left finSumFinEquiv.symm]
            simp only [Equiv.apply_symm_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr]
            constructor
            · intro hadd
              have hx_top : g x ≠ ⊤ := by
                intro htop
                rw [htop, EReal.top_add_of_ne_bot hgStar_bot] at hadd
                exact EReal.top_ne_coe _ hadd
              have hx_dom : ∀ j : Fin m₂, ⟪c j, x⟫_ℝ ≤ d j := by
                change x ∈ {u : H | g u ≠ ⊤} at hx_top
                rw [hdom] at hx_top; exact hx_top
              have hreal : (g x).toReal + gStarZ = ⟪x, z⟫_ℝ := by
                have := congrArg EReal.toReal hadd
                rwa [EReal.toReal_add hx_top (hg.isProper.ne_bot x) hz_top hgStar_bot,
                  EReal.toReal_coe] at this
              refine ⟨hx_dom, fun i ↦ ?_⟩
              have hle : ⟪a i, x⟫_ℝ + b i ≤ (g x).toReal := by
                rw [hval x hx_top]
                exact Finset.le_max' _ _
                  (Finset.mem_image_of_mem (fun j : Fin m₁ ↦ ⟪a j, x⟫_ℝ + b j) (Finset.mem_univ i))
              rw [inner_sub_left]; linarith [real_inner_comm z x]
            · rintro ⟨hx_dom, hx_aff⟩
              have hx_top : g x ≠ ⊤ := by
                change x ∈ {u : H | g u ≠ ⊤}; rw [hdom]; exact hx_dom
              have hle1 : ⟪x, z⟫_ℝ ≤ (g x).toReal + gStarZ :=
                TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hx_top hz_top
              have hle2 : (g x).toReal + gStarZ ≤ ⟪x, z⟫_ℝ := by
                rw [hval x hx_top]
                obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (Finset.max'_mem _
                  ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm₁)).image
                    (fun j : Fin m₁ ↦ ⟪a j, x⟫_ℝ + b j)))
                rw [← hi]
                have h := hx_aff i
                rw [inner_sub_left] at h
                linarith [real_inner_comm z x]
              have heq : (g x).toReal + gStarZ = ⟪x, z⟫_ℝ := le_antisymm hle2 hle1
              rw [← EReal.coe_toReal hx_top (hg.isProper.ne_bot x),
                ← EReal.coe_toReal hz_top hgStar_bot, ← EReal.coe_add, heq, innerₗ_apply_apply]
          have hy_mem : y ∈ {x : H | ∀ k : Fin (m₂ + m₁), ⟪c' k, x⟫_ℝ ≤ d' k} := by
            rw [← hDStar_eq]; exact hyDStar
          rw [hDStar_eq, VariationalAnalysis.normalCone_halfspaceInter_eq_hull c' d' hy_mem]
          have hsub_K : PointedCone.hull ℝ
              {v : H | ∃ k : Fin (m₂ + m₁), ⟪c' k, y⟫_ℝ = d' k ∧ v = c' k} ≤
              PointedCone.hull ℝ ((fun w ↦ w - z) '' D) := by
            refine Submodule.span_le.2 ?_
            rintro _ ⟨k, hk_eq, rfl⟩
            rcases hsum : finSumFinEquiv.symm k with j | i
            · simp only [c', d', Function.comp_apply, hsum, Sum.elim_inl] at hk_eq ⊢
              have hj_sub : z + c j ∈ D := by
                have hy_top : g y ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hz
                rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
                  hg.isProper.ne_bot hy_top]
                intro x hx_top
                have hx_dom : x ∈ {u : H | ∀ j' : Fin m₂, ⟪c j', u⟫_ℝ ≤ d j'} := by
                  rw [← hdom]; exact hx_top
                have hsg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz hx_top
                have hcj : ⟪c j, x - y⟫_ℝ ≤ 0 := by
                  rw [inner_sub_right, hk_eq]; linarith [hx_dom j]
                have hcj_comm : ⟪x - y, c j⟫_ℝ = ⟪c j, x - y⟫_ℝ := real_inner_comm _ _
                rw [innerₗ_apply_apply] at hsg ⊢
                rw [inner_add_right]
                linarith
              exact PointedCone.subset_hull ⟨z + c j, hj_sub, by simp⟩
            · simp only [c', d', Function.comp_apply, hsum, Sum.elim_inr] at hk_eq ⊢
              have hi_sub : a i ∈ D := by
                have hy_top : g y ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hz
                have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
                  (innerₗ H) hz
                rw [innerₗ_apply_apply] at hfy
                have hgy_eq : (g y).toReal = ⟪a i, y⟫_ℝ + b i := by
                  rw [inner_sub_left] at hk_eq
                  linarith [real_inner_comm z y]
                rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
                  hg.isProper.ne_bot hy_top]
                intro x hx_top
                have hle : ⟪a i, x⟫_ℝ + b i ≤ (g x).toReal := by
                  rw [hval x hx_top]
                  exact Finset.le_max' _ _
                    (Finset.mem_image_of_mem
                      (fun j : Fin m₁ ↦ ⟪a j, x⟫_ℝ + b j) (Finset.mem_univ i))
                rw [innerₗ_apply_apply, real_inner_comm, hgy_eq, inner_sub_right]
                linarith
              exact PointedCone.subset_hull ⟨a i, hi_sub, rfl⟩
          exact hsub_K
        exact ⟨hN_sub_K hv_N, hN_sub_K hnegv_N⟩
    rw [hK_orth, Submodule.orthogonal_orthogonal]
  have hL_eq_TD_orth : effectiveSubspace g z =
      (Submodule.span ℝ (linealitySubspace (posTangentConeAt D z)))ᗮ := by
    rw [hTK]; exact hL_eq_K_orth
  exact ⟨hL_diff, hTKStar, hL_Tdiff, hL_Tspan, hL_dual, hTK, hL_eq_TD_orth, hL_eq_K_orth⟩

/-- **Primal-only characterization of `effectiveSubspace` (Section 3, Eq. (3.10))**:
for a polyhedral convex function `g : H → EReal` on a finite-dimensional real inner product space
and `z ∈ ∂g(y)`, `effectiveSubspace g z` equals the orthogonal complement of the lineality
subspace of `cone(∂g(y) - z)`. -/
theorem effectiveSubspace_eq_orthogonal_lineality_primal {g : H → EReal}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) {y z : H}
    (hz : z ∈ TauCeti.subdifferential (innerₗ H) g y) :
    effectiveSubspace g z =
      (Submodule.span ℝ
        (linealitySubspace (PointedCone.hull ℝ ((fun w ↦ w - z) ''
          TauCeti.subdifferential (innerₗ H) g y) : Set H)))ᗮ :=
  (effectiveSubspace_eq_primal_chain hg hz).2.2.2.2.2.2.2

end Eq310

end PrimalCharacterization

/-! ### 2. Primal–Dual Stratification and Remark 3.4 Similarities -/

section Remark34Similarities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The primal stratum `M(x) := {x' | ∂g(x') = ∂g(x)}` of a polyhedral convex function `g` at
`x ∈ dom ∂g`. -/
def primalStratum (g : H → EReal) (x : H) : Set H :=
  {x' : H | TauCeti.subdifferential (innerₗ H) g x' = TauCeti.subdifferential (innerₗ H) g x}

/-- Definitional unfolding of `primalStratum`. -/
theorem primalStratum_def (g : H → EReal) (x : H) :
    primalStratum g x = {x' : H |
      TauCeti.subdifferential (innerₗ H) g x' = TauCeti.subdifferential (innerₗ H) g x} := by
  rw [primalStratum]

/-- Membership characterization for `primalStratum`. -/
@[simp]
theorem mem_primalStratum_iff {g : H → EReal} {x x' : H} :
    x' ∈ primalStratum g x ↔
      TauCeti.subdifferential (innerₗ H) g x' = TauCeti.subdifferential (innerₗ H) g x := Iff.rfl

/-- The dual stratum `M*(z) := {z' | ∂g*(z') = ∂g*(z)}` of `g` at `z ∈ dom ∂g*`. -/
def dualStratum (g : H → EReal) (z : H) : Set H :=
  {z' : H |
    TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z' =
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z}

/-- Definitional unfolding of `dualStratum`. -/
theorem dualStratum_def (g : H → EReal) (z : H) :
    dualStratum g z =
      {z' : H |
        TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z' =
          TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z} := by
  rw [dualStratum]

/-- Membership characterization for `dualStratum`. -/
@[simp]
theorem mem_dualStratum_iff {g : H → EReal} {z z' : H} :
    z' ∈ dualStratum g z ↔
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z' =
        TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z := Iff.rfl

/-- The stratification correspondence operator `J_g(M) := ⋃ x' ∈ M, ri ∂g(x')` from
Fadili–Malick–Peyré (2018) and Section 3, Eq. (3.33). -/
noncomputable def stratumImage (g : H → EReal) (M : Set H) : Set H :=
  ⋃ x' ∈ M, intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g x')

/-- Definitional unfolding of `stratumImage`. -/
theorem stratumImage_def (g : H → EReal) (M : Set H) :
    stratumImage g M = ⋃ x' ∈ M, intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g x') := by
  rw [stratumImage]

/-- Membership characterization for `stratumImage`. -/
@[simp]
theorem mem_stratumImage_iff {g : H → EReal} {M : Set H} {z : H} :
    z ∈ stratumImage g M ↔
      ∃ x' ∈ M, z ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g x') := by
  simp [stratumImage]

/-- **Eq. (3.33)**: `ri ∂g(·)` is constant on `primalStratum g y`, so
`J_g(M(y)) = ri ∂g(y)`. -/
theorem stratumImage_primalStratum (g : H → EReal) (y : H) :
    stratumImage g (primalStratum g y) =
      intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g y) := by
  ext z
  simp only [mem_stratumImage_iff, mem_primalStratum_iff]
  constructor
  · rintro ⟨x', hx', hz⟩; rwa [hx'] at hz
  · intro hz; exact ⟨y, rfl, hz⟩

section FiniteDimStratification

variable [FiniteDimensional ℝ H]

private lemma subdifferential_subset_of_mem_intrinsicInterior_subdifferential {g : H → EReal}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) {x z x' : H}
    (hz : z ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g x))
    (hx' : x' ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) :
    TauCeti.subdifferential (innerₗ H) g x ⊆ TauCeti.subdifferential (innerₗ H) g x' := by
  have hz_mem : z ∈ TauCeti.subdifferential (innerₗ H) g x := intrinsicInterior_subset hz
  have hzx' : z ∈ TauCeti.subdifferential (innerₗ H) g x' := by
    have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
      (x := x') (y := z)
      (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate x')
    rw [flip_innerₗ] at hrec
    exact hrec.1 hx'
  have hx_top : g x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hz_mem
  have hx'_top : g x' ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hzx'
  have hgx_eq : (g x').toReal - (g x).toReal = ⟪z, x' - x⟫_ℝ := by
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz_mem hx'_top
    have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hzx' hx_top
    rw [innerₗ_apply_apply, real_inner_comm] at h1 h2
    rw [← neg_sub x' x, inner_neg_right] at h2
    linarith
  intro w hw
  have hw_dir : w - z ∈ (affineSpan ℝ (TauCeti.subdifferential (innerₗ H) g x)).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hw) (subset_affineSpan ℝ _ hz_mem)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz hw_dir)
  have hneg_mem : z + (-δ / 2) • (w - z) ∈ TauCeti.subdifferential (innerₗ H) g x := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_of_pos hδ]
    linarith
  have hle1 : ⟪w, x' - x⟫_ℝ ≤ (g x').toReal - (g x).toReal := by
    have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hw hx'_top
    rw [innerₗ_apply_apply, real_inner_comm] at h; linarith
  have hle2 : ⟪z + (-δ / 2) • (w - z), x' - x⟫_ℝ ≤ (g x').toReal - (g x).toReal := by
    have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hneg_mem hx'_top
    rw [innerₗ_apply_apply, real_inner_comm] at h; linarith
  rw [inner_add_left, inner_smul_left, inner_sub_left, hgx_eq] at hle2
  simp only [conj_trivial] at hle2
  have hmul_nonpos : (-δ / 2) * (⟪w, x' - x⟫_ℝ - ⟪z, x' - x⟫_ℝ) ≤ 0 := by linarith
  have hsub_nonneg : 0 ≤ ⟪w, x' - x⟫_ℝ - ⟪z, x' - x⟫_ℝ := by
    by_contra hlt
    have hpos : 0 < (-δ / 2) * (⟪w, x' - x⟫_ℝ - ⟪z, x' - x⟫_ℝ) :=
      mul_pos_of_neg_of_neg (by linarith) (not_le.1 hlt)
    linarith
  have hwx_eq : (g x').toReal - (g x).toReal = ⟪w, x' - x⟫_ℝ := by linarith
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg.isProper.ne_bot hx'_top]
  intro y hy_top
  have hwy := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hw hy_top
  rw [innerₗ_apply_apply, real_inner_comm] at hwy ⊢
  rw [show y - x' = (y - x) - (x' - x) by abel, inner_sub_right]
  linarith

private lemma mem_intrinsicInterior_subdiff_conj_of_mem_intrinsicInterior_subdiff {g : H → EReal}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) {x z : H}
    (hz : z ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g x)) :
    x ∈ intrinsicInterior ℝ
      (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] H × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hE_poly : TauCeti.IsConvexPolyhedron (e ⁻¹' {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :=
    hg.isConvexPolyhedron_epigraph.preimage e.toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨m, a, b, hE_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hE_poly
  have hz_mem : z ∈ TauCeti.subdifferential (innerₗ H) g x := intrinsicInterior_subset hz
  have hx_top : g x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hz_mem
  let DStar : Set H :=
    TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z
  have hx_DStar : x ∈ DStar := by
    have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
      (x := x) (y := z) (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate x)
    rw [flip_innerₗ] at hrec
    exact hrec.2 hz_mem
  have hDStar_conv : Convex ℝ DStar :=
    TauCeti.convex_subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z
  have hE_mem_iff : ∀ u : H, ∀ t : ℝ, g u ≤ (t : EReal) ↔
      ∀ i : Fin m, ⟪a i, WithLp.toLp 2 (u, t)⟫_ℝ ≤ b i := fun u t ↦ by
    have h := Set.ext_iff.1 hE_eq (WithLp.toLp 2 (u, t))
    simpa [e] using h
  let px : WithLp 2 (H × ℝ) := WithLp.toLp 2 (x, (g x).toReal)
  have hpx_le : ∀ i : Fin m, ⟪a i, px⟫_ℝ ≤ b i :=
    (hE_mem_iff x (g x).toReal).1 (by rw [EReal.coe_toReal hx_top (hg.isProper.ne_bot x)])
  have hact_eq : ∀ x' ∈ DStar, ∀ i : Fin m, ⟪a i, px⟫_ℝ = b i →
      ⟪a i, WithLp.toLp 2 (x', (g x').toReal)⟫_ℝ = b i := by
    intro x' hx' i hi
    have hzx' : z ∈ TauCeti.subdifferential (innerₗ H) g x' := by
      have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
        (x := x') (y := z)
        (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate x')
      rw [flip_innerₗ] at hrec
      exact hrec.1 hx'
    have hx'_top : g x' ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hzx'
    let ui : H := (WithLp.ofLp (a i)).1
    let αi : ℝ := (WithLp.ofLp (a i)).2
    have hα_nonpos : αi ≤ 0 := by
      have hmem1 := (hE_mem_iff x ((g x).toReal + 1)).1 (by
        calc g x = ((g x).toReal : EReal) := (EReal.coe_toReal hx_top (hg.isProper.ne_bot x)).symm
          _ ≤ (((g x).toReal + 1 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)) i
      rw [WithLp.prod_inner_apply] at hmem1 hi
      simp only [Real.inner_apply, px] at hmem1 hi
      change ⟪ui, x⟫_ℝ + αi * (g x).toReal = b i at hi
      change ⟪ui, x⟫_ℝ + αi * ((g x).toReal + 1) ≤ b i at hmem1
      linarith
    have hgx_diff : (g x').toReal - (g x).toReal = ⟪z, x' - x⟫_ℝ := by
      have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz_mem hx'_top
      have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hzx' hx_top
      rw [innerₗ_apply_apply, real_inner_comm] at h1 h2
      rw [← neg_sub x' x, inner_neg_right] at h2
      linarith
    have hdir_orth : ∀ w ∈ TauCeti.subdifferential (innerₗ H) g x,
        w ∈ TauCeti.subdifferential (innerₗ H) g x' :=
      fun w hw ↦ subdifferential_subset_of_mem_intrinsicInterior_subdifferential hg hz hx' hw
    rcases hα_nonpos.lt_or_eq with hα_neg | hα_zero
    · let β : ℝ := -αi
      have hβ_pos : 0 < β := neg_pos.2 hα_neg
      let w : H := β⁻¹ • ui
      have hw_sub : w ∈ TauCeti.subdifferential (innerₗ H) g x := by
        rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
          hg.isProper.ne_bot hx_top]
        intro y hy_top
        have hle := (hE_mem_iff y (g y).toReal).1
          (by rw [EReal.coe_toReal hy_top (hg.isProper.ne_bot y)]) i
        rw [WithLp.prod_inner_apply] at hle hi
        simp only [Real.inner_apply, px] at hle hi
        change ⟪ui, y⟫_ℝ + αi * (g y).toReal ≤ b i at hle
        change ⟪ui, x⟫_ℝ + αi * (g x).toReal = b i at hi
        rw [innerₗ_apply_apply, real_inner_comm]
        simp only [w, inner_smul_left, conj_trivial]
        rw [inner_sub_right]
        have h1 : ⟪ui, y⟫_ℝ - ⟪ui, x⟫_ℝ ≤ β * (g y).toReal - β * (g x).toReal := by
          simp only [β]; linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hβ_pos.le)
        have hrew : β⁻¹ * (β * (g y).toReal - β * (g x).toReal) = (g y).toReal - (g x).toReal := by
          field_simp [hβ_pos.ne']
        linarith
      have hw_sub' := hdir_orth w hw_sub
      have hw_le1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hw_sub hx'_top
      have hw_le2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hw_sub' hx_top
      rw [innerₗ_apply_apply, real_inner_comm] at hw_le1 hw_le2
      rw [← neg_sub x' x, inner_neg_right] at hw_le2
      have hweq : (g x').toReal - (g x).toReal = ⟪w, x' - x⟫_ℝ := by linarith
      rw [WithLp.prod_inner_apply] at hi ⊢
      simp only [Real.inner_apply, px] at hi ⊢
      change ⟪ui, x⟫_ℝ + αi * (g x).toReal = b i at hi
      change ⟪ui, x'⟫_ℝ + αi * (g x').toReal = b i
      simp only [w, inner_smul_left, conj_trivial] at hweq
      have hmul := congrArg (fun r ↦ β * r) hweq
      rw [← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul] at hmul
      rw [← sub_eq_zero]
      have hdiff : ⟪ui, x'⟫_ℝ + αi * (g x').toReal - (⟪ui, x⟫_ℝ + αi * (g x).toReal) =
          ⟪ui, x' - x⟫_ℝ - β * ((g x').toReal - (g x).toReal) := by
        rw [inner_sub_right]; simp only [β]; ring
      linarith
    · have hzu_sub : z + ui ∈ TauCeti.subdifferential (innerₗ H) g x := by
        rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
          hg.isProper.ne_bot hx_top]
        intro y hy_top
        have hle := (hE_mem_iff y (g y).toReal).1
          (by rw [EReal.coe_toReal hy_top (hg.isProper.ne_bot y)]) i
        rw [WithLp.prod_inner_apply] at hle hi
        simp only [Real.inner_apply, px] at hle hi
        change ⟪ui, y⟫_ℝ + αi * (g y).toReal ≤ b i at hle
        change ⟪ui, x⟫_ℝ + αi * (g x).toReal = b i at hi
        rw [hα_zero, zero_mul, add_zero] at hle hi
        have hzy := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz_mem hy_top
        rw [innerₗ_apply_apply, real_inner_comm] at hzy ⊢
        rw [inner_add_left]
        simp only [inner_sub_right] at hzy ⊢
        linarith
      have hzu_sub' := hdir_orth (z + ui) hzu_sub
      have hle1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hzu_sub hx'_top
      have hle2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hzu_sub' hx_top
      rw [innerₗ_apply_apply, real_inner_comm] at hle1 hle2
      rw [← neg_sub x' x, inner_neg_right] at hle2
      have hzueq : (g x').toReal - (g x).toReal = ⟪z + ui, x' - x⟫_ℝ := by linarith
      rw [inner_add_left, ← hgx_diff] at hzueq
      have hui_eq : ⟪ui, x' - x⟫_ℝ = 0 := by linarith
      rw [WithLp.prod_inner_apply] at hi ⊢
      simp only [Real.inner_apply, px] at hi ⊢
      change ⟪ui, x⟫_ℝ + αi * (g x).toReal = b i at hi
      change ⟪ui, x'⟫_ℝ + αi * (g x').toReal = b i
      rw [hα_zero, zero_mul, add_zero] at hi ⊢
      rw [inner_sub_right] at hui_eq
      linarith
  have hseg : ∀ y' ∈ DStar, ∃ ε : ℝ, 0 < ε ∧ x - ε • (y' - x) ∈ DStar := by
    intro y' hy'
    have hzy' : z ∈ TauCeti.subdifferential (innerₗ H) g y' := by
      have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
        (x := y') (y := z)
        (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate y')
      rw [flip_innerₗ] at hrec
      exact hrec.1 hy'
    have hy'_top : g y' ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hzy'
    let py' : WithLp 2 (H × ℝ) := WithLp.toLp 2 (y', (g y').toReal)
    let J : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, px⟫_ℝ < b i
    let fJ : Fin m → ℝ := fun i ↦ (b i - ⟪a i, px⟫_ℝ) / (1 + |⟪a i, px - py'⟫_ℝ|)
    let ε : ℝ := if hJ : J.Nonempty then min 1 (J.inf' hJ fJ) else 1
    have hε_pos : 0 < ε := by
      dsimp [ε]; split_ifs with hJ
      · exact lt_min zero_lt_one ((Finset.lt_inf'_iff hJ).2 fun i hi ↦
          div_pos (sub_pos.2 (Finset.mem_filter.1 hi).2) (by positivity))
      · exact zero_lt_one
    refine ⟨ε, hε_pos, ?_⟩
    let u : H := x - ε • (y' - x)
    let t : ℝ := (g x).toReal - ε * ((g y').toReal - (g x).toReal)
    have hpu_E : ∀ i : Fin m, ⟪a i, WithLp.toLp 2 (u, t)⟫_ℝ ≤ b i := by
      intro i
      have hrew : WithLp.toLp 2 (u, t) = px + ε • (px - py') := by
        apply WithLp.ofLp_injective; ext
        · change u = x + ε • (x - y'); dsimp [u]; rw [smul_sub, smul_sub]; abel
        · change t = (g x).toReal + ε * ((g x).toReal - (g y').toReal); dsimp [t]; ring
      rw [hrew, inner_add_right, inner_smul_right]
      rcases (hpx_le i).eq_or_lt with heq | hlt
      · have h2 := hact_eq y' hy' i heq
        rw [inner_sub_right, heq, h2, sub_self, mul_zero, add_zero]
      · have hiJ : i ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
        have hε_le : ε ≤ fJ i := by
          dsimp [ε]; split_ifs with hJ
          · exact (min_le_right _ _).trans (Finset.inf'_le fJ hiJ)
          · exact absurd ⟨i, hiJ⟩ hJ
        have h1 : ε * (1 + |⟪a i, px - py'⟫_ℝ|) ≤ b i - ⟪a i, px⟫_ℝ :=
          (le_div_iff₀ (by positivity)).1 hε_le
        have h2 : ε * ⟪a i, px - py'⟫_ℝ ≤ ε * (1 + |⟪a i, px - py'⟫_ℝ|) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hε_pos.le
        linarith
    have hgu_le : g u ≤ (t : EReal) := (hE_mem_iff u t).2 hpu_E
    have hu_top : g u ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hgu_le
    have hgx_diff : (g y').toReal - (g x).toReal = ⟪z, y' - x⟫_ℝ := by
      have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz_mem hy'_top
      have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hzy' hx_top
      rw [innerₗ_apply_apply, real_inner_comm] at h1 h2
      rw [← neg_sub y' x, inner_neg_right] at h2
      linarith
    have hz_u : z ∈ TauCeti.subdifferential (innerₗ H) g u := by
      rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg.isProper.ne_bot hu_top]
      intro w hw_top
      have hzx_w := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hz_mem hw_top
      have hgu_toReal : (g u).toReal ≤ t := by
        rwa [← EReal.coe_toReal hu_top (hg.isProper.ne_bot u), EReal.coe_le_coe_iff] at hgu_le
      rw [innerₗ_apply_apply, real_inner_comm] at hzx_w ⊢
      have hwx : w - u = (w - x) + ε • (y' - x) := by dsimp [u]; abel
      rw [hwx, inner_add_right, inner_smul_right, ← hgx_diff]
      linarith
    have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
      (x := u) (y := z) (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate u)
    rw [flip_innerₗ] at hrec
    exact hrec.2 hz_u
  let S : Set H := (fun y ↦ y - x) '' DStar
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hDStar_conv hy₁ hy₂ ha hb hab, ?_⟩
    calc a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y₁ - x) + b • (y₂ - x) := by rw [add_smul, smul_sub, smul_sub]; abel
  have h0S : (0 : H) ∈ S := ⟨x, hx_DStar, sub_self x⟩
  have hnegS : ∀ w ∈ S, ∃ ε : ℝ, 0 < ε ∧ (-ε) • w ∈ S := by
    rintro _ ⟨y', hy', rfl⟩
    obtain ⟨ε, hε, hmem⟩ := hseg y' hy'
    exact ⟨ε, hε, _, hmem, by simp only [sub_sub_cancel_left, neg_smul]⟩
  have h0_ri : (0 : H) ∈ intrinsicInterior ℝ S := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ S h0S, ?_⟩
    let V : Submodule ℝ H := (affineSpan ℝ S).direction
    let S_V : Set V := {v : V | (v : H) ∈ S}
    have hS_V_conv : Convex ℝ S_V := hS_conv.linear_preimage V.subtype
    have h0_V : (0 : V) ∈ S_V := h0S
    have hspan_top : Submodule.span ℝ S_V = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_dir : (v : H) ∈ vectorSpan ℝ S := by
        simpa only [V, direction_affineSpan] using v.2
      rw [vectorSpan_eq_span_of_zero_mem h0S] at hv_dir
      suffices h : ∀ u : H, u ∈ Submodule.span ℝ S →
          ∃ hu : u ∈ V, (⟨u, hu⟩ : V) ∈ Submodule.span ℝ S_V from (h v.1 hv_dir).2
      intro u hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        have hyV : y ∈ V := by
          change y ∈ (affineSpan ℝ S).direction
          rw [direction_affineSpan, vectorSpan_eq_span_of_zero_mem h0S]
          exact Submodule.subset_span hy
        exact ⟨hyV, Submodule.subset_span hy⟩
      | zero => exact ⟨zero_mem V, zero_mem _⟩
      | add _ _ _ _ ih₁ ih₂ => exact ⟨add_mem ih₁.1 ih₂.1, add_mem ih₁.2 ih₂.2⟩
      | smul a _ _ ih₁ => exact ⟨Submodule.smul_mem V a ih₁.1, Submodule.smul_mem _ a ih₁.2⟩
    let hli0 : LinearIndepOn ℝ id (∅ : Set V) := linearIndepOn_empty ℝ id
    let I : Set V := hli0.extend (Set.empty_subset S_V)
    have hI_sub : I ⊆ S_V := hli0.extend_subset (Set.empty_subset S_V)
    have hI_li : LinearIndepOn ℝ id I := hli0.linearIndepOn_extend (Set.empty_subset S_V)
    have hI_span : Submodule.span ℝ I = ⊤ :=
      (hli0.span_extend_eq_span (Set.empty_subset S_V)).trans (by simp [hspan_top])
    have hfin : Finite I := hI_li.finite
    let mB : ℕ := Nat.card I
    let eB : Fin mB ≃ I := (Finite.equivFinOfCardEq rfl).symm
    let vFam : Fin mB → V := fun k ↦ (eB k : V)
    have hv_li : LinearIndependent ℝ vFam := hI_li.comp eB eB.injective
    have hv_span : Submodule.span ℝ (Set.range vFam) = ⊤ := by
      have hrange : Set.range vFam = I := by
        ext u; simp only [vFam, Set.mem_range]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (eB k).2, fun hu ↦ ⟨eB.symm ⟨u, hu⟩, by simp⟩⟩
      rwa [hrange]
    let b : Module.Basis (Fin mB) ℝ V :=
      (Module.Basis.span hv_li).map (LinearEquiv.ofTop _ hv_span)
    have hb_mem : ∀ k : Fin mB, b k ∈ S_V := fun k ↦ by
      have hbk : b k = vFam k := by simp [b]
      rw [hbk]; exact hI_sub (eB k).2
    have hray : ∀ k : Fin mB, ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → t • b k ∈ S_V := by
      intro k
      obtain ⟨ε, hε, hε_mem⟩ := hnegS (b k : H) (hb_mem k)
      refine ⟨min 1 ε, lt_min zero_lt_one hε, fun t ht ↦ ?_⟩
      rcases le_total 0 t with ht0 | ht0
      · have ht1 : t ≤ 1 := (le_abs_self t).trans (ht.trans (min_le_left 1 ε))
        have hcomb := hS_V_conv h0_V (hb_mem k) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
        rwa [smul_zero, zero_add] at hcomb
      · have htε : -t ≤ ε := (neg_le_abs t).trans (ht.trans (min_le_right 1 ε))
        let a' : ℝ := -t / ε
        have hcomb := hS_V_conv h0_V (show (-ε) • b k ∈ S_V from hε_mem)
          (sub_nonneg.mpr ((div_le_one hε).mpr htε))
          (div_nonneg (neg_nonneg.mpr ht0) hε.le) (sub_add_cancel 1 a')
        rwa [smul_zero, zero_add, smul_smul,
          show a' * -ε = t by dsimp only [a']; field_simp [hε.ne']] at hcomb
    choose r hr_pos hr_mem using hray
    let rad : Option (Fin mB) → ℝ := fun o ↦ match o with | none => 1 | some k => r k
    let rMin : ℝ := Finset.univ.inf' ⟨none, Finset.mem_univ none⟩ rad
    have hrMin_pos : 0 < rMin :=
      (Finset.lt_inf'_iff ⟨none, Finset.mem_univ none⟩).2 fun o _ ↦ match o with
        | none => zero_lt_one | some k => hr_pos k
    let d : ℝ := (mB : ℝ) + 1
    have hd_pos : 0 < d := by positivity
    let δ : ℝ := rMin / d
    have hδ_pos : 0 < δ := div_pos hrMin_pos hd_pos
    let U_V : Set V := ⋂ k : Fin mB, (b.coord k).toContinuousLinearMap ⁻¹' Metric.ball 0 δ
    have hU_V_open : IsOpen U_V := isOpen_iInter_of_finite fun k ↦
      Metric.isOpen_ball.preimage (b.coord k).toContinuousLinearMap.continuous
    have h0_U_V : (0 : V) ∈ U_V := by
      simp only [U_V, Set.mem_iInter, Set.mem_preimage, map_zero, Metric.mem_ball,
        dist_zero_right, norm_zero]
      exact fun _ ↦ hδ_pos
    have hU_V_sub : U_V ⊆ S_V := by
      intro v hv
      simp only [U_V, Set.mem_iInter, Set.mem_preimage, LinearMap.coe_toContinuousLinearMap',
        Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hv
      let p : Option (Fin mB) → V := fun o ↦ match o with
        | none => 0 | some k => (d * b.coord k v) • b k
      let w : Option (Fin mB) → ℝ := fun _ ↦ d⁻¹
      have hw1 : ∑ o : Option (Fin mB), w o = 1 := by
        rw [Fintype.sum_option, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [w, d]; field_simp [hd_pos.ne']; ring
      have hp : ∀ o ∈ (Finset.univ : Finset (Option (Fin mB))), p o ∈ S_V := fun o _ ↦ match o with
        | none => h0_V
        | some k => hr_mem k (d * b.coord k v) <| by
          rw [abs_mul, abs_of_pos hd_pos]
          have h1 : d * |b.coord k v| ≤ d * δ := mul_le_mul_of_nonneg_left (hv k).le hd_pos.le
          have h2 : d * δ = rMin := by dsimp only [δ]; field_simp [hd_pos.ne']
          exact h1.trans (h2 ▸ Finset.inf'_le rad (Finset.mem_univ (some k)))
      have hsum : ∑ o : Option (Fin mB), w o • p o = v := by
        rw [Fintype.sum_option]
        simp only [w, p, smul_zero, zero_add, smul_smul]
        simp_rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul, b.coord_apply]
        exact b.sum_repr v
      rw [← hsum]
      exact hS_V_conv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) hw1 hp
    obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hU_V_open
    have h0_U : (0 : H) ∈ U := show (0 : V) ∈ Subtype.val ⁻¹' U from hU_pre.symm ▸ h0_U_V
    filter_upwards [hU_open.mem_nhds h0_U] with y hy hy_span
    have hy_dir : y ∈ V := by
      have hsub := AffineSubspace.vsub_mem_direction hy_span (subset_affineSpan ℝ S h0S)
      simpa only [V, vsub_eq_sub, sub_zero] using hsub
    exact hU_V_sub (show (⟨y, hy_dir⟩ : V) ∈ U_V from hU_pre ▸ hy)
  have heq_img : DStar = (fun w : H ↦ x + w) '' S := by
    ext u
    simp only [S, Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun hu ↦ ⟨u, hu, by abel⟩, fun ⟨w, hw, hwu⟩ ↦ by simpa [← hwu] using hw⟩
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at h0_ri ⊢
  refine ⟨subset_affineSpan ℝ DStar hx_DStar, ?_⟩
  have hcont : ContinuousAt (fun y : H ↦ y - x) x :=
    (continuous_id.sub continuous_const).continuousAt
  have hmap : Tendsto (fun y : H ↦ y - x) (𝓝 x) (𝓝 (0 : H)) := by
    simpa [sub_self] using hcont.tendsto
  filter_upwards [hmap.eventually h0_ri.2] with y hy hy_span
  have hy_sub_span : y - x ∈ affineSpan ℝ S := by
    have hdir : y - x ∈ (affineSpan ℝ DStar).direction :=
      AffineSubspace.vsub_mem_direction hy_span (subset_affineSpan ℝ DStar hx_DStar)
    have hdir_eq : (affineSpan ℝ DStar).direction = (affineSpan ℝ S).direction := by
      rw [direction_affineSpan, direction_affineSpan, heq_img, vectorSpan_def, vectorSpan_def]
      congr 1
      ext v
      simp only [Set.mem_vsub, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
        exact ⟨w₁, hw₁, w₂, hw₂, by simp [vsub_eq_sub]⟩
      · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        exact ⟨x + w₁, ⟨w₁, hw₁, rfl⟩, x + w₂, ⟨w₂, hw₂, rfl⟩, by simp [vsub_eq_sub]⟩
    rw [hdir_eq] at hdir
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ S h0S)
    simpa [vadd_eq_add, zero_add] using hmem
  obtain ⟨w, hw, hwx⟩ := hy hy_sub_span
  have hwy : w = y := by
    dsimp only at hwx
    calc w = (w - x) + x := (sub_add_cancel w x).symm
      _ = (y - x) + x := by rw [hwx]
      _ = y := sub_add_cancel y x
  exact hwy ▸ hw

/-- **Conjugate relative-interior reciprocity for polyhedral convex functions**:
`z ∈ ri ∂g(x)` if and only if `x ∈ ri ∂g*(z)`. -/
theorem mem_intrinsicInterior_subdifferential_iff_conj {g : H → EReal}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) {x z : H} :
    z ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g x) ↔
      x ∈ intrinsicInterior ℝ
        (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) := by
  constructor
  · exact mem_intrinsicInterior_subdiff_conj_of_mem_intrinsicInterior_subdiff hg
  · intro hx
    have hgStar := isPolyhedralConvexFun_fenchelConjugate hg
    have hz := mem_intrinsicInterior_subdiff_conj_of_mem_intrinsicInterior_subdiff hgStar hx
    rwa [hg.fenchelConjugate_fenchelConjugate] at hz

/-- If `z ∈ ri ∂g(x)`, then `M(x) = ri ∂g*(z)`. -/
theorem primalStratum_eq_intrinsicInterior_subdifferential_conj {g : H → EReal}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) {x z : H}
    (hz : z ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g x)) :
    primalStratum g x =
      intrinsicInterior ℝ
        (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) := by
  ext x'
  rw [mem_primalStratum_iff, ← mem_intrinsicInterior_subdifferential_iff_conj hg]
  constructor
  · intro heq; rwa [heq]
  · intro hz'
    have hx_conj : x ∈ TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) g) z := by
      have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
        (x := x) (y := z)
        (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate x)
      rw [flip_innerₗ] at hrec
      exact hrec.2 (intrinsicInterior_subset hz)
    have hx'_conj : x' ∈ TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) g) z := by
      have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
        (x := x') (y := z)
        (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate x')
      rw [flip_innerₗ] at hrec
      exact hrec.2 (intrinsicInterior_subset hz')
    exact subset_antisymm
      (subdifferential_subset_of_mem_intrinsicInterior_subdifferential hg hz' hx_conj)
      (subdifferential_subset_of_mem_intrinsicInterior_subdifferential hg hz hx'_conj)

/-- Dually, if `z ∈ ri ∂g(x)`, then `M*(z) = ri ∂g(x)`. -/
theorem dualStratum_eq_intrinsicInterior_subdifferential {g : H → EReal}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) {x z : H}
    (hz : z ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g x)) :
    dualStratum g z = intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g x) := by
  have hgStar := isPolyhedralConvexFun_fenchelConjugate hg
  have hx := (mem_intrinsicInterior_subdifferential_iff_conj hg).1 hz
  have h := primalStratum_eq_intrinsicInterior_subdifferential_conj hgStar hx
  have heq : primalStratum (TauCeti.fenchelConjugate (innerₗ H) g) z = dualStratum g z := rfl
  rw [← heq, h, hg.fenchelConjugate_fenchelConjugate]

/-- The positive tangent cone at any point in the relative interior of a set equals its
direction subspace `vectorSpan ℝ C`. -/
theorem posTangentConeAt_intrinsicInterior_eq {C : Set H} (_hC : Convex ℝ C) {y : H}
    (hy : y ∈ intrinsicInterior ℝ C) :
    posTangentConeAt (intrinsicInterior ℝ C) y = (vectorSpan ℝ C : Set H) := by
  ext d
  constructor
  · intro hd
    obtain ⟨c, w, hc_pos, _, hw, hmem⟩ :=
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hd
    have hV_closed : IsClosed (vectorSpan ℝ C : Set H) :=
      (vectorSpan ℝ C).isClosed_of_finiteDimensional
    refine hV_closed.mem_of_tendsto hw (Eventually.of_forall fun n ↦ ?_)
    have hyn : y + c n • w n ∈ affineSpan ℝ C :=
      subset_affineSpan ℝ C (intrinsicInterior_subset (hmem n))
    have hy_span : y ∈ affineSpan ℝ C := subset_affineSpan ℝ C (intrinsicInterior_subset hy)
    have hdir : (y + c n • w n) -ᵥ y ∈ (affineSpan ℝ C).direction :=
      AffineSubspace.vsub_mem_direction hyn hy_span
    rw [vsub_eq_sub, add_sub_cancel_left, direction_affineSpan] at hdir
    have hsmul := (vectorSpan ℝ C).smul_mem (c n)⁻¹ hdir
    rwa [smul_smul, inv_mul_cancel₀ (hc_pos n).ne', one_smul] at hsmul
  · intro hd
    have hy_ev := (TauCeti.mem_intrinsicInterior_iff_eventually.1 hy).2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hy_ev
    have hd_dir : d ∈ (affineSpan ℝ C).direction := by rwa [direction_affineSpan]
    have hy_span : y ∈ affineSpan ℝ C := subset_affineSpan ℝ C (intrinsicInterior_subset hy)
    let ε : ℝ := δ / (2 * (1 + ‖d‖))
    have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
    refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ≥0)) (c := id)
      (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < ⟨ε, hε_pos.le⟩ from hε_pos)] with t ht
    have ht_lt : (t : ℝ) < ε := ht.2
    have hyt_span : y + (t : ℝ) • d ∈ affineSpan ℝ C := by
      have h := AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ C).direction.smul_mem (t : ℝ) hd_dir) hy_span
      simpa [vadd_eq_add, add_comm] using h
    have hdist_half : ‖(t : ℝ) • d‖ < δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg t.coe_nonneg]
      have h1 : (t : ℝ) * (2 * (1 + ‖d‖)) < δ := (lt_div_iff₀ (by positivity)).1 ht_lt
      nlinarith [t.coe_nonneg, norm_nonneg d]
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨hyt_span, Metric.eventually_nhds_iff.2 ⟨δ / 2, half_pos hδ_pos, fun u hu hu_span ↦ ?_⟩⟩
    apply hδ _ hu_span
    rw [dist_eq_norm] at hu ⊢
    calc ‖u - y‖ = ‖(u - (y + (t : ℝ) • d)) + (t : ℝ) • d‖ := by congr 1; abel
      _ ≤ ‖u - (y + (t : ℝ) • d)‖ + ‖(t : ℝ) • d‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hu hdist_half
      _ = δ := add_halves δ

/-- **Remark 3.4, Similarities (Section 3, Eqs. (3.31)–(3.32) and stabilization)**:
for a polyhedral convex function `g : H → EReal` on a finite-dimensional real inner product space,
suppose the non-degeneracy condition `zBar := -∇f(xBar) ∈ ri ∂g(xBar)` holds and
`(y k, z k) ∈ gph ∂g` converges to `(xBar, zBar)`. Then for all sufficiently large `k`:
1. `z k ∈ ri ∂g(y k)` (Eq. (3.31));
2. `primalStratum g (y k) = primalStratum g xBar` and `dualStratum g (z k) = dualStratum g zBar`;
3. `(effectiveSubspace g (z k) : Set H) = posTangentConeAt (primalStratum g (y k)) (y k)`
   (Eq. (3.32));
4. `(effectiveSubspace g (z k) : Set H) = posTangentConeAt (primalStratum g xBar) xBar` and
   `effectiveSubspace g (z k) = effectiveSubspace g zBar`. -/
theorem remark34_similarities {f : H → ℝ} {g : H → EReal} {xBar : H}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g)
    (hnondeg : -gradient f xBar ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g xBar))
    {y z : ℕ → H}
    (hsub : ∀ᶠ k in atTop, z k ∈ TauCeti.subdifferential (innerₗ H) g (y k))
    (hy : Tendsto y atTop (𝓝 xBar)) (hz : Tendsto z atTop (𝓝 (-gradient f xBar))) :
    ∀ᶠ k in atTop,
      z k ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g (y k)) ∧
      primalStratum g (y k) = primalStratum g xBar ∧
      dualStratum g (z k) = dualStratum g (-gradient f xBar) ∧
      (effectiveSubspace g (z k) : Set H) = posTangentConeAt (primalStratum g (y k)) (y k) ∧
      (effectiveSubspace g (z k) : Set H) = posTangentConeAt (primalStratum g xBar) xBar ∧
      effectiveSubspace g (z k) = effectiveSubspace g (-gradient f xBar) := by
  set zBar : H := -gradient f xBar
  have hzBar_mem : zBar ∈ TauCeti.subdifferential (innerₗ H) g xBar :=
    intrinsicInterior_subset hnondeg
  have hxBar_top : g xBar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hzBar_mem
  have hgStar := isPolyhedralConvexFun_fenchelConjugate hg
  have hzBar_top : TauCeti.fenchelConjugate (innerₗ H) g zBar ≠ ⊤ :=
    TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hzBar_mem
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hg.exists_subdifferential_subset hxBar_top
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hgStar.exists_subdifferential_subset hzBar_top
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.1 (TauCeti.mem_intrinsicInterior_iff_eventually.1 hnondeg).2
  have hy_near : ∀ᶠ k in atTop, ‖y k - xBar‖ < r₁ := by
    filter_upwards [eventually_atTop.2 (Metric.tendsto_atTop.1 hy r₁ hr₁_pos)] with k hk
    simpa [dist_eq_norm] using hk
  have hz_near : ∀ᶠ k in atTop, ‖z k - zBar‖ < min r₂ (δ / 2) := by
    filter_upwards [eventually_atTop.2
      (Metric.tendsto_atTop.1 hz (min r₂ (δ / 2)) (lt_min hr₂_pos (half_pos hδ_pos)))] with k hk
    simpa [dist_eq_norm] using hk
  filter_upwards [hsub, hy_near, hz_near] with k hzk hyk hzk_dist
  have hzk_dist_r₂ : ‖z k - zBar‖ < r₂ := lt_of_lt_of_le hzk_dist (min_le_left _ _)
  have hzk_dist_δ : ‖z k - zBar‖ < δ / 2 := lt_of_lt_of_le hzk_dist (min_le_right _ _)
  have hyk_top : g (y k) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hzk
  have hzk_top : TauCeti.fenchelConjugate (innerₗ H) g (z k) ≠ ⊤ :=
    TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hzk
  have hsub_yk_le : TauCeti.subdifferential (innerₗ H) g (y k) ⊆
      TauCeti.subdifferential (innerₗ H) g xBar := hr₁ (y k) hyk_top hyk
  have hyk_in_conj : y k ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) g) (z k) := by
    have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := g)
      (x := y k) (y := z k)
      (by rw [flip_innerₗ]; exact congrFun hg.fenchelConjugate_fenchelConjugate _)
    rw [flip_innerₗ] at hrec
    exact hrec.2 hzk
  have hyk_in_conj_bar : y k ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) g) zBar := hr₂ (z k) hzk_top hzk_dist_r₂ hyk_in_conj
  have hsub_bar_le : TauCeti.subdifferential (innerₗ H) g xBar ⊆
      TauCeti.subdifferential (innerₗ H) g (y k) :=
    subdifferential_subset_of_mem_intrinsicInterior_subdifferential hg hnondeg hyk_in_conj_bar
  have hsub_eq : TauCeti.subdifferential (innerₗ H) g (y k) =
      TauCeti.subdifferential (innerₗ H) g xBar := subset_antisymm hsub_yk_le hsub_bar_le
  have hzk_in_bar : z k ∈ TauCeti.subdifferential (innerₗ H) g xBar := hsub_eq ▸ hzk
  have hzk_ri_bar : z k ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g xBar) := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ hzk_in_bar, Metric.eventually_nhds_iff.2
      ⟨δ / 2, half_pos hδ_pos, fun u hu hu_span ↦ hδ ?_ hu_span⟩⟩
    rw [dist_eq_norm] at hu ⊢
    calc ‖u - zBar‖ = ‖(u - z k) + (z k - zBar)‖ := by congr 1; abel
      _ ≤ ‖u - z k‖ + ‖z k - zBar‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hu hzk_dist_δ
      _ = δ := add_halves δ
  have hzk_ri : z k ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g (y k)) := by
    rwa [hsub_eq]
  have hprimal_eq : primalStratum g (y k) = primalStratum g xBar := by
    ext x'; simp [mem_primalStratum_iff, hsub_eq]
  have hdual_eq : dualStratum g (z k) = dualStratum g zBar := by
    rw [dualStratum_eq_intrinsicInterior_subdifferential hg hzk_ri_bar,
      dualStratum_eq_intrinsicInterior_subdifferential hg hnondeg]
  have hconj_eq : TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) (z k) =
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) zBar := by
    have hz_mem_dual : z k ∈ dualStratum g zBar := by
      rw [dualStratum_eq_intrinsicInterior_subdifferential hg hnondeg]; exact hzk_ri_bar
    exact hz_mem_dual
  have heff_eq : effectiveSubspace g (z k) = effectiveSubspace g zBar := by
    rw [effectiveSubspace_def, effectiveSubspace_def, hconj_eq]
  have hxBar_ri := (mem_intrinsicInterior_subdifferential_iff_conj hg).1 hnondeg
  have hyk_ri := (mem_intrinsicInterior_subdifferential_iff_conj hg).1 hzk_ri
  have hT_bar :
      posTangentConeAt (primalStratum g xBar) xBar = (effectiveSubspace g zBar : Set H) := by
    rw [primalStratum_eq_intrinsicInterior_subdifferential_conj hg hnondeg,
      posTangentConeAt_intrinsicInterior_eq (TauCeti.convex_subdifferential _ _ _) hxBar_ri,
      ← effectiveSubspace_def]
  have hT_yk :
      posTangentConeAt (primalStratum g (y k)) (y k) = (effectiveSubspace g (z k) : Set H) := by
    rw [primalStratum_eq_intrinsicInterior_subdifferential_conj hg hzk_ri,
      posTangentConeAt_intrinsicInterior_eq (TauCeti.convex_subdifferential _ _ _) hyk_ri,
      ← effectiveSubspace_def]
  refine ⟨hzk_ri, hprimal_eq, hdual_eq, hT_yk.symm, ?_, heff_eq⟩
  rw [hT_bar, heff_eq]

/-- **Remark 3.4, Similarities (Algorithm 1 specialization)**: for any sequence `(x, y, z)`
satisfying the approximation-step condition `IsApproxStep f g xBar η (x k) (y k) (z k)` with
`x k → xBar`, under `-∇f(xBar) ∈ ri ∂g(xBar)` all conclusions of `remark34_similarities` hold
eventually. -/
theorem remark34_similarities_newtonSeq {f : H → ℝ} {g : H → EReal} {xBar : H} {η : ℝ}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g)
    (hnondeg : -gradient f xBar ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g xBar))
    {x y z : ℕ → H} (hseq : IsEffectiveSubspaceNewtonSeq f g xBar η x y z)
    (hx : Tendsto x atTop (𝓝 xBar)) :
    ∀ᶠ k in atTop,
      z k ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ H) g (y k)) ∧
      primalStratum g (y k) = primalStratum g xBar ∧
      dualStratum g (z k) = dualStratum g (-gradient f xBar) ∧
      (effectiveSubspace g (z k) : Set H) = posTangentConeAt (primalStratum g (y k)) (y k) ∧
      (effectiveSubspace g (z k) : Set H) = posTangentConeAt (primalStratum g xBar) xBar ∧
      effectiveSubspace g (z k) = effectiveSubspace g (-gradient f xBar) := by
  simp only [isEffectiveSubspaceNewtonSeq_iff, isApproxStep_iff] at hseq
  have hsub : ∀ᶠ k in atTop, z k ∈ TauCeti.subdifferential (innerₗ H) g (y k) :=
    Eventually.of_forall fun k ↦ (hseq k).1.1
  have hnorm_zero : Tendsto (fun k ↦ η * ‖x k - xBar‖) atTop (𝓝 0) := by
    have hx_sub : Tendsto (fun k ↦ ‖x k - xBar‖) atTop (𝓝 0) := by
      simpa [sub_self, norm_zero] using (hx.sub (tendsto_const_nhds (x := xBar))).norm
    simpa [mul_zero] using tendsto_const_nhds.mul hx_sub
  have hy : Tendsto y atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_zero
      (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    have happrox := (hseq k).1.2
    linarith [norm_nonneg (z k - (-gradient f xBar))]
  have hz : Tendsto z atTop (𝓝 (-gradient f xBar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_zero
      (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    have happrox := (hseq k).1.2
    linarith [norm_nonneg (y k - xBar)]
  exact remark34_similarities hg hnondeg hsub hy hz

end FiniteDimStratification

end Remark34Similarities

end Papers.arxiv_2511_16514
