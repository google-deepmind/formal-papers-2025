module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ToricTopology.QuadricManifold
public import PaperLib.Combinatorics.SimplePolytope.Homeomorph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Moment-Angle Manifolds as Intersections of Quadrics (`arXiv:2503.00446`, Section 2)

Formalizes Section 2 (Examples 2.1, 2.3 and Definition 2.2; `main.tex`, lines 186–252) of
Erokhovets–Erokhovets under standard Lean axioms: Gale embeddings (`jPolytope`, `IsGaleMatrix`,
`exists_galeMatrix`), Example 2.1 (`stdSimplex`), Definition 2.2 radial maps and commutative
diagrams, and Example 2.3 equivariant `C^∞` diffeomorphisms onto `S^{2n+1}` and `S^n`.
Theorem 2.4 is formalized in `Papers.arxiv_2503_00446.MomentAngleNormalBundle`.

## Formalization notes

None in Section 2.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Bundle Filter Function Matrix Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

/-! ### 1. Affine embedding `j_P` and Gale matrix `C` -/

section GaleEmbedding
variable {F ι : Type*} {n : ℕ}

/-- Matrix `A` with rows `-P.normal f`, matching `a_f ⬝ᵥ x + b_f ≥ 0`. -/
def aMatrix (P : GeomHPolytope F n) : Matrix F (Fin n) ℝ := fun f j ↦ -P.normal f j
lemma aMatrix_def (P : GeomHPolytope F n) : aMatrix P = fun f j ↦ -P.normal f j := by rfl
@[simp] lemma aMatrix_apply (P : GeomHPolytope F n) (f : F) (j : Fin n) :
    aMatrix P f j = -P.normal f j := by rfl

lemma aMatrix_mulVec_add_bound (P : GeomHPolytope F n) (x : Fin n → ℝ) :
    aMatrix P *ᵥ x + P.bound = P.slack x := by
  ext f; simp only [Pi.add_apply, mulVec, dotProduct, aMatrix_apply, neg_mul,
    Finset.sum_neg_distrib, GeomHPolytope.slack_apply]; ring

theorem injective_aMatrix_mulVec [Fintype F] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) : Function.Injective (aMatrix P).mulVec := fun x y hxy ↦
  GeomHPolytope.injective_slack hP
    (by rw [← aMatrix_mulVec_add_bound P x, ← aMatrix_mulVec_add_bound P y, hxy])

/-- The matrix `aMatrix P` of a compact simple $H$-polytope in `ℝ^n` has rank `n`. -/
theorem rank_aMatrix_eq [Fintype F] {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    (aMatrix P).rank = n := by
  rw [(Matrix.rank_eq_card_iff_mulVec_injective (aMatrix P)).mpr (injective_aMatrix_mulVec hP),
    Fintype.card_fin]

/-- The affine embedding `j_P : (Fin n → ℝ) → (F → ℝ)` sending `x` to `P.slack x`. -/
def jPolytope (P : GeomHPolytope F n) (x : Fin n → ℝ) : F → ℝ := P.slack x
lemma jPolytope_def (P : GeomHPolytope F n) : jPolytope P = P.slack := by rfl
@[simp] lemma jPolytope_apply (P : GeomHPolytope F n) (x : Fin n → ℝ) :
    jPolytope P x = P.slack x := by rfl

/-- Bundled affine map realizing `jPolytope P`. -/
def jPolytopeAffineMap (P : GeomHPolytope F n) : (Fin n → ℝ) →ᵃ[ℝ] (F → ℝ) where
  toFun := jPolytope P
  linear := (aMatrix P).mulVecLin
  map_vadd' v x := by
    ext f; simp only [jPolytope_apply, vadd_eq_add, Pi.add_apply, Matrix.mulVecLin_apply,
      GeomHPolytope.slack_apply, mulVec, dotProduct, aMatrix_apply, neg_mul,
      Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib]; ring
lemma jPolytopeAffineMap_def (P : GeomHPolytope F n) :
    (jPolytopeAffineMap P : (Fin n → ℝ) → (F → ℝ)) = jPolytope P := by rfl
@[simp] lemma jPolytopeAffineMap_apply (P : GeomHPolytope F n) (x : Fin n → ℝ) :
    jPolytopeAffineMap P x = jPolytope P x := by rfl

theorem injective_jPolytope [Fintype F] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) : Function.Injective (jPolytope P) :=
  GeomHPolytope.injective_slack hP
theorem isClosedEmbedding_jPolytope [Fintype F] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) : IsClosedEmbedding (jPolytope P) :=
  GeomHPolytope.isClosedEmbedding_slack hP

/-- The image `jPolytope P '' P.carrier` equals `jPolytope P '' univ ∩ ℝ^F_{≥ 0}`. -/
theorem jPolytope_image_inter_nonneg (P : GeomHPolytope F n) :
    jPolytope P '' Set.univ ∩ {y : F → ℝ | ∀ f, 0 ≤ y f} = P.slack '' P.carrier := by
  ext y; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq,
    jPolytope_apply]
  exact ⟨fun ⟨⟨x, hxy⟩, hy⟩ ↦ ⟨x, GeomHPolytope.slack_nonneg_iff_mem_carrier.mp (hxy ▸ hy), hxy⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hxy⟩, hxy ▸ GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hx⟩⟩

/-- Gale matrix condition for `C : Matrix ι F ℝ` and `P : GeomHPolytope F n`. -/
structure IsGaleMatrix [Fintype F] [Fintype ι] (P : GeomHPolytope F n)
    (C : Matrix ι F ℝ) : Prop where
  card_rows : Fintype.card ι = Fintype.card F - n
  mul_aMatrix : C * aMatrix P = 0
  rank_eq : C.rank = Fintype.card F - n

theorem isGaleMatrix_iff [Fintype F] [Fintype ι] {P : GeomHPolytope F n} {C : Matrix ι F ℝ} :
    IsGaleMatrix P C ↔
      Fintype.card ι = Fintype.card F - n ∧ C * aMatrix P = 0 ∧ C.rank = Fintype.card F - n :=
  ⟨fun h ↦ ⟨h.card_rows, h.mul_aMatrix, h.rank_eq⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Equivalence between `IsGaleMatrix P C` and `C * aMatrix P = 0` with
linearly independent rows. -/
theorem isGaleMatrix_iff_linearIndependent [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    {C : Matrix ι F ℝ} :
    IsGaleMatrix P C ↔
      Fintype.card ι = Fintype.card F - n ∧ C * aMatrix P = 0 ∧ LinearIndependent ℝ C.row := by
  rw [isGaleMatrix_iff]
  refine ⟨?_, fun ⟨hc, hm, hli⟩ ↦ ⟨hc, hm, hli.rank_matrix.trans hc⟩⟩
  rintro ⟨hc, hm, hr⟩; refine ⟨hc, hm, Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_⟩
  have hinj : Function.Injective Cᵀ.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective Cᵀ).mp (by rw [Matrix.rank_transpose, hr, hc])
  have hm0 : Cᵀ *ᵥ g = 0 := by ext f; simpa [mulVec, dotProduct, mul_comm] using congr_fun hg f
  exact congr_fun (hinj (hm0.trans (Matrix.mulVec_zero Cᵀ).symm)) k

theorem IsGaleMatrix.linearIndependent_rows [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C) : LinearIndependent ℝ C.row :=
  (isGaleMatrix_iff_linearIndependent.mp hC).2.2

theorem IsGaleMatrix.surjective_mulVec [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C) : Function.Surjective C.mulVec := fun y ↦ by
  have htop : LinearMap.range C.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hC.rank_eq, ← hC.card_rows,
      Module.finrank_pi])
  exact LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)

/-- Every compact simple $H$-polytope `P : GeomHPolytope F n` admits a Gale matrix `C`. -/
theorem exists_galeMatrix [Fintype F] {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    ∃ C : Matrix (Fin (Fintype.card F - n)) F ℝ, IsGaleMatrix P C := by
  classical
  let K : Submodule ℝ (F → ℝ) := LinearMap.ker (aMatrix P)ᵀ.mulVecLin
  have hdr : Module.finrank ℝ (LinearMap.range (aMatrix P)ᵀ.mulVecLin) = n := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose,
      rank_aMatrix_eq hP]
  have hds := LinearMap.finrank_range_add_finrank_ker (aMatrix P)ᵀ.mulVecLin
  rw [hdr, Module.finrank_pi] at hds; have hle := GeomHPolytope.dim_le_card_facets hP
  have hdK : Module.finrank ℝ K = Fintype.card F - n := by
    change n + Module.finrank ℝ K = Fintype.card F at hds; omega
  let b := Module.finBasisOfFinrankEq ℝ K hdK
  let C : Matrix (Fin (Fintype.card F - n)) F ℝ := fun k f ↦ (b k : F → ℝ) f
  refine ⟨C, isGaleMatrix_iff_linearIndependent.mpr
    ⟨Fintype.card_fin _, ?_, b.linearIndependent.map' K.subtype K.ker_subtype⟩⟩
  ext k j; have hm := congr_fun (LinearMap.mem_ker.mp (b k).2) j
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
    Matrix.transpose_apply] at hm
  rw [Matrix.mul_apply, Matrix.zero_apply, ← hm]
  exact Finset.sum_congr rfl fun f _ ↦ mul_comm _ _

theorem IsGaleMatrix.range_aMatrix_eq_ker [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C) :
    LinearMap.range (aMatrix P).mulVecLin = LinearMap.ker C.mulVecLin := by
  have hsub : LinearMap.range (aMatrix P).mulVecLin ≤ LinearMap.ker C.mulVecLin := by
    rintro y ⟨x, rfl⟩; simp [Matrix.mulVec_mulVec, hC.mul_aMatrix]
  have hr : Module.finrank ℝ (LinearMap.range (aMatrix P).mulVecLin) = n := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, rank_aMatrix_eq hP]
  have hcr : Module.finrank ℝ (LinearMap.range C.mulVecLin) = Fintype.card F - n := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hC.rank_eq]
  have hsum := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [hcr, Module.finrank_pi] at hsum; have hle := GeomHPolytope.dim_le_card_facets hP
  exact Submodule.eq_of_le_of_finrank_eq hsub (by omega)

/-- Gale-matrix characterization of `P.slack '' P.carrier`. -/
theorem slack_image_eq_of_isGaleMatrix [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C) :
    P.slack '' P.carrier =
      {y : F → ℝ | (∀ f, 0 ≤ y f) ∧ ∀ k, ∑ f, C k f * y f = ∑ f, C k f * P.bound f} := by
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hx, fun k ↦ ?_⟩
    have hm : C *ᵥ (P.slack x - P.bound) = 0 := by
      rw [← aMatrix_mulVec_add_bound P x, add_sub_cancel_right, Matrix.mulVec_mulVec,
        hC.mul_aMatrix, Matrix.zero_mulVec]
    simpa [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using congr_fun hm k
  · rintro ⟨hy_nn, hy_eq⟩
    have hker : y - P.bound ∈ LinearMap.ker C.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext k
      simpa [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hy_eq k
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp ((hC.range_aMatrix_eq_ker hP).symm ▸ hker)
    have hsl : P.slack x = y := by
      rw [← aMatrix_mulVec_add_bound P x, Matrix.mulVecLin_apply] at *; rw [hx, sub_add_cancel]
    exact ⟨x, GeomHPolytope.slack_nonneg_iff_mem_carrier.mp (hsl ▸ hy_nn), hsl⟩

theorem jPolytope_image_eq_of_isGaleMatrix [Fintype F] [Fintype ι] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {C : Matrix ι F ℝ} (hC : IsGaleMatrix P C) :
    jPolytope P '' P.carrier =
      {y : F → ℝ | (∀ f, 0 ≤ y f) ∧ ∀ k, ∑ f, C k f * y f = ∑ f, C k f * P.bound f} :=
  slack_image_eq_of_isGaleMatrix hP hC
end GaleEmbedding

/-! ### 2. Example 2.1: Standard simplex -/

section Example21

/-- Explicit `(1 × (n + 1))` Gale matrix `C = (1, ..., 1)` for `GeomHPolytope.stdSimplex n`. -/
def simplexGaleMatrix (n : ℕ) : Matrix (Fin 1) (Fin (n + 1)) ℝ := fun _ _ ↦ 1
lemma simplexGaleMatrix_def (n : ℕ) : simplexGaleMatrix n = fun _ _ ↦ 1 := by rfl
@[simp] lemma simplexGaleMatrix_apply (n : ℕ) (k : Fin 1) (f : Fin (n + 1)) :
    simplexGaleMatrix n k f = 1 := by rfl

/-- `simplexGaleMatrix n` is a Gale matrix for `GeomHPolytope.stdSimplex n`. -/
theorem isGaleMatrix_stdSimplex (n : ℕ) :
    IsGaleMatrix (GeomHPolytope.stdSimplex n) (simplexGaleMatrix n) := by
  refine isGaleMatrix_iff_linearIndependent.mpr ⟨by simp, ?_, ?_⟩
  · ext k j; simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Pi.single_apply]
  · rw [Fintype.linearIndependent_iff]; intro g hg k
    simpa [Fin.eq_zero k] using congr_fun hg 0

/-- The slack image `(stdSimplex n).slack '' (stdSimplex n).carrier` is the regular
`n`-simplex. -/
theorem stdSimplex_slack_image (n : ℕ) :
    (GeomHPolytope.stdSimplex n).slack '' (GeomHPolytope.stdSimplex n).carrier =
      {y : Fin (n + 1) → ℝ | (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1} := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; refine ⟨GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hx, ?_⟩
    rw [Fin.sum_univ_castSucc]; simp [GeomHPolytope.slack_apply, dotProduct, Pi.single_apply]
  · rintro ⟨hy_nn, hy_sum⟩; let x : Fin n → ℝ := fun j ↦ y j.castSucc
    have hx_sum : ∑ j : Fin n, x j ≤ 1 := by
      rw [Fin.sum_univ_castSucc] at hy_sum; linarith [hy_nn (Fin.last n)]
    refine ⟨x, GeomHPolytope.mem_stdSimplex_carrier_iff.mpr ⟨fun j ↦ hy_nn j.castSucc, hx_sum⟩,
      funext fun f ↦ ?_⟩
    cases f using Fin.lastCases with
    | last =>
      rw [Fin.sum_univ_castSucc] at hy_sum
      simp [GeomHPolytope.slack_apply, dotProduct, x]; linarith
    | cast j => simp [GeomHPolytope.slack_apply, dotProduct, Pi.single_apply, x]
end Example21

/-! ### 3. Definition 2.2 & Commutative Diagram -/

section Definition22
variable {F : Type*} {n : ℕ}

/-- Ambient complex radial map `ρ(z)_f = ‖z f‖ ^ 2`. -/
def rhoComplex (z : F → ℂ) (f : F) : ℝ := ‖z f‖ ^ 2
lemma rhoComplex_def (z : F → ℂ) : rhoComplex z = fun f ↦ ‖z f‖ ^ 2 := by rfl
@[simp] lemma rhoComplex_apply (z : F → ℂ) (f : F) : rhoComplex z f = ‖z f‖ ^ 2 := by rfl
theorem continuous_rhoComplex : Continuous (rhoComplex (F := F)) :=
  continuous_pi fun f ↦ (continuous_norm.comp (continuous_apply f)).pow 2
theorem contDiff_rhoComplex [Fintype F] : ContDiff ℝ ∞ (rhoComplex (F := F)) :=
  contDiff_pi.mpr fun f ↦ (contDiff_apply ℝ (fun _ : F ↦ ℂ) f).norm_sq ℝ

/-- Ambient real radial map `ρ(u)_f = (u f) ^ 2`. -/
def rhoReal (u : F → ℝ) (f : F) : ℝ := (u f) ^ 2
lemma rhoReal_def (u : F → ℝ) : rhoReal u = fun f ↦ (u f) ^ 2 := by rfl
@[simp] lemma rhoReal_apply (u : F → ℝ) (f : F) : rhoReal u f = (u f) ^ 2 := by rfl
theorem continuous_rhoReal : Continuous (rhoReal (F := F)) :=
  continuous_pi fun f ↦ (continuous_apply f).pow 2
theorem contDiff_rhoReal [Fintype F] : ContDiff ℝ ∞ (rhoReal (F := F)) :=
  contDiff_pi.mpr fun f ↦ (contDiff_apply ℝ (fun _ : F ↦ ℝ) f).pow 2
theorem rhoComplex_ofReal (u : F → ℝ) : rhoComplex (fun f ↦ (u f : ℂ)) = rhoReal u := by
  ext f; simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `P.quadricComplexMomentAngleSet = rhoComplex ⁻¹' (P.slack '' P.carrier)`. -/
theorem quadricComplexMomentAngleSet_eq_preimage (P : GeomHPolytope F n) :
    P.quadricComplexMomentAngleSet = rhoComplex ⁻¹' (P.slack '' P.carrier) := by
  ext z; simp only [GeomHPolytope.mem_quadricComplexMomentAngleSet_iff, Set.mem_preimage,
    Set.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, funext fun f ↦ (h f).symm⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, fun f ↦ (congr_fun h f).symm⟩⟩

/-- `P.quadricRealMomentAngleSet = rhoReal ⁻¹' (P.slack '' P.carrier)`. -/
theorem quadricRealMomentAngleSet_eq_preimage (P : GeomHPolytope F n) :
    P.quadricRealMomentAngleSet = rhoReal ⁻¹' (P.slack '' P.carrier) := by
  ext u; simp only [GeomHPolytope.mem_quadricRealMomentAngleSet_iff, Set.mem_preimage,
    Set.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, funext fun f ↦ (h f).symm⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, fun f ↦ (congr_fun h f).symm⟩⟩

theorem mem_quadricRealMomentAngleSet_iff_complex (P : GeomHPolytope F n) (u : F → ℝ) :
    u ∈ P.quadricRealMomentAngleSet ↔ (fun f ↦ (u f : ℂ)) ∈ P.quadricComplexMomentAngleSet := by
  rw [quadricRealMomentAngleSet_eq_preimage, quadricComplexMomentAngleSet_eq_preimage,
    Set.mem_preimage, Set.mem_preimage, rhoComplex_ofReal]

private def unitToCircleFun (ε : ℤˣ) : Circle :=
  ⟨((ε : ℤ) : ℂ), by
    have h : |((ε : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or ε with h | h <;> simp [h]
    simpa [Submonoid.unitSphere, ← Complex.ofReal_intCast] using h⟩

/-- Canonical embedding `ℤˣ ↪ Circle` sending `±1` to `(±1 : ℂ)`. -/
def unitToCircle : ℤˣ →* Circle where
  toFun := unitToCircleFun
  map_one' := Subtype.ext (by simp [unitToCircleFun])
  map_mul' a b := Subtype.ext <| by
    have hm := (Circle.coe_mul (unitToCircleFun a) (unitToCircleFun b)).symm
    simpa [unitToCircleFun, Units.val_mul, Int.cast_mul] using hm
@[simp] lemma coe_unitToCircle (ε : ℤˣ) : (unitToCircle ε : ℂ) = ((ε : ℤ) : ℂ) := by rfl
theorem injective_unitToCircle : Function.Injective unitToCircle := fun _ _ h ↦
  Units.ext (Int.cast_injective (α := ℂ) (congrArg Subtype.val h))

/-- Coordinatewise embedding `(F → ℤˣ) ↪ (F → Circle)`. -/
def unitsFunToCircleFun : (F → ℤˣ) →* (F → Circle) where
  toFun ε f := unitToCircle (ε f)
  map_one' := funext fun _ ↦ map_one unitToCircle
  map_mul' ε₁ ε₂ := funext fun f ↦ map_mul unitToCircle (ε₁ f) (ε₂ f)
lemma unitsFunToCircleFun_def (ε : F → ℤˣ) :
    unitsFunToCircleFun ε = fun f ↦ unitToCircle (ε f) := by rfl
@[simp] lemma unitsFunToCircleFun_apply (ε : F → ℤˣ) (f : F) :
    unitsFunToCircleFun ε f = unitToCircle (ε f) := by rfl
theorem injective_unitsFunToCircleFun : Function.Injective (unitsFunToCircleFun (F := F)) :=
  fun _ _ h ↦ funext fun f ↦ injective_unitToCircle (congr_fun h f)

/-- Ambient coordinatewise `(F → Circle)`-action on `F → ℂ`. -/
def circleAction (t : F → Circle) (z : F → ℂ) : F → ℂ := fun f ↦ (t f : ℂ) * z f
lemma circleAction_def (t : F → Circle) (z : F → ℂ) :
    circleAction t z = fun f ↦ (t f : ℂ) * z f := by rfl
@[simp] lemma circleAction_apply (t : F → Circle) (z : F → ℂ) (f : F) :
    circleAction t z f = (t f : ℂ) * z f := by rfl
@[simp] theorem rhoComplex_circleAction (t : F → Circle) (z : F → ℂ) :
    rhoComplex (circleAction t z) = rhoComplex z := by ext f; simp [Circle.norm_coe]

/-- Ambient coordinatewise `(F → ℤˣ)`-action on `F → ℝ`. -/
def signAction (ε : F → ℤˣ) (u : F → ℝ) : F → ℝ := fun f ↦ ((ε f : ℤ) : ℝ) * u f
lemma signAction_def (ε : F → ℤˣ) (u : F → ℝ) :
    signAction ε u = fun f ↦ ((ε f : ℤ) : ℝ) * u f := by rfl
@[simp] lemma signAction_apply (ε : F → ℤˣ) (u : F → ℝ) (f : F) :
    signAction ε u f = ((ε f : ℤ) : ℝ) * u f := by rfl
@[simp] theorem rhoReal_signAction (ε : F → ℤˣ) (u : F → ℝ) :
    rhoReal (signAction ε u) = rhoReal u := by
  ext f; simp only [rhoReal_apply, signAction_apply, mul_pow]
  rcases Int.units_eq_one_or (ε f) with h | h <;> simp [h]

theorem circleAction_unitsFunToCircleFun_ofReal (ε : F → ℤˣ) (u : F → ℝ) :
    circleAction (unitsFunToCircleFun ε) (fun f ↦ (u f : ℂ)) =
      fun f ↦ (signAction ε u f : ℂ) := by ext f; simp
theorem val_smul_quadricComplex (P : GeomHPolytope F n) (t : F → Circle)
    (z : P.QuadricComplexMomentAngle) :
    ((t • z : P.QuadricComplexMomentAngle) : F → ℂ) = circleAction t (z : F → ℂ) :=
  funext (GeomHPolytope.smul_quadricComplex_val t z)
theorem val_smul_quadricReal (P : GeomHPolytope F n) (ε : F → ℤˣ) (u : P.QuadricRealMomentAngle) :
    ((ε • u : P.QuadricRealMomentAngle) : F → ℝ) = signAction ε (u : F → ℝ) :=
  funext (GeomHPolytope.smul_quadricReal_val ε u)
theorem realToComplexQuadric_smul (P : GeomHPolytope F n) (ε : F → ℤˣ)
    (u : P.QuadricRealMomentAngle) :
    P.realToComplexQuadric (ε • u) = unitsFunToCircleFun ε • P.realToComplexQuadric u := by
  ext f; simp

/-- Commutative diagram (Definition 2.2), complex square. -/
theorem diagram_complex_comm [Fintype F] {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    (z : P.QuadricComplexMomentAngle) :
    rhoComplex (z : F → ℂ) = jPolytope P (P.complexOrbitProj hP z).1 :=
  funext fun f ↦ (GeomHPolytope.slack_complexOrbitProj hP z f).symm
theorem diagram_complex_comp_comm [Fintype F] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) :
    rhoComplex ∘ (fun z : P.QuadricComplexMomentAngle ↦ (z.1 : F → ℂ)) =
      jPolytope P ∘ Subtype.val ∘ P.complexOrbitProj hP := funext (diagram_complex_comm hP)

/-- Commutative diagram (Definition 2.2), real square. -/
theorem diagram_real_comm [Fintype F] {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    (u : P.QuadricRealMomentAngle) :
    rhoReal (u : F → ℝ) = jPolytope P (P.realOrbitProj hP u).1 :=
  funext fun f ↦ (GeomHPolytope.slack_realOrbitProj hP u f).symm
theorem diagram_real_comp_comm [Fintype F] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) :
    rhoReal ∘ (fun u : P.QuadricRealMomentAngle ↦ (u.1 : F → ℝ)) =
      jPolytope P ∘ Subtype.val ∘ P.realOrbitProj hP := funext (diagram_real_comm hP)

/-- Commutative diagram (Definition 2.2), real-to-complex compatibility. -/
theorem diagram_realToComplex_ambient (P : GeomHPolytope F n) (u : P.QuadricRealMomentAngle) :
    ((P.realToComplexQuadric u : P.QuadricComplexMomentAngle) : F → ℂ) =
      fun f ↦ ((u : F → ℝ) f : ℂ) := funext (GeomHPolytope.realToComplexQuadric_val P u)
theorem diagram_realToComplex_orbitProj [Fintype F] {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (u : P.QuadricRealMomentAngle) :
    P.complexOrbitProj hP (P.realToComplexQuadric u) = P.realOrbitProj hP u :=
  GeomHPolytope.complexOrbitProj_realToComplexQuadric hP u
theorem diagram_realToComplex_rho (P : GeomHPolytope F n) (u : P.QuadricRealMomentAngle) :
    rhoComplex (P.realToComplexQuadric u : F → ℂ) = rhoReal (u : F → ℝ) := by
  rw [diagram_realToComplex_ambient, rhoComplex_ofReal]
end Definition22

/-! ### 4. Example 2.3: Spheres for the standard simplex -/

section Example23

/-- Coordinate pairing equivalence `(Fin (n + 1) × Fin 2) ≃ Fin (2 * (n + 1))`. -/
def complexSplitIndex (n : ℕ) : Fin (n + 1) × Fin 2 ≃ Fin (2 * (n + 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm (n + 1) 2))

/-- Standard `ℝ`-linear isomorphism
`(Fin (n + 1) → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * (n + 1)))`. -/
def complexToRealEuclidean (n : ℕ) :
    (Fin (n + 1) → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * (n + 1))) :=
  ({ toFun := fun z ↦ WithLp.toLp 2 fun k ↦
      match (complexSplitIndex n).symm k with | (f, 0) => (z f).re | (f, 1) => (z f).im
     invFun := fun w f ↦ ⟨w (complexSplitIndex n (f, 0)), w (complexSplitIndex n (f, 1))⟩
     left_inv := fun _ ↦ by ext f; simp
     right_inv := fun w ↦ by
       ext k; dsimp only [PiLp.toLp_apply]; generalize h : (complexSplitIndex n).symm k = p
       have hk : complexSplitIndex n p = k := by rw [← h, Equiv.apply_symm_apply]
       rcases p with ⟨f, j⟩; fin_cases j <;> simp [← hk]
     map_add' := fun _ _ ↦ by
       ext k; rcases h : (complexSplitIndex n).symm k with ⟨f, j⟩; fin_cases j <;> simp [h]
     map_smul' := fun _ _ ↦ by
       ext k; rcases h : (complexSplitIndex n).symm k with ⟨f, j⟩; fin_cases j <;> simp [h] } :
    (Fin (n + 1) → ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * (n + 1)))).toContinuousLinearEquiv
@[simp] lemma complexToRealEuclidean_symm_apply (n : ℕ)
    (w : EuclideanSpace ℝ (Fin (2 * (n + 1)))) (f : Fin (n + 1)) :
    (complexToRealEuclidean n).symm w f =
      ⟨w (complexSplitIndex n (f, 0)), w (complexSplitIndex n (f, 1))⟩ := by rfl

private lemma complexToRealEuclidean_norm_sq (n : ℕ) (z : Fin (n + 1) → ℂ) :
    ‖complexToRealEuclidean n z‖ ^ 2 = ∑ f : Fin (n + 1), ‖z f‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_equiv (complexSplitIndex n).symm _
    (fun p ↦ (complexToRealEuclidean n z (complexSplitIndex n p)) ^ 2)
    fun k ↦ by simp [Real.norm_eq_abs, sq_abs], Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Fin.sum_univ_two]
  have h0 : complexToRealEuclidean n z (complexSplitIndex n (f, 0)) = (z f).re := by
    dsimp [complexToRealEuclidean]; simp
  have h1 : complexToRealEuclidean n z (complexSplitIndex n (f, 1)) = (z f).im := by
    dsimp [complexToRealEuclidean]; simp
  rw [h0, h1, sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

private lemma mem_sphere_complexToRealEuclidean_iff {n : ℕ} (z : Fin (n + 1) → ℂ) :
    complexToRealEuclidean n z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1)))) 1 ↔
      z ∈ (GeomHPolytope.stdSimplex n).quadricComplexMomentAngleSet := by
  rw [Metric.mem_sphere, dist_zero_right, quadricComplexMomentAngleSet_eq_preimage,
    Set.mem_preimage, stdSimplex_slack_image]; simp only [Set.mem_ofPred_eq, rhoComplex_apply]
  refine ⟨fun h ↦ ⟨fun _ ↦ sq_nonneg _, by rw [← complexToRealEuclidean_norm_sq, h, one_pow]⟩,
    fun ⟨_, h⟩ ↦ by nlinarith [norm_nonneg (complexToRealEuclidean n z),
      show ‖complexToRealEuclidean n z‖ ^ 2 = 1 by rw [complexToRealEuclidean_norm_sq, h]]⟩

private lemma mem_sphere_realEuclidean_iff {n : ℕ} (u : Fin (n + 1) → ℝ) :
    WithLp.toLp 2 u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↔
      u ∈ (GeomHPolytope.stdSimplex n).quadricRealMomentAngleSet := by
  rw [Metric.mem_sphere, dist_zero_right, quadricRealMomentAngleSet_eq_preimage,
    Set.mem_preimage, stdSimplex_slack_image]; simp only [Set.mem_ofPred_eq, rhoReal_apply]
  have hns : ‖WithLp.toLp 2 u‖ ^ 2 = ∑ j : Fin (n + 1), (u j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]
  refine ⟨fun h ↦ ⟨fun _ ↦ sq_nonneg _, by rw [← hns, h, one_pow]⟩, fun ⟨_, hs⟩ ↦ by
    nlinarith [norm_nonneg (WithLp.toLp 2 u), show ‖WithLp.toLp 2 u‖ ^ 2 = 1 by rw [hns, hs]]⟩

/-- Coordinatewise torus action of `Fin (n + 1) → Circle` on `S^{2n+1} ⊂ ℝ^{2(n+1)}`. -/
def torusActComplexSphere {n : ℕ} (t : Fin (n + 1) → Circle)
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1)))) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1)))) 1 :=
  ⟨complexToRealEuclidean n (circleAction t ((complexToRealEuclidean n).symm w.1)), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖complexToRealEuclidean n
        (circleAction t ((complexToRealEuclidean n).symm w.1))‖ ^ 2 = 1 := by
      rw [complexToRealEuclidean_norm_sq]; simp_rw [circleAction_apply, norm_mul, Circle.norm_coe,
        one_mul, ← complexToRealEuclidean_norm_sq, ContinuousLinearEquiv.apply_symm_apply,
        mem_sphere_zero_iff_norm.mp w.2, one_pow]
    nlinarith [norm_nonneg (complexToRealEuclidean n
      (circleAction t ((complexToRealEuclidean n).symm w.1)))]⟩
@[simp] lemma torusActComplexSphere_coe {n : ℕ} (t : Fin (n + 1) → Circle)
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1)))) 1) :
    (torusActComplexSphere t w : EuclideanSpace ℝ (Fin (2 * (n + 1)))) =
      complexToRealEuclidean n (circleAction t ((complexToRealEuclidean n).symm w.1)) := by rfl

/-- Coordinatewise sign-change action of `Fin a → ℤˣ` on `S^{a-1} ⊂ ℝ^a`. -/
def signActSphere {a : ℕ} (ε : Fin a → ℤˣ) (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin a)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin a)) 1 :=
  ⟨WithLp.toLp 2 (signAction ε w.1), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (signAction ε w.1)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [signAction_apply, norm_mul, Real.norm_eq_abs]
      have hc : ∀ j : Fin a, (|((ε j : ℤ) : ℝ)| * |w.1 j|) ^ 2 = ‖w.1 j‖ ^ 2 := fun j ↦ by
        rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun j _ ↦ hc j, ← EuclideanSpace.norm_sq_eq,
        mem_sphere_zero_iff_norm.mp w.2, one_pow]
    nlinarith [norm_nonneg (WithLp.toLp 2 (signAction ε w.1))]⟩
@[simp] lemma signActSphere_coe {a : ℕ} (ε : Fin a → ℤˣ)
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin a)) 1) (j : Fin a) :
    (signActSphere ε w : EuclideanSpace ℝ (Fin a)) j = ((ε j : ℤ) : ℝ) * w.1 j := by rfl

/-- Equivariant `(Fin (n + 1) → Circle)` `C^∞` diffeomorphism
`(stdSimplex n).QuadricComplexMomentAngle ≃ₘ^∞ S^{2n+1}` for `0 < n`. -/
def stdSimplexQuadricComplexDiffeomorph (n : ℕ) (hn : 0 < n) :
    let : Fact (GeomHPolytope.stdSimplex n).IsCompactSimpleHPolytope :=
      ⟨GeomHPolytope.isCompactSimpleHPolytope_stdSimplex n hn⟩
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * (n + 1)))) = (2 * n + 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    (GeomHPolytope.stdSimplex n).QuadricComplexMomentAngle ≃ₘ^∞⟮
      𝓡 (Fintype.card (Fin (n + 1)) + n), 𝓡 (2 * n + 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1)))) 1 := by
  let : Fact (GeomHPolytope.stdSimplex n).IsCompactSimpleHPolytope :=
    ⟨GeomHPolytope.isCompactSimpleHPolytope_stdSimplex n hn⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * (n + 1)))) = (2 * n + 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  exact
    { toFun := fun z ↦ ⟨complexToRealEuclidean n z.1,
        (mem_sphere_complexToRealEuclidean_iff z.1).mpr z.2⟩
      invFun := fun w ↦ ⟨(complexToRealEuclidean n).symm w.1,
        (mem_sphere_complexToRealEuclidean_iff _).mp (by simp)⟩
      left_inv := fun z ↦ Subtype.ext ((complexToRealEuclidean n).symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext ((complexToRealEuclidean n).apply_symm_apply w.1)
      contMDiff_toFun := ContMDiff.codRestrict_sphere
        ((complexToRealEuclidean n).contDiff.contMDiff.comp
          (GeomHPolytope.isSmoothEmbedding_quadricComplex_val
            (GeomHPolytope.stdSimplex n)).contMDiff) _
      contMDiff_invFun := by
        rw [GeomHPolytope.contMDiff_quadricComplex_iff (GeomHPolytope.stdSimplex n) le_rfl]
        exact (complexToRealEuclidean n).symm.contDiff.contMDiff.comp
          (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (2 * (n + 1)))) (n := 2 * n + 1)) }
@[simp] lemma stdSimplexQuadricComplexDiffeomorph_apply (n : ℕ) (hn : 0 < n)
    (z : (GeomHPolytope.stdSimplex n).QuadricComplexMomentAngle) :
    (stdSimplexQuadricComplexDiffeomorph n hn z : EuclideanSpace ℝ (Fin (2 * (n + 1)))) =
      complexToRealEuclidean n z.1 := by rfl
theorem stdSimplexQuadricComplexDiffeomorph_equivariant (n : ℕ) (hn : 0 < n)
    (t : Fin (n + 1) → Circle) (z : (GeomHPolytope.stdSimplex n).QuadricComplexMomentAngle) :
    let : Fact (GeomHPolytope.stdSimplex n).IsCompactSimpleHPolytope :=
      ⟨GeomHPolytope.isCompactSimpleHPolytope_stdSimplex n hn⟩
    let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * (n + 1)))) = (2 * n + 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    stdSimplexQuadricComplexDiffeomorph n hn (t • z) =
      torusActComplexSphere t (stdSimplexQuadricComplexDiffeomorph n hn z) :=
  Subtype.ext (by simp [val_smul_quadricComplex])

/-- Equivariant `(Fin (n + 1) → ℤˣ)` `C^∞` diffeomorphism
`(stdSimplex n).QuadricRealMomentAngle ≃ₘ^∞ S^n` for `0 < n`. -/
def stdSimplexQuadricRealDiffeomorph (n : ℕ) (hn : 0 < n) :
    let : Fact (GeomHPolytope.stdSimplex n).IsCompactSimpleHPolytope :=
      ⟨GeomHPolytope.isCompactSimpleHPolytope_stdSimplex n hn⟩
    (GeomHPolytope.stdSimplex n).QuadricRealMomentAngle ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  let : Fact (GeomHPolytope.stdSimplex n).IsCompactSimpleHPolytope :=
    ⟨GeomHPolytope.isCompactSimpleHPolytope_stdSimplex n hn⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let e := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  exact
    { toFun := fun u ↦ ⟨e u.1, (mem_sphere_realEuclidean_iff u.1).mpr u.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, (mem_sphere_realEuclidean_iff _).mp
        (by rw [show WithLp.toLp 2 (e.symm w.1) = w.1 from e.apply_symm_apply w.1]; exact w.2)⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      contMDiff_toFun := ContMDiff.codRestrict_sphere (e.contDiff.contMDiff.comp
        (GeomHPolytope.isSmoothEmbedding_quadricReal_val (GeomHPolytope.stdSimplex n)).contMDiff) _
      contMDiff_invFun := by
        rw [GeomHPolytope.contMDiff_quadricReal_iff (GeomHPolytope.stdSimplex n) le_rfl]
        exact e.symm.contDiff.contMDiff.comp
          (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)) }
@[simp] lemma stdSimplexQuadricRealDiffeomorph_apply (n : ℕ) (hn : 0 < n)
    (u : (GeomHPolytope.stdSimplex n).QuadricRealMomentAngle) (j : Fin (n + 1)) :
    (stdSimplexQuadricRealDiffeomorph n hn u : EuclideanSpace ℝ (Fin (n + 1))) j = u.1 j := by rfl
theorem stdSimplexQuadricRealDiffeomorph_equivariant (n : ℕ) (hn : 0 < n)
    (ε : Fin (n + 1) → ℤˣ) (u : (GeomHPolytope.stdSimplex n).QuadricRealMomentAngle) :
    let : Fact (GeomHPolytope.stdSimplex n).IsCompactSimpleHPolytope :=
      ⟨GeomHPolytope.isCompactSimpleHPolytope_stdSimplex n hn⟩
    stdSimplexQuadricRealDiffeomorph n hn (ε • u) =
      signActSphere ε (stdSimplexQuadricRealDiffeomorph n hn u) := by ext j; simp
end Example23

end Papers.arxiv_2503_00446
