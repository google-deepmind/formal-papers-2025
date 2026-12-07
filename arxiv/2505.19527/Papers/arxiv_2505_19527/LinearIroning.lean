module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Djameleddine Belgoumri, Mohamed
   Reda Bouadjenek, Hakim Hacid, Imran Razzak, Sunil Aryal, "Rolling Ball Optimizer: Learning by
   ironing out loss landscape wrinkles", arXiv:2505.19527 (v3),
   https://arxiv.org/abs/2505.19527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19527.SurfaceIroning
public import Mathlib.Analysis.Normed.Affine.Isometry

import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Linear Ironing, Rigid Hyperplane Flattening, and Source Discrepancy Counterexample

This module formalizes Proposition `prop:linear-ironing` (together with its compiling
counterexample on the un-shifted statement and its exact repaired limits), the Householder affine
isometry flattening an affine hyperplane `θ ↦ ⟪a, θ⟫ + b` onto `ℝ^d × {0}`, the bounded-thickening
remark, and a non-degenerate `d = 2` oscillatory witness for `arXiv:2505.19527v3` under standard
Lean axioms.

## Main declarations

- `perpTube`, `affineHyperplaneIso`: perpendicular tube `K^⊥ = K + ν ℝ` along `ν = (a, -1)` and
  explicit Householder rigid affine isometry flattening `graph (θ ↦ ⟪a, θ⟫ + b)` onto `ℝ^d × {0}`.
- `linear_ironing_counterexample`: counterexample (`d = 1`, `f = 0`, `φ = 1`, `K = {(0, 0)}`)
  where `hausdorffDist (S(Γ, ρ) ∩ K^⊥, S(Γ', ρ) ∩ K^⊥) = 1` for every `ρ > 0`.
- `linear_ironing_repaired`, `linear_ironing_of_sSup_eq_zero`,
  `linear_ironing_subset_thickening_repaired`, `linear_ironing_hausdorff_limit`: sharp repaired
  linear-ironing theorems and exact limit `|sup φ| / √(1 + ‖a‖²)`.
- `linear_ironing_thickening_remark`, `linear_ironing_thickening_remark_limit`: extension to
  arbitrary continuous `g` satisfying `graph g ⊆ Metric.thickening R (graph f)`.
- `linear_ironing_oscillatory_witness_twoD`: concrete `d = 2` non-degenerate witness with non-zero
  slope `a = (1, 2)`, `b = -1`, non-constant oscillatory `φ(θ) = sin(θ₀) cos(θ₁)`, and closed-ball
  compact slice `K` attaining limit `1 / √6`.

## Source correspondence

- `analysis.tex`: `\label{prop:linear-ironing}` and the subsequent
  tubular-neighborhood remark.
- `proofs.tex`: proof of `\label{prop:linear-ironing}` and
  subsequent remark.
-/

public section

namespace Papers.arxiv_2505_19527

open Filter Metric Set Topology
open scoped InnerProductSpace

section LinearIroning

variable {d : ℕ}

private theorem isBounded_of_isometry_image {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) {s : Set X}
    (hb : Bornology.IsBounded (f '' s)) : Bornology.IsBounded s := by
  rw [Metric.isBounded_iff] at hb ⊢
  rcases hb with ⟨C, hC⟩
  exact ⟨C, fun x hx y hy ↦ by simpa [hf.dist_eq] using hC ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩⟩

private theorem affineIsometryEquiv_image_thickening
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (ρ : ℝ) (X : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    T '' Metric.thickening ρ X = Metric.thickening ρ (T '' X) := by
  ext q
  simp only [Set.mem_image, Metric.mem_thickening_iff]
  constructor
  · rintro ⟨p, ⟨x, hx, hxp⟩, rfl⟩
    exact ⟨T x, ⟨x, hx, rfl⟩, by rw [T.isometry.dist_eq]; exact hxp⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hxq⟩
    refine ⟨T.symm q, ⟨x, hx, ?_⟩, T.apply_symm_apply q⟩
    rw [← T.isometry.dist_eq, T.apply_symm_apply]
    exact hxq

/-- The perpendicular tube `K^⊥ = K + ν ℝ` along the normal direction `ν = (a, -1)` to an affine
hyperplane `θ ↦ ⟪a, θ⟫ + b`. -/
@[expose] def perpTube (a : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {p | ∃ k ∈ K, ∃ t : ℝ, p = k + t • graphPt d a (-1)}

/-- Definitional unfolding of `perpTube`. -/
theorem perpTube_def (a : EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    perpTube a K = {p | ∃ k ∈ K, ∃ t : ℝ, p = k + t • graphPt d a (-1)} :=
  rfl

/-- Membership characterization for `perpTube`. -/
@[simp]
theorem mem_perpTube_iff {a : EuclideanSpace ℝ (Fin d)}
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} {p : EuclideanSpace ℝ (Fin (d + 1))} :
    p ∈ perpTube a K ↔ ∃ k ∈ K, ∃ t : ℝ, p = k + t • graphPt d a (-1) :=
  Iff.rfl

private noncomputable def unitUpNormal (a : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (Real.sqrt (1 + ‖a‖ ^ 2))⁻¹ • graphPt d (-a) 1

private theorem norm_unitUpNormal (a : EuclideanSpace ℝ (Fin d)) :
    ‖unitUpNormal a‖ = 1 := by
  have hpos : 0 < 1 + ‖a‖ ^ 2 := by positivity
  have hsq : ‖unitUpNormal a‖ ^ 2 = 1 := by
    rw [unitUpNormal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, inv_pow, norm_sq_graphPt, norm_neg, one_pow,
      Real.sq_sqrt hpos.le, add_comm (‖a‖ ^ 2) 1, inv_mul_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (unitUpNormal a)]

private theorem householder_involutive (w x : EuclideanSpace ℝ (Fin (d + 1))) :
    let H := fun z ↦ z - (2 * ⟪z, w⟫_ℝ / ‖w‖ ^ 2) • w
    H (H x) = x := by
  intro H; dsimp only [H]
  by_cases hw : w = 0
  · simp [hw]
  · have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hinner : ⟪x - (2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) • w, w⟫_ℝ = -⟪x, w⟫_ℝ := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hw2]; ring
    rw [hinner, show (2 * -⟪x, w⟫_ℝ / ‖w‖ ^ 2) • w = -((2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) • w) by
      rw [← neg_smul]; congr 1; ring, sub_neg_eq_add, sub_add_cancel]

private noncomputable def householderNormalIso (a : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  let w : EuclideanSpace ℝ (Fin (d + 1)) := unitUpNormal a - graphPt d 0 1
  let H : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun x ↦ x - (2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) • w
  { toFun := H
    invFun := H
    map_add' := fun x y ↦ by dsimp only [H]; rw [inner_add_left, mul_add, add_div, add_smul]; abel
    map_smul' := fun c x ↦ by
      dsimp only [H]
      rw [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real,
        show 2 * (c * ⟪x, w⟫_ℝ) / ‖w‖ ^ 2 = c * (2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) by ring,
        ← smul_smul, ← smul_sub]
    left_inv := householder_involutive w
    right_inv := householder_involutive w
    norm_map' := fun x ↦ by
      change ‖H x‖ = ‖x‖; dsimp only [H]
      by_cases hw : w = 0
      · simp [hw]
      · have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
        have hsq : ‖x - (2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) • w‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          field_simp [hw2]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private theorem householderNormalIso_unitUpNormal (a : EuclideanSpace ℝ (Fin d)) :
    householderNormalIso a (unitUpNormal a) = graphPt d 0 1 := by
  set u := unitUpNormal a
  set e : EuclideanSpace ℝ (Fin (d + 1)) := graphPt d 0 1
  set w := u - e
  change u - (2 * ⟪u, w⟫_ℝ / ‖w‖ ^ 2) • w = e
  by_cases hw : w = 0
  · simp [hw, sub_eq_zero.mp hw]
  · have hu : ‖u‖ = 1 := norm_unitUpNormal a
    have he : ‖e‖ = 1 := by rw [norm_graphPt_zero]; simp
    have hw2 : ‖w‖ ^ 2 = 2 - 2 * ⟪u, e⟫_ℝ := by
      rw [show w = u - e from rfl, norm_sub_sq_real, hu, he]; ring
    have hinner : 2 * ⟪u, w⟫_ℝ = ‖w‖ ^ 2 := by
      rw [show w = u - e from rfl, inner_sub_right, real_inner_self_eq_norm_sq, hu, hw2]; ring
    rw [hinner, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)), one_smul, sub_sub_cancel]

/-- Explicit rigid affine transformation (`AffineIsometryEquiv`) flattening the affine hyperplane
`θ ↦ ⟪a, θ⟫ + b` onto `ℝ^d × {0}` while mapping the upward unit normal `(1 + ‖a‖²)⁻¹/² (-a, 1)`
to `e_{d+1} = (0, 1)`. -/
noncomputable def affineHyperplaneIso (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (AffineIsometryEquiv.vaddConst ℝ (-graphPt d 0 b)).trans
    (householderNormalIso a).toAffineIsometryEquiv

private theorem affineHyperplaneIso_apply (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    affineHyperplaneIso a b p = householderNormalIso a (p - graphPt d 0 b) := by
  simp [affineHyperplaneIso, vadd_eq_add, sub_eq_add_neg]

/-- Exact rotated-height formula under `affineHyperplaneIso`. -/
theorem heightProj_affineHyperplaneIso (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    heightProj d (affineHyperplaneIso a b p) =
      (heightProj d p - (⟪a, paramProj d p⟫_ℝ + b)) / Real.sqrt (1 + ‖a‖ ^ 2) := by
  rw [affineHyperplaneIso_apply]
  have he_inner : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), heightProj d q = ⟪q, graphPt d 0 1⟫_ℝ :=
    fun q ↦ by conv_rhs => rw [← graphPt_paramProj_heightProj q]; rw [inner_graphPt]; simp
  have hp_eq : p - graphPt d 0 b = graphPt d (paramProj d p) (heightProj d p - b) := by
    conv_lhs => rw [← graphPt_paramProj_heightProj p]; rw [← graphPt_sub, sub_zero]
  rw [he_inner, ← householderNormalIso_unitUpNormal a,
    (householderNormalIso a).inner_map_map, hp_eq, unitUpNormal, inner_smul_right,
    inner_graphPt, inner_neg_right, real_inner_comm]
  ring

/-- `affineHyperplaneIso a b` maps `graph (θ ↦ ⟪a, θ⟫ + b)` onto `graph 0 = ℝ^d × {0}`. -/
theorem affineHyperplaneIso_image_graph (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    affineHyperplaneIso a b '' graph (fun θ ↦ ⟪a, θ⟫_ℝ + b) =
      graph (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hpos : 0 < Real.sqrt (1 + ‖a‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  ext q
  simp only [Set.mem_image, mem_graph_iff, Pi.zero_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩; rw [heightProj_affineHyperplaneIso, hp, sub_self, zero_div]
  · intro hq
    refine ⟨(affineHyperplaneIso a b).symm q, ?_, (affineHyperplaneIso a b).apply_symm_apply q⟩
    have hh := heightProj_affineHyperplaneIso a b ((affineHyperplaneIso a b).symm q)
    rw [(affineHyperplaneIso a b).apply_symm_apply, hq] at hh
    linarith [(div_eq_zero_iff.mp hh.symm).resolve_right hpos.ne']

/-- `affineHyperplaneIso a b` maps `perpTube a K` onto `K₀ × ℝ`, where
`K₀ = paramProj d '' (affineHyperplaneIso a b '' K)`. -/
theorem affineHyperplaneIso_image_perpTube (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hK : K ⊆ graph (fun θ ↦ ⟪a, θ⟫_ℝ + b)) :
    affineHyperplaneIso a b '' perpTube a K =
      paramProj d ⁻¹' (paramProj d '' (affineHyperplaneIso a b '' K)) := by
  set T := affineHyperplaneIso a b
  set N := Real.sqrt (1 + ‖a‖ ^ 2)
  have hNpos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  have hTk_zero : ∀ k ∈ K, T k = graphPt d (paramProj d (T k)) 0 := fun k hk ↦ by
    have hh : heightProj d (T k) = 0 := by
      rw [heightProj_affineHyperplaneIso, mem_graph_iff.mp (hK hk), sub_self, zero_div]
    conv_lhs => rw [← graphPt_paramProj_heightProj (T k), hh]
  have hTv : ∀ (k : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ),
      T (k + t • graphPt d a (-1)) = T k + graphPt d 0 (-t * N) := fun k t ↦ by
    rw [affineHyperplaneIso_apply, affineHyperplaneIso_apply]
    have hvec : t • graphPt d a (-1) = (-t * N) • unitUpNormal a := by
      rw [unitUpNormal, smul_smul, show (-t * N) * N⁻¹ = -t by field_simp [hNpos.ne'],
        ← graphPt_smul, ← graphPt_smul]
      simp only [smul_neg, neg_smul, neg_neg, mul_neg, mul_one]
    rw [hvec, add_sub_right_comm, map_add, map_smul, householderNormalIso_unitUpNormal,
      ← graphPt_smul, smul_zero, mul_one]
  ext q
  simp only [Set.mem_image, mem_perpTube_iff, Set.mem_preimage]
  constructor
  · rintro ⟨_, ⟨k, hk, t, rfl⟩, rfl⟩
    exact ⟨T k, ⟨k, hk, rfl⟩, by rw [hTv k t, map_add, paramProj_graphPt, add_zero]⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, hproj⟩
    refine ⟨k + (-heightProj d q / N) • graphPt d a (-1), ⟨k, hk, -heightProj d q / N, rfl⟩, ?_⟩
    rw [hTv, hTk_zero k hk, hproj, ← graphPt_add, add_zero, zero_add,
      show -(-heightProj d q / N) * N = heightProj d q by field_simp [hNpos.ne'],
      graphPt_paramProj_heightProj]

private theorem affineHyperplaneIso_image_graph_vertical
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) {m M : ℝ} (hmM : ∀ θ, m ≤ φ θ ∧ φ θ ≤ M) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ⟪a, θ⟫_ℝ + b
    let T := affineHyperplaneIso a b
    let N := Real.sqrt (1 + ‖a‖ ^ 2)
    (∀ θ : EuclideanSpace ℝ (Fin d),
      ∃ θ' : EuclideanSpace ℝ (Fin d), paramProj d (T (graphPt d θ' (f θ' + φ θ'))) = θ) ∧
    (∀ θ : EuclideanSpace ℝ (Fin d), ∃ y : ℝ, graphPt d θ y ∈ T '' graph (f + φ)) ∧
    (∀ p ∈ T '' graph (f + φ), m / N ≤ heightProj d p ∧ heightProj d p ≤ M / N) := by
  intro f T N
  have hNpos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  have hbounds : ∀ p ∈ T '' graph (f + φ), m / N ≤ heightProj d p ∧ heightProj d p ≤ M / N := by
    rintro _ ⟨p, hp, rfl⟩
    rw [heightProj_affineHyperplaneIso, mem_graph_iff.mp hp, Pi.add_apply,
      show (f (paramProj d p) + φ (paramProj d p) - (⟪a, paramProj d p⟫_ℝ + b)) / N =
        φ (paramProj d p) / N by simp [f]]
    exact ⟨div_le_div_of_nonneg_right (hmM _).1 hNpos.le,
      div_le_div_of_nonneg_right (hmM _).2 hNpos.le⟩
  have hsurj : ∀ θ₀ : EuclideanSpace ℝ (Fin d),
      ∃ θ' : EuclideanSpace ℝ (Fin d), paramProj d (T (graphPt d θ' (f θ' + φ θ'))) = θ₀ := by
    intro θ₀
    set r₀ := T.symm (graphPt d θ₀ 0)
    have hr₀_graph : r₀ ∈ graph f := by
      have hmem : graphPt d θ₀ 0 ∈ T '' graph f := by rw [affineHyperplaneIso_image_graph]; simp
      rcases hmem with ⟨p, hp, hpq⟩
      rwa [show r₀ = p from (T.injective (hpq.trans (T.apply_symm_apply _).symm)).symm]
    set θstar := paramProj d r₀
    have hTsymm : ∀ t : ℝ, T.symm (graphPt d θ₀ t) =
        graphPt d (θstar - (t / N) • a) (f θstar + t / N) := fun t ↦ by
      refine (T.eq_symm_apply.mpr ?_).symm
      have hr₀_eq : r₀ = graphPt d θstar (f θstar) := by
        conv_lhs => rw [← graphPt_paramProj_heightProj r₀, mem_graph_iff.mp hr₀_graph]
      have harg :
          graphPt d (θstar - (t / N) • a) (f θstar + t / N) = r₀ + t • unitUpNormal a := by
        rw [hr₀_eq, unitUpNormal, smul_smul, ← div_eq_mul_inv, ← graphPt_smul,
          smul_neg, mul_one, ← graphPt_add, sub_eq_add_neg]
      have hTr₀ : T r₀ = graphPt d θ₀ 0 := T.apply_symm_apply (graphPt d θ₀ 0)
      rw [harg, affineHyperplaneIso_apply]; rw [affineHyperplaneIso_apply] at hTr₀
      rw [add_sub_right_comm, map_add, map_smul, householderNormalIso_unitUpNormal, hTr₀,
        ← graphPt_smul, smul_zero, mul_one, ← graphPt_add, add_zero, zero_add]
    have hγ_cont : ContinuousOn (fun s : ℝ ↦ φ (θstar - (s / N ^ 2) • a) - s) (Set.Icc m M) :=
      ((hφ.comp (continuous_const.sub ((continuous_id.div_const (N ^ 2)).smul
        continuous_const))).sub continuous_id).continuousOn
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ((hmM 0).1.trans (hmM 0).2) hγ_cont
      ⟨sub_nonpos.mpr (hmM _).2, sub_nonneg.mpr (hmM _).1⟩
    set θ' := θstar - (s / N ^ 2) • a
    have hφ_eq : φ θ' = s := sub_eq_zero.mp hs
    have hN2 : N ^ 2 = 1 + ‖a‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hheight : f θ' + φ θ' = f θstar + s / N ^ 2 := by
      have hfθ' : f θ' = f θstar - (s / N ^ 2) * ‖a‖ ^ 2 := by
        simp only [f, θ', inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
      rw [hfθ', hφ_eq]
      have h1 : s - s / N ^ 2 * ‖a‖ ^ 2 = s / N ^ 2 := by
        have : s * (1 + ‖a‖ ^ 2) = s * N ^ 2 := by rw [hN2]
        field_simp [hNpos.ne']; linarith
      linarith
    refine ⟨θ', ?_⟩
    have hpt : graphPt d θ' (f θ' + φ θ') = T.symm (graphPt d θ₀ (s / N)) := by
      rw [hTsymm (s / N), show (s / N) / N = s / N ^ 2 by ring, hheight]
    rw [hpt, T.apply_symm_apply, paramProj_graphPt]
  exact ⟨hsurj, fun θ ↦ let ⟨θ', hθ'⟩ := hsurj θ
    ⟨heightProj d (T (graphPt d θ' (f θ' + φ θ'))),
      graphPt d θ' (f θ' + φ θ'), graphPt_self_mem_graph (f + φ) θ',
      by rw [← hθ', graphPt_paramProj_heightProj]⟩, hbounds⟩

private theorem affineHyperplaneIso_image_upperOffsetSet
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) {m M : ℝ} (hmM : ∀ θ, m ≤ φ θ ∧ φ θ ≤ M)
    {ρ : ℝ} (hρ_large : M - m < ρ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ⟪a, θ⟫_ℝ + b
    affineHyperplaneIso a b '' upperOffsetSet (graph (f + φ)) ρ =
      upperOffsetSet (affineHyperplaneIso a b '' graph (f + φ)) ρ := by
  intro f
  set T := affineHyperplaneIso a b
  set N := Real.sqrt (1 + ‖a‖ ^ 2)
  have hNge : 1 ≤ N := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖a‖])
  have hNpos : 0 < N := by linarith
  have hm_le_M : m ≤ M := (hmM 0).1.trans (hmM 0).2
  have hρ : 0 < ρ := by linarith
  have hg_cont : Continuous (f + φ) := ((innerSL ℝ a).continuous.add continuous_const).add hφ
  obtain ⟨-, hvert', hbounds_T⟩ := affineHyperplaneIso_image_graph_vertical a b hφ hmM
  have hρ_T : M / N - m / N < ρ := by
    rw [show M / N - m / N = (M - m) / N by ring]
    exact lt_of_le_of_lt (div_le_self (sub_nonneg.mpr hm_le_M) hNge) hρ_large
  have hT_fr : T '' frontier (Metric.thickening ρ (graph (f + φ))) =
      frontier (Metric.thickening ρ (T '' graph (f + φ))) := by
    rw [← affineIsometryEquiv_image_thickening T]; exact T.toHomeomorph.image_frontier _
  set p₀ := graphPt d 0 (upperOffset (f + φ) ρ 0)
  have hp₀_fr : p₀ ∈ frontier (Metric.thickening ρ (graph (f + φ))) :=
    graphPt_upperOffset_mem_frontier hg_cont hρ 0
  have hsrc : upperOffsetSet (graph (f + φ)) ρ =
      connectedComponentIn (frontier (Metric.thickening ρ (graph (f + φ)))) p₀ := by
    rw [upperOffsetSet_eq_connectedComponent hg_cont hρ, connectedComponentIn_eq_image hp₀_fr]
  set φ_T : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun θ ↦ sSup {y : ℝ | graphPt d θ y ∈ T '' graph (f + φ)}
  set q₀ := graphPt d 0 (upperOffset φ_T ρ 0)
  have hq₀_fr : q₀ ∈ frontier (Metric.thickening ρ (T '' graph (f + φ))) :=
    graphPt_upperOffset_fiberSup_mem_frontier hvert' hbounds_T hρ 0
  have hdst : upperOffsetSet (T '' graph (f + φ)) ρ =
      connectedComponentIn (frontier (Metric.thickening ρ (T '' graph (f + φ)))) q₀ := by
    rw [upperOffsetSet_eq_connectedComponent_fiberSup hvert' hbounds_T hρ_T,
      connectedComponentIn_eq_image hq₀_fr]
  have hTp₀_fr : T p₀ ∈ frontier (Metric.thickening ρ (T '' graph (f + φ))) :=
    hT_fr ▸ ⟨p₀, hp₀_fr, rfl⟩
  have hTp₀_gt : M / N < heightProj d (T p₀) := by
    rw [heightProj_affineHyperplaneIso, paramProj_graphPt, heightProj_graphPt, inner_zero_right,
      zero_add]
    have hge := add_radius_le_upperOffset hρ 0
      (upperOffset_set_bddAbove_of_continuous hg_cont hρ.le 0)
    simp only [Pi.add_apply, f, inner_zero_right, zero_add] at hge
    exact (div_lt_div_iff_of_pos_right hNpos).mpr (by linarith [(hmM 0).1])
  have hTp₀_mem : T p₀ ∈ upperOffsetSet (T '' graph (f + φ)) ρ := by
    rw [upperOffsetSet_eq_graph_fiberSup hvert' hbounds_T hρ_T, mem_graph_iff]
    exact height_eq_upperOffset_fiberSup_of_mem_frontier_gt hvert' hbounds_T hρ_T hTp₀_fr hTp₀_gt
  have him_cc : T '' connectedComponentIn (frontier (Metric.thickening ρ (graph (f + φ)))) p₀ =
      connectedComponentIn (T '' frontier (Metric.thickening ρ (graph (f + φ)))) (T p₀) :=
    T.toHomeomorph.image_connectedComponentIn hp₀_fr
  change T '' upperOffsetSet (graph (f + φ)) ρ = upperOffsetSet (T '' graph (f + φ)) ρ
  rw [hsrc, hdst, him_cc, hT_fr]
  exact (connectedComponentIn_eq (hdst ▸ hTp₀_mem)).symm

private theorem image_graph_add_const (a : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    affineHyperplaneIso a b '' graph (fun θ ↦ ⟪a, θ⟫_ℝ + b + c) =
      graph (fun _ : EuclideanSpace ℝ (Fin d) ↦ c / Real.sqrt (1 + ‖a‖ ^ 2)) := by
  have hNpos : 0 < Real.sqrt (1 + ‖a‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  ext q; simp only [Set.mem_image, mem_graph_iff]
  refine ⟨fun ⟨p, hp, hq⟩ ↦ by rw [← hq, heightProj_affineHyperplaneIso, hp]; ring, fun hq ↦
    ⟨(affineHyperplaneIso a b).symm q, ?_, (affineHyperplaneIso a b).apply_symm_apply q⟩⟩
  have hh := heightProj_affineHyperplaneIso a b ((affineHyperplaneIso a b).symm q)
  rw [(affineHyperplaneIso a b).apply_symm_apply, hq] at hh
  linarith [mul_right_cancel₀ hNpos.ne' ((div_eq_div_iff hNpos.ne' hNpos.ne').mp hh.symm)]

private theorem linear_ironing_image_setup (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (hbdd : Bornology.IsBounded (Set.range φ))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (hKf : K ⊆ graph (fun θ ↦ ⟪a, θ⟫_ℝ + b)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ⟪a, θ⟫_ℝ + b
    let T := affineHyperplaneIso a b
    let N := Real.sqrt (1 + ‖a‖ ^ 2)
    let K₀ := paramProj d '' (T '' K)
    let m := sInf (Set.range φ)
    let M := sSup (Set.range φ)
    IsCompact K₀ ∧
      (∀ (c ρ : ℝ), 0 < ρ →
        T '' (upperOffsetSet (graph (fun θ ↦ f θ + c)) ρ ∩ perpTube a K) =
          (fun θ ↦ graphPt d θ (ρ + c / N)) '' K₀) ∧
      (K.Nonempty → ∀ (c ρ : ℝ), 0 < ρ →
        (upperOffsetSet (graph (fun θ ↦ f θ + c)) ρ ∩ perpTube a K).Nonempty ∧
        Bornology.IsBounded (upperOffsetSet (graph (fun θ ↦ f θ + c)) ρ ∩ perpTube a K)) ∧
      (K.Nonempty → ∀ ρ : ℝ, M - m < ρ →
        (upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K).Nonempty ∧
        Bornology.IsBounded (upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K)) := by
  intro f T N K₀ m M
  have hmM : ∀ θ, m ≤ φ θ ∧ φ θ ≤ M := fun θ ↦
    ⟨csInf_le hbdd.bddBelow ⟨θ, rfl⟩, le_csSup hbdd.bddAbove ⟨θ, rfl⟩⟩
  have hNge : 1 ≤ N := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖a‖])
  have hK₀ : IsCompact K₀ := (hK.image T.continuous).image (paramProj d).continuous
  have hperp : T '' perpTube a K = paramProj d ⁻¹' K₀ :=
    affineHyperplaneIso_image_perpTube a b hKf
  have him_const : ∀ (c ρ : ℝ), 0 < ρ →
      T '' (upperOffsetSet (graph (fun θ ↦ f θ + c)) ρ ∩ perpTube a K) =
        (fun θ ↦ graphPt d θ (ρ + c / N)) '' K₀ := fun c ρ hρ ↦ by
    have hmc : ∀ θ : EuclideanSpace ℝ (Fin d), c ≤ c ∧ c ≤ c := fun _ ↦ ⟨le_rfl, le_rfl⟩
    rw [Set.image_inter T.injective, hperp,
      show (fun θ ↦ f θ + c) = f + fun _ ↦ c from rfl,
      affineHyperplaneIso_image_upperOffsetSet a b continuous_const hmc (by simpa using hρ),
      show f + (fun _ ↦ c) = fun θ ↦ ⟪a, θ⟫_ℝ + b + c from rfl,
      image_graph_add_const a b c, upperOffsetSet_graph_const (c / N) hρ,
      graph_inter_paramProj_preimage]
  have hnb_of_im :
      ∀ {S : Set (EuclideanSpace ℝ (Fin (d + 1)))} {g : EuclideanSpace ℝ (Fin d) → ℝ},
      Continuous g → K.Nonempty → T '' S = (fun θ ↦ graphPt d θ (g θ)) '' K₀ →
      S.Nonempty ∧ Bornology.IsBounded S := by
    intro S g hg ⟨k, hk⟩ him
    have hne : ((fun θ ↦ graphPt d θ (g θ)) '' K₀).Nonempty :=
      ⟨_, paramProj d (T k), ⟨T k, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
    rw [← him] at hne
    obtain ⟨_, ⟨p, hp, rfl⟩⟩ := hne
    exact ⟨⟨p, hp⟩, isBounded_of_isometry_image T.isometry
      (him ▸ (hK₀.image (continuous_graph_embed hg)).isBounded)⟩
  obtain ⟨-, hvert', hbounds_T⟩ := affineHyperplaneIso_image_graph_vertical a b hφ hmM
  refine ⟨hK₀, him_const, fun hKne c ρ hρ ↦ hnb_of_im continuous_const hKne (him_const c ρ hρ),
    fun hKne ρ hρ_large ↦ ?_⟩
  have hρ_T : M / N - m / N < ρ := by
    rw [show M / N - m / N = (M - m) / N by ring]
    exact lt_of_le_of_lt (div_le_self (sub_nonneg.mpr ((hmM 0).1.trans (hmM 0).2)) hNge) hρ_large
  refine hnb_of_im (continuous_upperOffset_fiberSup hvert' hbounds_T hρ_T) hKne ?_
  rw [Set.image_inter T.injective, hperp,
    affineHyperplaneIso_image_upperOffsetSet a b hφ hmM hρ_large,
    upperOffsetSet_eq_graph_fiberSup hvert' hbounds_T hρ_T, graph_inter_paramProj_preimage]

private theorem hausdorffDist_const_shift_on_compact {K₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hK₀ : IsCompact K₀) (hK₀_ne : K₀.Nonempty) (c ρ : ℝ) :
    Metric.hausdorffDist ((fun θ ↦ graphPt d θ ρ) '' K₀)
      ((fun θ ↦ graphPt d θ (ρ + c)) '' K₀) = |c| := by
  refine le_antisymm (Metric.hausdorffDist_le_of_mem_dist (abs_nonneg c) ?_ ?_) ?_
  · rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨graphPt d θ (ρ + c), ⟨θ, hθ, rfl⟩, by
      rw [dist_graphPt_same, show ρ - (ρ + c) = -c by ring, abs_neg]⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨graphPt d θ ρ, ⟨θ, hθ, rfl⟩, by rw [dist_graphPt_same, add_sub_cancel_left]⟩
  · obtain ⟨θ₀, hθ₀⟩ := hK₀_ne
    have hge_dist : ∀ y ∈ (fun θ ↦ graphPt d θ (ρ + c)) '' K₀,
        |c| ≤ dist (graphPt d θ₀ ρ) y := by
      rintro _ ⟨θ₁, -, rfl⟩
      have hsq : |c| ^ 2 ≤ dist (graphPt d θ₀ ρ) (graphPt d θ₁ (ρ + c)) ^ 2 := by
        rw [dist_sq_graphPt, sq_abs]; nlinarith [sq_nonneg (dist θ₀ θ₁)]
      nlinarith [abs_nonneg c, dist_nonneg (x := graphPt d θ₀ ρ) (y := graphPt d θ₁ (ρ + c))]
    have hA_ne : ((fun θ ↦ graphPt d θ ρ) '' K₀).Nonempty := ⟨_, θ₀, hθ₀, rfl⟩
    have hB_ne : ((fun θ ↦ graphPt d θ (ρ + c)) '' K₀).Nonempty := ⟨_, θ₀, hθ₀, rfl⟩
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne
      (hK₀.image (continuous_graph_embed continuous_const)).isBounded
      (hK₀.image (continuous_graph_embed continuous_const)).isBounded
    exact ((Metric.le_infDist hB_ne).mpr hge_dist).trans
      (Metric.infDist_le_hausdorffDist_of_mem ⟨θ₀, hθ₀, rfl⟩ hfin)

/-- Counterexample demonstrating the un-shifted discrepancy in linear ironing: taking `d = 1`,
`f = 0`, `φ = 1`, and `K = {(0, 0)}`, all hypotheses hold yet
`hausdorffDist (S(Γ, ρ) ∩ K^⊥, S(Γ', ρ) ∩ K^⊥) = 1` for every `ρ > 0`. -/
theorem linear_ironing_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {graphPt 1 0 0}
    Continuous φ ∧ Bornology.IsBounded (Set.range φ) ∧
      IsCompact K ∧ K ⊆ graph f ∧
      ∀ ρ : ℝ, 0 < ρ →
        Metric.hausdorffDist
          (upperOffsetSet (graph f) ρ ∩ perpTube (0 : EuclideanSpace ℝ (Fin 1)) K)
          (upperOffsetSet (graph (f + φ)) ρ ∩ perpTube (0 : EuclideanSpace ℝ (Fin 1)) K) = 1 := by
  refine ⟨continuous_const, (Bornology.isBounded_singleton (x := (1 : ℝ))).subset ?_,
    isCompact_singleton, by simp, fun ρ hρ ↦ ?_⟩
  · rintro _ ⟨_, rfl⟩; rfl
  · have hperp :
        perpTube (0 : EuclideanSpace ℝ (Fin 1)) {graphPt 1 0 0} = paramProj 1 ⁻¹' {0} := by
      ext p
      simp only [mem_perpTube_iff, Set.mem_singleton_iff, exists_eq_left, Set.mem_preimage]
      refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ by simp, fun hp ↦ ⟨-heightProj 1 p, ?_⟩⟩
      conv_lhs => rw [← graphPt_paramProj_heightProj p, hp]
      rw [graphPt_zero, zero_add, ← graphPt_smul, smul_zero, mul_neg, mul_one, neg_neg]
    have hinter : ∀ c : ℝ,
        upperOffsetSet (graph (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c)) ρ ∩
            perpTube (0 : EuclideanSpace ℝ (Fin 1)) {graphPt 1 0 0} =
          {graphPt 1 0 (ρ + c)} := fun c ↦ by
      rw [upperOffsetSet_graph_const c hρ, hperp]
      ext p
      simp only [Set.mem_inter_iff, mem_graph_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ by conv_lhs => rw [← graphPt_paramProj_heightProj p, h1, h2],
        fun h ↦ by subst h; simp⟩
    have hf1 : ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) + fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
      ext x; simp
    have hf0 : (0 : EuclideanSpace ℝ (Fin 1) → ℝ) = fun _ ↦ 0 := rfl
    rw [hf1, hf0, hinter 0, hinter 1, add_zero, Metric.hausdorffDist_singleton, dist_graphPt_same]
    norm_num

/-- Repaired linear ironing: for an affine function `f θ = ⟪a, θ⟫ + b`, a bounded continuous
perturbation `φ`, and any compact `K ⊂ graph f`, the Hausdorff distance between
`S(graph (f + sup φ), ρ) ∩ K^⊥` and `S(graph (f + φ), ρ) ∩ K^⊥` tends to `0` as `ρ → +∞`. -/
theorem linear_ironing_repaired (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (hbdd : Bornology.IsBounded (Set.range φ))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (hKf : K ⊆ graph (fun θ ↦ ⟪a, θ⟫_ℝ + b)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ⟪a, θ⟫_ℝ + b
    let M : ℝ := sSup (Set.range φ)
    Tendsto
      (fun ρ ↦ Metric.hausdorffDist
        (upperOffsetSet (graph (fun θ ↦ f θ + M)) ρ ∩ perpTube a K)
        (upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K))
      atTop (𝓝 0) := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ⟪a, θ⟫_ℝ + b
  set m := sInf (Set.range φ)
  set M := sSup (Set.range φ)
  set T := affineHyperplaneIso a b
  set N := Real.sqrt (1 + ‖a‖ ^ 2)
  set K₀ := paramProj d '' (T '' K)
  have hNpos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  have hmM : ∀ θ, m ≤ φ θ ∧ φ θ ≤ M := fun θ ↦
    ⟨csInf_le hbdd.bddBelow ⟨θ, rfl⟩, le_csSup hbdd.bddAbove ⟨θ, rfl⟩⟩
  obtain ⟨hK₀, him_const, -, -⟩ := linear_ironing_image_setup a b hφ hbdd hK hKf
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun θ ↦ T (graphPt d θ (f θ + φ θ))
  have hΦ_range : Set.range Φ = T '' graph (f + φ) := by
    ext q; simp only [Set.mem_range, Set.mem_image, Φ]
    refine ⟨fun ⟨θ, hq⟩ ↦ ⟨graphPt d θ (f θ + φ θ), graphPt_self_mem_graph _ θ, hq⟩,
      fun ⟨p, hp, hq⟩ ↦ ⟨paramProj d p, ?_⟩⟩
    rw [← hq]; congr 1
    have hp_eq := mem_graph_iff.mp hp; rw [Pi.add_apply] at hp_eq
    conv_rhs => rw [← graphPt_paramProj_heightProj p, hp_eq]
  have hΦ_ht : ∀ θ, heightProj d (Φ θ) = φ θ / N := fun θ ↦ by
    dsimp only [Φ]; rw [heightProj_affineHyperplaneIso, paramProj_graphPt, heightProj_graphPt]
    change (⟪a, θ⟫_ℝ + b + φ θ - (⟪a, θ⟫_ℝ + b)) / N = φ θ / N; ring
  have hΦ_bdd : Bornology.IsBounded (Set.range (fun θ ↦ heightProj d (Φ θ))) := by
    refine (isCompact_Icc (a := m / N) (b := M / N)).isBounded.subset ?_
    rintro _ ⟨θ, rfl⟩; dsimp only; rw [hΦ_ht]
    exact ⟨div_le_div_of_nonneg_right (hmM θ).1 hNpos.le,
      div_le_div_of_nonneg_right (hmM θ).2 hNpos.le⟩
  have hΦ_sup : sSup (Set.range (fun θ ↦ heightProj d (Φ θ))) = M / N := by
    have hle_M : ∀ x ∈ Set.range (fun θ ↦ heightProj d (Φ θ)), x ≤ M / N := by
      rintro _ ⟨θ, rfl⟩; dsimp only; rw [hΦ_ht]
      exact div_le_div_of_nonneg_right (hmM θ).2 hNpos.le
    refine le_antisymm (csSup_le ⟨heightProj d (Φ 0), 0, rfl⟩ hle_M)
      ((div_le_iff₀ hNpos).mpr (csSup_le ⟨φ 0, 0, rfl⟩ fun _ ⟨θ, hθ⟩ ↦ by
        rw [← hθ]
        have hle : φ θ / N ≤ sSup (Set.range (fun θ' ↦ heightProj d (Φ θ'))) := by
          rw [← hΦ_ht θ]; exact le_csSup ⟨M / N, hle_M⟩ ⟨θ, rfl⟩
        exact (div_le_iff₀ hNpos).mp hle))
  have hcor := ironing_corollary hΦ_bdd
    (affineHyperplaneIso_image_graph_vertical a b hφ hmM).1 hK₀
  rw [hΦ_range, hΦ_sup] at hcor
  have hev : ∀ᶠ ρ in atTop,
      Metric.hausdorffDist
        (upperOffsetSet (graph (fun θ ↦ f θ + M)) ρ ∩ perpTube a K)
        (upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K) =
      Metric.hausdorffDist
        (upperOffsetSet (T '' graph (f + φ)) ρ ∩ (paramProj d ⁻¹' K₀))
        ((fun θ ↦ graphPt d θ (ρ + M / N)) '' K₀) := by
    refine eventually_atTop.mpr ⟨max 1 (M - m + 1), fun ρ hρ ↦ ?_⟩
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hρ)
    have hρ_large : M - m < ρ := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hρ)
    rw [← Metric.hausdorffDist_image T.isometry, Metric.hausdorffDist_comm,
      Set.image_inter T.injective, affineHyperplaneIso_image_perpTube a b hKf,
      affineHyperplaneIso_image_upperOffsetSet a b hφ hmM hρ_large, him_const M ρ hρ_pos]
  exact hcor.congr' (hev.mono fun _ h ↦ h.symm)

/-- When `sSup (Set.range φ) = 0`, un-shifted Hausdorff convergence between `S(graph f, ρ) ∩ K^⊥`
and `S(graph (f + φ), ρ) ∩ K^⊥` holds. -/
theorem linear_ironing_of_sSup_eq_zero (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (hbdd : Bornology.IsBounded (Set.range φ)) (hM : sSup (Set.range φ) = 0)
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (hKf : K ⊆ graph (fun θ ↦ ⟪a, θ⟫_ℝ + b)) :
    Tendsto
      (fun ρ ↦ Metric.hausdorffDist
        (upperOffsetSet (graph (fun θ ↦ ⟪a, θ⟫_ℝ + b)) ρ ∩ perpTube a K)
        (upperOffsetSet (graph ((fun θ ↦ ⟪a, θ⟫_ℝ + b) + φ)) ρ ∩ perpTube a K))
      atTop (𝓝 0) := by
  simpa [hM] using linear_ironing_repaired a b hφ hbdd hK hKf

/-- Repaired thickening inclusion of linear ironing: for any `ε > 0`, eventually for `ρ > ρ₀`,
`S(graph (f + sup φ), ρ) ∩ K^⊥ ⊆ Metric.thickening ε (S(graph (f + φ), ρ) ∩ K^⊥)`. -/
theorem linear_ironing_subset_thickening_repaired (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (hbdd : Bornology.IsBounded (Set.range φ))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (hKf : K ⊆ graph (fun θ ↦ ⟪a, θ⟫_ℝ + b)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ⟪a, θ⟫_ℝ + b
    let M : ℝ := sSup (Set.range φ)
    ∀ ε : ℝ, 0 < ε → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ < ρ →
      upperOffsetSet (graph (fun θ ↦ f θ + M)) ρ ∩ perpTube a K ⊆
        Metric.thickening ε (upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K) := by
  intro f M ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1, zero_lt_one, fun _ _ _ hp ↦ ?_⟩
    rcases hp.2 with ⟨_, hk, -⟩; exact False.elim hk
  set m := sInf (Set.range φ)
  obtain ⟨-, -, hconst_nb, hphi_nb⟩ := linear_ironing_image_setup a b hφ hbdd hK hKf
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp (linear_ironing_repaired a b hφ hbdd hK hKf) ε hε
  refine ⟨max 1 (max R₀ (M - m + 1)), by positivity, fun ρ hρ p hp ↦ ?_⟩
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hρ.le)
  have hR₀_le : R₀ ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ.le
  have hρ_large : M - m < ρ :=
    lt_of_lt_of_le (by linarith) (((le_max_right _ _).trans (le_max_right _ _)).trans hρ.le)
  have hdist_lt : Metric.hausdorffDist
      (upperOffsetSet (graph (fun θ ↦ f θ + M)) ρ ∩ perpTube a K)
      (upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K) < ε := by
    have h := hR₀ ρ hR₀_le
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at h
  obtain ⟨hA_ne, hA_bdd⟩ := hconst_nb hKne M ρ hρ_pos
  obtain ⟨hB_ne, hB_bdd⟩ := hphi_nb hKne ρ hρ_large
  rcases Metric.exists_dist_lt_of_hausdorffDist_lt hp hdist_lt
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA_bdd hB_bdd) with
    ⟨q, hq, hpq⟩
  exact Metric.mem_thickening_iff.mpr ⟨q, hq, hpq⟩

/-- Exact un-shifted Hausdorff limit for linear ironing: for any nonempty compact `K ⊆ graph f`,
`hausdorffDist (S(graph f, ρ) ∩ K^⊥, S(graph (f + φ), ρ) ∩ K^⊥) → |sup φ| / √(1 + ‖a‖²)`
as `ρ → +∞`. -/
theorem linear_ironing_hausdorff_limit (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (hbdd : Bornology.IsBounded (Set.range φ))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKf : K ⊆ graph (fun θ ↦ ⟪a, θ⟫_ℝ + b)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ⟪a, θ⟫_ℝ + b
    let M : ℝ := sSup (Set.range φ)
    Tendsto
      (fun ρ ↦ Metric.hausdorffDist
        (upperOffsetSet (graph f) ρ ∩ perpTube a K)
        (upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K))
      atTop (𝓝 (|M| / Real.sqrt (1 + ‖a‖ ^ 2))) := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ⟪a, θ⟫_ℝ + b
  set m := sInf (Set.range φ)
  set M := sSup (Set.range φ)
  set T := affineHyperplaneIso a b
  set N := Real.sqrt (1 + ‖a‖ ^ 2)
  set K₀ := paramProj d '' (T '' K)
  have hNpos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hK₀, him_const, hconst_nb, hphi_nb⟩ := linear_ironing_image_setup a b hφ hbdd hK hKf
  have hK₀_ne : K₀.Nonempty := let ⟨k, hk⟩ := hKne; ⟨paramProj d (T k), T k, ⟨k, hk, rfl⟩, rfl⟩
  have hrep := linear_ironing_repaired a b hφ hbdd hK hKf
  rw [Metric.tendsto_atTop] at hrep ⊢
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hrep ε hε
  refine ⟨max R₀ (max 1 (M - m + 1)), fun ρ hρ ↦ ?_⟩
  have hR₀_le : R₀ ≤ ρ := (le_max_left _ _).trans hρ
  have hρ_pos : 0 < ρ :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ((le_max_right _ _).trans hρ))
  have hρ_large : M - m < ρ :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans ((le_max_right _ _).trans hρ))
  have hYZ : Metric.hausdorffDist
      (upperOffsetSet (graph (fun θ ↦ f θ + M)) ρ ∩ perpTube a K)
      (upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K) < ε := by
    have h := hR₀ ρ hR₀_le
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at h
  have hXY : Metric.hausdorffDist
      (upperOffsetSet (graph f) ρ ∩ perpTube a K)
      (upperOffsetSet (graph (fun θ ↦ f θ + M)) ρ ∩ perpTube a K) = |M| / N := by
    have h0 : T '' (upperOffsetSet (graph f) ρ ∩ perpTube a K) =
        (fun θ ↦ graphPt d θ ρ) '' K₀ := by simpa using him_const 0 ρ hρ_pos
    rw [← Metric.hausdorffDist_image T.isometry, h0, him_const M ρ hρ_pos,
      hausdorffDist_const_shift_on_compact hK₀ hK₀_ne (M / N) ρ, abs_div, abs_of_pos hNpos]
  obtain ⟨hX_ne, hX_bdd⟩ := hconst_nb hKne 0 ρ hρ_pos
  obtain ⟨hY_ne, hY_bdd⟩ := hconst_nb hKne M ρ hρ_pos
  obtain ⟨hZ_ne, hZ_bdd⟩ := hphi_nb hKne ρ hρ_large
  simp only [add_zero] at hX_ne hX_bdd
  have hfinXY := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hX_ne hY_ne hX_bdd hY_bdd
  have hfinYZ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hY_ne hZ_ne hY_bdd hZ_bdd
  have htri1 := Metric.hausdorffDist_triangle hfinXY
    (u := upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K)
  have htri2 := Metric.hausdorffDist_triangle'
    (t := upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K)
    (u := upperOffsetSet (graph (fun θ ↦ f θ + M)) ρ ∩ perpTube a K)
    (s := upperOffsetSet (graph f) ρ ∩ perpTube a K)
    (by rwa [Metric.hausdorffEDist_comm])
  rw [Metric.hausdorffDist_comm (s := upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K)] at htri2
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

private theorem bounded_diff_of_graph_subset_thickening
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : ℝ} (hsub : graph g ⊆ Metric.thickening R (graph (fun θ ↦ ⟪a, θ⟫_ℝ + b))) :
    (∀ θ : EuclideanSpace ℝ (Fin d), |g θ - (⟪a, θ⟫_ℝ + b)| < R * Real.sqrt (1 + ‖a‖ ^ 2)) ∧
      Bornology.IsBounded (Set.range (fun θ ↦ g θ - (⟪a, θ⟫_ℝ + b))) := by
  have hbd : ∀ θ : EuclideanSpace ℝ (Fin d),
      |g θ - (⟪a, θ⟫_ℝ + b)| < R * Real.sqrt (1 + ‖a‖ ^ 2) := fun θ ↦ by
    set T := affineHyperplaneIso a b
    have hNpos : 0 < Real.sqrt (1 + ‖a‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hmem : graphPt d θ (g θ) ∈ Metric.thickening R (graph (fun θ' ↦ ⟪a, θ'⟫_ℝ + b)) :=
      hsub (graphPt_self_mem_graph g θ)
    have hRpos : 0 < R := by
      rcases Metric.mem_thickening_iff.mp hmem with ⟨_, -, hd⟩; exact dist_nonneg.trans_lt hd
    have hTmem : T (graphPt d θ (g θ)) ∈
        Metric.thickening R (graph (0 : EuclideanSpace ℝ (Fin d) → ℝ)) := by
      rw [← affineHyperplaneIso_image_graph a b, ← affineIsometryEquiv_image_thickening]
      exact ⟨graphPt d θ (g θ), hmem, rfl⟩
    rw [← graphPt_paramProj_heightProj (T (graphPt d θ (g θ))),
      graphPt_mem_thickening_iff hRpos.le] at hTmem
    rcases hTmem with ⟨q, hq, hlt⟩
    rw [show heightProj d q = 0 from mem_graph_iff.mp hq, sub_zero] at hlt
    have habs : |heightProj d (T (graphPt d θ (g θ)))| < R := by
      have hsq : |heightProj d (T (graphPt d θ (g θ)))| ^ 2 < R ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg ‖paramProj d q - paramProj d (T (graphPt d θ (g θ)))‖]
      nlinarith [abs_nonneg (heightProj d (T (graphPt d θ (g θ))))]
    rw [heightProj_affineHyperplaneIso, paramProj_graphPt, heightProj_graphPt, abs_div,
      abs_of_pos hNpos] at habs
    exact (div_lt_iff₀ hNpos).mp habs
  refine ⟨hbd, (isCompact_Icc (a := -(R * Real.sqrt (1 + ‖a‖ ^ 2)))
    (b := R * Real.sqrt (1 + ‖a‖ ^ 2))).isBounded.subset fun _ ⟨θ, hθ⟩ ↦
      hθ ▸ abs_le.mp (hbd θ).le⟩

/-- Tubular-neighborhood extension of linear ironing: if `g` is continuous and
`graph g ⊆ Metric.thickening R (graph f)` for an affine function `f`, then `g - f` is bounded and
`S(graph (f + sup (g - f)), ρ) ∩ K^⊥` and `S(graph g, ρ) ∩ K^⊥` converge in Hausdorff distance
to `0`. -/
theorem linear_ironing_thickening_remark (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) {R : ℝ}
    (hsub : graph g ⊆ Metric.thickening R (graph (fun θ ↦ ⟪a, θ⟫_ℝ + b)))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (hKf : K ⊆ graph (fun θ ↦ ⟪a, θ⟫_ℝ + b)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ⟪a, θ⟫_ℝ + b
    let M : ℝ := sSup (Set.range (fun θ ↦ g θ - f θ))
    Bornology.IsBounded (Set.range (fun θ ↦ g θ - f θ)) ∧
      Tendsto
        (fun ρ ↦ Metric.hausdorffDist
          (upperOffsetSet (graph (fun θ ↦ f θ + M)) ρ ∩ perpTube a K)
          (upperOffsetSet (graph g) ρ ∩ perpTube a K))
        atTop (𝓝 0) := by
  intro f M
  obtain ⟨-, hbdd⟩ := bounded_diff_of_graph_subset_thickening a b hsub
  have hf_cont : Continuous f := (innerSL ℝ a).continuous.add continuous_const
  have hg_eq : (fun θ ↦ ⟪a, θ⟫_ℝ + b) + (g - f) = g := by ext θ; simp [f]
  have hrep := linear_ironing_repaired a b (hg.sub hf_cont) hbdd hK hKf
  dsimp only at hrep; rw [hg_eq] at hrep
  exact ⟨hbdd, hrep⟩

/-- Un-shifted Hausdorff limit for `linear_ironing_thickening_remark` when `K.Nonempty`, showing
the limit equals `|sSup (g - f)| / √(1 + ‖a‖²) ≤ R`. -/
theorem linear_ironing_thickening_remark_limit (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) {R : ℝ}
    (hsub : graph g ⊆ Metric.thickening R (graph (fun θ ↦ ⟪a, θ⟫_ℝ + b)))
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKf : K ⊆ graph (fun θ ↦ ⟪a, θ⟫_ℝ + b)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ⟪a, θ⟫_ℝ + b
    let M : ℝ := sSup (Set.range (fun θ ↦ g θ - f θ))
    |M| / Real.sqrt (1 + ‖a‖ ^ 2) ≤ R ∧
      Tendsto
        (fun ρ ↦ Metric.hausdorffDist
          (upperOffsetSet (graph f) ρ ∩ perpTube a K)
          (upperOffsetSet (graph g) ρ ∩ perpTube a K))
        atTop (𝓝 (|M| / Real.sqrt (1 + ‖a‖ ^ 2))) := by
  intro f M
  set N := Real.sqrt (1 + ‖a‖ ^ 2)
  have hNpos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hbd_val, hbdd⟩ := bounded_diff_of_graph_subset_thickening a b hsub
  have hM_abs : |M| / N ≤ R := (div_le_iff₀ hNpos).mpr (abs_le.mpr
    ⟨(abs_le.mp (hbd_val 0).le).1.trans (le_csSup hbdd.bddAbove ⟨0, rfl⟩),
      csSup_le ⟨g 0 - f 0, 0, rfl⟩ fun _ ⟨θ, hθ⟩ ↦ hθ ▸ (abs_le.mp (hbd_val θ).le).2⟩)
  have hf_cont : Continuous f := (innerSL ℝ a).continuous.add continuous_const
  have hg_eq : (fun θ ↦ ⟪a, θ⟫_ℝ + b) + (g - f) = g := by ext θ; simp [f]
  have hlim := linear_ironing_hausdorff_limit a b (hg.sub hf_cont) hbdd hK hKne hKf
  dsimp only at hlim; rw [hg_eq] at hlim
  exact ⟨hM_abs, hlim⟩

/-- Non-degenerate `d = 2` intended-domain witness for linear ironing: on `a = (1, 2) ≠ 0`,
`b = -1`, non-constant oscillatory perturbation `φ(θ) = sin(θ₀) cos(θ₁)` (`sSup (range φ) = 1`),
and closed-ball graph slice `K`, all hypotheses of `linear_ironing_repaired` and
`linear_ironing_hausdorff_limit` hold simultaneously, with repaired Hausdorff distance tending to
`0` and un-shifted Hausdorff distance tending to `1 / √6`. -/
theorem linear_ironing_oscillatory_witness_twoD :
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let b : ℝ := -1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ⟪a, θ⟫_ℝ + b
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ Real.sin (θ 0) * Real.cos (θ 1)
    let K : Set (EuclideanSpace ℝ (Fin 3)) :=
      (fun θ ↦ graphPt 2 θ (f θ)) '' Metric.closedBall 0 1
    a ≠ 0 ∧ Continuous φ ∧ Bornology.IsBounded (Set.range φ) ∧
      φ 0 = 0 ∧ sSup (Set.range φ) = 1 ∧
      IsCompact K ∧ K.Nonempty ∧ K ⊆ graph f ∧
      Tendsto
        (fun ρ ↦ Metric.hausdorffDist
          (upperOffsetSet (graph (fun θ ↦ f θ + 1)) ρ ∩ perpTube a K)
          (upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K))
        atTop (𝓝 0) ∧
      Tendsto
        (fun ρ ↦ Metric.hausdorffDist
          (upperOffsetSet (graph f) ρ ∩ perpTube a K)
          (upperOffsetSet (graph (f + φ)) ρ ∩ perpTube a K))
        atTop (𝓝 (1 / Real.sqrt 6)) := by
  intro a b f φ K
  have ha_ne : a ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [a] at h0
  have hφ_cont : Continuous φ :=
    (Real.continuous_sin.comp (EuclideanSpace.proj 0).continuous).mul
      (Real.continuous_cos.comp (EuclideanSpace.proj 1).continuous)
  have hφ_abs : ∀ θ : EuclideanSpace ℝ (Fin 2), |φ θ| ≤ 1 := fun θ ↦ by
    rw [abs_mul]
    nlinarith [Real.abs_sin_le_one (θ 0), Real.abs_cos_le_one (θ 1),
      abs_nonneg (Real.sin (θ 0)), abs_nonneg (Real.cos (θ 1))]
  have hbdd : Bornology.IsBounded (Set.range φ) :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).isBounded.subset fun _ ⟨θ, hθ⟩ ↦
      hθ ▸ abs_le.mp (hφ_abs θ)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hsup : sSup (Set.range φ) = 1 := by
    refine le_antisymm
      (csSup_le ⟨φ 0, 0, rfl⟩ fun _ ⟨θ, hθ⟩ ↦ hθ ▸ (abs_le.mp (hφ_abs θ)).2) ?_
    let θstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
    have hval : φ θstar = 1 := by simp [φ, θstar]
    exact hval ▸ le_csSup hbdd.bddAbove ⟨θstar, rfl⟩
  have hf_cont : Continuous f := (innerSL ℝ a).continuous.add continuous_const
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image (continuous_graph_embed hf_cont)
  have hK_ne : K.Nonempty :=
    ⟨graphPt 2 0 (f 0), 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hK_sub : K ⊆ graph f := by
    rintro _ ⟨θ, -, rfl⟩; exact graphPt_self_mem_graph f θ
  have ha_sq : 1 + ‖a‖ ^ 2 = 6 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [a]
  have hrep := linear_ironing_repaired a b hφ_cont hbdd hK_cpt hK_sub
  dsimp only at hrep
  rw [hsup] at hrep
  have hlim := linear_ironing_hausdorff_limit a b hφ_cont hbdd hK_cpt hK_ne hK_sub
  dsimp only at hlim
  rw [hsup, abs_one, ha_sq] at hlim
  exact ⟨ha_ne, hφ_cont, hbdd, hφ0, hsup, hK_cpt, hK_ne, hK_sub, hrep, hlim⟩

end LinearIroning

end Papers.arxiv_2505_19527
