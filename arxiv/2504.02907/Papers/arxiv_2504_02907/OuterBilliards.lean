module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Thomas, "Circular Isoptics in
   Flatland", arXiv:2504.02907, https://arxiv.org/abs/2504.02907. Original paper copyright (c)
   2025 Alexander Thomas, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2504_02907.Dynamics

/-!
# Outer Constant-Angle Billiards and Star-Convexity of Isoptics

Section 3 dynamical system and periodicity classification for Alexander Thomas, *Circular isoptics
in Flatland* (`arXiv:2504.02907v1`):

- **Star-convexity of the sub-isoptic region**: for any compact convex body $C \subset \mathbb{R}^2$
  and angle $\alpha \in (0, \pi)$, the region `subIsoptic C α` bounded by the $\alpha$-isoptic
  $C_\alpha$ is star-convex with respect to every point $Q \in C$ (`starConvex_subIsoptic`).
- **Supporting tangent rays and uniqueness on `isoptic C α`**: `IsTangentRay C P v` formalizes an
  unoriented supporting tangent ray from $P \notin C$ to $C$ in unit direction $v$,
  `IsSupportTangentRay C P v` singles out positively oriented supporting tangent rays, and
  `eq_of_isSupportTangentRay_same_dir` proves that at most one point
  $P \in \text{isoptic}\ C\ \alpha$ emits a positively oriented tangent ray in a given direction
  $v$.
- **Outer constant-angle billiards (`IsOuterBilliardOrbit`)**: defined purely geometrically as a
  sequence $(P_n, v_n)$ on $C_\alpha$ where each $v_n$ generates a tangent ray from $P_n$ to $C$,
  $P_{n+1}$ lies on the forward ray from $P_n$ in direction $v_n$, and the forward tangent ray
  from $P_{n+1}$ is disjoint from that of $P_n$. From pure Euclidean geometry we derive
  `outerBilliardOrbit_step_rotation` (showing that the tangent directions rotate by a uniform step
  $\pm(\pi - \alpha)$ along the entire trajectory) and establish global existence on every closed
  disk (`exists_outerBilliardOrbit_closedBall`) and every compact convex body with a circular
  isoptic (`exists_outerBilliardOrbit_of_isCircularIsoptic`).
- **Proposition 3.1 (`outerBilliardOrbit_periodic_iff`)**: an outer constant-angle billiard orbit
  is periodic if and only if $\alpha$ is a rational multiple of $\pi$.

## Main declarations

- `Papers.arxiv_2504_02907.subIsoptic`, `Papers.arxiv_2504_02907.starConvex_subIsoptic`:
  star-convexity of the region enclosed by the $\alpha$-isoptic $C_\alpha$ with respect to every
  point of $C$.
- `Papers.arxiv_2504_02907.IsTangentRay`, `Papers.arxiv_2504_02907.IsSupportTangentRay`,
  `Papers.arxiv_2504_02907.eq_of_isSupportTangentRay_same_dir`: supporting tangent rays and
  uniqueness of the ray anchor on `isoptic C α`.
- `Papers.arxiv_2504_02907.IsOuterBilliardOrbit`,
  `Papers.arxiv_2504_02907.outerBilliardOrbit_step_rotation`,
  `Papers.arxiv_2504_02907.exists_outerBilliardOrbit_closedBall`,
  `Papers.arxiv_2504_02907.exists_outerBilliardOrbit_of_isCircularIsoptic`: geometric outer
  constant-angle billiard trajectories, derived uniform rotation of ray directions, and global
  existence on disks and circular-isoptic bodies.
- `Papers.arxiv_2504_02907.outerBilliardOrbit_periodic_iff`: periodicity criterion
  (Proposition 3.1).

## Source correspondence

Source: `Circular-isoptics-final.tex` (`arXiv:2504.02907v1`).

- Section 3 (`\section{A strange billiards}`, lines 502–516): `subIsoptic`,
  `starConvex_subIsoptic`, `IsTangentRay`, `IsSupportTangentRay`, `IsOuterBilliardOrbit`,
  `outerBilliardOrbit_step_rotation`, `outerBilliardOrbit_periodic_iff`.

## Formalization notes

- In Section 3 (lines 504–516), the paper asserts that for any compact convex set $C$ and any
  exterior point $P \notin C$ with tangent ray $(P, v)$, there exists a unique point $P'$ on the
  tangent ray with the same angle of sight $\alpha$, implicitly assuming $\partial C$ is
  $C^1$-smooth so that $P'$ exists and has a tangent ray disjoint from $P P'$. On a convex polygon
  with corners, the angle of sight along a tangent ray can drop strictly below $\alpha$ past a
  vertex without returning to $\alpha$. Accordingly, `IsOuterBilliardOrbit` specifies a valid
  infinite trajectory geometrically, `exists_outerBilliardOrbit_closedBall` establishes global
  existence on smooth disks, and `outerBilliardOrbit_periodic_iff` proves Proposition 3.1 for all
  valid orbits on any compact convex body $C$. See `README.md#formalization-notes` and
  `Papers/arxiv_2504_02907/ErrataWitnesses.lean`.
-/

public section

open Set Real
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2504_02907

/-! ### Star-convexity of the region bounded by the $\alpha$-isoptic $C_\alpha$ -/

/-- The region
$\{P \in \mathbb{R}^2 \mid P \in C \text{ or } \alpha \le \text{angleOfSight}\ C\ P\}$
enclosed by the $\alpha$-isoptic $C_\alpha$. -/
def subIsoptic (C : ConvexBody Plane) (α : ℝ) : Set Plane :=
  {P : Plane | P ∈ (C : Set Plane) ∨ α ≤ angleOfSight C P}

/-- Definitional unfolding of `subIsoptic`. -/
theorem subIsoptic_def (C : ConvexBody Plane) (α : ℝ) :
    subIsoptic C α = {P : Plane | P ∈ (C : Set Plane) ∨ α ≤ angleOfSight C P} := (rfl)

/-- Membership in `subIsoptic C α`. -/
theorem mem_subIsoptic_iff {C : ConvexBody Plane} {α : ℝ} {P : Plane} :
    P ∈ subIsoptic C α ↔ P ∈ (C : Set Plane) ∨ α ≤ angleOfSight C P := Iff.rfl

/-- Every point of `isoptic C α` lies in `subIsoptic C α`. -/
theorem isoptic_subset_subIsoptic (C : ConvexBody Plane) (α : ℝ) :
    isoptic C α ⊆ subIsoptic C α := by
  intro P hP
  rw [isoptic_def] at hP
  exact Or.inr hP.2.ge

/-- The region `subIsoptic C α` bounded by $C_\alpha$ is star-convex with respect to every point
$Q \in C$. -/
theorem starConvex_subIsoptic (C : ConvexBody Plane) (α : ℝ) {Q : Plane}
    (hQ : Q ∈ (C : Set Plane)) :
    StarConvex ℝ Q (subIsoptic C α) := by
  intro P hP a b ha hb hab
  rcases hP with hPC | hPang
  · exact Or.inl (C.convex hQ hPC ha hb hab)
  · by_cases hPtC : a • Q + b • P ∈ (C : Set Plane)
    · exact Or.inl hPtC
    · refine Or.inr (hPang.trans (angleOfSight_le_iff.mpr fun A hAC B hBC ↦ ?_))
      have hb_pos : 0 < b := by
        refine lt_of_le_of_ne hb fun hb0 ↦ hPtC ?_
        have ha1 : a = 1 := by linarith
        rw [← hb0, ha1, one_smul, zero_smul, add_zero]
        exact hQ
      set A₁ : Plane := a • Q + b • A
      set B₁ : Plane := a • Q + b • B
      have hA₁C : A₁ ∈ (C : Set Plane) := C.convex hQ hAC ha hb hab
      have hB₁C : B₁ ∈ (C : Set Plane) := C.convex hQ hBC ha hb hab
      have hA₁_sub : A₁ - (a • Q + b • P) = b • (A - P) := by
        dsimp [A₁]; module
      have hB₁_sub : B₁ - (a • Q + b • P) = b • (B - P) := by
        dsimp [B₁]; module
      have hang_eq : InnerProductGeometry.angle (A - P) (B - P) =
          InnerProductGeometry.angle (A₁ - (a • Q + b • P)) (B₁ - (a • Q + b • P)) := by
        rw [hA₁_sub, hB₁_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ hb_pos,
          InnerProductGeometry.angle_smul_right_of_pos _ _ hb_pos]
      rw [hang_eq]
      exact angle_sub_le_angleOfSight hA₁C hB₁C

/-! ### Supporting tangent rays and uniqueness on `isoptic C α` -/

/-- `(P, v)` is a supporting tangent ray from `P ∉ C` to `C`: `v` is a unit vector, the open
forward ray `{P + t • v | 0 < t}` meets `C`, and the line through `P` in direction `v` bounds a
closed half-plane containing `C`. -/
def IsTangentRay (C : ConvexBody Plane) (P v : Plane) : Prop :=
  P ∉ (C : Set Plane) ∧ ‖v‖ = 1 ∧
    (∃ Q ∈ (C : Set Plane), ∃ t : ℝ, 0 < t ∧ Q = P + t • v) ∧
    (∃ u : Plane, ‖u‖ = 1 ∧ inner ℝ v u = 0 ∧ ∀ Z ∈ (C : Set Plane), inner ℝ Z u ≤ inner ℝ P u)

/-- Definitional unfolding of `IsTangentRay`. -/
theorem isTangentRay_def (C : ConvexBody Plane) (P v : Plane) :
    IsTangentRay C P v =
      (P ∉ (C : Set Plane) ∧ ‖v‖ = 1 ∧
        (∃ Q ∈ (C : Set Plane), ∃ t : ℝ, 0 < t ∧ Q = P + t • v) ∧
        (∃ u : Plane, ‖u‖ = 1 ∧ inner ℝ v u = 0 ∧
          ∀ Z ∈ (C : Set Plane), inner ℝ Z u ≤ inner ℝ P u)) := (rfl)

/-- `(P, v)` is a positively oriented supporting tangent ray from `P ∉ C` to `C`: `v` is a unit
tangent vector `planarTangentVec ψ` along a supporting line `⟨x, e(ψ)⟩ = h_C(e(ψ))` passing
through `P`, and the forward ray `{P + t • v | t > 0}` meets `C`. -/
def IsSupportTangentRay (C : ConvexBody Plane) (P v : Plane) : Prop :=
  P ∉ (C : Set Plane) ∧ ‖v‖ = 1 ∧
    ∃ ψ : ℝ, v = ConvexBody.planarTangentVec ψ ∧
      inner ℝ P (ConvexBody.planarUnitVec ψ) = C.innerSupportFun (ConvexBody.planarUnitVec ψ) ∧
      ∃ Q ∈ (C : Set Plane), ∃ t : ℝ, 0 < t ∧ Q = P + t • v

/-- Definitional unfolding of `IsSupportTangentRay`. -/
theorem isSupportTangentRay_def (C : ConvexBody Plane) (P v : Plane) :
    IsSupportTangentRay C P v =
      (P ∉ (C : Set Plane) ∧ ‖v‖ = 1 ∧
        ∃ ψ : ℝ, v = ConvexBody.planarTangentVec ψ ∧
          inner ℝ P (ConvexBody.planarUnitVec ψ) =
            C.innerSupportFun (ConvexBody.planarUnitVec ψ) ∧
          ∃ Q ∈ (C : Set Plane), ∃ t : ℝ, 0 < t ∧ Q = P + t • v) := (rfl)

/-- Every positively oriented supporting tangent ray is a tangent ray. -/
theorem IsSupportTangentRay.isTangentRay {C : ConvexBody Plane} {P v : Plane}
    (h : IsSupportTangentRay C P v) : IsTangentRay C P v := by
  rcases h with ⟨hPC, hv, ψ, rfl, hsupp, hQ⟩
  refine ⟨hPC, hv, hQ, ConvexBody.planarUnitVec ψ, ConvexBody.norm_planarUnitVec ψ, ?_,
    fun Z hZ ↦ hsupp ▸ C.inner_le_innerSupportFun _ hZ⟩
  rw [real_inner_comm, ConvexBody.inner_planarUnitVec_planarTangentVec]

private noncomputable def planeReflectEquiv : Plane ≃ₗ[ℝ] Plane where
  toFun x := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0, -x 1]
  map_add' x y := by
    apply plane_eq_of_coords
    · simp
    · simp; ring
  map_smul' r x := by apply plane_eq_of_coords <;> simp
  invFun x := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 0, -x 1]
  left_inv x := by apply plane_eq_of_coords <;> simp
  right_inv x := by apply plane_eq_of_coords <;> simp

private noncomputable def planeReflect : Plane ≃ₗᵢ[ℝ] Plane :=
  { planeReflectEquiv with
    norm_map' x := by
      have hsq : ‖planeReflectEquiv x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_plane_eq, norm_sq_plane_eq]
        change x 0 ^ 2 + (-x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
        ring
      nlinarith [norm_nonneg (planeReflectEquiv x), norm_nonneg x] }

private lemma planeReflect_zero (x : Plane) : planeReflect x 0 = x 0 := rfl
private lemma planeReflect_one (x : Plane) : planeReflect x 1 = -x 1 := rfl

private lemma planeReflect_involutive (x : Plane) : planeReflect (planeReflect x) = x := by
  apply plane_eq_of_coords <;> simp [planeReflect_zero, planeReflect_one]

private lemma planeReflect_planarUnitVec (ψ : ℝ) :
    planeReflect (ConvexBody.planarUnitVec ψ) = ConvexBody.planarUnitVec (-ψ) := by
  apply plane_eq_of_coords <;>
    simp [planeReflect_zero, planeReflect_one, ConvexBody.planarUnitVec_zero_coord,
      ConvexBody.planarUnitVec_one_coord]

private lemma planeReflect_neg_planarTangentVec (ψ : ℝ) :
    planeReflect (-ConvexBody.planarTangentVec ψ) = ConvexBody.planarTangentVec (-ψ) := by
  apply plane_eq_of_coords <;>
    simp [planeReflect_zero, planeReflect_one, ConvexBody.planarTangentVec_zero_coord,
      ConvexBody.planarTangentVec_one_coord]

private lemma planeReflect_planarRotation (θ : ℝ) (x : Plane) :
    planeReflect (planarRotation θ x) = planarRotation (-θ) (planeReflect x) := by
  apply plane_eq_of_coords
  · simp [planeReflect_zero, planeReflect_one, planarRotation_zero_coord]
  · simp [planeReflect_zero, planeReflect_one, planarRotation_one_coord]; ring

private lemma eq_or_eq_neg_planarTangentVec_of_orth {ψ : ℝ} {w : Plane}
    (hw : ‖w‖ = 1) (horth : inner ℝ w (ConvexBody.planarUnitVec ψ) = 0) :
    w = ConvexBody.planarTangentVec ψ ∨ w = -ConvexBody.planarTangentVec ψ := by
  have hdec := plane_decomp_unitVec ψ w
  rw [horth, zero_smul, zero_add] at hdec
  set c := inner ℝ w (ConvexBody.planarTangentVec ψ)
  have hc_abs : |c| = 1 := by
    have hn := congr_arg norm hdec
    rw [hw, norm_smul, Real.norm_eq_abs, ConvexBody.norm_planarTangentVec, mul_one] at hn
    exact hn.symm
  rcases abs_eq (zero_le_one' ℝ) |>.mp hc_abs with hc1 | hcn1
  · exact Or.inl (by rw [hdec, hc1, one_smul])
  · exact Or.inr (by rw [hdec, hcn1, neg_one_smul])

private lemma isTangentRay_cases {C : ConvexBody Plane} {P v : Plane}
    (hray : IsTangentRay C P v) :
    IsSupportTangentRay C P v ∨
      IsSupportTangentRay (C.map planeReflect.toContinuousLinearMap)
        (planeReflect P) (planeReflect v) := by
  rcases hray with ⟨hPC, hv_norm, ⟨Q, hQC, t, ht, hQ_eq⟩, ⟨u, hu_norm, horth, hhalf⟩⟩
  obtain ⟨ψ, hψ⟩ := exists_angle_unitVec hu_norm
  rw [← hψ] at horth hhalf
  have hsupp : inner ℝ P (ConvexBody.planarUnitVec ψ) =
      C.innerSupportFun (ConvexBody.planarUnitVec ψ) := by
    refine le_antisymm ?_ (C.innerSupportFun_le_iff.mpr hhalf)
    have hPQ : inner ℝ P (ConvexBody.planarUnitVec ψ) =
        inner ℝ Q (ConvexBody.planarUnitVec ψ) := by
      rw [hQ_eq, inner_add_left, real_inner_smul_left, horth, mul_zero, add_zero]
    rw [hPQ]
    exact C.inner_le_innerSupportFun _ hQC
  rcases eq_or_eq_neg_planarTangentVec_of_orth hv_norm horth with hv_pos | hv_neg
  · exact Or.inl ⟨hPC, hv_norm, ψ, hv_pos, hsupp, Q, hQC, t, ht, hQ_eq⟩
  · right
    set C' := C.map planeReflect.toContinuousLinearMap
    have hPC' : planeReflect P ∉ (C' : Set Plane) := by
      intro hmem
      obtain ⟨x, hx, heq⟩ := ConvexBody.mem_map.mp hmem
      exact hPC (planeReflect.injective heq ▸ hx)
    have hsupp' : inner ℝ (planeReflect P) (ConvexBody.planarUnitVec (-ψ)) =
        C'.innerSupportFun (ConvexBody.planarUnitVec (-ψ)) := by
      rw [← planeReflect_planarUnitVec, planeReflect.inner_map_map, hsupp]
      refine le_antisymm ?_ (C'.innerSupportFun_le_iff.mpr ?_)
      · obtain ⟨x, hxC, hx_eq⟩ := C.exists_mem_inner_eq_innerSupportFun (ConvexBody.planarUnitVec ψ)
        rw [← hx_eq, ← planeReflect.inner_map_map]
        exact C'.inner_le_innerSupportFun _ (ConvexBody.mem_map.mpr ⟨x, hxC, rfl⟩)
      · intro z hz
        obtain ⟨x, hxC, rfl⟩ := ConvexBody.mem_map.mp hz
        change inner ℝ (planeReflect x) (planeReflect (ConvexBody.planarUnitVec ψ)) ≤ _
        rw [planeReflect.inner_map_map]
        exact C.inner_le_innerSupportFun _ hxC
    refine ⟨hPC', by rw [planeReflect.norm_map, hv_norm], -ψ,
      by rw [hv_neg, planeReflect_neg_planarTangentVec], hsupp',
      planeReflect Q, ConvexBody.mem_map.mpr ⟨Q, hQC, rfl⟩, t, ht, ?_⟩
    rw [hQ_eq, map_add, map_smul]

/-- Polar-angle sector representation for `C - P` when `⟨Z - P, e(ψ)⟩ ≤ 0` for all `Z ∈ C`. -/
private lemma support_halfplane_sector {C : ConvexBody Plane} {P : Plane} {ψ : ℝ}
    (hPC : P ∉ (C : Set Plane))
    (hhalf : ∀ Z ∈ (C : Set Plane), inner ℝ (Z - P) (ConvexBody.planarUnitVec ψ) ≤ 0)
    {Z : Plane} (hZC : Z ∈ (C : Set Plane)) :
    ∃ θ ∈ Icc (ψ + Real.pi / 2) (ψ + 3 * Real.pi / 2),
      Z - P = ‖Z - P‖ • ConvexBody.planarUnitVec θ ∧
      InnerProductGeometry.angle (ConvexBody.planarTangentVec ψ) (Z - P) =
        θ - (ψ + Real.pi / 2) := by
  have hZP_ne : Z - P ≠ 0 := sub_ne_zero.mpr fun h ↦ hPC (h ▸ hZC)
  have hZP_pos : 0 < ‖Z - P‖ := norm_pos_iff.mpr hZP_ne
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := exists_polar_coords_in_Icc (Z - P) (ψ + Real.pi / 2)
  rw [show ψ + Real.pi / 2 + 2 * Real.pi = ψ + 5 * Real.pi / 2 by ring] at hθ₀_mem
  have hle_half := hhalf Z hZC
  rw [hθ₀_eq, real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec] at hle_half
  have hcos_le : Real.cos (θ₀ - ψ) ≤ 0 := nonpos_of_mul_nonpos_right hle_half hZP_pos
  rcases lt_or_eq_of_le hθ₀_mem.2 with hlt | heq
  · have hθ_le : θ₀ ≤ ψ + 3 * Real.pi / 2 := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < Real.cos (θ₀ - ψ) := by
        rw [show θ₀ - ψ = 2 * Real.pi - (ψ + 2 * Real.pi - θ₀) by ring, Real.cos_two_pi_sub]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      linarith
    have hang_eq : InnerProductGeometry.angle (ConvexBody.planarTangentVec ψ) (Z - P) =
        θ₀ - (ψ + Real.pi / 2) := by
      rw [planarTangentVec_eq_planarUnitVec, hθ₀_eq,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hZP_pos,
        angle_planarUnitVec_eq_abs_sub
          (by rw [abs_le]; constructor <;> linarith [hθ₀_mem.1, hθ_le, Real.pi_pos]),
        abs_of_nonpos (sub_nonpos.mpr hθ₀_mem.1)]
      ring
    exact ⟨θ₀, ⟨hθ₀_mem.1, hθ_le⟩, hθ₀_eq, hang_eq⟩
  · have h_eq2 : Z - P = ‖Z - P‖ • ConvexBody.planarUnitVec (ψ + Real.pi / 2) := by
      conv_lhs => rw [hθ₀_eq]
      rw [heq, show ψ + 5 * Real.pi / 2 = (ψ + Real.pi / 2) + 2 * Real.pi by ring,
        ConvexBody.planarUnitVec_add_two_pi]
    have hang_eq : InnerProductGeometry.angle (ConvexBody.planarTangentVec ψ) (Z - P) =
        (ψ + Real.pi / 2) - (ψ + Real.pi / 2) := by
      rw [planarTangentVec_eq_planarUnitVec]
      conv_lhs => rw [h_eq2]
      rw [InnerProductGeometry.angle_smul_right_of_pos _ _ hZP_pos,
        InnerProductGeometry.angle_self
          (fun h0 ↦ by have h1 := congr_arg norm h0; simp [ConvexBody.norm_planarUnitVec] at h1),
        sub_self]
    exact ⟨ψ + Real.pi / 2, ⟨le_rfl, by linarith [Real.pi_pos]⟩, h_eq2, hang_eq⟩

/-- Helper inequality: for $r > 0$, $s > 0$, and $0 < \alpha < \pi$,
$(r \cos \alpha - s) / \sqrt{r^2 - 2 r s \cos \alpha + s^2} < \cos \alpha$. -/
private lemma chord_cos_strict_lt {r s α : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hα0 : 0 < α) (hαpi : α < Real.pi) :
    (r * Real.cos α - s) / Real.sqrt (r ^ 2 - 2 * r * s * Real.cos α + s ^ 2) <
      Real.cos α := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hsc := Real.sin_sq_add_cos_sq α
  have h1_sub : 0 < 1 - Real.cos α ^ 2 := by nlinarith [sq_pos_of_pos hsin_pos]
  have hrad_pos : 0 < r ^ 2 - 2 * r * s * Real.cos α + s ^ 2 := by
    have hcos_lt : Real.cos α < 1 := by
      have : Real.cos α ^ 2 < 1 := by linarith
      nlinarith
    have hid : r ^ 2 - 2 * r * s * Real.cos α + s ^ 2 =
        (r - s) ^ 2 + 2 * r * s * (1 - Real.cos α) := by ring
    have hpos2 : 0 < 2 * r * s * (1 - Real.cos α) := by
      have : 0 < 1 - Real.cos α := by linarith
      positivity
    linarith [sq_nonneg (r - s)]
  have hsqrt_pos : 0 < Real.sqrt (r ^ 2 - 2 * r * s * Real.cos α + s ^ 2) :=
    Real.sqrt_pos.mpr hrad_pos
  rw [div_lt_iff₀ hsqrt_pos]
  by_cases hnum : r * Real.cos α - s ≤ 0
  · by_cases hcos_nn : 0 ≤ Real.cos α
    · by_cases hcos0 : Real.cos α = 0
      · rw [hcos0]; linarith
      · have hcos_pos : 0 < Real.cos α := lt_of_le_of_ne hcos_nn (Ne.symm hcos0)
        have hrhs : 0 < Real.cos α * Real.sqrt (r ^ 2 - 2 * r * s * Real.cos α + s ^ 2) :=
          mul_pos hcos_pos hsqrt_pos
        linarith
    · push Not at hcos_nn
      have hlhs_neg : r * Real.cos α - s < 0 := by nlinarith
      have hrhs_neg : Real.cos α * Real.sqrt (r ^ 2 - 2 * r * s * Real.cos α + s ^ 2) < 0 :=
        mul_neg_of_neg_of_pos hcos_nn hsqrt_pos
      have hsq : (Real.cos α * Real.sqrt (r ^ 2 - 2 * r * s * Real.cos α + s ^ 2)) ^ 2 <
          (r * Real.cos α - s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad_pos.le]
        have hdiff : (r * Real.cos α - s) ^ 2 -
            Real.cos α ^ 2 * (r ^ 2 - 2 * r * s * Real.cos α + s ^ 2) =
            s * (1 - Real.cos α ^ 2) * (s - 2 * r * Real.cos α) := by ring
        have hpos_prod : 0 < s * (1 - Real.cos α ^ 2) * (s - 2 * r * Real.cos α) := by
          have : 0 < s - 2 * r * Real.cos α := by nlinarith
          positivity
        linarith
      nlinarith
  · push Not at hnum
    have hcos_pos : 0 < Real.cos α := by nlinarith
    have hrhs_pos : 0 < Real.cos α * Real.sqrt (r ^ 2 - 2 * r * s * Real.cos α + s ^ 2) :=
      mul_pos hcos_pos hsqrt_pos
    have hsq : (r * Real.cos α - s) ^ 2 <
        (Real.cos α * Real.sqrt (r ^ 2 - 2 * r * s * Real.cos α + s ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_pos.le]
      have hdiff : Real.cos α ^ 2 * (r ^ 2 - 2 * r * s * Real.cos α + s ^ 2) -
          (r * Real.cos α - s) ^ 2 =
          s * (1 - Real.cos α ^ 2) * (2 * r * Real.cos α - s) := by ring
      have hpos_prod : 0 < s * (1 - Real.cos α ^ 2) * (2 * r * Real.cos α - s) := by
        have : 0 < 2 * r * Real.cos α - s := by nlinarith
        positivity
      linarith
    nlinarith

/-- Uniqueness of the ray anchor on `isoptic C α`: if `P₁, P₂ ∈ isoptic C α` (`0 < α < π`) both
emit positively oriented supporting tangent rays to `C` in the **same** unit direction `v`, then
`P₁ = P₂`. -/
theorem eq_of_isSupportTangentRay_same_dir {C : ConvexBody Plane} {α : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi) {P₁ P₂ v : Plane}
    (hP₁_iso : P₁ ∈ isoptic C α) (hP₂_iso : P₂ ∈ isoptic C α)
    (hray₁ : IsSupportTangentRay C P₁ v) (hray₂ : IsSupportTangentRay C P₂ v) :
    P₁ = P₂ := by
  by_contra hne
  rcases hray₁ with ⟨hP₁C, hv_norm, ψ₁, hv₁, hsupp₁, Q₁, hQ₁C, t₁, ht₁, hQ₁_eq⟩
  rcases hray₂ with ⟨hP₂C, _, ψ₂, hv₂, hsupp₂, Q₂, hQ₂C, t₂, ht₂, hQ₂_eq⟩
  have he_eq : ConvexBody.planarUnitVec ψ₁ = ConvexBody.planarUnitVec ψ₂ := by
    have hv_eq : ConvexBody.planarTangentVec ψ₁ = ConvexBody.planarTangentVec ψ₂ :=
      hv₁.symm.trans hv₂
    have h1 : ConvexBody.planarUnitVec (ψ₁ + Real.pi / 2) =
        ConvexBody.planarUnitVec (ψ₂ + Real.pi / 2) := by
      simpa [planarTangentVec_eq_planarUnitVec] using hv_eq
    apply plane_eq_of_coords
    · have h1' := congr_arg (fun p : Plane ↦ p 1) h1
      simp only [ConvexBody.planarUnitVec_one_coord, Real.sin_add_pi_div_two] at h1'
      simpa [ConvexBody.planarUnitVec_zero_coord] using h1'
    · have h0 := congr_arg (fun p : Plane ↦ p 0) h1
      simp only [ConvexBody.planarUnitVec_zero_coord, Real.cos_add_pi_div_two] at h0
      simp only [ConvexBody.planarUnitVec_one_coord]
      linarith
  have hdiff_orth : inner ℝ (P₂ - P₁) (ConvexBody.planarUnitVec ψ₁) = 0 := by
    rw [inner_sub_left, hsupp₁, he_eq, hsupp₂, sub_self]
  have hdiff_decomp := plane_decomp_unitVec ψ₁ (P₂ - P₁)
  rw [hdiff_orth, zero_smul, zero_add, ← hv₁] at hdiff_decomp
  set s : ℝ := inner ℝ (P₂ - P₁) v
  have hs_ne : s ≠ 0 := by
    intro hs0
    apply hne
    rw [← sub_eq_zero, ← neg_sub P₂ P₁, hdiff_decomp, hs0, zero_smul, neg_zero]
  suffices hstrict : ∀ (A B Q : Plane) (s' t' : ℝ),
      A ∈ isoptic C α → B ∈ isoptic C α → A ∉ (C : Set Plane) → B ∉ (C : Set Plane) →
      inner ℝ A (ConvexBody.planarUnitVec ψ₁) = C.innerSupportFun (ConvexBody.planarUnitVec ψ₁) →
      Q ∈ (C : Set Plane) → 0 < t' → Q = B + t' • v → 0 < s' → B - A = s' • v → False by
    rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
    · have hBA : P₁ - P₂ = (-s) • v := by
        calc P₁ - P₂ = -(P₂ - P₁) := (neg_sub P₂ P₁).symm
          _ = -(s • v) := by rw [hdiff_decomp]
          _ = (-s) • v := by module
      exact hstrict P₂ P₁ Q₁ (-s) t₁ hP₂_iso hP₁_iso hP₂C hP₁C
        (by rw [he_eq]; exact hsupp₂) hQ₁C ht₁ hQ₁_eq (by linarith) hBA
    · exact hstrict P₁ P₂ Q₂ s t₂ hP₁_iso hP₂_iso hP₁C hP₂C hsupp₁ hQ₂C ht₂ hQ₂_eq hs_pos
        hdiff_decomp
  intro A B Q s' t' hA_iso hB_iso hAC hBC hAsupp hQC ht' hQ_eq hs' hBA
  rw [isoptic_def] at hA_iso hB_iso
  have hv_unit : v = ConvexBody.planarUnitVec (ψ₁ + Real.pi / 2) := by
    rw [hv₁, planarTangentVec_eq_planarUnitVec]
  have hQ_sub_A : Q - A = (s' + t') • v := by
    calc Q - A = (B + t' • v) - A := by rw [hQ_eq]
      _ = (B - A) + t' • v := by module
      _ = s' • v + t' • v := by rw [hBA]
      _ = (s' + t') • v := by module
  have hQA_pos : 0 < s' + t' := by linarith
  have hang_v : ∀ Z ∈ (C : Set Plane), InnerProductGeometry.angle v (Z - A) ≤ α := by
    intro Z hZC
    have h1 : InnerProductGeometry.angle (Q - A) (Z - A) ≤ α :=
      hA_iso.2 ▸ angle_sub_le_angleOfSight hQC hZC
    rwa [hQ_sub_A, InnerProductGeometry.angle_smul_left_of_pos _ _ hQA_pos] at h1
  have hhalf_A : ∀ Z ∈ (C : Set Plane), inner ℝ (Z - A) (ConvexBody.planarUnitVec ψ₁) ≤ 0 :=
    fun Z hZC ↦ by
      rw [inner_sub_left, hAsupp]
      exact sub_nonpos.mpr (C.inner_le_innerSupportFun _ hZC)
  obtain ⟨X, hXC, Y, hYC, hXY⟩ := exists_mem_angleOfSight_eq C hAC
  rw [hA_iso.2] at hXY
  obtain ⟨θX, hθX_mem, hθX_eq, hθX_ang⟩ := support_halfplane_sector hAC hhalf_A hXC
  obtain ⟨θY, hθY_mem, hθY_eq, hθY_ang⟩ := support_halfplane_sector hAC hhalf_A hYC
  rw [← hv₁] at hθX_ang hθY_ang
  have hX_pos : 0 < ‖X - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hAC (h ▸ hXC))
  have hY_pos : 0 < ‖Y - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hAC (h ▸ hYC))
  have hXY_abs : |θX - θY| = α := by
    have h1 := hXY
    rw [hθX_eq, hθY_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ hX_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hY_pos,
      angle_planarUnitVec_eq_abs_sub
        (by rw [abs_le]; constructor <;>
          linarith [hθX_mem.1, hθX_mem.2, hθY_mem.1, hθY_mem.2])] at h1
    exact h1
  have hX_le : θX - (ψ₁ + Real.pi / 2) ≤ α := hθX_ang ▸ hang_v X hXC
  have hY_le : θY - (ψ₁ + Real.pi / 2) ≤ α := hθY_ang ▸ hang_v Y hYC
  have hex_Z : ∃ Z ∈ (C : Set Plane),
      Z - A = ‖Z - A‖ • ConvexBody.planarUnitVec (ψ₁ + Real.pi / 2 + α) := by
    rcases le_total θY θX with hYX | hXY_le
    · rw [abs_of_nonneg (sub_nonneg.mpr hYX)] at hXY_abs
      have hθX_val : θX = ψ₁ + Real.pi / 2 + α := by linarith [hθY_mem.1]
      exact ⟨X, hXC, hθX_val ▸ hθX_eq⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hXY_le)] at hXY_abs
      have hθY_val : θY = ψ₁ + Real.pi / 2 + α := by linarith [hθX_mem.1]
      exact ⟨Y, hYC, hθY_val ▸ hθY_eq⟩
  obtain ⟨Z, hZC, hZ_eq⟩ := hex_Z
  set rZ := ‖Z - A‖
  have hrZ_pos : 0 < rZ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hAC (h ▸ hZC))
  have hZB_le : InnerProductGeometry.angle v (Z - B) ≤ α := by
    have h1 : InnerProductGeometry.angle (Q - B) (Z - B) ≤ α :=
      hB_iso.2 ▸ angle_sub_le_angleOfSight hQC hZC
    rwa [show Q - B = t' • v by rw [hQ_eq]; module,
      InnerProductGeometry.angle_smul_left_of_pos _ _ ht'] at h1
  have hZB_eq : Z - B = rZ • ConvexBody.planarUnitVec (ψ₁ + Real.pi / 2 + α) - s' • v := by
    calc Z - B = (Z - A) - (B - A) := by module
      _ = rZ • ConvexBody.planarUnitVec (ψ₁ + Real.pi / 2 + α) - s' • v := by rw [hZ_eq, hBA]
  have hcos_ZB : Real.cos (InnerProductGeometry.angle v (Z - B)) =
      (rZ * Real.cos α - s') / Real.sqrt (rZ ^ 2 - 2 * rZ * s' * Real.cos α + s' ^ 2) := by
    rw [InnerProductGeometry.cos_angle, hv_norm, one_mul]
    have hdot : inner ℝ v (Z - B) = rZ * Real.cos α - s' := by
      rw [hZB_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, hv_unit,
        ConvexBody.inner_planarUnitVec_planarUnitVec,
        show ψ₁ + Real.pi / 2 - (ψ₁ + Real.pi / 2 + α) = -α by ring, Real.cos_neg]
    have hnorm : ‖Z - B‖ = Real.sqrt (rZ ^ 2 - 2 * rZ * s' * Real.cos α + s' ^ 2) := by
      have hsq : ‖Z - B‖ ^ 2 = rZ ^ 2 - 2 * rZ * s' * Real.cos α + s' ^ 2 := by
        rw [hZB_eq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          ConvexBody.norm_planarUnitVec, one_pow, mul_one,
          real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, hv_unit,
          ConvexBody.inner_planarUnitVec_planarUnitVec,
          ConvexBody.inner_planarUnitVec_planarUnitVec,
          show ψ₁ + Real.pi / 2 + α - (ψ₁ + Real.pi / 2) = α by ring,
          show ψ₁ + Real.pi / 2 - (ψ₁ + Real.pi / 2 + α) = -α by ring, Real.cos_neg]
        ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hdot, hnorm]
  have hcos_lt : Real.cos (InnerProductGeometry.angle v (Z - B)) < Real.cos α := by
    rw [hcos_ZB]
    exact chord_cos_strict_lt hrZ_pos hs' hα0 hαpi
  have hcos_mono := Real.cos_le_cos_of_nonneg_of_le_pi
    (InnerProductGeometry.angle_nonneg v (Z - B)) hαpi.le hZB_le
  linarith

/-- Single-step geometric rotation theorem for positively oriented tangent rays: if `P, P' ∈
isoptic C α` (`0 < α < π`), `(P, v)` is a positively oriented supporting tangent ray, `P' = P +
t • v` (`t > 0`), `(P', v')` is a supporting tangent ray, and the forward rays from `P` and `P'`
are disjoint, then `v' = planarRotation (π - α) v` and `(P', v')` is again positively oriented. -/
private lemma step_of_isSupportTangentRay {C : ConvexBody Plane} {α : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi) {P P' v v' : Plane} {t : ℝ}
    (hP_iso : P ∈ isoptic C α) (hP'_iso : P' ∈ isoptic C α)
    (hray : IsSupportTangentRay C P v) (ht : 0 < t) (hP'_eq : P' = P + t • v)
    (hray' : IsTangentRay C P' v')
    (hdisj : Disjoint {X : Plane | ∃ s : ℝ, 0 < s ∧ X = P + s • v}
      {X : Plane | ∃ s : ℝ, 0 < s ∧ X = P' + s • v'}) :
    v' = planarRotation (Real.pi - α) v ∧ IsSupportTangentRay C P' v' := by
  have hray_copy := hray
  rcases hray with ⟨hPC, hv_norm, ψ, hv_eq, hsupp, Q, hQC, t_Q, ht_Q, hQ_eq⟩
  have hP'C : P' ∉ (C : Set Plane) := (mem_isoptic_iff.mp hP'_iso).1
  have hP'_ang : angleOfSight C P' = α := (mem_isoptic_iff.mp hP'_iso).2
  have hsupp_P' : inner ℝ P' (ConvexBody.planarUnitVec ψ) =
      C.innerSupportFun (ConvexBody.planarUnitVec ψ) := by
    rw [hP'_eq, inner_add_left, hsupp, real_inner_smul_left, hv_eq, real_inner_comm,
      ConvexBody.inner_planarUnitVec_planarTangentVec, mul_zero, add_zero]
  have ht_gt : t_Q < t := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hP'C (hP'_eq ▸ hQ_eq ▸ hQC)
    · have hray_P'_v : IsSupportTangentRay C P' v :=
        ⟨hP'C, hv_norm, ψ, hv_eq, hsupp_P', Q, hQC, t_Q - t, sub_pos.mpr hlt,
          by rw [hQ_eq, hP'_eq]; module⟩
      have hPP' := eq_of_isSupportTangentRay_same_dir hα0 hαpi hP_iso hP'_iso hray_copy hray_P'_v
      have htv0 : t • v = 0 := by
        calc t • v = P' - P := by rw [hP'_eq]; abel
          _ = 0 := sub_eq_zero.mpr hPP'.symm
      have hnorm0 := congr_arg norm htv0
      rw [norm_smul, Real.norm_of_nonneg ht.le, hv_norm, mul_one, norm_zero] at hnorm0
      linarith
  set s₀ : ℝ := t - t_Q
  have hs₀_pos : 0 < s₀ := sub_pos.mpr ht_gt
  have hneg_v_unit : -v = ConvexBody.planarUnitVec (ψ + 3 * Real.pi / 2) := by
    rw [hv_eq]
    apply plane_eq_of_coords
    · simp [ConvexBody.planarTangentVec_zero_coord, ConvexBody.planarUnitVec_zero_coord,
        show ψ + 3 * Real.pi / 2 = (ψ + Real.pi / 2) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_add_pi_div_two]
    · simp [ConvexBody.planarTangentVec_one_coord, ConvexBody.planarUnitVec_one_coord,
        show ψ + 3 * Real.pi / 2 = (ψ + Real.pi / 2) + Real.pi by ring,
        Real.sin_add_pi, Real.sin_add_pi_div_two]
  have hQ_sub_P' : Q - P' = s₀ • ConvexBody.planarUnitVec (ψ + 3 * Real.pi / 2) := by
    rw [← hneg_v_unit, hQ_eq, hP'_eq]
    dsimp [s₀]; module
  have hhalf_P' : ∀ Z ∈ (C : Set Plane), inner ℝ (Z - P') (ConvexBody.planarUnitVec ψ) ≤ 0 :=
    fun Z hZC ↦ by
      rw [inner_sub_left, hsupp_P']
      exact sub_nonpos.mpr (C.inner_le_innerSupportFun _ hZC)
  have hsector_tight : ∀ Z ∈ (C : Set Plane),
      ∃ θ ∈ Icc (ψ + 3 * Real.pi / 2 - α) (ψ + 3 * Real.pi / 2),
        Z - P' = ‖Z - P'‖ • ConvexBody.planarUnitVec θ := by
    intro Z hZC
    obtain ⟨θ, hθ_mem, hθ_eq, -⟩ := support_halfplane_sector hP'C hhalf_P' hZC
    have hZP'_pos : 0 < ‖Z - P'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hP'C (h ▸ hZC))
    have hang_QZ : InnerProductGeometry.angle (Q - P') (Z - P') ≤ α :=
      hP'_ang ▸ angle_sub_le_angleOfSight hQC hZC
    rw [hQ_sub_P', hθ_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ hs₀_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hZP'_pos,
      angle_planarUnitVec_eq_abs_sub
        (by rw [abs_le]; constructor <;> linarith [hθ_mem.1, hθ_mem.2, Real.pi_pos]),
      abs_of_nonneg (sub_nonneg.mpr hθ_mem.2)] at hang_QZ
    exact ⟨θ, ⟨by linarith, hθ_mem.2⟩, hθ_eq⟩
  obtain ⟨X, hXC, Y, hYC, hXY⟩ := exists_mem_angleOfSight_eq C hP'C
  rw [hP'_ang] at hXY
  obtain ⟨θX, hθX_mem, hθX_eq⟩ := hsector_tight X hXC
  obtain ⟨θY, hθY_mem, hθY_eq⟩ := hsector_tight Y hYC
  have hX_pos : 0 < ‖X - P'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hP'C (h ▸ hXC))
  have hY_pos : 0 < ‖Y - P'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hP'C (h ▸ hYC))
  have hXY_abs : |θX - θY| = α := by
    have h1 := hXY
    rw [hθX_eq, hθY_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ hX_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hY_pos,
      angle_planarUnitVec_eq_abs_sub
        (by rw [abs_le]; constructor <;>
          linarith [hθX_mem.1, hθX_mem.2, hθY_mem.1, hθY_mem.2, Real.pi_pos])] at h1
    exact h1
  have hex_Z₁ : ∃ Z₁ ∈ (C : Set Plane),
      Z₁ - P' = ‖Z₁ - P'‖ • ConvexBody.planarUnitVec (ψ + 3 * Real.pi / 2 - α) := by
    rcases le_total θY θX with hYX | hXY_le
    · rw [abs_of_nonneg (sub_nonneg.mpr hYX)] at hXY_abs
      have hθY_val : θY = ψ + 3 * Real.pi / 2 - α := by linarith [hθX_mem.2, hθY_mem.1]
      exact ⟨Y, hYC, hθY_val ▸ hθY_eq⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hXY_le)] at hXY_abs
      have hθX_val : θX = ψ + 3 * Real.pi / 2 - α := by linarith [hθY_mem.2, hθX_mem.1]
      exact ⟨X, hXC, hθX_val ▸ hθX_eq⟩
  obtain ⟨Z₁, hZ₁C, hZ₁_eq⟩ := hex_Z₁
  set s₁ := ‖Z₁ - P'‖
  have hs₁_pos : 0 < s₁ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hP'C (h ▸ hZ₁C))
  rcases hray' with ⟨_, hv'_norm, ⟨Q', hQ'C, t'_Q, ht'_Q, hQ'_eq⟩, ⟨u', hu'_norm, horth', hhalf'⟩⟩
  obtain ⟨θ', hθ'_mem, hθ'_eq⟩ := hsector_tight Q' hQ'C
  have hnorm_Q' : ‖Q' - P'‖ = t'_Q := by
    rw [show Q' - P' = t'_Q • v' by rw [hQ'_eq]; abel, norm_smul,
      Real.norm_of_nonneg ht'_Q.le, hv'_norm, mul_one]
  have hv'_unit : v' = ConvexBody.planarUnitVec θ' := by
    have h1 : t'_Q • v' = t'_Q • ConvexBody.planarUnitVec θ' := by
      calc t'_Q • v' = Q' - P' := by rw [hQ'_eq]; abel
        _ = ‖Q' - P'‖ • ConvexBody.planarUnitVec θ' := hθ'_eq
        _ = t'_Q • ConvexBody.planarUnitVec θ' := by rw [hnorm_Q']
    calc v' = t'_Q⁻¹ • (t'_Q • v') := by rw [inv_smul_smul₀ ht'_Q.ne']
      _ = t'_Q⁻¹ • (t'_Q • ConvexBody.planarUnitVec θ') := by rw [h1]
      _ = ConvexBody.planarUnitVec θ' := by rw [inv_smul_smul₀ ht'_Q.ne']
  have hθ'_end : θ' = ψ + 3 * Real.pi / 2 - α ∨ θ' = ψ + 3 * Real.pi / 2 := by
    by_contra hnot
    push Not at hnot
    have hlt_lo : ψ + 3 * Real.pi / 2 - α < θ' := lt_of_le_of_ne hθ'_mem.1 hnot.1.symm
    have hlt_hi : θ' < ψ + 3 * Real.pi / 2 := lt_of_le_of_ne hθ'_mem.2 hnot.2
    have horth_u' : inner ℝ u' (ConvexBody.planarUnitVec θ') = 0 := by
      rw [real_inner_comm, ← hv'_unit, horth']
    have hsin_Q : 0 < inner ℝ (Q - P') (ConvexBody.planarTangentVec θ') := by
      rw [hQ_sub_P', real_inner_smul_left, real_inner_comm,
        ConvexBody.inner_planarTangentVec_planarUnitVec]
      exact mul_pos hs₀_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hsin_Z₁ : inner ℝ (Z₁ - P') (ConvexBody.planarTangentVec θ') < 0 := by
      rw [hZ₁_eq, real_inner_smul_left, real_inner_comm,
        ConvexBody.inner_planarTangentVec_planarUnitVec,
        show ψ + 3 * Real.pi / 2 - α - θ' = -(θ' - (ψ + 3 * Real.pi / 2 - α)) by ring,
        Real.sin_neg]
      exact mul_neg_of_pos_of_neg hs₁_pos
        (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    rcases eq_or_eq_neg_planarTangentVec_of_orth hu'_norm horth_u' with rfl | rfl
    · have hle := sub_nonpos.mpr (hhalf' Q hQC)
      rw [← inner_sub_left] at hle
      linarith
    · have hle := sub_nonpos.mpr (hhalf' Z₁ hZ₁C)
      rw [← inner_sub_left, inner_neg_right] at hle
      linarith
  rcases hθ'_end with hθ'_val | hθ'_back
  · have hv'_rot : v' = planarRotation (Real.pi - α) v := by
      rw [hv'_unit, hθ'_val, hv_eq, planarTangentVec_eq_planarUnitVec,
        planarRotation_planarUnitVec]
      congr 1; ring
    refine ⟨hv'_rot, hP'C, hv'_norm, ψ + Real.pi - α, ?_, ?_, Z₁, hZ₁C, s₁, hs₁_pos, ?_⟩
    · rw [hv'_unit, hθ'_val, planarTangentVec_eq_planarUnitVec]
      congr 1; ring
    · set ψ' := ψ + Real.pi - α
      have hZ₁_orth : inner ℝ (Z₁ - P') (ConvexBody.planarUnitVec ψ') = 0 := by
        rw [hZ₁_eq, real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec,
          show ψ + 3 * Real.pi / 2 - α - ψ' = Real.pi / 2 by dsimp [ψ']; ring,
          Real.cos_pi_div_two, mul_zero]
      refine le_antisymm ?_ (C.innerSupportFun_le_iff.mpr fun Z hZC ↦ ?_)
      · have hP'Z₁ : inner ℝ P' (ConvexBody.planarUnitVec ψ') =
            inner ℝ Z₁ (ConvexBody.planarUnitVec ψ') := by
          linarith [inner_sub_left (𝕜 := ℝ) Z₁ P' (ConvexBody.planarUnitVec ψ')]
        rw [hP'Z₁]
        exact C.inner_le_innerSupportFun _ hZ₁C
      · obtain ⟨θ, hθ_mem, hθ_eq⟩ := hsector_tight Z hZC
        have hcos_le : Real.cos (θ - ψ') ≤ 0 := by
          rw [show θ - ψ' = (θ - (ψ' + Real.pi)) + Real.pi by ring, Real.cos_add_pi]
          exact neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc
            ⟨by dsimp [ψ']; linarith [hθ_mem.1], by dsimp [ψ']; linarith [hθ_mem.2]⟩)
        have hle0 : inner ℝ (Z - P') (ConvexBody.planarUnitVec ψ') ≤ 0 := by
          rw [hθ_eq, real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec]
          exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hcos_le
        linarith [inner_sub_left (𝕜 := ℝ) Z P' (ConvexBody.planarUnitVec ψ')]
    · rw [hv'_unit, hθ'_val, ← hZ₁_eq]; abel
  · exfalso
    have hv'_neg : v' = -v := by rw [hv'_unit, hθ'_back, hneg_v_unit]
    set X₀ := P + (t / 2) • v
    have hmem1 : X₀ ∈ {X : Plane | ∃ s : ℝ, 0 < s ∧ X = P + s • v} :=
      ⟨t / 2, by positivity, rfl⟩
    have hmem2 : X₀ ∈ {X : Plane | ∃ s : ℝ, 0 < s ∧ X = P' + s • v'} :=
      ⟨t / 2, by positivity, by rw [hP'_eq, hv'_neg]; dsimp [X₀]; module⟩
    exact Set.disjoint_left.mp hdisj hmem1 hmem2

/-! ### Outer constant-angle billiards and Proposition 3.1 -/

/-- An infinite outer constant-angle billiard trajectory `(P_n, v_n)` around a compact convex body
`C` with constant angle of sight `α`: at each step `n`, `P_n ∈ isoptic C α`, `v_n` generates a
supporting tangent ray from `P_n` to `C`, `P_{n+1}` lies on the forward ray from `P_n` in
direction `v_n`, and the forward tangent rays from `P_n` and `P_{n+1}` are disjoint. -/
def IsOuterBilliardOrbit (C : ConvexBody Plane) (α : ℝ) (orb : ℕ → Plane × Plane) : Prop :=
  ∀ n : ℕ,
    (orb n).1 ∈ isoptic C α ∧
    IsTangentRay C (orb n).1 (orb n).2 ∧
    (∃ t : ℝ, 0 < t ∧ (orb (n + 1)).1 = (orb n).1 + t • (orb n).2) ∧
    Disjoint {X : Plane | ∃ s : ℝ, 0 < s ∧ X = (orb n).1 + s • (orb n).2}
      {X : Plane | ∃ s : ℝ, 0 < s ∧ X = (orb (n + 1)).1 + s • (orb (n + 1)).2}

/-- Definitional unfolding of `IsOuterBilliardOrbit`. -/
theorem isOuterBilliardOrbit_def (C : ConvexBody Plane) (α : ℝ) (orb : ℕ → Plane × Plane) :
    IsOuterBilliardOrbit C α orb =
      (∀ n : ℕ,
        (orb n).1 ∈ isoptic C α ∧
        IsTangentRay C (orb n).1 (orb n).2 ∧
        (∃ t : ℝ, 0 < t ∧ (orb (n + 1)).1 = (orb n).1 + t • (orb n).2) ∧
        Disjoint {X : Plane | ∃ s : ℝ, 0 < s ∧ X = (orb n).1 + s • (orb n).2}
          {X : Plane | ∃ s : ℝ, 0 < s ∧ X = (orb (n + 1)).1 + s • (orb (n + 1)).2}) := (rfl)

private lemma isOuterBilliardOrbit_reflect {C : ConvexBody Plane} {α : ℝ}
    {orb : ℕ → Plane × Plane} (horb : IsOuterBilliardOrbit C α orb) :
    IsOuterBilliardOrbit (C.map planeReflect.toContinuousLinearMap) α
      (fun n ↦ (planeReflect (orb n).1, planeReflect (orb n).2)) := by
  set C' := C.map planeReflect.toContinuousLinearMap
  intro n
  rcases horb n with ⟨hiso_n, hray_n, ⟨t, ht, hstep_n⟩, hdisj_n⟩
  refine ⟨?_, ?_, ⟨t, ht, by dsimp; rw [hstep_n, map_add, map_smul]⟩, ?_⟩
  · rw [mem_isoptic_iff] at hiso_n ⊢
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · obtain ⟨x, hx, heq⟩ := ConvexBody.mem_map.mp hmem
      exact hiso_n.1 (planeReflect.injective heq ▸ hx)
    · rw [angleOfSight_map_linearIsometryEquiv, hiso_n.2]
  · rcases hray_n with ⟨hPC, hv, ⟨Q, hQC, tQ, htQ, hQ_eq⟩, ⟨u, hu, horth, hhalf⟩⟩
    refine ⟨fun hmem ↦ ?_, by rw [planeReflect.norm_map, hv],
      ⟨planeReflect Q, ConvexBody.mem_map.mpr ⟨Q, hQC, rfl⟩, tQ, htQ,
        by rw [hQ_eq, map_add, map_smul]⟩,
      ⟨planeReflect u, by rw [planeReflect.norm_map, hu],
        by rw [planeReflect.inner_map_map, horth], fun Z' hZ' ↦ ?_⟩⟩
    · obtain ⟨x, hx, heq⟩ := ConvexBody.mem_map.mp hmem
      exact hPC (planeReflect.injective heq ▸ hx)
    · obtain ⟨Z, hZC, rfl⟩ := ConvexBody.mem_map.mp hZ'
      change inner ℝ (planeReflect Z) (planeReflect u) ≤ _
      rw [planeReflect.inner_map_map, planeReflect.inner_map_map]
      exact hhalf Z hZC
  · rw [Set.disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
    have heq' : (orb n).1 + s₁ • (orb n).2 = (orb (n + 1)).1 + s₂ • (orb (n + 1)).2 :=
      planeReflect.injective (by simpa [map_add, map_smul] using heq)
    exact Set.disjoint_left.mp hdisj_n ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq'⟩

private lemma pos_orbit_props {C : ConvexBody Plane} {α : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi) {orb : ℕ → Plane × Plane}
    (horb : IsOuterBilliardOrbit C α orb)
    (hpos0 : IsSupportTangentRay C (orb 0).1 (orb 0).2) :
    ∀ n : ℕ, IsSupportTangentRay C (orb n).1 (orb n).2 ∧
      (orb (n + 1)).2 = planarRotation (Real.pi - α) (orb n).2 := by
  have hall_pos : ∀ n : ℕ, IsSupportTangentRay C (orb n).1 (orb n).2 := by
    intro n
    induction n with
    | zero => exact hpos0
    | succ k ih =>
      obtain ⟨t, ht, hstep⟩ := (horb k).2.2.1
      exact (step_of_isSupportTangentRay hα0 hαpi (horb k).1 (horb (k + 1)).1 ih ht hstep
        (horb (k + 1)).2.1 (horb k).2.2.2).2
  intro n
  refine ⟨hall_pos n, ?_⟩
  obtain ⟨t, ht, hstep⟩ := (horb n).2.2.1
  exact (step_of_isSupportTangentRay hα0 hαpi (horb n).1 (horb (n + 1)).1 (hall_pos n) ht hstep
    (horb (n + 1)).2.1 (horb n).2.2.2).1

/-- Along any outer constant-angle billiard trajectory with angle `α ∈ (0, π)`, the ray directions
rotate at every step by a uniform angle `π - α` (positively oriented orbit) or `α - π` (negatively
oriented orbit). -/
theorem outerBilliardOrbit_step_rotation {C : ConvexBody Plane} {α : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi) {orb : ℕ → Plane × Plane}
    (horb : IsOuterBilliardOrbit C α orb) :
    (∀ n : ℕ, (orb (n + 1)).2 = planarRotation (Real.pi - α) (orb n).2) ∨
      (∀ n : ℕ, (orb (n + 1)).2 = planarRotation (α - Real.pi) (orb n).2) := by
  rcases isTangentRay_cases (horb 0).2.1 with hpos0 | hneg0
  · exact Or.inl fun n ↦ (pos_orbit_props hα0 hαpi horb hpos0 n).2
  · right
    have hrefl := pos_orbit_props hα0 hαpi (isOuterBilliardOrbit_reflect horb) hneg0
    intro n
    have hn := congr_arg planeReflect (hrefl n).2
    dsimp only at hn
    rw [planeReflect_involutive, planeReflect_planarRotation, planeReflect_involutive,
      show -(Real.pi - α) = α - Real.pi by ring] at hn
    exact hn

/-- Global existence of outer constant-angle billiard orbits around any closed disk
`ConvexBody.closedBall O ρ` (`0 < ρ`, `0 < α < π`). -/
theorem exists_outerBilliardOrbit_closedBall (O : Plane) {ρ α : ℝ}
    (hρ : 0 < ρ) (hα0 : 0 < α) (hαpi : α < Real.pi) (φ₀ : ℝ) :
    ∃ orb : ℕ → Plane × Plane,
      IsOuterBilliardOrbit (ConvexBody.closedBall O ρ hρ.le) α orb ∧
      (orb 0).1 = O + (ρ / Real.sin (α / 2)) • ConvexBody.planarUnitVec φ₀ := by
  have hsin_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set r : ℝ := ρ / Real.sin (α / 2)
  have hr : 0 < r := div_pos hρ hsin_pos
  have hρ_eq : ρ = r * Real.sin (α / 2) := by
    dsimp [r]; field_simp [hsin_pos.ne']
  have hball_eq : ConvexBody.closedBall O ρ hρ.le =
      ConvexBody.closedBall O _
        (mul_nonneg hr.le
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith : α / 2 ≤ Real.pi))) := by
    ext x
    simp [Metric.mem_closedBall, hρ_eq]
  have hiso : IsCircularIsoptic (ConvexBody.closedBall O ρ hρ.le) O r α := by
    rw [hball_eq]
    exact isCircularIsoptic_closedBall O hr hα0 hαpi
  let φ : ℕ → ℝ := fun n ↦ φ₀ + (n : ℝ) * (Real.pi - α)
  let orb : ℕ → Plane × Plane := fun n ↦
    (O + r • ConvexBody.planarUnitVec (φ n),
     ConvexBody.planarUnitVec (φ n + Real.pi - α / 2))
  refine ⟨orb, fun n ↦ ?_, by simp [orb, φ]⟩
  have hstep_pt : (orb (n + 1)).1 = (orb n).1 + (2 * r * Real.cos (α / 2)) • (orb n).2 := by
    set u : ℝ := φ₀ + (n : ℝ) * (Real.pi - α) - α / 2
    have hφn : φ (n + 1) = u + (Real.pi - α / 2) := by
      dsimp [φ, u]; push_cast; ring
    have hφ0 : φ n = u + α / 2 := by
      dsimp [φ, u]; ring
    apply plane_eq_of_coords
    · simp only [orb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ConvexBody.planarUnitVec_zero_coord, hφn, hφ0,
        Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub]
      rw [show u + α / 2 + Real.pi - α / 2 = u + Real.pi by ring, Real.cos_add_pi]
      ring
    · simp only [orb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ConvexBody.planarUnitVec_one_coord, hφn, hφ0,
        Real.sin_add, Real.cos_pi_sub, Real.sin_pi_sub]
      rw [show u + α / 2 + Real.pi - α / 2 = u + Real.pi by ring, Real.sin_add_pi]
      ring
  refine ⟨?_, IsSupportTangentRay.isTangentRay ?_, ⟨2 * r * Real.cos (α / 2), by positivity,
    hstep_pt⟩, ?_⟩
  · rw [isoptic_def]
    have hP_sph : (orb n).1 ∈ Metric.sphere O r := by
      simp [orb, norm_smul, Real.norm_of_nonneg hr.le, ConvexBody.norm_planarUnitVec]
    have hiso' := hiso
    rw [isCircularIsoptic_def] at hiso'
    refine ⟨?_, hiso'.2.2 _ hP_sph⟩
    intro hmem
    have hb : (orb n).1 ∈ Metric.ball O r := hiso'.2.1 hmem
    rw [Metric.mem_ball] at hb
    rw [Metric.mem_sphere] at hP_sph
    linarith
  · refine ⟨?_, ConvexBody.norm_planarUnitVec _, φ n + Real.pi / 2 - α / 2, ?_, ?_,
      O + ρ • ConvexBody.planarUnitVec (φ n + Real.pi / 2 - α / 2), ?_,
      r * Real.cos (α / 2), mul_pos hr hcos_pos, ?_⟩
    · intro hmem
      rw [ConvexBody.coe_closedBall, Metric.mem_closedBall] at hmem
      have hdist : dist (orb n).1 O = r := by
        simp [orb, dist_eq_norm, norm_smul, Real.norm_of_nonneg hr.le,
          ConvexBody.norm_planarUnitVec]
      have hsin_lt : Real.sin (α / 2) < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
      have hρ_lt : ρ < r := by
        rw [hρ_eq]; exact mul_lt_of_lt_one_right hr hsin_lt
      linarith
    · dsimp [orb]
      rw [planarTangentVec_eq_planarUnitVec]
      congr 1; ring
    · rw [innerSupportFun_closedBall O hρ.le (ConvexBody.norm_planarUnitVec _),
        show (orb n).1 = O + r • ConvexBody.planarUnitVec (φ n) from rfl,
        inner_add_left, real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec,
        show φ n - (φ n + Real.pi / 2 - α / 2) = -(Real.pi / 2 - α / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two_sub, hρ_eq]
    · simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, Real.norm_of_nonneg hρ.le,
        ConvexBody.norm_planarUnitVec]
    · apply plane_eq_of_coords
      · simp only [orb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          ConvexBody.planarUnitVec_zero_coord, hρ_eq,
          show φ n + Real.pi / 2 - α / 2 = φ n + (Real.pi / 2 - α / 2) by ring,
          show φ n + Real.pi - α / 2 = φ n + (Real.pi - α / 2) by ring,
          Real.cos_add, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
          Real.cos_pi_sub, Real.sin_pi_sub]
        have hsc := Real.sin_sq_add_cos_sq (α / 2)
        linear_combination (r * Real.cos (φ n)) * hsc
      · simp only [orb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          ConvexBody.planarUnitVec_one_coord, hρ_eq,
          show φ n + Real.pi / 2 - α / 2 = φ n + (Real.pi / 2 - α / 2) by ring,
          show φ n + Real.pi - α / 2 = φ n + (Real.pi - α / 2) by ring,
          Real.sin_add, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
          Real.cos_pi_sub, Real.sin_pi_sub]
        have hsc := Real.sin_sq_add_cos_sq (α / 2)
        linear_combination (r * Real.sin (φ n)) * hsc
  · rw [Set.disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
    have hsub_eq : (s₁ - 2 * r * Real.cos (α / 2)) • (orb n).2 = s₂ • (orb (n + 1)).2 := by
      rw [hstep_pt] at heq
      calc (s₁ - 2 * r * Real.cos (α / 2)) • (orb n).2
          = ((orb n).1 + s₁ • (orb n).2) -
              ((orb n).1 + (2 * r * Real.cos (α / 2)) • (orb n).2) := by
            module
        _ = s₂ • (orb (n + 1)).2 := by rw [heq]; abel
    set η := φ n + Real.pi - α / 2
    have hdot := congr_arg (fun w : Plane ↦ inner ℝ (ConvexBody.planarTangentVec η) w) hsub_eq
    have hv_n : (orb n).2 = ConvexBody.planarUnitVec η := rfl
    have hv_n1 : (orb (n + 1)).2 = ConvexBody.planarUnitVec (η + (Real.pi - α)) := by
      dsimp [orb, φ, η]
      congr 1; push_cast; ring
    rw [hv_n, hv_n1, real_inner_smul_right, real_inner_smul_right, real_inner_comm,
      ConvexBody.inner_planarUnitVec_planarTangentVec, mul_zero,
      ConvexBody.inner_planarTangentVec_planarUnitVec,
      show η + (Real.pi - α) - η = Real.pi - α by ring] at hdot
    have hsin_pa : 0 < Real.sin (Real.pi - α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith [mul_pos hs₂ hsin_pa]

/-- Global existence of outer constant-angle billiard orbits around any compact convex body `S`
having a circular `α`-isoptic `Metric.sphere O r` (`0 < α < π`). -/
theorem exists_outerBilliardOrbit_of_isCircularIsoptic {S : ConvexBody Plane} {O : Plane}
    {r α : ℝ} (hiso : IsCircularIsoptic S O r α) (hα0 : 0 < α) (hαpi : α < Real.pi)
    (ψ₀ : ℝ) :
    ∃ orb : ℕ → Plane × Plane,
      IsOuterBilliardOrbit S α orb ∧
      (orb 0).1 = O + (tangentChordState ((-O) +ᵥ S) r ψ₀).point r := by
  have hiso' := (isCircularIsoptic_def S O r α).mp hiso
  have hr : 0 < r := hiso'.1
  set S₀ : ConvexBody Plane := (-O) +ᵥ S
  have hiso₀ : IsCircularIsoptic S₀ 0 r α := hiso.translate_origin
  have hiso₀' := (isCircularIsoptic_def S₀ 0 r α).mp hiso₀
  let ψ : ℕ → ℝ := fun n ↦ ψ₀ + (n : ℝ) * (Real.pi - α)
  let β : ℕ → ℝ := fun n ↦ chordAngle S₀ r (ψ n)
  let P : ℕ → Plane := fun n ↦ O + r • ConvexBody.planarUnitVec (ψ n - Real.pi / 2 + β n)
  let orb : ℕ → Plane × Plane := fun n ↦ (P n, ConvexBody.planarTangentVec (ψ n))
  refine ⟨orb, fun n ↦ ?_, ?_⟩
  · have hβ_mem : β n ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      chordAngle_mem_Ioo hr hiso₀'.2.1 (ψ n)
    have hcos_pos : 0 < Real.cos (β n) := Real.cos_pos_of_mem_Ioo hβ_mem
    have hP_sph : (orb n).1 ∈ Metric.sphere O r := by
      simp [orb, P, norm_smul, Real.norm_of_nonneg hr.le, ConvexBody.norm_planarUnitVec]
    have hP_iso : (orb n).1 ∈ isoptic S α := hiso.mem_isoptic hP_sph
    have hP_not_mem : (orb n).1 ∉ (S : Set Plane) := (mem_isoptic_iff.mp hP_iso).1
    have hpt_norm : inner ℝ (r • ConvexBody.planarUnitVec (ψ n - Real.pi / 2 + β n))
        (ConvexBody.planarUnitVec (ψ n)) = r * Real.sin (β n) := by
      rw [real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec,
        show ψ n - Real.pi / 2 + β n - ψ n = -(Real.pi / 2 - β n) by ring,
        Real.cos_neg, Real.cos_pi_div_two_sub]
    have hpt_tan : inner ℝ (r • ConvexBody.planarUnitVec (ψ n - Real.pi / 2 + β n))
        (ConvexBody.planarTangentVec (ψ n)) = -r * Real.cos (β n) := by
      rw [planarTangentVec_eq_planarUnitVec, real_inner_smul_left,
        ConvexBody.inner_planarUnitVec_planarUnitVec,
        show ψ n - Real.pi / 2 + β n - (ψ n + Real.pi / 2) = β n - Real.pi by ring,
        Real.cos_sub_pi]
      ring
    have hsupp_S₀ : S₀.innerSupportFun (ConvexBody.planarUnitVec (ψ n)) = r * Real.sin (β n) :=
      innerSupportFun_eq_mul_sin_chordAngle hr hiso₀'.2.1 (ψ n)
    have hsupp_S : inner ℝ (orb n).1 (ConvexBody.planarUnitVec (ψ n)) =
        S.innerSupportFun (ConvexBody.planarUnitVec (ψ n)) := by
      have hS_eq : S = O +ᵥ S₀ := by
        dsimp [S₀]
        rw [vadd_vadd, add_neg_cancel, zero_vadd]
      conv_rhs => rw [hS_eq, ConvexBody.innerSupportFun_vadd]
      dsimp [orb, P]
      rw [inner_add_left, hpt_norm, hsupp_S₀]
    have hex_Q₀ : ∃ Q₀ ∈ (S₀ : Set Plane),
        inner ℝ Q₀ (ConvexBody.planarUnitVec (ψ n)) =
          S₀.innerSupportFun (ConvexBody.planarUnitVec (ψ n)) := by
      have hcont : ContinuousOn (fun x : Plane ↦ inner ℝ x (ConvexBody.planarUnitVec (ψ n)))
          (S₀ : Set Plane) :=
        (continuous_id.inner continuous_const).continuousOn
      obtain ⟨Q₀, hQ₀S₀, hmax⟩ := S₀.isCompact.exists_isMaxOn S₀.nonempty hcont
      refine ⟨Q₀, hQ₀S₀, le_antisymm (S₀.inner_le_innerSupportFun _ hQ₀S₀) ?_⟩
      exact S₀.innerSupportFun_le_iff.mpr fun Z hZS₀ ↦ hmax hZS₀
    obtain ⟨Q₀, hQ₀S₀, hQ₀_supp⟩ := hex_Q₀
    have hQ_mem : O + Q₀ ∈ (S : Set Plane) := by
      have h := ConvexBody.mem_vadd.mp hQ₀S₀
      simpa [S₀] using h
    set p₀ : Plane := r • ConvexBody.planarUnitVec (ψ n - Real.pi / 2 + β n)
    have hQ₀_orth : inner ℝ (Q₀ - p₀) (ConvexBody.planarUnitVec (ψ n)) = 0 := by
      rw [inner_sub_left, hQ₀_supp, hsupp_S₀, hpt_norm, sub_self]
    set tQ : ℝ := inner ℝ (Q₀ - p₀) (ConvexBody.planarTangentVec (ψ n))
    have htQ_pos : 0 < tQ := by
      have hQ₀_ball : ‖Q₀‖ < r := by
        simpa [Metric.mem_ball, dist_zero_right] using hiso₀'.2.1 hQ₀S₀
      have hQ₀_decomp := plane_decomp_unitVec (ψ n) Q₀
      have hnorm_sq : ‖Q₀‖ ^ 2 =
          (inner ℝ Q₀ (ConvexBody.planarUnitVec (ψ n))) ^ 2 +
          (inner ℝ Q₀ (ConvexBody.planarTangentVec (ψ n))) ^ 2 := by
        conv_lhs => rw [hQ₀_decomp, ← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, ConvexBody.inner_planarUnitVec_planarTangentVec,
          ConvexBody.inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero,
          norm_smul, Real.norm_eq_abs, ConvexBody.norm_planarUnitVec,
          ConvexBody.norm_planarTangentVec, mul_one, sq_abs]
        ring
      have hlt_sq : (r * Real.sin (β n)) ^ 2 +
          (inner ℝ Q₀ (ConvexBody.planarTangentVec (ψ n))) ^ 2 < r ^ 2 := by
        rw [hQ₀_supp, hsupp_S₀] at hnorm_sq
        rw [← hnorm_sq]
        exact sq_lt_sq' (by linarith [norm_nonneg Q₀]) hQ₀_ball
      have htan_sq : (inner ℝ Q₀ (ConvexBody.planarTangentVec (ψ n))) ^ 2 <
          (r * Real.cos (β n)) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq (β n)
        nlinarith
      have hrcos_pos : 0 < r * Real.cos (β n) := mul_pos hr hcos_pos
      have hneg_lt : -(r * Real.cos (β n)) < inner ℝ Q₀ (ConvexBody.planarTangentVec (ψ n)) := by
        nlinarith [sq_abs (inner ℝ Q₀ (ConvexBody.planarTangentVec (ψ n))),
          neg_abs_le (inner ℝ Q₀ (ConvexBody.planarTangentVec (ψ n)))]
      dsimp [tQ]
      rw [inner_sub_left, hpt_tan]
      linarith
    have hQ_eq : O + Q₀ = (orb n).1 + tQ • (orb n).2 := by
      have hdecomp := plane_decomp_unitVec (ψ n) (Q₀ - p₀)
      rw [hQ₀_orth, zero_smul, zero_add] at hdecomp
      calc O + Q₀ = (O + p₀) + (Q₀ - p₀) := by module
        _ = (orb n).1 + tQ • (orb n).2 := by
          dsimp [orb, P, p₀, tQ]; rw [← hdecomp]
    have hsup_ray : IsSupportTangentRay S (orb n).1 (orb n).2 :=
      ⟨hP_not_mem, ConvexBody.norm_planarTangentVec (ψ n), ψ n, rfl, hsupp_S,
        O + Q₀, hQ_mem, tQ, htQ_pos, hQ_eq⟩
    have hψ_succ : ψ (n + 1) = ψ n + Real.pi - α := by
      dsimp [ψ]; push_cast; ring
    have hβ_succ : β (n + 1) = α - β n := by
      have hsum := chordAngle_add_chordAngle_sub_eq hiso₀ hα0 hαpi (ψ n)
      dsimp [β]
      rw [hψ_succ]
      linarith
    have hstep_pt : (orb (n + 1)).1 = (orb n).1 + (2 * r * Real.cos (β n)) • (orb n).2 := by
      set η : ℝ := ψ n + Real.pi / 2
      have hang_succ : ψ (n + 1) - Real.pi / 2 + β (n + 1) = η - β n := by
        dsimp [η]; rw [hψ_succ, hβ_succ]; ring
      have hang_cur : ψ n - Real.pi / 2 + β n = (η + β n) - Real.pi := by
        dsimp [η]; ring
      apply plane_eq_of_coords
      · simp only [orb, P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarTangentVec_zero_coord]
        rw [hang_succ, hang_cur, Real.cos_sub_pi]
        dsimp [η]
        simp only [Real.cos_sub, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      · simp only [orb, P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          ConvexBody.planarUnitVec_one_coord, ConvexBody.planarTangentVec_one_coord]
        rw [hang_succ, hang_cur, Real.sin_sub_pi]
        dsimp [η]
        simp only [Real.sin_sub, Real.sin_add, Real.cos_add,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
    have ht_step_pos : 0 < 2 * r * Real.cos (β n) := mul_pos (mul_pos zero_lt_two hr) hcos_pos
    refine ⟨hP_iso, hsup_ray.isTangentRay, ⟨2 * r * Real.cos (β n), ht_step_pos, hstep_pt⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
    have hsub_eq : (s₁ - 2 * r * Real.cos (β n)) • (orb n).2 = s₂ • (orb (n + 1)).2 := by
      rw [hstep_pt] at heq
      calc (s₁ - 2 * r * Real.cos (β n)) • (orb n).2
          = ((orb n).1 + s₁ • (orb n).2) -
              ((orb n).1 + (2 * r * Real.cos (β n)) • (orb n).2) := by module
        _ = s₂ • (orb (n + 1)).2 := by rw [heq]; abel
    have hdot := congr_arg (fun w : Plane ↦ inner ℝ (ConvexBody.planarUnitVec (ψ n)) w) hsub_eq
    dsimp [orb] at hdot
    rw [real_inner_smul_right, real_inner_smul_right,
      ConvexBody.inner_planarUnitVec_planarTangentVec, mul_zero,
      planarTangentVec_eq_planarUnitVec, ConvexBody.inner_planarUnitVec_planarUnitVec,
      hψ_succ,
      show ψ n - (ψ n + Real.pi - α + Real.pi / 2) = -((Real.pi - α) + Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_add_pi_div_two] at hdot
    have hsin_pa : 0 < Real.sin (Real.pi - α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith [mul_pos hs₂ hsin_pa]
  · simp [orb, P, ψ, β, ConstantAngleState.point_def, tangentChordState_def]

private lemma periodic_iff_of_pos_orbit {C : ConvexBody Plane} {α : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi) {orb : ℕ → Plane × Plane}
    (horb : IsOuterBilliardOrbit C α orb)
    (hpos0 : IsSupportTangentRay C (orb 0).1 (orb 0).2) :
    (∃ T : ℕ, 0 < T ∧ Function.Periodic orb T) ↔ ∃ q : ℚ, α = (q : ℝ) * Real.pi := by
  have hprops := pos_orbit_props hα0 hαpi horb hpos0
  have hdir_iter : ∀ k : ℕ,
      (orb k).2 = planarRotation ((k : ℝ) * (Real.pi - α)) (orb 0).2 := by
    intro k
    induction k with
    | zero => simp [planarRotation_zero]
    | succ m ih =>
      rw [(hprops m).2, ih, planarRotation_add]
      congr 2
      push_cast; ring
  have hdir_shift : ∀ n k : ℕ,
      (orb (n + k)).2 = planarRotation ((k : ℝ) * (Real.pi - α)) (orb n).2 := by
    intro n k
    rw [hdir_iter (n + k), hdir_iter n, planarRotation_add]
    congr 2
    push_cast; ring
  have hnorm0 : ‖(orb 0).2‖ = 1 := (horb 0).2.1.2.1
  obtain ⟨θ₀, hθ₀⟩ := exists_angle_unitVec hnorm0
  constructor
  · rintro ⟨T, hT, hper⟩
    have hT_eq : (orb T).2 = (orb 0).2 := by
      have h := congr_arg Prod.snd (hper 0)
      simpa using h
    rw [hdir_iter T, ← hθ₀, planarRotation_planarUnitVec] at hT_eq
    have hsin : Real.sin ((T : ℝ) * (Real.pi - α)) = 0 := by
      have h0 := congr_arg (fun p : Plane ↦ p 0) hT_eq
      have h1 := congr_arg (fun p : Plane ↦ p 1) hT_eq
      simp only [ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord,
        Real.cos_add, Real.sin_add] at h0 h1
      have hsc := Real.sin_sq_add_cos_sq θ₀
      have hlin :
          Real.sin ((T : ℝ) * (Real.pi - α)) * (Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2) = 0 := by
        linear_combination -Real.sin θ₀ * h0 + Real.cos θ₀ * h1
      rwa [hsc, mul_one] at hlin
    rw [Real.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨m, hm⟩
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    refine ⟨((T : ℤ) - m) / (T : ℤ), ?_⟩
    push_cast
    field_simp [hT_pos.ne']
    linarith
  · rintro ⟨q₀, hq₀⟩
    set a : ℤ := q₀.num
    set b : ℕ := q₀.den
    have hb_pos : 0 < b := q₀.den_nz.bot_lt
    have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have hα_ab : α = (a : ℝ) / (b : ℝ) * Real.pi := by
      rw [hq₀, ← Rat.num_div_den q₀, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    set T : ℕ := 2 * b
    have hT_pos : 0 < T := by omega
    refine ⟨T, hT_pos, fun n ↦ ?_⟩
    have hdir_n : (orb (n + T)).2 = (orb n).2 := by
      rw [hdir_shift n T]
      obtain ⟨θ, hθ⟩ := exists_angle_unitVec (horb n).2.1.2.1
      rw [← hθ, planarRotation_planarUnitVec]
      have hang_eq : θ + ((T : ℝ) * (Real.pi - α)) =
          θ + ((b - a : ℤ)) * (2 * Real.pi) := by
        dsimp [T]
        rw [hα_ab]
        push_cast
        field_simp [hb_r.ne']
      rw [hang_eq]
      induction (b - a : ℤ) using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,
          ConvexBody.planarUnitVec_add_two_pi, ih]
      | pred k ih =>
        have hstep := ConvexBody.planarUnitVec_add_two_pi (θ + ((-k : ℤ) - 1) * (2 * Real.pi))
        have heq : θ + ((-k : ℤ) - 1) * (2 * Real.pi) + 2 * Real.pi =
            θ + (-k : ℤ) * (2 * Real.pi) := by ring
        rw [heq, ih] at hstep
        rw [Int.cast_sub, Int.cast_one, ← hstep]
    have hpt_n : (orb (n + T)).1 = (orb n).1 := by
      have hray_n : IsSupportTangentRay C (orb n).1 (orb (n + T)).2 := by
        rw [hdir_n]; exact (hprops n).1
      exact eq_of_isSupportTangentRay_same_dir hα0 hαpi
        (horb (n + T)).1 (horb n).1 (hprops (n + T)).1 hray_n
    exact Prod.ext hpt_n hdir_n

/-- For any compact convex body $C \subset \mathbb{R}^2$ and angle $\alpha \in (0, \pi)$, an outer
constant-angle billiard trajectory `orb` is periodic if and only if $\alpha$ is a rational multiple
of $\pi$. -/
theorem outerBilliardOrbit_periodic_iff {C : ConvexBody Plane} {α : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi) {orb : ℕ → Plane × Plane}
    (horb : IsOuterBilliardOrbit C α orb) :
    (∃ T : ℕ, 0 < T ∧ Function.Periodic orb T) ↔ ∃ q : ℚ, α = (q : ℝ) * Real.pi := by
  rcases isTangentRay_cases (horb 0).2.1 with hpos0 | hneg0
  · exact periodic_iff_of_pos_orbit hα0 hαpi horb hpos0
  · let orb' : ℕ → Plane × Plane := fun n ↦ (planeReflect (orb n).1, planeReflect (orb n).2)
    have hper_equiv :
        (∃ T : ℕ, 0 < T ∧ Function.Periodic orb T) ↔
          (∃ T : ℕ, 0 < T ∧ Function.Periodic orb' T) := by
      refine ⟨fun ⟨T, hT, hp⟩ ↦ ⟨T, hT, fun n ↦ ?_⟩, fun ⟨T, hT, hp⟩ ↦ ⟨T, hT, fun n ↦ ?_⟩⟩
      · dsimp [orb']; rw [hp n]
      · exact Prod.ext (planeReflect.injective (congr_arg Prod.fst (hp n)))
          (planeReflect.injective (congr_arg Prod.snd (hp n)))
    rw [hper_equiv]
    exact periodic_iff_of_pos_orbit hα0 hαpi (isOuterBilliardOrbit_reflect horb) hneg0

end Papers.arxiv_2504_02907
