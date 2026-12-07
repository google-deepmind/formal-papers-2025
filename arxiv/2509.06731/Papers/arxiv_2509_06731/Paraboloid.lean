module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanoya Chakraborty and Arijit Ghosh,
   "No Infinite (p,q)-Theorem for Piercing Compact Convex Sets in R^3 with Lines",
   arXiv:2509.06731 (v2), https://arxiv.org/abs/2509.06731v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Caratheodory

/-!
# 3D Geometry of the Hyperbolic Paraboloid and Tilted Parabolic Slices

This module formalizes the three-dimensional Euclidean convex-geometric constructions on the
hyperbolic paraboloid $\Sigma = \{(x, y, z) \in \mathbb{R}^3 : z = x y\}$ used in
Sutanoya Chakraborty and Arijit Ghosh, *No Infinite $(p, q)$-Theorem for Piercing Compact Convex
Sets in $\mathbb{R}^3$ with Lines* (arXiv:2509.06731v2).

Working in canonical Euclidean three-space `EuclideanSpace ℝ (Fin 3)`, we construct the two
families of ruling lines $l_r = \{x = r,\; z = r y\}$ (`Papers.arxiv_2509_06731.rulingLine1`)
and $l^2_b = \{y = b,\; z = b x\}$ (`Papers.arxiv_2509_06731.rulingLine2`) of $\Sigma$, the
slightly tilted planes $\rho_{q, \varepsilon} = \{y = q + \varepsilon x\}$
(`Papers.arxiv_2509_06731.tiltedPlane`), the parabolic intersection curve
$r \mapsto (r, q + \varepsilon r, q r + \varepsilon r^2)$
(`Papers.arxiv_2509_06731.parabolaPoint`), and the compact convex parabolic slices
$C_{q, \varepsilon, K} = \mathrm{conv}(\rho_{q, \varepsilon} \cap \bigcup_{r \in K} l_r)$
(`Papers.arxiv_2509_06731.paraboloidSlice`). We prove:

1. Compactness, convexity, $[0, 2]^3$ containment (`Papers.arxiv_2509_06731.boxZeroTwo`), and
   the vertical distance bound $0 \le z - x y \le \varepsilon$ on $C_{q, \varepsilon, K}$;
2. The affine-line trichotomy on $\Sigma$: every line in $\mathbb{R}^3$ is either a ruling line
   of the first family, a ruling line of the second family, or meets $\Sigma$ in at most two
   points (`Papers.arxiv_2509_06731.line_hyperbolicParaboloid_trichotomy`);
3. Exact incidence of first-family ruling lines with $C_{q, \varepsilon, K}$ for $\varepsilon > 0$
   (`Papers.arxiv_2509_06731.rulingLine1_inter_paraboloidSlice_nonempty_iff`);
4. Disjointness of second-family ruling lines from $C_{q, \varepsilon, K}$ under tilt separation
   $2 \varepsilon < |b - q|$ (`Papers.arxiv_2509_06731.disjoint_rulingLine2_paraboloidSlice`);
5. Uniform vertical separation away from open balls around $\Sigma$-intersections for general
   transversal candidates and simultaneous avoidance over a nonempty open $y$-interval
   (`Papers.arxiv_2509_06731.exists_vertical_gap_away_from_balls`,
   `Papers.arxiv_2509_06731.disjoint_line_paraboloidSlice_of_vertical_gap`,
   `Papers.arxiv_2509_06731.exists_open_interval_disjoint_lines`).

## Main declarations

- `Papers.arxiv_2509_06731.vec3`: explicit constructor `(x, y, z) ↦ WithLp.toLp 2 ![x, y, z]` in
  `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2509_06731.hyperbolicParaboloid`,
  `Papers.arxiv_2509_06731.isClosed_hyperbolicParaboloid`: the quadric surface
  $\Sigma = \{z = x y\}$.
- `Papers.arxiv_2509_06731.rulingLine1`, `Papers.arxiv_2509_06731.mem_rulingLine1_iff`,
  `Papers.arxiv_2509_06731.finDim_rulingLine1`,
  `Papers.arxiv_2509_06731.rulingLine1_subset_hyperbolicParaboloid`,
  `Papers.arxiv_2509_06731.rulingLine1_injective`: first family of ruling lines $x = r$,
  $z = r y$.
- `Papers.arxiv_2509_06731.rulingLine2`, `Papers.arxiv_2509_06731.mem_rulingLine2_iff`,
  `Papers.arxiv_2509_06731.finDim_rulingLine2`,
  `Papers.arxiv_2509_06731.rulingLine2_subset_hyperbolicParaboloid`,
  `Papers.arxiv_2509_06731.rulingLine2_injective`: second family of ruling lines $y = b$,
  $z = b x$.
- `Papers.arxiv_2509_06731.tiltedPlane`, `Papers.arxiv_2509_06731.convex_tiltedPlane`,
  `Papers.arxiv_2509_06731.isClosed_tiltedPlane`: tilted planes
  $\rho_{q, \varepsilon} = \{y = q + \varepsilon x\}$.
- `Papers.arxiv_2509_06731.parabolaPoint`, `Papers.arxiv_2509_06731.continuous_parabolaPoint`,
  `Papers.arxiv_2509_06731.parabolaPoint_mem_hyperbolicParaboloid`,
  `Papers.arxiv_2509_06731.tiltedPlane_inter_rulingLine1`,
  `Papers.arxiv_2509_06731.tiltedPlane_inter_biUnion_rulingLine1`: parameterization of
  $\rho_{q, \varepsilon} \cap l_r$.
- `Papers.arxiv_2509_06731.paraboloidSlice`,
  `Papers.arxiv_2509_06731.paraboloidSlice_eq_convexHull_image`,
  `Papers.arxiv_2509_06731.convex_paraboloidSlice`,
  `Papers.arxiv_2509_06731.isCompact_paraboloidSlice`,
  `Papers.arxiv_2509_06731.nonempty_paraboloidSlice`,
  `Papers.arxiv_2509_06731.paraboloidSlice_subset_tiltedPlane`: the convex slice
  $C_{q, \varepsilon, K}$.
- `Papers.arxiv_2509_06731.boxZeroTwo`, `Papers.arxiv_2509_06731.isCompact_boxZeroTwo`,
  `Papers.arxiv_2509_06731.convex_boxZeroTwo`,
  `Papers.arxiv_2509_06731.coord_zero_mem_Icc_of_mem_paraboloidSlice`,
  `Papers.arxiv_2509_06731.paraboloidSlice_subset_boxZeroTwo`: containment in $[0, 2]^3$.
- `Papers.arxiv_2509_06731.vertical_dist_nonneg_of_mem_paraboloidSlice`,
  `Papers.arxiv_2509_06731.vertical_dist_le_of_mem_paraboloidSlice`,
  `Papers.arxiv_2509_06731.abs_vertical_dist_le_of_mem_paraboloidSlice`: vertical distance bounds
  from $\Sigma$.
- `Papers.arxiv_2509_06731.line_hyperbolicParaboloid_trichotomy`: classification of affine lines
  relative to $\Sigma$.
- `Papers.arxiv_2509_06731.rulingLine1_inter_paraboloidSlice_nonempty_iff`: elimination criterion
  for $\mathcal{L}_1$.
- `Papers.arxiv_2509_06731.disjoint_rulingLine2_paraboloidSlice`: elimination criterion for
  $\mathcal{L}_2$.
- `Papers.arxiv_2509_06731.exists_vertical_gap_away_from_balls`,
  `Papers.arxiv_2509_06731.disjoint_line_paraboloidSlice_of_vertical_gap`,
  `Papers.arxiv_2509_06731.exists_open_interval_disjoint_lines`: elimination criteria for
  $\mathcal{L}_3$.

## Source correspondence

References to arXiv:2509.06731v2 (`example.tex`, Step III):
- Ruling lines, tilted planes, parabolic slices, $[0, 2]^3$ containment, and vertical distance
  bound (`example.tex`, lines 66–102): `Papers.arxiv_2509_06731.hyperbolicParaboloid`,
  `Papers.arxiv_2509_06731.rulingLine1`, `Papers.arxiv_2509_06731.rulingLine2`,
  `Papers.arxiv_2509_06731.tiltedPlane`, `Papers.arxiv_2509_06731.parabolaPoint`,
  `Papers.arxiv_2509_06731.paraboloidSlice`,
  `Papers.arxiv_2509_06731.paraboloidSlice_subset_boxZeroTwo`,
  `Papers.arxiv_2509_06731.abs_vertical_dist_le_of_mem_paraboloidSlice`.
- Classification of lines meeting $\Sigma$ (`example.tex`, lines 103–114):
  `Papers.arxiv_2509_06731.line_hyperbolicParaboloid_trichotomy`.
- Incidence of first-family ruling lines $\mathcal{L}_1$ (`example.tex`, lines 113–122):
  `Papers.arxiv_2509_06731.rulingLine1_inter_paraboloidSlice_nonempty_iff`.
- Avoidance of second-family ruling lines $\mathcal{L}_2$ (`example.tex`, lines 141–152):
  `Papers.arxiv_2509_06731.disjoint_rulingLine2_paraboloidSlice`.
- Vertical separation and avoidance of general lines $\mathcal{L}_3$ (`example.tex`,
  lines 154–171): `Papers.arxiv_2509_06731.exists_vertical_gap_away_from_balls`,
  `Papers.arxiv_2509_06731.disjoint_line_paraboloidSlice_of_vertical_gap`,
  `Papers.arxiv_2509_06731.exists_open_interval_disjoint_lines`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06731

/-! ### Coordinates in $\mathbb{R}^3$ and the Hyperbolic Paraboloid $\Sigma$ -/

/-- The point $(x, y, z)$ in Euclidean three-space `EuclideanSpace ℝ (Fin 3)`. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

lemma vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := by
  rfl

@[simp, grind =]
lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := by
  rfl

@[simp, grind =]
lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := by
  rfl

@[simp, grind =]
lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := by
  rfl

private lemma ext_fin3 {p q : EuclideanSpace ℝ (Fin 3)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i <;> assumption

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i <;> assumption

private lemma exists_param_of_finDim_eq_one
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hL : L.finDim = (1 : WithBot ℕ)) :
    ∃ p₀ v₀ : EuclideanSpace ℝ (Fin 3), p₀ ∈ L ∧ v₀ ≠ 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ L ↔ ∃ t : ℝ, x = p₀ + t • v₀ := by
  have hne_bot : L ≠ ⊥ := by
    intro hbot
    rw [hbot, AffineSubspace.finDim_bot] at hL
    exact WithBot.bot_ne_one hL
  obtain ⟨p₀, hp₀⟩ := (AffineSubspace.nonempty_iff_ne_bot L).mpr hne_bot
  have hfinrank : Module.finrank ℝ L.direction = 1 := by
    rw [AffineSubspace.finDim_eq_finrank hne_bot] at hL
    exact WithBot.coe_inj.mp hL
  obtain ⟨⟨v₀, hv₀_mem⟩, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp hfinrank
  refine ⟨p₀, v₀, hp₀, fun hv0 ↦ hv_ne (Subtype.ext hv0), fun x ↦ ?_⟩
  have hx_mem : x ∈ L ↔ x - p₀ ∈ L.direction := by
    conv_lhs => rw [← AffineSubspace.mk'_eq hp₀]
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
  rw [hx_mem]
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := hv_span ⟨x - p₀, hx⟩
    refine ⟨t, ?_⟩
    have ht' : t • v₀ = x - p₀ := congrArg Subtype.val ht
    rw [ht', add_sub_cancel]
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left]
    exact Submodule.smul_mem L.direction t hv₀_mem

/-- The hyperbolic paraboloid $\Sigma = \{(x, y, z) \in \mathbb{R}^3 : z = x y\}$. -/
def hyperbolicParaboloid : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = p 0 * p 1}

lemma hyperbolicParaboloid_def :
    hyperbolicParaboloid = {p : EuclideanSpace ℝ (Fin 3) | p 2 = p 0 * p 1} := by
  rfl

@[simp, grind =]
lemma mem_hyperbolicParaboloid_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ hyperbolicParaboloid ↔ p 2 = p 0 * p 1 := by
  rfl

/-- The hyperbolic paraboloid $\Sigma = \{z = x y\}$ is a closed subset of $\mathbb{R}^3$. -/
theorem isClosed_hyperbolicParaboloid : IsClosed hyperbolicParaboloid := by
  rw [hyperbolicParaboloid_def]
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-! ### The Two Families of Ruling Lines on $\Sigma$ -/

/-- The ruling line $l_r = \{(x, y, z) \in \mathbb{R}^3 : x = r,\; z = r y\}$ of the first family
on the hyperbolic paraboloid $\Sigma$. -/
noncomputable def rulingLine1 (r : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' (vec3 r 0 0) (ℝ ∙ vec3 0 1 r)

lemma rulingLine1_def (r : ℝ) :
    rulingLine1 r = AffineSubspace.mk' (vec3 r 0 0) (ℝ ∙ vec3 0 1 r) := by
  rfl

@[simp, grind =]
theorem mem_rulingLine1_iff {r : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ rulingLine1 r ↔ p 0 = r ∧ p 2 = r * p 1 := by
  rw [rulingLine1_def, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) ht
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) ht
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) ht
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
      at h0 h1 h2
    have ht1 : t = p 1 := by linarith
    rw [ht1] at h2
    exact ⟨by linarith, by linarith [show p 1 * r = r * p 1 by ring]⟩
  · rintro ⟨hp0, hp2⟩
    refine ⟨p 1, ext_fin3 ?_ ?_ ?_⟩
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vec3_zero, hp0, mul_zero, sub_self]
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vec3_one, mul_one, sub_zero]
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vec3_two, hp2, sub_zero, mul_comm]

@[simp, grind =]
theorem finDim_rulingLine1 (r : ℝ) : (rulingLine1 r).finDim = (1 : WithBot ℕ) := by
  have hne : rulingLine1 r ≠ ⊥ := by
    rw [rulingLine1_def, ← AffineSubspace.nonempty_iff_ne_bot]
    exact AffineSubspace.mk'_nonempty _ _
  have hv : vec3 0 1 r ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) h0
    simp only [vec3_one, PiLp.zero_apply, one_ne_zero] at h1
  rw [AffineSubspace.finDim_eq_finrank hne, rulingLine1_def, AffineSubspace.direction_mk',
    finrank_span_singleton hv, Nat.cast_one]

/-- Every ruling line $l_r$ of the first family lies on the hyperbolic paraboloid $\Sigma$. -/
theorem rulingLine1_subset_hyperbolicParaboloid (r : ℝ) :
    (rulingLine1 r : Set (EuclideanSpace ℝ (Fin 3))) ⊆ hyperbolicParaboloid := by
  intro p hp
  rw [SetLike.mem_coe, mem_rulingLine1_iff] at hp
  rw [mem_hyperbolicParaboloid_iff, hp.1, hp.2]

/-- The parameterization $r \mapsto l_r$ of the first ruling-line family is injective. -/
theorem rulingLine1_injective : Function.Injective rulingLine1 := by
  intro r₁ r₂ h
  have hmem : vec3 r₁ 0 0 ∈ rulingLine1 r₁ := by
    simp only [mem_rulingLine1_iff, vec3_zero, vec3_one, vec3_two, mul_zero, and_self]
  rw [h, mem_rulingLine1_iff] at hmem
  simpa only [vec3_zero] using hmem.1

/-- The ruling line $l^2_b = \{(x, y, z) \in \mathbb{R}^3 : y = b,\; z = b x\}$ of the second
family on the hyperbolic paraboloid $\Sigma$. -/
noncomputable def rulingLine2 (b : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' (vec3 0 b 0) (ℝ ∙ vec3 1 0 b)

lemma rulingLine2_def (b : ℝ) :
    rulingLine2 b = AffineSubspace.mk' (vec3 0 b 0) (ℝ ∙ vec3 1 0 b) := by
  rfl

@[simp, grind =]
theorem mem_rulingLine2_iff {b : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ rulingLine2 b ↔ p 1 = b ∧ p 2 = b * p 0 := by
  rw [rulingLine2_def, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) ht
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) ht
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) ht
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
      at h0 h1 h2
    have ht0 : t = p 0 := by linarith
    rw [ht0] at h2
    exact ⟨by linarith, by linarith [show p 0 * b = b * p 0 by ring]⟩
  · rintro ⟨hp1, hp2⟩
    refine ⟨p 0, ext_fin3 ?_ ?_ ?_⟩
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vec3_zero, mul_one, sub_zero]
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vec3_one, hp1, mul_zero, sub_self]
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vec3_two, hp2, sub_zero, mul_comm]

@[simp, grind =]
theorem finDim_rulingLine2 (b : ℝ) : (rulingLine2 b).finDim = (1 : WithBot ℕ) := by
  have hne : rulingLine2 b ≠ ⊥ := by
    rw [rulingLine2_def, ← AffineSubspace.nonempty_iff_ne_bot]
    exact AffineSubspace.mk'_nonempty _ _
  have hv : vec3 1 0 b ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h0
    simp only [vec3_zero, PiLp.zero_apply, one_ne_zero] at h1
  rw [AffineSubspace.finDim_eq_finrank hne, rulingLine2_def, AffineSubspace.direction_mk',
    finrank_span_singleton hv, Nat.cast_one]

/-- Every ruling line $l^2_b$ of the second family lies on the hyperbolic paraboloid $\Sigma$. -/
theorem rulingLine2_subset_hyperbolicParaboloid (b : ℝ) :
    (rulingLine2 b : Set (EuclideanSpace ℝ (Fin 3))) ⊆ hyperbolicParaboloid := by
  intro p hp
  rw [SetLike.mem_coe, mem_rulingLine2_iff] at hp
  rw [mem_hyperbolicParaboloid_iff, hp.1, hp.2, mul_comm]

/-- The parameterization $b \mapsto l^2_b$ of the second ruling-line family is injective. -/
theorem rulingLine2_injective : Function.Injective rulingLine2 := by
  intro b₁ b₂ h
  have hmem : vec3 0 b₁ 0 ∈ rulingLine2 b₁ := by
    simp only [mem_rulingLine2_iff, vec3_zero, vec3_one, vec3_two, mul_zero, and_self]
  rw [h, mem_rulingLine2_iff] at hmem
  simpa only [vec3_one] using hmem.1

/-! ### Tilted Planes, Parabolic Arcs, and Convex Slices $C_{q, \varepsilon, K}$ -/

/-- The tilted plane
$\rho_{q, \varepsilon} = \{(x, y, z) \in \mathbb{R}^3 : y = q + \varepsilon x\}$. -/
def tiltedPlane (q ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = q + ε * p 0}

lemma tiltedPlane_def (q ε : ℝ) :
    tiltedPlane q ε = {p : EuclideanSpace ℝ (Fin 3) | p 1 = q + ε * p 0} := by
  rfl

@[simp, grind =]
lemma mem_tiltedPlane_iff {q ε : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ tiltedPlane q ε ↔ p 1 = q + ε * p 0 := by
  rfl

/-- Every tilted plane $\rho_{q, \varepsilon}$ is convex. -/
theorem convex_tiltedPlane (q ε : ℝ) : Convex ℝ (tiltedPlane q ε) := by
  intro x hx y hy a b _ _ hab
  simp only [mem_tiltedPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  calc a * x 1 + b * y 1
      = (a + b) * q + ε * (a * x 0 + b * y 0) := by rw [hx, hy]; ring
    _ = q + ε * (a * x 0 + b * y 0) := by rw [hab, one_mul]

/-- Every tilted plane $\rho_{q, \varepsilon}$ is closed in $\mathbb{R}^3$. -/
theorem isClosed_tiltedPlane (q ε : ℝ) : IsClosed (tiltedPlane q ε) := by
  rw [tiltedPlane_def]
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-- The intersection point $(r, q + \varepsilon r, q r + \varepsilon r^2)$ of the tilted plane
$\rho_{q, \varepsilon}$ with the ruling line $l_r$ on $\Sigma$. -/
def parabolaPoint (q ε r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 r (q + ε * r) (q * r + ε * r ^ 2)

lemma parabolaPoint_def (q ε r : ℝ) :
    parabolaPoint q ε r = vec3 r (q + ε * r) (q * r + ε * r ^ 2) := by
  rfl

@[simp, grind =]
lemma parabolaPoint_zero (q ε r : ℝ) : parabolaPoint q ε r 0 = r := by
  rfl

@[simp, grind =]
lemma parabolaPoint_one (q ε r : ℝ) : parabolaPoint q ε r 1 = q + ε * r := by
  rfl

@[simp, grind =]
lemma parabolaPoint_two (q ε r : ℝ) : parabolaPoint q ε r 2 = q * r + ε * r ^ 2 := by
  rfl

/-- The parabolic curve $r \mapsto (r, q + \varepsilon r, q r + \varepsilon r^2)$ is continuous. -/
theorem continuous_parabolaPoint (q ε : ℝ) : Continuous (parabolaPoint q ε) := by
  have heq : parabolaPoint q ε =
      fun r : ℝ ↦ r • vec3 1 ε q + (r ^ 2) • vec3 0 0 ε + vec3 0 q 0 := by
    funext r
    refine ext_fin3 ?_ ?_ ?_
    · simp only [parabolaPoint_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_zero]
      ring
    · simp only [parabolaPoint_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_one]
      ring
    · simp only [parabolaPoint_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_two]
      ring
  rw [heq]
  fun_prop

/-- Every point `parabolaPoint q ε r` lies on the hyperbolic paraboloid $\Sigma$. -/
@[grind .]
theorem parabolaPoint_mem_hyperbolicParaboloid (q ε r : ℝ) :
    parabolaPoint q ε r ∈ hyperbolicParaboloid := by
  simp only [mem_hyperbolicParaboloid_iff, parabolaPoint_zero, parabolaPoint_one,
    parabolaPoint_two]
  ring

/-- Every point `parabolaPoint q ε r` lies on the tilted plane $\rho_{q, \varepsilon}$. -/
@[grind .]
theorem parabolaPoint_mem_tiltedPlane (q ε r : ℝ) :
    parabolaPoint q ε r ∈ tiltedPlane q ε := by
  simp only [mem_tiltedPlane_iff, parabolaPoint_zero, parabolaPoint_one]

/-- Every point `parabolaPoint q ε r` lies on the first-family ruling line $l_r$. -/
@[grind .]
theorem parabolaPoint_mem_rulingLine1 (q ε r : ℝ) :
    parabolaPoint q ε r ∈ rulingLine1 r := by
  simp only [mem_rulingLine1_iff, parabolaPoint_zero, parabolaPoint_one, parabolaPoint_two,
    true_and]
  ring

/-- The tilted plane $\rho_{q, \varepsilon}$ meets the ruling line $l_r$ in the single point
`parabolaPoint q ε r`. -/
theorem tiltedPlane_inter_rulingLine1 (q ε r : ℝ) :
    tiltedPlane q ε ∩ (rulingLine1 r : Set (EuclideanSpace ℝ (Fin 3))) = {parabolaPoint q ε r} := by
  ext p
  simp only [Set.mem_inter_iff, mem_tiltedPlane_iff, SetLike.mem_coe, mem_rulingLine1_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp1, rfl, hp2⟩
    refine ext_fin3 rfl hp1 ?_
    rw [hp2, hp1, parabolaPoint_two]
    ring
  · rintro rfl
    exact ⟨rfl, rfl, by simp only [parabolaPoint_one, parabolaPoint_two]; ring⟩

/-- Intersecting the tilted plane $\rho_{q, \varepsilon}$ with $\bigcup_{r \in K} l_r$ yields the
image of $K$ along the parabolic curve `parabolaPoint q ε`. -/
theorem tiltedPlane_inter_biUnion_rulingLine1 (q ε : ℝ) (K : Set ℝ) :
    tiltedPlane q ε ∩ (⋃ r ∈ K, (rulingLine1 r : Set (EuclideanSpace ℝ (Fin 3)))) =
      parabolaPoint q ε '' K := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Set.mem_image]
  constructor
  · rintro ⟨hp_plane, r, hrK, hp_line⟩
    have hp_eq : p ∈ tiltedPlane q ε ∩ (rulingLine1 r : Set (EuclideanSpace ℝ (Fin 3))) :=
      ⟨hp_plane, hp_line⟩
    rw [tiltedPlane_inter_rulingLine1, Set.mem_singleton_iff] at hp_eq
    exact ⟨r, hrK, hp_eq.symm⟩
  · rintro ⟨r, hrK, rfl⟩
    exact ⟨parabolaPoint_mem_tiltedPlane q ε r, r, hrK, parabolaPoint_mem_rulingLine1 q ε r⟩

/-- The convex parabolic slice
$C_{q, \varepsilon, K} = \mathrm{conv}(\rho_{q, \varepsilon} \cap \bigcup_{r \in K} l_r)$. -/
noncomputable def paraboloidSlice (q ε : ℝ) (K : Set ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (tiltedPlane q ε ∩ (⋃ r ∈ K, (rulingLine1 r : Set (EuclideanSpace ℝ (Fin 3)))))

lemma paraboloidSlice_def (q ε : ℝ) (K : Set ℝ) :
    paraboloidSlice q ε K =
      convexHull ℝ
        (tiltedPlane q ε ∩ (⋃ r ∈ K, (rulingLine1 r : Set (EuclideanSpace ℝ (Fin 3))))) := by
  rfl

/-- The slice $C_{q, \varepsilon, K}$ coincides with the convex hull of the image of $K$ under
`parabolaPoint q ε`. -/
theorem paraboloidSlice_eq_convexHull_image (q ε : ℝ) (K : Set ℝ) :
    paraboloidSlice q ε K = convexHull ℝ (parabolaPoint q ε '' K) := by
  rw [paraboloidSlice_def, tiltedPlane_inter_biUnion_rulingLine1]

/-- Every slice $C_{q, \varepsilon, K}$ is convex. -/
theorem convex_paraboloidSlice (q ε : ℝ) (K : Set ℝ) : Convex ℝ (paraboloidSlice q ε K) :=
  convex_convexHull ℝ _

/-- For every compact parameter set $K \subseteq \mathbb{R}$, the slice $C_{q, \varepsilon, K}$ is
compact in $\mathbb{R}^3$. -/
theorem isCompact_paraboloidSlice (q ε : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    IsCompact (paraboloidSlice q ε K) := by
  rw [paraboloidSlice_eq_convexHull_image]
  exact (hK.image (continuous_parabolaPoint q ε)).convexHull

@[simp, grind =]
theorem paraboloidSlice_nonempty_iff {q ε : ℝ} {K : Set ℝ} :
    (paraboloidSlice q ε K).Nonempty ↔ K.Nonempty := by
  rw [paraboloidSlice_eq_convexHull_image, convexHull_nonempty_iff, Set.image_nonempty]

/-- For every nonempty set $K \subseteq \mathbb{R}$, the slice $C_{q, \varepsilon, K}$ is
nonempty. -/
theorem nonempty_paraboloidSlice (q ε : ℝ) {K : Set ℝ} (hK : K.Nonempty) :
    (paraboloidSlice q ε K).Nonempty :=
  paraboloidSlice_nonempty_iff.mpr hK

/-- Every slice $C_{q, \varepsilon, K}$ lies inside its defining tilted plane
$\rho_{q, \varepsilon}$. -/
theorem paraboloidSlice_subset_tiltedPlane (q ε : ℝ) (K : Set ℝ) :
    paraboloidSlice q ε K ⊆ tiltedPlane q ε :=
  convexHull_min Set.inter_subset_left (convex_tiltedPlane q ε)

/-- The compact coordinate cube $[0, 2]^3 \subseteq \mathbb{R}^3$. -/
def boxZeroTwo : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i : Fin 3, p i ∈ Set.Icc (0 : ℝ) 2}

lemma boxZeroTwo_def :
    boxZeroTwo = {p : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, p i ∈ Set.Icc (0 : ℝ) 2} := by
  rfl

@[simp, grind =]
lemma mem_boxZeroTwo_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ boxZeroTwo ↔ ∀ i : Fin 3, p i ∈ Set.Icc (0 : ℝ) 2 := by
  rfl

/-- The cube $[0, 2]^3$ is compact in $\mathbb{R}^3$. -/
theorem isCompact_boxZeroTwo : IsCompact boxZeroTwo := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have heq : boxZeroTwo = e.symm '' (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 2) := by
    ext p
    simp only [mem_boxZeroTwo_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hp
      exact ⟨e p, hp, e.symm_apply_apply p⟩
    · rintro ⟨f, hf, rfl⟩ i
      exact hf i
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

/-- The cube $[0, 2]^3$ is convex. -/
theorem convex_boxZeroTwo : Convex ℝ boxZeroTwo := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply]
  exact convex_Icc (0 : ℝ) 2 (hx i) (hy i) ha hb hab

/-- Whenever $K \subseteq [0, 1]$, every point of $C_{q, \varepsilon, K}$ has first coordinate in
$[0, 1]$. -/
theorem coord_zero_mem_Icc_of_mem_paraboloidSlice {q ε : ℝ} {K : Set ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hK : K ⊆ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ paraboloidSlice q ε K) : p 0 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [paraboloidSlice_eq_convexHull_image] at hp
  have hconv : Convex ℝ {u : EuclideanSpace ℝ (Fin 3) | u 0 ∈ Set.Icc (0 : ℝ) 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply]
    exact convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  refine convexHull_min ?_ hconv hp
  rintro _ ⟨r, hr, rfl⟩
  exact hK hr

/-- For $q, \varepsilon \in [0, 1]$ and $K \subseteq [0, 1]$, the slice $C_{q, \varepsilon, K}$ is
contained in $[0, 2]^3$. -/
theorem paraboloidSlice_subset_boxZeroTwo {q ε : ℝ} {K : Set ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hK : K ⊆ Set.Icc (0 : ℝ) 1) :
    paraboloidSlice q ε K ⊆ boxZeroTwo := by
  rw [paraboloidSlice_eq_convexHull_image]
  refine convexHull_min ?_ convex_boxZeroTwo
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨hr0, hr1⟩ := hK hr
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨hε0, hε1⟩ := hε
  rw [mem_boxZeroTwo_iff]
  refine forall_fin3 ?_ ?_ ?_
  · simp only [parabolaPoint_zero]
    exact ⟨hr0, by linarith⟩
  · simp only [parabolaPoint_one]
    have hεr : ε * r ≤ 1 * 1 := mul_le_mul hε1 hr1 hr0 zero_le_one
    exact ⟨add_nonneg hq0 (mul_nonneg hε0 hr0), by linarith⟩
  · simp only [parabolaPoint_two]
    have hqr : 0 ≤ q * r := mul_nonneg hq0 hr0
    have hqr1 : q * r ≤ 1 * 1 := mul_le_mul hq1 hr1 hr0 zero_le_one
    have hεr2 : 0 ≤ ε * r ^ 2 := mul_nonneg hε0 (sq_nonneg r)
    have hr2_le1 : r ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hr0 hr1 2
    have hεr2_1 : ε * r ^ 2 ≤ 1 * 1 := mul_le_mul hε1 hr2_le1 (sq_nonneg r) zero_le_one
    exact ⟨add_nonneg hqr hεr2, by linarith⟩

/-- When $0 \le \varepsilon$, every point $p \in C_{q, \varepsilon, K}$ lies vertically on or above
the hyperbolic paraboloid $\Sigma$, i.e., $0 \le p_2 - p_0 p_1$. -/
theorem vertical_dist_nonneg_of_mem_paraboloidSlice {q ε : ℝ} {K : Set ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hε : 0 ≤ ε) (hp : p ∈ paraboloidSlice q ε K) :
    0 ≤ p 2 - p 0 * p 1 := by
  have hp_plane : p 1 = q + ε * p 0 := paraboloidSlice_subset_tiltedPlane q ε K hp
  rw [paraboloidSlice_eq_convexHull_image] at hp
  have hconv : Convex ℝ {u : EuclideanSpace ℝ (Fin 3) | q * u 0 + ε * u 0 ^ 2 ≤ u 2} := by
    intro x hx y hy a b ha hb hab
    have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
      have hdiff :
          (a + b) * (a * x 0 ^ 2 + b * y 0 ^ 2) - (a * x 0 + b * y 0) ^ 2 =
            a * b * (x 0 - y 0) ^ 2 := by
        ring
      rw [hab, one_mul] at hdiff
      have hnonneg : 0 ≤ a * b * (x 0 - y 0) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hε_sq : ε * (a * x 0 + b * y 0) ^ 2 ≤ ε * (a * x 0 ^ 2 + b * y 0 ^ 2) :=
      mul_le_mul_of_nonneg_left hsq hε
    have hax : a * (q * x 0 + ε * x 0 ^ 2) ≤ a * x 2 := mul_le_mul_of_nonneg_left hx ha
    have hby : b * (q * y 0 + ε * y 0 ^ 2) ≤ b * y 2 := mul_le_mul_of_nonneg_left hy hb
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    change q * (a • x + b • y) 0 + ε * (a • x + b • y) 0 ^ 2 ≤ (a • x + b • y) 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [show q * (a * x 0 + b * y 0) + ε * (a * x 0 ^ 2 + b * y 0 ^ 2) =
      a * (q * x 0 + ε * x 0 ^ 2) + b * (q * y 0 + ε * y 0 ^ 2) by ring]
  have hlow : q * p 0 + ε * p 0 ^ 2 ≤ p 2 := by
    refine convexHull_min ?_ hconv hp
    rintro _ ⟨r, _, rfl⟩
    simp only [Set.mem_ofPred_eq, parabolaPoint_zero, parabolaPoint_two, le_rfl]
  rw [hp_plane]
  linarith [show p 0 * (q + ε * p 0) = q * p 0 + ε * p 0 ^ 2 by ring]

/-- When $0 \le \varepsilon$ and $K \subseteq [0, 1]$, the vertical height $p_2 - p_0 p_1$ of any
point $p \in C_{q, \varepsilon, K}$ above $\Sigma$ is at most $\varepsilon$. -/
theorem vertical_dist_le_of_mem_paraboloidSlice {q ε : ℝ} {K : Set ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hε : 0 ≤ ε) (hK : K ⊆ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ paraboloidSlice q ε K) :
    p 2 - p 0 * p 1 ≤ ε := by
  have hp_plane : p 1 = q + ε * p 0 := paraboloidSlice_subset_tiltedPlane q ε K hp
  obtain ⟨_, hp0_hi⟩ := coord_zero_mem_Icc_of_mem_paraboloidSlice hK hp
  rw [paraboloidSlice_eq_convexHull_image] at hp
  have hconv : Convex ℝ {u : EuclideanSpace ℝ (Fin 3) | u 2 ≤ (q + ε) * u 0} := by
    intro x hx y hy a b ha hb _
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hax : a * x 2 ≤ a * ((q + ε) * x 0) := mul_le_mul_of_nonneg_left hx ha
    have hby : b * y 2 ≤ b * ((q + ε) * y 0) := mul_le_mul_of_nonneg_left hy hb
    change (a • x + b • y) 2 ≤ (q + ε) * (a • x + b • y) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [show (q + ε) * (a * x 0 + b * y 0) =
      a * ((q + ε) * x 0) + b * ((q + ε) * y 0) by ring]
  have hup : p 2 ≤ (q + ε) * p 0 := by
    refine convexHull_min ?_ hconv hp
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨hr0, hr1⟩ := hK hr
    simp only [Set.mem_ofPred_eq, parabolaPoint_zero, parabolaPoint_two]
    have hdiff : (q + ε) * r - (q * r + ε * r ^ 2) = ε * (r * (1 - r)) := by ring
    have hnn : 0 ≤ ε * (r * (1 - r)) :=
      mul_nonneg hε (mul_nonneg hr0 (sub_nonneg.mpr hr1))
    linarith
  rw [hp_plane]
  have hεp0 : ε * p 0 ≤ ε * 1 := mul_le_mul_of_nonneg_left hp0_hi hε
  have hεsq : 0 ≤ ε * p 0 ^ 2 := mul_nonneg hε (sq_nonneg _)
  linarith [show (q + ε) * p 0 - p 0 * (q + ε * p 0) = ε * p 0 - ε * p 0 ^ 2 by ring]

/-- When $0 \le \varepsilon$ and $K \subseteq [0, 1]$, the vertical distance $|p_2 - p_0 p_1|$ of
every point $p \in C_{q, \varepsilon, K}$ from the hyperbolic paraboloid $\Sigma$ is at most
$\varepsilon$. -/
theorem abs_vertical_dist_le_of_mem_paraboloidSlice {q ε : ℝ} {K : Set ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hε : 0 ≤ ε) (hK : K ⊆ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ paraboloidSlice q ε K) :
    |p 2 - p 0 * p 1| ≤ ε :=
  abs_le.mpr ⟨by linarith [vertical_dist_nonneg_of_mem_paraboloidSlice hε hp],
    vertical_dist_le_of_mem_paraboloidSlice hε hK hp⟩

/-! ### Line Trichotomy on the Hyperbolic Paraboloid -/

/-- Every affine line in $\mathbb{R}^3$ either belongs to the first ruling family
$\{l_c\}_{c \in \mathbb{R}}$, belongs to the second ruling family $\{l^2_b\}_{b \in \mathbb{R}}$,
or intersects the hyperbolic paraboloid $\Sigma = \{z = x y\}$ in a finite set of at most two
points. -/
theorem line_hyperbolicParaboloid_trichotomy
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (hL : L.finDim = (1 : WithBot ℕ)) :
    (∃ c : ℝ, L = rulingLine1 c) ∨ (∃ b : ℝ, L = rulingLine2 b) ∨
      (((L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).Finite ∧
        ((L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).ncard ≤ 2) := by
  classical
  obtain ⟨p₀, v₀, _, hv₀, hparam⟩ := exists_param_of_finDim_eq_one hL
  set A : ℝ := v₀ 0 * v₀ 1
  set B : ℝ := p₀ 0 * v₀ 1 + p₀ 1 * v₀ 0 - v₀ 2
  set C : ℝ := p₀ 0 * p₀ 1 - p₀ 2
  by_cases hABC : A = 0 ∧ B = 0 ∧ C = 0
  · obtain ⟨hA, hB, hC⟩ := hABC
    rcases mul_eq_zero.mp hA with hv0 | hv1
    · have hv1_ne : v₀ 1 ≠ 0 := by
        intro hv1
        have hv2 : v₀ 2 = 0 := by
          have hB' : p₀ 0 * v₀ 1 + p₀ 1 * v₀ 0 - v₀ 2 = 0 := hB
          rw [hv0, hv1] at hB'
          linarith
        exact hv₀ (ext_fin3 hv0 hv1 hv2)
      have hv2 : v₀ 2 = p₀ 0 * v₀ 1 := by
        have hB' : p₀ 0 * v₀ 1 + p₀ 1 * v₀ 0 - v₀ 2 = 0 := hB
        rw [hv0] at hB'
        linarith
      have hp2 : p₀ 2 = p₀ 0 * p₀ 1 := by
        have hC' : p₀ 0 * p₀ 1 - p₀ 2 = 0 := hC
        linarith
      left
      refine ⟨p₀ 0, ?_⟩
      ext x
      rw [hparam x, mem_rulingLine1_iff]
      constructor
      · rintro ⟨t, rfl⟩
        change (p₀ + t • v₀) 0 = p₀ 0 ∧ (p₀ + t • v₀) 2 = p₀ 0 * (p₀ + t • v₀) 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hv0, hv2, hp2]
        exact ⟨by ring, by ring⟩
      · rintro ⟨hx0, hx2⟩
        refine ⟨(x 1 - p₀ 1) / v₀ 1, ext_fin3 ?_ ?_ ?_⟩
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, hv0, mul_zero, add_zero]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv1_ne,
            add_sub_cancel]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hcancel : (x 1 - p₀ 1) / v₀ 1 * v₀ 2 = p₀ 0 * (x 1 - p₀ 1) := by
            rw [hv2]
            calc (x 1 - p₀ 1) / v₀ 1 * (p₀ 0 * v₀ 1)
                = p₀ 0 * ((x 1 - p₀ 1) / v₀ 1 * v₀ 1) := by ring
              _ = p₀ 0 * (x 1 - p₀ 1) := by rw [div_mul_cancel₀ _ hv1_ne]
          change x 2 = p₀ 2 + (x 1 - p₀ 1) / v₀ 1 * v₀ 2
          rw [hx2, hp2, hcancel]
          ring
    · have hv0_ne : v₀ 0 ≠ 0 := by
        intro hv0
        have hv2 : v₀ 2 = 0 := by
          have hB' : p₀ 0 * v₀ 1 + p₀ 1 * v₀ 0 - v₀ 2 = 0 := hB
          rw [hv0, hv1] at hB'
          linarith
        exact hv₀ (ext_fin3 hv0 hv1 hv2)
      have hv2 : v₀ 2 = p₀ 1 * v₀ 0 := by
        have hB' : p₀ 0 * v₀ 1 + p₀ 1 * v₀ 0 - v₀ 2 = 0 := hB
        rw [hv1] at hB'
        linarith
      have hp2 : p₀ 2 = p₀ 0 * p₀ 1 := by
        have hC' : p₀ 0 * p₀ 1 - p₀ 2 = 0 := hC
        linarith
      right; left
      refine ⟨p₀ 1, ?_⟩
      ext x
      rw [hparam x, mem_rulingLine2_iff]
      constructor
      · rintro ⟨t, rfl⟩
        change (p₀ + t • v₀) 1 = p₀ 1 ∧ (p₀ + t • v₀) 2 = p₀ 1 * (p₀ + t • v₀) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hv1, hv2, hp2]
        exact ⟨by ring, by ring⟩
      · rintro ⟨hx1, hx2⟩
        refine ⟨(x 0 - p₀ 0) / v₀ 0, ext_fin3 ?_ ?_ ?_⟩
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv0_ne,
            add_sub_cancel]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx1, hv1, mul_zero, add_zero]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hcancel : (x 0 - p₀ 0) / v₀ 0 * v₀ 2 = p₀ 1 * (x 0 - p₀ 0) := by
            rw [hv2]
            calc (x 0 - p₀ 0) / v₀ 0 * (p₀ 1 * v₀ 0)
                = p₀ 1 * ((x 0 - p₀ 0) / v₀ 0 * v₀ 0) := by ring
              _ = p₀ 1 * (x 0 - p₀ 0) := by rw [div_mul_cancel₀ _ hv0_ne]
          change x 2 = p₀ 2 + (x 0 - p₀ 0) / v₀ 0 * v₀ 2
          rw [hx2, hp2, hcancel]
          ring
  · right; right
    set S : Set ℝ := {t | A * t ^ 2 + B * t + C = 0}
    have hroots : ∃ r₁ r₂ : ℝ, S ⊆ ({r₁, r₂} : Set ℝ) := by
      rcases S.eq_empty_or_nonempty with hS | ⟨r₁, hr₁⟩
      · exact ⟨0, 0, by simp only [hS, Set.empty_subset]⟩
      · refine ⟨r₁, if A = 0 then r₁ else -B / A - r₁, fun t ht ↦ ?_⟩
        have hdiff : (t - r₁) * (A * (t + r₁) + B) = 0 := by
          calc (t - r₁) * (A * (t + r₁) + B)
              = (A * t ^ 2 + B * t + C) - (A * r₁ ^ 2 + B * r₁ + C) := by ring
            _ = 0 - 0 := by rw [ht, hr₁]
            _ = 0 := sub_self 0
        rcases mul_eq_zero.mp hdiff with htr | hlin
        · exact Set.mem_insert_iff.mpr (Or.inl (sub_eq_zero.mp htr))
        · by_cases hA0 : A = 0
          · exfalso
            have hB0 : B = 0 := by simpa only [hA0, zero_mul, zero_add] using hlin
            have hC0 : C = 0 := by
              have hr₁' : A * r₁ ^ 2 + B * r₁ + C = 0 := hr₁
              linarith [show A * r₁ ^ 2 = 0 by simp only [hA0, zero_mul],
                show B * r₁ = 0 by simp only [hB0, zero_mul]]
            exact hABC ⟨hA0, hB0, hC0⟩
          · refine Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_)
            simp only [hA0, ↓reduceIte]
            have ht_eq : A * (t + r₁) = -B := by linarith
            calc t = A * (t + r₁) / A - r₁ := by rw [mul_div_cancel_left₀ _ hA0]; ring
              _ = -B / A - r₁ := by rw [ht_eq]
    obtain ⟨r₁, r₂, hr_sub⟩ := hroots
    let F : Finset (EuclideanSpace ℝ (Fin 3)) := {p₀ + r₁ • v₀, p₀ + r₂ • v₀}
    have hsub :
        (L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid ⊆
          (F : Set (EuclideanSpace ℝ (Fin 3))) := by
      rintro x ⟨hxL, hx_parab⟩
      obtain ⟨t, rfl⟩ := (hparam x).mp hxL
      have htS : t ∈ S := by
        rw [mem_hyperbolicParaboloid_iff] at hx_parab
        change (p₀ + t • v₀) 2 = (p₀ + t • v₀) 0 * (p₀ + t • v₀) 1 at hx_parab
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx_parab
        change A * t ^ 2 + B * t + C = 0
        dsimp only [A, B, C]
        linear_combination -hx_parab
      rcases hr_sub htS with rfl | ht_eq
      · simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, true_or]
      · rw [Set.mem_singleton_iff] at ht_eq
        subst ht_eq
        simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, or_true]
    refine ⟨F.finite_toSet.subset hsub, ?_⟩
    exact (Set.ncard_le_ncard hsub F.finite_toSet).trans
      (by rw [Set.ncard_coe_finset]; exact Finset.card_le_two)

/-! ### Eliminating $\mathcal{L}_1$: First-Family Ruling Lines -/

/-- For $\varepsilon > 0$ and any set $K \subseteq \mathbb{R}$, the ruling line $l_r$ of the first
family intersects the parabolic slice $C_{q, \varepsilon, K}$ if and only if $r \in K$. -/
theorem rulingLine1_inter_paraboloidSlice_nonempty_iff
    {q ε r : ℝ} (hε : 0 < ε) (K : Set ℝ) :
    ((rulingLine1 r : Set (EuclideanSpace ℝ (Fin 3))) ∩ paraboloidSlice q ε K).Nonempty ↔
      r ∈ K := by
  constructor
  · rintro ⟨p, hpL, hpC⟩
    by_contra hrK
    have hp_plane : p ∈ tiltedPlane q ε := paraboloidSlice_subset_tiltedPlane q ε K hpC
    have hp_eq : p ∈ tiltedPlane q ε ∩ (rulingLine1 r : Set (EuclideanSpace ℝ (Fin 3))) :=
      ⟨hp_plane, hpL⟩
    rw [tiltedPlane_inter_rulingLine1, Set.mem_singleton_iff] at hp_eq
    subst hp_eq
    rw [paraboloidSlice_eq_convexHull_image] at hpC
    set H : Set (EuclideanSpace ℝ (Fin 3)) :=
      {u | -(ε * r ^ 2) < u 2 - (q + 2 * ε * r) * u 0}
    have hH_conv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      simp only [H, Set.mem_ofPred_eq] at hx hy ⊢
      change -(ε * r ^ 2) < (a • x + b • y) 2 - (q + 2 * ε * r) * (a • x + b • y) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have hax : a * -(ε * r ^ 2) < a * (x 2 - (q + 2 * ε * r) * x 0) :=
          mul_lt_mul_of_pos_left hx ha_pos
        have hby : b * -(ε * r ^ 2) ≤ b * (y 2 - (q + 2 * ε * r) * y 0) :=
          mul_le_mul_of_nonneg_left hy.le hb
        have hsum : (a + b) * -(ε * r ^ 2) = -(ε * r ^ 2) := by rw [hab, one_mul]
        linarith [show a * -(ε * r ^ 2) + b * -(ε * r ^ 2) = (a + b) * -(ε * r ^ 2) by ring,
          show a * (x 2 - (q + 2 * ε * r) * x 0) + b * (y 2 - (q + 2 * ε * r) * y 0) =
            a * x 2 + b * y 2 - (q + 2 * ε * r) * (a * x 0 + b * y 0) by ring]
    have hH_mem : parabolaPoint q ε r ∈ H := by
      refine convexHull_min ?_ hH_conv hpC
      rintro _ ⟨t, htK, rfl⟩
      have htr : t - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hrK (h ▸ htK)
      have hpos : 0 < ε * (t - r) ^ 2 := mul_pos hε (sq_pos_of_ne_zero htr)
      simp only [H, Set.mem_ofPred_eq, parabolaPoint_zero, parabolaPoint_two]
      linarith [show q * t + ε * t ^ 2 - (q + 2 * ε * r) * t + ε * r ^ 2 = ε * (t - r) ^ 2 by ring]
    simp only [H, Set.mem_ofPred_eq, parabolaPoint_zero, parabolaPoint_two] at hH_mem
    linarith [show q * r + ε * r ^ 2 - (q + 2 * ε * r) * r = -(ε * r ^ 2) by ring]
  · intro hrK
    refine ⟨parabolaPoint q ε r, parabolaPoint_mem_rulingLine1 q ε r, ?_⟩
    rw [paraboloidSlice_eq_convexHull_image]
    exact subset_convexHull ℝ _ (Set.mem_image_of_mem _ hrK)

/-! ### Eliminating $\mathcal{L}_2$: Second-Family Ruling Lines -/

/-- When $0 \le \varepsilon$ and $2 \varepsilon < |b - q|$, the intersection of the tilted plane
$\rho_{q, \varepsilon}$ with the cube $[0, 2]^3$ is disjoint from the horizontal plane
$\{y = b\}$. -/
private lemma tiltedPlane_inter_boxZeroTwo_inter_coord_one_eq_empty
    {q ε b : ℝ} (hε : 0 ≤ ε) (hbq : 2 * ε < |b - q|) :
    tiltedPlane q ε ∩ boxZeroTwo ∩ {p : EuclideanSpace ℝ (Fin 3) | p 1 = b} = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, mem_tiltedPlane_iff, mem_boxZeroTwo_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hp_plane, hp_box⟩ hp_b
  obtain ⟨hp0_lo, hp0_hi⟩ := hp_box 0
  have hdiff : b - q = ε * p 0 := by linarith
  have habs : |b - q| ≤ 2 * ε := by
    rw [hdiff, abs_of_nonneg (mul_nonneg hε hp0_lo)]
    exact le_trans (mul_le_mul_of_nonneg_left hp0_hi hε) (by linarith)
  linarith

/-- For $q \in [0, 1]$, $0 \le \varepsilon \le 1$, $K \subseteq [0, 1]$, and
$2 \varepsilon < |b - q|$, the second-family ruling line $l^2_b$ is disjoint from the parabolic
slice $C_{q, \varepsilon, K}$. -/
theorem disjoint_rulingLine2_paraboloidSlice
    {q ε b : ℝ} {K : Set ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hK : K ⊆ Set.Icc (0 : ℝ) 1) (hbq : 2 * ε < |b - q|) :
    Disjoint (rulingLine2 b : Set (EuclideanSpace ℝ (Fin 3))) (paraboloidSlice q ε K) := by
  rw [Set.disjoint_iff]
  rintro p ⟨hpL, hpC⟩
  have hp_b : p 1 = b := (mem_rulingLine2_iff.mp hpL).1
  have hp_plane : p ∈ tiltedPlane q ε := paraboloidSlice_subset_tiltedPlane q ε K hpC
  have hp_box : p ∈ boxZeroTwo := paraboloidSlice_subset_boxZeroTwo hq ⟨hε₀, hε₁⟩ hK hpC
  have hmem :
      p ∈ tiltedPlane q ε ∩ boxZeroTwo ∩ {u : EuclideanSpace ℝ (Fin 3) | u 1 = b} :=
    ⟨⟨hp_plane, hp_box⟩, hp_b⟩
  rwa [tiltedPlane_inter_boxZeroTwo_inter_coord_one_eq_empty hε₀ hbq] at hmem

/-! ### Eliminating $\mathcal{L}_3$: General Lines Meeting $\Sigma$ Finitely -/

/-- Given an affine line $L \subseteq \mathbb{R}^3$, a finite set $P$ containing $L \cap \Sigma$,
and a positive ball radius $\xi > 0$, there exists a positive vertical gap $\varepsilon_{\min} > 0$
between every point $a \in L$ and every vertically aligned point
$s \in (\Sigma \cap [0, 2]^3) \setminus \bigcup_{p \in P} B(p, \xi)$. -/
theorem exists_vertical_gap_away_from_balls
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (hL : L.finDim = (1 : WithBot ℕ))
    (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (hLP :
      (L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid ⊆
        (P : Set (EuclideanSpace ℝ (Fin 3))))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ ε_min : ℝ, 0 < ε_min ∧
      ∀ a ∈ L, ∀ s ∈ (hyperbolicParaboloid ∩ boxZeroTwo) \ (⋃ p ∈ P, Metric.ball p ξ),
        a 0 = s 0 → a 1 = s 1 → ε_min ≤ |a 2 - s 2| := by
  obtain ⟨p₀, v₀, _, hv₀, hparam⟩ := exists_param_of_finDim_eq_one hL
  set U : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ p ∈ P, Metric.ball p ξ
  set S : Set (EuclideanSpace ℝ (Fin 3)) := (hyperbolicParaboloid ∩ boxZeroTwo) \ U
  by_cases hvert : v₀ 0 = 0 ∧ v₀ 1 = 0
  · obtain ⟨hv0, hv1⟩ := hvert
    have hv2_ne : v₀ 2 ≠ 0 := fun hv2 ↦ hv₀ (ext_fin3 hv0 hv1 hv2)
    refine ⟨1, zero_lt_one, fun a haL s hsS ha0 ha1 ↦ ?_⟩
    exfalso
    obtain ⟨t, rfl⟩ := (hparam a).mp haL
    have hs0 : s 0 = p₀ 0 := by
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, mul_zero, add_zero] using
        ha0.symm
    have hs1 : s 1 = p₀ 1 := by
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv1, mul_zero, add_zero] using
        ha1.symm
    have hsL : s ∈ L := by
      rw [hparam]
      refine ⟨(s 2 - p₀ 2) / v₀ 2, ext_fin3 ?_ ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, mul_zero, add_zero, hs0]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv1, mul_zero, add_zero, hs1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv2_ne,
          add_sub_cancel]
    have hsP : s ∈ P := hLP ⟨hsL, hsS.1.1⟩
    exact hsS.2 (Set.mem_biUnion hsP (Metric.mem_ball_self hξ))
  · have hD_pos : 0 < v₀ 0 ^ 2 + v₀ 1 ^ 2 := by
      rcases not_and_or.mp hvert with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    set D : ℝ := v₀ 0 ^ 2 + v₀ 1 ^ 2
    let τ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun s ↦ ((s 0 - p₀ 0) * v₀ 0 + (s 1 - p₀ 1) * v₀ 1) / D
    let α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ p₀ + τ s • v₀
    have hτ_cont : Continuous τ := by fun_prop
    have hα_cont : Continuous α := by fun_prop
    have hS_compact : IsCompact S :=
      (isCompact_boxZeroTwo.inter_left isClosed_hyperbolicParaboloid).diff
        (isOpen_biUnion fun p _ ↦ Metric.isOpen_ball)
    set S' : Set (EuclideanSpace ℝ (Fin 3)) := S ∩ ({s | α s 0 = s 0} ∩ {s | α s 1 = s 1})
    have hS'_compact : IsCompact S' :=
      hS_compact.inter_right
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter
          (isClosed_eq (by fun_prop) (by fun_prop)))
    have ha_eq : ∀ a ∈ L, ∀ s : EuclideanSpace ℝ (Fin 3), a 0 = s 0 → a 1 = s 1 → a = α s := by
      intro a haL s ha0 ha1
      obtain ⟨t, rfl⟩ := (hparam a).mp haL
      change (p₀ + t • v₀) 0 = s 0 at ha0
      change (p₀ + t • v₀) 1 = s 1 at ha1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha0 ha1
      have htD : t * D = (s 0 - p₀ 0) * v₀ 0 + (s 1 - p₀ 1) * v₀ 1 := by
        dsimp only [D]
        linear_combination v₀ 0 * ha0 + v₀ 1 * ha1
      have ht : t = τ s := by
        dsimp only [τ]
        rw [← htD, mul_div_cancel_right₀ _ hD_pos.ne']
      rw [ht]
    rcases S'.eq_empty_or_nonempty with hS'_empty | hS'_ne
    · refine ⟨1, zero_lt_one, fun a haL s hsS ha0 ha1 ↦ ?_⟩
      exfalso
      have haα := ha_eq a haL s ha0 ha1
      have hsS' : s ∈ S' :=
        ⟨hsS, by simp only [Set.mem_ofPred_eq, ← haα, ha0],
          by simp only [Set.mem_ofPred_eq, ← haα, ha1]⟩
      rw [hS'_empty] at hsS'
      exact hsS'
    · let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun s ↦ |α s 2 - s 2|
      have hg_cont : Continuous g := by fun_prop
      obtain ⟨s₀, hs₀, hs₀_min⟩ := hS'_compact.exists_isMinOn hS'_ne hg_cont.continuousOn
      have hg_pos : 0 < g s₀ := by
        refine lt_of_le_of_ne (abs_nonneg _) fun h0 ↦ ?_
        have h2 : α s₀ 2 = s₀ 2 := sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
        have hs₀_eq : α s₀ = s₀ := ext_fin3 hs₀.2.1 hs₀.2.2 h2
        have hs₀L : s₀ ∈ L := by
          rw [← hs₀_eq, hparam]
          exact ⟨τ s₀, rfl⟩
        have hs₀P : s₀ ∈ P := hLP ⟨hs₀L, hs₀.1.1.1⟩
        exact hs₀.1.2 (Set.mem_biUnion hs₀P (Metric.mem_ball_self hξ))
      refine ⟨g s₀, hg_pos, fun a haL s hsS ha0 ha1 ↦ ?_⟩
      have haα := ha_eq a haL s ha0 ha1
      have hsS' : s ∈ S' :=
        ⟨hsS, by simp only [Set.mem_ofPred_eq, ← haα, ha0],
          by simp only [Set.mem_ofPred_eq, ← haα, ha1]⟩
      have hmin := hs₀_min hsS'
      rwa [haα]

/-- If the tilted plane $\rho_{q, \varepsilon}$ avoids the open balls
$\bigcup_{p \in P} B(p, \xi)$ and $\varepsilon < \varepsilon_{\min}$ is smaller than the vertical
gap between $L$ and $(\Sigma \cap [0, 2]^3) \setminus \bigcup_{p \in P} B(p, \xi)$, then $L$ is
disjoint from the parabolic slice $C_{q, \varepsilon, K}$. -/
theorem disjoint_line_paraboloidSlice_of_vertical_gap
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    {P : Finset (EuclideanSpace ℝ (Fin 3))}
    {q ε ε_min ξ : ℝ} {K : Set ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hK : K ⊆ Set.Icc (0 : ℝ) 1) (hε_lt : ε < ε_min)
    (hdisj : Disjoint (tiltedPlane q ε) (⋃ p ∈ P, Metric.ball p ξ))
    (hgap : ∀ a ∈ L, ∀ s ∈ (hyperbolicParaboloid ∩ boxZeroTwo) \ (⋃ p ∈ P, Metric.ball p ξ),
      a 0 = s 0 → a 1 = s 1 → ε_min ≤ |a 2 - s 2|) :
    Disjoint (L : Set (EuclideanSpace ℝ (Fin 3))) (paraboloidSlice q ε K) := by
  rw [Set.disjoint_iff]
  rintro c ⟨hcL, hcC⟩
  let s : EuclideanSpace ℝ (Fin 3) := vec3 (c 0) (c 1) (c 0 * c 1)
  obtain ⟨hc0_lo, hc0_hi⟩ := coord_zero_mem_Icc_of_mem_paraboloidSlice hK hcC
  have hc_box : c ∈ boxZeroTwo := paraboloidSlice_subset_boxZeroTwo hq ⟨hε₀, hε₁⟩ hK hcC
  obtain ⟨hc1_lo, hc1_hi⟩ := hc_box 1
  have hs_parab : s ∈ hyperbolicParaboloid := by
    simp only [s, mem_hyperbolicParaboloid_iff, vec3_zero, vec3_one, vec3_two]
  have hs_box : s ∈ boxZeroTwo := by
    rw [mem_boxZeroTwo_iff]
    refine forall_fin3 ?_ ?_ ?_
    · simp only [s, vec3_zero]
      exact ⟨hc0_lo, by linarith⟩
    · simp only [s, vec3_one]
      exact ⟨hc1_lo, hc1_hi⟩
    · simp only [s, vec3_two]
      have hprod : c 0 * c 1 ≤ 1 * 2 :=
        mul_le_mul hc0_hi hc1_hi hc1_lo zero_le_one
      exact ⟨mul_nonneg hc0_lo hc1_lo, by linarith⟩
  have hs_plane : s ∈ tiltedPlane q ε := by
    have hc_plane : c 1 = q + ε * c 0 := paraboloidSlice_subset_tiltedPlane q ε K hcC
    simpa only [s, mem_tiltedPlane_iff, vec3_zero, vec3_one] using hc_plane
  have hs_not_ball : s ∉ ⋃ p ∈ P, Metric.ball p ξ :=
    Set.disjoint_left.mp hdisj hs_plane
  have hlo : ε_min ≤ |c 2 - c 0 * c 1| :=
    hgap c hcL s ⟨⟨hs_parab, hs_box⟩, hs_not_ball⟩ rfl rfl
  have hhi : |c 2 - c 0 * c 1| ≤ ε :=
    abs_vertical_dist_le_of_mem_paraboloidSlice hε₀ hK hcC
  linarith

private lemma exists_uniform_vertical_gap_finset
    (ℒ₃ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))))
    (P : Finset (EuclideanSpace ℝ (Fin 3)))
    {ξ : ℝ} (hξ : 0 < ξ)
    (hℒ₃ : ∀ L ∈ ℒ₃, L.finDim = (1 : WithBot ℕ) ∧
      (L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid ⊆
        (P : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ ε_min : ℝ, 0 < ε_min ∧
      ∀ L ∈ ℒ₃, ∀ a ∈ L,
        ∀ s ∈ (hyperbolicParaboloid ∩ boxZeroTwo) \ (⋃ p ∈ P, Metric.ball p ξ),
          a 0 = s 0 → a 1 = s 1 → ε_min ≤ |a 2 - s 2| := by
  classical
  induction ℒ₃ using Finset.induction with
  | empty =>
    exact ⟨1, zero_lt_one, fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)⟩
  | insert L 𝒮 hnotmem ih =>
    have hL_here := hℒ₃ L (Finset.mem_insert_self L 𝒮)
    obtain ⟨ε₁, hε₁_pos, hε₁_gap⟩ :=
      exists_vertical_gap_away_from_balls L hL_here.1 P hL_here.2 hξ
    obtain ⟨ε₂, hε₂_pos, hε₂_gap⟩ :=
      ih fun L' hL' ↦ hℒ₃ L' (Finset.mem_insert_of_mem hL')
    refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun L' hL' a ha s hs ha0 ha1 ↦ ?_⟩
    rcases Finset.mem_insert.mp hL' with rfl | hL'𝒮
    · exact (min_le_left ε₁ ε₂).trans (hε₁_gap a ha s hs ha0 ha1)
    · exact (min_le_right ε₁ ε₂).trans (hε₂_gap L' hL'𝒮 a ha s hs ha0 ha1)

/-- For any finite collection $\mathcal{L}_3$ of affine lines in $\mathbb{R}^3$ each meeting the
hyperbolic paraboloid $\Sigma$ in only finitely many points, there exist a nonempty open subinterval
$(a, b) \subseteq [0, 1]$ and a threshold $\varepsilon_0 > 0$ such that every parabolic slice
$C_{q, \varepsilon, K}$ with $q \in (a, b)$, $0 \le \varepsilon < \varepsilon_0$, and
$K \subseteq [0, 1]$ is disjoint from every line in $\mathcal{L}_3$. -/
theorem exists_open_interval_disjoint_lines
    (ℒ₃ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))))
    (hℒ₃ : ∀ L ∈ ℒ₃, L.finDim = (1 : WithBot ℕ) ∧
      ((L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).Finite) :
    ∃ a b ε₀ : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 < ε₀ ∧
      ∀ q ∈ Set.Ioo a b, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
        ∀ K : Set ℝ, K ⊆ Set.Icc (0 : ℝ) 1 →
          ∀ L ∈ ℒ₃, Disjoint (L : Set (EuclideanSpace ℝ (Fin 3))) (paraboloidSlice q ε K) := by
  classical
  let pts : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) → Finset (EuclideanSpace ℝ (Fin 3)) :=
    fun L ↦
      if h : ((L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).Finite then
        h.toFinset
      else
        ∅
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := ℒ₃.biUnion pts
  have hLP_all :
      ∀ L ∈ ℒ₃, L.finDim = (1 : WithBot ℕ) ∧
        (L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid ⊆
          (P : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro L hL
    refine ⟨(hℒ₃ L hL).1, fun p hp ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨L, hL, ?_⟩)⟩
    dsimp only [pts]
    simp only [(hℒ₃ L hL).2, ↓reduceDIte, Set.Finite.mem_toFinset]
    exact hp
  let M : ℕ := P.card + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let idx : EuclideanSpace ℝ (Fin 3) → ℕ := fun p ↦ ⌊p 1 * (M : ℝ)⌋₊
  have hnot_sub : ¬ Finset.range M ⊆ P.image idx := by
    intro hsub
    have hcard₁ : M ≤ (P.image idx).card := by
      simpa only [Finset.card_range] using Finset.card_le_card hsub
    have hcard₂ : (P.image idx).card ≤ P.card := Finset.card_image_le
    omega
  obtain ⟨k₀, hk₀_mem, hk₀_not_img⟩ := Finset.not_subset.mp hnot_sub
  have hk₀_lt : k₀ < M := Finset.mem_range.mp hk₀_mem
  have hk₀_avoid :
      ∀ p ∈ P, ¬ ((k₀ : ℝ) / (M : ℝ) < p 1 ∧ p 1 < ((k₀ : ℝ) + 1) / (M : ℝ)) := by
    rintro p hp ⟨hlo, hhi⟩
    have hlo' : (k₀ : ℝ) < p 1 * (M : ℝ) := (div_lt_iff₀ hM_pos).mp hlo
    have hhi' : p 1 * (M : ℝ) < (k₀ : ℝ) + 1 := (lt_div_iff₀ hM_pos).mp hhi
    have hnn : 0 ≤ p 1 * (M : ℝ) := le_trans (Nat.cast_nonneg k₀) hlo'.le
    have hfloor : idx p = k₀ := (Nat.floor_eq_iff hnn).mpr ⟨hlo'.le, hhi'⟩
    exact hk₀_not_img (Finset.mem_image.mpr ⟨p, hp, hfloor⟩)
  let a : ℝ := ((k₀ : ℝ) + 1 / 4) / (M : ℝ)
  let b : ℝ := ((k₀ : ℝ) + 3 / 4) / (M : ℝ)
  let ξ : ℝ := 1 / (16 * (M : ℝ))
  have hξ : 0 < ξ := by positivity
  have ha_nonneg : 0 ≤ a := by positivity
  have hab : a < b := by
    dsimp only [a, b]
    exact div_lt_div_of_pos_right (by linarith) hM_pos
  have hb_le_one : b ≤ 1 := by
    dsimp only [b]
    rw [div_le_one hM_pos]
    have hk₀_le : (k₀ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk₀_lt
    linarith
  have hsep : ∀ q ∈ Set.Ioo a b, ∀ p ∈ P, 2 * ξ < |q - p 1| := by
    intro q ⟨hqa, hqb⟩ p hp
    have havoid := hk₀_avoid p hp
    by_cases hp_le : p 1 ≤ (k₀ : ℝ) / (M : ℝ)
    · have hdiff : 4 * ξ < q - p 1 := by
        have ha_eq : a - (k₀ : ℝ) / (M : ℝ) = 4 * ξ := by
          dsimp only [a, ξ]
          field_simp
          ring
        linarith
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · push Not at hp_le
      have hp_ge : ((k₀ : ℝ) + 1) / (M : ℝ) ≤ p 1 := by
        by_contra hlt
        push Not at hlt
        exact havoid ⟨hp_le, hlt⟩
      have hdiff : 4 * ξ < p 1 - q := by
        have hb_eq : ((k₀ : ℝ) + 1) / (M : ℝ) - b = 4 * ξ := by
          dsimp only [b, ξ]
          field_simp
          ring
        linarith
      have habs : p 1 - q ≤ |q - p 1| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
  obtain ⟨ε_min, hε_min_pos, hε_min_gap⟩ :=
    exists_uniform_vertical_gap_finset ℒ₃ P hξ hLP_all
  let M_x : ℝ := 1 + ∑ p ∈ P, (|p 0| + ξ)
  have hMx_pos : 0 < M_x := by
    refine add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun p _ ↦ ?_)
    exact add_nonneg (abs_nonneg _) hξ.le
  let ε₀ : ℝ := min 1 (min ε_min (ξ / M_x))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (lt_min hε_min_pos (div_pos hξ hMx_pos))
  refine ⟨a, b, ε₀, ha_nonneg, hab, hb_le_one, hε₀_pos,
    fun q hq ε hε0 hε_lt K hK L hL ↦ ?_⟩
  have hq_Icc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_nonneg.trans hq.1.le, hq.2.le.trans hb_le_one⟩
  have hε_le_one : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _)
  have hε_lt_min : ε < ε_min :=
    lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_div : ε < ξ / M_x :=
    lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hdisj_plane : Disjoint (tiltedPlane q ε) (⋃ p ∈ P, Metric.ball p ξ) := by
    rw [Set.disjoint_iff]
    rintro u ⟨hu_plane, hu_ball⟩
    rw [Set.mem_iUnion₂] at hu_ball
    obtain ⟨p, hpP, hup⟩ := hu_ball
    rw [Metric.mem_ball, dist_eq_norm] at hup
    have hu0_diff : |u 0 - p 0| < ξ :=
      lt_of_le_of_lt (PiLp.norm_apply_le (u - p) 0) hup
    have hu1_diff : |u 1 - p 1| < ξ :=
      lt_of_le_of_lt (PiLp.norm_apply_le (u - p) 1) hup
    have hp_le_Mx : |p 0| + ξ ≤ M_x := by
      dsimp only [M_x]
      have hsingle : |p 0| + ξ ≤ ∑ p' ∈ P, (|p' 0| + ξ) :=
        Finset.single_le_sum (f := fun p' : EuclideanSpace ℝ (Fin 3) ↦ |p' 0| + ξ)
          (fun p' _ ↦ add_nonneg (abs_nonneg _) hξ.le) hpP
      linarith
    have hu0_le : |u 0| ≤ M_x := by
      have htri : |u 0| ≤ |p 0| + |u 0 - p 0| := by
        simpa only [add_sub_cancel] using abs_add_le (p 0) (u 0 - p 0)
      linarith
    have hεu0 : |ε * u 0| ≤ ξ := by
      rw [abs_mul, abs_of_nonneg hε0]
      calc ε * |u 0| ≤ (ξ / M_x) * M_x :=
            mul_le_mul hε_lt_div.le hu0_le (abs_nonneg _) (div_pos hξ hMx_pos).le
        _ = ξ := div_mul_cancel₀ ξ hMx_pos.ne'
    have hqp1_eq : q - p 1 = (u 1 - p 1) - ε * u 0 := by
      have hu1_eq : u 1 = q + ε * u 0 := hu_plane
      linarith
    have hqp1_le : |q - p 1| < 2 * ξ := by
      rw [hqp1_eq]
      have htri := abs_sub (u 1 - p 1) (ε * u 0)
      linarith
    linarith [hsep q hq p hpP]
  exact disjoint_line_paraboloidSlice_of_vertical_gap hq_Icc hε0 hε_le_one hK hε_lt_min
    hdisj_plane (hε_min_gap L hL)

end Papers.arxiv_2509_06731
