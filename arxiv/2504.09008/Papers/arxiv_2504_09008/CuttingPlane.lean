module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Romero, Felipe Verástegui, Matías
   Villagra, "A Linear and Scalable Cutting-Plane Algorithm for Electricity Pricing",
   arXiv:2504.09008, https://arxiv.org/abs/2504.09008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.PolarLift
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Linear Separating Cuts and Polyhedral Outer Approximations for Second-Order Cones

This module formalizes under standard Lean axioms the second-order cone (SOC) linear separation
geometry, rotated-cone cutting-plane outer approximations, cut-management primitives, and
warm-start contingency invariance underlying the Cutting-Plane Pricing Algorithm (CPPA) for
electricity markets:

1. **Rotated-cone algebraic rewrite and Lorentz vector equivalence**: exact polarization identity
   `(2 * x) ^ 2 + (2 * y) ^ 2 ≤ (w + z) ^ 2 - (w - z) ^ 2 ↔ x ^ 2 + y ^ 2 ≤ w * z`, embedding
   `rotatedLorentzVec x y w z = (2x, 2y, w - z)^⊤` in `EuclideanSpace ℝ (Fin 3)`, bridge to
   `ProperCone.sq_add_sq_le_mul_iff_lorentz`, conditional equivalence under `0 ≤ w ∧ 0 ≤ z` (or
   `0 ≤ w + z`), unconditional equivalence with `0 ≤ w ∧ 0 ≤ z ∧ x ^ 2 + y ^ 2 ≤ w * z`, and an
   explicit negative-orthant counterexample `(0, 0, -1, -1)` without nonnegativity.
2. **Maximum-Euclidean-distance SOC separating hyperplane**: exact point-to-hyperplane and
   point-to-halfspace `Metric.infDist` formulas in arbitrary real inner product spaces (without
   completeness), canonical linear cut `socCutVal x' x s = ⟪x', x⟫ - ‖x'‖ * s`, validity on
   `ProperCone.secondOrderCone E`, strict separation of outer points `s' < ‖x'‖`, dual-cone
   characterization of all separating affine hyperplanes, proof that `socCutHyperplane x'`
   achieves the unique maximum Euclidean separation distance `(‖x'‖ - s') / √2` among all
   separating hyperplanes when `0 ≤ s' < ‖x'‖`, specialization to `EuclideanSpace ℝ (Fin n)` inner
   products `(x')^⊤ x ≤ ‖x'‖₂ s`, and sharpness of `0 ≤ s'` when `s' < 0`.
3. **Induced rotated-cone linear cuts**: continuous linear cut functionals
   `rotatedCutLinearForm x' y' w' z'` on `ℝ × ℝ × ℝ × ℝ` for Jabr inequalities
   `c_{km}^2 + s_{km}^2 ≤ v_k^{(2)} v_m^{(2)}` and apparent-current pullbacks
   `P_{km}^2 + Q_{km}^2 ≤ \overline{i}_{km}^2 v_k^{(2)}`, global validity on `rotatedConeSet`,
   strict separation of violated points, exact outer-envelope intersection representation, and
   convex polyhedrality (`TauCeti.IsConvexPolyhedron`).
4. **Cut-management geometry and warm-start invariance**: cut-quality violation measures
   (`cutViolation`, `socViolation`, `rotatedQuadViolation`), cosine parallelism filtering
   (`cutCosine`, `IsTooParallel`) with positive scale invariance, tracked linear cuts with age and
   slackness (`TrackedLinearCut`, `pruneExpiredCuts`, `cutPoolRegion`) preserving polyhedral outer
   approximations while retaining tight cuts, relative-improvement stall counter updates
   (`nextStallCount`), and branch-tagged warm-start validity across arbitrary load/bid profiles and
   surviving operational branches under contingencies (`BranchTaggedCut`,
   `warmStart_branch_cuts_valid`, `infeasible_jabr_of_infeasible_warmStart`).

## Main declarations

- `Papers.arxiv_2504_09008.rotatedLorentzVec`,
  `Papers.arxiv_2504_09008.rotated_sq_le_iff`,
  `Papers.arxiv_2504_09008.rotated_lorentz_norm_le_iff`,
  `Papers.arxiv_2504_09008.sq_add_sq_le_mul_iff_norm_rotatedLorentzVec_le_of_nonneg`,
  `Papers.arxiv_2504_09008.rotated_lorentz_rewrite_neg_counterexample`.
- `Papers.arxiv_2504_09008.infDist_hyperplane`,
  `Papers.arxiv_2504_09008.infDist_halfspace_of_le`,
  `Papers.arxiv_2504_09008.socCutVal`, `Papers.arxiv_2504_09008.socCutHalfspace`,
  `Papers.arxiv_2504_09008.socCutHyperplane`, `Papers.arxiv_2504_09008.IsSocSeparating`,
  `Papers.arxiv_2504_09008.soc_separating_hyperplane_max_dist`,
  `Papers.arxiv_2504_09008.soc_separating_hyperplane_eq_iff_max_dist`,
  `Papers.arxiv_2504_09008.soc_separating_max_dist_neg_scalar_counterexample`.
- `Papers.arxiv_2504_09008.rotatedConeSet`,
  `Papers.arxiv_2504_09008.rotatedCutLinearForm`,
  `Papers.arxiv_2504_09008.rotatedCutHalfspace`,
  `Papers.arxiv_2504_09008.rotatedConeSet_subset_rotatedCutHalfspace`,
  `Papers.arxiv_2504_09008.rotatedCutLinearForm_pos_of_violated`,
  `Papers.arxiv_2504_09008.apparentCurrentCutAffineMap`,
  `Papers.arxiv_2504_09008.apparentCurrentCutHalfspace`.
- `Papers.arxiv_2504_09008.cutViolation`, `Papers.arxiv_2504_09008.cutCosine`,
  `Papers.arxiv_2504_09008.IsTooParallel`, `Papers.arxiv_2504_09008.TrackedLinearCut`,
  `Papers.arxiv_2504_09008.cutPoolRegion`, `Papers.arxiv_2504_09008.pruneExpiredCuts`,
  `Papers.arxiv_2504_09008.BranchTaggedCut`,
  `Papers.arxiv_2504_09008.warmStart_branch_cuts_valid`,
  `Papers.arxiv_2504_09008.infeasible_jabr_of_infeasible_warmStart`.

## Source correspondence

Formalizes `arxiv_main.tex` (`arXiv:2504.09008`):
- Section II.D (Linear Cuts that Outer-Approximate SOCs, lines 270–284) and the unnumbered
  rotated-cone display (lines 275–278):
  rotated-cone rewrite `(2x)^2 + (2y)^2 ≤ (w+z)^2 - (w-z)^2`, Lorentz norm reformulation
  `‖(2x, 2y, w - z)^⊤‖_2 ≤ w + z` under rotated-cone nonnegativity `0 ≤ w ∧ 0 ≤ z` (with sharpness
  witness `rotated_lorentz_rewrite_neg_counterexample` outside the nonnegative orthant),
  maximum-Euclidean-distance SOC separating hyperplane `(x')^⊤ x ≤ ‖x'‖_2 s` for
  `(x', s') ∈ ℝ^n × ℝ_+` with `‖x'‖_2 > s'`, polyhedral outer approximation
  `\mathcal{Q}^{\mathrm{CP}}`, and warm-start validity across load profiles and operational
  branches.
- Section III.B (Cutting-Plane Pricing Algorithm, lines 343–378)
  and Section IV.B (line 660): cut-quality violation measure, cosine parallelism filter, age and
  non-tightness pruning, relative objective stall counter, polyhedral preservation of
  `\mathcal{Q}^{\mathrm{CP}}`, and infeasibility certification under contingency warm-starts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_09008

/-! ### Rotated-cone algebraic rewrite and Lorentz vector equivalence -/

section RotatedConeRewrite

private lemma add_sq_sub_sub_sq (w z : ℝ) : (w + z) ^ 2 - (w - z) ^ 2 = 4 * (w * z) := by ring

/-- Exact equality form of the rotated-cone polarization identity:
`(2 * x) ^ 2 + (2 * y) ^ 2 = (w + z) ^ 2 - (w - z) ^ 2 ↔ x ^ 2 + y ^ 2 = w * z`. -/
theorem rotated_sq_eq_iff (x y w z : ℝ) :
    (2 * x) ^ 2 + (2 * y) ^ 2 = (w + z) ^ 2 - (w - z) ^ 2 ↔ x ^ 2 + y ^ 2 = w * z := by
  constructor <;> intro h <;> linarith [add_sq_sub_sub_sq w z]

/-- Exact inequality form of the rotated-cone polarization rewrite:
`(2 * x) ^ 2 + (2 * y) ^ 2 ≤ (w + z) ^ 2 - (w - z) ^ 2 ↔ x ^ 2 + y ^ 2 ≤ w * z`. -/
theorem rotated_sq_le_iff (x y w z : ℝ) :
    (2 * x) ^ 2 + (2 * y) ^ 2 ≤ (w + z) ^ 2 - (w - z) ^ 2 ↔ x ^ 2 + y ^ 2 ≤ w * z := by
  constructor <;> intro h <;> linarith [add_sq_sub_sub_sq w z]

/-- Strict violation form of the rotated-cone polarization rewrite:
`(w + z) ^ 2 - (w - z) ^ 2 < (2 * x) ^ 2 + (2 * y) ^ 2 ↔ w * z < x ^ 2 + y ^ 2`. -/
theorem rotated_sq_lt_iff (x y w z : ℝ) :
    (w + z) ^ 2 - (w - z) ^ 2 < (2 * x) ^ 2 + (2 * y) ^ 2 ↔ w * z < x ^ 2 + y ^ 2 := by
  constructor <;> intro h <;> linarith [add_sq_sub_sub_sq w z]

/-- Three-dimensional Euclidean spatial vector `(2 * x, 2 * y, w - z)^⊤` associated with the
rotated quadratic inequality `x ^ 2 + y ^ 2 ≤ w * z`. -/
noncomputable def rotatedLorentzVec (x y w z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * x, 2 * y, w - z]

/-- Definitional formula for `rotatedLorentzVec`. -/
lemma rotatedLorentzVec_def (x y w z : ℝ) :
    rotatedLorentzVec x y w z = !₂[2 * x, 2 * y, w - z] := by rfl

/-- First coordinate of `rotatedLorentzVec x y w z`. -/
@[simp, grind =] lemma rotatedLorentzVec_zero (x y w z : ℝ) :
    rotatedLorentzVec x y w z 0 = 2 * x := by rfl

/-- Second coordinate of `rotatedLorentzVec x y w z`. -/
@[simp, grind =] lemma rotatedLorentzVec_one (x y w z : ℝ) :
    rotatedLorentzVec x y w z 1 = 2 * y := by rfl

/-- Third coordinate of `rotatedLorentzVec x y w z`. -/
@[simp, grind =] lemma rotatedLorentzVec_two (x y w z : ℝ) :
    rotatedLorentzVec x y w z 2 = w - z := by rfl

/-- Squared Euclidean norm of `rotatedLorentzVec x y w z`. -/
theorem norm_rotatedLorentzVec_sq (x y w z : ℝ) :
    ‖rotatedLorentzVec x y w z‖ ^ 2 = (2 * x) ^ 2 + (2 * y) ^ 2 + (w - z) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, rotatedLorentzVec_zero, rotatedLorentzVec_one,
    rotatedLorentzVec_two, Real.norm_eq_abs, sq_abs]

/-- Norm compatibility between `rotatedLorentzVec x y w z` in `EuclideanSpace ℝ (Fin 3)` and the
nested `WithLp 2` Lorentz vector used in `ProperCone.sq_add_sq_le_mul_iff_lorentz`. -/
theorem norm_rotatedLorentzVec_eq_withLp (x y w z : ℝ) :
    ‖rotatedLorentzVec x y w z‖ =
      ‖WithLp.toLp 2 (w - z, WithLp.toLp 2 (2 * x, 2 * y))‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_rotatedLorentzVec_sq,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.prod_norm_sq_eq_of_L2,
    Real.norm_eq_abs, sq_abs]
  ring

/-- **Unconditional rotated-cone Lorentz characterization**: `‖(2x, 2y, w - z)^⊤‖₂ ≤ w + z` holds
if and only if `0 ≤ w`, `0 ≤ z`, and `x ^ 2 + y ^ 2 ≤ w * z`. -/
theorem rotated_lorentz_norm_le_iff (x y w z : ℝ) :
    ‖rotatedLorentzVec x y w z‖ ≤ w + z ↔ 0 ≤ w ∧ 0 ≤ z ∧ x ^ 2 + y ^ 2 ≤ w * z := by
  rw [norm_rotatedLorentzVec_eq_withLp, ← ProperCone.sq_add_sq_le_mul_iff_lorentz]

/-- **Rotated-cone Lorentz equivalence under nonnegativity of `w` and `z`**: when `0 ≤ w` and
`0 ≤ z`, `x ^ 2 + y ^ 2 ≤ w * z` is equivalent to `‖(2x, 2y, w - z)^⊤‖₂ ≤ w + z`. -/
theorem sq_add_sq_le_mul_iff_norm_rotatedLorentzVec_le_of_nonneg {x y w z : ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) :
    x ^ 2 + y ^ 2 ≤ w * z ↔ ‖rotatedLorentzVec x y w z‖ ≤ w + z := by
  rw [rotated_lorentz_norm_le_iff]
  exact ⟨fun h ↦ ⟨hw, hz, h⟩, fun h ↦ h.2.2⟩

/-- **Rotated-cone Lorentz equivalence under `0 ≤ w + z`**: whenever `0 ≤ w + z`,
`x ^ 2 + y ^ 2 ≤ w * z` is equivalent to `‖(2x, 2y, w - z)^⊤‖₂ ≤ w + z`. -/
theorem sq_add_sq_le_mul_iff_norm_rotatedLorentzVec_le_of_add_nonneg {x y w z : ℝ}
    (hwz : 0 ≤ w + z) :
    x ^ 2 + y ^ 2 ≤ w * z ↔ ‖rotatedLorentzVec x y w z‖ ≤ w + z := by
  rw [← sq_le_sq₀ (norm_nonneg _) hwz, norm_rotatedLorentzVec_sq, ← rotated_sq_le_iff]
  constructor <;> intro h <;> linarith

/-- Strict violation equivalence for rotated-cone inequalities when `0 ≤ w` and `0 ≤ z`:
`w * z < x ^ 2 + y ^ 2 ↔ w + z < ‖(2x, 2y, w - z)^⊤‖₂`. -/
theorem mul_lt_sq_add_sq_iff_lt_norm_rotatedLorentzVec {x y w z : ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) :
    w * z < x ^ 2 + y ^ 2 ↔ w + z < ‖rotatedLorentzVec x y w z‖ := by
  rw [← not_le, sq_add_sq_le_mul_iff_norm_rotatedLorentzVec_le_of_nonneg hw hz, not_le]

/-- **Counterexample without nonnegativity**: at `(x, y, w, z) = (0, 0, -1, -1)`, the quadratic
inequality `x ^ 2 + y ^ 2 ≤ w * z` holds (`0 ≤ 1`), whereas `‖(2x, 2y, w - z)^⊤‖₂ ≤ w + z` fails
(`0 ≤ -2`), demonstrating that `0 ≤ w ∧ 0 ≤ z` (or `0 ≤ w + z`) is essential. -/
theorem rotated_lorentz_rewrite_neg_counterexample :
    (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ (-1 : ℝ) * (-1 : ℝ) ∧
      ¬ (‖rotatedLorentzVec 0 0 (-1) (-1)‖ ≤ (-1 : ℝ) + (-1 : ℝ)) := by
  refine ⟨by norm_num, ?_⟩
  rw [rotated_lorentz_norm_le_iff]
  norm_num

end RotatedConeRewrite

/-! ### Euclidean distance to affine hyperplanes and closed halfspaces -/

section HyperplaneDistance
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Orthogonal projection of `z'` onto `{z : F | inner ℝ n z = γ}` with normal `n`. -/
noncomputable def hyperplaneOrthProj (n : F) (γ : ℝ) (z' : F) : F :=
  z' - ((inner ℝ n z' - γ) / ‖n‖ ^ 2) • n

/-- Definitional formula for `hyperplaneOrthProj`. -/
lemma hyperplaneOrthProj_def (n : F) (γ : ℝ) (z' : F) :
    hyperplaneOrthProj n γ z' = z' - ((inner ℝ n z' - γ) / ‖n‖ ^ 2) • n := by rfl

/-- Evaluation formula for `hyperplaneOrthProj`. -/
@[simp, grind =] lemma hyperplaneOrthProj_apply (n : F) (γ : ℝ) (z' : F) :
    hyperplaneOrthProj n γ z' = z' - ((inner ℝ n z' - γ) / ‖n‖ ^ 2) • n := by rfl

/-- For any nonzero normal `n ≠ 0`, `hyperplaneOrthProj n γ z'` lies on `{z | inner ℝ n z = γ}`. -/
theorem inner_hyperplaneOrthProj {n : F} (hn : n ≠ 0) (γ : ℝ) (z' : F) :
    inner ℝ n (hyperplaneOrthProj n γ z') = γ := by
  have hnorm : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  rw [hyperplaneOrthProj_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 hnorm)]
  ring

/-- Distance from `z'` to `hyperplaneOrthProj n γ z'` equals `|inner ℝ n z' - γ| / ‖n‖` whenever
`n ≠ 0`. -/
theorem dist_hyperplaneOrthProj {n : F} (hn : n ≠ 0) (γ : ℝ) (z' : F) :
    dist z' (hyperplaneOrthProj n γ z') = |inner ℝ n z' - γ| / ‖n‖ := by
  have hpos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  rw [dist_eq_norm, hyperplaneOrthProj_apply, sub_sub_self, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos (sq_pos_of_pos hpos), sq, div_mul_eq_div_div, div_mul_cancel₀ _ hpos.ne']

/-- **Exact Euclidean distance from a point to an affine hyperplane** in any real inner product
space (without completeness): for `n ≠ 0`,
`Metric.infDist z' {z | inner ℝ n z = γ} = |inner ℝ n z' - γ| / ‖n‖`. -/
theorem infDist_hyperplane {n : F} (hn : n ≠ 0) (γ : ℝ) (z' : F) :
    Metric.infDist z' {z : F | inner ℝ n z = γ} = |inner ℝ n z' - γ| / ‖n‖ := by
  have hpos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  let p := hyperplaneOrthProj n γ z'
  have hp : p ∈ {z : F | inner ℝ n z = γ} := inner_hyperplaneOrthProj hn γ z'
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hp).trans_eq (dist_hyperplaneOrthProj hn γ z'))
    ((Metric.le_infDist ⟨p, hp⟩).mpr fun z hz ↦ ?_)
  rw [Set.mem_ofPred_eq] at hz
  rw [div_le_iff₀ hpos, mul_comm, dist_eq_norm, show inner ℝ n z' - γ = inner ℝ n (z' - z) by
    rw [inner_sub_right, hz]]
  exact abs_real_inner_le_norm n (z' - z)

/-- **Exact Euclidean distance from a point to a closed halfspace**: for `n ≠ 0`,
`Metric.infDist z' {z | inner ℝ n z ≤ γ} = max (inner ℝ n z' - γ) 0 / ‖n‖`. -/
theorem infDist_halfspace_eq_max_div {n : F} (hn : n ≠ 0) (γ : ℝ) (z' : F) :
    Metric.infDist z' {z : F | inner ℝ n z ≤ γ} = max (inner ℝ n z' - γ) 0 / ‖n‖ := by
  rcases le_or_gt (inner ℝ n z') γ with hin | hout
  · rw [Metric.infDist_zero_of_mem hin, max_eq_right (sub_nonpos.mpr hin), zero_div]
  · have hpos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hsub : 0 ≤ inner ℝ n z' - γ := sub_nonneg.mpr hout.le
    rw [max_eq_left hsub]
    let p := hyperplaneOrthProj n γ z'
    have hp : p ∈ {z : F | inner ℝ n z ≤ γ} := (inner_hyperplaneOrthProj hn γ z').le
    refine le_antisymm ?_ ((Metric.le_infDist ⟨p, hp⟩).mpr fun z hz ↦ ?_)
    · rw [← abs_of_nonneg hsub, ← dist_hyperplaneOrthProj hn γ z']
      exact Metric.infDist_le_dist_of_mem hp
    · rw [Set.mem_ofPred_eq] at hz
      rw [div_le_iff₀ hpos, mul_comm, dist_eq_norm]
      calc
        inner ℝ n z' - γ ≤ inner ℝ n z' - inner ℝ n z := sub_le_sub_left hz _
        _ = inner ℝ n (z' - z) := (inner_sub_right n z' z).symm
        _ ≤ ‖n‖ * ‖z' - z‖ := real_inner_le_norm n (z' - z)

/-- When `γ ≤ inner ℝ n z'`, the Euclidean distance to `{z | inner ℝ n z ≤ γ}` equals
`(inner ℝ n z' - γ) / ‖n‖`. -/
theorem infDist_halfspace_of_le {n : F} (hn : n ≠ 0) {γ : ℝ} {z' : F}
    (hz' : γ ≤ inner ℝ n z') :
    Metric.infDist z' {z : F | inner ℝ n z ≤ γ} = (inner ℝ n z' - γ) / ‖n‖ := by
  rw [infDist_halfspace_eq_max_div hn γ z', max_eq_left (sub_nonneg.mpr hz')]

end HyperplaneDistance

/-! ### Maximum-Euclidean-distance SOC separating hyperplane -/

section SocSeparatingHyperplane
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_withLp_neg_pair (a : E) (b : ℝ) (z : WithLp 2 (ℝ × E)) :
    inner ℝ (WithLp.toLp 2 (-b, a)) z = inner ℝ a z.snd - b * z.fst := by
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, RCLike.conj_to_real]
  ring

omit [InnerProductSpace ℝ E] in
private lemma norm_withLp_neg_pair (a : E) (b : ℝ) :
    ‖WithLp.toLp 2 (-b, a)‖ = √(b ^ 2 + ‖a‖ ^ 2) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    Real.sq_sqrt (by positivity)]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, neg_sq]

omit [InnerProductSpace ℝ E] in
private lemma withLp_neg_pair_ne_zero {a : E} {b : ℝ} (hba : b ≠ 0 ∨ a ≠ 0) :
    WithLp.toLp 2 (-b, a) ≠ 0 := by
  intro h0
  rcases hba with hb | ha
  · exact hb (neg_eq_zero.mp (congrArg (fun w : WithLp 2 (ℝ × E) ↦ w.fst) h0))
  · exact ha (congrArg (fun w : WithLp 2 (ℝ × E) ↦ w.snd) h0)

/-- Canonical linear separating functional `⟪x', x⟫ - ‖x'‖ * s` for `ProperCone.secondOrderCone E`
generated by `x' : E`. -/
noncomputable def socCutVal (x' x : E) (s : ℝ) : ℝ := inner ℝ x' x - ‖x'‖ * s

/-- Definitional equality for `socCutVal`. -/
lemma socCutVal_def (x' x : E) (s : ℝ) : socCutVal x' x s = inner ℝ x' x - ‖x'‖ * s := by rfl

/-- Evaluation formula for `socCutVal`. -/
@[simp, grind =] lemma socCutVal_apply (x' x : E) (s : ℝ) :
    socCutVal x' x s = inner ℝ x' x - ‖x'‖ * s := by rfl

/-- Closed linear halfspace `{z : WithLp 2 (ℝ × E) | inner ℝ x' z.snd ≤ ‖x'‖ * z.fst}`. -/
noncomputable def socCutHalfspace (x' : E) : Set (WithLp 2 (ℝ × E)) :=
  {z | inner ℝ x' z.snd ≤ ‖x'‖ * z.fst}

/-- Definitional set equality for `socCutHalfspace`. -/
lemma socCutHalfspace_def (x' : E) :
    socCutHalfspace x' = {z : WithLp 2 (ℝ × E) | inner ℝ x' z.snd ≤ ‖x'‖ * z.fst} := by rfl

/-- Membership in `socCutHalfspace x'`. -/
@[simp, grind =] lemma mem_socCutHalfspace_iff {x' : E} {z : WithLp 2 (ℝ × E)} :
    z ∈ socCutHalfspace x' ↔ inner ℝ x' z.snd ≤ ‖x'‖ * z.fst := .rfl

/-- Linear boundary hyperplane `{z : WithLp 2 (ℝ × E) | inner ℝ x' z.snd = ‖x'‖ * z.fst}`. -/
noncomputable def socCutHyperplane (x' : E) : Set (WithLp 2 (ℝ × E)) :=
  {z | inner ℝ x' z.snd = ‖x'‖ * z.fst}

/-- Definitional set equality for `socCutHyperplane`. -/
lemma socCutHyperplane_def (x' : E) :
    socCutHyperplane x' = {z : WithLp 2 (ℝ × E) | inner ℝ x' z.snd = ‖x'‖ * z.fst} := by rfl

/-- Membership in `socCutHyperplane x'`. -/
@[simp, grind =] lemma mem_socCutHyperplane_iff {x' : E} {z : WithLp 2 (ℝ × E)} :
    z ∈ socCutHyperplane x' ↔ inner ℝ x' z.snd = ‖x'‖ * z.fst := .rfl

/-- Parameterized affine halfspace `{z : WithLp 2 (ℝ × E) | inner ℝ a z.snd - b * z.fst ≤ γ}`. -/
def socAffineHalfspace (a : E) (b γ : ℝ) : Set (WithLp 2 (ℝ × E)) :=
  {z | inner ℝ a z.snd - b * z.fst ≤ γ}

/-- Definitional set equality for `socAffineHalfspace`. -/
lemma socAffineHalfspace_def (a : E) (b γ : ℝ) :
    socAffineHalfspace a b γ = {z : WithLp 2 (ℝ × E) | inner ℝ a z.snd - b * z.fst ≤ γ} := by rfl

/-- Membership in `socAffineHalfspace a b γ`. -/
@[simp, grind =] lemma mem_socAffineHalfspace_iff {a : E} {b γ : ℝ} {z : WithLp 2 (ℝ × E)} :
    z ∈ socAffineHalfspace a b γ ↔ inner ℝ a z.snd - b * z.fst ≤ γ := .rfl

/-- Parameterized affine hyperplane `{z : WithLp 2 (ℝ × E) | inner ℝ a z.snd - b * z.fst = γ}`. -/
def socAffineHyperplane (a : E) (b γ : ℝ) : Set (WithLp 2 (ℝ × E)) :=
  {z | inner ℝ a z.snd - b * z.fst = γ}

/-- Definitional set equality for `socAffineHyperplane`. -/
lemma socAffineHyperplane_def (a : E) (b γ : ℝ) :
    socAffineHyperplane a b γ = {z : WithLp 2 (ℝ × E) | inner ℝ a z.snd - b * z.fst = γ} := by rfl

/-- Membership in `socAffineHyperplane a b γ`. -/
@[simp, grind =] lemma mem_socAffineHyperplane_iff {a : E} {b γ : ℝ} {z : WithLp 2 (ℝ × E)} :
    z ∈ socAffineHyperplane a b γ ↔ inner ℝ a z.snd - b * z.fst = γ := .rfl

/-- **Validity of the canonical SOC linear cut**: for every `x' : E`,
`ProperCone.secondOrderCone E ⊆ socCutHalfspace x'`. -/
theorem secondOrderCone_subset_socCutHalfspace (x' : E) :
    (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ⊆ socCutHalfspace x' := by
  intro z hz
  rw [SetLike.mem_coe, ProperCone.mem_secondOrderCone_iff] at hz
  exact (real_inner_le_norm x' z.snd).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg x'))

/-- **Exact outer-envelope characterization of `ProperCone.secondOrderCone E`**: `z` belongs to
`secondOrderCone E` if and only if `0 ≤ z.fst` and `z ∈ socCutHalfspace x'` for all `x' : E`. -/
theorem mem_secondOrderCone_iff_forall_socCut {z : WithLp 2 (ℝ × E)} :
    z ∈ ProperCone.secondOrderCone E ↔
      0 ≤ z.fst ∧ ∀ x' : E, z ∈ socCutHalfspace x' := by
  refine ⟨fun hz ↦ ⟨ProperCone.fst_nonneg_of_mem_secondOrderCone hz,
    fun x' ↦ secondOrderCone_subset_socCutHalfspace x' hz⟩, fun ⟨hfst, hall⟩ ↦ ?_⟩
  rw [ProperCone.mem_secondOrderCone_iff]
  rcases eq_or_ne z.snd 0 with h0 | hne
  · simpa [h0] using hfst
  · have hcut := hall z.snd
    rw [mem_socCutHalfspace_iff, real_inner_self_eq_norm_sq, sq] at hcut
    exact le_of_mul_le_mul_left hcut (norm_pos_iff.mpr hne)

/-- Self-evaluation identity `socCutVal x' x' s' = ‖x'‖ * (‖x'‖ - s')`. -/
theorem socCutVal_self (x' : E) (s' : ℝ) :
    socCutVal x' x' s' = ‖x'‖ * (‖x'‖ - s') := by
  rw [socCutVal_apply, real_inner_self_eq_norm_sq, sq]; ring

/-- **Strict separation of violated SOC points**: whenever `0 ≤ s'` and `s' < ‖x'‖`,
`‖x'‖ * s' < inner ℝ x' x'` and `WithLp.toLp 2 (s', x') ∉ socCutHalfspace x'`. -/
theorem strict_sep_socCutHalfspace {s' : ℝ} {x' : E} (hs' : 0 ≤ s') (hviol : s' < ‖x'‖) :
    ‖x'‖ * s' < inner ℝ x' x' ∧ WithLp.toLp 2 (s', x') ∉ socCutHalfspace x' := by
  have hpos : 0 < socCutVal x' x' s' := by
    rw [socCutVal_self]
    exact mul_pos (lt_of_le_of_lt hs' hviol) (sub_pos.mpr hviol)
  rw [socCutVal_apply, sub_pos] at hpos
  exact ⟨hpos, fun hmem ↦ not_lt_of_ge (mem_socCutHalfspace_iff.mp hmem) hpos⟩

/-- Every `socCutHalfspace x'` is a convex polyhedron in `WithLp 2 (ℝ × E)`. -/
theorem isConvexPolyhedron_socCutHalfspace (x' : E) :
    TauCeti.IsConvexPolyhedron (socCutHalfspace x') := by
  let g : WithLp 2 (ℝ × E) →ᴬ[ℝ] ℝ :=
    (innerSL ℝ (WithLp.toLp 2 (-‖x'‖, x'))).toContinuousAffineMap
  have hset : socCutHalfspace x' = {z | g z ≤ 0} := by
    ext z
    simp only [mem_socCutHalfspace_iff, Set.mem_ofPred_eq, g,
      ContinuousLinearMap.coe_toContinuousAffineMap, innerSL_apply_apply,
      inner_withLp_neg_pair, sub_nonpos]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_le g

/-- Predicate stating that `(a, b, γ)` defines a non-degenerate affine hyperplane/halfspace
separating `ProperCone.secondOrderCone E` from `WithLp.toLp 2 (s', x')`. -/
def IsSocSeparating (a : E) (b γ s' : ℝ) (x' : E) : Prop :=
  (b ≠ 0 ∨ a ≠ 0) ∧
    (∀ z ∈ ProperCone.secondOrderCone E, inner ℝ a z.snd - b * z.fst ≤ γ) ∧
    γ ≤ inner ℝ a x' - b * s'

/-- Definitional equality for `IsSocSeparating`. -/
lemma isSocSeparating_def (a : E) (b γ s' : ℝ) (x' : E) :
    IsSocSeparating a b γ s' x' =
      ((b ≠ 0 ∨ a ≠ 0) ∧
        (∀ z ∈ ProperCone.secondOrderCone E, inner ℝ a z.snd - b * z.fst ≤ γ) ∧
        γ ≤ inner ℝ a x' - b * s') := by rfl

/-- Characterization of `IsSocSeparating`. -/
@[simp, grind =] lemma isSocSeparating_iff {a : E} {b γ s' : ℝ} {x' : E} :
    IsSocSeparating a b γ s' x' ↔
      (b ≠ 0 ∨ a ≠ 0) ∧
        (∀ z ∈ ProperCone.secondOrderCone E, inner ℝ a z.snd - b * z.fst ≤ γ) ∧
        γ ≤ inner ℝ a x' - b * s' := .rfl

/-- **Conic duality characterization of valid SOC affine upper bounds**:
`∀ z ∈ secondOrderCone E, inner ℝ a z.snd - b * z.fst ≤ γ` holds if and only if `0 ≤ γ` and
`‖a‖ ≤ b` (in any real inner product space, without completeness). -/
theorem forall_secondOrderCone_le_iff {a : E} {b γ : ℝ} :
    (∀ z ∈ ProperCone.secondOrderCone E, inner ℝ a z.snd - b * z.fst ≤ γ) ↔
      0 ≤ γ ∧ ‖a‖ ≤ b := by
  refine ⟨fun h ↦ ?_, fun ⟨hγ, hab⟩ z hz ↦ ?_⟩
  · have hγ : 0 ≤ γ := by simpa using h 0 (zero_mem _)
    refine ⟨hγ, ?_⟩
    have hcone : ∀ z ∈ ProperCone.secondOrderCone E, inner ℝ a z.snd - b * z.fst ≤ 0 := by
      intro z hz
      by_contra! hpos
      let t : ℝ := (γ + 1) / (inner ℝ a z.snd - b * z.fst)
      have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
      have htz : t • z ∈ ProperCone.secondOrderCone E := by
        rw [ProperCone.mem_secondOrderCone_iff] at hz ⊢
        change ‖t • z.snd‖ ≤ t * z.fst
        rw [norm_smul, Real.norm_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left hz ht
      have hbound := h (t • z) htz
      change inner ℝ a (t • z.snd) - b * (t * z.fst) ≤ γ at hbound
      rw [inner_smul_right] at hbound
      have hmul : t * (inner ℝ a z.snd - b * z.fst) = γ + 1 := div_mul_cancel₀ (γ + 1) hpos.ne'
      linarith
    rcases eq_or_ne a 0 with rfl | ha
    · have h1 := hcone (WithLp.toLp 2 (1, 0)) (by simp)
      simp only [WithLp.toLp_snd, WithLp.toLp_fst, inner_zero_left, mul_one, norm_zero] at h1 ⊢
      linarith
    · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      let u : E := ‖a‖⁻¹ • a
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have h1 := hcone (WithLp.toLp 2 (1, u)) (by simp [hu])
      simp only [u, WithLp.toLp_snd, WithLp.toLp_fst, inner_smul_right,
        real_inner_self_eq_norm_sq, mul_one] at h1
      have hcancel : ‖a‖⁻¹ * ‖a‖ ^ 2 = ‖a‖ := by rw [sq, inv_mul_cancel_left₀ hpos.ne']
      linarith
  · rw [ProperCone.mem_secondOrderCone_iff] at hz
    have hcs : inner ℝ a z.snd ≤ ‖a‖ * z.fst :=
      (real_inner_le_norm a z.snd).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg a))
    have hmul : ‖a‖ * z.fst ≤ b * z.fst :=
      mul_le_mul_of_nonneg_right hab ((norm_nonneg z.snd).trans hz)
    linarith

/-- Whenever `IsSocSeparating a b γ s' x'` holds, the Euclidean distance from
`WithLp.toLp 2 (s', x')` to both `socAffineHyperplane a b γ` and `socAffineHalfspace a b γ` equals
`(inner ℝ a x' - b * s' - γ) / √(b ^ 2 + ‖a‖ ^ 2)`. -/
theorem infDist_socAffine_of_isSocSeparating {a : E} {b γ s' : ℝ} {x' : E}
    (hsep : IsSocSeparating a b γ s' x') :
    Metric.infDist (WithLp.toLp 2 (s', x')) (socAffineHyperplane a b γ) =
        (inner ℝ a x' - b * s' - γ) / √(b ^ 2 + ‖a‖ ^ 2) ∧
      Metric.infDist (WithLp.toLp 2 (s', x')) (socAffineHalfspace a b γ) =
        (inner ℝ a x' - b * s' - γ) / √(b ^ 2 + ‖a‖ ^ 2) := by
  rcases hsep with ⟨hba, _, hout⟩
  let n : WithLp 2 (ℝ × E) := WithLp.toLp 2 (-b, a)
  have hn : n ≠ 0 := withLp_neg_pair_ne_zero hba
  have hhyp : socAffineHyperplane a b γ = {z | inner ℝ n z = γ} := by
    ext z; simp only [socAffineHyperplane_def, Set.mem_ofPred_eq, n, inner_withLp_neg_pair]
  have hhalf : socAffineHalfspace a b γ = {z | inner ℝ n z ≤ γ} := by
    ext z; simp only [socAffineHalfspace_def, Set.mem_ofPred_eq, n, inner_withLp_neg_pair]
  have hz' : inner ℝ n (WithLp.toLp 2 (s', x')) = inner ℝ a x' - b * s' :=
    inner_withLp_neg_pair a b (WithLp.toLp 2 (s', x'))
  rw [hhyp, hhalf, infDist_hyperplane hn γ, infDist_halfspace_of_le hn (hz'.symm ▸ hout), hz',
    norm_withLp_neg_pair, abs_of_nonneg (sub_nonneg.mpr hout)]
  exact ⟨rfl, rfl⟩

/-- For any violated point `(s', x')` with `0 ≤ s'` and `s' < ‖x'‖`, the canonical cut
`(x', ‖x'‖, 0)` satisfies `IsSocSeparating` and achieves Euclidean separation distance
`(‖x'‖ - s') / √2` to both `socCutHyperplane x'` and `socCutHalfspace x'`. -/
theorem isSocSeparating_canonical_and_dist {s' : ℝ} {x' : E}
    (hs' : 0 ≤ s') (hviol : s' < ‖x'‖) :
    IsSocSeparating x' ‖x'‖ 0 s' x' ∧
      Metric.infDist (WithLp.toLp 2 (s', x')) (socCutHyperplane x') = (‖x'‖ - s') / √2 ∧
      Metric.infDist (WithLp.toLp 2 (s', x')) (socCutHalfspace x') = (‖x'‖ - s') / √2 := by
  have hx' : 0 < ‖x'‖ := lt_of_le_of_lt hs' hviol
  have hsep : IsSocSeparating x' ‖x'‖ 0 s' x' := by
    rw [isSocSeparating_iff, forall_secondOrderCone_le_iff]
    exact ⟨.inl hx'.ne', ⟨le_rfl, le_rfl⟩,
      (sub_pos.mpr (strict_sep_socCutHalfspace hs' hviol).1).le⟩
  have hhyp : socCutHyperplane x' = socAffineHyperplane x' ‖x'‖ 0 := by
    ext z; simp only [socCutHyperplane_def, socAffineHyperplane_def, Set.mem_ofPred_eq, sub_eq_zero]
  have hhalf : socCutHalfspace x' = socAffineHalfspace x' ‖x'‖ 0 := by
    ext z; simp only [socCutHalfspace_def, socAffineHalfspace_def, Set.mem_ofPred_eq, sub_nonpos]
  obtain ⟨hd1, hd2⟩ := infDist_socAffine_of_isSocSeparating hsep
  have hval : (inner ℝ x' x' - ‖x'‖ * s' - 0) / √(‖x'‖ ^ 2 + ‖x'‖ ^ 2) = (‖x'‖ - s') / √2 := by
    have hnum : inner ℝ x' x' - ‖x'‖ * s' - 0 = ‖x'‖ * (‖x'‖ - s') := by
      rw [sub_zero, ← socCutVal_apply, socCutVal_self]
    have hden : √(‖x'‖ ^ 2 + ‖x'‖ ^ 2) = √2 * ‖x'‖ := by
      rw [← two_mul, Real.sqrt_mul zero_le_two, Real.sqrt_sq hx'.le]
    rw [hnum, hden, mul_comm √2 ‖x'‖, mul_div_mul_left _ _ hx'.ne']
  rw [hhyp, hhalf, hd1, hd2, hval]
  exact ⟨hsep, rfl, rfl⟩

/-- **Maximum-Euclidean-distance SOC separating hyperplane theorem**: for any `(s', x')` with
`0 ≤ s'` and `s' < ‖x'‖`, and any separating hyperplane/halfspace `(a, b, γ)` satisfying
`IsSocSeparating a b γ s' x'`, the Euclidean distance from `WithLp.toLp 2 (s', x')` to
`socAffineHyperplane a b γ` and `socAffineHalfspace a b γ` is at most `(‖x'‖ - s') / √2`,
attained by `socCutHyperplane x'`. -/
theorem soc_separating_hyperplane_max_dist {a : E} {b γ s' : ℝ} {x' : E}
    (hs' : 0 ≤ s') (hviol : s' < ‖x'‖) (hsep : IsSocSeparating a b γ s' x') :
    Metric.infDist (WithLp.toLp 2 (s', x')) (socAffineHyperplane a b γ) ≤ (‖x'‖ - s') / √2 ∧
      Metric.infDist (WithLp.toLp 2 (s', x')) (socAffineHalfspace a b γ) ≤ (‖x'‖ - s') / √2 := by
  obtain ⟨hd1, hd2⟩ := infDist_socAffine_of_isSocSeparating hsep
  rw [hd1, hd2]
  suffices hle : (inner ℝ a x' - b * s' - γ) / √(b ^ 2 + ‖a‖ ^ 2) ≤ (‖x'‖ - s') / √2 from
    ⟨hle, hle⟩
  rcases hsep with ⟨_, hcone, _⟩
  obtain ⟨hγ, hab⟩ := forall_secondOrderCone_le_iff.mp hcone
  have hrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hgap : 0 < ‖x'‖ - s' := sub_pos.mpr hviol
  rcases eq_or_ne a 0 with rfl | ha
  · have hnum : inner ℝ (0 : E) x' - b * s' - γ ≤ 0 := by
      simp only [inner_zero_left, norm_zero] at hab ⊢
      nlinarith
    exact (div_nonpos_of_nonpos_of_nonneg hnum (Real.sqrt_nonneg _)).trans (div_pos hgap hrt2).le
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hnum : inner ℝ a x' - b * s' - γ ≤ ‖a‖ * (‖x'‖ - s') := by
      linarith [real_inner_le_norm a x', mul_le_mul_of_nonneg_right hab hs']
    have hden : √2 * ‖a‖ ≤ √(b ^ 2 + ‖a‖ ^ 2) := by
      refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      linarith [pow_le_pow_left₀ (norm_nonneg a) hab 2]
    calc
      (inner ℝ a x' - b * s' - γ) / √(b ^ 2 + ‖a‖ ^ 2)
          ≤ (‖a‖ * (‖x'‖ - s')) / √(b ^ 2 + ‖a‖ ^ 2) :=
        div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
      _ ≤ (‖a‖ * (‖x'‖ - s')) / (√2 * ‖a‖) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (‖x'‖ - s') / √2 := by rw [mul_comm √2 ‖a‖, mul_div_mul_left _ _ ha_pos.ne']

/-- **Uniqueness of the maximum-distance SOC separating hyperplane**: for `0 ≤ s'` and `s' < ‖x'‖`,
a separating hyperplane `(a, b, γ)` achieves the maximum Euclidean distance `(‖x'‖ - s') / √2` if
and only if `socAffineHyperplane a b γ = socCutHyperplane x'`. -/
theorem soc_separating_hyperplane_eq_iff_max_dist {a : E} {b γ s' : ℝ} {x' : E}
    (hs' : 0 ≤ s') (hviol : s' < ‖x'‖) (hsep : IsSocSeparating a b γ s' x') :
    Metric.infDist (WithLp.toLp 2 (s', x')) (socAffineHyperplane a b γ) = (‖x'‖ - s') / √2 ↔
      socAffineHyperplane a b γ = socCutHyperplane x' := by
  have hx' : 0 < ‖x'‖ := lt_of_le_of_lt hs' hviol
  have hrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hgap : 0 < ‖x'‖ - s' := sub_pos.mpr hviol
  refine ⟨fun heq ↦ ?_, fun hset ↦ ?_⟩
  · rw [(infDist_socAffine_of_isSocSeparating hsep).1] at heq
    rcases hsep with ⟨_, hcone, _⟩
    obtain ⟨hγ, hab⟩ := forall_secondOrderCone_le_iff.mp hcone
    have ha : a ≠ 0 := by
      intro ha0; subst ha0
      simp only [inner_zero_left, norm_zero] at hab heq
      have hle0 : (0 - b * s' - γ) / √(b ^ 2 + 0 ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.sqrt_nonneg _)
      linarith [div_pos hgap hrt2]
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hcs : inner ℝ a x' ≤ ‖a‖ * ‖x'‖ := real_inner_le_norm a x'
    have hbs : ‖a‖ * s' ≤ b * s' := mul_le_mul_of_nonneg_right hab hs'
    have hnum_le : inner ℝ a x' - b * s' - γ ≤ ‖a‖ * (‖x'‖ - s') := by linarith
    have hden_le : √2 * ‖a‖ ≤ √(b ^ 2 + ‖a‖ ^ 2) := by
      refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      linarith [pow_le_pow_left₀ (norm_nonneg a) hab 2]
    have hmid1 :
        (inner ℝ a x' - b * s' - γ) / √(b ^ 2 + ‖a‖ ^ 2) ≤
          (‖a‖ * (‖x'‖ - s')) / √(b ^ 2 + ‖a‖ ^ 2) :=
      div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
    have hmid2 :
        (‖a‖ * (‖x'‖ - s')) / √(b ^ 2 + ‖a‖ ^ 2) ≤ (‖a‖ * (‖x'‖ - s')) / (√2 * ‖a‖) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have hmid3 : (‖a‖ * (‖x'‖ - s')) / (√2 * ‖a‖) = (‖x'‖ - s') / √2 := by
      rw [mul_comm √2 ‖a‖, mul_div_mul_left _ _ ha_pos.ne']
    have hden_pos : 0 < √(b ^ 2 + ‖a‖ ^ 2) := lt_of_lt_of_le (by positivity) hden_le
    have hden_eq : √(b ^ 2 + ‖a‖ ^ 2) = √2 * ‖a‖ := by
      have hdiv_eq :
          (‖a‖ * (‖x'‖ - s')) / √(b ^ 2 + ‖a‖ ^ 2) = (‖a‖ * (‖x'‖ - s')) / (√2 * ‖a‖) := by
        linarith
      have hmul_eq := (div_eq_div_iff hden_pos.ne' (by positivity)).mp hdiv_eq
      exact mul_left_cancel₀ (mul_pos ha_pos hgap).ne' hmul_eq.symm
    have hb_eq : b = ‖a‖ := by
      have hsq_eq : b ^ 2 + ‖a‖ ^ 2 = 2 * ‖a‖ ^ 2 := by
        calc
          b ^ 2 + ‖a‖ ^ 2 = √(b ^ 2 + ‖a‖ ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ = (√2 * ‖a‖) ^ 2 := by rw [hden_eq]
          _ = 2 * ‖a‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
      exact (sq_eq_sq₀ (ha_pos.le.trans hab) ha_pos.le).mp (by linarith)
    have hnum_eq : inner ℝ a x' - b * s' - γ = ‖a‖ * (‖x'‖ - s') := by
      have hdiv_eq :
          (inner ℝ a x' - b * s' - γ) / √(b ^ 2 + ‖a‖ ^ 2) =
            (‖a‖ * (‖x'‖ - s')) / √(b ^ 2 + ‖a‖ ^ 2) := by linarith
      exact (div_left_inj₀ hden_pos.ne').mp hdiv_eq
    subst hb_eq
    have hγ0 : γ = 0 := by linarith
    have hcol : ‖x'‖ • a = ‖a‖ • x' := inner_eq_norm_mul_iff_real.mp (by linarith)
    have ha_smul : a = (‖a‖ / ‖x'‖) • x' := by
      rw [div_eq_inv_mul, mul_smul, ← hcol, inv_smul_smul₀ hx'.ne']
    subst hγ0
    ext z
    simp only [mem_socAffineHyperplane_iff, mem_socCutHyperplane_iff]
    have hc_pos : 0 < ‖a‖ / ‖x'‖ := div_pos ha_pos hx'
    have hnorm_smul : ‖(‖a‖ / ‖x'‖) • x'‖ = (‖a‖ / ‖x'‖) * ‖x'‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    rw [ha_smul, inner_smul_left, RCLike.conj_to_real, hnorm_smul, sub_eq_zero]
    exact ⟨fun h ↦ mul_left_cancel₀ hc_pos.ne' (h.trans (mul_assoc _ _ _)),
      fun h ↦ by rw [h, ← mul_assoc]⟩
  · rw [hset]
    exact (isSocSeparating_canonical_and_dist hs' hviol).2.1

/-- Coordinate-sum specialization on `EuclideanSpace ℝ (Fin n)`: the canonical SOC linear cut takes
the dot-product form `(∑ i, x' i * x i) ≤ ‖x'‖ * s`. -/
theorem mem_socCutHalfspace_euclidean_iff {n : ℕ} {x' : EuclideanSpace ℝ (Fin n)}
    {s : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    WithLp.toLp 2 (s, x) ∈ socCutHalfspace x' ↔
      (∑ i : Fin n, x' i * x i) ≤ ‖x'‖ * s := by
  rw [mem_socCutHalfspace_iff, PiLp.inner_apply]
  simp only [WithLp.toLp_snd, WithLp.toLp_fst, RCLike.inner_apply, RCLike.conj_to_real]
  exact Iff.of_eq (congrArg (· ≤ ‖x'‖ * s) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _))

/-- **Sharpness of `0 ≤ s'` in the maximum-distance SOC separation theorem**: in
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`, at `s' = -10 < 0` and `x' = !₂[1, 0]` (`s' < ‖x'‖`),
`socAffineHyperplane 0 1 0` validly separates `secondOrderCone` from `(s', x')` at distance `10`,
strictly exceeding the distance `11 / √2` of `socCutHyperplane x'`. -/
theorem soc_separating_max_dist_neg_scalar_counterexample :
    let x' : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let s' : ℝ := -10
    s' < ‖x'‖ ∧
      IsSocSeparating (0 : EuclideanSpace ℝ (Fin 2)) 1 0 s' x' ∧
      IsSocSeparating x' ‖x'‖ 0 s' x' ∧
      Metric.infDist (WithLp.toLp 2 (s', x')) (socCutHyperplane x') <
        Metric.infDist (WithLp.toLp 2 (s', x'))
          (socAffineHyperplane (0 : EuclideanSpace ℝ (Fin 2)) 1 0) := by
  intro x' s'
  have hx' : ‖x'‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [x', Fin.sum_univ_two]
  have hs'_lt : s' < ‖x'‖ := by rw [hx']; norm_num [s']
  have hsep0 : IsSocSeparating (0 : EuclideanSpace ℝ (Fin 2)) 1 0 s' x' := by
    rw [isSocSeparating_iff, forall_secondOrderCone_le_iff]; simp [s']
  have hsep1 : IsSocSeparating x' ‖x'‖ 0 s' x' := by
    rw [isSocSeparating_iff, forall_secondOrderCone_le_iff]
    refine ⟨.inl (by rw [hx']; norm_num), ⟨le_rfl, le_rfl⟩, ?_⟩
    rw [real_inner_self_eq_norm_sq, hx']; norm_num [s']
  refine ⟨hs'_lt, hsep0, hsep1, ?_⟩
  have hhyp : socCutHyperplane x' = socAffineHyperplane x' ‖x'‖ 0 := by
    ext z; simp only [socCutHyperplane_def, socAffineHyperplane_def, Set.mem_ofPred_eq, sub_eq_zero]
  rw [hhyp, (infDist_socAffine_of_isSocSeparating hsep1).1,
    (infDist_socAffine_of_isSocSeparating hsep0).1, real_inner_self_eq_norm_sq, hx']
  simp only [inner_zero_left, norm_zero, s']
  have h1 : ((1 : ℝ) ^ 2 - 1 * (-10) - 0) / √((1 : ℝ) ^ 2 + 1 ^ 2) = 11 / √2 := by norm_num
  have h2 : ((0 : ℝ) - 1 * (-10) - 0) / √((1 : ℝ) ^ 2 + 0 ^ 2) = 10 := by norm_num
  rw [h1, h2, div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
  rw [← sq_lt_sq₀ (by norm_num) (by positivity), mul_pow, Real.sq_sqrt zero_le_two]
  norm_num

end SocSeparatingHyperplane

/-! ### Induced rotated-cone linear cuts for Jabr and apparent-current inequalities -/

section RotatedConeCuts

/-- The four-dimensional rotated quadratic cone
`{(x, y, w, z) : ℝ × ℝ × ℝ × ℝ | 0 ≤ w ∧ 0 ≤ z ∧ x ^ 2 + y ^ 2 ≤ w * z}` modeling branch Jabr
and apparent-current inequalities. -/
def rotatedConeSet : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | 0 ≤ q.2.2.1 ∧ 0 ≤ q.2.2.2 ∧ q.1 ^ 2 + q.2.1 ^ 2 ≤ q.2.2.1 * q.2.2.2}

/-- Definitional set equality for `rotatedConeSet`. -/
lemma rotatedConeSet_def :
    rotatedConeSet =
      {q : ℝ × ℝ × ℝ × ℝ |
        0 ≤ q.2.2.1 ∧ 0 ≤ q.2.2.2 ∧ q.1 ^ 2 + q.2.1 ^ 2 ≤ q.2.2.1 * q.2.2.2} := by
  rfl

/-- Membership in `rotatedConeSet`. -/
@[simp, grind =] lemma mem_rotatedConeSet_iff {x y w z : ℝ} :
    (x, y, w, z) ∈ rotatedConeSet ↔ 0 ≤ w ∧ 0 ≤ z ∧ x ^ 2 + y ^ 2 ≤ w * z := .rfl

/-- Convexity of `rotatedConeSet` in `ℝ × ℝ × ℝ × ℝ`. -/
theorem convex_rotatedConeSet : Convex ℝ rotatedConeSet :=
  ProperCone.convex_rotatedQuadraticCone

/-- Closedness of `rotatedConeSet` in `ℝ × ℝ × ℝ × ℝ`. -/
theorem isClosed_rotatedConeSet : IsClosed rotatedConeSet :=
  ProperCone.isClosed_rotatedQuadraticCone

/-- Continuous linear functional on `ℝ × ℝ × ℝ × ℝ` induced by applying the maximum-distance SOC
separating cut at `(x', y', w', z')` to `(2x, 2y, w - z)` and `w + z`:
`4 x' x + 4 y' y + ((w' - z') - n₀) w + (-(w' - z') - n₀) z` where
`n₀ = ‖rotatedLorentzVec x' y' w' z'‖`. -/
noncomputable def rotatedCutLinearForm (x' y' w' z' : ℝ) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (4 * x') • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ) +
    (4 * y') • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) +
    ((w' - z') - ‖rotatedLorentzVec x' y' w' z'‖) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) +
    (-(w' - z') - ‖rotatedLorentzVec x' y' w' z'‖) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))

/-- Definitional formula for `rotatedCutLinearForm` on `4`-tuples. -/
lemma rotatedCutLinearForm_def (x' y' w' z' : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    rotatedCutLinearForm x' y' w' z' q =
      4 * x' * q.1 + 4 * y' * q.2.1 +
        ((w' - z') - ‖rotatedLorentzVec x' y' w' z'‖) * q.2.2.1 +
        (-(w' - z') - ‖rotatedLorentzVec x' y' w' z'‖) * q.2.2.2 := by
  simp [rotatedCutLinearForm, add_assoc]

/-- Evaluation formula for `rotatedCutLinearForm` on `(x, y, w, z)`. -/
@[simp, grind =] lemma rotatedCutLinearForm_apply (x' y' w' z' x y w z : ℝ) :
    rotatedCutLinearForm x' y' w' z' (x, y, w, z) =
      4 * x' * x + 4 * y' * y +
        ((w' - z') - ‖rotatedLorentzVec x' y' w' z'‖) * w +
        (-(w' - z') - ‖rotatedLorentzVec x' y' w' z'‖) * z := by
  simp [rotatedCutLinearForm, add_assoc]

/-- Agreement between `rotatedCutLinearForm x' y' w' z' (x, y, w, z)` and the Lorentz SOC cut
value `socCutVal (rotatedLorentzVec x' y' w' z') (rotatedLorentzVec x y w z) (w + z)`. -/
theorem rotatedCutLinearForm_eq_socCutVal (x' y' w' z' x y w z : ℝ) :
    rotatedCutLinearForm x' y' w' z' (x, y, w, z) =
      socCutVal (rotatedLorentzVec x' y' w' z') (rotatedLorentzVec x y w z) (w + z) := by
  rw [rotatedCutLinearForm_apply, socCutVal_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, rotatedLorentzVec_zero, rotatedLorentzVec_one,
    rotatedLorentzVec_two, RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- Closed linear halfspace `{q : ℝ × ℝ × ℝ × ℝ | rotatedCutLinearForm x' y' w' z' q ≤ 0}`. -/
noncomputable def rotatedCutHalfspace (x' y' w' z' : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | rotatedCutLinearForm x' y' w' z' q ≤ 0}

/-- Definitional set equality for `rotatedCutHalfspace`. -/
lemma rotatedCutHalfspace_def (x' y' w' z' : ℝ) :
    rotatedCutHalfspace x' y' w' z' = {q | rotatedCutLinearForm x' y' w' z' q ≤ 0} := by rfl

/-- Membership in `rotatedCutHalfspace x' y' w' z'`. -/
@[simp, grind =] lemma mem_rotatedCutHalfspace_iff {x' y' w' z' : ℝ} {q : ℝ × ℝ × ℝ × ℝ} :
    q ∈ rotatedCutHalfspace x' y' w' z' ↔ rotatedCutLinearForm x' y' w' z' q ≤ 0 := .rfl

/-- Every `rotatedCutHalfspace x' y' w' z'` is a convex polyhedron in `ℝ × ℝ × ℝ × ℝ`. -/
theorem isConvexPolyhedron_rotatedCutHalfspace (x' y' w' z' : ℝ) :
    TauCeti.IsConvexPolyhedron (rotatedCutHalfspace x' y' w' z') :=
  TauCeti.isConvexPolyhedron_setOf_le (rotatedCutLinearForm x' y' w' z').toContinuousAffineMap

/-- **Global validity of rotated-cone linear cuts**: for every `(x', y', w', z')`,
`rotatedConeSet ⊆ rotatedCutHalfspace x' y' w' z'`. -/
theorem rotatedConeSet_subset_rotatedCutHalfspace (x' y' w' z' : ℝ) :
    rotatedConeSet ⊆ rotatedCutHalfspace x' y' w' z' := by
  rintro ⟨x, y, w, z⟩ hmem
  rw [mem_rotatedCutHalfspace_iff, rotatedCutLinearForm_eq_socCutVal, socCutVal_apply, sub_nonpos]
  have hz_soc : WithLp.toLp 2 (w + z, rotatedLorentzVec x y w z) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) :=
    (rotated_lorentz_norm_le_iff x y w z).mpr hmem
  exact secondOrderCone_subset_socCutHalfspace (rotatedLorentzVec x' y' w' z') hz_soc

/-- **Strict separation of violated rotated-cone points**: whenever `0 ≤ w'`, `0 ≤ z'`, and
`w' * z' < x' ^ 2 + y' ^ 2`, `(x', y', w', z')` strictly violates
`rotatedCutHalfspace x' y' w' z'`. -/
theorem rotatedCutLinearForm_pos_of_violated {x' y' w' z' : ℝ}
    (hw' : 0 ≤ w') (hz' : 0 ≤ z') (hviol : w' * z' < x' ^ 2 + y' ^ 2) :
    0 < rotatedCutLinearForm x' y' w' z' (x', y', w', z') ∧
      (x', y', w', z') ∉ rotatedCutHalfspace x' y' w' z' := by
  have hlorentz := (mul_lt_sq_add_sq_iff_lt_norm_rotatedLorentzVec hw' hz').mp hviol
  have hpos : 0 < rotatedCutLinearForm x' y' w' z' (x', y', w', z') := by
    rw [rotatedCutLinearForm_eq_socCutVal, socCutVal_apply, sub_pos]
    exact (strict_sep_socCutHalfspace (add_nonneg hw' hz') hlorentz).1
  exact ⟨hpos, fun hmem ↦ not_lt_of_ge (mem_rotatedCutHalfspace_iff.mp hmem) hpos⟩

/-- **Exact outer-envelope intersection representation of `rotatedConeSet`**: `q ∈ rotatedConeSet`
holds if and only if `q ∈ rotatedCutHalfspace p.1 p.2.1 p.2.2.1 p.2.2.2` for all `p`. -/
theorem mem_rotatedConeSet_iff_forall_rotatedCut {q : ℝ × ℝ × ℝ × ℝ} :
    q ∈ rotatedConeSet ↔
      ∀ p : ℝ × ℝ × ℝ × ℝ, q ∈ rotatedCutHalfspace p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  rcases q with ⟨x, y, w, z⟩
  refine ⟨fun h p ↦ rotatedConeSet_subset_rotatedCutHalfspace p.1 p.2.1 p.2.2.1 p.2.2.2 h,
    fun hall ↦ ?_⟩
  have hnorm0010 : ‖rotatedLorentzVec 0 0 1 0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_rotatedLorentzVec_sq]; norm_num
  have hnorm0001 : ‖rotatedLorentzVec 0 0 0 1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_rotatedLorentzVec_sq]; norm_num
  have hz : 0 ≤ z := by
    have h1 := mem_rotatedCutHalfspace_iff.mp (hall (0, 0, 1, 0))
    rw [rotatedCutLinearForm_apply, hnorm0010] at h1; linarith
  have hw : 0 ≤ w := by
    have h2 := mem_rotatedCutHalfspace_iff.mp (hall (0, 0, 0, 1))
    rw [rotatedCutLinearForm_apply, hnorm0001] at h2; linarith
  refine ⟨hw, hz, ?_⟩
  by_contra! hviol
  exact (rotatedCutLinearForm_pos_of_violated hw hz hviol).2 (hall (x, y, w, z))

/-- Continuous affine functional on `(P, Q, vSq) : ℝ × ℝ × ℝ` representing the linear cut for the
apparent-current inequality `P ^ 2 + Q ^ 2 ≤ iMaxSq * vSq` separated at `(P', Q', vSq')`. -/
noncomputable def apparentCurrentCutAffineMap (iMaxSq P' Q' vSq' : ℝ) :
    (ℝ × ℝ × ℝ) →ᴬ[ℝ] ℝ :=
  let embedLin : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (ContinuousLinearMap.prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (ContinuousLinearMap.prod (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  let embedAff : (ℝ × ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
    embedLin.toContinuousAffineMap + ContinuousAffineMap.const ℝ (ℝ × ℝ × ℝ) (0, 0, iMaxSq, 0)
  (rotatedCutLinearForm P' Q' iMaxSq vSq').toContinuousAffineMap.comp embedAff

/-- Definitional evaluation formula for `apparentCurrentCutAffineMap`. -/
lemma apparentCurrentCutAffineMap_def (iMaxSq P' Q' vSq' : ℝ) (p : ℝ × ℝ × ℝ) :
    apparentCurrentCutAffineMap iMaxSq P' Q' vSq' p =
      rotatedCutLinearForm P' Q' iMaxSq vSq' (p.1, p.2.1, iMaxSq, p.2.2) := by
  simp [apparentCurrentCutAffineMap]

/-- Evaluation formula for `apparentCurrentCutAffineMap` on `(P, Q, vSq)`. -/
@[simp, grind =] lemma apparentCurrentCutAffineMap_apply
    (iMaxSq P' Q' vSq' P Q vSq : ℝ) :
    apparentCurrentCutAffineMap iMaxSq P' Q' vSq' (P, Q, vSq) =
      rotatedCutLinearForm P' Q' iMaxSq vSq' (P, Q, iMaxSq, vSq) := by
  simp [apparentCurrentCutAffineMap]

/-- Closed affine halfspace outer-approximating `P ^ 2 + Q ^ 2 ≤ iMaxSq * vSq`. -/
noncomputable def apparentCurrentCutHalfspace (iMaxSq P' Q' vSq' : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | apparentCurrentCutAffineMap iMaxSq P' Q' vSq' p ≤ 0}

/-- Definitional set equality for `apparentCurrentCutHalfspace`. -/
lemma apparentCurrentCutHalfspace_def (iMaxSq P' Q' vSq' : ℝ) :
    apparentCurrentCutHalfspace iMaxSq P' Q' vSq' =
      {p | apparentCurrentCutAffineMap iMaxSq P' Q' vSq' p ≤ 0} := by rfl

/-- Membership in `apparentCurrentCutHalfspace iMaxSq P' Q' vSq'`. -/
@[simp, grind =] lemma mem_apparentCurrentCutHalfspace_iff
    {iMaxSq P' Q' vSq' : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ apparentCurrentCutHalfspace iMaxSq P' Q' vSq' ↔
      apparentCurrentCutAffineMap iMaxSq P' Q' vSq' p ≤ 0 := .rfl

/-- Every `apparentCurrentCutHalfspace` is a convex polyhedron in `ℝ × ℝ × ℝ`. -/
theorem isConvexPolyhedron_apparentCurrentCutHalfspace (iMaxSq P' Q' vSq' : ℝ) :
    TauCeti.IsConvexPolyhedron (apparentCurrentCutHalfspace iMaxSq P' Q' vSq') :=
  TauCeti.isConvexPolyhedron_setOf_le (apparentCurrentCutAffineMap iMaxSq P' Q' vSq')

/-- Validity and strict separation for `apparentCurrentCutHalfspace` when `0 ≤ iMaxSq`, `0 ≤ vSq'`,
and `iMaxSq * vSq' < P' ^ 2 + Q' ^ 2`. -/
theorem apparentCurrentCut_valid_and_separates {iMaxSq P' Q' vSq' : ℝ}
    (hi : 0 ≤ iMaxSq) (hv' : 0 ≤ vSq') (hviol : iMaxSq * vSq' < P' ^ 2 + Q' ^ 2) :
    ({p : ℝ × ℝ × ℝ | 0 ≤ p.2.2 ∧ p.1 ^ 2 + p.2.1 ^ 2 ≤ iMaxSq * p.2.2} ⊆
        apparentCurrentCutHalfspace iMaxSq P' Q' vSq') ∧
      (P', Q', vSq') ∉ apparentCurrentCutHalfspace iMaxSq P' Q' vSq' := by
  refine ⟨fun ⟨P, Q, vSq⟩ ⟨hv, hquad⟩ ↦ ?_, ?_⟩
  · rw [mem_apparentCurrentCutHalfspace_iff, apparentCurrentCutAffineMap_apply]
    exact rotatedConeSet_subset_rotatedCutHalfspace P' Q' iMaxSq vSq' ⟨hi, hv, hquad⟩
  · rw [mem_apparentCurrentCutHalfspace_iff, apparentCurrentCutAffineMap_apply, not_le]
    exact (rotatedCutLinearForm_pos_of_violated hi hv' hviol).1

end RotatedConeCuts

/-! ### Cut-management geometry, polyhedral outer approximations, and warm-start invariance -/

section CutManagement

/-- Nonnegative cut-quality / violation measure `max (f x) 0` for an inequality `f x ≤ 0`. -/
def cutViolation {X : Type*} (f : X → ℝ) (x : X) : ℝ := max (f x) 0

/-- Definitional equality for `cutViolation`. -/
lemma cutViolation_def {X : Type*} (f : X → ℝ) (x : X) : cutViolation f x = max (f x) 0 := by rfl

/-- Evaluation formula for `cutViolation`. -/
@[simp, grind =] lemma cutViolation_apply {X : Type*} (f : X → ℝ) (x : X) :
    cutViolation f x = max (f x) 0 := by rfl

/-- `cutViolation f x` is always nonnegative. -/
theorem cutViolation_nonneg {X : Type*} (f : X → ℝ) (x : X) :
    0 ≤ cutViolation f x := le_max_right _ _

/-- `cutViolation f x = 0` holds if and only if `f x ≤ 0`. -/
theorem cutViolation_eq_zero_iff {X : Type*} (f : X → ℝ) (x : X) :
    cutViolation f x = 0 ↔ f x ≤ 0 := max_eq_right_iff

/-- `0 < cutViolation f x` holds if and only if `0 < f x`. -/
theorem cutViolation_pos_iff {X : Type*} (f : X → ℝ) (x : X) :
    0 < cutViolation f x ↔ 0 < f x := by
  rw [cutViolation_apply, lt_max_iff]; simp

/-- Violation measure `max (‖x‖ - s) 0` for a Lorentz SOC constraint `‖x‖ ≤ s`. -/
def socViolation {E : Type*} [NormedAddCommGroup E] (s : ℝ) (x : E) : ℝ :=
  cutViolation (fun z : ℝ × E ↦ ‖z.2‖ - z.1) (s, x)

/-- Definitional formula for `socViolation`. -/
lemma socViolation_def {E : Type*} [NormedAddCommGroup E] (s : ℝ) (x : E) :
    socViolation s x = max (‖x‖ - s) 0 := by rfl

/-- Evaluation formula for `socViolation`. -/
@[simp, grind =] lemma socViolation_apply {E : Type*} [NormedAddCommGroup E] (s : ℝ) (x : E) :
    socViolation s x = max (‖x‖ - s) 0 := by rfl

/-- For `0 ≤ s'` and `s' < ‖x'‖`, the maximum Euclidean separation distance to `socCutHyperplane x'`
equals `socViolation s' x' / √2`. -/
theorem infDist_socCutHyperplane_eq_socViolation_div_sqrt_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s' : ℝ} {x' : E} (hs' : 0 ≤ s') (hviol : s' < ‖x'‖) :
    Metric.infDist (WithLp.toLp 2 (s', x')) (socCutHyperplane x') =
      socViolation s' x' / √2 := by
  rw [(isSocSeparating_canonical_and_dist hs' hviol).2.1, socViolation_apply,
    max_eq_left (sub_pos.mpr hviol).le]

/-- Violation measure `max (x ^ 2 + y ^ 2 - w * z) 0` for `x ^ 2 + y ^ 2 ≤ w * z`. -/
def rotatedQuadViolation (x y w z : ℝ) : ℝ :=
  cutViolation (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2 - q.2.2.1 * q.2.2.2) (x, y, w, z)

/-- Definitional formula for `rotatedQuadViolation`. -/
lemma rotatedQuadViolation_def (x y w z : ℝ) :
    rotatedQuadViolation x y w z = max (x ^ 2 + y ^ 2 - w * z) 0 := by rfl

/-- Evaluation formula for `rotatedQuadViolation`. -/
@[simp, grind =] lemma rotatedQuadViolation_apply (x y w z : ℝ) :
    rotatedQuadViolation x y w z = max (x ^ 2 + y ^ 2 - w * z) 0 := by rfl

/-- `0 < rotatedQuadViolation x y w z` holds if and only if `w * z < x ^ 2 + y ^ 2`. -/
theorem rotatedQuadViolation_pos_iff {x y w z : ℝ} :
    0 < rotatedQuadViolation x y w z ↔ w * z < x ^ 2 + y ^ 2 := by
  rw [rotatedQuadViolation, cutViolation_pos_iff, sub_pos]

/-- Cosine of the angle between two linear cut normal vectors `c, d : E`. -/
noncomputable def cutCosine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c d : E) : ℝ := inner ℝ c d / (‖c‖ * ‖d‖)

/-- Definitional formula for `cutCosine`. -/
lemma cutCosine_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c d : E) :
    cutCosine c d = inner ℝ c d / (‖c‖ * ‖d‖) := by rfl

/-- Evaluation formula for `cutCosine`. -/
@[simp, grind =] lemma cutCosine_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c d : E) : cutCosine c d = inner ℝ c d / (‖c‖ * ‖d‖) := by rfl

/-- Symmetry of `cutCosine`. -/
theorem cutCosine_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c d : E) :
    cutCosine c d = cutCosine d c := by
  rw [cutCosine_apply, cutCosine_apply, real_inner_comm, mul_comm ‖c‖ ‖d‖]

/-- Cauchy–Schwarz bound `|cutCosine c d| ≤ 1` for all `c, d : E`. -/
theorem abs_cutCosine_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c d : E) : |cutCosine c d| ≤ 1 := by
  rw [cutCosine_apply, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg d))]
  rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg c) (norm_nonneg d)) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (abs_real_inner_le_norm c d)

/-- Self-cosine `cutCosine c c = 1` for every nonzero normal `c ≠ 0`. -/
theorem cutCosine_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E} (hc : c ≠ 0) : cutCosine c c = 1 := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [cutCosine_apply, real_inner_self_eq_norm_sq, sq, div_self (mul_pos hpos hpos).ne']

/-- Positive scalar rescaling invariance of `cutCosine`: `cutCosine (a • c) (b • d) = cutCosine c d`
whenever `0 < a` and `0 < b`. -/
theorem cutCosine_smul_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : E) :
    cutCosine (a • c) (b • d) = cutCosine c d := by
  rw [cutCosine_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real, norm_smul, norm_smul,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  calc
    a * (b * inner ℝ c d) / (a * ‖c‖ * (b * ‖d‖))
        = (a * b) * inner ℝ c d / ((a * b) * (‖c‖ * ‖d‖)) := by ring
    _ = cutCosine c d := mul_div_mul_left _ _ (mul_pos ha hb).ne'

/-- Parallelism rejection predicate: two nonzero cut normals `c, d : E` are `εPar`-parallel when
`1 - εPar < cutCosine c d`. -/
def IsTooParallel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (εPar : ℝ) (c d : E) : Prop :=
  c ≠ 0 ∧ d ≠ 0 ∧ 1 - εPar < cutCosine c d

/-- Definitional equality for `IsTooParallel`. -/
lemma isTooParallel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (εPar : ℝ) (c d : E) :
    IsTooParallel εPar c d = (c ≠ 0 ∧ d ≠ 0 ∧ 1 - εPar < cutCosine c d) := by rfl

/-- Characterization of `IsTooParallel`. -/
@[simp, grind =] lemma isTooParallel_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {εPar : ℝ} {c d : E} :
    IsTooParallel εPar c d ↔ c ≠ 0 ∧ d ≠ 0 ∧ 1 - εPar < cutCosine c d := .rfl

/-- For `εPar < 1`, `1 - εPar < cutCosine c d` automatically forces `c ≠ 0` and `d ≠ 0`. -/
theorem isTooParallel_iff_of_lt_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {εPar : ℝ} (hε : εPar < 1) {c d : E} :
    IsTooParallel εPar c d ↔ 1 - εPar < cutCosine c d := by
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨?_, ?_, h⟩⟩
  · intro hc; subst hc; simp only [cutCosine_apply, inner_zero_left, zero_div] at h; linarith
  · intro hd; subst hd; simp only [cutCosine_apply, inner_zero_right, zero_div] at h; linarith

/-- Symmetry of `IsTooParallel`. -/
theorem isTooParallel_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {εPar : ℝ} {c d : E} : IsTooParallel εPar c d ↔ IsTooParallel εPar d c := by
  rw [isTooParallel_iff, isTooParallel_iff, cutCosine_comm]; tauto

/-- Positive scalar rescaling invariance of `IsTooParallel`. -/
theorem isTooParallel_smul_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {εPar a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c d : E} :
    IsTooParallel εPar (a • c) (b • d) ↔ IsTooParallel εPar c d := by
  rw [isTooParallel_iff, isTooParallel_iff, cutCosine_smul_pos ha hb,
    smul_ne_zero_iff_right ha.ne', smul_ne_zero_iff_right hb.ne']

/-- Every nonzero normal vector `c` is `εPar`-parallel to itself for every `0 < εPar`. -/
theorem isTooParallel_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {εPar : ℝ} (hε : 0 < εPar) {c : E} (hc : c ≠ 0) : IsTooParallel εPar c c :=
  ⟨hc, hc, by rw [cutCosine_self hc]; linarith⟩

/-- Relative objective-improvement stall counter update rule: increments `r` to `r + 1` when
`z - z₀ < z₀ * εFtol`, and resets to `0` otherwise. -/
noncomputable def nextStallCount (εFtol z₀ z : ℝ) (r : ℕ) : ℕ :=
  if z - z₀ < z₀ * εFtol then r + 1 else 0

/-- Definitional formula for `nextStallCount`. -/
lemma nextStallCount_def (εFtol z₀ z : ℝ) (r : ℕ) :
    nextStallCount εFtol z₀ z r = if z - z₀ < z₀ * εFtol then r + 1 else 0 := by rfl

/-- Evaluation formula for `nextStallCount`. -/
@[simp, grind =] lemma nextStallCount_apply (εFtol z₀ z : ℝ) (r : ℕ) :
    nextStallCount εFtol z₀ z r = if z - z₀ < z₀ * εFtol then r + 1 else 0 := by rfl

/-- `nextStallCount εFtol z₀ z r = 0` holds if and only if `z₀ * εFtol ≤ z - z₀`. -/
theorem nextStallCount_eq_zero_iff (εFtol z₀ z : ℝ) (r : ℕ) :
    nextStallCount εFtol z₀ z r = 0 ↔ z₀ * εFtol ≤ z - z₀ := by
  rw [nextStallCount_apply]
  split_ifs with h
  · simp [not_le_of_gt h]
  · simp [le_of_not_gt h]

/-- Data record for a tracked affine linear cut `lhs x ≤ rhs` over a real topological vector space
`X`, storing `lhs : X →L[ℝ] ℝ`, `rhs : ℝ`, and iteration `age : ℕ`. -/
structure TrackedLinearCut (X : Type*) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] where
  /-- Continuous linear functional `c^⊤ x` on the left-hand side of the cut. -/
  lhs : X →L[ℝ] ℝ
  /-- Scalar right-hand side bound `d` in `lhs x ≤ rhs`. -/
  rhs : ℝ
  /-- Number of cutting-plane rounds elapsed since insertion. -/
  age : ℕ

section PolyhedralPool
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- Continuous affine functional `x ↦ cut.lhs x - cut.rhs` associated with
`cut : TrackedLinearCut X`. -/
def TrackedLinearCut.toContinuousAffineMap (cut : TrackedLinearCut X) : X →ᴬ[ℝ] ℝ :=
  cut.lhs.toContinuousAffineMap - ContinuousAffineMap.const ℝ X cut.rhs

/-- Definitional equality for `TrackedLinearCut.toContinuousAffineMap`. -/
lemma TrackedLinearCut.toContinuousAffineMap_def (cut : TrackedLinearCut X) :
    cut.toContinuousAffineMap =
      cut.lhs.toContinuousAffineMap - ContinuousAffineMap.const ℝ X cut.rhs := by rfl

/-- Evaluation formula for `TrackedLinearCut.toContinuousAffineMap`. -/
@[simp, grind =] lemma TrackedLinearCut.toContinuousAffineMap_apply
    (cut : TrackedLinearCut X) (x : X) :
    cut.toContinuousAffineMap x = cut.lhs x - cut.rhs := by rfl

/-- Slack `cut.rhs - cut.lhs x` of `cut : TrackedLinearCut X` at `x : X`. -/
def TrackedLinearCut.slack (cut : TrackedLinearCut X) (x : X) : ℝ := cut.rhs - cut.lhs x

/-- Definitional formula for `TrackedLinearCut.slack`. -/
lemma TrackedLinearCut.slack_def (cut : TrackedLinearCut X) (x : X) :
    cut.slack x = cut.rhs - cut.lhs x := by rfl

/-- Evaluation formula for `TrackedLinearCut.slack`. -/
@[simp, grind =] lemma TrackedLinearCut.slack_apply (cut : TrackedLinearCut X) (x : X) :
    cut.slack x = cut.rhs - cut.lhs x := by rfl

/-- Closed halfspace `{x : X | cut.lhs x ≤ cut.rhs}` cut out by `cut : TrackedLinearCut X`. -/
def TrackedLinearCut.halfspace (cut : TrackedLinearCut X) : Set X := {x | cut.lhs x ≤ cut.rhs}

/-- Definitional set equality for `TrackedLinearCut.halfspace`. -/
lemma TrackedLinearCut.halfspace_def (cut : TrackedLinearCut X) :
    cut.halfspace = {x | cut.lhs x ≤ cut.rhs} := by rfl

/-- Membership in `cut.halfspace`. -/
@[simp, grind =] lemma TrackedLinearCut.mem_halfspace_iff (cut : TrackedLinearCut X) {x : X} :
    x ∈ cut.halfspace ↔ cut.lhs x ≤ cut.rhs := .rfl

/-- Every `cut.halfspace` is a convex polyhedron in `X`. -/
theorem TrackedLinearCut.isConvexPolyhedron_halfspace (cut : TrackedLinearCut X) :
    TauCeti.IsConvexPolyhedron cut.halfspace := by
  have hset : cut.halfspace = {x | cut.toContinuousAffineMap x ≤ 0} := by ext x; simp
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_le cut.toContinuousAffineMap

/-- Increment the age of a tracked cut by one round without altering its geometry. -/
def TrackedLinearCut.stepAge (cut : TrackedLinearCut X) : TrackedLinearCut X :=
  ⟨cut.lhs, cut.rhs, cut.age + 1⟩

/-- Definitional equality for `TrackedLinearCut.stepAge`. -/
lemma TrackedLinearCut.stepAge_def (cut : TrackedLinearCut X) :
    cut.stepAge = ⟨cut.lhs, cut.rhs, cut.age + 1⟩ := by rfl

/-- Halfspace invariance under `stepAge`. -/
@[simp, grind =] lemma TrackedLinearCut.halfspace_stepAge (cut : TrackedLinearCut X) :
    cut.stepAge.halfspace = cut.halfspace := by rfl

/-- Validity predicate: `cut` is valid on `target : Set X` when `target ⊆ cut.halfspace`. -/
def IsCutValid (target : Set X) (cut : TrackedLinearCut X) : Prop := target ⊆ cut.halfspace

/-- Definitional equality for `IsCutValid`. -/
lemma isCutValid_def (target : Set X) (cut : TrackedLinearCut X) :
    IsCutValid target cut = (target ⊆ cut.halfspace) := by rfl

/-- Characterization of `IsCutValid`. -/
@[simp, grind =] lemma isCutValid_iff {target : Set X} {cut : TrackedLinearCut X} :
    IsCutValid target cut ↔ ∀ x ∈ target, cut.lhs x ≤ cut.rhs := .rfl

/-- Tightness predicate: `cut` is tight (active) at `x : X` when `cut.lhs x = cut.rhs`. -/
def IsCutTight (cut : TrackedLinearCut X) (x : X) : Prop := cut.lhs x = cut.rhs

/-- Definitional equality for `IsCutTight`. -/
lemma isCutTight_def (cut : TrackedLinearCut X) (x : X) :
    IsCutTight cut x = (cut.lhs x = cut.rhs) := by rfl

/-- Characterization of `IsCutTight`. -/
@[simp, grind =] lemma isCutTight_iff {cut : TrackedLinearCut X} {x : X} :
    IsCutTight cut x ↔ cut.lhs x = cut.rhs := .rfl

/-- Expired slack cut predicate: `cut` has age `≥ tAge` and slack strictly exceeding `εSlack` at
`x` (for `εSlack = 0`, `cut.lhs x < cut.rhs`, i.e., feasible and not tight). -/
def IsExpiredSlackCut (tAge : ℕ) (εSlack : ℝ) (cut : TrackedLinearCut X) (x : X) : Prop :=
  tAge ≤ cut.age ∧ εSlack < cut.slack x

/-- Definitional equality for `IsExpiredSlackCut`. -/
lemma isExpiredSlackCut_def (tAge : ℕ) (εSlack : ℝ) (cut : TrackedLinearCut X) (x : X) :
    IsExpiredSlackCut tAge εSlack cut x = (tAge ≤ cut.age ∧ εSlack < cut.slack x) := by rfl

/-- Characterization of `IsExpiredSlackCut`. -/
@[simp, grind =] lemma isExpiredSlackCut_iff
    {tAge : ℕ} {εSlack : ℝ} {cut : TrackedLinearCut X} {x : X} :
    IsExpiredSlackCut tAge εSlack cut x ↔ tAge ≤ cut.age ∧ εSlack < cut.slack x := .rfl

/-- Cutting-plane outer-approximation region `base ∩ {x | ∀ cut ∈ pool, cut.lhs x ≤ cut.rhs}` formed
by intersecting `base` with a finite list `pool` of linear cuts. -/
def cutPoolRegion (base : Set X) (pool : List (TrackedLinearCut X)) : Set X :=
  base ∩ {x | ∀ cut ∈ pool, cut.lhs x ≤ cut.rhs}

/-- Definitional set equality for `cutPoolRegion`. -/
lemma cutPoolRegion_def (base : Set X) (pool : List (TrackedLinearCut X)) :
    cutPoolRegion base pool = base ∩ {x | ∀ cut ∈ pool, cut.lhs x ≤ cut.rhs} := by rfl

/-- Membership in `cutPoolRegion base pool`. -/
@[simp, grind =] lemma mem_cutPoolRegion_iff {base : Set X} {pool : List (TrackedLinearCut X)}
    {x : X} :
    x ∈ cutPoolRegion base pool ↔ x ∈ base ∧ ∀ cut ∈ pool, cut.lhs x ≤ cut.rhs := .rfl

/-- With an empty cut pool, `cutPoolRegion base []` equals `base`. -/
@[simp] theorem cutPoolRegion_nil (base : Set X) : cutPoolRegion base [] = base := by ext x; simp

/-- **Polyhedrality of `cutPoolRegion`**: whenever `base` is a convex polyhedron,
`cutPoolRegion base pool` is a convex polyhedron for every finite cut list `pool`. -/
theorem isConvexPolyhedron_cutPoolRegion {base : Set X}
    (hbase : TauCeti.IsConvexPolyhedron base) (pool : List (TrackedLinearCut X)) :
    TauCeti.IsConvexPolyhedron (cutPoolRegion base pool) := by
  refine hbase.inter ?_
  let g : Fin pool.length → (X →ᴬ[ℝ] ℝ) := fun i ↦ (pool.get i).toContinuousAffineMap
  have hset : {x : X | ∀ cut ∈ pool, cut.lhs x ≤ cut.rhs} = {x : X | ∀ i, g i x ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, g, TrackedLinearCut.toContinuousAffineMap_apply, sub_nonpos]
    exact ⟨fun h i ↦ h (pool.get i) (List.get_mem pool i),
      fun h cut hcut ↦ by obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hcut; exact h i⟩
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- **Outer-approximation soundness**: if `target ⊆ base` and every cut in `pool` is valid on
`target`, then `target ⊆ cutPoolRegion base pool`. -/
theorem subset_cutPoolRegion_of_valid {target base : Set X} {pool : List (TrackedLinearCut X)}
    (hbase : target ⊆ base) (hvalid : ∀ cut ∈ pool, IsCutValid target cut) :
    target ⊆ cutPoolRegion base pool := by
  intro x hx
  exact mem_cutPoolRegion_iff.mpr ⟨hbase hx, fun cut hcut ↦ hvalid cut hcut hx⟩

/-- **Monotonicity under cut addition**: prepending valid cuts `newCuts` shrinks the outer
approximation while preserving `target ⊆ cutPoolRegion base (newCuts ++ pool)`. -/
theorem cutPoolRegion_append_subset_and_valid {target base : Set X}
    {newCuts pool : List (TrackedLinearCut X)}
    (hsub : target ⊆ cutPoolRegion base pool)
    (hnew : ∀ cut ∈ newCuts, IsCutValid target cut) :
    target ⊆ cutPoolRegion base (newCuts ++ pool) ∧
      cutPoolRegion base (newCuts ++ pool) ⊆ cutPoolRegion base pool := by
  refine ⟨fun x hx ↦ mem_cutPoolRegion_iff.mpr ⟨(hsub hx).1, fun cut hcut ↦ ?_⟩,
    fun x hx ↦ mem_cutPoolRegion_iff.mpr
      ⟨hx.1, fun cut hcut ↦ hx.2 cut (List.mem_append_right newCuts hcut)⟩⟩
  rcases List.mem_append.mp hcut with h1 | h2
  · exact hnew cut h1 hx
  · exact (hsub hx).2 cut h2

/-- Cut-expiration filter removing cuts satisfying `IsExpiredSlackCut tAge εSlack cut x`. -/
noncomputable def pruneExpiredCuts (tAge : ℕ) (εSlack : ℝ) (x : X)
    (pool : List (TrackedLinearCut X)) : List (TrackedLinearCut X) :=
  List.filter (fun cut ↦ @decide (¬ IsExpiredSlackCut tAge εSlack cut x)
    (Classical.propDecidable _)) pool

/-- Definitional formula for `pruneExpiredCuts`. -/
lemma pruneExpiredCuts_def (tAge : ℕ) (εSlack : ℝ) (x : X)
    (pool : List (TrackedLinearCut X)) :
    pruneExpiredCuts tAge εSlack x pool =
      List.filter (fun cut ↦ @decide (¬ IsExpiredSlackCut tAge εSlack cut x)
        (Classical.propDecidable _)) pool := by rfl

/-- Membership characterization for `pruneExpiredCuts`. -/
@[simp, grind =] theorem mem_pruneExpiredCuts_iff {tAge : ℕ} {εSlack : ℝ} {x : X}
    {pool : List (TrackedLinearCut X)} {cut : TrackedLinearCut X} :
    cut ∈ pruneExpiredCuts tAge εSlack x pool ↔
      cut ∈ pool ∧ ¬ IsExpiredSlackCut tAge εSlack cut x := by
  rw [pruneExpiredCuts_def, List.mem_filter]
  simp only [decide_eq_true_eq]

/-- **Soundness and tight-cut retention of `pruneExpiredCuts`**:
1. Pruning expired slack cuts preserves validity on `target`,
2. Pruning preserves convex polyhedrality of `cutPoolRegion`, and
3. Whenever `0 ≤ εSlack`, every cut in `pool` that is tight at `x` (`IsCutTight cut x`) is
   retained. -/
theorem pruneExpiredCuts_valid_polyhedral_and_retains_tight
    {target base : Set X} {pool : List (TrackedLinearCut X)}
    (hbase_poly : TauCeti.IsConvexPolyhedron base)
    (hbase_sub : target ⊆ base)
    (hvalid : ∀ cut ∈ pool, IsCutValid target cut)
    (tAge : ℕ) {εSlack : ℝ} (hε : 0 ≤ εSlack) (x : X) :
    target ⊆ cutPoolRegion base (pruneExpiredCuts tAge εSlack x pool) ∧
      TauCeti.IsConvexPolyhedron (cutPoolRegion base (pruneExpiredCuts tAge εSlack x pool)) ∧
      (∀ cut ∈ pool, IsCutTight cut x → cut ∈ pruneExpiredCuts tAge εSlack x pool) := by
  refine ⟨subset_cutPoolRegion_of_valid hbase_sub fun cut hcut ↦
    hvalid cut (mem_pruneExpiredCuts_iff.mp hcut).1,
    isConvexPolyhedron_cutPoolRegion hbase_poly _,
    fun cut hcut htight ↦ mem_pruneExpiredCuts_iff.mpr ⟨hcut, ?_⟩⟩
  rw [isExpiredSlackCut_iff, TrackedLinearCut.slack_apply, isCutTight_iff.mp htight, sub_self]
  rintro ⟨-, hlt⟩
  exact not_lt_of_ge hε hlt

end PolyhedralPool

/-! ### Branch-tagged warm-start validity across load changes and contingencies -/

section WarmStartInvariance

/-- Purely data-valued linear cut tagged with the network branch `branch : Branch` whose SOC
constraint generated it. -/
structure BranchTaggedCut (Branch X : Type*)
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] where
  /-- Identifier of the branch associated with this SOC linear cut. -/
  branch : Branch
  /-- Underlying tracked linear cut on the power-flow variable space `X`. -/
  cut : TrackedLinearCut X

variable {Branch X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- Filter a warm-start pool of branch-tagged cuts to retain only cuts whose branch belongs to the
currently operational branch set `activeBranches`. -/
noncomputable def retainOperationalCuts (activeBranches : Set Branch)
    (pool : List (BranchTaggedCut Branch X)) : List (TrackedLinearCut X) :=
  (List.filter (fun bc ↦ @decide (bc.branch ∈ activeBranches) (Classical.propDecidable _))
    pool).map BranchTaggedCut.cut

/-- Definitional formula for `retainOperationalCuts`. -/
lemma retainOperationalCuts_def (activeBranches : Set Branch)
    (pool : List (BranchTaggedCut Branch X)) :
    retainOperationalCuts activeBranches pool =
      (List.filter (fun bc ↦ @decide (bc.branch ∈ activeBranches) (Classical.propDecidable _))
        pool).map BranchTaggedCut.cut := by rfl

/-- Membership characterization for `retainOperationalCuts`. -/
@[simp, grind =] theorem mem_retainOperationalCuts_iff {activeBranches : Set Branch}
    {pool : List (BranchTaggedCut Branch X)} {c : TrackedLinearCut X} :
    c ∈ retainOperationalCuts activeBranches pool ↔
      ∃ bc ∈ pool, bc.branch ∈ activeBranches ∧ bc.cut = c := by
  rw [retainOperationalCuts_def, List.mem_map]
  simp only [List.mem_filter, decide_eq_true_eq, and_assoc]

/-- Canonical branch-local rotated-cone linear cut pulled back along a branch coordinate map
`branchConeMap e : X →L[ℝ] (ℝ × ℝ × ℝ × ℝ)` at reference tuple `(x', y', w', z')`. -/
noncomputable def mkBranchRotatedCut (branchConeMap : Branch → (X →L[ℝ] (ℝ × ℝ × ℝ × ℝ)))
    (e : Branch) (x' y' w' z' : ℝ) (age : ℕ := 0) : BranchTaggedCut Branch X where
  branch := e
  cut :=
    { lhs := (rotatedCutLinearForm x' y' w' z').comp (branchConeMap e)
      rhs := 0
      age := age }

/-- Definitional formula for `mkBranchRotatedCut`. -/
lemma mkBranchRotatedCut_def (branchConeMap : Branch → (X →L[ℝ] (ℝ × ℝ × ℝ × ℝ)))
    (e : Branch) (x' y' w' z' : ℝ) (age : ℕ) :
    mkBranchRotatedCut branchConeMap e x' y' w' z' age =
      { branch := e
        cut :=
          { lhs := (rotatedCutLinearForm x' y' w' z').comp (branchConeMap e)
            rhs := 0
            age := age } } := by rfl

/-- Branch field of `mkBranchRotatedCut`. -/
@[simp, grind =] lemma mkBranchRotatedCut_branch
    (branchConeMap : Branch → (X →L[ℝ] (ℝ × ℝ × ℝ × ℝ)))
    (e : Branch) (x' y' w' z' : ℝ) (age : ℕ) :
    (mkBranchRotatedCut branchConeMap e x' y' w' z' age).branch = e := by rfl

/-- Every `mkBranchRotatedCut` is unconditionally valid on
`{x | branchConeMap e x ∈ rotatedConeSet}`, independently of load, generation, or bid data. -/
theorem isCutValid_mkBranchRotatedCut
    (branchConeMap : Branch → (X →L[ℝ] (ℝ × ℝ × ℝ × ℝ)))
    (e : Branch) (x' y' w' z' : ℝ) (age : ℕ) :
    IsCutValid {x : X | branchConeMap e x ∈ rotatedConeSet}
      (mkBranchRotatedCut branchConeMap e x' y' w' z' age).cut := by
  intro x hx
  change rotatedCutLinearForm x' y' w' z' (branchConeMap e x) ≤ 0
  exact rotatedConeSet_subset_rotatedCutHalfspace x' y' w' z' hx

/-- **Warm-start validity across load/bid changes and branch contingencies**: if each branch-tagged
cut `bc ∈ pool` is valid on `{x | branchConeMap bc.branch x ∈ rotatedConeSet}`, then for *any*
new market/nodal-balance constraint set `marketFeas` (with linear relaxation `marketLin` satisfying
`marketFeas ⊆ marketLin`) and *any* post-contingency operational branch set `activeBranches`, the
warm-started polyhedral region `cutPoolRegion marketLin (retainOperationalCuts activeBranches pool)`
validly outer-approximates the exact post-contingency Jabr SOC feasible set
`{x ∈ marketFeas | ∀ e ∈ activeBranches, branchConeMap e x ∈ rotatedConeSet}`. -/
theorem warmStart_branch_cuts_valid
    (branchConeMap : Branch → (X →L[ℝ] (ℝ × ℝ × ℝ × ℝ)))
    {pool : List (BranchTaggedCut Branch X)}
    (hpool : ∀ bc ∈ pool,
      IsCutValid {x : X | branchConeMap bc.branch x ∈ rotatedConeSet} bc.cut)
    {marketFeas marketLin : Set X} (hmarket : marketFeas ⊆ marketLin)
    (activeBranches : Set Branch) :
    {x : X | x ∈ marketFeas ∧ ∀ e ∈ activeBranches, branchConeMap e x ∈ rotatedConeSet} ⊆
      cutPoolRegion marketLin (retainOperationalCuts activeBranches pool) := by
  refine subset_cutPoolRegion_of_valid (fun x hx ↦ hmarket hx.1) fun c hc x hx ↦ ?_
  obtain ⟨bc, hbc_mem, hbc_act, rfl⟩ := mem_retainOperationalCuts_iff.mp hc
  exact hpool bc hbc_mem (hx.2 bc.branch hbc_act)

/-- **One-round warm-start infeasibility certificate under contingencies**: under the hypotheses of
`warmStart_branch_cuts_valid`, if the warm-started linear program
`cutPoolRegion marketLin (retainOperationalCuts activeBranches pool)` is infeasible (`= ∅`), then
the exact post-contingency Jabr SOC problem is also infeasible (`= ∅`). -/
theorem infeasible_jabr_of_infeasible_warmStart
    (branchConeMap : Branch → (X →L[ℝ] (ℝ × ℝ × ℝ × ℝ)))
    {pool : List (BranchTaggedCut Branch X)}
    (hpool : ∀ bc ∈ pool,
      IsCutValid {x : X | branchConeMap bc.branch x ∈ rotatedConeSet} bc.cut)
    {marketFeas marketLin : Set X} (hmarket : marketFeas ⊆ marketLin)
    (activeBranches : Set Branch)
    (hinfeas : cutPoolRegion marketLin (retainOperationalCuts activeBranches pool) = ∅) :
    {x : X | x ∈ marketFeas ∧ ∀ e ∈ activeBranches, branchConeMap e x ∈ rotatedConeSet} = ∅ :=
  Set.eq_empty_of_subset (warmStart_branch_cuts_valid branchConeMap hpool hmarket activeBranches)
    hinfeas

end WarmStartInvariance

end CutManagement

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-degenerate rotated-cone Jabr cut witness: `(1, 1, 1, 1)` violates `c ^ 2 + s ^ 2 ≤ v₁ * v₂`
(`2 > 1`), generates a valid polyhedral halfspace containing the nontrivial interior Jabr point
`(3 / 5, 4 / 5, 2, 1)` (`1 ≤ 2`), and strictly separates `(1, 1, 1, 1)`. -/
theorem jabr_rotatedCut_separation_witness :
    ((3 / 5, 4 / 5, 2, 1) : ℝ × ℝ × ℝ × ℝ) ∈ rotatedConeSet ∧
      ((3 / 5, 4 / 5, 2, 1) : ℝ × ℝ × ℝ × ℝ) ∈ rotatedCutHalfspace 1 1 1 1 ∧
      ((1, 1, 1, 1) : ℝ × ℝ × ℝ × ℝ) ∉ rotatedCutHalfspace 1 1 1 1 ∧
      TauCeti.IsConvexPolyhedron (rotatedCutHalfspace 1 1 1 1) := by
  have hmem : ((3 / 5, 4 / 5, 2, 1) : ℝ × ℝ × ℝ × ℝ) ∈ rotatedConeSet := by
    rw [mem_rotatedConeSet_iff]; norm_num
  refine ⟨hmem, rotatedConeSet_subset_rotatedCutHalfspace 1 1 1 1 hmem, ?_,
    isConvexPolyhedron_rotatedCutHalfspace 1 1 1 1⟩
  exact (rotatedCutLinearForm_pos_of_violated zero_le_one zero_le_one (by norm_num)).2

/-- Sharpness witness for operational-branch filtering during warm-starts: on a two-branch state
space, a valid rotated-cone cut on branch `0` remains valid on surviving branch `1` states when
filtered via `retainOperationalCuts {1}`, whereas retaining the tripped branch `0` cut without
filtering excludes a valid post-contingency state on `{1}`. -/
theorem warmStart_tripped_branch_filter_sharpness_witness :
    let X := (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)
    let branchMap : Fin 2 → (X →L[ℝ] (ℝ × ℝ × ℝ × ℝ)) :=
      Fin.cases (ContinuousLinearMap.fst ℝ _ _) (fun _ ↦ ContinuousLinearMap.snd ℝ _ _)
    let bc0 := mkBranchRotatedCut branchMap 0 1 1 1 1 0
    let xPost : X := ((1, 1, 1, 1), (0, 0, 1, 1))
    branchMap 1 xPost ∈ rotatedConeSet ∧
      xPost ∈ cutPoolRegion Set.univ (retainOperationalCuts ({1} : Set (Fin 2)) [bc0]) ∧
      xPost ∉ cutPoolRegion Set.univ [bc0.cut] := by
  intro X branchMap bc0 xPost
  have h1 : branchMap 1 xPost ∈ rotatedConeSet := by
    change ((0, 0, 1, 1) : ℝ × ℝ × ℝ × ℝ) ∈ rotatedConeSet
    rw [mem_rotatedConeSet_iff]; norm_num
  have hret : retainOperationalCuts ({1} : Set (Fin 2)) [bc0] = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨bc, hbc, hact, -⟩ := mem_retainOperationalCuts_iff.mp hc
    simp only [List.mem_singleton] at hbc
    subst hbc
    simp [bc0] at hact
  refine ⟨h1, by simp [hret], ?_⟩
  rw [mem_cutPoolRegion_iff]
  rintro ⟨-, hall⟩
  have hcut0 := hall bc0.cut (List.mem_singleton.mpr rfl)
  change rotatedCutLinearForm 1 1 1 1 (1, 1, 1, 1) ≤ 0 at hcut0
  exact (rotatedCutLinearForm_pos_of_violated zero_le_one zero_le_one (by norm_num)).2 hcut0

end Witnesses

end Papers.arxiv_2504_09008
