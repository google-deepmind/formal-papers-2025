module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hadi Abbaszadehpeivasti and Moslem Zamani, "On the convergence rate of the Douglas-Rachford
splitting algorithm", arXiv:2509.06676v2 (preprint dated 2025-09-13),
https://arxiv.org/abs/2509.06676v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2509_06676.Defs
public import Papers.arxiv_2509_06676.Sublinear

/-!
# Source Discrepancies and Sharp Repaired Theorems (`arXiv:2509.06676v2`)

Formal counterexamples on genuine `EuclideanSpace ℝ (Fin n)` carriers satisfying all standing and
local assumptions, together with sharp repaired theorems, for four discrepancies in
`INFORMS-IJOC-Template.tex` (`arXiv:2509.06676v2`, 2025-09-13):

1. **Convex-feasibility distance-to-`P` remark (source line 355)**:
   When `w^N ∈ P` with `P = {x | x 1 = 0}`, `Q = {x | x 1 * √(N - 1) = x 0}`,
   `A = convexNormalCone Q`, `B = convexNormalCone P`, `γ > 0`, `λ = 1`, and `‖w₁‖ = 1`, the
   distance from `y^N` to `P` is `√((N - 1)^N / N^(N + 1))`, whereas `√((N - 1)^(N - 1) / N^N)` is
   `‖y^N - x^N‖` (`erratum1_distP_yN_ne`, `repaired1_distP_yN_eq`, `repaired1_norm_yN_sub_xN_eq`).
2. **Error-bound modulus lower bound (source line 428)**:
   `HasErrorBoundOn` permits `μ < 2 / lam - 1` whenever `√(2 / lam - 1) ≤ μ`
   (`erratum2_mu_lt_two_div_lam_sub_one`, `repaired2_sqrt_two_div_sub_one_le`).
3. **Restricted-strong-monotonicity SOS identity (source lines 513–520)**:
   The displayed sum-of-squares identity omits the `B x⋆` shift inside the first norm-square when
   `B x⋆ ≠ 0` (`propRsmPaperLHS`, `propRsmPaperDisplayedRHS`,
   `erratum3_prop_rsm_displayed_identity_ne` at `μ_f = 1 / 2` where every denominator is nonzero),
   while the proposition's error bound itself holds unconditionally
   (`repaired3_prop_rsm_holds_shifted`).
4. **Cocoercivity tightness remark (source lines 359–367)**:
   With `B = 0` and `A x = (1 / √(N - 1)) (-x₁, x₀)`, the DR operator `T_coc` at `γ = 1, λ = 1`
   is the transpose rotation `T_lowerᵀ` rather than `T_lower`, and without `1 / γ` scaling on `A`
   the `γ ≠ 1` iterate residual does not match `((N - 1)^(N - 1) / N^N) ‖w₁‖^2`
   (`erratum4_cocoercive_drOperator_ne`, `repaired4_cocoercive_rescaled`,
   `repaired4_cocoercive_opposite_drOperator_eq`).

All paper-specific declarations live in `namespace Papers.arxiv_2509_06676`.
-/

public section

namespace Papers.arxiv_2509_06676

open Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ### Erratum 1: Convex-Feasibility Distance to `P` (source line 355) -/

section Erratum1

/-- First subspace `P = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}` in the convex-feasibility
lower-bound construction. -/
def feSubspaceP : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 = 0}

/-- Definitional equation for `feSubspaceP`. -/
theorem feSubspaceP_def :
    feSubspaceP = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by rfl

/-- Membership characterization for `feSubspaceP`. -/
@[simp, grind =] theorem mem_feSubspaceP_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ feSubspaceP ↔ x 1 = 0 := by exact Iff.rfl

/-- Second subspace `Q_N = {x : EuclideanSpace ℝ (Fin 2) | x 1 * √(N - 1) = x 0}` in the
convex-feasibility lower-bound construction. -/
noncomputable def feSubspaceQ (N : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 * Real.sqrt ((N : ℝ) - 1) = x 0}

/-- Definitional equation for `feSubspaceQ`. -/
theorem feSubspaceQ_def (N : ℕ) :
    feSubspaceQ N = {x : EuclideanSpace ℝ (Fin 2) | x 1 * Real.sqrt ((N : ℝ) - 1) = x 0} := by
  rfl

/-- Membership characterization for `feSubspaceQ`. -/
@[simp, grind =] theorem mem_feSubspaceQ_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ feSubspaceQ N ↔ x 1 * Real.sqrt ((N : ℝ) - 1) = x 0 := by exact Iff.rfl

private lemma feSubspaceP_nonempty : feSubspaceP.Nonempty :=
  ⟨0, rfl⟩

private lemma feSubspaceP_closed : IsClosed feSubspaceP :=
  isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const

private lemma feSubspaceP_convex : Convex ℝ feSubspaceP := by
  intro x hx y hy a b _ _ _
  simp only [mem_feSubspaceP_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [hx, hy, mul_zero, mul_zero, add_zero]

private lemma feSubspaceQ_nonempty (N : ℕ) : (feSubspaceQ N).Nonempty :=
  ⟨0, by simp⟩

private lemma feSubspaceQ_closed (N : ℕ) : IsClosed (feSubspaceQ N) :=
  isClosed_eq
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).mul continuous_const)
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)

private lemma feSubspaceQ_convex (N : ℕ) : Convex ℝ (feSubspaceQ N) := by
  intro x hx y hy a b _ _ _
  simp only [mem_feSubspaceQ_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  nlinarith

private lemma isMaximalMonotone_feP :
    IsMaximalMonotone (convexNormalCone feSubspaceP) :=
  isMaximalMonotone_convexNormalCone feSubspaceP_nonempty feSubspaceP_closed feSubspaceP_convex

private lemma isMaximalMonotone_feQ (N : ℕ) :
    IsMaximalMonotone (convexNormalCone (feSubspaceQ N)) :=
  isMaximalMonotone_convexNormalCone (feSubspaceQ_nonempty N)
    (feSubspaceQ_closed N) (feSubspaceQ_convex N)

private lemma proj_feSubspaceP (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj feSubspaceP x = !₂[x 0, 0] := by
  have hunp : x ∈ Metric.unpSet feSubspaceP := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex feSubspaceP_nonempty
      feSubspaceP_closed feSubspaceP_convex]
    trivial
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero feSubspaceP_convex]
  refine ⟨by simp, fun y hy ↦ ?_⟩
  rw [mem_feSubspaceP_iff] at hy
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [hy]

private lemma proj_feSubspaceQ {N : ℕ} (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj (feSubspaceQ N) x =
      !₂[((N : ℝ) - 1) / (N : ℝ) * x 0 + Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * x 1,
        Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * x 0 + (1 : ℝ) / (N : ℝ) * x 1] := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hunp : x ∈ Metric.unpSet (feSubspaceQ N) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (feSubspaceQ_nonempty N)
      (feSubspaceQ_closed N) (feSubspaceQ_convex N)]
    trivial
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (feSubspaceQ_convex N)]
  have hsqrt_sq : Real.sqrt ((N : ℝ) - 1) ^ 2 = (N : ℝ) - 1 := Real.sq_sqrt hN1_nn
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [mem_feSubspaceQ_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : (Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * x 0 + (1 : ℝ) / (N : ℝ) * x 1) *
        Real.sqrt ((N : ℝ) - 1) =
        (Real.sqrt ((N : ℝ) - 1) ^ 2 / (N : ℝ)) * x 0 +
          (Real.sqrt ((N : ℝ) - 1) / (N : ℝ)) * x 1 := by ring
    rw [h1, hsqrt_sq]
  · rw [mem_feSubspaceQ_iff] at hy
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    set s : ℝ := Real.sqrt ((N : ℝ) - 1)
    set n : ℝ := (N : ℝ)
    have hn0 : n ≠ 0 := hN_pos.ne'
    have hs2 : s ^ 2 = n - 1 := hsqrt_sq
    rw [← hy]
    have hdiff0 : x 0 - ((n - 1) / n * x 0 + s / n * x 1) = (x 0 - s * x 1) / n := by
      field_simp [hn0]; ring
    have hdiff1 : x 1 - (s / n * x 0 + 1 / n * x 1) = -s * (x 0 - s * x 1) / n := by
      have h1 : n * x 1 - (s * x 0 + x 1) = s ^ 2 * x 1 - s * x 0 := by
        rw [hs2]; ring
      field_simp [hn0]
      linarith [h1]
    have hy0_diff : y 1 * s - ((n - 1) / n * x 0 + s / n * x 1) =
        s * (y 1 - (s / n * x 0 + 1 / n * x 1)) := by
      have h1 : s * (s / n * x 0) = (n - 1) / n * x 0 := by
        calc s * (s / n * x 0) = s ^ 2 / n * x 0 := by ring
          _ = (n - 1) / n * x 0 := by rw [hs2]
      calc y 1 * s - ((n - 1) / n * x 0 + s / n * x 1)
          = s * y 1 - (s * (s / n * x 0) + s * (1 / n * x 1)) := by rw [h1]; ring
        _ = s * (y 1 - (s / n * x 0 + 1 / n * x 1)) := by ring
    rw [hdiff0, hdiff1, hy0_diff]
    exact le_of_eq (by ring)

private lemma infDist_feSubspaceP (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x feSubspaceP = |x 1| := by
  have hunp : x ∈ Metric.unpSet feSubspaceP := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex feSubspaceP_nonempty
      feSubspaceP_closed feSubspaceP_convex]
    trivial
  rw [← Metric.dist_nearestPointProj_of_mem_unpSet hunp, proj_feSubspaceP, dist_eq_norm]
  rw [← Real.sqrt_sq_eq_abs, PiLp.norm_eq_of_L2]
  congr 1
  rw [Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma drOperator_fe_eq {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    drOperator (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w =
      !₂[((N : ℝ) - 1) / (N : ℝ) * w 0 - Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * w 1,
        Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * w 0 + ((N : ℝ) - 1) / (N : ℝ) * w 1] := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [drOperator_eq_add_smul_sub,
    resolvent_convexNormalCone_eq_nearestPointProj feSubspaceP_nonempty
      feSubspaceP_closed feSubspaceP_convex hγ,
    resolvent_convexNormalCone_eq_nearestPointProj (feSubspaceQ_nonempty N)
      (feSubspaceQ_closed N) (feSubspaceQ_convex N) hγ,
    proj_feSubspaceP, one_smul]
  have href : ((2 : ℝ) • !₂[w 0, (0 : ℝ)] - w : EuclideanSpace ℝ (Fin 2)) = !₂[w 0, -w 1] := by
    ext i; fin_cases i <;> simp [two_mul]
  rw [href, proj_feSubspaceQ hN]
  ext i
  fin_cases i
  · change w 0 + ((((N : ℝ) - 1) / (N : ℝ) * w 0 +
        Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * (-w 1)) - w 0) =
      ((N : ℝ) - 1) / (N : ℝ) * w 0 - Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * w 1
    ring
  · change w 1 + ((Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * w 0 +
        (1 : ℝ) / (N : ℝ) * (-w 1)) - 0) =
      Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * w 0 + ((N : ℝ) - 1) / (N : ℝ) * w 1
    field_simp [hN_pos.ne']
    ring

private lemma drOperator_fe_norm_sq {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ‖drOperator (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w‖ ^ 2 =
      (((N : ℝ) - 1) / (N : ℝ)) * ‖w‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [drOperator_fe_eq hN hγ, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]
  have hsq : Real.sqrt ((N : ℝ) - 1) ^ 2 = (N : ℝ) - 1 := Real.sq_sqrt hN1_nn
  have hcalc : (((N : ℝ) - 1) / (N : ℝ) * w 0 - Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * w 1) ^ 2 +
      (Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * w 0 + ((N : ℝ) - 1) / (N : ℝ) * w 1) ^ 2 =
      (((N : ℝ) - 1) ^ 2 + Real.sqrt ((N : ℝ) - 1) ^ 2) / (N : ℝ) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) := by
    ring
  rw [hcalc, hsq]
  field_simp [hN_pos.ne']
  ring

private lemma drsW_fe_norm {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ : 0 < γ)
    {w₁ : EuclideanSpace ℝ (Fin 2)} (hw₁ : ‖w₁‖ = 1) (k : ℕ) (hk : 1 ≤ k) :
    ‖drsW (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ k‖ =
      Real.sqrt ((((N : ℝ) - 1) / (N : ℝ)) ^ (k - 1)) := by
  have hsq : ∀ m, 1 ≤ m →
      ‖drsW (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ m‖ ^ 2 =
        (((N : ℝ) - 1) / (N : ℝ)) ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [hw₁]
    | succ r hr ih =>
      rw [drsW_succ_eq_drOperator _ _ _ _ _ hr, drOperator_fe_norm_sq hN hγ, ih,
        Nat.add_sub_cancel]
      have hr1 : r = (r - 1) + 1 := by omega
      conv_rhs => rw [hr1, pow_succ']
  rw [← Real.sqrt_sq (norm_nonneg _), hsq k hk]

private lemma assumption1_fe (N : ℕ) {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    Assumption1 (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ lam := by
  refine ⟨isMaximalMonotone_feQ N, isMaximalMonotone_feP, ⟨0, ?_⟩⟩
  rw [Function.mem_fixedPoints_iff, drOperator_eq_add_smul_sub]
  have hP0 : resolvent (convexNormalCone feSubspaceP) γ 0 = 0 := by
    symm
    exact (isMaximalMonotone_feP.eq_resolvent_iff hγ).mpr
      ⟨0, zero_mem_convexNormalCone rfl, by simp⟩
  have hQ0 : resolvent (convexNormalCone (feSubspaceQ N)) γ 0 = 0 := by
    symm
    exact ((isMaximalMonotone_feQ N).eq_resolvent_iff hγ).mpr
      ⟨0, zero_mem_convexNormalCone (by simp), by simp⟩
  simp [hP0, hQ0]

/-- **Repaired Erratum 1 (distance from `y^N` to `P`)**: for all `N ≥ 2` and `γ > 0`, in the
convex-feasibility construction with `w^N ∈ P` and `‖w^N‖ = √(((N - 1)/N)^(N - 1))`, one has
`dist(y^N, P) = √((N - 1)^N / N^(N + 1))` (rather than `√((N - 1)^(N - 1) / N^N)`). -/
theorem repaired1_distP_yN_eq {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ : 0 < γ)
    {w₁ : EuclideanSpace ℝ (Fin 2)}
    (hwN_mem : drsW (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ N ∈
      feSubspaceP)
    (hwN_norm : ‖drsW (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ N‖ =
      Real.sqrt ((((N : ℝ) - 1) / (N : ℝ)) ^ (N - 1))) :
    Metric.infDist
        (drsY (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ N)
        feSubspaceP =
      Real.sqrt (((N : ℝ) - 1) ^ N / (N : ℝ) ^ (N + 1)) := by
  let A := convexNormalCone (feSubspaceQ N)
  let B := convexNormalCone feSubspaceP
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hwN1 : drsW A B γ 1 w₁ N 1 = 0 := mem_feSubspaceP_iff.mp hwN_mem
  have hxN_eq : drsX A B γ 1 w₁ N = drsW A B γ 1 w₁ N := by
    rw [drsX_def, resolvent_convexNormalCone_eq_nearestPointProj feSubspaceP_nonempty
      feSubspaceP_closed feSubspaceP_convex hγ, proj_feSubspaceP]
    ext i; fin_cases i <;> simp [hwN1]
  have hyN_eq : drsY A B γ 1 w₁ N = !₂[((N : ℝ) - 1) / (N : ℝ) * drsW A B γ 1 w₁ N 0,
      Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * drsW A B γ 1 w₁ N 0] := by
    rw [drsY_def, hxN_eq, two_smul, add_sub_cancel_right,
      resolvent_convexNormalCone_eq_nearestPointProj (feSubspaceQ_nonempty N)
        (feSubspaceQ_closed N) (feSubspaceQ_convex N) hγ,
      proj_feSubspaceQ hN, hwN1, mul_zero, mul_zero, add_zero, add_zero]
  have hwN0_sq : drsW A B γ 1 w₁ N 0 ^ 2 = (((N : ℝ) - 1) / (N : ℝ)) ^ (N - 1) := by
    have hns : ‖drsW A B γ 1 w₁ N‖ ^ 2 = drsW A B γ 1 w₁ N 0 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hwN1]
      simp [Real.norm_eq_abs]
    rw [← hns, hwN_norm, Real.sq_sqrt (pow_nonneg (div_nonneg hN1_nn hN_pos.le) _)]
  rw [infDist_feSubspaceP, show drsY (convexNormalCone (feSubspaceQ N))
      (convexNormalCone feSubspaceP) γ 1 w₁ N = drsY A B γ 1 w₁ N from rfl, hyN_eq]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Real.sqrt_sq_eq_abs, mul_pow, div_pow, Real.sq_sqrt hN1_nn, hwN0_sq, div_pow]
  congr 1
  have hpowN : ((N : ℝ) - 1) ^ N = ((N : ℝ) - 1) ^ (N - 1) * ((N : ℝ) - 1) := by
    have hN1 : N = (N - 1) + 1 := by omega
    rw [hN1, pow_succ]
    simp
  have hpowN1 : (N : ℝ) ^ (N + 1) = (N : ℝ) ^ (N - 1) * (N : ℝ) ^ 2 := by
    rw [show N + 1 = (N - 1) + 2 by omega, pow_add]
  rw [hpowN, hpowN1]
  field_simp [hN_pos.ne']

/-- **Repaired Erratum 1 (norm `‖y^N - x^N‖`)**: under the same hypotheses,
`‖y^N - x^N‖ = √((N - 1)^(N - 1) / N^N)`, explaining the source remark's target formula. -/
theorem repaired1_norm_yN_sub_xN_eq {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ : 0 < γ)
    {w₁ : EuclideanSpace ℝ (Fin 2)}
    (hwN_mem : drsW (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ N ∈
      feSubspaceP)
    (hwN_norm : ‖drsW (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ N‖ =
      Real.sqrt ((((N : ℝ) - 1) / (N : ℝ)) ^ (N - 1))) :
    ‖drsY (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ N -
        drsX (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ N‖ =
      Real.sqrt (((N : ℝ) - 1) ^ (N - 1) / (N : ℝ) ^ N) := by
  let A := convexNormalCone (feSubspaceQ N)
  let B := convexNormalCone feSubspaceP
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hwN1 : drsW A B γ 1 w₁ N 1 = 0 := mem_feSubspaceP_iff.mp hwN_mem
  have hxN_eq : drsX A B γ 1 w₁ N = drsW A B γ 1 w₁ N := by
    rw [drsX_def, resolvent_convexNormalCone_eq_nearestPointProj feSubspaceP_nonempty
      feSubspaceP_closed feSubspaceP_convex hγ, proj_feSubspaceP]
    ext i; fin_cases i <;> simp [hwN1]
  have hyN_eq : drsY A B γ 1 w₁ N = !₂[((N : ℝ) - 1) / (N : ℝ) * drsW A B γ 1 w₁ N 0,
      Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * drsW A B γ 1 w₁ N 0] := by
    rw [drsY_def, hxN_eq, two_smul, add_sub_cancel_right,
      resolvent_convexNormalCone_eq_nearestPointProj (feSubspaceQ_nonempty N)
        (feSubspaceQ_closed N) (feSubspaceQ_convex N) hγ,
      proj_feSubspaceQ hN, hwN1, mul_zero, mul_zero, add_zero, add_zero]
  have hwN0_sq : drsW A B γ 1 w₁ N 0 ^ 2 = (((N : ℝ) - 1) / (N : ℝ)) ^ (N - 1) := by
    have hns : ‖drsW A B γ 1 w₁ N‖ ^ 2 = drsW A B γ 1 w₁ N 0 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hwN1]
      simp [Real.norm_eq_abs]
    rw [← hns, hwN_norm, Real.sq_sqrt (pow_nonneg (div_nonneg hN1_nn hN_pos.le) _)]
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  change Real.sqrt
      ((drsY A B γ 1 w₁ N 0 - drsX A B γ 1 w₁ N 0) ^ 2 +
        (drsY A B γ 1 w₁ N 1 - drsX A B γ 1 w₁ N 1) ^ 2) = _
  rw [hyN_eq, hxN_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hwN1, sub_zero]
  have hdiff0 : ((N : ℝ) - 1) / (N : ℝ) * drsW A B γ 1 w₁ N 0 - drsW A B γ 1 w₁ N 0 =
      -(1 / (N : ℝ)) * drsW A B γ 1 w₁ N 0 := by
    field_simp [hN_pos.ne']; ring
  rw [hdiff0]
  have hsum : (-(1 / (N : ℝ)) * drsW A B γ 1 w₁ N 0) ^ 2 +
        (Real.sqrt ((N : ℝ) - 1) / (N : ℝ) * drsW A B γ 1 w₁ N 0) ^ 2 =
      (1 + Real.sqrt ((N : ℝ) - 1) ^ 2) / (N : ℝ) ^ 2 * drsW A B γ 1 w₁ N 0 ^ 2 := by ring
  rw [hsum, Real.sq_sqrt hN1_nn, hwN0_sq, div_pow]
  congr 1
  have hpowN : (N : ℝ) ^ N = (N : ℝ) ^ (N - 1) * (N : ℝ) := by
    have hN1 : N = (N - 1) + 1 := by omega
    rw [hN1, pow_succ]
    simp
  rw [hpowN]
  field_simp [hN_pos.ne']
  ring

/-- **Existence of unit initial iterate landing in `P` at step `N`**: for every `N ≥ 2` and
`γ > 0`, there exists `w₁ : EuclideanSpace ℝ (Fin 2)` with `‖w₁‖ = 1` such that `w^N ∈ P` and
`‖w^N‖ = √(((N - 1)/N)^(N - 1))`. -/
theorem exists_unit_init_fe_mem_P {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ : 0 < γ) :
    ∃ w₁ : EuclideanSpace ℝ (Fin 2), ‖w₁‖ = 1 ∧
      drsW (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ N ∈
        feSubspaceP ∧
      ‖drsW (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ N‖ =
        Real.sqrt ((((N : ℝ) - 1) / (N : ℝ)) ^ (N - 1)) := by
  let c : ℝ := Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
  let s : ℝ := 1 / Real.sqrt (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := hN1_pos.le
  have hc2 : c ^ 2 = ((N : ℝ) - 1) / (N : ℝ) := Real.sq_sqrt (div_nonneg hN1_nn hN_pos.le)
  have hs2 : s ^ 2 = 1 / (N : ℝ) := by
    dsimp only [s]; rw [div_pow, one_pow, Real.sq_sqrt hN_pos.le]
  have hcs2 : c ^ 2 + s ^ 2 = 1 := by rw [hc2, hs2]; field_simp [hN_pos.ne']; ring
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hN1_pos hN_pos)
  have hθ_eq : ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
    refine ⟨Real.arcsin s, ?_, Real.sin_arcsin ?_ ?_⟩
    · have hsq := Real.cos_arcsin s
      have hs_sq : 1 - s ^ 2 = c ^ 2 := by linarith
      rw [hsq, hs_sq, Real.sqrt_sq hc_pos.le]
    · have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
      have hs_le : s ≤ 1 := by
        dsimp only [s]; exact div_le_one_of_le₀ h1 (Real.sqrt_nonneg _)
      linarith [show (0 : ℝ) ≤ s by dsimp only [s]; positivity]
    · have h1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
      dsimp only [s]
      exact div_le_one_of_le₀ h1 (Real.sqrt_nonneg _)
  obtain ⟨θ, hcosθ, hsinθ⟩ := hθ_eq
  let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos (-((N - 1 : ℕ) : ℝ) * θ),
    Real.sin (-((N - 1 : ℕ) : ℝ) * θ)]
  have hw₁_norm : ‖w₁‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [w₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hstep : ∀ m : ℕ, 1 ≤ m →
      drsW (convexNormalCone (feSubspaceQ N)) (convexNormalCone feSubspaceP) γ 1 w₁ m =
        !₂[c ^ (m - 1) * Real.cos (((m - 1 : ℕ) : ℝ) * θ - ((N - 1 : ℕ) : ℝ) * θ),
          c ^ (m - 1) * Real.sin (((m - 1 : ℕ) : ℝ) * θ - ((N - 1 : ℕ) : ℝ) * θ)] := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      ext i; fin_cases i <;> simp [w₁, sub_eq_neg_add]
    | succ r hr ih =>
      rw [drsW_succ_eq_drOperator _ _ _ _ _ hr, drOperator_fe_eq hN hγ, ih]
      have hsub1 : (r + 1 - 1 : ℕ) = (r - 1) + 1 := by omega
      have hc_eq : ((N : ℝ) - 1) / (N : ℝ) = c * c := by rw [← sq, hc2]
      have hsc_eq : Real.sqrt ((N : ℝ) - 1) / (N : ℝ) = c * s := by
        dsimp only [c, s]
        rw [Real.sqrt_div hN1_nn, div_mul_div_comm, mul_one, ← Real.sqrt_mul hN_pos.le,
          Real.sqrt_mul_self hN_pos.le]
      ext i
      fin_cases i
      · change ((N : ℝ) - 1) / (N : ℝ) *
              (c ^ (r - 1) * Real.cos (((r - 1 : ℕ) : ℝ) * θ - ((N - 1 : ℕ) : ℝ) * θ)) -
            Real.sqrt ((N : ℝ) - 1) / (N : ℝ) *
              (c ^ (r - 1) * Real.sin (((r - 1 : ℕ) : ℝ) * θ - ((N - 1 : ℕ) : ℝ) * θ)) =
          c ^ (r + 1 - 1) * Real.cos (((r + 1 - 1 : ℕ) : ℝ) * θ - ((N - 1 : ℕ) : ℝ) * θ)
        rw [hsub1, Nat.cast_add, Nat.cast_one, pow_succ', hc_eq, hsc_eq, ← hcosθ, ← hsinθ]
        have hangle : (((r - 1 : ℕ) : ℝ) + 1) * θ - ((N - 1 : ℕ) : ℝ) * θ =
            (((r - 1 : ℕ) : ℝ) * θ - ((N - 1 : ℕ) : ℝ) * θ) + θ := by ring
        rw [hangle, Real.cos_add]
        ring
      · change Real.sqrt ((N : ℝ) - 1) / (N : ℝ) *
              (c ^ (r - 1) * Real.cos (((r - 1 : ℕ) : ℝ) * θ - ((N - 1 : ℕ) : ℝ) * θ)) +
            ((N : ℝ) - 1) / (N : ℝ) *
              (c ^ (r - 1) * Real.sin (((r - 1 : ℕ) : ℝ) * θ - ((N - 1 : ℕ) : ℝ) * θ)) =
          c ^ (r + 1 - 1) * Real.sin (((r + 1 - 1 : ℕ) : ℝ) * θ - ((N - 1 : ℕ) : ℝ) * θ)
        rw [hsub1, Nat.cast_add, Nat.cast_one, pow_succ', hc_eq, hsc_eq, ← hcosθ, ← hsinθ]
        have hangle : (((r - 1 : ℕ) : ℝ) + 1) * θ - ((N - 1 : ℕ) : ℝ) * θ =
            (((r - 1 : ℕ) : ℝ) * θ - ((N - 1 : ℕ) : ℝ) * θ) + θ := by ring
        rw [hangle, Real.sin_add]
        ring
  refine ⟨w₁, hw₁_norm, ?_, drsW_fe_norm hN hγ hw₁_norm N (by omega)⟩
  rw [hstep N (by omega), mem_feSubspaceP_iff]
  simp

/-- **Counterexample to Erratum 1 (source line 355)**: at `N = 2`, `γ = 1`, `λ = 1`, and
`w₁ = !₂[1 / √2, -(1 / √2)]`, `Assumption1 A B 1 1` holds, `‖w₁‖ = 1`, `w^2 ∈ P`,
`‖w^2‖ = √(1/2)`, and `Metric.infDist y^2 P = √(1/8) ≠ √((2 - 1 : ℝ) ^ 1 / (2 : ℝ) ^ 2)`. -/
theorem erratum1_distP_yN_ne :
    let A := convexNormalCone (feSubspaceQ 2)
    let B := convexNormalCone feSubspaceP
    let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
    Assumption1 A B 1 1 ∧
      ‖w₁‖ = 1 ∧
      drsW A B 1 1 w₁ 2 ∈ feSubspaceP ∧
      ‖drsW A B 1 1 w₁ 2‖ = Real.sqrt (1 / 2) ∧
      Metric.infDist (drsY A B 1 1 w₁ 2) feSubspaceP = Real.sqrt (1 / 8) ∧
      Metric.infDist (drsY A B 1 1 w₁ 2) feSubspaceP ≠
        Real.sqrt (((2 - 1 : ℝ) ^ (2 - 1)) / (2 : ℝ) ^ 2) := by
  intro A B w₁
  have hw₁_norm : ‖w₁‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [w₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    norm_num [div_pow]
  have hw2_eq : drsW A B 1 1 w₁ 2 = !₂[1 / Real.sqrt 2, 0] := by
    rw [drsW_succ_eq_drOperator _ _ _ _ _ le_rfl, drsW_one,
      drOperator_fe_eq (by omega) zero_lt_one]
    ext i
    fin_cases i
    · change ((2 : ℝ) - 1) / (2 : ℝ) * (1 / Real.sqrt 2) -
          Real.sqrt ((2 : ℝ) - 1) / (2 : ℝ) * (-(1 / Real.sqrt 2)) = 1 / Real.sqrt 2
      norm_num; ring
    · change Real.sqrt ((2 : ℝ) - 1) / (2 : ℝ) * (1 / Real.sqrt 2) +
          ((2 : ℝ) - 1) / (2 : ℝ) * (-(1 / Real.sqrt 2)) = 0
      norm_num
  have hw2_mem : drsW A B 1 1 w₁ 2 ∈ feSubspaceP := by
    rw [hw2_eq, mem_feSubspaceP_iff]; rfl
  have hw2_norm : ‖drsW A B 1 1 w₁ 2‖ = Real.sqrt (1 / 2) := by
    rw [drsW_fe_norm (by omega) zero_lt_one hw₁_norm 2 (by omega)]
    norm_num
  have hdist := repaired1_distP_yN_eq (by omega : 2 ≤ 2) zero_lt_one hw2_mem (by
    rw [hw2_norm]; norm_num)
  have hdist_val : Metric.infDist (drsY A B 1 1 w₁ 2) feSubspaceP = Real.sqrt (1 / 8) := by
    rw [hdist]; norm_num
  refine ⟨assumption1_fe 2 zero_lt_one 1, hw₁_norm, hw2_mem, hw2_norm, hdist_val, ?_⟩
  rw [hdist_val]
  intro heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  norm_num [Real.sq_sqrt] at hsq

end Erratum1

/-! ### Erratum 2: Error-Bound Modulus Lower Bound (source line 428) -/

section Erratum2

/-- **Counterexample to Erratum 2 (source line 428)**: on `EuclideanSpace ℝ (Fin 1)` with
`A = convexNormalCone {0}`, `B = ofFun 0`, `γ = 1`, `lam = 1 / 2`, and `w₁ = !₂[1]`, we have
`Assumption1 A B 1 (1 / 2)`, `lam ∈ Set.Ioo 0 2`, `w₁ ∉ Fix T`, `HasErrorBoundOn T Set.univ 2`,
and yet `2 < 2 / (1 / 2 : ℝ) - 1`. -/
theorem erratum2_mu_lt_two_div_lam_sub_one :
    let A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) :=
      VariationalAnalysis.convexNormalCone {(0 : EuclideanSpace ℝ (Fin 1))}
    let B : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := ofFun 0
    let T := drOperator A B 1 (1 / 2)
    let w₁ : EuclideanSpace ℝ (Fin 1) := !₂[1]
    Assumption1 A B 1 (1 / 2) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 ∧
      w₁ ∉ Function.fixedPoints T ∧
      HasErrorBoundOn T Set.univ 2 ∧
      (2 : ℝ) < 2 / (1 / 2 : ℝ) - 1 := by
  intro A B T w₁
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hresB : ∀ w : EuclideanSpace ℝ (Fin 1), resolvent B 1 w = w := fun w ↦ by
    symm; exact (isMaximalMonotone_zero.eq_resolvent_iff zero_lt_one).mpr ⟨0, rfl, by simp⟩
  have hresA : ∀ y : EuclideanSpace ℝ (Fin 1), resolvent A 1 y = 0 := fun y ↦ by
    rw [resolvent_convexNormalCone_eq_nearestPointProj (Set.singleton_nonempty 0)
      isClosed_singleton (convex_singleton 0) zero_lt_one]
    have hunp : y ∈ Metric.unpSet {(0 : EuclideanSpace ℝ (Fin 1))} := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex (Set.singleton_nonempty 0)
        isClosed_singleton (convex_singleton 0)]
      trivial
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp (by simp)).symm
  have hT_eq : ∀ w : EuclideanSpace ℝ (Fin 1), T w = (1 / 2 : ℝ) • w := fun w ↦ by
    dsimp only [T]
    rw [drOperator_eq_add_smul_sub, hresB, hresA, zero_sub, smul_neg]
    module
  have hfix : Function.fixedPoints T = {(0 : EuclideanSpace ℝ (Fin 1))} := by
    ext w; rw [Function.mem_fixedPoints_iff, hT_eq, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun hw ↦ by rw [hw, smul_zero]⟩
    have h0 : ((1 / 2 : ℝ) - 1) • w = 0 := by rw [sub_smul, one_smul, h, sub_self]
    exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have h0_fix : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Function.fixedPoints T := by
    rw [hfix, Set.mem_singleton_iff]
  have hw₁_ne : w₁ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [w₁] at hcoord
  have hinf : ∀ x : EuclideanSpace ℝ (Fin 1),
      Metric.infDist x (Function.fixedPoints T) = ‖x‖ := fun x ↦ by
    rw [hfix]
    exact le_antisymm (by simp [dist_eq_norm])
      ((Metric.le_infDist (Set.singleton_nonempty 0)).mpr fun q hq ↦ by
        rw [Set.mem_singleton_iff.mp hq, dist_zero_right])
  refine ⟨⟨hA, isMaximalMonotone_zero, ⟨0, h0_fix⟩⟩,
    ⟨by norm_num, by norm_num⟩, by simp [hfix, hw₁_ne], ⟨by norm_num, fun w _ ↦ ?_⟩,
    by norm_num⟩
  rw [hinf, hT_eq, show w - (1 / 2 : ℝ) • w = (1 / 2 : ℝ) • w by module,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith

/-- **Repaired Erratum 2 (tight lower bound on error-bound modulus)**: whenever
`Assumption1 A B γ lam` holds on a real Hilbert space with `γ > 0`, `lam ∈ (0, 2)`, `w₁ ∉ Fix T`,
and `T` satisfies the error-bound condition with modulus `μ` on the initial sublevel set
`{w | dist(w, Fix T) ≤ dist(w₁, Fix T)}`, necessarily `√(2 / lam - 1) ≤ μ`. -/
theorem repaired2_sqrt_two_div_sub_one_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H} {γ lam μ : ℝ}
    (hAssump : Assumption1 A B γ lam) (hγ : 0 < γ)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) {w₁ : H}
    (hw₁ : w₁ ∉ Function.fixedPoints (drOperator A B γ lam))
    (heb : HasErrorBoundOn (drOperator A B γ lam)
      {w | Metric.infDist w (Function.fixedPoints (drOperator A B γ lam)) ≤
        Metric.infDist w₁ (Function.fixedPoints (drOperator A B γ lam))} μ) :
    Real.sqrt (2 / lam - 1) ≤ μ := by
  have hsq := (pos_and_sq_ge_of_hasErrorBoundOn_notMem hAssump.1 hAssump.2.1 hγ hlam
    hAssump.2.2 hw₁ heb).2
  simpa [Real.sqrt_sq heb.1] using Real.sqrt_le_sqrt hsq

end Erratum2

/-! ### Erratum 3: Restricted-Strong-Monotonicity SOS Identity (source lines 513–520) -/

section Erratum3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Left-hand side of the displayed identity in the restricted-strong-monotonicity proof
(source lines 508–511 at `β = 1`, `xStar = 0`, `u_x = b xk`, `u_y = b yk`, `v_y ∈ A yk`). -/
noncomputable def propRsmPaperLHS (γ μ_f : ℝ) (b : H → H) (xStar : H) (xk yk vy : H) : ℝ :=
  let barMuF : ℝ := min μ_f 1
  let ux : H := b xk
  let uy : H := b yk
  let S : ℝ := 1 + γ * (1 + barMuF)
  let α₁ : ℝ := (2 / barMuF ^ 2) * (γ * (1 - barMuF ^ 2) + 1 / γ + 2)
  let α₂ : ℝ := 2 * γ * S
  let α₃ : ℝ := 2 * (γ + 1) * S / barMuF
  α₃ * (⟪uy + vy, yk - xStar⟫_ℝ - μ_f * ‖yk - xStar‖ ^ 2) +
    α₁ * (⟪ux - uy, xk - yk⟫_ℝ - ‖ux - uy‖ ^ 2) +
    α₂ * (⟪uy - b xStar, yk - xStar⟫_ℝ - ‖uy - b xStar‖ ^ 2)

/-- Right-hand side of the displayed identity in the restricted-strong-monotonicity proof
(source lines 513–520 at `β = 1`, `xStar = 0`, `u_x = b xk`, `u_y = b yk`, `v_y ∈ A yk`,
`wStar = xStar + γ • b xStar`), omitting the `b xStar` shift in the three SOS norm-squares. -/
noncomputable def propRsmPaperDisplayedRHS (γ lam μ_f : ℝ) (b : H → H) (w xStar : H)
    (xk yk vy Tw : H) : ℝ :=
  let barMuF : ℝ := min μ_f 1
  let ux : H := b xk
  let uy : H := b yk
  let wStar : H := xStar + γ • b xStar
  let μ : ℝ := (γ + γ * barMuF + 1) / (lam * γ * barMuF)
  let C : ℝ := (γ + 1) * ((barMuF + 1) * γ + 1)
  let D : ℝ := 2 * C - 1
  let E : ℝ := (γ + barMuF * γ + 1) ^ 2 / barMuF ^ 2 + 8 * γ ^ 2 * C -
    ((-2 * γ * barMuF ^ 2 + (2 * γ ^ 2 + 4 * γ + 2) / γ) * (γ - 1)) / barMuF ^ 2 -
    16 * γ ^ 2 * C ^ 2 / D
  let D' : ℝ := 2 - 2 * barMuF ^ 2 * γ ^ 4 - 6 * barMuF ^ 2 * γ ^ 3 - 4 * barMuF ^ 2 * γ ^ 2 +
    4 * barMuF * γ ^ 4 + 8 * barMuF * γ ^ 3 + barMuF * γ ^ 2 + 2 * barMuF * γ -
    2 * γ ^ 4 - 2 * γ ^ 3 + 7 * γ ^ 2 + 9 * γ
  let P₁ : ℝ := 2 * barMuF ^ 2 * γ ^ 4 - 4 * barMuF ^ 2 * γ ^ 2 + 2 * barMuF * γ ^ 3 +
    barMuF * γ ^ 2 + 2 * barMuF * γ - 2 * γ ^ 4 - 2 * γ ^ 3 + 7 * γ ^ 2 + 9 * γ + 2
  let P₂ : ℝ := -3 * barMuF ^ 3 * γ ^ 5 - 10 * barMuF ^ 3 * γ ^ 4 - 8 * barMuF ^ 3 * γ ^ 3 -
    3 * barMuF ^ 2 * γ ^ 5 - 7 * barMuF ^ 2 * γ ^ 4 - 8 * barMuF ^ 2 * γ ^ 3 -
    4 * barMuF ^ 2 * γ ^ 2 - barMuF * γ ^ 5 + 4 * barMuF * γ ^ 4 + 19 * barMuF * γ ^ 3 +
    22 * barMuF * γ ^ 2 + 8 * barMuF * γ - γ ^ 5 - 3 * γ ^ 4 + γ ^ 3 + 11 * γ ^ 2 +
    12 * γ + 4
  μ ^ 2 * ‖Tw - w‖ ^ 2 - ‖w - wStar‖ ^ 2 -
    D * ‖w - wStar - (4 * γ * C / D) • ux -
      ((γ * (γ + barMuF * γ + 1) + C / barMuF) / D) • uy -
      (2 * (barMuF * γ + 1 / 2) * C / (barMuF * D)) • vy‖ ^ 2 -
    E * ‖ux - (P₁ / D') • uy + (2 * barMuF * γ ^ 3 * (2 * γ + 3) / D') • vy‖ ^ 2 -
    (γ * (barMuF - 1) ^ 2 * P₂ / (barMuF ^ 2 * D')) *
      ‖uy - (1 / (barMuF - 1)) • vy‖ ^ 2

/-- **Counterexample to Erratum 3 (source lines 513–520)**: on `EuclideanSpace ℝ (Fin 1)` with
`A = convexNormalCone {0}`, `B = ofFun (fun x ↦ x + !₂[1])`, `β = 1`, `γ = 1`, `lam = 1`,
`μ_f = 1 / 2` (so `min μ_f 1 = 1 / 2 ≠ 1` and every denominator in `propRsmPaperDisplayedRHS`
is nonzero), `xStar = 0`, and `w = !₂[2]`, all hypotheses hold (`Assumption1 A B 1 1`,
`IsSetCocoercive 1 B`, `IsRestrictedStronglyMonotone A B (1 / 2)`, `b xStar = !₂[1] ≠ 0`), yet
`propRsmPaperLHS = 0 ≠ -20 = propRsmPaperDisplayedRHS`. -/
theorem erratum3_prop_rsm_displayed_identity_ne :
    let A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) :=
      VariationalAnalysis.convexNormalCone {(0 : EuclideanSpace ℝ (Fin 1))}
    let b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x + !₂[1]
    let B : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := ofFun b
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let w : EuclideanSpace ℝ (Fin 1) := !₂[2]
    let xk := resolvent B 1 w
    let yk := resolvent A 1 ((2 : ℝ) • xk - w)
    let vy := (1 : ℝ)⁻¹ • ((2 : ℝ) • xk - w - yk)
    let Tw := drOperator A B 1 1 w
    Assumption1 A B 1 1 ∧
      IsSetCocoercive 1 B ∧
      IsRestrictedStronglyMonotone A B (1 / 2) ∧
      xStar ∈ zeroSet (opAdd A B) ∧
      vy ∈ A yk ∧
      b xStar ≠ 0 ∧
      propRsmPaperLHS 1 (1 / 2) b
        (xStar := xStar) (xk := xk) (yk := yk) (vy := vy) = 0 ∧
      propRsmPaperDisplayedRHS 1 1 (1 / 2) b
        (w := w) (xStar := xStar) (xk := xk) (yk := yk) (vy := vy) (Tw := Tw) = -20 ∧
      propRsmPaperLHS 1 (1 / 2) b
        (xStar := xStar) (xk := xk) (yk := yk) (vy := vy) ≠
        propRsmPaperDisplayedRHS 1 1 (1 / 2) b
          (w := w) (xStar := xStar) (xk := xk) (yk := yk) (vy := vy) (Tw := Tw) := by
  intro A b B xStar w xk yk vy Tw
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hcoc_b : IsCocoercive 1 b := by
    rw [isCocoercive_iff]
    intro x y
    have hsub : b x - b y = x - y := by dsimp only [b]; abel
    rw [hsub, real_inner_self_eq_norm_sq, one_mul]
  have hB : IsMaximalMonotone B := by
    rw [show B = ofFun b from rfl]
    have hlip : LipschitzWith (1 : ℝ≥0) b := by
      simpa using hcoc_b.lipschitzWith zero_lt_one
    exact isMaximalMonotone_ofFun_of_continuous (hcoc_b.isMonotoneOperator zero_le_one)
      hlip.continuous
  have hcocB : IsSetCocoercive 1 B := isSetCocoercive_ofFun_iff.mpr hcoc_b
  have hzer : zeroSet (opAdd A B) = {(0 : EuclideanSpace ℝ (Fin 1))} := by
    ext z
    rw [mem_zeroSet_iff, mem_opAdd_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hu, _, _, _⟩ ↦ ?_, fun hz ↦ ?_⟩
    · exact Set.mem_singleton_iff.mp (VariationalAnalysis.mem_convexNormalCone_iff.mp hu).1
    · subst hz
      exact ⟨-b 0, VariationalAnalysis.mem_convexNormalCone_iff.mpr ⟨rfl, fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy, sub_self, inner_zero_right]⟩, b 0, rfl, neg_add_cancel _⟩
  have hproj0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      Metric.nearestPointProj (zeroSet (opAdd A B)) x = 0 := fun x ↦ by
    have hunp : x ∈ Metric.unpSet (zeroSet (opAdd A B)) := by
      rw [hzer, Metric.unpSet_eq_univ_of_isClosed_convex (Set.singleton_nonempty 0)
        isClosed_singleton (convex_singleton 0)]
      trivial
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp (by simp [hzer])).symm
  have hrsm : IsRestrictedStronglyMonotone A B (1 / 2) := by
    refine ⟨by norm_num, fun {x u v} hu _ ↦ ?_⟩
    have hx0 : x = 0 :=
      Set.mem_singleton_iff.mp (VariationalAnalysis.mem_convexNormalCone_iff.mp hu).1
    simp [hx0, hproj0]
  have hxk_eq : xk = !₂[(1 / 2 : ℝ)] := by
    dsimp only [xk]
    symm
    refine (hB.eq_resolvent_iff zero_lt_one).mpr ⟨b !₂[(1 / 2 : ℝ)], rfl, ?_⟩
    ext i; fin_cases i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul, b, w,
      Matrix.cons_val_fin_one]
    norm_num
  have hyk_eq : yk = 0 := by
    dsimp only [yk]
    rw [resolvent_convexNormalCone_eq_nearestPointProj (Set.singleton_nonempty 0)
      isClosed_singleton (convex_singleton 0) zero_lt_one]
    have hunp : (2 : ℝ) • xk - w ∈ Metric.unpSet {(0 : EuclideanSpace ℝ (Fin 1))} := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex (Set.singleton_nonempty 0)
        isClosed_singleton (convex_singleton 0)]
      trivial
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp (by simp)).symm
  have hvy_mem : vy ∈ A yk := hA.sub_resolvent_mem zero_lt_one ((2 : ℝ) • xk - w)
  let wStar : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
  have hfix : wStar ∈ Function.fixedPoints (drOperator A B 1 1) := by
    have hBx : resolvent B 1 wStar = (0 : EuclideanSpace ℝ (Fin 1)) := by
      symm; refine (hB.eq_resolvent_iff zero_lt_one).mpr ⟨b 0, rfl, ?_⟩
      ext i; fin_cases i
      simp [b, wStar]
    have hAx : resolvent A 1 ((2 : ℝ) • resolvent B 1 wStar - wStar) =
        (0 : EuclideanSpace ℝ (Fin 1)) := by
      rw [hBx, smul_zero, zero_sub]
      symm
      refine (hA.eq_resolvent_iff zero_lt_one).mpr ⟨(-1 : ℝ) • wStar,
        VariationalAnalysis.mem_convexNormalCone_iff.mpr ⟨rfl, fun y hy ↦ by
          rw [Set.mem_singleton_iff.mp hy, sub_self, inner_zero_right]⟩,
        ?_⟩
      ext i; fin_cases i; simp [wStar]
    rw [Function.mem_fixedPoints_iff, drOperator_eq_add_smul_sub, hAx, hBx, sub_self,
      smul_zero, add_zero]
  have hbx_ne : b xStar ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [b, xStar] at hcoord
  have hvy_eq : vy = !₂[(-1 : ℝ)] := by
    dsimp only [vy]
    rw [hxk_eq, hyk_eq]
    ext i; fin_cases i
    simp [w]
    norm_num
  have hTw_eq : Tw = !₂[(3 / 2 : ℝ)] := by
    dsimp only [Tw]
    rw [drOperator_eq_add_smul_sub]
    change w + (1 : ℝ) • (yk - xk) = !₂[(3 / 2 : ℝ)]
    rw [hxk_eq, hyk_eq]
    ext i; fin_cases i
    simp [w]
    norm_num
  have hnorm_sq_fin1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 = v 0 ^ 2 := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  have hinner_fin1 : ∀ u v : EuclideanSpace ℝ (Fin 1), ⟪u, v⟫_ℝ = v 0 * u 0 := fun u v ↦ by
    rw [PiLp.inner_apply]; simp
  have hlhs_val :
      propRsmPaperLHS 1 (1 / 2) b (xStar := xStar) (xk := xk) (yk := yk) (vy := vy) = 0 := by
    dsimp only [propRsmPaperLHS]
    rw [hinner_fin1, hinner_fin1, hinner_fin1, hnorm_sq_fin1, hnorm_sq_fin1, hnorm_sq_fin1]
    rw [hxk_eq, hyk_eq, hvy_eq]
    simp only [xStar, b, PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply,
      Matrix.cons_val_fin_one]
    norm_num
  have hrhs_val :
      propRsmPaperDisplayedRHS 1 1 (1 / 2) b
        (w := w) (xStar := xStar) (xk := xk) (yk := yk) (vy := vy) (Tw := Tw) = -20 := by
    dsimp only [propRsmPaperDisplayedRHS]
    rw [show min (1 / 2 : ℝ) 1 = 1 / 2 by norm_num]
    rw [hnorm_sq_fin1, hnorm_sq_fin1, hnorm_sq_fin1, hnorm_sq_fin1, hnorm_sq_fin1]
    rw [hxk_eq, hyk_eq, hvy_eq, hTw_eq]
    simp only [w, xStar, b, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨⟨hA, hB, ⟨wStar, hfix⟩⟩, hcocB, hrsm, ?_, hvy_mem, hbx_ne, hlhs_val, hrhs_val, ?_⟩
  · rw [hzer]; rfl
  · rw [hlhs_val, hrhs_val]; norm_num

/-- **Consistency check for Erratum 3 (`b xStar = 0`)**: on `EuclideanSpace ℝ (Fin 1)` at
`β = γ = lam = 1` and `μ_f = 1 / 2` (all denominators nonzero), whenever `b 0 = 0`,
`propRsmPaperLHS` equals `propRsmPaperDisplayedRHS` identically for all `xk, yk`. -/
theorem erratum3_prop_rsm_identity_eq_of_bxStar_zero
    {b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hb0 : b 0 = 0)
    (xk yk : EuclideanSpace ℝ (Fin 1)) :
    let w := xk + b xk
    let vy := (2 : ℝ) • xk - w - yk
    let Tw := w + (1 : ℝ) • (yk - xk)
    propRsmPaperLHS 1 (1 / 2) b (xStar := 0) (xk := xk) (yk := yk) (vy := vy) =
      propRsmPaperDisplayedRHS 1 1 (1 / 2) b
        (w := w) (xStar := 0) (xk := xk) (yk := yk) (vy := vy) (Tw := Tw) := by
  intro w vy Tw
  have hnorm_sq_fin1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 = v 0 ^ 2 := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  have hinner_fin1 : ∀ u v : EuclideanSpace ℝ (Fin 1), ⟪u, v⟫_ℝ = v 0 * u 0 := fun u v ↦ by
    rw [PiLp.inner_apply]; simp
  dsimp only [propRsmPaperLHS, propRsmPaperDisplayedRHS]
  rw [show min (1 / 2 : ℝ) 1 = 1 / 2 by norm_num]
  simp only [w, vy, Tw, hb0, hinner_fin1, hnorm_sq_fin1, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, sub_zero, zero_add]
  ring

/-- **Repaired Erratum 3 (unconditional restricted-strong-monotonicity error bound)**:
the proposition's error-bound conclusion holds unconditionally on `Set.univ` for arbitrary `B x⋆`
(including `B x⋆ ≠ 0`) via shifted `b x - b x⋆` terms in the exact three-square identity. -/
theorem repaired3_prop_rsm_holds_shifted {A B : H → Set H} [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {β : ℝ}
    (hcoc : IsSetCocoercive β B) (hβ : 0 < β) {γ lam μ_f : ℝ}
    (hfix : (Function.fixedPoints (drOperator A B γ lam)).Nonempty)
    (hrsm : IsRestrictedStronglyMonotone A B μ_f)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) (hγ : 0 < γ) (hγβ : γ ≤ β) :
    HasErrorBoundOn (drOperator A B γ lam) Set.univ
      ((γ + γ * min (μ_f * β) 1 + β) / (lam * γ * min (μ_f * β) 1)) :=
  hasErrorBoundOn_of_isRestrictedStronglyMonotone hA hB hcoc hβ hfix hrsm hlam hγ hγβ

end Erratum3

/-! ### Erratum 4: Cocoercivity Tightness Remark (source lines 359–367) -/

section Erratum4

private lemma isMaximalMonotone_skewRot {r : ℝ} :
    IsMaximalMonotone
      (ofFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ r • !₂[-x 1, x 0])) := by
  let S_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ r • !₂[-x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x ↦ by ext i; fin_cases i <;> simp <;> ring }
  let S_clm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    S_lin.toContinuousLinearMap
  have hS_skew : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪x, S_clm x⟫_ℝ := fun x ↦ by
    change 0 ≤ ⟪x, r • !₂[-x 1, x 0]⟫_ℝ
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    linarith
  exact isMaximalMonotone_ofFun_continuousLinearMap hS_skew

private lemma skewRot_resolvent_neg {r γ : ℝ} (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    let d : ℝ := 1 + (γ * r) ^ 2
    resolvent (ofFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ r • !₂[-x 1, x 0])) γ w =
      !₂[(w 0 + (γ * r) * w 1) / d, (-(γ * r) * w 0 + w 1) / d] := by
  intro d
  let y : EuclideanSpace ℝ (Fin 2) :=
    !₂[(w 0 + (γ * r) * w 1) / d, (-(γ * r) * w 0 + w 1) / d]
  have hd_pos : 0 < d := by positivity
  symm
  refine ((isMaximalMonotone_skewRot (r := r)).eq_resolvent_iff hγ).mpr
    ⟨r • !₂[-y 1, y 0], rfl, ?_⟩
  ext i
  fin_cases i
  · change y 0 + γ * (r * (-y 1)) = w 0
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hd_pos.ne']
    ring
  · change y 1 + γ * (r * y 0) = w 1
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hd_pos.ne']
    ring

private lemma skewRot_resolvent_pos {r γ : ℝ} (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    let d : ℝ := 1 + (γ * r) ^ 2
    resolvent (ofFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ r • !₂[x 1, -x 0])) γ w =
      !₂[(w 0 - (γ * r) * w 1) / d, ((γ * r) * w 0 + w 1) / d] := by
  intro d
  have heq : ofFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ r • !₂[x 1, -x 0]) =
      ofFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ (-r) • !₂[-x 1, x 0]) := by
    funext x; ext y
    simp only [mem_ofFun_iff]
    have hneg : r • (!₂[x 1, -x 0] : EuclideanSpace ℝ (Fin 2)) = (-r) • !₂[-x 1, x 0] := by
      ext i; fin_cases i <;> simp
    rw [hneg]
  rw [heq, skewRot_resolvent_neg hγ]
  ext i; fin_cases i <;> simp <;> ring

private lemma resolvent_zero_op {γ : ℝ} (w : EuclideanSpace ℝ (Fin 2)) :
    resolvent (ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) γ w = w := by
  have hex : ∃ x : EuclideanSpace ℝ (Fin 2),
      ∃ u ∈ ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x, x + γ • u = w :=
    ⟨w, 0, rfl, by simp⟩
  obtain ⟨u, hu, heq⟩ := resolvent_spec_of_exists hex
  rw [mem_ofFun_iff] at hu
  rwa [hu, Pi.zero_apply, smul_zero, add_zero] at heq

/-- **Counterexample to Erratum 4 (source lines 359–367)**: for `N = 2` and `w₁ = !₂[1, 0]` on
`EuclideanSpace ℝ (Fin 2)`, with `B_coc = 0` (`β`-cocoercive for all `β > 0`) and
`A_coc x = (1 / √(N - 1)) (-x₁, x₀)`:
1. At `γ = 1, lam = 1`, `drOperator A_coc B_coc 1 1 w₁ = !₂[1 / 2, -(1 / 2)]`, which differs
   from the planar normal-cone value `drOperator A_lower B_lower 1 1 w₁ = !₂[1 / 2, 1 / 2]`.
2. Without `1 / γ` scaling on `A_coc`, at `γ = 2, lam = 1`, `Assumption1 A_coc B_coc 2 1` holds,
   yet `‖T (w^2) - w^2‖ ^ 2 = 4 / 25 ≠ 1 / 4 = ((2 - 1) ^ (2 - 1) / 2 ^ 2) * ‖w₁ - 0‖ ^ 2`. -/
theorem erratum4_cocoercive_drOperator_ne :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
    let Q : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {(!₂[Real.sqrt (((2 : ℕ) - 1 : ℝ) / (2 : ℕ)),
        Real.sqrt (1 / ((2 : ℕ) : ℝ))] : EuclideanSpace ℝ (Fin 2))}
    let Alower := VariationalAnalysis.convexNormalCone (Q : Set (EuclideanSpace ℝ (Fin 2)))
    let Blower := VariationalAnalysis.convexNormalCone P
    let Acoc : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      ofFun (fun x ↦ (1 / Real.sqrt ((2 : ℝ) - 1)) • !₂[-x 1, x 0])
    let Bcoc : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun 0
    let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    Assumption1 Alower Blower 1 1 ∧
      Assumption1 Acoc Bcoc 1 1 ∧
      Assumption1 Acoc Bcoc 2 1 ∧
      (∀ β : ℝ, 0 < β → IsSetCocoercive β Bcoc) ∧
      drOperator Alower Blower 1 1 w₁ = !₂[1 / 2, 1 / 2] ∧
      drOperator Acoc Bcoc 1 1 w₁ = !₂[1 / 2, -(1 / 2)] ∧
      drOperator Alower Blower 1 1 w₁ ≠ drOperator Acoc Bcoc 1 1 w₁ ∧
      ‖drOperator Acoc Bcoc 2 1 (drsW Acoc Bcoc 2 1 w₁ 2) - drsW Acoc Bcoc 2 1 w₁ 2‖ ^ 2 =
        4 / 25 ∧
      ‖drOperator Acoc Bcoc 2 1 (drsW Acoc Bcoc 2 1 w₁ 2) - drsW Acoc Bcoc 2 1 w₁ 2‖ ^ 2 ≠
        ((2 - 1 : ℝ) ^ (2 - 1) / (2 : ℝ) ^ 2) * ‖w₁ - 0‖ ^ 2 := by
  intro P Q Alower Blower Acoc Bcoc w₁
  have hw₁_norm : ‖w₁‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [w₁]
  obtain ⟨hAssump_lower, _, hT_lower, _, _⟩ :=
    lower_bound_exact zero_lt_one (by omega : 2 ≤ 2) hw₁_norm
  have hTlower_val : drOperator Alower Blower 1 1 w₁ = !₂[1 / 2, 1 / 2] := by
    rw [hT_lower w₁]
    ext i; fin_cases i
    · simp only [w₁, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, mul_one]
      norm_num
    · simp only [w₁, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero]
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
  have hAcoc_max : IsMaximalMonotone Acoc :=
    isMaximalMonotone_skewRot (r := 1 / Real.sqrt ((2 : ℝ) - 1))
  have hBcoc_max : IsMaximalMonotone Bcoc := isMaximalMonotone_zero
  have hBcoc_coc : ∀ β : ℝ, 0 < β → IsSetCocoercive β Bcoc := fun β _ ↦ by
    rw [show Bcoc = ofFun 0 from rfl, isSetCocoercive_ofFun_iff, isCocoercive_iff]
    intro x y; simp
  have hAcoc_eq : ∀ {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin 2)),
      drOperator Acoc Bcoc γ 1 w =
        !₂[(w 0 + γ * w 1) / (1 + γ ^ 2), (-γ * w 0 + w 1) / (1 + γ ^ 2)] := fun hγ w ↦ by
    rw [drOperator_eq_add_smul_sub, resolvent_zero_op, two_smul, add_sub_cancel_right]
    dsimp only [Acoc]
    rw [skewRot_resolvent_neg hγ, one_smul, add_sub_cancel]
    have hsqrt : (1 : ℝ) / Real.sqrt ((2 : ℝ) - 1) = 1 := by norm_num
    rw [hsqrt, mul_one]
  have hfix1 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Function.fixedPoints (drOperator Acoc Bcoc 1 1) := by
    rw [Function.mem_fixedPoints_iff, hAcoc_eq zero_lt_one]
    ext i; fin_cases i <;> simp
  have hfix2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Function.fixedPoints (drOperator Acoc Bcoc 2 1) := by
    rw [Function.mem_fixedPoints_iff, hAcoc_eq (by norm_num : (0 : ℝ) < 2)]
    ext i; fin_cases i <;> simp
  have hTcoc1_val : drOperator Acoc Bcoc 1 1 w₁ = !₂[1 / 2, -(1 / 2)] := by
    rw [hAcoc_eq zero_lt_one]
    ext i; fin_cases i <;> simp [w₁] <;> norm_num
  have hne_op : drOperator Alower Blower 1 1 w₁ ≠ drOperator Acoc Bcoc 1 1 w₁ := by
    rw [hTlower_val, hTcoc1_val]
    intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    norm_num at hcoord
  have hw2 : drsW Acoc Bcoc 2 1 w₁ 2 = !₂[1 / 5, -(2 / 5)] := by
    rw [drsW_succ_eq_drOperator _ _ _ _ _ le_rfl, drsW_one,
      hAcoc_eq (by norm_num : (0 : ℝ) < 2)]
    ext i; fin_cases i <;> simp [w₁] <;> norm_num
  have hdiff : drOperator Acoc Bcoc 2 1 (drsW Acoc Bcoc 2 1 w₁ 2) - drsW Acoc Bcoc 2 1 w₁ 2 =
      !₂[-(8 / 25), 6 / 25] := by
    rw [hw2, hAcoc_eq (by norm_num : (0 : ℝ) < 2)]
    ext i; fin_cases i <;> simp <;> norm_num
  have hnorm_val :
      ‖drOperator Acoc Bcoc 2 1 (drsW Acoc Bcoc 2 1 w₁ 2) - drsW Acoc Bcoc 2 1 w₁ 2‖ ^ 2 =
        4 / 25 := by
    rw [hdiff, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num
  refine ⟨hAssump_lower, ⟨hAcoc_max, hBcoc_max, ⟨0, hfix1⟩⟩,
    ⟨hAcoc_max, hBcoc_max, ⟨0, hfix2⟩⟩, hBcoc_coc, hTlower_val, hTcoc1_val, hne_op, hnorm_val, ?_⟩
  rw [hnorm_val, sub_zero, hw₁_norm]
  norm_num

/-- **Repaired Erratum 4 (rescaled `1 / γ` cocoercive tightness for all `γ > 0`)**: scaling
`A x = (1 / (γ √(N - 1))) (-x₁, x₀)` with `B = ofFun 0` achieves the exact worst-case rate
`((N - 1)^(N - 1) / N^N) * ‖w₁ - 0‖^2` for all `γ > 0`, `N ≥ 2`, and unit `w₁`. -/
theorem repaired4_cocoercive_rescaled {γ : ℝ} (hγ : 0 < γ) {N : ℕ} (hN : 2 ≤ N)
    {w₁ : EuclideanSpace ℝ (Fin 2)} (hw₁ : ‖w₁‖ = 1) :
    let r : ℝ := 1 / (γ * Real.sqrt ((N : ℝ) - 1))
    let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      ofFun (fun x ↦ r • !₂[-x 1, x 0])
    let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun 0
    Assumption1 A B γ 1 ∧
      (∀ β : ℝ, 0 < β → IsSetCocoercive β B) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints (drOperator A B γ 1) ∧
      ‖drOperator A B γ 1 (drsW A B γ 1 w₁ N) - drsW A B γ 1 w₁ N‖ ^ 2 =
        ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w₁ - 0‖ ^ 2 :=
  let h := lower_bound_cocoercive hγ hN hw₁
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **Repaired Erratum 4 (exact operator match via `-A`)**: with `B = ofFun 0` and the opposite-sign
skew operator `A_neg x = (1 / (γ √(N - 1))) (x₁, -x₀)`, the Douglas–Rachford operator equals the
planar two-subspace operator `T_lower` identically for every `γ > 0`, `N ≥ 2`, and `w`. -/
theorem repaired4_cocoercive_opposite_drOperator_eq {γ : ℝ} (hγ : 0 < γ) {N : ℕ} (hN : 2 ≤ N) :
    let c : ℝ := Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
    let s : ℝ := Real.sqrt (1 / (N : ℝ))
    let u : EuclideanSpace ℝ (Fin 2) := !₂[c, s]
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
    let Q : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u}
    let Alower := VariationalAnalysis.convexNormalCone (Q : Set (EuclideanSpace ℝ (Fin 2)))
    let Blower := VariationalAnalysis.convexNormalCone P
    let r : ℝ := 1 / (γ * Real.sqrt ((N : ℝ) - 1))
    let Aneg : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      ofFun (fun x ↦ r • !₂[x 1, -x 0])
    let Bzero : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun 0
    ∀ w : EuclideanSpace ℝ (Fin 2),
      drOperator Aneg Bzero γ 1 w = drOperator Alower Blower γ 1 w := by
  intro c s u P Q Alower Blower r Aneg Bzero w
  have hw₁_norm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp
  obtain ⟨_, _, hT_lower, _, _⟩ := lower_bound_exact hγ hN hw₁_norm
  rw [hT_lower w]
  rw [drOperator_eq_add_smul_sub, resolvent_zero_op, two_smul, add_sub_cancel_right]
  dsimp only [Aneg]
  rw [skewRot_resolvent_pos hγ, one_smul, add_sub_cancel]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsq_N1 : 0 < Real.sqrt ((N : ℝ) - 1) := Real.sqrt_pos.mpr hN1_pos
  have hγr : γ * r = 1 / Real.sqrt ((N : ℝ) - 1) := by
    dsimp only [r]
    field_simp [hγ.ne', hsq_N1.ne']
  have hc2 : c ^ 2 = ((N : ℝ) - 1) / (N : ℝ) := Real.sq_sqrt (div_nonneg hN1_pos.le hN_pos.le)
  have hs2 : s ^ 2 = 1 / (N : ℝ) := Real.sq_sqrt (div_nonneg zero_le_one hN_pos.le)
  have hcs : c * s = Real.sqrt ((N : ℝ) - 1) / (N : ℝ) := by
    dsimp only [c, s]
    rw [← Real.sqrt_mul (div_nonneg hN1_pos.le hN_pos.le),
      show ((N : ℝ) - 1) / (N : ℝ) * (1 / (N : ℝ)) = ((N : ℝ) - 1) / (N : ℝ) ^ 2 by ring,
      Real.sqrt_div hN1_pos.le, Real.sqrt_sq hN_pos.le]
  have hd_eq : 1 + (γ * r) ^ 2 = (N : ℝ) / ((N : ℝ) - 1) := by
    rw [hγr, div_pow, one_pow, Real.sq_sqrt hN1_pos.le]
    field_simp [hN1_pos.ne']
    ring
  have hc2_eq : 1 / (1 + (γ * r) ^ 2) = c ^ 2 := by
    rw [hd_eq, hc2]; field_simp [hN_pos.ne', hN1_pos.ne']
  have hcs_eq : (γ * r) / (1 + (γ * r) ^ 2) = c * s := by
    rw [hd_eq, hγr, hcs]
    have hmul : Real.sqrt ((N : ℝ) - 1) ^ 2 = (N : ℝ) - 1 := Real.sq_sqrt hN1_pos.le
    calc (1 / Real.sqrt ((N : ℝ) - 1)) / ((N : ℝ) / ((N : ℝ) - 1))
        = ((N : ℝ) - 1) / ((N : ℝ) * Real.sqrt ((N : ℝ) - 1)) := by
          field_simp [hN_pos.ne', hN1_pos.ne', hsq_N1.ne']
      _ = Real.sqrt ((N : ℝ) - 1) ^ 2 / ((N : ℝ) * Real.sqrt ((N : ℝ) - 1)) := by rw [hmul]
      _ = Real.sqrt ((N : ℝ) - 1) / (N : ℝ) := by
          field_simp [hN_pos.ne', hsq_N1.ne']
  ext i
  fin_cases i
  · change (w 0 - (γ * r) * w 1) / (1 + (γ * r) ^ 2) = c ^ 2 * w 0 - c * s * w 1
    have hsplit : (w 0 - (γ * r) * w 1) / (1 + (γ * r) ^ 2) =
        (1 / (1 + (γ * r) ^ 2)) * w 0 - ((γ * r) / (1 + (γ * r) ^ 2)) * w 1 := by ring
    rw [hsplit]
    linear_combination w 0 * hc2_eq - w 1 * hcs_eq
  · change ((γ * r) * w 0 + w 1) / (1 + (γ * r) ^ 2) = c * s * w 0 + c ^ 2 * w 1
    have hsplit : ((γ * r) * w 0 + w 1) / (1 + (γ * r) ^ 2) =
        ((γ * r) / (1 + (γ * r) ^ 2)) * w 0 + (1 / (1 + (γ * r) ^ 2)) * w 1 := by ring
    rw [hsplit]
    linear_combination w 0 * hcs_eq + w 1 * hc2_eq

end Erratum4

end Papers.arxiv_2509_06676
