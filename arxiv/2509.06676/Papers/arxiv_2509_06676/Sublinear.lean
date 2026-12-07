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

/-!
# Sublinear Convergence Rate, Exact Lower Bounds, and Conjecture 1 (`arXiv:2509.06676`)

Formalization of the sublinear convergence analysis for Douglas–Rachford splitting from Section
3 of Hadi Abbaszadehpeivasti and Moslem Zamani,
*"On the convergence rate of the Douglas-Rachford splitting algorithm"* (`arXiv:2509.06676v2`,
2025-09-13):

- **Upper bound (`\label{thm:main_rate}`, `\eqref{T.C}`, `\eqref{OO}`)**: `main_rate` on
  `EuclideanSpace ℝ (Fin n)` for `(1/2)`-averaged Krasnosel'skii–Mann iteration (`1 ≤ N`), and
  `main_rate_drs` specializing to Algorithm 1 at `lam = 1` under `Assumption1 A B γ 1`.
- **Exact convex-feasibility tightness (`\label{thm_Lower}`, `\eqref{eq_b}`)**:
  `lower_bound_exact_all_init` on `EuclideanSpace ℝ (Fin 2)` for all `γ > 0`, `2 ≤ N`, arbitrary
  initial vector `w₁`, and every fixed point `wStar ∈ Fix T` using the normal cones of a coordinate
  line and a span at angle `arcsin (1 / √N)`, together with the unit-initialization specialization
  `lower_bound_exact`, the non-degenerate witness `lower_bound_exact_witness`, and the
  higher-dimensional lift `lower_bound_exact_fin` on `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`).
- **Cocoercive tightness**: `lower_bound_cocoercive_unit_gamma` (`γ = 1`) and
  `lower_bound_cocoercive` (general `γ > 0`) showing that `B = 0` (`β`-cocoercive for all `β > 0`)
  paired with a skew-linear maximally monotone operator `A` still attains the exact worst-case rate.
- **Conjecture and counterexample**: `Conjecture1`, `conjecture1_def`,
  `conjecture1_iff`, and its disproof `not_conjecture1` via a 1D quadratic subdifferential example.

## Main declarations

- `Papers.arxiv_2509_06676.main_rate`, `Papers.arxiv_2509_06676.main_rate_drs`
- `Papers.arxiv_2509_06676.lower_bound_exact_all_init`,
  `Papers.arxiv_2509_06676.lower_bound_exact`,
  `Papers.arxiv_2509_06676.lower_bound_exact_witness`,
  `Papers.arxiv_2509_06676.lower_bound_exact_fin`
- `Papers.arxiv_2509_06676.lower_bound_cocoercive_unit_gamma`,
  `Papers.arxiv_2509_06676.lower_bound_cocoercive`
- `Papers.arxiv_2509_06676.Conjecture1`, `Papers.arxiv_2509_06676.conjecture1_def`,
  `Papers.arxiv_2509_06676.conjecture1_iff`, `Papers.arxiv_2509_06676.not_conjecture1`

## Formalization Notes

None (the unproved conjecture `\label{Conjecture_1}` is formalized as `Conjecture1` and refuted by
`not_conjecture1`).
-/

public section

namespace Papers.arxiv_2509_06676

open Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ### Exact $O(1/N)$ Residual Rate for Nonexpansive KM and $\lambda = 1$ DRS -/

section MainRate

/-- Exact sublinear residual rate for `(1 / 2)`-averaged Krasnosel'skii–Mann iteration of a
nonexpansive operator `S` on `EuclideanSpace ℝ (Fin n)` admitting a fixed point `wStar`: for every
`N ≥ 1`,
`‖(1 / 2) • S (w N) - (1 / 2) • w N‖ ^ 2 ≤ ((N - 1) ^ (N - 1) / N ^ N) * ‖w 1 - wStar‖ ^ 2`.
-/
theorem main_rate {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hS : LipschitzWith 1 S) {wStar : EuclideanSpace ℝ (Fin n)} (hwStar : S wStar = wStar)
    {w : ℕ → EuclideanSpace ℝ (Fin n)}
    (hw : ∀ k : ℕ, 1 ≤ k → w (k + 1) = (1 / 2 : ℝ) • w k + (1 / 2 : ℝ) • S (w k))
    {N : ℕ} (hN : 1 ≤ N) :
    ‖(1 / 2 : ℝ) • S (w N) - (1 / 2 : ℝ) • w N‖ ^ 2 ≤
      ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w 1 - wStar‖ ^ 2 :=
  norm_half_sub_kmHalf_sq_le hS hwStar hw hN

/-- Specialization of the exact sublinear residual rate to Douglas–Rachford splitting at
`lam = 1` (`γ > 0`) on `EuclideanSpace ℝ (Fin n)` under `Assumption1 A B γ 1`: for every fixed
point `wStar` of `drOperator A B γ 1` and every `N ≥ 1`,
`‖drOperator A B γ 1 (drsW A B γ 1 w₁ N) - drsW A B γ 1 w₁ N‖ ^ 2 ≤
  ((N - 1) ^ (N - 1) / N ^ N) * ‖w₁ - wStar‖ ^ 2`. -/
theorem main_rate_drs {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ} (hA : Assumption1 A B γ 1) (hγ : 0 < γ)
    (w₁ : EuclideanSpace ℝ (Fin n)) {wStar : EuclideanSpace ℝ (Fin n)}
    (hwStar : wStar ∈ Function.fixedPoints (drOperator A B γ 1))
    {N : ℕ} (hN : 1 ≤ N) :
    ‖drOperator A B γ 1 (drsW A B γ 1 w₁ N) - drsW A B γ 1 w₁ N‖ ^ 2 ≤
      ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w₁ - wStar‖ ^ 2 := by
  simpa [drsW_one] using norm_drOperator_one_sub_sq_le hA.isMaximalMonotone_left
    hA.isMaximalMonotone_right hγ hwStar (fun _ hk ↦ drsW_succ_eq_drOperator A B γ 1 w₁ hk) hN

end MainRate

/-! ### Exact Lower Bound via Two-Line Convex Feasibility and Skew-Linear Tightness -/

section LowerBounds

private lemma norm_sq_iterate_of_contractive_step {H : Type*} [NormedAddCommGroup H]
    {T : H → H} {N : ℕ} (hN : 1 ≤ N)
    (hstep : ∀ w : H, ‖T w‖ ^ 2 = (((N : ℝ) - 1) / (N : ℝ)) * ‖w‖ ^ 2)
    (hres : ∀ w : H, ‖T w - w‖ ^ 2 = (1 / (N : ℝ)) * ‖w‖ ^ 2)
    {w : ℕ → H} (hw : ∀ k : ℕ, 1 ≤ k → w (k + 1) = T (w k)) :
    ‖T (w N) - w N‖ ^ 2 = ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w 1 - 0‖ ^ 2 := by
  have hpow : ∀ m : ℕ, ‖w (m + 1)‖ ^ 2 = (((N : ℝ) - 1) / (N : ℝ)) ^ m * ‖w 1‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hw (m + 1) (by omega), hstep, ih, pow_succ']
      ring
  have hN_sub : (N - 1) + 1 = N := Nat.sub_add_cancel hN
  have hwN := hpow (N - 1)
  rw [hN_sub] at hwN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_N : (N : ℝ) ^ N = (N : ℝ) ^ (N - 1) * (N : ℝ) := by
    rw [← pow_succ, hN_sub]
  rw [hres (w N), hwN, sub_zero, div_pow, hpow_N]
  field_simp [hN_ne]

private lemma nearestPointProj_span_unit {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (z : EuclideanSpace ℝ (Fin n)) :
    Metric.nearestPointProj (Submodule.span ℝ {u} : Set (EuclideanSpace ℝ (Fin n))) z =
      ⟪z, u⟫_ℝ • u := by
  let Q : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {u}
  have hQ_ne : (Q : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨0, Q.zero_mem⟩
  have hQ_closed : IsClosed (Q : Set (EuclideanSpace ℝ (Fin n))) :=
    Q.isClosed_of_finiteDimensional
  have hunp : z ∈ Metric.unpSet (Q : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hQ_ne hQ_closed Q.convex]
    trivial
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp <|
    (Metric.mem_metricProjSet_iff_inner_le_zero Q.convex).2
      ⟨Q.smul_mem _ (Submodule.subset_span (Set.mem_singleton u)), fun y hy ↦ ?_⟩).symm
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [← sub_smul, inner_smul_right, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self, mul_zero]

private lemma nearestPointProj_coord_zero {n : ℕ} (j : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    Metric.nearestPointProj {x : EuclideanSpace ℝ (Fin n) | x j = 0} z =
      WithLp.toLp 2 (fun i ↦ if i = j then 0 else z i) := by
  let P : Set (EuclideanSpace ℝ (Fin n)) := {x | x j = 0}
  have hP_ne : P.Nonempty := ⟨0, rfl⟩
  have hP_closed : IsClosed P :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j) continuous_const
  have hP_conv : Convex ℝ P := fun x hx y hy a b _ _ _ ↦ by
    simp only [P, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]
    ring
  have hunp : z ∈ Metric.unpSet P := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hP_ne hP_closed hP_conv]
    trivial
  let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = j then 0 else z i)
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp <|
    (Metric.mem_metricProjSet_iff_inner_le_zero hP_conv).2 ⟨by simp [P], fun y hy ↦ ?_⟩).symm
  rw [PiLp.inner_apply]
  have hyj : y j = 0 := hy
  have hzero : ∀ i : Fin n,
      (y - p) i * (z - p) i = 0 := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      simp [p, hyj]
    · simp [p, hij]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_zero (fun i _ ↦ hzero i)]

private lemma lower_bound_exact_cs_identities {N : ℕ} (hN : 2 ≤ N) :
    let c : ℝ := Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
    let s : ℝ := Real.sqrt (1 / (N : ℝ))
    0 ≤ ((N : ℝ) - 1) / (N : ℝ) ∧ 0 ≤ 1 / (N : ℝ) ∧
      c ^ 2 = ((N : ℝ) - 1) / (N : ℝ) ∧ s ^ 2 = 1 / (N : ℝ) ∧ c ^ 2 + s ^ 2 = 1 := by
  intro c s
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_nn : 0 ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hc_arg : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := div_nonneg hN1_nn hN_pos.le
  have hs_arg : 0 ≤ 1 / (N : ℝ) := div_nonneg zero_le_one hN_pos.le
  have hc2 : c ^ 2 = ((N : ℝ) - 1) / (N : ℝ) := Real.sq_sqrt hc_arg
  have hs2 : s ^ 2 = 1 / (N : ℝ) := Real.sq_sqrt hs_arg
  have hsum : c ^ 2 + s ^ 2 = 1 := by
    rw [hc2, hs2]
    field_simp [hN_pos.ne']
    ring
  exact ⟨hc_arg, hs_arg, hc2, hs2, hsum⟩

private abbrev lowerBoundP : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 = 0}

private noncomputable abbrev lowerBoundQ (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ
    {(!₂[Real.sqrt (((N : ℝ) - 1) / (N : ℝ)),
      Real.sqrt (1 / (N : ℝ))] : EuclideanSpace ℝ (Fin 2))}

private lemma normalCone_line_drOperator_eq {γ : ℝ} (hγ : 0 < γ) {N : ℕ} (hN : 2 ≤ N) :
    let c : ℝ := Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
    let s : ℝ := Real.sqrt (1 / (N : ℝ))
    let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      VariationalAnalysis.convexNormalCone (lowerBoundQ N : Set (EuclideanSpace ℝ (Fin 2)))
    let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      VariationalAnalysis.convexNormalCone lowerBoundP
    IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
      ∀ w : EuclideanSpace ℝ (Fin 2),
        drOperator A B γ 1 w = !₂[c ^ 2 * w 0 - c * s * w 1, c * s * w 0 + c ^ 2 * w 1] := by
  intro c s A B
  let u : EuclideanSpace ℝ (Fin 2) := !₂[c, s]
  obtain ⟨_, _, hc2, hs2, hcs⟩ := lower_bound_exact_cs_identities hN
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs, u]
      exact hcs
    nlinarith [norm_nonneg u]
  have hP_ne : lowerBoundP.Nonempty := ⟨0, rfl⟩
  have hP_closed : IsClosed lowerBoundP :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const
  have hP_conv : Convex ℝ lowerBoundP := fun x hx y hy a b _ _ _ ↦ by
    simp only [lowerBoundP, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    rw [hx, hy]
    ring
  have hQ_ne : (lowerBoundQ N : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, (lowerBoundQ N).zero_mem⟩
  have hQ_closed : IsClosed (lowerBoundQ N : Set (EuclideanSpace ℝ (Fin 2))) :=
    (lowerBoundQ N).isClosed_of_finiteDimensional
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone hQ_ne hQ_closed (lowerBoundQ N).convex
  have hB : IsMaximalMonotone B :=
    isMaximalMonotone_convexNormalCone hP_ne hP_closed hP_conv
  refine ⟨hA, hB, fun w ↦ ?_⟩
  have hresB : ∀ y : EuclideanSpace ℝ (Fin 2), resolvent B γ y = !₂[y 0, 0] := fun y ↦ by
    rw [show B = VariationalAnalysis.convexNormalCone lowerBoundP from rfl,
      resolvent_convexNormalCone_eq_nearestPointProj hP_ne hP_closed hP_conv hγ y,
      lowerBoundP, nearestPointProj_coord_zero]
    ext i
    fin_cases i <;> simp
  have hresA : ∀ y : EuclideanSpace ℝ (Fin 2),
      resolvent A γ y = (c * y 0 + s * y 1) • !₂[c, s] := fun y ↦ by
    rw [show A = VariationalAnalysis.convexNormalCone (lowerBoundQ N : Set _) from rfl,
      resolvent_convexNormalCone_eq_nearestPointProj hQ_ne hQ_closed (lowerBoundQ N).convex hγ y]
    change Metric.nearestPointProj (Submodule.span ℝ {u} : Set (EuclideanSpace ℝ (Fin 2))) y = _
    rw [nearestPointProj_span_unit hu_norm y]
    congr 1
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [u]
  rw [drOperator_eq_add_smul_sub, hresB w]
  have href : (2 : ℝ) • (!₂[w 0, 0] : EuclideanSpace ℝ (Fin 2)) - w = !₂[w 0, -w 1] := by
    ext i
    fin_cases i <;> simp; ring
  rw [href, hresA !₂[w 0, -w 1]]
  ext i
  fin_cases i
  · simp
    ring
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_neg, one_smul, Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, sub_zero]
    rw [show c ^ 2 = 1 - s ^ 2 by linarith]
    ring

/-- **Sharpness of the `O(1 / N)` Douglas–Rachford residual rate on `EuclideanSpace ℝ (Fin 2)` for
all initial points**: for any `γ > 0` and `N ≥ 2`, the normal cones of the coordinate line
`P = {x | x 1 = 0}` and the line `Q = span {!(√((N-1)/N), √(1/N))}` satisfy `Assumption1`, have
unique fixed point `0` (`Fix T = {0}`), realize the exact coordinate rotation-contraction
`T(w₀, w₁) = (c^2 w₀ - c s w₁, c s w₀ + c^2 w₁)`, and attain exact equality
`‖T (w^N) - w^N‖^2 = ((N - 1)^(N - 1) / N^N) * ‖w₁ - wStar‖^2` for every initial point
`w₁ : EuclideanSpace ℝ (Fin 2)` and every `wStar ∈ Fix T`. -/
theorem lower_bound_exact_all_init {γ : ℝ} (hγ : 0 < γ) {N : ℕ} (hN : 2 ≤ N) :
    let c : ℝ := Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
    let s : ℝ := Real.sqrt (1 / (N : ℝ))
    let u : EuclideanSpace ℝ (Fin 2) := !₂[c, s]
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
    let Q : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u}
    let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      VariationalAnalysis.convexNormalCone (Q : Set (EuclideanSpace ℝ (Fin 2)))
    let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      VariationalAnalysis.convexNormalCone P
    Assumption1 A B γ 1 ∧
      Function.fixedPoints (drOperator A B γ 1) = {0} ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        drOperator A B γ 1 w =
          !₂[c ^ 2 * w 0 - c * s * w 1, c * s * w 0 + c ^ 2 * w 1]) ∧
      (∀ (w₁ : EuclideanSpace ℝ (Fin 2)) {wStar : EuclideanSpace ℝ (Fin 2)},
        wStar ∈ Function.fixedPoints (drOperator A B γ 1) →
          ‖drOperator A B γ 1 (drsW A B γ 1 w₁ N) - drsW A B γ 1 w₁ N‖ ^ 2 =
            ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w₁ - wStar‖ ^ 2) := by
  intro c s u P Q A B
  obtain ⟨hA, hB, hT⟩ := normalCone_line_drOperator_eq hγ hN
  obtain ⟨_, _, hc2, hs2, hcs⟩ := lower_bound_exact_cs_identities hN
  have hstep : ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖drOperator A B γ 1 w‖ ^ 2 = (((N : ℝ) - 1) / (N : ℝ)) * ‖w‖ ^ 2 := fun w ↦ by
    rw [hT w, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    calc
      (c ^ 2 * w 0 - c * s * w 1) ^ 2 + (c * s * w 0 + c ^ 2 * w 1) ^ 2
          = c ^ 2 * (c ^ 2 + s ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
      _ = (((N : ℝ) - 1) / (N : ℝ)) * (w 0 ^ 2 + w 1 ^ 2) := by rw [hcs, hc2, mul_one]
  have hres : ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖drOperator A B γ 1 w - w‖ ^ 2 = (1 / (N : ℝ)) * ‖w‖ ^ 2 := fun w ↦ by
    rw [hT w, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hdiff0 : c ^ 2 * w 0 - c * s * w 1 - w 0 = -(s ^ 2 * w 0 + c * s * w 1) := by
      have h1 : c ^ 2 - 1 = -s ^ 2 := by linarith
      calc
        c ^ 2 * w 0 - c * s * w 1 - w 0 = (c ^ 2 - 1) * w 0 - c * s * w 1 := by ring
        _ = -(s ^ 2 * w 0 + c * s * w 1) := by rw [h1]; ring
    have hdiff1 : c * s * w 0 + c ^ 2 * w 1 - w 1 = c * s * w 0 - s ^ 2 * w 1 := by
      have h1 : c ^ 2 - 1 = -s ^ 2 := by linarith
      calc
        c * s * w 0 + c ^ 2 * w 1 - w 1 = c * s * w 0 + (c ^ 2 - 1) * w 1 := by ring
        _ = c * s * w 0 - s ^ 2 * w 1 := by rw [h1]; ring
    rw [hdiff0, hdiff1]
    calc
      (-(s ^ 2 * w 0 + c * s * w 1)) ^ 2 + (c * s * w 0 - s ^ 2 * w 1) ^ 2
          = s ^ 2 * (c ^ 2 + s ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
      _ = (1 / (N : ℝ)) * (w 0 ^ 2 + w 1 ^ 2) := by rw [hcs, hs2, mul_one]
  have hfix : Function.fixedPoints (drOperator A B γ 1) = {0} := by
    ext w
    rw [Function.mem_fixedPoints_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      have h0 : ‖drOperator A B γ 1 w - w‖ ^ 2 = 0 := by rw [hw, sub_self, norm_zero, sq, mul_zero]
      rw [hres w] at h0
      have hN_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
      have hnorm0 : ‖w‖ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hN_pos.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    · rintro rfl
      rw [hT 0]
      ext i
      fin_cases i <;> simp
  have hfix0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints (drOperator A B γ 1) := by
    rw [hfix, Set.mem_singleton_iff]
  refine ⟨⟨hA, hB, ⟨0, hfix0⟩⟩, hfix, hT, fun w₁ wStar hwStar ↦ ?_⟩
  rw [hfix, Set.mem_singleton_iff] at hwStar
  subst hwStar
  have heq := norm_sq_iterate_of_contractive_step (by omega : 1 ≤ N) hstep hres
    (fun k hk ↦ drsW_succ_eq_drOperator A B γ 1 w₁ hk)
  simpa [drsW_one] using heq

/-- **Sharpness of the `O(1 / N)` Douglas–Rachford residual rate on `EuclideanSpace ℝ (Fin 2)`**:
for any `γ > 0`, `N ≥ 2`, and unit vector `w₁` (`‖w₁‖ = 1`), the normal cones of the coordinate
line `P = {x | x 1 = 0}` and the line `Q = span {!(√((N-1)/N), √(1/N))}` satisfy `Assumption1`,
admit `0` as a fixed point, realize the exact coordinate rotation-contraction
`T(w₀, w₁) = (c^2 w₀ - c s w₁, c s w₀ + c^2 w₁)`, and attain exact equality
`‖T (w^N) - w^N‖^2 = ((N - 1)^(N - 1) / N^N) * ‖w₁ - 0‖^2`. -/
theorem lower_bound_exact {γ : ℝ} (hγ : 0 < γ) {N : ℕ} (hN : 2 ≤ N)
    {w₁ : EuclideanSpace ℝ (Fin 2)} (hw₁ : ‖w₁‖ = 1) :
    let c : ℝ := Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
    let s : ℝ := Real.sqrt (1 / (N : ℝ))
    let u : EuclideanSpace ℝ (Fin 2) := !₂[c, s]
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
    let Q : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u}
    let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      VariationalAnalysis.convexNormalCone (Q : Set (EuclideanSpace ℝ (Fin 2)))
    let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      VariationalAnalysis.convexNormalCone P
    Assumption1 A B γ 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints (drOperator A B γ 1) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        drOperator A B γ 1 w =
          !₂[c ^ 2 * w 0 - c * s * w 1, c * s * w 0 + c ^ 2 * w 1]) ∧
      ‖drOperator A B γ 1 (drsW A B γ 1 w₁ N) - drsW A B γ 1 w₁ N‖ ^ 2 =
        ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w₁ - 0‖ ^ 2 ∧
      ‖drOperator A B γ 1 (drsW A B γ 1 w₁ N) - drsW A B γ 1 w₁ N‖ ^ 2 =
        (N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N := by
  intro c s u P Q A B
  obtain ⟨hA1, hfix, hT, heq⟩ := lower_bound_exact_all_init hγ hN
  have hfix0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints (drOperator A B γ 1) := by
    rw [hfix, Set.mem_singleton_iff]
  have heq0 := heq w₁ hfix0
  exact ⟨hA1, hfix0, hT, heq0, by rw [heq0, sub_zero, hw₁, one_pow, mul_one]⟩

/-- Non-degenerate existential witness of the exact `O(1 / N)` Douglas–Rachford lower bound on
`EuclideanSpace ℝ (Fin 2)` (`γ > 0`, `2 ≤ N`) with `w₁ ≠ wStar` and `w₁ ∉ Fix T`. -/
theorem lower_bound_exact_witness {γ : ℝ} (hγ : 0 < γ) {N : ℕ} (hN : 2 ≤ N) :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (w₁ wStar : EuclideanSpace ℝ (Fin 2)),
      Assumption1 A B γ 1 ∧
        wStar ∈ Function.fixedPoints (drOperator A B γ 1) ∧
        w₁ ≠ wStar ∧
        w₁ ∉ Function.fixedPoints (drOperator A B γ 1) ∧
        ‖drOperator A B γ 1 (drsW A B γ 1 w₁ N) - drsW A B γ 1 w₁ N‖ ^ 2 =
          ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w₁ - wStar‖ ^ 2 := by
  let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hw₁_norm : ‖w₁‖ = 1 := by
    have hsq : ‖w₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [w₁]
    nlinarith [norm_nonneg w₁]
  obtain ⟨hA1, hfix0, hT, heq, _⟩ := lower_bound_exact hγ hN hw₁_norm
  have hw₁_ne : w₁ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw₁_norm
    norm_num at hw₁_norm
  refine ⟨_, _, w₁, 0, hA1, hfix0, hw₁_ne, ?_, heq⟩
  intro hmem
  rw [Function.mem_fixedPoints_iff, hT w₁] at hmem
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hmem
  have hc_pos : 0 < Real.sqrt (((N : ℝ) - 1) / (N : ℝ)) := Real.sqrt_pos.mpr (by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_pos (by linarith) (by positivity))
  have hs_pos : 0 < Real.sqrt (1 / (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  simp only [w₁, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, mul_zero, add_zero] at hcoord
  exact (mul_pos hc_pos hs_pos).ne' hcoord

/-- Exact `O(1 / N)` Douglas–Rachford lower bound in every dimension `n ≥ 2` on
`EuclideanSpace ℝ (Fin n)` (`γ > 0`, `2 ≤ N`) obtained by isometric embedding of the planar
two-subspace normal-cone construction into coordinates `0` and `1`. -/
theorem lower_bound_exact_fin {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : 0 < γ) {N : ℕ} (hN : 2 ≤ N) :
    ∃ (A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
      (w₁ wStar : EuclideanSpace ℝ (Fin n)),
      Assumption1 A B γ 1 ∧
        wStar ∈ Function.fixedPoints (drOperator A B γ 1) ∧
        w₁ ≠ wStar ∧
        w₁ ∉ Function.fixedPoints (drOperator A B γ 1) ∧
        ‖drOperator A B γ 1 (drsW A B γ 1 w₁ N) - drsW A B γ 1 w₁ N‖ ^ 2 =
          ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w₁ - wStar‖ ^ 2 := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [j₀, j₁] at hv
  let embed : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ WithLp.toLp 2 (fun i ↦ if i = j₀ then v 0 else if i = j₁ then v 1 else 0)
  have hembed_j0 : ∀ v, embed v j₀ = v 0 := fun v ↦ by simp [embed]
  have hembed_j1 : ∀ v, embed v j₁ = v 1 := fun v ↦ by simp [embed, hj₀₁.symm]
  have hembed_add : ∀ v w, embed (v + w) = embed v + embed w := fun v w ↦ by
    ext i
    by_cases h0 : i = j₀ <;> by_cases h1 : i = j₁ <;> simp [embed, h0, h1, hj₀₁.symm]
  have hembed_sub : ∀ v w, embed (v - w) = embed v - embed w := fun v w ↦ by
    ext i
    by_cases h0 : i = j₀ <;> by_cases h1 : i = j₁ <;> simp [embed, h0, h1, hj₀₁.symm]
  have hembed_smul : ∀ (a : ℝ) v, embed (a • v) = a • embed v := fun a v ↦ by
    ext i
    by_cases h0 : i = j₀ <;> by_cases h1 : i = j₁ <;> simp [embed, h0, h1, hj₀₁.symm]
  have hembed_inner : ∀ v w, ⟪embed v, embed w⟫_ℝ = ⟪v, w⟫_ℝ := fun v w ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    have hterm : ∀ i : Fin n,
        embed w i * embed v i =
          (if i = j₀ then w 0 * v 0 else 0) + (if i = j₁ then w 1 * v 1 else 0) := fun i ↦ by
      by_cases h0 : i = j₀
      · subst h0
        simp [hembed_j0, hj₀₁]
      · by_cases h1 : i = j₁
        · subst h1
          simp [hembed_j1, hj₀₁.symm]
        · simp [embed, h0, h1]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  have hembed_norm : ∀ v, ‖embed v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖embed v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hembed_inner, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (embed v), norm_nonneg v]
  let c : ℝ := Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
  let s : ℝ := Real.sqrt (1 / (N : ℝ))
  let u₂ : EuclideanSpace ℝ (Fin 2) := !₂[c, s]
  let P₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
  let Q₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u₂}
  let A₂ := VariationalAnalysis.convexNormalCone (Q₂ : Set (EuclideanSpace ℝ (Fin 2)))
  let B₂ := VariationalAnalysis.convexNormalCone P₂
  let uₙ : EuclideanSpace ℝ (Fin n) := embed u₂
  let Pₙ : Set (EuclideanSpace ℝ (Fin n)) := {x | x j₁ = 0}
  let Qₙ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {uₙ}
  let Aₙ := VariationalAnalysis.convexNormalCone (Qₙ : Set (EuclideanSpace ℝ (Fin n)))
  let Bₙ := VariationalAnalysis.convexNormalCone Pₙ
  obtain ⟨_, _, _, _, hcs⟩ := lower_bound_exact_cs_identities hN
  have hu₂_norm : ‖u₂‖ = 1 := by
    have hsq : ‖u₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs, u₂]
      exact hcs
    nlinarith [norm_nonneg u₂]
  have huₙ_norm : ‖uₙ‖ = 1 := (hembed_norm u₂).trans hu₂_norm
  have hP₂_ne : P₂.Nonempty := ⟨0, rfl⟩
  have hP₂_closed : IsClosed P₂ :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const
  have hP₂_conv : Convex ℝ P₂ := fun x hx y hy a b _ _ _ ↦ by
    simp only [P₂, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]
    ring
  have hQ₂_ne : (Q₂ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, Q₂.zero_mem⟩
  have hQ₂_closed : IsClosed (Q₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    Q₂.isClosed_of_finiteDimensional
  have hPₙ_ne : Pₙ.Nonempty := ⟨0, rfl⟩
  have hPₙ_closed : IsClosed Pₙ :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j₁) continuous_const
  have hPₙ_conv : Convex ℝ Pₙ := fun x hx y hy a b _ _ _ ↦ by
    simp only [Pₙ, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]
    ring
  have hQₙ_ne : (Qₙ : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨0, Qₙ.zero_mem⟩
  have hQₙ_closed : IsClosed (Qₙ : Set (EuclideanSpace ℝ (Fin n))) :=
    Qₙ.isClosed_of_finiteDimensional
  have hAₙ : IsMaximalMonotone Aₙ := isMaximalMonotone_convexNormalCone hQₙ_ne hQₙ_closed Qₙ.convex
  have hBₙ : IsMaximalMonotone Bₙ := isMaximalMonotone_convexNormalCone hPₙ_ne hPₙ_closed hPₙ_conv
  have hresB_comm : ∀ v, resolvent Bₙ γ (embed v) = embed (resolvent B₂ γ v) := fun v ↦ by
    rw [show Bₙ = VariationalAnalysis.convexNormalCone Pₙ from rfl,
      show B₂ = VariationalAnalysis.convexNormalCone P₂ from rfl,
      resolvent_convexNormalCone_eq_nearestPointProj hPₙ_ne hPₙ_closed hPₙ_conv hγ (embed v),
      resolvent_convexNormalCone_eq_nearestPointProj hP₂_ne hP₂_closed hP₂_conv hγ v,
      nearestPointProj_coord_zero j₁ (embed v), nearestPointProj_coord_zero 1 v]
    ext i
    by_cases h0 : i = j₀
    · subst h0
      simp [embed, hj₀₁]
    · by_cases h1 : i = j₁
      · subst h1
        simp [embed, hj₀₁.symm]
      · simp [embed, h0, h1]
  have hresA_comm : ∀ v, resolvent Aₙ γ (embed v) = embed (resolvent A₂ γ v) := fun v ↦ by
    rw [show Aₙ = VariationalAnalysis.convexNormalCone (Qₙ : Set _) from rfl,
      show A₂ = VariationalAnalysis.convexNormalCone (Q₂ : Set _) from rfl,
      resolvent_convexNormalCone_eq_nearestPointProj hQₙ_ne hQₙ_closed Qₙ.convex hγ (embed v),
      resolvent_convexNormalCone_eq_nearestPointProj hQ₂_ne hQ₂_closed Q₂.convex hγ v,
      nearestPointProj_span_unit huₙ_norm (embed v), nearestPointProj_span_unit hu₂_norm v,
      hembed_smul, hembed_inner]
  have hT_comm : ∀ v, drOperator Aₙ Bₙ γ 1 (embed v) = embed (drOperator A₂ B₂ γ 1 v) :=
    fun v ↦ by
      rw [drOperator_eq_add_smul_sub, drOperator_eq_add_smul_sub, hresB_comm v,
        ← hembed_smul (2 : ℝ), ← hembed_sub, hresA_comm, ← hembed_sub, ← hembed_smul, ← hembed_add]
  let w₁₂ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hw₁₂_norm : ‖w₁₂‖ = 1 := by
    have hsq : ‖w₁₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [w₁₂]
    nlinarith [norm_nonneg w₁₂]
  have hW_comm : ∀ m : ℕ,
      drsW Aₙ Bₙ γ 1 (embed w₁₂) (m + 1) = embed (drsW A₂ B₂ γ 1 w₁₂ (m + 1)) := fun m ↦ by
    induction m with
    | zero => simp [drsW_one]
    | succ m ih =>
      rw [drsW_succ_eq_drOperator Aₙ Bₙ γ 1 (embed w₁₂) (by omega), ih, hT_comm,
        ← drsW_succ_eq_drOperator A₂ B₂ γ 1 w₁₂ (by omega)]
  obtain ⟨_, _, hT₂, heq₂, _⟩ := lower_bound_exact hγ hN hw₁₂_norm
  have hfix0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Function.fixedPoints (drOperator Aₙ Bₙ γ 1) := by
    have hem0 : embed 0 = (0 : EuclideanSpace ℝ (Fin n)) := by
      ext i
      by_cases h0 : i = j₀ <;> by_cases h1 : i = j₁ <;> simp [embed, h0, h1]
    rw [Function.mem_fixedPoints_iff, ← hem0, hT_comm 0, hT₂ 0]
    ext i
    by_cases h0 : i = j₀ <;> by_cases h1 : i = j₁ <;> simp [embed, h0, h1]
  have hw₁_ne : embed w₁₂ ≠ 0 := by
    intro h0
    have h1 := congrArg norm h0
    rw [hembed_norm, hw₁₂_norm, norm_zero] at h1
    norm_num at h1
  have hw₁_nfix : embed w₁₂ ∉ Function.fixedPoints (drOperator Aₙ Bₙ γ 1) := by
    intro hmem
    rw [Function.mem_fixedPoints_iff, hT_comm w₁₂, hT₂ w₁₂] at hmem
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j₁) hmem
    rw [hembed_j1, hembed_j1] at hcoord
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact div_pos (by linarith) (by positivity))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    simp only [w₁₂, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, mul_zero, add_zero]
      at hcoord
    exact (mul_pos hc_pos hs_pos).ne' hcoord
  refine ⟨Aₙ, Bₙ, embed w₁₂, 0, ⟨hAₙ, hBₙ, ⟨0, hfix0⟩⟩, hfix0, hw₁_ne, hw₁_nfix, ?_⟩
  have hWN : drsW Aₙ Bₙ γ 1 (embed w₁₂) N = embed (drsW A₂ B₂ γ 1 w₁₂ N) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ N)] using hW_comm (N - 1)
  rw [hWN, hT_comm, ← hembed_sub, hembed_norm, sub_zero, hembed_norm]
  simpa only [sub_zero] using heq₂

/-- **Tightness of `O(1 / N)` under cocoercivity (`γ > 0`)**: setting
`A (x₀, x₁) = (1 / (γ √(N - 1))) (-x₁, x₀)` and `B = ofFun 0` gives maximally monotone operators
with `B` `β`-cocoercive for every `β > 0`, `0 ∈ Fix T`, and exact equality
`‖T (w^N) - w^N‖^2 = ((N - 1)^(N - 1) / N^N) * ‖w₁ - 0‖^2` for every unit vector `w₁`. -/
theorem lower_bound_cocoercive {γ : ℝ} (hγ : 0 < γ) {N : ℕ} (hN : 2 ≤ N)
    {w₁ : EuclideanSpace ℝ (Fin 2)} (hw₁ : ‖w₁‖ = 1) :
    let r : ℝ := 1 / (γ * Real.sqrt ((N : ℝ) - 1))
    let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      ofFun (fun x ↦ r • !₂[-x 1, x 0])
    let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun 0
    Assumption1 A B γ 1 ∧
      (∀ β : ℝ, 0 < β → IsSetCocoercive β B) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints (drOperator A B γ 1) ∧
      ‖drOperator A B γ 1 (drsW A B γ 1 w₁ N) - drsW A B γ 1 w₁ N‖ ^ 2 =
        ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w₁ - 0‖ ^ 2 ∧
      ‖drOperator A B γ 1 (drsW A B γ 1 w₁ N) - drsW A B γ 1 w₁ N‖ ^ 2 =
        (N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N := by
  intro r A B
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
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_ofFun_continuousLinearMap hS_skew
  have hB : IsMaximalMonotone B := isMaximalMonotone_zero
  have hB_coc : ∀ β : ℝ, 0 < β → IsSetCocoercive β B := fun β _ ↦ by
    rw [show B = ofFun 0 from rfl, isSetCocoercive_ofFun_iff, isCocoercive_iff]
    intro x y
    simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsq_N1 : 0 < Real.sqrt ((N : ℝ) - 1) := Real.sqrt_pos.mpr hN1_pos
  obtain ⟨_, _, hc2, hs2, hcs⟩ := lower_bound_exact_cs_identities hN
  let c : ℝ := Real.sqrt (((N : ℝ) - 1) / (N : ℝ))
  let s : ℝ := Real.sqrt (1 / (N : ℝ))
  have hc_eq : c = Real.sqrt ((N : ℝ) - 1) * s := by
    dsimp only [c, s]
    rw [show ((N : ℝ) - 1) / (N : ℝ) = ((N : ℝ) - 1) * (1 / (N : ℝ)) by ring,
      Real.sqrt_mul hN1_pos.le]
  have hcs_inv : c * s * (Real.sqrt ((N : ℝ) - 1))⁻¹ = s ^ 2 := by
    rw [hc_eq]
    field_simp [hsq_N1.ne']
  have hc2_inv : c ^ 2 * (Real.sqrt ((N : ℝ) - 1))⁻¹ = c * s := by
    rw [hc_eq]
    field_simp [hsq_N1.ne']
  have hresB : ∀ w : EuclideanSpace ℝ (Fin 2), resolvent B γ w = w := fun w ↦ by
    symm
    exact (hB.eq_resolvent_iff hγ).mpr ⟨0, rfl, by simp⟩
  have hresA : ∀ w : EuclideanSpace ℝ (Fin 2),
      resolvent A γ w = !₂[c ^ 2 * w 0 + c * s * w 1, -(c * s * w 0) + c ^ 2 * w 1] := fun w ↦ by
    symm
    refine (hA.eq_resolvent_iff hγ).mpr ⟨r • !₂[-((-(c * s * w 0) + c ^ 2 * w 1)),
      c ^ 2 * w 0 + c * s * w 1], rfl, ?_⟩
    have hγr : γ * r = 1 / Real.sqrt ((N : ℝ) - 1) := by
      dsimp only [r]
      field_simp [hγ.ne', hsq_N1.ne']
    have hsum1 : c ^ 2 + (Real.sqrt ((N : ℝ) - 1))⁻¹ * (c * s) = 1 := by
      linear_combination hcs_inv + hcs
    have hzero1 : c * s - (Real.sqrt ((N : ℝ) - 1))⁻¹ * c ^ 2 = 0 := by
      linear_combination -hc2_inv
    ext i
    fin_cases i
    · simp [← mul_assoc, hγr]
      linear_combination w 0 * hsum1 + w 1 * hzero1
    · simp [← mul_assoc, hγr]
      linear_combination -(w 0 * hzero1) + w 1 * hsum1
  have hT : ∀ w : EuclideanSpace ℝ (Fin 2),
      drOperator A B γ 1 w = !₂[c ^ 2 * w 0 + c * s * w 1, -(c * s * w 0) + c ^ 2 * w 1] :=
    fun w ↦ by
      rw [drOperator_eq_add_smul_sub, hresB w, two_smul, add_sub_cancel_right, hresA w, one_smul,
        add_sub_cancel]
  have hfix0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints (drOperator A B γ 1) := by
    rw [Function.mem_fixedPoints_iff, hT 0]
    ext i
    fin_cases i <;> simp
  have hstep : ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖drOperator A B γ 1 w‖ ^ 2 = (((N : ℝ) - 1) / (N : ℝ)) * ‖w‖ ^ 2 := fun w ↦ by
    rw [hT w, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    calc
      (c ^ 2 * w 0 + c * s * w 1) ^ 2 + (-(c * s * w 0) + c ^ 2 * w 1) ^ 2
          = c ^ 2 * (c ^ 2 + s ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
      _ = (((N : ℝ) - 1) / (N : ℝ)) * (w 0 ^ 2 + w 1 ^ 2) := by rw [hcs, hc2, mul_one]
  have hres : ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖drOperator A B γ 1 w - w‖ ^ 2 = (1 / (N : ℝ)) * ‖w‖ ^ 2 := fun w ↦ by
    rw [hT w, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hdiff0 : c ^ 2 * w 0 + c * s * w 1 - w 0 = -(s ^ 2 * w 0 - c * s * w 1) := by
      have h1 : c ^ 2 - 1 = -s ^ 2 := by linarith
      calc
        c ^ 2 * w 0 + c * s * w 1 - w 0 = (c ^ 2 - 1) * w 0 + c * s * w 1 := by ring
        _ = -(s ^ 2 * w 0 - c * s * w 1) := by rw [h1]; ring
    have hdiff1 : -(c * s * w 0) + c ^ 2 * w 1 - w 1 = -(c * s * w 0 + s ^ 2 * w 1) := by
      have h1 : c ^ 2 - 1 = -s ^ 2 := by linarith
      calc
        -(c * s * w 0) + c ^ 2 * w 1 - w 1 = -(c * s * w 0) + (c ^ 2 - 1) * w 1 := by ring
        _ = -(c * s * w 0 + s ^ 2 * w 1) := by rw [h1]; ring
    rw [hdiff0, hdiff1]
    calc
      (-(s ^ 2 * w 0 - c * s * w 1)) ^ 2 + (-(c * s * w 0 + s ^ 2 * w 1)) ^ 2
          = s ^ 2 * (c ^ 2 + s ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
      _ = (1 / (N : ℝ)) * (w 0 ^ 2 + w 1 ^ 2) := by rw [hcs, hs2, mul_one]
  have heq := norm_sq_iterate_of_contractive_step (by omega : 1 ≤ N) hstep hres
    (fun k hk ↦ drsW_succ_eq_drOperator A B γ 1 w₁ hk)
  rw [drsW_one] at heq
  exact ⟨⟨hA, hB, ⟨0, hfix0⟩⟩, hB_coc, hfix0, heq, by rw [heq, sub_zero, hw₁, one_pow, mul_one]⟩

/-- Unit-stepsize (`γ = 1`) specialization of the cocoercive tightness witness on
`EuclideanSpace ℝ (Fin 2)` with `A (x₀, x₁) = (1 / √(N - 1)) (-x₁, x₀)` and `B = ofFun 0`. -/
theorem lower_bound_cocoercive_unit_gamma {N : ℕ} (hN : 2 ≤ N)
    {w₁ : EuclideanSpace ℝ (Fin 2)} (hw₁ : ‖w₁‖ = 1) :
    let r : ℝ := 1 / Real.sqrt ((N : ℝ) - 1)
    let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      ofFun (fun x ↦ r • !₂[-x 1, x 0])
    let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun 0
    Assumption1 A B 1 1 ∧
      (∀ β : ℝ, 0 < β → IsSetCocoercive β B) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints (drOperator A B 1 1) ∧
      ‖drOperator A B 1 1 (drsW A B 1 1 w₁ N) - drsW A B 1 1 w₁ N‖ ^ 2 =
        ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w₁ - 0‖ ^ 2 ∧
      ‖drOperator A B 1 1 (drsW A B 1 1 w₁ N) - drsW A B 1 1 w₁ N‖ ^ 2 =
        (N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N := by
  simpa [one_mul] using lower_bound_cocoercive zero_lt_one hN hw₁

end LowerBounds

/-! ### Conjecture 1 and Counterexample -/

section ConjectureOne

/-- Conjectured accelerated residual bound for Douglas–Rachford splitting when `A = ∂ g` for a
closed proper convex function `g`, `B` is `β`-cocoercive (`β > 0`), `γ ∈ (0, β)`, and
`lam ∈ (0, 2)`: under `Assumption1 A B γ lam`, for all initial points `w₁`, all fixed points
`wStar` of `drOperator A B γ lam`, and all `N ≥ 1`,
`‖drOperator A B γ lam (drsW A B γ lam w₁ N) - drsW A B γ lam w₁ N‖ ^ 2 ≤
  (lam ^ 2 / (((N - 1 : ℝ) * lam + 1) ^ 2)) * ‖w₁ - wStar‖ ^ 2`. -/
def Conjecture1 : Prop :=
  ∀ {n : ℕ} {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {β γ lam : ℝ},
    0 < β →
    γ ∈ Set.Ioo (0 : ℝ) β →
    lam ∈ Set.Ioo (0 : ℝ) 2 →
    Assumption1 A B γ lam →
    IsSetCocoercive β B →
    IsClosedProperConvex g →
    A = TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g →
    ∀ (w₁ : EuclideanSpace ℝ (Fin n)) {wStar : EuclideanSpace ℝ (Fin n)},
      wStar ∈ Function.fixedPoints (drOperator A B γ lam) →
      ∀ {N : ℕ}, 1 ≤ N →
        ‖drOperator A B γ lam (drsW A B γ lam w₁ N) - drsW A B γ lam w₁ N‖ ^ 2 ≤
          (lam ^ 2 / (((N : ℝ) - 1) * lam + 1) ^ 2) * ‖w₁ - wStar‖ ^ 2

/-- Definitional equation for `Conjecture1`. -/
theorem conjecture1_def :
    Conjecture1 =
      (∀ {n : ℕ} {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
        {g : EuclideanSpace ℝ (Fin n) → EReal} {β γ lam : ℝ},
        0 < β →
        γ ∈ Set.Ioo (0 : ℝ) β →
        lam ∈ Set.Ioo (0 : ℝ) 2 →
        Assumption1 A B γ lam →
        IsSetCocoercive β B →
        IsClosedProperConvex g →
        A = TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g →
        ∀ (w₁ : EuclideanSpace ℝ (Fin n)) {wStar : EuclideanSpace ℝ (Fin n)},
          wStar ∈ Function.fixedPoints (drOperator A B γ lam) →
          ∀ {N : ℕ}, 1 ≤ N →
            ‖drOperator A B γ lam (drsW A B γ lam w₁ N) - drsW A B γ lam w₁ N‖ ^ 2 ≤
              (lam ^ 2 / (((N : ℝ) - 1) * lam + 1) ^ 2) * ‖w₁ - wStar‖ ^ 2) := by rfl

/-- Unfolding equivalence for `Conjecture1`. -/
@[simp, grind =] theorem conjecture1_iff :
    Conjecture1 ↔
      ∀ {n : ℕ} {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
        {g : EuclideanSpace ℝ (Fin n) → EReal} {β γ lam : ℝ},
        0 < β →
        γ ∈ Set.Ioo (0 : ℝ) β →
        lam ∈ Set.Ioo (0 : ℝ) 2 →
        Assumption1 A B γ lam →
        IsSetCocoercive β B →
        IsClosedProperConvex g →
        A = TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) g →
        ∀ (w₁ : EuclideanSpace ℝ (Fin n)) {wStar : EuclideanSpace ℝ (Fin n)},
          wStar ∈ Function.fixedPoints (drOperator A B γ lam) →
          ∀ {N : ℕ}, 1 ≤ N →
            ‖drOperator A B γ lam (drsW A B γ lam w₁ N) - drsW A B γ lam w₁ N‖ ^ 2 ≤
              (lam ^ 2 / (((N : ℝ) - 1) * lam + 1) ^ 2) * ‖w₁ - wStar‖ ^ 2 := by exact Iff.rfl

/-- **Refutation of `Conjecture1`**: on `EuclideanSpace ℝ (Fin 1)` with `B = ofFun 0`, `β = 1`,
`γ = 1 / 2`, `lam = 3 / 2`, `N = 2`, `g x = ((100 * ‖x‖ ^ 2 : ℝ) : EReal)`, `A = ∂ g`, `w₁ = !₂[1]`,
and `wStar = 0`, all hypotheses hold while `‖T (w^2) - w^2‖^2 = (7350 / 10201)^2 > 9 / 25`. -/
theorem not_conjecture1 : ¬ Conjecture1 := by
  intro hconj
  let H := EuclideanSpace ℝ (Fin 1)
  let gℝ : H → ℝ := fun x ↦ 100 * ‖x‖ ^ 2
  let g : H → EReal := fun x ↦ (gℝ x : EReal)
  let A : H → Set H := TauCeti.subdifferential (innerₗ H) g
  let B : H → Set H := ofFun 0
  have hg_eq : gℝ = fun x : H ↦ (200 : ℝ) / 2 * ‖x‖ ^ 2 := by
    ext x
    dsimp only [gℝ]
    norm_num
  have hg_conv : ConvexOn ℝ Set.univ gℝ := by
    rw [hg_eq]
    exact (TauCeti.strongConvexOn_half_mul_norm_sq (200 : ℝ)).convexOn fun _ ↦ by positivity
  have hg_smooth : TauCeti.HasLipschitzGrad 200 gℝ (fun x : H ↦ (200 : ℝ) • x) := by
    rw [hg_eq]
    exact TauCeti.hasLipschitzGrad_half_mul_norm_sq (by norm_num : (0 : ℝ) ≤ 200)
  have hg_L : IsLSmoothConvex 200 g :=
    isLSmoothConvex_coe_of_hasLipschitzGrad (by norm_num) hg_conv hg_smooth
  have hg_closed : IsClosedProperConvex g := hg_L.2.1
  have hA_max : IsMaximalMonotone A :=
    isMaximalMonotone_subdifferential_of_isClosedProperConvex hg_closed
  have hA_eq : A = ofFun (fun x : H ↦ (200 : ℝ) • x) := by
    funext x
    ext u
    rw [mem_ofFun_iff]
    change u ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (gℝ z : EReal)) x ↔ u = (200 : ℝ) • x
    rw [TauCeti.mem_subdifferential_coe_iff]
    constructor
    · intro h
      let d : H := u - (200 : ℝ) • x
      have hx' := h (x + (1 / 200 : ℝ) • d)
      have hnorm : ‖x + (1 / 200 : ℝ) • d‖ ^ 2 =
          ‖x‖ ^ 2 + 2 * (1 / 200 : ℝ) * ⟪x, d⟫_ℝ + (1 / 200 : ℝ) ^ 2 * ‖d‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
          real_inner_smul_right]
        ring
      simp only [gℝ, add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left] at hx'
      rw [hnorm] at hx'
      have hd_inner : ⟪d, u⟫_ℝ = ‖d‖ ^ 2 + 200 * ⟪x, d⟫_ℝ := by
        have hself : ⟪d, d⟫_ℝ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
        have hu_eq : u = d + (200 : ℝ) • x := by dsimp only [d]; abel
        rw [hu_eq, inner_add_right, hself, real_inner_smul_right, real_inner_comm d x]
      rw [hd_inner] at hx'
      have hd_le : ‖d‖ ^ 2 ≤ 0 := by linarith
      have hd_zero : d = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg d])
      exact sub_eq_zero.mp hd_zero
    · rintro rfl x'
      simp only [gℝ, innerₗ_apply_apply, real_inner_smul_right]
      have hsq : 0 ≤ 100 * ‖x' - x‖ ^ 2 := by positivity
      rw [norm_sub_sq_real] at hsq
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
  have hB_max : IsMaximalMonotone B := isMaximalMonotone_zero
  have hB_coc : IsSetCocoercive (1 : ℝ) B := by
    rw [show B = ofFun 0 from rfl, isSetCocoercive_ofFun_iff, isCocoercive_iff]
    intro x y
    simp
  have hresB : ∀ w : H, resolvent B (1 / 2) w = w := fun w ↦ by
    symm
    exact (hB_max.eq_resolvent_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr ⟨0, rfl, by simp⟩
  have hresA : ∀ w : H, resolvent A (1 / 2) w = (1 / 101 : ℝ) • w := fun w ↦ by
    symm
    refine (hA_max.eq_resolvent_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      ⟨(200 : ℝ) • ((1 / 101 : ℝ) • w), ?_, ?_⟩
    · rw [hA_eq, mem_ofFun_iff]
    · rw [smul_smul, smul_smul, ← add_smul]
      norm_num
  have hT : ∀ w : H, drOperator A B (1 / 2) (3 / 2) w = (-49 / 101 : ℝ) • w := fun w ↦ by
    rw [drOperator_eq_add_smul_sub, hresB w, two_smul, add_sub_cancel_right, hresA w]
    module
  have hfix0 : (0 : H) ∈ Function.fixedPoints (drOperator A B (1 / 2) (3 / 2)) := by
    rw [Function.mem_fixedPoints_iff, hT 0, smul_zero]
  let w₁ : H := !₂[(1 : ℝ)]
  have hbound := hconj (n := 1) (A := A) (B := B) (g := g) (β := 1) (γ := 1 / 2) (lam := 3 / 2)
    zero_lt_one ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨hA_max, hB_max, ⟨0, hfix0⟩⟩ hB_coc hg_closed rfl w₁ hfix0 (N := 2) (by norm_num)
  have hw₁_norm : ‖w₁‖ = 1 := by
    have hsq : ‖w₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [w₁]
    nlinarith [norm_nonneg w₁]
  have hw2 : drsW A B (1 / 2) (3 / 2) w₁ 2 = (-49 / 101 : ℝ) • w₁ := by
    rw [drsW_succ_eq_drOperator A B (1 / 2) (3 / 2) w₁ le_rfl, drsW_one, hT]
  have hres2 : drOperator A B (1 / 2) (3 / 2) (drsW A B (1 / 2) (3 / 2) w₁ 2) -
      drsW A B (1 / 2) (3 / 2) w₁ 2 = (7350 / 10201 : ℝ) • w₁ := by
    rw [hw2, hT]
    module
  rw [hres2, norm_smul, Real.norm_of_nonneg (by norm_num), hw₁_norm, mul_one, sub_zero,
    hw₁_norm] at hbound
  norm_num at hbound

end ConjectureOne

end Papers.arxiv_2509_06676
