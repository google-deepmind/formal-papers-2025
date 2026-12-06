module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaegeun Song, Zhong Zheng, Bing Li,
   Lingzhou Xue, "Collapsing Categories for Regression with Mixed Predictors", arXiv:2511.06542
   (v1), https://arxiv.org/abs/2511.06542. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06542.OptimizationIPG

/-!
# Dual Block Coordinate Descent (BCD) Subproblem Solver and Finite Termination

Dual formulation (Eq. `(13)`), weak and strong duality, sufficient stopping criterion
(Eq. `(15)`), block coordinate descent (BCD) coordinate update (Eq. `(14)`), and
finite-iteration termination (Theorem 4.2) for solving the quadratic proximal gradient subproblem
(Eq. `(10)`).

## Main declarations

- **Dual problem and link map**: `symWeight`, `symWeight_def`, `DualVar`, `dualFeasibleSet`,
  `dualFeasibleSet_def`, `dualRowSum`, `dualRowSum_def`, `dualSubproblemObj`,
  `dualSubproblemObj_def`, `primalFromDual`, `primalFromDual_def`.
- **Duality and stopping criterion**: `pvfSubproblem_add_dualSubproblemObj_eq`,
  `weak_duality_pvfSubproblem`, `exists_dual_eq_neg_pvfSubproblem`,
  `sufficient_stopping_implies_inexact_step`.
- **Coordinate update and cyclic BCD**: `ballProj`, `ballProj_def`, `dualCoordSet`,
  `dualCoordSet_def`, `dualCoordTarget`, `dualCoordTarget_def`, `dualCoordUpdate`,
  `dualCoordUpdate_def`, `dualCoordUpdate_mem_dualFeasibleSet`, `bcdSweep`, `bcdSweep_def`,
  `bcdIter`, `bcdIter_def`, `tendsto_dualSubproblemObj_bcdIter`, `thm_opt_ls_sub`.

## Source correspondence

Formalizes Section 4.1 of `arXiv:2511.06542`
(`Collapsing_Categories_for_Regression_with_Mixed_Predictors.tex`):
- Unnumbered Lagrangian `L_t(q; β)` and Eq. `(13)`: `dualSubproblemObj`, `dualRowSum`,
  `primalFromDual`, `weak_duality_pvfSubproblem`, `exists_dual_eq_neg_pvfSubproblem`;
- Eq. `(14)`: `ballProj`, `dualCoordTarget`, `dualCoordUpdate`;
- Eq. `(15)`: `sufficient_stopping_implies_inexact_step`;
- Algorithm 2 and Theorem 4.2: `bcdSweep`, `bcdIter`, `thm_opt_ls_sub`.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2511_06542

section PrivateHelpers

private lemma piLp_sum_apply {ι κ : Type*} {E : κ → Type*} [∀ k, NormedAddCommGroup (E k)]
    (s : Finset ι) (f : ι → PiLp 2 E) (k : κ) : (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

end PrivateHelpers

/-! ### 1. Symmetric weights, dual objective, and primal-dual link -/

section DualFormulation

/-- Symmetric pairwise penalty weights `λ_{uv}` with `λ_{uv} = λ_{vu}` and `λ_{uu} = 0`. -/
def symWeight {m : ℕ} (lam : Fin m → Fin m → ℝ) (u v : Fin m) : ℝ :=
  if u < v then lam u v else if v < u then lam v u else 0

/-- Definitional unfolding of `symWeight`. -/
theorem symWeight_def {m : ℕ} (lam : Fin m → Fin m → ℝ) (u v : Fin m) :
    symWeight lam u v = if u < v then lam u v else if v < u then lam v u else 0 := by rfl

@[simp, grind =] theorem symWeight_self {m : ℕ} (lam : Fin m → Fin m → ℝ) (u : Fin m) :
    symWeight lam u u = 0 := by simp [symWeight_def]

theorem symWeight_comm {m : ℕ} (lam : Fin m → Fin m → ℝ) (u v : Fin m) :
    symWeight lam u v = symWeight lam v u := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · simp [symWeight_def, hlt, lt_asymm hlt]
  · simp
  · simp [symWeight_def, hgt, lt_asymm hgt]

theorem symWeight_nonneg {m : ℕ} {lam : Fin m → Fin m → ℝ}
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) (u v : Fin m) :
    0 ≤ symWeight lam u v := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · simp [symWeight_def, hlt, hlam u v hlt]
  · simp
  · simp [symWeight_def, hgt, lt_asymm hgt, hlam v u hgt]

theorem pairPenalty_eq_half_sum_symWeight {m p : ℕ} (lam : Fin m → Fin m → ℝ)
    (β : BlockVec m p) :
    pairPenalty lam β =
      (1 / 2 : ℝ) * ∑ u : Fin m, ∑ v : Fin m, symWeight lam u v * ‖β u - β v‖ := by
  have hsplit : ∑ u : Fin m, ∑ v : Fin m, symWeight lam u v * ‖β u - β v‖ =
      (∑ u : Fin m, ∑ v ∈ Finset.univ.filter (fun v ↦ u < v), lam u v * ‖β u - β v‖) +
      (∑ u : Fin m, ∑ v ∈ Finset.univ.filter (fun v ↦ v < u), lam v u * ‖β u - β v‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have huniv : (Finset.univ : Finset (Fin m)) =
        insert u ((Finset.univ.filter (fun v ↦ u < v)) ∪
          (Finset.univ.filter (fun v ↦ v < u))) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hdisj : Disjoint (Finset.univ.filter (fun v ↦ u < v))
        (Finset.univ.filter (fun v ↦ v < u)) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hnotmem : u ∉ (Finset.univ.filter (fun v ↦ u < v)) ∪
        (Finset.univ.filter (fun v ↦ v < u)) := by simp
    conv_lhs => rw [huniv, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
    simp only [symWeight_self, zero_mul, zero_add]
    congr 1
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [symWeight_def, ite_eq_left (Finset.mem_filter.1 hv).2]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvu := (Finset.mem_filter.1 hv).2
      rw [symWeight_def, ite_eq_right (not_lt_of_gt hvu), ite_eq_left hvu]
  have hswap : (∑ u : Fin m, ∑ v ∈ Finset.univ.filter (fun v ↦ v < u),
      lam v u * ‖β u - β v‖) =
      ∑ u : Fin m, ∑ v ∈ Finset.univ.filter (fun v ↦ u < v), lam u v * ‖β u - β v‖ := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u < v
    · simp [huv, norm_sub_rev]
    · simp [huv]
  have hord : pairPenalty lam β =
      ∑ u : Fin m, ∑ v ∈ Finset.univ.filter (fun v ↦ u < v), lam u v * ‖β u - β v‖ := by
    rw [pairPenalty_def, orderedPairs_def, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [Finset.sum_filter]
  rw [hsplit, hswap, ← hord]
  ring

/-- Dual variable `q = {q_{uu'}}_{u,u' ∈ [m]}` in `(ℝ^p)^{m × m}`. -/
abbrev DualVar (m p : ℕ) := Fin m → Fin m → EuclideanSpace ℝ (Fin p)

/-- Dual feasible region `{q | q_{uu} = 0 ∧ ∀ u ≠ v, ‖q_{uv}‖ ≤ λ_{uv} / 2}` in Eq. `(13)`. -/
def dualFeasibleSet {m p : ℕ} (lam : Fin m → Fin m → ℝ) : Set (DualVar m p) :=
  {q | (∀ u, q u u = 0) ∧ (∀ u v, u ≠ v → ‖q u v‖ ≤ symWeight lam u v / 2)}

/-- Definitional unfolding of `dualFeasibleSet`. -/
theorem dualFeasibleSet_def {m p : ℕ} (lam : Fin m → Fin m → ℝ) :
    dualFeasibleSet (p := p) lam =
      {q | (∀ u, q u u = 0) ∧ (∀ u v, u ≠ v → ‖q u v‖ ≤ symWeight lam u v / 2)} := by rfl

/-- Zero dual variable is feasible whenever `lam_{ij} ≥ 0`. -/
theorem zero_mem_dualFeasibleSet {m p : ℕ} {lam : Fin m → Fin m → ℝ}
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) :
    (0 : DualVar m p) ∈ dualFeasibleSet lam :=
  ⟨fun _ ↦ rfl, fun u v _ ↦ by simpa using div_nonneg (symWeight_nonneg hlam u v) zero_le_two⟩

/-- Dual row-column net flow `Q_u(q) = ∑_{v ≠ u} (q_{uv} - q_{vu})`. -/
noncomputable def dualRowSum {m p : ℕ} (q : DualVar m p) (u : Fin m) :
    EuclideanSpace ℝ (Fin p) :=
  ∑ v : Fin m, (q u v - q v u)

/-- Definitional unfolding of `dualRowSum`. -/
theorem dualRowSum_def {m p : ℕ} (q : DualVar m p) (u : Fin m) :
    dualRowSum q u = ∑ v : Fin m, (q u v - q v u) := by rfl

/-- Dual subproblem objective
`D_t(q) = ∑_{u=1}^m ((α_u / 2) ‖Q_u(q)‖² - ⟨Q_u(q), βHat_u⟩)` in Eq. `(13)`. -/
noncomputable def dualSubproblemObj {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (q : DualVar m p) : ℝ :=
  ∑ u : Fin m, ((α u / 2) * ‖dualRowSum q u‖ ^ 2 - ⟪dualRowSum q u, βHat u⟫_ℝ)

/-- Definitional unfolding of `dualSubproblemObj`. -/
theorem dualSubproblemObj_def {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (q : DualVar m p) :
    dualSubproblemObj α βHat q =
      ∑ u : Fin m, ((α u / 2) * ‖dualRowSum q u‖ ^ 2 - ⟪dualRowSum q u, βHat u⟫_ℝ) := by rfl

/-- Primal-from-dual link function `β^{t+1}(q)_u = βHat_u - α_u Q_u(q)`. -/
noncomputable def primalFromDual {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (q : DualVar m p) : BlockVec m p :=
  WithLp.toLp 2 (fun u ↦ βHat u - α u • dualRowSum q u)

/-- Definitional unfolding of `primalFromDual`. -/
theorem primalFromDual_def {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (q : DualVar m p) :
    primalFromDual α βHat q = WithLp.toLp 2 (fun u ↦ βHat u - α u • dualRowSum q u) := by rfl

@[simp, grind =] theorem primalFromDual_apply {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (q : DualVar m p) (u : Fin m) :
    primalFromDual α βHat q u = βHat u - α u • dualRowSum q u := by rfl

end DualFormulation

/-! ### 2. Weak duality, strong duality, and sufficient stopping criterion -/

section DualityAndStopping

private lemma sum_inner_dualRowSum {m p : ℕ} (q : DualVar m p) (β : BlockVec m p) :
    ∑ u : Fin m, ⟪dualRowSum q u, β u⟫_ℝ =
      ∑ u : Fin m, ∑ v : Fin m, ⟪q u v, β u - β v⟫_ℝ := by
  have h1 : ∑ u : Fin m, ⟪dualRowSum q u, β u⟫_ℝ =
      (∑ u : Fin m, ∑ v : Fin m, ⟪q u v, β u⟫_ℝ) -
        (∑ u : Fin m, ∑ v : Fin m, ⟪q v u, β u⟫_ℝ) := by
    simp only [dualRowSum_def, inner_sub_left, Finset.sum_sub_distrib, sum_inner]
  have h2 : (∑ u : Fin m, ∑ v : Fin m, ⟪q v u, β u⟫_ℝ) =
      ∑ u : Fin m, ∑ v : Fin m, ⟪q u v, β v⟫_ℝ := by
    rw [Finset.sum_comm]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [inner_sub_right]

/-- Exact primal-dual gap identity relating `L_t(β) + D_t(q)` to primal optimality and
complementary slackness. -/
theorem pvfSubproblem_add_dualSubproblemObj_eq {m p : ℕ} {α : Fin m → ℝ}
    (hα : ∀ u, 0 < α u) (lam : Fin m → Fin m → ℝ) (βHat β : BlockVec m p)
    (q : DualVar m p) :
    pvfSubproblem α lam βHat β + dualSubproblemObj α βHat q =
      (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - primalFromDual α βHat q u‖ ^ 2) +
        (pairPenalty lam β - ∑ u : Fin m, ∑ v : Fin m, ⟪q u v, β u - β v⟫_ℝ) := by
  rw [pvfSubproblem_def, dualSubproblemObj_def, ← sum_inner_dualRowSum]
  have hquad :
      (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - βHat u‖ ^ 2) +
        (∑ u : Fin m, ((α u / 2) * ‖dualRowSum q u‖ ^ 2 - ⟪dualRowSum q u, βHat u⟫_ℝ)) =
      (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - primalFromDual α βHat q u‖ ^ 2) -
        ∑ u : Fin m, ⟪dualRowSum q u, β u⟫_ℝ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdiff : β u - primalFromDual α βHat q u = (β u - βHat u) + α u • dualRowSum q u := by
      rw [primalFromDual_apply]; abel
    rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (hα u).le,
      real_inner_smul_right, real_inner_comm (dualRowSum q u) (β u - βHat u),
      inner_sub_right (dualRowSum q u) (β u) (βHat u)]
    field_simp [(hα u).ne']; ring
  linarith

/-- **Weak duality**: for every primal `β` and dual feasible `q ∈ dualFeasibleSet lam`,
`0 ≤ L_t(β) + D_t(q)`. -/
theorem weak_duality_pvfSubproblem {m p : ℕ} {α : Fin m → ℝ} (hα : ∀ u, 0 < α u)
    {lam : Fin m → Fin m → ℝ} {q : DualVar m p} (hq : q ∈ dualFeasibleSet lam)
    (βHat β : BlockVec m p) :
    0 ≤ pvfSubproblem α lam βHat β + dualSubproblemObj α βHat q := by
  rw [pvfSubproblem_add_dualSubproblemObj_eq hα]
  have h1 : 0 ≤ ∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - primalFromDual α βHat q u‖ ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ by positivity [hα u]
  have h2 : ∑ u : Fin m, ∑ v : Fin m, ⟪q u v, β u - β v⟫_ℝ ≤ pairPenalty lam β := by
    rw [pairPenalty_eq_half_sum_symWeight, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · calc ⟪q u v, β u - β v⟫_ℝ ≤ ‖q u v‖ * ‖β u - β v‖ := real_inner_le_norm _ _
        _ ≤ (symWeight lam u v / 2) * ‖β u - β v‖ :=
            mul_le_mul_of_nonneg_right (hq.2 u v huv) (norm_nonneg _)
        _ = (1 / 2 : ℝ) * (symWeight lam u v * ‖β u - β v‖) := by ring
  linarith

/-- **Strong duality** at `βStar = exactProxGradMap α lam hα hlam βHat`: there exists a dual
feasible `qStar ∈ dualFeasibleSet lam` with `L_t(βStar) + D_t(qStar) = 0`. -/
theorem exists_dual_eq_neg_pvfSubproblem {m p : ℕ} {α : Fin m → ℝ}
    {lam : Fin m → Fin m → ℝ} (hα : ∀ u, 0 < α u)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) (βHat : BlockVec m p) :
    ∃ qStar ∈ dualFeasibleSet lam,
      pvfSubproblem α lam βHat (exactProxGradMap α lam hα hlam βHat) +
        dualSubproblemObj α βHat qStar = 0 := by
  let βStar := exactProxGradMap α lam hα hlam βHat
  have hmin : IsMinOn (pvfLinearObj (fun _ : Fin m ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) βHat
      (fun u ↦ (2 * α u)⁻¹) lam) Set.univ βStar := by
    convert exactProxGradMap_spec α lam hα hlam βHat using 1
    ext β
    rw [pvfLinearObj_def, pvfSubproblem_def]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h1 : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (β u) = β u := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [h1, norm_sub_rev (βHat u) (β u)]
  rw [isMinOn_pvfLinearObj_iff _ _ (fun u ↦ inv_nonneg.2 (by linarith [hα u])) hlam,
    mem_subdifferential_pairPenalty_iff hlam] at hmin
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hmin
  have hξ_vec : ∀ i j : Fin m, i < j →
      ∃ g : EuclideanSpace ℝ (Fin p), ‖g‖ ≤ 1 ∧ ⟪g, βStar i - βStar j⟫_ℝ = ‖βStar i - βStar j‖ ∧
        ξ (i, j) = blockEmbed i g - blockEmbed j g := by
    intro i j hij
    have h1 := hξ_mem (i, j) (mem_orderedPairs.2 hij)
    rw [lemma_subdifferential_vecfuse] at h1
    by_cases heq : βStar i = βStar j
    · rw [ite_eq_left heq, mem_activeSubdiffSet_iff] at h1
      obtain ⟨g, hg_norm, hg_eq⟩ := h1
      exact ⟨g, hg_norm, by simp [heq], hg_eq.symm⟩
    · rw [ite_eq_right heq, Set.mem_singleton_iff] at h1
      let d := βStar i - βStar j
      have hd : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 heq)
      refine ⟨‖d‖⁻¹ • d, ?_, ?_, h1⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne']
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hd.ne', one_mul]
  choose g hg_norm hg_inner hg_eq using fun (q : orderedPairs m) ↦
    hξ_vec q.1.1 q.1.2 (mem_orderedPairs.1 q.2)
  let gFull : Fin m → Fin m → EuclideanSpace ℝ (Fin p) := fun i j ↦
    if hij : i < j then g ⟨(i, j), mem_orderedPairs.2 hij⟩ else 0
  let qStar : DualVar m p := fun u v ↦
    if u < v then (lam u v / 2) • gFull u v
    else if v < u then -((lam v u / 2) • gFull v u)
    else 0
  have hqStar_feas : qStar ∈ dualFeasibleSet lam := by
    refine ⟨fun u ↦ by simp [qStar], fun u v huv ↦ ?_⟩
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have hq_uv : qStar u v = (lam u v / 2) • g ⟨(u, v), mem_orderedPairs.2 hlt⟩ := by
        simp [qStar, gFull, hlt]
      rw [hq_uv, symWeight_def, ite_eq_left hlt, norm_smul,
        Real.norm_of_nonneg (div_nonneg (hlam u v hlt) zero_le_two)]
      exact mul_le_of_le_one_right (div_nonneg (hlam u v hlt) zero_le_two)
        (hg_norm ⟨(u, v), mem_orderedPairs.2 hlt⟩)
    · exact (huv rfl).elim
    · have hq_uv : qStar u v = -((lam v u / 2) • g ⟨(v, u), mem_orderedPairs.2 hgt⟩) := by
        simp [qStar, gFull, hgt, not_lt_of_gt hgt]
      rw [hq_uv, symWeight_def, ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt, norm_neg,
        norm_smul, Real.norm_of_nonneg (div_nonneg (hlam v u hgt) zero_le_two)]
      exact mul_le_of_le_one_right (div_nonneg (hlam v u hgt) zero_le_two)
        (hg_norm ⟨(v, u), mem_orderedPairs.2 hgt⟩)
  have hrow_eq : ∀ u : Fin m, dualRowSum qStar u = -(α u)⁻¹ • (βStar u - βHat u) := by
    intro u
    have hcoord := congrArg (fun z : BlockVec m p ↦ z u) hξ_eq
    rw [PiLp.neg_apply, piLp_sum_apply] at hcoord
    have hleft : (-((2 * (2 * α u)⁻¹) •
        (1 : Matrix (Fin p) (Fin p) ℝ).transpose.toEuclideanLin
          ((1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (βStar u) - βHat u))) =
        -(α u)⁻¹ • (βStar u - βHat u) := by
      have h2 : 2 * (2 * α u)⁻¹ = (α u)⁻¹ := by field_simp [(hα u).ne']
      rw [h2, ← neg_smul]
      congr 1
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [hleft] at hcoord
    rw [hcoord, dualRowSum_def]
    have hterm : ∀ i j : Fin m, i < j →
        (qStar i j - qStar j i) = lam i j • gFull i j := by
      intro i j hij
      simp only [qStar, ite_eq_left hij, ite_eq_right (not_lt_of_gt hij), sub_neg_eq_add,
        ← two_smul ℝ, smul_smul]
      rw [mul_div_cancel₀ _ two_ne_zero]
    have hsplit : ∑ v : Fin m, (qStar u v - qStar v u) =
        (∑ v ∈ Finset.univ.filter (fun v ↦ u < v), lam u v • gFull u v) -
        (∑ v ∈ Finset.univ.filter (fun v ↦ v < u), lam v u • gFull v u) := by
      have huniv : (Finset.univ : Finset (Fin m)) =
          insert u ((Finset.univ.filter (fun v ↦ u < v)) ∪
            (Finset.univ.filter (fun v ↦ v < u))) := by
        ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hgt)
      have hdisj : Disjoint (Finset.univ.filter (fun v ↦ u < v))
          (Finset.univ.filter (fun v ↦ v < u)) :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ lt_asymm h1 h2
      have hnotmem : u ∉ (Finset.univ.filter (fun v ↦ u < v)) ∪
          (Finset.univ.filter (fun v ↦ v < u)) := by simp
      conv_lhs => rw [huniv, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
      simp only [sub_self, zero_add, sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun v hv ↦ hterm u v (Finset.mem_filter.1 hv).2
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvu := (Finset.mem_filter.1 hv).2
        rw [← sub_eq_add_neg, ← neg_sub, hterm v u hvu]
    have hrhs : ∑ q ∈ orderedPairs m, (lam q.1 q.2 • ξ q) u =
        ∑ a : Fin m, ∑ b : Fin m, if a < b then lam a b • ξ (a, b) u else 0 := by
      rw [orderedPairs_def, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> simp
    rw [hsplit, hrhs]
    have hdiag : ∀ a : Fin m,
        (∑ b : Fin m, if a < b then lam a b • ξ (a, b) u else 0) =
        (if a = u then ∑ v ∈ Finset.univ.filter (fun v ↦ u < v), lam u v • gFull u v else 0) -
        (if u ∈ Finset.univ.filter (fun v ↦ a < v) then lam a u • gFull a u else 0) := by
      intro a
      by_cases hau : a = u
      · subst hau
        simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, sub_zero,
          ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have huv := (Finset.mem_filter.1 hv).2
        rw [hg_eq ⟨(a, v), mem_orderedPairs.2 huv⟩]
        simp [gFull, huv, blockEmbed_apply_self, blockEmbed_apply_of_ne (ne_of_lt huv)]
      · simp only [hau, ↓reduceIte, zero_sub, Finset.mem_filter, Finset.mem_univ, true_and,
          ← Finset.sum_filter]
        by_cases hlt : a < u
        · rw [ite_eq_left hlt, Finset.sum_eq_single u]
          · rw [hg_eq ⟨(a, u), mem_orderedPairs.2 hlt⟩]
            simp [gFull, hlt, blockEmbed_apply_self, blockEmbed_apply_of_ne (Ne.symm hau)]
          · intro b hb hbu
            have hab := (Finset.mem_filter.1 hb).2
            rw [hg_eq ⟨(a, b), mem_orderedPairs.2 hab⟩]
            simp [blockEmbed_apply_of_ne (Ne.symm hau), blockEmbed_apply_of_ne (Ne.symm hbu)]
          · intro hnu; exact (hnu (Finset.mem_filter.2 ⟨Finset.mem_univ u, hlt⟩)).elim
        · rw [ite_eq_right hlt, neg_zero]
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hab := (Finset.mem_filter.1 hb).2
          have hbu : b ≠ u := fun hbu ↦ hlt (hbu ▸ hab)
          rw [hg_eq ⟨(a, b), mem_orderedPairs.2 hab⟩]
          simp [blockEmbed_apply_of_ne (Ne.symm hau), blockEmbed_apply_of_ne (Ne.symm hbu)]
    have hdiag' : ∀ a : Fin m,
        (∑ b : Fin m, if a < b then lam a b • ξ (a, b) u else 0) =
        (if a = u then ∑ v ∈ Finset.univ.filter (fun v ↦ u < v), lam u v • gFull u v else 0) -
        (if a < u then lam a u • gFull a u else 0) := by
      intro a
      simpa using hdiag a
    simp_rw [hdiag']
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ u]
    simp [Finset.sum_filter]
  have hprimal : primalFromDual α βHat qStar = βStar := by
    ext u i
    rw [primalFromDual_apply, hrow_eq u]
    simp [smul_smul, (hα u).ne']
  have hcomp : ∑ u : Fin m, ∑ v : Fin m, ⟪qStar u v, βStar u - βStar v⟫_ℝ =
      pairPenalty lam βStar := by
    rw [pairPenalty_eq_half_sum_symWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have hq_uv : qStar u v = (lam u v / 2) • g ⟨(u, v), mem_orderedPairs.2 hlt⟩ := by
        simp [qStar, gFull, hlt]
      rw [hq_uv, symWeight_def, ite_eq_left hlt, real_inner_smul_left,
        hg_inner ⟨(u, v), mem_orderedPairs.2 hlt⟩]
      ring
    · simp
    · have hq_uv : qStar u v = -((lam v u / 2) • g ⟨(v, u), mem_orderedPairs.2 hgt⟩) := by
        simp [qStar, gFull, hgt, not_lt_of_gt hgt]
      rw [hq_uv, symWeight_def, ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt,
        inner_neg_left, real_inner_smul_left]
      have hinv := hg_inner ⟨(v, u), mem_orderedPairs.2 hgt⟩
      rw [show βStar u - βStar v = -(βStar v - βStar u) by abel, inner_neg_right,
        norm_neg, hinv]
      ring
  refine ⟨qStar, hqStar_feas, ?_⟩
  rw [pvfSubproblem_add_dualSubproblemObj_eq hα, hprimal, hcomp]
  dsimp only [βStar]
  simp

/-- **Sufficient stopping condition (Eq. `(15)`)**:
if `q ∈ dualFeasibleSet lam` satisfies `L_t(β^{t+1}(q)) + D_t(q) ≤ τ (L_t(β^t) - L_t(β^{t+1}(q)))`,
then `β^{t+1} = β^{t+1}(q)` satisfies the IPG relative accuracy criterion Eq. `(12)`. -/
theorem sufficient_stopping_implies_inexact_step {m p : ℕ}
    (G : BlockVec m p → BlockVec m p) (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ)
    (hα : ∀ u, 0 < α u) (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    {τ : ℝ} {βCurr : BlockVec m p} {q : DualVar m p} (hq : q ∈ dualFeasibleSet lam)
    (hstop :
      let βHat := WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u)
      let βNext := primalFromDual α βHat q
      pvfSubproblem α lam βHat βNext + dualSubproblemObj α βHat q ≤
        τ * (pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βNext)) :
    let βHat := WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u)
    IsInexactProxGradStep G α lam hα hlam τ βCurr (primalFromDual α βHat q) := by
  intro βHat
  rw [isInexactProxGradStep_iff]
  dsimp only [βHat] at hstop ⊢
  set βNext := primalFromDual α βHat q
  set βStar := exactProxGradMap α lam hα hlam βHat
  have hweak := weak_duality_pvfSubproblem hα hq βHat βStar
  linarith

end DualityAndStopping

/-! ### 3. Ball projection and BCD coordinate update -/

section CoordinateUpdate

/-- Euclidean projection onto the closed ball `{x | ‖x‖ ≤ r}` (Eq. `(14)`). -/
noncomputable def ballProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) (x : E) : E :=
  if ‖x‖ ≤ r then x else (r / ‖x‖) • x

/-- Definitional unfolding of `ballProj`. -/
theorem ballProj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) (x : E) :
    ballProj r x = if ‖x‖ ≤ r then x else (r / ‖x‖) • x := by rfl

theorem norm_ballProj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (x : E) :
    ‖ballProj r x‖ ≤ r := by
  rw [ballProj_def]
  split_ifs with hle
  · exact hle
  · have hx : 0 < ‖x‖ := lt_of_le_of_lt hr (not_le.1 hle)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hx.le), div_mul_cancel₀ _ hx.ne']

theorem inner_sub_ballProj_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (x y : E) (hy : ‖y‖ ≤ r) :
    ⟪x - ballProj r x, y - ballProj r x⟫_ℝ ≤ 0 := by
  rw [ballProj_def]
  split_ifs with hle
  · simp
  · have hx : 0 < ‖x‖ := lt_of_le_of_lt hr (not_le.1 hle)
    have h1 : x - (r / ‖x‖) • x = (1 - r / ‖x‖) • x := by module
    have hcoeff : 0 ≤ 1 - r / ‖x‖ := sub_nonneg.2 ((div_le_one hx).2 (le_of_not_ge hle))
    rw [h1, real_inner_smul_left]
    refine mul_nonpos_of_nonneg_of_nonpos hcoeff ?_
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * r :=
      (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy hx.le)
    have hsq : r / ‖x‖ * ‖x‖ ^ 2 = ‖x‖ * r := by field_simp [hx.ne']
    linarith

/-- Single-coordinate update `q[u, v ↦ w]` of a dual variable `q`. -/
def dualCoordSet {m p : ℕ} (q : DualVar m p) (u v : Fin m)
    (w : EuclideanSpace ℝ (Fin p)) : DualVar m p :=
  Function.update q u (Function.update (q u) v w)

/-- Definitional unfolding of `dualCoordSet`. -/
theorem dualCoordSet_def {m p : ℕ} (q : DualVar m p) (u v : Fin m)
    (w : EuclideanSpace ℝ (Fin p)) :
    dualCoordSet q u v w = Function.update q u (Function.update (q u) v w) := by rfl

@[simp, grind =] theorem dualCoordSet_apply_self {m p : ℕ} (q : DualVar m p) (u v : Fin m)
    (w : EuclideanSpace ℝ (Fin p)) :
    dualCoordSet q u v w u v = w := by simp [dualCoordSet_def]

theorem dualCoordSet_apply_of_ne {m p : ℕ} (q : DualVar m p) {u v a b : Fin m}
    (hne : (a, b) ≠ (u, v)) (w : EuclideanSpace ℝ (Fin p)) :
    dualCoordSet q u v w a b = q a b := by
  rw [dualCoordSet_def]
  by_cases hau : a = u
  · subst hau
    have hbv : b ≠ v := fun hbv ↦ hne (Prod.ext rfl hbv)
    simp [hbv]
  · simp [hau]

/-- Unconstrained coordinate minimizer target in Eq. `(14)`:
`(α_{u'}(Q_{u'}(q) + q_{uu'}) + βHat_u - α_u(Q_u(q) - q_{uu'}) - βHat_{u'}) / (α_u + α_{u'})`. -/
noncomputable def dualCoordTarget {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (q : DualVar m p) (u v : Fin m) : EuclideanSpace ℝ (Fin p) :=
  (α u + α v)⁻¹ •
    (α v • (dualRowSum q v + q u v) + βHat u - α u • (dualRowSum q u - q u v) - βHat v)

/-- Definitional unfolding of `dualCoordTarget`. -/
theorem dualCoordTarget_def {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (q : DualVar m p) (u v : Fin m) :
    dualCoordTarget α βHat q u v =
      (α u + α v)⁻¹ •
        (α v • (dualRowSum q v + q u v) + βHat u - α u • (dualRowSum q u - q u v) - βHat v) :=
          by rfl

/-- Exact BCD block coordinate update `\hat{q}_{uu'}(q_{-uu'})` in Eq. `(14)`. -/
noncomputable def dualCoordUpdate {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (lam : Fin m → Fin m → ℝ) (q : DualVar m p) (u v : Fin m) : DualVar m p :=
  if u = v then q
  else dualCoordSet q u v (ballProj (symWeight lam u v / 2) (dualCoordTarget α βHat q u v))

/-- Definitional unfolding of `dualCoordUpdate`. -/
theorem dualCoordUpdate_def {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (lam : Fin m → Fin m → ℝ) (q : DualVar m p) (u v : Fin m) :
    dualCoordUpdate α βHat lam q u v =
      if u = v then q
      else dualCoordSet q u v
        (ballProj (symWeight lam u v / 2) (dualCoordTarget α βHat q u v)) := by rfl

theorem dualCoordUpdate_mem_dualFeasibleSet {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    {lam : Fin m → Fin m → ℝ} (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    {q : DualVar m p} (hq : q ∈ dualFeasibleSet lam) (u v : Fin m) :
    dualCoordUpdate α βHat lam q u v ∈ dualFeasibleSet lam := by
  rw [dualCoordUpdate_def]
  split_ifs with huv
  · exact hq
  · refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [dualCoordSet_apply_of_ne q (fun h ↦ huv ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2))]
      exact hq.1 a
    · by_cases hpair : (a, b) = (u, v)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        rw [dualCoordSet_apply_self]
        exact norm_ballProj_le (div_nonneg (symWeight_nonneg hlam a b) zero_le_two) _
      · rw [dualCoordSet_apply_of_ne q hpair]
        exact hq.2 a b hab

private lemma dualRowSum_dualCoordSet {m p : ℕ} (q : DualVar m p) {u v : Fin m}
    (huv : u ≠ v) (w : EuclideanSpace ℝ (Fin p)) (k : Fin m) :
    dualRowSum (dualCoordSet q u v w) k =
      if k = u then (dualRowSum q u - q u v) + w
      else if k = v then (dualRowSum q v + q u v) - w
      else dualRowSum q k := by
  rw [dualRowSum_def]
  by_cases hku : k = u
  · subst hku
    rw [ite_eq_left rfl, dualRowSum_def]
    have hsplit : ∀ f : Fin m → EuclideanSpace ℝ (Fin p),
        ∑ j : Fin m, f j = f v + ∑ j ∈ Finset.univ.erase v, f j :=
      fun f ↦ (Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)).symm
    rw [hsplit (fun j ↦ dualCoordSet q k v w k j - dualCoordSet q k v w j k),
      hsplit (fun j ↦ q k j - q j k)]
    have hv_term : dualCoordSet q k v w k v - dualCoordSet q k v w v k =
        w - q v k := by
      rw [dualCoordSet_apply_self,
        @dualCoordSet_apply_of_ne m p q k v v k (fun h ↦ huv (Prod.mk.inj h).2)]
    have herase : ∑ j ∈ Finset.univ.erase v,
        (dualCoordSet q k v w k j - dualCoordSet q k v w j k) =
        ∑ j ∈ Finset.univ.erase v, (q k j - q j k) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjv : j ≠ v := (Finset.mem_erase.1 hj).1
      rw [@dualCoordSet_apply_of_ne m p q k v k j (fun h ↦ hjv (Prod.mk.inj h).2),
        @dualCoordSet_apply_of_ne m p q k v j k (fun h ↦ huv (Prod.mk.inj h).2)]
    rw [hv_term, herase]; abel
  · rw [ite_eq_right hku]
    by_cases hkv : k = v
    · subst hkv
      rw [ite_eq_left rfl, dualRowSum_def]
      have hsplit : ∀ f : Fin m → EuclideanSpace ℝ (Fin p),
          ∑ j : Fin m, f j = f u + ∑ j ∈ Finset.univ.erase u, f j :=
        fun f ↦ (Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)).symm
      rw [hsplit (fun j ↦ dualCoordSet q u k w k j - dualCoordSet q u k w j k),
        hsplit (fun j ↦ q k j - q j k)]
      have hu_term : dualCoordSet q u k w k u - dualCoordSet q u k w u k =
          q k u - w := by
        rw [dualCoordSet_apply_self,
          @dualCoordSet_apply_of_ne m p q u k k u (fun h ↦ hku (Prod.mk.inj h).1)]
      have herase : ∑ j ∈ Finset.univ.erase u,
          (dualCoordSet q u k w k j - dualCoordSet q u k w j k) =
          ∑ j ∈ Finset.univ.erase u, (q k j - q j k) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hju : j ≠ u := (Finset.mem_erase.1 hj).1
        rw [@dualCoordSet_apply_of_ne m p q u k k j (fun h ↦ hku (Prod.mk.inj h).1),
          @dualCoordSet_apply_of_ne m p q u k j k (fun h ↦ hju (Prod.mk.inj h).1)]
      rw [hu_term, herase]; abel
    · rw [ite_eq_right hkv, dualRowSum_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [@dualCoordSet_apply_of_ne m p q u v k j (fun h ↦ hku (Prod.mk.inj h).1),
        @dualCoordSet_apply_of_ne m p q u v j k (fun h ↦ hkv (Prod.mk.inj h).2)]

/-- Exact quadratic representation of `dualSubproblemObj` along coordinate `(u, v)` (`u ≠ v`). -/
theorem dualSubproblemObj_dualCoordSet_sub_eq {m p : ℕ} {α : Fin m → ℝ}
    (hα : ∀ u, 0 < α u) (βHat : BlockVec m p) (q : DualVar m p) {u v : Fin m}
    (huv : u ≠ v) (w : EuclideanSpace ℝ (Fin p)) :
    dualSubproblemObj α βHat (dualCoordSet q u v w) -
      dualSubproblemObj α βHat (dualCoordSet q u v (dualCoordTarget α βHat q u v)) =
      ((α u + α v) / 2) * ‖w - dualCoordTarget α βHat q u v‖ ^ 2 := by
  let wStar := dualCoordTarget α βHat q u v
  let A := dualRowSum q u - q u v
  let B := dualRowSum q v + q u v
  have hsum_split : ∀ z : EuclideanSpace ℝ (Fin p),
      dualSubproblemObj α βHat (dualCoordSet q u v z) =
        ((α u / 2) * ‖A + z‖ ^ 2 - ⟪A + z, βHat u⟫_ℝ) +
        ((α v / 2) * ‖B - z‖ ^ 2 - ⟪B - z, βHat v⟫_ℝ) +
        ∑ k ∈ (Finset.univ.erase u).erase v,
          ((α k / 2) * ‖dualRowSum q k‖ ^ 2 - ⟪dualRowSum q k, βHat k⟫_ℝ) := by
    intro z
    rw [dualSubproblemObj_def]
    have hu_mem : u ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ u
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv_mem]
    rw [dualRowSum_dualCoordSet q huv z u, ite_eq_left rfl,
      dualRowSum_dualCoordSet q huv z v, ite_eq_right huv.symm, ite_eq_left rfl]
    have herase : ∑ k ∈ (Finset.univ.erase u).erase v,
        ((α k / 2) * ‖dualRowSum (dualCoordSet q u v z) k‖ ^ 2 -
          ⟪dualRowSum (dualCoordSet q u v z) k, βHat k⟫_ℝ) =
        ∑ k ∈ (Finset.univ.erase u).erase v,
          ((α k / 2) * ‖dualRowSum q k‖ ^ 2 - ⟪dualRowSum q k, βHat k⟫_ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkv : k ≠ v := (Finset.mem_erase.1 hk).1
      have hku : k ≠ u := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      rw [dualRowSum_dualCoordSet q huv z k, ite_eq_right hku, ite_eq_right hkv]
    rw [herase]; ring
  have htarget : (α u + α v) • wStar = α v • B + βHat u - α u • A - βHat v := by
    dsimp [wStar, A, B]
    rw [dualCoordTarget_def, smul_smul, mul_inv_cancel₀ (by linarith [hα u, hα v]), one_smul]
  have hwA : A + w = (A + wStar) + (w - wStar) := by abel
  have hwB : B - w = (B - wStar) - (w - wStar) := by abel
  rw [hsum_split w, hsum_split wStar]
  have hn1 : ‖A + w‖ ^ 2 = ‖A + wStar‖ ^ 2 + 2 * ⟪A + wStar, w - wStar⟫_ℝ + ‖w - wStar‖ ^ 2 := by
    rw [hwA, norm_add_sq_real]
  have hn2 : ‖B - w‖ ^ 2 = ‖B - wStar‖ ^ 2 - 2 * ⟪B - wStar, w - wStar⟫_ℝ + ‖w - wStar‖ ^ 2 := by
    rw [hwB, norm_sub_sq_real]
  have hi1 : ⟪A + w, βHat u⟫_ℝ = ⟪A + wStar, βHat u⟫_ℝ + ⟪w - wStar, βHat u⟫_ℝ := by
    rw [hwA, inner_add_left]
  have hi2 : ⟪B - w, βHat v⟫_ℝ = ⟪B - wStar, βHat v⟫_ℝ - ⟪w - wStar, βHat v⟫_ℝ := by
    rw [hwB, inner_sub_left]
  have hgrad0 : ⟪α u • (A + wStar) - α v • (B - wStar) - βHat u + βHat v, w - wStar⟫_ℝ = 0 := by
    have hvec : α u • (A + wStar) - α v • (B - wStar) - βHat u + βHat v =
        (α u + α v) • wStar - (α v • B + βHat u - α u • A - βHat v) := by module
    rw [hvec, htarget, sub_self, inner_zero_left]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at hgrad0
  rw [hn1, hn2, hi1, hi2]
  have hlin : α u * ⟪A + wStar, w - wStar⟫_ℝ - α v * ⟪B - wStar, w - wStar⟫_ℝ -
      ⟪w - wStar, βHat u⟫_ℝ + ⟪w - wStar, βHat v⟫_ℝ = 0 := by
    rw [inner_add_left A wStar, inner_sub_left B wStar, real_inner_comm (βHat u) (w - wStar),
      real_inner_comm (βHat v) (w - wStar)]
    linarith
  linear_combination hlin

/-- Variational coordinate optimality and quadratic decrease for `dualCoordUpdate` (`u ≠ v`). -/
theorem dualSubproblemObj_dualCoordUpdate_le {m p : ℕ} {α : Fin m → ℝ}
    (hα : ∀ u, 0 < α u) {lam : Fin m → Fin m → ℝ} (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    (βHat : BlockVec m p) (q : DualVar m p) {u v : Fin m} (huv : u ≠ v)
    {w : EuclideanSpace ℝ (Fin p)} (hw : ‖w‖ ≤ symWeight lam u v / 2) :
    dualSubproblemObj α βHat (dualCoordUpdate α βHat lam q u v) +
      ((α u + α v) / 2) * ‖w - dualCoordUpdate α βHat lam q u v u v‖ ^ 2 ≤
      dualSubproblemObj α βHat (dualCoordSet q u v w) := by
  let wStar := dualCoordTarget α βHat q u v
  let wProj := ballProj (symWeight lam u v / 2) wStar
  have hupd : dualCoordUpdate α βHat lam q u v = dualCoordSet q u v wProj := by
    rw [dualCoordUpdate_def, ite_eq_right huv]
  rw [hupd, dualCoordSet_apply_self]
  have h1 := dualSubproblemObj_dualCoordSet_sub_eq hα βHat q huv wProj
  have h2 := dualSubproblemObj_dualCoordSet_sub_eq hα βHat q huv w
  have hsq : ‖w - wStar‖ ^ 2 =
      ‖w - wProj‖ ^ 2 + 2 * ⟪w - wProj, wProj - wStar⟫_ℝ + ‖wProj - wStar‖ ^ 2 := by
    rw [show w - wStar = (w - wProj) + (wProj - wStar) by abel, norm_add_sq_real]
  have hvi := inner_sub_ballProj_nonpos (div_nonneg (symWeight_nonneg hlam u v) zero_le_two)
    wStar w hw
  have hvi' : 0 ≤ ⟪w - wProj, wProj - wStar⟫_ℝ := by
    have hneg : ⟪wStar - wProj, w - wProj⟫_ℝ = -⟪w - wProj, wProj - wStar⟫_ℝ := by
      rw [real_inner_comm, show wStar - wProj = -(wProj - wStar) by abel, inner_neg_right]
    linarith
  have hpos : 0 < (α u + α v) / 2 := half_pos (add_pos (hα u) (hα v))
  nlinarith

end CoordinateUpdate

/-! ### 4. Cyclic BCD sweep and finite-iteration termination (Theorem 4.2) -/

section CyclicBCD

/-- Ordered list of all off-diagonal category pairs `(u, v)` (`u ≠ v`). -/
noncomputable def offDiagPairList (m : ℕ) : List (Fin m × Fin m) :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun uv : Fin m × Fin m ↦ uv.1 ≠ uv.2)).toList

theorem mem_offDiagPairList {m : ℕ} {uv : Fin m × Fin m} :
    uv ∈ offDiagPairList m ↔ uv.1 ≠ uv.2 := by
  simp [offDiagPairList]

/-- One full cyclic BCD sweep over all off-diagonal pairs `(u, v)` (`Algorithm 2` inner loop). -/
noncomputable def bcdSweep {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (lam : Fin m → Fin m → ℝ) (q : DualVar m p) : DualVar m p :=
  (offDiagPairList m).foldl (fun acc uv ↦ dualCoordUpdate α βHat lam acc uv.1 uv.2) q

/-- Definitional unfolding of `bcdSweep`. -/
theorem bcdSweep_def {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (lam : Fin m → Fin m → ℝ) (q : DualVar m p) :
    bcdSweep α βHat lam q =
      (offDiagPairList m).foldl (fun acc uv ↦ dualCoordUpdate α βHat lam acc uv.1 uv.2) q := by rfl

/-- `k`-th outer iterate of cyclic BCD (`Algorithm 2`). -/
noncomputable def bcdIter {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (lam : Fin m → Fin m → ℝ) (q₀ : DualVar m p) (k : ℕ) : DualVar m p :=
  (bcdSweep α βHat lam)^[k] q₀

/-- Definitional unfolding of `bcdIter`. -/
theorem bcdIter_def {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    (lam : Fin m → Fin m → ℝ) (q₀ : DualVar m p) (k : ℕ) :
    bcdIter α βHat lam q₀ k = (bcdSweep α βHat lam)^[k] q₀ := by rfl

theorem bcdSweep_mem_dualFeasibleSet {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    {lam : Fin m → Fin m → ℝ} (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    {q : DualVar m p} (hq : q ∈ dualFeasibleSet lam) :
    bcdSweep α βHat lam q ∈ dualFeasibleSet lam := by
  rw [bcdSweep_def]
  induction offDiagPairList m generalizing q with
  | nil => exact hq
  | cons uv tl ih =>
    exact ih (dualCoordUpdate_mem_dualFeasibleSet α βHat hlam hq uv.1 uv.2)

theorem bcdIter_mem_dualFeasibleSet {m p : ℕ} (α : Fin m → ℝ) (βHat : BlockVec m p)
    {lam : Fin m → Fin m → ℝ} (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    {q₀ : DualVar m p} (hq₀ : q₀ ∈ dualFeasibleSet lam) (k : ℕ) :
    bcdIter α βHat lam q₀ k ∈ dualFeasibleSet lam := by
  induction k with
  | zero => exact hq₀
  | succ n ih =>
    rw [bcdIter_def, Function.iterate_succ_apply']
    exact bcdSweep_mem_dualFeasibleSet α βHat hlam ih

private lemma dualSubproblemObj_foldl_le {m p : ℕ} {α : Fin m → ℝ} (hα : ∀ u, 0 < α u)
    {lam : Fin m → Fin m → ℝ} (hlam : ∀ i j, i < j → 0 ≤ lam i j) (βHat : BlockVec m p)
    (L : List (Fin m × Fin m)) {q : DualVar m p} (hq : q ∈ dualFeasibleSet lam) :
    dualSubproblemObj α βHat
      (L.foldl (fun acc uv ↦ dualCoordUpdate α βHat lam acc uv.1 uv.2) q) ≤
      dualSubproblemObj α βHat q := by
  induction L generalizing q with
  | nil => exact le_rfl
  | cons uv tl ih =>
    have hupd_mem := dualCoordUpdate_mem_dualFeasibleSet α βHat hlam hq uv.1 uv.2
    have hstep_le : dualSubproblemObj α βHat (dualCoordUpdate α βHat lam q uv.1 uv.2) ≤
        dualSubproblemObj α βHat q := by
      by_cases huv : uv.1 = uv.2
      · rw [dualCoordUpdate_def, ite_eq_left huv]
      · have hset : dualCoordSet q uv.1 uv.2 (q uv.1 uv.2) = q := by
          ext a b i
          by_cases hpair : (a, b) = (uv.1, uv.2)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; simp
          · rw [dualCoordSet_apply_of_ne q hpair]
        have h1 := dualSubproblemObj_dualCoordUpdate_le hα hlam βHat q huv (hq.2 uv.1 uv.2 huv)
        rw [hset] at h1
        have hnonneg : 0 ≤ ((α uv.1 + α uv.2) / 2) *
            ‖q uv.1 uv.2 - dualCoordUpdate α βHat lam q uv.1 uv.2 uv.1 uv.2‖ ^ 2 := by
          positivity [hα uv.1, hα uv.2]
        linarith
    exact (ih hupd_mem).trans hstep_le

theorem dualSubproblemObj_bcdSweep_le {m p : ℕ} {α : Fin m → ℝ} (hα : ∀ u, 0 < α u)
    {lam : Fin m → Fin m → ℝ} (hlam : ∀ i j, i < j → 0 ≤ lam i j) (βHat : BlockVec m p)
    {q : DualVar m p} (hq : q ∈ dualFeasibleSet lam) :
    dualSubproblemObj α βHat (bcdSweep α βHat lam q) ≤ dualSubproblemObj α βHat q :=
  dualSubproblemObj_foldl_le hα hlam βHat (offDiagPairList m) hq

private lemma foldl_step_sq_le {m p : ℕ} {α : Fin m → ℝ} (hα : ∀ u, 0 < α u)
    {lam : Fin m → Fin m → ℝ} (hlam : ∀ i j, i < j → 0 ≤ lam i j) (βHat : BlockVec m p)
    (L : List (Fin m × Fin m)) {q : DualVar m p} (hq : q ∈ dualFeasibleSet lam)
    {uv : Fin m × Fin m} (huv_mem : uv ∈ L) (huv : uv.1 ≠ uv.2) :
    ∃ qStep ∈ dualFeasibleSet lam,
      ((α uv.1 + α uv.2) / 2) *
        ‖qStep uv.1 uv.2 - dualCoordUpdate α βHat lam qStep uv.1 uv.2 uv.1 uv.2‖ ^ 2 ≤
        dualSubproblemObj α βHat q -
          dualSubproblemObj α βHat
            (L.foldl (fun acc p' ↦ dualCoordUpdate α βHat lam acc p'.1 p'.2) q) := by
  induction L generalizing q with
  | nil => simp at huv_mem
  | cons hd tl ih =>
    have hhd_mem := dualCoordUpdate_mem_dualFeasibleSet α βHat hlam hq hd.1 hd.2
    have hhd_le := dualSubproblemObj_foldl_le hα hlam βHat [hd] hq
    simp only [List.foldl_cons, List.foldl_nil] at hhd_le ⊢
    rcases List.mem_cons.1 huv_mem with rfl | htl
    · refine ⟨q, hq, ?_⟩
      have hset : dualCoordSet q uv.1 uv.2 (q uv.1 uv.2) = q := by
        ext a b i
        by_cases hpair : (a, b) = (uv.1, uv.2)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; simp
        · rw [dualCoordSet_apply_of_ne q hpair]
      have h1 := dualSubproblemObj_dualCoordUpdate_le hα hlam βHat q huv (hq.2 uv.1 uv.2 huv)
      rw [hset] at h1
      have htail := dualSubproblemObj_foldl_le hα hlam βHat tl hhd_mem
      linarith
    · obtain ⟨qStep, hqStep_mem, hbound⟩ := ih hhd_mem htl
      exact ⟨qStep, hqStep_mem, by linarith⟩

private lemma bcdSweep_fixed_implies_isMinOn {m p : ℕ} {α : Fin m → ℝ} (hα : ∀ u, 0 < α u)
    {lam : Fin m → Fin m → ℝ} (hlam : ∀ i j, i < j → 0 ≤ lam i j) (βHat : BlockVec m p)
    {q : DualVar m p} (hq : q ∈ dualFeasibleSet lam)
    (hcoord : ∀ u v : Fin m, u ≠ v → dualCoordUpdate α βHat lam q u v = q) :
    IsMinOn (dualSubproblemObj α βHat) (dualFeasibleSet lam) q := by
  intro q' hq'
  have hvi : ∀ u v : Fin m, u ≠ v →
      ⟪α u • dualRowSum q u - α v • dualRowSum q v - βHat u + βHat v,
        q' u v - q u v⟫_ℝ ≥ 0 := by
    intro u v huv
    have h1 := dualSubproblemObj_dualCoordUpdate_le hα hlam βHat q huv (hq'.2 u v huv)
    rw [hcoord u v huv] at h1
    have hset0 : dualCoordSet q u v (q u v) = q := by
      ext a b i
      by_cases hpair : (a, b) = (u, v)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; simp
      · rw [dualCoordSet_apply_of_ne q hpair]
    have hq_exp := dualSubproblemObj_dualCoordSet_sub_eq hα βHat q huv (q' u v)
    have hq0_exp := dualSubproblemObj_dualCoordSet_sub_eq hα βHat q huv (q u v)
    rw [hset0] at hq0_exp
    let wStar := dualCoordTarget α βHat q u v
    have hsq_diff : ‖q' u v - wStar‖ ^ 2 - ‖q u v - wStar‖ ^ 2 =
        2 * ⟪q u v - wStar, q' u v - q u v⟫_ℝ + ‖q' u v - q u v‖ ^ 2 := by
      rw [show q' u v - wStar = (q u v - wStar) + (q' u v - q u v) by abel, norm_add_sq_real]
      ring
    have hpos : 0 < (α u + α v) / 2 := half_pos (add_pos (hα u) (hα v))
    have hquad_ge : ((α u + α v) / 2) * ‖q' u v - wStar‖ ^ 2 ≥
        ((α u + α v) / 2) * ‖q u v - wStar‖ ^ 2 +
          ((α u + α v) / 2) * ‖q' u v - q u v‖ ^ 2 := by
      linarith
    have hinner_ge : 0 ≤ ⟪q u v - wStar, q' u v - q u v⟫_ℝ := by nlinarith
    have htarget : (α u + α v) • wStar =
        α v • (dualRowSum q v + q u v) + βHat u - α u • (dualRowSum q u - q u v) - βHat v := by
      dsimp [wStar]
      rw [dualCoordTarget_def, smul_smul, mul_inv_cancel₀ (by linarith [hα u, hα v]), one_smul]
    have hvec : (α u + α v) • (q u v - wStar) =
        α u • dualRowSum q u - α v • dualRowSum q v - βHat u + βHat v := by
      rw [smul_sub, htarget]; module
    have hmul := mul_nonneg (by linarith [hα u, hα v] : 0 ≤ α u + α v) hinner_ge
    rw [← real_inner_smul_left, hvec] at hmul
    exact hmul
  have hsum_vi : 0 ≤ ∑ u : Fin m, ∑ v : Fin m,
      ⟪α u • dualRowSum q u - α v • dualRowSum q v - βHat u + βHat v,
        q' u v - q u v⟫_ℝ := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; rw [hq'.1 u, hq.1 u, sub_self, sub_self, inner_zero_right]
    · exact hvi u v huv
  have hgrad_id : ∑ u : Fin m, ∑ v : Fin m,
      ⟪α u • dualRowSum q u - α v • dualRowSum q v - βHat u + βHat v,
        q' u v - q u v⟫_ℝ =
      ∑ u : Fin m, ⟪α u • dualRowSum q u - βHat u, dualRowSum q' u - dualRowSum q u⟫_ℝ := by
    have h1 : ∀ u v : Fin m,
        ⟪α u • dualRowSum q u - α v • dualRowSum q v - βHat u + βHat v, q' u v - q u v⟫_ℝ =
        ⟪α u • dualRowSum q u - βHat u, q' u v - q u v⟫_ℝ -
          ⟪α v • dualRowSum q v - βHat v, q' u v - q u v⟫_ℝ := by
      intro u v
      have hvec : α u • dualRowSum q u - α v • dualRowSum q v - βHat u + βHat v =
          (α u • dualRowSum q u - βHat u) - (α v • dualRowSum q v - βHat v) := by abel
      rw [hvec, inner_sub_left]
    simp_rw [h1, Finset.sum_sub_distrib]
    have hswap : (∑ u : Fin m, ∑ v : Fin m, ⟪α v • dualRowSum q v - βHat v, q' u v - q u v⟫_ℝ) =
        ∑ u : Fin m, ∑ v : Fin m, ⟪α u • dualRowSum q u - βHat u, q' v u - q v u⟫_ℝ := by
      rw [Finset.sum_comm]
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib, dualRowSum_def, dualRowSum_def, ← Finset.sum_sub_distrib,
      inner_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← inner_sub_right]
    congr 1; abel
  rw [hgrad_id] at hsum_vi
  change dualSubproblemObj α βHat q ≤ dualSubproblemObj α βHat q'
  rw [dualSubproblemObj_def, dualSubproblemObj_def]
  have hdiff_obj :
      (∑ u : Fin m, ((α u / 2) * ‖dualRowSum q' u‖ ^ 2 - ⟪dualRowSum q' u, βHat u⟫_ℝ)) -
      (∑ u : Fin m, ((α u / 2) * ‖dualRowSum q u‖ ^ 2 - ⟪dualRowSum q u, βHat u⟫_ℝ)) =
      (∑ u : Fin m, ⟪α u • dualRowSum q u - βHat u, dualRowSum q' u - dualRowSum q u⟫_ℝ) +
        ∑ u : Fin m, (α u / 2) * ‖dualRowSum q' u - dualRowSum q u‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hnorm : ‖dualRowSum q' u‖ ^ 2 =
        ‖dualRowSum q u‖ ^ 2 + 2 * ⟪dualRowSum q u, dualRowSum q' u - dualRowSum q u⟫_ℝ +
          ‖dualRowSum q' u - dualRowSum q u‖ ^ 2 := by
      have hsum := norm_add_sq_real (dualRowSum q u) (dualRowSum q' u - dualRowSum q u)
      rwa [add_sub_cancel] at hsum
    rw [hnorm, real_inner_comm (βHat u) (dualRowSum q' u),
      real_inner_comm (βHat u) (dualRowSum q u)]
    simp only [inner_sub_left, real_inner_smul_left, inner_sub_right]
    ring
  have hquad_nonneg : 0 ≤ ∑ u : Fin m, (α u / 2) * ‖dualRowSum q' u - dualRowSum q u‖ ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ by positivity [hα u]
  linarith

private lemma isCompact_dualFeasibleSet {m p : ℕ} {lam : Fin m → Fin m → ℝ}
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) :
    IsCompact (dualFeasibleSet (p := p) lam) := by
  let R : ℝ := ∑ u : Fin m, ∑ v : Fin m, symWeight lam u v / 2
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    div_nonneg (symWeight_nonneg hlam u v) zero_le_two
  have hclosed : IsClosed (dualFeasibleSet (p := p) lam) := by
    have heq : dualFeasibleSet (p := p) lam =
        (⋂ u : Fin m, {q : DualVar m p | q u u = 0}) ∩
        (⋂ u : Fin m, ⋂ v : Fin m, ⋂ (_ : u ≠ v),
          {q : DualVar m p | ‖q u v‖ ≤ symWeight lam u v / 2}) := by
      ext q; simp [dualFeasibleSet_def]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun u ↦ isClosed_eq (by fun_prop) continuous_const)
      (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
        isClosed_le (by fun_prop) continuous_const)
  have hsub : dualFeasibleSet (p := p) lam ⊆ Metric.closedBall 0 R := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
    intro u
    rw [pi_norm_le_iff_of_nonneg hR_nonneg]
    intro v
    have hle : ‖q u v‖ ≤ symWeight lam u v / 2 := by
      by_cases huv : u = v
      · subst huv; simp [hq.1 u]
      · exact hq.2 u v huv
    exact hle.trans (le_trans (Finset.single_le_sum
      (fun b _ ↦ div_nonneg (symWeight_nonneg hlam u b) zero_le_two) (Finset.mem_univ v))
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        div_nonneg (symWeight_nonneg hlam a b) zero_le_two) (Finset.mem_univ u)))
  exact (ProperSpace.isCompact_closedBall (0 : DualVar m p) R).of_isClosed_subset hclosed hsub

/-- **Convergence of cyclic BCD**: the dual sequence `q^k = bcdIter α βHat lam q₀ k` converges in
objective to `-L_t(βStar)` and the primal iterates `β^{t+1}(q^k)` converge to `βStar`. -/
theorem tendsto_dualSubproblemObj_bcdIter {m p : ℕ} {α : Fin m → ℝ} (hα : ∀ u, 0 < α u)
    {lam : Fin m → Fin m → ℝ} (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    (βHat : BlockVec m p) {q₀ : DualVar m p} (hq₀ : q₀ ∈ dualFeasibleSet lam) :
    let βStar := exactProxGradMap α lam hα hlam βHat
    Tendsto (fun k ↦ dualSubproblemObj α βHat (bcdIter α βHat lam q₀ k)) atTop
      (𝓝 (-pvfSubproblem α lam βHat βStar)) ∧
      Tendsto (fun k ↦ primalFromDual α βHat (bcdIter α βHat lam q₀ k)) atTop (𝓝 βStar) := by
  intro βStar
  let q : ℕ → DualVar m p := bcdIter α βHat lam q₀
  have hq_mem : ∀ k, q k ∈ dualFeasibleSet lam := bcdIter_mem_dualFeasibleSet α βHat hlam hq₀
  have hant : Antitone (fun k ↦ dualSubproblemObj α βHat (q k)) :=
    antitone_nat_of_succ_le fun k ↦ by
      dsimp [q]
      rw [bcdIter_def, Function.iterate_succ_apply']
      exact dualSubproblemObj_bcdSweep_le hα hlam βHat (hq_mem k)
  have hlow : ∀ k, -pvfSubproblem α lam βHat βStar ≤ dualSubproblemObj α βHat (q k) := fun k ↦ by
    linarith [weak_duality_pvfSubproblem hα (hq_mem k) βHat βStar]
  let L : ℝ := ⨅ k : ℕ, dualSubproblemObj α βHat (q k)
  have hbddL : BddBelow (Set.range (fun k ↦ dualSubproblemObj α βHat (q k))) :=
    ⟨-pvfSubproblem α lam βHat βStar, fun _ ⟨k, hk⟩ ↦ hk ▸ hlow k⟩
  have hL : Tendsto (fun k ↦ dualSubproblemObj α βHat (q k)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hant hbddL
  have hdiff_zero : Tendsto (fun k ↦ dualSubproblemObj α βHat (q k) -
      dualSubproblemObj α βHat (q (k + 1))) atTop (𝓝 0) := by
    simpa using hL.sub (hL.comp (tendsto_add_atTop_nat 1))
  obtain ⟨qClust, hqClust_mem, φ, hφ_mono, hqClust_lim⟩ :=
    (isCompact_dualFeasibleSet hlam).tendsto_subseq hq_mem
  have hcoord_opt : ∀ u v : Fin m, u ≠ v → dualCoordUpdate α βHat lam qClust u v = qClust := by
    have hcont_upd : ∀ a b : Fin m,
        Continuous (fun z : DualVar m p ↦ dualCoordUpdate α βHat lam z a b) := by
      intro a b
      simp_rw [dualCoordUpdate_def]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]; exact continuous_id
      · simp only [ite_eq_right hab]
        have hproj_cont : Continuous
            (ballProj (E := EuclideanSpace ℝ (Fin p)) (symWeight lam a b / 2)) := by
          let r := symWeight lam a b / 2
          have hr : 0 ≤ r := div_nonneg (symWeight_nonneg hlam a b) zero_le_two
          by_cases hr0 : r = 0
          · have hev : ∀ y, ballProj r y = (0 : EuclideanSpace ℝ (Fin p)) := fun y ↦ by
              rw [ballProj_def, hr0]
              split_ifs with hle
              · exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg y))
              · simp
            rw [funext hev]; exact continuous_const
          · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
            have hev : ∀ y : EuclideanSpace ℝ (Fin p), ballProj r y = (r / max r ‖y‖) • y :=
              fun y ↦ by
                rw [ballProj_def]
                split_ifs with hle
                · rw [max_eq_left hle, div_self hr0, one_smul]
                · rw [max_eq_right (le_of_not_ge hle)]
            rw [funext hev]
            exact (continuous_const.div (continuous_const.max continuous_norm)
              (fun y ↦ (hr_pos.trans_le (le_max_left r ‖y‖)).ne')).smul continuous_id
        have htarg_cont : Continuous (fun z : DualVar m p ↦ dualCoordTarget α βHat z a b) := by
          dsimp [dualCoordTarget, dualRowSum]
          fun_prop
        have hset_cont : ∀ w : DualVar m p → EuclideanSpace ℝ (Fin p), Continuous w →
            Continuous (fun z : DualVar m p ↦ dualCoordSet z a b (w z)) := by
          intro w hw
          refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
          by_cases hpair : (i, j) = (a, b)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            simpa using hw
          · simp_rw [dualCoordSet_apply_of_ne _ hpair]
            fun_prop
        exact hset_cont _ (hproj_cont.comp htarg_cont)
    have hfoldl_mem : ∀ (L : List (Fin m × Fin m)) (qAcc : DualVar m p),
        qAcc ∈ dualFeasibleSet lam →
        L.foldl (fun acc uv ↦ dualCoordUpdate α βHat lam acc uv.1 uv.2) qAcc ∈
          dualFeasibleSet lam := by
      intro L
      induction L with
      | nil => exact fun _ h ↦ h
      | cons hd tl ihL =>
        intro qAcc hqAcc
        exact ihL _ (dualCoordUpdate_mem_dualFeasibleSet α βHat hlam hqAcc hd.1 hd.2)
    have hsub_diff : Tendsto (fun j ↦ dualSubproblemObj α βHat (q (φ j)) -
        dualSubproblemObj α βHat (q (φ j + 1))) atTop (𝓝 0) :=
      hdiff_zero.comp hφ_mono.tendsto_atTop
    have hprefix_fixed : ∀ k ≤ (offDiagPairList m).length,
        ((offDiagPairList m).take k).foldl
          (fun acc uv ↦ dualCoordUpdate α βHat lam acc uv.1 uv.2) qClust = qClust := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < (offDiagPairList m).length := Nat.lt_of_succ_le hk
        let uv := (offDiagPairList m)[k]
        have huv_mem : uv ∈ offDiagPairList m := List.getElem_mem hk_lt
        have huv : uv.1 ≠ uv.2 := mem_offDiagPairList.1 huv_mem
        let prefixOp : DualVar m p → DualVar m p := fun z ↦
          ((offDiagPairList m).take k).foldl
            (fun acc p' ↦ dualCoordUpdate α βHat lam acc p'.1 p'.2) z
        have hcont_prefix : Continuous prefixOp := by
          dsimp [prefixOp]
          induction (offDiagPairList m).take k with
          | nil => exact continuous_id
          | cons hd tl ihtl => exact ihtl.comp (hcont_upd hd.1 hd.2)
        have hprefix_step : ∀ j,
            ((α uv.1 + α uv.2) / 2) *
              ‖prefixOp (q (φ j)) uv.1 uv.2 -
                dualCoordUpdate α βHat lam (prefixOp (q (φ j))) uv.1 uv.2 uv.1 uv.2‖ ^ 2 ≤
              dualSubproblemObj α βHat (q (φ j)) - dualSubproblemObj α βHat (q (φ j + 1)) := by
          intro j
          have hsucc : q (φ j + 1) = bcdSweep α βHat lam (q (φ j)) := by
            change bcdIter α βHat lam q₀ (φ j + 1) =
              bcdSweep α βHat lam (bcdIter α βHat lam q₀ (φ j))
            rw [bcdIter_def, Function.iterate_succ_apply', ← bcdIter_def]
          rw [hsucc, bcdSweep_def]
          have hsplit_list : offDiagPairList m =
              (offDiagPairList m).take k ++ uv :: (offDiagPairList m).drop (k + 1) := by
            have h1 := List.take_append_drop k (offDiagPairList m)
            have h2 := List.drop_eq_getElem_cons hk_lt
            rw [h2] at h1
            exact h1.symm
          rw [hsplit_list, List.foldl_append, List.foldl_cons]
          have hpref_mem : prefixOp (q (φ j)) ∈ dualFeasibleSet lam :=
            hfoldl_mem ((offDiagPairList m).take k) (q (φ j)) (hq_mem (φ j))
          have hupd_mem := dualCoordUpdate_mem_dualFeasibleSet α βHat hlam hpref_mem uv.1 uv.2
          have h1 := dualSubproblemObj_foldl_le hα hlam βHat ((offDiagPairList m).take k)
            (hq_mem (φ j))
          have h2 := dualSubproblemObj_foldl_le hα hlam βHat ((offDiagPairList m).drop (k + 1))
            hupd_mem
          have h3 := dualSubproblemObj_dualCoordUpdate_le hα hlam βHat (prefixOp (q (φ j))) huv
            (hpref_mem.2 uv.1 uv.2 huv)
          have hset : dualCoordSet (prefixOp (q (φ j))) uv.1 uv.2 (prefixOp (q (φ j)) uv.1 uv.2) =
              prefixOp (q (φ j)) := by
            ext a b i
            by_cases hpair : (a, b) = (uv.1, uv.2)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; simp
            · rw [dualCoordSet_apply_of_ne _ hpair]
          rw [hset] at h3
          change dualSubproblemObj α βHat (prefixOp (q (φ j))) ≤
            dualSubproblemObj α βHat (q (φ j)) at h1
          linarith
        have hlim_step : Tendsto (fun j ↦ ((α uv.1 + α uv.2) / 2) *
            ‖prefixOp (q (φ j)) uv.1 uv.2 -
              dualCoordUpdate α βHat lam (prefixOp (q (φ j))) uv.1 uv.2 uv.1 uv.2‖ ^ 2)
            atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub_diff
            (fun j ↦ by positivity [hα uv.1, hα uv.2]) hprefix_step
        have hcont_norm_step : Continuous (fun z : DualVar m p ↦ ((α uv.1 + α uv.2) / 2) *
            ‖prefixOp z uv.1 uv.2 -
              dualCoordUpdate α βHat lam (prefixOp z) uv.1 uv.2 uv.1 uv.2‖ ^ 2) := by
          have h1 : Continuous (fun z : DualVar m p ↦ prefixOp z uv.1 uv.2) :=
            (continuous_apply uv.2).comp ((continuous_apply uv.1).comp hcont_prefix)
          have h2 : Continuous (fun z : DualVar m p ↦
              dualCoordUpdate α βHat lam (prefixOp z) uv.1 uv.2 uv.1 uv.2) :=
            (continuous_apply uv.2).comp ((continuous_apply uv.1).comp
              ((hcont_upd uv.1 uv.2).comp hcont_prefix))
          exact continuous_const.mul ((h1.sub h2).norm.pow 2)
        have hzero_val : ((α uv.1 + α uv.2) / 2) *
            ‖prefixOp qClust uv.1 uv.2 -
              dualCoordUpdate α βHat lam (prefixOp qClust) uv.1 uv.2 uv.1 uv.2‖ ^ 2 = 0 :=
          tendsto_nhds_unique (hcont_norm_step.continuousAt.tendsto.comp hqClust_lim) hlim_step
        have hih := ih hk_lt.le
        change prefixOp qClust = qClust at hih
        rw [hih] at hzero_val
        have hpos : 0 < (α uv.1 + α uv.2) / 2 := half_pos (add_pos (hα uv.1) (hα uv.2))
        have hnorm0 : ‖qClust uv.1 uv.2 -
            dualCoordUpdate α βHat lam qClust uv.1 uv.2 uv.1 uv.2‖ ^ 2 = 0 :=
          (mul_eq_zero.1 hzero_val).resolve_left hpos.ne'
        have hcoord_eq : dualCoordUpdate α βHat lam qClust uv.1 uv.2 uv.1 uv.2 = qClust uv.1 uv.2 :=
          (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0))).symm
        have hupd_eq : dualCoordUpdate α βHat lam qClust uv.1 uv.2 = qClust := by
          ext a b i
          by_cases hpair : (a, b) = (uv.1, uv.2)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact congrArg (· i) hcoord_eq
          · rw [dualCoordUpdate_def, ite_eq_right huv, dualCoordSet_apply_of_ne qClust hpair]
        rw [List.take_succ_eq_append_getElem hk_lt, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        change dualCoordUpdate α βHat lam (prefixOp qClust) uv.1 uv.2 = qClust
        rw [hih, hupd_eq]
    intro u v huv
    obtain ⟨k, hk_lt, hget⟩ := List.mem_iff_getElem.1 ((mem_offDiagPairList (uv := (u, v))).2 huv)
    have h1 := hprefix_fixed (k + 1) hk_lt
    rw [List.take_succ_eq_append_getElem hk_lt, List.foldl_append, List.foldl_cons,
      List.foldl_nil, hget, hprefix_fixed k hk_lt.le] at h1
    exact h1
  have hmin_clust : IsMinOn (dualSubproblemObj α βHat) (dualFeasibleSet lam) qClust :=
    bcdSweep_fixed_implies_isMinOn hα hlam βHat hqClust_mem hcoord_opt
  obtain ⟨qStar, hqStar_mem, hqStar_eq⟩ := exists_dual_eq_neg_pvfSubproblem hα hlam βHat
  have hclust_le : dualSubproblemObj α βHat qClust ≤ -pvfSubproblem α lam βHat βStar := by
    have h1 : dualSubproblemObj α βHat qClust ≤ dualSubproblemObj α βHat qStar :=
      hmin_clust hqStar_mem
    dsimp only [βStar] at h1 ⊢
    linarith [h1, hqStar_eq]
  have hcont_dual : Continuous (dualSubproblemObj α βHat) := by
    rw [show dualSubproblemObj α βHat = fun q ↦
      ∑ u : Fin m, ((α u / 2) * ‖∑ v : Fin m, (q u v - q v u)‖ ^ 2 -
        ⟪∑ v : Fin m, (q u v - q v u), βHat u⟫_ℝ) from funext fun q ↦ by
      simp only [dualSubproblemObj_def, dualRowSum_def]]
    fun_prop
  have hsub_lim : Tendsto (fun j ↦ dualSubproblemObj α βHat (q (φ j))) atTop
      (𝓝 (dualSubproblemObj α βHat qClust)) :=
    hcont_dual.continuousAt.tendsto.comp hqClust_lim
  have hL_eq_clust : L = dualSubproblemObj α βHat qClust :=
    tendsto_nhds_unique (hL.comp hφ_mono.tendsto_atTop) hsub_lim
  have hL_eq : L = -pvfSubproblem α lam βHat βStar :=
    le_antisymm (hL_eq_clust ▸ hclust_le)
      (ge_of_tendsto hL (Eventually.of_forall hlow))
  have hdual_lim : Tendsto (fun k ↦ dualSubproblemObj α βHat (q k)) atTop
      (𝓝 (-pvfSubproblem α lam βHat βStar)) := hL_eq ▸ hL
  refine ⟨hdual_lim, ?_⟩
  have hquad_lim : Tendsto (fun k ↦
      ∑ u : Fin m, (2 * α u)⁻¹ * ‖βStar u - primalFromDual α βHat (q k) u‖ ^ 2)
      atTop (𝓝 0) := by
    have hgap_lim : Tendsto (fun k ↦
        pvfSubproblem α lam βHat βStar + dualSubproblemObj α βHat (q k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := pvfSubproblem α lam βHat βStar)).add hdual_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap_lim
      (fun k ↦ Finset.sum_nonneg fun u _ ↦ by positivity [hα u]) (fun k ↦ ?_)
    have h1 := pvfSubproblem_add_dualSubproblemObj_eq hα lam βHat βStar (q k)
    have h2 : ∑ u : Fin m, ∑ v : Fin m, ⟪q k u v, βStar u - βStar v⟫_ℝ ≤ pairPenalty lam βStar := by
      rw [pairPenalty_eq_half_sum_symWeight, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases huv : u = v
      · subst huv; simp
      · calc ⟪q k u v, βStar u - βStar v⟫_ℝ ≤ ‖q k u v‖ * ‖βStar u - βStar v‖ :=
              real_inner_le_norm _ _
          _ ≤ (symWeight lam u v / 2) * ‖βStar u - βStar v‖ :=
              mul_le_mul_of_nonneg_right ((hq_mem k).2 u v huv) (norm_nonneg _)
          _ = (1 / 2 : ℝ) * (symWeight lam u v * ‖βStar u - βStar v‖) := by ring
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_sum_lim : Tendsto (fun k ↦
      ∑ u : Fin m, ‖primalFromDual α βHat (q k) u - βStar u‖ ^ 2) atTop (𝓝 0) := by
    have hterm_lim : ∀ u : Fin m, Tendsto (fun k ↦
        ‖primalFromDual α βHat (q k) u - βStar u‖ ^ 2) atTop (𝓝 0) := fun u ↦ by
      have htu : Tendsto (fun k ↦
          (2 * α u)⁻¹ * ‖primalFromDual α βHat (q k) u - βStar u‖ ^ 2) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hquad_lim
          (fun k ↦ by positivity [hα u]) (fun k ↦ ?_)
        rw [norm_sub_rev]
        exact Finset.single_le_sum (f := fun v ↦ (2 * α v)⁻¹ *
          ‖βStar v - primalFromDual α βHat (q k) v‖ ^ 2)
          (fun v _ ↦ by positivity [hα v]) (Finset.mem_univ u)
      have htu' : (fun k ↦
          (2 * α u) * ((2 * α u)⁻¹ * ‖primalFromDual α βHat (q k) u - βStar u‖ ^ 2)) =
          fun k ↦ ‖primalFromDual α βHat (q k) u - βStar u‖ ^ 2 := by
        funext k; field_simp [(hα u).ne']
      exact htu' ▸ (htu.const_mul (2 * α u)).trans_eq (by simp)
    simpa using tendsto_finsetSum Finset.univ fun u _ ↦ hterm_lim u
  have hnorm_sq : (fun k ↦ ‖primalFromDual α βHat (q k) - βStar‖ ^ 2) =
      fun k ↦ ∑ u : Fin m, ‖primalFromDual α βHat (q k) u - βStar u‖ ^ 2 := by
    funext k; rw [PiLp.norm_sq_eq_of_L2]; rfl
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (‖primalFromDual α βHat (q k) - βStar‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (hnorm_sq ▸ hsq_sum_lim)
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt_lim

/-- **Theorem 4.2 (finite-iteration termination of cyclic BCD)**:
Suppose `β^t ≠ S_t(β^t)` (i.e., `βCurr ≠ exactProxGradMap α lam hα hlam βHat` where
`βHat_u = βCurr_u - α_u G_u`), `τ > 0`, and `q₀ ∈ dualFeasibleSet lam`. Then there exists a finite
iteration count `K : ℕ` such that for every `k ≥ K`, the cyclic BCD iterate
`q_k = bcdIter α βHat lam q₀ k` satisfies both:
1. the sufficient stopping criterion Eq. `(15)`, and
2. the inexact proximal gradient relative accuracy criterion Eq. `(12)`
   (`IsInexactProxGradStep G α lam hα hlam τ βCurr (primalFromDual α βHat q_k)`). -/
theorem thm_opt_ls_sub {m p : ℕ} (G : BlockVec m p → BlockVec m p)
    (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ) (hα : ∀ u, 0 < α u)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) {τ : ℝ} (hτ : 0 < τ)
    (βCurr : BlockVec m p) {q₀ : DualVar m p} (hq₀ : q₀ ∈ dualFeasibleSet lam)
    (hne : let βHat := WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u)
      βCurr ≠ exactProxGradMap α lam hα hlam βHat) :
    let βHat := WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u)
    ∃ K : ℕ, ∀ k ≥ K,
      let q_k := bcdIter α βHat lam q₀ k
      let βNext := primalFromDual α βHat q_k
      (pvfSubproblem α lam βHat βNext + dualSubproblemObj α βHat q_k ≤
        τ * (pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βNext)) ∧
      IsInexactProxGradStep G α lam hα hlam τ βCurr βNext := by
  intro βHat
  dsimp only [βHat] at hne
  set βStar := exactProxGradMap α lam hα hlam βHat
  have hstrict_dec : pvfSubproblem α lam βHat βStar < pvfSubproblem α lam βHat βCurr := by
    have hq_grow := pvfSubproblem_add_quad_le α lam hα hlam βHat βCurr
    have hpos_quad : 0 < ∑ u : Fin m, (2 * α u)⁻¹ * ‖βCurr u - βStar u‖ ^ 2 := by
      have hex_u : ∃ u : Fin m, βCurr u ≠ βStar u := by
        by_contra hall
        push Not at hall
        exact hne (PiLp.ext fun u ↦ hall u)
      obtain ⟨u₀, hu₀⟩ := hex_u
      have hterm_pos : 0 < (2 * α u₀)⁻¹ * ‖βCurr u₀ - βStar u₀‖ ^ 2 :=
        mul_pos (inv_pos.2 (mul_pos two_pos (hα u₀)))
          (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hu₀)))
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun v _ ↦
          mul_nonneg (inv_nonneg.2 (mul_nonneg two_pos.le (hα v).le))
            (sq_nonneg ‖βCurr v - βStar v‖))
          (Finset.mem_univ u₀))
    linarith
  obtain ⟨hdual_lim, hprimal_lim⟩ := tendsto_dualSubproblemObj_bcdIter hα hlam βHat hq₀
  have hobj_lim : Tendsto
      (fun k ↦ pvfSubproblem α lam βHat (primalFromDual α βHat (bcdIter α βHat lam q₀ k)))
      atTop (𝓝 (pvfSubproblem α lam βHat βStar)) :=
    (continuous_pvfSubproblem α lam βHat).continuousAt.tendsto.comp hprimal_lim
  have hgap_lim : Tendsto (fun k ↦
      (pvfSubproblem α lam βHat (primalFromDual α βHat (bcdIter α βHat lam q₀ k)) +
        dualSubproblemObj α βHat (bcdIter α βHat lam q₀ k)) -
      τ * (pvfSubproblem α lam βHat βCurr -
        pvfSubproblem α lam βHat (primalFromDual α βHat (bcdIter α βHat lam q₀ k))))
      atTop (𝓝 (-τ * (pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βStar))) := by
    have h1 := (hobj_lim.add hdual_lim).sub
      ((tendsto_const_nhds (x := τ)).mul
        ((tendsto_const_nhds (x := pvfSubproblem α lam βHat βCurr)).sub hobj_lim))
    have hlim_eq : (pvfSubproblem α lam βHat βStar + -pvfSubproblem α lam βHat βStar) -
        τ * (pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βStar) =
        -τ * (pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βStar) := by
      have hz : pvfSubproblem α lam βHat βStar + -pvfSubproblem α lam βHat βStar = 0 :=
        add_neg_cancel _
      rw [hz, zero_sub, neg_mul]
    exact hlim_eq ▸ h1
  have hneg_lim : -τ * (pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βStar) < 0 := by
    nlinarith
  have hev := (tendsto_order.1 hgap_lim).2 0 hneg_lim
  rw [eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  refine ⟨K, fun k hk ↦ ?_⟩
  have hstop : pvfSubproblem α lam βHat (primalFromDual α βHat (bcdIter α βHat lam q₀ k)) +
      dualSubproblemObj α βHat (bcdIter α βHat lam q₀ k) ≤
      τ * (pvfSubproblem α lam βHat βCurr -
        pvfSubproblem α lam βHat (primalFromDual α βHat (bcdIter α βHat lam q₀ k))) := by
    linarith [hK k hk]
  exact ⟨hstop, sufficient_stopping_implies_inexact_step G α lam hα hlam
    (bcdIter_mem_dualFeasibleSet α βHat hlam hq₀ k) hstop⟩

end CyclicBCD

end Papers.arxiv_2511_06542
