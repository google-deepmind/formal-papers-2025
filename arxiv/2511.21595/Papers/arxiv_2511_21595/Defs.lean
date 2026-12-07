module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bernardi, Antonio Canale, Marco
   Stefanucci, "Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
   Penalties", arXiv:2511.21595 (v3), https://arxiv.org/abs/2511.21595. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Finset.Sort

import Mathlib.Topology.Order.Compact

/-!
# Penalized Regression Objectives, Estimators, KKT Conditions, and Active-Set Geometry

Core definitions, convex-analytic variational characterizations, norm bounds, Lipschitz
perturbation estimates, and active-set submatrix infrastructure for Adaptive Lasso, Group Lasso,
and Adaptive Group Lasso regression models over finite-dimensional real design matrices. All
results are proved under standard Lean axioms.

## Main declarations

- `vecNorm`, `GroupIdx`, `groupSlice`, `singletonGroupEquiv`: Euclidean $\ell_2$ norm, grouped
  predictor index sigma type, per-group slice, and singleton-group equivalence with `Fin p`.
- `adaLassoObj`, `groupLassoObj`, `groupLassoObj_singleton_eq_adaLassoObj`: weighted $\ell_1$ and
  grouped $\ell_2$ penalized least-squares objectives and their singleton-group identification.
- `exists_pos_mul_vecNorm_sq_le_mulVec_sq`, `exists_isMinOn_groupLassoObj`,
  `exists_isMinOn_adaLassoObj`, `eq_of_isMinOn_groupLassoObj`, `eq_of_isMinOn_adaLassoObj`:
  full-column-rank coercivity, global minimizer existence, and strict uniqueness.
- `groupLassoEst`, `groupLassoFitted`, `adaLassoEst`, `adaLassoFitted`, `adaLassoAdaptiveEst`,
  `adaLassoAdaptiveFitted`, `adaGroupLassoEst`, `adaGroupLassoFitted`: fixed-weight and
  data-dependent adaptive penalized estimators and fitted maps, with $\gamma = 0$ OLS bridges.
- `IsGroupLassoKKT`, `IsAdaLassoKKT`, `isMinOn_groupLassoObj_iff_kkt`,
  `isMinOn_adaLassoObj_iff_kkt`: Karush--Kuhn--Tucker subgradient optimality equivalences.
- `groupLassoEst_variational_bound`, `exists_lipschitz_groupLassoEst`,
  `exists_lipschitz_adaLassoEst`: residual/fitted bounds, variational perturbation inequality, and
  joint Lipschitz bounds in $(y, \gamma, w)$.
- `adaLassoActiveSet`, `activeOrderIso`, `activeDesignSubmatrix`, `groupActiveVars`,
  `groupActiveSet`, `ActiveGroupIdx`, `groupActiveDesign`, `IsRegularAdaLasso`,
  `IsRegularGroupLasso`: active index sets, sorted order isomorphism, full-rank active
  submatrices, and non-transition strict dual-slack regularity predicates.
-/

public section

namespace Papers.arxiv_2511_21595

open scoped Matrix

/-! ### 1. Euclidean Vector Norm Helper and Grouped Predictor Indexing -/

/-- Euclidean $\ell_2$ norm $\lVert v \rVert_2$ of `v : κ → ℝ` via `WithLp.toLp 2 v`. -/
noncomputable def vecNorm {κ : Type*} [Fintype κ] (v : κ → ℝ) : ℝ := ‖WithLp.toLp 2 v‖

theorem vecNorm_def {κ : Type*} [Fintype κ] :
    (vecNorm : (κ → ℝ) → ℝ) = fun v ↦ ‖WithLp.toLp 2 v‖ := by rfl

@[simp, grind =]
theorem vecNorm_apply {κ : Type*} [Fintype κ] (v : κ → ℝ) : vecNorm v = ‖WithLp.toLp 2 v‖ := by
  rfl

theorem vecNorm_nonneg {κ : Type*} [Fintype κ] (v : κ → ℝ) : 0 ≤ vecNorm v :=
  norm_nonneg (WithLp.toLp 2 v)

theorem vecNorm_zero {κ : Type*} [Fintype κ] : vecNorm (0 : κ → ℝ) = 0 := by simp

theorem vecNorm_eq_zero_iff {κ : Type*} [Fintype κ] {v : κ → ℝ} : vecNorm v = 0 ↔ v = 0 := by
  rw [vecNorm_apply, norm_eq_zero]; exact WithLp.toLp_eq_zero 2

theorem vecNorm_pos_iff {κ : Type*} [Fintype κ] {v : κ → ℝ} : 0 < vecNorm v ↔ v ≠ 0 := by
  rw [vecNorm_apply, norm_pos_iff, ne_eq]; exact not_congr (WithLp.toLp_eq_zero 2)

theorem vecNorm_sq {κ : Type*} [Fintype κ] (v : κ → ℝ) : vecNorm v ^ 2 = ∑ k : κ, v k ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)

theorem vecNorm_neg {κ : Type*} [Fintype κ] (v : κ → ℝ) : vecNorm (-v) = vecNorm v := by
  rw [vecNorm_apply, vecNorm_apply, WithLp.toLp_neg, norm_neg]

theorem vecNorm_smul {κ : Type*} [Fintype κ] (c : ℝ) (v : κ → ℝ) :
    vecNorm (c • v) = |c| * vecNorm v := by
  rw [vecNorm_apply, vecNorm_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem vecNorm_add_le {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  rw [vecNorm_apply, vecNorm_apply, vecNorm_apply, WithLp.toLp_add]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem vecNorm_sub_le {κ : Type*} [Fintype κ] (u v w : κ → ℝ) :
    vecNorm (u - w) ≤ vecNorm (u - v) + vecNorm (v - w) := by
  rw [show u - w = (u - v) + (v - w) by abel]; exact vecNorm_add_le (u - v) (v - w)

theorem vecNorm_sub_comm {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    vecNorm (u - v) = vecNorm (v - u) := by rw [← neg_sub v u, vecNorm_neg]

theorem abs_vecNorm_sub_vecNorm_le {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    |vecNorm u - vecNorm v| ≤ vecNorm (u - v) := by
  rw [vecNorm_apply, vecNorm_apply, vecNorm_apply, WithLp.toLp_sub]
  exact abs_norm_sub_norm_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem abs_dotProduct_le_vecNorm_mul_vecNorm {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  have hsq : |u ⬝ᵥ v| ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  nlinarith [abs_nonneg (u ⬝ᵥ v), mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)]

theorem dotProduct_le_vecNorm_mul_vecNorm {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    u ⬝ᵥ v ≤ vecNorm u * vecNorm v :=
  (le_abs_self (u ⬝ᵥ v)).trans (abs_dotProduct_le_vecNorm_mul_vecNorm u v)

theorem dotProduct_self_eq_vecNorm_sq {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    v ⬝ᵥ v = vecNorm v ^ 2 := by
  rw [vecNorm_sq, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ (sq (v k)).symm

theorem vecNorm_fin_one (v : Fin 1 → ℝ) : vecNorm v = |v 0| := by
  have hsq : vecNorm v ^ 2 = |v 0| ^ 2 := by rw [vecNorm_sq, Fin.sum_univ_one, sq_abs]
  exact (sq_eq_sq₀ (vecNorm_nonneg v) (abs_nonneg (v 0))).mp hsq

theorem olsObjective_eq_vecNorm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    ProbabilityTheory.olsObjective X y β = vecNorm (y - X *ᵥ β) ^ 2 := by
  rw [ProbabilityTheory.olsObjective_def, vecNorm_sq]; rfl

/-- Grouped predictor index sigma type for `G` groups of sizes `nGroup : Fin G → ℕ`. -/
abbrev GroupIdx {G : ℕ} (nGroup : Fin G → ℕ) : Type := Σ g : Fin G, Fin (nGroup g)

/-- Coordinate slice $\beta_g \in \mathbb{R}^{n_g}$ of `β : GroupIdx nGroup → ℝ` on group `g`. -/
def groupSlice {G : ℕ} {nGroup : Fin G → ℕ} (β : GroupIdx nGroup → ℝ) (g : Fin G) :
    Fin (nGroup g) → ℝ := fun k ↦ β ⟨g, k⟩

theorem groupSlice_def {G : ℕ} {nGroup : Fin G → ℕ} (β : GroupIdx nGroup → ℝ) (g : Fin G) :
    groupSlice β g = fun k ↦ β ⟨g, k⟩ := by rfl

@[simp, grind =]
theorem groupSlice_apply {G : ℕ} {nGroup : Fin G → ℕ} (β : GroupIdx nGroup → ℝ)
    (g : Fin G) (k : Fin (nGroup g)) : groupSlice β g k = β ⟨g, k⟩ := by rfl

theorem groupSlice_zero {G : ℕ} {nGroup : Fin G → ℕ} (g : Fin G) :
    groupSlice (0 : GroupIdx nGroup → ℝ) g = 0 := by rfl

theorem groupSlice_add {G : ℕ} {nGroup : Fin G → ℕ} (u v : GroupIdx nGroup → ℝ) (g : Fin G) :
    groupSlice (u + v) g = groupSlice u g + groupSlice v g := by rfl

theorem groupSlice_neg {G : ℕ} {nGroup : Fin G → ℕ} (u : GroupIdx nGroup → ℝ) (g : Fin G) :
    groupSlice (-u) g = -groupSlice u g := by rfl

theorem groupSlice_sub {G : ℕ} {nGroup : Fin G → ℕ} (u v : GroupIdx nGroup → ℝ) (g : Fin G) :
    groupSlice (u - v) g = groupSlice u g - groupSlice v g := by rfl

theorem groupSlice_smul {G : ℕ} {nGroup : Fin G → ℕ} (c : ℝ) (u : GroupIdx nGroup → ℝ)
    (g : Fin G) : groupSlice (c • u) g = c • groupSlice u g := by rfl

theorem ext_groupSlice {G : ℕ} {nGroup : Fin G → ℕ} {u v : GroupIdx nGroup → ℝ}
    (h : ∀ g : Fin G, groupSlice u g = groupSlice v g) : u = v := by
  ext ⟨g, k⟩; exact congrFun (h g) k

theorem dotProduct_eq_sum_groupSlice {G : ℕ} {nGroup : Fin G → ℕ}
    (u v : GroupIdx nGroup → ℝ) : u ⬝ᵥ v = ∑ g : Fin G, groupSlice u g ⬝ᵥ groupSlice v g := by
  simp only [dotProduct, groupSlice_apply]
  exact Fintype.sum_sigma (f := fun idx : GroupIdx nGroup ↦ u idx * v idx)

theorem vecNorm_sq_eq_sum_groupSlice {G : ℕ} {nGroup : Fin G → ℕ} (β : GroupIdx nGroup → ℝ) :
    vecNorm β ^ 2 = ∑ g : Fin G, vecNorm (groupSlice β g) ^ 2 := by
  simp_rw [vecNorm_sq, groupSlice_apply]
  exact Fintype.sum_sigma (f := fun idx : GroupIdx nGroup ↦ β idx ^ 2)

theorem vecNorm_groupSlice_le {G : ℕ} {nGroup : Fin G → ℕ} (β : GroupIdx nGroup → ℝ)
    (g : Fin G) : vecNorm (groupSlice β g) ≤ vecNorm β := by
  have hsq : vecNorm (groupSlice β g) ^ 2 ≤ vecNorm β ^ 2 := by
    rw [vecNorm_sq_eq_sum_groupSlice]
    exact Finset.single_le_sum (fun g' _ ↦ sq_nonneg (vecNorm (groupSlice β g')))
      (Finset.mem_univ g)
  nlinarith [vecNorm_nonneg (groupSlice β g), vecNorm_nonneg β]

/-- Canonical equivalence between singleton-group indices `GroupIdx (fun _ ↦ 1)` and `Fin p`. -/
def singletonGroupEquiv (p : ℕ) : GroupIdx (fun _ : Fin p ↦ 1) ≃ Fin p where
  toFun idx := idx.1
  invFun j := ⟨j, 0⟩
  left_inv := fun ⟨j, k⟩ ↦ congrArg (Sigma.mk j) (Subsingleton.elim 0 k)
  right_inv _ := rfl

@[simp, grind =]
theorem singletonGroupEquiv_apply (p : ℕ) (idx : GroupIdx (fun _ : Fin p ↦ 1)) :
    singletonGroupEquiv p idx = idx.1 := by rfl

@[simp, grind =]
theorem singletonGroupEquiv_symm_apply (p : ℕ) (j : Fin p) :
    (singletonGroupEquiv p).symm j = ⟨j, 0⟩ := by rfl

/-! ### 2. Penalized Regression Objectives -/

section Objectives

variable {n p G : ℕ} {nGroup : Fin G → ℕ}

/-- Weighted $\ell_1$ penalized least-squares objective for Lasso and Adaptive Lasso. -/
noncomputable def adaLassoObj (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin p → ℝ) (β : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ProbabilityTheory.olsObjective X y β + γ * ∑ j : Fin p, w j * |β j|

theorem adaLassoObj_def (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ) (w : Fin p → ℝ) :
    adaLassoObj X y γ w = fun β ↦
      (1 / 2 : ℝ) * ProbabilityTheory.olsObjective X y β + γ * ∑ j : Fin p, w j * |β j| := by rfl

@[simp, grind =]
theorem adaLassoObj_apply (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin p → ℝ) (β : Fin p → ℝ) :
    adaLassoObj X y γ w β =
      (1 / 2 : ℝ) * ProbabilityTheory.olsObjective X y β + γ * ∑ j : Fin p, w j * |β j| := by rfl

/-- Weighted grouped $\ell_2$ penalized least-squares objective for Group Lasso and Adaptive Group
Lasso. -/
noncomputable def groupLassoObj (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ)
    (γ : ℝ) (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ProbabilityTheory.olsObjective X y β +
    γ * ∑ g : Fin G, w g * vecNorm (groupSlice β g)

theorem groupLassoObj_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin G → ℝ) :
    groupLassoObj X y γ w = fun β ↦
      (1 / 2 : ℝ) * ProbabilityTheory.olsObjective X y β +
        γ * ∑ g : Fin G, w g * vecNorm (groupSlice β g) := by rfl

@[simp, grind =]
theorem groupLassoObj_apply (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) :
    groupLassoObj X y γ w β =
      (1 / 2 : ℝ) * ProbabilityTheory.olsObjective X y β +
        γ * ∑ g : Fin G, w g * vecNorm (groupSlice β g) := by rfl

private theorem submatrix_singleton_mulVec (X : Matrix (Fin n) (Fin p) ℝ)
    (β : GroupIdx (fun _ : Fin p ↦ 1) → ℝ) :
    X.submatrix id (singletonGroupEquiv p) *ᵥ β =
      X *ᵥ (β ∘ (singletonGroupEquiv p).symm) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  have h := (singletonGroupEquiv p).sum_comp (fun j ↦ X i j * β ((singletonGroupEquiv p).symm j))
  simpa only [Equiv.symm_apply_apply] using h

/-- Singleton-group identification: `groupLassoObj` with `nGroup = fun _ ↦ 1` coincides with
`adaLassoObj` along `singletonGroupEquiv p`. -/
theorem groupLassoObj_singleton_eq_adaLassoObj (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (γ : ℝ) (w : Fin p → ℝ) (β : Fin p → ℝ) :
    groupLassoObj (X.submatrix id (singletonGroupEquiv p)) y γ w
      (β ∘ singletonGroupEquiv p) = adaLassoObj X y γ w β := by
  rw [groupLassoObj_apply, adaLassoObj_apply]
  have hmul : X.submatrix id (singletonGroupEquiv p) *ᵥ (β ∘ singletonGroupEquiv p) = X *ᵥ β := by
    rw [submatrix_singleton_mulVec]; congr 1
  have hols : ProbabilityTheory.olsObjective (X.submatrix id (singletonGroupEquiv p)) y
      (β ∘ singletonGroupEquiv p) = ProbabilityTheory.olsObjective X y β := by
    simp only [ProbabilityTheory.olsObjective_apply, hmul]
  have hpen : (∑ j : Fin p, w j * vecNorm (groupSlice (β ∘ singletonGroupEquiv p) j)) =
      ∑ j : Fin p, w j * |β j| :=
    Finset.sum_congr rfl fun j _ ↦ by rw [vecNorm_fin_one]; rfl
  rw [hols, hpen]

theorem groupLassoObj_singleton_eq_adaLassoObj_comp_symm (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (γ : ℝ) (w : Fin p → ℝ) (β : GroupIdx (fun _ : Fin p ↦ 1) → ℝ) :
    groupLassoObj (X.submatrix id (singletonGroupEquiv p)) y γ w β =
      adaLassoObj X y γ w (β ∘ (singletonGroupEquiv p).symm) := by
  have hβ : β = (β ∘ (singletonGroupEquiv p).symm) ∘ singletonGroupEquiv p := by
    ext ⟨j, k⟩; rw [Subsingleton.elim k 0]; rfl
  conv_lhs => rw [hβ]
  exact groupLassoObj_singleton_eq_adaLassoObj X y γ w (β ∘ (singletonGroupEquiv p).symm)

end Objectives

/-! ### 3. Coercivity, Strict Convexity, Unique Global Minimizers, and KKT Conditions -/

/-- Full column rank (`Function.Injective X.mulVec`) yields a strictly positive quadratic lower
bound $c \lVert v \rVert_2^2 \le \lVert X v \rVert_2^2$. -/
theorem exists_pos_mul_vecNorm_sq_le_mulVec_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) :
    ∃ c > 0, ∀ v : κ → ℝ, c * vecNorm v ^ 2 ≤ vecNorm (X *ᵥ v) ^ 2 := by
  classical
  by_cases hκ : Nonempty κ
  · obtain ⟨k₀⟩ := hκ
    let S : Set (EuclideanSpace ℝ κ) := Metric.sphere 0 1
    have hS_nonempty : S.Nonempty := ⟨EuclideanSpace.single k₀ (1 : ℝ), by simp [S]⟩
    let L := (Matrix.toEuclideanLin X).toContinuousLinearMap
    let f : EuclideanSpace ℝ κ → ℝ := fun u ↦ vecNorm (X *ᵥ u.ofLp) ^ 2
    have hf_eq : f = fun u ↦ ‖L u‖ ^ 2 := by ext u; rfl
    have hf_cont : Continuous f := by rw [hf_eq]; exact (continuous_norm.comp L.continuous).pow 2
    obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
      (isCompact_sphere 0 1).exists_isMinOn hS_nonempty hf_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀S
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
      have : u₀ = 0 := (WithLp.ofLp_eq_zero 2).mp h0; simp [this] at hu₀_norm
    have hXu₀_ne : X *ᵥ u₀.ofLp ≠ 0 := fun h0 ↦ hu₀_ne (hX (by rw [h0, Matrix.mulVec_zero]))
    refine ⟨f u₀, sq_pos_of_pos (vecNorm_pos_iff.mpr hXu₀_ne), fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · set r : ℝ := vecNorm v
      have hr_pos : 0 < r := vecNorm_pos_iff.mpr hv
      let u : EuclideanSpace ℝ κ := WithLp.toLp 2 (r⁻¹ • v)
      have huS : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right]
        rw [← vecNorm_apply, vecNorm_smul, abs_of_pos (inv_pos.mpr hr_pos),
          inv_mul_cancel₀ hr_pos.ne']
      have hfu : f u = (r⁻¹) ^ 2 * vecNorm (X *ᵥ v) ^ 2 := by
        dsimp [f, u]
        rw [Matrix.mulVec_smul, vecNorm_smul, abs_of_pos (inv_pos.mpr hr_pos), mul_pow]
      have hmul := mul_le_mul_of_nonneg_right (hu₀_min huS) (sq_nonneg r)
      have hrhs : (r⁻¹) ^ 2 * vecNorm (X *ᵥ v) ^ 2 * r ^ 2 = vecNorm (X *ᵥ v) ^ 2 := by
        field_simp [hr_pos.ne']
      rwa [hfu, hrhs] at hmul
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have h_empty : IsEmpty κ := not_nonempty_iff.mp hκ
    have hv : v = 0 := funext fun k ↦ h_empty.elim k
    simp [hv]

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section MinimizersAndKKT

variable {n p G : ℕ} {nGroup : Fin G → ℕ}

private theorem injective_submatrix_singleton {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) :
    Function.Injective (X.submatrix id (singletonGroupEquiv p)).mulVec := by
  intro u v huv
  rw [submatrix_singleton_mulVec, submatrix_singleton_mulVec] at huv
  have heq := hX huv
  ext ⟨j, k⟩; rw [Subsingleton.elim k 0]
  exact congrFun heq j

/-- Existence of a global minimizer for `groupLassoObj` under full column rank and nonnegative
weights. -/
theorem exists_isMinOn_groupLassoObj {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (y : Fin n → ℝ)
    {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    ∃ β₀ : GroupIdx nGroup → ℝ, IsMinOn (groupLassoObj X y γ w) Set.univ β₀ := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_vecNorm_sq_le_mulVec_sq hX
  set R : ℝ := max 1 (4 * vecNorm y ^ 2 / c)
  have hR_nonneg : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
  let K : Set (EuclideanSpace ℝ (GroupIdx nGroup)) := Metric.closedBall 0 R
  have h0K : (0 : EuclideanSpace ℝ (GroupIdx nGroup)) ∈ K := Metric.mem_closedBall_self hR_nonneg
  let L := (Matrix.toEuclideanLin X).toContinuousLinearMap
  let F : EuclideanSpace ℝ (GroupIdx nGroup) → ℝ := fun u ↦ groupLassoObj X y γ w u.ofLp
  have hF_cont : Continuous F := by
    have hols : Continuous (fun u : EuclideanSpace ℝ (GroupIdx nGroup) ↦
        ProbabilityTheory.olsObjective X y u.ofLp) := by
      have heq : (fun u : EuclideanSpace ℝ (GroupIdx nGroup) ↦
          ProbabilityTheory.olsObjective X y u.ofLp) =
          fun u ↦ ‖WithLp.toLp 2 y - L u‖ ^ 2 := by
        ext u; rw [olsObjective_eq_vecNorm_sq, vecNorm_apply, WithLp.toLp_sub]; rfl
      rw [heq]; exact ((continuous_const.sub L.continuous).norm).pow 2
    have hpen : Continuous (fun u : EuclideanSpace ℝ (GroupIdx nGroup) ↦
        ∑ g : Fin G, w g * vecNorm (groupSlice u.ofLp g)) :=
      continuous_finset_sum_real Finset.univ fun g _ ↦ continuous_const.mul
        (continuous_norm.comp
          ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (nGroup g))).symm.continuous.comp
            (continuous_pi fun k ↦
              (EuclideanSpace.proj (𝕜 := ℝ) (⟨g, k⟩ : GroupIdx nGroup)).continuous)))
    exact (continuous_const.mul hols).add (continuous_const.mul hpen)
  obtain ⟨u₀, _, hu₀_min⟩ :=
    (isCompact_closedBall 0 R).exists_isMinOn ⟨0, h0K⟩ hF_cont.continuousOn
  refine ⟨u₀.ofLp, fun β _ ↦ ?_⟩
  change groupLassoObj X y γ w u₀.ofLp ≤ groupLassoObj X y γ w β
  have hu₀_le_0 : groupLassoObj X y γ w u₀.ofLp ≤ groupLassoObj X y γ w 0 := hu₀_min h0K
  have hobj0 : groupLassoObj X y γ w 0 = (1 / 2 : ℝ) * vecNorm y ^ 2 := by
    rw [groupLassoObj_apply, olsObjective_eq_vecNorm_sq]; simp [groupSlice_zero]
  by_cases hle : groupLassoObj X y γ w β ≤ groupLassoObj X y γ w 0
  · have hpen_nonneg : 0 ≤ γ * ∑ g : Fin G, w g * vecNorm (groupSlice β g) :=
      mul_nonneg hγ (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hw g) (vecNorm_nonneg _))
    have hres_sq : vecNorm (y - X *ᵥ β) ^ 2 ≤ vecNorm y ^ 2 := by
      have : (1 / 2 : ℝ) * vecNorm (y - X *ᵥ β) ^ 2 ≤ (1 / 2 : ℝ) * vecNorm y ^ 2 := by
        rw [← olsObjective_eq_vecNorm_sq, ← hobj0]; linarith [groupLassoObj_apply X y γ w β]
      linarith
    have hres_le : vecNorm (y - X *ᵥ β) ≤ vecNorm y := by
      nlinarith [vecNorm_nonneg (y - X *ᵥ β), vecNorm_nonneg y]
    have hXβ_le : vecNorm (X *ᵥ β) ≤ 2 * vecNorm y := by
      have htri := vecNorm_sub_le (X *ᵥ β) y 0
      rw [sub_zero, sub_zero, vecNorm_sub_comm] at htri; linarith
    have hβ_sq : vecNorm β ^ 2 ≤ 4 * vecNorm y ^ 2 / c := by
      have hcβ : c * vecNorm β ^ 2 ≤ (2 * vecNorm y) ^ 2 :=
        (hc_bound β).trans (by nlinarith [vecNorm_nonneg (X *ᵥ β), vecNorm_nonneg y])
      rw [le_div_iff₀ hc_pos]; linarith
    have hβ_le_R : vecNorm β ≤ R := by
      by_cases h1 : vecNorm β ≤ 1
      · exact h1.trans (le_max_left _ _)
      · exact ((by nlinarith : vecNorm β ≤ vecNorm β ^ 2).trans hβ_sq).trans (le_max_right _ _)
    exact hu₀_min (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hβ_le_R)
  · exact hu₀_le_0.trans (le_of_not_ge hle)

/-- Existence of a global minimizer for `adaLassoObj` under full column rank and nonnegative
weights. -/
theorem exists_isMinOn_adaLassoObj {X : Matrix (Fin n) (Fin p) ℝ} (y : Fin n → ℝ)
    {γ : ℝ} {w : Fin p → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ j, 0 ≤ w j) : ∃ β₀ : Fin p → ℝ, IsMinOn (adaLassoObj X y γ w) Set.univ β₀ := by
  obtain ⟨β₀, hmin⟩ := exists_isMinOn_groupLassoObj y (injective_submatrix_singleton hX) hγ hw
  refine ⟨β₀ ∘ (singletonGroupEquiv p).symm, fun β _ ↦ ?_⟩
  change adaLassoObj X y γ w (β₀ ∘ (singletonGroupEquiv p).symm) ≤ adaLassoObj X y γ w β
  rw [← groupLassoObj_singleton_eq_adaLassoObj_comp_symm,
    ← groupLassoObj_singleton_eq_adaLassoObj]
  exact hmin (Set.mem_univ _)

/-- Strict uniqueness of global minimizers of `groupLassoObj` under full column rank. -/
theorem eq_of_isMinOn_groupLassoObj {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y : Fin n → ℝ}
    {γ : ℝ} {w : Fin G → ℝ} {β₁ β₂ : GroupIdx nGroup → ℝ} (hX : Function.Injective X.mulVec)
    (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) (hmin₁ : IsMinOn (groupLassoObj X y γ w) Set.univ β₁)
    (hmin₂ : IsMinOn (groupLassoObj X y γ w) Set.univ β₂) : β₁ = β₂ := by
  let m : GroupIdx nGroup → ℝ := (1 / 2 : ℝ) • (β₁ + β₂)
  have hmid_ols : (1 / 2 : ℝ) * ProbabilityTheory.olsObjective X y m +
      (1 / 8 : ℝ) * vecNorm (X *ᵥ (β₁ - β₂)) ^ 2 =
      (1 / 4 : ℝ) * ProbabilityTheory.olsObjective X y β₁ +
        (1 / 4 : ℝ) * ProbabilityTheory.olsObjective X y β₂ := by
    simp only [ProbabilityTheory.olsObjective_apply, vecNorm_sq]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [m, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hmid_pen : γ * ∑ g : Fin G, w g * vecNorm (groupSlice m g) ≤
      (1 / 2 : ℝ) * (γ * ∑ g : Fin G, w g * vecNorm (groupSlice β₁ g)) +
        (1 / 2 : ℝ) * (γ * ∑ g : Fin G, w g * vecNorm (groupSlice β₂ g)) := by
    have hsum : (∑ g : Fin G, w g * vecNorm (groupSlice m g)) ≤
        ∑ g : Fin G, w g * ((1 / 2 : ℝ) *
          (vecNorm (groupSlice β₁ g) + vecNorm (groupSlice β₂ g))) := by
      refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left ?_ (hw g)
      rw [groupSlice_smul, groupSlice_add, vecNorm_smul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (vecNorm_add_le _ _) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hsum hγ
    have hrhs : γ * (∑ g : Fin G, w g * ((1 / 2 : ℝ) *
        (vecNorm (groupSlice β₁ g) + vecNorm (groupSlice β₂ g)))) =
        (1 / 2 : ℝ) * (γ * ∑ g : Fin G, w g * vecNorm (groupSlice β₁ g)) +
          (1 / 2 : ℝ) * (γ * ∑ g : Fin G, w g * vecNorm (groupSlice β₂ g)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by ring
    linarith
  have hle₁ : groupLassoObj X y γ w β₁ ≤ groupLassoObj X y γ w m := hmin₁ (Set.mem_univ m)
  have hle₂ : groupLassoObj X y γ w β₂ ≤ groupLassoObj X y γ w m := hmin₂ (Set.mem_univ m)
  have hsq_le : vecNorm (X *ᵥ (β₁ - β₂)) ^ 2 ≤ 0 := by
    linarith [groupLassoObj_apply X y γ w m, groupLassoObj_apply X y γ w β₁,
      groupLassoObj_apply X y γ w β₂]
  have hXsub : X *ᵥ (β₁ - β₂) = 0 :=
    vecNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
  exact sub_eq_zero.mp (hX (by rw [hXsub, Matrix.mulVec_zero]))

/-- Strict uniqueness of global minimizers of `adaLassoObj` under full column rank. -/
theorem eq_of_isMinOn_adaLassoObj {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {γ : ℝ} {w : Fin p → ℝ} {β₁ β₂ : Fin p → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ j, 0 ≤ w j) (hmin₁ : IsMinOn (adaLassoObj X y γ w) Set.univ β₁)
    (hmin₂ : IsMinOn (adaLassoObj X y γ w) Set.univ β₂) : β₁ = β₂ := by
  have hg₁ : IsMinOn (groupLassoObj (X.submatrix id (singletonGroupEquiv p)) y γ w)
      Set.univ (β₁ ∘ singletonGroupEquiv p) := fun β _ ↦ by
    change groupLassoObj _ y γ w (β₁ ∘ singletonGroupEquiv p) ≤ groupLassoObj _ y γ w β
    rw [groupLassoObj_singleton_eq_adaLassoObj, groupLassoObj_singleton_eq_adaLassoObj_comp_symm]
    exact hmin₁ (Set.mem_univ _)
  have hg₂ : IsMinOn (groupLassoObj (X.submatrix id (singletonGroupEquiv p)) y γ w)
      Set.univ (β₂ ∘ singletonGroupEquiv p) := fun β _ ↦ by
    change groupLassoObj _ y γ w (β₂ ∘ singletonGroupEquiv p) ≤ groupLassoObj _ y γ w β
    rw [groupLassoObj_singleton_eq_adaLassoObj, groupLassoObj_singleton_eq_adaLassoObj_comp_symm]
    exact hmin₂ (Set.mem_univ _)
  have heq := eq_of_isMinOn_groupLassoObj (injective_submatrix_singleton hX) hγ hw hg₁ hg₂
  ext j; simpa using congrFun heq ((singletonGroupEquiv p).symm j)

/-- Fixed-weight Group Lasso parameter estimator $\hat{\beta}(X, y, \gamma, w)$. -/
noncomputable def groupLassoEst (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ)
    (γ : ℝ) (w : Fin G → ℝ) : GroupIdx nGroup → ℝ :=
  @dite _ (∃ β₀, IsMinOn (groupLassoObj X y γ w) Set.univ β₀) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

theorem groupLassoEst_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin G → ℝ) :
    groupLassoEst X y γ w =
      @dite _ (∃ β₀, IsMinOn (groupLassoObj X y γ w) Set.univ β₀) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Fitted response vector $\hat{y} = X \hat{\beta}$ of fixed-weight Group Lasso. -/
noncomputable def groupLassoFitted (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ)
    (γ : ℝ) (w : Fin G → ℝ) : Fin n → ℝ := X *ᵥ groupLassoEst X y γ w

theorem groupLassoFitted_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin G → ℝ) : groupLassoFitted X y γ w = X *ᵥ groupLassoEst X y γ w := by rfl

@[simp, grind =]
theorem groupLassoFitted_apply (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ)
    (γ : ℝ) (w : Fin G → ℝ) (i : Fin n) :
    groupLassoFitted X y γ w i = (X *ᵥ groupLassoEst X y γ w) i := by rfl

/-- Fixed-weight Adaptive Lasso / Weighted Lasso parameter estimator
$\hat{\beta}(X, y, \gamma, w)$. -/
noncomputable def adaLassoEst (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin p → ℝ) : Fin p → ℝ :=
  @dite _ (∃ β₀, IsMinOn (adaLassoObj X y γ w) Set.univ β₀) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

theorem adaLassoEst_def (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ) (w : Fin p → ℝ) :
    adaLassoEst X y γ w =
      @dite _ (∃ β₀, IsMinOn (adaLassoObj X y γ w) Set.univ β₀) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Fitted response vector $\hat{y} = X \hat{\beta}$ of fixed-weight Adaptive Lasso. -/
noncomputable def adaLassoFitted (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin p → ℝ) : Fin n → ℝ := X *ᵥ adaLassoEst X y γ w

theorem adaLassoFitted_def (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin p → ℝ) : adaLassoFitted X y γ w = X *ᵥ adaLassoEst X y γ w := by rfl

@[simp, grind =]
theorem adaLassoFitted_apply (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin p → ℝ) (i : Fin n) :
    adaLassoFitted X y γ w i = (X *ᵥ adaLassoEst X y γ w) i := by rfl

/-- Data-dependent Adaptive Lasso parameter estimator $\hat{\beta}_\gamma(y)$. -/
noncomputable def adaLassoAdaptiveEst (X : Matrix (Fin n) (Fin p) ℝ)
    (wFun : (Fin n → ℝ) → (Fin p → ℝ)) (γ : ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  adaLassoEst X y γ (wFun y)

theorem adaLassoAdaptiveEst_def (X : Matrix (Fin n) (Fin p) ℝ)
    (wFun : (Fin n → ℝ) → (Fin p → ℝ)) (γ : ℝ) :
    adaLassoAdaptiveEst X wFun γ = fun y ↦ adaLassoEst X y γ (wFun y) := by rfl

@[simp, grind =]
theorem adaLassoAdaptiveEst_apply (X : Matrix (Fin n) (Fin p) ℝ)
    (wFun : (Fin n → ℝ) → (Fin p → ℝ)) (γ : ℝ) (y : Fin n → ℝ) :
    adaLassoAdaptiveEst X wFun γ y = adaLassoEst X y γ (wFun y) := by rfl

/-- Data-dependent Adaptive Lasso fitted response map
$\hat{y}_\gamma(y) = X \hat{\beta}_\gamma(y)$. -/
noncomputable def adaLassoAdaptiveFitted (X : Matrix (Fin n) (Fin p) ℝ)
    (wFun : (Fin n → ℝ) → (Fin p → ℝ)) (γ : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  X *ᵥ adaLassoAdaptiveEst X wFun γ y

theorem adaLassoAdaptiveFitted_def (X : Matrix (Fin n) (Fin p) ℝ)
    (wFun : (Fin n → ℝ) → (Fin p → ℝ)) (γ : ℝ) :
    adaLassoAdaptiveFitted X wFun γ = fun y ↦ X *ᵥ adaLassoEst X y γ (wFun y) := by rfl

@[simp, grind =]
theorem adaLassoAdaptiveFitted_apply (X : Matrix (Fin n) (Fin p) ℝ)
    (wFun : (Fin n → ℝ) → (Fin p → ℝ)) (γ : ℝ) (y : Fin n → ℝ) :
    adaLassoAdaptiveFitted X wFun γ y = X *ᵥ adaLassoEst X y γ (wFun y) := by rfl

/-- Data-dependent Adaptive Group Lasso parameter estimator $\hat{\beta}_\gamma(y)$. -/
noncomputable def adaGroupLassoEst (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (wFun : (Fin n → ℝ) → (Fin G → ℝ)) (γ : ℝ) (y : Fin n → ℝ) : GroupIdx nGroup → ℝ :=
  groupLassoEst X y γ (wFun y)

theorem adaGroupLassoEst_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (wFun : (Fin n → ℝ) → (Fin G → ℝ)) (γ : ℝ) :
    adaGroupLassoEst X wFun γ = fun y ↦ groupLassoEst X y γ (wFun y) := by rfl

@[simp, grind =]
theorem adaGroupLassoEst_apply (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (wFun : (Fin n → ℝ) → (Fin G → ℝ)) (γ : ℝ) (y : Fin n → ℝ) :
    adaGroupLassoEst X wFun γ y = groupLassoEst X y γ (wFun y) := by rfl

/-- Data-dependent Adaptive Group Lasso fitted response map
$\hat{y}_\gamma(y) = X \hat{\beta}_\gamma(y)$. -/
noncomputable def adaGroupLassoFitted (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (wFun : (Fin n → ℝ) → (Fin G → ℝ)) (γ : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  X *ᵥ adaGroupLassoEst X wFun γ y

theorem adaGroupLassoFitted_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (wFun : (Fin n → ℝ) → (Fin G → ℝ)) (γ : ℝ) :
    adaGroupLassoFitted X wFun γ = fun y ↦ X *ᵥ groupLassoEst X y γ (wFun y) := by rfl

@[simp, grind =]
theorem adaGroupLassoFitted_apply (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (wFun : (Fin n → ℝ) → (Fin G → ℝ)) (γ : ℝ) (y : Fin n → ℝ) :
    adaGroupLassoFitted X wFun γ y = X *ᵥ groupLassoEst X y γ (wFun y) := by rfl

theorem isMinOn_groupLassoEst {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (y : Fin n → ℝ) {γ : ℝ}
    {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    IsMinOn (groupLassoObj X y γ w) Set.univ (groupLassoEst X y γ w) := by
  have hex := exists_isMinOn_groupLassoObj y hX hγ hw
  rw [groupLassoEst_def]; split_ifs
  exact hex.choose_spec

theorem eq_groupLassoEst_iff_isMinOn {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y : Fin n → ℝ}
    {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g)
    (β : GroupIdx nGroup → ℝ) :
    β = groupLassoEst X y γ w ↔ IsMinOn (groupLassoObj X y γ w) Set.univ β :=
  ⟨fun h ↦ h ▸ isMinOn_groupLassoEst y hX hγ hw,
    fun hmin ↦ eq_of_isMinOn_groupLassoObj hX hγ hw hmin (isMinOn_groupLassoEst y hX hγ hw)⟩

theorem isMinOn_adaLassoEst {X : Matrix (Fin n) (Fin p) ℝ} (y : Fin n → ℝ) {γ : ℝ} {w : Fin p → ℝ}
    (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j) :
    IsMinOn (adaLassoObj X y γ w) Set.univ (adaLassoEst X y γ w) := by
  have hex := exists_isMinOn_adaLassoObj y hX hγ hw
  rw [adaLassoEst_def]; split_ifs
  exact hex.choose_spec

theorem eq_adaLassoEst_iff_isMinOn {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {γ : ℝ}
    {w : Fin p → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j)
    (β : Fin p → ℝ) : β = adaLassoEst X y γ w ↔ IsMinOn (adaLassoObj X y γ w) Set.univ β :=
  ⟨fun h ↦ h ▸ isMinOn_adaLassoEst y hX hγ hw,
    fun hmin ↦ eq_of_isMinOn_adaLassoObj hX hγ hw hmin (isMinOn_adaLassoEst y hX hγ hw)⟩

theorem groupLassoEst_singleton_eq_adaLassoEst {X : Matrix (Fin n) (Fin p) ℝ} (y : Fin n → ℝ)
    {γ : ℝ} {w : Fin p → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j) :
    groupLassoEst (X.submatrix id (singletonGroupEquiv p)) y γ w =
      adaLassoEst X y γ w ∘ singletonGroupEquiv p := by
  symm
  rw [eq_groupLassoEst_iff_isMinOn (injective_submatrix_singleton hX) hγ hw]
  intro β _
  change groupLassoObj _ y γ w (adaLassoEst X y γ w ∘ singletonGroupEquiv p) ≤
    groupLassoObj _ y γ w β
  rw [groupLassoObj_singleton_eq_adaLassoObj, groupLassoObj_singleton_eq_adaLassoObj_comp_symm]
  exact isMinOn_adaLassoEst y hX hγ hw (Set.mem_univ _)

theorem groupLassoFitted_singleton_eq_adaLassoFitted {X : Matrix (Fin n) (Fin p) ℝ}
    (y : Fin n → ℝ) {γ : ℝ} {w : Fin p → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ j, 0 ≤ w j) :
    groupLassoFitted (X.submatrix id (singletonGroupEquiv p)) y γ w =
      adaLassoFitted X y γ w := by
  rw [groupLassoFitted_def, adaLassoFitted_def,
    groupLassoEst_singleton_eq_adaLassoEst y hX hγ hw, submatrix_singleton_mulVec]
  congr 1

theorem groupLassoEst_zero_gamma {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (y : Fin n → ℝ)
    (w : Fin G → ℝ) (hX : Function.Injective X.mulVec) :
    groupLassoEst X y 0 w = ProbabilityTheory.multipleOlsEstimate X y := by
  have hunit : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hiff : ∀ β, IsMinOn (groupLassoObj X y 0 w) Set.univ β ↔
      β = ProbabilityTheory.multipleOlsEstimate X y := fun β ↦ by
    rw [← ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit y β]
    refine ⟨fun hmin β' _ ↦ ?_, fun hmin β' _ ↦ ?_⟩
    · have h := hmin (Set.mem_univ β')
      change groupLassoObj X y 0 w β ≤ groupLassoObj X y 0 w β' at h
      simp only [groupLassoObj_apply, zero_mul, add_zero] at h
      change ProbabilityTheory.olsObjective X y β ≤ ProbabilityTheory.olsObjective X y β'
      linarith
    · have h := hmin (Set.mem_univ β')
      change groupLassoObj X y 0 w β ≤ groupLassoObj X y 0 w β'
      simp only [groupLassoObj_apply, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hex : ∃ β₀, IsMinOn (groupLassoObj X y 0 w) Set.univ β₀ :=
    ⟨ProbabilityTheory.multipleOlsEstimate X y, (hiff _).mpr rfl⟩
  rw [groupLassoEst_def]; split_ifs
  exact (hiff hex.choose).mp hex.choose_spec

theorem adaLassoEst_zero_gamma {X : Matrix (Fin n) (Fin p) ℝ} (y : Fin n → ℝ) (w : Fin p → ℝ)
    (hX : Function.Injective X.mulVec) :
    adaLassoEst X y 0 w = ProbabilityTheory.multipleOlsEstimate X y := by
  have h0 : adaLassoObj X y 0 w = adaLassoObj X y 0 0 := by ext β; simp
  have hest : adaLassoEst X y 0 w = adaLassoEst X y 0 0 := by
    rw [adaLassoEst_def, adaLassoEst_def, h0]
  have hgrp := groupLassoEst_singleton_eq_adaLassoEst (X := X) y (γ := 0) (w := 0) hX le_rfl
    (fun _ ↦ le_rfl)
  rw [groupLassoEst_zero_gamma y 0 (injective_submatrix_singleton hX)] at hgrp
  have hunit : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hols : ProbabilityTheory.multipleOlsEstimate (X.submatrix id (singletonGroupEquiv p)) y =
      ProbabilityTheory.multipleOlsEstimate X y ∘ singletonGroupEquiv p := by
    symm
    rw [← ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate
      ((ProbabilityTheory.isUnit_det_gramMatrix_iff_injective _).mpr
        (injective_submatrix_singleton hX)) y]
    intro β _
    change ProbabilityTheory.olsObjective _ y _ ≤ ProbabilityTheory.olsObjective _ y β
    have hm1 : X.submatrix id (singletonGroupEquiv p) *ᵥ
        (ProbabilityTheory.multipleOlsEstimate X y ∘ singletonGroupEquiv p) =
        X *ᵥ ProbabilityTheory.multipleOlsEstimate X y := by
      rw [submatrix_singleton_mulVec]; congr 1
    simp only [ProbabilityTheory.olsObjective_apply, hm1, submatrix_singleton_mulVec]
    exact ProbabilityTheory.olsObjective_multipleOlsEstimate_le hunit y _
  rw [hest]; ext j
  have hj := congrFun (hols.symm.trans hgrp) ((singletonGroupEquiv p).symm j)
  simpa using hj.symm

/-- Karush--Kuhn--Tucker first-order subgradient optimality conditions for `groupLassoObj`. -/
def IsGroupLassoKKT (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) : Prop :=
  (∀ g : Fin G, groupSlice β g ≠ 0 →
    groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g =
      (γ * w g / vecNorm (groupSlice β g)) • groupSlice β g) ∧
  (∀ g : Fin G, groupSlice β g = 0 →
    vecNorm (groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g) ≤ γ * w g)

theorem isGroupLassoKKT_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) :
    IsGroupLassoKKT X y γ w β =
      ((∀ g : Fin G, groupSlice β g ≠ 0 →
        groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g =
          (γ * w g / vecNorm (groupSlice β g)) • groupSlice β g) ∧
      (∀ g : Fin G, groupSlice β g = 0 →
        vecNorm (groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g) ≤ γ * w g)) := by rfl

@[simp, grind =]
theorem isGroupLassoKKT_iff (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) :
    IsGroupLassoKKT X y γ w β ↔
      (∀ g : Fin G, groupSlice β g ≠ 0 →
        groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g =
          (γ * w g / vecNorm (groupSlice β g)) • groupSlice β g) ∧
      (∀ g : Fin G, groupSlice β g = 0 →
        vecNorm (groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g) ≤ γ * w g) := by rfl

private theorem half_olsObjective_add_sub {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β δ : κ → ℝ) :
    (1 / 2 : ℝ) * ProbabilityTheory.olsObjective X y (β + δ) -
        (1 / 2 : ℝ) * ProbabilityTheory.olsObjective X y β =
      (1 / 2 : ℝ) * vecNorm (X *ᵥ δ) ^ 2 - δ ⬝ᵥ (Xᵀ *ᵥ (y - X *ᵥ β)) := by
  have hterm : ∀ i : ι, (y i - (X *ᵥ (β + δ)) i) ^ 2 - (y i - (X *ᵥ β) i) ^ 2 =
      (X *ᵥ δ) i ^ 2 - 2 * ((X *ᵥ δ) i * (y i - (X *ᵥ β) i)) := fun i ↦ by
    rw [Matrix.mulVec_add, Pi.add_apply]; ring
  rw [ProbabilityTheory.olsObjective_def, ProbabilityTheory.olsObjective_def, ← mul_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← vecNorm_sq]
  have hdot : (∑ i : ι, (X *ᵥ δ) i * (y i - (X *ᵥ β) i)) = δ ⬝ᵥ (Xᵀ *ᵥ (y - X *ᵥ β)) := by
    change (X *ᵥ δ) ⬝ᵥ (y - X *ᵥ β) = _
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
  rw [hdot]; ring

private def embedGroup (g : Fin G) (d : Fin (nGroup g) → ℝ) : GroupIdx nGroup → ℝ :=
  fun ⟨g', k⟩ ↦ if h : g' = g then d (h ▸ k) else 0

private theorem groupSlice_embedGroup_self (g : Fin G) (d : Fin (nGroup g) → ℝ) :
    groupSlice (embedGroup g d) g = d := by ext k; simp [groupSlice, embedGroup]

private theorem groupSlice_embedGroup_ne {g g' : Fin G} (hne : g' ≠ g) (d : Fin (nGroup g) → ℝ) :
    groupSlice (embedGroup g d) g' = 0 := by ext k; simp [groupSlice, embedGroup, hne]

private theorem groupLassoObj_add_embedGroup_sub (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (y : Fin n → ℝ) (γ : ℝ) (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) (g : Fin G)
    (d : Fin (nGroup g) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    groupLassoObj X y γ w (β + t • embedGroup g d) - groupLassoObj X y γ w β =
      t ^ 2 * ((1 / 2 : ℝ) * vecNorm (X *ᵥ embedGroup g d) ^ 2) -
        t * (d ⬝ᵥ groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g) +
        γ * w g * (vecNorm (groupSlice β g + t • d) - vecNorm (groupSlice β g)) := by
  have hols := half_olsObjective_add_sub X y β (t • embedGroup g d)
  have hX : (1 / 2 : ℝ) * vecNorm (X *ᵥ (t • embedGroup g d)) ^ 2 =
      t ^ 2 * ((1 / 2 : ℝ) * vecNorm (X *ᵥ embedGroup g d) ^ 2) := by
    rw [Matrix.mulVec_smul, vecNorm_smul, abs_of_nonneg ht]; ring
  have hdot : (t • embedGroup g d) ⬝ᵥ (Xᵀ *ᵥ (y - X *ᵥ β)) =
      t * (d ⬝ᵥ groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g) := by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_eq_sum_groupSlice, Finset.sum_eq_single g]
    · rw [groupSlice_embedGroup_self]
    · intro g' _ hg'; rw [groupSlice_embedGroup_ne hg', zero_dotProduct]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  have hpen : (∑ g' : Fin G, w g' * vecNorm (groupSlice (β + t • embedGroup g d) g')) -
      (∑ g' : Fin G, w g' * vecNorm (groupSlice β g')) =
      w g * (vecNorm (groupSlice β g + t • d) - vecNorm (groupSlice β g)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single g]
    · rw [groupSlice_add, groupSlice_smul, groupSlice_embedGroup_self, ← mul_sub]
    · intro g' _ hg'
      rw [groupSlice_add, groupSlice_smul, groupSlice_embedGroup_ne hg', smul_zero, add_zero,
        sub_self]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  linarith [groupLassoObj_apply X y γ w (β + t • embedGroup g d),
    groupLassoObj_apply X y γ w β, show γ * (∑ g', w g' *
      vecNorm (groupSlice (β + t • embedGroup g d) g')) -
      γ * (∑ g', w g' * vecNorm (groupSlice β g')) =
      γ * w g * (vecNorm (groupSlice β g + t • d) - vecNorm (groupSlice β g)) by
    rw [← mul_sub, hpen]; ring]

private theorem nonpos_of_forall_pos_mul_le_sq {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t > 0, t * A ≤ t ^ 2 * B) : A ≤ 0 := by
  by_contra hA; push Not at hA
  have hB1 : 0 < B + 1 := by linarith
  have ht : 0 < A / (B + 1) := div_pos hA hB1
  have hstep := h (A / (B + 1)) ht
  have hle : A ≤ (A / (B + 1)) * B := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hB1] at hle; nlinarith

/-- Subgradient variational inequality implied by `IsGroupLassoKKT`. -/
theorem dotProduct_sub_le_penalty_of_isGroupLassoKKT
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y : Fin n → ℝ} {γ : ℝ} {w : Fin G → ℝ}
    {β : GroupIdx nGroup → ℝ} (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g)
    (hkkt : IsGroupLassoKKT X y γ w β) (β' : GroupIdx nGroup → ℝ) :
    (X *ᵥ (β' - β)) ⬝ᵥ (y - X *ᵥ β) ≤
      ∑ g : Fin G, γ * w g * (vecNorm (groupSlice β' g) - vecNorm (groupSlice β g)) := by
  have hconv : (X *ᵥ (β' - β)) ⬝ᵥ (y - X *ᵥ β) = (β' - β) ⬝ᵥ (Xᵀ *ᵥ (y - X *ᵥ β)) := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
  rw [hconv, dotProduct_eq_sum_groupSlice]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  rw [groupSlice_sub]
  by_cases h0 : groupSlice β g = 0
  · rw [h0, sub_zero, vecNorm_zero, sub_zero]
    exact (dotProduct_le_vecNorm_mul_vecNorm _ _).trans
      (by have := hkkt.2 g h0; nlinarith [vecNorm_nonneg (groupSlice β' g)])
  · set r := vecNorm (groupSlice β g)
    have hr_pos : 0 < r := vecNorm_pos_iff.mpr h0
    rw [hkkt.1 g h0, dotProduct_smul, smul_eq_mul, sub_dotProduct, dotProduct_self_eq_vecNorm_sq]
    have hcs := dotProduct_le_vecNorm_mul_vecNorm (groupSlice β' g) (groupSlice β g)
    have hstep := mul_le_mul_of_nonneg_left (by linarith :
      groupSlice β' g ⬝ᵥ groupSlice β g - r ^ 2 ≤ vecNorm (groupSlice β' g) * r - r ^ 2)
      (div_nonneg (mul_nonneg hγ (hw g)) hr_pos.le)
    have hsimp : (γ * w g / r) * (vecNorm (groupSlice β' g) * r - r ^ 2) =
        γ * w g * (vecNorm (groupSlice β' g) - r) := by field_simp [hr_pos.ne']
    linarith

/-- Unconditional variational equivalence between global optimality of `groupLassoObj` and KKT. -/
theorem isMinOn_groupLassoObj_iff_kkt {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y : Fin n → ℝ}
    {γ : ℝ} {w : Fin G → ℝ} (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) (β : GroupIdx nGroup → ℝ) :
    IsMinOn (groupLassoObj X y γ w) Set.univ β ↔ IsGroupLassoKKT X y γ w β := by
  refine ⟨fun hmin ↦ ⟨fun g hne ↦ ?_, fun g h0 ↦ ?_⟩, fun hkkt β' _ ↦ ?_⟩
  · set u := groupSlice β g
    set r := vecNorm u
    have hr_pos : 0 < r := vecNorm_pos_iff.mpr hne
    set q : Fin (nGroup g) → ℝ := groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g - (γ * w g / r) • u
    have hq_le : vecNorm q ^ 2 ≤ 0 := by
      refine nonpos_of_forall_pos_mul_le_sq
        (B := (1 / 2 : ℝ) * vecNorm (X *ᵥ embedGroup g q) ^ 2 +
          γ * w g * (vecNorm q ^ 2 / (2 * r)))
        (add_nonneg (by positivity) (mul_nonneg (mul_nonneg hγ (hw g)) (by positivity)))
        fun t ht ↦ ?_
      have hmin_t := sub_nonneg.mpr (hmin (Set.mem_univ (β + t • embedGroup g q)))
      rw [groupLassoObj_add_embedGroup_sub X y γ w β g q ht.le] at hmin_t
      set s := vecNorm (u + t • q)
      have hsq_exp : s ^ 2 = r ^ 2 + 2 * t * (u ⬝ᵥ q) + t ^ 2 * vecNorm q ^ 2 := by
        rw [← dotProduct_self_eq_vecNorm_sq (u + t • q), ← dotProduct_self_eq_vecNorm_sq u,
          ← dotProduct_self_eq_vecNorm_sq q]
        simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hterm : ∀ k, (u k + t * q k) * (u k + t * q k) =
            u k * u k + 2 * t * (u k * q k) + t ^ 2 * (q k * q k) := fun _ ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hub : s - r ≤ t * ((u ⬝ᵥ q) / r) + t ^ 2 * (vecNorm q ^ 2 / (2 * r)) := by
        have hdiff : (s ^ 2 - r ^ 2) / (2 * r) - (s - r) = (s - r) ^ 2 / (2 * r) := by
          field_simp [hr_pos.ne']; ring
        have hrhs : (s ^ 2 - r ^ 2) / (2 * r) =
            t * ((u ⬝ᵥ q) / r) + t ^ 2 * (vecNorm q ^ 2 / (2 * r)) := by
          rw [hsq_exp]; field_simp [hr_pos.ne']; ring
        linarith [div_nonneg (sq_nonneg (s - r)) (by positivity : (0 : ℝ) ≤ 2 * r)]
      have hpen_ub := (mul_le_mul_of_nonneg_left hub (mul_nonneg hγ (hw g))).trans_eq
        (by ring : γ * w g * (t * ((u ⬝ᵥ q) / r) + t ^ 2 * (vecNorm q ^ 2 / (2 * r))) =
          t * (γ * w g * ((u ⬝ᵥ q) / r)) + t ^ 2 * (γ * w g * (vecNorm q ^ 2 / (2 * r))))
      have hq_dot : t * (q ⬝ᵥ groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g) -
          t * (γ * w g * ((u ⬝ᵥ q) / r)) = t * vecNorm q ^ 2 := by
        have hsub : q ⬝ᵥ q =
            q ⬝ᵥ groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g - (γ * w g / r) * (q ⬝ᵥ u) := by
          conv_lhs => rw [show q = groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g - (γ * w g / r) • u from rfl]
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        rw [dotProduct_self_eq_vecNorm_sq q, dotProduct_comm q u] at hsub
        have ht_sub := congrArg (t * ·) hsub
        linarith [ht_sub, show t * ((γ * w g / r) * (u ⬝ᵥ q)) =
          t * (γ * w g * ((u ⬝ᵥ q) / r)) by ring]
      linarith [show t ^ 2 * ((1 / 2 : ℝ) * vecNorm (X *ᵥ embedGroup g q) ^ 2 +
          γ * w g * (vecNorm q ^ 2 / (2 * r))) =
        t ^ 2 * ((1 / 2 : ℝ) * vecNorm (X *ᵥ embedGroup g q) ^ 2) +
          t ^ 2 * (γ * w g * (vecNorm q ^ 2 / (2 * r))) by ring]
    have hq0 : q = 0 :=
      vecNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hq_le (sq_nonneg _)))
    exact sub_eq_zero.mp hq0
  · set d := groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g
    have hle : vecNorm d * (vecNorm d - γ * w g) ≤ 0 := by
      refine nonpos_of_forall_pos_mul_le_sq
        (B := (1 / 2 : ℝ) * vecNorm (X *ᵥ embedGroup g d) ^ 2) (by positivity) fun t ht ↦ ?_
      have hmin_t := sub_nonneg.mpr (hmin (Set.mem_univ (β + t • embedGroup g d)))
      rw [groupLassoObj_add_embedGroup_sub X y γ w β g d ht.le, h0, zero_add, vecNorm_zero,
        sub_zero, vecNorm_smul, abs_of_pos ht, dotProduct_self_eq_vecNorm_sq] at hmin_t
      linarith [show t * vecNorm d ^ 2 - γ * w g * (t * vecNorm d) =
        t * (vecNorm d * (vecNorm d - γ * w g)) by ring]
    by_cases hd : vecNorm d = 0
    · rw [hd]; exact mul_nonneg hγ (hw g)
    · have hd_pos : 0 < vecNorm d := lt_of_le_of_ne (vecNorm_nonneg d) (Ne.symm hd)
      nlinarith
  · change groupLassoObj X y γ w β ≤ groupLassoObj X y γ w β'
    have hols := half_olsObjective_add_sub X y β (β' - β)
    rw [add_sub_cancel] at hols
    have hvar := dotProduct_sub_le_penalty_of_isGroupLassoKKT hγ hw hkkt β'
    have hconv : (X *ᵥ (β' - β)) ⬝ᵥ (y - X *ᵥ β) = (β' - β) ⬝ᵥ (Xᵀ *ᵥ (y - X *ᵥ β)) := by
      rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
    have hpen_eq : γ * (∑ g, w g * vecNorm (groupSlice β' g)) -
        γ * (∑ g, w g * vecNorm (groupSlice β g)) =
        ∑ g, γ * w g * (vecNorm (groupSlice β' g) - vecNorm (groupSlice β g)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by ring
    linarith [groupLassoObj_apply X y γ w β, groupLassoObj_apply X y γ w β',
      show (0 : ℝ) ≤ (1 / 2 : ℝ) * vecNorm (X *ᵥ (β' - β)) ^ 2 by positivity]

theorem eq_groupLassoEst_iff_kkt {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y : Fin n → ℝ}
    {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g)
    (β : GroupIdx nGroup → ℝ) : β = groupLassoEst X y γ w ↔ IsGroupLassoKKT X y γ w β := by
  rw [eq_groupLassoEst_iff_isMinOn hX hγ hw, isMinOn_groupLassoObj_iff_kkt hγ hw]

/-- Karush--Kuhn--Tucker first-order subgradient optimality conditions for `adaLassoObj`. -/
def IsAdaLassoKKT (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ) (w : Fin p → ℝ)
    (β : Fin p → ℝ) : Prop :=
  (∀ j : Fin p, β j ≠ 0 → (Xᵀ *ᵥ (y - X *ᵥ β)) j = γ * w j * Real.sign (β j)) ∧
  (∀ j : Fin p, β j = 0 → |(Xᵀ *ᵥ (y - X *ᵥ β)) j| ≤ γ * w j)

theorem isAdaLassoKKT_def (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ) (w : Fin p → ℝ)
    (β : Fin p → ℝ) :
    IsAdaLassoKKT X y γ w β =
      ((∀ j : Fin p, β j ≠ 0 → (Xᵀ *ᵥ (y - X *ᵥ β)) j = γ * w j * Real.sign (β j)) ∧
      (∀ j : Fin p, β j = 0 → |(Xᵀ *ᵥ (y - X *ᵥ β)) j| ≤ γ * w j)) := by rfl

@[simp, grind =]
theorem isAdaLassoKKT_iff (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ) (w : Fin p → ℝ)
    (β : Fin p → ℝ) :
    IsAdaLassoKKT X y γ w β ↔
      (∀ j : Fin p, β j ≠ 0 → (Xᵀ *ᵥ (y - X *ᵥ β)) j = γ * w j * Real.sign (β j)) ∧
      (∀ j : Fin p, β j = 0 → |(Xᵀ *ᵥ (y - X *ᵥ β)) j| ≤ γ * w j) := by rfl

private theorem div_abs_eq_sign {r : ℝ} (hr : r ≠ 0) : r / |r| = Real.sign r := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg, div_neg, div_self hr]
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos, div_self hr]

private theorem isGroupLassoKKT_singleton_iff_isAdaLassoKKT (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (γ : ℝ) (w : Fin p → ℝ) (β : Fin p → ℝ) :
    IsGroupLassoKKT (X.submatrix id (singletonGroupEquiv p)) y γ w
      (β ∘ singletonGroupEquiv p) ↔ IsAdaLassoKKT X y γ w β := by
  have hmul : X.submatrix id (singletonGroupEquiv p) *ᵥ (β ∘ singletonGroupEquiv p) = X *ᵥ β := by
    rw [submatrix_singleton_mulVec]; congr 1
  have hslice_zero : ∀ j : Fin p,
      groupSlice (β ∘ singletonGroupEquiv p) j = 0 ↔ β j = 0 := fun j ↦
    ⟨fun h ↦ congrFun h 0, fun h ↦ by ext k; rw [Subsingleton.elim k 0]; exact h⟩
  have hdual : ∀ j : Fin p,
      groupSlice ((X.submatrix id (singletonGroupEquiv p))ᵀ *ᵥ (y - X *ᵥ β)) j 0 =
        (Xᵀ *ᵥ (y - X *ᵥ β)) j := fun j ↦ by simp [groupSlice, Matrix.mulVec, dotProduct]
  rw [isGroupLassoKKT_iff, isAdaLassoKKT_iff]
  simp only [hmul, ne_eq, hslice_zero]
  refine and_congr (forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_)
    (forall_congr' fun j ↦ imp_congr_right fun _ ↦ by rw [vecNorm_fin_one, hdual j])
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun h 0
    rw [hdual j, Pi.smul_apply, smul_eq_mul, vecNorm_fin_one] at h0
    change (Xᵀ *ᵥ (y - X *ᵥ β)) j = (γ * w j / |β j|) * β j at h0
    rw [h0, ← div_abs_eq_sign hj]; ring
  · ext k
    rw [Subsingleton.elim k 0, hdual j, Pi.smul_apply, smul_eq_mul, vecNorm_fin_one]
    change (Xᵀ *ᵥ (y - X *ᵥ β)) j = (γ * w j / |β j|) * β j
    rw [h, ← div_abs_eq_sign hj]; ring

/-- Unconditional variational equivalence between global optimality of `adaLassoObj` and KKT. -/
theorem isMinOn_adaLassoObj_iff_kkt {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {γ : ℝ} {w : Fin p → ℝ} (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j) (β : Fin p → ℝ) :
    IsMinOn (adaLassoObj X y γ w) Set.univ β ↔ IsAdaLassoKKT X y γ w β := by
  rw [← isGroupLassoKKT_singleton_iff_isAdaLassoKKT, ← isMinOn_groupLassoObj_iff_kkt hγ hw]
  refine ⟨fun hmin β' _ ↦ ?_, fun hmin β' _ ↦ ?_⟩
  · change groupLassoObj _ y γ w (β ∘ singletonGroupEquiv p) ≤ groupLassoObj _ y γ w β'
    rw [groupLassoObj_singleton_eq_adaLassoObj, groupLassoObj_singleton_eq_adaLassoObj_comp_symm]
    exact hmin (Set.mem_univ _)
  · change adaLassoObj X y γ w β ≤ adaLassoObj X y γ w β'
    rw [← groupLassoObj_singleton_eq_adaLassoObj X y γ w β,
      ← groupLassoObj_singleton_eq_adaLassoObj X y γ w β']
    exact hmin (Set.mem_univ _)

theorem eq_adaLassoEst_iff_kkt {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {γ : ℝ} {w : Fin p → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j)
    (β : Fin p → ℝ) : β = adaLassoEst X y γ w ↔ IsAdaLassoKKT X y γ w β := by
  rw [eq_adaLassoEst_iff_isMinOn hX hγ hw, isMinOn_adaLassoObj_iff_kkt hγ hw]

end MinimizersAndKKT

/-! ### 4. Norm Bounds, Variational Lipschitz Continuity, and Active-Set Geometry -/

section BoundsAndActiveSets

variable {n p G : ℕ} {nGroup : Fin G → ℕ}

/-- Inner-product identity between the Group Lasso residual and fitted response vector. -/
theorem residual_dotProduct_groupLassoFitted {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (y : Fin n → ℝ) {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g) :
    (y - groupLassoFitted X y γ w) ⬝ᵥ groupLassoFitted X y γ w =
      γ * ∑ g : Fin G, w g * vecNorm (groupSlice (groupLassoEst X y γ w) g) := by
  have hkkt := (eq_groupLassoEst_iff_kkt (y := y) hX hγ hw _).mp rfl
  rw [groupLassoFitted_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_eq_sum_groupSlice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases h0 : groupSlice (groupLassoEst X y γ w) g = 0
  · rw [h0, dotProduct_zero, vecNorm_zero, mul_zero, mul_zero]
  · set r := vecNorm (groupSlice (groupLassoEst X y γ w) g)
    have hr_ne : r ≠ 0 := (vecNorm_pos_iff.mpr h0).ne'
    rw [hkkt.1 g h0, smul_dotProduct, smul_eq_mul, dotProduct_self_eq_vecNorm_sq]
    change (γ * w g / r) * r ^ 2 = γ * (w g * r); field_simp [hr_ne]

private theorem vecNorm_sq_eq_sub_add_fitted (y yhat : Fin n → ℝ) :
    vecNorm y ^ 2 = vecNorm (y - yhat) ^ 2 + vecNorm yhat ^ 2 + 2 * ((y - yhat) ⬝ᵥ yhat) := by
  simp only [vecNorm_sq, dotProduct, Pi.sub_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem vecNorm_groupLassoFitted_le {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (y : Fin n → ℝ)
    {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    vecNorm (groupLassoFitted X y γ w) ≤ vecNorm y := by
  set yhat := groupLassoFitted X y γ w
  have hdot : 0 ≤ (y - yhat) ⬝ᵥ yhat := by
    rw [residual_dotProduct_groupLassoFitted y hX hγ hw]
    exact mul_nonneg hγ (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hw g) (vecNorm_nonneg _))
  nlinarith [vecNorm_sq_eq_sub_add_fitted y yhat, sq_nonneg (vecNorm (y - yhat)),
    vecNorm_nonneg yhat, vecNorm_nonneg y]

theorem vecNorm_sub_groupLassoFitted_le {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (y : Fin n → ℝ)
    {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    vecNorm (y - groupLassoFitted X y γ w) ≤ vecNorm y := by
  set yhat := groupLassoFitted X y γ w
  have hdot : 0 ≤ (y - yhat) ⬝ᵥ yhat := by
    rw [residual_dotProduct_groupLassoFitted y hX hγ hw]
    exact mul_nonneg hγ (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hw g) (vecNorm_nonneg _))
  nlinarith [vecNorm_sq_eq_sub_add_fitted y yhat, sq_nonneg (vecNorm yhat),
    vecNorm_nonneg (y - yhat), vecNorm_nonneg y]

theorem residual_dotProduct_adaLassoFitted {X : Matrix (Fin n) (Fin p) ℝ} (y : Fin n → ℝ)
    {γ : ℝ} {w : Fin p → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j) :
    (y - adaLassoFitted X y γ w) ⬝ᵥ adaLassoFitted X y γ w =
      γ * ∑ j : Fin p, w j * |adaLassoEst X y γ w j| := by
  rw [← groupLassoFitted_singleton_eq_adaLassoFitted y hX hγ hw,
    residual_dotProduct_groupLassoFitted y (injective_submatrix_singleton hX) hγ hw,
    groupLassoEst_singleton_eq_adaLassoEst y hX hγ hw]
  exact congrArg (γ * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [vecNorm_fin_one]; rfl)

theorem vecNorm_adaLassoFitted_le {X : Matrix (Fin n) (Fin p) ℝ} (y : Fin n → ℝ) {γ : ℝ}
    {w : Fin p → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j) :
    vecNorm (adaLassoFitted X y γ w) ≤ vecNorm y := by
  rw [← groupLassoFitted_singleton_eq_adaLassoFitted y hX hγ hw]
  exact vecNorm_groupLassoFitted_le y (injective_submatrix_singleton hX) hγ hw

theorem vecNorm_sub_adaLassoFitted_le {X : Matrix (Fin n) (Fin p) ℝ} (y : Fin n → ℝ) {γ : ℝ}
    {w : Fin p → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j) :
    vecNorm (y - adaLassoFitted X y γ w) ≤ vecNorm y := by
  rw [← groupLassoFitted_singleton_eq_adaLassoFitted y hX hγ hw]
  exact vecNorm_sub_groupLassoFitted_le y (injective_submatrix_singleton hX) hγ hw

/-- Fundamental variational perturbation inequality for Group Lasso across $(y, \gamma, w)$. -/
theorem groupLassoEst_variational_bound {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    {y₁ y₂ : Fin n → ℝ} {γ₁ γ₂ : ℝ} {w₁ w₂ : Fin G → ℝ} (hX : Function.Injective X.mulVec)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hw₁ : ∀ g, 0 ≤ w₁ g) (hw₂ : ∀ g, 0 ≤ w₂ g) :
    vecNorm (X *ᵥ (groupLassoEst X y₁ γ₁ w₁ - groupLassoEst X y₂ γ₂ w₂)) ^ 2 ≤
      (y₁ - y₂) ⬝ᵥ (X *ᵥ (groupLassoEst X y₁ γ₁ w₁ - groupLassoEst X y₂ γ₂ w₂)) +
        ∑ g : Fin G, (γ₁ * w₁ g - γ₂ * w₂ g) *
          (vecNorm (groupSlice (groupLassoEst X y₂ γ₂ w₂) g) -
            vecNorm (groupSlice (groupLassoEst X y₁ γ₁ w₁) g)) := by
  set β₁ := groupLassoEst X y₁ γ₁ w₁
  set β₂ := groupLassoEst X y₂ γ₂ w₂
  have hv₁ := dotProduct_sub_le_penalty_of_isGroupLassoKKT hγ₁ hw₁
    ((eq_groupLassoEst_iff_kkt (y := y₁) hX hγ₁ hw₁ β₁).mp rfl) β₂
  have hv₂ := dotProduct_sub_le_penalty_of_isGroupLassoKKT hγ₂ hw₂
    ((eq_groupLassoEst_iff_kkt (y := y₂) hX hγ₂ hw₂ β₂).mp rfl) β₁
  have hlhs : (X *ᵥ (β₂ - β₁)) ⬝ᵥ (y₁ - X *ᵥ β₁) + (X *ᵥ (β₁ - β₂)) ⬝ᵥ (y₂ - X *ᵥ β₂) =
      vecNorm (X *ᵥ (β₁ - β₂)) ^ 2 - (y₁ - y₂) ⬝ᵥ (X *ᵥ (β₁ - β₂)) := by
    rw [← dotProduct_self_eq_vecNorm_sq (X *ᵥ (β₁ - β₂))]
    simp only [dotProduct, Matrix.mulVec_sub, Pi.sub_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs : (∑ g : Fin G, γ₁ * w₁ g * (vecNorm (groupSlice β₂ g) - vecNorm (groupSlice β₁ g))) +
      (∑ g : Fin G, γ₂ * w₂ g * (vecNorm (groupSlice β₁ g) - vecNorm (groupSlice β₂ g))) =
      ∑ g : Fin G, (γ₁ * w₁ g - γ₂ * w₂ g) *
        (vecNorm (groupSlice β₂ g) - vecNorm (groupSlice β₁ g)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ ↦ by ring
  linarith

/-- Variational perturbation inequality for Adaptive Lasso across $(y, \gamma, w)$. -/
theorem adaLassoEst_variational_bound {X : Matrix (Fin n) (Fin p) ℝ}
    {y₁ y₂ : Fin n → ℝ} {γ₁ γ₂ : ℝ} {w₁ w₂ : Fin p → ℝ} (hX : Function.Injective X.mulVec)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hw₁ : ∀ j, 0 ≤ w₁ j) (hw₂ : ∀ j, 0 ≤ w₂ j) :
    vecNorm (X *ᵥ (adaLassoEst X y₁ γ₁ w₁ - adaLassoEst X y₂ γ₂ w₂)) ^ 2 ≤
      (y₁ - y₂) ⬝ᵥ (X *ᵥ (adaLassoEst X y₁ γ₁ w₁ - adaLassoEst X y₂ γ₂ w₂)) +
        ∑ j : Fin p, (γ₁ * w₁ j - γ₂ * w₂ j) *
          (|adaLassoEst X y₂ γ₂ w₂ j| - |adaLassoEst X y₁ γ₁ w₁ j|) := by
  have hb := groupLassoEst_variational_bound (injective_submatrix_singleton hX) hγ₁ hγ₂ hw₁ hw₂
    (y₁ := y₁) (y₂ := y₂)
  rw [groupLassoEst_singleton_eq_adaLassoEst y₁ hX hγ₁ hw₁,
    groupLassoEst_singleton_eq_adaLassoEst y₂ hX hγ₂ hw₂] at hb
  have hmul : X.submatrix id (singletonGroupEquiv p) *ᵥ
      (adaLassoEst X y₁ γ₁ w₁ ∘ singletonGroupEquiv p -
        adaLassoEst X y₂ γ₂ w₂ ∘ singletonGroupEquiv p) =
      X *ᵥ (adaLassoEst X y₁ γ₁ w₁ - adaLassoEst X y₂ γ₂ w₂) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, submatrix_singleton_mulVec,
      submatrix_singleton_mulVec]; congr 2
  rw [hmul] at hb
  refine hb.trans_eq (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [vecNorm_fin_one, vecNorm_fin_one]; rfl

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `groupLassoFitted` in `y`. -/
theorem vecNorm_groupLassoFitted_sub_le {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (y₁ y₂ : Fin n → ℝ) {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec)
    (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) :
    vecNorm (groupLassoFitted X y₁ γ w - groupLassoFitted X y₂ γ w) ≤ vecNorm (y₁ - y₂) := by
  have hb := groupLassoEst_variational_bound hX hγ hγ hw hw (y₁ := y₁) (y₂ := y₂)
  simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero] at hb
  have hfit : groupLassoFitted X y₁ γ w - groupLassoFitted X y₂ γ w =
      X *ᵥ (groupLassoEst X y₁ γ w - groupLassoEst X y₂ γ w) := by
    rw [groupLassoFitted_def, groupLassoFitted_def, Matrix.mulVec_sub]
  rw [← hfit] at hb
  set d := groupLassoFitted X y₁ γ w - groupLassoFitted X y₂ γ w
  have hcs := dotProduct_le_vecNorm_mul_vecNorm (y₁ - y₂) d
  by_cases hd : vecNorm d = 0
  · rw [hd]; exact vecNorm_nonneg (y₁ - y₂)
  · have hd_pos : 0 < vecNorm d := lt_of_le_of_ne (vecNorm_nonneg d) (Ne.symm hd)
    nlinarith

theorem vecNorm_adaLassoFitted_sub_le {X : Matrix (Fin n) (Fin p) ℝ} (y₁ y₂ : Fin n → ℝ)
    {γ : ℝ} {w : Fin p → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j) :
    vecNorm (adaLassoFitted X y₁ γ w - adaLassoFitted X y₂ γ w) ≤ vecNorm (y₁ - y₂) := by
  rw [← groupLassoFitted_singleton_eq_adaLassoFitted y₁ hX hγ hw,
    ← groupLassoFitted_singleton_eq_adaLassoFitted y₂ hX hγ hw]
  exact vecNorm_groupLassoFitted_sub_le y₁ y₂ (injective_submatrix_singleton hX) hγ hw

private theorem exists_pos_mulVec_le_mul_vecNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) : ∃ M > 0, ∀ v : κ → ℝ, vecNorm (X *ᵥ v) ≤ M * vecNorm v := by
  set S : ℝ := ∑ i : ι, vecNorm (X i) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨S + 1, by linarith, fun v ↦ ?_⟩
  have hsq : vecNorm (X *ᵥ v) ^ 2 ≤ S * vecNorm v ^ 2 := by
    rw [vecNorm_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs := abs_dotProduct_le_vecNorm_mul_vecNorm (X i) v
    have hmv : (X *ᵥ v) i = X i ⬝ᵥ v := rfl
    rw [hmv, ← sq_abs, ← mul_pow]
    nlinarith [abs_nonneg (X i ⬝ᵥ v), mul_nonneg (vecNorm_nonneg (X i)) (vecNorm_nonneg v)]
  have hub : S * vecNorm v ^ 2 ≤ ((S + 1) * vecNorm v) ^ 2 := by
    have : S ≤ (S + 1) ^ 2 := by nlinarith [sq_nonneg S]
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  nlinarith [hsq.trans hub, vecNorm_nonneg (X *ᵥ v), mul_nonneg (by linarith : 0 ≤ S + 1)
    (vecNorm_nonneg v)]

/-- Joint Lipschitz perturbation bound for `groupLassoEst` in `(y, γ, w)`. -/
theorem exists_lipschitz_groupLassoEst {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) :
    ∃ C > 0, ∀ (y₁ y₂ : Fin n → ℝ) (γ₁ γ₂ : ℝ) (w₁ w₂ : Fin G → ℝ),
      0 ≤ γ₁ → 0 ≤ γ₂ → (∀ g, 0 ≤ w₁ g) → (∀ g, 0 ≤ w₂ g) →
      vecNorm (groupLassoEst X y₁ γ₁ w₁ - groupLassoEst X y₂ γ₂ w₂) ≤
        C * (vecNorm (y₁ - y₂) + ∑ g : Fin G, |γ₁ * w₁ g - γ₂ * w₂ g|) := by
  obtain ⟨c, hc_pos, hc_low⟩ := exists_pos_mul_vecNorm_sq_le_mulVec_sq hX
  obtain ⟨M, hM_pos, hM_up⟩ := exists_pos_mulVec_le_mul_vecNorm X
  set K : ℝ := max M 1 / c
  have hK_pos : 0 < K := div_pos (lt_of_lt_of_le hM_pos (le_max_left _ _)) hc_pos
  refine ⟨K, hK_pos, fun y₁ y₂ γ₁ γ₂ w₁ w₂ hγ₁ hγ₂ hw₁ hw₂ ↦ ?_⟩
  set β₁ := groupLassoEst X y₁ γ₁ w₁
  set β₂ := groupLassoEst X y₂ γ₂ w₂
  set δ := β₁ - β₂
  have hnonneg_rhs : 0 ≤ vecNorm (y₁ - y₂) + ∑ g : Fin G, |γ₁ * w₁ g - γ₂ * w₂ g| :=
    add_nonneg (vecNorm_nonneg _) (Finset.sum_nonneg fun g _ ↦ abs_nonneg _)
  by_cases hδ : vecNorm δ = 0
  · rw [hδ]; exact mul_nonneg hK_pos.le hnonneg_rhs
  · have hδ_pos : 0 < vecNorm δ := lt_of_le_of_ne (vecNorm_nonneg δ) (Ne.symm hδ)
    have hvar := groupLassoEst_variational_bound hX hγ₁ hγ₂ hw₁ hw₂ (y₁ := y₁) (y₂ := y₂)
    have h1 : (y₁ - y₂) ⬝ᵥ (X *ᵥ δ) ≤ max M 1 * vecNorm (y₁ - y₂) * vecNorm δ :=
      calc (y₁ - y₂) ⬝ᵥ (X *ᵥ δ)
          ≤ vecNorm (y₁ - y₂) * vecNorm (X *ᵥ δ) := dotProduct_le_vecNorm_mul_vecNorm _ _
        _ ≤ vecNorm (y₁ - y₂) * (M * vecNorm δ) :=
            mul_le_mul_of_nonneg_left (hM_up δ) (vecNorm_nonneg _)
        _ ≤ vecNorm (y₁ - y₂) * (max M 1 * vecNorm δ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_left M 1) hδ_pos.le) (vecNorm_nonneg _)
        _ = max M 1 * vecNorm (y₁ - y₂) * vecNorm δ := by ring
    have h2_raw : ∑ g : Fin G, (γ₁ * w₁ g - γ₂ * w₂ g) *
        (vecNorm (groupSlice β₂ g) - vecNorm (groupSlice β₁ g)) ≤
        (∑ g : Fin G, |γ₁ * w₁ g - γ₂ * w₂ g|) * vecNorm δ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      have habs : |(γ₁ * w₁ g - γ₂ * w₂ g) *
          (vecNorm (groupSlice β₂ g) - vecNorm (groupSlice β₁ g))| =
          |γ₁ * w₁ g - γ₂ * w₂ g| * |vecNorm (groupSlice β₁ g) - vecNorm (groupSlice β₂ g)| := by
        rw [abs_mul, abs_sub_comm (vecNorm (groupSlice β₂ g))]
      have hslice : |vecNorm (groupSlice β₁ g) - vecNorm (groupSlice β₂ g)| ≤ vecNorm δ :=
        (abs_vecNorm_sub_vecNorm_le _ _).trans
          (by rw [← groupSlice_sub]; exact vecNorm_groupSlice_le δ g)
      exact (le_abs_self _).trans (habs ▸ mul_le_mul_of_nonneg_left hslice (abs_nonneg _))
    have h2 : ∑ g : Fin G, (γ₁ * w₁ g - γ₂ * w₂ g) *
        (vecNorm (groupSlice β₂ g) - vecNorm (groupSlice β₁ g)) ≤
        max M 1 * (∑ g : Fin G, |γ₁ * w₁ g - γ₂ * w₂ g|) * vecNorm δ := by
      refine h2_raw.trans ?_
      have hsum_nn : 0 ≤ ∑ g : Fin G, |γ₁ * w₁ g - γ₂ * w₂ g| :=
        Finset.sum_nonneg fun g _ ↦ abs_nonneg _
      have hm := mul_le_mul_of_nonneg_right (le_max_right M 1) hsum_nn
      simpa [one_mul] using mul_le_mul_of_nonneg_right hm hδ_pos.le
    have hlow : c * vecNorm δ ^ 2 ≤
        max M 1 * (vecNorm (y₁ - y₂) + ∑ g : Fin G, |γ₁ * w₁ g - γ₂ * w₂ g|) * vecNorm δ := by
      have hring : max M 1 * vecNorm (y₁ - y₂) * vecNorm δ +
          max M 1 * (∑ g : Fin G, |γ₁ * w₁ g - γ₂ * w₂ g|) * vecNorm δ =
        max M 1 * (vecNorm (y₁ - y₂) + ∑ g : Fin G, |γ₁ * w₁ g - γ₂ * w₂ g|) * vecNorm δ := by
        ring
      linarith [hc_low δ, hvar, h1, h2, hring]
    have hcancel : c * vecNorm δ ≤
        max M 1 * (vecNorm (y₁ - y₂) + ∑ g : Fin G, |γ₁ * w₁ g - γ₂ * w₂ g|) := by nlinarith
    dsimp [K]; rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos, mul_comm]; exact hcancel

/-- Joint Lipschitz perturbation bound for `adaLassoEst` in `(y, γ, w)`. -/
theorem exists_lipschitz_adaLassoEst {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) :
    ∃ C > 0, ∀ (y₁ y₂ : Fin n → ℝ) (γ₁ γ₂ : ℝ) (w₁ w₂ : Fin p → ℝ),
      0 ≤ γ₁ → 0 ≤ γ₂ → (∀ j, 0 ≤ w₁ j) → (∀ j, 0 ≤ w₂ j) →
      vecNorm (adaLassoEst X y₁ γ₁ w₁ - adaLassoEst X y₂ γ₂ w₂) ≤
        C * (vecNorm (y₁ - y₂) + ∑ j : Fin p, |γ₁ * w₁ j - γ₂ * w₂ j|) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_lipschitz_groupLassoEst (injective_submatrix_singleton hX)
  refine ⟨C, hC_pos, fun y₁ y₂ γ₁ γ₂ w₁ w₂ hγ₁ hγ₂ hw₁ hw₂ ↦ ?_⟩
  have hb := hC y₁ y₂ γ₁ γ₂ w₁ w₂ hγ₁ hγ₂ hw₁ hw₂
  rw [groupLassoEst_singleton_eq_adaLassoEst y₁ hX hγ₁ hw₁,
    groupLassoEst_singleton_eq_adaLassoEst y₂ hX hγ₂ hw₂] at hb
  have hnorm : vecNorm (adaLassoEst X y₁ γ₁ w₁ ∘ singletonGroupEquiv p -
      adaLassoEst X y₂ γ₂ w₂ ∘ singletonGroupEquiv p) =
      vecNorm (adaLassoEst X y₁ γ₁ w₁ - adaLassoEst X y₂ γ₂ w₂) := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp ?_
    rw [vecNorm_sq, vecNorm_sq]
    have h := (singletonGroupEquiv p).sum_comp
      (fun j ↦ (adaLassoEst X y₁ γ₁ w₁ j - adaLassoEst X y₂ γ₂ w₂ j) ^ 2)
    exact h
  rwa [hnorm] at hb

/-- Active coordinate set $\mathcal{A}(\beta) = \{j : \beta_j \ne 0\}$. -/
noncomputable def adaLassoActiveSet (β : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun j ↦ β j ≠ 0)

theorem adaLassoActiveSet_def (β : Fin p → ℝ) :
    adaLassoActiveSet β = Finset.univ.filter (fun j ↦ β j ≠ 0) := by rfl

@[simp, grind =]
theorem mem_adaLassoActiveSet_iff {β : Fin p → ℝ} {j : Fin p} :
    j ∈ adaLassoActiveSet β ↔ β j ≠ 0 := by simp [adaLassoActiveSet_def]

/-- Order isomorphism $\pi : A \simeq_o \mathrm{Fin}\,|A|$ enumerating `A` in increasing order. -/
def activeOrderIso (A : Finset (Fin p)) : A ≃o Fin A.card := (A.orderIsoOfFin rfl).symm

theorem activeOrderIso_def (A : Finset (Fin p)) :
    activeOrderIso A = (A.orderIsoOfFin rfl).symm := by rfl

@[simp, grind =]
theorem activeOrderIso_apply (A : Finset (Fin p)) (j : A) :
    activeOrderIso A j = (A.orderIsoOfFin rfl).symm j := by rfl

@[simp, grind =]
theorem activeOrderIso_symm_apply (A : Finset (Fin p)) (i : Fin A.card) :
    (activeOrderIso A).symm i = A.orderIsoOfFin rfl i := by rfl

/-- Design submatrix $X_A \in \mathbb{R}^{n \times |A|}$ sorted in increasing coordinate order. -/
def activeDesignSubmatrix (X : Matrix (Fin n) (Fin p) ℝ) (A : Finset (Fin p)) :
    Matrix (Fin n) (Fin A.card) ℝ :=
  X.submatrix id (fun i ↦ (A.orderIsoOfFin rfl i).1)

theorem activeDesignSubmatrix_def (X : Matrix (Fin n) (Fin p) ℝ) (A : Finset (Fin p)) :
    activeDesignSubmatrix X A = X.submatrix id (fun i ↦ (A.orderIsoOfFin rfl i).1) := by rfl

@[simp, grind =]
theorem activeDesignSubmatrix_apply (X : Matrix (Fin n) (Fin p) ℝ) (A : Finset (Fin p))
    (k : Fin n) (i : Fin A.card) :
    activeDesignSubmatrix X A k i = X k (A.orderIsoOfFin rfl i).1 := by rfl

theorem activeDesignSubmatrix_activeOrderIso (X : Matrix (Fin n) (Fin p) ℝ) (A : Finset (Fin p))
    (k : Fin n) (j : A) : activeDesignSubmatrix X A k (activeOrderIso A j) = X k j.1 := by
  simp [activeDesignSubmatrix_apply, activeOrderIso_apply]

theorem activeDesignSubmatrix_mulVec_of_support (X : Matrix (Fin n) (Fin p) ℝ)
    {A : Finset (Fin p)} {β : Fin p → ℝ} (hsupp : ∀ j, j ∉ A → β j = 0) :
    activeDesignSubmatrix X A *ᵥ (fun i ↦ β (A.orderIsoOfFin rfl i).1) = X *ᵥ β := by
  ext k; simp only [Matrix.mulVec, dotProduct, activeDesignSubmatrix_apply]
  have hf : Function.Injective (fun i : Fin A.card ↦ (A.orderIsoOfFin rfl i).1) :=
    Subtype.val_injective.comp (A.orderIsoOfFin rfl).injective
  rw [← Finset.sum_image (f := fun j ↦ X k j * β j) (fun _ _ _ _ h ↦ hf h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
  have hjA : j ∉ A := fun hj ↦ hj_not (Finset.mem_image.mpr
    ⟨(A.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
  rw [hsupp j hjA, mul_zero]

/-- Active scalar predictor coordinates $\mathcal{A}_p(\beta)$ in a grouped regression model. -/
noncomputable def groupActiveVars (β : GroupIdx nGroup → ℝ) : Finset (GroupIdx nGroup) :=
  Finset.univ.filter (fun idx ↦ β idx ≠ 0)

theorem groupActiveVars_def (β : GroupIdx nGroup → ℝ) :
    groupActiveVars β = Finset.univ.filter (fun idx ↦ β idx ≠ 0) := by rfl

@[simp, grind =]
theorem mem_groupActiveVars_iff {β : GroupIdx nGroup → ℝ} {idx : GroupIdx nGroup} :
    idx ∈ groupActiveVars β ↔ β idx ≠ 0 := by simp [groupActiveVars_def]

/-- Active groups $\mathcal{A}_G(\beta) = \{g : \beta_g \ne 0\}$ in a grouped regression model. -/
noncomputable def groupActiveSet (β : GroupIdx nGroup → ℝ) : Finset (Fin G) :=
  Finset.univ.filter (fun g ↦ groupSlice β g ≠ 0)

theorem groupActiveSet_def (β : GroupIdx nGroup → ℝ) :
    groupActiveSet β = Finset.univ.filter (fun g ↦ groupSlice β g ≠ 0) := by rfl

@[simp, grind =]
theorem mem_groupActiveSet_iff {β : GroupIdx nGroup → ℝ} {g : Fin G} :
    g ∈ groupActiveSet β ↔ groupSlice β g ≠ 0 := by simp [groupActiveSet_def]

theorem card_groupActiveSet_le_card_groupActiveVars (β : GroupIdx nGroup → ℝ) :
    (groupActiveSet β).card ≤ (groupActiveVars β).card := by
  have hsub : groupActiveSet β ⊆ (groupActiveVars β).image Sigma.fst := fun g hg ↦ by
    rw [mem_groupActiveSet_iff] at hg
    have hex : ∃ k : Fin (nGroup g), β ⟨g, k⟩ ≠ 0 := by
      by_contra hall; push Not at hall; exact hg (funext hall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.mem_image.mpr ⟨⟨g, k⟩, mem_groupActiveVars_iff.mpr hk, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Predictor coordinate index sigma type restricted to `S : Finset (Fin G)`. -/
abbrev ActiveGroupIdx {G : ℕ} (nGroup : Fin G → ℕ) (S : Finset (Fin G)) : Type :=
  Σ g : S, Fin (nGroup g.1)

/-- Design submatrix $X_S$ retaining predictor columns belonging to groups in `S`. -/
def groupActiveDesign (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (S : Finset (Fin G)) :
    Matrix (Fin n) (ActiveGroupIdx nGroup S) ℝ :=
  X.submatrix id (fun idx ↦ ⟨idx.1.1, idx.2⟩)

theorem groupActiveDesign_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (S : Finset (Fin G)) :
    groupActiveDesign X S = X.submatrix id (fun idx ↦ ⟨idx.1.1, idx.2⟩) := by rfl

@[simp, grind =]
theorem groupActiveDesign_apply (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (S : Finset (Fin G))
    (i : Fin n) (idx : ActiveGroupIdx nGroup S) :
    groupActiveDesign X S i idx = X i ⟨idx.1.1, idx.2⟩ := by simp [groupActiveDesign]

theorem groupActiveDesign_mulVec_of_support (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    {S : Finset (Fin G)} {β : GroupIdx nGroup → ℝ}
    (hsupp : ∀ g, g ∉ S → groupSlice β g = 0) :
    groupActiveDesign X S *ᵥ (fun idx ↦ β ⟨idx.1.1, idx.2⟩) = X *ᵥ β := by
  ext i; simp only [Matrix.mulVec, dotProduct, groupActiveDesign_apply]
  have hf : Function.Injective
      (fun idx : ActiveGroupIdx nGroup S ↦ (⟨idx.1.1, idx.2⟩ : GroupIdx nGroup)) := by
    intro ⟨⟨g₁, _⟩, k₁⟩ ⟨⟨g₂, _⟩, k₂⟩ h; cases h; rfl
  rw [← Finset.sum_image (f := fun idx : GroupIdx nGroup ↦ X i idx * β idx)
    (fun _ _ _ _ h ↦ hf h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun ⟨g, k⟩ _ hnot ↦ ?_
  have hgS : g ∉ S := fun hg ↦ hnot (Finset.mem_image.mpr ⟨⟨⟨g, hg⟩, k⟩, Finset.mem_univ _, rfl⟩)
  have h0 : β ⟨g, k⟩ = 0 := congrFun (hsupp g hgS) k
  rw [h0, mul_zero]

private theorem injective_submatrix_of_injective {ι κ α : Type*} [Fintype α] [Fintype κ]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {f : α → κ}
    (hf : Function.Injective f) : Function.Injective (X.submatrix id f).mulVec := by
  classical
  let extZero : (α → ℝ) → (κ → ℝ) := fun u k ↦ if h : ∃ a : α, f a = k then u h.choose else 0
  have hext_apply : ∀ (u : α → ℝ) (a : α), extZero u (f a) = u a := fun u a ↦ by
    dsimp [extZero]; split_ifs with h
    · exact congrArg u (hf h.choose_spec)
    · exact absurd ⟨a, rfl⟩ h
  have hmul : ∀ u : α → ℝ, X *ᵥ extZero u = X.submatrix id f *ᵥ u := fun u ↦ by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hext_apply]
    · intro k _ hk_not
      rw [Finset.mem_image] at hk_not
      have hk : ¬ ∃ a : α, f a = k := fun ⟨a, ha⟩ ↦ hk_not ⟨a, Finset.mem_univ a, ha⟩
      have h0 : extZero u k = 0 := by dsimp [extZero]; split_ifs; rfl
      rw [h0, mul_zero]
  intro u v huv; rw [← hmul u, ← hmul v] at huv
  have heq := hX huv; ext a; rw [← hext_apply u a, ← hext_apply v a, heq]

/-- Full column rank of `X` implies full column rank of `activeDesignSubmatrix X A`. -/
theorem injective_activeDesignSubmatrix {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (A : Finset (Fin p)) :
    Function.Injective (activeDesignSubmatrix X A).mulVec :=
  injective_submatrix_of_injective hX (Subtype.val_injective.comp (A.orderIsoOfFin rfl).injective)

theorem posDef_gramMatrix_activeDesignSubmatrix {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (A : Finset (Fin p)) :
    (ProbabilityTheory.gramMatrix (activeDesignSubmatrix X A)).PosDef :=
  (ProbabilityTheory.posDef_gramMatrix_iff_injective _).mpr (injective_activeDesignSubmatrix hX A)

theorem isUnit_det_gramMatrix_activeDesignSubmatrix {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (A : Finset (Fin p)) :
    IsUnit (ProbabilityTheory.gramMatrix (activeDesignSubmatrix X A)).det :=
  (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective _).mpr
    (injective_activeDesignSubmatrix hX A)

/-- Full column rank of `X` implies full column rank of `groupActiveDesign X S`. -/
theorem injective_groupActiveDesign {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (S : Finset (Fin G)) :
    Function.Injective (groupActiveDesign X S).mulVec := by
  refine injective_submatrix_of_injective hX ?_
  intro ⟨⟨g₁, hg₁⟩, k₁⟩ ⟨⟨g₂, hg₂⟩, k₂⟩ h; cases h; rfl

theorem posDef_gramMatrix_groupActiveDesign {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (S : Finset (Fin G)) :
    (ProbabilityTheory.gramMatrix (groupActiveDesign X S)).PosDef :=
  (ProbabilityTheory.posDef_gramMatrix_iff_injective _).mpr (injective_groupActiveDesign hX S)

theorem isUnit_det_gramMatrix_groupActiveDesign {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (S : Finset (Fin G)) :
    IsUnit (ProbabilityTheory.gramMatrix (groupActiveDesign X S)).det :=
  (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective _).mpr (injective_groupActiveDesign hX S)

/-- Non-transition regularity condition for Adaptive Lasso: strict dual slack on inactive indices.
-/
def IsRegularAdaLasso (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin p → ℝ) : Prop :=
  ∀ j : Fin p, adaLassoEst X y γ w j = 0 →
    |(Xᵀ *ᵥ (y - adaLassoFitted X y γ w)) j| < γ * w j

theorem isRegularAdaLasso_def (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin p → ℝ) :
    IsRegularAdaLasso X y γ w =
      (∀ j : Fin p, adaLassoEst X y γ w j = 0 →
        |(Xᵀ *ᵥ (y - adaLassoFitted X y γ w)) j| < γ * w j) := by rfl

@[simp, grind =]
theorem isRegularAdaLasso_iff (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin p → ℝ) :
    IsRegularAdaLasso X y γ w ↔
      ∀ j : Fin p, adaLassoEst X y γ w j = 0 →
        |(Xᵀ *ᵥ (y - adaLassoFitted X y γ w)) j| < γ * w j := by rfl

theorem adaLassoEst_eq_zero_of_dual_lt {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {γ : ℝ}
    {w : Fin p → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ j, 0 ≤ w j)
    {j : Fin p} (hlt : |(Xᵀ *ᵥ (y - adaLassoFitted X y γ w)) j| < γ * w j) :
    adaLassoEst X y γ w j = 0 := by
  by_contra hne
  have hkkt := (eq_adaLassoEst_iff_kkt (y := y) hX hγ hw _).mp rfl
  have hact := hkkt.1 j hne
  rw [← adaLassoFitted_def] at hact
  have hsign : |Real.sign (adaLassoEst X y γ w j)| = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ hne with hs | hs <;> simp [hs]
  rw [hact, abs_mul, abs_of_nonneg (mul_nonneg hγ (hw j)), hsign, mul_one] at hlt
  exact lt_irrefl _ hlt

/-- Non-transition regularity condition for Group Lasso: strict dual slack on inactive groups. -/
def IsRegularGroupLasso (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin G → ℝ) : Prop :=
  ∀ g : Fin G, groupSlice (groupLassoEst X y γ w) g = 0 →
    vecNorm (groupSlice (Xᵀ *ᵥ (y - groupLassoFitted X y γ w)) g) < γ * w g

theorem isRegularGroupLasso_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin G → ℝ) :
    IsRegularGroupLasso X y γ w =
      (∀ g : Fin G, groupSlice (groupLassoEst X y γ w) g = 0 →
        vecNorm (groupSlice (Xᵀ *ᵥ (y - groupLassoFitted X y γ w)) g) < γ * w g) := by rfl

@[simp, grind =]
theorem isRegularGroupLasso_iff (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n → ℝ) (γ : ℝ)
    (w : Fin G → ℝ) :
    IsRegularGroupLasso X y γ w ↔
      ∀ g : Fin G, groupSlice (groupLassoEst X y γ w) g = 0 →
        vecNorm (groupSlice (Xᵀ *ᵥ (y - groupLassoFitted X y γ w)) g) < γ * w g := by rfl

theorem groupSlice_groupLassoEst_eq_zero_of_dual_lt {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    {y : Fin n → ℝ} {γ : ℝ} {w : Fin G → ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g) {g : Fin G}
    (hlt : vecNorm (groupSlice (Xᵀ *ᵥ (y - groupLassoFitted X y γ w)) g) < γ * w g) :
    groupSlice (groupLassoEst X y γ w) g = 0 := by
  by_contra hne
  have hkkt := (eq_groupLassoEst_iff_kkt (y := y) hX hγ hw _).mp rfl
  have hact := hkkt.1 g hne
  rw [← groupLassoFitted_def] at hact
  set r := vecNorm (groupSlice (groupLassoEst X y γ w) g)
  have hr_pos : 0 < r := vecNorm_pos_iff.mpr hne
  rw [hact, vecNorm_smul, abs_of_nonneg (div_nonneg (mul_nonneg hγ (hw g)) hr_pos.le),
    div_mul_cancel₀ _ hr_pos.ne'] at hlt
  exact lt_irrefl _ hlt

end BoundsAndActiveSets

end Papers.arxiv_2511_21595
