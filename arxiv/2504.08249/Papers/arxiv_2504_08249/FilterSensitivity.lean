module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damola Ajeyemi, Saber Jafarpour, Emiliano
   Dall'Anese, "Neural Network-assisted Interval Reachability for Systems with Control Barrier
   Function-Based Safe Controllers", arXiv:2504.08249 (v1), https://arxiv.org/abs/2504.08249.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08249.FilterRegularity

import PaperLib.Optimization.NonlinearProgramming.CRCQ
import Papers.arxiv_2504_08249.FilterConvexBridge

/-!
# Parametric QP Sensitivity, Local Lipschitz Safety Filters, and ODE Well-Posedness

Formalization in Lean under standard Lean axioms of the parametric convex-program sensitivity
analysis, local Lipschitz continuity of the optimization-based safety filter $v(x)$ and filtered
closed-loop vector field $\tilde{f}(x) + g(x) v(x)$ under Assumption 2 (MFCQ and CRCQ, citing Liu
1995 Theorem 3.6), local existence and uniqueness of forward trajectories of the filtered system,
and a non-degenerate planar ($n = m = 2, N = L = 1$) benchmark witness from Section 2.2 of Ajeyemi,
Jafarpour, and Dall'Anese, *Neural Network-assisted Interval Reachability for Systems with Control
Barrier Function-Based Safe Controllers* (`arXiv:2504.08249v1`).

## Main declarations

- **Affine performance constraints and polyhedral QP representation**: `IsAffineInTheta`,
  `isAffineInTheta_elim0`, `cbfConstraintNormal`, `cbfConstraintRhs`,
  `mem_cbfFeasibleSet_iff_inner_le`, `cbfFeasibleSet_eq_polyhedron`,
  `mem_activeConstraintSet_iff_inner_eq`, `constraintGradTheta_apply_of_affine`.
- **Parametric QP / convex-program local Lipschitz continuity**: `SatisfiesAssumption2On`,
  `locallyLipschitzOn_cbfFilter_of_affine_on`, `locallyLipschitzOn_cbfFilter_of_affine`,
  `locallyLipschitzOn_filteredField_of_affine`, `locallyLipschitzOn_cbfFilter_of_contDiff`,
  `locallyLipschitzOn_filteredField_of_contDiff`, `locallyLipschitz_filteredField_of_contDiff`,
  `locallyLipschitzOn_cbfFilter_on`, `locallyLipschitzOn_cbfFilter`,
  `locallyLipschitzOn_filteredField`, `locallyLipschitzOn_cbfFilter_of_contDiff2`,
  `locallyLipschitzOn_filteredField_of_contDiff2`, `locallyLipschitz_filteredField_of_contDiff2`.
- **Local existence and uniqueness for Eq. (2)**:
  `exists_local_filteredODESol_of_affine`, `exists_local_filteredODESol_of_contDiff`,
  `eqOn_filteredODESol_of_affine`, `eqOn_filteredODESol_of_contDiff`,
  `exists_local_filteredODESol`, `exists_local_filteredODESol_of_contDiff2`,
  `eqOn_filteredODESol`, `eqOn_filteredODESol_of_contDiff2`.
- **Planar non-vacuity witnesses**: `exists_planar_cbfFilter_witness`,
  `exists_planar_locallyLipschitz_cbfFilter_witness`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 2.2 (lines 179–186):
  - Linearly constrained QP reduction when $\ell_i(\theta, x)$ is affine in $\theta$:
    `IsAffineInTheta`, `cbfConstraintNormal`, `cbfConstraintRhs`, `cbfFeasibleSet_eq_polyhedron`.
  - Local Lipschitz continuity of $x \mapsto v(x)$ and $x \mapsto \tilde{f}(x) + g(x)v(x)$ under
    Assumption 2 (citing Liu 1995 Theorem 3.6): general convex $C^{1,1}$ case via
    `exists_locallyLipschitz_parametricConvexProjection_of_mfcq_constantRank`
    (`locallyLipschitzOn_cbfFilter`, `locallyLipschitzOn_filteredField`,
    `locallyLipschitzOn_filteredField_of_contDiff2`), and the $\theta$-affine QP specialization via
    `Optimization.exists_locallyLipschitz_parametricProjection_of_mfcq_constantRank`
    (`locallyLipschitzOn_cbfFilter_of_affine`, `locallyLipschitzOn_filteredField_of_affine`).
  - Existence and uniqueness of solutions to Eq. (2):
    `exists_local_filteredODESol`, `eqOn_filteredODESol`,
    `exists_local_filteredODESol_of_affine`, `eqOn_filteredODESol_of_affine`.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Pointwise

namespace Papers.arxiv_2504_08249

/-! ### 1. Affine Performance Constraints and Polyhedral Feasible-Set Representation -/

section AffineConstraints

/-- Predicate asserting that each additional operational/performance constraint $\ell_j(\theta, x)$
is affine in $\theta \in \mathbb{R}^m$ with normal $a_j(x) \in \mathbb{R}^m$ and offset
$b_j(x) \in \mathbb{R}$, i.e., $\ell_j(\theta, x) = a_j(x) \cdot \theta - b_j(x)$. -/
def IsAffineInTheta {n m L : ℕ} (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)) (b : Fin L → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ j θ x, ℓ j θ x = a j x ⬝ᵥ θ - b j x

/-- Definitional unfolding of `IsAffineInTheta`. -/
theorem isAffineInTheta_def {n m L : ℕ} (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)) (b : Fin L → (Fin n → ℝ) → ℝ) :
    IsAffineInTheta ℓ a b = ∀ j θ x, ℓ j θ x = a j x ⬝ᵥ θ - b j x := by rfl

@[grind =]
theorem isAffineInTheta_iff {n m L : ℕ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)} {b : Fin L → (Fin n → ℝ) → ℝ} :
    IsAffineInTheta ℓ a b ↔ ∀ j θ x, ℓ j θ x = a j x ⬝ᵥ θ - b j x := Iff.rfl

/-- Empty constraint families ($L = 0$) vacuously satisfy `IsAffineInTheta`. -/
theorem isAffineInTheta_elim0 {n m : ℕ} :
    IsAffineInTheta (Fin.elim0 : Fin 0 → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) Fin.elim0 Fin.elim0 :=
  fun j ↦ Fin.elim0 j

/-- Every `θ`-affine constraint `ℓ j · x` is convex on `Set.univ` and $C^1$ in `θ`. -/
theorem IsAffineInTheta.convexOn_and_contDiff {n m L : ℕ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)} {b : Fin L → (Fin n → ℝ) → ℝ}
    (hℓ : IsAffineInTheta ℓ a b) (j : Fin L) (x : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun θ ↦ ℓ j θ x) ∧ ContDiff ℝ 1 (fun θ ↦ ℓ j θ x) := by
  let L_j : (Fin m → ℝ) →L[ℝ] ℝ := ∑ p : Fin m, a j x p • ContinuousLinearMap.proj p
  have hfun : (fun θ : Fin m → ℝ ↦ ℓ j θ x) = fun θ ↦ L_j θ - b j x := by
    ext θ
    rw [hℓ j θ x, sum_apply, dotProduct]
    congr 1
  rw [hfun]
  refine ⟨⟨convex_univ, fun u _ v _ c₁ c₂ _ _ hc ↦ ?_⟩, L_j.contDiff.sub contDiff_const⟩
  change L_j (c₁ • u + c₂ • v) - b j x ≤ c₁ * (L_j u - b j x) + c₂ * (L_j v - b j x)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hb_eq : c₁ * b j x + c₂ * b j x = b j x := by rw [← add_mul, hc, one_mul]
  linarith

/-- Polyhedral normal vector $C(x, k) \in \mathbb{R}^m$ (`EuclideanSpace ℝ (Fin m)`) of the `k`-th
linear inequality constraint $\langle C(x, k), \theta \rangle \le d(x, k)$ in the safety-filter QP.
-/
noncomputable def cbfConstraintNormal {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (h : Fin N → (Fin n → ℝ) → ℝ) (a : Fin L → (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (k : Fin L ⊕ Fin N) : EuclideanSpace ℝ (Fin m) :=
  match k with
  | Sum.inl j => WithLp.toLp 2 (a j x)
  | Sum.inr i => WithLp.toLp 2 (fun p ↦ -fderiv ℝ (h i) x (sys.inputMatrix x *ᵥ Pi.single p 1))

/-- Definitional unfolding of `cbfConstraintNormal`. -/
theorem cbfConstraintNormal_def {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (h : Fin N → (Fin n → ℝ) → ℝ) (a : Fin L → (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (k : Fin L ⊕ Fin N) :
    cbfConstraintNormal sys h a x k =
      match k with
      | Sum.inl j => WithLp.toLp 2 (a j x)
      | Sum.inr i =>
          WithLp.toLp 2 (fun p ↦ -fderiv ℝ (h i) x (sys.inputMatrix x *ᵥ Pi.single p 1)) :=
  by rfl

@[simp, grind =]
theorem cbfConstraintNormal_inl {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (h : Fin N → (Fin n → ℝ) → ℝ) (a : Fin L → (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (j : Fin L) :
    cbfConstraintNormal sys h a x (Sum.inl j) = WithLp.toLp 2 (a j x) := by rfl

@[simp, grind =]
theorem cbfConstraintNormal_inr {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (h : Fin N → (Fin n → ℝ) → ℝ) (a : Fin L → (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (i : Fin N) :
    cbfConstraintNormal sys h a x (Sum.inr i) =
      WithLp.toLp 2 (fun p ↦ -fderiv ℝ (h i) x (sys.inputMatrix x *ᵥ Pi.single p 1)) := by rfl

/-- Polyhedral right-hand side $d(x, k) \in \mathbb{R}$ of the `k`-th linear inequality constraint
$\langle C(x, k), \theta \rangle \le d(x, k)$ in the safety-filter QP. -/
noncomputable def cbfConstraintRhs {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (b : Fin L → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (k : Fin L ⊕ Fin N) : ℝ :=
  match k with
  | Sum.inl j => b j x
  | Sum.inr i => fderiv ℝ (h i) x (sys.nominalField κ x) + α i (h i x)

/-- Definitional unfolding of `cbfConstraintRhs`. -/
theorem cbfConstraintRhs_def {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (b : Fin L → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (k : Fin L ⊕ Fin N) :
    cbfConstraintRhs sys κ h α b x k =
      match k with
      | Sum.inl j => b j x
      | Sum.inr i => fderiv ℝ (h i) x (sys.nominalField κ x) + α i (h i x) := by rfl

@[simp, grind =]
theorem cbfConstraintRhs_inl {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (b : Fin L → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (j : Fin L) :
    cbfConstraintRhs sys κ h α b x (Sum.inl j) = b j x := by rfl

@[simp, grind =]
theorem cbfConstraintRhs_inr {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (b : Fin L → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (i : Fin N) :
    cbfConstraintRhs sys κ h α b x (Sum.inr i) =
      fderiv ℝ (h i) x (sys.nominalField κ x) + α i (h i x) := by rfl

private lemma inner_toLp_left {m : ℕ} (u : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    ⟪WithLp.toLp 2 u, θ⟫_ℝ = u ⬝ᵥ θ.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_cbfConstraintNormal_inr_eq {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (h : Fin N → (Fin n → ℝ) → ℝ) (a : Fin L → (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (i : Fin N) (θ : EuclideanSpace ℝ (Fin m)) :
    ⟪cbfConstraintNormal sys h a x (Sum.inr i), θ⟫_ℝ =
      -fderiv ℝ (h i) x (sys.inputMatrix x *ᵥ θ.ofLp) := by
  rw [cbfConstraintNormal_inr, inner_toLp_left, dotProduct]
  have hvec : θ.ofLp = ∑ p : Fin m, θ.ofLp p • Pi.single p (1 : ℝ) := by
    ext q; simp [Finset.sum_apply, Pi.single_apply]
  have hmul : sys.inputMatrix x *ᵥ θ.ofLp =
      ∑ p : Fin m, θ.ofLp p • (sys.inputMatrix x *ᵥ Pi.single p 1) := by
    conv_lhs => rw [hvec]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Matrix.mulVec_smul _ _ _
  rw [hmul, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, smul_eq_mul]; ring

private lemma field_add_eq_nominal_add_mulVec {n m : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) (v : Fin m → ℝ) :
    sys.field (κ x + v) x = sys.nominalField κ x + sys.inputMatrix x *ᵥ v := by
  rw [ControlAffineSystem.field_apply, ControlAffineSystem.nominalField_apply,
    ControlAffineSystem.field_apply, Matrix.mulVec_add, add_assoc]

/-- Under `IsAffineInTheta ℓ a b`, a vector `θ ∈ EuclideanSpace ℝ (Fin m)` belongs to
`cbfFeasibleSet sys κ h α ℓ x` if and only if it satisfies all linear inequalities
`⟪cbfConstraintNormal sys h a x k, θ⟫_ℝ ≤ cbfConstraintRhs sys κ h α b x k`. -/
theorem mem_cbfFeasibleSet_iff_inner_le {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)} {b : Fin L → (Fin n → ℝ) → ℝ}
    (hℓ : IsAffineInTheta ℓ a b) {x : Fin n → ℝ} {θ : EuclideanSpace ℝ (Fin m)} :
    θ ∈ cbfFeasibleSet sys κ h α ℓ x ↔
      ∀ k : Fin L ⊕ Fin N,
        ⟪cbfConstraintNormal sys h a x k, θ⟫_ℝ ≤ cbfConstraintRhs sys κ h α b x k := by
  rw [mem_cbfFeasibleSet_iff]
  constructor
  · rintro ⟨hperf, hcbf⟩ (j | i)
    · rw [cbfConstraintNormal_inl, cbfConstraintRhs_inl, inner_toLp_left]
      have hj := hperf j; rw [hℓ j θ.ofLp x] at hj; linarith
    · rw [inner_cbfConstraintNormal_inr_eq, cbfConstraintRhs_inr]
      have hi := hcbf i; rw [field_add_eq_nominal_add_mulVec, map_add] at hi; linarith
  · intro hall
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have hj := hall (Sum.inl j)
      rw [cbfConstraintNormal_inl, cbfConstraintRhs_inl, inner_toLp_left] at hj
      rw [hℓ j θ.ofLp x]; linarith
    · have hi := hall (Sum.inr i)
      rw [inner_cbfConstraintNormal_inr_eq, cbfConstraintRhs_inr] at hi
      rw [field_add_eq_nominal_add_mulVec, map_add]; linarith

/-- Polyhedral characterization of `cbfFeasibleSet sys κ h α ℓ x` under `IsAffineInTheta ℓ a b`. -/
theorem cbfFeasibleSet_eq_polyhedron {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)} {b : Fin L → (Fin n → ℝ) → ℝ}
    (hℓ : IsAffineInTheta ℓ a b) (x : Fin n → ℝ) :
    cbfFeasibleSet sys κ h α ℓ x =
      {θ : EuclideanSpace ℝ (Fin m) |
        ∀ k : Fin L ⊕ Fin N,
          ⟪cbfConstraintNormal sys h a x k, θ⟫_ℝ ≤ cbfConstraintRhs sys κ h α b x k} := by
  ext θ; exact mem_cbfFeasibleSet_iff_inner_le (sys := sys) hℓ

/-- Under `IsAffineInTheta ℓ a b`, a constraint index `k` is active at `(θ, x)` if and only if
`⟪cbfConstraintNormal sys h a x k, WithLp.toLp 2 θ⟫_ℝ = cbfConstraintRhs sys κ h α b x k`. -/
theorem mem_activeConstraintSet_iff_inner_eq {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)} {b : Fin L → (Fin n → ℝ) → ℝ}
    (hℓ : IsAffineInTheta ℓ a b) {θ : Fin m → ℝ} {x : Fin n → ℝ} {k : Fin L ⊕ Fin N} :
    k ∈ activeConstraintSet sys κ h α ℓ θ x ↔
      ⟪cbfConstraintNormal sys h a x k, WithLp.toLp 2 θ⟫_ℝ =
        cbfConstraintRhs sys κ h α b x k := by
  rcases k with j | i
  · rw [mem_activeConstraintSet_inl_iff, hℓ j θ x, cbfConstraintNormal_inl,
      cbfConstraintRhs_inl, inner_toLp_left]
    exact sub_eq_zero
  · rw [mem_activeConstraintSet_inr_iff, field_add_eq_nominal_add_mulVec, map_add,
      inner_cbfConstraintNormal_inr_eq, cbfConstraintRhs_inr]
    change fderiv ℝ (h i) x (sys.nominalField κ x) + fderiv ℝ (h i) x (sys.inputMatrix x *ᵥ θ) +
        α i (h i x) = 0 ↔
      -fderiv ℝ (h i) x (sys.inputMatrix x *ᵥ θ) =
        fderiv ℝ (h i) x (sys.nominalField κ x) + α i (h i x)
    constructor <;> intro h0 <;> linarith

/-- Under `IsAffineInTheta ℓ a b`, `constraintGradTheta sys κ h α ℓ k θ x` is independent of `θ`
and acts on `dir : Fin m → ℝ` by `⟪cbfConstraintNormal sys h a x k, WithLp.toLp 2 dir⟫_ℝ`. -/
theorem constraintGradTheta_apply_of_affine {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)} {b : Fin L → (Fin n → ℝ) → ℝ}
    (hℓ : IsAffineInTheta ℓ a b) (k : Fin L ⊕ Fin N) (θ dir : Fin m → ℝ) (x : Fin n → ℝ) :
    constraintGradTheta sys κ h α ℓ k θ x dir =
      ⟪cbfConstraintNormal sys h a x k, WithLp.toLp 2 dir⟫_ℝ := by
  rcases k with j | i
  · rw [constraintGradTheta_inl (sys := sys), cbfConstraintNormal_inl, inner_toLp_left]
    let L_j : (Fin m → ℝ) →L[ℝ] ℝ := ∑ p : Fin m, a j x p • ContinuousLinearMap.proj p
    have hfun : (fun θ' : Fin m → ℝ ↦ ℓ j θ' x) = fun θ' ↦ L_j θ' - b j x := by
      ext θ'
      rw [hℓ j θ' x, sum_apply, dotProduct]
      congr 1
    rw [hfun, (L_j.hasFDerivAt.sub_const (b j x)).fderiv, sum_apply, dotProduct]
    rfl
  · rw [constraintGradTheta_inr_apply (sys := sys), inner_cbfConstraintNormal_inr_eq]

end AffineConstraints

/-! ### 2. Parametric QP Sensitivity and Local Lipschitz Safety Filters -/

section ParametricLipschitz

/-- Domain-localized form of `SatisfiesAssumption2` on a state subset `U : Set (Fin n → ℝ)`. -/
def SatisfiesAssumption2On {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (U : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ U,
    (∀ j : Fin L, ConvexOn ℝ Set.univ (fun θ ↦ ℓ j θ x) ∧ ContDiff ℝ 1 (fun θ ↦ ℓ j θ x)) ∧
    (cbfFeasibleSet sys κ h α ℓ x).Nonempty ∧
    ∀ θ : Fin m → ℝ, WithLp.toLp 2 θ ∈ cbfFeasibleSet sys κ h α ℓ x →
      SatisfiesMFCQAt sys κ h α ℓ θ x ∧ SatisfiesCRCQAt sys κ h α ℓ θ x

/-- Definitional unfolding of `SatisfiesAssumption2On`. -/
theorem satisfiesAssumption2On_def {n m N L : ℕ} (sys : ControlAffineSystem n m)
    (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (U : Set (Fin n → ℝ)) :
    SatisfiesAssumption2On sys κ h α ℓ U =
      (∀ x ∈ U,
        (∀ j : Fin L, ConvexOn ℝ Set.univ (fun θ ↦ ℓ j θ x) ∧ ContDiff ℝ 1 (fun θ ↦ ℓ j θ x)) ∧
        (cbfFeasibleSet sys κ h α ℓ x).Nonempty ∧
        ∀ θ : Fin m → ℝ, WithLp.toLp 2 θ ∈ cbfFeasibleSet sys κ h α ℓ x →
          SatisfiesMFCQAt sys κ h α ℓ θ x ∧ SatisfiesCRCQAt sys κ h α ℓ θ x) := by rfl

@[grind =]
theorem satisfiesAssumption2On_iff {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} :
    SatisfiesAssumption2On sys κ h α ℓ U ↔
      ∀ x ∈ U,
        (∀ j : Fin L, ConvexOn ℝ Set.univ (fun θ ↦ ℓ j θ x) ∧ ContDiff ℝ 1 (fun θ ↦ ℓ j θ x)) ∧
        (cbfFeasibleSet sys κ h α ℓ x).Nonempty ∧
        ∀ θ : Fin m → ℝ, WithLp.toLp 2 θ ∈ cbfFeasibleSet sys κ h α ℓ x →
          SatisfiesMFCQAt sys κ h α ℓ θ x ∧ SatisfiesCRCQAt sys κ h α ℓ θ x := Iff.rfl

/-- On `Set.univ`, `SatisfiesAssumption2On` coincides with `SatisfiesAssumption2`. -/
theorem satisfiesAssumption2On_univ {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} :
    SatisfiesAssumption2On sys κ h α ℓ Set.univ ↔ SatisfiesAssumption2 sys κ h α ℓ := by
  rw [satisfiesAssumption2On_iff, satisfiesAssumption2_iff]
  exact ⟨fun h x ↦ h x (Set.mem_univ x), fun h x _ ↦ h x⟩

/-- Global `SatisfiesAssumption2` implies `SatisfiesAssumption2On` on every subset `U`. -/
theorem SatisfiesAssumption2.satisfiesAssumption2On {n m N L : ℕ}
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (U : Set (Fin n → ℝ)) :
    SatisfiesAssumption2On sys κ h α ℓ U :=
  fun x _ ↦ satisfiesAssumption2_iff.mp hA2 x

private noncomputable def euclideanToPiDualLinearEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ) where
  toFun w :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) w).comp
      (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap
  invFun L :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      (L.comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap)
  map_add' _ _ := by ext dir; simp
  map_smul' _ _ := by ext dir; simp
  left_inv w := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext v; simp
  right_inv L := by
    ext dir
    change ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        (L.comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap)))
      (WithLp.toLp 2 dir) = L dir
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl

private lemma euclideanToPiDualLinearEquiv_eq_constraintGradTheta {n m N L : ℕ}
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)} {b : Fin L → (Fin n → ℝ) → ℝ}
    (hℓ : IsAffineInTheta ℓ a b) (k : Fin L ⊕ Fin N) (θ : Fin m → ℝ) (x : Fin n → ℝ) :
    euclideanToPiDualLinearEquiv m (cbfConstraintNormal sys h a x k) =
      constraintGradTheta sys κ h α ℓ k θ x := by
  ext dir; rw [constraintGradTheta_apply_of_affine sys κ h α ℓ hℓ]; rfl

private lemma locallyLipschitzOn_of_locallyLipschitz {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : LocallyLipschitz f) (U : Set X) : LocallyLipschitzOn U f :=
  fun x _ ↦ let ⟨K, s, hs, hlip⟩ := hf x; ⟨K, s, nhdsWithin_le_nhds hs, hlip⟩

private lemma locallyLipschitz_iff_univ {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    LocallyLipschitzOn Set.univ f ↔ LocallyLipschitz f :=
  ⟨fun hf x ↦ by
    obtain ⟨K, s, hs, hlip⟩ := hf (Set.mem_univ x)
    rw [nhdsWithin_univ] at hs; exact ⟨K, s, hs, hlip⟩,
   fun hf ↦ locallyLipschitzOn_of_locallyLipschitz hf Set.univ⟩

private lemma locallyLipschitzOn_comp_lipschitzWith {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {K : ℝ≥0} {g : Y → Z} (hg : LipschitzWith K g) {U : Set X} {f : X → Y}
    (hf : LocallyLipschitzOn U f) : LocallyLipschitzOn U (fun x ↦ g (f x)) :=
  fun _ hx ↦ let ⟨Kf, s, hs, hlip⟩ := hf hx; ⟨K * Kf, s, hs, hg.comp_lipschitzOnWith hlip⟩

private lemma locallyLipschitzOn_comp_locallyLipschitz {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {g : Y → Z} (hg : LocallyLipschitz g) {U : Set X} {f : X → Y}
    (hf : LocallyLipschitzOn U f) : LocallyLipschitzOn U (fun x ↦ g (f x)) := by
  intro x hx
  obtain ⟨Kf, sf, hsf, hlipf⟩ := hf hx
  obtain ⟨Kg, sg, hsg, hlipg⟩ := hg (f x)
  have hcont : ContinuousWithinAt f sf x :=
    hlipf.continuousOn.continuousWithinAt (mem_of_mem_nhdsWithin hx hsf)
  have hpre : f ⁻¹' sg ∈ 𝓝[U] x :=
    Filter.mem_of_superset (inter_mem hsf (hcont.mono_of_mem_nhdsWithin hsf hsg)) fun _ hz ↦ hz.2
  refine ⟨Kg * Kf, sf ∩ f ⁻¹' sg, inter_mem hsf hpre, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hu v hv
  rw [NNReal.coe_mul, mul_assoc]
  exact (hlipg.dist_le_mul (f u) hu.2 (f v) hv.2).trans
    (mul_le_mul_of_nonneg_left (hlipf.dist_le_mul u hu.1 v hv.1) Kg.coe_nonneg)

private lemma locallyLipschitzOn_add_normed {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {U : Set X} {f g : X → E}
    (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g) :
    LocallyLipschitzOn U (fun x ↦ f x + g x) := by
  intro x hx
  obtain ⟨Kf, sf, hsf, hlipf⟩ := hf hx; obtain ⟨Kg, sg, hsg, hlipg⟩ := hg hx
  refine ⟨Kf + Kg, sf ∩ sg, inter_mem hsf hsg, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rw [dist_eq_norm, add_sub_add_comm, NNReal.coe_add, add_mul]
  have h1 : ‖f u - f v‖ ≤ Kf * dist u v := by
    simpa only [dist_eq_norm] using hlipf.dist_le_mul u hu.1 v hv.1
  have h2 : ‖g u - g v‖ ≤ Kg * dist u v := by
    simpa only [dist_eq_norm] using hlipg.dist_le_mul u hu.2 v hv.2
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma locallyLipschitzOn_neg_normed {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {U : Set X} {f : X → E}
    (hf : LocallyLipschitzOn U f) : LocallyLipschitzOn U (fun x ↦ -f x) := by
  intro x hx
  obtain ⟨Kf, sf, hsf, hlipf⟩ := hf hx
  refine ⟨Kf, sf, hsf, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  simpa only [dist_neg_neg] using hlipf.dist_le_mul u hu v hv

private lemma locallyLipschitzOn_clm_apply {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X} {D : X → (E →L[ℝ] F)} {w : X → E}
    (hD : LocallyLipschitzOn U D) (hw : LocallyLipschitzOn U w) :
    LocallyLipschitzOn U (fun x ↦ D x (w x)) := by
  intro x hx
  obtain ⟨KD, sD, hsD, hlipD⟩ := hD hx; obtain ⟨Kw, sw, hsw, hlipw⟩ := hw hx
  let s : Set X := sD ∩ sw ∩ Metric.ball x 1
  have hs : s ∈ 𝓝[U] x :=
    inter_mem (inter_mem hsD hsw) (nhdsWithin_le_nhds (Metric.ball_mem_nhds x zero_lt_one))
  let MD : ℝ≥0 := KD + ‖D x‖₊; let Mw : ℝ≥0 := Kw + ‖w x‖₊
  refine ⟨KD * Mw + MD * Kw, s, hs, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hwy : ‖w y‖ ≤ (Mw : ℝ) := (norm_le_norm_sub_add (w y) (w x)).trans <| by
    have hd1 : ‖w y - w x‖ ≤ Kw * dist y x := by
      simpa only [dist_eq_norm] using hlipw.dist_le_mul y hy.1.2 x (mem_of_mem_nhdsWithin hx hsw)
    have hd2 := hd1.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy.2).le Kw.coe_nonneg)
    have hcoe : (Mw : ℝ) = Kw + ‖w x‖ := by simp only [Mw, NNReal.coe_add, coe_nnNorm]
    linarith
  have hDz : ‖D z‖ ≤ (MD : ℝ) := (norm_le_norm_sub_add (D z) (D x)).trans <| by
    have hd1 : ‖D z - D x‖ ≤ KD * dist z x := by
      simpa only [dist_eq_norm] using hlipD.dist_le_mul z hz.1.1 x (mem_of_mem_nhdsWithin hx hsD)
    have hd2 := hd1.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hz.2).le KD.coe_nonneg)
    have hcoe : (MD : ℝ) = KD + ‖D x‖ := by simp only [MD, NNReal.coe_add, coe_nnNorm]
    linarith
  have hsplit : D y (w y) - D z (w z) = (D y - D z) (w y) + D z (w y - w z) := by
    simp only [sub_apply, map_sub]; abel
  rw [dist_eq_norm, hsplit]
  have hD_yz : ‖D y - D z‖ ≤ KD * dist y z := by
    simpa only [dist_eq_norm] using hlipD.dist_le_mul y hy.1.1 z hz.1.1
  have hw_yz : ‖w y - w z‖ ≤ Kw * dist y z := by
    simpa only [dist_eq_norm] using hlipw.dist_le_mul y hy.1.2 z hz.1.2
  have ht1 : ‖(D y - D z) (w y)‖ ≤ (KD : ℝ) * (Mw : ℝ) * dist y z := calc
    ‖(D y - D z) (w y)‖ ≤ ‖D y - D z‖ * ‖w y‖ := (D y - D z).le_opNorm (w y)
    _ ≤ (KD * dist y z) * (Mw : ℝ) := mul_le_mul hD_yz hwy (norm_nonneg _) (by positivity)
    _ = (KD : ℝ) * (Mw : ℝ) * dist y z := by ring
  have ht2 : ‖D z (w y - w z)‖ ≤ (MD : ℝ) * (Kw : ℝ) * dist y z := calc
    ‖D z (w y - w z)‖ ≤ ‖D z‖ * ‖w y - w z‖ := (D z).le_opNorm (w y - w z)
    _ ≤ (MD : ℝ) * (Kw * dist y z) := mul_le_mul hDz hw_yz (norm_nonneg _) MD.coe_nonneg
    _ = (MD : ℝ) * (Kw : ℝ) * dist y z := by ring
  calc ‖(D y - D z) (w y) + D z (w y - w z)‖
    _ ≤ ‖(D y - D z) (w y)‖ + ‖D z (w y - w z)‖ := norm_add_le _ _
    _ ≤ (KD : ℝ) * (Mw : ℝ) * dist y z + (MD : ℝ) * (Kw : ℝ) * dist y z := add_le_add ht1 ht2
    _ = ↑(KD * Mw + MD * Kw) * dist y z := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring

private noncomputable def matrixMulVecCLM (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] ((Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (Matrix.mulVecLin M).toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext v i; simp
      map_smul' := fun _ _ ↦ by ext v i; simp }

private lemma locallyLipschitzOn_mulVec {X : Type*} [PseudoMetricSpace X] {n m : ℕ}
    {U : Set X} {G : X → Matrix (Fin n) (Fin m) ℝ} {w : X → (Fin m → ℝ)}
    (hG : LocallyLipschitzOn U G) (hw : LocallyLipschitzOn U w) :
    LocallyLipschitzOn U (fun x ↦ G x *ᵥ w x) :=
  locallyLipschitzOn_clm_apply
    (locallyLipschitzOn_comp_lipschitzWith (matrixMulVecCLM n m).lipschitzWith hG) hw

private lemma locallyLipschitzOn_of_pi {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {U : Set X} {f : X → (Fin m → ℝ)}
    (hf : ∀ p : Fin m, LocallyLipschitzOn U (fun x ↦ f x p)) :
    LocallyLipschitzOn U f := by
  intro x hx
  choose K s hs hlip using fun p : Fin m ↦ hf p hx
  refine ⟨∑ p : Fin m, K p, ⋂ p : Fin m, s p, Filter.iInter_mem.mpr hs,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro p
  have hp : dist (f y p) (f z p) ≤ K p * dist y z :=
    (hlip p).dist_le_mul y (Set.mem_iInter.mp hy p) z (Set.mem_iInter.mp hz p)
  have hle : (K p : ℝ) ≤ ↑(∑ q : Fin m, K q) := by
    rw [NNReal.coe_sum]
    exact Finset.single_le_sum (fun q _ ↦ (K q).coe_nonneg) (Finset.mem_univ p)
  exact hp.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)

private lemma locallyLipschitzOn_toLp {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {U : Set X} {f : X → (Fin m → ℝ)} (hf : LocallyLipschitzOn U f) :
    LocallyLipschitzOn U (fun x ↦ WithLp.toLp 2 (f x)) :=
  locallyLipschitzOn_comp_lipschitzWith
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.lipschitzWith hf

private lemma inner_proj_le_zero_of_min_half_norm_sq {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hconv : Convex ℝ K) {ξ₀ : EuclideanSpace ℝ (Fin m)}
    (hξ₀ : ξ₀ ∈ K) (hmin : ∀ w ∈ K, (1 / 2 : ℝ) * ‖ξ₀‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2)
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ∈ K) :
    ⟪(0 : EuclideanSpace ℝ (Fin m)) - ξ₀, ξ - ξ₀⟫_ℝ ≤ 0 := by
  rw [zero_sub, inner_neg_left, neg_nonpos]
  by_contra hneg; push Not at hneg
  let δ : ℝ := -⟪ξ₀, ξ - ξ₀⟫_ℝ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let t : ℝ := min 1 (δ / (‖ξ - ξ₀‖ ^ 2 + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hwt_mem : (1 - t) • ξ₀ + t • ξ ∈ K :=
    hconv hξ₀ hξ (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (by ring)
  have hwt_eq : (1 - t) • ξ₀ + t • ξ = ξ₀ + t • (ξ - ξ₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hle := hmin _ hwt_mem
  rw [hwt_eq, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg ht_pos.le, mul_pow] at hle
  have ht_bound : t * (‖ξ - ξ₀‖ ^ 2 + 1) ≤ δ := by
    have h1 := mul_le_mul_of_nonneg_right
      (min_le_right 1 (δ / (‖ξ - ξ₀‖ ^ 2 + 1))) (by positivity : 0 ≤ ‖ξ - ξ₀‖ ^ 2 + 1)
    rwa [div_mul_cancel₀ _ (by positivity)] at h1
  have hinner : ⟪ξ₀, ξ - ξ₀⟫_ℝ = -δ := by dsimp [δ]; ring
  rw [hinner] at hle; nlinarith [mul_pos ht_pos hδ]

private lemma half_norm_sq_le_of_inner_proj_le_zero {m : ℕ} {p ξ : EuclideanSpace ℝ (Fin m)}
    (hproj : ⟪(0 : EuclideanSpace ℝ (Fin m)) - p, ξ - p⟫_ℝ ≤ 0) :
    (1 / 2 : ℝ) * ‖p‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
  rw [zero_sub, inner_neg_left] at hproj
  have hxi : ξ = p + (ξ - p) := by abel
  have hsq : ‖ξ‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, ξ - p⟫_ℝ + ‖ξ - p‖ ^ 2 := by
    conv_lhs => rw [hxi]
    exact norm_add_sq_real p (ξ - p)
  nlinarith [sq_nonneg ‖ξ - p‖]

private lemma norm_ofLp_le_euclidean {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    ‖w.ofLp‖ ≤ ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
  intro p
  have hsq : ‖w.ofLp p‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖w.ofLp q‖) (Finset.mem_univ p)
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) hsq

/-- **Local Lipschitz continuity of the safety filter on an open domain (`SatisfiesAssumption2On`)**
(via `Optimization.exists_locallyLipschitz_parametricProjection_of_mfcq_constantRank`): when the
additional constraints $\ell_j(\theta, x)$ are affine in $\theta$, `SatisfiesAssumption2On` holds
on an open set `U`, and the system/controller/barrier/constraint data are locally Lipschitz on `U`,
the safety filter `cbfFilter sys κ h α ℓ` is locally Lipschitz on `U`. -/
theorem locallyLipschitzOn_cbfFilter_of_affine_on {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)}
    {b : Fin L → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2On sys κ h α ℓ U) (hℓ : IsAffineInTheta ℓ a b)
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hh : ∀ i, LocallyLipschitzOn U (h i))
    (hh_deriv : ∀ i, LocallyLipschitzOn U (fderiv ℝ (h i))) (hα : ∀ i, LocallyLipschitz (α i))
    (ha : ∀ j, LocallyLipschitzOn U (a j)) (hb : ∀ j, LocallyLipschitzOn U (b j)) :
    LocallyLipschitzOn U (cbfFilter sys κ h α ℓ) := by
  have hnom : LocallyLipschitzOn U (sys.nominalField κ) := by
    have heq : sys.nominalField κ = fun x ↦ sys.drift x + sys.inputMatrix x *ᵥ κ x :=
      funext fun x ↦ ControlAffineSystem.nominalField_eq sys κ x
    rw [heq]; exact locallyLipschitzOn_add_normed hdrift (locallyLipschitzOn_mulVec hin hκ)
  have hC_lip : ∀ k : Fin L ⊕ Fin N,
      LocallyLipschitzOn U (fun x ↦ cbfConstraintNormal sys h a x k) := by
    rintro (j | i)
    · simpa only [cbfConstraintNormal_inl] using locallyLipschitzOn_toLp (ha j)
    · simpa only [cbfConstraintNormal_inr] using locallyLipschitzOn_toLp
        (locallyLipschitzOn_of_pi fun p ↦ locallyLipschitzOn_neg_normed
          (locallyLipschitzOn_clm_apply (hh_deriv i)
            (locallyLipschitzOn_mulVec hin
              (locallyLipschitzOn_of_locallyLipschitz (LipschitzWith.const _).locallyLipschitz U))))
  have hd_lip : ∀ k : Fin L ⊕ Fin N,
      LocallyLipschitzOn U (fun x ↦ cbfConstraintRhs sys κ h α b x k) := by
    rintro (j | i)
    · simpa only [cbfConstraintRhs_inl] using hb j
    · simpa only [cbfConstraintRhs_inr] using locallyLipschitzOn_add_normed
        (locallyLipschitzOn_clm_apply (hh_deriv i) hnom)
        (locallyLipschitzOn_comp_locallyLipschitz (hα i) (hh i))
  intro x₀ hx₀
  choose KC sC hsC hlipC using fun k : Fin L ⊕ Fin N ↦ hC_lip k hx₀
  choose Kd sd hsd hlipd using fun k : Fin L ⊕ Fin N ↦ hd_lip k hx₀
  have hnhds_eq : 𝓝[U] x₀ = 𝓝 x₀ := hU.nhdsWithin_eq hx₀
  have hS_mem : (U ∩ (⋂ k, sC k) ∩ (⋂ k, sd k)) ∈ 𝓝 x₀ :=
    inter_mem (inter_mem (hU.mem_nhds hx₀)
        (Filter.iInter_mem.mpr fun k ↦ hnhds_eq ▸ hsC k))
      (Filter.iInter_mem.mpr fun k ↦ hnhds_eq ▸ hsd k)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp hS_mem
  let L₀ : ℝ := ∑ k : Fin L ⊕ Fin N, ((KC k : ℝ) + (Kd k : ℝ))
  have hL₀_nn : 0 ≤ L₀ := Finset.sum_nonneg fun k _ ↦ by positivity
  let C := cbfConstraintNormal sys h a
  let d := cbfConstraintRhs sys κ h α b
  let A : (Fin n → ℝ) → Fin 0 → EuclideanSpace ℝ (Fin m) := fun _ ↦ Fin.elim0
  let bEq : (Fin n → ℝ) → Fin 0 → ℝ := fun _ ↦ Fin.elim0
  have hCLip_ball : ∀ k, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
      ‖C x k - C y k‖ ≤ L₀ * ‖x - y‖ := by
    intro k x hx y hy
    have h1 : ‖C x k - C y k‖ ≤ (KC k : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using
        (hlipC k).dist_le_mul x (Set.mem_iInter.mp (hball₀ hx).1.2 k)
          y (Set.mem_iInter.mp (hball₀ hy).1.2 k)
    have hsum : (KC k : ℝ) + (Kd k : ℝ) ≤ L₀ :=
      Finset.single_le_sum (f := fun q : Fin L ⊕ Fin N ↦ (KC q : ℝ) + (Kd q : ℝ))
        (fun q _ ↦ add_nonneg (KC q).coe_nonneg (Kd q).coe_nonneg) (Finset.mem_univ k)
    have hle : (KC k : ℝ) ≤ L₀ := (le_add_of_nonneg_right (Kd k).coe_nonneg).trans hsum
    exact h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  have hdLip_ball : ∀ k, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
      |d x k - d y k| ≤ L₀ * ‖x - y‖ := by
    intro k x hx y hy
    have h1 : |d x k - d y k| ≤ (Kd k : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using
        (hlipd k).dist_le_mul x (Set.mem_iInter.mp (hball₀ hx).2 k)
          y (Set.mem_iInter.mp (hball₀ hy).2 k)
    have hsum : (KC k : ℝ) + (Kd k : ℝ) ≤ L₀ :=
      Finset.single_le_sum (f := fun q : Fin L ⊕ Fin N ↦ (KC q : ℝ) + (Kd q : ℝ))
        (fun q _ ↦ add_nonneg (KC q).coe_nonneg (Kd q).coe_nonneg) (Finset.mem_univ k)
    have hle : (Kd k : ℝ) ≤ L₀ := (le_add_of_nonneg_left (KC k).coe_nonneg).trans hsum
    exact h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  obtain ⟨hℓ₀, hne₀, hqual₀⟩ := satisfiesAssumption2On_iff.mp hA2 x₀ hx₀
  let θ₀ : Fin m → ℝ := cbfFilter sys κ h α ℓ x₀
  let ξ₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 θ₀
  have hξ₀_mem : ξ₀ ∈ cbfFeasibleSet sys κ h α ℓ x₀ :=
    cbfFilter_mem_feasibleSet sys κ h α ℓ x₀ hne₀
  have hconv₀ : Convex ℝ (cbfFeasibleSet sys κ h α ℓ x₀) :=
    convex_cbfFeasibleSet sys κ h α ℓ x₀ fun j ↦ (hℓ₀ j).1
  have hcl₀ : IsClosed (cbfFeasibleSet sys κ h α ℓ x₀) :=
    isClosed_cbfFeasibleSet sys κ h α ℓ x₀ fun j ↦ (hℓ₀ j).2.continuous
  have hmin₀ := cbfFilter_half_norm_sq_le sys κ h α ℓ x₀ hne₀ hconv₀ hcl₀
  obtain ⟨hmfcq₀, hcrcq₀⟩ := hqual₀ θ₀ hξ₀_mem
  obtain ⟨d_mfcq, hd_mfcq⟩ := satisfiesMFCQAt_iff.mp hmfcq₀
  obtain ⟨V_crcq, hV_crcq, hrank_crcq⟩ := satisfiesCRCQAt_iff.mp hcrcq₀
  obtain ⟨r, hr, L_proj, hL_proj, P, _, hP_opt, hP_lip⟩ :=
    open PaperLib.Optimization in
    exists_locallyLipschitz_parametricProjection_of_mfcq_constantRank
      (v := fun _ : Fin n → ℝ ↦ (0 : EuclideanSpace ℝ (Fin m)))
      (A := A) (b := bEq) (C := C) (d := d) hr₀ hL₀_nn
      (fun _ _ _ _ ↦ by simp only [sub_self, norm_zero]; exact mul_nonneg hL₀_nn (norm_nonneg _))
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      hCLip_ball hdLip_ball linearIndependent_empty_type (ξ₀ := ξ₀)
      ⟨fun i ↦ Fin.elim0 i, (mem_cbfFeasibleSet_iff_inner_le hℓ).mp hξ₀_mem⟩
      (fun ξ _ hξ_le ↦ inner_proj_le_zero_of_min_half_norm_sq hconv₀ hξ₀_mem hmin₀
        ((mem_cbfFeasibleSet_iff_inner_le hℓ).mpr hξ_le))
      ⟨WithLp.toLp 2 d_mfcq, fun i ↦ Fin.elim0 i, fun k hk_eq ↦ by
        have hk_act : k ∈ activeConstraintSet sys κ h α ℓ θ₀ x₀ :=
          (mem_activeConstraintSet_iff_inner_eq hℓ).mpr hk_eq
        have hlt := hd_mfcq k hk_act
        rwa [constraintGradTheta_apply_of_affine sys κ h α ℓ hℓ] at hlt⟩
      (fun I hI_eq ↦ by
        let J : Set (Fin L ⊕ Fin N) := (I : Set (Fin L ⊕ Fin N))
        have hJ_sub : J ⊆ activeConstraintSet sys κ h α ℓ θ₀ x₀ :=
          fun k hk ↦ (mem_activeConstraintSet_iff_inner_eq hℓ).mpr (hI_eq k hk)
        have hpreV : (fun x : Fin n → ℝ ↦ (θ₀, x)) ⁻¹' V_crcq ∈ 𝓝 x₀ :=
          (continuous_const.prodMk continuous_id).continuousAt hV_crcq
        filter_upwards [hpreV] with x hxV
        have hrange_eq (z : Fin n → ℝ) :
            (euclideanToPiDualLinearEquiv m).toLinearMap ''
              Set.range (Sum.elim (A z) (fun j : I ↦ C z j.1)) =
            Set.range (fun k : J ↦ constraintGradTheta sys κ h α ℓ k θ₀ z) := by
          ext φ; constructor
          · rintro ⟨w, ⟨s, rfl⟩, rfl⟩
            rcases s with i | ⟨k, hk⟩
            · exact Fin.elim0 i
            · exact ⟨⟨k, hk⟩,
                (euclideanToPiDualLinearEquiv_eq_constraintGradTheta sys κ h α ℓ hℓ k θ₀ z).symm⟩
          · rintro ⟨⟨k, hk⟩, rfl⟩
            exact ⟨C z k, ⟨Sum.inr ⟨k, hk⟩, rfl⟩,
              euclideanToPiDualLinearEquiv_eq_constraintGradTheta sys κ h α ℓ hℓ k θ₀ z⟩
        have hfin_eq (z : Fin n → ℝ) :
            Module.finrank ℝ
              (Submodule.span ℝ (Set.range (Sum.elim (A z) (fun j : I ↦ C z j.1)))) =
            Module.finrank ℝ
              (Submodule.span ℝ
                (Set.range (fun k : J ↦ constraintGradTheta sys κ h α ℓ k θ₀ z))) := by
          let S := Set.range (Sum.elim (A z) (fun j : I ↦ C z j.1))
          have hlin :=
            ((euclideanToPiDualLinearEquiv m).submoduleMap (Submodule.span ℝ S)).finrank_eq
          rw [hlin, Submodule.map_span]
          dsimp only [S]
          rw [hrange_eq z]
        rw [hfin_eq x, hfin_eq x₀]
        exact hrank_crcq J hJ_sub (θ₀, x) hxV)
  let r₁ : ℝ := min r r₀
  have hr₁ : 0 < r₁ := lt_min hr hr₀
  have hP_eq : ∀ x ∈ Metric.ball x₀ r₁, cbfFilter sys κ h α ℓ x = (P x).ofLp := by
    intro x hx
    have hxr : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (min_le_left r r₀) hx
    have hxU : x ∈ U := (hball₀ (Metric.ball_subset_ball (min_le_right r r₀) hx)).1.1
    have hconv_x : Convex ℝ (cbfFeasibleSet sys κ h α ℓ x) :=
      convex_cbfFeasibleSet sys κ h α ℓ x fun j ↦ ((satisfiesAssumption2On_iff.mp hA2 x hxU).1 j).1
    obtain ⟨⟨_, hPx_le⟩, hPx_proj⟩ := hP_opt x hxr
    refine cbfFilter_eq_of_min_half_norm_sq sys κ h α ℓ x hconv_x
      ((mem_cbfFeasibleSet_iff_inner_le hℓ).mpr hPx_le) fun ξ hξ ↦ ?_
    exact half_norm_sq_le_of_inner_proj_le_zero
      (hPx_proj ξ (fun i ↦ Fin.elim0 i) ((mem_cbfFeasibleSet_iff_inner_le hℓ).mp hξ))
  refine ⟨⟨L_proj, hL_proj⟩, Metric.ball x₀ r₁,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hr₁),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, hP_eq x hx, hP_eq y hy]
  exact (norm_ofLp_le_euclidean (P x - P y)).trans
    (hP_lip x (Metric.ball_subset_ball (min_le_left r r₀) hx)
      y (Metric.ball_subset_ball (min_le_left r r₀) hy))

/-- **Local Lipschitz continuity of the safety filter `cbfFilter` under `SatisfiesAssumption2`**:
when $\ell_j(\theta, x)$ is affine in $\theta$, `SatisfiesAssumption2` holds, and the problem data
are locally Lipschitz on an open set `U`, `cbfFilter sys κ h α ℓ` is locally Lipschitz on `U`. -/
theorem locallyLipschitzOn_cbfFilter_of_affine {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)}
    {b : Fin L → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (hℓ : IsAffineInTheta ℓ a b)
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hh : ∀ i, LocallyLipschitzOn U (h i))
    (hh_deriv : ∀ i, LocallyLipschitzOn U (fderiv ℝ (h i))) (hα : ∀ i, LocallyLipschitz (α i))
    (ha : ∀ j, LocallyLipschitzOn U (a j)) (hb : ∀ j, LocallyLipschitzOn U (b j)) :
    LocallyLipschitzOn U (cbfFilter sys κ h α ℓ) :=
  locallyLipschitzOn_cbfFilter_of_affine_on hU (hA2.satisfiesAssumption2On U) hℓ
    hdrift hin hκ hh hh_deriv hα ha hb

/-- **Local Lipschitz continuity of the CBF-filtered vector field `filteredField`** on an open set
`U` under `SatisfiesAssumption2` and $\theta$-affine constraints. -/
theorem locallyLipschitzOn_filteredField_of_affine {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)}
    {b : Fin L → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (hℓ : IsAffineInTheta ℓ a b)
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hh : ∀ i, LocallyLipschitzOn U (h i))
    (hh_deriv : ∀ i, LocallyLipschitzOn U (fderiv ℝ (h i))) (hα : ∀ i, LocallyLipschitz (α i))
    (ha : ∀ j, LocallyLipschitzOn U (a j)) (hb : ∀ j, LocallyLipschitzOn U (b j)) :
    LocallyLipschitzOn U (filteredField sys κ h α ℓ) := by
  have hv := locallyLipschitzOn_cbfFilter_of_affine hU hA2 hℓ
    hdrift hin hκ hh hh_deriv hα ha hb
  have hnom : LocallyLipschitzOn U (sys.nominalField κ) := by
    have heq : sys.nominalField κ = fun x ↦ sys.drift x + sys.inputMatrix x *ᵥ κ x :=
      funext fun x ↦ ControlAffineSystem.nominalField_eq sys κ x
    rw [heq]; exact locallyLipschitzOn_add_normed hdrift (locallyLipschitzOn_mulVec hin hκ)
  have hff : filteredField sys κ h α ℓ =
      fun x ↦ sys.nominalField κ x + sys.inputMatrix x *ᵥ cbfFilter sys κ h α ℓ x :=
    funext fun x ↦ filteredField_apply sys κ h α ℓ x
  rw [hff]; exact locallyLipschitzOn_add_normed hnom (locallyLipschitzOn_mulVec hin hv)

private lemma locallyLipschitzOn_filteredField_of_cbfFilter {n m N L : ℕ}
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hv : LocallyLipschitzOn U (cbfFilter sys κ h α ℓ)) :
    LocallyLipschitzOn U (filteredField sys κ h α ℓ) := by
  have hnom : LocallyLipschitzOn U (sys.nominalField κ) := by
    have heq : sys.nominalField κ = fun x ↦ sys.drift x + sys.inputMatrix x *ᵥ κ x :=
      funext fun x ↦ ControlAffineSystem.nominalField_eq sys κ x
    rw [heq]; exact locallyLipschitzOn_add_normed hdrift (locallyLipschitzOn_mulVec hin hκ)
  have hff : filteredField sys κ h α ℓ =
      fun x ↦ sys.nominalField κ x + sys.inputMatrix x *ᵥ cbfFilter sys κ h α ℓ x :=
    funext fun x ↦ filteredField_apply sys κ h α ℓ x
  rw [hff]; exact locallyLipschitzOn_add_normed hnom (locallyLipschitzOn_mulVec hin hv)

private lemma locallyLipschitzOn_drift_of_isC1 {n m : ℕ} {sys : ControlAffineSystem n m}
    (hsys : sys.IsC1) (U : Set (Fin n → ℝ)) : LocallyLipschitzOn U sys.drift :=
  locallyLipschitzOn_of_locallyLipschitz hsys.locallyLipschitz_drift U

private lemma locallyLipschitzOn_input_of_isC1 {n m : ℕ} {sys : ControlAffineSystem n m}
    (hsys : sys.IsC1) (U : Set (Fin n → ℝ)) : LocallyLipschitzOn U sys.inputMatrix :=
  locallyLipschitzOn_of_locallyLipschitz hsys.locallyLipschitz_inputMatrix U

private lemma locallyLipschitzOn_of_contDiff1 {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 1 g)
    (U : Set E) : LocallyLipschitzOn U g :=
  locallyLipschitzOn_of_locallyLipschitz hg.locallyLipschitz U

private lemma locallyLipschitzOn_of_contDiff2 {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 2 g)
    (U : Set E) : LocallyLipschitzOn U g :=
  locallyLipschitzOn_of_locallyLipschitz (hg.of_le (by norm_num)).locallyLipschitz U

private lemma locallyLipschitzOn_fderiv_of_contDiff2 {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 2 g)
    (U : Set E) : LocallyLipschitzOn U (fderiv ℝ g) :=
  locallyLipschitzOn_of_locallyLipschitz (hg.fderiv_right (m := 1) (by norm_num)).locallyLipschitz U

/-- Smooth-data corollary for `cbfFilter`: if `sys.IsC1`, `ContDiff ℝ 1 κ`, `ContDiff ℝ 2 (h i)`,
`ContDiff ℝ 1 (α i)`, `ContDiff ℝ 1 (a j)`, and `ContDiff ℝ 1 (b j)`, then `cbfFilter` is locally
Lipschitz on every open set `U` under `SatisfiesAssumption2`. -/
theorem locallyLipschitzOn_cbfFilter_of_contDiff {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)}
    {b : Fin L → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (hℓ : IsAffineInTheta ℓ a b)
    (hsys : sys.IsC1) (hκ : ContDiff ℝ 1 κ) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hα : ∀ i, ContDiff ℝ 1 (α i)) (ha : ∀ j, ContDiff ℝ 1 (a j))
    (hb : ∀ j, ContDiff ℝ 1 (b j)) :
    LocallyLipschitzOn U (cbfFilter sys κ h α ℓ) :=
  locallyLipschitzOn_cbfFilter_of_affine hU hA2 hℓ
    (locallyLipschitzOn_drift_of_isC1 hsys U) (locallyLipschitzOn_input_of_isC1 hsys U)
    (locallyLipschitzOn_of_contDiff1 hκ U) (fun i ↦ locallyLipschitzOn_of_contDiff2 (hh i) U)
    (fun i ↦ locallyLipschitzOn_fderiv_of_contDiff2 (hh i) U) (fun i ↦ (hα i).locallyLipschitz)
    (fun j ↦ locallyLipschitzOn_of_contDiff1 (ha j) U)
    (fun j ↦ locallyLipschitzOn_of_contDiff1 (hb j) U)

/-- Smooth-data corollary for `filteredField`: if `sys.IsC1`, `ContDiff ℝ 1 κ`,
`ContDiff ℝ 2 (h i)`, `ContDiff ℝ 1 (α i)`, `ContDiff ℝ 1 (a j)`, and `ContDiff ℝ 1 (b j)`, then
`filteredField sys κ h α ℓ` is locally Lipschitz on every open set `U` under
`SatisfiesAssumption2`. -/
theorem locallyLipschitzOn_filteredField_of_contDiff {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)}
    {b : Fin L → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (hℓ : IsAffineInTheta ℓ a b)
    (hsys : sys.IsC1) (hκ : ContDiff ℝ 1 κ) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hα : ∀ i, ContDiff ℝ 1 (α i)) (ha : ∀ j, ContDiff ℝ 1 (a j))
    (hb : ∀ j, ContDiff ℝ 1 (b j)) :
    LocallyLipschitzOn U (filteredField sys κ h α ℓ) :=
  locallyLipschitzOn_filteredField_of_cbfFilter
    (locallyLipschitzOn_drift_of_isC1 hsys U) (locallyLipschitzOn_input_of_isC1 hsys U)
    (locallyLipschitzOn_of_contDiff1 hκ U)
    (locallyLipschitzOn_cbfFilter_of_contDiff hU hA2 hℓ hsys hκ hh hα ha hb)

/-- Global `LocallyLipschitz` corollary for `filteredField sys κ h α ℓ` under $C^1$/$C^2$ data. -/
theorem locallyLipschitz_filteredField_of_contDiff {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)}
    {b : Fin L → (Fin n → ℝ) → ℝ} (hA2 : SatisfiesAssumption2 sys κ h α ℓ)
    (hℓ : IsAffineInTheta ℓ a b) (hsys : sys.IsC1) (hκ : ContDiff ℝ 1 κ)
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hα : ∀ i, ContDiff ℝ 1 (α i))
    (ha : ∀ j, ContDiff ℝ 1 (a j)) (hb : ∀ j, ContDiff ℝ 1 (b j)) :
    LocallyLipschitz (filteredField sys κ h α ℓ) :=
  locallyLipschitz_iff_univ.mp <|
    locallyLipschitzOn_filteredField_of_contDiff isOpen_univ hA2 hℓ hsys hκ hh hα ha hb

private lemma locallyLipschitz_fderiv_fst_of_contDiff2 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E × F → ℝ} (hg : ContDiff ℝ 2 g) :
    LocallyLipschitz (fun p : E × F ↦ fderiv ℝ (fun e ↦ g (e, p.2)) p.1) := by
  let preInl : ((E × F) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × F) ℝ).flip (ContinuousLinearMap.inl ℝ E F)
  have heq : (fun p : E × F ↦ fderiv ℝ (fun e ↦ g (e, p.2)) p.1) =
      fun p ↦ preInl (fderiv ℝ g p) := by
    ext p : 1
    have hdg : HasFDerivAt g (fderiv ℝ g p) p := (hg.differentiable (by norm_num) p).hasFDerivAt
    have hline : HasFDerivAt (fun e : E ↦ (e, p.2)) (ContinuousLinearMap.inl ℝ E F) p.1 := by
      have h1 : (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F) =
          ContinuousLinearMap.inl ℝ E F := by
        ext e <;> simp
      rw [← h1]
      exact (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact (hdg.comp p.1 hline).fderiv
  rw [heq]
  exact preInl.lipschitzWith.locallyLipschitz.comp
    ((hg.fderiv_right (m := 1) (by norm_num)).locallyLipschitz)

/-- **Local Lipschitz continuity of `cbfFilter` for general convex $C^{1,1}$ constraints on an open
domain `U`** (via `cbfFilter_locallyLipschitzOn_of_convex` and
`exists_locallyLipschitz_parametricConvexProjection_of_mfcq_constantRank`): under
`SatisfiesAssumption2On`, locally Lipschitz system/barrier data on `U`, and jointly locally
Lipschitz `ℓ j` and `(θ, x) ↦ fderiv ℝ (fun θ' ↦ ℓ j θ' x) θ` on `Set.univ ×ˢ U`, `cbfFilter` is
locally Lipschitz on `U` without requiring `IsAffineInTheta`. -/
theorem locallyLipschitzOn_cbfFilter_on {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2On sys κ h α ℓ U)
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hh : ∀ i, LocallyLipschitzOn U (h i))
    (hh_deriv : ∀ i, LocallyLipschitzOn U (fderiv ℝ (h i))) (hα : ∀ i, LocallyLipschitz (α i))
    (hℓ_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ℓ j p.1 p.2))
    (hℓ_grad_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ fderiv ℝ (fun θ ↦ ℓ j θ p.2) p.1)) :
    LocallyLipschitzOn U (cbfFilter sys κ h α ℓ) :=
  cbfFilter_locallyLipschitzOn_of_convex hU (fun x hx ↦ satisfiesAssumption2On_iff.mp hA2 x hx)
    hdrift hin hκ hh hh_deriv hα hℓ_lip hℓ_grad_lip

/-- **Local Lipschitz continuity of `cbfFilter` under `SatisfiesAssumption2`** for general convex
constraints `ℓ_j` with jointly locally Lipschitz values and $\theta$-gradients on `Set.univ ×ˢ U`.
-/
theorem locallyLipschitzOn_cbfFilter {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ)
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hh : ∀ i, LocallyLipschitzOn U (h i))
    (hh_deriv : ∀ i, LocallyLipschitzOn U (fderiv ℝ (h i))) (hα : ∀ i, LocallyLipschitz (α i))
    (hℓ_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ℓ j p.1 p.2))
    (hℓ_grad_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ fderiv ℝ (fun θ ↦ ℓ j θ p.2) p.1)) :
    LocallyLipschitzOn U (cbfFilter sys κ h α ℓ) :=
  locallyLipschitzOn_cbfFilter_on hU (hA2.satisfiesAssumption2On U)
    hdrift hin hκ hh hh_deriv hα hℓ_lip hℓ_grad_lip

/-- **Local Lipschitz continuity of `filteredField` on an open set `U`** for general convex
$C^{1,1}$ constraints under `SatisfiesAssumption2`. -/
theorem locallyLipschitzOn_filteredField {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ)
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hh : ∀ i, LocallyLipschitzOn U (h i))
    (hh_deriv : ∀ i, LocallyLipschitzOn U (fderiv ℝ (h i))) (hα : ∀ i, LocallyLipschitz (α i))
    (hℓ_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ℓ j p.1 p.2))
    (hℓ_grad_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ fderiv ℝ (fun θ ↦ ℓ j θ p.2) p.1)) :
    LocallyLipschitzOn U (filteredField sys κ h α ℓ) :=
  locallyLipschitzOn_filteredField_of_cbfFilter hdrift hin hκ
    (locallyLipschitzOn_cbfFilter hU hA2 hdrift hin hκ hh hh_deriv hα hℓ_lip hℓ_grad_lip)

/-- Smooth-data corollary for `cbfFilter` with general convex $C^2$ constraints `ℓ j`. -/
theorem locallyLipschitzOn_cbfFilter_of_contDiff2 {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ)
    (hsys : sys.IsC1) (hκ : ContDiff ℝ 1 κ) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hα : ∀ i, ContDiff ℝ 1 (α i))
    (hℓ : ∀ j, ContDiff ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ℓ j p.1 p.2)) :
    LocallyLipschitzOn U (cbfFilter sys κ h α ℓ) :=
  locallyLipschitzOn_cbfFilter hU hA2
    (locallyLipschitzOn_drift_of_isC1 hsys U) (locallyLipschitzOn_input_of_isC1 hsys U)
    (locallyLipschitzOn_of_contDiff1 hκ U) (fun i ↦ locallyLipschitzOn_of_contDiff2 (hh i) U)
    (fun i ↦ locallyLipschitzOn_fderiv_of_contDiff2 (hh i) U) (fun i ↦ (hα i).locallyLipschitz)
    (fun j ↦ locallyLipschitzOn_of_contDiff2 (hℓ j) (Set.univ ×ˢ U))
    (fun j ↦ locallyLipschitzOn_of_locallyLipschitz
      (locallyLipschitz_fderiv_fst_of_contDiff2 (hℓ j)) (Set.univ ×ˢ U))

/-- Smooth-data corollary for `filteredField` with general convex $C^2$ constraints `ℓ j`. -/
theorem locallyLipschitzOn_filteredField_of_contDiff2 {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ)
    (hsys : sys.IsC1) (hκ : ContDiff ℝ 1 κ) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hα : ∀ i, ContDiff ℝ 1 (α i))
    (hℓ : ∀ j, ContDiff ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ℓ j p.1 p.2)) :
    LocallyLipschitzOn U (filteredField sys κ h α ℓ) :=
  locallyLipschitzOn_filteredField_of_cbfFilter
    (locallyLipschitzOn_drift_of_isC1 hsys U) (locallyLipschitzOn_input_of_isC1 hsys U)
    (locallyLipschitzOn_of_contDiff1 hκ U)
    (locallyLipschitzOn_cbfFilter_of_contDiff2 hU hA2 hsys hκ hh hα hℓ)

/-- Global `LocallyLipschitz` corollary for `filteredField` with general convex $C^2$ constraints
`ℓ j`. -/
theorem locallyLipschitz_filteredField_of_contDiff2 {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} (hA2 : SatisfiesAssumption2 sys κ h α ℓ)
    (hsys : sys.IsC1) (hκ : ContDiff ℝ 1 κ) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hα : ∀ i, ContDiff ℝ 1 (α i))
    (hℓ : ∀ j, ContDiff ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ℓ j p.1 p.2)) :
    LocallyLipschitz (filteredField sys κ h α ℓ) :=
  locallyLipschitz_iff_univ.mp <|
    locallyLipschitzOn_filteredField_of_contDiff2 isOpen_univ hA2 hsys hκ hh hα hℓ

end ParametricLipschitz

/-! ### 3. Local Existence and Uniqueness of Filtered ODE Trajectories -/

section FilteredODEWellPosedness

/-- **Local existence of solutions to the CBF-filtered ODE**: under `SatisfiesAssumption2`,
$\theta$-affine additional constraints, and locally Lipschitz problem data on an open set `U`,
every initial state `x₀ ∈ U` admits a positive horizon `δ > 0` and a local forward ODE solution `x`
of `filteredField sys κ h α ℓ` on `[0, δ]` staying inside `U`. -/
theorem exists_local_filteredODESol_of_affine {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)}
    {b : Fin L → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (hℓ : IsAffineInTheta ℓ a b)
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hh : ∀ i, LocallyLipschitzOn U (h i))
    (hh_deriv : ∀ i, LocallyLipschitzOn U (fderiv ℝ (h i))) (hα : ∀ i, LocallyLipschitz (α i))
    (ha : ∀ j, LocallyLipschitzOn U (a j)) (hb : ∀ j, LocallyLipschitzOn U (b j))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ U) :
    ∃ δ > (0 : ℝ), ∃ x : ℝ → (Fin n → ℝ),
      ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ δ x :=
  ODE.exists_localForwardODESol hU
    (locallyLipschitzOn_filteredField_of_affine hU hA2 hℓ
      hdrift hin hκ hh hh_deriv hα ha hb) hx₀

/-- Smooth-data corollary of `exists_local_filteredODESol_of_affine`. -/
theorem exists_local_filteredODESol_of_contDiff {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)}
    {b : Fin L → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (hℓ : IsAffineInTheta ℓ a b)
    (hsys : sys.IsC1) (hκ : ContDiff ℝ 1 κ) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hα : ∀ i, ContDiff ℝ 1 (α i)) (ha : ∀ j, ContDiff ℝ 1 (a j))
    (hb : ∀ j, ContDiff ℝ 1 (b j)) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ U) :
    ∃ δ > (0 : ℝ), ∃ x : ℝ → (Fin n → ℝ),
      ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ δ x :=
  ODE.exists_localForwardODESol hU
    (locallyLipschitzOn_filteredField_of_contDiff hU hA2 hℓ hsys hκ hh hα ha hb) hx₀

/-- **Uniqueness of solutions to the CBF-filtered ODE on `[0, T]`**: under `SatisfiesAssumption2`,
$\theta$-affine additional constraints, and locally Lipschitz problem data on an open set `U`, any
two forward trajectories `x₁, x₂` on `Set.Icc 0 T` staying in `U` with `x₁ 0 = x₂ 0` coincide
throughout `Set.Icc 0 T`. -/
theorem eqOn_filteredODESol_of_affine {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)}
    {b : Fin L → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (hℓ : IsAffineInTheta ℓ a b)
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hh : ∀ i, LocallyLipschitzOn U (h i))
    (hh_deriv : ∀ i, LocallyLipschitzOn U (fderiv ℝ (h i))) (hα : ∀ i, LocallyLipschitz (α i))
    (ha : ∀ j, LocallyLipschitzOn U (a j)) (hb : ∀ j, LocallyLipschitzOn U (b j))
    {T : ℝ} {x₀ : Fin n → ℝ} {x₁ x₂ : ℝ → (Fin n → ℝ)}
    (hx₁ : ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ T x₁)
    (hx₂ : ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ T x₂) :
    Set.EqOn x₁ x₂ (Set.Icc 0 T) :=
  ODE.eqOn_Icc_of_locallyLipschitzOn
    (locallyLipschitzOn_filteredField_of_affine hU hA2 hℓ
      hdrift hin hκ hh hh_deriv hα ha hb) hx₁ hx₂

/-- Smooth-data corollary of `eqOn_filteredODESol_of_affine`. -/
theorem eqOn_filteredODESol_of_contDiff {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {a : Fin L → (Fin n → ℝ) → (Fin m → ℝ)}
    {b : Fin L → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (hℓ : IsAffineInTheta ℓ a b)
    (hsys : sys.IsC1) (hκ : ContDiff ℝ 1 κ) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hα : ∀ i, ContDiff ℝ 1 (α i)) (ha : ∀ j, ContDiff ℝ 1 (a j))
    (hb : ∀ j, ContDiff ℝ 1 (b j)) {T : ℝ} {x₀ : Fin n → ℝ} {x₁ x₂ : ℝ → (Fin n → ℝ)}
    (hx₁ : ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ T x₁)
    (hx₂ : ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ T x₂) :
    Set.EqOn x₁ x₂ (Set.Icc 0 T) :=
  ODE.eqOn_Icc_of_locallyLipschitzOn
    (locallyLipschitzOn_filteredField_of_contDiff hU hA2 hℓ hsys hκ hh hα ha hb) hx₁ hx₂

/-- **Local existence of solutions to the CBF-filtered ODE** for general convex $C^{1,1}$
constraints under `SatisfiesAssumption2` on an open set `U`. -/
theorem exists_local_filteredODESol {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ)
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hh : ∀ i, LocallyLipschitzOn U (h i))
    (hh_deriv : ∀ i, LocallyLipschitzOn U (fderiv ℝ (h i))) (hα : ∀ i, LocallyLipschitz (α i))
    (hℓ_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ℓ j p.1 p.2))
    (hℓ_grad_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ fderiv ℝ (fun θ ↦ ℓ j θ p.2) p.1))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ U) :
    ∃ δ > (0 : ℝ), ∃ x : ℝ → (Fin n → ℝ),
      ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ δ x :=
  ODE.exists_localForwardODESol hU
    (locallyLipschitzOn_filteredField hU hA2
      hdrift hin hκ hh hh_deriv hα hℓ_lip hℓ_grad_lip) hx₀

/-- Smooth-data corollary of `exists_local_filteredODESol` for general convex $C^2$ constraints. -/
theorem exists_local_filteredODESol_of_contDiff2 {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ)
    (hsys : sys.IsC1) (hκ : ContDiff ℝ 1 κ) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hα : ∀ i, ContDiff ℝ 1 (α i))
    (hℓ : ∀ j, ContDiff ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ℓ j p.1 p.2))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ U) :
    ∃ δ > (0 : ℝ), ∃ x : ℝ → (Fin n → ℝ),
      ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ δ x :=
  ODE.exists_localForwardODESol hU
    (locallyLipschitzOn_filteredField_of_contDiff2 hU hA2 hsys hκ hh hα hℓ) hx₀

/-- **Uniqueness of solutions to the CBF-filtered ODE on `[0, T]`** for general convex $C^{1,1}$
constraints under `SatisfiesAssumption2` on an open set `U`. -/
theorem eqOn_filteredODESol {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ)
    (hdrift : LocallyLipschitzOn U sys.drift) (hin : LocallyLipschitzOn U sys.inputMatrix)
    (hκ : LocallyLipschitzOn U κ) (hh : ∀ i, LocallyLipschitzOn U (h i))
    (hh_deriv : ∀ i, LocallyLipschitzOn U (fderiv ℝ (h i))) (hα : ∀ i, LocallyLipschitz (α i))
    (hℓ_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ℓ j p.1 p.2))
    (hℓ_grad_lip : ∀ j, LocallyLipschitzOn (Set.univ ×ˢ U)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ fderiv ℝ (fun θ ↦ ℓ j θ p.2) p.1))
    {T : ℝ} {x₀ : Fin n → ℝ} {x₁ x₂ : ℝ → (Fin n → ℝ)}
    (hx₁ : ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ T x₁)
    (hx₂ : ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ T x₂) :
    Set.EqOn x₁ x₂ (Set.Icc 0 T) :=
  ODE.eqOn_Icc_of_locallyLipschitzOn
    (locallyLipschitzOn_filteredField hU hA2
      hdrift hin hκ hh hh_deriv hα hℓ_lip hℓ_grad_lip) hx₁ hx₂

/-- Smooth-data corollary of `eqOn_filteredODESol` for general convex $C^2$ constraints. -/
theorem eqOn_filteredODESol_of_contDiff2 {n m N L : ℕ} {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ)
    (hsys : sys.IsC1) (hκ : ContDiff ℝ 1 κ) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hα : ∀ i, ContDiff ℝ 1 (α i))
    (hℓ : ∀ j, ContDiff ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ℓ j p.1 p.2))
    {T : ℝ} {x₀ : Fin n → ℝ} {x₁ x₂ : ℝ → (Fin n → ℝ)}
    (hx₁ : ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ T x₁)
    (hx₂ : ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) U x₀ T x₂) :
    Set.EqOn x₁ x₂ (Set.Icc 0 T) :=
  ODE.eqOn_Icc_of_locallyLipschitzOn
    (locallyLipschitzOn_filteredField_of_contDiff2 hU hA2 hsys hκ hh hα hℓ) hx₁ hx₂

end FilteredODEWellPosedness

/-! ### 4. Non-Degenerate Planar Benchmark Witness -/

section PlanarWitness

private noncomputable def witnessSys : ControlAffineSystem 2 2 where
  drift _ := 0
  inputMatrix _ := 1

private noncomputable def witnessKappa : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ -x

private noncomputable def witnessH : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ 1 - x 0

private noncomputable def witnessAlpha : Fin 1 → ℝ → ℝ := fun _ r ↦ r

private noncomputable def witnessEll : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ :=
  fun _ θ _ ↦ 1 / 2 - θ 0

private noncomputable def witnessA : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun _ _ i ↦ if i = 0 then -1 else 0

private noncomputable def witnessB : Fin 1 → (Fin 2 → ℝ) → ℝ :=
  fun _ _ ↦ -(1 / 2 : ℝ)

private lemma witnessEll_isAffineInTheta :
    IsAffineInTheta witnessEll witnessA witnessB := by
  rw [isAffineInTheta_iff]; intro j θ x
  rw [Subsingleton.elim j 0, dotProduct, Fin.sum_univ_two]
  simp only [witnessEll, witnessA, witnessB]; norm_num; ring

private lemma witnessSys_nominalField (x : Fin 2 → ℝ) :
    witnessSys.nominalField witnessKappa x = -x := by
  simp [ControlAffineSystem.nominalField_apply, ControlAffineSystem.field_apply,
    witnessSys, witnessKappa]

private lemma witnessSys_isNominalStabilizing :
    IsNominalStabilizing witnessSys witnessKappa := by
  let V : (Fin 2 → ℝ) → ℝ := fun z ↦ (z 0) ^ 2 + (z 1) ^ 2
  have hnorm_le_V : ∀ z : Fin 2 → ℝ, ‖z‖ ^ 2 ≤ V z := by
    intro z
    have h0 : |z 0| ≤ Real.sqrt (V z) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h1 : |z 1| ≤ Real.sqrt (V z) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hpi : ‖z‖ ≤ Real.sqrt (V z) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i; fin_cases i
      · exact h0
      · exact h1
    calc ‖z‖ ^ 2 ≤ (Real.sqrt (V z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpi 2
      _ = V z := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hV_le_norm : ∀ z : Fin 2 → ℝ, V z ≤ 2 * ‖z‖ ^ 2 := by
    intro z
    have h0 : (z 0) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z 0) 2
    have h1 : (z 1) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z 1) 2
    dsimp only [V]; linarith
  have hV_cont : Continuous V := by
    change Continuous (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2 + (z 1) ^ 2); fun_prop
  refine isNominalStabilizing_of_quadratic_lyapunov LipschitzWith.id.neg.locallyLipschitz
    (fun x ↦ by rw [witnessSys_nominalField, neg_eq_zero]) V (c₁ := 1) (c₂ := 2) (c₃ := 2)
    zero_lt_one zero_lt_two zero_lt_two hV_cont
    (fun z ↦ by simpa only [one_mul] using ⟨hnorm_le_V z, hV_le_norm z⟩)
    (fun x₀ x hx t ht ↦ ?_)
  have hd : HasDerivWithinAt x (-(x t)) (Set.Ici t) t := by
    simpa only [witnessSys_nominalField] using hx.hasDerivWithinAt_Ici ht
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have hd0 : HasDerivWithinAt (fun s ↦ x s 0) (-(x t 0)) (Set.Ici t) t :=
    p₀.hasFDerivAt.comp_hasDerivWithinAt t hd
  have hd1 : HasDerivWithinAt (fun s ↦ x s 1) (-(x t 1)) (Set.Ici t) t :=
    p₁.hasFDerivAt.comp_hasDerivWithinAt t hd
  have hsq0 : HasDerivWithinAt (fun s ↦ (x s 0) ^ 2) (-2 * (x t 0) ^ 2) (Set.Ici t) t := by
    convert hd0.pow 2 using 1; ring
  have hsq1 : HasDerivWithinAt (fun s ↦ (x s 1) ^ 2) (-2 * (x t 1) ^ 2) (Set.Ici t) t := by
    convert hd1.pow 2 using 1; ring
  refine ⟨-2 * V (x t), (hsq0.add hsq1).congr_deriv (by dsimp only [V]; ring), ?_⟩
  linarith [hnorm_le_V (x t)]

private lemma fderiv_witnessH_zero (x : Fin 2 → ℝ) :
    fderiv ℝ (witnessH 0) x = -(ContinuousLinearMap.proj (0 : Fin 2)) := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have heq : witnessH 0 = fun z : Fin 2 → ℝ ↦ 1 - p₀ z := by ext z; rfl
  have hd : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 1 - p₀ z) (0 - p₀) x :=
    (hasFDerivAt_const (1 : ℝ) x).sub p₀.hasFDerivAt
  rw [heq, hd.fderiv, zero_sub]

private lemma witness_cbf_eval (θ x : Fin 2 → ℝ) :
    fderiv ℝ (witnessH 0) x (witnessSys.field (witnessKappa x + θ) x) +
      witnessAlpha 0 (witnessH 0 x) = 1 - θ 0 := by
  rw [fderiv_witnessH_zero]
  simp only [neg_apply, ContinuousLinearMap.proj_apply,
    ControlAffineSystem.field_apply, witnessSys, witnessKappa, witnessAlpha, witnessH,
    Matrix.one_mulVec, zero_add, Pi.add_apply, Pi.neg_apply]
  ring

private lemma witness_isCBF :
    IsControlBarrierFunction witnessSys {x | 0 ≤ witnessH 0 x} (witnessH 0) := by
  rw [isControlBarrierFunction_iff]
  have hcont : Continuous (witnessH 0) := by
    change Continuous (fun x : Fin 2 → ℝ ↦ 1 - x 0); fun_prop
  have hcl : closure {x : Fin 2 → ℝ | 0 ≤ witnessH 0 x} = {x : Fin 2 → ℝ | 0 ≤ witnessH 0 x} :=
    (isClosed_Ici.preimage hcont).closure_eq
  have hint :
      interior {x : Fin 2 → ℝ | 0 ≤ witnessH 0 x} = {x : Fin 2 → ℝ | 0 < witnessH 0 x} := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      let y : Fin 2 → ℝ := fun i ↦ if i = 0 then x 0 + r / 2 else x 1
      have hy_dist : dist y x < r := by
        rw [dist_pi_lt_iff hr]; intro i; fin_cases i
        · change |y 0 - x 0| < r; simp [y, abs_of_pos (half_pos hr), half_lt_self hr]
        · change |y 1 - x 1| < r; simp [y, hr]
      have hy_mem : 0 ≤ witnessH 0 y := hball hy_dist
      change 0 ≤ 1 - y 0 at hy_mem
      have hy0 : y 0 = x 0 + r / 2 := by simp [y]
      change 0 < 1 - x 0; linarith
    · refine interior_maximal (fun x (hx : 0 < witnessH 0 x) ↦ le_of_lt hx)
        (isOpen_Ioi.preimage hcont)
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  refine ⟨contDiff_const.sub p₀.contDiff, rfl, ?_,
    witnessAlpha 0, isExtendedClassKInf_id, fun x hx ↦ ⟨0, ?_⟩⟩
  · ext x
    simp only [frontier, hcl, hint, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h0 ↦ ⟨le_of_eq h0.symm, le_of_eq h0⟩⟩
  · have hfield0 : witnessSys.field 0 x = 0 := by simp [ControlAffineSystem.field_apply, witnessSys]
    rw [hfield0, map_zero, zero_add]; exact hx

private lemma witness_assumption1 : SatisfiesAssumption1 witnessH := by
  rw [satisfiesAssumption1_iff]
  refine ⟨fun i x _ ↦ ?_, ⟨0, ?_⟩, ?_⟩
  · rw [Subsingleton.elim i 0, fderiv_witnessH_zero]
    intro h0; have hval := DFunLike.congr_fun h0 (fun _ ↦ 1); simp at hval
  · rw [mem_cbfSafeSet_iff]; intro i; rw [Subsingleton.elim i 0]
    change 0 ≤ 1 - (0 : Fin 2 → ℝ) 0; norm_num
  · have hcont : Continuous (witnessH 0) := by
      change Continuous (fun x : Fin 2 → ℝ ↦ 1 - x 0); fun_prop
    have hsub : {x : Fin 2 → ℝ | 0 < witnessH 0 x} ⊆ cbfSafeSet witnessH := by
      intro x hx; rw [mem_cbfSafeSet_iff]; intro i; rw [Subsingleton.elim i 0]; exact le_of_lt hx
    refine interior_mono hsub (mem_interior_iff_mem_nhds.mpr ?_)
    exact (isOpen_Ioi.preimage hcont).mem_nhds (by change (0 : ℝ) < 1 - 0; norm_num)

private lemma witness_mem_feasible_iff (x : Fin 2 → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ cbfFeasibleSet witnessSys witnessKappa witnessH witnessAlpha witnessEll x ↔
      1 / 2 ≤ θ.ofLp 0 ∧ θ.ofLp 0 ≤ 1 := by
  rw [mem_cbfFeasibleSet_iff]
  constructor
  · intro ⟨h1, h2⟩
    have h1' : 1 / 2 - θ.ofLp 0 ≤ 0 := h1 0
    have h2' := h2 0; rw [witness_cbf_eval] at h2'
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hlo, hhi⟩
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [Subsingleton.elim j 0]; change 1 / 2 - θ.ofLp 0 ≤ 0; linarith
    · rw [Subsingleton.elim i 0, witness_cbf_eval]; linarith

private lemma witness_grad_inl (θ d x : Fin 2 → ℝ) :
    constraintGradTheta witnessSys witnessKappa witnessH witnessAlpha witnessEll
      (Sum.inl 0) θ x d = -(d 0) := by
  rw [constraintGradTheta_inl]
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have heq : (fun θ' : Fin 2 → ℝ ↦ witnessEll 0 θ' x) =
      fun θ' : Fin 2 → ℝ ↦ 1 / 2 - p₀ θ' := by ext θ'; rfl
  have hd : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ 1 / 2 - p₀ θ') (0 - p₀) θ :=
    (hasFDerivAt_const (1 / 2 : ℝ) θ).sub p₀.hasFDerivAt
  rw [heq, hd.fderiv]; simp [p₀]

private lemma witness_grad_inr (θ d x : Fin 2 → ℝ) :
    constraintGradTheta witnessSys witnessKappa witnessH witnessAlpha witnessEll
      (Sum.inr 0) θ x d = d 0 := by
  rw [constraintGradTheta_inr_apply, fderiv_witnessH_zero]; simp [witnessSys]

private lemma witness_assumption2 :
    SatisfiesAssumption2 witnessSys witnessKappa witnessH witnessAlpha witnessEll := by
  rw [satisfiesAssumption2_iff]; intro x
  let θ_mid : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0)
  refine ⟨fun j ↦ witnessEll_isAffineInTheta.convexOn_and_contDiff j x,
    ⟨θ_mid, ?_⟩, fun θ hθ ↦ ⟨satisfiesMFCQAt_iff.mpr ?_, satisfiesCRCQAt_iff.mpr ?_⟩⟩
  · rw [witness_mem_feasible_iff]; norm_num [θ_mid]
  · obtain ⟨hlo, hhi⟩ := (witness_mem_feasible_iff x (WithLp.toLp 2 θ)).mp hθ
    by_cases hlt : θ 0 < 1
    · refine ⟨fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0, fun k hk ↦ ?_⟩
      rcases k with j | i
      · rw [Subsingleton.elim j 0, witness_grad_inl]; norm_num
      · rw [Subsingleton.elim i 0, mem_activeConstraintSet_inr_iff, witness_cbf_eval] at hk
        linarith
    · have _ : θ 0 = 1 := le_antisymm hhi (not_lt.mp hlt)
      refine ⟨fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 0, fun k hk ↦ ?_⟩
      rcases k with j | i
      · rw [Subsingleton.elim j 0, mem_activeConstraintSet_inl_iff] at hk
        change 1 / 2 - θ 0 = 0 at hk; linarith
      · rw [Subsingleton.elim i 0, witness_grad_inr]; norm_num
  · refine ⟨Set.univ, Filter.univ_mem, fun J _ p _ ↦ ?_⟩
    have hfun : (fun k : J ↦
        constraintGradTheta witnessSys witnessKappa witnessH witnessAlpha witnessEll k p.1 p.2) =
        fun k : J ↦
        constraintGradTheta witnessSys witnessKappa witnessH witnessAlpha witnessEll k θ x := by
      ext ⟨k, _⟩ d; rcases k with j | i
      · obtain rfl : j = 0 := Subsingleton.elim j 0; rw [witness_grad_inl, witness_grad_inl]
      · obtain rfl : i = 0 := Subsingleton.elim i 0; rw [witness_grad_inr, witness_grad_inr]
    rw [hfun]

/-- Non-degenerate planar benchmark witness showing joint consistency of `ControlAffineSystem.IsC1`,
`IsNominalStabilizing`, `IsControlBarrierFunction`, `SatisfiesAssumption1`,
`SatisfiesAssumption2`, forward invariance of `cbfSafeSet`, and the existence of a nonzero
undesirable equilibrium. -/
theorem exists_planar_cbfFilter_witness :
    ∃ (sys : ControlAffineSystem 2 2) (κ : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (h : Fin 1 → (Fin 2 → ℝ) → ℝ) (α : Fin 1 → ℝ → ℝ)
      (ℓ : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (xStar : Fin 2 → ℝ),
      sys.IsC1 ∧
      IsNominalStabilizing sys κ ∧
      IsControlBarrierFunction sys {x | 0 ≤ h 0 x} (h 0) ∧
      SatisfiesAssumption1 h ∧
      SatisfiesAssumption2 sys κ h α ℓ ∧
      ODE.IsForwardInvariant (filteredField sys κ h α ℓ) (cbfSafeSet h) ∧
      IsUndesirableEquilibrium sys κ h α ℓ xStar ∧
      xStar ≠ 0 := by
  let θStar : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0)
  have hfilter : ∀ x : Fin 2 → ℝ,
      cbfFilter witnessSys witnessKappa witnessH witnessAlpha witnessEll x = θStar.ofLp := by
    intro x
    refine cbfFilter_eq_of_min_half_norm_sq witnessSys witnessKappa witnessH witnessAlpha witnessEll
      x (witness_assumption2.convex_cbfFeasibleSet x)
      ((witness_mem_feasible_iff x θStar).mpr (by norm_num [θStar])) fun w hw ↦ ?_
    have hw0 : 1 / 2 ≤ w.ofLp 0 := ((witness_mem_feasible_iff x w).mp hw).1
    have hnormStar : ‖θStar‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [θStar]
    have hnormW : (1 / 2 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (1 / 2 : ℝ) ^ 2 ≤ ‖w.ofLp 0‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith
      linarith [sq_nonneg ‖w.ofLp 1‖]
    linarith
  let xStar : Fin 2 → ℝ := θStar.ofLp
  have hsys_c1 : witnessSys.IsC1 :=
    ControlAffineSystem.isC1_iff.mpr ⟨contDiff_const, contDiff_const⟩
  refine ⟨witnessSys, witnessKappa, witnessH, witnessAlpha, witnessEll, xStar,
    hsys_c1, witnessSys_isNominalStabilizing, witness_isCBF,
    witness_assumption1, witness_assumption2,
    isForwardInvariant_cbfSafeSet_of_assumption2 witnessSys witnessKappa witnessH witnessAlpha
      witnessEll (fun i ↦ by rw [Subsingleton.elim i 0]; exact witness_isCBF.contDiff)
      (fun i ↦ by rw [Subsingleton.elim i 0]; exact isExtendedClassKInf_id) witness_assumption2,
    isUndesirableEquilibrium_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [filteredField_apply, witnessSys_nominalField, hfilter xStar]; simp [xStar, witnessSys]
  · rw [witnessSys_nominalField]; intro h0
    have hval := congrFun h0 0; simp [xStar, θStar] at hval
  · intro h0; have hval := congrFun h0 0; simp [xStar, θStar] at hval

/-- Joint non-vacuity witness instantiating the smooth parametric-QP local Lipschitz hypotheses and
conclusions (`locallyLipschitzOn_cbfFilter_of_contDiff`,
`locallyLipschitz_filteredField_of_contDiff`, and `exists_local_filteredODESol_of_contDiff`) on the
planar ($n = m = 2, N = L = 1$) benchmark. -/
theorem exists_planar_locallyLipschitz_cbfFilter_witness :
    ∃ (sys : ControlAffineSystem 2 2) (κ : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (h : Fin 1 → (Fin 2 → ℝ) → ℝ) (α : Fin 1 → ℝ → ℝ)
      (ℓ : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (a : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (b : Fin 1 → (Fin 2 → ℝ) → ℝ),
      sys.IsC1 ∧
      IsNominalStabilizing sys κ ∧
      SatisfiesAssumption1 h ∧
      SatisfiesAssumption2 sys κ h α ℓ ∧
      IsAffineInTheta ℓ a b ∧
      LocallyLipschitz (cbfFilter sys κ h α ℓ) ∧
      LocallyLipschitz (filteredField sys κ h α ℓ) ∧
      ∀ x₀ : Fin 2 → ℝ, ∃ δ > (0 : ℝ), ∃ x : ℝ → (Fin 2 → ℝ),
        ODE.IsLocalForwardODESol (filteredField sys κ h α ℓ) Set.univ x₀ δ x := by
  have hsys_c1 : witnessSys.IsC1 :=
    ControlAffineSystem.isC1_iff.mpr ⟨contDiff_const, contDiff_const⟩
  have hκ_cd : ContDiff ℝ 1 witnessKappa := contDiff_id.neg
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have hh_cd : ∀ i : Fin 1, ContDiff ℝ 2 (witnessH i) := by
    intro i; rw [Subsingleton.elim i 0]; exact contDiff_const.sub p₀.contDiff
  have hα_cd : ∀ i : Fin 1, ContDiff ℝ 1 (witnessAlpha i) := by
    intro i; rw [Subsingleton.elim i 0]; exact contDiff_id
  have ha_cd : ∀ j : Fin 1, ContDiff ℝ 1 (witnessA j) := fun _ ↦ contDiff_const
  have hb_cd : ∀ j : Fin 1, ContDiff ℝ 1 (witnessB j) := fun _ ↦ contDiff_const
  refine ⟨witnessSys, witnessKappa, witnessH, witnessAlpha, witnessEll, witnessA, witnessB,
    hsys_c1, witnessSys_isNominalStabilizing, witness_assumption1, witness_assumption2,
    witnessEll_isAffineInTheta,
    locallyLipschitz_iff_univ.mp
      (locallyLipschitzOn_cbfFilter_of_contDiff isOpen_univ witness_assumption2
        witnessEll_isAffineInTheta hsys_c1 hκ_cd hh_cd hα_cd ha_cd hb_cd),
    locallyLipschitz_filteredField_of_contDiff witness_assumption2 witnessEll_isAffineInTheta
      hsys_c1 hκ_cd hh_cd hα_cd ha_cd hb_cd,
    fun x₀ ↦ exists_local_filteredODESol_of_contDiff isOpen_univ witness_assumption2
      witnessEll_isAffineInTheta hsys_c1 hκ_cd hh_cd hα_cd ha_cd hb_cd (Set.mem_univ x₀)⟩

end PlanarWitness

end Papers.arxiv_2504_08249
