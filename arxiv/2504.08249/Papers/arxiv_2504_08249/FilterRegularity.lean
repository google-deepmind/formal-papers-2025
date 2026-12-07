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

public import Papers.arxiv_2504_08249.ControlBarrierFilter

/-!
# Regularity, Constraint Qualifications, Forward Invariance, and Reachable Sets

Formalization in Lean under standard Lean axioms of the boundary regularity condition
(Assumption 1), parametric constraint qualifications (Assumption 2, MFCQ, and CRCQ), Nagumo-type
forward invariance of the composite safe set, undesirable (spurious) equilibria, and reachable sets
from Section 2.2 of Ajeyemi, Jafarpour, and Dall'Anese, *Neural Network-assisted Interval
Reachability for Systems with Control Barrier Function-Based Safe Controllers*
(`arXiv:2504.08249v1`).

## Main declarations

- **Regularity and constraint qualification assumptions**: `SatisfiesAssumption1`,
  `activeConstraintSet`, `constraintGradTheta`, `SatisfiesMFCQAt`, `SatisfiesCRCQAt`,
  `SatisfiesAssumption2`.
- **Forward invariance, undesirable equilibria, and reachable sets**:
  `isForwardInvariantOn_cbfSafeSet`, `isForwardInvariant_cbfSafeSet`,
  `isForwardInvariant_cbfSafeSet_of_assumption2`, `mem_cbfSafeSet_of_hasDerivAt`,
  `IsUndesirableEquilibrium`, `undesirableEquilibrium_ne_zero`,
  `cbfFilter_ne_zero_of_isUndesirableEquilibrium`, `filteredReachSet`, `mem_filteredReachSet_iff`,
  `filteredReachSet_zero`, `filteredReachSet_shift`, `filteredReachSet_subset_cbfSafeSet`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 2.2 (lines 174–201):
  - Assumptions 1 and 2 (lines 174–182), Mangasarian–Fromovitz
    constraint qualification (MFCQ), and constant-rank constraint qualification (CRCQ):
    `SatisfiesAssumption1`, `activeConstraintSet`, `constraintGradTheta`, `SatisfiesMFCQAt`,
    `SatisfiesCRCQAt`, `SatisfiesAssumption2`.
  - Forward invariance of $\mathcal{S}$ under Eq. (2), undesirable
    equilibria $x_{\mathrm{unde}}^*$, and reachable sets
    $\mathcal{R}_{\mathrm{fs}}(t, \mathcal{X}_0)$:
    `isForwardInvariant_cbfSafeSet`, `isForwardInvariant_cbfSafeSet_of_assumption2`,
    `mem_cbfSafeSet_of_hasDerivAt`, `IsUndesirableEquilibrium`, `undesirableEquilibrium_ne_zero`,
    `filteredReachSet`, `filteredReachSet_shift`, `filteredReachSet_subset_cbfSafeSet`.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Pointwise

namespace Papers.arxiv_2504_08249

/-! ### 1. Regularity and Constraint Qualifications (Assumptions 1 and 2) -/

section Assumption1

/-- Non-degeneracy of barrier gradients on the boundary $\partial \mathcal{S}_i$, nonemptiness of
the safe set $\mathcal{S}$, and containment of the origin in $\mathrm{int}(\mathcal{S})$. -/
def SatisfiesAssumption1 {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ i : Fin N, ∀ x ∈ frontier {x | 0 ≤ h i x}, fderiv ℝ (h i) x ≠ 0) ∧
    (cbfSafeSet h).Nonempty ∧
    (0 : Fin n → ℝ) ∈ interior (cbfSafeSet h)

/-- Definitional unfolding of `SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_def {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) :
    SatisfiesAssumption1 h =
      ((∀ i : Fin N, ∀ x ∈ frontier {x | 0 ≤ h i x}, fderiv ℝ (h i) x ≠ 0) ∧
        (cbfSafeSet h).Nonempty ∧
        (0 : Fin n → ℝ) ∈ interior (cbfSafeSet h)) := by rfl

@[grind =]
theorem satisfiesAssumption1_iff {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ} :
    SatisfiesAssumption1 h ↔
      (∀ i : Fin N, ∀ x ∈ frontier {x | 0 ≤ h i x}, fderiv ℝ (h i) x ≠ 0) ∧
        (cbfSafeSet h).Nonempty ∧
        (0 : Fin n → ℝ) ∈ interior (cbfSafeSet h) := Iff.rfl

/-- Non-vanishing of `fderiv ℝ (h i) x` on the boundary `frontier {x | 0 ≤ h i x}`. -/
theorem SatisfiesAssumption1.fderiv_ne_zero {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ}
    (hA1 : SatisfiesAssumption1 h) (i : Fin N) {x : Fin n → ℝ}
    (hx : x ∈ frontier {x | 0 ≤ h i x}) : fderiv ℝ (h i) x ≠ 0 :=
  hA1.1 i x hx

/-- Nonemptiness of `cbfSafeSet h` under `SatisfiesAssumption1`. -/
theorem SatisfiesAssumption1.nonempty {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ}
    (hA1 : SatisfiesAssumption1 h) : (cbfSafeSet h).Nonempty := hA1.2.1

/-- Membership of the origin in `interior (cbfSafeSet h)` under `SatisfiesAssumption1`. -/
theorem SatisfiesAssumption1.zero_mem_interior {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ}
    (hA1 : SatisfiesAssumption1 h) : (0 : Fin n → ℝ) ∈ interior (cbfSafeSet h) := hA1.2.2

/-- Membership of the origin in `cbfSafeSet h` under `SatisfiesAssumption1`. -/
theorem SatisfiesAssumption1.zero_mem {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ}
    (hA1 : SatisfiesAssumption1 h) : (0 : Fin n → ℝ) ∈ cbfSafeSet h :=
  interior_subset hA1.zero_mem_interior

end Assumption1

section Assumption2

variable {n m N L : ℕ} (sys : ControlAffineSystem n m)
  (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
  (α : Fin N → ℝ → ℝ) (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)

/-- Index set of active inequality constraints at `(θ, x)` in the safety-filter optimization
problem (`Sum.inl j` for $\ell_j(\theta, x) = 0$ and `Sum.inr i` for
$\nabla h_i(x)(\tilde{f}(x) + g(x)\theta) + \alpha_i(h_i(x)) = 0$). -/
def activeConstraintSet (θ : Fin m → ℝ) (x : Fin n → ℝ) : Set (Fin L ⊕ Fin N) :=
  {k : Fin L ⊕ Fin N |
    match k with
    | Sum.inl j => ℓ j θ x = 0
    | Sum.inr i => fderiv ℝ (h i) x (sys.field (κ x + θ) x) + α i (h i x) = 0}

/-- Definitional unfolding of `activeConstraintSet`. -/
theorem activeConstraintSet_def (θ : Fin m → ℝ) (x : Fin n → ℝ) :
    activeConstraintSet sys κ h α ℓ θ x =
      {k : Fin L ⊕ Fin N |
        match k with
        | Sum.inl j => ℓ j θ x = 0
        | Sum.inr i => fderiv ℝ (h i) x (sys.field (κ x + θ) x) + α i (h i x) = 0} := by rfl

@[simp, grind =]
theorem mem_activeConstraintSet_inl_iff {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {θ : Fin m → ℝ} {x : Fin n → ℝ} {j : Fin L} :
    Sum.inl j ∈ activeConstraintSet sys κ h α ℓ θ x ↔ ℓ j θ x = 0 := Iff.rfl

@[simp, grind =]
theorem mem_activeConstraintSet_inr_iff {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {θ : Fin m → ℝ} {x : Fin n → ℝ} {i : Fin N} :
    Sum.inr i ∈ activeConstraintSet sys κ h α ℓ θ x ↔
      fderiv ℝ (h i) x (sys.field (κ x + θ) x) + α i (h i x) = 0 := Iff.rfl

/-- Fréchet derivative with respect to $\theta \in \mathbb{R}^m$ of the `k`-th inequality
constraint written in standard nonpositive form $c_k(\theta, x) \leq 0$. -/
noncomputable def constraintGradTheta (k : Fin L ⊕ Fin N) (θ : Fin m → ℝ) (x : Fin n → ℝ) :
    (Fin m → ℝ) →L[ℝ] ℝ :=
  match k with
  | Sum.inl j => fderiv ℝ (fun θ' ↦ ℓ j θ' x) θ
  | Sum.inr i =>
      fderiv ℝ (fun θ' ↦ -(fderiv ℝ (h i) x (sys.field (κ x + θ') x) + α i (h i x))) θ

/-- Definitional unfolding of `constraintGradTheta`. -/
theorem constraintGradTheta_def (k : Fin L ⊕ Fin N) (θ : Fin m → ℝ) (x : Fin n → ℝ) :
    constraintGradTheta sys κ h α ℓ k θ x =
      match k with
      | Sum.inl j => fderiv ℝ (fun θ' ↦ ℓ j θ' x) θ
      | Sum.inr i =>
          fderiv ℝ (fun θ' ↦ -(fderiv ℝ (h i) x (sys.field (κ x + θ') x) + α i (h i x))) θ :=
  by rfl

@[simp, grind =]
theorem constraintGradTheta_inl (j : Fin L) (θ : Fin m → ℝ) (x : Fin n → ℝ) :
    constraintGradTheta sys κ h α ℓ (Sum.inl j) θ x =
      fderiv ℝ (fun θ' ↦ ℓ j θ' x) θ := by rfl

@[simp, grind =]
theorem constraintGradTheta_inr (i : Fin N) (θ : Fin m → ℝ) (x : Fin n → ℝ) :
    constraintGradTheta sys κ h α ℓ (Sum.inr i) θ x =
      fderiv ℝ (fun θ' ↦ -(fderiv ℝ (h i) x (sys.field (κ x + θ') x) + α i (h i x))) θ :=
  by rfl

/-- Explicit directional evaluation of `constraintGradTheta` on a CBF constraint `Sum.inr i`. -/
@[grind =]
theorem constraintGradTheta_inr_apply (i : Fin N) (θ d : Fin m → ℝ) (x : Fin n → ℝ) :
    constraintGradTheta sys κ h α ℓ (Sum.inr i) θ x d =
      -(fderiv ℝ (h i) x (sys.inputMatrix x *ᵥ d)) := by
  rw [constraintGradTheta_inr]
  let L_i : (Fin m → ℝ) →L[ℝ] ℝ :=
    (fderiv ℝ (h i) x).comp (Matrix.mulVecLin (sys.inputMatrix x)).toContinuousLinearMap
  let c : ℝ := -(fderiv ℝ (h i) x (sys.nominalField κ x) + α i (h i x))
  have hfun : (fun θ' : Fin m → ℝ ↦
      -(fderiv ℝ (h i) x (sys.field (κ x + θ') x) + α i (h i x))) =
      fun θ' ↦ (-L_i) θ' + c := by
    ext θ'
    have hfield : sys.field (κ x + θ') x = sys.nominalField κ x + sys.inputMatrix x *ᵥ θ' := by
      rw [ControlAffineSystem.field_apply, ControlAffineSystem.nominalField_apply,
        ControlAffineSystem.field_apply, Matrix.mulVec_add, add_assoc]
    rw [hfield, map_add]
    change -(fderiv ℝ (h i) x (sys.nominalField κ x) + L_i θ' + α i (h i x)) = -L_i θ' + c
    dsimp only [c]
    ring
  rw [hfun, ((-L_i).hasFDerivAt.add_const c).fderiv]
  simp [L_i]

/-- Mangasarian–Fromovitz Constraint Qualification (MFCQ) at `(θ, x)`: there exists a strict
descent direction `d ∈ ℝ^m` for all active inequality constraints at `(θ, x)`. -/
def SatisfiesMFCQAt (θ : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ d : Fin m → ℝ, ∀ k ∈ activeConstraintSet sys κ h α ℓ θ x,
    constraintGradTheta sys κ h α ℓ k θ x d < 0

/-- Definitional unfolding of `SatisfiesMFCQAt`. -/
theorem satisfiesMFCQAt_def (θ : Fin m → ℝ) (x : Fin n → ℝ) :
    SatisfiesMFCQAt sys κ h α ℓ θ x =
      (∃ d : Fin m → ℝ, ∀ k ∈ activeConstraintSet sys κ h α ℓ θ x,
        constraintGradTheta sys κ h α ℓ k θ x d < 0) := by rfl

@[grind =]
theorem satisfiesMFCQAt_iff {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {θ : Fin m → ℝ} {x : Fin n → ℝ} :
    SatisfiesMFCQAt sys κ h α ℓ θ x ↔
      ∃ d : Fin m → ℝ, ∀ k ∈ activeConstraintSet sys κ h α ℓ θ x,
        constraintGradTheta sys κ h α ℓ k θ x d < 0 := Iff.rfl

/-- Constant-Rank Constraint Qualification (CRCQ) at `(θ, x)`: there exists a neighborhood `U` of
`(θ, x)` on which the family of $\theta$-gradients indexed by any subset `J` of the active
constraints at `(θ, x)` maintains constant rank. -/
def SatisfiesCRCQAt (θ : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ U ∈ 𝓝 (θ, x), ∀ J : Set (Fin L ⊕ Fin N),
    J ⊆ activeConstraintSet sys κ h α ℓ θ x →
    ∀ p ∈ U,
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun k : J ↦ constraintGradTheta sys κ h α ℓ k p.1 p.2)) =
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun k : J ↦ constraintGradTheta sys κ h α ℓ k θ x))

/-- Definitional unfolding of `SatisfiesCRCQAt`. -/
theorem satisfiesCRCQAt_def (θ : Fin m → ℝ) (x : Fin n → ℝ) :
    SatisfiesCRCQAt sys κ h α ℓ θ x =
      (∃ U ∈ 𝓝 (θ, x), ∀ J : Set (Fin L ⊕ Fin N),
        J ⊆ activeConstraintSet sys κ h α ℓ θ x →
        ∀ p ∈ U,
          Module.finrank ℝ
            (Submodule.span ℝ (Set.range fun k : J ↦ constraintGradTheta sys κ h α ℓ k p.1 p.2)) =
          Module.finrank ℝ
            (Submodule.span ℝ (Set.range fun k : J ↦ constraintGradTheta sys κ h α ℓ k θ x))) :=
  by rfl

@[grind =]
theorem satisfiesCRCQAt_iff {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {θ : Fin m → ℝ} {x : Fin n → ℝ} :
    SatisfiesCRCQAt sys κ h α ℓ θ x ↔
      ∃ U ∈ 𝓝 (θ, x), ∀ J : Set (Fin L ⊕ Fin N),
        J ⊆ activeConstraintSet sys κ h α ℓ θ x →
        ∀ p ∈ U,
          Module.finrank ℝ
            (Submodule.span ℝ (Set.range fun k : J ↦ constraintGradTheta sys κ h α ℓ k p.1 p.2)) =
          Module.finrank ℝ
            (Submodule.span ℝ (Set.range fun k : J ↦ constraintGradTheta sys κ h α ℓ k θ x)) :=
  Iff.rfl

/-- Regularity, feasibility, and constraint-qualification assumption for the parametric safety
filter across all $x \in \mathbb{R}^n$. -/
def SatisfiesAssumption2 : Prop :=
  ∀ x : Fin n → ℝ,
    (∀ j : Fin L, ConvexOn ℝ Set.univ (fun θ ↦ ℓ j θ x) ∧ ContDiff ℝ 1 (fun θ ↦ ℓ j θ x)) ∧
    (cbfFeasibleSet sys κ h α ℓ x).Nonempty ∧
    ∀ θ : Fin m → ℝ, WithLp.toLp 2 θ ∈ cbfFeasibleSet sys κ h α ℓ x →
      SatisfiesMFCQAt sys κ h α ℓ θ x ∧ SatisfiesCRCQAt sys κ h α ℓ θ x

/-- Definitional unfolding of `SatisfiesAssumption2`. -/
theorem satisfiesAssumption2_def :
    SatisfiesAssumption2 sys κ h α ℓ =
      (∀ x : Fin n → ℝ,
        (∀ j : Fin L, ConvexOn ℝ Set.univ (fun θ ↦ ℓ j θ x) ∧ ContDiff ℝ 1 (fun θ ↦ ℓ j θ x)) ∧
        (cbfFeasibleSet sys κ h α ℓ x).Nonempty ∧
        ∀ θ : Fin m → ℝ, WithLp.toLp 2 θ ∈ cbfFeasibleSet sys κ h α ℓ x →
          SatisfiesMFCQAt sys κ h α ℓ θ x ∧ SatisfiesCRCQAt sys κ h α ℓ θ x) := by rfl

@[grind =]
theorem satisfiesAssumption2_iff {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} :
    SatisfiesAssumption2 sys κ h α ℓ ↔
      ∀ x : Fin n → ℝ,
        (∀ j : Fin L, ConvexOn ℝ Set.univ (fun θ ↦ ℓ j θ x) ∧ ContDiff ℝ 1 (fun θ ↦ ℓ j θ x)) ∧
        (cbfFeasibleSet sys κ h α ℓ x).Nonempty ∧
        ∀ θ : Fin m → ℝ, WithLp.toLp 2 θ ∈ cbfFeasibleSet sys κ h α ℓ x →
          SatisfiesMFCQAt sys κ h α ℓ θ x ∧ SatisfiesCRCQAt sys κ h α ℓ θ x := Iff.rfl

/-- Convexity of `cbfFeasibleSet` at every state `x` under `SatisfiesAssumption2`. -/
theorem SatisfiesAssumption2.convex_cbfFeasibleSet
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (x : Fin n → ℝ) :
    Convex ℝ (cbfFeasibleSet sys κ h α ℓ x) :=
  Papers.arxiv_2504_08249.convex_cbfFeasibleSet sys κ h α ℓ x fun j ↦ (hA2 x).1 j |>.1

/-- Closedness of `cbfFeasibleSet` at every state `x` under `SatisfiesAssumption2`. -/
theorem SatisfiesAssumption2.isClosed_cbfFeasibleSet
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (x : Fin n → ℝ) :
    IsClosed (cbfFeasibleSet sys κ h α ℓ x) :=
  Papers.arxiv_2504_08249.isClosed_cbfFeasibleSet sys κ h α ℓ x fun j ↦ ((hA2 x).1 j).2.continuous

/-- Unique solvability of the safety-filter quadratic program at every state `x` under
`SatisfiesAssumption2`. -/
theorem SatisfiesAssumption2.existsUnique_minimizer
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (x : Fin n → ℝ) :
    ∃! θStar : EuclideanSpace ℝ (Fin m),
      θStar ∈ cbfFeasibleSet sys κ h α ℓ x ∧
        ∀ θ ∈ cbfFeasibleSet sys κ h α ℓ x,
          (1 / 2 : ℝ) * ‖θStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖θ‖ ^ 2 :=
  existsUnique_cbfFilter_minimizer sys κ h α ℓ x (hA2 x).2.1
    (hA2.convex_cbfFeasibleSet x) (hA2.isClosed_cbfFeasibleSet x)

/-- Feasibility of `cbfFilter` at every state `x` under `SatisfiesAssumption2`. -/
theorem SatisfiesAssumption2.cbfFilter_mem_feasibleSet
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (x : Fin n → ℝ) :
    WithLp.toLp 2 (cbfFilter sys κ h α ℓ x) ∈ cbfFeasibleSet sys κ h α ℓ x :=
  Papers.arxiv_2504_08249.cbfFilter_mem_feasibleSet sys κ h α ℓ x (hA2 x).2.1

/-- MFCQ at `(cbfFilter sys κ h α ℓ x, x)` under `SatisfiesAssumption2`. -/
theorem SatisfiesAssumption2.cbfFilter_satisfiesMFCQAt
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (x : Fin n → ℝ) :
    SatisfiesMFCQAt sys κ h α ℓ (cbfFilter sys κ h α ℓ x) x :=
  ((hA2 x).2.2 (cbfFilter sys κ h α ℓ x) (hA2.cbfFilter_mem_feasibleSet x)).1

/-- CRCQ at `(cbfFilter sys κ h α ℓ x, x)` under `SatisfiesAssumption2`. -/
theorem SatisfiesAssumption2.cbfFilter_satisfiesCRCQAt
    {sys : ControlAffineSystem n m} {κ : (Fin n → ℝ) → (Fin m → ℝ)}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) (x : Fin n → ℝ) :
    SatisfiesCRCQAt sys κ h α ℓ (cbfFilter sys κ h α ℓ x) x :=
  ((hA2 x).2.2 (cbfFilter sys κ h α ℓ x) (hA2.cbfFilter_mem_feasibleSet x)).2

end Assumption2

/-! ### 2. Forward Invariance, Undesirable Equilibria, and Reachable Sets -/

section ForwardInvarianceAndReachability

private lemma nonneg_of_Icc_hasDerivWithinAt {g g' : ℝ → ℝ} {α_i : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hα : IsExtendedClassKInf α_i)
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivWithinAt g (g' s) (Set.Ioo 0 T) s)
    (hg_cbf : ∀ s ∈ Set.Ioo 0 T, g' s + α_i (g s) ≥ 0)
    (hg0 : 0 ≤ g 0) :
    0 ≤ g T := by
  by_contra hnegT
  push Not at hnegT
  let S : Set ℝ := {s ∈ Set.Icc 0 T | 0 ≤ g s}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hT⟩, hg0⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ hs ↦ hs.1.2⟩
  have hS_cl : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
  have htstar_lt : tstar < T := lt_of_le_of_ne htstar_mem.1.2 fun hEq ↦ by
    linarith [hEq ▸ htstar_mem.2]
  have hneg_ioo : ∀ s ∈ Set.Ioo tstar T, g s < 0 := by
    intro s hs
    by_contra hge
    push Not at hge
    have hs_mem : s ∈ S := ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2.le⟩, hge⟩
    exact not_lt_of_ge (le_csSup hS_bdd hs_mem) hs.1
  have hmono : MonotoneOn g (Set.Icc tstar T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc tstar T)
      (hg_cont.mono (Set.Icc_subset_Icc_left htstar_mem.1.1)) ?_ ?_
    · intro s hs
      have hsub : interior (Set.Icc tstar T) ⊆ Set.Ioo 0 T := by
        rw [interior_Icc]
        exact Set.Ioo_subset_Ioo_left htstar_mem.1.1
      rw [interior_Icc] at hs
      have hs0 : s ∈ Set.Ioo 0 T := ⟨htstar_mem.1.1.trans_lt hs.1, hs.2⟩
      exact (hg_deriv s hs0).mono hsub
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : s ∈ Set.Ioo 0 T := ⟨htstar_mem.1.1.trans_lt hs.1, hs.2⟩
      have hα_neg : α_i (g s) < 0 := hα.isExtendedClassK.neg_of_neg (hneg_ioo s hs)
      linarith [hg_cbf s hs0]
  have hle : g tstar ≤ g T :=
    hmono ⟨le_rfl, htstar_lt.le⟩ ⟨htstar_lt.le, le_rfl⟩ htstar_lt.le
  linarith [htstar_mem.2]

section FilterDynamics

variable {n m N L : ℕ} (sys : ControlAffineSystem n m)
  (κ : (Fin n → ℝ) → (Fin m → ℝ)) (h : Fin N → (Fin n → ℝ) → ℝ)
  (α : Fin N → ℝ → ℝ) (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)

/-- Domain-relative Nagumo-type forward invariance of `cbfSafeSet h` under `filteredField` on any
set `Ω` where `cbfFeasibleSet` is nonempty. -/
theorem isForwardInvariantOn_cbfSafeSet (Ω : Set (Fin n → ℝ))
    (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hα : ∀ i, IsExtendedClassKInf (α i))
    (hfeas : ∀ z ∈ Ω, (cbfFeasibleSet sys κ h α ℓ z).Nonempty) :
    ODE.IsForwardInvariantOn (filteredField sys κ h α ℓ) Ω (cbfSafeSet h) := by
  intro x₀ hx₀ x hx T hT
  rw [mem_cbfSafeSet_iff] at hx₀ ⊢
  intro i
  refine nonneg_of_Icc_hasDerivWithinAt (g := fun s ↦ h i (x s))
    (g' := fun s ↦ fderiv ℝ (h i) (x s) (filteredField sys κ h α ℓ (x s)))
    hT (hα i) ?_ ?_ ?_ ?_
  · exact (hh i).continuous.comp_continuousOn (hx.continuousOn.mono Set.Icc_subset_Ici_self)
  · intro s hs
    have hd_x : HasDerivWithinAt x (filteredField sys κ h α ℓ (x s)) (Set.Ioo 0 T) s :=
      (hx.hasDerivWithinAt hs.1.le).mono (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_Ici_self)
    have hd_h : HasFDerivAt (h i) (fderiv ℝ (h i) (x s)) (x s) :=
      ((hh i).differentiable one_ne_zero (x s)).hasFDerivAt
    exact hd_h.comp_hasDerivWithinAt s hd_x
  · intro s hs
    exact filteredField_cbf_ineq sys κ h α ℓ (hfeas (x s) (hx.mem_domain hs.1.le)) i
  · simpa only [hx.apply_zero] using hx₀ i

/-- **Forward invariance of the safe set $\mathcal{S}$**: if each $h_i$ is $C^1$, each $\alpha_i$
is of extended class $\mathcal{K}_\infty$, and the safety-filter problem is feasible everywhere on
$\mathbb{R}^n$, then any global forward ODE solution of $\dot{x} = \tilde{f}(x) + g(x) v(x)$
starting in $\mathcal{S}$ remains in $\mathcal{S}$ for all $t \geq 0$. -/
theorem isForwardInvariant_cbfSafeSet
    (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hα : ∀ i, IsExtendedClassKInf (α i))
    (hfeas : ∀ z : Fin n → ℝ, (cbfFeasibleSet sys κ h α ℓ z).Nonempty) :
    ODE.IsForwardInvariant (filteredField sys κ h α ℓ) (cbfSafeSet h) :=
  isForwardInvariantOn_cbfSafeSet sys κ h α ℓ Set.univ hh hα fun z _ ↦ hfeas z

/-- Forward invariance of `cbfSafeSet h` under `SatisfiesAssumption2`. -/
theorem isForwardInvariant_cbfSafeSet_of_assumption2
    (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hα : ∀ i, IsExtendedClassKInf (α i))
    (hA2 : SatisfiesAssumption2 sys κ h α ℓ) :
    ODE.IsForwardInvariant (filteredField sys κ h α ℓ) (cbfSafeSet h) :=
  isForwardInvariant_cbfSafeSet sys κ h α ℓ hh hα fun z ↦ (hA2 z).2.1

/-- Trajectory-level `HasDerivAt` version of forward invariance of `cbfSafeSet h`. -/
theorem mem_cbfSafeSet_of_hasDerivAt
    (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hα : ∀ i, IsExtendedClassKInf (α i))
    (hfeas : ∀ z : Fin n → ℝ, (cbfFeasibleSet sys κ h α ℓ z).Nonempty)
    {x : ℝ → Fin n → ℝ} (hx₀ : x 0 ∈ cbfSafeSet h)
    (hderiv : ∀ t ≥ 0, HasDerivAt x (filteredField sys κ h α ℓ (x t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ cbfSafeSet h := by
  have hx_sol : ODE.IsGlobalForwardODESol (filteredField sys κ h α ℓ) Set.univ (x 0) x :=
    ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun s hs ↦ (hderiv s hs).hasDerivWithinAt⟩
  exact isForwardInvariant_cbfSafeSet sys κ h α ℓ hh hα hfeas (x 0) hx₀ x hx_sol t ht

/-- A point `xStar` is an undesirable (spurious) equilibrium of the filtered system if it is an
equilibrium of `filteredField sys κ h α ℓ` but not of `sys.nominalField κ`. -/
def IsUndesirableEquilibrium (xStar : Fin n → ℝ) : Prop :=
  filteredField sys κ h α ℓ xStar = 0 ∧ sys.nominalField κ xStar ≠ 0

/-- Definitional unfolding of `IsUndesirableEquilibrium`. -/
theorem isUndesirableEquilibrium_def (xStar : Fin n → ℝ) :
    IsUndesirableEquilibrium sys κ h α ℓ xStar =
      (filteredField sys κ h α ℓ xStar = 0 ∧ sys.nominalField κ xStar ≠ 0) := by rfl

@[grind =]
theorem isUndesirableEquilibrium_iff {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {xStar : Fin n → ℝ} :
    IsUndesirableEquilibrium sys κ h α ℓ xStar ↔
      filteredField sys κ h α ℓ xStar = 0 ∧ sys.nominalField κ xStar ≠ 0 := Iff.rfl

/-- Under a nominal stabilizing controller, any undesirable equilibrium of the filtered system is
distinct from the origin. -/
theorem undesirableEquilibrium_ne_zero {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {xStar : Fin n → ℝ}
    (hnom : IsNominalStabilizing sys κ)
    (hunde : IsUndesirableEquilibrium sys κ h α ℓ xStar) :
    xStar ≠ 0 :=
  fun h0 ↦ hunde.2 ((hnom.eq_zero_iff xStar).mpr h0)

/-- At any undesirable equilibrium, the safety filter correction `cbfFilter` is nonzero. -/
theorem cbfFilter_ne_zero_of_isUndesirableEquilibrium {sys : ControlAffineSystem n m}
    {κ : (Fin n → ℝ) → (Fin m → ℝ)} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {xStar : Fin n → ℝ}
    (hunde : IsUndesirableEquilibrium sys κ h α ℓ xStar) :
    cbfFilter sys κ h α ℓ xStar ≠ 0 := by
  intro hv0
  have h1 := hunde.1
  rw [filteredField_apply, hv0, Matrix.mulVec_zero, add_zero] at h1
  exact hunde.2 h1

end FilterDynamics

/-- Reachable set
$\mathcal{R}_{\mathrm{fs}}(t, \mathcal{X}_0) = \{\phi(t, x_0) \mid x_0 \in \mathcal{X}_0\}$
at time `t` from initial set `X₀` under flow map `φ`. -/
def filteredReachSet {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (X₀ : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ODE.reachSetAt φ t X₀

/-- Definitional unfolding of `filteredReachSet`. -/
theorem filteredReachSet_def {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (X₀ : Set (Fin n → ℝ)) :
    filteredReachSet φ t X₀ = ODE.reachSetAt φ t X₀ := by rfl

@[grind =]
theorem mem_filteredReachSet_iff {n : ℕ} {φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ}
    {X₀ : Set (Fin n → ℝ)} {y : Fin n → ℝ} :
    y ∈ filteredReachSet φ t X₀ ↔ ∃ x₀ ∈ X₀, φ t x₀ = y :=
  ODE.mem_reachSetAt_iff

/-- At `t = 0`, `filteredReachSet φ 0 X₀ = X₀` for any autonomous flow semigroup `φ`. -/
@[simp, grind =]
theorem filteredReachSet_zero {n : ℕ} {φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : ODE.IsFlowSemigroup φ) (X₀ : Set (Fin n → ℝ)) :
    filteredReachSet φ 0 X₀ = X₀ := by
  rw [filteredReachSet_def]
  exact ODE.reachSetAt_zero hφ X₀

/-- Time-shift semigroup property
`filteredReachSet φ (s + t) X₀ = filteredReachSet φ t (filteredReachSet φ s X₀)`
for a time-invariant flow semigroup `φ`. -/
theorem filteredReachSet_shift {n : ℕ} {φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : ODE.IsFlowSemigroup φ) (s t : ℝ) (X₀ : Set (Fin n → ℝ)) :
    filteredReachSet φ (s + t) X₀ = filteredReachSet φ t (filteredReachSet φ s X₀) := by
  rw [filteredReachSet_def, filteredReachSet_def, filteredReachSet_def]
  exact ODE.reachSetAt_add hφ s t X₀

/-- Forward invariance of `cbfSafeSet h` expressed at the reachable-set level: for
`X₀ ⊆ cbfSafeSet h` and `t ≥ 0`, `filteredReachSet φ t X₀ ⊆ cbfSafeSet h`. -/
theorem filteredReachSet_subset_cbfSafeSet {n m N L : ℕ}
    (sys : ControlAffineSystem n m) (κ : (Fin n → ℝ) → (Fin m → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ)
    (ℓ : Fin L → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hα : ∀ i, IsExtendedClassKInf (α i))
    (hfeas : ∀ z : Fin n → ℝ, (cbfFeasibleSet sys κ h α ℓ z).Nonempty)
    {φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : ∀ x₀ ∈ cbfSafeSet h,
      ODE.IsGlobalForwardODESol (filteredField sys κ h α ℓ) Set.univ x₀ (fun t ↦ φ t x₀))
    {X₀ : Set (Fin n → ℝ)} (hX₀ : X₀ ⊆ cbfSafeSet h) {t : ℝ} (ht : 0 ≤ t) :
    filteredReachSet φ t X₀ ⊆ cbfSafeSet h := by
  rintro y hy
  obtain ⟨x₀, hx₀, rfl⟩ := mem_filteredReachSet_iff.mp hy
  exact isForwardInvariant_cbfSafeSet sys κ h α ℓ hh hα hfeas
    x₀ (hX₀ hx₀) (fun s ↦ φ s x₀) (hφ x₀ (hX₀ hx₀)) t ht

end ForwardInvarianceAndReachability

end Papers.arxiv_2504_08249
