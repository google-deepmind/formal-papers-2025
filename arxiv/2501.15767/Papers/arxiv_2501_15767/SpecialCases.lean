module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Maaz, Timothy C. Y. Chan, "Formal
   Verification of Markov Processes with Learned Parameters", arXiv:2501.15767 (v2),
   https://arxiv.org/abs/2501.15767v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15767.Formulation

/-!
# Fixed-Parameter Special Cases and Non-Degenerate Two-State Process Witnesses

Formalizes the six fixed-parameter special cases of the discounted reward bilinear program from
Appendix E (`\label{sec:app:special_cases}`, Table 2 `\label{tab:special_cases}`,
`main.tex:727-746`) and non-degenerate `Fin 2` joint-hypothesis witnesses for the discounted reward
(matching the two-state, two-feature example of Appendix F.3, `main.tex:782-812`), reachability,
and expected hitting-time bilinear programs under standard Lean axioms.

## Main declarations

* **Appendix E special cases**: `fixedPiObjectiveLinearMap`, `fixedPiObjectiveLinearMap_apply`,
  `fixedPBellmanResidualLinearMap`, `fixedPBellmanResidualLinearMap_apply`,
  `mem_ker_fixedPBellmanResidualLinearMap_iff`, `bellmanBilinearMap`, `bellmanBilinearMap_apply`,
  `specialCase_fixedPi_decomposition`, `specialCase_fixedP_linear`, `specialCase_fixedR_residual`,
  `specialCase_fixedPiP_linear`, `specialCase_fixedPiR_decomposition`,
  `fixedPRReducedObjectiveLinearMap`, `fixedPRReducedObjectiveLinearMap_apply`,
  `specialCase_fixedPR_reduction_of_isUnit`, `specialCase_fixedPR_reduction`.
* **Non-degenerate `Fin 2` joint-hypothesis witnesses (Appendix F.3)**:
  `exampleDiscountedRewardProgram`, `exampleDiscountedRewardAssignment`,
  `exampleDiscountedReward_witness`, `exampleReachabilityProgram`, `exampleReachabilityAssignment`,
  `exampleReachability_witness`, `exampleHittingTimeProgram`, `exampleHittingTimeAssignment`,
  `exampleHittingTime_witness`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2501_15767

noncomputable section

/-! ### 1. Appendix E: Fixed-Parameter Special Cases (Table 2) -/

section SpecialCases

variable {ι : Type*} [Fintype ι]

/-- For fixed initial distribution `π`, the objective `v ↦ π ⬝ᵥ v` is linear in `v`
(Appendix E, Table 2 `\label{tab:special_cases}`, cases `π`, `(π, P)`, and `(π, r)`). -/
def fixedPiObjectiveLinearMap (π : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := π ⬝ᵥ v
  map_add' v w := dotProduct_add π v w
  map_smul' c v := dotProduct_smul c π v

/-- Definitional expansion of `fixedPiObjectiveLinearMap`. -/
theorem fixedPiObjectiveLinearMap_def (π : ι → ℝ) :
    fixedPiObjectiveLinearMap π =
      { toFun := fun v ↦ π ⬝ᵥ v
        map_add' := fun v w ↦ dotProduct_add π v w
        map_smul' := fun c v ↦ dotProduct_smul c π v } := rfl

/-- Evaluation of `fixedPiObjectiveLinearMap`. -/
@[simp, grind =] theorem fixedPiObjectiveLinearMap_apply (π v : ι → ℝ) :
    fixedPiObjectiveLinearMap π v = π ⬝ᵥ v := rfl

/-- For fixed transition matrix `P` and discount factor `lam`, the Bellman residual
`(v, r) ↦ (1 - lam • P) *ᵥ v - r` is a linear map in `(v, r)`
(Appendix E, Table 2 `\label{tab:special_cases}`, cases `P` and `(π, P)`). -/
def fixedPBellmanResidualLinearMap [DecidableEq ι] (lam : ℝ) (P : Matrix ι ι ℝ) :
    ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] (ι → ℝ) where
  toFun vr := ((1 : Matrix ι ι ℝ) - lam • P) *ᵥ vr.1 - vr.2
  map_add' vr₁ vr₂ := by
    change ((1 : Matrix ι ι ℝ) - lam • P) *ᵥ (vr₁.1 + vr₂.1) - (vr₁.2 + vr₂.2) =
      (((1 : Matrix ι ι ℝ) - lam • P) *ᵥ vr₁.1 - vr₁.2) +
        (((1 : Matrix ι ι ℝ) - lam • P) *ᵥ vr₂.1 - vr₂.2)
    rw [Matrix.mulVec_add]; abel
  map_smul' c vr := by
    change ((1 : Matrix ι ι ℝ) - lam • P) *ᵥ (c • vr.1) - c • vr.2 =
      c • (((1 : Matrix ι ι ℝ) - lam • P) *ᵥ vr.1 - vr.2)
    rw [Matrix.mulVec_smul, smul_sub]

/-- Evaluation of `fixedPBellmanResidualLinearMap`. -/
@[simp, grind =] theorem fixedPBellmanResidualLinearMap_apply [DecidableEq ι]
    (lam : ℝ) (P : Matrix ι ι ℝ) (vr : (ι → ℝ) × (ι → ℝ)) :
    fixedPBellmanResidualLinearMap lam P vr = ((1 : Matrix ι ι ℝ) - lam • P) *ᵥ vr.1 - vr.2 := rfl

/-- Kernel characterization of `fixedPBellmanResidualLinearMap`: `(v, r)` lies in the kernel if
and only if the Bellman equation `v = lam • (P *ᵥ v) + r` holds. -/
theorem mem_ker_fixedPBellmanResidualLinearMap_iff [DecidableEq ι] (lam : ℝ) (P : Matrix ι ι ℝ)
    (v r : ι → ℝ) :
    (v, r) ∈ LinearMap.ker (fixedPBellmanResidualLinearMap lam P) ↔
      v = lam • (P *ᵥ v) + r := by
  rw [LinearMap.mem_ker, fixedPBellmanResidualLinearMap_apply, sub_eq_zero, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_iff_eq_add']

/-- The bilinear Bellman coupling `(P, v) ↦ lam • (P *ᵥ v)` appearing in the constraint
`v = lam • (P *ᵥ v) + r` (Appendix E, Table 2 `\label{tab:special_cases}`). -/
def bellmanBilinearMap (lam : ℝ) : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.mk₂ ℝ (fun P v ↦ lam • (P *ᵥ v))
    (fun P₁ P₂ v ↦ by rw [Matrix.add_mulVec, smul_add])
    (fun c P v ↦ by rw [Matrix.smul_mulVec, smul_comm])
    (fun P v₁ v₂ ↦ by rw [Matrix.mulVec_add, smul_add])
    (fun c P v ↦ by rw [Matrix.mulVec_smul, smul_comm])

/-- Definitional expansion of `bellmanBilinearMap`. -/
theorem bellmanBilinearMap_def (lam : ℝ) :
    bellmanBilinearMap (ι := ι) lam =
      LinearMap.mk₂ ℝ (fun P v ↦ lam • (P *ᵥ v))
        (fun P₁ P₂ v ↦ by rw [Matrix.add_mulVec, smul_add])
        (fun c P v ↦ by rw [Matrix.smul_mulVec, smul_comm])
        (fun P v₁ v₂ ↦ by rw [Matrix.mulVec_add, smul_add])
        (fun c P v ↦ by rw [Matrix.mulVec_smul, smul_comm]) := rfl

/-- Evaluation of `bellmanBilinearMap`. -/
@[simp, grind =] theorem bellmanBilinearMap_apply (lam : ℝ) (P : Matrix ι ι ℝ) (v : ι → ℝ) :
    bellmanBilinearMap lam P v = lam • (P *ᵥ v) := rfl

/-- Special case with fixed `π` (Appendix E, Table 2 `\label{tab:special_cases}`, row 1): the
objective `v ↦ π ⬝ᵥ v` becomes the linear map `fixedPiObjectiveLinearMap π`, while the Bellman
constraint retains the bilinear coupling `bellmanBilinearMap lam P v`. -/
theorem specialCase_fixedPi_decomposition (lam : ℝ) (π : ι → ℝ) (P : Matrix ι ι ℝ)
    (r v : ι → ℝ) :
    π ⬝ᵥ v = fixedPiObjectiveLinearMap π v ∧
      (v = lam • (P *ᵥ v) + r ↔ v - bellmanBilinearMap lam P v = r) := by
  refine ⟨rfl, ?_⟩
  rw [bellmanBilinearMap_apply, sub_eq_iff_eq_add']

/-- Special case with fixed `P` (Appendix E, Table 2 `\label{tab:special_cases}`, row 2): the
objective `π ⬝ᵥ v` remains bilinear (`dotProductBilin ℝ ℝ π v`), while the Bellman constraint
becomes the linear kernel condition `(v, r) ∈ LinearMap.ker (fixedPBellmanResidualLinearMap lam P)`.
-/
theorem specialCase_fixedP_linear [DecidableEq ι] (lam : ℝ) (π : ι → ℝ) (P : Matrix ι ι ℝ)
    (r v : ι → ℝ) :
    π ⬝ᵥ v = dotProductBilin ℝ ℝ π v ∧
      (v = lam • (P *ᵥ v) + r ↔
        (v, r) ∈ LinearMap.ker (fixedPBellmanResidualLinearMap lam P)) :=
  ⟨rfl, (mem_ker_fixedPBellmanResidualLinearMap_iff lam P v r).symm⟩

/-- Special case with fixed `r` (Appendix E, Table 2 `\label{tab:special_cases}`, row 3): the
objective `π ⬝ᵥ v` remains bilinear (`dotProductBilin ℝ ℝ π v`) and the Bellman constraint
rewrites as `v - bellmanBilinearMap lam P v = r`, retaining the bilinear coupling `(P, v)`. -/
theorem specialCase_fixedR_residual (lam : ℝ) (π : ι → ℝ) (P : Matrix ι ι ℝ) (r v : ι → ℝ) :
    π ⬝ᵥ v = dotProductBilin ℝ ℝ π v ∧
      (v = lam • (P *ᵥ v) + r ↔ v - bellmanBilinearMap lam P v = r) := by
  refine ⟨rfl, ?_⟩
  rw [bellmanBilinearMap_apply, sub_eq_iff_eq_add']

/-- Special case with fixed `(π, P)` (Appendix E, Table 2 `\label{tab:special_cases}`, row 4):
both the objective `v ↦ π ⬝ᵥ v` and the Bellman constraint `(v, r) ↦ (1 - lam • P) *ᵥ v - r = 0`
are linear. -/
theorem specialCase_fixedPiP_linear [DecidableEq ι] (lam : ℝ) (π : ι → ℝ) (P : Matrix ι ι ℝ)
    (r v : ι → ℝ) :
    π ⬝ᵥ v = fixedPiObjectiveLinearMap π v ∧
      (v = lam • (P *ᵥ v) + r ↔
        (v, r) ∈ LinearMap.ker (fixedPBellmanResidualLinearMap lam P)) :=
  ⟨rfl, (mem_ker_fixedPBellmanResidualLinearMap_iff lam P v r).symm⟩

/-- Special case with fixed `(π, r)` (Appendix E, Table 2 `\label{tab:special_cases}`, row 5):
the objective reduces to the linear map `fixedPiObjectiveLinearMap π`, while the Bellman
constraint retains the bilinear coupling `bellmanBilinearMap lam P v`. -/
theorem specialCase_fixedPiR_decomposition (lam : ℝ) (π : ι → ℝ) (P : Matrix ι ι ℝ)
    (r v : ι → ℝ) :
    π ⬝ᵥ v = fixedPiObjectiveLinearMap π v ∧
      (v = lam • (P *ᵥ v) + r ↔ v - bellmanBilinearMap lam P v = r) := by
  refine ⟨rfl, ?_⟩
  rw [bellmanBilinearMap_apply, sub_eq_iff_eq_add']

/-- For fixed `(P, r)` and `lam`, the reduced objective `π ↦ π ⬝ᵥ discountedValueVec lam P r`
is a linear functional in `π`
(Appendix E, Table 2 `\label{tab:special_cases}`, row 6). -/
def fixedPRReducedObjectiveLinearMap [DecidableEq ι] (lam : ℝ)
    (P : Matrix ι ι ℝ) (r : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun π := π ⬝ᵥ discountedValueVec lam P r
  map_add' π₁ π₂ := add_dotProduct π₁ π₂ (discountedValueVec lam P r)
  map_smul' c π := smul_dotProduct c π (discountedValueVec lam P r)

/-- Definitional expansion of `fixedPRReducedObjectiveLinearMap`. -/
theorem fixedPRReducedObjectiveLinearMap_def [DecidableEq ι] (lam : ℝ) (P : Matrix ι ι ℝ)
    (r : ι → ℝ) :
    fixedPRReducedObjectiveLinearMap lam P r =
      { toFun := fun π ↦ π ⬝ᵥ discountedValueVec lam P r
        map_add' := fun π₁ π₂ ↦ add_dotProduct π₁ π₂ (discountedValueVec lam P r)
        map_smul' := fun c π ↦ smul_dotProduct c π (discountedValueVec lam P r) } := rfl

/-- Evaluation of `fixedPRReducedObjectiveLinearMap` equals `discountedReward lam π P r`. -/
@[simp, grind =] theorem fixedPRReducedObjectiveLinearMap_apply [DecidableEq ι] (lam : ℝ)
    (P : Matrix ι ι ℝ) (r π : ι → ℝ) :
    fixedPRReducedObjectiveLinearMap lam P r π = discountedReward lam π P r := by
  rw [discountedReward_def]; rfl

/-- Elimination of `v` for fixed `(P, r)` under `IsUnit (1 - lam • P)`: the Bellman constraint
holds iff `v = discountedValueVec lam P r`, leaving the objective linear in `π`. -/
theorem specialCase_fixedPR_reduction_of_isUnit [DecidableEq ι] {lam : ℝ} {P : Matrix ι ι ℝ}
    (hP : IsUnit ((1 : Matrix ι ι ℝ) - lam • P)) (r v π : ι → ℝ) :
    (v = lam • (P *ᵥ v) + r ↔ v = discountedValueVec lam P r) ∧
      (v = lam • (P *ᵥ v) + r →
        π ⬝ᵥ v = fixedPRReducedObjectiveLinearMap lam P r π) := by
  have hb := discounted_bellman_iff_of_isUnit hP r v
  have heq : v = lam • (P *ᵥ v) + r ↔ v = discountedValueVec lam P r := hb.1.trans hb.2
  refine ⟨heq, fun hv ↦ ?_⟩
  rw [heq.mp hv, fixedPRReducedObjectiveLinearMap_apply, discountedReward_def]

/-- Special case with fixed `(P, r)` (Appendix E, Table 2 `\label{tab:special_cases}`, row 6): for
row-stochastic `P` and `lam ∈ (0, 1)`, `v` is uniquely determined as `discountedValueVec lam P r`,
eliminating the Bellman constraint and leaving `π ↦ fixedPRReducedObjectiveLinearMap lam P r π`
linear in `π`. -/
theorem specialCase_fixedPR_reduction [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (r v π : ι → ℝ) :
    (v = lam • (P *ᵥ v) + r ↔ v = discountedValueVec lam P r) ∧
      (v = lam • (P *ᵥ v) + r →
        π ⬝ᵥ v = fixedPRReducedObjectiveLinearMap lam P r π ∧
          fixedPRReducedObjectiveLinearMap lam P r π = discountedReward lam π P r) := by
  have hred := specialCase_fixedPR_reduction_of_isUnit
    (isUnit_one_sub_smul_of_mem_rowStochastic hP hlam) r v π
  exact ⟨hred.1, fun hv ↦ ⟨hred.2 hv, fixedPRReducedObjectiveLinearMap_apply lam P r π⟩⟩

end SpecialCases

/-! ### 2. Appendix F.3 and Non-Degenerate `Fin 2` Joint-Hypothesis Witnesses -/

section ConcreteWitnesses

/-- Two-state, two-feature discounted reward bilinear program matching the worked example of
Appendix F.3 (`main.tex:782-812`), with `λ = 1 / 2`, non-constant affine model
`f 0 x = fun _ ↦ (1 / 400) * x 0 + (1 / 400) * x 1`, `X = {x | 65 ≤ x 0 ∧ 100 ≤ x 1}`,
`P = ![![1 - θ₀, θ₀], ![0, 1]]`, `π = r = ![1, 0]`, and nontrivial `Fin 1` constraints. -/
def exampleDiscountedRewardProgram :
    DiscountedRewardProgram (Fin 2) (Fin 2) (Fin 1) (fun _ : Fin 1 ↦ Fin 1)
      (Fin 1) (Fin 1) (Fin 1) where
  lam := 1 / 2
  f := fun _ x ↦ (Matrix.of ![![(1 / 400 : ℝ), 1 / 400]] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x + 0
  Aπ := 0
  bπ := ![(1 : ℝ), 0]
  AP := Matrix.of fun p _ ↦ match p with
    | (0, 0) => -1 | (0, 1) => 1 | (1, 0) => 0 | (1, 1) => 0
  bP := fun p ↦ match p with
    | (0, 0) => 1 | (0, 1) => 0 | (1, 0) => 0 | (1, 1) => 1
  Ar := 0
  br := ![(1 : ℝ), 0]
  Cπ := Matrix.of ![![(-1 : ℝ), 0]]
  dπ := ![-1 / 2]
  CP := Matrix.of fun _ p ↦ match p with | (0, 1) => 1 | _ => 0
  dP := ![3 / 4]
  Cr := Matrix.of ![![(-1 : ℝ), 0]]
  dr := ![-1 / 2]
  X := { x : Fin 2 → ℝ | 65 ≤ x 0 ∧ 100 ≤ x 1 }

/-- Feasible assignment for `exampleDiscountedRewardProgram` at feature vector `x = ![80, 120]`,
giving `θ₀ = 1 / 2`, `P = ![![1 / 2, 1 / 2], ![0, 1]]`, `v = ![4 / 3, 0]`, and reward `4 / 3`. -/
def exampleDiscountedRewardAssignment :
    DiscountedRewardAssignment (Fin 2) (Fin 2) (Fin 1) (fun _ : Fin 1 ↦ Fin 1) where
  π := ![(1 : ℝ), 0]
  P := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]]
  r := ![(1 : ℝ), 0]
  v := ![(4 / 3 : ℝ), 0]
  x := ![(80 : ℝ), 120]
  θ := fun _ ↦ (1 / 2 : ℝ)

/-- Joint-hypothesis witness verifying MILP-representability of `X` and `f`, program feasibility,
window feasibility in `[1, 2]`, and exact discounted reward `4 / 3` for
`exampleDiscountedRewardProgram`. -/
theorem exampleDiscountedReward_witness :
    exampleDiscountedRewardProgram.lam ∈ Set.Ioo (0 : ℝ) 1 ∧
    IsMILPRepresentableSet exampleDiscountedRewardProgram.X ∧
    (∀ i : Fin 1, IsMILPRepresentableFun (exampleDiscountedRewardProgram.f i)) ∧
    IsDiscountedRewardFeasible exampleDiscountedRewardProgram exampleDiscountedRewardAssignment ∧
    IsDiscountedRewardWindowFeasible exampleDiscountedRewardProgram (1 : EReal) (2 : EReal)
      exampleDiscountedRewardAssignment ∧
    discountedReward exampleDiscountedRewardProgram.lam exampleDiscountedRewardAssignment.π
      exampleDiscountedRewardAssignment.P exampleDiscountedRewardAssignment.r = 4 / 3 := by
  have hlam : exampleDiscountedRewardProgram.lam ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [exampleDiscountedRewardProgram]; constructor <;> norm_num
  have hX : IsMILPRepresentableSet exampleDiscountedRewardProgram.X := by
    have heq : exampleDiscountedRewardProgram.X =
        (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).halfspacePolyhedron ![-65, -100] := by
      ext x
      rw [Matrix.mem_halfspacePolyhedron_iff]
      simp only [exampleDiscountedRewardProgram, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two,
        Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_le_neg_iff]
    rw [heq]
    exact isMILPRepresentableSet_halfspacePolyhedron _ _
  have hf : ∀ i : Fin 1, IsMILPRepresentableFun (exampleDiscountedRewardProgram.f i) :=
    fun i ↦ by
      fin_cases i
      exact isMILPRepresentableFun_affine
        (Matrix.of ![![(1 / 400 : ℝ), 1 / 400]] : Matrix (Fin 1) (Fin 2) ℝ) 0
  have hbell : exampleDiscountedRewardAssignment.v =
      exampleDiscountedRewardProgram.lam •
        (exampleDiscountedRewardAssignment.P *ᵥ exampleDiscountedRewardAssignment.v) +
        exampleDiscountedRewardAssignment.r := by
    ext i; fin_cases i <;>
      norm_num [exampleDiscountedRewardAssignment, exampleDiscountedRewardProgram, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  have htheta : ∀ i : Fin 1, (fun j ↦ exampleDiscountedRewardAssignment.θ ⟨i, j⟩) =
      exampleDiscountedRewardProgram.f i exampleDiscountedRewardAssignment.x := by
    intro i; fin_cases i; ext j; fin_cases j
    norm_num [exampleDiscountedRewardAssignment, exampleDiscountedRewardProgram, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hpi : exampleDiscountedRewardAssignment.π =
      exampleDiscountedRewardProgram.Aπ *ᵥ exampleDiscountedRewardAssignment.θ +
        exampleDiscountedRewardProgram.bπ := by
    ext i; fin_cases i <;>
      norm_num [exampleDiscountedRewardAssignment, exampleDiscountedRewardProgram]
  have hPeq : vecMatrix exampleDiscountedRewardAssignment.P =
      exampleDiscountedRewardProgram.AP *ᵥ exampleDiscountedRewardAssignment.θ +
        exampleDiscountedRewardProgram.bP := by
    ext p; rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simp [exampleDiscountedRewardAssignment, exampleDiscountedRewardProgram, Matrix.mulVec,
        dotProduct]
    norm_num
  have hreq : exampleDiscountedRewardAssignment.r =
      exampleDiscountedRewardProgram.Ar *ᵥ exampleDiscountedRewardAssignment.θ +
        exampleDiscountedRewardProgram.br := by
    ext i; fin_cases i <;>
      norm_num [exampleDiscountedRewardAssignment, exampleDiscountedRewardProgram]
  have hCpi : exampleDiscountedRewardProgram.Cπ *ᵥ exampleDiscountedRewardAssignment.π ≤
      exampleDiscountedRewardProgram.dπ := by
    intro i; fin_cases i
    norm_num [exampleDiscountedRewardAssignment, exampleDiscountedRewardProgram, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hCP : exampleDiscountedRewardProgram.CP *ᵥ vecMatrix exampleDiscountedRewardAssignment.P ≤
      exampleDiscountedRewardProgram.dP := by
    intro i; fin_cases i
    simp [exampleDiscountedRewardAssignment, exampleDiscountedRewardProgram, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hCr : exampleDiscountedRewardProgram.Cr *ᵥ exampleDiscountedRewardAssignment.r ≤
      exampleDiscountedRewardProgram.dr := by
    intro i; fin_cases i
    norm_num [exampleDiscountedRewardAssignment, exampleDiscountedRewardProgram, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hPsto : exampleDiscountedRewardAssignment.P ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [exampleDiscountedRewardAssignment],
       fun i ↦ by fin_cases i <;>
         norm_num [exampleDiscountedRewardAssignment, Fin.sum_univ_two]⟩
  have hpiSmp : exampleDiscountedRewardAssignment.π ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑t.weights) :=
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [exampleDiscountedRewardAssignment],
       by norm_num [exampleDiscountedRewardAssignment, Fin.sum_univ_two]⟩
  have hx : exampleDiscountedRewardAssignment.x ∈ exampleDiscountedRewardProgram.X := by
    dsimp [exampleDiscountedRewardProgram, exampleDiscountedRewardAssignment]
    constructor <;> norm_num
  have hfeas : IsDiscountedRewardFeasible exampleDiscountedRewardProgram
      exampleDiscountedRewardAssignment :=
    isDiscountedRewardFeasible_iff.mpr
      ⟨hbell, htheta, hpi, hPeq, hreq, hCpi, hCP, hCr, hPsto, hpiSmp, hx⟩
  have hdot : exampleDiscountedRewardAssignment.π ⬝ᵥ exampleDiscountedRewardAssignment.v =
      4 / 3 := by
    norm_num [exampleDiscountedRewardAssignment, dotProduct, Fin.sum_univ_two]
  have hrew : discountedReward exampleDiscountedRewardProgram.lam
      exampleDiscountedRewardAssignment.π exampleDiscountedRewardAssignment.P
      exampleDiscountedRewardAssignment.r = 4 / 3 := by
    rw [← hfeas.objective_eq_discountedReward hlam, hdot]
  have hwin : IsDiscountedRewardWindowFeasible exampleDiscountedRewardProgram
      (1 : EReal) (2 : EReal) exampleDiscountedRewardAssignment := by
    rw [isDiscountedRewardWindowFeasible_iff, hdot]
    refine ⟨hfeas, ?_, ?_⟩
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
  exact ⟨hlam, hX, hf, hfeas, hwin, hrew⟩

/-- Non-degenerate `Fin 2` transient, `Fin 2` target, `Fin 2` feature reachability bilinear
program with box feature domain `[0, 1]^2`, non-constant linear model
`f 0 x = fun _ ↦ (1 / 4) * x 0 + (1 / 4) * x 1`, coupled `Q` and `R`, and nontrivial `Fin 1`
linear constraints `Cπ`, `CQR`. -/
def exampleReachabilityProgram :
    ReachabilityProgram (Fin 2) (Fin 2) (Fin 2) (Fin 1) (fun _ : Fin 1 ↦ Fin 1)
      (Fin 1) (Fin 1) where
  f := fun _ x ↦ (Matrix.of ![![(1 / 4 : ℝ), 1 / 4]] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x + 0
  Aπ := 0
  bπ := ![(1 / 2 : ℝ), 1 / 3]
  AQ := Matrix.of fun p _ ↦ match p with | (0, 1) => 1 | _ => 0
  bQ := fun p ↦ match p with
    | (0, 0) => 1 / 4 | (0, 1) => 0 | (1, 0) => 0 | (1, 1) => 1 / 2
  AR := Matrix.of fun p _ ↦ match p with | (0, 1) => -1 | _ => 0
  bR := fun p ↦ match p with
    | (0, 0) => 1 / 4 | (0, 1) => 1 / 2 | (1, 0) => 1 / 8 | (1, 1) => 1 / 4
  Cπ := Matrix.of ![![(-1 : ℝ), -1]]
  dπ := ![-1 / 2]
  CQR := Matrix.of fun _ q ↦ match q with
    | Sum.inl (0, 0) => 1 | Sum.inl (0, 1) => 1 | _ => 0
  dQR := ![3 / 4]
  X := { x : Fin 2 → ℝ | ![(0 : ℝ), 0] ≤ x ∧ x ≤ ![1, 1] }

/-- Feasible assignment for `exampleReachabilityProgram` at `x = ![1 / 2, 1 / 2]`, giving
`θ₀ = 1 / 4`, `Q = ![![1 / 4, 1 / 4], ![0, 1 / 2]]`, `R = ![![1 / 4, 1 / 4], ![1 / 8, 1 / 4]]`,
`v = ![11 / 12, 3 / 4]`, and reachability probability `17 / 24`. -/
def exampleReachabilityAssignment :
    ReachabilityAssignment (Fin 2) (Fin 2) (Fin 2) (Fin 1) (fun _ : Fin 1 ↦ Fin 1) where
  πT := ![(1 / 2 : ℝ), 1 / 3]
  Q := Matrix.of ![![(1 / 4 : ℝ), 1 / 4], ![0, 1 / 2]]
  R := Matrix.of ![![(1 / 4 : ℝ), 1 / 4], ![1 / 8, 1 / 4]]
  v := ![(11 / 12 : ℝ), 3 / 4]
  x := ![(1 / 2 : ℝ), 1 / 2]
  θ := fun _ ↦ (1 / 4 : ℝ)

/-- Joint-hypothesis witness verifying MILP-representability of `X` and `f`, reachability
feasibility, window feasibility in `[1 / 2, 1]`, and exact reachability probability `17 / 24` for
`exampleReachabilityProgram`. -/
theorem exampleReachability_witness :
    IsMILPRepresentableSet exampleReachabilityProgram.X ∧
    (∀ i : Fin 1, IsMILPRepresentableFun (exampleReachabilityProgram.f i)) ∧
    IsReachabilityFeasible exampleReachabilityProgram exampleReachabilityAssignment ∧
    IsReachabilityWindowFeasible exampleReachabilityProgram ((1 / 2 : ℝ) : EReal) (1 : EReal)
      exampleReachabilityAssignment ∧
    reachabilityProb exampleReachabilityAssignment.πT exampleReachabilityAssignment.Q
      exampleReachabilityAssignment.R = 17 / 24 := by
  have hX : IsMILPRepresentableSet exampleReachabilityProgram.X :=
    isMILPRepresentableSet_box ![(0 : ℝ), 0] ![1, 1]
  have hf : ∀ i : Fin 1, IsMILPRepresentableFun (exampleReachabilityProgram.f i) :=
    fun i ↦ by
      fin_cases i
      exact isMILPRepresentableFun_affine
        (Matrix.of ![![(1 / 4 : ℝ), 1 / 4]] : Matrix (Fin 1) (Fin 2) ℝ) 0
  have hbell : exampleReachabilityAssignment.v =
      exampleReachabilityAssignment.Q *ᵥ exampleReachabilityAssignment.v +
        exampleReachabilityAssignment.R *ᵥ (1 : Fin 2 → ℝ) := by
    ext i; fin_cases i <;>
      norm_num [exampleReachabilityAssignment, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have htheta : ∀ i : Fin 1, (fun j ↦ exampleReachabilityAssignment.θ ⟨i, j⟩) =
      exampleReachabilityProgram.f i exampleReachabilityAssignment.x := by
    intro i; fin_cases i; ext j; fin_cases j
    norm_num [exampleReachabilityAssignment, exampleReachabilityProgram, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hpi : exampleReachabilityAssignment.πT =
      exampleReachabilityProgram.Aπ *ᵥ exampleReachabilityAssignment.θ +
        exampleReachabilityProgram.bπ := by
    ext i; fin_cases i <;>
      norm_num [exampleReachabilityAssignment, exampleReachabilityProgram]
  have hQeq : vecMatrix exampleReachabilityAssignment.Q =
      exampleReachabilityProgram.AQ *ᵥ exampleReachabilityAssignment.θ +
        exampleReachabilityProgram.bQ := by
    ext p; rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simp [exampleReachabilityAssignment, exampleReachabilityProgram, Matrix.mulVec,
        dotProduct]
  have hReq : vecMatrix exampleReachabilityAssignment.R =
      exampleReachabilityProgram.AR *ᵥ exampleReachabilityAssignment.θ +
        exampleReachabilityProgram.bR := by
    ext p; rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simp [exampleReachabilityAssignment, exampleReachabilityProgram, Matrix.mulVec,
        dotProduct]
    norm_num
  have hCpi : exampleReachabilityProgram.Cπ *ᵥ exampleReachabilityAssignment.πT ≤
      exampleReachabilityProgram.dπ := by
    intro i; fin_cases i
    norm_num [exampleReachabilityAssignment, exampleReachabilityProgram, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hCQR : exampleReachabilityProgram.CQR *ᵥ
      Sum.elim (vecMatrix exampleReachabilityAssignment.Q)
        (vecMatrix exampleReachabilityAssignment.R) ≤
      exampleReachabilityProgram.dQR := by
    intro i; fin_cases i
    simp [exampleReachabilityAssignment, exampleReachabilityProgram, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hQsub : IsUniformStrictlyRowSubstochastic exampleReachabilityAssignment.Q :=
    isUniformStrictlyRowSubstochastic_iff.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [exampleReachabilityAssignment],
       fun i ↦ by fin_cases i <;>
         norm_num [exampleReachabilityAssignment, Fin.sum_univ_two]⟩
  have hRsub : IsRectRowSubstochastic exampleReachabilityAssignment.R :=
    isRectRowSubstochastic_iff.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [exampleReachabilityAssignment],
       fun i ↦ by fin_cases i <;>
         norm_num [exampleReachabilityAssignment, Fin.sum_univ_two]⟩
  have hpisub : IsSubstochasticVec exampleReachabilityAssignment.πT :=
    isSubstochasticVec_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [exampleReachabilityAssignment],
       by norm_num [exampleReachabilityAssignment, Fin.sum_univ_two]⟩
  have hx : exampleReachabilityAssignment.x ∈ exampleReachabilityProgram.X := by
    dsimp [exampleReachabilityProgram, exampleReachabilityAssignment]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num
  have hfeas : IsReachabilityFeasible exampleReachabilityProgram exampleReachabilityAssignment :=
    isReachabilityFeasible_iff.mpr
      ⟨hbell, htheta, hpi, hQeq, hReq, hCpi, hCQR, hQsub, hRsub, hpisub, hx⟩
  have hdot : exampleReachabilityAssignment.πT ⬝ᵥ exampleReachabilityAssignment.v = 17 / 24 := by
    norm_num [exampleReachabilityAssignment, dotProduct, Fin.sum_univ_two]
  have hprob : reachabilityProb exampleReachabilityAssignment.πT
      exampleReachabilityAssignment.Q exampleReachabilityAssignment.R = 17 / 24 := by
    rw [← hfeas.objective_eq_reachabilityProb, hdot]
  have hwin : IsReachabilityWindowFeasible exampleReachabilityProgram ((1 / 2 : ℝ) : EReal)
      (1 : EReal) exampleReachabilityAssignment := by
    rw [isReachabilityWindowFeasible_iff, hdot]
    refine ⟨hfeas, ?_, ?_⟩
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
  exact ⟨hX, hf, hfeas, hwin, hprob⟩

/-- Non-degenerate `Fin 2` transient, `Fin 2` feature expected hitting-time bilinear program with
box feature domain `[0, 1]^2`, non-constant linear model
`f 0 x = fun _ ↦ (1 / 4) * x 0 + (1 / 4) * x 1`, coupled `Q`, and nontrivial `Fin 1` constraints
`Cπ`, `CQ`. -/
def exampleHittingTimeProgram :
    HittingTimeProgram (Fin 2) (Fin 2) (Fin 1) (fun _ : Fin 1 ↦ Fin 1) (Fin 1) (Fin 1) where
  f := fun _ x ↦ (Matrix.of ![![(1 / 4 : ℝ), 1 / 4]] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x + 0
  Aπ := 0
  bπ := ![(1 / 2 : ℝ), 1 / 3]
  AQ := Matrix.of fun p _ ↦ match p with | (0, 1) => 1 | _ => 0
  bQ := fun p ↦ match p with
    | (0, 0) => 1 / 2 | (0, 1) => 0 | (1, 0) => 0 | (1, 1) => 1 / 2
  Cπ := Matrix.of ![![(-1 : ℝ), -1]]
  dπ := ![-1 / 2]
  CQ := Matrix.of fun _ p ↦ match p with | (0, 0) => 1 | (0, 1) => 1 | _ => 0
  dQ := ![4 / 5]
  X := { x : Fin 2 → ℝ | ![(0 : ℝ), 0] ≤ x ∧ x ≤ ![1, 1] }

/-- Feasible assignment for `exampleHittingTimeProgram` at `x = ![1 / 2, 1 / 2]`, giving
`θ₀ = 1 / 4`, `Q = ![![1 / 2, 1 / 4], ![0, 1 / 2]]`, `v = ![3, 2]`, and expected hitting time
`13 / 6`. -/
def exampleHittingTimeAssignment :
    HittingTimeAssignment (Fin 2) (Fin 2) (Fin 1) (fun _ : Fin 1 ↦ Fin 1) where
  πT := ![(1 / 2 : ℝ), 1 / 3]
  Q := Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 2]]
  v := ![(3 : ℝ), 2]
  x := ![(1 / 2 : ℝ), 1 / 2]
  θ := fun _ ↦ (1 / 4 : ℝ)

/-- Joint-hypothesis witness verifying MILP-representability of `X` and `f`, hitting-time
feasibility, window feasibility in `[2, 3]`, and exact expected hitting time `13 / 6` for
`exampleHittingTimeProgram`. -/
theorem exampleHittingTime_witness :
    IsMILPRepresentableSet exampleHittingTimeProgram.X ∧
    (∀ i : Fin 1, IsMILPRepresentableFun (exampleHittingTimeProgram.f i)) ∧
    IsHittingTimeFeasible exampleHittingTimeProgram exampleHittingTimeAssignment ∧
    IsHittingTimeWindowFeasible exampleHittingTimeProgram (2 : EReal) (3 : EReal)
      exampleHittingTimeAssignment ∧
    expectedHittingTime exampleHittingTimeAssignment.πT exampleHittingTimeAssignment.Q = 13 / 6 :=
  by
  have hX : IsMILPRepresentableSet exampleHittingTimeProgram.X :=
    isMILPRepresentableSet_box ![(0 : ℝ), 0] ![1, 1]
  have hf : ∀ i : Fin 1, IsMILPRepresentableFun (exampleHittingTimeProgram.f i) :=
    fun i ↦ by
      fin_cases i
      exact isMILPRepresentableFun_affine
        (Matrix.of ![![(1 / 4 : ℝ), 1 / 4]] : Matrix (Fin 1) (Fin 2) ℝ) 0
  have hbell : exampleHittingTimeAssignment.v =
      exampleHittingTimeAssignment.Q *ᵥ exampleHittingTimeAssignment.v + (1 : Fin 2 → ℝ) := by
    ext i; fin_cases i <;>
      norm_num [exampleHittingTimeAssignment, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have htheta : ∀ i : Fin 1, (fun j ↦ exampleHittingTimeAssignment.θ ⟨i, j⟩) =
      exampleHittingTimeProgram.f i exampleHittingTimeAssignment.x := by
    intro i; fin_cases i; ext j; fin_cases j
    norm_num [exampleHittingTimeAssignment, exampleHittingTimeProgram, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hpi : exampleHittingTimeAssignment.πT =
      exampleHittingTimeProgram.Aπ *ᵥ exampleHittingTimeAssignment.θ +
        exampleHittingTimeProgram.bπ := by
    ext i; fin_cases i <;>
      norm_num [exampleHittingTimeAssignment, exampleHittingTimeProgram]
  have hQeq : vecMatrix exampleHittingTimeAssignment.Q =
      exampleHittingTimeProgram.AQ *ᵥ exampleHittingTimeAssignment.θ +
        exampleHittingTimeProgram.bQ := by
    ext p; rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simp [exampleHittingTimeAssignment, exampleHittingTimeProgram, Matrix.mulVec, dotProduct]
  have hCpi : exampleHittingTimeProgram.Cπ *ᵥ exampleHittingTimeAssignment.πT ≤
      exampleHittingTimeProgram.dπ := by
    intro i; fin_cases i
    norm_num [exampleHittingTimeAssignment, exampleHittingTimeProgram, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hCQ : exampleHittingTimeProgram.CQ *ᵥ vecMatrix exampleHittingTimeAssignment.Q ≤
      exampleHittingTimeProgram.dQ := by
    intro i; fin_cases i
    simp [exampleHittingTimeAssignment, exampleHittingTimeProgram, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hQsub : IsUniformStrictlyRowSubstochastic exampleHittingTimeAssignment.Q :=
    isUniformStrictlyRowSubstochastic_iff.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [exampleHittingTimeAssignment],
       fun i ↦ by fin_cases i <;>
         norm_num [exampleHittingTimeAssignment, Fin.sum_univ_two]⟩
  have hpisub : IsSubstochasticVec exampleHittingTimeAssignment.πT :=
    isSubstochasticVec_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [exampleHittingTimeAssignment],
       by norm_num [exampleHittingTimeAssignment, Fin.sum_univ_two]⟩
  have hx : exampleHittingTimeAssignment.x ∈ exampleHittingTimeProgram.X := by
    dsimp [exampleHittingTimeProgram, exampleHittingTimeAssignment]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num
  have hfeas : IsHittingTimeFeasible exampleHittingTimeProgram exampleHittingTimeAssignment :=
    isHittingTimeFeasible_iff.mpr
      ⟨hbell, htheta, hpi, hQeq, hCpi, hCQ, hQsub, hpisub, hx⟩
  have hdot : exampleHittingTimeAssignment.πT ⬝ᵥ exampleHittingTimeAssignment.v = 13 / 6 := by
    norm_num [exampleHittingTimeAssignment, dotProduct, Fin.sum_univ_two]
  have htime : expectedHittingTime exampleHittingTimeAssignment.πT
      exampleHittingTimeAssignment.Q = 13 / 6 := by
    rw [← hfeas.objective_eq_expectedHittingTime, hdot]
  have hwin : IsHittingTimeWindowFeasible exampleHittingTimeProgram (2 : EReal) (3 : EReal)
      exampleHittingTimeAssignment := by
    rw [isHittingTimeWindowFeasible_iff, hdot]
    refine ⟨hfeas, ?_, ?_⟩
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
  exact ⟨hX, hf, hfeas, hwin, htime⟩

end ConcreteWitnesses

end

end Papers.arxiv_2501_15767
