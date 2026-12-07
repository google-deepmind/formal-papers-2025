module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "Clarke Differentials and the
   Envelope Theorem in Dynamic Programming", arXiv:2509.17103v4, https://arxiv.org/abs/2509.17103v4,
   DOI: https://doi.org/10.23952/cot.2027.1. Original paper copyright (c) 2025 Yuhki Hosoya,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
public import Papers.arxiv_2509_17103.Preliminaries

/-!
# Dynamic Programming Model, Bellman Equation, and Partial Clarke Differentials

Core dynamic programming foundations for Yuhki Hosoya, *Clarke Differentials and the Envelope
Theorem in Dynamic Programming* (`arXiv:2509.17103`, Sections 3.1–3.2):

1. **Extended-real reward codomain `ℝ ∪ {-∞}` (`toEReal`, `erealAffineOrderIso`)**:
   Single-period rewards take values in `{z : EReal | z ≠ ⊤}` via `EReal`, with order
   isomorphisms `toERealOrderIso : WithBot ℝ ≃o {z : EReal // z ≠ ⊤}` and
   `DynamicProgramming.erealAffineOrderIso`.
2. **Feasible paths and discounted utility (`feasiblePaths`, `discountedPartialSum`,
   `discountedUtility`)**: state trajectories `(x_t)_{t ∈ ℕ}` in `closure W` with `x_0 = x` and
   `x_{t+1} ∈ Γ(x_t)`, finite partial sums, and `Filter.limsup (discountedPartialSum δ w π) atTop`,
   with unconditional Bellman recursion (`discountedUtility_consPath`), `tsum` agreement, and
   exact convergence plus tail bounds when rewards are bounded above.
3. **Bellman equation, policy correspondence, and principle of optimality (`bellmanObj`,
   `bellmanRHS`, `SolvesBellmanOn`, `bellmanArgmax`, `valueFunction`, `valueFunctionReal`,
   `policyCorr`, `IsOptimalPath`)**: Bellman identity (`valueFunction_eq_bellmanRHS`),
   attainment (`valueFunction_solvesBellmanOn_of_nonempty_policyCorr`), envelope bounds, and
   forward/backward principle of optimality (`isOptimalPath_of_forall_mem_policyCorr`).
4. **Partial Clarke differential (`partialClarkeDirDerivX`, `partialClarkeSubdiffX`)**:
   partial directional derivative and subdifferential in the first variable, local congruence,
   strong-derivative singleton reduction, and bridge to `VariationalAnalysis.IsClarkeRegularAt`.

## Main declarations (`namespace Papers.arxiv_2509_17103`)

- Top-level: `toEReal`, `toEReal_ne_top`, `toEReal_strictMono`, `toEReal_add`, `toERealOrderIso`.
- `DynamicProgramming` paths & utility: `erealAffineOrderIso`, `consPath`, `tailPath`,
  `feasiblePaths`, `consPath_mem_feasiblePaths`, `tailPath_mem_feasiblePaths`,
  `nonempty_feasiblePaths`, `stepReward`, `discountedPartialSum`, `discountedUtility`,
  `discountedUtility_consPath`, `discountedUtility_eq_of_tendsto`,
  `discountedUtility_coe_eq_tsum`, `tendsto_discountedPartialSum_of_le_const`,
  `discountedUtility_le_of_le_const`, `discountedUtility_le_discountedPartialSum_add_tail`,
  `le_discountedUtility_of_ge_const`.
- `DynamicProgramming` Bellman & optimality: `bellmanObj`, `bellmanRHS`, `SolvesBellmanOn`,
  `bellmanArgmax`, `valueFunction`, `valueFunctionReal`, `policyCorr`, `IsOptimalPath`,
  `valueFunction_eq_bellmanRHS`, `mem_policyCorr_iff_eq_bellmanObj`,
  `valueFunction_solvesBellmanOn_of_nonempty_policyCorr`,
  `valueFunctionReal_eq_add_of_mem_policyCorr`, `valueFunctionReal_ge_add_of_mem`,
  `valueFunctionReal_sub_le_sub`, `forall_mem_policyCorr_of_isOptimalPath`,
  `valueFunctionReal_eq_partialSum_add_tail`, `isOptimalPath_of_forall_mem_policyCorr`,
  `isOptimalPath_of_forall_mem_policyCorr_of_bddAbove`,
  `bellman_policy_not_optimal_without_transversality`.
- `DynamicProgramming` partial Clarke: `partialClarkeDirDerivX`, `partialClarkeSubdiffX`,
  `partialClarkeDirDerivX_congr_nhds`, `partialClarkeSubdiffX_congr_nhds`,
  `partialClarkeSubdiffX_eq_singleton_of_hasStrongDerivAt`,
  `partialClarkeDirDerivX_eq_clarkeDirDeriv_prod`, `mem_partialClarkeSubdiffX_of_isClarkeRegularAt`.

## Source correspondence

- `sagara2.tex` (`arXiv:2509.17103`):
  - Section 3.1 (`\label{RF}`, lines 259–266): `toEReal`, `feasiblePaths` (fixing `x_0 = x` as in
    (2) and line 371), `discountedUtility` (defined via `Filter.limsup` in `EReal`,
    matching the convergent series whenever `w` is bounded above or summable while giving
    unconditional Bellman recursion via `erealAffineOrderIso`), `correspondenceGraph`.
  - Section 3.2 (`\label{B}`, lines 305–316, 333, 370–390): `bellmanObj`, `bellmanRHS`,
    `SolvesBellmanOn`, `bellmanArgmax`, `valueFunction`, `valueFunctionReal`, `policyCorr`,
    `IsOptimalPath`, `valueFunction_eq_bellmanRHS`, `valueFunctionReal_eq_add_of_mem_policyCorr`,
    `valueFunctionReal_sub_le_sub`, `forall_mem_policyCorr_of_isOptimalPath`,
    `partialClarkeDirDerivX`, `partialClarkeSubdiffX`.

## Source notes

- **Backward policy-to-path optimality without transversality (`sagara2.tex` line 315)**: the
  claim that `x_{t+1} ∈ G(x_t)` for all `t ≥ 0` implies optimality of `(x_t)` fails in general
  without a transversality or upper-boundedness condition (see
  `bellman_policy_not_optimal_without_transversality`, which exhibits `W = (0, ∞)`,
  `Γ(x) = [0, 2x]`, `w(x, y) = 2x - y`, `δ = 1/2`, `V̄(x) = 2x`, `G(x) = [0, 2x]`, where
  `x_t = 2^t` satisfies `x_{t+1} ∈ G(x_t)` for all `t` yet accumulates zero utility). Adding
  `δ^N V̄(x_N) → 0` (`isOptimalPath_of_forall_mem_policyCorr`) or `V̄ ≤ C` with `0 < δ < 1`
  (`isOptimalPath_of_forall_mem_policyCorr_of_bddAbove`) restores sufficiency.
-/

@[expose] public section

namespace Papers.arxiv_2509_17103

noncomputable section

open Filter Set Topology VariationalAnalysis
open scoped NNReal

/-- Canonical embedding of `WithBot ℝ` (modeling `ℝ ∪ {-∞}`) into `EReal`. -/
def toEReal (x : WithBot ℝ) : EReal :=
  WithBot.recBotCoe ⊥ (fun r : ℝ ↦ (r : EReal)) x

/-- Definitional unfolding of `toEReal`. -/
theorem toEReal_def (x : WithBot ℝ) :
    toEReal x = WithBot.recBotCoe ⊥ (fun r : ℝ ↦ (r : EReal)) x := rfl

@[simp, grind =]
theorem toEReal_bot : toEReal (⊥ : WithBot ℝ) = ⊥ := rfl

@[simp, grind =]
theorem toEReal_coe (r : ℝ) : toEReal (r : WithBot ℝ) = (r : EReal) := rfl

/-- Every element in the image of `toEReal` is strictly less than `+∞` (`≠ ⊤`). -/
theorem toEReal_ne_top (x : WithBot ℝ) : toEReal x ≠ ⊤ := by
  induction x using WithBot.recBotCoe <;> simp

/-- `toEReal` is strictly monotone. -/
theorem toEReal_strictMono : StrictMono toEReal := by
  intro a b hab
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe
  · exact (lt_irrefl _ hab).elim
  · simp
  · exact (not_lt_bot hab).elim
  · simpa [WithBot.coe_lt_coe] using WithBot.coe_lt_coe.1 hab

@[simp]
theorem toEReal_le_iff {x y : WithBot ℝ} : toEReal x ≤ toEReal y ↔ x ≤ y :=
  toEReal_strictMono.le_iff_le

@[simp]
theorem toEReal_lt_iff {x y : WithBot ℝ} : toEReal x < toEReal y ↔ x < y :=
  toEReal_strictMono.lt_iff_lt

@[simp]
theorem toEReal_eq_iff {x y : WithBot ℝ} : toEReal x = toEReal y ↔ x = y :=
  toEReal_strictMono.injective.eq_iff

/-- `toEReal` preserves addition. -/
theorem toEReal_add (x y : WithBot ℝ) : toEReal (x + y) = toEReal x + toEReal y := by
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe
  · simp
  · rw [WithBot.bot_add, toEReal_bot, EReal.bot_add]
  · rw [WithBot.add_bot, toEReal_bot, EReal.add_bot]
  · simp [← WithBot.coe_add, ← EReal.coe_add]

/-- Order isomorphism between `WithBot ℝ` and the subtype `{z : EReal // z ≠ ⊤}` representing
`ℝ ∪ {-∞}`. -/
def toERealOrderIso : WithBot ℝ ≃o {z : EReal // z ≠ ⊤} where
  toFun x := ⟨toEReal x, toEReal_ne_top x⟩
  invFun z := by
    classical
    exact if z.1 = ⊥ then ⊥ else (z.1.toReal : WithBot ℝ)
  left_inv x := by
    induction x using WithBot.recBotCoe with
    | bot => simp
    | coe r => simp [EReal.coe_ne_bot]
  right_inv z := by
    ext
    rcases z with ⟨z, hz⟩
    induction z using EReal.rec with
    | bot => simp
    | coe r => simp [EReal.coe_ne_bot]
    | top => exact (hz rfl).elim
  map_rel_iff' := by
    intro a b
    change toEReal a ≤ toEReal b ↔ a ≤ b
    exact toEReal_le_iff

@[simp]
theorem toERealOrderIso_coe (x : WithBot ℝ) : (toERealOrderIso x).1 = toEReal x := rfl

namespace DynamicProgramming

/-! ### Affine complete-lattice isomorphism on `EReal` -/

section ERealAffine

/-- For `r : ℝ` and `0 < δ`, the affine map `z ↦ (r : EReal) + (δ : EReal) * z` is an order
automorphism of `EReal`, hence commutes with arbitrary `iSup`, `Filter.limsup`, and
`Filter.liminf`. -/
def erealAffineOrderIso (r : ℝ) {δ : ℝ} (hδ : 0 < δ) : EReal ≃o EReal where
  toFun z := (r : EReal) + (δ : EReal) * z
  invFun z := ((δ⁻¹ : ℝ) : EReal) * (z - (r : EReal))
  left_inv z := by
    induction z using EReal.rec with
    | bot =>
      simp [EReal.mul_bot_of_pos (EReal.coe_pos.2 hδ),
        EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 hδ))]
    | coe u =>
      simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      field_simp [hδ.ne']
      ring
    | top =>
      simp [EReal.mul_top_of_pos (EReal.coe_pos.2 hδ),
        EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 hδ))]
  right_inv z := by
    induction z using EReal.rec with
    | bot =>
      simp [EReal.mul_bot_of_pos (EReal.coe_pos.2 hδ),
        EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 hδ))]
    | coe u =>
      simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      field_simp [hδ.ne']
      ring
    | top =>
      simp [EReal.mul_top_of_pos (EReal.coe_pos.2 hδ),
        EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 hδ))]
  map_rel_iff' {a b} := by
    have hmono : ∀ {x y : EReal}, x ≤ y →
        (r : EReal) + (δ : EReal) * x ≤ (r : EReal) + (δ : EReal) * y :=
      fun h ↦ add_le_add_right (mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hδ.le)) _
    refine ⟨fun h ↦ ?_, hmono⟩
    change (r : EReal) + (δ : EReal) * a ≤ (r : EReal) + (δ : EReal) * b at h
    have hinv_mono : Monotone (fun z : EReal ↦ ((δ⁻¹ : ℝ) : EReal) * (z - (r : EReal))) :=
      fun x y hxy ↦ mul_le_mul_of_nonneg_left (EReal.sub_le_sub hxy le_rfl)
        (EReal.coe_nonneg.2 (inv_pos.2 hδ).le)
    have hle := hinv_mono h
    have hcancel : ∀ z : EReal,
        ((δ⁻¹ : ℝ) : EReal) * (((r : EReal) + (δ : EReal) * z) - (r : EReal)) = z := by
      intro z
      induction z using EReal.rec with
      | bot =>
        simp [EReal.mul_bot_of_pos (EReal.coe_pos.2 hδ),
          EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 hδ))]
      | coe u =>
        simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
        field_simp [hδ.ne']
        ring
      | top =>
        simp [EReal.mul_top_of_pos (EReal.coe_pos.2 hδ),
          EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 hδ))]
    dsimp only at hle
    rwa [hcancel a, hcancel b] at hle

@[simp, grind =]
theorem erealAffineOrderIso_apply (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : EReal) :
    erealAffineOrderIso r hδ z = (r : EReal) + (δ : EReal) * z := rfl

@[simp, grind =]
theorem erealAffineOrderIso_symm_apply (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : EReal) :
    (erealAffineOrderIso r hδ).symm z = ((δ⁻¹ : ℝ) : EReal) * (z - (r : EReal)) := rfl

end ERealAffine

/-! ### Path operations and feasible trajectories -/

section PathOps

variable {X : Type*}

/-- Prepending an initial state `x` to a trajectory `σ : ℕ → X`. -/
def consPath (x : X) (σ : ℕ → X) : ℕ → X
  | 0 => x
  | t + 1 => σ t

@[simp, grind =]
theorem consPath_zero (x : X) (σ : ℕ → X) : consPath x σ 0 = x := rfl

@[simp, grind =]
theorem consPath_succ (x : X) (σ : ℕ → X) (t : ℕ) : consPath x σ (t + 1) = σ t := rfl

/-- Shifting a trajectory `π : ℕ → X` forward by one period (`t ↦ π (t + 1)`). -/
def tailPath (π : ℕ → X) : ℕ → X := fun t ↦ π (t + 1)

/-- Definitional unfolding of `DynamicProgramming.tailPath`. -/
theorem tailPath_def (π : ℕ → X) : tailPath π = fun t ↦ π (t + 1) := rfl

@[simp, grind =]
theorem tailPath_apply (π : ℕ → X) (t : ℕ) : tailPath π t = π (t + 1) := rfl

@[simp]
theorem tailPath_consPath (x : X) (σ : ℕ → X) : tailPath (consPath x σ) = σ := by
  ext t; rfl

@[simp]
theorem consPath_tailPath (π : ℕ → X) : consPath (π 0) (tailPath π) = π := by
  ext (_ | t) <;> rfl

/-- Iterating `tailPath` `t` times shifts indices by `t`. -/
@[simp]
theorem tailPath_iterate_apply (π : ℕ → X) (t n : ℕ) : tailPath^[t] π n = π (n + t) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', tailPath_apply, ih]
    abel_nf

end PathOps

section FeasiblePaths

variable {X : Type*} [TopologicalSpace X]

/-- Set `Π(x)` of feasible infinite-horizon trajectories `(x_t)_{t ∈ ℕ}` starting at `x_0 = x`,
remaining in `closure W`, and satisfying `x_{t+1} ∈ Γ(x_t)` for all `t ∈ ℕ`. -/
def feasiblePaths (W : Set X) (Γ : X → Set X) (x : X) : Set (ℕ → X) :=
  {π : ℕ → X | π 0 = x ∧ (∀ t, π t ∈ closure W) ∧ ∀ t, π (t + 1) ∈ Γ (π t)}

/-- Definitional unfolding of `DynamicProgramming.feasiblePaths`. -/
theorem feasiblePaths_def (W : Set X) (Γ : X → Set X) (x : X) :
    feasiblePaths W Γ x =
      {π : ℕ → X | π 0 = x ∧ (∀ t, π t ∈ closure W) ∧ ∀ t, π (t + 1) ∈ Γ (π t)} := rfl

@[simp, grind =]
theorem mem_feasiblePaths_iff {W : Set X} {Γ : X → Set X} {x : X} {π : ℕ → X} :
    π ∈ feasiblePaths W Γ x ↔
      π 0 = x ∧ (∀ t, π t ∈ closure W) ∧ ∀ t, π (t + 1) ∈ Γ (π t) := Iff.rfl

/-- Every step `(π t, π (t + 1))` along a feasible trajectory lies in
`correspondenceGraph (closure W) Γ`. -/
theorem pair_mem_correspondenceGraph_of_mem_feasiblePaths {W : Set X} {Γ : X → Set X} {x : X}
    {π : ℕ → X} (hπ : π ∈ feasiblePaths W Γ x) (t : ℕ) :
    (π t, π (t + 1)) ∈ correspondenceGraph (closure W) Γ :=
  mem_correspondenceGraph_iff.2 ⟨hπ.2.1 t, hπ.2.2 t⟩

/-- If `x ∈ closure W`, `y ∈ Γ x`, and `σ ∈ feasiblePaths W Γ y`, then `consPath x σ` belongs to
`feasiblePaths W Γ x`. -/
theorem consPath_mem_feasiblePaths {W : Set X} {Γ : X → Set X} {x y : X} {σ : ℕ → X}
    (hx : x ∈ closure W) (hy : y ∈ Γ x) (hσ : σ ∈ feasiblePaths W Γ y) :
    consPath x σ ∈ feasiblePaths W Γ x := by
  rcases hσ with ⟨rfl, hcl, hstep⟩
  refine ⟨rfl, ?_, ?_⟩
  · rintro (_ | t)
    · exact hx
    · exact hcl t
  · rintro (_ | t)
    · exact hy
    · exact hstep t

/-- If `π ∈ feasiblePaths W Γ x`, then `π 1 ∈ Γ x` and `tailPath π ∈ feasiblePaths W Γ (π 1)`. -/
theorem tailPath_mem_feasiblePaths {W : Set X} {Γ : X → Set X} {x : X} {π : ℕ → X}
    (hπ : π ∈ feasiblePaths W Γ x) :
    π 1 ∈ Γ x ∧ tailPath π ∈ feasiblePaths W Γ (π 1) := by
  rcases hπ with ⟨rfl, hcl, hstep⟩
  exact ⟨hstep 0, rfl, fun t ↦ hcl (t + 1), fun t ↦ hstep (t + 1)⟩

/-- Every tail iterate `tailPath^[t] π` of a feasible path `π` is feasible from `π t`. -/
theorem iterate_tailPath_mem_feasiblePaths {W : Set X} {Γ : X → Set X} {x : X} {π : ℕ → X}
    (hπ : π ∈ feasiblePaths W Γ x) (t : ℕ) :
    tailPath^[t] π ∈ feasiblePaths W Γ (π t) := by
  refine ⟨by simp, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [tailPath_iterate_apply]; exact hπ.2.1 (n + t)
  · rw [tailPath_iterate_apply, tailPath_iterate_apply]
    simpa [Nat.add_assoc, Nat.add_comm 1 t] using hπ.2.2 (n + t)

/-- Every state `x ∈ closure W` admits at least one feasible trajectory whenever `Γ` maps
`closure W` into nonempty subsets of `closure W`. -/
theorem nonempty_feasiblePaths {W : Set X} {Γ : X → Set X}
    (hΓ_sub : ∀ z ∈ closure W, Γ z ⊆ closure W)
    (hΓ_ne : ∀ z ∈ closure W, (Γ z).Nonempty)
    {x : X} (hx : x ∈ closure W) :
    (feasiblePaths W Γ x).Nonempty := by
  classical
  let step : {z : X // z ∈ closure W} → {z : X // z ∈ closure W} := fun z ↦
    ⟨(hΓ_ne z.1 z.2).some, hΓ_sub z.1 z.2 (hΓ_ne z.1 z.2).some_mem⟩
  let seq : ℕ → {z : X // z ∈ closure W} := fun t ↦ step^[t] ⟨x, hx⟩
  refine ⟨fun t ↦ (seq t).1, rfl, fun t ↦ (seq t).2, fun t ↦ ?_⟩
  have hiter : seq (t + 1) = step (seq t) := Function.iterate_succ_apply' step t ⟨x, hx⟩
  dsimp only
  rw [hiter]
  exact (hΓ_ne (seq t).1 (seq t).2).some_mem

end FeasiblePaths

/-! ### Discounted partial sums and infinite-horizon utility -/

section DiscountedUtility

variable {X : Type*}

/-- Single-period discounted reward `(δ ^ t : ℝ) * w (π t, π (t + 1))` in `EReal`. -/
def stepReward (δ : ℝ) (w : X × X → EReal) (π : ℕ → X) (t : ℕ) : EReal :=
  ((δ ^ t : ℝ) : EReal) * w (π t, π (t + 1))

/-- Definitional unfolding of `DynamicProgramming.stepReward`. -/
theorem stepReward_def (δ : ℝ) (w : X × X → EReal) (π : ℕ → X) (t : ℕ) :
    stepReward δ w π t = ((δ ^ t : ℝ) : EReal) * w (π t, π (t + 1)) := rfl

@[simp, grind =]
theorem stepReward_zero (δ : ℝ) (w : X × X → EReal) (π : ℕ → X) :
    stepReward δ w π 0 = w (π 0, π 1) := by
  simp [stepReward]

/-- Shifting a trajectory factors out one power of `δ` from `stepReward`. -/
theorem stepReward_succ (δ : ℝ) (w : X × X → EReal) (π : ℕ → X) (t : ℕ) :
    stepReward δ w π (t + 1) = ((δ : ℝ) : EReal) * stepReward δ w (tailPath π) t := by
  simp only [stepReward, tailPath_apply, pow_succ', EReal.coe_mul, mul_assoc]

/-- Real-valued single-period reward coerced to `EReal`. -/
theorem stepReward_coe (δ : ℝ) (w : X × X → ℝ) (π : ℕ → X) (t : ℕ) :
    stepReward δ (fun p ↦ (w p : EReal)) π t =
      ((δ ^ t * w (π t, π (t + 1)) : ℝ) : EReal) := by
  rw [stepReward_def, EReal.coe_mul]

/-- Finite-horizon discounted partial sum `∑_{t < N} δ^t w(π_t, π_{t+1})` in `EReal`. -/
def discountedPartialSum (δ : ℝ) (w : X × X → EReal) (π : ℕ → X) (N : ℕ) : EReal :=
  ∑ t ∈ Finset.range N, stepReward δ w π t

/-- Definitional unfolding of `DynamicProgramming.discountedPartialSum`. -/
theorem discountedPartialSum_def (δ : ℝ) (w : X × X → EReal) (π : ℕ → X) (N : ℕ) :
    discountedPartialSum δ w π N = ∑ t ∈ Finset.range N, stepReward δ w π t := rfl

@[simp]
theorem discountedPartialSum_zero (δ : ℝ) (w : X × X → EReal) (π : ℕ → X) :
    discountedPartialSum δ w π 0 = 0 := by
  simp [discountedPartialSum]

/-- Appending period `N` to `discountedPartialSum`. -/
theorem discountedPartialSum_succ (δ : ℝ) (w : X × X → EReal) (π : ℕ → X) (N : ℕ) :
    discountedPartialSum δ w π (N + 1) =
      discountedPartialSum δ w π N + stepReward δ w π N := by
  simp [discountedPartialSum, Finset.sum_range_succ]

/-- One-step Bellman decomposition of `discountedPartialSum` for `0 ≤ δ`. -/
theorem discountedPartialSum_succ' {δ : ℝ} (hδ : 0 ≤ δ) (w : X × X → EReal) (π : ℕ → X)
    (N : ℕ) :
    discountedPartialSum δ w π (N + 1) =
      w (π 0, π 1) + ((δ : ℝ) : EReal) * discountedPartialSum δ w (tailPath π) N := by
  induction N with
  | zero => simp [discountedPartialSum]
  | succ n ih =>
    rw [discountedPartialSum_succ, ih, stepReward_succ, discountedPartialSum_succ,
      add_assoc, ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hδ)
        (EReal.coe_ne_top δ)]

/-- One-step decomposition of `discountedPartialSum` along `consPath x σ` for `0 ≤ δ`. -/
theorem discountedPartialSum_consPath {δ : ℝ} (hδ : 0 ≤ δ) (w : X × X → EReal) (x : X)
    (σ : ℕ → X) (N : ℕ) :
    discountedPartialSum δ w (consPath x σ) (N + 1) =
      w (x, σ 0) + ((δ : ℝ) : EReal) * discountedPartialSum δ w σ N := by
  rw [discountedPartialSum_succ' hδ]
  simp

/-- Finite-horizon discounted partial sum for a real-valued reward `w : X × X → ℝ`. -/
theorem discountedPartialSum_coe (δ : ℝ) (w : X × X → ℝ) (π : ℕ → X) (N : ℕ) :
    discountedPartialSum δ (fun p ↦ (w p : EReal)) π N =
      ((∑ t ∈ Finset.range N, δ ^ t * w (π t, π (t + 1)) : ℝ) : EReal) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [discountedPartialSum_succ, ih, stepReward_coe, Finset.sum_range_succ, EReal.coe_add]

/-- A finite discounted partial sum is never `+∞` when `0 ≤ δ` and every summand reward is
strictly below `+∞`. -/
theorem discountedPartialSum_ne_top {δ : ℝ} (hδ : 0 ≤ δ) {w : X × X → EReal} {π : ℕ → X}
    {N : ℕ} (hw : ∀ t < N, w (π t, π (t + 1)) ≠ ⊤) :
    discountedPartialSum δ w π N ≠ ⊤ := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [discountedPartialSum_succ]
    refine EReal.add_ne_top (ih fun t ht ↦ hw t (Nat.lt_succ_of_lt ht)) ?_
    rw [stepReward_def, EReal.mul_ne_top]
    exact ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.2 (pow_nonneg hδ n)),
      .inl (EReal.coe_ne_top _), .inr (hw n (Nat.lt_succ_self n))⟩

/-- A finite discounted partial sum is never `-∞` when `0 ≤ δ` and every summand reward is
strictly above `-∞`. -/
theorem discountedPartialSum_ne_bot {δ : ℝ} (hδ : 0 ≤ δ) {w : X × X → EReal} {π : ℕ → X}
    {N : ℕ} (hw : ∀ t < N, w (π t, π (t + 1)) ≠ ⊥) :
    discountedPartialSum δ w π N ≠ ⊥ := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [discountedPartialSum_succ]
    refine EReal.add_ne_bot_iff.2 ⟨ih fun t ht ↦ hw t (Nat.lt_succ_of_lt ht), ?_⟩
    rw [stepReward_def, EReal.mul_ne_bot]
    exact ⟨.inl (EReal.coe_ne_bot _), .inr (hw n (Nat.lt_succ_self n)),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (pow_nonneg hδ n))⟩

/-- Infinite-horizon discounted utility `∑_{t=0}^∞ δ^t w(π_t, π_{t+1})` defined as the `EReal`
`Filter.limsup` of `discountedPartialSum δ w π`. -/
def discountedUtility (δ : ℝ) (w : X × X → EReal) (π : ℕ → X) : EReal :=
  Filter.limsup (discountedPartialSum δ w π) atTop

/-- Definitional unfolding of `DynamicProgramming.discountedUtility`. -/
theorem discountedUtility_def (δ : ℝ) (w : X × X → EReal) (π : ℕ → X) :
    discountedUtility δ w π = Filter.limsup (discountedPartialSum δ w π) atTop := rfl

/-- When the discounted partial sums converge in `EReal` to `L`, `discountedUtility` equals `L`. -/
theorem discountedUtility_eq_of_tendsto {δ : ℝ} {w : X × X → EReal} {π : ℕ → X} {L : EReal}
    (hL : Tendsto (discountedPartialSum δ w π) atTop (𝓝 L)) :
    discountedUtility δ w π = L :=
  hL.limsup_eq

/-- Unconditional one-step Bellman decomposition of `discountedUtility` along `consPath x σ`
whenever `0 < δ` and `w (x, σ 0) ≠ ⊤`. -/
theorem discountedUtility_consPath {δ : ℝ} (hδ : 0 < δ) {w : X × X → EReal} {x : X}
    {σ : ℕ → X} (hw : w (x, σ 0) ≠ ⊤) :
    discountedUtility δ w (consPath x σ) =
      w (x, σ 0) + ((δ : ℝ) : EReal) * discountedUtility δ w σ := by
  rw [discountedUtility_def, ← Filter.limsup_nat_add (discountedPartialSum δ w (consPath x σ)) 1]
  have hstep : (fun N ↦ discountedPartialSum δ w (consPath x σ) (N + 1)) =
      fun N ↦ w (x, σ 0) + ((δ : ℝ) : EReal) * discountedPartialSum δ w σ N := by
    ext N; exact discountedPartialSum_consPath hδ.le w x σ N
  rw [hstep]
  induction hw0 : w (x, σ 0) using EReal.rec with
  | bot =>
    simp only [EReal.bot_add]
    exact Filter.limsup_const (⊥ : EReal)
  | coe r =>
    change Filter.limsup (fun N ↦ erealAffineOrderIso r hδ (discountedPartialSum δ w σ N)) atTop =
      erealAffineOrderIso r hδ (discountedUtility δ w σ)
    rw [← (erealAffineOrderIso r hδ).limsup_apply]
    rfl
  | top => exact (hw hw0).elim

/-- One-step Bellman decomposition of `discountedUtility` along `tailPath π` whenever `0 < δ` and
`w (π 0, π 1) ≠ ⊤`. -/
theorem discountedUtility_tailPath {δ : ℝ} (hδ : 0 < δ) {w : X × X → EReal} {π : ℕ → X}
    (hw : w (π 0, π 1) ≠ ⊤) :
    discountedUtility δ w π =
      w (π 0, π 1) + ((δ : ℝ) : EReal) * discountedUtility δ w (tailPath π) := by
  conv_lhs => rw [← consPath_tailPath π]
  exact discountedUtility_consPath hδ (by simpa using hw)

/-- Monotonicity of `discountedUtility` in the reward function for `0 ≤ δ`. -/
theorem discountedUtility_mono {δ : ℝ} (hδ : 0 ≤ δ) {w₁ w₂ : X × X → EReal} {π : ℕ → X}
    (hle : ∀ t, w₁ (π t, π (t + 1)) ≤ w₂ (π t, π (t + 1))) :
    discountedUtility δ w₁ π ≤ discountedUtility δ w₂ π := by
  refine Filter.limsup_le_limsup (Eventually.of_forall fun N ↦ ?_)
  refine Finset.sum_le_sum fun t _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hle t) (EReal.coe_nonneg.2 (pow_nonneg hδ t))

/-- When the real discounted series is summable, `discountedUtility` equals the coerced `tsum`. -/
theorem discountedUtility_coe_eq_tsum {δ : ℝ} {w : X × X → ℝ} {π : ℕ → X}
    (hsum : Summable (fun t ↦ δ ^ t * w (π t, π (t + 1)))) :
    discountedUtility δ (fun p ↦ (w p : EReal)) π =
      ((∑' t, δ ^ t * w (π t, π (t + 1)) : ℝ) : EReal) := by
  refine discountedUtility_eq_of_tendsto ?_
  have htend : Tendsto (fun N ↦ ∑ t ∈ Finset.range N, δ ^ t * w (π t, π (t + 1)))
      atTop (𝓝 (∑' t, δ ^ t * w (π t, π (t + 1)))) :=
    hsum.hasSum.tendsto_sum_nat
  have hcoe : Tendsto (fun N ↦ ((∑ t ∈ Finset.range N, δ ^ t * w (π t, π (t + 1)) : ℝ) : EReal))
      atTop (𝓝 ((∑' t, δ ^ t * w (π t, π (t + 1)) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp htend
  refine hcoe.congr fun N ↦ ?_
  exact (discountedPartialSum_coe δ w π N).symm

/-- For `0 ≤ δ < 1` and uniformly bounded real rewards, `discountedUtility` equals the coerced
`tsum`. -/
theorem discountedUtility_coe_eq_tsum_of_bounded {δ M : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {w : X × X → ℝ} {π : ℕ → X} (hbdd : ∀ t, |w (π t, π (t + 1))| ≤ M) :
    discountedUtility δ (fun p ↦ (w p : EReal)) π =
      ((∑' t, δ ^ t * w (π t, π (t + 1)) : ℝ) : EReal) := by
  refine discountedUtility_coe_eq_tsum ?_
  have hgeom : Summable (fun t : ℕ ↦ M * δ ^ t) :=
    (hasSum_geometric_of_lt_one hδ₀ hδ₁).summable.mul_left M
  refine Summable.of_norm_bounded hgeom fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ₀ t), mul_comm (δ ^ t)]
  exact mul_le_mul_of_nonneg_right (hbdd t) (pow_nonneg hδ₀ t)

/-- For `0 ≤ δ < 1` and uniformly bounded real rewards `|w| ≤ M`, `discountedUtility` is finite and
bounded in absolute value by `M / (1 - δ)`. -/
theorem abs_toReal_discountedUtility_le_of_bounded {δ M : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {w : X × X → ℝ} {π : ℕ → X} (hbdd : ∀ t, |w (π t, π (t + 1))| ≤ M) :
    |(discountedUtility δ (fun p ↦ (w p : EReal)) π).toReal| ≤ M / (1 - δ) := by
  have hgeom : Summable (fun t : ℕ ↦ M * δ ^ t) :=
    (hasSum_geometric_of_lt_one hδ₀ hδ₁).summable.mul_left M
  have hsum : Summable (fun t ↦ δ ^ t * w (π t, π (t + 1))) := by
    refine Summable.of_norm_bounded hgeom fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ₀ t), mul_comm (δ ^ t)]
    exact mul_le_mul_of_nonneg_right (hbdd t) (pow_nonneg hδ₀ t)
  rw [discountedUtility_coe_eq_tsum hsum, EReal.toReal_coe, abs_le]
  have hsum_bound : ∑' t, δ ^ t * w (π t, π (t + 1)) ≤ M / (1 - δ) := by
    calc ∑' t, δ ^ t * w (π t, π (t + 1))
        ≤ ∑' t, M * δ ^ t := hsum.tsum_le_tsum (fun t ↦ by
            rw [mul_comm (δ ^ t)]
            exact mul_le_mul_of_nonneg_right (abs_le.1 (hbdd t)).2 (pow_nonneg hδ₀ t)) hgeom
      _ = M / (1 - δ) := by
          rw [tsum_mul_left, (hasSum_geometric_of_lt_one hδ₀ hδ₁).tsum_eq, ← div_eq_mul_inv]
  have hsum_neg : -(M / (1 - δ)) ≤ ∑' t, δ ^ t * w (π t, π (t + 1)) := by
    calc -(M / (1 - δ))
        = ∑' t, -(M * δ ^ t) := by
          rw [tsum_neg, tsum_mul_left, (hasSum_geometric_of_lt_one hδ₀ hδ₁).tsum_eq,
            ← div_eq_mul_inv]
      _ ≤ ∑' t, δ ^ t * w (π t, π (t + 1)) := hgeom.neg.tsum_le_tsum (fun t ↦ by
            rw [mul_comm (δ ^ t), ← neg_mul]
            exact mul_le_mul_of_nonneg_right (abs_le.1 (hbdd t)).1 (pow_nonneg hδ₀ t)) hsum
  exact ⟨hsum_neg, hsum_bound⟩

private noncomputable def shiftedPartialSum (δ M : ℝ) (w : X × X → EReal) (π : ℕ → X)
    (N : ℕ) : EReal :=
  ∑ t ∈ Finset.range N, ((δ ^ t : ℝ) : EReal) * (w (π t, π (t + 1)) - (M : EReal))

private lemma discountedPartialSum_eq_shifted_add {δ : ℝ} (hδ : 0 ≤ δ) (M : ℝ)
    (w : X × X → EReal) (π : ℕ → X) (N : ℕ) :
    discountedPartialSum δ w π N =
      shiftedPartialSum δ M w π N + ((∑ t ∈ Finset.range N, δ ^ t * M : ℝ) : EReal) := by
  induction N with
  | zero => simp [shiftedPartialSum]
  | succ n ih =>
    rw [discountedPartialSum_succ, ih, Finset.sum_range_succ, EReal.coe_add]
    dsimp [shiftedPartialSum]
    rw [Finset.sum_range_succ]
    have hsplit : stepReward δ w π n =
        ((δ ^ n : ℝ) : EReal) * (w (π n, π (n + 1)) - (M : EReal)) +
          ((δ ^ n : ℝ) : EReal) * (M : EReal) := by
      have hterm : stepReward δ w π n =
          ((δ ^ n : ℝ) : EReal) * ((w (π n, π (n + 1)) - (M : EReal)) + (M : EReal)) := by
        rw [EReal.sub_add_cancel]; rfl
      rw [hterm, EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.2 (pow_nonneg hδ n)) (EReal.coe_ne_top _)]
    rw [hsplit, add_add_add_comm]

private lemma shiftedPartialSum_antitone {δ : ℝ} (hδ : 0 ≤ δ) (M : ℝ) {w : X × X → EReal}
    {π : ℕ → X} (hwM : ∀ t, w (π t, π (t + 1)) ≤ (M : EReal)) :
    Antitone (shiftedPartialSum δ M w π) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [shiftedPartialSum, Finset.sum_range_succ, ← shiftedPartialSum]
  have hnonpos : ((δ ^ n : ℝ) : EReal) * (w (π n, π (n + 1)) - (M : EReal)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (pow_nonneg hδ n))
      (EReal.sub_nonpos.2 (hwM n))
  exact (add_le_add_right hnonpos _).trans_eq (add_zero _)

private lemma tendsto_shiftedPartialSum_add {δ M : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {w : X × X → EReal} {π : ℕ → X} (hwM : ∀ t, w (π t, π (t + 1)) ≤ (M : EReal)) :
    Tendsto (discountedPartialSum δ w π) atTop
      (𝓝 ((⨅ N, shiftedPartialSum δ M w π N) + ((M / (1 - δ) : ℝ) : EReal))) := by
  have hanti : Tendsto (shiftedPartialSum δ M w π) atTop
      (𝓝 (⨅ N, shiftedPartialSum δ M w π N)) :=
    tendsto_atTop_iInf (shiftedPartialSum_antitone hδ₀ M hwM)
  have hgeom : Tendsto (fun N ↦ ∑ t ∈ Finset.range N, δ ^ t * M) atTop (𝓝 (M / (1 - δ))) := by
    have hsum := ((hasSum_geometric_of_lt_one hδ₀ hδ₁).mul_right M).tendsto_sum_nat
    simpa [div_eq_inv_mul] using hsum
  have hgeomE : Tendsto (fun N ↦ ((∑ t ∈ Finset.range N, δ ^ t * M : ℝ) : EReal)) atTop
      (𝓝 ((M / (1 - δ) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hgeom
  have hadd := (EReal.continuousAt_add (.inr (EReal.coe_ne_bot (M / (1 - δ))))
    (.inr (EReal.coe_ne_top (M / (1 - δ))))).tendsto.comp (hanti.prodMk_nhds hgeomE)
  refine hadd.congr fun N ↦ ?_
  exact (discountedPartialSum_eq_shifted_add hδ₀ M w π N).symm

/-- Whenever `0 ≤ δ < 1` and single-period rewards along `π` are bounded above by `M : ℝ`, the
discounted partial sums converge in `EReal` to `discountedUtility δ w π`. -/
theorem tendsto_discountedPartialSum_of_le_const {δ M : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {w : X × X → EReal} {π : ℕ → X} (hwM : ∀ t, w (π t, π (t + 1)) ≤ (M : EReal)) :
    Tendsto (discountedPartialSum δ w π) atTop (𝓝 (discountedUtility δ w π)) := by
  have htend := tendsto_shiftedPartialSum_add hδ₀ hδ₁ hwM
  rwa [discountedUtility_eq_of_tendsto htend]

/-- Upper bound `discountedUtility δ w π ≤ (M / (1 - δ) : EReal)` when `0 ≤ δ < 1` and every
single-period reward along `π` is at most `M`. -/
theorem discountedUtility_le_of_le_const {δ M : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {w : X × X → EReal} {π : ℕ → X} (hwM : ∀ t, w (π t, π (t + 1)) ≤ (M : EReal)) :
    discountedUtility δ w π ≤ ((M / (1 - δ) : ℝ) : EReal) := by
  have htend := tendsto_shiftedPartialSum_add hδ₀ hδ₁ hwM
  rw [discountedUtility_eq_of_tendsto htend]
  have hinf : ⨅ N, shiftedPartialSum δ M w π N ≤ 0 := by
    refine (iInf_le (shiftedPartialSum δ M w π) 0).trans_eq ?_
    simp [shiftedPartialSum]
  exact (add_le_add_left hinf _).trans_eq (zero_add _)

/-- Finite-horizon plus discounted geometric tail bound for rewards bounded above by `M`. -/
theorem discountedUtility_le_discountedPartialSum_add_tail {δ M : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {w : X × X → EReal} {π : ℕ → X} (hwM : ∀ t, w (π t, π (t + 1)) ≤ (M : EReal)) (N : ℕ) :
    discountedUtility δ w π ≤
      discountedPartialSum δ w π N + ((δ ^ N * M / (1 - δ) : ℝ) : EReal) := by
  have htend := tendsto_shiftedPartialSum_add hδ₀ hδ₁ hwM
  rw [discountedUtility_eq_of_tendsto htend]
  have hinf : ⨅ k, shiftedPartialSum δ M w π k ≤ shiftedPartialSum δ M w π N := iInf_le _ N
  have htail : M / (1 - δ) = (∑ t ∈ Finset.range N, δ ^ t * M) + δ ^ N * M / (1 - δ) := by
    rw [← Finset.sum_mul, geom_sum_eq hδ₁.ne N]
    have h1 : 1 - δ ≠ 0 := sub_ne_zero.2 hδ₁.ne'
    have h2 : δ - 1 ≠ 0 := sub_ne_zero.2 hδ₁.ne
    field_simp [h1, h2]
    ring
  calc (⨅ k, shiftedPartialSum δ M w π k) + ((M / (1 - δ) : ℝ) : EReal)
      ≤ shiftedPartialSum δ M w π N + ((M / (1 - δ) : ℝ) : EReal) := add_le_add_left hinf _
    _ = shiftedPartialSum δ M w π N +
          (((∑ t ∈ Finset.range N, δ ^ t * M : ℝ) : EReal) +
            ((δ ^ N * M / (1 - δ) : ℝ) : EReal)) := by rw [htail, EReal.coe_add]
    _ = (shiftedPartialSum δ M w π N + ((∑ t ∈ Finset.range N, δ ^ t * M : ℝ) : EReal)) +
          ((δ ^ N * M / (1 - δ) : ℝ) : EReal) := (add_assoc _ _ _).symm
    _ = discountedPartialSum δ w π N + ((δ ^ N * M / (1 - δ) : ℝ) : EReal) := by
        rw [discountedPartialSum_eq_shifted_add hδ₀ M w π N]

/-- Lower bound `(m / (1 - δ) : EReal) ≤ discountedUtility δ w π` when `0 ≤ δ < 1` and every
single-period reward along `π` is at least `m`. -/
theorem le_discountedUtility_of_ge_const {δ m : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {w : X × X → EReal} {π : ℕ → X} (hwm : ∀ t, (m : EReal) ≤ w (π t, π (t + 1))) :
    ((m / (1 - δ) : ℝ) : EReal) ≤ discountedUtility δ w π := by
  have hgeom : Tendsto (fun N ↦ ∑ t ∈ Finset.range N, δ ^ t * m) atTop (𝓝 (m / (1 - δ))) := by
    have hsum := ((hasSum_geometric_of_lt_one hδ₀ hδ₁).mul_right m).tendsto_sum_nat
    simpa [div_eq_inv_mul] using hsum
  have hgeomE : Tendsto (fun N ↦ ((∑ t ∈ Finset.range N, δ ^ t * m : ℝ) : EReal)) atTop
      (𝓝 ((m / (1 - δ) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hgeom
  rw [← hgeomE.limsup_eq, discountedUtility_def]
  refine Filter.limsup_le_limsup (Eventually.of_forall fun N ↦ ?_)
  rw [← discountedPartialSum_coe δ (fun _ ↦ m) π N]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hwm t) (EReal.coe_nonneg.2 (pow_nonneg hδ₀ t))

end DiscountedUtility

/-! ### Bellman equation, value function, policy correspondence, and optimality -/

section BellmanCore

variable {X : Type*}

/-- One-step Bellman objective `(x, y) ↦ w (x, y) + (δ : EReal) * V y`. -/
def bellmanObj (δ : ℝ) (w : X × X → EReal) (V : X → EReal) : X × X → EReal :=
  fun p ↦ w p + ((δ : ℝ) : EReal) * V p.2

/-- Definitional unfolding of `DynamicProgramming.bellmanObj`. -/
theorem bellmanObj_def (δ : ℝ) (w : X × X → EReal) (V : X → EReal) :
    bellmanObj δ w V = fun p ↦ w p + ((δ : ℝ) : EReal) * V p.2 := rfl

@[simp, grind =]
theorem bellmanObj_apply (δ : ℝ) (w : X × X → EReal) (V : X → EReal) (p : X × X) :
    bellmanObj δ w V p = w p + ((δ : ℝ) : EReal) * V p.2 := rfl

/-- Right-hand side `x ↦ ⨆ y ∈ Γ x, (w (x, y) + (δ : EReal) * V y)` of the Bellman equation,
expressed via `erealCorrespondenceValue`. -/
def bellmanRHS (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (V : X → EReal) (x : X) : EReal :=
  erealCorrespondenceValue Γ (bellmanObj δ w V) x

/-- Definitional unfolding of `DynamicProgramming.bellmanRHS`. -/
theorem bellmanRHS_def (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (V : X → EReal) (x : X) :
    bellmanRHS Γ δ w V x = erealCorrespondenceValue Γ (bellmanObj δ w V) x := rfl

@[simp, grind =]
theorem bellmanRHS_eq_iSup (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (V : X → EReal)
    (x : X) :
    bellmanRHS Γ δ w V x = ⨆ y ∈ Γ x, (w (x, y) + ((δ : ℝ) : EReal) * V y) := by
  rw [bellmanRHS_def, erealCorrespondenceValue_apply]
  rfl

/-- Predicate stating that `V : X → EReal` solves the attained Bellman maximum equation on `S`:
for every `x ∈ S`, some `y ∈ Γ x` attains `V x = w (x, y) + (δ : EReal) * V y` and dominates
all `z ∈ Γ x`. -/
def SolvesBellmanOn (S : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal)
    (V : X → EReal) : Prop :=
  ∀ x ∈ S, ∃ y ∈ Γ x, V x = bellmanObj δ w V (x, y) ∧ ∀ z ∈ Γ x, bellmanObj δ w V (x, z) ≤ V x

/-- Definitional unfolding of `DynamicProgramming.SolvesBellmanOn`. -/
theorem solvesBellmanOn_def (S : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal)
    (V : X → EReal) :
    SolvesBellmanOn S Γ δ w V ↔
      ∀ x ∈ S, ∃ y ∈ Γ x,
        V x = bellmanObj δ w V (x, y) ∧ ∀ z ∈ Γ x, bellmanObj δ w V (x, z) ≤ V x := Iff.rfl

@[simp, grind =]
theorem solvesBellmanOn_iff {S : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal}
    {V : X → EReal} :
    SolvesBellmanOn S Γ δ w V ↔
      ∀ x ∈ S, ∃ y ∈ Γ x,
        V x = bellmanObj δ w V (x, y) ∧ ∀ z ∈ Γ x, bellmanObj δ w V (x, z) ≤ V x := Iff.rfl

/-- Maximizer correspondence `x ↦ argmax_{y ∈ Γ x} (w (x, y) + (δ : EReal) * V y)` for any
candidate function `V : X → EReal`. -/
def bellmanArgmax (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (V : X → EReal) (x : X) :
    Set X :=
  erealCorrespondenceArgmax Γ (bellmanObj δ w V) x

/-- Definitional unfolding of `DynamicProgramming.bellmanArgmax`. -/
theorem bellmanArgmax_def (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (V : X → EReal)
    (x : X) :
    bellmanArgmax Γ δ w V x = erealCorrespondenceArgmax Γ (bellmanObj δ w V) x := rfl

@[simp, grind =]
theorem mem_bellmanArgmax_iff {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal} {V : X → EReal}
    {x y : X} :
    y ∈ bellmanArgmax Γ δ w V x ↔
      y ∈ Γ x ∧ ∀ z ∈ Γ x, bellmanObj δ w V (x, z) ≤ bellmanObj δ w V (x, y) := by
  rw [bellmanArgmax_def, mem_erealCorrespondenceArgmax_iff]

/-- Every element of `bellmanArgmax Γ δ w V x` lies in `Γ x`. -/
theorem bellmanArgmax_subset (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (V : X → EReal)
    (x : X) :
    bellmanArgmax Γ δ w V x ⊆ Γ x :=
  erealCorrespondenceArgmax_subset Γ (bellmanObj δ w V) x

/-- `SolvesBellmanOn S Γ δ w V` is equivalent to `V x = bellmanRHS Γ δ w V x` together with
nonemptiness of `bellmanArgmax Γ δ w V x` for every `x ∈ S`. -/
theorem solvesBellmanOn_iff_eq_bellmanRHS_and_nonempty {S : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {V : X → EReal} :
    SolvesBellmanOn S Γ δ w V ↔
      ∀ x ∈ S, V x = bellmanRHS Γ δ w V x ∧ (bellmanArgmax Γ δ w V x).Nonempty := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨y, hyΓ, hVx, hmax⟩ := h x hx
    have hyArg : y ∈ bellmanArgmax Γ δ w V x :=
      mem_bellmanArgmax_iff.2 ⟨hyΓ, fun z hz ↦ (hmax z hz).trans_eq hVx⟩
    refine ⟨?_, y, hyArg⟩
    rw [bellmanRHS_def, erealCorrespondenceValue_eq_of_mem_erealCorrespondenceArgmax hyArg, ← hVx]
  · obtain ⟨hVx, y, hyArg⟩ := h x hx
    rw [mem_bellmanArgmax_iff] at hyArg
    refine ⟨y, hyArg.1, ?_, fun z hz ↦ ?_⟩
    · rw [hVx, bellmanRHS_def,
        erealCorrespondenceValue_eq_of_mem_erealCorrespondenceArgmax
          (mem_bellmanArgmax_iff.1 hyArg)]
    · rw [hVx, bellmanRHS_def]
      exact le_erealCorrespondenceValue hz

end BellmanCore

section ValueAndPolicy

variable {X : Type*} [TopologicalSpace X]

/-- Infinite-horizon value function `V̄(x) = ⨆ π ∈ feasiblePaths W Γ x, discountedUtility δ w π`
taking values in `EReal`. -/
def valueFunction (W : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (x : X) : EReal :=
  ⨆ π ∈ feasiblePaths W Γ x, discountedUtility δ w π

/-- Definitional unfolding of `DynamicProgramming.valueFunction`. -/
theorem valueFunction_def (W : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (x : X) :
    valueFunction W Γ δ w x = ⨆ π ∈ feasiblePaths W Γ x, discountedUtility δ w π := rfl

/-- Every feasible path `π ∈ feasiblePaths W Γ x` satisfies
`discountedUtility δ w π ≤ valueFunction W Γ δ w x`. -/
theorem discountedUtility_le_valueFunction {W : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {x : X} {π : ℕ → X} (hπ : π ∈ feasiblePaths W Γ x) :
    discountedUtility δ w π ≤ valueFunction W Γ δ w x :=
  le_biSup (f := discountedUtility δ w) hπ

/-- Real-valued projection `x ↦ (valueFunction W Γ δ w x).toReal` of the value function. -/
def valueFunctionReal (W : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (x : X) : ℝ :=
  (valueFunction W Γ δ w x).toReal

/-- Definitional unfolding of `DynamicProgramming.valueFunctionReal`. -/
theorem valueFunctionReal_def (W : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal)
    (x : X) :
    valueFunctionReal W Γ δ w x = (valueFunction W Γ δ w x).toReal := rfl

/-- When `valueFunction W Γ δ w x` is finite (`≠ ⊥` and `≠ ⊤`), coercing `valueFunctionReal`
recovers `valueFunction`. -/
theorem coe_valueFunctionReal_eq {W : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal}
    {x : X} (hbot : valueFunction W Γ δ w x ≠ ⊥) (htop : valueFunction W Γ δ w x ≠ ⊤) :
    (valueFunctionReal W Γ δ w x : EReal) = valueFunction W Γ δ w x :=
  EReal.coe_toReal htop hbot

/-- Optimal policy correspondence `G(x) = argmax_{y ∈ Γ x} (w (x, y) + δ V̄(y))`. -/
def policyCorr (W : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (x : X) : Set X :=
  erealCorrespondenceArgmax Γ (bellmanObj δ w (valueFunction W Γ δ w)) x

/-- Definitional unfolding of `DynamicProgramming.policyCorr`. -/
theorem policyCorr_def (W : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (x : X) :
    policyCorr W Γ δ w x =
      erealCorrespondenceArgmax Γ (bellmanObj δ w (valueFunction W Γ δ w)) x := rfl

/-- Relating `policyCorr` to `bellmanArgmax` applied to `valueFunction`. -/
theorem policyCorr_eq_bellmanArgmax (W : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal)
    (x : X) :
    policyCorr W Γ δ w x = bellmanArgmax Γ δ w (valueFunction W Γ δ w) x := rfl

@[simp, grind =]
theorem mem_policyCorr_iff {W : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal}
    {x y : X} :
    y ∈ policyCorr W Γ δ w x ↔
      y ∈ Γ x ∧
        ∀ z ∈ Γ x,
          w (x, z) + ((δ : ℝ) : EReal) * valueFunction W Γ δ w z ≤
            w (x, y) + ((δ : ℝ) : EReal) * valueFunction W Γ δ w y := by
  rw [policyCorr_def, mem_erealCorrespondenceArgmax_iff]
  rfl

/-- Every optimal policy choice `y ∈ policyCorr W Γ δ w x` lies in `Γ x`. -/
theorem policyCorr_subset (W : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (x : X) :
    policyCorr W Γ δ w x ⊆ Γ x :=
  erealCorrespondenceArgmax_subset Γ (bellmanObj δ w (valueFunction W Γ δ w)) x

/-- Predicate stating that `π` is a feasible trajectory starting at `x` attaining
`valueFunction W Γ δ w x`. -/
def IsOptimalPath (W : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (x : X)
    (π : ℕ → X) : Prop :=
  π ∈ feasiblePaths W Γ x ∧ discountedUtility δ w π = valueFunction W Γ δ w x

/-- Definitional unfolding of `DynamicProgramming.IsOptimalPath`. -/
theorem isOptimalPath_def (W : Set X) (Γ : X → Set X) (δ : ℝ) (w : X × X → EReal) (x : X)
    (π : ℕ → X) :
    IsOptimalPath W Γ δ w x π ↔
      π ∈ feasiblePaths W Γ x ∧ discountedUtility δ w π = valueFunction W Γ δ w x := Iff.rfl

@[simp, grind =]
theorem isOptimalPath_iff {W : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal} {x : X}
    {π : ℕ → X} :
    IsOptimalPath W Γ δ w x π ↔
      π ∈ feasiblePaths W Γ x ∧ discountedUtility δ w π = valueFunction W Γ δ w x := Iff.rfl

/-- Bellman lower inequality: for `0 < δ`, `x ∈ closure W`, `y ∈ Γ x`, and `w (x, y) ≠ ⊤`,
`w (x, y) + δ V̄(y) ≤ V̄(x)`. -/
theorem le_valueFunction_bellman {W : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal}
    {x y : X} (hδ : 0 < δ) (hx : x ∈ closure W) (hy : y ∈ Γ x) (hw : w (x, y) ≠ ⊤) :
    bellmanObj δ w (valueFunction W Γ δ w) (x, y) ≤ valueFunction W Γ δ w x := by
  rw [bellmanObj_apply]
  induction hxy : w (x, y) using EReal.rec with
  | bot => simp
  | coe r =>
    rw [valueFunction_def]
    change erealAffineOrderIso r hδ (⨆ σ ∈ feasiblePaths W Γ y, discountedUtility δ w σ) ≤
      valueFunction W Γ δ w x
    rw [(erealAffineOrderIso r hδ).map_iSup]
    refine iSup_le fun σ ↦ ?_
    rw [(erealAffineOrderIso r hδ).map_iSup]
    refine iSup_le fun hσ ↦ ?_
    have hσ0 : σ 0 = y := hσ.1
    have hcons_eq : erealAffineOrderIso r hδ (discountedUtility δ w σ) =
        discountedUtility δ w (consPath x σ) := by
      rw [discountedUtility_consPath hδ (by rwa [hσ0])]
      simp [hσ0, hxy]
    rw [hcons_eq]
    exact discountedUtility_le_valueFunction (consPath_mem_feasiblePaths hx hy hσ)
  | top => exact (hw hxy).elim

/-- **Bellman optimality equation for the value function**: for `0 < δ`, `x ∈ closure W`, and
`∀ y ∈ Γ x, w (x, y) ≠ ⊤`, `valueFunction W Γ δ w x = bellmanRHS Γ δ w (valueFunction W Γ δ w) x`.
-/
theorem valueFunction_eq_bellmanRHS {W : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal}
    {x : X} (hδ : 0 < δ) (hx : x ∈ closure W) (hw : ∀ y ∈ Γ x, w (x, y) ≠ ⊤) :
    valueFunction W Γ δ w x = bellmanRHS Γ δ w (valueFunction W Γ δ w) x := by
  refine le_antisymm ?_ ?_
  · rw [valueFunction_def, bellmanRHS_def]
    refine iSup₂_le fun π hπ ↦ ?_
    rcases tailPath_mem_feasiblePaths hπ with ⟨hπ1, htail⟩
    have hcons : π = consPath x (tailPath π) := by
      rw [← hπ.1]; exact (consPath_tailPath π).symm
    have hut : discountedUtility δ w π =
        w (x, π 1) + ((δ : ℝ) : EReal) * discountedUtility δ w (tailPath π) := by
      conv_lhs => rw [hcons]
      exact discountedUtility_consPath hδ (by simpa using hw (π 1) hπ1)
    rw [hut]
    have hle : w (x, π 1) + ((δ : ℝ) : EReal) * discountedUtility δ w (tailPath π) ≤
        bellmanObj δ w (valueFunction W Γ δ w) (x, π 1) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (discountedUtility_le_valueFunction htail)
        (EReal.coe_nonneg.2 hδ.le)) _
    exact hle.trans (le_erealCorrespondenceValue hπ1)
  · rw [bellmanRHS_def, erealCorrespondenceValue_apply]
    exact iSup₂_le fun y hy ↦ le_valueFunction_bellman hδ hx hy (hw y hy)

/-- Characterization of `policyCorr`: when `0 < δ`, `x ∈ closure W`, and `∀ z ∈ Γ x, w (x, z) ≠ ⊤`,
`y ∈ policyCorr W Γ δ w x` iff `y ∈ Γ x` and `V̄(x) = w (x, y) + (δ : EReal) * V̄(y)`. -/
theorem mem_policyCorr_iff_eq_bellmanObj {W : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {x y : X} (hδ : 0 < δ) (hx : x ∈ closure W)
    (hw : ∀ z ∈ Γ x, w (x, z) ≠ ⊤) :
    y ∈ policyCorr W Γ δ w x ↔
      y ∈ Γ x ∧
        valueFunction W Γ δ w x = w (x, y) + ((δ : ℝ) : EReal) * valueFunction W Γ δ w y := by
  rw [policyCorr_def, mem_erealCorrespondenceArgmax_iff_eq_erealCorrespondenceValue,
    ← bellmanRHS_def, ← valueFunction_eq_bellmanRHS hδ hx hw, bellmanObj_apply, eq_comm]

/-- Attainment of the policy correspondence on `S ⊆ closure W` implies `SolvesBellmanOn S` for
`valueFunction`. -/
theorem valueFunction_solvesBellmanOn_of_nonempty_policyCorr {W S : Set X} {Γ : X → Set X}
    {δ : ℝ} {w : X × X → EReal} (hδ : 0 < δ) (hS : S ⊆ closure W)
    (hw : ∀ x ∈ S, ∀ y ∈ Γ x, w (x, y) ≠ ⊤)
    (hne : ∀ x ∈ S, (policyCorr W Γ δ w x).Nonempty) :
    SolvesBellmanOn S Γ δ w (valueFunction W Γ δ w) := by
  rw [solvesBellmanOn_iff_eq_bellmanRHS_and_nonempty]
  intro x hx
  exact ⟨valueFunction_eq_bellmanRHS hδ (hS hx) (hw x hx), hne x hx⟩

/-- Automatic finiteness of the optimal single-period reward and continuation value along any
optimal policy choice `y ∈ policyCorr W Γ δ w x` when `V̄(x)` is finite. -/
theorem reward_ne_bot_and_valueFunction_ne_of_mem_policyCorr {W : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {x y : X} (hδ : 0 < δ) (hx : x ∈ closure W)
    (hw : ∀ z ∈ Γ x, w (x, z) ≠ ⊤)
    (hx_bot : valueFunction W Γ δ w x ≠ ⊥) (hx_top : valueFunction W Γ δ w x ≠ ⊤)
    (hy : y ∈ policyCorr W Γ δ w x) :
    w (x, y) ≠ ⊥ ∧ w (x, y) ≠ ⊤ ∧
      valueFunction W Γ δ w y ≠ ⊥ ∧ valueFunction W Γ δ w y ≠ ⊤ := by
  obtain ⟨hyΓ, hbell⟩ := (mem_policyCorr_iff_eq_bellmanObj hδ hx hw).1 hy
  have hw_top : w (x, y) ≠ ⊤ := hw y hyΓ
  have hw_bot : w (x, y) ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.bot_add] at hbell
    exact hx_bot hbell
  have hy_bot : valueFunction W Γ δ w y ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.mul_bot_of_pos (EReal.coe_pos.2 hδ), EReal.add_bot] at hbell
    exact hx_bot hbell
  have hy_top : valueFunction W Γ δ w y ≠ ⊤ := by
    intro htop
    rw [htop, EReal.mul_top_of_pos (EReal.coe_pos.2 hδ), EReal.add_top_of_ne_bot hw_bot] at hbell
    exact hx_top hbell
  exact ⟨hw_bot, hw_top, hy_bot, hy_top⟩

/-- Real-valued Bellman equality at an optimal policy choice `y ∈ policyCorr W Γ δ w x` when
`valueFunction W Γ δ w x` is finite. -/
theorem valueFunctionReal_eq_add_of_mem_policyCorr {W : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {x y : X} (hδ : 0 < δ) (hx : x ∈ closure W)
    (hw : ∀ z ∈ Γ x, w (x, z) ≠ ⊤)
    (hx_bot : valueFunction W Γ δ w x ≠ ⊥) (hx_top : valueFunction W Γ δ w x ≠ ⊤)
    (hy : y ∈ policyCorr W Γ δ w x) :
    valueFunctionReal W Γ δ w x = (w (x, y)).toReal + δ * valueFunctionReal W Γ δ w y := by
  obtain ⟨hw_bot, hw_top, hy_bot, hy_top⟩ :=
    reward_ne_bot_and_valueFunction_ne_of_mem_policyCorr hδ hx hw hx_bot hx_top hy
  obtain ⟨_, hbell⟩ := (mem_policyCorr_iff_eq_bellmanObj hδ hx hw).1 hy
  rw [valueFunctionReal_def, hbell, EReal.toReal_add hw_top hw_bot
    (EReal.mul_ne_top _ _ |>.2 ⟨.inl (EReal.coe_ne_bot _), .inr hy_bot,
      .inl (EReal.coe_ne_top _), .inr hy_top⟩)
    (EReal.mul_ne_bot _ _ |>.2 ⟨.inl (EReal.coe_ne_bot _), .inr hy_bot,
      .inl (EReal.coe_ne_top _), .inr hy_top⟩),
    EReal.toReal_mul, EReal.toReal_coe]
  rfl

/-- Real-valued Bellman inequality `(w (x', y)).toReal + δ * V̄(y).toReal ≤ V̄(x').toReal` for
any feasible `y ∈ Γ x'`. -/
theorem valueFunctionReal_ge_add_of_mem {W : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal}
    {x' y : X} (hδ : 0 < δ) (hx' : x' ∈ closure W) (hy : y ∈ Γ x')
    (hw_bot : w (x', y) ≠ ⊥) (hw_top : w (x', y) ≠ ⊤)
    (hy_bot : valueFunction W Γ δ w y ≠ ⊥) (hy_top : valueFunction W Γ δ w y ≠ ⊤)
    (hx'_bot : valueFunction W Γ δ w x' ≠ ⊥) (hx'_top : valueFunction W Γ δ w x' ≠ ⊤) :
    (w (x', y)).toReal + δ * valueFunctionReal W Γ δ w y ≤ valueFunctionReal W Γ δ w x' := by
  have hle := le_valueFunction_bellman hδ hx' hy hw_top
  rw [bellmanObj_apply, ← EReal.coe_toReal hw_top hw_bot,
    ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_toReal hx'_top hx'_bot,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Fundamental envelope difference inequality: if `y ∈ policyCorr W Γ δ w x ∩ Γ x'` and `V̄(x)`,
`V̄(x')`, and `w (x', y)` are finite, then
`valueFunctionReal W Γ δ w x - valueFunctionReal W Γ δ w x' ≤
  (w (x, y)).toReal - (w (x', y)).toReal`. -/
theorem valueFunctionReal_sub_le_sub {W : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal}
    {x x' y : X} (hδ : 0 < δ) (hx : x ∈ closure W) (hx' : x' ∈ closure W)
    (hw : ∀ z ∈ Γ x, w (x, z) ≠ ⊤)
    (hy_pol : y ∈ policyCorr W Γ δ w x) (hy_Γ : y ∈ Γ x')
    (hx_bot : valueFunction W Γ δ w x ≠ ⊥) (hx_top : valueFunction W Γ δ w x ≠ ⊤)
    (hx'_bot : valueFunction W Γ δ w x' ≠ ⊥) (hx'_top : valueFunction W Γ δ w x' ≠ ⊤)
    (hw'_bot : w (x', y) ≠ ⊥) (hw'_top : w (x', y) ≠ ⊤) :
    valueFunctionReal W Γ δ w x - valueFunctionReal W Γ δ w x' ≤
      (w (x, y)).toReal - (w (x', y)).toReal := by
  obtain ⟨_, _, hy_bot, hy_top⟩ :=
    reward_ne_bot_and_valueFunction_ne_of_mem_policyCorr hδ hx hw hx_bot hx_top hy_pol
  have heq := valueFunctionReal_eq_add_of_mem_policyCorr hδ hx hw hx_bot hx_top hy_pol
  have hge := valueFunctionReal_ge_add_of_mem hδ hx' hy_Γ hw'_bot hw'_top hy_bot hy_top
    hx'_bot hx'_top
  linarith

/-- Lower bound `(m / (1 - δ) : EReal) ≤ valueFunction W Γ δ w x` when
`(feasiblePaths W Γ x).Nonempty`, `0 ≤ δ < 1`, and `w ≥ m` on
`correspondenceGraph (closure W) Γ`. -/
theorem le_valueFunction_of_ge_const {W : Set X} {Γ : X → Set X} {δ m : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) {w : X × X → EReal} {x : X} (hne : (feasiblePaths W Γ x).Nonempty)
    (hwm : ∀ p ∈ correspondenceGraph (closure W) Γ, (m : EReal) ≤ w p) :
    ((m / (1 - δ) : ℝ) : EReal) ≤ valueFunction W Γ δ w x := by
  obtain ⟨π, hπ⟩ := hne
  exact (le_discountedUtility_of_ge_const hδ₀ hδ₁ fun t ↦
    hwm _ (pair_mem_correspondenceGraph_of_mem_feasiblePaths hπ t)).trans
    (discountedUtility_le_valueFunction hπ)

/-- Upper bound `valueFunction W Γ δ w x ≤ (M / (1 - δ) : EReal)` when `0 ≤ δ < 1` and
`w ≤ M` on `correspondenceGraph (closure W) Γ`. -/
theorem valueFunction_le_of_le_const {W : Set X} {Γ : X → Set X} {δ M : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) {w : X × X → EReal} (x : X)
    (hwM : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≤ (M : EReal)) :
    valueFunction W Γ δ w x ≤ ((M / (1 - δ) : ℝ) : EReal) := by
  rw [valueFunction_def]
  exact iSup₂_le fun π hπ ↦ discountedUtility_le_of_le_const hδ₀ hδ₁ fun t ↦
    hwM _ (pair_mem_correspondenceGraph_of_mem_feasiblePaths hπ t)

/-- If `0 ≤ δ < 1`, `|w| ≤ M` on `correspondenceGraph (closure W) Γ`, and
`(feasiblePaths W Γ x).Nonempty`, then `valueFunction` is finite and bounded by `M / (1 - δ)`. -/
theorem valueFunction_ne_of_bounded {W : Set X} {Γ : X → Set X} {δ M : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) {w : X × X → ℝ} {x : X} (hne : (feasiblePaths W Γ x).Nonempty)
    (hbdd : ∀ p ∈ correspondenceGraph (closure W) Γ, |w p| ≤ M) :
    valueFunction W Γ δ (fun p ↦ (w p : EReal)) x ≠ ⊥ ∧
      valueFunction W Γ δ (fun p ↦ (w p : EReal)) x ≠ ⊤ ∧
      |valueFunctionReal W Γ δ (fun p ↦ (w p : EReal)) x| ≤ M / (1 - δ) := by
  have hlo : ((-M / (1 - δ) : ℝ) : EReal) ≤ valueFunction W Γ δ (fun p ↦ (w p : EReal)) x := by
    refine le_valueFunction_of_ge_const hδ₀ hδ₁ hne fun p hp ↦ ?_
    rw [EReal.coe_le_coe_iff]
    exact (abs_le.1 (hbdd p hp)).1
  have hhi : valueFunction W Γ δ (fun p ↦ (w p : EReal)) x ≤ ((M / (1 - δ) : ℝ) : EReal) := by
    refine valueFunction_le_of_le_const hδ₀ hδ₁ x fun p hp ↦ ?_
    rw [EReal.coe_le_coe_iff]
    exact (abs_le.1 (hbdd p hp)).2
  have hbot : valueFunction W Γ δ (fun p ↦ (w p : EReal)) x ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo
  have htop : valueFunction W Γ δ (fun p ↦ (w p : EReal)) x ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hhi
  refine ⟨hbot, htop, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [← EReal.coe_le_coe_iff, coe_valueFunctionReal_eq hbot htop]
    simpa [neg_div] using hlo
  · rw [← EReal.coe_le_coe_iff, coe_valueFunctionReal_eq hbot htop]
    exact hhi

private lemma tailPath_isOptimalPath_of_isOptimalPath {W : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {x : X} {π : ℕ → X} (hδ : 0 < δ)
    (hw : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hx_bot : valueFunction W Γ δ w x ≠ ⊥) (hx_top : valueFunction W Γ δ w x ≠ ⊤)
    (hopt : IsOptimalPath W Γ δ w x π) :
    π 1 ∈ policyCorr W Γ δ w x ∧ IsOptimalPath W Γ δ w (π 1) (tailPath π) ∧
      valueFunction W Γ δ w (π 1) ≠ ⊥ ∧ valueFunction W Γ δ w (π 1) ≠ ⊤ := by
  have hx_cl : x ∈ closure W := hopt.1.1 ▸ hopt.1.2.1 0
  have hw_x : ∀ z ∈ Γ x, w (x, z) ≠ ⊤ := fun z hz ↦ hw (x, z) ⟨hx_cl, hz⟩
  rcases tailPath_mem_feasiblePaths hopt.1 with ⟨hyΓ, htail_feas⟩
  have hxy_top : w (x, π 1) ≠ ⊤ := hw_x (π 1) hyΓ
  have hut : valueFunction W Γ δ w x =
      w (x, π 1) + ((δ : ℝ) : EReal) * discountedUtility δ w (tailPath π) := by
    rw [← hopt.2]
    have hcons : π = consPath x (tailPath π) := by
      rw [← hopt.1.1]; exact (consPath_tailPath π).symm
    conv_lhs => rw [hcons]
    exact discountedUtility_consPath hδ (by simpa using hxy_top)
  have hle1 : w (x, π 1) + ((δ : ℝ) : EReal) * discountedUtility δ w (tailPath π) ≤
      w (x, π 1) + ((δ : ℝ) : EReal) * valueFunction W Γ δ w (π 1) :=
    add_le_add_right
      (mul_le_mul_of_nonneg_left (discountedUtility_le_valueFunction htail_feas)
        (EReal.coe_nonneg.2 hδ.le))
      _
  have hle2 : w (x, π 1) + ((δ : ℝ) : EReal) * valueFunction W Γ δ w (π 1) ≤
      valueFunction W Γ δ w x :=
    le_valueFunction_bellman hδ hx_cl hyΓ hxy_top
  have hbell : valueFunction W Γ δ w x =
      w (x, π 1) + ((δ : ℝ) : EReal) * valueFunction W Γ δ w (π 1) :=
    le_antisymm (hut ▸ hle1) hle2
  have hpol : π 1 ∈ policyCorr W Γ δ w x :=
    (mem_policyCorr_iff_eq_bellmanObj hδ hx_cl hw_x).2 ⟨hyΓ, hbell⟩
  obtain ⟨hxy_bot, _, hy_bot, hy_top⟩ :=
    reward_ne_bot_and_valueFunction_ne_of_mem_policyCorr hδ hx_cl hw_x hx_bot hx_top hpol
  have hxy_eq : w (x, π 1) = ((w (x, π 1)).toReal : EReal) :=
    (EReal.coe_toReal hxy_top hxy_bot).symm
  have hΦeq : erealAffineOrderIso (w (x, π 1)).toReal hδ (discountedUtility δ w (tailPath π)) =
      erealAffineOrderIso (w (x, π 1)).toReal hδ (valueFunction W Γ δ w (π 1)) := by
    change ((w (x, π 1)).toReal : EReal) + ((δ : ℝ) : EReal) * discountedUtility δ w (tailPath π) =
      ((w (x, π 1)).toReal : EReal) + ((δ : ℝ) : EReal) * valueFunction W Γ δ w (π 1)
    rw [← hxy_eq, ← hut, ← hbell]
  exact ⟨hpol, ⟨htail_feas, (erealAffineOrderIso (w (x, π 1)).toReal hδ).injective hΦeq⟩,
    hy_bot, hy_top⟩

/-- **Principle of optimality (forward direction)**: every optimal trajectory `π` starting from a
state `x` with finite value `V̄(x)` satisfies `π (t + 1) ∈ policyCorr W Γ δ w (π t)` and remains
optimal along every tail `tailPath^[t] π`. -/
theorem forall_mem_policyCorr_of_isOptimalPath {W : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {x : X} {π : ℕ → X} (hδ : 0 < δ)
    (hw : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hx_bot : valueFunction W Γ δ w x ≠ ⊥) (hx_top : valueFunction W Γ δ w x ≠ ⊤)
    (hopt : IsOptimalPath W Γ δ w x π) (t : ℕ) :
    IsOptimalPath W Γ δ w (π t) (tailPath^[t] π) ∧
      π (t + 1) ∈ policyCorr W Γ δ w (π t) := by
  have hind : ∀ t : ℕ, IsOptimalPath W Γ δ w (π t) (tailPath^[t] π) ∧
      valueFunction W Γ δ w (π t) ≠ ⊥ ∧ valueFunction W Γ δ w (π t) ≠ ⊤ := by
    intro k
    induction k with
    | zero =>
      simpa [hopt.1.1] using And.intro hopt (And.intro hx_bot hx_top)
    | succ k ih =>
      obtain ⟨_, htail, hbot, htop⟩ :=
        tailPath_isOptimalPath_of_isOptimalPath hδ hw ih.2.1 ih.2.2 ih.1
      rw [← Function.iterate_succ_apply' tailPath k π] at htail
      have hk1 : (tailPath^[k] π) 1 = π (k + 1) := by
        rw [tailPath_iterate_apply, Nat.add_comm 1 k]
      rw [hk1] at htail hbot htop
      exact ⟨htail, hbot, htop⟩
  obtain ⟨htopt, htbot, httop⟩ := hind t
  obtain ⟨hpol, _⟩ := tailPath_isOptimalPath_of_isOptimalPath hδ hw htbot httop htopt
  have ht1 : (tailPath^[t] π) 1 = π (t + 1) := by
    rw [tailPath_iterate_apply, Nat.add_comm 1 t]
  rw [ht1] at hpol
  exact ⟨htopt, hpol⟩

private lemma valueFunction_eq_partialSum_add_tail_aux {W : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {x : X} {π : ℕ → X} (hδ : 0 < δ)
    (hw : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hπ : π ∈ feasiblePaths W Γ x)
    (hx_bot : valueFunction W Γ δ w x ≠ ⊥) (hx_top : valueFunction W Γ δ w x ≠ ⊤)
    (hpol : ∀ t, π (t + 1) ∈ policyCorr W Γ δ w (π t)) :
    (∀ t, valueFunction W Γ δ w (π t) ≠ ⊥ ∧ valueFunction W Γ δ w (π t) ≠ ⊤ ∧
        w (π t, π (t + 1)) ≠ ⊥ ∧ w (π t, π (t + 1)) ≠ ⊤) ∧
      ∀ N, valueFunction W Γ δ w x =
        discountedPartialSum δ w π N + ((δ ^ N : ℝ) : EReal) * valueFunction W Γ δ w (π N) := by
  have hfin_V : ∀ t, valueFunction W Γ δ w (π t) ≠ ⊥ ∧ valueFunction W Γ δ w (π t) ≠ ⊤ := by
    intro t
    induction t with
    | zero => simpa [hπ.1] using And.intro hx_bot hx_top
    | succ t ih =>
      have hw_t : ∀ z ∈ Γ (π t), w (π t, z) ≠ ⊤ :=
        fun z hz ↦ hw (π t, z) ⟨hπ.2.1 t, hz⟩
      obtain ⟨_, _, hbot, htop⟩ :=
        reward_ne_bot_and_valueFunction_ne_of_mem_policyCorr hδ (hπ.2.1 t) hw_t
          ih.1 ih.2 (hpol t)
      exact ⟨hbot, htop⟩
  have hfin_all : ∀ t, valueFunction W Γ δ w (π t) ≠ ⊥ ∧ valueFunction W Γ δ w (π t) ≠ ⊤ ∧
      w (π t, π (t + 1)) ≠ ⊥ ∧ w (π t, π (t + 1)) ≠ ⊤ := by
    intro t
    have hw_t : ∀ z ∈ Γ (π t), w (π t, z) ≠ ⊤ :=
      fun z hz ↦ hw (π t, z) ⟨hπ.2.1 t, hz⟩
    obtain ⟨hw_bot, hw_top, _, _⟩ :=
      reward_ne_bot_and_valueFunction_ne_of_mem_policyCorr hδ (hπ.2.1 t) hw_t
        (hfin_V t).1 (hfin_V t).2 (hpol t)
    exact ⟨(hfin_V t).1, (hfin_V t).2, hw_bot, hw_top⟩
  refine ⟨hfin_all, fun N ↦ ?_⟩
  induction N with
  | zero => simp [hπ.1]
  | succ n ih =>
    have hw_n : ∀ z ∈ Γ (π n), w (π n, z) ≠ ⊤ :=
      fun z hz ↦ hw (π n, z) ⟨hπ.2.1 n, hz⟩
    obtain ⟨_, hbell⟩ := (mem_policyCorr_iff_eq_bellmanObj hδ (hπ.2.1 n) hw_n).1 (hpol n)
    rw [ih, hbell, EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.2 (pow_nonneg hδ.le n)) (EReal.coe_ne_top _),
      ← mul_assoc, ← EReal.coe_mul, ← pow_succ, discountedPartialSum_succ, stepReward_def,
      add_assoc]

/-- Finite-horizon Bellman telescopic identity along any trajectory following `policyCorr`:
for every `N`, `V̄(x) = ∑_{t < N} δ^t w(π_t, π_{t+1}) + δ^N V̄(π_N)` in `ℝ`, and all values and
single-period rewards along `π` are finite. -/
theorem valueFunctionReal_eq_partialSum_add_tail {W : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {x : X} {π : ℕ → X} (hδ : 0 < δ)
    (hw : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hπ : π ∈ feasiblePaths W Γ x)
    (hx_bot : valueFunction W Γ δ w x ≠ ⊥) (hx_top : valueFunction W Γ δ w x ≠ ⊤)
    (hpol : ∀ t, π (t + 1) ∈ policyCorr W Γ δ w (π t)) (N : ℕ) :
    valueFunction W Γ δ w (π N) ≠ ⊥ ∧ valueFunction W Γ δ w (π N) ≠ ⊤ ∧
      w (π N, π (N + 1)) ≠ ⊥ ∧ w (π N, π (N + 1)) ≠ ⊤ ∧
      valueFunctionReal W Γ δ w x =
        (discountedPartialSum δ w π N).toReal + δ ^ N * valueFunctionReal W Γ δ w (π N) := by
  obtain ⟨hfin, hid⟩ :=
    valueFunction_eq_partialSum_add_tail_aux hδ hw hπ hx_bot hx_top hpol
  have hfinN := hfin N
  refine ⟨hfinN.1, hfinN.2.1, hfinN.2.2.1, hfinN.2.2.2, ?_⟩
  have hsum_top : discountedPartialSum δ w π N ≠ ⊤ :=
    discountedPartialSum_ne_top hδ.le fun t _ ↦ (hfin t).2.2.2
  have hsum_bot : discountedPartialSum δ w π N ≠ ⊥ :=
    discountedPartialSum_ne_bot hδ.le fun t _ ↦ (hfin t).2.2.1
  have htail_top : ((δ ^ N : ℝ) : EReal) * valueFunction W Γ δ w (π N) ≠ ⊤ :=
    EReal.mul_ne_top _ _ |>.2 ⟨.inl (EReal.coe_ne_bot _), .inr hfinN.1,
      .inl (EReal.coe_ne_top _), .inr hfinN.2.1⟩
  have htail_bot : ((δ ^ N : ℝ) : EReal) * valueFunction W Γ δ w (π N) ≠ ⊥ :=
    EReal.mul_ne_bot _ _ |>.2 ⟨.inl (EReal.coe_ne_bot _), .inr hfinN.1,
      .inl (EReal.coe_ne_top _), .inr hfinN.2.1⟩
  have hEq := congrArg EReal.toReal (hid N)
  rw [EReal.toReal_add hsum_top hsum_bot htail_top htail_bot, EReal.toReal_mul,
    EReal.toReal_coe] at hEq
  exact hEq

/-- **Principle of optimality (backward direction under transversality)**: if `π` follows
`policyCorr` at every period from a finite-value state `x` and `δ^N V̄(π_N) → 0`, then `π` is an
optimal path. -/
theorem isOptimalPath_of_forall_mem_policyCorr {W : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {x : X} {π : ℕ → X} (hδ : 0 < δ)
    (hw : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hπ : π ∈ feasiblePaths W Γ x)
    (hx_bot : valueFunction W Γ δ w x ≠ ⊥) (hx_top : valueFunction W Γ δ w x ≠ ⊤)
    (hpol : ∀ t, π (t + 1) ∈ policyCorr W Γ δ w (π t))
    (htrans : Tendsto (fun N ↦ δ ^ N * valueFunctionReal W Γ δ w (π N)) atTop (𝓝 0)) :
    IsOptimalPath W Γ δ w x π := by
  refine ⟨hπ, le_antisymm (discountedUtility_le_valueFunction hπ) ?_⟩
  obtain ⟨hfin, _⟩ :=
    valueFunction_eq_partialSum_add_tail_aux hδ hw hπ hx_bot hx_top hpol
  have hsub : ∀ N, ((valueFunctionReal W Γ δ w x -
      δ ^ N * valueFunctionReal W Γ δ w (π N) : ℝ) : EReal) =
      discountedPartialSum δ w π N := by
    intro N
    have hreal : valueFunctionReal W Γ δ w x - δ ^ N * valueFunctionReal W Γ δ w (π N) =
        (discountedPartialSum δ w π N).toReal := by
      have hidR := valueFunctionReal_eq_partialSum_add_tail hδ hw hπ hx_bot hx_top hpol N
      linarith [hidR.2.2.2.2]
    have hsum_top : discountedPartialSum δ w π N ≠ ⊤ :=
      discountedPartialSum_ne_top hδ.le fun t _ ↦ (hfin t).2.2.2
    have hsum_bot : discountedPartialSum δ w π N ≠ ⊥ :=
      discountedPartialSum_ne_bot hδ.le fun t _ ↦ (hfin t).2.2.1
    rw [hreal, EReal.coe_toReal hsum_top hsum_bot]
  have htend_real : Tendsto (fun N ↦ valueFunctionReal W Γ δ w x -
      δ ^ N * valueFunctionReal W Γ δ w (π N)) atTop (𝓝 (valueFunctionReal W Γ δ w x - 0)) :=
    tendsto_const_nhds.sub htrans
  rw [sub_zero] at htend_real
  have htend_E : Tendsto (discountedPartialSum δ w π) atTop
      (𝓝 (valueFunction W Γ δ w x)) := by
    rw [← coe_valueFunctionReal_eq hx_bot hx_top]
    exact ((continuous_coe_real_ereal.tendsto _).comp htend_real).congr fun N ↦ hsub N
  exact (discountedUtility_eq_of_tendsto htend_E).symm.le

/-- **Principle of optimality (backward direction under an upper bound on `valueFunction`)**:
if `0 < δ < 1`, `V̄(z) ≤ C` on `closure W`, `V̄(x)` is finite, and `π` follows `policyCorr` at every
period, then `π` is an optimal path. -/
theorem isOptimalPath_of_forall_mem_policyCorr_of_bddAbove {W : Set X} {Γ : X → Set X} {δ C : ℝ}
    {w : X × X → EReal} {x : X} {π : ℕ → X} (hδ : 0 < δ) (hδ_lt : δ < 1)
    (hw : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hπ : π ∈ feasiblePaths W Γ x)
    (hx_bot : valueFunction W Γ δ w x ≠ ⊥) (hx_top : valueFunction W Γ δ w x ≠ ⊤)
    (hpol : ∀ t, π (t + 1) ∈ policyCorr W Γ δ w (π t))
    (hV_bdd : ∀ z ∈ closure W, valueFunction W Γ δ w z ≤ (C : EReal)) :
    IsOptimalPath W Γ δ w x π := by
  refine ⟨hπ, le_antisymm (discountedUtility_le_valueFunction hπ) ?_⟩
  have hlo : ∀ N, ((valueFunctionReal W Γ δ w x - δ ^ N * C : ℝ) : EReal) ≤
      discountedPartialSum δ w π N := by
    intro N
    have hstep := valueFunctionReal_eq_partialSum_add_tail hδ hw hπ hx_bot hx_top hpol N
    have hVN_le : valueFunctionReal W Γ δ w (π N) ≤ C := by
      rw [← EReal.coe_le_coe_iff, coe_valueFunctionReal_eq hstep.1 hstep.2.1]
      exact hV_bdd (π N) (hπ.2.1 N)
    have hmul_le : δ ^ N * valueFunctionReal W Γ δ w (π N) ≤ δ ^ N * C :=
      mul_le_mul_of_nonneg_left hVN_le (pow_nonneg hδ.le N)
    have hsum_real : valueFunctionReal W Γ δ w x - δ ^ N * C ≤
        (discountedPartialSum δ w π N).toReal := by linarith [hstep.2.2.2.2]
    have hfin : ∀ t, w (π t, π (t + 1)) ≠ ⊥ ∧ w (π t, π (t + 1)) ≠ ⊤ := fun t ↦
      let ht := valueFunctionReal_eq_partialSum_add_tail hδ hw hπ hx_bot hx_top hpol t
      ⟨ht.2.2.1, ht.2.2.2.1⟩
    have hsum_top : discountedPartialSum δ w π N ≠ ⊤ :=
      discountedPartialSum_ne_top hδ.le fun t _ ↦ (hfin t).2
    have hsum_bot : discountedPartialSum δ w π N ≠ ⊥ :=
      discountedPartialSum_ne_bot hδ.le fun t _ ↦ (hfin t).1
    rw [← EReal.coe_toReal hsum_top hsum_bot, EReal.coe_le_coe_iff]
    exact hsum_real
  have hlim_real : Tendsto (fun N ↦ valueFunctionReal W Γ δ w x - δ ^ N * C) atTop
      (𝓝 (valueFunctionReal W Γ δ w x - 0 * C)) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ.le hδ_lt).mul_const C)
  rw [zero_mul, sub_zero] at hlim_real
  have hlim_E : Tendsto (fun N ↦ ((valueFunctionReal W Γ δ w x - δ ^ N * C : ℝ) : EReal)) atTop
      (𝓝 (valueFunction W Γ δ w x)) := by
    rw [← coe_valueFunctionReal_eq hx_bot hx_top]
    exact (continuous_coe_real_ereal.tendsto _).comp hlim_real
  rw [← hlim_E.limsup_eq, discountedUtility_def]
  exact Filter.limsup_le_limsup (Eventually.of_forall hlo)

/-- Counterexample showing that without transversality or upper-boundedness (`sagara2.tex:315`),
following `policyCorr` at every period does not imply `IsOptimalPath`: on `W = (0, ∞)`,
`Γ(x) = [0, 2x]`, `w(x, y) = 2x - y`, and `δ = 1/2`, we have `V̄(x) = 2x` and `G(x) = [0, 2x]`, so
`π(t) = 2^t` satisfies `π(t + 1) ∈ G(π(t))` for all `t` yet achieves zero discounted utility. -/
theorem bellman_policy_not_optimal_without_transversality :
    let W : Set ℝ := Set.Ioi 0
    let Γ : ℝ → Set ℝ := fun x ↦ Set.Icc 0 (2 * x)
    let w : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 - p.2
    let wE : ℝ × ℝ → EReal := fun p ↦ (w p : EReal)
    let π : ℕ → ℝ := fun t ↦ (2 : ℝ) ^ t
    IsOpen W ∧ (1 : ℝ) ∈ W ∧
      (∀ x ∈ closure W, Γ x ⊆ closure W ∧ (Γ x).Nonempty ∧ IsCompact (Γ x)) ∧
      ContinuousOn w (correspondenceGraph (closure W) Γ) ∧
      (∀ x ∈ closure W, valueFunction W Γ (1 / 2) wE x = ((2 * x : ℝ) : EReal)) ∧
      SolvesBellmanOn (closure W) Γ (1 / 2) wE (valueFunction W Γ (1 / 2) wE) ∧
      (∀ x ∈ closure W, policyCorr W Γ (1 / 2) wE x = Γ x) ∧
      π 0 = 1 ∧ (∀ t : ℕ, π (t + 1) ∈ policyCorr W Γ (1 / 2) wE (π t)) ∧
      π ∈ feasiblePaths W Γ 1 ∧ ¬ IsOptimalPath W Γ (1 / 2) wE 1 π := by
  intro W Γ w wE π
  have hclW : closure W = Set.Ici (0 : ℝ) := closure_Ioi (0 : ℝ)
  have hpart : ∀ (x : ℝ) (σ : ℕ → ℝ) (n : ℕ), σ 0 = x →
      ∑ t ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ t * w (σ t, σ (t + 1)) =
        2 * x - (1 / 2 : ℝ) ^ n * σ (n + 1) := fun x σ n h0 ↦ by
    induction n with
    | zero => simp [w, h0]
    | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp [w]; rw [pow_succ]; ring
  have hV : ∀ x ∈ closure W, valueFunction W Γ (1 / 2) wE x = ((2 * x : ℝ) : EReal) := by
    intro x hx; have hx0 : 0 ≤ x := by simpa [hclW] using hx
    refine le_antisymm (iSup₂_le fun σ hσ ↦ ?_) ?_
    · rw [discountedUtility_def, ← Filter.limsup_nat_add (discountedPartialSum (1 / 2) wE σ) 1]
      refine (Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans_eq
        (Filter.limsup_const _)
      rw [discountedPartialSum_coe, hpart x σ n hσ.1, EReal.coe_le_coe_iff]
      have hσn : 0 ≤ σ (n + 1) := by simpa [hclW] using hσ.2.1 (n + 1)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    · let σ₀ : ℕ → ℝ := fun t ↦ if t = 0 then x else 0
      have hσ₀ : σ₀ ∈ feasiblePaths W Γ x := ⟨rfl,
        fun t ↦ by rw [hclW]; dsimp [σ₀]; split_ifs <;> simp [hx0],
        fun t ↦ by dsimp [σ₀, Γ]; split_ifs <;> constructor <;> linarith⟩
      have hut : discountedUtility (1 / 2) wE σ₀ = ((2 * x : ℝ) : EReal) := by
        rw [discountedUtility_def, ← Filter.limsup_nat_add (discountedPartialSum (1 / 2) wE σ₀) 1,
          show (fun n ↦ discountedPartialSum (1 / 2) wE σ₀ (n + 1)) =
            fun _ ↦ ((2 * x : ℝ) : EReal) from funext fun n ↦ by
              rw [discountedPartialSum_coe, hpart x σ₀ n rfl]; simp [σ₀],
          Filter.limsup_const]
      exact hut ▸ discountedUtility_le_valueFunction hσ₀
  have hpol : ∀ x ∈ closure W, policyCorr W Γ (1 / 2) wE x = Γ x := fun x hx ↦ by
    ext y; rw [mem_policyCorr_iff_eq_bellmanObj (by norm_num) hx (fun _ _ ↦ EReal.coe_ne_top _)]
    refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ?_⟩⟩
    rw [hV x hx, hV y (by rw [hclW]; exact hy.1)]
    simp only [wE, w, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  have hπ0 : ∀ t : ℕ, π t ∈ closure W := fun t ↦ by rw [hclW]; exact Set.mem_Ici.mpr (by positivity)
  have hπ_pol : ∀ t : ℕ, π (t + 1) ∈ policyCorr W Γ (1 / 2) wE (π t) := fun t ↦ by
    rw [hpol (π t) (hπ0 t)]; exact ⟨by positivity, by simp only [π, pow_succ']; linarith⟩
  refine ⟨isOpen_Ioi, zero_lt_one, fun x hx ↦ ?_,
    ((continuous_const.mul continuous_fst).sub continuous_snd).continuousOn, hV, fun x hx ↦ ?_,
    hpol, rfl, hπ_pol, ⟨rfl, hπ0, fun t ↦ policyCorr_subset W Γ (1 / 2) wE (π t) (hπ_pol t)⟩,
    fun hopt ↦ ?_⟩
  · have hx0 : 0 ≤ x := by simpa [hclW] using hx
    exact ⟨fun y hy ↦ by rw [hclW]; exact hy.1, ⟨0, le_rfl, by linarith⟩, isCompact_Icc⟩
  · have hx0 : 0 ≤ x := by simpa [hclW] using hx
    refine ⟨0, ⟨le_rfl, by linarith⟩, ?_, fun z hz ↦ ?_⟩
    · rw [bellmanObj_apply, hV x hx, hV 0 (hclW ▸ le_rfl)]; simp [wE, w]
    · rw [bellmanObj_apply, hV x hx, hV z (hclW ▸ hz.1)]
      simp only [wE, w, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  · have hut0 : discountedUtility (1 / 2) wE π = 0 := by
      rw [discountedUtility_def, show discountedPartialSum (1 / 2) wE π = fun _ ↦ (0 : EReal) from
        funext fun N ↦ by rw [discountedPartialSum_coe, Finset.sum_eq_zero fun t _ ↦ by
          simp [w, π, pow_succ'], EReal.coe_zero], Filter.limsup_const]
    have hV1 : valueFunction W Γ (1 / 2) wE 1 = ((2 : ℝ) : EReal) := by
      simpa using hV 1 (hclW ▸ zero_le_one)
    have heq := hopt.2
    rw [hut0, hV1, show (0 : EReal) = ((0 : ℝ) : EReal) by rfl, EReal.coe_eq_coe_iff] at heq
    norm_num at heq

end ValueAndPolicy

/-! ### Partial Clarke directional derivative and subdifferential -/

section PartialClarke

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Partial Clarke generalized directional derivative of `w : X × Y → ℝ` with respect to the
first coordinate at `(x, y)` in direction `v : X`. -/
def partialClarkeDirDerivX (w : X × Y → ℝ) (x : X) (y : Y) (v : X) : EReal :=
  VariationalAnalysis.clarkeDirDeriv (fun x' ↦ w (x', y)) x v

/-- Definitional unfolding of `DynamicProgramming.partialClarkeDirDerivX`. -/
theorem partialClarkeDirDerivX_def (w : X × Y → ℝ) (x : X) (y : Y) (v : X) :
    partialClarkeDirDerivX w x y v =
      VariationalAnalysis.clarkeDirDeriv (fun x' ↦ w (x', y)) x v := rfl

/-- Partial Clarke differential (generalized gradient) `∂°_x w(x, y)` of `w : X × Y → ℝ` with
respect to the first coordinate at `(x, y)`. -/
def partialClarkeSubdiffX (w : X × Y → ℝ) (x : X) (y : Y) : Set (X →L[ℝ] ℝ) :=
  VariationalAnalysis.clarkeSubdiff (fun x' ↦ w (x', y)) x

/-- Definitional unfolding of `DynamicProgramming.partialClarkeSubdiffX`. -/
theorem partialClarkeSubdiffX_def (w : X × Y → ℝ) (x : X) (y : Y) :
    partialClarkeSubdiffX w x y = VariationalAnalysis.clarkeSubdiff (fun x' ↦ w (x', y)) x := rfl

@[simp, grind =]
theorem mem_partialClarkeSubdiffX_iff {w : X × Y → ℝ} {x : X} {y : Y} {p : X →L[ℝ] ℝ} :
    p ∈ partialClarkeSubdiffX w x y ↔
      ∀ v : X, (p v : EReal) ≤ partialClarkeDirDerivX w x y v := by
  rw [partialClarkeSubdiffX_def, VariationalAnalysis.mem_clarkeSubdiff_iff]
  rfl

/-- Local neighborhood congruence for `partialClarkeDirDerivX` along `𝓝 x`. -/
theorem partialClarkeDirDerivX_congr_nhds {w₁ w₂ : X × Y → ℝ} {x : X} {y : Y} (v : X)
    (h : ∀ᶠ x' in 𝓝 x, w₁ (x', y) = w₂ (x', y)) :
    partialClarkeDirDerivX w₁ x y v = partialClarkeDirDerivX w₂ x y v := by
  rw [partialClarkeDirDerivX_def, partialClarkeDirDerivX_def,
    VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
  refine Filter.limsup_congr ?_
  have h1 : Tendsto (fun q : X × ℝ ↦ q.1) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := tendsto_fst
  have h2 : Tendsto (fun q : X × ℝ ↦ q.1 + q.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun q : X × ℝ ↦ q.1 + q.2 • v) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    have h0 : Tendsto (fun q : X × ℝ ↦ q.1 + q.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
      simpa using hcont.tendsto (x, (0 : ℝ))
    exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  filter_upwards [h1.eventually h, h2.eventually h] with q hq1 hq2
  simp [hq1, hq2]

/-- Local neighborhood congruence for `partialClarkeSubdiffX` along `𝓝 x`. -/
theorem partialClarkeSubdiffX_congr_nhds {w₁ w₂ : X × Y → ℝ} {x : X} {y : Y}
    (h : ∀ᶠ x' in 𝓝 x, w₁ (x', y) = w₂ (x', y)) :
    partialClarkeSubdiffX w₁ x y = partialClarkeSubdiffX w₂ x y := by
  ext p
  simp [partialClarkeDirDerivX_congr_nhds _ h]

/-- If the slice `x' ↦ w (x', y)` is strongly differentiable at `x` with strong derivative `p`,
then `partialClarkeSubdiffX w x y = {p}`. -/
theorem partialClarkeSubdiffX_eq_singleton_of_hasStrongDerivAt {w : X × Y → ℝ} {x : X} {y : Y}
    {p : X →L[ℝ] ℝ} (hstr : VariationalAnalysis.HasStrongDerivAt (fun x' ↦ w (x', y)) p x) :
    partialClarkeSubdiffX w x y = {p} := by
  ext q
  simp only [mem_partialClarkeSubdiffX_iff, partialClarkeDirDerivX_def,
    hstr.clarkeDirDeriv_eq, EReal.coe_le_coe_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h v ↦ by simp [h]⟩
  ext v
  have hneg := h (-v)
  rw [q.map_neg, p.map_neg] at hneg
  linarith [h v]

end PartialClarke

section PartialClarkeRegularity

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Under joint Clarke regularity of `w : X × Y → ℝ` at `(x, y)`, `partialClarkeDirDerivX` agrees
with `clarkeDirDeriv w (x, y) (v, 0)`. -/
theorem partialClarkeDirDerivX_eq_clarkeDirDeriv_prod {w : X × Y → ℝ} {x : X} {y : Y}
    (hw : VariationalAnalysis.IsClarkeRegularAt w (x, y)) (v : X) :
    partialClarkeDirDerivX w x y v = VariationalAnalysis.clarkeDirDeriv w (x, y) (v, 0) :=
  (hw.clarkeDirDeriv_prod_zero_right v).symm

/-- Under joint Clarke regularity of `w : X × Y → ℝ` at `(x, y)`, any continuous linear functional
dominated by `clarkeDirDeriv w (x, y) (·, 0)` belongs to `partialClarkeSubdiffX w x y`. -/
theorem mem_partialClarkeSubdiffX_of_isClarkeRegularAt {w : X × Y → ℝ} {x : X} {y : Y}
    (hw : VariationalAnalysis.IsClarkeRegularAt w (x, y)) {p : X →L[ℝ] ℝ}
    (hp : ∀ v : X, (p v : EReal) ≤ VariationalAnalysis.clarkeDirDeriv w (x, y) (v, 0)) :
    p ∈ partialClarkeSubdiffX w x y :=
  hw.mem_clarkeSubdiff_left hp

end PartialClarkeRegularity

end DynamicProgramming

end

end Papers.arxiv_2509_17103
