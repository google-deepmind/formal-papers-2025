module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Filipe Cabral, Xu Andy Sun,
   "Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction
   Heuristics", arXiv:2508.05863, https://arxiv.org/abs/2508.05863v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.Benders.PolyhedralDual
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_05863.CompactModel
public import Papers.arxiv_2508_05863.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benders Cut Selection and Equivalence of Closest and Conforti–Wolsey Deepest Cuts

Formalizes Section 4.2.3 and Appendix Sec. 3 proving Proposition 4.3 from Legault,
Cabral, and Sun (`arXiv:2508.05863v3`) under standard Lean axioms:

- **Generic LP Benders cut selection**: primal value function `bendersSubVal`, unified dual cone
  `UnifiedDualCone`, sign-flip correspondence with the `≤ 0` dual convention, soundness of standard
  feasibility/optimality and unified cuts, Farkas separation equivalence for the extended
  subproblem (Eqs. `(25)` / `(26)`), Magnanti–Wong
  Pareto-optimality for core points in `intrinsicInterior ℝ (convexHull ℝ X)`, and MIS / `ℓ_q`
  deepest cut normalizations.
- **Closest cuts and Conforti–Wolsey deepest cuts (Proposition 4.3)**: line-intersection parameter
  `ccBeta`, identity `hCC_eq_hCW`, and full equivalence `prop_closest_deepest` (optimal values,
  binding normalization `hCW = 1` at optimality, and optimal-solution correspondence between
  `(CC)`/`(CC2)`, normalized `(CC3)`, and `(CW)`).
- **BFEP operational LP specialization**: exact affine decomposition
  `compactNegRHS_eq_sub_mulVec`, dual non-emptiness from `compactCostVec_nonneg`, Farkas separation,
  guiding-point monotonicity under positive perturbations, and Proposition 4.3 specialized to the
  BFEP operational subproblem.

## Main declarations

- `bendersSubVal`, `UnifiedDualCone`, `unifiedCutVal`, `SatisfiesStdFeasCut`,
  `SatisfiesStdOptCut`, `SatisfiesUnifiedCut`.
- `not_exists_extendedPrimalFeasible_iff_exists_normDualFeasible`,
  `exists_extendedPrimalFeasible_iff_forall_unifiedCut`.
- `IsCutDominated`, `IsParetoOptimalCut`, `IsMWOptimal`, `isParetoOptimalCut_of_isMWOptimal`.
- `misNorm`, `lqNorm`, `IsGuidingPoint`, `hCC`, `hCW`, `hCC_eq_hCW`, `ccBeta`, `cc_intersect_iff`.
- `CCFeasible`, `CC3Feasible`, `CWFeasible`, `ccVal`, `cc2Val`, `cc3Val`, `cwVal`,
  `IsCCOptimal`, `IsCC2Optimal`, `IsCC3Optimal`, `IsCWOptimal`, `prop_closest_deepest`.
- `BFEPInstance.bfepOpBaseRHS`, `BFEPInstance.bfepOpStratMat`,
  `BFEPInstance.compactNegRHS_eq_sub_mulVec`,
  `BFEPInstance.bfep_bendersSubVal_eq_operationalLPValue`,
  `BFEPInstance.bfep_dual_nonempty`, `BFEPInstance.bfep_farkas_separation_iff`,
  `BFEPInstance.bfep_prop_closest_deepest`.

## Source correspondence

- Section 4.2.3 (`main_revision_arxiv.tex:545-578`):
  Proposition 4.3, closest cut selection problem (Eqs. `(16)`–`(17)`) in the `≤ 0` dual
  convention, and specialization to the period-`p` BFEP operational LP.
- Appendix Sec. 3 (Proposition 4.3,
  `main_revision_arxiv.tex:552-554, 977-1086`): generic `(A, B, b, c)` Benders epigraph
  formulation (Eqs. `(22)`–`(29)`), standard, Magnanti–Wong, MIS,
  and `ℓ_q` deepest cut selection, and proof of Proposition 4.3.
- Appendix Sec. 6 (`main_revision_arxiv.tex:1119`): BFEP guiding-point
  perturbation `x^o_p = x'_p + ε · 1` with `ε = 0.1`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2508_05863

open scoped Papers.arxiv_2508_05863
open scoped BFEPInstance

/-! ### Section 1: Generic LP Benders Cut Selection Setup -/

section GenericBendersCuts

variable {n₁ m n : Type*}

/-- Extended-real primal subproblem value function `\mathcal{Q}(x) ∈ EReal` for
`\min \{ cᵀ y : A y ≥ b - B x, y ≥ 0 \}` (`model_proof:SP`, `main_revision_arxiv.tex:992-997`). -/
noncomputable def bendersSubVal [Fintype n₁] [Fintype n] (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ)
    (b : m → ℝ) (c : n → ℝ) (x : n₁ → ℝ) : EReal :=
  sInf ((fun y : n → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) ''
    {y : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A (b - B *ᵥ x) y})

lemma bendersSubVal_def [Fintype n₁] [Fintype n] (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ)
    (b : m → ℝ) (c : n → ℝ) (x : n₁ → ℝ) :
    bendersSubVal A B b c x =
      sInf ((fun y : n → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) ''
        {y : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A (b - B *ᵥ x) y}) := (rfl)

lemma bendersSubVal_eq_top_of_infeasible [Fintype n₁] [Fintype n] {A : Matrix m n ℝ}
    {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {x : n₁ → ℝ}
    (h : ¬ ∃ y, LinearProgramming.IsIneqPrimalFeasible A (b - B *ᵥ x) y) :
    bendersSubVal A B b c x = ⊤ := by
  have hemp : {y : n → ℝ | LinearProgramming.IsIneqPrimalFeasible A (b - B *ᵥ x) y} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ h ⟨y, hy⟩
  rw [bendersSubVal_def, hemp, Set.image_empty, sInf_empty]

lemma bendersSubVal_le_coe_of_feasible [Fintype n₁] [Fintype n] {A : Matrix m n ℝ}
    {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {x : n₁ → ℝ} {y : n → ℝ}
    (hy : LinearProgramming.IsIneqPrimalFeasible A (b - B *ᵥ x) y) :
    bendersSubVal A B b c x ≤ ((c ⬝ᵥ y : ℝ) : EReal) :=
  sInf_le ⟨y, hy, rfl⟩

/-- When the LP subproblem is primal- and dual-feasible, `bendersSubVal` equals the finite real
recourse value `Optimization.lpRecourseVal`. -/
theorem bendersSubVal_eq_coe_lpRecourseVal [Fintype n₁] [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {x : n₁ → ℝ}
    (hP : ∃ y, LinearProgramming.IsIneqPrimalFeasible A (b - B *ᵥ x) y)
    (hD : ∃ π, LinearProgramming.IsIneqDualFeasible A c π) :
    bendersSubVal A B b c x = (Optimization.lpRecourseVal A c (b - B *ᵥ x) : EReal) := by
  obtain ⟨yStar, _, hyOpt, _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hval : Optimization.lpRecourseVal A c (b - B *ᵥ x) = c ⬝ᵥ yStar := by
    rw [Optimization.lpRecourseVal_apply, ← hyOpt.dotProduct_eq_sInf]
  rw [hval]
  refine le_antisymm (bendersSubVal_le_coe_of_feasible hyOpt.isIneqPrimalFeasible) ?_
  rw [bendersSubVal_def]
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hyOpt.le_dotProduct hy)

/-- Unified dual cone `\Pi^0 = \{ (\pi, \pi_0) \ge 0 : Aᵀ \pi - \pi_0 c \le 0 \}`
(`main_revision_arxiv.tex:1020`). -/
def UnifiedDualCone [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) : Set ((m → ℝ) × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ Aᵀ *ᵥ p.1 - p.2 • c ≤ 0}

lemma unifiedDualCone_def [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) :
    UnifiedDualCone A c = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ Aᵀ *ᵥ p.1 - p.2 • c ≤ 0} := (rfl)

@[simp] lemma mem_unifiedDualCone_iff [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ}
    {p : (m → ℝ) × ℝ} :
    p ∈ UnifiedDualCone A c ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ Aᵀ *ᵥ p.1 - p.2 • c ≤ 0 := Iff.rfl

lemma zero_mem_unifiedDualCone [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) :
    (0 : (m → ℝ) × ℝ) ∈ UnifiedDualCone A c := by
  simp [mem_unifiedDualCone_iff]

lemma add_mem_unifiedDualCone [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ} {p q : (m → ℝ) × ℝ}
    (hp : p ∈ UnifiedDualCone A c) (hq : q ∈ UnifiedDualCone A c) :
    p + q ∈ UnifiedDualCone A c := by
  rw [mem_unifiedDualCone_iff] at hp hq ⊢
  refine ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2.1 hq.2.1, fun j ↦ ?_⟩
  have h1 := hp.2.2 j
  have h2 := hq.2.2 j
  simp only [Prod.fst_add, Prod.snd_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Matrix.mulVec_add, Pi.add_apply] at h1 h2 ⊢
  linarith

lemma smul_mem_unifiedDualCone [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ} {t : ℝ}
    {p : (m → ℝ) × ℝ} (ht : 0 ≤ t) (hp : p ∈ UnifiedDualCone A c) :
    t • p ∈ UnifiedDualCone A c := by
  rw [mem_unifiedDualCone_iff] at hp ⊢
  refine ⟨smul_nonneg ht hp.1, mul_nonneg ht hp.2.1, fun j ↦ ?_⟩
  have hj := hp.2.2 j
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Matrix.mulVec_smul] at hj ⊢
  have hmul : t * ((Aᵀ *ᵥ p.1) j - p.2 * c j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hj
  linarith

/-- Sign-flip equivalence between `ineqDualPolyhedron (-M) c` (`π ≥ 0`) and the `≤ 0` dual
convention of `main_revision_arxiv.tex:565-566` (`\tilde{\pi} = -\pi ≤ 0`, `Mᵀ \tilde{\pi} ≤ c`). -/
theorem mem_ineqDualPolyhedron_neg_iff [Fintype m] {M : Matrix m n ℝ} {c : n → ℝ} {π : m → ℝ} :
    π ∈ Optimization.ineqDualPolyhedron (-M) c ↔ (-π) ≤ 0 ∧ Mᵀ *ᵥ (-π) ≤ c := by
  rw [Optimization.mem_ineqDualPolyhedron_iff, LinearProgramming.isIneqDualFeasible_iff]
  constructor
  · rintro ⟨hle, hnn⟩
    refine ⟨fun i ↦ by simpa using hnn i, fun j ↦ ?_⟩
    simpa [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg] using hle j
  · rintro ⟨hnp, hle⟩
    refine ⟨fun j ↦ ?_, fun i ↦ by simpa using hnp i⟩
    simpa [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg] using hle j

/-- Sign-flip equivalence between `UnifiedDualCone (-M) c` (`(π, π₀) ≥ 0`) and the `≤ 0` unified
dual cone (`model:closest_cut`, `main_revision_arxiv.tex:565-566`,
`(\tilde{\pi}, \tilde{\pi}_0) = -(\pi, \pi_0) ≤ 0`). -/
theorem mem_unifiedDualCone_neg_iff [Fintype m] {M : Matrix m n ℝ} {c : n → ℝ}
    {p : (m → ℝ) × ℝ} :
    p ∈ UnifiedDualCone (-M) c ↔
      (-p.1) ≤ 0 ∧ (-p.2) ≤ 0 ∧ Mᵀ *ᵥ (-p.1) + (-p.2) • c ≤ 0 := by
  rw [mem_unifiedDualCone_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i ↦ by simpa using h1 i, by linarith, fun j ↦ ?_⟩
    have hj := h3 j
    simp only [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, Pi.sub_apply,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i ↦ by simpa using h1 i, by linarith, fun j ↦ ?_⟩
    have hj := h3 j
    simp only [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, Pi.sub_apply,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    linarith

/-- Unified cut violation functional `(b - B x) ⬝ᵥ π - π₀ θ`
(`main_revision_arxiv.tex:1017, 1028`). -/
def unifiedCutVal [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (b : m → ℝ)
    (p : (m → ℝ) × ℝ) (x : n₁ → ℝ) (θ : ℝ) : ℝ :=
  (b - B *ᵥ x) ⬝ᵥ p.1 - p.2 * θ

lemma unifiedCutVal_def [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (b : m → ℝ)
    (p : (m → ℝ) × ℝ) (x : n₁ → ℝ) (θ : ℝ) :
    unifiedCutVal B b p x θ = (b - B *ᵥ x) ⬝ᵥ p.1 - p.2 * θ := (rfl)

@[simp] lemma unifiedCutVal_apply [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (b : m → ℝ)
    (p : (m → ℝ) × ℝ) (x : n₁ → ℝ) (θ : ℝ) :
    unifiedCutVal B b p x θ = (b - B *ᵥ x) ⬝ᵥ p.1 - p.2 * θ := (rfl)

lemma unifiedCutVal_zero [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (b : m → ℝ)
    (x : n₁ → ℝ) (θ : ℝ) : unifiedCutVal B b 0 x θ = 0 := by simp

lemma unifiedCutVal_smul [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (b : m → ℝ) (t : ℝ)
    (p : (m → ℝ) × ℝ) (x : n₁ → ℝ) (θ : ℝ) :
    unifiedCutVal B b (t • p) x θ = t * unifiedCutVal B b p x θ := by
  simp only [unifiedCutVal_def, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
  ring

/-- Standard feasibility cut `(b - B x) ⬝ᵥ π ≤ 0` (`main_revision_arxiv.tex:575, 1032`). -/
def SatisfiesStdFeasCut [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (b : m → ℝ) (π : m → ℝ)
    (x : n₁ → ℝ) : Prop :=
  (b - B *ᵥ x) ⬝ᵥ π ≤ 0

lemma satisfiesStdFeasCut_def [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (b : m → ℝ)
    (π : m → ℝ) (x : n₁ → ℝ) :
    SatisfiesStdFeasCut B b π x = ((b - B *ᵥ x) ⬝ᵥ π ≤ 0) := (rfl)

@[simp] lemma satisfiesStdFeasCut_iff [Fintype n₁] [Fintype m] {B : Matrix m n₁ ℝ} {b : m → ℝ}
    {π : m → ℝ} {x : n₁ → ℝ} :
    SatisfiesStdFeasCut B b π x ↔ (b - B *ᵥ x) ⬝ᵥ π ≤ 0 := Iff.rfl

/-- Standard optimality cut `(b - B x) ⬝ᵥ π ≤ θ` (`main_revision_arxiv.tex:575, 1032`). -/
def SatisfiesStdOptCut [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (b : m → ℝ) (π : m → ℝ)
    (x : n₁ → ℝ) (θ : ℝ) : Prop :=
  (b - B *ᵥ x) ⬝ᵥ π ≤ θ

lemma satisfiesStdOptCut_def [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (b : m → ℝ)
    (π : m → ℝ) (x : n₁ → ℝ) (θ : ℝ) :
    SatisfiesStdOptCut B b π x θ = ((b - B *ᵥ x) ⬝ᵥ π ≤ θ) := (rfl)

@[simp] lemma satisfiesStdOptCut_iff [Fintype n₁] [Fintype m] {B : Matrix m n₁ ℝ} {b : m → ℝ}
    {π : m → ℝ} {x : n₁ → ℝ} {θ : ℝ} :
    SatisfiesStdOptCut B b π x θ ↔ (b - B *ᵥ x) ⬝ᵥ π ≤ θ := Iff.rfl

/-- Unified Benders cut `(b - B x) ⬝ᵥ π - π₀ θ ≤ 0`
(`eq:benders_cut`, `model_proof:EMP:con`, `main_revision_arxiv.tex:573, 1028`). -/
def SatisfiesUnifiedCut [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (b : m → ℝ)
    (p : (m → ℝ) × ℝ) (x : n₁ → ℝ) (θ : ℝ) : Prop :=
  unifiedCutVal B b p x θ ≤ 0

lemma satisfiesUnifiedCut_def [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (b : m → ℝ)
    (p : (m → ℝ) × ℝ) (x : n₁ → ℝ) (θ : ℝ) :
    SatisfiesUnifiedCut B b p x θ = (unifiedCutVal B b p x θ ≤ 0) := (rfl)

@[simp] lemma satisfiesUnifiedCut_iff [Fintype n₁] [Fintype m] {B : Matrix m n₁ ℝ} {b : m → ℝ}
    {p : (m → ℝ) × ℝ} {x : n₁ → ℝ} {θ : ℝ} :
    SatisfiesUnifiedCut B b p x θ ↔ unifiedCutVal B b p x θ ≤ 0 := Iff.rfl

/-- Extended primal feasibility (`main_revision_arxiv.tex:1012`): `y ≥ 0`, `A y ≥ b - B x`,
`c ⬝ᵥ y ≤ θ`. -/
def IsExtendedPrimalFeasible [Fintype n₁] [Fintype n] (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ)
    (b : m → ℝ) (c : n → ℝ) (x : n₁ → ℝ) (θ : ℝ) (y : n → ℝ) : Prop :=
  LinearProgramming.IsIneqPrimalFeasible A (b - B *ᵥ x) y ∧ c ⬝ᵥ y ≤ θ

lemma isExtendedPrimalFeasible_def [Fintype n₁] [Fintype n] (A : Matrix m n ℝ)
    (B : Matrix m n₁ ℝ) (b : m → ℝ) (c : n → ℝ) (x : n₁ → ℝ) (θ : ℝ) (y : n → ℝ) :
    IsExtendedPrimalFeasible A B b c x θ y =
      (LinearProgramming.IsIneqPrimalFeasible A (b - B *ᵥ x) y ∧ c ⬝ᵥ y ≤ θ) := (rfl)

@[simp] lemma isExtendedPrimalFeasible_iff [Fintype n₁] [Fintype n] {A : Matrix m n ℝ}
    {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {x : n₁ → ℝ} {θ : ℝ} {y : n → ℝ} :
    IsExtendedPrimalFeasible A B b c x θ y ↔
      LinearProgramming.IsIneqPrimalFeasible A (b - B *ᵥ x) y ∧ c ⬝ᵥ y ≤ θ := Iff.rfl

/-- Soundness of unified cuts with respect to any extended primal witness. -/
theorem unifiedCut_sound_of_feasible [Fintype n₁] [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {p : (m → ℝ) × ℝ} {x : n₁ → ℝ} {θ : ℝ}
    {y : n → ℝ} (hp : p ∈ UnifiedDualCone A c) (hy : IsExtendedPrimalFeasible A B b c x θ y) :
    SatisfiesUnifiedCut B b p x θ := by
  rw [mem_unifiedDualCone_iff] at hp
  rw [isExtendedPrimalFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff] at hy
  rw [satisfiesUnifiedCut_iff, unifiedCutVal_def]
  have h1 : (b - B *ᵥ x) ⬝ᵥ p.1 ≤ (A *ᵥ y) ⬝ᵥ p.1 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hy.1.1 i) (hp.1 i)
  have h2 : (A *ᵥ y) ⬝ᵥ p.1 = (Aᵀ *ᵥ p.1) ⬝ᵥ y := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have h3 : (Aᵀ *ᵥ p.1) ⬝ᵥ y ≤ p.2 * (c ⬝ᵥ y) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : (Aᵀ *ᵥ p.1) j ≤ p.2 * c j := by
      have := hp.2.2 j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      linarith
    have := mul_le_mul_of_nonneg_right hj (hy.1.2 j)
    linarith
  have h4 : p.2 * (c ⬝ᵥ y) ≤ p.2 * θ := mul_le_mul_of_nonneg_left hy.2 hp.2.1
  linarith

/-- Soundness of unified cuts on the epigraph `bendersSubVal A B b c x ≤ θ`. -/
theorem unifiedCut_sound_of_bendersSubVal_le [Fintype n₁] [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {p : (m → ℝ) × ℝ}
    {x : n₁ → ℝ} {θ : ℝ} (hp : p ∈ UnifiedDualCone A c)
    (hθ : bendersSubVal A B b c x ≤ (θ : EReal)) :
    SatisfiesUnifiedCut B b p x θ := by
  rw [satisfiesUnifiedCut_iff, unifiedCutVal_def]
  have hε : ∀ ε : ℝ, 0 < ε → (b - B *ᵥ x) ⬝ᵥ p.1 - p.2 * θ ≤ p.2 * ε := by
    intro ε hεpos
    have hlt : bendersSubVal A B b c x < ((θ + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hθ (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [bendersSubVal_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨y, hy, rfl⟩, hcy⟩ := hlt
    have hcut := unifiedCut_sound_of_feasible hp ⟨hy, le_of_lt (EReal.coe_lt_coe_iff.mp hcy)⟩
    rw [satisfiesUnifiedCut_iff, unifiedCutVal_def] at hcut
    linarith
  by_contra hpos
  push Not at hpos
  rcases eq_or_lt_of_le hp.2.1 with hp2 | hp2
  · have h1 := hε 1 one_pos
    rw [← hp2] at hpos h1
    linarith
  · have hstep := hε (((b - B *ᵥ x) ⬝ᵥ p.1 - p.2 * θ) / (2 * p.2)) (by positivity)
    have hmul : p.2 * (((b - B *ᵥ x) ⬝ᵥ p.1 - p.2 * θ) / (2 * p.2)) =
        ((b - B *ᵥ x) ⬝ᵥ p.1 - p.2 * θ) / 2 := by field_simp
    linarith

/-- Every `π ∈ ineqDualPolyhedron A c` defines a valid Benders optimality cut in the sense of
`PaperLib.Optimization.IsBendersCut`. -/
private lemma stdOptCut_isBendersCut [Fintype n₁] [Fintype m] [Fintype n] {P : Set (n₁ → ℝ)}
    {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {π : m → ℝ}
    (hπ : π ∈ Optimization.ineqDualPolyhedron A c)
    (hP : ∀ x ∈ P, ∃ y, LinearProgramming.IsIneqPrimalFeasible A (b - B *ᵥ x) y) :
    PaperLib.Optimization.IsBendersCut P (fun x ↦ Optimization.lpRecourseVal A c (b - B *ᵥ x))
      (fun x ↦ (b - B *ᵥ x) ⬝ᵥ π) :=
  Optimization.isBendersCut_ineqDual hπ hP

/-- When `π₀ = 0`, the unified cut coincides with the standard feasibility cut
(`main_revision_arxiv.tex:575, 1032`). -/
theorem unifiedCut_eq_stdFeasCut_of_zero [Fintype n₁] [Fintype m] {A : Matrix m n ℝ}
    {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {p : (m → ℝ) × ℝ} {x : n₁ → ℝ} {θ : ℝ}
    (h0 : p.2 = 0) :
    (p ∈ UnifiedDualCone A c ↔ p.1 ∈ Optimization.farkasRecessionCone A) ∧
      (SatisfiesUnifiedCut B b p x θ ↔ SatisfiesStdFeasCut B b p.1 x) := by
  constructor
  · rw [mem_unifiedDualCone_iff, Optimization.mem_farkasRecessionCone_iff, h0]
    simp only [le_refl, zero_smul, sub_zero, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ h2 j, fun i ↦ h1 i⟩,
      fun ⟨h2, h1⟩ ↦ ⟨fun i ↦ h1 i, fun j ↦ h2 j⟩⟩
  · simp [SatisfiesUnifiedCut, SatisfiesStdFeasCut, h0]

/-- When `π₀ > 0`, the unified cut coincides with the standard optimality cut for `π₀⁻¹ • π`
(`main_revision_arxiv.tex:575, 1032`). -/
theorem unifiedCut_eq_stdOptCut_of_pos [Fintype n₁] [Fintype m] {A : Matrix m n ℝ}
    {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {p : (m → ℝ) × ℝ} {x : n₁ → ℝ} {θ : ℝ}
    (hpos : 0 < p.2) :
    (p ∈ UnifiedDualCone A c ↔ p.2⁻¹ • p.1 ∈ Optimization.ineqDualPolyhedron A c) ∧
      (SatisfiesUnifiedCut B b p x θ ↔ SatisfiesStdOptCut B b (p.2⁻¹ • p.1) x θ) := by
  have hinv : 0 < p.2⁻¹ := inv_pos.mpr hpos
  constructor
  · rw [mem_unifiedDualCone_iff, Optimization.mem_ineqDualPolyhedron_iff,
      LinearProgramming.isIneqDualFeasible_iff]
    constructor
    · rintro ⟨h1, _, h3⟩
      refine ⟨fun j ↦ ?_, fun i ↦ mul_nonneg hinv.le (h1 i)⟩
      have hj : (Aᵀ *ᵥ p.1) j ≤ p.2 * c j := by
        have := h3 j
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this; linarith
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hj hinv.le
      rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
    · rintro ⟨h1, h2⟩
      refine ⟨fun i ↦ (mul_nonneg_iff_of_pos_left hinv).mp (by simpa using h2 i), hpos.le,
        fun j ↦ ?_⟩
      have hj := h1 j
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hj
      have hmul := mul_le_mul_of_nonneg_left hj hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
  · simp only [SatisfiesUnifiedCut, SatisfiesStdOptCut, unifiedCutVal_def, dotProduct_smul,
      smul_eq_mul]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left
        (show (b - B *ᵥ x) ⬝ᵥ p.1 ≤ p.2 * θ by linarith) hinv.le
      rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
      linarith

/-- Violation-normalized dual feasibility (`model_proof:select`,
`main_revision_arxiv.tex:1017, 1043`): `p ∈ \Pi^0` with `unifiedCutVal B b p x θ = 1`. -/
def IsNormDualFeasible [Fintype n₁] [Fintype m] (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ)
    (b : m → ℝ) (c : n → ℝ) (x : n₁ → ℝ) (θ : ℝ) (p : (m → ℝ) × ℝ) : Prop :=
  p ∈ UnifiedDualCone A c ∧ unifiedCutVal B b p x θ = 1

lemma isNormDualFeasible_def [Fintype n₁] [Fintype m] (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ)
    (b : m → ℝ) (c : n → ℝ) (x : n₁ → ℝ) (θ : ℝ) (p : (m → ℝ) × ℝ) :
    IsNormDualFeasible A B b c x θ p =
      (p ∈ UnifiedDualCone A c ∧ unifiedCutVal B b p x θ = 1) := (rfl)

@[simp] lemma isNormDualFeasible_iff [Fintype n₁] [Fintype m] {A : Matrix m n ℝ}
    {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {x : n₁ → ℝ} {θ : ℝ} {p : (m → ℝ) × ℝ} :
    IsNormDualFeasible A B b c x θ p ↔
      p ∈ UnifiedDualCone A c ∧ unifiedCutVal B b p x θ = 1 := Iff.rfl

/-- Farkas separation for the extended subproblem (`main_revision_arxiv.tex:1012-1020`,
`model_proof:EDSP`): `(x', θ')` admits no extended primal witness iff some `(π, π₀) ∈ Π^0` is
strictly violated. -/
theorem not_exists_extendedPrimalFeasible_iff_exists_violated_unifiedCut [Fintype n₁] [Fintype m]
    [Fintype n] (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n₁ → ℝ) (θ : ℝ) :
    (¬ ∃ y, IsExtendedPrimalFeasible A B b c x θ y) ↔
      ∃ p ∈ UnifiedDualCone A c, 0 < unifiedCutVal B b p x θ := by
  classical
  let D : Matrix (m ⊕ Unit ⊕ n) n ℝ := Matrix.of fun row j ↦ match row with
    | .inl i => -A i j
    | .inr (.inl ()) => c j
    | .inr (.inr j') => if j' = j then -1 else 0
  let d : m ⊕ Unit ⊕ n → ℝ := fun
    | .inl i => -(b - B *ᵥ x) i
    | .inr (.inl ()) => θ
    | .inr (.inr _) => 0
  have hPrimal : (∃ y, IsExtendedPrimalFeasible A B b c x θ y) ↔ ∃ y : n → ℝ, D *ᵥ y ≤ d := by
    constructor
    · rintro ⟨y, ⟨hA, hy0⟩, hcy⟩
      refine ⟨y, fun row ↦ ?_⟩
      cases row with
      | inl i =>
        have hi := hA i
        have hmul : (D *ᵥ y) (.inl i) = -(A *ᵥ y) i := by
          simp [D, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
        rw [hmul]; simp only [d, Pi.sub_apply] at hi ⊢; linarith
      | inr r => cases r with
        | inl u => cases u; simpa [D, d, Matrix.mulVec, dotProduct] using hcy
        | inr j =>
          have hmul : (D *ᵥ y) (.inr (.inr j)) = -y j := by simp [D, Matrix.mulVec, dotProduct]
          rw [hmul]; dsimp [d]; linarith [hy0 j]
    · rintro ⟨y, hDy⟩
      refine ⟨y, ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · have hi := hDy (.inl i)
        have hmul : (D *ᵥ y) (.inl i) = -(A *ᵥ y) i := by
          simp [D, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
        rw [hmul] at hi; simp only [d, Pi.sub_apply] at hi ⊢; linarith
      · have hj := hDy (.inr (.inr j))
        have hmul : (D *ᵥ y) (.inr (.inr j)) = -y j := by simp [D, Matrix.mulVec, dotProduct]
        rw [hmul] at hj; dsimp [d] at hj; linarith
      · simpa [D, d, Matrix.mulVec, dotProduct] using hDy (.inr (.inl ()))
  rw [hPrimal, Matrix.exists_mulVec_le_iff_not_exists_dual, not_not]
  constructor
  · rintro ⟨w, hw0, hDw, hwd⟩
    let π : m → ℝ := fun i ↦ w (.inl i)
    let π₀ : ℝ := w (.inr (.inl ()))
    refine ⟨(π, π₀), ?_, ?_⟩
    · rw [mem_unifiedDualCone_iff]
      refine ⟨fun i ↦ hw0 (.inl i), hw0 (.inr (.inl ())), fun j ↦ ?_⟩
      have hDj : (Dᵀ *ᵥ w) j = -(Aᵀ *ᵥ π) j + π₀ * c j - w (.inr (.inr j)) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [Matrix.transpose_apply, D, Matrix.of_apply, Fintype.sum_unique,
          neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        have hsum : ∑ i : m, A i j * w (.inl i) = (Aᵀ *ᵥ π) j := by
          simp [Matrix.mulVec, dotProduct, π]
        rw [hsum]; ring
      have hzero : (Dᵀ *ᵥ w) j = 0 := congrFun hDw j
      have hs : 0 ≤ w (.inr (.inr j)) := hw0 (.inr (.inr j))
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
    · have hdot : w ⬝ᵥ d = -unifiedCutVal B b (π, π₀) x θ := by
        rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [d, Fintype.sum_unique, mul_zero, Finset.sum_const_zero, add_zero, mul_neg,
          Finset.sum_neg_distrib, unifiedCutVal_def, dotProduct, π, π₀]
        have hcomm : ∑ i : m, w (.inl i) * (b - B *ᵥ x) i =
            ∑ i : m, (b - B *ᵥ x) i * w (.inl i) :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hcomm]; ring
      linarith
  · rintro ⟨⟨π, π₀⟩, hcone, hviol⟩
    rw [mem_unifiedDualCone_iff] at hcone
    let w : m ⊕ Unit ⊕ n → ℝ := fun
      | .inl i => π i
      | .inr (.inl ()) => π₀
      | .inr (.inr j) => π₀ * c j - (Aᵀ *ᵥ π) j
    refine ⟨w, ?_, ?_, ?_⟩
    · rintro (i | ⟨⟨⟩ | j⟩)
      · exact hcone.1 i
      · exact hcone.2.1
      · have hj := hcone.2.2 j
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        dsimp [w]; linarith
    · ext j
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Matrix.transpose_apply, D, Matrix.of_apply, Fintype.sum_unique, neg_mul,
        Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Pi.zero_apply, w]
      have hsum : ∑ i : m, A i j * π i = (Aᵀ *ᵥ π) j := by simp [Matrix.mulVec, dotProduct]
      rw [hsum]; ring
    · rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [d, w, Fintype.sum_unique, mul_zero, Finset.sum_const_zero, add_zero, mul_neg,
        Finset.sum_neg_distrib]
      rw [unifiedCutVal_def, dotProduct] at hviol
      have hcomm : ∑ i : m, π i * (b - B *ᵥ x) i = ∑ i : m, (b - B *ᵥ x) i * π i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]; linarith

/-- Equivalence between extended primal infeasibility and violation-normalized dual feasibility
(`main_revision_arxiv.tex:1012-1020, 1034-1045`). -/
theorem not_exists_extendedPrimalFeasible_iff_exists_normDualFeasible [Fintype n₁] [Fintype m]
    [Fintype n] (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ) (b : m → ℝ) (c : n → ℝ)
    (x : n₁ → ℝ) (θ : ℝ) :
    (¬ ∃ y, IsExtendedPrimalFeasible A B b c x θ y) ↔
      ∃ p, IsNormDualFeasible A B b c x θ p := by
  rw [not_exists_extendedPrimalFeasible_iff_exists_violated_unifiedCut]
  constructor
  · rintro ⟨p, hp, hpos⟩
    refine ⟨(unifiedCutVal B b p x θ)⁻¹ • p,
      smul_mem_unifiedDualCone (inv_pos.mpr hpos).le hp, ?_⟩
    rw [unifiedCutVal_smul, inv_mul_cancel₀ hpos.ne']
  · rintro ⟨p, hp, h1⟩
    exact ⟨p, hp, by linarith⟩

/-- Epigraphic Benders master characterization (`model_proof:EMP`,
`main_revision_arxiv.tex:1012-1031`): `(x, θ)` admits an extended primal witness iff it satisfies
every unified Benders cut. -/
theorem exists_extendedPrimalFeasible_iff_forall_unifiedCut [Fintype n₁] [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ) (b : m → ℝ) (c : n → ℝ) (x : n₁ → ℝ) (θ : ℝ) :
    (∃ y, IsExtendedPrimalFeasible A B b c x θ y) ↔
      ∀ p ∈ UnifiedDualCone A c, SatisfiesUnifiedCut B b p x θ := by
  rw [← not_iff_not, not_exists_extendedPrimalFeasible_iff_exists_violated_unifiedCut]
  simp only [SatisfiesUnifiedCut, not_forall, not_le, exists_prop]

/-! #### Magnanti–Wong (MW) Cuts and Core Points (`main_revision_arxiv.tex:1048`) -/

/-- Cut dominance on master domain `X`: `π₂` dominates `π₁`
(`main_revision_arxiv.tex:1048`). -/
def IsCutDominated [Fintype n₁] [Fintype m] (X : Set (n₁ → ℝ)) (B : Matrix m n₁ ℝ) (b : m → ℝ)
    (π₁ π₂ : m → ℝ) : Prop :=
  (∀ x ∈ X, (b - B *ᵥ x) ⬝ᵥ π₁ ≤ (b - B *ᵥ x) ⬝ᵥ π₂) ∧
    ∃ x ∈ X, (b - B *ᵥ x) ⬝ᵥ π₁ < (b - B *ᵥ x) ⬝ᵥ π₂

lemma isCutDominated_def [Fintype n₁] [Fintype m] (X : Set (n₁ → ℝ)) (B : Matrix m n₁ ℝ)
    (b : m → ℝ) (π₁ π₂ : m → ℝ) :
    IsCutDominated X B b π₁ π₂ =
      ((∀ x ∈ X, (b - B *ᵥ x) ⬝ᵥ π₁ ≤ (b - B *ᵥ x) ⬝ᵥ π₂) ∧
        ∃ x ∈ X, (b - B *ᵥ x) ⬝ᵥ π₁ < (b - B *ᵥ x) ⬝ᵥ π₂) := (rfl)

@[simp] lemma isCutDominated_iff [Fintype n₁] [Fintype m] {X : Set (n₁ → ℝ)} {B : Matrix m n₁ ℝ}
    {b : m → ℝ} {π₁ π₂ : m → ℝ} :
    IsCutDominated X B b π₁ π₂ ↔
      (∀ x ∈ X, (b - B *ᵥ x) ⬝ᵥ π₁ ≤ (b - B *ᵥ x) ⬝ᵥ π₂) ∧
        ∃ x ∈ X, (b - B *ᵥ x) ⬝ᵥ π₁ < (b - B *ᵥ x) ⬝ᵥ π₂ := Iff.rfl

/-- Pareto-optimal (nondominated) optimality cut in `Π_std` over master domain `X`. -/
def IsParetoOptimalCut [Fintype n₁] [Fintype m] (X : Set (n₁ → ℝ)) (A : Matrix m n ℝ)
    (B : Matrix m n₁ ℝ) (b : m → ℝ) (c : n → ℝ) (π : m → ℝ) : Prop :=
  π ∈ Optimization.ineqDualPolyhedron A c ∧
    ∀ π' ∈ Optimization.ineqDualPolyhedron A c, ¬ IsCutDominated X B b π π'

lemma isParetoOptimalCut_def [Fintype n₁] [Fintype m] (X : Set (n₁ → ℝ)) (A : Matrix m n ℝ)
    (B : Matrix m n₁ ℝ) (b : m → ℝ) (c : n → ℝ) (π : m → ℝ) :
    IsParetoOptimalCut X A B b c π =
      (π ∈ Optimization.ineqDualPolyhedron A c ∧
        ∀ π' ∈ Optimization.ineqDualPolyhedron A c, ¬ IsCutDominated X B b π π') := (rfl)

@[simp] lemma isParetoOptimalCut_iff [Fintype n₁] [Fintype m] {X : Set (n₁ → ℝ)}
    {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {π : m → ℝ} :
    IsParetoOptimalCut X A B b c π ↔
      π ∈ Optimization.ineqDualPolyhedron A c ∧
        ∀ π' ∈ Optimization.ineqDualPolyhedron A c, ¬ IsCutDominated X B b π π' := Iff.rfl

/-- Optimality in the Magnanti–Wong separation problem (`main_revision_arxiv.tex:1048`) at master
point `x'` and guiding point `x₀`. -/
def IsMWOptimal [Fintype n₁] [Fintype m] (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ) (b : m → ℝ)
    (c : n → ℝ) (x₀ x' : n₁ → ℝ) (π : m → ℝ) : Prop :=
  LinearProgramming.IsIneqDualOptimal A (b - B *ᵥ x') c π ∧
    ∀ π' ∈ Optimization.ineqDualPolyhedron A c,
      (b - B *ᵥ x') ⬝ᵥ π' = (b - B *ᵥ x') ⬝ᵥ π →
        (b - B *ᵥ x₀) ⬝ᵥ π' ≤ (b - B *ᵥ x₀) ⬝ᵥ π

lemma isMWOptimal_def [Fintype n₁] [Fintype m] (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ)
    (b : m → ℝ) (c : n → ℝ) (x₀ x' : n₁ → ℝ) (π : m → ℝ) :
    IsMWOptimal A B b c x₀ x' π =
      (LinearProgramming.IsIneqDualOptimal A (b - B *ᵥ x') c π ∧
        ∀ π' ∈ Optimization.ineqDualPolyhedron A c,
          (b - B *ᵥ x') ⬝ᵥ π' = (b - B *ᵥ x') ⬝ᵥ π →
            (b - B *ᵥ x₀) ⬝ᵥ π' ≤ (b - B *ᵥ x₀) ⬝ᵥ π) := (rfl)

@[simp] lemma isMWOptimal_iff [Fintype n₁] [Fintype m] {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ}
    {b : m → ℝ} {c : n → ℝ} {x₀ x' : n₁ → ℝ} {π : m → ℝ} :
    IsMWOptimal A B b c x₀ x' π ↔
      LinearProgramming.IsIneqDualOptimal A (b - B *ᵥ x') c π ∧
        ∀ π' ∈ Optimization.ineqDualPolyhedron A c,
          (b - B *ᵥ x') ⬝ᵥ π' = (b - B *ᵥ x') ⬝ᵥ π →
            (b - B *ᵥ x₀) ⬝ᵥ π' ≤ (b - B *ᵥ x₀) ⬝ᵥ π := Iff.rfl

/-- Every core point `x₀ ∈ intrinsicInterior ℝ (convexHull ℝ X)` can be written as a strict
convex combination of any `x₁ ∈ X` and another point `x₂ ∈ convexHull ℝ X`. -/
theorem exists_convex_decomp_of_mem_intrinsicInterior {X : Set (n₁ → ℝ)} {x₀ x₁ : n₁ → ℝ}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ (convexHull ℝ X)) (hx₁ : x₁ ∈ X) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ x₂ ∈ convexHull ℝ X, x₀ = α • x₁ + (1 - α) • x₂ := by
  obtain ⟨y, hyInt, rfl⟩ := mem_intrinsicInterior.mp hx₀
  have hx₁span : x₁ ∈ affineSpan ℝ (convexHull ℝ X) :=
    subset_affineSpan ℝ _ (subset_convexHull ℝ X hx₁)
  let g : ℝ → affineSpan ℝ (convexHull ℝ X) := fun t ↦
    ⟨AffineMap.lineMap x₁ (y : n₁ → ℝ) (1 + t), AffineMap.lineMap_mem (1 + t) hx₁span y.2⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    simp_rw [AffineMap.lineMap_apply_module]
    fun_prop
  have hg0 : g 0 = y := by ext j; simp [g, AffineMap.lineMap_apply_module]
  have hnhds : g ⁻¹' ((↑) ⁻¹' convexHull ℝ X) ∈ nhds (0 : ℝ) := by
    have hmem : ((↑) ⁻¹' convexHull ℝ X : Set (affineSpan ℝ (convexHull ℝ X))) ∈ nhds y :=
      mem_interior_iff_mem_nhds.mp hyInt
    rw [← hg0] at hmem
    exact hg_cont.continuousAt.preimage_mem_nhds hmem
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
  let t : ℝ := δ / 2
  have htpos : 0 < t := half_pos hδpos
  have htmem : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]
    dsimp only [t]; linarith
  refine ⟨t / (1 + t), ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩,
    (g t : n₁ → ℝ), hδ htmem, ?_⟩
  ext j
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  simp only [g, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [h1t]
  ring

/-- Magnanti–Wong theorem (`main_revision_arxiv.tex:1048`): if `x₀` is a core point in
`intrinsicInterior ℝ (convexHull ℝ X)` and `π` is MW-optimal at `x' ∈ X`, then `π` is
Pareto-optimal among all dual-feasible cuts in `ineqDualPolyhedron A c`. -/
theorem isParetoOptimalCut_of_isMWOptimal [Fintype n₁] [Fintype m] {X : Set (n₁ → ℝ)}
    {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ} {x₀ x' : n₁ → ℝ} {π : m → ℝ}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ (convexHull ℝ X)) (hx' : x' ∈ X)
    (hMW : IsMWOptimal A B b c x₀ x' π) :
    IsParetoOptimalCut X A B b c π := by
  refine ⟨hMW.1.isIneqDualFeasible, fun π' hπ' ⟨hle, x₁, hx₁, hlt⟩ ↦ ?_⟩
  have heq : (b - B *ᵥ x') ⬝ᵥ π' = (b - B *ᵥ x') ⬝ᵥ π :=
    le_antisymm (hMW.1.dotProduct_le hπ') (hle x' hx')
  have hMW0 : (b - B *ᵥ x₀) ⬝ᵥ π' ≤ (b - B *ᵥ x₀) ⬝ᵥ π := hMW.2 π' hπ' heq
  obtain ⟨α, ⟨hα0, hα1⟩, x₂, hx₂, hx₀eq⟩ :=
    exists_convex_decomp_of_mem_intrinsicInterior hx₀ hx₁
  have haff : ∀ (u v : n₁ → ℝ) (a b' : ℝ), a + b' = 1 → ∀ w : m → ℝ,
      (b - B *ᵥ (a • u + b' • v)) ⬝ᵥ w =
        a * ((b - B *ᵥ u) ⬝ᵥ w) + b' * ((b - B *ᵥ v) ⬝ᵥ w) := fun u v a b' hab w ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hv : b - (a • (B *ᵥ u) + b' • (B *ᵥ v)) =
        a • (b - B *ᵥ u) + b' • (b - B *ᵥ v) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc b i - (a * (B *ᵥ u) i + b' * (B *ᵥ v) i)
          = (a + b') * b i - (a * (B *ᵥ u) i + b' * (B *ᵥ v) i) := by rw [hab, one_mul]
        _ = a * (b i - (B *ᵥ u) i) + b' * (b i - (B *ᵥ v) i) := by ring
    rw [hv, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hcvx : Convex ℝ {x : n₁ → ℝ | (b - B *ᵥ x) ⬝ᵥ π ≤ (b - B *ᵥ x) ⬝ᵥ π'} := by
    intro u hu v hv a b' ha hb hab
    change (b - B *ᵥ (a • u + b' • v)) ⬝ᵥ π ≤ (b - B *ᵥ (a • u + b' • v)) ⬝ᵥ π'
    rw [haff u v a b' hab π, haff u v a b' hab π']
    exact add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  have h2le : (b - B *ᵥ x₂) ⬝ᵥ π ≤ (b - B *ᵥ x₂) ⬝ᵥ π' :=
    convexHull_min (show X ⊆ {x : n₁ → ℝ | (b - B *ᵥ x) ⬝ᵥ π ≤ (b - B *ᵥ x) ⬝ᵥ π'} from hle)
      hcvx hx₂
  rw [hx₀eq, haff x₁ x₂ α (1 - α) (by ring) π, haff x₁ x₂ α (1 - α) (by ring) π'] at hMW0
  have h1lt : α * ((b - B *ᵥ x₁) ⬝ᵥ π) < α * ((b - B *ᵥ x₁) ⬝ᵥ π') :=
    mul_lt_mul_of_pos_left hlt hα0
  have h2mul : (1 - α) * ((b - B *ᵥ x₂) ⬝ᵥ π) ≤ (1 - α) * ((b - B *ᵥ x₂) ⬝ᵥ π') :=
    mul_le_mul_of_nonneg_left h2le (by linarith)
  linarith

/-! #### Unified Cut Selection, MIS, and `ℓ_q` Cuts (`main_revision_arxiv.tex:1034-1048`) -/

/-- Feasible set `\{ p ∈ \Pi^0 : h(p) = 1 \}` of the unified cut-selection problem
(`model_proof:select`, `main_revision_arxiv.tex:1039-1045`). -/
def UnifiedCutSelFeasible [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (h : (m → ℝ) × ℝ → ℝ) :
    Set ((m → ℝ) × ℝ) :=
  {p ∈ UnifiedDualCone A c | h p = 1}

lemma unifiedCutSelFeasible_def [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ)
    (h : (m → ℝ) × ℝ → ℝ) :
    UnifiedCutSelFeasible A c h = {p ∈ UnifiedDualCone A c | h p = 1} := (rfl)

@[simp] lemma mem_unifiedCutSelFeasible_iff [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ}
    {h : (m → ℝ) × ℝ → ℝ} {p : (m → ℝ) × ℝ} :
    p ∈ UnifiedCutSelFeasible A c h ↔ p ∈ UnifiedDualCone A c ∧ h p = 1 := Iff.rfl

/-- Row support `S(B) = \{ i : \exists j, B_{ij} \ne 0 \}` of matrix `B`
(`main_revision_arxiv.tex:1048`). -/
noncomputable def rowSupport [Fintype m] (B : Matrix m n₁ ℝ) : Finset m := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ j : n₁, B i j ≠ 0

lemma rowSupport_def [Fintype m] (B : Matrix m n₁ ℝ) :
    rowSupport B = (by classical exact Finset.univ.filter fun i ↦ ∃ j : n₁, B i j ≠ 0) := (rfl)

lemma mem_rowSupport_iff [Fintype m] {B : Matrix m n₁ ℝ} {i : m} :
    i ∈ rowSupport B ↔ ∃ j : n₁, B i j ≠ 0 := by
  classical simp [rowSupport_def]

/-- Minimal infeasible subsystem (MIS) normalization `h_{MIS}(π, π₀) = π₀ + ∑_{i ∈ S(B)} π_i`
(`main_revision_arxiv.tex:1048`, in the nonnegative dual cone `\Pi^0`). -/
noncomputable def misNorm [Fintype m] (B : Matrix m n₁ ℝ) (p : (m → ℝ) × ℝ) : ℝ :=
  p.2 + ∑ i ∈ rowSupport B, p.1 i

lemma misNorm_def [Fintype m] (B : Matrix m n₁ ℝ) (p : (m → ℝ) × ℝ) :
    misNorm B p = p.2 + ∑ i ∈ rowSupport B, p.1 i := (rfl)

lemma misNorm_nonneg [Fintype m] {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {c : n → ℝ}
    {p : (m → ℝ) × ℝ} (hp : p ∈ UnifiedDualCone A c) : 0 ≤ misNorm B p :=
  add_nonneg hp.2.1 (Finset.sum_nonneg fun i _ ↦ hp.1 i)

lemma misNorm_smul [Fintype m] (B : Matrix m n₁ ℝ) (t : ℝ) (p : (m → ℝ) × ℝ) :
    misNorm B (t • p) = t * misNorm B p := by
  simp only [misNorm_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]; ring

/-- Deepest-cut `\ell_q` normalization `h_{\ell_q}(π, π₀) = ‖(π₀, Bᵀ π)‖_q` for `q ≥ 1`
(`main_revision_arxiv.tex:1048`). -/
noncomputable def lqNorm [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (q : ℝ)
    (p : (m → ℝ) × ℝ) : ℝ :=
  (|p.2| ^ q + ∑ j : n₁, |(Bᵀ *ᵥ p.1) j| ^ q) ^ (1 / q)

lemma lqNorm_def [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (q : ℝ) (p : (m → ℝ) × ℝ) :
    lqNorm B q p = (|p.2| ^ q + ∑ j : n₁, |(Bᵀ *ᵥ p.1) j| ^ q) ^ (1 / q) := (rfl)

lemma lqNorm_nonneg [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) (q : ℝ) (p : (m → ℝ) × ℝ) :
    0 ≤ lqNorm B q p :=
  Real.rpow_nonneg
    (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) _

lemma lqNorm_smul [Fintype n₁] [Fintype m] (B : Matrix m n₁ ℝ) {q t : ℝ} (hq : 0 < q)
    (ht : 0 ≤ t) (p : (m → ℝ) × ℝ) :
    lqNorm B q (t • p) = t * lqNorm B q p := by
  rw [lqNorm_def, lqNorm_def]
  have hsum : |t * p.2| ^ q + ∑ j : n₁, |(Bᵀ *ᵥ (t • p.1)) j| ^ q =
      t ^ q * (|p.2| ^ q + ∑ j : n₁, |(Bᵀ *ᵥ p.1) j| ^ q) := by
    rw [abs_mul, abs_of_nonneg ht, Real.mul_rpow ht (abs_nonneg _), mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht,
      Real.mul_rpow ht (abs_nonneg _)]
  have hbase : 0 ≤ |p.2| ^ q + ∑ j : n₁, |(Bᵀ *ᵥ p.1) j| ^ q :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg ht q) hbase, ← Real.rpow_mul ht,
    mul_one_div_cancel hq.ne', Real.rpow_one]

end GenericBendersCuts

/-! ### Section 2: Closest Cuts & Conforti–Wolsey Deepest Cuts (Proposition 4.3) -/

section ClosestDeepest

variable {n₁ m n : Type*} [Fintype n₁] [Fintype m]

/-- A guiding point `(x₀, θ₀)` satisfies all unified Benders cuts
(`main_revision_arxiv.tex:558, 1050`). -/
def IsGuidingPoint (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ) (b : m → ℝ) (c : n → ℝ)
    (x₀ : n₁ → ℝ) (θ₀ : ℝ) : Prop :=
  ∀ p ∈ UnifiedDualCone A c, unifiedCutVal B b p x₀ θ₀ ≤ 0

lemma isGuidingPoint_def (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ) (b : m → ℝ) (c : n → ℝ)
    (x₀ : n₁ → ℝ) (θ₀ : ℝ) :
    IsGuidingPoint A B b c x₀ θ₀ =
      (∀ p ∈ UnifiedDualCone A c, unifiedCutVal B b p x₀ θ₀ ≤ 0) := (rfl)

@[simp] lemma isGuidingPoint_iff {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ}
    {x₀ : n₁ → ℝ} {θ₀ : ℝ} :
    IsGuidingPoint A B b c x₀ θ₀ ↔
      ∀ p ∈ UnifiedDualCone A c, unifiedCutVal B b p x₀ θ₀ ≤ 0 := Iff.rfl

lemma isGuidingPoint_of_extendedPrimalFeasible [Fintype n] {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ}
    {b : m → ℝ} {c : n → ℝ} {x₀ : n₁ → ℝ} {θ₀ : ℝ}
    (h : ∃ y, IsExtendedPrimalFeasible A B b c x₀ θ₀ y) :
    IsGuidingPoint A B b c x₀ θ₀ :=
  fun _ hp ↦ unifiedCut_sound_of_feasible hp h.choose_spec

lemma isGuidingPoint_of_bendersSubVal_le [Fintype n] {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ}
    {b : m → ℝ} {c : n → ℝ} {x₀ : n₁ → ℝ} {θ₀ : ℝ}
    (h : bendersSubVal A B b c x₀ ≤ (θ₀ : EReal)) :
    IsGuidingPoint A B b c x₀ θ₀ :=
  fun _ hp ↦ unifiedCut_sound_of_bendersSubVal_le hp h

/-- Closest-cut normalization function `h_{CC}(π, π₀)`
(`model:closest_cut:norm`, `main_revision_arxiv.tex:567`). -/
def hCC (B : Matrix m n₁ ℝ) (b : m → ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ)
    (x' : n₁ → ℝ) (θ' : ℝ) (p : (m → ℝ) × ℝ) : ℝ :=
  unifiedCutVal B b p x' θ' - unifiedCutVal B b p x₀ θ₀

lemma hCC_def (B : Matrix m n₁ ℝ) (b : m → ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ)
    (x' : n₁ → ℝ) (θ' : ℝ) (p : (m → ℝ) × ℝ) :
    hCC B b x₀ θ₀ x' θ' p = unifiedCutVal B b p x' θ' - unifiedCutVal B b p x₀ θ₀ := (rfl)

/-- Conforti–Wolsey pseudonorm `h_{CW}(π, π₀) = π ⬝ᵥ B(x₀ - x') + π₀(θ₀ - θ')`
(`main_revision_arxiv.tex:1050`). -/
def hCW (B : Matrix m n₁ ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ) (x' : n₁ → ℝ) (θ' : ℝ)
    (p : (m → ℝ) × ℝ) : ℝ :=
  p.1 ⬝ᵥ (B *ᵥ (x₀ - x')) + p.2 * (θ₀ - θ')

lemma hCW_def (B : Matrix m n₁ ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ) (x' : n₁ → ℝ) (θ' : ℝ)
    (p : (m → ℝ) × ℝ) :
    hCW B x₀ θ₀ x' θ' p = p.1 ⬝ᵥ (B *ᵥ (x₀ - x')) + p.2 * (θ₀ - θ') := (rfl)

/-- Exact identity `h_{CC} = h_{CW}` (`main_revision_arxiv.tex:567, 1050`). -/
theorem hCC_eq_hCW (B : Matrix m n₁ ℝ) (b : m → ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ)
    (x' : n₁ → ℝ) (θ' : ℝ) (p : (m → ℝ) × ℝ) :
    hCC B b x₀ θ₀ x' θ' p = hCW B x₀ θ₀ x' θ' p := by
  rw [hCC_def, hCW_def, unifiedCutVal_def, unifiedCutVal_def, Matrix.mulVec_sub]
  have hdot : (b - B *ᵥ x') ⬝ᵥ p.1 - (b - B *ᵥ x₀) ⬝ᵥ p.1 = p.1 ⬝ᵥ (B *ᵥ x₀ - B *ᵥ x') := by
    rw [← sub_dotProduct, dotProduct_comm]; congr 1; ext i; simp [Pi.sub_apply]
  linarith

lemma hCW_smul (B : Matrix m n₁ ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ) (x' : n₁ → ℝ) (θ' : ℝ)
    (t : ℝ) (p : (m → ℝ) × ℝ) :
    hCW B x₀ θ₀ x' θ' (t • p) = t * hCW B x₀ θ₀ x' θ' p := by
  simp only [hCW_def, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

@[simp] lemma hCW_zero (B : Matrix m n₁ ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ) (x' : n₁ → ℝ) (θ' : ℝ) :
    hCW B x₀ θ₀ x' θ' 0 = 0 := by simp [hCW_def]

lemma unifiedCutVal_le_hCW {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ}
    {x₀ : n₁ → ℝ} {θ₀ : ℝ} {x' : n₁ → ℝ} {θ' : ℝ} {p : (m → ℝ) × ℝ}
    (hG : IsGuidingPoint A B b c x₀ θ₀) (hp : p ∈ UnifiedDualCone A c) :
    unifiedCutVal B b p x' θ' ≤ hCW B x₀ θ₀ x' θ' p := by
  have heq := hCC_eq_hCW B b x₀ θ₀ x' θ' p
  rw [hCC_def] at heq
  linarith [hG p hp]

/-- Intersection parameter `\beta` along the ray from `(x₀, θ₀)` to `(x', θ')`
(`model_proof:CC`, `main_revision_arxiv.tex:1052-1061`). -/
noncomputable def ccBeta (B : Matrix m n₁ ℝ) (b : m → ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ)
    (x' : n₁ → ℝ) (θ' : ℝ) (p : (m → ℝ) × ℝ) : ℝ :=
  (-unifiedCutVal B b p x₀ θ₀) / hCW B x₀ θ₀ x' θ' p

lemma ccBeta_def (B : Matrix m n₁ ℝ) (b : m → ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ)
    (x' : n₁ → ℝ) (θ' : ℝ) (p : (m → ℝ) × ℝ) :
    ccBeta B b x₀ θ₀ x' θ' p = (-unifiedCutVal B b p x₀ θ₀) / hCW B x₀ θ₀ x' θ' p := (rfl)

/-- Affine evaluation of `unifiedCutVal` along `(x(β), θ(β)) = (x₀, θ₀) + β(x' - x₀, θ' - θ₀)`. -/
theorem unifiedCutVal_line (B : Matrix m n₁ ℝ) (b : m → ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ)
    (x' : n₁ → ℝ) (θ' : ℝ) (p : (m → ℝ) × ℝ) (β : ℝ) :
    unifiedCutVal B b p (x₀ + β • (x' - x₀)) (θ₀ + β * (θ' - θ₀)) =
      unifiedCutVal B b p x₀ θ₀ + β * hCW B x₀ θ₀ x' θ' p := by
  rw [unifiedCutVal_def, unifiedCutVal_def, hCW_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_sub, Matrix.mulVec_sub]
  have hsub : (b - (B *ᵥ x₀ + β • (B *ᵥ x' - B *ᵥ x₀))) ⬝ᵥ p.1 =
      (b - B *ᵥ x₀) ⬝ᵥ p.1 + β * (p.1 ⬝ᵥ (B *ᵥ x₀ - B *ᵥ x')) := by
    have hv : b - (B *ᵥ x₀ + β • (B *ᵥ x' - B *ᵥ x₀)) =
        (b - B *ᵥ x₀) + β • (B *ᵥ x₀ - B *ᵥ x') := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hv, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (B *ᵥ x₀ - B *ᵥ x') p.1]
  linarith

/-- Line-intersection characterization (`model_proof:CC`, `main_revision_arxiv.tex:1052-1061`). -/
theorem cc_intersect_iff (B : Matrix m n₁ ℝ) (b : m → ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ)
    (x' : n₁ → ℝ) (θ' : ℝ) (p : (m → ℝ) × ℝ) (β : ℝ) :
    unifiedCutVal B b p (x₀ + β • (x' - x₀)) (θ₀ + β * (θ' - θ₀)) = 0 ↔
      β * hCW B x₀ θ₀ x' θ' p = -unifiedCutVal B b p x₀ θ₀ := by
  rw [unifiedCutVal_line]; constructor <;> intro h <;> linarith

/-- Complement identity `1 - β = viol / h_{CW}` whenever `h_{CW} ≠ 0`
(`model_proof:CC2`, `main_revision_arxiv.tex:1063, 1071-1076`). -/
theorem one_sub_ccBeta_eq (B : Matrix m n₁ ℝ) (b : m → ℝ) (x₀ : n₁ → ℝ) (θ₀ : ℝ)
    (x' : n₁ → ℝ) (θ' : ℝ) {p : (m → ℝ) × ℝ} (hd : hCW B x₀ θ₀ x' θ' p ≠ 0) :
    1 - ccBeta B b x₀ θ₀ x' θ' p = unifiedCutVal B b p x' θ' / hCW B x₀ θ₀ x' θ' p := by
  have heq := hCC_eq_hCW B b x₀ θ₀ x' θ' p
  rw [hCC_def] at heq; rw [ccBeta_def]; field_simp [hd]; linarith

section CutSelectionProblems

variable (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ) (b : m → ℝ) (c : n → ℝ)
  (x₀ : n₁ → ℝ) (θ₀ : ℝ) (x' : n₁ → ℝ) (θ' : ℝ)

/-- Feasible set of `(CC)`/`(CC2)`: `p ∈ \Pi^0` with `h_{CW}(p) > 0`
(`model_proof:CC:con`, `main_revision_arxiv.tex:1059`). -/
def CCFeasible : Set ((m → ℝ) × ℝ) := {p ∈ UnifiedDualCone A c | 0 < hCW B x₀ θ₀ x' θ' p}

lemma ccFeasible_def :
    CCFeasible A B c x₀ θ₀ x' θ' = {p ∈ UnifiedDualCone A c | 0 < hCW B x₀ θ₀ x' θ' p} := (rfl)

/-- Feasible set of `(CC3)`: `p ∈ \Pi^0` with `h_{CW}(p) = 1`
(`model_proof:select`, `main_revision_arxiv.tex:1079`). -/
def CC3Feasible : Set ((m → ℝ) × ℝ) := {p ∈ UnifiedDualCone A c | hCW B x₀ θ₀ x' θ' p = 1}

lemma cc3Feasible_def :
    CC3Feasible A B c x₀ θ₀ x' θ' = {p ∈ UnifiedDualCone A c | hCW B x₀ θ₀ x' θ' p = 1} := (rfl)

/-- Feasible set of `(CW)`: `p ∈ \Pi^0` with `h_{CW}(p) ≤ 1`
(`model_proof:select`, `main_revision_arxiv.tex:1050, 1079`). -/
def CWFeasible : Set ((m → ℝ) × ℝ) := {p ∈ UnifiedDualCone A c | hCW B x₀ θ₀ x' θ' p ≤ 1}

lemma cwFeasible_def :
    CWFeasible A B c x₀ θ₀ x' θ' = {p ∈ UnifiedDualCone A c | hCW B x₀ θ₀ x' θ' p ≤ 1} := (rfl)

/-- Optimal value of `(CC)` (`model_proof:CC`): `inf β`. -/
noncomputable def ccVal : ℝ :=
  sInf (ccBeta B b x₀ θ₀ x' θ' '' CCFeasible A B c x₀ θ₀ x' θ')

lemma ccVal_def :
    ccVal A B b c x₀ θ₀ x' θ' =
      sInf (ccBeta B b x₀ θ₀ x' θ' '' CCFeasible A B c x₀ θ₀ x' θ') := (rfl)

/-- Optimal value of `(CC2)` (`model_proof:CC2`): `sup (1 - β)`. -/
noncomputable def cc2Val : ℝ :=
  sSup ((fun p ↦ 1 - ccBeta B b x₀ θ₀ x' θ' p) '' CCFeasible A B c x₀ θ₀ x' θ')

lemma cc2Val_def :
    cc2Val A B b c x₀ θ₀ x' θ' =
      sSup ((fun p ↦ 1 - ccBeta B b x₀ θ₀ x' θ' p) '' CCFeasible A B c x₀ θ₀ x' θ') := (rfl)

/-- Optimal value of `(CC3)` (`model_proof:select`, `main_revision_arxiv.tex:1079`): `sup viol`
over `h_{CW} = 1`. -/
noncomputable def cc3Val : ℝ :=
  sSup ((fun p ↦ unifiedCutVal B b p x' θ') '' CC3Feasible A B c x₀ θ₀ x' θ')

lemma cc3Val_def :
    cc3Val A B b c x₀ θ₀ x' θ' =
      sSup ((fun p ↦ unifiedCutVal B b p x' θ') '' CC3Feasible A B c x₀ θ₀ x' θ') := (rfl)

/-- Optimal value of `(CW)` (`model_proof:select`, `main_revision_arxiv.tex:1050, 1079`):
`sup viol` over `h_{CW} ≤ 1`. -/
noncomputable def cwVal : ℝ :=
  sSup ((fun p ↦ unifiedCutVal B b p x' θ') '' CWFeasible A B c x₀ θ₀ x' θ')

lemma cwVal_def :
    cwVal A B b c x₀ θ₀ x' θ' =
      sSup ((fun p ↦ unifiedCutVal B b p x' θ') '' CWFeasible A B c x₀ θ₀ x' θ') := (rfl)

/-- Optimality in `(CC)` (`model_proof:CC`). -/
def IsCCOptimal (p : (m → ℝ) × ℝ) : Prop :=
  p ∈ CCFeasible A B c x₀ θ₀ x' θ' ∧
    ∀ q ∈ CCFeasible A B c x₀ θ₀ x' θ', ccBeta B b x₀ θ₀ x' θ' p ≤ ccBeta B b x₀ θ₀ x' θ' q

lemma isCCOptimal_def (p : (m → ℝ) × ℝ) :
    IsCCOptimal A B b c x₀ θ₀ x' θ' p = (p ∈ CCFeasible A B c x₀ θ₀ x' θ' ∧
      ∀ q ∈ CCFeasible A B c x₀ θ₀ x' θ',
        ccBeta B b x₀ θ₀ x' θ' p ≤ ccBeta B b x₀ θ₀ x' θ' q) := (rfl)

/-- Optimality in `(CC2)` (`model_proof:CC2`). -/
def IsCC2Optimal (p : (m → ℝ) × ℝ) : Prop :=
  p ∈ CCFeasible A B c x₀ θ₀ x' θ' ∧
    ∀ q ∈ CCFeasible A B c x₀ θ₀ x' θ',
      1 - ccBeta B b x₀ θ₀ x' θ' q ≤ 1 - ccBeta B b x₀ θ₀ x' θ' p

lemma isCC2Optimal_def (p : (m → ℝ) × ℝ) :
    IsCC2Optimal A B b c x₀ θ₀ x' θ' p = (p ∈ CCFeasible A B c x₀ θ₀ x' θ' ∧
      ∀ q ∈ CCFeasible A B c x₀ θ₀ x' θ',
        1 - ccBeta B b x₀ θ₀ x' θ' q ≤ 1 - ccBeta B b x₀ θ₀ x' θ' p) := (rfl)

/-- Optimality in `(CC3)` (`model_proof:select`, `main_revision_arxiv.tex:1079`). -/
def IsCC3Optimal (p : (m → ℝ) × ℝ) : Prop :=
  p ∈ CC3Feasible A B c x₀ θ₀ x' θ' ∧
    ∀ q ∈ CC3Feasible A B c x₀ θ₀ x' θ', unifiedCutVal B b q x' θ' ≤ unifiedCutVal B b p x' θ'

lemma isCC3Optimal_def (p : (m → ℝ) × ℝ) :
    IsCC3Optimal A B b c x₀ θ₀ x' θ' p = (p ∈ CC3Feasible A B c x₀ θ₀ x' θ' ∧
      ∀ q ∈ CC3Feasible A B c x₀ θ₀ x' θ',
        unifiedCutVal B b q x' θ' ≤ unifiedCutVal B b p x' θ') := (rfl)

/-- Optimality in `(CW)` (`model_proof:select`, `main_revision_arxiv.tex:1050, 1079`). -/
def IsCWOptimal (p : (m → ℝ) × ℝ) : Prop :=
  p ∈ CWFeasible A B c x₀ θ₀ x' θ' ∧
    ∀ q ∈ CWFeasible A B c x₀ θ₀ x' θ', unifiedCutVal B b q x' θ' ≤ unifiedCutVal B b p x' θ'

lemma isCWOptimal_def (p : (m → ℝ) × ℝ) :
    IsCWOptimal A B b c x₀ θ₀ x' θ' p = (p ∈ CWFeasible A B c x₀ θ₀ x' θ' ∧
      ∀ q ∈ CWFeasible A B c x₀ θ₀ x' θ',
        unifiedCutVal B b q x' θ' ≤ unifiedCutVal B b p x' θ') := (rfl)

end CutSelectionProblems

@[simp] lemma mem_ccFeasible_iff {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {c : n → ℝ}
    {x₀ : n₁ → ℝ} {θ₀ : ℝ} {x' : n₁ → ℝ} {θ' : ℝ} {p : (m → ℝ) × ℝ} :
    p ∈ CCFeasible A B c x₀ θ₀ x' θ' ↔
      p ∈ UnifiedDualCone A c ∧ 0 < hCW B x₀ θ₀ x' θ' p := Iff.rfl

@[simp] lemma mem_cc3Feasible_iff {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {c : n → ℝ}
    {x₀ : n₁ → ℝ} {θ₀ : ℝ} {x' : n₁ → ℝ} {θ' : ℝ} {p : (m → ℝ) × ℝ} :
    p ∈ CC3Feasible A B c x₀ θ₀ x' θ' ↔
      p ∈ UnifiedDualCone A c ∧ hCW B x₀ θ₀ x' θ' p = 1 := Iff.rfl

@[simp] lemma mem_cwFeasible_iff {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {c : n → ℝ}
    {x₀ : n₁ → ℝ} {θ₀ : ℝ} {x' : n₁ → ℝ} {θ' : ℝ} {p : (m → ℝ) × ℝ} :
    p ∈ CWFeasible A B c x₀ θ₀ x' θ' ↔
      p ∈ UnifiedDualCone A c ∧ hCW B x₀ θ₀ x' θ' p ≤ 1 := Iff.rfl

@[simp] lemma isCCOptimal_iff {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ}
    {x₀ : n₁ → ℝ} {θ₀ : ℝ} {x' : n₁ → ℝ} {θ' : ℝ} {p : (m → ℝ) × ℝ} :
    IsCCOptimal A B b c x₀ θ₀ x' θ' p ↔ p ∈ CCFeasible A B c x₀ θ₀ x' θ' ∧
      ∀ q ∈ CCFeasible A B c x₀ θ₀ x' θ',
        ccBeta B b x₀ θ₀ x' θ' p ≤ ccBeta B b x₀ θ₀ x' θ' q := Iff.rfl

@[simp] lemma isCC2Optimal_iff {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ}
    {x₀ : n₁ → ℝ} {θ₀ : ℝ} {x' : n₁ → ℝ} {θ' : ℝ} {p : (m → ℝ) × ℝ} :
    IsCC2Optimal A B b c x₀ θ₀ x' θ' p ↔ p ∈ CCFeasible A B c x₀ θ₀ x' θ' ∧
      ∀ q ∈ CCFeasible A B c x₀ θ₀ x' θ',
        1 - ccBeta B b x₀ θ₀ x' θ' q ≤ 1 - ccBeta B b x₀ θ₀ x' θ' p := Iff.rfl

@[simp] lemma isCC3Optimal_iff {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ}
    {x₀ : n₁ → ℝ} {θ₀ : ℝ} {x' : n₁ → ℝ} {θ' : ℝ} {p : (m → ℝ) × ℝ} :
    IsCC3Optimal A B b c x₀ θ₀ x' θ' p ↔ p ∈ CC3Feasible A B c x₀ θ₀ x' θ' ∧
      ∀ q ∈ CC3Feasible A B c x₀ θ₀ x' θ',
        unifiedCutVal B b q x' θ' ≤ unifiedCutVal B b p x' θ' := Iff.rfl

@[simp] lemma isCWOptimal_iff {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ}
    {x₀ : n₁ → ℝ} {θ₀ : ℝ} {x' : n₁ → ℝ} {θ' : ℝ} {p : (m → ℝ) × ℝ} :
    IsCWOptimal A B b c x₀ θ₀ x' θ' p ↔ p ∈ CWFeasible A B c x₀ θ₀ x' θ' ∧
      ∀ q ∈ CWFeasible A B c x₀ θ₀ x' θ',
        unifiedCutVal B b q x' θ' ≤ unifiedCutVal B b p x' θ' := Iff.rfl

/-- Positive homogeneity identifies the objective images of `(CC2)` and `(CC3)`. -/
lemma cc2_image_eq_cc3_image (A : Matrix m n ℝ) (B : Matrix m n₁ ℝ) (b : m → ℝ) (c : n → ℝ)
    (x₀ : n₁ → ℝ) (θ₀ : ℝ) (x' : n₁ → ℝ) (θ' : ℝ) :
    ((fun p ↦ 1 - ccBeta B b x₀ θ₀ x' θ' p) '' CCFeasible A B c x₀ θ₀ x' θ') =
      ((fun p ↦ unifiedCutVal B b p x' θ') '' CC3Feasible A B c x₀ θ₀ x' θ') := by
  ext v
  constructor
  · rintro ⟨p, ⟨hp, hd⟩, rfl⟩
    refine ⟨(hCW B x₀ θ₀ x' θ' p)⁻¹ • p,
      ⟨smul_mem_unifiedDualCone (inv_pos.mpr hd).le hp,
        by rw [hCW_smul, inv_mul_cancel₀ hd.ne']⟩, ?_⟩
    dsimp only
    rw [unifiedCutVal_smul, one_sub_ccBeta_eq B b x₀ θ₀ x' θ' hd.ne', div_eq_inv_mul]
  · rintro ⟨p, ⟨hp, h1⟩, rfl⟩
    refine ⟨p, ⟨hp, by linarith⟩, ?_⟩
    dsimp only
    rw [one_sub_ccBeta_eq B b x₀ θ₀ x' θ' (by linarith), h1, div_one]

/-- **Proposition 4.3 (`main_revision_arxiv.tex:552-554, 1050-1080`)**:
For any guiding point `(x₀, θ₀)` satisfying all unified cuts and any violated point `(x', θ')`,
the closest cut formulations `(CC)`/`(CC2)`, the normalized closest cut formulation `(CC3)`, and
the Conforti–Wolsey deepest cut formulation `(CW)` are equivalent:
1. `0 < cwVal = cc3Val = cc2Val = 1 - ccVal ≤ 1`;
2. `IsCWOptimal ↔ IsCC3Optimal` (in particular, `h_{CW}(p) = 1` binds at every `CW`-optimum);
3. `IsCCOptimal ↔ IsCC2Optimal`, every `CC3`-optimum is `CC`-optimal, and rescaling any
   `CC`-optimum by `(h_{CW}(p))⁻¹` yields a `CC3`- and `CW`-optimum. -/
theorem prop_closest_deepest {A : Matrix m n ℝ} {B : Matrix m n₁ ℝ} {b : m → ℝ} {c : n → ℝ}
    {x₀ : n₁ → ℝ} {θ₀ : ℝ} {x' : n₁ → ℝ} {θ' : ℝ}
    (hG : IsGuidingPoint A B b c x₀ θ₀)
    (hViol : ∃ p ∈ UnifiedDualCone A c, 0 < unifiedCutVal B b p x' θ') :
    (0 < cwVal A B b c x₀ θ₀ x' θ' ∧
      cwVal A B b c x₀ θ₀ x' θ' = cc3Val A B b c x₀ θ₀ x' θ' ∧
      cc3Val A B b c x₀ θ₀ x' θ' = cc2Val A B b c x₀ θ₀ x' θ' ∧
      cc3Val A B b c x₀ θ₀ x' θ' = 1 - ccVal A B b c x₀ θ₀ x' θ' ∧
      cc3Val A B b c x₀ θ₀ x' θ' ≤ 1) ∧
    (∀ p, IsCWOptimal A B b c x₀ θ₀ x' θ' p ↔ IsCC3Optimal A B b c x₀ θ₀ x' θ' p) ∧
    (∀ p, IsCCOptimal A B b c x₀ θ₀ x' θ' p ↔ IsCC2Optimal A B b c x₀ θ₀ x' θ' p) ∧
    (∀ p, IsCC3Optimal A B b c x₀ θ₀ x' θ' p → IsCCOptimal A B b c x₀ θ₀ x' θ' p) ∧
    (∀ p, IsCCOptimal A B b c x₀ θ₀ x' θ' p →
      IsCC3Optimal A B b c x₀ θ₀ x' θ' ((hCW B x₀ θ₀ x' θ' p)⁻¹ • p)) := by
  obtain ⟨p₁, hp₁, hv₁⟩ := hViol
  have hd₁ : 0 < hCW B x₀ θ₀ x' θ' p₁ := lt_of_lt_of_le hv₁ (unifiedCutVal_le_hCW hG hp₁)
  let q₁ : (m → ℝ) × ℝ := (hCW B x₀ θ₀ x' θ' p₁)⁻¹ • p₁
  have hq₁CC3 : q₁ ∈ CC3Feasible A B c x₀ θ₀ x' θ' :=
    ⟨smul_mem_unifiedDualCone (inv_pos.mpr hd₁).le hp₁, by rw [hCW_smul, inv_mul_cancel₀ hd₁.ne']⟩
  have hq₁pos : 0 < unifiedCutVal B b q₁ x' θ' := by
    rw [unifiedCutVal_smul]; exact mul_pos (inv_pos.mpr hd₁) hv₁
  have hCC3_ne : ((fun p ↦ unifiedCutVal B b p x' θ') '' CC3Feasible A B c x₀ θ₀ x' θ').Nonempty :=
    ⟨unifiedCutVal B b q₁ x' θ', q₁, hq₁CC3, rfl⟩
  have hCW_bdd : BddAbove ((fun p ↦ unifiedCutVal B b p x' θ') '' CWFeasible A B c x₀ θ₀ x' θ') :=
    ⟨1, by rintro _ ⟨p, ⟨hp, hle⟩, rfl⟩; exact le_trans (unifiedCutVal_le_hCW hG hp) hle⟩
  have hsub : CC3Feasible A B c x₀ θ₀ x' θ' ⊆ CWFeasible A B c x₀ θ₀ x' θ' :=
    fun _ hp ↦ ⟨hp.1, hp.2.le⟩
  have hCC3_bdd : BddAbove ((fun p ↦ unifiedCutVal B b p x' θ') ''
      CC3Feasible A B c x₀ θ₀ x' θ') := hCW_bdd.mono (Set.image_mono hsub)
  have hCC3_pos : 0 < cc3Val A B b c x₀ θ₀ x' θ' :=
    lt_of_lt_of_le hq₁pos (le_csSup hCC3_bdd ⟨q₁, hq₁CC3, rfl⟩)
  have hCC3_le_one : cc3Val A B b c x₀ θ₀ x' θ' ≤ 1 := by
    refine csSup_le hCC3_ne ?_
    rintro _ ⟨p, ⟨hp, h1⟩, rfl⟩
    dsimp only
    linarith [unifiedCutVal_le_hCW (x' := x') (θ' := θ') hG hp]
  have hcw_eq_cc3 : cwVal A B b c x₀ θ₀ x' θ' = cc3Val A B b c x₀ θ₀ x' θ' := by
    refine le_antisymm ?_ (csSup_le_csSup hCW_bdd hCC3_ne (Set.image_mono hsub))
    refine csSup_le ⟨unifiedCutVal B b q₁ x' θ', q₁, hsub hq₁CC3, rfl⟩ ?_
    rintro _ ⟨p, ⟨hp, hle⟩, rfl⟩
    by_cases hv : unifiedCutVal B b p x' θ' ≤ 0
    · linarith
    · push Not at hv
      have hd : 0 < hCW B x₀ θ₀ x' θ' p := lt_of_lt_of_le hv (unifiedCutVal_le_hCW hG hp)
      have hq : (hCW B x₀ θ₀ x' θ' p)⁻¹ • p ∈ CC3Feasible A B c x₀ θ₀ x' θ' :=
        ⟨smul_mem_unifiedDualCone (inv_pos.mpr hd).le hp, by rw [hCW_smul, inv_mul_cancel₀ hd.ne']⟩
      have h1le : 1 ≤ (hCW B x₀ θ₀ x' θ' p)⁻¹ := (one_le_inv₀ hd).mpr hle
      calc unifiedCutVal B b p x' θ'
          = 1 * unifiedCutVal B b p x' θ' := (one_mul _).symm
        _ ≤ (hCW B x₀ θ₀ x' θ' p)⁻¹ * unifiedCutVal B b p x' θ' :=
            mul_le_mul_of_nonneg_right h1le hv.le
        _ = unifiedCutVal B b ((hCW B x₀ θ₀ x' θ' p)⁻¹ • p) x' θ' :=
            (unifiedCutVal_smul B b _ p x' θ').symm
        _ ≤ cc3Val A B b c x₀ θ₀ x' θ' := le_csSup hCC3_bdd ⟨_, hq, rfl⟩
  have hcc3_eq_cc2 : cc3Val A B b c x₀ θ₀ x' θ' = cc2Val A B b c x₀ θ₀ x' θ' := by
    rw [cc3Val_def, cc2Val_def, cc2_image_eq_cc3_image]
  have hcc2_eq_one_sub : cc2Val A B b c x₀ θ₀ x' θ' = 1 - ccVal A B b c x₀ θ₀ x' θ' := by
    let S : Set ℝ := ccBeta B b x₀ θ₀ x' θ' '' CCFeasible A B c x₀ θ₀ x' θ'
    have hSne : S.Nonempty := ⟨ccBeta B b x₀ θ₀ x' θ' p₁, p₁, ⟨hp₁, hd₁⟩, rfl⟩
    have hSbdd : BddBelow S :=
      ⟨0, by rintro _ ⟨p, ⟨hp, hd⟩, rfl⟩; exact div_nonneg (neg_nonneg.mpr (hG p hp)) hd.le⟩
    have himg : (fun p ↦ 1 - ccBeta B b x₀ θ₀ x' θ' p) '' CCFeasible A B c x₀ θ₀ x' θ' =
        (fun t ↦ 1 - t) '' S := by ext v; simp [S]
    rw [cc2Val_def, ccVal_def, himg]
    refine le_antisymm (csSup_le (hSne.image _) fun _ ⟨t, ht, hEq⟩ ↦
      hEq ▸ by linarith [csInf_le hSbdd ht]) ?_
    have hBddImg : BddAbove ((fun t ↦ 1 - t) '' S) :=
      ⟨1, by rintro _ ⟨t, ⟨p, ⟨hp, hd⟩, rfl⟩, rfl⟩
             have h0 : 0 ≤ ccBeta B b x₀ θ₀ x' θ' p :=
               div_nonneg (neg_nonneg.mpr (hG p hp)) hd.le
             linarith⟩
    have hleInf : 1 - sSup ((fun t ↦ 1 - t) '' S) ≤ sInf S :=
      le_csInf hSne fun t ht ↦ by linarith [le_csSup hBddImg ⟨t, ht, rfl⟩]
    linarith
  refine ⟨⟨by linarith, hcw_eq_cc3, hcc3_eq_cc2, by linarith, hCC3_le_one⟩, ?_, ?_, ?_, ?_⟩
  · intro p; constructor
    · rintro ⟨⟨hp, hle⟩, hmax⟩
      have hvpos : 0 < unifiedCutVal B b p x' θ' := lt_of_lt_of_le hq₁pos (hmax q₁ (hsub hq₁CC3))
      have hd : 0 < hCW B x₀ θ₀ x' θ' p := lt_of_lt_of_le hvpos (unifiedCutVal_le_hCW hG hp)
      have hbind : hCW B x₀ θ₀ x' θ' p = 1 := by
        by_contra hne
        have hgt : 1 < (hCW B x₀ θ₀ x' θ' p)⁻¹ := (one_lt_inv₀ hd).mpr (lt_of_le_of_ne hle hne)
        have hqCW : (hCW B x₀ θ₀ x' θ' p)⁻¹ • p ∈ CWFeasible A B c x₀ θ₀ x' θ' :=
          ⟨smul_mem_unifiedDualCone (inv_pos.mpr hd).le hp,
            by rw [hCW_smul, inv_mul_cancel₀ hd.ne']⟩
        have hstrict : unifiedCutVal B b p x' θ' <
            unifiedCutVal B b ((hCW B x₀ θ₀ x' θ' p)⁻¹ • p) x' θ' := by
          rw [unifiedCutVal_smul]; nlinarith
        linarith [hmax _ hqCW]
      exact ⟨⟨hp, hbind⟩, fun q hq ↦ hmax q (hsub hq)⟩
    · rintro ⟨⟨hp, h1⟩, hmax⟩
      refine ⟨⟨hp, h1.le⟩, fun q ⟨hq, hqle⟩ ↦ ?_⟩
      by_cases hv : unifiedCutVal B b q x' θ' ≤ 0
      · linarith [lt_of_lt_of_le hq₁pos (hmax q₁ hq₁CC3)]
      · push Not at hv
        have hd : 0 < hCW B x₀ θ₀ x' θ' q := lt_of_lt_of_le hv (unifiedCutVal_le_hCW hG hq)
        have hq' : (hCW B x₀ θ₀ x' θ' q)⁻¹ • q ∈ CC3Feasible A B c x₀ θ₀ x' θ' :=
          ⟨smul_mem_unifiedDualCone (inv_pos.mpr hd).le hq,
            by rw [hCW_smul, inv_mul_cancel₀ hd.ne']⟩
        have h1le : 1 ≤ (hCW B x₀ θ₀ x' θ' q)⁻¹ := (one_le_inv₀ hd).mpr hqle
        calc unifiedCutVal B b q x' θ'
            = 1 * unifiedCutVal B b q x' θ' := (one_mul _).symm
          _ ≤ (hCW B x₀ θ₀ x' θ' q)⁻¹ * unifiedCutVal B b q x' θ' :=
              mul_le_mul_of_nonneg_right h1le hv.le
          _ = unifiedCutVal B b ((hCW B x₀ θ₀ x' θ' q)⁻¹ • q) x' θ' :=
              (unifiedCutVal_smul B b _ q x' θ').symm
          _ ≤ unifiedCutVal B b p x' θ' := hmax _ hq'
  · intro p; simp only [isCCOptimal_iff, isCC2Optimal_iff]
    constructor <;> rintro ⟨hp, h⟩ <;> exact ⟨hp, fun q hq ↦ by linarith [h q hq]⟩
  · rintro p ⟨⟨hp, h1⟩, hmax⟩
    refine ⟨⟨hp, by linarith⟩, fun q ⟨hq, hqd⟩ ↦ ?_⟩
    have hq' : (hCW B x₀ θ₀ x' θ' q)⁻¹ • q ∈ CC3Feasible A B c x₀ θ₀ x' θ' :=
      ⟨smul_mem_unifiedDualCone (inv_pos.mpr hqd).le hq, by rw [hCW_smul, inv_mul_cancel₀ hqd.ne']⟩
    have hcmp := hmax _ hq'
    rw [unifiedCutVal_smul] at hcmp
    have h1p := one_sub_ccBeta_eq B b x₀ θ₀ x' θ' (by linarith : hCW B x₀ θ₀ x' θ' p ≠ 0)
    have h1q := one_sub_ccBeta_eq B b x₀ θ₀ x' θ' hqd.ne'
    rw [h1, div_one] at h1p; rw [div_eq_inv_mul] at h1q; linarith
  · rintro p ⟨⟨hp, hpd⟩, hmin⟩
    refine ⟨⟨smul_mem_unifiedDualCone (inv_pos.mpr hpd).le hp,
      by rw [hCW_smul, inv_mul_cancel₀ hpd.ne']⟩, fun q ⟨hq, hq1⟩ ↦ ?_⟩
    have hcmp := hmin q ⟨hq, by linarith⟩
    have h1p := one_sub_ccBeta_eq B b x₀ θ₀ x' θ' hpd.ne'
    have h1q := one_sub_ccBeta_eq B b x₀ θ₀ x' θ' (by linarith : hCW B x₀ θ₀ x' θ' q ≠ 0)
    rw [hq1, div_one] at h1q; rw [unifiedCutVal_smul, ← div_eq_inv_mul, ← h1p]; linarith

end ClosestDeepest

/-! ### Section 3: BFEP Operational LP Specialization (`main_revision_arxiv.tex:545-578`) -/

namespace BFEPInstance

section BFEPCutSelection

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

/-- Constant RHS vector `b_p` in the affine decomposition
`compactNegRHS p xp = bfepOpBaseRHS p - bfepOpStratMat *ᵥ xp.toRealVec`. -/
def bfepOpBaseRHS (p : Fin inst.numPeriods) :
    OpTotalRow R B I J K inst.batteryCap inst.numIntervals → ℝ
  | .inr (r, .demand t) => (inst.demand p r t : ℝ)
  | _ => 0

lemma bfepOpBaseRHS_def (p : Fin inst.numPeriods)
    (row : OpTotalRow R B I J K inst.batteryCap inst.numIntervals) :
    inst.bfepOpBaseRHS p row = match row with
      | .inr (r, .demand t) => (inst.demand p r t : ℝ)
      | _ => 0 := (rfl)

/-- Strategic coupling matrix `B_{\mathrm{op}}` (all entries nonnegative) mapping
`xp.toRealVec : StrategicIdx → ℝ` into the operational constraint rows `OpTotalRow`. -/
def bfepOpStratMat :
    Matrix (OpTotalRow R B I J K inst.batteryCap inst.numIntervals)
      (StrategicIdx R B I J K) ℝ :=
  Matrix.of fun row sidx ↦ match row, sidx with
    | .inl (.depotCap i k _), .inl (i', k') => if i' = i ∧ k' = k then 1 else 0
    | .inl (.termCap j _), .inr (.inl j') => if j' = j then inst.fastSharing else 0
    | .inr (r, .depotFleet b), .inr (.inr (.inl (r', b'))) =>
        if r' = r ∧ b' = b then 1 else 0
    | .inr (r, .onRouteFleet _), .inr (.inr (.inr (.inl r'))) => if r' = r then 1 else 0
    | .inr (r, .convFleet _), .inr (.inr (.inr (.inr r'))) => if r' = r then 1 else 0
    | _, _ => 0

lemma bfepOpStratMat_def (row : OpTotalRow R B I J K inst.batteryCap inst.numIntervals)
    (sidx : StrategicIdx R B I J K) :
    inst.bfepOpStratMat row sidx = match row, sidx with
      | .inl (.depotCap i k _), .inl (i', k') => if i' = i ∧ k' = k then 1 else 0
      | .inl (.termCap j _), .inr (.inl j') => if j' = j then inst.fastSharing else 0
      | .inr (r, .depotFleet b), .inr (.inr (.inl (r', b'))) =>
          if r' = r ∧ b' = b then 1 else 0
      | .inr (r, .onRouteFleet _), .inr (.inr (.inr (.inl r'))) => if r' = r then 1 else 0
      | .inr (r, .convFleet _), .inr (.inr (.inr (.inr r'))) => if r' = r then 1 else 0
      | _, _ => 0 := (rfl)

lemma bfepOpStratMat_nonneg (row : OpTotalRow R B I J K inst.batteryCap inst.numIntervals)
    (sidx : StrategicIdx R B I J K) :
    0 ≤ inst.bfepOpStratMat row sidx := by
  rw [bfepOpStratMat_def]
  rcases row with (lrow | ⟨r, rrow⟩) <;> rcases sidx with (⟨i', k'⟩ | j' | ⟨r', b'⟩ | r' | r')
  all_goals first
    | (cases lrow <;> dsimp only <;>
        first | exact le_rfl | (split_ifs <;> linarith [inst.fastSharing_pos]))
    | (cases rrow <;> dsimp only <;> first | exact le_rfl | (split_ifs <;> linarith))

/-- Exact affine decomposition `compactNegRHS p xp = bfepOpBaseRHS p - bfepOpStratMat *ᵥ xp`
connecting `CompactModel.lean` to the generic `(A, B, b, c)` Benders cut framework. -/
theorem compactNegRHS_eq_sub_mulVec (p : Fin inst.numPeriods) (xp : StrategicState R B I J K) :
    inst.compactNegRHS p xp = inst.bfepOpBaseRHS p - inst.bfepOpStratMat *ᵥ xp.toRealVec := by
  ext row
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases row with (lrow | ⟨r, rrow⟩)
  · cases lrow with
    | depotCap i k t =>
      simp only [compactNegRHS_def, linkingRHS_depotCap, bfepOpBaseRHS_def, bfepOpStratMat_def,
        StrategicState.toRealVec_depotCharger, zero_mul, Finset.sum_const_zero, add_zero, zero_sub]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun i' _ hi' ↦ by simp [hi'],
        Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun k' _ hk' ↦ by simp [hk']]
      simp
    | termCap j t =>
      simp only [compactNegRHS_def, linkingRHS_termCap, bfepOpBaseRHS_def, bfepOpStratMat_def,
        StrategicState.toRealVec_termCharger, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        zero_sub]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun j' _ hj' ↦ by simp [hj']]
      simp
  · cases rrow with
    | demand t =>
      simp [compactNegRHS_def, routeRHS_def, bfepOpBaseRHS_def, bfepOpStratMat_def]
    | depotFleet b =>
      simp only [compactNegRHS_def, routeRHS_def, bfepOpBaseRHS_def, bfepOpStratMat_def,
        StrategicState.toRealVec_depotBeb, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        zero_sub]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun r' _ hr' ↦ by simp [hr'],
        Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun b' _ hb' ↦ by simp [hb']]
      simp
    | onRouteFleet t =>
      simp only [compactNegRHS_def, routeRHS_def, bfepOpBaseRHS_def, bfepOpStratMat_def,
        StrategicState.toRealVec_onRouteBeb, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        zero_sub]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun r' _ hr' ↦ by simp [hr']]
      simp
    | convFleet t =>
      simp only [compactNegRHS_def, routeRHS_def, bfepOpBaseRHS_def, bfepOpStratMat_def,
        StrategicState.toRealVec_convBus, zero_mul, Finset.sum_const_zero, zero_add, zero_sub]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun r' _ hr' ↦ by simp [hr']]
      simp
    | _ =>
      simp [compactNegRHS_def, routeRHS_def, bfepOpBaseRHS_def, bfepOpStratMat_def]

/-- Exact equality between `bendersSubVal` on the compact BFEP matrices and `operationalLPValue`
(`model:operations`, `main_revision_arxiv.tex:343-347, 558-575`). -/
theorem bfep_bendersSubVal_eq_operationalLPValue (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K) :
    bendersSubVal inst.compactNegMat inst.bfepOpStratMat (inst.bfepOpBaseRHS p)
        (inst.compactCostVec p) xp.toRealVec =
      inst.operationalLPValue p xp := by
  rw [bendersSubVal_def, operationalLPValue_def, ← inst.compactNegRHS_eq_sub_mulVec p xp]
  congr 1; ext z
  constructor
  · rintro ⟨vec, hvec, rfl⟩
    refine ⟨operationalVarsOfTotalVec inst vec, ?_, ?_⟩
    · change inst.IsOperationalLPFeasible p xp (operationalVarsOfTotalVec inst vec)
      rw [inst.isOperationalLPFeasible_iff_compact p xp]; simpa using hvec
    · dsimp only
      rw [← inst.compactCostVec_dotProduct_eq p (operationalVarsOfTotalVec inst vec)]; simp
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun ⟨r, idx⟩ ↦ y.routeVec inst r idx,
      (inst.isOperationalLPFeasible_iff_compact p xp y).mp hy, ?_⟩
    dsimp only
    rw [inst.compactCostVec_dotProduct_eq p y]

/-- The dual of the BFEP operational LP relaxation is always feasible (`0 ∈ Π_p`) because
`compactCostVec p ≥ 0` (`main_revision_arxiv.tex:565-566, 999, 1020`). -/
theorem bfep_dual_nonempty (p : Fin inst.numPeriods) :
    (0 : OpTotalRow R B I J K inst.batteryCap inst.numIntervals → ℝ) ∈
      Optimization.ineqDualPolyhedron inst.compactNegMat (inst.compactCostVec p) :=
  Optimization.zero_mem_ineqDualPolyhedron_of_nonneg (inst.compactCostVec_nonneg p)

/-- Validity of standard optimality cuts (`main_revision_arxiv.tex:575, 1032`) for BFEP. -/
theorem bfep_std_opt_cut_valid (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    {π : OpTotalRow R B I J K inst.batteryCap inst.numIntervals → ℝ}
    (hπ : π ∈ Optimization.ineqDualPolyhedron inst.compactNegMat (inst.compactCostVec p)) :
    ((inst.compactNegRHS p xp ⬝ᵥ π : ℝ) : EReal) ≤ inst.operationalLPValue p xp := by
  rw [operationalLPValue_def]
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [EReal.coe_le_coe_iff, ← inst.compactCostVec_dotProduct_eq p y]
  exact LinearProgramming.ineq_weak_duality
    ((inst.isOperationalLPFeasible_iff_compact p xp y).mp hy) hπ

/-- Validity of standard feasibility cuts (`main_revision_arxiv.tex:575, 1032`) for BFEP. -/
theorem bfep_std_feas_cut_valid (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    {π : OpTotalRow R B I J K inst.batteryCap inst.numIntervals → ℝ}
    (hπ : π ∈ Optimization.farkasRecessionCone inst.compactNegMat)
    (hfeas : ∃ y, inst.IsOperationalLPFeasible p xp y) :
    SatisfiesStdFeasCut inst.bfepOpStratMat (inst.bfepOpBaseRHS p) π xp.toRealVec := by
  obtain ⟨y, hy⟩ := hfeas
  have hp : (π, (0 : ℝ)) ∈ UnifiedDualCone inst.compactNegMat (inst.compactCostVec p) :=
    (unifiedCut_eq_stdFeasCut_of_zero (B := inst.bfepOpStratMat) (b := inst.bfepOpBaseRHS p)
      (x := xp.toRealVec) (θ := 0) rfl).1.mpr hπ
  have hcut := unifiedCut_sound_of_feasible hp
    ⟨by rw [← inst.compactNegRHS_eq_sub_mulVec p xp]
        exact (inst.isOperationalLPFeasible_iff_compact p xp y).mp hy,
      by rw [inst.compactCostVec_dotProduct_eq p y]⟩
  exact (unifiedCut_eq_stdFeasCut_of_zero (A := inst.compactNegMat) (c := inst.compactCostVec p)
    (B := inst.bfepOpStratMat) (b := inst.bfepOpBaseRHS p)
    (x := xp.toRealVec) (θ := inst.operationalCost p y) rfl).2.mp hcut

/-- Validity of unified cuts (`eq:benders_cut`, `main_revision_arxiv.tex:572-575`) for BFEP. -/
theorem bfep_unified_cut_valid (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    {θ : ℝ} {q : (OpTotalRow R B I J K inst.batteryCap inst.numIntervals → ℝ) × ℝ}
    (hq : q ∈ UnifiedDualCone inst.compactNegMat (inst.compactCostVec p))
    (hθ : inst.operationalLPValue p xp ≤ (θ : EReal)) :
    SatisfiesUnifiedCut inst.bfepOpStratMat (inst.bfepOpBaseRHS p) q xp.toRealVec θ := by
  rw [← inst.bfep_bendersSubVal_eq_operationalLPValue p xp] at hθ
  exact unifiedCut_sound_of_bendersSubVal_le hq hθ

/-- Farkas separation equivalence for the BFEP extended operational subproblem
(`main_revision_arxiv.tex:558-568, 1012-1020`). -/
theorem bfep_farkas_separation_iff (p : Fin inst.numPeriods) (xp : StrategicState R B I J K)
    (θ : ℝ) :
    (¬ ∃ y, inst.IsOperationalLPFeasible p xp y ∧ inst.operationalCost p y ≤ θ) ↔
      ∃ q, IsNormDualFeasible inst.compactNegMat inst.bfepOpStratMat (inst.bfepOpBaseRHS p)
        (inst.compactCostVec p) xp.toRealVec θ q := by
  rw [← not_exists_extendedPrimalFeasible_iff_exists_normDualFeasible]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨y, hy, hcost⟩
    refine ⟨fun ⟨r, idx⟩ ↦ y.routeVec inst r idx, ?_, ?_⟩
    · rw [← inst.compactNegRHS_eq_sub_mulVec p xp]
      exact (inst.isOperationalLPFeasible_iff_compact p xp y).mp hy
    · rwa [inst.compactCostVec_dotProduct_eq p y]
  · rintro ⟨vec, hvec, hcost⟩
    refine ⟨operationalVarsOfTotalVec inst vec, ?_, ?_⟩
    · rw [inst.isOperationalLPFeasible_iff_compact p xp]
      rw [← inst.compactNegRHS_eq_sub_mulVec p xp] at hvec
      simpa using hvec
    · rw [← inst.compactCostVec_dotProduct_eq p (operationalVarsOfTotalVec inst vec)]
      simpa using hcost

/-- Any strategic state `x₀` and bound `θ₀ ≥ operationalLPValue p x₀` defines a valid BFEP
guiding point (`main_revision_arxiv.tex:558`). -/
theorem bfep_isGuidingPoint_of_operationalLPValue_le (p : Fin inst.numPeriods)
    (x₀ : StrategicState R B I J K) {θ₀ : ℝ}
    (hθ₀ : inst.operationalLPValue p x₀ ≤ (θ₀ : EReal)) :
    IsGuidingPoint inst.compactNegMat inst.bfepOpStratMat (inst.bfepOpBaseRHS p)
      (inst.compactCostVec p) x₀.toRealVec θ₀ :=
  fun _ hq ↦ inst.bfep_unified_cut_valid p x₀ hq hθ₀

/-- Monotonicity of BFEP guiding points under coordinatewise increases (justifying the
perturbation `x⁰_p = x'_p + ε · 1` with `ε = 0.1` at `main_revision_arxiv.tex:1119`): since
`bfepOpStratMat ≥ 0`, increasing `x₀ ≤ x₁` and `θ₀ ≤ θ₁` preserves `IsGuidingPoint`. -/
theorem bfep_isGuidingPoint_mono (p : Fin inst.numPeriods)
    {x₀ x₁ : StrategicIdx R B I J K → ℝ} {θ₀ θ₁ : ℝ}
    (hG : IsGuidingPoint inst.compactNegMat inst.bfepOpStratMat (inst.bfepOpBaseRHS p)
      (inst.compactCostVec p) x₀ θ₀)
    (hx : x₀ ≤ x₁) (hθ : θ₀ ≤ θ₁) :
    IsGuidingPoint inst.compactNegMat inst.bfepOpStratMat (inst.bfepOpBaseRHS p)
      (inst.compactCostVec p) x₁ θ₁ := by
  intro q hq
  have h0 := hG q hq
  rw [unifiedCutVal_def] at h0 ⊢
  have hmul : inst.bfepOpStratMat *ᵥ x₀ ≤ inst.bfepOpStratMat *ᵥ x₁ := fun row ↦
    Finset.sum_le_sum fun sidx _ ↦
      mul_le_mul_of_nonneg_left (hx sidx) (inst.bfepOpStratMat_nonneg row sidx)
  have hdot : (inst.bfepOpBaseRHS p - inst.bfepOpStratMat *ᵥ x₁) ⬝ᵥ q.1 ≤
      (inst.bfepOpBaseRHS p - inst.bfepOpStratMat *ᵥ x₀) ⬝ᵥ q.1 :=
    Finset.sum_le_sum fun row _ ↦
      mul_le_mul_of_nonneg_right (by simp only [Pi.sub_apply]; linarith [hmul row]) (hq.1 row)
  have hθmul : q.2 * θ₀ ≤ q.2 * θ₁ := mul_le_mul_of_nonneg_left hθ hq.2.1
  linarith

/-- Specialization of Proposition 4.3 to the BFEP period-`p` operational
LP subproblem (`main_revision_arxiv.tex:552-575`). -/
theorem bfep_prop_closest_deepest (p : Fin inst.numPeriods)
    {x₀ x' : StrategicIdx R B I J K → ℝ} {θ₀ θ' : ℝ}
    (hG : IsGuidingPoint inst.compactNegMat inst.bfepOpStratMat (inst.bfepOpBaseRHS p)
      (inst.compactCostVec p) x₀ θ₀)
    (hViol : ∃ q ∈ UnifiedDualCone inst.compactNegMat (inst.compactCostVec p),
      0 < unifiedCutVal inst.bfepOpStratMat (inst.bfepOpBaseRHS p) q x' θ') :
    let A := inst.compactNegMat
    let Bm := inst.bfepOpStratMat
    let bp := inst.bfepOpBaseRHS p
    let cp := inst.compactCostVec p
    (0 < cwVal A Bm bp cp x₀ θ₀ x' θ' ∧
      cwVal A Bm bp cp x₀ θ₀ x' θ' = cc3Val A Bm bp cp x₀ θ₀ x' θ' ∧
      cc3Val A Bm bp cp x₀ θ₀ x' θ' = cc2Val A Bm bp cp x₀ θ₀ x' θ' ∧
      cc3Val A Bm bp cp x₀ θ₀ x' θ' = 1 - ccVal A Bm bp cp x₀ θ₀ x' θ' ∧
      cc3Val A Bm bp cp x₀ θ₀ x' θ' ≤ 1) ∧
    (∀ q, IsCWOptimal A Bm bp cp x₀ θ₀ x' θ' q ↔ IsCC3Optimal A Bm bp cp x₀ θ₀ x' θ' q) ∧
    (∀ q, IsCCOptimal A Bm bp cp x₀ θ₀ x' θ' q ↔ IsCC2Optimal A Bm bp cp x₀ θ₀ x' θ' q) ∧
    (∀ q, IsCC3Optimal A Bm bp cp x₀ θ₀ x' θ' q → IsCCOptimal A Bm bp cp x₀ θ₀ x' θ' q) ∧
    (∀ q, IsCCOptimal A Bm bp cp x₀ θ₀ x' θ' q →
      IsCC3Optimal A Bm bp cp x₀ θ₀ x' θ' ((hCW Bm x₀ θ₀ x' θ' q)⁻¹ • q)) :=
  prop_closest_deepest hG hViol

end BFEPCutSelection

end BFEPInstance

end Papers.arxiv_2508_05863
