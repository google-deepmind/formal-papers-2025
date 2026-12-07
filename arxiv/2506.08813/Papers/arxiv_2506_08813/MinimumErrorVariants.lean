module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Schäfers, Jacob Finkenrath, Michael
   Günther, Francesco Knechtli, "Numerical stability of force-gradient integrators and their
   Hessian-free variants in lattice QCD simulations", arXiv:2506.08813 (v2),
   https://arxiv.org/abs/2506.08813v2, DOI: https://doi.org/10.1016/j.cpc.2026.110034. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08813.NonDominatedDetection

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourth- and Sixth-Order Non-Dominated Decomposition Algorithms

Under standard Lean axioms, this module formalizes the fourth-order and sixth-order Pareto
non-dominated stage-family templates and published minimum-error parameter variants from Section
4.3.2–4.3.3 and Appendix B (`detection.tex`, lines 352–377,
Eqs. (32a)–(32b), and `Appendix.tex`, lines 114–303, Eqs.
(B.1)–(B.9)) of Schäfers, Finkenrath, Günther, and Knechtli (`arXiv:2506.08813v2`), building on
`Papers.arxiv_2506_08813.NonDominatedDetection`.

## Main declarations

- `bababababStages`, `bababababMinErrStages`, `bababababStages_selfAdjoint_consistent`.
- `ababababaStages`, `ababababaMinErrStages`, `ababababaStages_selfAdjoint_consistent`.
- `babababababStages`, `babababababMinErrStages`, `babababababStages_selfAdjoint_consistent`.
- `babababababababStages`, `babababababababMinErrStages`,
  `babababababababStages_selfAdjoint_consistent`.
- `cabacabacStages`, `cabacabacMinErrStages`, `cabacabacStages_selfAdjoint_consistent`.
- `abacabacabaStages`, `abacabacabaMinErrStages`, `abacabacabaStages_selfAdjoint_consistent`.
- `badababadabStages`, `badababadabMinErrStages`, `badababadabStages_selfAdjoint_consistent`.
- `abadabadabaStages`, `abadabadabaMinErrStages`, `abadabadabaStages_selfAdjoint_consistent`.
- `nonDominated_hessianFree_minErr_valid`.

## Source correspondence

- `detection.tex` (`arXiv:2506.08813v2`, Section 4.3.3, lines
  352–377, Eqs. (32a)–(32b)): `babababababababStages`, `babababababababMinErrStages`,
  `babababababababStages_selfAdjoint_consistent`.
- `Appendix.tex` (`arXiv:2506.08813v2`, Appendix B, lines 114–303,
  Eqs. (B.1)–(B.5), (B.8)–(B.9)): `bababababStages`, `ababababaStages`, `babababababStages`,
  `cabacabacStages`, `abacabacabaStages`, `badababadabStages`, `abadabadabaStages`, their
  `*MinErrStages` instances, and `nonDominated_hessianFree_minErr_valid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_08813

open NumericalAnalysis

/-! ### 1. Order-4 and Order-6 Non-Dominated Stage-Family Templates and Minimum-Error Variants -/

section NonDominatedTemplates

/-- Five-stage velocity-symmetric splitting template `BABABABAB` (Eq. (B.1a)). -/
noncomputable def bababababStages (a₂ b₁ b₂ : ℝ) : List ForceGradientStage :=
  [⟨0, b₁, 0⟩, ⟨a₂, b₂, 0⟩, ⟨1 / 2 - a₂, 1 - 2 * (b₁ + b₂), 0⟩, ⟨1 / 2 - a₂, b₂, 0⟩,
   ⟨a₂, b₁, 0⟩]
theorem bababababStages_def (a₂ b₁ b₂ : ℝ) :
    bababababStages a₂ b₁ b₂ =
      [⟨0, b₁, 0⟩, ⟨a₂, b₂, 0⟩, ⟨1 / 2 - a₂, 1 - 2 * (b₁ + b₂), 0⟩, ⟨1 / 2 - a₂, b₂, 0⟩,
       ⟨a₂, b₁, 0⟩] := by rfl
@[simp, grind =] theorem bababababStages_apply (a₂ b₁ b₂ : ℝ) :
    bababababStages a₂ b₁ b₂ =
      [⟨0, b₁, 0⟩, ⟨a₂, b₂, 0⟩, ⟨1 / 2 - a₂, 1 - 2 * (b₁ + b₂), 0⟩, ⟨1 / 2 - a₂, b₂, 0⟩,
       ⟨a₂, b₁, 0⟩] := by rfl

/-- Minimum-error stage list of `BABABABAB` (Eq. (B.1b)). -/
noncomputable def bababababMinErrStages : List ForceGradientStage :=
  bababababStages (520943339103990 / 1000000000000000)
    (164498651557576 / 1000000000000000) (1235692651138917 / 1000000000000000)
theorem bababababMinErrStages_def : bababababMinErrStages =
    bababababStages (520943339103990 / 1000000000000000)
      (164498651557576 / 1000000000000000) (1235692651138917 / 1000000000000000) := by rfl
@[simp, grind =] theorem bababababMinErrStages_eq : bababababMinErrStages =
    bababababStages (520943339103990 / 1000000000000000)
      (164498651557576 / 1000000000000000) (1235692651138917 / 1000000000000000) := by rfl

/-- Self-adjointness and consistency of `bababababStages`. -/
theorem bababababStages_selfAdjoint_consistent (a₂ b₁ b₂ : ℝ) :
    IsSelfAdjointStages (bababababStages a₂ b₁ b₂) ∧
      IsConsistentStages (bababababStages a₂ b₁ b₂) := by
  refine ⟨IsVelocitySymmetric.isSelfAdjointStages ?_, ?_⟩
  · rw [isVelocitySymmetric_iff_triples (by simp)]
    simp [ForceGradientStage.toTriple_def, isVelocitySymmetricTriples_cons]
  · rw [bababababStages_def, isConsistentStages_iff]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    constructor <;> ring

/-- Five-stage position-symmetric splitting template `ABABABABA` (Eq. (B.2a)). -/
noncomputable def ababababaStages (a₁ a₂ b₁ : ℝ) : List ForceGradientStage :=
  [⟨a₁, b₁, 0⟩, ⟨a₂, 1 / 2 - b₁, 0⟩, ⟨1 - 2 * (a₁ + a₂), 1 / 2 - b₁, 0⟩, ⟨a₂, b₁, 0⟩,
   ⟨a₁, 0, 0⟩]
theorem ababababaStages_def (a₁ a₂ b₁ : ℝ) :
    ababababaStages a₁ a₂ b₁ =
      [⟨a₁, b₁, 0⟩, ⟨a₂, 1 / 2 - b₁, 0⟩, ⟨1 - 2 * (a₁ + a₂), 1 / 2 - b₁, 0⟩, ⟨a₂, b₁, 0⟩,
       ⟨a₁, 0, 0⟩] := by rfl
@[simp, grind =] theorem ababababaStages_apply (a₁ a₂ b₁ : ℝ) :
    ababababaStages a₁ a₂ b₁ =
      [⟨a₁, b₁, 0⟩, ⟨a₂, 1 / 2 - b₁, 0⟩, ⟨1 - 2 * (a₁ + a₂), 1 / 2 - b₁, 0⟩, ⟨a₂, b₁, 0⟩,
       ⟨a₁, 0, 0⟩] := by rfl

/-- Minimum-error stage list of `ABABABABA` (Eq. (B.2b)). -/
noncomputable def ababababaMinErrStages : List ForceGradientStage :=
  ababababaStages (178617895844809 / 1000000000000000)
    (-66264582669818 / 1000000000000000) (712341831062606 / 1000000000000000)
theorem ababababaMinErrStages_def : ababababaMinErrStages =
    ababababaStages (178617895844809 / 1000000000000000)
      (-66264582669818 / 1000000000000000) (712341831062606 / 1000000000000000) := by rfl
@[simp, grind =] theorem ababababaMinErrStages_eq : ababababaMinErrStages =
    ababababaStages (178617895844809 / 1000000000000000)
      (-66264582669818 / 1000000000000000) (712341831062606 / 1000000000000000) := by rfl

/-- Self-adjointness and consistency of `ababababaStages`. -/
theorem ababababaStages_selfAdjoint_consistent (a₁ a₂ b₁ : ℝ) :
    IsSelfAdjointStages (ababababaStages a₁ a₂ b₁) ∧
      IsConsistentStages (ababababaStages a₁ a₂ b₁) := by
  refine ⟨IsPositionSymmetric.isSelfAdjointStages ?_, ?_⟩
  · rw [isPositionSymmetric_iff_triples (by simp)]
    simp only [ababababaStages_apply, List.map_cons, List.map_nil, ForceGradientStage.toTriple_def]
    rw [show ∀ x₁ x₂ x₃ x₄ x₅ : ℝ × ℝ × ℝ, [x₁, x₂, x₃, x₄, x₅] = [x₁, x₂, x₃, x₄] ++ [x₅] from
      fun _ _ _ _ _ ↦ rfl, isPositionSymmetricTriples_append_singleton]; simp
  · rw [ababababaStages_def, isConsistentStages_iff]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    constructor <;> ring

/-- Six-stage velocity-symmetric splitting template `BABABABABAB` (Eq. (B.3a)). -/
noncomputable def babababababStages (a₂ a₃ b₁ b₂ : ℝ) : List ForceGradientStage :=
  [⟨0, b₁, 0⟩, ⟨a₂, b₂, 0⟩, ⟨a₃, 1 / 2 - (b₁ + b₂), 0⟩,
   ⟨1 - 2 * (a₂ + a₃), 1 / 2 - (b₁ + b₂), 0⟩, ⟨a₃, b₂, 0⟩, ⟨a₂, b₁, 0⟩]
theorem babababababStages_def (a₂ a₃ b₁ b₂ : ℝ) :
    babababababStages a₂ a₃ b₁ b₂ =
      [⟨0, b₁, 0⟩, ⟨a₂, b₂, 0⟩, ⟨a₃, 1 / 2 - (b₁ + b₂), 0⟩,
       ⟨1 - 2 * (a₂ + a₃), 1 / 2 - (b₁ + b₂), 0⟩, ⟨a₃, b₂, 0⟩, ⟨a₂, b₁, 0⟩] := by rfl
@[simp, grind =] theorem babababababStages_apply (a₂ a₃ b₁ b₂ : ℝ) :
    babababababStages a₂ a₃ b₁ b₂ =
      [⟨0, b₁, 0⟩, ⟨a₂, b₂, 0⟩, ⟨a₃, 1 / 2 - (b₁ + b₂), 0⟩,
       ⟨1 - 2 * (a₂ + a₃), 1 / 2 - (b₁ + b₂), 0⟩, ⟨a₃, b₂, 0⟩, ⟨a₂, b₁, 0⟩] := by rfl

/-- Minimum-error stage list of `BABABABABAB` (Eq. (B.3b)). -/
noncomputable def babababababMinErrStages : List ForceGradientStage :=
  babababababStages (253978510841060 / 1000000000000000)
    (-32302867652700 / 1000000000000000) (83983152628767 / 1000000000000000)
    (682236533571909 / 1000000000000000)
theorem babababababMinErrStages_def : babababababMinErrStages =
    babababababStages (253978510841060 / 1000000000000000)
      (-32302867652700 / 1000000000000000) (83983152628767 / 1000000000000000)
      (682236533571909 / 1000000000000000) := by rfl
@[simp, grind =] theorem babababababMinErrStages_eq : babababababMinErrStages =
    babababababStages (253978510841060 / 1000000000000000)
      (-32302867652700 / 1000000000000000) (83983152628767 / 1000000000000000)
      (682236533571909 / 1000000000000000) := by rfl

/-- Self-adjointness and consistency of `babababababStages`. -/
theorem babababababStages_selfAdjoint_consistent (a₂ a₃ b₁ b₂ : ℝ) :
    IsSelfAdjointStages (babababababStages a₂ a₃ b₁ b₂) ∧
      IsConsistentStages (babababababStages a₂ a₃ b₁ b₂) := by
  refine ⟨IsVelocitySymmetric.isSelfAdjointStages ?_, ?_⟩
  · rw [isVelocitySymmetric_iff_triples (by simp)]
    simp [ForceGradientStage.toTriple_def, isVelocitySymmetricTriples_cons]
  · rw [babababababStages_def, isConsistentStages_iff]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    constructor <;> ring

/-- Eight-stage velocity-symmetric sixth-order splitting template `BABABABABABABAB` (Eq. (32a)). -/
noncomputable def babababababababStages (a₂ a₃ a₄ b₁ b₂ b₃ : ℝ) : List ForceGradientStage :=
  [⟨0, b₁, 0⟩, ⟨a₂, b₂, 0⟩, ⟨a₃, b₃, 0⟩, ⟨a₄, 1 / 2 - (b₁ + b₂ + b₃), 0⟩,
   ⟨1 - 2 * (a₂ + a₃ + a₄), 1 / 2 - (b₁ + b₂ + b₃), 0⟩, ⟨a₄, b₃, 0⟩, ⟨a₃, b₂, 0⟩, ⟨a₂, b₁, 0⟩]
theorem babababababababStages_def (a₂ a₃ a₄ b₁ b₂ b₃ : ℝ) :
    babababababababStages a₂ a₃ a₄ b₁ b₂ b₃ =
      [⟨0, b₁, 0⟩, ⟨a₂, b₂, 0⟩, ⟨a₃, b₃, 0⟩, ⟨a₄, 1 / 2 - (b₁ + b₂ + b₃), 0⟩,
       ⟨1 - 2 * (a₂ + a₃ + a₄), 1 / 2 - (b₁ + b₂ + b₃), 0⟩, ⟨a₄, b₃, 0⟩, ⟨a₃, b₂, 0⟩,
       ⟨a₂, b₁, 0⟩] := by rfl
@[simp, grind =] theorem babababababababStages_apply (a₂ a₃ a₄ b₁ b₂ b₃ : ℝ) :
    babababababababStages a₂ a₃ a₄ b₁ b₂ b₃ =
      [⟨0, b₁, 0⟩, ⟨a₂, b₂, 0⟩, ⟨a₃, b₃, 0⟩, ⟨a₄, 1 / 2 - (b₁ + b₂ + b₃), 0⟩,
       ⟨1 - 2 * (a₂ + a₃ + a₄), 1 / 2 - (b₁ + b₂ + b₃), 0⟩, ⟨a₄, b₃, 0⟩, ⟨a₃, b₂, 0⟩,
       ⟨a₂, b₁, 0⟩] := by rfl

/-- Minimum-error stage list of `BABABABABABABAB` (Eq. (32b)). -/
noncomputable def babababababababMinErrStages : List ForceGradientStage :=
  babababababababStages (2465881872786138 / 10000000000000000)
    (6047073875057809 / 10000000000000000) (-4009869039788007 / 10000000000000000)
    (833333333333333 / 10000000000000000) (3977675859548440 / 10000000000000000)
    (-393336931446257 / 10000000000000000)
theorem babababababababMinErrStages_def : babababababababMinErrStages =
    babababababababStages (2465881872786138 / 10000000000000000)
      (6047073875057809 / 10000000000000000) (-4009869039788007 / 10000000000000000)
      (833333333333333 / 10000000000000000) (3977675859548440 / 10000000000000000)
      (-393336931446257 / 10000000000000000) := by rfl
@[simp, grind =] theorem babababababababMinErrStages_eq : babababababababMinErrStages =
    babababababababStages (2465881872786138 / 10000000000000000)
      (6047073875057809 / 10000000000000000) (-4009869039788007 / 10000000000000000)
      (833333333333333 / 10000000000000000) (3977675859548440 / 10000000000000000)
      (-393336931446257 / 10000000000000000) := by rfl

/-- Self-adjointness and consistency of `babababababababStages`. -/
theorem babababababababStages_selfAdjoint_consistent (a₂ a₃ a₄ b₁ b₂ b₃ : ℝ) :
    IsSelfAdjointStages (babababababababStages a₂ a₃ a₄ b₁ b₂ b₃) ∧
      IsConsistentStages (babababababababStages a₂ a₃ a₄ b₁ b₂ b₃) := by
  refine ⟨IsVelocitySymmetric.isSelfAdjointStages ?_, ?_⟩
  · rw [isVelocitySymmetric_iff_triples (by simp)]
    simp [ForceGradientStage.toTriple_def, isVelocitySymmetricTriples_cons]
  · rw [babababababababStages_def, isConsistentStages_iff]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    constructor <;> ring

/-- Five-stage velocity-symmetric force-gradient template `CABACABAC` (Eq. (B.4a)). -/
noncomputable def cabacabacStages (a₂ b₁ b₂ c₁ c₃ : ℝ) : List ForceGradientStage :=
  [⟨0, b₁, c₁⟩, ⟨a₂, b₂, 0⟩, ⟨1 / 2 - a₂, 1 - 2 * (b₁ + b₂), c₃⟩, ⟨1 / 2 - a₂, b₂, 0⟩,
   ⟨a₂, b₁, c₁⟩]
theorem cabacabacStages_def (a₂ b₁ b₂ c₁ c₃ : ℝ) :
    cabacabacStages a₂ b₁ b₂ c₁ c₃ =
      [⟨0, b₁, c₁⟩, ⟨a₂, b₂, 0⟩, ⟨1 / 2 - a₂, 1 - 2 * (b₁ + b₂), c₃⟩, ⟨1 / 2 - a₂, b₂, 0⟩,
       ⟨a₂, b₁, c₁⟩] := by rfl
@[simp, grind =] theorem cabacabacStages_apply (a₂ b₁ b₂ c₁ c₃ : ℝ) :
    cabacabacStages a₂ b₁ b₂ c₁ c₃ =
      [⟨0, b₁, c₁⟩, ⟨a₂, b₂, 0⟩, ⟨1 / 2 - a₂, 1 - 2 * (b₁ + b₂), c₃⟩, ⟨1 / 2 - a₂, b₂, 0⟩,
       ⟨a₂, b₁, c₁⟩] := by rfl

/-- Minimum-error stage list of `CABACABAC` (Eq. (B.4b)). -/
noncomputable def cabacabacMinErrStages : List ForceGradientStage :=
  cabacabacStages (1921125277429464 / 10000000000000000)
    (585187261345562 / 10000000000000000) (2852162240687091 / 10000000000000000)
    (4339598806816 / 10000000000000000) (24274752596631 / 10000000000000000)
theorem cabacabacMinErrStages_def : cabacabacMinErrStages =
    cabacabacStages (1921125277429464 / 10000000000000000)
      (585187261345562 / 10000000000000000) (2852162240687091 / 10000000000000000)
      (4339598806816 / 10000000000000000) (24274752596631 / 10000000000000000) := by rfl
@[simp, grind =] theorem cabacabacMinErrStages_eq : cabacabacMinErrStages =
    cabacabacStages (1921125277429464 / 10000000000000000)
      (585187261345562 / 10000000000000000) (2852162240687091 / 10000000000000000)
      (4339598806816 / 10000000000000000) (24274752596631 / 10000000000000000) := by rfl

/-- Self-adjointness and consistency of `cabacabacStages`. -/
theorem cabacabacStages_selfAdjoint_consistent (a₂ b₁ b₂ c₁ c₃ : ℝ) :
    IsSelfAdjointStages (cabacabacStages a₂ b₁ b₂ c₁ c₃) ∧
      IsConsistentStages (cabacabacStages a₂ b₁ b₂ c₁ c₃) := by
  refine ⟨IsVelocitySymmetric.isSelfAdjointStages ?_, ?_⟩
  · rw [isVelocitySymmetric_iff_triples (by simp)]
    simp [ForceGradientStage.toTriple_def, isVelocitySymmetricTriples_cons]
  · rw [cabacabacStages_def, isConsistentStages_iff]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    constructor <;> ring

/-- Six-stage position-symmetric force-gradient template `ABACABACABA` (Eq. (B.5a)). -/
noncomputable def abacabacabaStages (a₁ a₂ b₁ b₂ c₂ : ℝ) : List ForceGradientStage :=
  [⟨a₁, b₁, 0⟩, ⟨a₂, b₂, c₂⟩, ⟨1 / 2 - (a₁ + a₂), 1 - 2 * (b₁ + b₂), 0⟩,
   ⟨1 / 2 - (a₁ + a₂), b₂, c₂⟩, ⟨a₂, b₁, 0⟩, ⟨a₁, 0, 0⟩]
theorem abacabacabaStages_def (a₁ a₂ b₁ b₂ c₂ : ℝ) :
    abacabacabaStages a₁ a₂ b₁ b₂ c₂ =
      [⟨a₁, b₁, 0⟩, ⟨a₂, b₂, c₂⟩, ⟨1 / 2 - (a₁ + a₂), 1 - 2 * (b₁ + b₂), 0⟩,
       ⟨1 / 2 - (a₁ + a₂), b₂, c₂⟩, ⟨a₂, b₁, 0⟩, ⟨a₁, 0, 0⟩] := by rfl
@[simp, grind =] theorem abacabacabaStages_apply (a₁ a₂ b₁ b₂ c₂ : ℝ) :
    abacabacabaStages a₁ a₂ b₁ b₂ c₂ =
      [⟨a₁, b₁, 0⟩, ⟨a₂, b₂, c₂⟩, ⟨1 / 2 - (a₁ + a₂), 1 - 2 * (b₁ + b₂), 0⟩,
       ⟨1 / 2 - (a₁ + a₂), b₂, c₂⟩, ⟨a₂, b₁, 0⟩, ⟨a₁, 0, 0⟩] := by rfl

/-- Minimum-error stage list of `ABACABACABA` (Eq. (B.5b)). -/
noncomputable def abacabacabaMinErrStages : List ForceGradientStage :=
  abacabacabaStages (641910886681624 / 10000000000000000)
    (1919807940455741 / 10000000000000000) (1518179640276466 / 10000000000000000)
    (2158369476787619 / 10000000000000000) (9628905212025 / 10000000000000000)
theorem abacabacabaMinErrStages_def : abacabacabaMinErrStages =
    abacabacabaStages (641910886681624 / 10000000000000000)
      (1919807940455741 / 10000000000000000) (1518179640276466 / 10000000000000000)
      (2158369476787619 / 10000000000000000) (9628905212025 / 10000000000000000) := by rfl
@[simp, grind =] theorem abacabacabaMinErrStages_eq : abacabacabaMinErrStages =
    abacabacabaStages (641910886681624 / 10000000000000000)
      (1919807940455741 / 10000000000000000) (1518179640276466 / 10000000000000000)
      (2158369476787619 / 10000000000000000) (9628905212025 / 10000000000000000) := by rfl

/-- Self-adjointness and consistency of `abacabacabaStages`. -/
theorem abacabacabaStages_selfAdjoint_consistent (a₁ a₂ b₁ b₂ c₂ : ℝ) :
    IsSelfAdjointStages (abacabacabaStages a₁ a₂ b₁ b₂ c₂) ∧
      IsConsistentStages (abacabacabaStages a₁ a₂ b₁ b₂ c₂) := by
  refine ⟨IsPositionSymmetric.isSelfAdjointStages ?_, ?_⟩
  · rw [isPositionSymmetric_iff_triples (by simp)]
    simp only [abacabacabaStages_apply, List.map_cons, List.map_nil,
      ForceGradientStage.toTriple_def]
    rw [show ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ × ℝ × ℝ,
        [x₁, x₂, x₃, x₄, x₅, x₆] = [x₁, x₂, x₃, x₄, x₅] ++ [x₆] from
      fun _ _ _ _ _ _ ↦ rfl, isPositionSymmetricTriples_append_singleton]; simp
  · rw [abacabacabaStages_def, isConsistentStages_iff]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    constructor <;> ring

/-- Six-stage velocity-symmetric Hessian-free template `BADABABADAB` (Eq. (B.8a)). -/
noncomputable def badababadabStages (a₂ a₃ b₁ b₂ c₂ : ℝ) : List ForceGradientStage :=
  [⟨0, b₁, 0⟩, ⟨a₂, b₂, c₂⟩, ⟨a₃, 1 / 2 - (b₁ + b₂), 0⟩,
   ⟨1 - 2 * (a₂ + a₃), 1 / 2 - (b₁ + b₂), 0⟩, ⟨a₃, b₂, c₂⟩, ⟨a₂, b₁, 0⟩]
theorem badababadabStages_def (a₂ a₃ b₁ b₂ c₂ : ℝ) :
    badababadabStages a₂ a₃ b₁ b₂ c₂ =
      [⟨0, b₁, 0⟩, ⟨a₂, b₂, c₂⟩, ⟨a₃, 1 / 2 - (b₁ + b₂), 0⟩,
       ⟨1 - 2 * (a₂ + a₃), 1 / 2 - (b₁ + b₂), 0⟩, ⟨a₃, b₂, c₂⟩, ⟨a₂, b₁, 0⟩] := by rfl
@[simp, grind =] theorem badababadabStages_apply (a₂ a₃ b₁ b₂ c₂ : ℝ) :
    badababadabStages a₂ a₃ b₁ b₂ c₂ =
      [⟨0, b₁, 0⟩, ⟨a₂, b₂, c₂⟩, ⟨a₃, 1 / 2 - (b₁ + b₂), 0⟩,
       ⟨1 - 2 * (a₂ + a₃), 1 / 2 - (b₁ + b₂), 0⟩, ⟨a₃, b₂, c₂⟩, ⟨a₂, b₁, 0⟩] := by rfl

/-- Minimum-error stage list of `BADABABADAB` (Eq. (B.8b)). -/
noncomputable def badababadabMinErrStages : List ForceGradientStage :=
  badababadabStages (201110227930330 / 1000000000000000)
    (200577842713366 / 1000000000000000) (65692416344302 / 1000000000000000)
    (264163604920340 / 1000000000000000) (1036943019757 / 1000000000000000)
theorem badababadabMinErrStages_def : badababadabMinErrStages =
    badababadabStages (201110227930330 / 1000000000000000)
      (200577842713366 / 1000000000000000) (65692416344302 / 1000000000000000)
      (264163604920340 / 1000000000000000) (1036943019757 / 1000000000000000) := by rfl
@[simp, grind =] theorem badababadabMinErrStages_eq : badababadabMinErrStages =
    badababadabStages (201110227930330 / 1000000000000000)
      (200577842713366 / 1000000000000000) (65692416344302 / 1000000000000000)
      (264163604920340 / 1000000000000000) (1036943019757 / 1000000000000000) := by rfl

/-- Self-adjointness and consistency of `badababadabStages`. -/
theorem badababadabStages_selfAdjoint_consistent (a₂ a₃ b₁ b₂ c₂ : ℝ) :
    IsSelfAdjointStages (badababadabStages a₂ a₃ b₁ b₂ c₂) ∧
      IsConsistentStages (badababadabStages a₂ a₃ b₁ b₂ c₂) := by
  refine ⟨IsVelocitySymmetric.isSelfAdjointStages ?_, ?_⟩
  · rw [isVelocitySymmetric_iff_triples (by simp)]
    simp [ForceGradientStage.toTriple_def, isVelocitySymmetricTriples_cons]
  · rw [badababadabStages_def, isConsistentStages_iff]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    constructor <;> ring

/-- Six-stage position-symmetric Hessian-free template `ABADABADABA` (Eq. (B.9a), sharing the
stage structure of `ABACABACABA`). -/
noncomputable def abadabadabaStages (a₁ a₂ b₁ b₂ c₂ : ℝ) : List ForceGradientStage :=
  abacabacabaStages a₁ a₂ b₁ b₂ c₂
theorem abadabadabaStages_def (a₁ a₂ b₁ b₂ c₂ : ℝ) :
    abadabadabaStages a₁ a₂ b₁ b₂ c₂ = abacabacabaStages a₁ a₂ b₁ b₂ c₂ := by rfl
@[simp, grind =] theorem abadabadabaStages_apply (a₁ a₂ b₁ b₂ c₂ : ℝ) :
    abadabadabaStages a₁ a₂ b₁ b₂ c₂ = abacabacabaStages a₁ a₂ b₁ b₂ c₂ := by rfl

/-- Minimum-error stage list of `ABADABADABA` (Eq. (B.9b)). -/
noncomputable def abadabadabaMinErrStages : List ForceGradientStage :=
  abadabadabaStages (62702644098210 / 1000000000000000)
    (193174566017780 / 1000000000000000) (149293739165427 / 1000000000000000)
    (220105234408407 / 1000000000000000) (966194415594 / 1000000000000000)
theorem abadabadabaMinErrStages_def : abadabadabaMinErrStages =
    abadabadabaStages (62702644098210 / 1000000000000000)
      (193174566017780 / 1000000000000000) (149293739165427 / 1000000000000000)
      (220105234408407 / 1000000000000000) (966194415594 / 1000000000000000) := by rfl
@[simp, grind =] theorem abadabadabaMinErrStages_eq : abadabadabaMinErrStages =
    abadabadabaStages (62702644098210 / 1000000000000000)
      (193174566017780 / 1000000000000000) (149293739165427 / 1000000000000000)
      (220105234408407 / 1000000000000000) (966194415594 / 1000000000000000) := by rfl

/-- Self-adjointness and consistency of `abadabadabaStages`. -/
theorem abadabadabaStages_selfAdjoint_consistent (a₁ a₂ b₁ b₂ c₂ : ℝ) :
    IsSelfAdjointStages (abadabadabaStages a₁ a₂ b₁ b₂ c₂) ∧
      IsConsistentStages (abadabadabaStages a₁ a₂ b₁ b₂ c₂) :=
  abacabacabaStages_selfAdjoint_consistent a₁ a₂ b₁ b₂ c₂

/-- Every stage of `badababadabMinErrStages` and `abadabadabaMinErrStages` satisfies the
Hessian-free denominator nonvanishing condition $b_\ell \ne 0 \vee c_\ell = 0$. -/
theorem nonDominated_hessianFree_minErr_valid :
    (∀ s ∈ badababadabMinErrStages, s.b ≠ 0 ∨ s.c = 0) ∧
      (∀ s ∈ abadabadabaMinErrStages, s.b ≠ 0 ∨ s.c = 0) := by
  constructor
  · intro s hs
    simp only [badababadabMinErrStages_eq, badababadabStages_apply, List.mem_cons,
      List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [right; left; right; right; left; right] <;> norm_num
  · intro s hs
    simp only [abadabadabaMinErrStages_eq, abadabadabaStages_apply, abacabacabaStages_apply,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [right; left; right; left; right; right] <;> norm_num

end NonDominatedTemplates

end Papers.arxiv_2506_08813
