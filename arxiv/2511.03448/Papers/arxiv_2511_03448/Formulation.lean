module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhaval Pujara, Ankur Sinha, "A Review of
   Bilevel Optimization: Methods, Emerging Applications, and Recent Advancements",
   arXiv:2511.03448 (v2), https://arxiv.org/abs/2511.03448v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Bilevel.Classical
public import PaperLib.Optimization.Bilevel.Existence
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Topology.Order.Compact

/-!
# Bilevel Formulation, Choice Mappings, and Existence Theorems (`arXiv:2511.03448v2`, Section 2)

Formalizes Section 2 ("Bilevel Formulation") of Dhaval Pujara and Ankur Sinha,
*"A Review of Bilevel Optimization: Methods, Emerging Applications, and Recent Advancements"*
(`arXiv:2511.03448v2`), under standard Lean axioms on canonical `Optimization.Bilevel` carriers:

- **Definition 1 (Eqs. (1)–(3)) and Table 1**:
  `EuclideanBilevelProgram`, lower-level feasible mapping `Ω`,
  constraint region `Φ`, reaction mapping `Ψ`, inducible region `I`, optimal value function `φ`,
  and attained minimum characterization.
- **Definition 2 (Eqs. (5)–(7))**: set-valued
  reaction-mapping reformulation, exact equivalence with Definition 1, and relation between `I`
  and the reaction graph `gph Ψ`.
- **Optimistic Position (Eqs. (8)–(11)) and Theorem 1**: optimistic choice set `ψ^o`,
  single-valued choice-function formulation under singleton/uncoupled assumptions, and existence of
  an optimistic bilevel optimum under lower-level MFCQ on `pr₁(Φ) ×_slice Ω`.
- **Pessimistic Position (Eqs. (12)–(15)) and Theorem 2**: pessimistic choice set `ψ^p`,
  single-valued choice-function formulation, existence of a pessimistic bilevel optimum under
  uncoupled upper constraints, and existence under coupled upper constraints when `Ψ(x)` is
  nonempty on `pr₁(Φ)` and `I^p` is nonempty.

## Main declarations

- `Papers.arxiv_2511_03448.EuclideanBilevelProgram`
- `Papers.arxiv_2511_03448.mem_inducibleRegion_iff_bilevel_constraints`
- `Papers.arxiv_2511_03448.inducibleRegion_eq_constraintSet_inter_reactionGraph`
- `Papers.arxiv_2511_03448.inducibleRegion_eq_reactionGraph_of_no_upperCon`
- `Papers.arxiv_2511_03448.lowerValue_eq_of_mem_reactionSet`
- `Papers.arxiv_2511_03448.IsOptimisticChoiceFn`,
  `Papers.arxiv_2511_03448.isOptimisticOptimum_iff_choiceFn_of_uncoupled`
- `Papers.arxiv_2511_03448.optimistic_bilevel_optimum_exists`,
  `Papers.arxiv_2511_03448.optimistic_bilevel_optimum_exists_of_contDiff`
- `Papers.arxiv_2511_03448.IsPessimisticChoiceFn`,
  `Papers.arxiv_2511_03448.isPessimisticOptimum_iff_choiceFn`
- `Papers.arxiv_2511_03448.pessimistic_bilevel_optimum_exists_of_uncoupled`,
  `Papers.arxiv_2511_03448.pessimistic_bilevel_optimum_exists_of_coupled`

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.03448v2`):
- Definition 1 (`main.tex:166-177`, Eqs. (1)–(3)):
  `EuclideanBilevelProgram`, `mem_inducibleRegion_iff_bilevel_constraints`.
- Definition 2 (`main.tex:181-194`, Eqs. (5)–(7)) and Table 1 (`main.tex:246-306`):
  `inducibleRegion_eq_constraintSet_inter_reactionGraph`,
  `inducibleRegion_eq_reactionGraph_of_no_upperCon`, `lowerValue_eq_of_mem_reactionSet`.
- Optimistic formulation (`main.tex:198-212`, Eqs. (8)–(11)):
  `IsOptimisticChoiceFn`, `optimisticChoiceFn_unique_of_subsingleton`,
  `isOptimisticOptimum_iff_choiceFn_of_uncoupled`.
- Theorem 1 (`main.tex:215-217`): `optimistic_bilevel_optimum_exists`,
  `optimistic_bilevel_optimum_exists_of_contDiff`.
- Pessimistic formulation (`main.tex:221-235`, Eqs. (12)–(15)):
  `IsPessimisticChoiceFn`, `pessimisticChoiceFn_unique_of_subsingleton`,
  `isPessimisticOptimum_iff_choiceFn`.
- Theorem 2 (`main.tex:238-240`):
  `pessimistic_bilevel_optimum_exists_of_uncoupled`,
  `pessimistic_bilevel_optimum_exists_of_coupled`.

## Formalization Notes

See `README.md#formalization-notes`:
1. In Theorem 1, "the Mangasarian-Fromowitz constraint qualification
   holds at all points" must be interpreted as lower-level (parametric) MFCQ (`HasLowerMFCQ`) at
   every `(x, y)` with `x ∈ pr₁(Φ)` and `y ∈ Ω(x)` (rather than joint `(x, y)`-MFCQ or MFCQ
   restricted only to `Φ`); smooth polynomial counterexamples are proved in `Examples.lean`.
2. In Theorem 2, the statement holds as written when upper-level
   constraints are uncoupled (`G_p(x)` independent of `y`); when coupled upper constraints
   `G_p(x, y) ≤ 0` are permitted, existence additionally requires `Ψ(x)` to be nonempty for every
   `x ∈ pr₁(Φ)` and the pessimistic feasible set `I^p` to be nonempty, as shown by smooth
   counterexamples in `Examples.lean`.
-/

namespace Papers.arxiv_2511_03448

open Set Filter Optimization Optimization.Bilevel
open scoped Topology ContDiff

public section

/-! ### 1. Bilevel Problem Formulation and Set-Valued Mappings -/

/-- A Euclidean continuous bilevel optimization problem with upper-level decision vector
`x ∈ ℝ^n`, lower-level decision vector `y ∈ ℝ^m`, `P` upper-level inequality constraints
`G_p(x, y) ≤ 0`, and `Q` lower-level inequality constraints `g_q(x, y) ≤ 0`, represented by the
canonical `Optimization.Bilevel.BilevelProgram` carrier. -/
abbrev EuclideanBilevelProgram (n m P Q : ℕ) : Type :=
  BilevelProgram (Fin n → ℝ) (Fin m → ℝ) (Fin P) (Fin Q)

section Mappings

variable {U L ιU ιL : Type*} (prob : BilevelProgram U L ιU ιL)

/-- Equivalence between membership `(x, y) ∈ prob.inducibleRegion` in the set-valued
reaction-mapping formulation and simultaneous satisfaction of the upper-level inequalities,
lower-level inequalities, and parametric lower-level optimality. -/
theorem mem_inducibleRegion_iff_bilevel_constraints (x : U) (y : L) :
    (x, y) ∈ prob.inducibleRegion ↔
      (∀ p, prob.upperCon p x y ≤ 0) ∧
        (∀ q, prob.lowerCon q x y ≤ 0) ∧
        ∀ y', (∀ q, prob.lowerCon q x y' ≤ 0) → prob.lowerObj x y ≤ prob.lowerObj x y' := by
  simp only [BilevelProgram.mem_inducibleRegion_iff, BilevelProgram.mem_constraintSet_iff,
    BilevelProgram.mem_reactionSet_iff, BilevelProgram.mem_lowerFeasibleSet_iff]
  tauto

/-- Decomposition of the inducible region `I` as the intersection of the constraint set `Φ` with
the graph `{z | z.2 ∈ Ψ(z.1)}` of the reaction mapping `Ψ`. -/
theorem inducibleRegion_eq_constraintSet_inter_reactionGraph :
    prob.inducibleRegion = prob.constraintSet ∩ {z : U × L | z.2 ∈ prob.reactionSet z.1} := by
  ext z
  simp [BilevelProgram.mem_inducibleRegion_iff]

/-- When no upper-level constraints are present (`IsEmpty ιU`), the inducible region `I` coincides
with the graph `{(x, y) | y ∈ Ψ(x)}` of the reaction mapping. -/
theorem inducibleRegion_eq_reactionGraph_of_no_upperCon [IsEmpty ιU] :
    prob.inducibleRegion = {z : U × L | z.2 ∈ prob.reactionSet z.1} := by
  ext ⟨x, y⟩
  simp [BilevelProgram.mem_inducibleRegion_iff, BilevelProgram.mem_constraintSet_iff,
    BilevelProgram.mem_reactionSet_iff, BilevelProgram.mem_lowerFeasibleSet_iff]

/-- Whenever `y ∈ Ψ(x)`, the lower-level optimal value function `φ(x)` equals the attained
lower-level objective value `f(x, y)`. -/
theorem lowerValue_eq_of_mem_reactionSet {x : U} {y : L} (hy : y ∈ prob.reactionSet x) :
    prob.lowerValue x = prob.lowerObj x y := by
  rcases (prob.mem_reactionSet_iff).mp hy with ⟨hyΩ, hmin⟩
  rw [BilevelProgram.lowerValue_apply]
  have hleast : IsLeast (prob.lowerObj x '' prob.lowerFeasibleSet x) (prob.lowerObj x y) :=
    ⟨⟨y, hyΩ, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmin z hz⟩
  exact hleast.csInf_eq

end Mappings

/-! ### 2. Optimistic Position and Existence of Optimistic Optima -/

section Optimistic

variable {U L ιU ιL : Type*}

/-- A single-valued follower choice function `ψ^o : U → L` represents the optimistic follower
position if `ψ^o(x) ∈ prob.optimisticChoice x` whenever the optimistic choice set is nonempty. -/
def IsOptimisticChoiceFn (prob : BilevelProgram U L ιU ιL) (ψo : U → L) : Prop :=
  ∀ x, (prob.optimisticChoice x).Nonempty → ψo x ∈ prob.optimisticChoice x

theorem isOptimisticChoiceFn_def (prob : BilevelProgram U L ιU ιL) (ψo : U → L) :
    IsOptimisticChoiceFn prob ψo =
      (∀ x, (prob.optimisticChoice x).Nonempty → ψo x ∈ prob.optimisticChoice x) := by rfl

@[simp]
lemma isOptimisticChoiceFn_iff {prob : BilevelProgram U L ιU ιL} {ψo : U → L} :
    IsOptimisticChoiceFn prob ψo ↔
      ∀ x, (prob.optimisticChoice x).Nonempty → ψo x ∈ prob.optimisticChoice x := by rfl

/-- When the optimistic choice set `argmin_{y ∈ Ψ(x)} F(x, y)` is a subsingleton, any two
optimistic choice functions agree at `x` whenever `prob.optimisticChoice x` is nonempty. -/
theorem optimisticChoiceFn_unique_of_subsingleton {prob : BilevelProgram U L ιU ιL}
    {ψ₁ ψ₂ : U → L} (h₁ : IsOptimisticChoiceFn prob ψ₁) (h₂ : IsOptimisticChoiceFn prob ψ₂)
    {x : U} (hne : (prob.optimisticChoice x).Nonempty)
    (hsub : (prob.optimisticChoice x).Subsingleton) :
    ψ₁ x = ψ₂ x :=
  hsub (h₁ x hne) (h₂ x hne)

/-- Under uncoupled upper constraints and subsingleton optimistic choice sets, optimistic bilevel
optimality (`IsOptimisticOptimum`) is equivalent to minimizing `F(x, ψ^o(x))` over feasible upper
decisions with nonempty follower reaction sets. -/
theorem isOptimisticOptimum_iff_choiceFn_of_uncoupled {prob : BilevelProgram U L ιU ιL}
    (hunc : prob.IsUncoupled) {ψo : U → L} (hψ : IsOptimisticChoiceFn prob ψo)
    (hne : ∀ x, x ∈ Prod.fst '' prob.constraintSet → (prob.reactionSet x).Nonempty →
      (prob.optimisticChoice x).Nonempty)
    (hsub : ∀ x, (prob.optimisticChoice x).Subsingleton) (z : U × L) :
    prob.IsOptimisticOptimum z ↔
      (z ∈ prob.constraintSet ∧ z.2 = ψo z.1 ∧ (prob.reactionSet z.1).Nonempty) ∧
        ∀ x, (x, ψo x) ∈ prob.constraintSet → (prob.reactionSet x).Nonempty →
          prob.upperObj z.1 z.2 ≤ prob.upperObj x (ψo x) := by
  rw [prob.isOptimisticOptimum_iff_optimisticChoice_uncoupled hunc hne]
  constructor
  · rintro ⟨hzΦ, hzψ, hmin⟩
    have hzΨ_ne : (prob.reactionSet z.1).Nonempty :=
      ⟨z.2, ((prob.mem_optimisticChoice_iff).mp hzψ).1⟩
    have hz_ne : (prob.optimisticChoice z.1).Nonempty := ⟨z.2, hzψ⟩
    have hz_eq : z.2 = ψo z.1 := hsub z.1 hzψ (hψ z.1 hz_ne)
    refine ⟨⟨hzΦ, hz_eq, hzΨ_ne⟩, fun x hxΦ hxΨ ↦ ?_⟩
    have hx_ne : (prob.optimisticChoice x).Nonempty := hne x ⟨(x, ψo x), hxΦ, rfl⟩ hxΨ
    exact hmin (x, ψo x) hxΦ (hψ x hx_ne)
  · rintro ⟨⟨hzΦ, hz_eq, hzΨ_ne⟩, hmin⟩
    have hz_ne : (prob.optimisticChoice z.1).Nonempty := hne z.1 ⟨z, hzΦ, rfl⟩ hzΨ_ne
    have hzψ : z.2 ∈ prob.optimisticChoice z.1 := hz_eq ▸ hψ z.1 hz_ne
    refine ⟨hzΦ, hzψ, fun w hwΦ hwψ ↦ ?_⟩
    have hwΨ_ne : (prob.reactionSet w.1).Nonempty :=
      ⟨w.2, ((prob.mem_optimisticChoice_iff).mp hwψ).1⟩
    have hw_ne : (prob.optimisticChoice w.1).Nonempty := ⟨w.2, hwψ⟩
    have hw_eq : w.2 = ψo w.1 := hsub w.1 hwψ (hψ w.1 hw_ne)
    rw [hw_eq]
    exact hmin w.1 (hw_eq ▸ hwΦ) hwΨ_ne

/-- Existence of an optimistic bilevel optimum for a Euclidean bilevel problem on `ℝ^n × ℝ^m`: if
`F`, `f`, and `G_p` are continuous, each `g_q` is `C¹`, the constraint region `Φ` is compact,
parametric lower-level MFCQ holds at every `(x, y)` with `x ∈ pr₁(Φ)` and `y ∈ Ω(x)`, and the
inducible region `I` is nonempty, then an optimistic bilevel optimum exists. -/
theorem optimistic_bilevel_optimum_exists {n m P Q : ℕ}
    (prob : EuclideanBilevelProgram n m P Q)
    (hF : Continuous (Function.uncurry prob.upperObj))
    (hf : Continuous (Function.uncurry prob.lowerObj))
    (hG : ∀ p, Continuous (Function.uncurry (prob.upperCon p)))
    (hg : ∀ q, ContDiff ℝ 1 (Function.uncurry (prob.lowerCon q)))
    (hΦ_comp : IsCompact prob.constraintSet)
    (hmfcq : ∀ x ∈ Prod.fst '' prob.constraintSet, ∀ y ∈ prob.lowerFeasibleSet x,
      prob.HasLowerMFCQ x y)
    (hFeas : prob.inducibleRegion.Nonempty) :
    ∃ z : (Fin n → ℝ) × (Fin m → ℝ), prob.IsOptimisticOptimum z :=
  prob.exists_isOptimisticOptimum_of_hasLowerMFCQ hF hG hf hg hΦ_comp hFeas hmfcq

/-- Existence of an optimistic bilevel optimum for a `C^k` smooth (`1 ≤ k`) Euclidean bilevel
problem with compact constraint region `Φ`, parametric lower-level MFCQ on `pr₁(Φ) ×_slice Ω`,
and nonempty inducible region `I`. -/
theorem optimistic_bilevel_optimum_exists_of_contDiff {n m P Q : ℕ} {k : WithTop ℕ∞}
    (hk : 1 ≤ k) (prob : EuclideanBilevelProgram n m P Q)
    (hF : ContDiff ℝ k (Function.uncurry prob.upperObj))
    (hf : ContDiff ℝ k (Function.uncurry prob.lowerObj))
    (hG : ∀ p, ContDiff ℝ k (Function.uncurry (prob.upperCon p)))
    (hg : ∀ q, ContDiff ℝ k (Function.uncurry (prob.lowerCon q)))
    (hΦ_comp : IsCompact prob.constraintSet)
    (hmfcq : ∀ x ∈ Prod.fst '' prob.constraintSet, ∀ y ∈ prob.lowerFeasibleSet x,
      prob.HasLowerMFCQ x y)
    (hFeas : prob.inducibleRegion.Nonempty) :
    ∃ z : (Fin n → ℝ) × (Fin m → ℝ), prob.IsOptimisticOptimum z :=
  optimistic_bilevel_optimum_exists prob hF.continuous hf.continuous
    (fun p ↦ (hG p).continuous) (fun q ↦ (hg q).of_le hk) hΦ_comp hmfcq hFeas

end Optimistic

/-! ### 3. Pessimistic Position and Existence of Pessimistic Optima -/

section Pessimistic

variable {U L ιU ιL : Type*}

/-- A single-valued follower choice function `ψ^p : U → L` represents the pessimistic follower
position if `ψ^p(x) ∈ prob.pessimisticChoice x` whenever the pessimistic choice set is nonempty. -/
def IsPessimisticChoiceFn (prob : BilevelProgram U L ιU ιL) (ψp : U → L) : Prop :=
  ∀ x, (prob.pessimisticChoice x).Nonempty → ψp x ∈ prob.pessimisticChoice x

theorem isPessimisticChoiceFn_def (prob : BilevelProgram U L ιU ιL) (ψp : U → L) :
    IsPessimisticChoiceFn prob ψp =
      (∀ x, (prob.pessimisticChoice x).Nonempty → ψp x ∈ prob.pessimisticChoice x) := by rfl

@[simp]
lemma isPessimisticChoiceFn_iff {prob : BilevelProgram U L ιU ιL} {ψp : U → L} :
    IsPessimisticChoiceFn prob ψp ↔
      ∀ x, (prob.pessimisticChoice x).Nonempty → ψp x ∈ prob.pessimisticChoice x := by rfl

/-- When the pessimistic choice set `argmax_{y ∈ Ψ(x)} F(x, y)` is a subsingleton, any two
pessimistic choice functions agree at `x` whenever `prob.pessimisticChoice x` is nonempty. -/
theorem pessimisticChoiceFn_unique_of_subsingleton {prob : BilevelProgram U L ιU ιL}
    {ψ₁ ψ₂ : U → L} (h₁ : IsPessimisticChoiceFn prob ψ₁) (h₂ : IsPessimisticChoiceFn prob ψ₂)
    {x : U} (hne : (prob.pessimisticChoice x).Nonempty)
    (hsub : (prob.pessimisticChoice x).Subsingleton) :
    ψ₁ x = ψ₂ x :=
  hsub (h₁ x hne) (h₂ x hne)

/-- Under subsingleton pessimistic choice sets, pessimistic bilevel optimality
(`IsPessimisticOptimum`) coincides with minimizing `F(x, ψ^p(x))` over points `(x, ψ^p(x)) ∈ Φ`
where the pessimistic choice set is nonempty. -/
theorem isPessimisticOptimum_iff_choiceFn {prob : BilevelProgram U L ιU ιL}
    {ψp : U → L} (hψ : IsPessimisticChoiceFn prob ψp)
    (hsub : ∀ x, (prob.pessimisticChoice x).Subsingleton) (z : U × L) :
    prob.IsPessimisticOptimum z ↔
      (z ∈ prob.constraintSet ∧ z.2 = ψp z.1 ∧ (prob.pessimisticChoice z.1).Nonempty) ∧
        ∀ x, (x, ψp x) ∈ prob.constraintSet → (prob.pessimisticChoice x).Nonempty →
          prob.upperObj z.1 z.2 ≤ prob.upperObj x (ψp x) := by
  rw [BilevelProgram.isPessimisticOptimum_iff]
  constructor
  · rintro ⟨hzIp, hmin⟩
    rcases (prob.mem_pessimisticSet_iff).mp hzIp with ⟨hzΦ, hzψ⟩
    have hz_ne : (prob.pessimisticChoice z.1).Nonempty := ⟨z.2, hzψ⟩
    have hz_eq : z.2 = ψp z.1 := hsub z.1 hzψ (hψ z.1 hz_ne)
    refine ⟨⟨hzΦ, hz_eq, hz_ne⟩, fun x hxΦ hx_ne ↦ ?_⟩
    exact hmin (x, ψp x) ((prob.mem_pessimisticSet_iff).mpr ⟨hxΦ, hψ x hx_ne⟩)
  · rintro ⟨⟨hzΦ, hz_eq, hz_ne⟩, hmin⟩
    have hzψ : z.2 ∈ prob.pessimisticChoice z.1 := hz_eq ▸ hψ z.1 hz_ne
    refine ⟨(prob.mem_pessimisticSet_iff).mpr ⟨hzΦ, hzψ⟩, fun w hwIp ↦ ?_⟩
    rcases (prob.mem_pessimisticSet_iff).mp hwIp with ⟨hwΦ, hwψ⟩
    have hw_ne : (prob.pessimisticChoice w.1).Nonempty := ⟨w.2, hwψ⟩
    have hw_eq : w.2 = ψp w.1 := hsub w.1 hwψ (hψ w.1 hw_ne)
    rw [hw_eq]
    exact hmin w.1 (hw_eq ▸ hwΦ) hw_ne

/-- Existence of a pessimistic bilevel optimum under uncoupled upper constraints: if `F, f, G_p`
and `g_q` are continuous, upper-level constraints depend only on `x`, `Φ` is nonempty and compact,
and the set-valued reaction mapping `Ψ` is lower hemicontinuous on `pr₁(Φ)`, then a pessimistic
bilevel optimum exists. -/
theorem pessimistic_bilevel_optimum_exists_of_uncoupled {n m P Q : ℕ}
    (prob : EuclideanBilevelProgram n m P Q) (hunc : prob.IsUncoupled)
    (hF : Continuous (Function.uncurry prob.upperObj))
    (hf : Continuous (Function.uncurry prob.lowerObj))
    (hG : ∀ p, Continuous (Function.uncurry (prob.upperCon p)))
    (hg : ∀ q, Continuous (Function.uncurry (prob.lowerCon q)))
    (hΦ_ne : prob.constraintSet.Nonempty)
    (hΦ_comp : IsCompact prob.constraintSet)
    (hΨ_lsc : LowerHemicontinuousOn prob.reactionSet (Prod.fst '' prob.constraintSet)) :
    ∃ z : (Fin n → ℝ) × (Fin m → ℝ), prob.IsPessimisticOptimum z :=
  prob.exists_isPessimisticOptimum_of_uncoupled hunc hF hG hg hf hΦ_ne hΦ_comp hΨ_lsc

/-- Existence of a pessimistic bilevel optimum under general coupled upper constraints: if `F, f`,
`G_p`, and `g_q` are continuous, `Φ` is compact, `Ψ(x)` is nonempty for every `x ∈ pr₁(Φ)`, `Ψ`
is lower hemicontinuous on `pr₁(Φ)`, and the pessimistic feasible set `I^p` is nonempty, then a
pessimistic bilevel optimum exists. -/
theorem pessimistic_bilevel_optimum_exists_of_coupled {n m P Q : ℕ}
    (prob : EuclideanBilevelProgram n m P Q)
    (hF : Continuous (Function.uncurry prob.upperObj))
    (hf : Continuous (Function.uncurry prob.lowerObj))
    (hG : ∀ p, Continuous (Function.uncurry (prob.upperCon p)))
    (hg : ∀ q, Continuous (Function.uncurry (prob.lowerCon q)))
    (hΦ_comp : IsCompact prob.constraintSet)
    (hΨ_ne : ∀ x ∈ Prod.fst '' prob.constraintSet, (prob.reactionSet x).Nonempty)
    (hΨ_lsc : LowerHemicontinuousOn prob.reactionSet (Prod.fst '' prob.constraintSet))
    (hIp_ne : prob.pessimisticSet.Nonempty) :
    ∃ z : (Fin n → ℝ) × (Fin m → ℝ), prob.IsPessimisticOptimum z :=
  (prob.exists_isPessimisticOptimum_of_coupled hF hG hg hf hΦ_comp hΨ_ne hΨ_lsc hIp_ne).2.2

end Pessimistic

end

end Papers.arxiv_2511_03448
