module

/- Source paper attribution (adapted work):
Tatsuhiko Yagasaki, "Note on the induced metric on power sets of groups",
arXiv:2504.04184 (2025-04-05), https://arxiv.org/abs/2504.04184.
Original paper copyright (c) 2025 Tatsuhiko Yagasaki, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Quandle
public import Papers.arxiv_2504_04184.PowerSetMetric

import Mathlib.Tactic.IntervalCases

/-!
# Word Metrics in Group Actions

This module formalizes Section 5 ("Word metrics in group actions") of Tatsuhiko Yagasaki,
*Note on the induced metric on power sets of groups* (`arXiv:2504.04184v1`, `Metric_SG.tex`),
developing word metrics and induced Hausdorff metrics on a right `G`-set `X`, orbit maps,
examples on right translation and quandles, equivariant morphisms of right actions, and
symmetry-induced inequalities and isometries under anti-homomorphic actions.

## Main declarations

- `MulAction.orbitMap`, `MulAction.actRight`, `MulAction.setRightAct`: orbit map `η_x`,
  right-translation permutation `η^a`, and set-action product `A S` for `[MulAction Gᵐᵒᵖ X]`.
- `MulAction.orbitMap_injective_iff_free_on_orbit`: `η_x` is injective iff the `G`-action on
  the orbit `Set.range (orbitMap x)` is free.
- `MulAction.actionWordDist`: extended word metric `d_S^X` on `X` induced by a subset `S ⊆ G`,
  with `Metric.asymHausdorff (actionWordDist S)` characterizations and all parts of
  `\label{fact_d_S}`.
- `MulAction.magmaAutOpRightAction`, `MulAction.quandleInnerSym`, `MulAction.quandleInn`,
  `MulAction.quandleDis`: right action of `(MulAut X)ᵐᵒᵖ` on a magma `(X, *)`, inner symmetries
  `σ_a` for a quandle `X`, and inner/displacement subgroups `Inn(X)` and `Dis(X)`.
- `MulAction.orbitMap_isAsymOneLipschitz`, `MulAction.orbitMap_isAsymIsometric_of_injective`,
  `MulAction.actionWordDist_le_nuH_mul`: orbit-map 1-Lipschitz/isometry theorems and
  comparison `d_S^X ≤ ν_H(S, T) * d_T^X`.
- `MulAction.actionLogDistMap`, `MulAction.quotActionLogDistMap`,
  `MulAction.actionLogDistMap_isAsymOneLipschitz_sym`,
  `MulAction.funcMulMetric_actionWordDist_eq_nuH`,
  `MulAction.actionLogDistMap_isAsymIsometric_sym`: function-space embedding of `S''(G)*`
  and `QuotSubsets G` into `({p : X × X // p.1 ≠ p.2} → ℝ≥0∞, μ̂)`.
- `MulAction.RightActionHom`, `MulAction.RightActionEnd`, `MulAction.RightActionAut`:
  equivariant maps `(f, φ) : (X, G) → (Y, H)`, endomorphism monoid, and automorphism group.
- `MulAction.IsAntiHom`, `MulAction.IsPhiInvSet`: anti-homomorphisms `Φ : M → RightActionEnd X G`,
  `Φ`-invariant subsets, set/power equivariance identities, monotonicity and invariance of
  `actionWordDist` under `Φ`, subsemigroup/subgroup specializations, and
  `MulAction.canonicalInnerAntiHom`.

## Source correspondence

- Notation 5.1, Fact 5.1, Definition 5.1, `\label{fact_d_S}` (all parts (1)–(5)), Example 5.1,
  `\label{fact_eta}` (1)–(2), and Proposition 5.1 in Section 5.1 of `Metric_SG.tex`
  (`arXiv:2504.04184v1`).
- Notation 5.2, Notation 5.3, Fact 5.4, `\label{fact_sym_d_S}`, `\label{exp_sym}`, and
  Example 5.3 in Section 5.2 of `Metric_SG.tex` (`arXiv:2504.04184v1`).
-/

@[expose] public section

open scoped Pointwise ENNReal NNReal

namespace Papers.arxiv_2504_04184

namespace MulAction

/-! ### Section 5.1: Orbit maps, set-action products, and action word metrics -/

section ActionOperations

variable {G : Type*} [Group G] {X : Type*} [MulAction Gᵐᵒᵖ X]

/-- The orbit map `η_x : G → X` sending `a ↦ MulOpposite.op a • x`. -/
def orbitMap (x : X) (a : G) : X := MulOpposite.op a • x
lemma orbitMap_def (x : X) (a : G) : orbitMap x a = MulOpposite.op a • x := rfl
@[simp, grind =] lemma orbitMap_apply (x : X) (a : G) :
    orbitMap x a = MulOpposite.op a • x := rfl

/-- The bijection `η^a : X ≃ X` given by right action by `a : G`. -/
def actRight (a : G) : X ≃ X :=
  MulAction.toPerm (MulOpposite.op a)
lemma actRight_def (a : G) : actRight (X := X) a = MulAction.toPerm (MulOpposite.op a) := rfl
@[simp, grind =] lemma actRight_apply (a : G) (x : X) :
    actRight a x = MulOpposite.op a • x := rfl
@[simp, grind =] lemma actRight_symm_apply (a : G) (x : X) :
    (actRight a).symm x = MulOpposite.op a⁻¹ • x := by simp [actRight, MulOpposite.op_inv]

/-- `η_x` is injective if and only if the action of `G` on the orbit `Set.range (orbitMap x)` is
free. -/
theorem orbitMap_injective_iff_free_on_orbit (x : X) :
    Function.Injective (orbitMap (G := G) x) ↔
      ∀ y ∈ Set.range (orbitMap (G := G) x), ∀ a : G, MulOpposite.op a • y = y → a = 1 := by
  constructor
  · intro hinj y hy a ha
    rcases hy with ⟨b, rfl⟩
    have hmul : MulOpposite.op (b * a) • x = MulOpposite.op b • x := by
      rw [MulOpposite.op_mul, mul_smul]; exact ha
    exact mul_left_cancel ((hinj hmul).trans (mul_one b).symm)
  · intro hfree a b hab
    have hfix : MulOpposite.op (a⁻¹ * b) • (MulOpposite.op a • x) = MulOpposite.op a • x := by
      rw [smul_smul, ← MulOpposite.op_mul, mul_inv_cancel_left]
      exact hab.symm
    have h1 := hfree (MulOpposite.op a • x) ⟨a, rfl⟩ (a⁻¹ * b) hfix
    exact inv_mul_eq_one.mp h1

/-- The right-action product `A S = { MulOpposite.op s • x | x ∈ A, s ∈ S } ⊆ X`. -/
def setRightAct (A : Set X) (S : Set G) : Set X :=
  {y | ∃ x ∈ A, ∃ s ∈ S, MulOpposite.op s • x = y}
lemma setRightAct_def (A : Set X) (S : Set G) :
    setRightAct A S = {y | ∃ x ∈ A, ∃ s ∈ S, MulOpposite.op s • x = y} := rfl
@[simp, grind =] lemma mem_setRightAct {A : Set X} {S : Set G} {y : X} :
    y ∈ setRightAct A S ↔ ∃ x ∈ A, ∃ s ∈ S, MulOpposite.op s • x = y := Iff.rfl

lemma mem_setRightAct_singleton {x y : X} {S : Set G} :
    y ∈ setRightAct {x} S ↔ ∃ s ∈ S, MulOpposite.op s • x = y := by simp [setRightAct]

lemma mem_setRightAct_singleton_iff_inv {x y : X} {S : Set G} :
    y ∈ setRightAct {x} S ↔ x ∈ setRightAct {y} S⁻¹ := by
  simp only [mem_setRightAct_singleton, Set.mem_inv]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s⁻¹, by simpa using hs, ?_⟩
    rw [smul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s⁻¹, hs, ?_⟩
    rw [smul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]

lemma mem_setRightAct_singleton_pow_iff_inv {x y : X} (S : Set G) (n : ℕ) :
    y ∈ setRightAct {x} (S ^ n) ↔ x ∈ setRightAct {y} (S⁻¹ ^ n) := by
  rw [mem_setRightAct_singleton_iff_inv, Group.set_pow_inv]

lemma mem_setRightAct_singleton_setPowLe_iff_inv {x y : X} (S : Set G) (n : ℕ) :
    y ∈ setRightAct {x} (Group.setPowLe S n) ↔ x ∈ setRightAct {y} (Group.setPowLe S⁻¹ n) := by
  rw [mem_setRightAct_singleton_iff_inv, Group.setPowLe_inv]

lemma mem_setRightAct_singleton_setPowInf_iff_inv {x y : X} (S : Set G) :
    y ∈ setRightAct {x} (Group.setPowInf S) ↔ x ∈ setRightAct {y} (Group.setPowInf S⁻¹) := by
  rw [mem_setRightAct_singleton_iff_inv, Group.setPowInf_inv]

lemma setRightAct_mono {A B : Set X} {S T : Set G} (hA : A ⊆ B) (hS : S ⊆ T) :
    setRightAct A S ⊆ setRightAct B T :=
  fun _ ⟨x, hx, s, hs, h⟩ ↦ ⟨x, hA hx, s, hS hs, h⟩

lemma setRightAct_assoc (A : Set X) (S T : Set G) :
    setRightAct (setRightAct A S) T = setRightAct A (S * T) := by
  ext z; simp only [mem_setRightAct, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨x, hx, s, hs, rfl⟩, t, ht, rfl⟩
    exact ⟨x, hx, s * t, ⟨s, hs, t, ht, rfl⟩, by rw [MulOpposite.op_mul, mul_smul]⟩
  · rintro ⟨x, hx, _, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨MulOpposite.op s • x, ⟨x, hx, s, hs, rfl⟩, t, ht, by rw [MulOpposite.op_mul, mul_smul]⟩

lemma setRightAct_iUnion_right {ι : Type*} (A : Set X) (S : ι → Set G) :
    setRightAct A (⋃ i, S i) = ⋃ i, setRightAct A (S i) := by
  ext y; simp only [mem_setRightAct, Set.mem_iUnion]
  exact ⟨fun ⟨x, hx, s, ⟨i, hi⟩, h⟩ ↦ ⟨i, x, hx, s, hi, h⟩,
    fun ⟨i, x, hx, s, hi, h⟩ ↦ ⟨x, hx, s, ⟨i, hi⟩, h⟩⟩

@[simp, grind =] lemma setRightAct_one (A : Set X) : setRightAct A (1 : Set G) = A := by
  ext y; simp only [mem_setRightAct, Set.mem_one]
  refine ⟨fun ⟨x, hx, s, hs, h⟩ ↦ ?_, fun hy ↦ ⟨y, hy, 1, rfl, by simp⟩⟩
  subst hs; simpa [← h] using hx

lemma setRightAct_pow_zero (A : Set X) (S : Set G) :
    setRightAct A (S ^ 0) = A := by rw [pow_zero, setRightAct_one]

lemma setRightAct_setPowInf (A : Set X) (S : Set G) :
    setRightAct A (Group.setPowInf S) = ⋃ n : ℕ, setRightAct A (S ^ n) := by
  rw [Group.setPowInf_def, setRightAct_iUnion_right]

lemma setRightAct_setPowLe (A : Set X) (S : Set G) (n : ℕ) :
    setRightAct A (Group.setPowLe S n) = ⋃ k ≤ n, setRightAct A (S ^ k) := by
  ext y; simp only [mem_setRightAct, Group.mem_setPowLe, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨x, hx, s, ⟨k, hk, hs⟩, h⟩ ↦ ⟨k, hk, x, hx, s, hs, h⟩,
    fun ⟨k, hk, x, hx, s, hs, h⟩ ↦ ⟨x, hx, s, ⟨k, hk, hs⟩, h⟩⟩

lemma subset_setRightAct_of_one_mem {A : Set X} {S : Set G} (h1 : (1 : G) ∈ S) :
    A ⊆ setRightAct A S := fun x hx ↦ ⟨x, hx, 1, h1, by simp⟩

lemma subset_setRightAct_setPowLe (A : Set X) (S : Set G) (n : ℕ) :
    A ⊆ setRightAct A (Group.setPowLe S n) :=
  subset_setRightAct_of_one_mem (Group.one_mem_setPowLe S n)

lemma setRightAct_singleton_right_op (A : Set X) (a : G) :
    setRightAct A {a} = actRight a '' A := by
  ext y; simp only [mem_setRightAct, Set.mem_singleton_iff, Set.mem_image, actRight_apply]
  exact ⟨fun ⟨x, hx, _, rfl, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, a, rfl, h⟩⟩

lemma setRightAct_singleton_conjSet (A : Set X) (S : Set G) (a : G) :
    setRightAct (actRight a '' A) (Group.conjSet S {a}) =
      actRight a '' setRightAct A S := by
  rw [← setRightAct_singleton_right_op, setRightAct_assoc, ← setRightAct_singleton_right_op,
    setRightAct_assoc]
  congr 1; ext g; simp only [Set.mem_mul, Set.mem_singleton_iff, Group.mem_conjSet]
  constructor
  · rintro ⟨_, rfl, _, ⟨s, hs, b, rfl, rfl⟩, rfl⟩
    exact ⟨s, hs, b, rfl, by group⟩
  · rintro ⟨s, hs, b, rfl, rfl⟩
    exact ⟨b, rfl, b⁻¹ * s * b, ⟨s, hs, b, rfl, rfl⟩, by group⟩

end ActionOperations

section ActionWordDist

variable {G : Type*} [Group G] {X : Type*} [MulAction Gᵐᵒᵖ X]

/-- The extended word metric `d_S^X(x, y) = inf { n ∈ ℕ | y ∈ x S^n }` induced by a subset
`S ⊆ G` acting on `X` from the right. -/
noncomputable def actionWordDist (S : Set G) (x y : X) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : y ∈ setRightAct {x} (S ^ n)), (n : ℝ≥0∞)
lemma actionWordDist_def (S : Set G) (x y : X) :
    actionWordDist S x y = ⨅ (n : ℕ) (_ : y ∈ setRightAct {x} (S ^ n)), (n : ℝ≥0∞) := rfl

lemma actionWordDist_le_natCast_of_mem {S : Set G} {x y : X} {n : ℕ}
    (h : y ∈ setRightAct {x} (S ^ n)) : actionWordDist S x y ≤ n := iInf₂_le n h

lemma actionWordDist_values (S : Set G) (x y : X) :
    actionWordDist S x y = ⊤ ∨ ∃ n : ℕ, actionWordDist S x y = n := by
  by_cases hne : ∃ n : ℕ, y ∈ setRightAct {x} (S ^ n)
  · right; classical
    let n₀ := Nat.find hne
    refine ⟨n₀, le_antisymm (actionWordDist_le_natCast_of_mem (Nat.find_spec hne)) ?_⟩
    exact le_iInf fun m ↦ le_iInf fun hm ↦ by exact_mod_cast Nat.find_min' hne hm
  · left; simp only [actionWordDist, not_exists] at hne ⊢; simp [hne]

/-- `d_S^X(x, y) ≤ n` if and only if `y ∈ x S^{\le n}`. -/
@[simp, grind =]
theorem actionWordDist_le_natCast_iff {S : Set G} {x y : X} {n : ℕ} :
    actionWordDist S x y ≤ (n : ℝ≥0∞) ↔ y ∈ setRightAct {x} (Group.setPowLe S n) := by
  constructor
  · intro h
    have hlt : actionWordDist S x y < ((n + 1 : ℕ) : ℝ≥0∞) :=
      lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    rw [actionWordDist, iInf_lt_iff] at hlt
    rcases hlt with ⟨k, hk⟩; rw [iInf_lt_iff] at hk; rcases hk with ⟨hy, hkl⟩
    exact setRightAct_mono Set.Subset.rfl
      (Group.pow_subset_setPowLe (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hkl))) hy
  · intro h; rw [setRightAct_setPowLe] at h
    rcases Set.mem_iUnion.mp h with ⟨k, hk⟩; rcases Set.mem_iUnion.mp hk with ⟨hkn, hyk⟩
    exact (actionWordDist_le_natCast_of_mem hyk).trans (Nat.cast_le.mpr hkn)

lemma actionWordDist_le_coe_iff {S : Set G} {x y : X} {r : ℝ≥0} :
    actionWordDist S x y ≤ r ↔ y ∈ setRightAct {x} (Group.setPowLe S (Nat.floor (r : ℝ))) := by
  rcases actionWordDist_values S x y with htop | ⟨n, hn⟩
  · constructor
    · intro h; rw [htop] at h; exact (ENNReal.not_top_le_coe h).elim
    · intro hy; have hle := actionWordDist_le_natCast_iff.mpr hy; rw [htop] at hle
      exact (ENNReal.coe_ne_top (top_le_iff.mp hle)).elim
  · rw [hn, ← actionWordDist_le_natCast_iff, hn]
    constructor
    · intro h; exact_mod_cast Nat.le_floor (by exact_mod_cast h)
    · intro h
      have hnf : n ≤ Nat.floor (r : ℝ) := by exact_mod_cast h
      have hfr : ((Nat.floor (r : ℝ) : ℕ) : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
        rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        exact Nat.floor_le r.coe_nonneg
      exact (Nat.cast_le.mpr hnf).trans hfr

lemma asymClosedBall_actionWordDist (S : Set G) (x : X) (n : ℕ) :
    Metric.asymClosedBall (actionWordDist S) x n = setRightAct {x} (Group.setPowLe S n) := by
  ext y; rw [Metric.mem_asymClosedBall_iff, ← actionWordDist_le_natCast_iff]; simp

lemma asymNbhd_actionWordDist (S : Set G) (A : Set X) (n : ℕ) :
    Metric.asymNbhd (actionWordDist S) A n = setRightAct A (Group.setPowLe S n) := by
  ext y; simp only [Metric.mem_asymNbhd_iff, mem_setRightAct]
  constructor
  · rintro ⟨a, ha, hay⟩
    have hay' : actionWordDist S a y ≤ (n : ℝ≥0∞) := by simpa using hay
    rcases mem_setRightAct_singleton.mp (actionWordDist_le_natCast_iff.mp hay') with ⟨s, hs, h⟩
    exact ⟨a, ha, s, hs, h⟩
  · rintro ⟨a, ha, s, hs, h⟩
    refine ⟨a, ha, ?_⟩
    simpa using actionWordDist_le_natCast_iff.mpr (mem_setRightAct_singleton.mpr ⟨s, hs, h⟩)

lemma actionWordDist_eq_top_iff {S : Set G} {x y : X} :
    actionWordDist S x y = ⊤ ↔ y ∉ setRightAct {x} (Group.setPowInf S) := by
  rw [setRightAct_setPowInf, Set.mem_iUnion, not_exists]
  constructor
  · intro h n hn
    have hle := actionWordDist_le_natCast_of_mem hn; rw [h] at hle
    exact ENNReal.coe_ne_top (top_le_iff.mp hle)
  · intro h
    rcases actionWordDist_values S x y with htop | ⟨n, hn⟩
    · exact htop
    · exfalso
      have hle : actionWordDist S x y ≤ n := hn.le
      rw [actionWordDist_le_natCast_iff, setRightAct_setPowLe] at hle
      rcases Set.mem_iUnion.mp hle with ⟨k, hk⟩
      rcases Set.mem_iUnion.mp hk with ⟨_, hyk⟩
      exact h k hyk

@[simp, grind =]
lemma actionWordDist_self (S : Set G) (x : X) : actionWordDist S x x = 0 :=
  le_antisymm (by simpa using actionWordDist_le_natCast_of_mem (S := S) (x := x) (n := 0) (by simp))
    (by simp)

lemma actionWordDist_eq_zero_iff (S : Set G) (x y : X) :
    actionWordDist S x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hle : actionWordDist S x y ≤ ((0 : ℕ) : ℝ≥0∞) := by simpa using h.le
    rw [actionWordDist_le_natCast_iff, Group.setPowLe_zero] at hle
    change y ∈ setRightAct {x} (1 : Set G) at hle
    rw [setRightAct_one, Set.mem_singleton_iff] at hle
    exact hle.symm
  · rintro rfl; exact actionWordDist_self S x

theorem actionWordDist_triangle (S : Set G) (x y z : X) :
    actionWordDist S x z ≤ actionWordDist S x y + actionWordDist S y z := by
  by_cases h1 : actionWordDist S x y = ⊤
  · simp [h1]
  by_cases h2 : actionWordDist S y z = ⊤
  · simp [h2]
  rcases actionWordDist_values S x y with htop1 | ⟨m, hm⟩
  · exact (h1 htop1).elim
  rcases actionWordDist_values S y z with htop2 | ⟨n, hn⟩
  · exact (h2 htop2).elim
  have hm' := actionWordDist_le_natCast_iff.mp hm.le
  have hn' := actionWordDist_le_natCast_iff.mp hn.le
  have hmem : z ∈ setRightAct {x} (Group.setPowLe S (m + n)) := by
    rw [← Group.setPowLe_mul, ← setRightAct_assoc]
    exact setRightAct_mono (Set.singleton_subset_iff.mpr hm') Set.Subset.rfl hn'
  simpa [hm, hn] using actionWordDist_le_natCast_iff.mpr hmem

/-- `d_S^X` is a nondegenerate additive asymmetric metric on `X`. -/
theorem isNondegenerateAsymMetric_actionWordDist (S : Set G) :
    Metric.IsNondegenerateAsymMetric (actionWordDist (X := X) S) where
  self := actionWordDist_self S
  triangle := actionWordDist_triangle S
  eq_of_zero h _ := (actionWordDist_eq_zero_iff S _ _).mp h

/-- The symmetrization of `d_S^X` is an extended metric on `X`. -/
theorem isExtMetric_symmetrize_actionWordDist (S : Set G) :
    Metric.IsExtMetric (Metric.symmetrize (actionWordDist (X := X) S)) :=
  (Metric.isExtMetric_symmetrize_iff
    (isNondegenerateAsymMetric_actionWordDist S).toIsAsymMetric).mpr
    (isNondegenerateAsymMetric_actionWordDist S)

/-- Hausdorff distance `(d_S)_H(A, A') ≤ n` if and only if `A' ⊆ A S^{\le n}`. -/
@[simp, grind =]
theorem asymHausdorff_actionWordDist_le_natCast_iff {S : Set G} {A A' : Set X} {n : ℕ} :
    Metric.asymHausdorff (actionWordDist S) A A' ≤ (n : ℝ≥0∞) ↔
      A' ⊆ setRightAct A (Group.setPowLe S n) := by
  have hval : ∀ x y : X, actionWordDist S x y = ⊤ ∨
      ∃ k ∈ Set.range ((↑) : ℕ → ℝ≥0), actionWordDist S x y = (k : ℝ≥0∞) := by
    intro x y
    rcases actionWordDist_values S x y with h | ⟨k, hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨(k : ℝ≥0), ⟨k, rfl⟩, by simpa using hk⟩
  have hle := Metric.asymHausdorff_le_coe_iff_subset_asymNbhd_discrete
    Metric.finite_sep_le_nat_range hval A A' (n : ℝ≥0)
  rw [asymNbhd_actionWordDist] at hle
  simpa using hle

/-- Hausdorff distance `(d_S)_H(A, A')` equals `inf { n ∈ ℕ | A' ⊆ A S^{\le n} }`. -/
theorem asymHausdorff_actionWordDist_eq_iInf (S : Set G) (A A' : Set X) :
    Metric.asymHausdorff (actionWordDist S) A A' =
      ⨅ (n : ℕ) (_ : A' ⊆ setRightAct A (Group.setPowLe S n)), (n : ℝ≥0∞) := by
  apply le_antisymm
  · refine le_iInf fun n ↦ le_iInf fun hn ↦ asymHausdorff_actionWordDist_le_natCast_iff.mpr hn
  · rcases Metric.asymHausdorff_values_nat (actionWordDist_values S) A A' with
      htop | ⟨n, ⟨hn, _⟩, heq⟩
    · simp [htop]
    · rw [heq]
      refine iInf₂_le n ?_
      simpa [asymNbhd_actionWordDist] using hn

lemma actionWordDist_inv (S : Set G) (x y : X) :
    actionWordDist S x y = actionWordDist S⁻¹ y x := by
  apply le_antisymm
  · refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
    rw [← mem_setRightAct_singleton_pow_iff_inv] at hn
    exact actionWordDist_le_natCast_of_mem hn
  · refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
    rw [mem_setRightAct_singleton_pow_iff_inv] at hn
    exact actionWordDist_le_natCast_of_mem hn

/-- If `S` is symmetric (`S⁻¹ = S`), then `d_S^X` is an extended metric on `X`. -/
theorem isExtMetric_actionWordDist_of_isSymmSet {S : Set G} (hS : Group.IsSymmSet S) :
    Metric.IsExtMetric (actionWordDist (X := X) S) where
  toIsNondegenerateAsymMetric := isNondegenerateAsymMetric_actionWordDist S
  symm x y := by rw [actionWordDist_inv, hS]

lemma actionWordDist_conjSet_act (S : Set G) (a : G) (x y : X) :
    actionWordDist (Group.conjSet S {a}) (MulOpposite.op a • x) (MulOpposite.op a • y) =
      actionWordDist S x y := by
  have hiff : ∀ n : ℕ, MulOpposite.op a • y ∈
      setRightAct {MulOpposite.op a • x} ((Group.conjSet S {a}) ^ n) ↔
      y ∈ setRightAct {x} (S ^ n) := by
    intro n
    rw [← Group.conjSet_pow_singleton, ← actRight_apply (X := X) a x,
      ← actRight_apply (X := X) a y, ← Set.image_singleton (f := actRight a),
      setRightAct_singleton_conjSet, (actRight (X := X) a).injective.mem_set_image]
  simp only [actionWordDist, hiff]

lemma actionWordDist_act_of_isConjInvSet {S : Set G} (hS : Group.IsConjInvSet S) (a : G)
    (x y : X) : actionWordDist S (MulOpposite.op a • x) (MulOpposite.op a • y) =
      actionWordDist S x y := by
  have h := actionWordDist_conjSet_act (X := X) S a x y
  rwa [Group.isConjInvSet_iff_conjSet_singleton_eq.mp hS a] at h

@[simp, grind =]
lemma actionWordDist_insert_one (S : Set G) (x y : X) :
    actionWordDist (insert (1 : G) S) x y = actionWordDist S x y := by
  apply le_antisymm
  · refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
    exact actionWordDist_le_natCast_of_mem (setRightAct_mono Set.Subset.rfl
      (Set.pow_subset_pow_left (Set.subset_insert 1 S)) hn)
  · refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
    rw [Group.insert_one_pow] at hn
    exact actionWordDist_le_natCast_iff.mpr hn

lemma actionWordDist_eq_one_iff (S : Set G) (x y : X) :
    actionWordDist S x y = 1 ↔ y ∈ setRightAct {x} S \ {x} := by
  constructor
  · intro h
    have hle : actionWordDist S x y ≤ ((1 : ℕ) : ℝ≥0∞) := by simpa using h.le
    rw [actionWordDist_le_natCast_iff] at hle
    have hne : y ≠ x := by rintro rfl; simp at h
    refine ⟨?_, fun hyx ↦ hne (Set.mem_singleton_iff.mp hyx)⟩
    rw [setRightAct_setPowLe] at hle
    rcases Set.mem_iUnion.mp hle with ⟨k, hk⟩
    rcases Set.mem_iUnion.mp hk with ⟨hk1, hyk⟩
    interval_cases k
    · rw [setRightAct_pow_zero, Set.mem_singleton_iff] at hyk
      exact (hne hyk).elim
    · simpa using hyk
  · rintro ⟨hyS, hynx⟩
    have hle1 : actionWordDist S x y ≤ 1 := by
      simpa using actionWordDist_le_natCast_of_mem (n := 1) (by simpa using hyS)
    rcases actionWordDist_values S x y with htop | ⟨n, hn⟩
    · rw [htop] at hle1; exact (ENNReal.not_top_le_coe hle1).elim
    · rw [hn] at hle1 ⊢
      have hn1 : n ≤ 1 := by exact_mod_cast hle1
      interval_cases n
      · exfalso; exact hynx ((actionWordDist_eq_zero_iff S x y).mp (by simpa using hn)).symm
      · simp

lemma actionWordDist_anti {S T : Set G} (h : S ⊆ T) (x y : X) :
    actionWordDist T x y ≤ actionWordDist S x y :=
  le_iInf fun _ ↦ le_iInf fun hn ↦
    actionWordDist_le_natCast_of_mem
      (setRightAct_mono Set.Subset.rfl (Set.pow_subset_pow_left h) hn)

end ActionWordDist

/-! ### Example 5.1 and Fact 5.3(1): Right translation, quandles, and orbit maps -/

section ExamplesAndOrbitMap

/-- On a group `G` acting on itself by right translation, `setRightAct A S = A * S`. -/
@[simp, grind =]
lemma setRightAct_group_eq_mul {G : Type*} [Group G] (A S : Set G) :
    setRightAct A S = A * S := by
  ext y; simp [setRightAct, Set.mem_mul]

/-- On `G` acting on itself by right translation, `d_S^G(x, y)` is the infimum of `n` such that
`y ∈ {x} * S^n`. -/
theorem actionWordDist_group_eq {G : Type*} [Group G] (S : Set G) (x y : G) :
    actionWordDist S x y = ⨅ (n : ℕ) (_ : y ∈ ({x} : Set G) * S ^ n), (n : ℝ≥0∞) := by
  simp [actionWordDist]

/-- For any magma `(X, *)`, the group `G = (MulAut X)ᵐᵒᵖ` (automorphisms under reversed
composition `f · g = g ∘ f`) has a canonical right action on `X` given by
`MulOpposite.op f • x = f.unop x`. -/
instance magmaAutOpRightAction (X : Type*) [Mul X] : MulAction ((MulAut X)ᵐᵒᵖ)ᵐᵒᵖ X where
  smul f x := f.unop.unop x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp, grind =]
lemma magmaAutOpRightAction_smul {X : Type*} [Mul X] (f : (MulAut X)ᵐᵒᵖ) (x : X) :
    MulOpposite.op f • x = f.unop x := rfl

section QuandleExample

open scoped Quandles

/-- A quandle `X` viewed as a magma under the right-action binary operation `x * a := a ◃ x`. -/
def QuandleRightMagma (X : Type*) := X

instance {X : Type*} [Quandle X] : Mul (QuandleRightMagma X) where
  mul x a := Shelf.act (α := X) a x

/-- The inner symmetry `σ_a ∈ (Aut(X, *))ᵐᵒᵖ` of a quandle `X` given by `x ↦ a ◃ x`. -/
def quandleInnerSym {X : Type*} [Quandle X] (a : X) :
    (MulAut (QuandleRightMagma X))ᵐᵒᵖ :=
  MulOpposite.op
    { toFun := fun x ↦ Shelf.act (α := X) a x
      invFun := fun x ↦ Rack.invAct (α := X) a x
      left_inv := fun x ↦ Rack.left_inv a x
      right_inv := fun x ↦ Rack.right_inv a x
      map_mul' := fun _ _ ↦ Shelf.self_distrib (α := X) }

@[simp, grind =]
lemma quandleInnerSym_apply {X : Type*} [Quandle X] (a : X) (x : QuandleRightMagma X) :
    (quandleInnerSym a).unop x = Shelf.act (α := X) a x := rfl

/-- The inner automorphism subgroup `Inn(X) = ⟨σ_a | a ∈ X⟩ ≤ (Aut(X, *))ᵐᵒᵖ` of a quandle
`X`. -/
def quandleInn (X : Type*) [Quandle X] : Subgroup (MulAut (QuandleRightMagma X))ᵐᵒᵖ :=
  Subgroup.closure (Set.range quandleInnerSym)

/-- The displacement subgroup `Dis(X) = ⟨σ_a * σ_b⁻¹ | a, b ∈ X⟩ ≤ (Aut(X, *))ᵐᵒᵖ` of a
quandle `X`. -/
def quandleDis (X : Type*) [Quandle X] : Subgroup (MulAut (QuandleRightMagma X))ᵐᵒᵖ :=
  Subgroup.closure {f | ∃ a b : X, f = quandleInnerSym a * (quandleInnerSym b)⁻¹}

/-- The displacement subgroup `Dis(X)` is contained in the inner automorphism subgroup `Inn(X)`. -/
theorem quandleDis_le_quandleInn (X : Type*) [Quandle X] :
    quandleDis X ≤ quandleInn X := by
  rw [quandleDis, Subgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  exact (quandleInn X).mul_mem (Subgroup.subset_closure ⟨a, rfl⟩)
    ((quandleInn X).inv_mem (Subgroup.subset_closure ⟨b, rfl⟩))

end QuandleExample

/-- For any right `G`-action on `X` and basepoint `x : X`, the orbit map `η_x : G → X` is
`1`-Lipschitz from `(G, d_S^G)` to `(X, d_S^X)`. -/
theorem orbitMap_isAsymOneLipschitz {G : Type*} [Group G] {X : Type*} [MulAction Gᵐᵒᵖ X]
    (S : Set G) (x : X) :
    Metric.IsAsymOneLipschitz (actionWordDist (X := G) S) (actionWordDist (X := X) S)
      (orbitMap (G := G) x) := by
  intro a b
  refine le_iInf fun _ ↦ le_iInf fun hn ↦ ?_
  rw [setRightAct_group_eq_mul, Set.singleton_mul] at hn
  rcases hn with ⟨s, hs, hba⟩
  refine actionWordDist_le_natCast_of_mem (mem_setRightAct_singleton.mpr ⟨s, hs, ?_⟩)
  rw [orbitMap_apply, orbitMap_apply, ← mul_smul, ← MulOpposite.op_mul]
  exact congrArg (fun g ↦ MulOpposite.op g • x) hba

/-- If `η_x : G → X` is injective, then `η_x` is isometric from `(G, d_S^G)` to `(X, d_S^X)` and
restricts to an isometric bijection onto the orbit `Set.range (orbitMap x)`. -/
theorem orbitMap_isAsymIsometric_of_injective {G : Type*} [Group G] {X : Type*} [MulAction Gᵐᵒᵖ X]
    (S : Set G) {x : X} (hinj : Function.Injective (orbitMap (G := G) x)) :
    Metric.IsAsymIsometric (actionWordDist (X := G) S) (actionWordDist (X := X) S)
      (orbitMap (G := G) x) ∧
      Metric.IsAsymIsometry (actionWordDist (X := G) S)
        (fun u v : Set.range (orbitMap (G := G) x) ↦ actionWordDist (X := X) S u.1 v.1)
        (Set.rangeFactorization (orbitMap (G := G) x)) := by
  have hisom : Metric.IsAsymIsometric (actionWordDist (X := G) S) (actionWordDist (X := X) S)
      (orbitMap (G := G) x) := by
    intro a b
    refine le_antisymm (orbitMap_isAsymOneLipschitz S x a b) ?_
    refine le_iInf fun _ ↦ le_iInf fun hn ↦ ?_
    rcases mem_setRightAct_singleton.mp hn with ⟨s, hs, hact⟩
    rw [orbitMap_apply, orbitMap_apply, ← mul_smul, ← MulOpposite.op_mul] at hact
    have hab : a * s = b := hinj hact
    exact actionWordDist_le_natCast_of_mem (by
      rw [setRightAct_group_eq_mul, Set.singleton_mul]
      exact ⟨s, hs, hab⟩)
  refine ⟨hisom, ⟨fun a b ↦ hisom a b, ?_⟩⟩
  refine ⟨fun a b h ↦ hinj (congrArg Subtype.val h), ?_⟩
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩

/-- If `d_T^X(x, y) ≠ ⊤`, then `d_S^X(x, y) ≤ ν_H(S, T) * d_T^X(x, y)` holds without requiring
`T` to be non-trivial. -/
theorem actionWordDist_le_nuH_mul_of_ne_top {G : Type*} [Group G] {X : Type*} [MulAction Gᵐᵒᵖ X]
    (S T : Set G) {x y : X} (hT : actionWordDist T x y ≠ ⊤) :
    actionWordDist S x y ≤ Group.nuH S T * actionWordDist T x y := by
  rcases actionWordDist_values T x y with htop | ⟨n, hn⟩
  · exact (hT htop).elim
  · rcases eq_or_ne n 0 with rfl | hn0
    · have hxy : x = y := (actionWordDist_eq_zero_iff T x y).mp (by simpa using hn)
      subst hxy; simp
    · rcases Group.nuH_values_nat S T with hStop | ⟨m, hm⟩
      · have hn_ne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn0
        rw [hn, hStop, ENNReal.top_mul hn_ne]; exact le_top
      · have hTsub : T ⊆ Group.setPowLe S m := Group.nuH_le_natCast_iff.mp hm.le
        have hmem : y ∈ setRightAct {x} (Group.setPowLe T n) :=
          actionWordDist_le_natCast_iff.mp (by rw [hn])
        have hmem' : y ∈ setRightAct {x} (Group.setPowLe S (m * n)) :=
          setRightAct_mono Set.Subset.rfl
            ((Group.setPowLe_mono_left hTsub n).trans (Group.setPowLe_setPowLe_subset S m n))
            hmem
        rw [hm, hn, ← Nat.cast_mul]
        exact actionWordDist_le_natCast_iff.mpr hmem'

/-- `d_S^X(x, y) ≤ ν_H(S, T) * d_T^X(x, y)` whenever `T` is non-trivial (`Group.IsNonTrivSubset T`),
or whenever `d_T^X(x, y) ≠ ⊤`. -/
theorem actionWordDist_le_nuH_mul {G : Type*} [Group G] {X : Type*} [MulAction Gᵐᵒᵖ X]
    {S T : Set G} (hT : Group.IsNonTrivSubset T) (x y : X) :
    actionWordDist S x y ≤ Group.nuH S T * actionWordDist T x y := by
  by_cases hTtop : actionWordDist T x y = ⊤
  · have hnu0 : Group.nuH S T ≠ 0 := (zero_lt_one.trans_le (Group.one_le_nuH hT)).ne'
    rw [hTtop, ENNReal.mul_top hnu0]; exact le_top
  · exact actionWordDist_le_nuH_mul_of_ne_top S T hTtop

/-- Counterexample when `T ⊆ {1}` in `d_S^X ≤ ν_H(S, T) * d_T^X`: on a nontrivial group `G`
acting on itself by right translation, taking `S = Set.univ`, `T = {1}`, `x = 1`, and `y ≠ 1`
gives `ν_H(S, T) = 0`, `d_T^G(1, y) = ⊤`, and `d_S^G(1, y) = 1 > 0 = ν_H(S, T) * d_T^G(1, y)`. -/
theorem actionWordDist_le_nuH_mul_counterexample {G : Type*} [Group G] [Nontrivial G] :
    ∃ (S T : Set G) (x y : G),
      Group.nuH S T * actionWordDist T x y < actionWordDist S x y := by
  obtain ⟨y, hy⟩ := exists_ne (1 : G)
  refine ⟨Set.univ, {1}, 1, y, ?_⟩
  have hnu : Group.nuH (Set.univ : Set G) ({1} : Set G) = 0 :=
    Group.nuH_eq_zero_iff.mpr Set.Subset.rfl
  have hpos : (0 : ℝ≥0∞) < actionWordDist (G := G) (X := G) Set.univ 1 y := by
    rw [pos_iff_ne_zero]
    intro h0
    exact hy ((actionWordDist_eq_zero_iff (G := G) (X := G) Set.univ 1 y).mp h0).symm
  simpa [hnu] using hpos

section ActionFunctionEmbedding

variable {G : Type*} [Group G] {X : Type*} [MulAction Gᵐᵒᵖ X]

private lemma one_le_actionWordDist_of_ne (S : Set G) {x y : X} (hne : x ≠ y) :
    1 ≤ actionWordDist S x y := by
  rcases actionWordDist_values S x y with htop | ⟨n, hn⟩
  · rw [htop]; exact le_top
  · rw [hn]
    have hn0 : n ≠ 0 := fun h0 ↦
      hne ((actionWordDist_eq_zero_iff S x y).mp (by simpa [h0] using hn))
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0

/-- The map `φ : S''(G)* → ({p : X × X // p.1 ≠ p.2} → ℝ≥0∞)` sending `S` to `log d_S^X|`. -/
noncomputable def actionLogDistMap (S : {S : Set G // 1 ∈ S ∧ Group.IsNonTrivSubset S}) :
    {p : X × X // p.1 ≠ p.2} → ℝ≥0∞ :=
  fun p ↦ Metric.asymLog (actionWordDist S.1 p.1.1 p.1.2)

lemma actionLogDistMap_def (S : {S : Set G // 1 ∈ S ∧ Group.IsNonTrivSubset S})
    (p : {p : X × X // p.1 ≠ p.2}) :
    actionLogDistMap S p = Metric.asymLog (actionWordDist S.1 p.1.1 p.1.2) := rfl

/-- The quotient version `φ : \widetilde{S}(G)* → ({p : X × X // p.1 ≠ p.2} → ℝ≥0∞)` sending `[S]`
to `log d_S^X|`, well-defined since `d_{S ∪ {1}}^X = d_S^X`. -/
noncomputable def quotActionLogDistMap (q : {q : Group.QuotSubsets G // Group.IsNonTrivQuot q}) :
    {p : X × X // p.1 ≠ p.2} → ℝ≥0∞ :=
  let S := (Group.subsetsWithOneEquivQuot G).symm q.1
  fun p ↦ Metric.asymLog (actionWordDist S.1 p.1.1 p.1.2)

@[simp, grind =]
lemma quotActionLogDistMap_mk (S : Set G) (hS : Group.IsNonTrivSubset S)
    (p : {p : X × X // p.1 ≠ p.2}) :
    quotActionLogDistMap ⟨Quotient.mk (Group.oneEquivSetoid G) S, hS⟩ p =
      Metric.asymLog (actionWordDist S p.1.1 p.1.2) := by
  simp [quotActionLogDistMap]

lemma funcMulMetric_actionWordDist_le_nuH (S : Set G) {T : Set G} (hT : Group.IsNonTrivSubset T) :
    Metric.funcMulMetric (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist T p.1.1 p.1.2)
      (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist S p.1.1 p.1.2) ≤ Group.nuH S T := by
  rcases Group.nuH_values_nat S T with htop | ⟨m, hm⟩
  · rw [htop]; exact le_top
  · have hm1 : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by
      have h1 : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := hm ▸ Group.one_le_nuH hT
      exact_mod_cast h1
    rw [hm, ← ENNReal.coe_natCast, Metric.funcMulMetric_le_coe_iff _ _ hm1]
    intro p
    simpa [hm] using actionWordDist_le_nuH_mul (S := S) (T := T) (X := X) hT p.1.1 p.1.2

/-- `φ` is anti-1-Lipschitz from `(S''(G)*, ρ)` to `(F(X² - Δ(X), ℝ≥0∞), μ)`:
`μ(φ(T), φ(S)) ≤ ρ(S, T)`. -/
theorem funcAddMetric_actionLogDistMap_le_rho
    (S T : {S : Set G // 1 ∈ S ∧ Group.IsNonTrivSubset S}) :
    Metric.funcAddMetric (actionLogDistMap (X := X) T) (actionLogDistMap (X := X) S) ≤
      Group.rho S.1 T.1 := by
  rw [Metric.funcAddMetric_eq_asymLog_funcMulMetric, Group.rho_def]
  have hmul :
      Metric.funcMulMetric (fun p ↦ Metric.asymExp (actionLogDistMap (X := X) T p))
        (fun p ↦ Metric.asymExp (actionLogDistMap (X := X) S p)) =
      Metric.funcMulMetric (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist T.1 p.1.1 p.1.2)
        (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist S.1 p.1.1 p.1.2) := by
    congr 1 <;> funext p <;> exact Metric.asymExp_asymLog (one_le_actionWordDist_of_ne _ p.2)
  rw [hmul]
  exact Metric.asymLog_mono (funcMulMetric_actionWordDist_le_nuH S.1 T.2.2)

/-- `φ : (S''(G)*, ρ̂) → (F(X² - Δ(X), ℝ≥0∞), μ̂)` is `1`-Lipschitz. -/
theorem actionLogDistMap_isAsymOneLipschitz_sym :
    Metric.IsAsymOneLipschitz
      (fun S T : {S : Set G // 1 ∈ S ∧ Group.IsNonTrivSubset S} ↦ Group.symRho S.1 T.1)
      (Metric.symmetrize Metric.funcAddMetric)
      (actionLogDistMap (G := G) (X := X)) := by
  intro S T
  simp only [Group.symRho_def, Metric.symmetrize_apply, max_le_iff]
  exact ⟨(funcAddMetric_actionLogDistMap_le_rho T S).trans (le_max_right _ _),
    (funcAddMetric_actionLogDistMap_le_rho S T).trans (le_max_left _ _)⟩

/-- The quotient map `φ : (S~(G)*, ρ̃̂) → (F(X² - Δ(X), ℝ≥0∞), μ̂)` is `1`-Lipschitz. -/
theorem quotActionLogDistMap_isAsymOneLipschitz_sym :
    Metric.IsAsymOneLipschitz
      (fun p q : {q : Group.QuotSubsets G // Group.IsNonTrivQuot q} ↦
        Metric.symmetrize Group.quotRho p.1 q.1)
      (Metric.symmetrize Metric.funcAddMetric)
      (quotActionLogDistMap (G := G) (X := X)) := by
  intro p q
  rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩
  induction p using Quotient.inductionOn with | h S =>
  induction q using Quotient.inductionOn with | h T =>
  let S' : {U : Set G // 1 ∈ U ∧ Group.IsNonTrivSubset U} :=
    ⟨insert 1 S, Set.mem_insert 1 S, by
      rw [Group.isNonTrivSubset_iff_diff_nonempty]
      have hdiff : insert (1 : G) S \ {1} = S \ {1} := by ext x; simp
      rw [hdiff, ← Group.isNonTrivSubset_iff_diff_nonempty]
      exact hp⟩
  let T' : {U : Set G // 1 ∈ U ∧ Group.IsNonTrivSubset U} :=
    ⟨insert 1 T, Set.mem_insert 1 T, by
      rw [Group.isNonTrivSubset_iff_diff_nonempty]
      have hdiff : insert (1 : G) T \ {1} = T \ {1} := by ext x; simp
      rw [hdiff, ← Group.isNonTrivSubset_iff_diff_nonempty]
      exact hq⟩
  have hS' : (⟨Quotient.mk (Group.oneEquivSetoid G) S, hp⟩ :
      {q : Group.QuotSubsets G // Group.IsNonTrivQuot q}) =
      ⟨Quotient.mk (Group.oneEquivSetoid G) S'.1, S'.2.2⟩ := by
    apply Subtype.ext; apply Quotient.sound; ext x; simp [S']
  have hT' : (⟨Quotient.mk (Group.oneEquivSetoid G) T, hq⟩ :
      {q : Group.QuotSubsets G // Group.IsNonTrivQuot q}) =
      ⟨Quotient.mk (Group.oneEquivSetoid G) T'.1, T'.2.2⟩ := by
    apply Subtype.ext; apply Quotient.sound; ext x; simp [T']
  rw [hS', hT']
  have hq1 : quotActionLogDistMap (X := X)
      ⟨Quotient.mk (Group.oneEquivSetoid G) S'.1, S'.2.2⟩ =
      actionLogDistMap (X := X) S' := by
    funext z; simp [quotActionLogDistMap_mk, actionLogDistMap]
  have hq2 : quotActionLogDistMap (X := X)
      ⟨Quotient.mk (Group.oneEquivSetoid G) T'.1, T'.2.2⟩ =
      actionLogDistMap (X := X) T' := by
    funext z; simp [quotActionLogDistMap_mk, actionLogDistMap]
  rw [hq1, hq2]
  simpa [Metric.symmetrize_apply, Group.symRho_def] using
    actionLogDistMap_isAsymOneLipschitz_sym (G := G) (X := X) S' T'

/-- If `η_x : G → X` is injective for some `x : X`, then
`λ(d_T^X|, d_S^X|) = ν_H(S, T)` for all `S : Set G` and non-trivial `T : Set G`. -/
theorem funcMulMetric_actionWordDist_eq_nuH (S : Set G) {T : Set G}
    (hT : Group.IsNonTrivSubset T) {x : X} (hinj : Function.Injective (orbitMap (G := G) x)) :
    Metric.funcMulMetric (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist T p.1.1 p.1.2)
      (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist S p.1.1 p.1.2) = Group.nuH S T := by
  refine le_antisymm (funcMulMetric_actionWordDist_le_nuH S hT) ?_
  rw [← Group.funcMulMetric_wordLen_eq_nuH S hT]
  by_cases htop :
      Metric.funcMulMetric (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist T p.1.1 p.1.2)
        (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist S p.1.1 p.1.2) = ⊤
  · rw [htop]; exact le_top
  · let r := (Metric.funcMulMetric
      (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist T p.1.1 p.1.2)
      (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist S p.1.1 p.1.2)).toNNReal
    have hr1 : 1 ≤ r := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal htop]
      exact Metric.one_le_funcMulMetric _ _
    have hle_p := (Metric.funcMulMetric_le_coe_iff _ _ hr1).mp (ENNReal.coe_toNNReal htop).ge
    refine le_trans ?_ (ENNReal.coe_toNNReal htop).le
    rw [Metric.funcMulMetric_le_coe_iff _ _ hr1]
    intro a
    have hne : orbitMap (G := G) x 1 ≠ orbitMap (G := G) x a.1 :=
      fun heq ↦ a.2 (hinj heq).symm
    have hp := hle_p ⟨(orbitMap (G := G) x 1, orbitMap (G := G) x a.1), hne⟩
    have hS : actionWordDist S (orbitMap (G := G) x 1) (orbitMap (G := G) x a.1) =
        Group.wordLen S a.1 := by
      rw [(orbitMap_isAsymIsometric_of_injective S hinj).1 1 a.1]
      simp [actionWordDist, Group.wordLen_eq_iInf]
    have hT' : actionWordDist T (orbitMap (G := G) x 1) (orbitMap (G := G) x a.1) =
        Group.wordLen T a.1 := by
      rw [(orbitMap_isAsymIsometric_of_injective T hinj).1 1 a.1]
      simp [actionWordDist, Group.wordLen_eq_iInf]
    rwa [hS, hT'] at hp

/-- If `η_x : G → X` is injective for some `x : X`, then `φ : S''(G)* → F(X² - Δ(X), ℝ≥0∞)`
is anti-isometric from `ρ` to `μ`: `ρ(S, T) = μ(φ(T), φ(S))`. -/
theorem actionLogDistMap_antiIsometric_of_injective {x : X}
    (hinj : Function.Injective (orbitMap (G := G) x))
    (S T : {S : Set G // 1 ∈ S ∧ Group.IsNonTrivSubset S}) :
    Group.rho S.1 T.1 =
      Metric.funcAddMetric (actionLogDistMap (X := X) T) (actionLogDistMap (X := X) S) := by
  rw [Metric.funcAddMetric_eq_asymLog_funcMulMetric, Group.rho_def]
  have hmul :
      Metric.funcMulMetric (fun p ↦ Metric.asymExp (actionLogDistMap (X := X) T p))
        (fun p ↦ Metric.asymExp (actionLogDistMap (X := X) S p)) =
      Metric.funcMulMetric (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist T.1 p.1.1 p.1.2)
        (fun p : {p : X × X // p.1 ≠ p.2} ↦ actionWordDist S.1 p.1.1 p.1.2) := by
    congr 1 <;> funext p <;> exact Metric.asymExp_asymLog (one_le_actionWordDist_of_ne _ p.2)
  rw [hmul, funcMulMetric_actionWordDist_eq_nuH S.1 T.2.2 hinj]

/-- If `η_x : G → X` is injective for some `x : X`, then
`φ : (S''(G)*, ρ̂) → (F(X² - Δ(X), ℝ≥0∞), μ̂)` is an isometric injection. -/
theorem actionLogDistMap_isAsymIsometric_sym {x : X}
    (hinj : Function.Injective (orbitMap (G := G) x)) :
    Metric.IsAsymIsometric
      (fun S T : {S : Set G // 1 ∈ S ∧ Group.IsNonTrivSubset S} ↦ Group.symRho S.1 T.1)
      (Metric.symmetrize Metric.funcAddMetric)
      (actionLogDistMap (G := G) (X := X)) ∧
      Function.Injective (actionLogDistMap (G := G) (X := X)) := by
  have hisom : Metric.IsAsymIsometric
      (fun S T : {S : Set G // 1 ∈ S ∧ Group.IsNonTrivSubset S} ↦ Group.symRho S.1 T.1)
      (Metric.symmetrize Metric.funcAddMetric)
      (actionLogDistMap (G := G) (X := X)) := fun S T ↦ by
    simp only [Group.symRho_def, Metric.symmetrize_apply,
      actionLogDistMap_antiIsometric_of_injective hinj, max_comm]
  refine ⟨hisom, ?_⟩
  intro S T hST
  have h0 : Group.symRho S.1 T.1 = 0 := by
    calc
      Group.symRho S.1 T.1 =
          Metric.symmetrize Metric.funcAddMetric
            (actionLogDistMap (X := X) S) (actionLogDistMap (X := X) T) := (hisom S T).symm
      _ = Metric.symmetrize Metric.funcAddMetric
            (actionLogDistMap (X := X) T) (actionLogDistMap (X := X) T) := by rw [hST]
      _ = 0 := (Metric.isNondegenerateAsymMetric_funcAddMetric.symmetrize).self _
  exact (Group.isExtMetric_symRho_withOne).eq_of_zero_single h0

/-- If `η_x : G → X` is injective for some `x : X`, then the quotient map
`φ : (S~(G)*, ρ̃̂) → (F(X² - Δ(X), ℝ≥0∞), μ̂)` is an isometric injection. -/
theorem quotActionLogDistMap_isAsymIsometric_sym {x : X}
    (hinj : Function.Injective (orbitMap (G := G) x)) :
    Metric.IsAsymIsometric
      (fun p q : {q : Group.QuotSubsets G // Group.IsNonTrivQuot q} ↦
        Metric.symmetrize Group.quotRho p.1 q.1)
      (Metric.symmetrize Metric.funcAddMetric)
      (quotActionLogDistMap (G := G) (X := X)) ∧
      Function.Injective (quotActionLogDistMap (G := G) (X := X)) := by
  have hisom : Metric.IsAsymIsometric
      (fun p q : {q : Group.QuotSubsets G // Group.IsNonTrivQuot q} ↦
        Metric.symmetrize Group.quotRho p.1 q.1)
      (Metric.symmetrize Metric.funcAddMetric)
      (quotActionLogDistMap (G := G) (X := X)) := by
    intro p q
    rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩
    induction p using Quotient.inductionOn with | h S =>
    induction q using Quotient.inductionOn with | h T =>
    let S' : {U : Set G // 1 ∈ U ∧ Group.IsNonTrivSubset U} :=
      ⟨insert 1 S, Set.mem_insert 1 S, by
        rw [Group.isNonTrivSubset_iff_diff_nonempty]
        have hdiff : insert (1 : G) S \ {1} = S \ {1} := by ext z; simp
        rw [hdiff, ← Group.isNonTrivSubset_iff_diff_nonempty]; exact hp⟩
    let T' : {U : Set G // 1 ∈ U ∧ Group.IsNonTrivSubset U} :=
      ⟨insert 1 T, Set.mem_insert 1 T, by
        rw [Group.isNonTrivSubset_iff_diff_nonempty]
        have hdiff : insert (1 : G) T \ {1} = T \ {1} := by ext z; simp
        rw [hdiff, ← Group.isNonTrivSubset_iff_diff_nonempty]; exact hq⟩
    have hS' : (⟨Quotient.mk (Group.oneEquivSetoid G) S, hp⟩ :
        {q : Group.QuotSubsets G // Group.IsNonTrivQuot q}) =
        ⟨Quotient.mk (Group.oneEquivSetoid G) S'.1, S'.2.2⟩ := by
      apply Subtype.ext; apply Quotient.sound; ext z; simp [S']
    have hT' : (⟨Quotient.mk (Group.oneEquivSetoid G) T, hq⟩ :
        {q : Group.QuotSubsets G // Group.IsNonTrivQuot q}) =
        ⟨Quotient.mk (Group.oneEquivSetoid G) T'.1, T'.2.2⟩ := by
      apply Subtype.ext; apply Quotient.sound; ext z; simp [T']
    rw [hS', hT']
    have hq1 : quotActionLogDistMap (X := X)
        ⟨Quotient.mk (Group.oneEquivSetoid G) S'.1, S'.2.2⟩ =
        actionLogDistMap (X := X) S' := by
      funext z; simp [quotActionLogDistMap_mk, actionLogDistMap]
    have hq2 : quotActionLogDistMap (X := X)
        ⟨Quotient.mk (Group.oneEquivSetoid G) T'.1, T'.2.2⟩ =
        actionLogDistMap (X := X) T' := by
      funext z; simp [quotActionLogDistMap_mk, actionLogDistMap]
    rw [hq1, hq2]
    simpa [Metric.symmetrize_apply, Group.symRho_def] using
      (actionLogDistMap_isAsymIsometric_sym (G := G) (X := X) hinj).1 S' T'
  refine ⟨hisom, ?_⟩
  intro p q hpq
  have h0 : Metric.symmetrize Group.quotRho p.1 q.1 = 0 := by
    calc
      Metric.symmetrize Group.quotRho p.1 q.1 =
          Metric.symmetrize Metric.funcAddMetric
            (quotActionLogDistMap (X := X) p) (quotActionLogDistMap (X := X) q) := (hisom p q).symm
      _ = Metric.symmetrize Metric.funcAddMetric
            (quotActionLogDistMap (X := X) q) (quotActionLogDistMap (X := X) q) := by rw [hpq]
      _ = 0 := (Metric.isNondegenerateAsymMetric_funcAddMetric.symmetrize).self _
  have hmet : Metric.IsExtMetric
      (Metric.symmetrize (fun a b : {q : Group.QuotSubsets G // Group.IsNonTrivQuot q} ↦
        Group.quotRho a.1 b.1)) :=
    (Metric.isExtMetric_symmetrize_iff
      (Group.isNondegenerateMulAsymMetric_quotNuH_nonTriv (G := G)).toIsMulAsymMetric.asymLog).mpr
      (Group.isNondegenerateMulAsymMetric_quotNuH_nonTriv (G := G)).asymLog
  exact hmet.eq_of_zero_single h0

end ActionFunctionEmbedding

end ExamplesAndOrbitMap

/-! ### Section 5.2: Symmetry of right group actions -/

section ActionSymmetry

/-- An equivariant morphism `(f, φ) : (X, G) → (Y, H)` between right group actions consists of a
map `f : X → Y` and a group homomorphism `φ : G →* H` satisfying
`f (MulOpposite.op a • x) = MulOpposite.op (φ a) • f x`. -/
@[ext]
structure RightActionHom (X G Y H : Type*) [Group G] [Group H]
    [MulAction Gᵐᵒᵖ X] [MulAction Hᵐᵒᵖ Y] where
  /-- Underlying map on sets. -/
  toFun : X → Y
  /-- Underlying group homomorphism. -/
  hom : G →* H
  /-- Equivariance with respect to the right actions. -/
  map_act : ∀ x a, toFun (MulOpposite.op a • x) = MulOpposite.op (hom a) • toFun x

/-- Endomorphisms of a right group action `(X, G)`. -/
abbrev RightActionEnd (X G : Type*) [Group G] [MulAction Gᵐᵒᵖ X] :=
  RightActionHom X G X G

namespace RightActionHom

/-- Identity equivariant morphism on `(X, G)`. -/
def id (X G : Type*) [Group G] [MulAction Gᵐᵒᵖ X] : RightActionEnd X G where
  toFun := _root_.id
  hom := MonoidHom.id G
  map_act _ _ := rfl

/-- Composition of equivariant morphisms `(g, ψ) ∘ (f, φ)`. -/
def comp {X G Y H Z K : Type*} [Group G] [Group H] [Group K]
    [MulAction Gᵐᵒᵖ X] [MulAction Hᵐᵒᵖ Y] [MulAction Kᵐᵒᵖ Z]
    (g : RightActionHom Y H Z K) (f : RightActionHom X G Y H) : RightActionHom X G Z K where
  toFun := g.toFun ∘ f.toFun
  hom := g.hom.comp f.hom
  map_act x a := by simp [f.map_act, g.map_act]

@[simp, grind =] lemma id_toFun (X G : Type*) [Group G] [MulAction Gᵐᵒᵖ X] :
    (RightActionHom.id X G).toFun = _root_.id := rfl
@[simp, grind =] lemma id_hom (X G : Type*) [Group G] [MulAction Gᵐᵒᵖ X] :
    (RightActionHom.id X G).hom = MonoidHom.id G := rfl
@[simp, grind =] lemma comp_toFun {X G Y H Z K : Type*} [Group G] [Group H] [Group K]
    [MulAction Gᵐᵒᵖ X] [MulAction Hᵐᵒᵖ Y] [MulAction Kᵐᵒᵖ Z]
    (g : RightActionHom Y H Z K) (f : RightActionHom X G Y H) :
    (g.comp f).toFun = g.toFun ∘ f.toFun := rfl
@[simp, grind =] lemma comp_hom {X G Y H Z K : Type*} [Group G] [Group H] [Group K]
    [MulAction Gᵐᵒᵖ X] [MulAction Hᵐᵒᵖ Y] [MulAction Kᵐᵒᵖ Z]
    (g : RightActionHom Y H Z K) (f : RightActionHom X G Y H) :
    (g.comp f).hom = g.hom.comp f.hom := rfl

instance instMonoid (X G : Type*) [Group G] [MulAction Gᵐᵒᵖ X] :
    Monoid (RightActionEnd X G) where
  mul := comp
  one := id X G
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp, grind =] lemma one_toFun (X G : Type*) [Group G] [MulAction Gᵐᵒᵖ X] :
    (1 : RightActionEnd X G).toFun = _root_.id := rfl
@[simp, grind =] lemma one_hom (X G : Type*) [Group G] [MulAction Gᵐᵒᵖ X] :
    (1 : RightActionEnd X G).hom = MonoidHom.id G := rfl
@[simp, grind =] lemma mul_toFun {X G : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    (g f : RightActionEnd X G) : (g * f).toFun = g.toFun ∘ f.toFun := rfl
@[simp, grind =] lemma mul_hom {X G : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    (g f : RightActionEnd X G) : (g * f).hom = g.hom.comp f.hom := rfl

/-- Characterization of when an equivariant morphism `(f, φ)` admits a two-sided equivariant
inverse: both `f` and `φ` are bijective, with inverse `(f⁻¹, φ⁻¹)`. -/
theorem isIso_iff_bijective {X G Y H : Type*} [Group G] [Group H]
    [MulAction Gᵐᵒᵖ X] [MulAction Hᵐᵒᵖ Y] (f : RightActionHom X G Y H) :
    (∃ g : RightActionHom Y H X G, g.comp f = id X G ∧ f.comp g = id Y H) ↔
      Function.Bijective f.toFun ∧ Function.Bijective f.hom := by
  constructor
  · rintro ⟨g, hgf, hfg⟩
    have hf1 : Function.LeftInverse g.toFun f.toFun := fun x ↦
      congrFun (congrArg RightActionHom.toFun hgf) x
    have hf2 : Function.RightInverse g.toFun f.toFun := fun y ↦
      congrFun (congrArg RightActionHom.toFun hfg) y
    have hphi1 : Function.LeftInverse g.hom f.hom := fun a ↦
      DFunLike.congr_fun (congrArg RightActionHom.hom hgf) a
    have hphi2 : Function.RightInverse g.hom f.hom := fun b ↦
      DFunLike.congr_fun (congrArg RightActionHom.hom hfg) b
    exact ⟨⟨hf1.injective, hf2.surjective⟩, ⟨hphi1.injective, hphi2.surjective⟩⟩
  · rintro ⟨hf_bij, hphi_bij⟩
    let fe := Equiv.ofBijective f.toFun hf_bij
    let phie := MulEquiv.ofBijective f.hom hphi_bij
    refine ⟨⟨fe.symm, phie.symm.toMonoidHom, fun y b ↦ ?_⟩, ?_, ?_⟩
    · apply fe.injective
      change f.toFun (fe.symm (MulOpposite.op b • y)) =
        f.toFun (MulOpposite.op (phie.symm b) • fe.symm y)
      rw [f.map_act]
      have h1 : f.toFun (fe.symm (MulOpposite.op b • y)) = MulOpposite.op b • y :=
        fe.apply_symm_apply _
      have h2 : f.toFun (fe.symm y) = y := fe.apply_symm_apply y
      have hpb : f.hom (phie.symm b) = b := phie.apply_symm_apply b
      rw [h1, h2, hpb]
    · ext x
      · exact fe.symm_apply_apply x
      · exact phie.symm_apply_apply x
    · ext y
      · exact fe.apply_symm_apply y
      · exact phie.apply_symm_apply y

end RightActionHom

/-- The automorphism group `Aut(X, G)` of a right group action `(X, G)`. -/
abbrev RightActionAut (X G : Type*) [Group G] [MulAction Gᵐᵒᵖ X] :=
  (RightActionEnd X G)ˣ

/-- `Φ : M → RightActionEnd X G` is an anti-homomorphism with respect to multiplication on `M`
if `Φ (u * v) = (Φ v).comp (Φ u)` for all `u, v : M`. -/
def IsAntiHom {M X G : Type*} [Mul M] [Group G] [MulAction Gᵐᵒᵖ X]
    (Φ : M → RightActionEnd X G) : Prop :=
  ∀ u v : M, Φ (u * v) = (Φ v).comp (Φ u)

lemma isAntiHom_def {M X G : Type*} [Mul M] [Group G] [MulAction Gᵐᵒᵖ X]
    (Φ : M → RightActionEnd X G) :
    IsAntiHom Φ ↔ ∀ u v : M, Φ (u * v) = (Φ v).comp (Φ u) := Iff.rfl

@[simp, grind =]
lemma isAntiHom_iff {M X G : Type*} [Mul M] [Group G] [MulAction Gᵐᵒᵖ X]
    (Φ : M → RightActionEnd X G) :
    IsAntiHom Φ ↔ ∀ u v : M, Φ (u * v) = (Φ v).comp (Φ u) := Iff.rfl

/-- A subset `S ⊆ G` is `Φ`-invariant if `(Φ u).hom '' S ⊆ S` for every `u : M`. -/
def IsPhiInvSet {M X G : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    (Φ : M → RightActionEnd X G) (S : Set G) : Prop :=
  ∀ u : M, (Φ u).hom '' S ⊆ S

lemma isPhiInvSet_def {M X G : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    (Φ : M → RightActionEnd X G) (S : Set G) :
    IsPhiInvSet Φ S ↔ ∀ u : M, (Φ u).hom '' S ⊆ S := Iff.rfl

@[simp, grind =]
lemma isPhiInvSet_iff {M X G : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    (Φ : M → RightActionEnd X G) (S : Set G) :
    IsPhiInvSet Φ S ↔ ∀ u : M, (Φ u).hom '' S ⊆ S := Iff.rfl

section AntiHomIdentities

variable {M X G : Type*} [Group G] [MulAction Gᵐᵒᵖ X]

lemma rightActionEnd_map_act (e : RightActionEnd X G) (x : X) (a : G) :
    e.toFun (MulOpposite.op a • x) = MulOpposite.op (e.hom a) • e.toFun x :=
  e.map_act x a

lemma rightActionEnd_map_conj (e : RightActionEnd X G) (a b : G) :
    e.hom (b⁻¹ * a * b) = (e.hom b)⁻¹ * e.hom a * e.hom b := by simp

lemma rightActionEnd_image_setRightAct (e : RightActionEnd X G) (A : Set X) (S : Set G) :
    e.toFun '' setRightAct A S = setRightAct (e.toFun '' A) (e.hom '' S) := by
  ext y; simp only [Set.mem_image, mem_setRightAct]
  constructor
  · rintro ⟨_, ⟨x, hx, s, hs, rfl⟩, rfl⟩
    exact ⟨e.toFun x, ⟨x, hx, rfl⟩, e.hom s, ⟨s, hs, rfl⟩, (e.map_act x s).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨s, hs, rfl⟩, h⟩
    exact ⟨MulOpposite.op s • x, ⟨x, hx, s, hs, rfl⟩, by rw [e.map_act, h]⟩

lemma rightActionEnd_image_conjSet (e : RightActionEnd X G) (S T : Set G) :
    e.hom '' Group.conjSet S T = Group.conjSet (e.hom '' S) (e.hom '' T) :=
  Group.image_conjSet e.hom S T

lemma rightActionEnd_image_pow (e : RightActionEnd X G) (S : Set G) (n : ℕ) :
    e.hom '' (S ^ n) = (e.hom '' S) ^ n := Set.image_pow e.hom S n

lemma rightActionEnd_image_setPowLe (e : RightActionEnd X G) (S : Set G) (n : ℕ) :
    e.hom '' Group.setPowLe S n = Group.setPowLe (e.hom '' S) n :=
  Group.image_setPowLe e.hom S n

lemma rightActionEnd_image_setPowInf (e : RightActionEnd X G) (S : Set G) :
    e.hom '' Group.setPowInf S = Group.setPowInf (e.hom '' S) :=
  Group.image_setPowInf e.hom S

lemma IsAntiHom.toFun_mul [Mul M] {Φ : M → RightActionEnd X G} (hΦ : IsAntiHom Φ)
    (u v : M) (x : X) : (Φ (u * v)).toFun x = (Φ v).toFun ((Φ u).toFun x) := by
  rw [hΦ u v]; rfl

lemma IsAntiHom.hom_mul [Mul M] {Φ : M → RightActionEnd X G} (hΦ : IsAntiHom Φ)
    (u v : M) (a : G) : (Φ (u * v)).hom a = (Φ v).hom ((Φ u).hom a) := by
  rw [hΦ u v]; rfl

lemma IsAntiHom.image_set_mul [Mul M] {Φ : M → RightActionEnd X G} (hΦ : IsAntiHom Φ)
    (u v : M) (A : Set X) :
    (Φ v).toFun '' ((Φ u).toFun '' A) = (Φ (u * v)).toFun '' A := by
  rw [Set.image_image]; ext y; simp [hΦ.toFun_mul u v]

lemma IsAntiHom.image_group_mul [Mul M] {Φ : M → RightActionEnd X G} (hΦ : IsAntiHom Φ)
    (u v : M) (S : Set G) :
    (Φ v).hom '' ((Φ u).hom '' S) = (Φ (u * v)).hom '' S := by
  rw [Set.image_image]; ext y; simp [hΦ.hom_mul u v]

/-- `d_{φ_u(S)}^X(f_u(x), f_u(y)) ≤ d_S^X(x, y)` for any equivariant endomorphism `Φ u`. -/
theorem actionWordDist_image_le (Φ : M → RightActionEnd X G) (S : Set G) (u : M) (x y : X) :
    actionWordDist ((Φ u).hom '' S) ((Φ u).toFun x) ((Φ u).toFun y) ≤ actionWordDist S x y := by
  refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
  have himg : (Φ u).toFun y ∈ (Φ u).toFun '' setRightAct {x} (S ^ n) := ⟨y, hn, rfl⟩
  rw [rightActionEnd_image_setRightAct, Set.image_singleton,
    rightActionEnd_image_pow] at himg
  exact actionWordDist_le_natCast_of_mem himg

/-- If `S` is `Φ`-invariant, then `d_S^X(f_u(x), f_u(y)) ≤ d_S^X(x, y)`. -/
theorem actionWordDist_le_of_isPhiInvSet {Φ : M → RightActionEnd X G} {S : Set G}
    (hinv : IsPhiInvSet Φ S) (u : M) (x y : X) :
    actionWordDist S ((Φ u).toFun x) ((Φ u).toFun y) ≤ actionWordDist S x y :=
  (actionWordDist_anti (hinv u) ((Φ u).toFun x) ((Φ u).toFun y)).trans
    (actionWordDist_image_le Φ S u x y)

end AntiHomIdentities

section MonoidAntiHom

variable {M X G : Type*} [Monoid M] [Group G] [MulAction Gᵐᵒᵖ X]
  {Φ : M → RightActionEnd X G}

/-- For a monoid anti-homomorphism `Φ : M → RightActionEnd X G` (`Φ 1 = 1`) and a unit
`u : Mˣ`, `(Φ u)` is an isometry from `(X, d_S^X)` to `(X, d_{φ_u(S)}^X)`. -/
theorem actionWordDist_image_eq_of_isUnit (hΦ : IsAntiHom Φ) (h1 : Φ 1 = 1) (S : Set G)
    (u : Mˣ) (x y : X) :
    actionWordDist ((Φ (u : M)).hom '' S) ((Φ (u : M)).toFun x) ((Φ (u : M)).toFun y) =
      actionWordDist S x y := by
  apply le_antisymm (actionWordDist_image_le Φ S u x y)
  have hinv_id : ((Φ (u⁻¹ : Mˣ)).comp (Φ (u : M))) = RightActionHom.id X G := by
    rw [← hΦ (u : M) (u⁻¹ : Mˣ), u.mul_inv]; exact h1
  have himgS : (Φ (u⁻¹ : Mˣ)).hom '' ((Φ (u : M)).hom '' S) = S := by
    rw [Set.image_image]
    ext a; simp only [Set.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hb' : ((Φ (u⁻¹ : Mˣ)).comp (Φ (u : M))).hom b = b :=
        DFunLike.congr_fun (congrArg RightActionHom.hom hinv_id) b
      change (Φ (u⁻¹ : Mˣ)).hom ((Φ (u : M)).hom b) = b at hb'
      rwa [hb']
    · intro ha
      have ha' : ((Φ (u⁻¹ : Mˣ)).comp (Φ (u : M))).hom a = a :=
        DFunLike.congr_fun (congrArg RightActionHom.hom hinv_id) a
      exact ⟨a, ha, ha'⟩
  have hfx : (Φ (u⁻¹ : Mˣ)).toFun ((Φ (u : M)).toFun x) = x :=
    congrFun (congrArg RightActionHom.toFun hinv_id) x
  have hfy : (Φ (u⁻¹ : Mˣ)).toFun ((Φ (u : M)).toFun y) = y :=
    congrFun (congrArg RightActionHom.toFun hinv_id) y
  have hle := actionWordDist_image_le Φ ((Φ (u : M)).hom '' S) (u⁻¹ : Mˣ)
    ((Φ (u : M)).toFun x) ((Φ (u : M)).toFun y)
  rwa [himgS, hfx, hfy] at hle

/-- For a monoid anti-homomorphism `Φ`, a unit `u : Mˣ`, and a `Φ`-invariant set `S`, we have
`(Φ u).hom '' S = S` and `(Φ u)` preserves `d_S^X`. -/
theorem actionWordDist_eq_of_isPhiInvSet_of_unit (hΦ : IsAntiHom Φ) (h1 : Φ 1 = 1)
    {S : Set G} (hinv : IsPhiInvSet Φ S) (u : Mˣ) :
    (Φ (u : M)).hom '' S = S ∧
      ∀ x y : X, actionWordDist S ((Φ (u : M)).toFun x) ((Φ (u : M)).toFun y) =
        actionWordDist S x y := by
  have hinv_id : ((Φ (u : M)).comp (Φ (u⁻¹ : Mˣ))) = RightActionHom.id X G := by
    rw [← hΦ (u⁻¹ : Mˣ) (u : M), u.inv_mul]; exact h1
  have himg : (Φ (u : M)).hom '' S = S := by
    apply Set.Subset.antisymm (hinv u)
    intro a ha
    refine ⟨(Φ (u⁻¹ : Mˣ)).hom a, hinv (u⁻¹ : Mˣ) ⟨a, ha, rfl⟩, ?_⟩
    exact DFunLike.congr_fun (congrArg RightActionHom.hom hinv_id) a
  refine ⟨himg, fun x y ↦ ?_⟩
  have h := actionWordDist_image_eq_of_isUnit hΦ h1 S u x y
  rwa [himg] at h

end MonoidAntiHom

section SubsemigroupAndCanonicalExamples

variable {X G : Type*} [Group G] [MulAction Gᵐᵒᵖ X]

/-- Any subsemigroup `M ⊆ RightActionEnd X G` gives a subsemigroup-invariant inequality for
`d_S^X`. -/
theorem actionWordDist_le_of_subsemigroup_inv
    (M : Subsemigroup (RightActionEnd X G)) {S : Set G}
    (hinv : ∀ e ∈ M, e.hom '' S ⊆ S) {e : RightActionEnd X G} (he : e ∈ M) (x y : X) :
    actionWordDist S (e.toFun x) (e.toFun y) ≤ actionWordDist S x y := by
  have hinv' : IsPhiInvSet (fun u : Mᵐᵒᵖ ↦ (u.unop : RightActionEnd X G)) S :=
    fun u ↦ hinv u.unop u.unop.2
  exact actionWordDist_le_of_isPhiInvSet hinv' (MulOpposite.op ⟨e, he⟩) x y

/-- Any automorphism `e ∈ RightActionAut X G` is an isometry `(X, d_S^X) → (X, d_{e.hom '' S}^X)`.
-/
theorem actionWordDist_image_eq_of_aut (e : RightActionAut X G) (S : Set G) (x y : X) :
    actionWordDist ((e : RightActionEnd X G).hom '' S)
      ((e : RightActionEnd X G).toFun x) ((e : RightActionEnd X G).toFun y) =
      actionWordDist S x y := by
  have hanti : IsAntiHom (fun u : (RightActionAut X G)ᵐᵒᵖ ↦
      ((u.unop : RightActionAut X G) : RightActionEnd X G)) := fun _ _ ↦ rfl
  have h1 : ((1 : (RightActionAut X G)ᵐᵒᵖ).unop : RightActionEnd X G) = 1 := rfl
  exact actionWordDist_image_eq_of_isUnit hanti h1 S
    (Units.mk (MulOpposite.op e) (MulOpposite.op e⁻¹)
      (by apply MulOpposite.unop_injective; simp)
      (by apply MulOpposite.unop_injective; simp)) x y

/-- For any subgroup `M ≤ RightActionAut X G` and `M`-invariant `S`, every `e ∈ M` satisfies
`e.hom '' S = S` and preserves `d_S^X`. -/
theorem actionWordDist_eq_of_subgroup_aut_inv
    (M : Subgroup (RightActionAut X G)) {S : Set G}
    (hinv : ∀ e ∈ M, (e : RightActionEnd X G).hom '' S ⊆ S)
    {e : RightActionAut X G} (he : e ∈ M) :
    (e : RightActionEnd X G).hom '' S = S ∧
      ∀ x y : X, actionWordDist S ((e : RightActionEnd X G).toFun x)
        ((e : RightActionEnd X G).toFun y) = actionWordDist S x y := by
  have hanti : IsAntiHom (fun u : Mᵐᵒᵖ ↦
      ((u.unop : RightActionAut X G) : RightActionEnd X G)) := fun _ _ ↦ rfl
  have h1 : (((1 : Mᵐᵒᵖ).unop : RightActionAut X G) : RightActionEnd X G) = 1 := rfl
  have hinv' : IsPhiInvSet (fun u : Mᵐᵒᵖ ↦
      ((u.unop : RightActionAut X G) : RightActionEnd X G)) S :=
    fun u ↦ hinv u.unop u.unop.2
  exact actionWordDist_eq_of_isPhiInvSet_of_unit hanti h1 hinv'
    (Units.mk (MulOpposite.op ⟨e, he⟩) (MulOpposite.op ⟨e⁻¹, M.inv_mem he⟩)
      (by apply MulOpposite.unop_injective; ext1; simp)
      (by apply MulOpposite.unop_injective; ext1; simp))

end SubsemigroupAndCanonicalExamples

section CanonicalInner

/-- The canonical monoid anti-homomorphism `G → RightActionEnd X G` sending `a ↦ (x ↦ x · a,
g ↦ a⁻¹ * g * a)`. -/
def canonicalInnerAntiHom (X G : Type*) [Group G] [MulAction Gᵐᵒᵖ X] :
    G → RightActionEnd X G :=
  fun a ↦
    { toFun := fun x ↦ MulOpposite.op a • x
      hom := (MulAut.conj a⁻¹).toMonoidHom
      map_act := fun x g ↦ by
        change MulOpposite.op a • MulOpposite.op g • x =
          MulOpposite.op ((MulAut.conj a⁻¹) g) • MulOpposite.op a • x
        simp only [MulAut.conj_apply, inv_inv]
        rw [← mul_smul, ← MulOpposite.op_mul, ← mul_smul, ← MulOpposite.op_mul]
        congr 2
        group }

variable {X G : Type*} [Group G] [MulAction Gᵐᵒᵖ X]

@[simp, grind =] lemma canonicalInnerAntiHom_toFun (a : G) (x : X) :
    (canonicalInnerAntiHom X G a).toFun x = MulOpposite.op a • x := rfl

@[simp, grind =] lemma canonicalInnerAntiHom_hom (a g : G) :
    (canonicalInnerAntiHom X G a).hom g = a⁻¹ * g * a := by
  change (MulAut.conj a⁻¹) g = a⁻¹ * g * a
  simp

lemma canonicalInnerAntiHom_isAntiHom :
    IsAntiHom (canonicalInnerAntiHom X G) := by
  intro a b
  ext x
  · change MulOpposite.op (a * b) • x = MulOpposite.op b • MulOpposite.op a • x
    rw [MulOpposite.op_mul, mul_smul]
  · simp [mul_assoc]

lemma canonicalInnerAntiHom_one :
    canonicalInnerAntiHom X G 1 = 1 := by
  ext x
  · change MulOpposite.op (1 : G) • x = x
    simp
  · simp

lemma isPhiInvSet_canonicalInnerAntiHom_iff (S : Set G) :
    IsPhiInvSet (canonicalInnerAntiHom X G) S ↔ Group.IsConjInvSet S := by
  simp only [isPhiInvSet_iff, Group.isConjInvSet_iff_forall_mem]
  constructor
  · intro h x hx a
    exact h a ⟨x, hx, by simp⟩
  · intro h a y ⟨x, hx, hxy⟩
    simpa [← hxy] using h x hx a

lemma canonicalInnerAntiHom_image_eq_conjSet (S : Set G) (a : G) :
    (canonicalInnerAntiHom X G a).hom '' S = Group.conjSet S {a} := by
  ext y; simp [Group.mem_conjSet]

theorem actionWordDist_conjSet_act_via_canonical (S : Set G) (a : G) (x y : X) :
    actionWordDist (Group.conjSet S {a}) (MulOpposite.op a • x) (MulOpposite.op a • y) =
      actionWordDist S x y := by
  rw [← canonicalInnerAntiHom_image_eq_conjSet (X := X) S a]
  exact actionWordDist_image_eq_of_isUnit (canonicalInnerAntiHom_isAntiHom (X := X) (G := G))
    (canonicalInnerAntiHom_one (X := X) (G := G)) S (Group.isUnit a).unit x y

end CanonicalInner

end ActionSymmetry

end MulAction

end Papers.arxiv_2504_04184
