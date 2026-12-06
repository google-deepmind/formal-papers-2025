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

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2504_04184.AsymmetricMetric
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Word Length and Induced Metrics on $*$-Sets
This module formalizes Section 6 ("Word length on $*$-sets") of Tatsuhiko Yagasaki,
*Note on the induced metric on power sets of groups* (arXiv:2504.04184v1).
A $*$-set is a carrier `X` equipped with a family of binary operations `op : ι → X → X → X`
(generalizing a finite family `ι = Fin m`). From a subset `S ⊆ X`, one forms the inductively
defined powers `S^n`, the generated $*$-subset `⟨S⟩ = S^∞`, the word length `ν_S : X → ℝ≥0∞`,
the multiplicative asymmetric Hausdorff-like distance `ν_H(S, S') = ⨆ x ∈ S', ν_S(x)` and its
additive logarithm `ρ(S, S') = (log (ν_H(S, S'))).toENNReal`, as well as two asymmetric word
metrics `d_S` and `d_S'` on `X` and equivariance properties under an anti-homomorphic action
`φ : R → End(M)`.
## Main declarations
- `Algebra.StarSet`, `Algebra.StarExpr`: $*$-sets with an indexed family of binary operations
  and parenthesized mixed-product expression trees.
- `Algebra.StarSet.mul`, `Algebra.StarSet.IsSubstar`, `Algebra.StarSet.closure`,
  `Algebra.StarSet.pow`, `Algebra.StarSet.powLe`, `Algebra.StarSet.powInf`:
  $*$-subsets, generation, and inductive powers, with unital variants
  `Algebra.StarSet.IsUnit`, `Algebra.StarSet.unitalPow`, `Algebra.StarSet.unitalPowInf`.
- `Algebra.StarSet.wordLength`, `Algebra.StarSet.unitalWordLength`, `Algebra.StarSet.nuH`,
  `Algebra.StarSet.rho`, `Algebra.StarSet.rhoSym`: word length and induced asymmetric and
  symmetric extended metrics on nonempty subsets.
- `Algebra.StarSet.IsGenerating`, `Algebra.StarSet.rhoSym_lt_top_of_finite`,
  `Algebra.StarSet.rhoSym_lt_top_of_finiteDiff`: finiteness on finitely generated and
  finite-difference families of generating sets.
- `Algebra.StarSet.leftReach`, `Algebra.StarSet.leftAssocReach`, `Algebra.StarSet.wordDist`,
  `Algebra.StarSet.wordDistLeft`: asymmetric word metrics `d_S` and `d_S'` on `X` and their
  symmetrizations.
- `Algebra.StarSet.Hom`, `Algebra.StarSet.End`, `Algebra.StarSet.IsAntiHom`,
  `Algebra.StarSet.actSet`, `Algebra.StarSet.IsPhiInvariant`: $*$-endomorphisms,
  anti-homomorphic actions, invariant sets, and equivariance of word length and `ν_H`.
- `Algebra.StarSet.rhoSym_lt_top_phiFg`, `Algebra.StarSet.rhoSym_lt_top_phiFiniteRel_union`,
  `Algebra.StarSet.rhoSym_lt_top_phiFiniteRel_of_exists_id`, and
  `Algebra.StarSet.exists_counterexample_phiFiniteRel`: finite-diameter families under
  `φ`-symmetry, together with the repaired statements and counterexample for the unital-free
  finite-difference family.
## Source correspondence
Corresponds to Section 6 (lines 1705–1973, including `\label{exp_*-set_01}`) of
`Metric_SG.tex` (`arXiv:2504.04184v1`).
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2504_04184

namespace Algebra

/-! ### Section 6.1: $*$-sets, substars, expression trees, and powers -/

/-- A $*$-set: a carrier `X` equipped with a family of binary operations indexed by `ι`. -/
@[ext]
structure StarSet (X : Type*) (ι : Type*) where
  /-- The indexed family of binary operations on `X`. -/
  op : ι → X → X → X

/-- A binary expression tree representing a parenthesized mixed product of elements of `X`
under operations indexed by `ι`. -/
inductive StarExpr (ι : Type*) (X : Type*) : Type _
  /-- A single leaf element. -/
  | leaf : X → StarExpr ι X
  /-- A binary node applying operation `i` to two subexpressions. -/
  | node : ι → StarExpr ι X → StarExpr ι X → StarExpr ι X

namespace StarExpr

variable {ι X Y : Type*}

/-- Evaluate a binary expression tree in a $*$-set `M`. -/
def eval (M : StarSet X ι) : StarExpr ι X → X
  | .leaf x => x
  | .node i t₁ t₂ => M.op i (eval M t₁) (eval M t₂)

/-- The list of leaves of an expression tree from left to right. -/
def leaves : StarExpr ι X → List X
  | .leaf x => [x]
  | .node _ t₁ t₂ => leaves t₁ ++ leaves t₂

/-- The number of leaves of an expression tree. -/
def size : StarExpr ι X → ℕ
  | .leaf _ => 1
  | .node _ t₁ t₂ => size t₁ + size t₂

/-- Apply a function `f` to every leaf of an expression tree, preserving its shape. -/
def map (f : X → Y) : StarExpr ι X → StarExpr ι Y
  | .leaf x => .leaf (f x)
  | .node i t₁ t₂ => .node i (map f t₁) (map f t₂)
@[simp, grind =] theorem eval_leaf (M : StarSet X ι) (x : X) : (StarExpr.leaf x).eval M = x := rfl
@[simp, grind =] theorem eval_node (M : StarSet X ι) (i : ι) (t₁ t₂ : StarExpr ι X) :
    (StarExpr.node i t₁ t₂).eval M = M.op i (t₁.eval M) (t₂.eval M) := rfl
@[simp, grind =] theorem leaves_leaf (x : X) : (StarExpr.leaf (ι := ι) x).leaves = [x] := rfl
@[simp, grind =] theorem leaves_node (i : ι) (t₁ t₂ : StarExpr ι X) :
    (StarExpr.node i t₁ t₂).leaves = t₁.leaves ++ t₂.leaves := rfl
@[simp, grind =] theorem size_leaf (x : X) : (StarExpr.leaf (ι := ι) x).size = 1 := rfl
@[simp, grind =] theorem size_node (i : ι) (t₁ t₂ : StarExpr ι X) :
    (StarExpr.node i t₁ t₂).size = t₁.size + t₂.size := rfl
@[simp, grind =] theorem map_leaf (f : X → Y) (x : X) :
    (StarExpr.leaf (ι := ι) x).map f = StarExpr.leaf (f x) := rfl
@[simp, grind =] theorem map_node (f : X → Y) (i : ι) (t₁ t₂ : StarExpr ι X) :
    (StarExpr.node i t₁ t₂).map f = StarExpr.node i (t₁.map f) (t₂.map f) := rfl
@[simp]
theorem leaves_length (t : StarExpr ι X) : t.leaves.length = t.size := by
  induction t with | leaf _ => rfl | node _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
theorem size_pos (t : StarExpr ι X) : 1 ≤ t.size := by
  induction t with | leaf _ => exact le_rfl | node _ _ _ ih₁ ih₂ => simp only [size_node]; omega
@[simp]
theorem leaves_map (f : X → Y) (t : StarExpr ι X) : (t.map f).leaves = t.leaves.map f := by
  induction t with | leaf _ => rfl | node _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end StarExpr

namespace StarSet

section Basic

variable {X ι : Type*}

/-- The mixed product `A * B = { a *_i b | a ∈ A, b ∈ B, i ∈ ι }` of two subsets of a $*$-set. -/
def mul (M : StarSet X ι) (A B : Set X) : Set X :=
  {z | ∃ i a b, a ∈ A ∧ b ∈ B ∧ M.op i a b = z}
theorem mul_def (M : StarSet X ι) (A B : Set X) :
    M.mul A B = {z | ∃ i a b, a ∈ A ∧ b ∈ B ∧ M.op i a b = z} := rfl
@[simp, grind =] theorem mem_mul_iff (M : StarSet X ι) {A B : Set X} {z : X} :
    z ∈ M.mul A B ↔ ∃ i a b, a ∈ A ∧ b ∈ B ∧ M.op i a b = z := Iff.rfl
theorem mul_mono (M : StarSet X ι) {A₁ A₂ B₁ B₂ : Set X} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    M.mul A₁ B₁ ⊆ M.mul A₂ B₂ := by
  rintro z ⟨i, a, b, ha, hb, rfl⟩; exact ⟨i, a, b, hA ha, hB hb, rfl⟩
@[simp] theorem mul_empty_left (M : StarSet X ι) (B : Set X) : M.mul ∅ B = ∅ := by ext; simp
@[simp] theorem mul_empty_right (M : StarSet X ι) (A : Set X) : M.mul A ∅ = ∅ := by ext; simp

/-- A subset `Y ⊆ X` is a $*$-subset (substar) of `M` if it is closed under every `M.op i`. -/
def IsSubstar (M : StarSet X ι) (Y : Set X) : Prop :=
  ∀ i, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, M.op i y₁ y₂ ∈ Y
theorem isSubstar_def (M : StarSet X ι) (Y : Set X) :
    M.IsSubstar Y ↔ ∀ i, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, M.op i y₁ y₂ ∈ Y := Iff.rfl
@[simp, grind =] theorem isSubstar_iff (M : StarSet X ι) (Y : Set X) :
    M.IsSubstar Y ↔ ∀ i, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, M.op i y₁ y₂ ∈ Y := Iff.rfl
theorem isSubstar_univ (M : StarSet X ι) : M.IsSubstar Set.univ := fun _ _ _ _ _ ↦ Set.mem_univ _
theorem isSubstar_sInter (M : StarSet X ι) {𝒞 : Set (Set X)}
    (h𝒞 : ∀ Y ∈ 𝒞, M.IsSubstar Y) : M.IsSubstar (⋂₀ 𝒞) :=
  fun i y₁ hy₁ y₂ hy₂ Y hY ↦ h𝒞 Y hY i y₁ (hy₁ Y hY) y₂ (hy₂ Y hY)
theorem isSubstar_iInter {α : Sort*} (M : StarSet X ι) {Y : α → Set X}
    (hY : ∀ a, M.IsSubstar (Y a)) : M.IsSubstar (⋂ a, Y a) := by
  intro i y₁ hy₁ y₂ hy₂
  rw [Set.mem_iInter] at hy₁ hy₂ ⊢
  exact fun a ↦ hY a i y₁ (hy₁ a) y₂ (hy₂ a)
theorem eval_mem_of_isSubstar {M : StarSet X ι} {Y : Set X} (hY : M.IsSubstar Y)
    {t : StarExpr ι X} (ht : ∀ a ∈ t.leaves, a ∈ Y) : t.eval M ∈ Y := by
  induction t with
  | leaf x => exact ht x (by simp)
  | node i _ _ ih₁ ih₂ =>
    exact hY i _ (ih₁ fun a ha ↦ ht a (by simp [ha])) _ (ih₂ fun a ha ↦ ht a (by simp [ha]))

/-- The $*$-subset of `M` generated by `S`: the intersection of all $*$-subsets containing `S`. -/
def closure (M : StarSet X ι) (S : Set X) : Set X := ⋂₀ {Y | M.IsSubstar Y ∧ S ⊆ Y}
theorem closure_def (M : StarSet X ι) (S : Set X) :
    M.closure S = ⋂₀ {Y | M.IsSubstar Y ∧ S ⊆ Y} := rfl
@[simp, grind =] theorem mem_closure_iff (M : StarSet X ι) (S : Set X) (x : X) :
    x ∈ M.closure S ↔ ∀ Y, M.IsSubstar Y → S ⊆ Y → x ∈ Y := by simp [closure]
theorem subset_closure (M : StarSet X ι) (S : Set X) : S ⊆ M.closure S :=
  fun x hx ↦ (M.mem_closure_iff S x).mpr fun _ _ hSY ↦ hSY hx
theorem isSubstar_closure (M : StarSet X ι) (S : Set X) : M.IsSubstar (M.closure S) :=
  M.isSubstar_sInter fun _ hY ↦ hY.1
theorem closure_min (M : StarSet X ι) {S Y : Set X} (hY : M.IsSubstar Y) (hSY : S ⊆ Y) :
    M.closure S ⊆ Y := fun _ hx ↦ (M.mem_closure_iff S _).mp hx Y hY hSY

/-- Inductively defined $n$-fold mixed product powers `S^n` of a subset `S` in a $*$-set:
`pow M S 0 = ∅`, `pow M S 1 = S`, and for `n ≥ 2`,
`pow M S n = ⋃ k ∈ Icc 1 (n - 1), mul M (pow M S k) (pow M S (n - k))`. -/
def pow (M : StarSet X ι) (S : Set X) : ℕ → Set X
  | 0 => ∅
  | 1 => S
  | n + 2 =>
    ⋃ (k : ℕ) (hk : k ∈ Finset.Icc 1 (n + 1)),
      have : k < n + 2 := by rw [Finset.mem_Icc] at hk; omega
      have : n + 2 - k < n + 2 := by rw [Finset.mem_Icc] at hk; omega
      M.mul (pow M S k) (pow M S (n + 2 - k))
@[simp, grind =] theorem pow_zero (M : StarSet X ι) (S : Set X) : M.pow S 0 = ∅ := by rw [pow]
@[simp, grind =] theorem pow_one (M : StarSet X ι) (S : Set X) : M.pow S 1 = S := by rw [pow]
theorem pow_add_two (M : StarSet X ι) (S : Set X) (n : ℕ) :
    M.pow S (n + 2) = ⋃ k ∈ Finset.Icc 1 (n + 1), M.mul (M.pow S k) (M.pow S (n + 2 - k)) := by
  rw [pow]
theorem pow_two (M : StarSet X ι) (S : Set X) : M.pow S 2 = M.mul S S := by simp [pow_add_two]
theorem pow_mono (M : StarSet X ι) {S T : Set X} (h : S ⊆ T) (n : ℕ) : M.pow S n ⊆ M.pow T n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simpa using h
    | n + 2 =>
      rw [pow_add_two, pow_add_two]
      refine Set.iUnion₂_mono fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      exact M.mul_mono (ih k (by omega)) (ih (n + 2 - k) (by omega))

/-- The cumulative power `S^{≤ n} = ⋃ k ∈ Icc 1 n, S^k`. -/
def powLe (M : StarSet X ι) (S : Set X) (n : ℕ) : Set X := ⋃ k ∈ Finset.Icc 1 n, M.pow S k
theorem powLe_def (M : StarSet X ι) (S : Set X) (n : ℕ) :
    M.powLe S n = ⋃ k ∈ Finset.Icc 1 n, M.pow S k := rfl
@[simp, grind =] theorem mem_powLe_iff (M : StarSet X ι) (S : Set X) (n : ℕ) (x : X) :
    x ∈ M.powLe S n ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ x ∈ M.pow S k := by simp [powLe, and_assoc]
@[simp] theorem powLe_zero (M : StarSet X ι) (S : Set X) : M.powLe S 0 = ∅ := by ext; simp
@[simp]
theorem powLe_one (M : StarSet X ι) (S : Set X) : M.powLe S 1 = S := by
  ext x; simp only [mem_powLe_iff]
  refine ⟨?_, fun hx ↦ ⟨1, le_rfl, le_rfl, by simpa using hx⟩⟩
  rintro ⟨k, hk1, hk2, hxk⟩
  have hk : k = 1 := by omega
  rwa [hk, pow_one] at hxk
theorem pow_subset_powLe (M : StarSet X ι) (S : Set X) {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    M.pow S k ⊆ M.powLe S n := fun _ hx ↦ (M.mem_powLe_iff S n _).mpr ⟨k, hk1, hkn, hx⟩
theorem powLe_mono_left (M : StarSet X ι) {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    M.powLe S n ⊆ M.powLe T n := by
  intro x hx; rcases (M.mem_powLe_iff S n x).mp hx with ⟨k, hk1, hkn, hxk⟩
  exact (M.mem_powLe_iff T n x).mpr ⟨k, hk1, hkn, M.pow_mono h k hxk⟩
theorem powLe_mono_right (M : StarSet X ι) (S : Set X) {m n : ℕ} (h : m ≤ n) :
    M.powLe S m ⊆ M.powLe S n := by
  intro x hx; rcases (M.mem_powLe_iff S m x).mp hx with ⟨k, hk1, hkm, hxk⟩
  exact (M.mem_powLe_iff S n x).mpr ⟨k, hk1, hkm.trans h, hxk⟩

/-- The union of all positive powers `S^∞ = ⋃ n ≥ 1, S^n`. -/
def powInf (M : StarSet X ι) (S : Set X) : Set X := ⋃ n ≥ 1, M.pow S n
theorem powInf_def (M : StarSet X ι) (S : Set X) : M.powInf S = ⋃ n ≥ 1, M.pow S n := rfl
@[simp, grind =] theorem mem_powInf_iff (M : StarSet X ι) (S : Set X) (x : X) :
    x ∈ M.powInf S ↔ ∃ n, 1 ≤ n ∧ x ∈ M.pow S n := by simp [powInf]
theorem pow_subset_powInf (M : StarSet X ι) (S : Set X) {n : ℕ} (hn : 1 ≤ n) :
    M.pow S n ⊆ M.powInf S := fun _ hx ↦ (M.mem_powInf_iff S _).mpr ⟨n, hn, hx⟩
theorem subset_powInf (M : StarSet X ι) (S : Set X) : S ⊆ M.powInf S :=
  fun x hx ↦ (M.mem_powInf_iff S x).mpr ⟨1, le_rfl, by rwa [M.pow_one]⟩
theorem powInf_mono (M : StarSet X ι) {S T : Set X} (h : S ⊆ T) : M.powInf S ⊆ M.powInf T := by
  intro x hx; rcases (M.mem_powInf_iff S x).mp hx with ⟨n, hn, hxn⟩
  exact (M.mem_powInf_iff T x).mpr ⟨n, hn, M.pow_mono h n hxn⟩

/-- Characterization of `M.pow S n` as the evaluations of binary expression trees with `n` leaves
in `S`. -/
theorem mem_pow_iff_exists_expr (M : StarSet X ι) (S : Set X) {n : ℕ} (hn : 1 ≤ n) (x : X) :
    x ∈ M.pow S n ↔
      ∃ t : StarExpr ι X, (∀ a ∈ t.leaves, a ∈ S) ∧ t.leaves.length = n ∧ t.eval M = x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      simp only [pow_one]
      refine ⟨fun hx ↦ ⟨.leaf x, fun a ha ↦ ?_, rfl, rfl⟩, ?_⟩
      · simp only [StarExpr.leaves_leaf, List.mem_singleton] at ha; rwa [ha]
      · rintro ⟨t, ht, hlen, rfl⟩
        cases t with
        | leaf a => exact ht a (by simp)
        | node i t₁ t₂ =>
          simp only [StarExpr.leaves_length, StarExpr.size_node] at hlen
          have := t₁.size_pos; have := t₂.size_pos; omega
    | n + 2 =>
      rw [pow_add_two]
      constructor
      · intro hx
        simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hx
        rcases hx with ⟨k, ⟨hk1, hk2⟩, i, a, b, ha, hb, rfl⟩
        obtain ⟨t₁, ht₁, hl₁, rfl⟩ := (ih k (by omega) hk1 a).mp ha
        obtain ⟨t₂, ht₂, hl₂, rfl⟩ := (ih (n + 2 - k) (by omega) (by omega) b).mp hb
        refine ⟨.node i t₁ t₂, ?_, ?_, rfl⟩
        · intro c hc; simp only [StarExpr.leaves_node, List.mem_append] at hc
          exact hc.elim (ht₁ c) (ht₂ c)
        · simp only [StarExpr.leaves_node, List.length_append, hl₁, hl₂]; omega
      · rintro ⟨t, ht, hlen, rfl⟩
        cases t with
        | leaf a => simp at hlen
        | node i t₁ t₂ =>
          simp only [StarExpr.leaves_node, List.length_append] at hlen
          have hl₁ : 1 ≤ t₁.leaves.length := by rw [StarExpr.leaves_length]; exact t₁.size_pos
          have hl₂ : 1 ≤ t₂.leaves.length := by rw [StarExpr.leaves_length]; exact t₂.size_pos
          have hsub : n + 2 - t₁.leaves.length = t₂.leaves.length := by omega
          simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop]
          refine ⟨t₁.leaves.length, ⟨hl₁, by omega⟩, i, t₁.eval M, t₂.eval M, ?_, ?_, rfl⟩
          · exact (ih t₁.leaves.length (by omega) hl₁ _).mpr
              ⟨t₁, fun a ha ↦ ht a (by simp [ha]), rfl, rfl⟩
          · rw [hsub]
            exact (ih t₂.leaves.length (by omega) hl₂ _).mpr
              ⟨t₂, fun a ha ↦ ht a (by simp [ha]), rfl, rfl⟩

/-- An element `e : X` is a two-sided identity for all binary operations of `M`. -/
def IsUnit (M : StarSet X ι) (e : X) : Prop := ∀ i x, M.op i e x = x ∧ M.op i x e = x
theorem isUnit_def (M : StarSet X ι) (e : X) :
    M.IsUnit e ↔ ∀ i x, M.op i e x = x ∧ M.op i x e = x := Iff.rfl
@[simp, grind =] theorem isUnit_iff (M : StarSet X ι) (e : X) :
    M.IsUnit e ↔ ∀ i x, M.op i e x = x ∧ M.op i x e = x := Iff.rfl

/-- Unital powers of `S`: `{e}` at `n = 0` and `M.pow S n` for `n ≥ 1`. -/
def unitalPow (M : StarSet X ι) (e : X) (S : Set X) : ℕ → Set X
  | 0 => {e}
  | n + 1 => M.pow S (n + 1)
@[simp, grind =] theorem unitalPow_zero (M : StarSet X ι) (e : X) (S : Set X) :
    M.unitalPow e S 0 = {e} := rfl
@[simp, grind =] theorem unitalPow_succ (M : StarSet X ι) (e : X) (S : Set X) (n : ℕ) :
    M.unitalPow e S (n + 1) = M.pow S (n + 1) := rfl

/-- The union of all unital powers `⋃ n ≥ 0, unitalPow M e S n`. -/
def unitalPowInf (M : StarSet X ι) (e : X) (S : Set X) : Set X := ⋃ n : ℕ, M.unitalPow e S n
theorem unitalPowInf_def (M : StarSet X ι) (e : X) (S : Set X) :
    M.unitalPowInf e S = ⋃ n : ℕ, M.unitalPow e S n := rfl
theorem unitalPowInf_eq_insert (M : StarSet X ι) (e : X) (S : Set X) :
    M.unitalPowInf e S = insert e (M.powInf S) := by
  ext x
  simp only [unitalPowInf, Set.mem_iUnion, Set.mem_insert_iff, mem_powInf_iff]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl (by simpa using hn)
    | succ k => exact Or.inr ⟨k + 1, Nat.succ_pos k, hn⟩
  · rintro (rfl | ⟨n, hn, hxn⟩)
    · exact ⟨0, rfl⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      exact ⟨k + 1, hxn⟩

/-- Submultiplicativity of powers: `S^k * S^l ⊆ S^{k + l}` for `k, l ≥ 1`. -/
theorem mul_pow_subset (M : StarSet X ι) (S : Set X) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    M.mul (M.pow S k) (M.pow S l) ⊆ M.pow S (k + l) := by
  obtain ⟨m, hm⟩ : ∃ m, k + l = m + 2 := ⟨k + l - 2, by omega⟩
  rw [hm, pow_add_two]
  intro z hz
  simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop]
  refine ⟨k, ⟨hk, by omega⟩, ?_⟩
  have hl' : m + 2 - k = l := by omega
  rwa [hl']
theorem isSubstar_powInf (M : StarSet X ι) (S : Set X) : M.IsSubstar (M.powInf S) := by
  intro i x hx y hy
  rcases (M.mem_powInf_iff S x).mp hx with ⟨k, hk, hxk⟩
  rcases (M.mem_powInf_iff S y).mp hy with ⟨l, hl, hyl⟩
  exact M.pow_subset_powInf S (by omega) (M.mul_pow_subset S hk hl ⟨i, x, y, hxk, hyl, rfl⟩)

/-- Explicit description of the generated $*$-subset: `⟨S⟩ = S^∞`. -/
theorem closure_eq_powInf (M : StarSet X ι) (S : Set X) : M.closure S = M.powInf S := by
  refine Set.Subset.antisymm (M.closure_min (M.isSubstar_powInf S) (M.subset_powInf S)) ?_
  intro x hx
  rcases (M.mem_powInf_iff S x).mp hx with ⟨n, hn, hxn⟩
  rcases (M.mem_pow_iff_exists_expr S hn x).mp hxn with ⟨t, ht, _, rfl⟩
  exact M.eval_mem_of_isSubstar (M.isSubstar_closure S) fun a ha ↦ M.subset_closure S (ht a ha)

/-- The unital union `unitalPowInf M e S` is a $*$-subset when `e` is a unit. -/
theorem isSubstar_unitalPowInf {M : StarSet X ι} {e : X} (he : M.IsUnit e) (S : Set X) :
    M.IsSubstar (M.unitalPowInf e S) := by
  rw [unitalPowInf_eq_insert]
  intro i x hx y hy
  rcases hx with rfl | hx
  · rw [(he i y).1]; exact hy
  · rcases hy with rfl | hy
    · rw [(he i x).2]; exact Or.inr hx
    · exact Or.inr (M.isSubstar_powInf S i x hx y hy)

/-- `unitalPowInf M e S` is the smallest unital $*$-subset containing `S`. -/
theorem unitalPowInf_eq_sInter {M : StarSet X ι} {e : X} (he : M.IsUnit e) (S : Set X) :
    M.unitalPowInf e S = ⋂₀ {Y | M.IsSubstar Y ∧ e ∈ Y ∧ S ⊆ Y} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    simp only [Set.mem_sInter, Set.mem_ofPred_eq]
    rintro Y ⟨hY, heY, hSY⟩
    rw [unitalPowInf_eq_insert] at hx
    rcases hx with rfl | hx
    · exact heY
    · rw [← M.closure_eq_powInf S] at hx; exact M.closure_min hY hSY hx
  · refine Set.sInter_subset_of_mem ⟨M.isSubstar_unitalPowInf he S, ?_, ?_⟩
    · rw [unitalPowInf_eq_insert]; exact Set.mem_insert e _
    · rw [unitalPowInf_eq_insert]; exact (M.subset_powInf S).trans (Set.subset_insert e _)

/-- Submultiplicativity of cumulative powers: `S^{≤ k} * S^{≤ l} ⊆ S^{≤ k + l}`. -/
theorem mul_powLe_subset (M : StarSet X ι) (S : Set X) {k l : ℕ} :
    M.mul (M.powLe S k) (M.powLe S l) ⊆ M.powLe S (k + l) := by
  rintro z ⟨i, x, y, hx, hy, rfl⟩
  rcases (M.mem_powLe_iff S k x).mp hx with ⟨a, ha1, hak, hxa⟩
  rcases (M.mem_powLe_iff S l y).mp hy with ⟨b, hb1, hbl, hyb⟩
  exact M.pow_subset_powLe S (by omega) (by omega)
    (M.mul_pow_subset S ha1 hb1 ⟨i, x, y, hxa, hyb, rfl⟩)

/-- Iterated power inclusion: `(S^k)^l ⊆ S^{k * l}` for `k, l ≥ 1`. -/
theorem pow_pow_subset (M : StarSet X ι) (S : Set X) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    M.pow (M.pow S k) l ⊆ M.pow S (k * l) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 => omega
    | 1 => simp
    | l + 2 =>
      rw [pow_add_two]
      intro z hz
      simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hz
      rcases hz with ⟨a, ⟨ha1, ha2⟩, i, x, y, hx, hy, rfl⟩
      have hmul : k * a + k * (l + 2 - a) = k * (l + 2) := by rw [← Nat.mul_add]; congr 1; omega
      rw [← hmul]
      exact M.mul_pow_subset S (Nat.mul_pos hk ha1) (Nat.mul_pos hk (by omega))
        ⟨i, x, y, ih a (by omega) ha1 hx, ih (l + 2 - a) (by omega) (by omega) hy, rfl⟩

/-- Iterated cumulative power inclusion: `(S^{≤ k})^{≤ l} ⊆ S^{≤ k * l}`. -/
theorem powLe_powLe_subset (M : StarSet X ι) (S : Set X) (k l : ℕ) :
    M.powLe (M.powLe S k) l ⊆ M.powLe S (k * l) := by
  have hpow : ∀ m, 1 ≤ m → M.pow (M.powLe S k) m ⊆ M.powLe S (k * m) := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 => omega
      | 1 => simp
      | m + 2 =>
        rw [pow_add_two]
        intro z hz
        simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hz
        rcases hz with ⟨a, ⟨ha1, ha2⟩, i, x, y, hx, hy, rfl⟩
        have hmul : k * a + k * (m + 2 - a) = k * (m + 2) := by rw [← Nat.mul_add]; congr 1; omega
        rw [← hmul]
        exact M.mul_powLe_subset S
          ⟨i, x, y, ih a (by omega) ha1 hx, ih (m + 2 - a) (by omega) (by omega) hy, rfl⟩
  intro x hx
  rcases (M.mem_powLe_iff (M.powLe S k) l x).mp hx with ⟨m, hm1, hml, hxm⟩
  exact M.powLe_mono_right S (Nat.mul_le_mul_left k hml) (hpow m hm1 hxm)

end Basic

/-! ### Section 6.2: Word length, induced metrics `ν_H` and `ρ`, and word metrics `d_S`, `d_S'` -/

section WordLength

variable {X ι : Type*}

/-- Word length `ν_S(x)` of an element `x` with respect to a subset `S` of a $*$-set `M`:
the least `n ≥ 1` with `x ∈ S^n`, or `⊤` if `x ∉ S^∞`. -/
noncomputable def wordLength (M : StarSet X ι) (S : Set X) (x : X) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n) (_ : x ∈ M.pow S n), (n : ℝ≥0∞)
theorem wordLength_def (M : StarSet X ι) (S : Set X) (x : X) :
    M.wordLength S x = ⨅ (n : ℕ) (_ : 1 ≤ n) (_ : x ∈ M.pow S n), (n : ℝ≥0∞) := rfl

/-- Unital word length of `x` with respect to `S` and identity `e`: `0` at `e` and
`M.wordLength S x` otherwise. -/
noncomputable def unitalWordLength (M : StarSet X ι) (e : X) (S : Set X) (x : X) : ℝ≥0∞ :=
  @ite _ (x = e) (Classical.propDecidable _) 0 (M.wordLength S x)
theorem unitalWordLength_def (M : StarSet X ι) (e : X) (S : Set X) (x : X) :
    M.unitalWordLength e S x =
      @ite _ (x = e) (Classical.propDecidable _) 0 (M.wordLength S x) := rfl
@[simp, grind =] theorem unitalWordLength_self (M : StarSet X ι) (e : X) (S : Set X) :
    M.unitalWordLength e S e = 0 := by classical simp [unitalWordLength]
theorem unitalWordLength_of_ne (M : StarSet X ι) (e : X) (S : Set X) {x : X} (hx : x ≠ e) :
    M.unitalWordLength e S x = M.wordLength S x := by classical simp [unitalWordLength, hx]
theorem one_le_wordLength (M : StarSet X ι) (S : Set X) (x : X) : 1 ≤ M.wordLength S x := by
  rw [wordLength]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun _ ↦ ?_
  exact_mod_cast hn
theorem wordLength_le_of_mem_pow (M : StarSet X ι) (S : Set X) {n : ℕ} (hn : 1 ≤ n)
    {x : X} (hx : x ∈ M.pow S n) : M.wordLength S x ≤ n := by
  rw [wordLength]; exact iInf_le_of_le n (iInf_le_of_le hn (iInf_le _ hx))
theorem wordLength_eq_one_of_mem (M : StarSet X ι) {S : Set X} {x : X} (hx : x ∈ S) :
    M.wordLength S x = 1 :=
  le_antisymm (by simpa using M.wordLength_le_of_mem_pow S le_rfl (by rwa [M.pow_one]))
    (M.one_le_wordLength S x)
theorem wordLength_anti (M : StarSet X ι) {S T : Set X} (h : S ⊆ T) (x : X) :
    M.wordLength T x ≤ M.wordLength S x := by
  rw [wordLength, wordLength]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun hxn ↦ ?_
  exact iInf_le_of_le n (iInf_le_of_le hn (iInf_le _ (M.pow_mono h n hxn)))

/-- `ν_S(x) ≤ n ↔ x ∈ S^{≤ n}` for every `n ≥ 1`. -/
theorem wordLength_le_nat_iff (M : StarSet X ι) (S : Set X) {n : ℕ} (_hn : 1 ≤ n) (x : X) :
    M.wordLength S x ≤ n ↔ x ∈ M.powLe S n := by
  constructor
  · intro h
    by_contra hnot
    have hlt : (n : ℝ≥0∞) + 1 ≤ M.wordLength S x := by
      rw [wordLength]
      refine le_iInf fun k ↦ le_iInf fun hk ↦ le_iInf fun hxk ↦ ?_
      have hkn : n + 1 ≤ k := by
        by_contra hle; exact hnot ((M.mem_powLe_iff S n x).mpr ⟨k, hk, by omega, hxk⟩)
      exact_mod_cast hkn
    have hle : (n : ℝ≥0∞) + 1 ≤ (n : ℝ≥0∞) + 0 := by simpa using hlt.trans h
    exact not_lt.mpr ((ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top n)).mp hle) zero_lt_one
  · intro h
    rcases (M.mem_powLe_iff S n x).mp h with ⟨k, hk1, hkn, hxk⟩
    exact (M.wordLength_le_of_mem_pow S hk1 hxk).trans (Nat.cast_le.mpr hkn)
theorem wordLength_lt_top_iff (M : StarSet X ι) (S : Set X) (x : X) :
    M.wordLength S x < ⊤ ↔ x ∈ M.powInf S := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h.ne
    have hle : M.wordLength S x ≤ (max n 1 : ℕ) :=
      hn.le.trans (Nat.cast_le.mpr (le_max_left n 1))
    rcases (M.mem_powLe_iff S (max n 1) x).mp
      ((M.wordLength_le_nat_iff S (le_max_right n 1) x).mp hle) with ⟨k, hk1, _, hxk⟩
    exact (M.mem_powInf_iff S x).mpr ⟨k, hk1, hxk⟩
  · intro h
    rcases (M.mem_powInf_iff S x).mp h with ⟨n, hn, hxn⟩
    exact (M.wordLength_le_of_mem_pow S hn hxn).trans_lt (ENNReal.natCast_lt_top n)
theorem exists_wordLength_eq_nat_of_lt_top (M : StarSet X ι) (S : Set X) {x : X}
    (hx : M.wordLength S x < ⊤) : ∃ n : ℕ, 1 ≤ n ∧ x ∈ M.pow S n ∧ M.wordLength S x = n := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ x ∈ M.pow S n :=
    (M.mem_powInf_iff S x).mp ((M.wordLength_lt_top_iff S x).mp hx)
  let n := Nat.find hex
  have hn : 1 ≤ n ∧ x ∈ M.pow S n := Nat.find_spec hex
  refine ⟨n, hn.1, hn.2, le_antisymm (M.wordLength_le_of_mem_pow S hn.1 hn.2) ?_⟩
  rw [wordLength]
  refine le_iInf fun k ↦ le_iInf fun hk ↦ le_iInf fun hxk ↦ ?_
  exact_mod_cast Nat.find_min' hex ⟨hk, hxk⟩

/-- `{x | ν_S(x) = 1} = S`. -/
theorem wordLength_eq_one_iff (M : StarSet X ι) (S : Set X) (x : X) :
    M.wordLength S x = 1 ↔ x ∈ S :=
  ⟨fun h ↦ by simpa using (M.wordLength_le_nat_iff S le_rfl x).mp (by simpa using h.le),
   M.wordLength_eq_one_of_mem⟩
theorem preimage_wordLength_one (M : StarSet X ι) (S : Set X) :
    {x | M.wordLength S x = 1} = S := by ext x; exact M.wordLength_eq_one_iff S x

/-- In the unital case, `{x | unitalWordLength M e S x = 1} = S \ {e}`. -/
theorem preimage_unitalWordLength_one (M : StarSet X ι) (e : X) (S : Set X) :
    {x | M.unitalWordLength e S x = 1} = S \ {e} := by
  ext x
  by_cases hxe : x = e
  · subst hxe; simp
  · simp [unitalWordLength_of_ne M e S hxe, M.wordLength_eq_one_iff, hxe]

/-- Subadditivity of word length under binary operations: `ν_S(x *_i y) ≤ ν_S(x) + ν_S(y)`. -/
theorem wordLength_op_le (M : StarSet X ι) (S : Set X) (i : ι) (x y : X) :
    M.wordLength S (M.op i x y) ≤ M.wordLength S x + M.wordLength S y := by
  by_cases hx : M.wordLength S x = ⊤
  · simp [hx]
  · by_cases hy : M.wordLength S y = ⊤
    · simp [hy]
    · obtain ⟨k, hk1, hxk, hkx⟩ :=
        M.exists_wordLength_eq_nat_of_lt_top S (lt_top_iff_ne_top.mpr hx)
      obtain ⟨l, hl1, hyl, hly⟩ :=
        M.exists_wordLength_eq_nat_of_lt_top S (lt_top_iff_ne_top.mpr hy)
      rw [hkx, hly]
      have hmem : M.op i x y ∈ M.pow S (k + l) :=
        M.mul_pow_subset S hk1 hl1 ⟨i, x, y, hxk, hyl, rfl⟩
      exact (M.wordLength_le_of_mem_pow S (by omega) hmem).trans (by push_cast; rfl)

/-- General tree subadditivity: `ν_S(eval M t) ≤ ∑ a ∈ t.leaves, ν_S(a)`. -/
theorem wordLength_eval_le (M : StarSet X ι) (S : Set X) (t : StarExpr ι X) :
    M.wordLength S (t.eval M) ≤ (t.leaves.map (M.wordLength S)).sum := by
  induction t with
  | leaf x => simp
  | node i t₁ t₂ ih₁ ih₂ =>
    simp only [StarExpr.eval_node, StarExpr.leaves_node, List.map_append, List.sum_append]
    exact (M.wordLength_op_le S i (t₁.eval M) (t₂.eval M)).trans (add_le_add ih₁ ih₂)

/-- The multiplicative Hausdorff-like distance `ν_H(S, S') = ⨆ x ∈ S', ν_S(x)`. -/
noncomputable def nuH (M : StarSet X ι) (S S' : Set X) : ℝ≥0∞ := ⨆ x ∈ S', M.wordLength S x
theorem nuH_def (M : StarSet X ι) (S S' : Set X) : M.nuH S S' = ⨆ x ∈ S', M.wordLength S x := rfl

/-- The additive asymmetric metric `ρ(S, S') = (ENNReal.log (ν_H(S, S'))).toENNReal`. -/
noncomputable def rho (M : StarSet X ι) (S S' : Set X) : ℝ≥0∞ :=
  (ENNReal.log (M.nuH S S')).toENNReal
theorem rho_def (M : StarSet X ι) (S S' : Set X) :
    M.rho S S' = (ENNReal.log (M.nuH S S')).toENNReal := rfl

/-- The symmetrized extended metric `ρ̂(S, S') = max (ρ(S, S')) (ρ(S', S))`. -/
noncomputable def rhoSym (M : StarSet X ι) (S S' : Set X) : ℝ≥0∞ :=
  max (M.rho S S') (M.rho S' S)
theorem rhoSym_def (M : StarSet X ι) (S S' : Set X) :
    M.rhoSym S S' = max (M.rho S S') (M.rho S' S) := rfl
theorem wordLength_le_nuH (M : StarSet X ι) (S S' : Set X) {x : X} (hx : x ∈ S') :
    M.wordLength S x ≤ M.nuH S S' := le_iSup₂_of_le x hx le_rfl
theorem nuH_le_iff (M : StarSet X ι) (S S' : Set X) (r : ℝ≥0∞) :
    M.nuH S S' ≤ r ↔ ∀ x ∈ S', M.wordLength S x ≤ r := by simp [nuH]
theorem nuH_mono_right (M : StarSet X ι) (S : Set X) {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    M.nuH S S₁ ≤ M.nuH S S₂ :=
  (M.nuH_le_iff S S₁ _).mpr fun _ hx ↦ M.wordLength_le_nuH S S₂ (h hx)
theorem nuH_anti_left (M : StarSet X ι) {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) (T : Set X) :
    M.nuH S₂ T ≤ M.nuH S₁ T :=
  (M.nuH_le_iff S₂ T _).mpr fun x hx ↦ (M.wordLength_anti h x).trans (M.wordLength_le_nuH S₁ T hx)
@[simp]
theorem nuH_union_right (M : StarSet X ι) (S A B : Set X) :
    M.nuH S (A ∪ B) = max (M.nuH S A) (M.nuH S B) := by
  refine le_antisymm ((M.nuH_le_iff S (A ∪ B) _).mpr ?_)
    (max_le (M.nuH_mono_right S Set.subset_union_left) (M.nuH_mono_right S Set.subset_union_right))
  rintro x (hx | hx)
  · exact (M.wordLength_le_nuH S A hx).trans (le_max_left _ _)
  · exact (M.wordLength_le_nuH S B hx).trans (le_max_right _ _)
theorem one_le_nuH (M : StarSet X ι) (S : Set X) {S' : Set X} (hS' : S'.Nonempty) :
    1 ≤ M.nuH S S' := by
  rcases hS' with ⟨x, hx⟩; exact (M.one_le_wordLength S x).trans (M.wordLength_le_nuH S S' hx)

/-- For `n ≥ 1`, `ν_H(S, S') ≤ n ↔ S' ⊆ S^{≤ n}`. -/
theorem nuH_le_nat_iff (M : StarSet X ι) (S : Set X) {S' : Set X} {n : ℕ} (hn : 1 ≤ n) :
    M.nuH S S' ≤ n ↔ S' ⊆ M.powLe S n := by
  rw [nuH_le_iff]
  exact ⟨fun h x hx ↦ (M.wordLength_le_nat_iff S hn x).mp (h x hx),
    fun h x hx ↦ (M.wordLength_le_nat_iff S hn x).mpr (h hx)⟩
theorem nuH_eq_one_iff (M : StarSet X ι) (S : Set X) {S' : Set X} (hS' : S'.Nonempty) :
    M.nuH S S' = 1 ↔ S' ⊆ S := by
  refine ⟨fun h ↦ by simpa using (M.nuH_le_nat_iff S le_rfl).mp (by simpa using h.le), fun h ↦ ?_⟩
  refine le_antisymm ?_ (M.one_le_nuH S hS')
  simpa using (M.nuH_le_nat_iff S le_rfl).mpr (by simpa using h)
theorem nuH_self (M : StarSet X ι) {S : Set X} (hS : S.Nonempty) : M.nuH S S = 1 :=
  (M.nuH_eq_one_iff S hS).mpr Set.Subset.rfl
theorem nuH_eq_one_and_symm_iff (M : StarSet X ι) {S S' : Set X}
    (hS : S.Nonempty) (hS' : S'.Nonempty) : M.nuH S S' = 1 ∧ M.nuH S' S = 1 ↔ S = S' := by
  rw [M.nuH_eq_one_iff S hS', M.nuH_eq_one_iff S' hS, Set.Subset.antisymm_iff, and_comm]
private theorem list_sum_map_le_mul (f : X → ℝ≥0∞) (c : ℝ≥0∞) (L : List X)
    (h : ∀ a ∈ L, f a ≤ c) : (L.map f).sum ≤ (L.length : ℝ≥0∞) * c := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    rw [add_comm ((as.length : ℝ≥0∞) * c) c]
    exact add_le_add (h a (by simp)) (ih fun b hb ↦ h b (by simp [hb]))

/-- Multiplicative triangle inequality: `ν_H(S, S'') ≤ ν_H(S, S') * ν_H(S', S'')`. -/
theorem nuH_triangle (M : StarSet X ι) (S S' S'' : Set X) (hS' : S'.Nonempty) :
    M.nuH S S'' ≤ M.nuH S S' * M.nuH S' S'' := by
  by_cases h1 : M.nuH S S' = ⊤
  · rw [h1]
    by_cases h2 : M.nuH S' S'' = 0
    · have hS'' : S'' = ∅ := by
        by_contra hne
        have hpos := M.one_le_nuH S' (Set.nonempty_iff_ne_empty.mpr hne)
        rw [h2] at hpos; exact not_lt.mpr hpos zero_lt_one
      subst hS''; simp [nuH]
    · rw [ENNReal.top_mul h2]; exact le_top
  · by_cases h2 : M.nuH S' S'' = ⊤
    · rw [h2, ENNReal.mul_top (pos_iff_ne_zero.mp (zero_lt_one.trans_le (M.one_le_nuH S hS')))]
      exact le_top
    · refine (M.nuH_le_iff S S'' _).mpr fun x hx ↦ ?_
      have hx' := (M.wordLength_le_nuH S' S'' hx).trans_lt (lt_top_iff_ne_top.mpr h2)
      obtain ⟨l, hl1, hxl, hlx⟩ := M.exists_wordLength_eq_nat_of_lt_top S' hx'
      obtain ⟨t, ht, hlen, hteval⟩ := (M.mem_pow_iff_exists_expr S' hl1 x).mp hxl
      calc M.wordLength S x = M.wordLength S (t.eval M) := by rw [hteval]
        _ ≤ (t.leaves.map (M.wordLength S)).sum := M.wordLength_eval_le S t
        _ ≤ (t.leaves.length : ℝ≥0∞) * M.nuH S S' :=
            list_sum_map_le_mul _ _ _ fun a ha ↦ M.wordLength_le_nuH S S' (ht a ha)
        _ = M.nuH S S' * M.wordLength S' x := by rw [hlen, hlx, mul_comm]
        _ ≤ M.nuH S S' * M.nuH S' S'' := mul_le_mul_right (M.wordLength_le_nuH S' S'' hx) _
theorem rho_self (M : StarSet X ι) {S : Set X} (hS : S.Nonempty) : M.rho S S = 0 := by
  simp [rho, M.nuH_self hS]
theorem rho_eq_zero_iff (M : StarSet X ι) (S : Set X) {S' : Set X} (hS' : S'.Nonempty) :
    M.rho S S' = 0 ↔ S' ⊆ S := by
  rw [rho, EReal.toENNReal_eq_zero_iff, ENNReal.log_le_zero_iff,
    ← le_antisymm_iff.trans (and_iff_left (M.one_le_nuH S hS')), M.nuH_eq_one_iff S hS']
theorem rho_eq_zero_and_symm_iff (M : StarSet X ι) {S S' : Set X}
    (hS : S.Nonempty) (hS' : S'.Nonempty) : M.rho S S' = 0 ∧ M.rho S' S = 0 ↔ S = S' := by
  rw [M.rho_eq_zero_iff S hS', M.rho_eq_zero_iff S' hS, Set.Subset.antisymm_iff, and_comm]

/-- Additive triangle inequality for `ρ`: `ρ(S, S'') ≤ ρ(S, S') + ρ(S', S'')`. -/
theorem rho_triangle (M : StarSet X ι) (S S' S'' : Set X) (hS' : S'.Nonempty) :
    M.rho S S'' ≤ M.rho S S' + M.rho S' S'' := by
  calc M.rho S S'' = (ENNReal.log (M.nuH S S'')).toENNReal := rfl
    _ ≤ (ENNReal.log (M.nuH S S' * M.nuH S' S'')).toENNReal :=
        EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (M.nuH_triangle S S' S'' hS'))
    _ = (ENNReal.log (M.nuH S S') + ENNReal.log (M.nuH S' S'')).toENNReal := by
        rw [ENNReal.log_mul_add]
    _ ≤ (ENNReal.log (M.nuH S S')).toENNReal + (ENNReal.log (M.nuH S' S'')).toENNReal :=
        EReal.toENNReal_add_le
theorem rho_lt_top_iff (M : StarSet X ι) (S S' : Set X) : M.rho S S' < ⊤ ↔ M.nuH S S' < ⊤ := by
  simp [rho, lt_top_iff_ne_top]
theorem rhoSym_self (M : StarSet X ι) {S : Set X} (hS : S.Nonempty) : M.rhoSym S S = 0 := by
  simp [rhoSym, M.rho_self hS]
theorem rhoSym_comm (M : StarSet X ι) (S S' : Set X) : M.rhoSym S S' = M.rhoSym S' S :=
  max_comm _ _
theorem rhoSym_eq_zero_iff (M : StarSet X ι) {S S' : Set X}
    (hS : S.Nonempty) (hS' : S'.Nonempty) : M.rhoSym S S' = 0 ↔ S = S' := by
  simp [rhoSym, M.rho_eq_zero_and_symm_iff hS hS']

/-- Triangle inequality for the symmetrized extended metric `ρ̂`. -/
theorem rhoSym_triangle (M : StarSet X ι) (S S' S'' : Set X) (hS' : S'.Nonempty) :
    M.rhoSym S S'' ≤ M.rhoSym S S' + M.rhoSym S' S'' := by
  rw [rhoSym]
  refine max_le ?_ ?_
  · exact (M.rho_triangle S S' S'' hS').trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (M.rho_triangle S'' S' S hS').trans
      ((add_comm _ _).le.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
theorem rhoSym_lt_top_iff (M : StarSet X ι) (S S' : Set X) :
    M.rhoSym S S' < ⊤ ↔ M.nuH S S' < ⊤ ∧ M.nuH S' S < ⊤ := by simp [rhoSym, M.rho_lt_top_iff]

/-- A subset `S ⊆ X` is a generating set of `M` if `S^∞ = Set.univ`. -/
def IsGenerating (M : StarSet X ι) (S : Set X) : Prop := M.powInf S = Set.univ
theorem isGenerating_def (M : StarSet X ι) (S : Set X) :
    M.IsGenerating S ↔ M.powInf S = Set.univ := Iff.rfl
@[simp, grind =] theorem isGenerating_iff (M : StarSet X ι) (S : Set X) :
    M.IsGenerating S ↔ M.powInf S = Set.univ := Iff.rfl
theorem wordLength_lt_top_of_isGenerating (M : StarSet X ι) {S : Set X}
    (hS : M.IsGenerating S) (x : X) : M.wordLength S x < ⊤ :=
  (M.wordLength_lt_top_iff S x).mpr (hS ▸ Set.mem_univ x)
theorem nuH_lt_top_of_finite (M : StarSet X ι) {S F : Set X}
    (hS : M.IsGenerating S) (hF : F.Finite) : M.nuH S F < ⊤ := by
  have hbound : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x ∈ F, M.wordLength S x ≤ C := by
    refine Set.Finite.induction_on F hF
      ⟨0, ENNReal.zero_lt_top, fun _ hx ↦ False.elim hx⟩ ?_
    rintro a s _ _ ⟨C, hC, hsC⟩
    refine ⟨max (M.wordLength S a) C, max_lt (M.wordLength_lt_top_of_isGenerating hS a) hC, ?_⟩
    rintro x (rfl | hx)
    · exact le_max_left _ _
    · exact (hsC x hx).trans (le_max_right _ _)
  rcases hbound with ⟨C, hC, hFC⟩
  exact ((M.nuH_le_iff S F C).mpr hFC).trans_lt hC

/-- If `S` generates `M` and `S' \ S` is finite, then `ν_H(S, S') < ⊤`. -/
theorem nuH_lt_top_of_diff_finite (M : StarSet X ι) {S S' : Set X}
    (hS : M.IsGenerating S) (hfin : (S' \ S).Finite) : M.nuH S S' < ⊤ := by
  classical
  have hsub : S' ⊆ S ∪ (S' \ S) := fun x hx ↦
    if hxS : x ∈ S then Or.inl hxS else Or.inr ⟨hx, hxS⟩
  have hle : M.nuH S S' ≤ max (M.nuH S S) (M.nuH S (S' \ S)) := by
    rw [← M.nuH_union_right]; exact M.nuH_mono_right S hsub
  have hSS : M.nuH S S ≤ 1 :=
    (M.nuH_le_iff S S 1).mpr fun x hx ↦ (M.wordLength_eq_one_of_mem hx).le
  exact hle.trans_lt (max_lt (hSS.trans_lt ENNReal.one_lt_top) (M.nuH_lt_top_of_finite hS hfin))

/-- On the family of finite generating sets, the symmetrized metric `ρ̂` is finite. -/
theorem rhoSym_lt_top_of_finite (M : StarSet X ι) {S T : Set X}
    (hS : M.IsGenerating S) (hT : M.IsGenerating T) (hSfin : S.Finite) (hTfin : T.Finite) :
    M.rhoSym S T < ⊤ :=
  (M.rhoSym_lt_top_iff S T).mpr
    ⟨M.nuH_lt_top_of_finite hS hTfin, M.nuH_lt_top_of_finite hT hSfin⟩

/-- On generating sets differing finitely from a base set `S₀`, `ρ̂` is finite. -/
theorem rhoSym_lt_top_of_finiteDiff (M : StarSet X ι) {S₀ S T : Set X}
    (hS : M.IsGenerating S) (hT : M.IsGenerating T)
    (hSS₀ : (S \ S₀).Finite) (hS₀S : (S₀ \ S).Finite)
    (hTS₀ : (T \ S₀).Finite) (hS₀T : (S₀ \ T).Finite) : M.rhoSym S T < ⊤ := by
  classical
  have hTS : (T \ S).Finite := (hTS₀.union hS₀S).subset fun x hx ↦
    if hx0 : x ∈ S₀ then Or.inr ⟨hx0, hx.2⟩ else Or.inl ⟨hx.1, hx0⟩
  have hST : (S \ T).Finite := (hSS₀.union hS₀T).subset fun x hx ↦
    if hx0 : x ∈ S₀ then Or.inr ⟨hx0, hx.2⟩ else Or.inl ⟨hx.1, hx0⟩
  exact (M.rhoSym_lt_top_iff S T).mpr
    ⟨M.nuH_lt_top_of_diff_finite hS hTS, M.nuH_lt_top_of_diff_finite hT hST⟩

/-! ### Word metrics `d_S` and `d_S'` on a $*$-set -/

/-- The general parenthesized right-multiplication reachability sets `[x, S, n]`:
`[x, S, 0] = {x}` and `[x, S, n + 1] = ⋃ k ≤ n, [x, S, k] * S^{n + 1 - k}`. -/
def leftReach (M : StarSet X ι) (S : Set X) (x : X) : ℕ → Set X
  | 0 => {x}
  | n + 1 =>
    ⋃ (k : ℕ) (hk : k ∈ Finset.range (n + 1)),
      have : k < n + 1 := Finset.mem_range.mp hk
      M.mul (leftReach M S x k) (M.pow S (n + 1 - k))
@[simp, grind =] theorem leftReach_zero (M : StarSet X ι) (S : Set X) (x : X) :
    M.leftReach S x 0 = {x} := by rw [leftReach]
theorem leftReach_succ (M : StarSet X ι) (S : Set X) (x : X) (n : ℕ) :
    M.leftReach S x (n + 1) =
      ⋃ k ∈ Finset.range (n + 1), M.mul (M.leftReach S x k) (M.pow S (n + 1 - k)) := by
  rw [leftReach]
theorem mul_singleton_pow_subset_leftReach (M : StarSet X ι) (S : Set X) (x : X)
    {n : ℕ} (hn : 1 ≤ n) : M.mul {x} (M.pow S n) ⊆ M.leftReach S x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [leftReach_succ]
  intro z hz
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  exact ⟨0, Nat.succ_pos m, by simpa using hz⟩
theorem mul_leftReach_pow_subset (M : StarSet X ι) (S : Set X) (x : X)
    {m l : ℕ} (hl : 1 ≤ l) : M.mul (M.leftReach S x m) (M.pow S l) ⊆ M.leftReach S x (m + l) := by
  obtain ⟨r, hr⟩ : ∃ r, m + l = r + 1 := ⟨m + l - 1, by omega⟩
  rw [hr, leftReach_succ]
  intro z hz
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  refine ⟨m, by omega, ?_⟩
  have hsub : r + 1 - m = l := by omega
  rwa [hsub]

/-- Transitivity of `[x, S, n]`: `y ∈ [x, S, m]` and `z ∈ [y, S, n]` imply `z ∈ [x, S, m + n]`. -/
theorem leftReach_trans (M : StarSet X ι) (S : Set X) {x y z : X} {m n : ℕ}
    (hxy : y ∈ M.leftReach S x m) (hyz : z ∈ M.leftReach S y n) : z ∈ M.leftReach S x (m + n) := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    cases n with
    | zero => simp only [leftReach_zero, Set.mem_singleton_iff] at hyz; simpa [hyz] using hxy
    | succ k =>
      rw [leftReach_succ] at hyz
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hyz
      rcases hyz with ⟨j, hj, i, u, v, hu, hv, rfl⟩
      have hadd : m + j + (k + 1 - j) = m + (k + 1) := by omega
      rw [← hadd]
      exact M.mul_leftReach_pow_subset S x (by omega) ⟨i, u, v, ih j (by omega) hu, hv, rfl⟩

/-- Left-associated reachability sets `[x, S, n]'`:
`[x, S, 0]' = {x}` and `[x, S, n + 1]' = [x, S, n]' * S`. -/
def leftAssocReach (M : StarSet X ι) (S : Set X) (x : X) : ℕ → Set X
  | 0 => {x}
  | n + 1 => M.mul (leftAssocReach M S x n) S
@[simp, grind =] theorem leftAssocReach_zero (M : StarSet X ι) (S : Set X) (x : X) :
    M.leftAssocReach S x 0 = {x} := rfl
@[simp, grind =] theorem leftAssocReach_succ (M : StarSet X ι) (S : Set X) (x : X) (n : ℕ) :
    M.leftAssocReach S x (n + 1) = M.mul (M.leftAssocReach S x n) S := rfl
theorem leftAssocReach_subset_leftReach (M : StarSet X ι) (S : Set X) (x : X) (n : ℕ) :
    M.leftAssocReach S x n ⊆ M.leftReach S x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [leftAssocReach_succ]
    exact (M.mul_mono ih (M.pow_one S).symm.subset).trans (M.mul_leftReach_pow_subset S x le_rfl)

/-- Transitivity of `[x, S, n]'`: `y ∈ [x, S, m]'` and `z ∈ [y, S, n]'` imply
`z ∈ [x, S, m + n]'`. -/
theorem leftAssocReach_trans (M : StarSet X ι) (S : Set X) {x y z : X} {m n : ℕ}
    (hxy : y ∈ M.leftAssocReach S x m) (hyz : z ∈ M.leftAssocReach S y n) :
    z ∈ M.leftAssocReach S x (m + n) := by
  induction n generalizing z with
  | zero => simp only [leftAssocReach_zero, Set.mem_singleton_iff] at hyz; simpa [hyz] using hxy
  | succ k ih =>
    rw [leftAssocReach_succ] at hyz
    rcases hyz with ⟨i, u, v, hu, hv, rfl⟩
    rw [Nat.add_succ, leftAssocReach_succ]
    exact ⟨i, u, v, ih hu, hv, rfl⟩

/-- The word metric `d_S(x, y) = ⨅ n, (y ∈ [x, S, n]) → n` on a $*$-set. -/
noncomputable def wordDist (M : StarSet X ι) (S : Set X) (x y : X) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : y ∈ M.leftReach S x n), (n : ℝ≥0∞)
theorem wordDist_def (M : StarSet X ι) (S : Set X) (x y : X) :
    M.wordDist S x y = ⨅ (n : ℕ) (_ : y ∈ M.leftReach S x n), (n : ℝ≥0∞) := rfl

/-- The left-associated word metric `d_S'(x, y) = ⨅ n, (y ∈ [x, S, n]') → n` on a $*$-set. -/
noncomputable def wordDistLeft (M : StarSet X ι) (S : Set X) (x y : X) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : y ∈ M.leftAssocReach S x n), (n : ℝ≥0∞)
theorem wordDistLeft_def (M : StarSet X ι) (S : Set X) (x y : X) :
    M.wordDistLeft S x y = ⨅ (n : ℕ) (_ : y ∈ M.leftAssocReach S x n), (n : ℝ≥0∞) := rfl

/-- Symmetrized word metric `d̂_S(x, y) = max (d_S(x, y)) (d_S(y, x))`. -/
noncomputable def wordDistSym (M : StarSet X ι) (S : Set X) (x y : X) : ℝ≥0∞ :=
  max (M.wordDist S x y) (M.wordDist S y x)

/-- Symmetrized left-associated word metric `d̂_S'(x, y) = max (d_S'(x, y)) (d_S'(y, x))`. -/
noncomputable def wordDistLeftSym (M : StarSet X ι) (S : Set X) (x y : X) : ℝ≥0∞ :=
  max (M.wordDistLeft S x y) (M.wordDistLeft S y x)
private theorem reachDist_eq_zero_iff {R : X → ℕ → Set X} (h0 : ∀ x, R x 0 = {x}) (x y : X) :
    (⨅ (n : ℕ) (_ : y ∈ R x n), (n : ℝ≥0∞)) = 0 ↔ x = y := by
  constructor
  · intro h; by_contra hne
    have h1 : (1 : ℝ≥0∞) ≤ ⨅ (n : ℕ) (_ : y ∈ R x n), (n : ℝ≥0∞) := by
      refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
      cases n with
      | zero => rw [h0] at hn; exact False.elim (hne (Set.mem_singleton_iff.mp hn).symm)
      | succ k => exact_mod_cast Nat.succ_pos k
    rw [h] at h1; exact not_lt.mpr h1 zero_lt_one
  · rintro rfl
    exact le_antisymm (iInf_le_of_le 0 (iInf_le_of_le (by simp [h0]) (by simp))) bot_le
private theorem reachDist_triangle {R : X → ℕ → Set X}
    (htrans : ∀ {x y z : X} {m n : ℕ}, y ∈ R x m → z ∈ R y n → z ∈ R x (m + n)) (x y z : X) :
    (⨅ (n : ℕ) (_ : z ∈ R x n), (n : ℝ≥0∞)) ≤
      (⨅ (m : ℕ) (_ : y ∈ R x m), (m : ℝ≥0∞)) + (⨅ (n : ℕ) (_ : z ∈ R y n), (n : ℝ≥0∞)) := by
  classical
  let d : X → X → ℝ≥0∞ := fun a b ↦ ⨅ (n : ℕ) (_ : b ∈ R a n), (n : ℝ≥0∞)
  change d x z ≤ d x y + d y z
  by_cases hxy : d x y = ⊤
  · simp [hxy]
  · by_cases hyz : d y z = ⊤
    · simp [hyz]
    · have hex : ∀ a b : X, d a b ≠ ⊤ → ∃ n : ℕ, b ∈ R a n ∧ d a b = n := by
        intro a b hab
        have hne : ∃ n : ℕ, b ∈ R a n := by
          by_contra hall; push Not at hall; apply hab
          exact top_le_iff.mp (le_iInf fun n ↦ le_iInf fun hn ↦ False.elim (hall n hn))
        let n := Nat.find hne
        refine ⟨n, Nat.find_spec hne, le_antisymm
          (iInf_le_of_le n (iInf_le _ (Nat.find_spec hne))) ?_⟩
        refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
        exact_mod_cast Nat.find_min' hne hk
      obtain ⟨m, hxm, hdm⟩ := hex x y hxy
      obtain ⟨n, hyn, hdn⟩ := hex y z hyz
      rw [hdm, hdn]
      exact (iInf_le_of_le (m + n) (iInf_le _ (htrans hxm hyn))).trans (by push_cast; rfl)
/-- `d_S(x, y) = 0 ↔ x = y` (nondegeneracy of the word metric `d_S`). -/
theorem wordDist_eq_zero_iff (M : StarSet X ι) (S : Set X) (x y : X) :
    M.wordDist S x y = 0 ↔ x = y := reachDist_eq_zero_iff (M.leftReach_zero S) x y
@[simp] theorem wordDist_self (M : StarSet X ι) (S : Set X) (x : X) : M.wordDist S x x = 0 :=
  (M.wordDist_eq_zero_iff S x x).mpr rfl
/-- Triangle inequality for `d_S`: `d_S(x, z) ≤ d_S(x, y) + d_S(y, z)`. -/
theorem wordDist_triangle (M : StarSet X ι) (S : Set X) (x y z : X) :
    M.wordDist S x z ≤ M.wordDist S x y + M.wordDist S y z :=
  reachDist_triangle (M.leftReach_trans S) x y z
/-- `d_S'(x, y) = 0 ↔ x = y` (nondegeneracy of the left-associated word metric `d_S'`). -/
theorem wordDistLeft_eq_zero_iff (M : StarSet X ι) (S : Set X) (x y : X) :
    M.wordDistLeft S x y = 0 ↔ x = y := reachDist_eq_zero_iff (M.leftAssocReach_zero S) x y
@[simp] theorem wordDistLeft_self (M : StarSet X ι) (S : Set X) (x : X) :
    M.wordDistLeft S x x = 0 := (M.wordDistLeft_eq_zero_iff S x x).mpr rfl
/-- Triangle inequality for `d_S'`: `d_S'(x, z) ≤ d_S'(x, y) + d_S'(y, z)`. -/
theorem wordDistLeft_triangle (M : StarSet X ι) (S : Set X) (x y z : X) :
    M.wordDistLeft S x z ≤ M.wordDistLeft S x y + M.wordDistLeft S y z :=
  reachDist_triangle (M.leftAssocReach_trans S) x y z
theorem wordDist_le_wordDistLeft (M : StarSet X ι) (S : Set X) (x y : X) :
    M.wordDist S x y ≤ M.wordDistLeft S x y := by
  rw [wordDist, wordDistLeft]
  exact le_iInf fun n ↦ le_iInf fun hn ↦
    iInf_le_of_le n (iInf_le _ (M.leftAssocReach_subset_leftReach S x n hn))
theorem wordDistSym_comm (M : StarSet X ι) (S : Set X) (x y : X) :
    M.wordDistSym S x y = M.wordDistSym S y x := max_comm _ _
theorem wordDistSym_eq_zero_iff (M : StarSet X ι) (S : Set X) (x y : X) :
    M.wordDistSym S x y = 0 ↔ x = y := by
  rw [wordDistSym, max_eq_iff]; simp only [M.wordDist_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1.symm),
    fun h ↦ by subst h; exact Or.inl ⟨rfl, le_rfl⟩⟩
theorem wordDistSym_triangle (M : StarSet X ι) (S : Set X) (x y z : X) :
    M.wordDistSym S x z ≤ M.wordDistSym S x y + M.wordDistSym S y z := by
  rw [wordDistSym]
  refine max_le ?_ ?_
  · exact (M.wordDist_triangle S x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (M.wordDist_triangle S z y x).trans
      ((add_comm _ _).le.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
theorem wordDistLeftSym_comm (M : StarSet X ι) (S : Set X) (x y : X) :
    M.wordDistLeftSym S x y = M.wordDistLeftSym S y x := max_comm _ _
theorem wordDistLeftSym_eq_zero_iff (M : StarSet X ι) (S : Set X) (x y : X) :
    M.wordDistLeftSym S x y = 0 ↔ x = y := by
  rw [wordDistLeftSym, max_eq_iff]; simp only [M.wordDistLeft_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1.symm),
    fun h ↦ by subst h; exact Or.inl ⟨rfl, le_rfl⟩⟩
theorem wordDistLeftSym_triangle (M : StarSet X ι) (S : Set X) (x y z : X) :
    M.wordDistLeftSym S x z ≤ M.wordDistLeftSym S x y + M.wordDistLeftSym S y z := by
  rw [wordDistLeftSym]
  refine max_le ?_ ?_
  · exact (M.wordDistLeft_triangle S x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (M.wordDistLeft_triangle S z y x).trans
      ((add_comm _ _).le.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

end WordLength

/-! ### Section 6.3: Homomorphisms, endomorphisms, and symmetry of $*$-sets -/

section Symmetry

variable {X Y Z ι : Type*}

/-- A homomorphism between $*$-sets indexed by the same index type `ι`. -/
@[ext]
structure Hom (M : StarSet X ι) (N : StarSet Y ι) where
  /-- The underlying function on carriers. -/
  toFun : X → Y
  /-- Preservation of every binary operation. -/
  map_op' : ∀ i x y, toFun (M.op i x y) = N.op i (toFun x) (toFun y)

/-- Coercion from $*$-homomorphisms to functions. -/
instance (M : StarSet X ι) (N : StarSet Y ι) : CoeFun (M.Hom N) (fun _ ↦ X → Y) := ⟨Hom.toFun⟩

namespace Hom
@[simp, grind =] theorem map_op {M : StarSet X ι} {N : StarSet Y ι} (f : M.Hom N)
    (i : ι) (x y : X) : f (M.op i x y) = N.op i (f x) (f y) := f.map_op' i x y

/-- The identity $*$-homomorphism. -/
def id (M : StarSet X ι) : M.Hom M where
  toFun := _root_.id
  map_op' _ _ _ := rfl

/-- Composition of $*$-homomorphisms. -/
def comp {M : StarSet X ι} {N : StarSet Y ι} {P : StarSet Z ι}
    (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  toFun x := g (f x)
  map_op' i x y := by rw [f.map_op, g.map_op]
@[simp, grind =] theorem id_apply (M : StarSet X ι) (x : X) : (Hom.id M) x = x := rfl
@[simp, grind =] theorem comp_apply {M : StarSet X ι} {N : StarSet Y ι} {P : StarSet Z ι}
    (g : N.Hom P) (f : M.Hom N) (x : X) : (g.comp f) x = g (f x) := rfl

/-- The image of a $*$-subset under a $*$-homomorphism is a $*$-subset. -/
theorem isSubstar_image {M : StarSet X ι} {N : StarSet Y ι} (f : M.Hom N)
    {S : Set X} (hS : M.IsSubstar S) : N.IsSubstar (f '' S) := by
  rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨M.op i x y, hS i x hx y hy, f.map_op i x y⟩

/-- The preimage of a $*$-subset under a $*$-homomorphism is a $*$-subset. -/
theorem isSubstar_preimage {M : StarSet X ι} {N : StarSet Y ι} (f : M.Hom N)
    {T : Set Y} (hT : N.IsSubstar T) : M.IsSubstar (f ⁻¹' T) := fun i x hx y hy ↦ by
  change f (M.op i x y) ∈ T; rw [f.map_op]; exact hT i (f x) hx (f y) hy
theorem image_mul {M : StarSet X ι} {N : StarSet Y ι} (f : M.Hom N) (A B : Set X) :
    f '' (M.mul A B) = N.mul (f '' A) (f '' B) := by
  ext z
  constructor
  · rintro ⟨_, ⟨i, a, b, ha, hb, rfl⟩, rfl⟩
    exact ⟨i, f a, f b, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, (f.map_op i a b).symm⟩
  · rintro ⟨i, _, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨M.op i a b, ⟨i, a, b, ha, hb, rfl⟩, f.map_op i a b⟩
theorem map_eval {M : StarSet X ι} {N : StarSet Y ι} (f : M.Hom N) (t : StarExpr ι X) :
    f (t.eval M) = (t.map f).eval N := by
  induction t with | leaf _ => rfl | node _ _ _ ih₁ ih₂ => simp [f.map_op, ih₁, ih₂]
theorem image_pow {M : StarSet X ι} {N : StarSet Y ι} (f : M.Hom N) (S : Set X) (n : ℕ) :
    f '' (M.pow S n) = N.pow (f '' S) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      ext y
      simp only [M.pow_add_two, N.pow_add_two, Set.mem_image, Set.mem_iUnion, Finset.mem_Icc,
        exists_prop]
      constructor
      · rintro ⟨x, ⟨k, hk, hx⟩, rfl⟩
        refine ⟨k, hk, ?_⟩
        rw [← ih k (by omega), ← ih (n + 2 - k) (by omega), ← f.image_mul]
        exact ⟨x, hx, rfl⟩
      · rintro ⟨k, hk, hy⟩
        rw [← ih k (by omega), ← ih (n + 2 - k) (by omega), ← f.image_mul] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨k, hk, hx⟩, rfl⟩
theorem image_powInf {M : StarSet X ι} {N : StarSet Y ι} (f : M.Hom N) (S : Set X) :
    f '' (M.powInf S) = N.powInf (f '' S) := by
  ext y
  simp only [Set.mem_image, mem_powInf_iff]
  constructor
  · rintro ⟨x, ⟨n, hn, hxn⟩, rfl⟩
    exact ⟨n, hn, by rw [← f.image_pow]; exact ⟨x, hxn, rfl⟩⟩
  · rintro ⟨n, hn, hyn⟩
    rw [← f.image_pow] at hyn; rcases hyn with ⟨x, hxn, rfl⟩
    exact ⟨x, ⟨n, hn, hxn⟩, rfl⟩
theorem image_closure {M : StarSet X ι} {N : StarSet Y ι} (f : M.Hom N) (S : Set X) :
    f '' (M.closure S) = N.closure (f '' S) := by
  rw [M.closure_eq_powInf, N.closure_eq_powInf, f.image_powInf]

end Hom

/-- The type of $*$-endomorphisms of `M`. -/
abbrev End (M : StarSet X ι) := M.Hom M

/-- Monoid structure on `StarSet.End M` given by composition and the identity endomorphism. -/
instance instMonoidEnd (M : StarSet X ι) : Monoid (End M) where
  one := Hom.id M
  mul := Hom.comp
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
@[simp, grind =] theorem end_one_apply (M : StarSet X ι) (x : X) : (1 : End M) x = x := rfl
@[simp, grind =] theorem end_mul_apply (M : StarSet X ι) (f g : End M) (x : X) :
    (f * g) x = f (g x) := rfl

section ActionBasic

variable {R : Type*}

/-- The orbit set `S^A = { φ a x | x ∈ S, a ∈ A }`. -/
def actSet {M : StarSet X ι} (φ : R → End M) (S : Set X) (A : Set R) : Set X :=
  {y | ∃ x ∈ S, ∃ a ∈ A, φ a x = y}
theorem actSet_def {M : StarSet X ι} (φ : R → End M) (S : Set X) (A : Set R) :
    actSet φ S A = {y | ∃ x ∈ S, ∃ a ∈ A, φ a x = y} := rfl
@[simp, grind =] theorem mem_actSet_iff {M : StarSet X ι} (φ : R → End M) (S : Set X) (A : Set R)
    (y : X) : y ∈ actSet φ S A ↔ ∃ x ∈ S, ∃ a ∈ A, φ a x = y := Iff.rfl

/-- A subset `S ⊆ X` is `φ`-invariant if `φ a '' S ⊆ S` for every `a : R`. -/
def IsPhiInvariant {M : StarSet X ι} (φ : R → End M) (S : Set X) : Prop := ∀ a : R, φ a '' S ⊆ S
theorem isPhiInvariant_def {M : StarSet X ι} (φ : R → End M) (S : Set X) :
    IsPhiInvariant φ S ↔ ∀ a : R, φ a '' S ⊆ S := Iff.rfl
theorem isPhiInvariant_iff_actSet_subset {M : StarSet X ι} (φ : R → End M) (S : Set X) :
    IsPhiInvariant φ S ↔ actSet φ S Set.univ ⊆ S :=
  ⟨fun h _ ⟨x, hx, a, _, hy⟩ ↦ hy ▸ h a ⟨x, hx, rfl⟩,
   fun h a _ ⟨x, hx, hy⟩ ↦ hy ▸ h ⟨x, hx, a, Set.mem_univ a, rfl⟩⟩
theorem actSet_singleton {M : StarSet X ι} (φ : R → End M) (S : Set X) (a : R) :
    actSet φ S {a} = φ a '' S := by ext; simp
theorem actSet_union_left {M : StarSet X ι} (φ : R → End M) (S T : Set X) (A : Set R) :
    actSet φ (S ∪ T) A = actSet φ S A ∪ actSet φ T A := by
  ext y; simp only [mem_actSet_iff, Set.mem_union]
  constructor
  · rintro ⟨x, hx | hx, a, ha, rfl⟩
    · exact Or.inl ⟨x, hx, a, ha, rfl⟩
    · exact Or.inr ⟨x, hx, a, ha, rfl⟩
  · rintro (⟨x, hx, a, ha, rfl⟩ | ⟨x, hx, a, ha, rfl⟩)
    · exact ⟨x, Or.inl hx, a, ha, rfl⟩
    · exact ⟨x, Or.inr hx, a, ha, rfl⟩
theorem actSet_mono_left {M : StarSet X ι} (φ : R → End M) {S T : Set X} (h : S ⊆ T) (A : Set R) :
    actSet φ S A ⊆ actSet φ T A := fun _ ⟨x, hx, a, ha, hy⟩ ↦ ⟨x, h hx, a, ha, hy⟩
theorem act_op {M : StarSet X ι} (φ : R → End M) (a : R) (i : ι) (x y : X) :
    φ a (M.op i x y) = M.op i (φ a x) (φ a y) := (φ a).map_op i x y
theorem actSet_iUnion {α : Sort*} {M : StarSet X ι} (φ : R → End M) (Y : α → Set X) (a : R) :
    φ a '' (⋃ k, Y k) = ⋃ k, φ a '' Y k := Set.image_iUnion
theorem image_pow_subset_of_isPhiInvariant {M : StarSet X ι} {φ : R → End M} {S : Set X}
    (hS : IsPhiInvariant φ S) (a : R) (n : ℕ) : φ a '' M.pow S n ⊆ M.pow S n := by
  rw [(φ a).image_pow]; exact M.pow_mono (hS a) n
theorem image_powInf_subset_of_isPhiInvariant {M : StarSet X ι} {φ : R → End M} {S : Set X}
    (hS : IsPhiInvariant φ S) (a : R) : φ a '' M.powInf S ⊆ M.powInf S := by
  rw [(φ a).image_powInf]; exact M.powInf_mono (hS a)

/-- Word length is non-increasing along a `φ`-invariant reference set: `ν_S(φ a x) ≤ ν_S(x)`. -/
theorem wordLength_act_le {M : StarSet X ι} {φ : R → End M} {S : Set X}
    (hS : IsPhiInvariant φ S) (a : R) (x : X) : M.wordLength S (φ a x) ≤ M.wordLength S x := by
  rw [wordLength, wordLength]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun hxn ↦ ?_
  exact iInf_le_of_le n (iInf_le_of_le hn (iInf_le _
    (image_pow_subset_of_isPhiInvariant hS a n ⟨x, hxn, rfl⟩)))
theorem nuH_actSet_univ_le {M : StarSet X ι} {φ : R → End M} {S : Set X}
    (hS : IsPhiInvariant φ S) (T : Set X) : M.nuH S (actSet φ T Set.univ) ≤ M.nuH S T :=
  (M.nuH_le_iff S _ _).mpr fun _ ⟨x, hx, a, _, hy⟩ ↦
    hy ▸ (wordLength_act_le hS a x).trans (M.wordLength_le_nuH S T hx)

/-- For `φ`-invariant `S`, `ν_H(S, T ∪ T^R) = ν_H(S, T)`. -/
theorem nuH_union_actSet_univ {M : StarSet X ι} {φ : R → End M} {S : Set X}
    (hS : IsPhiInvariant φ S) (T : Set X) : M.nuH S (T ∪ actSet φ T Set.univ) = M.nuH S T := by
  rw [M.nuH_union_right]; exact max_eq_left (nuH_actSet_univ_le hS T)
theorem nuH_actSet_univ_le_union {M : StarSet X ι} {φ : R → End M} {S : Set X} (T : Set X) :
    M.nuH S (actSet φ T Set.univ) ≤ M.nuH S (T ∪ actSet φ T Set.univ) :=
  M.nuH_mono_right S Set.subset_union_right

/-- The family of `φ`-finitely generated generating sets:
`S = F^R` or `S = F ∪ F^R` for some finite nonempty `F ⊆ X`. -/
def phiFgSet (M : StarSet X ι) (φ : R → End M) : Set (Set X) :=
  {S | M.IsGenerating S ∧
    ∃ F : Set X, F.Finite ∧ F.Nonempty ∧
      (S = actSet φ F Set.univ ∨ S = F ∪ actSet φ F Set.univ)}
theorem mem_phiFgSet_iff (M : StarSet X ι) (φ : R → End M) (S : Set X) :
    S ∈ M.phiFgSet φ ↔ M.IsGenerating S ∧
      ∃ F : Set X, F.Finite ∧ F.Nonempty ∧
        (S = actSet φ F Set.univ ∨ S = F ∪ actSet φ F Set.univ) := Iff.rfl

/-- The repaired finite-difference family using `S = F ∪ F^R`: generating sets of the form
`F ∪ F^R` where `F` differs finitely from a base set `F₀`. -/
def phiFiniteRelUnionSet (M : StarSet X ι) (φ : R → End M) (F₀ : Set X) : Set (Set X) :=
  {S | M.IsGenerating S ∧
    ∃ F : Set X, F.Nonempty ∧ (F \ F₀).Finite ∧ (F₀ \ F).Finite ∧ S = F ∪ actSet φ F Set.univ}

/-- The unital-free finite-difference family allowing both `S = F^R` and `S = F ∪ F^R`. -/
def phiFiniteRelSet (M : StarSet X ι) (φ : R → End M) (F₀ : Set X) : Set (Set X) :=
  {S | M.IsGenerating S ∧
    ∃ F : Set X, F.Nonempty ∧ (F \ F₀).Finite ∧ (F₀ \ F).Finite ∧
      (S = actSet φ F Set.univ ∨ S = F ∪ actSet φ F Set.univ)}

end ActionBasic

section ActionMul

variable {R : Type*} [Mul R]

/-- A map `φ : R → End M` is an anti-homomorphism if `φ (a * b) = φ b * φ a`
(corresponding to the right action `(x^a)^b = x^{a * b}`). -/
def IsAntiHom {M : StarSet X ι} (φ : R → End M) : Prop := ∀ a b : R, φ (a * b) = φ b * φ a
theorem isAntiHom_def {M : StarSet X ι} (φ : R → End M) :
    IsAntiHom φ ↔ ∀ a b : R, φ (a * b) = φ b * φ a := Iff.rfl
@[simp, grind =] theorem isAntiHom_iff {M : StarSet X ι} (φ : R → End M) :
    IsAntiHom φ ↔ ∀ a b : R, φ (a * b) = φ b * φ a := Iff.rfl
theorem act_mul {M : StarSet X ι} {φ : R → End M} (hφ : IsAntiHom φ) (a b : R) (x : X) :
    φ b (φ a x) = φ (a * b) x := by rw [hφ a b, end_mul_apply]

/-- Iterated action: `(S^A)^B = S^{A * B}` where `A * B = {a * b | a ∈ A, b ∈ B}`. -/
theorem actSet_actSet {M : StarSet X ι} {φ : R → End M} (hφ : IsAntiHom φ)
    (S : Set X) (A B : Set R) :
    actSet φ (actSet φ S A) B = actSet φ S {c | ∃ a ∈ A, ∃ b ∈ B, a * b = c} := by
  ext z; simp only [mem_actSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨x, hx, a * b, ⟨a, ha, b, hb, rfl⟩, (act_mul hφ a b x).symm⟩
  · rintro ⟨x, hx, _, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨φ a x, ⟨x, hx, a, ha, rfl⟩, b, hb, act_mul hφ a b x⟩
theorem isPhiInvariant_actSet_univ {M : StarSet X ι} {φ : R → End M} (hφ : IsAntiHom φ)
    (S : Set X) : IsPhiInvariant φ (actSet φ S Set.univ) := by
  rw [isPhiInvariant_iff_actSet_subset, actSet_actSet hφ]
  rintro y ⟨x, hx, c, _, rfl⟩; exact ⟨x, hx, c, Set.mem_univ c, rfl⟩
theorem actSet_union_actSet_univ {M : StarSet X ι} {φ : R → End M} (hφ : IsAntiHom φ)
    (S : Set X) : actSet φ (S ∪ actSet φ S Set.univ) Set.univ = actSet φ S Set.univ := by
  rw [actSet_union_left]
  exact Set.union_eq_left.mpr ((isPhiInvariant_iff_actSet_subset φ _).mp
    (isPhiInvariant_actSet_univ hφ S))
theorem isPhiInvariant_union_actSet_univ {M : StarSet X ι} {φ : R → End M} (hφ : IsAntiHom φ)
    (S : Set X) : IsPhiInvariant φ (S ∪ actSet φ S Set.univ) := by
  rw [isPhiInvariant_iff_actSet_subset, actSet_union_actSet_univ hφ]; exact Set.subset_union_right
private theorem isPhiInvariant_of_eq_act_or_union {M : StarSet X ι} {φ : R → End M}
    (hφ : IsAntiHom φ) {S F : Set X}
    (hSF : S = actSet φ F Set.univ ∨ S = F ∪ actSet φ F Set.univ) : IsPhiInvariant φ S := by
  rcases hSF with rfl | rfl
  · exact isPhiInvariant_actSet_univ hφ F
  · exact isPhiInvariant_union_actSet_univ hφ F

/-- On the family of `φ`-finitely generated generating sets, the symmetrized metric `ρ̂` is
finite. -/
theorem rhoSym_lt_top_phiFg {M : StarSet X ι} {φ : R → End M} (hφ : IsAntiHom φ)
    {S T : Set X} (hS : S ∈ M.phiFgSet φ) (hT : T ∈ M.phiFgSet φ) : M.rhoSym S T < ⊤ := by
  have hdir : ∀ {A B : Set X}, A ∈ M.phiFgSet φ → B ∈ M.phiFgSet φ → M.nuH A B < ⊤ := by
    rintro A B ⟨hAgen, F, _, _, hAF⟩ ⟨_, G, hGfin, _, hBG⟩
    have hAinv := isPhiInvariant_of_eq_act_or_union hφ hAF
    have hle : M.nuH A B ≤ M.nuH A G := by
      rcases hBG with rfl | rfl
      · exact nuH_actSet_univ_le hAinv G
      · exact (nuH_union_actSet_univ hAinv G).le
    exact hle.trans_lt (M.nuH_lt_top_of_finite hAgen hGfin)
  exact (M.rhoSym_lt_top_iff S T).mpr ⟨hdir hS hT, hdir hT hS⟩

/-- Repaired finiteness theorem (form 1): on `phiFiniteRelUnionSet M φ F₀`, `ρ̂` is finite
unconditionally (no identity element in `R` required). -/
theorem rhoSym_lt_top_phiFiniteRel_union {M : StarSet X ι} {φ : R → End M} (hφ : IsAntiHom φ)
    {F₀ S T : Set X}
    (hS : S ∈ M.phiFiniteRelUnionSet φ F₀) (hT : T ∈ M.phiFiniteRelUnionSet φ F₀) :
    M.rhoSym S T < ⊤ := by
  classical
  have hdir : ∀ {A B : Set X}, A ∈ M.phiFiniteRelUnionSet φ F₀ →
      B ∈ M.phiFiniteRelUnionSet φ F₀ → M.nuH A B < ⊤ := by
    rintro A B ⟨hAgen, F, _, _, hF₀F, rfl⟩ ⟨_, G, _, hGF₀, _, rfl⟩
    have hdiff : (G \ (F ∪ actSet φ F Set.univ)).Finite :=
      (hGF₀.union hF₀F).subset fun x hx ↦
        if hx0 : x ∈ F₀ then Or.inr ⟨hx0, fun hxF ↦ hx.2 (Or.inl hxF)⟩ else Or.inl ⟨hx.1, hx0⟩
    rw [nuH_union_actSet_univ (isPhiInvariant_union_actSet_univ hφ F) G]
    exact M.nuH_lt_top_of_diff_finite hAgen hdiff
  exact (M.rhoSym_lt_top_iff S T).mpr ⟨hdir hS hT, hdir hT hS⟩

/-- Repaired finiteness theorem (form 2): when `∃ e : R, φ e = 1`, every `F` satisfies
`F ⊆ F^R`, so `phiFiniteRelSet M φ F₀` coincides with `phiFiniteRelUnionSet M φ F₀` and
has finite `ρ̂`. -/
theorem rhoSym_lt_top_phiFiniteRel_of_exists_id {M : StarSet X ι} {φ : R → End M}
    (hφ : IsAntiHom φ) (hid : ∃ e : R, φ e = 1) {F₀ S T : Set X}
    (hS : S ∈ M.phiFiniteRelSet φ F₀) (hT : T ∈ M.phiFiniteRelSet φ F₀) :
    M.rhoSym S T < ⊤ := by
  rcases hid with ⟨e, he⟩
  have hsub : ∀ F : Set X, F ⊆ actSet φ F Set.univ := fun F x hx ↦
    ⟨x, hx, e, Set.mem_univ e, by simp [he]⟩
  have hmem : ∀ {A : Set X}, A ∈ M.phiFiniteRelSet φ F₀ →
      A ∈ M.phiFiniteRelUnionSet φ F₀ := by
    rintro A ⟨hAgen, F, hFne, hFF₀, hF₀F, hAF | hAF⟩
    · exact ⟨hAgen, F, hFne, hFF₀, hF₀F, hAF.trans (Set.union_eq_right.mpr (hsub F)).symm⟩
    · exact ⟨hAgen, F, hFne, hFF₀, hF₀F, hAF⟩
  exact rhoSym_lt_top_phiFiniteRel_union hφ (hmem hS) (hmem hT)

end ActionMul

/-! ### Counterexample to the unital-free finite-difference family -/

section Counterexample

private noncomputable def shiftAddStarSet : StarSet (ℕ →₀ ℤ) Unit where op _ f g := f + g

private noncomputable def shiftEnd (k : Multiplicative ℕ+) : End shiftAddStarSet where
  toFun f :=
    f.comapDomain (· + ((Multiplicative.toAdd k : ℕ+) : ℕ)) (add_left_injective _).injOn
  map_op' _ f g := by ext n; simp [shiftAddStarSet, Finsupp.comapDomain_apply]
private theorem shiftEnd_isAntiHom : IsAntiHom shiftEnd := by
  intro a b; ext f n
  change f (n + ((Multiplicative.toAdd (a * b) : ℕ+) : ℕ)) =
    f ((n + ((Multiplicative.toAdd b : ℕ+) : ℕ)) + ((Multiplicative.toAdd a : ℕ+) : ℕ))
  rw [toAdd_mul, PNat.add_coe]; ac_rfl

private def shiftBaseSet : Set (ℕ →₀ ℤ) :=
  {f | (∃ k : ℤ, f = Finsupp.single 0 k) ∨
    (∃ n : ℕ, 1 ≤ n ∧ (f = Finsupp.single n 1 ∨ f = Finsupp.single n (-1)))}
private theorem shiftEnd_single_apply (k : Multiplicative ℕ+) (n : ℕ) (c : ℤ) (m : ℕ) :
    (shiftEnd k (Finsupp.single n c)) m =
      if n = m + ((Multiplicative.toAdd k : ℕ+) : ℕ) then c else 0 := by
  simp [shiftEnd, Finsupp.comapDomain_apply, Finsupp.single_apply]
private theorem shiftEnd_single_eq (k : Multiplicative ℕ+) {n : ℕ} (c : ℤ)
    (hlt : ((Multiplicative.toAdd k : ℕ+) : ℕ) ≤ n) :
    shiftEnd k (Finsupp.single n c) =
      Finsupp.single (n - ((Multiplicative.toAdd k : ℕ+) : ℕ)) c := by
  ext m
  rw [shiftEnd_single_apply, Finsupp.single_apply]
  have hiff : (n - ((Multiplicative.toAdd k : ℕ+) : ℕ) = m) ↔
      (n = m + ((Multiplicative.toAdd k : ℕ+) : ℕ)) := by omega
  by_cases hm : n = m + ((Multiplicative.toAdd k : ℕ+) : ℕ)
  · simp [hm]
  · simp [hm, mt hiff.mp hm]
private theorem shiftEnd_single_eq_zero (k : Multiplicative ℕ+) {n : ℕ} (c : ℤ)
    (hlt : n < ((Multiplicative.toAdd k : ℕ+) : ℕ)) : shiftEnd k (Finsupp.single n c) = 0 := by
  ext m; rw [shiftEnd_single_apply]
  have hne : n ≠ m + ((Multiplicative.toAdd k : ℕ+) : ℕ) := by omega
  simp [hne]
private theorem shift_orbit_eq :
    actSet shiftEnd shiftBaseSet Set.univ =
      {0} ∪ {f : ℕ →₀ ℤ | ∃ m : ℕ, f = Finsupp.single m 1 ∨ f = Finsupp.single m (-1)} := by
  ext f
  simp only [mem_actSet_iff, Set.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, k, rfl⟩
    rcases hg with ⟨c, rfl⟩ | ⟨n, _, rfl | rfl⟩
    · exact Or.inl (shiftEnd_single_eq_zero k c (PNat.pos _))
    · by_cases hle : ((Multiplicative.toAdd k : ℕ+) : ℕ) ≤ n
      · exact Or.inr ⟨n - ((Multiplicative.toAdd k : ℕ+) : ℕ),
          Or.inl (shiftEnd_single_eq k 1 hle)⟩
      · exact Or.inl (shiftEnd_single_eq_zero k 1 (by omega))
    · by_cases hle : ((Multiplicative.toAdd k : ℕ+) : ℕ) ≤ n
      · exact Or.inr ⟨n - ((Multiplicative.toAdd k : ℕ+) : ℕ),
          Or.inr (shiftEnd_single_eq k (-1) hle)⟩
      · exact Or.inl (shiftEnd_single_eq_zero k (-1) (by omega))
  · rintro (rfl | ⟨m, rfl | rfl⟩)
    · exact ⟨Finsupp.single 0 0, Or.inl ⟨0, rfl⟩, Multiplicative.ofAdd 1,
        shiftEnd_single_eq_zero _ 0 (PNat.pos _)⟩
    · exact ⟨Finsupp.single (m + 1) 1, Or.inr ⟨m + 1, Nat.succ_pos m, Or.inl rfl⟩,
        Multiplicative.ofAdd 1, shiftEnd_single_eq (Multiplicative.ofAdd 1) 1 (Nat.succ_pos m)⟩
    · exact ⟨Finsupp.single (m + 1) (-1), Or.inr ⟨m + 1, Nat.succ_pos m, Or.inr rfl⟩,
        Multiplicative.ofAdd 1, shiftEnd_single_eq (Multiplicative.ofAdd 1) (-1) (Nat.succ_pos m)⟩
private theorem shift_orbit_isGenerating :
    shiftAddStarSet.IsGenerating (actSet shiftEnd shiftBaseSet Set.univ) := by
  set S := actSet shiftEnd shiftBaseSet Set.univ with hSdef
  have hSmem : S = {0} ∪ {f : ℕ →₀ ℤ | ∃ m : ℕ,
      f = Finsupp.single m 1 ∨ f = Finsupp.single m (-1)} := hSdef ▸ shift_orbit_eq
  have hadd : ∀ a b, a ∈ shiftAddStarSet.powInf S → b ∈ shiftAddStarSet.powInf S →
      a + b ∈ shiftAddStarSet.powInf S :=
    fun a b ha hb ↦ shiftAddStarSet.isSubstar_powInf S () a ha b hb
  have hzero : (0 : ℕ →₀ ℤ) ∈ shiftAddStarSet.powInf S :=
    shiftAddStarSet.subset_powInf S (by rw [hSmem]; exact Or.inl rfl)
  have hsingle1 : ∀ m : ℕ, Finsupp.single m (1 : ℤ) ∈ shiftAddStarSet.powInf S := fun m ↦
    shiftAddStarSet.subset_powInf S (by rw [hSmem]; exact Or.inr ⟨m, Or.inl rfl⟩)
  have hsinglem1 : ∀ m : ℕ, Finsupp.single m (-1 : ℤ) ∈ shiftAddStarSet.powInf S := fun m ↦
    shiftAddStarSet.subset_powInf S (by rw [hSmem]; exact Or.inr ⟨m, Or.inr rfl⟩)
  have hsingleNat : ∀ (m k : ℕ), Finsupp.single m (k : ℤ) ∈ shiftAddStarSet.powInf S := by
    intro m k; induction k with
    | zero => simpa using hzero
    | succ k ih =>
      rw [show Finsupp.single m ((k + 1 : ℕ) : ℤ) =
        Finsupp.single m (k : ℤ) + Finsupp.single m 1 by rw [← Finsupp.single_add]; simp]
      exact hadd _ _ ih (hsingle1 m)
  have hsingleNeg : ∀ (m k : ℕ), Finsupp.single m (-(k : ℤ)) ∈ shiftAddStarSet.powInf S := by
    intro m k; induction k with
    | zero => simpa using hzero
    | succ k ih =>
      rw [show Finsupp.single m (-((k + 1 : ℕ) : ℤ)) =
        Finsupp.single m (-(k : ℤ)) + Finsupp.single m (-1) by
          rw [← Finsupp.single_add]; congr 1; push_cast; omega]
      exact hadd _ _ ih (hsinglem1 m)
  rw [isGenerating_iff]; ext f; simp only [Set.mem_univ, iff_true]
  induction f using Finsupp.induction_linear with
  | zero => exact hzero
  | add f g hf hg => exact hadd f g hf hg
  | single m c =>
    rcases Int.eq_nat_or_neg c with ⟨k, rfl | rfl⟩
    · exact hsingleNat m k
    · exact hsingleNeg m k
private theorem shift_orbit_coord_bound {n : ℕ} (hn : 1 ≤ n) {f : ℕ →₀ ℤ}
    (hf : f ∈ shiftAddStarSet.pow (actSet shiftEnd shiftBaseSet Set.univ) n) : |f 0| ≤ n := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [pow_one, shift_orbit_eq] at hf
      rcases hf with rfl | ⟨m, rfl | rfl⟩
      · simp
      · by_cases hm : m = 0 <;> simp [hm]
      · by_cases hm : m = 0 <;> simp [hm]
    | n + 2 =>
      rw [pow_add_two] at hf; simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop] at hf
      rcases hf with ⟨k, ⟨hk1, hk2⟩, u, a, b, ha, hb, rfl⟩
      have h1 : |a 0| ≤ (k : ℤ) := ih k (by omega) hk1 ha
      have h2 : |b 0| ≤ ((n + 2 - k : ℕ) : ℤ) := ih (n + 2 - k) (by omega) (by omega) hb
      have hsum : |(shiftAddStarSet.op u a b) 0| ≤ |a 0| + |b 0| := by
        simpa [shiftAddStarSet] using abs_add_le (a 0) (b 0)
      have hcast : ((k : ℤ) + ((n + 2 - k : ℕ) : ℤ)) = ((n + 2 : ℕ) : ℤ) := by omega
      linarith

/-- Counterexample showing that without restricting to `F ∪ F^R` (or assuming an element of `R`
acts as the identity), `phiFiniteRelSet M φ F₀` can contain generating sets `S, T` with
`ν_H(S, T) = ⊤` and `ρ̂(S, T) = ⊤`. -/
theorem exists_counterexample_phiFiniteRel :
    ∃ (X ι R : Type) (_ : Mul R) (M : StarSet X ι) (φ : R → End M) (F₀ S T : Set X),
      IsAntiHom φ ∧ S ∈ M.phiFiniteRelSet φ F₀ ∧ T ∈ M.phiFiniteRelSet φ F₀ ∧
      M.nuH S T = ⊤ ∧ M.rhoSym S T = ⊤ := by
  set S := actSet shiftEnd shiftBaseSet Set.univ
  set T := shiftBaseSet ∪ actSet shiftEnd shiftBaseSet Set.univ
  have hSgen : shiftAddStarSet.IsGenerating S := shift_orbit_isGenerating
  have hTgen : shiftAddStarSet.IsGenerating T := by
    rw [isGenerating_iff]
    exact Set.eq_univ_of_subset (shiftAddStarSet.powInf_mono Set.subset_union_right) hSgen
  have hFne : shiftBaseSet.Nonempty := ⟨Finsupp.single 0 0, Or.inl ⟨0, rfl⟩⟩
  have hSmem : S ∈ shiftAddStarSet.phiFiniteRelSet shiftEnd shiftBaseSet :=
    ⟨hSgen, shiftBaseSet, hFne, by simp, by simp, Or.inl rfl⟩
  have hTmem : T ∈ shiftAddStarSet.phiFiniteRelSet shiftEnd shiftBaseSet :=
    ⟨hTgen, shiftBaseSet, hFne, by simp, by simp, Or.inr rfl⟩
  have hnu : shiftAddStarSet.nuH S T = ⊤ := by
    refine top_le_iff.mp ?_
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt.ne
    let M₀ := max N 1
    let f : ℕ →₀ ℤ := Finsupp.single 0 ((M₀ + 1 : ℕ) : ℤ)
    have hfT : f ∈ T := Or.inl (Or.inl ⟨((M₀ + 1 : ℕ) : ℤ), rfl⟩)
    have hwf : shiftAddStarSet.wordLength S f ≤ (M₀ : ℕ) :=
      (shiftAddStarSet.wordLength_le_nuH S T hfT).trans
        (hN.le.trans (Nat.cast_le.mpr (le_max_left N 1)))
    rcases (shiftAddStarSet.mem_powLe_iff S M₀ f).mp
      ((shiftAddStarSet.wordLength_le_nat_iff S (le_max_right N 1) f).mp hwf) with
      ⟨k, hk1, hkM, hfk⟩
    have hbound : |f 0| ≤ (k : ℤ) := shift_orbit_coord_bound hk1 hfk
    have hf0 : |f 0| = ((M₀ + 1 : ℕ) : ℤ) := by
      rw [show f 0 = ((M₀ + 1 : ℕ) : ℤ) from Finsupp.single_eq_same]
      exact abs_of_nonneg (Int.natCast_nonneg _)
    rw [hf0] at hbound
    have hMle : M₀ + 1 ≤ k := by exact_mod_cast hbound
    omega
  have hrho : shiftAddStarSet.rhoSym S T = ⊤ := by rw [rhoSym_def, rho_def, hnu]; simp
  exact ⟨ℕ →₀ ℤ, Unit, Multiplicative ℕ+, inferInstance, shiftAddStarSet, shiftEnd,
    shiftBaseSet, S, T, shiftEnd_isAntiHom, hSmem, hTmem, hnu, hrho⟩

end Counterexample

end Symmetry

section MetricBridges

variable {X ι : Type*}

/-- On nonempty subsets `{S : Set X // S.Nonempty}`, `ν_H` is a nondegenerate multiplicative
asymmetric metric (`Metric.IsNondegenerateMulAsymMetric`). -/
theorem isNondegenerateMulAsymMetric_nuH (M : StarSet X ι) :
    Metric.IsNondegenerateMulAsymMetric
      (fun S T : {S : Set X // S.Nonempty} ↦ M.nuH S.1 T.1) where
  one_le S T := M.one_le_nuH S.1 T.2
  self S := M.nuH_self S.2
  triangle S T U := M.nuH_triangle S.1 T.1 U.1 T.2
  eq_of_one {S T} h1 h2 := Subtype.ext ((M.nuH_eq_one_and_symm_iff S.2 T.2).mp ⟨h1, h2⟩)

/-- On nonempty subsets `{S : Set X // S.Nonempty}`, `ρ` coincides with `Metric.asymLog ∘ ν_H`,
forms a nondegenerate additive asymmetric metric (`Metric.IsNondegenerateAsymMetric`), and its
symmetrization `ρ̂` is an extended metric (`Metric.IsExtMetric`). -/
theorem isNondegenerateAsymMetric_rho_and_isExtMetric_rhoSym (M : StarSet X ι) :
    (∀ S T : Set X, M.rho S T = Metric.asymLog (M.nuH S T)) ∧
      Metric.IsNondegenerateAsymMetric
        (fun S T : {S : Set X // S.Nonempty} ↦ M.rho S.1 T.1) ∧
      Metric.IsExtMetric
        (fun S T : {S : Set X // S.Nonempty} ↦ M.rhoSym S.1 T.1) := by
  have hrho : ∀ S T : Set X, M.rho S T = Metric.asymLog (M.nuH S T) := fun _ _ ↦ rfl
  have hnd : Metric.IsNondegenerateAsymMetric
      (fun S T : {S : Set X // S.Nonempty} ↦ M.rho S.1 T.1) :=
    M.isNondegenerateMulAsymMetric_nuH.asymLog
  have hext : Metric.IsExtMetric
      (fun S T : {S : Set X // S.Nonempty} ↦ M.rhoSym S.1 T.1) :=
    (Metric.isExtMetric_symmetrize_iff hnd.toIsAsymMetric).mpr hnd
  exact ⟨hrho, hnd, hext⟩

/-- Both word metrics `d_S` and `d_S'` on a `$*$-set` `X` are nondegenerate additive asymmetric
metrics (`Metric.IsNondegenerateAsymMetric`), and their symmetrizations `d̂_S` and `d̂_S'` are
extended metrics (`Metric.IsExtMetric`). -/
theorem isNondegenerateAsymMetric_wordDist_and_left (M : StarSet X ι) (S : Set X) :
    Metric.IsNondegenerateAsymMetric (M.wordDist S) ∧
      Metric.IsExtMetric (M.wordDistSym S) ∧
      Metric.IsNondegenerateAsymMetric (M.wordDistLeft S) ∧
      Metric.IsExtMetric (M.wordDistLeftSym S) := by
  have hd : Metric.IsNondegenerateAsymMetric (M.wordDist S) :=
    { self := M.wordDist_self S
      triangle := M.wordDist_triangle S
      eq_of_zero := fun {x y} h _ ↦ (M.wordDist_eq_zero_iff S x y).mp h }
  have hdL : Metric.IsNondegenerateAsymMetric (M.wordDistLeft S) :=
    { self := M.wordDistLeft_self S
      triangle := M.wordDistLeft_triangle S
      eq_of_zero := fun {x y} h _ ↦ (M.wordDistLeft_eq_zero_iff S x y).mp h }
  exact ⟨hd, (Metric.isExtMetric_symmetrize_iff hd.toIsAsymMetric).mpr hd,
    hdL, (Metric.isExtMetric_symmetrize_iff hdL.toIsAsymMetric).mpr hdL⟩

end MetricBridges

end StarSet

end Algebra

end Papers.arxiv_2504_04184
