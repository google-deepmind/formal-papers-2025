module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Cristhian Garay López,
   "Minimal solutions of tropical linear differential systems", arXiv:2503.23703v1,
   https://arxiv.org/abs/2503.23703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.AlgebraicGeometry.Tropical.Scheme
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Minimal

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Foundations of Tropical Linear Differential Equations and Systems

This module establishes the core algebraic and order-theoretic definitions for
Grigoriev and Garay López, *Minimal solutions of tropical linear differential systems*
(`arXiv:2503.23703v1`):

- $\mathbb{B}$-semimodules, $\mathbb{B}$-subsemimodules of $\mathcal{P}(\mathbb{Z}_{\ge 0})^n$,
  minimal nonzero elements $\mu(M)$, upward generation $\langle X \rangle^\uparrow$, and
  the $\mathbb{B}$-algebra structure on $\mathcal{P}(\mathbb{Z}_{\ge 0})$ under union and
  Minkowski sum.
- Tropical vanishing and weak vanishing over `WithTop α` and `MinTropical (WithTop ℤ)`.
- The differential shift operator $d(S) = \{s - 1 \mid s \in S,\, s \ge 1\}$, $t$-adic order
  $\mathrm{ord}(S)$, and valuations $\mathrm{val}_S(i) = \mathrm{ord}(d^i(S))$.
- Univariate and multivariate tropical linear differential equations (TLDEs), their solution sets
  $\mathrm{Sol}(P)$ and $\mathrm{Sol}(\Sigma)$, holonomicity, and the proof that
  $\mathrm{Sol}(\Sigma)$ is a $\mathbb{B}$-subsemimodule of $\mathcal{P}(\mathbb{Z}_{\ge 0})^n$.

## Main declarations

* `IsBSemimodule`, `SubBSemimodule`, `minNonzero`, `upperClosureIn`,
  `subBSemimodule_eq_upperClosure_minNonzero_of_finite_lower`: $\mathbb{B}$-semimodules and
  repaired order-theoretic generation.
* `TropVanishes`, `WeaklyVanishes`, `tropVanishes_iff_forall_inf_erase_eq`,
  `TropVanishes.weaklyVanishes_of_ne_top`: tropical vanishing and weak vanishing.
* `diffOp`, `setOrd`, `tropVal`, `TLDE1`, `TLDE`, `TLDESystem`, `tropEval1`, `tropEval`,
  `IsSol1`, `IsSol`, `IsSysSol`, `solSet1`, `solSet`, `sysSolSet`, `minSolSet1`, `minSolSet`,
  `sysMinSolSet`, `IsHolonomic`, `IsHolonomic1`, `solSetSubBSemimodule`,
  `sysSolSetSubBSemimodule`: TLDEs, systems, solutions, and $\mathbb{B}$-subsemimodule structure.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.23703v1`), Section 2, Section 3, and Section 4.

## Formalization Notes

- Proposition 2.4 (`main.tex:275-283`) is formalized in its sharp repaired form
  requiring every nonzero element of $M$ to lie above a finite nonzero element (satisfied by
  $\mathrm{Sol}(\Sigma)$ for every finite system $\Sigma$, giving Remark 2.9).
- Definition 3.12 (`main.tex:573`) uses the union $\bigcup_{j=0}^k V(A_j)$
  rather than the intersection $\bigcap_{j=0}^k V(A_j)$.
- Definition 4.3 (`main.tex:917-930`) is accompanied by `SysIsStronglyGeneric`
  extending the 2-equation non-coincidence condition (`main.tex:926-928`) to $r \ge 2$
  alternating paths (coinciding with `SysIsGeneric` when $n = 2$).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_23703

/-! ### $\mathbb{B}$-semimodules, $\mathbb{B}$-algebras, and minimal elements -/

section BSemimodule

/-- A $\mathbb{B}$-semimodule is an additive commutative monoid whose addition is idempotent. -/
class IsBSemimodule (M : Type*) [AddCommMonoid M] : Prop where
  /-- Idempotence of addition: $a + a = a$. -/
  add_idem : ∀ a : M, a + a = a

/-- The canonical max order on a $\mathbb{B}$-semimodule: $a \le b \iff a + b = b$. -/
@[expose]
def bMaxLE {M : Type*} [AddCommMonoid M] (a b : M) : Prop :=
  a + b = b

/-- The opposite (min) order on a $\mathbb{B}$-semimodule: $a \le b \iff a + b = a$. -/
@[expose]
def bMinLE {M : Type*} [AddCommMonoid M] (a b : M) : Prop :=
  a + b = a

/-- Definitional expansion of `bMaxLE`. -/
theorem bMaxLE_def {M : Type*} [AddCommMonoid M] (a b : M) :
    bMaxLE a b = (a + b = b) := rfl

/-- Definitional expansion of `bMinLE`. -/
theorem bMinLE_def {M : Type*} [AddCommMonoid M] (a b : M) :
    bMinLE a b = (a + b = a) := rfl

/-- `bMaxLE` is a partial order on any $\mathbb{B}$-semimodule, with `0` as bottom element. -/
theorem bMaxLE_partialOrder_props (M : Type*) [AddCommMonoid M] [IsBSemimodule M] :
    (∀ a : M, bMaxLE a a) ∧
    (∀ a b : M, bMaxLE a b → bMaxLE b a → a = b) ∧
    (∀ a b c : M, bMaxLE a b → bMaxLE b c → bMaxLE a c) ∧
    (∀ a : M, bMaxLE 0 a) := by
  refine ⟨fun a ↦ IsBSemimodule.add_idem a, ?_, ?_, fun a ↦ zero_add a⟩
  · intro a b hab hba
    calc a = b + a := hba.symm
      _ = a + b := add_comm b a
      _ = b := hab
  · intro a b c hab hbc
    change a + c = c
    calc a + c = a + (b + c) := by rw [hbc]
      _ = (a + b) + c := (add_assoc a b c).symm
      _ = b + c := by rw [hab]
      _ = c := hbc

/-- An additive monoid homomorphism between $\mathbb{B}$-semimodules preserves `bMaxLE`
and reverses `bMaxLE` to `bMinLE` (equivalently preserves `bMinLE`). -/
theorem map_bMaxLE_of_addMonoidHom {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    (f : M₁ →+ M₂) {a b : M₁} (hab : bMaxLE a b) : bMaxLE (f a) (f b) := by
  change f a + f b = f b
  rw [← map_add, hab]

/-- An additive monoid homomorphism maps `bMaxLE` to reversed `bMinLE`. -/
theorem map_bMinLE_of_bMaxLE {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    (f : M₁ →+ M₂) {a b : M₁} (hab : bMaxLE a b) : bMinLE (f b) (f a) := by
  change f b + f a = f b
  rw [add_comm, ← map_add, hab]

/-- Every `IdempotentSemiring` (such as `MinTropical (WithTop ℝ)`) is a $\mathbb{B}$-semimodule. -/
theorem isBSemimodule_of_idempotentSemiring (O : Type*) [IdempotentSemiring O] :
    IsBSemimodule O :=
  ⟨IdempotentSemiring.add_self⟩

/-- The min-tropical semiring `MinTropical (WithTop ℤ)` is a $\mathbb{B}$-semimodule. -/
instance instIsBSemimoduleMinTropicalWithTopInt : IsBSemimodule (MinTropical (WithTop ℤ)) :=
  isBSemimodule_of_idempotentSemiring (MinTropical (WithTop ℤ))

/-- Minkowski sum multiplication on $\mathcal{P}(\mathbb{Z}_{\ge 0})$:
$S \cdot T = \{i + j \mid i \in S,\, j \in T\}$. -/
@[expose]
def setMinkowskiMul (S T : Set ℕ) : Set ℕ :=
  {m : ℕ | ∃ i ∈ S, ∃ j ∈ T, m = i + j}

/-- Membership characterization of `setMinkowskiMul`. -/
@[simp, grind =]
theorem mem_setMinkowskiMul {S T : Set ℕ} {m : ℕ} :
    m ∈ setMinkowskiMul S T ↔ ∃ i ∈ S, ∃ j ∈ T, m = i + j :=
  Iff.rfl

/-- `{0}` is the identity for `setMinkowskiMul`, which is associative, commutative,
and distributes over union (making $\mathcal{P}(\mathbb{Z}_{\ge 0})$ a $\mathbb{B}$-algebra). -/
theorem setMinkowskiMul_bAlgebra_laws (S T U : Set ℕ) :
    setMinkowskiMul S {0} = S ∧
    setMinkowskiMul {0} S = S ∧
    setMinkowskiMul S ∅ = ∅ ∧
    setMinkowskiMul S T = setMinkowskiMul T S ∧
    setMinkowskiMul (setMinkowskiMul S T) U = setMinkowskiMul S (setMinkowskiMul T U) ∧
    setMinkowskiMul S (T ∪ U) = setMinkowskiMul S T ∪ setMinkowskiMul S U := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext m; simp
  · ext m; simp
  · ext m; simp
  · ext m
    simp only [mem_setMinkowskiMul]
    exact ⟨fun ⟨i, hi, j, hj, h⟩ ↦ ⟨j, hj, i, hi, by omega⟩,
      fun ⟨j, hj, i, hi, h⟩ ↦ ⟨i, hi, j, hj, by omega⟩⟩
  · ext m
    simp only [mem_setMinkowskiMul]
    constructor
    · rintro ⟨a, ⟨i, hi, j, hj, rfl⟩, k, hk, rfl⟩
      exact ⟨i, hi, j + k, ⟨j, hj, k, hk, rfl⟩, by omega⟩
    · rintro ⟨i, hi, b, ⟨j, hj, k, hk, rfl⟩, rfl⟩
      exact ⟨i + j, ⟨i, hi, j, hj, rfl⟩, k, hk, by omega⟩
  · ext m
    simp only [mem_setMinkowskiMul, Set.mem_union]
    constructor
    · rintro ⟨i, hi, j, hj | hj, rfl⟩
      · exact Or.inl ⟨i, hi, j, hj, rfl⟩
      · exact Or.inr ⟨i, hi, j, hj, rfl⟩
    · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
      · exact ⟨i, hi, j, Or.inl hj, rfl⟩
      · exact ⟨i, hi, j, Or.inr hj, rfl⟩

/-- A $\mathbb{B}$-subsemimodule of $\mathcal{P}(\mathbb{Z}_{\ge 0})^n$: a family of tuples of
subsets of $\mathbb{N}$ containing $(\emptyset, \dots, \emptyset)$ and closed under pointwise
union. -/
@[ext]
structure SubBSemimodule (n : ℕ) where
  /-- Underlying set of tuples in $\mathcal{P}(\mathbb{N})^n$. -/
  carrier : Set (Fin n → Set ℕ)
  /-- Closure under the identity element $(\emptyset, \dots, \emptyset)$. -/
  bot_mem' : (⊥ : Fin n → Set ℕ) ∈ carrier
  /-- Closure under pointwise union. -/
  sup_mem' : ∀ {S T : Fin n → Set ℕ}, S ∈ carrier → T ∈ carrier → S ⊔ T ∈ carrier

/-- `SetLike` instance for `SubBSemimodule n`. -/
instance instSetLikeSubBSemimodule (n : ℕ) : SetLike (SubBSemimodule n) (Fin n → Set ℕ) where
  coe := SubBSemimodule.carrier
  coe_injective M₁ M₂ h := by cases M₁; cases M₂; congr

/-- Membership in a `SubBSemimodule` coincides with membership in its carrier. -/
@[simp]
theorem SubBSemimodule.mem_carrier {n : ℕ} {M : SubBSemimodule n} {S : Fin n → Set ℕ} :
    S ∈ M.carrier ↔ S ∈ M :=
  Iff.rfl

/-- Every `SubBSemimodule` contains `⊥`. -/
@[simp]
theorem SubBSemimodule.bot_mem {n : ℕ} (M : SubBSemimodule n) : (⊥ : Fin n → Set ℕ) ∈ M :=
  M.bot_mem'

/-- Every `SubBSemimodule` is closed under `⊔`. -/
theorem SubBSemimodule.sup_mem {n : ℕ} (M : SubBSemimodule n) {S T : Fin n → Set ℕ}
    (hS : S ∈ M) (hT : T ∈ M) : S ⊔ T ∈ M :=
  M.sup_mem' hS hT

/-- Intersection of any indexed family of $\mathbb{B}$-subsemimodules is a
$\mathbb{B}$-subsemimodule. -/
@[expose]
def SubBSemimodule.iInter {ι : Type*} {n : ℕ} (M : ι → SubBSemimodule n) : SubBSemimodule n where
  carrier := ⋂ i, (M i : Set (Fin n → Set ℕ))
  bot_mem' := Set.mem_iInter.mpr fun i ↦ (M i).bot_mem
  sup_mem' hS hT := Set.mem_iInter.mpr fun i ↦
    (M i).sup_mem (Set.mem_iInter.mp hS i) (Set.mem_iInter.mp hT i)

/-- Membership in `SubBSemimodule.iInter`. -/
@[simp, grind =]
theorem SubBSemimodule.mem_iInter {ι : Type*} {n : ℕ} {M : ι → SubBSemimodule n}
    {S : Fin n → Set ℕ} : S ∈ SubBSemimodule.iInter M ↔ ∀ i, S ∈ M i :=
  Set.mem_iInter

/-- The set $\mu(M)$ of minimal nonzero elements of $M \subseteq \mathcal{P}(\mathbb{N})^n$
with respect to coordinatewise inclusion. -/
@[expose]
def minNonzero {n : ℕ} (M : Set (Fin n → Set ℕ)) : Set (Fin n → Set ℕ) :=
  {S | Minimal (fun X ↦ X ∈ M ∧ X ≠ ⊥) S}

/-- Characterization of membership in `minNonzero M`. -/
@[simp, grind =]
theorem mem_minNonzero_iff {n : ℕ} {M : Set (Fin n → Set ℕ)} {S : Fin n → Set ℕ} :
    S ∈ minNonzero M ↔ (S ∈ M ∧ S ≠ ⊥) ∧ ∀ T ∈ M, T ≠ ⊥ → T ≤ S → S ≤ T := by
  simp [minNonzero, Minimal]

/-- The upward-generated set $\langle X \rangle^\uparrow = \{S \in M \mid \exists T \in X,\,
T \le S\}$ inside $M$. -/
@[expose]
def upperClosureIn {n : ℕ} (M X : Set (Fin n → Set ℕ)) : Set (Fin n → Set ℕ) :=
  {S ∈ M | ∃ T ∈ X, T ≤ S}

/-- Characterization of membership in `upperClosureIn M X`. -/
@[simp, grind =]
theorem mem_upperClosureIn_iff {n : ℕ} {M X : Set (Fin n → Set ℕ)} {S : Fin n → Set ℕ} :
    S ∈ upperClosureIn M X ↔ S ∈ M ∧ ∃ T ∈ X, T ≤ S :=
  Iff.rfl

/-- For a tuple $T \in \mathcal{P}(\mathbb{N})^n$ whose coordinates are all finite, any property
$P$ holding for $T$ has a minimal witness $S \le T$. -/
theorem exists_minimal_le_of_finite {n : ℕ} {P : (Fin n → Set ℕ) → Prop} {T : Fin n → Set ℕ}
    (hT : P T) (hfin : ∀ j, (T j).Finite) :
    ∃ S, S ≤ T ∧ Minimal P S := by
  classical
  have hcard : ∀ (N : ℕ) (U : Fin n → Set ℕ) (hUfin : ∀ j, (U j).Finite),
      (∑ j : Fin n, (hUfin j).toFinset.card) = N → P U → ∃ S, S ≤ U ∧ Minimal P S := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro U hUfin hsum hPU
      by_cases hmin : Minimal P U
      · exact ⟨U, le_rfl, hmin⟩
      · have hnot : ¬ ∀ V, P V → V ≤ U → U ≤ V := fun h ↦ hmin ⟨hPU, fun V hPV hVU ↦ h V hPV hVU⟩
        push Not at hnot
        obtain ⟨V, hPV, hVU, hnotUV⟩ := hnot
        have hVfin : ∀ j, (V j).Finite := fun j ↦ (hUfin j).subset (hVU j)
        have hsub : ∀ j, (hVfin j).toFinset ⊆ (hUfin j).toFinset := by
          intro j x hx
          rw [Set.Finite.mem_toFinset] at hx ⊢
          exact hVU j hx
        have hlt_j : ∃ j, (hVfin j).toFinset.card < (hUfin j).toFinset.card := by
          have hne_j : ∃ j, ¬ U j ⊆ V j := by
            by_contra hall
            push Not at hall
            exact hnotUV hall
          obtain ⟨j, hj⟩ := hne_j
          refine ⟨j, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub j, fun heq ↦ ?_⟩)⟩
          apply hj
          intro x hx
          have hx' : x ∈ (hUfin j).toFinset := (Set.Finite.mem_toFinset _).mpr hx
          rw [← heq, Set.Finite.mem_toFinset] at hx'
          exact hx'
        obtain ⟨j₀, hj₀⟩ := hlt_j
        have hsum_lt : ∑ j : Fin n, (hVfin j).toFinset.card < N := by
          rw [← hsum]
          exact Finset.sum_lt_sum (fun j _ ↦ Finset.card_le_card (hsub j))
            ⟨j₀, Finset.mem_univ j₀, hj₀⟩
        obtain ⟨S, hSV, hSmin⟩ := ih _ hsum_lt V hVfin rfl hPV
        exact ⟨S, le_trans hSV hVU, hSmin⟩
  exact hcard _ T hfin rfl hT

/-- Repaired Proposition 2.4: if every nonzero element of a $\mathbb{B}$-subsemimodule
$M \subseteq \mathcal{P}(\mathbb{Z}_{\ge 0})^n$ lies above a finite nonzero element of $M$, then
$M = \langle \mu(M) \rangle^\uparrow \cup \{(\emptyset, \dots, \emptyset)\}$. -/
theorem subBSemimodule_eq_upperClosure_minNonzero_of_finite_lower {n : ℕ} (M : SubBSemimodule n)
    (hfin : ∀ S ∈ M, S ≠ ⊥ → ∃ T ∈ M, T ≠ ⊥ ∧ T ≤ S ∧ ∀ j, (T j).Finite) :
    (M : Set (Fin n → Set ℕ)) = upperClosureIn M (minNonzero M) ∪ {⊥} := by
  ext S
  simp only [SetLike.mem_coe, Set.mem_union, mem_upperClosureIn_iff, Set.mem_singleton_iff]
  constructor
  · intro hS
    by_cases hbot : S = ⊥
    · exact Or.inr hbot
    · left
      refine ⟨hS, ?_⟩
      obtain ⟨T, hTM, hTne, hTS, hTfin⟩ := hfin S hS hbot
      obtain ⟨U, hUT, hUmin⟩ :=
        exists_minimal_le_of_finite (P := fun X ↦ X ∈ M ∧ X ≠ ⊥) ⟨hTM, hTne⟩ hTfin
      exact ⟨U, hUmin, le_trans hUT hTS⟩
  · rintro (⟨hS, -⟩ | rfl)
    · exact hS
    · exact M.bot_mem

end BSemimodule

/-! ### Tropical vanishing and weak vanishing -/

section TropicalVanishing

variable {ι α : Type*} [LinearOrder α]

/-- Tropical vanishing of a finite tropical sum $\bigoplus_{i \in s} f(i)$ in $\mathrm{WithTop}\,
\alpha$: either the infimum is $\top$, or the infimum is attained at two distinct indices in `s`. -/
@[expose]
def TropVanishes (s : Finset ι) (f : ι → WithTop α) : Prop :=
  s.inf f = ⊤ ∨ ∃ i₁ ∈ s, ∃ i₂ ∈ s, i₁ ≠ i₂ ∧ f i₁ = s.inf f ∧ f i₂ = s.inf f

/-- Weak tropical vanishing (Definition 2.6): two distinct indices in `s`
attain the same finite value. -/
@[expose]
def WeaklyVanishes (s : Finset ι) (f : ι → WithTop α) : Prop :=
  ∃ i₁ ∈ s, ∃ i₂ ∈ s, i₁ ≠ i₂ ∧ f i₁ ≠ ⊤ ∧ f i₁ = f i₂

/-- Definitional expansion of `TropVanishes`. -/
theorem tropVanishes_def (s : Finset ι) (f : ι → WithTop α) :
    TropVanishes s f =
      (s.inf f = ⊤ ∨ ∃ i₁ ∈ s, ∃ i₂ ∈ s, i₁ ≠ i₂ ∧ f i₁ = s.inf f ∧ f i₂ = s.inf f) :=
  rfl

omit [LinearOrder α] in
/-- Definitional expansion of `WeaklyVanishes`. -/
theorem weaklyVanishes_def (s : Finset ι) (f : ι → WithTop α) :
    WeaklyVanishes s f = (∃ i₁ ∈ s, ∃ i₂ ∈ s, i₁ ≠ i₂ ∧ f i₁ ≠ ⊤ ∧ f i₁ = f i₂) :=
  rfl

/-- Characterization of `TropVanishes` via `Finset.forall_inf_erase_eq_iff_inf_eq_top` from
`PaperLib.AlgebraicGeometry.Tropical.Scheme`. -/
theorem tropVanishes_iff_forall_inf_erase_eq [DecidableEq ι] (s : Finset ι) (f : ι → WithTop α) :
    TropVanishes s f ↔ ∀ j ∈ s, (s.erase j).inf f = s.inf f :=
  (Finset.forall_inf_erase_eq_iff_inf_eq_top s f).symm

/-- Elementary characterization of `TropVanishes` without `s.inf` on the right-hand side. -/
theorem tropVanishes_iff {s : Finset ι} {f : ι → WithTop α} :
    TropVanishes s f ↔
      (∀ i ∈ s, f i = ⊤) ∨
        ∃ i₁ ∈ s, ∃ i₂ ∈ s, i₁ ≠ i₂ ∧ f i₁ = f i₂ ∧ ∀ i ∈ s, f i₁ ≤ f i := by
  classical
  rw [tropVanishes_iff_forall_inf_erase_eq, Finset.forall_inf_erase_eq_iff]
  constructor
  · rintro (h | ⟨i₁, hi₁, i₂, hi₂, hne, h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨i₁, hi₁, i₂, hi₂, hne, h1.trans h2.symm, fun i hi ↦ ?_⟩
      rw [h1]
      exact Finset.inf_le hi
  · rintro (h | ⟨i₁, hi₁, i₂, hi₂, hne, heq, hle⟩)
    · exact Or.inl h
    · have hinf : s.inf f = f i₁ :=
        le_antisymm (Finset.inf_le hi₁) (Finset.le_inf hle)
      exact Or.inr ⟨i₁, hi₁, i₂, hi₂, hne, hinf.symm, heq.symm.trans hinf.symm⟩

/-- Remark 2.7 (forward implication): a finite tropical sum that vanishes
tropically with finite value also vanishes weakly. -/
theorem TropVanishes.weaklyVanishes_of_ne_top {s : Finset ι} {f : ι → WithTop α}
    (hv : TropVanishes s f) (hne : s.inf f ≠ ⊤) : WeaklyVanishes s f := by
  rcases hv with htop | ⟨i₁, hi₁, i₂, hi₂, h12, h1, h2⟩
  · exact (hne htop).elim
  · exact ⟨i₁, hi₁, i₂, hi₂, h12, h1.symm ▸ hne, h1.trans h2.symm⟩

omit [LinearOrder α] in
/-- A tropical sum fails to vanish weakly if and only if its finite summands are pairwise
distinct. -/
theorem not_weaklyVanishes_iff_injOn {s : Finset ι} {f : ι → WithTop α} :
    ¬ WeaklyVanishes s f ↔ Set.InjOn f {i ∈ (s : Set ι) | f i ≠ ⊤} := by
  simp only [WeaklyVanishes, Set.InjOn, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · intro h i₁ ⟨hi₁, hf₁⟩ i₂ ⟨hi₂, _⟩ heq
    by_contra hne
    exact h ⟨i₁, hi₁, i₂, hi₂, hne, hf₁, heq⟩
  · rintro h ⟨i₁, hi₁, i₂, hi₂, hne, hf₁, heq⟩
    have hf₂ : f i₂ ≠ ⊤ := heq ▸ hf₁
    exact hne (h ⟨hi₁, hf₁⟩ ⟨hi₂, hf₂⟩ heq)

end TropicalVanishing

/-! ### Differential operator, order, and valuation on $\mathcal{P}(\mathbb{Z}_{\ge 0})$ -/

section DiffAndVal

/-- The differential shift operator $d : \mathcal{P}(\mathbb{N}) \to \mathcal{P}(\mathbb{N})$
given by $d(S) = \{m \in \mathbb{N} \mid m + 1 \in S\}$. -/
@[expose]
def diffOp (S : Set ℕ) : Set ℕ :=
  {m : ℕ | m + 1 ∈ S}

/-- Membership in `diffOp S`. -/
@[simp, grind =]
theorem mem_diffOp {S : Set ℕ} {m : ℕ} : m ∈ diffOp S ↔ m + 1 ∈ S :=
  Iff.rfl

/-- Iterated differential shift: $m \in d^i(S) \iff m + i \in S$. -/
@[simp, grind =]
theorem mem_diffOp_iterate (i : ℕ) (S : Set ℕ) (m : ℕ) :
    m ∈ diffOp^[i] S ↔ m + i ∈ S := by
  induction i generalizing m with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', mem_diffOp, ih,
      show m + 1 + i = m + (i + 1) by omega]

/-- `diffOp^[i]` preserves `∅`. -/
@[simp]
theorem diffOp_iterate_empty (i : ℕ) : diffOp^[i] (∅ : Set ℕ) = ∅ := by
  ext m; simp

/-- `diffOp^[i]` preserves unions. -/
@[simp]
theorem diffOp_iterate_union (i : ℕ) (S T : Set ℕ) :
    diffOp^[i] (S ∪ T) = diffOp^[i] S ∪ diffOp^[i] T := by
  ext m; simp

/-- The $t$-adic order $\mathrm{ord} : \mathcal{P}(\mathbb{Z}_{\ge 0}) \to \mathrm{WithTop}\,
\mathbb{Z}$, mapping $\emptyset \mapsto \top$ and nonempty $S \mapsto \min S$. -/
@[expose]
noncomputable def setOrd (S : Set ℕ) : WithTop ℤ :=
  let _ := Classical.dec S.Nonempty
  let _ := Classical.decPred (· ∈ S)
  if h : S.Nonempty then ((Nat.find h : ℕ) : ℤ) else ⊤

/-- `setOrd ∅ = ⊤`. -/
@[simp, grind =]
theorem setOrd_empty : setOrd ∅ = ⊤ := by
  classical
  simp [setOrd]

/-- `setOrd S = ⊤ ↔ S = ∅`. -/
@[simp, grind =]
theorem setOrd_eq_top_iff {S : Set ℕ} : setOrd S = ⊤ ↔ S = ∅ := by
  classical
  simp only [setOrd]
  split_ifs with h
  · constructor
    · intro htop; exact absurd htop (WithTop.coe_ne_top)
    · intro hempty; exact absurd hempty h.ne_empty
  · exact ⟨fun _ ↦ Set.not_nonempty_iff_eq_empty.mp h, fun _ ↦ rfl⟩

/-- `setOrd S` on a nonempty set `S` equals `Nat.find h` coerced to `WithTop ℤ`. -/
theorem setOrd_of_nonempty {S : Set ℕ} (h : S.Nonempty) :
    setOrd S = (((@Nat.find (· ∈ S) (Classical.decPred _) h : ℕ) : ℤ) : WithTop ℤ) := by
  classical
  simp only [setOrd]
  split_ifs
  congr 2

/-- `setOrd` attains a member of `S` whenever `S` is nonempty. -/
theorem exists_mem_setOrd_eq {S : Set ℕ} (h : S.Nonempty) :
    ∃ s ∈ S, setOrd S = ((s : ℤ) : WithTop ℤ) ∧ ∀ t ∈ S, s ≤ t := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, setOrd_of_nonempty h, fun t ht ↦ Nat.find_min' h ht⟩

/-- `setOrd S ≤ s` for every `s ∈ S`. -/
theorem setOrd_le_of_mem {S : Set ℕ} {s : ℕ} (hs : s ∈ S) :
    setOrd S ≤ ((s : ℤ) : WithTop ℤ) := by
  obtain ⟨m, _, hm, hle⟩ := exists_mem_setOrd_eq ⟨s, hs⟩
  rw [hm]
  exact WithTop.coe_le_coe.mpr (Int.ofNat_le.mpr (hle s hs))

/-- Characterization of `z ≤ setOrd S`. -/
theorem le_setOrd_iff {S : Set ℕ} {z : WithTop ℤ} :
    z ≤ setOrd S ↔ ∀ s ∈ S, z ≤ ((s : ℤ) : WithTop ℤ) := by
  constructor
  · intro hz s hs
    exact le_trans hz (setOrd_le_of_mem hs)
  · intro hall
    by_cases h : S.Nonempty
    · obtain ⟨m, hmS, hm, _⟩ := exists_mem_setOrd_eq h
      rw [hm]
      exact hall m hmS
    · rw [Set.not_nonempty_iff_eq_empty.mp h, setOrd_empty]
      exact le_top

/-- `setOrd` is antitone with respect to inclusion. -/
theorem setOrd_anti {S T : Set ℕ} (h : S ⊆ T) : setOrd T ≤ setOrd S :=
  le_setOrd_iff.mpr fun _ hs ↦ setOrd_le_of_mem (h hs)

/-- `setOrd` on a singleton `{p}` equals `p`. -/
@[simp, grind =]
theorem setOrd_singleton (p : ℕ) : setOrd {p} = ((p : ℤ) : WithTop ℤ) := by
  apply le_antisymm
  · exact setOrd_le_of_mem rfl
  · exact le_setOrd_iff.mpr fun _ hs ↦ by simp only [Set.mem_singleton_iff] at hs; rw [hs]

/-- `setOrd (S ∪ T) = min (setOrd S) (setOrd T)` (`ord` is a $\mathbb{B}$-semimodule morphism). -/
@[simp, grind =]
theorem setOrd_union (S T : Set ℕ) : setOrd (S ∪ T) = min (setOrd S) (setOrd T) := by
  apply le_antisymm
  · exact le_min (setOrd_anti Set.subset_union_left) (setOrd_anti Set.subset_union_right)
  · refine le_setOrd_iff.mpr fun s hs ↦ ?_
    rcases hs with hs | hs
    · exact le_trans (min_le_left _ _) (setOrd_le_of_mem hs)
    · exact le_trans (min_le_right _ _) (setOrd_le_of_mem hs)

/-- `setOrd` of an insertion `{p} ∪ S`. -/
theorem setOrd_insert (p : ℕ) (S : Set ℕ) :
    setOrd (insert p S) = min ((p : ℤ) : WithTop ℤ) (setOrd S) := by
  rw [← Set.singleton_union, setOrd_union, setOrd_singleton]

/-- The valuation $\mathrm{val}_S(i) = \mathrm{ord}(d^i(S)) = \min \{s - i \mid i \le s \in S\}$
in $\mathrm{WithTop}\, \mathbb{Z}$. -/
@[expose]
noncomputable def tropVal (S : Set ℕ) (i : ℕ) : WithTop ℤ :=
  setOrd (diffOp^[i] S)

/-- Definitional expansion of `tropVal`. -/
theorem tropVal_def (S : Set ℕ) (i : ℕ) : tropVal S i = setOrd (diffOp^[i] S) := rfl

/-- `tropVal ∅ i = ⊤`. -/
@[simp, grind =]
theorem tropVal_empty (i : ℕ) : tropVal ∅ i = ⊤ := by
  simp [tropVal]

/-- `tropVal S 0 = setOrd S`. -/
@[simp, grind =]
theorem tropVal_zero (S : Set ℕ) : tropVal S 0 = setOrd S := by
  simp [tropVal]

/-- `tropVal (S ∪ T) i = min (tropVal S i) (tropVal T i)`. -/
@[simp, grind =]
theorem tropVal_union (S T : Set ℕ) (i : ℕ) :
    tropVal (S ∪ T) i = min (tropVal S i) (tropVal T i) := by
  simp [tropVal]

/-- `tropVal` is antitone in `S`. -/
theorem tropVal_anti {S T : Set ℕ} (h : S ⊆ T) (i : ℕ) : tropVal T i ≤ tropVal S i :=
  setOrd_anti fun m hm ↦ by
    rw [mem_diffOp_iterate] at hm ⊢
    exact h hm

/-- `tropVal {p} i = p - i` if `i ≤ p`, and `⊤` otherwise. -/
theorem tropVal_singleton (p i : ℕ) :
    tropVal {p} i = if i ≤ p then (((p : ℤ) - i : ℤ) : WithTop ℤ) else ⊤ := by
  split_ifs with h
  · have heq : diffOp^[i] ({p} : Set ℕ) = {p - i} := by
      ext m
      simp only [mem_diffOp_iterate, Set.mem_singleton_iff]
      omega
    rw [tropVal, heq, setOrd_singleton]
    congr 1
    omega
  · have heq : diffOp^[i] ({p} : Set ℕ) = ∅ := by
      ext m
      simp only [mem_diffOp_iterate, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [tropVal, heq, setOrd_empty]

/-- `tropVal {p} i = (p - i : ℤ)` when `i ≤ p`. -/
@[simp, grind =]
theorem tropVal_singleton_of_le {p i : ℕ} (h : i ≤ p) :
    tropVal {p} i = (((p : ℤ) - i : ℤ) : WithTop ℤ) := by
  rw [tropVal_singleton, ite_eq_left_iff]
  intro hnot; exact (hnot h).elim

/-- `tropVal {p} i = ⊤` when `p < i`. -/
@[simp, grind =]
theorem tropVal_singleton_of_lt {p i : ℕ} (h : p < i) :
    tropVal {p} i = ⊤ := by
  rw [tropVal_singleton, ite_eq_right_iff]
  intro hle; omega

/-- `tropVal S i ≤ (s - i : ℤ)` whenever `s ∈ S` and `i ≤ s`. -/
theorem tropVal_le_of_mem {S : Set ℕ} {s i : ℕ} (hs : s ∈ S) (his : i ≤ s) :
    tropVal S i ≤ (((s : ℤ) - i : ℤ) : WithTop ℤ) := by
  have hm : s - i ∈ diffOp^[i] S := by
    rw [mem_diffOp_iterate, Nat.sub_add_cancel his]
    exact hs
  calc tropVal S i ≤ (((s - i : ℕ) : ℤ) : WithTop ℤ) := setOrd_le_of_mem hm
    _ = (((s : ℤ) - i : ℤ) : WithTop ℤ) := by congr 1; omega

/-- If `tropVal S i ≠ ⊤`, it is attained by a least `s ∈ S` with `i ≤ s`. -/
theorem exists_mem_tropVal_eq {S : Set ℕ} {i : ℕ} (hne : tropVal S i ≠ ⊤) :
    ∃ s ∈ S, i ≤ s ∧ tropVal S i = (((s : ℤ) - i : ℤ) : WithTop ℤ) ∧
      ∀ t ∈ S, i ≤ t → s ≤ t := by
  have hne' : (diffOp^[i] S).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hne (by simp [tropVal, hempty])
  obtain ⟨m, hm, hord, hmin⟩ := exists_mem_setOrd_eq hne'
  rw [mem_diffOp_iterate] at hm
  refine ⟨m + i, hm, Nat.le_add_left i m, ?_, fun t ht hit ↦ ?_⟩
  · rw [tropVal, hord]
    congr 1
    omega
  · have hmt : t - i ∈ diffOp^[i] S := by
      rw [mem_diffOp_iterate, Nat.sub_add_cancel hit]
      exact ht
    have := hmin (t - i) hmt
    omega

/-- `tropVal` is given by the infimum over elements of `S` of `tropVal {s} i`. -/
theorem le_tropVal_iff {S : Set ℕ} {i : ℕ} {z : WithTop ℤ} :
    z ≤ tropVal S i ↔ ∀ s ∈ S, i ≤ s → z ≤ (((s : ℤ) - i : ℤ) : WithTop ℤ) := by
  rw [tropVal, le_setOrd_iff]
  constructor
  · intro h s hs his
    have := h (s - i) (by rw [mem_diffOp_iterate, Nat.sub_add_cancel his]; exact hs)
    convert this using 2
    omega
  · intro h m hm
    rw [mem_diffOp_iterate] at hm
    have := h (m + i) hm (Nat.le_add_left i m)
    convert this using 2
    omega

/-- Adding `tropVal S i` when `S = insert p T` takes the minimum with `tropVal {p} i`. -/
theorem tropVal_insert (p : ℕ) (S : Set ℕ) (i : ℕ) :
    tropVal (insert p S) i = min (tropVal {p} i) (tropVal S i) := by
  rw [← Set.singleton_union, tropVal_union]

end DiffAndVal

/-! ### Tropical linear differential equations, systems, and solutions -/

section TLDE

/-- A univariate tropical linear differential equation (TLDE) of order $k$:
$P = \bigoplus_{i=0}^k a_i \odot u^{(i)}$ identified with its integer coefficient vector
$(a_0, \dots, a_k) \in \mathbb{Z}^{k+1}$. -/
abbrev TLDE1 (k : ℕ) := Fin (k + 1) → ℤ

/-- A multivariate tropical linear differential equation (TLDE) in $n$ unknowns of differential
order $\mathbf{k} = (k_1, \dots, k_n)$:
$P = \bigoplus_{j=1}^n \bigoplus_{i=0}^{k_j} a_{i, j} \odot u_j^{(i)}$. -/
abbrev TLDE {n : ℕ} (k : Fin n → ℕ) := (j : Fin n) → TLDE1 (k j)

/-- A system $\Sigma = \{P_1, \dots, P_m\}$ of $m$ TLDEs in $n$ unknowns of order $\mathbf{k}$. -/
abbrev TLDESystem (m : ℕ) {n : ℕ} (k : Fin n → ℕ) := Fin m → TLDE k

/-- Index type for the terms of a multivariate TLDE of order `k`. -/
abbrev TermIdx {n : ℕ} (k : Fin n → ℕ) := Σ j : Fin n, Fin (k j + 1)

/-- Single-variable monomial tuple $t_j^p \in \mathcal{P}(\mathbb{Z}_{\ge 0})^n$ with `{p}` in
coordinate `j` and `∅` elsewhere (Convention 2.13). -/
@[expose]
def singleSol {n : ℕ} (j : Fin n) (p : ℕ) : Fin n → Set ℕ :=
  fun l ↦ if l = j then {p} else ∅

/-- Evaluation of `singleSol j p` at coordinate `l`. -/
@[simp, grind =]
theorem singleSol_apply {n : ℕ} (j l : Fin n) (p : ℕ) :
    singleSol j p l = if l = j then {p} else ∅ := rfl

/-- `singleSol j p` is never `⊥`. -/
theorem singleSol_ne_bot {n : ℕ} (j : Fin n) (p : ℕ) : singleSol j p ≠ ⊥ := by
  intro h
  have := congr_fun h j
  simp [singleSol] at this

/-- `singleSol j p ≤ S ↔ p ∈ S j`. -/
@[simp, grind =]
theorem singleSol_le_iff {n : ℕ} {j : Fin n} {p : ℕ} {S : Fin n → Set ℕ} :
    singleSol j p ≤ S ↔ p ∈ S j := by
  constructor
  · intro h
    simpa [singleSol] using h j
  · intro hp l
    by_cases hlj : l = j
    · subst hlj; simp [singleSol, hp]
    · simp [singleSol, hlj]

/-- Every coordinate of `singleSol j p` is finite. -/
theorem singleSol_finite {n : ℕ} (j : Fin n) (p : ℕ) (l : Fin n) :
    (singleSol j p l).Finite := by
  by_cases h : l = j
  · subst h; simp
  · simp [h]

/-- A single term $a_i + \mathrm{val}_S(i)$ of a univariate TLDE `P : TLDE1 k`. -/
@[expose]
noncomputable def tlde1Term {k : ℕ} (P : TLDE1 k) (S : Set ℕ) (i : Fin (k + 1)) : WithTop ℤ :=
  (P i : WithTop ℤ) + tropVal S i.1

/-- Definitional expansion of `tlde1Term`. -/
theorem tlde1Term_def {k : ℕ} (P : TLDE1 k) (S : Set ℕ) (i : Fin (k + 1)) :
    tlde1Term P S i = (P i : WithTop ℤ) + tropVal S i.1 := rfl

/-- Tropical evaluation $\mathrm{trop}_P(S) = \min_{0 \le i \le k} \{a_i + \mathrm{val}_S(i)\}$
for a univariate TLDE `P : TLDE1 k`. -/
@[expose]
noncomputable def tropEval1 {k : ℕ} (P : TLDE1 k) (S : Set ℕ) : WithTop ℤ :=
  Finset.univ.inf (tlde1Term P S)

/-- Definitional expansion of `tropEval1`. -/
theorem tropEval1_def {k : ℕ} (P : TLDE1 k) (S : Set ℕ) :
    tropEval1 P S = Finset.univ.inf (tlde1Term P S) := rfl

/-- `S` is a tropical solution of a univariate TLDE `P : TLDE1 k`. -/
@[expose]
def IsSol1 {k : ℕ} (P : TLDE1 k) (S : Set ℕ) : Prop :=
  TropVanishes Finset.univ (tlde1Term P S)

/-- Characterization of `IsSol1 P S`. -/
theorem isSol1_iff {k : ℕ} {P : TLDE1 k} {S : Set ℕ} :
    IsSol1 P S ↔
      tropEval1 P S = ⊤ ∨
        ∃ i₁ i₂ : Fin (k + 1), i₁ ≠ i₂ ∧
          tlde1Term P S i₁ = tropEval1 P S ∧ tlde1Term P S i₂ = tropEval1 P S := by
  simp [IsSol1, TropVanishes, tropEval1_def]

/-- The solution set $\mathrm{Sol}(P) \subseteq \mathcal{P}(\mathbb{Z}_{\ge 0})$ for $n = 1$. -/
@[expose]
def solSet1 {k : ℕ} (P : TLDE1 k) : Set (Set ℕ) :=
  {S | IsSol1 P S}

/-- The minimal nonzero solution set $\mu(\mathrm{Sol}(P))$ for $n = 1$. -/
@[expose]
def minSolSet1 {k : ℕ} (P : TLDE1 k) : Set (Set ℕ) :=
  {S | Minimal (fun X ↦ IsSol1 P X ∧ X ≠ ∅) S}

/-- A single term $a_{i, j} + \mathrm{val}_{S_j}(i)$ of a multivariate TLDE `P : TLDE k`. -/
@[expose]
noncomputable def tldeTerm {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (S : Fin n → Set ℕ)
    (idx : TermIdx k) : WithTop ℤ :=
  (P idx.1 idx.2 : WithTop ℤ) + tropVal (S idx.1) idx.2.1

/-- Definitional expansion of `tldeTerm`. -/
theorem tldeTerm_def {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (S : Fin n → Set ℕ)
    (idx : TermIdx k) :
    tldeTerm P S idx = (P idx.1 idx.2 : WithTop ℤ) + tropVal (S idx.1) idx.2.1 := rfl

/-- Tropical evaluation $\mathrm{trop}_P(S)$ of a multivariate TLDE `P : TLDE k`. -/
@[expose]
noncomputable def tropEval {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (S : Fin n → Set ℕ) : WithTop ℤ :=
  Finset.univ.inf (tldeTerm P S)

/-- Definitional expansion of `tropEval`. -/
theorem tropEval_def {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (S : Fin n → Set ℕ) :
    tropEval P S = Finset.univ.inf (tldeTerm P S) := rfl

/-- `S` is a tropical solution of a multivariate TLDE `P : TLDE k`. -/
@[expose]
def IsSol {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (S : Fin n → Set ℕ) : Prop :=
  TropVanishes Finset.univ (tldeTerm P S)

/-- Characterization of `IsSol P S`. -/
theorem isSol_iff {n : ℕ} {k : Fin n → ℕ} {P : TLDE k} {S : Fin n → Set ℕ} :
    IsSol P S ↔
      tropEval P S = ⊤ ∨
        ∃ i₁ i₂ : TermIdx k, i₁ ≠ i₂ ∧
          tldeTerm P S i₁ = tropEval P S ∧ tldeTerm P S i₂ = tropEval P S := by
  simp [IsSol, TropVanishes, tropEval_def]

/-- The solution set $\mathrm{Sol}(P) \subseteq \mathcal{P}(\mathbb{Z}_{\ge 0})^n$. -/
@[expose]
def solSet {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) : Set (Fin n → Set ℕ) :=
  {S | IsSol P S}

/-- The minimal nonzero solution set $\mu(\mathrm{Sol}(P))$. -/
@[expose]
def minSolSet {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) : Set (Fin n → Set ℕ) :=
  minNonzero (solSet P)

/-- `S` is a tropical solution of a system $\Sigma = \{P_1, \dots, P_m\}$. -/
@[expose]
def IsSysSol {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k) (S : Fin n → Set ℕ) : Prop :=
  ∀ l : Fin m, IsSol (sys l) S

/-- The solution set $\mathrm{Sol}(\Sigma) = \bigcap_l \mathrm{Sol}(P_l)$. -/
@[expose]
def sysSolSet {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k) : Set (Fin n → Set ℕ) :=
  {S | IsSysSol sys S}

/-- The minimal nonzero solution set $\mu(\mathrm{Sol}(\Sigma))$. -/
@[expose]
def sysMinSolSet {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k) : Set (Fin n → Set ℕ) :=
  minNonzero (sysSolSet sys)

/-- A system $\Sigma$ is holonomic if it has finitely many minimal nonzero solutions. -/
@[expose]
def IsHolonomic {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k) : Prop :=
  (sysMinSolSet sys).Finite

/-- A univariate TLDE `P` is holonomic if `minSolSet1 P` is finite. -/
@[expose]
def IsHolonomic1 {k : ℕ} (P : TLDE1 k) : Prop :=
  (minSolSet1 P).Finite

/-- Embed a univariate TLDE `P : TLDE1 k` as a 1-variable `TLDE`. -/
@[expose]
def TLDE1.toTLDE {k : ℕ} (P : TLDE1 k) : TLDE (fun _ : Fin 1 ↦ k) :=
  fun _ ↦ P

/-- Evaluation of `tlde1Term` on `S ∪ T`. -/
@[simp, grind =]
theorem tlde1Term_union {k : ℕ} (P : TLDE1 k) (S T : Set ℕ) (i : Fin (k + 1)) :
    tlde1Term P (S ∪ T) i = min (tlde1Term P S i) (tlde1Term P T i) := by
  simp only [tlde1Term, tropVal_union]
  rcases le_total (tropVal S i.1) (tropVal T i.1) with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add_right h _)]
  · rw [min_eq_right h, min_eq_right (add_le_add_right h _)]

/-- Evaluation of `tldeTerm` on `S ⊔ T`. -/
@[simp, grind =]
theorem tldeTerm_sup {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (S T : Fin n → Set ℕ) (idx : TermIdx k) :
    tldeTerm P (S ⊔ T) idx = min (tldeTerm P S idx) (tldeTerm P T idx) :=
  tlde1Term_union (P idx.1) (S idx.1) (T idx.1) idx.2

/-- `tropEval1 P (S ∪ T) = min (tropEval1 P S) (tropEval1 P T)`. -/
@[simp, grind =]
theorem tropEval1_union {k : ℕ} (P : TLDE1 k) (S T : Set ℕ) :
    tropEval1 P (S ∪ T) = min (tropEval1 P S) (tropEval1 P T) := by
  simp only [tropEval1]
  apply le_antisymm
  · exact le_min
      (Finset.inf_mono_fun fun i _ ↦ by rw [tlde1Term_union]; exact min_le_left _ _)
      (Finset.inf_mono_fun fun i _ ↦ by rw [tlde1Term_union]; exact min_le_right _ _)
  · refine Finset.le_inf fun i _ ↦ ?_
    rw [tlde1Term_union]
    exact le_min (le_trans (min_le_left _ _) (Finset.inf_le (Finset.mem_univ i)))
      (le_trans (min_le_right _ _) (Finset.inf_le (Finset.mem_univ i)))

/-- `tropEval P (S ⊔ T) = min (tropEval P S) (tropEval P T)`. -/
@[simp, grind =]
theorem tropEval_sup {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (S T : Fin n → Set ℕ) :
    tropEval P (S ⊔ T) = min (tropEval P S) (tropEval P T) := by
  simp only [tropEval]
  apply le_antisymm
  · exact le_min
      (Finset.inf_mono_fun fun i _ ↦ by rw [tldeTerm_sup]; exact min_le_left _ _)
      (Finset.inf_mono_fun fun i _ ↦ by rw [tldeTerm_sup]; exact min_le_right _ _)
  · refine Finset.le_inf fun i _ ↦ ?_
    rw [tldeTerm_sup]
    exact le_min (le_trans (min_le_left _ _) (Finset.inf_le (Finset.mem_univ i)))
      (le_trans (min_le_right _ _) (Finset.inf_le (Finset.mem_univ i)))

/-- `tropEval P S` equals the infimum over `j : Fin n` of `tropEval1 (P j) (S j)`. -/
theorem tropEval_eq_inf_tropEval1 {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) (S : Fin n → Set ℕ) :
    tropEval P S = Finset.univ.inf (fun j : Fin n ↦ tropEval1 (P j) (S j)) := by
  apply le_antisymm
  · refine Finset.le_inf fun j _ ↦ Finset.le_inf fun i _ ↦ ?_
    exact Finset.inf_le (f := tldeTerm P S) (Finset.mem_univ ⟨j, i⟩)
  · refine Finset.le_inf fun ⟨j, i⟩ _ ↦ ?_
    exact le_trans (Finset.inf_le (Finset.mem_univ j)) (Finset.inf_le (Finset.mem_univ i))

/-- `tropEval P ⊥ = ⊤`. -/
@[simp, grind =]
theorem tropEval_bot {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) : tropEval P ⊥ = ⊤ := by
  simp [tropEval, tldeTerm]

/-- `tropEval1 P ∅ = ⊤`. -/
@[simp, grind =]
theorem tropEval1_empty {k : ℕ} (P : TLDE1 k) : tropEval1 P ∅ = ⊤ := by
  simp [tropEval1, tlde1Term]

/-- `tropEval1 P S ≠ ⊤ ↔ S.Nonempty` (since $a_0 \in \mathbb{Z}$ is finite). -/
theorem tropEval1_ne_top_iff {k : ℕ} (P : TLDE1 k) {S : Set ℕ} :
    tropEval1 P S ≠ ⊤ ↔ S.Nonempty := by
  constructor
  · intro hne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hne (by rw [hempty, tropEval1_empty])
  · intro hne htop
    have h0 : tlde1Term P S ⟨0, Nat.zero_lt_succ k⟩ = ⊤ := by
      have hle : tropEval1 P S ≤ tlde1Term P S ⟨0, Nat.zero_lt_succ k⟩ :=
        Finset.inf_le (Finset.mem_univ _)
      rw [htop] at hle
      exact top_le_iff.mp hle
    simp only [tlde1Term, tropVal_zero, WithTop.add_eq_top, WithTop.coe_ne_top, false_or,
      setOrd_eq_top_iff] at h0
    exact hne.ne_empty h0

/-- `tropEval P S ≠ ⊤ ↔ S ≠ ⊥`. -/
theorem tropEval_ne_top_iff {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) {S : Fin n → Set ℕ} :
    tropEval P S ≠ ⊤ ↔ S ≠ ⊥ := by
  constructor
  · intro hne hbot
    exact hne (by rw [hbot, tropEval_bot])
  · intro hne htop
    have hex : ∃ j, (S j).Nonempty := by
      by_contra hall
      push Not at hall
      apply hne
      ext j x
      simp [hall j]
    obtain ⟨j, hj⟩ := hex
    have hle : tropEval P S ≤ tropEval1 (P j) (S j) := by
      rw [tropEval_eq_inf_tropEval1]
      exact Finset.inf_le (Finset.mem_univ j)
    rw [htop] at hle
    exact (tropEval1_ne_top_iff (P j)).mpr hj (top_le_iff.mp hle)

/-- `⊥` is always a solution of `P`. -/
@[simp]
theorem isSol_bot {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) : IsSol P ⊥ :=
  Or.inl (tropEval_bot P)

/-- `∅` is always a solution of `P : TLDE1 k`. -/
@[simp]
theorem isSol1_empty {k : ℕ} (P : TLDE1 k) : IsSol1 P ∅ :=
  Or.inl (tropEval1_empty P)

/-- Closure of `IsSol` under pointwise union `S ⊔ T`. -/
theorem IsSol.sup {n : ℕ} {k : Fin n → ℕ} {P : TLDE k} {S T : Fin n → Set ℕ}
    (hS : IsSol P S) (hT : IsSol P T) : IsSol P (S ⊔ T) := by
  classical
  rw [IsSol, tropVanishes_iff_forall_inf_erase_eq] at hS hT ⊢
  intro idx hidx
  have heq : ((Finset.univ.erase idx).inf (tldeTerm P (S ⊔ T))) =
      min ((Finset.univ.erase idx).inf (tldeTerm P S))
          ((Finset.univ.erase idx).inf (tldeTerm P T)) := by
    apply le_antisymm
    · exact le_min (Finset.inf_mono_fun fun a _ ↦ by rw [tldeTerm_sup]; exact min_le_left _ _)
        (Finset.inf_mono_fun fun a _ ↦ by rw [tldeTerm_sup]; exact min_le_right _ _)
    · refine Finset.le_inf fun a ha ↦ ?_
      rw [tldeTerm_sup]
      exact le_min (le_trans (min_le_left _ _) (Finset.inf_le ha))
        (le_trans (min_le_right _ _) (Finset.inf_le ha))
  rw [heq, hS idx hidx, hT idx hidx]
  exact (tropEval_sup P S T).symm

/-- Closure of `IsSol1` under union `S ∪ T`. -/
theorem IsSol1.union {k : ℕ} {P : TLDE1 k} {S T : Set ℕ} (hS : IsSol1 P S) (hT : IsSol1 P T) :
    IsSol1 P (S ∪ T) := by
  classical
  rw [IsSol1, tropVanishes_iff_forall_inf_erase_eq] at hS hT ⊢
  intro i hi
  have heq : ((Finset.univ.erase i).inf (tlde1Term P (S ∪ T))) =
      min ((Finset.univ.erase i).inf (tlde1Term P S))
          ((Finset.univ.erase i).inf (tlde1Term P T)) := by
    apply le_antisymm
    · exact le_min (Finset.inf_mono_fun fun a _ ↦ by rw [tlde1Term_union]; exact min_le_left _ _)
        (Finset.inf_mono_fun fun a _ ↦ by rw [tlde1Term_union]; exact min_le_right _ _)
    · refine Finset.le_inf fun a ha ↦ ?_
      rw [tlde1Term_union]
      exact le_min (le_trans (min_le_left _ _) (Finset.inf_le ha))
        (le_trans (min_le_right _ _) (Finset.inf_le ha))
  rw [heq, hS i hi, hT i hi]
  exact (tropEval1_union P S T).symm

/-- Proposition 2.8 (`main.tex:350-355`): $\mathrm{Sol}(P)$ is a $\mathbb{B}$-subsemimodule of
$\mathcal{P}(\mathbb{Z}_{\ge 0})^n$. -/
@[expose]
def solSetSubBSemimodule {n : ℕ} {k : Fin n → ℕ} (P : TLDE k) : SubBSemimodule n where
  carrier := solSet P
  bot_mem' := isSol_bot P
  sup_mem' hS hT := hS.sup hT

/-- Proposition 2.8 (`main.tex:350-355`): $\mathrm{Sol}(\Sigma)$ is a $\mathbb{B}$-subsemimodule of
$\mathcal{P}(\mathbb{Z}_{\ge 0})^n$. -/
@[expose]
def sysSolSetSubBSemimodule {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k) : SubBSemimodule n :=
  SubBSemimodule.iInter (fun l ↦ solSetSubBSemimodule (sys l))

/-- Membership in `sysSolSetSubBSemimodule sys` coincides with `IsSysSol sys`. -/
@[simp, grind =]
theorem mem_sysSolSetSubBSemimodule {m n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem m k)
    {S : Fin n → Set ℕ} : S ∈ sysSolSetSubBSemimodule sys ↔ IsSysSol sys S := by
  simp only [sysSolSetSubBSemimodule, SubBSemimodule.mem_iInter, IsSysSol]
  rfl

end TLDE

end Papers.arxiv_2503_23703
