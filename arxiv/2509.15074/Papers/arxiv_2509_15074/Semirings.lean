module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler, "Weighted
   Automata for Exact Inference in Discrete Probabilistic Programs", arXiv:2509.15074,
   https://arxiv.org/abs/2509.15074. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Computability.Language
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Complete ω-Continuous Semirings, Formal Power Series, and Weighted Automata

Formalizes the algebraic foundations of Section 2 (`sec:wa`, `main.tex:522-606`) of Geißler &
Winkler, *"Weighted Automata for Exact Inference in Discrete Probabilistic Programs"*
(`arXiv:2509.15074`):

- Naturally ordered, complete, ω-continuous semirings (`OmegaContinuousSemiring`, Kuich 1997).
- Instances for the Boolean semiring (`BoolSemiring`), extended nonnegative reals (`ℝ≥0∞`),
  general formal power series (`FPS S M`), and Mathlib's `MvPowerSeries V ℝ≥0∞`.
- Example 1 (`ex:fps`): ring isomorphisms `FPS BoolSemiring (FreeMonoid V) ≃+* Language V` and
  `FPS ℝ≥0∞ (Multiplicative (V →₀ ℕ)) ≃+* MvPowerSeries V ℝ≥0∞`, plus the concrete joint
  distribution series `½ Y + ¼ X Y² + ⅛ X² Y³ + …`.
- Definition 1 (`WeightedAutomaton`), Kleene star `matStar`, and `WeightedAutomaton.behavior`.

## Main definitions

- `NatLE`: natural preorder `a ⊑ b ↔ ∃ c, a + c = b`.
- `OmegaContinuousSemiring`: naturally ordered complete ω-continuous semiring.
- `BoolSemiring`: Boolean semiring `(𝔹, ∨, ∧, 0, 1)`.
- `FPS`: formal power series `S⟪M⟫ = {f : M → S}` over a monoid `M`.
- `matStar`, `WeightedAutomaton`, `WeightedAutomaton.behavior`: Definition 1 and its semantics.

## Main results

- `fpsBoolEquivLanguage`, `fpsENNRealEquivMvPowerSeries`: Example 1 (`ex:fps`) isomorphisms.
- `matStar_eq_one_add_mul`: `M* = 1 + M * M*`.
- `WeightedAutomaton.behavior_eq_natInfSum`: `‖𝒜‖ = ∑_{n ∈ ℕ} I M^n F`.
-/

public section

namespace Papers.arxiv_2509_15074

universe u v

open scoped ENNReal NNReal BigOperators

/-! ### Naturally ordered, complete, ω-continuous semirings -/

/-- Natural preorder on an additive type: `a ⊑ b` iff there exists `c` with `a + c = b`. -/
def NatLE {S : Type*} [Add S] (a b : S) : Prop :=
  ∃ c : S, a + c = b

/-- A naturally ordered, complete, ω-continuous semiring following Kuich (1997) and Section 2. -/
class OmegaContinuousSemiring (S : Type u) extends Semiring S where
  /-- Antisymmetry of the natural order `a ⊑ b ↔ ∃ c, a + c = b`. -/
  natLE_antisymm : ∀ {a b : S}, NatLE a b → NatLE b a → a = b
  /-- Arbitrary (possibly infinite) sum operator on `Type u`-indexed families. -/
  infSum : ∀ {I : Type u}, (I → S) → S
  /-- Agreement with finite sums for `Fintype` index sets. -/
  infSum_fintype : ∀ {I : Type u} [Fintype I] (f : I → S), infSum f = ∑ i, f i
  /-- Partition / generalized associativity and commutativity of infinite sums. -/
  infSum_partition : ∀ {I J : Type u} (p : I → J) (f : I → S),
    infSum (fun j => infSum (fun i : {i : I // p i = j} => f i.1)) = infSum f
  /-- Left distributivity of multiplication over arbitrary sums. -/
  mul_infSum : ∀ {I : Type u} (a : S) (f : I → S), a * infSum f = infSum (fun i => a * f i)
  /-- Right distributivity of multiplication over arbitrary sums. -/
  infSum_mul : ∀ {I : Type u} (f : I → S) (a : S), infSum f * a = infSum (fun i => f i * a)
  /-- ω-continuity: if every finite prefix sum `∑_{i ≤ n} f i ⊑ c`, then `∑_{i ∈ ℕ} f i ⊑ c`. -/
  omega_continuous : ∀ (f : ℕ → S) (c : S),
    (∀ n : ℕ, NatLE (∑ i ∈ Finset.range (n + 1), f i) c) →
    NatLE (infSum (fun n : ULift.{u} ℕ => f n.down)) c

namespace OmegaContinuousSemiring

variable {S : Type u} [OmegaContinuousSemiring S]

/-- Reflexivity of the natural order on a semiring. -/
theorem natLE_refl (a : S) : NatLE a a :=
  ⟨0, add_zero a⟩

/-- Transitivity of the natural order on a semiring. -/
theorem natLE_trans {a b c : S} (hab : NatLE a b) (hbc : NatLE b c) : NatLE a c := by
  rcases hab with ⟨x, rfl⟩
  rcases hbc with ⟨y, rfl⟩
  exact ⟨x + y, (add_assoc a x y).symm⟩

/-- Reindexing an infinite sum along an equivalence preserves its value. -/
theorem infSum_equiv {I J : Type u} (e : I ≃ J) (f : J → S) :
    infSum (fun i => f (e i)) = infSum f := by
  have h := infSum_partition (S := S) e (fun i => f (e i))
  rw [← h]
  congr 1
  funext j
  let _ : Unique {i : I // e i = j} :=
    { default := ⟨e.symm j, e.apply_symm_apply j⟩
      uniq := fun ⟨i, hi⟩ => Subtype.ext (by
        have : e.symm (e i) = e.symm j := congrArg e.symm hi
        simpa using this) }
  rw [infSum_fintype, Fintype.sum_unique]
  exact congrArg f (e.apply_symm_apply j)

/-- Product-indexed double sum equals iterated infinite sum. -/
theorem infSum_prod {I J : Type u} (f : I → J → S) :
    infSum (fun i => infSum (fun j => f i j)) = infSum (fun p : I × J => f p.1 p.2) := by
  rw [← infSum_partition (S := S) Prod.fst (fun p : I × J => f p.1 p.2)]
  congr 1
  funext i
  let e : J ≃ {p : I × J // p.1 = i} :=
    { toFun := fun j => ⟨(i, j), rfl⟩
      invFun := fun p => p.1.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, h⟩ => by subst h; rfl }
  exact infSum_equiv e (fun p : {p : I × J // p.1 = i} => f p.1.1 p.1.2)

/-- Swapping two nested infinite sums (Fubini/Tonelli for complete semirings). -/
theorem infSum_comm {I J : Type u} (f : I → J → S) :
    infSum (fun i => infSum (fun j => f i j)) = infSum (fun j => infSum (fun i => f i j)) := by
  rw [infSum_prod, infSum_prod]
  exact (infSum_equiv (Equiv.prodComm J I) (fun p : I × J => f p.1 p.2)).symm

/-- An infinite sum of zeros is zero. -/
theorem infSum_zero {I : Type u} : infSum (fun _ : I => (0 : S)) = 0 := by
  have h := mul_infSum (S := S) (0 : S) (fun _ : I => (0 : S))
  simpa using h.symm

/-- Splitting an infinite sum over a `Sum` index type. -/
theorem infSum_sum {I J : Type u} (f : I ⊕ J → S) :
    infSum f = infSum (fun i => f (Sum.inl i)) + infSum (fun j => f (Sum.inr j)) := by
  let p : I ⊕ J → ULift.{u} Bool := fun x =>
    match x with | Sum.inl _ => ⟨false⟩ | Sum.inr _ => ⟨true⟩
  rw [← infSum_partition (S := S) p f, infSum_fintype]
  have huniv : (Finset.univ : Finset (ULift.{u} Bool)) = {⟨false⟩, ⟨true⟩} := by
    ext ⟨b⟩; cases b <;> simp
  rw [huniv, Finset.sum_pair (by decide)]
  congr 1
  · let e : I ≃ {x : I ⊕ J // p x = ⟨false⟩} :=
      { toFun := fun i => ⟨Sum.inl i, rfl⟩
        invFun := fun ⟨x, hx⟩ => match x, hx with | Sum.inl i, _ => i
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, hx⟩ => match x, hx with | Sum.inl _, _ => rfl }
    exact (infSum_equiv e (fun x : {x : I ⊕ J // p x = ⟨false⟩} => f x.1)).symm
  · let e : J ≃ {x : I ⊕ J // p x = ⟨true⟩} :=
      { toFun := fun j => ⟨Sum.inr j, rfl⟩
        invFun := fun ⟨x, hx⟩ => match x, hx with | Sum.inr j, _ => j
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, hx⟩ => match x, hx with | Sum.inr _, _ => rfl }
    exact (infSum_equiv e (fun x : {x : I ⊕ J // p x = ⟨true⟩} => f x.1)).symm

/-- Pointwise addition of infinite sums. -/
theorem infSum_add {I : Type u} (f g : I → S) :
    infSum (fun i => f i + g i) = infSum f + infSum g := by
  have h := infSum_sum (S := S) (Sum.elim f g)
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [← h]
  have hpart := infSum_partition (S := S) (Sum.elim id id : I ⊕ I → I) (Sum.elim f g)
  rw [← hpart]
  congr 1
  funext i
  let e : ULift.{u} Bool ≃ {x : I ⊕ I // Sum.elim id id x = i} :=
    { toFun := fun b => match b.down with
        | false => ⟨Sum.inl i, rfl⟩
        | true => ⟨Sum.inr i, rfl⟩
      invFun := fun ⟨x, _⟩ => match x with | Sum.inl _ => ⟨false⟩ | Sum.inr _ => ⟨true⟩
      left_inv := fun ⟨b⟩ => by cases b <;> rfl
      right_inv := fun ⟨x, hx⟩ => by
        cases x with
        | inl y => simp only [Sum.elim_inl, id] at hx; subst hx; rfl
        | inr y => simp only [Sum.elim_inr, id] at hx; subst hx; rfl }
  have heq := infSum_equiv e (fun x : {x : I ⊕ I // Sum.elim id id x = i} => Sum.elim f g x.1)
  rw [← heq, infSum_fintype]
  have huniv : (Finset.univ : Finset (ULift.{u} Bool)) = {⟨false⟩, ⟨true⟩} := by
    ext ⟨b⟩; cases b <;> simp
  rw [huniv, Finset.sum_pair (by decide)]
  rfl

/-- An infinite sum supported on a single index equals the value at that index. -/
theorem infSum_ite_eq {I : Type u} [DecidableEq I] (i₀ : I) (a : S) :
    infSum (fun i => if i = i₀ then a else 0) = a := by
  let p : I → ULift.{u} Bool := fun i => ⟨decide (i = i₀)⟩
  rw [← infSum_partition (S := S) p (fun i => if i = i₀ then a else 0), infSum_fintype]
  have huniv : (Finset.univ : Finset (ULift.{u} Bool)) = {⟨false⟩, ⟨true⟩} := by
    ext ⟨b⟩; cases b <;> simp
  rw [huniv, Finset.sum_pair (by decide)]
  have hfalse : infSum (fun i : {i : I // p i = ⟨false⟩} => if i.1 = i₀ then a else 0) = 0 := by
    have heq : (fun i : {i : I // p i = ⟨false⟩} => if i.1 = i₀ then a else 0) = fun _ => 0 := by
      funext ⟨i, hi⟩
      have hne : i ≠ i₀ := by
        intro h
        subst h
        simp [p] at hi
      simp [hne]
    rw [heq, infSum_zero]
  have htrue : infSum (fun i : {i : I // p i = ⟨true⟩} => if i.1 = i₀ then a else 0) = a := by
    let _ : Unique {i : I // p i = ⟨true⟩} :=
      { default := ⟨i₀, by simp [p]⟩
        uniq := fun ⟨i, hi⟩ => Subtype.ext (by simpa [p] using hi) }
    rw [infSum_fintype, Fintype.sum_unique]
    change (if i₀ = i₀ then a else 0) = a
    simp
  rw [hfalse, htrue, zero_add]

/-- Countable infinite sum specialized to `ℕ → S`. -/
def natInfSum (f : ℕ → S) : S :=
  infSum (fun n : ULift.{u} ℕ => f n.down)

/-- Splitting off the `0`-th term of a `ℕ`-indexed sum. -/
theorem natInfSum_eq_zero_add_succ (f : ℕ → S) :
    natInfSum f = f 0 + natInfSum (fun n => f (n + 1)) := by
  unfold natInfSum
  let e : ULift.{u} Unit ⊕ ULift.{u} ℕ ≃ ULift.{u} ℕ :=
    { toFun := fun x => match x with | Sum.inl _ => ⟨0⟩ | Sum.inr n => ⟨n.down + 1⟩
      invFun := fun n => match n.down with | 0 => Sum.inl ⟨()⟩ | k + 1 => Sum.inr ⟨k⟩
      left_inv := fun x => by rcases x with ⟨⟨⟩⟩ | ⟨n⟩ <;> rfl
      right_inv := fun ⟨n⟩ => by cases n <;> rfl }
  rw [← infSum_equiv e (fun n : ULift.{u} ℕ => f n.down), infSum_sum]
  congr 1
  rw [infSum_fintype]
  simp [e]

/-- Product of two infinite sums distributes to the double sum over pairs. -/
theorem infSum_mul_infSum {I J : Type u} (f : I → S) (g : J → S) :
    infSum f * infSum g = infSum (fun p : I × J => f p.1 * g p.2) := by
  rw [infSum_mul]
  simp_rw [mul_infSum]
  exact infSum_prod (fun i j => f i * g j)

/-- Finite sum commutes with infinite sum in any complete semiring. -/
theorem finset_sum_infSum {α : Type*} {I : Type u} (s : Finset α) (f : α → I → S) :
    ∑ a ∈ s, infSum (fun i => f a i) = infSum (fun i => ∑ a ∈ s, f a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [infSum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← infSum_add]
    congr 1
    funext i
    rw [Finset.sum_insert ha]

end OmegaContinuousSemiring

/-! ### Canonical instances: `BoolSemiring`, `ℝ≥0∞`, `FPS`, and `MvPowerSeries V ℝ≥0∞` -/

/-- The Boolean semiring `(𝔹, ∨, ∧, 0, 1)` as a 1-field type synonym to avoid orphan instances on
`Bool`. -/
@[ext]
structure BoolSemiring where
  /-- Underlying Boolean truth value. -/
  val : Bool
  deriving DecidableEq, Repr

instance : Fintype BoolSemiring where
  elems := {⟨false⟩, ⟨true⟩}
  complete := fun ⟨b⟩ => by cases b <;> simp

instance : CommSemiring BoolSemiring where
  add a b := ⟨a.val || b.val⟩
  add_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  zero := ⟨false⟩
  zero_add := fun ⟨a⟩ => by cases a <;> rfl
  add_zero := fun ⟨a⟩ => by cases a <;> rfl
  nsmul n a := if n = 0 then ⟨false⟩ else a
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun n ⟨a⟩ => by cases n <;> cases a <;> rfl
  add_comm := fun ⟨a⟩ ⟨b⟩ => by cases a <;> cases b <;> rfl
  mul a b := ⟨a.val && b.val⟩
  left_distrib := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  zero_mul := fun ⟨a⟩ => by cases a <;> rfl
  mul_zero := fun ⟨a⟩ => by cases a <;> rfl
  mul_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  one := ⟨true⟩
  one_mul := fun ⟨a⟩ => by cases a <;> rfl
  mul_one := fun ⟨a⟩ => by cases a <;> rfl
  mul_comm := fun ⟨a⟩ ⟨b⟩ => by cases a <;> cases b <;> rfl

@[simp] theorem BoolSemiring.zero_val : (0 : BoolSemiring).val = false := rfl
@[simp] theorem BoolSemiring.one_val : (1 : BoolSemiring).val = true := rfl
@[simp] theorem BoolSemiring.add_val (a b : BoolSemiring) : (a + b).val = (a.val || b.val) := rfl
@[simp] theorem BoolSemiring.mul_val (a b : BoolSemiring) : (a * b).val = (a.val && b.val) := rfl

/-- Arbitrary sum in `BoolSemiring`, given by existential disjunction. -/
noncomputable def boolInfSum {I : Type} (f : I → BoolSemiring) : BoolSemiring :=
  ⟨by classical exact decide (∃ i, (f i).val = true)⟩

theorem boolInfSum_val_eq_true {I : Type} (f : I → BoolSemiring) :
    (boolInfSum f).val = true ↔ ∃ i, (f i).val = true := by
  classical
  simp [boolInfSum]

/-- `BoolSemiring` is an ω-continuous semiring with arbitrary sums given by existential
disjunction. -/
noncomputable instance instOmegaContinuousSemiringBoolSemiring :
    OmegaContinuousSemiring BoolSemiring where
  natLE_antisymm := by
    rintro ⟨a⟩ ⟨b⟩ ⟨⟨c₁⟩, h₁⟩ ⟨⟨c₂⟩, h₂⟩
    have hv1 := congrArg BoolSemiring.val h₁
    have hv2 := congrArg BoolSemiring.val h₂
    simp only [BoolSemiring.add_val] at hv1 hv2
    cases a <;> cases b <;> cases c₁ <;> cases c₂ <;> simp_all
  infSum := boolInfSum
  infSum_fintype := by
    intro I _ f
    classical
    have hfin : ∀ (s : Finset I), (∑ i ∈ s, f i).val = true ↔ ∃ i ∈ s, (f i).val = true := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, BoolSemiring.add_val, Bool.or_eq_true, ih]
        simp
    ext
    apply Bool.eq_iff_iff.mpr
    rw [boolInfSum_val_eq_true, hfin Finset.univ]
    simp
  infSum_partition := by
    intro I J p f
    ext
    apply Bool.eq_iff_iff.mpr
    simp only [boolInfSum_val_eq_true]
    constructor
    · rintro ⟨j, ⟨i, _⟩, hfi⟩
      exact ⟨i, hfi⟩
    · rintro ⟨i, hfi⟩
      exact ⟨p i, ⟨i, rfl⟩, hfi⟩
  mul_infSum := by
    intro I a f
    ext
    apply Bool.eq_iff_iff.mpr
    simp only [BoolSemiring.mul_val, Bool.and_eq_true, boolInfSum_val_eq_true]
    constructor
    · rintro ⟨ha, i, hfi⟩; exact ⟨i, ha, hfi⟩
    · rintro ⟨i, ha, hfi⟩; exact ⟨ha, i, hfi⟩
  infSum_mul := by
    intro I f a
    ext
    apply Bool.eq_iff_iff.mpr
    simp only [BoolSemiring.mul_val, Bool.and_eq_true, boolInfSum_val_eq_true]
    constructor
    · rintro ⟨⟨i, hfi⟩, ha⟩; exact ⟨i, hfi, ha⟩
    · rintro ⟨i, hfi, ha⟩; exact ⟨⟨i, hfi⟩, ha⟩
  omega_continuous := by
    intro f c hle
    cases hc : c.val
    · refine ⟨⟨false⟩, ?_⟩
      ext
      simp only [BoolSemiring.add_val, Bool.or_false, hc]
      apply Bool.eq_false_iff.mpr
      intro htrue
      obtain ⟨⟨n⟩, hfn⟩ := (boolInfSum_val_eq_true _).mp htrue
      obtain ⟨⟨d⟩, hd⟩ := hle n
      have hsum : (∑ i ∈ Finset.range (n + 1), f i).val = true := by
        have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
        rw [← Finset.add_sum_erase _ _ hmem, BoolSemiring.add_val, hfn, Bool.true_or]
      have hdval := congrArg BoolSemiring.val hd
      simp only [BoolSemiring.add_val, hsum, Bool.true_or, hc] at hdval
      exact Bool.noConfusion hdval
    · refine ⟨⟨true⟩, ?_⟩
      ext
      simp [hc]

/-- `ℝ≥0∞` is an ω-continuous semiring with arbitrary sums given by `tsum`. -/
noncomputable instance instOmegaContinuousSemiringENNReal :
    OmegaContinuousSemiring ℝ≥0∞ where
  natLE_antisymm := by
    intro a b ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact le_antisymm (h₁ ▸ le_self_add) (h₂ ▸ le_self_add)
  infSum := fun f => ∑' i, f i
  infSum_fintype := by intro I _ f; exact tsum_fintype f
  infSum_partition := by intro I J p f; exact tsum_fiberwise f p
  mul_infSum := by intro I a f; exact ENNReal.tsum_mul_left.symm
  infSum_mul := by intro I f a; exact ENNReal.tsum_mul_right.symm
  omega_continuous := by
    intro f c hle
    have htsum : (∑' n : ULift.{0} ℕ, f n.down) ≤ c := by
      have heq : (∑' n : ULift.{0} ℕ, f n.down) = ∑' n : ℕ, f n :=
        Equiv.tsum_eq Equiv.ulift f
      rw [heq, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun n => ?_
      cases n with
      | zero => simp
      | succ k =>
        obtain ⟨d, hd⟩ := hle k
        exact hd ▸ le_self_add
    obtain ⟨d, hd⟩ := exists_add_of_le htsum
    exact ⟨d, hd.symm⟩

/-- Formal power series `S⟪M⟫ = {f : M → S}` over an ω-continuous semiring `S` and monoid `M`. -/
@[ext]
structure FPS (S : Type u) (M : Type u) where
  /-- Coefficient of a monoid element `m ∈ M`. -/
  coeff : M → S

namespace FPS

section Basic

variable {S M : Type u} [OmegaContinuousSemiring S]

/-- Support `supp(f) = {m ∈ M | f(m) ≠ 0}` of a formal power series. -/
def support (f : FPS S M) : Set M :=
  {m | f.coeff m ≠ 0}

/-- Pointwise addition of formal power series. -/
instance : Add (FPS S M) :=
  ⟨fun f g => ⟨fun m => f.coeff m + g.coeff m⟩⟩

/-- Zero formal power series. -/
instance : Zero (FPS S M) :=
  ⟨⟨fun _ => 0⟩⟩

@[simp] theorem coeff_zero (m : M) : (0 : FPS S M).coeff m = 0 := rfl
@[simp] theorem coeff_add (f g : FPS S M) (m : M) :
    (f + g).coeff m = f.coeff m + g.coeff m := rfl

end Basic

section Monoid

variable {S M : Type u} [OmegaContinuousSemiring S] [Monoid M]

/-- Unit formal power series `1 · e`. -/
noncomputable instance : One (FPS S M) :=
  ⟨⟨fun m => by classical exact if m = 1 then 1 else 0⟩⟩

/-- Cauchy convolution multiplication `(f · g)(m) = ∑_{m₁ · m₂ = m} f(m₁) · g(m₂)`. -/
noncomputable instance : Mul (FPS S M) :=
  ⟨fun f g =>
    ⟨fun m => OmegaContinuousSemiring.infSum
      (fun p : {p : M × M // p.1 * p.2 = m} => f.coeff p.1.1 * g.coeff p.1.2)⟩⟩

theorem coeff_one (m : M) :
    (1 : FPS S M).coeff m = by classical exact if m = 1 then 1 else 0 := rfl

theorem coeff_mul (f g : FPS S M) (m : M) :
    (f * g).coeff m = OmegaContinuousSemiring.infSum
      (fun p : {p : M × M // p.1 * p.2 = m} => f.coeff p.1.1 * g.coeff p.1.2) := rfl

private theorem coeff_mul_eq_double_sum (f g : FPS S M) (m : M) :
    (f * g).coeff m = OmegaContinuousSemiring.infSum
      (fun m₁ : M => OmegaContinuousSemiring.infSum
        (fun m₂ : M => by
          classical
          exact if m₁ * m₂ = m then f.coeff m₁ * g.coeff m₂ else 0)) := by
  classical
  rw [coeff_mul]
  let gfull : M × M → S := fun p => if p.1 * p.2 = m then f.coeff p.1 * g.coeff p.2 else 0
  have h1 : OmegaContinuousSemiring.infSum
      (fun m₁ : M => OmegaContinuousSemiring.infSum (fun m₂ : M => gfull (m₁, m₂))) =
      OmegaContinuousSemiring.infSum gfull :=
    OmegaContinuousSemiring.infSum_prod (fun m₁ m₂ => gfull (m₁, m₂))
  rw [show (fun m₁ : M => OmegaContinuousSemiring.infSum
      (fun m₂ : M => if m₁ * m₂ = m then f.coeff m₁ * g.coeff m₂ else 0)) =
      (fun m₁ : M => OmegaContinuousSemiring.infSum (fun m₂ : M => gfull (m₁, m₂))) from rfl, h1]
  let p : M × M → ULift.{u} Bool := fun q => ⟨decide (q.1 * q.2 = m)⟩
  have hpart : OmegaContinuousSemiring.infSum gfull =
      ∑ j : ULift.{u} Bool,
        OmegaContinuousSemiring.infSum (fun q : {q : M × M // p q = j} => gfull q.1) := by
    rw [← OmegaContinuousSemiring.infSum_partition p gfull,
      OmegaContinuousSemiring.infSum_fintype]
  rw [hpart]
  have huniv : (Finset.univ : Finset (ULift.{u} Bool)) = {⟨false⟩, ⟨true⟩} := by
    ext ⟨b⟩; cases b <;> simp
  rw [huniv, Finset.sum_pair (by decide)]
  have hfalse : OmegaContinuousSemiring.infSum
      (fun q : {q : M × M // p q = ⟨false⟩} => gfull q.1) = 0 := by
    have heq : (fun q : {q : M × M // p q = ⟨false⟩} => gfull q.1) = fun _ => 0 := by
      funext ⟨q, hq⟩
      have hne : q.1 * q.2 ≠ m := by simpa [p] using hq
      simp [gfull, hne]
    rw [heq, OmegaContinuousSemiring.infSum_zero]
  have htrue : OmegaContinuousSemiring.infSum
      (fun q : {q : M × M // p q = ⟨true⟩} => gfull q.1) =
      OmegaContinuousSemiring.infSum
        (fun q : {q : M × M // q.1 * q.2 = m} => f.coeff q.1.1 * g.coeff q.1.2) := by
    let e : {q : M × M // q.1 * q.2 = m} ≃ {q : M × M // p q = ⟨true⟩} :=
      { toFun := fun ⟨q, hq⟩ => ⟨q, by simp [p, hq]⟩
        invFun := fun ⟨q, hq⟩ => ⟨q, by simpa [p] using hq⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← OmegaContinuousSemiring.infSum_equiv e
      (fun q : {q : M × M // p q = ⟨true⟩} => gfull q.1)]
    congr 1
    funext ⟨q, hq⟩
    simp [e, gfull, hq]
  rw [hfalse, htrue, zero_add]

/-- Formal power series `S⟪M⟫` form a semiring when `S` is ω-continuous. -/
noncomputable instance instSemiring : Semiring (FPS S M) where
  add := (· + ·)
  add_assoc f g h := by ext m; exact add_assoc _ _ _
  zero := 0
  zero_add f := by ext m; exact zero_add _
  add_zero f := by ext m; exact add_zero _
  nsmul := nsmulRec
  add_comm f g := by ext m; exact add_comm _ _
  mul := (· * ·)
  left_distrib f g h := by
    ext m
    simp only [coeff_mul, coeff_add, mul_add]
    exact OmegaContinuousSemiring.infSum_add _ _
  right_distrib f g h := by
    ext m
    simp only [coeff_mul, coeff_add, add_mul]
    exact OmegaContinuousSemiring.infSum_add _ _
  zero_mul f := by
    ext m
    simp only [coeff_mul, coeff_zero, zero_mul]
    exact OmegaContinuousSemiring.infSum_zero
  mul_zero f := by
    ext m
    simp only [coeff_mul, coeff_zero, mul_zero]
    exact OmegaContinuousSemiring.infSum_zero
  one := 1
  one_mul f := by
    classical
    ext m
    rw [coeff_mul_eq_double_sum]
    have hstep : ∀ m₁ : M,
        OmegaContinuousSemiring.infSum
          (fun m₂ : M => if m₁ * m₂ = m then (1 : FPS S M).coeff m₁ * f.coeff m₂ else 0) =
        if m₁ = 1 then f.coeff m else 0 := by
      intro m₁
      by_cases h1 : m₁ = 1
      · subst h1
        have : (fun m₂ : M =>
            if 1 * m₂ = m then (1 : FPS S M).coeff 1 * f.coeff m₂ else 0) =
            (fun m₂ : M => if m₂ = m then f.coeff m else 0) := by
          funext m₂
          by_cases hm : m₂ = m
          · subst hm; simp [coeff_one]
          · simp [hm]
        rw [this, OmegaContinuousSemiring.infSum_ite_eq]
        simp
      · have : (fun m₂ : M =>
            if m₁ * m₂ = m then (1 : FPS S M).coeff m₁ * f.coeff m₂ else 0) =
            fun _ => 0 := by
          funext m₂; simp [coeff_one, h1]
        rw [this, OmegaContinuousSemiring.infSum_zero]
        simp [h1]
    simp_rw [hstep]
    exact OmegaContinuousSemiring.infSum_ite_eq 1 (f.coeff m)
  mul_one f := by
    classical
    ext m
    rw [coeff_mul_eq_double_sum]
    have hstep : ∀ m₁ : M,
        OmegaContinuousSemiring.infSum
          (fun m₂ : M => if m₁ * m₂ = m then f.coeff m₁ * (1 : FPS S M).coeff m₂ else 0) =
        if m₁ = m then f.coeff m else 0 := by
      intro m₁
      have : (fun m₂ : M => if m₁ * m₂ = m then f.coeff m₁ * (1 : FPS S M).coeff m₂ else 0) =
          (fun m₂ : M => if m₂ = 1 then (if m₁ = m then f.coeff m else 0) else 0) := by
        funext m₂
        by_cases h2 : m₂ = 1
        · subst h2
          by_cases hm : m₁ = m
          · subst hm; simp [coeff_one]
          · simp [hm]
        · simp [coeff_one, h2]
      rw [this, OmegaContinuousSemiring.infSum_ite_eq]
    simp_rw [hstep]
    exact OmegaContinuousSemiring.infSum_ite_eq m (f.coeff m)
  mul_assoc f g h := by
    classical
    ext m
    let tsum3 : M × M × M → S := fun t =>
      if t.1 * t.2.1 * t.2.2 = m then f.coeff t.1 * g.coeff t.2.1 * h.coeff t.2.2 else 0
    have htriple : OmegaContinuousSemiring.infSum (fun m₁ : M =>
        OmegaContinuousSemiring.infSum (fun m₂ : M =>
          OmegaContinuousSemiring.infSum (fun m₃ : M => tsum3 (m₁, m₂, m₃)))) =
        OmegaContinuousSemiring.infSum tsum3 := by
      have hinner : ∀ m₁ : M,
          OmegaContinuousSemiring.infSum (fun m₂ : M =>
            OmegaContinuousSemiring.infSum (fun m₃ : M => tsum3 (m₁, m₂, m₃))) =
          OmegaContinuousSemiring.infSum (fun p : M × M => tsum3 (m₁, p.1, p.2)) :=
        fun m₁ => OmegaContinuousSemiring.infSum_prod (fun m₂ m₃ => tsum3 (m₁, m₂, m₃))
      simp_rw [hinner]
      exact OmegaContinuousSemiring.infSum_prod (fun m₁ (p : M × M) => tsum3 (m₁, p.1, p.2))
    have hlhs : ((f * g) * h).coeff m = OmegaContinuousSemiring.infSum tsum3 := by
      rw [coeff_mul_eq_double_sum]
      simp_rw [coeff_mul_eq_double_sum]
      have h1 : ∀ m₁₂ : M, OmegaContinuousSemiring.infSum
          (fun m₃ : M =>
            if m₁₂ * m₃ = m then
              OmegaContinuousSemiring.infSum (fun m₁ : M =>
                OmegaContinuousSemiring.infSum (fun m₂ : M =>
                  if m₁ * m₂ = m₁₂ then f.coeff m₁ * g.coeff m₂ else 0)) * h.coeff m₃
            else 0) =
          OmegaContinuousSemiring.infSum (fun m₁ : M =>
            OmegaContinuousSemiring.infSum (fun m₂ : M =>
              OmegaContinuousSemiring.infSum (fun m₃ : M =>
                if m₁ * m₂ = m₁₂ ∧ m₁₂ * m₃ = m then
                  f.coeff m₁ * g.coeff m₂ * h.coeff m₃
                else 0))) := by
        intro m₁₂
        have hstep : ∀ m₃ : M,
            (if m₁₂ * m₃ = m then
              OmegaContinuousSemiring.infSum (fun m₁ : M =>
                OmegaContinuousSemiring.infSum (fun m₂ : M =>
                  if m₁ * m₂ = m₁₂ then f.coeff m₁ * g.coeff m₂ else 0)) * h.coeff m₃
            else 0) =
            OmegaContinuousSemiring.infSum (fun m₁ : M =>
              OmegaContinuousSemiring.infSum (fun m₂ : M =>
                if m₁ * m₂ = m₁₂ ∧ m₁₂ * m₃ = m then
                  f.coeff m₁ * g.coeff m₂ * h.coeff m₃
                else 0)) := by
          intro m₃
          by_cases hm : m₁₂ * m₃ = m
          · simp only [hm, ite_true]
            rw [OmegaContinuousSemiring.infSum_mul]
            congr 1; funext m₁
            rw [OmegaContinuousSemiring.infSum_mul]
            congr 1; funext m₂
            by_cases h12 : m₁ * m₂ = m₁₂ <;> simp [h12]
          · simp only [hm, ite_false, and_false]
            symm
            rw [show (fun _ : M => OmegaContinuousSemiring.infSum (fun _ : M => (0 : S))) =
                fun _ => 0 from funext fun _ => OmegaContinuousSemiring.infSum_zero]
            exact OmegaContinuousSemiring.infSum_zero
        simp_rw [hstep]
        rw [OmegaContinuousSemiring.infSum_comm]
        congr 1; funext m₁
        rw [OmegaContinuousSemiring.infSum_comm]
      simp_rw [h1]
      rw [OmegaContinuousSemiring.infSum_comm]
      have h2 : ∀ m₁ : M,
          OmegaContinuousSemiring.infSum (fun m₁₂ : M =>
            OmegaContinuousSemiring.infSum (fun m₂ : M =>
              OmegaContinuousSemiring.infSum (fun m₃ : M =>
                if m₁ * m₂ = m₁₂ ∧ m₁₂ * m₃ = m then
                  f.coeff m₁ * g.coeff m₂ * h.coeff m₃
                else 0))) =
          OmegaContinuousSemiring.infSum (fun m₂ : M =>
            OmegaContinuousSemiring.infSum (fun m₃ : M => tsum3 (m₁, m₂, m₃))) := by
        intro m₁
        rw [OmegaContinuousSemiring.infSum_comm]
        congr 1; funext m₂
        rw [OmegaContinuousSemiring.infSum_comm]
        congr 1; funext m₃
        have : (fun m₁₂ : M =>
            if m₁ * m₂ = m₁₂ ∧ m₁₂ * m₃ = m then
              f.coeff m₁ * g.coeff m₂ * h.coeff m₃
            else 0) =
            (fun m₁₂ : M => if m₁₂ = m₁ * m₂ then tsum3 (m₁, m₂, m₃) else 0) := by
          funext m₁₂
          by_cases h12 : m₁₂ = m₁ * m₂
          · subst h12; simp [tsum3]
          · have hne : m₁ * m₂ ≠ m₁₂ := Ne.symm h12
            simp [hne, h12]
        rw [this, OmegaContinuousSemiring.infSum_ite_eq]
      simp_rw [h2]
      exact htriple
    have hrhs : (f * (g * h)).coeff m = OmegaContinuousSemiring.infSum tsum3 := by
      rw [coeff_mul_eq_double_sum]
      simp_rw [coeff_mul_eq_double_sum]
      have h1 : ∀ m₁ : M,
          OmegaContinuousSemiring.infSum (fun m₂₃ : M =>
            if m₁ * m₂₃ = m then
              f.coeff m₁ * OmegaContinuousSemiring.infSum (fun m₂ : M =>
                OmegaContinuousSemiring.infSum (fun m₃ : M =>
                  if m₂ * m₃ = m₂₃ then g.coeff m₂ * h.coeff m₃ else 0))
            else 0) =
          OmegaContinuousSemiring.infSum (fun m₂ : M =>
            OmegaContinuousSemiring.infSum (fun m₃ : M => tsum3 (m₁, m₂, m₃))) := by
        intro m₁
        have hstep : ∀ m₂₃ : M,
            (if m₁ * m₂₃ = m then
              f.coeff m₁ * OmegaContinuousSemiring.infSum (fun m₂ : M =>
                OmegaContinuousSemiring.infSum (fun m₃ : M =>
                  if m₂ * m₃ = m₂₃ then g.coeff m₂ * h.coeff m₃ else 0))
            else 0) =
            OmegaContinuousSemiring.infSum (fun m₂ : M =>
              OmegaContinuousSemiring.infSum (fun m₃ : M =>
                if m₂ * m₃ = m₂₃ ∧ m₁ * m₂₃ = m then
                  f.coeff m₁ * g.coeff m₂ * h.coeff m₃
                else 0)) := by
          intro m₂₃
          by_cases hm : m₁ * m₂₃ = m
          · simp only [hm, ite_true]
            rw [OmegaContinuousSemiring.mul_infSum]
            congr 1; funext m₂
            rw [OmegaContinuousSemiring.mul_infSum]
            congr 1; funext m₃
            by_cases h23 : m₂ * m₃ = m₂₃ <;> simp [h23, mul_assoc]
          · simp only [hm, ite_false, and_false]
            symm
            rw [show (fun _ : M => OmegaContinuousSemiring.infSum (fun _ : M => (0 : S))) =
                fun _ => 0 from funext fun _ => OmegaContinuousSemiring.infSum_zero]
            exact OmegaContinuousSemiring.infSum_zero
        simp_rw [hstep]
        rw [OmegaContinuousSemiring.infSum_comm]
        congr 1; funext m₂
        rw [OmegaContinuousSemiring.infSum_comm]
        congr 1; funext m₃
        have : (fun m₂₃ : M =>
            if m₂ * m₃ = m₂₃ ∧ m₁ * m₂₃ = m then
              f.coeff m₁ * g.coeff m₂ * h.coeff m₃
            else 0) =
            (fun m₂₃ : M => if m₂₃ = m₂ * m₃ then tsum3 (m₁, m₂, m₃) else 0) := by
          funext m₂₃
          by_cases h23 : m₂₃ = m₂ * m₃
          · subst h23; simp [tsum3, mul_assoc]
          · have hne : m₂ * m₃ ≠ m₂₃ := Ne.symm h23
            simp [hne, h23]
        rw [this, OmegaContinuousSemiring.infSum_ite_eq]
      simp_rw [h1]
      exact htriple
    exact hlhs.trans hrhs.symm

/-- If `S` is ω-continuous, then so is the formal power series semiring `FPS S M` (Section 2). -/
noncomputable instance instOmegaContinuousSemiring :
    OmegaContinuousSemiring (FPS S M) where
  natLE_antisymm := by
    intro f g ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    ext m
    exact OmegaContinuousSemiring.natLE_antisymm
      ⟨h₁.coeff m, congrArg (fun x => x.coeff m) hh₁⟩
      ⟨h₂.coeff m, congrArg (fun x => x.coeff m) hh₂⟩
  infSum := fun F => ⟨fun m => OmegaContinuousSemiring.infSum (fun i => (F i).coeff m)⟩
  infSum_fintype := by
    intro I _ F
    classical
    ext m
    have hcoeff : ∀ (s : Finset I), (∑ i ∈ s, F i).coeff m = ∑ i ∈ s, (F i).coeff m := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hcoeff Finset.univ]
    exact OmegaContinuousSemiring.infSum_fintype (fun i => (F i).coeff m)
  infSum_partition := by
    intro I J p F
    ext m
    exact OmegaContinuousSemiring.infSum_partition p (fun i => (F i).coeff m)
  mul_infSum := by
    intro I a F
    ext m
    change OmegaContinuousSemiring.infSum
      (fun p : {p : M × M // p.1 * p.2 = m} =>
        a.coeff p.1.1 * OmegaContinuousSemiring.infSum (fun i => (F i).coeff p.1.2)) =
      OmegaContinuousSemiring.infSum (fun i =>
        OmegaContinuousSemiring.infSum
          (fun p : {p : M × M // p.1 * p.2 = m} => a.coeff p.1.1 * (F i).coeff p.1.2))
    simp_rw [OmegaContinuousSemiring.mul_infSum]
    exact OmegaContinuousSemiring.infSum_comm _
  infSum_mul := by
    intro I F a
    ext m
    change OmegaContinuousSemiring.infSum
      (fun p : {p : M × M // p.1 * p.2 = m} =>
        OmegaContinuousSemiring.infSum (fun i => (F i).coeff p.1.1) * a.coeff p.1.2) =
      OmegaContinuousSemiring.infSum (fun i =>
        OmegaContinuousSemiring.infSum
          (fun p : {p : M × M // p.1 * p.2 = m} => (F i).coeff p.1.1 * a.coeff p.1.2))
    simp_rw [OmegaContinuousSemiring.infSum_mul]
    exact OmegaContinuousSemiring.infSum_comm _
  omega_continuous := by
    intro F c hle
    have hpt : ∀ m : M, NatLE (OmegaContinuousSemiring.infSum
        (fun n : ULift.{u} ℕ => (F n.down).coeff m)) (c.coeff m) := by
      intro m
      refine OmegaContinuousSemiring.omega_continuous
        (fun n => (F n).coeff m) (c.coeff m) fun n => ?_
      obtain ⟨d, hd⟩ := hle n
      refine ⟨d.coeff m, ?_⟩
      have hcoeff : ∀ (s : Finset ℕ), (∑ i ∈ s, F i).coeff m = ∑ i ∈ s, (F i).coeff m := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [← hcoeff]
      exact congrArg (fun x => x.coeff m) hd
    choose g hg using hpt
    exact ⟨⟨g⟩, by ext m; exact hg m⟩

end Monoid

end FPS

/-- Mathlib's `MvPowerSeries V ℝ≥0∞` is an ω-continuous semiring with coefficientwise `tsum`. -/
noncomputable instance instOmegaContinuousSemiringMvPowerSeries (V : Type) :
    OmegaContinuousSemiring (MvPowerSeries V ℝ≥0∞) where
  natLE_antisymm := by
    intro f g ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    ext σ
    have h1 : MvPowerSeries.coeff σ f ≤ MvPowerSeries.coeff σ g := by
      have := congrArg (MvPowerSeries.coeff σ) hh₁
      rw [map_add] at this
      exact this ▸ le_self_add
    have h2 : MvPowerSeries.coeff σ g ≤ MvPowerSeries.coeff σ f := by
      have := congrArg (MvPowerSeries.coeff σ) hh₂
      rw [map_add] at this
      exact this ▸ le_self_add
    exact le_antisymm h1 h2
  infSum := fun F => (fun σ => ∑' i, MvPowerSeries.coeff σ (F i) : MvPowerSeries V ℝ≥0∞)
  infSum_fintype := by
    intro I _ F
    ext σ
    change (∑' i, MvPowerSeries.coeff σ (F i)) = MvPowerSeries.coeff σ (∑ i, F i)
    rw [tsum_fintype, map_sum]
  infSum_partition := by
    intro I J p F
    ext σ
    change (∑' j, ∑' i : {i : I // p i = j}, MvPowerSeries.coeff σ (F i.1)) =
      ∑' i, MvPowerSeries.coeff σ (F i)
    exact tsum_fiberwise (fun i => MvPowerSeries.coeff σ (F i)) p
  mul_infSum := by
    intro I a F
    classical
    ext σ
    let Ssum : MvPowerSeries V ℝ≥0∞ := fun τ => ∑' i, MvPowerSeries.coeff τ (F i)
    change MvPowerSeries.coeff σ (a * Ssum) = ∑' i, MvPowerSeries.coeff σ (a * F i)
    rw [MvPowerSeries.coeff_mul]
    have hS : ∀ τ, MvPowerSeries.coeff τ Ssum = ∑' i, MvPowerSeries.coeff τ (F i) := fun _ => rfl
    simp_rw [hS, ← ENNReal.tsum_mul_left, MvPowerSeries.coeff_mul]
    exact OmegaContinuousSemiring.finset_sum_infSum (S := ℝ≥0∞) (Finset.antidiagonal σ)
      (fun x i => MvPowerSeries.coeff x.1 a * MvPowerSeries.coeff x.2 (F i))
  infSum_mul := by
    intro I F a
    classical
    ext σ
    let Ssum : MvPowerSeries V ℝ≥0∞ := fun τ => ∑' i, MvPowerSeries.coeff τ (F i)
    change MvPowerSeries.coeff σ (Ssum * a) = ∑' i, MvPowerSeries.coeff σ (F i * a)
    rw [MvPowerSeries.coeff_mul]
    have hS : ∀ τ, MvPowerSeries.coeff τ Ssum = ∑' i, MvPowerSeries.coeff τ (F i) := fun _ => rfl
    simp_rw [hS, ← ENNReal.tsum_mul_right, MvPowerSeries.coeff_mul]
    exact OmegaContinuousSemiring.finset_sum_infSum (S := ℝ≥0∞) (Finset.antidiagonal σ)
      (fun x i => MvPowerSeries.coeff x.1 (F i) * MvPowerSeries.coeff x.2 a)
  omega_continuous := by
    intro F c hle
    have hpt : ∀ σ : V →₀ ℕ,
        (∑' n : ULift.{0} ℕ, MvPowerSeries.coeff σ (F n.down)) ≤ MvPowerSeries.coeff σ c := by
      intro σ
      have heq : (∑' n : ULift.{0} ℕ, MvPowerSeries.coeff σ (F n.down)) =
          ∑' n : ℕ, MvPowerSeries.coeff σ (F n) :=
        Equiv.tsum_eq Equiv.ulift (fun n => MvPowerSeries.coeff σ (F n))
      rw [heq, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun n => ?_
      cases n with
      | zero => simp
      | succ k =>
        obtain ⟨d, hd⟩ := hle k
        have := congrArg (MvPowerSeries.coeff σ) hd
        rw [map_add, map_sum] at this
        exact this ▸ le_self_add
    choose g hg using fun σ => exists_add_of_le (hpt σ)
    refine ⟨(g : MvPowerSeries V ℝ≥0∞), ?_⟩
    ext σ
    change (∑' n : ULift.{0} ℕ, MvPowerSeries.coeff σ (F n.down)) + g σ = MvPowerSeries.coeff σ c
    exact (hg σ).symm

@[simp] theorem coeff_infSum_mvPowerSeries {V I : Type} (F : I → MvPowerSeries V ℝ≥0∞)
    (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (OmegaContinuousSemiring.infSum F) =
      ∑' i, MvPowerSeries.coeff σ (F i) := by
  rfl

@[simp] theorem coeff_natInfSum_mvPowerSeries {V : Type} (F : ℕ → MvPowerSeries V ℝ≥0∞)
    (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (OmegaContinuousSemiring.natInfSum F) =
      ∑' n : ℕ, MvPowerSeries.coeff σ (F n) := by
  unfold OmegaContinuousSemiring.natInfSum
  rw [coeff_infSum_mvPowerSeries]
  exact Equiv.tsum_eq Equiv.ulift (fun n => MvPowerSeries.coeff σ (F n))

@[simp] theorem infSum_ennreal {I : Type} (f : I → ℝ≥0∞) :
    OmegaContinuousSemiring.infSum f = ∑' i, f i := by
  rfl

@[simp] theorem natInfSum_ennreal (f : ℕ → ℝ≥0∞) :
    OmegaContinuousSemiring.natInfSum f = ∑' n : ℕ, f n := by
  unfold OmegaContinuousSemiring.natInfSum
  rw [infSum_ennreal]
  exact Equiv.tsum_eq Equiv.ulift f

theorem FPS.coeff_infSum {S M I : Type u} [OmegaContinuousSemiring S] [Monoid M]
    (F : I → FPS S M) (m : M) :
    (OmegaContinuousSemiring.infSum F).coeff m =
      OmegaContinuousSemiring.infSum (fun i => (F i).coeff m) := by
  rfl

theorem FPS.coeff_natInfSum {S M : Type u} [OmegaContinuousSemiring S] [Monoid M]
    (F : ℕ → FPS S M) (m : M) :
    (OmegaContinuousSemiring.natInfSum F).coeff m =
      OmegaContinuousSemiring.natInfSum (fun n => (F n).coeff m) := by
  rfl

/-! ### Example 1 (`ex:fps`): Isomorphisms with `Language V` and `MvPowerSeries V ℝ≥0∞` -/

/-- Example 1 (`ex:fps`, part 1): `𝔹⟪V*⟫` is ring-isomorphic to the semiring of formal languages
`Language V = 2^(V*)`. -/
noncomputable def fpsBoolEquivLanguage (V : Type) :
    FPS BoolSemiring (FreeMonoid V) ≃+* Language V where
  toFun f := {w : List V | (f.coeff (FreeMonoid.ofList w)).val = true}
  invFun L := ⟨fun w => by classical exact ⟨decide (FreeMonoid.toList w ∈ L)⟩⟩
  left_inv f := by
    classical
    ext w
    dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact Iff.rfl
  right_inv L := by
    classical
    ext w
    dsimp only
    simp only [decide_eq_true_eq]
    rfl
  map_add' f g := by
    ext w
    let L₁ : Language V := {u : List V | (f.coeff (FreeMonoid.ofList u)).val = true}
    let L₂ : Language V := {u : List V | (g.coeff (FreeMonoid.ofList u)).val = true}
    change ((f.coeff (FreeMonoid.ofList w)).val || (g.coeff (FreeMonoid.ofList w)).val) = true ↔
      w ∈ L₁ + L₂
    rw [Bool.or_eq_true, Language.mem_add]
    rfl
  map_mul' f g := by
    classical
    ext w
    let L₁ : Language V := {u : List V | (f.coeff (FreeMonoid.ofList u)).val = true}
    let L₂ : Language V := {u : List V | (g.coeff (FreeMonoid.ofList u)).val = true}
    change (boolInfSum (fun p : {p : FreeMonoid V × FreeMonoid V //
        p.1 * p.2 = FreeMonoid.ofList w} => f.coeff p.1.1 * g.coeff p.1.2)).val = true ↔
      w ∈ L₁ * L₂
    rw [boolInfSum_val_eq_true, Language.mem_mul]
    constructor
    · rintro ⟨⟨⟨u, v⟩, huv⟩, hfg⟩
      rw [BoolSemiring.mul_val, Bool.and_eq_true] at hfg
      refine ⟨FreeMonoid.toList u, hfg.1, FreeMonoid.toList v, hfg.2, ?_⟩
      have := congrArg FreeMonoid.toList huv
      simpa using this
    · rintro ⟨u, hu, v, hv, rfl⟩
      refine ⟨⟨(FreeMonoid.ofList u, FreeMonoid.ofList v), rfl⟩, ?_⟩
      rw [BoolSemiring.mul_val, Bool.and_eq_true]
      exact ⟨hu, hv⟩

/-- Example 1 (`ex:fps`, part 2): `ℝ₊^∞⟪ℕ^V⟫` is ring-isomorphic to Mathlib's
`MvPowerSeries V ℝ≥0∞`. -/
noncomputable def fpsENNRealEquivMvPowerSeries (V : Type) :
    FPS ℝ≥0∞ (Multiplicative (V →₀ ℕ)) ≃+* MvPowerSeries V ℝ≥0∞ where
  toFun f := (fun σ => f.coeff (Multiplicative.ofAdd σ) : MvPowerSeries V ℝ≥0∞)
  invFun g := ⟨fun σ => MvPowerSeries.coeff (Multiplicative.toAdd σ) g⟩
  left_inv f := by ext σ; rfl
  right_inv g := by ext σ; rfl
  map_add' f g := by ext σ; rfl
  map_mul' f g := by
    classical
    ext σ
    let F : MvPowerSeries V ℝ≥0∞ := fun τ => f.coeff (Multiplicative.ofAdd τ)
    let G : MvPowerSeries V ℝ≥0∞ := fun τ => g.coeff (Multiplicative.ofAdd τ)
    change OmegaContinuousSemiring.infSum
        (fun p : {p : Multiplicative (V →₀ ℕ) × Multiplicative (V →₀ ℕ) //
          p.1 * p.2 = Multiplicative.ofAdd σ} => f.coeff p.1.1 * g.coeff p.1.2) =
      MvPowerSeries.coeff σ (F * G)
    rw [infSum_ennreal, MvPowerSeries.coeff_mul]
    let e : {p : (V →₀ ℕ) × (V →₀ ℕ) // p ∈ Finset.antidiagonal σ} ≃
        {p : Multiplicative (V →₀ ℕ) × Multiplicative (V →₀ ℕ) //
          p.1 * p.2 = Multiplicative.ofAdd σ} :=
      { toFun := fun ⟨p, hp⟩ =>
          ⟨(Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2), by
            rw [← ofAdd_add, Finset.mem_antidiagonal.mp hp]⟩
        invFun := fun ⟨p, hp⟩ =>
          ⟨(Multiplicative.toAdd p.1, Multiplicative.toAdd p.2), by
            rw [Finset.mem_antidiagonal]
            have := congrArg Multiplicative.toAdd hp
            simpa using this⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [← Equiv.tsum_eq e, tsum_fintype,
      ← Finset.sum_coe_sort (Finset.antidiagonal σ)
        (fun p => MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G)]
    rfl

/-! ### Definition 1: Weighted Automata over ω-Continuous Semirings -/

/-- Matrix Kleene star `M* = ∑_{n ∈ ℕ} M^n` over an ω-continuous semiring `S` (Section 2). -/
def matStar {S : Type u} [OmegaContinuousSemiring S] {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q S) : Matrix Q Q S :=
  fun q r => OmegaContinuousSemiring.natInfSum fun n => (M ^ n) q r

theorem matStar_apply {S : Type u} [OmegaContinuousSemiring S] {Q : Type*} [Fintype Q]
    [DecidableEq Q] (M : Matrix Q Q S) (q r : Q) :
    matStar M q r = OmegaContinuousSemiring.natInfSum fun n => (M ^ n) q r := by
  rfl

/-- `M* = 1 + M * M*` in any ω-continuous semiring (Kuich 1997). -/
theorem matStar_eq_one_add_mul {S : Type u} [OmegaContinuousSemiring S]
    {Q : Type*} [Fintype Q] [DecidableEq Q] (M : Matrix Q Q S) :
    matStar M = 1 + M * matStar M := by
  ext q r
  change OmegaContinuousSemiring.natInfSum (fun n => (M ^ n) q r) =
    (1 : Matrix Q Q S) q r +
      ∑ u : Q, M q u * OmegaContinuousSemiring.natInfSum (fun n => (M ^ n) u r)
  rw [OmegaContinuousSemiring.natInfSum_eq_zero_add_succ]
  congr 1
  simp only [pow_succ', Matrix.mul_apply, OmegaContinuousSemiring.natInfSum]
  simp_rw [OmegaContinuousSemiring.mul_infSum]
  exact (OmegaContinuousSemiring.finset_sum_infSum Finset.univ
    (fun u (n : ULift.{u} ℕ) => M q u * (M ^ n.down) u r)).symm

/-- Definition 1 (`WeightedAutomaton`, Kuich 1997; `main.tex:580-586`): an `S'`-automaton over an
ω-continuous semiring `S` with nonempty finite state set `Q`. -/
@[ext]
structure WeightedAutomaton (S : Type u) [OmegaContinuousSemiring S] (S' : Set S)
    (Q : Type v) [Fintype Q] where
  /-- Nonemptiness witness for the finite state set `Q`. -/
  nonempty : Nonempty Q
  /-- Transition matrix `M ∈ (S')^{Q × Q}`. -/
  trans : Matrix Q Q S
  /-- Initial weight vector `I ∈ (S')^{1 × Q}`. -/
  init : Q → S
  /-- Final weight vector `F ∈ (S')^{Q × 1}`. -/
  final : Q → S
  /-- All transition weights lie in `S'`. -/
  trans_mem : ∀ q r, trans q r ∈ S'
  /-- All initial weights lie in `S'`. -/
  init_mem : ∀ q, init q ∈ S'
  /-- All final weights lie in `S'`. -/
  final_mem : ∀ q, final q ∈ S'

namespace WeightedAutomaton

variable {S : Type u} [OmegaContinuousSemiring S] {S' : Set S}
  {Q : Type v} [Fintype Q]

/-- Behavior `‖𝒜‖ = I M* F ∈ S` of a weighted automaton (Section 2). -/
noncomputable def behavior (A : WeightedAutomaton S S' Q) : S := by
  classical
  exact ∑ q : Q, ∑ r : Q, A.init q * matStar A.trans q r * A.final r

/-- Explicit sum formula for `A.behavior` with an arbitrary `DecidableEq Q` instance. -/
theorem behavior_eq_sum [DecidableEq Q] (A : WeightedAutomaton S S' Q) :
    A.behavior = ∑ q : Q, ∑ r : Q, A.init q * matStar A.trans q r * A.final r := by
  have hmat : ∀ q r, @matStar S _ Q _ (Classical.decEq Q) A.trans q r =
      matStar A.trans q r := fun _ _ => by congr 1
  unfold behavior
  simp_rw [hmat]

/-- Expansion of `behavior` as the infinite sum over path lengths `n ∈ ℕ` of `I M^n F`. -/
theorem behavior_eq_natInfSum [DecidableEq Q] (A : WeightedAutomaton S S' Q) :
    A.behavior =
      OmegaContinuousSemiring.natInfSum fun n =>
        ∑ q : Q, ∑ r : Q, A.init q * (A.trans ^ n) q r * A.final r := by
  rw [behavior_eq_sum A]
  unfold matStar OmegaContinuousSemiring.natInfSum
  simp_rw [OmegaContinuousSemiring.mul_infSum, OmegaContinuousSemiring.infSum_mul,
    OmegaContinuousSemiring.finset_sum_infSum]

/-- Normalization of a weighted automaton over an FPS semiring `FPS S M` (`main.tex:604`):
every initial and final weight has support contained in `{1}`. -/
def IsNormalizedFPS {M : Type u} [Monoid M] {S' : Set (FPS S M)}
    (A : WeightedAutomaton (FPS S M) S' Q) : Prop :=
  ∀ q : Q, ∀ m : M, m ≠ 1 → (A.init q).coeff m = 0 ∧ (A.final q).coeff m = 0

end WeightedAutomaton

end Papers.arxiv_2509_15074
