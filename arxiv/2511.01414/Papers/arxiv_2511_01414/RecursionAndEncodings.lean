module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelos Gkekas, Nikos A. Mitsiou, Ioannis
   Souldatos, George K. Karagiannidis, "On the Computability of Finding Capacity-Achieving
   Codes", arXiv:2511.01414 (v2), https://arxiv.org/abs/2511.01414v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.RE
public import PaperLib.Computability.Primrec.Arithmetic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.PartrecBasis
import Mathlib.Data.Nat.Prime.Nth
import TauCeti.Computability.Primrec.List

/-!
# Primitive and $\mu$-Recursive Tuple Functions and Sequence Encodings

This module formalizes the recursion-theoretic framework of Gkekas, Mitsiou, Souldatos, and
Karagiannidis (`arXiv:2511.01414v2`) under standard Lean axioms: $n$-ary partial functions,
composition, primitive recursion, unbounded minimization, primitive recursive and $\mu$-recursive
functions and relations, their equivalence with Mathlib's `Primrec`, `Partrec`, `PrimrecPred`, and
`ComputablePred`, closure properties under arithmetic, case splits, bounded minimization, Boolean
connectives, bounded quantifiers, and relation minimization, and primitive recursive sequence
encodings instantiated by the classical prime-power Gödel numbering.

## Main declarations

- `PartFn`, `partDom`, `IsTotalPartFn`, `partCompAux`, `partComp`, `partPrecAux`, `partPrec`,
  `partMin`, `partMinZero`: $n$-ary partial functions, composition, primitive recursion, and
  unbounded minimization.
- `constPartFn`, `projPartFn`, `succPartFn`, `IsPrimrecTuple`, `IsMuRecTuple`,
  `isPrimrecTuple_iff_primrec`, `isMuRecTuple_iff_partrec`: basic functions, recursive tuple
  classes, totality, and Mathlib equivalences.
- `relCharFn`, `IsPrimrecRel`, `IsMuRecRel`, `isPrimrecRel_iff_primrecPred`,
  `isMuRecRel_iff_computablePred`: recursive relations and Mathlib predicate equivalences.
- `isPrimrecTuple_add`, `isPrimrecTuple_mul`, `isPrimrecTuple_pow`, `isPrimrecTuple_dotSub`,
  `isPrimrecTuple_cases`, `isMuRecTuple_cases`, `boundedMinRel`, `isPrimrecTuple_boundedMinRel`,
  `isMuRecTuple_boundedMinRel`, `isPrimrecRel_eq`, `isPrimrecRel_le`, `isPrimrecRel_ge`,
  `isPrimrecRel_lt`, `isPrimrecRel_gt`, `IsPrimrecRel.and`, `IsPrimrecRel.or`, `IsPrimrecRel.imp`,
  `IsPrimrecRel.not`, `IsPrimrecRel.forall_le`, `IsPrimrecRel.exists_le` (and `IsMuRecRel`),
  `partMinRel`, `partMinRelZero`, `isMuRecTuple_partMinRel`: closure properties.
- `PrimrecEncoding`, `PrimrecEncoding.concat`, `classicalPrimeEncoding`: axiomatic sequence
  encodings, concatenation closure, and prime-power encoding instance.

## Source correspondence (`main.tex`, Section III.A)

- Def. 1–4: `PartFn`, `partDom`, `IsTotalPartFn`, `partCompAux`,
  `partComp`, `mem_partComp_iff`, `partComp_dom_iff`, `partComp_some`, `partPrecAux`, `partPrec`,
  `partPrec_zero`, `partPrec_succ`, `partPrec_zero_dom_iff`, `partPrec_succ_dom_iff`,
  `partPrec_unique`, `partMin`, `partMinZero`, `mem_partMin_iff`, `partMin_dom_iff`,
  `mem_partMinZero_iff`.
- Def. 5–7: `constPartFn`, `projPartFn`, `succPartFn`, `IsPrimrecTuple`, `IsMuRecTuple`,
  `IsPrimrecTuple.isMuRecTuple`, `IsPrimrecTuple.isTotal`, `isPrimrecTuple_iff_primrec`,
  `isMuRecTuple_iff_partrec`, `relCharFn`, `IsPrimrecRel`, `IsMuRecRel`,
  `isPrimrecRel_iff_primrecPred`, `isMuRecRel_iff_computablePred`.
- Def. 8 & Eq. (9): `PrimrecEncoding`, `PrimrecEncoding.proj₂`, `PrimrecEncoding.proj₃`,
  `classicalPrimeEncoding`, `classicalPrimeEncoding_empty`,
  `classicalPrimeEncoding_encodeSeq_cons`, `classicalPrimeEncoding_encodeSeq_ofFn`.
- Lemmata 1–3: `isPrimrecTuple_add`, `isPrimrecTuple_mul`, `isPrimrecTuple_pow`,
  `isPrimrecTuple_dotSub`, `isPrimrecTuple_cases`, `isMuRecTuple_cases`, `boundedMinRel`,
  `isPrimrecTuple_boundedMinRel`, `isMuRecTuple_boundedMinRel`.
- Lemmata 4–6: `isPrimrecRel_eq`, `isPrimrecRel_le`, `isPrimrecRel_ge`, `isPrimrecRel_lt`,
  `isPrimrecRel_gt`, `IsPrimrecRel.and`/`.or`/`.imp`/`.not`/`.forall_le`/`.exists_le`,
  `IsMuRecRel.and`/`.or`/`.imp`/`.not`/`.forall_le`/`.exists_le`.
- Lemmata 7–8: `partMinRel`, `partMinRelZero`, `isMuRecTuple_partMinRel`, `PrimrecEncoding.concat`,
  `PrimrecEncoding.primrec₂_concat`, `PrimrecEncoding.concat_encodeSeq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_01414

/-! ### Partial functions, composition, primitive recursion, and minimization -/

/-- An `n`-ary partial function from `ℕ^n` to `ℕ`. -/
abbrev PartFn (n : ℕ) := (Fin n → ℕ) →. ℕ

/-- The domain of an `n`-ary partial function `f : PartFn n`. -/
def partDom {n : ℕ} (f : PartFn n) : Set (Fin n → ℕ) := {x | (f x).Dom}

/-- Definitional unfolding of `partDom`. -/
theorem partDom_def {n : ℕ} (f : PartFn n) : partDom f = {x | (f x).Dom} := rfl

/-- Membership in `partDom f` is equivalent to `(f x).Dom`. -/
@[simp, grind =]
theorem mem_partDom_iff {n : ℕ} (f : PartFn n) (x : Fin n → ℕ) :
    x ∈ partDom f ↔ (f x).Dom := Iff.rfl

/-- A partial function `f : PartFn n` is total when `(f x).Dom` holds for every input `x`. -/
def IsTotalPartFn {n : ℕ} (f : PartFn n) : Prop := ∀ x, (f x).Dom

/-- Definitional unfolding of `IsTotalPartFn`. -/
theorem isTotalPartFn_def {n : ℕ} (f : PartFn n) : IsTotalPartFn f ↔ ∀ x, (f x).Dom := Iff.rfl

/-- A partial function is total if and only if its domain is the universal set. -/
theorem isTotalPartFn_iff_partDom_eq_univ {n : ℕ} (f : PartFn n) :
    IsTotalPartFn f ↔ partDom f = Set.univ := by
  simp [IsTotalPartFn, partDom, Set.eq_univ_iff_forall]

/-- Auxiliary operation sequencing `k` partial natural numbers into a partial `k`-tuple. -/
def partCompAux : ∀ (k : ℕ), (Fin k → Part ℕ) → Part (Fin k → ℕ)
  | 0, _ => Part.some Fin.elim0
  | k + 1, ps =>
    (ps 0).bind fun c₀ ↦ (partCompAux k fun i ↦ ps i.succ).map fun cs ↦ Fin.cons c₀ cs

/-- Membership in `partCompAux k ps` holds iff each coordinate `c i` belongs to `ps i`. -/
@[simp, grind =]
theorem mem_partCompAux_iff :
    ∀ (k : ℕ) (ps : Fin k → Part ℕ) (c : Fin k → ℕ), c ∈ partCompAux k ps ↔ ∀ i, c i ∈ ps i
  | 0, ps, c => by
    simp only [partCompAux, Part.mem_some_iff]
    exact ⟨fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim _ _⟩
  | k + 1, ps, c => by
    simp only [partCompAux, Part.mem_bind_iff, Part.mem_map_iff, mem_partCompAux_iff k]
    constructor
    · rintro ⟨c₀, hc₀, cs, hcs, rfl⟩ i; exact Fin.cases hc₀ hcs i
    · intro h; exact ⟨c 0, h 0, Fin.tail c, fun j ↦ h j.succ, Fin.cons_self_tail c⟩

/-- Evaluating `partCompAux` on total components `fun i ↦ Part.some (g i)` yields `Part.some g`. -/
theorem partCompAux_some (k : ℕ) (g : Fin k → ℕ) :
    partCompAux k (fun i ↦ Part.some (g i)) = Part.some g := by
  ext c; simp only [mem_partCompAux_iff, Part.mem_some_iff]
  exact ⟨fun h ↦ funext h, fun h i ↦ by rw [h]⟩

/-- Composition of an `m`-ary partial function `f` with `m` `n`-ary partial functions `g`. -/
def partComp {m n : ℕ} (f : PartFn m) (g : Fin m → PartFn n) : PartFn n :=
  fun x ↦ (partCompAux m fun i ↦ g i x).bind fun c ↦ f c

/-- Definitional unfolding of `partComp`. -/
theorem partComp_def {m n : ℕ} (f : PartFn m) (g : Fin m → PartFn n) (x : Fin n → ℕ) :
    partComp f g x = (partCompAux m fun i ↦ g i x).bind fun c ↦ f c := rfl

/-- An output `y` belongs to `partComp f g x` if and only if every `g i x` evaluates to some `c i`
and `y ∈ f c`. -/
@[simp, grind =]
theorem mem_partComp_iff {m n : ℕ} (f : PartFn m) (g : Fin m → PartFn n)
    (x : Fin n → ℕ) (y : ℕ) :
    y ∈ partComp f g x ↔ ∃ c : Fin m → ℕ, (∀ i, c i ∈ g i x) ∧ y ∈ f c := by
  simp only [partComp, Part.mem_bind_iff, mem_partCompAux_iff]

/-- Domain characterization for `partComp f g`. -/
theorem partComp_dom_iff {m n : ℕ} (f : PartFn m) (g : Fin m → PartFn n) (x : Fin n → ℕ) :
    (partComp f g x).Dom ↔ ∃ c : Fin m → ℕ, (∀ i, c i ∈ g i x) ∧ (f c).Dom := by
  simp only [Part.dom_iff_mem, mem_partComp_iff]
  exact ⟨fun ⟨y, c, hc, hy⟩ ↦ ⟨c, hc, y, hy⟩, fun ⟨c, hc, y, hy⟩ ↦ ⟨y, c, hc, hy⟩⟩

/-- Composition of a partial function with total inner functions evaluates directly at the tuple of
inner values. -/
theorem partComp_some_right {m n : ℕ} (f : PartFn m) (g : Fin m → (Fin n → ℕ) → ℕ)
    (x : Fin n → ℕ) : partComp f (fun i y ↦ Part.some (g i y)) x = f (fun i ↦ g i x) := by
  simp only [partComp, partCompAux_some, Part.bind_some]

/-- Composition of total functions wrapped in `Part.some` evaluates to `Part.some` of the
classical composition. -/
theorem partComp_some {m n : ℕ} (f : (Fin m → ℕ) → ℕ) (g : Fin m → (Fin n → ℕ) → ℕ)
    (x : Fin n → ℕ) :
    partComp (fun c ↦ Part.some (f c)) (fun i y ↦ Part.some (g i y)) x =
      Part.some (f fun i ↦ g i x) :=
  partComp_some_right (fun c ↦ Part.some (f c)) g x

/-- Auxiliary recursion along `y : ℕ` for primitive recursion of partial functions. -/
def partPrecAux {n : ℕ} (g : PartFn n) (h : PartFn (n + 2)) (y : ℕ) (x : Fin n → ℕ) : Part ℕ :=
  Nat.rec (g x) (fun k IH ↦ IH.bind fun c ↦ h (Fin.cons c (Fin.cons k x))) y

/-- Primitive recursion on partial functions: given base `g : PartFn n` and step
`h : PartFn (n + 2)`, `partPrec g h : PartFn (n + 1)` recurses on its leading coordinate. -/
def partPrec {n : ℕ} (g : PartFn n) (h : PartFn (n + 2)) : PartFn (n + 1) :=
  fun args ↦ partPrecAux g h (args 0) (Fin.tail args)

/-- Definitional unfolding of `partPrec`. -/
theorem partPrec_def {n : ℕ} (g : PartFn n) (h : PartFn (n + 2)) (args : Fin (n + 1) → ℕ) :
    partPrec g h args = partPrecAux g h (args 0) (Fin.tail args) := rfl

/-- Base equation `partPrec g h (0, x) = g x` for primitive recursion on partial functions. -/
@[simp, grind =]
theorem partPrec_zero {n : ℕ} (g : PartFn n) (h : PartFn (n + 2)) (x : Fin n → ℕ) :
    partPrec g h (Fin.cons 0 x) = g x := by simp [partPrec, partPrecAux]

/-- Step equation `partPrec g h (y + 1, x) = partPrec g h (y, x) >>= fun c ↦ h (c, y, x)`. -/
@[simp, grind =]
theorem partPrec_succ {n : ℕ} (g : PartFn n) (h : PartFn (n + 2)) (y : ℕ) (x : Fin n → ℕ) :
    partPrec g h (Fin.cons (y + 1) x) =
      (partPrec g h (Fin.cons y x)).bind fun c ↦ h (Fin.cons c (Fin.cons y x)) := by
  simp [partPrec, partPrecAux]

/-- Convergence of `partPrec g h` at `(0, x)` is equivalent to convergence of `g x`. -/
theorem partPrec_zero_dom_iff {n : ℕ} (g : PartFn n) (h : PartFn (n + 2)) (x : Fin n → ℕ) :
    (partPrec g h (Fin.cons 0 x)).Dom ↔ (g x).Dom := by simp

/-- Convergence of `partPrec g h` at `(y + 1, x)` is equivalent to `partPrec g h (y, x)` evaluating
to some `c` at which `h (c, y, x)` converges. -/
theorem partPrec_succ_dom_iff {n : ℕ} (g : PartFn n) (h : PartFn (n + 2)) (y : ℕ) (x : Fin n → ℕ) :
    (partPrec g h (Fin.cons (y + 1) x)).Dom ↔
      ∃ c, c ∈ partPrec g h (Fin.cons y x) ∧ (h (Fin.cons c (Fin.cons y x))).Dom := by
  simp only [partPrec_succ, Part.dom_iff_mem, Part.mem_bind_iff]
  exact ⟨fun ⟨y', c, hc, hy'⟩ ↦ ⟨c, hc, y', hy'⟩, fun ⟨c, hc, y', hy'⟩ ↦ ⟨y', c, hc, hy'⟩⟩

/-- Primitive recursion on total functions wrapped in `Part.some` evaluates to `Part.some` of
`Nat.rec`. -/
theorem partPrec_some {n : ℕ} (g₀ : (Fin n → ℕ) → ℕ) (h₀ : (Fin (n + 2) → ℕ) → ℕ)
    (args : Fin (n + 1) → ℕ) :
    partPrec (fun x ↦ Part.some (g₀ x)) (fun z ↦ Part.some (h₀ z)) args =
      Part.some (Nat.rec (g₀ (Fin.tail args))
        (fun k IH ↦ h₀ (Fin.cons IH (Fin.cons k (Fin.tail args)))) (args 0)) := by
  dsimp only [partPrec, partPrecAux]
  induction args 0 with | zero => rfl | succ k ih => simp [ih]

/-- Uniqueness of the partial function defined by primitive recursion from `g` and `h`. -/
theorem partPrec_unique {n : ℕ} (g : PartFn n) (h : PartFn (n + 2)) (f : PartFn (n + 1))
    (h0 : ∀ x, f (Fin.cons 0 x) = g x)
    (hs : ∀ y x,
      f (Fin.cons (y + 1) x) = (f (Fin.cons y x)).bind fun c ↦ h (Fin.cons c (Fin.cons y x))) :
    f = partPrec g h := by
  funext args; rw [← Fin.cons_self_tail args]; generalize Fin.tail args = x
  induction args 0 with | zero => rw [h0, partPrec_zero] | succ y ih => rw [hs, ih, partPrec_succ]

/-- Unbounded minimization `μ i ≥ x : (g(i, ȳ) = 0)` on `g : PartFn (n + 1)`. -/
def partMin {n : ℕ} (g : PartFn (n + 1)) : PartFn (n + 1) :=
  fun args ↦
    (Nat.rfind fun k ↦
      (fun v ↦ decide (v = 0)) <$> g (Fin.cons (args 0 + k) (Fin.tail args))).map (· + args 0)

/-- Unbounded minimization starting at zero: `μ i : (g(i, ȳ) = 0)`. -/
def partMinZero {n : ℕ} (g : PartFn (n + 1)) : PartFn n := fun y ↦ partMin g (Fin.cons 0 y)

/-- Definitional unfolding of `partMin`. -/
theorem partMin_def {n : ℕ} (g : PartFn (n + 1)) (args : Fin (n + 1) → ℕ) :
    partMin g args =
      (Nat.rfind fun k ↦
        (fun v ↦ decide (v = 0)) <$> g (Fin.cons (args 0 + k) (Fin.tail args))).map (· + args 0) :=
  rfl

/-- Definitional unfolding of `partMinZero`. -/
theorem partMinZero_def {n : ℕ} (g : PartFn (n + 1)) (y : Fin n → ℕ) :
    partMinZero g y = partMin g (Fin.cons 0 y) := rfl

private lemma mem_rfind_part (p : ℕ → Part Bool) (k : ℕ) :
    k ∈ Nat.rfind p ↔ true ∈ p k ∧ ∀ {m : ℕ}, m < k → false ∈ p m := @Nat.mem_rfind p k

/-- Characterization of outputs belonging to `partMin g (Fin.cons x y)`. -/
@[simp, grind =]
theorem mem_partMin_iff {n : ℕ} (g : PartFn (n + 1)) (x : ℕ) (y : Fin n → ℕ) (i : ℕ) :
    i ∈ partMin g (Fin.cons x y) ↔
      x ≤ i ∧ 0 ∈ g (Fin.cons i y) ∧ ∀ j, x ≤ j → j < i → ∃ v ≠ 0, v ∈ g (Fin.cons j y) := by
  rw [partMin_def, Part.mem_map_iff]
  simp only [Fin.cons_zero, Fin.tail_cons, mem_rfind_part, Part.map_eq_map, Part.mem_map_iff,
    decide_eq_true_eq, exists_eq_right, decide_eq_false_iff_not]
  constructor
  · rintro ⟨k, ⟨h0, hlt⟩, rfl⟩
    refine ⟨Nat.le_add_left x k, by simpa [Nat.add_comm] using h0, fun j hxj hji ↦ ?_⟩
    obtain ⟨v, hv, hne⟩ := hlt (m := j - x) (by omega)
    exact ⟨v, hne, by simpa [Nat.add_sub_of_le hxj] using hv⟩
  · rintro ⟨hxi, h0, hlt⟩
    refine ⟨i - x, ⟨by simpa [Nat.add_sub_of_le hxi] using h0, fun {m} hm ↦ ?_⟩,
      Nat.sub_add_cancel hxi⟩
    obtain ⟨v, hne, hv⟩ := hlt (x + m) (Nat.le_add_right x m) (by omega)
    exact ⟨v, hv, hne⟩

/-- Domain characterization for `partMin g (Fin.cons x y)`. -/
theorem partMin_dom_iff {n : ℕ} (g : PartFn (n + 1)) (x : ℕ) (y : Fin n → ℕ) :
    (partMin g (Fin.cons x y)).Dom ↔
      ∃ i ≥ x, 0 ∈ g (Fin.cons i y) ∧ ∀ j, x ≤ j → j < i → ∃ v ≠ 0, v ∈ g (Fin.cons j y) := by
  simp [Part.dom_iff_mem, mem_partMin_iff]

/-- Characterization of outputs belonging to `partMinZero g y`. -/
@[simp, grind =]
theorem mem_partMinZero_iff {n : ℕ} (g : PartFn (n + 1)) (y : Fin n → ℕ) (i : ℕ) :
    i ∈ partMinZero g y ↔ 0 ∈ g (Fin.cons i y) ∧ ∀ j < i, ∃ v ≠ 0, v ∈ g (Fin.cons j y) := by
  simp [partMinZero, mem_partMin_iff]

/-! ### Basic functions, primitive recursive tuples, and $\mu$-recursive tuples -/

/-- The `n`-ary constant partial function returning `k`. -/
def constPartFn (n k : ℕ) : PartFn n := fun _ ↦ Part.some k

/-- The `i`-th `n`-ary projection partial function. -/
def projPartFn (n : ℕ) (i : Fin n) : PartFn n := fun x ↦ Part.some (x i)

/-- The unary successor partial function `x ↦ x₀ + 1`. -/
def succPartFn : PartFn 1 := fun x ↦ Part.some (x 0 + 1)

/-- Inductive characterization of primitive recursive `n`-ary partial functions. -/
inductive IsPrimrecTuple : ∀ {n : ℕ}, PartFn n → Prop
  | const (n k : ℕ) : IsPrimrecTuple (constPartFn n k)
  | proj (n : ℕ) (i : Fin n) : IsPrimrecTuple (projPartFn n i)
  | succ : IsPrimrecTuple succPartFn
  | comp {m n : ℕ} {f : PartFn m} {g : Fin m → PartFn n} :
      IsPrimrecTuple f → (∀ i, IsPrimrecTuple (g i)) → IsPrimrecTuple (partComp f g)
  | prec {n : ℕ} {g : PartFn n} {h : PartFn (n + 2)} :
      IsPrimrecTuple g → IsPrimrecTuple h → IsPrimrecTuple (partPrec g h)
  | of_eq {n : ℕ} {f g : PartFn n} :
      IsPrimrecTuple f → (∀ x, f x = g x) → IsPrimrecTuple g

/-- Inductive characterization of `μ`-recursive `n`-ary partial functions. -/
inductive IsMuRecTuple : ∀ {n : ℕ}, PartFn n → Prop
  | const (n k : ℕ) : IsMuRecTuple (constPartFn n k)
  | proj (n : ℕ) (i : Fin n) : IsMuRecTuple (projPartFn n i)
  | succ : IsMuRecTuple succPartFn
  | comp {m n : ℕ} {f : PartFn m} {g : Fin m → PartFn n} :
      IsMuRecTuple f → (∀ i, IsMuRecTuple (g i)) → IsMuRecTuple (partComp f g)
  | prec {n : ℕ} {g : PartFn n} {h : PartFn (n + 2)} :
      IsMuRecTuple g → IsMuRecTuple h → IsMuRecTuple (partPrec g h)
  | min {n : ℕ} {g : PartFn (n + 1)} :
      IsMuRecTuple g → IsMuRecTuple (partMin g)
  | of_eq {n : ℕ} {f g : PartFn n} :
      IsMuRecTuple f → (∀ x, f x = g x) → IsMuRecTuple g

/-- Every primitive recursive partial function is `μ`-recursive. -/
theorem IsPrimrecTuple.isMuRecTuple {n : ℕ} {f : PartFn n} (hf : IsPrimrecTuple f) :
    IsMuRecTuple f := by
  induction hf with
  | const n k => exact .const n k
  | proj n i => exact .proj n i
  | succ => exact .succ
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | prec _ _ ihg ihh => exact .prec ihg ihh
  | of_eq _ heq ih => exact .of_eq ih heq

/-- Every primitive recursive partial function is total. -/
theorem IsPrimrecTuple.isTotal {n : ℕ} {f : PartFn n} (hf : IsPrimrecTuple f) :
    IsTotalPartFn f := by
  induction hf with
  | const _ _ => intro _; exact Part.some_dom _
  | proj _ _ => intro _; exact Part.some_dom _
  | succ => intro _; exact Part.some_dom _
  | @comp m n f g _ _ ihf ihg =>
    intro x; rw [partComp_dom_iff]
    exact ⟨fun i ↦ (g i x).get (ihg i x), fun i ↦ Part.get_mem (ihg i x), ihf _⟩
  | prec _ _ ihg ihh =>
    intro args; rw [← Fin.cons_self_tail args]; generalize Fin.tail args = x
    induction args 0 with
    | zero => rw [partPrec_zero_dom_iff]; exact ihg x
    | succ y ih => rw [partPrec_succ_dom_iff]; exact ⟨_, Part.get_mem ih, ihh _⟩
  | of_eq _ heq ih => intro x; rw [← heq x]; exact ih x

/-! ### Equivalence with Mathlib's `Primrec` and `Partrec` -/

private abbrev fcons {n : ℕ} (a : ℕ) (x : Fin n → ℕ) : Fin (n + 1) → ℕ := Fin.cons a x

private lemma fin_eq_zero_or_succ {m : ℕ} (k : Fin (m + 1)) :
    k = 0 ∨ ∃ j : Fin m, k = j.succ := by
  induction k using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j => exact Or.inr ⟨j, rfl⟩

private lemma primrec_fin_lambda {α : Type*} [Primcodable α] {n : ℕ}
    {f : α → Fin n → ℕ} (hf : ∀ i, Primrec fun a ↦ f a i) : Primrec f :=
  Primrec.fin_curry.2 ((Primrec.fin_curry₁.2 hf).swap)

private lemma primrec_fin_tail (n : ℕ) : Primrec (fun args : Fin (n + 1) → ℕ ↦ Fin.tail args) :=
  primrec_fin_lambda fun i ↦ Primrec.fin_app.comp .id (.const i.succ)

private lemma primrec_fcons (n : ℕ) : Primrec₂ (@fcons n) := by
  refine primrec_fin_lambda fun i ↦ ?_
  rcases fin_eq_zero_or_succ i with rfl | ⟨j, rfl⟩
  · exact Primrec.fst
  · dsimp only [fcons]; simp only [Fin.cons_succ]
    exact Primrec.fin_app.comp Primrec.snd (.const j)

private lemma primrec_prec_args (n : ℕ) :
    Primrec fun q : (Fin (n + 1) → ℕ) × (ℕ × ℕ) ↦ fcons q.2.2 (fcons q.2.1 (Fin.tail q.1)) :=
  (primrec_fcons (n + 1)).comp (Primrec.snd.comp Primrec.snd)
    ((primrec_fcons n).comp (Primrec.fst.comp Primrec.snd) ((primrec_fin_tail n).comp Primrec.fst))

private lemma isPrimrecTuple_comp_total {m n : ℕ} {f : (Fin m → ℕ) → ℕ}
    {g : Fin m → (Fin n → ℕ) → ℕ}
    (hf : IsPrimrecTuple fun c ↦ Part.some (f c))
    (hg : ∀ i, IsPrimrecTuple fun x ↦ Part.some (g i x)) :
    IsPrimrecTuple fun x ↦ Part.some (f fun i ↦ g i x) :=
  .of_eq (.comp hf hg) (partComp_some f g)

private lemma isMuRecTuple_comp_total {m n : ℕ} {f : PartFn m} {g : Fin m → (Fin n → ℕ) → ℕ}
    (hf : IsMuRecTuple f) (hg : ∀ i, IsMuRecTuple fun x ↦ Part.some (g i x)) :
    IsMuRecTuple fun x ↦ f (fun i ↦ g i x) :=
  .of_eq (.comp hf hg) (partComp_some_right f g)

private theorem nat_primrec'_isPrimrecTuple {n : ℕ} {f : List.Vector ℕ n → ℕ}
    (hf : Nat.Primrec' f) :
    IsPrimrecTuple fun x : Fin n → ℕ ↦ Part.some (f (List.Vector.ofFn x)) := by
  induction hf with
  | zero => exact .const 0 0
  | succ => exact .succ
  | @get n i => exact .of_eq (.proj n i) fun _ ↦ by simp [projPartFn]
  | @comp m n f g _ _ ihf ihg =>
    refine .of_eq (isPrimrecTuple_comp_total ihf ihg) fun x ↦ ?_
    congr 2
  | @prec n f g _ _ ihf ihg =>
    have hg' : IsPrimrecTuple fun z : Fin (n + 2) → ℕ ↦
        Part.some (g (List.Vector.ofFn (fcons (z 1) (fcons (z 0) (Fin.tail (Fin.tail z)))))) := by
      refine isPrimrecTuple_comp_total (g := Fin.cases (fun z : Fin (n + 2) → ℕ ↦ z 1)
        (Fin.cases (fun z ↦ z 0) (fun j z ↦ z j.succ.succ))) ihg fun i ↦ ?_
      rcases fin_eq_zero_or_succ i with rfl | ⟨j, rfl⟩
      · exact .proj (n + 2) 1
      · rcases fin_eq_zero_or_succ j with rfl | ⟨r, rfl⟩
        · exact .proj (n + 2) 0
        · exact .proj (n + 2) r.succ.succ
    refine .of_eq (.prec ihf hg') fun args ↦ ?_
    dsimp only [partPrec, partPrecAux]
    have htail : (List.Vector.ofFn args).tail = List.Vector.ofFn (Fin.tail args) := by
      apply List.Vector.ext; intro i; simp only [List.Vector.get_tail, List.Vector.get_ofFn]; rfl
    rw [List.Vector.head_ofFn, htail]
    induction args 0 with
    | zero => rfl
    | succ k ih => simp only [ih, Part.bind_some]; rfl

private lemma mem_mOfFn_iff :
    ∀ {k : ℕ} (ps : Fin k → Part ℕ) (v : List.Vector ℕ k),
      v ∈ List.Vector.mOfFn ps ↔ ∀ i, v.get i ∈ ps i
  | 0, ps, v => by rw [v.eq_nil]; simp [List.Vector.mOfFn]
  | k + 1, ps, v => by
    rw [← v.cons_head_tail]
    simp only [List.Vector.mOfFn, Part.pure_eq_some, Part.bind_eq_bind, Part.mem_bind_iff,
      Part.mem_some_iff, mem_mOfFn_iff (k := k)]
    constructor
    · rintro ⟨a', ha', t, ht, hvec⟩ i
      have ha_eq : a' = v.head := by
        have h := congrArg List.Vector.head hvec; simpa using h.symm
      have ht_eq : t = v.tail := by
        have h := congrArg List.Vector.tail hvec; simpa using h.symm
      rcases fin_eq_zero_or_succ i with rfl | ⟨j, rfl⟩
      · rw [List.Vector.get_cons_zero, ← ha_eq]; exact ha'
      · rw [List.Vector.get_cons_succ, ← ht_eq]; exact ht j
    · intro h
      have h0 := h 0; rw [List.Vector.get_zero] at h0
      refine ⟨v.head, h0, v.tail, fun j ↦ ?_, rfl⟩
      have hj := h j.succ; rwa [← List.Vector.get_tail_succ] at hj

private theorem nat_partrec'_isMuRecTuple {n : ℕ} {f : List.Vector ℕ n →. ℕ}
    (hf : Nat.Partrec' f) :
    IsMuRecTuple fun x : Fin n → ℕ ↦ f (List.Vector.ofFn x) := by
  induction hf with
  | prim hp => exact (nat_primrec'_isPrimrecTuple hp).isMuRecTuple
  | @comp m n f g _ _ ihf ihg =>
    refine .of_eq (.comp ihf ihg) fun x ↦ ?_
    ext w
    let fPart : PartFn n := fun c ↦ f (List.Vector.ofFn c)
    let gPart : Fin n → PartFn m := fun i x ↦ g i (List.Vector.ofFn x)
    change w ∈ partComp fPart gPart x ↔
      w ∈ (List.Vector.mOfFn fun i ↦ gPart i x).bind fun v ↦ f v
    rw [Part.mem_bind_iff, mem_partComp_iff]
    constructor
    · rintro ⟨c, hc, hw⟩
      exact ⟨List.Vector.ofFn c, (mem_mOfFn_iff _ _).2 fun i ↦ by simpa [gPart] using hc i, hw⟩
    · rintro ⟨v, hv, hw⟩
      exact ⟨v.get, (mem_mOfFn_iff _ v).1 hv, by simpa [fPart] using hw⟩
  | @rfind n f _ ihf =>
    let fPart : PartFn (n + 1) := fun z ↦ Part.some (f (List.Vector.ofFn z))
    have hmin : IsMuRecTuple (partMinZero fPart) :=
      isMuRecTuple_comp_total (g := Fin.cases (fun _ ↦ 0) (fun i x ↦ x i)) (.min ihf)
        fun i ↦ by
          rcases fin_eq_zero_or_succ i with rfl | ⟨j, rfl⟩
          · exact .const n 0
          · exact .proj n j
    refine .of_eq hmin fun x ↦ ?_
    ext w
    dsimp only [fPart, partMinZero, partMin]
    rw [Part.mem_map_iff]
    simp only [Fin.cons_zero, Fin.tail_cons, mem_rfind_part, Part.mem_some_iff,
      exists_eq_right, Nat.add_zero]
    have hcons : ∀ k, List.Vector.ofFn (Fin.cons k x) = k ::ᵥ List.Vector.ofFn x := by
      intro k; ext i; rcases fin_eq_zero_or_succ i with rfl | ⟨j, rfl⟩ <;> rfl
    simp [hcons]

/-- An `n`-ary partial function is primitive recursive in the tuple sense if and only if it is
`Part.some ∘ g` for a Mathlib `Primrec` function `g : (Fin n → ℕ) → ℕ`. -/
theorem isPrimrecTuple_iff_primrec {n : ℕ} {f : PartFn n} :
    IsPrimrecTuple f ↔ ∃ g : (Fin n → ℕ) → ℕ, Primrec g ∧ ∀ x, f x = Part.some (g x) := by
  constructor
  · intro hf
    induction hf with
    | const n k => exact ⟨fun _ ↦ k, Primrec.const k, fun _ ↦ rfl⟩
    | proj n i => exact ⟨fun x ↦ x i, Primrec.fin_app.comp .id (.const i), fun _ ↦ rfl⟩
    | succ =>
      exact ⟨fun x ↦ x 0 + 1, Primrec.succ.comp (Primrec.fin_app.comp .id (.const 0)), fun _ ↦ rfl⟩
    | @comp m n f g _ _ ihf ihg =>
      obtain ⟨f₀, hf₀, hef⟩ := ihf; choose g₀ hg₀ heg using ihg
      refine ⟨fun x ↦ f₀ fun i ↦ g₀ i x, hf₀.comp (primrec_fin_lambda fun i ↦ hg₀ i), fun x ↦ ?_⟩
      rw [partComp_def, show (partCompAux m fun i ↦ g i x) = Part.some fun i ↦ g₀ i x by
        rw [← partCompAux_some]; exact congrArg (partCompAux m) (funext fun i ↦ heg i x),
        Part.bind_some, hef]
    | @prec n g h _ _ ihg ihh =>
      obtain ⟨g₀, hg₀, heg⟩ := ihg; obtain ⟨h₀, hh₀, heh⟩ := ihh
      refine ⟨fun args ↦ Nat.rec (g₀ (Fin.tail args))
        (fun k IH ↦ h₀ (Fin.cons IH (Fin.cons k (Fin.tail args)))) (args 0),
        Primrec.nat_rec' (Primrec.fin_app.comp .id (.const 0)) (hg₀.comp (primrec_fin_tail n))
          (hh₀.comp (primrec_prec_args n)).to₂, fun args ↦ ?_⟩
      rw [show g = fun x ↦ Part.some (g₀ x) from funext heg,
        show h = fun z ↦ Part.some (h₀ z) from funext heh, partPrec_some]
    | of_eq _ heq ih => obtain ⟨g, hg, heg⟩ := ih; exact ⟨g, hg, fun x ↦ (heq x).symm.trans (heg x)⟩
  · rintro ⟨g, hg, heq⟩
    refine .of_eq (nat_primrec'_isPrimrecTuple
      (Nat.Primrec'.prim_iff.2 (hg.comp Primrec.vector_get'))) fun x ↦ ?_
    rw [heq x]; congr 2; ext i; simp

private theorem partrec_partCompAux {m n : ℕ} {g : Fin m → PartFn n}
    (hg : ∀ i, Partrec (g i)) :
    Partrec fun x : Fin n → ℕ ↦ partCompAux m fun i ↦ g i x := by
  induction m with
  | zero => exact (Computable.const Fin.elim0).partrec
  | succ m ih =>
    exact (hg 0).bind (((ih fun i ↦ hg i.succ).comp Computable.fst).map
      ((primrec_fcons m).to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂

/-- An `n`-ary partial function is `μ`-recursive in the tuple sense if and only if it is
`Partrec` in Mathlib. -/
theorem isMuRecTuple_iff_partrec {n : ℕ} {f : PartFn n} :
    IsMuRecTuple f ↔ Partrec f := by
  constructor
  · intro hf
    induction hf with
    | const n k => exact (Computable.const k).partrec
    | proj n i => exact (Computable.fin_app.comp .id (.const i)).partrec
    | succ => exact (Computable.succ.comp (Computable.fin_app.comp .id (.const 0))).partrec
    | comp _ _ ihf ihg => exact (partrec_partCompAux ihg).bind (ihf.comp Computable.snd).to₂
    | @prec n g h _ _ ihg ihh =>
      exact Partrec.nat_rec (Computable.fin_app.comp .id (.const 0))
        (ihg.comp (primrec_fin_tail n).to_comp) (ihh.comp (primrec_prec_args n).to_comp).to₂
    | @min n g _ ihg =>
      have hcons : Computable₂ fun (args : Fin (n + 1) → ℕ) (k : ℕ) ↦
          fcons (args 0 + k) (Fin.tail args) :=
        ((primrec_fcons n).comp (Primrec.nat_add.comp (Primrec.fin_app.comp Primrec.fst (.const 0))
          Primrec.snd) ((primrec_fin_tail n).comp Primrec.fst)).to_comp
      have hp : Partrec₂ fun (args : Fin (n + 1) → ℕ) (k : ℕ) ↦
          (fun v ↦ decide (v = 0)) <$> g (Fin.cons (args 0 + k) (Fin.tail args)) :=
        (ihg.comp hcons).map
          ((Primrec.eq.decide.comp .id (.const 0)).to_comp.comp Computable.snd).to₂
      exact (Partrec.rfind hp).map
        (Primrec.nat_add.to_comp.comp Computable.snd
          (Computable.fin_app.comp Computable.fst (.const 0))).to₂
    | of_eq _ heq ih => exact ih.of_eq heq
  · intro hf
    refine .of_eq (nat_partrec'_isMuRecTuple
      (Nat.Partrec'.part_iff.2 (hf.comp Primrec.vector_get'.to_comp))) fun x ↦ ?_
    congr 1; ext i; simp

/-! ### Primitive recursive and $\mu$-recursive relations -/

/-- The characteristic function `χ_R : (Fin n → ℕ) → ℕ` of an `n`-ary relation `R`, taking value
`1` on `R` and `0` otherwise. -/
def relCharFn {n : ℕ} (R : (Fin n → ℕ) → Prop) [DecidablePred R] : (Fin n → ℕ) → ℕ :=
  fun x ↦ if R x then 1 else 0

/-- Definitional unfolding of `relCharFn`. -/
theorem relCharFn_def {n : ℕ} (R : (Fin n → ℕ) → Prop) [DecidablePred R] (x : Fin n → ℕ) :
    relCharFn R x = if R x then 1 else 0 := rfl

/-- `relCharFn R x` is independent of the choice of `DecidablePred R` instance. -/
theorem relCharFn_congr {n : ℕ} (R : (Fin n → ℕ) → Prop)
    (inst₁ inst₂ : DecidablePred R) (x : Fin n → ℕ) :
    @relCharFn n R inst₁ x = @relCharFn n R inst₂ x := by
  simp only [relCharFn]; split_ifs <;> rfl

/-- `relCharFn R x = 1` holds if and only if `R x` holds. -/
@[simp, grind =]
theorem relCharFn_eq_one_iff {n : ℕ} (R : (Fin n → ℕ) → Prop) [DecidablePred R] (x : Fin n → ℕ) :
    relCharFn R x = 1 ↔ R x := by simp only [relCharFn]; split_ifs with h <;> simp [h]

/-- `relCharFn R x = 0` holds if and only if `¬ R x` holds. -/
@[simp, grind =]
theorem relCharFn_eq_zero_iff {n : ℕ} (R : (Fin n → ℕ) → Prop) [DecidablePred R] (x : Fin n → ℕ) :
    relCharFn R x = 0 ↔ ¬ R x := by simp only [relCharFn]; split_ifs with h <;> simp [h]

/-- An `n`-ary relation `R` on `ℕ^n` is primitive recursive when its characteristic function is
primitive recursive. -/
def IsPrimrecRel {n : ℕ} (R : (Fin n → ℕ) → Prop) : Prop :=
  ∃ inst : DecidablePred R, IsPrimrecTuple (fun x ↦ Part.some (@relCharFn n R inst x))

/-- An `n`-ary relation `R` on `ℕ^n` is `μ`-recursive when its characteristic function is
`μ`-recursive. -/
def IsMuRecRel {n : ℕ} (R : (Fin n → ℕ) → Prop) : Prop :=
  ∃ inst : DecidablePred R, IsMuRecTuple (fun x ↦ Part.some (@relCharFn n R inst x))

/-- Every primitive recursive relation is `μ`-recursive. -/
theorem IsPrimrecRel.isMuRecRel {n : ℕ} {R : (Fin n → ℕ) → Prop} (hR : IsPrimrecRel R) :
    IsMuRecRel R := by
  obtain ⟨inst, h⟩ := hR; exact ⟨inst, h.isMuRecTuple⟩

/-- `IsPrimrecRel R` is equivalent to Mathlib's `PrimrecPred R`. -/
theorem isPrimrecRel_iff_primrecPred {n : ℕ} {R : (Fin n → ℕ) → Prop} :
    IsPrimrecRel R ↔ PrimrecPred R := by
  constructor
  · rintro ⟨inst, h⟩
    obtain ⟨g, hg, heq⟩ := isPrimrecTuple_iff_primrec.1 h
    have hg_eq : ∀ x, g x = @relCharFn n R inst x := fun x ↦ Part.some_injective (heq x).symm
    refine @Primrec.primrecPred _ _ R inst ?_
    refine (Primrec.eq.decide.comp hg (.const 1)).of_eq fun x ↦ ?_
    simp [hg_eq x, relCharFn_eq_one_iff]
  · intro hp
    let inst : DecidablePred R := hp.choose
    refine ⟨inst, isPrimrecTuple_iff_primrec.2 ⟨@relCharFn n R inst, ?_, fun _ ↦ rfl⟩⟩
    exact (Primrec.cond hp.choose_spec (.const 1) (.const 0)).of_eq fun x ↦ by
      by_cases h : R x <;> simp [relCharFn, h]

/-- `IsMuRecRel R` is equivalent to Mathlib's `ComputablePred R`. -/
theorem isMuRecRel_iff_computablePred {n : ℕ} {R : (Fin n → ℕ) → Prop} :
    IsMuRecRel R ↔ ComputablePred R := by
  constructor
  · rintro ⟨inst, h⟩
    have hc : Computable (@relCharFn n R inst) := isMuRecTuple_iff_partrec.1 h
    refine @Computable.computablePred _ _ R inst ?_
    refine ((Primrec.eq.decide.comp .id (.const 1)).to_comp.comp hc).of_eq fun x ↦ ?_
    simp [relCharFn_eq_one_iff]
  · intro hp
    obtain ⟨f, hf, hR⟩ := ComputablePred.computable_iff.1 hp
    classical
    refine ⟨Classical.decPred R, isMuRecTuple_iff_partrec.2 ?_⟩
    refine (Computable.cond hf (.const 1) (.const 0)).partrec.of_eq fun x ↦ ?_
    rw [PFun.coe_val]
    change Part.some (bif f x then 1 else 0) = Part.some (if R x then 1 else 0)
    rw [hR]; dsimp only
    by_cases hfx : f x = true
    · simp [hfx]
    · have hfalse : f x = false := Bool.eq_false_iff.2 hfx; simp [hfalse]

/-- Precomposing a primitive recursive relation with `m` primitive recursive functions yields a
primitive recursive relation. -/
theorem IsPrimrecRel.comp {m n : ℕ} {R : (Fin m → ℕ) → Prop} {g : Fin m → (Fin n → ℕ) → ℕ}
    (hR : IsPrimrecRel R) (hg : ∀ i, IsPrimrecTuple fun x ↦ Part.some (g i x)) :
    IsPrimrecRel fun x ↦ R fun i ↦ g i x :=
  let ⟨inst, hchar⟩ := hR
  ⟨fun x ↦ inst (fun i ↦ g i x), .of_eq (.comp hchar hg) fun x ↦ by rw [partComp_some]; rfl⟩

/-- Precomposing a `μ`-recursive relation with `m` total `μ`-recursive functions yields a
`μ`-recursive relation. -/
theorem IsMuRecRel.comp {m n : ℕ} {R : (Fin m → ℕ) → Prop} {g : Fin m → (Fin n → ℕ) → ℕ}
    (hR : IsMuRecRel R) (hg : ∀ i, IsMuRecTuple fun x ↦ Part.some (g i x)) :
    IsMuRecRel fun x ↦ R fun i ↦ g i x :=
  let ⟨inst, hchar⟩ := hR
  ⟨fun x ↦ inst (fun i ↦ g i x), .of_eq (.comp hchar hg) fun x ↦ by rw [partComp_some]; rfl⟩

/-! ### Closure properties of recursive functions and relations -/

/-- Truncated subtraction `x ∸ y` on natural numbers. -/
abbrev dotSub (x y : ℕ) : ℕ := x - y

/-- Definitional unfolding of `dotSub`. -/
theorem dotSub_def (x y : ℕ) : dotSub x y = x - y := rfl

private lemma isPrimrecTuple_binOp {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    IsPrimrecTuple fun x : Fin 2 → ℕ ↦ Part.some (f (x 0) (x 1)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, hf.comp (Primrec.fin_app.comp .id (.const 0))
    (Primrec.fin_app.comp .id (.const 1)), fun _ ↦ rfl⟩

/-- Addition on `Fin 2 → ℕ` is primitive recursive. -/
theorem isPrimrecTuple_add : IsPrimrecTuple fun x : Fin 2 → ℕ ↦ Part.some (x 0 + x 1) :=
  isPrimrecTuple_binOp Primrec.nat_add

/-- Multiplication on `Fin 2 → ℕ` is primitive recursive. -/
theorem isPrimrecTuple_mul : IsPrimrecTuple fun x : Fin 2 → ℕ ↦ Part.some (x 0 * x 1) :=
  isPrimrecTuple_binOp Primrec.nat_mul

/-- Exponentiation on `Fin 2 → ℕ` is primitive recursive. -/
theorem isPrimrecTuple_pow : IsPrimrecTuple fun x : Fin 2 → ℕ ↦ Part.some (x 0 ^ x 1) :=
  isPrimrecTuple_binOp (Primrec₂.unpaired'.1 Nat.Primrec.pow)

/-- Truncated subtraction `x ∸ y` on `Fin 2 → ℕ` is primitive recursive. -/
theorem isPrimrecTuple_dotSub : IsPrimrecTuple fun x : Fin 2 → ℕ ↦ Part.some (x 0 - x 1) :=
  isPrimrecTuple_binOp Primrec.nat_sub

private def selectFin {n : ℕ} :
    ∀ {m : ℕ} (R : Fin (m + 1) → (Fin n → ℕ) → Prop) [∀ k, DecidablePred (R k)],
      (Fin n → ℕ) → Fin (m + 1)
  | 0, _, _, _ => 0
  | _ + 1, R, _, x => if R 0 x then 0 else (selectFin (fun j ↦ R j.succ) x).succ

private lemma selectFin_spec {n : ℕ} :
    ∀ {m : ℕ} (R : Fin (m + 1) → (Fin n → ℕ) → Prop) [∀ k, DecidablePred (R k)]
      {x : Fin n → ℕ}, (∃! k, R k x) → R (selectFin R x) x
  | 0, R, _, x, ⟨k, hk, _⟩ => by rwa [Fin.eq_zero k] at hk
  | _ + 1, R, _, x, ⟨k, hk, hunk⟩ => by
    dsimp only [selectFin]; split_ifs with h0
    · exact h0
    · rcases fin_eq_zero_or_succ k with rfl | ⟨j, rfl⟩
      · exact absurd hk h0
      · exact selectFin_spec (fun r ↦ R r.succ)
          ⟨j, hk, fun r hr ↦ Fin.succ_inj.mp (hunk r.succ hr)⟩

private lemma primrec_selectFin {n : ℕ} :
    ∀ {m : ℕ} (R : Fin (m + 1) → (Fin n → ℕ) → Prop) [∀ k, DecidablePred (R k)],
      (∀ k, PrimrecPred (R k)) → Primrec (selectFin R)
  | 0, _, _, _ => Primrec.const 0
  | _ + 1, R, _, hR => Primrec.ite (hR 0) (.const 0)
      (Primrec.fin_succ.comp (primrec_selectFin (fun j ↦ R j.succ) fun j ↦ hR j.succ))

private lemma computable_selectFin {n : ℕ} :
    ∀ {m : ℕ} (R : Fin (m + 1) → (Fin n → ℕ) → Prop) [∀ k, DecidablePred (R k)],
      (∀ k, ComputablePred (R k)) → Computable (selectFin R)
  | 0, _, _, _ => Computable.const 0
  | _ + 1, R, _, hR =>
    (Computable.cond (hR 0).decide (.const 0) (Primrec.fin_succ.to_comp.comp
      (computable_selectFin (fun j ↦ R j.succ) fun j ↦ hR j.succ))).of_eq fun x ↦ by
      by_cases h0 : R 0 x <;> simp [selectFin, h0]

private def finPredOrZero {m : ℕ} (k : Fin (m + 2)) : Fin (m + 1) := Fin.cases 0 id k

private lemma primrec_fin_select {n : ℕ} :
    ∀ {m : ℕ} (g : Fin (m + 1) → (Fin n → ℕ) → ℕ) (c : (Fin n → ℕ) → Fin (m + 1)),
      Primrec c → (∀ k, Primrec (g k)) → Primrec fun x ↦ g (c x) x
  | 0, g, c, _, hg => (hg 0).of_eq fun x ↦ by rw [Fin.eq_zero (c x)]
  | m + 1, g, c, hc, hg => by
    have hc' : Primrec (fun x ↦ finPredOrZero (c x)) := (Primrec.dom_finite finPredOrZero).comp hc
    refine (Primrec.cond (Primrec.eq.decide.comp hc (.const 0)) (hg 0)
      (primrec_fin_select (fun j ↦ g j.succ) _ hc' fun j ↦ hg j.succ)).of_eq fun x ↦ ?_
    rcases fin_eq_zero_or_succ (c x) with h | ⟨j, h⟩ <;> simp [h, finPredOrZero]

private lemma partrec_fin_select {n : ℕ} :
    ∀ {m : ℕ} (g : Fin (m + 1) → PartFn n) (c : (Fin n → ℕ) → Fin (m + 1)),
      Computable c → (∀ k, Partrec (g k)) → Partrec fun x ↦ g (c x) x
  | 0, g, c, _, hg => (hg 0).of_eq fun x ↦ by rw [Fin.eq_zero (c x)]
  | m + 1, g, c, hc, hg => by
    have hc' : Computable (fun x ↦ finPredOrZero (c x)) :=
      (Primrec.dom_finite finPredOrZero).to_comp.comp hc
    refine (Partrec.cond ((Primrec.eq.decide.comp .id (.const 0)).to_comp.comp hc) (hg 0)
      (partrec_fin_select (fun j ↦ g j.succ) _ hc' fun j ↦ hg j.succ)).of_eq fun x ↦ ?_
    rcases fin_eq_zero_or_succ (c x) with h | ⟨j, h⟩ <;> simp [h, finPredOrZero]

/-- Definition by cases on a finite partition: if `R : Fin m → (Fin n → ℕ) → Prop` partitions
`Fin n → ℕ` into primitive recursive relations and each branch `g k` is primitive recursive, then
any `f : PartFn n` agreeing with `g k` on `R k` is primitive recursive. -/
theorem isPrimrecTuple_cases : ∀ {m n : ℕ} {R : Fin m → (Fin n → ℕ) → Prop}
    {g : Fin m → PartFn n} {f : PartFn n},
    (∀ x, ∃! k, R k x) → (∀ k, IsPrimrecRel (R k)) →
    (∀ k, IsPrimrecTuple (g k)) → (∀ k x, R k x → f x = g k x) → IsPrimrecTuple f
  | 0, _, _, _, _, hpart, _, _, _ => let ⟨k, _, _⟩ := hpart fun _ ↦ 0; k.elim0
  | _ + 1, _, R, g, f, hpart, hR, hg, hf => by
    classical
    choose g₀ hg₀ heg using fun k ↦ isPrimrecTuple_iff_primrec.1 (hg k)
    have hc := primrec_selectFin R fun k ↦ isPrimrecRel_iff_primrecPred.1 (hR k)
    refine isPrimrecTuple_iff_primrec.2
      ⟨fun x ↦ g₀ (selectFin R x) x, primrec_fin_select g₀ (selectFin R) hc hg₀, fun x ↦ ?_⟩
    rw [hf _ x (selectFin_spec R (hpart x)), heg]

/-- Definition by cases on a finite partition: if `R : Fin m → (Fin n → ℕ) → Prop` partitions
`Fin n → ℕ` into `μ`-recursive relations and each branch `g k` is `μ`-recursive, then any
`f : PartFn n` agreeing with `g k` on `R k` is `μ`-recursive. -/
theorem isMuRecTuple_cases : ∀ {m n : ℕ} {R : Fin m → (Fin n → ℕ) → Prop}
    {g : Fin m → PartFn n} {f : PartFn n},
    (∀ x, ∃! k, R k x) → (∀ k, IsMuRecRel (R k)) →
    (∀ k, IsMuRecTuple (g k)) → (∀ k x, R k x → f x = g k x) → IsMuRecTuple f
  | 0, _, _, _, _, hpart, _, _, _ => let ⟨k, _, _⟩ := hpart fun _ ↦ 0; k.elim0
  | _ + 1, _, R, g, f, hpart, hR, hg, hf => by
    classical
    have hc := computable_selectFin R fun k ↦ isMuRecRel_iff_computablePred.1 (hR k)
    refine isMuRecTuple_iff_partrec.2
      ((partrec_fin_select g (selectFin R) hc fun k ↦ isMuRecTuple_iff_partrec.1 (hg k)).of_eq
        fun x ↦ (hf _ x (selectFin_spec R (hpart x))).symm)

/-- Bounded minimization of a relation `R : (Fin (n + 1) → ℕ) → Prop`: for `args = (x, ȳ)`,
`boundedMinRel R args` returns the least `i ≤ x` with `R (i, ȳ)` if one exists, and `x + 1`
otherwise. -/
noncomputable def boundedMinRel {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop)
    (args : Fin (n + 1) → ℕ) : ℕ :=
  @Nat.boundedMin (Fin (n + 1) → ℕ) (fun a ↦ a 0 + 1)
    (fun a i ↦ R (Fin.cons i (Fin.tail a))) (fun _ _ ↦ Classical.propDecidable _) args

/-- Definitional unfolding of `boundedMinRel`. -/
theorem boundedMinRel_def {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) (args : Fin (n + 1) → ℕ) :
    boundedMinRel R args =
      @Nat.boundedMin (Fin (n + 1) → ℕ) (fun a ↦ a 0 + 1)
        (fun a i ↦ R (Fin.cons i (Fin.tail a))) (fun _ _ ↦ Classical.propDecidable _) args :=
  rfl

/-- `boundedMinRel R (Fin.cons x y)` never exceeds `x + 1`. -/
theorem boundedMinRel_le {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) (x : ℕ) (y : Fin n → ℕ) :
    boundedMinRel R (Fin.cons x y) ≤ x + 1 := by
  simpa [boundedMinRel] using @Nat.boundedMin_le (Fin (n + 1) → ℕ) (fun a ↦ a 0 + 1)
    (fun a i ↦ R (Fin.cons i (Fin.tail a))) (fun _ _ ↦ Classical.propDecidable _) (Fin.cons x y)

/-- `boundedMinRel R (Fin.cons x y) ≤ x` holds if and only if some `i ≤ x` satisfies
`R (Fin.cons i y)`. -/
@[simp, grind =]
theorem boundedMinRel_le_iff {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) (x : ℕ) (y : Fin n → ℕ) :
    boundedMinRel R (Fin.cons x y) ≤ x ↔ ∃ i ≤ x, R (Fin.cons i y) := by
  simpa [boundedMinRel] using @Nat.boundedMin_lt_iff (Fin (n + 1) → ℕ)
    (fun a ↦ a 0 + 1) (fun a i ↦ R (Fin.cons i (Fin.tail a)))
    (fun _ _ ↦ Classical.propDecidable _) (Fin.cons x y)

/-- `boundedMinRel R (Fin.cons x y) < x + 1` holds if and only if some `i ≤ x` satisfies
`R (Fin.cons i y)`. -/
theorem boundedMinRel_lt_iff {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) (x : ℕ) (y : Fin n → ℕ) :
    boundedMinRel R (Fin.cons x y) < x + 1 ↔ ∃ i ≤ x, R (Fin.cons i y) :=
  (Order.lt_add_one_iff).trans (boundedMinRel_le_iff R x y)

/-- `boundedMinRel R (Fin.cons x y) = x + 1` holds if and only if no `i ≤ x` satisfies
`R (Fin.cons i y)`. -/
@[simp]
theorem boundedMinRel_eq_succ_iff {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) (x : ℕ) (y : Fin n → ℕ) :
    boundedMinRel R (Fin.cons x y) = x + 1 ↔ ∀ i ≤ x, ¬ R (Fin.cons i y) := by
  simpa [boundedMinRel, Nat.lt_succ_iff] using @Nat.boundedMin_eq_bound_iff (Fin (n + 1) → ℕ)
    (fun a ↦ a 0 + 1) (fun a i ↦ R (Fin.cons i (Fin.tail a)))
    (fun _ _ ↦ Classical.propDecidable _) (Fin.cons x y)

/-- Whenever some `i ≤ x` satisfies `R (Fin.cons i y)`, `boundedMinRel R (Fin.cons x y)`
satisfies `R`. -/
theorem boundedMinRel_spec {n : ℕ} {R : (Fin (n + 1) → ℕ) → Prop}
    {x : ℕ} {y : Fin n → ℕ} (h : ∃ i ≤ x, R (Fin.cons i y)) :
    R (Fin.cons (boundedMinRel R (Fin.cons x y)) y) := by
  have h' : ∃ i < (fcons x y) 0 + 1, R (Fin.cons i (Fin.tail (fcons x y))) := by
    obtain ⟨i, hi, hRi⟩ := h; exact ⟨i, by simp [hi], by simpa using hRi⟩
  simpa [boundedMinRel] using @Nat.boundedMin_spec (Fin (n + 1) → ℕ) (fun a ↦ a 0 + 1)
    (fun a i ↦ R (Fin.cons i (Fin.tail a))) (fun _ _ ↦ Classical.propDecidable _) (Fin.cons x y) h'

/-- No `j < boundedMinRel R (Fin.cons x y)` satisfies `R (Fin.cons j y)`. -/
theorem not_of_lt_boundedMinRel {n : ℕ} {R : (Fin (n + 1) → ℕ) → Prop}
    {x j : ℕ} {y : Fin n → ℕ} (hj : j < boundedMinRel R (Fin.cons x y)) :
    ¬ R (Fin.cons j y) := by
  simpa using @Nat.not_of_lt_boundedMin (Fin (n + 1) → ℕ) (fun a ↦ a 0 + 1)
    (fun a i ↦ R (Fin.cons i (Fin.tail a)))
    (fun _ _ ↦ Classical.propDecidable _) (Fin.cons x y) j hj

/-- Bounded minimization of a primitive recursive relation is primitive recursive. -/
theorem isPrimrecTuple_boundedMinRel {n : ℕ} {R : (Fin (n + 1) → ℕ) → Prop}
    (hR : IsPrimrecRel R) :
    IsPrimrecTuple fun args ↦ Part.some (boundedMinRel R args) := by
  have hRp : PrimrecPred R := isPrimrecRel_iff_primrecPred.1 hR
  refine isPrimrecTuple_iff_primrec.2 ⟨boundedMinRel R, ?_, fun _ ↦ rfl⟩
  have hcons : Primrec fun p : (Fin (n + 1) → ℕ) × ℕ ↦ fcons p.2 (Fin.tail p.1) :=
    (primrec_fcons n).comp Primrec.snd ((primrec_fin_tail n).comp Primrec.fst)
  exact @Primrec.nat_boundedMin (Fin (n + 1) → ℕ) _ (fun a ↦ a 0 + 1)
    (fun a i ↦ R (Fin.cons i (Fin.tail a))) (fun _ _ ↦ Classical.propDecidable _)
    (Primrec.succ.comp (Primrec.fin_app.comp .id (.const 0))) (hRp.comp hcons)

/-- Bounded minimization of a `μ`-recursive relation is `μ`-recursive. -/
theorem isMuRecTuple_boundedMinRel {n : ℕ} {R : (Fin (n + 1) → ℕ) → Prop}
    (hR : IsMuRecRel R) :
    IsMuRecTuple fun args ↦ Part.some (boundedMinRel R args) := by
  have hRc : ComputablePred R := isMuRecRel_iff_computablePred.1 hR
  classical
  let gPart : PartFn (n + 2) := fun z ↦
    Part.some (if R (fcons (z 0) (Fin.tail (Fin.tail z))) then 0 else if z 0 ≤ z 1 then 1 else 0)
  have hg : IsMuRecTuple gPart := by
    have hcons : Computable fun z : Fin (n + 2) → ℕ ↦ fcons (z 0) (Fin.tail (Fin.tail z)) :=
      ((primrec_fcons n).comp (Primrec.fin_app.comp .id (.const 0))
        ((primrec_fin_tail n).comp (primrec_fin_tail (n + 1)))).to_comp
    have hR' : ComputablePred fun z : Fin (n + 2) → ℕ ↦
        R (fcons (z 0) (Fin.tail (Fin.tail z))) := by
      obtain ⟨f, hf, hRf⟩ := ComputablePred.computable_iff.1 hRc
      exact ComputablePred.computable_iff.2 ⟨fun z ↦ f (fcons (z 0) (Fin.tail (Fin.tail z))),
        hf.comp hcons, funext fun z ↦ by simp [hRf]⟩
    have hle : Computable fun z : Fin (n + 2) → ℕ ↦ if z 0 ≤ z 1 then 1 else 0 :=
      (Primrec.ite (Primrec.nat_le.comp (Primrec.fin_app.comp .id (.const 0))
        (Primrec.fin_app.comp .id (.const 1))) (.const 1) (.const 0)).to_comp
    have hc : Computable fun z : Fin (n + 2) → ℕ ↦
        if R (fcons (z 0) (Fin.tail (Fin.tail z))) then 0 else if z 0 ≤ z 1 then 1 else 0 :=
      (Computable.cond hR'.decide (Computable.const 0) hle).of_eq fun z ↦ by
        by_cases h : R (fcons (z 0) (Fin.tail (Fin.tail z))) <;> simp [h]
    exact isMuRecTuple_iff_partrec.2 hc.partrec
  have hmin : IsMuRecTuple (partMinZero gPart) :=
    isMuRecTuple_comp_total (g := Fin.cases (fun _ ↦ 0) (fun i args ↦ args i)) (.min hg)
      fun i ↦ by
        rcases fin_eq_zero_or_succ i with rfl | ⟨j, rfl⟩
        · exact .const (n + 1) 0
        · exact .proj (n + 1) j
  refine .of_eq hmin fun args ↦ ?_
  rw [← Fin.cons_self_tail args]; generalize args 0 = x; generalize Fin.tail args = y
  apply Part.eq_some_iff.2; rw [mem_partMinZero_iff]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp only [gPart, fcons, Part.mem_some_iff, Fin.cons_zero, Fin.tail_cons]
    by_cases hex : ∃ i ≤ x, R (Fin.cons i y)
    · simp [boundedMinRel_spec hex]
    · push Not at hex; simp [(boundedMinRel_eq_succ_iff R x y).2 hex]
  · have hle_succ := boundedMinRel_le R x y
    exact ⟨1, Nat.one_ne_zero, by
      simp [gPart, fcons, show j ≤ x by omega, not_of_lt_boundedMinRel hj]⟩

private lemma isPrimrecRel_binPred {R : ℕ → ℕ → Prop} (hR : PrimrecRel R) :
    IsPrimrecRel (fun x : Fin 2 → ℕ ↦ R (x 0) (x 1)) :=
  isPrimrecRel_iff_primrecPred.2 <|
    hR.comp (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1))

/-- Equality on `Fin 2 → ℕ` is a primitive recursive relation. -/
theorem isPrimrecRel_eq : IsPrimrecRel (fun x : Fin 2 → ℕ ↦ x 0 = x 1) :=
  isPrimrecRel_binPred Primrec.eq

/-- Non-strict ordering `≤` on `Fin 2 → ℕ` is a primitive recursive relation. -/
theorem isPrimrecRel_le : IsPrimrecRel (fun x : Fin 2 → ℕ ↦ x 0 ≤ x 1) :=
  isPrimrecRel_binPred Primrec.nat_le

/-- Non-strict ordering `≥` on `Fin 2 → ℕ` is a primitive recursive relation. -/
theorem isPrimrecRel_ge : IsPrimrecRel (fun x : Fin 2 → ℕ ↦ x 0 ≥ x 1) :=
  isPrimrecRel_binPred Primrec.nat_le.swap

/-- Strict ordering `<` on `Fin 2 → ℕ` is a primitive recursive relation. -/
theorem isPrimrecRel_lt : IsPrimrecRel (fun x : Fin 2 → ℕ ↦ x 0 < x 1) :=
  isPrimrecRel_binPred Primrec.nat_lt

/-- Strict ordering `>` on `Fin 2 → ℕ` is a primitive recursive relation. -/
theorem isPrimrecRel_gt : IsPrimrecRel (fun x : Fin 2 → ℕ ↦ x 0 > x 1) :=
  isPrimrecRel_binPred Primrec.nat_lt.swap

private lemma isPrimrecRel_of_iff {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : IsPrimrecRel P) (h : ∀ x, P x ↔ Q x) : IsPrimrecRel Q :=
  isPrimrecRel_iff_primrecPred.2 ((isPrimrecRel_iff_primrecPred.1 hP).of_eq h)

private lemma isMuRecRel_of_iff {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : IsMuRecRel P) (h : ∀ x, P x ↔ Q x) : IsMuRecRel Q :=
  isMuRecRel_iff_computablePred.2 ((isMuRecRel_iff_computablePred.1 hP).of_eq h)

/-- Conjunction of primitive recursive relations is primitive recursive. -/
theorem IsPrimrecRel.and {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : IsPrimrecRel P) (hQ : IsPrimrecRel Q) : IsPrimrecRel fun x ↦ P x ∧ Q x :=
  isPrimrecRel_iff_primrecPred.2
    ((isPrimrecRel_iff_primrecPred.1 hP).and (isPrimrecRel_iff_primrecPred.1 hQ))

/-- Disjunction of primitive recursive relations is primitive recursive. -/
theorem IsPrimrecRel.or {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : IsPrimrecRel P) (hQ : IsPrimrecRel Q) : IsPrimrecRel fun x ↦ P x ∨ Q x :=
  isPrimrecRel_iff_primrecPred.2
    ((isPrimrecRel_iff_primrecPred.1 hP).or (isPrimrecRel_iff_primrecPred.1 hQ))

/-- Negation of a primitive recursive relation is primitive recursive. -/
theorem IsPrimrecRel.not {n : ℕ} {P : (Fin n → ℕ) → Prop} (hP : IsPrimrecRel P) :
    IsPrimrecRel fun x ↦ ¬ P x :=
  isPrimrecRel_iff_primrecPred.2 (isPrimrecRel_iff_primrecPred.1 hP).not

/-- Implication between primitive recursive relations is primitive recursive. -/
theorem IsPrimrecRel.imp {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : IsPrimrecRel P) (hQ : IsPrimrecRel Q) : IsPrimrecRel fun x ↦ P x → Q x :=
  isPrimrecRel_of_iff (hP.not.or hQ) fun _ ↦ imp_iff_not_or.symm

/-- Negation of a `μ`-recursive relation is `μ`-recursive. -/
theorem IsMuRecRel.not {n : ℕ} {P : (Fin n → ℕ) → Prop} (hP : IsMuRecRel P) :
    IsMuRecRel fun x ↦ ¬ P x :=
  isMuRecRel_iff_computablePred.2 (isMuRecRel_iff_computablePred.1 hP).not

/-- Conjunction of `μ`-recursive relations is `μ`-recursive. -/
theorem IsMuRecRel.and {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : IsMuRecRel P) (hQ : IsMuRecRel Q) : IsMuRecRel fun x ↦ P x ∧ Q x := by
  obtain ⟨f, hf, hPf⟩ := ComputablePred.computable_iff.1 (isMuRecRel_iff_computablePred.1 hP)
  obtain ⟨g, hg, hQg⟩ := ComputablePred.computable_iff.1 (isMuRecRel_iff_computablePred.1 hQ)
  exact isMuRecRel_iff_computablePred.2 <| ComputablePred.computable_iff.2
    ⟨fun x ↦ f x && g x, Primrec.and.to_comp.comp hf hg, by ext x; simp [hPf, hQg]⟩

/-- Disjunction of `μ`-recursive relations is `μ`-recursive. -/
theorem IsMuRecRel.or {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : IsMuRecRel P) (hQ : IsMuRecRel Q) : IsMuRecRel fun x ↦ P x ∨ Q x :=
  isMuRecRel_of_iff (hP.not.and hQ.not).not fun _ ↦ by tauto

/-- Implication between `μ`-recursive relations is `μ`-recursive. -/
theorem IsMuRecRel.imp {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : IsMuRecRel P) (hQ : IsMuRecRel Q) : IsMuRecRel fun x ↦ P x → Q x :=
  isMuRecRel_of_iff (hP.not.or hQ) fun _ ↦ imp_iff_not_or.symm

/-- Inclusive bounded existential quantification preserves primitive recursive relations. -/
theorem IsPrimrecRel.exists_le {n : ℕ} {R : (Fin (n + 1) → ℕ) → Prop} (hR : IsPrimrecRel R) :
    IsPrimrecRel fun args : Fin (n + 1) → ℕ ↦ ∃ x ≤ args 0, R (Fin.cons x (Fin.tail args)) := by
  have hbmin : IsPrimrecRel fun args : Fin (n + 1) → ℕ ↦ boundedMinRel R args ≤ args 0 := by
    refine isPrimrecRel_le.comp (g := Fin.cases (boundedMinRel R) (fun _ args ↦ args 0)) fun i ↦ ?_
    rcases fin_eq_zero_or_succ i with rfl | ⟨_, rfl⟩
    · exact isPrimrecTuple_boundedMinRel hR
    · exact .proj (n + 1) 0
  refine isPrimrecRel_of_iff hbmin fun args ↦ ?_
  rw [← Nat.lt_succ_iff, ← Fin.cons_self_tail args]
  simpa using boundedMinRel_lt_iff R (args 0) (Fin.tail args)

/-- Inclusive bounded universal quantification preserves primitive recursive relations. -/
theorem IsPrimrecRel.forall_le {n : ℕ} {R : (Fin (n + 1) → ℕ) → Prop} (hR : IsPrimrecRel R) :
    IsPrimrecRel fun args : Fin (n + 1) → ℕ ↦ ∀ x ≤ args 0, R (Fin.cons x (Fin.tail args)) :=
  isPrimrecRel_of_iff hR.not.exists_le.not fun _ ↦ by push Not; rfl

/-- Inclusive bounded existential quantification preserves `μ`-recursive relations. -/
theorem IsMuRecRel.exists_le {n : ℕ} {R : (Fin (n + 1) → ℕ) → Prop} (hR : IsMuRecRel R) :
    IsMuRecRel fun args : Fin (n + 1) → ℕ ↦ ∃ x ≤ args 0, R (Fin.cons x (Fin.tail args)) := by
  have hbmin : IsMuRecRel fun args : Fin (n + 1) → ℕ ↦ boundedMinRel R args ≤ args 0 := by
    refine isPrimrecRel_le.isMuRecRel.comp
      (g := Fin.cases (boundedMinRel R) (fun _ args ↦ args 0)) fun i ↦ ?_
    rcases fin_eq_zero_or_succ i with rfl | ⟨_, rfl⟩
    · exact isMuRecTuple_boundedMinRel hR
    · exact .proj (n + 1) 0
  refine isMuRecRel_of_iff hbmin fun args ↦ ?_
  rw [← Nat.lt_succ_iff, ← Fin.cons_self_tail args]
  simpa using boundedMinRel_lt_iff R (args 0) (Fin.tail args)

/-- Inclusive bounded universal quantification preserves `μ`-recursive relations. -/
theorem IsMuRecRel.forall_le {n : ℕ} {R : (Fin (n + 1) → ℕ) → Prop} (hR : IsMuRecRel R) :
    IsMuRecRel fun args : Fin (n + 1) → ℕ ↦ ∀ x ≤ args 0, R (Fin.cons x (Fin.tail args)) :=
  isMuRecRel_of_iff hR.not.exists_le.not fun _ ↦ by push Not; rfl

/-- Unbounded minimization of a relation `R : (Fin (n + 1) → ℕ) → Prop`, defined via `partMin` on
`1 - χ_R`: for `args = (x, ȳ)`, `partMinRel R args` returns the least `i ≥ x` with `R (i, ȳ)` if
such an `i` exists, and diverges otherwise. -/
noncomputable def partMinRel {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) : PartFn (n + 1) :=
  partMin fun z ↦ Part.some (1 - @relCharFn (n + 1) R (Classical.decPred R) z)

/-- Unbounded minimization of a relation starting at zero: `μ i : R(i, ȳ)`. -/
noncomputable def partMinRelZero {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) : PartFn n :=
  fun y ↦ partMinRel R (Fin.cons 0 y)

/-- Definitional unfolding of `partMinRel`. -/
theorem partMinRel_def {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) :
    partMinRel R = partMin fun z ↦ Part.some (1 - @relCharFn (n + 1) R (Classical.decPred R) z) :=
  rfl

/-- Definitional unfolding of `partMinRelZero`. -/
theorem partMinRelZero_def {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) (y : Fin n → ℕ) :
    partMinRelZero R y = partMinRel R (Fin.cons 0 y) := rfl

/-- `partMinRel R` agrees with `partMin` applied to `1 - relCharFn R` for any `DecidablePred R`
instance. -/
theorem partMinRel_eq_partMin {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) [DecidablePred R] :
    partMinRel R = partMin fun z ↦ Part.some (1 - relCharFn R z) := by
  dsimp only [partMinRel]; congr 1; funext z
  exact congrArg Part.some (congrArg (1 - ·) (relCharFn_congr R (Classical.decPred R) ‹_› z))

/-- Characterization of outputs belonging to `partMinRel R (Fin.cons x y)`. -/
@[simp, grind =]
theorem mem_partMinRel_iff {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop)
    (x : ℕ) (y : Fin n → ℕ) (i : ℕ) :
    i ∈ partMinRel R (Fin.cons x y) ↔
      x ≤ i ∧ R (Fin.cons i y) ∧ ∀ j, x ≤ j → j < i → ¬ R (Fin.cons j y) := by
  classical
  let gPart : PartFn (n + 1) := fun z ↦ Part.some (1 - relCharFn R z)
  have heq : partMinRel R = partMin gPart := partMinRel_eq_partMin R
  rw [heq, mem_partMin_iff]
  simp only [gPart, Part.mem_some_iff, ne_eq]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · simp only [relCharFn]; split_ifs with h <;> simp [h]
  · refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    simp only [relCharFn]; split_ifs with h <;> simp [h]

/-- Domain characterization for `partMinRel R (Fin.cons x y)`. -/
theorem partMinRel_dom_iff {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) (x : ℕ) (y : Fin n → ℕ) :
    (partMinRel R (Fin.cons x y)).Dom ↔ ∃ i ≥ x, R (Fin.cons i y) := by
  classical
  rw [Part.dom_iff_mem]
  refine ⟨fun ⟨i, hi⟩ ↦ let ⟨hxi, hRi, _⟩ := (mem_partMinRel_iff R x y i).1 hi; ⟨i, hxi, hRi⟩,
    fun ⟨i₀, hxi₀, hRi₀⟩ ↦ ?_⟩
  have hex : ∃ k, R (Fin.cons (x + k) y) := ⟨i₀ - x, by simpa [Nat.add_sub_of_le hxi₀] using hRi₀⟩
  refine ⟨x + Nat.find hex, (mem_partMinRel_iff R x y (x + Nat.find hex)).2
    ⟨Nat.le_add_right x _, Nat.find_spec hex, fun j hxj hjk ↦ ?_⟩⟩
  rw [← Nat.add_sub_of_le hxj]; exact Nat.find_min hex (by omega)

/-- Characterization of outputs belonging to `partMinRelZero R y`. -/
@[simp, grind =]
theorem mem_partMinRelZero_iff {n : ℕ} (R : (Fin (n + 1) → ℕ) → Prop) (y : Fin n → ℕ) (i : ℕ) :
    i ∈ partMinRelZero R y ↔ R (Fin.cons i y) ∧ ∀ j < i, ¬ R (Fin.cons j y) := by
  dsimp only [partMinRelZero]; rw [mem_partMinRel_iff]; simp

/-- Unbounded minimization of a `μ`-recursive relation is `μ`-recursive. -/
theorem isMuRecTuple_partMinRel {n : ℕ} {R : (Fin (n + 1) → ℕ) → Prop} (hR : IsMuRecRel R) :
    IsMuRecTuple (partMinRel R) := by
  obtain ⟨inst, hchar⟩ := hR
  rw [@partMinRel_eq_partMin n R inst]
  refine .min (isMuRecTuple_comp_total
    (g := Fin.cases (fun _ ↦ 1) (fun _ z ↦ @relCharFn (n + 1) R inst z))
    isPrimrecTuple_dotSub.isMuRecTuple fun i ↦ ?_)
  rcases fin_eq_zero_or_succ i with rfl | ⟨_, rfl⟩
  · exact .const (n + 1) 1
  · exact hchar

/-! ### Primitive recursive sequence encodings and concatenation -/

/-- A primitive recursive sequence encoding of finite lists of natural numbers into `ℕ`. -/
structure PrimrecEncoding where
  /-- Encodes a finite sequence of natural numbers as a natural number. -/
  encodeSeq : List ℕ → ℕ
  /-- Predicate recognizing valid sequence codes. -/
  seq : ℕ → Prop
  /-- Length extractor on sequence codes. -/
  lh : ℕ → ℕ
  /-- Appends one element to an encoded sequence. -/
  app : ℕ → ℕ → ℕ
  /-- Projects the `i`-th element of an encoded sequence. -/
  proj : ℕ → ℕ → ℕ
  /-- Sequence encoding is injective. -/
  encodeSeq_injective : Function.Injective encodeSeq
  /-- `seq u` holds if and only if `u` is the code of some finite sequence. -/
  seq_iff (u : ℕ) : seq u ↔ ∃ l : List ℕ, encodeSeq l = u
  /-- The predicate `seq` is primitive recursive. -/
  primrecPred_seq : PrimrecPred seq
  /-- For every fixed arity `n`, `n`-tuple encoding is primitive recursive. -/
  primrec_encodeSeq_ofFn (n : ℕ) : Primrec fun x : Fin n → ℕ ↦ encodeSeq (List.ofFn x)
  /-- Every entry of a sequence is strictly smaller than its sequence code. -/
  lt_encodeSeq (l : List ℕ) (i : Fin l.length) : l[i] < encodeSeq l
  /-- The length function `lh` is primitive recursive. -/
  primrec_lh : Primrec lh
  /-- The append function `app` is binary primitive recursive. -/
  primrec₂_app : Primrec₂ app
  /-- The projection function `proj` is binary primitive recursive. -/
  primrec₂_proj : Primrec₂ proj
  /-- `lh` recovers the length of an encoded sequence. -/
  lh_encodeSeq (l : List ℕ) : lh (encodeSeq l) = l.length
  /-- `app` corresponds to appending a singleton list `[y]`. -/
  app_encodeSeq (l : List ℕ) (y : ℕ) : app (encodeSeq l) y = encodeSeq (l ++ [y])
  /-- `proj` recovers the `i`-th entry of an encoded sequence. -/
  proj_encodeSeq (l : List ℕ) (i : Fin l.length) : proj (encodeSeq l) i = l[i]

namespace PrimrecEncoding

variable (enc : PrimrecEncoding)

/-- The code `⟨ε⟩` of the empty sequence. -/
def emptySeq : ℕ := enc.encodeSeq []

/-- Definitional unfolding of `PrimrecEncoding.emptySeq`. -/
theorem emptySeq_def : enc.emptySeq = enc.encodeSeq [] := rfl

/-- `enc.emptySeq` is a valid sequence code. -/
theorem seq_emptySeq : enc.seq enc.emptySeq := (enc.seq_iff enc.emptySeq).2 ⟨[], rfl⟩

/-- The length of `enc.emptySeq` is `0`. -/
@[simp]
theorem lh_emptySeq : enc.lh enc.emptySeq = 0 := by simpa [emptySeq] using enc.lh_encodeSeq []

/-- Encodes an `n`-tuple `x : Fin n → ℕ` using `enc.encodeSeq`. -/
def encodeTuple {n : ℕ} (x : Fin n → ℕ) : ℕ := enc.encodeSeq (List.ofFn x)

/-- Definitional unfolding of `PrimrecEncoding.encodeTuple`. -/
theorem encodeTuple_def {n : ℕ} (x : Fin n → ℕ) : enc.encodeTuple x = enc.encodeSeq (List.ofFn x) :=
  rfl

/-- Encoding `n`-tuples is primitive recursive for every `n`. -/
theorem primrec_encodeTuple (n : ℕ) : Primrec (@enc.encodeTuple n) := enc.primrec_encodeSeq_ofFn n

/-- Encoding `n`-tuples is injective. -/
theorem encodeTuple_injective {n : ℕ} : Function.Injective (@enc.encodeTuple n) :=
  fun _ _ h ↦ List.ofFn_injective (enc.encodeSeq_injective h)

/-- Every encoded `n`-tuple is a valid sequence code. -/
theorem seq_encodeTuple {n : ℕ} (x : Fin n → ℕ) : enc.seq (enc.encodeTuple x) :=
  (enc.seq_iff _).2 ⟨List.ofFn x, rfl⟩

/-- The length of an encoded `n`-tuple is `n`. -/
@[simp]
theorem lh_encodeTuple {n : ℕ} (x : Fin n → ℕ) : enc.lh (enc.encodeTuple x) = n := by
  simp [encodeTuple, enc.lh_encodeSeq]

/-- Projecting the `i`-th entry of an encoded `n`-tuple recovers `x i`. -/
@[simp]
theorem proj_encodeTuple {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    enc.proj (enc.encodeTuple x) i = x i := by
  simpa [encodeTuple] using enc.proj_encodeSeq (List.ofFn x) ⟨i, by simp⟩

/-- Every entry `x i` is strictly less than `enc.encodeTuple x`. -/
theorem lt_encodeTuple {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : x i < enc.encodeTuple x := by
  simpa [encodeTuple] using enc.lt_encodeSeq (List.ofFn x) ⟨i, by simp⟩

/-- Two-step nested projection `(u)_{i, j} = proj (proj u i) j`. -/
def proj₂ (u i j : ℕ) : ℕ := enc.proj (enc.proj u i) j

/-- Definitional unfolding of `PrimrecEncoding.proj₂`. -/
theorem proj₂_def (u i j : ℕ) : enc.proj₂ u i j = enc.proj (enc.proj u i) j := rfl

/-- Three-step nested projection `(u)_{i, j, k} = proj (proj (proj u i) j) k`. -/
def proj₃ (u i j k : ℕ) : ℕ := enc.proj (enc.proj₂ u i j) k

/-- Definitional unfolding of `PrimrecEncoding.proj₃`. -/
theorem proj₃_def (u i j k : ℕ) : enc.proj₃ u i j k = enc.proj (enc.proj₂ u i j) k := rfl

/-- Composition of `enc.proj` with primitive recursive functions is primitive recursive. -/
theorem primrec_proj {α : Type*} [Primcodable α] {u i : α → ℕ}
    (hu : Primrec u) (hi : Primrec i) : Primrec fun a ↦ enc.proj (u a) (i a) :=
  enc.primrec₂_proj.comp hu hi

/-- Composition of `enc.proj₂` with primitive recursive functions is primitive recursive. -/
theorem primrec_proj₂ {α : Type*} [Primcodable α] {u i j : α → ℕ}
    (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a ↦ enc.proj₂ (u a) (i a) (j a) :=
  enc.primrec_proj (enc.primrec_proj hu hi) hj

/-- Composition of `enc.proj₃` with primitive recursive functions is primitive recursive. -/
theorem primrec_proj₃ {α : Type*} [Primcodable α] {u i j k : α → ℕ}
    (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) :
    Primrec fun a ↦ enc.proj₃ (u a) (i a) (j a) (k a) :=
  enc.primrec_proj (enc.primrec_proj₂ hu hi hj) hk

/-- Auxiliary iteration appending the first `k` entries of `v` onto `u`. -/
def concatAux (u v : ℕ) : ℕ → ℕ
  | 0 => u
  | k + 1 => enc.app (concatAux u v k) (enc.proj v k)

/-- Concatenation `u * v` of encoded sequences, defined by iterating `enc.app` along the entries
of `v`. -/
def concat (u v : ℕ) : ℕ := enc.concatAux u v (enc.lh v)

/-- Definitional unfolding of `PrimrecEncoding.concat`. -/
theorem concat_def (u v : ℕ) : enc.concat u v = enc.concatAux u v (enc.lh v) := rfl

/-- Sequence concatenation `enc.concat` is binary primitive recursive. -/
theorem primrec₂_concat : Primrec₂ enc.concat := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦ enc.app q.2 (enc.proj p.2 q.1) :=
    (enc.primrec₂_app.comp (Primrec.snd.comp Primrec.snd)
      (enc.primrec₂_proj.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))).to₂
  have h : Primrec fun p : ℕ × ℕ ↦ enc.concat p.1 p.2 := by
    refine (Primrec.nat_rec' (enc.primrec_lh.comp Primrec.snd) Primrec.fst hstep).of_eq ?_
    rintro ⟨u, v⟩; dsimp only [concat]
    induction enc.lh v with | zero => rfl | succ k ih => exact congrArg (fun a ↦ enc.app a _) ih
  exact h.to₂

private lemma concatAux_encodeSeq (l₁ l₂ : List ℕ) :
    ∀ k ≤ l₂.length,
      enc.concatAux (enc.encodeSeq l₁) (enc.encodeSeq l₂) k = enc.encodeSeq (l₁ ++ l₂.take k)
  | 0, _ => by simp [concatAux]
  | k + 1, hk => by
    have hk' : k < l₂.length := Nat.lt_of_succ_le hk
    have htake : List.take (k + 1) l₂ = List.take k l₂ ++ [l₂[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk']; rfl
    rw [concatAux, concatAux_encodeSeq l₁ l₂ k (Nat.le_of_lt hk'),
      enc.proj_encodeSeq l₂ ⟨k, hk'⟩, enc.app_encodeSeq, List.append_assoc]
    simp only [Fin.getElem_fin, ← htake]

/-- Concatenation of two encoded sequences encodes the appended list `l₁ ++ l₂`. -/
@[simp]
theorem concat_encodeSeq (l₁ l₂ : List ℕ) :
    enc.concat (enc.encodeSeq l₁) (enc.encodeSeq l₂) = enc.encodeSeq (l₁ ++ l₂) := by
  rw [concat_def, enc.lh_encodeSeq, concatAux_encodeSeq enc l₁ l₂ l₂.length le_rfl,
    List.take_length]

end PrimrecEncoding

/-! ### Classical prime-power encoding -/

section ClassicalPrime

private noncomputable abbrev primeEncodeSeq (l : List ℕ) : ℕ :=
  ∏ i : Fin l.length, (Nat.nth Nat.Prime i) ^ (l[i] + 1)

private noncomputable abbrev primeLh (u : ℕ) : ℕ :=
  Nat.boundedMin (fun m ↦ m) (fun m i ↦ ¬ (Nat.nth Nat.Prime i ∣ m)) u

private noncomputable abbrev primeProj (u i : ℕ) : ℕ :=
  Nat.boundedMin (fun p : ℕ × ℕ ↦ p.1) (fun p e ↦ ¬ ((Nat.nth Nat.Prime p.2) ^ (e + 2) ∣ p.1))
    (u, i)

private noncomputable abbrev primeApp (u y : ℕ) : ℕ :=
  u * (Nat.nth Nat.Prime (primeLh u)) ^ (y + 1)

private abbrev primeSeq (u : ℕ) : Prop :=
  u = ∏ i ∈ Finset.range (primeLh u), (Nat.nth Nat.Prime i) ^ (primeProj u i + 1)

private lemma fin_prod_congr_len {n m : ℕ} (h : n = m) (f : Fin n → ℕ) (g : Fin m → ℕ)
    (hfg : ∀ (i : ℕ) (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    (∏ i : Fin n, f i) = ∏ i : Fin m, g i := by
  subst h; exact Finset.prod_congr rfl fun i _ ↦ hfg i.val i.isLt

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma primeEncodeSeq_pos (l : List ℕ) : 0 < primeEncodeSeq l :=
  Finset.prod_pos fun i _ ↦ pow_pos (Nat.prime_nth_prime i).pos _

private lemma lt_primeEncodeSeq (l : List ℕ) (i : Fin l.length) : l[i] < primeEncodeSeq l :=
  lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_of_lt Nat.lt_two_pow_self)) (Nat.pow_le_pow_left (Nat.prime_nth_prime i).two_le _))
    (Nat.le_of_dvd (primeEncodeSeq_pos l) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))

private lemma length_lt_primeEncodeSeq (l : List ℕ) : l.length < primeEncodeSeq l := by
  have h1 : l.length < 2 ^ l.length := Nat.lt_two_pow_self
  have h2 : 2 ^ l.length = ∏ _ : Fin l.length, 2 := by simp
  refine lt_of_lt_of_le (h2 ▸ h1) (finset_prod_le_prod Finset.univ _ _ fun i _ ↦ ?_)
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ (Nat.nth Nat.Prime i) ^ 1 := Nat.pow_le_pow_left (Nat.prime_nth_prime i).two_le 1
    _ ≤ (Nat.nth Nat.Prime i) ^ (l[i] + 1) :=
      Nat.pow_le_pow_right (Nat.prime_nth_prime i).pos (Nat.le_add_left 1 _)

private lemma prime_dvd_finset_prod {ι : Type*} {q : ℕ} (hq : q.Prime)
    (s : Finset ι) (f : ι → ℕ) (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact absurd hdvd hq.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · obtain ⟨i, his, hqi⟩ := ih hqs; exact ⟨i, Finset.mem_insert_of_mem his, hqi⟩

private lemma prime_dvd_primeEncodeSeq_iff {q : ℕ} (hq : q.Prime) (l : List ℕ) :
    q ∣ primeEncodeSeq l ↔ ∃ i : Fin l.length, q = Nat.nth Nat.Prime i := by
  constructor
  · intro hdvd
    obtain ⟨i, _, hqi⟩ := prime_dvd_finset_prod hq Finset.univ _ hdvd
    rcases (Nat.prime_nth_prime i).eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hqi) with rfl | heq
    · exact absurd hq Nat.not_prime_one
    · exact ⟨i, heq⟩
  · rintro ⟨i, rfl⟩; exact dvd_trans (by simp) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

private lemma not_pow_add_two_dvd_primeEncodeSeq (l : List ℕ) (i : Fin l.length) :
    ¬ ((Nat.nth Nat.Prime i) ^ (l[i] + 2) ∣ primeEncodeSeq l) := by
  intro hdvd
  let p := Nat.nth Nat.Prime i
  have hp : p.Prime := Nat.prime_nth_prime i
  have hsplit : primeEncodeSeq l =
      p ^ (l[i] + 1) * ∏ j ∈ Finset.univ.erase i, (Nat.nth Nat.Prime j) ^ (l[j] + 1) := by
    simpa [primeEncodeSeq, p] using (Finset.mul_prod_erase Finset.univ
      (fun j : Fin l.length ↦ (Nat.nth Nat.Prime j) ^ (l[j] + 1)) (Finset.mem_univ i)).symm
  rw [hsplit, show l[i] + 2 = (l[i] + 1) + 1 by omega, pow_succ] at hdvd
  obtain ⟨j, hj, hpj⟩ := prime_dvd_finset_prod hp _ _
    ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)).mp hdvd)
  rcases (Nat.prime_nth_prime j).eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hpj) with h1 | heq
  · exact absurd h1 hp.ne_one
  · exact (Finset.ne_of_mem_erase hj)
      (Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime heq)).symm

private lemma primeEncodeSeq_len_le {l₁ l₂ : List ℕ}
    (h : primeEncodeSeq l₁ = primeEncodeSeq l₂) : l₁.length ≤ l₂.length := by
  by_contra! hlt
  have hdvd : Nat.nth Nat.Prime l₂.length ∣ primeEncodeSeq l₁ :=
    (prime_dvd_primeEncodeSeq_iff (Nat.prime_nth_prime l₂.length) l₁).2 ⟨⟨l₂.length, hlt⟩, rfl⟩
  rw [h] at hdvd
  obtain ⟨j, hj⟩ := (prime_dvd_primeEncodeSeq_iff (Nat.prime_nth_prime l₂.length) l₂).1 hdvd
  have heq := Nat.nth_injective Nat.infinite_setOfPred_prime hj; omega

private lemma primeEncodeSeq_get_le {l₁ l₂ : List ℕ}
    (h : primeEncodeSeq l₁ = primeEncodeSeq l₂)
    (k : ℕ) (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) : l₁[k] ≤ l₂[k] := by
  by_contra! hlt
  have hdvd : (Nat.nth Nat.Prime k) ^ (l₂[k] + 2) ∣ primeEncodeSeq l₁ :=
    dvd_trans (pow_dvd_pow (Nat.nth Nat.Prime k) (by simp only [Fin.getElem_fin]; omega))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨k, hk₁⟩ : Fin l₁.length)))
  rw [h] at hdvd; exact not_pow_add_two_dvd_primeEncodeSeq l₂ ⟨k, hk₂⟩ hdvd

private theorem primeEncodeSeq_injective :
    Function.Injective (fun l : List ℕ ↦ primeEncodeSeq l) := by
  intro l₁ l₂ h; dsimp only at h
  exact List.ext_getElem (le_antisymm (primeEncodeSeq_len_le h) (primeEncodeSeq_len_le h.symm))
    fun k hk₁ hk₂ ↦
      le_antisymm (primeEncodeSeq_get_le h k hk₁ hk₂) (primeEncodeSeq_get_le h.symm k hk₂ hk₁)

private lemma primeLh_primeEncodeSeq (l : List ℕ) : primeLh (primeEncodeSeq l) = l.length := by
  have hnot_len : ¬ (Nat.nth Nat.Prime l.length ∣ primeEncodeSeq l) := by
    intro hdvd
    obtain ⟨j, hj⟩ := (prime_dvd_primeEncodeSeq_iff (Nat.prime_nth_prime l.length) l).1 hdvd
    have heq := Nat.nth_injective Nat.infinite_setOfPred_prime hj; omega
  refine le_antisymm (@Nat.boundedMin_le_of_lt _ (fun m ↦ m) _ _ _ _
    (length_lt_primeEncodeSeq l) hnot_len) ?_
  by_contra! hlt
  exact (Nat.boundedMin_spec (b := fun m ↦ m) (R := fun m i ↦ ¬ (Nat.nth Nat.Prime i ∣ m))
    ⟨l.length, length_lt_primeEncodeSeq l, hnot_len⟩)
    ((prime_dvd_primeEncodeSeq_iff (Nat.prime_nth_prime _) l).2
      ⟨⟨primeLh (primeEncodeSeq l), hlt⟩, rfl⟩)

private lemma primeProj_primeEncodeSeq (l : List ℕ) (i : Fin l.length) :
    primeProj (primeEncodeSeq l) i = l[i] := by
  refine le_antisymm (@Nat.boundedMin_le_of_lt _ (fun p : ℕ × ℕ ↦ p.1) _ _ _ _
    (lt_primeEncodeSeq l i) (not_pow_add_two_dvd_primeEncodeSeq l i)) ?_
  by_contra! hlt
  exact (Nat.boundedMin_spec (b := fun p : ℕ × ℕ ↦ p.1)
    (R := fun p e ↦ ¬ ((Nat.nth Nat.Prime p.2) ^ (e + 2) ∣ p.1))
    (a := (primeEncodeSeq l, (i : ℕ)))
    ⟨l[i], lt_primeEncodeSeq l i, not_pow_add_two_dvd_primeEncodeSeq l i⟩)
    (dvd_trans (pow_dvd_pow (Nat.nth Nat.Prime i) (Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))

private lemma primeApp_primeEncodeSeq (l : List ℕ) (y : ℕ) :
    primeApp (primeEncodeSeq l) y = primeEncodeSeq (l ++ [y]) := by
  dsimp only [primeApp]
  rw [primeLh_primeEncodeSeq l]
  dsimp only [primeEncodeSeq]
  have hlen : (l ++ [y]).length = l.length + 1 := by simp
  rw [fin_prod_congr_len hlen _ (fun i : Fin (l.length + 1) ↦
    (Nat.nth Nat.Prime i) ^ ((l ++ [y])[i.val]'(by simp [i.isLt]) + 1)) (fun _ _ ↦ rfl),
    Fin.prod_univ_castSucc]
  simp

private lemma primeSeq_iff (u : ℕ) : primeSeq u ↔ ∃ l : List ℕ, primeEncodeSeq l = u := by
  constructor
  · intro hu
    let l : List ℕ := List.ofFn fun i : Fin (primeLh u) ↦ primeProj u i
    refine ⟨l, ?_⟩
    dsimp only [primeEncodeSeq]
    rw [fin_prod_congr_len List.length_ofFn _
      (fun i : Fin (primeLh u) ↦ (Nat.nth Nat.Prime i) ^ (primeProj u i + 1))
      (fun k hk ↦ by simp [l]),
      Fin.prod_univ_eq_prod_range (fun k ↦ (Nat.nth Nat.Prime k) ^ (primeProj u k + 1)) (primeLh u)]
    exact hu.symm
  · rintro ⟨l, rfl⟩
    dsimp only [primeSeq]
    rw [primeLh_primeEncodeSeq l, ← Fin.prod_univ_eq_prod_range
      (fun i ↦ (Nat.nth Nat.Prime i) ^ (primeProj (primeEncodeSeq l) i + 1)) l.length]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [primeProj_primeEncodeSeq l i]

private lemma primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private lemma primrec_primeLh : Primrec (fun u ↦ primeLh u) :=
  Primrec.nat_boundedMin Primrec.id
    (Primrec.nat_dvd.comp (Primrec.nat_nth_prime.comp Primrec.snd) Primrec.fst).not

private lemma primrec₂_primeProj : Primrec₂ (fun u i ↦ primeProj u i) := by
  have hrel : PrimrecRel fun (p : ℕ × ℕ) (e : ℕ) ↦ ¬ ((Nat.nth Nat.Prime p.2) ^ (e + 2) ∣ p.1) :=
    (Primrec.nat_dvd.comp (primrec₂_pow.comp
      (Primrec.nat_nth_prime.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))) (Primrec.fst.comp Primrec.fst)).not
  exact (Primrec.nat_boundedMin Primrec.fst hrel).to₂

private lemma primrec₂_primeApp : Primrec₂ (fun u y ↦ primeApp u y) :=
  (Primrec.nat_mul.comp Primrec.fst
    (primrec₂_pow.comp (Primrec.nat_nth_prime.comp (primrec_primeLh.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd))).to₂

private lemma primrecPred_primeSeq : PrimrecPred (fun u ↦ primeSeq u) := by
  have hg : Primrec₂ fun (u i : ℕ) ↦ (Nat.nth Nat.Prime i) ^ (primeProj u i + 1) :=
    (primrec₂_pow.comp (Primrec.nat_nth_prime.comp Primrec.snd)
      (Primrec.succ.comp primrec₂_primeProj)).to₂
  exact Primrec.eq.comp Primrec.id (Primrec.finset_prod_range primrec_primeLh hg)

private lemma primrec_primeEncodeSeq_ofFn (n : ℕ) :
    Primrec fun x : Fin n → ℕ ↦ primeEncodeSeq (List.ofFn x) := by
  have hlist : Primrec fun x : Fin n → ℕ ↦ List.ofFn x :=
    Primrec.list_ofFn fun i ↦ Primrec.fin_app.comp .id (.const i)
  have hg : Primrec₂ fun (x : Fin n → ℕ) (i : ℕ) ↦
      (Nat.nth Nat.Prime i) ^ ((List.ofFn x).getD i 0 + 1) :=
    (primrec₂_pow.comp (Primrec.nat_nth_prime.comp Primrec.snd)
      (Primrec.succ.comp ((Primrec.list_getD 0).comp (hlist.comp Primrec.fst) Primrec.snd))).to₂
  refine (Primrec.finset_prod_range (Primrec.const n) hg).of_eq fun x ↦ ?_
  dsimp only [primeEncodeSeq]
  rw [fin_prod_congr_len List.length_ofFn _
    (fun i : Fin n ↦ (Nat.nth Nat.Prime i) ^ ((List.ofFn x).getD i 0 + 1))
    (fun k hk ↦ by
      have hkn : k < n := by simpa using hk
      simp only [Fin.getElem_fin, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn]
      rw [dite_eq_left hkn]; rfl),
    Fin.prod_univ_eq_prod_range (fun k ↦ (Nat.nth Nat.Prime k) ^ ((List.ofFn x).getD k 0 + 1)) n]

/-- The classical prime-power Gödel sequence encoding
`⟨x_0, ..., x_{n-1}⟩ = p_0^{x_0 + 1} ⋯ p_{n-1}^{x_{n-1} + 1}` with `⟨ε⟩ = 1`. -/
noncomputable def classicalPrimeEncoding : PrimrecEncoding where
  encodeSeq l := ∏ i : Fin l.length, (Nat.nth Nat.Prime i) ^ (l[i] + 1)
  seq u :=
    u = ∏ i ∈ Finset.range (Nat.boundedMin (fun m ↦ m) (fun m i ↦ ¬ (Nat.nth Nat.Prime i ∣ m)) u),
      (Nat.nth Nat.Prime i) ^
        (Nat.boundedMin (fun p : ℕ × ℕ ↦ p.1)
          (fun p e ↦ ¬ ((Nat.nth Nat.Prime p.2) ^ (e + 2) ∣ p.1)) (u, i) + 1)
  lh u := Nat.boundedMin (fun m ↦ m) (fun m i ↦ ¬ (Nat.nth Nat.Prime i ∣ m)) u
  app u y :=
    u * (Nat.nth Nat.Prime
      (Nat.boundedMin (fun m ↦ m) (fun m i ↦ ¬ (Nat.nth Nat.Prime i ∣ m)) u)) ^ (y + 1)
  proj u i :=
    Nat.boundedMin (fun p : ℕ × ℕ ↦ p.1)
      (fun p e ↦ ¬ ((Nat.nth Nat.Prime p.2) ^ (e + 2) ∣ p.1)) (u, i)
  encodeSeq_injective := by exact primeEncodeSeq_injective
  seq_iff := by exact primeSeq_iff
  primrecPred_seq := by exact primrecPred_primeSeq
  primrec_encodeSeq_ofFn := by exact primrec_primeEncodeSeq_ofFn
  lt_encodeSeq := by exact lt_primeEncodeSeq
  primrec_lh := by exact primrec_primeLh
  primrec₂_app := by exact primrec₂_primeApp
  primrec₂_proj := by exact primrec₂_primeProj
  lh_encodeSeq := by exact primeLh_primeEncodeSeq
  app_encodeSeq := by exact primeApp_primeEncodeSeq
  proj_encodeSeq := by exact primeProj_primeEncodeSeq

/-- Definitional unfolding of `classicalPrimeEncoding.encodeSeq`. -/
theorem classicalPrimeEncoding_encodeSeq (l : List ℕ) :
    classicalPrimeEncoding.encodeSeq l =
      ∏ i : Fin l.length, (Nat.nth Nat.Prime i) ^ (l[i] + 1) := rfl

/-- Under `classicalPrimeEncoding`, the empty sequence has code `1`. -/
@[simp]
theorem classicalPrimeEncoding_empty : classicalPrimeEncoding.encodeSeq [] = 1 := by
  simp [classicalPrimeEncoding]

/-- Under `classicalPrimeEncoding`, prepending `a` to `l` multiplies by `2^(a + 1)` and shifts
the prime indices by `1`. -/
theorem classicalPrimeEncoding_encodeSeq_cons (a : ℕ) (l : List ℕ) :
    classicalPrimeEncoding.encodeSeq (a :: l) =
      2 ^ (a + 1) * ∏ i : Fin l.length, (Nat.nth Nat.Prime (i + 1)) ^ (l[i] + 1) := by
  dsimp only [classicalPrimeEncoding]; simp only [List.length_cons]; rw [Fin.prod_univ_succ]; simp

/-- Under `classicalPrimeEncoding`, encoding an `n`-tuple `x : Fin n → ℕ` yields
`∏ i : Fin n, p_i ^ (x i + 1)`. -/
theorem classicalPrimeEncoding_encodeSeq_ofFn {n : ℕ} (x : Fin n → ℕ) :
    classicalPrimeEncoding.encodeSeq (List.ofFn x) =
      ∏ i : Fin n, (Nat.nth Nat.Prime i) ^ (x i + 1) :=
  fin_prod_congr_len List.length_ofFn _ _ (fun k hk ↦ by simp)

end ClassicalPrime

end Papers.arxiv_2511_01414
