module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Chunming Tang, Cuiling Fan,
   "Capacity-Achieving Codes for Noisy Insertion Channels", arXiv:2509.24161 (v2),
   https://arxiv.org/abs/2509.24161v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.LiminfLimsup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Descendant Cones, and Signatures for Noisy Insertion Channels

This module formalizes Section 2 and the signature theory of Section 3 of Liu, Tang, and Fan,
*Capacity-Achieving Codes for Noisy Insertion Channels* (`arXiv:2509.24161v2`):
1. **Alphabet and complement operations**: fixed-point-free involutive complement operations
   `IsComplementOp`, the canonical complement $\overline{u} = q - 1 - u$ (`complSymbol`) on
   $\mathbb{Z}_q \cong \mathrm{Fin}\,q$ for even $q$, and string complementation `complWord`.
2. **Insertion operators and descendant cones**: complement insertion $T^c_i$ (`complInsertAt`),
   $1$-tandem duplication $T^t_i$ (`tandemDupAt`), random point insertion (`IsRandomInsertion`),
   and the descendant cones $D_c^*(x)$ (`cDescendantCone`), $D_t^*(x)$ (`tDescendantCone`),
   $D_{ct}^*(x)$ (`ctDescendantCone`), $D_{ct}^{*(1)}(x)$ (`noisyOneDescendantCone`), and
   $D_{ct}^{*(\le 1)}(x)$ (`noisyDescendantCone`), together with the concrete derivations in
   Examples 1 and 2.
3. **Channel codes, rates, and coding capacities**: exact complement insertion-correcting codes
   (`IsComplInsCode`), noisy insertion-correcting codes (`IsNoisyInsCode`), code rate
   $R(\mathcal{C}) = \frac{1}{n}\log_q |\mathcal{C}|$ (`codeRate`), and the asymptotic capacities
   $\mathsf{cap}_q^{\mathrm{exact}}$ (`exactComplCapacity`) and $\mathsf{cap}_q^{\mathrm{noisy}}$
   (`noisyInsCapacity`).
4. **Signatures, irreducible sequences, and single-noise signature alterations**: the collapsing
   signature map $\sigma(x)$ (`signature`), irreducible words $\mathrm{Irr}(n)$ (`IsIrreducible`,
   `irrWords`) with adjacent-pair characterization (`isIrreducible_iff_forall_adj`) and exact
   enumeration $|\mathrm{Irr}(n)| = q(q-2)^{n-1}$ (`card_irrWords`), invariance of $\sigma$ on
   $D_{ct}^*(x)$ (`signature_eq_of_mem_ctDescendantCone`), the common-descendant signature
   characterization $D_{ct}^*(x) \cap D_{ct}^*(y) \neq \emptyset \iff \sigma(x) = \sigma(y)$
   (`ctDescendantCone_inter_nonempty_iff_signature_eq`), and the classification of signature
   changes under a single random insertion (`signature_mem_noisyDescendantCone_cases`).

## Main declarations

* `Papers.arxiv_2509_24161.IsComplementOp`, `Papers.arxiv_2509_24161.complSymbol`,
  `Papers.arxiv_2509_24161.complWord`: complement operations on $\mathbb{Z}_q$ and strings.
* `Papers.arxiv_2509_24161.complInsertAt`, `Papers.arxiv_2509_24161.tandemDupAt`,
  `Papers.arxiv_2509_24161.IsRandomInsertion`: complement insertion $T^c_i$, $1$-tandem
  duplication $T^t_i$, and single random symbol insertion.
* `Papers.arxiv_2509_24161.cDescendantCone`, `Papers.arxiv_2509_24161.tDescendantCone`,
  `Papers.arxiv_2509_24161.ctDescendantCone`, `Papers.arxiv_2509_24161.noisyOneDescendantCone`,
  `Papers.arxiv_2509_24161.noisyDescendantCone`: descendant cones $D_c^*(x)$, $D_t^*(x)$,
  $D_{ct}^*(x)$, $D_{ct}^{*(1)}(x)$, and $D_{ct}^{*(\le 1)}(x)$.
* `Papers.arxiv_2509_24161.IsComplInsCode`, `Papers.arxiv_2509_24161.IsNoisyInsCode`,
  `Papers.arxiv_2509_24161.codeRate`, `Papers.arxiv_2509_24161.exactComplCapacity`,
  `Papers.arxiv_2509_24161.noisyInsCapacity`: error-correcting code predicates, rates, and
  asymptotic capacities.
* `Papers.arxiv_2509_24161.signature`,
  `Papers.arxiv_2509_24161.signature_eq_iff_exists_blockDecomp`,
  `Papers.arxiv_2509_24161.IsIrreducible`, `Papers.arxiv_2509_24161.irrWords`,
  `Papers.arxiv_2509_24161.isIrreducible_iff_forall_adj`,
  `Papers.arxiv_2509_24161.card_irrWords`: signatures and irreducible sequences.
* `Papers.arxiv_2509_24161.signature_eq_of_mem_ctDescendantCone`,
  `Papers.arxiv_2509_24161.cDescendantCone_inter_nonempty_iff_signature_eq`,
  `Papers.arxiv_2509_24161.ctDescendantCone_inter_nonempty_iff_signature_eq`: signature
  invariance and common-descendant cone characterizations.
* `Papers.arxiv_2509_24161.IsPointInsertion`, `Papers.arxiv_2509_24161.IsComplPointSub`,
  `Papers.arxiv_2509_24161.IsTwoBurstInsertion`,
  `Papers.arxiv_2509_24161.signature_mem_noisyDescendantCone_cases`: classification of signature
  errors induced by at most one random insertion.

## Source correspondence

* `Capacity-Achieving_Codes_for_Noisy_Insertion_Channels_20260311164203.tex` (`arXiv:2509.24161v2`):
  * Section 2, Definition 1 (line 118): `IsComplementOp`, `complSymbol`,
    `isComplementOp_complSymbol`, `complWord`.
  * Section 2, Equations (1)–(3) (lines 124–152): `complInsertAt`, `tandemDupAt`,
    `cDescendantCone`, `tDescendantCone`, `ctDescendantCone`, `noisyOneDescendantCone`,
    `noisyDescendantCone`.
  * Section 2, Example 1 (`\label{example RC}`, line 144) and Example 2 (`\label{example NRC}`,
    line 154): `example1_ctDescendant`, `example2_noisyDescendant`.
  * Section 2, Definitions 2–4 (lines 159–182): `IsComplInsCode`, `IsNoisyInsCode`, `codeRate`,
    `maxComplInsCodeSize`, `maxNoisyInsCodeSize`, `exactComplCapacity`, `noisyInsCapacity`.
  * Section 3, Definition 5 (line 191), Example 3 (line 197), Theorem 1
    (line 202): `inSymbolPlus`, `signature`, `signature_eq_iff_exists_blockDecomp`,
    `IsIrreducible`, `irrWords`, `example3_signature_x`, `example3_signature_y`,
    `isIrreducible_iff_forall_adj`, `card_irrWords`.
  * Section 3, Proposition 1 (`\label{do not alter}`, line 210) and Theorem 2
    (`\label{signature characterizes}`, line 217): `signature_eq_of_mem_ctDescendantCone`,
    `cDescendantCone_inter_nonempty_iff_signature_eq`,
    `ctDescendantCone_inter_nonempty_iff_signature_eq`.
  * Section 3, Lemma 1 (`\label{a noisy alter}`, line 250): `IsPointInsertion`,
    `IsComplPointSub`, `IsTwoBurstInsertion`, `signature_mem_noisyDescendantCone_cases`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_24161

/-! ### Finite words of fixed length over `Fin q` -/

/-- The finite set $\mathbb{Z}_q^n$ of all sequences of length $n$ over $\mathrm{Fin}\,q$. -/
def wordsOfLength (q n : ℕ) : Finset (List (Fin q)) :=
  (Finset.univ : Finset (Fin n → Fin q)).map ⟨List.ofFn, List.ofFn_injective⟩

theorem wordsOfLength_def (q n : ℕ) :
    wordsOfLength q n =
      (Finset.univ : Finset (Fin n → Fin q)).map ⟨List.ofFn, List.ofFn_injective⟩ :=
  rfl

@[simp, grind =]
theorem mem_wordsOfLength {q n : ℕ} {x : List (Fin q)} :
    x ∈ wordsOfLength q n ↔ x.length = n := by
  simp only [wordsOfLength, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and]
  constructor
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · intro h
    refine ⟨fun i ↦ x[i.val]'(by omega), ?_⟩
    exact List.ext_getElem (by simp [h]) (fun i hi₁ hi₂ ↦ by simp)

@[simp, grind =]
theorem card_wordsOfLength (q n : ℕ) : (wordsOfLength q n).card = q ^ n := by
  simp [wordsOfLength]

/-! ### Complement operation on $\mathbb{Z}_q$ (Definition 1) -/

/-- A complement operation on an alphabet $\alpha$ is a fixed-point-free involution:
a bijective map $u \mapsto \overline{u}$ satisfying $\overline{u} \neq u$ and
$\overline{\overline{u}} = u$ (Definition 1). -/
def IsComplementOp {α : Type*} (c : α → α) : Prop :=
  Function.Bijective c ∧ (∀ u, c u ≠ u) ∧ (∀ u, c (c u) = u)

@[simp, grind =]
theorem isComplementOp_iff {α : Type*} (c : α → α) :
    IsComplementOp c ↔ Function.Bijective c ∧ (∀ u, c u ≠ u) ∧ (∀ u, c (c u) = u) :=
  Iff.rfl

/-- The canonical complement operation $\overline{u} = q - 1 - u$ on $\mathrm{Fin}\,q$. -/
def complSymbol {q : ℕ} (u : Fin q) : Fin q :=
  Fin.rev u

theorem complSymbol_def {q : ℕ} (u : Fin q) : complSymbol u = Fin.rev u :=
  rfl

@[simp, grind =]
theorem val_complSymbol {q : ℕ} (u : Fin q) : (complSymbol u).val = q - 1 - u.val := by
  rw [complSymbol, Fin.val_rev]
  omega

@[simp, grind =]
theorem complSymbol_complSymbol {q : ℕ} (u : Fin q) : complSymbol (complSymbol u) = u :=
  Fin.rev_rev u

/-- The canonical complement $\overline{u} = q - 1 - u$ is bijective on $\mathrm{Fin}\,q$. -/
theorem complSymbol_bijective (q : ℕ) : Function.Bijective (complSymbol (q := q)) :=
  Function.Involutive.bijective complSymbol_complSymbol

/-- When $q$ is even, $\overline{u} = q - 1 - u$ has no fixed points on $\mathrm{Fin}\,q$. -/
theorem complSymbol_ne_self {q : ℕ} (hq : Even q) (u : Fin q) : complSymbol u ≠ u := by
  intro h
  have hval : q - 1 - u.val = u.val := by
    simpa [val_complSymbol] using congrArg Fin.val h
  rcases hq with ⟨k, rfl⟩
  have hu : u.val < k + k := u.isLt
  omega

/-- When $q$ is even, $\overline{u} = q - 1 - u$ defines a valid complement operation on
$\mathrm{Fin}\,q$ in the sense of Definition 1. -/
theorem isComplementOp_complSymbol {q : ℕ} (hq : Even q) :
    IsComplementOp (complSymbol (q := q)) :=
  ⟨complSymbol_bijective q, complSymbol_ne_self hq, complSymbol_complSymbol⟩

/-- Componentwise complement $\bar{x} = \bar{x}_0 \bar{x}_1 \dots \bar{x}_{n-1}$ of a sequence
$x$ over $\mathrm{Fin}\,q$. -/
def complWord {q : ℕ} (x : List (Fin q)) : List (Fin q) :=
  x.map complSymbol

theorem complWord_def {q : ℕ} (x : List (Fin q)) : complWord x = x.map complSymbol :=
  rfl

@[simp, grind =]
theorem complWord_nil (q : ℕ) : complWord ([] : List (Fin q)) = [] :=
  rfl

@[simp, grind =]
theorem complWord_cons {q : ℕ} (a : Fin q) (x : List (Fin q)) :
    complWord (a :: x) = complSymbol a :: complWord x :=
  rfl

@[simp, grind =]
theorem length_complWord {q : ℕ} (x : List (Fin q)) : (complWord x).length = x.length :=
  List.length_map _

@[simp, grind =]
theorem complWord_complWord {q : ℕ} (x : List (Fin q)) : complWord (complWord x) = x := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [ih]

/-! ### Complement insertion $T^c_i$, $1$-tandem duplication $T^t_i$, and descendant cones -/

/-- Complement insertion operator $T^c_i : \mathbb{Z}_q^* \to \mathbb{Z}_q^*$ (Equation 1):
if $x = u v w$ with $|u| = i$ and $|v| = 1$, inserts $\overline{v}$ immediately after $v$ to yield
$u v \overline{v} w$; if $|x| < i + 1$, returns $x$ unchanged. -/
def complInsertAt {q : ℕ} : ℕ → List (Fin q) → List (Fin q)
  | _, [] => []
  | 0, v :: w => v :: complSymbol v :: w
  | i + 1, a :: x => a :: complInsertAt i x

@[simp]
theorem complInsertAt_nil {q : ℕ} (i : ℕ) : complInsertAt i ([] : List (Fin q)) = [] := by
  cases i <;> rfl

@[simp, grind =]
theorem complInsertAt_zero_cons {q : ℕ} (v : Fin q) (w : List (Fin q)) :
    complInsertAt 0 (v :: w) = v :: complSymbol v :: w :=
  rfl

@[simp, grind =]
theorem complInsertAt_succ_cons {q : ℕ} (a : Fin q) (i : ℕ) (x : List (Fin q)) :
    complInsertAt (i + 1) (a :: x) = a :: complInsertAt i x :=
  rfl

/-- If $|x| < i + 1$, then $T^c_i(x) = x$. -/
theorem complInsertAt_of_length_le {q : ℕ} {i : ℕ} {x : List (Fin q)} (h : x.length ≤ i) :
    complInsertAt i x = x := by
  induction x generalizing i with
  | nil => exact complInsertAt_nil i
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.length_cons] at h
      omega
    | succ i =>
      simp only [complInsertAt_succ_cons, List.cons.injEq, true_and]
      exact ih (by simpa using h)

/-- If $x = u ++ [v] ++ w$ with $|u| = i$, then $T^c_i(x) = u ++ [v, \overline{v}] ++ w$. -/
theorem complInsertAt_append {q : ℕ} (u : List (Fin q)) (v : Fin q) (w : List (Fin q)) :
    complInsertAt u.length (u ++ [v] ++ w) = u ++ [v, complSymbol v] ++ w := by
  induction u with
  | nil => rfl
  | cons a us ih =>
    simpa only [List.length_cons, List.cons_append, complInsertAt_succ_cons] using
      congrArg (a :: ·) ih

private lemma complInsertAt_append_left {q : ℕ} {i : ℕ} {x : List (Fin q)} (h : i < x.length)
    (z : List (Fin q)) :
    complInsertAt i (x ++ z) = complInsertAt i x ++ z := by
  induction x generalizing i with
  | nil =>
    simp only [List.length_nil] at h
    omega
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, complInsertAt_succ_cons]
      exact congrArg (a :: ·) (ih (by simpa using h))

/-- $1$-tandem duplication operator $T^t_i : \mathbb{Z}_q^* \to \mathbb{Z}_q^*$ (Equation 2):
if $x = u v w$ with $|u| = i$ and $|v| = 1$, inserts a copy of $v$ immediately after $v$ to yield
$u v v w$; if $|x| < i + 1$, returns $x$ unchanged. -/
def tandemDupAt {q : ℕ} : ℕ → List (Fin q) → List (Fin q)
  | _, [] => []
  | 0, v :: w => v :: v :: w
  | i + 1, a :: x => a :: tandemDupAt i x

@[simp]
theorem tandemDupAt_nil {q : ℕ} (i : ℕ) : tandemDupAt i ([] : List (Fin q)) = [] := by
  cases i <;> rfl

@[simp, grind =]
theorem tandemDupAt_zero_cons {q : ℕ} (v : Fin q) (w : List (Fin q)) :
    tandemDupAt 0 (v :: w) = v :: v :: w :=
  rfl

@[simp, grind =]
theorem tandemDupAt_succ_cons {q : ℕ} (a : Fin q) (i : ℕ) (x : List (Fin q)) :
    tandemDupAt (i + 1) (a :: x) = a :: tandemDupAt i x :=
  rfl

/-- If $|x| < i + 1$, then $T^t_i(x) = x$. -/
theorem tandemDupAt_of_length_le {q : ℕ} {i : ℕ} {x : List (Fin q)} (h : x.length ≤ i) :
    tandemDupAt i x = x := by
  induction x generalizing i with
  | nil => exact tandemDupAt_nil i
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.length_cons] at h
      omega
    | succ i =>
      simp only [tandemDupAt_succ_cons, List.cons.injEq, true_and]
      exact ih (by simpa using h)

/-- If $x = u ++ [v] ++ w$ with $|u| = i$, then $T^t_i(x) = u ++ [v, v] ++ w$. -/
theorem tandemDupAt_append {q : ℕ} (u : List (Fin q)) (v : Fin q) (w : List (Fin q)) :
    tandemDupAt u.length (u ++ [v] ++ w) = u ++ [v, v] ++ w := by
  induction u with
  | nil => rfl
  | cons a us ih =>
    simpa only [List.length_cons, List.cons_append, tandemDupAt_succ_cons] using
      congrArg (a :: ·) ih

/-- Inductive relation asserting that $y$ is obtained from $x$ by finitely many complement
insertions $T^c_i$. -/
inductive IsCDescendant {q : ℕ} (x : List (Fin q)) : List (Fin q) → Prop
  /-- Every sequence $x$ is a C-descendant of itself via zero insertions. -/
  | refl : IsCDescendant x x
  /-- Applying $T^c_i$ to a C-descendant produces a C-descendant. -/
  | step {y : List (Fin q)} (i : ℕ) (hy : IsCDescendant x y) :
      IsCDescendant x (complInsertAt i y)

/-- The C-descendant cone $D_c^*(x)$ of all C-descendants of $x$. -/
def cDescendantCone {q : ℕ} (x : List (Fin q)) : Set (List (Fin q)) :=
  {y | IsCDescendant x y}

@[simp, grind =]
theorem mem_cDescendantCone_iff {q : ℕ} {x y : List (Fin q)} :
    y ∈ cDescendantCone x ↔ IsCDescendant x y :=
  Iff.rfl

/-- Inductive relation asserting that $y$ is obtained from $x$ by finitely many $1$-tandem
duplications $T^t_i$. -/
inductive IsTDescendant {q : ℕ} (x : List (Fin q)) : List (Fin q) → Prop
  /-- Every sequence $x$ is a T-descendant of itself via zero duplications. -/
  | refl : IsTDescendant x x
  /-- Applying $T^t_i$ to a T-descendant produces a T-descendant. -/
  | step {y : List (Fin q)} (i : ℕ) (hy : IsTDescendant x y) :
      IsTDescendant x (tandemDupAt i y)

/-- The T-descendant cone $D_t^*(x)$ of all T-descendants of $x$. -/
def tDescendantCone {q : ℕ} (x : List (Fin q)) : Set (List (Fin q)) :=
  {y | IsTDescendant x y}

@[simp, grind =]
theorem mem_tDescendantCone_iff {q : ℕ} {x y : List (Fin q)} :
    y ∈ tDescendantCone x ↔ IsTDescendant x y :=
  Iff.rfl

/-- Inductive relation asserting that $y$ is obtained from $x$ by finitely many complement
insertions $T^c_i$ and $1$-tandem duplications $T^t_i$. -/
inductive IsCTDescendant {q : ℕ} (x : List (Fin q)) : List (Fin q) → Prop
  /-- Every sequence $x$ is a CT-descendant of itself via zero operations. -/
  | refl : IsCTDescendant x x
  /-- Applying $T^c_i$ to a CT-descendant produces a CT-descendant. -/
  | complStep {y : List (Fin q)} (i : ℕ) (hy : IsCTDescendant x y) :
      IsCTDescendant x (complInsertAt i y)
  /-- Applying $T^t_i$ to a CT-descendant produces a CT-descendant. -/
  | tandemStep {y : List (Fin q)} (i : ℕ) (hy : IsCTDescendant x y) :
      IsCTDescendant x (tandemDupAt i y)

/-- The CT-descendant cone $D_{ct}^*(x)$ of all CT-descendants of $x$. -/
def ctDescendantCone {q : ℕ} (x : List (Fin q)) : Set (List (Fin q)) :=
  {y | IsCTDescendant x y}

@[simp, grind =]
theorem mem_ctDescendantCone_iff {q : ℕ} {x y : List (Fin q)} :
    y ∈ ctDescendantCone x ↔ IsCTDescendant x y :=
  Iff.rfl

/-- Transitivity of $D_c^*$: if $y \in D_c^*(x)$ and $z \in D_c^*(y)$, then $z \in D_c^*(x)$. -/
theorem IsCDescendant.trans {q : ℕ} {x y z : List (Fin q)}
    (hxy : IsCDescendant x y) (hyz : IsCDescendant y z) : IsCDescendant x z := by
  induction hyz with
  | refl => exact hxy
  | step i _ ih => exact .step i ih

/-- Prepending a symbol $a$ preserves C-descendants: if $y \in D_c^*(x)$, then
$a :: y \in D_c^*(a :: x)$. -/
theorem IsCDescendant.cons {q : ℕ} (a : Fin q) {x y : List (Fin q)}
    (hy : IsCDescendant x y) : IsCDescendant (a :: x) (a :: y) := by
  induction hy with
  | refl => exact .refl
  | step i _ ih =>
    rw [← complInsertAt_succ_cons]
    exact .step (i + 1) ih

private lemma IsCDescendant.append_left {q : ℕ} {x₁ y₁ : List (Fin q)}
    (h₁ : IsCDescendant x₁ y₁) (x₂ : List (Fin q)) :
    IsCDescendant (x₁ ++ x₂) (y₁ ++ x₂) := by
  induction h₁ with
  | refl => exact .refl
  | @step w i _ ih =>
    by_cases hi : i < w.length
    · rw [← complInsertAt_append_left hi x₂]
      exact .step i ih
    · rw [complInsertAt_of_length_le (by omega)]
      exact ih

private lemma IsCDescendant.append_right {q : ℕ} (y₁ : List (Fin q)) {x₂ y₂ : List (Fin q)}
    (h₂ : IsCDescendant x₂ y₂) :
    IsCDescendant (y₁ ++ x₂) (y₁ ++ y₂) := by
  induction y₁ with
  | nil => simpa using h₂
  | cons a ys ih => simpa using IsCDescendant.cons a ih

/-- Concatenation closure of $D_c^*$: if $y_1 \in D_c^*(x_1)$ and $y_2 \in D_c^*(x_2)$, then
$y_1 ++ y_2 \in D_c^*(x_1 ++ x_2)$. -/
theorem IsCDescendant.append {q : ℕ} {x₁ y₁ x₂ y₂ : List (Fin q)}
    (h₁ : IsCDescendant x₁ y₁) (h₂ : IsCDescendant x₂ y₂) :
    IsCDescendant (x₁ ++ x₂) (y₁ ++ y₂) :=
  (h₁.append_left x₂).trans (IsCDescendant.append_right y₁ h₂)

/-- Transitivity of $D_{ct}^*$: if $y \in D_{ct}^*(x)$ and $z \in D_{ct}^*(y)$, then
$z \in D_{ct}^*(x)$. -/
theorem IsCTDescendant.trans {q : ℕ} {x y z : List (Fin q)}
    (hxy : IsCTDescendant x y) (hyz : IsCTDescendant y z) : IsCTDescendant x z := by
  induction hyz with
  | refl => exact hxy
  | complStep i _ ih => exact .complStep i ih
  | tandemStep i _ ih => exact .tandemStep i ih

/-- Every C-descendant is a CT-descendant: $D_c^*(x) \subseteq D_{ct}^*(x)$. -/
theorem cDescendantCone_subset_ctDescendantCone {q : ℕ} (x : List (Fin q)) :
    cDescendantCone x ⊆ ctDescendantCone x := by
  intro y hy
  induction hy with
  | refl => exact .refl
  | step i _ ih => exact .complStep i ih

/-- Every T-descendant is a CT-descendant: $D_t^*(x) \subseteq D_{ct}^*(x)$. -/
theorem tDescendantCone_subset_ctDescendantCone {q : ℕ} (x : List (Fin q)) :
    tDescendantCone x ⊆ ctDescendantCone x := by
  intro y hy
  induction hy with
  | refl => exact .refl
  | step i _ ih => exact .tandemStep i ih

/-- Predicate asserting that $y$ is obtained from $x$ by inserting a single random symbol
$r \in \mathrm{Fin}\,q$ at some position (`x = u ++ w` and `y = u ++ [r] ++ w`). -/
def IsRandomInsertion {q : ℕ} (x y : List (Fin q)) : Prop :=
  ∃ (u w : List (Fin q)) (r : Fin q), x = u ++ w ∧ y = u ++ [r] ++ w

@[simp, grind =]
theorem isRandomInsertion_iff {q : ℕ} (x y : List (Fin q)) :
    IsRandomInsertion x y ↔
      ∃ (u w : List (Fin q)) (r : Fin q), x = u ++ w ∧ y = u ++ [r] ++ w :=
  Iff.rfl

/-- The set $D_{ct}^{*(1)}(x)$ of sequences obtained from $x$ by finitely many complement
insertions and $1$-tandem duplications and one random insertion. -/
def noisyOneDescendantCone {q : ℕ} (x : List (Fin q)) : Set (List (Fin q)) :=
  {y | ∃ x' x'' : List (Fin q),
    y ∈ ctDescendantCone x'' ∧ IsRandomInsertion x' x'' ∧ x' ∈ ctDescendantCone x}

@[simp, grind =]
theorem mem_noisyOneDescendantCone_iff {q : ℕ} {x y : List (Fin q)} :
    y ∈ noisyOneDescendantCone x ↔
      ∃ x' x'' : List (Fin q),
        y ∈ ctDescendantCone x'' ∧ IsRandomInsertion x' x'' ∧ x' ∈ ctDescendantCone x :=
  Iff.rfl

/-- The noisy descendant cone $D_{ct}^{*(\le 1)}(x) = D_{ct}^*(x) \cup D_{ct}^{*(1)}(x)$
(Equation 3) of sequences obtained from $x$ by finitely many complement insertions, $1$-tandem
duplications, and at most one random insertion. -/
def noisyDescendantCone {q : ℕ} (x : List (Fin q)) : Set (List (Fin q)) :=
  ctDescendantCone x ∪ noisyOneDescendantCone x

theorem noisyDescendantCone_def {q : ℕ} (x : List (Fin q)) :
    noisyDescendantCone x = ctDescendantCone x ∪ noisyOneDescendantCone x :=
  rfl

@[simp, grind =]
theorem mem_noisyDescendantCone_iff {q : ℕ} {x y : List (Fin q)} :
    y ∈ noisyDescendantCone x ↔ y ∈ ctDescendantCone x ∨ y ∈ noisyOneDescendantCone x :=
  Iff.rfl

/-- Every sequence $x$ belongs to its own noisy descendant cone $D_{ct}^{*(\le 1)}(x)$. -/
theorem self_mem_noisyDescendantCone {q : ℕ} (x : List (Fin q)) :
    x ∈ noisyDescendantCone x :=
  Or.inl .refl

/-- Every CT-descendant belongs to the noisy descendant cone:
$D_{ct}^*(x) \subseteq D_{ct}^{*(\le 1)}(x)$. -/
theorem ctDescendantCone_subset_noisyDescendantCone {q : ℕ} (x : List (Fin q)) :
    ctDescendantCone x ⊆ noisyDescendantCone x :=
  Set.subset_union_left

/-- Every C-descendant belongs to the noisy descendant cone:
$D_c^*(x) \subseteq D_{ct}^{*(\le 1)}(x)$. -/
theorem cDescendantCone_subset_noisyDescendantCone {q : ℕ} (x : List (Fin q)) :
    cDescendantCone x ⊆ noisyDescendantCone x :=
  (cDescendantCone_subset_ctDescendantCone x).trans (ctDescendantCone_subset_noisyDescendantCone x)

/-! ### Concrete derivation examples (Example 1 and Example 2) -/

/-- Verification of Example 1: over $\mathbb{Z}_4$,
$x = 100231020 \Longrightarrow 10023010210 \Longrightarrow y = 100230102110 \in D_{ct}^*(x)$
via two complement insertions and one $1$-tandem duplication. -/
theorem example1_ctDescendant :
    ([1, 0, 0, 2, 3, 0, 1, 0, 2, 1, 1, 0] : List (Fin 4)) ∈
      ctDescendantCone ([1, 0, 0, 2, 3, 1, 0, 2, 0] : List (Fin 4)) := by
  have h1 : complInsertAt 4 ([1, 0, 0, 2, 3, 1, 0, 2, 0] : List (Fin 4)) =
      [1, 0, 0, 2, 3, 0, 1, 0, 2, 0] := rfl
  have h2 : complInsertAt 8 ([1, 0, 0, 2, 3, 0, 1, 0, 2, 0] : List (Fin 4)) =
      [1, 0, 0, 2, 3, 0, 1, 0, 2, 1, 0] := rfl
  have h3 : tandemDupAt 9 ([1, 0, 0, 2, 3, 0, 1, 0, 2, 1, 0] : List (Fin 4)) =
      [1, 0, 0, 2, 3, 0, 1, 0, 2, 1, 1, 0] := rfl
  rw [mem_ctDescendantCone_iff, ← h3, ← h2, ← h1]
  exact .tandemStep 9 (.complStep 8 (.complStep 4 .refl))

/-- Verification of Example 2: over $\mathbb{Z}_4$,
$x = 100231020 \Longrightarrow 1002301020 \Longrightarrow 10023010200 \Longrightarrow
y' = 1002230102000 \in D_{ct}^{*(\le 1)}(x)$ via one complement insertion, one random insertion
of $0$, and two $1$-tandem duplications. -/
theorem example2_noisyDescendant :
    ([1, 0, 0, 2, 2, 3, 0, 1, 0, 2, 0, 0, 0] : List (Fin 4)) ∈
      noisyDescendantCone ([1, 0, 0, 2, 3, 1, 0, 2, 0] : List (Fin 4)) := by
  right
  refine ⟨[1, 0, 0, 2, 3, 0, 1, 0, 2, 0], [1, 0, 0, 2, 3, 0, 1, 0, 2, 0, 0], ?_, ?_, ?_⟩
  · have h3 : tandemDupAt 3 ([1, 0, 0, 2, 3, 0, 1, 0, 2, 0, 0] : List (Fin 4)) =
        [1, 0, 0, 2, 2, 3, 0, 1, 0, 2, 0, 0] := rfl
    have h4 : tandemDupAt 10 ([1, 0, 0, 2, 2, 3, 0, 1, 0, 2, 0, 0] : List (Fin 4)) =
        [1, 0, 0, 2, 2, 3, 0, 1, 0, 2, 0, 0, 0] := rfl
    rw [mem_ctDescendantCone_iff, ← h4, ← h3]
    exact .tandemStep 10 (.tandemStep 3 .refl)
  · exact ⟨[1, 0, 0, 2, 3, 0, 1, 0, 2], [0], 0, rfl, rfl⟩
  · have h1 : complInsertAt 4 ([1, 0, 0, 2, 3, 1, 0, 2, 0] : List (Fin 4)) =
        [1, 0, 0, 2, 3, 0, 1, 0, 2, 0] := rfl
    rw [mem_ctDescendantCone_iff, ← h1]
    exact .complStep 4 .refl

/-! ### Error-correcting codes, rates, and coding capacities (Definitions 2, 3, 4) -/

/-- A subset $\mathcal{C} \subseteq \mathbb{Z}_q^n$ is a complement insertion-correcting code
(Definition 2) if every codeword has length $n$ and $D_c^*(x) \cap D_c^*(y) = \emptyset$ for all
$x, y \in \mathcal{C}$ with $x \neq y$. -/
def IsComplInsCode {q : ℕ} (n : ℕ) (C : Finset (List (Fin q))) : Prop :=
  C ⊆ wordsOfLength q n ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (cDescendantCone x) (cDescendantCone y)

@[simp, grind =]
theorem isComplInsCode_iff {q n : ℕ} (C : Finset (List (Fin q))) :
    IsComplInsCode n C ↔
      C ⊆ wordsOfLength q n ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (cDescendantCone x) (cDescendantCone y) :=
  Iff.rfl

/-- A subset $\mathcal{C} \subseteq \mathbb{Z}_q^n$ is a noisy insertion-correcting code
correcting arbitrarily many complement insertions and $1$-tandem duplications and up to one
random insertion (Definition 3) if every codeword has length $n$ and
$D_{ct}^{*(\le 1)}(x) \cap D_{ct}^{*(\le 1)}(y) = \emptyset$ for all $x, y \in \mathcal{C}$
with $x \neq y$. -/
def IsNoisyInsCode {q : ℕ} (n : ℕ) (C : Finset (List (Fin q))) : Prop :=
  C ⊆ wordsOfLength q n ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (noisyDescendantCone x) (noisyDescendantCone y)

@[simp, grind =]
theorem isNoisyInsCode_iff {q n : ℕ} (C : Finset (List (Fin q))) :
    IsNoisyInsCode n C ↔
      C ⊆ wordsOfLength q n ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (noisyDescendantCone x) (noisyDescendantCone y) :=
  Iff.rfl

/-- Every code for the noisy insertion channel is also a code for the exact complement insertion
channel, since $D_c^*(x) \subseteq D_{ct}^{*(\le 1)}(x)$ for every sequence $x$. -/
theorem IsNoisyInsCode.isComplInsCode {q n : ℕ} {C : Finset (List (Fin q))}
    (hC : IsNoisyInsCode n C) : IsComplInsCode n C :=
  ⟨hC.1, fun x hx y hy hne ↦
    (hC.2 x hx y hy hne).mono (cDescendantCone_subset_noisyDescendantCone x)
      (cDescendantCone_subset_noisyDescendantCone y)⟩

/-- The rate $R(\mathcal{C}) = \frac{1}{n}\log_q |\mathcal{C}|$ of a code
$\mathcal{C} \subseteq \mathbb{Z}_q^n$ (Definition 4). -/
noncomputable def codeRate (q n : ℕ) (C : Finset (List (Fin q))) : ℝ :=
  (1 / (n : ℝ)) * Real.logb (q : ℝ) (C.card : ℝ)

theorem codeRate_def (q n : ℕ) (C : Finset (List (Fin q))) :
    codeRate q n C = (1 / (n : ℝ)) * Real.logb (q : ℝ) (C.card : ℝ) :=
  rfl

/-- The maximum size $A_q^{\mathrm{exact}}(n)$ of an exact complement insertion-correcting code of
length $n$ over $\mathbb{Z}_q$. -/
noncomputable def maxComplInsCodeSize (q n : ℕ) : ℕ :=
  sSup {M : ℕ | ∃ C : Finset (List (Fin q)), IsComplInsCode n C ∧ C.card = M}

/-- The maximum size $A_q^{\mathrm{noisy}}(n)$ of a noisy insertion-correcting code of length $n$
over $\mathbb{Z}_q$. -/
noncomputable def maxNoisyInsCodeSize (q n : ℕ) : ℕ :=
  sSup {M : ℕ | ∃ C : Finset (List (Fin q)), IsNoisyInsCode n C ∧ C.card = M}

/-- The coding capacity $\mathsf{cap}_q^{\mathrm{exact}} =
\limsup_{n \to \infty} \frac{1}{n}\log_q A_q^{\mathrm{exact}}(n)$ of the exact complement
insertion channel (Definition 4). -/
noncomputable def exactComplCapacity (q : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (q : ℝ) (maxComplInsCodeSize q n : ℝ))
    Filter.atTop

/-- The coding capacity $\mathsf{cap}_q^{\mathrm{noisy}} =
\limsup_{n \to \infty} \frac{1}{n}\log_q A_q^{\mathrm{noisy}}(n)$ of the noisy insertion channel
(Definition 4). -/
noncomputable def noisyInsCapacity (q : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (q : ℝ) (maxNoisyInsCodeSize q n : ℝ))
    Filter.atTop

/-! ### Signatures $\sigma(x)$ and irreducible sequences $\mathrm{Irr}(n)$ (Section 3) -/

/-- Two symbols $a, b \in \mathrm{Fin}\,q$ belong to the same complement pair if $b = a$ or
$b = \overline{a}$. -/
def IsSameOrCompl {q : ℕ} (a b : Fin q) : Prop :=
  b = a ∨ b = complSymbol a

instance instDecidableRelIsSameOrCompl {q : ℕ} : DecidableRel (IsSameOrCompl (q := q)) :=
  fun a b ↦ inferInstanceAs (Decidable (b = a ∨ b = complSymbol a))

@[grind =]
theorem isSameOrCompl_iff {q : ℕ} (a b : Fin q) :
    IsSameOrCompl a b ↔ b = a ∨ b = complSymbol a :=
  Iff.rfl

@[simp]
theorem isSameOrCompl_refl {q : ℕ} (a : Fin q) : IsSameOrCompl a a :=
  Or.inl rfl

@[simp]
theorem isSameOrCompl_complSymbol_right {q : ℕ} (a : Fin q) : IsSameOrCompl a (complSymbol a) :=
  Or.inr rfl

@[simp]
theorem isSameOrCompl_complSymbol_left {q : ℕ} (a b : Fin q) :
    IsSameOrCompl (complSymbol a) b ↔ IsSameOrCompl a b := by
  simp only [IsSameOrCompl, complSymbol_complSymbol]
  exact or_comm

theorem IsSameOrCompl.symm {q : ℕ} {a b : Fin q} (h : IsSameOrCompl a b) :
    IsSameOrCompl b a := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (complSymbol_complSymbol a).symm

theorem isSameOrCompl_comm {q : ℕ} (a b : Fin q) :
    IsSameOrCompl a b ↔ IsSameOrCompl b a :=
  ⟨IsSameOrCompl.symm, IsSameOrCompl.symm⟩

theorem IsSameOrCompl.trans {q : ℕ} {a b c : Fin q}
    (hab : IsSameOrCompl a b) (hbc : IsSameOrCompl b c) : IsSameOrCompl a c := by
  rcases hab with rfl | rfl
  · exact hbc
  · exact (isSameOrCompl_complSymbol_left a c).mp hbc

/-- The block language $a^\oplus$ (Definition 5): sequences starting with $a$ and followed by any
finite string composed of $a$ and $\overline{a}$ only. -/
def inSymbolPlus {q : ℕ} (a : Fin q) (B : List (Fin q)) : Prop :=
  ∃ t : List (Fin q), B = a :: t ∧ ∀ b ∈ t, IsSameOrCompl a b

@[simp, grind =]
theorem inSymbolPlus_iff {q : ℕ} (a : Fin q) (B : List (Fin q)) :
    inSymbolPlus a B ↔ ∃ t : List (Fin q), B = a :: t ∧ ∀ b ∈ t, IsSameOrCompl a b :=
  Iff.rfl

/-- Structural recursion computing the signature of a non-empty sequence $a :: xs$ with current
block leader $a$. -/
def signatureCons {q : ℕ} (a : Fin q) : List (Fin q) → List (Fin q)
  | [] => [a]
  | b :: xs =>
    if IsSameOrCompl a b then signatureCons a xs
    else a :: signatureCons b xs

/-- The signature $\sigma(x)$ of a sequence $x \in \mathbb{Z}_q^*$ (Definition 5), obtained by
collapsing each maximal block $B_i \in a_i^\oplus$ to its leading symbol $a_i$. -/
def signature {q : ℕ} : List (Fin q) → List (Fin q)
  | [] => []
  | a :: xs => signatureCons a xs

@[simp, grind =]
theorem signature_nil (q : ℕ) : signature ([] : List (Fin q)) = [] :=
  rfl

@[simp, grind =]
theorem signature_singleton {q : ℕ} (a : Fin q) : signature [a] = [a] :=
  rfl

@[simp, grind =]
theorem signature_cons_cons {q : ℕ} (a b : Fin q) (xs : List (Fin q)) :
    signature (a :: b :: xs) =
      if IsSameOrCompl a b then signature (a :: xs) else a :: signature (b :: xs) :=
  rfl

/-- Replacing the leading symbol $a$ of $a :: xs$ by its complement $\overline{a}$ replaces only
the leading symbol of its signature. -/
theorem signature_cons_complSymbol {q : ℕ} (a : Fin q) (xs : List (Fin q)) :
    ∃ t : List (Fin q),
      signature (a :: xs) = a :: t ∧ signature (complSymbol a :: xs) = complSymbol a :: t := by
  induction xs generalizing a with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons b xs ih =>
    simp only [signature_cons_cons, isSameOrCompl_complSymbol_left]
    split_ifs with h
    · exact ih a
    · exact ⟨signature (b :: xs), rfl, rfl⟩

/-- For any non-empty sequence $a :: xs$, its signature starts with the same first symbol $a$. -/
theorem signature_cons_eq_cons {q : ℕ} (a : Fin q) (xs : List (Fin q)) :
    ∃ t : List (Fin q), signature (a :: xs) = a :: t := by
  obtain ⟨t, ht, _⟩ := signature_cons_complSymbol a xs
  exact ⟨t, ht⟩

/-- The signature of $x$ is empty if and only if $x$ is empty. -/
@[simp, grind =]
theorem signature_eq_nil_iff {q : ℕ} {x : List (Fin q)} :
    signature x = [] ↔ x = [] := by
  cases x with
  | nil => simp
  | cons a xs =>
    obtain ⟨t, ht⟩ := signature_cons_eq_cons a xs
    simp [ht]

private lemma length_signature_cons_le {q : ℕ} (a : Fin q) (xs : List (Fin q)) :
    (signature (a :: xs)).length ≤ (a :: xs).length := by
  induction xs generalizing a with
  | nil => simp
  | cons b ys ih =>
    simp only [signature_cons_cons]
    split_ifs
    · exact (ih a).trans (by simp)
    · simpa using ih b

/-- The length of $\sigma(x)$ never exceeds the length of $x$. -/
theorem length_signature_le {q : ℕ} (x : List (Fin q)) :
    (signature x).length ≤ x.length := by
  cases x with
  | nil => simp
  | cons a xs => exact length_signature_cons_le a xs

/-- A sequence $x \in \mathbb{Z}_q^*$ is irreducible (Definition 5) if $\sigma(x) = x$. -/
def IsIrreducible {q : ℕ} (x : List (Fin q)) : Prop :=
  signature x = x

@[grind =]
theorem isIrreducible_iff {q : ℕ} (x : List (Fin q)) :
    IsIrreducible x ↔ signature x = x :=
  Iff.rfl

instance instDecidablePredIsIrreducible {q : ℕ} : DecidablePred (IsIrreducible (q := q)) :=
  fun x ↦ inferInstanceAs (Decidable (signature x = x))

theorem isIrreducible_nil (q : ℕ) : IsIrreducible ([] : List (Fin q)) :=
  rfl

theorem isIrreducible_singleton {q : ℕ} (a : Fin q) : IsIrreducible [a] :=
  rfl

/-- Verification of Example 3: over $\mathbb{Z}_4$, $\sigma(0312130) = 013$. -/
theorem example3_signature_x :
    signature ([0, 3, 1, 2, 1, 3, 0] : List (Fin 4)) = [0, 1, 3] :=
  rfl

/-- Verification of Example 3: over $\mathbb{Z}_4$, $y = 1320102$ satisfies $\sigma(y) = y$ and is
irreducible. -/
theorem example3_signature_y :
    IsIrreducible ([1, 3, 2, 0, 1, 0, 2] : List (Fin 4)) :=
  rfl

/-- Recursive adjacent-pair predicate asserting that no two consecutive elements of a sequence are
equal or complementary. -/
def IsAdjIrreducible {q : ℕ} : List (Fin q) → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => ¬ IsSameOrCompl a b ∧ IsAdjIrreducible (b :: xs)

@[simp]
theorem isAdjIrreducible_nil (q : ℕ) : IsAdjIrreducible ([] : List (Fin q)) :=
  trivial

@[simp]
theorem isAdjIrreducible_singleton {q : ℕ} (a : Fin q) : IsAdjIrreducible [a] :=
  trivial

@[simp]
theorem isAdjIrreducible_cons_cons {q : ℕ} (a b : Fin q) (xs : List (Fin q)) :
    IsAdjIrreducible (a :: b :: xs) ↔ ¬ IsSameOrCompl a b ∧ IsAdjIrreducible (b :: xs) :=
  Iff.rfl

private lemma isIrreducible_cons_iff_isAdjIrreducible {q : ℕ} (a : Fin q) (xs : List (Fin q)) :
    IsIrreducible (a :: xs) ↔ IsAdjIrreducible (a :: xs) := by
  induction xs generalizing a with
  | nil => simp [isIrreducible_singleton]
  | cons b ys ih =>
    simp only [IsIrreducible, signature_cons_cons, isAdjIrreducible_cons_cons]
    split_ifs with h
    · constructor
      · intro heq
        have hlen := congrArg List.length heq
        have hle := length_signature_cons_le a ys
        simp only [List.length_cons] at hlen hle
        omega
      · rintro ⟨hnot, _⟩
        exact False.elim (hnot h)
    · simp only [List.cons.injEq, true_and]
      exact ⟨fun heq ↦ ⟨h, (ih b).mp heq⟩, fun ⟨_, hadj⟩ ↦ (ih b).mpr hadj⟩

/-- Inductive characterization of irreducible sequences via `IsAdjIrreducible`. -/
theorem isIrreducible_iff_isAdjIrreducible {q : ℕ} (x : List (Fin q)) :
    IsIrreducible x ↔ IsAdjIrreducible x := by
  cases x with
  | nil => simp [isIrreducible_nil]
  | cons a xs => exact isIrreducible_cons_iff_isAdjIrreducible a xs

private lemma isAdjIrreducible_iff_forall_adj {q : ℕ} (x : List (Fin q)) :
    IsAdjIrreducible x ↔
      ∀ (i : ℕ) (hi : i + 1 < x.length),
        ¬ IsSameOrCompl (x[i]'(by omega)) (x[i + 1]'hi) := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      rw [isAdjIrreducible_cons_cons, ih]
      constructor
      · rintro ⟨hab, htail⟩ i hi
        cases i with
        | zero => simpa using hab
        | succ j =>
          have hj : j + 1 < (b :: ys).length := by simpa using hi
          exact htail j hj
      · intro h
        refine ⟨by simpa using h 0 (by simp), fun j hj ↦ ?_⟩
        have hj' : (j + 1) + 1 < (a :: b :: ys).length := by simpa using hj
        exact h (j + 1) hj'

/-- Necessary and sufficient condition for a sequence $x = x_0 x_1 \dots x_{n-1}$ to be
irreducible: $x$ is irreducible if and only if $x_i \notin \{x_{i+1}, \overline{x_{i+1}}\}$ for
all $0 \le i < |x| - 1$ (Theorem 1). -/
theorem isIrreducible_iff_forall_adj {q : ℕ} (x : List (Fin q)) :
    IsIrreducible x ↔
      ∀ (i : ℕ) (hi : i + 1 < x.length),
        ¬ IsSameOrCompl (x[i]'(by omega)) (x[i + 1]'hi) :=
  (isIrreducible_iff_isAdjIrreducible x).trans (isAdjIrreducible_iff_forall_adj x)

@[simp]
theorem isIrreducible_cons_cons {q : ℕ} (a b : Fin q) (xs : List (Fin q)) :
    IsIrreducible (a :: b :: xs) ↔ ¬ IsSameOrCompl a b ∧ IsIrreducible (b :: xs) := by
  rw [isIrreducible_iff_isAdjIrreducible, isAdjIrreducible_cons_cons,
    ← isIrreducible_iff_isAdjIrreducible]

private lemma signature_cons_isAdjIrreducible {q : ℕ} (a : Fin q) (xs : List (Fin q)) :
    IsAdjIrreducible (signature (a :: xs)) := by
  induction xs generalizing a with
  | nil => simp
  | cons b ys ih =>
    simp only [signature_cons_cons]
    split_ifs with h
    · exact ih a
    · obtain ⟨t, ht⟩ := signature_cons_eq_cons b ys
      have ihb := ih b
      rw [ht] at ihb ⊢
      exact ⟨h, ihb⟩

/-- The signature $\sigma(x)$ of any sequence $x$ is irreducible:
$\sigma(\sigma(x)) = \sigma(x)$. -/
@[simp, grind =]
theorem signature_signature {q : ℕ} (x : List (Fin q)) :
    signature (signature x) = signature x := by
  change IsIrreducible (signature x)
  rw [isIrreducible_iff_isAdjIrreducible]
  cases x with
  | nil => simp
  | cons a xs => exact signature_cons_isAdjIrreducible a xs

theorem isIrreducible_signature {q : ℕ} (x : List (Fin q)) :
    IsIrreducible (signature x) :=
  signature_signature x

private lemma signature_append_inSymbolPlus {q : ℕ} {a : Fin q} {t w : List (Fin q)}
    (ht : ∀ b ∈ t, IsSameOrCompl a b) :
    signature ((a :: t) ++ w) = signature (a :: w) := by
  induction t with
  | nil => rfl
  | cons b ts ih =>
    simp only [List.cons_append, signature_cons_cons, ht b List.mem_cons_self, ↓reduceIte]
    exact ih (fun c hc ↦ ht c (List.mem_cons_of_mem b hc))

private lemma signature_flatten_of_blockDecomp {q : ℕ} :
    ∀ {s : List (Fin q)} {blocks : List (List (Fin q))},
      IsIrreducible s → List.Forall₂ inSymbolPlus s blocks →
      signature blocks.flatten = s
  | [], [], _, .nil => rfl
  | [a], [B], _, .cons hB .nil => by
    rcases hB with ⟨t, rfl, ht⟩
    simpa [List.flatten] using signature_append_inSymbolPlus (w := []) ht
  | a :: b :: s', B₁ :: B₂ :: bs, hirr, .cons hB₁ (.cons hB₂ hrest) => by
    rw [isIrreducible_cons_cons] at hirr
    rcases hB₁ with ⟨t₁, rfl, ht₁⟩
    rcases hB₂ with ⟨t₂, rfl, ht₂⟩
    have ih := signature_flatten_of_blockDecomp hirr.2 (.cons ⟨t₂, rfl, ht₂⟩ hrest)
    have hstep : signature ((a :: t₁) ++ (b :: (t₂ ++ bs.flatten))) =
        a :: signature (b :: (t₂ ++ bs.flatten)) := by
      rw [signature_append_inSymbolPlus ht₁, signature_cons_cons]
      simp [hirr.1]
    simpa [List.flatten] using hstep.trans (congrArg (a :: ·) (by simpa [List.flatten] using ih))

private lemma exists_blockDecomp_signature_aux {q : ℕ} :
    ∀ (n : ℕ) (x : List (Fin q)), x.length = n →
      ∃ blocks : List (List (Fin q)),
        x = blocks.flatten ∧ List.Forall₂ inSymbolPlus (signature x) blocks
  | 0, [], _ => ⟨[], rfl, .nil⟩
  | 1, [a], _ => ⟨[[a]], by simp, .cons ⟨[], rfl, by simp⟩ .nil⟩
  | n + 2, a :: b :: xs, hlen => by
    simp only [signature_cons_cons]
    split_ifs with hab
    · obtain ⟨blocks, hflat, hrel⟩ :=
        exists_blockDecomp_signature_aux (n + 1) (a :: xs) (by simpa using hlen)
      obtain ⟨s', hs'⟩ := signature_cons_eq_cons a xs
      rw [hs'] at hrel
      cases hrel with
      | cons hB hrest =>
        rename_i B bs
        rcases hB with ⟨t, rfl, ht⟩
        have hxs : xs = t ++ bs.flatten := by
          simpa [List.flatten] using hflat
        refine ⟨(a :: b :: t) :: bs, ?_, ?_⟩
        · simp [List.flatten, hxs]
        · rw [hs']
          refine .cons ⟨b :: t, rfl, ?_⟩ hrest
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hab
          · exact ht c hc
    · obtain ⟨blocks, hflat, hrel⟩ :=
        exists_blockDecomp_signature_aux (n + 1) (b :: xs) (by simpa using hlen)
      refine ⟨[a] :: blocks, ?_, .cons ⟨[], rfl, by simp⟩ hrel⟩
      simp [List.flatten, hflat]

/-- Definition 5 block-decomposition characterization of the signature:
$\sigma(x) = a_0 a_1 \dots a_{l-1}$ if and only if $a_0 \dots a_{l-1}$ is irreducible
($a_i \notin \{a_{i+1}, \overline{a_{i+1}}\}$) and $x$ decomposes as a concatenation of blocks
$B_0 \cdots B_{l-1}$ with $B_i \in a_i^\oplus$. -/
theorem signature_eq_iff_exists_blockDecomp {q : ℕ} (x s : List (Fin q)) :
    signature x = s ↔
      IsIrreducible s ∧
        ∃ blocks : List (List (Fin q)),
          x = blocks.flatten ∧ List.Forall₂ inSymbolPlus s blocks := by
  constructor
  · rintro rfl
    exact ⟨isIrreducible_signature x, exists_blockDecomp_signature_aux x.length x rfl⟩
  · rintro ⟨hirr, blocks, rfl, hrel⟩
    exact signature_flatten_of_blockDecomp hirr hrel

/-- The finite set $\mathrm{Irr}(n)$ of all irreducible sequences of length $n$ over
$\mathrm{Fin}\,q$ (Definition 5). -/
def irrWords (q n : ℕ) : Finset (List (Fin q)) :=
  (wordsOfLength q n).filter IsIrreducible

theorem irrWords_def (q n : ℕ) :
    irrWords q n = (wordsOfLength q n).filter IsIrreducible :=
  rfl

@[simp, grind =]
theorem mem_irrWords {q n : ℕ} {x : List (Fin q)} :
    x ∈ irrWords q n ↔ x.length = n ∧ IsIrreducible x := by
  simp [irrWords]

/-! ### Exact enumeration of $\mathrm{Irr}(n)$ -/

/-- For even $q \ge 2$ and any symbol $a \in \mathrm{Fin}\,q$, there are exactly $q - 2$ symbols
$b \in \mathrm{Fin}\,q$ satisfying $b \notin \{a, \overline{a}\}$. -/
theorem card_filter_not_isSameOrCompl {q : ℕ} (hq : Even q) (a : Fin q) :
    ((Finset.univ : Finset (Fin q)).filter (fun b ↦ ¬ IsSameOrCompl a b)).card = q - 2 := by
  have hne : a ≠ complSymbol a := (complSymbol_ne_self hq a).symm
  have hpair : ((Finset.univ : Finset (Fin q)).filter (fun b ↦ IsSameOrCompl a b)) =
      {a, complSymbol a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSameOrCompl_iff,
      Finset.mem_insert, Finset.mem_singleton]
  have hcard_pair :
      ((Finset.univ : Finset (Fin q)).filter (fun b ↦ IsSameOrCompl a b)).card = 2 := by
    rw [hpair, Finset.card_pair hne]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
    (p := fun b ↦ IsSameOrCompl a b)
  rw [hcard_pair, Finset.card_univ, Fintype.card_fin] at hsum
  omega

@[simp]
theorem card_irrWords_one (q : ℕ) : (irrWords q 1).card = q := by
  have hmap : irrWords q 1 =
      (Finset.univ : Finset (Fin q)).image (fun a ↦ [a]) := by
    ext x
    simp only [mem_irrWords, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlen, _⟩
      cases x with
      | nil => simp at hlen
      | cons a xs =>
        cases xs with
        | nil => exact ⟨a, rfl⟩
        | cons b ys => simp at hlen
    · rintro ⟨a, rfl⟩
      exact ⟨rfl, isIrreducible_singleton a⟩
  rw [hmap, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
    Finset.card_univ, Fintype.card_fin]

private lemma card_irrWords_succ {q : ℕ} (hq : Even q) (m : ℕ) (hm : 1 ≤ m) :
    (irrWords q (m + 1)).card = (irrWords q m).card * (q - 2) := by
  let fiber (x : List (Fin q)) : Finset (List (Fin q)) :=
    match x with
    | [] => ∅
    | b :: _ =>
      ((Finset.univ : Finset (Fin q)).filter (fun a ↦ ¬ IsSameOrCompl a b)).image
        (fun a ↦ a :: x)
  have hbi : irrWords q (m + 1) = (irrWords q m).biUnion fiber := by
    ext y
    simp only [mem_irrWords, Finset.mem_biUnion]
    constructor
    · rintro ⟨hlen, hirr⟩
      cases y with
      | nil => simp at hlen
      | cons a xs =>
        cases xs with
        | nil =>
          simp only [List.length_singleton] at hlen
          omega
        | cons b ys =>
          rw [isIrreducible_cons_cons] at hirr
          refine ⟨b :: ys, ⟨by simpa using hlen, hirr.2⟩, ?_⟩
          simp only [fiber, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a, hirr.1, rfl⟩
    · rintro ⟨x, ⟨hxlen, hxirr⟩, hy⟩
      cases x with
      | nil =>
        simp only [List.length_nil] at hxlen
        omega
      | cons b ys =>
        simp only [fiber, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hy
        rcases hy with ⟨a, hab, rfl⟩
        exact ⟨by simp [hxlen], (isIrreducible_cons_cons a b ys).mpr ⟨hab, hxirr⟩⟩
  have hdisj : Set.PairwiseDisjoint (irrWords q m : Set (List (Fin q))) fiber := by
    intro x₁ hx₁ x₂ hx₂ hne
    change Disjoint (fiber x₁) (fiber x₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    cases x₁ with
    | nil => simp [fiber] at hy₁
    | cons b₁ ys₁ =>
      cases x₂ with
      | nil => simp [fiber] at hy₂
      | cons b₂ ys₂ =>
        simp only [fiber, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hy₁ hy₂
        rcases hy₁ with ⟨a₁, _, rfl⟩
        rcases hy₂ with ⟨a₂, _, hEq⟩
        simp only [List.cons.injEq] at hEq
        exact hne (by rw [hEq.2.1, hEq.2.2])
  rw [hbi, Finset.card_biUnion hdisj]
  have hfiber_card : ∀ x ∈ irrWords q m, (fiber x).card = q - 2 := by
    intro x hx
    rw [mem_irrWords] at hx
    cases x with
    | nil =>
      simp only [List.length_nil] at hx
      omega
    | cons b ys =>
      simp only [fiber]
      rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦ by simpa using h)]
      have hcomm : ((Finset.univ : Finset (Fin q)).filter (fun a ↦ ¬ IsSameOrCompl a b)) =
          ((Finset.univ : Finset (Fin q)).filter (fun a ↦ ¬ IsSameOrCompl b a)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSameOrCompl_comm]
      rw [hcomm, card_filter_not_isSameOrCompl hq b]
  rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]

/-- For even $q \ge 2$ and $n \ge 1$, the number of irreducible sequences of length $n$ over
$\mathbb{Z}_q$ is $|\mathrm{Irr}(n)| = q(q - 2)^{n - 1}$. -/
theorem card_irrWords {q n : ℕ} (hq : Even q) (hn : 1 ≤ n) :
    (irrWords q n).card = q * (q - 2) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [card_irrWords_succ hq (k + 1) (by omega), ih (by omega)]
    simp [pow_succ, mul_assoc]

/-! ### Signature invariance (Proposition 1) and cone characterization (Theorem 2) -/

private lemma signature_append_pair_aux {q : ℕ} :
    ∀ (m : ℕ) (u : List (Fin q)), u.length = m →
      ∀ {v v' : Fin q}, IsSameOrCompl v v' → ∀ (w : List (Fin q)),
        signature (u ++ v :: v' :: w) = signature (u ++ v :: w)
  | 0, [], _, v, v', hvv', w => by
    simp only [List.nil_append, signature_cons_cons]
    split_ifs
    · rfl
  | 1, [a], _, v, v', hvv', w => by
    simp only [List.singleton_append, signature_cons_cons]
    split_ifs with hav hav'
    · rfl
    · exact False.elim (hav' (hav.trans hvv'))
    · rfl
  | m + 2, a :: b :: us, hlen, v, v', hvv', w => by
    simp only [List.cons_append, signature_cons_cons]
    split_ifs with hab
    · exact signature_append_pair_aux (m + 1) (a :: us) (by simpa using hlen) hvv' w
    · congr 1
      exact signature_append_pair_aux (m + 1) (b :: us) (by simpa using hlen) hvv' w

/-- Inserting a symbol $v' \in \{v, \overline{v}\}$ immediately after $v$ anywhere in a sequence
leaves its signature $\sigma$ unchanged. -/
theorem signature_append_pair_of_isSameOrCompl {q : ℕ} (u : List (Fin q)) {v v' : Fin q}
    (h : IsSameOrCompl v v') (w : List (Fin q)) :
    signature (u ++ v :: v' :: w) = signature (u ++ v :: w) :=
  signature_append_pair_aux u.length u rfl h w

/-- A single complement insertion $T^c_i$ preserves the signature $\sigma(x)$. -/
@[simp, grind =]
theorem signature_complInsertAt {q : ℕ} (i : ℕ) (x : List (Fin q)) :
    signature (complInsertAt i x) = signature x := by
  by_cases h : i < x.length
  · let u := x.take i
    let v := x[i]'h
    let w := x.drop (i + 1)
    have hsplit : x = u ++ [v] ++ w := by
      simp [u, v, w]
    have hlen : u.length = i := List.length_take_of_le h.le
    have hins : complInsertAt i x = u ++ [v, complSymbol v] ++ w := by
      rw [← hlen, hsplit, complInsertAt_append]
    rw [hins, hsplit]
    simpa using
      signature_append_pair_of_isSameOrCompl u (isSameOrCompl_complSymbol_right v) w
  · rw [complInsertAt_of_length_le (by omega)]

/-- A single $1$-tandem duplication $T^t_i$ preserves the signature $\sigma(x)$. -/
@[simp, grind =]
theorem signature_tandemDupAt {q : ℕ} (i : ℕ) (x : List (Fin q)) :
    signature (tandemDupAt i x) = signature x := by
  by_cases h : i < x.length
  · let u := x.take i
    let v := x[i]'h
    let w := x.drop (i + 1)
    have hsplit : x = u ++ [v] ++ w := by
      simp [u, v, w]
    have hlen : u.length = i := List.length_take_of_le h.le
    have hins : tandemDupAt i x = u ++ [v, v] ++ w := by
      rw [← hlen, hsplit, tandemDupAt_append]
    rw [hins, hsplit]
    simpa using
      signature_append_pair_of_isSameOrCompl u (isSameOrCompl_refl v) w
  · rw [tandemDupAt_of_length_le (by omega)]

/-- Complement insertions and $1$-tandem duplications do not alter the signature of a sequence:
if $y \in D_{ct}^*(x)$, then $\sigma(x) = \sigma(y)$ (Proposition 1). -/
theorem signature_eq_of_mem_ctDescendantCone {q : ℕ} {x y : List (Fin q)}
    (hy : y ∈ ctDescendantCone x) : signature x = signature y := by
  rw [mem_ctDescendantCone_iff] at hy
  induction hy with
  | refl => rfl
  | complStep i _ ih => rw [signature_complInsertAt, ih]
  | tandemStep i _ ih => rw [signature_tandemDupAt, ih]

/-- If $y \in D_c^*(x)$, then $\sigma(x) = \sigma(y)$. -/
theorem signature_eq_of_mem_cDescendantCone {q : ℕ} {x y : List (Fin q)}
    (hy : y ∈ cDescendantCone x) : signature x = signature y :=
  signature_eq_of_mem_ctDescendantCone (cDescendantCone_subset_ctDescendantCone x hy)

/-! ### Canonical alternating block descendants and Theorem 2 -/

/-- The alternating block $[a, \overline{a}, a, \overline{a}, \dots, a]$ of length $2m + 1$
starting and ending with $a$. -/
def altBlock {q : ℕ} (a : Fin q) : ℕ → List (Fin q)
  | 0 => [a]
  | m + 1 => a :: complSymbol a :: altBlock a m

@[simp]
theorem altBlock_zero {q : ℕ} (a : Fin q) : altBlock a 0 = [a] :=
  rfl

@[simp]
theorem altBlock_succ {q : ℕ} (a : Fin q) (m : ℕ) :
    altBlock a (m + 1) = a :: complSymbol a :: altBlock a m :=
  rfl

private lemma altBlock_head_cons {q : ℕ} (a : Fin q) (m : ℕ) :
    ∃ t : List (Fin q), altBlock a m = a :: t := by
  cases m <;> simp

private lemma altBlock_step_cDescendantCone {q : ℕ} (a : Fin q) (m : ℕ) :
    IsCDescendant (altBlock a m) (altBlock a (m + 1)) := by
  obtain ⟨t, ht⟩ := altBlock_head_cons a m
  rw [altBlock_succ, ht]
  have h1 : complInsertAt 0 (a :: t) = a :: complSymbol a :: t :=
    complInsertAt_zero_cons a t
  have h2 : complInsertAt 1 (a :: complSymbol a :: t) = a :: complSymbol a :: a :: t := by
    rw [complInsertAt_succ_cons, complInsertAt_zero_cons, complSymbol_complSymbol]
  rw [← h2, ← h1]
  exact .step 1 (.step 0 .refl)

private lemma altBlock_mono_cDescendantCone {q : ℕ} (a : Fin q) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    IsCDescendant (altBlock a m₁) (altBlock a m₂) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact .refl
  | succ k ih => exact ih.trans (altBlock_step_cDescendantCone a (m₁ + k))

/-- Canonical alternating expansion of a signature word $s = [a_0, \dots, a_{l-1}]$ at depth $m$,
concatenating `altBlock a_i m` for each block leader $a_i$. -/
def altExpand {q : ℕ} (m : ℕ) : List (Fin q) → List (Fin q)
  | [] => []
  | a :: s => altBlock a m ++ altExpand m s

private lemma altExpand_mono_cDescendantCone {q : ℕ} (s : List (Fin q)) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) : IsCDescendant (altExpand m₁ s) (altExpand m₂ s) := by
  induction s with
  | nil => exact .refl
  | cons a s ih =>
    exact (altBlock_mono_cDescendantCone a h).append ih

private lemma altExpand_mem_cDescendantCone_aux {q : ℕ} :
    ∀ (n : ℕ) (x : List (Fin q)), x.length = n →
      IsCDescendant x (altExpand n (signature x))
  | 0, [], _ => .refl
  | 1, [a], _ => by
    simp only [signature_singleton, altExpand, List.append_nil]
    exact altBlock_mono_cDescendantCone a (Nat.zero_le 1)
  | n + 2, a :: b :: xs, hlen => by
    simp only [signature_cons_cons]
    split_ifs with hab
    · have ih := altExpand_mem_cDescendantCone_aux (n + 1) (a :: xs) (by simpa using hlen)
      obtain ⟨t, ht⟩ := signature_cons_eq_cons a xs
      rw [ht] at ih ⊢
      simp only [altExpand, altBlock_succ]
      have hstep : IsCDescendant (a :: b :: xs) (a :: complSymbol a :: a :: xs) := by
        rcases hab with hb | hb
        · rw [hb]
          have h0 : complInsertAt 0 (a :: a :: xs) = a :: complSymbol a :: a :: xs :=
            complInsertAt_zero_cons a (a :: xs)
          rw [← h0]
          exact .step 0 .refl
        · rw [hb]
          have h1 : complInsertAt 1 (a :: complSymbol a :: xs) =
              a :: complSymbol a :: a :: xs := by
            rw [complInsertAt_succ_cons, complInsertAt_zero_cons, complSymbol_complSymbol]
          rw [← h1]
          exact .step 1 .refl
      have htail :
          IsCDescendant (altBlock a (n + 1) ++ altExpand (n + 1) t)
            (altBlock a (n + 1) ++ altExpand (n + 2) t) :=
        IsCDescendant.refl.append (altExpand_mono_cDescendantCone t (Nat.le_succ (n + 1)))
      have hcons :
          IsCDescendant (a :: complSymbol a :: a :: xs)
            (a :: complSymbol a :: (altBlock a (n + 1) ++ altExpand (n + 2) t)) :=
        IsCDescendant.cons a (IsCDescendant.cons (complSymbol a) (ih.trans htail))
      exact hstep.trans hcons
    · have ih := altExpand_mem_cDescendantCone_aux (n + 1) (b :: xs) (by simpa using hlen)
      simp only [altExpand]
      have hhead : IsCDescendant [a] (altBlock a (n + 2)) :=
        altBlock_mono_cDescendantCone a (Nat.zero_le (n + 2))
      have htail : IsCDescendant (b :: xs) (altExpand (n + 2) (signature (b :: xs))) :=
        ih.trans (altExpand_mono_cDescendantCone (signature (b :: xs)) (Nat.le_succ (n + 1)))
      simpa using hhead.append htail

/-- Every sequence $x$ reaches the canonical alternating expansion of its signature $\sigma(x)$
at depth $|x|$ via complement insertions alone. -/
theorem altExpand_mem_cDescendantCone {q : ℕ} (x : List (Fin q)) :
    altExpand x.length (signature x) ∈ cDescendantCone x :=
  altExpand_mem_cDescendantCone_aux x.length x rfl

/-- Two sequences $x, y \in \mathbb{Z}_q^*$ have a common C-descendant if and only if they have
the same signature: $D_c^*(x) \cap D_c^*(y) \neq \emptyset \iff \sigma(x) = \sigma(y)$
(Yohananov–Schwartz, Theorem 5). -/
theorem cDescendantCone_inter_nonempty_iff_signature_eq {q : ℕ} (x y : List (Fin q)) :
    (cDescendantCone x ∩ cDescendantCone y).Nonempty ↔ signature x = signature y := by
  constructor
  · rintro ⟨z, hzx, hzy⟩
    rw [signature_eq_of_mem_cDescendantCone hzx, signature_eq_of_mem_cDescendantCone hzy]
  · intro hsig
    refine ⟨altExpand (max x.length y.length) (signature x), ?_, ?_⟩
    · exact (altExpand_mem_cDescendantCone x).trans
        (altExpand_mono_cDescendantCone (signature x) (Nat.le_max_left x.length y.length))
    · rw [hsig]
      exact (altExpand_mem_cDescendantCone y).trans
        (altExpand_mono_cDescendantCone (signature y) (Nat.le_max_right x.length y.length))

/-- Two sequences $x, y \in \mathbb{Z}_q^*$ have a common CT-descendant if and only if they have
the same signature: $D_{ct}^*(x) \cap D_{ct}^*(y) \neq \emptyset \iff \sigma(x) = \sigma(y)$
(Theorem 2). -/
theorem ctDescendantCone_inter_nonempty_iff_signature_eq {q : ℕ} (x y : List (Fin q)) :
    (ctDescendantCone x ∩ ctDescendantCone y).Nonempty ↔ signature x = signature y := by
  constructor
  · rintro ⟨z, hzx, hzy⟩
    rw [signature_eq_of_mem_ctDescendantCone hzx, signature_eq_of_mem_ctDescendantCone hzy]
  · intro hsig
    obtain ⟨z, hzx, hzy⟩ := (cDescendantCone_inter_nonempty_iff_signature_eq x y).mpr hsig
    exact ⟨z, cDescendantCone_subset_ctDescendantCone x hzx,
      cDescendantCone_subset_ctDescendantCone y hzy⟩

/-! ### Signature alterations under a single random insertion (Lemma 1) -/

/-- Predicate asserting that $s'$ is obtained from $s$ by a single point insertion
(Lemma 1(i)). -/
def IsPointInsertion {q : ℕ} (s s' : List (Fin q)) : Prop :=
  IsRandomInsertion s s'

@[simp, grind =]
theorem isPointInsertion_iff {q : ℕ} (s s' : List (Fin q)) :
    IsPointInsertion s s' ↔
      ∃ (u w : List (Fin q)) (r : Fin q), s = u ++ w ∧ s' = u ++ [r] ++ w :=
  Iff.rfl

theorem IsPointInsertion.length_eq {q : ℕ} {s s' : List (Fin q)} (h : IsPointInsertion s s') :
    s'.length = s.length + 1 := by
  rcases h with ⟨u, w, r, rfl, rfl⟩
  simp
  omega

/-- Predicate asserting that $s'$ is obtained from $s$ by a single point substitution by a
complementary symbol (Lemma 1(ii)): replacing one symbol $a$ in $s = u ++ [a] ++ w$ by
$\overline{a}$. -/
def IsComplPointSub {q : ℕ} (s s' : List (Fin q)) : Prop :=
  ∃ (u w : List (Fin q)) (a : Fin q), s = u ++ [a] ++ w ∧ s' = u ++ [complSymbol a] ++ w

@[simp, grind =]
theorem isComplPointSub_iff {q : ℕ} (s s' : List (Fin q)) :
    IsComplPointSub s s' ↔
      ∃ (u w : List (Fin q)) (a : Fin q), s = u ++ [a] ++ w ∧ s' = u ++ [complSymbol a] ++ w :=
  Iff.rfl

theorem IsComplPointSub.length_eq {q : ℕ} {s s' : List (Fin q)} (h : IsComplPointSub s s') :
    s'.length = s.length := by
  rcases h with ⟨u, w, a, rfl, rfl⟩
  simp

/-- Predicate asserting that $s'$ is obtained from $s$ by a burst insertion of length $2$
(Lemma 1(iii)): inserting two consecutive symbols $c_1, c_2$ at some position in $s$. -/
def IsTwoBurstInsertion {q : ℕ} (s s' : List (Fin q)) : Prop :=
  ∃ (u w : List (Fin q)) (c₁ c₂ : Fin q), s = u ++ w ∧ s' = u ++ [c₁, c₂] ++ w

@[simp, grind =]
theorem isTwoBurstInsertion_iff {q : ℕ} (s s' : List (Fin q)) :
    IsTwoBurstInsertion s s' ↔
      ∃ (u w : List (Fin q)) (c₁ c₂ : Fin q), s = u ++ w ∧ s' = u ++ [c₁, c₂] ++ w :=
  Iff.rfl

theorem IsTwoBurstInsertion.length_eq {q : ℕ} {s s' : List (Fin q)} (h : IsTwoBurstInsertion s s') :
    s'.length = s.length + 2 := by
  rcases h with ⟨u, w, c₁, c₂, rfl, rfl⟩
  simp
  omega

/-- Combined disjunction of possible signature alterations under at most one random insertion
(Lemma 1): the signature is either unchanged, or suffers (i) a point insertion, (ii) a point
substitution by a complementary symbol, or (iii) a burst insertion of length $2$. -/
def IsSignatureAlteration {q : ℕ} (s s' : List (Fin q)) : Prop :=
  s' = s ∨ IsPointInsertion s s' ∨ IsComplPointSub s s' ∨ IsTwoBurstInsertion s s'

private lemma IsSignatureAlteration.cons {q : ℕ} (a : Fin q) {s s' : List (Fin q)}
    (h : IsSignatureAlteration s s') : IsSignatureAlteration (a :: s) (a :: s') := by
  rcases h with rfl | ⟨u, w, r, rfl, rfl⟩ | ⟨u, w, b, rfl, rfl⟩ | ⟨u, w, c₁, c₂, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨a :: u, w, r, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a :: u, w, b, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a :: u, w, c₁, c₂, rfl, rfl⟩))

private lemma isSignatureAlteration_cons_left {q : ℕ} (r : Fin q) (w : List (Fin q)) :
    IsSignatureAlteration (signature w) (signature (r :: w)) := by
  cases w with
  | nil =>
    exact Or.inr (Or.inl ⟨[], [], r, rfl, rfl⟩)
  | cons a xs =>
    simp only [signature_cons_cons]
    split_ifs with hra
    · rcases hra with rfl | ha
      · exact Or.inl rfl
      · have hr : r = complSymbol a := by
          simpa using congrArg complSymbol ha.symm
        subst hr
        obtain ⟨t, h1, h2⟩ := signature_cons_complSymbol a xs
        rw [h1, h2]
        exact Or.inr (Or.inr (Or.inl ⟨[], t, a, rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨[], signature (a :: xs), r, rfl, rfl⟩)

private lemma isSignatureAlteration_of_insert_aux {q : ℕ} :
    ∀ (m : ℕ) (u : List (Fin q)), u.length = m →
      ∀ (r : Fin q) (w : List (Fin q)),
        IsSignatureAlteration (signature (u ++ w)) (signature (u ++ r :: w))
  | 0, [], _, r, w => isSignatureAlteration_cons_left r w
  | 1, [a], _, r, w => by
    simp only [List.singleton_append]
    have hcons : signature (a :: r :: w) =
        if IsSameOrCompl a r then signature (a :: w) else a :: signature (r :: w) :=
      signature_cons_cons a r w
    rw [hcons]
    split_ifs with har
    · exact Or.inl rfl
    · cases w with
      | nil =>
        exact Or.inr (Or.inl ⟨[a], [], r, rfl, rfl⟩)
      | cons b ws =>
        have hbw : signature (a :: b :: ws) =
            if IsSameOrCompl a b then signature (a :: ws) else a :: signature (b :: ws) :=
          signature_cons_cons a b ws
        rw [hbw]
        split_ifs with hab
        · have hnot : ¬ IsSameOrCompl r b := fun h ↦ har (hab.trans h.symm)
          have hrw : signature (r :: b :: ws) = r :: signature (b :: ws) := by
            simp only [signature_cons_cons, hnot, ↓reduceIte]
          rw [hrw]
          obtain ⟨t, ht1, ht2⟩ := signature_cons_complSymbol a ws
          rcases hab with hb | hb
          · rw [hb, ht1]
            exact Or.inr (Or.inr (Or.inr ⟨[a], t, r, a, rfl, rfl⟩))
          · rw [hb, ht1, ht2]
            exact Or.inr (Or.inr (Or.inr ⟨[a], t, r, complSymbol a, rfl, rfl⟩))
        · exact (isSignatureAlteration_cons_left r (b :: ws)).cons a
  | m + 2, a :: b :: us, hlen, r, w => by
    simp only [List.cons_append, signature_cons_cons]
    split_ifs with hab
    · exact isSignatureAlteration_of_insert_aux (m + 1) (a :: us) (by simpa using hlen) r w
    · exact (isSignatureAlteration_of_insert_aux (m + 1) (b :: us) (by simpa using hlen) r w).cons a

/-- When a single random insertion occurs in a sequence $x'$ to produce $x''$, the signature
$\sigma(x')$ is transformed into $\sigma(x'')$ by either no change, (i) a point insertion,
(ii) a point substitution by a complementary symbol, or (iii) a burst insertion of length $2$
(Lemma 1). -/
theorem signature_randomInsertion_cases {q : ℕ} {x' x'' : List (Fin q)}
    (hr : IsRandomInsertion x' x'') :
    IsSignatureAlteration (signature x') (signature x'') := by
  rcases hr with ⟨u, w, r, rfl, rfl⟩
  simpa using isSignatureAlteration_of_insert_aux u.length u rfl r w

/-- For an irreducible sequence $x \in \mathrm{Irr}(n)$ and any noisy descendant
$y \in D_{ct}^{*(\le 1)}(x)$, the signature $\sigma(y)$ is obtained from $x$ by either no change,
(i) a point insertion, (ii) a point substitution by a complementary symbol, or (iii) a burst
insertion of length $2$ (Lemma 1). -/
theorem signature_mem_noisyDescendantCone_cases {q n : ℕ} {x y : List (Fin q)}
    (hx : x ∈ irrWords q n) (hy : y ∈ noisyDescendantCone x) :
    signature y = x ∨
      IsPointInsertion x (signature y) ∨
      IsComplPointSub x (signature y) ∨
      IsTwoBurstInsertion x (signature y) := by
  rw [mem_irrWords] at hx
  rcases hy with hct | ⟨x', x'', hyct, hr, hx'ct⟩
  · left
    rw [← signature_eq_of_mem_ctDescendantCone hct, hx.2]
  · have hsig_x' : signature x' = x := by
      rw [← signature_eq_of_mem_ctDescendantCone hx'ct, hx.2]
    have hsig_y : signature y = signature x'' :=
      (signature_eq_of_mem_ctDescendantCone hyct).symm
    have hcases := signature_randomInsertion_cases hr
    rwa [hsig_x', ← hsig_y] at hcases

end Papers.arxiv_2509_24161
