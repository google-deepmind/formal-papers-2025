module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "The Tribonacci constant
   and finite automata", arXiv:2510.10834 (v2), https://arxiv.org/abs/2510.10834v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.MyhillNerode
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2510_10834.Representation
public import TauCeti.Computability.DFAO

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Tribonacci-Recognizable Relations, Synchronized Functions, and Automatic Sequences

This module formalizes Section 3 ("Tribonacci automata") of Jeffrey Shallit, *The Tribonacci
constant and finite automata* (`arXiv:2510.10834v2`):

1. **Tribonacci-recognizable relations, Tribonacci-synchronized functions, and
   Tribonacci-automatic sequences** (`tribTupleLanguage`, `minimalTribTupleLanguage`,
   `IsTribonacciRecognizable`, `IsTribonacciSynchronized`, `IsTribonacciAutomatic`).
2. **MSB-first existential projection and closure properties** (`projectLastMSBNFA`,
   `projectLastMSB`, `.union`, `.inter`, `.compl`, `.comap`, `.ex`).
3. **Leading-zero convention equivalence and fiber characterizations**
   (`isTribonacciRecognizable_iff_minimalParallel`,
   `isTribonacciSynchronized_iff_minimalParallel`, `isTribonacciAutomatic_iff_all_valid`,
   `IsTribonacciAutomatic.isTribonacciRecognizable_fiber`,
   `isTribonacciAutomatic_of_two_valued_of_isTribonacciRecognizable`).

## Source correspondence

* `trib2.tex`, Section 3 (lines 134–159) and Section 4
  (lines 194–201, `arXiv:2510.10834v2`).
-/

public section

namespace Papers.arxiv_2510_10834

/-! ### 1. Tribonacci-Recognizable Relations, Synchronized Functions, and Automatic Sequences -/

/-- The language of all componentwise valid words over $\{0, 1\}^k$ whose evaluated $k$-tuple of
natural numbers belongs to $A \subseteq \mathbb{N}^k$. -/
def tribTupleLanguage {k : ℕ} (A : Set (Fin k → ℕ)) : Language (Fin k → Bool) :=
  {w | IsTribTupleValid w ∧ evalTribTuple w ∈ A}

@[simp]
theorem mem_tribTupleLanguage_iff {k : ℕ} {A : Set (Fin k → ℕ)} {w : List (Fin k → Bool)} :
    w ∈ tribTupleLanguage A ↔ IsTribTupleValid w ∧ evalTribTuple w ∈ A := by rfl

/-- The minimal-length parallel language of $A \subseteq \mathbb{N}^k$: componentwise valid words
with no common leading all-zero symbol (`fun _ ↦ false`). -/
def minimalTribTupleLanguage {k : ℕ} (A : Set (Fin k → ℕ)) : Language (Fin k → Bool) :=
  {w | IsTribTupleValid w ∧ w.head? ≠ some (fun _ ↦ false) ∧ evalTribTuple w ∈ A}

@[simp]
theorem mem_minimalTribTupleLanguage_iff {k : ℕ} {A : Set (Fin k → ℕ)}
    {w : List (Fin k → Bool)} :
    w ∈ minimalTribTupleLanguage A ↔
      IsTribTupleValid w ∧ w.head? ≠ some (fun _ ↦ false) ∧ evalTribTuple w ∈ A := by rfl

/-- A $k$-ary relation $A \subseteq \mathbb{N}^k$ is Tribonacci-recognizable if its encoding
language `tribTupleLanguage A` of componentwise valid equal-length Tribonacci representations is
regular. -/
def IsTribonacciRecognizable {k : ℕ} (A : Set (Fin k → ℕ)) : Prop :=
  (tribTupleLanguage A).IsRegular

theorem isTribonacciRecognizable_def {k : ℕ} (A : Set (Fin k → ℕ)) :
    IsTribonacciRecognizable A = (tribTupleLanguage A).IsRegular := by rfl

/-- A function $f : \mathbb{N} \to \mathbb{N}$ is Tribonacci-synchronized (Section 3, lines 147–153
of `arXiv:2510.10834v2`) if its graph $\{(n, x) \in \mathbb{N}^2 \mid x = f(n)\}$ is
Tribonacci-recognizable. -/
def IsTribonacciSynchronized (f : ℕ → ℕ) : Prop :=
  IsTribonacciRecognizable {v : Fin 2 → ℕ | v 1 = f (v 0)}

theorem isTribonacciSynchronized_def (f : ℕ → ℕ) :
    IsTribonacciSynchronized f =
      IsTribonacciRecognizable {v : Fin 2 → ℕ | v 1 = f (v 0)} := by rfl

/-- A sequence $s : \mathbb{N} \to \Delta$ is Tribonacci-automatic (Section 3, lines 155–159 of
`arXiv:2510.10834v2`) if there exists a finite-state deterministic finite automaton with output
(`TauCeti.DFAO`) reading the canonical MSB-first Tribonacci representation `tribWord n` and
outputting $s(n)$ for all $n \in \mathbb{N}$. -/
def IsTribonacciAutomatic {Δ : Type*} (s : ℕ → Δ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO Bool σ Δ),
    ∀ n : ℕ, M.output (M.eval (tribWord n)) = s n

theorem isTribonacciAutomatic_def {Δ : Type*} (s : ℕ → Δ) :
    IsTribonacciAutomatic s =
      ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO Bool σ Δ),
        ∀ n : ℕ, M.output (M.eval (tribWord n)) = s n := by rfl

/-- Universe-polymorphic constructor for `IsTribonacciAutomatic` from any `Finite` state space. -/
theorem isTribonacciAutomatic_of_finite {σ Δ : Type*} [Finite σ]
    (M : TauCeti.DFAO Bool σ Δ) {s : ℕ → Δ}
    (hM : ∀ n : ℕ, M.output (M.eval (tribWord n)) = s n) :
    IsTribonacciAutomatic s := by
  let _ : Fintype σ := Fintype.ofFinite σ
  let e := Fintype.equivFin σ
  let M' : TauCeti.DFAO Bool (Fin (Fintype.card σ)) Δ :=
    { step := fun q a ↦ e (M.step (e.symm q) a)
      start := e M.start
      output := fun q ↦ M.output (e.symm q) }
  have heval (q : σ) (w : List Bool) : M'.evalFrom (e q) w = e (M.evalFrom q w) := by
    induction w generalizing q with
    | nil => simp
    | cons a u ih =>
      simp only [TauCeti.DFAO.evalFrom_cons, M', Equiv.symm_apply_apply]
      exact ih (M.step q a)
  refine ⟨Fin (Fintype.card σ), inferInstance, M', fun n ↦ ?_⟩
  rw [TauCeti.DFAO.eval_eq_evalFrom]
  change M.output (e.symm (M'.evalFrom (e M.start) (tribWord n))) = s n
  rw [heval, Equiv.symm_apply_apply, ← TauCeti.DFAO.eval_eq_evalFrom]
  exact hM n

/-- Universe-polymorphic refutation helper for `IsTribonacciAutomatic`: if $s$ is not
Tribonacci-automatic, no DFAO with any `Finite` state space $\sigma : \mathrm{Type}^*$ computes
$s(n)$ on all canonical Tribonacci representations `tribWord n`. -/
theorem not_isTribonacciAutomatic_of_finite {Δ : Type*} {s : ℕ → Δ}
    (hs : ¬ IsTribonacciAutomatic s) {σ : Type*} [Finite σ] (M : TauCeti.DFAO Bool σ Δ) :
    ¬ ∀ n : ℕ, M.output (M.eval (tribWord n)) = s n :=
  fun hM ↦ hs (isTribonacciAutomatic_of_finite M hM)

/-- The full relation $\mathbb{N}^k$ is Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_univ (k : ℕ) :
    IsTribonacciRecognizable (Set.univ : Set (Fin k → ℕ)) :=
  ⟨Fin k → Fin 4, inferInstance, tribTupleValidDFA k, by ext w; simp [tribTupleLanguage]⟩

/-! ### 2. MSB-First Existential Projection and Closure Properties -/

/-- MSB-first existential projection NFA eliminating the last coordinate of a $(k+1)$-track DFA `M`:
the initial state set closes `M.start` under arbitrary pre-runs of leading `false`s on the first $k$
tracks paired with any prefix `d : List Bool` on the last track, and each step guesses the next
bit `b : Bool` of the projected last track. -/
def projectLastMSBNFA {k : ℕ} {Q : Type*} (M : DFA (Fin (k + 1) → Bool) Q) :
    NFA (Fin k → Bool) Q where
  step q a := Set.range fun b : Bool ↦ M.step q (Fin.snoc a b)
  start := {q : Q | ∃ d : List Bool, M.eval (d.map (Fin.snoc (fun _ : Fin k ↦ false))) = q}
  accept := M.accept

/-- MSB-first existential projection DFA obtained by determinizing `projectLastMSBNFA M` via the
subset construction. -/
def projectLastMSB {k : ℕ} {Q : Type*} (M : DFA (Fin (k + 1) → Bool) Q) :
    DFA (Fin k → Bool) (Set Q) :=
  (projectLastMSBNFA M).toDFA

private lemma mem_projectLastMSBNFA_evalFrom_iff {k : ℕ} {Q : Type*}
    (M : DFA (Fin (k + 1) → Bool) Q) (S : Set Q) (w : List (Fin k → Bool)) (q' : Q) :
    q' ∈ (projectLastMSBNFA M).evalFrom S w ↔
      ∃ q ∈ S, ∃ u : List Bool,
        u.length = w.length ∧ M.evalFrom q (List.zipWith Fin.snoc w u) = q' := by
  induction w generalizing S with
  | nil =>
    simp only [NFA.evalFrom_nil, List.length_nil, List.length_eq_zero_iff, exists_eq_left,
      List.zipWith_nil_left, DFA.evalFrom_nil, exists_eq_right]
  | cons a w ih =>
    rw [NFA.evalFrom_cons, ih]
    constructor
    · rintro ⟨q₁, hq₁, u, hlen, heval⟩
      simp only [NFA.mem_stepSet, projectLastMSBNFA, Set.mem_range] at hq₁
      obtain ⟨q, hqS, b, rfl⟩ := hq₁
      exact ⟨q, hqS, b :: u, by simp [hlen], heval⟩
    · rintro ⟨q, hqS, u, hlen, heval⟩
      cases u with
      | nil => simp at hlen
      | cons b u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ⟨M.step q (Fin.snoc a b), ?_, u, hlen, heval⟩
        rw [NFA.mem_stepSet]; exact ⟨q, hqS, b, rfl⟩

private lemma map_zipWith_snoc_castSucc {k : ℕ} (w : List (Fin k → Bool)) (u : List Bool)
    (hlen : u.length = w.length) (i : Fin k) :
    (List.zipWith (Fin.snoc (α := fun _ ↦ Bool)) w u).map
      (fun x : Fin (k + 1) → Bool ↦ x i.castSucc) = w.map (· i) := by
  induction w generalizing u with
  | nil => simp
  | cons a w ih =>
    cases u with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [Fin.snoc_castSucc, ih u hlen]

private lemma map_zipWith_snoc_last {k : ℕ} (w : List (Fin k → Bool)) (u : List Bool)
    (hlen : u.length = w.length) :
    (List.zipWith (Fin.snoc (α := fun _ ↦ Bool)) w u).map
      (fun x : Fin (k + 1) → Bool ↦ x (Fin.last k)) = u := by
  induction w generalizing u with
  | nil => cases u with | nil => rfl | cons _ _ => simp at hlen
  | cons a w ih =>
    cases u with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [Fin.snoc_last, ih u hlen]

private lemma map_snoc_false_castSucc {k : ℕ} (d : List Bool) (i : Fin k) :
    (d.map (Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin k ↦ false))).map
      (fun x : Fin (k + 1) → Bool ↦ x i.castSucc) = List.replicate d.length false := by
  induction d with
  | nil => rfl
  | cons b d ih => simp [List.replicate_succ, Fin.snoc_castSucc, ih]

private lemma map_snoc_false_last {k : ℕ} (d : List Bool) :
    (d.map (Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin k ↦ false))).map
      (fun x : Fin (k + 1) → Bool ↦ x (Fin.last k)) = d := by
  induction d with
  | nil => rfl
  | cons b d ih => simp [Fin.snoc_last, ih]

/-- **Correctness of MSB-first existential projection**: if a $(k+1)$-track DFA `M` recognizes
`tribTupleLanguage A`, then `projectLastMSB M` recognizes
`tribTupleLanguage {x | ∃ y, Fin.snoc x y ∈ A}`. -/
theorem projectLastMSB_accepts {k : ℕ} {Q : Type*} (M : DFA (Fin (k + 1) → Bool) Q)
    (A : Set (Fin (k + 1) → ℕ)) (hM : M.accepts = tribTupleLanguage A) :
    (projectLastMSB M).accepts =
      tribTupleLanguage {x : Fin k → ℕ | ∃ y : ℕ, Fin.snoc x y ∈ A} := by
  rw [projectLastMSB, NFA.toDFA_correct]
  ext w
  rw [NFA.mem_accepts]
  have hmem :
      (∃ q' ∈ (projectLastMSBNFA M).accept,
        q' ∈ (projectLastMSBNFA M).evalFrom (projectLastMSBNFA M).start w) ↔
      ∃ d u : List Bool, u.length = w.length ∧
        (d.map (Fin.snoc (fun _ : Fin k ↦ false)) ++
          List.zipWith Fin.snoc w u) ∈ M.accepts := by
    constructor
    · rintro ⟨q', hq', hpath⟩
      rw [mem_projectLastMSBNFA_evalFrom_iff] at hpath
      obtain ⟨q, ⟨d, rfl⟩, u, hlen, rfl⟩ := hpath
      refine ⟨d, u, hlen, ?_⟩
      rw [DFA.mem_accepts, DFA.eval_append]; exact hq'
    · rintro ⟨d, u, hlen, hacc⟩
      rw [DFA.mem_accepts, DFA.eval_append] at hacc
      refine ⟨_, hacc, ?_⟩
      rw [mem_projectLastMSBNFA_evalFrom_iff]; exact ⟨_, ⟨d, rfl⟩, u, hlen, rfl⟩
  rw [hmem, hM]
  have htrack (d u : List Bool) (hlen : u.length = w.length) :
      let W := d.map (Fin.snoc (fun _ : Fin k ↦ false)) ++ List.zipWith Fin.snoc w u
      (IsTribTupleValid W ↔ IsTribTupleValid w ∧ IsTribValid (d ++ u)) ∧
      evalTribTuple W = Fin.snoc (evalTribTuple w) (evalTribWord (d ++ u)) := by
    intro W
    have hcast (i : Fin k) :
        W.map (· i.castSucc) = List.replicate d.length false ++ w.map (· i) := by
      dsimp only [W]
      rw [List.map_append, map_snoc_false_castSucc, map_zipWith_snoc_castSucc w u hlen]
    have hlast : W.map (· (Fin.last k)) = d ++ u := by
      dsimp only [W]
      rw [List.map_append, map_snoc_false_last, map_zipWith_snoc_last w u hlen]
    refine ⟨?_, ?_⟩
    · simp only [isTribTupleValid_iff, Fin.forall_fin_succ', hlast, hcast,
        List.no111_replicate_false_append, and_comm]
    · funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [evalTribTuple_apply, hlast, Fin.snoc_last]
      · intro i
        simp [evalTribTuple_apply, evalTribWord_def, hcast, Fin.snoc_castSucc,
          List.tribVal_replicate_false_append]
  simp only [mem_tribTupleLanguage_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, u, hlen, hvalW, hevalW⟩
    obtain ⟨hval_iff, heval_eq⟩ := htrack d u hlen
    exact ⟨(hval_iff.mp hvalW).1, evalTribWord (d ++ u), heval_eq ▸ hevalW⟩
  · rintro ⟨hw, y, hy⟩
    set v : List Bool := List.replicate w.length false ++ tribWord y
    set d : List Bool := v.take (tribWord y).length
    set u : List Bool := v.drop (tribWord y).length
    have hdu : d ++ u = v := List.take_append_drop (tribWord y).length v
    have hlen : u.length = w.length := by simp [u, v]
    obtain ⟨hval_iff, heval_eq⟩ := htrack d u hlen
    have hv_val : IsTribValid (d ++ u) := by
      rw [hdu]
      exact (List.no111_replicate_false_append w.length _).mpr (isTribValid_tribWord y)
    have hv_eval : evalTribWord (d ++ u) = y := by
      change (d ++ u).tribVal = y
      rw [hdu, List.tribVal_replicate_false_append, Nat.tribVal_tribRep]
    refine ⟨d, u, hlen, hval_iff.mpr ⟨hw, hv_val⟩, ?_⟩
    rwa [heval_eq, hv_eval]

/-- `IsTribonacciRecognizable` is closed under union. -/
theorem IsTribonacciRecognizable.union {k : ℕ} {A B : Set (Fin k → ℕ)}
    (hA : IsTribonacciRecognizable A) (hB : IsTribonacciRecognizable B) :
    IsTribonacciRecognizable (A ∪ B) := by
  have heq : tribTupleLanguage (A ∪ B) = tribTupleLanguage A + tribTupleLanguage B := by
    ext w; rw [Language.mem_add]; simp only [mem_tribTupleLanguage_iff, Set.mem_union, and_or_left]
  rw [isTribonacciRecognizable_def, heq]; exact hA.add hB

/-- `IsTribonacciRecognizable` is closed under intersection. -/
theorem IsTribonacciRecognizable.inter {k : ℕ} {A B : Set (Fin k → ℕ)}
    (hA : IsTribonacciRecognizable A) (hB : IsTribonacciRecognizable B) :
    IsTribonacciRecognizable (A ∩ B) := by
  have heq : tribTupleLanguage (A ∩ B) = tribTupleLanguage A ⊓ tribTupleLanguage B := by
    ext w; simp only [Language.mem_inf, mem_tribTupleLanguage_iff, Set.mem_inter_iff]; tauto
  rw [isTribonacciRecognizable_def, heq]; exact hA.inf hB

/-- `IsTribonacciRecognizable` is closed under complement inside $\mathbb{N}^k$. -/
theorem IsTribonacciRecognizable.compl {k : ℕ} {A : Set (Fin k → ℕ)}
    (hA : IsTribonacciRecognizable A) :
    IsTribonacciRecognizable (Aᶜ) := by
  obtain ⟨Q, _, M, hM⟩ := hA
  refine ⟨Q × (Fin k → Fin 4), inferInstance, (Mᶜ).prodInter (tribTupleValidDFA k), ?_⟩
  ext w
  rw [DFA.mem_prodInter_accepts_iff, DFA.accepts_compl, tribTupleValidDFA_accepts]
  change w ∉ M.accepts ∧ IsTribTupleValid w ↔ IsTribTupleValid w ∧ evalTribTuple w ∉ A
  rw [hM, mem_tribTupleLanguage_iff]; tauto

/-- `IsTribonacciRecognizable` is closed under coordinate reindexing / pullback along any map
$\sigma : \mathrm{Fin}\, m \to \mathrm{Fin}\, k$. -/
theorem IsTribonacciRecognizable.comap {m k : ℕ} (σ : Fin m → Fin k) {A : Set (Fin m → ℕ)}
    (hA : IsTribonacciRecognizable A) :
    IsTribonacciRecognizable {x : Fin k → ℕ | (fun i ↦ x (σ i)) ∈ A} := by
  obtain ⟨Q, _, M, hM⟩ := hA
  let f : (Fin k → Bool) → (Fin m → Bool) := fun a i ↦ a (σ i)
  refine ⟨Q × (Fin k → Fin 4), inferInstance, (M.comap f).prodInter (tribTupleValidDFA k), ?_⟩
  ext w
  have hcomap : w ∈ (M.comap f).accepts ↔ w.map f ∈ M.accepts := by
    rw [DFA.mem_accepts, DFA.eval_comap, DFA.comap_accept, ← DFA.mem_accepts]
  rw [DFA.mem_prodInter_accepts_iff, hcomap, hM, tribTupleValidDFA_accepts]
  change (IsTribTupleValid (w.map f) ∧ evalTribTuple (w.map f) ∈ A) ∧ IsTribTupleValid w ↔
    IsTribTupleValid w ∧ (fun i ↦ evalTribTuple w (σ i)) ∈ A
  have heval : evalTribTuple (w.map f) = fun i ↦ evalTribTuple w (σ i) := by
    funext i; simp [evalTribTuple_apply, List.map_map, Function.comp_def, f]
  have hval (hw : IsTribTupleValid w) : IsTribTupleValid (w.map f) :=
    isTribTupleValid_iff.mpr fun i ↦ by
      simpa [List.map_map, Function.comp_def, f] using isTribTupleValid_iff.mp hw (σ i)
  rw [heval]
  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨hval h2, h1⟩, h2⟩⟩

/-- `IsTribonacciRecognizable` is closed under existential quantification over the last
coordinate. -/
theorem IsTribonacciRecognizable.ex {k : ℕ} {A : Set (Fin (k + 1) → ℕ)}
    (hA : IsTribonacciRecognizable A) :
    IsTribonacciRecognizable {x : Fin k → ℕ | ∃ y : ℕ, Fin.snoc x y ∈ A} := by
  obtain ⟨Q, _, M, hM⟩ := hA
  exact ⟨Set Q, inferInstance, projectLastMSB M, projectLastMSB_accepts M A hM⟩

/-! ### 3. Leading-Zero Convention Equivalence and Automatic Fiber Characterizations -/

private def stripLeadingZeroTuples {k : ℕ} : List (Fin k → Bool) → List (Fin k → Bool)
  | [] => []
  | a :: u => if a = (fun _ ↦ false) then stripLeadingZeroTuples u else a :: u

private lemma head?_stripLeadingZeroTuples_ne {k : ℕ} (w : List (Fin k → Bool)) :
    (stripLeadingZeroTuples w).head? ≠ some (fun _ ↦ false) := by
  induction w with
  | nil => simp [stripLeadingZeroTuples]
  | cons a u ih =>
    simp only [stripLeadingZeroTuples]
    split_ifs with ha
    · exact ih
    · simp [ha]

private lemma isTribTupleValid_stripLeadingZeroTuples {k : ℕ} {w : List (Fin k → Bool)}
    (hw : IsTribTupleValid w) : IsTribTupleValid (stripLeadingZeroTuples w) := by
  induction w with
  | nil => exact isTribTupleValid_iff.mpr fun _ ↦ List.no111_nil
  | cons a u ih =>
    simp only [stripLeadingZeroTuples]
    split_ifs with ha
    · exact ih (isTribTupleValid_iff.mpr fun j ↦ (isTribTupleValid_iff.mp hw j).of_cons)
    · exact hw

private lemma evalTribTuple_stripLeadingZeroTuples {k : ℕ} (w : List (Fin k → Bool)) :
    evalTribTuple (stripLeadingZeroTuples w) = evalTribTuple w := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    simp only [stripLeadingZeroTuples]
    split_ifs with ha
    · rw [ih]
      funext j
      simp [evalTribTuple_apply, evalTribWord_def, ha, List.tribVal_false_cons]
    · rfl

private def noLeadingZeroTupleDFA (k : ℕ) : DFA (Fin k → Bool) (Fin 3) where
  step q a :=
    if q = 0 then (if a = (fun _ ↦ false) then 2 else 1)
    else q
  start := 0
  accept := {q : Fin 3 | q ≠ 2}

private lemma noLeadingZeroTupleDFA_evalFrom_one {k : ℕ} (w : List (Fin k → Bool)) :
    (noLeadingZeroTupleDFA k).evalFrom 1 w = 1 := by
  induction w with
  | nil => rfl
  | cons a u ih => exact ih

private lemma noLeadingZeroTupleDFA_evalFrom_two {k : ℕ} (w : List (Fin k → Bool)) :
    (noLeadingZeroTupleDFA k).evalFrom 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons a u ih => exact ih

private lemma noLeadingZeroTupleDFA_accepts (k : ℕ) :
    (noLeadingZeroTupleDFA k).accepts =
      {w : List (Fin k → Bool) | w.head? ≠ some (fun _ ↦ false)} := by
  ext w
  cases w with
  | nil =>
    change (0 : Fin 3) ≠ 2 ↔ (none : Option (Fin k → Bool)) ≠ some (fun _ ↦ false)
    simp
  | cons a u =>
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons]
    have hstep :
        (noLeadingZeroTupleDFA k).step (noLeadingZeroTupleDFA k).start a =
          if a = (fun _ ↦ false) then 2 else 1 := by
      simp [noLeadingZeroTupleDFA]
    rw [hstep]
    split_ifs with ha
    · rw [noLeadingZeroTupleDFA_evalFrom_two]
      change (2 : Fin 3) ≠ 2 ↔ (a :: u).head? ≠ some (fun _ ↦ false)
      simp [ha]
    · rw [noLeadingZeroTupleDFA_evalFrom_one]
      change (1 : Fin 3) ≠ 2 ↔ (a :: u).head? ≠ some (fun _ ↦ false)
      simp [ha]

private def stripZeroTupleDFA {k : ℕ} {Q : Type*} (M : DFA (Fin k → Bool) Q) :
    DFA (Fin k → Bool) (Option Q) where
  step
    | none, a => if a = (fun _ ↦ false) then none else some (M.step M.start a)
    | some q, a => some (M.step q a)
  start := none
  accept := {s | match s with | none => M.start ∈ M.accept | some q => q ∈ M.accept}

private lemma stripZeroTupleDFA_evalFrom_some {k : ℕ} {Q : Type*}
    (M : DFA (Fin k → Bool) Q) (q : Q) (w : List (Fin k → Bool)) :
    (stripZeroTupleDFA M).evalFrom (some q) w = some (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (M.step q a)

private lemma stripZeroTupleDFA_mem_accepts_iff {k : ℕ} {Q : Type*}
    (M : DFA (Fin k → Bool) Q) (w : List (Fin k → Bool)) :
    w ∈ (stripZeroTupleDFA M).accepts ↔ stripLeadingZeroTuples w ∈ M.accepts := by
  rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval]
  induction w with
  | nil => rfl
  | cons a u ih =>
    simp only [DFA.evalFrom_cons, stripLeadingZeroTuples]
    split_ifs with ha
    · have hstep : (stripZeroTupleDFA M).step none a = none := by
        simp [stripZeroTupleDFA, ha]
      rw [show (stripZeroTupleDFA M).start = none from rfl, hstep]
      exact ih
    · have hstep : (stripZeroTupleDFA M).step none a = some (M.step M.start a) := by
        simp [stripZeroTupleDFA, ha]
      rw [show (stripZeroTupleDFA M).start = none from rfl, hstep,
        stripZeroTupleDFA_evalFrom_some]
      rfl

/-- **Leading-zero convention equivalence for Tribonacci-recognizable relations**:
a $k$-ary relation $A \subseteq \mathbb{N}^k$ is Tribonacci-recognizable with arbitrary common
leading-zero padding if and only if its minimal-length parallel Tribonacci language
`minimalTribTupleLanguage A` (no common leading all-`false` symbol) is regular. -/
theorem isTribonacciRecognizable_iff_minimalParallel {k : ℕ} (A : Set (Fin k → ℕ)) :
    IsTribonacciRecognizable A ↔ (minimalTribTupleLanguage A).IsRegular := by
  constructor
  · rintro ⟨Q, _, M, hM⟩
    refine ⟨Q × Fin 3, inferInstance, M.prodInter (noLeadingZeroTupleDFA k), ?_⟩
    ext w
    rw [DFA.mem_prodInter_accepts_iff, hM, noLeadingZeroTupleDFA_accepts,
      mem_tribTupleLanguage_iff, mem_minimalTribTupleLanguage_iff]
    change (IsTribTupleValid w ∧ evalTribTuple w ∈ A) ∧ w.head? ≠ some (fun _ ↦ false) ↔
      IsTribTupleValid w ∧ w.head? ≠ some (fun _ ↦ false) ∧ evalTribTuple w ∈ A
    tauto
  · rintro ⟨Q, _, M, hM⟩
    refine ⟨Option Q × (Fin k → Fin 4), inferInstance,
      (stripZeroTupleDFA M).prodInter (tribTupleValidDFA k), ?_⟩
    ext w
    rw [DFA.mem_prodInter_accepts_iff, stripZeroTupleDFA_mem_accepts_iff, hM,
      tribTupleValidDFA_accepts, mem_minimalTribTupleLanguage_iff, mem_tribTupleLanguage_iff]
    change (IsTribTupleValid (stripLeadingZeroTuples w) ∧
        (stripLeadingZeroTuples w).head? ≠ some (fun _ ↦ false) ∧
        evalTribTuple (stripLeadingZeroTuples w) ∈ A) ∧ IsTribTupleValid w ↔
      IsTribTupleValid w ∧ evalTribTuple w ∈ A
    rw [evalTribTuple_stripLeadingZeroTuples]
    exact ⟨fun ⟨⟨_, _, hA⟩, hv⟩ ↦ ⟨hv, hA⟩,
      fun ⟨hv, hA⟩ ↦ ⟨⟨isTribTupleValid_stripLeadingZeroTuples hv,
        head?_stripLeadingZeroTuples_ne w, hA⟩, hv⟩⟩

/-- **Leading-zero convention equivalence for Tribonacci-synchronized functions**:
`IsTribonacciSynchronized f` holds if and only if the minimal-length parallel language of the
graph $\{(n, x) \mid x = f(n)\}$ is regular. -/
theorem isTribonacciSynchronized_iff_minimalParallel (f : ℕ → ℕ) :
    IsTribonacciSynchronized f ↔
      (minimalTribTupleLanguage {v : Fin 2 → ℕ | v 1 = f (v 0)}).IsRegular :=
  isTribonacciRecognizable_iff_minimalParallel {v : Fin 2 → ℕ | v 1 = f (v 0)}

/-- Universe-polymorphic and convention-independent constructor for `IsTribonacciRecognizable`
from any `Finite` state space DFA `M` agreeing with `A` on componentwise valid Tribonacci
inputs (irrespective of how `M` behaves on invalid `111`-containing words). -/
theorem isTribonacciRecognizable_of_finite {k : ℕ} {Q : Type*} [Finite Q]
    (M : DFA (Fin k → Bool) Q) {A : Set (Fin k → ℕ)}
    (hM : ∀ w : List (Fin k → Bool), IsTribTupleValid w →
      (w ∈ M.accepts ↔ evalTribTuple w ∈ A)) :
    IsTribonacciRecognizable A := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let M' : DFA (Fin k → Bool) (Fin (Fintype.card Q)) :=
    { step := fun q a ↦ e (M.step (e.symm q) a)
      start := e M.start
      accept := {q | e.symm q ∈ M.accept} }
  have heval (q : Q) (w : List (Fin k → Bool)) :
      M'.evalFrom (e q) w = e (M.evalFrom q w) := by
    induction w generalizing q with
    | nil => simp
    | cons a u ih =>
      simp only [DFA.evalFrom_cons, M', Equiv.symm_apply_apply]
      exact ih (M.step q a)
  have hacc (w : List (Fin k → Bool)) : w ∈ M'.accepts ↔ w ∈ M.accepts := by
    rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval]
    change e.symm (M'.evalFrom (e M.start) w) ∈ M.accept ↔ M.evalFrom M.start w ∈ M.accept
    rw [heval, Equiv.symm_apply_apply]
  refine ⟨Fin (Fintype.card Q) × (Fin k → Fin 4), inferInstance,
    M'.prodInter (tribTupleValidDFA k), ?_⟩
  ext w
  rw [DFA.mem_prodInter_accepts_iff, hacc, tribTupleValidDFA_accepts, mem_tribTupleLanguage_iff]
  change (w ∈ M.accepts ∧ IsTribTupleValid w) ↔ IsTribTupleValid w ∧ evalTribTuple w ∈ A
  exact ⟨fun ⟨hw, hv⟩ ↦ ⟨hv, (hM w hv).mp hw⟩, fun ⟨hv, hA⟩ ↦ ⟨(hM w hv).mpr hA, hv⟩⟩

/-- A $k$-ary relation $A \subseteq \mathbb{N}^k$ is Tribonacci-recognizable if and only if there
exists a finite-state DFA over $\{0, 1\}^k$ that agrees with $A$ on all componentwise valid
Tribonacci inputs (with arbitrary behavior on invalid `111`-containing words). -/
theorem isTribonacciRecognizable_iff_exists_dfa_agree_on_valid {k : ℕ} (A : Set (Fin k → ℕ)) :
    IsTribonacciRecognizable A ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : DFA (Fin k → Bool) Q),
        ∀ w : List (Fin k → Bool), IsTribTupleValid w →
          (w ∈ M.accepts ↔ evalTribTuple w ∈ A) := by
  constructor
  · rintro ⟨Q, hQ, M, hM⟩
    refine ⟨Q, hQ, M, fun w hw ↦ ?_⟩
    rw [hM, mem_tribTupleLanguage_iff]
    exact and_iff_right hw
  · rintro ⟨Q, _, M, hM⟩
    exact isTribonacciRecognizable_of_finite M hM

/-- A function $f : \mathbb{N} \to \mathbb{N}$ is Tribonacci-synchronized if and only if there
exists a finite-state $2$-track DFA over $\{0, 1\}^2$ accepting a componentwise valid word $w$ if
and only if $\mathrm{eval}(w_1) = f(\mathrm{eval}(w_0))$. -/
theorem isTribonacciSynchronized_iff_exists_dfa_agree_on_valid (f : ℕ → ℕ) :
    IsTribonacciSynchronized f ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : DFA (Fin 2 → Bool) Q),
        ∀ w : List (Fin 2 → Bool), IsTribTupleValid w →
          (w ∈ M.accepts ↔ evalTribTuple w 1 = f (evalTribTuple w 0)) := by
  rw [isTribonacciSynchronized_def]
  exact isTribonacciRecognizable_iff_exists_dfa_agree_on_valid {v : Fin 2 → ℕ | v 1 = f (v 0)}

private def stripZerosDFAO {σ Δ : Type*} (M : TauCeti.DFAO Bool σ Δ) :
    TauCeti.DFAO Bool (Option σ) Δ where
  step
    | none, false => none
    | none, true => some (M.step M.start true)
    | some q, a => some (M.step q a)
  start := none
  output
    | none => M.output M.start
    | some q => M.output q

private lemma stripZerosDFAO_evalFrom_some {σ Δ : Type*} (M : TauCeti.DFAO Bool σ Δ)
    (q : σ) (w : List Bool) :
    (stripZerosDFAO M).evalFrom (some q) w = some (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => simp
  | cons a u ih =>
    simp only [TauCeti.DFAO.evalFrom_cons, stripZerosDFAO]
    exact ih (M.step q a)

private lemma stripZerosDFAO_output_eval {σ Δ : Type*} (M : TauCeti.DFAO Bool σ Δ)
    (w : List Bool) :
    (stripZerosDFAO M).output ((stripZerosDFAO M).eval w) =
      M.output (M.eval (stripLeadingZeros w)) := by
  rw [TauCeti.DFAO.eval_eq_evalFrom]
  induction w with
  | nil => simp [stripZerosDFAO, TauCeti.DFAO.eval_eq_evalFrom]
  | cons a u ih =>
    cases a
    · simpa [TauCeti.DFAO.evalFrom_cons, stripZerosDFAO] using ih
    · rw [stripLeadingZeros_true_cons, TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.eval_eq_evalFrom,
        TauCeti.DFAO.evalFrom_cons]
      have hstep : (stripZerosDFAO M).step (stripZerosDFAO M).start true =
          some (M.step M.start true) := rfl
      rw [hstep, stripZerosDFAO_evalFrom_some]
      rfl

/-- **Leading-zero convention equivalence for Tribonacci-automatic sequences**:
a sequence $s : \mathbb{N} \to \Delta$ is Tribonacci-automatic (on canonical `tribWord n`) if and
only if there is a finite-state DFAO computing $s(\mathrm{eval}(w))$ on *every* valid Tribonacci
word $w$ (with arbitrary leading `false`s). -/
theorem isTribonacciAutomatic_iff_all_valid {Δ : Type*} (s : ℕ → Δ) :
    IsTribonacciAutomatic s ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO Bool σ Δ),
        ∀ w : List Bool, IsTribValid w → M.output (M.eval w) = s (evalTribWord w) := by
  constructor
  · rintro ⟨σ, _, M, hM⟩
    refine ⟨Option σ, inferInstance, stripZerosDFAO M, fun w hw ↦ ?_⟩
    rw [stripZerosDFAO_output_eval, stripLeadingZeros_eq_tribWord_of_isTribValid hw, hM]
  · rintro ⟨σ, hσ, M, hM⟩
    refine ⟨σ, hσ, M, fun n ↦ ?_⟩
    simpa [evalTribWord_tribWord] using hM (tribWord n) (isTribValid_tribWord n)

/-- Every output fiber `{v : Fin 1 → ℕ | s (v 0) = d}` of a Tribonacci-automatic sequence
$s : \mathbb{N} \to \Delta$ is Tribonacci-recognizable (with arbitrary leading-zero padding). -/
theorem IsTribonacciAutomatic.isTribonacciRecognizable_fiber {Δ : Type*} {s : ℕ → Δ}
    (hs : IsTribonacciAutomatic s) (d : Δ) :
    IsTribonacciRecognizable {v : Fin 1 → ℕ | s (v 0) = d} := by
  obtain ⟨σ, _, M, hM⟩ := hs
  let N : DFA (Fin 1 → Bool) (Option σ × (Fin 1 → Fin 4)) :=
    (((stripZerosDFAO M).toDFA {d}).comap (· 0)).prodInter (tribTupleValidDFA 1)
  refine ⟨Option σ × (Fin 1 → Fin 4), inferInstance, N, ?_⟩
  ext w
  have hcomap :
      w ∈ (((stripZerosDFAO M).toDFA {d}).comap (· 0)).accepts ↔
        (stripZerosDFAO M).output ((stripZerosDFAO M).eval (w.map (· 0))) = d := by
    rw [DFA.mem_accepts, DFA.eval_comap, DFA.comap_accept, ← DFA.mem_accepts,
      TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff]
  rw [DFA.mem_prodInter_accepts_iff, hcomap, stripZerosDFAO_output_eval,
    tribTupleValidDFA_accepts, mem_tribTupleLanguage_iff]
  change M.output (M.eval (stripLeadingZeros (w.map (· 0)))) = d ∧ IsTribTupleValid w ↔
    IsTribTupleValid w ∧ s (evalTribTuple w 0) = d
  constructor
  · rintro ⟨hout, hval⟩
    rw [evalTribTuple_apply]
    rw [stripLeadingZeros_eq_tribWord_of_isTribValid (isTribTupleValid_iff.mp hval 0), hM] at hout
    exact ⟨hval, hout⟩
  · rintro ⟨hval, hs_eq⟩
    rw [evalTribTuple_apply] at hs_eq
    rw [stripLeadingZeros_eq_tribWord_of_isTribValid (isTribTupleValid_iff.mp hval 0), hM]
    exact ⟨hs_eq, hval⟩

/-- A sequence $s : \mathbb{N} \to \Delta$ taking values in a two-element set $\{d_1, d_2\}$ is
Tribonacci-automatic whenever the single fiber $\{v : \mathrm{Fin}\, 1 \to \mathbb{N} \mid
s(v(0)) = d_1\}$ is Tribonacci-recognizable. -/
theorem isTribonacciAutomatic_of_two_valued_of_isTribonacciRecognizable {Δ : Type*}
    {s : ℕ → Δ} {d₁ d₂ : Δ} (hval : ∀ n : ℕ, s n = d₁ ∨ s n = d₂)
    (hrec : IsTribonacciRecognizable {v : Fin 1 → ℕ | s (v 0) = d₁}) :
    IsTribonacciAutomatic s := by
  classical
  obtain ⟨σ, hσ, M, hM⟩ := hrec
  let D : TauCeti.DFAO Bool σ Δ :=
    { step := fun q a ↦ M.step q (fun _ ↦ a)
      start := M.start
      output := fun q ↦ if q ∈ M.accept then d₁ else d₂ }
  refine ⟨σ, hσ, D, fun n ↦ ?_⟩
  have hevalFrom (q : σ) (u : List Bool) :
      D.evalFrom q u = M.evalFrom q (u.map (fun a _ ↦ a)) := by
    induction u generalizing q with
    | nil => simp
    | cons a u ih =>
      simp only [TauCeti.DFAO.evalFrom_cons, List.map_cons, DFA.evalFrom_cons]
      exact ih (M.step q (fun _ ↦ a))
  have heval : D.eval (tribWord n) = M.eval ((tribWord n).map (fun a _ ↦ a)) := by
    rw [TauCeti.DFAO.eval_eq_evalFrom]; exact hevalFrom M.start (tribWord n)
  have hmap : ((tribWord n).map (fun a : Bool ↦ fun _ : Fin 1 ↦ a)).map (· 0) = tribWord n := by
    simp [List.map_map, Function.comp_def]
  have hmem : M.eval ((tribWord n).map (fun a _ ↦ a)) ∈ M.accept ↔ s n = d₁ := by
    rw [← DFA.mem_accepts, hM, mem_tribTupleLanguage_iff]
    simp [evalTribTuple_apply, hmap, Function.comp_def, isTribValid_tribWord]
  change (if D.eval (tribWord n) ∈ M.accept then d₁ else d₂) = s n
  rw [heval]
  split_ifs with hacc
  · exact (hmem.mp hacc).symm
  · have hne : s n ≠ d₁ := mt hmem.mpr hacc
    rcases hval n with h1 | h2 <;> [exact False.elim (hne h1); exact h2.symm]

end Papers.arxiv_2510_10834
