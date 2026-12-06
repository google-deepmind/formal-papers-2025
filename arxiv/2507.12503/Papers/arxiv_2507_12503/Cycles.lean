module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keishi Sando, Hideitsu Hino, "Complex
   non-backtracking matrix for directed graphs", arXiv:2507.12503 (v1),
   https://arxiv.org/abs/2507.12503, DOI: https://doi.org/10.1093/comnet/cnaf012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12503.Defs
public import PaperLib.Combinatorics.SimpleGraph.LewisHomotopy
public import Mathlib.Data.ZMod.Basic

/-!
# Non-Backtracking Mixed Walks, Closed-Walk Primitivity, Cyclic Equivalence, and Rotations

Non-backtracking (`IsReduced`) mixed walks, closed-walk powers, tails, tailless non-backtracking
cycles, primitivity, cyclic shift equivalence, exact cyclic orbit cardinality `#[C] = |C|` for
primitive closed walks, unique primitive-root factorization, and modular walk rotations under
standard Lean axioms.

## Main declarations

- **Non-backtracking walks, powers, tails, and primitivity**:
  `isReduced_iff_isChain_darts`, `isReduced_cons_iff`, `isReduced_append_iff`,
  `isReduced_concat_iff`, `iterPow`, `HasTail`, `IsTaillessNBT`, `IsPrimitiveClosedWalk`,
  `exists_isPrimitiveClosedWalk_iterPow`, `existsUnique_isPrimitiveClosedWalk_iterPow`.
- **Bundled closed walks and cyclic shift equivalence**:
  `ClosedWalk`, `ClosedWalk.rotateOne`, `ClosedWalk.rotate`, `ClosedWalk.IsCyclicEquiv`,
  `ClosedWalk.isPrimitiveClosedWalk_iff_forall_rotate_ne`,
  `ClosedWalk.isPrimitiveClosedWalk_rotate_iff`, `ClosedWalk.rotate_injOn_of_isPrimitive`,
  `ClosedWalk.ncard_isCyclicEquiv_eq_length`.
- **Step, dart, and modular walk rotations**:
  `stepRotation`, `dartRotation`, `walkIntRotation`, `walkRotation`,
  `walkRotation_eq_of_isCyclicEquiv`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v1`, `main.tex`
  (Section 2.1, lines 155–192, and cycle properties on line 442).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function

/-! ### 1. Non-Backtracking Walks, Powers, Tails, and Primitivity -/

section NonBacktrackingAndCycles
variable {V : Type*} {H : SimpleGraph V}

/-- Characterization of non-backtracking (`IsReduced`) walks as dart chains with `d₁.symm ≠ d₂`. -/
theorem isReduced_iff_isChain_darts {u v : V} (p : H.Walk u v) :
    p.IsReduced ↔ p.darts.IsChain fun d₁ d₂ ↦ d₁.symm ≠ d₂ := by
  induction p with
  | nil => simp
  | @cons _ _ _ _ q ih =>
    cases q with
    | nil => simp
    | cons _ _ =>
      rw [SimpleGraph.Walk.isReduced_cons_cons_iff, ih]
      dsimp only [SimpleGraph.Walk.darts]; rw [List.isChain_cons_cons]
      exact and_congr_left' ⟨fun hne hs ↦ hne (congrArg (fun d : H.Dart ↦ d.snd) hs),
        fun hne heq ↦ by subst heq; exact hne rfl⟩

/-- Non-backtracking criterion for prepending a single step `Walk.cons h p`. -/
theorem isReduced_cons_iff {u v w : V} (h : H.Adj u v) (p : H.Walk v w) :
    (SimpleGraph.Walk.cons h p).IsReduced ↔
      p.IsReduced ∧ ∀ d, p.darts.head? = some d → (⟨(u, v), h⟩ : H.Dart).symm ≠ d := by
  rw [isReduced_iff_isChain_darts, isReduced_iff_isChain_darts,
    SimpleGraph.Walk.darts_cons, List.isChain_cons]
  exact and_comm

/-- Non-backtracking criterion for concatenating two walks `p.append q`. -/
theorem isReduced_append_iff {u v w : V} (p : H.Walk u v) (q : H.Walk v w) :
    (p.append q).IsReduced ↔ p.IsReduced ∧ q.IsReduced ∧
      ∀ d₁ d₂, p.darts.getLast? = some d₁ → q.darts.head? = some d₂ → d₁.symm ≠ d₂ := by
  rw [isReduced_iff_isChain_darts, isReduced_iff_isChain_darts, isReduced_iff_isChain_darts,
    SimpleGraph.Walk.darts_append, List.isChain_append]; simp only [Option.mem_def]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun d₁ d₂ hd₁ hd₂ ↦ h₃ d₁ hd₁ d₂ hd₂⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun d₁ hd₁ d₂ hd₂ ↦ h₃ d₁ d₂ hd₁ hd₂⟩⟩

/-- Non-backtracking criterion for appending a single trailing step `p.concat h`. -/
theorem isReduced_concat_iff {u v w : V} (p : H.Walk u v) (h : H.Adj v w) :
    (p.concat h).IsReduced ↔
      p.IsReduced ∧ ∀ d, p.darts.getLast? = some d → d.symm ≠ ⟨(v, w), h⟩ := by
  rw [SimpleGraph.Walk.concat_eq_append, isReduced_append_iff]; simp

/-- The `r`-fold repetition $C^r$ of a closed walk `C : H.Walk u u`. -/
@[expose] def iterPow {u : V} (C : H.Walk u u) : ℕ → H.Walk u u
  | 0 => .nil
  | r + 1 => C.append (iterPow C r)

lemma iterPow_def {u : V} (C : H.Walk u u) (r : ℕ) :
    iterPow C r = Nat.rec .nil (fun _ acc ↦ C.append acc) r := by
  induction r with | zero => rfl | succ _ ih => exact congrArg (C.append ·) ih

@[simp, grind =] theorem iterPow_zero {u : V} (C : H.Walk u u) : iterPow C 0 = .nil := by rfl

@[simp, grind =] theorem iterPow_succ {u : V} (C : H.Walk u u) (r : ℕ) :
    iterPow C (r + 1) = C.append (iterPow C r) := by rfl

/-- First power $C^1 = C$ of a closed walk `C`. -/
@[grind =] theorem iterPow_one {u : V} (C : H.Walk u u) : iterPow C 1 = C := by simp

/-- Square $C^2 = C \cdot C$ of a closed walk `C`. -/
theorem iterPow_two {u : V} (C : H.Walk u u) : iterPow C 2 = C.append C := by simp

/-- Addition law $C^{r_1 + r_2} = C^{r_1} \cdot C^{r_2}$ for closed-walk powers. -/
theorem iterPow_add {u : V} (C : H.Walk u u) (r₁ r₂ : ℕ) :
    iterPow C (r₁ + r₂) = (iterPow C r₁).append (iterPow C r₂) := by
  induction r₁ with
  | zero => simp
  | succ _ ih => rw [Nat.succ_add, iterPow_succ, ih, iterPow_succ, SimpleGraph.Walk.append_assoc]

/-- Multiplication law $C^{r_1 r_2} = (C^{r_1})^{r_2}$ for closed-walk powers. -/
theorem iterPow_mul {u : V} (C : H.Walk u u) (r₁ r₂ : ℕ) :
    iterPow C (r₁ * r₂) = iterPow (iterPow C r₁) r₂ := by
  induction r₂ with
  | zero => simp
  | succ _ ih => rw [Nat.mul_succ, add_comm, iterPow_add, ih, iterPow_succ]

@[simp, grind =] theorem length_iterPow {u : V} (C : H.Walk u u) (r : ℕ) :
    (iterPow C r).length = r * C.length := by
  induction r with
  | zero => simp
  | succ _ ih => rw [iterPow_succ, SimpleGraph.Walk.length_append, ih, Nat.succ_mul, add_comm]

/-- Darts list of an `r`-fold power `iterPow C r`. -/
theorem darts_iterPow {u : V} (C : H.Walk u u) (r : ℕ) :
    (iterPow C r).darts = (List.replicate r C.darts).flatten := by
  induction r with
  | zero => simp
  | succ _ ih => rw [iterPow_succ, SimpleGraph.Walk.darts_append, ih, List.replicate_succ]; rfl

/-- Initial dart of `iterPow C r` agrees with that of `C` when `1 ≤ r` and `1 ≤ C.length`. -/
theorem head?_darts_iterPow {u : V} {C : H.Walk u u} {r : ℕ} (hr : 1 ≤ r) (hC : 1 ≤ C.length) :
    (iterPow C r).darts.head? = C.darts.head? := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [iterPow_succ, SimpleGraph.Walk.darts_append, List.head?_append_of_ne_nil]
  rintro hnil; have hlen := congrArg List.length hnil
  rw [SimpleGraph.Walk.length_darts, List.length_nil] at hlen; omega

/-- A nontrivial closed walk `C` *has a tail* if `C` is non-backtracking while `C²` backtracks. -/
def HasTail {u : V} (C : H.Walk u u) : Prop :=
  1 ≤ C.length ∧ C.IsReduced ∧ ¬ (iterPow C 2).IsReduced

lemma hasTail_def {u : V} (C : H.Walk u u) :
    HasTail C = (1 ≤ C.length ∧ C.IsReduced ∧ ¬ (iterPow C 2).IsReduced) := by rfl

@[grind =] theorem hasTail_iff {u : V} {C : H.Walk u u} :
    HasTail C ↔ 1 ≤ C.length ∧ C.IsReduced ∧ ¬ (iterPow C 2).IsReduced := by rfl

/-- A nontrivial closed walk `C` is a *tailless non-backtracking cycle* if `1 ≤ C.length`, `C` is
non-backtracking, and `C²` is non-backtracking. -/
def IsTaillessNBT {u : V} (C : H.Walk u u) : Prop :=
  1 ≤ C.length ∧ C.IsReduced ∧ (iterPow C 2).IsReduced

lemma isTaillessNBT_def {u : V} (C : H.Walk u u) :
    IsTaillessNBT C = (1 ≤ C.length ∧ C.IsReduced ∧ (iterPow C 2).IsReduced) := by rfl

@[grind =] theorem isTaillessNBT_iff {u : V} {C : H.Walk u u} :
    IsTaillessNBT C ↔ 1 ≤ C.length ∧ C.IsReduced ∧ (iterPow C 2).IsReduced := by rfl

@[simp] theorem not_isTaillessNBT_nil (u : V) : ¬ IsTaillessNBT (.nil : H.Walk u u) := by
  simp [isTaillessNBT_iff]

/-- Every tailless non-backtracking closed walk in a simple graph has length at least `3`. -/
theorem IsTaillessNBT.three_le_length {u : V} {C : H.Walk u u} (h : IsTaillessNBT C) :
    3 ≤ C.length :=
  h.2.1.three_le_length_of_ne_nil (by rintro rfl; exact Nat.not_succ_le_zero 0 h.1)

/-- Characterization of `IsTaillessNBT C` via non-reversal of its initial and final darts. -/
theorem isTaillessNBT_iff_head_getLast {u : V} (C : H.Walk u u) :
    IsTaillessNBT C ↔ 1 ≤ C.length ∧ C.IsReduced ∧
      ∀ d₁ d₂, C.darts.head? = some d₁ → C.darts.getLast? = some d₂ → d₂.symm ≠ d₁ := by
  rw [isTaillessNBT_iff, iterPow_two, isReduced_append_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hred ↦ ?_; simp only [hred, true_and]
  exact ⟨fun h d₁ d₂ hh hl ↦ h d₂ d₁ hl hh, fun h d₂ d₁ hl hh ↦ h d₁ d₂ hh hl⟩

/-- For `1 ≤ r`, `iterPow C r` is tailless non-backtracking if and only if `C` is. -/
theorem isTaillessNBT_iterPow_iff {u : V} {C : H.Walk u u} {r : ℕ} (hr : 1 ≤ r) :
    IsTaillessNBT (iterPow C r) ↔ IsTaillessNBT C := by
  refine ⟨fun hpow ↦ ?_, fun hC ↦ ?_⟩
  · have hlen : 1 ≤ C.length := by
      have hp := hpow.1; rw [length_iterPow] at hp
      exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp
    rcases eq_or_lt_of_le hr with rfl | _
    · simpa using hpow
    · obtain ⟨k, rfl⟩ : ∃ k, r = 2 + k := ⟨r - 2, by omega⟩
      have hsq : (iterPow C 2).IsReduced := by
        have hred := hpow.2.1; rw [iterPow_add] at hred; exact hred.of_append_left
      exact ⟨hlen, by have h2 := hsq; rw [iterPow_two] at h2; exact h2.of_append_left, hsq⟩
  · have hred_all : ∀ m : ℕ, 1 ≤ m → (iterPow C m).IsReduced := by
      intro m hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      induction k with
      | zero => simpa using hC.2.1
      | succ _ ih =>
        rw [Nat.succ_add, iterPow_succ, isReduced_append_iff]
        refine ⟨hC.2.1, ih (by omega), fun d₁ d₂ hl hh ↦ ?_⟩
        rw [head?_darts_iterPow (by omega) hC.1] at hh
        exact ((isTaillessNBT_iff_head_getLast C).mp hC).2.2 d₂ d₁ hh hl
    exact ⟨by have hm := Nat.mul_le_mul hr hC.1; simpa using hm,
      hred_all r hr, by rw [← iterPow_mul]; exact hred_all (r * 2) (by omega)⟩

/-- A nontrivial closed walk `C` is *primitive* if `1 ≤ C.length` and `C` is not an `r`-fold
repetition (`2 ≤ r`) of a shorter closed walk based at `u`. -/
def IsPrimitiveClosedWalk {u : V} (C : H.Walk u u) : Prop :=
  1 ≤ C.length ∧ ¬ ∃ (C' : H.Walk u u) (r : ℕ), 2 ≤ r ∧ C = iterPow C' r

lemma isPrimitiveClosedWalk_def {u : V} (C : H.Walk u u) :
    IsPrimitiveClosedWalk C =
      (1 ≤ C.length ∧ ¬ ∃ (C' : H.Walk u u) (r : ℕ), 2 ≤ r ∧ C = iterPow C' r) := by rfl

@[grind =] theorem isPrimitiveClosedWalk_iff {u : V} {C : H.Walk u u} :
    IsPrimitiveClosedWalk C ↔
      1 ≤ C.length ∧ ¬ ∃ (C' : H.Walk u u) (r : ℕ), 2 ≤ r ∧ C = iterPow C' r := by rfl

/-- Every nontrivial closed walk factors as a positive power of a primitive closed walk. -/
theorem exists_isPrimitiveClosedWalk_iterPow {u : V} {C : H.Walk u u} (hC : 1 ≤ C.length) :
    ∃ (C₀ : H.Walk u u) (r : ℕ), 1 ≤ r ∧ IsPrimitiveClosedWalk C₀ ∧ C = iterPow C₀ r := by
  suffices ∀ n : ℕ, ∀ W : H.Walk u u, W.length = n → 1 ≤ W.length →
      ∃ (C₀ : H.Walk u u) (r : ℕ), 1 ≤ r ∧ IsPrimitiveClosedWalk C₀ ∧ W = iterPow C₀ r from
    this C.length C rfl hC
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro W hlen hpos; by_cases hprim : IsPrimitiveClosedWalk W
  · exact ⟨W, 1, le_rfl, hprim, by simp⟩
  · rw [isPrimitiveClosedWalk_iff, not_and, not_not] at hprim
    obtain ⟨C', r, hr2, rfl⟩ := hprim hpos
    have hlen' : 1 ≤ C'.length := by
      rw [length_iterPow] at hpos; exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
    have hlt : C'.length < n := by
      rw [← hlen, length_iterPow]; have hm := Nat.mul_le_mul_right C'.length hr2; omega
    obtain ⟨C₀, r₀, hr₀, hC₀, rfl⟩ := ih C'.length hlt C' rfl hlen'
    exact ⟨C₀, r₀ * r, by nlinarith, hC₀, (iterPow_mul C₀ r₀ r).symm⟩

end NonBacktrackingAndCycles

/-! ### 2. Bundled Closed Walks, Cyclic Equivalence, and Exact Periodicity -/

section ClosedWalk

private lemma list_rotate_gcd {α : Type*} {l : List α} {a b : ℕ} (ha : l.rotate a = l)
    (hb : l.rotate b = l) : l.rotate (Nat.gcd a b) = l := by
  induction a, b using Nat.gcd.induction with
  | H0 n => simpa [Nat.gcd_zero_left] using hb
  | H1 m n hm ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ ha
    have hmod : l.rotate (n % m + m * (n / m)) = l := by rwa [Nat.mod_add_div]
    rw [← List.rotate_rotate] at hmod
    have hmul : ∀ q : ℕ, (l.rotate (n % m)).rotate (m * q) = l.rotate (n % m) := by
      intro q; induction q with
      | zero => simp
      | succ q ihq =>
        rw [Nat.mul_succ, ← List.rotate_rotate, ihq, List.rotate_rotate, add_comm,
          ← List.rotate_rotate, ha]
    rwa [hmul (n / m)] at hmod

private lemma list_eq_replicate_flatten_of_comm {α : Type*} (k : ℕ) :
    ∀ (l₁ l₂ : List α), l₂.length = k * l₁.length → l₁ ++ l₂ = l₂ ++ l₁ →
      l₂ = (List.replicate k l₁).flatten := by
  induction k with
  | zero =>
    intro _ l₂ hlen _
    simp at hlen; simp [hlen]
  | succ k ih =>
    intro l₁ l₂ hlen hcomm
    have hle : l₁.length ≤ l₂.length := by rw [hlen, Nat.succ_mul]; omega
    have hsplit : l₂ = l₂.take l₁.length ++ l₂.drop l₁.length := (List.take_append_drop _ _).symm
    have hm_len : (l₂.take l₁.length).length = l₁.length := List.length_take_of_le hle
    have hl₂'_len : (l₂.drop l₁.length).length = k * l₁.length := by
      have hap := congrArg List.length hsplit
      rw [List.length_append, hm_len, hlen, Nat.succ_mul] at hap; omega
    have hcomm₁ : l₁ ++ (l₂.take l₁.length ++ l₂.drop l₁.length) =
        l₂.take l₁.length ++ (l₂.drop l₁.length ++ l₁) :=
      calc l₁ ++ (l₂.take l₁.length ++ l₂.drop l₁.length)
          = l₁ ++ l₂ := by rw [List.take_append_drop]
        _ = l₂ ++ l₁ := hcomm
        _ = (l₂.take l₁.length ++ l₂.drop l₁.length) ++ l₁ := by rw [List.take_append_drop]
        _ = l₂.take l₁.length ++ (l₂.drop l₁.length ++ l₁) := List.append_assoc _ _ _
    obtain ⟨hm_eq, hcomm'⟩ := List.append_inj hcomm₁ hm_len.symm
    have htail : l₂.drop l₁.length = (List.replicate k l₁).flatten :=
      ih l₁ (l₂.drop l₁.length) hl₂'_len (by simpa [← hm_eq] using hcomm')
    rw [hsplit, ← hm_eq, htail, List.replicate_succ]
    rfl

private lemma list_replicate_flatten_rotate_one {α : Type*} (r : ℕ) (d : α) (ds : List α) :
    (List.replicate (r + 1) (d :: ds)).flatten.rotate 1 =
      (List.replicate (r + 1) (ds ++ [d])).flatten := by
  induction r with
  | zero => simp
  | succ k ih =>
    have heq : (List.replicate (k + 2) (d :: ds)).flatten.rotate 1 =
        (ds ++ [d]) ++ (List.replicate (k + 1) (d :: ds)).flatten.rotate 1 := by
      simp [List.replicate_succ, List.rotate_cons_succ, List.append_assoc]
    rw [heq, ih]; simp [List.replicate_succ]

variable {V : Type*} {H : SimpleGraph V}

private lemma walk_exists_append_of_length_eq_add {a b : ℕ} :
    ∀ {u v : V} (W : H.Walk u v), W.length = a + b →
      ∃ (x : V) (P : H.Walk u x) (Q : H.Walk x v),
        P.length = a ∧ Q.length = b ∧ W = P.append Q := by
  induction a with
  | zero =>
    intro u v W hlen
    exact ⟨u, .nil, W, rfl, by simpa using hlen, rfl⟩
  | succ a ih =>
    intro u v W hlen
    cases W with
    | nil => simp at hlen; omega
    | cons h W' =>
      have hlen' : W'.length = a + b := by simp at hlen; omega
      obtain ⟨x, P, Q, hP, hQ, rfl⟩ := ih W' hlen'
      exact ⟨x, .cons h P, Q, by simp [hP], hQ, rfl⟩

/-- Bundled closed walk in `H`, pairing `base : V` with `walk : H.Walk base base`. -/
@[ext]
structure ClosedWalk (H : SimpleGraph V) where
  /-- Initial and terminal vertex of the closed walk. -/
  base : V
  /-- Closed walk starting and ending at `base`. -/
  walk : H.Walk base base

namespace ClosedWalk

/-- Nonempty bundled closed walks are uniquely determined by their `darts` lists. -/
theorem ext_darts_of_ne_nil {C₁ C₂ : ClosedWalk H} (hne : C₁.walk.darts ≠ [])
    (h : C₁.walk.darts = C₂.walk.darts) : C₁ = C₂ := by
  rcases C₁ with ⟨u₁, _ | _⟩; · simp at hne
  rcases C₂ with ⟨u₂, _ | _⟩; · simp at h
  have hu : u₁ = u₂ := congrArg (fun d : H.Dart ↦ d.fst) (List.cons.inj h).1
  subst hu; exact congrArg (ClosedWalk.mk u₁) (SimpleGraph.Walk.darts_injective h)

/-- One-step cyclic shift moving the initial dart of a closed walk to its end. -/
@[expose] def rotateOne (C : ClosedWalk H) : ClosedWalk H :=
  match C with | ⟨u, .nil⟩ => ⟨u, .nil⟩ | ⟨_, .cons h p⟩ => ⟨_, p.concat h⟩

@[simp] theorem rotateOne_nil (u : V) : (⟨u, .nil⟩ : ClosedWalk H).rotateOne = ⟨u, .nil⟩ := rfl

@[simp] theorem rotateOne_cons {u v : V} (h : H.Adj u v) (p : H.Walk v u) :
    (⟨u, .cons h p⟩ : ClosedWalk H).rotateOne = ⟨v, p.concat h⟩ := rfl

/-- Cyclic shift of a bundled closed walk by `s` steps. -/
@[expose] def rotate (C : ClosedWalk H) (s : ℕ) : ClosedWalk H := (rotateOne (H := H))^[s] C

lemma rotate_def (C : ClosedWalk H) (s : ℕ) : C.rotate s = (rotateOne (H := H))^[s] C := rfl

@[simp, grind =] theorem rotate_zero (C : ClosedWalk H) : C.rotate 0 = C := rfl

/-- Step recurrence `C.rotate (s + 1) = (C.rotate s).rotateOne`. -/
theorem rotate_succ (C : ClosedWalk H) (s : ℕ) : C.rotate (s + 1) = (C.rotate s).rotateOne :=
  Function.iterate_succ_apply' _ s C

/-- Composition law `(C.rotate s₁).rotate s₂ = C.rotate (s₁ + s₂)`. -/
theorem rotate_add (C : ClosedWalk H) (s₁ s₂ : ℕ) :
    (C.rotate s₁).rotate s₂ = C.rotate (s₁ + s₂) := by
  rw [rotate_def, rotate_def, rotate_def, add_comm]
  exact (Function.iterate_add_apply (rotateOne (H := H)) s₂ s₁ C).symm

@[simp] theorem rotate_nil (u : V) (s : ℕ) :
    (⟨u, .nil⟩ : ClosedWalk H).rotate s = ⟨u, .nil⟩ := by
  induction s with | zero => rfl | succ _ ih => rw [rotate_succ, ih, rotateOne_nil]

@[simp, grind =] theorem length_rotate (C : ClosedWalk H) (s : ℕ) :
    (C.rotate s).walk.length = C.walk.length := by
  induction s with
  | zero => rfl
  | succ _ ih => rw [rotate_succ, ← ih]; rcases C.rotate _ with ⟨_, _ | _⟩ <;> simp

@[simp] theorem darts_rotate (C : ClosedWalk H) (s : ℕ) :
    (C.rotate s).walk.darts = C.walk.darts.rotate s := by
  induction s with
  | zero => simp
  | succ _ ih =>
    rw [rotate_succ, ← List.rotate_rotate, ← ih]
    rcases C.rotate _ with ⟨_, _ | _⟩ <;> simp [List.rotate_cons_succ]

@[simp] theorem rotate_length (C : ClosedWalk H) : C.rotate C.walk.length = C := by
  rcases C with ⟨_, _ | _⟩; · rfl
  exact ext_darts_of_ne_nil (by rw [darts_rotate]; simp)
    (by rw [darts_rotate, ← SimpleGraph.Walk.length_darts, List.rotate_length])

/-- Periodicity of `C.rotate s` modulo `C.walk.length`. -/
theorem rotate_mod_length (C : ClosedWalk H) (s : ℕ) :
    C.rotate (s % C.walk.length) = C.rotate s := by
  rcases C with ⟨u, _ | ⟨hadj, p⟩⟩; · simp
  set D₀ : ClosedWalk H := ⟨u, .cons hadj p⟩
  conv_rhs => rw [← Nat.mod_add_div s D₀.walk.length]
  rw [← rotate_add]; set D := D₀.rotate (s % D₀.walk.length)
  suffices ∀ q : ℕ, D.rotate (D₀.walk.length * q) = D from (this (s / D₀.walk.length)).symm
  intro q; induction q with
  | zero => simp
  | succ _ ih =>
    have hD : D.rotate D₀.walk.length = D := by simpa [D, length_rotate] using rotate_length D
    rw [Nat.mul_succ, ← rotate_add, ih, hD]

/-- Rotating a concatenated closed walk `P.append Q` by `P.length` yields `Q.append P`. -/
theorem rotate_append_length {u x : V} (P : H.Walk u x) (Q : H.Walk x u) :
    (⟨u, P.append Q⟩ : ClosedWalk H).rotate P.length = ⟨x, Q.append P⟩ := by
  induction P with
  | nil => simp
  | @cons u w _ h P' ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.add_comm, ← rotate_add, rotate_succ, rotate_zero,
      SimpleGraph.Walk.cons_append, rotateOne_cons, ← SimpleGraph.Walk.append_concat, ih,
      SimpleGraph.Walk.concat_append]

/-- Rotating a positive `r`-fold repetition `iterPow C₀ r` (`1 ≤ r`) commutes with `iterPow`. -/
theorem rotate_iterPow {u : V} (C₀ : H.Walk u u) {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    (⟨u, iterPow C₀ r⟩ : ClosedWalk H).rotate s =
      ⟨((⟨u, C₀⟩ : ClosedWalk H).rotate s).base,
        iterPow ((⟨u, C₀⟩ : ClosedWalk H).rotate s).walk r⟩ := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rcases C₀ with _ | ⟨h, p⟩
  · have hemp : ∀ m, iterPow (.nil : H.Walk u u) m = .nil := fun m ↦ by
      induction m with | zero => simp | succ _ ih => simp [ih]
    rw [hemp, rotate_nil]; simp [hemp]
  · set C : ClosedWalk H := ⟨u, .cons h p⟩
    refine ext_darts_of_ne_nil (by rw [darts_rotate]; simp [iterPow_succ]) ?_
    rw [darts_rotate, darts_iterPow, darts_iterPow, darts_rotate]
    change (List.replicate (r' + 1) C.walk.darts).flatten.rotate s =
      (List.replicate (r' + 1) (C.walk.darts.rotate s)).flatten
    induction s with
    | zero => simp
    | succ s ih =>
      rw [← List.rotate_rotate, ih, ← List.rotate_rotate]
      obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil (by simp [C] : C.walk.darts.rotate s ≠ [])
      rw [hd, List.rotate_cons_succ, List.rotate_zero]
      exact list_replicate_flatten_rotate_one r' d ds

/-- If `C.rotate d = C` for a positive divisor `d ∣ C.walk.length` (`1 ≤ C.walk.length`), then
`C.walk` is the `(C.walk.length / d)`-fold power of its length-`d` prefix. -/
theorem exists_iterPow_of_rotate_eq {C : ClosedWalk H} (hC_pos : 1 ≤ C.walk.length) {d : ℕ}
    (hd_pos : 0 < d) (hd_dvd : d ∣ C.walk.length) (hrot : C.rotate d = C) :
    ∃ C' : H.Walk C.base C.base, C'.length = d ∧ C.walk = iterPow C' (C.walk.length / d) := by
  rcases C with ⟨u, W⟩
  dsimp only at hC_pos hd_dvd hrot ⊢
  set r := W.length / d
  have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hC_pos hd_dvd) hd_pos
  obtain ⟨k, hr_eq⟩ := Nat.exists_eq_add_of_le' hr_pos
  have hW_len : W.length = d + k * d := by
    have hm := Nat.div_mul_cancel hd_dvd
    change r * d = W.length at hm
    rw [hr_eq, Nat.succ_mul, add_comm] at hm; exact hm.symm
  obtain ⟨x, P, Q, hP_len, hQ_len, rfl⟩ := walk_exists_append_of_length_eq_add W hW_len
  have hrot' : (⟨x, Q.append P⟩ : ClosedWalk H) = ⟨u, P.append Q⟩ := by
    rw [← hP_len] at hrot
    exact (rotate_append_length P Q).symm.trans hrot
  have hxu : x = u := congrArg ClosedWalk.base hrot'
  subst hxu
  have hQP : Q.append P = P.append Q := by simpa using hrot'
  have hdarts_comm : P.darts ++ Q.darts = Q.darts ++ P.darts := by
    simpa [SimpleGraph.Walk.darts_append] using (congrArg SimpleGraph.Walk.darts hQP).symm
  have hQ_darts : Q.darts = (List.replicate k P.darts).flatten :=
    list_eq_replicate_flatten_of_comm k P.darts Q.darts
      (by simp [hQ_len, hP_len]) hdarts_comm
  refine ⟨P, hP_len, SimpleGraph.Walk.darts_injective ?_⟩
  rw [hr_eq, SimpleGraph.Walk.darts_append, hQ_darts, darts_iterPow, List.replicate_succ]
  rfl

/-- GCD period closure for bundled closed walks: `C.rotate a = C` and `C.rotate b = C` imply
`C.rotate (Nat.gcd a b) = C`. -/
theorem rotate_gcd_of_eq {C : ClosedWalk H} {a b : ℕ} (ha : C.rotate a = C)
    (hb : C.rotate b = C) : C.rotate (Nat.gcd a b) = C := by
  rcases C with ⟨u, _ | ⟨h, p⟩⟩; · simp
  refine ext_darts_of_ne_nil (by rw [darts_rotate]; simp) ?_
  rw [darts_rotate]
  exact list_rotate_gcd (by simpa [darts_rotate] using congrArg (fun D ↦ D.walk.darts) ha)
    (by simpa [darts_rotate] using congrArg (fun D ↦ D.walk.darts) hb)

/-- Period characterization of `IsPrimitiveClosedWalk`: a closed walk `C` is primitive if and only
if `1 ≤ C.walk.length` and `C` has no nontrivial cyclic symmetry `0 < s < C.walk.length`. -/
theorem isPrimitiveClosedWalk_iff_forall_rotate_ne (C : ClosedWalk H) :
    IsPrimitiveClosedWalk C.walk ↔
      1 ≤ C.walk.length ∧ ∀ s : ℕ, 0 < s → s < C.walk.length → C.rotate s ≠ C := by
  rw [isPrimitiveClosedWalk_iff]
  refine and_congr_right fun hlen ↦
    ⟨fun hno s hs_pos hs_lt hrot ↦ hno ?_, fun hall ⟨C', r, hr2, hC⟩ ↦ ?_⟩
  · set g := Nat.gcd s C.walk.length
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hs_pos
    have hg_le : g ≤ s := Nat.le_of_dvd hs_pos (Nat.gcd_dvd_left _ _)
    have hg_dvd : g ∣ C.walk.length := Nat.gcd_dvd_right _ _
    have hrot_g : C.rotate g = C := rotate_gcd_of_eq hrot (rotate_length C)
    obtain ⟨C', hC'_len, hpow⟩ := exists_iterPow_of_rotate_eq hlen hg_pos hg_dvd hrot_g
    refine ⟨C', C.walk.length / g, ?_, hpow⟩
    have hm := Nat.div_mul_cancel hg_dvd
    by_contra hlt2
    have hdiv1 : C.walk.length / g ≤ 1 := by omega
    have hle_g : C.walk.length ≤ g := by nlinarith
    omega
  · have hC'_pos : 0 < C'.length := by
      rw [hC, length_iterPow] at hlen; exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlen
    have hC'_lt : C'.length < C.walk.length := by
      rw [hC, length_iterPow]; have hm := Nat.mul_le_mul_right C'.length hr2; omega
    refine hall C'.length hC'_pos hC'_lt ?_
    rcases C with ⟨u, W⟩; dsimp only at hC
    rw [hC, rotate_iterPow C' (by omega), rotate_length]

/-- Invariance of `IsPrimitiveClosedWalk` under cyclic shifts. -/
@[simp] theorem isPrimitiveClosedWalk_rotate_iff (C : ClosedWalk H) (s : ℕ) :
    IsPrimitiveClosedWalk (C.rotate s).walk ↔ IsPrimitiveClosedWalk C.walk := by
  have hfwd : ∀ (D : ClosedWalk H) (k : ℕ), IsPrimitiveClosedWalk D.walk →
      IsPrimitiveClosedWalk (D.rotate k).walk := fun D k hD ↦ by
    rw [isPrimitiveClosedWalk_iff_forall_rotate_ne] at hD ⊢
    refine ⟨by simpa using hD.1, fun t ht_pos ht_lt hrot ↦ hD.2 t ht_pos (by simpa using ht_lt) ?_⟩
    have hmod := Nat.mod_lt k hD.1
    have hcomm : (D.rotate t).rotate (k % D.walk.length) = D.rotate (k % D.walk.length) := by
      rw [← length_rotate D t, rotate_mod_length (D.rotate t) k, length_rotate D t,
        rotate_mod_length D k, rotate_add, add_comm, ← rotate_add, hrot]
    have hstep1 : D.rotate t =
        ((D.rotate t).rotate (k % D.walk.length)).rotate (D.walk.length - k % D.walk.length) := by
      rw [rotate_add, Nat.add_sub_of_le hmod.le, ← length_rotate D t, rotate_length]
    have hstep2 :
        (D.rotate (k % D.walk.length)).rotate (D.walk.length - k % D.walk.length) = D := by
      rw [rotate_add, Nat.add_sub_of_le hmod.le, rotate_length]
    exact hstep1.trans ((congrArg (fun X : ClosedWalk H ↦
      X.rotate (D.walk.length - k % D.walk.length)) hcomm).trans hstep2)
  refine ⟨fun hs ↦ ?_, hfwd C s⟩
  have hpos : 0 < C.walk.length := by have hl := hs.1; rw [length_rotate] at hl; omega
  have hlt := Nat.mod_lt s hpos
  have hrem := hfwd (C.rotate (s % C.walk.length)) (C.walk.length - s % C.walk.length)
    (by rw [rotate_mod_length]; exact hs)
  rwa [rotate_add, Nat.add_sub_of_le hlt.le, rotate_length] at hrem

/-- Injectivity of `s ↦ C.rotate s` on `{s | s < C.walk.length}` for primitive `C`. -/
theorem rotate_injOn_of_isPrimitive {C : ClosedWalk H} (hC : IsPrimitiveClosedWalk C.walk) :
    Set.InjOn C.rotate {s : ℕ | s < C.walk.length} := by
  intro s₁ hs₁ s₂ hs₂ heq
  dsimp at hs₁ hs₂
  by_contra hne
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · exact this hs₂ hs₁ heq.symm (Ne.symm hne) (by omega)
  have hrot_s₁ : ((C.rotate s₁).rotate (s₂ - s₁)) = C.rotate s₁ := by
    rw [rotate_add, Nat.add_sub_of_le hlt.le, heq]
  have hprim₁ : IsPrimitiveClosedWalk (C.rotate s₁).walk :=
    (isPrimitiveClosedWalk_rotate_iff C s₁).mpr hC
  exact ((isPrimitiveClosedWalk_iff_forall_rotate_ne (C.rotate s₁)).mp hprim₁).2
    (s₂ - s₁) (by omega) (by rw [length_rotate]; omega) hrot_s₁

private lemma isTaillessNBT_rotateOne (C : ClosedWalk H) (hC : IsTaillessNBT C.walk) :
    IsTaillessNBT C.rotateOne.walk := by
  rcases C with ⟨u, _ | ⟨h₁, p⟩⟩; · exact (not_isTaillessNBT_nil u hC).elim
  have h3 : (iterPow (SimpleGraph.Walk.cons h₁ p) 3).IsReduced :=
    ((isTaillessNBT_iterPow_iff (r := 3) (by omega)).mpr hC).2.1
  have heq : iterPow (SimpleGraph.Walk.cons h₁ p) 3 =
      .cons h₁ ((iterPow (p.concat h₁) 2).append p) := by
    simp only [iterPow_succ, iterPow_zero, SimpleGraph.Walk.append_nil,
      SimpleGraph.Walk.cons_append]
    rw [← SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.concat_append,
      SimpleGraph.Walk.concat_append]
  rw [heq] at h3
  have hsq : (iterPow (p.concat h₁) 2).IsReduced :=
    ((isReduced_cons_iff h₁ _).mp h3).1.of_append_left
  refine ⟨?_, by have h2 := hsq; rw [iterPow_two] at h2; exact h2.of_append_left, hsq⟩
  rw [rotateOne_cons, SimpleGraph.Walk.length_concat]; omega

@[simp] theorem isTaillessNBT_rotate_iff (C : ClosedWalk H) (s : ℕ) :
    IsTaillessNBT (C.rotate s).walk ↔ IsTaillessNBT C.walk := by
  have hfwd : ∀ (D : ClosedWalk H) (k : ℕ), IsTaillessNBT D.walk →
      IsTaillessNBT (D.rotate k).walk := by
    intro D k hD; induction k with
    | zero => exact hD
    | succ _ ih => rw [rotate_succ]; exact isTaillessNBT_rotateOne _ ih
  refine ⟨fun hs ↦ ?_, hfwd C s⟩
  have hpos : 0 < C.walk.length := by have hl := hs.1; rw [length_rotate] at hl; omega
  have hlt := Nat.mod_lt s hpos
  have hrem := hfwd (C.rotate (s % C.walk.length)) (C.walk.length - s % C.walk.length)
    (by rw [rotate_mod_length]; exact hs)
  rwa [rotate_add, Nat.add_sub_of_le hlt.le, rotate_length] at hrem

/-- Cyclic shift equivalence of bundled closed walks (`[C]`). -/
def IsCyclicEquiv (C₁ C₂ : ClosedWalk H) : Prop := ∃ s : ℕ, C₂ = C₁.rotate s

lemma isCyclicEquiv_def (C₁ C₂ : ClosedWalk H) :
    C₁.IsCyclicEquiv C₂ = ∃ s : ℕ, C₂ = C₁.rotate s := by rfl

@[grind =] theorem isCyclicEquiv_iff {C₁ C₂ : ClosedWalk H} :
    C₁.IsCyclicEquiv C₂ ↔ ∃ s : ℕ, C₂ = C₁.rotate s := by rfl

/-- Reflexivity of `IsCyclicEquiv`. -/
@[refl] theorem IsCyclicEquiv.refl (C : ClosedWalk H) : C.IsCyclicEquiv C := ⟨0, rfl⟩

/-- Transitivity of `IsCyclicEquiv`. -/
theorem IsCyclicEquiv.trans {C₁ C₂ C₃ : ClosedWalk H} (h₁₂ : C₁.IsCyclicEquiv C₂)
    (h₂₃ : C₂.IsCyclicEquiv C₃) : C₁.IsCyclicEquiv C₃ := by
  obtain ⟨s₁, rfl⟩ := h₁₂; obtain ⟨s₂, rfl⟩ := h₂₃; exact ⟨s₁ + s₂, rotate_add C₁ s₁ s₂⟩

/-- Symmetry of `IsCyclicEquiv`. -/
@[symm] theorem IsCyclicEquiv.symm {C₁ C₂ : ClosedWalk H} (h : C₁.IsCyclicEquiv C₂) :
    C₂.IsCyclicEquiv C₁ := by
  obtain ⟨s, rfl⟩ := h; rcases C₁ with ⟨u, _ | ⟨hadj, p⟩⟩
  · exact ⟨0, by simp⟩
  · set C : ClosedWalk H := ⟨u, .cons hadj p⟩
    have hlt : s % C.walk.length < C.walk.length := Nat.mod_lt s (by simp [C])
    exact ⟨C.walk.length - s % C.walk.length, by
      rw [← rotate_mod_length C s, rotate_add, Nat.add_sub_of_le hlt.le, rotate_length]⟩

/-- `IsCyclicEquiv` is an equivalence relation on `ClosedWalk H`. -/
theorem equivalence_isCyclicEquiv : Equivalence (IsCyclicEquiv (H := H)) :=
  ⟨IsCyclicEquiv.refl, IsCyclicEquiv.symm, IsCyclicEquiv.trans⟩

/-- Setoid of bundled closed walks modulo cyclic shift (`[C]`). -/
instance instSetoidClosedWalk (H : SimpleGraph V) : Setoid (ClosedWalk H) :=
  ⟨IsCyclicEquiv, equivalence_isCyclicEquiv⟩

/-- Explicit equivalence `Fin C.walk.length ≃ {C' : ClosedWalk H // C.IsCyclicEquiv C'}` for any
primitive closed walk `C`. -/
noncomputable def cyclicEquivOfPrimitive {C : ClosedWalk H} (hC : IsPrimitiveClosedWalk C.walk) :
    Fin C.walk.length ≃ {C' : ClosedWalk H // C.IsCyclicEquiv C'} :=
  Equiv.ofBijective (fun s ↦ ⟨C.rotate s.1, ⟨s.1, rfl⟩⟩)
    ⟨fun s₁ s₂ h ↦ Fin.ext <| rotate_injOn_of_isPrimitive hC s₁.isLt s₂.isLt (Subtype.mk.inj h),
      fun ⟨_, s, hC'⟩ ↦ ⟨⟨s % C.walk.length, Nat.mod_lt s hC.1⟩,
        Subtype.ext ((rotate_mod_length C s).trans hC'.symm)⟩⟩

/-- Exact cardinality `#[C] = |C|` of the cyclic equivalence class of a primitive closed walk. -/
theorem ncard_isCyclicEquiv_eq_length {C : ClosedWalk H} (hC : IsPrimitiveClosedWalk C.walk) :
    {C' : ClosedWalk H | C.IsCyclicEquiv C'}.ncard = C.walk.length := by
  rw [← Nat.card_coe_set_eq]
  have heq : ({C' : ClosedWalk H | C.IsCyclicEquiv C'} : Type _) ≃ Fin C.walk.length :=
    (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl).trans (cyclicEquivOfPrimitive hC).symm
  rw [Nat.card_congr heq, Nat.card_fin]

end ClosedWalk

/-- Unique primitive-root factorization: every nontrivial closed walk `C` (`1 ≤ C.length`) can be
written uniquely as `iterPow C₀ r` with `1 ≤ r` and `IsPrimitiveClosedWalk C₀`. -/
theorem existsUnique_isPrimitiveClosedWalk_iterPow {u : V} {C : H.Walk u u} (hC : 1 ≤ C.length) :
    ∃! p : H.Walk u u × ℕ, 1 ≤ p.2 ∧ IsPrimitiveClosedWalk p.1 ∧ C = iterPow p.1 p.2 := by
  obtain ⟨C₀, r₀, hr₀, hprim₀, hC₀⟩ := exists_isPrimitiveClosedWalk_iterPow hC
  refine ⟨(C₀, r₀), ⟨hr₀, hprim₀, hC₀⟩, ?_⟩
  rintro ⟨C₁, r₁⟩ ⟨hr₁, hprim₁, hC₁⟩
  dsimp only at hr₁ hprim₁ hC₁
  set D : ClosedWalk H := ⟨u, C⟩
  have hrot₀ : D.rotate C₀.length = D := by
    change (⟨u, C⟩ : ClosedWalk H).rotate C₀.length = ⟨u, C⟩
    rw [hC₀, ClosedWalk.rotate_iterPow C₀ hr₀, ClosedWalk.rotate_length]
  have hrot₁ : D.rotate C₁.length = D := by
    change (⟨u, C⟩ : ClosedWalk H).rotate C₁.length = ⟨u, C⟩
    rw [hC₁, ClosedWalk.rotate_iterPow C₁ hr₁, ClosedWalk.rotate_length]
  set g := Nat.gcd C₀.length C₁.length
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hprim₀.1
  have hg_dvd : g ∣ D.walk.length := by
    change g ∣ C.length; rw [hC₀, length_iterPow]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) r₀
  obtain ⟨W, hW_len, hD_pow⟩ :=
    ClosedWalk.exists_iterPow_of_rotate_eq hC hg_pos hg_dvd
      (ClosedWalk.rotate_gcd_of_eq hrot₀ hrot₁)
  dsimp [D] at W hD_pow
  have hprefix_pow : ∀ (P : H.Walk u u) (m : ℕ), 1 ≤ m → IsPrimitiveClosedWalk P →
      g ∣ P.length → C = iterPow P m → P = W := fun P m hm hprimP hdvdP hCP ↦ by
    obtain ⟨q, hPq⟩ := hdvdP
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hPq; have hp := hprimP.1; omega
    have hdiv_eq : C.length / g = q * m := by
      rw [hCP, length_iterPow, hPq, mul_left_comm, Nat.mul_div_cancel_left _ hg_pos, mul_comm]
    have hdarts_eq : (iterPow P m).darts = (iterPow (iterPow W q) m).darts := by
      rw [← hCP, hD_pow, hdiv_eq, ← iterPow_mul]
    have hP_darts : P.darts = (iterPow W q).darts := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
      simp only [iterPow_succ, SimpleGraph.Walk.darts_append] at hdarts_eq
      exact (List.append_inj hdarts_eq (by
        simp [SimpleGraph.Walk.length_darts, length_iterPow, hW_len, hPq, mul_comm])).1
    have hPW : P = iterPow W q := SimpleGraph.Walk.darts_injective hP_darts
    rcases eq_or_lt_of_le hq_pos with hq1 | hq2
    · rw [← hq1, iterPow_one] at hPW; exact hPW
    · exact (hprimP.2 ⟨W, q, hq2, hPW⟩).elim
  have hC₀W : C₀ = W := hprefix_pow C₀ r₀ hr₀ hprim₀ (Nat.gcd_dvd_left _ _) hC₀
  have hC₁W : C₁ = W := hprefix_pow C₁ r₁ hr₁ hprim₁ (Nat.gcd_dvd_right _ _) hC₁
  have hCW : C₁ = C₀ := hC₁W.trans hC₀W.symm
  subst hCW
  have hlen_eq : r₁ * C₁.length = r₀ * C₁.length := by
    have hl := hC₁.symm.trans hC₀
    simpa [length_iterPow] using congrArg SimpleGraph.Walk.length hl
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hprim₁.1 hlen_eq)

end ClosedWalk

/-! ### 3. Step, Dart, and Modular Walk Rotations -/

section Rotations
variable {V : Type*}

/-- Single-step integer rotation $r(u, v) \in \{-1, 0, 1\}$. -/
noncomputable def stepRotation (G : Digraph V) (u v : V) : ℤ := by
  classical exact if StrictOutAdj G u v then 1 else if StrictInAdj G u v then -1 else 0

lemma stepRotation_def (G : Digraph V) [DecidableRel G.Adj] (u v : V) :
    stepRotation G u v =
      if StrictOutAdj G u v then 1 else if StrictInAdj G u v then -1 else 0 := by
  unfold stepRotation; convert rfl

@[simp, grind =] theorem stepRotation_of_strictOutAdj {G : Digraph V} {u v : V}
    (h : StrictOutAdj G u v) : stepRotation G u v = 1 := by
  classical simp [stepRotation, h]

@[simp, grind =] theorem stepRotation_of_strictInAdj {G : Digraph V} {u v : V}
    (h : StrictInAdj G u v) : stepRotation G u v = -1 := by
  classical simp [stepRotation, h.not_strictOutAdj, h]

@[simp, grind =] theorem stepRotation_of_biAdj {G : Digraph V} {u v : V} (h : BiAdj G u v) :
    stepRotation G u v = 0 := by
  classical simp [stepRotation, h.not_strictOutAdj, h.not_strictInAdj]

@[simp] theorem stepRotation_self (G : Digraph V) (u : V) : stepRotation G u u = 0 := by
  classical simp [stepRotation]

/-- Antisymmetry $r(v, u) = -r(u, v)$ of single-step integer rotation. -/
theorem stepRotation_swap (G : Digraph V) (u v : V) :
    stepRotation G v u = -stepRotation G u v := by
  classical
  by_cases huv : G.Adj u v <;> by_cases hvu : G.Adj v u <;>
    simp [stepRotation_def, strictOutAdj_iff, strictInAdj_iff, huv, hvu]

section WalkRotations
variable (G : Digraph V)

/-- Integer rotation $r(e) = r(i_e, t_e)$ of a dart `e` of `G.toSimpleGraphInclusive`. -/
noncomputable def dartRotation (e : G.toSimpleGraphInclusive.Dart) : ℤ :=
  stepRotation G e.fst e.snd

lemma dartRotation_def (e : G.toSimpleGraphInclusive.Dart) :
    dartRotation G e = stepRotation G e.fst e.snd := by rfl

@[simp, grind =] theorem dartRotation_symm (e : G.toSimpleGraphInclusive.Dart) :
    dartRotation G e.symm = -dartRotation G e := stepRotation_swap G e.fst e.snd

/-- Unreduced integer walk rotation $\sum_{l=1}^{k-1} r(v_l, v_{l+1}) \in \mathbb{Z}$. -/
@[expose] noncomputable def walkIntRotation {u v : V} : G.toSimpleGraphInclusive.Walk u v → ℤ
  | .nil => 0
  | .cons (v := w) _ p => stepRotation G u w + walkIntRotation p

lemma walkIntRotation_def {u v : V} (W : G.toSimpleGraphInclusive.Walk u v) :
    walkIntRotation G W = (W.darts.map (dartRotation G)).sum := by
  induction W with | nil => rfl | cons _ _ ih => simp [walkIntRotation, dartRotation_def, ih]

@[simp, grind =] theorem walkIntRotation_nil (u : V) :
    walkIntRotation G (.nil : G.toSimpleGraphInclusive.Walk u u) = 0 := by rfl

@[simp, grind =] theorem walkIntRotation_cons {u w v : V} (h : G.toSimpleGraphInclusive.Adj u w)
    (p : G.toSimpleGraphInclusive.Walk w v) :
    walkIntRotation G (.cons h p) = stepRotation G u w + walkIntRotation G p := by rfl

@[simp, grind =] theorem walkIntRotation_append {u v w : V}
    (W₁ : G.toSimpleGraphInclusive.Walk u v) (W₂ : G.toSimpleGraphInclusive.Walk v w) :
    walkIntRotation G (W₁.append W₂) = walkIntRotation G W₁ + walkIntRotation G W₂ := by
  induction W₁ with | nil => simp | cons _ _ ih => simp [ih, add_assoc]

@[simp, grind =] theorem walkIntRotation_concat {u v w : V}
    (W : G.toSimpleGraphInclusive.Walk u v) (h : G.toSimpleGraphInclusive.Adj v w) :
    walkIntRotation G (W.concat h) = walkIntRotation G W + stepRotation G v w := by
  simp [SimpleGraph.Walk.concat_eq_append]

@[simp, grind =] theorem walkIntRotation_reverse {u v : V}
    (W : G.toSimpleGraphInclusive.Walk u v) :
    walkIntRotation G W.reverse = -walkIntRotation G W := by
  induction W with
  | nil => simp
  | cons _ _ ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkIntRotation_append, ih, walkIntRotation_cons,
      walkIntRotation_cons, walkIntRotation_nil, stepRotation_swap G]; ring

@[simp, grind =] theorem walkIntRotation_iterPow {u : V} (C : G.toSimpleGraphInclusive.Walk u u)
    (r : ℕ) : walkIntRotation G (iterPow C r) = r * walkIntRotation G C := by
  induction r with
  | zero => simp
  | succ _ ih => rw [iterPow_succ, walkIntRotation_append, ih]; push_cast; ring

@[simp, grind =] theorem walkIntRotation_rotate (C : ClosedWalk G.toSimpleGraphInclusive)
    (s : ℕ) : walkIntRotation G (C.rotate s).walk = walkIntRotation G C.walk := by
  induction s with
  | zero => simp
  | succ _ ih =>
    rw [ClosedWalk.rotate_succ, ← ih]
    rcases C.rotate _ with ⟨_, _ | _⟩
    · simp
    · rw [ClosedWalk.rotateOne_cons, walkIntRotation_concat, walkIntRotation_cons, add_comm]

/-- Modular rotation $r(W) \in \mathbb{Z} / R\mathbb{Z}$ (`ZMod R`) of a mixed walk `W`. -/
noncomputable def walkRotation (R : ℕ) {u v : V} (W : G.toSimpleGraphInclusive.Walk u v) :
    ZMod R := (walkIntRotation G W : ZMod R)

lemma walkRotation_def (R : ℕ) {u v : V} (W : G.toSimpleGraphInclusive.Walk u v) :
    walkRotation G R W = (walkIntRotation G W : ZMod R) := by rfl

@[simp, grind =] theorem walkRotation_nil (R : ℕ) (u : V) :
    walkRotation G R (.nil : G.toSimpleGraphInclusive.Walk u u) = 0 := by
  simp [walkRotation_def]

@[simp, grind =] theorem walkRotation_cons (R : ℕ) {u w v : V}
    (h : G.toSimpleGraphInclusive.Adj u w) (p : G.toSimpleGraphInclusive.Walk w v) :
    walkRotation G R (.cons h p) = (stepRotation G u w : ZMod R) + walkRotation G R p := by
  simp [walkRotation_def]

@[simp, grind =] theorem walkRotation_append (R : ℕ) {u v w : V}
    (W₁ : G.toSimpleGraphInclusive.Walk u v) (W₂ : G.toSimpleGraphInclusive.Walk v w) :
    walkRotation G R (W₁.append W₂) = walkRotation G R W₁ + walkRotation G R W₂ := by
  simp [walkRotation_def]

@[simp, grind =] theorem walkRotation_concat (R : ℕ) {u v w : V}
    (W : G.toSimpleGraphInclusive.Walk u v) (h : G.toSimpleGraphInclusive.Adj v w) :
    walkRotation G R (W.concat h) = walkRotation G R W + (stepRotation G v w : ZMod R) := by
  simp [walkRotation_def]

@[simp, grind =] theorem walkRotation_reverse (R : ℕ) {u v : V}
    (W : G.toSimpleGraphInclusive.Walk u v) :
    walkRotation G R W.reverse = -walkRotation G R W := by simp [walkRotation_def]

@[simp, grind =] theorem walkRotation_iterPow (R : ℕ) {u : V}
    (C : G.toSimpleGraphInclusive.Walk u u) (r : ℕ) :
    walkRotation G R (iterPow C r) = r * walkRotation G R C := by simp [walkRotation_def]

@[simp, grind =] theorem walkRotation_rotate (R : ℕ) (C : ClosedWalk G.toSimpleGraphInclusive)
    (s : ℕ) : walkRotation G R (C.rotate s).walk = walkRotation G R C.walk := by
  simp [walkRotation_def]

/-- Cyclic-shift invariance of modular walk rotation `r(C₁) = r(C₂)` for `C₁ ≈ C₂`. -/
theorem walkRotation_eq_of_isCyclicEquiv (R : ℕ) {C₁ C₂ : ClosedWalk G.toSimpleGraphInclusive}
    (h : C₁.IsCyclicEquiv C₂) : walkRotation G R C₁.walk = walkRotation G R C₂.walk := by
  obtain ⟨s, rfl⟩ := h; exact (walkRotation_rotate G R C₁ s).symm

end WalkRotations
end Rotations

end Papers.arxiv_2507_12503
