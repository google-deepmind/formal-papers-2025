module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TOM HUTCHCROFT, NICOLAS MONOD, OMER TAMUZ,
   "A fixed-point theorem for face maps, or deletion-tolerant random finite sets",
   arXiv:2505.21484v2 (arXiv:2505.21484), https://arxiv.org/abs/2505.21484, DOI:
   https://doi.org/10.1017/s0305004126101868. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Monoid.Rewriting.KnuthBendix
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Chain
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.List.Pairwise

/-!
# The Facial Monoid, Flat Normal Forms, and Truncated Submonoids

Formalization of Section 4 (`\label{sec:facial}`, lines 386--471) and Remark 5.2
(`\label{rem:Sop}`, line 505) of Tom Hutchcroft, Nicolas Monod, and Omer Tamuz, *A fixed-point
theorem for face maps, or deletion-tolerant random finite sets*, `arXiv:2505.21484v2`
(`arXiv:2505.21484`; compiled source `sums.tex`). We construct
`FacialMonoid`, prove convergence of `s_j s_i → s_i s_{j+1}` via Newman's Lemma, identify
`FacialMonoid` with `Finset ℕ+` via flat normal forms with explicit left/right action formulas,
deduce right cancellability, and prove via descending normal forms that the truncated presentation
on `n` generators maps isomorphically onto `S_n ≤ S`, all under standard Lean axioms.

## Main declarations

- Presentation & powers: `facialRel`, `FacialMonoid`, `facialGen`, `facialLift`,
  `facialGen_one_pow_mul`, `facialGen_one_pow_succ`, `smul_op_eq_of_facialGen_one`.
- Normal forms & `Finset ℕ+` model: `IsFlatNormalForm`, `isConvergentSystem_facialRel`,
  `existsUnique_flatNormalForm`, `facialFlatNormalEquiv`, `facialLeftHole`,
  `facialFlatNormalEquiv_facialGen_mul`, `facialFlatNormalEquiv_mul_facialGen`.
- Right cancellation & truncation: `instIsRightCancelMulFacialMonoid`, `FacialTruncMonoid`,
  `facialSubmonoid`, `facialTruncToSubmonoid_injective`, `facialTruncMulEquivSubmonoid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21484

open Finset Function

/-! ## Facial Monoid Presentation and Generator Identities -/
/-- Oriented defining relation `s_j s_i → s_i s_{j+1}` (`1 ≤ i ≤ j`) on `FreeMonoid ℕ+`. -/
def facialRel (l r : FreeMonoid ℕ+) : Prop :=
  ∃ i j : ℕ+, i ≤ j ∧ l = FreeMonoid.of j * FreeMonoid.of i ∧
    r = FreeMonoid.of i * FreeMonoid.of (j + 1)
/-- Unapplied definitional equation for `facialRel`. -/
theorem facialRel_def (l r : FreeMonoid ℕ+) :
    facialRel l r = (∃ i j : ℕ+, i ≤ j ∧ l = FreeMonoid.of j * FreeMonoid.of i ∧
      r = FreeMonoid.of i * FreeMonoid.of (j + 1)) := by rfl
/-- Characterization of `facialRel`. -/
@[simp, grind =] theorem facialRel_iff {l r : FreeMonoid ℕ+} :
    facialRel l r ↔ ∃ i j : ℕ+, i ≤ j ∧ l = FreeMonoid.of j * FreeMonoid.of i ∧
      r = FreeMonoid.of i * FreeMonoid.of (j + 1) := by rfl
/-- The facial monoid `S = ⟨s_i (i ∈ ℕ+) | s_j s_i = s_i s_{j+1} ∀ 1 ≤ i ≤ j⟩`. -/
abbrev FacialMonoid : Type := PresentedMonoid facialRel
/-- The `i`-th canonical generator `s_i` of `FacialMonoid`. -/
def facialGen (i : ℕ+) : FacialMonoid := PresentedMonoid.of facialRel i
/-- Unapplied definitional equation for `facialGen`. -/
theorem facialGen_def : facialGen = PresentedMonoid.of facialRel := by rfl
/-- Expression of `facialGen i` via `PresentedMonoid.mk`. -/
theorem facialGen_eq_mk_of (i : ℕ+) :
    facialGen i = PresentedMonoid.mk facialRel (FreeMonoid.of i) := by rfl
/-- Fundamental facial relation `s_j s_i = s_i s_{j+1}` for `i ≤ j` in `FacialMonoid`. -/
theorem facialGen_mul_facialGen {i j : ℕ+} (hij : i ≤ j) :
    facialGen j * facialGen i = facialGen i * facialGen (j + 1) := by
  simpa only [facialGen_eq_mk_of, ← map_mul] using
    PresentedMonoid.mk_eq_mk_of_rel ⟨i, j, hij, rfl, rfl⟩
/-- The generators `facialGen i` generate `FacialMonoid` as a monoid. -/
theorem closure_range_facialGen : Submonoid.closure (Set.range facialGen) = ⊤ :=
  PresentedMonoid.closure_range_of facialRel
/-- Extensionality of monoid homomorphisms out of `FacialMonoid` on generators `facialGen`. -/
@[scoped ext] theorem facialMonoid_hom_ext {M : Type*} [Monoid M] {φ ψ : FacialMonoid →* M}
    (h : ∀ i : ℕ+, φ (facialGen i) = ψ (facialGen i)) : φ = ψ :=
  PresentedMonoid.ext facialRel h
private theorem lift_eq_of_facialRel {M : Type*} [Monoid M] (f : ℕ+ → M)
    (hf : ∀ ⦃i j : ℕ+⦄, i ≤ j → f j * f i = f i * f (j + 1)) :
    ∀ l r : FreeMonoid ℕ+, facialRel l r → FreeMonoid.lift f l = FreeMonoid.lift f r := by
  rintro _ _ ⟨i, j, hij, rfl, rfl⟩; simp only [map_mul, FreeMonoid.lift_eval_of]; exact hf hij
/-- Universal lift out of `FacialMonoid` for `f : ℕ+ → M` satisfying `f j * f i = f i * f (j+1)`. -/
def facialLift {M : Type*} [Monoid M] (f : ℕ+ → M)
    (hf : ∀ ⦃i j : ℕ+⦄, i ≤ j → f j * f i = f i * f (j + 1)) : FacialMonoid →* M :=
  PresentedMonoid.lift f (lift_eq_of_facialRel f hf)
/-- Evaluation of `facialLift` on generators `facialGen`. -/
@[simp, grind =] theorem facialLift_facialGen {M : Type*} [Monoid M] (f : ℕ+ → M)
    (hf : ∀ ⦃i j : ℕ+⦄, i ≤ j → f j * f i = f i * f (j + 1)) (i : ℕ+) :
    facialLift f hf (facialGen i) = f i := by rfl
/-- Uniqueness of `facialLift` among monoid homomorphisms out of `FacialMonoid`. -/
theorem facialLift_unique {M : Type*} [Monoid M] (f : ℕ+ → M)
    (hf : ∀ ⦃i j : ℕ+⦄, i ≤ j → f j * f i = f i * f (j + 1)) (g : FacialMonoid →* M)
    (hg : ∀ i : ℕ+, g (facialGen i) = f i) : g = facialLift f hf :=
  facialMonoid_hom_ext fun i ↦ by rw [hg, facialLift_facialGen]
/-- Absorption identity `(s_1)^m * s_{m+1} = (s_1)^{m+1}` in `FacialMonoid`. -/
theorem facialGen_one_pow_mul (m : ℕ) :
    facialGen 1 ^ m * facialGen ⟨m + 1, Nat.succ_pos m⟩ = facialGen 1 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let j : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    have hj1 : j + 1 = ⟨m + 2, Nat.succ_pos (m + 1)⟩ := PNat.eq rfl
    rw [← hj1, pow_succ (facialGen 1) m, mul_assoc,
      ← facialGen_mul_facialGen (one_le : (1 : ℕ+) ≤ j), ← mul_assoc, ih, ← pow_succ]
/-- Positive-integer form `(s_1)^{i-1} * s_i = (s_1)^i` in `FacialMonoid`. -/
theorem facialGen_one_pow_pred_mul (i : ℕ+) :
    facialGen 1 ^ ((i : ℕ) - 1) * facialGen i = facialGen 1 ^ (i : ℕ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [show i = ⟨m + 1, Nat.succ_pos m⟩ from PNat.eq hm]
  simpa only [PNat.mk_coe, Nat.add_sub_cancel] using facialGen_one_pow_mul m
/-- Rising-product expansion `(s_1)^{m+1} = s_1 s_2 ⋯ s_{m+1}` in `FacialMonoid`. -/
theorem facialGen_one_pow_succ (m : ℕ) :
    facialGen 1 ^ (m + 1) =
      ((List.range (m + 1)).map fun k ↦ facialGen ⟨k + 1, Nat.succ_pos k⟩).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← ih, facialGen_one_pow_mul (m + 1)]
/-- Any point fixed by `s_1` under a right `FacialMonoid`-action is fixed by `FacialMonoid`. -/
theorem smul_op_eq_of_facialGen_one {α : Type*} [MulAction FacialMonoidᵐᵒᵖ α] {p : α}
    (hp : MulOpposite.op (facialGen 1) • p = p) (x : FacialMonoid) :
    MulOpposite.op x • p = p := by
  have hpow : ∀ n : ℕ, MulOpposite.op (facialGen 1 ^ n) • p = p := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ihn => rw [pow_succ', MulOpposite.op_mul, mul_smul, hp, ihn]
  have hgen : ∀ i : ℕ+, MulOpposite.op (facialGen i) • p = p := fun i ↦
    calc MulOpposite.op (facialGen i) • p
        = MulOpposite.op (facialGen 1 ^ ((i : ℕ) - 1) * facialGen i) • p := by
          rw [MulOpposite.op_mul, mul_smul, hpow]
      _ = p := by rw [facialGen_one_pow_pred_mul, hpow]
  refine PresentedMonoid.inductionOn x fun w ↦ ?_
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul i _ ihu => rw [map_mul, ← facialGen_eq_mk_of, MulOpposite.op_mul, mul_smul, hgen, ihu]

/-! ## Binary Rewriting Helpers -/
private theorem eq_one_of_toList_length_zero {α : Type*} {w : FreeMonoid α}
    (h : w.toList.length = 0) : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp h)
private theorem eq_of_of_length_one {α : Type*} {w : FreeMonoid α}
    (h : w.toList.length = 1) : ∃ x : α, w = FreeMonoid.of x :=
  let ⟨x, hx⟩ := List.length_eq_one_iff.mp h; ⟨x, FreeMonoid.ext hx⟩
private theorem pair_of_inj {α : Type*} {x₁ y₁ x₂ y₂ : α}
    (h : FreeMonoid.of x₁ * FreeMonoid.of y₁ = FreeMonoid.of x₂ * FreeMonoid.of y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hl : [x₁, y₁] = [x₂, y₂] := by simpa using congrArg FreeMonoid.toList h
  injection hl with hx hy; injection hy with hy _; exact ⟨hx, hy⟩
private theorem isChain_iff_isRewriteIrreducible_of_binary {α : Type*} (S : α → α → Prop)
    {R : FreeMonoid α → FreeMonoid α → Prop}
    (hlen : ∀ ⦃l r⦄, R l r → ∃ a b, l = FreeMonoid.of a * FreeMonoid.of b ∧ ¬ S a b)
    (hex : ∀ a b, ¬ S a b → ∃ r, R (FreeMonoid.of a * FreeMonoid.of b) r) (w : FreeMonoid α) :
    w.toList.IsChain S ↔ PaperLib.FreeMonoid.IsRewriteIrreducible R w := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons,
    PaperLib.FreeMonoid.isRewriteIrreducible_iff]
  refine ⟨fun hw _ hstep ↦ ?_, fun hw a b l₁ l₂ heq ↦ ?_⟩
  · rcases hstep with ⟨p, q, l, _, hlr, rfl, _⟩; obtain ⟨x, y, rfl, hnot⟩ := hlen hlr
    exact hnot (hw (by simp :
      (p * (FreeMonoid.of x * FreeMonoid.of y) * q).toList = p.toList ++ x :: y :: q.toList))
  · by_contra hnot; obtain ⟨r, hr⟩ := hex a b hnot
    exact hw _ ⟨FreeMonoid.ofList l₁, FreeMonoid.ofList l₂, _, r, hr,
      FreeMonoid.ext (by simp [heq]), rfl⟩
private theorem rewritesTo_triple_left {α : Type*} {R : FreeMonoid α → FreeMonoid α → Prop}
    {a b c d e f g : α}
    (h₁ : R (FreeMonoid.of b * FreeMonoid.of c) (FreeMonoid.of d * FreeMonoid.of g))
    (h₂ : R (FreeMonoid.of a * FreeMonoid.of d) (FreeMonoid.of e * FreeMonoid.of f)) :
    PaperLib.FreeMonoid.RewritesTo R (FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.of c)
      (FreeMonoid.of e * FreeMonoid.of f * FreeMonoid.of g) :=
  .head (v := (FreeMonoid.of a * FreeMonoid.of d) * FreeMonoid.of g)
    ⟨FreeMonoid.of a, 1, _, _, h₁, by simp [mul_assoc], by simp [mul_assoc]⟩
    (.single ⟨1, FreeMonoid.of g, _, _, h₂, by simp [mul_assoc], by simp⟩)
private theorem rewritesTo_triple_right {α : Type*} {R : FreeMonoid α → FreeMonoid α → Prop}
    {a b c d e f g : α}
    (h₁ : R (FreeMonoid.of a * FreeMonoid.of b) (FreeMonoid.of e * FreeMonoid.of d))
    (h₂ : R (FreeMonoid.of d * FreeMonoid.of c) (FreeMonoid.of f * FreeMonoid.of g)) :
    PaperLib.FreeMonoid.RewritesTo R (FreeMonoid.of a * (FreeMonoid.of b * FreeMonoid.of c))
      (FreeMonoid.of e * FreeMonoid.of f * FreeMonoid.of g) :=
  .head (v := FreeMonoid.of e * (FreeMonoid.of d * FreeMonoid.of c))
    ⟨1, FreeMonoid.of c, _, _, h₁, by simp [mul_assoc], by simp [mul_assoc]⟩
    (.single ⟨FreeMonoid.of e, 1, _, _, h₂, by simp, by simp [mul_assoc]⟩)
private theorem isCriticalPairJoinable_of_binary_det {α : Type*}
    {R : FreeMonoid α → FreeMonoid α → Prop}
    (hlen : ∀ ⦃l r : FreeMonoid α⦄, R l r → ∃ x y : α, l = FreeMonoid.of x * FreeMonoid.of y)
    (hdet : ∀ ⦃l r₁ r₂ : FreeMonoid α⦄, R l r₁ → R l r₂ → r₁ = r₂)
    (htriple : ∀ ⦃x y z : α⦄ ⦃r₁ r₂ : FreeMonoid α⦄,
      R (FreeMonoid.of x * FreeMonoid.of y) r₁ → R (FreeMonoid.of y * FreeMonoid.of z) r₂ →
      PaperLib.FreeMonoid.RewriteJoinable R (r₁ * FreeMonoid.of z) (FreeMonoid.of x * r₂)) :
    PaperLib.FreeMonoid.IsCriticalPairJoinable R := by
  rintro u v (⟨l₁, r₁, l₂, r₂, a, b, c, h₁, h₂, hb, hl₁, hl₂, rfl, rfl⟩ |
      ⟨l₁, r₁, l₂, r₂, a, c, h₁, h₂, hl₁, rfl, rfl⟩)
  · obtain ⟨x₁, y₁, hx₁⟩ := hlen h₁; obtain ⟨x₂, y₂, hx₂⟩ := hlen h₂
    have hlen₁ : 2 = a.toList.length + b.toList.length := by
      simpa [hx₁] using congrArg (fun w : FreeMonoid α ↦ w.toList.length) hl₁
    have hlen₂ : 2 = b.toList.length + c.toList.length := by
      simpa [hx₂] using congrArg (fun w : FreeMonoid α ↦ w.toList.length) hl₂
    have hb_pos : 0 < b.toList.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hb (eq_one_of_toList_length_zero h0)
    rcases (by omega : b.toList.length = 1 ∨ b.toList.length = 2) with hb1 | hb2
    · obtain ⟨xa, rfl⟩ := eq_of_of_length_one (by omega : a.toList.length = 1)
      obtain ⟨xb, rfl⟩ := eq_of_of_length_one hb1
      obtain ⟨xc, rfl⟩ := eq_of_of_length_one (by omega : c.toList.length = 1)
      obtain ⟨rfl, rfl⟩ := pair_of_inj (hx₁.symm.trans hl₁)
      obtain ⟨rfl, rfl⟩ := pair_of_inj (hx₂.symm.trans hl₂); subst hx₁ hx₂; exact htriple h₁ h₂
    · obtain rfl : a = 1 := eq_one_of_toList_length_zero (by omega)
      obtain rfl : c = 1 := eq_one_of_toList_length_zero (by omega)
      simp only [one_mul, mul_one] at hl₁ hl₂ ⊢; subst hl₁ hl₂; rw [hdet h₁ h₂]; exact .refl _
  · obtain ⟨x₁, y₁, hx₁⟩ := hlen h₁; obtain ⟨x₂, y₂, hx₂⟩ := hlen h₂
    have hlen₁ : 2 = a.toList.length + 2 + c.toList.length := by
      simpa only [hx₁, hx₂, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
        List.length_singleton] using congrArg (fun w : FreeMonoid α ↦ w.toList.length) hl₁
    obtain rfl : a = 1 := eq_one_of_toList_length_zero (by omega)
    obtain rfl : c = 1 := eq_one_of_toList_length_zero (by omega)
    simp only [one_mul, mul_one] at hl₁ ⊢; subst hl₁; rw [hdet h₁ h₂]; exact .refl _

/-! ## Flat Normal Forms and Identification with `Finset ℕ+` -/
/-- A word in `FreeMonoid ℕ+` is in **flat normal form** if its letters are strictly increasing. -/
def IsFlatNormalForm (w : FreeMonoid ℕ+) : Prop := w.toList.IsChain (· < ·)
/-- Unapplied definitional equation for `IsFlatNormalForm`. -/
theorem isFlatNormalForm_def (w : FreeMonoid ℕ+) :
    IsFlatNormalForm w = w.toList.IsChain (· < ·) := by rfl
/-- Characterization of `IsFlatNormalForm` via `List.IsChain (· < ·)`. -/
@[simp, grind =] theorem isFlatNormalForm_iff {w : FreeMonoid ℕ+} :
    IsFlatNormalForm w ↔ w.toList.IsChain (· < ·) := by rfl
/-- Characterization of `IsFlatNormalForm` via `List.Pairwise (· < ·)`. -/
theorem isFlatNormalForm_iff_pairwise {w : FreeMonoid ℕ+} :
    IsFlatNormalForm w ↔ w.toList.Pairwise (· < ·) := List.isChain_iff_pairwise
/-- `IsFlatNormalForm w` holds iff `w` is irreducible under `facialRel`. -/
theorem isFlatNormalForm_iff_isRewriteIrreducible {w : FreeMonoid ℕ+} :
    IsFlatNormalForm w ↔ PaperLib.FreeMonoid.IsRewriteIrreducible facialRel w :=
  isChain_iff_isRewriteIrreducible_of_binary (· < ·)
    (fun _ _ ⟨i, j, hij, hl, _⟩ ↦ ⟨j, i, hl, not_lt_of_ge hij⟩)
    (fun a b h ↦ ⟨_, b, a, not_lt.mp h, rfl, rfl⟩) w
private def inversionSeq : List ℕ+ → List ℕ
  | [] => []
  | a :: l => l.countP (· ≤ a) :: inversionSeq l
private theorem length_inversionSeq (l : List ℕ+) : (inversionSeq l).length = l.length := by
  induction l with | nil => rfl | cons _ l ih => simp [inversionSeq, ih]
private theorem lex_inversionSeq_facialStep {i j : ℕ+} (hij : i ≤ j) (p q : List ℕ+) :
    List.Lex (· < ·) (inversionSeq (p ++ i :: (j + 1) :: q))
      (inversionSeq (p ++ j :: i :: q)) := by
  induction p with
  | nil =>
    simp only [List.nil_append, inversionSeq, List.countP_cons]
    have hnot : ¬ (j + 1 ≤ i) := not_le_of_gt (lt_of_le_of_lt hij (PNat.lt_add_right j 1))
    have hmono : q.countP (· ≤ i) ≤ q.countP (· ≤ j) := List.countP_mono_left fun _ _ hx ↦
      decide_eq_true_eq.mpr (le_trans (decide_eq_true_eq.mp hx) hij)
    simp only [decide_eq_true_eq, hij, ↓reduceIte, hnot]
    exact List.Lex.rel (Nat.lt_succ_of_le hmono)
  | cons x p ih =>
    simp only [List.cons_append, inversionSeq]
    have hle : (p ++ i :: (j + 1) :: q).countP (· ≤ x) ≤ (p ++ j :: i :: q).countP (· ≤ x) := by
      simp only [List.countP_append, List.countP_cons, decide_eq_true_eq]
      have hj : (if j + 1 ≤ x then 1 else 0) ≤ (if j ≤ x then 1 else 0) := by
        split_ifs with h1 h2
        exacts [le_rfl, absurd (le_trans (le_of_lt (PNat.lt_add_right j 1)) h1) h2,
          Nat.zero_le _, le_rfl]
      omega
    exact (lt_or_eq_of_le hle).elim List.Lex.rel fun heq ↦ heq ▸ List.Lex.cons ih
/-- The facial rewriting system `facialRel` is terminating. -/
theorem isTerminatingSystem_facialRel : PaperLib.FreeMonoid.IsTerminatingSystem facialRel := by
  rw [PaperLib.FreeMonoid.isTerminatingSystem_iff]
  refine Subrelation.wf (r := InvImage (List.Shortlex (· < ·))
    (fun w : FreeMonoid ℕ+ ↦ inversionSeq w.toList)) ?_
    (InvImage.wf _ (List.Shortlex.wf wellFounded_lt))
  rintro v u ⟨p, q, _, _, ⟨i, j, hij, rfl, rfl⟩, rfl, rfl⟩
  simpa only [InvImage, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc,
    List.singleton_append, List.cons_append, List.nil_append] using List.Shortlex.of_lex
      (by simp [length_inversionSeq]) (lex_inversionSeq_facialStep hij p.toList q.toList)
/-- Critical pairs of `facialRel` are joinable (`s_k s_j s_i` joins at `s_i s_{j+1} s_{k+2}`). -/
theorem isCriticalPairJoinable_facialRel :
    PaperLib.FreeMonoid.IsCriticalPairJoinable facialRel := by
  refine isCriticalPairJoinable_of_binary_det
    (fun _ _ ⟨i, j, _, hl, _⟩ ↦ ⟨j, i, hl⟩)
    (fun _ _ _ ⟨_, _, _, hl₁, hr₁⟩ ⟨_, _, _, hl₂, hr₂⟩ ↦ ?_)
    (fun k j i _ _ ⟨i₁, j₁, hij₁, hl₁, hr₁⟩ ⟨i₂, j₂, hij₂, hl₂, hr₂⟩ ↦ ?_)
  · obtain ⟨rfl, rfl⟩ := pair_of_inj (hl₁.symm.trans hl₂); exact hr₁.trans hr₂.symm
  · obtain ⟨rfl, rfl⟩ := pair_of_inj hl₁; obtain ⟨rfl, rfl⟩ := pair_of_inj hl₂; subst hr₁ hr₂
    exact ⟨_, rewritesTo_triple_left
        ⟨i, k + 1, le_trans hij₂ (le_trans hij₁ (le_of_lt (PNat.lt_add_right k 1))), rfl, rfl⟩
        ⟨i, j, hij₂, rfl, rfl⟩,
      rewritesTo_triple_right ⟨i, k, le_trans hij₂ hij₁, rfl, rfl⟩
        ⟨j + 1, k + 1, (PNat.coe_le_coe _ _).mp (Nat.succ_le_succ hij₁), rfl, rfl⟩⟩
/-- `facialRel` is locally confluent on `FreeMonoid ℕ+`. -/
theorem isLocallyConfluentSystem_facialRel :
    PaperLib.FreeMonoid.IsLocallyConfluentSystem facialRel :=
  PaperLib.FreeMonoid.isLocallyConfluentSystem_of_isCriticalPairJoinable
    isCriticalPairJoinable_facialRel
/-- `facialRel` is a convergent string rewriting system on `FreeMonoid ℕ+`. -/
theorem isConvergentSystem_facialRel : PaperLib.FreeMonoid.IsConvergentSystem facialRel :=
  (PaperLib.FreeMonoid.isConvergentSystem_iff_isCriticalPairJoinable
    isTerminatingSystem_facialRel).mpr isCriticalPairJoinable_facialRel
/-- Every element of `FacialMonoid` admits a unique flat normal form representative. -/
theorem existsUnique_flatNormalForm (x : FacialMonoid) :
    ∃! w : FreeMonoid ℕ+, IsFlatNormalForm w ∧ PresentedMonoid.mk facialRel w = x := by
  refine PresentedMonoid.inductionOn x fun u ↦
    ⟨isConvergentSystem_facialRel.normalForm u,
      ⟨isFlatNormalForm_iff_isRewriteIrreducible.mpr
        (isConvergentSystem_facialRel.isRewriteIrreducible_normalForm u),
        (PaperLib.FreeMonoid.presentedMonoid_mk_eq_of_rewritesTo
          (isConvergentSystem_facialRel.rewritesTo_normalForm u)).symm⟩, fun w ⟨hw, hw_eq⟩ ↦ ?_⟩
  have hnf := isConvergentSystem_facialRel.presentedMonoid_mk_eq_iff_normalForm_eq.mp hw_eq
  rwa [isConvergentSystem_facialRel.normalForm_eq_self_of_isRewriteIrreducible
    (isFlatNormalForm_iff_isRewriteIrreducible.mp hw)] at hnf
/-- Strictly increasing word in `FreeMonoid ℕ+` enumerating `E : Finset ℕ+`. -/
def flatWordOfFinset (E : Finset ℕ+) : FreeMonoid ℕ+ := FreeMonoid.ofList (E.sort (· ≤ ·))
/-- Unapplied definitional equation for `flatWordOfFinset`. -/
theorem flatWordOfFinset_def (E : Finset ℕ+) :
    flatWordOfFinset E = FreeMonoid.ofList (E.sort (· ≤ ·)) := by rfl
/-- `flatWordOfFinset E` is always in flat normal form. -/
theorem isFlatNormalForm_flatWordOfFinset (E : Finset ℕ+) :
    IsFlatNormalForm (flatWordOfFinset E) := by
  rw [isFlatNormalForm_iff_pairwise, flatWordOfFinset_def, FreeMonoid.toList_ofList]
  exact ((E.pairwise_sort (· ≤ ·)).and (E.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
/-- Underlying finite set of letters of `flatWordOfFinset E` recovers `E`. -/
@[simp, grind =] theorem toFinset_toList_flatWordOfFinset (E : Finset ℕ+) :
    (flatWordOfFinset E).toList.toFinset = E := by simp [flatWordOfFinset_def]
private theorem flatWordOfFinset_toFinset_of_isFlatNormalForm {w : FreeMonoid ℕ+}
    (hw : IsFlatNormalForm w) : flatWordOfFinset w.toList.toFinset = w := by
  have hpw := isFlatNormalForm_iff_pairwise.mp hw
  have hsort := (List.toFinset_sort (· ≤ ·) hpw.nodup).mpr (hpw.imp le_of_lt)
  exact FreeMonoid.ext (by simpa only [flatWordOfFinset_def, FreeMonoid.toList_ofList] using hsort)
/-- Canonical bijection `FacialMonoid ≃ Finset ℕ+` via unique flat normal forms. -/
noncomputable def facialFlatNormalEquiv : FacialMonoid ≃ Finset ℕ+ where
  toFun x := (isConvergentSystem_facialRel.irreducibleEquivPresentedMonoid.symm x).1.toList.toFinset
  invFun E := PresentedMonoid.mk facialRel (flatWordOfFinset E)
  left_inv x := by
    let w := isConvergentSystem_facialRel.irreducibleEquivPresentedMonoid.symm x
    change PresentedMonoid.mk facialRel (flatWordOfFinset w.1.toList.toFinset) = x
    rw [flatWordOfFinset_toFinset_of_isFlatNormalForm
      (isFlatNormalForm_iff_isRewriteIrreducible.mpr w.2),
      ← isConvergentSystem_facialRel.irreducibleEquivPresentedMonoid_apply w]
    exact isConvergentSystem_facialRel.irreducibleEquivPresentedMonoid.apply_symm_apply x
  right_inv E := by
    have hirr := isFlatNormalForm_iff_isRewriteIrreducible.mp (isFlatNormalForm_flatWordOfFinset E)
    have hnf := isConvergentSystem_facialRel.normalForm_eq_self_of_isRewriteIrreducible hirr
    change (isConvergentSystem_facialRel.irreducibleEquivPresentedMonoid.symm
      (PresentedMonoid.mk facialRel (flatWordOfFinset E))).1.toList.toFinset = E
    rw [isConvergentSystem_facialRel.irreducibleEquivPresentedMonoid_symm_apply_mk]
    simp only [hnf, toFinset_toList_flatWordOfFinset]
/-- Inverse of `facialFlatNormalEquiv` sends `E` to `mk (flatWordOfFinset E)`. -/
theorem facialFlatNormalEquiv_symm_apply (E : Finset ℕ+) :
    facialFlatNormalEquiv.symm E = PresentedMonoid.mk facialRel (flatWordOfFinset E) := by rfl
/-- On a flat normal form word `w`, `facialFlatNormalEquiv (mk w)` is `w.toList.toFinset`. -/
theorem facialFlatNormalEquiv_mk_of_isFlatNormalForm {w : FreeMonoid ℕ+}
    (hw : IsFlatNormalForm w) :
    facialFlatNormalEquiv (PresentedMonoid.mk facialRel w) = w.toList.toFinset :=
  facialFlatNormalEquiv.symm.injective (by
    rw [facialFlatNormalEquiv.symm_apply_apply, facialFlatNormalEquiv_symm_apply,
      flatWordOfFinset_toFinset_of_isFlatNormalForm hw])
/-- `facialFlatNormalEquiv` sends `1` to `∅`. -/
@[simp, grind =] theorem facialFlatNormalEquiv_one : facialFlatNormalEquiv 1 = ∅ := by
  simpa using facialFlatNormalEquiv_mk_of_isFlatNormalForm (w := 1) List.isChain_nil
/-- `facialFlatNormalEquiv.symm` sends `∅` to `1`. -/
@[simp, grind =] theorem facialFlatNormalEquiv_symm_empty : facialFlatNormalEquiv.symm ∅ = 1 := by
  simp [facialFlatNormalEquiv_symm_apply, flatWordOfFinset_def]
/-- `facialFlatNormalEquiv` sends each generator `facialGen i` to `{i}`. -/
@[simp, grind =] theorem facialFlatNormalEquiv_facialGen (i : ℕ+) :
    facialFlatNormalEquiv (facialGen i) = {i} := by
  simpa [facialGen_eq_mk_of] using
    facialFlatNormalEquiv_mk_of_isFlatNormalForm (w := FreeMonoid.of i) (List.isChain_singleton i)
/-- `facialFlatNormalEquiv.symm` sends `{i}` to `facialGen i`. -/
@[simp, grind =] theorem facialFlatNormalEquiv_symm_singleton (i : ℕ+) :
    facialFlatNormalEquiv.symm {i} = facialGen i :=
  facialFlatNormalEquiv.injective
    (by rw [facialFlatNormalEquiv.apply_symm_apply, facialFlatNormalEquiv_facialGen])
/-- The canonical generators `facialGen i` (`i : ℕ+`) of `FacialMonoid` are pairwise distinct. -/
theorem facialGen_injective : Function.Injective facialGen := fun _ _ h ↦
  Finset.singleton_injective (by simpa using congrArg facialFlatNormalEquiv h)
/-- `FacialMonoid` is infinite. -/
instance instInfiniteFacialMonoid : Infinite FacialMonoid :=
  Infinite.of_injective (fun n : ℕ ↦ facialGen ⟨n + 1, Nat.succ_pos n⟩) fun _ _ h ↦
    Nat.succ.inj (congrArg PNat.val (facialGen_injective h))
/-- Decidable equality on `FacialMonoid` transported along `facialFlatNormalEquiv`. -/
noncomputable instance instDecidableEqFacialMonoid : DecidableEq FacialMonoid :=
  facialFlatNormalEquiv.decidableEq

/-! ## Explicit Left- and Right-Multiplication Action Formulas on `Finset ℕ+` -/
private def insertFlatList (i : ℕ+) : List ℕ+ → List ℕ+
  | [] => [i]
  | a :: l => if a ≤ i then a :: insertFlatList (i + 1) l else i :: a :: l
private def insertedHoleElem (i : ℕ+) : List ℕ+ → ℕ+
  | [] => i
  | a :: l => if a ≤ i then insertedHoleElem (i + 1) l else i
private theorem insertFlatList_base (i : ℕ+) (l : List ℕ+) :
    i ≤ insertedHoleElem i l ∧
    (insertFlatList i l).toFinset = insert (insertedHoleElem i l) l.toFinset ∧
    PaperLib.FreeMonoid.RewritesTo facialRel (FreeMonoid.of i * FreeMonoid.ofList l)
      (FreeMonoid.ofList (insertFlatList i l)) := by
  induction l generalizing i with
  | nil =>
    refine ⟨le_rfl, by simp [insertFlatList, insertedHoleElem], ?_⟩
    simp only [insertFlatList, FreeMonoid.ofList_nil, mul_one, FreeMonoid.ofList_singleton]
    exact .refl _
  | cons a l ih =>
    obtain ⟨hle, hfin, hrew⟩ := ih (i + 1)
    simp only [insertedHoleElem, insertFlatList, FreeMonoid.ofList_cons]; split_ifs with ha
    · exact ⟨le_trans (le_of_lt (PNat.lt_add_right i 1)) hle,
        by simp only [List.toFinset_cons, hfin, Finset.insert_comm a],
        .head ⟨1, FreeMonoid.ofList l, _, _, ⟨a, i, ha, rfl, rfl⟩,
          by simp [mul_assoc], by simp [mul_assoc]⟩ (hrew.mul_left (FreeMonoid.of a))⟩
    · exact ⟨le_rfl, by simp only [List.toFinset_cons], .refl _⟩
private theorem insertFlatList_props (i : ℕ+) {l : List ℕ+} (hl : l.Pairwise (· < ·)) :
    (insertFlatList i l).Pairwise (· < ·) ∧ insertedHoleElem i l ∉ l ∧
      l.countP (· < insertedHoleElem i l) + (i : ℕ) = (insertedHoleElem i l : ℕ) := by
  induction l generalizing i with
  | nil => simp [insertFlatList, insertedHoleElem]
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.mp hl
    simp only [insertFlatList, insertedHoleElem]; split_ifs with hai
    · obtain ⟨hpw, hnot, hcnt⟩ := ih (i + 1) hl'
      obtain ⟨hle, hfin, _⟩ := insertFlatList_base (i + 1) l
      have hlt : a < insertedHoleElem (i + 1) l :=
        lt_of_lt_of_le (lt_of_le_of_lt hai (PNat.lt_add_right i 1)) hle
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hpw⟩,
        fun hm ↦ (List.mem_cons.mp hm).elim hlt.ne' hnot, ?_⟩
      · have hz' := List.mem_toFinset.mpr hz
        rw [hfin, Finset.mem_insert, List.mem_toFinset] at hz'
        exact hz'.elim (fun h ↦ h ▸ hlt) (ha z)
      · simp only [List.countP_cons, decide_eq_true_eq, hlt, ↓reduceIte]
        simp only [PNat.add_coe, PNat.val_ofNat] at hcnt; omega
    · have hia : i < a := not_le.mp hai
      have hall : ∀ z ∈ a :: l, i < z := fun z hz ↦
        (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hia) fun hzl ↦ lt_trans hia (ha z hzl)
      refine ⟨List.pairwise_cons.mpr ⟨hall, hl⟩, fun hm ↦ (hall i hm).false, ?_⟩
      rw [List.countP_eq_zero.mpr fun z hz ↦ by simp [le_of_lt (hall z hz)], zero_add]
/-- Element adjoined to `E` under left multiplication by `facialGen i`: the `i`-th hole of `E`. -/
def facialLeftHole (i : ℕ+) (E : Finset ℕ+) : ℕ+ := insertedHoleElem i (E.sort (· ≤ ·))
private theorem pairwise_lt_sort (E : Finset ℕ+) : (E.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((E.pairwise_sort (· ≤ ·)).and (E.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
/-- `facialLeftHole i E` lies outside `E`. -/
@[simp] theorem facialLeftHole_notMem (i : ℕ+) (E : Finset ℕ+) : facialLeftHole i E ∉ E := by
  rw [← Finset.mem_sort (· ≤ ·)]; exact (insertFlatList_props i (pairwise_lt_sort E)).2.1
/-- Number of elements of `E` below `facialLeftHole i E` plus `i` equals `facialLeftHole i E`. -/
theorem card_filter_lt_add_facialLeftHole (i : ℕ+) (E : Finset ℕ+) :
    (E.filter (· < facialLeftHole i E)).card + (i : ℕ) = (facialLeftHole i E : ℕ) := by
  have hfilt : ((E.sort (· ≤ ·)).filter (· < facialLeftHole i E)).toFinset =
      E.filter (· < facialLeftHole i E) := by ext x; simp [Finset.mem_filter]
  rw [← hfilt, List.toFinset_card_of_nodup ((E.sort_nodup (· ≤ ·)).filter _),
    List.countP_eq_length_filter.symm]
  exact (insertFlatList_props i (pairwise_lt_sort E)).2.2
/-- Exactly `(i : ℕ) - 1` elements of `ℕ+ \ E` lie strictly below `facialLeftHole i E`. -/
@[simp, grind =] theorem card_Ico_sdiff_facialLeftHole (i : ℕ+) (E : Finset ℕ+) :
    (Finset.Ico 1 (facialLeftHole i E) \ E).card = (i : ℕ) - 1 := by
  have hinter : Finset.Ico 1 (facialLeftHole i E) ∩ E = E.filter (· < facialLeftHole i E) := by
    ext; simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_filter, one_le, true_and, and_comm]
  have hsum := Finset.card_sdiff_add_card_inter (Finset.Ico 1 (facialLeftHole i E)) E
  rw [hinter, PNat.card_Ico 1 (facialLeftHole i E), PNat.one_coe] at hsum
  have hadd := card_filter_lt_add_facialLeftHole i E; have hipos : 1 ≤ (i : ℕ) := i.pos; omega
/-- Exactly `i` elements of `ℕ+ \ E` lie in `[1, facialLeftHole i E]`. -/
@[simp, grind =] theorem card_Icc_sdiff_facialLeftHole (i : ℕ+) (E : Finset ℕ+) :
    (Finset.Icc 1 (facialLeftHole i E) \ E).card = (i : ℕ) := by
  have hcnot := facialLeftHole_notMem i E
  have hinter : Finset.Icc 1 (facialLeftHole i E) ∩ E = E.filter (· < facialLeftHole i E) := by
    ext y; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_filter, one_le, true_and]
    exact ⟨fun ⟨hle, hyE⟩ ↦ ⟨hyE, lt_of_le_of_ne hle fun h ↦ hcnot (h ▸ hyE)⟩,
      fun ⟨hyE, hlt⟩ ↦ ⟨le_of_lt hlt, hyE⟩⟩
  have hsum := Finset.card_sdiff_add_card_inter (Finset.Icc 1 (facialLeftHole i E)) E
  rw [hinter, PNat.card_Icc 1 (facialLeftHole i E), PNat.one_coe] at hsum
  have hadd := card_filter_lt_add_facialLeftHole i E; omega
private theorem equiv_eq_of_rewritesTo {x : FacialMonoid} {w : FreeMonoid ℕ+} {l : List ℕ+}
    (hx : PresentedMonoid.mk facialRel w = x)
    (hrew : PaperLib.FreeMonoid.RewritesTo facialRel w (FreeMonoid.ofList l))
    (hpw : l.Pairwise (· < ·)) :
    facialFlatNormalEquiv x = l.toFinset := by
  rw [← hx, PaperLib.FreeMonoid.presentedMonoid_mk_eq_of_rewritesTo hrew,
    facialFlatNormalEquiv_mk_of_isFlatNormalForm
      (isFlatNormalForm_iff_pairwise.mpr (by simpa using hpw)), FreeMonoid.toList_ofList]
/-- Left multiplication by `facialGen i` inserts `facialLeftHole i (facialFlatNormalEquiv x)`. -/
@[simp, grind =] theorem facialFlatNormalEquiv_facialGen_mul (i : ℕ+) (x : FacialMonoid) :
    facialFlatNormalEquiv (facialGen i * x) =
      insert (facialLeftHole i (facialFlatNormalEquiv x)) (facialFlatNormalEquiv x) := by
  let E := facialFlatNormalEquiv x; obtain ⟨_, hfin, hrew⟩ := insertFlatList_base i (E.sort (· ≤ ·))
  rw [equiv_eq_of_rewritesTo (by
      rw [← facialFlatNormalEquiv.symm_apply_apply x, facialGen_eq_mk_of,
        facialFlatNormalEquiv_symm_apply, ← map_mul, flatWordOfFinset_def])
    hrew (insertFlatList_props i (pairwise_lt_sort E)).1, hfin, Finset.sort_toFinset]; rfl
private def rightMulFlatList (a : ℕ+) : List ℕ+ → List ℕ+
  | [] => [a]
  | y :: l => if y < a then y :: rightMulFlatList a l else a :: (y + 1) :: l.map (· + 1)
private theorem rightMulFlatList_of_forall_le {a : ℕ+} {l : List ℕ+} (h : ∀ z ∈ l, a ≤ z) :
    rightMulFlatList a l = a :: l.map (· + 1) := by
  cases l with
  | nil => rfl
  | cons z _ => simp [rightMulFlatList, not_lt.mpr (h z List.mem_cons_self)]
private theorem rightMulFlatList_props (a : ℕ+) {l : List ℕ+} (hl : l.Pairwise (· < ·)) :
    PaperLib.FreeMonoid.RewritesTo facialRel (FreeMonoid.ofList l * FreeMonoid.of a)
      (FreeMonoid.ofList (rightMulFlatList a l)) ∧
    (rightMulFlatList a l).toFinset =
      insert a (l.toFinset.image (fun y ↦ if y < a then y else y + 1)) ∧
    (rightMulFlatList a l).Pairwise (· < ·) := by
  induction l with
  | nil =>
    refine ⟨?_, by simp [rightMulFlatList], by simp [rightMulFlatList]⟩
    simp only [rightMulFlatList, FreeMonoid.ofList_nil, one_mul, FreeMonoid.ofList_singleton]
    exact .refl _
  | cons y l ih =>
    obtain ⟨hy, hl'⟩ := List.pairwise_cons.mp hl; obtain ⟨hrew, hfin, hpw⟩ := ih hl'
    simp only [FreeMonoid.ofList_cons, mul_assoc, rightMulFlatList]
    have hstep_ih := hrew.mul_left (FreeMonoid.of y)
    split_ifs with hya
    · refine ⟨by simpa only [FreeMonoid.ofList_cons] using hstep_ih,
        by simp only [List.toFinset_cons, hfin, Finset.image_insert, hya, ↓reduceIte,
          Finset.insert_comm y a], List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hpw⟩⟩
      have hz' := List.mem_toFinset.mpr hz
      rw [hfin, Finset.mem_insert, Finset.mem_image] at hz'
      rcases hz' with rfl | ⟨w, hw, rfl⟩
      · exact hya
      · have hwl := List.mem_toFinset.mp hw
        split_ifs; exacts [hy w hwl, lt_trans (hy w hwl) (PNat.lt_add_right w 1)]
    · have hay : a ≤ y := not_lt.mp hya
      have hall : ∀ z ∈ y :: l, a ≤ z := fun z hz ↦
        (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hay) fun hzl ↦ le_trans hay (le_of_lt (hy z hzl))
      rw [rightMulFlatList_of_forall_le fun z hz ↦ hall z (List.mem_cons_of_mem y hz)] at hstep_ih
      refine ⟨hstep_ih.tail ⟨1, FreeMonoid.ofList (l.map (· + 1)), _, _, ⟨a, y, hay, rfl, rfl⟩,
        by simp [mul_assoc], by simp [mul_assoc]⟩, ?_,
        List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hl.map (· + 1) fun u v (h : u < v) ↦
          (PNat.coe_lt_coe (u + 1) (v + 1)).mp (Nat.succ_lt_succ h)⟩⟩
      · change (a :: (y :: l).map (· + 1)).toFinset = _
        have hmap : ((y :: l).map (· + 1)).toFinset = (y :: l).toFinset.image (· + 1) := by
          ext; simp
        rw [List.toFinset_cons, hmap]; congr 1
        exact Finset.image_congr fun z hz ↦ (ite_eq_right_iff.mpr fun hlt ↦
          absurd hlt (not_lt.mpr (hall z (List.mem_toFinset.mp hz)))).symm
      · rcases List.mem_cons.mp hz with rfl | hzl
        · exact lt_of_le_of_lt hay (PNat.lt_add_right y 1)
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hzl
          exact lt_trans (lt_of_le_of_lt hay (hy w hw)) (PNat.lt_add_right w 1)
/-- Right multiplication by `facialGen a` shifts elements `≥ a` up by `1` and inserts `a`. -/
@[simp, grind =] theorem facialFlatNormalEquiv_mul_facialGen (x : FacialMonoid) (a : ℕ+) :
    facialFlatNormalEquiv (x * facialGen a) =
      insert a ((facialFlatNormalEquiv x).image (fun y ↦ if y < a then y else y + 1)) := by
  let E := facialFlatNormalEquiv x
  obtain ⟨hrew, hfin, hpw⟩ := rightMulFlatList_props a (pairwise_lt_sort E)
  rw [equiv_eq_of_rewritesTo (by
      rw [← facialFlatNormalEquiv.symm_apply_apply x, facialFlatNormalEquiv_symm_apply,
        facialGen_eq_mk_of, ← map_mul, flatWordOfFinset_def]) hrew hpw, hfin, Finset.sort_toFinset]

/-! ## Right Cancellability of `FacialMonoid` -/
private theorem rightShiftElem_ne (a y : ℕ+) : (if y < a then y else y + 1) ≠ a := by
  split_ifs with h; exacts [h.ne, (lt_of_le_of_lt (not_lt.mp h) (PNat.lt_add_right y 1)).ne']
private theorem rightShiftElem_injective (a : ℕ+) :
    Function.Injective (fun y : ℕ+ ↦ if y < a then y else y + 1) := by
  intro y₁ y₂ h; dsimp only at h; split_ifs at h with h₁ h₂ h₂
  exacts [h, absurd h (lt_trans h₁ (lt_of_le_of_lt (not_lt.mp h₂) (PNat.lt_add_right y₂ 1))).ne,
    absurd h (lt_trans h₂ (lt_of_le_of_lt (not_lt.mp h₁) (PNat.lt_add_right y₁ 1))).ne',
    PNat.eq (Nat.succ.inj (congrArg PNat.val h))]
/-- Right multiplication by any generator `facialGen a` is injective on `FacialMonoid`. -/
theorem mul_facialGen_right_injective (a : ℕ+) :
    Function.Injective (fun s : FacialMonoid ↦ s * facialGen a) := by
  intro s t hst; apply facialFlatNormalEquiv.injective
  have heq := congrArg facialFlatNormalEquiv hst
  rw [facialFlatNormalEquiv_mul_facialGen, facialFlatNormalEquiv_mul_facialGen] at heq
  ext y; let f : ℕ+ → ℕ+ := fun z ↦ if z < a then z else z + 1
  have hmem : ∀ E : Finset ℕ+, f y ∈ insert a (E.image f) ↔ y ∈ E := fun E ↦ by
    rw [Finset.mem_insert, Finset.mem_image]
    exact ⟨fun h ↦ h.elim (fun hfa ↦ absurd hfa (rightShiftElem_ne a y))
      (fun ⟨z, hz, hzf⟩ ↦ rightShiftElem_injective a hzf ▸ hz), fun hy ↦ Or.inr ⟨y, hy, rfl⟩⟩
  rw [← hmem (facialFlatNormalEquiv s), heq, hmem (facialFlatNormalEquiv t)]
/-- Right cancellation `s * x = t * x → s = t` in `FacialMonoid`. -/
theorem facialMonoid_mul_right_cancel {s t : FacialMonoid} (x : FacialMonoid)
    (h : s * x = t * x) : s = t := by
  induction x using PresentedMonoid.inductionOn generalizing s t with | _ w =>
  induction w using FreeMonoid.inductionOn' generalizing s t with
  | one => simpa using h
  | of_mul a _ ih =>
    rw [map_mul, ← facialGen_eq_mk_of, ← mul_assoc, ← mul_assoc] at h
    exact mul_facialGen_right_injective a (ih h)
/-- `FacialMonoid` is right-cancellative. -/
instance instIsRightCancelMulFacialMonoid : IsRightCancelMul FacialMonoid where
  mul_right_cancel b _ _ h := facialMonoid_mul_right_cancel b h

/-! ## Truncated Facial Monoids, Descending Normal Forms, and Injectivity -/
/-- Truncated relation `s_j s_i → s_i s_{j+1}` on `FreeMonoid (Fin n)` (`i ≤ j`, `j + 1 < n`). -/
def facialTruncRel (n : ℕ) (l r : FreeMonoid (Fin n)) : Prop :=
  ∃ (i j : Fin n) (hj : j.1 + 1 < n), i ≤ j ∧
    l = FreeMonoid.of j * FreeMonoid.of i ∧ r = FreeMonoid.of i * FreeMonoid.of ⟨j.1 + 1, hj⟩
/-- Unapplied definitional equation for `facialTruncRel`. -/
theorem facialTruncRel_def (n : ℕ) (l r : FreeMonoid (Fin n)) :
    facialTruncRel n l r = (∃ (i j : Fin n) (hj : j.1 + 1 < n), i ≤ j ∧
      l = .of j * .of i ∧ r = .of i * .of ⟨j.1 + 1, hj⟩) := by rfl
/-- Characterization of `facialTruncRel`. -/
@[simp, grind =] theorem facialTruncRel_iff {n : ℕ} {l r : FreeMonoid (Fin n)} :
    facialTruncRel n l r ↔ ∃ (i j : Fin n) (hj : j.1 + 1 < n), i ≤ j ∧
      l = .of j * .of i ∧ r = .of i * .of ⟨j.1 + 1, hj⟩ := by rfl
/-- Truncated facial monoid `S̃_n` presented on `n` generators `Fin n` by `facialTruncRel n`. -/
abbrev FacialTruncMonoid (n : ℕ) : Type := PresentedMonoid (facialTruncRel n)
/-- Canonical `i`-th generator (`i : Fin n`) of `FacialTruncMonoid n`. -/
def facialTruncGen {n : ℕ} (i : Fin n) : FacialTruncMonoid n :=
  PresentedMonoid.of (facialTruncRel n) i
/-- Unapplied definitional equation for `facialTruncGen`. -/
theorem facialTruncGen_def (n : ℕ) :
    facialTruncGen (n := n) = PresentedMonoid.of (facialTruncRel n) := by rfl
/-- Expression of `facialTruncGen i` via `PresentedMonoid.mk`. -/
theorem facialTruncGen_eq_mk_of {n : ℕ} (i : Fin n) :
    facialTruncGen i = PresentedMonoid.mk (facialTruncRel n) (FreeMonoid.of i) := by rfl
/-- Defining relation `s_j s_i = s_i s_{j+1}` in `FacialTruncMonoid n` (`i ≤ j`, `j.1 + 1 < n`). -/
theorem facialTruncGen_mul_facialTruncGen {n : ℕ} {i j : Fin n} (hj : j.1 + 1 < n) (hij : i ≤ j) :
    facialTruncGen j * facialTruncGen i = facialTruncGen i * facialTruncGen ⟨j.1 + 1, hj⟩ := by
  simpa only [facialTruncGen_eq_mk_of, ← map_mul] using
    PresentedMonoid.mk_eq_mk_of_rel ⟨i, j, hj, hij, rfl, rfl⟩
/-- Extensionality of monoid homomorphisms out of `FacialTruncMonoid n`. -/
@[scoped ext] theorem facialTruncMonoid_hom_ext {n : ℕ} {M : Type*} [Monoid M]
    {φ ψ : FacialTruncMonoid n →* M}
    (h : ∀ i : Fin n, φ (facialTruncGen i) = ψ (facialTruncGen i)) : φ = ψ :=
  PresentedMonoid.ext (facialTruncRel n) h
private theorem lift_eq_of_facialTruncRel {n : ℕ} {M : Type*} [Monoid M] (f : Fin n → M)
    (hf : ∀ ⦃i j : Fin n⦄ (hj : j.1 + 1 < n), i ≤ j → f j * f i = f i * f ⟨j.1 + 1, hj⟩) :
    ∀ l r, facialTruncRel n l r → FreeMonoid.lift f l = FreeMonoid.lift f r := by
  rintro _ _ ⟨i, j, hj, hij, rfl, rfl⟩
  simp only [map_mul, FreeMonoid.lift_eval_of]; exact hf hj hij
/-- Universal lift out of `FacialTruncMonoid n` for maps `f : Fin n → M`. -/
def facialTruncLift {n : ℕ} {M : Type*} [Monoid M] (f : Fin n → M)
    (hf : ∀ ⦃i j : Fin n⦄ (hj : j.1 + 1 < n), i ≤ j → f j * f i = f i * f ⟨j.1 + 1, hj⟩) :
    FacialTruncMonoid n →* M := PresentedMonoid.lift f (lift_eq_of_facialTruncRel f hf)
/-- Evaluation of `facialTruncLift` on generators `facialTruncGen`. -/
@[simp, grind =] theorem facialTruncLift_facialTruncGen {n : ℕ} {M : Type*} [Monoid M]
    (f : Fin n → M) (hf : ∀ ⦃i j : Fin n⦄ (hj : j.1 + 1 < n), i ≤ j →
      f j * f i = f i * f ⟨j.1 + 1, hj⟩) (i : Fin n) :
    facialTruncLift f hf (facialTruncGen i) = f i := by rfl
/-- Submonoid `S_n ≤ FacialMonoid` generated by the first `n` generators `s_1, …, s_n`. -/
def facialSubmonoid (n : ℕ) : Submonoid FacialMonoid :=
  Submonoid.closure (Set.range fun i : Fin n ↦ facialGen ⟨i.1 + 1, Nat.succ_pos i.1⟩)
/-- Unapplied definitional equation for `facialSubmonoid`. -/
theorem facialSubmonoid_def (n : ℕ) : facialSubmonoid n =
    Submonoid.closure (Set.range fun i : Fin n ↦ facialGen ⟨i.1 + 1, Nat.succ_pos i.1⟩) := by rfl
/-- Membership of the first `n` generators in `facialSubmonoid n`. -/
theorem facialGen_mem_facialSubmonoid {n : ℕ} (i : Fin n) :
    facialGen ⟨i.1 + 1, Nat.succ_pos i.1⟩ ∈ facialSubmonoid n := Submonoid.subset_closure ⟨i, rfl⟩
/-- Monotonicity `S_m ≤ S_n` for `m ≤ n`. -/
theorem facialSubmonoid_mono {m n : ℕ} (h : m ≤ n) : facialSubmonoid m ≤ facialSubmonoid n :=
  Submonoid.closure_mono fun _ ⟨i, hx⟩ ↦ ⟨Fin.castLE h i, hx⟩
/-- `FacialMonoid` is the ascending union (supremum) of `facialSubmonoid n`. -/
theorem iSup_facialSubmonoid : (⨆ n : ℕ, facialSubmonoid n) = ⊤ := by
  rw [eq_top_iff, ← closure_range_facialGen, Submonoid.closure_le]
  rintro _ ⟨i, rfl⟩; obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [show i = ⟨m + 1, Nat.succ_pos m⟩ from PNat.eq hm]
  exact le_iSup facialSubmonoid (m + 1) (facialGen_mem_facialSubmonoid ⟨m, Nat.lt_succ_self m⟩)
/-- Canonical homomorphism `FacialTruncMonoid n →* FacialMonoid` sending `i ↦ s_{i+1}`. -/
def facialTruncToFacial (n : ℕ) : FacialTruncMonoid n →* FacialMonoid :=
  facialTruncLift (fun i : Fin n ↦ facialGen ⟨i.1 + 1, Nat.succ_pos i.1⟩) fun _ _ _ hij ↦
    facialGen_mul_facialGen ((PNat.coe_le_coe _ _).mp (Nat.succ_le_succ hij))
/-- Evaluation of `facialTruncToFacial n` on `facialTruncGen i`. -/
@[simp, grind =] theorem facialTruncToFacial_facialTruncGen {n : ℕ} (i : Fin n) :
    facialTruncToFacial n (facialTruncGen i) = facialGen ⟨i.1 + 1, Nat.succ_pos i.1⟩ := by rfl
/-- Canonical surjective homomorphism `FacialTruncMonoid n →* facialSubmonoid n`. -/
def facialTruncToSubmonoid (n : ℕ) : FacialTruncMonoid n →* facialSubmonoid n :=
  facialTruncLift
    (fun i : Fin n ↦ ⟨facialGen ⟨i.1 + 1, Nat.succ_pos i.1⟩, facialGen_mem_facialSubmonoid i⟩)
    fun _ _ _ hij ↦ Subtype.ext <|
      facialGen_mul_facialGen ((PNat.coe_le_coe _ _).mp (Nat.succ_le_succ hij))
/-- Coercion intertwines `facialTruncToSubmonoid n` with `facialTruncToFacial n`. -/
@[simp, grind =] theorem coe_facialTruncToSubmonoid_apply (n : ℕ) (x : FacialTruncMonoid n) :
    (facialTruncToSubmonoid n x : FacialMonoid) = facialTruncToFacial n x :=
  DFunLike.congr_fun (facialTruncMonoid_hom_ext fun _ ↦ rfl :
    (facialSubmonoid n).subtype.comp (facialTruncToSubmonoid n) = facialTruncToFacial n) x
/-- Evaluation of `facialTruncToSubmonoid n` on `facialTruncGen i`. -/
theorem coe_facialTruncToSubmonoid_facialTruncGen {n : ℕ} (i : Fin n) :
    (facialTruncToSubmonoid n (facialTruncGen i) : FacialMonoid) =
      facialGen ⟨i.1 + 1, Nat.succ_pos i.1⟩ := by rfl
/-- `facialTruncToSubmonoid n` is surjective onto `facialSubmonoid n`. -/
theorem facialTruncToSubmonoid_surjective (n : ℕ) :
    Function.Surjective (facialTruncToSubmonoid n) := by
  rintro ⟨y, hy⟩; induction hy using Submonoid.closure_induction with
  | mem _ hz => obtain ⟨i, rfl⟩ := hz; exact ⟨facialTruncGen i, rfl⟩
  | one => exact ⟨1, map_one _⟩
  | mul _ _ _ _ iha ihb =>
    obtain ⟨xa, hxa⟩ := iha; obtain ⟨xb, hxb⟩ := ihb
    exact ⟨xa * xb, by rw [map_mul, hxa, hxb]; rfl⟩

/-! ### Descending Normal Forms and Proof of Truncated Injectivity -/
private def descRule {α : Type*} [LinearOrder α] (pred : α → α) (l r : FreeMonoid α) : Prop :=
  ∃ i j : α, i < j ∧ l = FreeMonoid.of i * FreeMonoid.of j ∧
    r = FreeMonoid.of (pred j) * FreeMonoid.of i
private theorem isChain_ge_iff_isRewriteIrreducible_descRule {α : Type*} [LinearOrder α]
    (pred : α → α) (w : FreeMonoid α) :
    w.toList.IsChain (· ≥ ·) ↔ PaperLib.FreeMonoid.IsRewriteIrreducible (descRule pred) w :=
  isChain_iff_isRewriteIrreducible_of_binary (· ≥ ·)
    (fun _ _ ⟨i, j, hij, hl, _⟩ ↦ ⟨i, j, hl, not_le_of_gt hij⟩)
    (fun a b h ↦ ⟨_, a, b, not_le.mp h, rfl, rfl⟩) w
private theorem isConvergentSystem_descRule {α : Type*} [LinearOrder α] (val : α → ℕ)
    (pred : α → α) (hval : ∀ a b : α, a < b ↔ val a < val b)
    (hpred : ∀ ⦃i j : α⦄, i < j → val (pred j) + 1 = val j) :
    PaperLib.FreeMonoid.IsConvergentSystem (descRule pred) := by
  have hterm : PaperLib.FreeMonoid.IsTerminatingSystem (descRule pred) := by
    rw [PaperLib.FreeMonoid.isTerminatingSystem_iff]
    refine Subrelation.wf (r := InvImage (· < ·) (fun w : FreeMonoid α ↦ (w.toList.map val).sum))
      ?_ (InvImage.wf _ wellFounded_lt)
    rintro v u ⟨p, q, _, _, ⟨i, j, hij, rfl, rfl⟩, rfl, rfl⟩
    change ((p * _ * q).toList.map val).sum < ((p * _ * q).toList.map val).sum
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    have hp := hpred hij; omega
  refine (PaperLib.FreeMonoid.isConvergentSystem_iff_isCriticalPairJoinable hterm).mpr
    (isCriticalPairJoinable_of_binary_det
      (fun _ _ ⟨i, j, _, hl, _⟩ ↦ ⟨i, j, hl⟩)
      (fun _ _ _ ⟨_, _, _, hl₁, hr₁⟩ ⟨_, _, _, hl₂, hr₂⟩ ↦ ?_)
      (fun i j k _ _ ⟨i₁, j₁, hij₁, hl₁, hr₁⟩ ⟨j₂, k₂, hjk₂, hl₂, hr₂⟩ ↦ ?_))
  · obtain ⟨rfl, rfl⟩ := pair_of_inj (hl₁.symm.trans hl₂); exact hr₁.trans hr₂.symm
  · obtain ⟨rfl, rfl⟩ := pair_of_inj hl₁; obtain ⟨rfl, rfl⟩ := pair_of_inj hl₂; subst hr₁ hr₂
    have hvij := (hval i j).mp hij₁; have hvjk := (hval j k).mp hjk₂
    have hvpj := hpred hij₁; have hvpk := hpred hjk₂
    exact ⟨_, rewritesTo_triple_left ⟨i, k, lt_trans hij₁ hjk₂, rfl, rfl⟩
        ⟨pred j, pred k, (hval _ _).mpr (by omega), rfl, rfl⟩,
      rewritesTo_triple_right ⟨i, pred k, (hval _ _).mpr (by omega), rfl, rfl⟩
        ⟨i, j, hij₁, rfl, rfl⟩⟩
private theorem thueEquiv_of_symm_imp {α : Type*} {R S : FreeMonoid α → FreeMonoid α → Prop}
    (hRS : ∀ l r, R l r → S r l) {u v : FreeMonoid α} (h : PaperLib.FreeMonoid.ThueEquiv R u v) :
    PaperLib.FreeMonoid.ThueEquiv S u v := by
  rw [PaperLib.FreeMonoid.thueEquiv_iff_eqvGen] at h ⊢
  induction h with
  | rel _ _ hxy =>
    rcases hxy with ⟨p, q, l, r, hlr, rfl, rfl⟩
    exact .symm _ _ (.rel _ _ ⟨p, q, r, l, hRS l r hlr, rfl, rfl⟩)
  | refl x => exact .refl x
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
private theorem existsUnique_normalForm_of_symm {α : Type*}
    {R D : FreeMonoid α → FreeMonoid α → Prop} (hconv : PaperLib.FreeMonoid.IsConvergentSystem D)
    (hsym : ∀ l r, D l r ↔ R r l) (x : PresentedMonoid R) :
    ∃! w : FreeMonoid α,
      PaperLib.FreeMonoid.IsRewriteIrreducible D w ∧ PresentedMonoid.mk R w = x := by
  have hmk : ∀ u v, PresentedMonoid.mk R u = PresentedMonoid.mk R v ↔
      PaperLib.FreeMonoid.ThueEquiv D u v :=
    fun _ _ ↦ PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv.trans
      ⟨thueEquiv_of_symm_imp fun l r ↦ (hsym r l).mpr,
        thueEquiv_of_symm_imp fun l r ↦ (hsym l r).mp⟩
  refine PresentedMonoid.inductionOn x fun u ↦ ⟨hconv.normalForm u,
    ⟨hconv.isRewriteIrreducible_normalForm u,
      (hmk _ _).mpr
        (PaperLib.FreeMonoid.ThueEquiv.of_rewritesTo (hconv.rewritesTo_normalForm u)).symm⟩,
      fun w ⟨hw, hw_eq⟩ ↦ ?_⟩
  have hnf := hconv.thueEquiv_iff_normalForm_eq.mp ((hmk w u).mp hw_eq)
  rwa [hconv.normalForm_eq_self_of_isRewriteIrreducible hw] at hnf
private def pnatPred (j : ℕ+) : ℕ+ :=
  ⟨max 1 ((j : ℕ) - 1), Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
private theorem pnatPred_val_of_lt {i j : ℕ+} (h : i < j) : (pnatPred j : ℕ) + 1 = (j : ℕ) := by
  have hipos : 1 ≤ (i : ℕ) := i.pos; have hlt : (i : ℕ) < (j : ℕ) := h
  change max 1 ((j : ℕ) - 1) + 1 = (j : ℕ); omega
private theorem descRule_pnatPred_iff {l r : FreeMonoid ℕ+} :
    descRule pnatPred l r ↔ facialRel r l := by
  refine ⟨fun ⟨i, j, hij, hl, hr⟩ ↦ ?_, fun ⟨i, j', hij', hl, hr⟩ ↦ ?_⟩
  · subst hl hr; have hp := pnatPred_val_of_lt hij
    have hij' : i ≤ pnatPred j :=
      (PNat.coe_le_coe _ _).mp (by have : (i : ℕ) < (j : ℕ) := hij; omega)
    exact ⟨i, pnatPred j, hij', rfl,
      by rw [show pnatPred j + 1 = j from PNat.eq (by simp [PNat.add_coe, hp])]⟩
  · subst hl hr; have hlt : i < j' + 1 := lt_of_le_of_lt hij' (PNat.lt_add_right j' 1)
    have hp := pnatPred_val_of_lt hlt; simp only [PNat.add_coe, PNat.one_coe] at hp
    exact ⟨i, j' + 1, hlt, rfl, by rw [show pnatPred (j' + 1) = j' from PNat.eq (by omega)]⟩
private def finPred {n : ℕ} (j : Fin n) : Fin n :=
  ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩
private theorem finPred_val_of_lt {n : ℕ} {i j : Fin n} (h : i < j) :
    (finPred j).1 + 1 = j.1 := by have hlt : i.1 < j.1 := h; change j.1 - 1 + 1 = j.1; omega
private theorem descRule_finPred_iff {n : ℕ} {l r : FreeMonoid (Fin n)} :
    descRule (finPred (n := n)) l r ↔ facialTruncRel n r l := by
  refine ⟨fun ⟨i, j, hij, hl, hr⟩ ↦ ?_, fun ⟨i, j', hj'lt, hij', hl, hr⟩ ↦ ?_⟩
  · subst hl hr; have hp := finPred_val_of_lt hij; have hj'lt : (finPred j).1 + 1 < n := hp ▸ j.2
    exact ⟨i, finPred j, hj'lt, Fin.le_def.mpr (by have : i.1 < j.1 := hij; omega), rfl,
      by rw [show (⟨_, hj'lt⟩ : Fin n) = j from Fin.ext hp]⟩
  · subst hl hr
    exact ⟨i, ⟨j'.1 + 1, hj'lt⟩, Fin.lt_def.mpr (Nat.lt_succ_of_le hij'), rfl,
      by rw [show finPred ⟨j'.1 + 1, hj'lt⟩ = j' from Fin.ext (Nat.add_sub_cancel j'.1 1)]⟩
/-- A word in `FreeMonoid ℕ+` is in **descending normal form** if `i_1 ≥ ⋯ ≥ i_m`. -/
def IsDescendingNormalForm (w : FreeMonoid ℕ+) : Prop := w.toList.IsChain (· ≥ ·)
/-- Unapplied definitional equation for `IsDescendingNormalForm`. -/
theorem isDescendingNormalForm_def (w : FreeMonoid ℕ+) :
    IsDescendingNormalForm w = w.toList.IsChain (· ≥ ·) := by rfl
/-- Characterization of `IsDescendingNormalForm`. -/
@[simp, grind =] theorem isDescendingNormalForm_iff {w : FreeMonoid ℕ+} :
    IsDescendingNormalForm w ↔ w.toList.IsChain (· ≥ ·) := by rfl
/-- Every element of `FacialMonoid` admits a unique descending normal form representative. -/
theorem existsUnique_descendingNormalForm (x : FacialMonoid) :
    ∃! w : FreeMonoid ℕ+, IsDescendingNormalForm w ∧ PresentedMonoid.mk facialRel w = x := by
  simpa only [isDescendingNormalForm_iff, isChain_ge_iff_isRewriteIrreducible_descRule pnatPred]
    using existsUnique_normalForm_of_symm
      (isConvergentSystem_descRule PNat.val pnatPred (fun _ _ ↦ Iff.rfl)
        fun _ _ ↦ pnatPred_val_of_lt) (fun _ _ ↦ descRule_pnatPred_iff) x
/-- A word in `FreeMonoid (Fin n)` is in **truncated descending normal form** (`i_1 ≥ ⋯ ≥ i_m`). -/
def IsTruncDescendingNormalForm {n : ℕ} (w : FreeMonoid (Fin n)) : Prop := w.toList.IsChain (· ≥ ·)
/-- Unapplied definitional equation for `IsTruncDescendingNormalForm`. -/
theorem isTruncDescendingNormalForm_def {n : ℕ} (w : FreeMonoid (Fin n)) :
    IsTruncDescendingNormalForm w = w.toList.IsChain (· ≥ ·) := by rfl
/-- Characterization of `IsTruncDescendingNormalForm`. -/
@[simp, grind =] theorem isTruncDescendingNormalForm_iff {n : ℕ} {w : FreeMonoid (Fin n)} :
    IsTruncDescendingNormalForm w ↔ w.toList.IsChain (· ≥ ·) := by rfl
/-- Every element of `FacialTruncMonoid n` admits a unique truncated descending normal form. -/
theorem existsUnique_truncDescendingNormalForm {n : ℕ} (x : FacialTruncMonoid n) :
    ∃! w : FreeMonoid (Fin n),
      IsTruncDescendingNormalForm w ∧ PresentedMonoid.mk (facialTruncRel n) w = x := by
  simpa only [isTruncDescendingNormalForm_iff,
    isChain_ge_iff_isRewriteIrreducible_descRule (finPred (n := n))] using
    existsUnique_normalForm_of_symm
      (isConvergentSystem_descRule Fin.val (finPred (n := n)) (fun _ _ ↦ Fin.lt_def)
        fun _ _ ↦ finPred_val_of_lt) (fun _ _ ↦ descRule_finPred_iff) x
private def finToPNat (n : ℕ) (i : Fin n) : ℕ+ := ⟨i.1 + 1, Nat.succ_pos i.1⟩
private theorem finToPNat_injective (n : ℕ) : Function.Injective (finToPNat n) := fun _ _ h ↦
  Fin.ext (Nat.succ.inj (congrArg PNat.val h))
private theorem facialTruncToFacial_mk (n : ℕ) (w : FreeMonoid (Fin n)) :
    facialTruncToFacial n (PresentedMonoid.mk (facialTruncRel n) w) =
      PresentedMonoid.mk facialRel (FreeMonoid.map (finToPNat n) w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul i _ ih =>
    simp only [map_mul, ← facialTruncGen_eq_mk_of, facialTruncToFacial_facialTruncGen, ih,
      FreeMonoid.map_of, finToPNat]; rfl
private theorem isDescendingNormalForm_map_finToPNat {n : ℕ} {w : FreeMonoid (Fin n)}
    (hw : IsTruncDescendingNormalForm w) :
    IsDescendingNormalForm (FreeMonoid.map (finToPNat n) w) := by
  rw [isDescendingNormalForm_iff, FreeMonoid.toList_map]; rw [isTruncDescendingNormalForm_iff] at hw
  exact List.isChain_map_of_isChain (R := (· ≥ ·)) (S := (· ≥ ·)) (finToPNat n)
    (fun _ _ hab ↦ (PNat.coe_le_coe _ _).mp (Nat.succ_le_succ hab)) hw
/-- The canonical homomorphism `FacialTruncMonoid n →* FacialMonoid` is injective. -/
theorem facialTruncToFacial_injective (n : ℕ) : Function.Injective (facialTruncToFacial n) := by
  intro x y hxy
  obtain ⟨u, ⟨hu_desc, rfl⟩, _⟩ := existsUnique_truncDescendingNormalForm x
  obtain ⟨v, ⟨hv_desc, rfl⟩, _⟩ := existsUnique_truncDescendingNormalForm y
  rw [facialTruncToFacial_mk, facialTruncToFacial_mk] at hxy
  obtain ⟨_, _, huniq⟩ := existsUnique_descendingNormalForm
    (PresentedMonoid.mk facialRel (FreeMonoid.map (finToPNat n) v))
  have hmap_eq : FreeMonoid.map (finToPNat n) u = FreeMonoid.map (finToPNat n) v :=
    (huniq _ ⟨isDescendingNormalForm_map_finToPNat hu_desc, hxy⟩).trans
      (huniq _ ⟨isDescendingNormalForm_map_finToPNat hv_desc, rfl⟩).symm
  exact congrArg _ (FreeMonoid.ext ((List.map_injective_iff.mpr (finToPNat_injective n))
    (by simpa only [FreeMonoid.toList_map] using congrArg FreeMonoid.toList hmap_eq)))
/-- The canonical homomorphism `FacialTruncMonoid n →* facialSubmonoid n` is injective. -/
theorem facialTruncToSubmonoid_injective (n : ℕ) :
    Function.Injective (facialTruncToSubmonoid n) := fun _ _ hxy ↦
  facialTruncToFacial_injective n (by
    rw [← coe_facialTruncToSubmonoid_apply, ← coe_facialTruncToSubmonoid_apply, hxy])
/-- Canonical monoid isomorphism `FacialTruncMonoid n ≃* facialSubmonoid n` onto `S_n`. -/
noncomputable def facialTruncMulEquivSubmonoid (n : ℕ) :
    FacialTruncMonoid n ≃* facialSubmonoid n :=
  MulEquiv.ofBijective (facialTruncToSubmonoid n)
    ⟨facialTruncToSubmonoid_injective n, facialTruncToSubmonoid_surjective n⟩
/-- Unapplied definitional equation for `facialTruncMulEquivSubmonoid`. -/
theorem facialTruncMulEquivSubmonoid_def (n : ℕ) :
    facialTruncMulEquivSubmonoid n =
      MulEquiv.ofBijective (facialTruncToSubmonoid n)
        ⟨facialTruncToSubmonoid_injective n, facialTruncToSubmonoid_surjective n⟩ := by rfl
/-- Evaluation of `facialTruncMulEquivSubmonoid n` agrees with `facialTruncToSubmonoid n`. -/
@[simp, grind =] theorem facialTruncMulEquivSubmonoid_apply (n : ℕ) (x : FacialTruncMonoid n) :
    facialTruncMulEquivSubmonoid n x = facialTruncToSubmonoid n x := by rfl
/-- Coercion to `FacialMonoid` of `facialTruncMulEquivSubmonoid n` on `facialTruncGen i`. -/
theorem coe_facialTruncMulEquivSubmonoid_facialTruncGen {n : ℕ} (i : Fin n) :
    (facialTruncMulEquivSubmonoid n (facialTruncGen i) : FacialMonoid) =
      facialGen ⟨i.1 + 1, Nat.succ_pos i.1⟩ := by rfl

end Papers.arxiv_2505_21484
