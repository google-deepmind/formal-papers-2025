module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keishi Sando, Hideitsu Hino, "Complex
   non-backtracking matrix for directed graphs", arXiv:2507.12503 (v2),
   https://arxiv.org/abs/2507.12503, DOI: https://doi.org/10.1093/comnet/cnaf012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12503.WalkCounts
public import TauCeti.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Weighted Ihara Zeta Function, Eq. (6), and Jacobi Trace-Log Identity

Formalizes the Section 3.1 weighted Ihara zeta function $z_X(u; \alpha)$ on primitive tailless
non-backtracking cyclic equivalence classes `[C]`, the formal logarithmic-derivative identity
Eq. (6), and the finite-matrix power-series Jacobi trace-log formula establishing
$z_X(u; \alpha)^{-1} = \det(I - u B_\alpha)$ in `PowerSeries ℂ` under standard Lean axioms.

## Main declarations

- **Cycle equivalence classes `[C]`**: `CycleClass`, `CycleClass.mk`, `CycleClass.length`,
  `CycleClass.IsPrimitive`, `CycleClass.IsTaillessNBT`, `CycleClass.rotation`,
  `CycleClass.three_le_length`, `CycleClass.ncard_fiber_eq_length`, `PrimTaillessCycleClass`.
- **Weighted Ihara zeta series**: `weightedZetaInvSeries`, `weightedZetaSeries`,
  `multipliable_weightedZetaInvFactors`, `multipliable_weightedZetaFactors`,
  `weightedZetaSeries_mul_inv`.
- **Logarithmic derivative (Eq. (6))**: `weightedCycleTraceSeries`,
  `X_mul_derivative_weightedZetaInvSeries`, `X_mul_derivative_weightedZetaSeries`.
- **Jacobi trace-log & determinant identity**: `X_mul_derivative_det_one_sub_X_smul`,
  `weightedZetaInvSeries_eq_det`, `weightedZetaSeries_mul_det_eq_one`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v2`, `main.tex`
  (Section 3.1, lines 401–484).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function
open scoped Matrix Polynomial PowerSeries.WithPiTopology

/-! ### 1. Cycle Equivalence Classes `[C]` -/

section CycleClasses

/-- Cyclic shift equivalence classes `[C]` of closed walks in a simple graph `H`. -/
@[expose] def CycleClass {V : Type*} (H : SimpleGraph V) :=
  Quotient (ClosedWalk.instSetoidClosedWalk H)

namespace CycleClass

variable {V : Type*} {H : SimpleGraph V}

/-- Canonical quotient map `C ↦ [C]` into `CycleClass H`. -/
@[expose] def mk (C : ClosedWalk H) : CycleClass H :=
  Quotient.mk (ClosedWalk.instSetoidClosedWalk H) C

@[simp] theorem mk_eq_iff {C₁ C₂ : ClosedWalk H} :
    mk C₁ = mk C₂ ↔ C₁.IsCyclicEquiv C₂ :=
  Quotient.eq

/-- Induction principle for `CycleClass H`. -/
theorem ind {motive : CycleClass H → Prop} (h : ∀ C, motive (mk C))
    (c : CycleClass H) : motive c :=
  Quotient.ind h c

/-- Representative closed walk in the equivalence class `c : CycleClass H`. -/
noncomputable def rep (c : CycleClass H) : ClosedWalk H :=
  Quotient.out c

@[simp] theorem mk_rep (c : CycleClass H) : mk c.rep = c :=
  Quotient.out_eq c

/-- Common walk length `|C|` of a cyclic equivalence class `c : CycleClass H`. -/
def length (c : CycleClass H) : ℕ :=
  Quotient.lift (fun C : ClosedWalk H ↦ C.walk.length)
    (fun C₁ _ h ↦ by
      obtain ⟨s, rfl⟩ := ClosedWalk.isCyclicEquiv_iff.mp h
      simp) c

lemma length_def (C : ClosedWalk H) : (mk C).length = C.walk.length := by rfl

@[simp, grind =] theorem length_mk (C : ClosedWalk H) : (mk C).length = C.walk.length := by rfl

/-- Primitivity of a cyclic equivalence class `[C]`. -/
def IsPrimitive (c : CycleClass H) : Prop :=
  Quotient.lift (fun C : ClosedWalk H ↦ IsPrimitiveClosedWalk C.walk)
    (fun C₁ _ h ↦ by
      obtain ⟨s, rfl⟩ := ClosedWalk.isCyclicEquiv_iff.mp h
      exact propext (ClosedWalk.isPrimitiveClosedWalk_rotate_iff C₁ s).symm) c

lemma isPrimitive_def (C : ClosedWalk H) :
    (mk C).IsPrimitive = IsPrimitiveClosedWalk C.walk := by rfl

@[simp, grind =] theorem isPrimitive_mk (C : ClosedWalk H) :
    (mk C).IsPrimitive ↔ IsPrimitiveClosedWalk C.walk := by rfl

/-- Tailless non-backtracking property of a cyclic equivalence class `[C]`. -/
def IsTaillessNBT (c : CycleClass H) : Prop :=
  Quotient.lift (fun C : ClosedWalk H ↦ Papers.arxiv_2507_12503.IsTaillessNBT C.walk)
    (fun C₁ _ h ↦ by
      obtain ⟨s, rfl⟩ := ClosedWalk.isCyclicEquiv_iff.mp h
      exact propext (ClosedWalk.isTaillessNBT_rotate_iff C₁ s).symm) c

lemma isTaillessNBT_def (C : ClosedWalk H) :
    (mk C).IsTaillessNBT = Papers.arxiv_2507_12503.IsTaillessNBT C.walk := by rfl

@[simp, grind =] theorem isTaillessNBT_mk (C : ClosedWalk H) :
    (mk C).IsTaillessNBT ↔ Papers.arxiv_2507_12503.IsTaillessNBT C.walk := by rfl

/-- Modular walk rotation `r(C) ∈ ZMod R` of a cyclic equivalence class `c`. -/
noncomputable def rotation (G : Digraph V) (R : ℕ) (c : CycleClass G.toSimpleGraphInclusive) :
    ZMod R :=
  Quotient.lift (fun C : ClosedWalk G.toSimpleGraphInclusive ↦ walkRotation G R C.walk)
    (fun _ _ h ↦ walkRotation_eq_of_isCyclicEquiv G R h) c

lemma rotation_def (G : Digraph V) (R : ℕ) (C : ClosedWalk G.toSimpleGraphInclusive) :
    (mk C).rotation G R = walkRotation G R C.walk := by rfl

@[simp, grind =] theorem rotation_mk (G : Digraph V) (R : ℕ)
    (C : ClosedWalk G.toSimpleGraphInclusive) :
    (mk C).rotation G R = walkRotation G R C.walk := by rfl

/-- Every tailless non-backtracking cycle class has length at least `3`. -/
theorem three_le_length {c : CycleClass H} (hc : c.IsTaillessNBT) : 3 ≤ c.length := by
  induction c using CycleClass.ind with | h C =>
  exact ((isTaillessNBT_mk C).mp hc).three_le_length

/-- Every primitive cycle class has positive length. -/
theorem length_pos_of_isPrimitive {c : CycleClass H} (hc : c.IsPrimitive) : 0 < c.length := by
  induction c using CycleClass.ind with | h C =>
  exact ((isPrimitiveClosedWalk_iff).mp ((isPrimitive_mk C).mp hc)).1

/-- Finiteness of the cyclic equivalence class `{C | mk C = c}` for a primitive class `c`. -/
theorem finite_fiber {c : CycleClass H} (hc : c.IsPrimitive) :
    {C : ClosedWalk H | mk C = c}.Finite := by
  induction c using CycleClass.ind with | h C =>
  have hset : {C' : ClosedWalk H | mk C' = mk C} =
      {C' : ClosedWalk H | C.IsCyclicEquiv C'} := by
    ext C'; exact mk_eq_iff.trans ⟨ClosedWalk.IsCyclicEquiv.symm, ClosedWalk.IsCyclicEquiv.symm⟩
  have hlen : 0 < C.walk.length := length_pos_of_isPrimitive hc
  have hrange : {C' : ClosedWalk H | C.IsCyclicEquiv C'} =
      Set.range (fun s : Fin C.walk.length ↦ C.rotate s.1) := by
    ext C'; constructor
    · intro h
      obtain ⟨s, rfl⟩ := ClosedWalk.isCyclicEquiv_iff.mp h
      exact ⟨⟨s % C.walk.length, Nat.mod_lt s hlen⟩, C.rotate_mod_length s⟩
    · rintro ⟨s, rfl⟩; exact ClosedWalk.isCyclicEquiv_iff.mpr ⟨s.1, rfl⟩
  rw [hset, hrange]
  exact Set.finite_range _

/-- Exact cardinality `#[C] = |C|` of the cyclic equivalence fiber over a primitive class `c`. -/
theorem ncard_fiber_eq_length {c : CycleClass H} (hc : c.IsPrimitive) :
    {C : ClosedWalk H | mk C = c}.ncard = c.length := by
  induction c using CycleClass.ind with | h C =>
  have hset : {C' : ClosedWalk H | mk C' = mk C} =
      {C' : ClosedWalk H | C.IsCyclicEquiv C'} := by
    ext C'; exact mk_eq_iff.trans ⟨ClosedWalk.IsCyclicEquiv.symm, ClosedWalk.IsCyclicEquiv.symm⟩
  rw [hset]
  exact ClosedWalk.ncard_isCyclicEquiv_eq_length ((isPrimitive_mk C).mp hc)

end CycleClass

/-- Primitive tailless non-backtracking cyclic equivalence classes `[C]` of a digraph `G`. -/
abbrev PrimTaillessCycleClass {V : Type*} (G : Digraph V) :=
  {c : CycleClass G.toSimpleGraphInclusive // c.IsPrimitive ∧ c.IsTaillessNBT}

namespace PrimTaillessCycleClass

variable {V : Type*} {G : Digraph V}

/-- Every primitive tailless non-backtracking cycle class has length at least `3`. -/
theorem three_le_length (c : PrimTaillessCycleClass G) : 3 ≤ c.1.length :=
  c.1.three_le_length c.2.2

/-- Every primitive tailless non-backtracking cycle class has positive length. -/
theorem length_pos (c : PrimTaillessCycleClass G) : 0 < c.1.length :=
  lt_of_lt_of_le (by omega) c.three_le_length

/-- Positive length of `c : PrimTaillessCycleClass G` bundled as `ℕ+`. -/
def posLength (c : PrimTaillessCycleClass G) : ℕ+ :=
  ⟨c.1.length, c.length_pos⟩

@[simp] theorem coe_posLength (c : PrimTaillessCycleClass G) :
    (c.posLength : ℕ) = c.1.length := by rfl

private lemma closedWalk_getVert_inj {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective
      (fun C : {C : ClosedWalk H // C.walk.length = k} ↦
        fun i : Fin k ↦ C.1.walk.getVert i.1) := by
  rintro ⟨⟨u₁, W₁⟩, h₁⟩ ⟨⟨u₂, W₂⟩, h₂⟩ heq
  dsimp only at h₁ h₂
  have hbase : u₁ = u₂ := by
    have h0 := congr_fun heq ⟨0, hk⟩
    simpa using h0
  subst hbase
  congr 1
  simp only [ClosedWalk.mk.injEq, heq_eq_eq, true_and]
  apply SimpleGraph.Walk.support_injective
  refine List.ext_getElem (by simp [h₁, h₂]) fun j hj₁ hj₂ ↦ ?_
  rw [SimpleGraph.Walk.length_support, h₁] at hj₁
  rw [SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.support_getElem_eq_getVert]
  by_cases hjk : j < k
  · exact congr_fun heq ⟨j, hjk⟩
  · have hjeq : j = k := by omega
    subst hjeq
    have hw₁ : W₁.getVert j = u₁ := by rw [← h₁, W₁.getVert_length]
    have hw₂ : W₂.getVert j = u₁ := by rw [← h₂, W₂.getVert_length]
    rw [hw₁, hw₂]

/-- On a finite vertex set, `{c : PrimTaillessCycleClass G | c.1.length = k}` is finite. -/
theorem finite_length_eq [Finite V] (G : Digraph V) (k : ℕ) :
    {c : PrimTaillessCycleClass G | c.1.length = k}.Finite := by
  by_cases hk : k = 0
  · subst hk
    have hemp : {c : PrimTaillessCycleClass G | c.1.length = 0} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := c.length_pos; omega
    rw [hemp]; exact Set.finite_empty
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    let f : {c : PrimTaillessCycleClass G // c.1.length = k} → (Fin k → V) :=
      fun c i ↦ c.1.1.rep.walk.getVert i.1
    have hf_inj : Function.Injective f := by
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hfeq
      have hlen₁ : c₁.1.rep.walk.length = k :=
        (CycleClass.length_mk _).symm.trans ((congrArg CycleClass.length c₁.1.mk_rep).trans hc₁)
      have hlen₂ : c₂.1.rep.walk.length = k :=
        (CycleClass.length_mk _).symm.trans ((congrArg CycleClass.length c₂.1.mk_rep).trans hc₂)
      have hout : (⟨c₁.1.rep, hlen₁⟩ : {C : ClosedWalk G.toSimpleGraphInclusive //
          C.walk.length = k}) = ⟨c₂.1.rep, hlen₂⟩ :=
        closedWalk_getVert_inj hk1 hfeq
      have hcw : c₁.1.rep = c₂.1.rep := congrArg Subtype.val hout
      have hc12 : c₁.1 = c₂.1 := by
        rw [← c₁.1.mk_rep, ← c₂.1.mk_rep, hcw]
      exact Subtype.ext (Subtype.ext hc12)
    have : Finite {c : PrimTaillessCycleClass G // c.1.length = k} :=
      Finite.of_injective f hf_inj
    exact Set.toFinite _

/-- On a finite vertex set, at most `|V| ^ k` primitive tailless cycle classes have length `k`. -/
theorem ncard_length_eq_le [Fintype V] (G : Digraph V) (k : ℕ) :
    {c : PrimTaillessCycleClass G | c.1.length = k}.ncard ≤ (Fintype.card V) ^ k := by
  by_cases hk : k = 0
  · subst hk
    have hemp : {c : PrimTaillessCycleClass G | c.1.length = 0} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := c.length_pos; omega
    rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    let f : {c : PrimTaillessCycleClass G // c.1.length = k} → (Fin k → V) :=
      fun c i ↦ c.1.1.rep.walk.getVert i.1
    have hf_inj : Function.Injective f := by
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hfeq
      have hlen₁ : c₁.1.rep.walk.length = k :=
        (CycleClass.length_mk _).symm.trans ((congrArg CycleClass.length c₁.1.mk_rep).trans hc₁)
      have hlen₂ : c₂.1.rep.walk.length = k :=
        (CycleClass.length_mk _).symm.trans ((congrArg CycleClass.length c₂.1.mk_rep).trans hc₂)
      have hout : (⟨c₁.1.rep, hlen₁⟩ : {C : ClosedWalk G.toSimpleGraphInclusive //
          C.walk.length = k}) = ⟨c₂.1.rep, hlen₂⟩ :=
        closedWalk_getVert_inj hk1 hfeq
      have hcw : c₁.1.rep = c₂.1.rep := congrArg Subtype.val hout
      have hc12 : c₁.1 = c₂.1 := by
        rw [← c₁.1.mk_rep, ← c₂.1.mk_rep, hcw]
      exact Subtype.ext (Subtype.ext hc12)
    rw [← Nat.card_coe_set_eq]
    calc Nat.card {c : PrimTaillessCycleClass G | c.1.length = k}
        ≤ Nat.card (Fin k → V) := Nat.card_le_card_of_injective f hf_inj
      _ = (Fintype.card V) ^ k := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Finiteness of `{c : PrimTaillessCycleClass G | c.1.length ≤ n}` for every `n : ℕ`. -/
theorem finite_length_le [Finite V] (G : Digraph V) (n : ℕ) :
    {c : PrimTaillessCycleClass G | c.1.length ≤ n}.Finite := by
  have hunion : {c : PrimTaillessCycleClass G | c.1.length ≤ n} =
      ⋃ k ∈ (Finset.range (n + 1) : Set ℕ), {c : PrimTaillessCycleClass G | c.1.length = k} := by
    ext c; simp
  rw [hunion]
  exact (Finset.finite_toSet _).biUnion fun k _ ↦ finite_length_eq G k

end PrimTaillessCycleClass

end CycleClasses

/-! ### 2. Weighted Ihara Zeta Formal Power Series $z_X(u; \alpha)$ -/

section FormalZetaSeries

/-- Reciprocal weighted Ihara zeta formal power series
$z_X(u; \alpha)^{-1} = \prod_{[C]} (1 - \alpha^{r(C)} u^{|C|})$ in `PowerSeries ℂ`. -/
noncomputable def weightedZetaInvSeries {V : Type*} (G : Digraph V) (R : ℕ) (α : ℂ) :
    PowerSeries ℂ :=
  ∏' c : PrimTaillessCycleClass G,
    (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length)

lemma weightedZetaInvSeries_def {V : Type*} (G : Digraph V) (R : ℕ) (α : ℂ) :
    weightedZetaInvSeries G R α =
      ∏' c : PrimTaillessCycleClass G,
        (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length) := by rfl

/-- Weighted Ihara zeta formal power series
$z_X(u; \alpha) = \prod_{[C]} (1 - \alpha^{r(C)} u^{|C|})^{-1}$ in `PowerSeries ℂ`. -/
noncomputable def weightedZetaSeries {V : Type*} (G : Digraph V) (R : ℕ) (α : ℂ) :
    PowerSeries ℂ :=
  ∏' c : PrimTaillessCycleClass G,
    PowerSeries.expand c.1.length c.length_pos.ne'
      (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val))

lemma weightedZetaSeries_def {V : Type*} (G : Digraph V) (R : ℕ) (α : ℂ) :
    weightedZetaSeries G R α =
      ∏' c : PrimTaillessCycleClass G,
        PowerSeries.expand c.1.length c.length_pos.ne'
          (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val)) := by rfl

private lemma invFactor_eq_expand {V : Type*} (G : Digraph V) (R : ℕ) (α : ℂ)
    (c : PrimTaillessCycleClass G) :
    (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length) =
      PowerSeries.expand (c.posLength : ℕ) c.posLength.ne_zero
        (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X) := by
  simp [PrimTaillessCycleClass.posLength, map_sub, map_mul, PowerSeries.expand_C,
    PowerSeries.expand_X]

private lemma zetaFactor_eq_expand {V : Type*} (G : Digraph V) (R : ℕ) (α : ℂ)
    (c : PrimTaillessCycleClass G) :
    PowerSeries.expand c.1.length c.length_pos.ne'
        (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val)) =
      PowerSeries.expand (c.posLength : ℕ) c.posLength.ne_zero
        (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val)) := rfl

private lemma geomSeries_mul_one_sub (a : ℂ) :
    (PowerSeries.mk fun k ↦ a ^ k) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), PowerSeries.coeff_mk]
    rw [← mul_assoc, mul_comm (PowerSeries.mk fun k ↦ a ^ k) (PowerSeries.C a),
      mul_assoc, PowerSeries.coeff_C_mul, mul_comm (PowerSeries.mk fun k ↦ a ^ k) PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    ring

/-- Multipliability of the reciprocal Euler factors `(1 - α^{r(C)} X^{|C|})` in `PowerSeries ℂ`. -/
theorem multipliable_weightedZetaInvFactors {V : Type*} [Finite V] (G : Digraph V) (R : ℕ)
    (α : ℂ) :
    Multipliable fun c : PrimTaillessCycleClass G ↦
      (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length) := by
  have hm : Multipliable fun c : PrimTaillessCycleClass G ↦
      PowerSeries.expand (c.posLength : ℕ) c.posLength.ne_zero
        (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X) :=
    PowerSeries.multipliable_expand (m := PrimTaillessCycleClass.posLength)
      (fun n ↦ PrimTaillessCycleClass.finite_length_le G n) (fun _ ↦ by simp)
  exact hm.congr fun c ↦ (invFactor_eq_expand G R α c).symm

/-- Convergence of the reciprocal Euler product to `weightedZetaInvSeries G R α`. -/
theorem hasProd_weightedZetaInvSeries {V : Type*} [Finite V] (G : Digraph V) (R : ℕ) (α : ℂ) :
    HasProd (fun c : PrimTaillessCycleClass G ↦
      (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length))
      (weightedZetaInvSeries G R α) :=
  (multipliable_weightedZetaInvFactors G R α).hasProd

/-- Multipliability of the Euler factors `(1 - α^{r(C)} X^{|C|})^{-1}` in `PowerSeries ℂ`. -/
theorem multipliable_weightedZetaFactors {V : Type*} [Finite V] (G : Digraph V) (R : ℕ)
    (α : ℂ) :
    Multipliable fun c : PrimTaillessCycleClass G ↦
      PowerSeries.expand c.1.length c.length_pos.ne'
        (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val)) :=
  PowerSeries.multipliable_expand (m := PrimTaillessCycleClass.posLength)
    (fun n ↦ PrimTaillessCycleClass.finite_length_le G n) (fun _ ↦ by simp)

/-- Convergence of the Euler product to `weightedZetaSeries G R α`. -/
theorem hasProd_weightedZetaSeries {V : Type*} [Finite V] (G : Digraph V) (R : ℕ) (α : ℂ) :
    HasProd (fun c : PrimTaillessCycleClass G ↦
      PowerSeries.expand c.1.length c.length_pos.ne'
        (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val)))
      (weightedZetaSeries G R α) :=
  (multipliable_weightedZetaFactors G R α).hasProd

@[simp] theorem constantCoeff_weightedZetaInvSeries {V : Type*} [Finite V] (G : Digraph V)
    (R : ℕ) (α : ℂ) : PowerSeries.constantCoeff (weightedZetaInvSeries G R α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, weightedZetaInvSeries_def]
  have h1 : (∏' c : PrimTaillessCycleClass G,
      (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length)) =
      ∏' c : PrimTaillessCycleClass G,
        PowerSeries.expand (c.posLength : ℕ) c.posLength.ne_zero
          (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X) := by
    congr 1; funext c; exact invFactor_eq_expand G R α c
  rw [h1, PowerSeries.coeff_tprod_expand (m := PrimTaillessCycleClass.posLength)
    (fun n ↦ PrimTaillessCycleClass.finite_length_le G n) (fun _ ↦ by simp) (s := ∅)
    fun c hc ↦ absurd hc (by have := c.length_pos; simp [PrimTaillessCycleClass.posLength]; omega)]
  simp

@[simp] theorem constantCoeff_weightedZetaSeries {V : Type*} [Finite V] (G : Digraph V)
    (R : ℕ) (α : ℂ) : PowerSeries.constantCoeff (weightedZetaSeries G R α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, weightedZetaSeries_def]
  have h1 : (∏' c : PrimTaillessCycleClass G,
      PowerSeries.expand c.1.length c.length_pos.ne'
        (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val))) =
      ∏' c : PrimTaillessCycleClass G,
        PowerSeries.expand (c.posLength : ℕ) c.posLength.ne_zero
          (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val)) := rfl
  rw [h1, PowerSeries.coeff_tprod_expand (m := PrimTaillessCycleClass.posLength)
    (fun n ↦ PrimTaillessCycleClass.finite_length_le G n) (fun _ ↦ by simp) (s := ∅)
    fun c hc ↦ absurd hc (by have := c.length_pos; simp [PrimTaillessCycleClass.posLength]; omega)]
  simp

/-- Formal inverse identity $z_X(u; \alpha) \cdot z_X(u; \alpha)^{-1} = 1$ in `PowerSeries ℂ`. -/
theorem weightedZetaSeries_mul_inv {V : Type*} [Finite V] (G : Digraph V) (R : ℕ) (α : ℂ) :
    weightedZetaSeries G R α * weightedZetaInvSeries G R α = 1 := by
  have hmul : HasProd (fun c : PrimTaillessCycleClass G ↦
      PowerSeries.expand c.1.length c.length_pos.ne'
        (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val)) *
      (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length))
      (weightedZetaSeries G R α * weightedZetaInvSeries G R α) :=
    (hasProd_weightedZetaSeries G R α).mul (hasProd_weightedZetaInvSeries G R α)
  have hone : (fun c : PrimTaillessCycleClass G ↦
      PowerSeries.expand c.1.length c.length_pos.ne'
        (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val)) *
      (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length)) =
      fun _ ↦ (1 : PowerSeries ℂ) := by
    funext c
    rw [zetaFactor_eq_expand, invFactor_eq_expand G R α c, ← map_mul]
    have hmk : (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val)) =
        PowerSeries.mk fun k ↦ (α ^ (c.1.rotation G R).val) ^ k := by
      ext k; simp [pow_mul']
    rw [hmk, geomSeries_mul_one_sub, map_one]
  rw [hone] at hmul
  exact hmul.unique hasProd_one

/-- Formal inverse identity $z_X(u; \alpha)^{-1} \cdot z_X(u; \alpha) = 1$ in `PowerSeries ℂ`. -/
theorem weightedZetaInvSeries_mul_zeta {V : Type*} [Finite V] (G : Digraph V) (R : ℕ) (α : ℂ) :
    weightedZetaInvSeries G R α * weightedZetaSeries G R α = 1 := by
  rw [mul_comm, weightedZetaSeries_mul_inv]

end FormalZetaSeries

/-! ### 3. Logarithmic Derivative Formula (Eq. (6)) -/

section EqFive

private lemma pow_zmod_mul_val {R : ℕ} [NeZero R] {α : ℂ} (hR : α ^ R = 1)
    (k : ℕ) (r : ZMod R) :
    α ^ ((k : ZMod R) * r).val = α ^ (k * r.val) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, pow_zmod_val_add hR, ih, Nat.succ_mul,
      pow_add]

/-- Generating series $\sum_{k \ge 1} \sum_{r=0}^{R-1} \alpha^r n_{(k, r)} u^k$ of Eq. (6). -/
noncomputable def weightedCycleTraceSeries {V : Type*} [Fintype V] (G : Digraph V) (R : ℕ)
    [NeZero R] (α : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦
    if k = 0 then 0 else ∑ r : ZMod R, α ^ r.val * (taillessNBTCycleCount G R k r : ℂ)

lemma weightedCycleTraceSeries_def {V : Type*} [Fintype V] (G : Digraph V) (R : ℕ) [NeZero R]
    (α : ℂ) :
    weightedCycleTraceSeries G R α = PowerSeries.mk fun k ↦
      if k = 0 then 0 else ∑ r : ZMod R, α ^ r.val * (taillessNBTCycleCount G R k r : ℂ) := by
  rfl

@[simp] theorem constantCoeff_weightedCycleTraceSeries {V : Type*} [Fintype V] (G : Digraph V)
    (R : ℕ) [NeZero R] (α : ℂ) :
    PowerSeries.constantCoeff (weightedCycleTraceSeries G R α) = 0 := by
  simp [weightedCycleTraceSeries_def]

@[simp] theorem coeff_weightedCycleTraceSeries_succ {V : Type*} [Fintype V] (G : Digraph V)
    (R : ℕ) [NeZero R] (α : ℂ) (k : ℕ) :
    PowerSeries.coeff (k + 1) (weightedCycleTraceSeries G R α) =
      ∑ r : ZMod R, α ^ r.val * (taillessNBTCycleCount G R (k + 1) r : ℂ) := by
  simp [weightedCycleTraceSeries_def]

theorem coeff_weightedCycleTraceSeries_of_lt_three {V : Type*} [Fintype V] (G : Digraph V)
    (R : ℕ) [NeZero R] (α : ℂ) {k : ℕ} (hk : k < 3) :
    PowerSeries.coeff k (weightedCycleTraceSeries G R α) = 0 := by
  rw [weightedCycleTraceSeries_def, PowerSeries.coeff_mk]
  split_ifs with h0
  · rfl
  · simp [taillessNBTCycleCount_eq_zero_of_lt_three G R hk]

private lemma finite_closedWalk_length_eq {V : Type*} [Finite V] (H : SimpleGraph V) (k : ℕ) :
    {C : ClosedWalk H | C.walk.length = k}.Finite := by
  have := Fintype.ofFinite V
  let S : Set (ClosedWalk H) := {C : ClosedWalk H | C.walk.length = k}
  have heq : S = Set.range (fun x : Σ u : V, walkFinsetOfLength H k u u ↦
      (⟨x.1, x.2.1⟩ : ClosedWalk H)) := by
    ext C; simp only [S, Set.mem_ofPred_eq, Set.mem_range, Sigma.exists, Subtype.exists,
      mem_walkFinsetOfLength]
    exact ⟨fun hl ↦ ⟨C.base, C.walk, hl, rfl⟩, fun ⟨_, _, hl, hC⟩ ↦ by subst hC; exact hl⟩
  change S.Finite
  rw [heq]; exact Set.finite_range _

/-- Combinatorial cycle-class decomposition of the Eq. (6) trace sum for `1 ≤ n`:
$\sum_{r=0}^{R-1} \alpha^r n_{(n, r)} = \sum_{[C]: |C| \mid n} |C| \alpha^{(n / |C|) r(C)}$. -/
theorem weightedCycleTraceCoeff_eq_sum_primTaillessCycleClass {V : Type*} [Fintype V]
    (G : Digraph V) (R : ℕ) [NeZero R] {α : ℂ} (hR : α ^ R = 1) {n : ℕ} (hn : 1 ≤ n) :
    (∑ r : ZMod R, α ^ r.val * (taillessNBTCycleCount G R n r : ℂ)) =
      ∑ c ∈ ((PrimTaillessCycleClass.finite_length_le G n).subset
        (t := {c : PrimTaillessCycleClass G | c.1.length ∣ n})
        fun _ hc ↦ Nat.le_of_dvd hn hc).toFinset,
        (c.1.length : ℂ) * α ^ ((n / c.1.length) * (c.1.rotation G R).val) := by
  classical
  let H := G.toSimpleGraphInclusive
  let allCyc : Finset (ClosedWalk H) :=
    ((finite_closedWalk_length_eq H n).subset
      (t := {C : ClosedWalk H | C.walk.length = n ∧ IsTaillessNBT C.walk})
      fun _ hC ↦ hC.1).toFinset
  have hmem_allCyc : ∀ C : ClosedWalk H,
      C ∈ allCyc ↔ C.walk.length = n ∧ IsTaillessNBT C.walk := fun C ↦ by
    simp [allCyc]
  have hstep1 : (∑ r : ZMod R, α ^ r.val * (taillessNBTCycleCount G R n r : ℂ)) =
      ∑ C ∈ allCyc, α ^ (walkRotation G R C.walk).val := by
    have hcount : ∀ r : ZMod R,
        (taillessNBTCycleCount G R n r : ℂ) =
          (#(allCyc.filter fun C ↦ walkRotation G R C.walk = r) : ℂ) := by
      intro r
      rw [taillessNBTCycleCount_def]
      have hcard_u : ∀ u : V,
          {W : H.Walk u u | W.length = n ∧ IsTaillessNBT W ∧ walkRotation G R W = r}.ncard =
            #(allCyc.filter fun C ↦ C.base = u ∧ walkRotation G R C.walk = r) := by
        intro u
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_congr (fun W _ ↦ ⟨u, W⟩) (fun W hW ↦ ?_)
          (fun W₁ _ W₂ _ h ↦ ?_) (fun C hC ↦ ?_)
        · simp only [Set.mem_ofPred_eq] at hW
          simp only [Finset.mem_coe, Finset.mem_filter, hmem_allCyc]
          exact ⟨⟨hW.1, hW.2.1⟩, trivial, hW.2.2⟩
        · simpa using h
        · simp only [Finset.mem_coe, Finset.mem_filter, hmem_allCyc] at hC
          rcases C with ⟨u', W⟩; dsimp only at hC
          have hu' : u' = u := hC.2.1; subst hu'
          exact ⟨W, ⟨hC.1.1, hC.1.2, hC.2.2⟩, rfl⟩
      rw [Finset.sum_congr rfl fun u _ ↦ hcard_u u]
      congr 1
      rw [Finset.card_eq_sum_card_fiberwise
        (s := allCyc.filter fun C ↦ walkRotation G R C.walk = r)
        (f := ClosedWalk.base) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1; ext C; simp only [Finset.mem_filter]; tauto
    simp_rw [hcount]
    have hrhs : (∑ r : ZMod R, α ^ r.val *
        (#(allCyc.filter fun C ↦ walkRotation G R C.walk = r) : ℂ)) =
        ∑ r : ZMod R, ∑ C ∈ allCyc.filter (fun C ↦ walkRotation G R C.walk = r),
          α ^ (walkRotation G R C.walk).val := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_congr rfl fun C hC ↦ by rw [(Finset.mem_filter.mp hC).2],
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hrhs]
    exact Finset.sum_fiberwise_of_maps_to (fun C _ ↦ Finset.mem_univ _) _
  rw [hstep1]
  let S_n : Finset (PrimTaillessCycleClass G) :=
    ((PrimTaillessCycleClass.finite_length_le G n).subset
      (t := {c : PrimTaillessCycleClass G | c.1.length ∣ n})
      fun _ hc ↦ Nat.le_of_dvd hn hc).toFinset
  have hmem_Sn : ∀ c : PrimTaillessCycleClass G, c ∈ S_n ↔ c.1.length ∣ n := fun c ↦ by
    simp [S_n]
  let F : PrimTaillessCycleClass G → Finset (ClosedWalk H) :=
    fun c ↦ (CycleClass.finite_fiber c.2.1).toFinset
  have hmem_F : ∀ c (D : ClosedWalk H),
      D ∈ F c ↔ CycleClass.mk D = c.1 := fun c D ↦ by
    dsimp only [F]; rw [Set.Finite.mem_toFinset]; rfl
  have hstep2 : (∑ C ∈ allCyc, α ^ (walkRotation G R C.walk).val) =
      ∑ x ∈ S_n.sigma F, α ^ (walkRotation G R (iterPow x.2.walk (n / x.1.1.length))).val := by
    symm
    refine Finset.sum_bij (fun x _ ↦ (⟨x.2.base, iterPow x.2.walk (n / x.1.1.length)⟩ :
        ClosedWalk H)) (fun ⟨c, D⟩ hx ↦ ?_) (fun ⟨c₁, D₁⟩ h₁ ⟨c₂, D₂⟩ h₂ heq ↦ ?_)
      (fun C hC ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨hc, hD⟩ := Finset.mem_sigma.mp hx
      rw [hmem_Sn] at hc; rw [hmem_F] at hD
      have hlenD : D.walk.length = c.1.length := by
        simpa [CycleClass.length_mk] using congrArg CycleClass.length hD
      have hdiv_pos : 1 ≤ n / c.1.length := Nat.div_pos (Nat.le_of_dvd hn hc) c.length_pos
      have htailD : IsTaillessNBT D.walk :=
        (CycleClass.isTaillessNBT_mk D).mp (hD ▸ c.2.2)
      rw [hmem_allCyc]
      refine ⟨?_, (isTaillessNBT_iterPow_iff hdiv_pos).mpr htailD⟩
      rw [length_iterPow, hlenD, Nat.div_mul_cancel hc]
    · obtain ⟨hc₁, hD₁⟩ := Finset.mem_sigma.mp h₁
      obtain ⟨hc₂, hD₂⟩ := Finset.mem_sigma.mp h₂
      rw [hmem_Sn] at hc₁ hc₂; rw [hmem_F] at hD₁ hD₂
      rcases D₁ with ⟨u, W₁⟩; rcases D₂ with ⟨u', W₂⟩
      have hbase : u = u' := congrArg ClosedWalk.base heq
      subst hbase
      have hpow_eq : iterPow W₁ (n / c₁.1.length) = iterPow W₂ (n / c₂.1.length) := by
        simpa using heq
      have hlen₁ : W₁.length = c₁.1.length := by
        simpa [CycleClass.length_mk] using congrArg CycleClass.length hD₁
      have hlen₂ : W₂.length = c₂.1.length := by
        simpa [CycleClass.length_mk] using congrArg CycleClass.length hD₂
      have hdiv₁ : 1 ≤ n / c₁.1.length := Nat.div_pos (Nat.le_of_dvd hn hc₁) c₁.length_pos
      have hdiv₂ : 1 ≤ n / c₂.1.length := Nat.div_pos (Nat.le_of_dvd hn hc₂) c₂.length_pos
      have hprim₁ : IsPrimitiveClosedWalk W₁ := (CycleClass.isPrimitive_mk _).mp (hD₁ ▸ c₁.2.1)
      have hprim₂ : IsPrimitiveClosedWalk W₂ := (CycleClass.isPrimitive_mk _).mp (hD₂ ▸ c₂.2.1)
      have hlen_pow : 1 ≤ (iterPow W₁ (n / c₁.1.length)).length := by
        rw [length_iterPow, hlen₁, Nat.div_mul_cancel hc₁]; exact hn
      have huniq : ((W₁, n / c₁.1.length) : H.Walk u u × ℕ) = (W₂, n / c₂.1.length) :=
        (existsUnique_isPrimitiveClosedWalk_iterPow hlen_pow).unique
          ⟨hdiv₁, hprim₁, rfl⟩ ⟨hdiv₂, hprim₂, hpow_eq⟩
      have hW : W₁ = W₂ := congrArg Prod.fst huniq
      subst hW
      have hc_eq : c₁ = c₂ := Subtype.ext (hD₁.symm.trans hD₂)
      subst hc_eq; rfl
    · rw [hmem_allCyc] at hC
      have hC_pos : 1 ≤ C.walk.length := hC.1 ▸ hn
      obtain ⟨C₀, k, hk, hprim, hpow⟩ := exists_isPrimitiveClosedWalk_iterPow hC_pos
      have htail : IsTaillessNBT C₀ := (isTaillessNBT_iterPow_iff hk).mp (hpow ▸ hC.2)
      let D : ClosedWalk H := ⟨C.base, C₀⟩
      let c : PrimTaillessCycleClass G := ⟨CycleClass.mk D, hprim, htail⟩
      have hdiv : c.1.length ∣ n := ⟨k, by
        have hlen := congrArg SimpleGraph.Walk.length hpow
        rw [hC.1, length_iterPow, mul_comm] at hlen; exact hlen⟩
      have hk_eq : n / c.1.length = k := by
        have hlen := congrArg SimpleGraph.Walk.length hpow
        rw [hC.1, length_iterPow] at hlen
        change n = k * c.1.length at hlen
        rw [hlen, Nat.mul_div_cancel k c.length_pos]
      refine ⟨⟨c, D⟩, Finset.mem_sigma.mpr ⟨(hmem_Sn c).mpr hdiv, (hmem_F c D).mpr rfl⟩, ?_⟩
      dsimp only
      rw [hk_eq, ← hpow]
  rw [hstep2, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hterm : ∀ D ∈ F c,
      α ^ (walkRotation G R (iterPow D.walk (n / c.1.length))).val =
        α ^ ((n / c.1.length) * (c.1.rotation G R).val) := by
    intro D hD
    rw [hmem_F] at hD
    have hrotD : walkRotation G R D.walk = c.1.rotation G R := by
      simpa [CycleClass.rotation_mk] using congrArg (CycleClass.rotation G R) hD
    rw [walkRotation_iterPow, hrotD, pow_zmod_mul_val hR]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : #(F c) = c.1.length := by
    dsimp only [F]
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact CycleClass.ncard_fiber_eq_length c.2.1
  rw [hcard]

private lemma X_mul_derivative_invFactor_mul {V : Type*} (G : Digraph V) (R : ℕ) (α : ℂ)
    (c : PrimTaillessCycleClass G) (m : ℕ) :
    PowerSeries.coeff m
      (PowerSeries.X * PowerSeries.derivative
        (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length) *
        PowerSeries.expand c.1.length c.length_pos.ne'
          (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val))) =
      if m = 0 then 0 else if c.1.length ∣ m then
        -((c.1.length : ℂ) * α ^ ((m / c.1.length) * (c.1.rotation G R).val)) else 0 := by
  have hc_pos : 1 ≤ c.1.length := c.length_pos
  have hderiv :
      PowerSeries.X * PowerSeries.derivative
        (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length) =
      -(PowerSeries.C ((c.1.length : ℂ) * α ^ (c.1.rotation G R).val) *
        PowerSeries.X ^ c.1.length) := by
    have hpow_d : PowerSeries.derivative (PowerSeries.X ^ c.1.length : PowerSeries ℂ) =
        (c.1.length : PowerSeries ℂ) * PowerSeries.X ^ (c.1.length - 1) := by
      simp [nsmul_eq_mul]
    rw [map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, hpow_d]
    have hX : PowerSeries.X * (PowerSeries.X ^ (c.1.length - 1) : PowerSeries ℂ) =
        PowerSeries.X ^ c.1.length := by
      conv_rhs => rw [← Nat.sub_add_cancel hc_pos]
      rw [pow_succ']
    have hnat : ((c.1.length : ℕ) : PowerSeries ℂ) = PowerSeries.C (c.1.length : ℂ) := by
      simp [map_natCast]
    calc PowerSeries.X *
          -(PowerSeries.C (α ^ (c.1.rotation G R).val) *
            ((c.1.length : PowerSeries ℂ) * PowerSeries.X ^ (c.1.length - 1)))
        = -(PowerSeries.C (c.1.length : ℂ) * PowerSeries.C (α ^ (c.1.rotation G R).val) *
            (PowerSeries.X * PowerSeries.X ^ (c.1.length - 1))) := by
            rw [← hnat]; ring
      _ = -(PowerSeries.C ((c.1.length : ℂ) * α ^ (c.1.rotation G R).val) *
            PowerSeries.X ^ c.1.length) := by rw [hX, map_mul]
  rw [hderiv, neg_mul, map_neg, mul_assoc, PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
    simp only [↓reduceIte]
    have h0 : PowerSeries.coeff 0 (PowerSeries.X ^ c.1.length *
        PowerSeries.expand c.1.length c.length_pos.ne'
          (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val))) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, PowerSeries.constantCoeff_X,
        zero_pow c.length_pos.ne', zero_mul]
    rw [h0, mul_zero, neg_zero]
  | succ m' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hdvd : c.1.length ∣ m' + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim]
      obtain ⟨k, hk⟩ := hdvd
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega
      have hle : c.1.length ≤ m' + 1 := by rw [hk]; exact Nat.le_mul_of_pos_right _ hk_pos
      have hsub : m' + 1 - c.1.length = c.1.length * (k - 1) := by
        rw [hk, Nat.mul_sub_left_distrib, mul_one, mul_comm]
      rw [PowerSeries.coeff_X_pow_mul' _ c.1.length (m' + 1),
        ite_eq_left_iff.mpr fun h ↦ (h hle).elim, hsub,
        PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk]
      have hdiv : (m' + 1) / c.1.length = k := by
        rw [hk, mul_comm, Nat.mul_div_cancel k c.length_pos]
      rw [hdiv]
      have hexp : α ^ (c.1.rotation G R).val * α ^ ((k - 1) * (c.1.rotation G R).val) =
          α ^ (k * (c.1.rotation G R).val) := by
        rw [← pow_add]; congr 1
        calc (c.1.rotation G R).val + (k - 1) * (c.1.rotation G R).val
            = 1 * (c.1.rotation G R).val + (k - 1) * (c.1.rotation G R).val := by rw [one_mul]
          _ = (1 + (k - 1)) * (c.1.rotation G R).val := by rw [← add_mul]
          _ = k * (c.1.rotation G R).val := by rw [Nat.add_sub_of_le hk_pos]
      calc -((c.1.length : ℂ) * α ^ (c.1.rotation G R).val *
            α ^ ((k - 1) * (c.1.rotation G R).val))
          = -((c.1.length : ℂ) * (α ^ (c.1.rotation G R).val *
              α ^ ((k - 1) * (c.1.rotation G R).val))) := by ring
        _ = -((c.1.length : ℂ) * α ^ (k * (c.1.rotation G R).val)) := by rw [hexp]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hdvd h).elim,
        PowerSeries.coeff_X_pow_mul' _ c.1.length (m' + 1)]
      split_ifs with hle
      · have hnd : ¬ c.1.length ∣ (m' + 1 - c.1.length) := by
          intro hd; apply hdvd
          have : m' + 1 = (m' + 1 - c.1.length) + c.1.length := (Nat.sub_add_cancel hle).symm
          rw [this]; exact dvd_add hd dvd_rfl
        rw [PowerSeries.coeff_expand_of_not_dvd c.1.length c.length_pos.ne' _ hnd, mul_zero,
          neg_zero]
      · simp

private lemma derivative_prod {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → PowerSeries K) :
    PowerSeries.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, PowerSeries.derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm,
      mul_comm (∏ i ∈ s, f i) (PowerSeries.derivative (f a))]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

/-- Eq. (6) for `weightedZetaInvSeries`:
$u \frac{d}{du} z_X(u; \alpha)^{-1} = -(\sum_{k \ge 1}\sum_r \alpha^r n_{(k,r)} u^k)
z_X(u; \alpha)^{-1}$. -/
theorem X_mul_derivative_weightedZetaInvSeries {V : Type*} [Fintype V] (G : Digraph V) (R : ℕ)
    [NeZero R] {α : ℂ} (hR : α ^ R = 1) :
    PowerSeries.X * PowerSeries.derivative (weightedZetaInvSeries G R α) =
      -weightedCycleTraceSeries G R α * weightedZetaInvSeries G R α := by
  classical
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    let s : Finset (PrimTaillessCycleClass G) :=
      (PrimTaillessCycleClass.finite_length_le G (m + 1)).toFinset
    let f : PrimTaillessCycleClass G → PowerSeries ℂ := fun c ↦
      1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length
    let g : PrimTaillessCycleClass G → PowerSeries ℂ := fun c ↦
      PowerSeries.expand c.1.length c.length_pos.ne'
        (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val))
    let P_s : PowerSeries ℂ := ∏ c ∈ s, f c
    have hcoeff_P : ∀ k ≤ m + 1,
        PowerSeries.coeff k (weightedZetaInvSeries G R α) = PowerSeries.coeff k P_s := by
      intro k hk
      rw [weightedZetaInvSeries_def]
      have h1 : (∏' c : PrimTaillessCycleClass G,
          (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length)) =
          ∏' c : PrimTaillessCycleClass G,
            PowerSeries.expand (c.posLength : ℕ) c.posLength.ne_zero
              (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X) := by
        congr 1; funext c; exact invFactor_eq_expand G R α c
      have h2 : P_s = ∏ c ∈ s,
          PowerSeries.expand (c.posLength : ℕ) c.posLength.ne_zero
            (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X) := by
        dsimp only [P_s, f]
        refine Finset.prod_congr rfl fun c _ ↦ invFactor_eq_expand G R α c
      change PowerSeries.coeff k (∏' c : PrimTaillessCycleClass G,
          (1 - PowerSeries.C (α ^ (c.1.rotation G R).val) * PowerSeries.X ^ c.1.length)) =
        PowerSeries.coeff k P_s
      rw [h1, h2]
      exact PowerSeries.coeff_tprod_expand (m := PrimTaillessCycleClass.posLength)
        (fun l ↦ PrimTaillessCycleClass.finite_length_le G l) (fun _ ↦ by simp)
        fun c hc ↦ (PrimTaillessCycleClass.finite_length_le G (m + 1)).mem_toFinset.mpr
          (le_trans hc hk)
    have hfg : ∀ c : PrimTaillessCycleClass G, f c * g c = 1 := fun c ↦ by
      dsimp only [f, g]
      rw [zetaFactor_eq_expand, invFactor_eq_expand G R α c, ← map_mul]
      have hmk : (PowerSeries.mk fun k ↦ α ^ (k * (c.1.rotation G R).val)) =
          PowerSeries.mk fun k ↦ (α ^ (c.1.rotation G R).val) ^ k := by
        ext k; simp [pow_mul']
      rw [mul_comm, hmk, geomSeries_mul_one_sub, map_one]
    let L_s : PowerSeries ℂ := ∑ c ∈ s, PowerSeries.X * PowerSeries.derivative (f c) * g c
    have hP_ode : PowerSeries.X * PowerSeries.derivative P_s = L_s * P_s := by
      dsimp only [P_s, L_s]
      rw [derivative_prod s f, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hprod : f c * ∏ j ∈ s.erase c, f j = ∏ j ∈ s, f j :=
        Finset.mul_prod_erase s f hc
      calc PowerSeries.X * (PowerSeries.derivative (f c) * ∏ j ∈ s.erase c, f j)
          = (PowerSeries.X * PowerSeries.derivative (f c) * (f c * g c)) *
              ∏ j ∈ s.erase c, f j := by rw [hfg c, mul_one, mul_assoc]
        _ = (PowerSeries.X * PowerSeries.derivative (f c) * g c) *
              (f c * ∏ j ∈ s.erase c, f j) := by ring
        _ = (PowerSeries.X * PowerSeries.derivative (f c) * g c) * ∏ j ∈ s, f j := by
            rw [hprod]
    have hcoeff_L : ∀ k ≤ m + 1,
        PowerSeries.coeff k L_s = PowerSeries.coeff k (-weightedCycleTraceSeries G R α) := by
      intro k hk
      dsimp only [L_s, f, g]
      rw [map_sum]
      simp_rw [X_mul_derivative_invFactor_mul G R]
      cases k with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ k' =>
        rw [map_neg, coeff_weightedCycleTraceSeries_succ,
          weightedCycleTraceCoeff_eq_sum_primTaillessCycleClass G R hR (by omega : 1 ≤ k' + 1)]
        have hif : (∑ c ∈ s, if k' + 1 = 0 then (0 : ℂ) else
              if c.1.length ∣ k' + 1 then
                -((c.1.length : ℂ) * α ^ (((k' + 1) / c.1.length) * (c.1.rotation G R).val))
              else 0) =
            ∑ c ∈ s, if c.1.length ∣ k' + 1 then
              -((c.1.length : ℂ) * α ^ (((k' + 1) / c.1.length) * (c.1.rotation G R).val))
            else 0 := by
          refine Finset.sum_congr rfl fun c _ ↦ by simp
        rw [hif, ← Finset.sum_filter, Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr ?_ fun c _ ↦ rfl
        ext c
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, s,
          and_iff_right_iff_imp]
        exact fun hd ↦ (Nat.le_of_dvd (by omega) hd).trans hk
    have hL_ode : PowerSeries.coeff (m + 1) (PowerSeries.X * PowerSeries.derivative P_s) =
        PowerSeries.coeff (m + 1) (PowerSeries.X *
          PowerSeries.derivative (weightedZetaInvSeries G R α)) := by
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hcoeff_P (m + 1) le_rfl]
    rw [← hL_ode, hP_ode, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [hcoeff_L ab.1 (by omega), hcoeff_P ab.2 (by omega)]

/-- Eq. (6) for `weightedZetaSeries`:
$u \frac{d}{du} z_X(u; \alpha) = (\sum_{k \ge 1}\sum_r \alpha^r n_{(k,r)} u^k) z_X(u; \alpha)$. -/
theorem X_mul_derivative_weightedZetaSeries {V : Type*} [Fintype V] (G : Digraph V) (R : ℕ)
    [NeZero R] {α : ℂ} (hR : α ^ R = 1) :
    PowerSeries.X * PowerSeries.derivative (weightedZetaSeries G R α) =
      weightedCycleTraceSeries G R α * weightedZetaSeries G R α := by
  have h0 : PowerSeries.X *
      PowerSeries.derivative (weightedZetaSeries G R α * weightedZetaInvSeries G R α) = 0 := by
    rw [weightedZetaSeries_mul_inv, Derivation.map_one_eq_zero, mul_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add] at h0
  have h1 : PowerSeries.X *
        (weightedZetaSeries G R α * PowerSeries.derivative (weightedZetaInvSeries G R α)) =
      -weightedCycleTraceSeries G R α := by
    calc PowerSeries.X *
          (weightedZetaSeries G R α * PowerSeries.derivative (weightedZetaInvSeries G R α))
        = weightedZetaSeries G R α *
            (PowerSeries.X * PowerSeries.derivative (weightedZetaInvSeries G R α)) := by ring
      _ = weightedZetaSeries G R α *
            (-weightedCycleTraceSeries G R α * weightedZetaInvSeries G R α) := by
          rw [X_mul_derivative_weightedZetaInvSeries G R hR]
      _ = -weightedCycleTraceSeries G R α *
            (weightedZetaSeries G R α * weightedZetaInvSeries G R α) := by ring
      _ = -weightedCycleTraceSeries G R α := by rw [weightedZetaSeries_mul_inv, mul_one]
  rw [h1] at h0
  have h2 : weightedZetaInvSeries G R α *
      (PowerSeries.X * PowerSeries.derivative (weightedZetaSeries G R α)) =
      weightedCycleTraceSeries G R α := by
    have hcomm : PowerSeries.X *
          (weightedZetaInvSeries G R α * PowerSeries.derivative (weightedZetaSeries G R α)) =
        weightedZetaInvSeries G R α *
          (PowerSeries.X * PowerSeries.derivative (weightedZetaSeries G R α)) := by ring
    have h0' : weightedZetaInvSeries G R α *
          (PowerSeries.X * PowerSeries.derivative (weightedZetaSeries G R α)) -
        weightedCycleTraceSeries G R α = 0 := by
      rw [sub_eq_add_neg, add_comm, ← hcomm]
      exact h0
    exact eq_of_sub_eq_zero h0'
  calc PowerSeries.X * PowerSeries.derivative (weightedZetaSeries G R α)
      = (weightedZetaSeries G R α * weightedZetaInvSeries G R α) *
          (PowerSeries.X * PowerSeries.derivative (weightedZetaSeries G R α)) := by
        rw [weightedZetaSeries_mul_inv, one_mul]
    _ = weightedZetaSeries G R α *
          (weightedZetaInvSeries G R α *
            (PowerSeries.X * PowerSeries.derivative (weightedZetaSeries G R α))) := by ring
    _ = weightedCycleTraceSeries G R α * weightedZetaSeries G R α := by rw [h2, mul_comm]

end EqFive

/-! ### 4. Jacobi Matrix Trace-Log & $z_X(u; \alpha)^{-1} = \det(I - u B_\alpha)$ -/

section JacobiTraceLog

private lemma derivative_matrix_det {K : Type*} [CommRing K] {α : Type*} [Fintype α]
    [DecidableEq α] (A : Matrix α α (PowerSeries K)) :
    PowerSeries.derivative A.det =
      ∑ j : α, ∑ i : α, PowerSeries.derivative (A j i) * A.adjugate i j := by
  rw [← Matrix.det_transpose, Matrix.det_apply, map_sum]
  simp_rw [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
  have hterm : ∀ σ : Equiv.Perm α,
      PowerSeries.derivative (((Equiv.Perm.sign σ : ℤ) : PowerSeries K) * ∏ r : α, A r (σ r)) =
        ∑ j : α, ((Equiv.Perm.sign σ : ℤ) : PowerSeries K) *
          (PowerSeries.derivative (A j (σ j)) * ∏ r ∈ Finset.univ.erase j, A r (σ r)) := by
    intro σ
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hsign0 : PowerSeries.derivative ((Equiv.Perm.sign σ : ℤ) : PowerSeries K) = 0 := by
      have : ((Equiv.Perm.sign σ : ℤ) : PowerSeries K) =
          PowerSeries.C ((Equiv.Perm.sign σ : ℤ) : K) := by simp [map_intCast]
      rw [this, PowerSeries.derivative_C]
    rw [hsign0, mul_zero, add_zero, derivative_prod, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit : ∀ σ : Equiv.Perm α,
      ((Equiv.Perm.sign σ : ℤ) : PowerSeries K) *
        (PowerSeries.derivative (A j (σ j)) * ∏ r ∈ Finset.univ.erase j, A r (σ r)) =
      ∑ i : α, PowerSeries.derivative (A j i) *
        (((Equiv.Perm.sign σ : ℤ) : PowerSeries K) *
          (if σ j = i then (1 : PowerSeries K) else 0) *
          ∏ r ∈ Finset.univ.erase j, A r (σ r)) := by
    intro σ
    rw [Finset.sum_eq_single (σ j)]
    · simp only [↓reduceIte, mul_one]; ring
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
  congr 1
  · congr 1
    simp only [Matrix.transpose_apply, Matrix.updateRow_self, Pi.single_apply, eq_comm]
  · refine Finset.prod_congr rfl fun r hr ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.updateRow_ne (Finset.ne_of_mem_erase hr)]

/-- Finite-matrix Jacobi logarithmic-derivative identity over `PowerSeries K`:
`X * derivative (det (1 - X • M)) = -(∑_{k ≥ 1} Tr(M^k) X^k) * det (1 - X • M)`. -/
theorem X_mul_derivative_det_one_sub_X_smul {K : Type*} [CommRing K] {α : Type*}
    [Fintype α] [DecidableEq α] (M : Matrix α α K) :
    PowerSeries.X *
        PowerSeries.derivative ((1 : Matrix α α (PowerSeries K)) -
          (PowerSeries.X : PowerSeries K) • M.map PowerSeries.C).det =
      -(PowerSeries.mk fun k ↦ if k = 0 then 0 else Matrix.trace (M ^ k)) *
        ((1 : Matrix α α (PowerSeries K)) -
          (PowerSeries.X : PowerSeries K) • M.map PowerSeries.C).det := by
  let A : Matrix α α (PowerSeries K) :=
    1 - (PowerSeries.X : PowerSeries K) • M.map PowerSeries.C
  let B : Matrix α α (PowerSeries K) := fun i j ↦ PowerSeries.mk fun k ↦ (M ^ k) i j
  have hAB : A * B = 1 := by
    ext i j n
    rw [Matrix.mul_apply, map_sum]
    cases n with
    | zero =>
      have h0 : ∀ k : α, PowerSeries.coeff 0 (A i k * B k j) =
          if i = k then (1 : Matrix α α K) k j else 0 := by
        intro k
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        simp only [A, B, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero,
          PowerSeries.constantCoeff_mk, pow_zero]
        split_ifs <;> simp
      simp_rw [h0]
      simp [Matrix.one_apply]
    | succ m =>
      have hsucc : ∀ k : α,
          PowerSeries.coeff (m + 1) (A i k * B k j) =
            (if i = k then (M ^ (m + 1)) k j else 0) - M i k * (M ^ m) k j := by
        intro k
        have hAik : A i k =
            PowerSeries.C (if i = k then (1 : K) else 0) -
              PowerSeries.X * PowerSeries.C (M i k) := by
          simp only [A, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.map_apply]
          split_ifs <;> simp
        rw [hAik, sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_assoc,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
        simp only [B, PowerSeries.coeff_mk]
        split_ifs <;> simp
      simp_rw [hsucc, Finset.sum_sub_distrib]
      have h1 : (∑ k : α, if i = k then (M ^ (m + 1)) k j else 0) = (M ^ (m + 1)) i j := by simp
      have h2 : (∑ k : α, M i k * (M ^ m) k j) = (M ^ (m + 1)) i j := by
        rw [pow_succ', Matrix.mul_apply]
      rw [h1, h2, sub_self, Matrix.one_apply]
      split_ifs <;> simp
  have hadj : A.adjugate = A.det • B := by
    calc A.adjugate = A.adjugate * 1 := (Matrix.mul_one _).symm
      _ = A.adjugate * (A * B) := by rw [hAB]
      _ = (A.adjugate * A) * B := (Matrix.mul_assoc _ _ _).symm
      _ = (A.det • (1 : Matrix α α (PowerSeries K))) * B := by rw [Matrix.adjugate_mul]
      _ = A.det • B := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hdA : ∀ j i : α, PowerSeries.derivative (A j i) = -PowerSeries.C (M j i) := by
    intro j i
    have hAji : A j i =
        PowerSeries.C (if j = i then (1 : K) else 0) - PowerSeries.X * PowerSeries.C (M j i) := by
      simp only [A, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply]
      split_ifs <;> simp
    rw [hAji, map_sub, PowerSeries.derivative_C, zero_sub, Derivation.leibniz,
      PowerSeries.derivative_X, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add, mul_one]
  have hdet : PowerSeries.derivative A.det =
      -(∑ j : α, ∑ i : α, PowerSeries.C (M j i) * B i j) * A.det := by
    rw [derivative_matrix_det A, hadj]
    simp_rw [hdA, Matrix.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [show ((1 : Matrix α α (PowerSeries K)) -
    (PowerSeries.X : PowerSeries K) • M.map PowerSeries.C) = A from rfl, hdet]
  have htr : PowerSeries.X * (∑ j : α, ∑ i : α, PowerSeries.C (M j i) * B i j) =
      PowerSeries.mk fun k ↦ if k = 0 then 0 else Matrix.trace (M ^ k) := by
    ext n
    cases n with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero m),
        map_sum]
      simp_rw [map_sum, PowerSeries.coeff_C_mul]
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [B, PowerSeries.coeff_mk, Matrix.diag_apply]
      rw [pow_succ', Matrix.mul_apply]
  calc PowerSeries.X * (-(∑ j : α, ∑ i : α, PowerSeries.C (M j i) * B i j) * A.det)
      = -(PowerSeries.X * ∑ j : α, ∑ i : α, PowerSeries.C (M j i) * B i j) * A.det := by ring
    _ = -(PowerSeries.mk fun k ↦ if k = 0 then 0 else Matrix.trace (M ^ k)) * A.det := by
        rw [htr]

/-- Uniqueness of solutions in `PowerSeries ℂ` to `X * derivative f = s * f` with `f(0) = 1`. -/
theorem powerSeries_eq_of_X_mul_derivative_eq {f g s : PowerSeries ℂ}
    (hf0 : PowerSeries.constantCoeff f = 1) (hg0 : PowerSeries.constantCoeff g = 1)
    (hfs : PowerSeries.X * PowerSeries.derivative f = s * f)
    (hgs : PowerSeries.X * PowerSeries.derivative g = s * g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with | ind n ih =>
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, hf0, hg0]
  | succ m =>
    have h1 := congrArg (PowerSeries.coeff (m + 1)) hfs
    have h2 := congrArg (PowerSeries.coeff (m + 1)) hgs
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h1 h2
    have hsum_eq : (∑ kl ∈ Finset.antidiagonal (m + 1),
          PowerSeries.coeff kl.1 s * PowerSeries.coeff kl.2 f) =
        ∑ kl ∈ Finset.antidiagonal (m + 1),
          PowerSeries.coeff kl.1 s * PowerSeries.coeff kl.2 g := by
      have hs0 : PowerSeries.constantCoeff s = 0 := by
        have h0 := congrArg (PowerSeries.coeff 0) hfs
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          PowerSeries.constantCoeff_X, zero_mul, hf0, mul_one] at h0
        exact h0.symm
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hadd : kl.1 + kl.2 = m + 1 := Finset.mem_antidiagonal.mp hkl
      by_cases hkl1 : kl.1 = 0
      · rw [hkl1, PowerSeries.coeff_zero_eq_constantCoeff, hs0, zero_mul, zero_mul]
      · have hlt : kl.2 < m + 1 := by omega
        rw [ih kl.2 hlt]
    have hmul : PowerSeries.coeff (m + 1) f * ((m : ℂ) + 1) =
        PowerSeries.coeff (m + 1) g * ((m : ℂ) + 1) := by
      rw [h1, h2]; exact hsum_eq
    have hne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact mul_right_cancel₀ hne hmul

private lemma constantCoeff_det_one_sub_X_smul {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) :
    PowerSeries.constantCoeff ((1 : Matrix α α (PowerSeries ℂ)) -
      (PowerSeries.X : PowerSeries ℂ) • M.map PowerSeries.C).det = 1 := by
  rw [RingHom.map_det]
  have hmap :
      (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ).mapMatrix
        ((1 : Matrix α α (PowerSeries ℂ)) -
          (PowerSeries.X : PowerSeries ℂ) • M.map PowerSeries.C) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      sub_zero]
    split_ifs <;> simp
  rw [hmap, Matrix.det_one]

/-- Formal power-series identity $z_X(u; \alpha)^{-1} = \det(I - u B_\alpha)$ in `PowerSeries ℂ`. -/
theorem weightedZetaInvSeries_eq_det {V : Type*} [Finite V] (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] [DecidableEq G.toSimpleGraphInclusive.Dart]
    (R : ℕ) [NeZero R] {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) :
    weightedZetaInvSeries G R α =
      ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart (PowerSeries ℂ)) -
        (PowerSeries.X : PowerSeries ℂ) •
          (complexNonBacktrackingMatrix G α).map PowerSeries.C).det := by
  let _ : Fintype V := Fintype.ofFinite V
  have htr : weightedCycleTraceSeries G R α =
      PowerSeries.mk fun k ↦
        if k = 0 then 0 else Matrix.trace (complexNonBacktrackingMatrix G α ^ k) := by
    ext k
    cases k with
    | zero => simp
    | succ m =>
      simp only [coeff_weightedCycleTraceSeries_succ, PowerSeries.coeff_mk,
        Nat.succ_ne_zero, ↓reduceIte]
      exact (trace_complexNonBacktrackingMatrix_pow G R hα hR (by omega : 1 ≤ m + 1)).symm
  refine powerSeries_eq_of_X_mul_derivative_eq
    (constantCoeff_weightedZetaInvSeries G R α)
    (constantCoeff_det_one_sub_X_smul (complexNonBacktrackingMatrix G α))
    (X_mul_derivative_weightedZetaInvSeries G R hR) ?_
  rw [htr]
  exact X_mul_derivative_det_one_sub_X_smul (complexNonBacktrackingMatrix G α)

/-- Determinant-zeta product identity $z_X(u; \alpha) \det(I - u B_\alpha) = 1$ in
`PowerSeries ℂ`. -/
theorem weightedZetaSeries_mul_det_eq_one {V : Type*} [Finite V] (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] [DecidableEq G.toSimpleGraphInclusive.Dart]
    (R : ℕ) [NeZero R] {α : ℂ} (hα : ‖α‖ = 1) (hR : α ^ R = 1) :
    weightedZetaSeries G R α *
      ((1 : Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart (PowerSeries ℂ)) -
        (PowerSeries.X : PowerSeries ℂ) •
          (complexNonBacktrackingMatrix G α).map PowerSeries.C).det = 1 := by
  rw [← weightedZetaInvSeries_eq_det G R hα hR, weightedZetaSeries_mul_inv]

end JacobiTraceLog

end Papers.arxiv_2507_12503
