module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amik Raj Behera, Nutan Limaye, Varun
   Ramanathan, and Srikanth Srinivasan, "New Bounds for the Ideal Proof System in Positive
   Characteristic", lipics-icalp-2025-22, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2025.22.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2025_22.MultilinearFormulaRank
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Multilinear Formula Lower Bound (Raz 2009 / Theorem 5 Part 3a)

Formalizes the `n ^ Ω(log n)` lower bound for general multilinear-formula-`IPS_{LIN'}` refutations
of `matchingHardPoly α β` from Theorem 5 of Behera, Limaye, Ramanathan, and Srinivasan (LIPIcs
ICALP 2025, doi:10.4230/LIPIcs.ICALP.2025.22), via Raz's log-product decomposition and finite-sample
anti-concentration over balanced colourings.

## Main definitions

* `xSupport`: `χ`-independent projection of `Φ.polynomial.vars` onto the first `2 * m` vars.
* `pruneZero`, `normalizeXSupp`: `χ`-independent normalizers ensuring nonzero product children and
  contained `x`-supports across sum gates.
* `BinML`: binary multilinear formula trees with `χ`-independent disjoint product supports.

## Main results

* `disjoint_vars_of_isMultilinear_mul`: over a field, nonzero factors of a multilinear product have
  disjoint variable supports.
* `exists_raz_decomposition`: Raz's log-product decomposition into `≤ leafCount T` terms.
* `raz_general_multilinear_formula_lower_bound`: explicit `2 ^ (k^2 / 16) / (2m + 1)` and
  `n ^ Ω(log n)` lower bound for multilinear-formula-`IPS_{LIN'}` refutations of `matchingHardPoly`.
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial Function
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic

/-! ### Variable Disjointness and `χ`-Independent Normalization -/

/-- Variables appearing in `aeval f p` are contained in `⋃ v ∈ p.vars, (f v).vars`. -/
theorem vars_aeval_subset {σ τ R : Type*} [CommSemiring R] [DecidableEq τ]
    (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    (aeval f p).vars ⊆ p.vars.biUnion (fun v => (f v).vars) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine (MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp [vars_C]) ?_)
  refine (MvPolynomial.vars_prod _).trans (Finset.biUnion_subset.2 fun v hv => ?_)
  exact (MvPolynomial.vars_pow _ _).trans
    (Finset.subset_biUnion_of_mem (fun u => (f u).vars)
      ((MvPolynomial.mem_vars_iff_mem_support _).2 ⟨d, hd, hv⟩))

/-- `(X v).vars ⊆ {v}` over any commutative semiring. -/
theorem vars_X_subset {σ R : Type*} [CommSemiring R] (v : σ) :
    (X v : MvPolynomial σ R).vars ⊆ {v} := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (X v : MvPolynomial σ R) 0, MvPolynomial.vars_0]
    exact Finset.empty_subset _
  · rw [MvPolynomial.vars_X]

/-- Over a domain, `degreeOf v (p * q) = degreeOf v p + degreeOf v q` for nonzero `p, q`. -/
theorem degreeOf_mul_eq_of_ne_zero {σ F' : Type*} [CommRing F'] [IsDomain F']
    (v : σ) {p q : MvPolynomial σ F'} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).degreeOf v = p.degreeOf v + q.degreeOf v := by
  classical
  let e : Option {u : σ // u ≠ v} ≃ σ :=
    { toFun := fun o => o.elim v Subtype.val
      invFun := fun u => if h : u = v then none else some ⟨u, h⟩
      left_inv := fun o => by cases o with | none => simp | some x => simp [x.2]
      right_inv := fun u => by by_cases h : u = v <;> simp [h] }
  have hdeg_ren : ∀ r : MvPolynomial σ F', (rename e.symm r).degreeOf none = r.degreeOf v := by
    intro r
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
    refine le_antisymm (Finset.sup_le fun d hd => ?_) (Finset.sup_le fun m hm => ?_)
    · obtain ⟨m, hm, rfl⟩ : ∃ m ∈ r.support, m.mapDomain e.symm = d := by
        by_contra hall; push Not at hall
        exact (mem_support_iff.1 hd) (coeff_rename_eq_zero _ _ _ fun m hm =>
          Finsupp.notMem_support_iff.1 fun hmem => hall m hmem hm)
      rw [show (none : Option {u : σ // u ≠ v}) = e.symm v by simp [e],
        Finsupp.mapDomain_apply_of_injective e.symm.injective]
      exact Finset.le_sup (f := fun s : σ →₀ ℕ => s v) hm
    · have hmem : m.mapDomain e.symm ∈ (rename e.symm r).support := by
        rw [mem_support_iff, coeff_rename_mapDomain _ e.symm.injective]
        exact mem_support_iff.1 hm
      have hle := Finset.le_sup (f := fun d : Option {u : σ // u ≠ v} →₀ ℕ => d none) hmem
      conv_lhs at hle =>
        rw [show (none : Option {u : σ // u ≠ v}) = e.symm v by simp [e],
          Finsupp.mapDomain_apply_of_injective e.symm.injective]
      exact hle
  have hp' : rename e.symm p ≠ 0 :=
    fun h => hp (rename_injective _ e.symm.injective (by rwa [map_zero]))
  have hq' : rename e.symm q ≠ 0 :=
    fun h => hq (rename_injective _ e.symm.injective (by rwa [map_zero]))
  have hp0 : optionEquivLeft F' {u : σ // u ≠ v} (rename e.symm p) ≠ 0 := fun h =>
    hp' ((optionEquivLeft F' {u : σ // u ≠ v}).injective (by rwa [map_zero]))
  have hq0 : optionEquivLeft F' {u : σ // u ≠ v} (rename e.symm q) ≠ 0 := fun h =>
    hq' ((optionEquivLeft F' {u : σ // u ≠ v}).injective (by rwa [map_zero]))
  have hdeg_eq := Polynomial.natDegree_mul hp0 hq0
  rw [← map_mul, ← map_mul, MvPolynomial.natDegree_optionEquivLeft,
    MvPolynomial.natDegree_optionEquivLeft, MvPolynomial.natDegree_optionEquivLeft,
    hdeg_ren, hdeg_ren, hdeg_ren] at hdeg_eq
  exact hdeg_eq

/-- Over an integral domain, if `p ≠ 0`, `q ≠ 0`, and `p * q` is multilinear, then `p` and `q`
share no variables (`Disjoint p.vars q.vars`). -/
theorem disjoint_vars_of_isMultilinear_mul {σ F' : Type*} [CommRing F'] [IsDomain F']
    {p q : MvPolynomial σ F'} (hp : p ≠ 0) (hq : q ≠ 0)
    (hml : IsMultilinear (p * q)) : Disjoint p.vars q.vars := by
  classical
  rw [Finset.disjoint_left]
  intro v hvp hvq
  have hmul_deg := degreeOf_mul_eq_of_ne_zero v hp hq
  have hp_pos : 1 ≤ p.degreeOf v := by
    obtain ⟨d, hd, hdv⟩ := (MvPolynomial.mem_vars_iff_mem_support _).1 hvp
    have h1 := MvPolynomial.le_degreeOf_of_mem_support v hd
    have h2 : 1 ≤ d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hdv)
    omega
  have hq_pos : 1 ≤ q.degreeOf v := by
    obtain ⟨d, hd, hdv⟩ := (MvPolynomial.mem_vars_iff_mem_support _).1 hvq
    have h1 := MvPolynomial.le_degreeOf_of_mem_support v hd
    have h2 : 1 ≤ d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hdv)
    omega
  have hle1 : (p * q).degreeOf v ≤ 1 := hml v
  omega

/-- Over a field, nonzero factors of a finite multilinear product have pairwise disjoint variable
supports. -/
theorem pairwiseDisjoint_vars_of_isMultilinear_prod {σ F' ι : Type*} [Field F']
    (s : Finset ι) (f : ι → MvPolynomial σ F')
    (hml : IsMultilinear (∏ i ∈ s, f i)) (hnz : ∀ i ∈ s, f i ≠ 0) :
    (s : Set ι).PairwiseDisjoint (fun i => (f i).vars) := by
  classical
  intro i hi j hj hne
  have hprod : ∏ k ∈ s, f k = f i * f j * ∏ k ∈ (s.erase i).erase j, f k := by
    rw [← Finset.mul_prod_erase s f hi,
      ← Finset.mul_prod_erase (s.erase i) f (Finset.mem_erase.2 ⟨hne.symm, hj⟩), mul_assoc]
  have hrest_nz : ∏ k ∈ (s.erase i).erase j, f k ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k hk =>
      hnz k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
  have hml_ij : IsMultilinear (f i * f j) := fun v => by
    have h1 := degreeOf_mul_eq_of_ne_zero v (mul_ne_zero (hnz i hi) (hnz j hj)) hrest_nz
    have hle := hml v
    rw [hprod, h1] at hle
    omega
  exact disjoint_vars_of_isMultilinear_mul (hnz i hi) (hnz j hj) hml_ij

/-- Projection of `Φ.polynomial.vars` onto the first `2 * m` `x`-variables (`χ`-independent). -/
@[expose, nolint defsWithUnderscore]
noncomputable def xSupport {F' : Type*} [CommSemiring F'] {n : ℕ}
    (Φ : SPFormula F' (Fintype.card (PairIdx n) + n)) : Finset (Fin (2 * (n / 2))) := by
  classical
  exact Finset.univ.filter fun j : Fin (2 * (n / 2)) =>
    @pairXVar n ⟨j.1, by omega⟩ ∈ Φ.polynomial.vars

/-- Prune any subformula computing the identically zero polynomial to `SPFormula.const 0`. -/
@[nolint defsWithUnderscore]
noncomputable def pruneZero {F' : Type*} [CommSemiring F'] {N : ℕ} :
    SPFormula F' N → SPFormula F' N
  | .input i => .input i
  | .gate op args =>
    by
      classical
      exact if SPFormula.polynomial (Formula.gate op args) = 0 then SPFormula.const 0
      else .gate op (fun j => pruneZero (args j))

theorem polynomial_pruneZero {F' : Type*} [CommSemiring F'] {N : ℕ} (Φ : SPFormula F' N) :
    (pruneZero Φ).polynomial = Φ.polynomial := by
  classical
  induction Φ with
  | input i => rfl
  | gate op args ih =>
    simp only [pruneZero]
    split_ifs with h0
    · rw [SPFormula.polynomial_const, map_zero, h0]
    · cases op with
      | add m c =>
        change ∑ j : Fin m, MvPolynomial.C (c j) * SPFormula.polynomial (pruneZero (args j)) =
          ∑ j : Fin m, MvPolynomial.C (c j) * SPFormula.polynomial (args j)
        simp_rw [ih]
      | mul m =>
        change ∏ j : Fin m, SPFormula.polynomial (pruneZero (args j)) =
          ∏ j : Fin m, SPFormula.polynomial (args j)
        simp_rw [ih]
      | const a => rfl

theorem nodeCount_pruneZero_le {F' : Type*} [CommSemiring F'] {N : ℕ} (Φ : SPFormula F' N) :
    (pruneZero Φ).nodeCount ≤ Φ.nodeCount := by
  classical
  induction Φ with
  | input i => exact le_rfl
  | gate op args ih =>
    simp only [pruneZero]
    split_ifs
    · rw [SPFormula.nodeCount_const, Formula.nodeCount_gate]; omega
    · rw [Formula.nodeCount_gate, Formula.nodeCount_gate]
      exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => ih j) 1

theorem productDepth_pruneZero_le {F' : Type*} [CommSemiring F'] {N : ℕ} (Φ : SPFormula F' N) :
    (pruneZero Φ).productDepth ≤ Φ.productDepth := by
  classical
  induction Φ with
  | input i => exact le_rfl
  | gate op args ih =>
    simp only [pruneZero]
    split_ifs
    · simp [SPFormula.productDepth_const]
    · simp only [SPFormula.productDepth, Formula.depthWith_gate]
      exact Nat.add_le_add_right (Finset.sup_mono_fun fun j _ => ih j) _

theorem isMultilinearFormula_pruneZero {F' : Type*} [CommSemiring F'] {N : ℕ}
    {Φ : SPFormula F' N} (hΦ : IsMultilinearFormula Φ) : IsMultilinearFormula (pruneZero Φ) := by
  classical
  induction hΦ with
  | input i => exact .input i
  | gate op args _ hml ih =>
    simp only [pruneZero]
    split_ifs
    · refine .gate (.const 0) Fin.elim0 (fun j => Fin.elim0 j) ?_
      intro v; change (MvPolynomial.C (0 : F') : MvPolynomial (Fin N) F').degreeOf v ≤ 1
      rw [degreeOf_C]; omega
    · refine .gate op (fun j => pruneZero (args j)) ih ?_
      have hpoly : SPFormula.polynomial (Formula.gate op (fun j => pruneZero (args j))) =
          SPFormula.polynomial (Formula.gate op args) := by
        cases op with
        | add m c =>
          change ∑ j : Fin m, MvPolynomial.C (c j) * SPFormula.polynomial (pruneZero (args j)) =
            ∑ j : Fin m, MvPolynomial.C (c j) * SPFormula.polynomial (args j)
          simp_rw [polynomial_pruneZero]
        | mul m =>
          change ∏ j : Fin m, SPFormula.polynomial (pruneZero (args j)) =
            ∏ j : Fin m, SPFormula.polynomial (args j)
          simp_rw [polynomial_pruneZero]
        | const a => rfl
      rw [hpoly]; exact hml

/-! ### Binary Multilinear Trees (`BinML`) and Raz's Log-Product Decomposition -/

/-- Binary multilinear formula tree over `MvPolynomial (Fin (card (PairIdx n) + n)) F'` equipped
with a `χ`-independent `x`-variable support `xSupp ⊆ Fin (2 * (n / 2))`. -/
inductive BinML (F' : Type*) [Field F'] (n : ℕ) where
  | zero : BinML F' n
  | leaf (p : MvPolynomial (Fin (Fintype.card (PairIdx n) + n)) F')
      (U : Finset (Fin (2 * (n / 2))))
      (hU : ∀ j : Fin (2 * (n / 2)), @pairXVar n ⟨j.1, by omega⟩ ∈ p.vars → j ∈ U)
      (hcard : U.card ≤ 1) : BinML F' n
  | add (c₁ c₂ : F') (T₁ T₂ : BinML F' n) : BinML F' n
  | mul (T₁ T₂ : BinML F' n) : BinML F' n

namespace BinML

section
variable {F' : Type*} [Field F'] {n : ℕ}

/-- The polynomial computed by a `BinML` tree. -/
@[nolint defsWithUnderscore]
noncomputable def poly : BinML F' n → MvPolynomial (Fin (Fintype.card (PairIdx n) + n)) F'
  | .zero => 0
  | .leaf p _ _ _ => p
  | .add c₁ c₂ T₁ T₂ => MvPolynomial.C c₁ * T₁.poly + MvPolynomial.C c₂ * T₂.poly
  | .mul T₁ T₂ => T₁.poly * T₂.poly

/-- Nonzero leaf count (`zero` contributes `0`, every `leaf` contributes `1`). -/
@[nolint defsWithUnderscore]
def leafCount : BinML F' n → ℕ
  | .zero => 0
  | .leaf _ _ _ _ => 1
  | .add _ _ T₁ T₂ => T₁.leafCount + T₂.leafCount
  | .mul T₁ T₂ => T₁.leafCount + T₂.leafCount

/-- Syntactic `x`-variable support (independent of `χ`!). -/
@[nolint defsWithUnderscore]
def xSupp : BinML F' n → Finset (Fin (2 * (n / 2)))
  | .zero => ∅
  | .leaf _ U _ _ => U
  | .add _ _ T₁ T₂ => T₁.xSupp ∪ T₂.xSupp
  | .mul T₁ T₂ => T₁.xSupp ∪ T₂.xSupp

/-- A `BinML` tree is syntactically multilinear in the `2 * (n / 2)` `x`-variables if every `mul`
node has disjoint `xSupp`s. -/
@[nolint defsWithUnderscore]
def IsDisjointMul : BinML F' n → Prop
  | .zero => True
  | .leaf _ _ _ _ => True
  | .add _ _ T₁ T₂ => T₁.IsDisjointMul ∧ T₂.IsDisjointMul
  | .mul T₁ T₂ => T₁.IsDisjointMul ∧ T₂.IsDisjointMul ∧ Disjoint T₁.xSupp T₂.xSupp

/-- Every `x`-variable occurring in `T.poly` belongs to `T.xSupp`. -/
theorem mem_xSupp_of_mem_vars (T : BinML F' n) (j : Fin (2 * (n / 2)))
    (hj : @pairXVar n ⟨j.1, by omega⟩ ∈ T.poly.vars) : j ∈ T.xSupp := by
  induction T with
  | zero => simp [poly] at hj
  | leaf p U hU _ => exact hU j hj
  | add c₁ c₂ T₁ T₂ ih₁ ih₂ =>
    have hsub := MvPolynomial.vars_add_subset _ _ hj
    rcases Finset.mem_union.1 hsub with h1 | h2
    · have := MvPolynomial.vars_mul _ _ h1
      simp only [vars_C, Finset.empty_union] at this
      exact Finset.mem_union_left _ (ih₁ this)
    · have := MvPolynomial.vars_mul _ _ h2
      simp only [vars_C, Finset.empty_union] at this
      exact Finset.mem_union_right _ (ih₂ this)
  | mul T₁ T₂ ih₁ ih₂ =>
    rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hj) with h1 | h2
    · exact Finset.mem_union_left _ (ih₁ h1)
    · exact Finset.mem_union_right _ (ih₂ h2)

/-- `T.xSupp.card ≤ T.leafCount`. -/
theorem card_xSupp_le_leafCount (T : BinML F' n) : T.xSupp.card ≤ T.leafCount := by
  induction T with
  | zero => simp [xSupp, leafCount]
  | leaf _ _ _ hc => exact hc
  | add _ _ _ _ ih₁ ih₂ =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih₁ ih₂)
  | mul _ _ ih₁ ih₂ =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih₁ ih₂)

/-- **Centroid split lemma**: in any `IsDisjointMul` tree `T` with `2 * L < T.xSupp.card`
(`1 ≤ L`), there exist `T₀, v, H : BinML F' n` such that:
1. `T.poly = T₀.poly + v.poly * H.poly`,
2. `T₀.IsDisjointMul`, `v.IsDisjointMul`, `H.IsDisjointMul`,
3. `T₀.xSupp ⊆ T.xSupp`, `v.xSupp ⊆ T.xSupp`, `H.xSupp ⊆ T.xSupp`,
4. `Disjoint v.xSupp H.xSupp`,
5. `L ≤ v.xSupp.card ∧ v.xSupp.card ≤ 2 * L`,
6. `T₀.leafCount + v.leafCount = T.leafCount` (and `1 ≤ v.leafCount`). -/
theorem exists_centroid_split (T : BinML F' n) (hT : T.IsDisjointMul) {L : ℕ} (hL : 1 ≤ L)
    (hgt : 2 * L < T.xSupp.card) :
    ∃ T₀ v H : BinML F' n,
      T.poly = T₀.poly + v.poly * H.poly ∧
      T₀.IsDisjointMul ∧ v.IsDisjointMul ∧ H.IsDisjointMul ∧
      T₀.xSupp ⊆ T.xSupp ∧ v.xSupp ⊆ T.xSupp ∧ H.xSupp ⊆ T.xSupp ∧
      Disjoint v.xSupp H.xSupp ∧
      L ≤ v.xSupp.card ∧ v.xSupp.card ≤ 2 * L ∧
      T₀.leafCount + v.leafCount ≤ T.leafCount ∧
      1 ≤ v.leafCount := by
  induction T with
  | zero => simp [xSupp] at hgt
  | leaf _ _ _ hc => simp only [xSupp] at hgt; omega
  | add c₁ c₂ T₁ T₂ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := hT
    have hsum : T₁.xSupp.card + T₂.xSupp.card ≥ (T₁.xSupp ∪ T₂.xSupp).card :=
      Finset.card_union_le _ _
    change 2 * L < (T₁.xSupp ∪ T₂.xSupp).card at hgt
    by_cases h1_gt : 2 * L < T₁.xSupp.card
    · obtain ⟨T₀, v, H, hpoly, hT₀, hv, hH, hsT₀, hsv, hsH, hdisj, hvlo, hvhi, hleaf, hv1⟩ :=
        ih₁ h1 h1_gt
      refine ⟨.add c₁ c₂ T₀ T₂, v, .add c₁ 0 H .zero, ?_, ⟨hT₀, h2⟩, hv, ⟨hH, trivial⟩,
        Finset.union_subset_union hsT₀ Finset.Subset.rfl,
        hsv.trans Finset.subset_union_left,
        by simpa [xSupp] using hsH.trans Finset.subset_union_left,
        by simpa [xSupp] using hdisj, hvlo, hvhi, ?_, hv1⟩
      · simp only [poly, map_zero, zero_mul, add_zero, hpoly]; ring
      · simp only [leafCount]; omega
    · by_cases h2_gt : 2 * L < T₂.xSupp.card
      · obtain ⟨T₀, v, H, hpoly, hT₀, hv, hH, hsT₀, hsv, hsH, hdisj, hvlo, hvhi, hleaf, hv1⟩ :=
          ih₂ h2 h2_gt
        refine ⟨.add c₁ c₂ T₁ T₀, v, .add c₂ 0 H .zero, ?_, ⟨h1, hT₀⟩, hv, ⟨hH, trivial⟩,
          Finset.union_subset_union Finset.Subset.rfl hsT₀,
          hsv.trans Finset.subset_union_right,
          by simpa [xSupp] using hsH.trans Finset.subset_union_right,
          by simpa [xSupp] using hdisj, hvlo, hvhi, ?_, hv1⟩
        · simp only [poly, map_zero, zero_mul, add_zero, hpoly]; ring
        · simp only [leafCount]; omega
      · by_cases h1_ge : L ≤ T₁.xSupp.card
        · refine ⟨.add 0 c₂ .zero T₂, T₁, .leaf (MvPolynomial.C c₁) ∅ (by simp) (by simp),
            ?_, ⟨trivial, h2⟩, h1, trivial,
            by simp [xSupp],
            Finset.subset_union_left, Finset.empty_subset _, Finset.disjoint_empty_right _,
            h1_ge, by omega, by simp [leafCount]; omega,
            (hL.trans h1_ge).trans T₁.card_xSupp_le_leafCount⟩
          simp [poly]; ring
        · have h2_ge : L ≤ T₂.xSupp.card := by omega
          refine ⟨.add c₁ 0 T₁ .zero, T₂, .leaf (MvPolynomial.C c₂) ∅ (by simp) (by simp),
            ?_, ⟨h1, trivial⟩, h2, trivial,
            by simp [xSupp],
            Finset.subset_union_right, Finset.empty_subset _, Finset.disjoint_empty_right _,
            h2_ge, by omega, by simp [leafCount],
            (hL.trans h2_ge).trans T₂.card_xSupp_le_leafCount⟩
          simp [poly]; ring
  | mul T₁ T₂ ih₁ ih₂ =>
    obtain ⟨h1, h2, hdisj12⟩ := hT
    have hsum : T₁.xSupp.card + T₂.xSupp.card = (T₁.xSupp ∪ T₂.xSupp).card :=
      (Finset.card_union_of_disjoint hdisj12).symm
    change 2 * L < (T₁.xSupp ∪ T₂.xSupp).card at hgt
    by_cases h1_gt : 2 * L < T₁.xSupp.card
    · obtain ⟨T₀, v, H, hpoly, hT₀, hv, hH, hsT₀, hsv, hsH, hdisjvH, hvlo, hvhi, hleaf, hv1⟩ :=
        ih₁ h1 h1_gt
      have hdisjT₀2 : Disjoint T₀.xSupp T₂.xSupp := hdisj12.mono_left hsT₀
      have hdisjH2 : Disjoint H.xSupp T₂.xSupp := hdisj12.mono_left hsH
      have hdisjv2 : Disjoint v.xSupp T₂.xSupp := hdisj12.mono_left hsv
      refine ⟨.mul T₀ T₂, v, .mul H T₂, ?_, ⟨hT₀, h2, hdisjT₀2⟩, hv, ⟨hH, h2, hdisjH2⟩,
        Finset.union_subset_union hsT₀ Finset.Subset.rfl,
        hsv.trans Finset.subset_union_left,
        Finset.union_subset_union hsH Finset.Subset.rfl,
        Finset.disjoint_union_right.2 ⟨hdisjvH, hdisjv2⟩,
        hvlo, hvhi, by simp only [leafCount]; omega, hv1⟩
      simp only [poly, hpoly]; ring
    · by_cases h2_gt : 2 * L < T₂.xSupp.card
      · obtain ⟨T₀, v, H, hpoly, hT₀, hv, hH, hsT₀, hsv, hsH, hdisjvH, hvlo, hvhi, hleaf, hv1⟩ :=
          ih₂ h2 h2_gt
        have hdisj1T₀ : Disjoint T₁.xSupp T₀.xSupp := hdisj12.mono_right hsT₀
        have hdisj1H : Disjoint T₁.xSupp H.xSupp := hdisj12.mono_right hsH
        have hdisjv1 : Disjoint v.xSupp T₁.xSupp := hdisj12.symm.mono_left hsv
        refine ⟨.mul T₁ T₀, v, .mul T₁ H, ?_, ⟨h1, hT₀, hdisj1T₀⟩, hv, ⟨h1, hH, hdisj1H⟩,
          Finset.union_subset_union Finset.Subset.rfl hsT₀,
          hsv.trans Finset.subset_union_right,
          Finset.union_subset_union Finset.Subset.rfl hsH,
          Finset.disjoint_union_right.2 ⟨hdisjv1, hdisjvH⟩,
          hvlo, hvhi, by simp only [leafCount]; omega, hv1⟩
        simp only [poly, hpoly]; ring
      · by_cases h1_ge : L ≤ T₁.xSupp.card
        · refine ⟨.zero, T₁, T₂, by simp [poly], trivial, h1, h2,
            Finset.empty_subset _, Finset.subset_union_left, Finset.subset_union_right,
            hdisj12, h1_ge, by omega, by simp [leafCount],
            (hL.trans h1_ge).trans T₁.card_xSupp_le_leafCount⟩
        · have h2_ge : L ≤ T₂.xSupp.card := by omega
          refine ⟨.zero, T₂, T₁, by simp [poly, mul_comm], trivial, h2, h1,
            Finset.empty_subset _, Finset.subset_union_right, Finset.subset_union_left,
            hdisj12.symm, h2_ge, by omega, by simp [leafCount],
            (hL.trans h2_ge).trans T₂.card_xSupp_le_leafCount⟩

end

/-- A Raz log-product term on variable set `U ⊆ Fin (2 * (n / 2))` with block count `k` and block
size `B`: either a polynomial supported on `U' ⊆ U` missing at least `B` variables of `U`, or a
product across `k` pairwise disjoint blocks `G : Fin k → Finset (Fin (2 * (n / 2)))` of size `≥ B`
(and a disjoint remainder). -/
structure RazTerm (F' : Type*) [Field F'] (n k B : ℕ) (U : Finset (Fin (2 * (n / 2)))) where
  /-- The underlying polynomial represented by this Raz decomposition term. -/
  poly : MvPolynomial (Fin (Fintype.card (PairIdx n) + n)) F'
  /-- Either `poly` misses at least `B` variables of `U`, or it factors across `k` disjoint blocks
  of size `≥ B` plus a disjoint remainder. -/
  isSmallOrProduct :
    (∃ U' : Finset (Fin (2 * (n / 2))), U' ⊆ U ∧ B ≤ (U \ U').card ∧
      ∀ j : Fin (2 * (n / 2)), @pairXVar n ⟨j.1, by omega⟩ ∈ poly.vars → j ∈ U') ∨
    (∃ (G : Fin k → Finset (Fin (2 * (n / 2))))
      (P : Fin k → MvPolynomial (Fin (Fintype.card (PairIdx n) + n)) F')
      (R : Finset (Fin (2 * (n / 2))))
      (PR : MvPolynomial (Fin (Fintype.card (PairIdx n) + n)) F'),
      Pairwise (Disjoint on G) ∧
      (∀ r, G r ⊆ U) ∧ (∀ r, B ≤ (G r).card) ∧
      R ⊆ U ∧ (∀ r, Disjoint (G r) R) ∧
      (∀ r j, @pairXVar n ⟨j.1, by omega⟩ ∈ (P r).vars → j ∈ G r) ∧
      (∀ j, @pairXVar n ⟨j.1, by omega⟩ ∈ PR.vars → j ∈ R) ∧
      poly = (∏ r : Fin k, P r) * PR)

attribute [nolint defsWithUnderscore] RazTerm.poly

/-- **Raz's log-product decomposition**: any `IsDisjointMul` tree `T` with `T.xSupp ⊆ U` and
`2 * 3 ^ k * B ≤ U.card` (`1 ≤ B`) decomposes as a sum of `≤ T.leafCount` `RazTerm`s. -/
theorem exists_raz_decomposition {F' : Type*} [Field F'] {n k B : ℕ} (hB : 1 ≤ B) :
    ∀ (U : Finset (Fin (2 * (n / 2)))) (T : BinML F' n),
      T.IsDisjointMul → T.xSupp ⊆ U → 2 * 3 ^ k * B ≤ U.card →
      ∃ L : List (RazTerm F' n k B U),
        L.length ≤ T.leafCount ∧
        T.poly = (L.map RazTerm.poly).sum := by
  have hleaf0 : ∀ T : BinML F' n, T.leafCount = 0 → T.poly = 0 := by
    intro T; induction T with
    | zero => intro _; rfl
    | leaf _ _ _ _ => intro h; simp [leafCount] at h
    | add c₁ c₂ T₁ T₂ ih₁ ih₂ =>
      intro h; simp only [leafCount] at h
      rw [poly, ih₁ (by omega), ih₂ (by omega), mul_zero, mul_zero, add_zero]
    | mul T₁ T₂ ih₁ ih₂ =>
      intro h; simp only [leafCount] at h; rw [poly, ih₁ (by omega), zero_mul]
  induction k with
  | zero =>
    intro U T _ hTU _
    by_cases h0 : T.leafCount = 0
    · exact ⟨[], by simp, by simp [hleaf0 T h0]⟩
    · refine ⟨[⟨T.poly, Or.inr ⟨Fin.elim0, Fin.elim0, U, T.poly,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        Finset.Subset.rfl, fun i => i.elim0, fun i => i.elim0,
        fun j hj => hTU (T.mem_xSupp_of_mem_vars j hj), by simp⟩⟩], by simp; omega, by simp⟩
  | succ k ihk =>
    intro U T hT hTU hUcard
    suffices hstrong : ∀ s : ℕ, ∀ T : BinML F' n,
        T.leafCount = s → T.IsDisjointMul → T.xSupp ⊆ U →
        ∃ L : List (RazTerm F' n (k + 1) B U),
          L.length ≤ T.leafCount ∧ T.poly = (L.map RazTerm.poly).sum by
      exact hstrong T.leafCount T rfl hT hTU
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ihs =>
      intro T hTleaf hT hTU
      by_cases hs0 : s = 0
      · exact ⟨[], by simp, by simp [hleaf0 T (hTleaf.trans hs0)]⟩
      · -- Case 1: `T.xSupp` misses at least `B` variables of `U`.
        by_cases hmiss : B ≤ (U \ T.xSupp).card
        · refine ⟨[⟨T.poly, Or.inl ⟨T.xSupp, hTU, hmiss,
          fun j hj => T.mem_xSupp_of_mem_vars j hj⟩⟩],
            by simp; omega, by simp⟩
        · -- Case 2: `|T.xSupp| > |U| - B > 2 * (|U| / 3)`; apply centroid split with `L = |U| / 3`!
          set L := U.card / 3
          have hL_ge : 2 * 3 ^ k * B ≤ L := by
            have : 3 * (2 * 3 ^ k * B) = 2 * 3 ^ (k + 1) * B := by rw [pow_succ]; ring
            dsimp [L]; omega
          have hL_ge2B : 2 * B ≤ L := by
            have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
            nlinarith
          have hL_pos : 1 ≤ L := by omega
          have hcard_sdiff : (U \ T.xSupp).card = U.card - T.xSupp.card :=
            Finset.card_sdiff_of_subset hTU
          have hgt2L : 2 * L < T.xSupp.card := by dsimp [L]; omega
          obtain ⟨T₀, v, H, hpoly, hT₀, hv, hH, hsT₀, hsv, hsH, hdisjvH, hvlo, hvhi, hleaf, hv1⟩ :=
            T.exists_centroid_split hT hL_pos hgt2L
          -- Recurse on `T₀` (strictly fewer leaves since `1 ≤ v.leafCount`).
          have hT₀_lt : T₀.leafCount < s := by omega
          obtain ⟨L₀, hL₀_len, hL₀_sum⟩ := ihs T₀.leafCount hT₀_lt T₀ rfl hT₀ (hsT₀.trans hTU)
          -- For `v * H`: either `(v.xSupp ∪ H.xSupp)` misses `≥ B` vars of `U`, or `|H.xSupp| ≥ B`!
          by_cases hmissVH : B ≤ (U \ (v.xSupp ∪ H.xSupp)).card
          · let termVH : RazTerm F' n (k + 1) B U :=
              ⟨v.poly * H.poly, Or.inl ⟨v.xSupp ∪ H.xSupp,
                Finset.union_subset (hsv.trans hTU) (hsH.trans hTU), hmissVH,
                fun j hj => by
                  rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hj) with h1 | h2
                  · exact Finset.mem_union_left _ (v.mem_xSupp_of_mem_vars j h1)
                  · exact Finset.mem_union_right _ (H.mem_xSupp_of_mem_vars j h2)⟩⟩
            refine ⟨termVH :: L₀, by simp; omega, by simp [termVH, hpoly, ← hL₀_sum, add_comm]⟩
          · -- `|H.xSupp| ≥ B`, and `|v.xSupp| ≥ L ≥ 2 * 3^k * B`; apply `ihk` to `v` on `v.xSupp`!
            have hHgeB : B ≤ H.xSupp.card := by
              have hsub : v.xSupp ∪ H.xSupp ⊆ U :=
                Finset.union_subset (hsv.trans hTU) (hsH.trans hTU)
              have hsdiff := Finset.card_sdiff_of_subset hsub
              have hunion := Finset.card_union_of_disjoint hdisjvH
              dsimp [L] at hvhi; omega
            obtain ⟨Lv, hLv_len, hLv_sum⟩ := ihk v.xSupp v hv Finset.Subset.rfl (hL_ge.trans hvlo)
            -- Lift each `RazTerm` of `v` (on `v.xSupp` with `k` blocks) to `v * H` (on `U` with `k
            -- + 1` blocks)!
            let liftTerm (t : RazTerm F' n k B v.xSupp) : RazTerm F' n (k + 1) B U :=
              ⟨t.poly * H.poly, by
                rcases t.isSmallOrProduct with ⟨U', hU'v, hU'miss, hU'vars⟩ |
                    ⟨G, P, R, PR, hGdisj, hGU, hGB, hRU, hGR, hPvars, hPRvars, htpoly⟩
                · left
                  refine ⟨U' ∪ H.xSupp,
                    Finset.union_subset (hU'v.trans (hsv.trans hTU)) (hsH.trans hTU),
                    ?_, fun j hj => by
                      rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hj) with h1 | h2
                      · exact Finset.mem_union_left _ (hU'vars j h1)
                      · exact Finset.mem_union_right _ (H.mem_xSupp_of_mem_vars j h2)⟩
                  have hsub_miss : v.xSupp \ U' ⊆ U \ (U' ∪ H.xSupp) := by
                    intro j hj
                    obtain ⟨hjv, hjnotU'⟩ := Finset.mem_sdiff.1 hj
                    refine Finset.mem_sdiff.2 ⟨hsv.trans hTU hjv, ?_⟩
                    rw [Finset.mem_union]; rintro (h1 | h2)
                    · exact hjnotU' h1
                    · exact Finset.disjoint_left.1 hdisjvH hjv h2
                  exact hU'miss.trans (Finset.card_le_card hsub_miss)
                · right
                  let G' : Fin (k + 1) → Finset (Fin (2 * (n / 2))) := Fin.lastCases H.xSupp G
                  let P' : Fin (k + 1) → MvPolynomial (Fin (Fintype.card (PairIdx n) + n)) F' :=
                    Fin.lastCases H.poly P
                  refine ⟨G', P', R, PR, ?_, ?_, ?_, hRU.trans (hsv.trans hTU), ?_, ?_, hPRvars, ?_⟩
                  · intro r₁ r₂ hne
                    refine Fin.lastCases (fun r₂ hne => ?_) (fun r₁ r₂ hne => ?_) r₁ r₂ hne
                    · refine Fin.lastCases (fun h => absurd rfl h) (fun r₂ _ => ?_) r₂ hne
                      change Disjoint (G' (Fin.last k)) (G' r₂.castSucc)
                      simpa [G'] using hdisjvH.symm.mono_right (hGU r₂)
                    · refine Fin.lastCases (fun _ => ?_) (fun r₂ hne => ?_) r₂ hne
                      · change Disjoint (G' r₁.castSucc) (G' (Fin.last k))
                        simpa [G'] using hdisjvH.mono_left (hGU r₁)
                      · change Disjoint (G' r₁.castSucc) (G' r₂.castSucc)
                        simpa [G'] using hGdisj (fun h => hne (congrArg Fin.castSucc h))
                  · intro r
                    refine Fin.lastCases (by simpa [G'] using hsH.trans hTU)
                      (fun r => by simpa [G'] using (hGU r).trans (hsv.trans hTU)) r
                  · intro r
                    refine Fin.lastCases (by simpa [G'] using hHgeB)
                      (fun r => by simpa [G'] using hGB r) r
                  · intro r
                    refine Fin.lastCases (by simpa [G'] using hdisjvH.symm.mono_right hRU)
                      (fun r => by simpa [G'] using hGR r) r
                  · intro r
                    refine Fin.lastCases (fun j hj => ?_) (fun r j hj => ?_) r
                    · simp only [G', P', Fin.lastCases_last] at hj ⊢
                      exact H.mem_xSupp_of_mem_vars j hj
                    · simp only [G', P', Fin.lastCases_castSucc] at hj ⊢
                      exact hPvars r j hj
                  · rw [Fin.prod_univ_castSucc]
                    simp only [P', Fin.lastCases_castSucc, Fin.lastCases_last, htpoly]
                    ring⟩
            refine ⟨L₀ ++ Lv.map liftTerm, by simp; omega, ?_⟩
            rw [List.map_append, List.sum_append, ← hL₀_sum, List.map_map]
            have hsum_lift : ∀ L' : List (RazTerm F' n k B v.xSupp),
                (L'.map (RazTerm.poly ∘ liftTerm)).sum =
                  (L'.map RazTerm.poly).sum * H.poly := fun L' => by
              induction L' with
              | nil => simp
              | cons a as iha => simp [liftTerm, iha, add_mul]
            rw [hsum_lift Lv, ← hLv_sum, hpoly]

/-- Substitute `0` for every `@pairXVar n ⟨j.1, _⟩` with `j ∉ U` inside an `SPFormula`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def restrictXFormula {F' : Type*} [CommRing F'] {n : ℕ}
    (U : Finset (Fin (2 * (n / 2))))
    (Φ : SPFormula F' (Fintype.card (PairIdx n) + n)) :
    SPFormula F' (Fintype.card (PairIdx n) + n) := by
  classical
  let ρ : Fin (Fintype.card (PairIdx n) + n) →
      Fin (Fintype.card (PairIdx n) + n) ⊕ F' := fun v =>
    if h : ∃ j : Fin (2 * (n / 2)), @pairXVar n ⟨j.1, by omega⟩ = v ∧ j ∉ U then .inr 0
    else .inl v
  exact SPFormula.substFormula (SPFormula.constInput ρ) Φ

theorem restrictXFormula_props {F' : Type*} [CommRing F'] {n : ℕ}
    (U : Finset (Fin (2 * (n / 2))))
    (Φ : SPFormula F' (Fintype.card (PairIdx n) + n))
    (hΦml : IsMultilinearFormula Φ) (hsub : xSupport Φ ⊆ U) :
    (restrictXFormula U Φ).polynomial = Φ.polynomial ∧
    (restrictXFormula U Φ).nodeCount ≤ Φ.nodeCount ∧
    (restrictXFormula U Φ).productDepth ≤ Φ.productDepth ∧
    IsMultilinearFormula (restrictXFormula U Φ) ∧
    (∀ (j : Fin (2 * (n / 2))), j ∉ U →
      ∀ G : SPFormula F' (Fintype.card (PairIdx n) + n),
        G = restrictXFormula U Φ → @pairXVar n ⟨j.1, by omega⟩ ∉ G.polynomial.vars) := by
  classical
  let ρ : Fin (Fintype.card (PairIdx n) + n) →
      Fin (Fintype.card (PairIdx n) + n) ⊕ F' := fun v =>
    if ∃ j : Fin (2 * (n / 2)), @pairXVar n ⟨j.1, by omega⟩ = v ∧ j ∉ U then .inr 0
    else .inl v
  have hρ_eq : restrictXFormula U Φ = SPFormula.substFormula (SPFormula.constInput ρ) Φ := by
    dsimp only [restrictXFormula, ρ]
    congr 1
  have hinj : ∀ v₁ v₂ u, ρ v₁ = .inl u → ρ v₂ = .inl u → v₁ = v₂ := by
    intro v₁ v₂ u h1 h2
    dsimp [ρ] at h1 h2
    split_ifs at h1; simp at h1
    split_ifs at h2; simp at h2
    exact h1.trans h2.symm
  have hpoly : (restrictXFormula U Φ).polynomial = Φ.polynomial := by
    rw [hρ_eq, SPFormula.polynomial_substFormula]
    simp only [SPFormula.polynomial_constInput]
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply Φ.polynomial]
    rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvv : v ∈ Φ.polynomial.vars := (MvPolynomial.mem_vars_iff_mem_support _).2 ⟨d, hd, hv⟩
    congr 1; dsimp [ρ]
    split_ifs with h
    · obtain ⟨j, rfl, hjnotU⟩ := h
      exact absurd (hsub (Finset.mem_filter.2 ⟨mem_univ _, hvv⟩)) hjnotU
    · rfl
  have hnodes : (restrictXFormula U Φ).nodeCount ≤ Φ.nodeCount := by
    rw [hρ_eq]
    exact (SPFormula.nodeCount_substFormula_le (G := SPFormula.constInput ρ) (S := 1)
      (fun v => by rcases hρv : ρ v with a | b <;> simp [SPFormula.constInput, hρv]) le_rfl Φ).trans
      (by simp)
  have hpd : (restrictXFormula U Φ).productDepth ≤ Φ.productDepth := by
    rw [hρ_eq]
    exact SPFormula.productDepth_substFormula_le (G := SPFormula.constInput ρ) (B := 0)
      (fun v => by rcases hρv : ρ v with a | b <;> simp [SPFormula.constInput, hρv]) Φ
  have hml : IsMultilinearFormula (restrictXFormula U Φ) := by
    rw [hρ_eq]; exact hΦml.substConst_inj hinj
  refine ⟨hpoly, hnodes, hpd, hml, fun j hj G hG => ?_⟩
  subst hG; rw [hpoly]
  intro hmem
  exact hj (hsub (Finset.mem_filter.2 ⟨mem_univ _, hmem⟩))

/-- Convert any multilinear `SPFormula` on `Fin (card (PairIdx n) + n)` into an `IsDisjointMul`
`BinML` tree computing the same polynomial with `leafCount ≤ nodeCount` and `xSupp ⊆ U` whenever
`xSupport Φ ⊆ U`. -/
theorem exists_binML_of_spFormula {F' : Type*} [Field F'] {n : ℕ}
    (Φ : SPFormula F' (Fintype.card (PairIdx n) + n)) (hΦ : IsMultilinearFormula Φ)
    (U : Finset (Fin (2 * (n / 2)))) (hU : xSupport Φ ⊆ U) :
    ∃ T : BinML F' n,
      T.poly = Φ.polynomial ∧ T.IsDisjointMul ∧ T.leafCount ≤ Φ.nodeCount ∧ T.xSupp ⊆ U := by
  classical
  -- Strong induction on `Φ.nodeCount`.
  suffices hstrong : ∀ s : ℕ, ∀ (Φ : SPFormula F' (Fintype.card (PairIdx n) + n)),
      Φ.nodeCount = s → IsMultilinearFormula Φ →
      ∀ U : Finset (Fin (2 * (n / 2))), xSupport Φ ⊆ U →
      ∃ T : BinML F' n,
        T.poly = Φ.polynomial ∧ T.IsDisjointMul ∧ T.leafCount ≤ Φ.nodeCount ∧ T.xSupp ⊆ U by
    exact hstrong Φ.nodeCount Φ rfl hΦ U hU
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ihs =>
    intro Φ hΦs hΦ U hU
    by_cases h0 : Φ.polynomial = 0
    · exact ⟨.zero, by simp [BinML.poly, h0], trivial, Nat.zero_le _, Finset.empty_subset _⟩
    · let ρU : Fin (Fintype.card (PairIdx n) + n) →
          Fin (Fintype.card (PairIdx n) + n) ⊕ F' := fun v =>
        if ∃ j : Fin (2 * (n / 2)), @pairXVar n ⟨j.1, by omega⟩ = v ∧ j ∉ U then .inr 0
        else .inl v
      have hρU_inj : ∀ v₁ v₂ u, ρU v₁ = .inl u → ρU v₂ = .inl u → v₁ = v₂ := by
        intro v₁ v₂ u h1 h2
        dsimp [ρU] at h1 h2
        split_ifs at h1; simp at h1
        split_ifs at h2; simp at h2
        exact h1.trans h2.symm
      have hsub_ρU : ∀ (Ψ : SPFormula F' (Fintype.card (PairIdx n) + n)),
          xSupport (SPFormula.substFormula (SPFormula.constInput ρU) Ψ) ⊆ U := by
        intro Ψ j hj
        have hmem := (Finset.mem_filter.1 hj).2
        rw [SPFormula.polynomial_substFormula] at hmem
        by_contra hjnotU
        have hnot_vars : @pairXVar n ⟨j.1, by omega⟩ ∉
            (aeval (fun v => (SPFormula.constInput ρU v).polynomial) Ψ.polynomial).vars := by
          intro hv
          have hsub := vars_aeval_subset _ _ hv
          obtain ⟨v, _, hv2⟩ := Finset.mem_biUnion.1 hsub
          rw [SPFormula.polynomial_constInput] at hv2
          dsimp [ρU] at hv2
          split_ifs at hv2 with h
          · simp at hv2
          · rw [Sum.elim_inl] at hv2
            have hveq : @pairXVar n ⟨j.1, by omega⟩ = v :=
              Finset.mem_singleton.1 (vars_X_subset v hv2)
            exact h ⟨j, hveq, hjnotU⟩
        exact hnot_vars hmem
      cases hΦ with
      | input i =>
        by_cases hex : ∃ j : Fin (2 * (n / 2)), @pairXVar n ⟨j.1, by omega⟩ = i
        · obtain ⟨j, hji⟩ := hex
          have hjU : j ∈ U := hU (Finset.mem_filter.2 ⟨mem_univ _, by
            rw [← hji]; simp [SPFormula.polynomial_input]⟩)
          refine ⟨.leaf (X i) {j} (fun j' hj' => ?_) (by simp),
            rfl, trivial, by simp [BinML.leafCount, Formula.nodeCount_input],
            Finset.singleton_subset_iff.2 hjU⟩
          have hveq := (Finset.mem_singleton.1 (vars_X_subset _ hj')).trans hji.symm
          have hji' : j' = j :=
            Fin.ext (by simpa using congrArg Fin.val (pairXVar_injective n hveq))
          exact Finset.mem_singleton.2 hji'
        · refine ⟨.leaf (X i) ∅ (fun j' hj' => ?_) (by simp),
            rfl, trivial, by simp [BinML.leafCount, Formula.nodeCount_input], Finset.empty_subset _⟩
          have hveq := Finset.mem_singleton.1 (vars_X_subset _ hj')
          exact absurd ⟨j', hveq⟩ hex
      | gate op args hargs hml =>
        cases op with
        | const a =>
          exact ⟨.leaf (MvPolynomial.C a) ∅ (by simp) (by simp), rfl, trivial,
            by simp [BinML.leafCount], Finset.empty_subset _⟩
        | add r c =>
          let args' (j : Fin r) := SPFormula.substFormula (SPFormula.constInput ρU) (args j)
          have hpoly_eq : SPFormula.polynomial (Formula.gate (SigmaPiOp.add r c) args) =
              ∑ j : Fin r, MvPolynomial.C (c j) * (args' j).polynomial := by
            have hres := (restrictXFormula_props U (.gate (.add r c) args)
              (.gate (.add r c) args hargs hml) hU).1
            rw [← hres]
            simp [restrictXFormula, SPFormula.substFormula, Formula.gate_bind,
              SPFormula.polynomial_add, args', ρU]
          have hchild : ∀ j : Fin r, ∃ T : BinML F' n,
              T.poly = (args' j).polynomial ∧ T.IsDisjointMul ∧
              T.leafCount ≤ (args j).nodeCount ∧ T.xSupp ⊆ U := fun j => by
            have hle : (args' j).nodeCount ≤ (args j).nodeCount :=
              (SPFormula.nodeCount_substFormula_le (G := SPFormula.constInput ρU) (S := 1)
                (fun v => by rcases hρv : ρU v with a | b <;> simp [SPFormula.constInput, hρv])
                le_rfl (args j)).trans (by simp)
            have hlt : (args' j).nodeCount < s := by
              have hsum : (args j).nodeCount ≤ ∑ t : Fin r, (args t).nodeCount :=
                Finset.single_le_sum (f := fun t : Fin r => (args t).nodeCount)
                  (fun _ _ => Nat.zero_le _) (mem_univ j)
              rw [Formula.nodeCount_gate] at hΦs
              change (∑ t : Fin r, (args t).nodeCount) + 1 = s at hΦs
              omega
            obtain ⟨T, hp, hd, hl, hs⟩ := ihs (args' j).nodeCount hlt (args' j) rfl
              ((hargs j).substConst_inj hρU_inj) U (hsub_ρU (args j))
            exact ⟨T, hp, hd, hl.trans hle, hs⟩
          choose Ts hTp hTd hTl hTs using hchild
          have hfold : ∀ k (hk : k ≤ r), ∃ T : BinML F' n,
              T.poly = ∑ j : Fin k, MvPolynomial.C (c ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) *
                (args' ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).polynomial ∧
              T.IsDisjointMul ∧
              T.leafCount ≤ ∑ j : Fin k, (args ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).nodeCount ∧
              T.xSupp ⊆ U := by
            intro k
            induction k with
            | zero => intro _; exact ⟨.zero, by simp [BinML.poly], trivial,
              by simp [BinML.leafCount], Finset.empty_subset _⟩
            | succ k ihk =>
              intro hk
              obtain ⟨Tpre, hp, hd, hl, hs⟩ := ihk (by omega)
              let lastJ : Fin r := ⟨k, hk⟩
              refine ⟨.add 1 (c lastJ) Tpre (Ts lastJ), ?_, ⟨hd, hTd lastJ⟩, ?_,
                Finset.union_subset hs (hTs lastJ)⟩
              · rw [Fin.sum_univ_castSucc, BinML.poly, map_one, one_mul, hp, hTp lastJ]; rfl
              · rw [Fin.sum_univ_castSucc, BinML.leafCount]
                exact Nat.add_le_add hl (hTl lastJ)
          obtain ⟨T, hp, hd, hl, hs⟩ := hfold r le_rfl
          refine ⟨T, hp.trans hpoly_eq.symm, hd, hl.trans ?_, hs⟩
          rw [Formula.nodeCount_gate]
          change (∑ j : Fin r, (args ⟨j.1, Nat.lt_of_lt_of_le j.2 le_rfl⟩).nodeCount) ≤
            (∑ t : Fin r, (args t).nodeCount) + 1
          have hsum_eq : (∑ j : Fin r, (args ⟨j.1, Nat.lt_of_lt_of_le j.2 le_rfl⟩).nodeCount) =
              ∑ t : Fin r, (args t).nodeCount := rfl
          omega
        | mul r =>
          have hnz : ∀ j : Fin r, (args j).polynomial ≠ 0 := fun j hj0 => by
            apply h0
            change ∏ t : Fin r, (args t).polynomial = 0
            exact Finset.prod_eq_zero (mem_univ j) hj0
          have hdisj_vars : Pairwise (Disjoint on fun j : Fin r => xSupport (args j)) := by
            have hpd := pairwiseDisjoint_vars_of_isMultilinear_prod (Finset.univ : Finset (Fin r))
              (fun j => (args j).polynomial) hml (fun j _ => hnz j)
            intro j₁ j₂ hne
            change Disjoint (xSupport (args j₁)) (xSupport (args j₂))
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            exact Finset.disjoint_left.1 (hpd (mem_univ j₁) (mem_univ j₂) hne)
              (Finset.mem_filter.1 hx₁).2 (Finset.mem_filter.1 hx₂).2
          have hxsub_U : ∀ j : Fin r, xSupport (args j) ⊆ U := fun j x hx => by
            apply hU
            let vx := @pairXVar n ⟨x.1, by omega⟩
            refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
            have hdeg_pos : 1 ≤ (args j).polynomial.degreeOf vx := by
              obtain ⟨d, hd, hdx⟩ :=
                (MvPolynomial.mem_vars_iff_mem_support _).1 (Finset.mem_filter.1 hx).2
              have h1 := MvPolynomial.le_degreeOf_of_mem_support vx hd
              have h2 : 1 ≤ d vx := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hdx)
              omega
            have hprod_eq : SPFormula.polynomial (Formula.gate (SigmaPiOp.mul r) args) =
                (args j).polynomial * ∏ t ∈ Finset.univ.erase j, (args t).polynomial := by
              change ∏ t : Fin r, (args t).polynomial = _
              exact (Finset.mul_prod_erase Finset.univ (fun t => (args t).polynomial)
                (mem_univ j)).symm
            have hrest_nz : ∏ t ∈ Finset.univ.erase j, (args t).polynomial ≠ 0 :=
              Finset.prod_ne_zero_iff.2 fun t _ => hnz t
            have hdeg_prod := degreeOf_mul_eq_of_ne_zero vx (hnz j) hrest_nz
            rw [← hprod_eq] at hdeg_prod
            have hpos : 0 < (SPFormula.polynomial (Formula.gate (SigmaPiOp.mul r) args)).degreeOf
                vx := by rw [hdeg_prod]; omega
            set Gp := SPFormula.polynomial (Formula.gate (SigmaPiOp.mul r) args)
            rw [MvPolynomial.degreeOf_eq_sup] at hpos
            obtain ⟨d, hd, hdp⟩ : ∃ d ∈ Gp.support, 0 < d vx := by
              by_contra hall; push Not at hall
              have hle0 : Gp.support.sup (fun d => d vx) = 0 :=
                Nat.eq_zero_of_le_zero
                  (Finset.sup_le fun d hd => Nat.le_zero.2 (Nat.eq_zero_of_le_zero (hall d hd)))
              exact Nat.not_lt_zero _ (hle0 ▸ hpos)
            exact (MvPolynomial.mem_vars_iff_mem_support _).2
              ⟨d, hd, Finsupp.mem_support_iff.2 (Nat.ne_of_gt hdp)⟩
          have hchild : ∀ j : Fin r, ∃ T : BinML F' n,
              T.poly = (args j).polynomial ∧ T.IsDisjointMul ∧
              T.leafCount ≤ (args j).nodeCount ∧ T.xSupp ⊆ xSupport (args j) := fun j => by
            have hlt : (args j).nodeCount < s := by
              have hsum : (args j).nodeCount ≤ ∑ t : Fin r, (args t).nodeCount :=
                Finset.single_le_sum (f := fun t : Fin r => (args t).nodeCount)
                  (fun _ _ => Nat.zero_le _) (mem_univ j)
              rw [Formula.nodeCount_gate] at hΦs
              change (∑ t : Fin r, (args t).nodeCount) + 1 = s at hΦs
              omega
            exact ihs (args j).nodeCount hlt (args j) rfl (hargs j)
              (xSupport (args j)) Finset.Subset.rfl
          choose Ts hTp hTd hTl hTs using hchild
          have hfold : ∀ k (hk : k ≤ r), ∃ T : BinML F' n,
              T.poly = ∏ j : Fin k, (args ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).polynomial ∧
              T.IsDisjointMul ∧
              T.leafCount ≤ (if k = 0 then 1 else
                ∑ j : Fin k, (args ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).nodeCount) ∧
              T.xSupp ⊆ (Finset.univ : Finset (Fin k)).biUnion fun j =>
                xSupport (args ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) := by
            intro k
            induction k with
            | zero =>
              intro _
              exact ⟨.leaf 1 ∅ (by simp) (by simp), by simp [BinML.poly], trivial,
                by simp [BinML.leafCount], Finset.empty_subset _⟩
            | succ k ihk =>
              intro hk
              let lastJ : Fin r := ⟨k, hk⟩
              cases k with
              | zero =>
                refine ⟨Ts lastJ, by simp [hTp lastJ, lastJ], hTd lastJ, by simp [hTl lastJ, lastJ],
                  by simpa [lastJ] using hTs lastJ⟩
              | succ k' =>
                obtain ⟨Tpre, hp, hd, hl, hs⟩ := ihk (by omega)
                have hdisj_step : Disjoint Tpre.xSupp (Ts lastJ).xSupp := by
                  refine ((Finset.disjoint_biUnion_left _ _ _).2 fun j _ => ?_).mono hs (hTs lastJ)
                  exact hdisj_vars (fun h => by
                    have := congrArg Fin.val h; dsimp [lastJ] at this; omega)
                refine ⟨.mul Tpre (Ts lastJ), ?_, ⟨hd, hTd lastJ, hdisj_step⟩, ?_, ?_⟩
                · rw [Fin.prod_univ_castSucc, BinML.poly, hp, hTp lastJ]; rfl
                · rw [BinML.leafCount, Fin.sum_univ_castSucc]
                  simp only [Nat.succ_ne_zero, ↓reduceIte] at hl ⊢
                  exact Nat.add_le_add hl (hTl lastJ)
                · rw [BinML.xSupp]
                  refine Finset.union_subset (hs.trans ?_) ((hTs lastJ).trans ?_)
                  · refine Finset.biUnion_subset.2 fun j _ => ?_
                    have hidx : (⟨j.1, Nat.lt_of_lt_of_le j.2 (by omega)⟩ : Fin r) =
                        ⟨(Fin.castSucc j).1, Nat.lt_of_lt_of_le (Fin.castSucc j).2 hk⟩ :=
                      Fin.ext rfl
                    rw [hidx]
                    exact Finset.subset_biUnion_of_mem
                      (fun j' : Fin (k' + 2) => xSupport (args ⟨j'.1,
                        Nat.lt_of_lt_of_le j'.2 hk⟩))
                      (mem_univ (Fin.castSucc j))
                  · have hidx : lastJ =
                        ⟨(Fin.last (k' + 1)).1, Nat.lt_of_lt_of_le (Fin.last (k' + 1)).2 hk⟩ :=
                      Fin.ext rfl
                    rw [hidx]
                    exact Finset.subset_biUnion_of_mem
                      (fun j' : Fin (k' + 2) => xSupport (args ⟨j'.1,
                        Nat.lt_of_lt_of_le j'.2 hk⟩))
                      (mem_univ (Fin.last (k' + 1)))
          obtain ⟨T, hp, hd, hl, hs⟩ := hfold r le_rfl
          refine ⟨T, hp, hd, hl.trans ?_, hs.trans (Finset.biUnion_subset.2 fun j _ => hxsub_U j)⟩
          rw [Formula.nodeCount_gate]
          change (if r = 0 then 1 else
            ∑ j : Fin r, (args ⟨j.1, Nat.lt_of_lt_of_le j.2 le_rfl⟩).nodeCount) ≤
            (∑ t : Fin r, (args t).nodeCount) + 1
          have hsum_eq : (∑ j : Fin r, (args ⟨j.1, Nat.lt_of_lt_of_le j.2 le_rfl⟩).nodeCount) =
              ∑ t : Fin r, (args t).nodeCount := rfl
          split_ifs <;> omega

end BinML

/-! ### Theorem 5 Part 3a: General Multilinear Formula `n ^ Ω(log n)` Lower Bound -/

/-- Auxiliary: evaluating `p` under `σ_χ` (mapping `@pairXVar n ⟨j, _⟩ ↦ X j` and all other vars to
constants) maps every `x`-variable inside `p.vars` to `U`. -/
private theorem vars_aeval_matchingSubst_subset {F' : Type*} [CommRing F'] {n : ℕ}
    (σ : Fin (Fintype.card (PairIdx n) + n) → Fin (2 * (n / 2)) ⊕ F')
    (hσ : ∀ v, (∃ j : Fin (2 * (n / 2)), v = @pairXVar n ⟨j.1, by omega⟩ ∧ σ v = .inl j) ∨
      ∃ c, σ v = .inr c)
    (U : Finset (Fin (2 * (n / 2))))
    {p : MvPolynomial (Fin (Fintype.card (PairIdx n) + n)) F'}
    (hp : ∀ j : Fin (2 * (n / 2)), @pairXVar n ⟨j.1, by omega⟩ ∈ p.vars → j ∈ U) :
    (aeval (fun v => (σ v).elim X MvPolynomial.C) p).vars ⊆ U := by
  intro j hj
  have hsub := vars_aeval_subset _ _ hj
  obtain ⟨v, hv, hv2⟩ := Finset.mem_biUnion.1 hsub
  rcases hσ v with ⟨j', rfl, hσv⟩ | ⟨c, hσv⟩
  · rw [hσv, Sum.elim_inl] at hv2
    have hEq := Finset.mem_singleton.1 (vars_X_subset _ hv2)
    subst hEq
    exact hp j hv
  · rw [hσv, Sum.elim_inr, vars_C] at hv2
    exact absurd hv2 (Finset.notMem_empty _)

/-- **Raz (2009) lower bound for general multilinear formulas computing the matching inverse**:
for every `n` with `k = Nat.log 3 (Nat.sqrt (2 * (n / 2))) ≥ 24` (holds for all large `n`), given
`α` from `exists_good_matching_alpha` and `β ∈ F' \ F`, any multilinear `SPFormula` computing the
multilinear inverse of `matchingHardPoly α β` has
`2 ^ (k ^ 2 / 16) ≤ Φ.nodeCount * (2 * (n / 2) + 1)` — hence `n ^ Ω(log n)`. -/
theorem raz_general_multilinear_formula_lower_bound {F F' : Type*} [Field F] [Field F']
    [Algebra F F'] {n : ℕ} {β : F'} (hβ : β ∉ Set.range (algebraMap F F'))
    (α : PairIdx n → F)
    (hgood : ∀ (Y : Finset (Fin n)),
      Y ⊆ univ.filter (fun i : Fin n => i.1 < 2 * (n / 2)) →
      Y.card = n / 2 →
      let W := univ.filter (fun i : Fin n => i.1 < 2 * (n / 2)) \ Y
      ∀ (hY : Y.card = n / 2) (hW : W.card = n / 2) (hdisj : Disjoint Y W)
        (U : Finset (Fin (n / 2))),
        (restrictedLinearInversePoly (fun r => α (canonicalMatching Y W hY hW hdisj r)) β U).coeff
          (subsetDeg U) ≠ 0)
    (hk24 : 24 ≤ Nat.log 3 (Nat.sqrt (2 * (n / 2))))
    (Φ : SPFormula F' (Fintype.card (PairIdx n) + n))
    (hΦml : IsMultilinearFormula Φ)
    (hΦinv : ∀ a : BitString (Fintype.card (PairIdx n) + n),
      MvPolynomial.eval (bitPoint a) Φ.polynomial =
        (MvPolynomial.eval (bitPoint a) (matchingHardPoly α β))⁻¹) :
    let m := n / 2
    let k := Nat.log 3 (Nat.sqrt (2 * m))
    (2 : ℝ) ^ ((k ^ 2 : ℝ) / 16) ≤ (Φ.nodeCount : ℝ) * ((2 * m + 1 : ℕ) : ℝ) := by
  classical
  set m := n / 2
  set N0 := 2 * m
  set k := Nat.log 3 (Nat.sqrt N0)
  set B := N0 / (2 * 3 ^ k)
  have h3k_le : 3 ^ k ≤ Nat.sqrt N0 := Nat.pow_log_le_self 3 (by
    intro h0; have hk0 : k = 0 := by dsimp [k]; rw [h0, Nat.log_zero_right]
    omega)
  have hsqrt_sq : Nat.sqrt N0 * Nat.sqrt N0 ≤ N0 := Nat.sqrt_le N0
  have h3k_ge : 3 ^ 24 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk24
  have hB_ge : 3 ^ k / 2 ≤ B := by
    have h1 : 3 ^ k * 3 ^ k ≤ N0 := (Nat.mul_le_mul h3k_le h3k_le).trans hsqrt_sq
    have h2 : (3 ^ k / 2) * (2 * 3 ^ k) ≤ 3 ^ k * 3 ^ k := by
      have : (3 ^ k / 2) * 2 ≤ 3 ^ k := Nat.div_mul_le_self _ 2
      nlinarith
    exact (Nat.le_div_iff_mul_le (by positivity)).2 (h2.trans h1)
  have hB_pos : 1 ≤ B := by
    have : 2 ≤ 3 ^ 24 := by norm_num
    omega
  have h23kB : 2 * 3 ^ k * B ≤ (Finset.univ : Finset (Fin N0)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_div_le N0 (2 * 3 ^ k)
  -- Convert `Φ` to `BinML` and apply Raz's log-product decomposition on `Finset.univ`.
  obtain ⟨T, hTpoly, hTdisj, hTleaf, _⟩ :=
    BinML.exists_binML_of_spFormula Φ hΦml Finset.univ (Finset.subset_univ _)
  obtain ⟨L, hLlen, hLsum⟩ := BinML.exists_raz_decomposition (k := k) (B := B) hB_pos
    Finset.univ T hTdisj (Finset.subset_univ _) h23kB
  set t := 16 * k
  -- Build the union of bad colourings over all `k`-block terms in `L`!
  let isProd (r : Fin L.length) : Prop :=
    ∃ (G : Fin k → Finset (Fin N0)), Pairwise (Disjoint on G) ∧ (∀ j, B ≤ (G j).card) ∧
      ∃ (P : Fin k → MvPolynomial (Fin (Fintype.card (PairIdx n) + n)) F')
        (R : Finset (Fin N0)) (PR : MvPolynomial (Fin (Fintype.card (PairIdx n) + n)) F'),
        (∀ j, G j ⊆ Finset.univ) ∧ R ⊆ Finset.univ ∧ (∀ j, Disjoint (G j) R) ∧
        (∀ j u, @pairXVar n ⟨u.1, by omega⟩ ∈ (P j).vars → u ∈ G j) ∧
        (∀ u, @pairXVar n ⟨u.1, by omega⟩ ∈ PR.vars → u ∈ R) ∧
        L[r].poly = (∏ j : Fin k, P j) * PR
  let badTerm (r : Fin L.length) : Finset (BitString N0) :=
    if h : isProd r then
      let G := Classical.choose h
      Finset.univ.filter fun χ : BitString N0 => #{j : Fin k | t ≤ imbal χ (G j)} < (k + 1) / 2
    else ∅
  let E : Finset (BitString N0) := Finset.univ.biUnion badTerm
  have h2pos : (0 : ℝ) < 2 := by norm_num
  -- Bound each `(badTerm r).card ≤ 2 ^ (-k^2 / 16) * 2 ^ N0`!
  have h3pow_dom : ∀ q : ℕ, 24 ≤ q → 8192 * q ^ 2 * 2 ^ ((q + 1) / 2) ≤ 3 ^ q := by
    intro q hq
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases h24 : 24 ≤ q
      · have ihq := ih h24
        have hpow2 : 2 ^ ((q + 1 + 1) / 2) ≤ 2 * 2 ^ ((q + 1) / 2) := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hquad : 2 * (q + 1) ^ 2 ≤ 3 * q ^ 2 := by nlinarith
        calc 8192 * (q + 1) ^ 2 * 2 ^ ((q + 1 + 1) / 2)
            ≤ 8192 * (q + 1) ^ 2 * (2 * 2 ^ ((q + 1) / 2)) :=
              Nat.mul_le_mul_left _ hpow2
          _ = 8192 * (2 * (q + 1) ^ 2) * 2 ^ ((q + 1) / 2) := by ring
          _ ≤ 8192 * (3 * q ^ 2) * 2 ^ ((q + 1) / 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hquad)
          _ = 3 * (8192 * q ^ 2 * 2 ^ ((q + 1) / 2)) := by ring
          _ ≤ 3 * 3 ^ q := Nat.mul_le_mul_left 3 ihq
          _ = 3 ^ (q + 1) := by rw [pow_succ']
      · have : q = 23 := by omega
        subst this
        norm_num
  have hbad_single : ∀ r : Fin L.length,
      ((badTerm r).card : ℝ) ≤ (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) * (2 : ℝ) ^ N0 := by
    intro r
    dsimp [badTerm]
    split_ifs with h
    · obtain ⟨hdisj, hGB, _⟩ := Classical.choose_spec h
      refine (card_disjoint_blocks_bad_le _ hdisj hGB).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h3k_le_2B : (3 : ℝ) ^ k ≤ 2 * ((B + 1 : ℕ) : ℝ) := by
        have : 3 ^ k ≤ 2 * (B + 1) := by omega
        exact_mod_cast this
      have hdom_nat := h3pow_dom k hk24
      have hdom_real : (8192 : ℝ) * (k : ℝ) ^ 2 * (2 : ℝ) ^ ((k + 1) / 2) ≤ (3 : ℝ) ^ k := by
        exact_mod_cast hdom_nat
      have hpow_half : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ ((k + 1) / 2) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have : k ≤ 2 * ((k + 1) / 2) := by omega
        have : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hsq : ((64 * (k : ℝ)) * (2 : ℝ) ^ ((k : ℝ) / 4)) ^ 2 ≤
          (√((B + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 4)) 2,
          ← Real.rpow_mul h2pos.le, Real.sq_sqrt (by positivity)]
        have hexp : (k : ℝ) / 4 * (2 : ℕ) = (k : ℝ) / 2 := by push_cast; ring
        rw [hexp]
        have hmul : (64 * (k : ℝ)) ^ 2 * (2 : ℝ) ^ ((k : ℝ) / 2) ≤
            (4096 : ℝ) * (k : ℝ) ^ 2 * (2 : ℝ) ^ ((k + 1) / 2) := by
          have : (64 * (k : ℝ)) ^ 2 = 4096 * (k : ℝ) ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hpow_half (by positivity)
        linarith
      have hsqrt_ge : (64 * (k : ℝ)) * (2 : ℝ) ^ ((k : ℝ) / 4) ≤ √((B + 1 : ℕ) : ℝ) :=
        le_of_sq_le_sq hsq (by positivity)
      have hratio : (16 * (k : ℝ)) / √((B + 1 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (-(2 : ℝ) - (k : ℝ) / 4) := by
        rw [div_le_iff₀ (by positivity)]
        have hstep : (2 : ℝ) ^ (-(2 : ℝ) - (k : ℝ) / 4) *
            ((64 * (k : ℝ)) * (2 : ℝ) ^ ((k : ℝ) / 4)) = 16 * (k : ℝ) := by
          calc (2 : ℝ) ^ (-(2 : ℝ) - (k : ℝ) / 4) * ((64 * (k : ℝ)) * (2 : ℝ) ^ ((k : ℝ) / 4))
              = (64 * (k : ℝ)) *
                  ((2 : ℝ) ^ (-(2 : ℝ) - (k : ℝ) / 4) * (2 : ℝ) ^ ((k : ℝ) / 4)) := by ring
            _ = (64 * (k : ℝ)) * (2 : ℝ) ^ (-(2 : ℝ)) := by
                  rw [← Real.rpow_add h2pos]; congr 2; ring
            _ = 16 * (k : ℝ) := by norm_num; ring
        calc (16 * (k : ℝ))
            = (2 : ℝ) ^ (-(2 : ℝ) - (k : ℝ) / 4) * ((64 * (k : ℝ)) * (2 : ℝ) ^ ((k : ℝ) / 4)) :=
              hstep.symm
          _ ≤ (2 : ℝ) ^ (-(2 : ℝ) - (k : ℝ) / 4) * √((B + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
      have hpow_le : ((16 * (k : ℝ)) / √((B + 1 : ℕ) : ℝ)) ^ ((k + 1) / 2) ≤
          (2 : ℝ) ^ ((-(2 : ℝ) - (k : ℝ) / 4) * (((k + 1) / 2 : ℕ) : ℝ)) := by
        calc ((16 * (k : ℝ)) / √((B + 1 : ℕ) : ℝ)) ^ ((k + 1) / 2)
            ≤ ((2 : ℝ) ^ (-(2 : ℝ) - (k : ℝ) / 4)) ^ ((k + 1) / 2) :=
              pow_le_pow_left₀ (by positivity) hratio _
          _ = (2 : ℝ) ^ ((-(2 : ℝ) - (k : ℝ) / 4) * (((k + 1) / 2 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
      have ht_cast : (t : ℝ) = 16 * (k : ℝ) := by simp [t]
      rw [ht_cast]
      calc (2 : ℝ) ^ k * ((16 * (k : ℝ)) / √((B + 1 : ℕ) : ℝ)) ^ ((k + 1) / 2)
          ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ ((-(2 : ℝ) - (k : ℝ) / 4) * (((k + 1) / 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (2 : ℝ) ^ ((k : ℝ) + (-(2 : ℝ) - (k : ℝ) / 4) * (((k + 1) / 2 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add h2pos]
        _ ≤ (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) := by
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            have hhalf : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : k ≤ 2 * ((k + 1) / 2))
            have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
            nlinarith
    · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  -- Proof by contradiction: assume `Φ.nodeCount * (2m + 1) < 2 ^ (k^2 / 16)`.
  by_contra hlt
  dsimp only at hlt
  push Not at hlt
  have hE_lt : (E.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (2 * m) := by
    have hE_le : (E.card : ℝ) ≤
      (L.length : ℝ) * (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) * (2 : ℝ) ^ N0 := by
      calc (E.card : ℝ) ≤ ∑ r : Fin L.length, ((badTerm r).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _r : Fin L.length, ((2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) * (2 : ℝ) ^ N0) :=
            Finset.sum_le_sum fun r _ => hbad_single r
        _ = (L.length : ℝ) * (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) * (2 : ℝ) ^ N0 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hLle : (L.length : ℝ) ≤ (Φ.nodeCount : ℝ) := by exact_mod_cast hLlen.trans hTleaf
    calc (E.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ)
        ≤ ((L.length : ℝ) * (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) * (2 : ℝ) ^ N0) * ((2 * m +
          1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hE_le (by positivity)
      _ = ((L.length : ℝ) * ((2 * m +
        1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) * (2 : ℝ) ^ N0 := by
          ring
      _ ≤ ((Φ.nodeCount : ℝ) * ((2 * m +
        1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) * (2 : ℝ) ^ N0 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLle (by positivity))
              (by positivity))
            (by positivity)
      _ < (2 : ℝ) ^ ((k ^ 2 : ℝ) / 16) * (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) * (2 : ℝ) ^ N0 := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (2 * m) := by
          rw [← Real.rpow_add h2pos, add_neg_cancel, Real.rpow_zero, one_mul]
  obtain ⟨χ, hχbal, hχnotE⟩ := exists_balanced_not_mem E hE_lt
  -- Instantiate the canonical matching for `(Y_χ, W_χ)`!
  let Y : Finset (Fin n) := (posPart χ Finset.univ).map
    ⟨fun j => ⟨j.1, by omega⟩, fun j₁ j₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let pref : Finset (Fin n) := univ.filter fun i : Fin n => i.1 < 2 * m
  have hYsub : Y ⊆ pref := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hi
    exact Finset.mem_filter.2 ⟨mem_univ _, j.2⟩
  have hYcard : Y.card = m := by
    rw [Finset.card_map, card_posPart_univ]
    exact hχbal
  let W := pref \ Y
  have hpref_card : pref.card = 2 * m := by
    refine (Finset.card_bij (s := pref) (t := (univ : Finset (Fin (2 * m))))
      (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.2 ⟨mem_univ _, j.2⟩, rfl⟩)).trans (by simp)
  have hWcard : W.card = m := by rw [Finset.card_sdiff_of_subset hYsub, hpref_card, hYcard]; omega
  have hdisjYW : Disjoint Y W := Finset.disjoint_sdiff
  -- Build the matching substitution `σ_χ : Fin (card (PairIdx n) + n) → Fin (2 * m) ⊕ F'`.
  let activePairs : Finset (PairIdx n) :=
    Finset.univ.image (canonicalMatching Y W hYcard hWcard hdisjYW)
  let σ_χ : Fin (Fintype.card (PairIdx n) + n) → Fin N0 ⊕ F' := fun v =>
    if h1 : v.1 < Fintype.card (PairIdx n) then
      let p := (pairIdxEquiv n).symm ⟨v.1, h1⟩
      if p ∈ activePairs then .inr 1 else .inr 0
    else
      let r := v.1 - Fintype.card (PairIdx n)
      if h2 : r < N0 then .inl ⟨r, h2⟩ else .inr 0
  let evalχ : MvPolynomial (Fin (Fintype.card (PairIdx n) + n)) F' →ₐ[F']
      MvPolynomial (Fin N0) F' :=
    aeval (fun v => (σ_χ v).elim X MvPolynomial.C)
  -- Lower bound: `partRelRank χ univ (evalχ Φ.polynomial) = 1`!
  have hrel_one : partRelRank χ Finset.univ (evalχ Φ.polynomial) = 1 := by
    let toPos : Fin m → posPart χ Finset.univ := fun r =>
      let y := Y.orderEmbOfFin hYcard r
      have hyY : y ∈ Y := Finset.orderEmbOfFin_mem Y hYcard r
      have hylt : y.1 < N0 := (Finset.mem_filter.1 (hYsub hyY)).2
      ⟨⟨y.1, hylt⟩, by
        obtain ⟨j, hjP, hjEq⟩ := Finset.mem_map.1 hyY
        have hEq : j = ⟨y.1, hylt⟩ := Fin.ext (congrArg Fin.val hjEq : j.1 = y.1)
        exact hEq ▸ hjP⟩
    let toNeg : Fin m → negPart χ Finset.univ := fun r =>
      let w := W.orderEmbOfFin hWcard r
      have hwW : w ∈ W := Finset.orderEmbOfFin_mem W hWcard r
      have hwlt : w.1 < N0 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hwW).1).2
      have hwnotY : w ∉ Y := (Finset.mem_sdiff.1 hwW).2
      ⟨⟨w.1, hwlt⟩, by
        refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
        by_contra hne
        have htrue : χ ⟨w.1, hwlt⟩ = true := by cases h : χ ⟨w.1, hwlt⟩ <;> simp_all
        apply hwnotY
        refine Finset.mem_map.2 ⟨⟨w.1, hwlt⟩, Finset.mem_filter.2 ⟨mem_univ _, htrue⟩, ?_⟩
        ext; rfl⟩
    have hPosCard : Fintype.card (Fin m) = Fintype.card (posPart χ Finset.univ) := by
      simp only [Fintype.card_fin, Fintype.card_coe, card_posPart_univ]
      exact hχbal.symm
    have hNegCard : Fintype.card (Fin m) = Fintype.card (negPart χ Finset.univ) := by
      simp only [Fintype.card_fin, Fintype.card_coe]
      have htot := posPart_add_negPart χ Finset.univ
      have hpos : (posPart χ Finset.univ).card = m := by rw [card_posPart_univ]; exact hχbal
      rw [Finset.card_univ, Fintype.card_fin] at htot
      omega
    have htoPos_inj : Function.Injective toPos := fun r₁ r₂ h => by
      have hval : (Y.orderEmbOfFin hYcard r₁).1 = (Y.orderEmbOfFin hYcard r₂).1 :=
        congrArg (fun x => x.1.1) h
      exact (Y.orderEmbOfFin hYcard).injective (Fin.ext hval)
    have htoNeg_inj : Function.Injective toNeg := fun r₁ r₂ h => by
      have hval : (W.orderEmbOfFin hWcard r₁).1 = (W.orderEmbOfFin hWcard r₂).1 :=
        congrArg (fun x => x.1.1) h
      exact (W.orderEmbOfFin hWcard).injective (Fin.ext hval)
    let eY : Fin m ≃ posPart χ Finset.univ :=
      Equiv.ofBijective toPos ((Fintype.bijective_iff_injective_and_card toPos).2 ⟨htoPos_inj,
        hPosCard⟩)
    let eW : Fin m ≃ negPart χ Finset.univ :=
      Equiv.ofBijective toNeg ((Fintype.bijective_iff_injective_and_card toNeg).2 ⟨htoNeg_inj,
        hNegCard⟩)
    refine partRelRank_eq_one_of_matching_inv χ eY eW
      (fun r => α (canonicalMatching Y W hYcard hWcard hdisjYW r)) hβ
      (hgood Y hYsub hYcard hYcard hWcard hdisjYW) (evalχ Φ.polynomial) fun a => ?_
    let a' : BitString (Fintype.card (PairIdx n) + n) := fun v =>
      if h1 : v.1 < Fintype.card (PairIdx n) then
        decide ((pairIdxEquiv n).symm ⟨v.1, h1⟩ ∈ activePairs)
      else
        let r := v.1 - Fintype.card (PairIdx n)
        if h2 : r < N0 then a ⟨r, h2⟩ else false
    have heval_eq : MvPolynomial.eval (bitPoint a) (evalχ Φ.polynomial) =
        MvPolynomial.eval (bitPoint a') Φ.polynomial := by
      dsimp [evalχ]
      change MvPolynomial.eval₂Hom (RingHom.id F') (bitPoint a)
          (aeval (fun v => (σ_χ v).elim X MvPolynomial.C) Φ.polynomial) =
        MvPolynomial.eval₂Hom (RingHom.id F') (bitPoint a') Φ.polynomial
      have hcomp : (MvPolynomial.eval₂Hom (RingHom.id F') (bitPoint a)).comp
          (aeval (fun v => (σ_χ v).elim X MvPolynomial.C)).toRingHom =
          MvPolynomial.eval₂Hom (RingHom.id F') (bitPoint a') := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro v
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            aeval_X, MvPolynomial.eval₂Hom_X']
          dsimp [σ_χ, bitPoint, a']
          split_ifs with h1 h2 h3
          · simp [bitVal, h2]
          · simp [bitVal, h2]
          · simp [bitPoint]
          · simp [bitVal]
      exact DFunLike.congr_fun hcomp Φ.polynomial
    rw [heval_eq, hΦinv a']
    congr 1
    rw [eval_matchingHardPoly]
    congr 1
    have hZ : ∀ p : PairIdx n, bitPoint a' (pairZVar p) =
        if p ∈ activePairs then (1 : F') else 0 := fun p => by
      have hlt : (pairZVar p).1 < Fintype.card (PairIdx n) := by
        rw [pairZVar_val]; exact (pairIdxEquiv n p).2
      have hinv : (pairIdxEquiv n).symm ⟨(pairZVar p).1, hlt⟩ = p := by
        have : (⟨(pairZVar p).1, hlt⟩ : Fin (Fintype.card (PairIdx n))) = pairIdxEquiv n p := by
          ext; exact pairZVar_val p
        rw [this, Equiv.symm_apply_apply]
      simp only [bitPoint, a', hlt, ↓reduceDIte, hinv]
      by_cases hp : p ∈ activePairs <;> simp [hp, bitVal]
    have hXY : ∀ r : Fin m, bitPoint a' (@pairXVar n (Y.orderEmbOfFin hYcard r)) =
        bitVal F' (a (eY r).1) := fun r => by
      have hnlt : ¬ (@pairXVar n (Y.orderEmbOfFin hYcard r)).1 < Fintype.card (PairIdx n) := by
        rw [pairXVar_val]; omega
      have hsub_eq : (@pairXVar n (Y.orderEmbOfFin hYcard r)).1 - Fintype.card (PairIdx n) =
          (Y.orderEmbOfFin hYcard r).1 := by rw [pairXVar_val]; omega
      have hlt : (Y.orderEmbOfFin hYcard r).1 < N0 :=
        (Finset.mem_filter.1 (hYsub (Finset.orderEmbOfFin_mem Y hYcard r))).2
      simp only [bitPoint, a', hnlt, ↓reduceDIte, hsub_eq, hlt]
      rfl
    have hXW : ∀ r : Fin m, bitPoint a' (@pairXVar n (W.orderEmbOfFin hWcard r)) =
        bitVal F' (a (eW r).1) := fun r => by
      have hnlt : ¬ (@pairXVar n (W.orderEmbOfFin hWcard r)).1 < Fintype.card (PairIdx n) := by
        rw [pairXVar_val]; omega
      have hsub_eq : (@pairXVar n (W.orderEmbOfFin hWcard r)).1 - Fintype.card (PairIdx n) =
          (W.orderEmbOfFin hWcard r).1 := by rw [pairXVar_val]; omega
      have hlt : (W.orderEmbOfFin hWcard r).1 < N0 :=
        (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.orderEmbOfFin_mem W hWcard r)).1).2
      simp only [bitPoint, a', hnlt, ↓reduceDIte, hsub_eq, hlt]
      rfl
    simp_rw [hZ]
    have hsum_active : (∑ p : PairIdx n, algebraMap F F' (α p) *
        (if p ∈ activePairs then (1 : F') else 0) *
        bitPoint a' (@pairXVar n p.1.1) * bitPoint a' (@pairXVar n p.1.2)) =
        ∑ p ∈ activePairs, algebraMap F F' (α p) *
          bitPoint a' (@pairXVar n p.1.1) * bitPoint a' (@pairXVar n p.1.2) := by
      have hfilt : (Finset.univ : Finset (PairIdx n)).filter (· ∈ activePairs) = activePairs := by
        ext p; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by
        simp only [Finset.mem_filter, mem_univ, true_and]; split_ifs <;> ring
    rw [hsum_active,
      Finset.sum_image (fun r₁ _ r₂ _ h => canonicalMatching_injective Y W hYcard hWcard hdisjYW h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases canonicalMatching_unordered_eq Y W hYcard hWcard hdisjYW r with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hXY r, hXW r]
    · rw [h1, h2, hXW r, hXY r]; ring
  -- Upper bound: `partRelRank χ univ (evalχ Φ.polynomial) < 1`!
  have hrel_lt : partRelRank χ Finset.univ (evalχ Φ.polynomial) < 1 := by
    rw [← hTpoly, hLsum]
    have hsum_list : ∀ M : List (BinML.RazTerm F' n k B Finset.univ),
        evalχ (M.map BinML.RazTerm.poly).sum = ∑ r : Fin M.length, evalχ M[r].poly := fun M => by
      induction M with
      | nil => simp [evalχ]
      | cons a as ih =>
        rw [List.map_cons, List.sum_cons, map_add, ih]
        symm
        exact Fin.sum_univ_succ (fun r : Fin (as.length + 1) => evalχ (a :: as)[r].poly)
    rw [hsum_list L]
    refine (partRelRank_sum_le χ Finset.univ _ _).trans_lt ?_
    have hterm_le : ∀ r : Fin L.length,
        partRelRank χ Finset.univ (evalχ L[r].poly) ≤ (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) := by
      intro r
      have hσ_ok : ∀ v, (∃ j : Fin N0, v = @pairXVar n ⟨j.1, by omega⟩ ∧ σ_χ v = .inl j) ∨
          ∃ c, σ_χ v = .inr c := by
        intro v; dsimp [σ_χ]
        split_ifs with h1 h2 h3
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inr ⟨0, rfl⟩
        · left
          refine ⟨⟨v.1 - Fintype.card (PairIdx n), h3⟩, ?_, rfl⟩
          ext; rw [pairXVar_val]; dsimp; omega
        · exact Or.inr ⟨0, rfl⟩
      rcases L[r].isSmallOrProduct with ⟨U', _, hmiss, hvars⟩ |
          ⟨G, P, R, PR, hGdisj, _, hGB, _, hGR, hPvars, hPRvars, hpoly⟩
      · have h1 := partRelRank_le_of_subset χ (Finset.subset_univ U')
          (vars_aeval_matchingSubst_subset σ_χ hσ_ok U' hvars)
        have h2 := (partRelRank_le_imbal χ U' (evalχ L[r].poly)).trans
          (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_nonpos.2 (by positivity)))
        rw [Real.rpow_zero] at h2
        refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_)
        rw [one_mul]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hBk : k ^ 2 ≤ B := by
          have : k ^ 2 ≤ 3 ^ k / 2 := by
            have hpow : ∀ q, 4 ≤ q → 2 * q ^ 2 ≤ 3 ^ q := by
              intro q hq
              induction q with
              | zero => omega
              | succ q ih =>
                by_cases h4 : 4 ≤ q
                · have hih := ih h4
                  have hstep : 2 * (q + 1) ^ 2 ≤ 3 * (2 * q ^ 2) := by nlinarith only [h4]
                  rw [pow_succ 3 q]; nlinarith only [hih, hstep]
                · have hq3 : q = 3 := by omega
                  subst hq3; norm_num
            have := hpow k (by omega); omega
          omega
        have hkB : (k ^ 2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBk
        have hBmiss : (B : ℝ) ≤ ((Finset.univ \ U').card : ℝ) := by exact_mod_cast hmiss
        linarith only [hkB, hBmiss]
      · have hnotbad : χ ∉ badTerm r :=
          fun hmem => hχnotE (Finset.mem_biUnion.2 ⟨r, mem_univ r, hmem⟩)
        have hex : isProd r :=
          ⟨G, hGdisj, hGB, P, R, PR, fun _ => Finset.subset_univ _, Finset.subset_univ _,
            hGR, hPvars, hPRvars, hpoly⟩
        simp only [badTerm, hex, ↓reduceDIte, Finset.mem_filter, mem_univ, true_and,
          not_lt] at hnotbad
        set G' := Classical.choose hex
        obtain ⟨hG'disj, _, P', R', PR', _, _, hG'R', hP'vars, hPR'vars, hpoly'⟩ :=
          Classical.choose_spec hex
        have heval_prod : evalχ L[r].poly = (∏ j : Fin k, evalχ (P' j)) * evalχ PR' := by
          rw [hpoly']; exact (map_mul _ _ _).trans (congrArg (· * _) (map_prod _ _ _))
        rw [heval_prod]
        let Uall := (Finset.univ : Finset (Fin k)).biUnion G' ∪ R'
        have hdisj_UR : Disjoint ((Finset.univ : Finset (Fin k)).biUnion G') R' :=
          (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => hG'R' j
        have hvars_prod : (∏ j : Fin k,
          evalχ (P' j)).vars ⊆ (Finset.univ : Finset (Fin k)).biUnion G' :=
          (MvPolynomial.vars_prod _).trans (Finset.biUnion_mono fun j _ =>
            vars_aeval_matchingSubst_subset σ_χ hσ_ok (G' j) (hP'vars j))
        have hvars_PR : (evalχ PR').vars ⊆ R' :=
          vars_aeval_matchingSubst_subset σ_χ hσ_ok R' hPR'vars
        have hvars_all : ((∏ j : Fin k, evalχ (P' j)) * evalχ PR').vars ⊆ Uall :=
          (MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union hvars_prod hvars_PR)
        have hstep1 := (partRelRank_le_of_subset χ (Finset.subset_univ Uall) hvars_all).trans
          (mul_le_of_le_one_right (partRelRank_nonneg _ _ _)
            (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
              (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by norm_num)))))
        have hstep2 := partRelRank_mul_le χ hdisj_UR hvars_prod hvars_PR
        have hPR_le1 : partRelRank χ R' (evalχ PR') ≤ 1 :=
          (partRelRank_le_imbal χ R' _).trans
            (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
              (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by norm_num))))
        have hstep3 := partRelRank_prod_le χ Finset.univ G' (fun j => evalχ (P' j))
          (fun j₁ _ j₂ _ hne => hG'disj hne)
          (fun j _ => vars_aeval_matchingSubst_subset σ_χ hσ_ok (G' j) (hP'vars j))
        have hprod_bound : ∏ j : Fin k, partRelRank χ (G' j) (evalχ (P' j)) ≤
            (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) := by
          have h1 : ∏ j : Fin k, partRelRank χ (G' j) (evalχ (P' j)) ≤
              ∏ j : Fin k, (2 : ℝ) ^ (-((imbal χ (G' j) : ℝ) / 2)) :=
            prod_le_prod_nonneg (fun _ _ => partRelRank_nonneg _ _ _)
              (fun j _ => partRelRank_le_imbal χ (G' j) _)
          refine h1.trans ?_
          rw [← Real.rpow_sum_of_pos h2pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hsum_ge : ∑ j : Fin k, (imbal χ (G' j) : ℝ) ≥
              (((k + 1) / 2 : ℕ) : ℝ) * (t : ℝ) := by
            calc ∑ j : Fin k, (imbal χ (G' j) : ℝ)
                ≥ ∑ j ∈ Finset.univ.filter (fun j : Fin k => t ≤ imbal χ (G' j)),
                    (imbal χ (G' j) : ℝ) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
              _ ≥ ∑ _j ∈ Finset.univ.filter (fun j : Fin k => t ≤ imbal χ (G' j)), (t : ℝ) :=
                  Finset.sum_le_sum fun j hj => by exact_mod_cast (Finset.mem_filter.1 hj).2
              _ = (#{j : Fin k | t ≤ imbal χ (G' j)} : ℝ) * (t : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≥ (((k + 1) / 2 : ℕ) : ℝ) * (t : ℝ) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hnotbad) (Nat.cast_nonneg _)
          have hsum_neg : ∑ j : Fin k, -((imbal χ (G' j) : ℝ) / 2) =
              -(∑ j : Fin k, (imbal χ (G' j) : ℝ)) / 2 := by
            simp only [div_eq_mul_inv, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
          rw [hsum_neg]
          have hhalf : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k ≤ 2 * ((k + 1) / 2))
          have ht_eq : (t : ℝ) = 16 * (k : ℝ) := by exact_mod_cast (rfl : t = 16 * k)
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith only [hsum_ge, hhalf, ht_eq, hk_nn]
        exact hstep1.trans (hstep2.trans
          ((mul_le_of_le_one_right (partRelRank_nonneg _ _ _) hPR_le1).trans
          (hstep3.trans hprod_bound)))
    calc ∑ r : Fin L.length, partRelRank χ Finset.univ (evalχ L[r].poly)
        ≤ ∑ _r : Fin L.length, (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) :=
          Finset.sum_le_sum fun r _ => hterm_le r
      _ = (L.length : ℝ) * (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (Φ.nodeCount : ℝ) * (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hLlen.trans hTleaf) (by positivity)
      _ ≤ (Φ.nodeCount : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)))
            (by positivity)
      _ < (2 : ℝ) ^ ((k ^ 2 : ℝ) / 16) * (2 : ℝ) ^ (-((k ^ 2 : ℝ) / 16)) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 1 := by rw [← Real.rpow_add h2pos, add_neg_cancel, Real.rpow_zero]
  linarith

end Papers.lipics_icalp_2025_22
