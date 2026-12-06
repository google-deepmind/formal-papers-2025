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

public import Papers.lipics_icalp_2025_22.MultilinearFormulaRaz
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Multilinear Formula Lower Bound (Raz–Yehudayoff 2009 / Theorem 5)

Formalizes the product-depth-`Δ` multilinear-formula-`IPS_{LIN'}` lower bound
`n ^ Ω((1 / Δ²) * (n / log n) ^ (1 / Δ))` (for `Δ = o(log n / log log n)`) and the combined
Theorem 5 statement of Behera, Limaye, Ramanathan, and Srinivasan (LIPIcs ICALP 2025,
doi:10.4230/LIPIcs.ICALP.2025.22).

## Main definitions

* `ipsReciprocalFormula`: substitutes `(x, y₀, z) ↦ (x, 1, 0)` into an `SPFormula` refutation.
* `CleanML`: arbitrary-fan-in product-depth-tracked multilinear trees with `χ`-independent
  `x`-variable supports and disjoint `mul` children.

## Main results

* `ry_const_depth_multilinear_formula_lower_bound`: explicit finite-`n` lower bound for
  product-depth-`≤ Δ` multilinear formulas computing the reciprocal of `matchingHardPoly α β`.
* `theorem_5_full`: unified Theorem 5 proving no Boolean solution, any-order ROABP width
  `≥ 2 ^ (n / 2)`, general multilinear-formula-`IPS_{LIN'}` size `n ^ Ω(log n)`, and
  product-depth-`Δ` multilinear-formula-`IPS_{LIN'}` size `n ^ Ω((1 / Δ²) * (n / log n) ^ (1 / Δ))`
  simultaneously on the same `(α, β)`.
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial Function
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic

/-! ### Reciprocal Extraction for Formula-`IPS_{LIN'}` Refutations -/

/-- Substitute `(x, y₀, z) ↦ (x, 1, 0)` into a single-axiom `SPFormula` refutation. -/
@[nolint defsWithUnderscore]
noncomputable def ipsReciprocalFormula {F' : Type*} [CommRing F'] {N : ℕ}
    (Φ : SPFormula F' (N + 1 + N)) : SPFormula F' N :=
  let ρ : Fin (N + 1 + N) → Fin N ⊕ F' := fun v =>
    if h : v.1 < N then .inl ⟨v.1, h⟩
    else if v.1 = N then .inr 1
    else .inr 0
  SPFormula.substFormula (SPFormula.constInput ρ) Φ

theorem polynomial_ipsReciprocalFormula {F' : Type*} [CommRing F'] {N : ℕ}
    (Φ : SPFormula F' (N + 1 + N)) :
    (ipsReciprocalFormula Φ).polynomial = ipsReciprocalPoly Φ.polynomial := by
  dsimp [ipsReciprocalFormula]
  rw [ipsReciprocalPoly_eq_aeval, SPFormula.polynomial_substFormula]
  have hfn : (fun v => (SPFormula.constInput (fun v : Fin (N + 1 + N) =>
      if h : v.1 < N then Sum.inl ⟨v.1, h⟩ else if v.1 = N then Sum.inr (1 : F') else Sum.inr 0)
        v).polynomial) = ipsOneZeroSubst N F' := by
    funext v
    rw [SPFormula.polynomial_constInput]
    split_ifs with h1 h2
    · simp [ipsOneZeroSubst_of_lt h1]
    · simp [ipsOneZeroSubst_of_eq h2]
    · simp [ipsOneZeroSubst_of_gt h1 h2]
  rw [hfn]

theorem nodeCount_ipsReciprocalFormula_le {F' : Type*} [CommRing F'] {N : ℕ}
    (Φ : SPFormula F' (N + 1 + N)) :
    (ipsReciprocalFormula Φ).nodeCount ≤ Φ.nodeCount := by
  let ρ : Fin (N + 1 + N) → Fin N ⊕ F' := fun v =>
    if h : v.1 < N then .inl ⟨v.1, h⟩
    else if v.1 = N then .inr 1
    else .inr 0
  have := SPFormula.nodeCount_substFormula_le (G := SPFormula.constInput ρ) (S := 1)
    (fun v => by rcases hρv : ρ v with a | b <;> simp [SPFormula.constInput, hρv]) le_rfl Φ
  simpa [ipsReciprocalFormula] using this

theorem productDepth_ipsReciprocalFormula_le {F' : Type*} [CommRing F'] {N : ℕ}
    (Φ : SPFormula F' (N + 1 + N)) :
    (ipsReciprocalFormula Φ).productDepth ≤ Φ.productDepth := by
  let ρ : Fin (N + 1 + N) → Fin N ⊕ F' := fun v =>
    if h : v.1 < N then .inl ⟨v.1, h⟩
    else if v.1 = N then .inr 1
    else .inr 0
  have := SPFormula.productDepth_substFormula_le (G := SPFormula.constInput ρ) (B := 0)
    (fun v => by rcases hρv : ρ v with a | b <;> simp [SPFormula.constInput, hρv]) Φ
  simpa [ipsReciprocalFormula] using this

theorem isMultilinearFormula_ipsReciprocalFormula {F' : Type*} [CommRing F'] {N : ℕ}
    {Φ : SPFormula F' (N + 1 + N)} (hΦ : IsMultilinearFormula Φ) :
    IsMultilinearFormula (ipsReciprocalFormula Φ) := by
  refine hΦ.substConst_inj fun v₁ v₂ u h1 h2 => ?_
  split_ifs at h1
  split_ifs at h2
  have := congrArg Fin.val ((Sum.inl.inj h1).trans (Sum.inl.inj h2).symm)
  exact Fin.ext this

theorem eval_ipsReciprocalFormula_eq_inv {F' : Type*} [Field F'] {N : ℕ}
    {f : MvPolynomial (Fin N) F'} {Φ : SPFormula F' (N + 1 + N)}
    (hIPS : IsIPSLinPrimeRefutation ![f] Φ.polynomial) (a : BitString N) :
    MvPolynomial.eval (bitPoint a) (ipsReciprocalFormula Φ).polynomial =
      (MvPolynomial.eval (bitPoint a) f)⁻¹ := by
  rw [polynomial_ipsReciprocalFormula]
  exact eq_inv_of_mul_eq_one_left (hIPS.eval_reciprocal_mul a)

/-! ### Product-Depth-Tracked Clean Multilinear Trees (`CleanML`) -/

/-- Arbitrary-fan-in multilinear formula tree with `χ`-independent `x`-support and exact product
depth tracking. -/
inductive CleanML (F' : Type*) [Field F'] (n : ℕ) where
  | zero : CleanML F' n
  | const (a : F') : CleanML F' n
  | input (v : Fin (matchingVarCount n)) : CleanML F' n
  | add {r : ℕ} (c : Fin r → F') (args : Fin r → CleanML F' n) : CleanML F' n
  | mul {r : ℕ} (args : Fin r → CleanML F' n) : CleanML F' n

namespace CleanML

variable {F' : Type*} [Field F'] {n : ℕ}

/-- Polynomial computed by a `CleanML` tree. -/
@[nolint defsWithUnderscore]
noncomputable def poly : CleanML F' n → MvPolynomial (Fin (matchingVarCount n)) F'
  | .zero => 0
  | .const a => MvPolynomial.C a
  | .input v => X v
  | .add c args => ∑ j, MvPolynomial.C (c j) * (args j).poly
  | .mul args => ∏ j, (args j).poly

/-- Node count (`zero` contributes `0`). -/
@[nolint defsWithUnderscore]
def size : CleanML F' n → ℕ
  | .zero => 0
  | .const _ => 1
  | .input _ => 1
  | .add _ args => 1 + ∑ j, (args j).size
  | .mul args => 1 + ∑ j, (args j).size

/-- Product depth (maximum number of `mul` gates on any root-to-leaf path). -/
@[nolint defsWithUnderscore]
def prodDepth : CleanML F' n → ℕ
  | .zero => 0
  | .const _ => 0
  | .input _ => 0
  | .add _ args => Finset.univ.sup fun j => (args j).prodDepth
  | .mul args => 1 + Finset.univ.sup fun j => (args j).prodDepth

/-- Syntactic `x`-variable support projected onto `Fin (2 * (n / 2))`. -/
@[nolint defsWithUnderscore]
noncomputable def xSupp : CleanML F' n → Finset (Fin (2 * (n / 2)))
  | .zero => ∅
  | .const _ => ∅
  | .input v => by
      classical
      exact Finset.univ.filter fun j : Fin (2 * (n / 2)) => @pairXVar n ⟨j.1, by omega⟩ = v
  | .add _ args => Finset.univ.biUnion fun j => (args j).xSupp
  | .mul args => Finset.univ.biUnion fun j => (args j).xSupp

/-- A `CleanML` tree is clean when every `mul` gate has pairwise disjoint children `xSupp`s. -/
@[nolint defsWithUnderscore]
def IsClean : CleanML F' n → Prop
  | .zero => True
  | .const _ => True
  | .input _ => True
  | .add _ args => ∀ j, (args j).IsClean
  | .mul args => (∀ j, (args j).IsClean) ∧ Pairwise (Disjoint on fun j => (args j).xSupp)

theorem card_xSupp_input_le_one (v : Fin (matchingVarCount n)) :
    (CleanML.input (F' := F') v).xSupp.card ≤ 1 := by
  classical
  refine Finset.card_le_one.2 fun j₁ hj₁ j₂ hj₂ => ?_
  have h1 := (Finset.mem_filter.1 hj₁).2
  have h2 := (Finset.mem_filter.1 hj₂).2
  exact Fin.ext (by simpa using congrArg Fin.val (pairXVar_injective n (h1.trans h2.symm)))

theorem mem_xSupp_of_mem_vars (T : CleanML F' n) (j : Fin (2 * (n / 2)))
    (hj : @pairXVar n ⟨j.1, by omega⟩ ∈ T.poly.vars) : j ∈ T.xSupp := by
  classical
  induction T with
  | zero => simp [poly] at hj
  | const a => simp [poly] at hj
  | input v =>
    have hEq := Finset.mem_singleton.1 (vars_X_subset v hj)
    exact Finset.mem_filter.2 ⟨mem_univ _, hEq⟩
  | add c args ih =>
    have hsub := MvPolynomial.vars_sum_subset _ _ hj
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 hsub
    have hr2 := MvPolynomial.vars_mul _ _ hr
    simp only [vars_C, Finset.empty_union] at hr2
    exact Finset.mem_biUnion.2 ⟨r, mem_univ _, ih r hr2⟩
  | mul args ih =>
    have hsub := MvPolynomial.vars_prod _ hj
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 hsub
    exact Finset.mem_biUnion.2 ⟨r, mem_univ _, ih r hr⟩

theorem totalDegree_aeval_le_one_of_prodDepth_zero
    (σ : Fin (matchingVarCount n) → Fin (2 * (n / 2)) ⊕ F')
    (T : CleanML F' n) (hd : T.prodDepth = 0) :
    (aeval (fun v => (σ v).elim X MvPolynomial.C) T.poly).totalDegree ≤ 1 := by
  induction T with
  | zero => simp [poly]
  | const a => simp [poly]
  | input v =>
    simp only [poly, aeval_X]
    cases σ v with
    | inl j => simp [totalDegree_X]
    | inr c => simp
  | add c args ih =>
    simp only [poly, map_sum, map_mul, aeval_C]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ => ?_)
    have hdr : (args r).prodDepth = 0 := by
      have hle : (args r).prodDepth ≤ Finset.univ.sup (fun j => (args j).prodDepth) :=
        Finset.le_sup (f := fun j => (args j).prodDepth) (mem_univ r)
      dsimp [prodDepth] at hd
      omega
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [algebraMap_eq, totalDegree_C, zero_add]
    exact ih r hdr
  | mul args => simp [prodDepth] at hd

/-- Convert any multilinear `SPFormula` on `Fin (matchingVarCount n)` into a `CleanML` tree
preserving polynomial, `size ≤ nodeCount`, `prodDepth ≤ productDepth`, and `xSupp ⊆ U`. -/
theorem exists_cleanML_of_spFormula (Φ : SPFormula F' (matchingVarCount n))
    (hΦ : IsMultilinearFormula Φ) (U : Finset (Fin (2 * (n / 2)))) (hU : xSupport Φ ⊆ U) :
    ∃ T : CleanML F' n,
      T.poly = Φ.polynomial ∧ T.IsClean ∧ T.size ≤ Φ.nodeCount ∧
      T.prodDepth ≤ Φ.productDepth ∧ T.xSupp ⊆ U := by
  classical
  suffices hstrong : ∀ s : ℕ, ∀ (Φ : SPFormula F' (matchingVarCount n)),
      Φ.nodeCount = s → IsMultilinearFormula Φ →
      ∀ U : Finset (Fin (2 * (n / 2))), xSupport Φ ⊆ U →
      ∃ T : CleanML F' n,
        T.poly = Φ.polynomial ∧ T.IsClean ∧ T.size ≤ Φ.nodeCount ∧
        T.prodDepth ≤ Φ.productDepth ∧ T.xSupp ⊆ U by
    exact hstrong Φ.nodeCount Φ rfl hΦ U hU
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ihs =>
    intro Φ hΦs hΦ U hU
    by_cases h0 : Φ.polynomial = 0
    · exact ⟨.zero, by simp [poly, h0], trivial, Nat.zero_le _, Nat.zero_le _,
      Finset.empty_subset _⟩
    · let ρU : Fin (matchingVarCount n) → Fin (matchingVarCount n) ⊕ F' := fun v =>
        if ∃ j : Fin (2 * (n / 2)), @pairXVar n ⟨j.1, by omega⟩ = v ∧ j ∉ U then .inr 0
        else .inl v
      have hρU_inj : ∀ v₁ v₂ u, ρU v₁ = .inl u → ρU v₂ = .inl u → v₁ = v₂ := by
        intro v₁ v₂ u h1 h2
        dsimp [ρU] at h1 h2
        split_ifs at h1; simp at h1
        split_ifs at h2; simp at h2
        exact h1.trans h2.symm
      have hsub_ρU : ∀ (Ψ : SPFormula F' (matchingVarCount n)),
          xSupport (SPFormula.substFormula (SPFormula.constInput ρU) Ψ) ⊆ U := by
        intro Ψ j hj
        have hmem := (Finset.mem_filter.1 hj).2
        rw [SPFormula.polynomial_substFormula] at hmem
        by_contra hjnotU
        have hnot_vars : @pairXVar n ⟨j.1, by omega⟩ ∉
            (aeval (fun v => (SPFormula.constInput ρU v).polynomial) Ψ.polynomial).vars := by
          intro hv
          obtain ⟨v, _, hv2⟩ := Finset.mem_biUnion.1 (vars_aeval_subset _ _ hv)
          rw [SPFormula.polynomial_constInput] at hv2
          dsimp [ρU] at hv2
          split_ifs at hv2 with h
          · simp at hv2
          · rw [Sum.elim_inl] at hv2
            exact h ⟨j, Finset.mem_singleton.1 (vars_X_subset v hv2), hjnotU⟩
        exact hnot_vars hmem
      cases hΦ with
      | input i =>
        refine ⟨.input i, rfl, trivial, by simp [size, Formula.nodeCount_input],
          Nat.zero_le _, fun j hj => ?_⟩
        have hEq := (Finset.mem_filter.1 hj).2
        exact hU (Finset.mem_filter.2 ⟨mem_univ _, by simp [SPFormula.polynomial_input, hEq]⟩)
      | gate op args hargs hml =>
        cases op with
        | const a =>
          exact ⟨.const a, rfl, trivial, by simp [size],
            Nat.zero_le _, Finset.empty_subset _⟩
        | add r c =>
          let args' (j : Fin r) := SPFormula.substFormula (SPFormula.constInput ρU) (args j)
          have hpoly_eq : SPFormula.polynomial (Formula.gate (SigmaPiOp.add r c) args) =
              ∑ j : Fin r, MvPolynomial.C (c j) * (args' j).polynomial := by
            have hsub_eq : (SPFormula.substFormula (SPFormula.constInput ρU)
                (.gate (.add r c) args)).polynomial =
                SPFormula.polynomial (.gate (.add r c) args) := by
              rw [SPFormula.polynomial_substFormula]
              simp only [SPFormula.polynomial_constInput]
              conv_rhs => rw [← MvPolynomial.aeval_X_left_apply (SPFormula.polynomial _)]
              rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq]
              refine Finset.sum_congr rfl fun d hd => ?_
              congr 1
              refine Finset.prod_congr rfl fun v hv => ?_
              have hvv : v ∈ (SPFormula.polynomial (.gate (.add r c) args)).vars :=
                (MvPolynomial.mem_vars_iff_mem_support _).2 ⟨d, hd, hv⟩
              congr 1; dsimp [ρU]
              split_ifs with h
              · obtain ⟨j, rfl, hjnotU⟩ := h
                exact absurd (hU (Finset.mem_filter.2 ⟨mem_univ _, hvv⟩)) hjnotU
              · rfl
            rw [← hsub_eq]
            simp [SPFormula.substFormula, Formula.gate_bind, SPFormula.polynomial_add, args']
          have hchild : ∀ j : Fin r, ∃ T : CleanML F' n,
              T.poly = (args' j).polynomial ∧ T.IsClean ∧
              T.size ≤ (args j).nodeCount ∧ T.prodDepth ≤ (args j).productDepth ∧
              T.xSupp ⊆ U := fun j => by
            have hle_n : (args' j).nodeCount ≤ (args j).nodeCount :=
              (SPFormula.nodeCount_substFormula_le (G := SPFormula.constInput ρU) (S := 1)
                (fun v => by rcases hρv : ρU v with a | b <;> simp [SPFormula.constInput, hρv])
                le_rfl (args j)).trans (by simp)
            have hle_p : (args' j).productDepth ≤ (args j).productDepth :=
              SPFormula.productDepth_substFormula_le (G := SPFormula.constInput ρU) (B := 0)
                (fun v => by rcases hρv : ρU v with a | b <;> simp [SPFormula.constInput, hρv])
                (args j)
            have hlt : (args' j).nodeCount < s := by
              have hsum : (args j).nodeCount ≤ ∑ t : Fin r, (args t).nodeCount :=
                Finset.single_le_sum (f := fun t : Fin r => (args t).nodeCount)
                  (fun _ _ => Nat.zero_le _) (mem_univ j)
              rw [Formula.nodeCount_gate] at hΦs
              change (∑ t : Fin r, (args t).nodeCount) + 1 = s at hΦs
              omega
            obtain ⟨T, hp, hc, hn, hpd, hs⟩ := ihs (args' j).nodeCount hlt (args' j) rfl
              ((hargs j).substConst_inj hρU_inj) U (hsub_ρU (args j))
            exact ⟨T, hp, hc, hn.trans hle_n, hpd.trans hle_p, hs⟩
          choose Ts hTp hTc hTn hTpd hTs using hchild
          refine ⟨.add c Ts, ?_, hTc, ?_, ?_, Finset.biUnion_subset.2 fun j _ => hTs j⟩
          · rw [hpoly_eq]; simp [poly, hTp]
          · simp only [size, Formula.nodeCount_gate]
            change 1 + ∑ j : Fin r, (Ts j).size ≤ (∑ j : Fin r, (args j).nodeCount) + 1
            have hsum := Finset.sum_le_sum fun j (_ : j ∈ univ) => hTn j
            omega
          · simp only [prodDepth, SPFormula.productDepth_add]
            exact Finset.sup_mono_fun fun j _ => hTpd j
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
          have hchild : ∀ j : Fin r, ∃ T : CleanML F' n,
              T.poly = (args j).polynomial ∧ T.IsClean ∧
              T.size ≤ (args j).nodeCount ∧ T.prodDepth ≤ (args j).productDepth ∧
              T.xSupp ⊆ xSupport (args j) := fun j => by
            have hlt : (args j).nodeCount < s := by
              have hsum : (args j).nodeCount ≤ ∑ t : Fin r, (args t).nodeCount :=
                Finset.single_le_sum (f := fun t : Fin r => (args t).nodeCount)
                  (fun _ _ => Nat.zero_le _) (mem_univ j)
              rw [Formula.nodeCount_gate] at hΦs
              change (∑ t : Fin r, (args t).nodeCount) + 1 = s at hΦs
              omega
            exact ihs (args j).nodeCount hlt (args j) rfl (hargs j)
              (xSupport (args j)) Finset.Subset.rfl
          choose Ts hTp hTc hTn hTpd hTs using hchild
          refine ⟨.mul Ts, ?_, ⟨hTc, fun j₁ j₂ hne => (hdisj_vars hne).mono (hTs j₁) (hTs j₂)⟩,
            ?_, ?_, Finset.biUnion_subset.2 fun j _ => (hTs j).trans (hxsub_U j)⟩
          · change ∏ j : Fin r, (Ts j).poly = ∏ j : Fin r, (args j).polynomial
            simp_rw [hTp]
          · simp only [size, Formula.nodeCount_gate]
            change 1 + ∑ j : Fin r, (Ts j).size ≤ (∑ j : Fin r, (args j).nodeCount) + 1
            have hsum := Finset.sum_le_sum fun j (_ : j ∈ univ) => hTn j
            omega
          · simp only [prodDepth, SPFormula.productDepth_mul]
            have hsup := Finset.sup_mono_fun (s := univ) fun j (_ : j ∈ univ) => hTpd j
            omega

end CleanML

/-! ### Greedy Block Merging and Inductive Bad-Colouring Construction -/

/-- Greedy block merging: given pairwise disjoint sets `S : Fin d → Finset α`, each of cardinality
`< M` (`1 ≤ M`), whose total cardinality over `A ⊆ Fin d` is at least `2 * q * M`, there exist
`q` pairwise disjoint index subsets `I : Fin q → Finset (Fin d)` inside `A` whose unions each have
cardinality at least `M`. -/
theorem exists_greedy_merged_blocks {α : Type*} [DecidableEq α] {d M : ℕ}
    (S : Fin d → Finset α) (hdisj : Pairwise (Disjoint on S))
    (hsmall : ∀ r, (S r).card < M) (hM : 1 ≤ M) :
    ∀ (q : ℕ) (A : Finset (Fin d)), 2 * q * M ≤ ∑ r ∈ A, (S r).card →
      ∃ I : Fin q → Finset (Fin d),
        (∀ b, I b ⊆ A) ∧ Pairwise (Disjoint on I) ∧
        ∀ b, M ≤ ((I b).biUnion S).card := by
  classical
  intro q
  induction q with
  | zero =>
    intro A _
    exact ⟨Fin.elim0, fun b => b.elim0, fun b => b.elim0, fun b => b.elim0⟩
  | succ q ih =>
    intro A hsum
    let cand : Finset (Finset (Fin d)) :=
      A.powerset.filter fun B => M ≤ ∑ r ∈ B, (S r).card
    have hcand_ne : cand.Nonempty := by
      refine ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, ?_⟩⟩
      have : M ≤ 2 * (q + 1) * M := by nlinarith
      exact this.trans hsum
    obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image cand Finset.card hcand_ne
    obtain ⟨hBsub, hBge⟩ := Finset.mem_filter.1 hBmem
    have hBsubA : B ⊆ A := Finset.mem_powerset.1 hBsub
    have hBne : B.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hBge
      omega
    obtain ⟨r₀, hr₀⟩ := hBne
    have hBerase_lt : ∑ r ∈ B.erase r₀, (S r).card < M := by
      by_contra hge
      push Not at hge
      have hmem' : B.erase r₀ ∈ cand :=
        Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((Finset.erase_subset r₀ B).trans hBsubA), hge⟩
      have hcard_lt : (B.erase r₀).card < B.card := Finset.card_erase_lt_of_mem hr₀
      have hcard_ge := hBmin (B.erase r₀) hmem'
      omega
    have hBsum_lt : ∑ r ∈ B, (S r).card < 2 * M := by
      rw [← Finset.add_sum_erase B (fun r => (S r).card) hr₀]
      have := hsmall r₀
      omega
    have hrest_sum : 2 * q * M ≤ ∑ r ∈ A \ B, (S r).card := by
      have hsplit : ∑ r ∈ A \ B, (S r).card + ∑ r ∈ B, (S r).card = ∑ r ∈ A, (S r).card :=
        Finset.sum_sdiff hBsubA
      nlinarith
    obtain ⟨I', hI'sub, hI'disj, hI'card⟩ := ih (A \ B) hrest_sum
    refine ⟨Fin.cons B I', ?_, ?_, ?_⟩
    · intro b
      refine Fin.cases hBsubA (fun b' => (hI'sub b').trans Finset.sdiff_subset) b
    · intro b₁ b₂ hne
      refine Fin.cases (fun b₂ hne => ?_) (fun b₁ b₂ hne => ?_) b₁ b₂ hne
      · refine Fin.cases (fun h => absurd rfl h) (fun b₂ _ => ?_) b₂ hne
        exact Finset.disjoint_sdiff.mono_right (hI'sub b₂)
      · refine Fin.cases (fun _ => ?_) (fun b₂ hne => ?_) b₂ hne
        · exact Finset.disjoint_sdiff.symm.mono_left (hI'sub b₁)
        · exact hI'disj (fun h => hne (congrArg Fin.succ h))
    · intro b
      refine Fin.cases ?_ (fun b' => hI'card b') b
      simp only [Fin.cons_zero]
      rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hdisj hne)]
      exact hBge

private theorem vars_aeval_depthSubst_subset {F' : Type*} [CommRing F'] {n : ℕ}
    (σ : Fin (matchingVarCount n) → Fin (2 * (n / 2)) ⊕ F')
    (hσ : ∀ v, (∃ j : Fin (2 * (n / 2)), v = @pairXVar n ⟨j.1, by omega⟩ ∧ σ v = .inl j) ∨
      ∃ c, σ v = .inr c)
    (U : Finset (Fin (2 * (n / 2))))
    {p : MvPolynomial (Fin (matchingVarCount n)) F'}
    (hp : ∀ j : Fin (2 * (n / 2)), @pairXVar n ⟨j.1, by omega⟩ ∈ p.vars → j ∈ U) :
    (aeval (fun v => (σ v).elim X MvPolynomial.C) p).vars ⊆ U := by
  intro j hj
  obtain ⟨v, hv, hv2⟩ := Finset.mem_biUnion.1 (vars_aeval_subset _ _ hj)
  rcases hσ v with ⟨j', rfl, hσv⟩ | ⟨c, hσv⟩
  · rw [hσv, Sum.elim_inl] at hv2
    have hEq := Finset.mem_singleton.1 (vars_X_subset _ hv2)
    subst hEq
    exact hp j hv
  · rw [hσv, Sum.elim_inr, vars_C] at hv2
    exact absurd hv2 (Finset.notMem_empty _)

/-- Auxiliary numeric bound: `t ^ 2 ≤ 4 * 2 ^ (t / 2)` for all `t ≥ 10`. -/
private theorem sq_le_four_mul_two_pow_half : ∀ t : ℕ, 10 ≤ t → t ^ 2 ≤ 4 * 2 ^ (t / 2) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    by_cases h12 : 12 ≤ t
    · have ih2 := ih (t - 2) (by omega) (by omega)
      have hdiv : t / 2 = (t - 2) / 2 + 1 := by omega
      rw [hdiv, pow_succ 2]
      have hquad : t ^ 2 ≤ 2 * (t - 2) ^ 2 := by
        have hsub : (t - 2) + 2 = t := by omega
        nlinarith
      nlinarith
    · interval_cases t <;> norm_num

/-- **Raz–Yehudayoff inductive bad-colouring construction** for a `CleanML` tree `T`: the bad set
`E` depends ONLY on `T`'s `χ`-independent `x`-supports, and for every `χ ∉ E` and every
substitution `σ` mapping `x`-variables in `Fin N0` to themselves and all other variables to
constants, `partRelRank χ U (evalσ T.poly) ≤ T.size * δ`. -/
theorem exists_badSet_cleanML {F' : Type*} [Field F'] {n Δ R : ℕ}
    (hL16 : 16 ≤ Nat.log 2 (2 * (n / 2)))
    (hR_ge : 65536 ≤ R)
    (hR_le : R ≤ 2 * (n / 2)) :
    let N0 := 2 * (n / 2)
    let L := Nat.log 2 N0
    let T0 := 64 * L
    let Tseq (j : ℕ) := T0 * R ^ j
    let q := R / 8
    let t := Nat.log 2 R
    let δ : ℝ := (2 : ℝ) ^ (-((q : ℝ) * (t : ℝ) / 8))
    ∀ (T : CleanML F' n), T.IsClean →
      ∀ j : ℕ, 1 ≤ j → j ≤ Δ → T.prodDepth ≤ j →
      ∃ E : Finset (BitString N0),
        (E.card : ℝ) ≤ (T.size : ℝ) * δ * (2 : ℝ) ^ N0 ∧
        ∀ χ : BitString N0, χ ∉ E →
          ∀ (σ : Fin (matchingVarCount n) → Fin N0 ⊕ F'),
            (∀ v, (∃ i : Fin N0, v = @pairXVar n ⟨i.1, by omega⟩ ∧ σ v = .inl i) ∨
              ∃ c, σ v = .inr c) →
          ∀ U : Finset (Fin N0), T.xSupp ⊆ U → Tseq j ≤ U.card →
            partRelRank χ U (aeval (fun v => (σ v).elim X MvPolynomial.C) T.poly) ≤
              (T.size : ℝ) * δ := by
  classical
  dsimp only
  set N0 := 2 * (n / 2)
  set L := Nat.log 2 N0
  set T0 := 64 * L
  let Tseq (j : ℕ) := T0 * R ^ j
  set q := R / 8
  set t := Nat.log 2 R
  set δ : ℝ := (2 : ℝ) ^ (-((q : ℝ) * (t : ℝ) / 8))
  let evalσ (σ : Fin (matchingVarCount n) → Fin N0 ⊕ F')
      (p : MvPolynomial (Fin (matchingVarCount n)) F') : MvPolynomial (Fin N0) F' :=
    aeval (fun v => (σ v).elim X MvPolynomial.C) p
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hδpos : 0 < δ := Real.rpow_pos_of_pos h2pos _
  have ht_le_L : t ≤ L := Nat.log_mono_right hR_le
  have ht16 : 16 ≤ t := by
    have : 2 ^ 16 ≤ R := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 this
  have hqt_le_LR : (q : ℝ) * (t : ℝ) / 8 ≤ (L : ℝ) * (R : ℝ) := by
    have hqR : (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.div_le_self R 8
    have htL : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast ht_le_L
    nlinarith
  have hTseq_mono : ∀ {a b : ℕ}, a ≤ b → Tseq a ≤ Tseq b := fun {a b} hab =>
    Nat.mul_le_mul_left T0 (Nat.pow_le_pow_right (by omega) hab)
  have hT1_eq : Tseq 1 = 64 * L * R := by simp [Tseq, T0]
  -- Helper: any polynomial supported on `V ⊆ U` with `Tseq 1 / 2 ≤ (U \ V).card` has relRank `≤ δ`.
  have hsmall_rel : ∀ (χ : BitString N0) (U V : Finset (Fin N0)) (p : MvPolynomial (Fin N0) F'),
      V ⊆ U → p.vars ⊆ V → Tseq 1 / 2 ≤ (U \ V).card →
      partRelRank χ U p ≤ δ := fun χ U V p hVU hpV hmiss => by
    have h1 := (partRelRank_le_of_subset χ hVU hpV).trans
      (mul_le_of_le_one_left (by positivity)
        ((partRelRank_le_imbal χ V p).trans
          (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by norm_num))))))
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have h16LR : 32 * L * R ≤ (U \ V).card := by
      rw [hT1_eq] at hmiss
      have h2 : 64 * L * R = 2 * (32 * L * R) := by ring
      omega
    have h16LR_R : (32 : ℝ) * (L : ℝ) * (R : ℝ) ≤ ((U \ V).card : ℝ) := by exact_mod_cast h16LR
    linarith
  intro T
  induction T with
  | zero =>
    intro _ j _ _ _
    refine ⟨∅, by simp [CleanML.size], fun χ _ σ _ U _ _ => ?_⟩
    rw [CleanML.poly, map_zero, partRelRank_zero]
    simp [CleanML.size]
  | const a =>
    intro _ j hj1 _ _
    refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
      fun χ _ σ _ U _ hUcard => ?_⟩
    have hT1_le : Tseq 1 ≤ U.card := (hTseq_mono hj1).trans hUcard
    have hmiss : Tseq 1 / 2 ≤ (U \ ∅).card := by simp; omega
    rw [CleanML.size, Nat.cast_one, one_mul]
    exact hsmall_rel χ U ∅ (evalσ σ (CleanML.const a).poly)
      (Finset.empty_subset U) (by simp [CleanML.poly, evalσ]) hmiss
  | input v =>
    intro _ j hj1 _ _
    refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
      fun χ _ σ hσ U hTU hUcard => ?_⟩
    have hT1_le : Tseq 1 ≤ U.card := (hTseq_mono hj1).trans hUcard
    have hcard1 : (CleanML.input (F' := F') v).xSupp.card ≤ 1 := CleanML.card_xSupp_input_le_one v
    have hmiss : Tseq 1 / 2 ≤ (U \ (CleanML.input (F' := F') v).xSupp).card := by
      rw [Finset.card_sdiff_of_subset hTU]
      rw [hT1_eq] at hT1_le ⊢
      have : 16 * 65536 ≤ L * R := Nat.mul_le_mul hL16 hR_ge
      omega
    have hpV : (evalσ σ (CleanML.input v).poly).vars ⊆ (CleanML.input (F' := F') v).xSupp :=
      vars_aeval_depthSubst_subset σ hσ _ fun k hk =>
        (CleanML.input (F' := F') v).mem_xSupp_of_mem_vars k hk
    rw [CleanML.size, Nat.cast_one, one_mul]
    exact hsmall_rel χ U _ _ hTU hpV hmiss
  | add c args ih =>
    intro hclean j hj1 hjΔ hpd
    have hchild : ∀ r, ∃ E : Finset (BitString N0),
        (E.card : ℝ) ≤ ((args r).size : ℝ) * δ * (2 : ℝ) ^ N0 ∧
        ∀ χ : BitString N0, χ ∉ E →
          ∀ (σ : Fin (matchingVarCount n) → Fin N0 ⊕ F'),
            (∀ v, (∃ i : Fin N0, v = @pairXVar n ⟨i.1, by omega⟩ ∧ σ v = .inl i) ∨
              ∃ c, σ v = .inr c) →
          ∀ U : Finset (Fin N0), (args r).xSupp ⊆ U → Tseq j ≤ U.card →
            partRelRank χ U (evalσ σ (args r).poly) ≤ ((args r).size : ℝ) * δ := fun r => by
      have hpdr : (args r).prodDepth ≤ j :=
        (Finset.le_sup (f := fun k => (args k).prodDepth) (mem_univ r)).trans hpd
      exact ih r (hclean r) j hj1 hjΔ hpdr
    choose Es hEcard hErank using hchild
    refine ⟨Finset.univ.biUnion Es, ?_, fun χ hχ σ hσ U hTU hUcard => ?_⟩
    · calc ((Finset.univ.biUnion Es).card : ℝ)
          ≤ ∑ r, ((Es r).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ r, ((args r).size : ℝ) * δ * (2 : ℝ) ^ N0 :=
            Finset.sum_le_sum fun r _ => hEcard r
        _ = (∑ r, ((args r).size : ℝ)) * δ * (2 : ℝ) ^ N0 := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ ((CleanML.add c args).size : ℝ) * δ * (2 : ℝ) ^ N0 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδpos.le)
              (by positivity)
            simp only [CleanML.size, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
            linarith
    · have hsum_eval : evalσ σ (CleanML.add c args).poly =
          ∑ r, MvPolynomial.C (c r) * evalσ σ (args r).poly := by
        simp [CleanML.poly, evalσ, map_sum, map_mul]
      change partRelRank χ U (evalσ σ (CleanML.add c args).poly) ≤ _
      rw [hsum_eval]
      calc partRelRank χ U (∑ r, MvPolynomial.C (c r) * evalσ σ (args r).poly)
          ≤ ∑ r, partRelRank χ U (MvPolynomial.C (c r) * evalσ σ (args r).poly) :=
            partRelRank_sum_le χ U _ _
        _ ≤ ∑ r, partRelRank χ U (evalσ σ (args r).poly) :=
            Finset.sum_le_sum fun r _ => partRelRank_smul_le χ U (c r) _
        _ ≤ ∑ r, ((args r).size : ℝ) * δ :=
            Finset.sum_le_sum fun r _ => hErank r χ
              (fun hmem => hχ (Finset.mem_biUnion.2 ⟨r, mem_univ _, hmem⟩)) σ hσ
              U ((Finset.subset_biUnion_of_mem (fun k => (args k).xSupp) (mem_univ r)).trans hTU)
              hUcard
        _ = (∑ r, ((args r).size : ℝ)) * δ := (Finset.sum_mul _ _ _).symm
        _ ≤ ((CleanML.add c args).size : ℝ) * δ := by
            refine mul_le_mul_of_nonneg_right ?_ hδpos.le
            simp only [CleanML.size, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
            linarith
  | @mul r args ih =>
    intro hclean j hj1 hjΔ hpd
    obtain ⟨hclean_args, hdisj_args⟩ := hclean
    have hTsize_ge1 : (1 : ℝ) ≤ ((CleanML.mul args).size : ℝ) := by
      simp only [CleanML.size]; exact_mod_cast Nat.le_add_right 1 _
    -- Subcase 2a: `xSupp` is at most `Tseq j / 2`.
    by_cases hsmall_supp : (CleanML.mul args).xSupp.card ≤ Tseq j / 2
    · refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
        fun χ _ σ hσ U hTU hUcard => ?_⟩
      have hTpoly_vars : (evalσ σ (CleanML.mul args).poly).vars ⊆ (CleanML.mul args).xSupp :=
        vars_aeval_depthSubst_subset σ hσ _ fun k hk =>
          (CleanML.mul args).mem_xSupp_of_mem_vars k hk
      have hmiss : Tseq 1 / 2 ≤ (U \ (CleanML.mul args).xSupp).card := by
        rw [Finset.card_sdiff_of_subset hTU]
        have hT1_le := hTseq_mono hj1
        change Tseq j ≤ U.card at hUcard
        omega
      exact (hsmall_rel χ U _ _ hTU hTpoly_vars hmiss).trans
        (le_mul_of_one_le_left hδpos.le hTsize_ge1)
    · push Not at hsmall_supp
      -- `T.xSupp.card > Tseq j / 2`. Split on `j = 1` vs `j ≥ 2`.
      by_cases hj_eq1 : j = 1
      · subst hj_eq1
        -- Every child has `prodDepth = 0`, hence affine linear under ANY `evalσ σ`.
        have hlin : ∀ (σ : Fin (matchingVarCount n) → Fin N0 ⊕ F') (k : Fin r),
            (evalσ σ (args k).poly).totalDegree ≤ 1 := fun σ k => by
          have hk0 : (args k).prodDepth = 0 := by
            have hle : (args k).prodDepth ≤ Finset.univ.sup (fun i => (args i).prodDepth) :=
              Finset.le_sup (f := fun i => (args i).prodDepth) (mem_univ k)
            dsimp [CleanML.prodDepth] at hpd
            omega
          exact CleanML.totalDegree_aeval_le_one_of_prodDepth_zero σ (args k) hk0
        have hcard_sum : ∑ k : Fin r, ((args k).xSupp).card = (CleanML.mul args).xSupp.card :=
          (Finset.card_biUnion fun k₁ _ k₂ _ hne => hdisj_args hne).symm
        let J1 : Finset (Fin r) := Finset.univ.filter fun k => ((args k).xSupp).card = 1
        let J2 : Finset (Fin r) := Finset.univ.filter fun k => ((args k).xSupp).card = 2
        let J3 : Finset (Fin r) := Finset.univ.filter fun k => 3 ≤ ((args k).xSupp).card
        have hpart_sum : J1.card + 2 * J2.card + ∑ k ∈ J3, ((args k).xSupp).card =
            (CleanML.mul args).xSupp.card := by
          rw [← hcard_sum]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin r => ((args k).xSupp).card = 0),
              ((args k).xSupp).card = 0 :=
            Finset.sum_eq_zero fun k hk => (Finset.mem_filter.1 hk).2
          have h1 : ∑ k ∈ J1, ((args k).xSupp).card = J1.card := by
            rw [Finset.sum_congr rfl fun k hk => (Finset.mem_filter.1 hk).2, Finset.sum_const,
              smul_eq_mul, mul_one]
          have h2 : ∑ k ∈ J2, ((args k).xSupp).card = 2 * J2.card := by
            rw [Finset.sum_congr rfl fun k hk => (Finset.mem_filter.1 hk).2, Finset.sum_const,
              smul_eq_mul, mul_comm]
          let J0 : Finset (Fin r) := Finset.univ.filter fun k => ((args k).xSupp).card = 0
          have hunion : J0 ∪ (J1 ∪ (J2 ∪ J3)) = Finset.univ := by
            ext k
            simp only [Finset.mem_union, Finset.mem_filter, mem_univ, true_and, J0, J1, J2,
              J3, iff_true]
            omega
          have hd0 : Disjoint J0 (J1 ∪ (J2 ∪ J3)) := Finset.disjoint_left.2 fun k hk1 hk2 => by
            simp only [J0, J1, J2, J3, Finset.mem_union, Finset.mem_filter, mem_univ,
              true_and] at hk1 hk2
            omega
          have hd1 : Disjoint J1 (J2 ∪ J3) := Finset.disjoint_left.2 fun k hk1 hk2 => by
            simp only [J1, J2, J3, Finset.mem_union, Finset.mem_filter, mem_univ,
              true_and] at hk1 hk2
            omega
          have hd2 : Disjoint J2 J3 := Finset.disjoint_left.2 fun k hk1 hk2 => by
            simp only [J2, J3, Finset.mem_filter, mem_univ, true_and] at hk1 hk2
            omega
          rw [← hunion, Finset.sum_union hd0, Finset.sum_union hd1, Finset.sum_union hd2,
            h0, h1, h2, zero_add, add_assoc]
        have hprod_rel : ∀ (χ : BitString N0) (σ : Fin (matchingVarCount n) → Fin N0 ⊕ F'),
            (∀ v, (∃ i : Fin N0, v = @pairXVar n ⟨i.1, by omega⟩ ∧ σ v = .inl i) ∨
              ∃ c, σ v = .inr c) →
            ∀ (U : Finset (Fin N0)), (CleanML.mul args).xSupp ⊆ U →
            partRelRank χ U (evalσ σ (CleanML.mul args).poly) ≤
              ∏ k : Fin r, partRelRank χ (args k).xSupp (evalσ σ (args k).poly) :=
          fun χ σ hσ U hTU => by
            have hTpoly_vars : (evalσ σ (CleanML.mul args).poly).vars ⊆ (CleanML.mul args).xSupp :=
              vars_aeval_depthSubst_subset σ hσ _ fun k hk =>
                (CleanML.mul args).mem_xSupp_of_mem_vars k hk
            have hstep1 := (partRelRank_le_of_subset χ hTU hTpoly_vars).trans
              (mul_le_of_le_one_right (partRelRank_nonneg _ _ _)
                (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                  (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by norm_num)))))
            have hpoly_prod : evalσ σ (CleanML.mul args).poly =
                ∏ k : Fin r, evalσ σ (args k).poly := by
              simp [CleanML.poly, evalσ, map_prod]
            rw [hpoly_prod] at hstep1 ⊢
            exact hstep1.trans (partRelRank_prod_le χ Finset.univ (fun k => (args k).xSupp)
              (fun k => evalσ σ (args k).poly) (fun k₁ _ k₂ _ hne => hdisj_args hne)
              (fun k _ => vars_aeval_depthSubst_subset σ hσ _ fun x hx =>
                (args k).mem_xSupp_of_mem_vars x hx))
        -- Sub-subcase 2b(i): `2 * J2.card ≤ Tseq 1 / 4` (deterministic bound from `J1 ∪ J3`).
        by_cases hJ2_small : 2 * J2.card ≤ Tseq 1 / 4
        · refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
            fun χ _ σ hσ U hTU _ => ?_⟩
          refine (hprod_rel χ σ hσ U hTU).trans ?_
          have hJ13_disj : Disjoint J1 J3 := Finset.disjoint_left.2 fun k hk1 hk3 => by
            simp only [J1, J3, Finset.mem_filter, mem_univ, true_and] at hk1 hk3; omega
          have hfactor_le : ∀ k : Fin r,
              partRelRank χ (args k).xSupp (evalσ σ (args k).poly) ≤
                if k ∈ J1 ∪ J3 then (2 : ℝ) ^ (-((((args k).xSupp).card : ℝ) / 6)) else 1 := by
            intro k
            have hvars_k := vars_aeval_depthSubst_subset σ hσ (args k).xSupp fun x hx =>
              (args k).mem_xSupp_of_mem_vars x hx
            split_ifs with hk
            · rcases Finset.mem_union.1 hk with hk1 | hk3
              · have hc1 := (Finset.mem_filter.1 hk1).2
                have hb := (partRelRank_linear_bounds χ (args k).xSupp (hlin σ k) hvars_k).1 hc1
                refine hb.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
                rw [hc1]; norm_num
              · have hc3 := (Finset.mem_filter.1 hk3).2
                exact (partRelRank_linear_bounds χ (args k).xSupp (hlin σ k) hvars_k).2.2 hc3
            · exact (partRelRank_le_imbal χ _ _).trans
                (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                  (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by norm_num))))
          have hprod_le : (∏ k : Fin r, partRelRank χ (args k).xSupp (evalσ σ (args k).poly)) ≤
              ∏ k ∈ J1 ∪ J3, (2 : ℝ) ^ (-((((args k).xSupp).card : ℝ) / 6)) := by
            calc _ ≤ ∏ k : Fin r,
                    (if k ∈ J1 ∪ J3 then (2 : ℝ) ^ (-((((args k).xSupp).card : ℝ) / 6)) else 1) :=
                  prod_le_prod_nonneg (fun _ _ => partRelRank_nonneg _ _ _)
                    (fun k _ => hfactor_le k)
              _ = ∏ k ∈ J1 ∪ J3, (2 : ℝ) ^ (-((((args k).xSupp).card : ℝ) / 6)) := by
                  rw [← Finset.prod_filter]
                  have : Finset.univ.filter (· ∈ J1 ∪ J3) = J1 ∪ J3 := by ext k; simp
                  rw [this]
          refine hprod_le.trans ?_
          rw [← Real.rpow_sum_of_pos h2pos]
          refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans
            (le_mul_of_one_le_left hδpos.le hTsize_ge1)
          have hsum_neg : ∑ k ∈ J1 ∪ J3, -((((args k).xSupp).card : ℝ) / 6) =
              -(∑ k ∈ J1 ∪ J3, (((args k).xSupp).card : ℝ)) / 6 := by
            simp only [div_eq_mul_inv, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
          rw [hsum_neg]
          have hsum_nat : Tseq 1 / 4 ≤ ∑ k ∈ J1 ∪ J3, ((args k).xSupp).card := by
            rw [Finset.sum_union hJ13_disj]
            have h1 : ∑ k ∈ J1, ((args k).xSupp).card = J1.card := by
              rw [Finset.sum_congr rfl fun k hk => (Finset.mem_filter.1 hk).2, Finset.sum_const,
                smul_eq_mul, mul_one]
            rw [h1]; omega
          have hsum_R : (16 : ℝ) * ((L : ℝ) * (R : ℝ)) ≤
              ∑ k ∈ J1 ∪ J3, (((args k).xSupp).card : ℝ) := by
            have : 16 * (L * R) ≤ ∑ k ∈ J1 ∪ J3, ((args k).xSupp).card := by
              have h4 : 64 * L * R = 4 * (16 * (L * R)) := by ring
              rw [hT1_eq] at hsum_nat
              omega
            exact_mod_cast this
          have hLR_nn : (0 : ℝ) ≤ (L : ℝ) * (R : ℝ) := by positivity
          linarith
        -- Sub-subcase 2b(ii): `2 * J2.card > Tseq 1 / 4`, hence `J2.card ≥ 8 * L * R`.
        · push Not at hJ2_small
          let eJ2 : Fin J2.card ≃ J2 := (Fintype.equivFinOfCardEq (Fintype.card_coe J2)).symm
          let P : Fin J2.card → Finset (Fin N0) := fun i => (args (eJ2 i).1).xSupp
          have hP_disj : Pairwise (Disjoint on P) := fun i₁ i₂ hne =>
            hdisj_args (fun h => hne (eJ2.injective (Subtype.ext h)))
          have hP_card2 : ∀ i, (P i).card = 2 := fun i => (Finset.mem_filter.1 (eJ2 i).2).2
          let E : Finset (BitString N0) :=
            Finset.univ.filter fun χ => 3 * J2.card ≤ 4 * #{i : Fin J2.card | imbal χ (P i) = 0}
          have hJ2_ge : 8 * (L * R) ≤ J2.card := by
            have h8 : 64 * L * R = 4 * (2 * (8 * (L * R))) := by ring
            rw [hT1_eq] at hJ2_small
            omega
          have hJ2_ge_R : (8 : ℝ) * ((L : ℝ) * (R : ℝ)) ≤ (J2.card : ℝ) := by exact_mod_cast hJ2_ge
          refine ⟨E, ?_, fun χ hχ σ hσ U hTU _ => ?_⟩
          · refine (card_disjoint_pairs_bichrom_le P hP_disj hP_card2).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans
              (le_mul_of_one_le_left hδpos.le hTsize_ge1)
            have hLR_nn : (0 : ℝ) ≤ (L : ℝ) * (R : ℝ) := by positivity
            linarith
          · have hnot : 4 * #{i : Fin J2.card | imbal χ (P i) = 0} < 3 * J2.card := by
              simp only [E, Finset.mem_filter, mem_univ, true_and, not_le] at hχ
              exact hχ
            let monoI : Finset (Fin J2.card) := Finset.univ.filter fun i => imbal χ (P i) ≠ 0
            have hmono_card : J2.card ≤ 4 * monoI.card := by
              have htot := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (Fin J2.card)))
                (fun i => imbal χ (P i) = 0)
              rw [Finset.card_univ, Fintype.card_fin] at htot
              change #{i : Fin J2.card | imbal χ (P i) = 0} + monoI.card = J2.card at htot
              omega
            refine (hprod_rel χ σ hσ U hTU).trans ?_
            let monoK : Finset (Fin r) := monoI.image fun i => (eJ2 i).1
            have hmonoK_card : monoK.card = monoI.card :=
              Finset.card_image_of_injective _ fun i₁ i₂ h => eJ2.injective (Subtype.ext h)
            have hfactor_le : ∀ k : Fin r,
                partRelRank χ (args k).xSupp (evalσ σ (args k).poly) ≤
                  if k ∈ monoK then (2 : ℝ) ^ (-1 : ℝ) else 1 := by
              intro k
              split_ifs with hk
              · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
                have hvars_k := vars_aeval_depthSubst_subset σ hσ _ fun x hx =>
                  (args (eJ2 i).1).mem_xSupp_of_mem_vars x hx
                exact (partRelRank_linear_bounds χ _ (hlin σ _) hvars_k).2.1 (hP_card2 i)
                  (Finset.mem_filter.1 hi).2
              · exact (partRelRank_le_imbal χ _ _).trans
                  (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                    (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by norm_num))))
            calc (∏ k : Fin r, partRelRank χ (args k).xSupp (evalσ σ (args k).poly))
                ≤ ∏ k : Fin r, (if k ∈ monoK then (2 : ℝ) ^ (-1 : ℝ) else 1) :=
                  prod_le_prod_nonneg (fun _ _ => partRelRank_nonneg _ _ _)
                    (fun k _ => hfactor_le k)
              _ = ∏ _k ∈ monoK, (2 : ℝ) ^ (-1 : ℝ) := by
                  rw [← Finset.prod_filter]
                  have : Finset.univ.filter (· ∈ monoK) = monoK := by ext k; simp
                  rw [this]
              _ = (2 : ℝ) ^ (-(monoK.card : ℝ)) := by
                  rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
                  congr 1; ring
              _ ≤ δ := by
                  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
                  have hmono_R : (J2.card : ℝ) ≤ 4 * (monoK.card : ℝ) := by
                    rw [hmonoK_card]; exact_mod_cast hmono_card
                  have hLR_nn : (0 : ℝ) ≤ (L : ℝ) * (R : ℝ) := by positivity
                  linarith
              _ ≤ ((CleanML.mul args).size : ℝ) * δ := le_mul_of_one_le_left hδpos.le hTsize_ge1
      -- Subcase 2c: `j ≥ 2`, write `j' := j - 1` (`1 ≤ j'`).
      · set j' := j - 1
        have hj'1 : 1 ≤ j' := by omega
        have hj'Δ : j' ≤ Δ := by omega
        have hTj : Tseq j = Tseq j' * R := by
          have : j = j' + 1 := by omega
          rw [this]; dsimp [Tseq, T0]; rw [pow_succ]; ring
        -- Sub-subcase 2c(i): some child has `|xSupp| ≥ Tseq j'`.
        by_cases hbig : ∃ k : Fin r, Tseq j' ≤ ((args k).xSupp).card
        · obtain ⟨k₀, hk₀⟩ := hbig
          have hpd_k₀ : (args k₀).prodDepth ≤ j' := by
            have hle : (args k₀).prodDepth ≤ Finset.univ.sup (fun i => (args i).prodDepth) :=
              Finset.le_sup (f := fun i => (args i).prodDepth) (mem_univ k₀)
            dsimp [CleanML.prodDepth] at hpd
            omega
          obtain ⟨E₀, hE₀card, hE₀rank⟩ := ih k₀ (hclean_args k₀) j' hj'1 hj'Δ hpd_k₀
          have hsize_k₀ : ((args k₀).size : ℝ) ≤ ((CleanML.mul args).size : ℝ) := by
            have hle : (args k₀).size ≤ ∑ i : Fin r, (args i).size :=
              Finset.single_le_sum (f := fun i => (args i).size)
                (fun _ _ => Nat.zero_le _) (mem_univ k₀)
            simp only [CleanML.size]
            exact_mod_cast (by omega : (args k₀).size ≤ 1 + ∑ i, (args i).size)
          refine ⟨E₀, hE₀card.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsize_k₀ hδpos.le) (by positivity)),
            fun χ hχ σ hσ U hTU _ => ?_⟩
          have hTpoly_vars : (evalσ σ (CleanML.mul args).poly).vars ⊆ (CleanML.mul args).xSupp :=
            vars_aeval_depthSubst_subset σ hσ _ fun k hk =>
              (CleanML.mul args).mem_xSupp_of_mem_vars k hk
          have hstep1 := (partRelRank_le_of_subset χ hTU hTpoly_vars).trans
            (mul_le_of_le_one_right (partRelRank_nonneg _ _ _)
              (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by norm_num)))))
          have hpoly_prod : evalσ σ (CleanML.mul args).poly =
              ∏ k : Fin r, evalσ σ (args k).poly := by
            simp [CleanML.poly, evalσ, map_prod]
          change partRelRank χ U (evalσ σ (CleanML.mul args).poly) ≤ _
          rw [hpoly_prod] at hstep1 ⊢
          have hstep2 := partRelRank_prod_le χ Finset.univ (fun k => (args k).xSupp)
            (fun k => evalσ σ (args k).poly) (fun k₁ _ k₂ _ hne => hdisj_args hne)
            (fun k _ => vars_aeval_depthSubst_subset σ hσ _ fun x hx =>
              (args k).mem_xSupp_of_mem_vars x hx)
          have hstep3 : (∏ k : Fin r, partRelRank χ (args k).xSupp (evalσ σ (args k).poly)) ≤
              partRelRank χ (args k₀).xSupp (evalσ σ (args k₀).poly) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ k₀)]
            refine mul_le_of_le_one_right (partRelRank_nonneg _ _ _) ?_
            exact (prod_le_prod_nonneg (fun _ _ => partRelRank_nonneg _ _ _)
              (fun k _ => (partRelRank_le_imbal χ _ _).trans
                (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                  (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by norm_num)))))).trans
              (by simp)
          exact (hstep1.trans (hstep2.trans hstep3)).trans
            ((hE₀rank χ hχ σ hσ (args k₀).xSupp Finset.Subset.rfl hk₀).trans
              (mul_le_mul_of_nonneg_right hsize_k₀ hδpos.le))
        -- Sub-subcase 2c(ii): all children have `|xSupp| < Tseq j'`; greedy-merge into `q = R / 8`
        -- blocks!
        · push Not at hbig
          have hMpos : 1 ≤ Tseq j' := by
            have := hTseq_mono hj'1; rw [hT1_eq] at this; nlinarith
          have hsum_ge : 2 * q * Tseq j' ≤ ∑ k : Fin r, ((args k).xSupp).card := by
            rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne => hdisj_args hne)]
            change 2 * q * Tseq j' ≤ (CleanML.mul args).xSupp.card
            have h2q : 2 * q * Tseq j' ≤ Tseq j' * R / 2 := by
              have h4q : 4 * q ≤ R := by omega
              have h1 : 2 * (2 * q * Tseq j') ≤ Tseq j' * R := by nlinarith
              omega
            rw [hTj] at hsmall_supp
            omega
          obtain ⟨I, _, hIdisj, hIcard⟩ := exists_greedy_merged_blocks
            (fun k : Fin r => (args k).xSupp) hdisj_args hbig hMpos q Finset.univ hsum_ge
          let G : Fin q → Finset (Fin N0) := fun b => (I b).biUnion fun k => (args k).xSupp
          have hGdisj : Pairwise (Disjoint on G) := fun b₁ b₂ hne => by
            refine (Finset.disjoint_biUnion_left _ _ _).2 fun k₁ hk₁ =>
              (Finset.disjoint_biUnion_right _ _ _).2 fun k₂ hk₂ => ?_
            exact hdisj_args fun hEq =>
              Finset.disjoint_left.1 (hIdisj hne) hk₁ (hEq ▸ hk₂)
          have hG_ge : ∀ b, Tseq 1 ≤ (G b).card := fun b => (hTseq_mono hj'1).trans (hIcard b)
          let E : Finset (BitString N0) :=
            Finset.univ.filter fun χ => #{b : Fin q | t ≤ imbal χ (G b)} < (q + 1) / 2
          refine ⟨E, ?_, fun χ hχ σ hσ U hTU _ => ?_⟩
          · refine (card_disjoint_blocks_bad_le G hGdisj hG_ge).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsq_nat : 16 * t ^ 2 * 2 ^ ((t + 1) / 2) ≤ Tseq 1 + 1 := by
              have h1 := sq_le_four_mul_two_pow_half t (by omega)
              have h2 : 2 ^ (t / 2) * 2 ^ ((t + 1) / 2) = 2 ^ t := by
                rw [← pow_add, show t / 2 + (t + 1) / 2 = t by omega]
              have h3 : 2 ^ t ≤ R := Nat.pow_log_le_self 2 (by omega)
              have h4 : 16 * t ^ 2 * 2 ^ ((t + 1) / 2) ≤ 64 * R := by
                calc 16 * t ^ 2 * 2 ^ ((t + 1) / 2)
                    ≤ 16 * (4 * 2 ^ (t / 2)) * 2 ^ ((t + 1) / 2) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 h1)
                  _ = 64 * (2 ^ (t / 2) * 2 ^ ((t + 1) / 2)) := by ring
                  _ = 64 * 2 ^ t := by rw [h2]
                  _ ≤ 64 * R := Nat.mul_le_mul_left 64 h3
              rw [hT1_eq]; nlinarith
            have hpow_half : (2 : ℝ) ^ ((t : ℝ) / 2) ≤ (2 : ℝ) ^ ((t + 1) / 2) := by
              rw [← Real.rpow_natCast]
              refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
              have : (t : ℝ) ≤ 2 * (((t + 1) / 2 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : t ≤ 2 * ((t + 1) / 2))
              linarith
            have hsq_R : ((4 * (t : ℝ)) * (2 : ℝ) ^ ((t : ℝ) / 4)) ^ 2 ≤
                (√((Tseq 1 + 1 : ℕ) : ℝ)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((t : ℝ) / 4)) 2,
                ← Real.rpow_mul h2pos.le, Real.sq_sqrt (by positivity)]
              have hexp : (t : ℝ) / 4 * (2 : ℕ) = (t : ℝ) / 2 := by push_cast; ring
              rw [hexp]
              have hmul : (4 * (t : ℝ)) ^ 2 * (2 : ℝ) ^ ((t : ℝ) / 2) ≤
                  (16 : ℝ) * (t : ℝ) ^ 2 * (2 : ℝ) ^ ((t + 1) / 2) := by
                have : (4 * (t : ℝ)) ^ 2 = 16 * (t : ℝ) ^ 2 := by ring
                rw [this]
                exact mul_le_mul_of_nonneg_left hpow_half (by positivity)
              have hsq_cast : (16 : ℝ) * (t : ℝ) ^ 2 * (2 : ℝ) ^ ((t + 1) / 2) ≤
                  ((Tseq 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hsq_nat
              linarith
            have hsqrt_ge : (4 * (t : ℝ)) * (2 : ℝ) ^ ((t : ℝ) / 4) ≤ √((Tseq 1 + 1 : ℕ) : ℝ) :=
              le_of_sq_le_sq hsq_R (by positivity)
            have hratio : (t : ℝ) / √((Tseq 1 + 1 : ℕ) : ℝ) ≤
                (2 : ℝ) ^ (-(2 : ℝ) - (t : ℝ) / 4) := by
              rw [div_le_iff₀ (by positivity)]
              have hstep : (2 : ℝ) ^ (-(2 : ℝ) - (t : ℝ) / 4) *
                  ((4 * (t : ℝ)) * (2 : ℝ) ^ ((t : ℝ) / 4)) = (t : ℝ) := by
                calc (2 : ℝ) ^ (-(2 : ℝ) - (t : ℝ) / 4) * ((4 * (t : ℝ)) * (2 : ℝ) ^ ((t : ℝ) / 4))
                    = (4 * (t : ℝ)) *
                        ((2 : ℝ) ^ (-(2 : ℝ) - (t : ℝ) / 4) * (2 : ℝ) ^ ((t : ℝ) / 4)) := by ring
                  _ = (4 * (t : ℝ)) * (2 : ℝ) ^ (-(2 : ℝ)) := by
                        rw [← Real.rpow_add h2pos]; congr 2; ring
                  _ = (t : ℝ) := by norm_num; ring
              calc (t : ℝ) = (2 : ℝ) ^ (-(2 : ℝ) - (t : ℝ) / 4) *
                      ((4 * (t : ℝ)) * (2 : ℝ) ^ ((t : ℝ) / 4)) := hstep.symm
                _ ≤ (2 : ℝ) ^ (-(2 : ℝ) - (t : ℝ) / 4) * √((Tseq 1 + 1 : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
            have hpow_le : ((t : ℝ) / √((Tseq 1 + 1 : ℕ) : ℝ)) ^ ((q + 1) / 2) ≤
                (2 : ℝ) ^ ((-(2 : ℝ) - (t : ℝ) / 4) * (((q + 1) / 2 : ℕ) : ℝ)) := by
              calc _ ≤ ((2 : ℝ) ^ (-(2 : ℝ) - (t : ℝ) / 4)) ^ ((q + 1) / 2) :=
                    pow_le_pow_left₀ (by positivity) hratio _
                _ = (2 : ℝ) ^ ((-(2 : ℝ) - (t : ℝ) / 4) * (((q + 1) / 2 : ℕ) : ℝ)) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
            calc (2 : ℝ) ^ q * ((t : ℝ) / √((Tseq 1 + 1 : ℕ) : ℝ)) ^ ((q + 1) / 2)
                ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ ((-(2 : ℝ) - (t : ℝ) / 4) * (((q + 1) / 2 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
              _ = (2 : ℝ) ^ ((q : ℝ) + (-(2 : ℝ) - (t : ℝ) / 4) * (((q + 1) / 2 : ℕ) : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_add h2pos]
              _ ≤ δ := by
                  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
                  have hhalf : (q : ℝ) ≤ 2 * (((q + 1) / 2 : ℕ) : ℝ) := by
                    exact_mod_cast (by omega : q ≤ 2 * ((q + 1) / 2))
                  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := by positivity
                  nlinarith
              _ ≤ ((CleanML.mul args).size : ℝ) * δ := le_mul_of_one_le_left hδpos.le hTsize_ge1
          · simp only [E, Finset.mem_filter, mem_univ, true_and, not_lt] at hχ
            let Iall : Finset (Fin r) := Finset.univ.biUnion I
            let Irem : Finset (Fin r) := Finset.univ \ Iall
            let P : Fin q → MvPolynomial (Fin N0) F' := fun b => ∏ k ∈ I b, evalσ σ (args k).poly
            let PR : MvPolynomial (Fin N0) F' := ∏ k ∈ Irem, evalσ σ (args k).poly
            let Rrem : Finset (Fin N0) := Irem.biUnion fun k => (args k).xSupp
            have hpoly_regroup : evalσ σ (CleanML.mul args).poly = (∏ b : Fin q, P b) * PR := by
              have h1 : evalσ σ (CleanML.mul args).poly = ∏ k : Fin r, evalσ σ (args k).poly := by
                simp [CleanML.poly, evalσ, map_prod]
              rw [h1]
              have huniv : Iall ∪ Irem = Finset.univ := Finset.union_sdiff_of_subset (subset_univ _)
              have hdisj_IR : Disjoint Iall Irem := Finset.disjoint_sdiff
              rw [← huniv, Finset.prod_union hdisj_IR]
              congr 1
              exact Finset.prod_biUnion fun b₁ _ b₂ _ hne => hIdisj hne
            have hP_vars : ∀ b, (P b).vars ⊆ G b := fun b =>
              (MvPolynomial.vars_prod _).trans (Finset.biUnion_mono fun k _ =>
                vars_aeval_depthSubst_subset σ hσ _ fun x hx => (args k).mem_xSupp_of_mem_vars x hx)
            have hPR_vars : PR.vars ⊆ Rrem :=
              (MvPolynomial.vars_prod _).trans (Finset.biUnion_mono fun k _ =>
                vars_aeval_depthSubst_subset σ hσ _ fun x hx => (args k).mem_xSupp_of_mem_vars x hx)
            have hdisj_GR : Disjoint (Finset.univ.biUnion G) Rrem := by
              refine (Finset.disjoint_biUnion_left _ _ _).2 fun b _ =>
                (Finset.disjoint_biUnion_left _ _ _).2 fun k₁ hk₁ =>
                  (Finset.disjoint_biUnion_right _ _ _).2 fun k₂ hk₂ => ?_
              exact hdisj_args fun hEq =>
                (Finset.mem_sdiff.1 hk₂).2 (hEq ▸ Finset.mem_biUnion.2 ⟨b, mem_univ _, hk₁⟩)
            have hUall_sub : Finset.univ.biUnion G ∪ Rrem ⊆ U := by
              refine Finset.union_subset ?_ ?_
              · refine Finset.biUnion_subset.2 fun b _ => Finset.biUnion_subset.2 fun k _ => ?_
                exact (Finset.subset_biUnion_of_mem (fun i => (args i).xSupp)
                  (mem_univ k)).trans hTU
              · refine Finset.biUnion_subset.2 fun k _ => ?_
                exact (Finset.subset_biUnion_of_mem (fun i => (args i).xSupp)
                  (mem_univ k)).trans hTU
            have hprod_vars : (∏ b : Fin q, P b).vars ⊆ Finset.univ.biUnion G :=
              (MvPolynomial.vars_prod _).trans (Finset.biUnion_mono fun b _ => hP_vars b)
            change partRelRank χ U (evalσ σ (CleanML.mul args).poly) ≤ _
            rw [hpoly_regroup]
            have hstep1 := (partRelRank_le_of_subset χ hUall_sub
              ((MvPolynomial.vars_mul _ _).trans
                (Finset.union_subset_union hprod_vars hPR_vars))).trans
              (mul_le_of_le_one_right (partRelRank_nonneg _ _ _)
                (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                  (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by norm_num)))))
            have hstep2 := partRelRank_mul_le χ hdisj_GR hprod_vars hPR_vars
            have hPR1 : partRelRank χ Rrem PR ≤ 1 :=
              (partRelRank_le_imbal χ Rrem PR).trans
                (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                  (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by norm_num))))
            have hstep3 := partRelRank_prod_le χ Finset.univ G P
              (fun b₁ _ b₂ _ hne => hGdisj hne) (fun b _ => hP_vars b)
            have hprod_bound : (∏ b : Fin q, partRelRank χ (G b) (P b)) ≤ δ := by
              refine (prod_le_prod_nonneg (fun _ _ => partRelRank_nonneg _ _ _)
                (fun b _ => partRelRank_le_imbal χ (G b) (P b))).trans ?_
              rw [← Real.rpow_sum_of_pos h2pos]
              refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
              have hsum_ge : (((q + 1) / 2 : ℕ) : ℝ) * (t : ℝ) ≤
                ∑ b : Fin q, (imbal χ (G b) : ℝ) := by
                calc (((q + 1) / 2 : ℕ) : ℝ) * (t : ℝ)
                    ≤ (#{b : Fin q | t ≤ imbal χ (G b)} : ℝ) * (t : ℝ) :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast hχ) (by positivity)
                  _ = ∑ _b ∈ Finset.univ.filter (fun b : Fin q => t ≤ imbal χ (G b)), (t : ℝ) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin q => t ≤ imbal χ (G b)),
                        (imbal χ (G b) : ℝ) :=
                      Finset.sum_le_sum fun b hb => by exact_mod_cast (Finset.mem_filter.1 hb).2
                  _ ≤ ∑ b : Fin q, (imbal χ (G b) : ℝ) :=
                      Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
              have hsum_neg : ∑ b : Fin q, -((imbal χ (G b) : ℝ) / 2) =
                  -(∑ b : Fin q, (imbal χ (G b) : ℝ)) / 2 := by
                simp only [div_eq_mul_inv, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
              rw [hsum_neg]
              have hhalf : (q : ℝ) ≤ 2 * (((q + 1) / 2 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : q ≤ 2 * ((q + 1) / 2))
              have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := by positivity
              nlinarith
            exact hstep1.trans (hstep2.trans
              ((mul_le_of_le_one_right (partRelRank_nonneg _ _ _) hPR1).trans
              (hstep3.trans (hprod_bound.trans (le_mul_of_one_le_left hδpos.le hTsize_ge1)))))

/-! ### Theorem 5 Part 3b and Unified Theorem 5 -/

/-- **Raz–Yehudayoff (2009) lower bound for product-depth-`Δ` multilinear formulas computing the
matching inverse**: for any `n, Δ ≥ 1` with `L = Nat.log 2 (2 * (n / 2)) ≥ 16`,
`R ≥ 65536`, and `64 * L * R ^ Δ ≤ 2 * (n / 2)`, every product-depth-`≤ Δ` multilinear `SPFormula`
computing the reciprocal of `matchingHardPoly α β` satisfies
`2 ^ ((R / 8) * Nat.log 2 R / 8) ≤ Φ.nodeCount * (2 * (n / 2) + 1)`. -/
theorem ry_const_depth_multilinear_formula_lower_bound {F F' : Type*} [Field F] [Field F']
    [Algebra F F'] {n Δ R : ℕ} {β : F'} (hβ : β ∉ Set.range (algebraMap F F'))
    (α : PairIdx n → F)
    (hgood : ∀ (Y : Finset (Fin n)),
      Y ⊆ univ.filter (fun i : Fin n => i.1 < 2 * (n / 2)) →
      Y.card = n / 2 →
      let W := univ.filter (fun i : Fin n => i.1 < 2 * (n / 2)) \ Y
      ∀ (hY : Y.card = n / 2) (hW : W.card = n / 2) (hdisj : Disjoint Y W)
        (U : Finset (Fin (n / 2))),
        (restrictedLinearInversePoly (fun r => α (canonicalMatching Y W hY hW hdisj r)) β U).coeff
          (subsetDeg U) ≠ 0)
    (hΔ : 1 ≤ Δ)
    (hL16 : 16 ≤ Nat.log 2 (2 * (n / 2)))
    (hR_ge : 65536 ≤ R)
    (hTΔ : 64 * Nat.log 2 (2 * (n / 2)) * R ^ Δ ≤ 2 * (n / 2))
    (Φ : SPFormula F' (matchingVarCount n))
    (hΦml : IsMultilinearFormula Φ)
    (hΦpd : Φ.productDepth ≤ Δ)
    (hΦinv : ∀ a : BitString (matchingVarCount n),
      MvPolynomial.eval (bitPoint a) Φ.polynomial =
        (MvPolynomial.eval (bitPoint a) (matchingHardPoly α β))⁻¹) :
    let m := n / 2
    let q := R / 8
    let t := Nat.log 2 R
    (2 : ℝ) ^ ((q : ℝ) * (t : ℝ) / 8) ≤ (Φ.nodeCount : ℝ) * ((2 * m + 1 : ℕ) : ℝ) := by
  classical
  set m := n / 2
  set N0 := 2 * m
  set L := Nat.log 2 N0
  set q := R / 8
  set t := Nat.log 2 R
  set δ : ℝ := (2 : ℝ) ^ (-((q : ℝ) * (t : ℝ) / 8))
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hR_le : R ≤ N0 := by
    have hRpow : R ≤ R ^ Δ := le_self_pow₀ (by omega) (by omega)
    have h64 : 1 ≤ 64 * L := by omega
    nlinarith
  obtain ⟨T, hTpoly, hTclean, hTsize, hTpd, _⟩ :=
    CleanML.exists_cleanML_of_spFormula Φ hΦml Finset.univ (Finset.subset_univ _)
  obtain ⟨E, hEcard, hErank⟩ := exists_badSet_cleanML (F' := F') hL16 hR_ge hR_le T hTclean Δ
    hΔ le_rfl (hTpd.trans hΦpd)
  by_contra hlt
  dsimp only at hlt
  push Not at hlt
  have hTδ_lt : (T.size : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * δ < 1 := by
    calc (T.size : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * δ
        ≤ (Φ.nodeCount : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * δ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hTsize) (by positivity)) (by positivity)
      _ < (2 : ℝ) ^ ((q : ℝ) * (t : ℝ) / 8) * δ :=
          mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos h2pos _)
      _ = 1 := by rw [← Real.rpow_add h2pos, add_neg_cancel, Real.rpow_zero]
  have hE_lt : (E.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (2 * m) := by
    calc (E.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ)
        ≤ ((T.size : ℝ) * δ * (2 : ℝ) ^ N0) * ((2 * m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hEcard (by positivity)
      _ = ((T.size : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * δ) * (2 : ℝ) ^ N0 := by ring
      _ < 1 * (2 : ℝ) ^ N0 := mul_lt_mul_of_pos_right hTδ_lt (by positivity)
      _ = (2 : ℝ) ^ (2 * m) := by rw [one_mul]
  obtain ⟨χ, hχbal, hχnotE⟩ := exists_balanced_not_mem E hE_lt
  -- Instantiate canonical matching `(Y, W)` from `χ`.
  let Y : Finset (Fin n) := (posPart χ Finset.univ).map
    ⟨fun j => ⟨j.1, by omega⟩, fun j₁ j₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let pref : Finset (Fin n) := univ.filter fun i : Fin n => i.1 < 2 * m
  have hYsub : Y ⊆ pref := fun i hi => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hi
    exact Finset.mem_filter.2 ⟨mem_univ _, j.2⟩
  have hYcard : Y.card = m := by
    rw [Finset.card_map, card_posPart_univ]; exact hχbal
  let W := pref \ Y
  have hpref_card : pref.card = 2 * m := by
    refine (Finset.card_bij (s := pref) (t := (univ : Finset (Fin (2 * m))))
      (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.2 ⟨mem_univ _, j.2⟩, rfl⟩)).trans (by simp)
  have hWcard : W.card = m := by rw [Finset.card_sdiff_of_subset hYsub, hpref_card, hYcard]; omega
  have hdisjYW : Disjoint Y W := Finset.disjoint_sdiff
  let activePairs : Finset (PairIdx n) :=
    Finset.univ.image (canonicalMatching Y W hYcard hWcard hdisjYW)
  let σ_χ : Fin (matchingVarCount n) → Fin N0 ⊕ F' := fun v =>
    if h1 : v.1 < Fintype.card (PairIdx n) then
      let p := (pairIdxEquiv n).symm ⟨v.1, h1⟩
      if p ∈ activePairs then .inr 1 else .inr 0
    else
      let r := v.1 - Fintype.card (PairIdx n)
      if h2 : r < N0 then .inl ⟨r, h2⟩ else .inr 0
  have hσ_ok : ∀ v, (∃ j : Fin N0, v = @pairXVar n ⟨j.1, by omega⟩ ∧ σ_χ v = .inl j) ∨
      ∃ c, σ_χ v = .inr c := by
    intro v; dsimp [σ_χ]
    split_ifs with h1 h2 h3
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · left; refine ⟨⟨v.1 - Fintype.card (PairIdx n), h3⟩, ?_, rfl⟩
      ext; rw [pairXVar_val]; dsimp; omega
    · exact Or.inr ⟨0, rfl⟩
  -- Lower bound: `partRelRank χ univ (evalσ σ_χ T.poly) = 1`.
  have hrel_one : partRelRank χ Finset.univ
      (aeval (fun v => (σ_χ v).elim X MvPolynomial.C) T.poly) = 1 := by
    rw [hTpoly]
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
    have htoPos_inj : Function.Injective toPos := fun r₁ r₂ h =>
      (Y.orderEmbOfFin hYcard).injective (Fin.ext (congrArg (fun x => x.1.1) h))
    have htoNeg_inj : Function.Injective toNeg := fun r₁ r₂ h =>
      (W.orderEmbOfFin hWcard).injective (Fin.ext (congrArg (fun x => x.1.1) h))
    let eY : Fin m ≃ posPart χ Finset.univ :=
      Equiv.ofBijective toPos ((Fintype.bijective_iff_injective_and_card toPos).2 ⟨htoPos_inj,
        hPosCard⟩)
    let eW : Fin m ≃ negPart χ Finset.univ :=
      Equiv.ofBijective toNeg ((Fintype.bijective_iff_injective_and_card toNeg).2 ⟨htoNeg_inj,
        hNegCard⟩)
    refine partRelRank_eq_one_of_matching_inv χ eY eW
      (fun r => α (canonicalMatching Y W hYcard hWcard hdisjYW r)) hβ
      (hgood Y hYsub hYcard hYcard hWcard hdisjYW) _ fun a => ?_
    let a' : BitString (matchingVarCount n) := fun v =>
      if h1 : v.1 < Fintype.card (PairIdx n) then
        decide ((pairIdxEquiv n).symm ⟨v.1, h1⟩ ∈ activePairs)
      else
        let r := v.1 - Fintype.card (PairIdx n)
        if h2 : r < N0 then a ⟨r, h2⟩ else false
    have heval_eq : MvPolynomial.eval (bitPoint a)
        (aeval (fun v => (σ_χ v).elim X MvPolynomial.C) Φ.polynomial) =
        MvPolynomial.eval (bitPoint a') Φ.polynomial := by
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
  -- Upper bound from `exists_badSet_cleanML`: `partRelRank χ univ (evalσ σ_χ T.poly) ≤ T.size * δ <
  -- 1`.
  have hrel_le := hErank χ hχnotE σ_χ hσ_ok Finset.univ (Finset.subset_univ _) (by
    rw [Finset.card_univ, Fintype.card_fin]; exact hTΔ)
  have hrel_lt : (T.size : ℝ) * δ < 1 := by
    calc (T.size : ℝ) * δ
        ≤ (T.size : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * δ :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)))
            (by positivity)
      _ < 1 := hTδ_lt
  linarith

/-- **Theorem 5 (Complete unified statement, `paper.md:146-150`)**:
for any `n`, prime `p`, `k ≥ 1`, finite fields `F ⊂ F'` with `|F| = p^k`, `|F'| = p^(2k)`, and
`p^k ≥ 2^(2n)`, there exist `α : PairIdx n → F` and `β ∈ F' \ F` such that
`f = matchingHardPoly α β` simultaneously satisfies:
1. `f` has no Boolean satisfying assignment;
2. every any-order roABP-`IPS_{LIN'}` refutation of `f` has width at least `2 ^ (n / 2)`;
3. every general multilinear-formula-`IPS_{LIN'}` refutation `Φ` of `f` (when
   `24 ≤ Nat.log 3 (Nat.sqrt (2 * (n / 2)))`) satisfies
   `2 ^ (k_raz ^ 2 / 16) ≤ Φ.nodeCount * (2 * (n / 2) + 1)` (`n ^ Ω(log n)`);
4. every product-depth-`≤ Δ` multilinear-formula-`IPS_{LIN'}` refutation `Φ` of `f` (for `Δ ≥ 1`,
   `16 ≤ Nat.log 2 (2 * (n / 2))`, `65536 ≤ R`, `64 * L * R ^ Δ ≤ 2 * (n / 2)`)
   satisfies `2 ^ ((R / 8) * Nat.log 2 R / 8) ≤ Φ.nodeCount * (2 * (n / 2) + 1)`
   (`n ^ Ω((1 / Δ) * (n / log n) ^ (1 / Δ))`, hence `n ^ Ω((1 / Δ²) * (n / log n) ^ (1 / Δ))`). -/
theorem theorem_5_full {F F' : Type*} [Field F] [Field F'] [Fintype F] [Fintype F']
    [Algebra F F'] {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hcardF : Fintype.card F = p ^ k) (hcardF' : Fintype.card F' = p ^ (2 * k))
    (hpk : 2 ^ (2 * n) ≤ p ^ k) :
    ∃ (α : PairIdx n → F) (β : F'), β ∉ Set.range (algebraMap F F') ∧
      HasNoBoolSolution ![matchingHardPoly α β] ∧
      (∀ (C : MvPolynomial (Fin (matchingVarCount n + 1 + matchingVarCount n)) F') (w : ℕ),
        IsIPSLinPrimeRefutation ![matchingHardPoly α β] C →
        IsOrderROABP w C → 2 ^ (n / 2) ≤ w) ∧
      (24 ≤ Nat.log 3 (Nat.sqrt (2 * (n / 2))) →
        ∀ Φ : SPFormula F' (matchingVarCount n + 1 + matchingVarCount n),
          IsMultilinearFormula Φ →
          IsIPSLinPrimeRefutation ![matchingHardPoly α β] Φ.polynomial →
          let m := n / 2
          let k_raz := Nat.log 3 (Nat.sqrt (2 * m))
          (2 : ℝ) ^ ((k_raz ^ 2 : ℝ) / 16) ≤ (Φ.nodeCount : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) ∧
      (∀ (Δ R : ℕ), 1 ≤ Δ → 16 ≤ Nat.log 2 (2 * (n / 2)) → 65536 ≤ R →
        64 * Nat.log 2 (2 * (n / 2)) * R ^ Δ ≤ 2 * (n / 2) →
        ∀ Φ : SPFormula F' (matchingVarCount n + 1 + matchingVarCount n),
          IsMultilinearFormula Φ →
          Φ.productDepth ≤ Δ →
          IsIPSLinPrimeRefutation ![matchingHardPoly α β] Φ.polynomial →
          let m := n / 2
          let q := R / 8
          let t := Nat.log 2 R
          (2 : ℝ) ^ ((q : ℝ) * (t : ℝ) / 8) ≤ (Φ.nodeCount : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) := by
  classical
  have hlt : Fintype.card F < Fintype.card F' := by
    rw [hcardF, hcardF']
    exact Nat.pow_lt_pow_right hp.one_lt (by omega)
  obtain ⟨β, hβ⟩ := exists_notMem_range_of_card_lt hlt
  obtain ⟨α, hgood⟩ := exists_good_matching_alpha (F := F) (F' := F') (n := n) hβ (by omega)
  refine ⟨α, β, hβ, hasNoBoolSolution_matchingHardPoly α hβ, ?_, ?_, ?_⟩
  · -- Part 2: any-order ROABP width `≥ 2 ^ (n / 2)` (directly from `hgood`).
    intro C w hIPS hroabp
    exact any_order_roabp_width_ge_of_good_alpha hgood hroabp hIPS
  · -- Part 3a: general multilinear-formula-`IPS_{LIN'}` lower bound.
    intro hk24 Φ hΦml hIPS
    have hbound := raz_general_multilinear_formula_lower_bound hβ α hgood hk24
      (ipsReciprocalFormula Φ) (isMultilinearFormula_ipsReciprocalFormula hΦml)
      (eval_ipsReciprocalFormula_eq_inv hIPS)
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast nodeCount_ipsReciprocalFormula_le Φ) (by positivity))
  · -- Part 3b: product-depth-`Δ` multilinear-formula-`IPS_{LIN'}` lower bound.
    intro Δ R hΔ hL16 hR_ge hTΔ Φ hΦml hΦpd hIPS
    have hbound := ry_const_depth_multilinear_formula_lower_bound hβ α hgood hΔ hL16 hR_ge hTΔ
      (ipsReciprocalFormula Φ) (isMultilinearFormula_ipsReciprocalFormula hΦml)
      ((productDepth_ipsReciprocalFormula_le Φ).trans hΦpd)
      (eval_ipsReciprocalFormula_eq_inv hIPS)
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast nodeCount_ipsReciprocalFormula_le Φ) (by positivity))

end Papers.lipics_icalp_2025_22
