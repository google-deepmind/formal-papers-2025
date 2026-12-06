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

public import Papers.lipics_icalp_2025_22.Defs
import CslibFrontier.Foundations.Data.Fin.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frobenius Constant-Depth IPS Upper Bound (Theorem 8)

Formalizes the Frobenius-telescoping constant-depth `IPS_{LIN}` upper bound from Section 1.3.2 of
Behera, Limaye, Ramanathan, and Srinivasan (LIPIcs ICALP 2025), together with a compiling
counterexample showing that the size bound must depend on degree `D` (not just `poly(s, p)`).

## Main definitions

* `spCircuitEdgeSize`: total gate fan-in (edge count) of an `SPCircuit`.

## Main results

* `card_vars_polynomial_le_nodeCount`: variable count is bounded by formula node count.
* `theorem_8_counterexample_poly_s_p`: for `p = 2, k = 1, s = 1, D = n`, the monomial `∏ᵢ xᵢ - β`
  over `GF(4)` forces every IPS refutation to depend on all `n = D` Boolean-axiom variables.
* `theorem_8_constant_depth_ips_upper_bound`: Frobenius telescoping yields a depth-5
  (`productDepth ≤ 2`) `SPFormula` `IPS_{LIN}` refutation of degree `O(k · p · D)` and size
  `poly(s, p, k, D)`.
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial
open Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Logic.PL.Algebraic
open scoped Polynomial

/-! ### Theorem 8: Counterexample to `D`-Independent `poly(s, p)` and Repaired Upper Bound -/

/-- The edge count (total gate fan-in) of an `SPCircuit`, matching `paper.md:118`. -/
@[nolint defsWithUnderscore]
def spCircuitEdgeSize {K : Type*} {N : ℕ} (C : SPCircuit K N) : ℕ :=
  ∑ k : Fin C.size, (C.program.lines k).op.arity

/-- Every variable appearing in `Φ.polynomial.vars` appears as an input leaf of `Φ`, so
`Φ.polynomial.vars.card ≤ Φ.nodeCount`. -/
theorem card_vars_polynomial_le_nodeCount {K : Type*} [CommSemiring K] {N : ℕ}
    (Φ : SPFormula K N) : Φ.polynomial.vars.card ≤ Φ.nodeCount := by
  classical
  have hsub : ∀ F : SPFormula K N, F.polynomial.vars.card ≤ F.nodeCount := by
    intro F
    induction F with
    | input i =>
      rw [SPFormula.polynomial_input, Formula.nodeCount_input]
      rcases subsingleton_or_nontrivial K with _ | _
      · rw [Subsingleton.elim (X i) (0 : MvPolynomial (Fin N) K)]; simp
      · rw [MvPolynomial.vars_X]; simp
    | gate op args ih =>
      rw [Formula.nodeCount_gate]
      cases op with
      | add m c =>
        have hpoly : SPFormula.polynomial (Formula.gate (SigmaPiOp.add m c) args) =
            ∑ j : Fin m, MvPolynomial.C (c j) * SPFormula.polynomial (args j) := rfl
        rw [hpoly]
        calc (∑ j : Fin m, MvPolynomial.C (c j) * SPFormula.polynomial (args j)).vars.card
            ≤ (Finset.univ.biUnion fun j : Fin m =>
                (MvPolynomial.C (c j) * SPFormula.polynomial (args j)).vars).card :=
              Finset.card_le_card (vars_sum_subset _ _)
          _ ≤ ∑ j : Fin m, (MvPolynomial.C (c j) * SPFormula.polynomial (args j)).vars.card :=
              Finset.card_biUnion_le
          _ ≤ ∑ j : Fin m, (SPFormula.polynomial (args j)).vars.card := by
              refine Finset.sum_le_sum fun j _ => Finset.card_le_card ?_
              exact (vars_mul _ _).trans (by simp)
          _ ≤ ∑ j : Fin m, (args j).nodeCount := Finset.sum_le_sum fun j _ => ih j
          _ ≤ ∑ j : Fin m, (args j).nodeCount + 1 := Nat.le_succ _
      | mul m =>
        have hpoly : SPFormula.polynomial (Formula.gate (SigmaPiOp.mul m) args) =
            ∏ j : Fin m, SPFormula.polynomial (args j) := rfl
        rw [hpoly]
        calc (∏ j : Fin m, SPFormula.polynomial (args j)).vars.card
            ≤ (Finset.univ.biUnion fun j : Fin m => (SPFormula.polynomial (args j)).vars).card :=
              Finset.card_le_card (vars_prod _)
          _ ≤ ∑ j : Fin m, (SPFormula.polynomial (args j)).vars.card := Finset.card_biUnion_le
          _ ≤ ∑ j : Fin m, (args j).nodeCount := Finset.sum_le_sum fun j _ => ih j
          _ ≤ ∑ j : Fin m, (args j).nodeCount + 1 := Nat.le_succ _
      | const a =>
        have hpoly : SPFormula.polynomial (Formula.gate (SigmaPiOp.const a) args) =
            MvPolynomial.C a := rfl
        rw [hpoly, vars_C, Finset.card_empty]
        exact Nat.zero_le _
  exact hsub Φ

/-- **Counterexample to `D`-independent `poly(s, p)` in Theorem 8 (`paper.md:173-178`)**:
over `GF(4) ⊃ GF(2)` (`p = 2, k = 1`), the 1-monomial polynomial `f(x) = ∏ᵢ xᵢ` of sparsity `s = 1`
and degree `D = n` has `f - β` unsatisfiable over `{0, 1}^n`, yet *every* IPS refutation `C` of
`f - β` must depend on all `n = D` Boolean-axiom variables `z₁, …, zₙ` (hence `C.vars.card ≥ D`,
so no bound `poly(s, p)` independent of `D` can hold). -/
theorem theorem_8_counterexample_poly_s_p :
    ∀ B : ℕ, ∃ (n : ℕ) (f : MvPolynomial (Fin n) (ZMod 2)) (β : GaloisField 2 2),
      β ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) ∧
      sparsity f = 1 ∧
      f.totalDegree = n ∧
      HasNoBoolSolution ![MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 2)) f -
        MvPolynomial.C β] ∧
      ∀ C : MvPolynomial (Fin (n + 1 + n)) (GaloisField 2 2),
        IsIPSRefutation ![MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 2)) f -
          MvPolynomial.C β] C →
        B < C.vars.card := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let instF : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hlt : Fintype.card (ZMod 2) < @Fintype.card (GaloisField 2 2) instF := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  obtain ⟨β, hβ⟩ := @exists_notMem_range_of_card_lt (ZMod 2) (GaloisField 2 2) _ _ _ instF _ hlt
  intro B
  let n := B + 1
  let f : MvPolynomial (Fin n) (ZMod 2) := ∏ i : Fin n, X i
  have hf_mono : f = monomial (subsetDeg Finset.univ) (1 : ZMod 2) := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => by simp [subsetDeg_apply]
  refine ⟨n, f, β, hβ, ?_, ?_, hasNoBoolSolution_sub_of_notMem_range f hβ, fun C hC => ?_⟩
  · simp only [sparsity_eq_card_support, hf_mono, support_monomial, one_ne_zero, ↓reduceIte,
      Finset.card_singleton]
  · rw [hf_mono, totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [subsetDeg_apply]
  · -- Show every `zVar n 1 i` belongs to `C.vars`.
    have hzmem : ∀ i : Fin n, zVar n 1 i ∈ C.vars := by
      intro i
      by_contra hnot
      -- Evaluate `C` at `x_j = 1` (`j ≠ i`), `x_i = β`.
      let x : Fin n → GaloisField 2 2 := fun j => if j = i then β else 1
      have hfx : MvPolynomial.eval x (MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 2)) f -
          MvPolynomial.C β) = 0 := by
        simp only [f, map_sub, map_prod, map_X, eval_C, x]
        rw [Finset.prod_eq_single i (fun j _ hne => by simp [hne]) (fun h => absurd (mem_univ i) h)]
        simp
      have hbool : ∀ j : Fin n, j ≠ i → MvPolynomial.eval x (boolAxiom j) = 0 := fun j hne => by
        simp [boolAxiom, x, hne]
      have h1 := congrArg (MvPolynomial.eval x) hC.2
      have h0 := congrArg (MvPolynomial.eval x) hC.1
      rw [map_one, eval_aeval_eq] at h1
      rw [map_zero, eval_aeval_eq] at h0
      have heq : eval₂ (RingHom.id _)
          (fun v => MvPolynomial.eval x (ipsSubst
            ![MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 2)) f - MvPolynomial.C β] v)) C =
          eval₂ (RingHom.id _) (fun v => MvPolynomial.eval x (ipsZeroSubst n 1 _ v)) C := by
        rw [eval₂_eq, eval₂_eq]
        refine Finset.sum_congr rfl fun d hd => ?_
        congr 1
        refine Finset.prod_congr rfl fun v hv => ?_
        congr 1
        have hvC : v ∈ C.vars := (mem_vars_iff_mem_support _).2 ⟨d, hd, hv⟩
        by_cases h1v : v.1 < n
        · rw [ipsSubst_of_lt _ h1v, ipsZeroSubst_of_lt h1v]
        · by_cases h2v : v.1 < n + 1
          · have hsub : v.1 - n = 0 := by omega
            rw [ipsSubst_of_mid _ h1v h2v, ipsZeroSubst_of_ge h1v, map_zero]
            have hidx : (⟨v.1 - n, by omega⟩ : Fin 1) = 0 := Fin.ext hsub
            simpa [hidx] using hfx
          · let j : Fin n := ⟨v.1 - (n + 1), by omega⟩
            have hvz : v = zVar n 1 j := by ext; rw [zVar_val]; dsimp [j]; omega
            have hji : j ≠ i := fun h => hnot (h ▸ hvz ▸ hvC)
            rw [ipsSubst_of_ge _ h1v h2v, ipsZeroSubst_of_ge h1v, map_zero]
            exact hbool j hji
      rw [heq, h0] at h1
      exact zero_ne_one h1
    have hcard : n ≤ C.vars.card := by
      have hsub : (Finset.univ : Finset (Fin n)).image (zVar n 1) ⊆ C.vars := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
        exact hzmem i
      have := (Finset.card_le_card hsub)
      rw [Finset.card_image_of_injective _ (zVar_injective n 1), Finset.card_univ,
        Fintype.card_fin] at this
      exact this
    omega

/-- Explicit list of variables (with multiplicity) representing a monomial `m : Fin n →₀ ℕ`. -/
private def monomialVarList {n : ℕ} (m : Fin n →₀ ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (m i) i

private theorem length_monomialVarList {n : ℕ} (m : Fin n →₀ ℕ) :
    (monomialVarList m).length = m.sum (fun _ k => k) := by
  rw [monomialVarList, List.length_flatMap, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [List.length_replicate, ← Fin.sum_univ_def]

private theorem sum_fin_getElem {α β : Type*} [AddCommMonoid β] (L : List α) (g : α → β) :
    (∑ i : Fin L.length, g L[i]) = (L.map g).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (fun i h1 h2 => by simp)

private theorem prod_flatMap {α M : Type*} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

private theorem prod_map_X_monomialVarList {n : ℕ} {R : Type*} [CommSemiring R] (m : Fin n →₀ ℕ) :
    ((monomialVarList m).map (X (R := R))).prod = monomial m 1 := by
  rw [monomialVarList, List.map_flatMap, prod_flatMap, monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hterm : ∀ i : Fin n, ((List.replicate (m i) i).map (X (R := R))).prod = X i ^ m i :=
    fun i => by
    rw [List.map_replicate, List.prod_replicate]
  simp only [hterm, ← Fin.prod_univ_def]

/-- Telescoping decomposition of `(∏ L)^2 - (∏ L)` as a sum of `L.length` single-monomial
multiples of `boolAxiom (L[r])`. -/
private theorem prod_sq_sub_prod_eq_sum {n : ℕ} {R : Type*} [CommRing R] (L : List (Fin n)) :
    ((L.map (X (R := R))).prod) ^ 2 - (L.map (X (R := R))).prod =
      ∑ r : Fin L.length,
        (((L.take r.1).map (X (R := R))).prod ^ 2 *
          ((L.drop (r.1 + 1)).map (X (R := R))).prod) * boolAxiom (L[r]) := by
  induction L with
  | nil => simp
  | cons v vs ih =>
    simp only [List.length_cons]
    rw [List.map_cons, List.prod_cons, Fin.sum_univ_succ]
    have hsplit : (X v * (vs.map (X (R := R))).prod) ^ 2 - X v * (vs.map (X (R := R))).prod =
        (vs.map (X (R := R))).prod * boolAxiom v +
          X v ^ 2 * (((vs.map (X (R := R))).prod) ^ 2 - (vs.map (X (R := R))).prod) := by
      simp only [boolAxiom]; ring
    rw [hsplit, ih, Finset.mul_sum]
    congr 1
    · simp [mul_comm]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.map_cons,
        List.prod_cons]
      have hget : (v :: vs)[r.succ] = vs[r] := rfl
      rw [hget]
      ring

/-- Geometric-sum factorization `u^p - u = (u^2 - u) * ∑_{r=0}^{p-2} u^r` for `p ≥ 2`. -/
private theorem pow_sub_self_eq_sq_sub_mul_geom {R : Type*} [CommRing R] (u : R) {p : ℕ}
    (hp : 2 ≤ p) :
    u ^ p - u = (u ^ 2 - u) * ∑ r ∈ range (p - 1), u ^ r := by
  have h : (u - 1) * ∑ r ∈ range (p - 1), u ^ r = u ^ (p - 1) - 1 := by
    have := geom_sum_mul u (p - 1)
    exact (mul_comm _ _).trans this
  calc u ^ p - u = u * (u ^ (p - 1) - 1) := by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    _ = u * ((u - 1) * ∑ r ∈ range (p - 1), u ^ r) := by rw [h]
    _ = (u ^ 2 - u) * ∑ r ∈ range (p - 1), u ^ r := by ring

private theorem sum_finProd_symm {α : Type*} [AddCommMonoid α] {a b : ℕ} (g : Fin a → Fin b → α) :
    (∑ p : Fin (a * b), g (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) =
      ∑ i : Fin a, ∑ j : Fin b, g i j := by
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin a × Fin b => g q.1 q.2) (fun _ => rfl),
    Fintype.sum_prod_type]

/-- Algebraic reindexing identity matching the sum of `(j, m)` `z`-terms to
`∑ v, rename (xVar n 1) (B_poly v) * X (zVar n 1 v)`. -/
private theorem sum_rename_B_eq {F : Type*} [Field F] {k n : ℕ} (c : F)
    (supp : Finset (Fin n →₀ ℕ))
    (P : ℕ → MvPolynomial (Fin n) F)
    (coeffJM : ℕ → (Fin n →₀ ℕ) → F)
    (G : (Fin n →₀ ℕ) → MvPolynomial (Fin n) F)
    (V : (m : Fin n →₀ ℕ) → Fin (monomialVarList m).length → MvPolynomial (Fin n) F) :
    (∑ j : Fin k, ∑ idx : Fin supp.toList.length,
        (-(MvPolynomial.C c⁻¹) * MvPolynomial.C (coeffJM j.1 supp.toList[idx])) *
          (rename (xVar n 1) (P j.1) * rename (xVar n 1) (G supp.toList[idx]) *
            ∑ r : Fin (monomialVarList supp.toList[idx]).length,
              rename (xVar n 1) (V supp.toList[idx] r) *
                X (zVar n 1 ((monomialVarList supp.toList[idx])[r])))) =
      ∑ v : Fin n,
        rename (xVar n 1)
          (-MvPolynomial.C c⁻¹ * ∑ j ∈ range k, P j *
            ∑ m ∈ supp, MvPolynomial.C (coeffJM j m) * G m *
              ∑ r : Fin (monomialVarList m).length,
                if (monomialVarList m)[r] = v then V m r else 0) *
          X (zVar n 1 v) := by
  classical
  have hRHS : ∀ v : Fin n,
      rename (xVar n 1)
        (-MvPolynomial.C c⁻¹ * ∑ j ∈ range k, P j *
          ∑ m ∈ supp, MvPolynomial.C (coeffJM j m) * G m *
            ∑ r : Fin (monomialVarList m).length,
              if (monomialVarList m)[r] = v then V m r else 0) *
        X (zVar n 1 v) =
      ∑ j : Fin k, ∑ idx : Fin supp.toList.length,
        (-(MvPolynomial.C c⁻¹) * MvPolynomial.C (coeffJM j.1 supp.toList[idx])) *
          (rename (xVar n 1) (P j.1) * rename (xVar n 1) (G supp.toList[idx]) *
            ∑ r : Fin (monomialVarList supp.toList[idx]).length,
              if (monomialVarList supp.toList[idx])[r] = v then
                rename (xVar n 1) (V supp.toList[idx] r) * X (zVar n 1 v)
              else 0) := fun v => by
    rw [map_mul, map_neg, rename_C, map_sum, Finset.mul_sum, Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_sum]
    have hsupp : (∑ m ∈ supp,
        rename (xVar n 1) (MvPolynomial.C (coeffJM j.1 m) * G m *
          ∑ r : Fin (monomialVarList m).length,
            if (monomialVarList m)[r] = v then V m r else 0)) =
        ∑ idx : Fin supp.toList.length,
          rename (xVar n 1) (MvPolynomial.C (coeffJM j.1 supp.toList[idx]) * G supp.toList[idx] *
            ∑ r : Fin (monomialVarList supp.toList[idx]).length,
              if (monomialVarList supp.toList[idx])[r] = v then V supp.toList[idx] r else 0) := by
      symm
      rw [sum_fin_getElem supp.toList (fun m =>
        rename (xVar n 1) (MvPolynomial.C (coeffJM j.1 m) * G m *
          ∑ r : Fin (monomialVarList m).length,
            if (monomialVarList m)[r] = v then V m r else 0)),
        ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsupp, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [map_mul, rename_C, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · ring
    · simp
  simp_rw [hRHS]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp_rw [← Finset.mul_sum]
  congr 2
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single ((monomialVarList supp.toList[idx])[r])
    (fun v _ hne => by
      have hne' : (monomialVarList supp.toList[idx])[r] ≠ v := hne.symm
      simp only [hne', ↓reduceIte])
    (fun h => absurd (mem_univ _) h)]
  simp

private noncomputable def frobLPoly {F : Type*} [CommRing F] {n : ℕ} (p : ℕ)
    (f : MvPolynomial (Fin n) F) (β : F) (j : ℕ) : MvPolynomial (Fin n) F :=
  (∑ m ∈ f.support, MvPolynomial.C ((f.coeff m) ^ (p ^ j)) * monomial m 1) -
    MvPolynomial.C (β ^ (p ^ j))

private noncomputable def frobVarFactor {F : Type*} [CommRing F] {n : ℕ} (m : Fin n →₀ ℕ)
    (r : Fin (monomialVarList m).length) : MvPolynomial (Fin n) F :=
  (((monomialVarList m).take r.1).map X).prod ^ 2 *
    (((monomialVarList m).drop (r.1 + 1)).map X).prod

private noncomputable def frobGeomFactor {F : Type*} [CommRing F] {n : ℕ} (p : ℕ)
    (m : Fin n →₀ ℕ) : MvPolynomial (Fin n) F :=
  ∑ t ∈ range (p - 1), (monomial m (1 : F)) ^ t

private noncomputable def frobAPoly {F : Type*} [Field F] {n : ℕ} (p k : ℕ)
    (f : MvPolynomial (Fin n) F) (β : F) : MvPolynomial (Fin n) F :=
  MvPolynomial.C (β - β ^ (p ^ k))⁻¹ * ((∏ j ∈ range k, frobLPoly p f β j ^ (p - 1)) - 1)

private noncomputable def frobBPoly {F : Type*} [Field F] {n : ℕ} (p k : ℕ)
    (f : MvPolynomial (Fin n) F) (β : F) (v : Fin n) : MvPolynomial (Fin n) F :=
  - MvPolynomial.C (β - β ^ (p ^ k))⁻¹ *
    ∑ j ∈ range k, (∏ i ∈ Ico (j + 1) k, frobLPoly p f β i ^ (p - 1)) *
      ∑ m ∈ f.support, MvPolynomial.C ((f.coeff m) ^ (p ^ (j + 1))) * frobGeomFactor p m *
        ∑ r : Fin (monomialVarList m).length,
          if (monomialVarList m)[r] = v then frobVarFactor m r else 0

private theorem hasNoBoolSolution_frob {F : Type*} [Field F] {p k n : ℕ}
    (hp : p.Prime) [CharP F p] (f : MvPolynomial (Fin n) F)
    (hf : ∀ m : Fin n →₀ ℕ, (f.coeff m) ^ (p ^ k) = f.coeff m)
    {β : F} (hβ : β ^ (p ^ k) ≠ β) :
    HasNoBoolSolution ![f - MvPolynomial.C β] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rw [hasNoBoolSolution_single_iff]
  intro a hzero
  rw [map_sub, eval_C, sub_eq_zero] at hzero
  have hfpk : (MvPolynomial.eval (bitPoint a) f) ^ (p ^ k) =
      MvPolynomial.eval (bitPoint a) f := by
    rw [show f = ∑ m ∈ f.support, monomial m (f.coeff m) from as_sum f, map_sum,
      sum_pow_char_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eval_monomial, mul_pow, hf m, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    cases h : a i
    · simp only [bitPoint, h, bitVal_false]
      by_cases hm : m i = 0
      · simp [hm]
      · rw [zero_pow hm, zero_pow (pow_ne_zero k hp.ne_zero)]
    · simp [bitPoint, h]
  rw [hzero] at hfpk
  exact hβ hfpk

private theorem frob_cert_eq_one {F : Type*} [Field F] {p k n : ℕ}
    (hp : p.Prime) [CharP F p] (f : MvPolynomial (Fin n) F)
    (hf : ∀ m : Fin n →₀ ℕ, (f.coeff m) ^ (p ^ k) = f.coeff m)
    {β : F} (hβ : β ^ (p ^ k) ≠ β) :
    frobAPoly p k f β * (f - MvPolynomial.C β) +
      ∑ v : Fin n, frobBPoly p k f β v * boolAxiom v = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let mPoly (m : Fin n →₀ ℕ) : MvPolynomial (Fin n) F := monomial m 1
  have hL0 : frobLPoly p f β 0 = f - MvPolynomial.C β := by
    simp only [frobLPoly, pow_zero, pow_one]
    congr 1
    conv_rhs => rw [as_sum f]
    refine Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial, mul_one]
  have hLk : frobLPoly p f β k = frobLPoly p f β 0 + MvPolynomial.C (β - β ^ (p ^ k)) := by
    simp only [frobLPoly, pow_zero, pow_one, hf, map_sub]
    ring
  let E_poly (j : ℕ) : MvPolynomial (Fin n) F :=
    ∑ m ∈ f.support, MvPolynomial.C ((f.coeff m) ^ (p ^ (j + 1))) * (mPoly m ^ p - mPoly m)
  have hfrob : ∀ j : ℕ, frobLPoly p f β j ^ p = frobLPoly p f β (j + 1) + E_poly j := fun j => by
    have hsub_pow : frobLPoly p f β j ^ p =
        (∑ m ∈ f.support, MvPolynomial.C ((f.coeff m) ^ (p ^ j)) * mPoly m) ^ p -
          MvPolynomial.C (β ^ (p ^ j)) ^ p :=
      sub_pow_char _ _
    have hsum_pow : (∑ m ∈ f.support, MvPolynomial.C ((f.coeff m) ^ (p ^ j)) * mPoly m) ^ p =
        ∑ m ∈ f.support, (MvPolynomial.C ((f.coeff m) ^ (p ^ j)) * mPoly m) ^ p :=
      map_sum (frobenius (MvPolynomial (Fin n) F) p) _ _
    rw [hsub_pow, hsum_pow]
    have hterm : ∀ m ∈ f.support,
        (MvPolynomial.C ((f.coeff m) ^ (p ^ j)) * mPoly m) ^ p =
          MvPolynomial.C ((f.coeff m) ^ (p ^ (j + 1))) * mPoly m ^ p := fun m _ => by
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_succ]
    rw [Finset.sum_congr rfl hterm, ← map_pow, ← pow_mul, ← pow_succ]
    simp only [frobLPoly, E_poly, mPoly, mul_sub, Finset.sum_sub_distrib]
    ring
  have htelescope :
      frobLPoly p f β k - (∏ j ∈ range k, frobLPoly p f β j ^ (p - 1)) * frobLPoly p f β 0 =
        - ∑ j ∈ range k, (∏ i ∈ Ico (j + 1) k, frobLPoly p f β i ^ (p - 1)) * E_poly j := by
    have hstep : ∀ j ∈ range k,
        (∏ i ∈ Ico (j + 1) k, frobLPoly p f β i ^ (p - 1)) * frobLPoly p f β (j + 1) -
          (∏ i ∈ Ico j k, frobLPoly p f β i ^ (p - 1)) * frobLPoly p f β j =
        - ((∏ i ∈ Ico (j + 1) k, frobLPoly p f β i ^ (p - 1)) * E_poly j) := fun j hj => by
      have hjk : j < k := Finset.mem_range.1 hj
      have hprod_split : ∏ i ∈ Ico j k, frobLPoly p f β i ^ (p - 1) =
          frobLPoly p f β j ^ (p - 1) * ∏ i ∈ Ico (j + 1) k, frobLPoly p f β i ^ (p - 1) := by
        rw [← Finset.prod_Ico_consecutive (f := fun i => frobLPoly p f β i ^ (p - 1))
            (Nat.le_succ j) hjk, Nat.Ico_succ_singleton, Finset.prod_singleton]
      have hLp : frobLPoly p f β j ^ (p - 1) * frobLPoly p f β j = frobLPoly p f β j ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hprod_split, mul_comm (frobLPoly p f β j ^ (p - 1)), mul_assoc, hLp, hfrob j]
      ring
    have hsum_eq := Finset.sum_congr rfl hstep
    rw [Finset.sum_neg_distrib] at hsum_eq
    let g (t : ℕ) : MvPolynomial (Fin n) F :=
      (∏ i ∈ Ico t k, frobLPoly p f β i ^ (p - 1)) * frobLPoly p f β t
    have htele : ∑ j ∈ range k, (g (j + 1) - g j) = g k - g 0 := Finset.sum_range_sub g k
    have hg0 : g 0 = (∏ j ∈ range k, frobLPoly p f β j ^ (p - 1)) * frobLPoly p f β 0 := by
      simp [g, Nat.Ico_zero_eq_range]
    have hgk : g k = frobLPoly p f β k := by simp [g]
    rw [hg0, hgk] at htele
    rw [← htele]
    exact hsum_eq
  let c : F := β - β ^ (p ^ k)
  have hc : c ≠ 0 := sub_ne_zero.2 hβ.symm
  have hm_pow_sub : ∀ m : Fin n →₀ ℕ,
      mPoly m ^ p - mPoly m =
        frobGeomFactor p m * ∑ r : Fin (monomialVarList m).length,
          frobVarFactor m r * boolAxiom ((monomialVarList m)[r]) := fun m => by
    simp only [mPoly, frobGeomFactor, frobVarFactor]
    rw [← prod_map_X_monomialVarList m]
    have h1 := pow_sub_self_eq_sq_sub_mul_geom ((monomialVarList m).map (X (R := F))).prod hp2
    have h2 := prod_sq_sub_prod_eq_sum (R := F) (monomialVarList m)
    rw [h1, h2, mul_comm]
  have hBsum : ∑ v : Fin n, frobBPoly p k f β v * boolAxiom v =
      - MvPolynomial.C c⁻¹ * ∑ j ∈ range k, (∏ i ∈ Ico (j +
        1) k, frobLPoly p f β i ^ (p - 1)) * E_poly j := by
    simp only [frobBPoly, c, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    congr 2
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    simp_rw [E_poly, hm_pow_sub, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 2
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single ((monomialVarList m)[r])
      (fun v _ hne => by
        have hne' : (monomialVarList m)[r] ≠ v := hne.symm
        simp only [hne', ↓reduceIte, zero_mul])
      (fun h => absurd (mem_univ _) h)]
    simp
  rw [hBsum, ← hL0]
  have hsub : MvPolynomial.C c =
      (∏ j ∈ range k, frobLPoly p f β j ^ (p - 1)) * frobLPoly p f β 0 - frobLPoly p f β 0 -
        ∑ j ∈ range k, (∏ i ∈ Ico (j + 1) k, frobLPoly p f β i ^ (p - 1)) * E_poly j := by
    have h1 : MvPolynomial.C c = frobLPoly p f β k - frobLPoly p f β 0 := by rw [hLk]; ring
    rw [h1]
    linear_combination htelescope
  have hmul : frobAPoly p k f β * frobLPoly p f β 0 +
      (- MvPolynomial.C c⁻¹ * ∑ j ∈ range k,
        (∏ i ∈ Ico (j + 1) k, frobLPoly p f β i ^ (p - 1)) * E_poly j) =
      MvPolynomial.C c⁻¹ * MvPolynomial.C c := by
    rw [hsub]
    simp only [frobAPoly, c]
    ring
  rw [hmul, ← map_mul, inv_mul_cancel₀ hc, map_one]

private theorem frob_ips_totalDegree_le {F : Type*} [Field F] {p k n : ℕ}
    (hp2 : 2 ≤ p) (f : MvPolynomial (Fin n) F) (β : F) :
    (rename (xVar n 1) (frobAPoly p k f β) * X (yVar n 1 0) +
      ∑ v : Fin n, rename (xVar n 1) (frobBPoly p k f β v) * X (zVar n 1 v)).totalDegree ≤
      (k * (p - 1) + p + 1) * f.totalDegree + 1 := by
  classical
  set D := f.totalDegree
  have hL_deg : ∀ j, (frobLPoly p f β j).totalDegree ≤ D := fun j => by
    refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
    refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_monomial_le _ _).trans
      (Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hm)
  have hprodL_deg : ∀ S : Finset ℕ, (∏ i ∈ S, frobLPoly p f β i ^ (p - 1)).totalDegree ≤
      S.card * (p - 1) * D := fun S => by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ S, (frobLPoly p f β i ^ (p - 1)).totalDegree
        ≤ ∑ _i ∈ S, (p - 1) * D :=
          Finset.sum_le_sum (f := fun i => (frobLPoly p f β i ^ (p - 1)).totalDegree)
            fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hL_deg i))
      _ = S.card * (p - 1) * D := by simp [mul_assoc]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have hAdeg : (rename (xVar n 1) (frobAPoly p k f β)).totalDegree ≤ k * (p - 1) * D := by
      rw [totalDegree_rename_of_injective (xVar_injective n 1)]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_one]; omega))
      simpa using hprodL_deg (range k)
    rw [totalDegree_X]
    have : k * (p - 1) * D ≤ (k * (p - 1) + p + 1) * D := Nat.mul_le_mul_right D (by omega)
    omega
  · refine totalDegree_finsetSum_le fun v _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have hBdeg : (rename (xVar n 1) (frobBPoly p k f β v)).totalDegree ≤
        (k * (p - 1) + p + 1) * D := by
      rw [totalDegree_rename_of_injective (xVar_injective n 1)]
      refine (totalDegree_mul _ _).trans ?_
      have hC0 : (-MvPolynomial.C (β - β ^ (p ^ k))⁻¹ :
          MvPolynomial (Fin n) F).totalDegree = 0 := by
        rw [totalDegree_neg, totalDegree_C]
      rw [hC0, zero_add]
      refine totalDegree_finsetSum_le fun j _ => ?_
      refine (totalDegree_mul _ _).trans ?_
      have hIco_deg : (∏ i ∈ Ico (j + 1) k, frobLPoly p f β i ^ (p - 1)).totalDegree ≤
          k * (p - 1) * D := by
        refine (hprodL_deg _).trans ?_
        rw [Nat.card_Ico]
        exact Nat.mul_le_mul_right D (Nat.mul_le_mul_right (p - 1) (by omega))
      have hm_sum_deg : (∑ m ∈ f.support, MvPolynomial.C ((f.coeff m) ^ (p ^ (j + 1))) *
          frobGeomFactor p m * ∑ r : Fin (monomialVarList m).length,
            if (monomialVarList m)[r] =
              v then frobVarFactor m r else 0).totalDegree ≤ (p + 1) * D := by
        refine totalDegree_finsetSum_le fun m hm => ?_
        refine (totalDegree_mul _ _).trans ?_
        have h1 : (MvPolynomial.C ((f.coeff m) ^ (p ^ (j + 1))) *
            frobGeomFactor p m).totalDegree ≤ (p - 1) * D := by
          refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_C, zero_add]
          refine totalDegree_finsetSum_le fun t ht => ?_
          have htm : t < p - 1 := Finset.mem_range.1 ht
          refine (totalDegree_pow _ _).trans ?_
          have hmd : (monomial m (1 : F)).totalDegree ≤ D :=
            (totalDegree_monomial_le _ _).trans
              (Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hm)
          exact Nat.mul_le_mul (by omega) hmd
        have h2 : (∑ r : Fin (monomialVarList m).length,
            if (monomialVarList m)[r] = v then frobVarFactor (F := F) m r else 0).totalDegree ≤
            2 * D := by
          refine totalDegree_finsetSum_le fun r _ => ?_
          split_ifs
          · refine (totalDegree_mul _ _).trans ?_
            have hlist_deg : ∀ L : List (Fin n), ((L.map (X (R :=
              F))).prod).totalDegree ≤ L.length := by
              intro L
              induction L with
              | nil => simp
              | cons a as iha =>
                rw [List.map_cons, List.prod_cons, List.length_cons]
                exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
            have ha := (totalDegree_pow
              (((monomialVarList m).take r.1).map (X (R := F))).prod 2).trans
                (Nat.mul_le_mul_left 2 (hlist_deg ((monomialVarList m).take r.1)))
            have hb := hlist_deg ((monomialVarList m).drop (r.1 + 1))
            have hmlen : (monomialVarList m).length ≤ D := by
              rw [length_monomialVarList]
              exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hm
            simp only [List.length_take, List.length_drop] at ha hb
            omega
          · simp
        have hadd : (p - 1) * D + 2 * D = (p + 1) * D := by
          have : (p - 1) + 2 = p + 1 := by omega
          rw [← add_mul, this]
        omega
      have htot : k * (p - 1) * D + (p + 1) * D = (k * (p - 1) + p + 1) * D := by ring
      omega
    omega

private def listProdF {F : Type*} {N : ℕ} (L : List (Fin N)) : SPFormula F N :=
  SPFormula.mul fun t : Fin L.length => Formula.input L[t]

private theorem listProdF_polynomial {F : Type*} [CommRing F] {N : ℕ} (L : List (Fin N)) :
    (listProdF (F := F) L).polynomial = (L.map X).prod := by
  rw [listProdF, SPFormula.polynomial_mul]
  simp only [SPFormula.polynomial_input]
  exact (List.prod_ofFn (f := fun t : Fin L.length => (X L[t] : MvPolynomial (Fin N) F))).symm.trans
    (by simp)

private theorem listProdF_productDepth {F : Type*} {N : ℕ} (L : List (Fin N)) :
    (listProdF (F := F) L).productDepth ≤ 1 := by
  rw [listProdF, SPFormula.productDepth_mul]
  simp [SPFormula.productDepth_input]

private theorem listProdF_depth {F : Type*} {N : ℕ} (L : List (Fin N)) :
    (listProdF (F := F) L).depth ≤ 1 := by
  simp only [listProdF, SPFormula.mul, Formula.depth_gate, Formula.depth_input]
  exact Nat.succ_le_succ (Finset.sup_le fun _ _ => le_rfl)

private theorem listProdF_nodeCount {F : Type*} {N : ℕ} (L : List (Fin N)) :
    (listProdF (F := F) L).nodeCount = L.length + 1 := by
  simp [listProdF, SPFormula.mul, Formula.nodeCount_gate, Formula.nodeCount_input]

private theorem frob_nodeCount_arith {k p s D yN jmN : ℕ} (hp2 : 2 ≤ p)
    (hy : yN ≤ k * p * (s * (D + 1) + 2) + 2)
    (hjm : jmN ≤ k * s * (k * p * (s * (D + 1) + 2) + p * (p * D + 1) + D * (2 * D + 2) + 3)) :
    jmN + yN + 1 + 1 ≤ 4 * (k + 1) ^ 2 * p ^ 2 * (s + 1) ^ 2 * (D + 2) ^ 2 + 4 := by
  set M := (k + 1) * p ^ 2 * (s + 1) * (D + 2) ^ 2
  have hks1 : 1 ≤ (k + 1) * (s + 1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos s))
  have h1 : k * p * (s * (D + 1) + 2) ≤ M := by
    have hkp : k * p ≤ (k + 1) * p ^ 2 := Nat.mul_le_mul (Nat.le_succ k) (by nlinarith)
    have hD1 : D + 1 ≤ (D + 2) ^ 2 := by nlinarith
    have hD2 : 2 ≤ (D + 2) ^ 2 := by nlinarith
    have hsd : s * (D + 1) + 2 ≤ (s + 1) * (D + 2) ^ 2 := by
      calc s * (D + 1) + 2 ≤ s * (D + 2) ^ 2 + (D + 2) ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul_left s hD1) hD2
        _ = (s + 1) * (D + 2) ^ 2 := by ring
    simpa only [M, mul_assoc] using Nat.mul_le_mul hkp hsd
  have h2 : p * (p * D + 1) ≤ M := by
    have hD1 : D + 1 ≤ (D + 2) ^ 2 := by nlinarith
    have hpD : p * (p * D + 1) ≤ p ^ 2 * (D + 2) ^ 2 := by
      have hsub : p * D + 1 ≤ p * (D + 2) ^ 2 := by nlinarith
      calc p * (p * D + 1) ≤ p * (p * (D + 2) ^ 2) := Nat.mul_le_mul_left p hsub
        _ = p ^ 2 * (D + 2) ^ 2 := by ring
    calc p * (p * D + 1) ≤ p ^ 2 * (D + 2) ^ 2 := hpD
      _ = 1 * (p ^ 2 * (D + 2) ^ 2) := (one_mul _).symm
      _ ≤ ((k + 1) * (s + 1)) * (p ^ 2 * (D + 2) ^ 2) := Nat.mul_le_mul_right _ hks1
      _ = M := by ring
  have h3 : D * (2 * D + 2) + 3 ≤ M := by
    have hD : D * (2 * D + 2) + 3 ≤ 4 * (D + 2) ^ 2 := by nlinarith
    have hp4 : 4 ≤ p ^ 2 := by nlinarith
    calc D * (2 * D + 2) + 3 ≤ 4 * (D + 2) ^ 2 := hD
      _ ≤ p ^ 2 * (D + 2) ^ 2 := Nat.mul_le_mul_right _ hp4
      _ = 1 * (p ^ 2 * (D + 2) ^ 2) := (one_mul _).symm
      _ ≤ ((k + 1) * (s + 1)) * (p ^ 2 * (D + 2) ^ 2) := Nat.mul_le_mul_right _ hks1
      _ = M := by ring
  have hinner : k * p * (s * (D + 1) + 2) + p * (p * D + 1) + D * (2 * D + 2) + 3 ≤ 3 * M := by
    omega
  have hks_le : k * s ≤ (k + 1) * (s + 1) := Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ s)
  set B := (k + 1) ^ 2 * p ^ 2 * (s + 1) ^ 2 * (D + 2) ^ 2
  have hjm_tot : jmN ≤ 3 * B := by
    calc jmN ≤ (k + 1) * (s + 1) * (3 * M) := hjm.trans (Nat.mul_le_mul hks_le hinner)
      _ = 3 * B := by simp only [M, B]; ring
  have hMle : M ≤ B := by
    calc M = 1 * M := (one_mul _).symm
      _ ≤ ((k + 1) * (s + 1)) * M := Nat.mul_le_mul_right _ hks1
      _ = B := by simp only [M, B]; ring
  have h4eq : 4 * (k + 1) ^ 2 * p ^ 2 * (s + 1) ^ 2 * (D + 2) ^ 2 = 4 * B := by
    simp only [B]; ring
  omega

/-- **Theorem 8 (repaired sharp version, `paper.md:173-178`)**: fix a prime `p` and `n, k ∈ ℕ`.
Let `F` be a field of characteristic `p`, `f ∈ F[x₁, …, xₙ]` a polynomial of sparsity `s` and
total degree `D` whose coefficients lie in the subfield `F_{p^k} = {c ∈ F | c^(p^k) = c}`, and
`β ∈ F \ F_{p^k}` (`β^(p^k) ≠ β`). Then:
1. `f(x) - β` has no Boolean solution.
2. There is an explicit constant-depth (`productDepth ≤ 2`, `depth ≤ 5`) `SPFormula` `IPS_{LIN}`
   refutation of `f - β` of total degree `≤ (k * (p - 1) + p + 1) * D + 1` (`O(k · p · D)`)
   and size `poly(s, p, k, D)`. -/
theorem theorem_8_constant_depth_ips_upper_bound {F : Type*} [Field F] {p k n : ℕ}
    (hp : p.Prime) [CharP F p] (f : MvPolynomial (Fin n) F)
    (hf : ∀ m : Fin n →₀ ℕ, (f.coeff m) ^ (p ^ k) = f.coeff m)
    {β : F} (hβ : β ^ (p ^ k) ≠ β) :
    HasNoBoolSolution ![f - MvPolynomial.C β] ∧
    ∃ Φ : SPFormula F (n + 1 + n),
      IsIPSLinRefutation ![f - MvPolynomial.C β] Φ.polynomial ∧
      Φ.productDepth ≤ 2 ∧
      Φ.depth ≤ 5 ∧
      Φ.polynomial.totalDegree ≤ (k * (p - 1) + p + 1) * f.totalDegree + 1 ∧
      Φ.nodeCount ≤ 4 * (k + 1) ^ 2 * p ^ 2 * (sparsity f + 1) ^ 2 * (f.totalDegree + 2) ^ 2 +
        4 := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  set s := sparsity f with hs_def
  set D := f.totalDegree with hD_def
  refine ⟨hasNoBoolSolution_frob hp f hf hβ, ?_⟩
  let c : F := β - β ^ (p ^ k)
  let N := n + 1 + n
  have hlistProd_poly := fun L : List (Fin N) => listProdF_polynomial (F := F) L
  have hlistProd_pd := fun L : List (Fin N) => listProdF_productDepth (F := F) L
  have hlistProd_depth := fun L : List (Fin N) => listProdF_depth (F := F) L
  have hlistProd_nodes := fun L : List (Fin N) => listProdF_nodeCount (F := F) L
  let L_poly := frobLPoly p f β
  let mPoly (m : Fin n →₀ ℕ) : MvPolynomial (Fin n) F := monomial m 1
  let varFactor := frobVarFactor (F := F) (n := n)
  let geomFactor := frobGeomFactor (F := F) (n := n) p
  let A_poly := frobAPoly p k f β
  let B_poly := frobBPoly p k f β
  have hcert : A_poly * (f - MvPolynomial.C β) + ∑ v : Fin n, B_poly v * boolAxiom v = 1 :=
    frob_cert_eq_one hp f hf hβ
  -- Formula for `rename (xVar n 1) (L_poly j)`: sum of `s` monomials + 1 constant (`productDepth ≤
  -- 1`, `depth ≤ 2`).
  let suppList : List (Fin n →₀ ℕ) := f.support.toList
  have hsupp_len : suppList.length = s := by simp [suppList, s, sparsity_eq_card_support]
  let L_formula (j : ℕ) : SPFormula F N :=
    SPFormula.add (m := suppList.length + 1)
      (Fin.lastCases (-(β ^ (p ^ j))) fun idx => (f.coeff suppList[idx]) ^ (p ^ j))
      (Fin.lastCases (SPFormula.const 1) fun idx =>
        listProdF ((monomialVarList suppList[idx]).map (xVar n 1)))
  have hL_poly : ∀ j, (L_formula j).polynomial = rename (xVar n 1) (L_poly j) := fun j => by
    rw [SPFormula.polynomial_add, Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, SPFormula.polynomial_const, map_one,
      mul_one, hlistProd_poly, List.map_map]
    have hsum : ∑ idx : Fin suppList.length,
        MvPolynomial.C ((f.coeff suppList[idx]) ^ (p ^ j)) *
          ((monomialVarList suppList[idx]).map (X ∘ xVar n 1)).prod =
        ∑ m ∈ f.support, MvPolynomial.C ((f.coeff m) ^ (p ^ j)) * rename (xVar n 1) (mPoly m) := by
      have h1 : ∀ idx : Fin suppList.length,
          ((monomialVarList suppList[idx]).map (X ∘ xVar n 1)).prod =
            rename (xVar n 1) (mPoly suppList[idx]) := fun idx => by
        simp only [mPoly]
        rw [← prod_map_X_monomialVarList suppList[idx], map_list_prod, List.map_map]
        congr 2; funext i; simp
      simp_rw [h1]
      rw [sum_fin_getElem suppList (fun m =>
        MvPolynomial.C ((f.coeff m) ^ (p ^ j)) * rename (xVar n 1) (mPoly m))]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum]
    simp only [L_poly, frobLPoly, mPoly, map_sub, map_sum, map_mul, rename_C, map_neg]
    ring
  have hL_pd : ∀ j, (L_formula j).productDepth ≤ 1 := fun j => by
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun idx _ => ?_
    cases idx using Fin.lastCases with
    | last => simp [SPFormula.productDepth_const]
    | cast i => simp only [Fin.lastCases_castSucc]; exact hlistProd_pd _
  have hL_depth : ∀ j, (L_formula j).depth ≤ 2 := fun j => by
    simp only [L_formula, SPFormula.add, Formula.depth_gate]
    refine Nat.succ_le_succ (Finset.sup_le fun idx _ => ?_)
    cases idx using Fin.lastCases with
    | last => simp [SPFormula.const, Formula.depth_gate]
    | cast i => simp only [Fin.lastCases_castSucc]; exact hlistProd_depth _
  have hL_nodes : ∀ j, (L_formula j).nodeCount ≤ s * (D + 1) + 2 := fun j => by
    simp only [L_formula, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_castSucc,
      Fin.lastCases_last, Fin.lastCases_castSucc, hlistProd_nodes,
      List.length_map, length_monomialVarList, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    have hsum : ∑ idx : Fin suppList.length, ((suppList[idx]).sum (fun _ e => e) + 1) ≤
        s * (D + 1) := by
      have h1 : ∑ idx : Fin suppList.length, ((suppList[idx]).sum (fun _ e => e) + 1) ≤
          suppList.length * (D + 1) := by
        calc ∑ idx : Fin suppList.length, ((suppList[idx]).sum (fun _ e => e) + 1)
            ≤ ∑ _idx : Fin suppList.length, (D + 1) := Finset.sum_le_sum fun idx _ => by
              have hmem : suppList[idx] ∈ f.support := Finset.mem_toList.1 (List.getElem_mem _)
              have hle : (suppList[idx]).sum (fun _ e => e) ≤ D :=
                Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hmem
              omega
          _ = suppList.length * (D + 1) := by simp
      exact h1.trans_eq (by rw [hsupp_len])
    omega
  -- Formula for `∏ i ∈ Ico a k, L_i ^ (p - 1)` combined with extra product-depth-1 factors!
  -- First build `geomFormula m` (`productDepth ≤ 1`, `depth ≤ 2`) and `varFormula m` (`productDepth
  -- ≤ 1`, `depth ≤ 2`).
  let geomFormula (m : Fin n →₀ ℕ) : SPFormula F N :=
    SPFormula.add (m := p - 1) (fun _ => 1) fun t =>
      listProdF ((List.replicate t.1 ((monomialVarList m).map (xVar n 1))).flatten)
  have hgeom_poly : ∀ m, (geomFormula m).polynomial = rename (xVar n 1) (geomFactor m) :=
    fun m => by
    rw [SPFormula.polynomial_add]
    simp only [map_one, one_mul, hlistProd_poly, geomFactor, frobGeomFactor, map_sum, map_pow]
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      ((List.replicate t ((monomialVarList m).map (xVar n 1))).flatten.map
        (X (R := F))).prod)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate,
      List.prod_replicate, List.map_map, ← prod_map_X_monomialVarList m, map_list_prod,
      List.map_map]
    have hrx : (X : Fin N → MvPolynomial (Fin N) F) ∘ xVar n 1 = rename (xVar n 1) ∘ X := by
      funext i; simp
    rw [hrx]
  have hgeom_pd : ∀ m, (geomFormula m).productDepth ≤ 1 := fun m => by
    rw [SPFormula.productDepth_add]
    exact Finset.sup_le fun _ _ => hlistProd_pd _
  have hgeom_depth : ∀ m, (geomFormula m).depth ≤ 2 := fun m => by
    simp only [geomFormula, SPFormula.add, Formula.depth_gate]
    exact Nat.succ_le_succ (Finset.sup_le fun _ _ => hlistProd_depth _)
  have hgeom_nodes : ∀ m ∈ f.support, (geomFormula m).nodeCount ≤ p * (p * D + 1) + 1 :=
    fun m hm => by
    simp only [geomFormula, SPFormula.add, Formula.nodeCount_gate, hlistProd_nodes]
    have hmlen : (monomialVarList m).length ≤ D := by
      rw [length_monomialVarList]
      exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hm
    calc ∑ t : Fin (p - 1),
          ((List.replicate t.1 ((monomialVarList m).map (xVar n 1))).flatten.length + 1) + 1
        ≤ ∑ _t : Fin (p - 1), (p * D + 1) + 1 := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun t _ => ?_) 1
          rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
            List.length_map]
          have : t.1 * (monomialVarList m).length ≤ p * D := Nat.mul_le_mul (by omega) hmlen
          omega
      _ ≤ p * (p * D + 1) + 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have : (p - 1) * (p * D + 1) ≤ p * (p * D + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          omega
  let varZSumFormula (m : Fin n →₀ ℕ) : SPFormula F N :=
    SPFormula.add (m := (monomialVarList m).length) (fun _ => 1) fun r =>
      listProdF ((((monomialVarList m).take r.1) ++ ((monomialVarList m).take r.1) ++
        ((monomialVarList m).drop (r.1 + 1))).map (xVar n 1) ++ [zVar n 1 ((monomialVarList m)[r])])
  have hvarZ_poly : ∀ m, (varZSumFormula m).polynomial =
      ∑ r : Fin (monomialVarList m).length,
        rename (xVar n 1) (varFactor m r) * X (zVar n 1 ((monomialVarList m)[r])) := fun m => by
    rw [SPFormula.polynomial_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_one, one_mul, hlistProd_poly, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.map_map,
      varFactor, frobVarFactor, map_mul, map_pow, map_list_prod]
    have hrx : (X : Fin N → MvPolynomial (Fin N) F) ∘ xVar n 1 = rename (xVar n 1) ∘ X := by
      funext i; simp
    rw [sq, hrx]
  have hvarZ_pd : ∀ m, (varZSumFormula m).productDepth ≤ 1 := fun m => by
    rw [SPFormula.productDepth_add]
    exact Finset.sup_le fun _ _ => hlistProd_pd _
  have hvarZ_depth : ∀ m, (varZSumFormula m).depth ≤ 2 := fun m => by
    simp only [varZSumFormula, SPFormula.add, Formula.depth_gate]
    exact Nat.succ_le_succ (Finset.sup_le fun _ _ => hlistProd_depth _)
  have hvarZ_nodes : ∀ m ∈ f.support, (varZSumFormula m).nodeCount ≤ D * (2 * D + 2) + 1 :=
    fun m hm => by
    simp only [varZSumFormula, SPFormula.add, Formula.nodeCount_gate, hlistProd_nodes]
    have hmlen : (monomialVarList m).length ≤ D := by
      rw [length_monomialVarList]
      exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hm
    calc ∑ r : Fin (monomialVarList m).length,
          (((((monomialVarList m).take r.1 ++ (monomialVarList m).take r.1) ++
              (monomialVarList m).drop (r.1 + 1)).map (xVar n 1) ++
            [zVar n 1 ((monomialVarList m)[r])]).length + 1) + 1
        ≤ ∑ _r : Fin (monomialVarList m).length, (2 * D + 2) + 1 := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun r _ => ?_) 1
          simp only [List.length_append, List.length_map, List.length_take, List.length_drop,
            List.length_singleton]
          omega
      _ ≤ D * (2 * D + 2) + 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hmlen) 1
  -- Build the `y`-term: `c⁻¹ * (∏_{j<k} L_j^(p-1) * y₀ - y₀)` (productDepth ≤ 2, depth ≤ 4).
  let yProdF : SPFormula F N :=
    SPFormula.mul (m := k * (p - 1) + 1)
      (Fin.lastCases (Formula.input (yVar n 1 0)) fun idx => L_formula (idx.1 / (p - 1)))
  have hyProd_poly : yProdF.polynomial =
      rename (xVar n 1) (∏ j ∈ range k, L_poly j ^ (p - 1)) * X (yVar n 1 0) := by
    rw [SPFormula.polynomial_mul, Fin.prod_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, SPFormula.polynomial_input, hL_poly]
    congr 1
    rw [map_prod]
    -- Reindex `Fin (k * (p - 1))` as `Fin k × Fin (p - 1)`.
    have hprod_idx : (∏ idx : Fin (k * (p - 1)), rename (xVar n 1) (L_poly (idx.1 / (p - 1)))) =
        ∏ j : Fin k, ∏ _t : Fin (p - 1), rename (xVar n 1) (L_poly j.1) := by
      rw [← Fintype.prod_prod_type']
      refine (Fintype.prod_equiv (finProdFinEquiv (m := k) (n := p - 1)) _ _ fun pair => ?_).symm
      rw [finProdFinEquiv_val_div pair]
    rw [hprod_idx, Fin.prod_univ_eq_prod_range (fun j =>
      ∏ _t : Fin (p - 1), rename (xVar n 1) (L_poly j))]
    refine Finset.prod_congr rfl fun j _ => by simp [map_pow]
  -- Build each `(j, m)` product term (`productDepth ≤ 2`, `depth ≤ 3`).
  let jmProdF (j : Fin k) (idx : Fin suppList.length) : SPFormula F N :=
    SPFormula.mul (m := (k - (j.1 + 1)) * (p - 1) + 2)
      (Fin.lastCases (varZSumFormula suppList[idx])
        (Fin.lastCases (geomFormula suppList[idx]) fun t =>
          L_formula (j.1 + 1 + t.1 / (p - 1))))
  have hjmProd_poly : ∀ (j : Fin k) (idx : Fin suppList.length),
      (jmProdF j idx).polynomial =
        rename (xVar n 1) (∏ i ∈ Ico (j.1 + 1) k, L_poly i ^ (p - 1)) *
          rename (xVar n 1) (geomFactor suppList[idx]) *
          ∑ r : Fin (monomialVarList suppList[idx]).length,
            rename (xVar n 1) (varFactor suppList[idx] r) *
              X (zVar n 1 ((monomialVarList suppList[idx])[r])) := fun j idx => by
    rw [SPFormula.polynomial_mul, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hgeom_poly, hvarZ_poly, hL_poly]
    congr 2
    rw [map_prod]
    have hprod_idx : (∏ t : Fin ((k - (j.1 + 1)) * (p - 1)),
        rename (xVar n 1) (L_poly (j.1 + 1 + t.1 / (p - 1)))) =
        ∏ a : Fin (k - (j.1 + 1)), ∏ _b : Fin (p - 1),
          rename (xVar n 1) (L_poly (j.1 + 1 + a.1)) := by
      rw [← Fintype.prod_prod_type']
      refine (Fintype.prod_equiv (finProdFinEquiv (m := k - (j.1 + 1)) (n := p - 1)) _ _
        fun pair => ?_).symm
      rw [finProdFinEquiv_val_div pair]
    rw [hprod_idx, Fin.prod_univ_eq_prod_range (fun a =>
      ∏ _b : Fin (p - 1), rename (xVar n 1) (L_poly (j.1 + 1 + a)))]
    have hIco : ∏ i ∈ Ico (j.1 + 1) k, rename (xVar n 1) (L_poly i ^ (p - 1)) =
        ∏ a ∈ range (k - (j.1 + 1)), rename (xVar n 1) (L_poly (j.1 + 1 + a) ^ (p - 1)) := by
      refine (Finset.prod_bij (fun a _ => j.1 + 1 + a) ?_ ?_ ?_ ?_).symm
      · intro a ha; rw [Finset.mem_range] at ha; rw [Finset.mem_Ico]; omega
      · intro a₁ _ a₂ _ h; omega
      · intro i hi; rw [Finset.mem_Ico] at hi
        exact ⟨i - (j.1 + 1), Finset.mem_range.2 (by omega), by omega⟩
      · intro _ _; rfl
    rw [hIco]
    refine Finset.prod_congr rfl fun a _ => by simp [map_pow]
  -- Combine into the single top-level sum formula `Φ`!
  let Φ : SPFormula F N :=
    SPFormula.add (m := k * suppList.length + 2)
      (Fin.lastCases (-c⁻¹)
        (Fin.lastCases c⁻¹ (fun pairIdx =>
          let pair := finProdFinEquiv.symm pairIdx;
          (-c⁻¹) * (f.coeff suppList[pair.2]) ^ (p ^ (pair.1.1 + 1)))))
      (Fin.lastCases (Formula.input (yVar n 1 0))
        (Fin.lastCases yProdF (fun pairIdx =>
          let pair := finProdFinEquiv.symm pairIdx;
          jmProdF pair.1 pair.2)))
  -- Verify `Φ.polynomial = rename xVar A_poly * X yVar + ∑ v, rename xVar (B_poly v) * X (zVar v)`.
  have hΦ_poly : Φ.polynomial =
      rename (xVar n 1) A_poly * X (yVar n 1 0) +
      ∑ v : Fin n, rename (xVar n 1) (B_poly v) * X (zVar n 1 v) := by
    rw [SPFormula.polynomial_add, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, SPFormula.polynomial_input, hyProd_poly]
    have hA_eq : MvPolynomial.C c⁻¹ *
        (rename (xVar n 1) (∏ j ∈ range k, L_poly j ^ (p - 1)) * X (yVar n 1 0)) +
        MvPolynomial.C (-c⁻¹) * X (yVar n 1 0) =
        rename (xVar n 1) A_poly * X (yVar n 1 0) := by
      simp only [A_poly, frobAPoly, c, L_poly, map_mul, map_sub, rename_C, map_one, map_neg]
      ring
    have hB_eq : (∑ pairIdx : Fin (k * suppList.length),
        MvPolynomial.C (-c⁻¹ * (f.coeff suppList[(finProdFinEquiv.symm pairIdx).2]) ^
          (p ^ ((finProdFinEquiv.symm pairIdx).1.1 + 1))) *
        (jmProdF (finProdFinEquiv.symm pairIdx).1 (finProdFinEquiv.symm pairIdx).2).polynomial) =
        ∑ v : Fin n, rename (xVar n 1) (B_poly v) * X (zVar n 1 v) := by
      rw [sum_finProd_symm (fun (j : Fin k) (idx : Fin suppList.length) =>
        MvPolynomial.C (-c⁻¹ * (f.coeff suppList[idx]) ^ (p ^ (j.1 + 1))) *
          (jmProdF j idx).polynomial)]
      have hstep : ∀ (j : Fin k) (idx : Fin suppList.length),
          MvPolynomial.C (-c⁻¹ * (f.coeff suppList[idx]) ^ (p ^ (j.1 + 1))) *
            (jmProdF j idx).polynomial =
          (-(MvPolynomial.C c⁻¹) * MvPolynomial.C ((f.coeff suppList[idx]) ^ (p ^ (j.1 + 1)))) *
            (rename (xVar n 1) (∏ i ∈ Ico (j.1 + 1) k, L_poly i ^ (p - 1)) *
              rename (xVar n 1) (geomFactor suppList[idx]) *
              ∑ r : Fin (monomialVarList suppList[idx]).length,
                rename (xVar n 1) (varFactor suppList[idx] r) *
                  X (zVar n 1 ((monomialVarList suppList[idx])[r]))) := fun j idx => by
        rw [hjmProd_poly j idx, map_mul, map_neg]
      rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun idx _ => hstep j idx]
      exact sum_rename_B_eq c f.support
        (fun j => ∏ i ∈ Ico (j + 1) k, L_poly i ^ (p - 1))
        (fun j m => (f.coeff m) ^ (p ^ (j + 1)))
        geomFactor varFactor
    rw [hB_eq, add_assoc, hA_eq, add_comm]
  -- Prove `IsIPSLinRefutation`, `productDepth ≤ 2`, `depth ≤ 5`, degree bound, and node count!
  have hIPS : IsIPSLinRefutation ![f - MvPolynomial.C β] Φ.polynomial := by
    rw [hΦ_poly]
    have hcert' : (∑ j : Fin 1, (![A_poly] j) * (![f - MvPolynomial.C β] j)) +
        ∑ v : Fin n, B_poly v * boolAxiom v = 1 := by
      simpa using hcert
    simpa using isIPSLinRefutation_of_sum_eq_one ![A_poly] B_poly hcert'
  have hpd_y : yProdF.productDepth ≤ 2 := by
    rw [SPFormula.productDepth_mul]
    refine Nat.succ_le_succ (Finset.sup_le fun idx _ => ?_)
    cases idx using Fin.lastCases with
    | last => simp [SPFormula.productDepth_input]
    | cast i => simp only [Fin.lastCases_castSucc]; exact hL_pd _
  have hpd_jm : ∀ j idx, (jmProdF j idx).productDepth ≤ 2 := fun j idx => by
    rw [SPFormula.productDepth_mul]
    refine Nat.succ_le_succ (Finset.sup_le fun t _ => ?_)
    cases t using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact hvarZ_pd _
    | cast t' =>
      simp only [Fin.lastCases_castSucc]
      cases t' using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]; exact hgeom_pd _
      | cast i => simp only [Fin.lastCases_castSucc]; exact hL_pd _
  have hpd : Φ.productDepth ≤ 2 := by
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun idx _ => ?_
    cases idx using Fin.lastCases with
    | last => simp [SPFormula.productDepth_input]
    | cast idx' =>
      simp only [Fin.lastCases_castSucc]
      cases idx' using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]; exact hpd_y
      | cast pIdx => simp only [Fin.lastCases_castSucc]; exact hpd_jm _ _
  have hdepth_y : yProdF.depth ≤ 3 := by
    simp only [yProdF, SPFormula.mul, Formula.depth_gate]
    refine Nat.succ_le_succ (Finset.sup_le fun idx _ => ?_)
    cases idx using Fin.lastCases with
    | last => simp [Formula.depth_input]
    | cast i => simp only [Fin.lastCases_castSucc]; exact hL_depth _
  have hdepth_jm : ∀ j idx, (jmProdF j idx).depth ≤ 3 := fun j idx => by
    simp only [jmProdF, SPFormula.mul, Formula.depth_gate]
    refine Nat.succ_le_succ (Finset.sup_le fun t _ => ?_)
    cases t using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact hvarZ_depth _
    | cast t' =>
      simp only [Fin.lastCases_castSucc]
      cases t' using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]; exact hgeom_depth _
      | cast i => simp only [Fin.lastCases_castSucc]; exact hL_depth _
  have hdepth : Φ.depth ≤ 5 := by
    simp only [Φ, SPFormula.add, Formula.depth_gate]
    refine (Nat.succ_le_succ (Finset.sup_le (a := 3) fun idx _ => ?_)).trans (by norm_num)
    cases idx using Fin.lastCases with
    | last => simp [Formula.depth_input]
    | cast idx' =>
      simp only [Fin.lastCases_castSucc]
      cases idx' using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]; exact hdepth_y
      | cast pIdx => simp only [Fin.lastCases_castSucc]; exact hdepth_jm _ _
  -- Total degree bound: `≤ (k * (p - 1) + p + 1) * D + 1`.
  have hdeg : Φ.polynomial.totalDegree ≤ (k * (p - 1) + p + 1) * D + 1 := by
    rw [hΦ_poly]
    exact frob_ips_totalDegree_le hp2 f β
  -- Node count bound: `poly(s, p, k, D)`.
  have hnodes_y : yProdF.nodeCount ≤ k * p * (s * (D + 1) + 2) + 2 := by
    simp only [yProdF, SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_castSucc,
      Fin.lastCases_last, Fin.lastCases_castSucc, Formula.nodeCount_input]
    have hsum : ∑ idx : Fin (k * (p - 1)), (L_formula (idx.1 / (p - 1))).nodeCount ≤
        k * p * (s * (D + 1) + 2) := by
      calc ∑ idx : Fin (k * (p - 1)), (L_formula (idx.1 / (p - 1))).nodeCount
          ≤ ∑ _idx : Fin (k * (p - 1)), (s * (D + 1) + 2) :=
            Finset.sum_le_sum fun idx _ => hL_nodes _
        _ = k * (p - 1) * (s * (D + 1) + 2) := by simp
        _ ≤ k * p * (s * (D + 1) + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k (Nat.sub_le _ _))
    omega
  have hnodes_jm : ∀ j idx, (jmProdF j idx).nodeCount ≤
      k * p * (s * (D + 1) + 2) + p * (p * D + 1) + D * (2 * D + 2) + 3 := fun j idx => by
    have hmem : suppList[idx] ∈ f.support := Finset.mem_toList.1 (List.getElem_mem _)
    simp only [jmProdF, SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_castSucc,
      Fin.lastCases_last, Fin.lastCases_castSucc]
    have hsumL : ∑ t : Fin ((k - (j.1 + 1)) * (p - 1)),
        (L_formula (j.1 + 1 + t.1 / (p - 1))).nodeCount ≤ k * p * (s * (D + 1) + 2) := by
      calc ∑ t : Fin ((k - (j.1 + 1)) * (p - 1)),
            (L_formula (j.1 + 1 + t.1 / (p - 1))).nodeCount
          ≤ ∑ _t : Fin ((k - (j.1 + 1)) * (p - 1)), (s * (D + 1) + 2) :=
            Finset.sum_le_sum fun _ _ => hL_nodes _
        _ = (k - (j.1 + 1)) * (p - 1) * (s * (D + 1) + 2) := by simp
        _ ≤ k * p * (s * (D + 1) + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
    have hg := hgeom_nodes _ hmem
    have hv := hvarZ_nodes _ hmem
    omega
  have hnodes : Φ.nodeCount ≤
      4 * (k + 1) ^ 2 * p ^ 2 * (s + 1) ^ 2 * (D + 2) ^ 2 + 4 := by
    simp only [Φ, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_castSucc,
      Fin.lastCases_last, Fin.lastCases_castSucc, Formula.nodeCount_input]
    have hsum_jm : ∑ pIdx : Fin (k * suppList.length),
        (jmProdF (finProdFinEquiv.symm pIdx).1 (finProdFinEquiv.symm pIdx).2).nodeCount ≤
        k * s * (k * p * (s * (D + 1) + 2) + p * (p * D + 1) + D * (2 * D + 2) + 3) := by
      calc _ ≤ ∑ _pIdx : Fin (k * suppList.length),
            (k * p * (s * (D + 1) + 2) + p * (p * D + 1) + D * (2 * D + 2) + 3) :=
            Finset.sum_le_sum fun pIdx _ => hnodes_jm _ _
        _ = k * s * (k * p * (s * (D + 1) + 2) + p * (p * D + 1) + D * (2 * D + 2) + 3) := by
            simp [hsupp_len]
    exact frob_nodeCount_arith hp2 hnodes_y hsum_jm
  exact ⟨Φ, hIPS, hpd, hdepth, hdeg, hnodes⟩

end Papers.lipics_icalp_2025_22
