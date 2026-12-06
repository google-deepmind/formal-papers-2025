module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.QPTAdvice
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event

/-!
# Quantum Block Swaps, Repeated List Sampling, and Tail Bounds

This module extends `Papers.arxiv_2506_19542.QPTAdvice` with three-CNOT wire/block swaps,
repeated classical-output QPT list sampling, polynomial evaluation certificates, an additive
Bernoulli tail bound, and randomized interval sampling error bounds:

## Main definitions

* `permDevice`, `swapWire`, `swapBlock`, `blockSwapEquiv`: three-CNOT wire swaps and disjoint
  register-block swaps on `DeviceState`.
* `ClassicalQPT.repeatList`: run a `ClassicalQPT` algorithm `k |x|` times with full qubit resets,
  returning the encoded list of outputs.

## Main results

* `runWith_swapWire`, `runWith_swapBlock`: exact wire-permutation semantics.
* `ClassicalQPT.eval_repeatList`: exact `PMF.iid` output-list law.
* `computableInPolyTime_poly_eval`: every `Polynomial ℕ` evaluates in unary polynomial time.
* `bernoulli_iid_two_sided_tail`: two-sided additive exponential tail bound for i.i.d. Bernoulli
  counts.
* `sampleUniformInterval_bind_error_le`: statistical error bound for composing
  `ProbComp.sampleUniformInterval` with any randomized Boolean kernel.
* `exists_classicalQPT_ofOraclePPTOn`, `exists_quantumInputQPT_ofOraclePPTOn`,
  `exists_quantumOutputQPT_ofOraclePPTOn`: lift any typed `IsOraclePPTOn` quantum controller into
  `ClassicalQPT`, `QuantumInputQPT`, or `QuantumOutputQPT`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-! ### Three-CNOT Wire Swaps and Disjoint Register-Block Swaps -/

/-- Permute the qubit wires of a `DeviceState` by an equivalence `e : Fin m ≃ Fin m`: entry
`(p, q)` of the permuted density matrix is `s.density (p.1 ∘ e, p.2) (q.1 ∘ e, q.2)`. -/
noncomputable def permDevice {m : ℕ} (e : Fin m ≃ Fin m) (s : DeviceState m Unit Unit) :
    DeviceState m Unit Unit :=
  let eqv : ((Fin m → Bool) × Unit) ≃ ((Fin m → Bool) × Unit) :=
    { toFun := fun p => (p.1 ∘ e.symm, p.2)
      invFun := fun p => (p.1 ∘ e, p.2)
      left_inv := fun ⟨f, u⟩ => Prod.ext (funext fun i => by simp) rfl
      right_inv := fun ⟨f, u⟩ => Prod.ext (funext fun i => by simp) rfl }
  { density := Matrix.reindex eqv eqv s.density
    isDensityMatrix := by
      refine ⟨?_, ?_⟩
      · simpa only [Matrix.reindex_apply] using s.isDensityMatrix.posSemidef.submatrix _
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact (Equiv.sum_comp eqv.symm (fun i => s.density i i)).trans
          s.isDensityMatrix.trace_eq_one
    serviceState := () }

/-- Entry formula for `permDevice`. -/
@[simp] theorem permDevice_density {m : ℕ} (e : Fin m ≃ Fin m) (s : DeviceState m Unit Unit)
    (p q : (Fin m → Bool) × Unit) :
    (permDevice e s).density p q = s.density (p.1 ∘ e, p.2) (q.1 ∘ e, q.2) := by
  rfl

/-- Composition law for `permDevice`: permuting by `e₁` then `e₂` equals permuting by
`e₁.trans e₂`. -/
theorem permDevice_permDevice {m : ℕ} (e₁ e₂ : Fin m ≃ Fin m) (s : DeviceState m Unit Unit) :
    permDevice e₂ (permDevice e₁ s) = permDevice (e₁.trans e₂) s := by
  apply DeviceState.ext
  · ext p q
    simp only [permDevice_density]
    rfl
  · exact Subsingleton.elim _ _

/-- Applying `permDevice (Equiv.refl _)` is the identity. -/
@[simp] theorem permDevice_refl {m : ℕ} (s : DeviceState m Unit Unit) :
    permDevice (Equiv.refl (Fin m)) s = s := by
  apply DeviceState.ext
  · ext p q; simp only [permDevice_density]; rfl
  · exact Subsingleton.elim _ _

/-- Applying a CNOT gate `(false, false, t, [c])` (`c ≠ t`) updates wire `t` by XORing wire `c`. -/
private theorem density_instruction_cnot {m : ℕ} {c t : Fin m} (hct : c ≠ t)
    (s : DeviceState m Unit Unit) (p q : (Fin m → Bool) × Unit) :
    (s.instruction emptyOracle (.gate (false, false, t.val, [c.val]))).density p q =
      s.density (Function.update p.1 t (p.1 t ^^ p.1 c), p.2)
        (Function.update q.1 t (q.1 t ^^ q.1 c), q.2) := by
  have hwf : GateCode.WellFormed m (false, t.val, [c.val]) := by
    refine ⟨by simp, ?_, ?_⟩
    · simp [Fin.val_ne_of_ne hct.symm]
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact t.isLt
      · exact c.isLt
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp
    ((GateCode.isSome_toPlacedGate?_iff (m := m)).mpr hwf)
  have hgate : (OracleGateCode.gate (false, false, t.val, [c.val])).toPlacedGate? m emptyOracle =
      some g := by
    simpa [OracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?] using hg
  have hket (x : Fin m → Bool) :
      g.eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
    have h := GateCode.eval_toPlacedGate_ket hg t.isLt x
    simpa [List.getD_eq_getElem?_getD, c.isLt] using h
  have hmat (y x : Fin m → Bool) :
      (g.matrix : Matrix _ _ ℂ) y x =
        if y = Function.update x t (x t ^^ x c) then 1 else 0 := by
    rw [← PlacedGate.eval_ket_apply, hket, ket_apply]
  have hinv (x : Fin m → Bool) :
      Function.update (Function.update x t (x t ^^ x c)) t
        ((Function.update x t (x t ^^ x c) t) ^^ (Function.update x t (x t ^^ x c) c)) = x := by
    funext i
    by_cases hi : i = t
    · subst hi
      simp [Function.update, hct]
    · simp [Function.update, hi]
  have hmat_symm (y x : Fin m → Bool) :
      (g.matrix : Matrix _ _ ℂ) y x =
        if x = Function.update y t (y t ^^ y c) then 1 else 0 := by
    rw [hmat]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [h, hinv]
    · rw [h, hinv]
  rw [DeviceState.instruction_apply, hgate, DeviceState.evolve_density, densityConj_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, hmat_symm]
  let p' : (Fin m → Bool) × Unit := (Function.update p.1 t (p.1 t ^^ p.1 c), p.2)
  let q' : (Fin m → Bool) × Unit := (Function.update q.1 t (q.1 t ^^ q.1 c), q.2)
  rw [Finset.sum_eq_single q']
  · rw [Finset.sum_eq_single p']
    · simp [p', q']
    · intro a _ ha
      have hne : a.1 ≠ Function.update p.1 t (p.1 t ^^ p.1 c) := fun h =>
        ha (Prod.ext h (Subsingleton.elim _ _))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ p') h
  · intro b _ hb
    have hne : b.1 ≠ Function.update q.1 t (q.1 t ^^ q.1 c) := fun h =>
      hb (Prod.ext h (Subsingleton.elim _ _))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ q') h

/-- Swap wires `a` and `b` via three CNOT gates (no-op if `a = b`). -/
def swapWire (a b : ℕ) : WordOracleComp DeviceOp Unit :=
  if a = b then
    pure ()
  else do
    DeviceProgram.gate (false, false, a, [b])
    DeviceProgram.gate (false, false, b, [a])
    DeviceProgram.gate (false, false, a, [b])

/-- Executing `swapWire a b` deterministically permutes wires `a` and `b` via `Equiv.swap a b`. -/
theorem runWith_swapWire {m : ℕ} (a b : Fin m) (s : DeviceState m Unit Unit) :
    ProbOracleComp.runWith (qHandler m) (swapWire a.val b.val) s =
      PMF.pure ((), permDevice (Equiv.swap a b) s) := by
  by_cases hab : a = b
  · subst hab
    simp [swapWire, ProbOracleComp.runWith_pure]
  · have hval : a.val ≠ b.val := Fin.val_ne_of_ne hab
    simp only [swapWire, hval, ↓reduceIte, ProbOracleComp.runWith_bind, qHandler_eq,
      DeviceProgram.runWith_gate, PMF.pure_bind]
    congr 1
    refine Prod.ext rfl (DeviceState.ext ?_ (Subsingleton.elim _ _))
    ext p q
    rw [density_instruction_cnot (Ne.symm hab), density_instruction_cnot hab,
      density_instruction_cnot (Ne.symm hab), permDevice_density]
    have h3 (x : Fin m → Bool) :
        Function.update
          (Function.update
            (Function.update x a (x a ^^ x b)) b
            (Function.update x a (x a ^^ x b) b ^^ Function.update x a (x a ^^ x b) a)) a
          (Function.update
            (Function.update x a (x a ^^ x b)) b
            (Function.update x a (x a ^^ x b) b ^^ Function.update x a (x a ^^ x b) a) a ^^
           Function.update
            (Function.update x a (x a ^^ x b)) b
            (Function.update x a (x a ^^ x b) b ^^ Function.update x a (x a ^^ x b) a) b) =
        x ∘ Equiv.swap a b := by
      funext i
      by_cases hia : i = a
      · subst hia
        simp [Function.update, hab, Ne.symm hab]
      · by_cases hib : i = b
        · subst hib
          simp [Function.update, Ne.symm hab]
          cases x i <;> cases x a <;> rfl
        · simp [Function.update, hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]
    rw [h3 p.1, h3 q.1]

/-- `swapWire` is strict oracle PPT in unary `(a, b)`. -/
theorem isOraclePPTOn_swapWire {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    IsOraclePPTOn (Operation := DeviceOp) enc encUnit (fun x => swapWire (a x) (b x)) := by
  have hgate (t c : α → ℕ) (ht : ComputableInPolyTime t enc encUnary)
      (hc : ComputableInPolyTime c enc encUnary) :
      IsOraclePPTOn (Operation := DeviceOp) enc encUnit
        (fun x => DeviceProgram.gate (false, false, t x, [c x])) := by
    have hcode : ComputableInPolyTime (fun x => ((false, false, t x, [c x]) : PhaseGateCode)) enc
        encPhaseGateCode := by
      have hsing : ComputableInPolyTime (fun n : ℕ => [n]) encUnary (encList encUnary) :=
        (ComputableInPolyTime.cons encUnary).comp
          ((ComputableInPolyTime.id' (encIn := encUnary)).prod (.const []))
      exact ((ComputableInPolyTime.const false).prod
        ((ComputableInPolyTime.const false).prod (ht.prod (hsing.comp hc))))
    exact (IsOraclePPTOn.query_take (Operation := DeviceOp) (Sum.inl DeviceOperation.gate)
      (ComputableInPolyTime.encoding_comp hcode) (.const 0)).map (.const ())
  have hseq : IsOraclePPTOn (Operation := DeviceOp) enc encUnit
      (fun x => do
        DeviceProgram.gate (false, false, a x, [b x])
        DeviceProgram.gate (false, false, b x, [a x])
        DeviceProgram.gate (false, false, a x, [b x])) :=
    (hgate a b ha hb).bind_with
      (((hgate b a hb ha).preprocess (ComputableInPolyTime.fst enc encUnit)).bind_with
        ((hgate a b ha hb).preprocess
          ((ComputableInPolyTime.fst enc encUnit).comp
            (ComputableInPolyTime.fst (encPair enc encUnit) encUnit))))
  have heq : ComputableInPolyTime (fun x => decide (a x = b x)) enc encBool :=
    ComputableInPolyTime.beq ha hb
  exact (IsOraclePPTOn.cond heq (ComputableInPolyTime.const ()).isOraclePPTOn hseq).congr fun x =>
    by
      dsimp only [swapWire]
      by_cases h : a x = b x <;> simp [h]

/-- Swap contiguous blocks `[a, a + q)` and `[b, b + q)` wire by wire. -/
def swapBlock (a b q : ℕ) : WordOracleComp DeviceOp Unit :=
  (fun _ => ()) <$>
    OracleComp.iterate q (fun k => (fun _ => k + 1) <$> swapWire (a + k) (b + k)) 0

/-- `swapBlock` is strict oracle PPT in unary `(a, b, q)`. -/
theorem isOraclePPTOn_swapBlock {α : Type} {enc : α ↪ List Bool} {a b q : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    IsOraclePPTOn (Operation := DeviceOp) enc encUnit (fun x => swapBlock (a x) (b x) (q x)) := by
  have hx := ComputableInPolyTime.fst enc encUnary
  have hk := ComputableInPolyTime.snd enc encUnary
  have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair enc encUnary) encUnary
      (fun p : α × ℕ => (fun _ => p.2 + 1) <$> swapWire (a p.1 + p.2) (b p.1 + p.2)) :=
    (isOraclePPTOn_swapWire ((ha.comp hx).unary_add' hk) ((hb.comp hx).unary_add' hk)).map_with
      ((hk.comp (ComputableInPolyTime.fst (encPair enc encUnary) encUnit)).unary_add' (.const 1))
  have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
    (Operation := DeviceOp) (input := enc) (stateEncoding := encUnary)
    (count := q) (initial := fun _ => 0)
    (step := fun x k => (fun _ => k + 1) <$> swapWire (a x + k) (b x + k))
    hq (.const 0) hstep (growth := fun _ => 1) (PolyBounded.const 1)
    (fun x st next hnext => by
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simp [encUnary_apply])
  exact hiter.map (.const ())

/-- Equivalence on `Fin m` swapping the disjoint blocks `[a, a + q)` and `[b, b + q)`. -/
def blockSwapEquiv {m : ℕ} (a b q : ℕ) (ha : a + q ≤ m) (hb : b + q ≤ m)
    (hdisj : a + q ≤ b ∨ b + q ≤ a) : Fin m ≃ Fin m where
  toFun i :=
    if h1 : a ≤ i.val ∧ i.val < a + q then ⟨b + (i.val - a), by omega⟩
    else if h2 : b ≤ i.val ∧ i.val < b + q then ⟨a + (i.val - b), by omega⟩
    else i
  invFun i :=
    if h1 : a ≤ i.val ∧ i.val < a + q then ⟨b + (i.val - a), by omega⟩
    else if h2 : b ≤ i.val ∧ i.val < b + q then ⟨a + (i.val - b), by omega⟩
    else i
  left_inv i := by
    dsimp only
    by_cases h1 : a ≤ i.val ∧ i.val < a + q
    · rw [dite_eq_left h1]
      have hn1 : ¬ (a ≤ b + (i.val - a) ∧ b + (i.val - a) < a + q) := by omega
      have h2 : b ≤ b + (i.val - a) ∧ b + (i.val - a) < b + q := by omega
      rw [dite_eq_right hn1, dite_eq_left h2]
      exact Fin.ext (by dsimp; omega)
    · rw [dite_eq_right h1]
      by_cases h2 : b ≤ i.val ∧ i.val < b + q
      · rw [dite_eq_left h2]
        have h1' : a ≤ a + (i.val - b) ∧ a + (i.val - b) < a + q := by omega
        rw [dite_eq_left h1']
        exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
  right_inv i := by
    dsimp only
    by_cases h1 : a ≤ i.val ∧ i.val < a + q
    · rw [dite_eq_left h1]
      have hn1 : ¬ (a ≤ b + (i.val - a) ∧ b + (i.val - a) < a + q) := by omega
      have h2 : b ≤ b + (i.val - a) ∧ b + (i.val - a) < b + q := by omega
      rw [dite_eq_right hn1, dite_eq_left h2]
      exact Fin.ext (by dsimp; omega)
    · rw [dite_eq_right h1]
      by_cases h2 : b ≤ i.val ∧ i.val < b + q
      · rw [dite_eq_left h2]
        have h1' : a ≤ a + (i.val - b) ∧ a + (i.val - b) < a + q := by omega
        rw [dite_eq_left h1']
        exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]

/-- Pointwise evaluation formula for `blockSwapEquiv`. -/
theorem blockSwapEquiv_apply {m : ℕ} (a b q : ℕ) (ha : a + q ≤ m) (hb : b + q ≤ m)
    (hdisj : a + q ≤ b ∨ b + q ≤ a) (i : Fin m) :
    blockSwapEquiv a b q ha hb hdisj i =
      if h1 : a ≤ i.val ∧ i.val < a + q then ⟨b + (i.val - a), by omega⟩
      else if h2 : b ≤ i.val ∧ i.val < b + q then ⟨a + (i.val - b), by omega⟩
      else i := by rfl

/-- Running `swapBlock a b q` on disjoint blocks `[a, a + q)` and `[b, b + q)` deterministically
applies `permDevice (blockSwapEquiv a b q ha hb hdisj)`. -/
theorem runWith_swapBlock {m : ℕ} (a b q : ℕ) (ha : a + q ≤ m) (hb : b + q ≤ m)
    (hdisj : a + q ≤ b ∨ b + q ≤ a) (s : DeviceState m Unit Unit) :
    ProbOracleComp.runWith (qHandler m) (swapBlock a b q) s =
      PMF.pure ((), permDevice (blockSwapEquiv a b q ha hb hdisj) s) := by
  have hiter : ∀ k (hk : k ≤ q),
      ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate k (fun j => (fun _ => j + 1) <$> swapWire (a + j) (b + j)) 0) s =
      PMF.pure (k, permDevice
        (blockSwapEquiv a b k (by omega) (by omega) (by omega)) s) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
      congr 1; refine Prod.ext rfl (DeviceState.ext ?_ (Subsingleton.elim _ _))
      ext p r
      simp only [permDevice_density]
      have hid : blockSwapEquiv a b 0 (by omega) (by omega) (by omega) = Equiv.refl (Fin m) := by
        ext i
        simp only [blockSwapEquiv, Equiv.coe_fn_mk, Equiv.refl_apply, add_zero]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rw [hid]; rfl
    | succ k ih =>
      intro hk
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.pure_bind,
        ProbOracleComp.runWith_map,
        runWith_swapWire ⟨a + k, by omega⟩ ⟨b + k, by omega⟩, pmf_map_pure,
        permDevice_permDevice]
      have heq : (blockSwapEquiv a b k (by omega) (by omega) (by omega)).trans
          (Equiv.swap (⟨a + k, by omega⟩ : Fin m) ⟨b + k, by omega⟩) =
          blockSwapEquiv a b (k + 1) (by omega) (by omega) (by omega) := by
        ext i
        simp only [Equiv.trans_apply, blockSwapEquiv, Equiv.coe_fn_mk]
        by_cases hia : i = ⟨a + k, by omega⟩
        · subst hia
          have h1 : ¬ (a ≤ a + k ∧ a + k < a + k) := by omega
          have h2 : ¬ (b ≤ a + k ∧ a + k < b + k) := by omega
          have h3 : a ≤ a + k ∧ a + k < a + (k + 1) := by omega
          rw [dite_eq_right h1, dite_eq_right h2, Equiv.swap_apply_left, dite_eq_left h3]
          dsimp only; omega
        · by_cases hib : i = ⟨b + k, by omega⟩
          · subst hib
            have h1 : ¬ (a ≤ b + k ∧ b + k < a + k) := by omega
            have h2 : ¬ (b ≤ b + k ∧ b + k < b + k) := by omega
            have h3 : ¬ (a ≤ b + k ∧ b + k < a + (k + 1)) := by omega
            have h4 : b ≤ b + k ∧ b + k < b + (k + 1) := by omega
            rw [dite_eq_right h1, dite_eq_right h2, Equiv.swap_apply_right, dite_eq_right h3,
              dite_eq_left h4]
            dsimp only; omega
          · have hna : i.val ≠ a + k := fun h => hia (Fin.ext h)
            have hnb : i.val ≠ b + k := fun h => hib (Fin.ext h)
            by_cases h1 : a ≤ i.val ∧ i.val < a + k
            · have h1' : a ≤ i.val ∧ i.val < a + (k + 1) := by omega
              have hne1 : (⟨b + (i.val - a), by omega⟩ : Fin m) ≠ ⟨a + k, by omega⟩ :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : (⟨b + (i.val - a), by omega⟩ : Fin m) ≠ ⟨b + k, by omega⟩ :=
                fun h => by have := congrArg Fin.val h; dsimp at this; omega
              rw [dite_eq_left h1, dite_eq_left h1', Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            · have h1' : ¬ (a ≤ i.val ∧ i.val < a + (k + 1)) := by omega
              rw [dite_eq_right h1, dite_eq_right h1']
              by_cases h2 : b ≤ i.val ∧ i.val < b + k
              · have h2' : b ≤ i.val ∧ i.val < b + (k + 1) := by omega
                have hne1 : (⟨a + (i.val - b), by omega⟩ : Fin m) ≠ ⟨a + k, by omega⟩ :=
                  fun h => by have := congrArg Fin.val h; dsimp at this; omega
                have hne2 : (⟨a + (i.val - b), by omega⟩ : Fin m) ≠ ⟨b + k, by omega⟩ :=
                  fun h => by have := congrArg Fin.val h; dsimp at this; omega
                rw [dite_eq_left h2, dite_eq_left h2', Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              · have h2' : ¬ (b ≤ i.val ∧ i.val < b + (k + 1)) := by omega
                rw [dite_eq_right h2, dite_eq_right h2', Equiv.swap_apply_of_ne_of_ne hia hib]
      rw [heq]
      rfl
  rw [swapBlock, ProbOracleComp.runWith_map, hiter q le_rfl, pmf_map_pure]
  rfl

/-! ### Repeated Classical-Output QPT List Sampling -/

/-- Run a `ClassicalQPT` algorithm `Q` independently `k |x|` times (with full qubit resets between
runs) and return the encoded list `encList encBits` of outputs. -/
noncomputable def ClassicalQPT.repeatList (Q : ClassicalQPT) (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) : ClassicalQPT where
  width := Q.width
  program x :=
    encList encBits <$>
      OracleComp.iterate (k x.length)
        (fun acc =>
          Q.program x >>= fun y =>
            (fun _ => acc ++ [y]) <$> resetRange 0 (Q.width x.length))
        []
  polyTime_width := Q.polyTime_width
  oraclePPT := by
    obtain ⟨c, d, hcd⟩ := Q.oraclePPT.length_le
    have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits (encList encBits))
        (encList encBits)
        (fun p : List Bool × List (List Bool) =>
          Q.program p.1 >>= fun y =>
            (fun _ => p.2 ++ [y]) <$> resetRange 0 (Q.width p.1.length)) := by
      have h1 : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits (encList encBits)) encBits
          (fun p : List Bool × List (List Bool) => Q.program p.1) :=
        Q.oraclePPT.preprocess (ComputableInPolyTime.fst encBits (encList encBits))
      have h2 : IsOraclePPTOn (Operation := DeviceOp)
          (encPair (encPair encBits (encList encBits)) encBits) encUnit
          (fun q : (List Bool × List (List Bool)) × List Bool =>
            resetRange 0 (Q.width q.1.1.length)) :=
        isOraclePPTOn_resetRange (.const 0)
          (Q.polyTime_width.comp (ComputableInPolyTime.length_bits.comp
            ((ComputableInPolyTime.fst encBits (encList encBits)).comp
              (ComputableInPolyTime.fst (encPair encBits (encList encBits)) encBits))))
      have happ : ComputableInPolyTime
          (fun r : ((List Bool × List (List Bool)) × List Bool) × Unit => r.1.1.2 ++ [r.1.2])
          (encPair (encPair (encPair encBits (encList encBits)) encBits) encUnit)
          (encList encBits) := by
        have hr1 := ComputableInPolyTime.fst
          (encPair (encPair encBits (encList encBits)) encBits) encUnit
        have hacc := (ComputableInPolyTime.snd encBits (encList encBits)).comp
          ((ComputableInPolyTime.fst (encPair encBits (encList encBits)) encBits).comp hr1)
        have hy := (ComputableInPolyTime.snd (encPair encBits (encList encBits)) encBits).comp hr1
        have hsing : ComputableInPolyTime (fun y : List Bool => [y]) encBits (encList encBits) :=
          (ComputableInPolyTime.cons encBits).comp
            ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
        exact (ComputableInPolyTime.listAppend encBits).comp (hacc.prod (hsing.comp hy))
      exact h1.bind_with (h2.map_with happ)
    have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
      (Operation := DeviceOp) (input := encBits) (stateEncoding := encList encBits)
      (count := fun x => k x.length) (initial := fun _ => [])
      (step := fun x acc =>
        Q.program x >>= fun y => (fun _ => acc ++ [y]) <$> resetRange 0 (Q.width x.length))
      (hk.comp ComputableInPolyTime.length_bits) (.const []) hstep
      (growth := fun x : List Bool => 2 * (c * (x.length + 1) ^ d) + 3)
      (by
        refine ⟨fun n => 2 * (c * (n + 1) ^ d) + 3, ?_, fun x => le_rfl⟩
        rw [polynomiallyBounded_iff_le]
        refine ⟨2 * c + 3, d, fun n => ?_⟩
        have h1 : 1 ≤ (n + 1) ^ d := one_le_pow₀ (by omega)
        nlinarith)
      (fun x st next hnext => by
        obtain ⟨y, hy, hnext'⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext'
        obtain ⟨State, oracle, s0, s1, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hy
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
        have hylen : y.length ≤ c * (x.length + 1) ^ d := hcd x State oracle s0 s1 y hrun
        have hlen_app : ∀ (l : List (List Bool)) (a : List Bool),
            (encList encBits (l ++ [a])).length ≤
              (encList encBits l).length + (2 * a.length + 3) := by
          intro l a
          induction l with
          | nil =>
            simp only [List.nil_append, encList_cons, encList_nil,
              List.length_append, length_frame, encBits, Function.Embedding.coe_refl, id_eq,
              List.length_nil]
            omega
          | cons b bs ih =>
            simp only [List.cons_append, encList_cons, List.length_append]
            omega
        have := hlen_app st y
        omega)
    exact hiter.map (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id'
      (encIn := encList encBits)))

/-- Exact `PMF.iid` output-list law for `ClassicalQPT.repeatList`. -/
theorem ClassicalQPT.eval_repeatList (Q : ClassicalQPT) (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) (x : List Bool) :
    (Q.repeatList k hk).eval x =
      (PMF.iid (Q.eval x) (k x.length)).map (fun v => encList encBits (List.ofFn v)) := by
  have hloop : ∀ n,
      ProbOracleComp.runWith (qHandler (Q.width x.length))
        (OracleComp.iterate n
          (fun acc =>
            Q.program x >>= fun y =>
              (fun _ => acc ++ [y]) <$> resetRange 0 (Q.width x.length))
          [])
        (zeroDevice (Q.width x.length)) =
      (PMF.iid (Q.eval x) n).map (fun v => (List.ofFn v, zeroDevice (Q.width x.length))) := by
    intro n
    induction n with
    | zero =>
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.iid, pmf_map_pure]
      rfl
    | succ n ih =>
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih, PMF.bind_map]
      have hstep (v : Fin n → List Bool) :
          ProbOracleComp.runWith (qHandler (Q.width x.length))
            (Q.program x >>= fun y =>
              (fun _ => List.ofFn v ++ [y]) <$> resetRange 0 (Q.width x.length))
            (zeroDevice (Q.width x.length)) =
          (Q.eval x).map (fun y => (List.ofFn v ++ [y], zeroDevice (Q.width x.length))) := by
        rw [ProbOracleComp.runWith_bind]
        have hreset (p : List Bool × DeviceState (Q.width x.length) Unit Unit) :
            ProbOracleComp.runWith (qHandler (Q.width x.length))
              ((fun _ => List.ofFn v ++ [p.1]) <$> resetRange 0 (Q.width x.length)) p.2 =
            PMF.pure (List.ofFn v ++ [p.1], zeroDevice (Q.width x.length)) := by
          rw [ProbOracleComp.runWith_map, runWith_resetRange_eq_zeroDevice, pmf_map_pure]; rfl
        simp_rw [hreset]
        rw [ClassicalQPT.eval_eq, PMF.map_comp]
        exact PMF.bind_pure_comp _ _
      have hiid : PMF.iid (Q.eval x) (n + 1) =
          (PMF.iid (Q.eval x) n).bind (fun v =>
            (Q.eval x).map (fun y => Fin.snoc (α := fun _ => List Bool) v y)) := by
        ext w
        rw [PMF.iid_apply, PMF.bind_apply]
        simp_rw [PMF.map_apply, PMF.iid_apply]
        symm
        rw [tsum_eq_single (Fin.init w)]
        · rw [tsum_eq_single (w (Fin.last n))]
          · rw [Fin.snoc_init_self w, ite_eq_left rfl, Fin.prod_univ_castSucc]; rfl
          · intro y hy
            rw [ite_eq_right]
            intro heq; apply hy
            simpa [Fin.snoc_last] using (congrFun heq (Fin.last n)).symm
        · intro v hv
          rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro y
          rw [ite_eq_right]; intro heq; apply hv; funext i
          simpa [Fin.init, Fin.snoc_castSucc] using (congrFun heq i.castSucc).symm
      rw [hiid, PMF.map_bind]
      congr 1; funext v
      exact (hstep v).trans (by
        rw [PMF.map_comp]
        congr 1; funext y
        dsimp only [Function.comp_apply]
        rw [List.ofFn_succ']
        simp [Fin.snoc_castSucc, Fin.snoc_last])
  rw [ClassicalQPT.eval_eq]
  simp only [ClassicalQPT.repeatList, ProbOracleComp.runWith_map, hloop (k x.length), PMF.map_comp]
  rfl

/-! ### Polynomial Evaluation, Additive Tail Bound, and Randomized Interval Sampling -/

/-- Every `Polynomial ℕ` evaluates in unary polynomial time. -/
theorem computableInPolyTime_poly_eval (p : Polynomial ℕ) :
    ComputableInPolyTime (fun n => p.eval n) encUnary encUnary := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    refine ComputableInPolyTime.of_enc_eq (ihp.unary_add' ihq) fun n => ?_
    simp [Polynomial.eval_add]
  | monomial k a =>
    have hpow : ComputableInPolyTime (fun n => a * n ^ k) encUnary encUnary :=
      (ComputableInPolyTime.const a).unary_mul' (ComputableInPolyTime.unary_pow k)
    refine ComputableInPolyTime.of_enc_eq hpow fun n => ?_
    simp [Polynomial.eval_monomial]

/-- Two-sided additive exponential tail bound for the empirical count of `N` i.i.d. Bernoulli
trials `q : PMF Bool` (`δ ∈ [0, 1]`):
`Pr[|#{i | v i = true} - N * q(true)| ≥ N * δ] ≤ 2 * exp (-N * δ² / 4)`. -/
theorem bernoulli_iid_two_sided_tail (q : PMF Bool) (N : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((PMF.iid q N).toOuterMeasure
      {v | (N : ℝ) * δ ≤
        |((Finset.univ.filter fun i : Fin N => v i = true).card : ℝ) -
          (N : ℝ) * (q true).toReal|}).toReal ≤
      2 * Real.exp (-((N : ℝ) * δ ^ 2 / 4)) := by
  let score : Fin N → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ i a, a ∈ q.support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _; cases a <;> simp [score]
  have hsum_eq (v : Fin N → Bool) :
      (∑ i : Fin N, score i (v i)) =
        ((Finset.univ.filter fun i : Fin N => v i = true).card : ℝ) := by
    simp [score, Finset.sum_boole]
  have hmean : (∑ _i : Fin N, ∑ a : Bool, (q a).toReal * score _i a) =
      (N : ℝ) * (q true).toReal := by
    simp [score]
  have hμ0 : 0 ≤ (q true).toReal := ENNReal.toReal_nonneg
  have hμ1 : (q true).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one q true)
  have ht_pos : 0 ≤ δ / 2 := by linarith
  have hup := PMF.pi_sum_ge_le_exp (fun _ : Fin N => q) score hscore ht_pos
    ((N : ℝ) * ((q true).toReal + δ))
  have hlo := PMF.pi_sum_le_le_exp (fun _ : Fin N => q) score hscore (show -(δ / 2) ≤ 0 by linarith)
    ((N : ℝ) * ((q true).toReal - δ))
  rw [hmean] at hup hlo
  have hexp_pos : Real.exp (δ / 2) - 1 ≤ δ / 2 + (δ / 2) ^ 2 := by
    have h := Real.exp_neg_le_one_sub_add_sq (y := -(δ / 2)) (by linarith)
    simp only [neg_neg, sub_neg_eq_add, neg_sq] at h
    linarith
  have hexp_neg : Real.exp (-(δ / 2)) - 1 ≤ -(δ / 2) + (δ / 2) ^ 2 / 2 := by
    have h := Real.exp_neg_le_one_sub_add_sq_div_two ht_pos
    linarith
  have hup_exp :
      Real.exp (-(δ / 2) * ((N : ℝ) * ((q true).toReal + δ)) +
        (N : ℝ) * (q true).toReal * (Real.exp (δ / 2) - 1)) ≤
      Real.exp (-((N : ℝ) * δ ^ 2 / 4)) := by
    apply Real.exp_le_exp.mpr
    have h1 : (N : ℝ) * (q true).toReal * (Real.exp (δ / 2) - 1) ≤
        (N : ℝ) * (q true).toReal * (δ / 2 + (δ / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_pos (mul_nonneg (Nat.cast_nonneg N) hμ0)
    have h2 : (N : ℝ) * (q true).toReal * (δ / 2) ^ 2 ≤ (N : ℝ) * (δ / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg N) hμ1) (sq_nonneg _)
    nlinarith
  have hlo_exp :
      Real.exp (-(-(δ / 2)) * ((N : ℝ) * ((q true).toReal - δ)) +
        (N : ℝ) * (q true).toReal * (Real.exp (-(δ / 2)) - 1)) ≤
      Real.exp (-((N : ℝ) * δ ^ 2 / 4)) := by
    apply Real.exp_le_exp.mpr
    have h1 : (N : ℝ) * (q true).toReal * (Real.exp (-(δ / 2)) - 1) ≤
        (N : ℝ) * (q true).toReal * (-(δ / 2) + (δ / 2) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hexp_neg (mul_nonneg (Nat.cast_nonneg N) hμ0)
    have h2 : (N : ℝ) * (q true).toReal * ((δ / 2) ^ 2 / 2) ≤ (N : ℝ) * ((δ / 2) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg N) hμ1) (by positivity)
    nlinarith
  set S := {v : Fin N → Bool | (N : ℝ) * δ ≤
    |((Finset.univ.filter fun i : Fin N => v i = true).card : ℝ) - (N : ℝ) * (q true).toReal|}
  set Su := {v : Fin N → Bool | (N : ℝ) * ((q true).toReal + δ) ≤ ∑ i : Fin N, score i (v i)}
  set Sl := {v : Fin N → Bool | ∑ i : Fin N, score i (v i) ≤ (N : ℝ) * ((q true).toReal - δ)}
  have hsub : S ⊆ Su ∪ Sl := by
    intro v hv
    simp only [S, Su, Sl, Set.mem_ofPred_eq, Set.mem_union, hsum_eq] at hv ⊢
    rcases le_abs.mp hv with h1 | h2
    · left; linarith
    · right; linarith
  rw [PMF.iid_eq_pi]
  have hle_union :
      ((PMF.pi (fun _ : Fin N => q)).toOuterMeasure S).toReal ≤
      ((PMF.pi (fun _ : Fin N => q)).toOuterMeasure Su).toReal +
      ((PMF.pi (fun _ : Fin N => q)).toOuterMeasure Sl).toReal := by
    have h1 := ((PMF.pi (fun _ : Fin N => q)).toOuterMeasure).mono hsub
    have h2 := MeasureTheory.measure_union_le (μ := (PMF.pi (fun _ : Fin N => q)).toOuterMeasure)
      Su Sl
    have h3 : (PMF.pi (fun _ : Fin N => q)).toOuterMeasure S ≤
        (PMF.pi (fun _ : Fin N => q)).toOuterMeasure Su +
        (PMF.pi (fun _ : Fin N => q)).toOuterMeasure Sl := le_trans h1 h2
    have htop (E : Set (Fin N → Bool)) : (PMF.pi (fun _ : Fin N => q)).toOuterMeasure E ≠ ⊤ := by
      have hle1 : (PMF.pi (fun _ : Fin N => q)).toOuterMeasure E ≤ 1 := by
        calc (PMF.pi (fun _ : Fin N => q)).toOuterMeasure E
            ≤ (PMF.pi (fun _ : Fin N => q)).toOuterMeasure Set.univ :=
              ((PMF.pi (fun _ : Fin N => q)).toOuterMeasure).mono (Set.subset_univ E)
          _ = 1 := by
            rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      exact ne_of_lt (lt_of_le_of_lt hle1 ENNReal.one_lt_top)
    calc ((PMF.pi (fun _ : Fin N => q)).toOuterMeasure S).toReal
        ≤ ((PMF.pi (fun _ : Fin N => q)).toOuterMeasure Su +
            (PMF.pi (fun _ : Fin N => q)).toOuterMeasure Sl).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop Su, htop Sl⟩) h3
      _ = _ := ENNReal.toReal_add (htop Su) (htop Sl)
  linarith [hup.trans hup_exp, hlo.trans hlo_exp]

/-- Split a finitely-supported `ENNReal` `tsum` over `Option ℕ` into `none` plus `some n`. -/
private theorem tsum_option_ennreal_of_bound (B : ℕ) (f : Option ℕ → ENNReal)
    (hzero : ∀ n, B ≤ n → f (some n) = 0) :
    (∑' o : Option ℕ, f o) = f none + ∑' n : ℕ, f (some n) := by
  let S : Finset (Option ℕ) := insert none ((Finset.range B).image some)
  rw [tsum_eq_sum (s := S) (fun o ho => by
    cases o with
    | none => exact absurd (Finset.mem_insert_self _ _) ho
    | some n =>
      by_cases hlt : n < B
      · exact absurd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
          (Finset.mem_range.mpr hlt))) ho
      · exact hzero n (by omega))]
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  congr 1
  symm
  exact tsum_eq_sum (s := Finset.range B) (fun n hn => hzero n (by
    rw [Finset.mem_range] at hn; omega))

/-- Statistical error bound for composing `ProbComp.sampleUniformInterval` with any randomized
Boolean kernel `k : Option ℕ → PMF Bool`. -/
theorem sampleUniformInterval_bind_error_le (bound attempts : ℕ) [NeZero bound]
    (k : Option ℕ → PMF Bool) :
    |(((ProbComp.eval (ProbComp.sampleUniformInterval bound attempts)).bind k) true).toReal -
      (((PMF.uniformOfFintype (Fin bound)).bind (fun i => k (some i.val))) true).toReal| ≤
      (1 / 2 : ℝ) ^ attempts := by
  let μ := ProbComp.eval (ProbComp.sampleUniformInterval bound attempts)
  let ν := (PMF.uniformOfFintype (Fin bound)).map Fin.val
  let mass : ENNReal := (ProbComp.intervalSuccess bound attempts : ENNReal)
  have hsome : ∀ a, μ (some a) = mass * ν a := fun a =>
    ProbComp.eval_sampleUniformInterval_some_eq bound attempts a
  have hν_zero : ∀ n, bound ≤ n → ν n = 0 := by
    intro n hn
    simp only [ν, PMF.map_apply]
    rw [tsum_eq_zero_iff]
    intro i
    rw [ite_eq_right]
    intro h; omega
  have hbind : (μ.bind k) true =
      μ none * k none true + mass * (ν.bind (fun a => k (some a))) true := by
    rw [PMF.bind_apply, tsum_option_ennreal_of_bound bound _ (fun n hn => by
      rw [hsome, hν_zero n hn, mul_zero, zero_mul])]
    congr 1
    simp_rw [hsome, mul_assoc, ENNReal.tsum_mul_left, PMF.bind_apply]
  have htsum := μ.tsum_coe
  rw [tsum_option_ennreal_of_bound bound _ (fun n hn => by
    rw [hsome, hν_zero n hn, mul_zero])] at htsum
  simp_rw [hsome] at htsum
  rw [ENNReal.tsum_mul_left, ν.tsum_coe, mul_one] at htsum
  have hmass_ne_top : mass ≠ ⊤ := ENNReal.coe_ne_top
  have hnone_ne_top : μ none ≠ ⊤ := PMF.apply_ne_top μ none
  have h1 : (μ none).toReal + mass.toReal = 1 := by
    have := congrArg ENNReal.toReal htsum
    rwa [ENNReal.toReal_add hnone_ne_top hmass_ne_top, ENNReal.toReal_one] at this
  have hreal_bind :
      ((μ.bind k) true).toReal =
        (μ none).toReal * (k none true).toReal +
          mass.toReal * ((ν.bind (fun a => k (some a))) true).toReal := by
    have hprod1 : μ none * k none true ≠ ⊤ :=
      ENNReal.mul_ne_top hnone_ne_top (PMF.apply_ne_top _ _)
    have hprod2 : mass * (ν.bind (fun a => k (some a))) true ≠ ⊤ :=
      ENNReal.mul_ne_top hmass_ne_top (PMF.apply_ne_top _ _)
    have := congrArg ENNReal.toReal hbind
    rwa [ENNReal.toReal_add hprod1 hprod2, ENNReal.toReal_mul, ENNReal.toReal_mul] at this
  have hν_eq : (ν.bind (fun a => k (some a))) true =
      ((PMF.uniformOfFintype (Fin bound)).bind (fun i => k (some i.val))) true := by
    simp [ν, PMF.bind_map]
  rw [hreal_bind, hν_eq]
  set p := (μ none).toReal
  set q0 := (k none true).toReal
  set u := (((PMF.uniformOfFintype (Fin bound)).bind (fun i => k (some i.val))) true).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ q0 := ENNReal.toReal_nonneg
  have hq1 : q0 ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (k none) true)
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have hu1 : u ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ true)
  have hdiff : p * q0 + mass.toReal * u - u = p * (q0 - u) := by nlinarith [h1]
  rw [hdiff, abs_mul, abs_of_nonneg hp0]
  have habs_le : |q0 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hp_le : p ≤ (1 / 2 : ℝ) ^ attempts := by
    change (ProbComp.eval (ProbComp.sampleUniformInterval bound attempts) none).toReal ≤ _
    rw [ProbComp.eval_sampleUniformInterval_none, ENNReal.toReal_pow, ENNReal.coe_toReal]
    gcongr
    exact_mod_cast ProbComp.intervalFailure_le_half (Nat.pos_of_ne_zero (NeZero.ne bound))
  calc p * |q0 - u| ≤ p * 1 := mul_le_mul_of_nonneg_left habs_le hp0
    _ = p := mul_one p
    _ ≤ (1 / 2 : ℝ) ^ attempts := hp_le

/-! ### Lifting Typed `IsOraclePPTOn` Controllers to Uniform QPT Algorithms -/

/-- Lift a typed `IsOraclePPTOn enc encBits` quantum controller with unary poly-time register width
`W` into a uniform `ClassicalQPT` algorithm agreeing on all `enc a`. -/
theorem exists_classicalQPT_ofOraclePPTOn {α : Type} {enc : α ↪ List Bool}
    (W : ℕ → ℕ) (hW : ComputableInPolyTime W encUnary encUnary)
    (prog : α → WordOracleComp DeviceOp (List Bool))
    (hprog : IsOraclePPTOn enc encBits prog) :
    ∃ Q : ClassicalQPT, ∀ a : α,
      Q.eval (enc a) =
        (ProbOracleComp.runWith (qHandler (W (enc a).length)) (prog a)
          (zeroDevice (W (enc a).length))).map Prod.fst := by
  obtain ⟨hops, k, Control, hfin, machine, c, d, hrun⟩ := hprog
  refine ⟨⟨W, fun w => machine.runOracle (c * (w.length + 1) ^ d) w, hW,
    @IsOraclePPTOn.of_machine DeviceOp (List Bool) _ encBits hops k Control hfin machine c d⟩,
    fun a => ?_⟩
  rw [ClassicalQPT.eval_eq]
  have h := hrun a (DeviceState (W (enc a).length) Unit Unit) (qHandler (W (enc a).length))
    (zeroDevice (W (enc a).length))
  simp only [encBits, Function.Embedding.coe_refl, id_map] at h
  rw [← h]

/-- Lift a typed `IsOraclePPTOn (encPair enc encUnary) encBits` quantum controller with unary
poly-time register width `W` (`q ≤ W n q`) into a uniform `QuantumInputQPT` algorithm agreeing on
all `(enc a, ρ)`. -/
theorem exists_quantumInputQPT_ofOraclePPTOn {α : Type} {enc : α ↪ List Bool}
    (W : ℕ → ℕ → ℕ)
    (hW : ComputableInPolyTime (fun p : ℕ × ℕ => W p.1 p.2) (encPair encUnary encUnary) encUnary)
    (hW_le : ∀ n q, q ≤ W n q)
    (prog : α × ℕ → WordOracleComp DeviceOp (List Bool))
    (hprog : IsOraclePPTOn (encPair enc encUnary) encBits prog) :
    ∃ Q : QuantumInputQPT, ∀ (a : α) {q : ℕ} (ρ : QuantumState q),
      Q.eval (enc a) ρ =
        (ProbOracleComp.runWith (qHandler (W (enc a).length q)) (prog (a, q))
          (ρ.toDevice (hW_le (enc a).length q))).map Prod.fst := by
  obtain ⟨hops, k, Control, hfin, machine, c, d, hrun⟩ := hprog
  refine ⟨⟨W, fun p => machine.runOracle (c * ((encPair encBits encUnary p).length + 1) ^ d)
      (encPair encBits encUnary p), hW, hW_le,
    @IsOraclePPTOn.of_machine DeviceOp (List Bool × ℕ) _ (encPair encBits encUnary)
      hops k Control hfin machine c d⟩,
    fun a q ρ => ?_⟩
  rw [QuantumInputQPT.eval_eq]
  have h := hrun (a, q) (DeviceState (W (enc a).length q) Unit Unit)
    (qHandler (W (enc a).length q)) (ρ.toDevice (hW_le (enc a).length q))
  have henc : encPair encBits encUnary (enc a, q) = encPair enc encUnary (a, q) := by
    simp [encPair_apply]
  simp only [encBits, Function.Embedding.coe_refl, id_map] at h
  dsimp only
  rw [henc, ← h]

/-- Lift a typed `IsOraclePPTOn enc encUnit` quantum controller with unary poly-time widths
`outW ≤ W` into a uniform `QuantumOutputQPT` algorithm agreeing on all `enc a`. -/
theorem exists_quantumOutputQPT_ofOraclePPTOn {α : Type} {enc : α ↪ List Bool}
    (W outW : ℕ → ℕ)
    (hW : ComputableInPolyTime W encUnary encUnary)
    (houtW : ComputableInPolyTime outW encUnary encUnary)
    (hle : ∀ n, outW n ≤ W n)
    (prog : α → WordOracleComp DeviceOp Unit)
    (hprog : IsOraclePPTOn enc encUnit prog) :
    ∃ (Q : QuantumOutputQPT) (hq : Q.outWidth = outW), ∀ a : α,
      (Q.eval (enc a)).map (QuantumState.cast (congrFun hq (enc a).length)) =
        (ProbOracleComp.runWith (qHandler (W (enc a).length)) (prog a)
          (zeroDevice (W (enc a).length))).map
          (fun p => (deviceToQuantumState p.2).traceSuffix (hle (enc a).length)) := by
  obtain ⟨hops, k, Control, hfin, machine, c, d, hrun⟩ := hprog
  have hraw : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
      (fun w : List Bool => machine.runOracle (c * (w.length + 1) ^ d) w) :=
    @IsOraclePPTOn.of_machine DeviceOp (List Bool) _ encBits hops k Control hfin machine c d
  have hunit : IsOraclePPTOn (Operation := DeviceOp) encBits encUnit
      (fun w : List Bool =>
        (machine.runOracle (c * (w.length + 1) ^ d) w) >>= fun _ => pure ()) :=
    hraw.bind_with (ComputableInPolyTime.const ()).isOraclePPTOn
  refine ⟨⟨W, outW, fun w => (machine.runOracle (c * (w.length + 1) ^ d) w) >>= fun _ => pure (),
    hW, houtW, hle, hunit⟩, rfl, fun a => ?_⟩
  rw [QuantumOutputQPT.eval_eq]
  have h := hrun a (DeviceState (W (enc a).length) Unit Unit) (qHandler (W (enc a).length))
    (zeroDevice (W (enc a).length))
  dsimp only
  have hcast_id : QuantumState.cast (rfl : outW (enc a).length = outW (enc a).length) = id :=
    funext fun ρ => QuantumState.cast_rfl ρ
  rw [hcast_id, PMF.map_id, ProbOracleComp.runWith_bind, ← h, ProbOracleComp.runWith_map,
    PMF.bind_map, PMF.map_bind]
  simp only [ProbOracleComp.runWith_pure, Function.comp_apply, pmf_map_pure]
  exact PMF.bind_pure_comp _ _

/-- Pointwise congruence for `PMF.bind` restricted to the support of the first distribution. -/
theorem pmf_bind_congr_support {α β : Type*} (μ : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ μ.support, f a = g a) :
    μ.bind f = μ.bind g := by
  ext y
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff μ a).mpr ha)]

end Papers.arxiv_2506_19542
