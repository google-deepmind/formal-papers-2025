module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Husted Kjelstrøm, Andreas
   Pavlogiannis, Jaco van de Pol, "Exact Quantum Circuit Optimization is co-NQP-hard",
   arXiv:2510.16420v1, https://arxiv.org/abs/2510.16420. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16420.GateSets
public import Papers.arxiv_2510_16420.ComplexityClasses
import CslibFrontier.Computability.Complexity.Classes.CeqP
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# Tanaka's (2010) `co-NQP` Upper Bound for Exact Quantum Circuit Identity Testing

This module proves `dyadic_trace_eq` and `isIdentityLang_mem_coNQP`: for any finite exact
dyadic gate set `A` over `ℤ[1/2, e^{iπ/4}]`, exact quantum circuit identity testing up to
global phase belongs to `co-NQP = C=P`.
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM
open scoped BigOperators Matrix
/-! #### Matrix Trace Path-Sum Expansion -/

private theorem matrix_prod_reverse_entry {α : Type} [Fintype α] [DecidableEq α] :
    ∀ (Ms : List (Matrix α α ℂ)) (y x : α),
      (Ms.foldl (fun acc M => M * acc) (1 : Matrix α α ℂ)) y x =
        if h : Ms.length = 0 then (if y = x then 1 else 0)
        else ∑ f : Fin (Ms.length - 1) → α,
          ∏ t : Fin Ms.length,
            Ms[t.1]
              (if ht : t.1 + 1 < Ms.length then f ⟨t.1, by omega⟩ else y)
              (if ht : 0 < t.1 then f ⟨t.1 - 1, by omega⟩ else x) := by
  intro Ms
  induction Ms using List.reverseRecOn with
  | nil =>
    intro y x; simp [Matrix.one_apply]
  | append_singleton Ms M ih =>
    intro y x
    have hlen : (Ms ++ [M]).length = Ms.length + 1 := by simp
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Matrix.mul_apply]
    simp only [hlen, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
    by_cases hMs : Ms.length = 0
    · have hnil : Ms = [] := List.eq_nil_of_length_eq_zero hMs
      subst hnil
      simp only [List.foldl_nil, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, List.nil_append, List.length_singleton]
      have huniq : Unique (Fin 0 → α) := inferInstance
      rw [Fintype.sum_unique]
      simp
    · have hpos : 0 < Ms.length := Nat.pos_of_ne_zero hMs
      simp_rw [ih, dite_eq_right hMs]
      have hsub_len : (Ms ++ [M]).length - 1 = Ms.length := by simp
      let e : (α × (Fin (Ms.length - 1) → α)) ≃ (Fin ((Ms ++ [M]).length - 1) → α) :=
        { toFun := fun p i =>
            if hi : i.1 < Ms.length - 1 then p.2 ⟨i.1, hi⟩ else p.1
          invFun := fun f =>
            (f ⟨Ms.length - 1, by omega⟩, fun j => f ⟨j.1, by omega⟩)
          left_inv := fun p => by
            ext
            · simp
            · rename_i j; simp [j.isLt]
          right_inv := fun f => by
            funext i
            by_cases hi : i.1 < Ms.length - 1
            · simp [hi]
            · have hiEq : i = ⟨Ms.length - 1, by omega⟩ := by
                apply Fin.ext; dsimp only; have := i.isLt; omega
              simp [hiEq] }
      conv_rhs => rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hrhs_prod :
          (∏ x_1 : Fin (Ms ++ [M]).length,
            (Ms ++ [M])[x_1.1]
              (if h : x_1.1 + 1 < Ms.length + 1 then e (z, f) ⟨x_1.1, by omega⟩ else y)
              (if ht : 0 < x_1.1 then e (z, f) ⟨x_1.1 - 1, by omega⟩ else x)) =
          ∏ x_1 : Fin (Ms.length + 1),
            ((Ms ++ [M])[x_1.1]'(by simp; omega))
              (if h : x_1.1 + 1 < Ms.length + 1 then e (z, f) ⟨x_1.1, by omega⟩ else y)
              (if ht : 0 < x_1.1 then e (z, f) ⟨x_1.1 - 1, by omega⟩ else x) :=
        Fintype.prod_equiv (finCongr hlen) _ _ fun _ => rfl
      conv_rhs => rw [hrhs_prod, Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · have hlast : (Ms ++ [M])[Ms.length]'(by simp) = M := by simp
        have hlt : ¬ (Ms.length + 1 < Ms.length + 1) := by omega
        have hlast_arg : e (z, f) ⟨Ms.length - 1, by omega⟩ = z := by simp [e]
        simp only [Fin.val_last, hlast, dite_eq_right hlt, dite_eq_left hpos, hlast_arg]
      · refine Finset.prod_congr rfl fun t _ => ?_
        have hget : (Ms ++ [M])[t.1]'(by simp) = Ms[t.1] :=
          List.getElem_append_left t.isLt
        have hlt1 : t.1 + 1 < Ms.length + 1 := by omega
        simp only [Fin.val_castSucc, hget, dite_eq_left hlt1]
        refine congrArg₂ (Ms[t.1]) ?_ ?_
        · by_cases ht : t.1 + 1 < Ms.length
          · simp only [dite_eq_left ht, e, Equiv.coe_fn_mk]
            rw [dite_eq_left (by omega : t.1 < Ms.length - 1)]
          · simp only [dite_eq_right ht, e, Equiv.coe_fn_mk]
            rw [dite_eq_right (by omega : ¬ t.1 < Ms.length - 1)]
        · by_cases ht : 0 < t.1
          · simp only [dite_eq_left ht, e, Equiv.coe_fn_mk]
            rw [dite_eq_left (by omega : t.1 - 1 < Ms.length - 1)]
          · simp only [dite_eq_right ht]

private theorem trace_circuit_eq_path_sum {m : ℕ} (C : Circuit m) (hne : C.length ≠ 0) :
    Matrix.trace C.matrix.1 =
      ∑ x : Fin C.length → (Fin m → Bool),
        ∏ t : Fin C.length,
          (C[t.1].matrix : Matrix _ _ ℂ) (x ⟨(t.1 + 1) % C.length, Nat.mod_lt _
            (Nat.pos_of_ne_zero hne)⟩) (x t) := by
  have hfold : C.matrix.1 = (C.map fun g => (g.matrix.1 : Matrix _ _ ℂ)).foldl
      (fun acc M => M * acc) (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
    have hgen : ∀ (D : Circuit m) (acc : Matrix (Fin m → Bool) (Fin m → Bool) ℂ),
        D.matrix.1 * acc = (D.map fun g => (g.matrix.1 : Matrix _ _ ℂ)).foldl
          (fun a M => M * a) acc := by
      intro D
      induction D with
      | nil => intro acc; simp [Circuit.matrix_nil]
      | cons g gs ih =>
        intro acc
        rw [List.map_cons, List.foldl_cons, Circuit.matrix_cons, Submonoid.coe_mul, mul_assoc, ih]
    simpa using hgen C 1
  rw [Matrix.trace, hfold]
  simp only [Matrix.diag]
  have hlen : (C.map fun g => (g.matrix.1 : Matrix _ _ ℂ)).length = C.length := by simp
  have hpos : 0 < C.length := Nat.pos_of_ne_zero hne
  let e : ((Fin m → Bool) × (Fin (C.length - 1) → (Fin m → Bool))) ≃
      (Fin C.length → (Fin m → Bool)) :=
    { toFun := fun p i =>
        if hi : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
      invFun := fun f =>
        (f ⟨0, hpos⟩, fun j => f ⟨j.1 + 1, by omega⟩)
      left_inv := fun p => by
        ext
        · simp
        · rename_i j; simp
      right_inv := fun f => by
        funext i
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, hpos⟩ := Fin.ext hi
          simp [hi0]
        · have hsub : i.1 - 1 + 1 = i.1 := by omega
          simp [hi, hsub] }
  conv_rhs => rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [matrix_prod_reverse_entry]
  have hne' : (C.map fun g => (g.matrix.1 : Matrix _ _ ℂ)).length ≠ 0 := by rw [hlen]; exact hne
  rw [dite_eq_right hne']
  have hsub_len : (C.map fun g => (g.matrix.1 : Matrix _ _ ℂ)).length - 1 = C.length - 1 := by
    rw [hlen]
  refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hsub_len) (Equiv.refl _)) _ _ fun f => ?_
  refine Fintype.prod_equiv (finCongr hlen) _ _ fun t => ?_
  have hget : (C.map fun g => (g.matrix.1 : Matrix _ _ ℂ))[t.1]'(t.isLt) =
      ((C[t.1]'(by rw [← hlen]; exact t.isLt)).matrix : Matrix _ _ ℂ) := by simp
  rw [hget]
  have ht_lt : t.1 < C.length := by rw [← hlen]; exact t.isLt
  simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
  refine congrArg₂ ((C[t.1]'ht_lt).matrix.1 : Matrix _ _ ℂ) ?_ ?_
  · by_cases ht : t.1 + 1 < C.length
    · have ht' : t.1 + 1 < (C.map fun g => (g.matrix.1 : Matrix _ _ ℂ)).length := by omega
      have hmod : (t.1 + 1) % C.length = t.1 + 1 := Nat.mod_eq_of_lt ht
      simp only [dite_eq_left ht', e, hmod, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel, Equiv.arrowCongr_apply, Function.comp_apply,
        Equiv.refl_apply, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.cast_mk]
    · have ht' : ¬ (t.1 + 1 < (C.map fun g => (g.matrix.1 : Matrix _ _ ℂ)).length) := by omega
      have hteq : t.1 + 1 = C.length := by omega
      have hmod : (t.1 + 1) % C.length = 0 := by rw [hteq, Nat.mod_self]
      simp only [dite_eq_right ht', e, hmod, Equiv.coe_fn_mk, ↓reduceDIte]
  · by_cases ht : 0 < t.1
    · have hne0 : t.1 ≠ 0 := by omega
      simp only [dite_eq_left ht, e, Fin.val_cast, dite_eq_right hne0, Equiv.arrowCongr_apply,
        Function.comp_apply, Equiv.refl_apply, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.cast_mk]
    · have h0 : t.1 = 0 := by omega
      simp only [dite_eq_right ht, e, Fin.val_cast, dite_eq_left h0, Equiv.coe_fn_mk]

/-- Bijection between bitstrings `Fin (L * (m + b)) → Bool` and path-plus-branch arrays
`(Fin L → Fin m → Bool) × (Fin L → Fin b → Bool)`. -/
private def witnessEquiv (L m b : ℕ) :
    (Fin (L * (m + b)) → Bool) ≃
      ((Fin L → Fin m → Bool) × (Fin L → Fin b → Bool)) where
  toFun w :=
    (fun t j => w ⟨t.1 * (m + b) + j.1, by
      have h1 : (t.1 + 1) * (m + b) ≤ L * (m + b) := Nat.mul_le_mul_right _ t.isLt
      nlinarith [j.isLt]⟩,
     fun t q => w ⟨t.1 * (m + b) + m + q.1, by
      have h1 : (t.1 + 1) * (m + b) ≤ L * (m + b) := Nat.mul_le_mul_right _ t.isLt
      nlinarith [q.isLt]⟩)
  invFun xr idx :=
    let t : ℕ := idx.1 / (m + b)
    let rem : ℕ := idx.1 % (m + b)
    if hmb : 0 < m + b then
      if hrem : rem < m then
        xr.1 ⟨t, Nat.div_lt_of_lt_mul (by nlinarith [idx.isLt])⟩ ⟨rem, hrem⟩
      else
        xr.2 ⟨t, Nat.div_lt_of_lt_mul (by nlinarith [idx.isLt])⟩
          ⟨rem - m, by have := Nat.mod_lt idx.1 hmb; omega⟩
    else false
  left_inv := fun w => by
    funext idx
    have hmb : 0 < m + b := by
      by_contra h0; push Not at h0
      have hprod : L * (m + b) = 0 := by simp [show m + b = 0 by omega]
      have hlt : idx.1 < L * (m + b) := idx.isLt
      omega
    have hdiv_mod : (idx.1 / (m + b)) * (m + b) + idx.1 % (m + b) = idx.1 := by
      rw [mul_comm]; exact Nat.div_add_mod idx.1 (m + b)
    simp only [dite_eq_left hmb]
    split_ifs with hrem
    · congr 1; exact Fin.ext hdiv_mod
    · congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv := fun ⟨x, r⟩ => by
    ext t j
    · have hmb : 0 < m + b := by have := j.isLt; omega
      have hdiv : (t.1 * (m + b) + j.1) / (m + b) = t.1 := by
        rw [mul_comm t.1, Nat.mul_add_div hmb, Nat.div_eq_of_lt (by have := j.isLt; omega),
          add_zero]
      have hmod : (t.1 * (m + b) + j.1) % (m + b) = j.1 := by
        rw [mul_comm t.1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      simp only [dite_eq_left hmb, hdiv, hmod, dite_eq_left j.isLt]
    · have hmb : 0 < m + b := by have := j.isLt; omega
      have hdiv : (t.1 * (m + b) + m + j.1) / (m + b) = t.1 := by
        rw [add_assoc, mul_comm t.1, Nat.mul_add_div hmb,
          Nat.div_eq_of_lt (by have := j.isLt; omega), add_zero]
      have hmod : (t.1 * (m + b) + m + j.1) % (m + b) = m + j.1 := by
        rw [add_assoc, mul_comm t.1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      have hnotm : ¬ (m + j.1 < m) := by omega
      simp only [dite_eq_left hmb, hdiv, hmod, dite_eq_right hnotm, Nat.add_sub_cancel_left]

/-- Key cyclotomic trace identity: for every well-formed circuit `C` over an exact dyadic
gate set `A`, `2^K · Tr(C.matrix) = T₀ + T₁ ω + T₂ ω² + T₃ ω³`. -/
theorem dyadic_trace_eq (A : FiniteGateSet) (hd : A.IsExactDyadic)
    {C : CircuitDesc A} (hC : C.WellFormed) :
    (2 : ℂ) ^ dyadicShiftTotal A hd C * Matrix.trace C.toCircuit.matrix.1 =
      ∑ j : Fin 4, (pathCoeff A hd j C : ℂ) * omega8 ^ j.1 := by
  by_cases hempty : C.gates.isEmpty = true
  · have hnil : C.gates = [] := List.isEmpty_iff.mp hempty
    have hcirc : C.toCircuit = [] := by simp [CircuitDesc.toCircuit_def, hnil]
    have hK : dyadicShiftTotal A hd C = 0 := by simp [dyadicShiftTotal_def, hnil]
    have hlen : pathWitnessLen A hd C = C.width := by simp [pathWitnessLen_def, hempty]
    have hcoeff (j : Fin 4) : pathCoeff A hd j C = if j.1 = 0 then (2 : ℤ) ^ C.width else 0 := by
      unfold pathCoeff
      rw [hlen]
      have hpos : acceptCount (pathVerifier A hd false j) C C.width =
          if j.1 = 0 then 2 ^ C.width else 0 := by
        by_cases hj : j.1 = 0
        · rw [ite_eq_left hj, acceptCount_congr (W := fun _ => true) (fun w => by
            simp [pathVerifier_of_isEmpty A hd false j hempty, hj]), acceptCount_true]
        · rw [ite_eq_right hj, acceptCount_congr (W := fun _ => false) (fun w => by
            simp [pathVerifier_of_isEmpty A hd false j hempty, hj]), acceptCount_false]
      have hneg : acceptCount (pathVerifier A hd true j) C C.width = 0 := by
        rw [acceptCount_congr (W := fun _ => false) (fun w => by
          simp [pathVerifier_of_isEmpty A hd true j hempty]), acceptCount_false]
      rw [hpos, hneg]
      split_ifs <;> simp
    rw [hK, pow_zero, one_mul, hcirc, Circuit.matrix_nil, OneMemClass.coe_one]
    simp only [Matrix.trace, Matrix.diag, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Fin.sum_univ_four, hcoeff]
    norm_num
  · have hne_gates : C.gates.length ≠ 0 := by
      intro h0; exact hempty (List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero h0))
    have hpos_L : 0 < C.gates.length := Nat.pos_of_ne_zero hne_gates
    have htoC_eq : C.toCircuit =
        C.gates.attach.map fun ⟨g, hg⟩ =>
          (PlacedGateDesc.toPlacedGate? C.width g).get
            (PlacedGateDesc.toPlacedGate?_isSome_of_wf (hC g hg)) := by
      rw [CircuitDesc.toCircuit_def]
      have hgen : ∀ (l : List (PlacedGateDesc A)) (hl : ∀ g ∈ l, g.WellFormed C.width),
          l.filterMap (PlacedGateDesc.toPlacedGate? C.width) =
            l.attach.map fun ⟨g, hg⟩ =>
              (PlacedGateDesc.toPlacedGate? C.width g).get
                (PlacedGateDesc.toPlacedGate?_isSome_of_wf (hl g hg)) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons g gs ih =>
          intro hl
          have hg := hl g List.mem_cons_self
          have hsome : (PlacedGateDesc.toPlacedGate? C.width g).isSome :=
            PlacedGateDesc.toPlacedGate?_isSome_of_wf hg
          obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp hsome
          simp only [List.filterMap_cons, hpg, List.attach_cons, List.map_cons, List.map_map,
            Option.get_some]
          congr 1
          exact ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
      exact hgen C.gates hC
    have hlen_C : C.toCircuit.length = C.gates.length := by rw [htoC_eq]; simp
    have hne_C : C.toCircuit.length ≠ 0 := by rwa [hlen_C]
    -- Step 1: Rewrite RHS as a sum over all trajectories `w` of length `L * (m + b)`.
    have hlen_w : pathWitnessLen A hd C = C.gates.length * (C.width + hd.branchBits) := by
      simp [pathWitnessLen_def, hempty]
    let WType := Fin (C.gates.length * (C.width + hd.branchBits)) → Bool
    have hrhs_eq : (∑ j : Fin 4, (pathCoeff A hd j C : ℂ) * omega8 ^ j.1) =
        ∑ w : WType,
          (if C.gates.zipIdx.all (fun gt =>
            (List.range C.width).all fun j =>
              if gt.1.wires.any (fun wire => decide (wire = j)) then true
              else decide ((List.ofFn w).getD (gt.2 * (C.width + hd.branchBits) + j) false =
                (List.ofFn w).getD (((gt.2 + 1) % C.gates.length) *
                  (C.width + hd.branchBits) + j) false))
          then ∏ t : Fin C.gates.length,
            dyadicTermVal (pathStepTerm A hd C (List.ofFn w) (C.gates[t.1]) t.1)
          else 0) := by
      -- For each `w : WType`, match the sum over `j : Fin 4` of `(1[pos] - 1[neg]) * ω^j`.
      have hcard_cast (j : Fin 4) : (pathCoeff A hd j C : ℂ) =
          ∑ w : WType,
            ((if pathVerifier A hd false j (C, List.ofFn w) = true then (1 : ℂ) else 0) -
             (if pathVerifier A hd true j (C, List.ofFn w) = true then (1 : ℂ) else 0)) := by
        unfold pathCoeff
        rw [hlen_w]
        simp only [acceptCount, Finset.sum_sub_distrib, Finset.sum_boole, Int.cast_sub,
          Int.cast_natCast, WType]
      simp_rw [hcard_cast, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      set frameOk := C.gates.zipIdx.all fun gt =>
        (List.range C.width).all fun j =>
          if gt.1.wires.any (fun wire => decide (wire = j)) then true
          else decide ((List.ofFn w).getD (gt.2 * (C.width + hd.branchBits) + j) false =
            (List.ofFn w).getD (((gt.2 + 1) % C.gates.length) *
              (C.width + hd.branchBits) + j) false)
      set allSome := C.gates.zipIdx.all fun gt =>
        (pathStepTerm A hd C (List.ofFn w) gt.1 gt.2).isSome
      have hallSome_iff : allSome = true ↔
          ∀ t : Fin C.gates.length,
            (pathStepTerm A hd C (List.ofFn w) C.gates[t.1] t.1).isSome = true := by
        simp only [allSome, List.all_eq_true, List.mem_zipIdx_iff_getElem?]
        constructor
        · intro h t; exact h (C.gates[t.1], t.1) (by simp)
        · intro h p hp
          have hlt : p.2 < C.gates.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp; cases hp
          have heq : C.gates[p.2] = p.1 := by
            rw [List.getElem?_eq_getElem hlt] at hp; exact Option.some.inj hp
          rw [← heq]; exact h ⟨p.2, hlt⟩
      by_cases hfr : frameOk = true
      · rw [ite_eq_left hfr]
        by_cases hsm : allSome = true
        · have hsome_t := hallSome_iff.mp hsm
          have hcount_eq (P : PlacedGateDesc A × ℕ → Bool) :
              C.gates.zipIdx.countP P =
                ∑ t : Fin C.gates.length, if P (C.gates[t.1], t.1) = true then 1 else 0 := by
            rw [List.countP_eq_length_filter]
            have hzip : C.gates.zipIdx = List.ofFn fun t : Fin C.gates.length =>
                (C.gates[t.1], t.1) := by
              refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
              simp
            rw [hzip, ← List.countP_eq_length_filter]
            have hofFn : ∀ {n : ℕ} (f : Fin n → PlacedGateDesc A × ℕ),
                (List.ofFn f).countP P = ∑ t : Fin n, if P (f t) = true then 1 else 0 := by
              intro n; induction n with
              | zero => intro _; simp
              | succ n ih =>
                intro f
                rw [List.ofFn_succ, List.countP_cons, ih, Fin.sum_univ_succ, add_comm]
            exact hofFn _
          set sCount := C.gates.zipIdx.countP fun gt =>
            match pathStepTerm A hd C (List.ofFn w) gt.1 gt.2 with
            | some (true, _) => true | _ => false
          set e1 := C.gates.zipIdx.countP fun gt =>
            match pathStepTerm A hd C (List.ofFn w) gt.1 gt.2 with
            | some (_, e) => decide (e.1 = 1) | _ => false
          set e2 := C.gates.zipIdx.countP fun gt =>
            match pathStepTerm A hd C (List.ofFn w) gt.1 gt.2 with
            | some (_, e) => decide (e.1 = 2) | _ => false
          set e3 := C.gates.zipIdx.countP fun gt =>
            match pathStepTerm A hd C (List.ofFn w) gt.1 gt.2 with
            | some (_, e) => decide (e.1 = 3) | _ => false
          set eSum := e1 + 2 * e2 + 3 * e3
          set totSign := decide ((sCount + (eSum % 8) / 4) % 2 = 1)
          set totRem := eSum % 4
          have hrem_lt : totRem < 4 := Nat.mod_lt _ (by norm_num)
          have hsum_j : (∑ j : Fin 4,
              ((if pathVerifier A hd false j (C, List.ofFn w) = true then (1 : ℂ) else 0) -
               (if pathVerifier A hd true j (C, List.ofFn w) = true then (1 : ℂ) else 0)) *
              omega8 ^ j.1) = (if totSign then (-1 : ℂ) else 1) * omega8 ^ totRem := by
            have hV (s : Bool) (j : Fin 4) : pathVerifier A hd s j (C, List.ofFn w) =
                (decide (totSign = s) && decide (totRem = j.1)) := by
              rw [pathVerifier_of_not_isEmpty A hd s j hempty]
              change (frameOk && allSome && decide (totSign = s) && decide (totRem = j.1)) = _
              rw [hfr, hsm, Bool.true_and, Bool.true_and]
            simp_rw [hV]
            rw [Finset.sum_eq_single (⟨totRem, hrem_lt⟩ : Fin 4)]
            · cases totSign <;> simp
            · intro j _ hj
              have hne : totRem ≠ j.1 := fun h => hj (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_j]
          have hprod_eq : (∏ t : Fin C.gates.length,
              dyadicTermVal (pathStepTerm A hd C (List.ofFn w) C.gates[t.1] t.1)) =
              (-1 : ℂ) ^ sCount * omega8 ^ eSum := by
            have hstep (t : Fin C.gates.length) :
                dyadicTermVal (pathStepTerm A hd C (List.ofFn w) C.gates[t.1] t.1) =
                  (-1 : ℂ) ^ (if (match pathStepTerm A hd C (List.ofFn w) C.gates[t.1] t.1 with
                      | some (true, _) => true | _ => false) = true then 1 else 0) *
                  omega8 ^ ((if (match pathStepTerm A hd C (List.ofFn w) C.gates[t.1] t.1 with
                      | some (_, e) => decide (e.1 = 1) | _ => false) = true then 1 else 0) +
                    2 * (if (match pathStepTerm A hd C (List.ofFn w) C.gates[t.1] t.1 with
                      | some (_, e) => decide (e.1 = 2) | _ => false) = true then 1 else 0) +
                    3 * (if (match pathStepTerm A hd C (List.ofFn w) C.gates[t.1] t.1 with
                      | some (_, e) => decide (e.1 = 3) | _ => false) = true then 1 else 0)) := by
              obtain ⟨⟨s, e⟩, hse⟩ := Option.isSome_iff_exists.mp (hsome_t t)
              rw [hse]
              cases s <;> fin_cases e <;> simp [dyadicTermVal_some]
            simp_rw [hstep, Finset.prod_mul_distrib]
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
            congr 1
            · congr 1
              dsimp only [sCount]
              exact (hcount_eq (fun gt =>
                match pathStepTerm A hd C (List.ofFn w) gt.1 gt.2 with
                | some (true, _) => true | _ => false)).symm
            · congr 1
              dsimp only [eSum, e1, e2, e3]
              rw [hcount_eq, hcount_eq, hcount_eq]
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          rw [hprod_eq, omega8_pow_eq_sign_mul eSum, ← mul_assoc, ← pow_add]
          congr 1
          have hpar : ∀ k : ℕ, (-1 : ℂ) ^ k =
              if decide (k % 2 = 1) then (-1 : ℂ) else 1 := fun k => by
            rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
            · rw [h0]; simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [show k = 2 * (k / 2) by omega, pow_mul]; norm_num
            · rw [h1]; simp only [decide_true, ↓reduceIte]
              rw [show k = 2 * (k / 2) + 1 by omega, pow_add, pow_mul]; norm_num
          exact (hpar _).symm
        · have hsmf : allSome = false := Bool.eq_false_iff.mpr hsm
          have hzero_lhs : (∑ j : Fin 4,
              ((if pathVerifier A hd false j (C, List.ofFn w) = true then (1 : ℂ) else 0) -
               (if pathVerifier A hd true j (C, List.ofFn w) = true then (1 : ℂ) else 0)) *
              omega8 ^ j.1) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hV (s : Bool) : pathVerifier A hd s j (C, List.ofFn w) = false := by
              rw [pathVerifier_of_not_isEmpty A hd s j hempty]
              change (frameOk && allSome && _ && _) = false
              rw [hsmf]; simp
            simp [hV]
          rw [hzero_lhs]
          have hex : ∃ t : Fin C.gates.length,
              pathStepTerm A hd C (List.ofFn w) C.gates[t.1] t.1 = none := by
            by_contra hall; push Not at hall
            exact hsm (hallSome_iff.mpr fun t => Option.isSome_iff_ne_none.mpr (hall t))
          obtain ⟨t, ht⟩ := hex
          exact (Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ht]; rfl)).symm
      · have hfrf : frameOk = false := Bool.eq_false_iff.mpr hfr
        rw [ite_eq_right hfr]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hV (s : Bool) : pathVerifier A hd s j (C, List.ofFn w) = false := by
          rw [pathVerifier_of_not_isEmpty A hd s j hempty]
          change (frameOk && _ && _ && _) = false
          rw [hfrf]; simp
        simp [hV]
    rw [hrhs_eq]
    -- Step 2: Reindex `WType` via `witnessEquiv`, apply `Fintype.prod_sum` to sum out `r`.
    rw [Fintype.sum_equiv (witnessEquiv C.gates.length C.width hd.branchBits) _
      (fun xr =>
        if ∀ t : Fin C.gates.length, ∀ j : Fin C.width,
            j.1 ∉ C.gates[t.1].wires →
              xr.1 t j = xr.1 ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩ j
        then ∏ t : Fin C.gates.length,
          dyadicTermVal (hd.term C.gates[t.1].idx
            (fun q => xr.1 ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩
              ⟨C.gates[t.1].wires[q.1]'(by have := (hC _ (List.getElem_mem t.isLt)).1; omega),
               (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
            (fun q => xr.1 t
              ⟨C.gates[t.1].wires[q.1]'(by have := (hC _ (List.getElem_mem t.isLt)).1; omega),
               (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
            (xr.2 t))
        else 0)]
    · rw [Fintype.sum_prod_type]
      have hinner (x : Fin C.gates.length → Fin C.width → Bool) :
          (∑ r : Fin C.gates.length → Fin hd.branchBits → Bool,
            if ∀ t : Fin C.gates.length, ∀ j : Fin C.width,
                j.1 ∉ C.gates[t.1].wires →
                  x t j = x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩ j
            then ∏ t : Fin C.gates.length,
              dyadicTermVal (hd.term C.gates[t.1].idx
                (fun q => x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩
                  ⟨C.gates[t.1].wires[q.1]'(by have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                   (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                (fun q => x t
                  ⟨C.gates[t.1].wires[q.1]'(by have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                   (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                (r t))
            else 0) =
          (2 : ℂ) ^ dyadicShiftTotal A hd C *
            ∏ t : Fin C.gates.length,
              (C.toCircuit[t.1]'(by rw [hlen_C]; exact t.isLt)).matrix.1
                (x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩) (x t) := by
        have hK_prod : (2 : ℂ) ^ dyadicShiftTotal A hd C =
            ∏ t : Fin C.gates.length, (2 : ℂ) ^ hd.dyadicShift C.gates[t.1].idx := by
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [dyadicShiftTotal_def]
          have hsum_fn : ∀ (l : List (PlacedGateDesc A)),
              (l.map fun g => hd.dyadicShift g.idx).sum =
                ∑ t : Fin l.length, hd.dyadicShift l[t.1].idx := by
            intro l; induction l with
            | nil => simp
            | cons g gs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
                Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
          exact hsum_fn C.gates
        rw [hK_prod, ← Finset.prod_mul_distrib]
        have hstep_mat (t : Fin C.gates.length) :
            (2 : ℂ) ^ hd.dyadicShift C.gates[t.1].idx *
              (C.toCircuit[t.1]'(by rw [hlen_C]; exact t.isLt)).matrix.1
                (x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩) (x t) =
            if ∀ j : Fin C.width, j.1 ∉ C.gates[t.1].wires →
                x t j = x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩ j
            then ∑ r_t : Fin hd.branchBits → Bool,
              dyadicTermVal (hd.term C.gates[t.1].idx
                (fun q => x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩
                  ⟨C.gates[t.1].wires[q.1]'(by have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                   (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                (fun q => x t
                  ⟨C.gates[t.1].wires[q.1]'(by have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                   (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                r_t)
            else 0 := by
          have hpg : C.toCircuit[t.1]'(by rw [hlen_C]; exact t.isLt) =
              (PlacedGateDesc.toPlacedGate? C.width C.gates[t.1]).get
                (PlacedGateDesc.toPlacedGate?_isSome_of_wf (hC _ (List.getElem_mem t.isLt))) := by
            simp [htoC_eq]
          have hwf_t := hC _ (List.getElem_mem t.isLt)
          let gt : PlacedGate C.width :=
            ⟨A.arity C.gates[t.1].idx, A.gate C.gates[t.1].idx,
              ⟨fun q => ⟨C.gates[t.1].wires[q.1]'(by have := hwf_t.1; omega),
                  hwf_t.2.2 _ (List.getElem_mem _)⟩,
               fun a b hab => by
                 have hval : C.gates[t.1].wires[a.1]'(by have := hwf_t.1; omega) =
                     C.gates[t.1].wires[b.1]'(by have := hwf_t.1; omega) := congrArg Fin.val hab
                 have hfin := (List.nodup_iff_injective_getElem.mp hwf_t.2.1)
                   (a₁ := ⟨a.1, by have := hwf_t.1; omega⟩)
                   (a₂ := ⟨b.1, by have := hwf_t.1; omega⟩) hval
                 exact Fin.ext (congrArg (Fin.val : Fin C.gates[t.1].wires.length → ℕ) hfin)⟩⟩
          have hpg_eq : C.toCircuit[t.1]'(by rw [hlen_C]; exact t.isLt) = gt := by
            have hto : PlacedGateDesc.toPlacedGate? C.width C.gates[t.1] = some gt := by
              classical
              rw [PlacedGateDesc.toPlacedGate?_def]
              rw [dite_eq_left hwf_t]
            rw [hpg]; simp [hto]
          rw [hpg_eq]
          simp only [PlacedGate.matrix, place_apply]
          have hcond_iff :
              (∀ j : Fin C.width, (¬ ∃ i : Fin gt.arity, gt.wires i = j) →
                x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩ j = x t j) ↔
              (∀ j : Fin C.width, j.1 ∉ C.gates[t.1].wires →
                x t j = x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩ j) := by
            have har : gt.arity = A.arity C.gates[t.1].idx := rfl
            constructor
            · intro h j hj
              refine (h j fun ⟨i, hi⟩ => hj ?_).symm
              have hval : C.gates[t.1].wires[i.1]'(by have := hwf_t.1; omega) = j.1 :=
                congrArg Fin.val hi
              rw [← hval]; exact List.getElem_mem _
            · intro h j hj
              refine (h j fun hmem => hj ?_).symm
              obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
              exact ⟨⟨k, by have := hwf_t.1; omega⟩, Fin.ext hget⟩
          rw [mul_ite, mul_zero, if_congr hcond_iff rfl rfl]
          split_ifs
          · exact hd.entry_eq C.gates[t.1].idx _ _
          · rfl
        simp_rw [hstep_mat]
        by_cases hfr : ∀ t : Fin C.gates.length, ∀ j : Fin C.width,
            j.1 ∉ C.gates[t.1].wires →
              x t j = x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩ j
        · have hlhs : (∑ r : Fin C.gates.length → Fin hd.branchBits → Bool,
              if ∀ t : Fin C.gates.length, ∀ j : Fin C.width,
                  j.1 ∉ C.gates[t.1].wires →
                    x t j = x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩ j
              then ∏ t : Fin C.gates.length,
                dyadicTermVal (hd.term C.gates[t.1].idx
                  (fun q => x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩
                    ⟨C.gates[t.1].wires[q.1]'(by
                        have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                     (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                  (fun q => x t
                    ⟨C.gates[t.1].wires[q.1]'(by
                        have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                     (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                  (r t))
              else 0) =
              ∑ r : Fin C.gates.length → Fin hd.branchBits → Bool,
                ∏ t : Fin C.gates.length,
                  dyadicTermVal (hd.term C.gates[t.1].idx
                    (fun q => x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩
                      ⟨C.gates[t.1].wires[q.1]'(by
                          have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                       (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                    (fun q => x t
                      ⟨C.gates[t.1].wires[q.1]'(by
                          have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                       (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                    (r t)) :=
            Finset.sum_congr rfl fun _ _ => by split_ifs; rfl
          rw [hlhs]
          have hprod_fr : ∀ t : Fin C.gates.length,
              (if ∀ j : Fin C.width, j.1 ∉ C.gates[t.1].wires →
                  x t j = x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩ j
               then ∑ r_t : Fin hd.branchBits → Bool,
                 dyadicTermVal (hd.term C.gates[t.1].idx
                    (fun q => x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩
                      ⟨C.gates[t.1].wires[q.1]'(by
                          have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                       (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                    (fun q => x t
                      ⟨C.gates[t.1].wires[q.1]'(by
                          have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                       (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                    r_t)
               else 0) =
              ∑ r_t : Fin hd.branchBits → Bool,
                dyadicTermVal (hd.term C.gates[t.1].idx
                  (fun q => x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩
                    ⟨C.gates[t.1].wires[q.1]'(by
                        have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                     (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                  (fun q => x t
                    ⟨C.gates[t.1].wires[q.1]'(by
                        have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                     (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                  r_t) := fun t => by
            split_ifs with h
            · rfl
            · exact absurd (hfr t) h
          simp_rw [hprod_fr]
          rw [Fintype.prod_sum]
        · have hlhs : (∑ r : Fin C.gates.length → Fin hd.branchBits → Bool,
              if ∀ t : Fin C.gates.length, ∀ j : Fin C.width,
                  j.1 ∉ C.gates[t.1].wires →
                    x t j = x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩ j
              then ∏ t : Fin C.gates.length,
                dyadicTermVal (hd.term C.gates[t.1].idx
                  (fun q => x ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩
                    ⟨C.gates[t.1].wires[q.1]'(by
                        have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                     (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                  (fun q => x t
                    ⟨C.gates[t.1].wires[q.1]'(by
                        have := (hC _ (List.getElem_mem t.isLt)).1; omega),
                     (hC _ (List.getElem_mem t.isLt)).2.2 _ (List.getElem_mem _)⟩)
                  (r t))
              else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by split_ifs; rfl
          rw [hlhs]
          push Not at hfr
          obtain ⟨t, j, hj, hne⟩ := hfr
          exact (Finset.prod_eq_zero (Finset.mem_univ t) (by
            split_ifs with h
            · exact absurd (h j hj) hne
            · rfl)).symm
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      rw [trace_circuit_eq_path_sum C.toCircuit hne_C]
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hlen_C) (Equiv.refl _)) _ _
        fun x => ?_
      refine Fintype.prod_equiv (finCongr hlen_C) _ _ fun t => ?_
      simp [finCongr, hlen_C]
    · -- Match summands under `witnessEquiv`.
      intro w
      have hidx_lt : ∀ {a b : ℕ}, a < C.gates.length → b < C.width + hd.branchBits →
          a * (C.width + hd.branchBits) + b < C.gates.length * (C.width + hd.branchBits) := by
        intro a b ha hb
        have h1 : (a + 1) * (C.width + hd.branchBits) ≤
            C.gates.length * (C.width + hd.branchBits) :=
          Nat.mul_le_mul_right _ ha
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hget_ofFn : ∀ {k : ℕ} (hk : k < C.gates.length * (C.width + hd.branchBits)),
          (List.ofFn w).getD k false = w ⟨k, hk⟩ := fun hk => by
        simp [List.getD_eq_getElem?_getD, hk]
      have hframe_iff :
          (C.gates.zipIdx.all fun gt =>
            (List.range C.width).all fun j =>
              if gt.1.wires.any (fun wire => decide (wire = j)) then true
              else decide ((List.ofFn w).getD (gt.2 * (C.width + hd.branchBits) + j) false =
                (List.ofFn w).getD (((gt.2 + 1) % C.gates.length) *
                  (C.width + hd.branchBits) + j) false)) =
          true ↔
          (∀ t : Fin C.gates.length, ∀ j : Fin C.width,
            j.1 ∉ C.gates[t.1].wires →
              (witnessEquiv C.gates.length C.width hd.branchBits w).1 t j =
                (witnessEquiv C.gates.length C.width hd.branchBits w).1
                  ⟨(t.1 + 1) % C.gates.length, Nat.mod_lt _ hpos_L⟩ j) := by
        simp only [List.all_eq_true, List.mem_zipIdx_iff_getElem?, List.mem_range, witnessEquiv,
          Equiv.coe_fn_mk]
        constructor
        · intro h t j hj
          have h1 := h (C.gates[t.1], t.1) (by simp) j.1 j.isLt
          have hnot : (C.gates[t.1].wires.any fun wire => decide (wire = j.1)) = false := by
            rw [List.any_eq_false]; intro wire hw
            simp only [decide_eq_true_eq]; rintro rfl; exact hj hw
          have hk1 := hidx_lt t.isLt (by omega : j.1 < C.width + hd.branchBits)
          have hk2 := hidx_lt (Nat.mod_lt (t.1 + 1) hpos_L)
            (by omega : j.1 < C.width + hd.branchBits)
          simp only [hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
            hget_ofFn hk1, hget_ofFn hk2] at h1
          exact h1
        · intro h p hp j hj
          have hlt : p.2 < C.gates.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp; cases hp
          have hpe : C.gates[p.2] = p.1 := by
            rw [List.getElem?_eq_getElem hlt] at hp; exact Option.some.inj hp
          by_cases hmem : j ∈ p.1.wires
          · have hany : (p.1.wires.any fun wire => decide (wire = j)) = true :=
              List.any_eq_true.mpr ⟨j, hmem, by simp⟩
            simp [hany]
          · have hnot : (p.1.wires.any fun wire => decide (wire = j)) = false := by
              rw [List.any_eq_false]; intro wire hw
              simp only [decide_eq_true_eq]; rintro rfl; exact hmem hw
            have hk1 := hidx_lt hlt (by omega : j < C.width + hd.branchBits)
            have hk2 := hidx_lt (Nat.mod_lt (p.2 + 1) hpos_L)
              (by omega : j < C.width + hd.branchBits)
            simp only [hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
              hget_ofFn hk1, hget_ofFn hk2]
            exact h ⟨p.2, hlt⟩ ⟨j, hj⟩ (by rwa [hpe])
      rw [if_congr hframe_iff rfl rfl]
      split_ifs with hfr
      · refine Finset.prod_congr rfl fun t _ => ?_
        have hwf_t := hC _ (List.getElem_mem t.isLt)
        congr 1; rw [pathStepTerm_def]; dsimp only; congr 1
        · funext q
          have hq : q.1 < C.gates[t.1].wires.length := by have := hwf_t.1; omega
          have hwq : C.gates[t.1].wires[q.1] < C.width := hwf_t.2.2 _ (List.getElem_mem _)
          have hw_eq : C.gates[t.1].wires.getD q.1 0 = C.gates[t.1].wires[q.1] := by
            simp [List.getD_eq_getElem?_getD, hq]
          have hk := hidx_lt (Nat.mod_lt (t.1 + 1) hpos_L)
            (by omega : C.gates[t.1].wires[q.1] < C.width + hd.branchBits)
          simp only [witnessEquiv, Equiv.coe_fn_mk, hw_eq, hget_ofFn hk]
        · funext q
          have hq : q.1 < C.gates[t.1].wires.length := by have := hwf_t.1; omega
          have hwq : C.gates[t.1].wires[q.1] < C.width := hwf_t.2.2 _ (List.getElem_mem _)
          have hw_eq : C.gates[t.1].wires.getD q.1 0 = C.gates[t.1].wires[q.1] := by
            simp [List.getD_eq_getElem?_getD, hq]
          have hk := hidx_lt t.isLt
            (by omega : C.gates[t.1].wires[q.1] < C.width + hd.branchBits)
          simp only [witnessEquiv, Equiv.coe_fn_mk, hw_eq, hget_ofFn hk]
        · funext q
          have hk : t.1 * (C.width + hd.branchBits) + C.width + q.1 <
              C.gates.length * (C.width + hd.branchBits) := by
            have := hidx_lt t.isLt (by omega : C.width + q.1 < C.width + hd.branchBits)
            omega
          simp only [witnessEquiv, Equiv.coe_fn_mk, hget_ofFn hk]
      · rfl

/-! ### Section 5: Polynomial-Time Computability and Tanaka's `co-NQP` Upper Bound -/

/-- Fixed-length bitstring encoding `(Fin k → Bool) ↪ List Bool` via `List.ofFn`. -/
private def encFinBool (k : ℕ) : (Fin k → Bool) ↪ List Bool :=
  ⟨fun f => List.ofFn f, fun f g h => by
    funext i
    have hget := congrArg (fun l => l.getD i.1 false) h
    simpa [List.getD_eq_getElem?_getD, i.isLt] using hget⟩

private theorem poly_of_encOut_eq {α β β' : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encB' : β' ↪ List Bool}
    {f : α → β} {g : α → β'} (h : ∀ a, encB (f a) = encB' (g a))
    (hg : ComputableInPolyTime g encA encB') : ComputableInPolyTime f encA encB := by
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := hg
  exact ⟨t, s, ht, hs, k, S, hfin, tm, fun a => by rw [h a]; exact htm a⟩

private theorem poly_list_ofFn_bool {γ : Type} {encIn : γ ↪ List Bool}
    (k : ℕ) (f : Fin k → γ → Bool)
    (hf : ∀ i : Fin k, ComputableInPolyTime (f i) encIn encBool) :
    ComputableInPolyTime (fun c => (fun i : Fin k => f i c)) encIn (encFinBool k) := by
  have hbits : ∀ (m : ℕ) (g : Fin m → γ → Bool),
      (∀ i : Fin m, ComputableInPolyTime (g i) encIn encBool) →
      ComputableInPolyTime (fun c => List.ofFn fun i : Fin m => g i c) encIn encBits := by
    intro m
    induction m with
    | zero =>
      intro _ _
      simpa [List.ofFn_zero] using (ComputableInPolyTime.const (encIn := encIn) ([] : List Bool))
    | succ m ih =>
      intro g hg
      have hhead : ComputableInPolyTime (fun c => [g 0 c]) encIn encBits :=
        (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
          (fun b : Bool => [b])).comp (hg 0)
      have htail := ih (fun i => g i.succ) (fun i => hg i.succ)
      have happ := ComputableInPolyTime.bitsAppend hhead htail
      have hEq : (fun c => [g 0 c] ++ List.ofFn fun i : Fin m => g i.succ c) =
          (fun c => List.ofFn fun i : Fin (m + 1) => g i c) := by
        funext c; simp [List.ofFn_succ]
      rwa [hEq] at happ
  exact poly_of_encOut_eq (g := fun c => List.ofFn fun i : Fin k => f i c)
    (encB' := encBits) (fun _ => rfl) (hbits k f hf)

private theorem poly_circuitDesc_toProd (A : FiniteGateSet) :
    ComputableInPolyTime (fun C : CircuitDesc A => (C.width, C.gates))
      (encCircuitDesc A) (encPair encUnary (encList (encPlacedGateDesc A))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_placedGateDesc_toProd (A : FiniteGateSet) :
    ComputableInPolyTime (fun g : PlacedGateDesc A => (g.idx, g.wires))
      (encPlacedGateDesc A) (encPair A.encIndex (encList encUnary)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_circuitDesc_width (A : FiniteGateSet) :
    ComputableInPolyTime (fun C : CircuitDesc A => C.width) (encCircuitDesc A) encUnary :=
  (poly_circuitDesc_toProd A).fst'

private theorem poly_circuitDesc_gates (A : FiniteGateSet) :
    ComputableInPolyTime (fun C : CircuitDesc A => C.gates)
      (encCircuitDesc A) (encList (encPlacedGateDesc A)) :=
  (poly_circuitDesc_toProd A).snd'

private theorem poly_placedGateDesc_idx (A : FiniteGateSet) :
    ComputableInPolyTime (fun g : PlacedGateDesc A => g.idx) (encPlacedGateDesc A) A.encIndex :=
  (poly_placedGateDesc_toProd A).fst'

private theorem poly_placedGateDesc_wires (A : FiniteGateSet) :
    ComputableInPolyTime (fun g : PlacedGateDesc A => g.wires)
      (encPlacedGateDesc A) (encList encUnary) :=
  (poly_placedGateDesc_toProd A).snd'

private theorem poly_wellFormedBool (A : FiniteGateSet) :
    ComputableInPolyTime (fun C : CircuitDesc A => C.wellFormedBool)
      (encCircuitDesc A) encBool := by
  have harity : ComputableInPolyTime (fun g : PlacedGateDesc A => A.arity g.idx)
      (encPlacedGateDesc A) encUnary :=
    ComputableInPolyTime.finite_cases (poly_placedGateDesc_idx A)
      (fun i => ComputableInPolyTime.const (A.arity i))
  have hnodup : ComputableInPolyTime listNodupBool (encList encUnary) encBool := by
    rw [show listNodupBool = _ from funext listNodupBool_def]
    have hzip : ComputableInPolyTime (fun l : List ℕ => l.zipIdx)
        (encList encUnary) (encList (encPair encUnary encUnary)) :=
      ComputableInPolyTime.zipIdx encUnary
    refine ComputableInPolyTime.allWithInput hzip ?_
    refine ComputableInPolyTime.allWithInput
      (hzip.comp (ComputableInPolyTime.fst (encList encUnary) (encPair encUnary encUnary))) ?_
    let encNN := encPair (encPair (encList encUnary) (encPair encUnary encUnary))
      (encPair encUnary encUnary)
    have hp1 : ComputableInPolyTime (fun x : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.2.1)
        encNN encUnary :=
      ComputableInPolyTime.id'.fst'.snd'.fst'
    have hp2 : ComputableInPolyTime (fun x : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.2.2)
        encNN encUnary :=
      ComputableInPolyTime.id'.fst'.snd'.snd'
    have hq1 : ComputableInPolyTime (fun x : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => x.2.1)
        encNN encUnary :=
      ComputableInPolyTime.id'.snd'.fst'
    have hq2 : ComputableInPolyTime (fun x : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => x.2.2)
        encNN encUnary :=
      ComputableInPolyTime.id'.snd'.snd'
    have heq1 : ComputableInPolyTime (fun x : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (x.1.2.1 = x.2.1)) encNN encBool := hp1.decide_eq' hq1
    have hne2 : ComputableInPolyTime (fun x : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (x.1.2.2 ≠ x.2.2)) encNN encBool := by
      have h := ComputableInPolyTime.bool_not.comp (hp2.decide_eq' hq2)
      have hEq : (fun x : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => !decide (x.1.2.2 = x.2.2)) =
          (fun x : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => decide (x.1.2.2 ≠ x.2.2)) := by
        funext x; simp [ne_eq, decide_not]
      dsimp only [Function.comp_def] at h
      rwa [hEq] at h
    exact ComputableInPolyTime.bool_not.comp (heq1.bool_and' hne2)
  refine ComputableInPolyTime.allWithInput (poly_circuitDesc_gates A) ?_
  have hwires : ComputableInPolyTime (fun p : CircuitDesc A × PlacedGateDesc A => p.2.wires)
      (encPair (encCircuitDesc A) (encPlacedGateDesc A)) (encList encUnary) :=
    (poly_placedGateDesc_wires A).comp ComputableInPolyTime.id'.snd'
  have h1 : ComputableInPolyTime (fun p : CircuitDesc A × PlacedGateDesc A =>
      decide (p.2.wires.length = A.arity p.2.idx))
      (encPair (encCircuitDesc A) (encPlacedGateDesc A)) encBool :=
    ((ComputableInPolyTime.length_list encUnary).comp hwires).decide_eq'
      (harity.comp ComputableInPolyTime.id'.snd')
  have h2 : ComputableInPolyTime (fun p : CircuitDesc A × PlacedGateDesc A =>
      listNodupBool p.2.wires)
      (encPair (encCircuitDesc A) (encPlacedGateDesc A)) encBool := hnodup.comp hwires
  have h3 : ComputableInPolyTime (fun p : CircuitDesc A × PlacedGateDesc A =>
      p.2.wires.all fun w => decide (w < p.1.width))
      (encPair (encCircuitDesc A) (encPlacedGateDesc A)) encBool := by
    refine ComputableInPolyTime.allWithInput hwires ?_
    have hw : ComputableInPolyTime (fun q : (CircuitDesc A × PlacedGateDesc A) × ℕ => q.2)
        (encPair (encPair (encCircuitDesc A) (encPlacedGateDesc A)) encUnary) encUnary :=
      ComputableInPolyTime.id'.snd'
    have hwd : ComputableInPolyTime (fun q : (CircuitDesc A × PlacedGateDesc A) × ℕ => q.1.1.width)
        (encPair (encPair (encCircuitDesc A) (encPlacedGateDesc A)) encUnary) encUnary :=
      (poly_circuitDesc_width A).comp ComputableInPolyTime.id'.fst'.fst'
    exact ComputableInPolyTime.unary_lt' hw hwd
  exact (h1.bool_and' h2).bool_and' h3

private theorem poly_dyadicShiftTotal (A : FiniteGateSet) (hd : A.IsExactDyadic) :
    ComputableInPolyTime (dyadicShiftTotal A hd) (encCircuitDesc A) encUnary := by
  have heq : ∀ C : CircuitDesc A,
      dyadicShiftTotal A hd C =
        ∑ i : A.Index, hd.dyadicShift i * C.gates.countP (fun g => decide (g.idx = i)) := by
    intro C
    rw [dyadicShiftTotal_def]
    have hgen : ∀ l : List (PlacedGateDesc A),
        (l.map fun g => hd.dyadicShift g.idx).sum =
          ∑ i : A.Index, hd.dyadicShift i * l.countP (fun g => decide (g.idx = i)) := by
      intro l
      induction l with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        have hsplit : ∑ i : A.Index, hd.dyadicShift i *
            (gs.countP (fun g' => decide (g'.idx = i)) + if decide (g.idx = i) then 1 else 0) =
            (∑ i : A.Index, hd.dyadicShift i * gs.countP (fun g' => decide (g'.idx = i))) +
            ∑ i : A.Index, hd.dyadicShift i * (if decide (g.idx = i) then 1 else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        have hsingle : (∑ i : A.Index, hd.dyadicShift i * (if decide (g.idx = i) then 1 else 0)) =
            hd.dyadicShift g.idx := by
          rw [Finset.sum_eq_single g.idx (fun i _ hi => by simp [hi.symm]) (by simp)]
          simp
        rw [hsplit, hsingle, add_comm]
    exact hgen C.gates
  simp_rw [funext heq]
  have hsum : ∀ s : Finset A.Index,
      ComputableInPolyTime
        (fun C : CircuitDesc A =>
          ∑ i ∈ s, hd.dyadicShift i * C.gates.countP (fun g => decide (g.idx = i)))
        (encCircuitDesc A) encUnary := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using ComputableInPolyTime.const 0
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hcnt : ComputableInPolyTime
          (fun C : CircuitDesc A => C.gates.countP (fun g => decide (g.idx = i)))
          (encCircuitDesc A) encUnary :=
        ComputableInPolyTime.countPWithInput (poly_circuitDesc_gates A)
          (((poly_placedGateDesc_idx A).comp ComputableInPolyTime.id'.snd').decide_eq'
            (ComputableInPolyTime.const i))
      have hterm : ComputableInPolyTime
          (fun C : CircuitDesc A =>
            hd.dyadicShift i * C.gates.countP (fun g => decide (g.idx = i)))
          (encCircuitDesc A) encUnary :=
        ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const (hd.dyadicShift i)).prod hcnt)
      exact ComputableInPolyTime.unary_add.comp (hterm.prod ih)
  exact hsum Finset.univ

private theorem poly_pathWitnessLen (A : FiniteGateSet) (hd : A.IsExactDyadic) :
    ComputableInPolyTime (pathWitnessLen A hd) (encCircuitDesc A) encUnary := by
  rw [show pathWitnessLen A hd = _ from funext (pathWitnessLen_def A hd)]
  have hemp : ComputableInPolyTime (fun C : CircuitDesc A => C.gates.isEmpty)
      (encCircuitDesc A) encBool :=
    (ComputableInPolyTime.listIsEmpty' (encPlacedGateDesc A)).comp (poly_circuitDesc_gates A)
  have hlen : ComputableInPolyTime (fun C : CircuitDesc A => C.gates.length)
      (encCircuitDesc A) encUnary :=
    (ComputableInPolyTime.length_list (encPlacedGateDesc A)).comp (poly_circuitDesc_gates A)
  have hstride : ComputableInPolyTime (fun C : CircuitDesc A => C.width + hd.branchBits)
      (encCircuitDesc A) encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((poly_circuitDesc_width A).prod (ComputableInPolyTime.const hd.branchBits))
  exact hemp.ite (poly_circuitDesc_width A)
    (ComputableInPolyTime.unary_mul.comp (hlen.prod hstride))

private theorem poly_pathStepPred (A : FiniteGateSet) (hd : A.IsExactDyadic)
    (pred : Option (Bool × Fin 4) → Bool) :
    ComputableInPolyTime
      (fun p : (CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ) =>
        pred (pathStepTerm A hd p.1.1 p.1.2 p.2.1 p.2.2))
      (encPair (encPair (encCircuitDesc A) encBits)
        (encPair (encPlacedGateDesc A) encUnary)) encBool := by
  let PType := (CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ)
  let encP := encPair (encPair (encCircuitDesc A) encBits)
    (encPair (encPlacedGateDesc A) encUnary)
  have hC : ComputableInPolyTime (fun p : PType => p.1.1) encP (encCircuitDesc A) :=
    ComputableInPolyTime.id'.fst'.fst'
  have hw : ComputableInPolyTime (fun p : PType => p.1.2) encP encBits :=
    ComputableInPolyTime.id'.fst'.snd'
  have hg : ComputableInPolyTime (fun p : PType => p.2.1) encP (encPlacedGateDesc A) :=
    ComputableInPolyTime.id'.snd'.fst'
  have ht : ComputableInPolyTime (fun p : PType => p.2.2) encP encUnary :=
    ComputableInPolyTime.id'.snd'.snd'
  have hwidth : ComputableInPolyTime (fun p : PType => p.1.1.width) encP encUnary :=
    (poly_circuitDesc_width A).comp hC
  have hL : ComputableInPolyTime (fun p : PType => p.1.1.gates.length) encP encUnary :=
    (ComputableInPolyTime.length_list (encPlacedGateDesc A)).comp
      ((poly_circuitDesc_gates A).comp hC)
  have hstride : ComputableInPolyTime (fun p : PType => p.1.1.width + hd.branchBits)
      encP encUnary :=
    ComputableInPolyTime.unary_add.comp (hwidth.prod (ComputableInPolyTime.const hd.branchBits))
  have hbaseU : ComputableInPolyTime (fun p : PType => p.2.2 * (p.1.1.width + hd.branchBits))
      encP encUnary := ComputableInPolyTime.unary_mul.comp (ht.prod hstride)
  have hbaseV : ComputableInPolyTime
      (fun p : PType => ((p.2.2 + 1) % p.1.1.gates.length) * (p.1.1.width + hd.branchBits))
      encP encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_mod'
        (ComputableInPolyTime.unary_add.comp (ht.prod (ComputableInPolyTime.const 1))) hL).prod
        hstride)
  have hwires : ComputableInPolyTime (fun p : PType => p.2.1.wires) encP (encList encUnary) :=
    (poly_placedGateDesc_wires A).comp hg
  have hidx : ComputableInPolyTime (fun p : PType => p.2.1.idx) encP A.encIndex :=
    (poly_placedGateDesc_idx A).comp hg
  have hr : ComputableInPolyTime
      (fun p : PType =>
        (fun q : Fin hd.branchBits =>
          p.1.2.getD (p.2.2 * (p.1.1.width + hd.branchBits) + p.1.1.width + q.1) false))
      encP (encFinBool hd.branchBits) :=
    poly_list_ofFn_bool hd.branchBits _ fun q =>
      ComputableInPolyTime.bitsGetDWithInput hw
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp (hbaseU.prod hwidth)).prod
            (ComputableInPolyTime.const q.1))) false
  let branch : A.Index → PType → Bool := fun i p =>
    let u : Fin (A.arity i) → Bool := fun q =>
      p.1.2.getD (p.2.2 * (p.1.1.width + hd.branchBits) + p.2.1.wires.getD q.1 0) false
    let v : Fin (A.arity i) → Bool := fun q =>
      p.1.2.getD (((p.2.2 + 1) % p.1.1.gates.length) * (p.1.1.width + hd.branchBits) +
        p.2.1.wires.getD q.1 0) false
    let r : Fin hd.branchBits → Bool := fun q =>
      p.1.2.getD (p.2.2 * (p.1.1.width + hd.branchBits) + p.1.1.width + q.1) false
    pred (hd.term i v u r)
  have hdispatch : ComputableInPolyTime (fun p : PType => branch p.2.1.idx p) encP encBool := by
    refine ComputableInPolyTime.finite_cases (branch := branch) hidx fun i => ?_
    have hu : ComputableInPolyTime
        (fun p : PType =>
          (fun q : Fin (A.arity i) =>
            p.1.2.getD (p.2.2 * (p.1.1.width + hd.branchBits) + p.2.1.wires.getD q.1 0) false))
        encP (encFinBool (A.arity i)) :=
      poly_list_ofFn_bool (A.arity i) _ fun q =>
        ComputableInPolyTime.bitsGetDWithInput hw
          (ComputableInPolyTime.unary_add.comp
            (hbaseU.prod (ComputableInPolyTime.listGetDWithInput hwires
              (ComputableInPolyTime.const q.1) 0))) false
    have hv : ComputableInPolyTime
        (fun p : PType =>
          (fun q : Fin (A.arity i) =>
            p.1.2.getD (((p.2.2 + 1) % p.1.1.gates.length) * (p.1.1.width + hd.branchBits) +
              p.2.1.wires.getD q.1 0) false))
        encP (encFinBool (A.arity i)) :=
      poly_list_ofFn_bool (A.arity i) _ fun q =>
        ComputableInPolyTime.bitsGetDWithInput hw
          (ComputableInPolyTime.unary_add.comp
            (hbaseV.prod (ComputableInPolyTime.listGetDWithInput hwires
              (ComputableInPolyTime.const q.1) 0))) false
    refine ComputableInPolyTime.finite_cases (branch := fun v p =>
      pred (hd.term i v
        (fun q => p.1.2.getD (p.2.2 * (p.1.1.width + hd.branchBits) + p.2.1.wires.getD q.1 0) false)
        (fun q => p.1.2.getD (p.2.2 * (p.1.1.width + hd.branchBits) + p.1.1.width + q.1) false)))
      hv fun v =>
      ComputableInPolyTime.finite_cases (branch := fun u p =>
        pred (hd.term i v u
          (fun q => p.1.2.getD (p.2.2 * (p.1.1.width + hd.branchBits) + p.1.1.width + q.1) false)))
        hu fun u =>
        ComputableInPolyTime.finite_cases (branch := fun r _ => pred (hd.term i v u r)) hr fun r =>
          ComputableInPolyTime.const (pred (hd.term i v u r))
  exact hdispatch

private theorem poly_pathVerifier (A : FiniteGateSet) (hd : A.IsExactDyadic)
    (sign : Bool) (rem : Fin 4) :
    ComputableInPolyTime (pathVerifier A hd sign rem)
      (encPair (encCircuitDesc A) encBits) encBool := by
  let encIn := encPair (encCircuitDesc A) encBits
  have hC : ComputableInPolyTime (fun p : CircuitDesc A × List Bool => p.1)
      encIn (encCircuitDesc A) := ComputableInPolyTime.id'.fst'
  have hemp : ComputableInPolyTime (fun p : CircuitDesc A × List Bool => p.1.gates.isEmpty)
      encIn encBool :=
    (ComputableInPolyTime.listIsEmpty' (encPlacedGateDesc A)).comp
      ((poly_circuitDesc_gates A).comp hC)
  have hzip : ComputableInPolyTime (fun p : CircuitDesc A × List Bool => p.1.gates.zipIdx)
      encIn (encList (encPair (encPlacedGateDesc A) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encPlacedGateDesc A)).comp ((poly_circuitDesc_gates A).comp hC)
  have hframe : ComputableInPolyTime (fun p : CircuitDesc A × List Bool =>
      p.1.gates.zipIdx.all fun gt =>
        (List.range p.1.width).all fun j =>
          if gt.1.wires.any (fun wire => decide (wire = j)) then true
          else decide (p.2.getD (gt.2 * (p.1.width + hd.branchBits) + j) false =
            p.2.getD (((gt.2 + 1) % p.1.gates.length) * (p.1.width + hd.branchBits) + j) false))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput hzip ?_
    let enc1 := encPair encIn (encPair (encPlacedGateDesc A) encUnary)
    have hrange : ComputableInPolyTime
        (fun x : (CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ) => List.range x.1.1.width)
        enc1 (encList encUnary) :=
      ComputableInPolyTime.range.comp
        ((poly_circuitDesc_width A).comp ComputableInPolyTime.id'.fst'.fst')
    refine ComputableInPolyTime.allWithInput hrange ?_
    let enc2 := encPair enc1 encUnary
    have hC2 : ComputableInPolyTime
        (fun y : ((CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ)) × ℕ => y.1.1.1)
        enc2 (encCircuitDesc A) := ComputableInPolyTime.id'.fst'.fst'.fst'
    have hw2 : ComputableInPolyTime
        (fun y : ((CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ)) × ℕ => y.1.1.2)
        enc2 encBits := ComputableInPolyTime.id'.fst'.fst'.snd'
    have hg2 : ComputableInPolyTime
        (fun y : ((CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ)) × ℕ => y.1.2.1)
        enc2 (encPlacedGateDesc A) := ComputableInPolyTime.id'.fst'.snd'.fst'
    have ht2 : ComputableInPolyTime
        (fun y : ((CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ)) × ℕ => y.1.2.2)
        enc2 encUnary := ComputableInPolyTime.id'.fst'.snd'.snd'
    have hj2 : ComputableInPolyTime
        (fun y : ((CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ)) × ℕ => y.2)
        enc2 encUnary := ComputableInPolyTime.id'.snd'
    have hany : ComputableInPolyTime
        (fun y : ((CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ)) × ℕ =>
          y.1.2.1.wires.any fun wire => decide (wire = y.2)) enc2 encBool := by
      refine ComputableInPolyTime.anyWithInput ((poly_placedGateDesc_wires A).comp hg2) ?_
      exact ComputableInPolyTime.id'.snd'.decide_eq' (hj2.comp ComputableInPolyTime.id'.fst')
    have hstride2 : ComputableInPolyTime
        (fun y : ((CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ)) × ℕ =>
          y.1.1.1.width + hd.branchBits) enc2 encUnary :=
      ComputableInPolyTime.unary_add.comp
        (((poly_circuitDesc_width A).comp hC2).prod (ComputableInPolyTime.const hd.branchBits))
    have hL2 : ComputableInPolyTime
        (fun y : ((CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ)) × ℕ =>
          y.1.1.1.gates.length) enc2 encUnary :=
      (ComputableInPolyTime.length_list (encPlacedGateDesc A)).comp
        ((poly_circuitDesc_gates A).comp hC2)
    have hbitU : ComputableInPolyTime
        (fun y : ((CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ)) × ℕ =>
          y.1.1.2.getD (y.1.2.2 * (y.1.1.1.width + hd.branchBits) + y.2) false) enc2 encBool :=
      ComputableInPolyTime.bitsGetDWithInput hw2
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp (ht2.prod hstride2)).prod hj2)) false
    have hbitV : ComputableInPolyTime
        (fun y : ((CircuitDesc A × List Bool) × (PlacedGateDesc A × ℕ)) × ℕ =>
          y.1.1.2.getD (((y.1.2.2 + 1) % y.1.1.1.gates.length) *
            (y.1.1.1.width + hd.branchBits) + y.2) false) enc2 encBool :=
      ComputableInPolyTime.bitsGetDWithInput hw2
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.unary_mod'
              (ComputableInPolyTime.unary_add.comp (ht2.prod (ComputableInPolyTime.const 1)))
              hL2).prod hstride2)).prod hj2)) false
    exact hany.ite (ComputableInPolyTime.const true) (hbitU.decide_eq' hbitV)
  have hallSome : ComputableInPolyTime (fun p : CircuitDesc A × List Bool =>
      p.1.gates.zipIdx.all fun gt => (pathStepTerm A hd p.1 p.2 gt.1 gt.2).isSome)
      encIn encBool :=
    ComputableInPolyTime.allWithInput hzip (poly_pathStepPred A hd Option.isSome)
  let sPred : Option (Bool × Fin 4) → Bool
    | some (true, _) => true | _ => false
  let ePred (k : ℕ) : Option (Bool × Fin 4) → Bool
    | some (_, e) => decide (e.1 = k) | _ => false
  have hsCount : ComputableInPolyTime (fun p : CircuitDesc A × List Bool =>
      p.1.gates.zipIdx.countP fun gt => sPred (pathStepTerm A hd p.1 p.2 gt.1 gt.2))
      encIn encUnary :=
    ComputableInPolyTime.countPWithInput hzip (poly_pathStepPred A hd sPred)
  have he (k : ℕ) : ComputableInPolyTime (fun p : CircuitDesc A × List Bool =>
      p.1.gates.zipIdx.countP fun gt => ePred k (pathStepTerm A hd p.1 p.2 gt.1 gt.2))
      encIn encUnary :=
    ComputableInPolyTime.countPWithInput hzip (poly_pathStepPred A hd (ePred k))
  let eSumFn (p : CircuitDesc A × List Bool) : ℕ :=
    (p.1.gates.zipIdx.countP fun gt => ePred 1 (pathStepTerm A hd p.1 p.2 gt.1 gt.2)) +
    2 * (p.1.gates.zipIdx.countP fun gt => ePred 2 (pathStepTerm A hd p.1 p.2 gt.1 gt.2)) +
    3 * (p.1.gates.zipIdx.countP fun gt => ePred 3 (pathStepTerm A hd p.1 p.2 gt.1 gt.2))
  have heSum : ComputableInPolyTime eSumFn encIn encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((he 1).prod (ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 2).prod (he 2))))).prod
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod (he 3))))
  have htotSign : ComputableInPolyTime (fun p : CircuitDesc A × List Bool =>
      decide (((p.1.gates.zipIdx.countP fun gt => sPred (pathStepTerm A hd p.1 p.2 gt.1 gt.2)) +
        (eSumFn p % 8) / 4) % 2 = 1)) encIn encBool :=
    (ComputableInPolyTime.unary_mod'
      (ComputableInPolyTime.unary_add.comp
        (hsCount.prod (ComputableInPolyTime.unary_div'
          (ComputableInPolyTime.unary_mod' heSum (ComputableInPolyTime.const 8))
          (ComputableInPolyTime.const 4))))
      (ComputableInPolyTime.const 2)).decide_eq' (ComputableInPolyTime.const 1)
  have htotRem : ComputableInPolyTime (fun p : CircuitDesc A × List Bool =>
      decide (eSumFn p % 4 = rem.1)) encIn encBool :=
    (ComputableInPolyTime.unary_mod' heSum (ComputableInPolyTime.const 4)).decide_eq'
      (ComputableInPolyTime.const rem.1)
  exact hemp.ite (ComputableInPolyTime.const ((!sign) && decide (rem.1 = 0)))
    (((hframe.bool_and' hallSome).bool_and'
      (htotSign.decide_eq' (ComputableInPolyTime.const sign))).bool_and' htotRem)

private theorem pathCoeff_mem_GapP (A : FiniteGateSet) (hd : A.IsExactDyadic) (rem : Fin 4) :
    pathCoeff A hd rem ∈ GapP (encCircuitDesc A) := by
  have hpos : (fun C => acceptCount (pathVerifier A hd false rem) C (pathWitnessLen A hd C)) ∈
      SharpP (encCircuitDesc A) :=
    mem_SharpP_of_polyTime_length (poly_pathVerifier A hd false rem) (poly_pathWitnessLen A hd)
  have hneg : (fun C => acceptCount (pathVerifier A hd true rem) C (pathWitnessLen A hd C)) ∈
      SharpP (encCircuitDesc A) :=
    mem_SharpP_of_polyTime_length (poly_pathVerifier A hd true rem) (poly_pathWitnessLen A hd)
  exact GapP.sub_mem' (SharpP.natCast_mem_GapP hpos) (SharpP.natCast_mem_GapP hneg)

/-- Tanaka (2010) `co-NQP` upper bound: for any finite exact dyadic gate set `A` over
`ℤ[1/2, e^{iπ/4}]`, exact quantum circuit identity testing up to global phase lies in
`co-NQP = C=P`. -/
theorem isIdentityLang_mem_coNQP (A : FiniteGateSet) (hd : A.IsExactDyadic) :
    IsIdentityLang A ∈ coNQP (encCircuitDesc A) := by
  rw [coNQP_eq_CeqP]
  let T0 := pathCoeff A hd 0
  let T1 := pathCoeff A hd 1
  let T2 := pathCoeff A hd 2
  let T3 := pathCoeff A hd 3
  have hT0 : T0 ∈ GapP (encCircuitDesc A) := pathCoeff_mem_GapP A hd 0
  have hT1 : T1 ∈ GapP (encCircuitDesc A) := pathCoeff_mem_GapP A hd 1
  have hT2 : T2 ∈ GapP (encCircuitDesc A) := pathCoeff_mem_GapP A hd 2
  have hT3 : T3 ∈ GapP (encCircuitDesc A) := pathCoeff_mem_GapP A hd 3
  have hTarget : (fun C : CircuitDesc A => ((2 : ℤ) ^ (2 * dyadicShiftTotal A hd C + 2 * C.width)))
      ∈ GapP (encCircuitDesc A) := by
    have hExp : ComputableInPolyTime
        (fun C : CircuitDesc A => 2 * dyadicShiftTotal A hd C + 2 * C.width)
        (encCircuitDesc A) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 2).prod (poly_dyadicShiftTotal A hd))).prod
          (ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const 2).prod (poly_circuitDesc_width A))))
    have hSharp : (fun C : CircuitDesc A => 2 ^ (2 * dyadicShiftTotal A hd C + 2 * C.width)) ∈
        SharpP (encCircuitDesc A) := by
      have hV : ComputableInPolyTime (fun _ : CircuitDesc A × List Bool => true)
          (encPair (encCircuitDesc A) encBits) encBool := ComputableInPolyTime.const true
      have hacc : (fun C : CircuitDesc A =>
          acceptCount (fun _ : CircuitDesc A × List Bool => true) C
            (2 * dyadicShiftTotal A hd C + 2 * C.width)) =
          (fun C : CircuitDesc A => 2 ^ (2 * dyadicShiftTotal A hd C + 2 * C.width)) :=
        funext fun C => acceptCount_true C _
      rw [← hacc]
      exact mem_SharpP_of_polyTime_length hV hExp
    have hcast : (fun C : CircuitDesc A =>
        ((2 ^ (2 * dyadicShiftTotal A hd C + 2 * C.width) : ℕ) : ℤ)) =
        (fun C : CircuitDesc A => (2 : ℤ) ^ (2 * dyadicShiftTotal A hd C + 2 * C.width)) := by
      funext C; simp
    rw [← hcast]
    exact SharpP.natCast_mem_GapP hSharp
  let fA : CircuitDesc A → ℤ := fun C =>
    T0 C ^ 2 + T1 C ^ 2 + T2 C ^ 2 + T3 C ^ 2 -
      (2 : ℤ) ^ (2 * dyadicShiftTotal A hd C + 2 * C.width)
  let fB : CircuitDesc A → ℤ := fun C =>
    T0 C * T1 C + T1 C * T2 C + T2 C * T3 C - T3 C * T0 C
  have hfA : fA ∈ GapP (encCircuitDesc A) :=
    GapP.sub_mem'
      (GapP.add_mem (GapP.add_mem (GapP.add_mem (GapP.pow_mem hT0 2) (GapP.pow_mem hT1 2))
        (GapP.pow_mem hT2 2)) (GapP.pow_mem hT3 2))
      hTarget
  have hfB : fB ∈ GapP (encCircuitDesc A) :=
    GapP.sub_mem'
      (GapP.add_mem (GapP.add_mem (GapP.mul_mem hT0 hT1) (GapP.mul_mem hT1 hT2))
        (GapP.mul_mem hT2 hT3))
      (GapP.mul_mem hT3 hT0)
  have hwf_mem : {C : CircuitDesc A | C.WellFormed} ∈ CeqP (encCircuitDesc A) := by
    rw [mem_CeqP]
    let V : CircuitDesc A × List Bool → Bool := fun p => !p.1.wellFormedBool
    have hV : ComputableInPolyTime V (encPair (encCircuitDesc A) encBits) encBool :=
      ComputableInPolyTime.bool_not.comp
        ((poly_wellFormedBool A).comp ComputableInPolyTime.id'.fst')
    have hSharp : (fun C : CircuitDesc A => acceptCount V C 0) ∈ SharpP (encCircuitDesc A) :=
      mem_SharpP_of_polyTime_length hV (ComputableInPolyTime.const 0)
    refine ⟨fun C => (acceptCount V C 0 : ℤ), SharpP.natCast_mem_GapP hSharp, fun C => ?_⟩
    simp only [Set.mem_ofPred_eq, Int.natCast_eq_zero, ← CircuitDesc.wellFormedBool_eq_true_iff,
      acceptCount_zero, V]
    cases C.wellFormedBool <;> simp
  have hA_mem : {C : CircuitDesc A | fA C = 0} ∈ CeqP (encCircuitDesc A) :=
    mem_CeqP.mpr ⟨fA, hfA, fun _ => Iff.rfl⟩
  have hB_mem : {C : CircuitDesc A | fB C = 0} ∈ CeqP (encCircuitDesc A) :=
    mem_CeqP.mpr ⟨fB, hfB, fun _ => Iff.rfl⟩
  have heq : IsIdentityLang A =
      {C : CircuitDesc A | C.WellFormed} ∩
        ({C : CircuitDesc A | fA C = 0} ∩ {C : CircuitDesc A | fB C = 0}) := by
    ext C
    simp only [mem_IsIdentityLang_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hC, hid⟩
      refine ⟨hC, ?_⟩
      have hnorm : ‖Matrix.trace C.toCircuit.matrix.1‖ ^ 2 = (2 : ℝ) ^ (2 * C.width) :=
        (isIdentityCircuit_iff_normSq_trace_eq C.toCircuit).mp hid
      have hscaled : ‖(2 : ℂ) ^ dyadicShiftTotal A hd C * Matrix.trace C.toCircuit.matrix.1‖ ^ 2 =
          (((2 : ℤ) ^ (2 * dyadicShiftTotal A hd C + 2 * C.width) : ℤ) : ℝ) := by
        rw [norm_mul, mul_pow, norm_pow, Complex.norm_ofNat, ← pow_mul, mul_comm _ 2, hnorm,
          ← pow_add]
        push_cast; rfl
      rw [dyadic_trace_eq A hd hC] at hscaled
      have hsum4 : (∑ j : Fin 4, (pathCoeff A hd j C : ℂ) * omega8 ^ j.1) =
          (T0 C : ℂ) + T1 C * omega8 + T2 C * omega8 ^ 2 + T3 C * omega8 ^ 3 := by
        simp [Fin.sum_univ_four, T0, T1, T2, T3]
      rw [hsum4, normSq_cyclotomic8] at hscaled
      obtain ⟨hAeq, hBeq⟩ := (int_add_int_mul_sqrt_two_eq_iff _ _ _).mp hscaled
      exact ⟨sub_eq_zero.mpr hAeq, hBeq⟩
    · rintro ⟨hC, hA0, hB0⟩
      refine ⟨hC, (isIdentityCircuit_iff_normSq_trace_eq C.toCircuit).mpr ?_⟩
      have hAeq : T0 C ^ 2 + T1 C ^ 2 + T2 C ^ 2 + T3 C ^ 2 =
          (2 : ℤ) ^ (2 * dyadicShiftTotal A hd C + 2 * C.width) := sub_eq_zero.mp hA0
      have hscaled : ‖(2 : ℂ) ^ dyadicShiftTotal A hd C * Matrix.trace C.toCircuit.matrix.1‖ ^ 2 =
          (((2 : ℤ) ^ (2 * dyadicShiftTotal A hd C + 2 * C.width) : ℤ) : ℝ) := by
        rw [dyadic_trace_eq A hd hC]
        have hsum4 : (∑ j : Fin 4, (pathCoeff A hd j C : ℂ) * omega8 ^ j.1) =
            (T0 C : ℂ) + T1 C * omega8 + T2 C * omega8 ^ 2 + T3 C * omega8 ^ 3 := by
          simp [Fin.sum_univ_four, T0, T1, T2, T3]
        rw [hsum4, normSq_cyclotomic8]
        exact (int_add_int_mul_sqrt_two_eq_iff _ _ _).mpr ⟨hAeq, hB0⟩
      rw [norm_mul, mul_pow, norm_pow, Complex.norm_ofNat, ← pow_mul, mul_comm _ 2] at hscaled
      push_cast at hscaled
      rw [pow_add] at hscaled
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * dyadicShiftTotal A hd C) := by positivity
      exact mul_left_cancel₀ (ne_of_gt hpos) hscaled
  rw [heq]
  exact inter_mem_CeqP hwf_mem (inter_mem_CeqP hA_mem hB_mem)

end Papers.arxiv_2510_16420
