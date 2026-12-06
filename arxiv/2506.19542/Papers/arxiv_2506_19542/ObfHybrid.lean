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

public import Papers.arxiv_2506_19542.ObfFeed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Slot-Insertion Adversaries and Multi-Copy iO Security

This module constructs the classical and quantum hybrid-slot insertion adversaries
(`ClassicalEncObf.exists_slotAdversary`, `QuantumEncObf.exists_slotAdversary`) and proves
multi-copy indistinguishability (`ObfScheme.multiCopy_indistinguishable`) for any `(X, Y, Z)`-iO
scheme (`def:qiO`, `def:variant_qiO`), as used in the hybrid arguments of `thm:main` and `lem:diO`.

## Main definitions

* `SlotParams`, `encSlotParams`: canonical tuple `(lam, (C₀, (C₁, (ℓ, (idx, z)))))` and its
  framed bit-string encoding for hybrid-slot reductions.

## Main results

* `ClassicalEncObf.exists_slotAdversary`: uniform `ClassicalQPT` reduction inserting a challenge
  classical obfuscation into slot `idx` of an `ℓ`-copy hybrid tuple.
* `QuantumEncObf.exists_slotAdversary`: uniform `QuantumInputQPT` reduction inserting a challenge
  quantum obfuscation state into slot `idx` of an `ℓ`-copy hybrid tensor state.
* `ObfScheme.multiCopy_indistinguishable`: any `(X, Y, Z)`-iO is indistinguishable across any
  polynomial number `ℓ(λ)` of independent obfuscations of same-size functionally equivalent
  circuits.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Quantum Cslib.Probability Cslib.Crypto
open Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-! ### Hybrid-Slot Parameters -/

/-- Classical parameter tuple `(lam, (C₀, (C₁, (ℓ, (idx, z)))))` for `ℓ`-copy hybrid-slot
reductions. -/
abbrev SlotParams : Type :=
  ℕ × (BoolCircuit × (BoolCircuit × (ℕ × (ℕ × List Bool))))

/-- Framed bit-string encoding of `SlotParams`. -/
@[expose] def encSlotParams : SlotParams ↪ List Bool :=
  encPair encUnary (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1)
    (encPair encUnary (encPair encUnary encBits))))

/-- Encoding formula for `encSlotParams`. -/
theorem encSlotParams_apply (p : SlotParams) :
    encSlotParams p = encPair encUnary (encPair (Boolean.encCircuit 1)
      (encPair (Boolean.encCircuit 1) (encPair encUnary (encPair encUnary encBits)))) p := rfl

/-! ### Classical-Encoding Slot Adversary -/

/-- `Fin.snoc` recursion for a general product distribution `PMF.piFin`. -/
theorem pmf_pi_succ {α : Type*} {k : ℕ} (F : Fin (k + 1) → PMF α) :
    PMF.piFin F = (PMF.piFin (fun i : Fin k => F i.castSucc)).bind
      (fun v => (F (Fin.last k)).map (fun y => Fin.snoc (α := fun _ => α) v y)) := by
  classical
  ext w
  rw [PMF.piFin_apply, PMF.bind_apply]
  simp_rw [PMF.piFin_apply]
  let v₀ : Fin k → α := fun i => w i.castSucc
  have hsnoc_eq (v : Fin k → α) (y : α) :
      w = Fin.snoc (α := fun _ => α) v y ↔ v = v₀ ∧ y = w (Fin.last k) := by
    constructor
    · intro hw
      refine ⟨funext fun i => ?_, ?_⟩
      · have := congrFun hw i.castSucc
        simpa [v₀, Fin.snoc_castSucc] using this.symm
      · have := congrFun hw (Fin.last k)
        simpa [Fin.snoc_last] using this.symm
    · rintro ⟨rfl, rfl⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last]
      · simp [v₀, Fin.snoc_castSucc]
  have hinner (v : Fin k → α) :
      ((F (Fin.last k)).map (fun y => Fin.snoc (α := fun _ => α) v y)) w =
      if v = v₀ then F (Fin.last k) (w (Fin.last k)) else 0 := by
    rw [PMF.map_apply]
    by_cases hv : v = v₀
    · subst hv
      rw [ite_eq_left rfl, tsum_eq_single (w (Fin.last k))]
      · rw [ite_eq_left ((hsnoc_eq v₀ _).mpr ⟨rfl, rfl⟩)]
      · intro y hy
        rw [ite_eq_right (fun h => hy ((hsnoc_eq v₀ y).mp h).2)]
    · rw [ite_eq_right hv, tsum_eq_zero_iff]
      intro y
      rw [ite_eq_right (fun h => hv ((hsnoc_eq v y).mp h).1)]
  simp_rw [hinner]
  rw [tsum_eq_single v₀ (fun v hv => by rw [ite_eq_right hv, mul_zero]), ite_eq_left rfl,
    Fin.prod_univ_castSucc]

/-- Slot-insertion `ClassicalQPT` reduction for `ClassicalEncObf`: given a distinguisher
`A : ClassicalQPT` expecting `(lam, (obfs, z))`, builds a uniform `ClassicalQPT` taking
`(obfStar, (lam, (C₀, (C₁, (ℓ, (idx, z))))))` that generates `idx` copies of `O.obf(lam, C₀)`,
inserts `obfStar` at slot `idx`, generates `ℓ - 1 - idx` copies of `O.obf(lam, C₁)`, and calls
`A`. -/
theorem ClassicalEncObf.exists_slotAdversary {X Y : Mode} (O : ClassicalEncObf X Y)
    (A : ClassicalQPT) :
    ∃ S : ClassicalQPT,
      ∀ (lam : ℕ) (obfStar : List Bool) (C₀ C₁ : BoolCircuit) (ℓ idx : ℕ) (z : List Bool),
        idx < ℓ →
        S.eval (encPair encBits encSlotParams (obfStar, (lam, (C₀, (C₁, (ℓ, (idx, z))))))) =
        ((PMF.piFin (fun j : Fin ℓ =>
          if j.val < idx then O.obfEval lam C₀
          else if j.val = idx then PMF.pure obfStar
          else O.obfEval lam C₁)).bind fun v =>
            A.eval (encPair encUnary (encPair (encList encBits) encBits)
              (lam, (List.ofFn v, z)))) := by
  let E := encPair encBits encSlotParams
  obtain ⟨cO, dO, hpbO⟩ := exists_poly_bound O.polyTime_obfWidth
  obtain ⟨cL, dL, hlenO⟩ := O.obfOraclePPT.length_le
  obtain ⟨cA, dA, hpbA⟩ := exists_poly_bound A.polyTime_width
  let elemB (L : ℕ) : ℕ := L + cL * (L + 1) ^ dL
  let listB (L : ℕ) : ℕ := L * (2 * elemB L + 3)
  let W (L : ℕ) : ℕ :=
    max (cO * (2 * (2 * L + 1 + L) + 1 + L + 1) ^ dO)
      (cA * (2 * L + 1 + (2 * listB L + 1 + L) + 1) ^ dA)
  have hW : ComputableInPolyTime W encUnary encUnary := by
    have hL := ComputableInPolyTime.id' (encIn := encUnary)
    have helem : ComputableInPolyTime elemB encUnary encUnary :=
      hL.unary_add' ((ComputableInPolyTime.const cL).unary_mul'
        ((ComputableInPolyTime.unary_pow dL).comp (hL.unary_add' (.const 1))))
    have hlist : ComputableInPolyTime listB encUnary encUnary :=
      hL.unary_mul' (((ComputableInPolyTime.const 2).unary_mul' helem).unary_add' (.const 3))
    have h1 := (ComputableInPolyTime.const cO).unary_mul'
      ((ComputableInPolyTime.unary_pow dO).comp
        (((((ComputableInPolyTime.const 2).unary_mul'
          ((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
            hL)).unary_add' (.const 1)).unary_add' hL).unary_add' (.const 1)))
    have h2 := (ComputableInPolyTime.const cA).unary_mul'
      ((ComputableInPolyTime.unary_pow dA).comp
        (((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
          ((((ComputableInPolyTime.const 2).unary_mul' hlist).unary_add' (.const 1)).unary_add'
            hL)).unary_add' (.const 1)))
    exact ComputableInPolyTime.unary_max.comp (h1.prod h2)
  let step (p : List Bool × SlotParams) (acc : List (List Bool)) :
      WordOracleComp DeviceOp (List (List Bool)) :=
    let obfStar := p.1
    let lam := p.2.1
    let C₀ := p.2.2.1
    let C₁ := p.2.2.2.1
    let idx := p.2.2.2.2.2.1
    let M := W (E p).length
    if acc.length < idx then
      shiftProgram 0 (O.obfWidth lam C₀.1 C₀.2.size) (O.obfProgram (lam, C₀)) >>= fun y =>
        (fun _ => acc ++ [y]) <$> resetRange 0 M
    else if acc.length == idx then
      pure (acc ++ [obfStar])
    else
      shiftProgram 0 (O.obfWidth lam C₁.1 C₁.2.size) (O.obfProgram (lam, C₁)) >>= fun y =>
        (fun _ => acc ++ [y]) <$> resetRange 0 M
  let prog (p : List Bool × SlotParams) : WordOracleComp DeviceOp (List Bool) := do
    let obfs ← OracleComp.iterate p.2.2.2.2.1 (step p) []
    let inp := encPair encUnary (encPair (encList encBits) encBits)
      (p.2.1, (obfs, p.2.2.2.2.2.2))
    shiftProgram 0 (A.width inp.length) (A.program inp)
  have hprog : IsOraclePPTOn (Operation := DeviceOp) E encBits prog := by
    have hobfStar := ComputableInPolyTime.fst encBits encSlotParams
    have hsp := ComputableInPolyTime.snd encBits encSlotParams
    have hlam := (ComputableInPolyTime.fst encUnary _).comp hsp
    have hr1 := (ComputableInPolyTime.snd encUnary _).comp hsp
    have hC₀ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) _).comp hr1
    have hr2 := (ComputableInPolyTime.snd (Boolean.encCircuit 1) _).comp hr1
    have hC₁ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) _).comp hr2
    have hr3 := (ComputableInPolyTime.snd (Boolean.encCircuit 1) _).comp hr2
    have hℓ := (ComputableInPolyTime.fst encUnary _).comp hr3
    have hr4 := (ComputableInPolyTime.snd encUnary _).comp hr3
    have hidx := (ComputableInPolyTime.fst encUnary _).comp hr4
    have hz := (ComputableInPolyTime.snd encUnary encBits).comp hr4
    have hL : ComputableInPolyTime (fun p : List Bool × SlotParams => (E p).length) E encUnary :=
      ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := E)))
    have hM := hW.comp hL
    have hsing : ComputableInPolyTime (fun y : List Bool => [y]) encBits (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
    have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair E (encList encBits))
        (encList encBits)
        (fun q : (List Bool × SlotParams) × List (List Bool) => step q.1 q.2) := by
      have hp := ComputableInPolyTime.fst E (encList encBits)
      have hacc := ComputableInPolyTime.snd E (encList encBits)
      have hj := (ComputableInPolyTime.length (enc := encBits) (encL := encList encBits)).comp hacc
      have hlt : ComputableInPolyTime
          (fun q : (List Bool × SlotParams) × List (List Bool) =>
            decide (q.2.length < q.1.2.2.2.2.2.1))
          (encPair E (encList encBits)) encBool := hj.unary_lt' (hidx.comp hp)
      have heq : ComputableInPolyTime
          (fun q : (List Bool × SlotParams) × List (List Bool) => q.2.length == q.1.2.2.2.2.2.1)
          (encPair E (encList encBits)) encBool := hj.beq (hidx.comp hp)
      have hbranch (fC : List Bool × SlotParams → BoolCircuit)
          (hfC : ComputableInPolyTime fC E (Boolean.encCircuit 1)) :
          IsOraclePPTOn (Operation := DeviceOp) (encPair E (encList encBits)) (encList encBits)
            (fun q : (List Bool × SlotParams) × List (List Bool) =>
              shiftProgram 0 (O.obfWidth q.1.2.1 (fC q.1).1 (fC q.1).2.size)
                (O.obfProgram (q.1.2.1, fC q.1)) >>= fun y =>
                  (fun _ => q.2 ++ [y]) <$> resetRange 0 (W (E q.1).length)) := by
        have hwC := O.polyTime_obfWidth.comp
          ((((hlam.comp hp).prod (computableInPolyTime_circuit_inLen.comp (hfC.comp hp))).prod
            (computableInPolyTime_circuit_size.comp (hfC.comp hp))))
        have ha := isOraclePPTOn_shiftProgram O.obfOraclePPT
          ((hlam.comp hp).prod (hfC.comp hp)) (.const 0) hwC
        have hb := isOraclePPTOn_resetRange (.const 0)
          ((hM.comp hp).comp (ComputableInPolyTime.fst (encPair E (encList encBits)) encBits))
        have happ : ComputableInPolyTime
            (fun r : (((List Bool × SlotParams) × List (List Bool)) × List Bool) × Unit =>
              r.1.1.2 ++ [r.1.2])
            (encPair (encPair (encPair E (encList encBits)) encBits) encUnit)
            (encList encBits) := by
          have hr := ComputableInPolyTime.fst
            (encPair (encPair E (encList encBits)) encBits) encUnit
          have ha' := hacc.comp
            ((ComputableInPolyTime.fst (encPair E (encList encBits)) encBits).comp hr)
          have hy := (ComputableInPolyTime.snd (encPair E (encList encBits)) encBits).comp hr
          exact (ComputableInPolyTime.listAppend encBits).comp (ha'.prod (hsing.comp hy))
        exact ha.bind_with (hb.map_with happ)
      have hmid : IsOraclePPTOn (Operation := DeviceOp) (encPair E (encList encBits))
          (encList encBits)
          (fun q : (List Bool × SlotParams) × List (List Bool) => pure (q.2 ++ [q.1.1])) :=
        ((ComputableInPolyTime.listAppend encBits).comp
          (hacc.prod (hsing.comp (hobfStar.comp hp)))).isOraclePPTOn
      simpa only [step, decide_eq_true_eq] using
        IsOraclePPTOn.cond hlt (hbranch (fun p => p.2.2.1) hC₀)
          (IsOraclePPTOn.cond heq hmid (hbranch (fun p => p.2.2.2.1) hC₁))
    have hlen_app : ∀ (l : List (List Bool)) (a : List Bool),
        (encList encBits (l ++ [a])).length ≤ (encList encBits l).length + (2 * a.length + 3) := by
      intro l a
      induction l with
      | nil =>
        simp only [List.nil_append, encList_cons, encList_nil, List.length_append, length_frame,
          encBits, Function.Embedding.coe_refl, id_eq, List.length_nil]
        omega
      | cons b bs ih =>
        simp only [List.cons_append, encList_cons, List.length_append]
        omega
    have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
      (Operation := DeviceOp) (input := E) (stateEncoding := encList encBits)
      (count := fun p => p.2.2.2.2.1) (initial := fun _ => [])
      (step := step) hℓ (.const []) hstep
      (growth := fun p => 2 * elemB (E p).length + 3)
      (by
        refine ⟨fun n => 2 * elemB n + 3, ?_, fun _ => le_rfl⟩
        rw [polynomiallyBounded_iff_le]
        refine ⟨2 * (1 + cL) + 3, max 1 dL, fun n => ?_⟩
        have h1 : n ≤ (n + 1) ^ max 1 dL :=
          le_trans (by simp : n ≤ (n + 1) ^ 1) (Nat.pow_le_pow_right (by omega) (le_max_left 1 dL))
        have h2 : (n + 1) ^ dL ≤ (n + 1) ^ max 1 dL :=
          Nat.pow_le_pow_right (by omega) (le_max_right 1 dL)
        have h3 : 1 ≤ (n + 1) ^ max 1 dL := one_le_pow₀ (by omega)
        dsimp only [elemB]
        nlinarith)
      (fun p st next hnext => by
        have hstarL : p.1.length ≤ (E p).length := by
          simp only [E, length_encPair, encBits, Function.Embedding.coe_refl, id_eq]; omega
        have hpair0 : (encPair encUnary (Boolean.encCircuit 1) (p.2.1, p.2.2.1)).length ≤
            (E p).length := by
          simp only [E, encSlotParams, length_encPair, encUnary_apply, List.length_replicate]
          omega
        have hpair1 : (encPair encUnary (Boolean.encCircuit 1) (p.2.1, p.2.2.2.1)).length ≤
            (E p).length := by
          simp only [E, encSlotParams, length_encPair, encUnary_apply, List.length_replicate]
          omega
        have hshift_len (C : BoolCircuit)
            (hCL : (encPair encUnary (Boolean.encCircuit 1) (p.2.1, C)).length ≤ (E p).length)
            {y : List Bool}
            (hy : y ∈ (shiftProgram 0 (O.obfWidth p.2.1 C.1 C.2.size)
              (O.obfProgram (p.2.1, C))).supportWith (fun _ => Set.univ)) :
            y.length ≤ cL * ((E p).length + 1) ^ dL := by
          obtain ⟨State, oracle, s0, s1, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hy
          rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
          have hrun' : (y, s1) ∈ (ProbOracleComp.runWith
              (fun req s => ProbOracleComp.runWith oracle (shiftHandler 0
                (O.obfWidth p.2.1 C.1 C.2.size) req) s)
              (O.obfProgram (p.2.1, C)) s0).support := by
            simpa only [shiftProgram_eq, ProbOracleComp.runWith_interpret_sumHandler] using hrun
          have h1 := hlenO (p.2.1, C) State _ s0 s1 y hrun'
          exact le_trans h1 (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (by omega) dL))
        dsimp only [step] at hnext
        split_ifs at hnext
        · obtain ⟨y, hy, hnext'⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
          obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext'
          have hyl := hshift_len p.2.2.1 hpair0 hy
          have := hlen_app st y
          dsimp only [elemB]; omega
        · have heq := OracleComp.eq_of_mem_supportWith_pure hnext
          subst heq
          have := hlen_app st p.1
          dsimp only [elemB]; omega
        · obtain ⟨y, hy, hnext'⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
          obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext'
          have hyl := hshift_len p.2.2.2.1 hpair1 hy
          have := hlen_app st y
          dsimp only [elemB]; omega)
    have hafter : IsOraclePPTOn (Operation := DeviceOp) (encPair E (encList encBits)) encBits
        (fun q : (List Bool × SlotParams) × List (List Bool) =>
          let inp := encPair encUnary (encPair (encList encBits) encBits)
            (q.1.2.1, (q.2, q.1.2.2.2.2.2.2))
          shiftProgram 0 (A.width inp.length) (A.program inp)) := by
      have hp := ComputableInPolyTime.fst E (encList encBits)
      have hobfs := ComputableInPolyTime.snd E (encList encBits)
      have hinp := ComputableInPolyTime.encoding_comp
        ((hlam.comp hp).prod (ComputableInPolyTime.encoding_comp (hobfs.prod (hz.comp hp))))
      exact isOraclePPTOn_shiftProgram A.oraclePPT hinp (.const 0)
        (A.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
    exact hiter.bind_with hafter
  obtain ⟨S, hS⟩ := exists_classicalQPT_ofOraclePPTOn W hW prog hprog
  refine ⟨S, fun lam obfStar C₀ C₁ ℓ idx z hidx => ?_⟩
  set p : List Bool × SlotParams := (obfStar, (lam, (C₀, (C₁, (ℓ, (idx, z))))))
  rw [hS p]
  set L := (E p).length
  set M := W L
  have hstarL : obfStar.length ≤ L := by
    simp only [L, E, p, length_encPair, encBits, Function.Embedding.coe_refl, id_eq]; omega
  have hlamL : lam ≤ L := by
    simp only [L, E, encSlotParams, p, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hC0L : (Boolean.encCircuit 1 C₀).length ≤ L := by
    simp only [L, E, encSlotParams, p, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hC1L : (Boolean.encCircuit 1 C₁).length ≤ L := by
    simp only [L, E, encSlotParams, p, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hℓL : ℓ ≤ L := by
    simp only [L, E, encSlotParams, p, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hzL : z.length ≤ L := by
    simp only [L, E, encSlotParams, p, length_encPair, encUnary_apply, encBits,
      Function.Embedding.coe_refl, id_eq, List.length_replicate]; omega
  have hwO_le (C : BoolCircuit) (hCL : (Boolean.encCircuit 1 C).length ≤ L) :
      O.obfWidth lam C.1 C.2.size ≤ M := by
    have hnL : C.1 ≤ L := le_trans (inLen_le_length_encCircuit C) hCL
    have hsL : C.2.size ≤ L := le_trans (size_le_length_encCircuit C) hCL
    have htri : ((encPair (encPair encUnary encUnary) encUnary) ((lam, C.1), C.2.size)).length ≤
        2 * (2 * L + 1 + L) + 1 + L := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    exact le_trans (le_trans (hpbO ((lam, C.1), C.2.size))
      (Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (by omega) dO))) (le_max_left _ _)
  have hobf_len (C : BoolCircuit)
      (hpair : (encPair encUnary (Boolean.encCircuit 1) (lam, C)).length ≤ L)
      {y : List Bool} (hy : y ∈ (O.obfEval lam C).support) : y.length ≤ elemB L := by
    rw [ClassicalEncObf.obfEval_eq] at hy
    obtain ⟨⟨y', s'⟩, hs', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    have h1 := hlenO (lam, C) _ (qHandler _) (zeroDevice _) s' y' hs'
    have h2 : y'.length ≤ cL * (L + 1) ^ dL :=
      le_trans h1 (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (by omega) dL))
    dsimp only [elemB]; omega
  have hpair0 : (encPair encUnary (Boolean.encCircuit 1) (lam, C₀)).length ≤ L := by
    simp only [L, E, encSlotParams, p, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hpair1 : (encPair encUnary (Boolean.encCircuit 1) (lam, C₁)).length ≤ L := by
    simp only [L, E, encSlotParams, p, length_encPair, encUnary_apply, List.length_replicate]; omega
  let F (k : ℕ) : Fin k → PMF (List Bool) := fun j =>
    if j.val < idx then O.obfEval lam C₀
    else if j.val = idx then PMF.pure obfStar
    else O.obfEval lam C₁
  have hloop : ∀ k,
      ProbOracleComp.runWith (qHandler M) (OracleComp.iterate k (step p) []) (zeroDevice M) =
      (PMF.piFin (F k)).map (fun v => (List.ofFn v, zeroDevice M)) := by
    intro k
    induction k with
    | zero =>
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
      have hpi0 : PMF.piFin (F 0) = PMF.pure (Fin.elim0) := by
        ext v
        have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
        subst hv
        simp [PMF.piFin_apply, PMF.pure_apply]
      rw [hpi0, pmf_map_pure]; rfl
    | succ k ih =>
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih, PMF.bind_map]
      have hstep_eq (v : Fin k → List Bool) :
          ProbOracleComp.runWith (qHandler M) (step p (List.ofFn v)) (zeroDevice M) =
          (F (k + 1) (Fin.last k)).map (fun y => (List.ofFn v ++ [y], zeroDevice M)) := by
        dsimp only [step, F, Fin.val_last]
        rw [List.length_ofFn]
        have hrun_obf (C : BoolCircuit) (hCL : (Boolean.encCircuit 1 C).length ≤ L) :
            ProbOracleComp.runWith (qHandler M)
              (shiftProgram 0 (O.obfWidth lam C.1 C.2.size) (O.obfProgram (lam, C)) >>= fun y =>
                (fun _ => List.ofFn v ++ [y]) <$> resetRange 0 M) (zeroDevice M) =
            (O.obfEval lam C).map (fun y => (List.ofFn v ++ [y], zeroDevice M)) := by
          rw [ProbOracleComp.runWith_bind]
          have hreset (r : List Bool × DeviceState M Unit Unit) :
              ProbOracleComp.runWith (qHandler M)
                ((fun _ => List.ofFn v ++ [r.1]) <$> resetRange 0 M) r.2 =
              PMF.pure (List.ofFn v ++ [r.1], zeroDevice M) := by
            rw [ProbOracleComp.runWith_map, runWith_resetRange_eq_zeroDevice, pmf_map_pure]; rfl
          simp_rw [hreset]
          rw [← runWith_shiftProgram_zero_classicalObf O lam C (hwO_le C hCL), PMF.map_comp]
          exact PMF.bind_pure_comp _ _
        dsimp only [p]
        by_cases hlt : k < idx
        · rw [ite_eq_left hlt, ite_eq_left hlt]
          exact hrun_obf C₀ hC0L
        · rw [ite_eq_right hlt, ite_eq_right hlt]
          by_cases heq : k = idx
          · have hbeq : (k == idx) = true := beq_iff_eq.mpr heq
            rw [ite_eq_left hbeq, ite_eq_left heq, ProbOracleComp.runWith_pure, pmf_map_pure]
          · have hbeq : ¬ ((k == idx) = true) := by simp [heq]
            rw [ite_eq_right hbeq, ite_eq_right heq]
            exact hrun_obf C₁ hC1L
      simp only [Function.comp_def]
      simp_rw [hstep_eq]
      rw [pmf_pi_succ (F (k + 1)), PMF.map_bind]
      congr 1; funext v
      rw [PMF.map_comp]
      congr 1; funext y
      simp only [Function.comp_apply, List.ofFn_succ', Fin.snoc_last]
      have hcast : (fun i : Fin k => Fin.snoc (α := fun _ => List Bool) v y i.castSucc) = v :=
        funext fun i => by simp [Fin.snoc_castSucc]
      rw [hcast, List.concat_eq_append]
  dsimp only [prog]
  rw [ProbOracleComp.runWith_bind, hloop ℓ, PMF.map_bind, PMF.bind_map]
  refine pmf_bind_congr_support _ _ _ fun v hv => ?_
  dsimp only [Function.comp_apply]
  have hel_len : ∀ j : Fin ℓ, (v j).length ≤ elemB L := by
    intro j
    have hj : v j ∈ (F ℓ j).support := by
      rw [PMF.mem_support_iff, PMF.piFin_apply] at hv
      rw [PMF.mem_support_iff]
      intro h0
      exact hv (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    dsimp only [F] at hj
    split_ifs at hj
    · exact hobf_len C₀ hpair0 hj
    · rw [PMF.mem_support_pure_iff] at hj; subst hj; dsimp only [elemB]; omega
    · exact hobf_len C₁ hpair1 hj
  have hlist_len : (encList encBits (List.ofFn v)).length ≤ listB L := by
    have hgen : ∀ (l : List (List Bool)), (∀ a ∈ l, a.length ≤ elemB L) →
        (encList encBits l).length ≤ l.length * (2 * elemB L + 3) := by
      intro l hl
      induction l with
      | nil => simp [encList_nil]
      | cons a as ih =>
        rw [encList_cons, List.length_append, length_frame]
        have ha := hl a (by simp)
        have has := ih (fun x hx => hl x (by simp [hx]))
        have ha_enc : (encBits a).length = a.length := rfl
        rw [ha_enc, List.length_cons]
        nlinarith
    have h1 := hgen (List.ofFn v) (fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact hel_len j)
    rw [List.length_ofFn] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ hℓL)
  have hinp_len :
      (encPair encUnary (encPair (encList encBits) encBits) (lam, (List.ofFn v, z))).length ≤
      2 * L + 1 + (2 * listB L + 1 + L) := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    have hz_enc : (encBits z).length = z.length := rfl
    rw [hz_enc]
    omega
  have hwA_le : A.width (encPair encUnary (encPair (encList encBits) encBits)
      (lam, (List.ofFn v, z))).length ≤ M := by
    have h1 := hpbA (encPair encUnary (encPair (encList encBits) encBits)
      (lam, (List.ofFn v, z))).length
    simp only [encUnary_apply, List.length_replicate] at h1
    exact le_trans (le_trans h1 (Nat.mul_le_mul_left cA
      (Nat.pow_le_pow_left (by omega) dA))) (le_max_right _ _)
  exact runWith_shiftProgram_zero_classical A _ hwA_le

/-! ### Quantum-Encoding Slot Adversary -/

/-- Placing `σ` on prefix `[0, off)` of an `M`-qubit device with `|0^(M - off)⟩` ancillas equals
`productDevice (off := off) h (zeroDevice w) (σ.embedPrefix ...)`. -/
private theorem toDevice_eq_productDevice_zero_at {off w M : ℕ} (h : off + w ≤ M)
    (σ : QuantumState off) :
    σ.toDevice (by omega : off ≤ M) =
      productDevice (off := off) h (zeroDevice w) (σ.embedPrefix (by omega : off ≤ M - w)) := by
  apply DeviceState.ext
  · ext u v
    rw [productDevice_density, QuantumState.toDevice_density, QuantumState.embedPrefix_density,
      QuantumState.embedPrefix_density, zeroDevice_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
    have hp1 (y : Fin M → Bool) :
        (QuantumState.splitPrefix (by omega : off ≤ M - w) (splitBlock (off := off) h y).2).1 =
        (QuantumState.splitPrefix (by omega : off ≤ M) y).1 := by
      funext i
      simp only [QuantumState.splitPrefix_apply,
        splitBlock_apply, Fin.val_castLE, i.isLt,
        ↓reduceIte]
      rfl
    have hiff (y : Fin M → Bool) :
        (QuantumState.splitPrefix (by omega : off ≤ M) y).2 = (fun _ => false) ↔
        (splitBlock (off := off) h y).1 = (fun _ => false) ∧
          (QuantumState.splitPrefix (by omega : off ≤ M - w)
            (splitBlock (off := off) h y).2).2 = (fun _ => false) := by
      constructor
      · intro hy
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using congrFun hy ⟨i.val,
          by omega⟩
        · have hnot : ¬ (off + i.val < off) := by omega
          have := congrFun hy ⟨w + i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply, hnot,
            show off + (w + i.val) = off + i.val + w by omega] using this
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hi : i.val < w
        · simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using congrFun h1 ⟨i.val, hi⟩
        · have hnot : ¬ (off + (i.val - w) < off) := by omega
          have := congrFun h2 ⟨i.val - w, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply, hnot,
            show off + (i.val - w) + w = off + i.val by omega] using this
    rw [hp1 u.1, hp1 v.1]
    by_cases hu : (QuantumState.splitPrefix (by omega : off ≤ M) u.1).2 = fun _ => false <;>
      by_cases hv : (QuantumState.splitPrefix (by omega : off ≤ M) v.1).2 = fun _ => false
    · have hu' := (hiff u.1).mp hu; have hv' := (hiff v.1).mp hv
      simp [hu, hv, hu'.1, hu'.2, hv'.1, hv'.2]
    · have hv' := mt (hiff v.1).mpr hv
      by_cases h1 : (splitBlock (off := off) h v.1).1 = fun _ => false
      · have h2 : (QuantumState.splitPrefix (by omega : off ≤ M - w)
            (splitBlock (off := off) h v.1).2).2 ≠ fun _ => false := fun h2 => hv' ⟨h1, h2⟩
        simp [hu, hv, h2]
      · simp [hu, hv, h1]
    · have hu' := mt (hiff u.1).mpr hu
      by_cases h1 : (splitBlock (off := off) h u.1).1 = fun _ => false
      · have h2 : (QuantumState.splitPrefix (by omega : off ≤ M - w)
            (splitBlock (off := off) h u.1).2).2 ≠ fun _ => false := fun h2 => hu' ⟨h1, h2⟩
        simp [hu, hv, h2]
      · simp [hu, hv, h1]
    · have hu' := mt (hiff u.1).mpr hu
      by_cases h1 : (splitBlock (off := off) h u.1).1 = fun _ => false
      · have h2 : (QuantumState.splitPrefix (by omega : off ≤ M - w)
            (splitBlock (off := off) h u.1).2).2 ≠ fun _ => false := fun h2 => hu' ⟨h1, h2⟩
        simp [hu, hv, h2]
      · simp [hu, hv, h1]
  · exact Subsingleton.elim _ _

/-- Slot-insertion `QuantumInputQPT` reduction for `QuantumEncObf`: given a distinguisher
`A : QuantumInputQPT` expecting classical `(lam, z)` and an `ℓ`-copy tensor state, builds a uniform
`QuantumInputQPT` taking classical `(lam, (C₀, (C₁, (ℓ, (idx, z)))))` and a single challenge state
`ρ` of `q = O.outWidth lam n C₀.size` qubits, placing `ρ` at slot `idx`, generating `idx` copies of
`O.obf(lam, C₀)` before it and `ℓ - 1 - idx` copies of `O.obf(lam, C₁)` after it, and calling
`A`. -/
theorem QuantumEncObf.exists_slotAdversary (O : QuantumEncObf) (A : QuantumInputQPT) :
    ∃ S : QuantumInputQPT,
      ∀ (lam n : ℕ) (C₀ C₁ : Circuit Boolean.signature n 1) (hsz : C₀.size = C₁.size)
        (ℓ idx : ℕ) (z : List Bool) (ρ : QuantumState (O.outWidth lam n C₀.size)),
        idx < ℓ →
        S.eval (encSlotParams (lam, (⟨n, C₀⟩, (⟨n, C₁⟩, (ℓ, (idx, z)))))) ρ =
        ((PMF.piFin (fun j : Fin ℓ =>
          if j.val < idx then O.obfEval lam ⟨n, C₀⟩
          else if j.val = idx then PMF.pure ρ
          else (O.obfEval lam ⟨n, C₁⟩).map (QuantumState.cast (by rw [hsz])))).bind fun f =>
            A.eval (encPair encUnary encBits (lam, z)) (QuantumState.tensorTuple f)) := by
  obtain ⟨cO, dO, hpbO⟩ := exists_poly_bound O.polyTime_width
  obtain ⟨cA, dA, hpbA⟩ := exists_poly_bound A.polyTime_width
  let W (L q : ℕ) : ℕ :=
    max q (max (L * q + cO * (2 * (2 * L + 1 + L) + 1 + L + 1) ^ dO)
      (cA * (2 * (2 * L + 1 + L) + 1 + L * q + 1) ^ dA))
  have hW : ComputableInPolyTime (fun p : ℕ × ℕ => W p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hL := ComputableInPolyTime.fst encUnary encUnary
    have hq := ComputableInPolyTime.snd encUnary encUnary
    have hLq := hL.unary_mul' hq
    have htri := ((((ComputableInPolyTime.const 2).unary_mul'
      ((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
        hL)).unary_add' (.const 1)).unary_add' hL).unary_add' (.const 1)
    have h1 := hLq.unary_add' ((ComputableInPolyTime.const cO).unary_mul'
      ((ComputableInPolyTime.unary_pow dO).comp htri))
    have h2 := (ComputableInPolyTime.const cA).unary_mul'
      ((ComputableInPolyTime.unary_pow dA).comp
        ((((((ComputableInPolyTime.const 2).unary_mul'
          ((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
            hL)).unary_add' (.const 1)).unary_add' hLq).unary_add' (.const 1))))
    exact ComputableInPolyTime.unary_max.comp
      (hq.prod (ComputableInPolyTime.unary_max.comp (h1.prod h2)))
  have hW_le : ∀ L q, q ≤ W L q := fun L q => le_max_left _ _
  let step (p : SlotParams × ℕ) (j : ℕ) : WordOracleComp DeviceOp ℕ :=
    let lam := p.1.1
    let C₀ := p.1.2.1
    let C₁ := p.1.2.2.1
    let ℓ := p.1.2.2.2.1
    let idx := p.1.2.2.2.2.1
    let q := p.2
    let M := W (encSlotParams p.1).length q
    if j == idx then pure (j + 1)
    else if j < idx then do
      shiftProgram (ℓ * q) (O.width lam C₀.1 C₀.2.size) (O.program (lam, C₀))
      swapBlock (j * q) (ℓ * q) q
      resetRange (ℓ * q) (M - ℓ * q)
      pure (j + 1)
    else do
      shiftProgram (ℓ * q) (O.width lam C₁.1 C₁.2.size) (O.program (lam, C₁))
      swapBlock (j * q) (ℓ * q) q
      resetRange (ℓ * q) (M - ℓ * q)
      pure (j + 1)
  let prog (p : SlotParams × ℕ) : WordOracleComp DeviceOp (List Bool) :=
    let lam := p.1.1
    let ℓ := p.1.2.2.2.1
    let idx := p.1.2.2.2.2.1
    let z := p.1.2.2.2.2.2
    let q := p.2
    (if idx == 0 then pure () else swapBlock 0 (idx * q) q) >>= fun _ =>
      OracleComp.iterate ℓ (step p) 0 >>= fun _ =>
        let cls := encPair encUnary encBits (lam, z)
        shiftProgram 0 (A.width cls.length (ℓ * q)) (A.program (cls, ℓ * q))
  have hprog : IsOraclePPTOn (Operation := DeviceOp) (encPair encSlotParams encUnary) encBits
      prog := by
    let E := encPair encSlotParams encUnary
    have hsp := ComputableInPolyTime.fst encSlotParams encUnary
    have hq := ComputableInPolyTime.snd encSlotParams encUnary
    have hlam := (ComputableInPolyTime.fst encUnary _).comp hsp
    have hr1 := (ComputableInPolyTime.snd encUnary _).comp hsp
    have hC₀ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) _).comp hr1
    have hr2 := (ComputableInPolyTime.snd (Boolean.encCircuit 1) _).comp hr1
    have hC₁ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) _).comp hr2
    have hr3 := (ComputableInPolyTime.snd (Boolean.encCircuit 1) _).comp hr2
    have hℓ := (ComputableInPolyTime.fst encUnary _).comp hr3
    have hr4 := (ComputableInPolyTime.snd encUnary _).comp hr3
    have hidx := (ComputableInPolyTime.fst encUnary _).comp hr4
    have hz := (ComputableInPolyTime.snd encUnary encBits).comp hr4
    have hL : ComputableInPolyTime (fun p : SlotParams × ℕ => (encSlotParams p.1).length)
        E encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.encoding_comp hsp)
    have hM := hW.comp (hL.prod hq)
    have hℓq := hℓ.unary_mul' hq
    have hpre : IsOraclePPTOn (Operation := DeviceOp) E encUnit
        (fun p : SlotParams × ℕ =>
          if p.1.2.2.2.2.1 == 0 then pure () else swapBlock 0 (p.1.2.2.2.2.1 * p.2) p.2) :=
      IsOraclePPTOn.cond (hidx.beq (.const 0)) (ComputableInPolyTime.const ()).isOraclePPTOn
        (isOraclePPTOn_swapBlock (.const 0) (hidx.unary_mul' hq) hq)
    have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair E encUnary) encUnary
        (fun r : (SlotParams × ℕ) × ℕ => step r.1 r.2) := by
      have hp := ComputableInPolyTime.fst E encUnary
      have hj := ComputableInPolyTime.snd E encUnary
      have hbranch (fC : SlotParams × ℕ → BoolCircuit)
          (hfC : ComputableInPolyTime fC E (Boolean.encCircuit 1)) :
          IsOraclePPTOn (Operation := DeviceOp) (encPair E encUnary) encUnary
            (fun r : (SlotParams × ℕ) × ℕ => do
              shiftProgram (r.1.1.2.2.2.1 * r.1.2)
                (O.width r.1.1.1 (fC r.1).1 (fC r.1).2.size) (O.program (r.1.1.1, fC r.1))
              swapBlock (r.2 * r.1.2) (r.1.1.2.2.2.1 * r.1.2) r.1.2
              resetRange (r.1.1.2.2.2.1 * r.1.2)
                (W (encSlotParams r.1.1).length r.1.2 - r.1.1.2.2.2.1 * r.1.2)
              pure (r.2 + 1)) := by
        have hwC := O.polyTime_width.comp
          ((((hlam.comp hp).prod (computableInPolyTime_circuit_inLen.comp (hfC.comp hp))).prod
            (computableInPolyTime_circuit_size.comp (hfC.comp hp))))
        have ha := isOraclePPTOn_shiftProgram O.oraclePPT
          ((hlam.comp hp).prod (hfC.comp hp)) (hℓq.comp hp) hwC
        have h1 := ComputableInPolyTime.fst (encPair E encUnary) encUnit
        have hb := isOraclePPTOn_swapBlock ((hj.comp h1).unary_mul' ((hq.comp hp).comp h1))
          ((hℓq.comp hp).comp h1) ((hq.comp hp).comp h1)
        have h2 := h1.comp (ComputableInPolyTime.fst (encPair (encPair E encUnary) encUnit) encUnit)
        have hc := isOraclePPTOn_resetRange ((hℓq.comp hp).comp h2)
          (((hM.comp hp).comp h2).unary_sub' ((hℓq.comp hp).comp h2))
        have h3 := h2.comp (ComputableInPolyTime.fst
          (encPair (encPair (encPair E encUnary) encUnit) encUnit) encUnit)
        exact ha.bind_with (hb.bind_with
          (hc.bind_with ((hj.comp h3).unary_add' (.const 1)).isOraclePPTOn))
      simpa only [step, decide_eq_true_eq, Function.comp_apply] using
        IsOraclePPTOn.cond (hj.beq (hidx.comp hp))
          (hj.unary_add' (.const 1)).isOraclePPTOn
          (IsOraclePPTOn.cond (hj.unary_lt' (hidx.comp hp))
            (hbranch (fun p => p.1.2.1) hC₀) (hbranch (fun p => p.1.2.2.1) hC₁))
    have hiter : IsOraclePPTOn (Operation := DeviceOp) (encPair E encUnit) encUnary
        (fun r : (SlotParams × ℕ) × Unit => OracleComp.iterate r.1.1.2.2.2.1 (step r.1) 0) := by
      have hp := ComputableInPolyTime.fst E encUnit
      exact IsOraclePPTOn.iterateWith_of_bounded_growth
        (Operation := DeviceOp) (input := encPair E encUnit) (stateEncoding := encUnary)
        (count := fun r => r.1.1.2.2.2.1) (initial := fun _ => 0)
        (step := fun r j => step r.1 j) (hℓ.comp hp) (.const 0)
        (hstep.preprocess ((hp.comp (ComputableInPolyTime.fst (encPair E encUnit) encUnary)).prod
          (ComputableInPolyTime.snd (encPair E encUnit) encUnary)))
        (growth := fun _ => 1) (PolyBounded.const 1)
        (fun r j next hnext => by
          dsimp only [step] at hnext
          split_ifs at hnext
          · have heq := OracleComp.eq_of_mem_supportWith_pure hnext
            subst heq; simp [encUnary_apply]
          · obtain ⟨_, -, h1⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
            obtain ⟨_, -, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp h1
            obtain ⟨_, -, h3⟩ := OracleComp.mem_supportWith_bind_iff.mp h2
            have heq := OracleComp.eq_of_mem_supportWith_pure h3
            subst heq; simp [encUnary_apply]
          · obtain ⟨_, -, h1⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
            obtain ⟨_, -, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp h1
            obtain ⟨_, -, h3⟩ := OracleComp.mem_supportWith_bind_iff.mp h2
            have heq := OracleComp.eq_of_mem_supportWith_pure h3
            subst heq; simp [encUnary_apply])
    have hafter : IsOraclePPTOn (Operation := DeviceOp) (encPair (encPair E encUnit) encUnary)
        encBits
        (fun r : ((SlotParams × ℕ) × Unit) × ℕ =>
          let cls := encPair encUnary encBits (r.1.1.1.1, r.1.1.1.2.2.2.2.2)
          shiftProgram 0 (A.width cls.length (r.1.1.1.2.2.2.1 * r.1.1.2))
            (A.program (cls, r.1.1.1.2.2.2.1 * r.1.1.2))) := by
      have hp := (ComputableInPolyTime.fst E encUnit).comp
        (ComputableInPolyTime.fst (encPair E encUnit) encUnary)
      have hcls := ComputableInPolyTime.encoding_comp ((hlam.comp hp).prod (hz.comp hp))
      exact isOraclePPTOn_shiftProgram A.oraclePPT (hcls.prod (hℓq.comp hp)) (.const 0)
        (A.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hcls).prod (hℓq.comp hp)))
    exact hpre.bind_with (hiter.bind_with hafter)
  obtain ⟨S, hS⟩ := exists_quantumInputQPT_ofOraclePPTOn W hW hW_le prog hprog
  refine ⟨S, fun lam n C₀ C₁ hsz ℓ idx z ρ hidx => ?_⟩
  let sp : SlotParams := (lam, (⟨n, C₀⟩, (⟨n, C₁⟩, (ℓ, (idx, z)))))
  let q := O.outWidth lam n C₀.size
  rw [hS sp ρ]
  set L := (encSlotParams sp).length
  set M := W L q
  have hlamL : lam ≤ L := by
    simp only [L, encSlotParams, sp, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hC0L : (Boolean.encCircuit 1 ⟨n, C₀⟩).length ≤ L := by
    simp only [L, encSlotParams, sp, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hC1L : (Boolean.encCircuit 1 ⟨n, C₁⟩).length ≤ L := by
    simp only [L, encSlotParams, sp, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hℓL : ℓ ≤ L := by
    simp only [L, encSlotParams, sp, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hzL : z.length ≤ L := by
    simp only [L, encSlotParams, sp, length_encPair, encUnary_apply, encBits,
      Function.Embedding.coe_refl, id_eq, List.length_replicate]; omega
  have hwO_le (C : Circuit Boolean.signature n 1) (hCL : (Boolean.encCircuit 1 ⟨n, C⟩).length ≤ L) :
      ℓ * q + O.width lam n C.size ≤ M := by
    have hnL : n ≤ L := le_trans (inLen_le_length_encCircuit ⟨n, C⟩) hCL
    have hsL : C.size ≤ L := le_trans (size_le_length_encCircuit ⟨n, C⟩) hCL
    have htri : ((encPair (encPair encUnary encUnary) encUnary) ((lam, n), C.size)).length ≤
        2 * (2 * L + 1 + L) + 1 + L := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hw : O.width lam n C.size ≤ cO * (2 * (2 * L + 1 + L) + 1 + L + 1) ^ dO :=
      le_trans (hpbO ((lam, n), C.size))
        (Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (by omega) dO))
    have hLq : ℓ * q ≤ L * q := Nat.mul_le_mul_right q hℓL
    exact le_trans (by omega : ℓ * q + O.width lam n C.size ≤
      L * q + cO * (2 * (2 * L + 1 + L) + 1 + L + 1) ^ dO)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hℓw0M : ℓ * q + O.width lam n C₀.size ≤ M := hwO_le C₀ hC0L
  have hℓw1M : ℓ * q + O.width lam n C₁.size ≤ M := hwO_le C₁ hC1L
  have hℓqM : ℓ * q ≤ M := by omega
  have hcls_len : (encPair encUnary encBits (lam, z)).length ≤ 2 * L + 1 + L := by
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits,
      Function.Embedding.coe_refl, id_eq]; omega
  have hwA_le : A.width (encPair encUnary encBits (lam, z)).length (ℓ * q) ≤ M := by
    have h1 := hpbA ((encPair encUnary encBits (lam, z)).length, ℓ * q)
    simp only [length_encPair, encUnary_apply, List.length_replicate] at h1
    have hz_enc : (encBits z).length = z.length := rfl
    have hLq : ℓ * q ≤ L * q := Nat.mul_le_mul_right q hℓL
    have hbase : 2 * (2 * lam + 1 + (encBits z).length) + 1 + ℓ * q + 1 ≤
        2 * (2 * L + 1 + L) + 1 + L * q + 1 := by rw [hz_enc]; omega
    have h2 : A.width (encPair encUnary encBits (lam, z)).length (ℓ * q) ≤
        cA * (2 * (2 * L + 1 + L) + 1 + L * q + 1) ^ dA := by
      have h1' : A.width (encPair encUnary encBits (lam, z)).length (ℓ * q) ≤
          cA * (2 * (2 * lam + 1 + (encBits z).length) + 1 + ℓ * q + 1) ^ dA := by
        simpa only [length_encPair, encUnary_apply, List.length_replicate] using h1
      exact le_trans h1' (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left hbase dA))
    exact le_trans h2 (le_trans (le_max_right _ _) (le_max_right _ _))
  let F (k : ℕ) : Fin ℓ → PMF (QuantumState q) := fun j =>
    if j.val = idx then PMF.pure ρ
    else if j.val < k then
      if j.val < idx then O.obfEval lam ⟨n, C₀⟩
      else (O.obfEval lam ⟨n, C₁⟩).map (QuantumState.cast (by dsimp only [q]; rw [hsz]))
    else PMF.pure (QuantumState.zero q)
  have hpre_eq : ProbOracleComp.runWith (qHandler M)
      (if idx == 0 then pure () else swapBlock 0 (idx * q) q) (ρ.toDevice (hW_le L q)) =
      PMF.pure ((), (QuantumState.tensorTuple
        (Function.update (fun _ : Fin ℓ => QuantumState.zero q) ⟨idx, hidx⟩ ρ)).toDevice hℓqM) := by
    have hslot := toDevice_tensorTuple_single_slot ⟨idx, hidx⟩ hℓqM ρ
    by_cases h0 : idx = 0
    · have hbeq : (idx == 0) = true := beq_iff_eq.mpr h0
      rw [ite_eq_left hbeq, ProbOracleComp.runWith_pure]
      rw [dite_eq_left h0] at hslot
      exact congrArg (fun d => PMF.pure ((), d)) hslot
    · have hbeq : (idx == 0) = false := beq_false_of_ne h0
      rw [ite_eq_right (by simp [hbeq]),
        runWith_swapBlock 0 (idx * q) q (by nlinarith) (by nlinarith)
          (Or.inl (by have : 1 ≤ idx := Nat.pos_of_ne_zero h0; nlinarith))]
      rw [dite_eq_right h0] at hslot
      exact congrArg (fun d => PMF.pure ((), d)) hslot
  have hstep_cnt : ∀ j (st₀ : DeviceState M Unit Unit) (r : ℕ) (st₁ : DeviceState M Unit Unit),
      (r, st₁) ∈ (ProbOracleComp.runWith (qHandler M)
        (OracleComp.iterate j (step (sp, q)) 0) st₀).support → r = j := by
    intro j
    induction j with
    | zero =>
      intro _ _ _ hm
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      exact hm.1
    | succ j ihj =>
      intro st₀ r st₁ hm
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind] at hm
      obtain ⟨⟨r₀, sm⟩, hsm, hst⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
      rw [ihj st₀ r₀ sm hsm] at hst
      dsimp only [step, sp] at hst
      split_ifs at hst
      · rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hst
        exact hst.1
      · simp only [ProbOracleComp.runWith_bind] at hst
        obtain ⟨⟨_, _⟩, _, h1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hst
        obtain ⟨⟨_, _⟩, _, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
        obtain ⟨⟨_, _⟩, _, h3⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
        rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h3
        exact h3.1
      · simp only [ProbOracleComp.runWith_bind] at hst
        obtain ⟨⟨_, _⟩, _, h1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hst
        obtain ⟨⟨_, _⟩, _, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
        obtain ⟨⟨_, _⟩, _, h3⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
        rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h3
        exact h3.1
  have hloop : ∀ k ≤ ℓ, ∀ (cont : WordOracleComp DeviceOp (List Bool)),
      (ProbOracleComp.runWith (qHandler M)
        (OracleComp.iterate k (step (sp, q)) 0 >>= fun _ => cont)
        ((QuantumState.tensorTuple
          (Function.update (fun _ : Fin ℓ => QuantumState.zero q) ⟨idx, hidx⟩ ρ)).toDevice
            hℓqM)).map
        Prod.fst =
      (PMF.piFin (F k)).bind (fun f =>
        (ProbOracleComp.runWith (qHandler M) cont
          ((QuantumState.tensorTuple f).toDevice hℓqM)).map Prod.fst) := by
    intro k
    induction k with
    | zero =>
      intro _ cont
      simp only [OracleComp.iterate_zero, pure_bind]
      have hpi0 : PMF.piFin (F 0) =
          PMF.pure (Function.update (fun _ : Fin ℓ => QuantumState.zero q) ⟨idx, hidx⟩ ρ) := by
        ext f
        rw [PMF.piFin_apply, PMF.pure_apply]
        by_cases hf : f = Function.update (fun _ : Fin ℓ => QuantumState.zero q) ⟨idx, hidx⟩ ρ
        · subst hf
          rw [ite_eq_left rfl]
          refine Finset.prod_eq_one fun j _ => ?_
          dsimp only [F]
          by_cases hj : j.val = idx
          · have hjeq : j = ⟨idx, hidx⟩ := Fin.ext hj
            subst hjeq; simp
          · have hjne : j ≠ ⟨idx, hidx⟩ := fun h => hj (congrArg Fin.val h)
            simp [hj, Function.update_of_ne hjne]
        · rw [ite_eq_right hf]
          have hex : ∃ j : Fin ℓ, f j ≠
              Function.update (fun _ : Fin ℓ => QuantumState.zero q) ⟨idx, hidx⟩ ρ j := by
            by_contra hall; push Not at hall; exact hf (funext hall)
          obtain ⟨j, hjne⟩ := hex
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          dsimp only [F]
          by_cases hj : j.val = idx
          · have hjeq : j = ⟨idx, hidx⟩ := Fin.ext hj
            subst hjeq
            simp only [↓reduceIte, PMF.pure_apply, Function.update_self] at hjne ⊢
            rw [ite_eq_right hjne]
          · have hjne' : j ≠ ⟨idx, hidx⟩ := fun h => hj (congrArg Fin.val h)
            rw [Function.update_of_ne hjne'] at hjne
            simp [hj, PMF.pure_apply, hjne]
      rw [hpi0, PMF.pure_bind]
    | succ k ih =>
      intro hk cont
      rw [OracleComp.iterate_succ, bind_assoc, ProbOracleComp.runWith_bind, PMF.map_bind]
      have hcongr :
          ((ProbOracleComp.runWith (qHandler M) (OracleComp.iterate k (step (sp, q)) 0)
            ((QuantumState.tensorTuple
              (Function.update (fun _ : Fin ℓ => QuantumState.zero q) ⟨idx, hidx⟩ ρ)).toDevice
                hℓqM)).bind fun r =>
              (ProbOracleComp.runWith (qHandler M) (step (sp, q) r.1 >>= fun _ => cont) r.2).map
                Prod.fst) =
          (ProbOracleComp.runWith (qHandler M)
            (OracleComp.iterate k (step (sp, q)) 0 >>= fun _ =>
              (step (sp, q) k >>= fun _ => cont))
            ((QuantumState.tensorTuple
              (Function.update (fun _ : Fin ℓ => QuantumState.zero q) ⟨idx, hidx⟩ ρ)).toDevice
                hℓqM)).map Prod.fst := by
        rw [ProbOracleComp.runWith_bind, PMF.map_bind]
        refine pmf_bind_congr_support _ _ _ fun r hr => ?_
        rw [hstep_cnt k _ r.1 r.2 hr]
      rw [hcongr, ih (by omega) (step (sp, q) k >>= fun _ => cont)]
      by_cases hkidx : k = idx
      · have hbeq : (k == idx) = true := beq_iff_eq.mpr hkidx
        have hstep_id (f : Fin ℓ → QuantumState q) :
            (ProbOracleComp.runWith (qHandler M) (step (sp, q) k >>= fun _ => cont)
              ((QuantumState.tensorTuple f).toDevice hℓqM)).map Prod.fst =
            (ProbOracleComp.runWith (qHandler M) cont
              ((QuantumState.tensorTuple f).toDevice hℓqM)).map Prod.fst := by
          dsimp only [step, sp]
          rw [ite_eq_left hbeq, pure_bind]
        simp_rw [hstep_id]
        have hFeq : F k = F (k + 1) := by
          funext j; dsimp only [F]
          by_cases hj : j.val = idx
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            have hiff : j.val < k ↔ j.val < k + 1 := by omega
            simp [hiff]
        rw [hFeq]
      · let kFin : Fin ℓ := ⟨k, hk⟩
        have hstep_obf (C : Circuit Boolean.signature n 1) (hCsz : C₀.size = C.size)
            (hℓwM : ℓ * q + O.width lam n C.size ≤ M)
            (f : Fin ℓ → QuantumState q) (hfk : f kFin = QuantumState.zero q) :
            (ProbOracleComp.runWith (qHandler M)
              ((do
                shiftProgram (ℓ * q) (O.width lam n C.size) (O.program (lam, ⟨n, C⟩))
                swapBlock (k * q) (ℓ * q) q
                resetRange (ℓ * q) (M - ℓ * q)
                pure (k + 1)) >>= fun _ => cont)
              ((QuantumState.tensorTuple f).toDevice hℓqM)).map Prod.fst =
            ((O.obfEval lam ⟨n, C⟩).map (QuantumState.cast (by dsimp only [q]; rw [hCsz]))).bind
              (fun σ => (ProbOracleComp.runWith (qHandler M) cont
                ((QuantumState.tensorTuple (Function.update f kFin σ)).toDevice hℓqM)).map
                  Prod.fst) := by
          have hq_eq : O.outWidth lam n C.size = q := by rw [← hCsz]
          have hqw : q ≤ O.width lam n C.size := by rw [← hq_eq]; exact O.outWidth_le lam n C.size
          simp only [bind_assoc, pure_bind]
          rw [toDevice_eq_productDevice_zero_at hℓwM, ProbOracleComp.runWith_bind,
            runWith_shiftProgram_product (off := ℓ * q) hℓwM, PMF.map_bind, PMF.bind_map,
            QuantumEncObf.obfEval_eq, PMF.map_comp, PMF.bind_map]
          congr 1; funext p
          dsimp only [Function.comp_apply]
          rw [ProbOracleComp.runWith_bind,
            runWith_swapBlock (k * q) (ℓ * q) q (by nlinarith) (by omega) (Or.inl (by nlinarith)),
            PMF.pure_bind, runWith_resetRange_suffix_bind hℓqM cont,
            traceSuffix_permDevice_swapBlock_slot hqw hℓwM kFin f hfk p.2]
          have hcast_tr : ((deviceToQuantumState p.2).traceSuffix
              (O.outWidth_le lam n C.size)).cast (by dsimp only [q]; rw [hCsz]) =
              (deviceToQuantumState p.2).traceSuffix hqw := by
            ext u v
            rw [QuantumState.cast_density]
            have : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ O.width lam n C.size)
                (hb : b ≤ O.width lam n C.size) (σ : QuantumState (O.width lam n C.size))
                (x y : Fin b → Bool),
                (σ.traceSuffix ha).density (x ∘ Fin.cast hab) (y ∘ Fin.cast hab) =
                  (σ.traceSuffix hb).density x y := by
              intro a b hab ha hb σ x y; subst hab; rfl
            exact this hq_eq _ hqw (deviceToQuantumState p.2) u v
          rw [hcast_tr]
        have hfk_supp : ∀ f ∈ (PMF.piFin (F k)).support, f kFin = QuantumState.zero q := by
          intro f hf
          rw [PMF.mem_support_iff, PMF.piFin_apply] at hf
          have hne : F k kFin (f kFin) ≠ 0 := fun h0 =>
            hf (Finset.prod_eq_zero (Finset.mem_univ kFin) h0)
          have : F k kFin = PMF.pure (QuantumState.zero q) := by
            dsimp only [F, kFin]; simp [hkidx]
          rw [this] at hne
          exact (PMF.mem_support_pure_iff _ _).mp ((PMF.mem_support_iff _ _).mpr hne)
        let μ : PMF (QuantumState q) :=
          if k < idx then O.obfEval lam ⟨n, C₀⟩
          else (O.obfEval lam ⟨n, C₁⟩).map (QuantumState.cast (by dsimp only [q]; rw [hsz]))
        let K : (Fin ℓ → QuantumState q) → PMF (List Bool) := fun f =>
          (ProbOracleComp.runWith (qHandler M) cont
            ((QuantumState.tensorTuple f).toDevice hℓqM)).map Prod.fst
        have hbind_eq :
            ((PMF.piFin (F k)).bind fun f =>
              (ProbOracleComp.runWith (qHandler M) (step (sp, q) k >>= fun _ => cont)
                ((QuantumState.tensorTuple f).toDevice hℓqM)).map Prod.fst) =
            ((PMF.piFin (F k)).bind fun f =>
              μ.bind fun σ => K (Function.update f kFin σ)) := by
          refine pmf_bind_congr_support _ _ _ fun f hf => ?_
          dsimp only [step, μ, sp, K]
          have hne_beq : ¬ ((k == idx) = true) := by simp [hkidx]
          rw [ite_eq_right hne_beq]
          by_cases hlt : k < idx
          · rw [ite_eq_left hlt, ite_eq_left hlt]
            have h0 := hstep_obf C₀ rfl hℓw0M f (hfk_supp f hf)
            have hcast_id : QuantumState.cast (rfl : q = q) = id :=
              funext fun σ => QuantumState.cast_rfl σ
            simpa only [hcast_id, PMF.map_id] using h0
          · rw [ite_eq_right hlt, ite_eq_right hlt]
            exact hstep_obf C₁ hsz hℓw1M f (hfk_supp f hf)
        rw [hbind_eq]
        have hcomm :
            ((PMF.piFin (F k)).bind fun f => μ.bind fun σ => K (Function.update f kFin σ)) =
            (μ.bind fun σ => (PMF.piFin (F k)).map fun f => Function.update f kFin σ).bind K := by
          rw [PMF.bind_comm, PMF.bind_bind]
          congr 1; funext σ
          rw [PMF.bind_map]
          rfl
        rw [hcomm, pmf_pi_update_bind]
        congr 2
        funext j
        by_cases hjk : j = kFin
        · subst hjk
          rw [Function.update_self]
          dsimp only [F, μ, kFin]
          simp [hkidx]
        · rw [Function.update_of_ne hjk]
          have hval_ne : j.val ≠ k := fun h => hjk (Fin.ext h)
          dsimp only [F]
          by_cases hj : j.val = idx
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            have hiff : j.val < k ↔ j.val < k + 1 := by omega
            simp [hiff]
  dsimp only [prog]
  rw [ProbOracleComp.runWith_bind, hpre_eq, PMF.pure_bind, hloop ℓ le_rfl]
  have hF_final : F ℓ = fun j : Fin ℓ =>
      if j.val < idx then O.obfEval lam ⟨n, C₀⟩
      else if j.val = idx then PMF.pure ρ
      else (O.obfEval lam ⟨n, C₁⟩).map (QuantumState.cast (by dsimp only [q]; rw [hsz])) := by
    funext j
    dsimp only [F]
    by_cases hj : j.val = idx
    · rw [ite_eq_left hj, ite_eq_right (by omega), ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_left j.isLt]
      by_cases hlt : j.val < idx
      · rw [ite_eq_left hlt, ite_eq_left hlt]
      · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hj]
  rw [hF_final]
  congr 1; funext f
  exact runWith_shiftProgram_zero_quantumInput A (encPair encUnary encBits (lam, z)) hℓqM hwA_le _

/-! ### Multi-Copy Indistinguishability of `(X, Y, Z)`-iO -/

/-- Helper: telescoping bound for a finite sequence of real numbers. -/
private theorem abs_sub_le_card_mul_max (k : ℕ) (hk : 0 < k) (g : ℕ → ℝ) :
    ∃ idx < k, |g k - g 0| ≤ (k : ℝ) * |g (idx + 1) - g idx| := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin k => |g (j.val + 1) - g j.val|) hne
  refine ⟨m.val, m.isLt, ?_⟩
  have htel : g k - g 0 = ∑ j : Fin k, (g (j.val + 1) - g j.val) := by
    clear hm hne m
    induction k with
    | zero => omega
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      by_cases hn : n = 0
      · subst hn; simp
      · have hprev := ih (by omega)
        simp only [Fin.val_castSucc, Fin.val_last]
        linarith
  calc |g k - g 0|
      = |∑ j : Fin k, (g (j.val + 1) - g j.val)| := by rw [htel]
    _ ≤ ∑ j : Fin k, |g (j.val + 1) - g j.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, |g (m.val + 1) - g m.val| := Finset.sum_le_sum fun j hj => hm j hj
    _ = (k : ℝ) * |g (m.val + 1) - g m.val| := by simp

/-- Helper: multiplying a negligible `NNReal` function by a polynomially bounded `ℕ → ℕ` remains
negligible. -/
private theorem negligible_mul_polyBounded {ℓ : ℕ → ℕ} {f : ℕ → ℝ≥0}
    (hℓ : PolynomiallyBounded ℓ) (hf : Negligible f) :
    Negligible (fun lam => (ℓ lam : ℝ≥0) * f lam) :=
  hf.polynomiallyBounded_mul hℓ

/-- Multi-copy indistinguishability for `ClassicalEncObf`: any classical-encoding iO is
indistinguishable across `ℓ(λ)` independent copies of same-size functionally equivalent circuits. -/
theorem ClassicalEncObf.multiCopy_indistinguishable {X Y : Mode} {O : ClassicalEncObf X Y}
    (hsec : O.IsIOSecure)
    {n : ℕ → ℕ} (C₀ C₁ : ∀ lam, Circuit Boolean.signature (n lam) 1)
    (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded (fun lam => (C₀ lam).size))
    (hsize : ∀ lam, (C₀ lam).size = (C₁ lam).size)
    (hequiv : ∀ lam x, (C₀ lam).eval Boolean.interpretation x 0 =
      (C₁ lam).eval Boolean.interpretation x 0)
    (ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded (fun lam => (z lam).length))
    (A : ClassicalQPT) :
    Negligible fun lam =>
      Real.toNNReal
        |(((PMF.iid (O.obfEval lam ⟨n lam, C₀ lam⟩) (ℓ lam)).bind fun v =>
            A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
              (lam, (List.ofFn v, z lam)))) true).toReal -
         (((PMF.iid (O.obfEval lam ⟨n lam, C₁ lam⟩) (ℓ lam)).bind fun v =>
            A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
              (lam, (List.ofFn v, z lam)))) true).toReal| := by
  classical
  obtain ⟨S, hS⟩ := O.exists_slotAdversary A
  let g (lam cut : ℕ) : ℝ :=
    (((O.hybridTuple lam ⟨n lam, C₀ lam⟩ ⟨n lam, C₁ lam⟩ (ℓ lam) cut).bind fun v =>
      A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
        (lam, (List.ofFn v, z lam)))) true).toReal
  have hslot_bind (lam idx : ℕ) (hidx : idx < ℓ lam) :
      (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun obfC =>
        S.evalBit (encPair encBits encSlotParams
          (obfC, (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idx, z lam))))))))
          true).toReal = g lam (idx + 1) ∧
      (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun obfC =>
        S.evalBit (encPair encBits encSlotParams
          (obfC, (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idx, z lam))))))))
          true).toReal = g lam idx := by
    have hgen (μ : PMF (List Bool)) :
        (μ.bind fun obfC => S.evalBit (encPair encBits encSlotParams
          (obfC, (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idx, z lam)))))))) =
        (PMF.piFin (Function.update (fun j : Fin (ℓ lam) =>
          if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
          else if j.val = idx then PMF.pure ([] : List Bool)
          else O.obfEval lam ⟨n lam, C₁ lam⟩) ⟨idx, hidx⟩ μ)).bind fun v =>
            A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
              (lam, (List.ofFn v, z lam))) := by
      simp_rw [ClassicalQPT.evalBit_eq, hS lam _ _ _ (ℓ lam) idx (z lam) hidx, PMF.map_bind]
      have hupd (obfC : List Bool) :
          (PMF.piFin (fun j : Fin (ℓ lam) =>
            if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
            else if j.val = idx then PMF.pure obfC
            else O.obfEval lam ⟨n lam, C₁ lam⟩)) =
          (PMF.piFin (fun j : Fin (ℓ lam) =>
            if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
            else if j.val = idx then PMF.pure ([] : List Bool)
            else O.obfEval lam ⟨n lam, C₁ lam⟩)).map
              (fun f => Function.update f ⟨idx, hidx⟩ obfC) := by
        have h1 := pmf_pi_update_bind (fun j : Fin (ℓ lam) =>
          if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
          else if j.val = idx then PMF.pure ([] : List Bool)
          else O.obfEval lam ⟨n lam, C₁ lam⟩) ⟨idx, hidx⟩ (PMF.pure obfC)
        rw [PMF.pure_bind] at h1
        rw [h1]
        congr 1; funext j
        by_cases hj : j = ⟨idx, hidx⟩
        · subst hj; simp
        · have hne : j.val ≠ idx := fun h => hj (Fin.ext h)
          rw [Function.update_of_ne hj]
          simp [hne]
      have hassoc :
          (μ.bind fun obfC => (PMF.piFin (fun j : Fin (ℓ lam) =>
            if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
            else if j.val = idx then PMF.pure ([] : List Bool)
            else O.obfEval lam ⟨n lam, C₁ lam⟩)).bind fun f =>
              A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
                (lam, (List.ofFn (Function.update f ⟨idx, hidx⟩ obfC), z lam)))) =
          (μ.bind fun obfC => (PMF.piFin (fun j : Fin (ℓ lam) =>
            if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
            else if j.val = idx then PMF.pure ([] : List Bool)
            else O.obfEval lam ⟨n lam, C₁ lam⟩)).map fun f =>
              Function.update f ⟨idx, hidx⟩ obfC).bind fun v =>
            A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
              (lam, (List.ofFn v, z lam))) := by
        rw [PMF.bind_bind]
        congr 1; funext obfC
        rw [PMF.bind_map]
        rfl
      trans (μ.bind fun obfC => (PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
          else if j.val = idx then PMF.pure ([] : List Bool)
          else O.obfEval lam ⟨n lam, C₁ lam⟩)).bind fun f =>
            A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
              (lam, (List.ofFn (Function.update f ⟨idx, hidx⟩ obfC), z lam))))
      · congr 1; funext obfC
        rw [hupd obfC, PMF.bind_map]
        congr 1; funext f
        exact (ClassicalQPT.evalBit_eq _ _).symm
      · rw [hassoc, pmf_pi_update_bind]
        congr 1; funext f
        exact ClassicalQPT.evalBit_eq _ _
    constructor
    · rw [hgen]
      dsimp only [g, ClassicalEncObf.hybridTuple_eq_piFin]
      congr 5; funext j
      by_cases hj : j = ⟨idx, hidx⟩
      · subst hj; simp
      · have hne : j.val ≠ idx := fun h => hj (Fin.ext h)
        rw [Function.update_of_ne hj]
        have hiff : j.val < idx ↔ j.val < idx + 1 := by omega
        simp [hne, hiff]
    · rw [hgen]
      dsimp only [g, ClassicalEncObf.hybridTuple_eq_piFin]
      congr 5; funext j
      by_cases hj : j = ⟨idx, hidx⟩
      · subst hj; simp
      · have hne : j.val ≠ idx := fun h => hj (Fin.ext h)
        rw [Function.update_of_ne hj]
        simp [hne]
  let idxStar (lam : ℕ) : ℕ :=
    if h : 0 < ℓ lam then Classical.choose (abs_sub_le_card_mul_max (ℓ lam) h (g lam)) else 0
  let adv (lam : ℕ) : List Bool :=
    encSlotParams (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idxStar lam, z lam)))))
  have hadv_pb : PolynomiallyBounded (fun lam => (adv lam).length) := by
    have hC0_pb := polyBounded_length_encCircuit C₀ hn hs
    have hC1_pb := polyBounded_length_encCircuit C₁ hn (by simpa only [← hsize] using hs)
    obtain ⟨c0, d0, h0⟩ := polynomiallyBounded_iff_le.mp hC0_pb
    obtain ⟨c1, d1, h1⟩ := polynomiallyBounded_iff_le.mp hC1_pb
    obtain ⟨cℓ, dℓ, hℓb⟩ := polynomiallyBounded_iff_le.mp hℓ
    obtain ⟨cz, dz, hzb⟩ := polynomiallyBounded_iff_le.mp hz
    rw [polynomiallyBounded_iff_le]
    let D := max (max d0 d1) (max dℓ (max dz 1))
    refine ⟨2 + 2 * c0 + 2 * c1 + 4 * cℓ + cz + 12, D, fun lam => ?_⟩
    have hidx_le : idxStar lam ≤ ℓ lam := by
      dsimp only [idxStar]
      split_ifs with h
      · exact le_of_lt (Classical.choose_spec (abs_sub_le_card_mul_max (ℓ lam) h (g lam))).1
      · omega
    have hlen : (adv lam).length =
        2 * lam + 1 + (2 * (Boolean.encCircuit 1 ⟨n lam, C₀ lam⟩).length + 1 +
          (2 * (Boolean.encCircuit 1 ⟨n lam, C₁ lam⟩).length + 1 +
            (2 * ℓ lam + 1 + (2 * idxStar lam + 1 + (z lam).length)))) := by
      simp only [adv, encSlotParams, length_encPair, encUnary_apply, List.length_replicate,
        encBits, Function.Embedding.coe_refl, id_eq]
    rw [hlen]
    have hlamD : lam ≤ (lam + 1) ^ D :=
      le_trans (by simp : lam ≤ (lam + 1) ^ 1) (Nat.pow_le_pow_right (by omega)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have h1D : 1 ≤ (lam + 1) ^ D := one_le_pow₀ (by omega)
    have h0' : (Boolean.encCircuit 1 ⟨n lam, C₀ lam⟩).length ≤ c0 * (lam + 1) ^ D :=
      (h0 lam).trans (Nat.mul_le_mul_left c0
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))))
    have h1' : (Boolean.encCircuit 1 ⟨n lam, C₁ lam⟩).length ≤ c1 * (lam + 1) ^ D :=
      (h1 lam).trans (Nat.mul_le_mul_left c1
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hℓ' : ℓ lam ≤ cℓ * (lam + 1) ^ D :=
      (hℓb lam).trans (Nat.mul_le_mul_left cℓ
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hz' : (z lam).length ≤ cz * (lam + 1) ^ D :=
      (hzb lam).trans (Nat.mul_le_mul_left cz
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))))
    nlinarith
  let S' := S.preprocess dropFrame ComputableInPolyTime.dropFrame
  obtain ⟨B, hB⟩ := exists_nonUniformQPT_classical_of_classicalAdvice S' adv hadv_pb
  have hnegB := hsec n C₀ C₁ hn hs hsize hequiv B
  have hmul := negligible_mul_polyBounded hℓ hnegB
  refine negligible_of_le hmul fun lam => ?_
  have hpair_eq (obfC : List Bool) :
      encPair encBits encBits (obfC, adv lam) =
        encPair encBits encSlotParams
          (obfC, (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idxStar lam, z lam)))))) := by
    simp [adv, encPair_apply]
  have hB_bit (obfC : List Bool) :
      B.evalBit lam obfC (QuantumState.zero 0) =
        S.evalBit (encPair encBits encSlotParams
          (obfC, (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idxStar lam, z lam))))))) := by
    rw [NonUniformQPT.evalBit_eq, ClassicalQPT.evalBit_eq, hB lam obfC,
      ClassicalQPT.eval_preprocess, dropFrame_encPair, hpair_eq]
  have hB0 : (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun obfC =>
        B.evalBit lam obfC (QuantumState.zero 0)) true).toReal =
      (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun obfC =>
        S.evalBit (encPair encBits encSlotParams
          (obfC, (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idxStar lam, z lam))))))))
          true).toReal := by
    simp_rw [hB_bit]
  have hB1 : (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun obfC =>
        B.evalBit lam obfC (QuantumState.zero 0)) true).toReal =
      (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun obfC =>
        S.evalBit (encPair encBits encSlotParams
          (obfC, (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idxStar lam, z lam))))))))
          true).toReal := by
    simp_rw [hB_bit]
  rw [← ClassicalEncObf.hybridTuple_self O lam ⟨n lam, C₀ lam⟩ ⟨n lam, C₁ lam⟩ (ℓ lam),
    ← ClassicalEncObf.hybridTuple_zero O lam ⟨n lam, C₀ lam⟩ ⟨n lam, C₁ lam⟩ (ℓ lam)]
  change Real.toNNReal |g lam (ℓ lam) - g lam 0| ≤ _
  by_cases hpos : 0 < ℓ lam
  · have hspec := Classical.choose_spec (abs_sub_le_card_mul_max (ℓ lam) hpos (g lam))
    have hidx_eq : idxStar lam = Classical.choose (abs_sub_le_card_mul_max (ℓ lam) hpos (g lam)) :=
      dite_eq_left hpos
    have ⟨hs0, hs1⟩ := hslot_bind lam (idxStar lam) (hidx_eq ▸ hspec.1)
    rw [hB0, hB1, hs0, hs1]
    have hle : |g lam (ℓ lam) - g lam 0| ≤
        (ℓ lam : ℝ) * |g lam (idxStar lam + 1) - g lam (idxStar lam)| := by
      rw [hidx_eq]; exact hspec.2
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (abs_nonneg _), Real.coe_toNNReal _ (abs_nonneg _)]
    exact hle
  · have h0 : ℓ lam = 0 := by omega
    rw [h0, sub_self, abs_zero, Real.toNNReal_zero]
    exact bot_le

/-- Multi-copy indistinguishability for `QuantumEncObf`: any quantum-encoding iO is
indistinguishable across `ℓ(λ)` independent copies of same-size functionally equivalent circuits. -/
theorem QuantumEncObf.multiCopy_indistinguishable {O : QuantumEncObf}
    (hsec : O.IsIOSecure)
    {n : ℕ → ℕ} (C₀ C₁ : ∀ lam, Circuit Boolean.signature (n lam) 1)
    (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded (fun lam => (C₀ lam).size))
    (hsize : ∀ lam, (C₀ lam).size = (C₁ lam).size)
    (hequiv : ∀ lam x, (C₀ lam).eval Boolean.interpretation x 0 =
      (C₁ lam).eval Boolean.interpretation x 0)
    (ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded (fun lam => (z lam).length))
    (A : QuantumInputQPT) :
    Negligible fun lam =>
      Real.toNNReal
        |(((PMF.iid (O.obfEval lam ⟨n lam, C₀ lam⟩) (ℓ lam)).bind fun f =>
            A.evalBit (encPair encUnary encBits (lam, z lam))
              (QuantumState.tensorTuple f)) true).toReal -
         (((PMF.iid ((O.obfEval lam ⟨n lam, C₁ lam⟩).map
              (QuantumState.cast (q' := O.outWidth lam (n lam) (C₀ lam).size)
                (by dsimp only; rw [hsize lam]))) (ℓ lam)).bind fun f =>
            A.evalBit (encPair encUnary encBits (lam, z lam))
              (QuantumState.tensorTuple f)) true).toReal| := by
  classical
  obtain ⟨S, hS⟩ := O.exists_slotAdversary A
  let g (lam cut : ℕ) : ℝ :=
    (((O.hybridTuple lam (C₀ lam) (C₁ lam) (hsize lam) (ℓ lam) cut).bind fun f =>
      A.evalBit (encPair encUnary encBits (lam, z lam))
        (QuantumState.tensorTuple f)) true).toReal
  have hslot_bind (lam idx : ℕ) (hidx : idx < ℓ lam) :
      (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun ρ =>
        S.evalBit (encSlotParams (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩,
          (ℓ lam, (idx, z lam)))))) ρ) true).toReal = g lam (idx + 1) ∧
      (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun ρ =>
        S.evalBit (encSlotParams (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩,
          (ℓ lam, (idx, z lam)))))) ρ) true).toReal = g lam idx := by
    let q := O.outWidth lam (n lam) (C₀ lam).size
    have hgen (μ : PMF (QuantumState q)) :
        (μ.bind fun ρ => S.evalBit (encSlotParams (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩,
          (ℓ lam, (idx, z lam)))))) ρ) =
        (PMF.piFin (Function.update (fun j : Fin (ℓ lam) =>
          if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
          else if j.val = idx then PMF.pure (QuantumState.zero q)
          else (O.obfEval lam ⟨n lam, C₁ lam⟩).map
            (QuantumState.cast (by dsimp only [q]; rw [hsize lam])))
          ⟨idx, hidx⟩ μ)).bind fun f =>
            A.evalBit (encPair encUnary encBits (lam, z lam)) (QuantumState.tensorTuple f) := by
      simp_rw [QuantumInputQPT.evalBit_eq,
        hS lam (n lam) (C₀ lam) (C₁ lam) (hsize lam) (ℓ lam) idx (z lam) _ hidx, PMF.map_bind]
      have hupd (ρ : QuantumState q) :
          (PMF.piFin (fun j : Fin (ℓ lam) =>
            if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
            else if j.val = idx then PMF.pure ρ
            else (O.obfEval lam ⟨n lam, C₁ lam⟩).map
              (QuantumState.cast (by dsimp only [q]; rw [hsize lam])))) =
          (PMF.piFin (fun j : Fin (ℓ lam) =>
            if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
            else if j.val = idx then PMF.pure (QuantumState.zero q)
            else (O.obfEval lam ⟨n lam, C₁ lam⟩).map
              (QuantumState.cast (by dsimp only [q]; rw [hsize lam])))).map
              (fun f => Function.update f ⟨idx, hidx⟩ ρ) := by
        have h1 := pmf_pi_update_bind (fun j : Fin (ℓ lam) =>
          if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
          else if j.val = idx then PMF.pure (QuantumState.zero q)
          else (O.obfEval lam ⟨n lam, C₁ lam⟩).map
            (QuantumState.cast (by dsimp only [q]; rw [hsize lam])))
          ⟨idx, hidx⟩ (PMF.pure ρ)
        rw [PMF.pure_bind] at h1
        rw [h1]
        congr 1; funext j
        by_cases hj : j = ⟨idx, hidx⟩
        · subst hj; simp
        · have hne : j.val ≠ idx := fun h => hj (Fin.ext h)
          rw [Function.update_of_ne hj]; simp [hne]
      have hassoc :
          (μ.bind fun ρ => (PMF.piFin (fun j : Fin (ℓ lam) =>
            if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
            else if j.val = idx then PMF.pure (QuantumState.zero q)
            else (O.obfEval lam ⟨n lam, C₁ lam⟩).map
              (QuantumState.cast (by dsimp only [q]; rw [hsize lam])))).bind
              fun f => A.evalBit (encPair encUnary encBits (lam, z lam))
                (QuantumState.tensorTuple (Function.update f ⟨idx, hidx⟩ ρ))) =
          (μ.bind fun ρ => (PMF.piFin (fun j : Fin (ℓ lam) =>
            if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
            else if j.val = idx then PMF.pure (QuantumState.zero q)
            else (O.obfEval lam ⟨n lam, C₁ lam⟩).map
              (QuantumState.cast (by dsimp only [q]; rw [hsize lam])))).map
              fun f => Function.update f ⟨idx, hidx⟩ ρ).bind fun f =>
            A.evalBit (encPair encUnary encBits (lam, z lam)) (QuantumState.tensorTuple f) := by
        rw [PMF.bind_bind]
        congr 1; funext ρ
        rw [PMF.bind_map]
        rfl
      trans (μ.bind fun ρ => (PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
          else if j.val = idx then PMF.pure (QuantumState.zero q)
          else (O.obfEval lam ⟨n lam, C₁ lam⟩).map
            (QuantumState.cast (by dsimp only [q]; rw [hsize lam])))).bind fun f =>
            A.evalBit (encPair encUnary encBits (lam, z lam))
              (QuantumState.tensorTuple (Function.update f ⟨idx, hidx⟩ ρ)))
      · congr 1; funext ρ
        rw [hupd ρ, PMF.bind_map]
        congr 1; funext f
        exact (QuantumInputQPT.evalBit_eq _ _ _).symm
      · rw [hassoc, pmf_pi_update_bind]
        congr 1; funext f
        exact QuantumInputQPT.evalBit_eq _ _ _
    constructor
    · rw [hgen (O.obfEval lam ⟨n lam, C₀ lam⟩)]
      dsimp only [g, QuantumEncObf.hybridTuple_eq_piFin]
      congr 5; funext j
      by_cases hj : j = ⟨idx, hidx⟩
      · subst hj; simp
      · have hne : j.val ≠ idx := fun h => hj (Fin.ext h)
        rw [Function.update_of_ne hj]
        have hiff : j.val < idx ↔ j.val < idx + 1 := by omega
        simp [hne, hiff]
    · have hcast_eval :
          ((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun ρ =>
            S.evalBit (encSlotParams (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩,
              (ℓ lam, (idx, z lam)))))) ρ) =
          (((O.obfEval lam ⟨n lam, C₁ lam⟩).map (QuantumState.cast (q' := q)
              (by dsimp only [q]; rw [hsize lam]))).bind
            fun ρ => S.evalBit (encSlotParams (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩,
              (ℓ lam, (idx, z lam)))))) ρ) := by
        rw [PMF.bind_map]
        congr 1; funext ρ
        have : ∀ {a b : ℕ} (hab : a = b) (σ : QuantumState a) (x : List Bool),
            S.evalBit x (σ.cast hab) = S.evalBit x σ := by
          intro a b hab σ x; subst hab; rw [QuantumState.cast_rfl]
        exact (this _ ρ _).symm
      rw [hcast_eval, hgen]
      dsimp only [g, QuantumEncObf.hybridTuple_eq_piFin]
      congr 5; funext j
      by_cases hj : j = ⟨idx, hidx⟩
      · subst hj; simp
      · have hne : j.val ≠ idx := fun h => hj (Fin.ext h)
        rw [Function.update_of_ne hj]
        simp [hne]
  let idxStar (lam : ℕ) : ℕ :=
    if h : 0 < ℓ lam then Classical.choose (abs_sub_le_card_mul_max (ℓ lam) h (g lam)) else 0
  let adv (lam : ℕ) : List Bool :=
    encSlotParams (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idxStar lam, z lam)))))
  have hadv_pb : PolynomiallyBounded (fun lam => (adv lam).length) := by
    have hC0_pb := polyBounded_length_encCircuit C₀ hn hs
    have hC1_pb := polyBounded_length_encCircuit C₁ hn (by simpa only [← hsize] using hs)
    obtain ⟨c0, d0, h0⟩ := polynomiallyBounded_iff_le.mp hC0_pb
    obtain ⟨c1, d1, h1⟩ := polynomiallyBounded_iff_le.mp hC1_pb
    obtain ⟨cℓ, dℓ, hℓb⟩ := polynomiallyBounded_iff_le.mp hℓ
    obtain ⟨cz, dz, hzb⟩ := polynomiallyBounded_iff_le.mp hz
    rw [polynomiallyBounded_iff_le]
    let D := max (max d0 d1) (max dℓ (max dz 1))
    refine ⟨2 + 2 * c0 + 2 * c1 + 4 * cℓ + cz + 12, D, fun lam => ?_⟩
    have hidx_le : idxStar lam ≤ ℓ lam := by
      dsimp only [idxStar]
      split_ifs with h
      · exact le_of_lt (Classical.choose_spec (abs_sub_le_card_mul_max (ℓ lam) h (g lam))).1
      · omega
    have hlen : (adv lam).length =
        2 * lam + 1 + (2 * (Boolean.encCircuit 1 ⟨n lam, C₀ lam⟩).length + 1 +
          (2 * (Boolean.encCircuit 1 ⟨n lam, C₁ lam⟩).length + 1 +
            (2 * ℓ lam + 1 + (2 * idxStar lam + 1 + (z lam).length)))) := by
      simp only [adv, encSlotParams, length_encPair, encUnary_apply, List.length_replicate,
        encBits, Function.Embedding.coe_refl, id_eq]
    rw [hlen]
    have hlamD : lam ≤ (lam + 1) ^ D :=
      le_trans (by simp : lam ≤ (lam + 1) ^ 1) (Nat.pow_le_pow_right (by omega)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have h1D : 1 ≤ (lam + 1) ^ D := one_le_pow₀ (by omega)
    have h0' : (Boolean.encCircuit 1 ⟨n lam, C₀ lam⟩).length ≤ c0 * (lam + 1) ^ D :=
      (h0 lam).trans (Nat.mul_le_mul_left c0
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))))
    have h1' : (Boolean.encCircuit 1 ⟨n lam, C₁ lam⟩).length ≤ c1 * (lam + 1) ^ D :=
      (h1 lam).trans (Nat.mul_le_mul_left c1
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hℓ' : ℓ lam ≤ cℓ * (lam + 1) ^ D :=
      (hℓb lam).trans (Nat.mul_le_mul_left cℓ
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hz' : (z lam).length ≤ cz * (lam + 1) ^ D :=
      (hzb lam).trans (Nat.mul_le_mul_left cz
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))))
    nlinarith
  let S' := S.preprocess dropFrame ComputableInPolyTime.dropFrame
  obtain ⟨B, hB⟩ := exists_nonUniformQPT_of_classicalAdvice S' adv hadv_pb
  have hnegB := hsec n C₀ C₁ hn hs hsize hequiv B
  have hmul := negligible_mul_polyBounded hℓ hnegB
  refine negligible_of_le hmul fun lam => ?_
  have hB_bit {q' : ℕ} (ρ : QuantumState q') :
      B.evalBit lam [] ρ = S.evalBit (adv lam) ρ := by
    rw [NonUniformQPT.evalBit_eq, QuantumInputQPT.evalBit_eq, hB lam ρ,
      QuantumInputQPT.eval_preprocess, dropFrame_encPair_encBits]
  have hB0 : (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun ρ => B.evalBit lam [] ρ) true).toReal =
      (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun ρ => S.evalBit (adv lam) ρ) true).toReal := by
    simp_rw [hB_bit]
  have hB1 : (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun ρ => B.evalBit lam [] ρ) true).toReal =
      (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun ρ => S.evalBit (adv lam) ρ) true).toReal := by
    simp_rw [hB_bit]
  rw [← QuantumEncObf.hybridTuple_self O lam (C₀ lam) (C₁ lam) (hsize lam) (ℓ lam),
    ← QuantumEncObf.hybridTuple_zero O lam (C₀ lam) (C₁ lam) (hsize lam) (ℓ lam)]
  change Real.toNNReal |g lam (ℓ lam) - g lam 0| ≤ _
  by_cases hpos : 0 < ℓ lam
  · have hspec := Classical.choose_spec (abs_sub_le_card_mul_max (ℓ lam) hpos (g lam))
    have hidx_eq : idxStar lam = Classical.choose (abs_sub_le_card_mul_max (ℓ lam) hpos (g lam)) :=
      dite_eq_left hpos
    have ⟨hs0, hs1⟩ := hslot_bind lam (idxStar lam) (hidx_eq ▸ hspec.1)
    rw [hB0, hB1, hs0, hs1]
    have hle : |g lam (ℓ lam) - g lam 0| ≤
        (ℓ lam : ℝ) * |g lam (idxStar lam + 1) - g lam (idxStar lam)| := by
      rw [hidx_eq]; exact hspec.2
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (abs_nonneg _), Real.coe_toNNReal _ (abs_nonneg _)]
    exact hle
  · have h0 : ℓ lam = 0 := by omega
    rw [h0, sub_self, abs_zero, Real.toNNReal_zero]
    exact bot_le

end Papers.arxiv_2506_19542
