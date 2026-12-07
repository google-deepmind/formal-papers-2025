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

public import Papers.arxiv_2510_16420.QuantumResources
public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Mathlib.NumberTheory.Real.Irrational

/-!
# Finite Gate Sets, Syntactic Circuit Descriptors, and Exact Dyadic Representations

This module defines finite gate-set descriptors (`FiniteGateSet`, `PlacedGateDesc`,
`CircuitDesc`), their bitstring encodings and well-formedness predicates, the unitary trace
criterion (`unitary_isIdentity_iff_normSq_trace_eq`), cyclotomic `ℤ[ω]` algebra (`omega8`),
exact dyadic gate sets (`FiniteGateSet.IsExactDyadic`), and the stateless Feynman path-sum
verifier (`pathVerifier`, `pathCoeff`).
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM
open scoped BigOperators Matrix
/-! ### Section 1: Finite Gate Sets and Syntactic Circuit Descriptions -/

/-- A finite gate set `A` equipped with a finite index type, bitstring encoding, gate arities,
and semantic unitary interpretations. -/
structure FiniteGateSet where
  /-- Finite index type naming the gates in the gate set. -/
  Index : Type
  /-- Finiteness of the gate index type. -/
  fintypeIndex : Fintype Index
  /-- Decidable equality on gate indices. -/
  decidableEqIndex : DecidableEq Index
  /-- Bitstring encoding of gate indices. -/
  encIndex : Index ↪ List Bool
  /-- Number of qubits acted upon by each gate. -/
  arity : Index → ℕ
  /-- Semantic unitary interpretation of each gate. -/
  gate : (i : Index) → Gate (arity i)

attribute [instance] FiniteGateSet.fintypeIndex FiniteGateSet.decidableEqIndex

/-- The semantic set of gates in a finite gate set `A`. -/
@[expose] def FiniteGateSet.toSet (A : FiniteGateSet) : Set (Σ k, Gate k) :=
  Set.range fun i => ⟨A.arity i, A.gate i⟩

/-- A syntactic gate placement over a finite gate set `A`, specifying a gate index and target
wire list. -/
structure PlacedGateDesc (A : FiniteGateSet) where
  /-- Index of the gate in `A`. -/
  idx : A.Index
  /-- Target wire indices (in `ℕ`) on which the gate acts. -/
  wires : List ℕ

/-- Bitstring encoding of `PlacedGateDesc A` pairing `A.encIndex` with unary wire indices. -/
@[expose] def encPlacedGateDesc (A : FiniteGateSet) : PlacedGateDesc A ↪ List Bool :=
  (⟨fun g => (g.idx, g.wires), fun g₁ g₂ h => by
    cases g₁; cases g₂; cases h; rfl⟩ : PlacedGateDesc A ↪ A.Index × List ℕ).trans
    (encPair A.encIndex (encList encUnary))

/-- A syntactic quantum circuit over a finite gate set `A` on `width` qubits. -/
structure CircuitDesc (A : FiniteGateSet) where
  /-- Number of qubits in the circuit register. -/
  width : ℕ
  /-- Ordered list of placed gates in the circuit. -/
  gates : List (PlacedGateDesc A)

/-- Bitstring encoding of `CircuitDesc A` with unary qubit count and encoded gate list. -/
@[expose] def encCircuitDesc (A : FiniteGateSet) : CircuitDesc A ↪ List Bool :=
  (⟨fun C => (C.width, C.gates), fun C₁ C₂ h => by
    cases C₁; cases C₂; cases h; rfl⟩ : CircuitDesc A ↪ ℕ × List (PlacedGateDesc A)).trans
    (encPair encUnary (encList (encPlacedGateDesc A)))

/-- Well-formedness of a syntactic gate placement on `width` qubits: exact arity match,
distinct wires, and every wire index strictly below `width`. -/
@[expose] def PlacedGateDesc.WellFormed {A : FiniteGateSet} (width : ℕ)
    (g : PlacedGateDesc A) : Prop :=
  g.wires.length = A.arity g.idx ∧ g.wires.Nodup ∧ ∀ w ∈ g.wires, w < width

/-- Well-formedness of a syntactic circuit description: every gate placement is well-formed. -/
@[expose] def CircuitDesc.WellFormed {A : FiniteGateSet} (C : CircuitDesc A) : Prop :=
  ∀ g ∈ C.gates, g.WellFormed C.width

/-- Decidable Boolean check for `List.Nodup` on `List ℕ`. -/
@[expose] def listNodupBool (l : List ℕ) : Bool :=
  l.zipIdx.all fun p => l.zipIdx.all fun q => !(decide (p.1 = q.1) && decide (p.2 ≠ q.2))

theorem listNodupBool_eq_true_iff (l : List ℕ) : listNodupBool l = true ↔ l.Nodup := by
  unfold listNodupBool
  rw [List.all_eq_true]
  simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    ne_eq, Decidable.not_not, List.mem_zipIdx_iff_getElem?]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h i j hEq
    have h1 := h (l[i.1], i.1) (by simp) (l[j.1], j.1) (by simp)
    rcases h1 with hne | hij
    · exact absurd hEq hne
    · exact Fin.ext hij
  · intro h p hp q hq
    by_cases hEq : p.1 = q.1
    · right
      have hp' : p.2 < l.length := by
        by_contra hge
        have : l[p.2]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [this] at hp; cases hp
      have hq' : q.2 < l.length := by
        by_contra hge
        have : l[q.2]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [this] at hq; cases hq
      have hpe : l[p.2] = p.1 := by
        have := List.getElem?_eq_getElem hp'
        rw [this] at hp; exact Option.some.inj hp
      have hqe : l[q.2] = q.1 := by
        have := List.getElem?_eq_getElem hq'
        rw [this] at hq; exact Option.some.inj hq
      exact congrArg Fin.val (h (a₁ := ⟨p.2, hp'⟩) (a₂ := ⟨q.2, hq'⟩) (by
        dsimp only; rw [hpe, hqe, hEq]))
    · exact Or.inl hEq

/-- Executable Boolean well-formedness check for a gate placement. -/
@[expose] def PlacedGateDesc.wellFormedBool {A : FiniteGateSet} (width : ℕ)
    (g : PlacedGateDesc A) : Bool :=
  decide (g.wires.length = A.arity g.idx) && listNodupBool g.wires &&
    g.wires.all fun w => decide (w < width)

theorem PlacedGateDesc.wellFormedBool_eq_true_iff {A : FiniteGateSet} (width : ℕ)
    (g : PlacedGateDesc A) : g.wellFormedBool width = true ↔ g.WellFormed width := by
  rcases g with ⟨idx, wires⟩
  simp only [PlacedGateDesc.wellFormedBool, PlacedGateDesc.WellFormed, Bool.and_eq_true,
    decide_eq_true_eq, listNodupBool_eq_true_iff, List.all_eq_true, and_assoc]

/-- Executable Boolean well-formedness check for a circuit description. -/
@[expose] def CircuitDesc.wellFormedBool {A : FiniteGateSet} (C : CircuitDesc A) : Bool :=
  C.gates.all fun g => g.wellFormedBool C.width

theorem CircuitDesc.wellFormedBool_eq_true_iff {A : FiniteGateSet} (C : CircuitDesc A) :
    C.wellFormedBool = true ↔ C.WellFormed := by
  rcases C with ⟨width, gates⟩
  simp only [CircuitDesc.wellFormedBool, CircuitDesc.WellFormed, List.all_eq_true,
    PlacedGateDesc.wellFormedBool_eq_true_iff]

/-- Semantic conversion of a syntactic gate placement into a `PlacedGate width`. -/
@[expose] noncomputable def PlacedGateDesc.toPlacedGate? {A : FiniteGateSet} (width : ℕ)
    (g : PlacedGateDesc A) : Option (PlacedGate width) := by
  classical
  exact if h : g.WellFormed width then
    some ⟨A.arity g.idx, A.gate g.idx,
      ⟨fun q => ⟨g.wires[q.1]'(by have := h.1; omega), h.2.2 _ (List.getElem_mem _)⟩,
       fun a b hab => by
         have hval : g.wires[a.1]'(by have := h.1; omega) =
             g.wires[b.1]'(by have := h.1; omega) := congrArg Fin.val hab
         have hfin := (List.nodup_iff_injective_getElem.mp h.2.1)
           (a₁ := ⟨a.1, by have := h.1; omega⟩) (a₂ := ⟨b.1, by have := h.1; omega⟩) hval
         exact Fin.ext (congrArg (Fin.val : Fin g.wires.length → ℕ) hfin)⟩⟩
  else none

/-- Semantic `Circuit C.width` denoted by a syntactic `CircuitDesc A`. -/
@[expose] noncomputable def CircuitDesc.toCircuit {A : FiniteGateSet}
    (C : CircuitDesc A) : Circuit C.width :=
  C.gates.filterMap (PlacedGateDesc.toPlacedGate? C.width)

theorem CircuitDesc.toCircuit_all_mem {A : FiniteGateSet} (C : CircuitDesc A) :
    ∀ g ∈ C.toCircuit, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ A.toSet := by
  classical
  intro g hg
  obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp hg
  unfold PlacedGateDesc.toPlacedGate? at hd
  split_ifs at hd with hwf
  cases hd; exact ⟨d.idx, rfl⟩

/-- The exact quantum circuit identity-testing language over a finite gate set `A`:
well-formed circuits whose semantic unitary equals the identity up to global phase. -/
@[expose] def IsIdentityLang (A : FiniteGateSet) : Set (CircuitDesc A) :=
  {C | C.WellFormed ∧ IsIdentityCircuit C.toCircuit}

/-! ### Section 2: Unitary Trace Criterion -/

/-- A `2^m × 2^m` unitary matrix equals `e^{iθ} I` if and only if `‖Tr(U)‖^2 = 2^(2m)`. -/
theorem unitary_isIdentity_iff_normSq_trace_eq {m : ℕ} (U : Gate m) :
    (∃ θ : ℝ, U.1 = Complex.exp (Complex.I * θ) •
      (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) ↔
      ‖Matrix.trace U.1‖ ^ 2 = (2 : ℝ) ^ (2 * m) := by
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
  have hcard_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  constructor
  · rintro ⟨θ, hθ⟩
    have htr : Matrix.trace U.1 = ((2 : ℂ) ^ m) * Complex.exp (Complex.I * θ) := by
      simp [hθ, Matrix.trace, Matrix.diag]
    rw [htr, norm_mul, norm_pow, Complex.norm_ofNat,
      Complex.norm_exp_I_mul_ofReal, mul_one, ← pow_mul, mul_comm m 2]
  · intro hnormSq
    have hnorm : ‖Matrix.trace U.1‖ = (2 : ℝ) ^ m := by
      have hsq : ‖Matrix.trace U.1‖ ^ 2 = ((2 : ℝ) ^ m) ^ 2 := by
        rw [hnormSq, ← pow_mul, mul_comm 2 m]
      nlinarith [norm_nonneg (Matrix.trace U.1), hcard_pos]
    have hcol (x : Fin m → Bool) : ∑ y : Fin m → Bool, ‖U.1 y x‖ ^ 2 = 1 := by
      have hmul := congrArg (fun M : Matrix _ _ ℂ => M x x)
        (Matrix.mem_unitaryGroup_iff'.mp U.2)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hmul
      have hre := congrArg Complex.re hmul
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hdiag_le (x : Fin m → Bool) : ‖U.1 x x‖ ≤ 1 := by
      have hle : ‖U.1 x x‖ ^ 2 ≤ 1 := by
        rw [← hcol x]
        exact Finset.single_le_sum (fun y _ => sq_nonneg ‖U.1 y x‖) (Finset.mem_univ x)
      nlinarith [norm_nonneg (U.1 x x)]
    have hz_ne : Matrix.trace U.1 ≠ 0 := by
      intro hz; rw [hz, norm_zero] at hnorm; linarith
    let u : ℂ := Matrix.trace U.1 / (‖Matrix.trace U.1‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, Complex.norm_real, div_self (ne_of_gt (norm_pos_iff.mpr hz_ne))]
    have hu_mul_tr : star u * Matrix.trace U.1 = (‖Matrix.trace U.1‖ : ℂ) := by
      simp only [u, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', sq]
      field_simp [show (‖Matrix.trace U.1‖ : ℂ) ≠ 0 from
        Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hz_ne))]
    have hre_le (x : Fin m → Bool) : (star u * U.1 x x).re ≤ 1 := by
      calc (star u * U.1 x x).re ≤ ‖star u * U.1 x x‖ := Complex.re_le_norm _
        _ = ‖star u‖ * ‖U.1 x x‖ := norm_mul _ _
        _ = ‖U.1 x x‖ := by rw [norm_star, hu_norm, one_mul]
        _ ≤ 1 := hdiag_le x
    have hsum_zero : ∑ x : Fin m → Bool, (1 - (star u * U.1 x x).re) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Complex.re_sum, ← Finset.mul_sum]
      change (Fintype.card (Fin m → Bool) : ℝ) - (star u * Matrix.trace U.1).re = 0
      rw [hu_mul_tr, Complex.ofReal_re, hnorm, hcard, sub_self]
    have hre_eq (x : Fin m → Bool) : (star u * U.1 x x).re = 1 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sub_nonneg.mpr (hre_le y))).mp
        hsum_zero x (Finset.mem_univ x)
      linarith
    have hdiag_eq (x : Fin m → Bool) : U.1 x x = u := by
      have hnorm_su : ‖star u * U.1 x x‖ = 1 := by
        have h1 : 1 ≤ ‖star u * U.1 x x‖ := by rw [← hre_eq x]; exact Complex.re_le_norm _
        have h2 : ‖star u * U.1 x x‖ ≤ 1 := by
          rw [norm_mul, norm_star, hu_norm, one_mul]; exact hdiag_le x
        linarith
      have him_eq : (star u * U.1 x x).im = 0 := by
        have hnsq : (star u * U.1 x x).re * (star u * U.1 x x).re +
            (star u * U.1 x x).im * (star u * U.1 x x).im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm_su, one_pow]
        rw [hre_eq x] at hnsq
        nlinarith
      have hsu : star u * U.1 x x = 1 := Complex.ext (hre_eq x) him_eq
      have hu_mul : u * star u = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hu_norm, Complex.ofReal_one, one_pow]
      calc U.1 x x = (u * star u) * U.1 x x := by rw [hu_mul, one_mul]
        _ = u * (star u * U.1 x x) := by ring
        _ = u := by rw [hsu, mul_one]
    have hoff_eq (y x : Fin m → Bool) (hne : y ≠ x) : U.1 y x = 0 := by
      have hsum_erase : ∑ z ∈ Finset.univ.erase x, ‖U.1 z x‖ ^ 2 = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun z => ‖U.1 z x‖ ^ 2) (Finset.mem_univ x)
        rw [hcol x, hdiag_eq x, hu_norm, one_pow] at hsplit
        linarith
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg ‖U.1 z x‖)).mp
        hsum_erase y (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
    refine ⟨Complex.arg u, ?_⟩
    have hu_exp : Complex.exp (Complex.I * (Complex.arg u : ℂ)) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h
    rw [hu_exp]
    ext y x
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : y = x
    · subst h; simp [hdiag_eq y]
    · simp [h, hoff_eq y x h]

theorem isIdentityCircuit_iff_normSq_trace_eq {m : ℕ} (C : Circuit m) :
    IsIdentityCircuit C ↔ ‖Matrix.trace C.matrix.1‖ ^ 2 = (2 : ℝ) ^ (2 * m) := by
  rw [isIdentityCircuit_iff_matrix, unitary_isIdentity_iff_normSq_trace_eq]

/-! ### Section 3: Cyclotomic `ℤ[ω]` Algebra and Exact Dyadic Gate Sets -/

/-- Primitive 8th root of unity `ω = exp(iπ/4) = (1 + i) / √2`. -/
@[expose] noncomputable def omega8 : ℂ := Complex.exp (Complex.I * (Real.pi / 4))

theorem omega8_eq :
    omega8 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  unfold omega8
  rw [mul_comm, Complex.exp_mul_I]
  norm_cast
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

theorem omega8_sq : omega8 ^ 2 = Complex.I := by
  rw [omega8_eq]
  have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    norm_cast; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  calc (((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 2
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 * (1 + Complex.I ^ 2) +
          2 * Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 := by ring
    _ = Complex.I := by rw [Complex.I_sq, hsq]; ring

theorem omega8_cube :
    omega8 ^ 3 = -((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  calc omega8 ^ 3 = omega8 ^ 2 * omega8 := by ring
    _ = Complex.I * (((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by
      rw [omega8_sq, omega8_eq]
    _ = -((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring

theorem omega8_pow_four : omega8 ^ 4 = -1 := by
  calc omega8 ^ 4 = (omega8 ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [omega8_sq]
    _ = -1 := Complex.I_sq

theorem omega8_pow_eight : omega8 ^ 8 = 1 := by
  calc omega8 ^ 8 = (omega8 ^ 4) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [omega8_pow_four]
    _ = 1 := by ring

theorem omega8_pow_eq_sign_mul (e : ℕ) :
    omega8 ^ e = (-1 : ℂ) ^ ((e % 8) / 4) * omega8 ^ (e % 4) := by
  have hdiv : e = 8 * (e / 8) + e % 8 := (Nat.div_add_mod e 8).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, omega8_pow_eight, one_pow, one_mul]
  have hlt : e % 8 < 8 := Nat.mod_lt e (by norm_num)
  have hmod4 : e % 4 = (e % 8) % 4 := by omega
  rw [hmod4]
  set r := e % 8
  interval_cases r <;>
    simp only [Nat.reduceDiv, Nat.reduceMod, pow_zero, pow_one, one_mul, neg_mul, omega8_pow_four]
  · calc omega8 ^ 5 = omega8 ^ 4 * omega8 := by ring
      _ = -omega8 := by rw [omega8_pow_four]; ring
  · calc omega8 ^ 6 = omega8 ^ 4 * omega8 ^ 2 := by ring
      _ = -(omega8 ^ 2) := by rw [omega8_pow_four]; ring
  · calc omega8 ^ 7 = omega8 ^ 4 * omega8 ^ 3 := by ring
      _ = -(omega8 ^ 3) := by rw [omega8_pow_four]; ring

/-- Squared norm of a cyclotomic integer `t₀ + t₁ ω + t₂ ω² + t₃ ω³ ∈ ℤ[ω]` as `A + B √2`. -/
theorem normSq_cyclotomic8 (t0 t1 t2 t3 : ℤ) :
    ‖(t0 : ℂ) + t1 * omega8 + t2 * omega8 ^ 2 + t3 * omega8 ^ 3‖ ^ 2 =
      ((t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2 : ℤ) : ℝ) +
        ((t0 * t1 + t1 * t2 + t2 * t3 - t3 * t0 : ℤ) : ℝ) * Real.sqrt 2 := by
  set z : ℂ := (t0 : ℂ) + t1 * omega8 + t2 * omega8 ^ 2 + t3 * omega8 ^ 3
  have hre : z.re = (t0 : ℝ) + ((t1 : ℝ) - (t3 : ℝ)) * (Real.sqrt 2 / 2) := by
    dsimp only [z]
    rw [omega8_sq, omega8_cube, omega8_eq]
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re]
    ring
  have him : z.im = (t2 : ℝ) + ((t1 : ℝ) + (t3 : ℝ)) * (Real.sqrt 2 / 2) := by
    dsimp only [z]
    rw [omega8_sq, omega8_cube, omega8_eq]
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_im]
    ring
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  push_cast
  nlinarith [hsq]

/-- Linear independence of `1` and `√2` over `ℤ` (from `irrational_sqrt_two`). -/
theorem int_add_int_mul_sqrt_two_eq_iff (a b c : ℤ) :
    (a : ℝ) + (b : ℝ) * Real.sqrt 2 = (c : ℝ) ↔ a = c ∧ b = 0 := by
  constructor
  · intro h
    have hb : b = 0 := by
      by_contra hne
      have hbr : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
      have hrat : Real.sqrt 2 = (((c - a : ℤ) / b : ℚ) : ℝ) := by
        push_cast; field_simp [hbr]; linarith
      exact irrational_sqrt_two ⟨((c - a : ℤ) / b : ℚ), hrat.symm⟩
    subst hb
    simp only [Int.cast_zero, zero_mul, add_zero] at h
    exact ⟨Int.cast_injective h, rfl⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Value of a single branch term in an exact dyadic matrix decomposition:
`none ↦ 0`, `some (s, e) ↦ (-1)^s · ω^e`. -/
@[expose] noncomputable def dyadicTermVal : Option (Bool × Fin 4) → ℂ
  | none => 0
  | some (s, e) => (if s then (-1 : ℂ) else 1) * omega8 ^ e.1

/-- An exact dyadic presentation of a finite gate set `A` over `ℤ[1/2, e^{iπ/4}]`: each matrix
entry of `2^(dyadicShift i) · A.gate i` is presented as a fixed-width sum over `2^branchBits`
signed powers of `ω = e^{iπ/4}` (or `0`). -/
structure FiniteGateSet.IsExactDyadic (A : FiniteGateSet) where
  /-- Dyadic denominator exponent `k_i` such that `2^(k_i) · A.gate i` lies in `ℤ[ω]`. -/
  dyadicShift : A.Index → ℕ
  /-- Number of branching bits per gate entry in the cyclotomic path sum. -/
  branchBits : ℕ
  /-- Individual signed `ω`-power term (or `none` for `0`) for each branch index. -/
  term : (i : A.Index) → (Fin (A.arity i) → Bool) → (Fin (A.arity i) → Bool) →
    (Fin branchBits → Bool) → Option (Bool × Fin 4)
  /-- Exact equality between the scaled matrix entry and the sum of its branch terms. -/
  entry_eq : ∀ i v u,
    (2 : ℂ) ^ dyadicShift i * (A.gate i : Matrix _ _ ℂ) v u =
      ∑ r : Fin branchBits → Bool, dyadicTermVal (term i v u r)

/-! ### Section 4: Stateless Feynman Path-Sum Representation -/

/-- Total dyadic scaling exponent `K(C) = ∑_{g ∈ C} dyadicShift(g.idx)`. -/
@[expose] def dyadicShiftTotal (A : FiniteGateSet) (hd : A.IsExactDyadic)
    (C : CircuitDesc A) : ℕ :=
  (C.gates.map fun g => hd.dyadicShift g.idx).sum

/-- Length of a Feynman trajectory witness `(x₀, r₀, x₁, r₁, ..., x_{L-1}, r_{L-1})`. -/
@[expose] def pathWitnessLen (A : FiniteGateSet) (hd : A.IsExactDyadic)
    (C : CircuitDesc A) : ℕ :=
  if C.gates.isEmpty then C.width else C.gates.length * (C.width + hd.branchBits)

/-- Local step lookup `hd.term g.idx v u r` at gate `(g, t)` along witness `w`. -/
@[expose] def pathStepTerm (A : FiniteGateSet) (hd : A.IsExactDyadic)
    (C : CircuitDesc A) (w : List Bool) (g : PlacedGateDesc A) (t : ℕ) :
    Option (Bool × Fin 4) :=
  let L := C.gates.length
  let stride := C.width + hd.branchBits
  let baseU := t * stride
  let baseV := ((t + 1) % L) * stride
  let u : Fin (A.arity g.idx) → Bool := fun q => w.getD (baseU + g.wires.getD q.1 0) false
  let v : Fin (A.arity g.idx) → Bool := fun q => w.getD (baseV + g.wires.getD q.1 0) false
  let r : Fin hd.branchBits → Bool := fun q => w.getD (baseU + C.width + q.1) false
  hd.term g.idx v u r

/-- Stateless polynomial-time verifier accepting trajectories `w` with exact final sign `sign`
and reduced cyclotomic exponent `rem ∈ {0, 1, 2, 3}`. -/
@[expose] def pathVerifier (A : FiniteGateSet) (hd : A.IsExactDyadic)
    (sign : Bool) (rem : Fin 4) (p : CircuitDesc A × List Bool) : Bool :=
  let C := p.1
  let w := p.2
  if C.gates.isEmpty then
    (!sign) && decide (rem.1 = 0)
  else
    let L := C.gates.length
    let stride := C.width + hd.branchBits
    let frameOk := C.gates.zipIdx.all fun gt =>
      (List.range C.width).all fun j =>
        if gt.1.wires.any (fun wire => decide (wire = j)) then true
        else decide (w.getD (gt.2 * stride + j) false =
          w.getD (((gt.2 + 1) % L) * stride + j) false)
    let allSome := C.gates.zipIdx.all fun gt => (pathStepTerm A hd C w gt.1 gt.2).isSome
    let sCount := C.gates.zipIdx.countP fun gt =>
      match pathStepTerm A hd C w gt.1 gt.2 with
      | some (true, _) => true
      | _ => false
    let e1 := C.gates.zipIdx.countP fun gt =>
      match pathStepTerm A hd C w gt.1 gt.2 with
      | some (_, e) => decide (e.1 = 1)
      | _ => false
    let e2 := C.gates.zipIdx.countP fun gt =>
      match pathStepTerm A hd C w gt.1 gt.2 with
      | some (_, e) => decide (e.1 = 2)
      | _ => false
    let e3 := C.gates.zipIdx.countP fun gt =>
      match pathStepTerm A hd C w gt.1 gt.2 with
      | some (_, e) => decide (e.1 = 3)
      | _ => false
    let eSum := e1 + 2 * e2 + 3 * e3
    let totSign := decide ((sCount + (eSum % 8) / 4) % 2 = 1)
    let totRem := eSum % 4
    frameOk && allSome && decide (totSign = sign) && decide (totRem = rem.1)

/-- The `GapP` integer coefficient `T_rem(C) = N⁺_rem(C) - N⁻_rem(C)` of `ω^rem` in
`2^K · Tr(C.matrix)`. -/
@[expose] def pathCoeff (A : FiniteGateSet) (hd : A.IsExactDyadic)
    (rem : Fin 4) (C : CircuitDesc A) : ℤ :=
  (acceptCount (pathVerifier A hd false rem) C (pathWitnessLen A hd C) : ℤ) -
    (acceptCount (pathVerifier A hd true rem) C (pathWitnessLen A hd C) : ℤ)

theorem FiniteGateSet.toSet_def (A : FiniteGateSet) :
    A.toSet = Set.range (fun i => (⟨A.arity i, A.gate i⟩ : Σ k, Gate k)) :=
  rfl

theorem listNodupBool_def (l : List ℕ) :
    listNodupBool l =
      l.zipIdx.all fun p => l.zipIdx.all fun q => !(decide (p.1 = q.1) && decide (p.2 ≠ q.2)) :=
  rfl

theorem PlacedGateDesc.toPlacedGate?_def {A : FiniteGateSet} (width : ℕ)
    (g : PlacedGateDesc A) :
    g.toPlacedGate? width = by
      classical
      exact if h : g.WellFormed width then
        some ⟨A.arity g.idx, A.gate g.idx,
          ⟨fun q => ⟨g.wires[q.1]'(by have := h.1; omega), h.2.2 _ (List.getElem_mem _)⟩,
           fun a b hab => by
             have hval : g.wires[a.1]'(by have := h.1; omega) =
                 g.wires[b.1]'(by have := h.1; omega) := congrArg Fin.val hab
             have hfin := (List.nodup_iff_injective_getElem.mp h.2.1)
               (a₁ := ⟨a.1, by have := h.1; omega⟩) (a₂ := ⟨b.1, by have := h.1; omega⟩) hval
             exact Fin.ext (congrArg (Fin.val : Fin g.wires.length → ℕ) hfin)⟩⟩
      else none :=
  rfl

theorem CircuitDesc.toCircuit_def {A : FiniteGateSet} (C : CircuitDesc A) :
    C.toCircuit = C.gates.filterMap (PlacedGateDesc.toPlacedGate? C.width) :=
  rfl

theorem mem_IsIdentityLang_iff {A : FiniteGateSet} (C : CircuitDesc A) :
    C ∈ IsIdentityLang A ↔ C.WellFormed ∧ IsIdentityCircuit C.toCircuit := by rfl

theorem omega8_def : omega8 = Complex.exp (Complex.I * (Real.pi / 4)) := rfl

theorem dyadicTermVal_none : dyadicTermVal none = 0 := rfl

theorem dyadicTermVal_some (s : Bool) (e : Fin 4) :
    dyadicTermVal (some (s, e)) = (if s then (-1 : ℂ) else 1) * omega8 ^ e.1 :=
  rfl

theorem dyadicShiftTotal_def (A : FiniteGateSet) (hd : A.IsExactDyadic) (C : CircuitDesc A) :
    dyadicShiftTotal A hd C = (C.gates.map fun g => hd.dyadicShift g.idx).sum :=
  rfl

theorem pathWitnessLen_def (A : FiniteGateSet) (hd : A.IsExactDyadic) (C : CircuitDesc A) :
    pathWitnessLen A hd C =
      if C.gates.isEmpty then C.width else C.gates.length * (C.width + hd.branchBits) :=
  rfl

theorem pathStepTerm_def (A : FiniteGateSet) (hd : A.IsExactDyadic)
    (C : CircuitDesc A) (w : List Bool) (g : PlacedGateDesc A) (t : ℕ) :
    pathStepTerm A hd C w g t =
      let L := C.gates.length
      let stride := C.width + hd.branchBits
      let baseU := t * stride
      let baseV := ((t + 1) % L) * stride
      let u : Fin (A.arity g.idx) → Bool := fun q => w.getD (baseU + g.wires.getD q.1 0) false
      let v : Fin (A.arity g.idx) → Bool := fun q => w.getD (baseV + g.wires.getD q.1 0) false
      let r : Fin hd.branchBits → Bool := fun q => w.getD (baseU + C.width + q.1) false
      hd.term g.idx v u r :=
  rfl

theorem pathVerifier_def (A : FiniteGateSet) (hd : A.IsExactDyadic)
    (sign : Bool) (rem : Fin 4) (p : CircuitDesc A × List Bool) :
    pathVerifier A hd sign rem p =
      let C := p.1
      let w := p.2
      if C.gates.isEmpty then
        (!sign) && decide (rem.1 = 0)
      else
        let L := C.gates.length
        let stride := C.width + hd.branchBits
        let frameOk := C.gates.zipIdx.all fun gt =>
          (List.range C.width).all fun j =>
            if gt.1.wires.any (fun wire => decide (wire = j)) then true
            else decide (w.getD (gt.2 * stride + j) false =
              w.getD (((gt.2 + 1) % L) * stride + j) false)
        let allSome := C.gates.zipIdx.all fun gt => (pathStepTerm A hd C w gt.1 gt.2).isSome
        let sCount := C.gates.zipIdx.countP fun gt =>
          match pathStepTerm A hd C w gt.1 gt.2 with
          | some (true, _) => true
          | _ => false
        let e1 := C.gates.zipIdx.countP fun gt =>
          match pathStepTerm A hd C w gt.1 gt.2 with
          | some (_, e) => decide (e.1 = 1)
          | _ => false
        let e2 := C.gates.zipIdx.countP fun gt =>
          match pathStepTerm A hd C w gt.1 gt.2 with
          | some (_, e) => decide (e.1 = 2)
          | _ => false
        let e3 := C.gates.zipIdx.countP fun gt =>
          match pathStepTerm A hd C w gt.1 gt.2 with
          | some (_, e) => decide (e.1 = 3)
          | _ => false
        let eSum := e1 + 2 * e2 + 3 * e3
        let totSign := decide ((sCount + (eSum % 8) / 4) % 2 = 1)
        let totRem := eSum % 4
        frameOk && allSome && decide (totSign = sign) && decide (totRem = rem.1) :=
  rfl

theorem PlacedGateDesc.toPlacedGate?_isSome_of_wf {A : FiniteGateSet} {width : ℕ}
    {g : PlacedGateDesc A} (h : g.WellFormed width) :
    (g.toPlacedGate? width).isSome = true := by
  classical
  unfold PlacedGateDesc.toPlacedGate?
  rw [dite_eq_left h]; rfl

theorem pathVerifier_of_isEmpty (A : FiniteGateSet) (hd : A.IsExactDyadic)
    (sign : Bool) (rem : Fin 4) {C : CircuitDesc A} (h : C.gates.isEmpty = true) (w : List Bool) :
    pathVerifier A hd sign rem (C, w) = ((!sign) && decide (rem.1 = 0)) := by
  rw [pathVerifier_def A hd sign rem (C, w)]
  simp [h]

theorem pathVerifier_of_not_isEmpty (A : FiniteGateSet) (hd : A.IsExactDyadic)
    (sign : Bool) (rem : Fin 4) {C : CircuitDesc A} (h : ¬ C.gates.isEmpty = true) (w : List Bool) :
    pathVerifier A hd sign rem (C, w) =
      let L := C.gates.length
      let stride := C.width + hd.branchBits
      let frameOk := C.gates.zipIdx.all fun gt =>
        (List.range C.width).all fun j =>
          if gt.1.wires.any (fun wire => decide (wire = j)) then true
          else decide (w.getD (gt.2 * stride + j) false =
            w.getD (((gt.2 + 1) % L) * stride + j) false)
      let allSome := C.gates.zipIdx.all fun gt => (pathStepTerm A hd C w gt.1 gt.2).isSome
      let sCount := C.gates.zipIdx.countP fun gt =>
        match pathStepTerm A hd C w gt.1 gt.2 with
        | some (true, _) => true
        | _ => false
      let e1 := C.gates.zipIdx.countP fun gt =>
        match pathStepTerm A hd C w gt.1 gt.2 with
        | some (_, e) => decide (e.1 = 1)
        | _ => false
      let e2 := C.gates.zipIdx.countP fun gt =>
        match pathStepTerm A hd C w gt.1 gt.2 with
        | some (_, e) => decide (e.1 = 2)
        | _ => false
      let e3 := C.gates.zipIdx.countP fun gt =>
        match pathStepTerm A hd C w gt.1 gt.2 with
        | some (_, e) => decide (e.1 = 3)
        | _ => false
      let eSum := e1 + 2 * e2 + 3 * e3
      let totSign := decide ((sCount + (eSum % 8) / 4) % 2 = 1)
      let totRem := eSum % 4
      frameOk && allSome && decide (totSign = sign) && decide (totRem = rem.1) := by
  simp [pathVerifier, h]

end Papers.arxiv_2510_16420
