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

public import Papers.arxiv_2506_19542.DiO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind

/-!
# Multi-Copy Single-Point Differing-Inputs Extraction

This module reduces `ℓ(λ)`-copy single-point distinguishers to single-copy distinguishers via
random slot sampling (`ProbComp.sampleUniformInterval`) and `exists_slotAdversary`, proving
multi-copy single-point diO extraction on unpadded `(X, Y, Z)`-iO for hybrid-sized circuits
(as used in `thm:main`).

## Main results

* `ClassicalEncObf.lem_diO_multiCopy_of_hybrids`, `QuantumEncObf.lem_diO_multiCopy_of_hybrids`:
  multi-copy single-point diO extraction for unpadded `(X, Y, Z)`-iO on hybrid-sized circuits.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Quantum Cslib.Probability Cslib.Crypto
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Multi-Copy Hybrid-Sized Single-Point diO Extraction (for `thm:main`) -/

/-- Helper: averaging the adjacent differences `g i - g (i + 1)` over uniform `i : Fin ℓ` equals
`(g 0 - g ℓ) / ℓ`. -/
private theorem uniform_telescoping_sub (ℓ : ℕ) [NeZero ℓ] (g : ℕ → ℝ) :
    ((Finset.univ : Finset (Fin ℓ)).sum fun i => (1 / (ℓ : ℝ)) * g i.val) -
      ((Finset.univ : Finset (Fin ℓ)).sum fun i => (1 / (ℓ : ℝ)) * g (i.val + 1)) =
      (g 0 - g ℓ) / (ℓ : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  have hfactor : ∀ i : Fin ℓ, (1 / (ℓ : ℝ)) * g i.val - (1 / (ℓ : ℝ)) * g (i.val + 1) =
      (1 / (ℓ : ℝ)) * (g i.val - g (i.val + 1)) := fun i => by ring
  simp_rw [hfactor, ← Finset.mul_sum]
  have htel : (∑ i : Fin ℓ, (g i.val - g (i.val + 1))) = g 0 - g ℓ := by
    have hpos : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
    clear hfactor
    induction ℓ with
    | zero => omega
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      by_cases hk : k = 0
      · subst hk; simp
      · have hprev := ih (by omega)
        simp only [Fin.val_castSucc, Fin.val_last]
        linarith
  rw [htel]; ring

/-- Helper: real value of `(PMF.uniformOfFintype (Fin ℓ)).bind k true` as a uniform average. -/
private theorem uniformOfFintype_bind_toReal (ℓ : ℕ) [NeZero ℓ] (k : Fin ℓ → PMF Bool) :
    (((PMF.uniformOfFintype (Fin ℓ)).bind k) true).toReal =
      ∑ i : Fin ℓ, (1 / (ℓ : ℝ)) * (k i true).toReal := by
  rw [PMF.bind_apply, tsum_fintype]
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)),
      PMF.uniformOfFintype (Fin ℓ) i * k i true ≠ ⊤ := fun i _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Helper: padding `B` to `B.size + B'.size + 4 * B.1 + 8` is polynomial-time computable. -/
private theorem computableInPolyTime_padToHybrid :
    ComputableInPolyTime
      (fun p : BoolCircuit × BoolCircuit =>
        (⟨p.1.1, padCircuit p.1.2 (p.1.2.size + p.2.2.size + 4 * p.1.1 + 8)⟩ : BoolCircuit))
      (encPair (Boolean.encCircuit 1) (Boolean.encCircuit 1)) (Boolean.encCircuit 1) := by
  have h0 := ComputableInPolyTime.fst (Boolean.encCircuit 1) (Boolean.encCircuit 1)
  have h1 := ComputableInPolyTime.snd (Boolean.encCircuit 1) (Boolean.encCircuit 1)
  have hsz := (((computableInPolyTime_circuit_size.comp h0).unary_add'
    (computableInPolyTime_circuit_size.comp h1)).unary_add'
    ((ComputableInPolyTime.const 4).unary_mul'
      (computableInPolyTime_circuit_inLen.comp h0))).unary_add' (.const 8)
  exact computableInPolyTime_padCircuit h0 hsz

/-- Helper: upper bound `2 * (1 / 2) ^ (2 * lam + 8) ≤ 1 / (2 * ℓ(lam) * (p(lam) + 1))` for all
sufficiently large `lam`. -/
private theorem eventually_two_pow_le_inv_poly {ℓ : ℕ → ℕ} (hℓ : PolynomiallyBounded ℓ)
    (hℓ_pos : ∀ lam, 0 < ℓ lam) (p : Polynomial ℕ) :
    ∃ N : ℕ, ∀ lam ≥ N,
      2 * (1 / 2 : ℝ) ^ (2 * lam + 8) ≤ 1 / (2 * ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1))) := by
  have hgeom : Negligible fun lam => ((1 / 2 : ℝ≥0) ^ lam) :=
    negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hpoly : PolynomiallyBounded fun lam => 4 * (ℓ lam + 1) * (p.eval lam + 1) := by
    obtain ⟨cℓ, dℓ, hℓb⟩ := polynomiallyBounded_iff_le.mp hℓ
    obtain ⟨gp, hgp, hple⟩ := (computableInPolyTime_poly_eval p).polyBounded
    obtain ⟨cp, dp, hcp⟩ := polynomiallyBounded_iff_le.mp hgp
    rw [polynomiallyBounded_iff_le]
    refine ⟨4 * (cℓ + 1) * (cp + 1), dℓ + dp, fun lam => ?_⟩
    have h1 := hℓb lam
    have h2 : p.eval lam ≤ cp * (lam + 1) ^ dp := by
      have := hple lam
      simp only [encUnary_apply, List.length_replicate] at this
      exact le_trans this (hcp lam)
    have hp1 : 1 ≤ (lam + 1) ^ dℓ := one_le_pow₀ (by omega)
    have hp2 : 1 ≤ (lam + 1) ^ dp := one_le_pow₀ (by omega)
    have ha : ℓ lam + 1 ≤ (cℓ + 1) * (lam + 1) ^ dℓ := by nlinarith
    have hb : p.eval lam + 1 ≤ (cp + 1) * (lam + 1) ^ dp := by nlinarith
    have hmul := Nat.mul_le_mul ha hb
    calc 4 * (ℓ lam + 1) * (p.eval lam + 1)
        = 4 * ((ℓ lam + 1) * (p.eval lam + 1)) := by ring
      _ ≤ 4 * (((cℓ + 1) * (lam + 1) ^ dℓ) * ((cp + 1) * (lam + 1) ^ dp)) :=
          Nat.mul_le_mul_left 4 hmul
      _ = 4 * (cℓ + 1) * (cp + 1) * (lam + 1) ^ (dℓ + dp) := by rw [pow_add]; ring
  have hev := Filter.eventually_atTop.mp
    (hgeom.eventually_le_inv_polynomial hpoly (fun _ => by positivity))
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun lam hlam => ?_⟩
  have h1 := hN lam hlam
  have hpow_le : 2 * (1 / 2 : ℝ) ^ (2 * lam + 8) ≤ (1 / 2 : ℝ) ^ lam := by
    have hle : lam + 1 ≤ 2 * lam + 8 := by omega
    have h2 : (1 / 2 : ℝ) ^ (2 * lam + 8) ≤ (1 / 2 : ℝ) ^ (lam + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    have h3 : 2 * (1 / 2 : ℝ) ^ (lam + 1) = (1 / 2 : ℝ) ^ lam := by
      rw [pow_succ]; ring
    linarith
  push_cast at h1
  have hden_pos : (0 : ℝ) < 2 * ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1)) := by
    have : (0 : ℝ) < (ℓ lam : ℝ) := by exact_mod_cast hℓ_pos lam
    positivity
  have hden_le : 2 * ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1)) ≤
      4 * ((ℓ lam : ℝ) + 1) * (((p.eval lam : ℕ) : ℝ) + 1) := by
    nlinarith
  exact le_trans (le_trans hpow_le h1) (one_div_le_one_div_of_le hden_pos hden_le)

/-- Helper: given `PolynomiallyBounded ℓ` and `p : Polynomial ℕ`, construct `p' : Polynomial ℕ`
such that `4 * ℓ lam * (p.eval lam + 1) ≤ p'.eval lam + 1` for all `lam`. -/
private theorem exists_poly_mul_bound {ℓ : ℕ → ℕ} (hℓ : PolynomiallyBounded ℓ) (p : Polynomial ℕ) :
    ∃ p' : Polynomial ℕ, ∀ lam, 4 * ℓ lam * (p.eval lam + 1) ≤ p'.eval lam + 1 := by
  obtain ⟨cℓ, dℓ, hℓb⟩ := polynomiallyBounded_iff_le.mp hℓ
  refine ⟨Polynomial.C (4 * cℓ) * (Polynomial.X + 1) ^ dℓ * (p + 1), fun lam => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have h1 := hℓb lam
  have h2 : 4 * ℓ lam * (p.eval lam + 1) ≤ 4 * cℓ * (lam + 1) ^ dℓ * (p.eval lam + 1) := by
    have : 4 * ℓ lam ≤ 4 * cℓ * (lam + 1) ^ dℓ := by nlinarith
    exact Nat.mul_le_mul_right _ this
  omega

/-- Multi-copy single-point diO extraction for unpadded `ClassicalEncObf` on hybrid-sized circuits:
if a uniform `ClassicalQPT` adversary `A` distinguishes `ℓ(λ)` copies of `C₁` from `ℓ(λ)` copies of
`C₀` by `≥ 1 / (p(λ) + 1)`, where `C_b = padCircuit B_b (|B₀| + |B₁| + 4n + 8)`, then a uniform
`ClassicalQPT` extractor `Ext` recovers the unique differing input with probability `≥ 1/2`. -/
theorem ClassicalEncObf.lem_diO_multiCopy_of_hybrids {X Y : Mode} {O : ClassicalEncObf X Y}
    (hsec : O.IsIOSecure)
    (ℓ : ℕ → ℕ) (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓ_pos : ∀ lam, 0 < ℓ lam) (A : ClassicalQPT) (p : Polynomial ℕ) :
    ∃ Ext : ClassicalQPT,
      ∀ (n : ℕ → ℕ) (B₀ B₁ : ∀ lam, Circuit Boolean.signature (n lam) 1),
        PolynomiallyBounded n →
        PolynomiallyBounded (fun lam => (B₀ lam).size) →
        PolynomiallyBounded (fun lam => (B₁ lam).size) →
        (∀ lam (x y : BitString (n lam)),
          (B₀ lam).eval Boolean.interpretation x 0 ≠ (B₁ lam).eval Boolean.interpretation x 0 →
          (B₀ lam).eval Boolean.interpretation y 0 ≠ (B₁ lam).eval Boolean.interpretation y 0 →
          x = y) →
        ∀ (z : ℕ → List Bool), PolynomiallyBounded (fun lam => (z lam).length) →
        ∃ N : ℕ, ∀ lam ≥ N,
          let S := (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8
          1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
            (((PMF.iid (O.obfEval lam ⟨n lam, padCircuit (B₁ lam) S⟩) (ℓ lam)).bind fun v =>
              A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
                (lam, (List.ofFn v, z lam)))) true).toReal -
            (((PMF.iid (O.obfEval lam ⟨n lam, padCircuit (B₀ lam) S⟩) (ℓ lam)).bind fun v =>
              A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
                (lam, (List.ofFn v, z lam)))) true).toReal →
          (1 / 2 : ℝ) ≤
            ((Ext.eval (encPair encUnary
                (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
                (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam))))).toOuterMeasure
              { w | ∃ x : BitString (n lam), w = List.ofFn x ∧
                (B₀ lam).eval Boolean.interpretation x 0 ≠
                  (B₁ lam).eval Boolean.interpretation x 0 }).toReal := by
  have hℓ_pb : PolynomiallyBounded ℓ := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hℓ_pt
    rw [polynomiallyBounded_iff_le]
    refine ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  obtain ⟨Sslot, hSslot⟩ := O.exists_slotAdversary A
  let EDiO := encPair encUnary
    (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
  -- Build single-copy distinguisher `A1` sampling `idx ← sampleUniformInterval (ℓ lam) (2 * lam +
  -- 8)`
  -- and calling `Sslot` on `(obfStar, (lam, (pad B₀, (pad B₁, (ℓ lam, (idx, z))))))`.
  have hprepSlot : ComputableInPolyTime
      (fun r : (List Bool × (ℕ × (BoolCircuit × (BoolCircuit × List Bool)))) × ℕ =>
        let obfStar := r.1.1
        let lam := r.1.2.1
        let B₀ := r.1.2.2.1
        let B₁ := r.1.2.2.2.1
        let z := r.1.2.2.2.2
        let C₀ : BoolCircuit := ⟨B₀.1, padCircuit B₀.2 (B₀.2.size + B₁.2.size + 4 * B₀.1 + 8)⟩
        let C₁ : BoolCircuit := ⟨B₁.1, padCircuit B₁.2 (B₁.2.size + B₀.2.size + 4 * B₁.1 + 8)⟩
        encPair encBits encSlotParams (obfStar, (lam, (C₀, (C₁, (ℓ lam, (r.2, z)))))))
      (encPair (encPair encBits EDiO) encUnary) encBits := by
    have hq := ComputableInPolyTime.fst (encPair encBits EDiO) encUnary
    have hidx := ComputableInPolyTime.snd (encPair encBits EDiO) encUnary
    have hobf := (ComputableInPolyTime.fst encBits EDiO).comp hq
    have hdio := (ComputableInPolyTime.snd encBits EDiO).comp hq
    have hlam := (ComputableInPolyTime.fst encUnary _).comp hdio
    have hr1 := (ComputableInPolyTime.snd encUnary _).comp hdio
    have hB₀ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) _).comp hr1
    have hr2 := (ComputableInPolyTime.snd (Boolean.encCircuit 1) _).comp hr1
    have hB₁ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) encBits).comp hr2
    have hz := (ComputableInPolyTime.snd (Boolean.encCircuit 1) encBits).comp hr2
    have hC₀ := computableInPolyTime_padToHybrid.comp (hB₀.prod hB₁)
    have hC₁ := computableInPolyTime_padToHybrid.comp (hB₁.prod hB₀)
    have hℓ' := hℓ_pt.comp hlam
    have hsp := ComputableInPolyTime.encoding_comp
      (hlam.prod (ComputableInPolyTime.encoding_comp
        (hC₀.prod (ComputableInPolyTime.encoding_comp
          (hC₁.prod (ComputableInPolyTime.encoding_comp
            (hℓ'.prod (ComputableInPolyTime.encoding_comp (hidx.prod hz)))))))))
    exact ComputableInPolyTime.encoding_comp (hobf.prod hsp)
  obtain ⟨cP, dP, hpbP⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hprepSlot)
  obtain ⟨cS, dS, hpbS⟩ := exists_poly_bound Sslot.polyTime_width
  obtain ⟨cℓ, dℓ, hpbℓ⟩ := exists_poly_bound hℓ_pt
  let W1 (L : ℕ) : ℕ :=
    cS * (cP * (2 * L + 1 + cℓ * (L + 1) ^ dℓ + 1) ^ dP + 1) ^ dS
  have hW1 : ComputableInPolyTime W1 encUnary encUnary := by
    have hL := ComputableInPolyTime.id' (encIn := encUnary)
    have hℓB := (ComputableInPolyTime.const cℓ).unary_mul'
      ((ComputableInPolyTime.unary_pow dℓ).comp (hL.unary_add' (.const 1)))
    have harg := (((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
      (hℓB.unary_add' (.const 1))
    exact (ComputableInPolyTime.const cS).unary_mul'
      ((ComputableInPolyTime.unary_pow dS).comp
        (((ComputableInPolyTime.const cP).unary_mul'
          ((ComputableInPolyTime.unary_pow dP).comp harg)).unary_add' (.const 1)))
  let prog1 (q : List Bool × (ℕ × (BoolCircuit × (BoolCircuit × List Bool)))) :
      WordOracleComp DeviceOp (List Bool) := do
    let idx? ← ProbOracleComp.sample (ProbComp.sampleUniformInterval (ℓ q.2.1) (2 * q.2.1 + 8))
    match idx? with
    | none => pure [false]
    | some idx =>
      let B₀ := q.2.2.1
      let B₁ := q.2.2.2.1
      let C₀ : BoolCircuit := ⟨B₀.1, padCircuit B₀.2 (B₀.2.size + B₁.2.size + 4 * B₀.1 + 8)⟩
      let C₁ : BoolCircuit := ⟨B₁.1, padCircuit B₁.2 (B₁.2.size + B₀.2.size + 4 * B₁.1 + 8)⟩
      let inp := encPair encBits encSlotParams (q.1, (q.2.1, (C₀, (C₁, (ℓ q.2.1, (idx,
        q.2.2.2.2))))))
      shiftProgram 0 (Sslot.width inp.length) (Sslot.program inp)
  have hprog1 : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits EDiO) encBits prog1 := by
    have hlam := (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.snd encBits EDiO)
    have hsamp : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits EDiO) (encOption encUnary)
        (fun q => ProbOracleComp.sample (ProbComp.sampleUniformInterval (ℓ q.2.1) (2 * q.2.1 + 8)))
        :=
      (isPPTOn_sampleUniformInterval (hℓ_pt.comp hlam)
        (((ComputableInPolyTime.const 2).unary_mul' hlam).unary_add' (.const 8))).isOraclePPTOn
    have hcont : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair encBits EDiO) (encOption encUnary)) encBits
        (fun r : (List Bool × (ℕ × (BoolCircuit × (BoolCircuit × List Bool)))) × Option ℕ =>
          match r.2 with
          | none => pure [false]
          | some idx =>
            let B₀ := r.1.2.2.1
            let B₁ := r.1.2.2.2.1
            let C₀ : BoolCircuit := ⟨B₀.1, padCircuit B₀.2 (B₀.2.size + B₁.2.size + 4 * B₀.1 + 8)⟩
            let C₁ : BoolCircuit := ⟨B₁.1, padCircuit B₁.2 (B₁.2.size + B₀.2.size + 4 * B₁.1 + 8)⟩
            let inp := encPair encBits encSlotParams
              (r.1.1, (r.1.2.1, (C₀, (C₁, (ℓ r.1.2.1, (idx, r.1.2.2.2.2))))))
            shiftProgram 0 (Sslot.width inp.length) (Sslot.program inp)) := by
      have hq := ComputableInPolyTime.fst (encPair encBits EDiO) (encOption encUnary)
      have ho := ComputableInPolyTime.snd (encPair encBits EDiO) (encOption encUnary)
      have hisSome : ComputableInPolyTime
          (fun r : (List Bool × (ℕ × (BoolCircuit × (BoolCircuit × List Bool)))) × Option ℕ =>
            r.2.isSome) (encPair (encPair encBits EDiO) (encOption encUnary)) encBool :=
        ComputableInPolyTime.optionIsSome ho
      have hget : ComputableInPolyTime
          (fun r : (List Bool × (ℕ × (BoolCircuit × (BoolCircuit × List Bool)))) × Option ℕ =>
            r.2.getD 0) (encPair (encPair encBits EDiO) (encOption encUnary)) encUnary :=
        (ComputableInPolyTime.optionGetD encUnary).comp (ho.prod (.const 0))
      have hsome := isOraclePPTOn_shiftProgram Sslot.oraclePPT
        (hprepSlot.comp (hq.prod hget)) (.const 0)
        (Sslot.polyTime_width.comp (ComputableInPolyTime.length_bits.comp
          (hprepSlot.comp (hq.prod hget))))
      have hcond := IsOraclePPTOn.cond hisSome hsome
        (ComputableInPolyTime.const ([false] : List Bool)).isOraclePPTOn
      refine hcond.congr fun r State oracle s => ?_
      rcases r with ⟨q, o⟩
      cases o <;> rfl
    exact hsamp.bind_with hcont
  obtain ⟨A1, hA1⟩ := exists_classicalQPT_ofOraclePPTOn W1 hW1 prog1 hprog1
  obtain ⟨p', hp'⟩ := exists_poly_mul_bound hℓ_pb p
  obtain ⟨Ext, hExt⟩ := O.lem_diO_of_hybrids hsec A1 p'
  obtain ⟨Ext', hExt'⟩ := wrap_diO_extractor Ext
  refine ⟨Ext', fun n B₀ B₁ hn hB0 hB1 huniq z hz => ?_⟩
  have hcls_pb := polyBounded_EDiO_length B₀ B₁ hn hB0 hB1 z hz
  obtain ⟨N1, hN1⟩ := hExt n B₀ B₁
    (fun lam => padCircuit (B₀ lam) ((B₀ lam).size + (B₁ lam).size + 4 * n lam + 8))
    (fun lam => padCircuit (B₁ lam) ((B₀ lam).size + (B₁ lam).size + 4 * n lam + 8))
    hn hB0 hB1
    (fun lam => size_padCircuit_of_le (B₀ lam) (by omega))
    (fun lam => size_padCircuit_of_le (B₁ lam) (by omega))
    (fun lam x => congrFun (eval_padCircuit (B₀ lam) _ x) 0)
    (fun lam x => congrFun (eval_padCircuit (B₁ lam) _ x) 0)
    huniq (fun lam => EDiO (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam)))) hcls_pb
  obtain ⟨N2, hN2⟩ := eventually_two_pow_le_inv_poly hℓ_pb hℓ_pos p
  refine ⟨max N1 N2, fun lam hlam hdist => ?_⟩
  have : NeZero (ℓ lam) := ⟨Nat.ne_of_gt (hℓ_pos lam)⟩
  set S := (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8
  set C₀ : BoolCircuit := ⟨n lam, padCircuit (B₀ lam) S⟩
  set C₁ : BoolCircuit := ⟨n lam, padCircuit (B₁ lam) S⟩
  set cls := EDiO (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam)))
  have hA1_law (obfStar : List Bool) :
      A1.evalBit (encPair encBits encBits (obfStar, cls)) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (ℓ lam) (2 * lam + 8))).bind fun idx? =>
        match idx? with
        | none => PMF.pure false
        | some idx =>
          if idx < ℓ lam then
            (PMF.piFin (fun j : Fin (ℓ lam) =>
              if j.val < idx then O.obfEval lam C₀
              else if j.val = idx then PMF.pure obfStar
              else O.obfEval lam C₁)).bind fun v =>
                A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
                  (lam, (List.ofFn v, z lam)))
          else PMF.pure false := by
    have henc : encPair encBits encBits (obfStar, cls) =
        encPair encBits EDiO (obfStar, (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam)))) := by
      simp [cls, encPair_apply]
    rw [ClassicalQPT.evalBit_eq, henc, hA1]
    dsimp only [prog1]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map,
      PMF.map_bind]
    refine pmf_bind_congr_support _ _ _ fun o ho => ?_
    cases o with
    | none => simp [ProbOracleComp.runWith_pure]
    | some idx =>
      have hidx_lt : idx < ℓ lam := by
        have hpos := (PMF.mem_support_iff _ _).mp ho
        rw [ProbComp.eval_sampleUniformInterval_some_eq] at hpos
        by_contra hge
        apply hpos
        have hmap0 : ((PMF.uniformOfFintype (Fin (ℓ lam))).map Fin.val) idx = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro i; rw [ite_eq_right]; intro heq; omega
        rw [hmap0, mul_zero]
      dsimp only
      rw [ite_eq_left hidx_lt]
      have hC1_eq : (⟨n lam, padCircuit (B₁ lam) ((B₁ lam).size + (B₀ lam).size + 4 * n lam + 8)⟩ :
          BoolCircuit) = C₁ := by
        simp only [C₁, S, add_comm (B₁ lam).size (B₀ lam).size]
      dsimp only [Function.comp_apply]
      have hlam_le : lam ≤ (encPair encBits EDiO (obfStar, (lam, (⟨n lam, B₀ lam⟩,
          (⟨n lam, B₁ lam⟩, z lam))))).length := by
        simp only [EDiO, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hℓ_le : ℓ lam ≤ cℓ * ((encPair encBits EDiO (obfStar, (lam, (⟨n lam, B₀ lam⟩,
          (⟨n lam, B₁ lam⟩, z lam))))).length + 1) ^ dℓ := by
        have := hpbℓ lam
        simp only [encUnary_apply, List.length_replicate] at this
        exact le_trans this (Nat.mul_le_mul_left cℓ (Nat.pow_le_pow_left (by omega) dℓ))
      have hlen_r : (encPair (encPair encBits EDiO) encUnary
          ((obfStar, (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam)))), idx)).length ≤
          2 * (encPair encBits EDiO (obfStar, (lam, (⟨n lam, B₀ lam⟩,
            (⟨n lam, B₁ lam⟩, z lam))))).length + 1 +
          cℓ * ((encPair encBits EDiO (obfStar, (lam, (⟨n lam, B₀ lam⟩,
            (⟨n lam, B₁ lam⟩, z lam))))).length + 1) ^ dℓ := by
        rw [length_encPair, encUnary_apply, List.length_replicate]; dsimp only; omega
      have hlen_inp : (encPair encBits encSlotParams (obfStar, (lam, (C₀, (C₁, (ℓ lam, (idx,
        z lam))))))).length ≤
          cP * (2 * (encPair encBits EDiO (obfStar, (lam, (⟨n lam, B₀ lam⟩,
            (⟨n lam, B₁ lam⟩, z lam))))).length + 1 +
            cℓ * ((encPair encBits EDiO (obfStar, (lam, (⟨n lam, B₀ lam⟩,
              (⟨n lam, B₁ lam⟩, z lam))))).length + 1) ^ dℓ + 1) ^ dP := by
        have h1 := hpbP ((obfStar, (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam)))), idx)
        simp only [Function.comp_apply, hC1_eq] at h1
        exact le_trans h1 (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (by omega) dP))
      have hwS_le : Sslot.width (encPair encBits encSlotParams
          (obfStar, (lam, (C₀, (C₁, (ℓ lam, (idx, z lam))))))).length ≤
          W1 (encPair encBits EDiO (obfStar, (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩,
            z lam))))).length := by
        have h1 := hpbS (encPair encBits encSlotParams
          (obfStar, (lam, (C₀, (C₁, (ℓ lam, (idx, z lam))))))).length
        simp only [encUnary_apply, List.length_replicate] at h1
        exact le_trans h1 (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) dS))
      rw [hC1_eq, runWith_shiftProgram_zero_classical Sslot _ hwS_le,
        hSslot lam obfStar C₀ C₁ (ℓ lam) idx (z lam) hidx_lt, PMF.map_bind]
      congr 1; funext v
      exact (ClassicalQPT.evalBit_eq _ _).symm
  let g (cut : ℕ) : ℝ :=
    (((O.hybridTuple lam C₀ C₁ (ℓ lam) cut).bind fun v =>
      A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
        (lam, (List.ofFn v, z lam)))) true).toReal
  let k (μ : PMF (List Bool)) (o : Option ℕ) : PMF Bool :=
    match o with
    | none => PMF.pure false
    | some idx =>
      if hidx : idx < ℓ lam then
        (μ.bind fun obfStar => (PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < idx then O.obfEval lam C₀
          else if j.val = idx then PMF.pure obfStar
          else O.obfEval lam C₁)).bind fun v =>
            A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
              (lam, (List.ofFn v, z lam))))
      else PMF.pure false
  have hcomm_bind (μ : PMF (List Bool)) :
      (μ.bind fun obfStar => A1.evalBit (encPair encBits encBits (obfStar, cls))) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (ℓ lam) (2 * lam + 8))).bind (k μ) := by
    simp_rw [hA1_law]
    rw [PMF.bind_comm]
    congr 1; funext o
    cases o with
    | none => simp [k]
    | some idx =>
      dsimp only [k]
      by_cases hidx : idx < ℓ lam
      · simp [hidx]
      · simp [hidx]
  have hk_val (μ : PMF (List Bool)) (i : Fin (ℓ lam)) :
      k μ (some i.val) =
      (PMF.piFin (Function.update (fun j : Fin (ℓ lam) =>
        if j.val < i.val then O.obfEval lam C₀
        else if j.val = i.val then PMF.pure ([] : List Bool)
        else O.obfEval lam C₁) i μ)).bind fun v =>
          A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
            (lam, (List.ofFn v, z lam))) := by
    dsimp only [k]
    rw [dite_eq_left i.isLt]
    have hupd (obfStar : List Bool) :
        PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < i.val then O.obfEval lam C₀
          else if j.val = i.val then PMF.pure obfStar
          else O.obfEval lam C₁) =
        (PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < i.val then O.obfEval lam C₀
          else if j.val = i.val then PMF.pure ([] : List Bool)
          else O.obfEval lam C₁)).map (fun f => Function.update f i obfStar) := by
      have h1 := pmf_pi_update_bind (fun j : Fin (ℓ lam) =>
        if j.val < i.val then O.obfEval lam C₀
        else if j.val = i.val then PMF.pure ([] : List Bool)
        else O.obfEval lam C₁) i (PMF.pure obfStar)
      rw [PMF.pure_bind] at h1
      rw [h1]; congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp
      · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        rw [Function.update_of_ne hj]; simp [hne]
    have hlhs :
        (μ.bind fun obfStar => (PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < i.val then O.obfEval lam C₀
          else if j.val = i.val then PMF.pure obfStar
          else O.obfEval lam C₁)).bind fun v =>
            A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
              (lam, (List.ofFn v, z lam)))) =
        (μ.bind fun obfStar => (PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < i.val then O.obfEval lam C₀
          else if j.val = i.val then PMF.pure ([] : List Bool)
          else O.obfEval lam C₁)).bind fun f =>
            A.evalBit (encPair encUnary (encPair (encList encBits) encBits)
              (lam, (List.ofFn (Function.update f i obfStar), z lam)))) := by
      congr 1; funext obfStar
      rw [hupd obfStar, PMF.bind_map]
      rfl
    rw [hlhs, ← pmf_pi_update_bind, PMF.bind_bind]
    congr 1; funext obfStar
    rw [PMF.bind_map]
    rfl
  have hk0 (i : Fin (ℓ lam)) : (k (O.obfEval lam C₀) (some i.val) true).toReal = g (i.val + 1) := by
    rw [hk_val]; dsimp only [g, ClassicalEncObf.hybridTuple_eq_piFin]
    congr 4; funext j
    by_cases hj : j = i
    · subst hj; simp
    · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj]
      have hiff : j.val < i.val ↔ j.val < i.val + 1 := by omega
      simp [hne, hiff]
  have hk1 (i : Fin (ℓ lam)) : (k (O.obfEval lam C₁) (some i.val) true).toReal = g i.val := by
    rw [hk_val]; dsimp only [g, ClassicalEncObf.hybridTuple_eq_piFin]
    congr 4; funext j
    by_cases hj : j = i
    · subst hj; simp
    · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj]; simp [hne]
  have herr0 := sampleUniformInterval_bind_error_le (ℓ lam) (2 * lam + 8) (k (O.obfEval lam C₀))
  have herr1 := sampleUniformInterval_bind_error_le (ℓ lam) (2 * lam + 8) (k (O.obfEval lam C₁))
  rw [uniformOfFintype_bind_toReal] at herr0 herr1
  simp_rw [hk0] at herr0
  simp_rw [hk1] at herr1
  have htel := uniform_telescoping_sub (ℓ lam) g
  have hdist_g : 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤ g 0 - g (ℓ lam) := by
    dsimp only [g]
    rw [O.hybridTuple_zero, O.hybridTuple_self]
    exact hdist
  have hℓposR : (0 : ℝ) < (ℓ lam : ℝ) := by exact_mod_cast hℓ_pos lam
  have hdiff_avg : 1 / ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1)) ≤
    (g 0 - g (ℓ lam)) / (ℓ lam : ℝ) := by
    have : 1 / ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1)) =
        (1 / (((p.eval lam : ℕ) : ℝ) + 1)) / (ℓ lam : ℝ) := by rw [div_div, mul_comm]
    rw [this]; exact div_le_div_of_nonneg_right hdist_g (le_of_lt hℓposR)
  have hpow_le := hN2 lam (le_trans (le_max_right N1 N2) hlam)
  have hgapA1 : 2 / (((p'.eval lam : ℕ) : ℝ) + 1) ≤
      (((O.obfEval lam C₁).bind fun obfC => A1.evalBit (encPair encBits encBits (obfC,
        cls))) true).toReal -
      (((O.obfEval lam C₀).bind fun obfC => A1.evalBit (encPair encBits encBits (obfC,
        cls))) true).toReal := by
    rw [hcomm_bind (O.obfEval lam C₁), hcomm_bind (O.obfEval lam C₀)]
    have ha0 := (abs_le.mp herr0).2
    have ha1 := (abs_le.mp herr1).1
    have h4p : 2 / (((p'.eval lam : ℕ) : ℝ) + 1) ≤
        1 / (2 * ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1))) := by
      have hp'l : (4 : ℝ) * (ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1) ≤
          ((p'.eval lam : ℕ) : ℝ) + 1 := by exact_mod_cast hp' lam
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hhalf : 1 / (2 * ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1))) =
        (1 / ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1))) / 2 := by rw [div_div, mul_comm]
    linarith
  have hres := hN1 lam (le_trans (le_max_left N1 N2) hlam) hgapA1
  rw [hExt' lam ⟨n lam, B₀ lam⟩ ⟨n lam, B₁ lam⟩ (z lam)]
  exact hres

/-- Multi-copy single-point diO extraction for unpadded `QuantumEncObf` on hybrid-sized circuits:
if a uniform `QuantumInputQPT` adversary `A` distinguishes `ℓ(λ)` copies of `C₁` from `ℓ(λ)` copies
of `C₀` by `≥ 1 / (p(λ) + 1)`, where `C_b = padCircuit B_b (|B₀| + |B₁| + 4n + 8)`, then a uniform
`ClassicalQPT` extractor `Ext` recovers the unique differing input with probability `≥ 1/2`. -/
theorem QuantumEncObf.lem_diO_multiCopy_of_hybrids {O : QuantumEncObf}
    (hsec : O.IsIOSecure)
    (ℓ : ℕ → ℕ) (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓ_pos : ∀ lam, 0 < ℓ lam) (A : QuantumInputQPT) (p : Polynomial ℕ) :
    ∃ Ext : ClassicalQPT,
      ∀ (n : ℕ → ℕ) (B₀ B₁ : ∀ lam, Circuit Boolean.signature (n lam) 1),
        PolynomiallyBounded n →
        PolynomiallyBounded (fun lam => (B₀ lam).size) →
        PolynomiallyBounded (fun lam => (B₁ lam).size) →
        (∀ lam (x y : BitString (n lam)),
          (B₀ lam).eval Boolean.interpretation x 0 ≠ (B₁ lam).eval Boolean.interpretation x 0 →
          (B₀ lam).eval Boolean.interpretation y 0 ≠ (B₁ lam).eval Boolean.interpretation y 0 →
          x = y) →
        ∀ (z : ℕ → List Bool), PolynomiallyBounded (fun lam => (z lam).length) →
        ∃ N : ℕ, ∀ lam ≥ N,
          let S := (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8
          1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
            (((PMF.iid (O.obfEval lam ⟨n lam, padCircuit (B₁ lam) S⟩) (ℓ lam)).bind fun f =>
              A.evalBit (encPair encUnary encBits (lam, z lam))
                (QuantumState.tensorTuple f)) true).toReal -
            (((PMF.iid (O.obfEval lam ⟨n lam, padCircuit (B₀ lam) S⟩) (ℓ lam)).bind fun f =>
              A.evalBit (encPair encUnary encBits (lam, z lam))
                (QuantumState.tensorTuple f)) true).toReal →
          (1 / 2 : ℝ) ≤
            ((Ext.eval (encPair encUnary
                (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
                (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam))))).toOuterMeasure
              { w | ∃ x : BitString (n lam), w = List.ofFn x ∧
                (B₀ lam).eval Boolean.interpretation x 0 ≠
                  (B₁ lam).eval Boolean.interpretation x 0 }).toReal := by
  have hℓ_pb : PolynomiallyBounded ℓ := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hℓ_pt
    rw [polynomiallyBounded_iff_le]
    refine ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  obtain ⟨Sslot, hSslot⟩ := O.exists_slotAdversary A
  let EDiO := encPair encUnary
    (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
  have hprepSlot : ComputableInPolyTime
      (fun r : (ℕ × (BoolCircuit × (BoolCircuit × List Bool))) × ℕ =>
        let lam := r.1.1
        let B₀ := r.1.2.1
        let B₁ := r.1.2.2.1
        let z := r.1.2.2.2
        let C₀ : BoolCircuit := ⟨B₀.1, padCircuit B₀.2 (B₀.2.size + B₁.2.size + 4 * B₀.1 + 8)⟩
        let C₁ : BoolCircuit := ⟨B₁.1, padCircuit B₁.2 (B₁.2.size + B₀.2.size + 4 * B₁.1 + 8)⟩
        encSlotParams (lam, (C₀, (C₁, (ℓ lam, (r.2, z))))))
      (encPair EDiO encUnary) encBits := by
    have hdio := ComputableInPolyTime.fst EDiO encUnary
    have hidx := ComputableInPolyTime.snd EDiO encUnary
    have hlam := (ComputableInPolyTime.fst encUnary _).comp hdio
    have hr1 := (ComputableInPolyTime.snd encUnary _).comp hdio
    have hB₀ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) _).comp hr1
    have hr2 := (ComputableInPolyTime.snd (Boolean.encCircuit 1) _).comp hr1
    have hB₁ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) encBits).comp hr2
    have hz := (ComputableInPolyTime.snd (Boolean.encCircuit 1) encBits).comp hr2
    have hC₀ := computableInPolyTime_padToHybrid.comp (hB₀.prod hB₁)
    have hC₁ := computableInPolyTime_padToHybrid.comp (hB₁.prod hB₀)
    have hℓ' := hℓ_pt.comp hlam
    exact ComputableInPolyTime.encoding_comp
      (hlam.prod (ComputableInPolyTime.encoding_comp
        (hC₀.prod (ComputableInPolyTime.encoding_comp
          (hC₁.prod (ComputableInPolyTime.encoding_comp
            (hℓ'.prod (ComputableInPolyTime.encoding_comp (hidx.prod hz)))))))))
  obtain ⟨cP, dP, hpbP⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hprepSlot)
  obtain ⟨cS, dS, hpbS⟩ := exists_poly_bound Sslot.polyTime_width
  obtain ⟨cℓ, dℓ, hpbℓ⟩ := exists_poly_bound hℓ_pt
  let W1 (L q : ℕ) : ℕ :=
    max q (cS * (2 * (cP * (2 * L + 1 + cℓ * (L + 1) ^ dℓ + 1) ^ dP) + 1 + q + 1) ^ dS)
  have hW1 : ComputableInPolyTime (fun p : ℕ × ℕ => W1 p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hL := ComputableInPolyTime.fst encUnary encUnary
    have hq := ComputableInPolyTime.snd encUnary encUnary
    have hℓB := (ComputableInPolyTime.const cℓ).unary_mul'
      ((ComputableInPolyTime.unary_pow dℓ).comp (hL.unary_add' (.const 1)))
    have harg := (((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
      (hℓB.unary_add' (.const 1))
    have hlenB := (ComputableInPolyTime.const cP).unary_mul'
      ((ComputableInPolyTime.unary_pow dP).comp harg)
    have h2 := (ComputableInPolyTime.const cS).unary_mul'
      ((ComputableInPolyTime.unary_pow dS).comp
        (((((ComputableInPolyTime.const 2).unary_mul' hlenB).unary_add' (.const 1)).unary_add'
          hq).unary_add' (.const 1)))
    exact ComputableInPolyTime.unary_max.comp (hq.prod h2)
  have hW1_le : ∀ L q, q ≤ W1 L q := fun _ _ => le_max_left _ _
  let prog1 (r : (ℕ × (BoolCircuit × (BoolCircuit × List Bool))) × ℕ) :
      WordOracleComp DeviceOp (List Bool) := do
    let idx? ← ProbOracleComp.sample (ProbComp.sampleUniformInterval (ℓ r.1.1) (2 * r.1.1 + 8))
    match idx? with
    | none => pure [false]
    | some idx =>
      let B₀ := r.1.2.1
      let B₁ := r.1.2.2.1
      let C₀ : BoolCircuit := ⟨B₀.1, padCircuit B₀.2 (B₀.2.size + B₁.2.size + 4 * B₀.1 + 8)⟩
      let C₁ : BoolCircuit := ⟨B₁.1, padCircuit B₁.2 (B₁.2.size + B₀.2.size + 4 * B₁.1 + 8)⟩
      let inp := encSlotParams (r.1.1, (C₀, (C₁, (ℓ r.1.1, (idx, r.1.2.2.2)))))
      shiftProgram 0 (Sslot.width inp.length r.2) (Sslot.program (inp, r.2))
  have hprog1 : IsOraclePPTOn (Operation := DeviceOp) (encPair EDiO encUnary) encBits prog1 := by
    have hdio := ComputableInPolyTime.fst EDiO encUnary
    have hq := ComputableInPolyTime.snd EDiO encUnary
    have hlam := (ComputableInPolyTime.fst encUnary _).comp hdio
    have hsamp : IsOraclePPTOn (Operation := DeviceOp) (encPair EDiO encUnary) (encOption encUnary)
        (fun r => ProbOracleComp.sample (ProbComp.sampleUniformInterval (ℓ r.1.1) (2 * r.1.1 + 8)))
        :=
      (isPPTOn_sampleUniformInterval (hℓ_pt.comp hlam)
        (((ComputableInPolyTime.const 2).unary_mul' hlam).unary_add' (.const 8))).isOraclePPTOn
    have hcont : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair EDiO encUnary) (encOption encUnary)) encBits
        (fun s : ((ℕ × (BoolCircuit × (BoolCircuit × List Bool))) × ℕ) × Option ℕ =>
          match s.2 with
          | none => pure [false]
          | some idx =>
            let B₀ := s.1.1.2.1
            let B₁ := s.1.1.2.2.1
            let C₀ : BoolCircuit := ⟨B₀.1, padCircuit B₀.2 (B₀.2.size + B₁.2.size + 4 * B₀.1 + 8)⟩
            let C₁ : BoolCircuit := ⟨B₁.1, padCircuit B₁.2 (B₁.2.size + B₀.2.size + 4 * B₁.1 + 8)⟩
            let inp := encSlotParams (s.1.1.1, (C₀, (C₁, (ℓ s.1.1.1, (idx, s.1.1.2.2.2)))))
            shiftProgram 0 (Sslot.width inp.length s.1.2) (Sslot.program (inp, s.1.2))) := by
      have hr := ComputableInPolyTime.fst (encPair EDiO encUnary) (encOption encUnary)
      have ho := ComputableInPolyTime.snd (encPair EDiO encUnary) (encOption encUnary)
      have hisSome := ComputableInPolyTime.optionIsSome ho
      have hget := (ComputableInPolyTime.optionGetD encUnary).comp (ho.prod (.const 0))
      have hinp := hprepSlot.comp ((hdio.comp hr).prod hget)
      have hq' := hq.comp hr
      have hsome := isOraclePPTOn_shiftProgram Sslot.oraclePPT (hinp.prod hq') (.const 0)
        (Sslot.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hinp).prod hq'))
      have hcond := IsOraclePPTOn.cond hisSome hsome
        (ComputableInPolyTime.const ([false] : List Bool)).isOraclePPTOn
      refine hcond.congr fun s State oracle st => ?_
      rcases s with ⟨r, o⟩
      cases o <;> rfl
    exact hsamp.bind_with hcont
  obtain ⟨A1, hA1⟩ := exists_quantumInputQPT_ofOraclePPTOn W1 hW1 hW1_le prog1 hprog1
  obtain ⟨p', hp'⟩ := exists_poly_mul_bound hℓ_pb p
  obtain ⟨Ext, hExt⟩ := O.lem_diO_of_hybrids hsec A1 p'
  obtain ⟨Ext', hExt'⟩ := wrap_diO_extractor Ext
  refine ⟨Ext', fun n B₀ B₁ hn hB0 hB1 huniq z hz => ?_⟩
  have hcls_pb := polyBounded_EDiO_length B₀ B₁ hn hB0 hB1 z hz
  obtain ⟨N1, hN1⟩ := hExt n B₀ B₁
    (fun lam => padCircuit (B₀ lam) ((B₀ lam).size + (B₁ lam).size + 4 * n lam + 8))
    (fun lam => padCircuit (B₁ lam) ((B₀ lam).size + (B₁ lam).size + 4 * n lam + 8))
    hn hB0 hB1
    (fun lam => size_padCircuit_of_le (B₀ lam) (by omega))
    (fun lam => size_padCircuit_of_le (B₁ lam) (by omega))
    (fun lam x => congrFun (eval_padCircuit (B₀ lam) _ x) 0)
    (fun lam x => congrFun (eval_padCircuit (B₁ lam) _ x) 0)
    huniq (fun lam => EDiO (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam)))) hcls_pb
  obtain ⟨N2, hN2⟩ := eventually_two_pow_le_inv_poly hℓ_pb hℓ_pos p
  refine ⟨max N1 N2, fun lam hlam hdist => ?_⟩
  have : NeZero (ℓ lam) := ⟨Nat.ne_of_gt (hℓ_pos lam)⟩
  set S := (B₀ lam).size + (B₁ lam).size + 4 * n lam + 8
  set C₀ : Circuit Boolean.signature (n lam) 1 := padCircuit (B₀ lam) S
  set C₁ : Circuit Boolean.signature (n lam) 1 := padCircuit (B₁ lam) S
  have hsz : C₀.size = C₁.size := by
    have h0 : C₀.size = S := size_padCircuit_of_le (B₀ lam) (by dsimp [S]; omega)
    have h1 : C₁.size = S := size_padCircuit_of_le (B₁ lam) (by dsimp [S]; omega)
    exact h0.trans h1.symm
  set q := O.outWidth lam (n lam) C₀.size
  have hqw : O.outWidth lam (⟨n lam, C₁⟩ : BoolCircuit).1 (⟨n lam, C₁⟩ : BoolCircuit).2.size = q :=
    congrArg (O.outWidth lam (n lam)) hsz.symm
  set cls := EDiO (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam)))
  have hA1_law (ρ : QuantumState q) :
      A1.evalBit cls ρ =
      (ProbComp.eval (ProbComp.sampleUniformInterval (ℓ lam) (2 * lam + 8))).bind fun idx? =>
        match idx? with
        | none => PMF.pure false
        | some idx =>
          if idx < ℓ lam then
            (PMF.piFin (fun j : Fin (ℓ lam) =>
              if j.val < idx then O.obfEval lam ⟨n lam, C₀⟩
              else if j.val = idx then PMF.pure ρ
              else (O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw))).bind fun f =>
                A.evalBit (encPair encUnary encBits (lam, z lam)) (QuantumState.tensorTuple f)
          else PMF.pure false := by
    rw [QuantumInputQPT.evalBit_eq, hA1 (lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam))) ρ]
    dsimp only [prog1]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map,
      PMF.map_bind]
    refine pmf_bind_congr_support _ _ _ fun o ho => ?_
    cases o with
    | none => simp [ProbOracleComp.runWith_pure]
    | some idx =>
      have hidx_lt : idx < ℓ lam := by
        have hpos := (PMF.mem_support_iff _ _).mp ho
        rw [ProbComp.eval_sampleUniformInterval_some_eq] at hpos
        by_contra hge
        apply hpos
        have hmap0 : ((PMF.uniformOfFintype (Fin (ℓ lam))).map Fin.val) idx = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro i; rw [ite_eq_right]; intro heq; omega
        rw [hmap0, mul_zero]
      dsimp only
      rw [ite_eq_left hidx_lt]
      have hC1_eq : (⟨n lam, padCircuit (B₁ lam) ((B₁ lam).size + (B₀ lam).size + 4 * n lam + 8)⟩ :
          BoolCircuit) = ⟨n lam, C₁⟩ := by
        simp only [C₁, S, add_comm (B₁ lam).size (B₀ lam).size]
      dsimp only [Function.comp_apply]
      have hlam_le : lam ≤ cls.length := by
        simp only [cls, EDiO, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hℓ_le : ℓ lam ≤ cℓ * (cls.length + 1) ^ dℓ := by
        have := hpbℓ lam
        simp only [encUnary_apply, List.length_replicate] at this
        exact le_trans this (Nat.mul_le_mul_left cℓ (Nat.pow_le_pow_left (by omega) dℓ))
      have hlen_r : (encPair EDiO encUnary ((lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam))),
        idx)).length ≤
          2 * cls.length + 1 + cℓ * (cls.length + 1) ^ dℓ := by
        rw [length_encPair, encUnary_apply, List.length_replicate]
        change 2 * cls.length + 1 + idx ≤ _; omega
      have hlen_inp : (encSlotParams (lam, (⟨n lam, C₀⟩, (⟨n lam, C₁⟩, (ℓ lam, (idx,
        z lam)))))).length ≤
          cP * (2 * cls.length + 1 + cℓ * (cls.length + 1) ^ dℓ + 1) ^ dP := by
        have h1 := hpbP ((lam, (⟨n lam, B₀ lam⟩, (⟨n lam, B₁ lam⟩, z lam))), idx)
        simp only [Function.comp_apply, hC1_eq] at h1
        exact le_trans h1 (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (by omega) dP))
      have hwS_le : Sslot.width (encSlotParams (lam, (⟨n lam, C₀⟩, (⟨n lam, C₁⟩, (ℓ lam, (idx,
        z lam)))))).length q ≤
          W1 cls.length q := by
        have h1 := hpbS ((encSlotParams (lam, (⟨n lam, C₀⟩, (⟨n lam, C₁⟩, (ℓ lam, (idx,
          z lam)))))).length, q)
        simp only [length_encPair, encUnary_apply, List.length_replicate] at h1
        exact le_trans (le_trans h1 (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) dS)))
          (le_max_right _ _)
      rw [hC1_eq, runWith_shiftProgram_zero_quantumInput Sslot _ (hW1_le cls.length q) hwS_le ρ,
        hSslot lam (n lam) C₀ C₁ hsz (ℓ lam) idx (z lam) ρ hidx_lt, PMF.map_bind]
      congr 1; funext f
      exact (QuantumInputQPT.evalBit_eq _ _ _).symm
  let g (cut : ℕ) : ℝ :=
    (((O.hybridTuple lam C₀ C₁ hsz (ℓ lam) cut).bind fun f =>
      A.evalBit (encPair encUnary encBits (lam, z lam))
        (QuantumState.tensorTuple f)) true).toReal
  let k (μ : PMF (QuantumState q)) (o : Option ℕ) : PMF Bool :=
    match o with
    | none => PMF.pure false
    | some idx =>
      if hidx : idx < ℓ lam then
        (μ.bind fun ρ => (PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < idx then O.obfEval lam ⟨n lam, C₀⟩
          else if j.val = idx then PMF.pure ρ
          else (O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw))).bind fun f =>
            A.evalBit (encPair encUnary encBits (lam, z lam)) (QuantumState.tensorTuple f))
      else PMF.pure false
  have hcomm_bind (μ : PMF (QuantumState q)) :
      (μ.bind fun ρ => A1.evalBit cls ρ) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (ℓ lam) (2 * lam + 8))).bind (k μ) := by
    simp_rw [hA1_law]
    rw [PMF.bind_comm]
    congr 1; funext o
    cases o with
    | none => simp [k]
    | some idx =>
      dsimp only [k]
      by_cases hidx : idx < ℓ lam
      · simp [hidx]
      · simp [hidx]
  have hk_val (μ : PMF (QuantumState q)) (i : Fin (ℓ lam)) :
      k μ (some i.val) =
      (PMF.piFin (Function.update (fun j : Fin (ℓ lam) =>
        if j.val < i.val then O.obfEval lam ⟨n lam, C₀⟩
        else if j.val = i.val then PMF.pure (QuantumState.zero q)
        else (O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw)) i μ)).bind fun f =>
          A.evalBit (encPair encUnary encBits (lam, z lam)) (QuantumState.tensorTuple f) := by
    dsimp only [k]
    rw [dite_eq_left i.isLt]
    have hupd (ρ : QuantumState q) :
        PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < i.val then O.obfEval lam ⟨n lam, C₀⟩
          else if j.val = i.val then PMF.pure ρ
          else (O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw)) =
        (PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < i.val then O.obfEval lam ⟨n lam, C₀⟩
          else if j.val = i.val then PMF.pure (QuantumState.zero q)
          else (O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw))).map
          (fun f => Function.update f i ρ) := by
      have h1 := pmf_pi_update_bind (fun j : Fin (ℓ lam) =>
        if j.val < i.val then O.obfEval lam ⟨n lam, C₀⟩
        else if j.val = i.val then PMF.pure (QuantumState.zero q)
        else (O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw)) i (PMF.pure ρ)
      rw [PMF.pure_bind] at h1
      rw [h1]; congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp
      · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        rw [Function.update_of_ne hj]; simp [hne]
    have hlhs :
        (μ.bind fun ρ => (PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < i.val then O.obfEval lam ⟨n lam, C₀⟩
          else if j.val = i.val then PMF.pure ρ
          else (O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw))).bind fun f =>
            A.evalBit (encPair encUnary encBits (lam, z lam)) (QuantumState.tensorTuple f)) =
        (μ.bind fun ρ => (PMF.piFin (fun j : Fin (ℓ lam) =>
          if j.val < i.val then O.obfEval lam ⟨n lam, C₀⟩
          else if j.val = i.val then PMF.pure (QuantumState.zero q)
          else (O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw))).bind fun f =>
            A.evalBit (encPair encUnary encBits (lam, z lam))
              (QuantumState.tensorTuple (Function.update f i ρ))) := by
      congr 1; funext ρ
      rw [hupd ρ, PMF.bind_map]
      rfl
    rw [hlhs, ← pmf_pi_update_bind, PMF.bind_bind]
    congr 1; funext ρ
    rw [PMF.bind_map]
    rfl
  have hk0 (i : Fin (ℓ lam)) :
      (k (O.obfEval lam ⟨n lam, C₀⟩) (some i.val) true).toReal = g (i.val + 1) := by
    rw [hk_val]; dsimp only [g, QuantumEncObf.hybridTuple_eq_piFin]
    congr 4; funext j
    by_cases hj : j = i
    · subst hj; simp
    · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj]
      have hiff : j.val < i.val ↔ j.val < i.val + 1 := by omega
      simp [hne, hiff]
  have hk1 (i : Fin (ℓ lam)) :
      (k ((O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw)) (some i.val) true).toReal =
        g i.val := by
    rw [hk_val]; dsimp only [g, QuantumEncObf.hybridTuple_eq_piFin]
    congr 4; funext j
    by_cases hj : j = i
    · subst hj; simp
    · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj]; simp [hne]
  have herr0 := sampleUniformInterval_bind_error_le (ℓ lam) (2 * lam + 8)
    (k (O.obfEval lam ⟨n lam, C₀⟩))
  have herr1 := sampleUniformInterval_bind_error_le (ℓ lam) (2 * lam + 8)
    (k ((O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw)))
  rw [uniformOfFintype_bind_toReal] at herr0 herr1
  simp_rw [hk0] at herr0
  simp_rw [hk1] at herr1
  have htel := uniform_telescoping_sub (ℓ lam) g
  have hcast_iid :
      ((PMF.iid ((O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw)) (ℓ lam)).bind
        fun f => A.evalBit (encPair encUnary encBits (lam, z lam)) (QuantumState.tensorTuple f)) =
      ((PMF.iid (O.obfEval lam ⟨n lam, C₁⟩) (ℓ lam)).bind
        fun f => A.evalBit (encPair encUnary encBits (lam,
          z lam)) (QuantumState.tensorTuple f)) := by
    have hgen : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (μ : PMF (QuantumState q₁)) (k : ℕ),
        ((PMF.iid (μ.map (QuantumState.cast hq)) k).bind fun f =>
          A.evalBit (encPair encUnary encBits (lam, z lam)) (QuantumState.tensorTuple f)) =
        ((PMF.iid μ k).bind fun f =>
          A.evalBit (encPair encUnary encBits (lam, z lam)) (QuantumState.tensorTuple f)) := by
      intro q₁ q₂ hq μ k
      subst hq
      have hcid : QuantumState.cast (rfl : q₁ = q₁) = id := funext fun ρ => QuantumState.cast_rfl ρ
      rw [hcid, PMF.map_id]
    exact hgen hqw (O.obfEval lam ⟨n lam, C₁⟩) (ℓ lam)
  have hdist_g : 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤ g 0 - g (ℓ lam) := by
    dsimp only [g]
    rw [O.hybridTuple_zero, O.hybridTuple_self, hcast_iid]
    exact hdist
  have hℓposR : (0 : ℝ) < (ℓ lam : ℝ) := by exact_mod_cast hℓ_pos lam
  have hdiff_avg : 1 / ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1)) ≤
    (g 0 - g (ℓ lam)) / (ℓ lam : ℝ) := by
    have : 1 / ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1)) =
        (1 / (((p.eval lam : ℕ) : ℝ) + 1)) / (ℓ lam : ℝ) := by rw [div_div, mul_comm]
    rw [this]; exact div_le_div_of_nonneg_right hdist_g (le_of_lt hℓposR)
  have hpow_le := hN2 lam (le_trans (le_max_right N1 N2) hlam)
  have hcast_A1 :
      ((O.obfEval lam ⟨n lam, C₁⟩).bind fun ρ => A1.evalBit cls ρ) =
      (((O.obfEval lam ⟨n lam, C₁⟩).map (QuantumState.cast hqw)).bind
        fun ρ => A1.evalBit cls ρ) := by
    rw [PMF.bind_map]
    congr 1; funext ρ
    have : ∀ {a b : ℕ} (hab : a = b) (σ : QuantumState a), A1.evalBit cls (σ.cast hab) =
      A1.evalBit cls σ := by
      intro a b hab σ; subst hab; rfl
    exact (this _ ρ).symm
  have hgapA1 : 2 / (((p'.eval lam : ℕ) : ℝ) + 1) ≤
      (((O.obfEval lam ⟨n lam, C₁⟩).bind fun ρ => A1.evalBit cls ρ) true).toReal -
      (((O.obfEval lam ⟨n lam, C₀⟩).bind fun ρ => A1.evalBit cls ρ) true).toReal := by
    rw [hcast_A1, hcomm_bind, hcomm_bind]
    have ha0 := (abs_le.mp herr0).2
    have ha1 := (abs_le.mp herr1).1
    have h4p : 2 / (((p'.eval lam : ℕ) : ℝ) + 1) ≤
        1 / (2 * ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1))) := by
      have hp'l : (4 : ℝ) * (ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1) ≤
          ((p'.eval lam : ℕ) : ℝ) + 1 := by exact_mod_cast hp' lam
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hhalf : 1 / (2 * ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1))) =
        (1 / ((ℓ lam : ℝ) * (((p.eval lam : ℕ) : ℝ) + 1))) / 2 := by rw [div_div, mul_comm]
    linarith
  have hres := hN1 lam (le_trans (le_max_left N1 N2) hlam) hgapA1
  rw [hExt' lam ⟨n lam, B₀ lam⟩ ⟨n lam, B₁ lam⟩ (z lam)]
  exact hres

end Papers.arxiv_2506_19542
