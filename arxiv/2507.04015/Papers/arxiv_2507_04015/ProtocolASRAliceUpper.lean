module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.ProtocolASR
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# Cheating Alice Upper Bound for Protocol 4 (Theorem C.1, Part 1)

Establishes the single-copy symmetry-basis identities, dual PSD bounds, optimal Helstrom
measurement properties, and the general entangled adaptive cheating Alice upper bound
`rotAliceCheatingProb (protocolASR N hN) ≤ (2 + √2) / 4` for all `N ≥ 2` (`main.tex:795-814`).

## Main definitions

* `asrAvgRho`: average single-copy state `ρ_avg = (1/4) ∑_c |Ψ_c⟩⟨Ψ_c|`.
* `asrAliceDiff`: conditional difference operator `D_p = (1/2) ∑_c (-1)^{c_p} |Ψ_c⟩⟨Ψ_c|`.
* `asrAliceDual`: dual operator `Q_p = (√2/2)(|u₀⟩⟨u₀| + |v_±⟩⟨v_±|)` dominating `± D_p`.
* `asrAliceOptKet`: Helstrom-optimal measurement ket `|e_+^(p)⟩ = (|u₀⟩ + |v_±⟩)/√2`.

## Main results

* `asrAliceDiff_le_dual`: single-copy PSD domination `± D_p ≤ Q_p`.
* `asrAliceDual_sum`: exact identity `Q_0 + Q_1 = 2 √2 ρ_avg`.
* `protocolASR_aliceCheatingProb_le`: `rotAliceCheatingProb (protocolASR N hN) ≤ (2 + √2) / 4`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Single-copy symmetry-basis identities and dual PSD bounds -/

/-- Exact decomposition of the four states `asrPsi c` in the symmetry basis `asrBasis`. -/
theorem asrPsi_eq_basis (c : Bool × Bool) :
    asrPsi c =
      match c with
      | (false, false) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (asrBasis 0 + asrBasis 1)
      | (false, true)  => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (asrBasis 0 + asrBasis 2)
      | (true, false)  => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (asrBasis 0 - asrBasis 2)
      | (true, true)   => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (asrBasis 0 - asrBasis 1) := by
  have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  rcases c with ⟨c₀, c₁⟩
  cases c₀ <;> cases c₁ <;>
    (ext ⟨a, b⟩;
     simp only [asrPsi_apply, asrBasis_apply, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
       Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul];
     cases a <;> cases b <;>
       simp [mul_add, hmul, hhalf])

/-- Average single-copy state `ρ_avg = (1/4) ∑_c |Ψ_c⟩⟨Ψ_c|`. -/
@[expose] noncomputable def asrAvgRho : Matrix QubitPair QubitPair ℂ :=
  (4⁻¹ : ℂ) • ∑ c : Bool × Bool, pureState (asrPsi c)

/-- Conditional difference `D_p = (1/2) ∑_c (-1)^{c_p} |Ψ_c⟩⟨Ψ_c|` for cheating Alice. -/
@[expose] noncomputable def asrAliceDiff (p : Bool) : Matrix QubitPair QubitPair ℂ :=
  (2⁻¹ : ℂ) • ∑ c : Bool × Bool,
    (if selectBit c p then (-1 : ℂ) else 1) • pureState (asrPsi c)

/-- Helstrom-optimal axis vector `v_± = (u₁ ± u₂)/√2`. -/
@[expose] noncomputable def asrAliceAxis (p : Bool) : EuclideanSpace ℂ QubitPair :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (asrBasis 1 + (if p then (-1 : ℂ) else 1) • asrBasis 2)

/-- Dual operator `Q_p = (√2 / 2) (|u₀⟩⟨u₀| + |v_±⟩⟨v_±|)` dominating `± D_p` for Theorem C.1. -/
@[expose] noncomputable def asrAliceDual (p : Bool) : Matrix QubitPair QubitPair ℂ :=
  (((Real.sqrt 2 / 2 : ℝ) : ℂ)) • (pureState (asrBasis 0) + pureState (asrAliceAxis p))

theorem asrAvgRho_eq_basis :
    asrAvgRho =
      (2⁻¹ : ℂ) • pureState (asrBasis 0) +
      (4⁻¹ : ℂ) • pureState (asrBasis 1) +
      (4⁻¹ : ℂ) • pureState (asrBasis 2) := by
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext r c
  simp only [asrAvgRho, Fintype.sum_prod_type, Fintype.sum_bool, asrPsi_eq_basis,
    Matrix.smul_apply, Matrix.add_apply, pureState_apply, WithLp.ofLp_smul, WithLp.ofLp_add,
    WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, star_mul,
    star_add, star_sub, hst]
  linear_combination
    (2⁻¹ * (asrBasis 0).ofLp r * star ((asrBasis 0).ofLp c) +
     4⁻¹ * (asrBasis 1).ofLp r * star ((asrBasis 1).ofLp c) +
     4⁻¹ * (asrBasis 2).ofLp r * star ((asrBasis 2).ofLp c)) * (2 * hmul)

theorem asrAliceDiff_eq_basis (p : Bool) (r c : QubitPair) :
    asrAliceDiff p r c =
      (((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
        ((asrBasis 0).ofLp r * star ((asrAliceAxis p).ofLp c) +
         (asrAliceAxis p).ofLp r * star ((asrBasis 0).ofLp c)) := by
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  cases p
  · simp only [asrAliceDiff, asrAliceAxis, Fintype.sum_prod_type, Fintype.sum_bool, selectBit_eq,
      asrPsi_eq_basis, Matrix.smul_apply, Matrix.add_apply, pureState_apply, WithLp.ofLp_smul,
      WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      star_mul, star_add, star_sub, star_one, hst, Complex.ofReal_div, Complex.ofReal_ofNat,
      Bool.false_eq_true, ↓reduceIte]
    linear_combination
      ((asrBasis 0).ofLp r * (star ((asrBasis 1).ofLp c) + star ((asrBasis 2).ofLp c)) +
       ((asrBasis 1).ofLp r + (asrBasis 2).ofLp r) * star ((asrBasis 0).ofLp c)) *
        (hmul - 2⁻¹ * hsq)
  · simp only [asrAliceDiff, asrAliceAxis, Fintype.sum_prod_type, Fintype.sum_bool, selectBit_eq,
      asrPsi_eq_basis, Matrix.smul_apply, Matrix.add_apply, pureState_apply, WithLp.ofLp_smul,
      WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      star_mul, star_add, star_sub, star_one, star_neg, hst, Complex.ofReal_div,
      Complex.ofReal_ofNat, Bool.false_eq_true, ↓reduceIte]
    linear_combination
      ((asrBasis 0).ofLp r * (star ((asrBasis 1).ofLp c) - star ((asrBasis 2).ofLp c)) +
       ((asrBasis 1).ofLp r - (asrBasis 2).ofLp r) * star ((asrBasis 0).ofLp c)) *
        (hmul - 2⁻¹ * hsq)

theorem asrAliceDual_sum :
    asrAliceDual false + asrAliceDual true = ((2 * Real.sqrt 2 : ℝ) : ℂ) • asrAvgRho := by
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [asrAvgRho_eq_basis]
  ext r c
  simp only [asrAliceDual, asrAliceAxis, Matrix.add_apply, Matrix.smul_apply, pureState_apply,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, star_mul,
    star_add, star_one, star_neg, hst, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Bool.false_eq_true, ↓reduceIte]
  linear_combination
    (((Real.sqrt 2 : ℝ) : ℂ) *
      ((asrBasis 1).ofLp r * star ((asrBasis 1).ofLp c) +
       (asrBasis 2).ofLp r * star ((asrBasis 2).ofLp c))) * hmul

/-- Single-copy dual PSD bound `± D_p ≤ Q_p` for Theorem C.1. -/
theorem asrAliceDiff_le_dual (p sgn : Bool) :
    (asrAliceDual p - (if sgn then (-1 : ℂ) else 1) • asrAliceDiff p).PosSemidef := by
  let w : EuclideanSpace ℂ QubitPair :=
    asrBasis 0 + (if sgn then (1 : ℂ) else -1) • asrAliceAxis p
  have heq : asrAliceDual p - (if sgn then (-1 : ℂ) else 1) • asrAliceDiff p =
      (Real.sqrt 2 / 2 : ℝ) • pureState w := by
    ext r c
    simp only [asrAliceDual, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      asrAliceDiff_eq_basis, pureState_apply, w, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    cases sgn <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, star_add, star_mul, star_one, star_neg]; ring)
  rw [heq]
  exact (posSemidef_pureState w).smul (by positivity)

/-! ### Helper for PSD traces and single-copy bound -/

theorem trace_mul_posSemidef_re_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re :=
  (Complex.nonneg_iff.mp (hA.trace_mul_nonneg hB)).1

/-- Single-copy dual bound for cheating Alice: for any `4 × 4` PSD matrices `M p g` with
`M false false + M false true = H` and `M true false + M true true = H`,
the average guessing score over uniform `(p, c)` is at most
`((2 + √2)/4) * 2 * ∑ c, ⟨Ψ_c, H Ψ_c⟩`. -/
theorem single_copy_alice_dual_bound
    (M : Bool → Bool → Matrix QubitPair QubitPair ℂ)
    (H : Matrix QubitPair QubitPair ℂ)
    (hM_psd : ∀ p g, (M p g).PosSemidef)
    (hM_sum : ∀ p, M p false + M p true = H) :
    ∑ p : Bool, ∑ c : Bool × Bool,
      (star (asrPsi c).ofLp ⬝ᵥ (M p (selectBit c p) *ᵥ (asrPsi c).ofLp)).re ≤
      ((2 + Real.sqrt 2) / 4) * 2 *
        ∑ c : Bool × Bool, (star (asrPsi c).ofLp ⬝ᵥ (H *ᵥ (asrPsi c).ofLp)).re := by
  have hpsi_tr : ∀ (X : Matrix QubitPair QubitPair ℂ) (c : Bool × Bool),
      star (asrPsi c).ofLp ⬝ᵥ (X *ᵥ (asrPsi c).ofLp) = (X * pureState (asrPsi c)).trace :=
    fun X c => (trace_mul_pureState X (asrPsi c)).symm
  have hsum_rho : ∑ c : Bool × Bool, (H * pureState (asrPsi c)).trace =
      (4 : ℂ) * (H * asrAvgRho).trace := by
    rw [asrAvgRho, Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_assoc]
    have h4 : (4 : ℂ) * 4⁻¹ = 1 := by norm_num
    rw [h4, one_mul, Matrix.mul_sum, trace_sum]
  have hbranch : ∀ p : Bool,
      ∑ c : Bool × Bool, (M p (selectBit c p) * pureState (asrPsi c)).trace =
        (2 : ℂ) * (H * asrAvgRho).trace +
        ((M p false - M p true) * asrAliceDiff p).trace := by
    intro p
    have hsplit : ∀ c : Bool × Bool,
        M p (selectBit c p) =
          (2⁻¹ : ℂ) • H +
            (if selectBit c p then (-2⁻¹ : ℂ) else (2⁻¹ : ℂ)) • (M p false - M p true) := by
      intro c
      rw [← hM_sum p]
      cases selectBit c p <;>
      · ext r₁ r₂
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Bool.false_eq_true, ↓reduceIte]
        ring
    have h1 : ∀ c : Bool × Bool,
        (M p (selectBit c p) * pureState (asrPsi c)).trace =
          (2⁻¹ : ℂ) * (H * pureState (asrPsi c)).trace +
          (2⁻¹ : ℂ) * (((M p false - M p true) *
            ((if selectBit c p then (-1 : ℂ) else 1) • pureState (asrPsi c))).trace) := by
      intro c
      rw [hsplit c, Matrix.add_mul, trace_add, Matrix.smul_mul, trace_smul, smul_eq_mul,
        Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
      cases selectBit c p <;> simp
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_rho]
    have h2 : ∑ c : Bool × Bool, ((M p false - M p true) *
          ((if selectBit c p then (-1 : ℂ) else 1) • pureState (asrPsi c))).trace =
        (2 : ℂ) * ((M p false - M p true) * asrAliceDiff p).trace := by
      rw [asrAliceDiff, Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_assoc]
      have h2' : (2 : ℂ) * 2⁻¹ = 1 := by norm_num
      rw [h2', one_mul, Matrix.mul_sum, trace_sum]
    rw [h2]
    ring
  have hdiff_le : ∀ p : Bool,
      (((M p false - M p true) * asrAliceDiff p).trace).re ≤
        (H * asrAliceDual p).trace.re := by
    intro p
    have hpos1 := trace_mul_posSemidef_re_nonneg (hM_psd p false) (asrAliceDiff_le_dual p false)
    have hpos2 := trace_mul_posSemidef_re_nonneg (hM_psd p true) (asrAliceDiff_le_dual p true)
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul, sub_neg_eq_add] at hpos1 hpos2
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hpos1
    rw [Matrix.mul_add, trace_add, Complex.add_re] at hpos2
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, ← hM_sum p, Matrix.add_mul, trace_add,
      Complex.add_re]
    linarith
  have htot_eq :
      ∑ p : Bool, ∑ c : Bool × Bool,
        (star (asrPsi c).ofLp ⬝ᵥ (M p (selectBit c p) *ᵥ (asrPsi c).ofLp)).re =
      4 * (H * asrAvgRho).trace.re +
        ∑ p : Bool, (((M p false - M p true) * asrAliceDiff p).trace).re := by
    have hstep : ∀ p : Bool,
        ∑ c : Bool × Bool,
          (star (asrPsi c).ofLp ⬝ᵥ (M p (selectBit c p) *ᵥ (asrPsi c).ofLp)).re =
        2 * (H * asrAvgRho).trace.re + (((M p false - M p true) * asrAliceDiff p).trace).re := by
      intro p
      simp_rw [hpsi_tr]
      rw [← Complex.re_sum, hbranch p, Complex.add_re]
      simp [Complex.mul_re]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [Fintype.sum_bool]
    ring
  have hdual_sum : ∑ p : Bool, (H * asrAliceDual p).trace.re =
      (2 * Real.sqrt 2) * (H * asrAvgRho).trace.re := by
    rw [Fintype.sum_bool, add_comm, ← Complex.add_re, ← trace_add, ← Matrix.mul_add,
      asrAliceDual_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
    simp [Complex.mul_re]
  have hrhs_eq : ∑ c : Bool × Bool, (star (asrPsi c).ofLp ⬝ᵥ (H *ᵥ (asrPsi c).ofLp)).re =
      4 * (H * asrAvgRho).trace.re := by
    simp_rw [hpsi_tr]
    rw [← Complex.re_sum, hsum_rho]
    simp [Complex.mul_re]
  rw [htot_eq, hrhs_eq]
  have hsum_le : ∑ p : Bool, (((M p false - M p true) * asrAliceDiff p).trace).re ≤
      ∑ p : Bool, (H * asrAliceDual p).trace.re :=
    Finset.sum_le_sum fun p _ => hdiff_le p
  rw [hdual_sum] at hsum_le
  linarith

/-! ### Optimal Helstrom measurement for achievability -/

/-- Optimal single-copy Helstrom measurement ket `|e_+^(p)⟩ = (|u₀⟩ + |v_±⟩)/√2` for cheating
Alice in Protocol 4. -/
@[expose] noncomputable def asrAliceOptKet (p : Bool) : EuclideanSpace ℂ QubitPair :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (asrBasis 0 + asrAliceAxis p)

theorem norm_asrAliceOptKet (p : Bool) : ‖asrAliceOptKet p‖ = 1 := by
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq_r : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsq4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
    calc ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hsq_r]; norm_num
  have hsq6 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 6 = 8 := by
    calc ((Real.sqrt 2 : ℝ) : ℂ) ^ 6 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hsq_r]; norm_num
  have hinner : star (asrAliceOptKet p).ofLp ⬝ᵥ (asrAliceOptKet p).ofLp = 1 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply,
      asrAliceOptKet, asrAliceAxis, asrBasis_apply, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    cases p <;>
    · simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_true,
        and_false, or_self, or_true, or_false, ↓reduceIte, mul_zero, one_mul,
        add_zero, zero_add, neg_mul, mul_neg, neg_neg, star_neg, star_add, star_mul, hst]
      ring_nf
      rw [inv_pow, inv_pow, hsq4, hsq6]
      norm_num
  have hsq : ‖asrAliceOptKet p‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hinner
    simp only [dotProduct, Complex.re_sum, Complex.one_re] at hre
    rw [EuclideanSpace.norm_sq_eq]
    convert hre using 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  nlinarith [norm_nonneg (asrAliceOptKet p)]

/-- Optimal single-copy guessing probability achieved by
`{|e_+^(p)⟩⟨e_+^(p)|, 1 - |e_+^(p)⟩⟨e_+^(p)|}` averaged over all `(c, p)`. -/
theorem asrAliceOpt_avg_prob (p : Bool) :
    ∑ c : Bool × Bool,
      (star (asrPsi c).ofLp ⬝ᵥ
        ((if selectBit c p then (1 : Matrix QubitPair QubitPair ℂ) - pureState (asrAliceOptKet p)
          else pureState (asrAliceOptKet p)) *ᵥ (asrPsi c).ofLp)).re =
      2 + Real.sqrt 2 := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hinv_eq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp; exact hsq2.symm
  have hinner_eq : ∀ c : Bool × Bool,
      star (asrPsi c).ofLp ⬝ᵥ (pureState (asrAliceOptKet p) *ᵥ (asrPsi c).ofLp) =
        (star (asrPsi c).ofLp ⬝ᵥ (asrAliceOptKet p).ofLp) *
          star (star (asrPsi c).ofLp ⬝ᵥ (asrAliceOptKet p).ofLp) := by
    intro c
    simp only [dotProduct, mulVec, pureState_apply, star_sum, star_mul, Pi.star_apply, star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hov : ∀ c : Bool × Bool,
      star (asrPsi c).ofLp ⬝ᵥ (asrAliceOptKet p).ofLp =
        (2⁻¹ : ℂ) *
          (1 + (if selectBit c p then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ) : ℂ) / 2) := by
    intro ⟨c₀, c₁⟩
    simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply, asrPsi_apply,
      asrAliceOptKet, asrAliceAxis, asrBasis_apply, selectBit_eq, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hsq3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [pow_succ, hsq2]
    have hst_half : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
    cases p <;> cases c₀ <;> cases c₁ <;>
    · simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, Bool.xor_false,
        Bool.xor_true, Bool.not_false, Bool.not_true, and_self, and_true, and_false, or_self,
        or_true, or_false, ↓reduceIte, zero_mul, mul_zero, one_mul, add_zero, zero_add, neg_mul,
        mul_neg, neg_neg, star_zero, star_one, star_neg, hst_half, hinv_eq]
      ring_nf
      simp only [hsq2, hsq3]
      ring
  have hov_sq : ∀ c : Bool × Bool,
      (star (asrPsi c).ofLp ⬝ᵥ (pureState (asrAliceOptKet p) *ᵥ (asrPsi c).ofLp)).re =
        if selectBit c p then (3 - 2 * Real.sqrt 2) / 8 else (3 + 2 * Real.sqrt 2) / 8 := by
    intro c
    rw [hinner_eq c, hov c]
    have hst_r : star ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    cases selectBit c p
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, star_mul, star_add, star_div₀, star_one,
        star_inv₀, star_ofNat, hst_r]
      have hC : ((2⁻¹ : ℂ) * (1 + ((Real.sqrt 2 : ℝ) : ℂ) / 2)) *
          ((1 + ((Real.sqrt 2 : ℝ) : ℂ) / 2) * 2⁻¹) =
          (((3 + 2 * Real.sqrt 2) / 8 : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [hsq2]; ring
      rw [hC, Complex.ofReal_re]
    · simp only [↓reduceIte, neg_mul, one_mul, star_mul, star_add, star_div₀, star_one, star_inv₀,
        star_ofNat, star_neg, hst_r]
      have hC : ((2⁻¹ : ℂ) * (1 + -((Real.sqrt 2 : ℝ) : ℂ) / 2)) *
          ((1 + -((Real.sqrt 2 : ℝ) : ℂ) / 2) * 2⁻¹) =
          (((3 - 2 * Real.sqrt 2) / 8 : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [hsq2]; ring
      rw [hC, Complex.ofReal_re]
  have hnorm1 : ∀ c : Bool × Bool,
      (star (asrPsi c).ofLp ⬝ᵥ ((1 : Matrix QubitPair QubitPair ℂ) *ᵥ (asrPsi c).ofLp)).re = 1 := by
    intro c
    rw [Matrix.one_mulVec]
    have hn : ‖asrPsi c‖ ^ 2 = 1 := by rw [norm_asrPsi c, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    rw [← hn]
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hterm : ∀ c : Bool × Bool,
      (star (asrPsi c).ofLp ⬝ᵥ
        ((if selectBit c p then (1 : Matrix QubitPair QubitPair ℂ) - pureState (asrAliceOptKet p)
          else pureState (asrAliceOptKet p)) *ᵥ (asrPsi c).ofLp)).re =
        if selectBit c p then (5 + 2 * Real.sqrt 2) / 8 else (3 + 2 * Real.sqrt 2) / 8 := by
    intro c
    cases hsel : selectBit c p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simpa [hsel] using hov_sq c
    · simp only [↓reduceIte, sub_mulVec, dotProduct_sub, Complex.sub_re, hnorm1 c]
      have h := hov_sq c
      simp only [hsel, ↓reduceIte] at h
      linarith
  simp_rw [hterm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, selectBit_eq]
  cases p <;> (simp only [Bool.false_eq_true, ↓reduceIte]; ring)

/-! ### Auxiliary permutations and Theorem C.1 -/

/-- Auxiliary shift equivalence XORing `(xS, pj)` onto the `m.2.2` classical slot. -/
private def asrShiftEquiv {N : ℕ} (A' : Type) (xS : TestAnn N) (pj : Bool) :
    (A' × ASRMsg N) ≃ (A' × ASRMsg N) where
  toFun am := (am.1, (am.2.1, am.2.2.1, (xorTestAnn am.2.2.2.1 xS, xor am.2.2.2.2 pj)))
  invFun am := (am.1, (am.2.1, am.2.2.1, (xorTestAnn am.2.2.2.1 xS, xor am.2.2.2.2 pj)))
  left_inv := fun ⟨_, _, _, _, _⟩ => by simp [xorTestAnn_self_cancel]
  right_inv := fun ⟨_, _, _, _, _⟩ => by simp [xorTestAnn_self_cancel]

/-- Matrix conjugation identity for `pureState (applyMat U ψ)`. -/
theorem pureState_applyMat {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    pureState (applyMat U ψ) = U * pureState ψ * Uᴴ := by
  ext i j
  simp only [pureState_apply, applyMat_apply, Matrix.mul_apply, conjTranspose_apply,
    mulVec, dotProduct, star_sum, star_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Splitting `Fin N → α` at a distinguished coordinate `j : Fin N`. -/
@[expose, simps] def splitFinFun {N : ℕ} {α : Type} (j : Fin N) :
    (Fin N → α) ≃ (({ i : Fin N // i ≠ j } → α) × α) where
  toFun f := (fun i => f i.1, f j)
  invFun p i := if h : i = j then p.2 else p.1 ⟨i, h⟩
  left_inv f := by funext i; by_cases h : i = j <;> simp [h]
  right_inv := fun ⟨g, v⟩ => by
    ext i
    · simp [i.2]
    · simp

/-- Quadratic form pullback `⟨M v, A M v⟩ = ⟨v, (Mᴴ A M) v⟩`. -/
private theorem star_mulVec_dotProduct_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℂ) (A : Matrix ι ι ℂ) (v : κ → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (A *ᵥ (M *ᵥ v)) = star v ⬝ᵥ ((Mᴴ * A * M) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-- Single-`(qDisc, sr)` reduction from `N` copies to `single_copy_alice_dual_bound`. -/
private theorem protocolASR_alice_per_qsr {N : ℕ} {A' : Type} [Fintype A']
    (φ : EuclideanSpace ℂ (A' × ((TestSubset N × UntestedIdx N) × (TestAnn N × Bool))))
    (sr : TestSubset N × UntestedIdx N)
    (G : TestAnn N → Bool → Bool → Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ)
    (F : Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ)
    (hG_psd : ∀ xS pj g, (G xS pj g).PosSemidef)
    (hG_sum : ∀ xS pj, G xS pj false + G xS pj true = F) :
    let st : (Fin N → Bool × Bool) → EuclideanSpace ℂ (A' × ASRMsg N) :=
      fun x => WithLp.toLp 2 fun am =>
        φ.ofLp (am.1, am.2.2) * (prodKet (fun i => asrPsi (x i))).ofLp am.2.1
    (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
      (star (st x).ofLp ⬝ᵥ
        (G (fun k => x (testedIndex sr.1 k)) (p (untestedIndex sr.1 sr.2))
          (selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2))) *ᵥ
          (st x).ofLp)).re) ≤
    ((2 + Real.sqrt 2) / 4) *
      ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
        (star (st x).ofLp ⬝ᵥ (F *ᵥ (st x).ofLp)).re := by
  intro st
  let j : Fin N := untestedIndex sr.1 sr.2
  let eX := splitFinFun (α := Bool × Bool) j
  let eP := splitFinFun (α := Bool) j
  rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
  have hinnerP : ∀ (xRest : { i : Fin N // i ≠ j } → Bool × Bool),
      (∑ c : Bool × Bool, ∑ p : Fin N → Bool,
        (star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ
          (G (fun k => eX.symm (xRest, c) (testedIndex sr.1 k))
            (p j) (selectBit (eX.symm (xRest, c) j) (p j)) *ᵥ
            (st (eX.symm (xRest, c))).ofLp)).re) ≤
      ((2 + Real.sqrt 2) / 4) *
        ∑ c : Bool × Bool, ∑ _p : Fin N → Bool,
          (star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ
            (F *ᵥ (st (eX.symm (xRest, c))).ofLp)).re := by
    intro xRest
    let xS : TestAnn N :=
      fun k => xRest ⟨testedIndex sr.1 k, testedIndex_ne_untestedIndex sr.1 k sr.2⟩
    have hxS_eq : ∀ c : Bool × Bool,
        (fun k => eX.symm (xRest, c) (testedIndex sr.1 k)) = xS := by
      intro c; funext k
      simp only [eX, splitFinFun, Equiv.coe_fn_symm_mk, xS]
      split_ifs with h
      · exact absurd h (testedIndex_ne_untestedIndex sr.1 k sr.2)
      · rfl
    have hxJ_eq : ∀ c : Bool × Bool, eX.symm (xRest, c) j = c := fun c => by
      simp [eX, splitFinFun]
    let restProd : QReg N → ℂ := fun q =>
      ∏ i : { i : Fin N // i ≠ j }, (asrPsi (xRest i)).ofLp (q i.1)
    let V' : Matrix (A' × ASRMsg N) QubitPair ℂ :=
      Matrix.of fun am u => if am.2.1 j = u then φ.ofLp (am.1, am.2.2) * restProd am.2.1 else 0
    have hV'_mul : ∀ c : Bool × Bool,
        V' *ᵥ (asrPsi c).ofLp = (st (eX.symm (xRest, c))).ofLp := by
      intro c; funext ⟨a', q, m2⟩
      simp only [mulVec, dotProduct, V', Matrix.of_apply, st, prodKet_apply]
      rw [Finset.sum_eq_single (q j)]
      · simp only [ite_true]
        have hprod_split : (∏ i : Fin N, (asrPsi (eX.symm (xRest, c) i)).ofLp (q i)) =
            restProd q * (asrPsi c).ofLp (q j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hxJ_eq c, mul_comm]
          congr 1
          let emb : { i : Fin N // i ≠ j } ≃ { i : Fin N // i ∈ Finset.univ.erase j } :=
            { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
              invFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_erase.mp hi).1⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [← Finset.prod_attach (Finset.univ.erase j)]
          dsimp only [restProd]
          rw [← Equiv.prod_comp emb.symm]
          refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [emb, eX, splitFinFun, hne]
        rw [hprod_split]; ring
      · intro u _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hquad : ∀ (X : Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ) (c : Bool × Bool),
        star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ (X *ᵥ (st (eX.symm (xRest, c))).ofLp) =
        star (asrPsi c).ofLp ⬝ᵥ ((V'ᴴ * X * V') *ᵥ (asrPsi c).ofLp) := fun X c => by
      rw [← hV'_mul c]
      exact star_mulVec_dotProduct_mulVec V' X (asrPsi c).ofLp
    let M : Bool → Bool → Matrix QubitPair QubitPair ℂ := fun pj g => V'ᴴ * G xS pj g * V'
    let H : Matrix QubitPair QubitPair ℂ := V'ᴴ * F * V'
    have hM_psd : ∀ pj g, (M pj g).PosSemidef := fun pj g =>
      (hG_psd xS pj g).conjTranspose_mul_mul_same V'
    have hM_sum : ∀ pj, M pj false + M pj true = H := by
      intro pj; dsimp only [M, H]
      rw [← Matrix.add_mul, ← Matrix.mul_add, hG_sum xS pj]
    have hlhs : (∑ c : Bool × Bool, ∑ p : Fin N → Bool,
          (star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ
            (G (fun k => eX.symm (xRest, c) (testedIndex sr.1 k))
              (p j) (selectBit (eX.symm (xRest, c) j) (p j)) *ᵥ
              (st (eX.symm (xRest, c))).ofLp)).re) =
        ∑ _pRest : { i : Fin N // i ≠ j } → Bool, ∑ pj : Bool, ∑ c : Bool × Bool,
          (star (asrPsi c).ofLp ⬝ᵥ (M pj (selectBit c pj) *ᵥ (asrPsi c).ofLp)).re := by
      simp_rw [hxS_eq, hxJ_eq, hquad]
      change (∑ c : Bool × Bool, ∑ p : Fin N → Bool,
        (star (asrPsi c).ofLp ⬝ᵥ (M (p j) (selectBit c (p j)) *ᵥ (asrPsi c).ofLp)).re) = _
      have h1 : ∀ c : Bool × Bool,
          (∑ p : Fin N → Bool,
            (star (asrPsi c).ofLp ⬝ᵥ (M (p j) (selectBit c (p j)) *ᵥ (asrPsi c).ofLp)).re) =
          ∑ _pRest : { i : Fin N // i ≠ j } → Bool, ∑ pj : Bool,
            (star (asrPsi c).ofLp ⬝ᵥ (M pj (selectBit c pj) *ᵥ (asrPsi c).ofLp)).re := by
        intro c
        rw [← Equiv.sum_comp eP.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun pRest _ => Finset.sum_congr rfl fun pj _ => ?_
        have hpj : eP.symm (pRest, pj) j = pj := by simp [eP, splitFinFun]
        rw [hpj]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pRest _ => Finset.sum_comm
    have hrhs : (∑ c : Bool × Bool, ∑ _p : Fin N → Bool,
          (star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ
            (F *ᵥ (st (eX.symm (xRest, c))).ofLp)).re) =
        ∑ _pRest : { i : Fin N // i ≠ j } → Bool,
          2 * ∑ c : Bool × Bool, (star (asrPsi c).ofLp ⬝ᵥ (H *ᵥ (asrPsi c).ofLp)).re := by
      simp_rw [hquad]
      change (∑ c : Bool × Bool, ∑ _p : Fin N → Bool,
        (star (asrPsi c).ofLp ⬝ᵥ (H *ᵥ (asrPsi c).ofLp)).re) = _
      have h1 : ∀ c : Bool × Bool,
          (∑ _p : Fin N → Bool, (star (asrPsi c).ofLp ⬝ᵥ (H *ᵥ (asrPsi c).ofLp)).re) =
          ∑ _pRest : { i : Fin N // i ≠ j } → Bool,
            2 * (star (asrPsi c).ofLp ⬝ᵥ (H *ᵥ (asrPsi c).ofLp)).re := by
        intro c
        rw [← Equiv.sum_comp eP.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun pRest _ => ?_
        simp [two_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pRest _ => (Finset.mul_sum _ _ _).symm
    rw [hlhs, hrhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun pRest _ => ?_
    have hbd := single_copy_alice_dual_bound M H hM_psd hM_sum
    linarith
  calc _ ≤ ∑ xRest : { i : Fin N // i ≠ j } → Bool × Bool,
          ((2 + Real.sqrt 2) / 4) *
            ∑ c : Bool × Bool, ∑ _p : Fin N → Bool,
              (star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ
                (F *ᵥ (st (eX.symm (xRest, c))).ofLp)).re :=
        Finset.sum_le_sum fun xRest _ => hinnerP xRest
    _ = ((2 + Real.sqrt 2) / 4) *
          ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
            (star (st x).ofLp ⬝ᵥ (F *ᵥ (st x).ofLp)).re := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]

/-- Roll back `liftA U` across `EA ⊗ 1_M ⊗ EB` and reindex the trace to `(A' × M) × B`. -/
private theorem trace_kronecker_liftA_conj {A' M B : Type} [Fintype A'] [Fintype M] [Fintype B]
    [DecidableEq M] [DecidableEq B]
    (U : Matrix (A' × M) (A' × M) ℂ) (EA : Matrix A' A' ℂ) (EB : Matrix B B ℂ)
    (ψ : EuclideanSpace ℂ (A' × (M × B))) :
    ((EA ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ EB)) *
      (liftA U * pureState ψ * (liftA U)ᴴ)).trace =
    (((Uᴴ * (EA ⊗ₖ (1 : Matrix M M ℂ)) * U) ⊗ₖ EB) *
      (pureState ψ).submatrix
        (fun p : (A' × M) × B => (p.1.1, p.1.2, p.2))
        (fun p : (A' × M) × B => (p.1.1, p.1.2, p.2))).trace := by
  let assoc : ((A' × M) × B) ≃ (A' × (M × B)) := Equiv.prodAssoc A' M B
  have hU : (liftA (B := B) U)ᴴ * (EA ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ EB)) * liftA U =
      ((Uᴴ * (EA ⊗ₖ (1 : Matrix M M ℂ)) * U) ⊗ₖ EB).submatrix assoc.symm assoc.symm := by
    ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, liftA_apply, kroneckerMap_apply,
      Matrix.one_apply, submatrix_apply, assoc, Equiv.prodAssoc_symm_apply]
    have hL : ∀ z : A' × (M × B),
        (∑ w : A' × (M × B),
          star (if w.2.2 = b₁ then U (w.1, w.2.1) (a₁, m₁) else 0) *
          (EA w.1 z.1 * ((if w.2.1 = z.2.1 then (1 : ℂ) else 0) * EB w.2.2 z.2.2))) *
          (if z.2.2 = b₂ then U (z.1, z.2.1) (a₂, m₂) else 0) =
        if z.2.2 = b₂ then
          (∑ am' : A' × M,
            star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (z.1, z.2.1))) *
            U (z.1, z.2.1) (a₂, m₂) * EB b₁ b₂
        else 0 := by
      intro ⟨za, zm, zb⟩
      by_cases hzb : zb = b₂
      · subst hzb
        simp only [ite_true]
        have hre : (∑ w : A' × (M × B),
              star (if w.2.2 = b₁ then U (w.1, w.2.1) (a₁, m₁) else 0) *
              (EA w.1 za * ((if w.2.1 = zm then (1 : ℂ) else 0) * EB w.2.2 zb))) =
            (∑ am' : A' × M,
              star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (za, zm))) * EB b₁ zb := by
          rw [Fintype.sum_prod_type]
          have hw : ∀ wa : A',
              (∑ wmb : M × B,
                star (if wmb.2 = b₁ then U (wa, wmb.1) (a₁, m₁) else 0) *
                (EA wa za * ((if wmb.1 = zm then (1 : ℂ) else 0) * EB wmb.2 zb))) =
              ∑ wm : M,
                star (U (wa, wm) (a₁, m₁)) * (EA wa za * (if wm = zm then (1 : ℂ) else 0)) *
                  EB b₁ zb := by
            intro wa; rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun wm _ => ?_
            rw [Finset.sum_eq_single b₁]
            · simp only [ite_true]; ring
            · intro wb _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          trans (∑ wa : A', ∑ wm : M,
              star (U (wa, wm) (a₁, m₁)) * (EA wa za * (if wm = zm then (1 : ℂ) else 0)) *
                EB b₁ zb)
          · exact Finset.sum_congr rfl fun wa _ => hw wa
          symm
          rw [Finset.sum_mul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun wa _ => Finset.sum_congr rfl fun wm _ => ?_
          simp [kroneckerMap_apply, Matrix.one_apply]
        rw [hre]; ring
      · simp [hzb]
    trans (∑ z : A' × (M × B),
        if z.2.2 = b₂ then
          (∑ am' : A' × M,
            star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (z.1, z.2.1))) *
            U (z.1, z.2.1) (a₂, m₂) * EB b₁ b₂
        else 0)
    · exact Finset.sum_congr rfl fun z _ => hL z
    rw [Fintype.sum_prod_type]
    have hzc : ∀ za : A',
        (∑ zmb : M × B,
          if zmb.2 = b₂ then
            (∑ am' : A' × M,
              star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (za, zmb.1))) *
              U (za, zmb.1) (a₂, m₂) * EB b₁ b₂
          else 0) =
        ∑ zm : M,
          (∑ am' : A' × M,
            star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (za, zm))) *
            U (za, zm) (a₂, m₂) * EB b₁ b₂ := by
      intro za; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun zm _ => ?_
      rw [Finset.sum_eq_single b₂]
      · simp
      · intro zb _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    trans (∑ za : A', ∑ zm : M,
        (∑ am' : A' × M,
          star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (za, zm))) *
          U (za, zm) (a₂, m₂) * EB b₁ b₂)
    · exact Finset.sum_congr rfl fun za _ => hzc za
    symm
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun za _ => Finset.sum_congr rfl fun zm _ => ?_
    simp [kroneckerMap_apply, Matrix.one_apply]
  calc ((EA ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ EB)) * (liftA U * pureState ψ * (liftA U)ᴴ)).trace
      = (((liftA U)ᴴ * (EA ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ EB)) * liftA U) * pureState ψ).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    _ = ((((Uᴴ * (EA ⊗ₖ (1 : Matrix M M ℂ)) * U) ⊗ₖ EB).submatrix assoc.symm assoc.symm) *
          pureState ψ).trace := by rw [hU]
    _ = _ := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, submatrix_apply]
        rw [← Equiv.sum_comp assoc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp assoc]
        refine Finset.sum_congr rfl fun j _ => by simp [assoc]

/-- Upper bound of Theorem C.1 (`main.tex:795-814`): for every `N ≥ 2`, no cheating Alice strategy
in Protocol 4 can exceed success probability `(2 + √2) / 4`. -/
theorem protocolASR_aliceCheatingProb_le (N : ℕ) (hN : 2 ≤ N) :
    rotAliceCheatingProb (protocolASR N hN) ≤ (2 + Real.sqrt 2) / 4 := by
  classical
  let _ : DecidableEq (ASRA N) := (protocolASR N hN).decEqA
  let _ : DecidableEq (ASRMsg N) := (protocolASR N hN).decEqM
  let _ : DecidableEq (ASRB N) := (protocolASR N hN).decEqB
  -- Upper bound: for EVERY `S : CheatingAlice (protocolASR N hN) Bool`,
  -- `rotAliceSuccessProb (protocolASR N hN) S ≤ (2 + √2) / 4`.
  refine rotAliceCheatingProb_le (P := protocolASR N hN) fun S => ?_
  let A' := Fin (S.ancDim + 1)
  let uA : Fin 3 → Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ := S.unitaryA
  let uB : Fin 3 → Matrix (ASRMsg N × ASRB N) (ASRMsg N × ASRB N) ℂ := (protocolASR N hN).unitaryB
  let U0 : Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ := uA 0
  let ψ0 : EuclideanSpace ℂ (A' × ASRMsg N) :=
    applyMat U0 (prodState S.initA (basisKet (defaultASRMsg N hN)))
  have hnormψ0 : ‖ψ0‖ = 1 := by
    have hU0 : U0 ∈ unitaryGroup (A' × ASRMsg N) ℂ := S.unitaryA_mem (0 : Fin 3)
    dsimp only [ψ0]
    rw [norm_applyMat hU0, norm_prodState, S.initA_norm, norm_basisKet, mul_one]
  let φ0 : QReg N → EuclideanSpace ℂ (A' × ((TestSubset N × UntestedIdx N) × (TestAnn N × Bool))) :=
    fun qDisc => WithLp.toLp 2 fun am2 => ψ0.ofLp (am2.1, (qDisc, am2.2))
  have hsum_φ0 : ∑ qDisc : QReg N, ‖φ0 qDisc‖ ^ 2 = 1 := by
    have hsq : ‖ψ0‖ ^ 2 = 1 := by rw [hnormψ0, one_pow]
    rw [← hsq, EuclideanSpace.norm_sq_eq]
    let e0 : (A' × ASRMsg N) ≃
        (QReg N × (A' × ((TestSubset N × UntestedIdx N) × (TestAnn N × Bool)))) :=
      { toFun := fun ⟨a', q, m2⟩ => (q, (a', m2))
        invFun := fun ⟨q, a', m2⟩ => (a', (q, m2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun qDisc _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  let round0State : QReg N → (Fin N → Bool × Bool) → EuclideanSpace ℂ (A' × ASRMsg N) :=
    fun qDisc x => WithLp.toLp 2 fun am =>
      (φ0 qDisc).ofLp (am.1, am.2.2) * (prodKet (fun i => asrPsi (x i))).ofLp am.2.1
  have hnorm_round0 : ∀ qDisc x, ‖round0State qDisc x‖ ^ 2 = ‖φ0 qDisc‖ ^ 2 := by
    intro qDisc x
    let e0 : (A' × ASRMsg N) ≃
        (QReg N × (A' × ((TestSubset N × UntestedIdx N) × (TestAnn N × Bool)))) :=
      { toFun := fun ⟨a', q, m2⟩ => (q, (a', m2))
        invFun := fun ⟨q, a', m2⟩ => (a', (q, m2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]
    simp only [e0, Equiv.coe_fn_symm_mk, round0State, norm_mul, mul_pow]
    have hfactor : ∀ q : QReg N,
        (∑ am2 : A' × ((TestSubset N × UntestedIdx N) × (TestAnn N × Bool)),
          ‖(φ0 qDisc).ofLp am2‖ ^ 2 * ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2) =
        ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2 * ‖φ0 qDisc‖ ^ 2 := by
      intro q
      rw [← Finset.sum_mul, mul_comm, EuclideanSpace.norm_sq_eq]
    simp_rw [hfactor, ← Finset.sum_mul]
    have hp : ∑ q : QReg N, ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_prodKet_sq]; simp [norm_asrPsi]
    rw [hp, one_mul]
  -- Rolled-back Round-2 POVM on `A' × ASRMsg N`.
  let U2 : Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ := uA 2
  let E2 : Bool → Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ := fun g =>
    U2ᴴ * (S.measA.effect g ⊗ₖ (1 : Matrix (ASRMsg N) (ASRMsg N) ℂ)) * U2
  have hE2_psd : ∀ g, (E2 g).PosSemidef := fun g =>
    ((S.measA.posSemidef g).kronecker PosSemidef.one).conjTranspose_mul_mul_same U2
  have hE2_sum : E2 false + E2 true = 1 := by
    dsimp only [E2]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_kronecker]
    have hs := S.measA.sum_effect
    rw [Fintype.sum_bool, add_comm (S.measA.effect true)] at hs
    rw [hs, one_kronecker_one, Matrix.mul_one]
    exact mem_unitaryGroup_iff'.mp (S.unitaryA_mem (2 : Fin 3))
  -- Projector onto `m.2.1 = sr` on `A' × ASRMsg N`.
  let projSR : (TestSubset N × UntestedIdx N) → Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ :=
    fun sr => Matrix.of fun am₁ am₂ => if am₁ = am₂ ∧ am₁.2.2.1 = sr then 1 else 0
  have hprojSR_herm : ∀ sr, (projSR sr)ᴴ = projSR sr := by
    intro sr; ext x y
    simp only [conjTranspose_apply, projSR, Matrix.of_apply]
    by_cases h : y = x ∧ y.2.2.1 = sr
    · rcases h with ⟨rfl, hy⟩; simp [hy]
    · have h' : ¬ (x = y ∧ x.2.2.1 = sr) := fun ⟨hxy, hx⟩ => h ⟨hxy.symm, hxy ▸ hx⟩
      simp [h, h']
  have hprojSR_sq : ∀ sr, projSR sr * projSR sr = projSR sr := by
    intro sr; ext x y
    simp only [Matrix.mul_apply, projSR, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · by_cases h : x = y ∧ x.2.2.1 = sr
      · rcases h with ⟨rfl, hx⟩; simp [hx]
      · by_cases hx : x.2.2.1 = sr
        · have hxy : x ≠ y := fun hxy => h ⟨hxy, hx⟩
          simp [hx, hxy]
        · simp [hx]
    · intro z _ hzx; simp [Ne.symm hzx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hprojSR_sum : ∑ sr : TestSubset N × UntestedIdx N, projSR sr = 1 := by
    ext x y
    simp only [Matrix.sum_apply, projSR, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [true_and, ite_true]
      rw [Finset.sum_eq_single x.2.2.1]
      · simp
      · intro sr _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hxy]
  -- Effective operator `G sr xS pj g` and its sum `F sr = (U1)ᴴ * projSR sr * U1`.
  let U1 : Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ := uA 1
  let G : (TestSubset N × UntestedIdx N) → TestAnn N → Bool → Bool →
      Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ := fun sr xS pj g =>
    let X := permUnitary (asrShiftEquiv A' xS pj)
    U1ᴴ * projSR sr * Xᴴ * E2 g * X * projSR sr * U1
  let F : (TestSubset N × UntestedIdx N) → Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ :=
    fun sr => U1ᴴ * projSR sr * U1
  have hG_psd : ∀ sr xS pj g, (G sr xS pj g).PosSemidef := by
    intro sr xS pj g
    let M := permUnitary (asrShiftEquiv A' xS pj) * projSR sr * U1
    have hGM : G sr xS pj g = Mᴴ * E2 g * M := by
      dsimp only [G, M]
      simp only [conjTranspose_mul, hprojSR_herm sr, Matrix.mul_assoc]
    rw [hGM]
    exact (hE2_psd g).conjTranspose_mul_mul_same M
  have hG_sum : ∀ sr xS pj, G sr xS pj false + G sr xS pj true = F sr := by
    intro sr xS pj
    let X := permUnitary (asrShiftEquiv A' xS pj)
    have hXu : Xᴴ * X = 1 := mem_unitaryGroup_iff'.mp (permUnitary_mem_unitaryGroup _)
    calc G sr xS pj false + G sr xS pj true
        = U1ᴴ * projSR sr * Xᴴ * (E2 false + E2 true) * X * projSR sr * U1 := by
          dsimp only [G, X]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = U1ᴴ * projSR sr * (Xᴴ * X) * projSR sr * U1 := by
          rw [hE2_sum, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U1ᴴ * (projSR sr * projSR sr) * U1 := by
          rw [hXu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = F sr := by rw [hprojSR_sq sr]
  have hF_sum : ∑ sr : TestSubset N × UntestedIdx N, F sr = 1 := by
    dsimp only [F]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hprojSR_sum, Matrix.mul_one]
    exact mem_unitaryGroup_iff'.mp (S.unitaryA_mem (1 : Fin 3))
  -- Compute the state right before `U2` (after `uB 1`).
  let initState : EuclideanSpace ℂ (A' × (ASRMsg N × ASRB N)) :=
    prodState S.initA (prodState (basisKet (defaultASRMsg N hN)) (asrInitB N hN))
  let ψBefore2 : EuclideanSpace ℂ (A' × (ASRMsg N × ASRB N)) :=
    applyMat (liftB (uB 1))
      (applyMat (liftA U1)
        (applyMat (liftB (uB 0))
          (applyMat (liftA U0) initState)))
  have hψBefore2 : ∀ (am : A' × ASRMsg N) (b : ASRB N),
      ψBefore2.ofLp (am.1, am.2, b) =
        if b.2.2.2 = am.2.2.1 then
          ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
            (applyMat (permUnitary (asrShiftEquiv A'
                (fun k => b.2.1 (testedIndex b.2.2.2.1 k))
                (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))))
              (applyMat (projSR b.2.2.2)
                (applyMat U1 (round0State b.1 b.2.1)))).ofLp am
        else 0 := by
    intro ⟨a', m⟩ ⟨qDisc, x, p, sr⟩
    -- Step 1: after Round 0 (`U0` then `uB 0`).
    have hR0 : ∀ (a₁ : A') (m₁ : ASRMsg N) (b₁ : ASRB N),
        (applyMat (liftB (uB 0))
          (applyMat (liftA U0) initState)).ofLp (a₁, m₁, b₁) =
        if b₁.2.2.2 = defaultSR N hN then
          ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ * (round0State b₁.1 b₁.2.1).ofLp (a₁, m₁)
        else 0 := by
      intro a₁ m₁ b₁
      have huB0 : uB 0 = permUnitary (asrBobEquiv0 N) := by
        ext i j; simp [uB,
          protocolASR_unitaryB,
            permUnitary_apply]
      rw [huB0, applyMat_liftB_permUnitary_apply]
      simp only [asrBobEquiv0_symm_apply]
      have hA0 : ∀ (a₂ : A') (m₂ : ASRMsg N) (b₂ : ASRB N),
          (applyMat (liftA U0) initState).ofLp (a₂, m₂, b₂) =
          ψ0.ofLp (a₂, m₂) * (asrInitB N hN).ofLp b₂ := by
        intro a₂ m₂ b₂
        simp only [applyMat_apply, mulVec, dotProduct, liftA_apply, ψ0]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ am' : A' × ASRMsg N,
            (∑ b' : ASRB N,
              (if b₂ = b' then U0 (a₂, m₂) am' else 0) *
              initState.ofLp (am'.1, am'.2, b')) =
            U0 (a₂, m₂) am' *
              ((prodState S.initA (basisKet (defaultASRMsg N hN))).ofLp am' *
                (asrInitB N hN).ofLp b₂) := by
          intro am'
          rw [Finset.sum_eq_single b₂]
          · simp only [ite_true, initState, prodState_apply]; ring
          · intro b' _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have h2 : (∑ am' : A' × ASRMsg N, ∑ b' : ASRB N,
              (if b₂ = b' then U0 (a₂, m₂) am' else 0) *
              initState.ofLp (am'.1, am'.2, b')) =
            ∑ am' : A' × ASRMsg N,
              U0 (a₂, m₂) am' *
                ((prodState S.initA (basisKet (defaultASRMsg N hN))).ofLp am' *
                  (asrInitB N hN).ofLp b₂) :=
          Finset.sum_congr rfl fun am' _ => h1 am'
        have h3 : (∑ x : A', ∑ mb : ASRMsg N × ASRB N,
              (if b₂ = mb.2 then U0 (a₂, m₂) (x, mb.1) else 0) *
              initState.ofLp (x, mb)) =
            ∑ am' : A' × ASRMsg N, ∑ b' : ASRB N,
              (if b₂ = b' then U0 (a₂, m₂) am' else 0) *
              initState.ofLp (am'.1, am'.2, b') := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type]
        change (∑ x : A', ∑ mb : ASRMsg N × ASRB N,
            (if b₂ = mb.2 then U0 (a₂, m₂) (x, mb.1) else 0) *
            initState.ofLp (x, mb)) = _
        rw [h3, h2]
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun am' _ => by ring
      rw [hA0]
      simp only [asrInitB_apply, round0State, φ0, prodKet_apply]
      by_cases hsr : b₁.2.2.2 = defaultSR N hN
      · simp only [hsr, ite_true]; ring
      · simp [hsr]
    -- Step 2: after `liftA U1` and `liftB (uB 1)`.
    have huB1 : uB 1 = permUnitary (asrBobEquiv1 N hN) := by
      ext i j; simp [uB,
        protocolASR_unitaryB,
          permUnitary_apply, show (1 : Fin 3) ≠ 0 by decide]
    dsimp only [ψBefore2]
    rw [huB1, applyMat_liftB_permUnitary_apply]
    simp only [asrBobEquiv1_symm_apply]
    have hsw : Equiv.swap (defaultSR N hN) m.2.1 sr = defaultSR N hN ↔ sr = m.2.1 := by
      constructor
      · intro h; have := congrArg (Equiv.swap (defaultSR N hN) m.2.1) h; simpa using this
      · intro h; subst h; simp
    -- Apply `liftA U1` to the Round-0 state.
    have hA1 : ∀ (a₂ : A') (m₂ : ASRMsg N) (b₂ : ASRB N),
        (applyMat (liftA U1)
          (applyMat (liftB (uB 0))
            (applyMat (liftA U0) initState))).ofLp (a₂, m₂, b₂) =
        if b₂.2.2.2 = defaultSR N hN then
          ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
            (applyMat U1 (round0State b₂.1 b₂.2.1)).ofLp (a₂, m₂)
        else 0 := by
      intro a₂ m₂ b₂
      change (∑ z : A' × (ASRMsg N × ASRB N),
          liftA U1 (a₂, m₂, b₂) z *
          (applyMat (liftB (uB 0))
            (applyMat (liftA U0) initState)).ofLp z) = _
      simp_rw [liftA_apply]
      have hre : (∑ z : A' × (ASRMsg N × ASRB N),
            (if b₂ = z.2.2 then U1 (a₂, m₂) (z.1, z.2.1) else 0) *
            (applyMat (liftB (uB 0))
              (applyMat (liftA U0) initState)).ofLp z) =
          ∑ am' : A' × ASRMsg N, ∑ b' : ASRB N,
            (if b₂ = b' then U1 (a₂, m₂) am' else 0) *
            (applyMat (liftB (uB 0))
              (applyMat (liftA U0) initState)).ofLp (am'.1, am'.2, b') := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
      rw [hre]
      have hcol : ∀ am' : A' × ASRMsg N,
          (∑ b' : ASRB N,
            (if b₂ = b' then U1 (a₂, m₂) am' else 0) *
            (applyMat (liftB (uB 0))
              (applyMat (liftA U0) initState)).ofLp (am'.1, am'.2, b')) =
          if b₂.2.2.2 = defaultSR N hN then
            ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
              (U1 (a₂, m₂) am' * (round0State b₂.1 b₂.2.1).ofLp am')
          else 0 := by
        intro am'
        rw [Finset.sum_eq_single b₂]
        · simp only [ite_true, hR0]
          split_ifs <;> ring
        · intro b' _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      trans (∑ am' : A' × ASRMsg N,
          if b₂.2.2.2 = defaultSR N hN then
            ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
              (U1 (a₂, m₂) am' * (round0State b₂.1 b₂.2.1).ofLp am')
          else 0)
      · exact Finset.sum_congr rfl fun am' _ => hcol am'
      by_cases hsr : b₂.2.2.2 = defaultSR N hN
      · simp only [hsr, ite_true, ← Finset.mul_sum]
        rfl
      · simp [hsr]
    rw [hA1]
    by_cases hsr : sr = m.2.1
    · subst hsr
      simp only [Equiv.swap_apply_right, ite_true]
      congr 1
      rw [applyMat_permUnitary_apply]
      simp only [asrShiftEquiv, Equiv.coe_fn_symm_mk]
      let target : A' × ASRMsg N :=
        (a', m.1, m.2.1, xorTestAnn m.2.2.1 (fun k => x (testedIndex m.2.1.1 k)),
          xor m.2.2.2 (p (untestedIndex m.2.1.1 m.2.1.2)))
      change (applyMat U1 (round0State qDisc x)).ofLp target =
        ∑ z : A' × ASRMsg N, projSR m.2.1 target z * (applyMat U1 (round0State qDisc x)).ofLp z
      symm
      rw [Finset.sum_eq_single target]
      · simp [projSR, target]
      · intro z _ hne; simp [projSR, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hns : Equiv.swap (defaultSR N hN) m.2.1 sr ≠ defaultSR N hN :=
        fun h => hsr (hsw.mp h)
      simp [hsr, hns]
  -- Roll back `U2` and evaluate `rotAliceSuccessProb (protocolASR N hN) S`.
  have hstate_eq : (protocolASR N hN).aliceCheatState S = applyMat (liftA U2) ψBefore2 := by
    rw [TwoPartyProtocol.aliceCheatState_eq]
    change runRounds 3 uA uB initState = _
    rw [runRounds_succ, runRounds_succ, runRounds_succ, runRounds_zero]
    have h11 : ((Fin.last 1 : Fin 2).castSucc : Fin 3) = 1 := by decide
    have h00 : (((Fin.last 0 : Fin 1).castSucc : Fin 2).castSucc : Fin 3) = 0 := by decide
    have huB2 : uB (Fin.last 2) = 1 := by
      ext i j; simp [uB,
        protocolASR_unitaryB,
          Matrix.one_apply]
    have h2eq : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [h11, h00, huB2, liftB_one, applyMat_one, h2eq]
  have hprob_g : ∀ y : Bool,
      (protocolASR N hN).aliceCheatProb S y y =
        ((8 : ℝ) ^ N)⁻¹ *
          ∑ qDisc : QReg N, ∑ sr : TestSubset N × UntestedIdx N,
            ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
              if selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = y then
                (star (round0State qDisc x).ofLp ⬝ᵥ
                  (G sr (fun k => x (testedIndex sr.1 k)) (p (untestedIndex sr.1 sr.2)) y *ᵥ
                    (round0State qDisc x).ofLp)).re
              else 0 := by
    intro y
    rw [TwoPartyProtocol.aliceCheatProb_eq, jointProb_eq_densityProb, POVM.densityProb,
      jointPOVM_effect, hstate_eq]
    change ((S.measA.effect y ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ
      (asrMeasB N).effect y)) * pureState (applyMat (liftA U2) ψBefore2)).trace.re = _
    rw [pureState_applyMat]
    -- Roll back `liftA U2`.
    rw [trace_kronecker_liftA_conj U2 (S.measA.effect y) ((asrMeasB N).effect y) ψBefore2]
    -- Now evaluate the trace in `(A' × ASRMsg N) × ASRB N` using diagonal `measB`!
    have hmeasB : ∀ b₁ b₂ : ASRB N,
        (asrMeasB N).effect y b₁ b₂ =
          if b₁ = b₂ ∧ selectBit (b₁.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2))
            (b₁.2.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2)) = y then 1 else 0 :=
      fun b₁ b₂ => by
        rw [asrMeasB_eq]
        exact @povm_basis_map_effect (ASRB N) Bool _ (Classical.decEq _) _ _ _ y b₁ b₂
    have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := by positivity
    have hc8 : ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
        star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) = (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_of_lt h8pos)]
    have htr_val : ((E2 y ⊗ₖ (asrMeasB N).effect y) *
          (pureState ψBefore2).submatrix
            (fun p : (A' × ASRMsg N) × ASRB N => (p.1.1, p.1.2, p.2))
            (fun p : (A' × ASRMsg N) × ASRB N => (p.1.1, p.1.2, p.2))).trace =
        (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ *
          ∑ b : ASRB N,
            if selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
                (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y then
              star (round0State b.1 b.2.1).ofLp ⬝ᵥ
                (G b.2.2.2 (fun k => b.2.1 (testedIndex b.2.2.2.1 k))
                  (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) y *ᵥ
                  (round0State b.1 b.2.1).ofLp)
            else 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
        submatrix_apply, pureState_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcol : ∀ am₁ : A' × ASRMsg N,
          (∑ x : (A' × ASRMsg N) × ASRB N,
            (E2 y am₁ x.1 * (asrMeasB N).effect y b x.2) *
              (ψBefore2.ofLp (x.1.1, x.1.2, x.2) * star (ψBefore2.ofLp (am₁.1, am₁.2, b)))) =
          if selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
              (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y then
            ∑ am₂ : A' × ASRMsg N,
              E2 y am₁ am₂ * (ψBefore2.ofLp (am₂.1, am₂.2, b) *
                star (ψBefore2.ofLp (am₁.1, am₁.2, b)))
          else 0 := by
        intro am₁
        rw [Fintype.sum_prod_type]
        have h1 : ∀ am₂ : A' × ASRMsg N,
            (∑ b₂ : ASRB N,
              (E2 y am₁ am₂ * (asrMeasB N).effect y b b₂) *
                (ψBefore2.ofLp (am₂.1, am₂.2, b₂) * star (ψBefore2.ofLp (am₁.1, am₁.2, b)))) =
            if selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
                (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y then
              E2 y am₁ am₂ * (ψBefore2.ofLp (am₂.1, am₂.2, b) *
                star (ψBefore2.ofLp (am₁.1, am₁.2, b)))
            else 0 := by
          intro am₂
          rw [Finset.sum_eq_single b]
          · rw [hmeasB b b]; by_cases hs : selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
                (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y <;> simp [hs]
          · intro b₂ _ hne; rw [hmeasB b b₂]; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        trans (∑ am₂ : A' × ASRMsg N,
            if selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
                (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y then
              E2 y am₁ am₂ * (ψBefore2.ofLp (am₂.1, am₂.2, b) *
                star (ψBefore2.ofLp (am₁.1, am₁.2, b)))
            else 0)
        · exact Finset.sum_congr rfl fun am₂ _ => h1 am₂
        split_ifs <;> simp
      trans (∑ am₁ : A' × ASRMsg N,
          if selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
              (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y then
            ∑ am₂ : A' × ASRMsg N,
              E2 y am₁ am₂ * (ψBefore2.ofLp (am₂.1, am₂.2, b) *
                star (ψBefore2.ofLp (am₁.1, am₁.2, b)))
          else 0)
      · exact Finset.sum_congr rfl fun am₁ _ => hcol am₁
      by_cases hsel : selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
          (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y
      · simp only [hsel, ite_true]
        -- Notice `ψBefore2 (am, b) = (√(8^N))⁻¹ * (X * projSR sr * U1 * round0State) am`!
        let X := permUnitary (asrShiftEquiv A'
          (fun k => b.2.1 (testedIndex b.2.2.2.1 k))
          (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)))
        let v : EuclideanSpace ℂ (A' × ASRMsg N) :=
          applyMat X (applyMat (projSR b.2.2.2) (applyMat U1 (round0State b.1 b.2.1)))
        have hv_eq : ∀ am : A' × ASRMsg N,
            ψBefore2.ofLp (am.1, am.2, b) = ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ * v.ofLp am := by
          intro am
          rw [hψBefore2 am b]
          by_cases hsr : b.2.2.2 = am.2.2.1
          · simp only [hsr, ite_true, v, X]
          · simp only [hsr, ite_false]
            symm; rw [mul_eq_zero]; right
            dsimp only [v, X]
            rw [applyMat_permUnitary_apply]
            simp only [asrShiftEquiv, Equiv.coe_fn_symm_mk, applyMat_apply, mulVec, dotProduct,
              projSR, Matrix.of_apply]
            refine Finset.sum_eq_zero fun z _ => ?_
            have hne : am.2.2.1 ≠ b.2.2.2 := Ne.symm hsr
            simp [hne]
        have hsum_v : (∑ am₁ : A' × ASRMsg N, ∑ am₂ : A' × ASRMsg N,
              E2 y am₁ am₂ * (ψBefore2.ofLp (am₂.1, am₂.2, b) *
                star (ψBefore2.ofLp (am₁.1, am₁.2, b)))) =
            (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ * (star v.ofLp ⬝ᵥ (E2 y *ᵥ v.ofLp)) := by
          simp_rw [hv_eq, star_mul]
          simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun am₁ _ => Finset.sum_congr rfl fun am₂ _ => ?_
          calc E2 y am₁ am₂ * ((((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ * v.ofLp am₂) *
                (star (v.ofLp am₁) * star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹)))
              = ((((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                  star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹)) *
                (star (v.ofLp am₁) * (E2 y am₁ am₂ * v.ofLp am₂)) := by ring
            _ = _ := by rw [hc8]
        rw [hsum_v]
        congr 1
        -- Pull `X * projSR * U1` into `G`:
        have hv_mat : v.ofLp = (X * projSR b.2.2.2 * U1) *ᵥ (round0State b.1 b.2.1).ofLp := by
          dsimp only [v]
          rw [← applyMat_mul, ← applyMat_mul, Matrix.mul_assoc]
          exact funext (applyMat_apply _ _)
        rw [hv_mat]
        have hpull := star_mulVec_dotProduct_mulVec (X * projSR b.2.2.2 * U1) (E2 y)
          (round0State b.1 b.2.1).ofLp
        rw [hpull]
        have hGeq : (X * projSR b.2.2.2 * U1)ᴴ * E2 y * (X * projSR b.2.2.2 * U1) =
            G b.2.2.2 (fun k => b.2.1 (testedIndex b.2.2.2.1 k))
              (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) y := by
          dsimp only [G, X]
          simp only [conjTranspose_mul, hprojSR_herm, Matrix.mul_assoc]
        rw [hGeq]
      · simp [hsel]
    rw [htr_val]
    have hre8 : ((((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ *
          ∑ b : ASRB N,
            if selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
                (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y then
              star (round0State b.1 b.2.1).ofLp ⬝ᵥ
                (G b.2.2.2 (fun k => b.2.1 (testedIndex b.2.2.2.1 k))
                  (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) y *ᵥ
                  (round0State b.1 b.2.1).ofLp)
            else 0).re =
        ((8 : ℝ) ^ N)⁻¹ *
          ∑ b : ASRB N,
            if selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
                (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y then
              (star (round0State b.1 b.2.1).ofLp ⬝ᵥ
                (G b.2.2.2 (fun k => b.2.1 (testedIndex b.2.2.2.1 k))
                  (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) y *ᵥ
                  (round0State b.1 b.2.1).ofLp)).re
            else 0 := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [hre8]
    congr 1
    -- Reorder `∑ b : ASRB N` into `∑ qDisc, ∑ sr, ∑ x, ∑ p`.
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun qDisc _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Fin N → Bool × Bool)]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin N → Bool)]
    rw [Finset.sum_comm]
    have hswap2 : ∀ x : Fin N → Bool × Bool,
        (∑ p : Fin N → Bool, ∑ sr : TestSubset N × UntestedIdx N,
          if selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = y then
            (star (round0State qDisc x).ofLp ⬝ᵥ
              (G sr (fun k => x (testedIndex sr.1 k)) (p (untestedIndex sr.1 sr.2)) y *ᵥ
                (round0State qDisc x).ofLp)).re
          else 0) =
        ∑ sr : TestSubset N × UntestedIdx N, ∑ p : Fin N → Bool,
          if selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = y then
            (star (round0State qDisc x).ofLp ⬝ᵥ
              (G sr (fun k => x (testedIndex sr.1 k)) (p (untestedIndex sr.1 sr.2)) y *ᵥ
                (round0State qDisc x).ofLp)).re
          else 0 := fun _ => Finset.sum_comm
    rw [Finset.sum_comm]
    simp_rw [hswap2]
    rw [Finset.sum_comm]
  -- Combine `y = false` and `y = true` in `rotAliceSuccessProb`.
  rw [rotAliceSuccessProb_eq, Fintype.sum_bool, hprob_g true, hprob_g false, ← mul_add]
  have hcomb :
      (∑ qDisc : QReg N, ∑ sr : TestSubset N × UntestedIdx N,
        ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          if selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = true then
            (star (round0State qDisc x).ofLp ⬝ᵥ
              (G sr (fun k => x (testedIndex sr.1 k)) (p (untestedIndex sr.1 sr.2)) true *ᵥ
                (round0State qDisc x).ofLp)).re
          else 0) +
      (∑ qDisc : QReg N, ∑ sr : TestSubset N × UntestedIdx N,
        ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          if selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = false then
            (star (round0State qDisc x).ofLp ⬝ᵥ
              (G sr (fun k => x (testedIndex sr.1 k)) (p (untestedIndex sr.1 sr.2)) false *ᵥ
                (round0State qDisc x).ofLp)).re
          else 0) =
      ∑ qDisc : QReg N, ∑ sr : TestSubset N × UntestedIdx N,
        ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          (star (round0State qDisc x).ofLp ⬝ᵥ
            (G sr (fun k => x (testedIndex sr.1 k)) (p (untestedIndex sr.1 sr.2))
              (selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2))) *ᵥ
              (round0State qDisc x).ofLp)).re := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun qDisc _ => Finset.sum_congr rfl fun sr _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
    cases selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) <;> simp
  rw [hcomb]
  -- Apply `protocolASR_alice_per_qsr` for each fixed `(qDisc, sr)`!
  have hper_qsr : ∀ (qDisc : QReg N) (sr : TestSubset N × UntestedIdx N),
      (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
        (star (round0State qDisc x).ofLp ⬝ᵥ
          (G sr (fun k => x (testedIndex sr.1 k)) (p (untestedIndex sr.1 sr.2))
            (selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2))) *ᵥ
            (round0State qDisc x).ofLp)).re) ≤
      ((2 + Real.sqrt 2) / 4) *
        ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
          (star (round0State qDisc x).ofLp ⬝ᵥ (F sr *ᵥ (round0State qDisc x).ofLp)).re :=
    fun qDisc sr =>
      protocolASR_alice_per_qsr (φ0 qDisc) sr (G sr) (F sr) (hG_psd sr) (hG_sum sr)
  -- Sum `hper_qsr` over `(qDisc, sr)` and simplify `∑ sr, F sr = 1`!
  have htotal : (∑ qDisc : QReg N, ∑ sr : TestSubset N × UntestedIdx N,
        ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          (star (round0State qDisc x).ofLp ⬝ᵥ
            (G sr (fun k => x (testedIndex sr.1 k)) (p (untestedIndex sr.1 sr.2))
              (selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2))) *ᵥ
              (round0State qDisc x).ofLp)).re) ≤
      ((2 + Real.sqrt 2) / 4) * ((8 : ℝ) ^ N) := by
    calc _ ≤ ∑ qDisc : QReg N, ∑ sr : TestSubset N × UntestedIdx N,
            ((2 + Real.sqrt 2) / 4) *
              ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
                (star (round0State qDisc x).ofLp ⬝ᵥ (F sr *ᵥ (round0State qDisc x).ofLp)).re :=
          Finset.sum_le_sum fun qDisc _ => Finset.sum_le_sum fun sr _ => hper_qsr qDisc sr
      _ = ((2 + Real.sqrt 2) / 4) *
            ∑ qDisc : QReg N, ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
              ∑ sr : TestSubset N × UntestedIdx N,
                (star (round0State qDisc x).ofLp ⬝ᵥ (F sr *ᵥ (round0State qDisc x).ofLp)).re := by
          simp_rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun qDisc _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ((2 + Real.sqrt 2) / 4) * ((8 : ℝ) ^ N) := by
          congr 1
          have hsr_one : ∀ (qDisc : QReg N) (x : Fin N → Bool × Bool),
              (∑ sr : TestSubset N × UntestedIdx N,
                (star (round0State qDisc x).ofLp ⬝ᵥ
                  (F sr *ᵥ (round0State qDisc x).ofLp)).re) = ‖φ0 qDisc‖ ^ 2 := by
            intro qDisc x
            rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, hF_sum, Matrix.one_mulVec,
              ← hnorm_round0 qDisc x, EuclideanSpace.norm_sq_eq]
            simp only [dotProduct, Complex.re_sum]
            refine Finset.sum_congr rfl fun am _ => ?_
            rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
              Complex.ofReal_re]
          simp_rw [hsr_one]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_φ0,
            mul_one]
          push_cast; rw [← mul_pow]; norm_num
  have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := by positivity
  calc ((8 : ℝ) ^ N)⁻¹ * _ ≤ ((8 : ℝ) ^ N)⁻¹ * (((2 + Real.sqrt 2) / 4) * (8 : ℝ) ^ N) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = (2 + Real.sqrt 2) / 4 := by field_simp

end Papers.arxiv_2507_04015
