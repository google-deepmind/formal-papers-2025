module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pau Colomer, Christian Deppe, Holger Boche,
   Andreas Winter, "Quantum Hypothesis Testing Lemma for Deterministic Identification over
   Quantum Channels", arXiv:2504.20991 (v2), https://arxiv.org/abs/2504.20991v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2504_20991.QuantumHTL

/-!
# Trace-to-Frobenius Bounds, Powers-Stormer Inequality, and Hamming Packing Combinatorics

This module formalizes the trace-norm and square-root Frobenius distance bounds (Section IV,
Equations (9)–(10), `\label{eq:Trdist->Eucl}` and `\label{eq:Main_achiev_exponent}`), the
Gilbert–Varshamov / maximal Hamming-separated code cardinality bound (Section IV, Equation
(11)), and the converse covering-number bounds required for the capacity theorems
of *Quantum Hypothesis Testing Lemma for Deterministic Identification over Quantum Channels*
(`arXiv:2504.20991v2`), all proved under standard Lean axioms:

1. **Powers–Størmer inequality and quantum affinity**:
   $\|A - B\|_2^2 \le \|A^2 - B^2\|_1$ (`frobenius_norm_sub_sq_le_traceNorm_sq_sub`),
   $\|\sqrt{\rho} - \sqrt{\sigma}\|_2^2 = 2 (1 - \mathrm{Tr}(\sqrt{\rho}\sqrt{\sigma}))$
   (`frobenius_norm_sqrt_sub_sqrt_sq`), and
   $1 - \frac{1}{2} \|\rho - \sigma\|_1 \le \mathrm{re}\,\mathrm{Tr}(\sqrt{\rho}\sqrt{\sigma})$
   (`one_sub_half_traceNorm_le_re_trace_sqrt_mul_sqrt`).
2. **Section IV, Equations (9)–(10)**:
   `IsCQChannel.re_trace_sqrt_cqChannelExtend_mul`,
   `IsCQChannel.one_sub_half_traceNorm_cqChannelExtend_le_exp`,
   `IsCQChannel.neg_log_one_sub_half_traceNorm_cqChannelExtend_ge`,
   `IsCQChannel.one_sub_half_traceNorm_of_hammingDist_le_exp`, and
   `IsCQChannel.neg_log_one_sub_half_traceNorm_of_hammingDist_ge`.
3. **Section IV, Equation (11)**:
   `card_hammingBall_le_le` and `exists_hammingSeparated_code_card_ge`.
4. **Converse Cauchy–Schwarz bound and covering-number converse**:
   `half_traceNorm_sub_sq_le_one_sub_re_trace_sqrt_sq`,
   `DICode.sq_one_sub_add_le_sum_frobenius_norm_sqrt_sq`,
   `DICode.exists_coord_frobenius_dist_ge`, and `DICode.card_le_coveringNumber_pow`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_20991

open Filter Matrix Set Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Kronecker MatrixOrder NNReal
open scoped Matrix.Norms.Frobenius

/-! ### 1. Powers–Størmer Inequality and Single-Letter Square-Root Affinity -/

/-- For any Hermitian matrix $X$ and any quantum effect $0 \le P \le \mathbf{1}$,
$$\mathrm{re}\,\mathrm{Tr}(X (2 P - \mathbf{1})) \le \|X\|_1.$$ -/
theorem re_trace_mul_two_smul_sub_one_le_traceNorm {m : Type*} [Fintype m] [DecidableEq m]
    {X P : Matrix m m ℂ} (hX : X.IsHermitian) (hP : P.PosSemidef ∧ (1 - P).PosSemidef) :
    RCLike.re (X * ((2 : ℝ) • P - 1)).trace ≤ Matrix.traceNorm X := by
  set S := helstromProjector X
  set ind := (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)
  have hnorm_X : Matrix.traceNorm X =
      RCLike.re (X * S).trace + RCLike.re (-(X * (1 - S))).trace := by
    rw [traceNorm_eq_re_trace_abs, abs_eq_mul_helstromProjector_sub hX,
      Matrix.trace_sub, map_sub, Matrix.trace_neg, map_neg]
    ring
  have hXS_psd : (X * S).PosSemidef := by
    dsimp [S]
    rw [helstromProjector_def, hX.mul_cfc]
    refine Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ ?_
    by_cases ht : (0 : ℝ) ≤ t <;> simp [Set.mem_Ici, ht]
  have hX1S_psd : (-(X * (1 - S))).PosSemidef := by
    have hrew : -(X * (1 - S)) = cfc (fun t : ℝ ↦ t * ind t - t) X := by
      dsimp [S]
      rw [mul_sub, mul_one, helstromProjector_def, hX.mul_cfc, neg_sub]
      conv_lhs => enter [2]; rw [← cfc_id' ℝ X hX.isSelfAdjoint]
      rw [← cfc_sub (fun t : ℝ ↦ t * ind t) (fun t : ℝ ↦ t) X
        (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _)]
    rw [hrew]
    refine Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ ?_
    by_cases ht : (0 : ℝ) ≤ t
    · simp [ind, Set.mem_Ici, ht]
    · simp [ind, Set.mem_Ici, ht]; linarith
  have hP_le : RCLike.re (X * S * P).trace ≤ RCLike.re (X * S * 1).trace :=
    re_trace_mul_le_of_posSemidef_left hXS_psd (by simpa using hP.2)
  have hP_nn := re_trace_mul_nonneg_of_posSemidef hXS_psd hP.2
  have hQ_le : RCLike.re (-(X * (1 - S)) * (1 - P)).trace ≤
      RCLike.re (-(X * (1 - S)) * 1).trace :=
    re_trace_mul_le_of_posSemidef_left hX1S_psd (by simpa [sub_sub_cancel] using hP.1)
  have hQ_nn := re_trace_mul_nonneg_of_posSemidef hX1S_psd hP.1
  have hX_split : X = X * S - (-(X * (1 - S))) := by
    rw [sub_neg_eq_add, ← mul_add, add_sub_cancel, mul_one]
  have h2P1 : (2 : ℝ) • P - 1 = P - (1 - P) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    push_cast; ring
  have htr_expand :
      RCLike.re (X * ((2 : ℝ) • P - 1)).trace =
        RCLike.re (X * S * P).trace - RCLike.re (X * S * (1 - P)).trace +
          RCLike.re (-(X * (1 - S)) * (1 - P)).trace -
          RCLike.re (-(X * (1 - S)) * P).trace := by
    conv_lhs => rw [hX_split, h2P1]
    simp only [sub_mul, mul_sub, Matrix.trace_sub, map_sub]; ring
  rw [mul_one] at hP_le hQ_le
  linarith

/-- **Powers–Størmer inequality**: for any two positive semidefinite matrices $A, B \ge 0$,
$$\|A - B\|_2^2 \le \|A^2 - B^2\|_1.$$ -/
theorem frobenius_norm_sub_sq_le_traceNorm_sq_sub {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖A - B‖ ^ 2 ≤ Matrix.traceNorm (A * A - B * B) := by
  set D := A - B
  have hD : D.IsHermitian := hA.isHermitian.sub hB.isHermitian
  set P := helstromProjector D
  have hP_eff : P.PosSemidef ∧ (1 - P).PosSemidef := isEffect_helstromProjector hD
  set V := (2 : ℝ) • P - 1
  have hDV : D * V = CFC.abs D := by
    have h2P1 : V = P - (1 - P) := by
      ext i j
      simp only [V, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
      push_cast; ring
    rw [h2P1, mul_sub, ← abs_eq_mul_helstromProjector_sub hD]
  have hVD : V * D = CFC.abs D := by
    have hcomm : Commute D V := by
      dsimp [V, P]; rw [helstromProjector_def]
      have hcomm_cfc : Commute D (cfc ((Set.Ici (0 : ℝ)).indicator 1) D) := by
        rw [Commute, SemiconjBy, hD.mul_cfc, hD.cfc_mul]
        exact cfc_congr fun t _ ↦ mul_comm t _
      exact (hcomm_cfc.smul_right (2 : ℝ)).sub_right (Commute.one_right D)
    rw [← hcomm.eq, hDV]
  have hA2_B2 : ((A * A - B * B) * V).trace = ((A + B) * CFC.abs D).trace := by
    have h1 : A * A - B * B =
        (1 / 2 : ℝ) • ((A + B) * D) + (1 / 2 : ℝ) • (D * (A + B)) := by
      dsimp [D]
      simp only [add_mul, mul_add, sub_mul, mul_sub]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
      push_cast; ring
    rw [h1, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.mul_assoc (A + B) D V, hDV,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_comm (D * (A + B)) V, ← Matrix.mul_assoc V D (A + B), hVD,
      Matrix.trace_mul_comm (CFC.abs D) (A + B),
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    push_cast; ring
  have habs_split : CFC.abs D = D⁺ + D⁻ := by
    rw [isHermitian_abs_eq_cfc_abs hD, CFC.posPart_def, CFC.negPart_def, cfcₙ_eq_cfc, cfcₙ_eq_cfc,
      ← cfc_add (f := (·⁺ : ℝ → ℝ)) (g := (·⁻ : ℝ → ℝ)) (a := D)
        (hf := D.finite_real_spectrum.continuousOn _) (hg := D.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun t _ ↦ ?_
    change |t| = max t 0 + max (-t) 0
    rcases le_total 0 t with ht | ht
    · simp [abs_of_nonneg ht, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
    · simp [abs_of_nonpos ht, max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]
  have hD_posPart_psd : (D⁺).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg D)
  have hD_negPart_psd : (D⁻).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg D)
  have hD_sq_trace :
      ‖D‖ ^ 2 = RCLike.re (D * D⁺).trace + RCLike.re ((-D) * D⁻).trace := by
    rw [← _root_.inner_self_eq_norm_sq (𝕜 := ℂ),
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hD.eq]
    have hD2 : D * D = D * D⁺ + (-D) * D⁻ := by
      conv_lhs => enter [2]; rw [← CFC.posPart_sub_negPart D hD.isSelfAdjoint]
      rw [mul_sub, sub_eq_add_neg, ← neg_mul]
    rw [hD2, Matrix.trace_add, map_add]
  have hle_pos : RCLike.re (D * D⁺).trace ≤ RCLike.re ((A + B) * D⁺).trace := by
    have hdiff : (A + B) - D = (2 : ℝ) • B := by
      dsimp [D]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
      push_cast; ring
    exact re_trace_mul_le_of_posSemidef_right
      (by rw [hdiff]; exact hB.smul zero_le_two) hD_posPart_psd
  have hle_neg : RCLike.re ((-D) * D⁻).trace ≤ RCLike.re ((A + B) * D⁻).trace := by
    have hdiff : (A + B) - (-D) = (2 : ℝ) • A := by
      dsimp [D]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
      push_cast; ring
    exact re_trace_mul_le_of_posSemidef_right
      (by rw [hdiff]; exact hA.smul zero_le_two) hD_negPart_psd
  have hA2_B2_herm : (A * A - B * B).IsHermitian := by
    have hA2 : (A * A).IsHermitian := by rw [IsHermitian, conjTranspose_mul, hA.isHermitian.eq]
    have hB2 : (B * B).IsHermitian := by rw [IsHermitian, conjTranspose_mul, hB.isHermitian.eq]
    exact hA2.sub hB2
  have hvar := re_trace_mul_two_smul_sub_one_le_traceNorm hA2_B2_herm hP_eff
  have htr_AB_abs :
      RCLike.re ((A + B) * CFC.abs D).trace =
        RCLike.re ((A + B) * D⁺).trace + RCLike.re ((A + B) * D⁻).trace := by
    rw [habs_split, mul_add, Matrix.trace_add, map_add]
  rw [hA2_B2, htr_AB_abs] at hvar
  linarith

/-- For any two density matrices $\rho, \sigma$, the squared Frobenius distance between their
square roots satisfies
$$\|\sqrt{\rho} - \sqrt{\sigma}\|_2^2 =
  2 \left(1 - \mathrm{re}\,\mathrm{Tr}(\sqrt{\rho}\sqrt{\sigma})\right).$$ -/
theorem frobenius_norm_sqrt_sub_sqrt_sq {B : Type*} [Fintype B] [DecidableEq B]
    {ρ σ : Matrix B B ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    ‖CFC.sqrt ρ - CFC.sqrt σ‖ ^ 2 =
      2 * (1 - RCLike.re (CFC.sqrt ρ * CFC.sqrt σ).trace) := by
  have hsqrt_ρ : (CFC.sqrt ρ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  rw [norm_sub_sq (𝕜 := ℂ), frobenius_norm_sqrt_of_isDensityMatrix hρ,
    frobenius_norm_sqrt_of_isDensityMatrix hσ,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hsqrt_ρ.isHermitian.eq]
  ring

attribute [local instance] Classical.propDecidable in
/-- For any two density matrices $\rho, \sigma$, the quantum affinity
$\mathrm{re}\,\mathrm{Tr}(\sqrt{\rho}\sqrt{\sigma})$ lies in $[0, 1]$. -/
theorem re_trace_sqrt_mul_sqrt_mem_Icc {B : Type*} [Fintype B]
    {ρ σ : Matrix B B ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    RCLike.re (CFC.sqrt ρ * CFC.sqrt σ).trace ∈ Set.Icc (0 : ℝ) 1 := by
  have hsqrt_ρ : (CFC.sqrt ρ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hsqrt_σ : (CFC.sqrt σ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  refine ⟨re_trace_mul_nonneg_of_posSemidef hsqrt_ρ hsqrt_σ, ?_⟩
  have hsq := frobenius_norm_sqrt_sub_sqrt_sq hρ hσ
  nlinarith [sq_nonneg ‖CFC.sqrt ρ - CFC.sqrt σ‖]

attribute [local instance] Classical.propDecidable in
/-- **Powers–Størmer affinity bound for density matrices**: for any two density matrices
$\rho, \sigma$,
$$1 - \frac{1}{2} \|\rho - \sigma\|_1 \le \mathrm{re}\,\mathrm{Tr}(\sqrt{\rho}\sqrt{\sigma}).$$ -/
theorem one_sub_half_traceNorm_le_re_trace_sqrt_mul_sqrt {B : Type*} [Fintype B]
    {ρ σ : Matrix B B ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    1 - (1 / 2 : ℝ) * Matrix.traceNorm (ρ - σ) ≤ RCLike.re (CFC.sqrt ρ * CFC.sqrt σ).trace := by
  have hsqrt_ρ : (CFC.sqrt ρ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hsqrt_σ : (CFC.sqrt σ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hps := frobenius_norm_sub_sq_le_traceNorm_sq_sub hsqrt_ρ hsqrt_σ
  rw [CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg,
    CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg,
    frobenius_norm_sqrt_sub_sqrt_sq hρ hσ] at hps
  linarith

/-! ### 2. Section IV, Equations (9) and (10): Product Trace-Distance to Euclidean Bound -/

/-- Multiplicativity of quantum affinity across $n$-fold product output states of a cq-channel:
$$\mathrm{re}\,\mathrm{Tr}\!\left(\sqrt{W_{x^n}}\sqrt{W_{{x'}^n}}\right) =
  \prod_{i=1}^n \left(1 - \frac{1}{2} \|\sqrt{W_{x_i}} - \sqrt{W_{x_i'}}\|_2^2\right).$$ -/
theorem IsCQChannel.re_trace_sqrt_cqChannelExtend_mul {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ) (x x' : Fin n → X) :
    RCLike.re (CFC.sqrt (cqChannelExtend W n x) * CFC.sqrt (cqChannelExtend W n x')).trace =
      ∏ i : Fin n, (1 - (1 / 2 : ℝ) * ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2) := by
  rw [hW.sqrt_cqChannelExtend n x, hW.sqrt_cqChannelExtend n x',
    Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  have hreal_prod :
      (∏ i : Fin n, (CFC.sqrt (W (x i)) * CFC.sqrt (W (x' i))).trace) =
        ((∏ i : Fin n,
          RCLike.re (CFC.sqrt (W (x i)) * CFC.sqrt (W (x' i))).trace : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsqrt_x : (CFC.sqrt (W (x i))).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hsqrt_x' : (CFC.sqrt (W (x' i))).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hconj :
        star (CFC.sqrt (W (x i)) * CFC.sqrt (W (x' i))).trace =
          (CFC.sqrt (W (x i)) * CFC.sqrt (W (x' i))).trace := by
      rw [← Matrix.trace_conjTranspose, conjTranspose_mul,
        hsqrt_x.isHermitian.eq, hsqrt_x'.isHermitian.eq, Matrix.trace_mul_comm]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  rw [hreal_prod]
  change (∏ i : Fin n, RCLike.re (CFC.sqrt (W (x i)) * CFC.sqrt (W (x' i))).trace) = _
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsq := frobenius_norm_sqrt_sub_sqrt_sq (hW.apply (x i)) (hW.apply (x' i))
  linarith

/-- **Section IV, Equation (9), exponential form**: for $n$ uses of a
cq-channel $W$ and any $x^n, {x'}^n \in X^n$,
$$1 - \frac{1}{2} \|W_{x^n} - W_{{x'}^n}\|_1 \le
  \exp\!\left(-\frac{1}{4} \sum_{i=1}^n \|\sqrt{W_{x_i}} - \sqrt{W_{x_i'}}\|_2^2\right).$$ -/
theorem IsCQChannel.one_sub_half_traceNorm_cqChannelExtend_le_exp {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ)
    (x x' : Fin n → X) :
    1 - (1 / 2 : ℝ) * Matrix.traceNorm (cqChannelExtend W n x - cqChannelExtend W n x') ≤
      Real.exp (-(1 / 4 : ℝ) * ∑ i : Fin n, ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2) := by
  have h1 := one_sub_half_traceNorm_le_re_trace_sqrt_mul_sqrt
    (hW.isDensityMatrix_cqChannelExtend n x) (hW.isDensityMatrix_cqChannelExtend n x')
  rw [hW.re_trace_sqrt_cqChannelExtend_mul n x x'] at h1
  have h2 :
      (∏ i : Fin n, (1 - (1 / 2 : ℝ) * ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2)) ≤
        ∏ i : Fin n,
          Real.exp (-(1 / 4 : ℝ) * ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · have hsq := frobenius_norm_sqrt_sub_sqrt_sq (hW.apply (x i)) (hW.apply (x' i))
      have haff := (re_trace_sqrt_mul_sqrt_mem_Icc (hW.apply (x i)) (hW.apply (x' i))).1
      linarith
    · have hle := Real.add_one_le_exp
        (-(1 / 4 : ℝ) * ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2)
      have hnn : 0 ≤ ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2 := sq_nonneg _
      linarith
  rw [← Real.exp_sum, ← Finset.mul_sum] at h2
  exact h1.trans h2

/-- **Section IV, Equation (9), logarithmic form**: whenever
$1 - \frac{1}{2} \|W_{x^n} - W_{{x'}^n}\|_1 > 0$,
$$-\ln\!\left(1 - \frac{1}{2} \|W_{x^n} - W_{{x'}^n}\|_1\right) \ge
  \frac{1}{4} \sum_{i=1}^n \|\sqrt{W_{x_i}} - \sqrt{W_{x_i'}}\|_2^2.$$ -/
theorem IsCQChannel.neg_log_one_sub_half_traceNorm_cqChannelExtend_ge {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) (n : ℕ)
    (x x' : Fin n → X)
    (hpos : 0 < 1 - (1 / 2 : ℝ) *
      Matrix.traceNorm (cqChannelExtend W n x - cqChannelExtend W n x')) :
    (1 / 4 : ℝ) * ∑ i : Fin n, ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2 ≤
      -Real.log (1 - (1 / 2 : ℝ) *
        Matrix.traceNorm (cqChannelExtend W n x - cqChannelExtend W n x')) := by
  have hlog := Real.log_le_log hpos (hW.one_sub_half_traceNorm_cqChannelExtend_le_exp n x x')
  rw [Real.log_exp] at hlog
  linarith

/-- **Section IV, Equation (10), exponential form**: if $x, x'$
take values in an $n^{-\alpha}$-separated alphabet (so $\|\sqrt{W_{x_i}} - \sqrt{W_{x_i'}}\|_2 \ge
n^{-\alpha}$ whenever $x_i \ne x_i'$) and have Hamming distance $d_{\mathrm{H}}(x, x') \ge t n$,
then
$$1 - \frac{1}{2} \|W_{x^n} - W_{{x'}^n}\|_1 \le
  \exp\!\left(-\frac{t}{4} n^{1 - 2\alpha}\right).$$ -/
theorem IsCQChannel.one_sub_half_traceNorm_of_hammingDist_le_exp {X B : Type*} [Fintype B]
    [DecidableEq B] [DecidableEq X] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {n : ℕ}
    (hn : 0 < n) {α t : ℝ} (x x' : Fin n → X)
    (hsep : ∀ i : Fin n, x i ≠ x' i →
      (n : ℝ) ^ (-α) ≤ ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖)
    (hham : t * (n : ℝ) ≤ (hammingDist x x' : ℝ)) :
    1 - (1 / 2 : ℝ) * Matrix.traceNorm (cqChannelExtend W n x - cqChannelExtend W n x') ≤
      Real.exp (-(t / 4) * (n : ℝ) ^ (1 - 2 * α)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpow_pos : 0 < (n : ℝ) ^ (-α) := Real.rpow_pos_of_pos hn_pos _
  have hsum_ge :
      (hammingDist x x' : ℝ) * ((n : ℝ) ^ (-α)) ^ 2 ≤
        ∑ i : Fin n, ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2 := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hne : x i = x' i
    · simp [hne]
    · simp only [Ne, hne, not_false_eq_true, ↓reduceIte, Nat.cast_one, one_mul]
      exact pow_le_pow_left₀ hrpow_pos.le (hsep i hne) 2
  have hpow_ident :
      (t * (n : ℝ)) * ((n : ℝ) ^ (-α)) ^ 2 = t * (n : ℝ) ^ (1 - 2 * α) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-α)) 2, ← Real.rpow_mul hn_pos.le]
    calc (t * (n : ℝ)) * (n : ℝ) ^ (-α * (2 : ℕ))
        = t * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 * α)) := by
          rw [Real.rpow_one]; push_cast; ring_nf
      _ = t * (n : ℝ) ^ (1 - 2 * α) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hsum_bound :
      t * (n : ℝ) ^ (1 - 2 * α) ≤
        ∑ i : Fin n, ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2 := by
    calc t * (n : ℝ) ^ (1 - 2 * α)
        = (t * (n : ℝ)) * ((n : ℝ) ^ (-α)) ^ 2 := hpow_ident.symm
      _ ≤ (hammingDist x x' : ℝ) * ((n : ℝ) ^ (-α)) ^ 2 :=
          mul_le_mul_of_nonneg_right hham (sq_nonneg _)
      _ ≤ ∑ i : Fin n, ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖ ^ 2 := hsum_ge
  refine (hW.one_sub_half_traceNorm_cqChannelExtend_le_exp n x x').trans ?_
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Section IV, Equation (10), logarithmic form**: under the
hypotheses of `one_sub_half_traceNorm_of_hammingDist_le_exp`, when
$1 - \frac{1}{2} \|W_{x^n} - W_{{x'}^n}\|_1 > 0$,
$$-\ln\!\left(1 - \frac{1}{2} \|W_{x^n} - W_{{x'}^n}\|_1\right) \ge
  \frac{t}{4} n^{1 - 2\alpha}.$$ -/
theorem IsCQChannel.neg_log_one_sub_half_traceNorm_of_hammingDist_ge {X B : Type*} [Fintype B]
    [DecidableEq B] [DecidableEq X] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {n : ℕ}
    (hn : 0 < n) {α t : ℝ} (x x' : Fin n → X)
    (hsep : ∀ i : Fin n, x i ≠ x' i →
      (n : ℝ) ^ (-α) ≤ ‖CFC.sqrt (W (x i)) - CFC.sqrt (W (x' i))‖)
    (hham : t * (n : ℝ) ≤ (hammingDist x x' : ℝ))
    (hpos : 0 < 1 - (1 / 2 : ℝ) *
      Matrix.traceNorm (cqChannelExtend W n x - cqChannelExtend W n x')) :
    (t / 4) * (n : ℝ) ^ (1 - 2 * α) ≤
      -Real.log (1 - (1 / 2 : ℝ) *
        Matrix.traceNorm (cqChannelExtend W n x - cqChannelExtend W n x')) := by
  have hlog := Real.log_le_log hpos
    (hW.one_sub_half_traceNorm_of_hammingDist_le_exp hn x x' hsep hham)
  rw [Real.log_exp] at hlog
  linarith

/-! ### 3. Section IV, Equation (11): Gilbert–Varshamov / Maximal Hamming Packing Bound -/

/-- Upper bound on the cardinality of a Hamming ball of radius $\le d$ in `Fin n → A`:
$$|\{y \in A^n : d_{\mathrm{H}}(x, y) \le d\}| \le 2^n |A|^d.$$ -/
theorem card_hammingBall_le_le {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (n d : ℕ) (x : Fin n → A) :
    (Finset.univ.filter (fun y : Fin n → A ↦ hammingDist x y ≤ d)).card ≤
      2 ^ n * (Fintype.card A) ^ d := by
  classical
  have hApos : 0 < Fintype.card A := Fintype.card_pos
  let mapToSub : (Fin n → A) → Finset (Fin n) :=
    fun y ↦ Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i)
  have hsub :
      Finset.univ.filter (fun y : Fin n → A ↦ hammingDist x y ≤ d) ⊆
        (Finset.univ : Finset (Finset (Fin n))).biUnion (fun I ↦
          Finset.univ.filter (fun y : Fin n → A ↦ mapToSub y = I ∧ I.card ≤ d)) := by
    intro y hy
    have hle : hammingDist x y ≤ d := (Finset.mem_filter.mp hy).2
    refine Finset.mem_biUnion.mpr ⟨mapToSub y, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hle⟩
  have hfiber_le (I : Finset (Fin n)) :
      (Finset.univ.filter (fun y : Fin n → A ↦ mapToSub y = I ∧ I.card ≤ d)).card ≤
        (Fintype.card A) ^ d := by
    by_cases hId : I.card ≤ d
    · have hinj :
          Set.InjOn (fun (y : Fin n → A) (i : {i : Fin n // i ∈ I}) ↦ y i.1)
            (Finset.univ.filter (fun y : Fin n → A ↦ mapToSub y = I ∧ I.card ≤ d) :
              Set (Fin n → A)) := by
        intro y₁ hy₁ y₂ hy₂ hEq
        have hI₁ : mapToSub y₁ = I := (Finset.mem_filter.mp hy₁).2.1
        have hI₂ : mapToSub y₂ = I := (Finset.mem_filter.mp hy₂).2.1
        funext i
        by_cases hi : i ∈ I
        · exact congrFun hEq ⟨i, hi⟩
        · have hi₁ : x i = y₁ i := by
            by_contra hne
            exact hi (hI₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          have hi₂ : x i = y₂ i := by
            by_contra hne
            exact hi (hI₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          exact hi₁.symm.trans hi₂
      have hcard_le :
          (Finset.univ.filter (fun y : Fin n → A ↦ mapToSub y = I ∧ I.card ≤ d)).card ≤
            Fintype.card ({i : Fin n // i ∈ I} → A) :=
        Finset.card_le_card_of_injOn
          (fun (y : Fin n → A) (i : {i : Fin n // i ∈ I}) ↦ y i.1)
          (fun _ _ ↦ Finset.mem_univ _) hinj
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hcard_le
      exact hcard_le.trans (Nat.pow_le_pow_right hApos hId)
    · have hemp :
          Finset.univ.filter (fun y : Fin n → A ↦ mapToSub y = I ∧ I.card ≤ d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _; exact fun h ↦ hId h.2
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  calc (Finset.univ.filter (fun y : Fin n → A ↦ hammingDist x y ≤ d)).card
      ≤ ((Finset.univ : Finset (Finset (Fin n))).biUnion (fun I ↦
          Finset.univ.filter (fun y : Fin n → A ↦ mapToSub y = I ∧ I.card ≤ d))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ I : Finset (Fin n),
          (Finset.univ.filter (fun y : Fin n → A ↦ mapToSub y = I ∧ I.card ≤ d)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _I : Finset (Fin n), (Fintype.card A) ^ d :=
        Finset.sum_le_sum fun I _ ↦ hfiber_le I
    _ = 2 ^ n * (Fintype.card A) ^ d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          smul_eq_mul]

/-- **Section IV, Equation (11)** (`\label{eq:size_Ct}`, Gilbert–Varshamov / maximal Hamming
packing bound): for any finite nonempty alphabet $A$, blocklength $n \in \mathbb{N}$, and relative
distance $t \ge 0$, there exists a code $\mathcal{C}_t \subseteq A^n$ such that:
1. every pair of distinct codewords $x \ne y \in \mathcal{C}_t$ has
   $\lfloor t n \rfloor_+ + 1 \le d_{\mathrm{H}}(x, y)$ (so $t n \le d_{\mathrm{H}}(x, y)$),
2. $|\mathcal{C}_t| \ge 2^{-n} |A|^{n(1 - t)}$. -/
theorem exists_hammingSeparated_code_card_ge {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    ∃ C : Finset (Fin n → A),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → t * (n : ℝ) ≤ (hammingDist x y : ℝ)) ∧
      (2 : ℝ) ^ (-(n : ℝ)) * (Fintype.card A : ℝ) ^ ((n : ℝ) * (1 - t)) ≤ (C.card : ℝ) := by
  classical
  set d : ℕ := ⌊t * (n : ℝ)⌋₊
  let isCode (C : Finset (Fin n → A)) : Prop :=
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d < hammingDist x y
  let validCodes : Finset (Finset (Fin n → A)) :=
    Finset.univ.filter isCode
  have hemp_mem : (∅ : Finset (Fin n → A)) ∈ validCodes := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun x hx ↦ (Finset.notMem_empty x hx).elim⟩
  obtain ⟨C, hC_mem, hC_max⟩ := Finset.exists_max_image validCodes Finset.card ⟨∅, hemp_mem⟩
  have hC_code : isCode C := (Finset.mem_filter.mp hC_mem).2
  have hcover :
      (Finset.univ : Finset (Fin n → A)) ⊆
        C.biUnion (fun x ↦ Finset.univ.filter (fun y : Fin n → A ↦ hammingDist x y ≤ d)) := by
    intro y _
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and, not_le] at hnot
    have hy_not_in_C : y ∉ C := by
      intro hyC
      have := hnot y hyC
      rw [hammingDist_self] at this
      exact (Nat.not_lt_zero d) this
    have hins_code : isCode (insert y C) := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huC <;>
        rcases Finset.mem_insert.mp hv with rfl | hvC
      · exact (huv rfl).elim
      · rw [hammingDist_comm]; exact hnot v hvC
      · exact hnot u huC
      · exact hC_code u huC v hvC huv
    have hins_mem : insert y C ∈ validCodes :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_code⟩
    have hle := hC_max (insert y C) hins_mem
    rw [Finset.card_insert_of_notMem hy_not_in_C] at hle
    omega
  have hcard_univ :
      (Fintype.card A) ^ n ≤ C.card * (2 ^ n * (Fintype.card A) ^ d) := by
    have h1 : Fintype.card (Fin n → A) = (Fintype.card A) ^ n := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (Fintype.card A) ^ n
        = (Finset.univ : Finset (Fin n → A)).card := by rw [Finset.card_univ, h1]
      _ ≤ (C.biUnion (fun x ↦
            Finset.univ.filter (fun y : Fin n → A ↦ hammingDist x y ≤ d))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ x ∈ C, (Finset.univ.filter (fun y : Fin n → A ↦ hammingDist x y ≤ d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ C, (2 ^ n * (Fintype.card A) ^ d) :=
          Finset.sum_le_sum fun x _ ↦ card_hammingBall_le_le n d x
      _ = C.card * (2 ^ n * (Fintype.card A) ^ d) := by
          rw [Finset.sum_const, smul_eq_mul]
  refine ⟨C, fun x hx y hy hxy ↦ ?_, ?_⟩
  · have hlt : d < hammingDist x y := hC_code x hx y hy hxy
    have hle : d + 1 ≤ hammingDist x y := hlt
    have hreal : (d : ℝ) + 1 ≤ (hammingDist x y : ℝ) := by exact_mod_cast hle
    linarith [Nat.lt_floor_add_one (t * (n : ℝ))]
  · have hA_pos : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast (Fintype.card_pos (α := A))
    have hA_rpow_pos : 0 < (Fintype.card A : ℝ) := lt_of_lt_of_le zero_lt_one hA_pos
    have hd_le : (d : ℝ) ≤ t * (n : ℝ) := Nat.floor_le (mul_nonneg ht0 (Nat.cast_nonneg n))
    have hcast : ((Fintype.card A : ℝ) ^ n) ≤
        (C.card : ℝ) * ((2 : ℝ) ^ n * (Fintype.card A : ℝ) ^ d) := by exact_mod_cast hcard_univ
    have hdiv :
        (2 : ℝ) ^ (-(n : ℝ)) * (Fintype.card A : ℝ) ^ ((n : ℝ) - (d : ℝ)) ≤ (C.card : ℝ) := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast,
        Real.rpow_sub hA_rpow_pos, Real.rpow_natCast, Real.rpow_natCast]
      have hdenom_pos : 0 < (2 : ℝ) ^ n * (Fintype.card A : ℝ) ^ d := by positivity
      rw [inv_mul_eq_div, div_div, mul_comm ((Fintype.card A : ℝ) ^ d), div_le_iff₀ hdenom_pos]
      linarith
    have hexp_le : (Fintype.card A : ℝ) ^ ((n : ℝ) * (1 - t)) ≤
        (Fintype.card A : ℝ) ^ ((n : ℝ) - (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hA_pos (by linarith)
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans hdiv

/-! ### 4. Converse Cauchy–Schwarz Bound and Covering-Number Converse -/

/-- For any two density matrices $\rho, \sigma$, the squared Frobenius norm of the sum of their
square roots satisfies
$$\|\sqrt{\rho} + \sqrt{\sigma}\|_2^2 =
  2 \left(1 + \mathrm{re}\,\mathrm{Tr}(\sqrt{\rho}\sqrt{\sigma})\right).$$ -/
theorem frobenius_norm_sqrt_add_sqrt_sq {B : Type*} [Fintype B] [DecidableEq B]
    {ρ σ : Matrix B B ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    ‖CFC.sqrt ρ + CFC.sqrt σ‖ ^ 2 =
      2 * (1 + RCLike.re (CFC.sqrt ρ * CFC.sqrt σ).trace) := by
  have hsqrt_ρ : (CFC.sqrt ρ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  rw [norm_add_sq (𝕜 := ℂ), frobenius_norm_sqrt_of_isDensityMatrix hρ,
    frobenius_norm_sqrt_of_isDensityMatrix hσ,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hsqrt_ρ.isHermitian.eq]
  ring

private lemma frobenius_norm_mul_self_involution {m : Type*} [Fintype m] [DecidableEq m]
    (M V : Matrix m m ℂ) (hV_herm : V.IsHermitian) (hV_sq : V * V = 1) :
    ‖M * V‖ = ‖M‖ ∧ ‖V * M‖ = ‖M‖ := by
  have h1 : ‖M * V‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [← _root_.inner_self_eq_norm_sq (𝕜 := ℂ), ← _root_.inner_self_eq_norm_sq (𝕜 := ℂ),
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_mul, hV_herm.eq, Matrix.mul_assoc V Mᴴ (M * V),
      Matrix.trace_mul_comm V (Mᴴ * (M * V)),
      ← Matrix.mul_assoc Mᴴ M V, Matrix.mul_assoc (Mᴴ * M) V V, hV_sq, mul_one]
  have h2 : ‖V * M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [← _root_.inner_self_eq_norm_sq (𝕜 := ℂ), ← _root_.inner_self_eq_norm_sq (𝕜 := ℂ),
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_mul, hV_herm.eq, ← Matrix.mul_assoc (Mᴴ * V) V M,
      Matrix.mul_assoc Mᴴ V V, hV_sq, mul_one]
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2⟩

attribute [local instance] Classical.propDecidable in
/-- **Reverse Cauchy–Schwarz trace-to-affinity bound**: for any two density matrices $\rho, \sigma$,
$$\|\rho - \sigma\|_1 \le \|\sqrt{\rho} + \sqrt{\sigma}\|_2 \|\sqrt{\rho} - \sqrt{\sigma}\|_2,$$
and consequently
$$\left(\frac{1}{2} \|\rho - \sigma\|_1\right)^2 \le
  1 - \left(\mathrm{re}\,\mathrm{Tr}(\sqrt{\rho}\sqrt{\sigma})\right)^2.$$ -/
theorem half_traceNorm_sub_sq_le_one_sub_re_trace_sqrt_sq {B : Type*} [Fintype B]
    {ρ σ : Matrix B B ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    ((1 / 2 : ℝ) * Matrix.traceNorm (ρ - σ)) ^ 2 ≤
      1 - (RCLike.re (CFC.sqrt ρ * CFC.sqrt σ).trace) ^ 2 := by
  set X := ρ - σ
  have hX : X.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  set S := helstromProjector X
  have hS_herm : S.IsHermitian := isHermitian_helstromProjector X
  have hS_idem : S * S = S := helstromProjector_mul_self X
  set V := (2 : ℝ) • S - 1
  have hV_herm : V.IsHermitian := by
    dsimp [V]
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial, hS_herm.eq,
      conjTranspose_one]
  have hV_sq : V * V = 1 := by
    dsimp [V]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hS_idem]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    push_cast; ring
  set A := CFC.sqrt ρ + CFC.sqrt σ
  set D := CFC.sqrt ρ - CFC.sqrt σ
  have hsqrt_ρ : (CFC.sqrt ρ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hsqrt_σ : (CFC.sqrt σ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hA_herm : A.IsHermitian := hsqrt_ρ.isHermitian.add hsqrt_σ.isHermitian
  have hXV_abs : X * V = CFC.abs X := by
    have h2S1 : V = S - (1 - S) := by
      ext i j
      simp only [V, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
      push_cast; ring
    rw [h2S1, mul_sub, ← abs_eq_mul_helstromProjector_sub hX]
  have hX_AD : X = (1 / 2 : ℝ) • (A * D) + (1 / 2 : ℝ) • (D * A) := by
    have hρ2 : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
    have hσ2 : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
    have hAD : A * D + D * A = (2 : ℝ) • X := by
      dsimp [A, D, X]
      rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, hρ2, hσ2]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
      push_cast; ring
    rw [← smul_add, hAD, smul_smul]; norm_num
  have htr_XV :
      RCLike.re (X * V).trace =
        (1 / 2 : ℝ) * RCLike.re ⟪A, D * V⟫_ℂ + (1 / 2 : ℝ) * RCLike.re ⟪A, V * D⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hA_herm.eq]
    conv_lhs => rw [hX_AD]
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.mul_assoc A D V,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_comm (D * A) V, ← Matrix.mul_assoc V D A,
      Matrix.trace_mul_comm (V * D) A, map_add, RCLike.smul_re, RCLike.smul_re]
  have hcs1 : RCLike.re ⟪A, D * V⟫_ℂ ≤ ‖A‖ * ‖D‖ := by
    calc RCLike.re ⟪A, D * V⟫_ℂ
        ≤ ‖⟪A, D * V⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖A‖ * ‖D * V‖ := norm_inner_le_norm A (D * V)
      _ = ‖A‖ * ‖D‖ := by rw [(frobenius_norm_mul_self_involution D V hV_herm hV_sq).1]
  have hcs2 : RCLike.re ⟪A, V * D⟫_ℂ ≤ ‖A‖ * ‖D‖ := by
    calc RCLike.re ⟪A, V * D⟫_ℂ
        ≤ ‖⟪A, V * D⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖A‖ * ‖V * D‖ := norm_inner_le_norm A (V * D)
      _ = ‖A‖ * ‖D‖ := by rw [(frobenius_norm_mul_self_involution D V hV_herm hV_sq).2]
  have hnorm_le : Matrix.traceNorm X ≤ ‖A‖ * ‖D‖ := by
    rw [traceNorm_eq_re_trace_abs, ← hXV_abs, htr_XV]; linarith
  have hsq_le : ((1 / 2 : ℝ) * Matrix.traceNorm X) ^ 2 ≤ (1 / 4 : ℝ) * (‖A‖ ^ 2 * ‖D‖ ^ 2) := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * Matrix.traceNorm X :=
      mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg X)
    have hhalf : (1 / 2 : ℝ) * Matrix.traceNorm X ≤ (1 / 2 : ℝ) * (‖A‖ * ‖D‖) := by linarith
    have hpow := pow_le_pow_left₀ hnn hhalf 2
    linarith
  rw [frobenius_norm_sqrt_add_sqrt_sq hρ hσ, frobenius_norm_sqrt_sub_sqrt_sq hρ hσ] at hsq_le
  linarith

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hj0 : 0 ≤ a j := ha0 j (Finset.mem_insert_self j s)
    have hj1 : a j ≤ 1 := ha1 j (Finset.mem_insert_self j s)
    have hs_sum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
    have hmul : (1 - a j) * (1 - ∑ i ∈ s, a i) ≤ (1 - a j) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hj1)
    nlinarith

/-- For any $(n, N, \lambda_1, \lambda_2)$-DI code over a cq-channel $W$ and any $j \ne k$,
$$(1 - \lambda_1 - \lambda_2)^2 \le
  \sum_{i=1}^n \left\|\sqrt{W_{(u_j)_i}} - \sqrt{W_{(u_k)_i}}\right\|_2^2,$$
 provided $\lambda_1 + \lambda_2 \le 1$. -/
theorem DICode.sq_one_sub_add_le_sum_frobenius_norm_sqrt_sq {X B : Type*} [Fintype B]
    [DecidableEq B] {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {n N : ℕ} {lam₁ lam₂ : ℝ}
    (code : DICode W n N lam₁ lam₂) (hlam : lam₁ + lam₂ ≤ 1) {j k : Fin N} (hjk : j ≠ k) :
    (1 - lam₁ - lam₂) ^ 2 ≤
      ∑ i : Fin n, ‖CFC.sqrt (W (code.u j i)) - CFC.sqrt (W (code.u k i))‖ ^ 2 := by
  set ρ := cqChannelExtend W n (code.u j)
  set σ := cqChannelExtend W n (code.u k)
  have hρ : ρ.IsDensityMatrix := hW.isDensityMatrix_cqChannelExtend n (code.u j)
  have hσ : σ.IsDensityMatrix := hW.isDensityMatrix_cqChannelExtend n (code.u k)
  have hI := code.typeI_le j
  have hII := code.typeII_le k j hjk.symm
  have hvar := re_trace_mul_sub_le_half_traceNorm hρ hσ (code.effect j)
  have htr_ge : 1 - lam₁ - lam₂ ≤ (1 / 2 : ℝ) * Matrix.traceNorm (ρ - σ) := by linarith
  have hsq_ge :
      (1 - lam₁ - lam₂) ^ 2 ≤ ((1 / 2 : ℝ) * Matrix.traceNorm (ρ - σ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) htr_ge 2
  have hcs := half_traceNorm_sub_sq_le_one_sub_re_trace_sqrt_sq hρ hσ
  set aff := RCLike.re (CFC.sqrt ρ * CFC.sqrt σ).trace
  have haff_le : aff ≤ 1 - (1 / 2 : ℝ) * (1 - aff ^ 2) := by
    nlinarith [sq_nonneg (1 - aff)]
  have hprod_ge :
      1 - (1 / 2 : ℝ) *
          ∑ i : Fin n, ‖CFC.sqrt (W (code.u j i)) - CFC.sqrt (W (code.u k i))‖ ^ 2 ≤
        aff := by
    change _ ≤ RCLike.re
      (CFC.sqrt (cqChannelExtend W n (code.u j)) * CFC.sqrt (cqChannelExtend W n (code.u k))).trace
    rw [hW.re_trace_sqrt_cqChannelExtend_mul n (code.u j) (code.u k), Finset.mul_sum]
    refine one_sub_sum_le_prod_one_sub Finset.univ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · positivity
    · have hsq := frobenius_norm_sqrt_sub_sqrt_sq
        (hW.apply (code.u j i)) (hW.apply (code.u k i))
      have hnn := (re_trace_sqrt_mul_sqrt_mem_Icc
        (hW.apply (code.u j i)) (hW.apply (code.u k i))).1
      linarith
  linarith

/-- **Coordinate separation for DI codewords**: for any $(n, N, \lambda_1, \lambda_2)$-DI code over
a cq-channel $W$ with $n \ge 1$ and $\lambda_1 + \lambda_2 \le 1$, any two distinct codewords
$u_j \ne u_k$ ($j \ne k$) have at least one coordinate $i \in [n]$ where
$$\frac{1 - \lambda_1 - \lambda_2}{\sqrt{n}} \le
  \left\|\sqrt{W_{(u_j)_i}} - \sqrt{W_{(u_k)_i}}\right\|_2.$$ -/
theorem DICode.exists_coord_frobenius_dist_ge {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {n N : ℕ} (hn : 0 < n) {lam₁ lam₂ : ℝ}
    (code : DICode W n N lam₁ lam₂) (hlam : lam₁ + lam₂ ≤ 1) {j k : Fin N} (hjk : j ≠ k) :
    ∃ i : Fin n,
      (1 - lam₁ - lam₂) / Real.sqrt n ≤
        ‖CFC.sqrt (W (code.u j i)) - CFC.sqrt (W (code.u k i))‖ := by
  by_contra! hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hterm_lt (i : Fin n) :
      ‖CFC.sqrt (W (code.u j i)) - CFC.sqrt (W (code.u k i))‖ ^ 2 <
        (1 - lam₁ - lam₂) ^ 2 / (n : ℝ) := by
    have h1 := hlt i
    have hnn := norm_nonneg (CFC.sqrt (W (code.u j i)) - CFC.sqrt (W (code.u k i)))
    have hRHS_nn : 0 ≤ (1 - lam₁ - lam₂) / Real.sqrt n :=
      div_nonneg (by linarith) hsqrt_pos.le
    have hsq : ‖CFC.sqrt (W (code.u j i)) - CFC.sqrt (W (code.u k i))‖ ^ 2 <
        ((1 - lam₁ - lam₂) / Real.sqrt n) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hnn, abs_of_nonneg hRHS_nn]; exact h1)
    rwa [div_pow, Real.sq_sqrt hn_pos.le] at hsq
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ i : Fin n, ‖CFC.sqrt (W (code.u j i)) - CFC.sqrt (W (code.u k i))‖ ^ 2 <
      (1 - lam₁ - lam₂) ^ 2 := by
    calc ∑ i : Fin n, ‖CFC.sqrt (W (code.u j i)) - CFC.sqrt (W (code.u k i))‖ ^ 2
        < ∑ _i : Fin n, ((1 - lam₁ - lam₂) ^ 2 / (n : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hne_univ fun i _ ↦ hterm_lt i
      _ = (1 - lam₁ - lam₂) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hn_pos.ne']
  exact hsum_lt.not_ge (code.sq_one_sub_add_le_sum_frobenius_norm_sqrt_sq hW hlam hjk)

/-- **Covering-number converse bound for DI codes**: for any $(n, N, \lambda_1, \lambda_2)$-DI code
over a cq-channel $W$ with $n \ge 1$, $\lambda_1 + \lambda_2 < 1$, and any radius $\varepsilon > 0$
satisfying $2 \varepsilon < \frac{1 - \lambda_1 - \lambda_2}{\sqrt{n}}$,
$$(N : \mathbb{N}_\infty) \le
  \left(\mathrm{Metric.coveringNumber}\,\varepsilon\,(\mathrm{sqrtOutputStateSet}\,W)\right)^n.$$ -/
theorem DICode.card_le_coveringNumber_pow {X B : Type*} [Fintype B] [DecidableEq B]
    {W : X → Matrix B B ℂ} (hW : IsCQChannel W) {n N : ℕ} (hn : 0 < n) {lam₁ lam₂ : ℝ}
    (code : DICode W n N lam₁ lam₂) (hlam : lam₁ + lam₂ < 1) {ε : ℝ≥0}
    (hε_lt : 2 * (ε : ℝ) < (1 - lam₁ - lam₂) / Real.sqrt n) :
    (N : ℕ∞) ≤ (Metric.coveringNumber ε (sqrtOutputStateSet W)) ^ n := by
  classical
  by_cases htop : Metric.coveringNumber ε (sqrtOutputStateSet W) = ⊤
  · rw [htop, ENat.top_pow hn.ne']; exact le_top
  · obtain ⟨D, hD_sub, hD_fin, hD_cov, hD_card⟩ := Metric.exists_set_encard_eq_coveringNumber htop
    let Dfin : Finset (Matrix B B ℂ) := hD_fin.toFinset
    have hDfin_card : (Dfin.card : ℕ∞) = Metric.coveringNumber ε (sqrtOutputStateSet W) := by
      rw [← hD_card, ← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [← hDfin_card, ← Nat.cast_pow, Nat.cast_le]
    have hcov_ball := Metric.isCover_iff_subset_iUnion_closedBall.mp hD_cov
    have hex_center (j : Fin N) (i : Fin n) :
        ∃ c : Dfin, dist (CFC.sqrt (W (code.u j i))) c.1 ≤ (ε : ℝ) := by
      have hmem : CFC.sqrt (W (code.u j i)) ∈ sqrtOutputStateSet W :=
        mem_sqrtOutputStateSet_iff.mpr ⟨code.u j i, rfl⟩
      rcases Set.mem_iUnion₂.mp (hcov_ball hmem) with ⟨c, hcD, hdist⟩
      exact ⟨⟨c, (Set.Finite.mem_toFinset hD_fin).mpr hcD⟩, Metric.mem_closedBall.mp hdist⟩
    choose center hcenter using hex_center
    have hinj : Function.Injective center := by
      intro j k hEq; by_contra hjk
      obtain ⟨i, hi_sep⟩ := code.exists_coord_frobenius_dist_ge hW hn hlam.le hjk
      have hd1 := hcenter j i
      have hd2 := hcenter k i; rw [← congrFun hEq i] at hd2
      have htri : ‖CFC.sqrt (W (code.u j i)) - CFC.sqrt (W (code.u k i))‖ ≤ 2 * (ε : ℝ) := by
        rw [← dist_eq_norm]
        calc dist (CFC.sqrt (W (code.u j i))) (CFC.sqrt (W (code.u k i)))
            ≤ dist (CFC.sqrt (W (code.u j i))) (center j i).1 +
                dist (CFC.sqrt (W (code.u k i))) (center j i).1 :=
              dist_triangle_right _ _ _
          _ ≤ (ε : ℝ) + (ε : ℝ) := add_le_add hd1 hd2
          _ = 2 * (ε : ℝ) := by ring
      linarith
    simpa [Fintype.card_pi] using Fintype.card_le_of_injective center hinj

end Papers.arxiv_2504_20991
