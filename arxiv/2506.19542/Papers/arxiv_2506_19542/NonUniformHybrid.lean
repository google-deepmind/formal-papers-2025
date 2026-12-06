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

public import Papers.arxiv_2506_19542.ObfHybrid
import Papers.arxiv_2506_19542.ImplicationsHelpers
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind

/-!
# Non-Uniform QPT Advice Augmentation and Multi-Copy iO Security

This module provides non-uniform QPT classical-advice augmentation
(`exists_nonUniformQPT_with_extraAdvice`) and non-uniform QPT multi-copy indistinguishability
(`ClassicalEncObf.multiCopy_indistinguishable_nonUniform`) preserving arbitrary quantum advice
states for classical-encoding obfuscators.

## Main results

* `exists_nonUniformQPT_with_extraAdvice`: augments an existing `NonUniformQPT` advice family with
  an extra polynomially bounded classical advice string while preserving its quantum advice state.
* `ClassicalEncObf.multiCopy_indistinguishable_nonUniform`: non-uniform QPT multi-copy iO security
  for any classical-encoding obfuscator.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Quantum Cslib.Probability Cslib.Crypto
open Matrix Turing.MultiTapeTM
open scoped NNReal BigOperators

/-! ### Auxiliary Quantum-Register and Telescoping Helpers -/

private theorem tensor_assoc_cast {q₁ q₂ q₃ : ℕ} (a : QuantumState q₁) (b : QuantumState q₂)
    (c : QuantumState q₃) :
    ((a.tensor b).tensor c).cast (Nat.add_assoc q₁ q₂ q₃) = a.tensor (b.tensor c) := by
  ext u v
  simp only [QuantumState.cast_density, QuantumState.tensor_density, Matrix.reindex_apply,
    Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  have h1 (x : Fin (q₁ + (q₂ + q₃)) → Bool) : (QuantumState.splitAdd q₁ q₂
      (QuantumState.splitAdd (q₁ + q₂) q₃ (x ∘ Fin.cast (Nat.add_assoc q₁ q₂ q₃))).1).1 =
      (QuantumState.splitAdd q₁ (q₂ + q₃) x).1 :=
    funext fun i => congrArg x (Fin.ext (by simp))
  have h2 (x : Fin (q₁ + (q₂ + q₃)) → Bool) : (QuantumState.splitAdd q₁ q₂
      (QuantumState.splitAdd (q₁ + q₂) q₃ (x ∘ Fin.cast (Nat.add_assoc q₁ q₂ q₃))).1).2 =
      (QuantumState.splitAdd q₂ q₃ (QuantumState.splitAdd q₁ (q₂ + q₃) x).2).1 :=
    funext fun i => congrArg x (Fin.ext (by simp))
  have h3 (x : Fin (q₁ + (q₂ + q₃)) → Bool) :
      (QuantumState.splitAdd (q₁ + q₂) q₃ (x ∘ Fin.cast (Nat.add_assoc q₁ q₂ q₃))).2 =
      (QuantumState.splitAdd q₂ q₃ (QuantumState.splitAdd q₁ (q₂ + q₃) x).2).2 :=
    funext fun i => congrArg x (Fin.ext (by simp; omega))
  rw [h1 u, h1 v, h2 u, h2 v, h3 u, h3 v, mul_assoc]

private theorem toDevice_tensor_assoc_left {q₀ q₁ q₂ M : ℕ}
    (h1 : q₀ + (q₁ + q₂) ≤ M) (h2 : (q₀ + q₁) + q₂ ≤ M)
    (ρ₀ : QuantumState q₀) (ρ₁ : QuantumState q₁) (ρ₂ : QuantumState q₂) :
    (ρ₀.tensor (ρ₁.tensor ρ₂)).toDevice h1 = ((ρ₀.tensor ρ₁).tensor ρ₂).toDevice h2 := by
  rw [← tensor_assoc_cast ρ₀ ρ₁ ρ₂]
  have hcast : ∀ {a b : ℕ} (hab : a = b) (hb : b ≤ M) (ρ : QuantumState a),
      (ρ.cast hab).toDevice hb = ρ.toDevice (hab ▸ hb) := by rintro a _ rfl _ _; rfl
  exact hcast (Nat.add_assoc q₀ q₁ q₂) h1 ((ρ₀.tensor ρ₁).tensor ρ₂)

/-- Tracing out `[q₁, m)` of `(ρ.tensor σ).toDevice h` recovers `ρ`. -/
private theorem traceSuffix_deviceToQuantumState_tensor {q₁ q₂ m : ℕ} (ρ : QuantumState q₁)
    (σ : QuantumState q₂) (h : q₁ + q₂ ≤ m) :
    (deviceToQuantumState ((ρ.tensor σ).toDevice h)).traceSuffix (le_trans (Nat.le_add_right _ _) h)
      = ρ := by
  rw [deviceToQuantumState_toDevice]
  ext p r
  rw [QuantumState.traceSuffix_density, partialTraceRight_apply]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    QuantumState.embedPrefix_density, Matrix.kroneckerMap_apply, QuantumState.tensor_density]
  let e : (Fin (m - q₁) → Bool) ≃ (Fin q₂ → Bool) × (Fin (m - (q₁ + q₂)) → Bool) :=
    { toFun := fun z =>
        (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨q₂ + j.val, by omega⟩)
      invFun := fun bc i =>
        if hi : i.val < q₂ then bc.1 ⟨i.val, hi⟩ else bc.2 ⟨i.val - q₂, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases hi : i.val < q₂
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          exact congrArg z (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨b, c⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (q₂ + i.val < q₂) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg c (Fin.ext (by dsimp; omega)) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm (b : Fin q₂ → Bool) (c : Fin (m - (q₁ + q₂)) → Bool) :
      ((ρ.density
          (QuantumState.splitAdd q₁ q₂
            (QuantumState.splitPrefix h
              ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
                (p, e.symm (b, c)))).1).1
          (QuantumState.splitAdd q₁ q₂
            (QuantumState.splitPrefix h
              ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
                (r, e.symm (b, c)))).1).1 *
        σ.density
          (QuantumState.splitAdd q₁ q₂
            (QuantumState.splitPrefix h
              ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
                (p, e.symm (b, c)))).1).2
          (QuantumState.splitAdd q₁ q₂
            (QuantumState.splitPrefix h
              ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
                (r, e.symm (b, c)))).1).2) *
        (QuantumState.zero (m - (q₁ + q₂))).density
          (QuantumState.splitPrefix h
            ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
              (p, e.symm (b, c)))).2
          (QuantumState.splitPrefix h
            ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
              (r, e.symm (b, c)))).2) =
      (ρ.density p r * σ.density b b) * (QuantumState.zero (m - (q₁ + q₂))).density c c := by
    have h1 (u : Fin q₁ → Bool) :
        (QuantumState.splitAdd q₁ q₂
          (QuantumState.splitPrefix h
            ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
              (u, e.symm (b, c)))).1).1 = u := by
      funext i; simp [QuantumState.splitAdd_apply,
        QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply]
    have h2 (u : Fin q₁ → Bool) :
        (QuantumState.splitAdd q₁ q₂
          (QuantumState.splitPrefix h
            ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
              (u, e.symm (b, c)))).1).2 = b := by
      funext i
      simp only [QuantumState.splitAdd_apply,
        QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
        Equiv.coe_fn_symm_mk, Fin.val_castLE, Fin.val_natAdd, e]
      have hnot : ¬ (q₁ + i.val < q₁) := by omega
      have hlt : q₁ + i.val - q₁ < q₂ := by omega
      simp only [hnot, hlt, ↓reduceDIte]
      exact congrArg b (Fin.ext (by dsimp; omega))
    have h3 (u : Fin q₁ → Bool) :
        (QuantumState.splitPrefix h
          ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
            (u, e.symm (b, c)))).2 = c := by
      funext i
      simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
        Equiv.coe_fn_symm_mk, e]
      have hnot1 : ¬ (q₁ + q₂ + i.val < q₁) := by omega
      have hnot2 : ¬ (q₁ + q₂ + i.val - q₁ < q₂) := by omega
      simp only [hnot1, hnot2, ↓reduceDIte]
      exact congrArg c (Fin.ext (by dsimp; omega))
    rw [h1 p, h1 r, h2 p, h2 r, h3 p, h3 r]
  simp_rw [hterm, ← Finset.mul_sum]
  have htr0 : (∑ c : Fin (m - (q₁ + q₂)) → Bool,
      (QuantumState.zero (m - (q₁ + q₂))).density c c) = 1 :=
    (QuantumState.zero (m - (q₁ + q₂))).isDensityMatrix.trace_eq_one
  simp_rw [htr0, mul_one, ← Finset.mul_sum]
  rw [show (∑ b : Fin q₂ → Bool, σ.density b b) = σ.density.trace from rfl,
    σ.isDensityMatrix.trace_eq_one, mul_one]

/-- Pigeonhole telescoping bound: for any `k > 0` and `g : ℕ → ℝ`, there exists `i < k` such that
`|g k - g 0| ≤ k * |g (i + 1) - g i|`. -/
private theorem abs_sub_le_card_mul_max (k : ℕ) (hk : 0 < k) (g : ℕ → ℝ) :
    ∃ i < k, |g k - g 0| ≤ (k : ℝ) * |g (i + 1) - g i| := by
  have htel : ∀ m, |g m - g 0| ≤ ∑ j ∈ Finset.range m, |g (j + 1) - g j| := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc |g (n + 1) - g 0|
          = |(g (n + 1) - g n) + (g n - g 0)| := by ring_nf
        _ ≤ |g (n + 1) - g n| + |g n - g 0| := abs_add_le _ _
        _ ≤ |g (n + 1) - g n| + ∑ j ∈ Finset.range n, |g (j + 1) - g j| := by linarith
        _ = (∑ j ∈ Finset.range n, |g (j + 1) - g j|) + |g (n + 1) - g n| := add_comm _ _
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range k) (fun j => |g (j + 1) - g j|)
    (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨i, Finset.mem_range.mp hi, le_trans (htel k) ?_⟩
  calc ∑ j ∈ Finset.range k, |g (j + 1) - g j|
      ≤ ∑ _j ∈ Finset.range k, |g (i + 1) - g i| := Finset.sum_le_sum fun j hj => hmax j hj
    _ = (k : ℝ) * |g (i + 1) - g i| := by simp

/-! ### Non-Uniform QPT Classical-Advice Augmentation -/

/-- Augment an existing `NonUniformQPT` advice family with an extra poly-bounded classical advice
string `z n`, feeding `(x, z n)` together with `(QuantumState.zero 0).tensor (A.advice n)` into a
uniform `QuantumInputQPT` `Q`. -/
theorem exists_nonUniformQPT_with_extraAdvice
    (Q : QuantumInputQPT) (A : NonUniformQPT) (z : ℕ → List Bool)
    (hz : PolynomiallyBounded (fun n => (z n).length)) :
    ∃ B : NonUniformQPT, ∀ (n : ℕ) (x : List Bool),
      B.eval n x (QuantumState.zero 0) =
        Q.eval (encPair encBits encBits (x, z n)) ((QuantumState.zero 0).tensor (A.advice n)) := by
  obtain ⟨c, d, hcd⟩ := exists_poly_bound Q.polyTime_width
  have hwQ_le (m q : ℕ) : Q.width m q ≤ c * (2 * m + 1 + q + 1) ^ d := by
    have h := hcd (m, q)
    simpa only [length_encPair, encUnary_apply, List.length_replicate] using h
  let wB (lenNX total : ℕ) : ℕ :=
    max total (c * (2 * (2 * lenNX + 1 + total) + 1 + total + 1) ^ d)
  have hwB_poly : ComputableInPolyTime (fun p : ℕ × ℕ => wB p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hx := ComputableInPolyTime.fst encUnary encUnary
    have ht := ComputableInPolyTime.snd encUnary encUnary
    have hinner : ComputableInPolyTime
        (fun p : ℕ × ℕ => 2 * (2 * p.1 + 1 + p.2) + 1 + p.2 + 1)
        (encPair encUnary encUnary) encUnary :=
      ((((ComputableInPolyTime.const 2).unary_mul'
        ((((ComputableInPolyTime.const 2).unary_mul' hx).unary_add' (.const 1)).unary_add'
          ht)).unary_add' (.const 1)).unary_add' ht).unary_add' (.const 1)
    exact ComputableInPolyTime.unary_max.comp
      (ht.prod ((ComputableInPolyTime.const c).unary_mul'
        ((ComputableInPolyTime.unary_pow d).comp hinner)))
  let alg : QuantumInputQPT :=
    { width := wB
      program := fun p => do
        let qw ← readSelfDelimSuffix p.2
        resetRange qw.1 (wB p.1.length p.2 - qw.1)
        let cls := encPair encBits encBits (dropFrame p.1, qw.2)
        shiftProgram 0 (Q.width cls.length qw.1) (Q.program (cls, qw.1))
      polyTime_width := hwB_poly
      inWidth_le := fun _ _ => le_max_left _ _
      oraclePPT := by
        have hp1 := ComputableInPolyTime.fst encBits encUnary
        have hp2 := ComputableInPolyTime.snd encBits encUnary
        have hread := isOraclePPTOn_readSelfDelimSuffix hp2
        have hreset : IsOraclePPTOn (Operation := DeviceOp)
            (encPair (encPair encBits encUnary) (encPair encUnary encBits)) encUnit
            (fun r : (List Bool × ℕ) × (ℕ × List Bool) =>
              resetRange r.2.1 (wB r.1.1.length r.1.2 - r.2.1)) := by
          have hr1 := ComputableInPolyTime.fst (encPair encBits encUnary)
            (encPair encUnary encBits)
          have hr2 := ComputableInPolyTime.snd (encPair encBits encUnary)
            (encPair encUnary encBits)
          have hq := (ComputableInPolyTime.fst encUnary encBits).comp hr2
          exact isOraclePPTOn_resetRange hq
            ((hwB_poly.comp ((ComputableInPolyTime.length_bits.comp (hp1.comp hr1)).prod
              (hp2.comp hr1))).unary_sub' hq)
        have hrun : IsOraclePPTOn (Operation := DeviceOp)
            (encPair (encPair (encPair encBits encUnary) (encPair encUnary encBits)) encUnit)
            encBits
            (fun r : ((List Bool × ℕ) × (ℕ × List Bool)) × Unit =>
              let cls := encPair encBits encBits (dropFrame r.1.1.1, r.1.2.2)
              shiftProgram 0 (Q.width cls.length r.1.2.1) (Q.program (cls, r.1.2.1))) := by
          have hr1 := ComputableInPolyTime.fst
            (encPair (encPair encBits encUnary) (encPair encUnary encBits)) encUnit
          have hr11 := (ComputableInPolyTime.fst (encPair encBits encUnary)
            (encPair encUnary encBits)).comp hr1
          have hr12 := (ComputableInPolyTime.snd (encPair encBits encUnary)
            (encPair encUnary encBits)).comp hr1
          have hx := ComputableInPolyTime.dropFrame.comp (hp1.comp hr11)
          have hq := (ComputableInPolyTime.fst encUnary encBits).comp hr12
          have hw := (ComputableInPolyTime.snd encUnary encBits).comp hr12
          have hcls := ComputableInPolyTime.encoding_comp (hx.prod hw)
          exact isOraclePPTOn_shiftProgram Q.oraclePPT (hcls.prod hq) (.const 0)
            (Q.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hcls).prod hq))
        exact hread.bind_with (hreset.bind_with hrun) }
  have hadv_pb : PolynomiallyBounded (fun n => A.advWidth n + (selfDelimSuffix (z n)).length) := by
    obtain ⟨cA, dA, hA⟩ := polynomiallyBounded_iff_le.mp A.poly_advWidth
    obtain ⟨cz, dz, hzb⟩ := polynomiallyBounded_iff_le.mp hz
    rw [polynomiallyBounded_iff_le]
    let D := max dA dz
    refine ⟨cA + 2 * cz + 1, D, fun n => ?_⟩
    rw [length_selfDelimSuffix]
    have h1 := (hA n).trans (Nat.mul_le_mul_left cA
      (Nat.pow_le_pow_right (by omega) (le_max_left dA dz)))
    have h2 := (hzb n).trans (Nat.mul_le_mul_left cz
      (Nat.pow_le_pow_right (by omega) (le_max_right dA dz)))
    have h1D : 1 ≤ (n + 1) ^ D := one_le_pow₀ (by omega)
    nlinarith
  refine ⟨{ alg := alg
            advWidth := fun n => A.advWidth n + (selfDelimSuffix (z n)).length
            poly_advWidth := hadv_pb
            advice := fun n =>
              (A.advice n).tensor (QuantumState.ofBits (selfDelimSuffix (z n))) }, ?_⟩
  intro n x
  rw [NonUniformQPT.eval_eq, QuantumInputQPT.eval_eq]
  set nx := encPair encUnary encBits (n, x)
  set s := selfDelimSuffix (z n)
  set qA := 0 + A.advWidth n
  set total := 0 + (A.advWidth n + s.length)
  set M := wB nx.length total
  have htot_le : total ≤ M := le_max_left _ _
  have htot_eq : qA + s.length = total := by omega
  have hdrop : dropFrame nx = x := dropFrame_encPair encUnary encBits n x
  set cls := encPair encBits encBits (x, z n)
  have hcls_le : cls.length ≤ 2 * nx.length + 1 + total := by
    have h1 : cls.length = 2 * x.length + 1 + (z n).length := by simp [cls, encBits]
    have h2 : nx.length = 2 * n + 1 + x.length := by simp [nx, encUnary_apply, encBits]
    have h3 : s.length = 2 * (z n).length + 1 := length_selfDelimSuffix (z n)
    omega
  have hwQ_M : Q.width cls.length qA ≤ M := by
    calc Q.width cls.length qA
        ≤ c * (2 * cls.length + 1 + qA + 1) ^ d := hwQ_le _ _
      _ ≤ c * (2 * (2 * nx.length + 1 + total) + 1 + total + 1) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
      _ ≤ M := le_max_right _ _
  have hqM : qA ≤ M := le_trans (by omega) htot_le
  have hqw : qA ≤ Q.width cls.length qA := Q.inWidth_le cls.length qA
  have h0wM : 0 + Q.width cls.length qA ≤ M := by simpa using hwQ_M
  change (ProbOracleComp.runWith (qHandler M)
    (do
      let qw ← readSelfDelimSuffix total
      resetRange qw.1 (M - qw.1)
      let cls' := encPair encBits encBits (dropFrame nx, qw.2)
      shiftProgram 0 (Q.width cls'.length qw.1) (Q.program (cls', qw.1)))
    (((QuantumState.zero 0).tensor ((A.advice n).tensor (QuantumState.ofBits s))).toDevice
      htot_le)).map Prod.fst = _
  rw [toDevice_tensor_assoc_left htot_le (by omega)]
  have hread := runWith_readSelfDelimSuffix_tensor
    ((QuantumState.zero 0).tensor (A.advice n)) (z n) (by omega : qA + s.length ≤ M)
  have hread' :
      ProbOracleComp.runWith (qHandler M) (readSelfDelimSuffix total)
        ((((QuantumState.zero 0).tensor (A.advice n)).tensor (QuantumState.ofBits s)).toDevice
          (by omega)) =
      PMF.pure ((qA, z n),
        (((QuantumState.zero 0).tensor (A.advice n)).tensor (QuantumState.ofBits s)).toDevice
          (by omega)) := by
    rw [← htot_eq]; exact hread
  rw [ProbOracleComp.runWith_bind, hread', PMF.pure_bind, hdrop,
    runWith_resetRange_suffix_bind hqM,
    traceSuffix_deviceToQuantumState_tensor ((QuantumState.zero 0).tensor (A.advice n))
      (QuantumState.ofBits s) (by omega : qA + s.length ≤ M),
    toDevice_eq_productDevice_zero_aux hqw hwQ_M,
    runWith_shiftProgram_product (off := 0) h0wM, PMF.map_comp, QuantumInputQPT.eval_eq]
  rfl

/-! ### Non-Uniform QPT Multi-Copy Security for Classical-Encoding iO -/

/-- Non-uniform QPT slot-insertion adversary for `ClassicalEncObf`: given `A : NonUniformQPT`,
produces a uniform `QuantumInputQPT` `S` taking `encPair encBits encSlotParams (obfStar, sp)` and
an arbitrary quantum advice state `ρ` of width `qA`, generating `idx` copies of `O.obf(lam, C₀)`,
inserting `obfStar` at slot `idx`, generating `ℓ - 1 - idx` copies of `O.obf(lam, C₁)` on disjoint
scratch wires `[qA, W)`, and running `A.alg` on `(encPair encUnary encBits (lam, encList obfs), ρ)`.
-/
private theorem ClassicalEncObf.exists_slotAdversary_quantumAdvice {X Y : Mode}
    (O : ClassicalEncObf X Y) (A : NonUniformQPT) :
    ∃ S : QuantumInputQPT,
      ∀ (lam : ℕ) (obfStar : List Bool) (C₀ C₁ : BoolCircuit) (ℓ idx : ℕ) (z : List Bool)
        {qA : ℕ} (ρ : QuantumState qA),
        idx < ℓ →
        S.eval (encPair encBits encSlotParams (obfStar, (lam, (C₀, (C₁, (ℓ, (idx, z))))))) ρ =
        ((PMF.piFin (fun j : Fin ℓ =>
          if j.val < idx then O.obfEval lam C₀
          else if j.val = idx then PMF.pure obfStar
          else O.obfEval lam C₁)).bind fun v =>
            A.alg.eval (encPair encUnary encBits (lam, encList encBits (List.ofFn v))) ρ) := by
  let E := encPair encBits encSlotParams
  obtain ⟨cO, dO, hpbO⟩ := exists_poly_bound O.polyTime_obfWidth
  obtain ⟨cL, dL, hlenO⟩ := O.obfOraclePPT.length_le
  obtain ⟨cA, dA, hpbA⟩ := exists_poly_bound A.alg.polyTime_width
  let elemB (L : ℕ) : ℕ := L + cL * (L + 1) ^ dL
  let listB (L : ℕ) : ℕ := L * (2 * elemB L + 3)
  let WobfB (L : ℕ) : ℕ := cO * (2 * (2 * L + 1 + L) + 1 + L + 1) ^ dO
  let W (L qA : ℕ) : ℕ :=
    max (qA + WobfB L) (cA * (2 * (2 * L + 1 + listB L) + 1 + qA + 1) ^ dA)
  have hW : ComputableInPolyTime (fun p : ℕ × ℕ => W p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hL := ComputableInPolyTime.fst encUnary encUnary
    have hqA := ComputableInPolyTime.snd encUnary encUnary
    have helem := hL.unary_add' ((ComputableInPolyTime.const cL).unary_mul'
      ((ComputableInPolyTime.unary_pow dL).comp (hL.unary_add' (.const 1))))
    have hlist := hL.unary_mul'
      (((ComputableInPolyTime.const 2).unary_mul' helem).unary_add' (.const 3))
    have h1 := hqA.unary_add' ((ComputableInPolyTime.const cO).unary_mul'
      ((ComputableInPolyTime.unary_pow dO).comp
        (((((ComputableInPolyTime.const 2).unary_mul'
          ((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
            hL)).unary_add' (.const 1)).unary_add' hL).unary_add' (.const 1))))
    have h2 := (ComputableInPolyTime.const cA).unary_mul'
      ((ComputableInPolyTime.unary_pow dA).comp
        ((((ComputableInPolyTime.const 2).unary_mul'
          ((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
            hlist)).unary_add' (.const 1)).unary_add' hqA |>.unary_add' (.const 1)))
    exact ComputableInPolyTime.unary_max.comp (h1.prod h2)
  let step (pq : (List Bool × SlotParams) × ℕ) (acc : List (List Bool)) :
      WordOracleComp DeviceOp (List (List Bool)) :=
    let p := pq.1
    let qA := pq.2
    let obfStar := p.1
    let lam := p.2.1
    let C₀ := p.2.2.1
    let C₁ := p.2.2.2.1
    let idx := p.2.2.2.2.2.1
    let M := W (E p).length qA
    if acc.length < idx then
      shiftProgram qA (O.obfWidth lam C₀.1 C₀.2.size) (O.obfProgram (lam, C₀)) >>= fun y =>
        (fun _ => acc ++ [y]) <$> resetRange qA (M - qA)
    else if acc.length == idx then
      pure (acc ++ [obfStar])
    else
      shiftProgram qA (O.obfWidth lam C₁.1 C₁.2.size) (O.obfProgram (lam, C₁)) >>= fun y =>
        (fun _ => acc ++ [y]) <$> resetRange qA (M - qA)
  let prog (pq : (List Bool × SlotParams) × ℕ) : WordOracleComp DeviceOp (List Bool) := do
    let obfs ← OracleComp.iterate pq.1.2.2.2.2.1 (step pq) []
    let inp := encPair encUnary encBits (pq.1.2.1, encList encBits obfs)
    shiftProgram 0 (A.alg.width inp.length pq.2) (A.alg.program (inp, pq.2))
  have hprog : IsOraclePPTOn (Operation := DeviceOp) (encPair E encUnary) encBits prog := by
    let E0 := encPair E encUnary
    have hp0 := ComputableInPolyTime.fst E encUnary
    have hqA0 := ComputableInPolyTime.snd E encUnary
    have hobfStar := (ComputableInPolyTime.fst encBits encSlotParams).comp hp0
    have hsp := (ComputableInPolyTime.snd encBits encSlotParams).comp hp0
    have hlam := (ComputableInPolyTime.fst encUnary _).comp hsp
    have hr1 := (ComputableInPolyTime.snd encUnary _).comp hsp
    have hC₀ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) _).comp hr1
    have hr2 := (ComputableInPolyTime.snd (Boolean.encCircuit 1) _).comp hr1
    have hC₁ := (ComputableInPolyTime.fst (Boolean.encCircuit 1) _).comp hr2
    have hr3 := (ComputableInPolyTime.snd (Boolean.encCircuit 1) _).comp hr2
    have hℓ := (ComputableInPolyTime.fst encUnary _).comp hr3
    have hr4 := (ComputableInPolyTime.snd encUnary _).comp hr3
    have hidx := (ComputableInPolyTime.fst encUnary _).comp hr4
    have hL : ComputableInPolyTime (fun pq : (List Bool × SlotParams) × ℕ => (E pq.1).length)
        E0 encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.encoding_comp hp0)
    have hM := hW.comp (hL.prod hqA0)
    have hsing : ComputableInPolyTime (fun y : List Bool => [y]) encBits (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
    have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair E0 (encList encBits))
        (encList encBits) (fun q => step q.1 q.2) := by
      have hpq := ComputableInPolyTime.fst E0 (encList encBits)
      have hacc := ComputableInPolyTime.snd E0 (encList encBits)
      have hj := (ComputableInPolyTime.length (enc := encBits) (encL := encList encBits)).comp hacc
      have hlt := hj.unary_lt' (hidx.comp hpq)
      have heq := hj.beq (hidx.comp hpq)
      have hbranch (fC : (List Bool × SlotParams) × ℕ → BoolCircuit)
          (hfC : ComputableInPolyTime fC E0 (Boolean.encCircuit 1)) :
          IsOraclePPTOn (Operation := DeviceOp) (encPair E0 (encList encBits)) (encList encBits)
            (fun q =>
              shiftProgram q.1.2 (O.obfWidth q.1.1.2.1 (fC q.1).1 (fC q.1).2.size)
                (O.obfProgram (q.1.1.2.1, fC q.1)) >>= fun y =>
                  (fun _ => q.2 ++ [y]) <$> resetRange q.1.2 (W (E q.1.1).length q.1.2 - q.1.2))
            := by
        have hwC := O.polyTime_obfWidth.comp
          ((((hlam.comp hpq).prod (computableInPolyTime_circuit_inLen.comp (hfC.comp hpq))).prod
            (computableInPolyTime_circuit_size.comp (hfC.comp hpq))))
        have ha := isOraclePPTOn_shiftProgram O.obfOraclePPT
          ((hlam.comp hpq).prod (hfC.comp hpq)) (hqA0.comp hpq) hwC
        have hp1 := ComputableInPolyTime.fst (encPair E0 (encList encBits)) encBits
        have hqA1 := (hqA0.comp hpq).comp hp1
        have hb := isOraclePPTOn_resetRange hqA1 (((hM.comp hpq).comp hp1).unary_sub' hqA1)
        have happ : ComputableInPolyTime
            (fun r : ((((List Bool × SlotParams) × ℕ) × List (List Bool)) × List Bool) × Unit =>
              r.1.1.2 ++ [r.1.2])
            (encPair (encPair (encPair E0 (encList encBits)) encBits) encUnit)
            (encList encBits) := by
          have hr := ComputableInPolyTime.fst (encPair (encPair E0 (encList encBits)) encBits)
            encUnit
          have ha' := hacc.comp ((ComputableInPolyTime.fst (encPair E0 (encList encBits))
            encBits).comp hr)
          have hy := (ComputableInPolyTime.snd (encPair E0 (encList encBits)) encBits).comp hr
          exact (ComputableInPolyTime.listAppend encBits).comp (ha'.prod (hsing.comp hy))
        exact ha.bind_with (hb.map_with happ)
      have hmid : IsOraclePPTOn (Operation := DeviceOp) (encPair E0 (encList encBits))
          (encList encBits) (fun q => pure (q.2 ++ [q.1.1.1])) :=
        ((ComputableInPolyTime.listAppend encBits).comp
          (hacc.prod (hsing.comp (hobfStar.comp hpq)))).isOraclePPTOn
      simpa only [step, decide_eq_true_eq, Function.comp_apply] using
        IsOraclePPTOn.cond hlt (hbranch (fun pq => pq.1.2.2.1) hC₀)
          (IsOraclePPTOn.cond heq hmid (hbranch (fun pq => pq.1.2.2.2.1) hC₁))
    have hlen_app : ∀ (l : List (List Bool)) (a : List Bool),
        (encList encBits (l ++ [a])).length ≤ (encList encBits l).length + (2 * a.length + 3) := by
      intro l a
      induction l with
      | nil =>
        simp only [List.nil_append, encList_cons, encList_nil, List.length_append, length_frame,
          encBits, Function.Embedding.coe_refl, id_eq, List.length_nil]
        omega
      | cons b bs ih =>
        simp only [List.cons_append, encList_cons, List.length_append]; omega
    have hgrowth_pb : PolyBounded (fun pq : (List Bool × SlotParams) × ℕ => (E0 pq).length)
        (fun pq => 2 * elemB (E pq.1).length + 3) := by
      refine ⟨fun n => 2 * elemB n + 3, ?_, fun pq => ?_⟩
      · rw [polynomiallyBounded_iff_le]
        refine ⟨2 * (1 + cL) + 3, max 1 dL, fun n => ?_⟩
        have h1 : n ≤ (n + 1) ^ max 1 dL :=
          le_trans (by simp : n ≤ (n + 1) ^ 1) (Nat.pow_le_pow_right (by omega) (le_max_left 1 dL))
        have h2 : (n + 1) ^ dL ≤ (n + 1) ^ max 1 dL :=
          Nat.pow_le_pow_right (by omega) (le_max_right 1 dL)
        have h3 : 1 ≤ (n + 1) ^ max 1 dL := one_le_pow₀ (by omega)
        dsimp only [elemB]
        nlinarith
      · have hle : (E pq.1).length ≤ (E0 pq).length := by
          simp only [E0, length_encPair]; omega
        dsimp only [elemB]
        have hpow := Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) dL)
        omega
    have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth (Operation := DeviceOp)
      (input := E0) (stateEncoding := encList encBits)
      (count := fun pq => pq.1.2.2.2.2.1) (initial := fun _ => []) (step := step)
      hℓ (.const []) hstep hgrowth_pb
      (fun pq acc next hnext => by
        dsimp only [step] at hnext
        have hlen_in (C : BoolCircuit)
            (hpair : 2 * pq.1.2.1 + 1 + (Boolean.encCircuit 1 C).length ≤ (E pq.1).length) :
            ∀ y ∈ (shiftProgram pq.2 (O.obfWidth pq.1.2.1 C.1 C.2.size)
              (O.obfProgram (pq.1.2.1, C))).supportWith (fun _ => Set.univ),
              y.length ≤ elemB (E pq.1).length := by
          intro y hy
          obtain ⟨S', o', s0, s1, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hy
          rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
          have hrun' : (y, s1) ∈ (ProbOracleComp.runWith
              (fun req s => ProbOracleComp.runWith o' (shiftHandler pq.2
                (O.obfWidth pq.1.2.1 C.1 C.2.size) req) s)
              (O.obfProgram (pq.1.2.1, C)) s0).support := by
            simpa only [shiftProgram_eq, ProbOracleComp.runWith_interpret_sumHandler] using hrun
          have hly := hlenO (pq.1.2.1, C) S' _ s0 s1 y hrun'
          have hlen_pair : (encPair encUnary (Boolean.encCircuit 1) (pq.1.2.1, C)).length ≤
              (E pq.1).length := by
            simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
          simp only [encBits, Function.Embedding.coe_refl, id_eq] at hly
          exact le_trans hly (le_trans (Nat.mul_le_mul_left cL
            (Nat.pow_le_pow_left (Nat.add_le_add_right hlen_pair 1) dL)) (Nat.le_add_left _ _))
        have hElen : (E pq.1).length = 2 * pq.1.1.length + 1 + (2 * pq.1.2.1 + 1 +
            (2 * (Boolean.encCircuit 1 pq.1.2.2.1).length + 1 +
              (2 * (Boolean.encCircuit 1 pq.1.2.2.2.1).length + 1 +
                (2 * pq.1.2.2.2.2.1 + 1 + (2 * pq.1.2.2.2.2.2.1 + 1 +
                  pq.1.2.2.2.2.2.2.length))))) := by
          simp only [E, encSlotParams_apply, length_encPair, encUnary_apply, List.length_replicate,
            encBits, Function.Embedding.coe_refl, id_eq]
        by_cases h1 : acc.length < pq.1.2.2.2.2.2.1
        · rw [ite_eq_left h1] at hnext
          obtain ⟨y, hy, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
          obtain ⟨_, -, hrest⟩ := OracleComp.mem_supportWith_map_iff.mp hrest
          subst hrest
          have hyl := hlen_in pq.1.2.2.1 (by omega) y hy
          exact le_trans (hlen_app acc y) (by omega)
        · rw [ite_eq_right h1] at hnext
          by_cases h2 : (acc.length == pq.1.2.2.2.2.2.1) = true
          · rw [ite_eq_left h2] at hnext
            rw [OracleComp.eq_of_mem_supportWith_pure hnext]
            have hyl : pq.1.1.length ≤ elemB (E pq.1).length := by dsimp only [elemB]; omega
            exact le_trans (hlen_app acc pq.1.1) (by omega)
          · rw [ite_eq_right h2] at hnext
            obtain ⟨y, hy, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
            obtain ⟨_, -, hrest⟩ := OracleComp.mem_supportWith_map_iff.mp hrest
            subst hrest
            have hyl := hlen_in pq.1.2.2.2.1 (by omega) y hy
            exact le_trans (hlen_app acc y) (by omega))
    have hfin : IsOraclePPTOn (Operation := DeviceOp) (encPair E0 (encList encBits)) encBits
        (fun q =>
          let inp := encPair encUnary encBits (q.1.1.2.1, encList encBits q.2)
          shiftProgram 0 (A.alg.width inp.length q.1.2) (A.alg.program (inp, q.1.2))) := by
      have hpq := ComputableInPolyTime.fst E0 (encList encBits)
      have hobfs := ComputableInPolyTime.snd E0 (encList encBits)
      have hinp := ComputableInPolyTime.encoding_comp
        ((hlam.comp hpq).prod (ComputableInPolyTime.encoding_comp hobfs))
      have hqA := hqA0.comp hpq
      exact isOraclePPTOn_shiftProgram A.alg.oraclePPT (hinp.prod hqA) (.const 0)
        (A.alg.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hinp).prod hqA))
    exact hiter.bind_with hfin
  obtain ⟨S, hS⟩ := exists_quantumInputQPT_ofOraclePPTOn W hW
    (fun L qA => le_trans (Nat.le_add_right qA _) (le_max_left _ _)) prog hprog
  refine ⟨S, fun lam obfStar C₀ C₁ ℓ idx z qA ρ hidx => ?_⟩
  set p : List Bool × SlotParams := (obfStar, (lam, (C₀, (C₁, (ℓ, (idx, z))))))
  set M := W (E p).length qA
  have hElen : (E p).length = 2 * obfStar.length + 1 + (2 * lam + 1 +
      (2 * (Boolean.encCircuit 1 C₀).length + 1 + (2 * (Boolean.encCircuit 1 C₁).length + 1 +
        (2 * ℓ + 1 + (2 * idx + 1 + z.length))))) := by
    simp only [p, E, encSlotParams_apply, length_encPair, encUnary_apply, List.length_replicate,
      encBits, Function.Embedding.coe_refl, id_eq]
  have hwO_le (C : BoolCircuit) (hC : (Boolean.encCircuit 1 C).length ≤ (E p).length) :
      qA + O.obfWidth lam C.1 C.2.size ≤ M := by
    have h1 := hpbO ((lam, C.1), C.2.size)
    simp only [length_encPair, encUnary_apply, List.length_replicate] at h1
    have hC1 : C.1 ≤ (E p).length := le_trans (inLen_le_length_encCircuit C) hC
    have hC2 : C.2.size ≤ (E p).length := le_trans (size_le_length_encCircuit C) hC
    have hlamL : lam ≤ (E p).length := by omega
    have h2 : O.obfWidth lam C.1 C.2.size ≤ WobfB (E p).length :=
      le_trans h1 (Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (by omega) dO))
    exact le_trans (Nat.add_le_add_left h2 qA) (le_max_left _ _)
  have hlen_supp (C : BoolCircuit)
      (hpair : 2 * lam + 1 + (Boolean.encCircuit 1 C).length ≤ (E p).length) :
      ∀ y ∈ (O.obfEval lam C).support, y.length ≤ elemB (E p).length := by
    intro y hy
    rw [ClassicalEncObf.obfEval_eq, PMF.mem_support_map_iff] at hy
    obtain ⟨⟨y', s1⟩, hrun, rfl⟩ := hy
    have hly := hlenO (lam, C) _ (qHandler (O.obfWidth lam C.1 C.2.size))
      (zeroDevice (O.obfWidth lam C.1 C.2.size)) s1 y' hrun
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits,
      Function.Embedding.coe_refl, id_eq] at hly
    exact le_trans hly (le_trans (Nat.mul_le_mul_left cL
      (Nat.pow_le_pow_left (by omega) dL)) (Nat.le_add_left _ _))
  have hiter_eval : ∀ k ≤ ℓ, ∀ cont : List (List Bool) → WordOracleComp DeviceOp (List Bool),
      (ProbOracleComp.runWith (qHandler M)
        (OracleComp.iterate k (step (p, qA)) [] >>= cont)
        (ρ.toDevice (le_trans (Nat.le_add_right qA _) (le_max_left _ _)))).map Prod.fst =
      ((PMF.piFin (fun j : Fin k =>
        if j.val < idx then O.obfEval lam C₀
        else if j.val = idx then PMF.pure obfStar
        else O.obfEval lam C₁)).bind fun v =>
          (ProbOracleComp.runWith (qHandler M) (cont (List.ofFn v))
            (ρ.toDevice (le_trans (Nat.le_add_right qA _) (le_max_left _ _)))).map Prod.fst) := by
    intro k
    induction k with
    | zero =>
      intro _ cont
      rw [OracleComp.iterate_zero, pure_bind]
      change _ = (PMF.pure Fin.elim0).bind _
      rw [PMF.pure_bind]; simp
    | succ k ih =>
      intro hk cont
      rw [OracleComp.iterate_succ, bind_assoc, ih (by omega), pmf_pi_succ, PMF.bind_bind]
      congr 1; funext v
      rw [PMF.bind_map]
      have hvlen : (List.ofFn v).length = k := List.length_ofFn
      dsimp only [step]
      rw [hvlen]
      simp only [Fin.val_last]
      by_cases hlt : k < idx
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        have hbind_eq :
            ((shiftProgram qA (O.obfWidth lam C₀.1 C₀.2.size) (O.obfProgram (lam, C₀)) >>=
              fun y => (fun _ => List.ofFn v ++ [y]) <$> resetRange qA (M - qA)) >>= cont) =
            (do
              let y ← shiftProgram qA (O.obfWidth lam C₀.1 C₀.2.size) (O.obfProgram (lam, C₀))
              resetRange qA (M - qA)
              cont (List.ofFn v ++ [y])) := by
          simp only [bind_assoc, map_eq_pure_bind, pure_bind]
        rw [hbind_eq,
          runWith_shiftProgram_right_reset_bind (q := qA) (off := qA) le_rfl (hwO_le C₀ (by omega)),
          ← ClassicalEncObf.obfEval_eq]
        congr 1; funext y
        simp only [List.ofFn_succ', Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply,
          List.concat_eq_append]
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        by_cases heq : k = idx
        · have hbeq : (k == idx) = true := beq_iff_eq.mpr heq
          rw [ite_eq_left hbeq, ite_eq_left heq, pure_bind, PMF.pure_bind]
          simp only [List.ofFn_succ', Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply,
            List.concat_eq_append]
          rfl
        · have hbeq : ¬ (k == p.2.2.2.2.2.1) = true := by simp [p, heq]
          rw [ite_eq_right hbeq, ite_eq_right heq]
          have hbind_eq :
              ((shiftProgram qA (O.obfWidth lam C₁.1 C₁.2.size) (O.obfProgram (lam, C₁)) >>=
                fun y => (fun _ => List.ofFn v ++ [y]) <$> resetRange qA (M - qA)) >>= cont) =
              (do
                let y ← shiftProgram qA (O.obfWidth lam C₁.1 C₁.2.size) (O.obfProgram (lam, C₁))
                resetRange qA (M - qA)
                cont (List.ofFn v ++ [y])) := by
            simp only [bind_assoc, map_eq_pure_bind, pure_bind]
          rw [hbind_eq,
            runWith_shiftProgram_right_reset_bind (q := qA) (off := qA) le_rfl
              (hwO_le C₁ (by omega)), ← ClassicalEncObf.obfEval_eq]
          congr 1; funext y
          simp only [List.ofFn_succ', Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply,
            List.concat_eq_append]
  rw [hS p ρ]
  dsimp only [prog]
  rw [hiter_eval ℓ le_rfl]
  refine pmf_bind_congr_support _ _ _ fun v hv => ?_
  have hlen_list : (encList encBits (List.ofFn v)).length ≤ listB (E p).length := by
    have hall : ∀ y ∈ List.ofFn v, y.length ≤ elemB (E p).length := by
      intro y hy
      rw [List.mem_ofFn] at hy
      obtain ⟨j, rfl⟩ := hy
      have hj := (PMF.mem_support_piFin_iff _ v).mp hv j
      by_cases h1 : j.val < idx
      · rw [ite_eq_left h1] at hj; exact hlen_supp C₀ (by omega) _ hj
      · rw [ite_eq_right h1] at hj
        by_cases h2 : j.val = idx
        · rw [ite_eq_left h2, PMF.mem_support_pure_iff] at hj
          subst hj; dsimp only [elemB]; omega
        · rw [ite_eq_right h2] at hj; exact hlen_supp C₁ (by omega) _ hj
    have haux : ∀ (l : List (List Bool)), (∀ y ∈ l, y.length ≤ elemB (E p).length) →
        (encList encBits l).length ≤ l.length * (2 * elemB (E p).length + 3) := by
      intro l hl
      induction l with
      | nil => simp [encList_nil]
      | cons a as ihl =>
        rw [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
        have ha := hl a (by simp)
        have has := ihl fun y hy => hl y (by simp [hy])
        nlinarith
    have h1 := haux (List.ofFn v) hall
    rw [List.length_ofFn] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
  set inp := encPair encUnary encBits (lam, encList encBits (List.ofFn v))
  have hwA : A.alg.width inp.length qA ≤ M := by
    have h1 := hpbA (inp.length, qA)
    simp only [length_encPair, encUnary_apply, List.length_replicate] at h1
    have hinp_le : inp.length ≤ 2 * (E p).length + 1 + listB (E p).length := by
      simp only [inp, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
    exact le_trans (le_trans h1 (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA)))
      (le_max_right _ _)
  have h0w : 0 + A.alg.width inp.length qA ≤ M := by simpa using hwA
  rw [toDevice_eq_productDevice_zero_aux (A.alg.inWidth_le inp.length qA) hwA,
    runWith_shiftProgram_product (off := 0) h0w, PMF.map_comp, QuantumInputQPT.eval_eq]
  rfl

/-- **Non-uniform QPT multi-copy iO security** for any classical-encoding obfuscator: `ℓ(λ)`
independent obfuscations of `C₀(λ)` are indistinguishable from `ℓ(λ)` independent obfuscations of
same-size functionally equivalent `C₁(λ)` against every `NonUniformQPT` adversary `A` (retaining
arbitrary quantum advice). -/
theorem ClassicalEncObf.multiCopy_indistinguishable_nonUniform {X Y : Mode}
    {O : ClassicalEncObf X Y} (hsec : O.IsIOSecure)
    {n : ℕ → ℕ} (C₀ C₁ : ∀ lam, Circuit Boolean.signature (n lam) 1)
    (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded (fun lam => (C₀ lam).size))
    (hsize : ∀ lam, (C₀ lam).size = (C₁ lam).size)
    (hequiv : ∀ lam x, (C₀ lam).eval Boolean.interpretation x 0 =
      (C₁ lam).eval Boolean.interpretation x 0)
    {ℓ : ℕ → ℕ} (hℓ : PolynomiallyBounded ℓ)
    (A : NonUniformQPT) :
    Negligible fun lam =>
      Real.toNNReal
        |(((PMF.iid (O.obfEval lam ⟨n lam, C₀ lam⟩) (ℓ lam)).bind fun v =>
            A.evalBit lam (encList encBits (List.ofFn v)) (QuantumState.zero 0)) true).toReal -
         (((PMF.iid (O.obfEval lam ⟨n lam, C₁ lam⟩) (ℓ lam)).bind fun v =>
            A.evalBit lam (encList encBits (List.ofFn v)) (QuantumState.zero 0)) true).toReal| := by
  classical
  obtain ⟨S, hS⟩ := O.exists_slotAdversary_quantumAdvice A
  let g (lam idx : ℕ) : ℝ :=
    (((PMF.piFin (fun j : Fin (ℓ lam) =>
      if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
      else O.obfEval lam ⟨n lam, C₁ lam⟩)).bind fun v =>
        A.evalBit lam (encList encBits (List.ofFn v)) (QuantumState.zero 0)) true).toReal
  have hslot_bind (lam idx : ℕ) (hidx : idx < ℓ lam) :
      (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun obfStar =>
        S.evalBit (encPair encBits encSlotParams
          (obfStar, (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idx, [])))))))
          ((QuantumState.zero 0).tensor (A.advice lam))) true).toReal = g lam (idx + 1) ∧
      (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun obfStar =>
        S.evalBit (encPair encBits encSlotParams
          (obfStar, (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idx, [])))))))
          ((QuantumState.zero 0).tensor (A.advice lam))) true).toReal = g lam idx := by
    have hgen (μ : PMF (List Bool)) :
        (μ.bind fun obfStar =>
          S.evalBit (encPair encBits encSlotParams
            (obfStar, (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idx, [])))))))
            ((QuantumState.zero 0).tensor (A.advice lam))) =
        (PMF.piFin (Function.update
          (fun j : Fin (ℓ lam) =>
            if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
            else if j.val = idx then PMF.pure []
            else O.obfEval lam ⟨n lam, C₁ lam⟩)
          ⟨idx, hidx⟩ μ)).bind fun v =>
          A.evalBit lam (encList encBits (List.ofFn v)) (QuantumState.zero 0) := by
      let baseF : Fin (ℓ lam) → PMF (List Bool) := fun j =>
        if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
        else if j.val = idx then PMF.pure []
        else O.obfEval lam ⟨n lam, C₁ lam⟩
      have hupd (obfStar : List Bool) :
          PMF.piFin (fun j : Fin (ℓ lam) =>
            if j.val < idx then O.obfEval lam ⟨n lam, C₀ lam⟩
            else if j.val = idx then PMF.pure obfStar
            else O.obfEval lam ⟨n lam, C₁ lam⟩) =
          (PMF.piFin baseF).map (fun v => Function.update v ⟨idx, hidx⟩ obfStar) := by
        have h1 := pmf_pi_update_bind baseF ⟨idx, hidx⟩ (PMF.pure obfStar)
        rw [PMF.pure_bind] at h1
        rw [h1]
        congr 1; funext j
        by_cases hj : j = ⟨idx, hidx⟩
        · subst hj; simp
        · rw [Function.update_of_ne hj]
          simp [baseF, show j.val ≠ idx from fun h => hj (Fin.ext h)]
      have hassoc :
          (μ.bind fun obfStar => (PMF.piFin baseF).bind fun v =>
            A.evalBit lam (encList encBits (List.ofFn (Function.update v ⟨idx, hidx⟩ obfStar)))
              (QuantumState.zero 0)) =
          (μ.bind fun obfStar => (PMF.piFin baseF).map fun v =>
            Function.update v ⟨idx, hidx⟩ obfStar).bind fun v =>
            A.evalBit lam (encList encBits (List.ofFn v)) (QuantumState.zero 0) := by
        rw [PMF.bind_bind]
        congr 1; funext obfStar
        rw [PMF.bind_map]; rfl
      trans (μ.bind fun obfStar => (PMF.piFin baseF).bind fun v =>
          A.evalBit lam (encList encBits (List.ofFn (Function.update v ⟨idx, hidx⟩ obfStar)))
            (QuantumState.zero 0))
      · congr 1; funext obfStar
        rw [QuantumInputQPT.evalBit_eq, hS lam obfStar _ _ (ℓ lam) idx [] _ hidx, PMF.map_bind,
          hupd obfStar, PMF.bind_map]
        congr 1; funext v
        rw [NonUniformQPT.evalBit_eq, NonUniformQPT.eval_eq]
        rfl
      · rw [hassoc, ← pmf_pi_update_bind baseF ⟨idx, hidx⟩ μ]
    constructor
    · rw [hgen]; dsimp only [g]; congr 5; funext j
      by_cases hj : j = ⟨idx, hidx⟩
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        have hne : j.val ≠ idx := fun h => hj (Fin.ext h)
        have hiff : j.val < idx ↔ j.val < idx + 1 := by omega
        simp [hne, hiff]
    · rw [hgen]; dsimp only [g]; congr 5; funext j
      by_cases hj : j = ⟨idx, hidx⟩
      · subst hj; simp
      · rw [Function.update_of_ne hj]; simp [show j.val ≠ idx from fun h => hj (Fin.ext h)]
  let idxStar (lam : ℕ) : ℕ :=
    if h : 0 < ℓ lam then Classical.choose (abs_sub_le_card_mul_max (ℓ lam) h (g lam)) else 0
  let adv (lam : ℕ) : List Bool :=
    encSlotParams (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idxStar lam, [])))))
  have hadv_pb : PolynomiallyBounded (fun lam => (adv lam).length) := by
    have hC0_pb := polyBounded_length_encCircuit C₀ hn hs
    have hC1_pb := polyBounded_length_encCircuit C₁ hn (by simpa only [← hsize] using hs)
    obtain ⟨c0, d0, h0⟩ := polynomiallyBounded_iff_le.mp hC0_pb
    obtain ⟨c1, d1, h1⟩ := polynomiallyBounded_iff_le.mp hC1_pb
    obtain ⟨cℓ, dℓ, hℓb⟩ := polynomiallyBounded_iff_le.mp hℓ
    rw [polynomiallyBounded_iff_le]
    let D := max (max d0 d1) (max dℓ 1)
    refine ⟨2 + 2 * c0 + 2 * c1 + 4 * cℓ + 12, D, fun lam => ?_⟩
    have hidx_le : idxStar lam ≤ ℓ lam := by
      dsimp only [idxStar]; split_ifs with h
      · exact le_of_lt (Classical.choose_spec (abs_sub_le_card_mul_max (ℓ lam) h (g lam))).1
      · omega
    have hlen : (adv lam).length =
        2 * lam + 1 + (2 * (Boolean.encCircuit 1 ⟨n lam, C₀ lam⟩).length + 1 +
          (2 * (Boolean.encCircuit 1 ⟨n lam, C₁ lam⟩).length + 1 +
            (2 * ℓ lam + 1 + (2 * idxStar lam + 1 + 0)))) := by
      simp only [adv, encSlotParams_apply, length_encPair, encUnary_apply, List.length_replicate,
        encBits, Function.Embedding.coe_refl, id_eq, List.length_nil]
    rw [hlen]
    have hlamD : lam ≤ (lam + 1) ^ D :=
      le_trans (by simp : lam ≤ (lam + 1) ^ 1) (Nat.pow_le_pow_right (by omega)
        (le_trans (le_max_right dℓ 1) (le_max_right (max d0 d1) (max dℓ 1))))
    have h1D : 1 ≤ (lam + 1) ^ D := one_le_pow₀ (by omega)
    have h0' := (h0 lam).trans (Nat.mul_le_mul_left c0
      (Nat.pow_le_pow_right (by omega)
        (le_trans (le_max_left d0 d1) (le_max_left (max d0 d1) (max dℓ 1)))))
    have h1' := (h1 lam).trans (Nat.mul_le_mul_left c1
      (Nat.pow_le_pow_right (by omega)
        (le_trans (le_max_right d0 d1) (le_max_left (max d0 d1) (max dℓ 1)))))
    have hℓ' := (hℓb lam).trans (Nat.mul_le_mul_left cℓ
      (Nat.pow_le_pow_right (by omega)
        (le_trans (le_max_left dℓ 1) (le_max_right (max d0 d1) (max dℓ 1)))))
    nlinarith
  obtain ⟨B, hB⟩ := exists_nonUniformQPT_with_extraAdvice S A adv hadv_pb
  have hnegB := hsec n C₀ C₁ hn hs hsize hequiv B
  have hmul := hnegB.polynomiallyBounded_mul hℓ
  refine negligible_of_le hmul fun lam => ?_
  have hB_bit (obfStar : List Bool) :
      B.evalBit lam obfStar (QuantumState.zero 0) =
        S.evalBit (encPair encBits encSlotParams
          (obfStar, (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, (ℓ lam, (idxStar lam, [])))))))
          ((QuantumState.zero 0).tensor (A.advice lam)) := by
    rw [NonUniformQPT.evalBit_eq, hB lam obfStar, QuantumInputQPT.evalBit_eq]
    congr 2
  have hg_self : g lam (ℓ lam) =
      (((PMF.iid (O.obfEval lam ⟨n lam, C₀ lam⟩) (ℓ lam)).bind fun v =>
        A.evalBit lam (encList encBits (List.ofFn v)) (QuantumState.zero 0)) true).toReal := by
    dsimp only [g]
    have hpi : PMF.piFin (fun j : Fin (ℓ lam) =>
        if j.val < ℓ lam then O.obfEval lam ⟨n lam, C₀ lam⟩ else O.obfEval lam ⟨n lam, C₁ lam⟩) =
        PMF.iid (O.obfEval lam ⟨n lam, C₀ lam⟩) (ℓ lam) := by
      ext f; rw [PMF.piFin_apply, PMF.iid_apply]
      exact Finset.prod_congr rfl fun j _ => by simp [j.isLt]
    rw [hpi]
  have hg_zero : g lam 0 =
      (((PMF.iid (O.obfEval lam ⟨n lam, C₁ lam⟩) (ℓ lam)).bind fun v =>
        A.evalBit lam (encList encBits (List.ofFn v)) (QuantumState.zero 0)) true).toReal := by
    dsimp only [g]
    have hpi : PMF.piFin (fun j : Fin (ℓ lam) =>
        if j.val < 0 then O.obfEval lam ⟨n lam, C₀ lam⟩ else O.obfEval lam ⟨n lam, C₁ lam⟩) =
        PMF.iid (O.obfEval lam ⟨n lam, C₁ lam⟩) (ℓ lam) := by
      ext f; rw [PMF.piFin_apply, PMF.iid_apply]
      exact Finset.prod_congr rfl fun j _ => by simp
    rw [hpi]
  rw [← hg_self, ← hg_zero]
  by_cases hpos : 0 < ℓ lam
  · have hspec := Classical.choose_spec (abs_sub_le_card_mul_max (ℓ lam) hpos (g lam))
    have hidx_eq : idxStar lam = Classical.choose (abs_sub_le_card_mul_max (ℓ lam) hpos (g lam)) :=
      dite_eq_left hpos
    have ⟨hs0, hs1⟩ := hslot_bind lam (idxStar lam) (hidx_eq ▸ hspec.1)
    have hB0 : (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun obfC =>
        B.evalBit lam obfC (QuantumState.zero 0)) true).toReal = g lam (idxStar lam + 1) := by
      simp_rw [hB_bit]; exact hs0
    have hB1 : (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun obfC =>
        B.evalBit lam obfC (QuantumState.zero 0)) true).toReal = g lam (idxStar lam) := by
      simp_rw [hB_bit]; exact hs1
    rw [hB0, hB1]
    have hle : |g lam (ℓ lam) - g lam 0| ≤
        (ℓ lam : ℝ) * |g lam (idxStar lam + 1) - g lam (idxStar lam)| := by
      rw [hidx_eq]; exact hspec.2
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (abs_nonneg _), Real.coe_toNNReal _ (abs_nonneg _)]
    exact hle
  · have h0 : ℓ lam = 0 := by omega
    rw [h0, sub_self, abs_zero, Real.toNNReal_zero]; exact bot_le

end Papers.arxiv_2506_19542
