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

public import Papers.arxiv_2506_19542.QSKEToOWSGHelpers
public import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit
import CslibFrontier.Foundations.Quantum.Measurement.Classical
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# POVM Realization and Tensor-Product Matrix Helpers for `QSKE → EFIPair`

This module provides the POVM extraction and tensor-product matrix lemmas used to prove that any
`QSKE` scheme yields an `EFIPair` (`cor:QQQ_OWSG_EFI`, `TQC:MorYam24`, Section 5 of
`arXiv:2506.19542`):

* Every quantum controller program `prog : WordOracleComp DeviceOp α` followed by a finite
  classical postprocessor `post : α → B` is realized by an exact `POVM B ((Fin m → Bool) × Unit)`.
* Pulling back `S.dec` on `(sk, q_ct)` along the prefix-embedding isometry yields a three-outcome
  POVM on `Fin Q_cap → Bool` whose `(some b)` outcome probability on `ct.embedPrefix` equals the
  decryption probability of `[b]`.
* Tensor-product matrix inequalities, Bernoulli product bounds, and short bitstring enumeration
  support the spectral distinguishability proof in `QSKEToEFIHelpers`.

## Main definitions

* `Papers.arxiv_2506_19542.tensorMatrixTuple`: `K`-fold tensor product of `2^Q × 2^Q` matrices.
* `Papers.arxiv_2506_19542.reindexTupleEquiv`: equivalence
  `(Fin (K * Q) → Bool) ≃ (Fin K → Fin Q → Bool)`.
* `Papers.arxiv_2506_19542.efiBitStringsLe`: finite set of bitstrings of length at most `L`.
* `Papers.arxiv_2506_19542.efiState`: `(basis m).tensor (tensorTuple cts)` on `K + K * Q` qubits.

## Main results

* `Papers.arxiv_2506_19542.exists_povm_of_runWith`: POVM representation of any device program.
* `Papers.arxiv_2506_19542.exists_decPOVM`: POVM pullback of `S.dec` onto `Q_cap` qubits.
* `Papers.arxiv_2506_19542.tensorMatrixTuple_posSemidef`: PSD closure of tensor products.
* `Papers.arxiv_2506_19542.trace_mul_tensorMatrixTuple`: multiplicativity of traces under tensor
  products.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-! ### POVM Representation of Quantum Device Programs -/

/-- Average of a `Fin (n + 1)`-indexed family of POVMs with uniform weights `1 / (n + 1)`. -/
private noncomputable def avgPOVM {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (n : ℕ) (M : Fin (n + 1) → POVM A ι) : POVM A ι where
  effect a := (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i : Fin (n + 1), (M i).effect a
  posSemidef a := by
    have hsum : (∑ i : Fin (n + 1), (M i).effect a).PosSemidef :=
      Matrix.posSemidef_sum _ fun i _ => (M i).posSemidef a
    have hnn : (0 : ℝ) ≤ ((n + 1 : ℝ)⁻¹) := inv_nonneg.mpr (by positivity)
    exact hsum.smul (Complex.nonneg_iff.mpr ⟨hnn, rfl⟩)
  sum_effect := by
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp only [POVM.sum_effect, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hne : ((n + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hmul : (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) = 1 := by
      rw [Complex.ofReal_inv]
      have hc : ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, inv_mul_cancel₀ hne]
    rw [hmul, one_smul]

/-- Measuring a density matrix with `avgPOVM` is the uniform mixture of the individual POVMs. -/
private theorem measureDensity_avgPOVM {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (n : ℕ) (M : Fin (n + 1) → POVM A ι) (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ) :
    (avgPOVM n M).measureDensity ρ hρ =
      (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => (M i).measureDensity ρ hρ := by
  ext a
  rw [POVM.measureDensity_apply, PMF.bind_apply, tsum_fintype]
  have hprob : (avgPOVM n M).densityProb ρ a =
      ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), (M i).densityProb ρ a := by
    simp only [POVM.densityProb, avgPOVM, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Finset.sum_mul, Matrix.trace_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum]
  rw [hprob, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (inv_nonneg.mpr (by positivity)) ((M i).densityProb_nonneg hρ.posSemidef a))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PMF.uniformOfFintype_apply, POVM.measureDensity_apply, Fintype.card_fin,
    ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
    ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]

/-- Every quantum device program `prog` followed by a finite classical postprocessor `post : α → B`
is realized by a `POVM B ((Fin m → Bool) × Unit)` on the initial `DeviceState`. -/
theorem exists_povm_of_runWith {m : ℕ} {α B : Type} [Fintype B]
    (prog : WordOracleComp DeviceOp α) (post : α → B) :
    ∃ M : POVM B ((Fin m → Bool) × Unit),
      ∀ st : DeviceState m Unit Unit,
        (ProbOracleComp.runWith (qHandler m) prog st).map (post ∘ Prod.fst) =
          M.measureDensity st.density st.isDensityMatrix := by
  classical
  induction prog using ProbOracleComp.induction with
  | pure a =>
    refine ⟨POVM.const (post a), fun st => ?_⟩
    rw [ProbOracleComp.runWith_pure, pmf_map_pure, POVM.measureDensity_const]
    rfl
  | sample_bind n cont ih =>
    choose M hM using ih
    refine ⟨avgPOVM n M, fun st => ?_⟩
    rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind, measureDensity_avgPOVM]
    simp only [ProbComp.eval_unifFin]
    congr 1; funext i
    exact hM i st
  | query_bind q cont ih =>
    rcases q with ⟨op, word⟩
    rcases op with op | e
    · cases op with
      | gate =>
        by_cases hex : ∃ c : PhaseGateCode, encPhaseGateCode c = word
        · obtain ⟨c, rfl⟩ := hex
          obtain ⟨M, hM⟩ := ih []
          let U : unitaryGroup (Fin m → Bool) ℂ :=
            (OracleCircuit.toCircuit m emptyOracle [.gate c]).matrix
          let V : Matrix ((Fin m → Bool) × Unit) ((Fin m → Bool) × Unit) ℂ :=
            U.1 ⊗ₖ (1 : Matrix Unit Unit ℂ)
          have hV : V ∈ unitaryGroup ((Fin m → Bool) × Unit) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff']
            change (U.1 ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ *
              (U.1 ⊗ₖ (1 : Matrix Unit Unit ℂ)) = 1
            have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU, Matrix.one_kronecker_one]
          refine ⟨M.comap V hV, fun st => ?_⟩
          have hstep : (qHandler m) (.inl .gate, encPhaseGateCode c) st =
              PMF.pure ([], st.instruction emptyOracle (.gate c)) := by
            rw [qHandler_eq]
            have hs := congrFun (deviceWordHandler_encode (m := m) (κ := Unit) emptyOracle
              emptyService (DeviceRequest.gate (Operation := Empty) c)) st
            simpa only [DeviceRequest.encode, deviceHandler_gate] using hs
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind,
            hM (st.instruction emptyOracle (.gate c)), DeviceState.instruction_eq_evolve]
          ext b
          rw [POVM.measureDensity_apply, POVM.measureDensity_apply, POVM.densityProb_comap,
            DeviceState.evolve_density]
        · obtain ⟨M, hM⟩ := ih []
          refine ⟨M, fun st => ?_⟩
          have hstep : (qHandler m) (.inl .gate, word) st = PMF.pure ([], st) := by
            rw [qHandler_eq]
            apply deviceWordHandler_of_invalid
            cases hq : (DeviceRequest.codec m Empty).decodeQuery (.inl .gate, word) with
            | none => rfl
            | some req =>
              exfalso
              have heq := ((DeviceRequest.codec m Empty).decodeQuery_eq_some_iff _ _).mp hq
              rw [DeviceRequest.codec_encodeQuery] at heq
              cases req with
              | gate c => exact hex ⟨c, congrArg Prod.snd heq⟩
              | query => simp [DeviceRequest.encode] at heq
              | measure _ => simp [DeviceRequest.encode] at heq
              | service e _ => exact e.elim
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind, hM]
      | query =>
        obtain ⟨M, hM⟩ := ih []
        refine ⟨M, fun st => ?_⟩
        have hstep : (qHandler m) (.inl .query, word) st = PMF.pure ([], st) := by
          by_cases hw : word = []
          · subst hw
            rw [qHandler_eq]
            have hs := congrFun (deviceWordHandler_encode (m := m) (κ := Unit) emptyOracle
              emptyService (DeviceRequest.query (m := m) (Operation := Empty))) st
            simpa only [DeviceRequest.encode, deviceHandler_query,
              DeviceState.instruction_emptyOracle_query] using hs
          · rw [qHandler_eq]
            apply deviceWordHandler_of_invalid
            cases hq : (DeviceRequest.codec m Empty).decodeQuery (.inl .query, word) with
            | none => rfl
            | some req =>
              exfalso
              have heq := ((DeviceRequest.codec m Empty).decodeQuery_eq_some_iff _ _).mp hq
              rw [DeviceRequest.codec_encodeQuery] at heq
              cases req with
              | gate _ => simp [DeviceRequest.encode] at heq
              | query => exact hw (congrArg Prod.snd heq).symm
              | measure _ => simp [DeviceRequest.encode] at heq
              | service e _ => exact e.elim
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind, hM]
      | measure =>
        by_cases hex : ∃ wire : Fin m, encUnary wire.val = word
        · obtain ⟨wire, rfl⟩ := hex
          obtain ⟨Mfalse, hMfalse⟩ := ih [false]
          obtain ⟨Mtrue, hMtrue⟩ := ih [true]
          let Mbool : Bool → POVM B ((Fin m → Bool) × Unit) := fun b => if b then Mtrue else Mfalse
          let read : (Fin m → Bool) → Bool := fun x => x wire
          refine ⟨POVM.afterRead (read ∘ Prod.fst) Mbool, fun st => ?_⟩
          have hstep : (qHandler m) (.inl .measure, encUnary wire.val) st =
              (st.measure read).map (fun p => ([p.1], p.2)) := by
            rw [qHandler_eq]
            have hs := congrFun (deviceWordHandler_encode (m := m) (κ := Unit) emptyOracle
              emptyService (DeviceRequest.measure (Operation := Empty) wire)) st
            simpa only [DeviceRequest.encode, deviceHandler_measure] using hs
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.bind_map,
            PMF.map_bind, POVM.measureDensity_afterRead]
          change (st.measure read).bind (fun p =>
            (ProbOracleComp.runWith (qHandler m) (cont [p.1]) p.2).map (post ∘ Prod.fst)) = _
          rw [DeviceState.measure_bind read st (fun y st' =>
            (ProbOracleComp.runWith (qHandler m) (cont [y]) st').map (post ∘ Prod.fst))]
          congr 1; funext y hy
          cases y
          · exact hMfalse _
          · exact hMtrue _
        · obtain ⟨M, hM⟩ := ih []
          refine ⟨M, fun st => ?_⟩
          have hstep : (qHandler m) (.inl .measure, word) st = PMF.pure ([], st) := by
            rw [qHandler_eq]
            apply deviceWordHandler_of_invalid
            cases hq : (DeviceRequest.codec m Empty).decodeQuery (.inl .measure, word) with
            | none => rfl
            | some req =>
              exfalso
              have heq := ((DeviceRequest.codec m Empty).decodeQuery_eq_some_iff _ _).mp hq
              rw [DeviceRequest.codec_encodeQuery] at heq
              cases req with
              | gate _ => simp [DeviceRequest.encode] at heq
              | query => simp [DeviceRequest.encode] at heq
              | measure w => exact hex ⟨w, congrArg Prod.snd heq⟩
              | service e _ => exact e.elim
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind, hM]
    · exact e.elim

/-! ### POVM Pullback of `S.dec` onto Fixed-Width `Q_cap` Registers -/

/-- Pull back a `QuantumInputQPT` algorithm `D` on `(sk, q_ct)` along `embedPrefix` to a
three-outcome `POVM (Option Bool) (Fin Q_cap → Bool)` distinguishing outputs `[false]`, `[true]`,
and everything else. -/
theorem exists_decPOVM (D : QuantumInputQPT) (sk : List Bool) {q_ct Q_cap : ℕ}
    (hq : q_ct ≤ Q_cap) :
    ∃ E : POVM (Option Bool) (Fin Q_cap → Bool),
      ∀ ct : QuantumState q_ct, ∀ b : Bool,
        E.densityProb (ct.embedPrefix hq).density (some b) =
          (((D.eval sk ct).map fun w => decide (w = [b])) true).toReal := by
  let W := D.width sk.length q_ct
  have hqw : q_ct ≤ W := D.inWidth_le sk.length q_ct
  let post (w : List Bool) : Option Bool :=
    if w = [false] then some false else if w = [true] then some true else none
  obtain ⟨M, hM⟩ := exists_povm_of_runWith (m := W) (D.program (sk, q_ct)) post
  -- Isometry `V : (Fin q_ct → Bool) → ((Fin W → Bool) × Unit)` appending `|0^{W - q_ct}⟩`.
  let V : Matrix ((Fin W → Bool) × Unit) (Fin q_ct → Bool) ℂ :=
    Matrix.of fun p x =>
      if (QuantumState.splitPrefix hqw p.1).1 = x ∧
         (QuantumState.splitPrefix hqw p.1).2 = (fun _ => false) then 1 else 0
  have hV_iso : Vᴴ * V = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm (p : (Fin W → Bool) × Unit) :
        Vᴴ x p * V p y =
          if (QuantumState.splitPrefix hqw p.1).1 = x ∧
             (QuantumState.splitPrefix hqw p.1).1 = y ∧
             (QuantumState.splitPrefix hqw p.1).2 = (fun _ => false) then (1 : ℂ) else 0 := by
      simp only [Matrix.conjTranspose_apply, V, Matrix.of_apply]
      by_cases hx : (QuantumState.splitPrefix hqw p.1).1 = x ∧
          (QuantumState.splitPrefix hqw p.1).2 = (fun _ => false) <;>
        by_cases hy : (QuantumState.splitPrefix hqw p.1).1 = y ∧
          (QuantumState.splitPrefix hqw p.1).2 = (fun _ => false) <;>
        simp [hx, hy]
    simp_rw [hterm]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      let p0 : (Fin W → Bool) × Unit :=
        ((QuantumState.splitPrefix hqw).symm (x, fun _ => false), ())
      rw [Finset.sum_eq_single p0]
      · simp [p0]
      · intro p _ hp
        have hne : ¬ ((QuantumState.splitPrefix hqw p.1).1 = x ∧
            (QuantumState.splitPrefix hqw p.1).2 = (fun _ => false)) := by
          rintro ⟨h1, h2⟩
          apply hp
          refine Prod.ext ?_ rfl
          apply (QuantumState.splitPrefix hqw).injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext h1 h2
        simp [hne]
      · simp
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => ?_
      have : ¬ ((QuantumState.splitPrefix hqw p.1).1 = x ∧
          (QuantumState.splitPrefix hqw p.1).1 = y ∧
          (QuantumState.splitPrefix hqw p.1).2 = (fun _ => false)) := fun ⟨h1, h2, _⟩ =>
        hxy (h1.symm.trans h2)
      simp [this]
  have htoDev (ct : QuantumState q_ct) :
      (ct.toDevice hqw).density = V * ct.density * Vᴴ := by
    ext p q
    rw [QuantumState.toDevice_density, QuantumState.embedPrefix_density, Matrix.reindex_apply,
      Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      QuantumState.zero_density, pureState_apply, ket_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    let xp := (QuantumState.splitPrefix hqw p.1).1
    let xq := (QuantumState.splitPrefix hqw q.1).1
    rw [Finset.sum_eq_single xp]
    · rw [Finset.sum_eq_single xq]
      · simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, xp, xq, true_and]
        by_cases hp : (QuantumState.splitPrefix hqw p.1).2 = fun _ => false <;>
          by_cases hq' : (QuantumState.splitPrefix hqw q.1).2 = fun _ => false <;>
          simp [hp, hq']
      · intro y _ hy
        simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply]
        have : ¬ ((QuantumState.splitPrefix hqw q.1).1 = y ∧
            (QuantumState.splitPrefix hqw q.1).2 = fun _ => false) := fun h => hy h.1.symm
        simp [this]
      · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [V, Matrix.of_apply]
      have : ¬ ((QuantumState.splitPrefix hqw p.1).1 = x ∧
          (QuantumState.splitPrefix hqw p.1).2 = fun _ => false) := fun h => hx h.1.symm
      simp [this]
    · simp
  let F : POVM (Option Bool) (Fin q_ct → Bool) :=
    { effect := fun a => Vᴴ * M.effect a * V
      posSemidef := fun a => (M.posSemidef a).conjTranspose_mul_mul_same V
      sum_effect := by
        calc (∑ a : Option Bool, Vᴴ * M.effect a * V)
            = (∑ a : Option Bool, Vᴴ * M.effect a) * V := (Matrix.sum_mul _ _ _).symm
          _ = Vᴴ * (∑ a : Option Bool, M.effect a) * V := by rw [← Matrix.mul_sum]
          _ = 1 := by rw [M.sum_effect, Matrix.mul_one, hV_iso] }
  let E : POVM (Option Bool) (Fin Q_cap → Bool) :=
    { effect := fun a =>
        (F.effect a ⊗ₖ (1 : Matrix (Fin (Q_cap - q_ct) → Bool) (Fin (Q_cap - q_ct) →
          Bool) ℂ)).submatrix
          (QuantumState.splitPrefix hq) (QuantumState.splitPrefix hq)
      posSemidef := fun a => ((F.posSemidef a).kronecker Matrix.PosSemidef.one).submatrix _
      sum_effect := by
        ext u v
        simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        rw [← Finset.sum_mul, ← Matrix.sum_apply, F.sum_effect, Matrix.one_apply]
        by_cases huv : u = v
        · subst huv; simp
        · have hne : QuantumState.splitPrefix hq u ≠ QuantumState.splitPrefix hq v :=
            fun h => huv ((QuantumState.splitPrefix hq).injective h)
          by_cases h1 : (QuantumState.splitPrefix hq u).1 = (QuantumState.splitPrefix hq v).1
          · have h2 : (QuantumState.splitPrefix hq u).2 ≠ (QuantumState.splitPrefix hq v).2 :=
              fun h2 => hne (Prod.ext h1 h2)
            simp [huv, h2]
          · simp [huv, h1] }
  refine ⟨E, fun ct b => ?_⟩
  have htrE : (E.effect (some b) * (ct.embedPrefix hq).density).trace =
      (F.effect (some b) * ct.density).trace := by
    have hmul : E.effect (some b) * (ct.embedPrefix hq).density =
        ((F.effect (some b) * ct.density) ⊗ₖ
          ((1 : Matrix (Fin (Q_cap - q_ct) → Bool) _ ℂ) *
            (QuantumState.zero (Q_cap - q_ct)).density)).submatrix
          (QuantumState.splitPrefix hq) (QuantumState.splitPrefix hq) := by
      rw [QuantumState.embedPrefix_density, Matrix.reindex_apply, Equiv.symm_symm]
      ext u v
      simp only [E, Matrix.mul_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp (QuantumState.splitPrefix hq).symm]
      simp only [Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hmul, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp (QuantumState.splitPrefix hq).symm]
    simp only [Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum]
    have hz : ∑ y : Fin (Q_cap - q_ct) → Bool, (QuantumState.zero (Q_cap - q_ct)).density y y = 1 :=
      (QuantumState.zero (Q_cap - q_ct)).isDensityMatrix.trace_eq_one
    rw [hz, mul_one]
  have htrF : (F.effect (some b) * ct.density).trace =
      (M.effect (some b) * (ct.toDevice hqw).density).trace := by
    rw [htoDev ct]
    simp only [F, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Vᴴ]
    simp only [Matrix.mul_assoc]
  have hprob_eq : E.densityProb (ct.embedPrefix hq).density (some b) =
      M.densityProb (ct.toDevice hqw).density (some b) := by
    simp only [POVM.densityProb, htrE, htrF]
  rw [hprob_eq]
  have hpmf := congrArg (fun p => p (some b)) (hM (ct.toDevice hqw))
  rw [POVM.measureDensity_apply] at hpmf
  have hnn : 0 ≤ M.densityProb (ct.toDevice hqw).density (some b) :=
    M.densityProb_nonneg (ct.toDevice hqw).isDensityMatrix.posSemidef (some b)
  rw [← ENNReal.toReal_ofReal hnn, ← hpmf]
  congr 1
  rw [QuantumInputQPT.eval_eq, PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun p => ?_
  have hiff : (some b = post p.1) ↔ (true = decide (p.1 = [b])) := by
    cases b <;> dsimp only [post]
    · by_cases h1 : p.1 = [false]
      · simp [h1]
      · by_cases h2 : p.1 = [true] <;> simp [h1, h2]
    · by_cases h1 : p.1 = [false]
      · simp [h1]
      · by_cases h2 : p.1 = [true] <;> simp [h1, h2]
  simp only [Function.comp_apply]
  by_cases h : some b = post p.1
  · simp only [h, hiff.mp h, ↓reduceIte]; rfl
  · simp only [h, mt hiff.mpr h, ↓reduceIte]

/-! ### Tensor-Product Matrix Helpers -/

/-- `K`-fold tensor product of matrices on `Fin Q → Bool`, indexed by `Fin K → Fin Q → Bool`. -/
@[expose] def tensorMatrixTuple {K Q : ℕ}
    (As : Fin K → Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) :
    Matrix (Fin K → Fin Q → Bool) (Fin K → Fin Q → Bool) ℂ :=
  Matrix.of fun u v => ∏ i : Fin K, As i (u i) (v i)

/-- Entry formula for `tensorMatrixTuple`. -/
theorem tensorMatrixTuple_apply {K Q : ℕ}
    (As : Fin K → Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)
    (u v : Fin K → Fin Q → Bool) :
    tensorMatrixTuple As u v = ∏ i : Fin K, As i (u i) (v i) := rfl

/-- Reindex a `Fin K → Fin Q → Bool` matrix onto `Fin (K * Q) → Bool`. -/
@[expose] def reindexTupleEquiv (K Q : ℕ) :
    (Fin (K * Q) → Bool) ≃ (Fin K → Fin Q → Bool) where
  toFun u i j := u ⟨i.val * Q + j.val, by
    calc i.val * Q + j.val < i.val * Q + Q := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * Q := by ring
      _ ≤ K * Q := Nat.mul_le_mul_right Q i.isLt⟩
  invFun f a := f ⟨a.val / Q, by
    by_cases hQ : Q = 0
    · subst hQ; exact Fin.elim0 (by simpa using a)
    · exact Nat.div_lt_of_lt_mul (Nat.mul_comm K Q ▸ a.isLt)⟩
    ⟨a.val % Q, by
      by_cases hQ : Q = 0
      · subst hQ; exact Fin.elim0 (by simpa using a)
      · exact Nat.mod_lt _ (Nat.pos_of_ne_zero hQ)⟩
  left_inv u := by
    funext a
    dsimp only
    congr 1; apply Fin.ext; dsimp
    rw [mul_comm, Nat.div_add_mod]
  right_inv f := by
    funext i j
    dsimp only
    have hQ : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hdiv : (i.val * Q + j.val) / Q = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt j.isLt,
        zero_add]
    have hmod : (i.val * Q + j.val) % Q = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    have hi : (⟨(i.val * Q + j.val) / Q, by
      by_cases hQ0 : Q = 0
      · omega
      · exact Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm Q K]
          calc i.val * Q + j.val < i.val * Q + Q := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * Q := by ring
            _ ≤ K * Q := Nat.mul_le_mul_right Q i.isLt)⟩ : Fin K) = i := Fin.ext hdiv
    have hj : (⟨(i.val * Q + j.val) % Q, by
      by_cases hQ0 : Q = 0
      · omega
      · exact Nat.mod_lt _ (Nat.pos_of_ne_zero hQ0)⟩ : Fin Q) = j := Fin.ext hmod
    rw [hi, hj]

/-- Forward coordinate formula for `reindexTupleEquiv`. -/
theorem reindexTupleEquiv_apply (K Q : ℕ) (u : Fin (K * Q) → Bool) (i : Fin K) (j : Fin Q) :
    reindexTupleEquiv K Q u i j = u ⟨i.val * Q + j.val, by
      calc i.val * Q + j.val < i.val * Q + Q := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * Q := by ring
        _ ≤ K * Q := Nat.mul_le_mul_right Q i.isLt⟩ := rfl

/-- Split a `(K + 1)`-tuple of `Q`-bit strings into head and tail. -/
private def tupleSuccEquiv (K Q : ℕ) :
    (Fin (K + 1) → Fin Q → Bool) ≃ (Fin Q → Bool) × (Fin K → Fin Q → Bool) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by ext <;> simp

/-- The tensor product of PSD matrices is PSD. -/
theorem tensorMatrixTuple_posSemidef {K Q : ℕ}
    (As : Fin K → Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)
    (hAs : ∀ i, (As i).PosSemidef) : (tensorMatrixTuple As).PosSemidef := by
  induction K with
  | zero =>
    have h1 : tensorMatrixTuple As = 1 := by
      ext u v
      have huv : u = v := funext fun i => Fin.elim0 i
      subst huv; simp [tensorMatrixTuple]
    rw [h1]; exact Matrix.PosSemidef.one
  | succ K ih =>
    let e := tupleSuccEquiv K Q
    have hkr : tensorMatrixTuple As =
        (As 0 ⊗ₖ tensorMatrixTuple (fun i : Fin K => As i.succ)).submatrix e e := by
      ext u v
      simp only [tensorMatrixTuple, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, e, tupleSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ]
    rw [hkr]
    exact ((hAs 0).kronecker (ih (fun i => As i.succ) (fun i => hAs i.succ))).submatrix e

/-- Trace of the product of two `tensorMatrixTuple` matrices factors as the product of traces. -/
theorem trace_mul_tensorMatrixTuple {K Q : ℕ}
    (As Bs : Fin K → Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) :
    (tensorMatrixTuple As * tensorMatrixTuple Bs).trace =
      ∏ i : Fin K, (As i * Bs i).trace := by
  induction K with
  | zero =>
    simp [Matrix.trace, Matrix.mul_apply, tensorMatrixTuple]
  | succ K ih =>
    let e := tupleSuccEquiv K Q
    have htr : (tensorMatrixTuple As * tensorMatrixTuple Bs).trace =
        ((As 0 * Bs 0) ⊗ₖ
          (tensorMatrixTuple (fun i : Fin K => As i.succ) *
           tensorMatrixTuple (fun i : Fin K => Bs i.succ))).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorMatrixTuple,
        Matrix.of_apply]
      rw [← Equiv.sum_comp e.symm]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u0 _ => Finset.sum_congr rfl fun u' _ => ?_
      rw [← Equiv.sum_comp e.symm]
      simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.mul_apply,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun v' _ => ?_
      simp only [e, tupleSuccEquiv, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Matrix.of_apply]
      ring
    rw [htr, Matrix.trace_kronecker, ih, Fin.prod_univ_succ]

/-- Sum of `tensorMatrixTuple (fun i => E (m i))` over all `m : Fin K → Bool` factors as the
tensor product of `E false + E true`. -/
theorem sum_tensorMatrixTuple_bool {K Q : ℕ}
    (E : Bool → Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) :
    (∑ m : Fin K → Bool, tensorMatrixTuple (fun i : Fin K => E (m i))) =
      tensorMatrixTuple (fun _ : Fin K => E false + E true) := by
  ext u v
  simp only [Matrix.sum_apply, tensorMatrixTuple, Matrix.of_apply, Matrix.add_apply]
  have hadd (i : Fin K) : E false (u i) (v i) + E true (u i) (v i) =
      ∑ b : Bool, E b (u i) (v i) := by
    rw [Fintype.sum_bool, add_comm]
  simp_rw [hadd]
  rw [Fintype.prod_sum]

/-- Monotonicity of `tensorMatrixTuple` in the Loewner order for PSD matrices `0 ≤ A i ≤ B i`. -/
theorem tensorMatrixTuple_sub_posSemidef {K Q : ℕ}
    (As Bs : Fin K → Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)
    (hA : ∀ i, (As i).PosSemidef) (hB : ∀ i, (Bs i).PosSemidef)
    (hle : ∀ i, (Bs i - As i).PosSemidef) :
    (tensorMatrixTuple Bs - tensorMatrixTuple As).PosSemidef := by
  induction K with
  | zero =>
    have h0 : tensorMatrixTuple Bs - tensorMatrixTuple As = 0 := by
      ext u v; simp [tensorMatrixTuple]
    rw [h0]; exact Matrix.PosSemidef.zero
  | succ K ih =>
    let e := tupleSuccEquiv K Q
    have heq : tensorMatrixTuple Bs - tensorMatrixTuple As =
        (((Bs 0 - As 0) ⊗ₖ tensorMatrixTuple (fun i : Fin K => Bs i.succ)) +
         (As 0 ⊗ₖ (tensorMatrixTuple (fun i : Fin K => Bs i.succ) -
           tensorMatrixTuple (fun i : Fin K => As i.succ)))).submatrix e e := by
      ext u v
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, tensorMatrixTuple, Matrix.of_apply, e, tupleSuccEquiv,
        Equiv.coe_fn_mk, Fin.prod_univ_succ]
      ring
    rw [heq]
    have h1 := (hle 0).kronecker (tensorMatrixTuple_posSemidef _ fun i => hB i.succ)
    have h2 := (hA 0).kronecker (ih _ _ (fun i => hA i.succ) (fun i => hB i.succ)
      (fun i => hle i.succ))
    exact (h1.add h2).submatrix e

/-- `tensorMatrixTuple (fun _ => 1) = 1`. -/
theorem tensorMatrixTuple_one (K Q : ℕ) :
    tensorMatrixTuple (fun _ : Fin K => (1 : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)) = 1 := by
  ext u v
  simp only [tensorMatrixTuple, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i, u i ≠ v i := by
      by_contra h; push Not at h; exact huv (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Elementary square-root linearization: `√x ≤ 1/8 + 2x` for all `x ≥ 0`. -/
theorem sqrt_le_eighth_add_two_mul {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ≤ 1 / 8 + 2 * x := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  have : (1 / 8 + 2 * x) ^ 2 - x = (2 * x - 1 / 8) ^ 2 := by ring
  nlinarith [sq_nonneg (2 * x - 1 / 8)]

/-- Bernoulli product bound: `1 - ∏ i, (1 - a i) ≤ ∑ i, a i` for `a i ∈ [0, 1]`. -/
theorem one_sub_prod_one_sub_le_sum {K : ℕ} (a : Fin K → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    1 - ∏ i : Fin K, (1 - a i) ≤ ∑ i : Fin K, a i := by
  have hprod_le : ∀ {N : ℕ} (b : Fin N → ℝ),
      (∀ i, 0 ≤ b i) → (∀ i, b i ≤ 1) → ∏ i : Fin N, b i ≤ 1 := by
    intro N
    induction N with
    | zero => intro _ _ _; simp
    | succ N ih =>
      intro b hb0 hb1
      rw [Fin.prod_univ_succ]
      have hrest := ih (fun i => b i.succ) (fun i => hb0 i.succ) (fun i => hb1 i.succ)
      have hnn : 0 ≤ ∏ i : Fin N, b i.succ := Finset.prod_nonneg fun i _ => hb0 i.succ
      exact le_trans (mul_le_mul_of_nonneg_right (hb1 0) hnn) (by linarith)
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hrest : ∏ i : Fin K, (1 - a i.succ) ≤ 1 :=
      hprod_le (fun i => 1 - a i.succ)
        (fun i => sub_nonneg.mpr (ha1 i.succ)) (fun i => sub_le_self 1 (ha0 i.succ))
    have hih := ih (fun i => a i.succ) (fun i => ha0 i.succ) (fun i => ha1 i.succ)
    have hmul : a 0 * (∏ i : Fin K, (1 - a i.succ)) ≤ a 0 :=
      mul_le_of_le_one_right (ha0 0) hrest
    linarith

/-- Enumerate all bit strings of length at most `L`. -/
@[expose] def efiBitStringsLe (L : ℕ) : Finset (List Bool) :=
  (Finset.range (L + 1)).biUnion fun n =>
    (Finset.univ : Finset (BitString n)).image List.ofFn

/-- Every bit string of length `≤ L` belongs to `efiBitStringsLe L`. -/
theorem mem_efiBitStringsLe {L : ℕ} {w : List Bool} (hw : w.length ≤ L) :
    w ∈ efiBitStringsLe L := by
  rw [efiBitStringsLe, Finset.mem_biUnion]
  refine ⟨w.length, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ?_⟩
  refine ⟨fun i : Fin w.length => w[i], Finset.mem_univ _, ?_⟩
  exact List.ofFn_getElem

/-- At most `2^(L + 1)` bit strings have length `≤ L`. -/
theorem card_efiBitStringsLe (L : ℕ) : (efiBitStringsLe L).card ≤ 2 ^ (L + 1) := by
  calc (efiBitStringsLe L).card
      ≤ ∑ n ∈ Finset.range (L + 1),
          ((Finset.univ : Finset (BitString n)).image List.ofFn).card := Finset.card_biUnion_le
    _ ≤ ∑ n ∈ Finset.range (L + 1), 2 ^ n := by
        refine Finset.sum_le_sum fun n _ => ?_
        calc ((Finset.univ : Finset (BitString n)).image List.ofFn).card
            ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_image_le
          _ = 2 ^ n := by simp [BitString]
    _ = 2 ^ (L + 1) - 1 := by
        induction L with
        | zero => simp
        | succ L ih =>
          rw [Finset.sum_range_succ, ih]
          have : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
          have : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
          omega
    _ ≤ 2 ^ (L + 1) := Nat.sub_le _ _

/-- Product of real numbers in `[0, 1]` is at most `1`. -/
theorem prod_le_one_of_bounds {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    ∏ i ∈ s, b i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hrest : ∏ i ∈ s, b i ≤ 1 :=
      ih (fun i hi => hb0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    have hnn : 0 ≤ ∏ i ∈ s, b i :=
      Finset.prod_nonneg fun i hi => hb0 i (Finset.mem_insert_of_mem hi)
    exact le_trans (mul_le_mul_of_nonneg_right (hb1 a (Finset.mem_insert_self a s)) hnn)
      (by linarith)

/-- Finite product of `PMF`s on `Fin K → α` without requiring `Finite α`. -/
@[expose] noncomputable def pmfPi {α : Type*} : ∀ {K : ℕ}, (Fin K → PMF α) → PMF (Fin K → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, f => (f 0).bind fun x => (pmfPi (fun i => f i.succ)).map (Fin.cons x)

/-- Base equation for `pmfPi` on `0` coordinates. -/
theorem pmfPi_zero {α : Type*} (f : Fin 0 → PMF α) : pmfPi f = PMF.pure Fin.elim0 := rfl

/-- Recursive step equation for `pmfPi` on `K + 1` coordinates. -/
theorem pmfPi_succ {α : Type*} {K : ℕ} (f : Fin (K + 1) → PMF α) :
    pmfPi f = (f 0).bind fun x => (pmfPi (fun i => f i.succ)).map (Fin.cons x) := rfl

/-- Pointwise mass of `pmfPi` equals the product of coordinate masses. -/
theorem pmfPi_apply {α : Type*} : ∀ {K : ℕ} (f : Fin K → PMF α) (g : Fin K → α),
    pmfPi f g = ∏ i : Fin K, f i (g i)
  | 0, f, g => by
    have hg : g = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hg
    simp [pmfPi]
  | K + 1, f, g => by
    classical
    simp only [pmfPi, PMF.bind_apply, PMF.map_apply, Fin.prod_univ_succ]
    rw [tsum_eq_single (g 0)]
    · rw [tsum_eq_single (fun i : Fin K => g i.succ)]
      · have hcons : Fin.cons (g 0) (fun i : Fin K => g i.succ) = g := by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        simp only [hcons, ↓reduceIte, pmfPi_apply]
      · intro h hne
        have : ¬ (g = Fin.cons (g 0) h) := fun heq => hne (funext fun i => by
          have := congrFun heq i.succ; simpa using this.symm)
        simp [this]
    · intro x hx
      rw [mul_eq_zero]; right
      rw [tsum_eq_zero_iff]
      intro h
      have : ¬ (g = Fin.cons x h) := fun heq => hx (by
        have := congrFun heq 0; simpa using this.symm)
      simp [this]

/-- Appending one independent coordinate on the right (`Fin.snoc`) matches `pmfPi` on `K + 1`. -/
theorem pmfPi_snoc {α : Type*} {K : ℕ} (f : Fin (K + 1) → PMF α) :
    pmfPi f = (pmfPi (fun i : Fin K => f i.castSucc)).bind fun g =>
      (f (Fin.last K)).map fun x => Fin.snoc g x := by
  classical
  ext h
  rw [pmfPi_apply, PMF.bind_apply, Fin.prod_univ_castSucc]
  rw [tsum_eq_single (fun i : Fin K => h i.castSucc)]
  · rw [pmfPi_apply, PMF.map_apply, tsum_eq_single (h (Fin.last K))]
    · have hsn : Fin.snoc (fun i : Fin K => h i.castSucc) (h (Fin.last K)) = h := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      simp only [hsn, ↓reduceIte]
    · intro x hx
      have hne : ¬ (h = Fin.snoc (fun i : Fin K => h i.castSucc) x) := fun heq => hx (by
        have := congrFun heq (Fin.last K); simpa using this.symm)
      simp [hne]
  · intro g hg
    rw [mul_eq_zero]; right
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro x
    have hne : ¬ (h = Fin.snoc g x) := fun heq => hg (funext fun i => by
      have := congrFun heq i.castSucc; simpa using this.symm)
    simp [hne]

/-- `QuantumState` encoding `|m⟩⟨m| ⊗ ⨂_{i < K} cts i` on `K + K * Q` qubits. -/
@[expose] noncomputable def efiState {K Q : ℕ} (m : BitString K) (cts : Fin K → QuantumState Q) :
    QuantumState (K + K * Q) :=
  (QuantumState.basis m).tensor (QuantumState.tensorTuple cts)

/-- Product-state characterization of `efiState`. -/
theorem efiState_eq_tensor {K Q : ℕ} (m : BitString K) (cts : Fin K → QuantumState Q) :
    efiState m cts = (QuantumState.basis m).tensor (QuantumState.tensorTuple cts) := rfl

/-- Density-matrix characterization of `efiState`. -/
theorem efiState_density {K Q : ℕ} (m : BitString K) (cts : Fin K → QuantumState Q) :
    (efiState m cts).density =
      ((QuantumState.basis m).tensor (QuantumState.tensorTuple cts)).density := rfl

/-- Tracing `[outW, M)` out of `(deviceToQuantumState s).toDevice hle` equals tracing `[outW, off)`
out of `deviceToQuantumState s`. -/
theorem traceSuffix_toDevice_eq {outW off M : ℕ}
    (hout : outW ≤ off) (hoff : off ≤ M) (s : DeviceState off Unit Unit) :
    (deviceToQuantumState ((deviceToQuantumState s).toDevice hoff)).traceSuffix (hout.trans hoff) =
      (deviceToQuantumState s).traceSuffix hout := by
  apply QuantumState.ext
  ext u v
  simp only [QuantumState.traceSuffix_density, partialTraceRight_apply, Matrix.reindex_apply,
    Equiv.symm_symm, Matrix.submatrix_apply, deviceToQuantumState_density,
    QuantumState.toDevice_density, QuantumState.embedPrefix_density, Matrix.kroneckerMap_apply,
    QuantumState.zero_density, pureState_apply, ket_apply]
  let ez : (Fin (M - outW) → Bool) ≃ (Fin (off - outW) → Bool) × (Fin (M - off) → Bool) :=
    { toFun := fun z =>
        (fun j => z ⟨j.val, by omega⟩, fun j => z ⟨(off - outW) + j.val, by omega⟩)
      invFun := fun p j =>
        if h : j.val < off - outW then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - (off - outW), by omega⟩
      left_inv := fun z => by
        funext j; by_cases h : j.val < off - outW
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨a, b⟩ => by
        ext j
        · simp [j.isLt]
        · simp only [show ¬ ((off - outW) + j.val < off - outW) by omega, ↓reduceDIte]
          exact congrArg b (Fin.ext (by dsimp; omega)) }
  rw [← Equiv.sum_comp ez.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z1 _ => ?_
  have hpref (x : Fin outW → Bool) (z2 : Fin (M - off) → Bool) :
      (QuantumState.splitPrefix hoff
        ((QuantumState.splitPrefix (hout.trans hoff)).symm (x, ez.symm (z1, z2)))).1 =
      (QuantumState.splitPrefix hout).symm (x, z1) := by
    funext i
    simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
      Equiv.coe_fn_symm_mk, ez, Fin.val_castLE]
    by_cases hi : i.val < outW
    · simp [hi]
    · simp only [hi, show i.val - outW < off - outW by omega, ↓reduceDIte]
  have hsuf (x : Fin outW → Bool) (z2 : Fin (M - off) → Bool) :
      (QuantumState.splitPrefix hoff
        ((QuantumState.splitPrefix (hout.trans hoff)).symm (x, ez.symm (z1, z2)))).2 = z2 := by
    funext j
    simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
      Equiv.coe_fn_symm_mk, ez,
      show ¬ (off + j.val < outW) by omega, show ¬ (off + j.val - outW < off - outW) by omega,
      ↓reduceDIte]
    exact congrArg z2 (Fin.ext (by dsimp; omega))
  simp_rw [hpref, hsuf]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro z2 _ hz2; simp [hz2]
  · simp

/-- Embedding a `DeviceState off` into `M` qubits factors as `productDevice` at offset `off` with
`zeroDevice w_e` on `[off, off + w_e)`. -/
theorem toDevice_eq_productDevice_zero {off w_e M : ℕ}
    (hfit : off + w_e ≤ M) (s : DeviceState off Unit Unit) :
    (deviceToQuantumState s).toDevice (by omega : off ≤ M) =
      productDevice (off := off) hfit (zeroDevice w_e)
        ((deviceToQuantumState s).embedPrefix (by omega : off ≤ M - w_e)) := by
  apply DeviceState.ext
  · ext p q
    simp only [QuantumState.toDevice_density, QuantumState.embedPrefix_density,
      productDevice_density, deviceToQuantumState_density, zeroDevice_density,
      QuantumState.zero_density, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, pureState_apply, ket_apply]
    have h1 (u : Fin M → Bool) :
        (QuantumState.splitPrefix (by omega : off ≤ M) u).1 =
        (QuantumState.splitPrefix (by omega : off ≤ M - w_e) (splitBlock hfit u).2).1 := by
      funext i
      simp only [QuantumState.splitPrefix_apply,
        splitBlock_apply, Fin.val_castLE,
        show i.val < off from i.isLt, ↓reduceIte]
      exact congrArg u (Fin.ext rfl)
    have h2 (u : Fin M → Bool) :
        ((QuantumState.splitPrefix (by omega : off ≤ M) u).2 = fun _ => false) ↔
        ((splitBlock hfit u).1 = (fun _ => false) ∧
         (QuantumState.splitPrefix (by omega : off ≤ M - w_e) (splitBlock hfit u).2).2 =
           fun _ => false) := by
      constructor
      · intro h
        refine ⟨funext fun j => ?_, funext fun j => ?_⟩
        · have hj := congrFun h ⟨j.val, by omega⟩
          simp only [QuantumState.splitPrefix_apply, splitBlock_apply] at hj ⊢
          exact hj
        · have hj := congrFun h ⟨w_e + j.val, by omega⟩
          simp only [QuantumState.splitPrefix_apply, splitBlock_apply,
            show ¬ (off + j.val < off) by omega, ↓reduceIte] at hj ⊢
          convert hj using 2; exact Fin.ext (by dsimp; omega)
      · rintro ⟨ha, hb⟩; funext j
        simp only [QuantumState.splitPrefix_apply]
        by_cases hj : j.val < w_e
        · have := congrFun ha ⟨j.val, hj⟩
          simpa only [splitBlock_apply, Equiv.coe_fn_mk] using this
        · have := congrFun hb ⟨j.val - w_e, by omega⟩
          simp only [QuantumState.splitPrefix_apply, splitBlock_apply,
            show ¬ (off + (j.val - w_e) < off) by omega, ↓reduceIte] at this
          convert this using 2; exact Fin.ext (by dsimp; omega)
    rw [h1 p.1, h1 q.1]
    by_cases hp : (QuantumState.splitPrefix (by omega : off ≤ M) p.1).2 = fun _ => false
    · have hp' := (h2 p.1).mp hp
      by_cases hq : (QuantumState.splitPrefix (by omega : off ≤ M) q.1).2 = fun _ => false
      · have hq' := (h2 q.1).mp hq
        simp [hp, hq, hp'.1, hp'.2, hq'.1, hq'.2]
      · have hq' := mt (h2 q.1).mpr hq
        by_cases hqa : (splitBlock hfit q.1).1 = fun _ => false
        · have hqb : (QuantumState.splitPrefix (by omega : off ≤ M - w_e)
              (splitBlock hfit q.1).2).2 ≠ fun _ => false := fun hb => hq' ⟨hqa, hb⟩
          simp [hp, hq, hqb]
        · simp [hp, hq, hqa]
    · have hp' := mt (h2 p.1).mpr hp
      by_cases hpa : (splitBlock hfit p.1).1 = fun _ => false
      · have hpb : (QuantumState.splitPrefix (by omega : off ≤ M - w_e)
            (splitBlock hfit p.1).2).2 ≠ fun _ => false := fun hb => hp' ⟨hpa, hb⟩
        simp [hp, hpb]
      · simp [hp, hpa]
  · rfl

/-- A swap whose two blocks lie inside `[0, off')` commutes with `toDevice` into `M ≥ off'`. -/
theorem permDevice_swap_toDevice {slot off w_e q_ct off' M : ℕ}
    (hslot_off : slot + q_ct ≤ off) (hq_w : q_ct ≤ w_e)
    (hoff_we : off + w_e ≤ off') (hoff' : off' ≤ M)
    (s_pre : DeviceState off Unit Unit) (s_e : DeviceState w_e Unit Unit) :
    let hdisj : slot + q_ct ≤ off ∨ off + q_ct ≤ slot := Or.inl hslot_off
    let swM := blockSwapEquiv (m := M) slot off q_ct (by omega) (by omega) hdisj
    let swS := blockSwapEquiv (m := off') slot off q_ct (by omega) (by omega) hdisj
    let sSmall : DeviceState off' Unit Unit :=
      permDevice swS (productDevice (off := off) hoff_we s_e
        ((deviceToQuantumState s_pre).embedPrefix (by omega : off ≤ off' - w_e)))
    permDevice swM (productDevice (off := off) (by omega : off + w_e ≤ M) s_e
      ((deviceToQuantumState s_pre).embedPrefix (by omega : off ≤ M - w_e))) =
    (deviceToQuantumState sSmall).toDevice hoff' := by
  intro hdisj swM swS sSmall
  apply DeviceState.ext
  · ext p q
    simp only [permDevice_density, sSmall, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, productDevice_density, deviceToQuantumState_density,
      Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      QuantumState.zero_density, pureState_apply, ket_apply]
    have hsw_lt (a : Fin off') :
        swM ⟨a.val, lt_of_lt_of_le a.isLt hoff'⟩ =
          ⟨(swS a).val, lt_of_lt_of_le (swS a).isLt hoff'⟩ := by
      simp only [swM, swS, blockSwapEquiv_apply]
      split_ifs <;> rfl
    have hsw_ge (a : Fin M) (ha : off' ≤ a.val) : swM a = a := by
      have hn1 : ¬ (slot ≤ a.val ∧ a.val < slot + q_ct) := by omega
      have hn2 : ¬ (off ≤ a.val ∧ a.val < off + q_ct) := by omega
      simp only [swM, blockSwapEquiv_apply, hn1, hn2, ↓reduceDIte]
    have h_e (u : Fin M → Bool) :
        (splitBlock (by omega : off + w_e ≤ M) (u ∘ swM)).1 =
        (splitBlock hoff_we ((QuantumState.splitPrefix hoff' u).1 ∘ swS)).1 := by
      funext i
      simp only [splitBlock_apply, QuantumState.splitPrefix_apply,
        Function.comp_apply]
      have h1 := hsw_lt ⟨off + i.val, by omega⟩
      exact congrArg u h1
    have h_pre (u : Fin M → Bool) :
        (QuantumState.splitPrefix (by omega : off ≤ M - w_e)
          (splitBlock (by omega : off + w_e ≤ M) (u ∘ swM)).2).1 =
        (QuantumState.splitPrefix (by omega : off ≤ off' - w_e)
          (splitBlock hoff_we ((QuantumState.splitPrefix hoff' u).1 ∘ swS)).2).1 := by
      funext i
      simp only [QuantumState.splitPrefix_apply, splitBlock_apply,
        Function.comp_apply,
        Fin.val_castLE, show i.val < off from i.isLt, ↓reduceIte]
      have h1 := hsw_lt ⟨i.val, by omega⟩
      exact congrArg u h1
    have h_zero (u : Fin M → Bool) :
        ((QuantumState.splitPrefix (by omega : off ≤ M - w_e)
            (splitBlock (by omega : off + w_e ≤ M) (u ∘ swM)).2).2 = fun _ => false) ↔
        ((QuantumState.splitPrefix (by omega : off ≤ off' - w_e)
            (splitBlock hoff_we ((QuantumState.splitPrefix hoff' u).1 ∘ swS)).2).2 =
            (fun _ => false) ∧
         (QuantumState.splitPrefix hoff' u).2 = fun _ => false) := by
      constructor
      · intro h
        refine ⟨funext fun j => ?_, funext fun j => ?_⟩
        · have hj := congrFun h ⟨j.val, by omega⟩
          simp only [QuantumState.splitPrefix_apply,
            splitBlock_apply, Function.comp_apply,
            show ¬ (off + j.val < off) by omega, ↓reduceIte] at hj ⊢
          have h1 := hsw_lt ⟨off + j.val + w_e, by omega⟩
          convert hj using 2
          exact (Fin.ext (by simp [h1])).symm
        · have hj := congrFun h ⟨off' - (off + w_e) + j.val, by omega⟩
          simp only [QuantumState.splitPrefix_apply,
            splitBlock_apply, Function.comp_apply,
            show ¬ (off + (off' - (off + w_e) + j.val) < off) by omega, ↓reduceIte] at hj ⊢
          have hge : off' ≤ off + (off' - (off + w_e) + j.val) + w_e := by omega
          rw [hsw_ge _ hge] at hj
          convert hj using 2; exact Fin.ext (by dsimp; omega)
      · rintro ⟨ha, hb⟩; funext j
        simp only [QuantumState.splitPrefix_apply, splitBlock_apply,
          Function.comp_apply,
          show ¬ (off + j.val < off) by omega, ↓reduceIte]
        by_cases hj : off + j.val + w_e < off'
        · have := congrFun ha ⟨j.val, by omega⟩
          simp only [QuantumState.splitPrefix_apply, splitBlock_apply,
            Function.comp_apply,
            show ¬ (off + j.val < off) by omega, ↓reduceIte] at this
          have h1 := hsw_lt ⟨off + j.val + w_e, hj⟩
          convert this using 2
          exact Fin.ext (by simp [h1])
        · have hge : off' ≤ off + j.val + w_e := by omega
          rw [hsw_ge _ hge]
          have := congrFun hb ⟨off + j.val + w_e - off', by omega⟩
          simp only [QuantumState.splitPrefix_apply] at this
          convert this using 2; exact Fin.ext (by dsimp; omega)
    rw [h_e p.1, h_e q.1, h_pre p.1, h_pre q.1]
    by_cases hp : (QuantumState.splitPrefix (by omega : off ≤ M - w_e)
        (splitBlock (by omega : off + w_e ≤ M) (p.1 ∘ swM)).2).2 = fun _ => false
    · have hp' := (h_zero p.1).mp hp
      by_cases hq : (QuantumState.splitPrefix (by omega : off ≤ M - w_e)
          (splitBlock (by omega : off + w_e ≤ M) (q.1 ∘ swM)).2).2 = fun _ => false
      · have hq' := (h_zero q.1).mp hq
        simp [hp, hq, hp'.1, hp'.2, hq'.1, hq'.2]
      · have hq' := mt (h_zero q.1).mpr hq
        by_cases hqa : (QuantumState.splitPrefix (by omega : off ≤ off' - w_e)
            (splitBlock hoff_we ((QuantumState.splitPrefix hoff' q.1).1 ∘ swS)).2).2 =
            fun _ => false
        · have hqb : (QuantumState.splitPrefix hoff' q.1).2 ≠ fun _ => false :=
            fun hb => hq' ⟨hqa, hb⟩
          simp [hp, hq, hqb]
        · simp [hp, hq, hqa]
    · have hp' := mt (h_zero p.1).mpr hp
      by_cases hpa : (QuantumState.splitPrefix (by omega : off ≤ off' - w_e)
          (splitBlock hoff_we ((QuantumState.splitPrefix hoff' p.1).1 ∘ swS)).2).2 =
          fun _ => false
      · have hpb : (QuantumState.splitPrefix hoff' p.1).2 ≠ fun _ => false :=
          fun hb => hp' ⟨hpa, hb⟩
        simp [hp, hpb]
      · simp [hp, hpa]
  · rfl

end Papers.arxiv_2506_19542
