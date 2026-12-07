module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Rahimi, Babak H. Khalaj, Mohammad Ali
   Maddah-Ali, "\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted
   Party", arXiv:2505.17623, https://arxiv.org/abs/2505.17623. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17623.Algorithm1Protocol
public import Papers.arxiv_2505_17623.ReLUProtocol
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
# Padding & IO Adaptation Helpers for Modular Neural-Network Verification (Section 3.3)

Formalizes power-of-two zero-padding (`padMatrix`) preserving fixed-point arithmetic and ReLU
semantics, plus plain-model reduction statement/witness adaptation helpers (`netMapIO`,
`netMapIO_complete`) used by `NetworkProtocol.lean`.
-/

public section

namespace Papers.arxiv_2505_17623

open Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Power-of-Two Zero-Padding Preserving Fixed-Point & ReLU Semantics -/

/-- Zero-pad an arbitrary `(n × k)` integer matrix to a power-of-two
`(2 ^ Nat.clog 2 n) × (2 ^ Nat.clog 2 k)` matrix (`main.tex:334-345`). -/
@[expose] def padMatrix {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℤ) :
    Matrix (Fin (2 ^ Nat.clog 2 n)) (Fin (2 ^ Nat.clog 2 k)) ℤ :=
  Matrix.of fun i j =>
    if hi : i.val < n then
      if hj : j.val < k then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Entries inside the unpadded domain agree with the original matrix. -/
theorem padMatrix_apply_lt {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℤ) (i : Fin n) (j : Fin k) :
    padMatrix M ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by decide : 1 < 2) n)⟩
      ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_pow_clog (by decide : 1 < 2) k)⟩ = M i j := by
  simp [padMatrix, i.isLt, j.isLt]

/-- `padMatrix` is injective. -/
theorem padMatrix_inj {n k : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin k) ℤ}
    (h : padMatrix M₁ = padMatrix M₂) : M₁ = M₂ := by
  ext i j
  have hij := congrArg (fun M => M
    ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by decide : 1 < 2) n)⟩
    ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_pow_clog (by decide : 1 < 2) k)⟩) h
  simpa only [padMatrix_apply_lt] using hij

/-- Zero-padding commutes with integer matrix multiplication. -/
theorem padMatrix_mul {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (B : Matrix (Fin m) (Fin k) ℤ) :
    padMatrix (A * B) = padMatrix A * padMatrix B := by
  ext i j
  simp only [padMatrix, Matrix.of_apply, Matrix.mul_apply]
  by_cases hi : i.val < n <;> by_cases hj : j.val < k
  · simp only [hi, hj, ↓reduceDIte]
    let e : Fin m ↪ Fin (2 ^ Nat.clog 2 m) :=
      ⟨Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) m),
        fun a b hab => Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val hab)⟩
    have hsub : Finset.univ.map e ⊆ Finset.univ := Finset.subset_univ _
    have hzero : ∀ l ∈ (Finset.univ : Finset (Fin (2 ^ Nat.clog 2 m))),
        l ∉ Finset.univ.map e →
        (if hl : l.val < m then A ⟨i.val, hi⟩ ⟨l.val, hl⟩ else 0) *
          (if hl : l.val < m then B ⟨l.val, hl⟩ ⟨j.val, hj⟩ else 0) = 0 := by
      intro l _ hl_not
      by_cases hl : l.val < m
      · exfalso
        exact hl_not (Finset.mem_map.mpr ⟨⟨l.val, hl⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      · simp [hl]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hel : (e l).val = l.val := rfl
    simp only [hel, l.isLt, ↓reduceDIte, Fin.eta]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

/-- Fixed-point rounding fixes `0` whenever `1 ≤ s`. -/
theorem roundOp_zero {s : ℕ} (hs : 1 ≤ s) : roundOp s 0 = 0 := by
  rw [roundOp_eq_ediv, zero_add]
  have hlt : (2 : ℤ) ^ (s - 1) < (2 : ℤ) ^ s := pow_lt_pow_right₀ (by decide) (by omega)
  exact Int.ediv_eq_zero_of_lt (by positivity) hlt

/-- Zero-padding commutes with `matrixRoundOp s` (`1 ≤ s`). -/
theorem padMatrix_roundOp {n k s : ℕ} (hs : 1 ≤ s) (M : Matrix (Fin n) (Fin k) ℤ) :
    padMatrix (matrixRoundOp s M) = matrixRoundOp s (padMatrix M) := by
  ext i j
  simp only [padMatrix, matrixRoundOp_entry, Matrix.of_apply]
  by_cases hi : i.val < n <;> by_cases hj : j.val < k <;> simp [hi, hj, roundOp_zero hs]

/-- Zero-padding commutes with `matrixReLU`. -/
theorem padMatrix_relu {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℤ) :
    padMatrix (matrixReLU M) = matrixReLU (padMatrix M) := by
  ext i j
  simp only [padMatrix, matrixReLU_apply, Matrix.of_apply]
  by_cases hi : i.val < n <;> by_cases hj : j.val < k <;> simp [hi, hj, intReLU_def]

/-- `0` is a valid fixed-point number in any `(t, s)` format. -/
theorem isFixedPoint_zero (t s : ℕ) : IsFixedPoint t s 0 :=
  ⟨neg_nonpos.mpr (by positivity), by positivity⟩

/-- `0` lies in the symmetric residue set for every modulus `p`. -/
theorem zero_mem_symmetricResidueSet (p : ℕ) : (0 : ℤ) ∈ symmetricResidueSet p := by
  rw [mem_symmetricResidueSet_iff]
  omega

/-- Zero-padding preserves entrywise `IsFixedPoint t s`. -/
theorem isFixedPoint_padMatrix {t s n k : ℕ} {M : Matrix (Fin n) (Fin k) ℤ}
    (h : ∀ i j, IsFixedPoint t s (M i j)) :
    ∀ i j, IsFixedPoint t s (padMatrix M i j) := by
  intro i j
  dsimp only [padMatrix, Matrix.of_apply]
  split_ifs with hi hj
  · exact h ⟨i.val, hi⟩ ⟨j.val, hj⟩
  · exact isFixedPoint_zero t s
  · exact isFixedPoint_zero t s

/-- Zero-padding preserves entrywise membership in `symmetricResidueSet p`. -/
theorem padMatrix_mem_symmetricResidueSet {p n k : ℕ} {M : Matrix (Fin n) (Fin k) ℤ}
    (h : ∀ i j, M i j ∈ symmetricResidueSet p) :
    ∀ i j, padMatrix M i j ∈ symmetricResidueSet p := by
  intro i j
  dsimp only [padMatrix, Matrix.of_apply]
  split_ifs with hi hj
  · exact h ⟨i.val, hi⟩ ⟨j.val, hj⟩
  · exact zero_mem_symmetricResidueSet p
  · exact zero_mem_symmetricResidueSet p

/-- Zero-padding preserves entrywise `|M i j| < 2^r`. -/
theorem padMatrix_abs_lt {r n k : ℕ} {M : Matrix (Fin n) (Fin k) ℤ}
    (h : ∀ i j, |M i j| < (2 : ℤ) ^ r) :
    ∀ i j, |padMatrix M i j| < (2 : ℤ) ^ r := by
  intro i j
  dsimp only [padMatrix, Matrix.of_apply]
  split_ifs with hi hj
  · exact h ⟨i.val, hi⟩ ⟨j.val, hj⟩
  · simp
  · simp

/-! ### Statement/Witness Adaptation Helpers for Reductions -/

/-- Map output types across a `ProverStrategy`. -/
@[expose] def netProverStrategyMap {ιP : Type} {oP : Cslib.OracleSpec ιP} {α β : Type}
    (f : α → β) :
    ∀ (s : Spec), ProverStrategy (Cslib.ProbOracleComp oP) s α →
      ProverStrategy (Cslib.ProbOracleComp oP) s β
  | [], a => f a
  | .prover _ _ :: s, st =>
    Bind.bind (m := Cslib.ProbOracleComp oP) st fun p =>
      pure (p.1, netProverStrategyMap f s p.2)
  | .verifier _ :: s, st =>
    fun c => Bind.bind (m := Cslib.ProbOracleComp oP) (st c) fun st' =>
      pure (netProverStrategyMap f s st')

private theorem runStrategy_netProverStrategyMap {ιP : Type} {oP : Cslib.OracleSpec ιP}
    {s : Spec} {α β : Type}
    (smp : Spec.PerChallenge Cslib.ProbComp s)
    (st : ProverStrategy (Cslib.ProbOracleComp oP) s α) (f : α → β) :
    runStrategy s smp (netProverStrategyMap f s st) =
      (fun r => (r.1, f r.2)) <$> runStrategy s smp st := by
  induction s generalizing α β with
  | nil => simp [netProverStrategyMap, runStrategy]
  | cons r s ih =>
    cases r with
    | prover M I =>
      simp only [netProverStrategyMap, runStrategy, bind_assoc, pure_bind, map_eq_bind_pure_comp]
      congr 1; funext p
      rw [ih]; simp [map_eq_bind_pure_comp]
    | verifier C =>
      simp only [netProverStrategyMap, runStrategy, bind_assoc, pure_bind, map_eq_bind_pure_comp]
      congr 1; funext c
      congr 1; funext st'
      rw [ih]; simp [map_eq_bind_pure_comp]

/-- Adapt input/output statement and witness types on a plain-model `Reduction`. -/
@[expose] noncomputable def netMapIO {s : Spec} {S₁ W₁ S₂ W₂ S₁' W₁' S₂' W₂' : Type}
    (fS₁ : S₁ → S₁') (fW₁ : W₁ → W₁') (fS₂ : S₂' → S₂) (fW₂ : W₂' → W₂)
    (R : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s S₁' W₁' S₂' W₂') :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s S₁ W₁ S₂ W₂ where
  prover st wit :=
    (netProverStrategyMap (fun (y, w') => (fS₂ y, fW₂ w')) s) <$> R.prover (fS₁ st) (fW₁ wit)
  verifier :=
    { samplers := R.verifier.samplers
      decide := fun st ch => Option.map fS₂ <$> R.verifier.decide (fS₁ st) ch }

/-- Verifier `outputOn` behavior of `netMapIO`. -/
theorem netMapIO_outputOn {s : Spec} {S₁ W₁ S₂ W₂ S₁' W₁' S₂' W₂' : Type}
    (fS₁ : S₁ → S₁') (fW₁ : W₁ → W₁') (fS₂ : S₂' → S₂) (fW₂ : W₂' → W₂)
    (R : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s S₁' W₁' S₂' W₂')
    (st : S₁) (τ : Spec.Transcript s) :
    (netMapIO fS₁ fW₁ fS₂ fW₂ R).verifier.outputOn st τ =
      (R.verifier.outputOn (fS₁ st) τ).map fS₂ := by
  simp only [netMapIO, Verifier.outputOn, Cslib.OracleComp.interpret_map]
  rfl

/-- Verifier projection equation for `netMapIO`. -/
theorem netMapIO_verifier_eq {s : Spec} {S₁ W₁ S₂ W₂ S₁' W₁' S₂' W₂' : Type}
    (fS₁ : S₁ → S₁') (fW₁ : W₁ → W₁') (fS₂ : S₂' → S₂) (fW₂ : W₂' → W₂)
    (R : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s S₁' W₁' S₂' W₂') :
    (netMapIO fS₁ fW₁ fS₂ fW₂ R).verifier =
      { samplers := R.verifier.samplers
        decide := fun st ch => Option.map fS₂ <$> R.verifier.decide (fS₁ st) ch } := rfl

/-- Completeness preservation under `netMapIO`. -/
theorem netMapIO_complete {s : Spec} {S₁ W₁ S₂ W₂ S₁' W₁' S₂' W₂' : Type}
    {fS₁ : S₁ → S₁'} {fW₁ : W₁ → W₁'} {fS₂ : S₂' → S₂} {fW₂ : W₂' → W₂}
    {R : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s S₁' W₁' S₂' W₂'}
    {rel₁ : S₁ → W₁ → Prop} {rel₁' : S₁' → W₁' → Prop}
    {rel₂ : S₂ → W₂ → Prop} {rel₂' : S₂' → W₂' → Prop} {ε : ℝ≥0∞}
    (h1 : ∀ st w, rel₁ st w → rel₁' (fS₁ st) (fW₁ w))
    (h2 : ∀ y w', rel₂' y w' → rel₂ (fS₂ y) (fW₂ w'))
    (hR : R.Complete World.plain rel₁' rel₂' ε) :
    (netMapIO fS₁ fW₁ fS₂ fW₂ R).Complete World.plain rel₁ rel₂ ε := by
  intro st w hw
  have hrun := hR (fS₁ st) (fW₁ w) (h1 st w hw)
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hrun ⊢
  have hlaw :
      plainLaw ((netMapIO fS₁ fW₁ fS₂ fW₂ R).prover st w >>=
          runStrategy s (netMapIO fS₁ fW₁ fS₂ fW₂ R).verifier.samplers) =
      (plainLaw (R.prover (fS₁ st) (fW₁ w) >>= runStrategy s R.verifier.samplers)).map
        fun r => (r.1, (fS₂ r.2.1, fW₂ r.2.2)) := by
    simp only [netMapIO, plainLaw_bind, plainLaw_map, _root_.PMF.bind_map, _root_.PMF.map_bind]
    congr 1; funext strat
    simp only [Function.comp_def, runStrategy_netProverStrategyMap, plainLaw_map]
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_) hrun
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, netMapIO_outputOn] at hr ⊢
  dsimp only [Execution.output, Execution.result] at hr ⊢
  intro ⟨hout, hrel'⟩
  apply hr
  exact ⟨by rw [hout]; rfl, h2 r.2.1 r.2.2 hrel'⟩

end Papers.arxiv_2505_17623
