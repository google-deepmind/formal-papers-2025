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

public import Papers.arxiv_2505_17623.TranscriptTreeBridges
public import Papers.arxiv_2505_17623.MatrixMultiplication
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interactive Matrix-Multiplication Sum-Check Protocol (Algorithm 5)

Formalizes **Algorithm 5** (`main.tex:673-709`):
* matrix-to-flat-vector bijection `matrixBoolEquiv`
  (`(Fin (ℓn + ℓm) → Bool) ≃ Fin (2 ^ (ℓn + ℓm))`),
  flattened evaluation function `matrixVecFunc`, combined coordinate map `matrixPoint`, and
  commitment helper `matrixCommit`;
* `matMulDualSumcheckReduction`: interactive sum-check augmented with two
  `polyCommitOpenReduction` (Algorithm 2) calls on `P_A` and `P_B`;
* zero-error completeness (`matMulDualSumcheck_complete` and witness-preserving variant
  `matMulDualSumcheck_complete_fixed`);
* interactive soundness (`matMulDualSumcheck_sound`) with error `2 ℓ_m / |F|` modulo
  polynomial-commitment cheating (`MatMulSumcheckCheats`);
* computable `Type`-level special-soundness transcript-tree extractor (`matMulDualSumcheckExtract`,
  `matMulDualSumcheck_tree_extract`) and explicit computable bridges from `MatMulSumcheckCheats`
  trees to `MatMulSumcheckDLogRelTuple` (`matMulSumcheckCheatsPairExtract`,
  `matMulSumcheckCheats_pair_implies_dlogRel`, `matMulSumcheckCheatsTreeExtract`,
  `matMulSumcheckCheats_tree_implies_dlogRel`).
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Matrix-to-Flat-Vector Encoding Equivalence -/

/-- Canonical bijection `(Fin ℓn ⊕ Fin ℓm → Bool) ≃ Fin (2 ^ (ℓn + ℓm))` for matrices. -/
@[expose] def matrixSumBoolEquiv (ℓn ℓm : ℕ) :
    (Fin ℓn ⊕ Fin ℓm → Bool) ≃ Fin (2 ^ (ℓn + ℓm)) :=
  (Equiv.sumArrowEquivProdArrow (Fin ℓn) (Fin ℓm) Bool).trans
    (((bitsToFin ℓn).prodCongr (bitsToFin ℓm)).trans
      (finProdFinEquiv.trans (finCongr (by rw [pow_add]))))

/-- Canonical bijection `(Fin (ℓn + ℓm) → Bool) ≃ Fin (2 ^ (ℓn + ℓm))` compatible with
`matrixFunc` and `finSumFinEquiv`. -/
@[expose] def matrixBoolEquiv (ℓn ℓm : ℕ) :
    (Fin (ℓn + ℓm) → Bool) ≃ Fin (2 ^ (ℓn + ℓm)) where
  toFun b := matrixSumBoolEquiv ℓn ℓm (b ∘ finSumFinEquiv)
  invFun j := (matrixSumBoolEquiv ℓn ℓm).symm j ∘ finSumFinEquiv.symm
  left_inv b := by
    funext i
    simp [Function.comp_apply]
  right_inv j := by
    have hcomp : ((matrixSumBoolEquiv ℓn ℓm).symm j ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv =
        (matrixSumBoolEquiv ℓn ℓm).symm j := by
      funext x
      simp [Function.comp_apply]
    simp [hcomp]

/-- Matrix entries indexed on `Fin (ℓn + ℓm) → Bool`. -/
@[expose] def matrixVecFunc {ℓn ℓm : ℕ} {α : Type*}
    (M : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) α) : (Fin (ℓn + ℓm) → Bool) → α :=
  fun b => matrixFunc M (b ∘ finSumFinEquiv)

/-- Entrywise evaluation lemma for `matrixVecFunc`. -/
theorem matrixVecFunc_apply {ℓn ℓm : ℕ} {α : Type*}
    (M : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) α) (b : Fin (ℓn + ℓm) → Bool) :
    matrixVecFunc M b = matrixFunc M (b ∘ finSumFinEquiv) := rfl

/-- Combined row/column point in `Fin (ℓn + ℓm) → F`. -/
@[expose] def matrixPoint {ℓn ℓm : ℕ} {F : Type*} (r₁ : Fin ℓn → F) (r₂ : Fin ℓm → F) :
    Fin (ℓn + ℓm) → F :=
  Sum.elim r₁ r₂ ∘ finSumFinEquiv.symm

/-- Flatten a `2^ℓn × 2^ℓm` matrix via `matrixBoolEquiv ℓn ℓm`. -/
@[expose] def matrixFlatFun {ℓn ℓm : ℕ} {α : Type*}
    (M : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) α) : Fin (2 ^ (ℓn + ℓm)) → α :=
  fun j =>
    let b := (matrixSumBoolEquiv ℓn ℓm).symm j
    M (bitsToFin ℓn (b ∘ Sum.inl)) (bitsToFin ℓm (b ∘ Sum.inr))

/-- Entrywise evaluation lemma for `matrixFlatFun`. -/
theorem matrixFlatFun_apply {ℓn ℓm : ℕ} {α : Type*}
    (M : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) α) (j : Fin (2 ^ (ℓn + ℓm))) :
    matrixFlatFun M j =
      M (bitsToFin ℓn ((matrixSumBoolEquiv ℓn ℓm).symm j ∘ Sum.inl))
        (bitsToFin ℓm ((matrixSumBoolEquiv ℓn ℓm).symm j ∘ Sum.inr)) := rfl

/-- Encoding and immediately flattening an entry `(i, j)` recovers `M i j`. -/
theorem matrixFlatFun_encode {ℓn ℓm : ℕ} {α : Type*}
    (M : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) α)
    (i : Fin (2 ^ ℓn)) (j : Fin (2 ^ ℓm)) :
    matrixFlatFun M (matrixSumBoolEquiv ℓn ℓm
      (Sum.elim ((bitsToFin ℓn).symm i) ((bitsToFin ℓm).symm j))) = M i j := by
  simp only [matrixFlatFun, Equiv.symm_apply_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Equiv.apply_symm_apply]

/-- Composing `matrixVecFunc M` with `(matrixBoolEquiv ℓn ℓm).symm` equals `matrixFlatFun M`. -/
theorem matrixVecFunc_comp_symm {ℓn ℓm : ℕ} {α : Type*}
    (M : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) α) :
    matrixVecFunc M ∘ (matrixBoolEquiv ℓn ℓm).symm = matrixFlatFun M := by
  funext j
  dsimp [matrixVecFunc, matrixBoolEquiv, matrixFlatFun]
  rw [matrixFunc_apply]
  have hcomp :
      ((matrixSumBoolEquiv ℓn ℓm).symm j ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv =
        (matrixSumBoolEquiv ℓn ℓm).symm j := by
    funext x
    simp [Function.comp_apply]
  rw [hcomp]

/-- Evaluating `mle (matrixVecFunc M)` at `matrixPoint r₁ r₂` agrees with evaluating
`matrixMLE M` at `Sum.elim r₁ r₂`. -/
theorem eval_mle_matrixVecFunc {ℓn ℓm : ℕ} {F : Type*} [CommRing F]
    (M : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F) (r₁ : Fin ℓn → F) (r₂ : Fin ℓm → F) :
    MvPolynomial.eval (matrixPoint r₁ r₂) (mle (matrixVecFunc M)) =
      MvPolynomial.eval (Sum.elim r₁ r₂) (matrixMLE M) := by
  rw [eval_multilinearExtension_eq_sum, matrixMLE_def, eval_multilinearExtension_eq_sum]
  let e : (Fin (ℓn + ℓm) → Bool) ≃ (Fin ℓn ⊕ Fin ℓm → Bool) :=
    Equiv.piCongrLeft' (fun _ => Bool) finSumFinEquiv.symm
  refine Fintype.sum_equiv e _ _ fun b => ?_
  have hb : e b = b ∘ finSumFinEquiv := by
    funext x
    simp [e, Equiv.piCongrLeft'_apply]
  rw [hb]
  dsimp only [matrixVecFunc]
  congr 1
  rw [eval_indicatorPoly_apply, eval_indicatorPoly_apply]
  refine (Fintype.prod_equiv finSumFinEquiv _ _ fun x => ?_).symm
  simp only [matrixPoint, Function.comp_apply, Equiv.symm_apply_apply]

/-- Vector commitment to a `2^ℓn × 2^ℓm` matrix. -/
@[expose] def matrixCommit {ℓn ℓm : ℕ} {F G : Type*} [Semiring F] [AddCommMonoid G] [Module F G]
    (g : Fin (2 ^ (ℓn + ℓm)) → G) (M : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F) : G :=
  vectorCommit g (matrixFlatFun M)

/-- Definitional unfolding lemma for `matrixCommit`. -/
theorem matrixCommit_def {ℓn ℓm : ℕ} {F G : Type*} [Semiring F] [AddCommMonoid G] [Module F G]
    (g : Fin (2 ^ (ℓn + ℓm)) → G) (M : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F) :
    matrixCommit g M = vectorCommit g (matrixFlatFun M) := rfl

/-- Injectivity of `matrixFlatFun`. -/
theorem matrixFlatFun_inj {ℓn ℓm : ℕ} {α : Type*}
    {M₁ M₂ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) α}
    (h : matrixFlatFun M₁ = matrixFlatFun M₂) : M₁ = M₂ := by
  ext i j
  let b : Fin ℓn ⊕ Fin ℓm → Bool := Sum.elim ((bitsToFin ℓn).symm i) ((bitsToFin ℓm).symm j)
  have hb := congrFun h (matrixSumBoolEquiv ℓn ℓm b)
  simp only [matrixFlatFun] at hb
  simpa [b, Sum.elim_comp_inl, Sum.elim_comp_inr] using hb

/-- `matrixFlatFun` commutes with entrywise integer-to-`ZMod p` casting. -/
theorem matrixFlatFun_intCast {ℓn ℓm p : ℕ}
    (M : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) ℤ) (j : Fin (2 ^ (ℓn + ℓm))) :
    matrixFlatFun (matrixIntCast p M) j = ((matrixFlatFun M j : ℤ) : ZMod p) :=
  rfl

/-- Inverse of `matrixFlatFun`: unflatten a vector of length `2^(ℓn + ℓm)` into a matrix. -/
@[expose] def matrixOfFlat {ℓn ℓm : ℕ} {α : Type*} (f : Fin (2 ^ (ℓn + ℓm)) → α) :
    Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) α :=
  Matrix.of fun i j =>
    f (matrixSumBoolEquiv ℓn ℓm (Sum.elim ((bitsToFin ℓn).symm i) ((bitsToFin ℓm).symm j)))

/-- Flattening `matrixOfFlat f` recovers `f`. -/
theorem matrixFlatFun_ofFlat {ℓn ℓm : ℕ} {α : Type*} (f : Fin (2 ^ (ℓn + ℓm)) → α) :
    matrixFlatFun (matrixOfFlat f) = f := by
  funext k
  dsimp [matrixOfFlat, matrixFlatFun]
  congr 1
  have heq : Sum.elim ((bitsToFin ℓn).symm (bitsToFin ℓn ((matrixSumBoolEquiv ℓn ℓm).symm k ∘
      Sum.inl))) ((bitsToFin ℓm).symm (bitsToFin ℓm ((matrixSumBoolEquiv ℓn ℓm).symm k ∘
      Sum.inr))) = (matrixSumBoolEquiv ℓn ℓm).symm k := by
    funext x
    cases x with
    | inl i => simp
    | inr j => simp
  rw [heq, Equiv.apply_symm_apply]

/-! ### Algorithm 5: Sum-Check Protocol for Matrix Multiplication with Dual PolyCommits -/

/-- Generators for Algorithm 5 (`main.tex:673-709`). -/
structure MatMulSumcheckParams (ℓn ℓm ℓk : ℕ) (G : Type) where
  /-- Left generators for `A ∈ F^{2^ℓn × 2^ℓm}`. -/
  gA : Fin (2 ^ (ℓn + ℓm)) → G
  /-- Right generators for `A`. -/
  hA : Fin (2 ^ (ℓn + ℓm)) → G
  /-- Left generators for `B ∈ F^{2^ℓm × 2^ℓk}`. -/
  gB : Fin (2 ^ (ℓm + ℓk)) → G
  /-- Right generators for `B`. -/
  hB : Fin (2 ^ (ℓm + ℓk)) → G
  /-- Base generator `u`. -/
  u : G

/-- Statement for Algorithm 5: commitments `P_A, P_B` and random points `r₁, r₂`. -/
structure MatMulSumcheckStmt (ℓn ℓm ℓk : ℕ) (F G : Type) where
  /-- Commitment to `A`. -/
  pA : G
  /-- Commitment to `B`. -/
  pB : G
  /-- Row challenge `r₁ ∈ F^{ℓn}`. -/
  r₁ : Fin ℓn → F
  /-- Column challenge `r₂ ∈ F^{ℓk}`. -/
  r₂ : Fin ℓk → F

/-- Output statement of Algorithm 5: input `(P_A, P_B, r₁, r₂)` plus claimed sum `w`. -/
structure MatMulSumcheckOut (ℓn ℓm ℓk : ℕ) (F G : Type) where
  /-- Commitment to `A`. -/
  pA : G
  /-- Commitment to `B`. -/
  pB : G
  /-- Row challenge `r₁`. -/
  r₁ : Fin ℓn → F
  /-- Column challenge `r₂`. -/
  r₂ : Fin ℓk → F
  /-- Claimed inner sum `w = ∑_ℓ ã(r₁, ℓ) · b̃(ℓ, r₂)`. -/
  w : F

/-- Witness for Algorithm 5: matrices `(A, B)`. -/
structure MatMulSumcheckWit (ℓn ℓm ℓk : ℕ) (F : Type) where
  /-- Left matrix `A`. -/
  A : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F
  /-- Right matrix `B`. -/
  B : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F

/-- Protocol specification for Algorithm 5's two polynomial-commitment openings and final check. -/
@[reducible, expose] def matMulSumcheckOpenSpec (ℓn ℓm ℓk : ℕ) (F G : Type) [Monoid F] : Spec :=
  ([] ++ polyCommitSpec F G (ℓn + ℓm)) ++ (([] ++ polyCommitSpec F G (ℓm + ℓk)) ++ [])

/-- Full protocol specification of Algorithm 5 (`main.tex:673-709`). -/
@[reducible, expose] def matMulSumcheckSpec (ℓn ℓm ℓk : ℕ) (F G : Type) [Semiring F] : Spec :=
  ([.prover F (OracleInterface.full F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) ℓm) ++
    matMulSumcheckOpenSpec ℓn ℓm ℓk F G

private noncomputable def matMulSumcheckClaimPhase {ℓn ℓm ℓk : ℕ} {F G : Type} [Field F] :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      [.prover F (OracleInterface.full F)]
      (MatMulSumcheckStmt ℓn ℓm ℓk F G) (MatMulSumcheckWit ℓn ℓm ℓk F)
      (MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F 0)
      (MatMulSumcheckWit ℓn ℓm ℓk F) where
  prover st wit :=
    let w : F := ∑ l : Fin ℓm → Bool,
      MvPolynomial.eval (Sum.elim st.r₁ (bitPoint l)) (matrixMLE wit.A) *
        MvPolynomial.eval (Sum.elim (bitPoint l) st.r₂) (matrixMLE wit.B)
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure (w, (⟨st.pA, st.pB, st.r₁, st.r₂, w⟩, ⟨Fin.elim0, w⟩), wit))
  verifier :=
    { samplers := ()
      decide := fun st _ => do
        let w : F ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ
            Spec.msgSpec [.prover F (OracleInterface.full F)])
          (.inr (.inl ()))
        return some (⟨st.pA, st.pB, st.r₁, st.r₂, w⟩, ⟨Fin.elim0, w⟩) }

private noncomputable def matMulSumcheckRoundsPhase {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      ([.prover F (OracleInterface.full F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) ℓm)
      (MatMulSumcheckStmt ℓn ℓm ℓk F G) (MatMulSumcheckWit ℓn ℓm ℓk F)
      (MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm)
      (MatMulSumcheckWit ℓn ℓm ℓk F) :=
  matMulSumcheckClaimPhase.append
    (framedSumcheckRoundsReduction 2 ℓm
      (fun (out : MatMulSumcheckOut ℓn ℓm ℓk F G) (wit : MatMulSumcheckWit ℓn ℓm ℓk F) =>
        matMulGamma wit.A wit.B out.r₁ out.r₂))

private noncomputable def matMulSumcheckOpenPhase {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (matMulSumcheckOpenSpec ℓn ℓm ℓk F G)
      (MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm)
      (MatMulSumcheckWit ℓn ℓm ℓk F)
      (MatMulSumcheckOut ℓn ℓm ℓk F G) (MatMulSumcheckWit ℓn ℓm ℓk F) :=
  let stepA :=
    (pureCheckReduction
      (fun (x : MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm) =>
        (x, (⟨x.1.pA, matrixPoint x.1.r₁ x.2.challenges⟩ : PolyCommitStmt (ℓn + ℓm) F G)))
      (fun (wit : MatMulSumcheckWit ℓn ℓm ℓk F) => (wit, matrixVecFunc wit.A))
      (fun _ => true)).append
      (Reduction.frame
        (Ctx := MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm)
        (WCtx := MatMulSumcheckWit ℓn ℓm ℓk F)
        (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA prm.u))
  let stepB :=
    ((pureCheckReduction
      (fun (x : (MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm) ×
          (PolyCommitOut (ℓn + ℓm) F G × Unit)) =>
        ((x.1, x.2.1.val),
          (⟨x.1.1.pB, matrixPoint x.1.2.challenges x.1.1.r₂⟩ : PolyCommitStmt (ℓm + ℓk) F G)))
      (fun (w : MatMulSumcheckWit ℓn ℓm ℓk F × (((Fin (ℓn + ℓm) → Bool) → F) × Unit)) =>
        (w.1, matrixVecFunc w.1.B))
      (fun _ => true)).append
      (Reduction.frame
        (Ctx := (MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm) × F)
        (WCtx := MatMulSumcheckWit ℓn ℓm ℓk F)
        (polyCommitOpenReduction (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB prm.u))).append
      (pureCheckReduction
        (fun (x : ((MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm) × F) ×
            (PolyCommitOut (ℓm + ℓk) F G × Unit)) => x.1.1.1)
        (fun (w : MatMulSumcheckWit ℓn ℓm ℓk F × (((Fin (ℓm + ℓk) → Bool) → F) × Unit)) => w.1)
        (fun (x : ((MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm) × F) ×
            (PolyCommitOut (ℓm + ℓk) F G × Unit)) =>
          decide (x.1.1.2.value = x.1.2 * x.2.1.val)))
  stepA.append stepB

/-- **Algorithm 5 (`main.tex:673-709`)**: matrix-multiplication
sum-check augmented with two interactive `polyCommitOpenReduction` (Algorithm 2) calls on
`P_A` and `P_B`. -/
noncomputable def matMulDualSumcheckReduction {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (matMulSumcheckSpec ℓn ℓm ℓk F G)
      (MatMulSumcheckStmt ℓn ℓm ℓk F G) (MatMulSumcheckWit ℓn ℓm ℓk F)
      (MatMulSumcheckOut ℓn ℓm ℓk F G) (MatMulSumcheckWit ℓn ℓm ℓk F) :=
  matMulSumcheckRoundsPhase.append (matMulSumcheckOpenPhase prm)

/-- Input relation for Algorithm 5: `P_A, P_B` are commitments to `A, B`. -/
@[expose] def matMulSumcheckInRel {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Semiring F] [AddCommMonoid G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G)
    (st : MatMulSumcheckStmt ℓn ℓm ℓk F G) (wit : MatMulSumcheckWit ℓn ℓm ℓk F) : Prop :=
  st.pA = matrixCommit prm.gA wit.A ∧ st.pB = matrixCommit prm.gB wit.B

/-- Output relation for Algorithm 5: `P_A, P_B` commit to `A, B` and
`out.w = ∑_ℓ ã(r₁, ℓ) · b̃(ℓ, r₂)`. -/
@[expose] def matMulSumcheckOutRel {ℓn ℓm ℓk : ℕ} {F G : Type}
    [CommRing F] [AddCommMonoid G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G)
    (out : MatMulSumcheckOut ℓn ℓm ℓk F G) (wit : MatMulSumcheckWit ℓn ℓm ℓk F) : Prop :=
  out.pA = matrixCommit prm.gA wit.A ∧ out.pB = matrixCommit prm.gB wit.B ∧
    out.w = ∑ l : Fin ℓm → Bool,
      MvPolynomial.eval (Sum.elim out.r₁ (bitPoint l)) (matrixMLE wit.A) *
        MvPolynomial.eval (Sum.elim (bitPoint l) out.r₂) (matrixMLE wit.B)

/-- Witness-preserving completeness of Algorithm 5 (`matMulDualSumcheckReduction`). -/
theorem matMulDualSumcheck_complete_fixed {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G) (wit₀ : MatMulSumcheckWit ℓn ℓm ℓk F) :
    (matMulDualSumcheckReduction (F := F) (G := G) prm).Complete World.plain
      (fun st w => matMulSumcheckInRel prm st w ∧ w = wit₀)
      (fun out w => matMulSumcheckOutRel prm out w ∧ w = wit₀) 0 := by
  have h1 : matMulSumcheckClaimPhase.Complete World.plain
      (fun st w => matMulSumcheckInRel (F := F) prm st w ∧ w = wit₀)
      (fun (out, c₀) (wit : MatMulSumcheckWit ℓn ℓm ℓk F) =>
        (matMulSumcheckOutRel prm out wit ∧ wit = wit₀) ∧
          Sumcheck.partialSum (matMulGamma wit.A wit.B out.r₁ out.r₂) c₀.challenges = c₀.value)
      0 := by
    intro st wit ⟨hrel, rfl⟩
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [matMulSumcheckClaimPhase, runStrategy, plainLaw_bind, plainLaw_pure,
      _root_.PMF.pure_bind, Verifier.outputOn, Spec.Transcript.challenges]
    refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ?_))
    refine ⟨rfl, ⟨⟨hrel.1, hrel.2, rfl⟩, rfl⟩, ?_⟩
    rw [Subsingleton.elim (⟨Fin.elim0, _⟩ : Sumcheck.Claim F 0).challenges Fin.elim0,
      partialSum_matMulGamma_eq]
  have h2 := framedSumcheckRoundsReduction_complete (F := F) 2 ℓm
    (fun (out : MatMulSumcheckOut ℓn ℓm ℓk F G) (wit : MatMulSumcheckWit ℓn ℓm ℓk F) =>
      matMulGamma wit.A wit.B out.r₁ out.r₂)
    (fun out wit => matMulSumcheckOutRel prm out wit ∧ wit = wit₀)
    (fun out wit _ j => degreeOf_matMulGamma_le wit.A wit.B out.r₁ out.r₂ j)
  have h12 := h1.append h2
  have hchkA :
      (pureCheckReduction
        (fun (x : MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm) =>
          (x, (⟨x.1.pA, matrixPoint x.1.r₁ x.2.challenges⟩ : PolyCommitStmt (ℓn + ℓm) F G)))
        (fun (wit : MatMulSumcheckWit ℓn ℓm ℓk F) => (wit, matrixVecFunc wit.A))
        (fun _ => true)).Complete World.plain
        (fun (out, c_ℓm) wit => (matMulSumcheckOutRel prm out wit ∧ wit = wit₀) ∧
          MvPolynomial.eval c_ℓm.challenges (matMulGamma wit.A wit.B out.r₁ out.r₂) = c_ℓm.value)
        (fun (x, stA) (wit, fA) =>
          ((matMulSumcheckOutRel prm x.1 wit ∧ wit = wit₀) ∧
            MvPolynomial.eval x.2.challenges (matMulGamma wit.A wit.B x.1.r₁ x.1.r₂) =
              x.2.value) ∧
          (fA = matrixVecFunc wit₀.A ∧
            (x, stA).2.z = matrixPoint x.1.r₁ x.2.challenges ∧
            polyCommitInRel (matrixBoolEquiv ℓn ℓm) prm.gA stA fA)) 0 := by
    refine pureCheckReduction_complete fun ⟨out, c_ℓm⟩ wit ⟨⟨hout, hwit⟩, hev⟩ => ?_
    subst hwit
    refine ⟨rfl, ⟨⟨hout, rfl⟩, hev⟩, rfl, rfl, ?_⟩
    rw [polyCommitInRel_iff, matrixVecFunc_comp_symm]
    exact hout.1
  have hstepA := hchkA.append (polyCommitOpenReduction_frame_complete (matrixBoolEquiv ℓn ℓm)
    prm.gA prm.hA prm.u
    (fun (x : MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm)
         (wit : MatMulSumcheckWit ℓn ℓm ℓk F) =>
      (matMulSumcheckOutRel prm x.1 wit ∧ wit = wit₀) ∧
        MvPolynomial.eval x.2.challenges (matMulGamma wit.A wit.B x.1.r₁ x.1.r₂) = x.2.value)
    (fun _ => matrixVecFunc wit₀.A)
    (fun x => matrixPoint x.1.r₁ x.2.challenges))
  have hchkB :
      (pureCheckReduction
        (fun (x : (MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm) ×
            (PolyCommitOut (ℓn + ℓm) F G × Unit)) =>
          ((x.1, x.2.1.val),
            (⟨x.1.1.pB, matrixPoint x.1.2.challenges x.1.1.r₂⟩ : PolyCommitStmt (ℓm + ℓk) F G)))
        (fun (w : MatMulSumcheckWit ℓn ℓm ℓk F × (((Fin (ℓn + ℓm) → Bool) → F) × Unit)) =>
          (w.1, matrixVecFunc w.1.B))
        (fun _ => true)).Complete World.plain
        (fun (x, outA) (wit, fA) =>
          ((matMulSumcheckOutRel prm x.1 wit ∧ wit = wit₀) ∧
            MvPolynomial.eval x.2.challenges (matMulGamma wit.A wit.B x.1.r₁ x.1.r₂) =
              x.2.value) ∧
          (fA.1 = matrixVecFunc wit₀.A ∧ outA.1.z = matrixPoint x.1.r₁ x.2.challenges ∧
            polyCommitOutRel (matrixBoolEquiv ℓn ℓm) prm.gA outA.1 fA.1))
        (fun ((x, va), stB) (wit, fB) =>
          ((matMulSumcheckOutRel prm x.1 wit ∧ wit = wit₀) ∧
            x.2.value = va * MvPolynomial.eval (Sum.elim x.2.challenges x.1.r₂)
              (matrixMLE wit.B)) ∧
          (fB = matrixVecFunc wit₀.B ∧
            ((x, va), stB).2.z = matrixPoint x.2.challenges x.1.r₂ ∧
            polyCommitInRel (matrixBoolEquiv ℓm ℓk) prm.gB stB fB)) 0 := by
    refine pureCheckReduction_complete fun ⟨⟨out, c_ℓm⟩, ⟨outA, _⟩⟩ ⟨wit, ⟨fA, _⟩⟩
        ⟨⟨⟨hout, hwit⟩, hev⟩, ⟨hfA, hzA, _, hvalA⟩⟩ => ?_
    subst hwit
    dsimp only at hfA hzA hvalA
    rw [hfA, hzA, eval_mle_matrixVecFunc] at hvalA
    rw [eval_matMulGamma] at hev
    refine ⟨rfl, ⟨⟨hout, rfl⟩, ?_⟩, rfl, rfl, ?_⟩
    · rw [← hev, hvalA]
    · rw [polyCommitInRel_iff, matrixVecFunc_comp_symm]
      exact hout.2.1
  have hstepB1 := hchkB.append (polyCommitOpenReduction_frame_complete (matrixBoolEquiv ℓm ℓk)
    prm.gB prm.hB prm.u
    (fun ((x, va) : (MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm) × F)
         (wit : MatMulSumcheckWit ℓn ℓm ℓk F) =>
      (matMulSumcheckOutRel prm x.1 wit ∧ wit = wit₀) ∧
        x.2.value = va * MvPolynomial.eval (Sum.elim x.2.challenges x.1.r₂) (matrixMLE wit.B))
    (fun _ => matrixVecFunc wit₀.B)
    (fun (x, _) => matrixPoint x.2.challenges x.1.r₂))
  have hchkFinal :
      (pureCheckReduction
        (fun (x : ((MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm) × F) ×
            (PolyCommitOut (ℓm + ℓk) F G × Unit)) => x.1.1.1)
        (fun (w : MatMulSumcheckWit ℓn ℓm ℓk F × (((Fin (ℓm + ℓk) → Bool) → F) × Unit)) => w.1)
        (fun (x : ((MatMulSumcheckOut ℓn ℓm ℓk F G × Sumcheck.Claim F ℓm) × F) ×
            (PolyCommitOut (ℓm + ℓk) F G × Unit)) =>
          decide (x.1.1.2.value = x.1.2 * x.2.1.val))).Complete World.plain
        (fun ((x, va), outB) (wit, fB) =>
          ((matMulSumcheckOutRel prm x.1 wit ∧ wit = wit₀) ∧
            x.2.value = va * MvPolynomial.eval (Sum.elim x.2.challenges x.1.r₂)
              (matrixMLE wit.B)) ∧
          (fB.1 = matrixVecFunc wit₀.B ∧ outB.1.z = matrixPoint x.2.challenges x.1.r₂ ∧
            polyCommitOutRel (matrixBoolEquiv ℓm ℓk) prm.gB outB.1 fB.1))
        (fun out w => matMulSumcheckOutRel prm out w ∧ w = wit₀) 0 := by
    refine pureCheckReduction_complete fun ⟨⟨⟨out, c_ℓm⟩, va⟩, ⟨outB, _⟩⟩ ⟨wit, ⟨fB, _⟩⟩
        ⟨⟨⟨hout, hwit⟩, hval⟩, ⟨hfB, hzB, _, hvalB⟩⟩ => ?_
    subst hwit
    dsimp only at hfB hzB hvalB
    rw [hfB, hzB, eval_mle_matrixVecFunc] at hvalB
    have hdecide : c_ℓm.value = va * outB.val := by rw [hval, hvalB]
    exact ⟨by simp [hdecide], hout, rfl⟩
  have hopen := hstepA.append (hstepB1.append hchkFinal)
  have hall := h12.append hopen
  dsimp only [matMulDualSumcheckReduction, matMulSumcheckRoundsPhase, matMulSumcheckOpenPhase]
  simpa only [zero_add] using hall

/-- **Completeness of Algorithm 5 (`main.tex:673-709`)**: honest execution succeeds with `0` error
and establishes `matMulSumcheckOutRel`. -/
theorem matMulDualSumcheck_complete {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G) :
    (matMulDualSumcheckReduction (F := F) (G := G) prm).Complete World.plain
      (matMulSumcheckInRel prm) (matMulSumcheckOutRel prm) 0 := by
  intro st wit hrel
  have hfix := matMulDualSumcheck_complete_fixed prm wit st wit ⟨hrel, rfl⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hfix ⊢
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_) hfix
  intro ⟨hout, hrel_out⟩
  exact hr ⟨hout, hrel_out.1⟩

/-- Embedded polynomial-commitment cheating event for Algorithm 5 relative to committed matrices
`A₀, B₀`: either `PolyCommit(P_A)` accepts a false opening of `ã₀` at `(r₁, r)`, or
`PolyCommit(P_B)` accepts a false opening of `b̃₀` at `(r, r₂)`. -/
@[expose] def MatMulSumcheckCheats {ℓn ℓm ℓk : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G)
    (st : MatMulSumcheckStmt ℓn ℓm ℓk F G)
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B₀ : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (τ : Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk F G)) : Prop :=
  let sp := Spec.Transcript.split
    ([.prover F (OracleInterface.full F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) ℓm)
    (matMulSumcheckOpenSpec ℓn ℓm ℓk F G) τ
  let sp1 := Spec.Transcript.split
    [.prover F (OracleInterface.full F)] (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm) sp.1
  let w : F := sp1.1.1
  let τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm) := sp1.2
  let spOpen := Spec.Transcript.split ([] ++ polyCommitSpec F G (ℓn + ℓm))
    (([] ++ polyCommitSpec F G (ℓm + ℓk)) ++ []) sp.2
  let τ_pcA : Spec.Transcript (polyCommitSpec F G (ℓn + ℓm)) :=
    (Spec.Transcript.split [] (polyCommitSpec F G (ℓn + ℓm)) spOpen.1).2
  let spOpen2 := Spec.Transcript.split ([] ++ polyCommitSpec F G (ℓm + ℓk)) [] spOpen.2
  let τ_pcB : Spec.Transcript (polyCommitSpec F G (ℓm + ℓk)) :=
    (Spec.Transcript.split [] (polyCommitSpec F G (ℓm + ℓk)) spOpen2.1).2
  ∃ c_ℓm, (sumcheckRoundsVerifier F 2 ℓm).outputOn ⟨Fin.elim0, w⟩ τ_sc = some c_ℓm ∧
    (PolyCommitCheats (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA prm.u st.pA
      (matrixVecFunc A₀) (matrixPoint st.r₁ c_ℓm.challenges) τ_pcA ∨
     PolyCommitCheats (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB prm.u st.pB
      (matrixVecFunc B₀) (matrixPoint c_ℓm.challenges st.r₂) τ_pcB)

private theorem matMulSumcheckOpenPhase_outputOn {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G)
    (st : MatMulSumcheckStmt ℓn ℓm ℓk F G) (w : F) (c_ℓm : Sumcheck.Claim F ℓm)
    (τ_open : Spec.Transcript (matMulSumcheckOpenSpec ℓn ℓm ℓk F G))
    (out : MatMulSumcheckOut ℓn ℓm ℓk F G)
    (hvo : (matMulSumcheckOpenPhase (F := F) (G := G) prm).verifier.outputOn
      (⟨st.pA, st.pB, st.r₁, st.r₂, w⟩, c_ℓm) τ_open = some out) :
    out = ⟨st.pA, st.pB, st.r₁, st.r₂, w⟩ ∧
    ∃ outA outB,
      let spOpen := Spec.Transcript.split ([] ++ polyCommitSpec F G (ℓn + ℓm))
        (([] ++ polyCommitSpec F G (ℓm + ℓk)) ++ []) τ_open
      let τ_pcA := (Spec.Transcript.split [] (polyCommitSpec F G (ℓn + ℓm)) spOpen.1).2
      let spOpen2 := Spec.Transcript.split ([] ++ polyCommitSpec F G (ℓm + ℓk)) [] spOpen.2
      let τ_pcB := (Spec.Transcript.split [] (polyCommitSpec F G (ℓm + ℓk)) spOpen2.1).2
      (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA prm.u).verifier.outputOn
        ⟨st.pA, matrixPoint st.r₁ c_ℓm.challenges⟩ τ_pcA = some (outA, ()) ∧
      (polyCommitOpenReduction (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB prm.u).verifier.outputOn
        ⟨st.pB, matrixPoint c_ℓm.challenges st.r₂⟩ τ_pcB = some (outB, ()) ∧
      c_ℓm.value = outA.val * outB.val := by
  dsimp only [matMulSumcheckOpenPhase, Reduction.append] at hvo
  rw [outputOn_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨midA, hmidA, hstepB⟩ := hvo
  rw [outputOn_append, Option.bind_eq_some_iff] at hmidA
  obtain ⟨stA, hstA, hframeA⟩ := hmidA
  rw [Verifier.outputOn_pureCheckReduction] at hstA
  simp only [ite_true, Option.some.injEq] at hstA; subst hstA
  rw [Verifier.outputOn_frame] at hframeA
  obtain ⟨⟨outA, uA⟩, hipaA, hmidA_eq⟩ := Option.map_eq_some_iff.mp hframeA
  cases uA; subst hmidA_eq
  rw [outputOn_append, Option.bind_eq_some_iff] at hstepB
  obtain ⟨midB, hmidB, hfinal⟩ := hstepB
  rw [outputOn_append, Option.bind_eq_some_iff] at hmidB
  obtain ⟨stB, hstB, hframeB⟩ := hmidB
  rw [Verifier.outputOn_pureCheckReduction] at hstB
  simp only [ite_true, Option.some.injEq] at hstB; subst hstB
  rw [Verifier.outputOn_frame] at hframeB
  obtain ⟨⟨outB, uB⟩, hipaB, hmidB_eq⟩ := Option.map_eq_some_iff.mp hframeB
  cases uB; subst hmidB_eq
  rw [Verifier.outputOn_pureCheckReduction] at hfinal
  split_ifs at hfinal with hdec
  rw [Option.some.injEq] at hfinal; subst hfinal
  rw [decide_eq_true_eq] at hdec
  exact ⟨rfl, outA, outB, hipaA, hipaB, hdec⟩

/-- Every accepting transcript of `matMulDualSumcheckReduction` preserves `(P_A, P_B, r₁, r₂)`. -/
theorem matMulDualSumcheck_output_preserves {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G)
    (st : MatMulSumcheckStmt ℓn ℓm ℓk F G)
    (τ : Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk F G))
    (out : MatMulSumcheckOut ℓn ℓm ℓk F G)
    (hout : (matMulDualSumcheckReduction (F := F) (G := G) prm).verifier.outputOn st τ =
      some out) :
    out.pA = st.pA ∧ out.pB = st.pB ∧ out.r₁ = st.r₁ ∧ out.r₂ = st.r₂ := by
  dsimp only [matMulDualSumcheckReduction, matMulSumcheckRoundsPhase, Reduction.append] at hout
  rw [outputOn_append, Option.bind_eq_some_iff] at hout
  obtain ⟨midR, hmidR, hopen⟩ := hout
  rw [outputOn_append, Option.bind_eq_some_iff] at hmidR
  obtain ⟨midC, hmidC, hsc⟩ := hmidR
  let w₀ := (Spec.Transcript.split [.prover F (OracleInterface.full F)]
    (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm)
    (Spec.Transcript.split _ (matMulSumcheckOpenSpec ℓn ℓm ℓk F G) τ).1).1.1
  let spC := (Spec.Transcript.split [.prover F (OracleInterface.full F)]
    (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm)
    (Spec.Transcript.split _ (matMulSumcheckOpenSpec ℓn ℓm ℓk F G) τ).1).1
  have hspC : spC = (w₀, ()) := rfl
  have hqC : (matMulSumcheckClaimPhase (ℓn := ℓn) (ℓm := ℓm) (ℓk := ℓk)
      (F := F) (G := G)).verifier.outputOn st spC =
      some (⟨st.pA, st.pB, st.r₁, st.r₂, w₀⟩, ⟨Fin.elim0, w₀⟩) := by
    rw [hspC]
    simp only [matMulSumcheckClaimPhase, Verifier.outputOn]
    rfl
  rw [hqC, Option.some.injEq] at hmidC
  subst hmidC
  rw [Verifier.outputOn_framedSumcheck] at hsc
  obtain ⟨c_ℓm, _, hc_eq⟩ := Option.map_eq_some_iff.mp hsc
  subst hc_eq
  obtain ⟨hout_eq, _⟩ := matMulSumcheckOpenPhase_outputOn prm st w₀ c_ℓm _ out hopen
  subst hout_eq
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Interactive Soundness of Algorithm 5 (`main.tex:673-709`)**: for commitments `P_A, P_B` to
`A₀, B₀`, any prover strategy convinces the verifier of `out.w ≠ ∑_ℓ ã₀(r₁, ℓ) b̃₀(ℓ, r₂)`
without triggering `MatMulSumcheckCheats` with probability at most `2 ℓ_m / |F|`. -/
theorem matMulDualSumcheck_sound {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G)
    (st : MatMulSumcheckStmt ℓn ℓm ℓk F G)
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B₀ : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (_hPA : st.pA = matrixCommit prm.gA A₀) (_hPB : st.pB = matrixCommit prm.gB B₀)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (matMulSumcheckSpec ℓn ℓm ℓk F G) α)) :
    (World.plain.eval ((matMulDualSumcheckReduction (F := F) (G := G) prm).verifier.execute
        st P_strat)).toOuterMeasure
        {r | (∃ out, r.output = some out ∧
          out.w ≠ ∑ l : Fin ℓm → Bool,
            MvPolynomial.eval (Sum.elim st.r₁ (bitPoint l)) (matrixMLE A₀) *
              MvPolynomial.eval (Sum.elim (bitPoint l) st.r₂) (matrixMLE B₀)) ∧
          ¬ MatMulSumcheckCheats prm st A₀ B₀ r.transcript} ≤
      ℓm * ((2 : ℝ≥0∞) / Fintype.card F) := by
  let V_c := (matMulSumcheckClaimPhase (ℓn := ℓn) (ℓm := ℓm) (ℓk := ℓk) (F := F) (G := G)).verifier
  let V_sc := (framedSumcheckRoundsReduction 2 ℓm
    (fun (out : MatMulSumcheckOut ℓn ℓm ℓk F G) (wit : MatMulSumcheckWit ℓn ℓm ℓk F) =>
      matMulGamma wit.A wit.B out.r₁ out.r₂)).verifier
  let V_open := (matMulSumcheckOpenPhase (F := F) (G := G) prm).verifier
  let honestW : F := ∑ l : Fin ℓm → Bool,
    MvPolynomial.eval (Sum.elim st.r₁ (bitPoint l)) (matrixMLE A₀) *
      MvPolynomial.eval (Sum.elim (bitPoint l) st.r₂) (matrixMLE B₀)
  have hout_open : ∀ (w : F)
      (τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm))
      (τ_open : Spec.Transcript (matMulSumcheckOpenSpec ℓn ℓm ℓk F G))
      (c_ℓm : Sumcheck.Claim F ℓm) (out : MatMulSumcheckOut ℓn ℓm ℓk F G),
      V_open.outputOn (⟨st.pA, st.pB, st.r₁, st.r₂, w⟩, c_ℓm) τ_open = some out →
      (sumcheckRoundsVerifier F 2 ℓm).outputOn ⟨Fin.elim0, w⟩ τ_sc = some c_ℓm →
      out.w = w ∧ (MvPolynomial.eval c_ℓm.challenges (matMulGamma A₀ B₀ st.r₁ st.r₂) = c_ℓm.value ∨
        MatMulSumcheckCheats prm st A₀ B₀
          (Spec.Transcript.append
            ([.prover F (OracleInterface.full F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) ℓm)
            (matMulSumcheckOpenSpec ℓn ℓm ℓk F G)
            (Spec.Transcript.append [.prover F (OracleInterface.full F)]
              (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm) (w, ()) τ_sc)
            τ_open)) := by
    intro w τ_sc τ_open c_ℓm out hvo hsc
    obtain ⟨hout_eq, outA, outB, hipaA, hipaB, hdec⟩ :=
      matMulSumcheckOpenPhase_outputOn prm st w c_ℓm τ_open out hvo
    subst hout_eq
    refine ⟨rfl, ?_⟩
    have hpcA := polyCommitOpen_output_sound (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA prm.u
      ⟨st.pA, matrixPoint st.r₁ c_ℓm.challenges⟩ (matrixVecFunc A₀) _ outA hipaA
    have hpcB := polyCommitOpen_output_sound (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB prm.u
      ⟨st.pB, matrixPoint c_ℓm.challenges st.r₂⟩ (matrixVecFunc B₀) _ outB hipaB
    rcases hpcA.2.2 with hvalA | hcheatA
    · rcases hpcB.2.2 with hvalB | hcheatB
      · refine Or.inl ?_
        rw [eval_mle_matrixVecFunc] at hvalA hvalB
        rw [eval_matMulGamma, hdec, hvalA, hvalB]
      · refine Or.inr ⟨c_ℓm, ?_, Or.inr ?_⟩
        · simpa [Spec.Transcript.split_append] using hsc
        · simpa [Spec.Transcript.split_append] using hcheatB
    · refine Or.inr ⟨c_ℓm, ?_, Or.inl ?_⟩
      · simpa [Spec.Transcript.split_append] using hsc
      · simpa [Spec.Transcript.split_append] using hcheatA
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  change (plainLaw (P_strat >>= runStrategy _
    ((V_c.append V_sc).append V_open).samplers)).toOuterMeasure _ ≤ _
  rw [Verifier.plainLaw_run_append (V_c.append V_sc) V_open P_strat,
    Verifier.plainLaw_run_append V_c V_sc]
  simp only [_root_.PMF.bind_bind]
  have hVc :
      plainLaw ((ProverStrategy.split [.prover F (OracleInterface.full F)]
          (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm) ·) <$>
        ((ProverStrategy.split _ (matMulSumcheckOpenSpec ℓn ℓm ℓk F G) ·) <$> P_strat) >>=
          runStrategy _ V_c.samplers) =
        (plainLaw P_strat).bind fun st0 =>
          (plainLaw (ProverStrategy.split _ _ (ProverStrategy.split _ _ st0))).bind fun (w, kw) =>
            PMF.pure ((w, ()), kw) := by
    simp only [runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_map,
      _root_.PMF.pure_bind, _root_.PMF.bind_map]
    rfl
  rw [hVc]
  simp only [_root_.PMF.bind_bind, _root_.PMF.bind_map, _root_.PMF.pure_bind]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st0 => ?_
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (w, kw) => ?_
  by_cases hw : w = honestW
  · refine le_trans
      (Cslib.Probability.PMF.toOuterMeasure_bind_le (error := 0) _ _ _ fun (τ_sc, stOpen) => ?_)
      zero_le
    dsimp only [Function.comp_apply]
    rw [PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono (t := ∅) fun rO hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
    obtain ⟨⟨out, hout, hne⟩, _⟩ := hev
    change ((V_c.append V_sc).append V_open).outputOn st _ = some out at hout
    rw [outputOn_append, Spec.Transcript.split_append, outputOn_append,
      Spec.Transcript.split_append] at hout
    obtain ⟨mid1, hmid1, hopen⟩ := Option.bind_eq_some_iff.mp hout
    obtain ⟨mid0, hmid0, hsc_raw⟩ := Option.bind_eq_some_iff.mp hmid1
    have hq : V_c.outputOn st (w, ()) =
        some (⟨st.pA, st.pB, st.r₁, st.r₂, w⟩, ⟨Fin.elim0, w⟩) := by
      simp only [V_c, matMulSumcheckClaimPhase, Verifier.outputOn]
      rfl
    rw [hq, Option.some.injEq] at hmid0
    subst hmid0
    rw [Verifier.outputOn_framedSumcheck] at hsc_raw
    obtain ⟨c_ℓm, hsc, hc_eq⟩ := Option.map_eq_some_iff.mp hsc_raw
    subst hc_eq
    have ⟨houtw, _⟩ := hout_open w τ_sc rO.1 c_ℓm out hopen hsc
    exact hne (houtw.trans hw)
  · have hsum_ne : Sumcheck.partialSum (matMulGamma A₀ B₀ st.r₁ st.r₂) Fin.elim0 ≠ w := by
      rw [partialSum_matMulGamma_eq]; exact fun h => hw h.symm
    have hsc_bound := sumcheckRoundsVerifier_sound_eval 2 ℓm (matMulGamma A₀ B₀ st.r₁ st.r₂)
      (degreeOf_matMulGamma_le A₀ B₀ st.r₁ st.r₂) ⟨Fin.elim0, w⟩ hsum_ne (pure kw)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind, plainLaw_pure,
      _root_.PMF.pure_bind] at hsc_bound
    refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _
        {r | ∃ c_n, (sumcheckRoundsVerifier F 2 ℓm).outputOn ⟨Fin.elim0, w⟩ r.1 = some c_n ∧
          MvPolynomial.eval c_n.challenges (matMulGamma A₀ B₀ st.r₁ st.r₂) = c_n.value}ᶜ _ 0
        fun (τ_sc, stOpen) _ hr => ?_) ?_
    · dsimp only [Function.comp_apply]
      rw [PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun rO hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      obtain ⟨⟨out, hout, _⟩, hnocheat⟩ := hev
      change ((V_c.append V_sc).append V_open).outputOn st _ = some out at hout
      rw [outputOn_append, Spec.Transcript.split_append, outputOn_append,
        Spec.Transcript.split_append] at hout
      obtain ⟨mid1, hmid1, hopen⟩ := Option.bind_eq_some_iff.mp hout
      obtain ⟨mid0, hmid0, hsc_raw⟩ := Option.bind_eq_some_iff.mp hmid1
      have hq : V_c.outputOn st (w, ()) =
          some (⟨st.pA, st.pB, st.r₁, st.r₂, w⟩, ⟨Fin.elim0, w⟩) := by
        simp only [V_c, matMulSumcheckClaimPhase, Verifier.outputOn]
        rfl
      rw [hq, Option.some.injEq] at hmid0
      subst hmid0
      rw [Verifier.outputOn_framedSumcheck] at hsc_raw
      obtain ⟨c_ℓm, hsc, hc_eq⟩ := Option.map_eq_some_iff.mp hsc_raw
      subst hc_eq
      have ⟨_, hbad⟩ := hout_open w τ_sc rO.1 c_ℓm out hopen hsc
      rcases hbad with hev | hcheat
      · exact hr ⟨c_ℓm, hsc, hev⟩
      · exact hnocheat hcheat
    · rw [compl_compl, add_zero]
      have hsmp : V_sc.samplers = (sumcheckRoundsVerifier F 2 ℓm).samplers :=
        framedSumcheckRoundsReduction_samplers 2 ℓm _
      rw [hsmp]
      refine le_trans ?_ (by simpa only [Nat.cast_ofNat] using hsc_bound)
      exact MeasureTheory.measure_mono fun r hr => by
        simpa only [Set.mem_preimage, Set.mem_ofPred_eq] using hr

/-! ### Special-Soundness Transcript-Tree Extraction & DLog Bridge (Algorithm 5) -/

/-- Explicit discrete-logarithm relation tuple among either `(gA, hA, u)` or `(gB, hB, u)` of
Algorithm 5 (`MatMulSumcheckParams`). -/
inductive MatMulSumcheckDLogRelTuple (ℓn ℓm ℓk : ℕ) (F : Type) : Type where
  /-- Relation in the `A`-matrix generators `(gA, hA, u)`. -/
  | aRel : DLogRelTuple (Fin (2 ^ (ℓn + ℓm))) F → MatMulSumcheckDLogRelTuple ℓn ℓm ℓk F
  /-- Relation in the `B`-matrix generators `(gB, hB, u)`. -/
  | bRel : DLogRelTuple (Fin (2 ^ (ℓm + ℓk))) F → MatMulSumcheckDLogRelTuple ℓn ℓm ℓk F

/-- Validity of a `MatMulSumcheckDLogRelTuple` with respect to `prm`. -/
@[expose] def MatMulSumcheckDLogRelTuple.Valid {ℓn ℓm ℓk : ℕ} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (prm : MatMulSumcheckParams ℓn ℓm ℓk G) :
    MatMulSumcheckDLogRelTuple ℓn ℓm ℓk F → Prop
  | .aRel rel => rel.Valid prm.gA prm.hA prm.u
  | .bRel rel => rel.Valid prm.gB prm.hB prm.u

/-- Construct a full `matMulSumcheckSpec` transcript from `w`, `τ_sc`, `τ_pcA`, and `τ_pcB`. -/
@[expose] def mkMatMulSumcheckTranscript {ℓn ℓm ℓk : ℕ} {F G : Type} [Semiring F]
    (w : F) (τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm))
    (τ_pcA : Spec.Transcript (polyCommitSpec F G (ℓn + ℓm)))
    (τ_pcB : Spec.Transcript (polyCommitSpec F G (ℓm + ℓk))) :
    Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk F G) :=
  Spec.Transcript.append
    ([.prover F (OracleInterface.full F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) ℓm)
    (matMulSumcheckOpenSpec ℓn ℓm ℓk F G)
    (Spec.Transcript.append [.prover F (OracleInterface.full F)]
      (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm) (w, ()) τ_sc)
    (Spec.Transcript.append ([] ++ polyCommitSpec F G (ℓn + ℓm))
      (([] ++ polyCommitSpec F G (ℓm + ℓk)) ++ []) τ_pcA
      (Spec.Transcript.append ([] ++ polyCommitSpec F G (ℓm + ℓk)) [] τ_pcB ()))

/-- Accepting output characterization for `matMulDualSumcheckReduction` on
`mkMatMulSumcheckTranscript`. -/
theorem matMulDualSumcheck_outputOn_split {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G)
    (st : MatMulSumcheckStmt ℓn ℓm ℓk F G) (w : F)
    (τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm))
    (τ_pcA : Spec.Transcript (polyCommitSpec F G (ℓn + ℓm)))
    (τ_pcB : Spec.Transcript (polyCommitSpec F G (ℓm + ℓk)))
    (out : MatMulSumcheckOut ℓn ℓm ℓk F G)
    (hout : (matMulDualSumcheckReduction (F := F) (G := G) prm).verifier.outputOn st
      (mkMatMulSumcheckTranscript w τ_sc τ_pcA τ_pcB) = some out) :
    out = ⟨st.pA, st.pB, st.r₁, st.r₂, w⟩ ∧
    ∃ c_ℓm outA outB,
      (sumcheckRoundsVerifier F 2 ℓm).outputOn ⟨Fin.elim0, w⟩ τ_sc = some c_ℓm ∧
      (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA prm.u).verifier.outputOn
        ⟨st.pA, matrixPoint st.r₁ c_ℓm.challenges⟩ τ_pcA = some (outA, ()) ∧
      (polyCommitOpenReduction (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB prm.u).verifier.outputOn
        ⟨st.pB, matrixPoint c_ℓm.challenges st.r₂⟩ τ_pcB = some (outB, ()) ∧
      c_ℓm.value = outA.val * outB.val := by
  dsimp only [matMulDualSumcheckReduction, matMulSumcheckRoundsPhase,
    matMulSumcheckOpenPhase, mkMatMulSumcheckTranscript, Reduction.append] at hout
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
  obtain ⟨midR, hmidR, hopen⟩ := hout
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hmidR
  obtain ⟨midC, hmidC, hsc⟩ := hmidR
  have hqC : (matMulSumcheckClaimPhase (ℓn := ℓn) (ℓm := ℓm) (ℓk := ℓk)
      (F := F) (G := G)).verifier.outputOn st (w, ()) =
      some (⟨st.pA, st.pB, st.r₁, st.r₂, w⟩, ⟨Fin.elim0, w⟩) := rfl
  rw [hqC, Option.some.injEq] at hmidC
  subst hmidC
  rw [Verifier.outputOn_framedSumcheck] at hsc
  obtain ⟨c_ℓm, hc_sc, hc_eq⟩ := Option.map_eq_some_iff.mp hsc
  subst hc_eq
  obtain ⟨hout_eq, outA, outB, houtA, houtB, hdec⟩ :=
    matMulSumcheckOpenPhase_outputOn prm st w c_ℓm _ out hopen
  subst out
  simp only [Spec.Transcript.split_append] at houtA houtB
  exact ⟨rfl, c_ℓm, outA, outB, hc_sc, houtA, houtB, hdec⟩

/-- Transcript tree for Algorithm 5 (`matMulDualSumcheckReduction`), combining a `3^ℓm`-branching
sum-check tree with `2 × 4^(ℓn+ℓm)` and `2 × 4^(ℓm+ℓk)` polynomial-commitment trees at every
sum-check leaf. -/
structure MatMulSumcheckTranscriptTree (ℓn ℓm ℓk : ℕ) (F G : Type) [Semiring F] where
  /-- Prover's initial claimed inner sum `w`. -/
  w : F
  /-- `3^ℓm`-branching sum-check transcript tree. -/
  sc : SumcheckTranscriptTree F 2 ℓm
  /-- Opening tree for `P_A` at each sum-check challenge leaf `q`. -/
  pcA : (Fin ℓm → Fin 3) → PolyCommitTranscriptTree (ℓn + ℓm) F G
  /-- Opening tree for `P_B` at each sum-check challenge leaf `q`. -/
  pcB : (Fin ℓm → Fin 3) → PolyCommitTranscriptTree (ℓm + ℓk) F G

/-- Valid challenge distinctness predicate for `MatMulSumcheckTranscriptTree`. -/
@[expose] def MatMulSumcheckTranscriptTree.ValidChallenges {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Semiring F] (tr : MatMulSumcheckTranscriptTree ℓn ℓm ℓk F G) : Prop :=
  tr.sc.DistinctChallenges ∧ ∀ q, (tr.pcA q).ipa.ValidChallenges ∧ (tr.pcB q).ipa.ValidChallenges

/-- Concrete `Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk F G)` at leaf `(q, sA, pA, sB, pB)`. -/
@[expose] def MatMulSumcheckTranscriptTree.transcriptAt {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Semiring F] (tr : MatMulSumcheckTranscriptTree ℓn ℓm ℓk F G)
    (q : Fin ℓm → Fin 3) (sA : Bool) (pA : Fin (ℓn + ℓm) → Fin 4)
    (sB : Bool) (pB : Fin (ℓm + ℓk) → Fin 4) :
    Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk F G) :=
  mkMatMulSumcheckTranscript tr.w (tr.sc.transcriptAt q)
    ((tr.pcA q).transcriptAt sA pA) ((tr.pcB q).transcriptAt sB pB)

/-- Computable `Type`-level extractor for Algorithm 5 (`matMulDualSumcheckReduction`):
operates purely on transcript field scalars over `[Field F] [DecidableEq F]` and returns either
`none` (certifying `tr.w = ∑_ℓ ã₀(r₁, ℓ) b̃₀(ℓ, r₂)`) or `some rel` with an explicit
`MatMulSumcheckDLogRelTuple`. -/
@[expose] def matMulDualSumcheckExtract {ℓn ℓm ℓk : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (r₁ : Fin ℓn → F) (r₂ : Fin ℓk → F)
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B₀ : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (tr : MatMulSumcheckTranscriptTree ℓn ℓm ℓk F G) :
    Option (MatMulSumcheckDLogRelTuple ℓn ℓm ℓk F) :=
  findSomeFinFun 3 fun q : Fin ℓm → Fin 3 =>
    let chal := tr.sc.challengesAt q
    match polyCommitOpenTreeExtract (matrixBoolEquiv ℓn ℓm) (matrixVecFunc A₀)
        (matrixPoint r₁ chal) (tr.pcA q) with
    | some relA => some (.aRel relA)
    | none =>
      match polyCommitOpenTreeExtract (matrixBoolEquiv ℓm ℓk) (matrixVecFunc B₀)
          (matrixPoint chal r₂) (tr.pcB q) with
      | some relB => some (.bRel relB)
      | none => none

/-- **Computable special soundness of Algorithm 5 (`matMulDualSumcheckReduction`)**:
over arbitrary `[AddCommGroup G] [Module F G]` (with zero commitment-injectivity or span
hypotheses), `matMulDualSumcheckExtract` either certifies `tr.w = ∑_ℓ ã₀(r₁, ℓ) b̃₀(ℓ, r₂)`
(`none`) or returns a concrete valid `MatMulSumcheckDLogRelTuple` (`some rel`). -/
theorem matMulDualSumcheck_tree_extract {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G) (st : MatMulSumcheckStmt ℓn ℓm ℓk F G)
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B₀ : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (hPA : st.pA = matrixCommit prm.gA A₀) (hPB : st.pB = matrixCommit prm.gB B₀)
    (tr : MatMulSumcheckTranscriptTree ℓn ℓm ℓk F G) (hval : tr.ValidChallenges)
    (hacc : ∀ q sA pA sB pB, ∃ out,
      (matMulDualSumcheckReduction (F := F) (G := G) prm).verifier.outputOn st
        (tr.transcriptAt q sA pA sB pB) = some out) :
    match matMulDualSumcheckExtract st.r₁ st.r₂ A₀ B₀ tr with
    | none =>
      tr.w = ∑ l : Fin ℓm → Bool,
        MvPolynomial.eval (Sum.elim st.r₁ (bitPoint l)) (matrixMLE A₀) *
          MvPolynomial.eval (Sum.elim (bitPoint l) st.r₂) (matrixMLE B₀)
    | some rel => rel.Valid prm := by
  have hPA_vec : st.pA = vectorCommit prm.gA (matrixVecFunc A₀ ∘ (matrixBoolEquiv ℓn ℓm).symm) := by
    rw [matrixVecFunc_comp_symm, ← matrixCommit_def]; exact hPA
  have hPB_vec : st.pB = vectorCommit prm.gB (matrixVecFunc B₀ ∘ (matrixBoolEquiv ℓm ℓk).symm) := by
    rw [matrixVecFunc_comp_symm, ← matrixCommit_def]; exact hPB
  have hleaf : ∀ q : Fin ℓm → Fin 3, ∃ c_ℓm : Sumcheck.Claim F ℓm,
      (sumcheckRoundsVerifier F 2 ℓm).outputOn ⟨Fin.elim0, tr.w⟩ (tr.sc.transcriptAt q) =
        some c_ℓm ∧
      c_ℓm.challenges = tr.sc.challengesAt q ∧
      (polyCommitOpenTreeExtract (matrixBoolEquiv ℓn ℓm) (matrixVecFunc A₀)
          (matrixPoint st.r₁ (tr.sc.challengesAt q)) (tr.pcA q) = none →
        (tr.pcA q).val =
          MvPolynomial.eval (matrixPoint st.r₁ (tr.sc.challengesAt q)) (mle (matrixVecFunc A₀))) ∧
      (∀ rel, polyCommitOpenTreeExtract (matrixBoolEquiv ℓn ℓm) (matrixVecFunc A₀)
          (matrixPoint st.r₁ (tr.sc.challengesAt q)) (tr.pcA q) = some rel →
        rel.Valid prm.gA prm.hA prm.u) ∧
      (polyCommitOpenTreeExtract (matrixBoolEquiv ℓm ℓk) (matrixVecFunc B₀)
          (matrixPoint (tr.sc.challengesAt q) st.r₂) (tr.pcB q) = none →
        (tr.pcB q).val =
          MvPolynomial.eval (matrixPoint (tr.sc.challengesAt q) st.r₂) (mle (matrixVecFunc B₀))) ∧
      (∀ rel, polyCommitOpenTreeExtract (matrixBoolEquiv ℓm ℓk) (matrixVecFunc B₀)
          (matrixPoint (tr.sc.challengesAt q) st.r₂) (tr.pcB q) = some rel →
        rel.Valid prm.gB prm.hB prm.u) ∧
      c_ℓm.value = (tr.pcA q).val * (tr.pcB q).val := by
    intro q
    have hsplit_q : ∀ sA pA sB pB, ∃ c_ℓm outA outB,
        (sumcheckRoundsVerifier F 2 ℓm).outputOn ⟨Fin.elim0, tr.w⟩ (tr.sc.transcriptAt q) =
          some c_ℓm ∧
        (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA prm.u).verifier.outputOn
          ⟨st.pA, matrixPoint st.r₁ c_ℓm.challenges⟩ ((tr.pcA q).transcriptAt sA pA) =
          some (outA, ()) ∧
        (polyCommitOpenReduction (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB prm.u).verifier.outputOn
          ⟨st.pB, matrixPoint c_ℓm.challenges st.r₂⟩ ((tr.pcB q).transcriptAt sB pB) =
          some (outB, ()) ∧
        c_ℓm.value = outA.val * outB.val := by
      intro sA pA sB pB
      obtain ⟨out, hout⟩ := hacc q sA pA sB pB
      exact (matMulDualSumcheck_outputOn_split prm st tr.w (tr.sc.transcriptAt q)
        ((tr.pcA q).transcriptAt sA pA) ((tr.pcB q).transcriptAt sB pB) out hout).2
    obtain ⟨c_ℓm, outA0, outB0, hsc_q, houtA0, houtB0, hmul0⟩ :=
      hsplit_q false (fun _ => 0) false (fun _ => 0)
    have hchal : c_ℓm.challenges = tr.sc.challengesAt q :=
      sumcheckRoundsVerifier_outputOn_challenges 2 ⟨Fin.elim0, tr.w⟩ tr.sc q c_ℓm hsc_q
    have haccA : ∀ sA pA, ∃ outA,
        (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA prm.u).verifier.outputOn
          ⟨st.pA, matrixPoint st.r₁ (tr.sc.challengesAt q)⟩ ((tr.pcA q).transcriptAt sA pA) =
          some (outA, ()) := by
      intro sA pA
      obtain ⟨c', outA, _, hsc', houtA, _, _⟩ := hsplit_q sA pA false (fun _ => 0)
      rw [hsc_q, Option.some.injEq] at hsc'
      subst hsc'
      rw [← hchal]
      exact ⟨outA, houtA⟩
    have haccB : ∀ sB pB, ∃ outB,
        (polyCommitOpenReduction (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB prm.u).verifier.outputOn
          ⟨st.pB, matrixPoint (tr.sc.challengesAt q) st.r₂⟩ ((tr.pcB q).transcriptAt sB pB) =
          some (outB, ()) := by
      intro sB pB
      obtain ⟨c', _, outB, hsc', _, houtB, _⟩ := hsplit_q false (fun _ => 0) sB pB
      rw [hsc_q, Option.some.injEq] at hsc'
      subst hsc'
      rw [← hchal]
      exact ⟨outB, houtB⟩
    have hvA := polyCommitOpen_transcriptTree_extract (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA prm.u
      st.pA (matrixVecFunc A₀) hPA_vec (matrixPoint st.r₁ (tr.sc.challengesAt q)) (tr.pcA q)
      (hval.2 q).1 haccA
    have hvB := polyCommitOpen_transcriptTree_extract (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB prm.u
      st.pB (matrixVecFunc B₀) hPB_vec (matrixPoint (tr.sc.challengesAt q) st.r₂) (tr.pcB q)
      (hval.2 q).2 haccB
    have hA0_eq : outA0.val = (tr.pcA q).val :=
      congrArg PolyCommitOut.val
        ((polyCommitOpen_outputOn_iff (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA prm.u
          ⟨st.pA, matrixPoint st.r₁ c_ℓm.challenges⟩ (tr.pcA q).val
          ((tr.pcA q).ipa.transcriptAt false (fun _ => 0)) outA0).mp houtA0).1
    have hB0_eq : outB0.val = (tr.pcB q).val :=
      congrArg PolyCommitOut.val
        ((polyCommitOpen_outputOn_iff (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB prm.u
          ⟨st.pB, matrixPoint c_ℓm.challenges st.r₂⟩ (tr.pcB q).val
          ((tr.pcB q).ipa.transcriptAt false (fun _ => 0)) outB0).mp houtB0).1
    refine ⟨c_ℓm, hsc_q, hchal,
      fun h => by rw [h] at hvA; exact hvA,
      fun rel h => by rw [h] at hvA; exact hvA,
      fun h => by rw [h] at hvB; exact hvB,
      fun rel h => by rw [h] at hvB; exact hvB, ?_⟩
    rw [hmul0, hA0_eq, hB0_eq]
  cases hfind : matMulDualSumcheckExtract st.r₁ st.r₂ A₀ B₀ tr with
  | some rel =>
    dsimp only [matMulDualSumcheckExtract] at hfind
    obtain ⟨q, hq⟩ := findSomeFinFun_eq_some _ rel hfind
    obtain ⟨_, _, _, _, hvA_some, _, hvB_some, _⟩ := hleaf q
    cases hA : polyCommitOpenTreeExtract (matrixBoolEquiv ℓn ℓm) (matrixVecFunc A₀)
        (matrixPoint st.r₁ (tr.sc.challengesAt q)) (tr.pcA q) with
    | some relA =>
      rw [hA] at hq; cases hq; exact hvA_some relA hA
    | none =>
      rw [hA] at hq
      cases hB : polyCommitOpenTreeExtract (matrixBoolEquiv ℓm ℓk) (matrixVecFunc B₀)
          (matrixPoint (tr.sc.challengesAt q) st.r₂) (tr.pcB q) with
      | some relB =>
        rw [hB] at hq; cases hq; exact hvB_some relB hB
      | none => rw [hB] at hq; cases hq
  | none =>
    dsimp only [matMulDualSumcheckExtract] at hfind
    rw [findSomeFinFun_eq_none] at hfind
    have hsc_leaves : ∀ q : Fin ℓm → Fin 3, ∃ c_ℓm : Sumcheck.Claim F ℓm,
        (sumcheckRoundsVerifier F 2 ℓm).outputOn ⟨Fin.elim0, tr.w⟩ (tr.sc.transcriptAt q) =
          some c_ℓm ∧
        MvPolynomial.eval c_ℓm.challenges (matMulGamma A₀ B₀ st.r₁ st.r₂) = c_ℓm.value := by
      intro q
      obtain ⟨c_ℓm, hsc_q, hchal, hvA_none, _, hvB_none, _, hmul⟩ := hleaf q
      have hq := hfind q
      cases hA : polyCommitOpenTreeExtract (matrixBoolEquiv ℓn ℓm) (matrixVecFunc A₀)
          (matrixPoint st.r₁ (tr.sc.challengesAt q)) (tr.pcA q) with
      | some relA => rw [hA] at hq; cases hq
      | none =>
        cases hB : polyCommitOpenTreeExtract (matrixBoolEquiv ℓm ℓk) (matrixVecFunc B₀)
            (matrixPoint (tr.sc.challengesAt q) st.r₂) (tr.pcB q) with
        | some relB => rw [hA, hB] at hq; cases hq
        | none =>
          refine ⟨c_ℓm, hsc_q, ?_⟩
          rw [eval_matMulGamma, hmul, hvA_none hA, hvB_none hB, hchal, eval_mle_matrixVecFunc,
            eval_mle_matrixVecFunc]
    have hsum := sumcheckRoundsVerifier_tree_extract 2 ℓm (matMulGamma A₀ B₀ st.r₁ st.r₂)
      (degreeOf_matMulGamma_le A₀ B₀ st.r₁ st.r₂) ⟨Fin.elim0, tr.w⟩ tr.sc hval.1 hsc_leaves
    simpa only [partialSum_matMulGamma_eq] using hsum.symm

/-- Computable candidate pair extractor for `MatMulSumcheckCheats` at a fixed sum-check prefix
`τ_sc` and two opening trees `(trA, trB)`, computed strictly from transcript field scalars. -/
@[expose] def matMulSumcheckCheatsPairExtract {ℓn ℓm ℓk : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (r₁ : Fin ℓn → F) (r₂ : Fin ℓk → F)
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B₀ : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm))
    (trA : PolyCommitTranscriptTree (ℓn + ℓm) F G)
    (trB : PolyCommitTranscriptTree (ℓm + ℓk) F G) :
    MatMulSumcheckDLogRelTuple ℓn ℓm ℓk F × MatMulSumcheckDLogRelTuple ℓn ℓm ℓk F :=
  let chal := sumcheckTranscriptChallenges τ_sc
  ( .aRel (polyCommitCheatsExtract (matrixBoolEquiv ℓn ℓm) (matrixVecFunc A₀)
      (matrixPoint r₁ chal) trA),
    .bRel (polyCommitCheatsExtract (matrixBoolEquiv ℓm ℓk) (matrixVecFunc B₀)
      (matrixPoint chal r₂) trB) )

/-- **Pairwise bridge from `MatMulSumcheckCheats` to `MatMulSumcheckDLogRelTuple`**: at any fixed
sum-check prefix `(w, τ_sc)` with independent `2 × 4^v` opening trees `(trA, trB)` whose joint
leaves all trigger `MatMulSumcheckCheats`, at least one of the two explicitly constructed tuples
in `matMulSumcheckCheatsPairExtract` is valid. -/
theorem matMulSumcheckCheats_pair_implies_dlogRel {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G) (st : MatMulSumcheckStmt ℓn ℓm ℓk F G)
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B₀ : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (hPA : st.pA = matrixCommit prm.gA A₀) (hPB : st.pB = matrixCommit prm.gB B₀)
    (w : F) (τ_sc : Spec.Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) ℓm))
    (trA : PolyCommitTranscriptTree (ℓn + ℓm) F G)
    (trB : PolyCommitTranscriptTree (ℓm + ℓk) F G)
    (hvalA : trA.ipa.ValidChallenges) (hvalB : trB.ipa.ValidChallenges)
    (hcheat : ∀ sA pA sB pB,
      MatMulSumcheckCheats prm st A₀ B₀
        (mkMatMulSumcheckTranscript w τ_sc (trA.transcriptAt sA pA) (trB.transcriptAt sB pB))) :
    let res := matMulSumcheckCheatsPairExtract st.r₁ st.r₂ A₀ B₀ τ_sc trA trB
    res.1.Valid prm ∨ res.2.Valid prm := by
  have h0 := hcheat false (fun _ => 0) false (fun _ => 0)
  simp only [MatMulSumcheckCheats, mkMatMulSumcheckTranscript, Spec.Transcript.split_append,
    List.nil_append] at h0
  obtain ⟨c_ℓm, hsc, _⟩ := h0
  have hchal : c_ℓm.challenges = sumcheckTranscriptChallenges τ_sc :=
    sumcheckRoundsVerifier_outputOn_transcriptChallenges 2 ⟨Fin.elim0, w⟩ τ_sc c_ℓm hsc
  have hdisj : ∀ sA pA sB pB,
      PolyCommitCheats (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA prm.u st.pA
        (matrixVecFunc A₀) (matrixPoint st.r₁ c_ℓm.challenges) (trA.transcriptAt sA pA) ∨
      PolyCommitCheats (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB prm.u st.pB
        (matrixVecFunc B₀) (matrixPoint c_ℓm.challenges st.r₂) (trB.transcriptAt sB pB) := by
    intro sA pA sB pB
    have hs := hcheat sA pA sB pB
    simp only [MatMulSumcheckCheats, mkMatMulSumcheckTranscript, Spec.Transcript.split_append,
      List.nil_append] at hs
    obtain ⟨c', hsc', hc'⟩ := hs
    rw [hsc, Option.some.injEq] at hsc'
    subst hsc'
    exact hc'
  have hPA_vec : st.pA = vectorCommit prm.gA (matrixVecFunc A₀ ∘ (matrixBoolEquiv ℓn ℓm).symm) := by
    rw [matrixVecFunc_comp_symm, ← matrixCommit_def]; exact hPA
  have hPB_vec : st.pB = vectorCommit prm.gB (matrixVecFunc B₀ ∘ (matrixBoolEquiv ℓm ℓk).symm) := by
    rw [matrixVecFunc_comp_symm, ← matrixCommit_def]; exact hPB
  dsimp only [matMulSumcheckCheatsPairExtract]
  by_cases hAllA : ∀ sA pA,
      PolyCommitCheats (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA prm.u st.pA
        (matrixVecFunc A₀) (matrixPoint st.r₁ c_ℓm.challenges) (trA.transcriptAt sA pA)
  · refine Or.inl ?_
    rw [← hchal]
    exact polyCommitCheats_tree_implies_dlogRel (matrixBoolEquiv ℓn ℓm) prm.gA prm.hA
      prm.u st.pA (matrixVecFunc A₀) hPA_vec (matrixPoint st.r₁ c_ℓm.challenges) trA hvalA hAllA
  · refine Or.inr ?_
    push Not at hAllA
    obtain ⟨sA₀, pA₀, hnA⟩ := hAllA
    have hAllB : ∀ sB pB,
        PolyCommitCheats (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB prm.u st.pB
          (matrixVecFunc B₀) (matrixPoint c_ℓm.challenges st.r₂) (trB.transcriptAt sB pB) :=
      fun sB pB => (hdisj sA₀ pA₀ sB pB).resolve_left hnA
    rw [← hchal]
    exact polyCommitCheats_tree_implies_dlogRel (matrixBoolEquiv ℓm ℓk) prm.gB prm.hB
      prm.u st.pB (matrixVecFunc B₀) hPB_vec (matrixPoint c_ℓm.challenges st.r₂) trB hvalB hAllB

/-- Computable candidate pair extractor for `MatMulSumcheckCheats` over a full
`MatMulSumcheckTranscriptTree`. -/
@[expose] def matMulSumcheckCheatsTreeExtract {ℓn ℓm ℓk : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (r₁ : Fin ℓn → F) (r₂ : Fin ℓk → F)
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B₀ : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (tr : MatMulSumcheckTranscriptTree ℓn ℓm ℓk F G) :
    MatMulSumcheckDLogRelTuple ℓn ℓm ℓk F × MatMulSumcheckDLogRelTuple ℓn ℓm ℓk F :=
  let q₀ : Fin ℓm → Fin 3 := fun _ => 0
  matMulSumcheckCheatsPairExtract r₁ r₂ A₀ B₀ (tr.sc.transcriptAt q₀) (tr.pcA q₀) (tr.pcB q₀)

/-- **Full-tree bridge from `MatMulSumcheckCheats` to `MatMulSumcheckDLogRelTuple`**: any
`MatMulSumcheckTranscriptTree` whose leaves all trigger `MatMulSumcheckCheats` yields at least
one valid tuple in `matMulSumcheckCheatsTreeExtract`. -/
theorem matMulSumcheckCheats_tree_implies_dlogRel {ℓn ℓm ℓk : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (prm : MatMulSumcheckParams ℓn ℓm ℓk G) (st : MatMulSumcheckStmt ℓn ℓm ℓk F G)
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) F)
    (B₀ : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) F)
    (hPA : st.pA = matrixCommit prm.gA A₀) (hPB : st.pB = matrixCommit prm.gB B₀)
    (tr : MatMulSumcheckTranscriptTree ℓn ℓm ℓk F G) (hval : tr.ValidChallenges)
    (hcheat : ∀ q sA pA sB pB,
      MatMulSumcheckCheats prm st A₀ B₀ (tr.transcriptAt q sA pA sB pB)) :
    let res := matMulSumcheckCheatsTreeExtract st.r₁ st.r₂ A₀ B₀ tr
    res.1.Valid prm ∨ res.2.Valid prm :=
  let q₀ : Fin ℓm → Fin 3 := fun _ => 0
  matMulSumcheckCheats_pair_implies_dlogRel prm st A₀ B₀ hPA hPB tr.w
    (tr.sc.transcriptAt q₀) (tr.pcA q₀) (tr.pcB q₀) (hval.2 q₀).1 (hval.2 q₀).2
    (hcheat q₀)

end Papers.arxiv_2505_17623
